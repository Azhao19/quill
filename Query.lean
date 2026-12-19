import Lean

/- Read declaration metadata from Mathlib and Lean's core library (Init).
   The input contains import names from the IR and unresolved constants. -/
open Lean Meta

private def supportedModule (mod : Name) : Bool :=
  mod.getRoot == `Mathlib || mod.getRoot == `Init

private def field (s : String) : String :=
  (((s.replace "\t" " ").replace "\n" " ").replace "\r" " ").trim

private def describe (n : Name) : MetaM (Option String) := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? n | return none
  let owner := env.header.moduleNames[idx.toNat]!
  -- Mathlib expressions can contain core declarations such as Iff and HAdd.hAdd.
  unless supportedModule owner do return none
  let ci ← getConstInfo n
  let loc := ((← findDeclarationRanges? n).map (·.range.pos.line)).getD 0
  let doc := (← findDocString? env n).getD ""
  let proof ← isProp ci.type
  -- Only a direct field of a supplied class instance justifies "by
  -- definition". A proof headed by Iff.mp can use a substantive theorem.
  let viaField ← match env.getProjectionFnInfo? n, ci with
    | some proj, _ => pure proj.fromClass
    | none, .thmInfo info => lambdaTelescope info.value fun _ body => do
        let p := body.consumeMData
        let some head := p.getAppFn.constName? | return false
        let some proj := env.getProjectionFnInfo? head | return false
        return proj.fromClass && p.getAppNumArgs == proj.numParams + 1 &&
          p.appArg!.consumeMData.isFVar
    | _, _ => pure false
  forallTelescope ci.type fun xs body => do
    let kind := if proof && body.isAppOfArity ``Iff 2 then "iff"
      else if proof then "lemma" else if body.isProp then "predicate"
      else if body.isSort then "type" else "term"
    let mask ← xs.mapM fun x => do
      let d ← x.fvarId!.getDecl
      if ← isProof x then return "p"
      if d.binderInfo.isExplicit then return "e"
      return "i"
    return some (String.intercalate "\t" [n.toString, s!"{owner}:{loc}", kind,
      String.join mask.toList, if viaField then "field" else "-", field doc])

-- Collect Lean metadata first. names.ml inserts the English phrase before
-- publishing the table. A hit needs no import of the predicate's module.
private def writePredicates (out : IO.FS.Handle) : MetaM Unit := do
  let env ← getEnv
  out.putStrLn "# declaration\tlocation\tkind\tmask\tvia\tdoc"
  for m in env.header.moduleNames, data in env.header.moduleData, i in [:env.header.moduleNames.size] do
    unless m.getRoot == `Mathlib do continue
    for n in data.constNames do
      if n.isInternal || isPrivateName n then continue
      let some owner := env.getModuleIdxFor? n | continue
      unless owner.toNat == i do continue
      let some ci := env.find? n | continue
      if let .thmInfo _ := ci then continue
      -- Include declarations of type Prop, even with no arguments.
      let returnsProp ← forallTelescope ci.type fun _ body => pure body.isProp
      unless returnsProp do continue
      let name := n.toString
      if name.contains '\t' || name.contains '\n' then continue
      if let some row ← describe n then out.putStrLn row

private def buildPredicates (path : System.FilePath) : IO Unit := do
  IO.eprintln "quill: indexing local Mathlib predicates for this build..."
  let tmp : System.FilePath := s!"{path}.{← IO.Process.getPID}.tmp"
  let raw := tmp.withExtension "raw"
  try
    IO.FS.withFile raw .write fun out => do
      let env ← importModules #[{module := `Mathlib}] {}
      let _ ← (writePredicates out).toIO { fileName := path.toString, fileMap := FileMap.ofString "" } { env }
    let home := System.FilePath.mk ((← IO.getEnv "QUILL_HOME").getD ".")
    let _ ← IO.Process.run { cmd := "ocaml", args := #[(home / "names.ml").toString, raw.toString, tmp.toString] }
    IO.FS.rename tmp path
  finally
    if ← raw.pathExists then IO.FS.removeFile raw
    if ← tmp.pathExists then IO.FS.removeFile tmp

private def predicateHits (dir : System.FilePath) (names : Array String) (trace : Bool) :
    IO (Std.HashMap String String) := do
  let some root ← (← searchPathRef.get).findModuleWithExt "olean" `Mathlib
    | return {} -- A standalone Lean installation can still resolve Init.
  let root ← IO.FS.realPath root
  let stamp := (← root.metadata).modified
  let deps ← if ← (root.withExtension "trace").pathExists then
    IO.FS.readFile (root.withExtension "trace") else pure ""
  let key := toString (hash s!"predicates-v2:{Lean.versionString}:{root}:{stamp.sec}:{stamp.nsec}:{deps}")
  let path := dir / "predicates.tsv"
  let keyPath := path.withExtension "key"
  unless ← path.pathExists <&&> keyPath.pathExists <&&> ((· == key) <$> IO.FS.readFile keyPath) do
    IO.FS.createDirAll dir
    buildPredicates path
    IO.FS.writeFile keyPath key
  let wanted := Std.HashSet.ofArray names
  let mut hits := {}
  for row in ← IO.FS.lines path do
    let name := row.takeWhile (· != '\t')
    unless wanted.contains name do continue
    let [_, _, _, "predicate", _, _, _] := row.splitOn "\t" | continue
    if trace then IO.eprintln s!"predicates.tsv  {name}"
    hits := hits.insert name row
  return hits

def main (args : List String) : IO UInt32 := do
  let (request, output, dir, trace) ← match args with
    | [req, out] => pure (req, out, ".lake/quill", false)
    | [req, out, dir] => pure (req, out, dir, false)
    | [req, out, dir, "--trace"] => pure (req, out, dir, true)
    | _ => throw <| IO.userError "usage: lean --run Query.lean REQUEST OUTPUT [CACHE_DIR [--trace]]"
  let lines := (← IO.FS.readFile request).splitOn "\n"
  let mut imports : Array Import := #[]
  let mut names := #[]
  for line in lines do
    if line.startsWith "import " then
      let mod := (line.drop 7).toName
      unless supportedModule mod do throw <| IO.userError "expected a Mathlib or Init import"
      imports := imports.push { module := mod }
    else if !line.isEmpty then
      names := names.push line
  if imports.isEmpty then throw <| IO.userError "no Mathlib or Init modules in lookup request"
  initSearchPath (← findSysroot)
  let mut catalog ← predicateHits dir names trace
  let missing := names.filter fun n => !catalog.contains n
  unless missing.isEmpty do
    let env ← importModules imports {}
    let (rows, _, _) ← (missing.mapM fun n => describe n.toName).toIO
      { fileName := request, fileMap := FileMap.ofString "" } { env }
    for n in missing, row in rows do
      if let some value := row then
        -- Keep the same layout for uncached operators and other declarations.
        let name :: location :: fields := value.splitOn "\t" | continue
        catalog := catalog.insert n (String.intercalate "\t" (name :: location :: "" :: fields))
  IO.FS.withFile output .write fun out => do
    for n in names do
      if let some row := catalog[n]? then out.putStrLn row
  return 0
