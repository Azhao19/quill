import Lean

/- Index Mathlib theorem declarations, including generated ones.
   Keep this process separate so the full environment is released before
   the exporter imports the one module it needs. -/
open Lean

private def buildKey (root : System.FilePath) : IO String := do
  let stamp := (← root.metadata).modified
  let trace := root.withExtension "trace"
  let deps ← if ← trace.pathExists then IO.FS.readFile trace else pure ""
  return toString (hash s!"theorems-v2:{Lean.versionString}:{root}:{stamp.sec}:{stamp.nsec}:{deps}")

private def buildIndex (path : System.FilePath) : IO Unit := do
  IO.eprintln "quill: indexing local Mathlib theorems for this build..."
  let tmp : System.FilePath := s!"{path}.{← IO.Process.getPID}.tmp"
  let raw := tmp.withExtension "raw"
  try
    IO.FS.withFile raw .write fun out => do
      let env ← importModules #[{module := `Mathlib}] {}
      out.putStrLn "# declaration\tmodule"
      for m in env.header.moduleNames, data in env.header.moduleData, i in [:env.header.moduleNames.size] do
        unless m.getRoot == `Mathlib do continue
        let suffix := "\t" ++ m.toString ++ "\n"
        let mut block := ""
        for n in data.constNames do
          if n.isInternal || isPrivateName n then continue
          -- A generated equation lemma can be present in several modules.
          let some owner := env.getModuleIdxFor? n | continue
          unless owner.toNat == i do continue
          -- Includes generated theorems such as add_assoc from @[to_additive].
          let some (.thmInfo _) := env.find? n | continue
          let name := n.toString
          if name.contains '\t' || name.contains '\n' then continue
          block := block ++ name ++ suffix
        out.putStr block
    let home := System.FilePath.mk ((← IO.getEnv "QUILL_HOME").getD ".")
    let _ ← IO.Process.run { cmd := "ocaml", args := #[(home / "names.ml").toString, raw.toString, tmp.toString] }
    IO.FS.rename tmp path
  finally
    if ← raw.pathExists then IO.FS.removeFile raw
    if ← tmp.pathExists then IO.FS.removeFile tmp

def main (args : List String) : IO UInt32 := do
  let [dir, name] := args
    | throw <| IO.userError "usage: lean --run Resolve.lean CACHE_DIR THEOREM"
  initSearchPath (← findSysroot)
  let some root ← (← searchPathRef.get).findModuleWithExt "olean" `Mathlib
    | IO.eprintln "quill: Mathlib is missing. Run 'lake exe cache get' in the Quill directory."
      return 1
  let root ← IO.FS.realPath root
  let path := System.FilePath.mk dir / "theorems.tsv"
  let keyPath := path.withExtension "key"
  let key ← buildKey root
  unless ← path.pathExists <&&> keyPath.pathExists <&&> ((· == key) <$> IO.FS.readFile keyPath) do
    IO.FS.createDirAll dir
    buildIndex path
    IO.FS.writeFile keyPath key
  let index ← IO.FS.readFile path
  if !name.isEmpty && !name.contains '\t' && !name.contains '\n' then
    if let _ :: entry :: _ := index.splitOn ("\n" ++ name ++ "\t") then
      IO.println (entry.takeWhile (fun c => c != '\t' && c != '\n'))
      return 0
  IO.eprintln s!"quill: '{name}' is not in the Mathlib theorem index. Check the fully qualified name, use --module Mathlib.NAME, or pass FILE.lean THEOREM for a local proof."
  return 1
