import Lean

/- A deliberately small adapter from Lean proof terms to S-expressions.
   Names in this IR are safe unquoted atoms. Unsupported syntax is an error. -/
open Lean Meta

namespace Quill

def atom (n : Name) : MetaM String := do
  let s := n.eraseMacroScopes.toString
  unless !s.isEmpty && s.toList.all (fun c =>
      c.isAlphanum || c == '_' || c == '\'' || c == '.' || c.toNat >= 128) do
    throwError "unsupported name: {s}"
  return s

def localName (x : Expr) : MetaM String := do
  let decl ← getFVarLocalDecl x
  -- Anonymous instance arguments often share the printed name "inst".
  if decl.binderInfo.isInstImplicit then return s!"inst_{decl.index}"
  atom decl.userName

-- Leave function composition intact. Expand only predicates reducing to a
-- universal quantifier. Closed local binders are numbered by depth, so
-- alpha-renaming a definition has no effect on matching.
partial def tree (e : Expr) (bound : Array FVarId := #[]) : MetaM String := do
  let e := e.consumeMData
  if e.isFVar then
    if let some i := bound.idxOf? e.fvarId! then return s!"(Bound {i})"
    return s!"(Var {← localName e})"
  if e.isSort then return if e.isProp then "Prop" else "Type"
  if e.isAppOfArity ``Eq 3 then
    return s!"(Eq {← tree e.appFn!.appArg! bound} {← tree e.appArg! bound})"
  if e.isAppOfArity ``And 2 then
    return s!"(And {← tree e.appFn!.appArg! bound} {← tree e.appArg! bound})"
  if e.isAppOfArity ``Exists 2 then
    let dom := e.appFn!.appArg!
    let d ← tree dom bound
    return ← withLocalDeclD `witness dom fun v => do
      let b ← tree (e.appArg!.beta #[v]) (bound.push v.fvarId!)
      return s!"(Exists (Bound {bound.size}) {d} {b})"
  if e.isAppOfArity ``Function.comp 5 then
    return s!"(Comp {← tree e.appFn!.appArg! bound} {← tree e.appArg! bound})"
  if let .forallE _ dom body _ := e then
    let d ← tree dom bound
    if !body.hasLooseBVar 0 then
      return s!"(Arrow {d} {← tree body bound})"
    return ← withLocalDeclD `binder dom fun v => do
      let b ← tree (body.instantiate1 v) (bound.push v.fvarId!)
      return s!"(All (Bound {bound.size}) {d} {b})"
  if e.isApp then
    if ← isProp e then
      let w ← whnf e
      if w.isForall then
        let body ← tree w bound
        -- LeftInverse g f and RightInverse f g have identical expansions.
        -- Keep the order of the two function arguments as well as the identity.
        let mut expanded := body
        if let .app _ first := e.appFn! then
          let second := e.appArg!
          if (← inferType first).isArrow && (← inferType second).isArrow then
            expanded := s!"(Relation {← tree first bound} {← tree second bound} {body})"
        -- Imported predicates may have vocabulary of their own. Keep their
        -- names as well as the expansion used by structural rules.
        if let some n := e.getAppFn.constName? then
          if ((← getEnv).getModuleIdxFor? n).isSome then
            let app := s!"(App {← tree e.appFn! bound} {← tree e.appArg! bound})"
            return s!"(Named {app} {expanded})"
        return expanded
    return s!"(App {← tree e.appFn! bound} {← tree e.appArg! bound})"
  if let .const n _ := e then return s!"(Const {← atom n})"
  throwError "unsupported expression: {e}"

-- Lean's calc normally uses Trans.trans. Only join links that are equalities.
partial def equalityLinks (proof : Expr) : MetaM (List Expr) := do
  let p := proof.consumeMData.headBeta
  if (p.isAppOfArity ``Eq.trans 6 || p.isAppOfArity ``Trans.trans 12) &&
      (← inferType p).isAppOfArity ``Eq 3 then
    let lhs := p.appFn!.appArg!
    let rhs := p.appArg!
    if (← inferType lhs).isAppOfArity ``Eq 3 && (← inferType rhs).isAppOfArity ``Eq 3 then
      return (← equalityLinks lhs) ++ (← equalityLinks rhs)
  return [p]

def proofLabel (fn : Expr) : MetaM String := do
  if fn.isFVar then tree (← inferType fn) else tree fn

-- A sequence of rw steps using P ↔ Q can close a goal by reflexivity.
-- Recover the cited proofs in rewrite order. If any step has another
-- justification, leave the entire application to the usual proof walk.
private partial def iffRewrites? (proof : Expr) : Option (List Expr) := do
  let p := proof.consumeMData.headBeta
  if p.isAppOfArity ``Iff.rfl 1 then return []
  guard (p.isAppOfArity ``Eq.mpr 4)
  let e := p.appFn!.appArg!.consumeMData
  let e := if e.isAppOfArity ``id 2 then e.appArg!.consumeMData else e
  guard (e.isAppOfArity ``congrArg 6)
  let eq := e.appArg!.consumeMData
  let eq := if eq.isAppOfArity ``Eq.symm 4 then eq.appArg!.consumeMData else eq
  guard (eq.isAppOfArity ``propext 3)
  return eq.appArg! :: (← iffRewrites? p.appArg!)

-- A proof application is an inference, labeled by the type of a local
-- hypothesis or the full name of a global lemma. Keep its proof premises
-- and conclusion, including all arguments inferred by the elaborator.
partial def deductions (proof : Expr) (names : List String) : MetaM (List String) := do
  let p := proof.consumeMData.headBeta
  if p.isFVar then return [s!"(Given {← tree (← inferType p)})"]
  if let some (first :: rest) := iffRewrites? p then
    let steps ← (first :: rest).mapM fun fact => deductions fact names
    let goal ← inferType p
    if rest.isEmpty && (← isDefEq goal (← inferType first)) then return steps.flatten
    return steps.flatten ++ [s!"(BySubstitution {← tree goal})"]
  if p.isAppOfArity ``Exists.casesOn 5 || p.isAppOfArity ``Exists.elim 5 then
    let source := p.appFn!.appArg!.consumeMData
    let label ← proofLabel source.getAppFn
    return ← lambdaBoundedTelescope p.appArg!.consumeMData 2 fun xs body => do
      let #[x, h] := xs | throwError "expected a witness and its property"
      let name ← localName x
      if names.contains name then throwError "duplicate binder: {name}"
      let choice := s!"(Choose {label} {← tree x} {← tree (← inferType x)} {← tree (← inferType h)})"
      let steps ← deductions body (name :: names)
      return ["(Block " ++ choice ++ " " ++ String.intercalate " " steps ++ ")"]
  if p.isAppOfArity ``Exists.intro 4 then
    let witness ← tree p.appFn!.appArg!
    let evidence := p.appArg!.consumeMData
    let steps ← if evidence.isFVar then pure [] else deductions evidence names
    return steps ++ [s!"(Witness {witness} {← tree (← inferType p)})"]
  -- Applying the reverse direction of a criterion P ↔ ∀ x, Q x → R x
  -- introduces a local object and a hypothesis. Preserve both boundaries
  -- so rules can explain the criterion and the last step separately.
  if p.isAppOfArity ``Iff.mpr 4 && p.appArg!.consumeMData.isLambda then
    let #[_, criterion, lemmaTerm, evidence] := p.getAppArgs
      | throwError "malformed Iff.mpr"
    let label ← proofLabel lemmaTerm.consumeMData.getAppFn
    let goal ← tree (← inferType p)
    -- Use the expected type even when Lean has contracted fun x h => id h
    -- to fun x => id. In both cases the implication introduces h.
    return ← forallBoundedTelescope criterion (some 2) fun xs _ => do
      let #[x, h] := xs | throwError "expected an object and its property"
      unless ← isProof h do throwError "expected a proof as the second binder"
      let name ← localName x
      if names.contains name then throwError "duplicate binder: {name}"
      let start := s!"(Consider {label} {← tree x} {← tree (← inferType x)} {← tree (← inferType h)})"
      let body := evidence.consumeMData.beta xs
      let direct := body == h || (body.isAppOfArity ``id 2 && body.appArg! == h)
      let steps ← if direct then pure [] else deductions body (name :: names)
      let finish := s!"(Conclude {label} {goal} {← tree (← inferType body)})"
      return ["(Block " ++ String.intercalate " " ([start] ++ steps ++ [finish]) ++ ")"]
  let links ← equalityLinks p
  if links.length > 1 then
    let parts ← links.mapM fun link => do
      let eq ← tree (← inferType link)
      let reasons ← deductions link names
      return "(Link " ++ eq ++ " " ++ String.intercalate " " reasons ++ ")"
    return ["(Calculation " ++ String.intercalate " " parts ++ ")"]
  if p.isAppOfArity ``letFun 4 then
    let v := p.appFn!.appArg!
    unless ← isProof v do throwError "unsupported data have"
    let k := p.appArg!
    return ← withLocalDeclD `quillAux (← inferType v) fun h => do
      return (← deductions v names) ++ (← deductions (k.beta #[h]) names)
  if let .letE _ t v b _ := p then
    unless ← isProof v do throwError "unsupported data let"
    return ← withLocalDeclD `quillAux t fun h => do
      return (← deductions v names) ++ (← deductions (b.instantiate1 h) names)
  -- A named equivalence applied in one direction is one inference. Keep
  -- the lemma, direction and actual evidence instead of printing the entire
  -- universally quantified equivalence as a separate intermediate result.
  let mut label ← proofLabel p.getAppFn
  let mut args := p.getAppArgs
  if (p.isAppOf ``Iff.mp || p.isAppOf ``Iff.mpr) && args.size >= 4 then
    let iffProof := args[2]!.consumeMData
    if iffProof.getAppFn.isConst then
      let direction := if p.isAppOf ``Iff.mp then "Forward" else "Reverse"
      label := s!"({direction} {← proofLabel iffProof.getAppFn})"
      args := iffProof.getAppArgs ++ args.extract 3 args.size
  let mut steps := []
  let mut parts := [label]
  for arg in args do
    if ← isProof arg then
      if !arg.consumeMData.isFVar then steps := steps ++ (← deductions arg names)
      parts := parts ++ [← tree (← inferType arg)]
  parts := parts ++ [← tree (← inferType p)]
  return steps ++ ["(Infer " ++ String.intercalate " " parts ++ ")"]

def exportProof (n : Name) : MetaM String := do
  let .thmInfo info ← getConstInfo n | throwError "{n} is not a theorem"
  let axioms ← collectAxioms n
  if axioms.contains ``sorryAx then throwError "proof depends on sorry"
  let allowed := [``Quot.sound, ``propext, ``Classical.choice]
  let unsupported := axioms.filter fun a => !allowed.contains a
  unless unsupported.isEmpty do throwError "proof depends on unsupported axioms: {unsupported}"
  -- Keep dependencies in the exported IR without adding steps to the prose.
  let metadata := if axioms.isEmpty then "" else s!"; axioms {axioms}\n"
  -- The subsequent lookup pass opens these already compiled local modules.
  -- It never has to execute the input Lean file a second time.
  let imports := (← getEnv).header.imports.filter (·.module.getRoot == `Mathlib)
  let metadata := metadata ++ String.join (imports.toList.map fun i => s!"; import {i.module}\n")
  forallTelescope info.type fun xs goal => do
    let term := info.value.beta xs
    lambdaTelescope term fun ys body => do
      let mut rows := []
      let mut names := []
      for x in xs ++ ys do
        let a ← localName x
        if names.contains a then
          throwError "duplicate binder: {a}"
        names := a :: names
        let t ← inferType x
        let prop ← isProp t
        let tag := if xs.contains x then (if prop then "Hyp" else "Param")
                   else (if prop then "Assume" else "Intro")
        rows := rows ++ [s!"({tag} {a} {← tree t})"]
      let before := rows.take xs.size
      let after := rows.drop xs.size
      let steps ← deductions body names
      let lines := before ++ [s!"(Goal {← tree goal})"] ++ after ++ steps
      return metadata ++ "(Theorem " ++ (← atom n) ++ "\n  " ++ String.intercalate "\n  " lines ++ ")\n"

end Quill

-- runFrontend returns a success flag in Lean 4.19 and an option in 4.20.
private class FrontendResult (α : Type) where
  env? : α → Option Environment
private instance : FrontendResult (Environment × Bool) :=
  ⟨fun (e, ok) => if ok then some e else none⟩
private instance : FrontendResult (Option Environment) := ⟨id⟩

private def writeProof (env : Environment) (source input decl output : String) : IO UInt32 := do
  let (ir, _, _) ← (Quill.exportProof decl.toName).toIO
    { fileName := source, fileMap := FileMap.ofString input } { env := env }
  IO.FS.writeFile output ir
  return 0

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | ["--module", mod, decl, output] =>
    unless mod.toName.getRoot == `Mathlib do
      throw <| IO.userError "expected a Mathlib module"
    let env ← importModules #[{module := mod.toName}] {}
    writeProof env mod "" decl output
  | [source, decl, output] =>
    let input ← IO.FS.readFile source
    let some env := FrontendResult.env? (← Lean.Elab.runFrontend input {} source `QuillInput)
      | return 1
    writeProof env source input decl output
  | _ => throw <| IO.userError "usage: lean --run Export.lean (FILE | --module MODULE) THEOREM OUT"
