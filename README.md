# Quill · From Lean to mathematical English

Quill translates a small class of Lean proofs into English. Lean checks the proof and exports a tree. A separate pass scans it for gaps in [Sets.rules](Sets.rules) and [TopSpaces.rules](TopSpaces.rules) and uses local Mathlib declarations to generate additional rules. OCaml renders the result. You can replay saved trees and their rules with OCaml alone.

## Try it

From the Quill directory, give a Mathlib theorem's fully qualified name.

```sh
./quill IsClosed.isCompact
./quill --trace Continuous.comp
./quill Set.preimage_comp Sets.rules
```

For name-only lookup, [Resolve.lean](Resolve.lean) uses `.lake/quill/theorems.tsv`. It lists public Mathlib declarations that Lean classifies as theorems (`ConstantInfo.thmInfo`) and their owning modules. This includes generated proofs such as `add_assoc`, which Mathlib derives from `mul_assoc` using `@[to_additive]`.

For instance, `IsClosed.isCompact` belongs to `Mathlib.Topology.Compactness.Compact`. Use `--trace` to see the chosen import or `--module Mathlib.Topology.Compactness.Compact` to specify the import directly. When the index is missing or the Mathlib build changes, Quill rebuilds it from compiled modules and records the build fingerprint in `theorems.key`. Older `mathlib-*.tsv` and `explicit-theorems.tsv` snapshots are ignored.

| Input | Command |
| --- | --- |
| Mathlib theorem | `./quill [OPTIONS] THEOREM [RULES]` |
| Local Lean file | `./quill [OPTIONS] FILE.lean THEOREM [RULES]` |
| Saved proof tree | `./quill [OPTIONS] --ir FILE.ir [RULES]` |

The short form resolves exact Mathlib names. For a theorem you defined yourself, include the file, as in `./quill examples/Compact.lean compact_preimage`. A successful name lookup still requires a proof shape that Quill can export and render.

You can also replay a saved proof tree with OCaml alone.

```sh
ocaml render.ml english.rules examples/Composition.ir
ocaml render.ml english.rules examples/Continuous.comp.ir
```

To translate a Lean file, use a POSIX shell, OCaml and elan. Quill pins Lean and Mathlib to 4.20.0 in [lean-toolchain](lean-toolchain) and [lakefile.toml](lakefile.toml). Its own installation lives in `.lake/packages/mathlib`. Only process trusted Lean files. Elaborating a Lean file can execute code.

### Installing Mathlib

The repository includes [Quill's TSV indexes](.lake/quill). On a fresh clone, run `lake exe cache get` once from the Quill directory to install the packages pinned in [lake-manifest.json](lake-manifest.json) and fetch compiled Mathlib files. Normal translations use them offline.

On Apple silicon Macs, the `lake-v4.20.0-macos-arm64` release also provides a complete snapshot of `.lake`. To use it in a fresh clone with GitHub CLI and Zstandard installed, run the following from the repository root. Extracting just the packages keeps the checked-out TSVs in place.

```sh
asset=quill-lake-4.20.0-macos-arm64.tar.zst
gh release download lake-v4.20.0-macos-arm64 -p "$asset" -p "$asset.sha256"
shasum -a 256 -c "$asset.sha256" && zstd -dc "$asset" | tar -xf - .lake/packages
./quill IsClosed.isCompact
```

The archive includes compiled dependencies for Lean 4.20.0. Install Lean and OCaml separately. Quill rebuilds its active indexes when the local build fingerprint changes, including after a move to a different directory. Commit any custom language edits before rebuilding.

```sh
sh quill examples/Composition.lean inj_comp
sh quill examples/More.lean chain
sh quill examples/More.lean twice
sh quill examples/More.lean surj_comp
sh quill examples/More.lean inverse_unique
./test.sh
```

The first command produces the following text, also saved in `examples/Composition.txt`.

> **Theorem (inj_comp).** Let α, β and γ be types. Let f : α → β and g : β → γ be injective functions. Then g ∘ f is injective.
>
> **Proof.** Let x and y be elements of α. Suppose g(f(x)) = g(f(y)). By injectivity of g, f(x) = f(y). By injectivity of f, x = y. ∎

## English names in the indexes

[names.ml](names.ml) splits snake_case and camelCase, expands common abbreviations and turns familiar name patterns into short English phrases. Both tables in `.lake/quill/` use column 3 for `natural_language`.

| Table | Columns in order | Example reading |
| --- | --- | --- |
| `theorems.tsv` | declaration, module, natural_language | `add_assoc` → “associativity of addition” |
| `predicates.tsv` | declaration, location, natural_language, kind, mask, via, doc | `NoZeroDivisors` → “has no zero divisors” |

Quill uses theorem titles for headings and generated calculation reasons. Predicate phrases usually follow the first explicit argument, as in “α has no zero divisors”. Handwritten rules still take precedence. Lean names remain the lookup keys and appear in `--dump`. Running with `--no-generate` skips the language pass.

To try a wording change, edit just the third field, keep the tabs intact and rerun `./quill`. Use plain text without double quotes or braces. For example, change `NoZeroDivisors` to “is free of zero divisors” and run `./quill isDomain_iff_noZeroDivisors_and_nontrivial`. Rebuilding an index regenerates its labels. Keep permanent changes in [names.ml](names.ml) or a handwritten rule file. The automatic titles summarize names and can miss hypotheses or misread abbreviations.

## Generating rules from local Mathlib

Try [IsClosed.isCompact](examples/IsClosed.isCompact.txt), the theorem that a closed subset of a compact space is compact. From the Quill directory, run

```sh
./quill --trace IsClosed.isCompact
cat generated/IsClosed.isCompact.rules
```

> **Theorem (Compactness of a closed subset).** Let X be a compact topological space. Let s be a closed subset of X. Then s is compact.
>
> **Proof.** By definition, the whole space X is compact. We have s ⊆ X. A closed subset of a compact set is a compact set. Hence s is compact. ∎

The [generated file](generated/IsClosed.isCompact.rules) contains editable patterns for the missing concepts and inferences. Each section identifies the Lean declaration, source module and line. The existing rules still introduce X as a topological space and s as a subset of X. The new rules add the adjectives “compact” and “closed”.

### What runs before rendering

1. [Export.lean](Export.lean) writes the [proof tree](examples/IsClosed.isCompact.ir) and its Mathlib imports. For an imported predicate that unfolds to a universal quantifier, `Named` retains both its application and its expansion. A recognized structural reading such as `Surj` wins. Otherwise the name survives, so Quill can look up `IsCompact` without explaining filters.
2. [generate.ml](generate.ml) normalizes the tree using the selected handwritten vocabulary. It scans complete applications and missing inferences, including reasons in calculations, and requests each name once. It reads the heading and any citation titles from `theorems.tsv`. If the rules already cover the proof, the launcher skips Query and rule generation.
3. [Query.lean](Query.lean) looks up each requested name in `.lake/quill/predicates.tsv` first. For remaining names, including theorems and core operators, it reads the compiled modules on Lean's local search path. It preserves request order and skips the module import when the table answers the entire request.
4. The generator writes general patterns using captures. For example, `IsCompact` has two implicit arguments and one explicit set argument. Its generated rewrite retains the set, and its adjective attaches to that set. The generator checks sentence coverage again after adding expression rules. A short, plain theorem description can supply a reason. Other cases use the proof's premises and conclusion.
5. The [launcher](quill) invokes [render.ml](render.ml) with the original rules first and the extra file second. The renderer performs no Mathlib lookup and starts no subprocesses.

The predicate table covers public Mathlib declarations returning `Prop`, including propositions with no arguments. Query builds it from compiled Mathlib on first use and rebuilds it if the table is missing or `predicates.key` no longer matches the build. Run `./quill --trace IsClosed.isCompact` to see which lookups the table answers. For example, `predicates.tsv  IsCompact` records a hit.

The default output path is `generated/<theorem>.rules`. With `--ir`, the file name comes from the input tree. An existing file with Quill's generated header may be replaced. Move wording you want to keep to a handwritten file. The launcher refuses to replace an unmarked file and never merges new rules into `english.rules`, `Sets.rules` or `TopSpaces.rules`. Use `--generated-dir DIR` to change the destination. A previous run's files are only used when explicitly loaded or regenerated for the current proof.

### Replay and inspect

```sh
# Regenerate from the saved IR, without elaborating the original source.
./quill --ir examples/IsClosed.isCompact.ir

# Replay an existing generated module entirely offline.
ocaml render.ml --title 'Compactness of a closed subset' english.rules examples/IsClosed.isCompact.ir --extra generated/IsClosed.isCompact.rules

# Inspect the input to the local lookup and the original missing-rule error.
ocaml generate.ml scan english.rules examples/IsClosed.isCompact.ir
./quill --no-generate --ir examples/IsClosed.isCompact.ir
```

Use `--trace` for lookups and matched patterns, or `--dump` for the normalized tree. The output from `--no-generate` on this example is intentionally `quill: no math rule for (Const CompactSpace)`. For older IR without import comments, specify e.g. `--module Mathlib.Topology.Compactness.Compact` or use a project containing the full `Mathlib` module. Re-export older trees if unfolding erased the predicate you want to look up.

The launcher finds Quill's own Mathlib relative to the script, even when invoked from another directory. Relative input and rule paths use your current working directory. To use another built project, pass `--project DIR` or run Quill inside that project's `lake env`.

Additional examples include `isCompact_univ`, `IsCompact.image` and `IsClosed.preimage`. The last proof uses the forward direction of a named equivalence. The local proof [compact_preimage](examples/Compact.lean) combines two Mathlib lemmas with handwritten notation for inverse images.

`./quill isDomain_iff_noZeroDivisors_and_nontrivial` illustrates direct citations of equivalences. A direct citation establishes the whole statement `P ↔ Q` from the theorem's own premises. A forward or reverse application also takes evidence for one side. When a sequence of rewrites by equivalences closes the goal by reflexivity, the exporter keeps the cited proofs in order and marks the conclusion with `BySubstitution`. Use `--dump` to inspect those steps.

Generated prose is heuristic. Names, documentation and argument positions do not determine a unique English reading. Unknown declarations or unsupported proof forms can still fail. For example, `IsCompact.inter_right` contains a nested elimination that this exporter cannot yet encode.

## Topology and Mathlib

The saved [Continuous.comp proof](examples/Continuous.comp.ir) comes from the theorem imported by [examples/TopSpaces.lean](examples/TopSpaces.lean). Quill reads the declaration from Lean's environment. The example file does not restate its proof.

> **Theorem (Composition of continuous functions).** Let X, Y and Z be topological spaces. Let f : X → Y and g : Y → Z be continuous functions. Then g ∘ f is continuous.
>
> **Proof.** Let s be an arbitrary open subset of Z. By continuity of g, g⁻¹(s) is open. By continuity of f, f⁻¹(g⁻¹(s)) is open. Since (g ∘ f)⁻¹(s) = f⁻¹(g⁻¹(s)), the inverse image of every open set under g ∘ f is open. Thus g ∘ f is continuous. ∎

Inspect the normalized tree with `--dump`. Use `--trace` to see the source file, family and pattern for each rule that matched. The trace goes to standard error so the English can be saved separately.

```sh
ocaml render.ml TopSpaces.rules examples/Continuous.comp.ir --dump
ocaml render.ml english.rules examples/Continuous.comp.ir --trace
ocaml render.ml english.rules examples/preimage_inter.ir
ocaml render.ml english.rules examples/continuous_surj_comp.ir
```

To export a fresh proof, use the same launcher. It reads Quill's `lean-toolchain` and uses the standard `.lake/build/lib/lean` directories of the project and its packages.

```sh
./quill Continuous.comp
./quill --trace examples/TopSpaces.lean continuous_surj_comp
./quill Set.preimage_comp Sets.rules
sh tests/run.sh
```

Run `./test.sh` or `sh tests/run.sh` to print each example's statement and proof once. To save the translations while watching the test progress in the terminal, run `./test.sh > proofs.txt`. Progress goes to standard error.

The tests automatically include live translations when the local Mathlib build is installed. They check the handwritten examples below and the generated compactness examples above. Without Mathlib, the test script still checks the self-contained Lean examples and saved trees. Set `QUILL_MATHLIB_PROJECT` to test another project explicitly.

The final group in [tests/run.sh](tests/run.sh) runs a fixed selection of Mathlib theorems by name. For each one, it checks part of the statement, the inferences used during rendering and the conclusion at the end of the proof. The tests allow the notation to change as the vocabulary improves. Some operators still appear as Lean calls in the English.

| Area | Mathlib theorem | What it says |
| --- | --- | --- |
| Algebra | `add_assoc` | Addition is associative in an additive semigroup. |
| Number theory | `Nat.prime_eq_prime_of_dvd_pow` | If a prime divides a power of another prime, the primes are equal. |
| Order theory | `lt_trans` | Strict inequality is transitive. |
| Graph theory | `SimpleGraph.Adj.ne` | Adjacent vertices of a simple graph are distinct. |
| Linear algebra | `Submodule.add_mem` | A submodule is closed under addition. |
| Metric geometry | `dist_triangle` | Distances in a pseudometric space satisfy the triangle inequality. |
| Measure theory | `IsCompact.measurableSet` | In a Hausdorff space where open sets are measurable, compact sets are measurable. |

The suite also checks the following topology and set examples.

| Source | Theorems |
| --- | --- |
| Mathlib, open sets | `isOpen_univ`, `IsOpen.inter`, `isOpen_sUnion` |
| Mathlib, continuous functions | `Continuous.comp`, `continuous_id`, `IsOpen.preimage` |
| Mathlib, sets | `Set.preimage_comp`, `Set.preimage_inter` |
| [Local proofs](examples/TopSpaces.lean) and [their output](examples/TopSpaces.txt) | `open_preimage_comp`, `preimage_inter`, `continuous_surj_comp` |

### How the rule files work together

[english.rules](english.rules) is the default entry point. It includes `TopSpaces.rules`, which includes `Sets.rules`. You can also load `Sets.rules` alone for the function examples. Includes are expanded in place, relative to the including file. Each normalized path is loaded once. Cyclic includes are errors. Within each family the first matching pattern wins, so put a more specific rule before a general fallback.

The renderer uses one shared collection of rules throughout a proof. For example, one step of `Continuous.comp` becomes

```lisp
(Infer (Const IsOpen.preimage)
  (Continuous (Var f)) (Open (InvImage (Var g) (Var s)))
  (Open (InvImage (Var f) (InvImage (Var g) (Var s)))))
```

1. `TopSpaces.rules` recognizes the deduction and supplies “By continuity of {f}, {P} is open.”
2. To fill `{P}`, the renderer calls the `InvImage` rule in `Sets.rules` twice. This gives f⁻¹(g⁻¹(s)).
3. The closing step in `TopSpaces.rules` matches the composite and the two inverse images in the required order. It uses the same set notation to explain why the composite is continuous.

The exporter records the boundaries of the open-set argument as a `Block` with `Consider` and `Conclude` steps. The typeclass binder `[TopologicalSpace X]` refines the noun for X through the following rules.

```lisp
(structure (App (Const TopologicalSpace) ?X) ?X Space)
(noun Space "topological space" "topological spaces" "" "")
```

To add another subject, put its vocabulary in a new file, include the modules it needs, and add an include to `english.rules`. Start with `--dump`. If the required information is in the tree, try a rule first. Extend `Export.lean` when part of a checked expression or proof is missing. Extend `render.ml` for a new general operation such as refining a noun.

## Surjectivity and inverses

[`examples/More.lean`](examples/More.lean) contains the test proofs. [`examples/More.txt`](examples/More.txt) shows the complete output in source order. Only the earlier `backwards` exercise needs the extra symmetry rule.

| Theorem | What it proves |
| --- | --- |
| `surj_comp` | Composing two surjections gives a surjection. |
| `surj_of_comp` | If g ∘ f is surjective, so is g. |
| `surj_of_right_inverse` | A function with a right inverse is surjective. |
| `inj_of_left_inverse` | A function with a left inverse is injective. |
| `right_inverse_of_surjective` | A left inverse of a surjection is also a right inverse. |
| `inverse_unique` | Any left inverse and right inverse of the same function agree at each point. |
| `left_inverse_comp` | Left inverses compose in reverse order. |

For example, `./quill examples/More.lean surj_comp` produces the following proof.

> **Proof.** Let z be an element of C. Since g is surjective, choose y ∈ B with g(y) = z. Since f is surjective, choose x ∈ A with f(x) = y. Then g(f(x)) = g(y) = z. Thus x is a preimage of z under g ∘ f. ∎

To inspect the choices, equality links and final witness with the compiled renderer, run these commands from the project directory.

```sh
ocamlopt -o render render.ml
lean --run Export.lean examples/More.lean surj_comp proof.ir
./render english.rules proof.ir --dump
./render english.rules proof.ir
```

## What language are we compiling?

There are two inputs. A mathematician writes ordinary Lean. The person designing the English writes patterns in the relevant `.rules` file. They can work independently.

| Stage | Data | Responsibility |
| --- | --- | --- |
| `Resolve.lean` or the Lean front end | A Mathlib declaration name or a Lean source file | Find the owning module for a Mathlib theorem or elaborate a local file |
| `Export.lean` | A tree of binders, hypotheses, goals and deductions | Expose the types of proof premises and conclusions in a small interchange format |
| `generate.ml` and `Query.lean` | Uncovered constants, local declaration metadata and generated rules | Supply vocabulary missing from the selected rule set |
| `render.ml` and the included rule files | Mathematical concepts and entities | Recognize patterns, attach adjectives, merge introductions, express inferences |
| English | A theorem and a proof paragraph | Human review |

Use the following commands to see the two intermediate forms. The final option shows the tree after the mathematical rewrites.

```sh
lean --run Export.lean examples/Composition.lean inj_comp proof.ir
cat proof.ir
ocaml render.ml english.rules proof.ir --dump
```

You can also compile the OCaml renderer to bytecode with `ocamlc -o render render.ml`, then run `./render english.rules proof.ir`. The shell launcher uses the interpreter so edits are always picked up.

## A walk through a single deduction

In `examples/Composition.lean`, the proof starts with `intros x y h` and uses `exact hg _ _ h` to establish an intermediate equality. Lean fills the holes with `f x` and `f y`. The exporter walks the checked application, following its proof arguments before it records the conclusion. It keeps a local hypothesis's type so the character sequence `hg` carries no special meaning.

After rewriting, the deduction looks like this.

```lisp
(Infer (Inj (Var g))
  (Eq (App (Var g) (App (Var f) (Var x)))
      (App (Var g) (App (Var f) (Var y))))
  (Eq (App (Var f) (Var x))
      (App (Var f) (Var y))))
```

This rule describes a single cancellation.

```lisp
(sentence (Infer (Inj ?f) (Eq (App ?f ?x) (App ?f ?y)) (Eq ?x ?y))
          "By injectivity of {f}, {x} = {y}.")
```

The matcher binds `?f` to the tree for g, `?x` to the tree for f(x), and `?y` to the tree for f(y). Repeating a variable checks that the subtrees are identical. Rendering the captures produces “By injectivity of g, f(x) = f(y).” The next application of the same rule binds `?f` to f.

## The rule language

Parentheses form a tree. Tokens such as `Inj` are literal node names. A token starting with `?` binds a subtree. Double quotes enclose a template, with `{name}` for a rendered capture. The reader accepts UTF-8 and line comments beginning with a semicolon. This prototype has no string escapes. The first matching rule within a family wins.

| Form | Effect |
| --- | --- |
| `(include "file.rules")` | Load rules at this position, resolving the path relative to this file. |
| `(rewrite pattern replacement)` | Try the outermost node first. Normalize a replacement recursively. When children change, retry the parent so a rule can use another module's result. |
| `(noun pattern singular plural signature accessory)` | Build an entity from a data binder. The final four fields are quoted strings. An empty string omits a signature or accessory. |
| `(structure pattern carrier noun)` | Replace the noun of a previously introduced carrier when a matching structure is declared. |
| `(adjective pattern subject word)` | Attach a property from a hypothesis to a previously introduced entity. Otherwise state the hypothesis explicitly. |
| `(math pattern template)` | Render a mathematical expression. |
| `(sentence pattern template)` | Explain a goal, assumption, existing fact or inference. |
| `(reason pattern template)` | Cite a justification within a calculation. An empty template leaves the equality visible without a separate citation. |

### Recognizing injectivity

The Lean side expands predicates whose weak-head normal form is universally quantified. `All` names its bound variable by depth. Renaming x to a in the definition therefore leaves the structure unchanged. The term `Arrow` represents a nondependent function type, including implication between propositions.

```lisp
(rewrite (All ?x ?A (All ?y ?A
           (Arrow (Eq (App ?f ?x) (App ?f ?y)) (Eq ?x ?y))))
         (Inj ?f))
```

This is the entire definition of the concept of injectivity in the translator. The same structural rule handles the explicit parameters of `injective` and the implicit parameters of `LeftCancel` in the second example. It recognizes a specific shape, without trying to prove arbitrary logical equivalences.

### Finding preimages and identifying inverses

The outermost rewrite recognizes `∀ y, ∃ x, f x = y` as `Surj f`. A single existential of the form `∃ x, f x = y` becomes `Preimage f y`. Opening the existential with `obtain` or `Exists.elim` introduces a `Choose` step in a nested `Block`. Constructing one with `Exists.intro` records the actual `Witness`, which can be an expression such as `g y`.

The identity g(f(x)) = x says both that g is a left inverse of f and that f is a right inverse of g. For predicates applied to two functions, `Relation` records their order alongside the unfolded identity. The rules compare those arguments with the order of application in the identity. This preserves the direction intended by `LeftInverse g f` and `RightInverse g f` even when both functions have the same type.

For equality proofs using `calc` or `Eq.trans`, the exporter groups the links and their justifications. The renderer compares adjacent endpoints after rewriting, joins matching links and cites each distinct reason once. Here `Eq.symm` can reverse a link within a calculation. The standalone symmetry sentence remains a separate exercise below.

### Turning separate binders into one entity

```lisp
(noun (Arrow ?a ?b) "function" "functions" "{a} → {b}" "")
(adjective (Inj ?f) ?f "injective")
(noun (Var ?a) "element" "elements" "" "of {a}")
```

The OCaml record `entity` holds a name, signature, singular and plural nouns, adjectives and an accessory. The declaration for f creates the record. The hypothesis hf adds an adjective to that same record. Delaying the prose until all hypotheses have been processed lets the renderer combine f and g into a single introduction, with separate signatures. In the proof, “of α” is an accessory shared by x and y.

### Adding an inference without touching the compiler

Try `sh quill examples/More.lean backwards`. Lean accepts the proof, then Quill reports a missing sentence rule. Inspect the reported tree and add the following rule from `examples/symmetry.rule`.

```lisp
(sentence (Infer (Const Eq.symm) (Eq ?x ?y) (Eq ?y ?x))
          "By symmetry of equality, {y} = {x}.")
```

```sh
printf '%s\n' '(include "english.rules")' '(include "examples/symmetry.rule")' > extended.rules
sh quill examples/More.lean backwards extended.rules
```

The theorem now ends with “By symmetry of equality, y = x.” This example uses a global lemma identified by its qualified name. The injectivity example uses a local hypothesis identified by its mathematical content.

## Scope and next steps

- Supply a named theorem. For a namespace use its qualified name. Imports need the project's Lean search path and a compatible toolchain.
- The topology vocabulary covers a first group of open-set and continuity arguments. It supports a single topology per named carrier. Other Mathlib proofs can use different proof shapes and additional concepts even when their statements look similar.
- The prototype handles the demonstrated fragment of functions, equality chains, preimages, one-sided inverses, conjunction, introductions, local facts and nested applications. Existential prose is specific to preimages. Duplicate printed binder names are rejected. The adapter omits universe levels and specializes a few core expression forms.
- The exporter accepts proofs that depend on Lean's standard `Quot.sound`, `propext` and `Classical.choice` axioms. It records these dependencies in an IR comment that the renderer skips. Proofs depending directly or indirectly on `sorry` or any other axiom are rejected. A successful export may still require new rules to produce English.
- The intermediate representation is lossy. The proof object tells us what was applied. It does not preserve every source tactic, original name or location. Missing sentence rules cause an error. A user-written template can still say something false. Lean checks the input, and the English needs independent review.
- For a larger system, preserve stable local IDs, support branching proof blocks, and use Lean's InfoTree for source ranges and intermediate goals. Add concept rules for specific domains before trying to summarize whole proofs. An informative next exercise is explaining a proof by cases where the hypotheses of each branch disappear after that branch closes.

## Sources

The example adapts Kyle Miller's [2024 UCSC talk, especially slides 48–66](https://kmill.github.io/informalization/ucsc_cse_talk.pdf#page=48) and [2023 Cambridge talk, slide 52](https://europroofnet.github.io/_pages/WG4/Cambridge23/miller.pdf#page=52). The standalone definition makes the point arguments explicit. The complete English paragraph is Quill's reconstruction. The rule syntax and implementation are original to this prototype. See also the Lean reference on [tactic proofs](https://lean-lang.org/doc/reference/latest/Tactic-Proofs/).
