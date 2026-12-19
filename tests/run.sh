#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
d=$(mktemp -d "${TMPDIR:-/tmp}/quill-tests.XXXXXXXX")
trap 'rm -rf "$d"' EXIT
trap 'exit 1' HUP INT TERM
# Print each translation once, omitting duplicate replays and synthetic fixtures.
# Keep progress on stderr so ./test.sh > proofs.txt saves just the mathematics.
show_proofs () {
  cat "$1"
  printf '\n'
}
progress () {
  printf '%s\n' "$1" >&2
}
expect_failure () {
  pattern=$1
  shift
  if "$@" >"$d/out" 2>"$d/log"; then
    echo "expected failure: $*" >&2; exit 1
  fi
  grep -F "$pattern" "$d/log" >/dev/null || { cat "$d/log" >&2; exit 1; }
  test ! -s "$d/out"
}
./quill examples/Composition.lean inj_comp >"$d/out"
show_proofs "$d/out"
diff -u examples/Composition.txt "$d/out" >&2
ocaml render.ml english.rules examples/Composition.ir >"$d/replay"
diff -u "$d/out" "$d/replay" >&2
progress "ok 1-2: composition and offline replay"

./quill examples/More.lean chain >"$d/chain.txt"
grep -F 'By injectivity of w, v(u(a)) = v(u(b)). By injectivity of v, u(a) = u(b). By injectivity of u, a = b.' "$d/chain.txt" >/dev/null
progress "ok 3: three functions, renamed predicate, implicit arguments, nested proof"

./quill examples/More.lean twice >"$d/twice.txt"
grep -F 'Combining p and q gives (p and q). Combining (p and q) and (p and q)' "$d/twice.txt" >/dev/null
progress "ok 4: shared have and conjunction"

./quill examples/More.lean specialize >"$d/specialize.txt"
grep -F 'Let u : A → B be an injective function.' "$d/specialize.txt" >/dev/null
progress "ok 5: singular noun and article"

lean --run Export.lean examples/More.lean backwards "$d/sym.ir"
expect_failure 'no sentence rule' ocaml render.ml english.rules "$d/sym.ir"
printf '(include "%s/english.rules")\n(include "%s/examples/symmetry.rule")\n' \
  "$PWD" "$PWD" >"$d/extended.rules"
ocaml render.ml "$d/extended.rules" "$d/sym.ir" >"$d/backwards.txt"
grep -F 'By symmetry of equality, y = x.' "$d/backwards.txt" >/dev/null
progress "ok 6-7: unsupported inference and extension via one rule"

sed 's/By injectivity of {f},/Cancelling {f} gives/' Sets.rules >"$d/style.rules"
ocaml render.ml "$d/style.rules" examples/Composition.ir >"$d/out"
grep -F 'Cancelling g gives f(x) = f(y). Cancelling f gives x = y.' "$d/out" >/dev/null
progress "ok 8: changing prose without changing either program"

printf '%s\n' 'theorem broken (p : Prop) : p := True.intro' >"$d/bad.lean"
expect_failure 'error:' ./quill "$d/bad.lean" broken
printf '%s\n' 'theorem incomplete (p : Prop) : p := by sorry' >"$d/gap.lean"
expect_failure 'depends on sorry' ./quill "$d/gap.lean" incomplete
progress "ok 9-10: rejection of invalid and unfinished proofs"

# Rename the predicate, replace tactic syntax, add misleading text in a comment.
sed -e 's/injective/oneToOne/g' -e 's/hf/inner/g' -e 's/hg/outer/g' \
    -e '/^  intros/,$d' examples/Composition.lean >"$d/variant.lean"
printf '%s\n' '  -- have key : False := by sorry' '  exact fun x y h => inner x y (outer _ _ h)' >>"$d/variant.lean"
./quill "$d/variant.lean" inj_comp >"$d/out"
diff -u examples/Composition.txt "$d/out" >&2
progress "ok 11: proof term, renamed hypotheses, ignored comment"

# Check the entire statement and proof of every example, including the
# symmetry exercise with its extra rule. Keep the order of More.lean.
new_proofs="surj_comp surj_of_comp surj_of_right_inverse inj_of_left_inverse
right_inverse_of_surjective inverse_unique left_inverse_comp"
for theorem in $new_proofs; do
  ./quill examples/More.lean "$theorem" >"$d/$theorem.txt"
done
for theorem in chain twice backwards specialize $new_proofs; do
  if [ "$theorem" != chain ]; then printf '\n'; fi
  cat "$d/$theorem.txt"
done >"$d/More.txt"
show_proofs "$d/More.txt"
diff -u examples/More.txt "$d/More.txt" >&2
progress "ok 12: complete English output for all theorems in More.lean"

# Names alone should not determine which inverse identity holds.
sed -e 's/RightInverse/SectionOf/g' -e 's/LeftInverse/RetractionOf/g' \
    -e 's/Surjective/Onto/g' examples/More.lean >"$d/renamed.lean"
./quill "$d/renamed.lean" right_inverse_of_surjective >"$d/out"
diff -u "$d/right_inverse_of_surjective.txt" "$d/out" >&2
progress "ok 13: structural recognition after renaming predicates"

cat >"$d/broken.ir" <<'EOF'
(Theorem broken (Goal (Eq (Var a) (Var d)))
  (Calculation
    (Link (Eq (Var a) (Var b)) (Given (Eq (Var a) (Var b))))
    (Link (Eq (Var c) (Var d)) (Given (Eq (Var c) (Var d))))))
EOF
expect_failure 'disconnected equality chain' ocaml render.ml english.rules "$d/broken.ir"
progress "ok 14: reject a broken chain of equalities"

# Use an explicit existential premise and a compound witness.
cat >"$d/preimage.lean" <<'EOF'
theorem transfer {A B C : Type} (f : A → B) (g : B → C) (z : C)
    (h : ∃ x, (g ∘ f) x = z) : ∃ y, g y = z :=
  Exists.elim h fun x hx => Exists.intro (f x) hx
EOF
./quill "$d/preimage.lean" transfer >"$d/out"
show_proofs "$d/out"
grep -F 'Choose x ∈ A with g(f(x)) = z. Thus f(x) is a preimage of z under g.' "$d/out" >/dev/null
progress "ok 15: preimage hypothesis and explicit existential elimination"

ocaml render.ml Sets.rules examples/Composition.ir >"$d/plain.txt"
diff -u examples/Composition.txt "$d/plain.txt" >&2
expect_failure 'no noun rule' ocaml render.ml Sets.rules examples/Continuous.comp.ir
root=$PWD
(cd "$d" && ocaml "$root/render.ml" --title 'composition of continuous functions' "$root/english.rules" \
  "$root/examples/Continuous.comp.ir" --trace) >"$d/comp.txt" 2>"$d/trace"
show_proofs "$d/comp.txt"
diff -u examples/Continuous.comp.txt "$d/comp.txt" >&2
grep -F 'TopSpaces.rules  sentence  (Consider ' "$d/trace" >/dev/null
grep -F 'Sets.rules  math  (InvImage ' "$d/trace" >/dev/null
grep -F 'TopSpaces.rules  sentence  (ContinuousByPreimage ' "$d/trace" >/dev/null
progress "ok 16: standalone Sets and cross-module rendering from another directory"

local_proofs="open_preimage_comp preimage_inter continuous_surj_comp"
for theorem in $local_proofs; do
  if [ "$theorem" != open_preimage_comp ]; then printf '\n'; fi
  ocaml render.ml TopSpaces.rules "examples/$theorem.ir"
done >"$d/top.txt"
show_proofs "$d/top.txt"
diff -u examples/TopSpaces.txt "$d/top.txt" >&2
progress "ok 17: continuity, open intersections and surjections in one vocabulary"

# Override one set template. The change must propagate through both of the
# topology sentences and the nested expression in the concluding equality.
cat >"$d/override.rules" <<EOF
(math (InvImage (Var ?f) ?U) "preimage({f}, {U})")
(include "$PWD/TopSpaces.rules")
(include "$PWD/./Sets.rules")
EOF
ocaml render.ml "$d/override.rules" examples/Continuous.comp.ir >"$d/custom.txt"
grep -F 'By continuity of g, preimage(g, s) is open.' "$d/custom.txt" >/dev/null
grep -F 'Since (g ∘ f)⁻¹(s) = preimage(f, preimage(g, s))' "$d/custom.txt" >/dev/null
progress "ok 18: set notation overridden inside the topology proof"

printf '%s\n' '(include "b.rules")' >"$d/a.rules"
printf '%s\n' '(include "./a.rules")' >"$d/b.rules"
expect_failure 'cyclic rule include' ocaml render.ml "$d/a.rules" examples/Composition.ir
printf '%s\n' '(include "missing.rules")' >"$d/b.rules"
expect_failure 'missing.rules' ocaml render.ml "$d/a.rules" examples/Composition.ir
progress "ok 19: cyclic and missing imports report errors"

sed '/(Param inst_3 /p' examples/Continuous.comp.ir >"$d/two.ir"
expect_failure 'multiple structures on X' ocaml render.ml TopSpaces.rules "$d/two.ir"
progress "ok 20: no silent merging of distinct topologies on one carrier"

# Classical.em depends transitively on all three standard Lean axioms.
cat >"$d/axioms.lean" <<'EOF'
theorem classicalExample (p : Prop) : p ∨ ¬p := Classical.em p
axiom extraAssumption : True
theorem usesExtra : True := extraAssumption
EOF
lean --run Export.lean "$d/axioms.lean" classicalExample "$d/classical.ir"
for ax in Quot.sound propext Classical.choice; do
  grep '^; axioms ' "$d/classical.ir" | grep -F "$ax" >/dev/null
done
ocaml render.ml english.rules "$d/classical.ir" --dump >"$d/classical.dump"
grep -F '(Infer (Const Classical.em)' "$d/classical.dump" >/dev/null
expect_failure 'unsupported axioms: [extraAssumption]' ./quill "$d/axioms.lean" usesExtra
progress "ok: accept standard Lean axioms and reject an extra axiom"

# The ordinary renderer remains strict. Replay the same proof with a
# generated module, without loading Lean or Mathlib.
compact=examples/IsClosed.isCompact.ir
expect_failure 'no math rule for (Const CompactSpace)' ./quill --no-generate --ir "$compact"
ocaml render.ml --title 'compactness of a closed subset' english.rules "$compact" \
  --extra generated/IsClosed.isCompact.rules >"$d/out"
show_proofs "$d/out"
diff -u examples/IsClosed.isCompact.txt "$d/out" >&2
ocaml generate.ml scan english.rules "$compact" >"$d/request"
test "$(grep -xc 'IsCompact' "$d/request")" -eq 1
grep -x 'IsCompact.of_isClosed_subset' "$d/request" >/dev/null
if grep -Ex 'TopologicalSpace|Filter|ClusterPt' "$d/request" >&2; then exit 1; fi
printf '(include "%s/english.rules")\n(include "%s/generated/IsClosed.isCompact.rules")\n' \
  "$PWD" "$PWD" >"$d/full.rules"
ocaml generate.ml scan "$d/full.rules" "$compact" >"$d/already"
test ! -s "$d/already"
progress "ok: strict mode, generated replay, unique lookups and complete coverage"

# A different declaration name and different local variables.
# Legacy catalogs with six columns remain readable.
cat >"$d/other.ir" <<'EOF'
; import Mathlib.Topology.Defs.Basic
(Theorem test (Param X Type) (Param S (App (Const Set) (Var X)))
 (Hyp h (App (App (App (Const IsClopen) (Var X)) (Var i)) (Var S)))
 (Goal (App (App (App (Const IsClopen) (Var X)) (Var i)) (Var S)))
 (Given (App (App (App (Const IsClopen) (Var X)) (Var i)) (Var S))))
EOF
printf 'IsClopen\tMathlib.Topology.Defs.Basic:100\tpredicate\tiie\t-\t\n' >"$d/index"
ocaml generate.ml emit english.rules "$d/other.ir" "$d/index" >"$d/other.rules"
ocaml render.ml english.rules "$d/other.ir" --extra "$d/other.rules" >"$d/out"
grep -F 'Let S be a clopen subset of X. Then S is clopen.' "$d/out" >/dev/null
printf '(math (Auto.IsClopen ?s) "{s} is both closed and open")\n(include "%s/english.rules")\n' \
  "$PWD" >"$d/authored.rules"
ocaml render.ml "$d/authored.rules" "$d/other.ir" --extra "$d/other.rules" >"$d/out"
grep -F 'Then S is both closed and open.' "$d/out" >/dev/null
progress "ok: generation from declaration metadata and handwritten precedence"

# Label generation preserves the module, mask and documentation columns.
printf '# declaration\tmodule\nadd_assoc\tMathlib.Test\nSomeClass.mapFoo.eq_1\tMathlib.Test\n' >"$d/raw"
ocaml names.ml "$d/raw" "$d/titles"
grep -Fx "$(printf 'add_assoc\tMathlib.Test\tassociativity of addition')" "$d/titles" >/dev/null
grep -F 'defining equation 1 for some class map foo' "$d/titles" >/dev/null
printf '# declaration\tlocation\tkind\tmask\tvia\tdoc\nNoZeroDivisors\tMathlib.Test:1\tpredicate\teii\t-\tTest.\n' >"$d/raw"
ocaml names.ml "$d/raw" "$d/predicates"
grep -Fx "$(printf 'NoZeroDivisors\tMathlib.Test:1\thas no zero divisors\tpredicate\teii\t-\tTest.')" "$d/predicates" >/dev/null
printf 'IsClopen\tMathlib.Test:1\tis open and closed\tpredicate\tiie\t-\t\n' >"$d/custom.tsv"
ocaml generate.ml emit english.rules "$d/other.ir" "$d/custom.tsv" >"$d/from-column.rules"
ocaml render.ml english.rules "$d/other.ir" --extra "$d/from-column.rules" >"$d/out"
grep -F 'Then S is open and closed.' "$d/out" >/dev/null
progress "ok: natural language column generation and edited predicate wording"

# Small custom index checks the heading and the reason in an equality chain.
mkdir -p "$d/index-test/.lake/quill"
cp render.ml generate.ml "$d/index-test/"
printf '# declaration\tmodule\tnatural_language\ndemo\tMathlib.Test\tregrouping terms\nadd_assoc\tMathlib.Test\tthe associative law for addition\n' >"$d/index-test/.lake/quill/theorems.tsv"
cat >"$d/chain.ir" <<'EOF'
; import Mathlib.Test
(Theorem demo (Goal (Eq (Var x) (Var y)))
 (Calculation (Link (Eq (Var x) (Var y))
   (Infer (Const add_assoc) (Eq (Var x) (Var y))))))
EOF
printf 'add_assoc\tMathlib.Test:1\t\tlemma\t\t-\t\n' >"$d/chain.tsv"
(
  vocab="$PWD/english.rules"
  cd "$d/index-test"
  export QUILL_WORK="$d"
  ocaml generate.ml scan "$vocab" "$d/chain.ir" >"$d/request"
  ocaml generate.ml emit "$vocab" "$d/chain.ir" "$d/chain.tsv" >"$d/chain.rules"
  ocaml render.ml --title "$(cat "$d/title")" "$vocab" "$d/chain.ir" --extra "$d/chain.rules" >"$d/chain.out"
)
grep -F 'Theorem (Regrouping terms).' "$d/chain.out" >/dev/null
grep -F 'Since we can apply the associative law for addition, x = y.' "$d/chain.out" >/dev/null
progress "ok: edited theorem title and calculation reason"

# Direct use proves the equivalence itself. Using a direction also needs
# evidence for the corresponding side. Keep the same premise check for both.
cat >"$d/iff.ir" <<'EOF'
(Theorem test
  (Infer (Const criterion) (Var h) (App (App (Const Iff) (Var P)) (Var Q)))
  (Infer (Forward (Const criterion)) (Var h) (Var P) (Var Q))
  (Infer (Reverse (Const criterion)) (Var h) (Var Q) (Var P))
  (Infer (Const criterion) (Var missingPremise))
  (Infer (Forward (Const criterion)) (Var h) (Var missingEvidence)))
EOF
printf 'criterion\tMathlib.Test:1\tiff\tp\t-\t\nIff\tInit.Core:1\tpredicate\tee\t-\t\n' >"$d/iff.index"
ocaml generate.ml emit english.rules "$d/iff.ir" "$d/iff.index" >"$d/iff.rules"
test "$(grep -c '^(sentence ' "$d/iff.rules")" -eq 3
grep -F '(Infer (Const criterion) ?h1 ?result)' "$d/iff.rules" >/dev/null
for direction in Forward Reverse; do
  grep -F "(Infer ($direction (Const criterion)) ?h1 ?h2 ?result)" "$d/iff.rules" >/dev/null
done
progress "ok: direct and directional equivalence citations with premises"

if [ -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ] || [ -n "${QUILL_MATHLIB_PROJECT:-}" ]; then
  with_mathlib () {
    if [ -n "${QUILL_MATHLIB_PROJECT:-}" ]; then
      ./quill --project "$QUILL_MATHLIB_PROJECT" "$@"
    else
      ./quill "$@"
    fi
  }
  mathlib_proof () {
    with_mathlib --generated-dir "$d/known" "$@"
  }
  mathlib_proof --trace Continuous.comp >"$d/live.txt" 2>"$d/trace"
  grep -Fx 'import  Mathlib.Topology.Continuous' "$d/trace" >/dev/null
  diff -u examples/Continuous.comp.txt "$d/live.txt" >&2
  for theorem in $local_proofs; do
    if [ "$theorem" != open_preimage_comp ]; then printf '\n'; fi
    mathlib_proof examples/TopSpaces.lean "$theorem"
  done >"$d/live.txt"
  diff -u examples/TopSpaces.txt "$d/live.txt" >&2
  progress "ok 21: live Mathlib Continuous.comp and all proofs in TopSpaces.lean"
  check_import () {
    mathlib_proof "$1" >"$d/live.txt"
    show_proofs "$d/live.txt"
    grep -F "Theorem ($3)." "$d/live.txt" >/dev/null
    grep -F "$2" "$d/live.txt" >/dev/null
  }
  check_import IsOpen.inter 'The intersection s ∩ t is open' 'Intersection of open sets'
  check_import IsOpen.preimage 'By continuity of f, f⁻¹(t) is open.' 'Openness of a continuous preimage'
  check_import isOpen_univ 'The whole space X is open by definition.' 'Openness of the whole space'
  check_import isOpen_sUnion 'Suppose every member of s is open. Then ⋃s is open.' 'Unions of open sets'
  check_import continuous_id 'the identity map on X is continuous.' 'Continuity of the identity map'
  mathlib_proof --trace Set.preimage_comp Sets.rules >"$d/live.txt" 2>"$d/trace"
  show_proofs "$d/live.txt"
  grep -Fx 'import  Mathlib.Data.Set.Image' "$d/trace" >/dev/null
  grep -F '(g ∘ f)⁻¹(s) = f⁻¹(g⁻¹(s))' "$d/live.txt" >/dev/null
  check_import Set.preimage_inter 'f⁻¹(s ∩ t) = f⁻¹(s) ∩ f⁻¹(t)' 'Preimage of an intersection'
  # The generated additive counterpart of mul_assoc must resolve and export
  # even when the handwritten vocabulary has no addition rule.
  mathlib_proof --trace --no-generate --dump add_assoc >"$d/assoc.dump" 2>"$d/trace"
  grep -Fx 'import  Mathlib.Algebra.Group.Defs' "$d/trace" >/dev/null
  grep -F '(Infer (Const AddSemigroup.add_assoc)' "$d/assoc.dump" >/dev/null
  for name in IsClosed.isCompac IsCompact; do
    expect_failure "'$name' is not in the Mathlib theorem index" mathlib_proof "$name"
  done
  expect_failure 'is not a theorem' mathlib_proof --module Mathlib.Topology.Defs.Filter IsCompact
  test ! -d "$d/known"
  progress "ok 22: theorem lookup, generated proofs, custom rules, excluded names and module override"

  with_mathlib --trace --generated-dir "$d/auto rules" \
    IsClosed.isCompact >"$d/live.txt" 2>"$d/trace"
  diff -u examples/IsClosed.isCompact.txt "$d/live.txt" >&2
  grep -Fx 'import  Mathlib.Topology.Compactness.Compact' "$d/trace" >/dev/null
  grep -F 'lookup  IsCompact' "$d/trace" >/dev/null
  grep -Fx 'predicates.tsv  IsCompact' "$d/trace" >/dev/null
  grep -F 'IsClosed.isCompact.rules  sentence' "$d/trace" >/dev/null
  grep -F 'Mathlib.Topology.Defs.Filter' "$d/auto rules/IsClosed.isCompact.rules" >/dev/null
  with_mathlib --generated-dir "$d/auto rules" --ir "$compact" >"$d/replay"
  diff -u "$d/live.txt" "$d/replay" >&2
  with_mathlib --generated-dir "$d/auto rules" examples/Compact.lean IsClosed.isCompact >"$d/explicit"
  diff -u "$d/live.txt" "$d/explicit" >&2
  with_mathlib --generated-dir "$d/auto rules" \
    IsCompact.image >"$d/live.txt"
  show_proofs "$d/live.txt"
  grep -F 'Then f(s) is compact.' "$d/live.txt" >/dev/null
  grep -F 'f is continuous on s' "$d/live.txt" >/dev/null
  with_mathlib --generated-dir "$d/auto rules" \
    IsClosed.preimage >"$d/live.txt"
  show_proofs "$d/live.txt"
  grep -F 'Then f⁻¹(t) is closed.' "$d/live.txt" >/dev/null
  grep -F '(Forward (Const continuous_iff_isClosed))' "$d/auto rules/IsClosed.preimage.rules" >/dev/null
  with_mathlib --generated-dir "$d/auto rules" \
    examples/Compact.lean compact_preimage >"$d/live.txt"
  show_proofs "$d/live.txt"
  grep -F 'Since f is continuous and t is closed, it follows that f⁻¹(t) is closed.' "$d/live.txt" >/dev/null
  grep -F 'it follows that f⁻¹(t) is compact.' "$d/live.txt" >/dev/null
  progress "ok 23: live Mathlib lookup, rule generation, saved IR and continuous images"

  ring=isDomain_iff_noZeroDivisors_and_nontrivial
  with_mathlib --trace --generated-dir "$d/auto rules" "$ring" >"$d/live.txt" 2>"$d/trace"
  show_proofs "$d/live.txt"
  grep -Fx 'predicates.tsv  NoZeroDivisors' "$d/trace" >/dev/null
  grep -F "theorems.tsv  $ring  characterization of domains" "$d/trace" >/dev/null
  grep -F 'Let α be a ring. Then α is a domain if and only if (α has no zero divisors and α is nontrivial).' "$d/live.txt" >/dev/null
  grep -F 'α admits cancellation of nonzero factors' "$d/live.txt" >/dev/null
  # A mixed lookup must still find the core Iff connective and both Mathlib proofs.
  grep -F '; Iff  Init.' "$d/auto rules/$ring.rules" >/dev/null
  for lemma in isCancelMulZero_iff_noZeroDivisors isDomain_iff_cancelMulZero_and_nontrivial; do
    grep -F "(sentence (Infer (Const $lemma) ?result)" "$d/auto rules/$ring.rules" >/dev/null
  done
  grep -F 'if and only if' "$d/live.txt" >/dev/null
  grep -F 'By substitution,' "$d/live.txt" >/dev/null
  progress "ok 24: predicate table, core lookup and direct equivalence citations"

  # Use the same name-only path as ./quill THEOREM. These proofs finish by
  # stating their goal. Check that last step and the actual inferences used,
  # without requiring the current fallback notation for every operator.
  check_subject () (
    area=$1 theorem=$2 statement=$3
    shift 3
    progress "checking $area — $theorem"
    if ! with_mathlib --trace --generated-dir "$d/subjects" "$theorem" \
        >"$d/live.txt" 2>"$d/trace"; then
      cat "$d/trace" >&2
      return 1
    fi
    show_proofs "$d/live.txt"
    goal=$(sed -n 's/^Theorem (.*)\. .*Then \(.*\)\.$/\1/p' "$d/live.txt")
    if [ -z "$goal" ] || ! head -n 1 "$d/live.txt" | grep -F "$statement" >/dev/null ||
       ! grep '^Proof\. ' "$d/live.txt" | grep -F "$goal. ∎" >/dev/null; then
      echo "Expected '$statement' in the statement and the goal at the end of the proof" >&2
      cat "$d/live.txt" >&2
      return 1
    fi
    for step do
      if ! grep -F "sentence  (Infer $step " "$d/trace" >/dev/null; then
        echo "Missing proof step $step" >&2
        grep -F 'sentence  ' "$d/trace" >&2
        return 1
      fi
    done
  )
  check_subject 'Algebra' add_assoc 'Then ((a + b) + c) = (a + (b + c)).' \
    '(Const AddSemigroup.add_assoc)'
  check_subject 'Number theory' Nat.prime_eq_prime_of_dvd_pow 'Then p = q.' \
    '(Const Nat.Prime.dvd_of_dvd_pow)' '(Forward (Const Nat.prime_dvd_prime_iff_eq))'
  check_subject 'Order theory' lt_trans 'Transitivity of <' \
    '(Const le_of_lt)' '(Const lt_of_lt_of_le)'
  check_subject 'Graph theory' SimpleGraph.Adj.ne 'Let G be a simple graph' \
    '(Const SimpleGraph.ne_of_adj)'
  check_subject 'Linear algebra' Submodule.add_mem 'x + y' \
    '(Const AddMemClass.add_mem)'
  check_subject 'Metric geometry' dist_triangle 'Let x, y and z be elements of' \
    '(Const PseudoMetricSpace.dist_triangle)'
  check_subject 'Measure theory' IsCompact.measurableSet 'Then s is a measurable set.' \
    '(Const IsCompact.isClosed)' '(Const IsClosed.measurableSet)'
  progress "ok 25: Mathlib translations across seven mathematical areas"
else
  progress "skip: live Mathlib tests require a built Mathlib project"
fi
