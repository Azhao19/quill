(* Build editable English labels from Lean identifiers. These are display
   names, never substitutes for the propositions in the checked proof. *)

let lower c = 'a' <= c && c <= 'z'
let upper c = 'A' <= c && c <= 'Z'
let digit c = '0' <= c && c <= '9'
let join = String.concat " "

(* Split lowerCamelCase, UpperCamelCase, acronym boundaries and snake_case.
   Preserve primes, numeric suffixes and UTF-8 characters verbatim. *)
let words s =
  let n = String.length s and parts = ref [] and start = ref 0 in
  let flush i =
    if i > !start then begin
      let w = String.sub s !start (i - !start) in
      let w = if String.length w > 1 && String.for_all upper w then w
              else String.lowercase_ascii w in
      parts := w :: !parts
    end in
  String.iteri (fun i c ->
    if c = '_' || c = '.' then (flush i; start := i + 1)
    else if i > !start && upper c &&
      (lower s.[i-1] || digit s.[i-1] ||
       (upper s.[i-1] && i+1 < n && lower s.[i+1]))
    then (flush i; start := i)) s;
  flush n;
  List.rev !parts

let expand = function
  | "iff" -> "if and only if" | "imp" -> "implies"
  | "eq" -> "equals" | "ne" -> "not equal to"
  | "le" -> "less than or equal to" | "lt" -> "less than"
  | "ge" -> "greater than or equal to" | "gt" -> "greater than"
  | "mem" -> "membership" | "nonempty" -> "nonempty"
  | "assoc" -> "associativity" | "comm" -> "commutativity"
  | "comp" -> "composition" | "congr" -> "congruence"
  | "mul" -> "multiplication" | "add" -> "addition"
  | "sub" -> "subtraction" | "div" -> "division"
  | "neg" -> "negation" | "pow" -> "power" | "inv" -> "inverse"
  | "surj" -> "surjectivity" | "inj" -> "injectivity"
  | "ext" -> "extensionality" | "symm" -> "symmetry"
  | "refl" -> "reflexivity" | "trans" -> "transitivity"
  | "univ" -> "the whole space" | "inter" -> "intersection"
  | "finset" -> "finite set" | "nat" -> "natural number"
  | "int" -> "integer" | "bool" -> "Boolean"
  | "dvd" -> "divides" | "prod" -> "product" | "fun" -> "function"
  | "sq" -> "square" | "sqrt" -> "square root" | "succ" -> "successor"
  | "fst" -> "first projection" | "snd" -> "second projection"
  | "hom" -> "homomorphism" | "iso" -> "isomorphism" | "equiv" -> "equivalence"
  | "coe" -> "coercion" | "deriv" -> "derivative" | "alg" -> "algebra"
  | "abs" -> "absolute value" | "nonneg" -> "nonnegative"
  | "compl" -> "complement" | "const" -> "constant" | "id" -> "identity"
  | "def" -> "definition" | "mk" -> "constructor"
  | w -> w

let phrase ws = join (List.map expand ws)
let human s = phrase (words s)
let leaf s = List.hd (List.rev (String.split_on_char '.' s))

(* A predicate label normally follows its first explicit argument. *)
let predicate name mask =
  let arity = String.fold_left (fun n c -> if c = 'e' then n+1 else n) 0 mask in
  let ws = words (leaf name) in
  (* Abbreviations in predicates often stand for adjectives rather than
     the abstract nouns used in theorem titles. *)
  let phrase xs =
    let word = function
      | "inj" -> "injective" | "surj" -> "surjective" | "bij" -> "bijective"
      | "hom" -> "homomorphism" | "iso" -> "isomorphism"
      | "deriv" -> "derivative" | "bdd" -> "bounded" | "pt" -> "point"
      | "FG" -> "finitely generated" | "nodup" -> "without duplicates"
      | "symm" -> "symmetric" | "refl" -> "reflexive" | "trans" -> "transitive"
      | "hausdorff" -> "Hausdorff" | "lipschitz" -> "Lipschitz"
      | "borel" -> "Borel" | "noetherian" -> "Noetherian"
      | w -> expand w in
    let xs = match xs with
      | "uniform" :: ("continuous" | "equicontinuous" as adj) :: tail ->
          "uniformly" :: adj :: tail
      | "strict" :: "mono" :: tail -> "strictly" :: "increasing" :: tail
      | "strict" :: "anti" :: tail -> "strictly" :: "decreasing" :: tail
      | _ -> xs in
    join (List.map word xs) in
  let with_article xs =
    let text = phrase xs in
    match List.rev xs with
    | ("map" | "hom" | "iso" | "embedding" | "immersion" | "equivalence"
      | "inverse" | "ring" | "semiring" | "monoid" | "group" | "lattice"
      | "category" | "sheaf" | "ideal" | "element" | "basis" | "set"
      | "measure" | "cycle" | "bisimulation" | "sequence" | "complex"
      | "pushout" | "pullback" | "limit" | "colimit" | "product" | "coproduct"
      | "biproduct" | "kernel" | "cokernel" | "image" | "object" | "resolution"
      | "factorization" | "pair" | "property") :: _ ->
        let vowel = text <> "" && String.contains "aeiou" text.[0]
          && not (String.starts_with ~prefix:"uni" text) in
        (if vowel then "an " else "a ") ^ text
    | _ -> text in
  match name, arity, ws with
  | "RiemannHypothesis", _, _ -> "the Riemann hypothesis"
  | "FermatLastTheorem", _, _ -> "Fermat's last theorem"
  | "UnivLE", _, _ -> "universe inequality"
  | _, _, (["below"] | ["ibelow"]) -> human name
  | _, 0, _ -> phrase ws
  | "IsDomain", 1, _ -> "is a domain"
  | "IsCancelMulZero", 1, _ -> "admits cancellation of nonzero factors"
  | "IsLeftCancelMulZero", 1, _ -> "admits left cancellation of nonzero factors"
  | "IsRightCancelMulZero", 1, _ -> "admits right cancellation of nonzero factors"
  | "IsUnit", 1, _ -> "is a unit"
  | "IsEmpty", 1, _ -> "is empty"
  | "Subsingleton", 1, _ -> "has at most one element"
  | "NoMinOrder", 1, _ -> "has no minimal element"
  | "NoMaxOrder", 1, _ -> "has no maximal element"
  | "NoBotOrder", 1, _ -> "has no least element"
  | "NoTopOrder", 1, _ -> "has no greatest element"
  | "IsMulCommutative", 1, _ -> "has commutative multiplication"
  | "IsAddCommutative", 1, _ -> "has commutative addition"
  | "IsCancelMul", 1, _ -> "admits multiplicative cancellation"
  | "IsCancelAdd", 1, _ -> "admits additive cancellation"
  | "Function.IsFixedPt", 2, _ -> "fixes"
  | "Function.LeftInverse", 2, _ -> "is a left inverse of"
  | "Function.RightInverse", 2, _ -> "is a right inverse of"
  | "String.IsSuffix", 2, _ -> "is a suffix of"
  | "String.IsPrefix", 2, _ -> "is a prefix of"
  | "Set.Subset", 2, _ -> "is a subset of"
  | "Set.Mem", 2, _ -> "contains"
  | "IsCompl", 2, _ -> "is a complement of"
  | "Disjoint", 2, _ -> "is disjoint from"
  | "Associated", 2, _ -> "is associated to"
  | "Commute", 2, _ -> "commutes with"
  | ("IsCoprime" | "Coprime" | "Nat.Coprime"), 2, _ -> "is coprime to"
  | "MapsTo", 3, _ | "Set.MapsTo", 3, _ -> "maps"
  | _, 1, "has" :: (_ :: _ as rest) -> "has " ^ with_article rest
  | _, _, "no" :: (_ :: _ as rest) -> "has no " ^ phrase rest
  | _, 1, "is" :: (_ :: _ as rest) -> "is " ^ with_article rest
  | _, _, ("is" | "has" | "depends") :: _ -> phrase ws
  | _, 1, ["finite"; "type"] -> "is of finite type"
  | _, 1, ["finite"; "index"] -> "has finite index"
  | _, 1, ("preserves" | "reflects" | "supports") :: _ -> phrase ws
  | _, 1, _ ->
      let adj = match List.rev ws with
        | "space" :: (_ :: _ as rest) -> List.rev rest
        | _ -> ws in
      "is " ^ with_article adj
  | _, _, _ ->
      match List.rev ws with
      | ("on" | "at" | "within" | "of" | "in") :: _ -> "is " ^ phrase ws
      | _ -> phrase ws

(* These are titles, not hypotheses. Keep namespaces when the final
   component alone would lose the subject, especially for generated lemmas. *)
let theorem name =
  let ns, base = match List.rev (String.split_on_char '.' name) with
    | x :: xs -> String.concat "." (List.rev xs), x
    | [] -> "", name in
  let subject = function
    | "isDomain" -> "domains"
    | "isCancelMulZero" | "cancelMulZero" -> "cancellation of nonzero factors"
    | "noZeroDivisors" -> "the absence of zero divisors"
    | "nontrivial" -> "nontriviality"
    | "isOpen" -> "openness" | "isClosed" -> "closedness"
    | "isCompact" -> "compactness" | "continuous" -> "continuity"
    | "injective" -> "injectivity" | "surjective" -> "surjectivity"
    | "bijective" -> "bijectivity" | "mono" | "monotone" -> "monotonicity"
    | "compl" -> "complement" | "forall" -> "for all" | "exists" -> "there exists"
    | "sup" -> "supremum" | "inf" -> "infimum" | "const" -> "constant"
    | "card" -> "cardinality" | "coe" -> "coercion" | "smul" -> "scalar multiplication"
    | "hom" -> "homomorphism" | "id" -> "identity" | "iff" -> "equivalence"
    | "eq" -> "equality" | "ne" -> "inequality"
    | "nonneg" -> "nonnegativity" | "pos" -> "positivity"
    | "iUnion" -> "indexed union" | "sUnion" -> "union"
    | "iInter" -> "indexed intersection" | "sInter" -> "intersection"
    | s -> match words s with
      | "is" :: rest when rest <> [] -> "being " ^ phrase rest
      | "has" :: rest when rest <> [] -> "having " ^ phrase rest
      | "inst" :: rest when rest <> [] -> phrase rest ^ " instance"
      | ws -> phrase ws in
  let context = match ns with
    | "Set" -> "sets" | "Finset" -> "finite sets" | "List" -> "lists"
    | "Nat" -> "natural numbers" | "Int" -> "integers" | "Real" -> "real numbers"
    | "IsClosed" -> "closed sets" | "IsOpen" -> "open sets" | "IsCompact" -> "compact sets"
    | "NoZeroDivisors" -> "the absence of zero divisors"
    | _ -> match leaf ns with
      | ("Continuous" | "Injective" | "Surjective" | "Bijective" | "Measurable") as adj ->
          human adj ^ " functions"
      | _ -> join (List.map subject (String.split_on_char '.' ns)) in
  let qualify prep t = if ns = "" then t else t ^ prep ^ context in
  let about = qualify " of " and in_context = qualify " for " in
  let collection = function
    | "union" | "sUnion" -> "a union" | "inter" | "sInter" -> "an intersection"
    | "iUnion" -> "an indexed union" | "iInter" -> "an indexed intersection"
    | "image" -> "an image" | "preimage" -> "a preimage"
    | "compl" -> "a complement" | "singleton" -> "a singleton"
    | w -> subject w in
  (* Keep separators between snake_case clauses distinct from word
     boundaries inside a predicate such as noZeroDivisors. *)
  let rec clause given = function
    | [] -> []
    | "of" :: rest -> (if given then "and" else "given") :: clause true rest
    | a :: (("eq" | "ne" | "le" | "lt" | "ge" | "gt") as rel) :: b :: rest ->
        subject a :: expand rel :: clause given (b :: rest)
    | a :: rest -> subject a :: clause given rest in
  let label xs = join (clause false xs) in
  let parts = String.split_on_char '_' base |> List.filter ((<>) "") in
  match ns, parts with
  | "NoZeroDivisors", ["to"; "isDomain"] -> "nontrivial rings without zero divisors"
  | _, ["zero"; "add"] -> in_context "zero as a left identity for addition"
  | _, ["add"; "zero"] -> in_context "zero as a right identity for addition"
  | _, ["one"; "mul"] -> in_context "one as a left identity for multiplication"
  | _, ["mul"; "one"] -> in_context "one as a right identity for multiplication"
  | _, ["zero"; "mul"] -> in_context "multiplication by zero on the left"
  | _, ["mul"; "zero"] -> in_context "multiplication by zero on the right"
  | _, ["neg"; "add"; "cancel"] | _, ["add"; "neg"; "cancel"] ->
      in_context "cancellation of additive inverses"
  | _, ["sub"; "self"] -> in_context "subtracting an element from itself"
  | _, ["mul"; "add"] -> in_context "left distributivity of multiplication over addition"
  | _, ["add"; "mul"] -> in_context "right distributivity of multiplication over addition"
  | _, ["pow"; "add"] -> in_context "addition of exponents"
  | _, ["pow"; "succ"] -> in_context "increasing the exponent by one"
  | _, ["sq"; "nonneg"] -> in_context "nonnegativity of squares"
  | _, [("le" | "lt" | "ge" | "gt" as rel); ("refl" | "trans" | "antisymm" as law)] ->
      let symbol = match rel with "le" -> "≤" | "lt" -> "<" | "ge" -> "≥" | _ -> ">" in
      let law = if law = "antisymm" then "antisymmetry" else expand law in
      in_context (law ^ " of " ^ symbol)
  | "Continuous", ["add"] -> "continuity of a sum"
  | "Continuous", ["mul"] -> "continuity of a product"
  | "Continuous", ["sub"] -> "continuity of a difference"
  | "IsOpen", ["isClosed"; "compl"] -> "closedness of the complement of an open set"
  | "IsClosed", ["isOpen"; "compl"] -> "openness of the complement of a closed set"
  | "IsClosed", ["isCompact"] -> "compactness of a closed subset"
  | "IsCompact", ["image"] -> "compactness of a continuous image"
  | "IsCompact", ["of"; "isClosed"; "subset"] -> "compactness of a closed subset of a compact set"
  | ("IsClosed" | "IsOpen"), ["preimage"] ->
      subject (String.uncapitalize_ascii ns) ^ " of a continuous preimage"
  | ("IsClosed" | "IsOpen" | "IsCompact"), [("inter" | "union" as op)] -> about (expand op)
  | "Set", ["preimage"; "comp"] -> "preimage under a composition"
  | "Set", [("preimage" | "image" as op); ("injective" | "surjective" | "bijective" as prop)] ->
      subject prop ^ " of the " ^ op ^ " map"
  | "Set", [("preimage" | "image" as op); "id"] -> op ^ " under the identity map"
  | "Set", [("preimage" | "image" as op);
            ("union" | "inter" | "sUnion" | "sInter" | "iUnion" | "iInter"
             | "image" | "preimage" | "compl" | "singleton" as arg)] ->
      op ^ " of " ^ collection arg
  | _, ["mem"; arg] -> in_context ("membership in " ^ collection arg)
  | _, ["mem"; arg; "iff"] -> in_context ("criterion for membership in " ^ collection arg)
  | _, ["comp"] -> about "composition"
  | _, [p; "univ"] -> in_context (subject p ^ " of the whole space")
  | _, ["isOpen"; "sUnion"] -> "unions of open sets"
  | _, [p; "id"] -> in_context (subject p ^ " of the identity map")
  | _, ["injEq"] -> in_context "equality of constructor applications"
  | _, ["sizeOf"; "spec"] -> in_context "size formula"
  | _, ["eq"; "def"] -> in_context "defining equation"
  | _, ["eq"; i] when String.for_all digit i -> in_context ("defining equation " ^ i)
  | _, [op; ("assoc" | "comm" as law)] -> in_context (expand law ^ " of " ^ subject op)
  | _, [op; ("left" | "right" as side); "comm"] ->
      in_context (side ^ " commutativity of " ^ subject op)
  | _, [("ext" | "inj" | "refl" | "symm" | "trans" as law)] -> about (expand law)
  | _, ["ext"; "iff"] -> in_context "extensionality criterion"
  | _, "of" :: rest when ns <> "" -> context ^ " given " ^ label rest
  | _, "to" :: rest when ns <> "" -> label rest ^ " from " ^ context
  | _ ->
      let rec title left = function
        | [] -> label parts
        | "iff" :: rest when left <> [] ->
            let topic = label (List.rev left) in
            if rest = [] then "criterion for " ^ topic
            else "characterization of " ^ topic ^ " by " ^ label rest
        | x :: xs -> title (x :: left) xs in
      in_context (title [] parts)

let convert input output =
  if input = output then failwith "use a separate output file for the labeled index";
  let ch = open_in_bin input in
  Fun.protect ~finally:(fun () -> close_in ch) (fun () ->
    let header = input_line ch in
    let title = match header with
      | "# declaration\tmodule" -> (fun name _ -> theorem name)
      | "# declaration\tlocation\tkind\tmask\tvia\tdoc" ->
          (fun name -> function "predicate" :: mask :: _ -> predicate name mask
                              | _ -> failwith "invalid predicate row")
      | _ -> failwith ("unrecognized index header: " ^ header) in
    let out = open_out_bin output in
    Fun.protect ~finally:(fun () -> close_out out) (fun () ->
      let write a b label fields =
        output_string out (String.concat "\t" (a :: b :: label :: fields));
        output_char out '\n' in
      (match String.split_on_char '\t' header with
       | a :: b :: rest -> write a b "natural_language" rest
       | _ -> assert false);
      try while true do
        match String.split_on_char '\t' (input_line ch) with
        | name :: loc :: rest ->
            let label = String.trim (title name rest) in
            write name loc (if label = "" then human name else label) rest
        | _ -> failwith "invalid index row"
      done with End_of_file -> ()))

let () = match Array.to_list Sys.argv with
  | [_; input; output] -> convert input output
  | _ -> failwith "usage: ocaml names.ml INPUT.tsv OUTPUT.tsv"
