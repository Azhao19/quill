(* Pre-render pass. Share the renderer's reader, matcher and normalization
   without invoking its command-line entry point or translating the proof. *)
#load "unix.cma";;
Unix.putenv "QUILL_LIBRARY" "1";;
#use "render.ml";;

let lines path =
  let f = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in f) (fun () ->
    let rec next acc = match input_line f with
      | line -> next (line :: acc)
      | exception End_of_file -> List.rev acc in
    next [])

let proof rules input =
  match read input with
  | [t] -> normalize rules t
  | _ -> error "expected one proof tree in %s" input

(* Walk complete applications, never their partially applied prefixes. An
   ordinary App template still needs the name of the function it calls. *)
let rec spine args = function
  | Node [Atom "App"; f; x] -> spine (x :: args) f
  | head -> head, args

let covered rules kind value =
  List.exists (fun (_, (family, pat, _)) ->
    kind = family && (match pat with
      | Node [Atom "App"; Atom f; Atom x] when capture f && capture x -> false
      | _ -> Option.is_some (matches [] pat value))) rules

type gap = Expression of string * int | Inference of string * tree * string * int
let gaps ?(visible = fun _ args -> args) rules ir =
  let found = ref [] in
  let need item = if not (List.mem item !found) then found := item :: !found in
  let rec visit family t =
    let descend = visit family in
    match t with
    | Node [Atom "Param"; _; typ] when covered rules "structure" typ -> ()
    | Node (Atom ("Consider" | "Conclude" | "Choose") :: Node [Atom "Const"; _] :: args)
      when covered rules family t -> List.iter descend args
    | Node (Atom "Calculation" :: links) -> List.iter (visit "reason") links
    | Node (Atom "Infer" ::
            ((Node [Atom "Const"; Atom name] |
              Node [Atom ("Forward" | "Reverse"); Node [Atom "Const"; Atom name]]) as label) :: args) ->
        if not (covered rules family t) then
          need (Inference (name, label, family, List.length args - 1));
        List.iter descend args
    | Node (Atom ("App" | "Const") :: _) ->
        let head, args = spine [] t in
        (match head with
         | Node [Atom "Const"; Atom name] ->
             if not (covered rules "math" t || covered rules "math" head) then
               need (Expression (name, List.length args));
             List.iter descend (visible name args)
         | _ -> if head <> t then descend head; List.iter descend args)
    | Node xs -> List.iter descend xs
    | _ -> () in
  visit "sentence" ir;
  List.rev !found

(* Keep the renderer independent of the Mathlib indexes. Select just the
   heading and potential citations in this proof in one pass over the TSV. *)
let select_titles dir tree names =
  let file = ".lake/quill/theorems.tsv" in
  match tree with
  | Node (Atom "Theorem" :: Atom title :: _) when Sys.file_exists file ->
      let wanted = Hashtbl.create 32 in
      List.iter (fun n -> Hashtbl.replace wanted n ()) (title :: names);
      let input = open_in_bin file in
      let output = open_out_bin (Filename.concat dir "citations") in
      Fun.protect ~finally:(fun () -> close_in input; close_out output) (fun () ->
        try while Hashtbl.length wanted > 0 do
          let line = input_line input in
          match String.index_opt line '\t' with
          | None -> ()
          | Some i ->
              let name = String.sub line 0 i in
              if Hashtbl.mem wanted name then begin
                Hashtbl.remove wanted name;
                match String.split_on_char '\t' line with
                | [_; _; label] when String.trim label <> "" ->
                    if name = title then begin
                      let out = open_out_bin (Filename.concat dir "title") in
                      output_string out label;
                      close_out out
                    end;
                    Printf.fprintf output "%s\t%s\n" name label
                | _ -> ()
              end
        done with End_of_file -> ())
  | _ -> ()

let scan work rules input fallback =
  let imports = List.filter_map (fun line ->
    if String.starts_with ~prefix:"; import Mathlib" line then
      Some (String.sub line 2 (String.length line - 2)) else None) (lines input) in
  let imports = match imports, fallback with
    | [], Some name -> ["import " ^ name]
    | _ -> imports in
  let tree = proof rules input in
  let missing = gaps rules tree in
  let names = missing
    |> List.map (function Expression (n, _) | Inference (n, _, _, _) -> n)
    |> List.sort_uniq String.compare in
  if imports <> [] then begin
    Option.iter (fun dir ->
      let cited = List.filter_map (function
        | Inference (n, _, "reason", _) -> Some n
        | _ -> None) missing in
      select_titles dir tree cited) work;
    if names <> [] then List.iter print_endline (imports @ names)
  end

(* Lookup records come from Query.lean. Only declaration names, binder masks
   and conservative language patterns become executable rules. *)
type decl = { name : string; location : string; language : string; kind : string; mask : string;
              via_field : bool; doc : string }
(* Labels are plain text. Never treat user edits as rule syntax or captures. *)
let plain_label s =
  if String.exists (function '"' | '{' | '}' | '\r' | '\n' -> true | _ -> false) s
  then error "invalid punctuation in natural_language field: %s" s;
  String.trim s

let declaration citations line =
  let record name location language kind mask via doc =
    let language = Option.value ~default:language (List.assoc_opt name citations) in
    name, {name; location; language = plain_label language; kind; mask; via_field = (via = "field"); doc} in
  match String.split_on_char '\t' line with
  | [name; location; language; kind; mask; via; doc] ->
      record name location language kind mask via doc
  | [name; location; kind; mask; via; doc] -> record name location "" kind mask via doc
  | _ -> error "invalid declaration metadata"

let leaf n = List.hd (List.rev (String.split_on_char '.' n))
let strip_left k s = String.sub s k (String.length s - k)
let strip_right k s = String.sub s 0 (String.length s - k)
let words s =
  let buf = Buffer.create 20 in
  String.iteri (fun i c ->
    if i > 0 && c >= 'A' && c <= 'Z' && s.[i-1] >= 'a' && s.[i-1] <= 'z'
    then Buffer.add_char buf ' ';
    Buffer.add_char buf (Char.lowercase_ascii c)) s;
  Buffer.contents buf

let property d =
  let s = leaf d.name in
  if d.kind <> "predicate" then None
  else if d.language <> "" then
    (* Only adjectival phrases may be moved in front of a noun. *)
    if String.starts_with ~prefix:"is " d.language &&
       not (List.exists (fun p -> String.starts_with ~prefix:p d.language)
         ["is a "; "is an "; "is the "; "is of "]) &&
       (String.starts_with ~prefix:"Is" s || String.ends_with ~suffix:"Space" s)
    then Some (strip_left 3 d.language) else None
  else if String.starts_with ~prefix:"Is" s && String.length s > 2 &&
          s.[2] >= 'A' && s.[2] <= 'Z' then Some (words (strip_left 2 s))
  else if String.ends_with ~suffix:"Space" s && String.length s > 5 then
    Some (words (strip_right 5 s))
  else None

let placeholder v = "{" ^ strip_left 1 v ^ "}"
let pattern tag args = "(" ^ String.concat " " (tag :: args) ^ ")"
let variable i = "?a" ^ string_of_int i
let mask_indices d c =
  List.init (String.length d.mask) Fun.id |> List.filter (fun i -> d.mask.[i] = c)

(* Generate patterns for arbitrary arguments, not a substitution of the
   particular variable names or sets in this theorem. *)
let expression d =
  let args = List.init (String.length d.mask) variable in
  let head = List.fold_left (fun f x -> pattern "App" [f; x])
    (pattern "Const" [d.name]) args in
  let visible = List.map variable (mask_indices d 'e') in
  let tag = "Auto." ^ d.name in
  let node = pattern tag visible in
  let math template = Printf.sprintf "(math %s \"%s\")" node template in
  let fallback () =
    let label = match visible with [] -> d.name | _ ->
      d.name ^ "(" ^ String.concat ", " (List.map placeholder visible) ^ ")" in
    [math label] in
  let forms = match visible, property d with
    | [v], Some adj ->
        let univ = if String.ends_with ~suffix:"Space" (leaf d.name) then [] else
          [Printf.sprintf "(math %s \"the whole space {X} is %s\")"
            (pattern tag ["(Univ ?X)"]) adj] in
        [Printf.sprintf "(adjective %s %s \"%s\")" node v adj] @
        univ @ [math (placeholder v ^ " is " ^ adj)]
    | args, _ when d.kind = "predicate" && d.language <> "" ->
        let text = d.language in
        let preposition = List.exists (fun p -> String.ends_with ~suffix:(" " ^ p) text)
          ["on"; "at"; "in"; "with"; "to"; "of"; "from"; "within"; "over"; "for"] in
        let args = List.map placeholder args in
        let reading = match args with
          | [] -> text
          | [x] -> x ^ " " ^ text
          | [f;s;t] when text = "maps" -> f ^ " maps " ^ s ^ " into " ^ t
          | [x;y] when preposition || List.mem text ["fixes"; "contains"] ->
              x ^ " " ^ text ^ " " ^ y
          | _ -> text ^ " (" ^ String.concat ", " args ^ ")" in
        [math reading]
    | [p;q], _ when d.name = "Iff" ->
        [math (placeholder p ^ " if and only if " ^ placeholder q)]
    | [x;y], _ when d.name = "HasSubset.Subset" ->
        [math (placeholder x ^ " ⊆ " ^ placeholder y)]
    | [f;s], _ when d.name = "Set.image" ->
        [math (placeholder f ^ "(" ^ placeholder s ^ ")")]
    | [x;y], _ when d.name = "HAdd.hAdd" || d.name = "HMul.hMul" ->
        let op = if d.name = "HAdd.hAdd" then " + " else " · " in
        [math ("(" ^ placeholder x ^ op ^ placeholder y ^ ")")]
    | [x;y], _ when d.kind = "predicate" &&
        List.exists (fun suffix -> String.ends_with ~suffix (leaf d.name))
          ["On"; "At"; "Within"] ->
        [math (placeholder x ^ " is " ^ words (leaf d.name) ^ " " ^ placeholder y)]
    | [carrier], _ when d.kind = "type" &&
        List.mem d.name ["Ring"; "CommRing"; "Semiring"; "Field"; "AddSemigroup"; "Semigroup"] ->
        let noun = match d.name with "CommRing" -> "commutative ring"
          | "AddSemigroup" -> "additive semigroup" | n -> words n in
        [Printf.sprintf "(structure %s %s %s)" node carrier tag;
         Printf.sprintf "(noun %s \"%s\" \"%ss\" \"\" \"\")" tag noun noun] @ fallback ()
    | _ when d.kind = "type" ->
        let label = String.concat ", " (List.map placeholder visible) in
        let extra = if label = "" then "" else " on " ^ label in
        let noun = words (leaf d.name) in
        Printf.sprintf "(noun %s \"%s\" \"%ss\" \"\" \"%s\")" node noun noun extra
          :: fallback ()
    | _ -> fallback () in
  Printf.sprintf "(rewrite %s %s)" head node :: forms

(* A short general theorem description may explain a step. Never interpolate
   Lean code, Markdown, or rule syntax from documentation into a template. *)
let explanation doc =
  let plain = function 'A'..'Z' | 'a'..'z' | ' ' | ',' | '-' -> true | _ -> false in
  String.length doc < 140 && String.ends_with ~suffix:"." doc &&
  List.exists (fun prefix -> String.starts_with ~prefix doc) ["A "; "An "; "Every "; "The "] &&
  String.for_all plain (strip_right 1 doc)

let inference d label family count =
  let premises = List.init count (fun i -> "?h" ^ string_of_int (i + 1)) in
  let pat = pattern "Infer" (show label :: premises @ ["?result"]) in
  let text = match family, premises with
    (* A calculation supplies the opening "Since" around its reasons. *)
    | "reason", _ -> "we can apply " ^ (if d.language = "" then d.name else d.language)
    | _, _ when d.via_field -> "By definition, {result}."
    | _, _ when d.kind = "lemma" && explanation d.doc -> d.doc ^ " Hence {result}."
    | _, [] when d.kind = "iff" -> "We know that {result}."
    | _, [] -> "We have {result}."
    | _ -> "Since " ^ english_list (List.map placeholder premises) ^
           ", it follows that {result}." in
  [Printf.sprintf "(%s %s \"%s\")" family pat text]

let emit work rules input catalog =
  let citations = match work with
    | Some dir when Sys.file_exists (Filename.concat dir "citations") ->
        lines (Filename.concat dir "citations") |> List.filter_map (fun line ->
          match String.split_on_char '\t' line with [n;t] -> Some (n,t) | _ -> None)
    | _ -> [] in
  let index = List.map (declaration citations) (lines catalog) in
  let tree = proof rules input in
  let visible name args =
    match List.assoc_opt name index with
    | Some d when String.length d.mask = List.length args ->
        List.map (List.nth args) (mask_indices d 'e')
    | _ -> args in
  let sections = ref [] in
  let add d forms =
    let note = Printf.sprintf "; %s  %s" d.name d.location in
    sections := String.concat "\n" (note :: forms) :: !sections in
  List.iter (function
    | Expression (n, arity) ->
        (match List.assoc_opt n index with
         | Some d when d.kind <> "lemma" && d.kind <> "iff" && String.length d.mask = arity ->
             add d (expression d)
         | _ -> ())
    | _ -> ()) (gaps ~visible rules tree);
  (* A generated concept can make an existing sentence pattern applicable.
     Recheck before adding any fallback sentence or calculation reason. *)
  let concepts = parse "generated" (String.concat "\n" (List.rev !sections)) in
  let combined = rules @ List.map (fun form -> "generated", parse_rule form) concepts in
  List.iter (function
    | Inference (n, label, family, count) ->
        (match List.assoc_opt n index with
         | Some d ->
             let expected = List.length (mask_indices d 'p') in
             let valid = match label with
               (* A direct citation proves the whole equivalence. Only a
                  directional application needs evidence for one side. *)
               | Node [Atom "Const"; _] ->
                   (d.kind = "lemma" || d.kind = "iff") && count = expected
               | _ -> d.kind = "iff" && count > expected in
             if valid then add d (inference d label family count)
         | _ -> ())
    | _ -> ()) (gaps combined (normalize combined tree));
  if !sections <> [] then begin
    print_endline "; Generated by Quill from local declarations. Regenerated on each run.";
    List.iter (fun section -> Printf.printf "\n%s\n" section) (List.rev !sections)
  end

let () =
  try
    let work = Sys.getenv_opt "QUILL_WORK" in
    match Array.to_list Sys.argv with
    | [_; "scan"; rules; input] -> scan work (load_rules rules) input None
    | [_; "scan"; rules; input; name] -> scan work (load_rules rules) input (Some name)
    | [_; "emit"; rules; input; catalog] -> emit work (load_rules rules) input catalog
    | _ -> error "usage: generate.ml scan RULES IR [MODULE] | emit RULES IR CATALOG"
  with
  | Failure msg | Sys_error msg -> prerr_endline ("quill: " ^ msg); exit 1
  | Stack_overflow -> prerr_endline "quill: excessive recursion in rules or input"; exit 1
