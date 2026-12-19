(* Quill — a small tree-rewriting language. No OCaml dependencies. *)
type tree = Atom of string | Text of string | Node of tree list
let error fmt = Printf.ksprintf failwith fmt
let rec show = function
  | Atom s -> s | Text s -> Printf.sprintf "%S" s
  | Node ts -> "(" ^ String.concat " " (List.map show ts) ^ ")"

(* Rules and IR use the same S-expression reader. *)
let parse path s =
  let n = String.length s and i = ref 0 in
  let bad msg = error "%s, byte %d: %s" path !i msg in
  let rec skip () =
    if !i < n then match s.[!i] with
    | ' ' | '\t' | '\r' | '\n' -> incr i; skip ()
    | ';' -> while !i < n && s.[!i] <> '\n' do incr i done; skip ()
    | _ -> ()
  and items nested acc =
    skip ();
    if !i = n then
      (if nested then bad "missing ')'" else List.rev acc)
    else match s.[!i] with
    | ')' -> if not nested then bad "extra ')'"; incr i; List.rev acc
    | '(' -> incr i; let ts = items true [] in items nested (Node ts :: acc)
    | '"' ->
        incr i;
        let start = !i in
        while !i < n && s.[!i] <> '"' do incr i done;
        if !i = n then bad "unclosed string";
        let str = String.sub s start (!i - start) in
        incr i; items nested (Text str :: acc)
    | _ ->
        let start = !i in
        while !i < n && not (String.contains " \t\r\n();\"" s.[!i]) do incr i done;
        items nested (Atom (String.sub s start (!i - start)) :: acc)
  in items false []

let read path =
  let ch = open_in_bin path in
  let s = Fun.protect ~finally:(fun () -> close_in ch)
            (fun () -> really_input_string ch (in_channel_length ch)) in
  parse path s

(* An environment maps pattern variables to entire subtrees. *)
let capture s = String.length s > 1 && s.[0] = '?'
let rec matches env pat value =
  match pat, value with
  | Atom x, v when capture x ->
      (match List.assoc_opt x env with
       | None -> Some ((x, v) :: env)
       | Some old -> if old = v then Some env else None)
  | Node ps, Node vs when List.length ps = List.length vs ->
      List.fold_left2 (fun m p v -> Option.bind m (fun e -> matches e p v))
        (Some env) ps vs
  | p, v -> if p = v then Some env else None

let lookup env x = match List.assoc_opt x env with
  | Some v -> v | None -> error "unbound capture %s" x

let rec substitute env = function
  | Atom x when capture x -> lookup env x
  | Node ts -> Node (List.map (substitute env) ts)
  | t -> t

let parse_rule = function
  | Node [Atom "rewrite"; lhs; rhs] -> "rewrite", lhs, [rhs]
  | Node [Atom ("math" | "sentence" | "reason" as k); lhs; Text s] ->
      k, lhs, [Text s]
  | Node [Atom "adjective"; lhs; x; Text w] -> "adjective", lhs, [x; Text w]
  | Node [Atom "structure"; lhs; subject; noun] -> "structure", lhs, [subject; noun]
  | Node [Atom "noun"; lhs; Text s; Text p; Text t; Text a] ->
      "noun", lhs, [Text s; Text p; Text t; Text a]
  | t -> error "malformed rule %s" (show t)

(* Expand includes in place. A single ordered rule set is used for the whole
   theorem, including recursive calls from templates in other files. *)
let load_rules path =
  let loaded = Hashtbl.create 8 in
  let resolve dir file =
    let file = if Filename.is_relative file then Filename.concat dir file else file in
    let part acc = function
      | "" | "." -> acc
      | ".." -> (match acc with [] -> [] | _ :: rest -> rest)
      | s -> s :: acc in
    "/" ^ String.concat "/" (List.rev (List.fold_left part [] (String.split_on_char '/' file))) in
  let rec load stack path =
    if List.mem path stack then
      error "cyclic rule include: %s" (String.concat " -> " (List.rev (path :: stack)));
    if List.length stack >= 64 then error "rule includes nested too deeply at %s" path;
    if Hashtbl.mem loaded path then [] else begin
      Hashtbl.add loaded path ();
      let forms = read path in
      List.concat_map (function
        | Node [Atom "include"; Text file] ->
            load (path :: stack) (resolve (Filename.dirname path) file)
        | form ->
            let rule = try parse_rule form with Failure msg -> error "%s: %s" path msg in
            [path, rule]) forms
    end in
  load [] (resolve (Sys.getcwd ()) path)

let trace = ref false
let find rules kind value =
  List.find_map (fun (path, (k, pat, payload)) ->
    if kind <> k then None else
    Option.map (fun env ->
      if !trace then Printf.eprintf "%s  %s  %s\n" (Filename.basename path) k (show pat);
      env, payload) (matches [] pat value)) rules

let normalize rules value =
  let fuel = ref 10000 in
  let rec walk t =
    decr fuel;
    if !fuel < 0 then error "rewrite budget exhausted (possible rule cycle)";
    match find rules "rewrite" t with
    | Some (env, [rhs]) -> walk (substitute env rhs)
    | _ -> match t with
      | Node [Atom "Named"; application; expansion] ->
          (* Prefer an existing structural reading (e.g. Surj). Otherwise
             retain the imported name instead of exposing its definition. *)
          (match walk expansion with
           | Node (Atom ("All" | "Arrow") :: _) -> walk application
           | concept -> concept)
      | Node ts ->
          let children = List.map walk ts in
          if children = ts then t else
          (* A child rewrite in one module can enable another module's parent rule. *)
          let parent = Node children in
          (match find rules "rewrite" parent with
           | Some (env, [rhs]) -> walk (substitute env rhs)
           | _ -> parent)
      | _ -> t
  in walk value

(* Resolve {x} by rendering the tree captured as ?x. *)
let rec fill rules env template =
  let buf = Buffer.create 60 in
  let rec scan i =
    if i < String.length template then
      if template.[i] <> '{' then (Buffer.add_char buf template.[i]; scan (i+1))
      else
        let j = match String.index_from_opt template (i+1) '}' with
          | Some j -> j | None -> error "unclosed placeholder in %s" template in
        let key = "?" ^ String.sub template (i+1) (j-i-1) in
        let v = lookup env key in
        Buffer.add_string buf (match v with Atom s -> s | _ -> render rules "math" v);
        scan (j+1)
  in scan 0; Buffer.contents buf
and render rules kind value =
  match find rules kind value with
  | Some (env, [Text s]) -> fill rules env s
  | _ -> error "no %s rule for %s" kind (show value)

(* Miller's entity layer. Merge adjacent introductions only when their
   noun, modifiers and accessories agree. Signatures stay next to names. *)
type entity = { name : string; signature : string; singular : string;
                plural : string; adjectives : string list; accessory : string }

let entity rules name typ =
  match find rules "noun" typ with
  | Some (env, [Text singular; Text plural; Text sig_; Text acc]) ->
      {name; singular; plural; adjectives = [];
       signature = fill rules env sig_; accessory = fill rules env acc}
  | _ -> error "no noun rule for the type of %s: %s" name (show typ)

let rec english_list = function
  | [] -> "" | [s] -> s | [a;b] -> a ^ " and " ^ b
  | a :: rest -> a ^ ", " ^ english_list rest

(* A calculation has one proof per equality. Join only matching endpoints,
   and cite a shared reason just once, in order of first use. An empty reason
   means the step is apparent from the displayed chain. *)
let calculation rules links =
  let rec join = function
    | Node (Atom "Link" :: Node [Atom "Eq"; x; y] :: (_ :: _ as steps)) :: rest ->
        let tail, reasons = match rest with
          | [] -> y, []
          | _ ->
              let next, chain, reasons = join rest in
              if y <> next then
                error "disconnected equality chain: %s and %s" (show y) (show next);
              chain, reasons in
        x, Node [Atom "Chain"; x; tail], steps @ reasons
    | link :: _ -> error "invalid equality link: %s" (show link)
    | [] -> error "empty calculation" in
  let _, chain, steps = join links in
  let cite seen step =
    let reason = render rules "reason" step in
    if reason = "" || List.mem reason seen then seen else reason :: seen in
  match List.rev (List.fold_left cite [] steps) with
  | [] -> Node [Atom "Calculation"; chain]
  | reasons -> Node [Atom "Calculation"; chain; Atom (english_list reasons)]

let introductions entities =
  let compatible a b =
    a.singular = b.singular && a.plural = b.plural &&
    a.adjectives = b.adjectives && a.accessory = b.accessory in
  let named e = e.name ^ (if e.signature = "" then "" else " : " ^ e.signature) in
  let rec groups = function
    | [] -> []
    | e :: es ->
        let rec take acc = function
          | a :: rest when compatible e a -> take (named a :: acc) rest
          | rest -> List.rev acc, rest in
        let names, rest = take [named e] es in
        let many = List.length names > 1 in
        let noun = if many then e.plural else e.singular in
        let words = String.concat " " (e.adjectives @ [noun]) in
        let article = if many then "" else if String.length words > 0 &&
            String.contains "aeiouAEIOU" words.[0] then "an " else "a " in
        let extra = if e.accessory = "" then "" else " " ^ e.accessory in
        ("Let " ^ english_list names ^ " be " ^ article ^ words ^ extra ^ ".")
        :: groups rest
  in groups entities

let translate ?title rules ir =
  let sent v = render rules "sentence" v in
  let assumption p = sent (Node [Atom "Assume"; p]) in
  (* A structure on an existing carrier refines its noun. Do not silently
     identify two distinct structures on the same carrier. *)
  let structured = ref [] in
  let parameter entities name typ =
    match find rules "structure" typ with
    | Some (env, [subject; noun]) ->
        (match substitute env subject with
         | Node [Atom "Var"; Atom n] when List.exists (fun e -> e.name = n) entities ->
             if List.mem n !structured then error "multiple structures on %s" n;
             structured := n :: !structured;
             let refined = entity rules n (substitute env noun) in
             List.map (fun e -> if e.name <> n then e else
               {refined with adjectives = e.adjectives}) entities
         | _ -> error "unknown carrier for %s" (show typ))
    | _ -> entity rules name typ :: entities in
  let rec statement entities facts = function
    | Node [Atom "Param"; Atom name; typ] :: tail ->
        statement (parameter entities name typ) facts tail
    | Node [Atom "Hyp"; _; prop] :: tail ->
        (match find rules "adjective" prop with
         | Some (env, [subject; Text adj]) ->
             (match substitute env subject with
              | Node [Atom "Var"; Atom n] when List.exists (fun e -> e.name = n) entities ->
                  let add e = if e.name <> n then e else
                    {e with adjectives = e.adjectives @ [fill rules env adj]} in
                  statement (List.map add entities) facts tail
              | _ -> statement entities (assumption prop :: facts) tail)
         | _ -> statement entities (assumption prop :: facts) tail)
    | (Node [Atom "Goal"; _] as g) :: tail ->
        introductions (List.rev entities) @ List.rev facts @ [sent g], tail
    | _ -> error "expected a theorem header and goal" in
  let rec proof pending = function
    | Node [Atom "Intro"; Atom name; typ] :: tail ->
        proof (entity rules name typ :: pending) tail
    | Node (Atom "Block" :: choice :: steps) :: tail ->
        let opening = sent choice in
        let body = proof [] steps in
        introductions (List.rev pending) @ (opening :: body) @ proof [] tail
    | step :: tail ->
        let line = match step with
          | Node [Atom "Assume"; _; prop] -> assumption prop
          | Node (Atom "Calculation" :: links) -> sent (calculation rules links)
          | other -> sent other in
        introductions (List.rev pending) @ (line :: proof [] tail)
    | [] -> introductions (List.rev pending) in
  match ir with
  | Node (Atom "Theorem" :: Atom name :: rows) ->
      let header, rest = statement [] [] rows in
      if rest = [] then error "no proof";
      let heading = match title with Some t -> String.capitalize_ascii t | None -> name in
      Printf.sprintf "Theorem (%s). %s\n\nProof. %s ∎\n" heading
        (String.concat " " header) (String.concat " " (proof [] rest))
  | _ -> error "expected a Theorem"

(* Keep nested choices and the justifications for each equality leg readable. *)
let rec dump_row indent = function
  | Node (Atom (("Block" | "Calculation" | "Link") as tag) :: rows) ->
      Printf.printf "%s(%s\n" indent tag;
      List.iter (dump_row (indent ^ "  ")) rows;
      Printf.printf "%s)\n" indent
  | row -> Printf.printf "%s%s\n" indent (show row)

(* The rule scanner can load this file as a library. Only the command-line
   renderer reads its arguments or writes a translation. *)
let () = if Sys.getenv_opt "QUILL_LIBRARY" <> Some "1" then
  try
    let dump = ref false in
    let title, args = match List.tl (Array.to_list Sys.argv) with
      | "--title" :: t :: rest -> Some t, rest
      | args -> None, args in
    let args = List.filter (function
      | "--dump" -> dump := true; false
      | "--trace" -> trace := true; false
      | _ -> true) args in
    let rules, input = match args with
      | [file; input] -> load_rules file, input
      | [file; input; "--extra"; extra] -> load_rules file @ load_rules extra, input
      | _ -> error "usage: ocaml render.ml [--title TEXT] RULES IR [--extra RULES] [--dump] [--trace]" in
    let ir = match read input with
      | [v] -> normalize rules v | _ -> error "expected exactly one IR tree" in
    if !dump then (match ir with Node rows -> List.iter (dump_row "") rows
                             | _ -> error "bad IR")
    else print_string (translate ?title rules ir)
  with
  | Failure msg | Sys_error msg -> prerr_endline ("quill: " ^ msg); exit 1
  | Stack_overflow -> prerr_endline "quill: excessive recursion in rules or input"; exit 1
