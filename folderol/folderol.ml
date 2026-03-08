(* BASIC DATASTRUCTURES AND OPERATIONS *)

type term =
  | Var of string (* simple variables *)
  | Param of string * string list (* variables which depends on some variables *)
  | Bound of int (* bounded variables, De Bruijn *)
  | Fun of string * term list (* function application *)

type form = 
  | Pred of string * term list (* predicate *)
  | Conn of string * form list (* logical connections: conjuction, disjunction, ... *)
  | Quant of string * string * form (* quantifiers: forall, exists *)

(* helper function *)
let rec replace_term (old_term: term) (new_term: term) (t: term) : term =
  if t = old_term then new_term
  else match t with
    | Fun (f, args) -> Fun (f, List.map (replace_term old_term new_term) args)
    | _ -> t

(**
  * Abstract a formula `f` by replacing all terms `t` with a De Bruijn index.
*)
let abstract (t: term) : form -> form =
  let rec abs (bound: int) (f: form) : form = 
    match f with
    | Pred (p, args) -> Pred (p, List.map (replace_term t (Bound bound)) args)
    | Conn (c, forms) -> Conn (c, List.map (fun f -> abs bound f) forms)
    | Quant (q, v, f) -> Quant (q, v, abs (bound + 1) f)
  in
    abs 0

(**
  * Substitute a term `t` for a De Bruijn index in a formula `f`.
*)
let subst_bound (t: term) =
  let rec subst (bound: int) (f: form) : form =
    match f with
    | Pred (p, args) -> Pred (p, List.map (replace_term (Bound bound) t) args)
    | Conn (c, forms) -> Conn (c, List.map (fun f -> subst bound f) forms)
    | Quant (q, v, f) -> Quant (q, v, subst (bound + 1) f)
  in
    subst 0

(* PARSING AND PRINTING *)

type token =
  | Key of string (* keywords: ~ & | --> <-> ALL EXISTS |- ( ) *)
  | Id of string (* identifiers: variables, consts, predicates, ... *)

let is_letter_or_digit (c: char) = 
  ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || ('0' <= c && c <= '9')

let token_of (a: string) = if a = "ALL" || a = "EXISTS" then Key a else Id a

let rec span p lst =
  match lst with
  | x::xs when p x ->
      let (ys, zs) = span p xs in
      (x::ys, zs)
  | _ -> ([], lst)

let rec scan (s: char list) : token list =
  match s with
  | '-'::'-'::'>'::rest -> Key "-->" :: scan rest
  | '<'::'-'::'>'::rest -> Key "<->" :: scan rest
  | ' '::rest -> scan rest
  | '\n'::rest -> scan rest
  | '\t'::rest -> scan rest
  | c::rest when is_letter_or_digit c ->
      let (id, rest') = span is_letter_or_digit (c::rest)
      in token_of (String.of_seq (List.to_seq id)) :: scan rest'
  | c::rest -> Key (String.make 1 c) :: scan rest
  | [] -> []

type 'a parser = token list -> ('a * token list) option

let ptoken (predicate: token -> bool) = 
  let token_parser input =
    match input with
    | token::rest when predicate token -> Some (token, rest)
    | _ -> None
  in
    token_parser

let rec many (p: 'a parser) : 'a list parser =
  let parser input =
    match p input with
    | Some (result, rest) ->
        (match many p rest with
        | Some (results, rest') -> Some (result :: results, rest')
        | None -> Some ([result], rest))
    | None -> Some ([], input)
  in
    parser

let either (p1: 'a parser) (p2: 'a parser) : 'a parser =
  let parser input =
    match p1 input with
    | Some result -> Some result
    | None -> p2 input
  in
    parser

let bind (p: 'a parser) (f: 'a -> 'b parser) : 'b parser =
  let parser input =
    match p input with
    | Some (result, rest) -> f result rest
    | None -> None
  in
    parser

let pure (x: 'a) : 'a parser =
  fun input -> Some (x, input)

let (>>=) = bind

let pnumber : int parser =
  let parser input =
    match input with
    | Id s :: rest when String.for_all (fun c -> '0' <= c && c <= '9') s ->
        Some (int_of_string s, rest)
    | _ -> None
  in
    parser

let pidentifier : string parser =
  let parser input =
    match input with
    | Id s :: rest -> Some (s, rest)
    | _ -> None
  in
    parser

let pquant : string parser =
  let parser input =
    match input with
    | Key "ALL" :: rest -> Some ("ALL", rest)
    | Key "EXISTS" :: rest -> Some ("EXISTS", rest)
    | _ -> None
  in
    parser
 
let popen = ptoken (function Key "(" -> true | _ -> false)

let pclose = ptoken (function Key ")" -> true | _ -> false)

let pcomma = ptoken (function Key "," -> true | _ -> false)

let pdot = ptoken (function Key "." -> true | _ -> false)

let pquestion = ptoken (function Key "?" -> true | _ -> false)

let pnot = ptoken (function Key "~" -> true | _ -> false)

let pand = ptoken (function Key "&" -> true | _ -> false)

let por = ptoken (function Key "|" -> true | _ -> false)

let pimpl = ptoken (function Key "-->" -> true | _ -> false)

let pbicond = ptoken (function Key "<->" -> true | _ -> false)

let (<|>) = either

let rec chainr1 (p: 'a parser) (op: ('a -> 'a -> 'a) parser) : 'a parser =
  p >>= fun x ->
  ((op >>= fun f ->
    chainr1 p op >>= fun y ->
    pure (f x y)
  ) <|> pure x)

let rec pterm input =
  ((pquestion >>= fun _ ->
    pidentifier >>= fun id ->
    pure (Var id)
  ) <|>
  (pidentifier >>= fun id ->
    (popen >>= fun _ ->
      many (pterm >>= fun arg -> pcomma >>= fun _ -> pure arg) >>= fun args ->
      pterm >>= fun last_arg ->
      pclose >>= fun _ ->
      pure (Fun (id, args @ [last_arg]))
    ) <|> pure (Fun (id, []))
  )) input

let rec pform input = pform_low input

and pand_op input =
  (pand >>= fun _ -> pure (fun l r -> Conn ("&", [l; r]))) input

and por_op input =
  (por >>= fun _ -> pure (fun l r -> Conn ("|", [l; r]))) input

and pimpl_op input =
  (pimpl >>= fun _ -> pure (fun l r -> Conn ("-->", [l; r]))) input

and pbicond_op input =
  (pbicond >>= fun _ -> pure (fun l r -> Conn ("<->", [l; r]))) input

and plow_op input =
  (pimpl_op <|> pbicond_op) input

and patom input =
  ((popen >>= fun _ ->
    pform >>= fun f ->
    pclose >>= fun _ ->
    pure f
  ) <|>
  (pidentifier >>= fun id ->
    (popen >>= fun _ ->
      many (pterm >>= fun arg -> pcomma >>= fun _ -> pure arg) >>= fun args ->
      pterm >>= fun last_arg ->
      pclose >>= fun _ ->
      pure (Pred (id, args @ [last_arg]))
    ) <|> pure (Pred (id, []))
  )) input

and pnot_form input =
  ((pnot >>= fun _ ->
    pnot_form >>= fun f ->
    pure (Conn ("~", [f]))
  ) <|> patom) input

and pquant_form input =
  ((pquant >>= fun q ->
    pidentifier >>= fun v ->
    pdot >>= fun _ ->
    pform >>= fun f ->
    pure (Quant (q, v, abstract (Fun (v, [])) f))
  ) <|> pnot_form) input

and pand_form input = chainr1 pquant_form pand_op input

and por_form input = chainr1 pand_form por_op input

and pform_low input = chainr1 por_form plow_op input

let parse (s: string) : form option =
  let tokens = scan (List.of_seq (String.to_seq s)) in
  match pform tokens with
  | Some (f, []) -> Some f
  | _ -> None

let rec stringof_term (t: term) : string =
  match t with
  | Var v -> "?" ^ v
  | Param (v, deps) -> v ^ "[" ^ String.concat "," deps ^ "]"
  | Bound i -> "B." ^ string_of_int i
  | Fun (f, args) ->
      (match args with
      | [] -> f
      | _ -> f ^ "(" ^ String.concat "," (List.map stringof_term args) ^ ")")

let rec stringof_form (f: form) : string =
  match f with
  | Pred (p, args) ->
      (match args with
      | [] -> p
      | _ -> p ^ "(" ^ String.concat "," (List.map stringof_term args) ^ ")")
  | Conn ("~", [a]) -> "~" ^ stringof_form a
  | Conn (c, forms) ->
      let sep = match c with
        | "&" -> " & "
        | "|" -> " | " 
        | "-->" -> " --> "
        | "<->" -> " <-> "
        | _ -> " "
      in
      String.concat sep (List.map stringof_form forms)
  | Quant (q, v, f) -> q ^ " " ^ v ^ " " ^ stringof_form f

(* UNIFICATION *)

exception UNIFY

let rec unify_terms (ts: term list) (us: term list) (env: (term * term) list) : (term * term) list =
  let rec chasevar (t: term) (env: (term * term) list) : term =
    match t with
    | Var a ->
        (match List.find_opt (fun (x, _) -> x = Var a) env with
        | Some (_, u) -> chasevar u env
        | None -> t)
    | _ -> t
  in
  let rec occurs (a: string) (t: term) (env: (term * term) list) : bool =
    match t with
    | Var b ->
        a = b ||
        (match List.find_opt (fun (x, _) -> x = Var b) env with
        | Some (_, u) -> occurs a u env
        | None -> false)
    | Fun (_, args) -> List.exists (fun arg -> occurs a arg env) args
    | Param (_, deps) -> List.exists (fun dep -> occurs a (Var dep) env) deps
    | _ -> false
  in
  let unify_var (a: string) (t: term) (env: (term * term) list) : (term * term) list =
    if t = Var a then env
    else if occurs a t env then raise UNIFY
    else (Var a, t) :: env
  in
  let rec unify_term (t: term) (u: term) (env: (term * term) list) : (term * term) list =
    if t = u then env
    else match (t, u) with
      | Var a, t -> unify_var a t env
      | t, Var a -> unify_var a t env
      | Param (a, _), Param (b, _) -> if a = b then env else raise UNIFY
      | Fun (f, args), Fun (g, args') ->
          if f = g then unify_terms args args' env else raise UNIFY
      | _ -> raise UNIFY
  in
  match (ts, us) with
  | [], [] -> env
  | t::ts', u::us' ->
      let env' = unify_term (chasevar t env) (chasevar u env) env in
      unify_terms ts' us' env'
  | _ -> raise UNIFY

let unify (t: form) (u: form) (env: (term * term) list) : (term * term) list =
  match (t, u) with
  | Pred (p, args), Pred (q, args') ->
      if p = q then unify_terms args args' env else raise UNIFY
  | _ -> raise UNIFY

(* INSTANTIATION *)

module StringSet = Set.Make(String)

let rec inst_term (env: (term * term) list) (t: term) : term =
  match t with
  | Fun (f, args) -> Fun (f, List.map (inst_term env) args)
  | Param (v, deps) ->
      let dep_set =
        List.fold_left (fun acc dep ->
          match List.find_opt (fun (x, _) -> x = Var dep) env with
          | Some (_, Var v') -> StringSet.add v' acc
          | Some (_, _) -> acc
          | None -> StringSet.add dep acc) StringSet.empty deps
      in
      Param (v, StringSet.elements dep_set)
  | Var v ->
      (match List.find_opt (fun (x, _) -> x = Var v) env with
      | Some (_, t) -> inst_term env t
      | None -> Var v)
  | _ -> t

(* INFERENCE *)
type side = Left | Right
type entry = int * side * form
type goal = entry list
type goaltable = goal list

let rec inst_form (env: (term * term) list) (f: form) : form =
  match f with
  | Pred (p, args) -> Pred (p, List.map (inst_term env) args)
  | Conn (c, forms) -> Conn (c, List.map (inst_form env) forms)
  | Quant (q, v, f) -> Quant (q, v, inst_form env f)

let rec inst_goal (env: (term * term) list) (g: goal) : goal =
  List.map (fun (i, side, f) -> (i, side, inst_form env f)) g

let rec inst_goals (env: (term * term) list) (gs: goal list) : goal list =
  List.map (inst_goal env) gs

let split_goal (g: goal) : (form list * form list) =
  List.fold_left (fun (ls, rs) (i, side, f) ->
    match side with
    | Left -> (f :: ls, rs)
    | Right -> (ls, f :: rs)) ([], []) g

let is_pred (f: form) : bool =
  match f with
  | Pred _ -> true
  | _ -> false

let solve_goal (g: goal) : ((form * (term * term) list) list) =
  let (ls, rs) = split_goal g in
  let lpreds = List.filter is_pred ls in
  let rpreds = List.filter is_pred rs in
  let rec findl ls rs =
    match (ls, rs) with
    | [], _ -> []
    | l::ls', _ ->
        let rec findr rs =
          match rs with
          | [] -> findl ls' rs
          | r::rs' -> try [(l, unify l r [])] with UNIFY -> findr rs'
        in findr rpreds
      in findl lpreds rpreds 

let rec insert_goals (new_goals: goal list) (sucs: form list) (tab: goaltable) : ((form list) * goaltable) =
  match new_goals with
  | [] -> (sucs, tab)
  | g::gs -> 
    match solve_goal g with
    | [] -> insert_goals gs sucs (g :: tab)
    | (a, env)::_ -> insert_goals (inst_goals env gs) (a :: sucs) (inst_goals env tab)

let cost (side: side) (f: form) : int =
  match (side, f) with
  | (_, Conn ("~", _)) -> 1
  | (Left, Conn ("&", _)) -> 1
  | (Right, Conn ("|", _)) -> 1
  | (Right, Conn ("-->", _)) -> 1
  | (Right, Quant ("ALL", _, _)) -> 1
  | (Left, Quant ("EXISTS", _, _)) -> 1
  | (Right, Conn ("&", _)) -> 2
  | (Left, Conn ("|", _)) -> 2
  | (Left, Conn ("-->", _)) -> 2
  | (_, Conn ("<->", _)) -> 2
  | (Left, Quant ("ALL", _, _)) -> 3 (* not really premises number *)
  | (Right, Quant ("EXISTS", _, _)) -> 3
  | _ -> 4

let pair_cost (side: side) (f: form) : entry =
  (cost side f, side, f)

let insert less =
  let rec ins g lst =
    match lst with
    | [] -> [g]
    | h::t ->
        if less h g then h :: ins g t
        else g :: lst
  in
    ins

let entry_less (e1: entry) (e2: entry) : bool =
  let (c1, s1, f1) = e1 in
  let (c2, s2, f2) = e2 in
  c1 < c2

let entry_lesseq (e1: entry) (e2: entry) : bool =
  let (c1, s1, f1) = e1 in
  let (c2, s2, f2) = e2 in
  c1 <= c2

let insert_early = insert entry_less

let insert_late = insert entry_lesseq

let new_goal (g : goal) (pairs : (side * form) list) : goal =
  let cost_pairs = List.map (fun (side, f) -> pair_cost side f) pairs in
  List.fold_left (fun tab e -> insert_early e tab) g cost_pairs

let new_goals (g : goal) (pairslist : (side * form) list list) : goaltable =
  List.map (new_goal g) pairslist

exception REDUCE

let gensym_counter = ref 0

let init_gensym () : unit =
  gensym_counter := 0

let gensym () : string =
  let sym = "G" ^ string_of_int !gensym_counter in
  incr gensym_counter;
  sym

let rec vars_in_term (t: term) : StringSet.t =
  match t with
  | Var v -> StringSet.singleton v
  | Fun (_, args) -> List.fold_left (fun acc arg -> StringSet.union acc (vars_in_term arg)) StringSet.empty args
  | _ -> StringSet.empty

let rec vars_in_form (f: form) : StringSet.t =
  match f with
  | Pred (_, args) -> List.fold_left (fun acc arg -> StringSet.union acc (vars_in_term arg)) StringSet.empty args
  | Conn (_, forms) -> List.fold_left (fun acc form -> StringSet.union acc (vars_in_form form)) StringSet.empty forms
  | Quant (_, v, f) -> vars_in_form f

let vars_in_goal (g: goal) : StringSet.t =
  List.fold_left (fun acc (_, _, f) -> StringSet.union acc (vars_in_form f)) StringSet.empty g

let reduce_goal (pair: entry) (g: goal) : goaltable =
  let goals = new_goals g in 
  let goal_vars = vars_in_goal g |> StringSet.elements in
  let subparam a = subst_bound (Param (gensym (), goal_vars)) a in
  let subvar a = subst_bound (Var (gensym ())) a in
  let red f =
    match f with
    | (_, Right, Conn ("~", [a])) -> goals [[(Left, a)]]
    | (_, Left, Conn ("~", [a])) -> goals [[(Right, a)]]  
    | (_, Right, Conn ("&", [a; b])) -> goals [[(Right, a)]; [(Right, b)]]
    | (_, Left, Conn ("&", [a; b])) -> goals [[(Left, a); (Left, b)]] 
    | (_, Right, Conn ("|", [a; b])) -> goals [[(Right, a); (Right, b)]]
    | (_, Left, Conn ("|", [a; b])) -> goals [[(Left, a)]; [(Left, b)]]
    | (_, Right, Conn ("-->", [a; b])) -> goals [[(Left, a); (Right, b)]]
    | (_, Left, Conn ("-->", [a; b])) -> goals [[(Right, a)]; [(Left, b)]]
    | (_, Right, Conn ("<->", [a; b])) -> goals [[(Left, a); (Right, b)]; [(Left, b); (Right, a)]]
    | (_, Left, Conn ("<->", [a; b])) -> goals [[(Left, a); (Left, b)]; [(Right, a); (Right, b)]]
    | (_, Right, Quant ("ALL", v, a)) -> goals [[(Right, subparam a)]]
    | (_, Left, Quant ("ALL", v, a)) -> [insert_early (pair_cost Left (subvar a)) (insert_late pair g)]
    | (_, Right, Quant ("EXISTS", v, a)) -> [insert_early (pair_cost Right (subvar a)) (insert_late pair g)]
    | (_, Left, Quant ("EXISTS", v, a)) -> goals [[(Left, subparam a)]]
    | _ -> raise REDUCE
  in
  red pair

(* GOAL SELECTION *)

exception NO_GOAL

let stringof_side (s: side) : string =
  match s with
  | Left -> "L"
  | Right -> "R"

let stringof_rule ((_, si, c): entry) : string =
  let head =
    match c with
    | Conn (name, _) -> name
    | Quant (name, _, _) -> name
    | Pred _ -> "pred"
  in
  let side =
    match si with
    | Left -> "left"
    | Right -> "right"
  in
  head ^ ":" ^ side

let print_step (((_, si, c) as entry, ngoals, _asms): entry * int * form list) : unit =
  let indent = String.make (max 0 (2 * ngoals)) ' ' in
  Printf.printf "%s%s %s\n"
    indent
    (stringof_rule entry)
    (stringof_form c)

let proof_step (tab: goaltable) : goaltable =
  match tab with
  | [] -> []
  | [] :: rest -> raise NO_GOAL
  | (e :: g) :: rest -> 
    let (sucs, new_tab) = insert_goals (reduce_goal e g) [] rest in
    print_step (e, List.length new_tab, sucs); new_tab

let rec proof_steps (n: int) (tab: goaltable) : goaltable =
  match (n, tab) with
  | 0, _ -> tab
  | _, [] -> []
  | _, tab -> proof_steps (n - 1) (proof_step tab)

exception ERROR of string

let pair (si: side) (a: form) : side * form =
  (si, a)

(* Make a goal from lists of formulae: As |- Bs *)
let make_goal ((as_, bs): form list * form list) : goal =
  new_goal [] (List.map (pair Left) as_ @ List.map (pair Right) bs)

let read (s: string) : form =
  match parse s with
  | Some f -> f
  | None -> raise (ERROR ("Cannot parse formula: " ^ s))

(* Reading of goals: Astrs |- Bstrs *)
let read_tab ((astrs, bstrs): string list * string list) : goaltable =
  let as_ = List.rev (List.map read astrs) in
  let bs = List.rev (List.map read bstrs) in
  let g = make_goal (as_, bs) in
  let (_, tab) = insert_goals [g] [] [] in
  tab

let stringof_sequent (as_: form list) : string =
  match as_ with
  | [] -> "empty"
  | _ -> String.concat ", " (List.map stringof_form as_)

let stringof_goal (g: goal) : string =
  let (as_, bs) = split_goal g in
  stringof_sequent as_ ^ " |- " ^ stringof_sequent bs

let print_goal (g: goal) : unit =
  print_string (stringof_goal g ^ "\n\n")

let stringof_args (args: term list) : string =
  "(" ^ String.concat "," (List.map stringof_term args) ^ ")"

let print_param ((a, ts): string * string list) : unit =
  print_string (a ^ " " ^ stringof_args (List.map (fun t -> Var t) ts) ^ "\n")

let rec params_in_term (t: term) : (string * string list) list =
  match t with
  | Param (a, deps) -> [(a, deps)]
  | Fun (_, args) -> List.concat (List.map params_in_term args)
  | _ -> []

let rec params_in_form (f: form) : (string * string list) list =
  match f with
  | Pred (_, args) -> List.concat (List.map params_in_term args)
  | Conn (_, forms) -> List.concat (List.map params_in_form forms)
  | Quant (_, _, f') -> params_in_form f'

let params_in_goal (g: goal) : (string * string list) list =
  List.concat (List.map (fun (_, _, f) -> params_in_form f) g)

let unique_pairs (pairs: (string * string list) list) : (string * string list) list =
  List.rev
    (List.fold_left (fun acc p -> if List.mem p acc then acc else p :: acc) [] pairs)

let print_params (pairs: (string * string list) list) : unit =
  match pairs with
  | [] -> ()
  | _ ->
      print_string "Param Not allowed in\n";
      List.iter print_param pairs;
      print_string "\n"

let print_count (n: int) : unit =
  if n = 1 then () else print_string (string_of_int n ^ " goals\n")

let print_tab (gs: goaltable) : unit =
  match gs with
  | [] -> print_string "No more goals: proof finished\n"
  | _ ->
      print_string "  ";
      print_string (String.concat " " (List.map stringof_goal gs));
      print_string "\n";
      let params = gs |> List.map params_in_goal |> List.concat |> unique_pairs in
      print_params params

(* Top-level commands: interaction with proof state *)
let the_goaltable = ref ([] : goaltable)

let set_tab (tab: goaltable) : unit =
  the_goaltable := tab;
  print_tab tab

(* Read a goal: the sequent As |- Bs *)
let read_goalseq ((astrs, bstrs): string list * string list) : unit =
  init_gensym ();
  set_tab (read_tab (astrs, bstrs))

(* Read the goal: |- B *)
let read_goal (bstr: string) : unit =
  read_goalseq ([], [bstr])

let step () : unit =
  set_tab (proof_step !the_goaltable)

let steps (n: int) : unit =
  set_tab (proof_steps (max n 0) !the_goaltable)

let run () : unit =
  set_tab (proof_steps (-1) !the_goaltable)

let run_goalseq ((astrs, bstrs): string list * string list) : unit =
  read_goalseq (astrs, bstrs);
  run ()

let run_goal (b: string) : unit =
  run_goalseq ([], [b])

(* Raises exception unless some goals are left unsolved after n proof steps *)
let fail_goal (n: int) (a: string) : unit =
  read_goal a;
  steps n;
  match !the_goaltable with
  | [] -> raise (ERROR "This proof should have failed!")
  | _ :: _ -> print_string "Failed, as expected\n"

