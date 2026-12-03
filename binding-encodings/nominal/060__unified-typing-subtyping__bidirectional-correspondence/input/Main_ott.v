From Stdlib Require Import List PeanoNat.
Import ListNotations.
Definition var := nat.
Definition vars := list var.

(* Only the last field of a lambda or product is in its binder's scope.
   A dangling slot denotes an unmatched index, never a named occurrence. *)
Inductive trm : Set :=
 | trm_star
 | trm_top
 | trm_dangling (i:nat)
 | trm_var_f (x:var)
 | trm_app (a:trm) (b:trm)
 | trm_abs (p:var) (a:trm) (b:trm) (body:trm)
 | trm_prod (p:var) (a:trm) (b:trm) (body:trm)
 | trm_castup (a:trm) (b:trm)
 | trm_castdn (a:trm)
 | trm_anno (a:trm) (b:trm).

Fixpoint largest (e:trm) : nat := match e with
  | trm_star => 0
  | trm_top => 0
  | trm_dangling i => 0
  | trm_var_f x => (Nat.max 0 x)
  | trm_app a b => (Nat.max (Nat.max 0 (largest a)) (largest b))
  | trm_abs p a b body => (Nat.max (Nat.max (Nat.max (Nat.max 0 p) (largest a)) (largest b)) (largest body))
  | trm_prod p a b body => (Nat.max (Nat.max (Nat.max (Nat.max 0 p) (largest a)) (largest b)) (largest body))
  | trm_castup a b => (Nat.max (Nat.max 0 (largest a)) (largest b))
  | trm_castdn a => (Nat.max 0 (largest a))
  | trm_anno a b => (Nat.max (Nat.max 0 (largest a)) (largest b))
  end.

(* A finite permutation acts on occurrences and on binders. Instantiation
   swaps every inner binder with an atom fresh for both body and actual. *)
Definition swap (p q y:var) :=
  if Nat.eqb p y then q else if Nat.eqb q y then p else y.
Fixpoint act (pi:var -> var) (e:trm) : trm := match e with
  | trm_star => trm_star
  | trm_top => trm_top
  | trm_dangling i => trm_dangling i
  | trm_var_f x => trm_var_f (pi x)
  | trm_app a b => trm_app (act pi a) (act pi b)
  | trm_abs p a b body => trm_abs (pi p) (act pi a) (act pi b) (act pi body)
  | trm_prod p a b body => trm_prod (pi p) (act pi a) (act pi b) (act pi body)
  | trm_castup a b => trm_castup (act pi a) (act pi b)
  | trm_castdn a => trm_castdn (act pi a)
  | trm_anno a b => trm_anno (act pi a) (act pi b)
  end.

Fixpoint nom_sub (pi:var -> var) (next subject:var) (u e:trm) : trm := match e with
  | trm_star => trm_star
  | trm_top => trm_top
  | trm_dangling i => trm_dangling i
  | trm_var_f x => if Nat.eqb subject (pi x) then u else trm_var_f (pi x)
  | trm_app a b => trm_app (nom_sub pi next subject u a) (nom_sub pi next subject u b)
  | trm_abs p a b body => trm_abs next (nom_sub pi next subject u a) (nom_sub pi next subject u b) (nom_sub (fun y => swap (pi p) next (pi y)) (S next) subject u body)
  | trm_prod p a b body => trm_prod next (nom_sub pi next subject u a) (nom_sub pi next subject u b) (nom_sub (fun y => swap (pi p) next (pi y)) (S next) subject u body)
  | trm_castup a b => trm_castup (nom_sub pi next subject u a) (nom_sub pi next subject u b)
  | trm_castdn a => trm_castdn (nom_sub pi next subject u a)
  | trm_anno a b => trm_anno (nom_sub pi next subject u a) (nom_sub pi next subject u b)
  end.

Definition instantiate (x:var) (body u:trm) :=
  nom_sub (fun y => y) (S (Nat.max x (Nat.max (largest body) (largest u)))) x u body.

(* Alpha comparison uses the nearest enclosing binder on each side;
   unrelated free names, annotations and dangling slots stay distinct. *)
Fixpoint position (x:var) (s:list var) : option nat := match s with
 | [] => None
 | p :: ps => if Nat.eqb x p then Some 0 else option_map S (position x ps)
 end.
Definition same_var l r x y :=
 match position x l, position y r with
 | Some i, Some j => i = j | None, None => x = y | _, _ => False end.
Fixpoint same (l r:list var) (e d:trm) {struct e} : Prop := match e,d with
 | trm_star, trm_star => True
 | trm_top, trm_top => True
 | trm_dangling i, trm_dangling i' => i = i'
 | trm_var_f x, trm_var_f x' => same_var l r x x'
 | trm_app a b, trm_app a' b' => same l r a a' /\ same l r b b'
 | trm_abs p a b body, trm_abs p' a' b' body' => same l r a a' /\ same l r b b' /\ same (p :: l) (p' :: r) body body'
 | trm_prod p a b body, trm_prod p' a' b' body' => same l r a a' /\ same l r b b' /\ same (p :: l) (p' :: r) body body'
 | trm_castup a b, trm_castup a' b' => same l r a a' /\ same l r b b'
 | trm_castdn a, trm_castdn a' => same l r a a'
 | trm_anno a b, trm_anno a' b' => same l r a a' /\ same l r b b'
 | _,_ => False end.
Definition alpha := same [] [].

Fixpoint lc_trm (e:trm) : Prop := match e with
  | trm_star => True
  | trm_top => True
  | trm_dangling i => False
  | trm_var_f x => True
  | trm_app a b => lc_trm a /\ lc_trm b
  | trm_abs p a b body => lc_trm a /\ lc_trm b /\ lc_trm body
  | trm_prod p a b body => lc_trm a /\ lc_trm b /\ lc_trm body
  | trm_castup a b => lc_trm a /\ lc_trm b
  | trm_castdn a => lc_trm a
  | trm_anno a b => lc_trm a /\ lc_trm b
  end.

Inductive binding : Set := bind_sub (e A:trm).
Definition env := list (var * binding).
Fixpoint lookup (x:var) (G:env) : option binding := match G with
 | [] => None | (p,b)::tl => if Nat.eqb x p then Some b else lookup x tl end.
Definition binds x b G := lookup x G = Some b.
Definition fresh x (G:env) := ~ In x (List.map fst G).
Definition ok (G:env) := NoDup (List.map fst G).
Definition extend (G:env) (x:var) (b:binding) := (x,b)::G.
Definition empty : env := [].
Inductive reduct : trm -> trm -> Prop :=
 | reduct_beta : forall (p:var) (e3 A e1 e2:trm),
     lc_trm e3 ->
     lc_trm A ->
     lc_trm (trm_abs p e3 A e1) ->
     lc_trm e2 ->
     reduct (trm_app  ( (trm_abs p e3 A e1) )  e2)  (instantiate p  e1   e2 )
 | reduct_app : forall (e1 e2 e1':trm),
     lc_trm e2 ->
     reduct e1 e1' ->
     reduct (trm_app e1 e2) (trm_app e1' e2)
 | reduct_castdn : forall (e1 e1':trm),
     reduct e1 e1' ->
     reduct (trm_castdn e1) (trm_castdn e1')
 | reduct_castelim : forall (A e:trm),
     lc_trm A ->
     lc_trm e ->
     reduct (trm_castdn  ( (trm_castup A e) ) ) e
 | reduct_alpha : forall e d f g, alpha e f -> reduct f g -> alpha g d -> reduct e d.

Inductive sub : env -> trm -> trm -> trm -> Prop :=
 | sub_ax : forall (G:env),
     wf G ->
     sub G trm_star trm_star trm_star
 | sub_var_refl : forall (G:env) (x5:var) (A e:trm),
     wf G ->
      binds ( x5 ) ( (bind_sub e A) ) ( G )  ->
     sub G (trm_var_f x5) (trm_var_f x5) A
 | sub_var_trans : forall (G:env) (x5:var) (e2 A e1:trm),
      binds ( x5 ) ( (bind_sub e1 A) ) ( G )  ->
     sub G e1 e2 A ->
     sub G (trm_var_f x5) e2 A
 | sub_top : forall (G:env) (e A:trm),
      sub ( G ) ( e ) ( e ) ( A )  ->
     sub G e trm_top A
 | sub_top_refl : forall (G:env) (A:trm),
      sub ( G ) ( A ) ( A ) ( trm_star )  ->
     sub G trm_top trm_top A
 | sub_abs : forall (p:var) (L:vars) (G:env) (e1 A e2 e2' B:trm),
      sub ( G ) ( e1 ) ( e1 ) ( A )  ->
      sub ( G ) ( A ) ( A ) ( trm_star )  ->
      ( forall x5 , ~ In x5 L  ->  sub  ( extend G x5 (bind_sub e1 A) )   ( instantiate p e2 (trm_var_f x5) )   ( instantiate p e2' (trm_var_f x5) )   ( instantiate p B (trm_var_f x5) )   )  ->
      ( forall x5 , ~ In x5 L  ->  sub (  ( extend G x5 (bind_sub e1 A) )  ) (  ( instantiate p B (trm_var_f x5) )  ) (  ( instantiate p B (trm_var_f x5) )  ) ( trm_star )  )  ->
     sub G  ( (trm_abs p e1 A e2) )   ( (trm_abs p e1 A e2') )  (trm_prod p e1 A B)
 | sub_app : forall (p:var) (G:env) (e1 A e2 C e3 B:trm),
     sub G e1 e2 (trm_prod p e3 B C) ->
     sub G A e3 B ->
     sub G (trm_app e1 A) (trm_app e2 A)  (instantiate p  C   A )
 | sub_prod : forall (p:var) (L:vars) (G:env) (e A B A' B':trm),
     sub G A' A trm_star ->
      sub ( G ) ( e ) ( e ) ( A' )  ->
      sub ( G ) ( A ) ( A ) ( trm_star )  ->
      ( forall x5 , ~ In x5 L  ->   sub (  ( extend G x5 (bind_sub e A) )  ) (  ( instantiate p B (trm_var_f x5) )  ) (  ( instantiate p B (trm_var_f x5) )  ) ( trm_star )   )  ->
      ( forall x5 , ~ In x5 L  -> sub  ( extend G x5 (bind_sub e A') )   ( instantiate p B (trm_var_f x5) )   ( instantiate p B' (trm_var_f x5) )  trm_star )  ->
     sub G  ( (trm_prod p e A B) )   ( (trm_prod p e A' B') )  trm_star
 | sub_castup : forall (G:env) (B e1 e2 A:trm),
      sub ( G ) ( B ) ( B ) ( trm_star )  ->
     sub G e1 e2 A ->
     reduct B A ->
     sub G (trm_castup B e1) (trm_castup B e2) B
 | sub_castdn : forall (G:env) (e1 e2 B A:trm),
      sub ( G ) ( B ) ( B ) ( trm_star )  ->
     sub G e1 e2 A ->
     reduct A B ->
     sub G (trm_castdn e1) (trm_castdn e2) B
 | sub_sub : forall (G:env) (e1 e2 B A:trm),
     sub G e1 e2 A ->
     sub G A B trm_star ->
     sub G e1 e2 B
 | sub_alpha : forall G a b c a1 b1 c1,
     alpha a a1 -> alpha b b1 -> alpha c c1 -> sub G a1 b1 c1 -> sub G a b c
with wf : env -> Prop :=
 | wf_nil :
     wf  empty
 | wf_cons : forall (G:env) (x5:var) (e A:trm),
      sub ( G ) ( e ) ( e ) ( A )  ->
      sub ( G ) ( A ) ( A ) ( trm_star )  ->
      ( fresh x5 G)  ->
     wf  ( extend G x5 (bind_sub e A) ) .
