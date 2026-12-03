From Stdlib Require Import List.

(* pure lambda-terms M, N, .. *)
Inductive pure_term : Type :=
  | pure_var : nat -> pure_term
  | pure_app : pure_term -> pure_term -> pure_term
  | pure_abs : pure_term -> pure_term.

Inductive poly_type : Type :=
 | poly_var (x:nat) | poly_arr (s t:poly_type) | poly_abs (x:nat) (body:poly_type).

Fixpoint fresh_bound (s:poly_type) : nat :=
 match s with poly_var x=>S x | poly_arr a b=>Nat.max (fresh_bound a) (fresh_bound b)
 | poly_abs x b=>Nat.max (S x) (fresh_bound b) end.
Fixpoint free x s := match s with
 | poly_var y=>Nat.eqb x y | poly_arr a b=>orb (free x a) (free x b)
 | poly_abs y b=>andb (negb (Nat.eqb x y)) (free x b) end.
Fixpoint resolve (x:nat) (env:list (nat*nat)) :=
 match env with nil=>None | (a,b)::tl=>if Nat.eqb x a then Some b else resolve x tl end.
Fixpoint subst_at env next x u s := match s with
 | poly_var y=>match resolve y env with Some z=>poly_var z
               | None=>if Nat.eqb x y then u else poly_var y end
 | poly_arr a b=>poly_arr (subst_at env next x u a) (subst_at env next x u b)
 | poly_abs y b=>poly_abs next (subst_at ((y,next)::env) (S next) x u b) end.
Definition inst x t s := subst_at nil (Nat.max (fresh_bound t) (fresh_bound s)) x t s.
Fixpoint same_var (env:list(nat*nat)) x y := match env with
 | nil=>Nat.eqb x y | (a,b)::r=>if Nat.eqb x a then Nat.eqb y b
                   else if Nat.eqb y b then false else same_var r x y end.
Fixpoint alpha_at env s t := match s,t with
 | poly_var x,poly_var y=>same_var env x y
 | poly_abs x a,poly_abs y b=>alpha_at ((x,y)::env) a b
 | poly_arr a b,poly_arr c d=>andb (alpha_at env a c) (alpha_at env b d)
 | _,_=>false end.
Definition alpha s t := alpha_at nil s t=true.

Definition environment := list poly_type.

(*
  Curry-style System F Type Assignment predicate
  Γ ⊢ M : τ is (type_assignment Γ M τ)
*)
Inductive type_assignment : environment -> pure_term -> poly_type -> Prop :=
| type_assignment_var {Gamma x t} :
    nth_error Gamma x = Some t ->
    type_assignment Gamma (pure_var x) t
| type_assignment_app {Gamma M N s t} :
    type_assignment Gamma M (poly_arr s t) -> type_assignment Gamma N s ->
    type_assignment Gamma (pure_app M N) t
| type_assignment_abs {Gamma M s t} :
    type_assignment (s :: Gamma) M t ->
    type_assignment Gamma (pure_abs M) (poly_arr s t)
| type_assignment_alpha {Gamma M s t} :
    type_assignment Gamma M s -> alpha s t -> type_assignment Gamma M t
| type_assignment_inst {Gamma M x s t} :
    type_assignment Gamma M (poly_abs x s) -> type_assignment Gamma M (inst x t s)
| type_assignment_gen {Gamma M s x} :
    Forall (fun a=> free x a = false) Gamma -> type_assignment Gamma M s ->
    type_assignment Gamma M (poly_abs x s).

Definition SysF_TYP : pure_term -> Prop :=
  fun M => exists Gamma t, type_assignment Gamma M t.
