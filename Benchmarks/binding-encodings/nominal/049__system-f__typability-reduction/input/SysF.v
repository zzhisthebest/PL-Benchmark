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
Definition exchange x y a := if Nat.eqb a x then y else if Nat.eqb a y then x else a.
Fixpoint swap x y s := match s with
 | poly_var a=>poly_var (exchange x y a)
 | poly_arr a b=>poly_arr (swap x y a) (swap x y b)
 | poly_abs a b=>poly_abs (exchange x y a) (swap x y b) end.
Inductive alpha : poly_type->poly_type->Prop :=
 | alpha_var : forall x, alpha (poly_var x) (poly_var x)
 | alpha_arr : forall a b c d,alpha a c -> alpha b d -> alpha (poly_arr a b) (poly_arr c d)
 | alpha_abs : forall x a y b z,z<>x -> z<>y -> free z a=false -> free z b=false ->
    alpha (swap x z a) (swap y z b) -> alpha (poly_abs x a) (poly_abs y b).
Fixpoint depth s := match s with poly_var _=>1 | poly_arr a b=>S(Nat.max (depth a) (depth b))
 | poly_abs _ b=>S(depth b) end.
Fixpoint subst_at fuel x u s := match fuel with 0=>s | S k=> match s with
 | poly_var y=>if Nat.eqb x y then u else s
 | poly_arr a b=>poly_arr (subst_at k x u a) (subst_at k x u b)
 | poly_abs y b=>if Nat.eqb x y then s else if free y u then
    let z:=Nat.max (S x) (Nat.max (fresh_bound u) (fresh_bound s)) in
    poly_abs z (subst_at k x u (swap y z b))
    else poly_abs y (subst_at k x u b) end end.
Definition inst x t s := subst_at (depth s) x t s.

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
