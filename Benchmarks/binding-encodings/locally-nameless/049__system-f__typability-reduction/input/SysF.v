From Stdlib Require Import List.

(* pure lambda-terms M, N, .. *)
Inductive pure_term : Type :=
  | pure_var : nat -> pure_term
  | pure_app : pure_term -> pure_term -> pure_term
  | pure_abs : pure_term -> pure_term.

Inductive syntax (A:Set) : Set :=
 | v (a:A) | arr (s t:syntax A) | all (s:syntax (option A)).
Arguments v {A}. Arguments arr {A}. Arguments all {A}.
Definition poly_type := syntax nat.
Definition poly_var := @v nat.
Definition poly_arr := @arr nat.
Definition poly_abs := @all nat.
Fixpoint ren {A B:Set} (f:A->B) (s:syntax A) : syntax B :=
 match s with v x=>v(f x) | arr a b=>arr (ren f a) (ren f b)
 | all b=>all (ren (option_map f) b) end.
Fixpoint subst {A B:Set} (f:A->syntax B) (s:syntax A) : syntax B :=
 match s with v x=>f x | arr a b=>arr (subst f a) (subst f b)
 | all b=>all (subst (fun o=>match o with None=>v None | Some y=>ren (@Some B) (f y) end) b) end.
Definition close x (s:poly_type) := ren (fun a=>if Nat.eqb x a then None else Some a) s.
Definition inst (t:poly_type) (b:syntax(option nat)) :=
 subst (fun o=>match o with None=>t | Some y=>v y end) b.
Fixpoint occurs {A:Set} (f:A->bool) (s:syntax A) :=
 match s with v x=>f x | arr a b=>orb (occurs f a) (occurs f b)
 | all b=>occurs (fun o=>match o with None=>false|Some y=>f y end) b end.
Definition free x (s:poly_type) := occurs (Nat.eqb x) s.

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
| type_assignment_inst {Gamma M b t} :
    type_assignment Gamma M (poly_abs b) -> type_assignment Gamma M (inst t b)
| type_assignment_gen {Gamma M s x} :
    Forall (fun a=> free x a = false) Gamma -> type_assignment Gamma M s ->
    type_assignment Gamma M (poly_abs (close x s)).

Definition SysF_TYP : pure_term -> Prop :=
  fun M => exists Gamma t, type_assignment Gamma M t.
