

Set Implicit Arguments.

Unset Strict Implicit.

From Stdlib Require Import List Arith.PeanoNat.
(* Root occurrences carry an atom from the finite free-name scope.
   Membership is a Boolean test so a name does not depend on which list
   entry witnessed it. None introduces a binder; Some keeps an outer occurrence. *)
Definition names (scope:list nat) : Set :=
  {x:nat | existsb (Nat.eqb x) scope = true}.

Definition funcomp {X Y Z} (g : Y -> Z) (f : X -> Y)  :=
  fun x => g (f x).

Class Subst1 (X : Set -> Type) (Y : Set -> Type) :=
  subst1 : forall {m n:Set}, (m -> X n) -> Y m -> Y n.

Notation "s [ sigma ]" := (@subst1 _ _ _ _ _ sigma s) (at level 7, left associativity, format "s '/' [ sigma ]") : subst_scope.

Notation "s [ sigma ; tau ]" := (subst1  sigma tau s) (at level 7, left associativity, format "s '/' [ sigma ; '/'  tau ]") : subst_scope.

Notation "[ sigma ]" := (@subst1 _ _ _ _ _ sigma) (at level 1, left associativity) : fscope.

Arguments funcomp {X Y Z} (g)%fscope (f)%fscope.

Notation "f >> g" := (funcomp g f)   (at level 50).

Open Scope subst_scope.

Definition scons {X : Type} {n : Set} (x : X) (f : n -> X) (m : (option n)) : X :=
  match m with
  | None => x
  | Some i => f i
  end.

Notation "x .: f" := (@scons _ _ x f) (at level 55) : subst_scope.

Definition ren (m n : Set) : Type := m -> n.

Definition bound {n : Set} : (option n) := None.

Definition shift {n : Set} : ren n (option n) :=
  Some.

Definition up_ren m n (xi : ren m n) : ren (option m) (option n) :=
  bound .: xi >> shift.

Definition var_zero {n : Set} : (option n) := None.

Class Var (X : Set -> Type) :=
  ids : forall {m:Set}, m -> X m.

Module CommaNotation.

Notation "s , sigma" := (scons s sigma) (at level 60, format "s ,  sigma", right associativity) : subst_scope.

End CommaNotation.

Notation "s '..'" := (scons s ids) (at level 1, format "s ..") : subst_scope.

Notation "↑" := (shift) : subst_scope.
