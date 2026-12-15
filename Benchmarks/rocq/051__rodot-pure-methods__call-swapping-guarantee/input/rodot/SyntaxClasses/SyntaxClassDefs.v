Set Implicit Arguments.

Require Import Coq.Bool.Bool.

Require Import Stdlib.Init.Sumbool.

Require Import LibExtra.

Generalizable Variables A B.

Declare Scope syntax_scope.

Delimit Scope syntax_scope with S.

Open Scope syntax_scope.

Class Openable (A : Set) := open_rec : nat -> var -> A -> A.

Class FreeVar (A : Set) := fv : A -> vars.

Class SubstVar (A : Set) := subst_var : var -> var -> A -> A.

Bind Scope syntax_scope with Openable FreeVar SubstVar.

Arguments open_rec _ _ _ _ !_ /.

Arguments fv _ _ !_ /.

Arguments subst_var _ _ _ _ !_ /.

Class AbstractSyntax (A : Set) `(Openable A) `(FreeVar A) `(SubstVar A).

Notation "z '/[' x '->' y ']'" :=
  (subst_var x y z) (x at level 69, at level 7, left associativity) : syntax_scope.

Notation subst_vars := (vars_zip_map subst_var) (only parsing).

Notation "z '/[' xs '-->' ys ']'" :=
  (subst_vars xs ys z) (xs at level 69, at level 7, left associativity) : syntax_scope.

Notation open := (open_rec 0) (only parsing).

Definition closed `{AS: Openable A} a :=
  forall n x, open_rec n x a = a.

Notation "z '/[#' n '->' y ']'" :=
  (open_rec n y z) (n at level 69, at level 7, left associativity) : syntax_scope.

Notation "z '/[->' y ']'" :=
  (open y z) (at level 7, left associativity) : syntax_scope.

Class Sealable (A: Set) := seal_rec: nat -> var -> A -> A.

Bind Scope syntax_scope with Sealable.

Arguments seal_rec _ _ _ _ !_ /.

Notation seal := (seal_rec 0).

Definition sealed `{AS: Sealable A} a :=
  forall x, seal x a = a.

Notation "z '/[->>' y ']'" :=
  (seal y z) (at level 7) : syntax_scope.

Notation "z '/[#' n '->>' y ']'" :=
  (seal_rec n y z) (n at level 69, at level 7) : syntax_scope.

Class Closing `(AS: AbstractSyntax A) :=
  close_rec : nat -> var -> A -> A.

Bind Scope syntax_scope with Closing.

Notation close := (close_rec 0).

Arguments close_rec : simpl never.

Definition close_depth_rec `{Cl : Closing A} n x a d :=
  close_rec (n + d) x a.

Arguments close_depth_rec _ _ _ _ _ _ _ _ !_ /.

Notation "z '/[#' n '<-' x ']'" :=
  (close_rec n x z) (n at level 69, at level 7, left associativity) : syntax_scope.

Notation "z '/[<-' x ']'" :=
  (close x z) (x at level 69, at level 7, left associativity) : syntax_scope.

Notation fv_env := (fv_in_values fv).
