Require Export strictness.autosubst2.axioms.

Set Implicit Arguments.

Unset Strict Implicit.

Fixpoint fin (n : nat) : Set :=
  match n with
  | 0 => False
  | S m => option (fin m)
  end.

Definition ren (m n : nat) : Type := fin m -> fin n.

Definition var_zero {n : nat} : fin (S n) := None.

Definition shift {n : nat} : ren n (S n) :=
  Some.

Definition scons {X : Type} {n : nat} (x : X) (f : fin n -> X) (m : fin (S n)) : X :=
  match m with
  | None => x
  | Some i => f i
  end.

Declare Scope fscope.

Declare Scope subst_scope.

Arguments funcomp {X Y Z} (g) (f).

Notation "f >> g" := (funcomp g f) (at level 50).

Open Scope subst_scope.

Notation "x .: f" := (@scons _ _ x f) (at level 55) : subst_scope.

Definition up_ren m n (xi : ren m n) : ren (S m) (S n) :=
  var_zero .: xi >> shift.

Fixpoint shift_p (p : nat) {n} : ren n (p + n) :=
  fun n => match p with
        | 0 => n
        | S p => Some (shift_p p n)
        end.

Module CommaNotation.

Notation "s , sigma" := (scons s sigma) (at level 60, format "s ,  sigma", right associativity) : subst_scope.

End CommaNotation.
