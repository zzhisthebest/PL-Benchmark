Require Export cbpv.autosubst2.axioms.

Set Implicit Arguments.

Unset Strict Implicit.

Fixpoint fin (n : nat) : Type :=
  match n with
  | 0 => False
  | S m => option (fin m)
  end.

Definition null {T} (i : fin 0) : T := match i with end.

Definition scons {X : Type} {n : nat} (x : X) (f : fin n -> X) (m : fin (S n)) : X :=
  match m with
  | None => x
  | Some i => f i
  end.

Declare Scope fscope.

Declare Scope subst_scope.

Open Scope subst_scope.

Notation "x .: f" := (@scons _ _ x f) (at level 55) : subst_scope.

Module CommaNotation.

Notation "s , sigma" := (scons s sigma) (at level 60, format "s ,  sigma", right associativity) : subst_scope.

End CommaNotation.
