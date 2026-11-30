Require Import Arith Lia Bool List Nat Datatypes String.

Set Default Proof Using "Type".

Open Scope string_scope.

Declare Scope tree_scope.

Global Open Scope tree_scope.

Inductive Tree:  Set :=
  | Ref : string -> Tree
  | Node : Tree
  | App : Tree -> Tree -> Tree
.

Notation "△" := Node : tree_scope.

Notation "x @ y" := (App x y) (at level 65, left associativity) : tree_scope.

Definition K := △ @ △.

Definition S1 x := △ @ (△@x).

Definition I := S1 K @ K.

Inductive program : Tree -> Prop :=
| pr_leaf : program △
| pr_stem : forall M, program M -> program (△ @ M)
| pr_fork : forall M N, program M -> program N -> program (△ @ M@ N)
.

Fixpoint occurs x M :=
  match M with
  | Ref y => eqb x y
  | △ => false
  | M1@ M2 => (occurs x M1) || (occurs x M2)
  end.

Fixpoint star x M :=
  match M with
  | Ref y =>  if eqb x y then I else (K@ (Ref y))
  | △ => K@ △
  | App M1 M2 => if occurs x (M1 @ M2)
                 then S1 (star x M1) @ (star x M2)
                 else K@ (M1 @ M2)
  end.

Notation "\" := star : tree_scope.

Definition wait2 M N x :=  S1 (S1 (S1 (K @ M) @ (K @ N)) @ (K @ x)) @ I.

Definition omega21 := K @ (△ @ (△ @ I)).

Definition omega22 :=  \ "w" (\ "f" (wait2 (Ref "w") (Ref "w") (Ref "f"))).
