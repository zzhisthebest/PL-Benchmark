Set Implicit Arguments.

Require Import GUnionInter.

Inductive RS : Mode -> typ -> typ -> Prop :=
| RSInt : forall m, RS m typ_int typ_int
| RSTB1 : forall A m, RS m A (mode_to_sub m)
| RSFun : forall A B C D m, RS (flip m) A C -> RS m B D -> RS m (typ_arrow A B) (typ_arrow C D)
| RLeft  : forall A B C m, RS m A C -> RS m (choose m A B) C
| RRight : forall A B C m, RS m B C -> RS m (choose m A B) C
| RBoth  : forall A B C m, RS m A B -> RS m A C -> RS m A (choose m B C)
| RSSym : forall m A B, RS (flip m) B A -> RS m A B.


Lemma R_sym : forall m A B, R m A B -> R (flip m) B A.
Proof.
  intros m A B H. induction H; destruct m; simpl in *;
    first [ apply STB1 | apply STB2 | apply SInt
          | apply SFun; assumption
          | apply SLeft1; assumption | apply SLeft2; assumption
          | apply SRight1; assumption | apply SRight2; assumption
          | apply SBoth1; assumption | apply SBoth2; assumption ].
Qed.

Theorem sound : forall m A B, R m A B -> RS m A B.
Proof.
  intros m A B H. induction H.
  - apply RSInt.
  - apply RSTB1.
  - apply RSSym. apply RSTB1.
  - apply RSFun; assumption.
  - apply RLeft; assumption.
  - apply RSSym. apply RLeft. apply RSSym. destruct m; assumption.
  - apply RRight; assumption.
  - apply RSSym. apply RRight. apply RSSym. destruct m; assumption.
  - apply RBoth; assumption.
  - apply RSSym. destruct m; simpl in *; apply RBoth; apply RSSym; assumption.
Qed.

Theorem complete : forall m A B, RS m A B -> R m A B.
Proof.
  intros m A B H. induction H.
  - apply SInt.
  - apply STB1.
  - apply SFun; assumption.
  - apply SLeft1; assumption.
  - apply SRight1; assumption.
  - apply SBoth1; assumption.
  - apply R_sym in IHRS. destruct m; exact IHRS.
Qed.
