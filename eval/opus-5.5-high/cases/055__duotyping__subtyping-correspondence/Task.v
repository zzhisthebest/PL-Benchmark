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

Lemma flip_flip : forall m, flip (flip m) = m.
Proof. destruct m; reflexivity. Qed.

Lemma RS_sym' : forall m A B, RS m A B -> RS (flip m) B A.
Proof. intros m A B H. apply RSSym. rewrite flip_flip. exact H. Qed.

Theorem sound : forall m A B, R m A B -> RS m A B.
Proof.
  intros m A B H; induction H.
  - apply RSInt.
  - apply RSTB1.
  - apply RSSym. apply RSTB1.
  - apply RSFun; assumption.
  - apply RLeft; assumption.
  - apply RSSym. apply RLeft. apply RS_sym'. assumption.
  - apply RRight; assumption.
  - apply RSSym. apply RRight. apply RS_sym'. assumption.
  - apply RBoth; assumption.
  - apply RSSym. apply RBoth; apply RS_sym'; assumption.
Qed.

Lemma R_sym : forall m A B, R m A B -> R (flip m) B A.
Proof.
  intros m A B H; induction H.
  - apply SInt.
  - pose proof (STB2 A (flip m)) as H. rewrite flip_flip in H. exact H.
  - apply STB1.
  - apply SFun; assumption.
  - pose proof (@SLeft2 C A B (flip m) IHR) as H'. rewrite ?flip_flip in H'. exact H'.
  - pose proof (@SLeft1 B C A (flip m) IHR) as H'. rewrite ?flip_flip in H'. exact H'.
  - pose proof (@SRight2 C A B (flip m) IHR) as H'. rewrite ?flip_flip in H'. exact H'.
  - pose proof (@SRight1 B C A (flip m) IHR) as H'. rewrite ?flip_flip in H'. exact H'.
  - pose proof (@SBoth2 B C A (flip m) IHR1 IHR2) as H'. rewrite ?flip_flip in H'. exact H'.
  - pose proof (@SBoth1 C A B (flip m) IHR1 IHR2) as H'. rewrite ?flip_flip in H'. exact H'.
Qed.

Theorem complete : forall m A B, RS m A B -> R m A B.
Proof.
  intros m A B H; induction H.
  - apply SInt.
  - apply STB1.
  - apply SFun; assumption.
  - apply SLeft1; assumption.
  - apply SRight1; assumption.
  - apply SBoth1; assumption.
  - apply R_sym in IHRS. rewrite flip_flip in IHRS. exact IHRS.
Qed.
