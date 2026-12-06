Require Import TLC.LibLN.

Require Import Program.Equality.

Require Import Coq.Lists.ListSet.

From Coq Require Export Lists.List.

Export ListNotations.

Require Import Coq.Strings.String.

Inductive typ : Set :=
 | t_top : typ
 | t_int : typ
 | t_bot : typ
 | t_arrow : typ -> typ -> typ
 | t_union : typ -> typ -> typ
 | t_unit : typ.

Notation "x ~: T" := (x ~ T)
 (at level 23, left associativity) : env_scope.

Reserved Notation "A <: B" (at level 80).

Inductive subtyping : typ -> typ -> Prop :=
 | s_top : forall A,
   A <: t_top
 | s_int :
     t_int <: t_int
 | s_unit :
    t_unit <: t_unit
 | s_arrow : forall (A1 A2 B1 B2:typ),
     B1 <: A1 ->
     A2 <: B2 ->
     (t_arrow A1 A2) <: (t_arrow B1 B2)
 | s_ora : forall (A1 A2 A:typ),
     A1 <: A ->
     A2 <: A ->
     (t_union A1 A2) <: A
 | s_orb : forall (A A1 A2:typ),
     A <: A1 ->
     A <: (t_union A1 A2)
 | s_orc : forall (A A1 A2:typ),
     A <: A2 ->
     A <: (t_union A1 A2)
 | s_bot : forall A,
     t_bot <: A
where "A <: B" := (subtyping A B) : env_scope.

Inductive bottomlike : typ -> Prop :=
 | bl_bot :
     bottomlike t_bot
 | bl_or : forall (A B:typ),
     bottomlike A ->
     bottomlike B ->
     bottomlike (t_union A B).

Definition DisjSpec A B := forall C, C <: A /\ C <: B -> bottomlike C.

Notation "A *s B" := (DisjSpec A B) (at level 80).

Reserved Notation "A *a B" (at level 80).

Inductive disjointness : typ -> typ -> Prop :=
 | ad_btmr : forall (A:typ),
      A *a t_bot
 | ad_btml : forall (A:typ),
     t_bot *a A
 | ad_intl : forall (A B:typ),
     t_int *a (t_arrow A B)
 | ad_intr : forall (A B:typ),
     (t_arrow A B) *a t_int
 | ad_unit_intl :
      t_unit *a t_int
 | ad_unit_intr :
      t_int *a t_unit
 | ad_unit_arrowl: forall A B,
      t_unit *a (t_arrow A B)
 | ad_unit_arrowr: forall A B,
      (t_arrow A B) *a t_unit
 | ad_orl : forall (A B C:typ),
     A *a C ->
     B *a C ->
     (t_union A B) *a C
 | ad_orr : forall (C A B:typ),
     A *a C ->
     B *a C ->
     C *a (t_union A B)
where "A *a B" := (disjointness A B).

Require Import Program.Equality.

Lemma sub_union_inv : forall C1 C2 D, t_union C1 C2 <: D -> C1 <: D /\ C2 <: D.
Proof.
  intros C1 C2 D H. dependent induction H;
  try (specialize (IHsubtyping _ _ eq_refl));
  intuition (eauto using subtyping).
Qed.

Lemma sound_gen : forall A B, A *a B -> forall C, C <: A -> C <: B -> bottomlike C.
Proof.
  intros A B H. induction H; intros D; induction D; intros H1 H2;
  try solve [constructor];
  try solve [apply sub_union_inv in H1; apply sub_union_inv in H2;
             constructor; intuition];
  try solve [inversion H1; subst; eauto];
  try solve [inversion H2; subst; eauto].
Qed.

Theorem Disj_soundness : forall A B, A *a B -> A *s B.
Proof.
  intros A B H C [H1 H2]. eapply sound_gen; eauto.
Qed.

Lemma spec_union_l : forall A1 A2 B, t_union A1 A2 *s B -> A1 *s B /\ A2 *s B.
Proof.
  unfold DisjSpec; split; intros C [? ?]; apply H; split; eauto using subtyping.
Qed.

Lemma spec_union_r : forall A B1 B2, A *s t_union B1 B2 -> A *s B1 /\ A *s B2.
Proof.
  unfold DisjSpec; split; intros C [? ?]; apply H; split; eauto using subtyping.
Qed.

Lemma compl_gen : forall A B, A *s B -> A *a B /\ B *a A.
Proof.
  induction A; intros B; induction B; intros H;
  try solve [split; constructor];
  try solve [apply spec_union_l in H; destruct H as [Ha Hb];
             apply IHA1 in Ha; apply IHA2 in Hb;
             split; constructor; intuition];
  try solve [apply spec_union_r in H; destruct H as [Ha Hb];
             apply IHB1 in Ha; apply IHB2 in Hb;
             split; constructor; intuition];
  exfalso; unfold DisjSpec in H;
  first [ assert (Hc: bottomlike t_int) by (apply H; split; constructor)
        | assert (Hc: bottomlike t_unit) by (apply H; split; constructor)
        | assert (Hc: bottomlike (t_arrow t_top t_bot))
            by (apply H; split; constructor; constructor) ];
  inversion Hc.
Qed.

Theorem Disj_completeness : forall A B, A *s B -> A *a B.
Proof.
  intros A B H. exact (proj1 (compl_gen A B H)).
Qed.
