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

Lemma sub_bot_inv : forall C, C <: t_bot -> bottomlike C.
Proof.
  intros C H. dependent induction H; try constructor; auto.
Qed.

Lemma sub_union_l_inv : forall C1 C2 A, t_union C1 C2 <: A -> C1 <: A /\ C2 <: A.
Proof.
  intros. dependent induction H.
  - split; constructor.
  - auto.
  - destruct (IHsubtyping C1 C2); auto. split; apply s_orb; auto.
  - destruct (IHsubtyping C1 C2); auto. split; apply s_orc; auto.
Qed.

Lemma sub_union_r_inv : forall C A B, C <: t_union A B ->
  C = t_bot \/ C <: A \/ C <: B \/ (exists C1 C2, C = t_union C1 C2).
Proof.
  intros C A B H. dependent destruction H.
  - right; right; right. eauto.
  - right; left. auto.
  - right; right; left. auto.
  - left. auto.
Qed.

Ltac atoms h1 h2 :=
  first [ solve [inversion h1] | solve [inversion h2] | constructor ].

Theorem Disj_soundness : forall A B, A *a B -> A *s B.
Proof.
  intros A B H. induction H; unfold DisjSpec in *.
  { intros D [h1 h2]. apply sub_bot_inv; auto. }
  { intros D [h1 h2]. apply sub_bot_inv; auto. }
  all: try (intros D [h1 h2]; revert h1 h2; induction D; intros h1 h2;
       first [ solve [atoms h1 h2] | (apply sub_union_l_inv in h1; apply sub_union_l_inv in h2; destruct h1, h2; constructor; auto) ]; fail).
  - intros D [h1 h2]. revert h1 h2. induction D; intros h1 h2.
    all: try (destruct (sub_union_r_inv _ _ _ h1) as [?|[?|[?|[? [? ?]]]]]; first [discriminate | subst; constructor | (eapply IHdisjointness1; split; eassumption) | (eapply IHdisjointness2; split; eassumption)]; fail).
    + apply sub_union_l_inv in h1; apply sub_union_l_inv in h2;
         destruct h1, h2; constructor; auto.
  - intros D [h1 h2]. revert h1 h2. induction D; intros h1 h2.
    all: try (destruct (sub_union_r_inv _ _ _ h2) as [?|[?|[?|[? [? ?]]]]]; first [discriminate | subst; constructor | (eapply IHdisjointness1; split; eassumption) | (eapply IHdisjointness2; split; eassumption)]; fail).
    + apply sub_union_l_inv in h1; apply sub_union_l_inv in h2;
         destruct h1, h2; constructor; auto.
Qed.
Lemma disj_union_l : forall A1 A2 B, t_union A1 A2 *s B -> A1 *s B /\ A2 *s B.
Proof.
  unfold DisjSpec; intros; split; intros C [h1 h2]; apply H; split; auto;
  [apply s_orb | apply s_orc]; auto.
Qed.

Lemma disj_union_r : forall A B1 B2, A *s t_union B1 B2 -> A *s B1 /\ A *s B2.
Proof.
  unfold DisjSpec; intros; split; intros C [h1 h2]; apply H; split; auto;
  [apply s_orb | apply s_orc]; auto.
Qed.

Local Hint Constructors subtyping : core.

Lemma disj_sym : forall A B, A *a B -> B *a A.
Proof.
  intros A B H; induction H; try constructor; auto.
Qed.

Ltac witness H W :=
  exfalso;
  assert (bottomlike W) as Hbl by (apply H; split; solve [eauto 3]);
  inversion Hbl.

Theorem Disj_completeness : forall A B, A *s B -> A *a B.
Proof.
  intros A; induction A; intros B; induction B; intros H.
  all: first
    [ apply ad_btml
    | apply ad_btmr
    | (apply ad_orl; [ apply IHA1 | apply IHA2 ]; apply disj_union_l in H; destruct H; assumption)
    | (apply ad_orr; [ apply disj_sym; apply IHB1 | apply disj_sym; apply IHB2 ]; apply disj_union_r in H; destruct H; assumption)
    | solve [constructor]
    | witness H t_top | witness H t_int | witness H t_unit
    | witness H (t_arrow t_top t_bot) ].
Qed.
