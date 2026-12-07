Require Import AmberBase.

Require Import Metalib.Metatheory.

Require Import Program.Equality.

Definition env_mode := list ( Mode).

Definition eqMode (a b: Mode)  : bool :=
  match a,b with
  | Pos, Pos => true
  | Neg, Neg => true
  | _,_ => false
  end.

Fixpoint amber_cov (Ea : env_amber) (Em : env_mode) (T:typ) (m:Mode) : typ :=
  match Ea, Em with
  | (X,Y)::E, m'::Em' => if (eqMode m' m) then amber_cov E Em' (subst_tt X Y T) m
                         else amber_cov E Em' T m
  | _,_ => T
  end.

Require Import Lia.
Require Import Bool.

(* ================= Helper development for amber_complete ================= *)

Fixpoint fvT (T : typ) : atoms :=
  match T with
  | typ_top => {}
  | typ_nat => {}
  | typ_bvar _ => {}
  | typ_fvar X => {{X}}
  | typ_arrow A B => fvT A \u fvT B
  | typ_mu A => fvT A
  end.

Fixpoint rename (f : atom -> atom) (T : typ) : typ :=
  match T with
  | typ_top => typ_top
  | typ_nat => typ_nat
  | typ_bvar j => typ_bvar j
  | typ_fvar X => typ_fvar (f X)
  | typ_arrow A B => typ_arrow (rename f A) (rename f B)
  | typ_mu A => typ_mu (rename f A)
  end.

Lemma rename_open_rec : forall f T K V,
    rename f (open_tt_rec K V T) = open_tt_rec K (rename f V) (rename f T).
Proof.
  induction T as [| | n | a | T IHT | T1 IHT1 T2 IHT2]; intros K V; simpl; try reflexivity.
  - destruct (K === n); simpl; reflexivity.
  - rewrite IHT; reflexivity.
  - rewrite IHT1, IHT2; reflexivity.
Qed.

Lemma rename_ext : forall f g T,
    (forall y, y \in fvT T -> f y = g y) -> rename f T = rename g T.
Proof.
  induction T as [| | n | a | T IHT | T1 IHT1 T2 IHT2]; intros H; simpl; try reflexivity.
  - rewrite H; [reflexivity | simpl; fsetdec].
  - rewrite IHT; try reflexivity.
    intros y Hy; apply H; simpl; fsetdec.
  - rewrite IHT1, IHT2; try reflexivity;
      intros y Hy; apply H; simpl; fsetdec.
Qed.

Lemma rename_id : forall f T,
    (forall y, y \in fvT T -> f y = y) -> rename f T = T.
Proof.
  induction T as [| | n | a | T IHT | T1 IHT1 T2 IHT2]; intros H; simpl; try reflexivity.
  - rewrite H; [reflexivity | simpl; fsetdec].
  - rewrite IHT; try reflexivity.
    intros y Hy; apply H; simpl; fsetdec.
  - rewrite IHT1, IHT2; try reflexivity;
      intros y Hy; apply H; simpl; fsetdec.
Qed.

Fixpoint lcn (k : nat) (T : typ) : Prop :=
  match T with
  | typ_top => True
  | typ_nat => True
  | typ_bvar j => j < k
  | typ_fvar _ => True
  | typ_arrow A B => lcn k A /\ lcn k B
  | typ_mu A => lcn (S k) A
  end.

Lemma lcn_mono : forall T k k', lcn k T -> k <= k' -> lcn k' T.
Proof.
  induction T as [| | n | a | T IHT | T1 IHT1 T2 IHT2]; intros k k' H Hk;
    simpl in *; auto.
  - lia.
  - eapply IHT; eauto. lia.
  - destruct H; split; eauto.
Qed.

Lemma lcn_open_id : forall T K V, lcn K T -> open_tt_rec K V T = T.
Proof.
  induction T as [| | n | a | T IHT | T1 IHT1 T2 IHT2]; intros K V H;
    simpl in *; try reflexivity.
  - destruct (K === n); [lia | reflexivity].
  - rewrite IHT; auto.
  - destruct H. rewrite IHT1, IHT2; auto.
Qed.

Lemma lcn_open_id0 : forall U K V, lcn 0 U -> open_tt_rec K V U = U.
Proof.
  intros. apply lcn_open_id. eapply lcn_mono; eauto. lia.
Qed.

Lemma lcn_open_inv : forall A K X,
    lcn K (open_tt_rec K (typ_fvar X) A) -> lcn (S K) A.
Proof.
  induction A as [| | n | a | A IHA | A1 IHA1 A2 IHA2]; intros K X H;
    simpl in *; auto.
  - destruct (K === n); simpl in *; lia.
  - eapply IHA; eauto.
  - destruct H; split; eauto.
Qed.

Lemma subst_tt_open_rec : forall Z U T K V,
    lcn 0 U ->
    subst_tt Z U (open_tt_rec K V T) =
    open_tt_rec K (subst_tt Z U V) (subst_tt Z U T).
Proof.
  induction T as [| | n | a | T IHT | T1 IHT1 T2 IHT2]; intros K V HU; simpl;
    try reflexivity.
  - destruct (K === n); simpl; reflexivity.
  - destruct (a == Z); [symmetry; apply lcn_open_id0; auto | reflexivity].
  - rewrite IHT; auto.
  - rewrite IHT1, IHT2; auto.
Qed.

Lemma subst_tt_fresh : forall Z U T,
    Z \notin fvT T -> subst_tt Z U T = T.
Proof.
  induction T as [| | n | a | T IHT | T1 IHT1 T2 IHT2]; intros H; simpl in *; try reflexivity.
  - destruct (a == Z); [subst; fsetdec | reflexivity].
  - rewrite IHT; try reflexivity; fsetdec.
  - rewrite IHT1, IHT2; try reflexivity; fsetdec.
Qed.

Lemma subst_open_var : forall Z U T K X, lcn 0 U ->
    X <> Z ->
    subst_tt Z U (open_tt_rec K (typ_fvar X) T) =
    open_tt_rec K (typ_fvar X) (subst_tt Z U T).
Proof.
  intros Z U T K X HU ?. rewrite subst_tt_open_rec; auto. simpl.
  destruct (X == Z); [contradiction | reflexivity].
Qed.

Lemma open_rec_inj : forall A B K X,
    X \notin fvT A -> X \notin fvT B ->
    open_tt_rec K (typ_fvar X) A = open_tt_rec K (typ_fvar X) B -> A = B.
Proof.
  induction A as [| | n | a | A IHA | A1 IHA1 A2 IHA2]; intros B K X HA HB H; destruct B; simpl in H, HA, HB;
    repeat (match goal with
            | [ H : context [ K === ?n ] |- _ ] => destruct (K === n)
            end);
    try discriminate;
    try (inversion H; subst; reflexivity);
    try (exfalso; inversion H; subst; fsetdec; fail).
  - inversion H; subst. f_equal. eapply IHA; eauto.
  - inversion H; subst. f_equal.
    + apply (IHA1 B1 K X); [fsetdec | fsetdec | assumption].
    + apply (IHA2 B2 K X); [fsetdec | fsetdec | assumption].
Qed.

(* ---------- occurrence relation ---------- *)

Inductive nm : Set := NF (x : atom) | NB (k : nat).

Definition tm (n : nm) : typ :=
  match n with NF x => typ_fvar x | NB k => typ_bvar k end.

Definition up (n : nm) : nm :=
  match n with NF x => NF x | NB k => NB (S k) end.

Fixpoint occ (r : bool) (n : nm) (P Q : typ) {struct P} : Prop :=
  match P with
  | typ_arrow P1 P2 =>
      match Q with
      | typ_arrow Q1 Q2 => occ (negb r) n P1 Q1 \/ occ r n P2 Q2
      | _ => False
      end
  | typ_mu P1 =>
      match Q with
      | typ_mu Q1 => occ r (up n) P1 Q1 \/
                     (occ false (NB 0) P1 Q1 /\ occ (negb r) (up n) P1 Q1)
      | _ => False
      end
  | typ_fvar _ => r = true /\ P = tm n /\ Q = tm n
  | typ_bvar _ => r = true /\ P = tm n /\ Q = tm n
  | _ => False
  end.

Lemma occ_leaf : forall r n, occ r n (tm n) (tm n) <-> r = true.
Proof.
  intros r n; destruct n; simpl; split; intros H; tauto.
Qed.

Lemma up_ne1 : forall n K, n <> NB K -> up n <> NB (S K).
Proof.
  intros n K H; destruct n; simpl; intro E; try discriminate.
  inversion E; subst. apply H; reflexivity.
Qed.

Lemma up_ne2 : forall n Z, n <> NF Z -> up n <> NF Z.
Proof.
  intros n Z H; destruct n; simpl; intro E; try discriminate.
  apply H; exact E.
Qed.

Lemma occ_sym : forall P Q r n, occ r n P Q -> occ r n Q P.
Proof.
  induction P as [| | j | a | P IHP | P1 IHP1 P2 IHP2]; intros Q r n H;
    try (simpl in H; contradiction).
  - destruct H as [Hr [H1 H2]]. subst Q. rewrite H1. apply occ_leaf; auto.
  - destruct H as [Hr [H1 H2]]. subst Q. rewrite H1. apply occ_leaf; auto.
  - destruct Q; simpl in H |- *; try contradiction.
    destruct H as [H | [H1 H2]].
    + left; apply IHP; auto.
    + right; split; apply IHP; auto.
  - destruct Q; simpl in H |- *; try contradiction.
    destruct H as [H | H].
    + left; apply IHP1; auto.
    + right; apply IHP2; auto.
Qed.

Lemma occ_fv : forall P Q r x,
    occ r (NF x) P Q -> x \in fvT P /\ x \in fvT Q.
Proof.
  induction P as [| | j | a | P IHP | P1 IHP1 P2 IHP2]; intros Q r x H;
    try (simpl in H; contradiction).
  - destruct H as [Hr [H1 H2]]. discriminate.
  - destruct H as [Hr [H1 H2]]. subst Q. simpl in *.
    inversion H1; subst. split; fsetdec.
  - destruct Q; simpl in H |- *; try contradiction.
    destruct H as [H | [H1 H2]]; eapply IHP; eauto.
  - destruct Q; simpl in H |- *; try contradiction.
    destruct H as [H | H].
    + apply IHP1 in H. destruct H. split; fsetdec.
    + apply IHP2 in H. destruct H. split; fsetdec.
Qed.

Lemma occ_self : forall P x, x \in fvT P -> exists r, occ r (NF x) P P.
Proof.
  induction P as [| | j | a | P IHP | P1 IHP1 P2 IHP2]; intros x H; simpl in H;
    try fsetdec.
  - assert (a = x) by fsetdec. subst. exists true.
    simpl. auto.
  - destruct (IHP x H) as [r Hr]. exists r. simpl. left. exact Hr.
  - assert (x \in fvT P1 \/ x \in fvT P2) by fsetdec.
    destruct H0 as [H0 | H0].
    + destruct (IHP1 x H0) as [r Hr]. exists (negb r). simpl. left.
      rewrite negb_involutive. exact Hr.
    + destruct (IHP2 x H0) as [r Hr]. exists r. simpl. right. exact Hr.
Qed.

Lemma open_tm_iff : forall n K Z Q,
    n <> NB K -> n <> NF Z ->
    (open_tt_rec K (typ_fvar Z) Q = tm n <-> Q = tm n).
Proof.
  intros n K Z Q H1 H2.
  destruct Q as [| | j | y | Q | Q1 Q2]; destruct n as [x | k]; simpl;
    try (split; intros; discriminate).
  all: try (destruct (K === j)); split; intros H;
    first [discriminate | exact H
          | (inversion H; subst; exfalso; first [ (apply H1; reflexivity) | (apply H2; reflexivity) | (apply H1; f_equal; congruence) ])].
Qed.

Lemma occ_open_iff : forall P Q K Z r n,
    n <> NB K -> n <> NF Z ->
    (occ r n (open_tt_rec K (typ_fvar Z) P) (open_tt_rec K (typ_fvar Z) Q)
     <-> occ r n P Q).
Proof.
  induction P as [| | j | a | P IHP | P1 IHP1 P2 IHP2]; intros Q K Z r n H1 H2.
  - simpl. tauto.
  - simpl. tauto.
  - simpl. destruct (K === j); simpl.
    + split; intros H; destruct H as [Hr [Ha Hb]].
      * destruct n as [x | k]; simpl in Ha; inversion Ha; subst;
          exfalso; apply H2; reflexivity.
      * destruct n as [x | k]; simpl in Ha; inversion Ha; subst;
          exfalso; apply H1; reflexivity.
    + rewrite (open_tm_iff n K Z Q H1 H2). tauto.
  - simpl. rewrite (open_tm_iff n K Z Q H1 H2). tauto.
  - destruct Q as [| | j | y | Q | Q1 Q2]; simpl;
      try (destruct (K === j); simpl); try tauto.
    rewrite (IHP Q (S K) Z r (up n) (up_ne1 _ _ H1) (up_ne2 _ _ H2)).
    rewrite (IHP Q (S K) Z false (NB 0)); try (intro E; discriminate).
    rewrite (IHP Q (S K) Z (negb r) (up n) (up_ne1 _ _ H1) (up_ne2 _ _ H2)).
    tauto.
  - destruct Q as [| | j | y | Q | Q1 Q2]; simpl;
      try (destruct (K === j); simpl); try tauto.
    rewrite (IHP1 Q1 K Z (negb r) n H1 H2).
    rewrite (IHP2 Q2 K Z r n H1 H2).
    tauto.
Qed.

Lemma eqb_negb_l : forall a b, Bool.eqb (negb a) b = negb (Bool.eqb a b).
Proof. intros [|] [|]; reflexivity. Qed.

Lemma occ_mono : forall P Q J K S1 S2 r,
    J <> K -> occ r (NB J) P Q ->
    occ r (NB J) (open_tt_rec K S1 P) (open_tt_rec K S2 Q).
Proof.
  induction P as [| | j | a | P IHP | P1 IHP1 P2 IHP2]; intros Q J K S1 S2 r HJ H;
    try (simpl in H; contradiction).
  - destruct H as [Hr [H1 H2]]. subst Q. simpl in H1. inversion H1; subst.
    simpl. destruct (K === J); [exfalso; apply HJ; auto |].
    simpl. auto.
  - destruct H as [Hr [H1 H2]]. simpl in H1. discriminate.
  - destruct Q; simpl in H |- *; try contradiction.
    destruct H as [H | [H1 H2]].
    + left. apply IHP; auto.
    + right. split.
      * apply IHP; auto.
      * apply IHP; auto.
  - destruct Q; simpl in H |- *; try contradiction.
    destruct H as [H | H].
    + left. apply IHP1; auto.
    + right. apply IHP2; auto.
Qed.

Lemma occ_compose : forall P Q K S1 S2 r1 r2 x,
    occ r1 (NB K) P Q -> occ r2 (NF x) S1 S2 ->
    occ (Bool.eqb r1 r2) (NF x) (open_tt_rec K S1 P) (open_tt_rec K S2 Q).
Proof.
  induction P as [| | j | a | P IHP | P1 IHP1 P2 IHP2];
    intros Q K S1 S2 r1 r2 x H Hs; try (simpl in H; contradiction).
  - destruct H as [Hr [H1 H2]]. subst Q. simpl in H1. inversion H1; subst.
    simpl. destruct (K === K); [| exfalso; auto].
    destruct r2; simpl; assumption.
  - destruct H as [Hr [H1 H2]]. simpl in H1. discriminate.
  - destruct Q; simpl in H |- *; try contradiction.
    destruct H as [H | [H1 H2]].
    + left. apply IHP; auto.
    + right. split.
      * apply occ_mono; [intro E; discriminate | exact H1].
      * rewrite <- eqb_negb_l. apply IHP; auto.
  - destruct Q; simpl in H |- *; try contradiction.
    destruct H as [H | H].
    + left. rewrite <- eqb_negb_l. apply IHP1; auto.
    + right. apply IHP2; auto.
Qed.

Lemma open_var_iff : forall Q K Z,
    Z \notin fvT Q ->
    (open_tt_rec K (typ_fvar Z) Q = typ_fvar Z <-> Q = typ_bvar K).
Proof.
  intros Q K Z H.
  destruct Q as [| | j | y | Q | Q1 Q2]; simpl in *;
    try (split; intros E; discriminate).
  - destruct (K === j); split; intros E; try discriminate.
    + subst; reflexivity.
    + reflexivity.
    + inversion E; subst. exfalso. congruence.
  - split; intros E; try discriminate.
    inversion E; subst. fsetdec.
Qed.

Lemma occ_open_var : forall P Q K Z r,
    Z \notin fvT P -> Z \notin fvT Q ->
    (occ r (NF Z) (open_tt_rec K (typ_fvar Z) P) (open_tt_rec K (typ_fvar Z) Q)
     <-> occ r (NB K) P Q).
Proof.
  induction P as [| | j | a | P IHP | P1 IHP1 P2 IHP2]; intros Q K Z r HP HQ.
  - simpl. tauto.
  - simpl. tauto.
  - simpl. destruct (K === j); simpl.
    + rewrite (open_var_iff Q K Z HQ). subst. split; intros [? [? ?]]; subst;
        repeat split; auto.
    + split; intros [? [E ?]]; exfalso; inversion E; subst; auto.
  - simpl in HP. simpl. split; intros [? [E ?]]; inversion E; subst; exfalso; fsetdec.
  - destruct Q as [| | j | y | Q | Q1 Q2]; simpl in *;
      try (destruct (K === j); simpl); try tauto.
    rewrite (IHP Q (S K) Z r HP HQ).
    rewrite (IHP Q (S K) Z (negb r) HP HQ).
    rewrite (occ_open_iff P Q (S K) Z false (NB 0)); try (intro E; discriminate).
    tauto.
  - destruct Q as [| | j | y | Q | Q1 Q2]; simpl in *;
      try (destruct (K === j); simpl); try tauto.
    rewrite (IHP1 Q1 K Z (negb r)); [| fsetdec | fsetdec].
    rewrite (IHP2 Q2 K Z r); [| fsetdec | fsetdec].
    tauto.
Qed.

Lemma typ_eq_dec : forall a b : typ, {a = b} + {a <> b}.
Proof. decide equality; apply eq_dec. Defined.

Lemma occ_dec : forall P Q r n, {occ r n P Q} + {~ occ r n P Q}.
Proof.
  induction P as [| | j | a | P IHP | P1 IHP1 P2 IHP2]; intros Q r n;
    try (right; simpl; tauto).
  - simpl. destruct r; [| right; intros [H _]; discriminate].
    destruct (typ_eq_dec (typ_bvar j) (tm n));
      destruct (typ_eq_dec Q (tm n));
      first [(left; repeat split; first [assumption | reflexivity]) | (right; intros [_ [? ?]]; contradiction)].
  - simpl. destruct r; [| right; intros [H _]; discriminate].
    destruct (typ_eq_dec (typ_fvar a) (tm n));
      destruct (typ_eq_dec Q (tm n));
      first [(left; repeat split; first [assumption | reflexivity]) | (right; intros [_ [? ?]]; contradiction)].
  - destruct Q; try (right; simpl; tauto). simpl.
    destruct (IHP Q r (up n)), (IHP Q false (NB 0)), (IHP Q (negb r) (up n));
      first [left; tauto | right; tauto].
  - destruct Q; try (right; simpl; tauto). simpl.
    destruct (IHP1 Q1 (negb r) n), (IHP2 Q2 r n);
      first [left; tauto | right; tauto].
Qed.

(* ---------- properties of the iso-recursive subtyping ---------- *)

Lemma WF_lcn : forall E T, WF E T -> lcn 0 T.
Proof.
  induction 1 as [E | E | X E Hb | E A B H1 IH1 H2 IH2 | L E A H1 IH1 H2 IH2];
    simpl; auto.
  destruct (atom_fresh L) as [X HX].
  apply lcn_open_inv with (K := 0) (X := X). apply IH1. exact HX.
Qed.

Lemma sub_lcn : forall E P Q, sub E P Q -> lcn 0 P /\ lcn 0 Q.
Proof.
  induction 1 as [E Hw | E X Hw Hb | E A Hw HW | E A1 A2 B1 B2 H1 IH1 H2 IH2
                 | L A1 A2 E H1 IH1 H2 IH2]; simpl.
  - split; exact I.
  - split; exact I.
  - split; [eapply WF_lcn; eauto | exact I].
  - destruct IH1 as [? ?], IH2 as [? ?]. split; split; assumption.
  - destruct (atom_fresh L) as [X HX].
    destruct (IH1 X HX) as [Ha Hb]. split;
      apply lcn_open_inv with (K := 0) (X := X); assumption.
Qed.

Lemma sub_antisym : forall E1 A B, sub E1 A B -> forall E2, sub E2 B A -> A = B.
Proof.
  induction 1 as [E Hw | E X Hw Hb | E A Hw HW | E A1 A2 B1 B2 H1 IH1 H2 IH2
                 | L A1 A2 E H1 IH1 H2 IH2]; intros E3 Hr.
  - reflexivity.
  - reflexivity.
  - inversion Hr; subst; reflexivity.
  - inversion Hr as [E0 Hw0 | E0 X0 Hw0 Hb0 | E0 A0 Hw0 HW0
                    | E0 A1' A2' B1' B2' h1 h2 | L' A1' A2' E0 Hb1 Hb2]; subst.
    rewrite (IH1 _ h1). rewrite (IH2 _ h2). reflexivity.
  - inversion Hr as [E0 Hw0 | E0 X0 Hw0 Hb0 | E0 A0 Hw0 HW0
                    | E0 A1' A2' B1' B2' h1 h2 | L' A1' A2' E0 Hb1 Hb2]; subst.
    destruct (atom_fresh (L \u L' \u fvT A1 \u fvT A2)) as [X HX].
    f_equal.
    apply (open_rec_inj A1 A2 0 X); [fsetdec | fsetdec |].
    exact (IH1 X ltac:(fsetdec) _ (Hb1 X ltac:(fsetdec))).
Qed.

Definition Cl (r : bool) (T1 T2 : typ) : Prop :=
  exists E', if r then sub E' T1 T2 else sub E' T2 T1.

Lemma Cl_neg : forall r T1 T2, Cl (negb r) T2 T1 -> Cl r T1 T2.
Proof. intros [|] T1 T2 [E' H]; exists E'; simpl in *; exact H. Qed.

Lemma Ext : forall E P Q, sub E P Q ->
    forall W T1 T2 r, lcn 0 T1 -> lcn 0 T2 ->
      sub E (subst_tt W T1 P) (subst_tt W T2 Q) ->
      occ r (NF W) P Q -> Cl r T1 T2.
Proof.
  induction 1 as [E Hw | E X Hw Hb | E A Hw HW | E A1 A2 B1 B2 H1 IH1 H2 IH2
                 | L A1 A2 E H1 IH1 H2 IH2]; intros W T1 T2 r Hl1 Hl2 Hs Ho.
  - simpl in Ho. contradiction.
  - destruct Ho as [Hr [E1 E2]]. inversion E1; subst.
    assert (HE1 : subst_tt W T1 (typ_fvar W) = T1)
      by (simpl; destruct (W == W); [reflexivity | congruence]).
    assert (HE2 : subst_tt W T2 (typ_fvar W) = T2)
      by (simpl; destruct (W == W); [reflexivity | congruence]).
    rewrite HE1, HE2 in Hs. exists E. simpl. exact Hs.
  - destruct A; simpl in Ho; try contradiction;
      destruct Ho as [? [? E1]]; discriminate.
  - simpl in Hs, Ho.
    inversion Hs as [E0 Hw0 | E0 X0 Hw0 Hb0 | E0 A0 Hw0 HW0
                    | E0 A1' A2' B1' B2' h1 h2 | L' A1' A2' E0 Hb1 Hb2]; subst.
    destruct Ho as [Ho | Ho].
    + apply Cl_neg. eapply IH1; eauto. apply occ_sym. exact Ho.
    + eapply IH2; eauto.
  - simpl in Hs, Ho.
    inversion Hs as [E0 Hw0 | E0 X0 Hw0 Hb0 | E0 A0 Hw0 HW0
                    | E0 A1' A2' B1' B2' h1 h2 | L' A1' A2' E0 Hb1 Hb2]; subst.
    destruct (atom_fresh (L \u L' \u {{W}})) as [X HX].
    assert (HXW : X <> W) by fsetdec.
    assert (Hn1 : NF W <> NB 0) by (intro Hx; discriminate).
    assert (Hn2 : NF W <> NF X) by (intro Hx; inversion Hx; subst; fsetdec).
    pose proof (Hb1 X ltac:(fsetdec)) as Hb1X.
    pose proof (Hb2 X ltac:(fsetdec)) as Hb2X.
    unfold open_tt in Hb1X.
    rewrite <- (subst_open_var W T1 A1 0 X Hl1 HXW) in Hb1X.
    rewrite <- (subst_open_var W T2 A2 0 X Hl2 HXW) in Hb1X.
    destruct Ho as [Ho | [Ho1 Ho2]].
    + eapply (IH1 X ltac:(fsetdec) W T1 T2 r Hl1 Hl2 Hb1X).
      apply (proj2 (occ_open_iff A1 A2 0 X r (NF W) Hn1 Hn2)). exact Ho.
    + unfold open_tt in Hb2X.
      set (S1 := open_tt_rec 0 (typ_fvar X) A1) in *.
      set (S2 := open_tt_rec 0 (typ_fvar X) A2) in *.
      assert (Hc := occ_compose A1 A2 0 S1 S2 false (negb r) W Ho1
        (proj2 (occ_open_iff A1 A2 0 X (negb r) (NF W) Hn1 Hn2) Ho2)).
      assert (Heq : Bool.eqb false (negb r) = r) by (destruct r; reflexivity).
      rewrite Heq in Hc.
      refine (IH2 X ltac:(fsetdec) W T1 T2 r Hl1 Hl2 _ Hc).
      change (open_tt A1 (open_tt A1 X)) with (open_tt_rec 0 S1 A1).
      change (open_tt A2 (open_tt A2 X)) with (open_tt_rec 0 S2 A2).
      rewrite (subst_tt_open_rec W T1 A1 0 S1 Hl1).
      rewrite (subst_tt_open_rec W T2 A2 0 S2 Hl2).
      unfold S1, S2.
      rewrite (subst_open_var W T1 A1 0 X Hl1 HXW).
      rewrite (subst_open_var W T2 A2 0 X Hl2 HXW).
      exact Hb2X.
Qed.

(* ---------- Amber environments: swapping and well-formedness ---------- *)

Fixpoint sw (Ea : env_amber) (x : atom) : atom :=
  match Ea with
  | nil => x
  | (a, b) :: Ea' => if x == a then b else if x == b then a else sw Ea' x
  end.

Lemma domA_In : forall Ea a b,
    In (a, b) Ea -> a \in domA Ea /\ b \in domA Ea.
Proof.
  induction Ea as [| [X Y] Ea IH]; intros a b H; simpl in H.
  - contradiction.
  - simpl. destruct H as [H | H].
    + inversion H; subst. split; fsetdec.
    + destruct (IH a b H). split; fsetdec.
Qed.

Lemma domA_cases : forall Ea x,
    x \in domA Ea ->
    (exists b, In (x, b) Ea) \/ (exists a, In (a, x) Ea).
Proof.
  induction Ea as [| [X Y] Ea IH]; intros x H; simpl in H.
  - fsetdec.
  - destruct (x == X) as [e | ne].
    + subst. left. exists Y. simpl. auto.
    + destruct (x == Y) as [e' | ne'].
      * subst. right. exists X. simpl. auto.
      * assert (x \in domA Ea) by fsetdec.
        destruct (IH x H0) as [[b Hb] | [a Ha]].
        -- left. exists b. simpl. auto.
        -- right. exists a. simpl. auto.
Qed.

Lemma sw_notin : forall Ea x, x \notin domA Ea -> sw Ea x = x.
Proof.
  induction Ea as [| [X Y] Ea IH]; intros x H; simpl in *; auto.
  destruct (x == X); [fsetdec |].
  destruct (x == Y); [fsetdec |].
  apply IH. fsetdec.
Qed.

Lemma sw_in : forall Ea x, x \in domA Ea -> sw Ea x \in domA Ea.
Proof.
  induction Ea as [| [X Y] Ea IH]; intros x H; simpl in *; auto.
  destruct (x == X); [fsetdec |].
  destruct (x == Y); [fsetdec |].
  assert (x \in domA Ea) by fsetdec.
  apply IH in H0. fsetdec.
Qed.

Lemma sw_pair : forall Ea a b,
    wfe_amber Ea -> In (a, b) Ea -> sw Ea a = b /\ sw Ea b = a.
Proof.
  intros Ea a b Hw. revert a b.
  induction Hw as [| X Y E Hx Hy Hw IH]; intros a b H; simpl in H.
  - contradiction.
  - destruct H as [H | H].
    + inversion H; subst. simpl.
      destruct (a == a); [| congruence].
      destruct (b == a); [fsetdec |].
      destruct (b == b); [| congruence].
      split; reflexivity.
    + destruct (domA_In E a b H) as [Ha Hb].
      simpl. destruct (a == X); [fsetdec |].
      destruct (a == Y); [fsetdec |].
      destruct (b == X); [fsetdec |].
      destruct (b == Y); [fsetdec |].
      apply IH; auto.
Qed.

Lemma WF_wf_amber : forall E T, WF E T ->
    forall Ea f, wfe_amber Ea ->
      (forall x, x \in dom E -> f x \in domA Ea) ->
      wf_amber Ea (rename f T).
Proof.
  induction 1 as [E | E | X E Hb | E A B H1 IH1 H2 IH2 | L E A H1 IH1 H2 IH2];
    intros Ea f Hw Hd; simpl.
  - apply wfa_top; auto.
  - apply wfa_nat; auto.
  - apply binds_In in Hb. specialize (Hd X Hb).
    destruct (domA_cases Ea _ Hd) as [[b Hb'] | [a Ha']].
    + eapply wfa_fvarl; eauto.
    + eapply wfa_fvarr; eauto.
  - apply wfa_arrow; auto.
  - apply wfa_rec with (L := L \u fvT A \u domA Ea \u dom E).
    intros X Y HX HY.
    set (f' := fun y => if y == X then X else f y).
    assert (Hwe : wfe_amber ((X, Y) :: Ea)).
    { apply wfea_cons; [fsetdec | fsetdec | exact Hw]. }
    assert (Hd' : forall x, x \in dom (X ~ bind_sub ++ E) ->
                            f' x \in domA ((X, Y) :: Ea)).
    { intros x Hx. simpl in Hx |- *. unfold f'.
      destruct (x == X); [fsetdec |].
      assert (x \in dom E) by fsetdec.
      apply Hd in H. fsetdec. }
    pose proof (IH1 X ltac:(fsetdec) ((X, Y) :: Ea) f' Hwe Hd') as Hr.
    unfold open_tt in Hr. rewrite rename_open_rec in Hr. simpl in Hr.
    unfold f' in Hr at 1. destruct (X == X); [| congruence].
    unfold open_tt.
    assert (Hre : rename f' A = rename f A).
    { apply rename_ext. intros y Hy. unfold f'.
      destruct (y == X); [fsetdec | reflexivity]. }
    rewrite Hre in Hr. exact Hr.
Qed.

Lemma sub_wf_amber : forall E P Q, sub E P Q ->
    forall Ea, wfe_amber Ea ->
      (forall x, x \in dom E -> x \in domA Ea) ->
      wf_amber Ea P /\ wf_amber Ea Q.
Proof.
  induction 1 as [E Hw | E X Hw Hb | E A Hw HW | E A1 A2 B1 B2 H1 IH1 H2 IH2
                 | L A1 A2 E H1 IH1 H2 IH2]; intros Ea Hwe Hd.
  - split; apply wfa_nat; auto.
  - apply binds_In in Hb. specialize (Hd X Hb).
    destruct (domA_cases Ea _ Hd) as [[b Hb'] | [a Ha']].
    + split; eapply wfa_fvarl; eauto.
    + split; eapply wfa_fvarr; eauto.
  - split.
    + pose proof (WF_wf_amber E A HW Ea (fun x => x) Hwe Hd) as Hr.
      rewrite rename_id in Hr; auto.
    + apply wfa_top; auto.
  - destruct (IH1 Ea Hwe Hd) as [Ha Hb], (IH2 Ea Hwe Hd) as [Hc Hd'].
    split; apply wfa_arrow; assumption.
  - assert (Hmk : forall X Y, X \notin L \u domA Ea -> Y \notin L \u domA Ea \u {{X}} ->
              wf_amber (X ~ Y ++ Ea) (open_tt A1 X) /\
              wf_amber (X ~ Y ++ Ea) (open_tt A2 X)).
    { intros X Y HX HY.
      apply (IH1 X ltac:(fsetdec) (X ~ Y ++ Ea)).
      - apply wfea_cons; [fsetdec | fsetdec | exact Hwe].
      - intros x Hx. simpl in Hx |- *.
        assert (x \in dom E \/ x = X) by fsetdec.
        destruct H as [H | H].
        + apply Hd in H. fsetdec.
        + subst. fsetdec. }
    split.
    + apply wfa_rec with (L := L \u domA Ea). intros X Y HX HY.
      apply (Hmk X Y ltac:(fsetdec) ltac:(fsetdec)).
    + apply wfa_rec with (L := L \u domA Ea). intros X Y HX HY.
      apply (Hmk X Y ltac:(fsetdec) ltac:(fsetdec)).
Qed.

(* ---------- main induction ---------- *)

Definition GG (Ea : env_amber) (m : bool) (P Q : typ) : Prop :=
  if m then sub_amber Ea P (rename (sw Ea) Q)
  else sub_amber Ea (rename (sw Ea) P) Q.

Definition Inv (Ea : env_amber) (m : bool) (P Q : typ) : Prop :=
  forall x, x \in domA Ea ->
    ((exists b, In (x, b) Ea) -> ~ occ (negb m) (NF x) P Q) /\
    ((exists a, In (a, x) Ea) -> ~ occ m (NF x) P Q).

Lemma fvT_open_sub : forall T K U,
    fvT (open_tt_rec K (typ_fvar U) T) [<=] fvT T \u {{U}}.
Proof.
  induction T as [| | n | a | T IHT | T1 IHT1 T2 IHT2]; intros K U; simpl;
    try fsetdec.
  - destruct (K === n); simpl; fsetdec.
  - apply IHT.
  - pose proof (IHT1 K U). pose proof (IHT2 K U). fsetdec.
Qed.

Lemma sw_cons_ext : forall Ea U V T,
    U \notin fvT T -> V \notin fvT T ->
    rename (sw ((U, V) :: Ea)) T = rename (sw Ea) T.
Proof.
  intros Ea U V T HU HV. apply rename_ext. intros y Hy. simpl.
  destruct (y == U); [fsetdec |].
  destruct (y == V); [fsetdec | reflexivity].
Qed.

Lemma inv_old : forall A1 A2 x Z r,
    Z <> x ->
    ~ occ r (NF x) (typ_mu A1) (typ_mu A2) ->
    ~ occ r (NF x) (open_tt A1 Z) (open_tt A2 Z).
Proof.
  intros A1 A2 x Z r HZ H Ho. apply H. simpl. left.
  apply (proj1 (occ_open_iff A1 A2 0 Z r (NF x)
                  ltac:(intro E; discriminate)
                  ltac:(intro E; inversion E; congruence))).
  exact Ho.
Qed.

Lemma no_pair_right : forall Ea U V x,
    wfe_amber Ea -> U \notin domA Ea -> V \notin {{U}} \u domA Ea ->
    x \notin domA Ea -> x <> U ->
    ~ (exists a, In (a, x) ((U, V) :: Ea)) \/ x = V.
Proof.
  intros Ea U V x Hw HU HV Hx Hxu.
  destruct (x == V); [right; assumption | left].
  intros [a Ha]. simpl in Ha. destruct Ha as [Ha | Ha].
  - inversion Ha; subst. congruence.
  - apply domA_In in Ha. destruct Ha. contradiction.
Qed.

Lemma rec_norm_true : forall L A1 A2 E Ea,
    (forall X, X \notin L -> sub (X ~ bind_sub ++ E) (open_tt A1 X) (open_tt A2 X)) ->
    (forall X, X \notin L -> forall Ea m, wfe_amber Ea ->
        (forall x, x \in dom (X ~ bind_sub ++ E) -> x \in domA Ea) ->
        Inv Ea m (open_tt A1 X) (open_tt A2 X) ->
        GG Ea m (open_tt A1 X) (open_tt A2 X)) ->
    wfe_amber Ea -> (forall x, x \in dom E -> x \in domA Ea) ->
    Inv Ea true (typ_mu A1) (typ_mu A2) ->
    ~ occ false (NB 0) A1 A2 ->
    sub_amber Ea (typ_mu A1) (typ_mu (rename (sw Ea) A2)).
Proof.
  intros L A1 A2 E Ea H1 IH1 Hwe Hd Hinv Hnodd.
  apply sam_rec with (L := L \u fvT A1 \u fvT A2 \u domA Ea \u dom E).
  intros U V HU HV.
  assert (HUa : U \notin domA Ea) by fsetdec.
  assert (HVa : V \notin domA Ea) by fsetdec.
  assert (HUV : V <> U) by fsetdec.
  assert (HUL : U \notin L) by fsetdec.
  assert (HVL : V \notin L) by fsetdec.
  assert (HUA1 : U \notin fvT A1) by fsetdec.
  assert (HUA2 : U \notin fvT A2) by fsetdec.
  assert (HVA1 : V \notin fvT A1) by fsetdec.
  assert (HVA2 : V \notin fvT A2) by fsetdec.
  assert (HUE : U \notin dom E) by fsetdec.
  assert (HVE : V \notin dom E) by fsetdec.
  clear HU HV.
  assert (Hwe' : wfe_amber ((U, V) :: Ea)).
  { apply wfea_cons; [fsetdec | fsetdec | exact Hwe]. }
  assert (Hd' : forall x, x \in dom (U ~ bind_sub ++ E) -> x \in domA ((U, V) :: Ea)).
  { intros x Hx. simpl in Hx |- *.
    assert (x \in dom E \/ x = U) by fsetdec.
    destruct H as [H | H].
    - apply Hd in H. fsetdec.
    - subst. fsetdec. }
  assert (Hinv' : Inv ((U, V) :: Ea) true (open_tt A1 U) (open_tt A2 U)).
  { intros x Hx. simpl in Hx.
    destruct (x == U) as [eU | nU].
    - subst x. split.
      + intros _ Ho. apply Hnodd.
        apply (proj1 (occ_open_var A1 A2 0 U false ltac:(fsetdec) ltac:(fsetdec))).
        exact Ho.
      + intros [a Ha]. simpl in Ha. destruct Ha as [Ha | Ha].
        * inversion Ha; subst. fsetdec.
        * apply domA_In in Ha. destruct Ha. fsetdec.
    - destruct (x == V) as [eV | nV].
      + subst x. split.
        * intros [b Hb]. simpl in Hb. destruct Hb as [Hb | Hb].
          -- inversion Hb; subst. fsetdec.
          -- apply domA_In in Hb. destruct Hb. fsetdec.
        * intros _ Ho. apply occ_fv in Ho. destruct Ho as [Ho _].
          pose proof (fvT_open_sub A1 0 U V Ho). fsetdec.
      + assert (Hxo : x \in domA Ea) by fsetdec.
        destruct (Hinv x Hxo) as [Hl Hr]. split.
        * intros [b Hb]. simpl in Hb. destruct Hb as [Hb | Hb].
          -- inversion Hb; subst. congruence.
          -- apply inv_old; [intro E0; subst; congruence | apply Hl; eauto].
        * intros [a Ha]. simpl in Ha. destruct Ha as [Ha | Ha].
          -- inversion Ha; subst. congruence.
          -- apply inv_old; [intro E0; subst; congruence | apply Hr; eauto]. }
  pose proof (IH1 U ltac:(fsetdec) ((U, V) :: Ea) true Hwe' Hd' Hinv') as Hr.
  unfold GG in Hr.
  assert (Hren : rename (sw ((U, V) :: Ea)) (open_tt A2 U)
                 = open_tt (rename (sw Ea) A2) V).
  { unfold open_tt. rewrite rename_open_rec.
    rewrite (sw_cons_ext Ea U V A2) by fsetdec.
    assert (Hs : sw ((U, V) :: Ea) U = V)
      by (simpl; destruct (U == U); [reflexivity | congruence]).
    cbn [rename]. rewrite Hs. reflexivity. }
  rewrite Hren in Hr. exact Hr.
Qed.

Lemma rec_norm_false : forall L A1 A2 E Ea,
    (forall X, X \notin L -> sub (X ~ bind_sub ++ E) (open_tt A1 X) (open_tt A2 X)) ->
    (forall X, X \notin L -> forall Ea m, wfe_amber Ea ->
        (forall x, x \in dom (X ~ bind_sub ++ E) -> x \in domA Ea) ->
        Inv Ea m (open_tt A1 X) (open_tt A2 X) ->
        GG Ea m (open_tt A1 X) (open_tt A2 X)) ->
    wfe_amber Ea -> (forall x, x \in dom E -> x \in domA Ea) ->
    Inv Ea false (typ_mu A1) (typ_mu A2) ->
    ~ occ false (NB 0) A1 A2 ->
    sub_amber Ea (typ_mu (rename (sw Ea) A1)) (typ_mu A2).
Proof.
  intros L A1 A2 E Ea H1 IH1 Hwe Hd Hinv Hnodd.
  apply sam_rec with (L := L \u fvT A1 \u fvT A2 \u domA Ea \u dom E).
  intros U V HU HV.
  assert (HUa : U \notin domA Ea) by fsetdec.
  assert (HVa : V \notin domA Ea) by fsetdec.
  assert (HUV : V <> U) by fsetdec.
  assert (HUL : U \notin L) by fsetdec.
  assert (HVL : V \notin L) by fsetdec.
  assert (HUA1 : U \notin fvT A1) by fsetdec.
  assert (HUA2 : U \notin fvT A2) by fsetdec.
  assert (HVA1 : V \notin fvT A1) by fsetdec.
  assert (HVA2 : V \notin fvT A2) by fsetdec.
  assert (HUE : U \notin dom E) by fsetdec.
  assert (HVE : V \notin dom E) by fsetdec.
  clear HU HV.
  assert (Hwe' : wfe_amber ((U, V) :: Ea)).
  { apply wfea_cons; [fsetdec | fsetdec | exact Hwe]. }
  assert (Hd' : forall x, x \in dom (V ~ bind_sub ++ E) -> x \in domA ((U, V) :: Ea)).
  { intros x Hx. simpl in Hx |- *.
    assert (x \in dom E \/ x = V) by fsetdec.
    destruct H as [H | H].
    - apply Hd in H. fsetdec.
    - subst. fsetdec. }
  assert (Hinv' : Inv ((U, V) :: Ea) false (open_tt A1 V) (open_tt A2 V)).
  { intros x Hx. simpl in Hx.
    destruct (x == U) as [eU | nU].
    - subst x. split.
      + intros _ Ho. apply occ_fv in Ho. destruct Ho as [Ho _].
        pose proof (fvT_open_sub A1 0 V U Ho). fsetdec.
      + intros [a Ha]. simpl in Ha. destruct Ha as [Ha | Ha].
        * inversion Ha; subst. fsetdec.
        * apply domA_In in Ha. destruct Ha. fsetdec.
    - destruct (x == V) as [eV | nV].
      + subst x. split.
        * intros [b Hb]. simpl in Hb. destruct Hb as [Hb | Hb].
          -- inversion Hb; subst. fsetdec.
          -- apply domA_In in Hb. destruct Hb. fsetdec.
        * intros _ Ho. apply Hnodd.
          apply (proj1 (occ_open_var A1 A2 0 V false ltac:(fsetdec) ltac:(fsetdec))).
          exact Ho.
      + assert (Hxo : x \in domA Ea) by fsetdec.
        destruct (Hinv x Hxo) as [Hl Hr]. split.
        * intros [b Hb]. simpl in Hb. destruct Hb as [Hb | Hb].
          -- inversion Hb; subst. congruence.
          -- apply inv_old; [intro E0; subst; congruence | apply Hl; eauto].
        * intros [a Ha]. simpl in Ha. destruct Ha as [Ha | Ha].
          -- inversion Ha; subst. congruence.
          -- apply inv_old; [intro E0; subst; congruence | apply Hr; eauto]. }
  pose proof (IH1 V ltac:(fsetdec) ((U, V) :: Ea) false Hwe' Hd' Hinv') as Hr.
  unfold GG in Hr.
  assert (Hren : rename (sw ((U, V) :: Ea)) (open_tt A1 V)
                 = open_tt (rename (sw Ea) A1) U).
  { unfold open_tt. rewrite rename_open_rec.
    rewrite (sw_cons_ext Ea U V A1) by fsetdec.
    assert (Hs : sw ((U, V) :: Ea) V = U)
      by (simpl; destruct (V == U); [fsetdec | destruct (V == V); [reflexivity | congruence]]).
    cbn [rename]. rewrite Hs. reflexivity. }
  rewrite Hren in Hr. exact Hr.
Qed.

Lemma subst_self_open : forall Z A,
    Z \notin fvT A -> lcn 0 (open_tt A Z) ->
    subst_tt Z (open_tt A Z) (open_tt A Z) = open_tt A (open_tt A Z).
Proof.
  intros Z A HZ Hl. unfold open_tt in *.
  rewrite subst_tt_open_rec; [| exact Hl].
  rewrite (subst_tt_fresh Z _ A HZ).
  simpl. destruct (Z == Z); [reflexivity | congruence].
Qed.

Lemma rec_refl : forall L A1 A2 E Ea m,
    (forall X, X \notin L -> sub (X ~ bind_sub ++ E) (open_tt A1 X) (open_tt A2 X)) ->
    (forall X, X \notin L -> sub (X ~ bind_sub ++ E)
                              (open_tt A1 (open_tt A1 X)) (open_tt A2 (open_tt A2 X))) ->
    wfe_amber Ea -> (forall x, x \in dom E -> x \in domA Ea) ->
    Inv Ea m (typ_mu A1) (typ_mu A2) ->
    occ false (NB 0) A1 A2 ->
    GG Ea m (typ_mu A1) (typ_mu A2).
Proof.
  intros L A1 A2 E Ea m H1 H2 Hwe Hd Hinv Hodd.
  pose proof (sub_wf_amber E (typ_mu A1) (typ_mu A2)
                (sa_rec L A1 A2 E H1 H2) Ea Hwe Hd) as Hwf.
  destruct (atom_fresh (L \u fvT A1 \u fvT A2)) as [Z HZ].
  assert (HZ1 : Z \notin fvT A1) by fsetdec.
  assert (HZ2 : Z \notin fvT A2) by fsetdec.
  assert (HZL : Z \notin L) by fsetdec.
  clear HZ.
  pose proof (H1 Z HZL) as Hd1.
  destruct (sub_lcn _ _ _ Hd1) as [Hl1 Hl2].
  assert (Hocc : occ false (NF Z) (open_tt A1 Z) (open_tt A2 Z)).
  { apply (proj2 (occ_open_var A1 A2 0 Z false HZ1 HZ2)). exact Hodd. }
  assert (Hcl : Cl false (open_tt A1 Z) (open_tt A2 Z)).
  { refine (Ext _ _ _ Hd1 Z (open_tt A1 Z) (open_tt A2 Z) false Hl1 Hl2 _ Hocc).
    rewrite (subst_self_open Z A1 HZ1 Hl1).
    rewrite (subst_self_open Z A2 HZ2 Hl2).
    apply H2. exact HZL. }
  destruct Hcl as [E' Hcl].
  simpl in Hcl.
  assert (Heq : A1 = A2).
  { apply (open_rec_inj A1 A2 0 Z HZ1 HZ2).
    exact (sub_antisym _ _ _ Hd1 _ Hcl). }
  subst A2.
  assert (Hclosed : forall W, W \in domA Ea -> W \notin fvT A1).
  { intros W HW Hf.
    destruct (occ_self A1 W Hf) as [r Hr].
    assert (Hboth : forall b, occ b (NF W) (typ_mu A1) (typ_mu A1)).
    { intros b. simpl.
      destruct (Bool.bool_dec b r) as [e | ne].
      - left. subst. exact Hr.
      - right. split; [exact Hodd |].
        assert (Hb : b = negb r) by (destruct b, r; simpl in *; congruence).
        subst b. rewrite negb_involutive. exact Hr. }
    destruct (domA_cases Ea W HW) as [[b Hb] | [a Ha]].
    - apply (proj1 (Hinv W HW) (ex_intro _ b Hb)). apply Hboth.
    - apply (proj2 (Hinv W HW) (ex_intro _ a Ha)). apply Hboth. }
  assert (Hid : rename (sw Ea) A1 = A1).
  { apply rename_id. intros y Hy. apply sw_notin.
    intro Hin. exact (Hclosed y Hin Hy). }
  unfold GG. destruct m; cbn [rename]; rewrite Hid;
    apply sam_refl; [exact Hwe | exact (proj1 Hwf) | exact Hwe | exact (proj1 Hwf)].
Qed.

Lemma main_lemma : forall E P Q, sub E P Q ->
    forall Ea m, wfe_amber Ea ->
      (forall x, x \in dom E -> x \in domA Ea) ->
      Inv Ea m P Q -> GG Ea m P Q.
Proof.
  induction 1 as [E Hw | E X Hw Hb | E A Hw HW | E A1 A2 B1 B2 H1 IH1 H2 IH2
                 | L A1 A2 E H1 IH1 H2 IH2]; intros Ea m Hwe Hd Hinv.
  - unfold GG; destruct m; simpl; apply sam_nat; exact Hwe.
  - apply binds_In in Hb. pose proof (Hd X Hb) as HX.
    destruct (domA_cases Ea X HX) as [[b Hb'] | [a Ha']].
    + destruct (sw_pair Ea X b Hwe Hb') as [Hs1 Hs2].
      unfold GG; destruct m; cbn [rename].
      * rewrite Hs1. apply sam_fvar; assumption.
      * exfalso. apply (proj1 (Hinv X HX) (ex_intro _ b Hb')).
        simpl. repeat split.
    + destruct (sw_pair Ea a X Hwe Ha') as [Hs1 Hs2].
      unfold GG; destruct m; cbn [rename].
      * exfalso. apply (proj2 (Hinv X HX) (ex_intro _ a Ha')).
        simpl. repeat split.
      * rewrite Hs2. apply sam_fvar; assumption.
  - unfold GG; destruct m; cbn [rename]; apply sam_top; try exact Hwe.
    + pose proof (WF_wf_amber E A HW Ea (fun x => x) Hwe Hd) as Hr.
      rewrite rename_id in Hr; [exact Hr | intros; reflexivity].
    + exact (WF_wf_amber E A HW Ea (sw Ea) Hwe
               (fun x Hx => sw_in Ea x (Hd x Hx))).
  - assert (Hi1 : Inv Ea (negb m) B1 A1).
    { intros x Hx. split; intros Hex Ho.
      - apply (proj1 (Hinv x Hx) Hex). simpl. left. apply occ_sym. exact Ho.
      - apply (proj2 (Hinv x Hx) Hex). simpl. left. apply occ_sym. exact Ho. }
    assert (Hi2 : Inv Ea m A2 B2).
    { intros x Hx. split; intros Hex Ho.
      - apply (proj1 (Hinv x Hx) Hex). simpl. right. exact Ho.
      - apply (proj2 (Hinv x Hx) Hex). simpl. right. exact Ho. }
    pose proof (IH1 Ea (negb m) Hwe Hd Hi1) as G1.
    pose proof (IH2 Ea m Hwe Hd Hi2) as G2.
    unfold GG in *. destruct m; cbn [negb rename] in *; apply sam_arrow; assumption.
  - destruct (occ_dec A1 A2 false (NB 0)) as [Hodd | Hnodd].
    + exact (rec_refl L A1 A2 E Ea m H1 H2 Hwe Hd Hinv Hodd).
    + unfold GG; destruct m.
      * exact (rec_norm_true L A1 A2 E Ea H1 IH1 Hwe Hd Hinv Hnodd).
      * exact (rec_norm_false L A1 A2 E Ea H1 IH1 Hwe Hd Hinv Hnodd).
Qed.

Theorem amber_complete: forall  A B,
    sub nil A B ->
    sub_amber nil (amber_cov nil nil A Neg) (amber_cov nil nil B Pos) .
Proof.
  intros A B H. simpl.
  assert (Hinv : Inv nil true A B).
  { intros x Hx. exfalso. simpl in Hx. fsetdec. }
  pose proof (main_lemma nil A B H nil true wfea_base
                (fun x Hx => Hx) Hinv) as Hm.
  unfold GG in Hm.
  rewrite rename_id in Hm; [exact Hm | intros; reflexivity].
Qed.
