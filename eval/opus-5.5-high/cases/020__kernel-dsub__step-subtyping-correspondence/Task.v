Set Implicit Arguments.

Require Import Definitions.

Require Import Step.

Require Import Misc.

From Stdlib Require Import Lia.

Reserved Notation "[ L ] G ⊢k S <⦂ U" (at level 70).

Inductive subtykn : vars -> env -> typ -> typ -> Prop :=

| snf_vrefl : forall L G x,
    [ L ] G ⊢k typ_sel x <⦂ typ_sel x

| snf_top : forall L G T,
    [ L ] G ⊢k T <⦂ typ_top

| snf_bot : forall L G T,
    [ L ] G ⊢k typ_bot <⦂ T

| snf_bnd : forall L G S T1 T2 U,
    [ L ] G ⊢k S <⦂ T1 ->
    [ L ] G ⊢k T2 <⦂ U ->
    [ L ] G ⊢k typ_bnd T1 T2 <⦂ typ_bnd S U

| snf_all : forall L G T U1 U2 x,
    x `notin` union (fv G)
      (union (fv T) (union (fv U1) (union (fv U2) L))) ->
    [ union L (union (singleton x) (fv T)) ]
      x ~ T ++ G ⊢k open x U1 <⦂ open x U2 ->
    [ L ] G ⊢k typ_all T U1 <⦂ typ_all T U2

| snf_sel1 : forall L G x T S,
    binds x T G ->
    [ L ] G ⊢k T <⦂ typ_bnd S typ_top ->
    [ L ] G ⊢k S <⦂ (typ_sel $ avar_f x)

| snf_sel2 : forall L G x T U,
    binds x T G ->
    [ L ] G ⊢k T <⦂ typ_bnd typ_bot U ->
    [ L ] G ⊢k typ_sel $ avar_f x <⦂ U
where "[ L ] G ⊢k S <⦂ U" := (subtykn L G S U).

(** * Helpers *)

Lemma subtykn_L_sub : forall L G S U,
    [ L ] G ⊢k S <⦂ U -> forall L', L' [<=] L -> [ L' ] G ⊢k S <⦂ U.
Proof.
  induction 1; intros L' HL; eauto using subtykn.
  - eapply snf_all.
    + instantiate (1 := x). fsetdec.
    + apply IHsubtykn. fsetdec.
Qed.

Lemma stp_subty_L_sub : forall L G S U,
    [ L ] G ⊢s S <⦂ U -> forall L', L' [<=] L -> [ L' ] G ⊢s S <⦂ U.
Proof.
  induction 1; intros L' HL; eauto using stp_subty.
  - eapply ss_all.
    + instantiate (1 := x). fsetdec.
    + apply IHstp_subty. fsetdec.
Qed.

Inductive negr : typ -> typ -> Prop :=
| negr_top : forall T, negr typ_top T
| negr_bot : negr typ_bot typ_bot
| negr_sel : forall x, negr (typ_sel x) (typ_sel x)
| negr_all : forall T U, negr (typ_all T U) (typ_all T U)
| negr_bnd : forall S U S' U', posr S S' -> negr U U' ->
                          negr (typ_bnd S U) (typ_bnd S' U')
with posr : typ -> typ -> Prop :=
| posr_bot : forall T, posr typ_bot T
| posr_top : posr typ_top typ_top
| posr_sel : forall x, posr (typ_sel x) (typ_sel x)
| posr_all : forall T U, posr (typ_all T U) (typ_all T U)
| posr_bnd : forall S U S' U', negr S S' -> posr U U' ->
                          posr (typ_bnd S U) (typ_bnd S' U').

Lemma negr_posr_refl : forall T, negr T T /\ posr T T.
Proof.
  induction T; split; try destruct IHT1, IHT2;
    constructor; auto.
Qed.

Lemma subtykn_polar : forall L G S U,
    [ L ] G ⊢k S <⦂ U ->
    forall S' U', negr S S' -> posr U U' -> [ L ] G ⊢k S' <⦂ U'.
Proof.
  induction 1; intros S' U' Hn Hp.
  - inversion Hn; inversion Hp; subst; constructor.
  - inversion Hp; subst. constructor.
  - inversion Hn; subst. constructor.
  - inversion Hn; inversion Hp; subst. constructor; auto.
  - inversion Hn; inversion Hp; subst. eapply snf_all; eauto.
  - inversion Hp; subst. eapply snf_sel1; eauto.
    apply IHsubtykn.
    + apply negr_posr_refl.
    + constructor; auto. constructor.
  - inversion Hn; subst. eapply snf_sel2; eauto.
    apply IHsubtykn.
    + apply negr_posr_refl.
    + constructor; auto. constructor.
Qed.

Lemma subtykn_top_l : forall L G U T,
    [ L ] G ⊢k typ_top <⦂ U -> [ L ] G ⊢k T <⦂ U.
Proof.
  intros. eapply subtykn_polar; eauto. constructor. apply negr_posr_refl.
Qed.

Lemma subtykn_bot_r : forall L G S T,
    [ L ] G ⊢k S <⦂ typ_bot -> [ L ] G ⊢k S <⦂ T.
Proof.
  intros. eapply subtykn_polar; eauto. apply negr_posr_refl. constructor.
Qed.

Lemma binds_mid : forall (G2 G1 : env) x T, binds x T (G2 ++ x ~ T ++ G1).
Proof.
  intros. unfold binds. apply in_or_app. right. left. reflexivity.
Qed.

Lemma exp_sound : forall G1 T T',
    G1 ⊢ T ⇑ T' ->
    forall G3 L V, [ L ] G3 ++ G1 ⊢k T' <⦂ V -> [ L ] G3 ++ G1 ⊢k T <⦂ V.
Proof.
  induction 1; intros G3 L0 V HV; auto.
  - apply subtykn_top_l with (T := T) in HV. auto.
  - eapply snf_sel2.
    + rewrite <- app_assoc. apply binds_mid.
    + rewrite <- !app_assoc.
      apply IHexposure. constructor.
  - eapply snf_sel2.
    + rewrite <- app_assoc. apply binds_mid.
    + rewrite <- !app_assoc.
      apply IHexposure1. constructor. constructor.
      apply IHexposure2. simpl_env in *. auto.
Qed.

Lemma s2k : forall L G S U,
    [ L ] G ⊢s S <⦂ U -> [ L ] G ⊢k S <⦂ U.
Proof.
  induction 1.
  - constructor.
  - constructor.
  - constructor.
  - inversion H; subst.
    + apply subtykn_top_l. auto.
    + eapply snf_sel2. apply binds_mid.
      rewrite <- app_assoc. apply exp_sound with (T' := typ_bot); auto.
      constructor.
    + eapply snf_sel2. apply binds_mid.
      rewrite <- app_assoc. apply exp_sound with (T' := typ_bnd L0 T); auto.
      rewrite app_assoc. constructor; auto. constructor.
  - inversion H; subst.
    + apply subtykn_bot_r. auto.
    + eapply snf_sel1. apply binds_mid.
      rewrite <- app_assoc. apply exp_sound with (T' := typ_bot); auto.
      constructor.
    + eapply snf_sel1. apply binds_mid.
      rewrite <- app_assoc. apply exp_sound with (T' := typ_bnd T U0); auto.
      rewrite app_assoc. constructor; auto. constructor.
  - constructor; auto.
  - eapply snf_all.
    + instantiate (1 := x). fsetdec.
    + eapply subtykn_L_sub; eauto. fsetdec.
Qed.


Lemma wf_uniq : forall G, wf_env G -> uniq G.
Proof.
  induction 1; auto. apply uniq_push; auto.
  simpl in H. fsetdec.
Qed.

Lemma wf_suffix : forall (A B : env), wf_env (A ++ B) -> wf_env B.
Proof.
  induction A; intros B H; simpl in H; auto.
  destruct a. inversion H; subst. eauto.
Qed.

Lemma wf_mid : forall (A B : env) x T,
    wf_env (A ++ x ~ T ++ B) -> fv T [<=] dom B /\ lc T /\ wf_env B.
Proof.
  intros. apply wf_suffix in H. inversion H; subst. auto.
Qed.

Lemma wf_binds : forall G x T, wf_env G -> binds x T G -> fv T [<=] dom G /\ lc T.
Proof.
  intros. apply in_split in H0. destruct H0 as [A [B ?]]. subst.
  assert (wf_env (A ++ x ~ T ++ B)) by exact H.
  apply wf_mid in H0. destruct H0 as [? [? ?]].
  split; auto. rewrite dom_app. simpl. fsetdec.
Qed.

Lemma uniq_mid_eq : forall (A A' B B' : env) x T T',
    uniq (A ++ (x, T) :: B) -> A ++ (x, T) :: B = A' ++ (x, T') :: B' ->
    T = T' /\ B = B'.
Proof.
  induction A; intros A' B B' x T T' Hu Heq; destruct A'; simpl in *.
  - inversion Heq; auto.
  - inversion Heq; subst. apply uniq_cons_2 in Hu.
    exfalso. apply Hu. rewrite dom_app. simpl. fsetdec.
  - inversion Heq; subst. apply uniq_cons_2 in Hu.
    exfalso. apply Hu. rewrite dom_app. simpl. fsetdec.
  - inversion Heq; subst. destruct p. apply uniq_cons_1 in Hu. eauto.
Qed.

Lemma env_decomp : forall (G G1 G2 A B : env) x T,
    uniq G -> G = G2 ++ G1 -> G = A ++ x ~ T ++ B -> x `in` dom G1 ->
    exists G3, G1 = G3 ++ x ~ T ++ B.
Proof.
  intros. apply binds_In_inv in H2. destruct H2 as [T' ?].
  apply in_split in H2. destruct H2 as [C [D ?]]. subst.
  assert (Heq : (G2 ++ C) ++ (x, T') :: D = A ++ (x, T) :: B).
  { rewrite app_assoc. exact H1. }
  apply uniq_mid_eq in Heq.
  - destruct Heq; subst. exists C. reflexivity.
  - rewrite app_assoc. exact H.
Qed.

Lemma exp_fv : forall G T T',
    G ⊢ T ⇑ T' -> wf_env G -> fv T [<=] dom G -> fv T' [<=] dom G.
Proof.
  induction 1; intros Hwf Hfv; auto; simpl; try fsetdec.
  apply wf_mid in Hwf. destruct Hwf as [? [? ?]].
  specialize (IHexposure1 H3 H1). simpl in IHexposure1.
  assert (fv U' [<=] dom G1) by (apply IHexposure2; auto; fsetdec).
  rewrite dom_app. simpl. fsetdec.
Qed.

Lemma exp_complete : forall L G T W,
    [ L ] G ⊢s T <⦂ W -> wf_env G ->
    forall S U, W = typ_bnd S U ->
    forall G1 G2, G = G2 ++ G1 -> fv T [<=] dom G1 ->
    exists T' : typ, (G1 ⊢ T ⇑ T') /\
          (T' = typ_bot \/
           exists S' U' : typ, T' = typ_bnd S' U' /\
                    [ L ] G ⊢s S <⦂ S' /\ [ L ] G ⊢s U' <⦂ U).
Proof.
  induction 1; intros Hwf S0 U0 HW G1 G2 HG Hfv; try discriminate.
  - exists typ_bot. split; auto. apply exp_stop. simpl. tauto.
  - subst U. inversion H; subst.
    + exfalso. inversion H0.
    + match goal with
      | HG : ?A ++ ?y ~ ?Ty ++ ?B = G2 ++ G1 |- _ =>
          rewrite <- HG in *;
          assert (Hin : y `in` dom G1) by (simpl in Hfv; fsetdec);
          destruct (@env_decomp _ G1 G2 A B y Ty (wf_uniq Hwf) HG eq_refl Hin)
            as [G4 HG4]
      end.
      subst G1. exists typ_bot. split; auto. apply exp_bot. assumption.
    + match goal with
      | HG : ?A ++ ?y ~ ?Ty ++ ?B = G2 ++ G1,
        Hx : ?B ⊢ ?Ty ⇑ typ_bnd _ ?U1 |- _ =>
          rewrite <- HG in *;
          assert (Hin : y `in` dom G1) by (simpl in Hfv; fsetdec);
          destruct (@env_decomp _ G1 G2 A B y Ty (wf_uniq Hwf) HG eq_refl Hin)
            as [G4 HG4];
          assert (Hw : wf_env (A ++ y ~ Ty ++ B)) by exact Hwf;
          apply wf_mid in Hw; destruct Hw as [Hw1 [Hw2 Hw3]];
          assert (Hf : fv U1 [<=] dom B)
            by (eapply exp_fv in Hx; eauto; simpl in Hx; fsetdec);
          edestruct IHstp_subty with (G1 := B) (G2 := A ++ y ~ Ty)
            as [T' [HT' HP]];
          [ exact Hwf | reflexivity | rewrite app_assoc; reflexivity
          | exact Hf | ]
      end.
      subst G1. exists T'. split; auto. econstructor; eauto.
  - inversion HW; subst. exists (typ_bnd S1 U1). split.
    + apply exp_stop. simpl. tauto.
    + right. eauto.
Qed.

Lemma fv_open : forall T k x,
    fv_typ (open_rec_typ k x T) [<=] fv_typ T `union` singleton x.
Proof.
  induction T; intros; simpl; try fsetdec.
  - destruct a; simpl; try fsetdec.
    destruct (k == n); simpl; fsetdec.
  - specialize (IHT1 k x). specialize (IHT2 (S k) x). fsetdec.
  - specialize (IHT1 k x). specialize (IHT2 k x). fsetdec.
Qed.

Lemma lc_open : forall T n x,
    lc_typ_at (S n) T -> lc_typ_at n (open_rec_typ n x T).
Proof.
  induction T; intros n x H; inversion H; subst; simpl; constructor; eauto.
  destruct a; simpl in *.
  - inversion H2; subst. destruct (n == n0); simpl.
    + apply lc_af.
    + apply lc_ab. lia.
  - apply lc_af.
Qed.

Lemma k2s : forall L G S U,
    [ L ] G ⊢k S <⦂ U -> wf_env G ->
    fv S [<=] dom G -> lc S ->
    fv U [<=] dom G -> lc U ->
    [ L ] G ⊢s S <⦂ U.
Proof.
  induction 1; intros Hwf HfS HlS HfU HlU.
  - constructor.
  - constructor.
  - constructor.
  - simpl in *. inversion HlS; inversion HlU; subst.
    constructor; [apply IHsubtykn1 | apply IHsubtykn2]; auto; fsetdec.
  - simpl in *. inversion HlS; inversion HlU; subst.
    eapply ss_all.
    + instantiate (1 := x). simpl. fsetdec.
    + eapply stp_subty_L_sub.
      * apply IHsubtykn.
        -- apply wf_cons; auto. simpl. fsetdec.
        -- simpl. pose proof (fv_open U1 0 x). fsetdec.
        -- simpl. apply lc_open. auto.
        -- simpl. pose proof (fv_open U2 0 x). fsetdec.
        -- simpl. apply lc_open. auto.
      * fsetdec.
  - destruct (@wf_binds _ _ _ Hwf H) as [HfT HlT].
    assert (Hs : [ L ] G ⊢s T <⦂ typ_bnd S typ_top).
    { apply IHsubtykn; auto.
      - simpl. fsetdec.
      - simpl. constructor; auto. constructor. }
    apply in_split in H. destruct H as [A [B ?]]. subst.
    assert (Hwf' : wf_env (A ++ x ~ T ++ B)) by exact Hwf.
    pose proof Hwf' as Hm. apply wf_mid in Hm. destruct Hm as [? [? ?]].
    edestruct exp_complete with (G1 := B) (G2 := A ++ x ~ T)
      as [T' [Hexp [? | [S' [U' [? [? ?]]]]]]]; eauto.
    + subst. eapply ss_sel_right; [ | apply ss_top].
      apply (@dce_top _ A _ _ Hexp).
    + subst. eapply ss_sel_right; [ | eassumption].
      apply (@dce_bnd _ A _ _ _ _ Hexp).
  - destruct (@wf_binds _ _ _ Hwf H) as [HfT HlT].
    assert (Hs : [ L ] G ⊢s T <⦂ typ_bnd typ_bot U).
    { apply IHsubtykn; auto.
      - simpl. fsetdec.
      - simpl. constructor; auto. constructor. }
    apply in_split in H. destruct H as [A [B ?]]. subst.
    assert (Hwf' : wf_env (A ++ x ~ T ++ B)) by exact Hwf.
    pose proof Hwf' as Hm. apply wf_mid in Hm. destruct Hm as [? [? ?]].
    edestruct exp_complete with (G1 := B) (G2 := A ++ x ~ T)
      as [T' [Hexp [? | [S' [U' [? [? ?]]]]]]]; eauto.
    + subst. eapply ss_sel_left; [ | apply ss_bot].
      apply (@uce_bot _ A _ _ Hexp).
    + subst. eapply ss_sel_left; [ | eassumption].
      apply (@uce_bnd _ A _ _ _ _ Hexp).
Qed.

Theorem subtykn_equiv_stp_subty : forall L G S U,
    wf_env G ->
    fv S [<=] dom G -> lc S ->
    fv U [<=] dom G -> lc U ->
    [ L ] G ⊢k S <⦂ U <->
    [ L ] G ⊢s S <⦂ U.
Proof.
  intros L G S U Hwf HfS HlS HfU HlU. split; intro H.
  - apply k2s; auto.
  - apply s2k; auto.
Qed.
