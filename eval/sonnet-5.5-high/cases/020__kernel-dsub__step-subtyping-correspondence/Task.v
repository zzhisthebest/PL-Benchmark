Set Implicit Arguments.

Require Import Definitions.

Require Import Step.

Require Import Misc.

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
From Stdlib Require Import Lia.

(* ---------- Basic helpers ---------- *)

Lemma wf_env_uniq : forall G, wf_env G -> uniq G.
Proof.
  induction 1.
  - constructor.
  - apply uniq_push; auto.
    simpl in *. fsetdec.
Qed.

Lemma wf_env_split : forall G2 x T G1,
    wf_env (G2 ++ x ~ T ++ G1) ->
    wf_env G1 /\ fv T [<=] dom G1 /\ lc T.
Proof.
  induction G2; intros x T G1 H.
  - simpl in H. inversion H; subst. exact (conj H5 (conj H4 H6)).
  - simpl in H. inversion H; subst. exact (IHG2 _ _ _ H4).
Qed.

Lemma split_suffix : forall (G2 G1 G2' G1' : env) (y : var) (T : typ),
    G2 ++ G1 = G2' ++ y ~ T ++ G1' ->
    uniq (G2 ++ G1) ->
    y `in` dom G1 ->
    exists G3, G1 = G3 ++ y ~ T ++ G1'.
Proof.
  induction G2; intros G1 G2' G1' y T E U I.
  - simpl in E. subst. eauto.
  - destruct G2' as [|p G2'].
    + simpl in E. destruct a as [z b].
      injection E; intros; subst.
      inversion U; subst.
      exfalso. apply H3. rewrite dom_app. fsetdec.
    + simpl in E. destruct a as [z b].
      injection E; intros; subst.
      inversion U; subst.
      eapply IHG2; eauto.
Qed.

Lemma lc_open_typ : forall U n x,
    lc_at (S n) U -> lc_at n (open_rec n x U).
Proof.
  induction U; intros n x H; simpl.
  - constructor.
  - constructor.
  - inversion H; subst. constructor.
    destruct a; simpl.
    + inversion H2; subst. destruct (n == n0); constructor; lia.
    + constructor.
  - inversion H; subst. constructor; [exact (IHU1 _ _ H3) | exact (IHU2 _ _ H4)].
  - inversion H; subst. constructor; [exact (IHU1 _ _ H3) | exact (IHU2 _ _ H4)].
Qed.

Lemma fv_open_typ : forall U n x,
    fv_typ (open_rec_typ n x U) [<=] add x (fv_typ U).
Proof.
  induction U; intros n x; simpl.
  - fsetdec.
  - fsetdec.
  - destruct a; simpl.
    + destruct (n == n0); simpl; fsetdec.
    + fsetdec.
  - pose proof (IHU1 n x). pose proof (IHU2 (S n) x). fsetdec.
  - pose proof (IHU1 n x). pose proof (IHU2 n x). fsetdec.
Qed.

(* ---------- Exposure / casts: weakening-like facts ---------- *)

Lemma exp_strengthen : forall G T U,
    G ⊢ T ⇑ U ->
    forall K2 K1, G = K2 ++ K1 -> uniq G -> fv T [<=] dom K1 ->
    K1 ⊢ T ⇑ U.
Proof.
  intros G T U H. destruct H; intros K2 K0 E Un Fv.
  - constructor; auto.
  - constructor.
  - simpl in Fv.
    assert (x `in` dom K0) by fsetdec.
    destruct (@split_suffix K2 K0 _ _ _ _ (eq_sym E) (eq_ind _ (@uniq typ) Un _ E) H0) as [G3 ->].
    constructor; auto.
  - simpl in Fv.
    assert (x `in` dom K0) by fsetdec.
    destruct (@split_suffix K2 K0 _ _ _ _ (eq_sym E) (eq_ind _ (@uniq typ) Un _ E) H1) as [G3 ->].
    econstructor; eauto.
Qed.

Lemma exp_top_inv : forall G X, G ⊢ typ_top ⇑ X -> X = typ_top.
Proof.
  intros. inversion H; subst; auto.
Qed.

Lemma exp_pres : forall G T U,
    G ⊢ T ⇑ U ->
    wf_env G -> fv T [<=] dom G -> lc T ->
    fv U [<=] dom G /\ lc U.
Proof.
  intros G T U H. induction H; intros W Fv Lc.
  - exact (conj Fv Lc).
  - split; [simpl; fsetdec | constructor].
  - split; [simpl; fsetdec | constructor].
  - destruct (wf_env_split _ _ _ _ W) as [W1 [F1 L1]].
    assert (D : dom G1 [<=] dom (G2 ++ x ~ T ++ G1)) by (rewrite dom_app; simpl; fsetdec).
    destruct (IHexposure1 W1 F1 L1) as [F2 L2].
    inversion L2; subst.
    simpl in F2.
    destruct (IHexposure2 W1 (ltac:(fsetdec)) H5) as [F3 L3].
    split; auto. fsetdec.
Qed.

Lemma up_pres : forall G x T,
    G ⊢ x ↗! T -> wf_env G ->
    fv T [<=] dom G /\ lc T.
Proof.
  intros G x T H W. destruct H.
  - split; [simpl; fsetdec | constructor].
  - destruct (wf_env_split _ _ _ _ W) as [W1 [F1 L1]].
    split; [simpl; fsetdec | constructor].
  - destruct (wf_env_split _ _ _ _ W) as [W1 [F1 L1]].
    assert (D : dom G1 [<=] dom (G2 ++ x ~ T ++ G1)) by (rewrite dom_app; simpl; fsetdec).
    destruct (exp_pres H W1 F1 L1) as [F2 L2].
    inversion L2; subst. simpl in F2. split; auto. fsetdec.
Qed.

Lemma down_pres : forall G x T,
    G ⊢ x ↘! T -> wf_env G ->
    fv T [<=] dom G /\ lc T.
Proof.
  intros G x T H W. destruct H.
  - split; [simpl; fsetdec | constructor].
  - split; [simpl; fsetdec | constructor].
  - destruct (wf_env_split _ _ _ _ W) as [W1 [F1 L1]].
    assert (D : dom G1 [<=] dom (G2 ++ x ~ T ++ G1)) by (rewrite dom_app; simpl; fsetdec).
    destruct (exp_pres H W1 F1 L1) as [F2 L2].
    inversion L2; subst. simpl in F2. split; auto. fsetdec.
Qed.

Lemma exp_strengthen_mid : forall G2 x T G1 A B,
    G2 ++ x ~ T ++ G1 ⊢ A ⇑ B ->
    wf_env (G2 ++ x ~ T ++ G1) ->
    fv A [<=] dom G1 ->
    G1 ⊢ A ⇑ B.
Proof.
  intros G2 x T G1 A B H W F.
  refine (exp_strengthen H (G2 ++ x ~ T) G1 _ (wf_env_uniq W) F).
  rewrite <- app_assoc. reflexivity.
Qed.

Lemma binds_mid' : forall (G K G2 G1 : env) x T,
    G = K ++ G2 ++ x ~ T ++ G1 -> binds x T G.
Proof.
  intros. subst. apply binds_app_3. apply binds_app_3.
  apply binds_app_2. unfold binds. simpl. auto.
Qed.

(* ---------- Index set irrelevance ---------- *)

Lemma stp_eq_L : forall L G S U,
    [ L ] G ⊢s S <⦂ U -> forall L', L [=] L' -> [ L' ] G ⊢s S <⦂ U.
Proof.
  induction 1; intros L' E.
  - constructor.
  - constructor.
  - constructor.
  - econstructor; eauto.
  - econstructor; eauto.
  - constructor; eauto.
  - eapply ss_all with (x := x).
    + fsetdec.
    + apply IHstp_subty. fsetdec.
Qed.

Lemma kn_eq_L : forall L G S U,
    [ L ] G ⊢k S <⦂ U -> forall L', L [=] L' -> [ L' ] G ⊢k S <⦂ U.
Proof.
  induction 1; intros L' E.
  - constructor.
  - constructor.
  - constructor.
  - constructor; eauto.
  - eapply snf_all with (x := x).
    + fsetdec.
    + apply IHsubtykn. fsetdec.
  - econstructor; eauto.
  - econstructor; eauto.
Qed.

(* ---------- Kernel lemmas ---------- *)

Lemma kn_up : forall G1 A B,
    G1 ⊢ A ⇑ B ->
    forall L1 T1, B = typ_bnd L1 T1 ->
    forall L G, (exists G2, G = G2 ++ G1) ->
    forall U, [ L ] G ⊢k T1 <⦂ U ->
    [ L ] G ⊢k A <⦂ typ_bnd typ_bot U.
Proof.
  induction 1 as [Ga Ta Hn | Ga Ta | G1 G2 T x Hb IH | G1 G2 T x L0 U0 U' H1 IH1 H2 IH2];
    intros L1 T1 E L G [G2s HG] U Hk.
  - subst. constructor; [constructor | exact Hk].
  - discriminate.
  - discriminate.
  - assert (Hbd : binds x T G) by (eapply binds_mid'; exact HG).
    eapply snf_sel2; [exact Hbd |].
    apply (IH1 L0 U0 eq_refl L G).
    + exists (G2s ++ G2 ++ x ~ T). rewrite HG. rewrite <- ?app_assoc. reflexivity.
    + apply (IH2 L1 T1 E L G).
      * exists (G2s ++ G2 ++ x ~ T). rewrite HG. rewrite <- ?app_assoc. reflexivity.
      * exact Hk.
Qed.

Lemma kn_bot_exp : forall G1 A B,
    G1 ⊢ A ⇑ B ->
    B = typ_bot ->
    forall L G, (exists G2, G = G2 ++ G1) ->
    forall S U, [ L ] G ⊢k A <⦂ typ_bnd S U.
Proof.
  induction 1 as [Ga Ta Hn | Ga Ta | G1 G2 T x Hb IH | G1 G2 T x L0 U0 U' H1 IH1 H2 IH2];
    intros E L G [G2s HG] S U.
  - subst. constructor.
  - discriminate.
  - assert (Hbd : binds x T G) by (eapply binds_mid'; exact HG).
    eapply snf_sel2; [exact Hbd |].
    apply (IH E L G).
    exists (G2s ++ G2 ++ x ~ T). rewrite HG. rewrite <- ?app_assoc. reflexivity.
  - assert (Hbd : binds x T G) by (eapply binds_mid'; exact HG).
    eapply snf_sel2; [exact Hbd |].
    eapply (kn_up H1 (L1 := L0) (T1 := U0) eq_refl (L := L) (G := G)).
    + exists (G2s ++ G2 ++ x ~ T). rewrite HG. rewrite <- ?app_assoc. reflexivity.
    + apply (IH2 E L G).
      exists (G2s ++ G2 ++ x ~ T). rewrite HG. rewrite <- ?app_assoc. reflexivity.
Qed.

Lemma kn_down : forall G1 A B,
    G1 ⊢ A ⇑ B ->
    forall L1 U1, B = typ_bnd L1 U1 ->
    forall L G, (exists G2, G = G2 ++ G1) ->
    forall U0, [ L ] G ⊢k U0 <⦂ L1 ->
    [ L ] G ⊢k A <⦂ typ_bnd U0 typ_top.
Proof.
  induction 1 as [Ga Ta Hn | Ga Ta | G1 G2 T x Hb IH | G1 G2 T x L0 U0 U' H1 IH1 H2 IH2];
    intros L1 T1 E L G [G2s HG] V Hk.
  - subst. constructor; [exact Hk | constructor].
  - discriminate.
  - discriminate.
  - assert (Hbd : binds x T G) by (eapply binds_mid'; exact HG).
    eapply snf_sel2; [exact Hbd |].
    eapply (kn_up H1 (L1 := L0) (T1 := U0) eq_refl (L := L) (G := G)).
    + exists (G2s ++ G2 ++ x ~ T). rewrite HG. rewrite <- ?app_assoc. reflexivity.
    + apply (IH2 L1 T1 E L G).
      * exists (G2s ++ G2 ++ x ~ T). rewrite HG. rewrite <- ?app_assoc. reflexivity.
      * exact Hk.
Qed.

Inductive spine (W : typ) : typ -> typ -> Prop :=
| sp_bot : spine W typ_bot W
| sp_bnd : forall S V V', spine W V V' -> spine W (typ_bnd S V) (typ_bnd S V').

Lemma kn_spine : forall L G T V,
    [ L ] G ⊢k T <⦂ V ->
    forall W V', spine W V V' -> [ L ] G ⊢k T <⦂ V'.
Proof.
  induction 1; intros W V' Sp; try (inversion Sp; fail).
  - constructor.
  - inversion Sp; subst. apply snf_bnd; eauto.
  - eapply snf_sel2; [eassumption |].
    eapply IHsubtykn. constructor. exact Sp.
Qed.

Inductive spine2 (S' : typ) : typ -> typ -> Prop :=
| sp2_here : forall U, spine2 S' (typ_bnd typ_top U) (typ_bnd S' U)
| sp2_bnd : forall S V V', spine2 S' V V' -> spine2 S' (typ_bnd S V) (typ_bnd S V').

Lemma kn_top_left_aux : forall L G T V,
    [ L ] G ⊢k T <⦂ V ->
    (T = typ_top -> forall S', [ L ] G ⊢k S' <⦂ V) /\
    (forall S' V', spine2 S' V V' -> [ L ] G ⊢k T <⦂ V').
Proof.
  induction 1.
  - split; [discriminate | intros S' V' Sp; inversion Sp].
  - split; [intros _ S'; constructor | intros S' V' Sp; inversion Sp].
  - split; [discriminate | intros; constructor].
  - destruct IHsubtykn1 as [A1 A2], IHsubtykn2 as [B1 B2].
    split; [discriminate |].
    intros S' V' Sp. inversion Sp; subst.
    + apply snf_bnd; [exact (A1 eq_refl S') | exact H0].
    + apply snf_bnd; [exact H | exact (B2 S' _ H4)].
  - split; [discriminate | intros S' V' Sp; inversion Sp].
  - destruct IHsubtykn as [A1 A2].
    split; [| intros S' V' Sp; inversion Sp].
    intros E S'. subst.
    eapply snf_sel1; [eassumption |].
    exact (A2 S' _ (sp2_here _ _)).
  - destruct IHsubtykn as [A1 A2].
    split; [discriminate |].
    intros S' V' Sp.
    eapply snf_sel2; [eassumption |].
    exact (A2 S' _ (sp2_bnd _ Sp)).
Qed.

Lemma kn_top_left : forall L G U,
    [ L ] G ⊢k typ_top <⦂ U ->
    forall S', [ L ] G ⊢k S' <⦂ U.
Proof.
  intros. destruct (kn_top_left_aux H) as [A _]. exact (A eq_refl S').
Qed.

Lemma stp_to_exposure : forall L G T V,
    [ L ] G ⊢s T <⦂ V ->
    forall S U, V = typ_bnd S U ->
    wf_env G -> fv T [<=] dom G -> lc T ->
    (G ⊢ T ⇑ typ_bot) \/
    exists L' U', (G ⊢ T ⇑ typ_bnd L' U') /\
                  [ L ] G ⊢s S <⦂ L' /\ [ L ] G ⊢s U' <⦂ U.
Proof.
  induction 1; intros S0 U0 E W Fv Lc; try discriminate.
  - left. apply exp_stop. intro Hx. exact Hx.
  - destruct (up_pres H W) as [F1 L1].
    specialize (IHstp_subty S0 U0 E W F1 L1).
    inversion H; subst.
    + exfalso. destruct IHstp_subty as [Hb | (L' & U' & He & _)].
      * apply exp_top_inv in Hb. discriminate.
      * apply exp_top_inv in He. discriminate.
    + left. constructor. assumption.
    + destruct (wf_env_split _ _ _ _ W) as [W1 [F2 L2]].
      destruct (exp_pres H1 W1 F2 L2) as [F3 L3].
      inversion L3; subst. simpl in F3.
      destruct IHstp_subty as [Hb | (L' & U' & He & Hs1 & Hs2)].
      * left. eapply exp_bnd; [exact H1 |].
        eapply exp_strengthen_mid; [exact Hb | exact W | fsetdec].
      * right. exists L', U'. split; [| auto].
        eapply exp_bnd; [exact H1 |].
        eapply exp_strengthen_mid; [exact He | exact W | fsetdec].
  - inversion E; subst. right. exists S1, U1.
    split; [apply exp_stop; intro Hx; exact Hx | auto].
Qed.

Lemma lc_bnd_inv : forall S U, lc (typ_bnd S U) -> lc S /\ lc U.
Proof.
  intros. inversion H; subst. auto.
Qed.

Lemma fv_bnd_inv : forall S U D, fv (typ_bnd S U) [<=] D -> fv S [<=] D /\ fv U [<=] D.
Proof.
  intros. simpl in H. split; fsetdec.
Qed.

Lemma extend_ok : forall G x T U1 U2 L,
    wf_env G ->
    x `notin` union (fv G) (union (fv T) (union (fv U1) (union (fv U2) L))) ->
    fv (typ_all T U1) [<=] dom G -> lc (typ_all T U1) ->
    fv (typ_all T U2) [<=] dom G -> lc (typ_all T U2) ->
    wf_env (x ~ T ++ G) /\
    fv (open x U1) [<=] dom (x ~ T ++ G) /\ lc (open x U1) /\
    fv (open x U2) [<=] dom (x ~ T ++ G) /\ lc (open x U2).
Proof.
  intros G x T U1 U2 L W Fr F1 C1 F2 C2.
  inversion C1; subst. inversion C2; subst.
  simpl in F1, F2.
  assert (O1 := fv_open_typ U1 0 x).
  assert (O2 := fv_open_typ U2 0 x).
  repeat split.
  - apply wf_cons; auto. simpl. fsetdec.
  - simpl. fsetdec.
  - exact (lc_open_typ x H3).
  - simpl. fsetdec.
  - exact (lc_open_typ x H5).
Qed.

Lemma binds_wf : forall G x T,
    wf_env G -> binds x T G ->
    exists G2 G1, G = G2 ++ x ~ T ++ G1 /\ wf_env G1 /\
                  fv T [<=] dom G1 /\ lc T.
Proof.
  intros G x T W H.
  destruct (@binds_split _ _ _ _ H) as [G1 [G2 EG]].
  exists G2, G1. subst G.
  destruct (wf_env_split _ _ _ _ W) as [W1 [Fb Lb]].
  auto.
Qed.

Lemma kn_to_stp : forall L G S U,
    [ L ] G ⊢k S <⦂ U ->
    wf_env G ->
    fv S [<=] dom G -> lc S ->
    fv U [<=] dom G -> lc U ->
    [ L ] G ⊢s S <⦂ U.
Proof.
  induction 1; intros W F1 C1 F2 C2.
  - constructor.
  - constructor.
  - constructor.
  - destruct (fv_bnd_inv F1) as [F1a F1b].
    destruct (fv_bnd_inv F2) as [F2a F2b].
    destruct (lc_bnd_inv C1) as [C1a C1b].
    destruct (lc_bnd_inv C2) as [C2a C2b].
    constructor; auto.
  - destruct (extend_ok W H F1 C1 F2 C2) as (W' & Fa & Ca & Fb & Cb).
    eapply ss_all with (x := x).
    + fsetdec.
    + eapply stp_eq_L; [apply IHsubtykn; auto | fsetdec].
  - destruct (@binds_wf _ _ _ W H) as (G2 & G1 & EG & W1 & Fb & Lb).
    subst G.
    assert (D : dom G1 [<=] dom (G2 ++ x ~ T ++ G1))
      by (rewrite dom_app; simpl; fsetdec).
    assert (Fbn : fv (typ_bnd S typ_top) [<=] dom (G2 ++ x ~ T ++ G1))
      by (simpl in *; fsetdec).
    assert (Lbn : lc (typ_bnd S typ_top)) by (constructor; [exact C1 | constructor]).
    pose proof (IHsubtykn W (ltac:(fsetdec)) Lb Fbn Lbn) as IH.
    destruct (stp_to_exposure IH eq_refl W (ltac:(fsetdec)) Lb)
      as [Hb | (L' & U' & He & Hs1 & Hs2)].
    + eapply ss_sel_right; [| constructor].
      apply dce_top. eapply exp_strengthen_mid; [exact Hb | exact W | exact Fb].
    + eapply ss_sel_right; [| exact Hs1].
      eapply dce_bnd. eapply exp_strengthen_mid; [exact He | exact W | exact Fb].
  - destruct (@binds_wf _ _ _ W H) as (G2 & G1 & EG & W1 & Fb & Lb).
    subst G.
    assert (D : dom G1 [<=] dom (G2 ++ x ~ T ++ G1))
      by (rewrite dom_app; simpl; fsetdec).
    assert (Fbn : fv (typ_bnd typ_bot U) [<=] dom (G2 ++ x ~ T ++ G1))
      by (simpl in *; fsetdec).
    assert (Lbn : lc (typ_bnd typ_bot U)) by (constructor; [constructor | exact C2]).
    pose proof (IHsubtykn W (ltac:(fsetdec)) Lb Fbn Lbn) as IH.
    destruct (stp_to_exposure IH eq_refl W (ltac:(fsetdec)) Lb)
      as [Hb | (L' & U' & He & Hs1 & Hs2)].
    + eapply ss_sel_left; [| constructor].
      apply uce_bot. eapply exp_strengthen_mid; [exact Hb | exact W | exact Fb].
    + eapply ss_sel_left; [| exact Hs2].
      eapply uce_bnd. eapply exp_strengthen_mid; [exact He | exact W | exact Fb].
Qed.

Lemma binds_here : forall (G2 G1 : env) x T, binds x T (G2 ++ x ~ T ++ G1).
Proof.
  intros. apply binds_app_3. apply binds_app_2. unfold binds. simpl. auto.
Qed.

Lemma ex_suffix : forall (G2 G1 : env) x T,
    exists K, G2 ++ x ~ T ++ G1 = K ++ G1.
Proof.
  intros. exists (G2 ++ x ~ T). rewrite <- app_assoc. reflexivity.
Qed.

Lemma stp_to_kn : forall L G S U,
    [ L ] G ⊢s S <⦂ U ->
    wf_env G ->
    fv S [<=] dom G -> lc S ->
    fv U [<=] dom G -> lc U ->
    [ L ] G ⊢k S <⦂ U.
Proof.
  induction 1; intros W F1 C1 F2 C2.
  - constructor.
  - constructor.
  - constructor.
  - destruct (up_pres H W) as [FT LT].
    pose proof (IHstp_subty W FT LT F2 C2) as IH.
    inversion H; subst.
    + exact (kn_top_left IH _).
    + eapply snf_sel2; [apply binds_here |].
      eapply kn_bot_exp; [eassumption | reflexivity | apply ex_suffix].
    + eapply snf_sel2; [apply binds_here |].
      eapply kn_up; [eassumption | reflexivity | apply ex_suffix | exact IH].
  - destruct (down_pres H W) as [FT LT].
    pose proof (IHstp_subty W F1 C1 FT LT) as IH.
    inversion H; subst.
    + exact (kn_spine IH (sp_bot _)).
    + eapply snf_sel1; [apply binds_here |].
      eapply kn_bot_exp; [eassumption | reflexivity | apply ex_suffix].
    + eapply snf_sel1; [apply binds_here |].
      eapply kn_down; [eassumption | reflexivity | apply ex_suffix | exact IH].
  - destruct (fv_bnd_inv F1) as [F1a F1b].
    destruct (fv_bnd_inv F2) as [F2a F2b].
    destruct (lc_bnd_inv C1) as [C1a C1b].
    destruct (lc_bnd_inv C2) as [C2a C2b].
    apply snf_bnd; auto.
  - destruct (extend_ok W H F1 C1 F2 C2) as (W' & Fa & Ca & Fb & Cb).
    eapply snf_all with (x := x).
    + fsetdec.
    + eapply kn_eq_L; [apply IHstp_subty; auto | fsetdec].
Qed.
Theorem subtykn_equiv_stp_subty : forall L G S U,
    wf_env G ->
    fv S [<=] dom G -> lc S ->
    fv U [<=] dom G -> lc U ->
    [ L ] G ⊢k S <⦂ U <->
    [ L ] G ⊢s S <⦂ U.
Proof.
  intros L G S U W F1 C1 F2 C2. split; intros H.
  - apply kn_to_stp; auto.
  - apply stp_to_kn; auto.
Qed.
