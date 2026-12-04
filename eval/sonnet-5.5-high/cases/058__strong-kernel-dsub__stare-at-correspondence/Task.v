Set Implicit Arguments.

Require Import Definitions.

Require Import Stareat.

Require Import Misc.

Reserved Notation "[ L ] G1 ⊢k S <⦂ U k⊣ G2" (at level 70).

Inductive subtysk : vars -> env -> typ -> typ -> env -> Prop :=

| ssk_refl : forall L G1 G2 x,
    [ L ] G1 ⊢k typ_sel x <⦂ typ_sel x k⊣ G2

| ssk_top : forall L G1 G2 T,
    [ L ] G1 ⊢k T <⦂ typ_top k⊣ G2

| ssk_bot : forall L G1 G2 T,
    [ L ] G1 ⊢k typ_bot <⦂ T k⊣ G2

| ssk_bnd : forall L G1 G2 S T1 T2 U,
    [ L ] G2 ⊢k S <⦂ T1 k⊣ G1 ->
    [ L ] G1 ⊢k T2 <⦂ U k⊣ G2 ->
    [ L ] G1 ⊢k typ_bnd T1 T2 <⦂ typ_bnd S U k⊣ G2

| ssk_all : forall L G1 G2 T1 T2 U1 U2 x,
    x `notin` fv G1 `union` fv T1 `union` fv T2
      `union` fv U1 `union` fv U2 `union` fv G2 `union` L ->
    [ L ] G2 ⊢k T2 <⦂ T1 k⊣ G1 ->
    [ union L (union (singleton x) (fv T2)) ]
      x ~ T1 ++ G1 ⊢k open x U1 <⦂ open x U2 k⊣ x ~ T2 ++ G2 ->
    [ L ] G1 ⊢k typ_all T1 U1 <⦂ typ_all T2 U2 k⊣ G2

| ssk_sel1 : forall L G1 G2 x T S,
    binds x T G2 ->
    [ L ] G2 ⊢k T <⦂ typ_bnd S typ_top k⊣ G1 ->
    [ L ] G1 ⊢k S <⦂ typ_sel $ avar_f x k⊣ G2

| ssk_sel2 : forall L G1 G2 x T U,
    binds x T G1 ->
    [ L ] G1 ⊢k T <⦂ typ_bnd typ_bot U k⊣ G2 ->
    [ L ] G1 ⊢k typ_sel $ avar_f x <⦂ U k⊣ G2
where "[ L ] G1 ⊢k S <⦂ U k⊣ G2" := (subtysk L G1 S U G2).

Reserved Notation "[ L ] G1 >> T '<⦂p' U << G2" (at level 70).

From Stdlib Require Import Lia.

(** ---------- basic facts about environments ---------- *)

Definition Ins (G G' : env) : Prop :=
  exists P A Q, G = P ++ Q /\ G' = P ++ A ++ Q.

Lemma Ins_refl : forall G, Ins G G.
Proof. intros G. exists nil, nil, G. simpl. auto. Qed.

Lemma Ins_cons : forall x T G G', Ins G G' -> Ins (x ~ T ++ G) (x ~ T ++ G').
Proof.
  intros x T G G' (P & A & Q & H1 & H2).
  exists (x ~ T ++ P), A, Q. subst. simpl. split; reflexivity.
Qed.

Lemma Ins_pre : forall A Q, Ins Q (A ++ Q).
Proof. intros. exists nil, A, Q. simpl. auto. Qed.

Lemma fv_env_def : forall G : env, fv G = dom G `union` fv_values fv G.
Proof. reflexivity. Qed.

Lemma fv_values_app : forall (A B : env),
    fv_values fv (A ++ B) [=] fv_values fv A `union` fv_values fv B.
Proof.
  induction A as [|[x T] A IH]; simpl; intros B.
  - fsetdec.
  - specialize (IH B). fsetdec.
Qed.

Lemma fv_env_app : forall (A B : env), fv (A ++ B) [=] fv A `union` fv B.
Proof.
  intros. rewrite !fv_env_def. rewrite dom_app, fv_values_app. fsetdec.
Qed.

Lemma fv_env_nil : fv (nil : env) [=] {}.
Proof. rewrite fv_env_def. simpl. fsetdec. Qed.

Lemma fv_env_cons : forall x (T : typ) (G : env),
    fv (x ~ T ++ G) [=] singleton x `union` fv T `union` fv G.
Proof.
  intros. rewrite fv_env_app. rewrite !fv_env_def. simpl. 
  change (fv T) with (fv_typ T). fsetdec.
Qed.

Lemma fv_env_suffix : forall (A B : env), fv B [<=] fv (A ++ B).
Proof. intros. rewrite fv_env_app. fsetdec. Qed.

Lemma dom_fv_env : forall G : env, dom G [<=] fv G.
Proof. intros. rewrite fv_env_def. fsetdec. Qed.

Lemma binds_fv : forall x (T : typ) (G : env), binds x T G -> fv T [<=] fv G.
Proof.
  induction G as [|[y U] G IH]; intros H.
  - inversion H.
  - change ((y,U)::G) with (y ~ U ++ G). rewrite fv_env_cons.
    simpl in H. destruct H as [H|H].
    + inversion H; subst. fsetdec.
    + specialize (IH H). fsetdec.
Qed.

Lemma binds_dom_fv : forall x (T : typ) (G : env), binds x T G -> x `in` fv G.
Proof. intros. apply binds_In in H. apply dom_fv_env in H. auto. Qed.

Lemma Ins_fv : forall G G' : env, Ins G G' -> fv G [<=] fv G'.
Proof.
  intros G G' (P & A & Q & -> & ->). rewrite !fv_env_app. fsetdec.
Qed.

Lemma fv_open_rec : forall T n x, fv (open_rec n x T) [<=] singleton x `union` fv T.
Proof.
  induction T; intros n x; simpl open_rec; simpl fv.
  - fsetdec.
  - fsetdec.
  - destruct a; simpl.
    + destruct (n == n0); simpl; fsetdec.
    + fsetdec.
  - specialize (IHT1 n x). specialize (IHT2 (S n) x). fsetdec.
  - specialize (IHT1 n x). specialize (IHT2 n x). fsetdec.
Qed.

Lemma fv_open : forall T x, fv (open x T) [<=] singleton x `union` fv T.
Proof. intros. apply fv_open_rec. Qed.

Lemma lc_open_rec : forall T n x, lc_at (S n) T -> lc_at n (open_rec n x T).
Proof.
  induction T; intros n x H; simpl open_rec.
  - constructor.
  - constructor.
  - destruct a; simpl.
    + destruct (n == n0).
      * constructor. constructor.
      * inversion H; subst. match goal with H1 : lc_at _ (avar_b _) |- _ => inversion H1; subst end. constructor. constructor. lia.
    + constructor. constructor.
  - inversion H; subst. constructor; [apply IHT1 | apply IHT2]; assumption.
  - inversion H; subst. constructor; [apply IHT1 | apply IHT2]; assumption.
Qed.

Lemma lc_open : forall T x, lc_at 1 T -> lc (open x T).
Proof. intros. apply lc_open_rec. auto. Qed.

(** ---------- fv of types, wf_env ---------- *)

Lemma fv_top : fv typ_top = {}. Proof. reflexivity. Qed.
Lemma fv_bot : fv typ_bot = {}. Proof. reflexivity. Qed.
Lemma fv_bnd : forall S U, fv (typ_bnd S U) = fv S `union` fv U. Proof. reflexivity. Qed.
Lemma fv_all : forall S U, fv (typ_all S U) = fv S `union` fv U. Proof. reflexivity. Qed.
Lemma fv_self : forall x, fv (typ_sel (avar_f x)) = singleton x. Proof. reflexivity. Qed.

Lemma dom_cons : forall x (T : typ) (G : env), dom (x ~ T ++ G) [=] singleton x `union` dom G.
Proof. intros. simpl. fsetdec. Qed.

Lemma wf_env_uniq : forall G, wf_env G -> uniq G.
Proof.
  induction 1.
  - constructor.
  - constructor; auto.
    pose proof (dom_fv_env G). fsetdec.
Qed.

Lemma wf_env_binds : forall G, wf_env G -> forall x (T : typ), binds x T G ->
    fv T [<=] dom G /\ lc T.
Proof.
  induction 1; intros y U Hb.
  - inversion Hb.
  - simpl in Hb. destruct Hb as [Hb | Hb].
    + inversion Hb; subst. rewrite dom_cons. split; [fsetdec | assumption].
    + destruct (IHwf_env _ _ Hb) as [Ha Hc]. rewrite dom_cons. split; [fsetdec | assumption].
Qed.

Lemma wf_env_tail : forall A B, wf_env (A ++ B) -> wf_env B.
Proof.
  induction A as [|[x T] A IH]; intros B H; simpl in H.
  - assumption.
  - inversion H; subst. apply IH. assumption.
Qed.

Lemma Ins_dom : forall G G' : env, Ins G G' -> dom G [<=] dom G'.
Proof.
  intros G G' (P & A & Q & -> & ->). rewrite !dom_app. fsetdec.
Qed.

Lemma binds_Ins : forall (G G' : env) x (T : typ), Ins G G' -> binds x T G -> binds x T G'.
Proof.
  intros G G' x T (P & A & Q & -> & ->) H.
  apply binds_app_1 in H. destruct H as [H | H].
  - apply binds_app_l. assumption.
  - apply binds_app_r. apply binds_app_r. assumption.
Qed.

Lemma binds_Ins_rev : forall (G G' : env) x (T : typ),
    Ins G G' -> uniq G' -> x `in` dom G -> binds x T G' -> binds x T G.
Proof.
  intros G G' x T (P & A & Q & -> & ->) Hu Hd H.
  apply binds_app_1 in H. destruct H as [H | H].
  - apply binds_app_l. assumption.
  - apply binds_app_1 in H. destruct H as [H | H].
    + exfalso. apply binds_In in H.
      apply uniq_app_iff in Hu. destruct Hu as [Hu1 [Hu2 Hu3]].
      apply uniq_app_iff in Hu2. destruct Hu2 as [Hu4 [Hu5 Hu6]].
      unfold disjoint in Hu3, Hu6. rewrite dom_app in Hd, Hu3.
      fsetdec.
    + apply binds_app_r. assumption.
Qed.

(** ---------- kernel: monotonicity, weakening, strengthening ---------- *)

Lemma subtysk_mono : forall L G1 S U G2, subtysk L G1 S U G2 ->
    forall L', L' [<=] L -> subtysk L' G1 S U G2.
Proof.
  induction 1; intros L' HL.
  - constructor.
  - constructor.
  - constructor.
  - constructor; auto.
  - eapply ssk_all with (x := x).
    + fsetdec.
    + apply IHsubtysk1. assumption.
    + apply IHsubtysk2. fsetdec.
  - econstructor; eauto.
  - econstructor; eauto.
Qed.

Lemma subtysk_weaken : forall L G1 S U G2, subtysk L G1 S U G2 ->
    forall G1' G2', Ins G1 G1' -> Ins G2 G2' ->
    fv G1' [<=] L -> fv G2' [<=] L -> fv S [<=] L -> fv U [<=] L ->
    subtysk L G1' S U G2'.
Proof.
  induction 1; intros G1' G2' I1 I2 F1 F2 FS FU.
  - constructor.
  - constructor.
  - constructor.
  - rewrite fv_bnd in FS, FU. constructor.
    + apply IHsubtysk1; auto; fsetdec.
    + apply IHsubtysk2; auto; fsetdec.
  - rewrite fv_all in FS, FU.
    eapply ssk_all with (x := x).
    + fsetdec.
    + apply IHsubtysk1; auto; fsetdec.
    + refine (IHsubtysk2 (x ~ T1 ++ G1') (x ~ T2 ++ G2') _ _ _ _ _ _).
      * apply Ins_cons. assumption.
      * apply Ins_cons. assumption.
      * rewrite fv_env_cons. fsetdec.
      * rewrite fv_env_cons. fsetdec.
      * pose proof (fv_open U1 x). fsetdec.
      * pose proof (fv_open U2 x). fsetdec.
  - rewrite fv_self in FU.
    pose proof (binds_fv _ _ _ H) as Hf.
    pose proof (Ins_fv I2) as Hf2.
    econstructor.
    + eapply binds_Ins; eauto.
    + apply IHsubtysk; try assumption; try (rewrite fv_bnd, ?fv_top, ?fv_bot); fsetdec.
  - rewrite fv_self in FS.
    pose proof (binds_fv _ _ _ H) as Hf.
    pose proof (Ins_fv I1) as Hf2.
    econstructor.
    + eapply binds_Ins; eauto.
    + apply IHsubtysk; try assumption; try (rewrite fv_bnd, ?fv_top, ?fv_bot); fsetdec.
Qed.

Lemma lc_bnd_inv : forall S U, lc (typ_bnd S U) -> lc S /\ lc U.
Proof. intros S U H. inversion H; subst. split; assumption. Qed.

Lemma lc_all_inv : forall S U, lc (typ_all S U) -> lc S /\ lc_at 1 U.
Proof. intros S U H. inversion H; subst. split; assumption. Qed.

Lemma wf_env_cons' : forall x (T : typ) (G : env),
    x `notin` fv T `union` fv G -> fv T [<=] dom G -> wf_env G -> lc T ->
    wf_env (x ~ T ++ G).
Proof. intros. constructor; assumption. Qed.

Definition Sub (G G' : env) : Prop :=
  forall x (T : typ), binds x T G -> binds x T G'.

Lemma Sub_refl : forall G, Sub G G.
Proof. unfold Sub; auto. Qed.

Lemma Sub_trans : forall G1 G2 G3, Sub G1 G2 -> Sub G2 G3 -> Sub G1 G3.
Proof. unfold Sub; auto. Qed.

Lemma Sub_cons : forall x (T : typ) G G', Sub G G' -> Sub (x ~ T ++ G) (x ~ T ++ G').
Proof.
  unfold Sub, binds; simpl. intros x T G G' H y U [Hb | Hb].
  - left; assumption.
  - right. apply H. assumption.
Qed.

Lemma Sub_tail : forall (A : env) x (T : typ) (G : env), Sub G (A ++ x ~ T ++ G).
Proof.
  unfold Sub. intros. apply binds_app_r. apply binds_app_r. assumption.
Qed.

Lemma Sub_dom : forall G G' : env, Sub G G' -> dom G [<=] dom G'.
Proof.
  intros G G' H y Hy. apply binds_In_inv in Hy. destruct Hy as [a Hb].
  apply binds_In with (a := a). apply H. assumption.
Qed.

Lemma wf_binds_split : forall (G : env) x (T : typ), wf_env G -> binds x T G ->
    exists A B, G = A ++ x ~ T ++ B /\ wf_env B /\ fv T [<=] dom B /\ lc T.
Proof.
  intros G x T W Hb.
  destruct (binds_split _ _ _ _ Hb) as [B [A E]].
  exists A, B. subst. split; [reflexivity|].
  apply wf_env_tail in W. inversion W; subst. repeat split; assumption.
Qed.

Lemma binds_Sub_wf : forall (G G' : env) x (T : typ),
    Sub G G' -> wf_env G' -> x `in` dom G -> binds x T G' -> binds x T G.
Proof.
  intros G G' x T HS W Hd Hb.
  apply binds_In_inv in Hd. destruct Hd as [T0 H0].
  pose proof (HS _ _ H0) as H1.
  pose proof (wf_env_uniq W) as Hu.
  assert (T0 = T) as ->.
  { eapply binds_unique; eassumption. }
  assumption.
Qed.

Lemma fv_values_binds : forall (G : env) y,
    y `in` fv_values fv G -> exists x (T : typ), binds x T G /\ y `in` fv T.
Proof.
  induction G as [|[x T] G IH]; intros y H; simpl in H.
  - fsetdec.
  - apply AtomSetImpl.union_1 in H. destruct H as [H | H].
    + destruct (IH _ H) as (x0 & T0 & Hb & Hy). exists x0, T0. split; [right; assumption | assumption].
    + exists x, T. split; [left; reflexivity | assumption].
Qed.

Lemma Sub_fv : forall G G' : env, Sub G G' -> fv G [<=] fv G'.
Proof.
  intros G G' H y Hy. rewrite fv_env_def in Hy.
  apply AtomSetImpl.union_1 in Hy. destruct Hy as [Hy | Hy].
  - apply dom_fv_env. apply (Sub_dom H). assumption.
  - destruct (fv_values_binds _ Hy) as (x & T & Hb & Hy2).
    pose proof (binds_fv _ _ _ (H _ _ Hb)) as Hf. apply Hf. assumption.
Qed.

(** ---------- stareat: monotonicity, fv facts ---------- *)

Lemma stareat_mono : forall L G1 S U G2, stareat L G1 S U G2 ->
    forall L', L' [<=] L -> stareat L' G1 S U G2.
Proof.
  induction 1; intros L' HL.
  - constructor.
  - constructor.
  - constructor.
  - econstructor; eauto.
  - econstructor; eauto.
  - eapply sa_all with (x := x).
    + fsetdec.
    + apply IHstareat1. assumption.
    + apply IHstareat2. fsetdec.
  - constructor; auto.
Qed.

Lemma revealing_fv : forall G T G' V, G ⊢ T ⤊ G' ⊢! V ->
    fv G' [<=] fv G /\ fv V [<=] fv G `union` fv T.
Proof.
  induction 1.
  - split; fsetdec.
  - rewrite fv_env_nil, fv_top. split; fsetdec.
  - rewrite fv_env_app, fv_env_cons, fv_env_nil, fv_bot. split; fsetdec.
  - rewrite fv_env_app, fv_env_cons.
    destruct IHrevealing1 as [H1 H2]. destruct IHrevealing2 as [H3 H4].
    rewrite fv_bnd in H2. split; fsetdec.
Qed.

Lemma upcast_fv : forall G x G' V, G ⊢ x ↗ G' ⊢! V -> fv G' [<=] fv G /\ fv V [<=] fv G.
Proof.
  intros G x G' V H. inversion H; subst.
  - rewrite fv_env_nil, fv_top. split; fsetdec.
  - rewrite fv_env_nil, fv_bot. split; fsetdec.
  - apply revealing_fv in H0. destruct H0 as [H1 H2].
    rewrite fv_env_app, fv_env_cons. rewrite fv_bnd in H2. split; fsetdec.
Qed.

Lemma downcast_fv : forall G x G' V, G ⊢ x ↘ G' ⊢! V -> fv G' [<=] fv G /\ fv V [<=] fv G.
Proof.
  intros G x G' V H. inversion H; subst.
  - rewrite fv_env_nil, fv_bot. split; fsetdec.
  - rewrite fv_env_nil, fv_top. split; fsetdec.
  - apply revealing_fv in H0. destruct H0 as [H1 H2].
    rewrite fv_env_app, fv_env_cons. rewrite fv_bnd in H2. split; fsetdec.
Qed.

Lemma revealing_top_inv : forall G G' V, G ⊢ typ_top ⤊ G' ⊢! V -> V = typ_top.
Proof. intros. inversion H; subst; reflexivity. Qed.

(** ---------- kernel lemmas about revealing ---------- *)

Lemma Ins_mid : forall (A : env) x (T : typ) (Q : env), Ins Q (A ++ x ~ T ++ Q).
Proof.
  intros. exists nil, (A ++ x ~ T), Q. split; [reflexivity | rewrite <- app_assoc; reflexivity].
Qed.

Lemma kernel_sel2_step : forall Lc (A : env) x (T : typ) (Q : env) V Gx,
    subtysk Lc Q T (typ_bnd typ_bot V) Gx ->
    fv (A ++ x ~ T ++ Q) [<=] Lc -> fv Gx [<=] Lc -> fv V [<=] Lc ->
    subtysk Lc (A ++ x ~ T ++ Q) (typ_sel (avar_f x)) V Gx.
Proof.
  intros Lc A x T Q V Gx H F1 F2 F3.
  rewrite fv_env_app, fv_env_cons in F1.
  eapply ssk_sel2.
  - apply binds_app_r. left. reflexivity.
  - eapply subtysk_weaken.
    + exact H.
    + apply Ins_mid.
    + apply Ins_refl.
    + rewrite fv_env_app, fv_env_cons. assumption.
    + assumption.
    + fsetdec.
    + rewrite fv_bnd, fv_bot. fsetdec.
Qed.

Lemma kernel_sel1_step : forall Lc (A : env) x (T : typ) (Q : env) S Gx,
    subtysk Lc Q T (typ_bnd S typ_top) Gx ->
    fv (A ++ x ~ T ++ Q) [<=] Lc -> fv Gx [<=] Lc -> fv S [<=] Lc ->
    subtysk Lc Gx S (typ_sel (avar_f x)) (A ++ x ~ T ++ Q).
Proof.
  intros Lc A x T Q S Gx H F1 F2 F3.
  rewrite fv_env_app, fv_env_cons in F1.
  eapply ssk_sel1.
  - apply binds_app_r. left. reflexivity.
  - eapply subtysk_weaken.
    + exact H.
    + apply Ins_mid.
    + apply Ins_refl.
    + rewrite fv_env_app, fv_env_cons. assumption.
    + assumption.
    + fsetdec.
    + rewrite fv_bnd, fv_top. fsetdec.
Qed.

(* C' *)
Lemma rev_bnd_kernel : forall G T G' W, G ⊢ T ⤊ G' ⊢! W ->
    forall L0 U, W = typ_bnd L0 U ->
    forall Lc G1 V, subtysk Lc G' U V G1 ->
    fv G [<=] Lc -> fv G1 [<=] Lc -> fv V [<=] Lc ->
    subtysk Lc G T (typ_bnd typ_bot V) G1.
Proof.
  intros G T G' W H. induction H; intros L0 U0 E Lc Gt V Hs F1 F2 F3.
  - subst. constructor.
    + constructor.
    + assumption.
  - discriminate.
  - discriminate.
  - pose proof (revealing_fv H) as R1. pose proof (revealing_fv H0) as R2.
    rewrite fv_env_app, fv_env_cons in F1. rewrite fv_bnd in R1.
    destruct R1 as [R1a R1b]. destruct R2 as [R2a R2b].
    apply kernel_sel2_step.
    + eapply IHrevealing1; [reflexivity | | fsetdec | assumption | ].
      * eapply IHrevealing2; [exact E | exact Hs | fsetdec | assumption | assumption].
      * rewrite fv_bnd, fv_bot. fsetdec.
    + rewrite fv_env_app, fv_env_cons. assumption.
    + assumption.
    + rewrite fv_bnd, fv_bot. fsetdec.
Qed.

(* C *)
Lemma rev_bnd_kernel2 : forall G T G' W, G ⊢ T ⤊ G' ⊢! W ->
    forall L0 U, W = typ_bnd L0 U ->
    forall Lc G1 P, subtysk Lc G1 P L0 G' ->
    fv G [<=] Lc -> fv G1 [<=] Lc -> fv P [<=] Lc ->
    subtysk Lc G T (typ_bnd P typ_top) G1.
Proof.
  intros G T G' W H.
  induction H as [G T Hns | G T | G1 G2 T G1' x Hr IH
                 | G1 G2 T G1' G1'' x L1 U1 U' Hr1 IH1 Hr2 IH2];
    intros L0 U0 E Lc Gt P Hs F1 F2 F3.
  - subst. constructor.
    + assumption.
    + constructor.
  - discriminate.
  - discriminate.
  - pose proof (revealing_fv Hr1) as R1. pose proof (revealing_fv Hr2) as R2.
    rewrite fv_env_app, fv_env_cons in F1. rewrite fv_bnd in R1.
    destruct R1 as [R1a R1b]. destruct R2 as [R2a R2b].
    apply kernel_sel2_step.
    + eapply rev_bnd_kernel; [exact Hr1 | reflexivity | | fsetdec | assumption | ].
      * eapply IH2; [exact E | exact Hs | fsetdec | assumption | assumption].
      * rewrite fv_bnd, fv_top. fsetdec.
    + rewrite fv_env_app, fv_env_cons. assumption.
    + assumption.
    + rewrite fv_bnd, fv_top. fsetdec.
Qed.

(* C'' *)
Lemma rev_bot_kernel : forall G T G' W, G ⊢ T ⤊ G' ⊢! W -> W = typ_bot ->
    forall Lc Gx V, fv G [<=] Lc -> fv Gx [<=] Lc -> fv V [<=] Lc ->
    subtysk Lc G T V Gx.
Proof.
  intros G T G' W H.
  induction H as [G T Hns | G T | G1 G2 T G1' x Hr IH
                 | G1 G2 T G1' G1'' x L1 U1 U' Hr1 IH1 Hr2 IH2];
    intros E Lc Gx V F1 F2 F3.
  - subst. constructor.
  - discriminate.
  - pose proof (revealing_fv Hr) as R1.
    rewrite fv_env_app, fv_env_cons in F1.
    apply kernel_sel2_step.
    + apply IH; [reflexivity | fsetdec | assumption | ].
      rewrite fv_bnd, fv_bot. fsetdec.
    + rewrite fv_env_app, fv_env_cons. assumption.
    + assumption.
    + assumption.
  - subst U'.
    pose proof (revealing_fv Hr1) as R1. pose proof (revealing_fv Hr2) as R2.
    rewrite fv_env_app, fv_env_cons in F1. rewrite fv_bnd in R1.
    destruct R1 as [R1a R1b]. destruct R2 as [R2a R2b].
    apply kernel_sel2_step.
    + eapply rev_bnd_kernel; [exact Hr1 | reflexivity | | fsetdec | assumption | ].
      * apply IH2; [reflexivity | fsetdec | assumption | assumption].
      * assumption.
    + rewrite fv_env_app, fv_env_cons. assumption.
    + assumption.
    + assumption.
Qed.

(* D *)
Lemma stareat_top_kernel : forall L Gt T V G2, stareat L Gt T V G2 -> T = typ_top ->
    forall G1 S, fv G1 [<=] L -> fv G2 [<=] L -> fv S [<=] L -> fv V [<=] L ->
    subtysk L G1 S V G2.
Proof.
  intros L Gt T V G2 H.
  induction H as [L G1 T G2 | L G1 T G2 | L G1 x G2
                 | L G1 x G2 T U G1' Hu H IH | L G1 x G2 T U G2' Hd H IH
                 | L G1 T1 U1 G2 T2 U2 x Hx H1 IH1 H2 IH2
                 | L G1 S1 U1 S2 U2 G2 H1 IH1 H2 IH2];
    intros E Ga S F1 F2 F3 F4; try discriminate.
  - constructor.
  - inversion Hd; subst.
    + inversion H.
    + pose proof (@rev_bot_kernel _ _ _ _ H0 eq_refl L Ga (typ_bnd S typ_top)) as K.
      rewrite fv_env_app, fv_env_cons in F2.
      apply kernel_sel1_step.
      * apply K; try assumption; try fsetdec.
        rewrite fv_bnd, fv_top. fsetdec.
      * rewrite fv_env_app, fv_env_cons. assumption.
      * assumption.
      * assumption.
    + rewrite fv_env_app, fv_env_cons in F2.
      pose proof (revealing_fv H0) as R. rewrite fv_bnd in R. destruct R as [R1 R2].
      apply kernel_sel1_step.
      * eapply rev_bnd_kernel2; [exact H0 | reflexivity | | fsetdec | assumption | assumption].
        apply IH; try assumption; try fsetdec.
      * rewrite fv_env_app, fv_env_cons. assumption.
      * assumption.
      * assumption.
Qed.

(* E *)
Lemma stareat_bot_rev : forall L G T V G2, stareat L G T V G2 -> V = typ_bot ->
    exists Gx, G ⊢ T ⤊ Gx ⊢! typ_bot.
Proof.
  intros L G T V G2 H.
  induction H as [L G1 T G2 | L G1 T G2 | L G1 x G2
                 | L G1 x G2 T U G1' Hu H IH | L G1 x G2 T U G2' Hd H IH
                 | L G1 T1 U1 G2 T2 U2 x Hx H1 IH1 H2 IH2
                 | L G1 S1 U1 S2 U2 G2 H1 IH1 H2 IH2];
    intros E; try discriminate.
  - exists G1. constructor. intro Hs. exact Hs.
  - destruct (IH E) as [Gx Hr].
    inversion Hu; subst.
    + apply revealing_top_inv in Hr. discriminate.
    + exists nil. econstructor. eassumption.
    + exists Gx. econstructor; eassumption.
Qed.

(* A *)
Lemma stareat_bnd_bot_rev : forall L G T V G2, stareat L G T V G2 ->
    forall U, V = typ_bnd typ_bot U ->
    (exists Gx L0 U0, (G ⊢ T ⤊ Gx ⊢! typ_bnd L0 U0) /\ stareat L Gx U0 U G2) \/
    (exists Gx, G ⊢ T ⤊ Gx ⊢! typ_bot).
Proof.
  intros L G T V G2 H.
  induction H as [L G1 T G2 | L G1 T G2 | L G1 x G2
                 | L G1 x G2 T U G1' Hu H IH | L G1 x G2 T U G2' Hd H IH
                 | L G1 T1 U1 G2 T2 U2 x Hx H1 IH1 H2 IH2
                 | L G1 S1 U1 S2 U2 G2 H1 IH1 H2 IH2];
    intros U0 E; try discriminate.
  - right. exists G1. constructor. intro Hs. exact Hs.
  - destruct (IH U0 E) as [(Gx & L0 & U1 & Hr & Hs) | (Gx & Hr)].
    + inversion Hu; subst.
      * apply revealing_top_inv in Hr. discriminate.
      * inversion Hr.  (* placeholder *)
      * left. exists Gx, L0, U1. split; [econstructor; eassumption | assumption].
    + inversion Hu; subst.
      * apply revealing_top_inv in Hr. discriminate.
      * right. exists nil. econstructor. eassumption.
      * right. exists Gx. econstructor; eassumption.
  - inversion E; subst. left. exists G1, S1, U1. split.
    + constructor. intro Hs. exact Hs.
    + assumption.
Qed.

(* B *)
Lemma stareat_bnd_top_rev : forall L G T V G1, stareat L G T V G1 ->
    forall S, V = typ_bnd S typ_top ->
    (exists Gx L0 U0, (G ⊢ T ⤊ Gx ⊢! typ_bnd L0 U0) /\ stareat L G1 S L0 Gx) \/
    (exists Gx, G ⊢ T ⤊ Gx ⊢! typ_bot).
Proof.
  intros L G T V G2 H.
  induction H as [L G1 T G2 | L G1 T G2 | L G1 x G2
                 | L G1 x G2 T U G1' Hu H IH | L G1 x G2 T U G2' Hd H IH
                 | L G1 T1 U1 G2 T2 U2 x Hx H1 IH1 H2 IH2
                 | L G1 S1 U1 S2 U2 G2 H1 IH1 H2 IH2];
    intros U0 E; try discriminate.
  - right. exists G1. constructor. intro Hs. exact Hs.
  - destruct (IH U0 E) as [(Gx & L0 & U1 & Hr & Hs) | (Gx & Hr)].
    + inversion Hu; subst.
      * apply revealing_top_inv in Hr. discriminate.
      * inversion Hr.
      * left. exists Gx, L0, U1. split; [econstructor; eassumption | assumption].
    + inversion Hu; subst.
      * apply revealing_top_inv in Hr. discriminate.
      * right. exists nil. econstructor. eassumption.
      * right. exists Gx. econstructor; eassumption.
  - inversion E; subst. left. exists G1, S1, U1. split.
    + constructor. intro Hs. exact Hs.
    + assumption.
Qed.

Lemma kernel_to_stareat : forall L G1' S U G2', subtysk L G1' S U G2' ->
    forall G1 G2, Sub G1 G1' -> Sub G2 G2' ->
    wf_env G1 -> wf_env G2 -> wf_env G1' -> wf_env G2' ->
    fv S [<=] dom G1 -> lc S -> fv U [<=] dom G2 -> lc U ->
    stareat L G1 S U G2.
Proof.
  induction 1; intros G1'' G2'' S1 S2 W1 W2 W1' W2' FS LS FU LU.
  - constructor.
  - constructor.
  - constructor.
  - rewrite fv_bnd in FS, FU.
    apply lc_bnd_inv in LS. apply lc_bnd_inv in LU.
    destruct LS, LU.
    constructor.
    + apply IHsubtysk1; try assumption; fsetdec.
    + apply IHsubtysk2; try assumption; fsetdec.
  - rewrite fv_all in FS, FU.
    apply lc_all_inv in LS. apply lc_all_inv in LU.
    destruct LS as [LT1 LU1], LU as [LT2 LU2].
    pose proof (Sub_dom S1) as D1. pose proof (Sub_dom S2) as D2.
    pose proof (Sub_fv S1) as V1. pose proof (Sub_fv S2) as V2.
    eapply sa_all with (x := x).
    + fsetdec.
    + apply IHsubtysk1; try assumption; fsetdec.
    + eapply stareat_mono.
      * refine (IHsubtysk2 (x ~ T1 ++ G1'') (x ~ T2 ++ G2'') _ _ _ _ _ _ _ _ _ _).
        -- apply Sub_cons. assumption.
        -- apply Sub_cons. assumption.
        -- apply wf_env_cons'; try assumption; fsetdec.
        -- apply wf_env_cons'; try assumption; fsetdec.
        -- apply wf_env_cons'; try assumption; fsetdec.
        -- apply wf_env_cons'; try assumption; fsetdec.
        -- rewrite dom_cons. pose proof (fv_open U1 x). fsetdec.
        -- apply lc_open. assumption.
        -- rewrite dom_cons. pose proof (fv_open U2 x). fsetdec.
        -- apply lc_open. assumption.
      * fsetdec.
  - (* sel1 *)
    rewrite fv_self in FU.
    assert (Hb : binds x T G2'').
    { eapply binds_Sub_wf; try eassumption. apply FU. fsetdec. }
    destruct (wf_binds_split _ _ W2 Hb) as (A & B & E & WB & FT & LT).
    subst G2''.
    assert (HSB : Sub B G2).
    { eapply Sub_trans; [apply Sub_tail | exact S2]. }
    assert (Hs : stareat L B T (typ_bnd S typ_top) G1'').
    { apply IHsubtysk; try assumption.
      - rewrite fv_bnd, fv_top. fsetdec.
      - constructor; [assumption | constructor]. }
    destruct (stareat_bnd_top_rev Hs eq_refl) as [(Gx & L0 & U0 & Hr & Hs2) | (Gx & Hr)].
    + eapply sa_sel_right.
      * eapply dc_bnd. exact Hr.
      * assumption.
    + eapply sa_sel_right.
      * eapply dc_top. exact Hr.
      * constructor.
  - (* sel2 *)
    rewrite fv_self in FS.
    assert (Hb : binds x T G1'').
    { eapply binds_Sub_wf; try eassumption. apply FS. fsetdec. }
    destruct (wf_binds_split _ _ W1 Hb) as (A & B & E & WB & FT & LT).
    subst G1''.
    assert (HSB : Sub B G1).
    { eapply Sub_trans; [apply Sub_tail | exact S1]. }
    assert (Hs : stareat L B T (typ_bnd typ_bot U) G2'').
    { apply IHsubtysk; try assumption.
      - rewrite fv_bnd, fv_bot. fsetdec.
      - constructor; [constructor | assumption]. }
    destruct (stareat_bnd_bot_rev Hs eq_refl) as [(Gx & L0 & U0 & Hr & Hs2) | (Gx & Hr)].
    + eapply sa_sel_left.
      * eapply uc_bnd. exact Hr.
      * assumption.
    + eapply sa_sel_left.
      * eapply uc_bot. exact Hr.
      * constructor.
Qed.

Lemma stareat_to_kernel : forall L G1 S U G2, stareat L G1 S U G2 ->
    fv G1 [<=] L -> fv G2 [<=] L -> fv S [<=] L -> fv U [<=] L ->
    subtysk L G1 S U G2.
Proof.
  intros L G1 S U G2 H.
  induction H as [L G1 T G2 | L G1 T G2 | L G1 x G2
                 | L G1 x G2 T U G1' Hu H IH | L G1 x G2 T U G2' Hd H IH
                 | L G1 T1 U1 G2 T2 U2 x Hx H1 IH1 H2 IH2
                 | L G1 S1 U1 S2 U2 G2 H1 IH1 H2 IH2];
    intros F1 F2 F3 F4.
  - constructor.
  - constructor.
  - constructor.
  - pose proof (upcast_fv Hu) as [R1 R2].
    inversion Hu; subst.
    + eapply stareat_top_kernel; [exact H | reflexivity | assumption | assumption | assumption | assumption].
    + rewrite fv_env_app, fv_env_cons in F1.
      apply kernel_sel2_step.
      * eapply (@rev_bot_kernel _ _ _ _ H0 eq_refl L G2 (typ_bnd typ_bot U)); try assumption; try fsetdec.
        rewrite fv_bnd, fv_bot. fsetdec.
      * rewrite fv_env_app, fv_env_cons. assumption.
      * assumption.
      * assumption.
    + pose proof (revealing_fv H0) as R. rewrite fv_bnd in R. destruct R as [R3 R4].
      rewrite fv_env_app, fv_env_cons in F1.
      rewrite fv_env_app, fv_env_cons in R1, R2.
      apply kernel_sel2_step.
      * eapply (@rev_bnd_kernel _ _ _ _ H0 _ _ eq_refl L G2 U); try assumption; try fsetdec.
        apply IH; try assumption; try fsetdec.
      * rewrite fv_env_app, fv_env_cons. assumption.
      * assumption.
      * assumption.
  - pose proof (downcast_fv Hd) as [R1 R2].
    inversion Hd; subst.
    + pose proof (stareat_bot_rev H eq_refl) as [Gx Hr].
      eapply (@rev_bot_kernel _ _ _ _ Hr eq_refl L G2 (typ_sel x)); assumption.
    + rewrite fv_env_app, fv_env_cons in F2.
      apply kernel_sel1_step.
      * eapply (@rev_bot_kernel _ _ _ _ H0 eq_refl L G1 (typ_bnd T typ_top)); try assumption; try fsetdec.
        rewrite fv_bnd, fv_top. fsetdec.
      * rewrite fv_env_app, fv_env_cons. assumption.
      * assumption.
      * assumption.
    + pose proof (revealing_fv H0) as R. rewrite fv_bnd in R. destruct R as [R3 R4].
      rewrite fv_env_app, fv_env_cons in F2.
      rewrite fv_env_app, fv_env_cons in R1, R2.
      apply kernel_sel1_step.
      * eapply (@rev_bnd_kernel2 _ _ _ _ H0 _ _ eq_refl L G1 T); try assumption; try fsetdec.
        apply IH; try assumption; try fsetdec.
      * rewrite fv_env_app, fv_env_cons. assumption.
      * assumption.
      * assumption.
  - rewrite fv_all in F3, F4.
    eapply ssk_all with (x := x).
    + assumption.
    + apply IH1; try assumption; fsetdec.
    + eapply subtysk_mono.
      * apply IH2.
        -- rewrite fv_env_cons. fsetdec.
        -- rewrite fv_env_cons. fsetdec.
        -- pose proof (fv_open U1 x). fsetdec.
        -- pose proof (fv_open U2 x). fsetdec.
      * fsetdec.
  - rewrite fv_bnd in F3, F4.
    constructor.
    + apply IH1; try assumption; fsetdec.
    + apply IH2; try assumption; fsetdec.
Qed.

Theorem subtysk_equiv_stareat : forall L G1 S U G2,
    wf_env G1 -> wf_env G2 ->
    fv S [<=] dom G1 -> lc S ->
    fv U [<=] dom G2 -> lc U ->
    [ L `union` fv G1 `union` fv G2 `union` fv S `union` fv U ]
      G1 ⊢k S <⦂ U k⊣ G2 <->
    [ L `union` fv G1 `union` fv G2 `union` fv S `union` fv U ]
      G1 >> S <⦂ U << G2.
Proof.
  intros L G1 S U G2 W1 W2 FS LS FU LU. split.
  - intro H. eapply kernel_to_stareat; try eassumption; apply Sub_refl.
  - intro H. apply stareat_to_kernel; try assumption; fsetdec.
Qed.
