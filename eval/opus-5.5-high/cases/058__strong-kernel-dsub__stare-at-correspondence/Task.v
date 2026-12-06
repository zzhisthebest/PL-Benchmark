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


(** * Helper lemmas *)

From Stdlib Require Import Lia.

Lemma fv_env_iff : forall (G : env) y,
    y `in` fv G <-> exists x T, In (x, T) G /\ (y = x \/ y `in` fv T).
Proof.
  induction G as [| [x T] G IH]; intros y; simpl in *.
  - split; intro H. fsetdec. destruct H as [? [? [[] _]]].
  - specialize (IH y). split; intro H.
    + assert (H' : y = x \/ y `in` fv T \/ y `in` dom G `union` fv_values fv_typ G)
        by (simpl in H; fsetdec).
      destruct H' as [-> | [H' | H']].
      * exists x, T. auto.
      * exists x, T. auto.
      * destruct (proj1 IH H') as [x' [T' [Hin Hy]]]. exists x', T'. auto.
    + destruct H as [x' [T' [[Heq | Hin] Hy]]].
      * inversion Heq; subst. destruct Hy as [-> | Hy]; simpl in *; fsetdec.
      * assert (y `in` dom G `union` fv_values fv_typ G)
          by (apply IH; eauto).
        simpl in *; fsetdec.
Qed.

Lemma fv_incl : forall (G G' : env), incl G G' -> fv G [<=] fv G'.
Proof.
  intros G G' Hi y Hy. apply fv_env_iff in Hy. apply fv_env_iff.
  destruct Hy as [x [T [Hin Hy]]]. exists x, T. auto.
Qed.

Lemma fv_cons : forall x T (G : env),
    fv (x ~ T ++ G) [=] singleton x `union` fv T `union` fv G.
Proof.
  intros. simpl. fsetdec.
Qed.

Lemma dom_fv : forall (G : env), dom G [<=] fv G.
Proof. intros. simpl. fsetdec. Qed.

Lemma binds_fv : forall x T (G : env), binds x T G -> fv T [<=] fv G.
Proof.
  intros x T G Hb y Hy. apply fv_env_iff. exists x, T. auto.
Qed.

Lemma incl_app_r : forall (P G : env), incl G (P ++ G).
Proof. intros P G p Hp. apply in_or_app. auto. Qed.

Lemma incl_mid : forall (P G : env) x T, incl G (P ++ x ~ T ++ G).
Proof. intros P G x T p Hp. apply in_or_app. right. simpl. auto. Qed.

Lemma binds_mid : forall (P G : env) x T, binds x T (P ++ x ~ T ++ G).
Proof. intros. unfold binds. apply in_or_app. right. simpl. auto. Qed.

Lemma fv_avar_open : forall k x a,
    fv_avar (open_rec_avar k x a) [<=] singleton x `union` fv_avar a.
Proof.
  intros k x [i | y]; simpl.
  - destruct (k == i); simpl; fsetdec.
  - fsetdec.
Qed.

Lemma fv_open_rec : forall T k x,
    fv (open_rec k x T) [<=] singleton x `union` fv T.
Proof.
  induction T; intros k x; simpl in *; try fsetdec.
  - apply fv_avar_open.
  - specialize (IHT1 k x). specialize (IHT2 (S k) x). fsetdec.
  - specialize (IHT1 k x). specialize (IHT2 k x). fsetdec.
Qed.

Lemma lc_open_rec : forall T n x,
    lc_at (S n) T -> lc_at n (open_rec n x T).
Proof.
  induction T; intros n x H; simpl in *; inversion H; subst; constructor; auto.
  inversion H2; subst; simpl.
  - destruct (n == n0); constructor. lia.
  - constructor.
Qed.

Lemma wf_uniq : forall G, wf_env G -> uniq G.
Proof.
  induction 1; constructor; auto.
  pose proof (dom_fv G). fsetdec.
Qed.

Lemma wf_inv_cons : forall x T G, wf_env ((x, T) :: G) ->
    x `notin` fv T `union` fv G /\ fv T [<=] dom G /\ wf_env G /\ lc T.
Proof.
  intros x T G H. inversion H; subst. auto.
Qed.

Lemma wf_split : forall P x T G, wf_env (P ++ x ~ T ++ G) ->
    wf_env G /\ fv T [<=] dom G /\ lc T.
Proof.
  induction P as [| [y U] P IH]; intros x T G H; simpl in *.
  - apply wf_inv_cons in H. tauto.
  - apply wf_inv_cons in H. destruct H as [_ [_ [H _]]]. eapply IH. exact H.
Qed.

Lemma wf_binds_split : forall G x T, wf_env G -> binds x T G ->
    exists P G0, G = P ++ x ~ T ++ G0.
Proof.
  intros G x T _ Hb. apply in_split in Hb. destruct Hb as [P [G0 ->]].
  exists P, G0. reflexivity.
Qed.

(** ** Monotonicity in the freshness set *)

Lemma ssk_mono : forall L G1 S U G2, [ L ] G1 ⊢k S <⦂ U k⊣ G2 ->
    forall L', L' [<=] L -> [ L' ] G1 ⊢k S <⦂ U k⊣ G2.
Proof.
  induction 1; intros L' Hsub; try solve [econstructor; eauto].
  eapply ssk_all with (x := x); eauto.
  - fsetdec.
  - apply IHsubtysk2. fsetdec.
Qed.

Lemma stareat_mono : forall L G1 S U G2, [ L ] G1 >> S <⦂ U << G2 ->
    forall L', L' [<=] L -> [ L' ] G1 >> S <⦂ U << G2.
Proof.
  induction 1; intros L' Hsub; try solve [econstructor; eauto].
  eapply sa_all with (x := x); eauto.
  - fsetdec.
  - apply IHstareat2. fsetdec.
Qed.

(** ** Facts about revealing, upcast and downcast *)

Lemma reveal_incl : forall G T G' T', G ⊢ T ⤊ G' ⊢! T' -> incl G' G.
Proof.
  induction 1.
  - intros p Hp; exact Hp.
  - intros p [].
  - intros p [].
  - intros p Hp. apply incl_mid. apply IHrevealing1. apply IHrevealing2. exact Hp.
Qed.

Lemma reveal_fv : forall G T G' T', G ⊢ T ⤊ G' ⊢! T' ->
    fv T' [<=] fv T `union` fv G.
Proof.
  induction 1; simpl in *.
  - fsetdec.
  - fsetdec.
  - fsetdec.
  - pose proof (fv_incl (reveal_incl H)) as I1.
    pose proof (fv_incl (incl_mid G2 G1 x T)) as I2.
    pose proof (binds_fv _ _ _ (binds_mid G2 G1 x T)) as I3.
    simpl in *. fsetdec.
Qed.

Lemma upcast_incl : forall G x G' T, G ⊢ x ↗ G' ⊢! T -> incl G' G.
Proof.
  destruct 1.
  - intros p [].
  - intros p [].
  - intros p Hp. apply incl_mid. eapply reveal_incl; eauto.
Qed.

Lemma upcast_fv : forall G x G' T, G ⊢ x ↗ G' ⊢! T -> fv T [<=] fv G.
Proof.
  destruct 1; simpl.
  - fsetdec.
  - fsetdec.
  - pose proof (reveal_fv H) as I0.
    pose proof (fv_incl (incl_mid G2 G1 x T)) as I2.
    pose proof (binds_fv _ _ _ (binds_mid G2 G1 x T)) as I3.
    simpl in *. fsetdec.
Qed.

Lemma downcast_incl : forall G x G' T, G ⊢ x ↘ G' ⊢! T -> incl G' G.
Proof.
  destruct 1.
  - intros p [].
  - intros p [].
  - intros p Hp. apply incl_mid. eapply reveal_incl; eauto.
Qed.

Lemma downcast_fv : forall G x G' T, G ⊢ x ↘ G' ⊢! T -> fv T [<=] fv G.
Proof.
  destruct 1; simpl.
  - fsetdec.
  - fsetdec.
  - pose proof (reveal_fv H) as I0.
    pose proof (fv_incl (incl_mid G2 G1 x T)) as I2.
    pose proof (binds_fv _ _ _ (binds_mid G2 G1 x T)) as I3.
    simpl in *. fsetdec.
Qed.

(** ** Top on the left and bottom on the right *)

Fixpoint nest (n : nat) (T : typ) : typ :=
  match n with
  | O => T
  | S n => typ_bnd typ_bot (nest n T)
  end.

Lemma top_left_gen : forall L G1 S U G2, [ L ] G1 ⊢k S <⦂ U k⊣ G2 ->
    (S = typ_top -> forall T G1', [ L ] G1' ⊢k T <⦂ U k⊣ G2) /\
    (forall n, U = nest n (typ_bnd typ_top typ_top) ->
          forall T G2', [ L ] G1 ⊢k S <⦂ nest n (typ_bnd T typ_top) k⊣ G2').
Proof.
  induction 1; (split; [intros Heq T' G' | intros n Heq T' G']);
    try discriminate; try (destruct n; simpl in Heq; discriminate).
  - apply ssk_top.
  - apply ssk_bot.
  - destruct n as [| n]; simpl in *; inversion Heq; subst.
    + apply ssk_bnd.
      * eapply (proj1 IHsubtysk1); reflexivity.
      * apply ssk_top.
    + apply ssk_bnd.
      * apply ssk_bot.
      * eapply (proj2 IHsubtysk2); reflexivity.
  - subst. eapply ssk_sel1; eauto.
    eapply (proj2 IHsubtysk 0); reflexivity.
  - subst. eapply ssk_sel2; eauto.
    eapply (proj2 IHsubtysk (Datatypes.S n)); reflexivity.
Qed.

Lemma top_left : forall L G1 U G2, [ L ] G1 ⊢k typ_top <⦂ U k⊣ G2 ->
    forall T G1', [ L ] G1' ⊢k T <⦂ U k⊣ G2.
Proof. intros. eapply (proj1 (top_left_gen H)); eauto. Qed.

Lemma bot_right_gen : forall L G1 S U G2, [ L ] G1 ⊢k S <⦂ U k⊣ G2 ->
    (U = typ_bot -> forall T G2', [ L ] G1 ⊢k S <⦂ T k⊣ G2') /\
    (forall n, U = nest (Datatypes.S n) typ_bot ->
          forall T G2', [ L ] G1 ⊢k S <⦂ nest (Datatypes.S n) T k⊣ G2').
Proof.
  induction 1; (split; [intros Heq T' G' | intros n Heq T' G']);
    try discriminate; try (simpl in Heq; discriminate).
  - apply ssk_bot.
  - apply ssk_bot.
  - simpl in *; inversion Heq; subst.
    apply ssk_bnd.
    + apply ssk_bot.
    + destruct n as [| n]; simpl in *.
      * eapply (proj1 IHsubtysk2); reflexivity.
      * eapply (proj2 IHsubtysk2 n); reflexivity.
  - subst. eapply ssk_sel2; eauto.
    eapply (proj2 IHsubtysk 0); reflexivity.
  - subst. eapply ssk_sel2; eauto.
    eapply (proj2 IHsubtysk (Datatypes.S n)); reflexivity.
Qed.

Lemma bot_right : forall L G1 S G2, [ L ] G1 ⊢k S <⦂ typ_bot k⊣ G2 ->
    forall T G2', [ L ] G1 ⊢k S <⦂ T k⊣ G2'.
Proof. intros. eapply (proj1 (bot_right_gen H)); eauto. Qed.

(** ** Soundness *)

Lemma reveal_sound : forall G T G' T', G ⊢ T ⤊ G' ⊢! T' ->
    forall L Gb V G2, incl G Gb ->
    [ L ] Gb ⊢k T' <⦂ V k⊣ G2 -> [ L ] Gb ⊢k T <⦂ V k⊣ G2.
Proof.
  induction 1; intros Lx Gb V G3 Hi D.
  - exact D.
  - eapply top_left; eauto.
  - eapply ssk_sel2.
    + apply Hi. apply binds_mid.
    + eapply IHrevealing.
      * intros p Hp. apply Hi. apply incl_mid. exact Hp.
      * apply ssk_bot.
  - eapply ssk_sel2.
    + apply Hi. apply binds_mid.
    + eapply IHrevealing1.
      * intros p Hp. apply Hi. apply incl_mid. exact Hp.
      * apply ssk_bnd.
        -- apply ssk_bot.
        -- eapply IHrevealing2; eauto.
           intros p Hp. apply Hi. apply incl_mid. eapply reveal_incl; eauto.
Qed.

Lemma upcast_sound : forall G x G' T, G ⊢ x ↗ G' ⊢! T ->
    forall L Gb U G2, incl G Gb ->
    [ L ] Gb ⊢k T <⦂ U k⊣ G2 -> [ L ] Gb ⊢k typ_sel x <⦂ U k⊣ G2.
Proof.
  destruct 1; intros Lx Gb V G3 Hi D.
  - eapply top_left; eauto.
  - eapply ssk_sel2.
    + apply Hi. apply binds_mid.
    + eapply reveal_sound; eauto.
      * intros p Hp. apply Hi. apply incl_mid. exact Hp.
      * apply ssk_bot.
  - eapply ssk_sel2.
    + apply Hi. apply binds_mid.
    + eapply reveal_sound; eauto.
      * intros p Hp. apply Hi. apply incl_mid. exact Hp.
      * apply ssk_bnd; auto. apply ssk_bot.
Qed.

Lemma downcast_sound : forall G x G' U, G ⊢ x ↘ G' ⊢! U ->
    forall L Gb T G1, incl G Gb ->
    [ L ] G1 ⊢k T <⦂ U k⊣ Gb -> [ L ] G1 ⊢k T <⦂ typ_sel x k⊣ Gb.
Proof.
  destruct 1; intros Lx Gb V G3 Hi D.
  - eapply bot_right; eauto.
  - eapply ssk_sel1.
    + apply Hi. apply binds_mid.
    + eapply reveal_sound; eauto.
      * intros p Hp. apply Hi. apply incl_mid. exact Hp.
      * apply ssk_bot.
  - eapply ssk_sel1.
    + apply Hi. apply binds_mid.
    + eapply reveal_sound; eauto.
      * intros p Hp. apply Hi. apply incl_mid. exact Hp.
      * apply ssk_bnd; auto. apply ssk_top.
Qed.

Lemma ssk_sound : forall L G1 S U G2, [ L ] G1 >> S <⦂ U << G2 ->
    forall G1' G2', incl G1 G1' -> incl G2 G2' ->
    fv G1' [<=] L -> fv G2' [<=] L -> fv S [<=] L -> fv U [<=] L ->
    [ L ] G1' ⊢k S <⦂ U k⊣ G2'.
Proof.
  induction 1; intros G1x G2x I1 I2 F1 F2 FS FU.
  - apply ssk_bot.
  - apply ssk_top.
  - apply ssk_refl.
  - pose proof (upcast_incl H) as Hi. pose proof (upcast_fv H) as Hf.
    pose proof (fv_incl I1).
    eapply upcast_sound; eauto.
    apply IHstareat; auto.
    + intros p Hp. apply I1. apply Hi. exact Hp.
    + fsetdec.
  - pose proof (downcast_incl H) as Hi. pose proof (downcast_fv H) as Hf.
    pose proof (fv_incl I2).
    eapply downcast_sound; eauto.
    apply IHstareat; auto.
    + intros p Hp. apply I2. apply Hi. exact Hp.
    + fsetdec.
  - simpl in FS, FU.
    eapply ssk_all with (x := x).
    + fsetdec.
    + apply IHstareat1; auto; fsetdec.
    + eapply ssk_mono.
      * apply IHstareat2.
        -- intros p [Hp | Hp]; [left; exact Hp | right; apply I1; exact Hp].
        -- intros p [Hp | Hp]; [left; exact Hp | right; apply I2; exact Hp].
        -- rewrite fv_cons. simpl in F1, FS |- *. clear - F1 FS. fsetdec.
        -- rewrite fv_cons. simpl in F2, FU |- *. clear - F2 FU. fsetdec.
        -- pose proof (fv_open_rec U1 0 x) as Ho. simpl in Ho, FS |- *. clear - Ho FS. fsetdec.
        -- pose proof (fv_open_rec U2 0 x) as Ho. simpl in Ho, FU |- *. clear - Ho FU. fsetdec.
      * fsetdec.
  - simpl in FS, FU. apply ssk_bnd.
    + apply IHstareat1; auto; fsetdec.
    + apply IHstareat2; auto; fsetdec.
Qed.

(** ** Completeness *)

Lemma reveal_complete : forall L G T V G2, [ L ] G >> T <⦂ V << G2 ->
    forall S U, V = typ_bnd S U ->
    exists G' T', (G ⊢ T ⤊ G' ⊢! T') /\
      (T' = typ_bot \/
       exists S' U', T' = typ_bnd S' U' /\
         [ L ] G2 >> S <⦂ S' << G' /\ [ L ] G' >> U' <⦂ U << G2).
Proof.
  induction 1; intros S0 U0 Heq; try discriminate.
  - exists G1, typ_bot. split; auto. apply rv_stop. simpl. auto.
  - destruct (IHstareat _ _ Heq) as [G' [T' [R Hd]]].
    destruct H.
    + exfalso. inversion R; subst; destruct Hd as [? | [? [? [? _]]]]; discriminate.
    + exists nil, typ_bot. split; auto. eapply rv_bot; eauto.
    + exists G', T'. split; auto. eapply rv_bnd; eauto.
  - inversion Heq; subst. exists G1, (typ_bnd S1 U1). split.
    + apply rv_stop. simpl. auto.
    + right. eauto.
Qed.

Lemma ssk_complete : forall L G1 S U G2, [ L ] G1 ⊢k S <⦂ U k⊣ G2 ->
    forall G1' G2', uniq G1 -> uniq G2 -> incl G1' G1 -> incl G2' G2 ->
    wf_env G1' -> wf_env G2' ->
    fv S [<=] dom G1' -> fv U [<=] dom G2' -> lc S -> lc U ->
    fv G1' [<=] L -> fv G2' [<=] L ->
    [ L ] G1' >> S <⦂ U << G2'.
Proof.
  induction 1; intros G1x G2x Q1 Q2 I1 I2 W1 W2 FS FU LS LU F1 F2.
  - apply sa_sel_refl.
  - apply sa_top.
  - apply sa_bot.
  - simpl in FS, FU. inversion LS; inversion LU; subst.
    apply sa_bnd.
    + apply IHsubtysk1; auto; fsetdec.
    + apply IHsubtysk2; auto; fsetdec.
  - simpl in FS, FU. inversion LS; inversion LU; subst.
    pose proof (dom_fv G1x). pose proof (dom_fv G2x).
    eapply sa_all with (x := x).
    + fsetdec.
    + apply IHsubtysk1; auto; fsetdec.
    + eapply stareat_mono.
      * apply IHsubtysk2.
        -- constructor; auto. pose proof (dom_fv G1). fsetdec.
        -- constructor; auto. pose proof (dom_fv G2). fsetdec.
        -- intros p [Hp | Hp]; [left; exact Hp | right; apply I1; exact Hp].
        -- intros p [Hp | Hp]; [left; exact Hp | right; apply I2; exact Hp].
        -- apply wf_cons; auto; fsetdec.
        -- apply wf_cons; auto; fsetdec.
        -- pose proof (fv_open_rec U1 0 x) as Ho. simpl in Ho, FS |- *. clear - Ho FS. fsetdec.
        -- pose proof (fv_open_rec U2 0 x) as Ho. simpl in Ho, FU |- *. clear - Ho FU. fsetdec.
        -- apply lc_open_rec. assumption.
        -- apply lc_open_rec. assumption.
        -- rewrite fv_cons. pose proof (dom_fv G1x) as Hd. simpl in F1, FS, Hd |- *. clear - F1 FS Hd. fsetdec.
        -- rewrite fv_cons. pose proof (dom_fv G2x) as Hd. simpl in F2, FU, Hd |- *. clear - F2 FU Hd. fsetdec.
      * fsetdec.
  - (* sel1 *)
    simpl in FU.
    assert (Hx : x `in` dom G2x) by fsetdec.
    destruct (binds_In_inv _ _ _ Hx) as [T' Hb'].
    assert (T' = T) by (eapply binds_unique; [apply I2; exact Hb' | exact H | exact Q2]). subst T'.
    destruct (@wf_binds_split _ _ _ W2 Hb') as [P [G0 ->]].
    destruct (@wf_split _ _ _ _ W2) as [W0 [Fv0 Lc0]].
    assert (I0 : incl G0 G2) by (intros p Hp; apply I2; apply incl_mid; exact Hp).
    pose proof (fv_incl (incl_mid P G0 x T)).
    assert (D' : [ L ] G0 >> T <⦂ typ_bnd S typ_top << G1x).
    { apply IHsubtysk; auto.
      - simpl. fsetdec.
      - constructor; auto. constructor.
      - fsetdec. }
    destruct (reveal_complete D' eq_refl) as [G' [T' [R [-> | [S' [U' [-> [D1 _]]]]]]]].
    + eapply sa_sel_right.
      * eapply dc_top; eauto.
      * apply sa_top.
    + eapply sa_sel_right.
      * eapply dc_bnd; eauto.
      * exact D1.
  - (* sel2 *)
    simpl in FS.
    assert (Hx : x `in` dom G1x) by fsetdec.
    destruct (binds_In_inv _ _ _ Hx) as [T' Hb'].
    assert (T' = T) by (eapply binds_unique; [apply I1; exact Hb' | exact H | exact Q1]). subst T'.
    destruct (@wf_binds_split _ _ _ W1 Hb') as [P [G0 ->]].
    destruct (@wf_split _ _ _ _ W1) as [W0 [Fv0 Lc0]].
    assert (I0 : incl G0 G1) by (intros p Hp; apply I1; apply incl_mid; exact Hp).
    pose proof (fv_incl (incl_mid P G0 x T)).
    assert (D' : [ L ] G0 >> T <⦂ typ_bnd typ_bot U << G2x).
    { apply IHsubtysk; auto.
      - simpl. fsetdec.
      - constructor; auto. constructor.
      - fsetdec. }
    destruct (reveal_complete D' eq_refl) as [G' [T' [R [-> | [S' [U' [-> [_ D2]]]]]]]].
    + eapply sa_sel_left.
      * eapply uc_bot; eauto.
      * apply sa_bot.
    + eapply sa_sel_left.
      * eapply uc_bnd; eauto.
      * exact D2.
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
  intros L G1 S U G2 Wf1 Wf2 FvS LcS FvU LcU. split; intro D.
  - eapply ssk_complete; eauto using wf_uniq.
    all: try (intros p Hp; exact Hp).
    all: intros y Hy; fsetdec.
  - eapply ssk_sound; eauto.
    all: try (intros p Hp; exact Hp).
    all: intros y Hy; fsetdec.
Qed.
