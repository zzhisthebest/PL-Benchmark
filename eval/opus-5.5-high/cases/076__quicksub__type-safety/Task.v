Require Import Metalib.Metatheory.

Require Import Rules.

Fixpoint subst_tt (Z : atom) (U : typ) (T : typ) {struct T} : typ :=
  match T with
  | typ_top => typ_top
  | typ_nat => typ_nat
  | typ_bvar J => typ_bvar J
  | typ_fvar X => if X == Z then U else T
  | typ_arrow T1 T2 => typ_arrow (subst_tt Z U T1) (subst_tt Z U T2)
  | typ_mu T => typ_mu (subst_tt Z U T)
  end.

Fixpoint fv_ee (e : exp) {struct e} : atoms :=
  match e with
  | exp_bvar _ => {}
  | exp_fvar x => {{ x }}
  | exp_abs _ e1 => fv_ee e1
  | exp_app e1 e2 => fv_ee e1 `union` fv_ee e2
  | exp_nat => {}
  | exp_unfold _ e1 => fv_ee e1
  | exp_fold _ e1 => fv_ee e1
  end.

Fixpoint subst_ee (z : atom) (u : exp) (e : exp) {struct e} : exp :=
  match e with
  | exp_bvar i => exp_bvar i
  | exp_fvar x => if x == z then u else e
  | exp_abs t e1 => exp_abs t (subst_ee z u e1)
  | exp_app e1 e2 => exp_app (subst_ee z u e1) (subst_ee z u e2)
  | exp_nat => exp_nat
  | exp_unfold T e1 => exp_unfold T (subst_ee z u e1)
  | exp_fold T e1 => exp_fold T (subst_ee z u e1)
  end.

Ltac gather_atoms ::=
  let A := gather_atoms_with (fun x : atoms => x) in
  let B := gather_atoms_with (fun x : atom => singleton x) in
  let C := gather_atoms_with (fun x : env => dom x) in
  let D := gather_atoms_with (fun x : typ => fv_tt x) in
  let E := gather_atoms_with (fun x : exp => fv_ee x) in
  constr:(A `union` B `union` C `union` D `union` E).

(* ---------- types ---------- *)

Lemma open_tt_rec_type_aux : forall T j V i U,
  i <> j ->
  open_tt_rec j V T = open_tt_rec i U (open_tt_rec j V T) ->
  T = open_tt_rec i U T.
Proof.
  induction T; intros j V i U Neq H; simpl in *; inversion H; f_equal; eauto.
  destruct (j === n); destruct (i === n); subst; simpl in *; try congruence.
  destruct (n === n); congruence.
Qed.

Lemma open_tt_rec_type : forall T U k,
  type T -> T = open_tt_rec k U T.
Proof.
  intros T U k Ht. revert k U. induction Ht; intros k U; simpl; f_equal; auto.
  pick fresh X. apply (open_tt_rec_type_aux T 0 (typ_fvar X)); auto.
  apply H0; auto.
Qed.

Lemma subst_tt_fresh : forall Z U T,
  Z `notin` fv_tt T -> T = subst_tt Z U T.
Proof.
  induction T; simpl; intros; f_equal; auto.
  destruct (a == Z); subst; auto. fsetdec.
Qed.

Lemma subst_tt_open_tt_rec : forall T1 T2 X P k,
  type P ->
  subst_tt X P (open_tt_rec k T2 T1) =
  open_tt_rec k (subst_tt X P T2) (subst_tt X P T1).
Proof.
  induction T1; intros; simpl; f_equal; auto.
  destruct (k === n); subst; auto.
  destruct (a == X); subst; auto. apply open_tt_rec_type; auto.
Qed.

Lemma subst_tt_open_var : forall X Y P T,
  Y <> X -> type P ->
  open_tt (subst_tt X P T) Y = subst_tt X P (open_tt T Y).
Proof.
  intros. unfold open_tt. rewrite subst_tt_open_tt_rec; auto.
  simpl. destruct (Y == X); congruence.
Qed.

Lemma subst_tt_intro_rec : forall X T2 U k,
  X `notin` fv_tt T2 ->
  open_tt_rec k U T2 = subst_tt X U (open_tt_rec k (typ_fvar X) T2).
Proof.
  induction T2; intros; simpl in *; f_equal; auto.
  destruct (k === n); simpl; auto. destruct (X == X); congruence.
  destruct (a == X); subst; auto. fsetdec.
Qed.

Lemma subst_tt_intro : forall X T2 U,
  X `notin` fv_tt T2 ->
  open_tt T2 U = subst_tt X U (open_tt T2 X).
Proof. intros. apply subst_tt_intro_rec; auto. Qed.

Lemma fv_open_upper : forall T U k,
  fv_tt (open_tt_rec k U T) [<=] fv_tt T `union` fv_tt U.
Proof.
  induction T; intros; simpl; try fsetdec.
  destruct (k === n); simpl; fsetdec.
  specialize (IHT U (S k)); fsetdec.
  specialize (IHT1 U k); specialize (IHT2 U k); fsetdec.
Qed.

Lemma fv_open_lower : forall T U k,
  fv_tt T [<=] fv_tt (open_tt_rec k U T).
Proof.
  induction T; intros; simpl; try fsetdec.
  specialize (IHT U (S k)); fsetdec.
  specialize (IHT1 U k); specialize (IHT2 U k); fsetdec.
Qed.

Lemma open_tt_rec_inj : forall T1 T2 (Y : atom) k,
  Y `notin` fv_tt T1 `union` fv_tt T2 ->
  open_tt_rec k Y T1 = open_tt_rec k Y T2 -> T1 = T2.
Proof.
  induction T1; destruct T2; intros Y k Hn H; simpl in *;
  repeat match goal with
         | H : context [?a === ?b] |- _ => destruct (a === b)
         end; subst;
  try discriminate; try (inversion H; subst; fsetdec); auto.
  - inversion H; f_equal; eauto.
  - inversion H; f_equal; eauto.
Qed.

(* ---------- environments / WFS ---------- *)

Lemma wf_env_uniq : forall E, wf_env E -> uniq E.
Proof. induction 1; auto. Qed.

Lemma WFS_type : forall E T, WFS E T -> type T.
Proof.
  induction 1; eauto using type.
Qed.

Lemma WFS_env : forall E1 A, WFS E1 A -> forall E2,
  (forall X m, X `in` fv_tt A -> binds X (bind_sub m) E1 ->
     exists m', binds X (bind_sub m') E2) ->
  WFS E2 A.
Proof.
  induction 1; intros E2 Hb; simpl in *.
  - constructor.
  - constructor.
  - destruct (Hb X im) as [m' Hm']; auto. econstructor; eauto.
  - constructor; [apply IHWFS1 | apply IHWFS2]; intros; eapply Hb; eauto.
  - apply WFS_rec with (L := L) (im := im). intros X Fr.
    apply H0; auto. intros Z m HZ HB.
    destruct (Z == X); subst.
    + exists im. simpl. auto.
    + simpl in HB. destruct HB as [HB | HB]. inversion HB; congruence.
      pose proof (fv_open_upper A X 0 Z HZ). simpl in H1.
      destruct (Hb Z m) as [m' Hm']; auto. fsetdec.
      exists m'. simpl; auto.
Qed.

Lemma WFS_subst : forall E0 C, WFS E0 C -> forall F X m E P,
  E0 = F ++ X ~ bind_sub m ++ E -> WFS E P ->
  WFS (F ++ E) (subst_tt X P C).
Proof.
  induction 1; intros F Z m E0 P Heq HP; subst; simpl.
  - constructor.
  - constructor.
  - destruct (X == Z); subst.
    + eapply WFS_env; [eauto|]. intros. exists m0. apply binds_app_r. auto.
    + econstructor. eapply binds_remove_mid; eauto.
  - constructor; eauto.
  - apply WFS_rec with (L := L `union` singleton Z) (im := im). intros X Fr.
    rewrite subst_tt_open_var; auto. 2: eapply WFS_type; eauto.
    rewrite_env ((X ~ bind_sub im ++ F) ++ E0).
    eapply H0; eauto. simpl_env; reflexivity.
Qed.

Lemma WFS_open : forall E T, WFS E (typ_mu T) -> WFS E (open_tt T (typ_mu T)).
Proof.
  intros. inversion H; subst.
  pick fresh X. rewrite (subst_tt_intro X); auto.
  rewrite_env (nil ++ E).
  eapply (WFS_subst _ _ (H2 X ltac:(auto)) nil X im E); auto.
Qed.

(* ---------- Sub ---------- *)

Lemma Sub_regular : forall im cm S E A B, Sub im cm S E A B ->
  wf_env E /\ WFS E A /\ WFS E B.
Proof.
  induction 1; repeat split; try destruct IHSub as [? [? ?]];
    try destruct IHSub1 as [? [? ?]]; try destruct IHSub2 as [? [? ?]];
    eauto using WFS.
  all: try (pick fresh X; destruct (H0 X) as [Hw _]; auto; inversion Hw; auto).
  all: apply WFS_rec with (L := L) (im := im); intros; apply H0; auto.
Qed.

Lemma Sub_lt_evs : forall im cm S E A B, Sub im cm S E A B -> cm = Lt -> S [=] {}.
Proof.
  induction 1; intros Hc; try discriminate; try fsetdec.
  - destruct cm1, cm2; simpl in H1.
    + pose proof (IHSub1 eq_refl); pose proof (IHSub2 eq_refl). fsetdec.
    + destruct (AtomSetImpl.is_empty evs2) eqn:He; inversion H1.
      apply AtomSetImpl.is_empty_2, AtomSetProperties.empty_is_empty_1 in He.
      pose proof (IHSub1 eq_refl). fsetdec.
    + destruct (AtomSetImpl.is_empty evs1) eqn:He; inversion H1.
      apply AtomSetImpl.is_empty_2, AtomSetProperties.empty_is_empty_1 in He.
      pose proof (IHSub2 eq_refl). fsetdec.
    + inversion H1; subst; discriminate.
  - pick fresh X. eapply H0; eauto.
  - pose proof (IHSub Hc). fsetdec.
Qed.

Lemma Sub_eq : forall im cm S E A B, Sub im cm S E A B -> cm = Eq -> A = B.
Proof.
  induction 1; intros Hc; try discriminate; auto.
  - subst. destruct cm1, cm2; simpl in H1;
      try (destruct (AtomSetImpl.is_empty _); discriminate); try discriminate.
    rewrite (IHSub1 eq_refl), (IHSub2 eq_refl); auto.
  - f_equal. pick fresh X. apply (open_tt_rec_inj A1 A2 X 0); auto; apply H0; auto.
  - f_equal. pick fresh X. apply (open_tt_rec_inj A1 A2 X 0); auto; apply H0; auto.
Qed.

Lemma Sub_env : forall im cm S E1 A B, Sub im cm S E1 A B ->
  forall g E2, (forall m, g (flip_im m) = flip_im (g m)) -> wf_env E2 ->
  (forall X m, X `in` fv_tt A `union` fv_tt B -> binds X (bind_sub m) E1 ->
     binds X (bind_sub (g m)) E2) ->
  Sub (g im) cm S E2 A B.
Proof.
  induction 1; intros g E2 Hg Hw Hb; simpl in *.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto. eapply WFS_env; [eauto|].
    intros. exists (g m). apply Hb; auto; fsetdec.
  - apply Sa_fvar_pos; auto; apply Hb; auto; fsetdec.
  - apply Sa_fvar_neg; auto; rewrite <- Hg; apply Hb; auto; fsetdec.
  - eapply Sa_arrow; eauto.
    + rewrite <- Hg. apply IHSub1; auto. intros; apply Hb; auto; fsetdec.
    + apply IHSub2; auto. intros; apply Hb; auto; fsetdec.
  - apply Sa_rec_lt with (L := L `union` dom E `union` dom E2). intros X Fr.
    apply H0; auto. constructor; auto. intros Z m HZ HB.
    destruct HB as [HB | HB].
    + inversion HB; subst. simpl. auto.
    + assert (Z <> X) by (intro; subst; apply binds_In in HB; fsetdec).
      right. apply Hb; auto.
      pose proof (fv_open_upper A1 X 0). pose proof (fv_open_upper A2 X 0).
      simpl in *. fsetdec.
  - apply Sa_rec_eq_notin with (L := L `union` dom E `union` dom E2). intros X Fr.
    apply H0; auto. constructor; auto. intros Z m HZ HB.
    destruct HB as [HB | HB].
    + inversion HB; subst. simpl. auto.
    + assert (Z <> X) by (intro; subst; apply binds_In in HB; fsetdec).
      right. apply Hb; auto.
      pose proof (fv_open_upper A1 X 0). pose proof (fv_open_upper A2 X 0).
      simpl in *. fsetdec.
  - apply Sa_rec_eq_in with (L := L `union` dom E `union` dom E2). intros X Fr.
    apply H0; auto. constructor; auto. intros Z m HZ HB.
    destruct HB as [HB | HB].
    + inversion HB; subst. simpl. auto.
    + assert (Z <> X) by (intro; subst; apply binds_In in HB; fsetdec).
      right. apply Hb; auto.
      pose proof (fv_open_upper A1 X 0). pose proof (fv_open_upper A2 X 0).
      simpl in *. fsetdec.
  - eapply Sa_evs_proper; eauto.
Qed.

Lemma Sub_flip_nil : forall cm S A B, Sub Neg cm S nil A B -> Sub Pos cm S nil A B.
Proof.
  intros. apply (Sub_env _ _ _ _ _ _ H flip_im nil);
    [intros m; destruct m; reflexivity | constructor | intros X m _ Hb; inversion Hb].
Qed.

Lemma Sub_weaken_id : forall im cm S E1 A B, Sub im cm S E1 A B -> forall E2,
  wf_env E2 -> (forall X m, binds X (bind_sub m) E1 -> binds X (bind_sub m) E2) ->
  Sub im cm S E2 A B.
Proof.
  intros. apply (Sub_env _ _ _ _ _ _ H (fun m => m) E2); auto.
Qed.

(* ---------- substitution into Sub (unfolding) ---------- *)

Definition sel (im m : IsoMode) (P Q : typ) : typ :=
  match im, m with
  | Pos, Pos => P
  | Neg, Neg => P
  | _, _ => Q
  end.

Lemma sel_flip : forall im m P Q, sel (flip_im im) m P Q = sel im m Q P.
Proof. destruct im, m; reflexivity. Qed.

Lemma sel_same : forall m P Q, sel m m P Q = P.
Proof. destruct m; reflexivity. Qed.

Lemma sel_prop : forall (R : typ -> Prop) im m P Q, R P -> R Q -> R (sel im m P Q).
Proof. destruct im, m; simpl; auto. Qed.

Lemma pick_cm : forall (J : CmpMode -> Prop) cm s X,
  (cm = Lt \/ X `in` s -> J Lt) -> (cm = Eq -> X `notin` s -> J Eq) ->
  exists c, J c /\ (cm = Lt \/ X `in` s -> c = Lt) /\ (cm = Eq -> X `notin` s -> c = Eq).
Proof.
  intros. destruct cm.
  - exists Lt. split; [auto | split; intros; [auto | discriminate]].
  - destruct (AtomSetProperties.In_dec X s).
    + exists Lt. split; [auto | split; intros; [auto | contradiction]].
    + exists Eq. split; [auto | split; intros; [ | auto]].
      destruct H1; [discriminate | contradiction].
Qed.

Lemma compose_empty : forall c1 c2,
  compose_cm c1 c2 {} {} = Some (match c1, c2 with Eq, Eq => Eq | _, _ => Lt end).
Proof.
  assert (AtomSetImpl.is_empty {} = true).
  { apply AtomSetImpl.is_empty_1. apply AtomSetImpl.empty_1. }
  destruct c1, c2; simpl; try rewrite H; reflexivity.
Qed.

Lemma arrow_build : forall im c1 c2 E A1 A2 B1 B2,
  Sub (flip_im im) c1 {} E B1 A1 -> Sub im c2 {} E A2 B2 ->
  Sub im (match c1, c2 with Eq, Eq => Eq | _, _ => Lt end) {} E
    (typ_arrow A1 A2) (typ_arrow B1 B2).
Proof.
  intros. eapply Sa_evs_proper.
  eapply Sa_arrow; [eauto | eauto | apply compose_empty]. fsetdec.
Qed.

Lemma subst_not_top : forall X P T, T <> typ_top -> P <> typ_top ->
  subst_tt X P T <> typ_top.
Proof.
  destruct T; simpl; intros; try congruence.
  destruct (a == X); congruence.
Qed.

Lemma sub_subst : forall im cm S E0 C D, Sub im cm S E0 C D ->
  forall F Z m G P Q, E0 = F ++ Z ~ bind_sub m ++ G -> S [=] {} ->
  Sub m Lt {} G P Q -> P <> typ_top -> Q <> typ_top -> wf_env (F ++ G) ->
  (cm = Lt \/ Z `in` fv_tt C `union` fv_tt D ->
     Sub im Lt {} (F ++ G) (subst_tt Z (sel im m P Q) C) (subst_tt Z (sel im m Q P) D)) /\
  (cm = Eq -> Z `notin` fv_tt C `union` fv_tt D ->
     Sub im Eq {} (F ++ G) (subst_tt Z (sel im m P Q) C) (subst_tt Z (sel im m Q P) D)).
Proof.
  induction 1; intros F Z m0 G P Q Heq HS HPQ HP HQ Hw; subst;
    destruct (Sub_regular _ _ _ _ _ _ HPQ) as [HwG [HWP HWQ]];
    pose proof (WFS_type _ _ HWP) as HtP; pose proof (WFS_type _ _ HWQ) as HtQ.
  - (* nat *)
    simpl. split; intros.
    + destruct H0 as [H0 | H0]; [discriminate | fsetdec].
    + apply Sa_nat; auto.
  - (* top_eq *)
    simpl. split; intros.
    + destruct H0 as [H0 | H0]; [discriminate | fsetdec].
    + apply Sa_top_eq; auto.
  - (* top_lt *)
    simpl. split; intros; [ | discriminate].
    apply Sa_top_lt; auto.
    + eapply WFS_subst; eauto. apply sel_prop; auto.
    + apply subst_not_top; auto. apply sel_prop; auto.
  - (* fvar_pos *)
    simpl. destruct (X == Z); subst.
    + assert (bind_sub im = bind_sub m0) as Hb.
      { eapply binds_mid_eq; eauto. apply wf_env_uniq; auto. }
      inversion Hb; subst. rewrite !sel_same.
      split; intros; [ | fsetdec].
      eapply Sub_weaken_id; [eauto | auto | intros; apply binds_app_r; auto].
    + split; intros.
      * destruct H1 as [H1 | H1]; [discriminate | simpl in H1; fsetdec].
      * apply Sa_fvar_pos; auto. eapply binds_remove_mid; eauto.
  - (* fvar_neg *)
    exfalso. assert (X `in` {}) by (rewrite <- HS; fsetdec). fsetdec.
  - (* arrow *)
    destruct (IHSub1 F Z m0 G P Q eq_refl ltac:(fsetdec) HPQ HP HQ Hw) as [I1a I1b].
    destruct (IHSub2 F Z m0 G P Q eq_refl ltac:(fsetdec) HPQ HP HQ Hw) as [I2a I2b].
    rewrite !sel_flip in I1a, I1b.
    destruct (pick_cm (fun c => Sub (flip_im im) c {} (F ++ G) (subst_tt Z (sel im m0 Q P) B1) (subst_tt Z (sel im m0 P Q) A1)) cm1 _ Z I1a I1b) as [c1 [J1 [K1 L1]]].
    destruct (pick_cm (fun c => Sub im c {} (F ++ G) (subst_tt Z (sel im m0 P Q) A2) (subst_tt Z (sel im m0 Q P) B2)) cm2 _ Z I2a I2b) as [c2 [J2 [K2 L2]]].
    pose proof (arrow_build _ _ _ _ _ _ _ _ J1 J2) as R.
    simpl. split.
    + intros Hor.
      assert (Hc : c1 = Lt \/ c2 = Lt).
      { destruct Hor as [Hl | Hin].
        - subst. destruct cm1; [left; apply K1; auto | ].
          destruct cm2; [right; apply K2; auto | simpl in H1; discriminate].
        - simpl in Hin.
          destruct (AtomSetProperties.In_dec Z (fv_tt B1 `union` fv_tt A1)).
          + left; apply K1; auto.
          + right; apply K2; right; fsetdec. }
      destruct Hc as [-> | ->]; [destruct c2 | destruct c1]; exact R.
    + intros Hc Hn. subst.
      destruct cm1, cm2; simpl in H1;
        try (destruct (AtomSetImpl.is_empty _); discriminate); try discriminate.
      simpl in Hn.
      rewrite L1 in R by (auto; fsetdec). rewrite L2 in R by (auto; fsetdec).
      exact R.
  - (* rec_lt *)
    simpl. split; intros; [ | discriminate].
    apply Sa_rec_lt with (L := L `union` singleton Z `union` dom F `union` dom G).
    intros Y Fr.
    rewrite !subst_tt_open_var by (auto; apply sel_prop; auto).
    destruct (H0 Y ltac:(auto) (Y ~ bind_sub im ++ F) Z m0 G P Q
                ltac:(simpl_env; reflexivity) HS HPQ HP HQ
                ltac:(simpl_env; apply wf_env_sub; auto)) as [Ia _].
    rewrite_env ((Y ~ bind_sub im ++ F) ++ G). apply Ia; auto.
  - (* rec_eq_notin *)
    simpl. split; intros.
    + destruct H1 as [H1 | Hin]; [discriminate | ].
      apply Sa_rec_lt with (L := L `union` singleton Z `union` dom F `union` dom G).
      intros Y Fr.
      rewrite !subst_tt_open_var by (auto; apply sel_prop; auto).
      destruct (H0 Y ltac:(auto) (Y ~ bind_sub im ++ F) Z m0 G P Q
                  ltac:(simpl_env; reflexivity) HS HPQ HP HQ
                  ltac:(simpl_env; apply wf_env_sub; auto)) as [Ia _].
      rewrite_env ((Y ~ bind_sub im ++ F) ++ G). apply Ia; right.
      pose proof (fv_open_lower A1 Y 0). pose proof (fv_open_lower A2 Y 0).
      unfold open_tt. fsetdec.
    + apply Sa_rec_eq_notin with (L := L `union` singleton Z `union` dom F `union` dom G).
      intros Y Fr.
      rewrite !subst_tt_open_var by (auto; apply sel_prop; auto).
      destruct (H0 Y ltac:(auto) (Y ~ bind_sub im ++ F) Z m0 G P Q
                  ltac:(simpl_env; reflexivity) HS HPQ HP HQ
                  ltac:(simpl_env; apply wf_env_sub; auto)) as [_ Ib].
      rewrite_env ((Y ~ bind_sub im ++ F) ++ G). apply Ib; auto.
      pose proof (fv_open_upper A1 Y 0). pose proof (fv_open_upper A2 Y 0).
      unfold open_tt. simpl in *. fsetdec.
  - (* rec_eq_in *)
    assert (Hall : Sub im Eq (evs `union` fv_tt A1) (F ++ Z ~ bind_sub m0 ++ G)
                     (typ_mu A1) (typ_mu A2)) by (eapply Sa_rec_eq_in; eauto).
    pose proof (Sub_eq _ _ _ _ _ _ Hall eq_refl) as Heq. inversion Heq; subst.
    assert (Z `notin` fv_tt A2) by fsetdec.
    simpl. rewrite <- (subst_tt_fresh Z (sel im m0 P Q) A2),
                   <- (subst_tt_fresh Z (sel im m0 Q P) A2) by auto.
    split; intros.
    + destruct H2 as [H2 | H2]; [discriminate | simpl in H2; fsetdec].
    + eapply Sa_evs_proper; [ | apply HS].
      apply (Sub_env _ _ _ _ _ _ Hall (fun m => m) (F ++ G)); auto.
      intros X m HX _. simpl in HX. fsetdec.
  - (* evs_proper *)
    apply (IHSub F Z m0 G P Q eq_refl ltac:(fsetdec) HPQ HP HQ Hw).
Qed.

(* ---------- expressions ---------- *)

Lemma open_ee_rec_expr_aux : forall e j v i u,
  i <> j ->
  open_ee_rec j v e = open_ee_rec i u (open_ee_rec j v e) ->
  e = open_ee_rec i u e.
Proof.
  induction e; intros j v i u Neq H; simpl in *; inversion H; f_equal; eauto.
  destruct (j == n); destruct (i == n); subst; simpl in *; try congruence.
  destruct (n == n); congruence.
Qed.

Lemma open_ee_rec_expr : forall e u k, expr e -> e = open_ee_rec k u e.
Proof.
  intros e u k He. revert k u. induction He; intros k u; simpl; f_equal; auto.
  pick fresh x. apply (open_ee_rec_expr_aux e 0 (exp_fvar x)); auto.
  all: try (apply H0; auto).
Qed.

Lemma subst_ee_open_ee_rec : forall e x u v k, expr u ->
  subst_ee x u (open_ee_rec k v e) = open_ee_rec k (subst_ee x u v) (subst_ee x u e).
Proof.
  induction e; intros; simpl; f_equal; auto.
  destruct (k == n); subst; auto.
  destruct (a == x); subst; auto. apply open_ee_rec_expr; auto.
Qed.

Lemma subst_ee_open_var : forall (x y : atom) u e, y <> x -> expr u ->
  open_ee (subst_ee x u e) y = subst_ee x u (open_ee e y).
Proof.
  intros. rewrite subst_ee_open_ee_rec; auto. simpl.
  destruct (y == x); congruence.
Qed.

Lemma subst_ee_intro_rec : forall (x : atom) e u k, x `notin` fv_ee e ->
  open_ee_rec k u e = subst_ee x u (open_ee_rec k (exp_fvar x) e).
Proof.
  induction e; intros; simpl in *; f_equal; auto.
  destruct (k == n); simpl; auto. destruct (x == x); congruence.
  destruct (a == x); subst; auto. fsetdec.
Qed.

Lemma value_expr : forall v, value v -> expr v.
Proof. induction 1; [assumption | constructor | constructor; auto]. Qed.

(* ---------- typing infrastructure ---------- *)

Lemma typing_wf_env : forall G e T, typing G e T -> wf_env G.
Proof.
  induction 1; auto.
  pick fresh x. assert (wf_env (x ~ bind_typ T1 ++ G)) by auto.
  inversion H1; auto.
Qed.

Lemma binds_sub_remove_typ : forall F x U G Z m,
  binds Z (bind_sub m) (F ++ x ~ bind_typ U ++ G) -> binds Z (bind_sub m) (F ++ G).
Proof.
  intros. unfold binds in *. apply in_app_or in H. apply in_or_app.
  destruct H as [H | H]; auto. simpl in H. destruct H as [H | H]; auto.
  inversion H.
Qed.

Lemma wf_env_remove_typ : forall F x U G,
  wf_env (F ++ x ~ bind_typ U ++ G) -> wf_env (F ++ G).
Proof.
  induction F as [ | [y b] F]; intros x U G H; simpl in *.
  - inversion H; auto.
  - inversion H; subst.
    + apply wf_env_sub; [eauto | simpl_env in *; fsetdec].
    + apply wf_env_typ; [eauto | | simpl_env in *; fsetdec].
      eapply WFS_env; [eauto | ]. intros. exists m.
      exact (binds_sub_remove_typ F x U G X m H1).
Qed.

Lemma typing_WFS : forall G e T, typing G e T -> WFS G T.
Proof.
  induction 1.
  - constructor.
  - induction G as [ | [y b] G]; [inversion H0 | ].
    destruct H0 as [H0 | H0].
    + inversion H0; subst. inversion H; subst.
      eapply WFS_env; [eauto | ]. intros. exists m. simpl. auto.
    + inversion H; subst.
      * eapply WFS_env; [apply IHG; auto | ]. intros. exists m. simpl. auto.
      * eapply WFS_env; [apply IHG; auto | ]. intros. exists m. simpl. auto.
  - pick fresh x.
    assert (Hw : wf_env (x ~ bind_typ T1 ++ G)) by (eapply typing_wf_env; eauto).
    inversion Hw; subst. constructor; auto.
    eapply WFS_env; [apply H0; auto | ]. intros.
    exists m. destruct H2 as [H2 | H2]; [inversion H2 | auto].
  - inversion IHtyping1; auto.
  - auto.
  - apply WFS_open; auto.
  - eapply Sub_regular; eauto.
Qed.

Lemma typing_expr : forall G e T, typing G e T -> expr e.
Proof.
  induction 1; eauto using expr.
  - pick fresh x.
    assert (Hw : wf_env (x ~ bind_typ T1 ++ G)) by (eapply typing_wf_env; eauto).
    inversion Hw; subst.
    apply lc_abs with (L := L); auto. eapply WFS_type; eauto.
  - constructor; auto. eapply WFS_type; eauto.
  - constructor; auto. eapply WFS_type. eapply typing_WFS; eauto.
Qed.

Lemma typing_env : forall E1 e T, typing E1 e T -> forall E2, wf_env E2 ->
  (forall x b, binds x b E1 -> binds x b E2) -> typing E2 e T.
Proof.
  induction 1; intros E2 Hw Hb.
  - constructor; auto.
  - constructor; auto.
  - apply typing_abs with (L := L `union` dom E2). intros x Fr.
    assert (Hw1 : wf_env (x ~ bind_typ T1 ++ G)) by (eapply typing_wf_env; eauto).
    inversion Hw1; subst.
    apply H0; auto.
    + apply wf_env_typ; auto. eapply WFS_env; [eauto | ].
      intros. exists m. auto.
    + intros y b Hy. destruct Hy as [Hy | Hy]; [left; auto | right; apply Hb; exact Hy].
  - eapply typing_app; eauto.
  - constructor; auto. eapply WFS_env; [eauto | ]. intros. exists m. auto.
  - constructor; auto.
  - eapply typing_sub; eauto. eapply Sub_weaken_id; eauto.
Qed.

Lemma typing_subst : forall E0 e T, typing E0 e T ->
  forall F x U G u, E0 = F ++ x ~ bind_typ U ++ G -> typing G u U -> expr u ->
  typing (F ++ G) (subst_ee x u e) T.
Proof.
  induction 1; intros F z U G0 u Heq Hu Hlc; subst; simpl.
  - constructor. eapply wf_env_remove_typ; eauto.
  - destruct (x == z); subst.
    + assert (bind_typ T = bind_typ U) as Hb.
      { eapply binds_mid_eq; eauto. apply wf_env_uniq; auto. }
      inversion Hb; subst.
      eapply typing_env; [eauto | eapply wf_env_remove_typ; eauto | ].
      intros. apply binds_app_r; auto.
    + constructor. eapply wf_env_remove_typ; eauto.
      eapply binds_remove_mid; eauto.
  - apply typing_abs with (L := L `union` singleton z `union` dom F `union` dom G0).
    intros y Fr. rewrite subst_ee_open_var; auto.
    rewrite_env ((y ~ bind_typ T1 ++ F) ++ G0).
    eapply H0; eauto. simpl_env; reflexivity.
  - eapply typing_app; eauto.
  - constructor; eauto. eapply WFS_env; [eauto | ]. intros. exists m.
    eapply binds_sub_remove_typ; eauto.
  - constructor; eauto.
  - eapply typing_sub; eauto. eapply Sub_weaken_id; eauto.
    + eapply wf_env_remove_typ. eapply Sub_regular; eauto.
    + intros. eapply binds_sub_remove_typ; eauto.
Qed.

(* ---------- inversion ---------- *)

Lemma Sub_inv_mu_r : forall im cm S E C D, Sub im cm S E C D ->
  forall B, D = typ_mu B -> exists A, C = typ_mu A.
Proof. induction 1; intros; try discriminate; eauto. Qed.

Lemma Sub_inv_arrow_r : forall im cm S E C D, Sub im cm S E C D ->
  forall B1 B2, D = typ_arrow B1 B2 ->
  exists A1 A2 c1 c2 s1 s2, C = typ_arrow A1 A2 /\
    Sub (flip_im im) c1 s1 E B1 A1 /\ Sub im c2 s2 E A2 B2.
Proof.
  induction 1; intros; try discriminate; eauto.
  inversion H2; subst. repeat eexists; eauto.
Qed.

Lemma Sub_inv_l : forall im cm S E C D, Sub im cm S E C D ->
  (C = typ_nat -> D = typ_nat \/ D = typ_top) /\
  (C = typ_top -> D = typ_top) /\
  (forall A, C = typ_mu A -> (exists B, D = typ_mu B) \/ D = typ_top) /\
  (forall A1 A2, C = typ_arrow A1 A2 ->
     (exists B1 B2, D = typ_arrow B1 B2) \/ D = typ_top).
Proof.
  induction 1; repeat split; intros; subst; try discriminate; eauto;
    try (destruct IHSub as [? [? [? ?]]]; eauto).
Qed.

Lemma typing_shape : forall G e T, typing G e T ->
  (e = exp_nat -> T = typ_nat \/ T = typ_top) /\
  (forall T0 e0, e = exp_abs T0 e0 -> (exists T1 T2, T = typ_arrow T1 T2) \/ T = typ_top) /\
  (forall T0 e0, e = exp_fold T0 e0 -> (exists A, T = typ_mu A) \/ T = typ_top).
Proof.
  induction 1; repeat split; intros; subst; try discriminate; eauto.
  - destruct IHtyping as [I1 _]. destruct (Sub_inv_l _ _ _ _ _ _ H0) as [K1 [K2 _]].
    destruct (I1 eq_refl); auto.
  - destruct IHtyping as [_ [I2 _]]. destruct (Sub_inv_l _ _ _ _ _ _ H0) as [_ [K2 [_ K4]]].
    destruct (I2 _ _ eq_refl) as [[? [? ?]] | ?]; subst; eauto.
  - destruct IHtyping as [_ [_ I3]]. destruct (Sub_inv_l _ _ _ _ _ _ H0) as [_ [K2 [K3 _]]].
    destruct (I3 _ _ eq_refl) as [[? ?] | ?]; subst; eauto.
Qed.

Lemma unfolding : forall im cm S E C D, Sub im cm S E C D ->
  im = Pos -> E = nil -> forall AA BB, C = typ_mu AA -> D = typ_mu BB ->
  forall v, typing nil v (open_tt AA (typ_mu AA)) -> typing nil v (open_tt BB (typ_mu BB)).
Proof.
  induction 1; intros Him HE AA BB HC HD v Hv; subst; try discriminate.
  - injection HC; injection HD; intros; subst A1 A2.
    pick fresh Y.
    assert (HS : evs [=] {}).
    { apply (Sub_lt_evs _ _ _ _ _ _ (H Y ltac:(auto))); reflexivity. }
    assert (HPQ : Sub Pos Lt {} nil (typ_mu AA) (typ_mu BB)).
    { apply Sa_evs_proper with (evs := evs); [apply Sa_rec_lt with (L := L); exact H | exact HS]. }
    destruct (sub_subst _ _ _ _ _ _ (H Y ltac:(auto)) nil Y Pos nil (typ_mu AA) (typ_mu BB)
                eq_refl HS HPQ ltac:(discriminate) ltac:(discriminate) wf_env_empty)
      as [Ia _].
    simpl in Ia. rewrite <- !subst_tt_intro in Ia by auto.
    eapply typing_sub; [exact Hv | apply Ia; left; reflexivity].
  - assert (typ_mu A1 = typ_mu A2) as Heq.
    { apply (Sub_eq _ _ _ _ _ _ (Sa_rec_eq_notin L A1 A2 evs nil Pos H)); reflexivity. }
    rewrite HC, HD in Heq. injection Heq; intros; subst; exact Hv.
  - assert (typ_mu A1 = typ_mu A2) as Heq.
    { apply (Sub_eq _ _ _ _ _ _ (Sa_rec_eq_in L A1 A2 evs nil Pos H)); reflexivity. }
    rewrite HC, HD in Heq. injection Heq; intros; subst; exact Hv.
  - eapply IHSub; eauto.
Qed.

Lemma inv_fold : forall G e U, typing G e U -> G = nil ->
  forall T0 v, e = exp_fold T0 v -> forall B, U = typ_mu B ->
  typing nil v (open_tt B (typ_mu B)).
Proof.
  induction 1; intros HG T0 v Heq B HU; subst; try discriminate.
  - inversion Heq; inversion HU; subst; auto.
  - destruct (Sub_inv_mu_r _ _ _ _ _ _ H0 B eq_refl) as [A ?]; subst.
    eapply unfolding; eauto.
Qed.

Lemma inv_abs : forall G e U, typing G e U -> G = nil ->
  forall T0 e0, e = exp_abs T0 e0 -> forall T1 T2, U = typ_arrow T1 T2 ->
  forall u, expr u -> typing nil u T1 -> typing nil (open_ee e0 u) T2.
Proof.
  induction 1; intros HG T0 e0 Heq T3 T4 HU u Hlc Hu; subst; try discriminate.
  - inversion Heq; inversion HU; subst.
    pick fresh x. rewrite (subst_ee_intro_rec x); auto.
    apply (typing_subst _ _ _ (H x ltac:(auto)) nil x T3 nil u); auto.
  - destruct (Sub_inv_arrow_r _ _ _ _ _ _ H0 T3 T4 eq_refl)
      as [A1 [A2 [c1 [c2 [s1 [s2 [? [Hs1 Hs2]]]]]]]]; subst.
    eapply typing_sub; [ | eauto].
    eapply IHtyping; eauto.
    eapply typing_sub; [eauto | apply Sub_flip_nil; eauto].
Qed.

Lemma canon_arrow : forall v T1 T2, value v -> typing nil v (typ_arrow T1 T2) ->
  exists T e, v = exp_abs T e.
Proof.
  intros v T1 T2 Hv Ht. destruct (typing_shape _ _ _ Ht) as [S1 [_ S3]].
  inversion Hv; subst; eauto.
  - destruct (S1 eq_refl); discriminate.
  - destruct (S3 _ _ eq_refl) as [[? ?] | ?]; discriminate.
Qed.

Lemma canon_mu : forall v A, value v -> typing nil v (typ_mu A) ->
  exists T v', v = exp_fold T v' /\ type T /\ value v'.
Proof.
  intros v A Hv Ht. destruct (typing_shape _ _ _ Ht) as [S1 [S2 _]].
  inversion Hv; subst; eauto.
  - destruct (S2 _ _ eq_refl) as [[? [? ?]] | ?]; discriminate.
  - destruct (S1 eq_refl); discriminate.
Qed.

Theorem preservation : forall e e' T,
    typing nil e T ->
    step e e' ->
    typing nil e' T.
Proof.
  intros e e' T Ht. remember nil as G. revert e'.
  induction Ht; intros e' Hs; subst.
  - inversion Hs.
  - inversion Hs.
  - inversion Hs.
  - inversion Hs; subst.
    + eapply inv_abs; eauto. apply value_expr; auto.
    + eapply typing_app; eauto.
    + eapply typing_app; eauto.
  - inversion Hs; subst. constructor; auto.
  - inversion Hs; subst.
    + eapply inv_fold; eauto.
    + constructor; auto.
  - eapply typing_sub; eauto.
Qed.

Theorem progress : forall e T,
  typing empty e T ->
  value e \/ exists e', step e e'.
Proof.
  intros e T Ht. remember nil as G.
  induction Ht; subst.
  - left; constructor.
  - inversion H0.
  - left. constructor. eapply typing_expr. eapply typing_abs; eauto.
  - right. destruct IHHt1 as [Hv1 | [e1' Hs1]]; auto.
    + destruct IHHt2 as [Hv2 | [e2' Hs2]]; auto.
      * destruct (canon_arrow _ _ _ Hv1 Ht1) as [T [e0 ?]]; subst.
        exists (open_ee e0 e2). constructor; auto. inversion Hv1; auto.
      * exists (exp_app e1 e2'). constructor; auto.
    + exists (exp_app e1' e2). constructor; auto. eapply typing_expr; eauto.
  - destruct IHHt as [Hv | [e' Hs]]; auto.
    + left. constructor; auto. eapply WFS_type; eauto.
    + right. exists (exp_fold (typ_mu A) e'). constructor; auto. eapply WFS_type; eauto.
  - assert (type (typ_mu T)) by (eapply WFS_type; eapply typing_WFS; eauto).
    right. destruct IHHt as [Hv | [e' Hs]]; auto.
    + destruct (canon_mu _ _ Hv Ht) as [T0 [v' [? [? ?]]]]; subst.
      exists v'. constructor; auto.
    + exists (exp_unfold (typ_mu T) e'). constructor; auto.
  - auto.
Qed.
