From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
Require Import Definitions.
Require Import Metalib.Metatheory.
From Stdlib Require Import List.

(** Auxiliary definitions *)

Fixpoint fv_trm (t:trm) : atoms :=
  match t with
  | t_var_b _ => empty
  | t_var_f x => singleton x
  | t_null => empty
  | t_abs _ s => fv_trm s
  | t_app s t => fv_trm s `union` fv_trm t
  | t_app_safe f s t => fv_trm f `union` fv_trm s `union` fv_trm t
  | t_cast s _ _ _ => fv_trm s
  end.

Fixpoint subst_trm (x:atom) (v:trm) (t:trm) : trm :=
  match t with
  | t_var_b n => t_var_b n
  | t_var_f y => if y == x then v else t_var_f y
  | t_null => t_null
  | t_abs T s => t_abs T (subst_trm x v s)
  | t_app s t => t_app (subst_trm x v s) (subst_trm x v t)
  | t_app_safe f s t => t_app_safe (subst_trm x v f) (subst_trm x v s) (subst_trm x v t)
  | t_cast s V p T => t_cast (subst_trm x v s) V p T
  end.

Fixpoint size_trm (t:trm) : nat :=
  match t with
  | t_var_b _ => 1
  | t_var_f _ => 1
  | t_null => 1
  | t_abs _ s => S (size_trm s)
  | t_app s t => S (size_trm s + size_trm t)
  | t_app_safe f s t => S (size_trm f + size_trm s + size_trm t)
  | t_cast s _ _ _ => S (size_trm s)
  end.

(** [cl k t]: all loose bound variables of [t] are below [k]. *)
Fixpoint cl (k:nat) (t:trm) : Prop :=
  match t with
  | t_var_b n => n < k
  | t_var_f _ => True
  | t_null => True
  | t_abs _ s => cl (S k) s
  | t_app s t => cl k s /\ cl k t
  | t_app_safe f s t => cl k f /\ cl k s /\ cl k t
  | t_cast s _ _ _ => cl k s
  end.

Lemma cl_open : forall t k z,
  cl k (open_trm_wrt_trm_rec k (t_var_f z) t) <-> cl (S k) t.
Proof.
  induction t; intros k z; simpl.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; split; intros; try lia; auto.
  - tauto.
  - tauto.
  - apply IHt.
  - rewrite IHt1, IHt2. tauto.
  - rewrite IHt1, IHt2, IHt3. tauto.
  - apply IHt.
Qed.
Lemma size_open : forall t k z,
  size_trm (open_trm_wrt_trm_rec k (t_var_f z) t) = size_trm t.
Proof.
  induction t; intros k z; simpl.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
  - auto.
  - auto.
  - rewrite IHt; auto.
  - rewrite IHt1, IHt2; auto.
  - rewrite IHt1, IHt2, IHt3; auto.
  - rewrite IHt; auto.
Qed.

Lemma cl_lc_n : forall n t, size_trm t <= n -> cl 0 t -> lc_trm t.
Proof.
  induction n; intros t Hs Hc.
  - destruct t; simpl in Hs; lia.
  - destruct t; simpl in Hs, Hc.
    + lia.
    + constructor.
    + constructor.
    + constructor. intros x.
      apply IHn.
      * unfold open_trm_wrt_trm. rewrite size_open. lia.
      * unfold open_trm_wrt_trm. apply cl_open. auto.
    + destruct Hc. constructor; apply IHn; auto; lia.
    + destruct Hc as [? [? ?]]. constructor; apply IHn; auto; lia.
    + constructor. apply IHn; auto; lia.
Qed.

Lemma typing_cl : forall G t T, typing G t T -> cl 0 t.
Proof.
  induction 1; simpl; try exact I.
  - destruct (atom_fresh L) as [x Hx].
    specialize (H0 x Hx).
    unfold open_trm_wrt_trm in H0.
    apply cl_open in H0. auto.
  - split; auto.
  - repeat split; auto.
  - repeat split; auto.
Qed.

Lemma typing_lc : forall G t T, typing G t T -> lc_trm t.
Proof.
  intros. eapply cl_lc_n; [ | eapply typing_cl; eauto ]. eauto.
Qed.

Lemma cl_open_rec_id : forall t j k w,
  cl j t -> j <= k -> open_trm_wrt_trm_rec k w t = t.
Proof.
  induction t; intros j k w Hc Hj; simpl in *; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; auto; lia.
  - erewrite IHt; eauto. lia.
  - destruct Hc. erewrite IHt1, IHt2; eauto.
  - destruct Hc as [? [? ?]]. erewrite IHt1, IHt2, IHt3; eauto.
  - erewrite IHt; eauto.
Qed.

Lemma subst_open_var : forall t k z y v,
  y <> z -> cl 0 v ->
  subst_trm z v (open_trm_wrt_trm_rec k (t_var_f y) t) =
  open_trm_wrt_trm_rec k (t_var_f y) (subst_trm z v t).
Proof.
  induction t; intros k z y v Hne Hc; simpl; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
    destruct (y == z); congruence.
  - destruct (x == z); simpl.
    + symmetry. eapply cl_open_rec_id; eauto. lia.
    + auto.
  - rewrite IHt; auto.
  - rewrite IHt1, IHt2; auto.
  - rewrite IHt1, IHt2, IHt3; auto.
  - rewrite IHt; auto.
Qed.

Lemma subst_intro : forall t k z v,
  z `notin` fv_trm t ->
  open_trm_wrt_trm_rec k v t = subst_trm z v (open_trm_wrt_trm_rec k (t_var_f z) t).
Proof.
  induction t; intros k z v Hn; simpl in *; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
    destruct (z == z); congruence.
  - destruct (x == z); auto. subst. exfalso. apply Hn. fsetdec.
  - rewrite <- IHt; auto.
  - rewrite <- IHt1, <- IHt2; auto.
  - rewrite <- IHt1, <- IHt2, <- IHt3; auto.
  - rewrite <- IHt; auto.
Qed.

Lemma typing_weaken : forall G0 t T, typing G0 t T ->
  forall E F G, G0 = E ++ G -> uniq (E ++ F ++ G) -> typing (E ++ F ++ G) t T.
Proof.
  induction 1; intros E F G' HG Hu; subst.
  - apply typing_var; auto using binds_weaken.
  - apply typing_null; auto.
  - apply typing_abs with (L := L `union` dom (E ++ F ++ G')).
    intros y Hy.
    apply (H0 y ltac:(auto) (y ~ V ++ E) F G' eq_refl).
    apply uniq_push; auto.
  - eapply typing_app; eauto.
  - eapply typing_safe_app; eauto.
  - eapply typing_cast; eauto.
Qed.

Lemma typing_subst : forall G0 w T, typing G0 w T ->
  forall E x V G v, G0 = E ++ x ~ V ++ G -> typing G v V ->
  typing (E ++ G) (subst_trm x v w) T.
Proof.
  induction 1; intros E x0 V0 G' v HG Hv; subst; simpl.
  - destruct (x == x0).
    + subst.
      assert (T = V0) by exact (binds_mid_eq _ x0 T V0 G' E H0 H).
      subst.
      apply (typing_weaken G' v V0 Hv nil E G' eq_refl).
      exact (uniq_remove_mid _ E (x0 ~ V0) G' H).
    + apply typing_var.
      * exact (uniq_remove_mid _ E (x0 ~ V0) G' H).
      * exact (binds_remove_mid _ x x0 T V0 E G' H0 n).
  - apply typing_null. exact (uniq_remove_mid _ E (x0 ~ V0) G' H).
  - apply typing_abs with (L := L `union` singleton x0).
    intros y Hy.
    unfold open_trm_wrt_trm.
    rewrite <- (subst_open_var s 0 x0 y v); [ | auto | exact (typing_cl _ _ _ Hv) ].
    apply (H0 y ltac:(auto) (y ~ V ++ E) x0 V0 G' v eq_refl Hv).
  - eapply typing_app; [ eapply IHtyping1 | | eapply IHtyping2 ]; eauto.
  - eapply typing_safe_app; [ eapply IHtyping1 | | eapply IHtyping2 | eapply IHtyping3 ]; eauto.
  - eapply typing_cast; [ eapply IHtyping | ]; eauto.
Qed.

Lemma typing_open : forall L G V s T v,
  (forall x, x `notin` L -> typing (x ~ V ++ G) (open_trm_wrt_trm s (t_var_f x)) T) ->
  typing G v V ->
  typing G (open_trm_wrt_trm s v) T.
Proof.
  intros L G V s T v H Hv.
  destruct (atom_fresh (L `union` fv_trm s)) as [x Hx].
  assert (Hty := H x ltac:(auto)).
  unfold open_trm_wrt_trm in *.
  rewrite (subst_intro s 0 x v) by auto.
  apply (typing_subst _ _ _ Hty nil x V G v eq_refl Hv).
Qed.

Ltac inv_compat := match goal with H : compat _ _ |- _ => inversion H; subst end.

Lemma norm_typing : forall v v', norm v v' ->
  forall G M A B, typing G v (typ_mod_arrow M A B) ->
  typing G v' (typ_mod_arrow mod_non_nullable A B).
Proof.
  induction 1; intros G M0 A B Ht.
  - inversion Ht; subst. assumption.
  - inversion Ht; subst.
    inv_compat.
    apply typing_cast.
    + eapply IHnorm; eauto.
    + constructor; auto.
Qed.

Lemma norm_val : forall v v', norm v v' -> Is_true (is_val_of_trm v').
Proof.
  induction 1; simpl; auto.
Qed.

Lemma val_null : forall v G, typing G v typ_null -> Is_true (is_val_of_trm v) -> isnull v.
Proof.
  induction v; intros G Ht Hv; simpl in Hv; try contradiction.
  - constructor.
  - inversion Ht.
  - inversion Ht; subst.
    inv_compat.
    constructor. eapply IHv; eauto.
Qed.

Lemma val_arrow : forall v G M A B, typing G v (typ_mod_arrow M A B) ->
  Is_true (is_val_of_trm v) -> isnull v \/ isabs v.
Proof.
  induction v; intros G M0 A B Ht Hv; simpl in Hv; try contradiction.
  - inversion Ht.
  - right. constructor. eapply typing_lc; eauto.
  - inversion Ht; subst.
    inv_compat.
    + left. constructor. eapply val_null; eauto.
    + destruct (IHv G _ _ _ ltac:(eassumption) Hv) as [?|?]; [left|right]; constructor; auto.
Qed.

Lemma isabs_not_null : forall v, isabs v -> forall G, typing G v typ_null -> False.
Proof.
  induction 1; intros G Ht; inversion Ht; subst.
  inv_compat. eapply IHisabs; eauto.
Qed.

Lemma norm_exists : forall v, isabs v -> forall G M A B,
  typing G v (typ_mod_arrow M A B) -> exists v', norm v v'.
Proof.
  induction 1; intros G M0 A0 B0 Ht.
  - eexists. constructor. auto.
  - inversion Ht; subst.
    inv_compat.
    + exfalso. eapply isabs_not_null; eauto.
    + destruct (IHisabs _ _ _ _ ltac:(eassumption)) as [v' Hn].
      eexists. constructor. eauto.
Qed.

Lemma unwrap_exists : forall v, isnull v -> forall G M A B,
  typing G v (typ_mod_arrow M A B) -> M <> mod_safe -> exists p, unwrap v p.
Proof.
  induction 1; intros G M0 A0 B0 Ht Hm.
  - inversion Ht.
  - inversion Ht; subst.
    assert (Hlc : lc_trm v) by (eapply typing_lc; eauto).
    inv_compat.
    + (* source null *)
      destruct M0; try congruence.
      destruct p; eexists; apply unwrap_null_bang; auto; constructor.
    + assert (Hn : exists p', neglabel p p') by (destruct p; eexists; constructor).
      destruct Hn as [p' Hn].
      destruct M1; destruct M0; try congruence;
      first
        [ (eexists; apply unwrap_bang_hash; auto; fail)
        | (eexists; apply unwrap_question_hash; auto; fail)
        | (eexists; apply unwrap_question_bang; eauto; fail)
        | (destruct (IHisnull _ _ _ _ ltac:(eassumption)) as [p'' ?]; [congruence|];
           first [ (eexists; apply unwrap_bang_bang; eauto; fail)
                 | (eexists; apply unwrap_hash; eauto; fail) ]) ].
Qed.

Theorem preservation : forall G t r T,
  typing G t T ->
  step t r ->
  (exists p, r = r_blame p) \/
  (exists u, r = r_term u /\ typing G u T).
Proof.
  intros G t r T Ht Hs. revert G T Ht.
  induction Hs; intros G T0 Ht; inversion Ht; subst.
  - (* cast ctx *)
    destruct (IHHs _ _ ltac:(eassumption)) as [[p0 Hp]|[u [Hu Hty]]].
    + discriminate.
    + injection Hu as Hu. subst. right. eexists. split; [reflexivity|].
      eapply typing_cast; eauto.
  - (* cast err *)
    destruct (IHHs _ _ ltac:(eassumption)) as [[p0 Hp]|[u [Hu Hty]]].
    + left. eexists. reflexivity.
    + discriminate.
  - (* app *)
    match goal with H : typing _ (t_abs _ _) _ |- _ => inversion H; subst end.
    right. eexists. split; [reflexivity|].
    eapply typing_open; eauto.
  - (* app ctxL *)
    destruct (IHHs _ _ ltac:(eassumption)) as [[p0 Hp]|[u [Hu Hty]]].
    + discriminate.
    + injection Hu as Hu. subst. right. eexists. split; [reflexivity|].
      eapply typing_app; eauto.
  - (* app ctxR *)
    destruct (IHHs _ _ ltac:(eassumption)) as [[p0 Hp]|[u [Hu Hty]]].
    + discriminate.
    + injection Hu as Hu. subst. right. eexists. split; [reflexivity|].
      eapply typing_app; eauto.
  - (* app errL *)
    destruct (IHHs _ _ ltac:(eassumption)) as [[p0 Hp]|[u [Hu Hty]]].
    + left. eexists. reflexivity.
    + discriminate.
  - (* app errR *)
    destruct (IHHs _ _ ltac:(eassumption)) as [[p0 Hp]|[u [Hu Hty]]].
    + left. eexists. reflexivity.
    + discriminate.
  - (* app fail *)
    left. eexists. reflexivity.
  - (* app norm *)
    right. eexists. split; [reflexivity|].
    eapply typing_app with (M := mod_non_nullable); [ | discriminate | eassumption ].
    eapply norm_typing; eauto.
  - (* app cast *)
    match goal with H : typing _ (t_cast _ _ _ _) _ |- _ => inversion H; subst end.
    inv_compat.
    match goal with H : compat (typ_mod_arrow _ _ _) (typ_mod_arrow _ _ _) |- _ => inversion H; subst end.
    right. eexists. split; [reflexivity|].
    eapply typing_cast; [ | assumption ].
    eapply typing_app with (M := mod_non_nullable); [ eassumption | discriminate | ].
    eapply typing_cast; eauto.
  - (* safe app null *)
    right. eexists. split; [reflexivity|]. assumption.
  - (* safe app norm *)
    right. eexists. split; [reflexivity|].
    eapply typing_app with (M := mod_non_nullable); [ | discriminate | eassumption ].
    eapply norm_typing; eauto.
  - (* safe app ctxL *)
    destruct (IHHs _ _ ltac:(eassumption)) as [[p0 Hp]|[u [Hu Hty]]].
    + discriminate.
    + injection Hu as Hu. subst. right. eexists. split; [reflexivity|].
      eapply typing_safe_app; eauto.
  - (* safe app errL *)
    destruct (IHHs _ _ ltac:(eassumption)) as [[p0 Hp]|[u [Hu Hty]]].
    + left. eexists. reflexivity.
    + discriminate.
Qed.

Theorem progress : forall t T,
  typing nil t T ->
  (exists u, step t u) \/ Is_true (is_val_of_trm t).
Proof.
  intros t T H. remember (@nil (atom * typ)) as G eqn:HG.
  induction H; subst G.
  - exfalso. inversion H0.
  - right. exact I.
  - right. exact I.
  - (* app *)
    pose proof (typing_lc _ _ _ H) as Hlcs.
    pose proof (typing_lc _ _ _ H1) as Hlct.
    destruct (IHtyping1 eq_refl) as [[r Hs]|Hvs].
    + left. destruct r.
      * eexists. apply step_app_ctxL; eauto.
      * eexists. apply step_app_errL; eauto.
    + destruct (IHtyping2 eq_refl) as [[r Ht]|Hvt].
      * left. destruct r.
        -- eexists. apply step_app_ctxR; eauto.
        -- eexists. apply step_app_errR; eauto.
      * left. destruct (val_arrow _ _ _ _ _ H Hvs) as [Hn|Ha].
        -- destruct (unwrap_exists _ Hn _ _ _ _ H H0) as [p Hu].
           eexists. eapply step_app_fail; eauto.
        -- destruct (norm_exists _ Ha _ _ _ _ H) as [v' Hn].
           eexists. eapply step_app_norm with (v' := v'); eauto using norm_val. 
  - (* safe app *)
    pose proof (typing_lc _ _ _ H) as Hlcf.
    pose proof (typing_lc _ _ _ H1) as Hlcs.
    pose proof (typing_lc _ _ _ H2) as Hlct.
    destruct (IHtyping1 eq_refl) as [[r Hs]|Hvs].
    + left. destruct r.
      * eexists. apply step_safe_app_ctxL; eauto.
      * eexists. apply step_safe_app_errL; eauto.
    + left. destruct (val_arrow _ _ _ _ _ H Hvs) as [Hn|Ha].
      * eexists. eapply step_safe_app_null; eauto.
      * destruct (norm_exists _ Ha _ _ _ _ H) as [v' Hn].
        eexists. eapply step_safe_app_norm with (v' := v'); eauto using norm_val.
  - (* cast *)
    destruct (IHtyping eq_refl) as [[r Hs]|Hvs].
    + left. destruct r.
      * eexists. apply step_cast_ctx; eauto.
      * eexists. apply step_cast_err; eauto.
    + right. simpl. exact Hvs.
Qed.
