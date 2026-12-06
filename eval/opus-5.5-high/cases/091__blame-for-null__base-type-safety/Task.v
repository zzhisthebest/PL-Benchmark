From Stdlib Require Import Bool.
Require Import Definitions.

From Stdlib Require Import Arith Lia List.
Require Import Metalib.Metatheory.

(** * Local closure via degrees *)

Fixpoint lcb (k : nat) (t : trm) : Prop :=
  match t with
  | t_var_b n => n < k
  | t_var_f _ => True
  | t_null => True
  | t_abs _ s => lcb (S k) s
  | t_app s1 s2 => lcb k s1 /\ lcb k s2
  | t_app_safe f s1 s2 => lcb k f /\ lcb k s1 /\ lcb k s2
  | t_cast s _ _ _ => lcb k s
  end.

Fixpoint tsize (t : trm) : nat :=
  match t with
  | t_var_b _ => 1
  | t_var_f _ => 1
  | t_null => 1
  | t_abs _ s => S (tsize s)
  | t_app s1 s2 => S (tsize s1 + tsize s2)
  | t_app_safe f s1 s2 => S (tsize f + tsize s1 + tsize s2)
  | t_cast s _ _ _ => S (tsize s)
  end.

Lemma lcb_mono : forall t k k', lcb k t -> k <= k' -> lcb k' t.
Proof.
  induction t; simpl; intros k k' H Hle; intuition eauto with arith; try lia.
Qed.

Lemma lcb_open_id : forall t k w, lcb k t -> open_trm_wrt_trm_rec k w t = t.
Proof.
  induction t; simpl; intros k w H; try reflexivity.
  - destruct (lt_eq_lt_dec n k) as [[|]|]; auto; lia.
  - f_equal; auto.
  - destruct H; f_equal; auto.
  - destruct H as [? []]; f_equal; auto.
  - f_equal; auto.
Qed.

Lemma lcb_open_inv : forall t k u, lcb k (open_trm_wrt_trm_rec k u t) -> lcb (S k) t.
Proof.
  induction t; simpl; intros k u H; intuition eauto.
  destruct (lt_eq_lt_dec n k) as [[|]|]; simpl in H; lia.
Qed.

Lemma lcb_open : forall t k y, lcb (S k) t -> lcb k (open_trm_wrt_trm_rec k (t_var_f y) t).
Proof.
  induction t; simpl; intros k z H; intuition eauto.
  destruct (lt_eq_lt_dec n k) as [[|]|]; simpl; auto; lia.
Qed.

Lemma tsize_open : forall t k x, tsize (open_trm_wrt_trm_rec k (t_var_f x) t) = tsize t.
Proof.
  induction t; simpl; intros; auto.
  destruct (lt_eq_lt_dec n k) as [[|]|]; simpl; auto.
Qed.

Lemma lc_lcb : forall t, lc_trm t -> lcb 0 t.
Proof.
  induction 1; simpl; intuition.
  eapply lcb_open_inv. apply (H0 (proj1_sig (atom_fresh empty))).
Qed.

Lemma lcb_lc_n : forall n t, tsize t <= n -> lcb 0 t -> lc_trm t.
Proof.
  induction n; intros t Hs H; destruct t; simpl in *; try lia;
    intuition (constructor; auto; try (apply IHn; auto; lia)).
  intros x. apply IHn.
  - unfold open_trm_wrt_trm. rewrite tsize_open. lia.
  - apply lcb_open; auto.
Qed.

Lemma lcb_lc : forall t, lcb 0 t -> lc_trm t.
Proof. intros. eapply lcb_lc_n; eauto. Qed.

Lemma lc_open_id : forall u k w, lc_trm u -> open_trm_wrt_trm_rec k w u = u.
Proof.
  intros. apply lcb_open_id. eapply lcb_mono. apply lc_lcb; auto. lia.
Qed.

(** * Free variables and substitution *)

Fixpoint fv (t : trm) : atoms :=
  match t with
  | t_var_b _ => empty
  | t_var_f x => singleton x
  | t_null => empty
  | t_abs _ s => fv s
  | t_app s1 s2 => fv s1 `union` fv s2
  | t_app_safe f s1 s2 => fv f `union` fv s1 `union` fv s2
  | t_cast s _ _ _ => fv s
  end.

Fixpoint subst (u : trm) (x : atom) (t : trm) : trm :=
  match t with
  | t_var_b n => t_var_b n
  | t_var_f y => if x == y then u else t_var_f y
  | t_null => t_null
  | t_abs T s => t_abs T (subst u x s)
  | t_app s1 s2 => t_app (subst u x s1) (subst u x s2)
  | t_app_safe f s1 s2 => t_app_safe (subst u x f) (subst u x s1) (subst u x s2)
  | t_cast s V p T => t_cast (subst u x s) V p T
  end.

Lemma subst_fresh : forall t u x, x `notin` fv t -> subst u x t = t.
Proof.
  induction t; simpl; intros; try f_equal; auto.
  destruct (x0 == x); subst; auto. fsetdec.
Qed.

Lemma subst_open_rec : forall t u x k w, lc_trm u ->
  subst u x (open_trm_wrt_trm_rec k w t) =
  open_trm_wrt_trm_rec k (subst u x w) (subst u x t).
Proof.
  induction t; simpl; intros; try (f_equal; auto).
  - destruct (lt_eq_lt_dec n k) as [[|]|]; simpl; auto.
  - destruct (x0 == x); simpl; auto. rewrite lc_open_id; auto.
Qed.

Lemma subst_open_var : forall t u x y, x <> y -> lc_trm u ->
  open_trm_wrt_trm (subst u x t) (t_var_f y) = subst u x (open_trm_wrt_trm t (t_var_f y)).
Proof.
  intros. unfold open_trm_wrt_trm. rewrite subst_open_rec; auto. simpl.
  destruct (x == y); try contradiction; auto.
Qed.

Lemma subst_intro : forall t u x, x `notin` fv t ->
  open_trm_wrt_trm t u = subst u x (open_trm_wrt_trm t (t_var_f x)).
Proof.
  intros. unfold open_trm_wrt_trm.
  assert (forall k, open_trm_wrt_trm_rec k u t =
    subst u x (open_trm_wrt_trm_rec k (t_var_f x) t)); auto.
  induction t; simpl in *; intros k; try (f_equal; auto).
  - destruct (lt_eq_lt_dec n k) as [[|]|]; simpl; auto.
    destruct (x == x); try contradiction; auto.
  - destruct (x == x0); subst; auto. fsetdec.
Qed.

(** * Typing infrastructure *)

Lemma typing_uniq : forall G t T, typing G t T -> uniq G.
Proof.
  induction 1; auto.
  pick fresh x for L. specialize (H0 x Fr). inversion H0; auto.
Qed.

Lemma typing_lc : forall G t T, typing G t T -> lc_trm t.
Proof.
  induction 1; try constructor; auto.
  intros y. pick fresh x for L. specialize (H0 x Fr).
  apply lcb_lc. apply lcb_open. eapply lcb_open_inv. apply lc_lcb. exact H0.
Qed.

Lemma typing_weaken : forall F E G t T,
  typing (F ++ G) t T -> uniq (F ++ E ++ G) -> typing (F ++ E ++ G) t T.
Proof.
  intros F E G t T H. remember (F ++ G) as G0. revert F HeqG0.
  induction H; intros F0 Heq Hu; subst; eauto using typing.
  apply typing_abs with (L := L `union` dom (F0 ++ E ++ G)). intros x Fr.
  apply (H0 x ltac:(auto) (x ~ V ++ F0)); auto.
  simpl_env. solve_uniq.
Qed.

Lemma typing_subst : forall F x U G t T u,
  typing (F ++ x ~ U ++ G) t T -> typing G u U -> typing (F ++ G) (subst u x t) T.
Proof.
  intros F x U G t T u H. remember (F ++ x ~ U ++ G) as G0. revert F HeqG0.
  induction H; intros F0 Heq Hu; subst; simpl; eauto using typing, uniq_remove_mid.
  - destruct (x == x0); subst.
    + assert (T = U) by (eapply binds_mid_eq; eauto). subst.
      apply (typing_weaken nil); simpl; auto. eapply uniq_remove_mid; eauto.
    + constructor. eapply uniq_remove_mid; eauto. eapply binds_remove_mid; eauto.
  - apply typing_abs with (L := L `union` singleton x `union` dom (F0 ++ G)).
    intros y Fr. rewrite subst_open_var; auto.
    + apply (H0 y ltac:(auto) (y ~ V ++ F0)); auto.
    + eapply typing_lc; eauto.
Qed.

Lemma typing_open : forall G V s T u,
  typing G (t_abs V s) (typ_mod_arrow mod_non_nullable V T) ->
  typing G u V -> typing G (open_trm_wrt_trm s u) T.
Proof.
  intros. inversion H; subst.
  pick fresh x for (L `union` fv s).
  rewrite (subst_intro s u x); auto.
  apply (typing_subst nil x V G); simpl; auto.
  match goal with Hb : forall y, y `notin` L -> _ |- _ => apply Hb; auto end.
Qed.

Lemma norm_typing : forall v v', norm v v' -> forall G M A B,
  typing G v (typ_mod_arrow M A B) -> typing G v' (typ_mod_arrow mod_non_nullable A B).
Proof.
  induction 1; intros G M A B Ht; inversion Ht; subst; auto.
  match goal with Hc : compat (typ_mod_arrow _ _ _) (typ_mod_arrow _ _ _) |- _ => inversion Hc; subst end.
  econstructor. eapply IHnorm; eauto. constructor; auto.
Qed.

(** * Preservation *)

Ltac use_ih :=
  match goal with
  | IH : forall G T, typing G ?t T -> _, H : typing _ ?t _ |- _ =>
      destruct (IH _ _ H) as [[? Hc] | [? [Hc ?]]];
      [discriminate Hc | injection Hc; intros; subst]
  end.

Theorem preservation : forall G t r T,
  typing G t T ->
  step t r ->
  (exists p, r = r_blame p) \/
  (exists u, r = r_term u /\ typing G u T).
Proof.
  intros G t r T Ht Hs. revert G T Ht.
  induction Hs; intros G T0 Ht; try (left; eexists; reflexivity);
    inversion Ht; subst; right;
    try (use_ih; eexists; split; [reflexivity | eauto using typing]; fail);
    try (eexists; split; [reflexivity | eauto using typing]; fail).
  - match goal with Hc : typing _ (t_abs _ _) _ |- _ => inversion Hc; subst end.
    eexists; split; [reflexivity|]. eapply typing_open; eauto.
  - eexists; split; [reflexivity|]. eapply typing_app with (M := mod_non_nullable); eauto.
    eapply norm_typing; eauto. discriminate.
  - match goal with Hc : typing _ (t_cast _ _ _ _) _ |- _ => inversion Hc; subst end.
    match goal with Hc : compat (typ_mod_arrow _ _ _) (typ_mod_arrow _ _ _) |- _ => inversion Hc; subst end.
    eexists; split; [reflexivity|].
    econstructor; eauto. econstructor; eauto. econstructor; eauto.
  - eexists; split; [reflexivity|]. eapply typing_app with (M := mod_non_nullable); eauto.
    eapply norm_typing; eauto. discriminate.
Qed.

(** * Progress *)

Lemma val_null_or_abs : forall v G T, Is_true (is_val_of_trm v) -> typing G v T ->
  isnull v \/ isabs v.
Proof.
  induction v; simpl; intros G T0 Hv Ht; try contradiction.
  - left; constructor.
  - right; constructor. eapply typing_lc; eauto.
  - inversion Ht; subst. edestruct IHv; eauto using isnull, isabs.
Qed.

Lemma isabs_arrow : forall v, isabs v -> forall G T, typing G v T ->
  exists M A B, T = typ_mod_arrow M A B.
Proof.
  induction 1; intros G T0 Ht; inversion Ht as [| | | | |? ? ? ? ? Hty Hcp]; subst; eauto.
  destruct (IHisabs _ _ Hty) as [M [A [B ?]]]; subst.
  inversion Hcp; subst; eauto.
Qed.

Lemma isabs_norm : forall v, isabs v -> forall G T, typing G v T ->
  exists v', norm v v' /\ Is_true (is_val_of_trm v').
Proof.
  induction 1; intros G T0 Ht.
  - exists (t_abs T t); split; simpl; auto. constructor; auto.
  - inversion Ht as [| | | | |? ? ? ? ? Hty Hcp]; subst.
    destruct (isabs_arrow _ H _ _ Hty) as [M [A [B ?]]]; subst.
    inversion Hcp; subst.
    destruct (IHisabs _ _ Hty) as [v' [Hn Hv]].
    eexists; split. constructor; eauto. simpl; auto.
Qed.

Lemma neglabel_ex : forall p, exists p', neglabel p p'.
Proof. destruct p; eexists; constructor. Qed.

Lemma isnull_unwrap : forall v, isnull v -> forall G M A B,
  typing G v (typ_mod_arrow M A B) -> M <> mod_safe -> exists p, unwrap v p.
Proof.
  induction 1; intros G M A B Ht HM; inversion Ht as [| | | | |? ? ? ? ? Hty Hcp]; subst.
  assert (lc_trm v) by (eapply typing_lc; eauto).
  destruct (neglabel_ex p) as [p' Hp'].
  destruct V as [|M1 V1 V2].
  - inversion Hcp; subst. destruct M; try congruence; eauto using unwrap.
  - destruct M1.
    + destruct (IHisnull _ _ _ _ Hty) as [q ?]; try discriminate.
      destruct M; try congruence; eauto using unwrap.
    + destruct M; try congruence; eauto using unwrap.
    + destruct (IHisnull _ _ _ _ Hty) as [q ?]; try discriminate. eauto using unwrap.
Qed.

Lemma typing_null_inv : forall G M A B, typing G t_null (typ_mod_arrow M A B) -> False.
Proof. intros. inversion H. Qed.

Theorem progress : forall t T,
  typing nil t T ->
  (exists u, step t u) \/ Is_true (is_val_of_trm t).
Proof.
  intros t T Ht. remember (@nil (atom * typ)) as G. revert HeqG.
  induction Ht; intros HeqG; subst; simpl; auto.
  - left. assert (lc_trm s) by (eapply typing_lc; eauto).
    assert (lc_trm t) by (eapply typing_lc; eauto).
    destruct IHHt1 as [[r Hr] | Hv1]; auto.
    { destruct r; eauto using step. }
    destruct IHHt2 as [[r Hr] | Hv2]; auto.
    { destruct r; eauto using step. }
    destruct (val_null_or_abs _ _ _ Hv1 Ht1) as [Hn | Ha].
    + destruct (isnull_unwrap _ Hn _ _ _ _ Ht1 H) as [p ?]. eauto using step.
    + destruct (isabs_norm _ Ha _ _ Ht1) as [v' [? ?]]. eauto using step.
  - left. assert (lc_trm f) by (eapply typing_lc; eauto).
    assert (lc_trm s) by (eapply typing_lc; eauto).
    assert (lc_trm t) by (eapply typing_lc; eauto).
    destruct IHHt1 as [[r Hr] | Hv1]; auto.
    { destruct r; eauto using step. }
    destruct (val_null_or_abs _ _ _ Hv1 Ht1) as [Hn | Ha].
    + eauto using step.
    + destruct (isabs_norm _ Ha _ _ Ht1) as [v' [? ?]]. eauto using step.
  - destruct IHHt as [[r Hr] | Hv]; auto.
    left. destruct r; eauto using step.
Qed.
