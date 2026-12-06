Require Import Metalib.Metatheory.

Require Import syntax_ott rules_inf Infrastructure rules_inf2.

Require Import Coq.Strings.String.

Fixpoint erase_anno (e:exp) : dexp :=
  match e with
  | (e_var_b nat) => de_var_b nat
  | (e_var_f x) => de_var_f x
  | e_top => de_top
  | (e_lit i5) => de_lit i5
  | (e_abs A e B) => de_abs (erase_anno e)
  | (e_fixpoint e A) => de_fixpoint (erase_anno e)
  | (e_app e1 e2) => de_app (erase_anno e1) (erase_anno e2)
  | (e_merge e1 e2) => de_merge (erase_anno e1) (erase_anno e2)
  | (e_anno e A) => erase_anno e
  end.

Notation "| e |" := (erase_anno e) (at level 30, e at level 39).

From Stdlib Require Import Lia.
Lemma ra_erase_open_rec : forall e u k,
    erase_anno (open_exp_wrt_exp_rec k u e) =
    open_dexp_wrt_dexp_rec k (erase_anno u) (erase_anno e).
Proof.
  induction e; intros u k; simpl; try congruence.
  destruct (lt_eq_lt_dec n k) as [[]|]; reflexivity.
Qed.

Lemma ra_erase_open : forall e u,
    erase_anno (open_exp_wrt_exp e u) =
    open_dexp_wrt_dexp (erase_anno e) (erase_anno u).
Proof.
  intros. unfold open_exp_wrt_exp, open_dexp_wrt_dexp. apply ra_erase_open_rec.
Qed.

Lemma ra_lc_erase : forall e, lc_exp e -> lc_dexp (erase_anno e).
Proof.
  intros e H; induction H; simpl; try constructor; auto;
  intros x; specialize (H0 x); rewrite ra_erase_open in H0; exact H0.
Qed.

Lemma ra_value_erase : forall v, value v -> DValue (erase_anno v).
Proof.
  intros v H; induction H; simpl; constructor; auto.
  apply ra_lc_erase in H. exact H.
Qed.

Lemma ra_value_lc : forall v, value v -> lc_exp v.
Proof. intros v H; induction H; auto; constructor; auto. Qed.

Lemma ra_tred_value : forall v A v', TypedReduce v A v' -> value v -> value v'.
Proof.
  intros v A v' H; induction H; intros Hv; try solve [constructor].
  - constructor. constructor. intros x. unfold open_exp_wrt_exp. simpl. constructor.
  - constructor. inversion H; subst. constructor. auto.
  - inversion Hv; subst; auto.
  - inversion Hv; subst; auto.
  - constructor; auto.
Qed.

Lemma ra_star_trans : forall a b c, a ->>* b -> b ->>* c -> a ->>* c.
Proof.
  intros a b c H; induction H; intros; auto.
  eapply star_step; eauto.
Qed.

Lemma ra_star_one : forall a b, DunfieldStep a b -> a ->>* b.
Proof. intros. eapply star_step; eauto. apply star_refl. Qed.

Lemma ra_star_app_l : forall a b e2, lc_dexp e2 -> a ->>* b ->
    de_app a e2 ->>* de_app b e2.
Proof.
  intros a b e2 Hl H; induction H. apply star_refl.
  eapply star_step; eauto. constructor; auto.
Qed.

Lemma ra_star_app_r : forall a b v1, DValue v1 -> a ->>* b ->
    de_app v1 a ->>* de_app v1 b.
Proof.
  intros a b v1 Hl H; induction H. apply star_refl.
  eapply star_step; eauto. constructor; auto.
Qed.

Lemma ra_star_merge_l : forall a b e2, lc_dexp e2 -> a ->>* b ->
    de_merge a e2 ->>* de_merge b e2.
Proof.
  intros a b e2 Hl H; induction H. apply star_refl.
  eapply star_step; eauto. constructor; auto.
Qed.

Lemma ra_star_merge_r : forall a b v1, DValue v1 -> a ->>* b ->
    de_merge v1 a ->>* de_merge v1 b.
Proof.
  intros a b v1 Hl H; induction H. apply star_refl.
  eapply star_step; eauto. constructor; auto.
Qed.

Lemma ra_tred_sound : forall v A v', TypedReduce v A v' -> value v ->
    erase_anno v ->>* erase_anno v'.
Proof.
  intros v A v' H; induction H; intros Hv; simpl.
  - apply star_refl.
  - apply ra_star_one. constructor. apply ra_lc_erase; auto.
  - eapply star_step. apply DStep_top. apply ra_lc_erase; auto.
    apply ra_star_one. constructor.
  - apply star_refl.
  - inversion Hv; subst.
    eapply star_step. apply DStep_unmergel.
    all: auto using ra_lc_erase, ra_value_lc.
  - inversion Hv; subst.
    eapply star_step. apply DStep_unmerger.
    all: auto using ra_lc_erase, ra_value_lc.
  - eapply star_step. apply DStep_split. apply ra_lc_erase, ra_value_lc; auto.
    eapply ra_star_trans.
    apply ra_star_merge_l. apply ra_lc_erase, ra_value_lc; auto. apply IHTypedReduce1; auto.
    apply ra_star_merge_r. apply ra_value_erase. eapply ra_tred_value; eauto.
    apply IHTypedReduce2; auto.
Qed.


Theorem reduction_soundness : forall e e',
    step e e' -> (erase_anno e) ->>* (erase_anno e').
Proof.
  intros e e' H; induction H; simpl.
  - rewrite ra_erase_open.
    eapply ra_star_trans.
    apply ra_star_app_r. apply (ra_value_erase (e_abs A e D)); constructor; auto.
    eapply ra_tred_sound; eauto.
    apply ra_star_one. constructor.
    apply ra_lc_erase in H; exact H.
    apply ra_value_erase. eapply ra_tred_value; eauto.
  - eapply ra_tred_sound; eauto.
  - apply ra_star_app_l; auto. apply ra_lc_erase; auto.
  - apply ra_star_app_r; auto. apply ra_value_erase; auto.
  - apply ra_star_merge_l; auto. apply ra_lc_erase; auto.
  - apply ra_star_merge_r; auto. apply ra_value_erase; auto.
  - auto.
  - rewrite ra_erase_open. simpl.
    apply ra_star_one. constructor.
    apply ra_lc_erase in H; exact H.
Qed.

