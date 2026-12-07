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

Lemma erase_open_rec : forall e k u,
  erase_anno (open_exp_wrt_exp_rec k u e) =
  open_dexp_wrt_dexp_rec k (erase_anno u) (erase_anno e).
Proof.
  induction e; intros k u; simpl; auto;
    try (rewrite IHe1, IHe2; auto);
    try (rewrite IHe; auto).
  destruct (lt_eq_lt_dec n k) as [[|]|]; simpl; auto.
Qed.

Lemma erase_open : forall e u,
  erase_anno (open_exp_wrt_exp e u) =
  open_dexp_wrt_dexp (erase_anno e) (erase_anno u).
Proof.
  intros. unfold open_exp_wrt_exp, open_dexp_wrt_dexp. apply erase_open_rec.
Qed.

Lemma erase_lc : forall e, lc_exp e -> lc_dexp (erase_anno e).
Proof.
  induction 1; simpl; try (constructor; auto; fail).
  - constructor. intros x. specialize (H0 x).
    rewrite erase_open in H0. simpl in H0. exact H0.
  - constructor. intros x. specialize (H0 x).
    rewrite erase_open in H0. simpl in H0. exact H0.
  - auto.
Qed.

Lemma value_lc : forall v, value v -> lc_exp v.
Proof.
  induction 1; first [assumption | constructor; auto].
Qed.

Lemma erase_dvalue : forall v, value v -> DValue (erase_anno v).
Proof.
  induction 1; simpl; try constructor; auto.
  change (lc_dexp (erase_anno (e_abs A e B))). apply erase_lc. auto.
Qed.

Lemma star_trans : forall a b c : dexp,
  a ->>* b -> b ->>* c -> a ->>* c.
Proof.
  induction 1; intros; auto.
  eapply star_step; eauto.
Qed.

Lemma star_one : forall a b : dexp, DunfieldStep a b -> a ->>* b.
Proof.
  intros. eapply star_step; eauto. constructor.
Qed.

Lemma star_app_l : forall a a' b, lc_dexp b -> a ->>* a' ->
  de_app a b ->>* de_app a' b.
Proof.
  induction 2.
  - constructor.
  - eapply star_step; [|eauto]. constructor; auto.
Qed.

Lemma star_app_r : forall a b b', DValue a -> b ->>* b' ->
  de_app a b ->>* de_app a b'.
Proof.
  induction 2.
  - constructor.
  - eapply star_step; [|eauto]. constructor; auto.
Qed.

Lemma star_merge_l : forall a a' b, lc_dexp b -> a ->>* a' ->
  de_merge a b ->>* de_merge a' b.
Proof.
  induction 2.
  - constructor.
  - eapply star_step; [|eauto]. constructor; auto.
Qed.

Lemma star_merge_r : forall a b b', DValue a -> b ->>* b' ->
  de_merge a b ->>* de_merge a b'.
Proof.
  induction 2.
  - constructor.
  - eapply star_step; [|eauto]. constructor; auto.
Qed.

Lemma treduce_value : forall v A v', TypedReduce v A v' -> value v'.
Proof.
  induction 1.
  - constructor.
  - constructor.
  - constructor. constructor. intros x. unfold open_exp_wrt_exp. simpl. constructor.
  - constructor. inversion H; subst. constructor. auto.
  - auto.
  - auto.
  - constructor; auto.
Qed.

Lemma treduce_erase : forall v A v', TypedReduce v A v' ->
  value v -> erase_anno v ->>* erase_anno v'.
Proof.
  induction 1; intros Hv; simpl.
  - constructor.
  - eapply star_one. apply DStep_top. apply erase_lc; auto.
  - eapply star_step.
    + apply DStep_top. apply erase_lc; auto.
    + apply star_one. apply DStep_toparr.
  - constructor.
  - inversion Hv; subst.
    eapply star_step.
    + apply DStep_unmergel; apply erase_lc; auto using value_lc.
    + auto.
  - inversion Hv; subst.
    eapply star_step.
    + apply DStep_unmerger; apply erase_lc; auto using value_lc.
    + auto.
  - assert (lc_dexp (erase_anno v)) by (apply erase_lc, value_lc; auto).
    eapply star_step.
    + constructor; auto.
    + eapply star_trans.
      * apply star_merge_r; [apply erase_dvalue; auto | apply IHTypedReduce2; auto].
      * apply star_merge_l.
        -- apply erase_lc, value_lc, (treduce_value _ _ _ H0).
        -- apply IHTypedReduce1; auto.
Qed.


Theorem reduction_soundness : forall e e',
    step e e' -> (erase_anno e) ->>* (erase_anno e').

Proof.
  induction 1; simpl.
  - assert (Hv' := treduce_value _ _ _ H1).
    assert (Hlc : lc_dexp (erase_anno (e_abs A e D))) by (apply erase_lc; auto).
    simpl in Hlc.
    eapply star_trans.
    + apply star_app_r; [constructor; auto|].
      eapply treduce_erase; eauto.
    + rewrite erase_open. apply star_one.
      apply DStep_beta; auto. apply erase_dvalue; auto.
  - eapply treduce_erase; eauto.
  - apply star_app_l; [apply erase_lc; auto | auto].
  - apply star_app_r; [apply erase_dvalue; auto | auto].
  - apply star_merge_l; [apply erase_lc; auto | auto].
  - apply star_merge_r; [apply erase_dvalue; auto | auto].
  - auto.
  - rewrite erase_open. apply star_one.
    apply DStep_fix. apply (erase_lc _ H).
Qed.
