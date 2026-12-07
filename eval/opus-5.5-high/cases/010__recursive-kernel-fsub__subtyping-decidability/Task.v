Require Import Rules.

Set Implicit Arguments.

Require Import Metalib.Metatheory.

Require Import Program.Equality.

Require Export Coq.micromega.Lia.

(** * Helper development *)

Unset Implicit Arguments.


Definition cons_w (v : nat) (r : nat -> nat) : nat -> nat :=
  fun n => match n with 0 => v | S m => r m end.

Definition upd (r : nat -> nat) (k v : nat) : nat -> nat :=
  fun n => if Nat.eqb n k then v else r n.

Definition rho1 : nat -> nat := fun _ => 1.

Fixpoint tw (f : atom -> nat) (r : nat -> nat) (T : typ) {struct T} : nat :=
  match T with
  | typ_nat => 1
  | typ_top => 1
  | typ_bvar n => r n
  | typ_fvar X => f X
  | typ_arrow A B => 1 + tw f r A + tw f r B
  | typ_all A B => 1 + tw f r A + tw f (cons_w (1 + tw f r A) r) B
  | typ_mu A => 2 + tw f (cons_w (1 + tw f (cons_w 2 r) A) r) A
  | typ_label _ A => 1 + tw f r A
  | typ_rcd_nil => 1
  | typ_rcd_cons _ A R => max (1 + tw f r A) (tw f r R)
  end.

Fixpoint fv_tt (T : typ) : atoms :=
  match T with
  | typ_fvar X => {{X}}
  | typ_arrow A B => fv_tt A \u fv_tt B
  | typ_all A B => fv_tt A \u fv_tt B
  | typ_mu A => fv_tt A
  | typ_label _ A => fv_tt A
  | typ_rcd_cons _ A B => fv_tt A \u fv_tt B
  | _ => {}
  end.

Fixpoint fa_tt (T : typ) : atoms :=
  match T with
  | typ_fvar X => {{X}}
  | typ_arrow A B => fa_tt A \u fa_tt B
  | typ_all A B => fa_tt A \u fa_tt B
  | typ_mu A => fa_tt A
  | typ_label X A => {{X}} \u fa_tt A
  | typ_rcd_cons _ A B => fa_tt A \u fa_tt B
  | _ => {}
  end.

Fixpoint lca (k : nat) (T : typ) : Prop :=
  match T with
  | typ_bvar n => n < k
  | typ_arrow A B => lca k A /\ lca k B
  | typ_all A B => lca k A /\ lca (S k) B
  | typ_mu A => lca (S k) A
  | typ_label _ A => lca k A
  | typ_rcd_cons _ A B => lca k A /\ lca k B
  | _ => True
  end.

Lemma tw_ext : forall T f1 f2 r1 r2,
  (forall x, x `in` fv_tt T -> f1 x = f2 x) ->
  (forall n, r1 n = r2 n) ->
  tw f1 r1 T = tw f2 r2 T.
Proof.
  induction T; intros f1 f2 r1 r2 Hf Hr; simpl in *.
  - auto.
  - auto.
  - auto.
  - apply Hf. fsetdec.
  - rewrite (IHT1 f1 f2 r1 r2), (IHT2 f1 f2 r1 r2); auto; intros; apply Hf; fsetdec.
  - assert (E1 : tw f1 r1 T1 = tw f2 r2 T1) by (apply IHT1; auto; intros; apply Hf; fsetdec).
    rewrite E1. f_equal. f_equal. apply IHT2. intros; apply Hf; fsetdec.
    intros [|n]; simpl; auto.
  - assert (E1 : tw f1 (cons_w 2 r1) T = tw f2 (cons_w 2 r2) T).
    { apply IHT; auto. intros [|m]; simpl; auto. }
    rewrite E1. do 2 f_equal. apply IHT; auto. intros [|m]; simpl; auto.
  - f_equal. apply IHT; auto.
  - auto.
  - rewrite (IHT1 f1 f2 r1 r2), (IHT2 f1 f2 r1 r2); auto; intros; apply Hf; fsetdec.
Qed.

Lemma tw_ext_f : forall T f1 f2 r,
  (forall x, f1 x = f2 x) -> tw f1 r T = tw f2 r T.
Proof. intros. apply tw_ext; auto. Qed.

Lemma tw_lca : forall T k f r1 r2,
  lca k T -> (forall n, n < k -> r1 n = r2 n) -> tw f r1 T = tw f r2 T.
Proof.
  induction T; intros k f r1 r2 Hl Hr; simpl in *.
  - auto.
  - auto.
  - auto.
  - auto.
  - destruct Hl. rewrite (IHT1 k f r1 r2), (IHT2 k f r1 r2); auto.
  - destruct Hl as [H1 H2].
    assert (E1 : tw f r1 T1 = tw f r2 T1) by (eapply IHT1; eauto).
    rewrite E1. f_equal. f_equal. eapply IHT2; eauto.
    intros [|n] Hn; simpl; auto. apply Hr. lia.
  - assert (E1 : tw f (cons_w 2 r1) T = tw f (cons_w 2 r2) T).
    { eapply IHT; eauto. intros [|m] Hm; simpl; auto. apply Hr. lia. }
    rewrite E1. do 2 f_equal. eapply IHT; eauto. intros [|m] Hm; simpl; auto. apply Hr. lia.
  - f_equal. eapply IHT; eauto.
  - auto.
  - destruct Hl. rewrite (IHT1 k f r1 r2), (IHT2 k f r1 r2); auto.
Qed.

Lemma tw_mono : forall T f r1 r2,
  (forall n, r1 n <= r2 n) -> tw f r1 T <= tw f r2 T.
Proof.
  induction T; intros f r1 r2 Hr; cbn [tw] in *.
  - auto.
  - auto.
  - auto.
  - auto.
  - specialize (IHT1 f r1 r2 Hr). specialize (IHT2 f r1 r2 Hr). lia.
  - assert (E1 : tw f r1 T1 <= tw f r2 T1) by auto.
    assert (tw f (cons_w (1 + tw f r1 T1) r1) T2 <= tw f (cons_w (1 + tw f r2 T1) r2) T2).
    { apply IHT2. intros [|n]; simpl; auto. lia. }
    simpl in *; lia.
  - assert (tw f (cons_w (1 + tw f (cons_w 2 r1) T) r1) T <=
            tw f (cons_w (1 + tw f (cons_w 2 r2) T) r2) T).
    { apply IHT. intros [|n]; simpl; auto.
      assert (tw f (cons_w 2 r1) T <= tw f (cons_w 2 r2) T).
      { apply IHT. intros [|m]; simpl; auto. }
      lia. }
    simpl in *; lia.
  - specialize (IHT f r1 r2 Hr). lia.
  - auto.
  - specialize (IHT1 f r1 r2 Hr). specialize (IHT2 f r1 r2 Hr). apply Nat.max_le_compat; lia.
Qed.

Lemma tw_open : forall T k U f r,
  (forall r1 r2, tw f r1 U = tw f r2 U) ->
  tw f r (open_tt_rec k U T) = tw f (upd r k (tw f r U)) T.
Proof.
  induction T; intros k U f r HU; cbn [tw open_tt_rec].
  - auto.
  - auto.
  - unfold upd. destruct (k === n); subst.
    + rewrite Nat.eqb_refl. auto.
    + simpl. destruct (Nat.eqb n k) eqn:E; auto. apply Nat.eqb_eq in E. subst. congruence.
  - auto.
  - rewrite IHT1, IHT2; auto.
  - assert (E2: forall a, tw f (upd (cons_w a r) (S k) (tw f (cons_w a r) U)) T2 = tw f (cons_w a (upd r k (tw f r U))) T2).
    { intros. apply tw_ext; auto. intros [|n]; unfold upd; simpl; auto. destruct (Nat.eqb n k); auto. }
    rewrite IHT1; auto. rewrite IHT2; auto.
  - assert (E1 : tw f (cons_w 2 r) (open_tt_rec (S k) U T) = tw f (cons_w 2 (upd r k (tw f r U))) T).
    { rewrite IHT; auto. apply tw_ext; auto. intros [|n]; unfold upd; simpl; auto.
      destruct (Nat.eqb n k); auto. }
    assert (E2: forall a, tw f (upd (cons_w a r) (S k) (tw f (cons_w a r) U)) T = tw f (cons_w a (upd r k (tw f r U))) T).
    { intros. apply tw_ext; auto. intros [|n]; unfold upd; simpl; auto. destruct (Nat.eqb n k); auto. }
    rewrite E1. rewrite IHT; auto.
  - rewrite IHT; auto.
  - auto.
  - rewrite IHT1, IHT2; auto.
Qed.

Lemma lca_open : forall T k U, lca k (open_tt_rec k U T) -> lca (S k) T.
Proof.
  induction T; intros k U H; simpl in *; intuition eauto.
  destruct (k === n); subst; simpl in *; lia.
Qed.

Lemma tw_lca0 : forall T f r1 r2, lca 0 T -> tw f r1 T = tw f r2 T.
Proof. intros. eapply tw_lca; eauto. intros; lia. Qed.

Lemma in_fv_open : forall T k U x, x `in` fv_tt T -> x `in` fv_tt (open_tt_rec k U T).
Proof.
  induction T; intros k U x H; simpl in *; try fsetdec;
  try (apply AtomSetImpl.union_1 in H; destruct H; [apply AtomSetImpl.union_2 | apply AtomSetImpl.union_3]; eauto);
  eauto.
Qed.


Definition rnv (p q Z : atom) : atom := if Z == p then q else Z.

Fixpoint rn (p q : atom) (T : typ) : typ :=
  match T with
  | typ_fvar Z => typ_fvar (rnv p q Z)
  | typ_arrow A B => typ_arrow (rn p q A) (rn p q B)
  | typ_all A B => typ_all (rn p q A) (rn p q B)
  | typ_mu A => typ_mu (rn p q A)
  | typ_label Z A => typ_label (rnv p q Z) (rn p q A)
  | typ_rcd_cons i A B => typ_rcd_cons i (rn p q A) (rn p q B)
  | _ => T
  end.

Definition rnb p q (b : binding) : binding :=
  match b with
  | bind_sub T => bind_sub (rn p q T)
  | bind_typ T => bind_typ (rn p q T)
  end.

Fixpoint rne p q (E : env) : env :=
  match E with
  | nil => nil
  | (Z, b) :: E' => (rnv p q Z, rnb p q b) :: rne p q E'
  end.

Definition fab (b : binding) : atoms :=
  match b with
  | bind_sub T => fa_tt T
  | bind_typ T => fa_tt T
  end.

Fixpoint fae (E : env) : atoms :=
  match E with
  | nil => {}
  | (Z, b) :: E' => {{Z}} \u fab b \u fae E'
  end.

Lemma rnv_eq : forall p q, rnv p q p = q.
Proof. intros. unfold rnv. destruct (p == p); congruence. Qed.

Lemma rnv_neq : forall p q Z, Z <> p -> rnv p q Z = Z.
Proof. intros. unfold rnv. destruct (Z == p); congruence. Qed.

Lemma rn_open : forall T k U p q,
  rn p q (open_tt_rec k U T) = open_tt_rec k (rn p q U) (rn p q T).
Proof.
  induction T; intros; simpl; f_equal; auto.
  destruct (k === n); auto.
Qed.

Lemma rn_id : forall T p q, p `notin` fa_tt T -> rn p q T = T.
Proof.
  induction T; intros p q H; simpl in *; f_equal; auto.
  apply rnv_neq. fsetdec.
  apply rnv_neq. fsetdec.
Qed.

Lemma rne_id : forall E p q, p `notin` fae E -> rne p q E = E.
Proof.
  induction E as [|[Z b] E]; intros p q H; simpl in *; auto.
  rewrite rnv_neq by fsetdec. rewrite IHE by fsetdec.
  destruct b; simpl in *; rewrite rn_id by fsetdec; auto.
Qed.

Lemma dom_fae : forall E, dom E [<=] fae E.
Proof.
  induction E as [|[Z b] E]; simpl; fsetdec.
Qed.

Lemma rn_rt : forall T p q, rt_type T -> rt_type (rn p q T).
Proof. intros. inversion H; simpl; constructor. Qed.

Lemma rn_collect : forall T p q, collectLabel (rn p q T) = collectLabel T.
Proof. induction T; intros; simpl; auto. rewrite IHT2. auto. Qed.

Lemma rn_Tlookup : forall T i p q,
  Tlookup i (rn p q T) = option_map (rn p q) (Tlookup i T).
Proof.
  induction T; intros; simpl; auto.
  destruct (a == i); auto.
Qed.

Lemma binds_rne : forall E Z b p q,
  binds Z b E -> binds (rnv p q Z) (rnb p q b) (rne p q E).
Proof.
  induction E as [|[W c] E]; intros Z b p q H; unfold binds in *; simpl in *.
  - auto.
  - destruct H as [H|H].
    + inversion H; subst. auto.
    + right. apply IHE. auto.
Qed.

Lemma dom_rne : forall E p q x,
  x `in` dom (rne p q E) -> exists w, w `in` dom E /\ rnv p q w = x.
Proof.
  induction E as [|[W c] E]; intros p q x H; simpl in *.
  - fsetdec.
  - destruct (x == rnv p q W).
    + exists W. split; [fsetdec|auto].
    + assert (x `in` dom (rne p q E)) by fsetdec.
      destruct (IHE p q x H0) as [w [Hw1 Hw2]]. exists w. split; [fsetdec|auto].
Qed.

Lemma notin_dom_rne : forall E p q Z,
  Z `notin` dom E -> q `notin` dom E -> q <> Z -> rnv p q Z `notin` dom (rne p q E).
Proof.
  intros E p q Z H1 H2 H3 H.
  destruct (dom_rne _ _ _ _ H) as [w [Hw1 Hw2]].
  unfold rnv in Hw2.
  destruct (w == p); destruct (Z == p); subst; try fsetdec; congruence.
Qed.

Lemma WF_rn : forall E T p q, WF E T -> WF (rne p q E) (rn p q T).
Proof.
  intros E T p q H. induction H; simpl.
  - constructor.
  - constructor.
  - eapply WF_var. apply (binds_rne _ _ _ p q H).
  - constructor; auto.
  - apply WF_all with (L := L \u {{p}} \u {{q}}); auto.
    intros Z HZ. specialize (H1 Z ltac:(fsetdec)).
    unfold open_tt in *. rewrite rn_open in H1. simpl in H1.
    rewrite rnv_neq in H1 by fsetdec. auto.
  - apply WF_rec with (L := L \u {{p}} \u {{q}}).
    + intros Z HZ. specialize (H0 Z ltac:(fsetdec)).
      unfold open_tt in *. rewrite rn_open in H0. simpl in H0.
      rewrite rnv_neq in H0 by fsetdec. auto.
    + intros Z HZ. specialize (H2 Z ltac:(fsetdec)).
      unfold open_tt in *. repeat (rewrite rn_open in H2; simpl in H2).
      rewrite !rnv_neq in H2 by fsetdec. auto.
  - constructor; auto.
  - constructor.
  - constructor; auto. apply rn_rt; auto. rewrite rn_collect; auto.
Qed.

Lemma wf_env_rn : forall E p q, wf_env E -> q `notin` dom E -> wf_env (rne p q E).
Proof.
  intros E p q H. induction H; intros Hq; simpl in *.
  - constructor.
  - apply (wf_env_sub (rne p q E) (rnv p q X) (rn p q T)).
    apply IHwf_env. fsetdec. apply WF_rn; auto.
    apply notin_dom_rne; auto; fsetdec.
  - apply (wf_env_typ (rne p q E) (rnv p q x) (rn p q T)).
    apply IHwf_env. fsetdec. apply WF_rn; auto.
    apply notin_dom_rne; auto; fsetdec.
Qed.

Lemma sub_rn : forall E A B p q, sub E A B -> q `notin` dom E ->
  sub (rne p q E) (rn p q A) (rn p q B).
Proof.
  intros E A B p q H. induction H; intros Hq; simpl.
  - constructor. apply wf_env_rn; auto.
  - constructor. apply wf_env_rn; auto. apply (WF_rn _ _ p q H0).
  - constructor. apply wf_env_rn; auto. apply WF_rn; auto.
  - eapply sa_trans_tvar. apply (binds_rne _ _ _ p q H). auto.
  - constructor; auto.
  - apply sa_all with (L := L \u {{p}} \u {{q}}); auto.
    intros Z HZ. specialize (H2 Z ltac:(fsetdec)).
    unfold open_tt in *. repeat (rewrite rn_open in H2; simpl in H2).
    rewrite rnv_neq in H2 by fsetdec. apply H2. simpl. fsetdec.
  - apply sa_rec with (L := L \u {{p}} \u {{q}}).
    + intros Z HZ. specialize (H Z ltac:(fsetdec)).
      apply (WF_rn _ _ p q) in H.
      unfold open_tt in *. rewrite rn_open in H. simpl in H.
      rewrite rnv_neq in H by fsetdec. auto.
    + intros Z HZ. specialize (H0 Z ltac:(fsetdec)).
      apply (WF_rn _ _ p q) in H0.
      unfold open_tt in *. rewrite rn_open in H0. simpl in H0.
      rewrite rnv_neq in H0 by fsetdec. auto.
    + intros Z HZ. specialize (H2 Z ltac:(fsetdec)).
      unfold open_tt in *. repeat (rewrite rn_open in H2; simpl in H2).
      rewrite !rnv_neq in H2 by fsetdec. apply H2. simpl. fsetdec.
  - constructor; auto.
  - apply sa_rcd; auto.
    + apply wf_env_rn; auto.
    + apply rn_rt; auto.
    + apply rn_rt; auto.
    + rewrite !rn_collect. auto.
    + apply WF_rn; auto.
    + apply WF_rn; auto.
    + intros i t1 t2 E1 E2. rewrite rn_Tlookup in E1, E2.
      destruct (Tlookup i A1) eqn:F1; destruct (Tlookup i A2) eqn:F2; simpl in *; try discriminate.
      inversion E1; inversion E2; subst. eapply H6; eauto.
Qed.

Lemma WF_rename_open : forall p q E S T,
  p `notin` fae E \u fa_tt S \u fa_tt T ->
  WF (p ~ bind_sub S ++ E) (open_tt T p) -> WF (q ~ bind_sub S ++ E) (open_tt T q).
Proof.
  intros p q E S T Hp H. apply (WF_rn _ _ p q) in H. simpl in H.
  rewrite rnv_eq, rn_id, rne_id in H by fsetdec.
  unfold open_tt in *. rewrite rn_open in H. simpl in H.
  rewrite rnv_eq, rn_id in H by fsetdec. auto.
Qed.

Lemma WF_rename_unf : forall p q E A,
  p `notin` fae E \u fa_tt A ->
  WF (p ~ bind_sub typ_top ++ E) (open_tt A (typ_label p (open_tt A p))) ->
  WF (q ~ bind_sub typ_top ++ E) (open_tt A (typ_label q (open_tt A q))).
Proof.
  intros p q E A Hp H. apply (WF_rn _ _ p q) in H. simpl in H.
  rewrite rnv_eq, rne_id in H by fsetdec.
  unfold open_tt in *. repeat (rewrite rn_open in H; simpl in H).
  rewrite rnv_eq, rn_id in H by fsetdec. auto.
Qed.

Lemma sub_rename_open : forall p q E S T1 T2,
  p `notin` fae E \u fa_tt S \u fa_tt T1 \u fa_tt T2 ->
  q `notin` dom E -> q <> p ->
  sub (p ~ bind_sub S ++ E) (open_tt T1 p) (open_tt T2 p) ->
  sub (q ~ bind_sub S ++ E) (open_tt T1 q) (open_tt T2 q).
Proof.
  intros p q E S T1 T2 Hp Hq Hpq H. apply (sub_rn _ _ _ p q) in H.
  - simpl in H.
    rewrite rnv_eq, rn_id, rne_id in H by fsetdec.
    unfold open_tt in *. repeat (rewrite rn_open in H; simpl in H).
    rewrite rnv_eq, !rn_id in H by fsetdec. auto.
  - simpl. fsetdec.
Qed.

Lemma sub_rename_unf : forall p q E A1 A2,
  p `notin` fae E \u fa_tt A1 \u fa_tt A2 ->
  q `notin` dom E -> q <> p ->
  sub (p ~ bind_sub typ_top ++ E) (open_tt A1 (typ_label p (open_tt A1 p)))
      (open_tt A2 (typ_label p (open_tt A2 p))) ->
  sub (q ~ bind_sub typ_top ++ E) (open_tt A1 (typ_label q (open_tt A1 q)))
      (open_tt A2 (typ_label q (open_tt A2 q))).
Proof.
  intros p q E A1 A2 Hp Hq Hpq H. apply (sub_rn _ _ _ p q) in H.
  - simpl in H.
    rewrite rnv_eq, rne_id in H by fsetdec.
    unfold open_tt in *. repeat (rewrite rn_open in H; simpl in H).
    rewrite rnv_eq, !rn_id in H by fsetdec. auto.
  - simpl. fsetdec.
Qed.


Lemma binds_cons_inv : forall (X Z : atom) (b c : binding) E,
  binds X b (Z ~ c ++ E) -> (X = Z /\ b = c) \/ binds X b E.
Proof.
  intros. unfold binds in *. simpl in H. destruct H as [H|H].
  - inversion H; subst; auto.
  - auto.
Qed.

Lemma WF_mono_env : forall E T, WF E T -> forall E',
  (forall X U, binds X (bind_sub U) E -> exists U', binds X (bind_sub U') E') ->
  WF E' T.
Proof.
  intros E T H. induction H; intros E' HE.
  - constructor.
  - constructor.
  - destruct (HE X U H) as [U' HU']. eapply WF_var; eauto.
  - constructor; auto.
  - apply WF_all with (L := L); auto.
    intros X HX. apply H1; auto. intros Y U HB.
    destruct (binds_cons_inv _ _ _ _ _ HB) as [[? ?]|HB'].
    + subst. exists T1. unfold binds. simpl. auto.
    + destruct (HE _ _ HB') as [U' HU']. exists U'. unfold binds in *. simpl. auto.
  - apply WF_rec with (L := L); intros X HX.
    + apply H0; auto. intros Y U HB.
      destruct (binds_cons_inv _ _ _ _ _ HB) as [[? ?]|HB'].
      * subst. exists typ_top. unfold binds. simpl. auto.
      * destruct (HE _ _ HB') as [U' HU']. exists U'. unfold binds in *. simpl. auto.
    + apply H2; auto. intros Y U HB.
      destruct (binds_cons_inv _ _ _ _ _ HB) as [[? ?]|HB'].
      * subst. exists typ_top. unfold binds. simpl. auto.
      * destruct (HE _ _ HB') as [U' HU']. exists U'. unfold binds in *. simpl. auto.
  - constructor; auto.
  - constructor.
  - constructor; auto.
Qed.

Lemma WF_bound_change : forall X S S' E T,
  WF (X ~ bind_sub S ++ E) T -> WF (X ~ bind_sub S' ++ E) T.
Proof.
  intros. eapply WF_mono_env; eauto. intros Y U HB.
  destruct (binds_cons_inv _ _ _ _ _ HB) as [[? ?]|HB'].
  - subst. exists S'. unfold binds. simpl. auto.
  - exists U. unfold binds in *. simpl. auto.
Qed.

Lemma wf_env_tail : forall X b E, wf_env (X ~ b ++ E) -> wf_env E.
Proof. intros. inversion H; auto. Qed.

Lemma sub_regular : forall E A B, sub E A B -> wf_env E /\ WF E A /\ WF E B.
Proof.
  intros E A B H. induction H.
  - repeat split; auto; constructor.
  - repeat split; auto.
  - repeat split; auto; constructor.
  - destruct IHsub as [? [? ?]]. repeat split; auto. eapply WF_var; eauto.
  - destruct IHsub1 as [? [? ?]]. destruct IHsub2 as [? [? ?]].
    repeat split; auto; constructor; auto.
  - destruct IHsub1 as [? [? ?]]. repeat split; auto.
    + apply WF_all with (L := L); auto.
      intros X HX. destruct (H2 X HX) as [? [? ?]].
      eapply WF_bound_change; eauto.
    + apply WF_all with (L := L); auto.
      intros X HX. destruct (H2 X HX) as [? [? ?]]. auto.
  - destruct (atom_fresh L) as [X HX].
    destruct (H2 X HX) as [? [? ?]]. repeat split.
    + eapply wf_env_tail; eauto.
    + apply WF_rec with (L := L); auto.
      intros Y HY. destruct (H2 Y HY) as [? [? ?]]. auto.
    + apply WF_rec with (L := L); auto.
      intros Y HY. destruct (H2 Y HY) as [? [? ?]]. auto.
  - destruct IHsub as [? [? ?]]. repeat split; auto; constructor; auto.
  - repeat split; auto.
Qed.

Lemma lca_weaken : forall T k j, lca k T -> k <= j -> lca j T.
Proof.
  induction T; intros k j H Hk; simpl in *; intuition eauto.
  - lia.
  - eapply IHT2; eauto. lia.
  - eapply IHT; eauto. lia.
Qed.

Lemma lca_open_rev : forall T k U, lca (S k) T -> lca 0 U -> lca k (open_tt_rec k U T).
Proof.
  induction T; intros k U H1 H2; simpl in *; intuition auto.
  destruct (k === n); subst; simpl; auto.
  eapply lca_weaken; eauto. lia. lia.
Qed.

Lemma WF_lca : forall E T, WF E T -> lca 0 T.
Proof.
  intros E T H. induction H; simpl; auto.
  - destruct (atom_fresh L) as [X HX]. split; auto.
    eapply lca_open. apply (H1 X HX).
  - destruct (atom_fresh L) as [X HX].
    eapply lca_open. apply (H0 X HX).
Qed.

Lemma WF_fv : forall E T, WF E T -> forall x, x `in` fv_tt T -> x `in` dom E.
Proof.
  intros E T H. induction H; intros x Hx; simpl in *.
  - fsetdec.
  - fsetdec.
  - assert (x = X) by fsetdec. subst. eapply binds_In; eauto.
  - apply AtomSetImpl.union_1 in Hx. destruct Hx; auto.
  - apply AtomSetImpl.union_1 in Hx. destruct Hx; auto.
    destruct (atom_fresh (L \u {{x}})) as [X HX].
    assert (x `in` dom (X ~ bind_sub T1 ++ E)).
    { apply H1. fsetdec. apply in_fv_open. auto. }
    simpl in H3. fsetdec.
  - destruct (atom_fresh (L \u {{x}})) as [X HX].
    assert (x `in` dom (X ~ bind_sub typ_top ++ E)).
    { apply H0. fsetdec. apply in_fv_open. auto. }
    simpl in H3. fsetdec.
  - auto.
  - fsetdec.
  - apply AtomSetImpl.union_1 in Hx. destruct Hx; auto.
Qed.

Lemma wf_env_uniq : forall E, wf_env E -> uniq E.
Proof. intros E H. induction H; constructor; auto. Qed.

Lemma wf_env_binds_fv : forall E X U, wf_env E -> binds X (bind_sub U) E ->
  forall x, x `in` fv_tt U -> x `in` dom E.
Proof.
  intros E X U H. induction H; intros HB y Hy.
  - inversion HB.
  - destruct (binds_cons_inv _ _ _ _ _ HB) as [[? ?]|HB'].
    + inversion H3; subst. simpl. assert (y `in` dom E) by (eapply WF_fv; eauto). fsetdec.
    + simpl. assert (y `in` dom E) by auto. fsetdec.
  - destruct (binds_cons_inv _ _ _ _ _ HB) as [[? ?]|HB'].
    + discriminate.
    + simpl. assert (y `in` dom E) by auto. fsetdec.
Qed.

Fixpoint varw (E : env) (X : atom) : nat :=
  match E with
  | nil => 1
  | (Y, b) :: E' =>
      if X == Y then
        match b with
        | bind_sub U => 1 + tw (varw E') rho1 U
        | bind_typ _ => 1
        end
      else varw E' X
  end.

Lemma varw_cons_eq : forall X S E, varw (X ~ bind_sub S ++ E) X = 1 + tw (varw E) rho1 S.
Proof. intros. simpl. destruct (X == X); congruence. Qed.

Lemma varw_cons_neq : forall X b E Z, Z <> X -> varw (X ~ b ++ E) Z = varw E Z.
Proof. intros. simpl. destruct (Z == X); congruence. Qed.

Lemma varw_binds : forall E X U, wf_env E -> binds X (bind_sub U) E ->
  varw E X = 1 + tw (varw E) rho1 U.
Proof.
  intros E X U H. induction H; intros HB.
  - inversion HB.
  - destruct (binds_cons_inv _ _ _ _ _ HB) as [[? ?]|HB'].
    + inversion H3; subst. rewrite varw_cons_eq. f_equal. apply tw_ext; auto.
      intros x Hx. assert (x `in` dom E) by (eapply WF_fv; eauto).
      rewrite varw_cons_neq; auto. intro; subst. fsetdec.
    + assert (X <> X0) by (intro; subst; apply binds_In in HB'; fsetdec).
      rewrite varw_cons_neq; auto. rewrite IHwf_env; auto. f_equal. apply tw_ext; auto.
      intros x Hx. assert (x `in` dom E) by (eapply wf_env_binds_fv; eauto).
      rewrite varw_cons_neq; auto. intro; subst. fsetdec.
  - destruct (binds_cons_inv _ _ _ _ _ HB) as [[? ?]|HB'].
    + discriminate.
    + assert (X <> x) by (intro; subst; apply binds_In in HB'; fsetdec).
      rewrite varw_cons_neq; auto. rewrite IHwf_env; auto. f_equal. apply tw_ext; auto.
      intros y Hy. assert (y `in` dom E) by (eapply wf_env_binds_fv; eauto).
      rewrite varw_cons_neq; auto. intro; subst. fsetdec.
Qed.

Lemma sub_fvar_r : forall E A X, sub E A (typ_fvar X) ->
  A = typ_fvar X \/ exists Y, A = typ_fvar Y /\ varw E Y > varw E X.
Proof.
  intros E A X H. remember (typ_fvar X) as B. revert X HeqB.
  induction H; intros Z HeqB; try discriminate; subst.
  - left. auto.
  - right. exists X. split; auto.
    destruct (sub_regular _ _ _ H0) as [HE _].
    rewrite (varw_binds E X U HE H).
    destruct (IHsub Z eq_refl) as [Heq|[Y [Heq Hlt]]]; subst; simpl; lia.
  - inversion H1.
Qed.

Lemma sub_rcd_inv : forall E A B, rt_type A -> rt_type B -> sub E A B ->
  collectLabel B [<=] collectLabel A /\ WF E A /\ WF E B /\
  (forall i t1 t2, Tlookup i A = Some t1 -> Tlookup i B = Some t2 -> sub E t1 t2).
Proof.
  intros E A B HA HB H. inversion HA; inversion HB; subst; inversion H; subst; auto.
Qed.

Fixpoint In_fields (t R : typ) : Prop :=
  match R with
  | typ_rcd_cons _ A R' => t = A \/ In_fields t R'
  | _ => False
  end.

Lemma In_fields_tw : forall R t f r, In_fields t R -> 1 + tw f r t <= tw f r R.
Proof.
  induction R; intros t f r H; cbn [In_fields tw] in *; try contradiction.
  destruct H as [H|H]; subst.
  - lia.
  - specialize (IHR2 t f r H). lia.
Qed.

Lemma Tlookup_In_fields : forall R i t, Tlookup i R = Some t -> In_fields t R.
Proof.
  induction R; intros i t H; simpl in *; try discriminate.
  destruct (a == i).
  - inversion H; auto.
  - right. eauto.
Qed.

Lemma Tlookup_collect : forall R i t, Tlookup i R = Some t -> i `in` collectLabel R.
Proof.
  induction R; intros i t H; simpl in *; try discriminate.
  destruct (a == i).
  - subst. fsetdec.
  - apply IHR2 in H. fsetdec.
Qed.

Lemma collect_Tlookup : forall R i, i `in` collectLabel R -> exists t, Tlookup i R = Some t.
Proof.
  induction R; intros i H; simpl in *; try fsetdec.
  destruct (a == i).
  - eauto.
  - apply IHR2. fsetdec.
Qed.

Lemma rt_tw_pos : forall R f r, rt_type R -> 1 <= tw f r R.
Proof. intros. inversion H; cbn [tw]; lia. Qed.

Lemma rcd_le : forall R1 E f r, WF E R1 -> rt_type R1 -> forall R2, rt_type R2 ->
  (forall i t1, Tlookup i R1 = Some t1 -> exists t2, Tlookup i R2 = Some t2 /\ tw f r t1 <= tw f r t2) ->
  tw f r R1 <= tw f r R2.
Proof.
  induction R1; intros E f r HW Hrt R2 Hrt2 H; inversion Hrt; subst.
  - simpl. apply rt_tw_pos; auto.
  - inversion HW; subst. cbn [tw].
    destruct (H a R1_1) as [t2 [Ht2 Hle]].
    { simpl. destruct (a == a); congruence. }
    apply Tlookup_In_fields in Ht2. pose proof (In_fields_tw R2 t2 f r Ht2) as Ht3.
    assert (tw f r R1_2 <= tw f r R2).
    { eapply IHR1_2; eauto. intros i t1 Hi. apply H. simpl.
      destruct (a == i); auto. subst. apply Tlookup_collect in Hi. fsetdec. }
    lia.
Qed.


Lemma tw_ext_lca : forall T k f g r1 r2, lca k T ->
  (forall n, n < k -> r1 n = r2 n) ->
  (forall x, x `in` fv_tt T -> f x = g x) ->
  tw f r1 T = tw g r2 T.
Proof.
  intros. transitivity (tw f r2 T).
  - eapply tw_lca; eauto.
  - apply tw_ext; auto.
Qed.

Lemma tw_open_var : forall T X f g r v, X `notin` fv_tt T -> f X = v ->
  (forall y, y <> X -> f y = g y) ->
  tw f r (open_tt T X) = tw g (upd r 0 v) T.
Proof.
  unfold open_tt. intros. rewrite tw_open; [|intros; reflexivity].
  simpl. rewrite H0. apply tw_ext; auto.
  intros y Hy. apply H1. intro; subst. contradiction.
Qed.

Lemma upd_cons : forall v r n, upd (cons_w v r) 0 v n = cons_w v r n.
Proof. intros. destruct n; reflexivity. Qed.

Lemma upd_rho1 : forall v n, upd rho1 0 v n = cons_w v rho1 n.
Proof. intros. destruct n; reflexivity. Qed.

Lemma tw_unf : forall A X f g r, lca 1 A -> X `notin` fv_tt A -> f X = 2 ->
  (forall y, y <> X -> f y = g y) ->
  tw f r (open_tt A (typ_label X (open_tt A X))) + 2 = tw g r (typ_mu A).
Proof.
  unfold open_tt. intros A X f g r Hl Hx Hf Hfg.
  assert (Hc : forall r', tw f r' (open_tt_rec 0 X A) = tw g (cons_w 2 r) A).
  { intros. rewrite tw_open by reflexivity. simpl. rewrite Hf.
    apply tw_ext_lca with (k := 1); auto.
    - intros n Hn. destruct n; [reflexivity|lia].
    - intros y Hy. apply Hfg. intro; subst. contradiction. }
  rewrite tw_open.
  2: { intros r1 r2. simpl. rewrite !Hc. reflexivity. }
  cbn [tw]. rewrite Hc.
  assert (tw f (upd r 0 (1 + tw g (cons_w 2 r) A)) A = tw g (cons_w (1 + tw g (cons_w 2 r) A) r) A).
  { apply tw_ext_lca with (k := 1); auto.
    - intros n Hn. destruct n; [reflexivity|lia].
    - intros y Hy. apply Hfg. intro; subst. contradiction. }
  simpl in *. lia.
Qed.

Ltac rt_contra := match goal with Hr : rt_type ?T |- _ => solve [inversion Hr] end.

Lemma sub_equiv_w : forall E A B, sub E A B -> forall E', sub E' B A ->
  (forall x, varw E x = varw E' x) -> forall r, tw (varw E) r A = tw (varw E') r B.
Proof.
  intros E A B H. induction H; intros E' H' Hv r.
  - reflexivity.
  - simpl. apply Hv.
  - inversion H'; subst; try reflexivity; rt_contra.
  - destruct (sub_fvar_r _ _ _ H') as [Heq|[Y [Heq Hlt]]]; subst.
    + simpl. apply Hv.
    + exfalso. assert (Hs : sub E (typ_fvar X) (typ_fvar Y)) by (eapply sa_trans_tvar; eauto).
      destruct (sub_fvar_r _ _ _ Hs) as [Heq|[Z [Heq Hlt2]]]; inversion Heq; subst.
      * lia.
      * rewrite !Hv in Hlt2. lia.
  - inversion H'; subst; try rt_contra.
    assert (e1 := IHsub1 _ ltac:(eassumption) Hv r).
    assert (e2 := IHsub2 _ ltac:(eassumption) Hv r).
    pose proof (tw_ext_f A1 (varw E) (varw E') r Hv).
    pose proof (tw_ext_f B1 (varw E) (varw E') r Hv).
    simpl. lia.
  - inversion H'; subst; try rt_contra.
    match goal with Hx : forall X, X `notin` L0 -> sub _ _ _ |- _ => rename Hx into Hb' end.
    destruct (sub_regular _ _ _ H) as [HE [HS1 HS2]].
    apply WF_lca in HS1. apply WF_lca in HS2.
    assert (e12 := IHsub1 _ ltac:(eassumption) Hv).
    assert (e21 := IHsub2 _ ltac:(eassumption) Hv).
    set (a := tw (varw E) rho1 S1).
    assert (Ha1 : forall r', tw (varw E) r' S1 = a) by (intros; apply tw_lca0; auto).
    assert (Ha2 : forall r', tw (varw E') r' S2 = a).
    { intros. rewrite <- e12. apply Ha1. }
    assert (Ha3 : tw (varw E) rho1 S2 = a).
    { rewrite e21. rewrite <- (tw_ext_f S1 (varw E) (varw E') rho1 Hv). auto. }
    destruct (atom_fresh (L \u L0 \u fv_tt T1 \u fv_tt T2)) as [X HX].
    assert (Hv' : forall x, varw (X ~ bind_sub S2 ++ E) x = varw (X ~ bind_sub S1 ++ E') x).
    { intros x. destruct (x == X); subst.
      - rewrite !varw_cons_eq. rewrite <- (tw_ext_f S1 (varw E) (varw E') rho1 Hv).
        rewrite Ha3. fold a. auto.
      - rewrite !varw_cons_neq; auto. }
    assert (eb := H2 X ltac:(fsetdec) _ (Hb' X ltac:(fsetdec)) Hv' (cons_w (1 + a) r)).
    rewrite (tw_open_var T1 X (varw (X ~ bind_sub S2 ++ E)) (varw E) _ (1 + a)) in eb;
      [| fsetdec | rewrite varw_cons_eq; rewrite Ha3; auto | intros; apply varw_cons_neq; auto].
    rewrite (tw_open_var T2 X (varw (X ~ bind_sub S1 ++ E')) (varw E') _ (1 + a)) in eb;
      [| fsetdec | rewrite varw_cons_eq; rewrite <- (tw_ext_f S1 (varw E) (varw E') rho1 Hv); fold a; auto
                 | intros; apply varw_cons_neq; auto].
    rewrite (tw_ext T1 (varw E) (varw E) _ (cons_w (1 + a) r)) in eb; auto; [|apply upd_cons].
    rewrite (tw_ext T2 (varw E') (varw E') _ (cons_w (1 + a) r)) in eb; auto; [|apply upd_cons].
    cbn [tw]. rewrite Ha1, Ha2. lia.
  - inversion H'; subst; try rt_contra.
    match goal with Hx : forall X, X `notin` L0 -> sub _ _ _ |- _ => rename Hx into Hb' end.
    destruct (atom_fresh L) as [Y HY].
    assert (Hl1 : lca 1 A1) by (eapply lca_open; eapply WF_lca; eapply H; eauto).
    assert (Hl2 : lca 1 A2) by (eapply lca_open; eapply WF_lca; eapply H0; eauto).
    destruct (atom_fresh (L \u L0 \u fv_tt A1 \u fv_tt A2)) as [X HX].
    assert (Hv' : forall x, varw (X ~ bind_sub typ_top ++ E) x = varw (X ~ bind_sub typ_top ++ E') x).
    { intros x. destruct (x == X); subst.
      - rewrite !varw_cons_eq. reflexivity.
      - rewrite !varw_cons_neq; auto. }
    assert (eb := H2 X ltac:(fsetdec) _ (Hb' X ltac:(fsetdec)) Hv' r).
    rewrite <- (tw_unf A1 X (varw (X ~ bind_sub typ_top ++ E)) (varw E) r);
      [| exact Hl1 | fsetdec | rewrite varw_cons_eq; reflexivity | intros; apply varw_cons_neq; auto].
    rewrite <- (tw_unf A2 X (varw (X ~ bind_sub typ_top ++ E')) (varw E') r);
      [| exact Hl2 | fsetdec | rewrite varw_cons_eq; reflexivity | intros; apply varw_cons_neq; auto].
    lia.
  - inversion H'; subst; try rt_contra.
    simpl. f_equal. eauto.
  - destruct (sub_rcd_inv _ _ _ H1 H0 H') as [Hsub' [HW2 [HW1 Hl']]].
    assert (Hvt : forall T, tw (varw E') r T = tw (varw E) r T).
    { intros. symmetry. apply tw_ext_f. auto. }
    assert (Heq : forall i t1 t2, Tlookup i A1 = Some t1 -> Tlookup i A2 = Some t2 ->
              tw (varw E) r t1 = tw (varw E) r t2).
    { intros i t1 t2 e1 e2. rewrite <- (Hvt t2). eapply H6; eauto. }
    rewrite Hvt. apply Nat.le_antisymm.
    + eapply rcd_le with (E := E); eauto.
      intros i t1 Hi.
      assert (Hin : i `in` collectLabel A2).
      { apply Tlookup_collect in Hi. fsetdec. }
      destruct (collect_Tlookup _ _ Hin) as [t2 Ht2].
      exists t2. split; auto. rewrite (Heq i t1 t2); auto.
    + eapply rcd_le with (E := E); eauto.
      intros i t2 Hi.
      assert (Hin : i `in` collectLabel A1).
      { apply Tlookup_collect in Hi. fsetdec. }
      destruct (collect_Tlookup _ _ Hin) as [t1 Ht1].
      exists t1. split; auto. rewrite (Heq i t1 t2); auto.
Qed.


Lemma fv_fa : forall T x, x `in` fv_tt T -> x `in` fa_tt T.
Proof. induction T; intros x H; simpl in *; try fsetdec;
  try (apply AtomSetImpl.union_1 in H; destruct H; [apply AtomSetImpl.union_2 | apply AtomSetImpl.union_3]; auto);
  auto.
Qed.

Lemma tw_unf_gen : forall A X f g r c, lca 1 A -> X `notin` fv_tt A -> f X = c ->
  (forall y, y <> X -> f y = g y) ->
  tw f r (open_tt A (typ_label X (open_tt A X))) = tw g (cons_w (1 + tw g (cons_w c r) A) r) A.
Proof.
  unfold open_tt. intros A X f g r c Hl Hx Hf Hfg.
  assert (Hc : forall r', tw f r' (open_tt_rec 0 X A) = tw g (cons_w c r) A).
  { intros. rewrite tw_open by reflexivity. simpl. rewrite Hf.
    apply tw_ext_lca with (k := 1); auto.
    - intros n Hn. destruct n; [reflexivity|lia].
    - intros y Hy. apply Hfg. intro; subst. contradiction. }
  rewrite tw_open.
  2: { intros r1 r2. simpl. rewrite !Hc. reflexivity. }
  cbn [tw]. rewrite Hc.
  apply tw_ext_lca with (k := 1); auto.
  - intros n Hn. destruct n; [reflexivity|lia].
  - intros y Hy. apply Hfg. intro; subst. contradiction.
Qed.

Definition f1 : atom -> nat := fun _ => 1.

Lemma binds_sub_dec : forall X (E : env),
  {U : typ | binds X (bind_sub U) E} + {forall U, ~ binds X (bind_sub U) E}.
Proof.
  intros X E. induction E as [|[Y b] E IH].
  - right. intros U H. inversion H.
  - destruct IH as [[U HU]|HU].
    + left. exists U. unfold binds in *. simpl. auto.
    + destruct (X == Y).
      * subst. destruct b as [U|U].
        -- left. exists U. unfold binds. simpl. auto.
        -- right. intros U' H. unfold binds in H. simpl in H. destruct H as [H|H].
           ++ inversion H.
           ++ eapply HU; eauto.
      * right. intros U' H. unfold binds in H. simpl in H. destruct H as [H|H].
        -- inversion H; subst. congruence.
        -- eapply HU; eauto.
Qed.

Lemma WF_rcd_dec : forall E R, (forall t, In_fields t R -> {WF E t} + {~ WF E t}) ->
  {rt_type R /\ WF E R} + {~ (rt_type R /\ WF E R)}.
Proof.
  intros E R. induction R; intros Hd;
    try (right; intros [Hr _]; inversion Hr; fail).
  - left. split; constructor.
  - destruct (Hd R1 (or_introl eq_refl)) as [H1|H1];
      [|right; intros [_ H]; inversion H; auto].
    destruct (IHR2 (fun t Ht => Hd t (or_intror Ht))) as [[Hr2 H2]|H2];
      [|right; intros [_ H]; inversion H; subst; apply H2; auto].
    destruct (AtomSetProperties.In_dec a (collectLabel R2)) as [Hi|Hi].
    + right. intros [_ H]. inversion H; auto.
    + left. split; constructor; auto.
Qed.

Lemma WF_dec_aux : forall n E T, tw f1 rho1 T < n -> {WF E T} + {~ WF E T}.
Proof.
  induction n; intros E T Hm; [lia|].
  destruct T.
  - left. constructor.
  - left. constructor.
  - right. intro H. inversion H.
  - destruct (binds_sub_dec a E) as [[U HU]|HU].
    + left. eapply WF_var; eauto.
    + right. intro H. inversion H; subst. eapply HU; eauto.
  - cbn [tw] in Hm.
    destruct (IHn E T1 ltac:(lia)) as [H1|H1]; [|right; intro H; inversion H; auto].
    destruct (IHn E T2 ltac:(lia)) as [H2|H2]; [|right; intro H; inversion H; auto].
    left. constructor; auto.
  - cbn [tw] in Hm.
    destruct (IHn E T1 ltac:(lia)) as [H1|H1]; [|right; intro H; inversion H; auto].
    destruct (atom_fresh (fae E \u fa_tt T1 \u fa_tt T2)) as [X HX].
    assert (Hlt : tw f1 rho1 (open_tt T2 X) < n).
    { rewrite (tw_open_var T2 X f1 f1 rho1 1); auto.
      - assert (tw f1 (upd rho1 0 1) T2 <= tw f1 (cons_w (1 + tw f1 rho1 T1) rho1) T2).
        { apply tw_mono. intros [|k]; unfold upd, rho1; simpl; lia. }
        lia.
      - intro Hx. apply fv_fa in Hx. fsetdec. }
    destruct (IHn (X ~ bind_sub T1 ++ E) (open_tt T2 X) Hlt) as [H2|H2].
    + left. apply WF_all with (L := {}); auto.
      intros Y HY. apply WF_rename_open with (p := X); auto; fsetdec.
    + right. intro H. inversion H; subst.
      destruct (atom_fresh (L \u fae E \u fa_tt T1 \u fa_tt T2)) as [Y HY].
      apply H2. apply WF_rename_open with (p := Y); auto; fsetdec.
  - cbn [tw] in Hm.
    destruct (atom_fresh (fae E \u fa_tt T)) as [X HX].
    assert (HXf : X `notin` fv_tt T) by (intro Hx; apply fv_fa in Hx; fsetdec).
    assert (Hlt : tw f1 rho1 (open_tt T X) < n).
    { rewrite (tw_open_var T X f1 f1 rho1 1); auto.
      assert (tw f1 (upd rho1 0 1) T <= tw f1 (cons_w (1 + tw f1 (cons_w 2 rho1) T) rho1) T).
      { apply tw_mono. intros [|k]; unfold upd, rho1; simpl; lia. }
      lia. }
    destruct (IHn (X ~ bind_sub typ_top ++ E) (open_tt T X) Hlt) as [H1|H1].
    + assert (Hl : lca 1 T) by (eapply lca_open; eapply WF_lca; eauto).
      assert (Hlt2 : tw f1 rho1 (open_tt T (typ_label X (open_tt T X))) < n).
      { rewrite (tw_unf_gen T X f1 f1 rho1 1); auto.
        assert (tw f1 (cons_w 1 rho1) T <= tw f1 (cons_w 2 rho1) T).
        { apply tw_mono. intros [|k]; cbn [cons_w]; [lia | unfold rho1; lia]. }
        assert (tw f1 (cons_w (1 + tw f1 (cons_w 1 rho1) T) rho1) T <=
                tw f1 (cons_w (1 + tw f1 (cons_w 2 rho1) T) rho1) T).
        { apply tw_mono. intros [|k]; cbn [cons_w]; [lia | unfold rho1; lia]. }
        lia. }
      destruct (IHn (X ~ bind_sub typ_top ++ E) _ Hlt2) as [H2|H2].
      * left. apply WF_rec with (L := {}); intros Y HY.
        -- apply WF_rename_open with (p := X); auto; simpl; fsetdec.
        -- apply WF_rename_unf with (p := X); auto.
      * right. intro H. inversion H; subst.
        destruct (atom_fresh (L \u fae E \u fa_tt T)) as [Y HY].
        apply H2. apply WF_rename_unf with (p := Y); auto.
    + right. intro H. inversion H; subst.
      destruct (atom_fresh (L \u fae E \u fa_tt T)) as [Y HY].
      apply H1. apply WF_rename_open with (p := Y); auto; simpl; fsetdec.
  - cbn [tw] in Hm.
    destruct (IHn E T ltac:(lia)) as [H1|H1]; [|right; intro H; inversion H; auto].
    left. constructor; auto.
  - left. constructor.
  - destruct (WF_rcd_dec E (typ_rcd_cons a T1 T2)) as [[_ H]|H].
    + intros t Ht. apply IHn. pose proof (In_fields_tw _ t f1 rho1 Ht). lia.
    + left. auto.
    + right. intro H'. apply H. split; auto. constructor.
Qed.

Lemma WF_dec : forall E T, {WF E T} + {~ WF E T}.
Proof. intros. apply (WF_dec_aux (S (tw f1 rho1 T))). lia. Qed.

Lemma wf_env_dec : forall E, {wf_env E} + {~ wf_env E}.
Proof.
  induction E as [|[X b] E IH].
  - left. constructor.
  - destruct IH as [H|H]; [|right; intro H'; inversion H'; auto].
    destruct (AtomSetProperties.In_dec X (dom E)) as [Hi|Hi].
    + right. intro H'. inversion H'; auto.
    + destruct b as [T|T]; destruct (WF_dec E T) as [HT|HT].
      * left. apply wf_env_sub; auto.
      * right. intro H'. inversion H'; auto.
      * left. apply wf_env_typ; auto.
      * right. intro H'. inversion H'; auto.
Qed.


Lemma fields_dec_aux : forall R1 R2 (P : typ -> typ -> Prop),
  (forall t1 t2, In_fields t1 R1 -> In_fields t2 R2 -> {P t1 t2} + {~ P t1 t2}) ->
  forall ex : list atom,
  {forall i t1 t2, ~ In i ex -> Tlookup i R1 = Some t1 -> Tlookup i R2 = Some t2 -> P t1 t2} +
  {~ (forall i t1 t2, ~ In i ex -> Tlookup i R1 = Some t1 -> Tlookup i R2 = Some t2 -> P t1 t2)}.
Proof.
  intros R1 R2 P. induction R1; intros Hd ex;
    try (left; intros i t1 t2 _ H; simpl in H; discriminate).
  destruct (IHR1_2 (fun t1 t2 H1 H2 => Hd t1 t2 (or_intror H1) H2) (a :: ex)) as [Hr|Hr].
  - destruct (List.in_dec (fun x y : atom => x == y) a ex) as [Ha|Ha].
    + left. intros i t1 t2 Hni H1 H2. simpl in H1. destruct (a == i).
      * subst. contradiction.
      * apply (Hr i); auto. intros [Hc|Hc]; [congruence | contradiction].
    + destruct (Tlookup a R2) eqn:Ht.
      * destruct (Hd R1_1 t (or_introl eq_refl) (Tlookup_In_fields _ _ _ Ht)) as [Hp|Hp].
        -- left. intros i t1 t2 Hni H1 H2. simpl in H1. destruct (a == i).
           ++ subst. inversion H1; subst. rewrite Ht in H2. inversion H2; subst. auto.
           ++ apply (Hr i); auto. intros [Hc|Hc]; [congruence | contradiction].
        -- right. intro Hall. apply Hp. apply (Hall a); auto. simpl. destruct (a == a); congruence.
      * left. intros i t1 t2 Hni H1 H2. simpl in H1. destruct (a == i).
        -- subst. congruence.
        -- apply (Hr i); auto. intros [Hc|Hc]; [congruence | contradiction].
  - right. intro Hall. apply Hr. intros i t1 t2 Hni H1 H2. apply (Hall i); auto.
    + intro Hc. apply Hni. right. auto.
    + simpl. destruct (a == i); auto. subst. exfalso. apply Hni. left. auto.
Qed.

Lemma sub_dec_rcd : forall E A B, rt_type A -> rt_type B -> wf_env E -> WF E A -> WF E B ->
  (forall t1 t2, In_fields t1 A -> In_fields t2 B -> {sub E t1 t2} + {~ sub E t1 t2}) ->
  {sub E A B} + {~ sub E A B}.
Proof.
  intros E A B HA HB HE HWA HWB Hd.
  destruct (AtomSetImpl.subset (collectLabel B) (collectLabel A)) eqn:Hs.
  - apply AtomSetImpl.subset_2 in Hs.
    destruct (fields_dec_aux A B (sub E) Hd nil) as [Hf|Hf].
    + left. apply sa_rcd; auto. intros i t1 t2 H1 H2. apply (Hf i); auto.
    + right. intro H. apply Hf. intros i t1 t2 _ H1 H2.
      destruct (sub_rcd_inv _ _ _ HA HB H) as [_ [_ [_ Hl]]]. eauto.
  - right. intro H. destruct (sub_rcd_inv _ _ _ HA HB H) as [Hsub _].
    apply AtomSetImpl.subset_1 in Hsub. congruence.
Qed.

Lemma sub_dec_fvar : forall E X B, wf_env E -> WF E (typ_fvar X) -> B <> typ_top ->
  (forall U, binds X (bind_sub U) E -> {sub E U B} + {~ sub E U B}) ->
  {sub E (typ_fvar X) B} + {~ sub E (typ_fvar X) B}.
Proof.
  intros E X B HE HX Htop Hd.
  assert (Hrefl : {B = typ_fvar X} + {B <> typ_fvar X}).
  { destruct B; try (right; discriminate). destruct (a == X); [left; subst; auto | right; congruence]. }
  destruct Hrefl as [Heq|Hneq].
  - subst. left. apply sa_fvar; auto.
  - destruct (binds_sub_dec X E) as [[U HU]|HU].
    + destruct (Hd U HU) as [Hs|Hs].
      * left. eapply sa_trans_tvar; eauto.
      * right. intro H. inversion H; subst; try congruence; try rt_contra.
        apply Hs. assert (Hb : bind_sub U = bind_sub U0).
        { eapply binds_unique; eauto. apply wf_env_uniq; auto. }
        inversion Hb; subst. auto.
    + right. intro H. inversion H; subst; try congruence; try rt_contra. eapply HU; eauto.
Qed.

Definition msr E A B := tw (varw E) rho1 A + tw (varw E) rho1 B.

Ltac no_sub := right; let Hs := fresh "Hs" in intro Hs; inversion Hs; subst;
  try congruence; try rt_contra; try contradiction.

Lemma sub_dec_aux : forall n E A B, msr E A B < n -> {sub E A B} + {~ sub E A B}.
Proof.
  induction n; intros E A B Hm; [unfold msr in Hm; lia|].
  destruct (wf_env_dec E) as [HE|HE]; [|right; intro Hs; apply HE; apply (sub_regular _ _ _ Hs)].
  destruct (WF_dec E A) as [HA|HA]; [|right; intro Hs; apply HA; apply (sub_regular _ _ _ Hs)].
  destruct (WF_dec E B) as [HB|HB]; [|right; intro Hs; apply HB; apply (sub_regular _ _ _ Hs)].
  assert (Htop : {B = typ_top} + {B <> typ_top})
    by (destruct B; try (left; reflexivity); right; discriminate).
  destruct Htop as [Htop|Htop]; [subst; left; apply sa_top; auto|].
  unfold msr in Hm.
  pose proof (dom_fae E) as Hdom.
  destruct A as [ | | k | X | A1 A2 | S1 T1 | A1 | l A1 | | i A1 A2].
  - (* nat *)
    destruct B; try solve [no_sub]. left. apply sa_nat; auto.
  - (* top *)
    no_sub.
  - (* bvar *)
    exfalso. inversion HA.
  - (* fvar *)
    apply sub_dec_fvar; auto. intros U HU. apply IHn. unfold msr.
    cbn [tw] in Hm. rewrite (varw_binds E X U HE HU) in Hm. lia.
  - (* arrow *)
    destruct B as [ | | k' | Y | B1 B2 | S2 T2 | B1 | l' B1 | | j B1 B2]; try solve [no_sub].
    cbn [tw] in Hm.
    destruct (IHn E B1 A1 ltac:(unfold msr; lia)) as [H1|H1]; [|no_sub].
    destruct (IHn E A2 B2 ltac:(unfold msr; lia)) as [H2|H2]; [|no_sub].
    left. apply sa_arrow; auto.
  - (* all *)
    destruct B as [ | | k' | Y | B1 B2 | S2 T2 | B1 | l' B1 | | j B1 B2]; try solve [no_sub].
    cbn [tw] in Hm.
    destruct (IHn E S1 S2 ltac:(unfold msr; lia)) as [H12|H12]; [|no_sub].
    destruct (IHn E S2 S1 ltac:(unfold msr; lia)) as [H21|H21]; [|no_sub].
    assert (Hw := sub_equiv_w E S1 S2 H12 E H21 (fun _ => eq_refl) rho1).
    destruct (atom_fresh (fae E \u fa_tt S1 \u fa_tt S2 \u fa_tt T1 \u fa_tt T2)) as [X HX].
    assert (HX1 : X `notin` fv_tt T1) by (intro Hx; apply fv_fa in Hx; fsetdec).
    assert (HX2 : X `notin` fv_tt T2) by (intro Hx; apply fv_fa in Hx; fsetdec).
    assert (Hlt : msr (X ~ bind_sub S2 ++ E) (open_tt T1 X) (open_tt T2 X) < n).
    { unfold msr.
      assert (E1 : tw (varw (X ~ bind_sub S2 ++ E)) rho1 (open_tt T1 X) =
                   tw (varw E) (cons_w (1 + tw (varw E) rho1 S2) rho1) T1).
      { rewrite (tw_open_var T1 X _ (varw E) rho1 (1 + tw (varw E) rho1 S2) HX1
                   (varw_cons_eq X S2 E) (fun y Hy => varw_cons_neq X _ E y Hy)).
        apply tw_ext; auto. intros; apply upd_rho1. }
      assert (E2 : tw (varw (X ~ bind_sub S2 ++ E)) rho1 (open_tt T2 X) =
                   tw (varw E) (cons_w (1 + tw (varw E) rho1 S2) rho1) T2).
      { rewrite (tw_open_var T2 X _ (varw E) rho1 (1 + tw (varw E) rho1 S2) HX2
                   (varw_cons_eq X S2 E) (fun y Hy => varw_cons_neq X _ E y Hy)).
        apply tw_ext; auto. intros; apply upd_rho1. }
      rewrite E1, E2. rewrite Hw in Hm. simpl in E1, E2, Hm |- *. lia. }
    destruct (IHn _ _ _ Hlt) as [Hb|Hb].
    + left. apply sa_all with (L := fae E \u fa_tt S1 \u fa_tt S2 \u fa_tt T1 \u fa_tt T2 \u {{X}}); auto.
      intros Y HY. apply sub_rename_open with (p := X); auto; fsetdec.
    + right. intro Hs. inversion Hs; subst; try rt_contra.
      match goal with Hx : forall Y : atom, Y `notin` ?L0 -> @?P Y |- _ =>
        destruct (atom_fresh (L0 \u fae E \u fa_tt S1 \u fa_tt S2 \u fa_tt T1 \u fa_tt T2 \u {{X}})) as [Y0 HY0];
        apply Hb; apply sub_rename_open with (p := Y0); [fsetdec | fsetdec | fsetdec | apply Hx; fsetdec]
      end.
  - (* mu *)
    destruct B as [ | | k' | Y | B1 B2 | S2 T2 | A2 | l' B1 | | j B1 B2]; try solve [no_sub].
    destruct (atom_fresh (fae E \u fa_tt A1 \u fa_tt A2)) as [X HX].
    assert (HX1 : X `notin` fv_tt A1) by (intro Hx; apply fv_fa in Hx; fsetdec).
    assert (HX2 : X `notin` fv_tt A2) by (intro Hx; apply fv_fa in Hx; fsetdec).
    assert (Hl1 : lca 1 A1) by (apply WF_lca in HA; exact HA).
    assert (Hl2 : lca 1 A2) by (apply WF_lca in HB; exact HB).
    assert (Hlt : msr (X ~ bind_sub typ_top ++ E) (open_tt A1 (typ_label X (open_tt A1 X)))
                      (open_tt A2 (typ_label X (open_tt A2 X))) < n).
    { unfold msr.
      assert (U1 := tw_unf A1 X (varw (X ~ bind_sub typ_top ++ E)) (varw E) rho1 Hl1 HX1
                      (varw_cons_eq X typ_top E) (fun y Hy => varw_cons_neq X _ E y Hy)).
      assert (U2 := tw_unf A2 X (varw (X ~ bind_sub typ_top ++ E)) (varw E) rho1 Hl2 HX2
                      (varw_cons_eq X typ_top E) (fun y Hy => varw_cons_neq X _ E y Hy)).
      lia. }
    destruct (IHn _ _ _ Hlt) as [Hb|Hb].
    + left. apply sa_rec with (L := fae E \u fa_tt A1 \u fa_tt A2 \u {{X}}); intros Y HY.
      * inversion HA; subst.
        match goal with Hx : forall Z : atom, Z `notin` ?L -> @?P Z |- _ =>
          destruct (atom_fresh (L \u fae E \u fa_tt A1)) as [Z0 HZ0];
          apply WF_rename_open with (p := Z0); [simpl; fsetdec | apply Hx; fsetdec]
        end.
      * inversion HB; subst.
        match goal with Hx : forall Z : atom, Z `notin` ?L -> @?P Z |- _ =>
          destruct (atom_fresh (L \u fae E \u fa_tt A2)) as [Z0 HZ0];
          apply WF_rename_open with (p := Z0); [simpl; fsetdec | apply Hx; fsetdec]
        end.
      * apply sub_rename_unf with (p := X); auto; fsetdec.
    + right. intro Hs. inversion Hs; subst; try rt_contra.
      match goal with Hx : forall Y : atom, Y `notin` ?L0 -> @?P Y |- _ =>
        destruct (atom_fresh (L0 \u fae E \u fa_tt A1 \u fa_tt A2 \u {{X}})) as [Y0 HY0];
        apply Hb; apply sub_rename_unf with (p := Y0); [fsetdec | fsetdec | fsetdec | apply Hx; fsetdec]
      end.
  - (* label *)
    destruct B as [ | | k' | Y | B1 B2 | S2 T2 | B1 | l' B1 | | j B1 B2]; try solve [no_sub].
    destruct (l == l') as [Heq|Hneq]; [subst|no_sub].
    cbn [tw] in Hm.
    destruct (IHn E A1 B1 ltac:(unfold msr; lia)) as [H1|H1]; [|no_sub].
    left. apply sa_label; auto.
  - (* rcd_nil *)
    destruct B as [ | | k' | Y | B1 B2 | S2 T2 | B1 | l' B1 | | j B1 B2]; try solve [no_sub];
      (apply sub_dec_rcd; [constructor | constructor | auto | auto | auto | ];
       intros t1 t2 Ht1 Ht2; apply IHn; unfold msr;
       pose proof (In_fields_tw _ t1 (varw E) rho1 Ht1);
       pose proof (In_fields_tw _ t2 (varw E) rho1 Ht2); lia).
  - (* rcd_cons *)
    destruct B as [ | | k' | Y | B1 B2 | S2 T2 | B1 | l' B1 | | j B1 B2]; try solve [no_sub];
      (apply sub_dec_rcd; [constructor | constructor | auto | auto | auto | ];
       intros t1 t2 Ht1 Ht2; apply IHn; unfold msr;
       pose proof (In_fields_tw _ t1 (varw E) rho1 Ht1);
       pose proof (In_fields_tw _ t2 (varw E) rho1 Ht2); lia).
Qed.

Set Implicit Arguments.

Theorem decidability : forall A B E,
{sub E A B} + {~ sub E A B}.
Proof. intros. apply (sub_dec_aux (S (msr E A B))). lia. Qed.
