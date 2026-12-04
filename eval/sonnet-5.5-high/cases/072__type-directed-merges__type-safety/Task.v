Require Import Metalib.Metatheory.
Require Import syntax_ott.
From Stdlib Require Import Lia.

(** ---------- Types: topLike and subtyping ---------- *)

Lemma topLike_dec : forall A, topLike A \/ ~ topLike A.
Proof.
  induction A.
  - right; intro H; inversion H.
  - left; constructor.
  - destruct IHA2.
    + left; constructor; auto.
    + right; intro HH; inversion HH; auto.
  - destruct IHA1, IHA2.
    + left; constructor; auto.
    + right; intro HH; inversion HH; auto.
    + right; intro HH; inversion HH; auto.
    + right; intro HH; inversion HH; auto.
Qed.

Lemma sub_topLike : forall B, sub t_top B -> topLike B.
Proof.
  intros B H.
  remember t_top as T eqn:E.
  induction H; try discriminate; subst.
  - constructor.
  - constructor; auto.
  - constructor; auto.
Qed.

Lemma topLike_sub_all : forall C, topLike C -> forall A, sub A C.
Proof.
  intros C H; induction H; intros A'.
  - apply S_top.
  - apply S_andr; auto.
  - apply S_toparr; auto.
Qed.

Lemma topLike_sub : forall A B, sub A B -> topLike A -> topLike B.
Proof.
  intros A B Hs; induction Hs; intros HT.
  - inversion HT.
  - constructor.
  - constructor; eapply sub_topLike; eassumption.
  - inversion HT; subst; constructor; auto.
  - inversion HT; subst; auto.
  - inversion HT; subst; auto.
  - constructor; auto.
Qed.

Lemma sub_and_inv : forall A B C, sub A (t_and B C) -> sub A B /\ sub A C.
Proof.
  intros A B C H.
  remember (t_and B C) as T eqn:E.
  induction H; try discriminate; inversion E; subst.
  - destruct IHsub as [? ?]; auto; split; apply S_andl1; auto.
  - destruct IHsub as [? ?]; auto; split; apply S_andl2; auto.
  - auto.
Qed.

Lemma sub_refl : forall A, sub A A.
Proof.
  induction A.
  - apply S_z.
  - apply S_top.
  - apply S_arr; auto.
  - apply S_andr; [apply S_andl1 | apply S_andl2]; auto.
Qed.

Fixpoint tsize (A:typ) : nat :=
  match A with
  | t_arrow A B => S (tsize A + tsize B)
  | t_and A B => S (tsize A + tsize B)
  | _ => 1
  end.

Lemma tsize_pos : forall A, 1 <= tsize A.
Proof. destruct A; simpl; lia. Qed.

Create HintDb szh.
Hint Extern 1 (_ <= _) => simpl in *; lia : szh.

Lemma sub_trans_n : forall n A B C,
    sub A B -> sub B C -> tsize A + tsize B + tsize C <= n -> sub A C.
Proof.
  induction n; intros A B C H1 H2 Hn.
  - pose proof (tsize_pos A); lia.
  - assert (H2c := H2); inversion H2c; subst.
    + exact H1.
    + apply S_top.
    + apply S_toparr; auto.
    + (* arrow / arrow *)
      assert (H1c := H1); inversion H1c; subst.
      * apply S_toparr. apply topLike_sub_all.
        eapply topLike_sub; [eassumption | apply sub_topLike; assumption].
      * apply S_arr; eauto 4 with szh.
      * apply S_andl1; eauto 4 with szh.
      * apply S_andl2; eauto 4 with szh.
    + assert (H1c := H1); inversion H1c; subst.
      * apply S_andl1; eauto 4 with szh.
      * apply S_andl2; eauto 4 with szh.
      * eauto 4 with szh.
    + assert (H1c := H1); inversion H1c; subst.
      * apply S_andl1; eauto 4 with szh.
      * apply S_andl2; eauto 4 with szh.
      * eauto 4 with szh.
    + apply S_andr; eauto 4 with szh.
Qed.

Lemma sub_trans : forall A B C, sub A B -> sub B C -> sub A C.
Proof. intros; eapply sub_trans_n; eauto. Qed.

(** ---------- Locally nameless infrastructure ---------- *)

Fixpoint fv_exp (e:exp) : vars :=
  match e with
  | e_var_b _ => {}
  | e_var_f x => {{x}}
  | e_top => {}
  | e_lit _ => {}
  | e_abs _ e _ => fv_exp e
  | e_fixpoint e _ => fv_exp e
  | e_app e1 e2 => fv_exp e1 `union` fv_exp e2
  | e_merge e1 e2 => fv_exp e1 `union` fv_exp e2
  | e_anno e _ => fv_exp e
  end.

Fixpoint subst_exp (u:exp) (y:var) (e:exp) : exp :=
  match e with
  | e_var_b n => e_var_b n
  | e_var_f x => if x == y then u else e_var_f x
  | e_top => e_top
  | e_lit i5 => e_lit i5
  | e_abs A e B => e_abs A (subst_exp u y e) B
  | e_fixpoint e A => e_fixpoint (subst_exp u y e) A
  | e_app e1 e2 => e_app (subst_exp u y e1) (subst_exp u y e2)
  | e_merge e1 e2 => e_merge (subst_exp u y e1) (subst_exp u y e2)
  | e_anno e A => e_anno (subst_exp u y e) A
  end.

Fixpoint lc_at (n:nat) (e:exp) : Prop :=
  match e with
  | e_var_b m => m < n
  | e_var_f _ => True
  | e_top => True
  | e_lit _ => True
  | e_abs _ e _ => lc_at (S n) e
  | e_fixpoint e _ => lc_at (S n) e
  | e_app e1 e2 => lc_at n e1 /\ lc_at n e2
  | e_merge e1 e2 => lc_at n e1 /\ lc_at n e2
  | e_anno e _ => lc_at n e
  end.

Fixpoint esize (e:exp) : nat :=
  match e with
  | e_abs _ e _ => S (esize e)
  | e_fixpoint e _ => S (esize e)
  | e_app e1 e2 => S (esize e1 + esize e2)
  | e_merge e1 e2 => S (esize e1 + esize e2)
  | e_anno e _ => S (esize e)
  | _ => 1
  end.

Lemma lc_at_open_rec_id : forall e n k u,
    lc_at n e -> n <= k -> open_exp_wrt_exp_rec k u e = e.
Proof.
  induction e; simpl; intros n0 k u H Hk; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; auto; lia.
  - rewrite (IHe (S n0) (S k)); auto; lia.
  - rewrite (IHe (S n0) (S k)); auto; lia.
  - destruct H; rewrite (IHe1 n0 k), (IHe2 n0 k); auto.
  - destruct H; rewrite (IHe1 n0 k), (IHe2 n0 k); auto.
  - rewrite (IHe n0 k); auto.
Qed.

Lemma lc_at_open : forall e n k x,
    lc_at n (open_exp_wrt_exp_rec k (e_var_f x) e) -> k <= n -> lc_at (S n) e.
Proof.
  induction e; simpl; intros n0 k x0 H Hk; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl in H; lia.
  - eapply IHe; [eassumption | lia].
  - eapply IHe; [eassumption | lia].
  - destruct H; split; eauto.
  - destruct H; split; eauto.
  - eauto.
Qed.

Lemma lc_at_close : forall e n x,
    lc_at (S n) e -> lc_at n (open_exp_wrt_exp_rec n (e_var_f x) e).
Proof.
  induction e; simpl; intros n0 x0 H; auto.
  - destruct (lt_eq_lt_dec n n0) as [[?|?]|?]; simpl; lia.
  - destruct H; split; auto.
  - destruct H; split; auto.
Qed.

Lemma esize_open : forall e k x,
    esize (open_exp_wrt_exp_rec k (e_var_f x) e) = esize e.
Proof.
  induction e; simpl; intros; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
Qed.

Lemma lc_exp_of_lc_at_n : forall n e, esize e <= n -> lc_at 0 e -> lc_exp e.
Proof.
  induction n; intros e Hs Hl.
  - destruct e; simpl in Hs; lia.
  - destruct e; simpl in *; try (constructor; fail).
    + lia.
    + constructor; intro x. apply IHn.
      * unfold open_exp_wrt_exp. rewrite esize_open; lia.
      * unfold open_exp_wrt_exp. apply (lc_at_close e 0); auto.
    + constructor; intro x. apply IHn.
      * unfold open_exp_wrt_exp. rewrite esize_open; lia.
      * unfold open_exp_wrt_exp. apply (lc_at_close e 0); auto.
    + destruct Hl. constructor; apply IHn; auto; lia.
    + destruct Hl. constructor; apply IHn; auto; lia.
    + constructor; apply IHn; auto; lia.
Qed.

Lemma fv_open_rec_lower : forall e k u,
    fv_exp e [<=] fv_exp (open_exp_wrt_exp_rec k u e).
Proof.
  induction e; simpl; intros; try fsetdec.
  - apply IHe.
  - apply IHe.
  - specialize (IHe1 k u); specialize (IHe2 k u); fsetdec.
  - specialize (IHe1 k u); specialize (IHe2 k u); fsetdec.
  - apply IHe.
Qed.

Lemma subst_fresh : forall e u x, x `notin` fv_exp e -> subst_exp u x e = e.
Proof.
  induction e; simpl; intros u x0 H; auto.
  - destruct (x == x0); [fsetdec | auto].
  - rewrite IHe; auto.
  - rewrite IHe; auto.
  - rewrite IHe1, IHe2; auto.
  - rewrite IHe1, IHe2; auto.
  - rewrite IHe; auto.
Qed.

Lemma subst_open_rec : forall e v x u k,
    lc_at 0 v ->
    subst_exp v x (open_exp_wrt_exp_rec k u e) =
    open_exp_wrt_exp_rec k (subst_exp v x u) (subst_exp v x e).
Proof.
  induction e; simpl; intros v x0 u k Hv; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
  - destruct (x == x0); simpl.
    + rewrite (lc_at_open_rec_id v 0 k); auto; lia.
    + auto.
  - rewrite IHe; auto.
  - rewrite IHe; auto.
  - rewrite IHe1, IHe2; auto.
  - rewrite IHe1, IHe2; auto.
  - rewrite IHe; auto.
Qed.

Lemma subst_open_var : forall e v x y,
    y <> x -> lc_at 0 v ->
    subst_exp v x (open_exp_wrt_exp e (e_var_f y)) =
    open_exp_wrt_exp (subst_exp v x e) (e_var_f y).
Proof.
  intros. unfold open_exp_wrt_exp. rewrite subst_open_rec; auto.
  simpl. destruct (y == x); [contradiction | auto].
Qed.

Lemma subst_intro : forall e u x k,
    x `notin` fv_exp e ->
    open_exp_wrt_exp_rec k u e = subst_exp u x (open_exp_wrt_exp_rec k (e_var_f x) e).
Proof.
  induction e; simpl; intros u x0 k H; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
    destruct (x0 == x0); [auto | congruence].
  - destruct (x == x0); [fsetdec | auto].
  - rewrite <- IHe; auto.
  - rewrite <- IHe; auto.
  - rewrite <- IHe1, <- IHe2; auto.
  - rewrite <- IHe1, <- IHe2; auto.
  - rewrite <- IHe; auto.
Qed.

(** ---------- Typing infrastructure ---------- *)

Lemma typ_lc_at : forall G e A, Etyping G e A -> lc_at 0 e.
  intros G e A H; induction H; simpl; auto;
    try (destruct (atom_fresh L) as [x Hx]; apply (lc_at_open _ 0 0 x); [apply H0; auto | auto]; fail);
    try (eauto; fail).
Qed.

Lemma typ_lc : forall G e A, Etyping G e A -> lc_exp e.
Proof.
  intros. eapply lc_exp_of_lc_at_n; [apply le_n | eapply typ_lc_at; eauto].
Qed.

Lemma typ_uniq : forall G e A, Etyping G e A -> uniq G.
Proof.
  intros G e A H; induction H; auto.
  - destruct (atom_fresh L) as [x Hx].
    specialize (H0 x Hx). apply uniq_cons_iff in H0; tauto.
  - destruct (atom_fresh L) as [x Hx].
    specialize (H0 x Hx). apply uniq_cons_iff in H0; tauto.
Qed.

Lemma typ_closed : forall G e A, Etyping G e A -> fv_exp e [<=] dom G.
Proof.
  intros G e A H; induction H; simpl; try fsetdec.
  - intros a Ha. apply binds_In in H0. fsetdec.
  - destruct (atom_fresh (L `union` fv_exp e)) as [x Hx].
    assert (Hn : x `notin` L) by fsetdec.
    specialize (H0 x Hn). simpl in H0.
    pose proof (fv_open_rec_lower e 0 (e_var_f x)) as Hl.
    unfold open_exp_wrt_exp in H0. fsetdec.
  - destruct (atom_fresh (L `union` fv_exp e)) as [x Hx].
    assert (Hn : x `notin` L) by fsetdec.
    specialize (H0 x Hn). simpl in H0.
    pose proof (fv_open_rec_lower e 0 (e_var_f x)) as Hl.
    unfold open_exp_wrt_exp in H0. fsetdec.
Qed.

Lemma typ_weaken : forall G e A, Etyping G e A ->
    forall G', uniq (G ++ G') -> Etyping (G ++ G') e A.
Proof.
  intros G e A H; induction H; intros G' Hu.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto using binds_app_l.
  - eapply Etyp_abs with (L := L `union` dom (G ++ G')); [| eauto | eauto].
    intros x Hx. apply H0; [fsetdec |]. simpl.
    apply uniq_cons_iff; split; auto; fsetdec.
  - econstructor; eauto.
  - econstructor; eauto.
  - econstructor; eauto.
  - apply Etyp_fix with (L := L `union` dom (G ++ G')).
    intros x Hx. apply H0; [fsetdec |]. simpl.
    apply uniq_cons_iff; split; auto; fsetdec.
  - apply Etyp_mergev with (A := A) (B := B); auto.
Qed.

Lemma typ_subst : forall G e B, Etyping G e B ->
    forall G2 G1 x A v, G = G2 ++ x ~ A ++ G1 -> Etyping nil v A ->
    Etyping (G2 ++ G1) (subst_exp v x e) B.
Proof.
  intros G e B H; induction H; intros G2 G1 x0 A0 v Heq Hv; subst.
  - constructor. eapply uniq_remove_mid; eauto.
  - constructor. eapply uniq_remove_mid; eauto.
  - simpl. destruct (x == x0).
    + subst. assert (A = A0) by (eapply binds_mid_eq; eauto). subst.
      pose proof (typ_weaken _ _ _ Hv (G2 ++ G1)) as Hw. simpl in Hw.
      apply Hw. eapply uniq_remove_mid; eauto.
    + constructor.
      * eapply uniq_remove_mid; eauto.
      * eapply binds_remove_mid; eauto.
  - simpl. eapply Etyp_abs with (L := L `union` {{x0}}); [| eauto | eauto].
    intros y Hy.
    assert (y <> x0) by fsetdec.
    rewrite <- (subst_open_var e v x0 y); [| assumption | eapply typ_lc_at; eauto].
    apply (H0 y ltac:(fsetdec) ((y,A) :: G2) G1 x0 A0 v); auto.
  - simpl. econstructor; eauto.
  - simpl. econstructor; eauto.
  - simpl. econstructor; eauto.
  - simpl. apply Etyp_fix with (L := L `union` {{x0}}).
    intros y Hy.
    assert (y <> x0) by fsetdec.
    rewrite <- (subst_open_var e v x0 y); [| assumption | eapply typ_lc_at; eauto].
    apply (H0 y ltac:(fsetdec) ((y,A) :: G2) G1 x0 A0 v); auto.
  - simpl.
    assert (x0 `notin` fv_exp v1) by (pose proof (typ_closed _ _ _ H1); simpl in *; fsetdec).
    assert (x0 `notin` fv_exp v2) by (pose proof (typ_closed _ _ _ H2); simpl in *; fsetdec).
    rewrite (subst_fresh v1), (subst_fresh v2); auto.
    apply Etyp_mergev with (A := A) (B := B); auto.
    eapply uniq_remove_mid; eauto.
Qed.

Lemma typ_subst_open : forall e A B x v,
    Etyping (x ~ A) (open_exp_wrt_exp e (e_var_f x)) B ->
    x `notin` fv_exp e -> Etyping nil v A ->
    Etyping nil (open_exp_wrt_exp e v) B.
Proof.
  intros e A B x v H Hx Hv.
  unfold open_exp_wrt_exp. rewrite (subst_intro e v x 0 Hx).
  eapply (typ_subst (x ~ A) _ B H nil nil x A v); eauto.
Qed.

(** ---------- Values, inversions ---------- *)

Lemma value_no_step : forall v, value v -> forall e', step v e' -> False.
Proof.
  intros v H; induction H; intros e' Hs; inversion Hs; subst; eauto.
Qed.

Lemma merge_inv0 : forall e1 e2 T, Etyping nil (e_merge e1 e2) T ->
    exists A B, T = t_and A B /\ Etyping nil e1 A /\ Etyping nil e2 B /\
                (disjointSpec A B \/ consistencySpec e1 e2).
Proof.
  intros e1 e2 T H; inversion H; subst.
  - exists A, B; repeat split; auto.
  - exists A, B; repeat split; auto.
Qed.

Lemma abs_inv : forall G A e D T, Etyping G (e_abs A e D) T ->
    exists L C B, T = t_arrow C D /\
      (forall x, x `notin` L -> Etyping ((x, A) :: G) (open_exp_wrt_exp e (e_var_f x)) B) /\
      sub C A /\ sub B D.
Proof.
  intros G A e D T H; inversion H; subst.
  exists L, C, B; repeat split; auto.
Qed.

Lemma lit_inv : forall G i5 T, Etyping G (e_lit i5) T -> T = t_int.
Proof. intros; inversion H; auto. Qed.

Lemma top_inv : forall G T, Etyping G e_top T -> T = t_top.
Proof. intros; inversion H; auto. Qed.

(** ---------- Relaxed subtyping (ignoring arrow domains) ---------- *)

Inductive subc : typ -> typ -> Prop :=
  | SC_z : subc t_int t_int
  | SC_top : forall A, subc A t_top
  | SC_toparr : forall A B1 B2, sub t_top B2 -> subc A (t_arrow B1 B2)
  | SC_arr : forall A1 A2 B1 B2, subc A2 B2 -> subc (t_arrow A1 A2) (t_arrow B1 B2)
  | SC_andl1 : forall A1 A2 A3, subc A1 A3 -> subc (t_and A1 A2) A3
  | SC_andl2 : forall A1 A2 A3, subc A2 A3 -> subc (t_and A1 A2) A3
  | SC_andr : forall A1 A2 A3, subc A1 A2 -> subc A1 A3 -> subc A1 (t_and A2 A3).

Lemma sub_subc : forall A B, sub A B -> subc A B.
Proof.
  intros A B H; induction H; eauto using SC_z, SC_top, SC_toparr, SC_arr, SC_andl1, SC_andl2, SC_andr.
Qed.

Fixpoint dsubst (Z C:typ) : typ :=
  match C with
  | t_arrow _ B => t_arrow Z (dsubst Z B)
  | t_and A B => t_and (dsubst Z A) (dsubst Z B)
  | _ => C
  end.

Fixpoint allDom (Z A:typ) : Prop :=
  match A with
  | t_arrow X Y => sub Z X /\ allDom Z Y
  | t_and X Y => allDom Z X /\ allDom Z Y
  | _ => True
  end.

Fixpoint domc (A:typ) : typ :=
  match A with
  | t_arrow X Y => t_and X (domc Y)
  | t_and X Y => t_and (domc X) (domc Y)
  | _ => t_top
  end.

Lemma allDom_mono : forall A Z Z', allDom Z A -> sub Z' Z -> allDom Z' A.
Proof.
  induction A; simpl; intros; auto.
  - destruct H; split; eauto using sub_trans.
  - destruct H; split; eauto.
Qed.

Lemma allDom_domc : forall A, allDom (domc A) A.
Proof.
  induction A; simpl; auto.
  - split.
    + apply S_andl1; apply sub_refl.
    + eapply allDom_mono; [apply IHA2 |]. apply S_andl2; apply sub_refl.
  - split.
    + eapply allDom_mono; [apply IHA1 |]. apply S_andl1; apply sub_refl.
    + eapply allDom_mono; [apply IHA2 |]. apply S_andl2; apply sub_refl.
Qed.

Lemma dsubst_topLike : forall Z C, topLike C <-> topLike (dsubst Z C).
Proof.
  induction C; simpl; split; intros H; try (inversion H; fail); auto.
  - inversion H; subst; constructor; apply IHC2; auto.
  - inversion H; subst; constructor; apply IHC2; auto.
  - inversion H; subst; constructor; [apply IHC1 | apply IHC2]; auto.
  - inversion H; subst; constructor; [apply IHC1 | apply IHC2]; auto.
Qed.

Lemma subc_dsubst : forall A C, subc A C -> forall Z, allDom Z A -> sub A (dsubst Z C).
Proof.
  intros A C H; induction H; intros Z HZ; simpl in *.
  - apply S_z.
  - apply S_top.
  - apply S_toparr. apply topLike_sub_all. apply dsubst_topLike.
    apply sub_topLike; auto.
  - destruct HZ. apply S_arr; auto.
  - destruct HZ. apply S_andl1; auto.
  - destruct HZ. apply S_andl2; auto.
  - apply S_andr; auto.
Qed.

Lemma disj_c : forall A B C, disjointSpec A B -> subc A C -> subc B C -> topLike C.
Proof.
  intros A B C Hd H1 H2.
  set (Z := t_and (domc A) (domc B)).
  assert (HA : allDom Z A).
  { eapply allDom_mono; [apply allDom_domc | apply S_andl1; apply sub_refl]. }
  assert (HB : allDom Z B).
  { eapply allDom_mono; [apply allDom_domc | apply S_andl2; apply sub_refl]. }
  apply (dsubst_topLike Z).
  apply Hd; eapply subc_dsubst; eauto.
Qed.

(** ---------- Typed reduction ---------- *)

Fixpoint topval (C:typ) : exp :=
  match C with
  | t_arrow _ B => e_abs t_top e_top B
  | t_and A B => e_merge (topval A) (topval B)
  | _ => e_top
  end.

Lemma tl_unique : forall v C x, TypedReduce v C x -> topLike C -> x = topval C.
Proof.
  intros v C x H; induction H; intros Ht; simpl; auto.
  - inversion Ht.
  - inversion Ht; subst; contradiction.
  - inversion Ht; subst. rewrite IHTypedReduce1, IHTypedReduce2; auto.
Qed.

Lemma tr_inv_sub : forall v C x, TypedReduce v C x ->
    forall T, Etyping nil v T -> subc T C.
Proof.
  intros v C x H; induction H; intros T HT.
  - apply lit_inv in HT; subst; apply SC_z.
  - apply SC_top.
  - apply SC_toparr; apply topLike_sub_all; auto.
  - destruct (abs_inv _ _ _ _ _ HT) as (L & C1 & B1 & -> & _ & _ & Hs).
    apply SC_arr. apply sub_subc; auto.
  - destruct (merge_inv0 _ _ _ HT) as (A1 & B1 & -> & Q1 & Q2 & _).
    apply SC_andl1; auto.
  - destruct (merge_inv0 _ _ _ HT) as (A1 & B1 & -> & Q1 & Q2 & _).
    apply SC_andl2; auto.
  - apply SC_andr; auto.
Qed.

Lemma cons_disj : forall v1 v2 A B,
    Etyping nil v1 A -> Etyping nil v2 B -> disjointSpec A B ->
    consistencySpec v1 v2.
Proof.
  intros v1 v2 A B H1 H2 Hd C x y Hx Hy.
  assert (HT : topLike C).
  { apply (disj_c A B C Hd); [eapply tr_inv_sub; [exact Hx | exact H1] | eapply tr_inv_sub; [exact Hy | exact H2]]. }
  rewrite (tl_unique _ _ _ Hx HT), (tl_unique _ _ _ Hy HT); auto.
Qed.

Lemma merge_cons : forall v1 v2 T, Etyping nil (e_merge v1 v2) T -> consistencySpec v1 v2.
Proof.
  intros v1 v2 T H.
  destruct (merge_inv0 _ _ _ H) as (A & B & _ & H1 & H2 & [Hd | Hc]); auto.
  eapply cons_disj; eauto.
Qed.

Lemma tr_and_inv : forall v A B y, TypedReduce v (t_and A B) y ->
    exists y1 y2, y = e_merge y1 y2 /\ TypedReduce v A y1 /\ TypedReduce v B y2.
Proof.
  intros v A B y H; inversion H; subst.
  - match goal with [ H : ord (t_and _ _) |- _ ] => inversion H end.
  - match goal with [ H : ord (t_and _ _) |- _ ] => inversion H end.
  - eauto.
Qed.

Lemma tr_det : forall v C x, TypedReduce v C x ->
    forall T y, Etyping nil v T -> TypedReduce v C y -> x = y.
Proof.
  intros v C x H; induction H; intros T y HT Hs2.
  - inversion Hs2; subst; auto.
  - rewrite (tl_unique _ _ _ Hs2 TL_top); auto.
  - rewrite (tl_unique _ _ _ Hs2 (TL_arr _ _ H0)); auto.
  - inversion Hs2; subst; try reflexivity;
      try (exfalso; match goal with [ H : ~ topLike ?D, H' : topLike ?D |- _ ] => exact (H H') end).
  - destruct (topLike_dec A) as [Ht | Hn].
    + assert (Hx : TypedReduce (e_merge v1 v2) A v1') by (eapply TReduce_mergevl; eauto).
      rewrite (tl_unique _ _ _ Hs2 Ht), (tl_unique _ _ _ Hx Ht); auto.
    + destruct (merge_inv0 _ _ _ HT) as (A1 & B1 & -> & Q1 & Q2 & _).
      inversion Hs2; subst.
      * exfalso; apply Hn; constructor.
      * exfalso; apply Hn; constructor; auto.
      * eapply IHTypedReduce; eauto.
      * eapply (merge_cons _ _ _ HT); eassumption.
      * inversion H1.
  - destruct (topLike_dec A) as [Ht | Hn].
    + assert (Hx : TypedReduce (e_merge v1 v2) A v2') by (eapply TReduce_mergevr; eauto).
      rewrite (tl_unique _ _ _ Hs2 Ht), (tl_unique _ _ _ Hx Ht); auto.
    + destruct (merge_inv0 _ _ _ HT) as (A1 & B1 & -> & Q1 & Q2 & _).
      inversion Hs2; subst.
      * exfalso; apply Hn; constructor.
      * exfalso; apply Hn; constructor; auto.
      * symmetry; eapply (merge_cons _ _ _ HT); eassumption.
      * eapply IHTypedReduce; eauto.
      * inversion H1.
  - destruct (tr_and_inv _ _ _ _ Hs2) as (y1 & y2 & -> & Ha & Hb).
    rewrite (IHTypedReduce1 _ _ HT Ha), (IHTypedReduce2 _ _ HT Hb); auto.
Qed.

Lemma tr_lc : forall v A v', TypedReduce v A v' -> lc_exp v.
Proof.
  intros v A v' H; induction H; try assumption; try (constructor; auto).
Qed.

Lemma comp_ord : forall v A v1, TypedReduce v A v1 ->
    forall C x, TypedReduce v1 C x -> ord C -> TypedReduce v C x.
Proof.
  intros v A v1 H; induction H; intros C0 x0 Hs Ho.
  - exact Hs.
  - inversion Hs; subst; try (inversion Ho; fail); eauto using TReduce_top, TReduce_toparr.
  - inversion Hs; subst; try (inversion Ho; fail); eauto using TReduce_top, TReduce_toparr.
    exfalso. match goal with [ H : ~ topLike ?D |- _ ] => apply H end.
    eapply topLike_sub; eauto.
  - inversion Hs; subst; try (inversion Ho; fail); eauto using TReduce_top, TReduce_toparr.
    eapply TReduce_arrow; eauto using sub_trans.
  - eapply TReduce_mergevl; eauto.
  - eapply TReduce_mergevr; eauto.
  - pose proof (tr_lc _ _ _ H) as Hlc.
    inversion Hs; subst; try (inversion Ho; fail);
      eauto using TReduce_top, TReduce_toparr, TReduce_mergevl, TReduce_mergevr.
Qed.

Lemma comp : forall C v1 x, TypedReduce v1 C x ->
    forall v A, TypedReduce v A v1 -> TypedReduce v C x.
Proof.
  induction C; intros v1 x H v A0 H0.
  - eapply comp_ord; eauto; constructor.
  - eapply comp_ord; eauto; constructor.
  - eapply comp_ord; eauto; constructor.
  - destruct (tr_and_inv _ _ _ _ H) as (y1 & y2 & -> & Ha & Hb).
    econstructor; eauto.
Qed.

Lemma cons_results : forall v T A B v1 v2,
    Etyping nil v T -> TypedReduce v A v1 -> TypedReduce v B v2 ->
    consistencySpec v1 v2.
Proof.
  intros v T A B v1 v2 HT H1 H2 C x y Hx Hy.
  exact (tr_det v C x (comp C v1 x Hx v A H1) T y HT (comp C v2 y Hy v B H2)).
Qed.

Lemma tr_value : forall v A v', TypedReduce v A v' -> value v -> value v'.
Proof.
  intros v A v' H; induction H; intros Hv.
  - constructor.
  - constructor.
  - constructor. constructor. intro x. unfold open_exp_wrt_exp. simpl. constructor.
  - inversion H; subst. constructor. constructor. auto.
  - inversion Hv; subst; auto.
  - inversion Hv; subst; auto.
  - constructor; auto.
Qed.

Lemma tr_typed : forall v A v', TypedReduce v A v' ->
    value v -> forall T, Etyping nil v T -> Etyping nil v' A.
Proof.
  intros v A v' H; induction H; intros Hv T HT.
  - apply Etyp_lit; constructor.
  - apply Etyp_top; constructor.
  - eapply Etyp_abs with (L := {}) (B := t_top); [| apply S_top | apply topLike_sub_all; auto].
    intros x Hx. unfold open_exp_wrt_exp; simpl.
    apply Etyp_top. constructor; [constructor | simpl; fsetdec].
  - destruct (abs_inv _ _ _ _ _ HT) as (L & C1 & B1 & -> & Hb & _ & Hs).
    eapply Etyp_abs; [exact Hb | assumption | eapply sub_trans; eassumption].
  - inversion Hv; subst.
    destruct (merge_inv0 _ _ _ HT) as (A1 & B1 & -> & Q1 & Q2 & _).
    eauto.
  - inversion Hv; subst.
    destruct (merge_inv0 _ _ _ HT) as (A1 & B1 & -> & Q1 & Q2 & _).
    eauto.
  - eapply Etyp_mergev; [constructor | | eauto | eauto | ].
    + constructor; eapply tr_value; eauto.
    + eapply cons_results; eauto.
Qed.

Lemma value_int : forall v, value v -> Etyping nil v t_int -> exists i, v = e_lit i.
Proof.
  intros v Hv Ht; inversion Hv; subst.
  - apply top_inv in Ht; discriminate.
  - eauto.
  - destruct (abs_inv _ _ _ _ _ Ht) as (L & C1 & B1 & Heq & _); discriminate.
  - destruct (merge_inv0 _ _ _ Ht) as (A1 & B1 & Heq & _); discriminate.
Qed.

Lemma value_arrow : forall v A B, value v -> Etyping nil v (t_arrow A B) ->
    exists A0 e, v = e_abs A0 e B /\ sub A A0.
Proof.
  intros v A B Hv Ht; inversion Hv; subst.
  - apply top_inv in Ht; discriminate.
  - apply lit_inv in Ht; discriminate.
  - destruct (abs_inv _ _ _ _ _ Ht) as (L & C1 & B1 & Heq & _ & Hs & _).
    inversion Heq; subst. eauto.
  - destruct (merge_inv0 _ _ _ Ht) as (A1 & B1 & Heq & _); discriminate.
Qed.

Lemma value_and : forall v A B, value v -> Etyping nil v (t_and A B) ->
    exists v1 v2, v = e_merge v1 v2 /\ value v1 /\ value v2 /\
                  Etyping nil v1 A /\ Etyping nil v2 B.
Proof.
  intros v A B Hv Ht; inversion Hv; subst.
  - apply top_inv in Ht; discriminate.
  - apply lit_inv in Ht; discriminate.
  - destruct (abs_inv _ _ _ _ _ Ht) as (L & C1 & B1 & Heq & _); discriminate.
  - destruct (merge_inv0 _ _ _ Ht) as (A1 & B1 & Heq & ?); inversion Heq; subst.
    exists v1, v2; intuition.
Qed.

Lemma tr_exists_ord : forall A C, sub C A -> ord A ->
    forall v, value v -> Etyping nil v C -> exists v', TypedReduce v A v'.
Proof.
  intros A C Hs; induction Hs; intros Ho v Hv Ht.
  - destruct (value_int _ Hv Ht) as [i ->]. eauto using TypedReduce.
  - eauto using TypedReduce, typ_lc.
  - eauto using TypedReduce, typ_lc, sub_topLike.
  - destruct (value_arrow _ _ _ Hv Ht) as (A0 & e & -> & Hsub).
    destruct (topLike_dec B2).
    + eexists. apply TReduce_toparr; auto. eapply typ_lc; eauto.
    + eexists. eapply TReduce_arrow; eauto using sub_trans.
      eapply typ_lc; eauto.
  - destruct (value_and _ _ _ Hv Ht) as (v1 & v2 & -> & Hv1 & Hv2 & Ht1 & Ht2).
    destruct (IHHs Ho v1 Hv1 Ht1) as [v1' ?].
    eexists. eapply TReduce_mergevl; eauto. eapply typ_lc; eauto.
  - destruct (value_and _ _ _ Hv Ht) as (v1 & v2 & -> & Hv1 & Hv2 & Ht1 & Ht2).
    destruct (IHHs Ho v2 Hv2 Ht2) as [v2' ?].
    eexists. eapply TReduce_mergevr; eauto. eapply typ_lc; eauto.
  - inversion Ho.
Qed.

Lemma tr_exists : forall A C, sub C A ->
    forall v, value v -> Etyping nil v C -> exists v', TypedReduce v A v'.
Proof.
  induction A; intros C Hs v Hv Ht.
  - eapply tr_exists_ord; eauto; constructor.
  - eapply tr_exists_ord; eauto; constructor.
  - eapply tr_exists_ord; eauto; constructor.
  - apply sub_and_inv in Hs as [H1 H2].
    destruct (IHA1 _ H1 v Hv Ht) as [v1 ?].
    destruct (IHA2 _ H2 v Hv Ht) as [v2 ?].
    eexists. econstructor; eauto.
Qed.

Lemma app_inv : forall G e1 e2 T, Etyping G (e_app e1 e2) T ->
    exists A, Etyping G e1 (t_arrow A T) /\ Etyping G e2 A.
Proof. intros G e1 e2 T H; inversion H; subst; eauto. Qed.

Lemma anno_inv : forall G e A T, Etyping G (e_anno e A) T ->
    T = A /\ exists B, Etyping G e B /\ sub B A.
Proof. intros G e A T H; inversion H; subst; eauto. Qed.

Lemma fix_inv : forall G e A T, Etyping G (e_fixpoint e A) T ->
    T = A /\ exists L, forall x, x `notin` L ->
      Etyping ((x, A) :: G) (open_exp_wrt_exp e (e_var_f x)) A.
Proof. intros G e A T H; inversion H; subst; eauto. Qed.

Theorem preservation : forall e e' A,
    Etyping nil e A ->
    step e e' ->
    Etyping nil e' A.
Proof.
  intros e e' A Ht Hs. revert A Ht. induction Hs; intros T Ht.
  - destruct (app_inv _ _ _ _ Ht) as (A1 & Ha & Hv1).
    destruct (abs_inv _ _ _ _ _ Ha) as (L & C1 & B1 & Heq & Hb & Hs1 & Hs2).
    inversion Heq; subst.
    pose proof (tr_typed _ _ _ H1 H0 _ Hv1) as Hv'.
    destruct (atom_fresh (L `union` fv_exp e)) as [x Hx].
    assert (Etyping nil (open_exp_wrt_exp e v') B1).
    { eapply (typ_subst_open e _ _ x v'); [apply Hb; fsetdec | fsetdec | exact Hv']. }
    eapply Etyp_anno; eauto.
  - destruct (anno_inv _ _ _ _ Ht) as (-> & B & Hb & Hsb).
    eapply tr_typed; eauto.
  - destruct (app_inv _ _ _ _ Ht) as (A1 & Ha & Hb).
    eapply Etyp_app; eauto.
  - destruct (app_inv _ _ _ _ Ht) as (A1 & Ha & Hb).
    eapply Etyp_app; eauto.
  - inversion Ht; subst.
    + eapply Etyp_merge; eauto.
    + match goal with [ HV : value (e_merge _ _) |- _ ] => inversion HV; subst end.
      exfalso; match goal with [ Hs : step ?a _, Hv : value ?a |- _ ] => exact (value_no_step _ Hv _ Hs) end.
  - inversion Ht; subst.
    + eapply Etyp_merge; eauto.
    + match goal with [ HV : value (e_merge _ _) |- _ ] => inversion HV; subst end.
      exfalso; match goal with [ Hs : step ?a _, Hv : value ?a |- _ ] => exact (value_no_step _ Hv _ Hs) end.
  - destruct (anno_inv _ _ _ _ Ht) as (-> & B & Hb & Hsb).
    eapply Etyp_anno; eauto.
  - destruct (fix_inv _ _ _ _ Ht) as (-> & L & Hb).
    destruct (atom_fresh (L `union` fv_exp e)) as [x Hx].
    eapply (typ_subst_open e _ _ x _); [apply Hb; fsetdec | fsetdec | exact Ht].
Qed.

Theorem progress : forall e A,
    Etyping nil e A ->
    value e \/ exists e', step e e'.
Proof.
  intros e A Ht. remember (@nil (atom * typ)) as G eqn:HG.
  induction Ht; subst.
  - left; constructor.
  - left; constructor.
  - simpl in H0; contradiction.
  - left. constructor. eapply typ_lc. eapply Etyp_abs; eauto.
  - destruct (IHHt1 eq_refl) as [Hv2 | [e2' Hs2]].
    + destruct (IHHt2 eq_refl) as [Hv1 | [e1' Hs1]].
      * right. destruct (value_arrow _ _ _ Hv1 Ht2) as (A0 & e & -> & Hsub).
        destruct (tr_exists _ _ Hsub _ Hv2 Ht1) as [v' ?].
        eexists. eapply Step_beta; eauto. eapply typ_lc; eauto.
      * right. eexists. apply Step_appl; eauto. eapply typ_lc; eauto.
    + destruct (IHHt2 eq_refl) as [Hv1 | [e1' Hs1]].
      * right. eexists. apply Step_appr; eauto.
      * right. eexists. apply Step_appl; eauto. eapply typ_lc; eauto.
  - destruct (IHHt1 eq_refl) as [Hv1 | [e1' Hs1]].
    + destruct (IHHt2 eq_refl) as [Hv2 | [e2' Hs2]].
      * left. constructor; auto.
      * right. eexists. apply Step_merger; eauto.
    + right. eexists. apply Step_mergel; eauto. eapply typ_lc; eauto.
  - destruct (IHHt eq_refl) as [Hv | [e' Hs]].
    + right. destruct (tr_exists _ _ H _ Hv Ht) as [v' ?].
      eexists. eapply Step_annov; eauto.
    + right. eexists. apply Step_anno; eauto.
  - right. eexists. apply Step_fix. eapply typ_lc. eapply Etyp_fix; eauto.
  - left; auto.
Qed.
