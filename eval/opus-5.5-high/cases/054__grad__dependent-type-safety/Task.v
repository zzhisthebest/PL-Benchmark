Require Import ssreflect.

Require Import Coq.Classes.EquivDec.

Require Import Metalib.Metatheory.

Require Import Coq.Structures.Orders.

Require Import Stdlib.Init.Sumbool.

Require Import Coq.Program.Equality.

Require Import Coq.Classes.RelationClasses.

Require Import dqtt_ott.

Require Export beta.


From Stdlib Require Import Lia.
(* ===================== Locally nameless infrastructure ===================== *)

Fixpoint lcn (n:nat) (s0:tm) : Prop :=
  match s0 with
  | a_TyUnit | a_TmUnit | a_Type | a_Var_f _ => True
  | a_Var_b i => i < n
  | a_letunitB a b B => lcn n a /\ lcn n b /\ lcn n B
  | a_Pi _ A B => lcn n A /\ lcn (S n) B
  | a_Lam _ A a => lcn n A /\ lcn (S n) a
  | a_App a b => lcn n a /\ lcn n b
  | a_Box _ A => lcn n A
  | a_LetBoxB a b B => lcn n a /\ lcn (S n) b /\ lcn n B
  | a_box _ a => lcn n a
  | a_Let a b => lcn n a /\ lcn (S n) b
  | a_Sum A B => lcn n A /\ lcn n B
  | a_Inj1 a => lcn n a
  | a_Inj2 a => lcn n a
  | a_Case _ a b1 b2 B => lcn n a /\ lcn n b1 /\ lcn n b2 /\ lcn n B
  | a_Sigma _ A B => lcn n A /\ lcn (S n) B
  | a_Tensor a b => lcn n a /\ lcn n b
  | a_Spread a b B => lcn n a /\ lcn (S n) b /\ lcn n B
  end.

Fixpoint tsize (s0:tm) : nat :=
  match s0 with
  | a_TyUnit | a_TmUnit | a_Type | a_Var_f _ | a_Var_b _ => 1
  | a_letunitB a b B => S (tsize a + tsize b + tsize B)
  | a_Pi _ A B => S (tsize A + tsize B)
  | a_Lam _ A a => S (tsize A + tsize a)
  | a_App a b => S (tsize a + tsize b)
  | a_Box _ A => S (tsize A)
  | a_LetBoxB a b B => S (tsize a + tsize b + tsize B)
  | a_box _ a => S (tsize a)
  | a_Let a b => S (tsize a + tsize b)
  | a_Sum A B => S (tsize A + tsize B)
  | a_Inj1 a => S (tsize a)
  | a_Inj2 a => S (tsize a)
  | a_Case _ a b1 b2 B => S (tsize a + tsize b1 + tsize b2 + tsize B)
  | a_Sigma _ A B => S (tsize A + tsize B)
  | a_Tensor a b => S (tsize a + tsize b)
  | a_Spread a b B => S (tsize a + tsize b + tsize B)
  end.

Ltac destr_if := match goal with |- context [@eq_dec ?T ?E ?a ?b] => destruct (@eq_dec T E a b) end.
Ltac destr_if_h := match goal with H : context [@eq_dec ?T ?E ?a ?b] |- _ => destruct (@eq_dec T E a b) end.

Lemma lcn_mono : forall s0 n m, lcn n s0 -> n <= m -> lcn m s0.
Proof.
  induction s0; simpl; intros; intuition eauto with arith; try lia.
Qed.

Lemma lcn_open : forall s0 k u, lcn (S k) s0 -> lcn k u -> lcn k (open_tm_wrt_tm_rec k u s0).
Proof.
  induction s0; simpl; intros; intuition eauto using lcn_mono with arith.
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto; lia.
Qed.

Lemma lcn_open_inv : forall s0 k u, lcn k (open_tm_wrt_tm_rec k u s0) -> lcn (S k) s0.
Proof.
  induction s0; simpl; intros; intuition eauto.
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl in *; lia.
Qed.

Lemma lc_lcn : forall s0, lc_tm s0 -> lcn 0 s0.
Proof.
  destruct (atom_fresh empty) as [y _].
  induction 1; simpl; intuition eauto;
  eapply (lcn_open_inv _ 0 (a_Var_f y)); eauto.
Qed.

Lemma tsize_open_var : forall s0 k x, tsize (open_tm_wrt_tm_rec k (a_Var_f x) s0) = tsize s0.
Proof.
  induction s0; simpl; intros; auto;
  try (destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto);
  repeat match goal with H : forall k x, _ = _ |- _ => rewrite H; clear H end; auto.
Qed.

Lemma lcn_lc_aux : forall n s0, tsize s0 < n -> lcn 0 s0 -> lc_tm s0.
Proof.
  induction n; intros s0 Hs Hl; [lia|].
  destruct s0; simpl in *; try lia; intuition;
  constructor; intros; try (apply IHn; [try rewrite tsize_open_var; lia | ]); auto;
  apply lcn_open; simpl; auto.
Qed.

Lemma lcn_lc : forall s0, lcn 0 s0 -> lc_tm s0.
Proof. intros; eapply lcn_lc_aux; eauto. Qed.

Lemma lc_open_lc : forall B x u, lc_tm (open_tm_wrt_tm B (a_Var_f x)) -> lc_tm u -> lc_tm (open_tm_wrt_tm B u).
Proof.
  intros. apply lcn_lc. apply lcn_open. eapply lcn_open_inv. apply lc_lcn. eauto. apply lc_lcn; auto.
Qed.

Lemma lc_open_var : forall B x y, lc_tm (open_tm_wrt_tm B (a_Var_f x)) -> lc_tm (open_tm_wrt_tm B (a_Var_f y)).
Proof. intros. eapply lc_open_lc; eauto. constructor. Qed.

Lemma open_rec_lcn : forall s0 n k u, lcn n s0 -> n <= k -> open_tm_wrt_tm_rec k u s0 = s0.
Proof.
  induction s0; simpl; intros; intuition; f_equal; eauto with arith.
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; auto; lia.
Qed.

Lemma open_lc : forall s0 k u, lc_tm s0 -> open_tm_wrt_tm_rec k u s0 = s0.
Proof. intros. eapply open_rec_lcn. apply lc_lcn; eauto. lia. Qed.

Lemma lcn_subst : forall s0 n u x, lcn n s0 -> lcn n u -> lcn n (subst_tm_tm u x s0).
Proof.
  induction s0; simpl; intros; try destr_if; simpl; intuition eauto using lcn_mono with arith.

Qed.

Lemma subst_lc : forall s0 u x, lc_tm s0 -> lc_tm u -> lc_tm (subst_tm_tm u x s0).
Proof. intros. apply lcn_lc. apply lcn_subst; apply lc_lcn; auto. Qed.

Lemma subst_fresh : forall s0 u x, x `notin` fv_tm_tm s0 -> subst_tm_tm u x s0 = s0.
Proof.
  induction s0; simpl; intros; f_equal; eauto.
  destr_if; subst; auto. fsetdec.
Qed.

Lemma subst_open_rec : forall s0 u x k v, lc_tm u ->
  subst_tm_tm u x (open_tm_wrt_tm_rec k v s0) = open_tm_wrt_tm_rec k (subst_tm_tm u x v) (subst_tm_tm u x s0).
Proof.
  induction s0; simpl; intros; f_equal; eauto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
  - destr_if; simpl; auto. rewrite open_lc; auto.
Qed.

Lemma subst_open : forall s0 u x v, lc_tm u ->
  subst_tm_tm u x (open_tm_wrt_tm s0 v) = open_tm_wrt_tm (subst_tm_tm u x s0) (subst_tm_tm u x v).
Proof. intros. apply subst_open_rec; auto. Qed.

Lemma subst_open_var : forall s0 u x y, x <> y -> lc_tm u ->
  subst_tm_tm u x (open_tm_wrt_tm s0 (a_Var_f y)) = open_tm_wrt_tm (subst_tm_tm u x s0) (a_Var_f y).
Proof.
  intros. rewrite subst_open; auto. simpl. destr_if; congruence.
Qed.

Lemma subst_intro_rec : forall s0 u x k, x `notin` fv_tm_tm s0 ->
  subst_tm_tm u x (open_tm_wrt_tm_rec k (a_Var_f x) s0) = open_tm_wrt_tm_rec k u s0.
Proof.
  induction s0; simpl; intros; f_equal; eauto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
    destr_if; congruence.
  - destr_if; subst; auto. fsetdec.
Qed.

Lemma subst_intro : forall s0 u x, x `notin` fv_tm_tm s0 ->
  open_tm_wrt_tm s0 u = subst_tm_tm u x (open_tm_wrt_tm s0 (a_Var_f x)).
Proof. intros. symmetry. apply subst_intro_rec; auto. Qed.

Ltac un_in := repeat (match goal with
   | H : AtomSetImpl.In _ (AtomSetImpl.union _ _) |- _ => apply AtomSetImpl.union_1 in H; destruct H
   | |- AtomSetImpl.In _ (AtomSetImpl.union _ _) => rewrite AtomSetFacts.union_iff
   end).

Lemma fv_open_lower_in : forall s0 k u x, x `in` fv_tm_tm s0 -> x `in` fv_tm_tm (open_tm_wrt_tm_rec k u s0).
Proof.
  induction s0; simpl; intros; un_in; intuition eauto. fsetdec.
Qed.

Lemma fv_open_lower : forall s0 u, fv_tm_tm s0 [<=] fv_tm_tm (open_tm_wrt_tm s0 u).
Proof. unfold AtomSetImpl.Subset. intros. apply fv_open_lower_in; auto. Qed.

Lemma fv_open_upper_in : forall s0 k u x, x `in` fv_tm_tm (open_tm_wrt_tm_rec k u s0) -> x `in` fv_tm_tm u \/ x `in` fv_tm_tm s0.
Proof.
  induction s0; simpl; intros; un_in;
  try (destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl in *; auto; fsetdec);
  repeat match goal with
  | IH : forall k u x, _ -> _, H : AtomSetImpl.In _ (fv_tm_tm (open_tm_wrt_tm_rec _ _ _)) |- _ => apply IH in H; clear IH; destruct H
  end; intuition eauto.
Qed.

Lemma fv_open_upper : forall s0 u, fv_tm_tm (open_tm_wrt_tm s0 u) [<=] fv_tm_tm u \u fv_tm_tm s0.
Proof. unfold AtomSetImpl.Subset. intros s0 u a H. apply fv_open_upper_in in H. un_in. tauto. Qed.

Lemma fv_subst_upper_in : forall s0 u y x, x `in` fv_tm_tm (subst_tm_tm u y s0) -> x `in` fv_tm_tm u \/ (x `in` fv_tm_tm s0 /\ x <> y).
Proof.
  induction s0; simpl; intros; un_in;
  try (destr_if; simpl in *; auto; right; split; [auto | intro; subst; fsetdec]);
  repeat match goal with
  | IH : forall u y x, _ -> _, H : AtomSetImpl.In _ (fv_tm_tm (subst_tm_tm _ _ _)) |- _ => apply IH in H; clear IH; destruct H
  end; intuition eauto; try fsetdec.
  destr_if_h; subst; simpl in *; auto. right. split. auto. intro; subst; fsetdec.
Qed.

Lemma close_rec_fresh_lcn : forall s0 n k y, lcn n s0 -> n <= k -> y `notin` fv_tm_tm s0 ->
  close_tm_wrt_tm_rec k y s0 = s0.
Proof.
  induction s0; simpl; intros; intuition; f_equal;
  try match goal with IH: forall n k y, lcn n ?s -> _ |- close_tm_wrt_tm_rec _ _ ?s = ?s => eapply IH; [eassumption | lia | fsetdec] end.
  - destruct (lt_ge_dec n k); auto. lia.
  - destr_if; subst; auto. fsetdec.
Qed.

Lemma subst_close_rec : forall s0 u x y k, x <> y -> y `notin` fv_tm_tm u -> lc_tm u ->
  subst_tm_tm u x (close_tm_wrt_tm_rec k y s0) = close_tm_wrt_tm_rec k y (subst_tm_tm u x s0).
Proof.
  induction s0; simpl; intros; f_equal; eauto.
  - destruct (lt_ge_dec n k); auto.
  - repeat (destr_if; subst; simpl; auto); try congruence.
    symmetry. eapply close_rec_fresh_lcn. apply lc_lcn; eauto. lia. auto.
Qed.

Lemma subst_close : forall s0 u x y, x <> y -> y `notin` fv_tm_tm u -> lc_tm u ->
  subst_tm_tm u x (close_tm_wrt_tm y s0) = close_tm_wrt_tm y (subst_tm_tm u x s0).
Proof. intros. apply subst_close_rec; auto. Qed.

Lemma open_close_rec : forall s0 k u y, lcn k s0 ->
  open_tm_wrt_tm_rec k u (close_tm_wrt_tm_rec k y s0) = subst_tm_tm u y s0.
Proof.
  induction s0; simpl; intros; intuition; f_equal; eauto.
  - destruct (lt_ge_dec n k); simpl; try lia.
    destruct (lt_eq_lt_dec n k) as [[?|?]|?]; auto; lia.
  - repeat (destr_if; subst; simpl; auto); try congruence.
    destruct (lt_eq_lt_dec k k) as [[?|?]|?]; auto; lia.
Qed.

Lemma open_close : forall s0 u y, lc_tm s0 ->
  open_tm_wrt_tm (close_tm_wrt_tm y s0) u = subst_tm_tm u y s0.
Proof. intros. apply open_close_rec. apply lc_lcn; auto. Qed.

(* ===================== Context algebra ===================== *)

Definition substS (a:tm) (x:var) (s:sort) : sort :=
  match s with Tm A => Tm (subst_tm_tm a x A) end.

Fixpoint substD (a:tm) (x:var) (D0 : D) : D :=
  match D0 with
  | nil => nil
  | (y, s) :: D' => (y, substS a x s) :: substD a x D'
  end.

Fixpoint substG (a:tm) (x:var) (G : context) : context :=
  match G with
  | nil => nil
  | (y, (q, s)) :: G' => (y, (q, substS a x s)) :: substG a x G'
  end.

Fixpoint erase (G : context) : D :=
  match G with
  | nil => nil
  | (y, (q, s)) :: G' => (y, s) :: erase G'
  end.

Inductive ctx_le : context -> context -> Prop :=
| cle_nil : ctx_le nil nil
| cle_cons : forall x q1 q2 s G1 G2, is_true (qleb q1 q2) -> ctx_le G1 G2 ->
    ctx_le ((x, (q1, s)) :: G1) ((x, (q2, s)) :: G2).

Hint Constructors ctx_le : core.

Lemma app_len_inv : forall {T} (l1 l2 l3 l4 : list T), length l1 = length l3 -> l1 ++ l2 = l3 ++ l4 -> l1 = l3 /\ l2 = l4.
Proof.
  induction l1; destruct l3; simpl; intros; try discriminate; auto.
  inversion H0; subst. destruct (IHl1 l2 l3 l4); auto. subst; auto.
Qed.

Lemma erase_app : forall G1 G2, erase (G1 ++ G2) = erase G1 ++ erase G2.
Proof. induction G1 as [|[y [q s]] G1]; simpl; intros; f_equal; auto. Qed.

Lemma erase_length : forall G, length (erase G) = length G.
Proof. induction G as [|[y [q s]] G]; simpl; auto. Qed.

Lemma dom_erase : forall G, dom (erase G) = dom G.
Proof. induction G as [|[y [q s]] G]; simpl; intros; f_equal; auto. Qed.

Lemma substD_app : forall a x D1 D2, substD a x (D1 ++ D2) = substD a x D1 ++ substD a x D2.
Proof. induction D1 as [|[y s] D1]; simpl; intros; f_equal; auto. Qed.

Lemma dom_substD : forall a x D1, dom (substD a x D1) = dom D1.
Proof. induction D1 as [|[y s] D1]; simpl; intros; f_equal; auto. Qed.

Lemma substG_app : forall a x G1 G2, substG a x (G1 ++ G2) = substG a x G1 ++ substG a x G2.
Proof. induction G1 as [|[y [q s]] G1]; simpl; intros; f_equal; auto. Qed.

Lemma substG_length : forall a x G, length (substG a x G) = length G.
Proof. induction G as [|[y [q s]] G]; simpl; auto. Qed.

Lemma erase_substG : forall a x G, erase (substG a x G) = substD a x (erase G).
Proof. induction G as [|[y [q s]] G]; simpl; intros; f_equal; auto. Qed.

Lemma uniq_substD : forall a x D1, uniq D1 -> uniq (substD a x D1).
Proof.
  induction 1; simpl; auto. constructor; auto. rewrite dom_substD; auto.
Qed.

Lemma ctx_mul_app : forall q (G1 G2:context), ctx_mul q (G1 ++ G2) = ctx_mul q G1 ++ ctx_mul q G2.
Proof. induction G1 as [|[y [q1 s]] G1]; simpl; intros; f_equal; auto. Qed.

Lemma ctx_mul_length : forall q (G:context), length (ctx_mul q G) = length G.
Proof. induction G as [|[y [q1 s]] G]; simpl; auto. Qed.

Lemma erase_mul : forall q G, erase (ctx_mul q G) = erase G.
Proof. induction G as [|[y [q1 s]] G]; simpl; intros; f_equal; auto. Qed.

Lemma substG_mul : forall a x q G, substG a x (ctx_mul q G) = ctx_mul q (substG a x G).
Proof. induction G as [|[y [q1 s]] G]; simpl; intros; f_equal; auto. Qed.

Lemma erase_plus : forall G1 G2, erase G1 = erase G2 -> erase (ctx_plus G1 G2) = erase G1.
Proof.
  induction G1 as [|[y [q1 s]] G1]; destruct G2 as [|[y2 [q2 s2]] G2]; simpl; intros; try discriminate; auto.
  inversion H; subst. f_equal; auto.
Qed.

Lemma plus_length : forall (G1 G2:context), length G1 = length G2 -> length (ctx_plus G1 G2) = length G1.
Proof.
  induction G1 as [|[y [q1 s]] G1]; destruct G2 as [|[y2 [q2 s2]] G2]; simpl; intros; try discriminate; auto.
Qed.

Lemma plus_app : forall (G1 G2 G3 G4:context), length G1 = length G3 ->
  ctx_plus (G1 ++ G2) (G3 ++ G4) = ctx_plus G1 G3 ++ ctx_plus G2 G4.
Proof.
  induction G1 as [|[y [q1 s]] G1]; destruct G3 as [|[y3 [q3 s3]] G3]; simpl; intros; try discriminate; auto.
  f_equal; auto.
Qed.

Lemma substG_plus : forall a x G1 G2, substG a x (ctx_plus G1 G2) = ctx_plus (substG a x G1) (substG a x G2).
Proof.
  induction G1 as [|[y [q1 s]] G1]; destruct G2 as [|[y2 [q2 s2]] G2]; simpl; intros; auto.
  f_equal; auto.
Qed.

Lemma mul_plus : forall q (G1 G2:context), ctx_mul q (ctx_plus G1 G2) = ctx_plus (ctx_mul q G1) (ctx_mul q G2).
Proof.
  induction G1 as [|[y [q1 s]] G1]; destruct G2 as [|[y2 [q2 s2]] G2]; simpl; intros; auto.
  rewrite distr_r. f_equal; auto.
Qed.

Lemma plus_comm : forall G1 G2, erase G1 = erase G2 -> ctx_plus G1 G2 = ctx_plus G2 G1.
Proof.
  induction G1 as [|[y [q1 s]] G1]; destruct G2 as [|[y2 [q2 s2]] G2]; simpl; intros; try discriminate; auto.
  inversion H; subst. rewrite qplus_comm. f_equal; auto.
Qed.

Lemma plus_assoc : forall G1 G2 G3, erase G1 = erase G2 -> erase G2 = erase G3 ->
  ctx_plus G1 (ctx_plus G2 G3) = ctx_plus (ctx_plus G1 G2) G3.
Proof.
  induction G1 as [|[y [q1 s]] G1]; destruct G2 as [|[y2 [q2 s2]] G2]; destruct G3 as [|[y3 [q3 s3]] G3];
  simpl; intros; try discriminate; auto.
  inversion H; inversion H0; subst. rewrite qplus_assoc. f_equal; auto.
Qed.

Lemma plus_swap4 : forall G1 G2 G3 G4, erase G1 = erase G2 -> erase G2 = erase G3 -> erase G3 = erase G4 ->
  ctx_plus (ctx_plus G1 G2) (ctx_plus G3 G4) = ctx_plus (ctx_plus G1 G3) (ctx_plus G2 G4).
Proof.
  intros.
  rewrite <- plus_assoc; try rewrite erase_plus; try congruence.
  rewrite (plus_assoc G2 G3 G4); try congruence.
  rewrite (plus_comm G2 G3); try congruence.
  rewrite <- (plus_assoc G3 G2 G4); try congruence.
  rewrite plus_assoc; try rewrite erase_plus; try congruence.
Qed.

Lemma mul_mul : forall q1 q2 (G:context), ctx_mul q1 (ctx_mul q2 G) = ctx_mul (qmul q1 q2) G.
Proof. induction G as [|[y [q s]] G]; simpl; intros; auto. rewrite qmul_assoc. f_equal; auto. Qed.

Lemma mul_distr : forall q1 q2 (G:context), ctx_plus (ctx_mul q1 G) (ctx_mul q2 G) = ctx_mul (qplus q1 q2) G.
Proof. induction G as [|[y [q s]] G]; simpl; intros; auto. rewrite distr_l. f_equal; auto. Qed.

Lemma mul_one : forall (G:context), ctx_mul Lin G = G.
Proof. induction G as [|[y [q s]] G]; simpl; intros; auto. rewrite qmul_1_l. f_equal; auto. Qed.

Lemma mul_zero_plus : forall G1 G2, erase G1 = erase G2 -> ctx_plus (ctx_mul Irr G1) G2 = G2.
Proof.
  induction G1 as [|[y [q1 s]] G1]; destruct G2 as [|[y2 [q2 s2]] G2]; simpl; intros; try discriminate; auto.
  inversion H; subst. rewrite qmul_0_l qplus_0_l. f_equal; auto.
Qed.

Lemma plus_mul_zero : forall G1 G2, erase G1 = erase G2 -> ctx_plus G1 (ctx_mul Irr G2) = G1.
Proof.
  intros. rewrite plus_comm. rewrite erase_mul; auto. apply mul_zero_plus. rewrite H; auto.
Qed.

Lemma mul_zero_mul : forall q (G:context), ctx_mul Irr (ctx_mul q G) = ctx_mul Irr G.
Proof. intros. rewrite mul_mul qmul_0_l. auto. Qed.

(* ctx_le *)

Lemma ctx_le_refl : forall G, ctx_le G G.
Proof. induction G as [|[y [q s]] G]; auto. constructor; auto. apply qleb_refl. Qed.

Hint Resolve ctx_le_refl : core.

Lemma ctx_le_trans : forall G1 G2 G3, ctx_le G1 G2 -> ctx_le G2 G3 -> ctx_le G1 G3.
Proof.
  intros G1 G2 G3 H; revert G3; induction H; intros G3 H3; inversion H3; subst; auto.
  constructor; eauto. eapply qleb_trans; eauto.
Qed.

Lemma ctx_le_erase : forall G1 G2, ctx_le G1 G2 -> erase G1 = erase G2.
Proof. induction 1; simpl; f_equal; auto. Qed.

Lemma ctx_le_length : forall G1 G2, ctx_le G1 G2 -> length G1 = length G2.
Proof. induction 1; simpl; f_equal; auto. Qed.

Lemma ctx_le_app : forall G1 G2 G3 G4, ctx_le G1 G2 -> ctx_le G3 G4 -> ctx_le (G1 ++ G3) (G2 ++ G4).
Proof. induction 1; simpl; auto. Qed.

Lemma ctx_le_plus : forall G1 G1' G2 G2', ctx_le G1 G1' -> ctx_le G2 G2' -> ctx_le (ctx_plus G1 G2) (ctx_plus G1' G2').
Proof.
  intros G1 G1' G2 G2' H; revert G2 G2'; induction H; intros G3 G4 H3; inversion H3; subst; simpl; auto.
  constructor; auto.
  eapply qleb_trans. apply po_semiring1. eauto.
  rewrite (qplus_comm q2 q0) (qplus_comm q2 q3). apply po_semiring1. auto.
Qed.

Lemma ctx_le_mul : forall q G1 G2, ctx_le G1 G2 -> ctx_le (ctx_mul q G1) (ctx_mul q G2).
Proof. induction 1; simpl; auto. constructor; auto. apply po_semiring3; auto. Qed.

Lemma ctx_le_mul_l : forall q1 q2 G, is_true (qleb q1 q2) -> ctx_le (ctx_mul q1 G) (ctx_mul q2 G).
Proof. induction G as [|[y [q s]] G]; simpl; intros; auto. constructor; auto. apply po_semiring2; auto. Qed.

Lemma ctx_le_substG : forall a x G1 G2, ctx_le G1 G2 -> ctx_le (substG a x G1) (substG a x G2).
Proof. induction 1; simpl; auto. Qed.

Lemma mul_zero_le : forall G1 G2, ctx_le G1 G2 -> ctx_mul Irr G1 = ctx_mul Irr G2.
Proof. induction 1; simpl; auto. rewrite !qmul_0_l. f_equal; auto. Qed.

Lemma ctx_sub_le : forall D0 G1 G2, ctx_sub D0 G1 G2 -> ctx_le G1 G2 /\ erase G2 = D0 /\ uniq D0.
Proof.
  induction 1; simpl; intuition. subst. auto.
Qed.

Lemma le_ctx_sub : forall G1 G2, ctx_le G1 G2 -> forall D0, erase G2 = D0 -> uniq D0 -> ctx_sub D0 G1 G2.
Proof.
  induction 1; simpl; intros; subst. constructor.
  inversion H2; subst. constructor; auto.
Qed.

Lemma zero_le_plus : forall G1 G2, ctx_le (ctx_mul Irr G1) G1 -> erase G1 = erase G2 -> ctx_le G2 (ctx_plus G1 G2).
Proof.
  intros. rewrite <- (mul_zero_plus G1 G2) at 1; auto. apply ctx_le_plus; auto.
Qed.

(* splitting *)

Lemma split_erase : forall P D1 D2, erase P = D1 ++ D2 ->
  exists P1 P2, P = P1 ++ P2 /\ erase P1 = D1 /\ erase P2 = D2.
Proof.
  induction P as [|[y [q s]] P]; simpl; intros.
  - destruct D1; destruct D2; try discriminate. exists nil, nil; auto.
  - destruct D1 as [|[z s'] D1]; simpl in *.
    + exists nil, ((y,(q,s))::P); simpl; intuition.
    + inversion H; subst. destruct (IHP D1 D2) as [P1 [P2 [? [? ?]]]]; auto.
      subst. exists ((z,(q,s'))::P1), P2; simpl; intuition.
Qed.

Lemma split_plus : forall (P Q H1 H2 : context), ctx_plus P Q = H1 ++ H2 ->
  exists P1 P2 Q1 Q2, P = P1 ++ P2 /\ Q = Q1 ++ Q2 /\ H1 = ctx_plus P1 Q1 /\ H2 = ctx_plus P2 Q2
      /\ length P1 = length Q1.
Proof.
  intros P Q H1; revert P Q; induction H1; simpl; intros.
  - exists nil, P, nil, Q; simpl; intuition.
  - destruct P as [|[y [q1 s]] P]; destruct Q as [|[y2 [q2 s2]] Q]; simpl in *; try discriminate.
    inversion H; subst.
    destruct (IHlist P Q H2) as [P1 [P2 [Q1 [Q2 [? [? [? [? ?]]]]]]]]; auto. subst.
    exists ((y,(q1,s))::P1), P2, ((y2,(q2,s2))::Q1), Q2; simpl; intuition.
Qed.

Lemma split_mul : forall q (P H1 H2 : context), ctx_mul q P = H1 ++ H2 ->
  exists P1 P2, P = P1 ++ P2 /\ H1 = ctx_mul q P1 /\ H2 = ctx_mul q P2.
Proof.
  intros q P H1; revert P; induction H1; simpl; intros.
  - exists nil, P; simpl; intuition.
  - destruct P as [|[y [q1 s]] P]; simpl in *; try discriminate.
    inversion H; subst.
    destruct (IHlist P H2) as [P1 [P2 [? [? ?]]]]; auto. subst.
    exists ((y,(q1,s))::P1), P2; simpl; intuition.
Qed.

Lemma split_le : forall P H1 H2, ctx_le P (H1 ++ H2) ->
  exists P1 P2, P = P1 ++ P2 /\ ctx_le P1 H1 /\ ctx_le P2 H2.
Proof.
  intros P H1; revert P; induction H1; simpl; intros.
  - exists nil, P; simpl; intuition.
  - inversion H; subst.
    destruct (IHlist G1 H2) as [P1 [P2 [? [? ?]]]]; auto. subst.
    exists ((x,(q1,s))::P1), P2; simpl; intuition.
Qed.

Lemma split_plus_e : forall (P Q H1 H2 : context), ctx_plus P Q = H1 ++ H2 -> erase P = erase Q ->
  exists P1 P2 Q1 Q2, P = P1 ++ P2 /\ Q = Q1 ++ Q2 /\ H1 = ctx_plus P1 Q1 /\ H2 = ctx_plus P2 Q2
      /\ erase P1 = erase Q1 /\ erase P2 = erase Q2.
Proof.
  intros. destruct (split_plus _ _ _ _ H) as [P1 [P2 [Q1 [Q2 [? [? [? [? ?]]]]]]]]. subst.
  exists P1, P2, Q1, Q2. repeat split; auto;
  rewrite !erase_app in H0; apply app_len_inv in H0; try rewrite !erase_length; intuition.
Qed.

Lemma split_erase_mid : forall P D1 x s D2, erase P = D1 ++ (x, s) :: D2 ->
  exists P1 q P2, P = P1 ++ (x, (q, s)) :: P2 /\ erase P1 = D1 /\ erase P2 = D2.
Proof.
  intros. destruct (split_erase _ _ _ H) as [P1 [P2 [? [? ?]]]]. subst.
  destruct P2 as [|[y [q s']] P2]; simpl in *; try discriminate. inversion H2; subst.
  exists P1, q, P2; auto.
Qed.

Lemma split_plus_mid : forall (P Q H1 : context) x q s (H2 : context), ctx_plus P Q = H1 ++ (x, (q, s)) :: H2 -> erase P = erase Q ->
  exists P1 q1 P2 Q1 q2 Q2, P = P1 ++ (x, (q1, s)) :: P2 /\ Q = Q1 ++ (x, (q2, s)) :: Q2
      /\ H1 = ctx_plus P1 Q1 /\ H2 = ctx_plus P2 Q2 /\ q = qplus q1 q2
      /\ erase P1 = erase Q1 /\ erase P2 = erase Q2.
Proof.
  intros. destruct (split_plus_e _ _ _ _ H H0) as [P1 [P2 [Q1 [Q2 [EP [EQ [E1 [E2 [F1 F2]]]]]]]]]. subst P Q H1.
  destruct P2 as [|[y [q1 s1]] P2]; destruct Q2 as [|[y2 [q2 s2]] Q2]; simpl in *; try discriminate.
  inversion E2; inversion F2; subst.
  exists P1, q1, P2, Q1, q2, Q2; repeat split; auto.
Qed.

Lemma split_mul_mid : forall r (P H1 : context) x q s (H2 : context), ctx_mul r P = H1 ++ (x, (q, s)) :: H2 ->
  exists P1 q1 P2, P = P1 ++ (x, (q1, s)) :: P2 /\ H1 = ctx_mul r P1 /\ H2 = ctx_mul r P2 /\ q = qmul r q1.
Proof.
  intros. destruct (split_mul _ _ _ _ H) as [P1 [P2 [EP [E1 E2]]]]. subst P H1.
  destruct P2 as [|[y [q1 s1]] P2]; simpl in *; try discriminate. inversion E2; subst.
  exists P1, q1, P2; auto.
Qed.

Lemma split_le_mid : forall P H1 x q s H2, ctx_le P (H1 ++ (x, (q, s)) :: H2) ->
  exists P1 q1 P2, P = P1 ++ (x, (q1, s)) :: P2 /\ ctx_le P1 H1 /\ is_true (qleb q1 q) /\ ctx_le P2 H2.
Proof.
  intros. destruct (split_le _ _ _ H) as [P1 [P2 [EP [E1 E2]]]]. subst P.
  inversion E2; subst. exists P1, q1, G1; auto.
Qed.

(* ===================== Basic typing facts ===================== *)

Ltac gather_atoms ::=
  let A := gather_atoms_with (fun x : vars => x) in
  let B := gather_atoms_with (fun x : var => {{ x }}) in
  let C := gather_atoms_with (fun x : tm => fv_tm_tm x) in
  let D1 := gather_atoms_with (fun x : D => dom x) in
  let D2 := gather_atoms_with (fun x : context => dom x) in
  constr:(A \u B \u C \u D1 \u D2).

Lemma cof_ctx : forall L r s (G:context) (D0:D),
  (forall x, x `notin` L -> erase (x ~ (r, s) ++ G) = x ~ s ++ D0 /\ uniq (x ~ s ++ D0)) ->
  erase G = D0 /\ uniq D0.
Proof.
  intros. destruct (atom_fresh L) as [y Fr]. destruct (H y Fr) as [E U].
  simpl in E. inversion E. inversion U. subst. split; auto.
Qed.

Lemma cof_ctx2 : forall L r s (G:context) (D0:D),
  (forall x, x `notin` L -> forall y, y `notin` L \u {{x}} -> erase (x ~ (r, s) ++ G) = x ~ s ++ D0 /\ uniq (x ~ s ++ D0)) ->
  erase G = D0 /\ uniq D0.
Proof.
  intros. destruct (atom_fresh L) as [y Fr]. destruct (atom_fresh (L \u {{y}})) as [z Fr2].
  destruct (H y Fr z Fr2) as [E U].
  simpl in E. inversion E. inversion U. subst. split; auto.
Qed.

Lemma typing_ctx : forall D0 G a A, Typing D0 G a A -> erase G = D0 /\ uniq D0.
Proof.
  induction 1;
  repeat match goal with H : forall x, x `notin` _ -> erase _ = _ /\ _ |- _ => apply cof_ctx in H
                       | H : forall x, x `notin` _ -> forall y, y `notin` _ -> erase _ = _ /\ _ |- _ => apply cof_ctx2 in H end;
  simpl in *; intuition; subst.
  all: try (apply ctx_sub_le in H0; intuition; fail).
  all: try (constructor; auto; fail).
  all: try (rewrite erase_mul; auto; constructor; auto; fail).
  all: try (rewrite erase_plus; try rewrite !erase_mul; congruence).
  all: try (rewrite erase_mul; congruence).

Qed.

Lemma lc_open_lc_all : forall B u, (forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x))) -> lc_tm u -> lc_tm (open_tm_wrt_tm B u).
Proof. intros. destruct (atom_fresh empty) as [y _]. apply (lc_open_lc B y u); auto. Qed.

Ltac inst_cof_fresh :=
  let y := fresh "y" in let z := fresh "z" in
  pick fresh y; pick fresh z; destruct_notin;
  repeat match goal with
  | H : forall x, x `notin` ?L -> forall w, w `notin` ?L' -> _ |- _ =>
      specialize (H y ltac:(solve_notin) z ltac:(solve_notin))
  | H : forall x, x `notin` ?L -> _ |- _ => specialize (H y ltac:(solve_notin))
  end.

Ltac lc_tac := repeat match goal with
 | H : _ /\ _ |- _ => destruct H
 | |- _ /\ _ => split
 | H : lc_tm (a_Pi _ _ _) |- _ => inversion H; clear H
 | H : lc_tm (a_Sigma _ _ _) |- _ => inversion H; clear H
 | H : lc_tm (a_Box _ _) |- _ => inversion H; clear H
 | H : lc_tm (a_Sum _ _) |- _ => inversion H; clear H
 | |- lc_tm (open_tm_wrt_tm ?B ?u) =>
     first [eapply lc_open_lc; [eassumption|] | eapply lc_open_lc_all; [eassumption|]]
 | |- forall x, lc_tm (open_tm_wrt_tm ?B (a_Var_f x)) => intro; eapply lc_open_var; eassumption
 | |- lc_tm _ => constructor
 end; auto.

Lemma typing_lc : forall D0 G a A, Typing D0 G a A -> lc_tm a /\ lc_tm A.
Proof.
  induction 1; inst_cof_fresh; subst; lc_tac.
Qed.

Ltac fv_open_facts := repeat match goal with
 | H : context [fv_tm_tm (open_tm_wrt_tm ?B ?u)] |- _ =>
     lazymatch goal with
     | _ : fv_tm_tm B [<=] fv_tm_tm (open_tm_wrt_tm B u) |- _ => fail
     | _ => pose proof (fv_open_lower B u) end
 | |- context [fv_tm_tm (open_tm_wrt_tm ?B ?u)] =>
     lazymatch goal with
     | _ : fv_tm_tm (open_tm_wrt_tm B u) [<=] _ |- _ => fail
     | _ => pose proof (fv_open_upper B u) end
 end.

Lemma typing_fv : forall D0 G a A, Typing D0 G a A -> fv_tm_tm a [<=] dom D0 /\ fv_tm_tm A [<=] dom D0.
Proof.
  induction 1; inst_cof_fresh; subst; simpl in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  try (match goal with H : ctx_sub _ _ _ |- _ => apply ctx_sub_le in H; destruct H as [_ [? _]]; subst end);
  repeat match goal with H : Typing _ _ _ _ |- _ => clear H | H : forall x, _ |- _ => clear H end;
  fv_open_facts; split.
  all: try fsetdec.
Qed.

(* ===================== Weakening ===================== *)

Lemma cof_shape : forall L s r G D0 (P Q : atom -> tm),
  (forall x, x `notin` L -> Typing (x ~ s ++ D0) (x ~ (r, s) ++ G) (P x) (Q x)) -> erase G = D0.
Proof.
  intros. destruct (atom_fresh L) as [y Fr]. destruct (typing_ctx _ _ _ _ (H y Fr)) as [E _].
  simpl in E. inversion E. auto.
Qed.

Lemma cof_shape2 : forall L s r G D0 (P : atom -> tm) (Q : atom -> atom -> tm),
  (forall x, x `notin` L -> forall y, y `notin` L \u {{x}} -> Typing (x ~ s ++ D0) (x ~ (r, s) ++ G) (P x) (Q x y)) -> erase G = D0.
Proof.
  intros. destruct (atom_fresh L) as [y Fr]. destruct (atom_fresh (L \u {{y}})) as [z Fr2].
  destruct (typing_ctx _ _ _ _ (H y Fr z Fr2)) as [E _].
  simpl in E. inversion E. auto.
Qed.

Lemma erase_app_inv : forall G1 G2 D1 D2, erase (G1 ++ G2) = D1 ++ D2 -> erase G1 = D1 -> erase G2 = D2.
Proof.
  intros. rewrite erase_app in H. subst. apply app_len_inv in H; intuition.
Qed.

Definition wctx (x:atom) (B:tm) (G1 G2 : context) : context := G1 ++ x ~ (Irr, Tm B) ++ G2.

Lemma wctx_plus : forall x B P1 P2 Q1 Q2, length P1 = length Q1 ->
  ctx_plus (wctx x B P1 P2) (wctx x B Q1 Q2) = wctx x B (ctx_plus P1 Q1) (ctx_plus P2 Q2).
Proof. unfold wctx; intros. rewrite plus_app; auto. simpl. rewrite qplus_0_l. auto. Qed.

Lemma wctx_mul : forall x B r P1 P2, ctx_mul r (wctx x B P1 P2) = wctx x B (ctx_mul r P1) (ctx_mul r P2).
Proof. unfold wctx; intros. rewrite ctx_mul_app. simpl. rewrite qmul_0_r. auto. Qed.

Lemma wctx_le : forall x B P1 P2 Q1 Q2, ctx_le P1 Q1 -> ctx_le P2 Q2 -> ctx_le (wctx x B P1 P2) (wctx x B Q1 Q2).
Proof. unfold wctx; intros. apply ctx_le_app; auto. simpl. constructor; auto. apply qleb_refl. Qed.

Lemma erase_wctx : forall x B P1 P2, erase (wctx x B P1 P2) = erase P1 ++ x ~ Tm B ++ erase P2.
Proof. unfold wctx; intros. rewrite erase_app. auto. Qed.

Lemma len_of_erase : forall (G1 G2 : context), erase G1 = erase G2 -> length G1 = length G2.
Proof. intros. rewrite <- !erase_length. congruence. Qed.

Ltac shapes := repeat match goal with
 | H : Typing ?D ?G _ _ |- _ =>
     lazymatch goal with _ : erase G = D |- _ => fail | _ => pose proof (proj1 (typing_ctx _ _ _ _ H)) end
 | H : forall x, x `notin` ?L -> Typing (x ~ ?s ++ ?D) (x ~ ?p ++ ?G) _ _ |- _ =>
     lazymatch goal with _ : erase G = D |- _ => fail | _ => pose proof (cof_shape _ _ _ _ _ _ _ H) end
 | H : forall x, x `notin` ?L -> forall y, y `notin` _ -> Typing (x ~ ?s ++ ?D) (x ~ ?p ++ ?G) _ _ |- _ =>
     lazymatch goal with _ : erase G = D |- _ => fail | _ => pose proof (cof_shape2 _ _ _ _ _ _ _ H) end
 end.

Lemma wk_shape : forall G1 G2 D1 D2 x B, erase (G1 ++ G2) = D1 ++ D2 -> erase G1 = D1 -> uniq (D1 ++ D2) ->
  x `notin` dom (D1 ++ D2) ->
  erase (wctx x B G1 G2) = D1 ++ x ~ Tm B ++ D2 /\ uniq (D1 ++ x ~ Tm B ++ D2).
Proof.
  intros. split.
  - rewrite erase_wctx. f_equal; auto. simpl. f_equal. eapply erase_app_inv; eauto.
  - rewrite dom_app in H2. apply uniq_insert_mid; auto.
Qed.

Ltac wk_nil :=
  match goal with E1 : erase ?GG1 = ?DD1 |- _ =>
    destruct DD1 as [|[yy ss] DD1'];
    [ destruct GG1 as [|[? [? ?]] ?]; simpl in E1; try discriminate; simpl in *; subst;
      unfold wctx; simpl; eapply T_weak; eauto | ] end.

Ltac wk_cof IH z D1 G1 :=
  eapply (IH z) with (DD1 := z ~ _ ++ D1) (GG1 := z ~ _ ++ G1);
  try reflexivity; try eassumption;
  try (match goal with H : forall x, x `notin` _ -> Typing _ _ _ _ |- Typing _ _ _ _ => apply H end);
  simpl; try fsetdec; try congruence.

Ltac split_plus_in EG :=
  let P1 := fresh "P1" in let P2 := fresh "P2" in let Q1 := fresh "Q1" in let Q2 := fresh "Q2" in
  let S1 := fresh "S1" in let S2 := fresh "S2" in
  destruct (split_plus_e _ _ _ _ EG ltac:(try rewrite !erase_mul; congruence))
    as [P1 [P2 [Q1 [Q2 [? [? [? [? [S1 S2]]]]]]]]].

Ltac split_mul_in EG :=
  let P1 := fresh "R1" in let P2 := fresh "R2" in
  destruct (split_mul _ _ _ _ EG) as [P1 [P2 [? [? ?]]]].

Ltac split_mul_any := match goal with H : ctx_mul _ _ = _ ++ _ |- _ => split_mul_in H end.

Ltac split_erase_in G D1 D2 :=
  let P1 := fresh "U1" in let P2 := fresh "U2" in
  match goal with H : erase G = _ |- _ =>
  destruct (split_erase G D1 D2 ltac:(rewrite H; auto)) as [P1 [P2 [-> [? ?]]]] end.

Lemma weaken_aux : forall D0 G a A, Typing D0 G a A -> Typing D0 G a A ->
  forall DD1 DD2 GG1 GG2 xx BB GG3, D0 = DD1 ++ DD2 -> G = GG1 ++ GG2 -> erase GG1 = DD1 ->
  xx `notin` dom D0 -> Typing DD2 GG3 BB a_Type ->
  Typing (DD1 ++ xx ~ Tm BB ++ DD2) (wctx xx BB GG1 GG2) a A.
Proof.
  intros D0 G a A H.
  induction H as
  [ D5 G2 a A G1 Ha IHa Hs
  |
  | D5 x A G Fx HA IHA
  | D5 x A G1 a B G2 Fx Ha IHa HA IHA
  | L D5 G1 G2 q A B r HA IHA HB IHB
  | L D5 G1 q A a B G2 Hb IHb HA IHA
  | D5 G1 q G2 a b B A Ha IHa Hb IHb
  | D5 G1 a B A G2 Ha IHa HB IHB Hbeta
  |
  |
  | L D5 G1 G2 a b r B B1 G3 Ha IHa EB1 Hb IHb HB IHB
  | D5 G q A HA IHA
  | D5 q G a A Ha IHa
  | L D5 G1 G2 a b r q A B G3 Ha IHa Hb IHb HB IHB
  | D5 G1 G2 A1 A2 HA1 IHA1 HA2 IHA2
  | D5 G a A1 A2 G1 Ha IHa HA2 IHA2
  | D5 G a A1 A2 G1 Ha IHa HA1 IHA1
  | L D5 q G1 G2 a b1 b2 r A1 A2 B B1 B2 G3 Hq Ha IHa EB1 EB2 Hb1 IHb1 Hb2 IHb2 HB IHB
  | L D5 G1 G2 q A B r HA IHA HB IHB
  | L D5 q G1 G2 a b A B G3 r Ha IHa Hb IHb HB IHB
  | L D5 G1 G2 a b r A B q A1 A2 G3 EA Ha IHa Hb IHb HB IHB ];
  intros H' DD1 DD2 GG1 GG2 xx BB GG3 ED EG E1 Fr TB; revert E1 TB; subst; intros E1 TB; shapes;
  try match goal with H : erase GG3 = _ |- _ => clear H end.
  - (* T_sub *)
    revert E1; subst; intro E1. destruct (ctx_sub_le _ _ _ Hs) as [Hle [Her Hu]].
    destruct (split_le _ _ _ Hle) as [P1 [P2 [-> [L1 L2]]]].
    eapply T_sub. eapply IHa; eauto. rewrite (ctx_le_erase _ _ L1); auto.
    destruct (wk_shape GG1 GG2 DD1 DD2 xx BB) as [? ?]; auto.
    apply le_ctx_sub; auto. apply wctx_le; auto.
  - (* T_type *)
    wk_nil. simpl in ED; discriminate.
  - (* T_var *)
    wk_nil. simpl in ED. injection ED as Ex Es ED'. subst yy ss.
    repeat match goal with H : erase _ = D5 |- _ => clear H end; subst D5.
    destruct GG1 as [|[y' [q' s']] GG1']; simpl in E1; [discriminate|].
    injection E1 as Ey Es' E1'. subst y' s'.
    simpl in EG. inversion EG; subst q'.
    match goal with H : ctx_mul _ G = _ ++ _ |- _ =>
      destruct (split_mul _ _ _ _ H) as [R1 [R2 [ER [ER1 ER2]]]] end.
    subst G GG1' GG2.
    change (wctx xx BB ((x, (Lin, Tm A)) :: ctx_mul Irr R1) (ctx_mul Irr R2)) with
      (x ~ (Lin, Tm A) ++ wctx xx BB (ctx_mul Irr R1) (ctx_mul Irr R2)).
    rewrite <- wctx_mul.
    change ((x, Tm A) :: DD1' ++ xx ~ Tm BB ++ DD2) with (x ~ Tm A ++ (DD1' ++ xx ~ Tm BB ++ DD2)).

    apply T_var.
    + simpl in Fr. rewrite !dom_app in Fx Fr *. simpl. fsetdec.
    + eapply IHA; eauto; first [rewrite erase_mul in E1'; assumption | simpl in Fr; fsetdec].
  - (* T_weak *)
    wk_nil. simpl in ED. injection ED as Ex Es ED'. subst yy ss.
    repeat match goal with H : erase _ = D5 |- _ => clear H end; subst D5.
    destruct GG1 as [|[y' [q' s']] GG1']; simpl in E1; [discriminate|].
    injection E1 as Ey Es' E1'. subst y' s'.
    simpl in EG. inversion EG; subst q' G1.

    destruct (split_erase G2 DD1' DD2) as [U1 [U2 [EU [EU1 EU2]]]].
    { destruct (typing_ctx _ _ _ _ HA); auto. }
    subst G2.
    change (wctx xx BB ((x, (Irr, Tm A)) :: GG1') GG2) with
      (x ~ (Irr, Tm A) ++ wctx xx BB GG1' GG2).
    change ((x, Tm A) :: DD1' ++ xx ~ Tm BB ++ DD2) with (x ~ Tm A ++ (DD1' ++ xx ~ Tm BB ++ DD2)).
    apply T_weak with (G2 := wctx xx BB U1 U2).
    + simpl in Fr. rewrite !dom_app in Fx Fr *. simpl. fsetdec.
    + eapply IHa; eauto; simpl in Fr; fsetdec.
    + eapply IHA; eauto; simpl in Fr; fsetdec.
  - (* T_pi *)
    revert E1; subst; intro E1. split_plus_in EG. revert E1; subst; intro E1. rewrite erase_plus in E1; auto.
    rewrite <- wctx_plus; [|apply len_of_erase; auto].
    apply (T_pi (L \u {{xx}} \u dom (DD1 ++ DD2))) with (r := r).
    + eapply IHA; eauto.
    + intros z Fz. wk_cof IHB z DD1 Q1.
  - (* T_lam *)
    revert E1; subst; intro E1. revert E1; subst; intro E1. split_erase_in G2 DD1 DD2.
    apply (T_lam (L \u {{xx}} \u dom (DD1 ++ DD2))) with (G2 := wctx xx BB U1 U2).
    + intros z Fz. wk_cof IHb z DD1 GG1.
    + eapply IHA; eauto.
  - (* T_app *)
    revert E1; subst; intro E1. split_plus_in EG. split_mul_any. revert E1; subst; intro E1. rewrite erase_plus in E1; auto.
    rewrite <- wctx_plus; [|apply len_of_erase; assumption]. rewrite <- wctx_mul.
    apply T_app with (A := A).
    + eapply IHa; eauto.
    + eapply IHb; eauto. rewrite erase_mul in S1. congruence.
  - (* T_conv *)
    revert E1; subst; intro E1. revert E1; subst; intro E1. split_erase_in G2 DD1 DD2.
    eapply T_conv with (G2 := wctx xx BB U1 U2); eauto.
  - (* T_unit *)
    wk_nil. simpl in ED; discriminate.
  - (* T_Unit *)
    wk_nil. simpl in ED; discriminate.
  - (* T_UnitE *)
    revert E1; subst; intro E1. split_plus_in EG. revert E1; subst; intro E1. split_erase_in G3 DD1 DD2. rewrite erase_plus in E1; auto.
    rewrite <- wctx_plus; [|apply len_of_erase; auto].
    apply (T_UnitE (L \u {{xx}} \u dom (DD1 ++ DD2))) with (G3 := wctx xx BB U1 U2) (B1 := open_tm_wrt_tm B a_TmUnit); auto.
    + eapply IHa; eauto.
    + eapply IHb; eauto. congruence.
    + intros z Fz. wk_cof IHB z DD1 U1.
  - (* T_Box *)
    revert E1; subst; intro E1. apply T_Box. eapply IHA; eauto.
  - (* T_box *)
    revert E1; subst; intro E1. split_mul_in EG. revert E1; subst; intro E1. rewrite erase_mul in E1.
    rewrite <- wctx_mul. apply T_box. eapply IHa; eauto.
  - (* T_letbox *)
    revert E1; subst; intro E1. split_plus_in EG. revert E1; subst; intro E1. split_erase_in G3 DD1 DD2. rewrite erase_plus in E1; auto.
    rewrite <- wctx_plus; [|apply len_of_erase; auto].
    apply (T_letbox (L \u {{xx}} \u dom (DD1 ++ DD2))) with (G3 := wctx xx BB U1 U2).
    + eapply IHa; eauto.
    + intros z Fz. wk_cof IHb z DD1 Q1.
    + intros z Fz. wk_cof IHB z DD1 U1.
  - (* T_sum *)
    revert E1; subst; intro E1. split_plus_in EG. revert E1; subst; intro E1. rewrite erase_plus in E1; auto.
    rewrite <- wctx_plus; [|apply len_of_erase; auto].
    apply T_sum.
    + eapply IHA1; eauto.
    + eapply IHA2; eauto. congruence.
  - (* T_inj1 *)
    revert E1; subst; intro E1. revert E1; subst; intro E1. split_erase_in G1 DD1 DD2.
    eapply T_inj1 with (G1 := wctx xx BB U1 U2); eauto.
  - (* T_inj2 *)
    revert E1; subst; intro E1. revert E1; subst; intro E1. split_erase_in G1 DD1 DD2.
    eapply T_inj2 with (G1 := wctx xx BB U1 U2); eauto.
  - (* T_case *)
    revert E1; subst; intro E1. split_plus_in EG. split_mul_any. revert E1; subst; intro E1. split_erase_in G3 DD1 DD2.
    rewrite erase_plus in E1; try assumption. rewrite erase_mul in E1.
    rewrite <- wctx_plus; [|apply len_of_erase; assumption]. rewrite <- wctx_mul.
    apply (T_case (L \u {{xx}} \u dom (DD1 ++ DD2))) with (B1 := B1) (B2 := B2) (G3 := wctx xx BB U1 U2); auto.
    + eapply IHa; eauto.
    + eapply IHb1; eauto. rewrite erase_mul in S1. congruence.
    + eapply IHb2; eauto. rewrite erase_mul in S1. congruence.
    + intros z Fz. wk_cof IHB z DD1 U1.
  - (* T_Sigma *)
    revert E1; subst; intro E1. split_plus_in EG. revert E1; subst; intro E1. rewrite erase_plus in E1; auto.
    rewrite <- wctx_plus; [|apply len_of_erase; auto].
    apply (T_Sigma (L \u {{xx}} \u dom (DD1 ++ DD2))) with (r := r).
    + eapply IHA; eauto.
    + intros z Fz. wk_cof IHB z DD1 Q1.
  - (* T_Tensor *)
    revert E1; subst; intro E1. split_plus_in EG. split_mul_any. revert E1; subst; intro E1. split_erase_in G3 DD1 DD2.
    rewrite erase_plus in E1; try assumption. rewrite erase_mul in E1.
    rewrite <- wctx_plus; [|apply len_of_erase; assumption]. rewrite <- wctx_mul.
    apply (T_Tensor (L \u {{xx}} \u dom (DD1 ++ DD2))) with (G3 := wctx xx BB U1 U2) (r := r).
    + eapply IHa; eauto.
    + eapply IHb; eauto. rewrite erase_mul in S1. congruence.
    + intros z Fz. wk_cof IHB z DD1 U1.
  - (* T_Spread *)
    revert E1; subst; intro E1. split_plus_in EG. revert E1; subst; intro E1. split_erase_in G3 DD1 DD2. rewrite erase_plus in E1; auto.
    rewrite <- wctx_plus; [|apply len_of_erase; auto].
    apply (T_Spread (L \u {{xx}} \u dom (DD1 ++ DD2))) with (q := q) (A1 := A1) (A2 := A2) (G3 := wctx xx BB U1 U2); auto.
    + eapply IHa; eauto.
    + intros z Fz w Fw.
      eapply (IHb z ltac:(fsetdec) w ltac:(fsetdec)) with (DD1 := z ~ _ ++ DD1) (GG1 := z ~ _ ++ Q1);
      try reflexivity; try eassumption; try (apply Hb; fsetdec); simpl; try fsetdec; try congruence.
    + intros z Fz. wk_cof IHB z DD1 U1.
Qed.

Lemma weaken_mid : forall D1 D2 G1 G2 a A x B G3,
  Typing (D1 ++ D2) (G1 ++ G2) a A -> erase G1 = D1 -> x `notin` dom (D1 ++ D2) -> Typing D2 G3 B a_Type ->
  Typing (D1 ++ x ~ Tm B ++ D2) (G1 ++ x ~ (Irr, Tm B) ++ G2) a A.
Proof. intros. eapply weaken_aux; eauto. Qed.

(* ===================== Substitution ===================== *)

Definition sctx (a:tm) (x:atom) (Ga G1 : context) (q:usage) (G2 : context) : context :=
  substG a x G1 ++ ctx_plus G2 (ctx_mul q Ga).

Lemma sctx_plus : forall a x Ga P1 q1 P2 Q1 q2 Q2,
  length P1 = length Q1 -> erase P2 = erase Q2 -> erase Q2 = erase Ga ->
  ctx_plus (sctx a x Ga P1 q1 P2) (sctx a x Ga Q1 q2 Q2) = sctx a x Ga (ctx_plus P1 Q1) (qplus q1 q2) (ctx_plus P2 Q2).
Proof.
  unfold sctx; intros.
  assert (HL : length (substG a x P1) = length (substG a x Q1)) by (rewrite !substG_length; auto).
  rewrite (plus_app _ _ _ _ HL).
  rewrite substG_plus. f_equal.
  rewrite plus_swap4; try rewrite erase_mul; try congruence.
  rewrite mul_distr. auto.
Qed.

Lemma sctx_mul : forall a x Ga r P1 q P2,
  ctx_mul r (sctx a x Ga P1 q P2) = sctx a x Ga (ctx_mul r P1) (qmul r q) (ctx_mul r P2).
Proof.
  unfold sctx; intros. rewrite ctx_mul_app substG_mul mul_plus mul_mul. auto.
Qed.

Lemma sctx_le : forall a x Ga P1 q1 P2 Q1 q2 Q2,
  ctx_le P1 Q1 -> is_true (qleb q1 q2) -> ctx_le P2 Q2 ->
  ctx_le (sctx a x Ga P1 q1 P2) (sctx a x Ga Q1 q2 Q2).
Proof.
  unfold sctx; intros. apply ctx_le_app. apply ctx_le_substG; auto.
  apply ctx_le_plus; auto. apply ctx_le_mul_l; auto.
Qed.

Lemma erase_sctx : forall a x Ga P1 q P2, erase P2 = erase Ga ->
  erase (sctx a x Ga P1 q P2) = substD a x (erase P1) ++ erase P2.
Proof.
  unfold sctx; intros. rewrite erase_app erase_substG erase_plus; auto. rewrite erase_mul; auto.
Qed.

Lemma uniq_substD_app : forall a x D1 D2, uniq (D1 ++ D2) -> uniq (substD a x D1 ++ D2).
Proof.
  induction D1 as [|[y s] D1]; simpl; intros; auto.
  inversion H; subst. constructor; auto. rewrite dom_app dom_substD. rewrite dom_app in H4. auto.
Qed.

Lemma erase_mid_inv : forall G1 x q s G2 D1 D2, erase (G1 ++ (x, (q, s)) :: G2) = D1 ++ (x, s) :: D2 ->
  erase G1 = D1 -> erase G2 = D2.
Proof.
  intros. rewrite erase_app in H. subst. apply app_len_inv in H; auto. destruct H as [_ H].
  simpl in H. inversion H. auto.
Qed.

Lemma T_eq_ty : forall D0 G a A B, Typing D0 G a A -> A = B -> Typing D0 G a B.
Proof. intros; subst; auto. Qed.

Lemma T_eq_ctx : forall D0 G1 G2 a A, Typing D0 G1 a A -> G1 = G2 -> Typing D0 G2 a A.
Proof. intros; subst; auto. Qed.

Lemma subst_open_fresh : forall t u x v, lc_tm u -> x `notin` fv_tm_tm v ->
  subst_tm_tm u x (open_tm_wrt_tm t v) = open_tm_wrt_tm (subst_tm_tm u x t) v.
Proof. intros. rewrite subst_open; auto. rewrite (subst_fresh v); auto. Qed.


Ltac sov xx Lca z :=
  let Hne := fresh "Hne" in
  assert (Hne : xx <> z) by (intro; subst; fsetdec);
  repeat rewrite <- (subst_open_var _ _ _ _ Hne Lca).

Ltac s_cof IH z s r D1 G1 q G2 xx AA DD2 Ga aa :=
  eapply (IH z) with (DD1 := z ~ s ++ D1) (GG1 := z ~ (r, s) ++ G1) (xx := xx) (AA := AA) (DD2 := DD2)
                     (qq := q) (GG2 := G2) (Ga := Ga) (aa := aa);
  try reflexivity; try eassumption;
  try (match goal with H : forall x, x `notin` _ -> Typing _ _ _ _ |- Typing _ _ _ _ => apply H end);
  simpl; try fsetdec; try congruence.

Lemma subst_aux : forall D0 G b B, Typing D0 G b B ->
  forall DD1 xx AA DD2 GG1 qq GG2 Ga aa,
  D0 = DD1 ++ xx ~ Tm AA ++ DD2 -> G = GG1 ++ xx ~ (qq, Tm AA) ++ GG2 -> erase GG1 = DD1 ->
  Typing DD2 Ga aa AA ->
  Typing (substD aa xx DD1 ++ DD2) (sctx aa xx Ga GG1 qq GG2) (subst_tm_tm aa xx b) (subst_tm_tm aa xx B).
Proof.
  intros D0 G b B H.
  induction H as
  [ D5 G2 a A G1 Ha IHa Hs
  |
  | D5 x A G Fx HA IHA
  | D5 x A G1 a B G2 Fx Ha IHa HA IHA
  | L D5 G1 G2 q A B r HA IHA HB IHB
  | L D5 G1 q A a B G2 Hb IHb HA IHA
  | D5 G1 q G2 a b B A Ha IHa Hb IHb
  | D5 G1 a B A G2 Ha IHa HB IHB Hbeta
  |
  |
  | L D5 G1 G2 a b r B B1 G3 Ha IHa EB1 Hb IHb HB IHB
  | D5 G q A HA IHA
  | D5 q G a A Ha IHa
  | L D5 G1 G2 a b r q A B G3 Ha IHa Hb IHb HB IHB
  | D5 G1 G2 A1 A2 HA1 IHA1 HA2 IHA2
  | D5 G a A1 A2 G1 Ha IHa HA2 IHA2
  | D5 G a A1 A2 G1 Ha IHa HA1 IHA1
  | L D5 q G1 G2 a b1 b2 r A1 A2 B B1 B2 G3 Hq Ha IHa EB1 EB2 Hb1 IHb1 Hb2 IHb2 HB IHB
  | L D5 G1 G2 q A B r HA IHA HB IHB
  | L D5 q G1 G2 a b A B G3 r Ha IHa Hb IHb HB IHB
  | L D5 G1 G2 a b r A B q A1 A2 G3 EA Ha IHa Hb IHb HB IHB ];
  intros DD1 xx AA DD2 GG1 qq GG2 Ga aa ED EG E1 Ta;
  pose proof (typing_lc _ _ _ _ Ta) as [Lca _];
  pose proof (proj1 (typing_ctx _ _ _ _ Ta)) as EGa.
  - (* T_sub *)
    subst D5 G2.
    destruct (ctx_sub_le _ _ _ Hs) as [Hle [Her Hu]].
    destruct (split_le_mid _ _ _ _ _ _ Hle) as [P1 [q1 [P2 [-> [L1 [Lq L2]]]]]].
    assert (EG2 : erase GG2 = DD2) by (eapply erase_mid_inv; [exact Her | exact E1]).
    assert (EP1 : erase P1 = DD1) by (rewrite (ctx_le_erase _ _ L1); auto).
    eapply T_sub with (G1 := sctx aa xx Ga P1 q1 P2). eapply IHa; eauto.
    apply le_ctx_sub. apply sctx_le; auto.
    rewrite erase_sctx; try congruence.
    apply uniq_substD_app. eapply uniq_remove_mid; eauto.
  - (* T_type *)
    destruct DD1; discriminate.
  - (* T_var *)
    destruct DD1 as [|[y s] DD1']; simpl in ED.
    + inversion ED; subst. destruct GG1 as [|[? [? ?]] ?]; [|simpl in E1; discriminate]. simpl in EG. inversion EG; subst.
      simpl. destr_if; [|congruence].
      rewrite subst_fresh.
      { destruct (typing_fv _ _ _ _ HA). fsetdec. }
      unfold sctx; simpl. rewrite mul_one mul_zero_plus; auto.
      destruct (typing_ctx _ _ _ _ HA). congruence.
    + injection ED as Ex Es ED'. subst y s D5.
      destruct GG1 as [|[y' [q' s']] GG1']; simpl in E1; [discriminate|].
      injection E1 as Ey Es' E1'. subst y' s'.
      simpl in EG. inversion EG; subst q'.
      match goal with H : ctx_mul _ G = _ |- _ =>
        destruct (split_mul_mid _ _ _ _ _ _ _ H) as [R1 [q1 [R2 [ER [ER1 [ER2 Eqq]]]]]] end.
      subst G GG1' GG2 qq.
      assert (Hne : x <> xx). { intro; subst. rewrite dom_app in Fx. simpl in Fx. fsetdec. }
      simpl subst_tm_tm at 1. destr_if; [congruence|].
      change (sctx aa xx Ga ((x, (Lin, Tm A)) :: ctx_mul Irr R1) (qmul Irr q1) (ctx_mul Irr R2)) with
        (x ~ (Lin, Tm (subst_tm_tm aa xx A)) ++ sctx aa xx Ga (ctx_mul Irr R1) (qmul Irr q1) (ctx_mul Irr R2)).
      rewrite <- sctx_mul.
      change (substD aa xx ((x, Tm A) :: DD1') ++ DD2) with (x ~ Tm (subst_tm_tm aa xx A) ++ (substD aa xx DD1' ++ DD2)).
      apply T_var.
      * rewrite dom_app dom_substD. rewrite !dom_app in Fx. simpl in Fx. fsetdec.
      * eapply IHA; try reflexivity; eauto. rewrite erase_mul in E1'. auto.
  - (* T_weak *)
    destruct DD1 as [|[y s] DD1']; simpl in ED.
    + inversion ED; subst.
      destruct GG1 as [|[? [? ?]] ?]; [|simpl in E1; discriminate]. simpl in EG. inversion EG; subst.
      destruct (typing_fv _ _ _ _ Ha). rewrite !subst_fresh; try fsetdec.
      unfold sctx; simpl. rewrite plus_mul_zero; auto.
      destruct (typing_ctx _ _ _ _ Ha). congruence.
    + injection ED as Ex Es ED'. subst y s D5.
      destruct GG1 as [|[y' [q' s']] GG1']; simpl in E1; [discriminate|].
      injection E1 as Ey Es' E1'. subst y' s'.
      simpl in EG. inversion EG; subst q' G1.
      destruct (split_erase_mid G2 DD1' xx (Tm AA) DD2) as [U1 [u [U2 [EU [EU1 EU2]]]]].
      { destruct (typing_ctx _ _ _ _ HA); auto. }
      subst G2.
      change (sctx aa xx Ga ((x, (Irr, Tm A)) :: GG1') qq GG2) with
        (x ~ (Irr, Tm (subst_tm_tm aa xx A)) ++ sctx aa xx Ga GG1' qq GG2).
      change (substD aa xx ((x, Tm A) :: DD1') ++ DD2) with (x ~ Tm (subst_tm_tm aa xx A) ++ (substD aa xx DD1' ++ DD2)).
      apply T_weak with (G2 := sctx aa xx Ga U1 u U2).
      * rewrite dom_app dom_substD. rewrite !dom_app in Fx. simpl in Fx. fsetdec.
      * eapply IHa; try reflexivity; eauto.
      * eapply IHA; try reflexivity; eauto.
  - (* T_pi *)
    subst D5.
    pose proof (proj1 (typing_ctx _ _ _ _ HA)) as S1.
    pose proof (cof_shape _ _ _ _ _ _ _ HB) as S2.
    destruct (split_plus_mid _ _ _ _ _ _ _ EG ltac:(congruence)) as [P1 [q1 [P2 [Q1 [q2 [Q2 [-> [-> [-> [-> [-> [F1 F2]]]]]]]]]]]].
    rewrite erase_plus in E1; auto.
    assert (EP2 : erase P2 = DD2) by (eapply erase_mid_inv; [exact S1 | exact E1]).
    rewrite <- sctx_plus; try (apply len_of_erase; auto); try congruence.
    cbn [subst_tm_tm].
    apply (T_pi (L \u {{xx}} \u fv_tm_tm aa \u dom (DD1 ++ xx ~ Tm AA ++ DD2))) with (r := r).
    + eapply IHA; try reflexivity; eauto.
    + intros z Fz. sov xx Lca z. s_cof IHB z (Tm A) r DD1 Q1 q2 Q2 xx AA DD2 Ga aa.
  - (* T_lam *)
    subst D5 G1.
    destruct (split_erase_mid G2 DD1 xx (Tm AA) DD2) as [U1 [u [U2 [-> [EU1 EU2]]]]].
    { destruct (typing_ctx _ _ _ _ HA); auto. }
    cbn [subst_tm_tm].
    apply (T_lam (L \u {{xx}} \u fv_tm_tm aa \u dom (DD1 ++ xx ~ Tm AA ++ DD2))) with (G2 := sctx aa xx Ga U1 u U2).
    + intros z Fz. sov xx Lca z. s_cof IHb z (Tm A) q DD1 GG1 qq GG2 xx AA DD2 Ga aa.
    + eapply IHA; try reflexivity; eauto.
  - (* T_app *)
    subst D5.
    pose proof (proj1 (typing_ctx _ _ _ _ Ha)) as S1.
    pose proof (proj1 (typing_ctx _ _ _ _ Hb)) as S2.
    destruct (split_plus_mid _ _ _ _ _ _ _ EG ltac:(rewrite erase_mul; congruence))
      as [P1 [q1 [P2 [Q1 [q2' [Q2 [-> [EQm [-> [-> [-> [F1 F2]]]]]]]]]]]].
    destruct (split_mul_mid _ _ _ _ _ _ _ EQm) as [R1 [q2 [R2 [-> [-> [-> ->]]]]]].
    rewrite erase_plus in E1; auto.
    rewrite erase_mul in F1. rewrite erase_mul in F2.
    assert (ER1 : erase R1 = DD1) by congruence.
    assert (ER2 : erase R2 = DD2) by (eapply erase_mid_inv; [exact S2 | exact ER1]).
    rewrite <- sctx_plus; try (apply len_of_erase; rewrite erase_mul; congruence); try (rewrite erase_mul; congruence).
    rewrite <- sctx_mul.
    rewrite (subst_open B aa xx b Lca).
    apply T_app with (A := subst_tm_tm aa xx A).
    + eapply IHa; try reflexivity; eauto.
    + eapply IHb; try reflexivity; eauto.
  - (* T_conv *)
    subst D5.
    destruct (split_erase_mid G2 DD1 xx (Tm AA) DD2) as [U1 [u [U2 [-> [EU1 EU2]]]]].
    { destruct (typing_ctx _ _ _ _ HB); auto. }
    eapply T_conv with (A := subst_tm_tm aa xx A) (G2 := sctx aa xx Ga U1 u U2).
    + eapply IHa; try reflexivity; eauto.
    + eapply IHB; try reflexivity; eauto.
    + apply subst_Beta1; auto.
  - (* T_unit *)
    destruct DD1; discriminate.
  - (* T_Unit *)
    destruct DD1; discriminate.
  - (* T_UnitE *)
    subst D5 B1.
    pose proof (proj1 (typing_ctx _ _ _ _ Ha)) as S1.
    pose proof (proj1 (typing_ctx _ _ _ _ Hb)) as S2.
    destruct (split_plus_mid _ _ _ _ _ _ _ EG ltac:(congruence)) as [P1 [q1 [P2 [Q1 [q2 [Q2 [-> [-> [-> [-> [-> [F1 F2]]]]]]]]]]]].
    destruct (split_erase_mid G3 DD1 xx (Tm AA) DD2) as [U1 [u [U2 [-> [EU1 EU2]]]]].
    { exact (cof_shape _ _ _ _ _ _ _ HB). }
    rewrite erase_plus in E1; auto.
    assert (EP2 : erase P2 = DD2) by (eapply erase_mid_inv; [exact S1 | exact E1]).
    rewrite <- sctx_plus; try (apply len_of_erase; auto); try congruence.
    rewrite (subst_open B aa xx a Lca). cbn [subst_tm_tm].
    apply (T_UnitE (L \u {{xx}} \u fv_tm_tm aa \u dom (DD1 ++ xx ~ Tm AA ++ DD2)))
      with (G3 := sctx aa xx Ga U1 u U2) (B1 := open_tm_wrt_tm (subst_tm_tm aa xx B) a_TmUnit).
    + eapply IHa; try reflexivity; eauto.
    + reflexivity.
    + eapply T_eq_ty. eapply IHb; try reflexivity; eauto. congruence.
      rewrite (subst_open B aa xx a_TmUnit Lca). reflexivity.
    + intros z Fz. sov xx Lca z. s_cof IHB z (Tm a_TyUnit) r DD1 U1 u U2 xx AA DD2 Ga aa.
  - (* T_Box *)
    subst D5. cbn [subst_tm_tm]. apply T_Box. eapply IHA; try reflexivity; eauto.
  - (* T_box *)
    subst D5.
    destruct (split_mul_mid _ _ _ _ _ _ _ EG) as [R1 [q1 [R2 [-> [-> [-> ->]]]]]].
    rewrite erase_mul in E1. rewrite <- sctx_mul. cbn [subst_tm_tm].
    apply T_box. eapply IHa; try reflexivity; eauto.
  - (* T_letbox *)
    subst D5.
    pose proof (proj1 (typing_ctx _ _ _ _ Ha)) as S1.
    pose proof (cof_shape _ _ _ _ _ _ _ Hb) as S2.
    destruct (split_plus_mid _ _ _ _ _ _ _ EG ltac:(congruence)) as [P1 [q1 [P2 [Q1 [q2 [Q2 [-> [-> [-> [-> [-> [F1 F2]]]]]]]]]]]].
    destruct (split_erase_mid G3 DD1 xx (Tm AA) DD2) as [U1 [u [U2 [-> [EU1 EU2]]]]].
    { exact (cof_shape _ _ _ _ _ _ _ HB). }
    rewrite erase_plus in E1; auto.
    assert (EP2 : erase P2 = DD2) by (eapply erase_mid_inv; [exact S1 | exact E1]).
    rewrite <- sctx_plus; try (apply len_of_erase; auto); try congruence.
    rewrite (subst_open B aa xx a Lca). cbn [subst_tm_tm].
    apply (T_letbox (L \u {{xx}} \u fv_tm_tm aa \u dom (DD1 ++ xx ~ Tm AA ++ DD2)))
      with (G3 := sctx aa xx Ga U1 u U2).
    + eapply IHa; try reflexivity; eauto.
    + intros z Fz.
      rewrite <- (subst_open_fresh B aa xx (a_box q (a_Var_f z)) Lca); [|simpl; fsetdec].
      sov xx Lca z. s_cof IHb z (Tm A) q DD1 Q1 q2 Q2 xx AA DD2 Ga aa.
    + intros z Fz. sov xx Lca z. s_cof IHB z (Tm (a_Box q A)) r DD1 U1 u U2 xx AA DD2 Ga aa.
  - (* T_sum *)
    subst D5.
    pose proof (proj1 (typing_ctx _ _ _ _ HA1)) as S1.
    pose proof (proj1 (typing_ctx _ _ _ _ HA2)) as S2.
    destruct (split_plus_mid _ _ _ _ _ _ _ EG ltac:(congruence)) as [P1 [q1 [P2 [Q1 [q2 [Q2 [-> [-> [-> [-> [-> [F1 F2]]]]]]]]]]]].
    rewrite erase_plus in E1; auto.
    assert (EP2 : erase P2 = DD2) by (eapply erase_mid_inv; [exact S1 | exact E1]).
    rewrite <- sctx_plus; try (apply len_of_erase; auto); try congruence.
    cbn [subst_tm_tm]. apply T_sum.
    + eapply IHA1; try reflexivity; eauto.
    + eapply IHA2; try reflexivity; eauto. congruence.
  - (* T_inj1 *)
    subst D5 G.
    destruct (split_erase_mid G1 DD1 xx (Tm AA) DD2) as [U1 [u [U2 [-> [EU1 EU2]]]]].
    { destruct (typing_ctx _ _ _ _ HA2); auto. }
    cbn [subst_tm_tm]. apply T_inj1 with (G1 := sctx aa xx Ga U1 u U2).
    + eapply IHa; try reflexivity; eauto.
    + eapply IHA2; try reflexivity; eauto.
  - (* T_inj2 *)
    subst D5 G.
    destruct (split_erase_mid G1 DD1 xx (Tm AA) DD2) as [U1 [u [U2 [-> [EU1 EU2]]]]].
    { destruct (typing_ctx _ _ _ _ HA1); auto. }
    cbn [subst_tm_tm]. apply T_inj2 with (G1 := sctx aa xx Ga U1 u U2).
    + eapply IHa; try reflexivity; eauto.
    + eapply IHA1; try reflexivity; eauto.
  - (* T_case *)
    subst D5.
    pose proof (proj1 (typing_ctx _ _ _ _ Ha)) as S1.
    pose proof (proj1 (typing_ctx _ _ _ _ Hb1)) as S2.
    destruct (split_plus_mid _ _ _ _ _ _ _ EG ltac:(rewrite erase_mul; congruence))
      as [P1 [q1' [P2 [Q1 [q2 [Q2 [EPm [-> [-> [-> [-> [F1 F2]]]]]]]]]]]].
    destruct (split_mul_mid _ _ _ _ _ _ _ EPm) as [R1 [q1 [R2 [-> [-> [-> ->]]]]]].
    destruct (split_erase_mid G3 DD1 xx (Tm AA) DD2) as [U1 [u [U2 [-> [EU1 EU2]]]]].
    { exact (cof_shape _ _ _ _ _ _ _ HB). }
    rewrite erase_plus in E1; auto.
    rewrite erase_mul in E1. rewrite erase_mul in F1. rewrite erase_mul in F2.
    assert (ER2 : erase R2 = DD2) by (eapply erase_mid_inv; [exact S1 | exact E1]).
    rewrite <- sctx_plus; try (apply len_of_erase; rewrite erase_mul; congruence); try (rewrite erase_mul; congruence); try congruence.
    rewrite <- sctx_mul.
    rewrite (subst_open B aa xx a Lca). cbn [subst_tm_tm].
    apply (T_case (L \u {{xx}} \u fv_tm_tm aa \u dom (DD1 ++ xx ~ Tm AA ++ DD2)))
      with (B1 := subst_tm_tm aa xx B1) (B2 := subst_tm_tm aa xx B2) (G3 := sctx aa xx Ga U1 u U2).
    + auto.
    + eapply IHa; try reflexivity; eauto.
    + intros z Fz.
      rewrite <- (subst_open_fresh B aa xx (a_Inj1 (a_Var_f z)) Lca); [|simpl; fsetdec].
      sov xx Lca z. rewrite EB1; auto.
    + intros z Fz.
      rewrite <- (subst_open_fresh B aa xx (a_Inj2 (a_Var_f z)) Lca); [|simpl; fsetdec].
      sov xx Lca z. rewrite EB2; auto.
    + eapply IHb1; try reflexivity; eauto. congruence.
    + eapply IHb2; try reflexivity; eauto. congruence.
    + intros z Fz. sov xx Lca z. s_cof IHB z (Tm (a_Sum A1 A2)) r DD1 U1 u U2 xx AA DD2 Ga aa.
  - (* T_Sigma *)
    subst D5.
    pose proof (proj1 (typing_ctx _ _ _ _ HA)) as S1.
    pose proof (cof_shape _ _ _ _ _ _ _ HB) as S2.
    destruct (split_plus_mid _ _ _ _ _ _ _ EG ltac:(congruence)) as [P1 [q1 [P2 [Q1 [q2 [Q2 [-> [-> [-> [-> [-> [F1 F2]]]]]]]]]]]].
    rewrite erase_plus in E1; auto.
    assert (EP2 : erase P2 = DD2) by (eapply erase_mid_inv; [exact S1 | exact E1]).
    rewrite <- sctx_plus; try (apply len_of_erase; auto); try congruence.
    cbn [subst_tm_tm].
    apply (T_Sigma (L \u {{xx}} \u fv_tm_tm aa \u dom (DD1 ++ xx ~ Tm AA ++ DD2))) with (r := r).
    + eapply IHA; try reflexivity; eauto.
    + intros z Fz. sov xx Lca z. s_cof IHB z (Tm A) r DD1 Q1 q2 Q2 xx AA DD2 Ga aa.
  - (* T_Tensor *)
    subst D5.
    pose proof (proj1 (typing_ctx _ _ _ _ Ha)) as S1.
    pose proof (proj1 (typing_ctx _ _ _ _ Hb)) as S2.
    destruct (split_plus_mid _ _ _ _ _ _ _ EG ltac:(rewrite erase_mul; congruence))
      as [P1 [q1' [P2 [Q1 [q2 [Q2 [EPm [-> [-> [-> [-> [F1 F2]]]]]]]]]]]].
    destruct (split_mul_mid _ _ _ _ _ _ _ EPm) as [R1 [q1 [R2 [-> [-> [-> ->]]]]]].
    destruct (split_erase_mid G3 DD1 xx (Tm AA) DD2) as [U1 [u [U2 [-> [EU1 EU2]]]]].
    { exact (cof_shape _ _ _ _ _ _ _ HB). }
    rewrite erase_plus in E1; auto.
    rewrite erase_mul in E1. rewrite erase_mul in F1. rewrite erase_mul in F2.
    assert (ER2 : erase R2 = DD2) by (eapply erase_mid_inv; [exact S1 | exact E1]).
    rewrite <- sctx_plus; try (apply len_of_erase; rewrite erase_mul; congruence); try (rewrite erase_mul; congruence); try congruence.
    rewrite <- sctx_mul.
    cbn [subst_tm_tm].
    apply (T_Tensor (L \u {{xx}} \u fv_tm_tm aa \u dom (DD1 ++ xx ~ Tm AA ++ DD2)))
      with (G3 := sctx aa xx Ga U1 u U2) (r := r).
    + eapply IHa; try reflexivity; eauto.
    + eapply T_eq_ty. eapply IHb; try reflexivity; eauto. congruence.
      rewrite (subst_open B aa xx a Lca). reflexivity.
    + intros z Fz. sov xx Lca z. s_cof IHB z (Tm A) r DD1 U1 u U2 xx AA DD2 Ga aa.
  - (* T_Spread *)
    subst D5 A.
    pose proof (proj1 (typing_ctx _ _ _ _ Ha)) as S1.
    pose proof (cof_shape2 _ _ _ _ _ _ _ Hb) as S2.
    destruct (split_plus_mid _ _ _ _ _ _ _ EG ltac:(congruence)) as [P1 [q1 [P2 [Q1 [q2 [Q2 [-> [-> [-> [-> [-> [F1 F2]]]]]]]]]]]].
    destruct (split_erase_mid G3 DD1 xx (Tm AA) DD2) as [U1 [u [U2 [-> [EU1 EU2]]]]].
    { exact (cof_shape _ _ _ _ _ _ _ HB). }
    rewrite erase_plus in E1; auto.
    assert (EP2 : erase P2 = DD2) by (eapply erase_mid_inv; [exact S1 | exact E1]).
    rewrite <- sctx_plus; try (apply len_of_erase; auto); try congruence.
    rewrite (subst_open B aa xx a Lca). cbn [subst_tm_tm].
    apply (T_Spread (L \u {{xx}} \u fv_tm_tm aa \u dom (DD1 ++ xx ~ Tm AA ++ DD2)))
      with (q := q) (A1 := subst_tm_tm aa xx A1) (A2 := subst_tm_tm aa xx A2) (G3 := sctx aa xx Ga U1 u U2).
    + reflexivity.
    + eapply IHa; try reflexivity; eauto.
    + intros z Fz w Fw.
      assert (Hnw : xx <> w) by (intro; subst; fsetdec).
      rewrite <- (subst_open_fresh B aa xx (a_Tensor (a_Var_f z) (a_Var_f w)) Lca); [|simpl; fsetdec].
      rewrite <- (subst_close _ aa xx w Hnw); [|fsetdec|auto].
      sov xx Lca z.
      eapply (IHb z ltac:(fsetdec) w ltac:(fsetdec)) with (DD1 := z ~ Tm A1 ++ DD1) (GG1 := z ~ (q, Tm A1) ++ Q1)
        (xx := xx) (AA := AA) (DD2 := DD2) (qq := q2) (GG2 := Q2) (Ga := Ga) (aa := aa);
      try reflexivity; try eassumption; try (apply Hb; fsetdec); simpl; try fsetdec; try congruence.
    + intros z Fz. sov xx Lca z. s_cof IHB z (Tm (a_Sigma q A1 A2)) r DD1 U1 u U2 xx AA DD2 Ga aa.
Qed.

Lemma subst_typing : forall D0 x A G1 q b B Ga a,
  Typing (x ~ Tm A ++ D0) (x ~ (q, Tm A) ++ G1) b B -> Typing D0 Ga a A ->
  Typing D0 (ctx_plus G1 (ctx_mul q Ga)) (subst_tm_tm a x b) (subst_tm_tm a x B).
Proof.
  intros. eapply (subst_aux _ _ _ _ H nil x A D0 nil q G1 Ga a); eauto.
Qed.

(* ===================== Inversion ===================== *)

Definition conv (D0:D) (T1 T2:tm) := T1 = T2 \/ (Beta T1 T2 /\ exists G, Typing D0 G T2 a_Type).

Lemma conv_weak : forall D0 T1 T2 x A G3, conv D0 T1 T2 -> x `notin` dom D0 -> Typing D0 G3 A a_Type ->
  conv (x ~ Tm A ++ D0) T1 T2.
Proof.
  unfold conv; intros. destruct H as [|[? [G ?]]]; auto.
  right. split; auto. exists (x ~ (Irr, Tm A) ++ G). eapply T_weak; eauto.
Qed.

Lemma conv_trans : forall D0 T1 T2 T3 G, conv D0 T1 T2 -> Beta T2 T3 -> Typing D0 G T3 a_Type -> conv D0 T1 T3.
Proof.
  unfold conv; intros. right. split; eauto. destruct H as [|[? _]]; subst; auto. eapply B_Trans; eauto.
Qed.

Lemma weaken_cof : forall L D0 A0 q G1 x A G3 (P Q : atom -> tm),
  (forall z, z `notin` L -> Typing (z ~ Tm A0 ++ D0) (z ~ (q, Tm A0) ++ G1) (P z) (Q z)) ->
  x `notin` dom D0 -> Typing D0 G3 A a_Type ->
  forall z, z `notin` L \u {{x}} -> Typing (z ~ Tm A0 ++ x ~ Tm A ++ D0) (z ~ (q, Tm A0) ++ x ~ (Irr, Tm A) ++ G1) (P z) (Q z).
Proof.
  intros. apply (weaken_mid (z ~ Tm A0) D0 (z ~ (q, Tm A0)) G1 _ _ x A G3); auto.
Qed.

Lemma inv_lam : forall D0 G t T, Typing D0 G t T -> forall q A b, t = a_Lam q A b ->
  exists L B G1, ctx_le G1 G /\
    (forall x, x `notin` L -> Typing (x ~ Tm A ++ D0) (x ~ (q, Tm A) ++ G1) (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))) /\
    (exists G2, Typing D0 G2 A a_Type) /\ conv D0 (a_Pi q A B) T.
Proof.
  induction 1; intros qq AA bb Eq; try discriminate.
  - destruct (IHTyping _ _ _ Eq) as [L [B [G0 [? [? [? ?]]]]]].
    exists L, B, G0. destruct (ctx_sub_le _ _ _ H0) as [? _]. repeat split; eauto using ctx_le_trans.
  - destruct (IHTyping1 _ _ _ Eq) as [L [B0 [G0 [? [Hbody [[G4 ?] ?]]]]]].
    exists (L \u {{x}}), B0, (x ~ (Irr, Tm A) ++ G0). repeat split.
    + simpl. constructor; auto. apply qleb_refl.
    + intros. eapply (weaken_cof _ _ _ _ _ _ _ _ _ _ Hbody); eauto.
    + exists (x ~ (Irr, Tm A) ++ G4). eapply T_weak; eauto.
    + eapply conv_weak; eauto.
  - inversion Eq; subst. exists L, B, G1. split; [auto|]. split; [auto|]. split; [eauto|]. left; auto.
  - destruct (IHTyping1 _ _ _ Eq) as [L [B0 [G0 [? [? [? ?]]]]]].
    exists L, B0, G0. repeat split; eauto. eapply conv_trans; eauto.
Qed.

Lemma inv_pi : forall D0 G t T, Typing D0 G t T -> forall q A B, t = a_Pi q A B ->
  (exists G1, Typing D0 G1 A a_Type) /\
  exists L r G2, forall x, x `notin` L -> Typing (x ~ Tm A ++ D0) (x ~ (r, Tm A) ++ G2) (open_tm_wrt_tm B (a_Var_f x)) a_Type.
Proof.
  induction 1; intros qq AA BB Eq; try discriminate.
  - eauto.
  - destruct (IHTyping1 _ _ _ Eq) as [[G4 ?] [L [r [G0 Hbody]]]].
    split. exists (x ~ (Irr, Tm A) ++ G4). eapply T_weak; eauto.
    exists (L \u {{x}}), r, (x ~ (Irr, Tm A) ++ G0). intros. eapply (weaken_cof _ _ _ _ _ _ _ _ _ _ Hbody); eauto.
  - inversion Eq; subst. split; [eauto | do 3 eexists; eauto].
  - eauto.
Qed.

Lemma inv_sigma : forall D0 G t T, Typing D0 G t T -> forall q A B, t = a_Sigma q A B ->
  (exists G1, Typing D0 G1 A a_Type) /\
  exists L r G2, forall x, x `notin` L -> Typing (x ~ Tm A ++ D0) (x ~ (r, Tm A) ++ G2) (open_tm_wrt_tm B (a_Var_f x)) a_Type.
Proof.
  induction 1; intros qq AA BB Eq; try discriminate.
  - eauto.
  - destruct (IHTyping1 _ _ _ Eq) as [[G4 ?] [L [r [G0 Hbody]]]].
    split. exists (x ~ (Irr, Tm A) ++ G4). eapply T_weak; eauto.
    exists (L \u {{x}}), r, (x ~ (Irr, Tm A) ++ G0). intros. eapply (weaken_cof _ _ _ _ _ _ _ _ _ _ Hbody); eauto.
  - eauto.
  - inversion Eq; subst. split; [eauto | do 3 eexists; eauto].
Qed.

Lemma inv_sum : forall D0 G t T, Typing D0 G t T -> forall A1 A2, t = a_Sum A1 A2 ->
  (exists G1, Typing D0 G1 A1 a_Type) /\ (exists G2, Typing D0 G2 A2 a_Type).
Proof.
  induction 1; intros AA1 AA2 Eq; try discriminate.
  - eauto.
  - destruct (IHTyping1 _ _ Eq) as [[G4 ?] [G5 ?]].
    split. exists (x ~ (Irr, Tm A) ++ G4). eapply T_weak; eauto.
    exists (x ~ (Irr, Tm A) ++ G5). eapply T_weak; eauto.
  - eauto.
  - inversion Eq; subst. eauto.
Qed.

Lemma inv_Box : forall D0 G t T, Typing D0 G t T -> forall q A, t = a_Box q A -> exists G1, Typing D0 G1 A a_Type.
Proof.
  induction 1; intros qq AA Eq; try discriminate.
  - eauto.
  - destruct (IHTyping1 _ _ Eq) as [G4 ?].
    exists (x ~ (Irr, Tm A) ++ G4). eapply T_weak; eauto.
  - eauto.
  - inversion Eq; subst. eauto.
Qed.

Lemma inv_box : forall D0 G t T, Typing D0 G t T -> forall q a, t = a_box q a ->
  exists A G1, ctx_le (ctx_mul q G1) G /\ Typing D0 G1 a A /\ conv D0 (a_Box q A) T.
Proof.
  induction 1; intros qq aa Eq; try discriminate.
  - destruct (IHTyping _ _ Eq) as [A0 [G0 [? [? ?]]]].
    exists A0, G0. destruct (ctx_sub_le _ _ _ H0) as [? _]. repeat split; eauto using ctx_le_trans.
  - destruct (IHTyping1 _ _ Eq) as [A0 [G0 [? [? ?]]]].
    exists A0, (x ~ (Irr, Tm A) ++ G0). repeat split.
    + simpl. constructor; auto. rewrite qmul_0_r. apply qleb_refl.
    + eapply T_weak; eauto.
    + eapply conv_weak; eauto.
  - destruct (IHTyping1 _ _ Eq) as [A0 [G0 [? [? ?]]]].
    exists A0, G0. repeat split; eauto. eapply conv_trans; eauto.
  - inversion Eq; subst. exists A, G. repeat split; auto. left; auto.
Qed.

Lemma inv_inj1 : forall D0 G t T, Typing D0 G t T -> forall a, t = a_Inj1 a ->
  exists A1 A2 G1, ctx_le G1 G /\ Typing D0 G1 a A1 /\ conv D0 (a_Sum A1 A2) T.
Proof.
  induction 1; intros aa Eq; try discriminate.
  - destruct (IHTyping _ Eq) as [A1 [A2 [G0 [? [? ?]]]]].
    exists A1, A2, G0. destruct (ctx_sub_le _ _ _ H0) as [? _]. repeat split; eauto using ctx_le_trans.
  - destruct (IHTyping1 _ Eq) as [A1 [A2 [G0 [? [? ?]]]]].
    exists A1, A2, (x ~ (Irr, Tm A) ++ G0). repeat split.
    + simpl. constructor; auto. apply qleb_refl.
    + eapply T_weak; eauto.
    + eapply conv_weak; eauto.
  - destruct (IHTyping1 _ Eq) as [A1 [A2 [G0 [? [? ?]]]]].
    exists A1, A2, G0. repeat split; eauto. eapply conv_trans; eauto.
  - inversion Eq; subst. exists A1, A2, G. repeat split; auto. left; auto.
Qed.

Lemma inv_inj2 : forall D0 G t T, Typing D0 G t T -> forall a, t = a_Inj2 a ->
  exists A1 A2 G1, ctx_le G1 G /\ Typing D0 G1 a A2 /\ conv D0 (a_Sum A1 A2) T.
Proof.
  induction 1; intros aa Eq; try discriminate.
  - destruct (IHTyping _ Eq) as [A1 [A2 [G0 [? [? ?]]]]].
    exists A1, A2, G0. destruct (ctx_sub_le _ _ _ H0) as [? _]. repeat split; eauto using ctx_le_trans.
  - destruct (IHTyping1 _ Eq) as [A1 [A2 [G0 [? [? ?]]]]].
    exists A1, A2, (x ~ (Irr, Tm A) ++ G0). repeat split.
    + simpl. constructor; auto. apply qleb_refl.
    + eapply T_weak; eauto.
    + eapply conv_weak; eauto.
  - destruct (IHTyping1 _ Eq) as [A1 [A2 [G0 [? [? ?]]]]].
    exists A1, A2, G0. repeat split; eauto. eapply conv_trans; eauto.
  - inversion Eq; subst. exists A1, A2, G. repeat split; auto. left; auto.
Qed.

Lemma inv_tensor : forall D0 G t T, Typing D0 G t T -> forall a b, t = a_Tensor a b ->
  exists q A B G1 G2, ctx_le (ctx_plus (ctx_mul q G1) G2) G /\ Typing D0 G1 a A /\
    Typing D0 G2 b (open_tm_wrt_tm B a) /\ conv D0 (a_Sigma q A B) T.
Proof.
  induction 1; intros aa bb Eq; try discriminate.
  - destruct (IHTyping _ _ Eq) as [q [A0 [B0 [G3 [G4 [? [? [? ?]]]]]]]].
    exists q, A0, B0, G3, G4. destruct (ctx_sub_le _ _ _ H0) as [? _]. repeat split; eauto using ctx_le_trans.
  - destruct (IHTyping1 _ _ Eq) as [q [A0 [B0 [G3 [G4 [? [? [? ?]]]]]]]].
    exists q, A0, B0, (x ~ (Irr, Tm A) ++ G3), (x ~ (Irr, Tm A) ++ G4). repeat split.
    + simpl. constructor; auto. rewrite qmul_0_r qplus_0_l. apply qleb_refl.
    + eapply T_weak; eauto.
    + eapply T_weak; eauto.
    + eapply conv_weak; eauto.
  - destruct (IHTyping1 _ _ Eq) as [q [A0 [B0 [G3 [G4 [? [? [? ?]]]]]]]].
    exists q, A0, B0, G3, G4. repeat split; eauto. eapply conv_trans; eauto.
  - inversion Eq; subst. exists q, A, B, G1, G2. repeat split; auto. left; auto.
Qed.

Lemma inv_unit : forall D0 G t T, Typing D0 G t T -> t = a_TmUnit -> ctx_le (ctx_mul Irr G) G.
Proof.
  induction 1; intros Eq; try discriminate.
  - destruct (ctx_sub_le _ _ _ H0) as [Hle _].
    rewrite <- (mul_zero_le _ _ Hle). eapply ctx_le_trans; [apply IHTyping; auto | auto].
  - simpl. constructor; auto. rewrite qmul_0_l. apply qleb_refl.
  - auto.
  - simpl; auto.
Qed.

(* ===================== Preservation ===================== *)

Lemma T_le : forall D0 G G' a A, Typing D0 G a A -> ctx_le G G' -> Typing D0 G' a A.
Proof.
  intros. destruct (typing_ctx _ _ _ _ H). eapply T_sub; eauto.
  apply le_ctx_sub; auto. rewrite <- (ctx_le_erase _ _ H0). auto.
Qed.

Lemma cong_conv : forall L D0 A r G3 B G1 a a' G t,
  (forall y, y `notin` L -> Typing (y ~ Tm A ++ D0) (y ~ (r, Tm A) ++ G3) (open_tm_wrt_tm B (a_Var_f y)) a_Type) ->
  Typing D0 G1 a A -> Step a a' -> Typing D0 G t (open_tm_wrt_tm B a') -> Typing D0 G t (open_tm_wrt_tm B a).
Proof.
  intros. pick fresh y for (L \u fv_tm_tm B).
  assert (Hy := H y ltac:(auto)).
  assert (TB : Typing D0 (ctx_plus G3 (ctx_mul r G1)) (open_tm_wrt_tm B a) a_Type).
  { rewrite (subst_intro B a y); auto. exact (subst_typing _ _ _ _ _ _ _ _ _ Hy H0). }
  eapply T_conv; [exact H2 | exact TB | ].
  apply B_Sym. rewrite (subst_intro B a y); auto. rewrite (subst_intro B a' y); auto.
  apply subst_Beta2. exact (proj1 (typing_lc _ _ _ _ Hy)). apply B_Step; auto.
Qed.

Lemma pres_beta : forall D0 G1 G2 q q0 A0 a0 A B b,
  Typing D0 G1 (a_Lam q0 A0 a0) (a_Pi q A B) -> Typing D0 G2 b A ->
  Typing D0 (ctx_plus G1 (ctx_mul q G2)) (open_tm_wrt_tm a0 b) (open_tm_wrt_tm B b).
Proof.
  intros D0 G1 G2 q q0 A0 a0 A B b H H0.
  destruct (inv_lam _ _ _ _ H _ _ _ Logic.eq_refl) as [L [B' [G1' [Hle [Hbody [[G0 HA0] Hc]]]]]].
  pose proof (typing_lc _ _ _ _ H0) as [Lcb _].
  assert (Hctx : ctx_le (ctx_plus G1' (ctx_mul q G2)) (ctx_plus G1 (ctx_mul q G2))) by (apply ctx_le_plus; auto).
  destruct Hc as [Heq | [Hbeta [G3 HPi]]].
  - inversion Heq; subst.
    eapply T_le; [|exact Hctx].
    pick fresh x for (L \u fv_tm_tm a0 \u fv_tm_tm B).
    rewrite (subst_intro a0 b x); auto. rewrite (subst_intro B b x); auto.
    eapply subst_typing; eauto.
  - assert (q0 = q) by (eapply invert_Beta_a_Pi0; eauto). subst q0.
    assert (BA : Beta A0 A) by (eapply invert_Beta_a_Pi1; eauto).
    destruct (inv_pi _ _ _ _ HPi _ _ _ Logic.eq_refl) as [_ [L2 [r [G4 HB]]]].
    pick fresh x for (L \u L2 \u fv_tm_tm a0 \u fv_tm_tm B \u fv_tm_tm B').
    assert (Hb0 : Typing D0 G2 b A0) by (eapply T_conv; [exact H0 | exact HA0 | apply B_Sym; auto]).
    assert (T1 : Typing D0 (ctx_plus G1' (ctx_mul q G2)) (open_tm_wrt_tm a0 b) (open_tm_wrt_tm B' b)).
    { rewrite (subst_intro a0 b x); auto. rewrite (subst_intro B' b x); auto. eapply subst_typing; eauto. }
    assert (T2 : Typing D0 (ctx_plus G4 (ctx_mul r G2)) (open_tm_wrt_tm B b) a_Type).
    { rewrite (subst_intro B b x); auto. exact (subst_typing _ _ _ _ _ _ _ _ _ (HB x ltac:(auto)) H0). }
    assert (BB : Beta (open_tm_wrt_tm B' b) (open_tm_wrt_tm B b)).
    { rewrite (subst_intro B' b x); auto. rewrite (subst_intro B b x); auto.
      apply subst_Beta1; auto. eapply invert_Beta_a_Pi2; eauto. }
    eapply T_le; [|exact Hctx]. eapply T_conv; eauto.
Qed.

Lemma pres_boxbeta : forall L D0 G1 G2 q0 a0 b q A B,
  Typing D0 G1 (a_box q0 a0) (a_Box q A) ->
  (forall x, x `notin` L -> Typing (x ~ Tm A ++ D0) (x ~ (q, Tm A) ++ G2) (open_tm_wrt_tm b (a_Var_f x))
                                   (open_tm_wrt_tm B (a_box q (a_Var_f x)))) ->
  Typing D0 (ctx_plus G1 G2) (open_tm_wrt_tm b a0) (open_tm_wrt_tm B (a_box q0 a0)).
Proof.
  intros L D0 G1 G2 q0 a0 b q A B H Hb.
  destruct (inv_box _ _ _ _ H _ _ Logic.eq_refl) as [A' [G1' [Hle [Ha0 Hc]]]].
  assert (q0 = q /\ Typing D0 G1' a0 A) as [-> Ha].
  { destruct Hc as [Heq | [Hbeta [G4 HBox]]].
    - inversion Heq; subst; auto.
    - split. eapply invert_Beta_Box2; eauto.
      destruct (inv_Box _ _ _ _ HBox _ _ Logic.eq_refl) as [G5 HA].
      eapply T_conv; eauto. eapply invert_Beta_Box1; eauto. }
  pose proof (typing_lc _ _ _ _ Ha) as [Lca _].
  pose proof (proj1 (typing_ctx _ _ _ _ H)) as S1.
  pose proof (proj1 (typing_ctx _ _ _ _ Ha)) as S1'.
  pose proof (cof_shape _ _ _ _ _ _ _ Hb) as S2.
  pick fresh x for (L \u fv_tm_tm b \u fv_tm_tm B).
  assert (T1 : Typing D0 (ctx_plus G2 (ctx_mul q G1')) (open_tm_wrt_tm b a0) (open_tm_wrt_tm B (a_box q a0))).
  { rewrite (subst_intro b a0 x); auto.
    replace (open_tm_wrt_tm B (a_box q a0)) with (subst_tm_tm a0 x (open_tm_wrt_tm B (a_box q (a_Var_f x)))).
    eapply subst_typing; eauto.
    rewrite subst_open; auto. rewrite (subst_fresh B); auto. simpl. destr_if; congruence. }
  eapply T_le; [exact T1|].
  rewrite plus_comm. rewrite erase_mul; congruence.
  apply ctx_le_plus; auto.
Qed.

Lemma pres_case1 : forall L D0 q G1 G2 a0 b1 A1 A2 B B1,
  Typing D0 G1 (a_Inj1 a0) (a_Sum A1 A2) ->
  (forall x, x `notin` L -> open_tm_wrt_tm B1 (a_Var_f x) = open_tm_wrt_tm B (a_Inj1 (a_Var_f x))) ->
  Typing D0 G2 b1 (a_Pi q A1 B1) ->
  Typing D0 (ctx_plus (ctx_mul q G1) G2) (a_App b1 a0) (open_tm_wrt_tm B (a_Inj1 a0)).
Proof.
  intros L D0 q G1 G2 a0 b1 A1 A2 B B1 H EB Hb.
  destruct (inv_inj1 _ _ _ _ H _ Logic.eq_refl) as [A1' [A2' [G1' [Hle [Ha0 Hc]]]]].
  assert (Ha : Typing D0 G1' a0 A1).
  { destruct Hc as [Heq | [Hbeta [G4 HSum]]].
    - inversion Heq; subst; auto.
    - destruct (inv_sum _ _ _ _ HSum _ _ Logic.eq_refl) as [[G5 HA1] _].
      eapply T_conv; eauto. eapply invert_Beta_Sum1; eauto. }
  pose proof (typing_lc _ _ _ _ Ha) as [Lca _].
  pose proof (proj1 (typing_ctx _ _ _ _ H)) as S1.
  pose proof (proj1 (typing_ctx _ _ _ _ Hb)) as S2.
  pick fresh z for (L \u fv_tm_tm B1 \u fv_tm_tm B).
  replace (open_tm_wrt_tm B (a_Inj1 a0)) with (open_tm_wrt_tm B1 a0).
  2:{ rewrite (subst_intro B1 a0 z); auto. rewrite EB; auto. rewrite subst_open; auto.
      rewrite (subst_fresh B); auto. simpl. destr_if; congruence. }
  eapply T_le. eapply T_app; eauto.
  rewrite (plus_comm (ctx_mul q G1) G2). rewrite erase_mul; congruence.
  apply ctx_le_plus; auto. apply ctx_le_mul; auto.
Qed.

Lemma pres_case2 : forall L D0 q G1 G2 a0 b2 A1 A2 B B2,
  Typing D0 G1 (a_Inj2 a0) (a_Sum A1 A2) ->
  (forall x, x `notin` L -> open_tm_wrt_tm B2 (a_Var_f x) = open_tm_wrt_tm B (a_Inj2 (a_Var_f x))) ->
  Typing D0 G2 b2 (a_Pi q A2 B2) ->
  Typing D0 (ctx_plus (ctx_mul q G1) G2) (a_App b2 a0) (open_tm_wrt_tm B (a_Inj2 a0)).
Proof.
  intros L D0 q G1 G2 a0 b2 A1 A2 B B2 H EB Hb.
  destruct (inv_inj2 _ _ _ _ H _ Logic.eq_refl) as [A1' [A2' [G1' [Hle [Ha0 Hc]]]]].
  assert (Ha : Typing D0 G1' a0 A2).
  { destruct Hc as [Heq | [Hbeta [G4 HSum]]].
    - inversion Heq; subst; auto.
    - destruct (inv_sum _ _ _ _ HSum _ _ Logic.eq_refl) as [_ [G5 HA2]].
      eapply T_conv; eauto. eapply invert_Beta_Sum2; eauto. }
  pose proof (typing_lc _ _ _ _ Ha) as [Lca _].
  pose proof (proj1 (typing_ctx _ _ _ _ H)) as S1.
  pose proof (proj1 (typing_ctx _ _ _ _ Hb)) as S2.
  pick fresh z for (L \u fv_tm_tm B2 \u fv_tm_tm B).
  replace (open_tm_wrt_tm B (a_Inj2 a0)) with (open_tm_wrt_tm B2 a0).
  2:{ rewrite (subst_intro B2 a0 z); auto. rewrite EB; auto. rewrite subst_open; auto.
      rewrite (subst_fresh B); auto. simpl. destr_if; congruence. }
  eapply T_le. eapply T_app; eauto.
  rewrite (plus_comm (ctx_mul q G1) G2). rewrite erase_mul; congruence.
  apply ctx_le_plus; auto. apply ctx_le_mul; auto.
Qed.

Lemma pres_spreadbeta : forall L D0 G1 G2 G3 a0 a1 b r q A1 A2 B,
  Typing D0 G1 (a_Tensor a0 a1) (a_Sigma q A1 A2) ->
  (forall x, x `notin` L -> forall y, y `notin` L \u {{x}} ->
     Typing (x ~ Tm A1 ++ D0) (x ~ (q, Tm A1) ++ G2) (open_tm_wrt_tm b (a_Var_f x))
            (a_Pi Lin (open_tm_wrt_tm A2 (a_Var_f x))
                  (close_tm_wrt_tm y (open_tm_wrt_tm B (a_Tensor (a_Var_f x) (a_Var_f y)))))) ->
  (forall y, y `notin` L -> Typing (y ~ Tm (a_Sigma q A1 A2) ++ D0) (y ~ (r, Tm (a_Sigma q A1 A2)) ++ G3)
                                   (open_tm_wrt_tm B (a_Var_f y)) a_Type) ->
  Typing D0 (ctx_plus G1 G2) (a_App (open_tm_wrt_tm b a0) a1) (open_tm_wrt_tm B (a_Tensor a0 a1)).
Proof.
  intros L D0 G1 G2 G3 a0 a1 b r q A1 A2 B H Hb HB.
  destruct (inv_tensor _ _ _ _ H _ _ Logic.eq_refl) as [q' [A' [B' [Ga [Gb [Hle [Ha0 [Ha1 Hc]]]]]]]].
  pose proof (typing_lc _ _ _ _ Ha0) as [Lca0 _].
  pose proof (typing_lc _ _ _ _ Ha1) as [Lca1 _].
  assert (q' = q /\ Typing D0 Ga a0 A1 /\ Typing D0 Gb a1 (open_tm_wrt_tm A2 a0)) as [-> [Ha Hc1]].
  { destruct Hc as [Heq | [Hbeta [G4 HSig]]].
    - inversion Heq; subst; auto.
    - split. eapply invert_Beta_a_Sigma0; eauto.
      destruct (inv_sigma _ _ _ _ HSig _ _ _ Logic.eq_refl) as [[G5 HA1] [L3 [r3 [G6 HA2]]]].
      assert (Ha : Typing D0 Ga a0 A1) by (eapply T_conv; eauto; eapply invert_Beta_a_Sigma1; eauto).
      split; auto.
      pick fresh x for (L3 \u fv_tm_tm B' \u fv_tm_tm A2).
      eapply T_conv; eauto.
      + rewrite (subst_intro A2 a0 x); auto.
        exact (subst_typing _ _ _ _ _ _ _ _ _ (HA2 x ltac:(auto)) Ha).
      + rewrite (subst_intro A2 a0 x); auto. rewrite (subst_intro B' a0 x); auto.
        apply subst_Beta1; auto. eapply invert_Beta_a_Sigma2; eauto. }
  pose proof (proj1 (typing_ctx _ _ _ _ H)) as S1.
  pose proof (proj1 (typing_ctx _ _ _ _ Ha)) as Sa.
  pose proof (proj1 (typing_ctx _ _ _ _ Hc1)) as Sb.
  pose proof (cof_shape2 _ _ _ _ _ _ _ Hb) as S2.
  pick fresh x for (L \u fv_tm_tm b \u fv_tm_tm A2 \u fv_tm_tm B \u fv_tm_tm a0 \u fv_tm_tm a1).
  pick fresh y for (L \u {{x}} \u fv_tm_tm B \u fv_tm_tm a0 \u fv_tm_tm a1).
  assert (Hxy : x <> y) by (intro; subst; fsetdec).
  assert (LcB : forall u, lc_tm u -> lc_tm (open_tm_wrt_tm B u)).
  { intros. eapply lc_open_lc; eauto. exact (proj1 (typing_lc _ _ _ _ (HB y ltac:(auto)))). }
  assert (T1 : Typing D0 (ctx_plus G2 (ctx_mul q Ga)) (open_tm_wrt_tm b a0)
                 (a_Pi Lin (open_tm_wrt_tm A2 a0) (close_tm_wrt_tm y (open_tm_wrt_tm B (a_Tensor a0 (a_Var_f y)))))).
  { rewrite (subst_intro b a0 x); auto.
    replace (a_Pi Lin (open_tm_wrt_tm A2 a0) (close_tm_wrt_tm y (open_tm_wrt_tm B (a_Tensor a0 (a_Var_f y)))))
      with (subst_tm_tm a0 x (a_Pi Lin (open_tm_wrt_tm A2 (a_Var_f x))
                  (close_tm_wrt_tm y (open_tm_wrt_tm B (a_Tensor (a_Var_f x) (a_Var_f y)))))).
    exact (subst_typing _ _ _ _ _ _ _ _ _ (Hb x ltac:(auto) y ltac:(auto)) Ha).
    cbn [subst_tm_tm]. f_equal.
    - symmetry. apply subst_intro; auto.
    - rewrite subst_close; auto. f_equal. rewrite subst_open; auto. rewrite (subst_fresh B); auto.
      simpl. repeat destr_if; congruence. }
  assert (T2 := T_app _ _ _ _ _ _ _ _ T1 Hc1).
  eapply T_le.
  - eapply T_eq_ty; [exact T2|].
    rewrite open_close; try (apply LcB; constructor; auto; constructor; fail).
    rewrite subst_open; auto. rewrite (subst_fresh B); auto.
    simpl. repeat destr_if; try congruence. rewrite (subst_fresh a0); auto.
  - rewrite mul_one. rewrite <- plus_assoc; try rewrite erase_mul; try congruence.
    rewrite (plus_comm G2); try rewrite erase_plus; try rewrite erase_mul; try congruence.
    apply ctx_le_plus; auto.
Qed.

Theorem preservation_aux: forall D G a A, Typing D G a A -> forall a', Step a a' -> Typing D G a' A.
Proof.
  intros D0 G a A H.
  induction H as
  [ D5 G2 a A G1 Ha IHa Hs
  |
  | D5 x A G Fx HA IHA
  | D5 x A G1 a B G2 Fx Ha IHa HA IHA
  | L D5 G1 G2 q A B r HA IHA HB IHB
  | L D5 G1 q A a B G2 Hb IHb HA IHA
  | D5 G1 q G2 a b B A Ha IHa Hb IHb
  | D5 G1 a B A G2 Ha IHa HB IHB Hbeta
  |
  |
  | L D5 G1 G2 a b r B B1 G3 Ha IHa EB1 Hb IHb HB IHB
  | D5 G q A HA IHA
  | D5 q G a A Ha IHa
  | L D5 G1 G2 a b r q A B G3 Ha IHa Hb IHb HB IHB
  | D5 G1 G2 A1 A2 HA1 IHA1 HA2 IHA2
  | D5 G a A1 A2 G1 Ha IHa HA2 IHA2
  | D5 G a A1 A2 G1 Ha IHa HA1 IHA1
  | L D5 q G1 G2 a b1 b2 r A1 A2 B B1 B2 G3 Hq Ha IHa EB1 EB2 Hb1 IHb1 Hb2 IHb2 HB IHB
  | L D5 G1 G2 q A B r HA IHA HB IHB
  | L D5 q G1 G2 a b A B G3 r Ha IHa Hb IHb HB IHB
  | L D5 G1 G2 a b r A B q A1 A2 G3 EA Ha IHa Hb IHb HB IHB ];
  intros a' HS.
  - (* T_sub *) eapply T_sub; eauto.
  - inversion HS.
  - inversion HS.
  - (* T_weak *) eapply T_weak; eauto.
  - inversion HS.
  - inversion HS.
  - (* T_app *)
    inversion HS; subst.
    + eapply T_app; eauto.
    + eapply pres_beta; eauto.
  - (* T_conv *) eapply T_conv; eauto.
  - inversion HS.
  - inversion HS.
  - (* T_UnitE *)
    subst B1. inversion HS; subst.
    + eapply (cong_conv L _ a_TyUnit r G3 B G1 a); eauto.
      eapply (T_UnitE L); eauto.
    + pose proof (proj1 (typing_ctx _ _ _ _ Ha)) as S1.
      pose proof (proj1 (typing_ctx _ _ _ _ Hb)) as S2.
      eapply T_le; [exact Hb|]. apply zero_le_plus; [|congruence].
      eapply inv_unit; eauto.
  - inversion HS.
  - inversion HS.
  - (* T_letbox *)
    inversion HS; subst.
    + eapply (cong_conv L _ (a_Box q A) r G3 B G1 a); eauto.
      eapply (T_letbox L); eauto.
    + eapply pres_boxbeta; eauto.
  - inversion HS.
  - inversion HS.
  - inversion HS.
  - (* T_case *)
    inversion HS; subst.
    + eapply (cong_conv L _ (a_Sum A1 A2) r G3 B G1 a); eauto.
      eapply (T_case L); eauto.
    + eapply pres_case1; eauto.
    + eapply pres_case2; eauto.
  - inversion HS.
  - inversion HS.
  - (* T_Spread *)
    subst A. inversion HS; subst.
    + eapply (cong_conv L _ (a_Sigma q A1 A2) r G3 B G1 a); eauto.
      eapply (T_Spread L); eauto.
    + eapply pres_spreadbeta; eauto.
Qed.

(* ===================== Progress ===================== *)

Definition fits (v T : tm) : Prop :=
  match v with
  | a_TmUnit => T = a_TyUnit
  | a_Lam _ _ _ => exists q A B, T = a_Pi q A B
  | a_box _ _ => exists q A, T = a_Box q A
  | a_Inj1 _ => exists A1 A2, T = a_Sum A1 A2
  | a_Inj2 _ => exists A1 A2, T = a_Sum A1 A2
  | a_Tensor _ _ => exists q A B, T = a_Sigma q A B
  | _ => T = a_Type
  end.

Lemma head_consistent : forall H T, ty H -> (H = T \/ Beta H T) -> value T -> consistent H T.
Proof.
  intros. destruct H1 as [<- | Hb].
  - destruct H0; constructor.
  - apply Beta_consistent; auto. constructor; auto.
Qed.

Lemma canon : forall D0 G v T, Typing D0 G v T -> value v ->
  forall T', (T = T' \/ Beta T T') -> value T' -> fits v T'.
Proof.
  induction 1; intros Hv T' HT HvT; try (inversion Hv; match goal with H : ty _ |- _ => inversion H end; fail).
  - eauto.
  - assert (consistent a_Type T') by (apply head_consistent; auto; constructor). match goal with Hc : consistent _ _ |- _ => inversion Hc; subst; simpl; eauto end.
  - eauto.
  - assert (consistent a_Type T') by (apply head_consistent; auto; constructor). match goal with Hc : consistent _ _ |- _ => inversion Hc; subst; simpl; eauto end.
  - assert (consistent (a_Pi q A B) T') by (apply head_consistent; auto; constructor).
    match goal with Hc : consistent _ _ |- _ => inversion Hc; subst; simpl; eauto end.
  - eapply IHTyping1; eauto. right. destruct HT as [<- | ?]; auto. eapply B_Trans; eauto.
  - assert (consistent a_TyUnit T') by (apply head_consistent; auto; constructor). match goal with Hc : consistent _ _ |- _ => inversion Hc; subst; simpl; eauto end.
  - assert (consistent a_Type T') by (apply head_consistent; auto; constructor). match goal with Hc : consistent _ _ |- _ => inversion Hc; subst; simpl; eauto end.
  - assert (consistent a_Type T') by (apply head_consistent; auto; constructor). match goal with Hc : consistent _ _ |- _ => inversion Hc; subst; simpl; eauto end.
  - assert (consistent (a_Box q A) T') by (apply head_consistent; auto; constructor).
    match goal with Hc : consistent _ _ |- _ => inversion Hc; subst; simpl; eauto end.
  - assert (consistent a_Type T') by (apply head_consistent; auto; constructor). match goal with Hc : consistent _ _ |- _ => inversion Hc; subst; simpl; eauto end.
  - assert (consistent (a_Sum A1 A2) T') by (apply head_consistent; auto; constructor).
    match goal with Hc : consistent _ _ |- _ => inversion Hc; subst; simpl; eauto end.
  - assert (consistent (a_Sum A1 A2) T') by (apply head_consistent; auto; constructor).
    match goal with Hc : consistent _ _ |- _ => inversion Hc; subst; simpl; eauto end.
  - assert (consistent a_Type T') by (apply head_consistent; auto; constructor). match goal with Hc : consistent _ _ |- _ => inversion Hc; subst; simpl; eauto end.
  - assert (consistent (a_Sigma q A B) T') by (apply head_consistent; auto; constructor).
    match goal with Hc : consistent _ _ |- _ => inversion Hc; subst; simpl; eauto end.
Qed.

Lemma progress_aux : forall D0 G a A, Typing D0 G a A -> Typing D0 G a A -> D0 = nil ->
  value a \/ exists a', Step a a'.
Proof.
  intros D0 G a A H.
  induction H as
  [ D5 G2 a A G1 Ha IHa Hs
  |
  | D5 x A G Fx HA IHA
  | D5 x A G1 a B G2 Fx Ha IHa HA IHA
  | L D5 G1 G2 q A B r HA IHA HB IHB
  | L D5 G1 q A a B G2 Hb IHb HA IHA
  | D5 G1 q G2 a b B A Ha IHa Hb IHb
  | D5 G1 a B A G2 Ha IHa HB IHB Hbeta
  |
  |
  | L D5 G1 G2 a b r B B1 G3 Ha IHa EB1 Hb IHb HB IHB
  | D5 G q A HA IHA
  | D5 q G a A Ha IHa
  | L D5 G1 G2 a b r q A B G3 Ha IHa Hb IHb HB IHB
  | D5 G1 G2 A1 A2 HA1 IHA1 HA2 IHA2
  | D5 G a A1 A2 G1 Ha IHa HA2 IHA2
  | D5 G a A1 A2 G1 Ha IHa HA1 IHA1
  | L D5 q G1 G2 a b1 b2 r A1 A2 B B1 B2 G3 Hq Ha IHa EB1 EB2 Hb1 IHb1 Hb2 IHb2 HB IHB
  | L D5 G1 G2 q A B r HA IHA HB IHB
  | L D5 q G1 G2 a b A B G3 r Ha IHa Hb IHb HB IHB
  | L D5 G1 G2 a b r A B q A1 A2 G3 EA Ha IHa Hb IHb HB IHB ];
  intros H' ED; pose proof (proj1 (typing_lc _ _ _ _ H')) as Lc.
  - (* T_sub *) eapply IHa; eauto.
  - left. repeat constructor.
  - simpl in ED; discriminate.
  - simpl in ED; discriminate.
  - left. apply val_ty. constructor.
  - left. first [apply val_lam | apply val_unit | apply val_box | apply val_inj1 | apply val_inj2 | apply val_tensor].
  - (* T_app *)
    subst D5. destruct (IHa Ha Logic.eq_refl) as [Hv | [a' Hst]].
    + right. pose proof (canon _ _ _ _ Ha Hv (a_Pi q A B) (or_introl Logic.eq_refl) (val_ty _ (ty_Pi _ _ _))) as Hf.
      destruct a; simpl in Hf; repeat match goal with H : exists _, _ |- _ => destruct H end; try discriminate.
      inversion Lc; subst. match goal with H : lc_tm (a_Lam _ _ _) |- _ => inversion H; subst end.
      eexists. apply S_Beta; eauto.
    + right. inversion Lc; subst. eexists. apply S_AppCong; eauto.
  - (* T_conv *) eapply IHa; eauto.
  - left. first [apply val_lam | apply val_unit | apply val_box | apply val_inj1 | apply val_inj2 | apply val_tensor].
  - left. apply val_ty. constructor.
  - (* T_UnitE *)
    subst D5. destruct (IHa Ha Logic.eq_refl) as [Hv | [a' Hst]].
    + right. pose proof (canon _ _ _ _ Ha Hv a_TyUnit (or_introl Logic.eq_refl) (val_ty _ ty_Unit)) as Hf.
      destruct a; simpl in Hf; repeat match goal with H : exists _, _ |- _ => destruct H end; try discriminate.
      inversion Lc; subst. eexists. apply S_UnitBeta; eauto.
    + right. inversion Lc; subst. eexists. apply S_UnitCong; eauto.
  - left. apply val_ty. constructor.
  - left. first [apply val_lam | apply val_unit | apply val_box | apply val_inj1 | apply val_inj2 | apply val_tensor].
  - (* T_letbox *)
    subst D5. destruct (IHa Ha Logic.eq_refl) as [Hv | [a' Hst]].
    + right. pose proof (canon _ _ _ _ Ha Hv (a_Box q A) (or_introl Logic.eq_refl) (val_ty _ (ty_Box _ _))) as Hf.
      destruct a; simpl in Hf; repeat match goal with H : exists _, _ |- _ => destruct H end; try discriminate.
      inversion Lc; subst. match goal with H : lc_tm (a_box _ _) |- _ => inversion H; subst end.
      eexists. apply S_BoxBeta; eauto.
    + right. inversion Lc; subst. eexists. apply S_BoxCong; eauto.
  - left. apply val_ty. constructor.
  - left. first [apply val_lam | apply val_unit | apply val_box | apply val_inj1 | apply val_inj2 | apply val_tensor].
  - left. first [apply val_lam | apply val_unit | apply val_box | apply val_inj1 | apply val_inj2 | apply val_tensor].
  - (* T_case *)
    subst D5. destruct (IHa Ha Logic.eq_refl) as [Hv | [a' Hst]].
    + right. pose proof (canon _ _ _ _ Ha Hv (a_Sum A1 A2) (or_introl Logic.eq_refl) (val_ty _ (ty_Sum _ _))) as Hf.
      destruct a; simpl in Hf; repeat match goal with H : exists _, _ |- _ => destruct H end; try discriminate.
      * inversion Lc; subst. match goal with H : lc_tm (a_Inj1 _) |- _ => inversion H; subst end.
        eexists. apply S_Case1Beta; eauto.
      * inversion Lc; subst. match goal with H : lc_tm (a_Inj2 _) |- _ => inversion H; subst end.
        eexists. apply S_Case2Beta; eauto.
    + right. inversion Lc; subst. eexists. apply S_CaseCong; eauto.
  - left. apply val_ty. constructor.
  - left. first [apply val_lam | apply val_unit | apply val_box | apply val_inj1 | apply val_inj2 | apply val_tensor].
  - (* T_Spread *)
    subst D5 A. destruct (IHa Ha Logic.eq_refl) as [Hv | [a' Hst]].
    + right. pose proof (canon _ _ _ _ Ha Hv (a_Sigma q A1 A2) (or_introl Logic.eq_refl) (val_ty _ (ty_Sigma _ _ _))) as Hf.
      destruct a; simpl in Hf; repeat match goal with H : exists _, _ |- _ => destruct H end; try discriminate.
      inversion Lc; subst. match goal with H : lc_tm (a_Tensor _ _) |- _ => inversion H; subst end.
      eexists. apply S_SpreadBeta; eauto.
    + right. inversion Lc; subst. eexists. apply S_SpreadCong; eauto.
Qed.

Theorem preservation: forall D G a A, Typing D G a A -> forall a', Step a a' -> Typing D G a' A.
Proof. exact preservation_aux. Qed.

Theorem progress : forall a A,
  Typing nil nil a A -> value a \/ exists a', Step a a'.
Proof. intros. eapply progress_aux; eauto. Qed.
