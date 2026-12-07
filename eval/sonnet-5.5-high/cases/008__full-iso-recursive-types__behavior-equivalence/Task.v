Require Import erasure.

Require Import Program.Equality.

Require Import Metalib.Metatheory.

Require Import Lia.

Require Import Relation_Operators.

Require Import Operators_Properties.

Definition terminate (e:exp) : Prop :=
  exists v, value v /\ e ==>* v.

Definition diverge (e:exp) : Prop :=
  ~ (exists v, value v /\ e ==>* v).


(* ===================== closure (degree) predicates ===================== *)

Fixpoint cl_typ (n:nat) (t:typ) : Prop :=
  match t with
  | t_var_b m => m < n
  | t_var_f _ => True
  | t_int => True
  | t_arrow a b => cl_typ n a /\ cl_typ n b
  | t_mu a => cl_typ (S n) a
  end.

Fixpoint cl_castop (n:nat) (c:castop) : Prop :=
  match c with
  | c_var_b m => m < n
  | c_var_f _ => True
  | c_id => True
  | c_unfold a => cl_typ 0 a
  | c_fold a => cl_typ 0 a
  | c_arrow c1 c2 => cl_castop n c1 /\ cl_castop n c2
  | c_seq c1 c2 => cl_castop n c1 /\ cl_castop n c2
  | c_fixc c => cl_castop (S n) c
  end.

Fixpoint cl_exp (n:nat) (e:exp) : Prop :=
  match e with
  | e_var_b m => m < n
  | e_var_f _ => True
  | e_lit _ => True
  | e_abs a b => cl_typ 0 a /\ cl_exp (S n) b
  | e_app e1 e2 => cl_exp n e1 /\ cl_exp n e2
  | e_cast c e => cl_castop 0 c /\ cl_exp n e
  end.

Fixpoint size_typ (t:typ) : nat :=
  match t with
  | t_arrow a b => S (size_typ a + size_typ b)
  | t_mu a => S (size_typ a)
  | _ => 1
  end.

Fixpoint size_castop (c:castop) : nat :=
  match c with
  | c_arrow a b => S (size_castop a + size_castop b)
  | c_seq a b => S (size_castop a + size_castop b)
  | c_fixc a => S (size_castop a)
  | _ => 1
  end.

Fixpoint size_exp (e:exp) : nat :=
  match e with
  | e_abs _ b => S (size_exp b)
  | e_app a b => S (size_exp a + size_exp b)
  | e_cast _ b => S (size_exp b)
  | _ => 1
  end.

Ltac opcase m k :=
  destruct (lt_eq_lt_dec m k) as [[?|?]|?]; simpl; try lia.

(* ---- typ ---- *)
Lemma cl_typ_mono : forall t n m, cl_typ n t -> n <= m -> cl_typ m t.
Proof.
  induction t; simpl; intros; try tauto; try lia.
  - destruct H; split; eauto.
  - eapply IHt; eauto; lia.
Qed.

Lemma cl_typ_open_inv : forall t k n x,
  k <= n -> cl_typ n (open_typ_wrt_typ_rec k (t_var_f x) t) -> cl_typ (S n) t.
Proof.
  induction t; simpl; intros; try tauto.
  - revert H0. opcase n k.
  - destruct H0; split; eauto.
  - eapply IHt; [|eauto]; lia.
Qed.

Lemma cl_typ_open : forall t k u,
  cl_typ (S k) t -> cl_typ 0 u -> cl_typ k (open_typ_wrt_typ_rec k u t).
Proof.
  induction t; simpl; intros; try tauto.
  - revert H. opcase n k. intros. eapply cl_typ_mono; eauto; lia.
  - destruct H; split; eauto.
  - eapply IHt; eauto.
Qed.


Lemma size_open_typ : forall t k x, size_typ (open_typ_wrt_typ_rec k (t_var_f x) t) = size_typ t.
Proof.
  induction t; simpl; intros; try reflexivity.
  - opcase n k.
  - rewrite IHt1, IHt2; auto.
  - rewrite IHt; auto.
Qed.

Lemma lc_cl_typ : forall t, lc_typ t -> cl_typ 0 t.
Proof.
  induction 1; simpl; auto.
  destruct (atom_fresh empty) as [X _].
  eapply cl_typ_open_inv with (x:=X) (k:=0); [lia|]. eauto.
Qed.

Lemma cl_lc_typ : forall n t, size_typ t <= n -> cl_typ 0 t -> lc_typ t.
Proof.
  induction n; intros t Hs Hc.
  - destruct t; simpl in *; lia.
  - destruct t; simpl in *.
    + lia.
    + constructor.
    + constructor.
    + destruct Hc. constructor; eapply IHn; eauto; lia.
    + constructor. intros X. apply IHn.
      * unfold open_typ_wrt_typ. rewrite size_open_typ. lia.
      * apply cl_typ_open; simpl; auto.
Qed.

Lemma lc_typ_open_all : forall A X, lc_typ (open_typ_wrt_typ A (t_var_f X)) ->
  forall u, lc_typ u -> lc_typ (open_typ_wrt_typ A u).
Proof.
  intros. apply lc_cl_typ in H. apply lc_cl_typ in H0.
  eapply cl_lc_typ; [apply le_n|].
  apply cl_typ_open; auto.
  eapply cl_typ_open_inv; [|eauto]. lia.
Qed.
(* ---- castop ---- *)

Lemma cl_castop_mono : forall t n m, cl_castop n t -> n <= m -> cl_castop m t.
Proof.
  induction t; simpl; intros; try tauto; try lia.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
  - eapply IHt; eauto; lia.
Qed.

Lemma cl_castop_open_inv : forall t k n x,
  k <= n -> cl_castop n (open_castop_wrt_castop_rec k (c_var_f x) t) -> cl_castop (S n) t.
Proof.
  induction t; simpl; intros; try tauto.
  - revert H0. opcase n k.
  - destruct H0; split; eauto.
  - destruct H0; split; eauto.
  - eapply IHt; [|eauto]; lia.
Qed.

Lemma cl_castop_open : forall t k u,
  cl_castop (S k) t -> cl_castop 0 u -> cl_castop k (open_castop_wrt_castop_rec k u t).
Proof.
  induction t; simpl; intros; try tauto.
  - revert H. opcase n k. intros. eapply cl_castop_mono; eauto; lia.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
  - eapply IHt; eauto.
Qed.

Lemma size_open_castop : forall t k x, size_castop (open_castop_wrt_castop_rec k (c_var_f x) t) = size_castop t.
Proof.
  induction t; simpl; intros; try reflexivity.
  - opcase n k.
  - rewrite IHt1, IHt2; auto.
  - rewrite IHt1, IHt2; auto.
  - rewrite IHt; auto.
Qed.

Lemma lc_cl_castop : forall t, lc_castop t -> cl_castop 0 t.
Proof.
  induction 1; simpl; auto using lc_cl_typ.
  destruct (atom_fresh empty) as [X _].
  eapply cl_castop_open_inv with (x:=X) (k:=0); [lia|]. eauto.
Qed.

Lemma cl_lc_castop : forall n t, size_castop t <= n -> cl_castop 0 t -> lc_castop t.
Proof.
  induction n; intros t Hs Hc.
  - destruct t; simpl in *; lia.
  - destruct t; simpl in *.
    + lia.
    + constructor.
    + constructor.
    + constructor. eapply cl_lc_typ; [apply le_n|auto].
    + constructor. eapply cl_lc_typ; [apply le_n|auto].
    + destruct Hc. constructor; eapply IHn; eauto; lia.
    + destruct Hc. constructor; eapply IHn; eauto; lia.
    + constructor. intros X. apply IHn.
      * unfold open_castop_wrt_castop. rewrite size_open_castop. lia.
      * apply cl_castop_open; simpl; auto.
Qed.

Lemma lc_castop_open_all : forall A X, lc_castop (open_castop_wrt_castop A (c_var_f X)) ->
  forall u, lc_castop u -> lc_castop (open_castop_wrt_castop A u).
Proof.
  intros. apply lc_cl_castop in H. apply lc_cl_castop in H0.
  eapply cl_lc_castop; [apply le_n|].
  apply cl_castop_open; auto.
  eapply cl_castop_open_inv; [|eauto]. lia.
Qed.

(* ---- exp ---- *)
Lemma cl_exp_mono : forall t n m, cl_exp n t -> n <= m -> cl_exp m t.
Proof.
  induction t; simpl; intros; try tauto; try lia.
  - destruct H; split; [|eapply IHt]; eauto; lia.
  - destruct H; split; eauto.
  - destruct H; split; [auto|eapply IHt; eauto; lia].
Qed.

Lemma cl_exp_open_inv : forall t k n x,
  k <= n -> cl_exp n (open_exp_wrt_exp_rec k (e_var_f x) t) -> cl_exp (S n) t.
Proof.
  induction t; simpl; intros; try tauto.
  - revert H0. opcase n k.
  - destruct H0; split; [auto|eapply IHt; [|eauto]; lia].
  - destruct H0; split; eauto.
  - destruct H0; split; [auto|eapply IHt; [|eauto]; lia].
Qed.

Lemma cl_exp_open : forall t k u,
  cl_exp (S k) t -> cl_exp 0 u -> cl_exp k (open_exp_wrt_exp_rec k u t).
Proof.
  induction t; simpl; intros; try tauto.
  - revert H. opcase n k. intros. eapply cl_exp_mono; eauto; lia.
  - destruct H; split; [auto|eapply IHt; eauto].
  - destruct H; split; eauto.
  - destruct H; split; [auto|eapply IHt; eauto].
Qed.

Lemma size_open_exp : forall t k x, size_exp (open_exp_wrt_exp_rec k (e_var_f x) t) = size_exp t.
Proof.
  induction t; simpl; intros; try reflexivity.
  - opcase n k.
  - rewrite IHt; auto.
  - rewrite IHt1, IHt2; auto.
  - rewrite IHt; auto.
Qed.

Lemma lc_cl_exp : forall t, lc_exp t -> cl_exp 0 t.
Proof.
  induction 1; simpl; auto using lc_cl_typ, lc_cl_castop.
  - split; auto using lc_cl_typ.
    destruct (atom_fresh empty) as [X _].
    eapply cl_exp_open_inv with (x:=X) (k:=0); [lia|]. eauto.
Qed.

Lemma cl_lc_exp : forall n t, size_exp t <= n -> cl_exp 0 t -> lc_exp t.
Proof.
  induction n; intros t Hs Hc.
  - destruct t; simpl in *; lia.
  - destruct t; simpl in *.
    + lia.
    + constructor.
    + constructor.
    + destruct Hc. constructor. 
      * eapply cl_lc_typ; [apply le_n|auto].
      * intros X. apply IHn.
        { unfold open_exp_wrt_exp. rewrite size_open_exp. lia. }
        { apply cl_exp_open; simpl; auto. }
    + destruct Hc. constructor; eapply IHn; eauto; lia.
    + destruct Hc. constructor.
      * eapply cl_lc_castop; [apply le_n|auto].
      * eapply IHn; eauto; lia.
Qed.

Lemma lc_exp_open_all : forall A X, lc_exp (open_exp_wrt_exp A (e_var_f X)) ->
  forall u, lc_exp u -> lc_exp (open_exp_wrt_exp A u).
Proof.
  intros. apply lc_cl_exp in H. apply lc_cl_exp in H0.
  eapply cl_lc_exp; [apply le_n|].
  apply cl_exp_open; auto.
  eapply cl_exp_open_inv; [|eauto]. lia.
Qed.

(* ===================== free variables, substitution, erasure ===================== *)

Fixpoint fv_exp (e:exp) : atoms :=
  match e with
  | e_var_f x => {{x}}
  | e_abs _ b => fv_exp b
  | e_app a b => (fv_exp a) `union` (fv_exp b)
  | e_cast _ b => fv_exp b
  | _ => {}
  end.

Fixpoint fv_castop (c:castop) : atoms :=
  match c with
  | c_var_f x => {{x}}
  | c_arrow a b => (fv_castop a) `union` (fv_castop b)
  | c_seq a b => (fv_castop a) `union` (fv_castop b)
  | c_fixc a => fv_castop a
  | _ => {}
  end.

Fixpoint subst_exp (x:atom) (u:exp) (e:exp) : exp :=
  match e with
  | e_var_f y => if y == x then u else e_var_f y
  | e_abs a b => e_abs a (subst_exp x u b)
  | e_app a b => e_app (subst_exp x u a) (subst_exp x u b)
  | e_cast c b => e_cast c (subst_exp x u b)
  | _ => e
  end.

Fixpoint subst_castop (x:atom) (u:castop) (c:castop) : castop :=
  match c with
  | c_var_f y => if y == x then u else c_var_f y
  | c_arrow a b => c_arrow (subst_castop x u a) (subst_castop x u b)
  | c_seq a b => c_seq (subst_castop x u a) (subst_castop x u b)
  | c_fixc a => c_fixc (subst_castop x u a)
  | _ => c
  end.

Fixpoint erase (e:exp) : exp :=
  match e with
  | e_abs a b => e_abs a (erase b)
  | e_app a b => e_app (erase a) (erase b)
  | e_cast _ b => erase b
  | _ => e
  end.

Ltac destruct_eq_if := match goal with |- context [if ?c then _ else _] => destruct c end.

(* ---- exp ---- *)
Lemma open_exp_cl : forall u k w, cl_exp k u -> open_exp_wrt_exp_rec k w u = u.
Proof.
  induction u; simpl; intros; try reflexivity.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; try lia; reflexivity.
  - destruct H. rewrite IHu; auto.
  - destruct H. rewrite IHu1, IHu2; auto.
  - destruct H. rewrite IHu; auto.
Qed.

Lemma subst_exp_open_rec : forall e x u k w, cl_exp 0 u ->
  subst_exp x u (open_exp_wrt_exp_rec k w e) =
  open_exp_wrt_exp_rec k (subst_exp x u w) (subst_exp x u e).
Proof.
  induction e; simpl; intros; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
  - destruct_eq_if; auto. symmetry. apply open_exp_cl. eapply cl_exp_mono; eauto; lia.
  - rewrite IHe; auto.
  - rewrite IHe1, IHe2; auto.
  - rewrite IHe; auto.
Qed.

Lemma subst_exp_open_var : forall e x y u, y <> x -> cl_exp 0 u ->
  subst_exp x u (open_exp_wrt_exp e (e_var_f y)) =
  open_exp_wrt_exp (subst_exp x u e) (e_var_f y).
Proof.
  intros. unfold open_exp_wrt_exp. rewrite subst_exp_open_rec; auto.
  simpl. destruct_eq_if; [congruence|auto].
Qed.

Lemma subst_exp_intro : forall e x u k, x `notin` fv_exp e ->
  open_exp_wrt_exp_rec k u e = subst_exp x u (open_exp_wrt_exp_rec k (e_var_f x) e).
Proof.
  induction e; simpl; intros; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
    destruct_eq_if; [auto|congruence].
  - destruct_eq_if; [fsetdec|auto].
  - rewrite <- IHe; auto.
  - rewrite <- IHe1, <- IHe2; auto.
  - rewrite <- IHe; auto.
Qed.

Lemma open_exp_inj : forall a b x k, x `notin` fv_exp a -> x `notin` fv_exp b ->
  open_exp_wrt_exp_rec k (e_var_f x) a = open_exp_wrt_exp_rec k (e_var_f x) b -> a = b.
Proof.
  induction a; intros b x k Ha Hb H; destruct b; simpl in H; try discriminate H; try congruence;
    try (repeat match goal with H : context[lt_eq_lt_dec ?m ?k] |- _ => destruct (lt_eq_lt_dec m k) as [[?|?]|?] end;
         try discriminate H; simpl in *;
         try (injection H; intros; subst; try fsetdec; f_equal; lia); try (f_equal; lia)).
  - injection H; intros; subst. f_equal. eapply IHa; eauto.
  - injection H; intros; subst. f_equal; [eapply IHa1|eapply IHa2]; eauto.
  - injection H; intros; subst. f_equal. eapply IHa; eauto.
Qed.

Lemma erase_open_rec : forall e u k,
  erase (open_exp_wrt_exp_rec k u e) = open_exp_wrt_exp_rec k (erase u) (erase e).
Proof.
  induction e; simpl; intros; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
  - rewrite IHe; auto.
  - rewrite IHe1, IHe2; auto.
Qed.

Lemma erase_open : forall e u, erase (open_exp_wrt_exp e u) = open_exp_wrt_exp (erase e) (erase u).
Proof. intros. apply erase_open_rec. Qed.

(* ---- castop ---- *)
Lemma open_castop_cl : forall u k w, cl_castop k u -> open_castop_wrt_castop_rec k w u = u.
Proof.
  induction u; simpl; intros; try reflexivity.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; try lia; reflexivity.
  - destruct H. rewrite IHu1, IHu2; auto.
  - destruct H. rewrite IHu1, IHu2; auto.
  - rewrite IHu; auto.
Qed.

Lemma subst_castop_open_rec : forall e x u k w, cl_castop 0 u ->
  subst_castop x u (open_castop_wrt_castop_rec k w e) =
  open_castop_wrt_castop_rec k (subst_castop x u w) (subst_castop x u e).
Proof.
  induction e; simpl; intros; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
  - destruct_eq_if; auto. symmetry. apply open_castop_cl. eapply cl_castop_mono; eauto; lia.
  - rewrite IHe1, IHe2; auto.
  - rewrite IHe1, IHe2; auto.
  - rewrite IHe; auto.
Qed.

Lemma subst_castop_open_var : forall e x y u, y <> x -> cl_castop 0 u ->
  subst_castop x u (open_castop_wrt_castop e (c_var_f y)) =
  open_castop_wrt_castop (subst_castop x u e) (c_var_f y).
Proof.
  intros. unfold open_castop_wrt_castop. rewrite subst_castop_open_rec; auto.
  simpl. destruct_eq_if; [congruence|auto].
Qed.

Lemma subst_castop_intro : forall e x u k, x `notin` fv_castop e ->
  open_castop_wrt_castop_rec k u e = subst_castop x u (open_castop_wrt_castop_rec k (c_var_f x) e).
Proof.
  induction e; simpl; intros; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
    destruct_eq_if; [auto|congruence].
  - destruct_eq_if; [fsetdec|auto].
  - rewrite <- IHe1, <- IHe2; auto.
  - rewrite <- IHe1, <- IHe2; auto.
  - rewrite <- IHe; auto.
Qed.

(* ===================== erasure direction ===================== *)

Lemma rtc_app_l : forall e1 e1' e2, e1 ==>* e1' -> lc_exp e2 -> e_app e1 e2 ==>* e_app e1' e2.
Proof.
  intros. induction H.
  - apply rt_step. constructor; auto.
  - apply rt_refl.
  - eapply rt_trans; eauto.
Qed.

Lemma rtc_app_r : forall v e2 e2', value v -> e2 ==>* e2' -> e_app v e2 ==>* e_app v e2'.
Proof.
  intros. induction H0.
  - apply rt_step. constructor; auto.
  - apply rt_refl.
  - eapply rt_trans; eauto.
Qed.

Lemma rtc_cast : forall c e e', lc_castop c -> e ==>* e' -> e_cast c e ==>* e_cast c e'.
Proof.
  intros. induction H0.
  - apply rt_step. constructor; auto.
  - apply rt_refl.
  - eapply rt_trans; eauto.
Qed.

Lemma lc_exp_erase : forall e, lc_exp e -> lc_exp (erase e).
Proof.
  induction 1; simpl; try constructor; auto.
  intros x. rewrite <- (erase_open e (e_var_f x)) at 1. simpl in *. apply H1.
Qed.

Lemma value_erase : forall v, value v -> value (erase v).
Proof.
  induction 1; simpl; auto.
  - constructor.
  - constructor; auto. apply (lc_exp_erase _ H0).
Qed.

Lemma erase_step : forall e e', Reduction e e' -> erase e ==>* erase e'.
Proof.
  induction 1; simpl; try apply rt_refl; auto.
  - rewrite erase_open. apply rt_step. constructor; auto.
    + apply (lc_exp_erase _ H0).
    + apply value_erase; auto.
  - apply rtc_app_l; auto. apply lc_exp_erase; auto.
  - apply rtc_app_r; auto. apply value_erase; auto.
Qed.

Lemma erase_steps : forall e e', e ==>* e' -> erase e ==>* erase e'.
Proof.
  intros. induction H.
  - apply erase_step; auto.
  - apply rt_refl.
  - eapply rt_trans; eauto.
Qed.

Lemma erase_elab : forall G e A e', EquiTypingC G e A e' -> erase e' = e.
Proof.
  induction 1; simpl; auto.
  - pick fresh x for (L `union` fv_exp e `union` fv_exp (erase e')).
    assert (Hx : x `notin` L) by fsetdec.
    specialize (H0 x Hx). rewrite erase_open in H0. simpl in H0.
    f_equal. eapply open_exp_inj with (x:=x) (k:=0); [fsetdec|fsetdec|exact H0].
  - rewrite IHEquiTypingC1, IHEquiTypingC2; auto.
Qed.

Lemma behavior_back : forall e t e', EquiTypingC nil e t e' -> terminate e' -> terminate e.
Proof.
  intros e t e' Hty [v [Hv Hs]].
  apply erase_elab in Hty. apply erase_steps in Hs. rewrite Hty in Hs.
  exists (erase v). split; auto. apply value_erase; auto.
Qed.

(* ===================== local closure from typing ===================== *)

Lemma WFT_lc : forall D A, WFT D A -> lc_typ A.
Proof.
  induction 1; try constructor; auto.
  pick fresh X for L. intros Y.
  eapply lc_typ_open_all with (X:=X); [apply H0; fsetdec|constructor].
Qed.

Lemma TypCast_lc : forall D E A B c, TypCast D E A B c -> lc_castop c.
Proof.
  induction 1; try (constructor; auto; fail).
  - constructor. eapply WFT_lc; eauto.
  - constructor. eapply WFT_lc; eauto.
  - constructor. intros cx.
    pick fresh Y for L.
    unfold open_castop_wrt_castop; simpl.
    constructor.
    + eapply lc_castop_open_all with (X:=Y); [apply H0; fsetdec|constructor].
    + eapply lc_castop_open_all with (X:=Y); [apply H2; fsetdec|constructor].
Qed.

Lemma typing_wftm : forall G e A e', EquiTypingC G e A e' -> WFTmE G.
Proof.
  induction 1; auto.
  pick fresh x for L. specialize (H0 x ltac:(fsetdec)). inversion H0; auto.
Qed.

Lemma typing_lc : forall G e A e', EquiTypingC G e A e' -> lc_exp e /\ lc_exp e'.
Proof.
  induction 1.
  - split; constructor.
  - split; constructor.
  - pick fresh x for L.
    assert (Hw : WFTmE ((x, A1) :: G)) by (eapply typing_wftm; apply H; fsetdec).
    inversion Hw; subst.
    assert (Hlc : lc_typ A1) by (eapply WFT_lc; eauto).
    destruct (H0 x ltac:(fsetdec)) as [Ha Hb].
    split; constructor; auto; intros y.
    + eapply lc_exp_open_all with (X:=x); [assumption|constructor].
    + eapply lc_exp_open_all with (X:=x); [assumption|constructor].
  - destruct IHEquiTypingC1, IHEquiTypingC2. split; constructor; auto.
  - destruct IHEquiTypingC. split; auto. constructor; auto. eapply TypCast_lc; eauto.
Qed.

(* ===================== cast typing metatheory ===================== *)
Fixpoint swapE (E:cctx) : cctx :=
  match E with
  | nil => nil
  | (x, (a, b)) :: E' => (x, (b, a)) :: swapE E'
  end.

Lemma swapE_dom : forall E, dom (swapE E) [=] dom E.
Proof.
  induction E as [|[x [a b]] E IH]; simpl; [reflexivity|].
  rewrite IH. reflexivity.
Qed.

Lemma swapE_uniq : forall E, uniq E -> uniq (swapE E).
Proof.
  induction 1; simpl.
  - constructor.
  - destruct a as [a b]. constructor; auto. rewrite swapE_dom; auto.
Qed.

Lemma swapE_binds : forall E x A B, binds x (A, B) E -> binds x (B, A) (swapE E).
Proof.
  unfold binds. induction E as [|[y [a b]] E IH]; simpl; intros; auto.
  destruct H.
  - injection H; intros; subst. left; auto.
  - right. eauto.
Qed.

Lemma rev_cast_open_rec : forall c k x,
  rev_cast (open_castop_wrt_castop_rec k (c_var_f x) c) =
  open_castop_wrt_castop_rec k (c_var_f x) (rev_cast c).
Proof.
  induction c; simpl; intros; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
  - rewrite IHc1, IHc2; auto.
  - rewrite IHc1, IHc2; auto.
  - rewrite IHc; auto.
Qed.

Lemma TypCast_rev : forall D E A B c, TypCast D E A B c ->
  TypCast D (swapE E) B A (rev_cast c).
Proof.
  induction 1; simpl.
  - constructor; auto. apply swapE_uniq; auto.
  - constructor; auto.
  - constructor; auto. apply swapE_uniq; auto.
  - constructor; auto. apply swapE_uniq; auto.
  - eapply TCast_seq; eauto.
  - constructor; auto. apply swapE_uniq; auto. apply swapE_binds; auto.
  - eapply TCast_fix with (L:=L).
    + intros cx Hx. specialize (H0 cx Hx). simpl in H0.
      unfold open_castop_wrt_castop in *. rewrite rev_cast_open_rec in H0. exact H0.
    + intros cx Hx. specialize (H2 cx Hx). simpl in H2.
      unfold open_castop_wrt_castop in *. rewrite rev_cast_open_rec in H2. exact H2.
Qed.

Lemma TypCast_weaken : forall D E A B c, TypCast D E A B c ->
  forall E', uniq E' -> (forall x a, binds x a E -> binds x a E') -> TypCast D E' A B c.
Proof.
  induction 1; intros E' Hu Hb.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - eapply TCast_seq; eauto.
  - constructor; auto. apply Hb. auto.
  - eapply TCast_fix with (L := L `union` dom E').
    + intros cx Hx. apply H0; [fsetdec| |].
      * constructor; auto; fsetdec.
      * intros y a Hy. unfold binds in *. simpl in *. destruct Hy; [left|right]; auto.
    + intros cx Hx. apply H2; [fsetdec| |].
      * constructor; auto; fsetdec.
      * intros y a Hy. unfold binds in *. simpl in *. destruct Hy; [left|right]; auto.
Qed.

Lemma uniq_mid_remove : forall (F E:cctx) x a, uniq (F ++ (x, a) :: E) -> uniq (F ++ E).
Proof. intros. eapply uniq_remove_mid with (F:=(x ~ a)). exact H. Qed.

Lemma TypCast_subst : forall D E0 A B c, TypCast D E0 A B c ->
  forall F E cx a0 b0, E0 = F ++ (cx, (a0, b0)) :: E ->
  forall c0, TypCast D E a0 b0 c0 ->
  TypCast D (F ++ E) A B (subst_castop cx c0 c).
Proof.
  induction 1; intros F E' cx0 a0 b0 Heq c0 Hc0; subst.
  - constructor; auto. eapply uniq_mid_remove; eauto.
  - simpl. constructor; eauto.
  - simpl. constructor; auto. eapply uniq_mid_remove; eauto.
  - simpl. constructor; auto. eapply uniq_mid_remove; eauto.
  - simpl. eapply TCast_seq; eauto.
  - simpl. destruct_eq_if.
    + subst. assert (Hu : uniq (F ++ (cx0, (a0, b0)) :: E')) by auto.
      pose proof (binds_mid_eq _ _ _ _ _ _ H2 Hu) as Heq. injection Heq; intros; subst.
      eapply TypCast_weaken with (E:=E'); [exact Hc0|eapply uniq_mid_remove; exact Hu|].
      intros y a Hy. unfold binds in *. apply in_or_app. right. auto.
    + constructor; auto.
      * eapply uniq_mid_remove; eauto.
      * eapply binds_remove_mid with (y:=cx0) (b:=(a0,b0)); eauto.
  - simpl. eapply TCast_fix with (L := L `union` singleton cx0).
    + intros cy Hy. 
      assert (Hne : cy <> cx0) by fsetdec.
      specialize (H0 cy ltac:(fsetdec) ((cy, (t_arrow A1 B1, t_arrow A2 B2)) :: F) E' cx0 a0 b0 eq_refl c0 Hc0).
      rewrite subst_castop_open_var in H0 by (auto; apply lc_cl_castop; eapply TypCast_lc; eauto).
      exact H0.
    + intros cy Hy.
      assert (Hne : cy <> cx0) by fsetdec.
      specialize (H2 cy ltac:(fsetdec) ((cy, (t_arrow A1 B1, t_arrow A2 B2)) :: F) E' cx0 a0 b0 eq_refl c0 Hc0).
      rewrite subst_castop_open_var in H2 by (auto; apply lc_cl_castop; eapply TypCast_lc; eauto).
      exact H2.
Qed.

(* ===================== term typing metatheory ===================== *)

Lemma WFTmE_uniq : forall G, WFTmE G -> uniq G.
Proof.
  induction 1.
  - constructor.
  - constructor; auto.
Qed.

Lemma WFTmE_remove_mid : forall (F E : ctx) x A, WFTmE (F ++ (x, A) :: E) -> WFTmE (F ++ E).
Proof.
  induction F as [|[y B] F IH]; simpl; intros E x A H.
  - inversion H; auto.
  - inversion H; subst. constructor; [eapply IH; eauto|auto|].
    rewrite dom_app in *. simpl in *. fsetdec.
Qed.

Lemma typing_weaken : forall G e A e', EquiTypingC G e A e' ->
  forall G', WFTmE G' -> (forall y B, binds y B G -> binds y B G') -> EquiTypingC G' e A e'.
Proof.
  induction 1; intros G' Hw Hb.
  - constructor; auto.
  - constructor; auto.
  - eapply ECTyping_abs with (L := L `union` dom G').
    intros x Hx.
    assert (Hw2 : WFTmE ((x, A1) :: G)) by (eapply typing_wftm; apply H; fsetdec).
    inversion Hw2; subst.
    apply H0; [fsetdec| |].
    + constructor; auto; fsetdec.
    + intros y B Hy. unfold binds in *. simpl in *. destruct Hy; [left|right]; auto.
  - econstructor; eauto.
  - econstructor; eauto.
Qed.

Lemma typing_subst : forall G e B e', EquiTypingC G e B e' ->
  forall F x A E, G = F ++ (x, A) :: E -> forall v v', EquiTypingC nil v A v' ->
  EquiTypingC (F ++ E) (subst_exp x v e) B (subst_exp x v' e').
Proof.
  induction 1; intros F x0 A0 E Heq v v' Hv; subst; simpl.
  - constructor. eapply WFTmE_remove_mid; eauto.
  - destruct_eq_if.
    + subst. assert (Hu : uniq (F ++ (x0, A0) :: E)) by (apply WFTmE_uniq; auto).
      pose proof (binds_mid_eq _ _ _ _ _ _ H0 Hu) as Heq. subst.
      eapply typing_weaken; eauto.
      * eapply WFTmE_remove_mid; eauto.
      * intros y B Hy. inversion Hy.
    + constructor.
      * eapply WFTmE_remove_mid; eauto.
      * eapply binds_remove_mid with (y:=x0) (b:=A0); eauto.
  - eapply ECTyping_abs with (L := L `union` singleton x0).
    intros y Hy.
    assert (Hne : y <> x0) by fsetdec.
    pose proof (typing_lc _ _ _ _ Hv) as [Hl1 Hl2].
    apply lc_cl_exp in Hl1. apply lc_cl_exp in Hl2.
    specialize (H0 y ltac:(fsetdec) ((y, A1) :: F) x0 A0 E eq_refl v v' Hv).
    rewrite subst_exp_open_var in H0 by auto.
    rewrite subst_exp_open_var in H0 by auto.
    exact H0.
  - econstructor; eauto.
  - econstructor; eauto.
Qed.

Lemma typing_beta : forall L A b A2 b' v v',
  (forall x, x `notin` L -> EquiTypingC ((x, A) :: nil) (open_exp_wrt_exp b (e_var_f x)) A2
                                        (open_exp_wrt_exp b' (e_var_f x))) ->
  EquiTypingC nil v A v' ->
  EquiTypingC nil (open_exp_wrt_exp b v) A2 (open_exp_wrt_exp b' v').
Proof.
  intros.
  pick fresh x for (L `union` fv_exp b `union` fv_exp b').
  pose proof (typing_subst _ _ _ _ (H x ltac:(fsetdec)) nil x A nil eq_refl _ _ H0) as H1.
  unfold open_exp_wrt_exp in *.
  rewrite <- subst_exp_intro in H1 by fsetdec.
  rewrite <- subst_exp_intro in H1 by fsetdec.
  exact H1.
Qed.

(* ===================== simulation ===================== *)

Lemma typing_nocast : forall G e A e', EquiTypingC G e A e' -> forall c e0, e <> e_cast c e0.
Proof.
  induction 1; intros; try discriminate; auto.
Qed.

Lemma canon_mu : forall e T v, EquiTypingC nil e T v -> value v -> forall A0, T = t_mu A0 ->
  exists v'', v = e_cast (c_fold (t_mu A0)) v'' /\ value v'' /\
    EquiTypingC nil e (open_typ_wrt_typ A0 (t_mu A0)) v''.
Proof.
  intros e T v H Hv A0 HT. subst T.
  inversion H; subst; try discriminate; try (inversion Hv; fail).
  inversion Hv; subst.
  - inversion H1; subst.
    eexists. repeat split; eauto.
  - inversion H1.
Qed.

Lemma cast_value : forall A B c, TypCast nil nil A B c ->
  forall e v, value v -> EquiTypingC nil e A v ->
  exists v', e_cast c v ==>* v' /\ value v' /\ EquiTypingC nil e B v'.
Proof.
  intros A B c H.
  remember (@nil (atom * unit)) as D. remember (@nil (atom * (typ * typ))) as E.
  induction H; intros e0 v Hv Hty; subst.
  - exists v. repeat split; auto. apply rt_step. constructor; auto.
  - assert (Hc : TypCast nil nil (t_arrow A1 B1) (t_arrow A2 B2) (c_arrow c1 c2)) by (constructor; auto).
    exists (e_cast (c_arrow c1 c2) v). repeat split; auto.
    + apply rt_refl.
    + constructor; auto; eapply TypCast_lc; eauto.
    + eapply ECTyping_eq; eauto.
  - destruct (canon_mu _ _ _ Hty Hv A eq_refl) as [v'' [Hv1 [Hv2 Hv3]]]. subst v.
    exists v''. repeat split; auto.
    apply rt_step. constructor; auto. eapply WFT_lc; eauto.
  - exists (e_cast (c_fold (t_mu A)) v). repeat split; auto.
    + apply rt_refl.
    + constructor; auto. eapply WFT_lc; eauto.
    + eapply ECTyping_eq; eauto. constructor; auto.
  - assert (Hl1 : lc_castop c1) by (eapply TypCast_lc; eauto).
    assert (Hl2 : lc_castop c2) by (eapply TypCast_lc; eauto).
    destruct (IHTypCast1 eq_refl eq_refl e0 v Hv Hty) as [v1 [S1 [V1 T1]]].
    destruct (IHTypCast2 eq_refl eq_refl e0 v1 V1 T1) as [v2 [S2 [V2 T2]]].
    exists v2. repeat split; auto.
    eapply rt_trans.
    + apply rt_step. constructor; auto.
    + eapply rt_trans.
      * apply rtc_cast; eauto.
      * auto.
  - inversion H2.
  - assert (Hfix : TypCast nil nil (t_arrow A1 B1) (t_arrow A2 B2) (c_fixc (c_arrow c1 c2)))
      by (eapply TCast_fix; eauto).
    assert (Hlc : lc_castop (c_fixc (c_arrow c1 c2))) by (eapply TypCast_lc; eauto).
    pick fresh cx for (L `union` fv_castop c1 `union` fv_castop c2).
    assert (Ha1 : TypCast nil nil A1 A2 (open_castop_wrt_castop c1 (c_fixc (c_arrow c1 c2)))).
    { pose proof (TypCast_subst _ _ _ _ _ (H cx ltac:(fsetdec)) nil nil cx _ _ eq_refl _ Hfix) as H5.
      unfold open_castop_wrt_castop in *.
      rewrite <- subst_castop_intro in H5 by fsetdec. exact H5. }
    assert (Hb1 : TypCast nil nil B1 B2 (open_castop_wrt_castop c2 (c_fixc (c_arrow c1 c2)))).
    { pose proof (TypCast_subst _ _ _ _ _ (H1 cx ltac:(fsetdec)) nil nil cx _ _ eq_refl _ Hfix) as H5.
      unfold open_castop_wrt_castop in *.
      rewrite <- subst_castop_intro in H5 by fsetdec. exact H5. }
    assert (Hc' : TypCast nil nil (t_arrow A1 B1) (t_arrow A2 B2)
      (c_arrow (open_castop_wrt_castop c1 (c_fixc (c_arrow c1 c2)))
               (open_castop_wrt_castop c2 (c_fixc (c_arrow c1 c2))))) by (constructor; auto).
    exists (e_cast (c_arrow (open_castop_wrt_castop c1 (c_fixc (c_arrow c1 c2)))
                            (open_castop_wrt_castop c2 (c_fixc (c_arrow c1 c2)))) v).
    repeat split; auto.
    + apply rt_step. apply Red_castfix; auto.
    + constructor; auto; eapply TypCast_lc; eauto.
    + eapply ECTyping_eq; eauto.
Qed.

Lemma value_lemma : forall G e A e', EquiTypingC G e A e' -> G = nil -> value e ->
  exists v', e' ==>* v' /\ value v' /\ EquiTypingC nil e A v'.
Proof.
  induction 1; intros HG Hv; subst.
  - exists (e_lit i). repeat split; auto. apply rt_refl. constructor. constructor; auto.
  - inversion H0.
  - assert (Hty : EquiTypingC nil (e_abs A1 e) (t_arrow A1 A2) (e_abs A1 e'))
      by (eapply ECTyping_abs; eauto).
    pose proof (typing_lc _ _ _ _ Hty) as [_ Hlc].
    exists (e_abs A1 e'). repeat split; auto.
    + apply rt_refl.
    + inversion Hlc; subst. constructor; auto.
  - inversion Hv.
  - destruct (IHEquiTypingC eq_refl Hv) as [v'' [S1 [V1 T1]]].
    destruct (cast_value _ _ _ H0 _ _ V1 T1) as [v' [S2 [V2 T2]]].
    exists v'. repeat split; auto.
    eapply rt_trans.
    + apply rtc_cast; eauto. eapply TypCast_lc; eauto.
    + auto.
Qed.

Lemma TypCast_arrow_inv : forall D E T1 T2 c1 c2, TypCast D E T1 T2 (c_arrow c1 c2) ->
  exists A1 B1 A2 B2, T1 = t_arrow A1 B1 /\ T2 = t_arrow A2 B2 /\
    TypCast D E A1 A2 c1 /\ TypCast D E B1 B2 c2.
Proof.
  intros. inversion H; subst. eauto 10.
Qed.

Lemma app_value : forall G e T w1, EquiTypingC G e T w1 -> G = nil ->
  forall A b, e = e_abs A b -> value w1 -> forall A1 A2, T = t_arrow A1 A2 ->
  forall v w2, value w2 -> EquiTypingC nil v A1 w2 ->
  exists w', e_app w1 w2 ==>* w' /\ EquiTypingC nil (open_exp_wrt_exp b v) A2 w'.
Proof.
  induction 1; intros HG A0 b0 He Hv A1' A2' HT v0 w2 Hw2 Hty2; subst; try discriminate.
  - injection He; intros; subst. injection HT; intros; subst.
    assert (Hty : EquiTypingC nil (e_abs A1' b0) (t_arrow A1' A2') (e_abs A1' e'))
      by (eapply ECTyping_abs; eauto).
    pose proof (typing_lc _ _ _ _ Hty) as [_ Hlc].
    inversion Hlc; subst.
    exists (open_exp_wrt_exp e' w2). split.
    + apply rt_step. constructor; auto.
    + eapply typing_beta; eauto.
  - inversion Hv as [ | | AA ee Hl Hve | cc1 cc2 ee Hl1 Hl2 Hve ]; subst.
    + inversion H0; subst; try discriminate HT.
    + destruct (TypCast_arrow_inv _ _ _ _ _ _ H0) as (a1 & b1 & a2 & b2 & E1 & E2 & Tc1 & Tc2).
      inversion E1; inversion E2; subst.
      pose proof (TypCast_rev _ _ _ _ _ Tc1) as Hr. simpl in Hr.
      destruct (cast_value _ _ _ Hr _ _ Hw2 Hty2) as [w3 [S3 [V3 T3]]].
      destruct (IHEquiTypingC eq_refl _ _ eq_refl Hve _ _ eq_refl _ _ V3 T3) as [w' [S4 T4]].
      exists (e_cast cc2 w'). split.
      * eapply rt_trans.
        { apply rt_step. apply Red_cast_arr; auto. }
        eapply rt_trans.
        { apply rtc_cast; auto. apply rtc_app_r; auto. exact S3. }
        apply rtc_cast; auto.
      * eapply ECTyping_eq; eauto.
Qed.

Lemma sim : forall G e A e', EquiTypingC G e A e' -> G = nil ->
  forall e1, Reduction e e1 -> exists e1', e' ==>* e1' /\ EquiTypingC nil e1 A e1'.
Proof.
  induction 1; intros HG ex Hr; subst.
  - inversion Hr.
  - inversion H0.
  - inversion Hr.
  - pose proof (typing_lc _ _ _ _ H) as [_ Hl1].
    pose proof (typing_lc _ _ _ _ H0) as [_ Hl2].
    inversion Hr as [A0 b0 v0 Hla Hlb Hvv | s1x s2x s1y Hl Hs | v1 s2x s2y Hvs1 Hs | cc1 cc2 x1 x2 Hq2 Hq1 Hq3 Hq4 | | | | | ]; subst.
    + (* beta *)
      assert (Hv1 : value (e_abs A0 b0)) by (constructor; auto).
      destruct (value_lemma _ _ _ _ H eq_refl Hv1) as [w1 [S1 [V1 T1]]].
      destruct (value_lemma _ _ _ _ H0 eq_refl Hvv) as [w2 [S2 [V2 T2]]].
      destruct (app_value _ _ _ _ T1 eq_refl _ _ eq_refl V1 _ _ eq_refl _ _ V2 T2) as [w' [S3 T3]].
      exists w'. split; auto.
      eapply rt_trans; [apply rtc_app_l; eauto|].
      eapply rt_trans; [apply rtc_app_r; eauto|].
      exact S3.
    + (* appl *)
      destruct (IHEquiTypingC1 eq_refl _ Hs) as [a1' [S1 T1]].
      exists (e_app a1' e2'). split.
      * apply rtc_app_l; auto.
      * econstructor; eauto.
    + (* appr *)
      destruct (value_lemma _ _ _ _ H eq_refl Hvs1) as [w1 [S1 [V1 T1]]].
      destruct (IHEquiTypingC2 eq_refl _ Hs) as [a2' [S2 T2]].
      exists (e_app w1 a2'). split.
      * eapply rt_trans; [apply rtc_app_l; eauto|].
        apply rtc_app_r; auto.
      * econstructor; eauto.
    + exfalso. eapply typing_nocast; [exact H| reflexivity].
  - destruct (IHEquiTypingC eq_refl _ Hr) as [e1' [S1 T1]].
    exists (e_cast c e1'). split.
    + apply rtc_cast; auto. eapply TypCast_lc; eauto.
    + eapply ECTyping_eq; eauto.
Qed.

Lemma behavior_forward_aux : forall e v, clos_refl_trans_1n exp Reduction e v -> value v ->
  forall A e', EquiTypingC nil e A e' -> terminate e'.
Proof.
  intros e v H. induction H; intros Hv A e' Hty.
  - destruct (value_lemma _ _ _ _ Hty eq_refl Hv) as [v' [S [V _]]].
    exists v'. auto.
  - destruct (sim _ _ _ _ Hty eq_refl _ H) as [e1' [S T]].
    destruct (IHclos_refl_trans_1n Hv _ _ T) as [v' [V S']].
    exists v'. split; auto. eapply rt_trans; eauto.
Qed.

Lemma behavior_forward : forall e t e', EquiTypingC nil e t e' -> terminate e -> terminate e'.
Proof.
  intros e t e' Hty [v [Hv Hs]].
  apply clos_rt_rt1n in Hs.
  eapply behavior_forward_aux; eauto.
Qed.
Theorem behavior_equiv: forall e t e',
  EquiTypingC nil e t e' ->
  (terminate e <-> terminate e') /\
  (diverge e <-> diverge e').
Proof.
  intros e t e' H.
  assert (Hiff : terminate e <-> terminate e')
    by (split; [eapply behavior_forward|eapply behavior_back]; eauto).
  split; [exact Hiff|].
  unfold diverge. change (~ terminate e <-> ~ terminate e'). tauto.
Qed.
