Require Import Metalib.Metatheory.

Require Import Observations Infrastructure target_inf.
Require Import Lia.

(* ===== A1 ===== *)

(** ---------- syntax infrastructure ---------- *)
Fixpoint fv_exp (e : exp) : vars :=
  match e with
  | trm_var_b _ => {}
  | trm_var_f x => {{x}}
  | trm_unit => {}
  | trm_lit _ => {}
  | trm_abs e => fv_exp e
  | trm_app e1 e2 => fv_exp e1 `union` fv_exp e2
  | trm_pair e1 e2 => fv_exp e1 `union` fv_exp e2
  | trm_rcd _ e => fv_exp e
  | trm_proj e _ => fv_exp e
  | trm_capp _ e => fv_exp e
  end.

Fixpoint subst_exp (u : exp) (x : atom) (e : exp) : exp :=
  match e with
  | trm_var_b n => trm_var_b n
  | trm_var_f y => if (y == x) then u else trm_var_f y
  | trm_unit => trm_unit
  | trm_lit k => trm_lit k
  | trm_abs e => trm_abs (subst_exp u x e)
  | trm_app e1 e2 => trm_app (subst_exp u x e1) (subst_exp u x e2)
  | trm_pair e1 e2 => trm_pair (subst_exp u x e1) (subst_exp u x e2)
  | trm_rcd l e => trm_rcd l (subst_exp u x e)
  | trm_proj e l => trm_proj (subst_exp u x e) l
  | trm_capp c e => trm_capp c (subst_exp u x e)
  end.

Fixpoint deg (n : nat) (e : exp) : Prop :=
  match e with
  | trm_var_b i => i < n
  | trm_var_f _ => True
  | trm_unit => True
  | trm_lit _ => True
  | trm_abs e => deg (S n) e
  | trm_app e1 e2 => deg n e1 /\ deg n e2
  | trm_pair e1 e2 => deg n e1 /\ deg n e2
  | trm_rcd _ e => deg n e
  | trm_proj e _ => deg n e
  | trm_capp _ e => deg n e
  end.

Fixpoint size_exp (e : exp) : nat :=
  match e with
  | trm_abs e => S (size_exp e)
  | trm_app e1 e2 => S (size_exp e1 + size_exp e2)
  | trm_pair e1 e2 => S (size_exp e1 + size_exp e2)
  | trm_rcd _ e => S (size_exp e)
  | trm_proj e _ => S (size_exp e)
  | trm_capp _ e => S (size_exp e)
  | _ => 1
  end.

Definition closed (e : exp) : Prop := forall x, x `notin` fv_exp e.

Lemma deg_weak : forall e n, deg n e -> deg (S n) e.
Proof.
  induction e; simpl; intros; try lia; try tauto; eauto.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
Qed.

Lemma deg_weak_le : forall e n m, n <= m -> deg n e -> deg m e.
Proof. intros e n m H; induction H; auto. intros; apply deg_weak; auto. Qed.

Lemma size_open_var : forall e k x, size_exp (open_exp_wrt_exp_rec k (trm_var_f x) e) = size_exp e.
Proof.
  induction e; simpl; intros; auto;
  try (destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto; fail);
  try (rewrite IHe; auto); try (rewrite IHe1, IHe2; auto).
Qed.

Lemma deg_open_inv : forall e k n x, k <= n -> deg n (open_exp_wrt_exp_rec k (trm_var_f x) e) -> deg (S n) e.
Proof.
  induction e; simpl; intros k m y Hk H; try tauto;
  try (destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl in *; lia);
  try (eapply IHe; [|eauto]; lia);
  try (eapply IHe; eauto; fail);
  try (destruct H; split; eauto).
Qed.

Lemma deg_open : forall e k n u, k <= n -> deg (S n) e -> deg n u -> deg n (open_exp_wrt_exp_rec k u e).
Proof.
  induction e; simpl; intros k m u Hk H Hu; try tauto;
  try (destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl in *; first [lia|assumption]; fail);
  try (apply IHe; auto; try lia; apply deg_weak; auto; fail);
  try (eapply IHe; eauto; fail);
  try (destruct H; split; eauto).
Qed.

Lemma lc_deg : forall e, lc_exp e -> deg 0 e.
Proof.
  induction 1; simpl; auto.
  destruct (atom_fresh empty) as [x _].
  eapply deg_open_inv with (k:=0) (x:=x); [lia|]. apply H0.
Qed.

Lemma deg_lc : forall e, deg 0 e -> lc_exp e.
Proof.
  intros e. remember (size_exp e) as s. revert e Heqs.
  induction s using lt_wf_ind; intros e Hs Hd.
  destruct e; simpl in *; try (constructor; fail).
  - lia.
  - constructor. intros x. apply H with (m := size_exp e).
    + simpl in Hs. lia.
    + unfold open_exp_wrt_exp. rewrite size_open_var; auto.
    + unfold open_exp_wrt_exp. apply deg_open; simpl; auto; lia.
  - destruct Hd. constructor; eapply H; eauto; simpl in Hs; lia.
  - destruct Hd. constructor; eapply H; eauto; simpl in Hs; lia.
  - constructor; eapply H; eauto; simpl in Hs; lia.
  - constructor; eapply H; eauto; simpl in Hs; lia.
  - constructor; eapply H; eauto; simpl in Hs; lia.
Qed.

Lemma lc_iff : forall e, lc_exp e <-> deg 0 e.
Proof. split; [apply lc_deg | apply deg_lc]. Qed.

Lemma subst_fresh : forall e u x, x `notin` fv_exp e -> subst_exp u x e = e.
Proof.
  induction e; simpl; intros; auto;
  try (destruct (x == x0); auto; subst; fsetdec; fail); try (rewrite IHe; auto); try (rewrite IHe1, IHe2; auto); try (rewrite <- IHe; auto); try (rewrite <- IHe1, <- IHe2; auto).
Qed.

Lemma deg_subst : forall e u x n, deg n e -> deg n u -> deg n (subst_exp u x e).
Proof.
  induction e; simpl; intros; auto;
  try (destruct (x == x0); simpl; auto; fail);
  try (apply IHe; auto; apply deg_weak; auto; fail);
  try (destruct H; split; auto; fail);
  try (apply IHe; auto; fail).
Qed.

Lemma open_rec_deg : forall e k u, deg k e -> open_exp_wrt_exp_rec k u e = e.
Proof.
  induction e; simpl; intros; auto;
  try (destruct (lt_eq_lt_dec n k) as [[?|?]|?]; auto; lia; fail);
  try (destruct H); try (rewrite IHe; auto); try (rewrite IHe1, IHe2; auto); try (rewrite <- IHe; auto); try (rewrite <- IHe1, <- IHe2; auto).
Qed.

Lemma subst_open_rec : forall e v u x k, deg 0 u ->
  subst_exp u x (open_exp_wrt_exp_rec k v e) = open_exp_wrt_exp_rec k (subst_exp u x v) (subst_exp u x e).
Proof.
  induction e; simpl; intros v u y k Hu; auto;
  try (destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto; fail);
  try (destruct (x == y); simpl; auto; symmetry; apply open_rec_deg; eapply deg_weak_le with (n:=0); [lia|auto]; fail);
  try (rewrite IHe; auto); try (rewrite IHe1, IHe2; auto); try (rewrite <- IHe; auto); try (rewrite <- IHe1, <- IHe2; auto).
Qed.

Lemma subst_intro : forall e u x k, x `notin` fv_exp e ->
  open_exp_wrt_exp_rec k u e = subst_exp u x (open_exp_wrt_exp_rec k (trm_var_f x) e).
Proof.
  induction e; simpl; intros; auto;
  try (destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto;
       destruct (x == x); [auto | congruence]; fail);
  try (destruct (x == x0); auto; subst; fsetdec; fail); try (rewrite IHe; auto); try (rewrite IHe1, IHe2; auto); try (rewrite <- IHe; auto); try (rewrite <- IHe1, <- IHe2; auto).
Qed.

Lemma open_close : forall e n v x, deg n e ->
  open_exp_wrt_exp_rec n v (close_exp_wrt_exp_rec n x e) = subst_exp v x e.
Proof.
  induction e; simpl; intros m v y Hd; auto;
  try (destruct (y == x); destruct (x == y); try congruence;
    [subst; simpl; destruct (lt_eq_lt_dec m m) as [[?|?]|?]; auto; lia | simpl; auto]; fail);
  try (destruct (lt_ge_dec n m); simpl; [destruct (lt_eq_lt_dec n m) as [[?|?]|?]; auto; lia | lia]; fail);
  try (destruct Hd); try (rewrite IHe; auto); try (rewrite IHe1, IHe2; auto); try (rewrite <- IHe; auto); try (rewrite <- IHe1, <- IHe2; auto).
Qed.

Lemma deg_close : forall e n x, deg n e -> deg (S n) (close_exp_wrt_exp_rec n x e).
Proof.
  induction e; simpl; intros m y Hd; auto;
  try (destruct (y == x); simpl; auto; lia; fail);
  try (destruct (lt_ge_dec n m); simpl; lia; fail);
  try (apply IHe; auto; fail);
  try (destruct Hd; split; auto; fail).
Qed.

Lemma close_fresh : forall e n x, x `notin` fv_exp e -> deg n e ->
  close_exp_wrt_exp_rec n x e = e.
Proof.
  induction e; simpl; intros m y Hf Hd; auto;
  try (destruct (y == x); auto; subst; fsetdec; fail);
  try (destruct (lt_ge_dec n m); auto; lia; fail);
  try (destruct Hd); try (rewrite IHe; auto); try (rewrite IHe1, IHe2; auto).
Qed.

Lemma subst_close : forall e n x y u, x <> y -> x `notin` fv_exp u -> deg 0 u ->
  subst_exp u y (close_exp_wrt_exp_rec n x e) = close_exp_wrt_exp_rec n x (subst_exp u y e).
Proof.
  induction e; simpl; intros m a b u Hne Hf Hu; auto;
  try (destruct (lt_ge_dec n m); simpl; auto; fail);
  try (rewrite IHe; auto); try (rewrite IHe1, IHe2; auto).
  destruct (a == x); destruct (x == b); try congruence; simpl;
    repeat (match goal with |- context [if ?c then _ else _] => destruct c end); try congruence; simpl; auto.
  symmetry. apply close_fresh; auto. eapply deg_weak_le with (n:=0); [lia|auto].
Qed.

(* ===== A2 ===== *)

(** ---------- evaluation infrastructure ---------- *)
Lemma star_trans : forall a b c, a ->* b -> b ->* c -> a ->* c.
Proof. intros a b c H; induction H; intros; auto. eapply star_step; eauto. Qed.

Lemma star_one : forall a b, step a b -> a ->* b.
Proof. intros; eapply star_step; eauto. apply star_refl. Qed.

Lemma value_lc : forall v, value v -> lc_exp v.
Proof. induction 1; auto; constructor; auto. Qed.

Lemma star_app1 : forall e1 e1' e2, e1 ->* e1' -> lc_exp e2 -> trm_app e1 e2 ->* trm_app e1' e2.
Proof. intros e1 e1' e2 H; induction H; intros; [apply star_refl | eapply star_step; [apply step_app1; eauto | eauto]]. Qed.

Lemma star_app2 : forall v e2 e2', value v -> e2 ->* e2' -> trm_app v e2 ->* trm_app v e2'.
Proof. intros v e2 e2' Hv H; induction H; intros; [apply star_refl | eapply star_step; [apply step_app2; eauto | eauto]]. Qed.

Lemma star_pair1 : forall e1 e1' e2, e1 ->* e1' -> lc_exp e2 -> trm_pair e1 e2 ->* trm_pair e1' e2.
Proof. intros e1 e1' e2 H; induction H; intros; [apply star_refl | eapply star_step; [apply step_pair1; eauto | eauto]]. Qed.

Lemma star_pair2 : forall v e2 e2', value v -> e2 ->* e2' -> trm_pair v e2 ->* trm_pair v e2'.
Proof. intros v e2 e2' Hv H; induction H; intros; [apply star_refl | eapply star_step; [apply step_pair2; eauto | eauto]]. Qed.

Lemma star_capp : forall c e e', e ->* e' -> trm_capp c e ->* trm_capp c e'.
Proof. intros c e e' H; induction H; intros; [apply star_refl | eapply star_step; [first [apply step_capp | apply step_rcd1 | apply step_rcd2]; eauto | eauto]]. Qed.

Lemma star_rcd : forall l e e', e ->* e' -> trm_rcd l e ->* trm_rcd l e'.
Proof. intros c e e' H; induction H; intros; [apply star_refl | eapply star_step; [first [apply step_capp | apply step_rcd1 | apply step_rcd2]; eauto | eauto]]. Qed.

Lemma star_proj : forall l e e', e ->* e' -> trm_proj e l ->* trm_proj e' l.
Proof. intros c e e' H; induction H; intros; [apply star_refl | eapply star_step; [first [apply step_capp | apply step_rcd1 | apply step_rcd2]; eauto | eauto]]. Qed.

(** two-stage evaluation of binary constructs *)
Lemma star_app : forall e1 e2 v1 v2, e1 ->* v1 -> e2 ->* v2 -> value v1 -> lc_exp e2 ->
  trm_app e1 e2 ->* trm_app v1 v2.
Proof.
  intros. eapply star_trans; [apply star_app1; eauto|]. apply star_app2; auto.
Qed.

Lemma star_pair : forall e1 e2 v1 v2, e1 ->* v1 -> e2 ->* v2 -> value v1 -> lc_exp e2 ->
  trm_pair e1 e2 ->* trm_pair v1 v2.
Proof.
  intros. eapply star_trans; [apply star_pair1; eauto|]. apply star_pair2; auto.
Qed.

(** ---------- multi-substitution ---------- *)
Definition subst_list := list (atom * exp).

Fixpoint msubst (g : subst_list) (e : exp) : exp :=
  match g with
  | nil => e
  | (x, v) :: g' => subst_exp v x (msubst g' e)
  end.

Definition gok (g : subst_list) : Prop :=
  Forall (fun p => closed (snd p) /\ deg 0 (snd p)) g.

Lemma msubst_abs : forall g e, msubst g (trm_abs e) = trm_abs (msubst g e).
Proof. induction g as [|[x v] g IH]; simpl; intros; auto. rewrite IH; auto. Qed.
Lemma msubst_app : forall g e1 e2, msubst g (trm_app e1 e2) = trm_app (msubst g e1) (msubst g e2).
Proof. induction g as [|[x v] g IH]; simpl; intros; auto. rewrite IH; auto. Qed.
Lemma msubst_pair : forall g e1 e2, msubst g (trm_pair e1 e2) = trm_pair (msubst g e1) (msubst g e2).
Proof. induction g as [|[x v] g IH]; simpl; intros; auto. rewrite IH; auto. Qed.
Lemma msubst_rcd : forall g l e, msubst g (trm_rcd l e) = trm_rcd l (msubst g e).
Proof. induction g as [|[x v] g IH]; simpl; intros; auto. rewrite IH; auto. Qed.
Lemma msubst_proj : forall g l e, msubst g (trm_proj e l) = trm_proj (msubst g e) l.
Proof. induction g as [|[x v] g IH]; simpl; intros; auto. rewrite IH; auto. Qed.
Lemma msubst_capp : forall g c e, msubst g (trm_capp c e) = trm_capp c (msubst g e).
Proof. induction g as [|[x v] g IH]; simpl; intros; auto. rewrite IH; auto. Qed.
Lemma msubst_unit : forall g, msubst g trm_unit = trm_unit.
Proof. induction g as [|[x v] g IH]; simpl; intros; auto. rewrite IH; auto. Qed.
Lemma msubst_lit : forall g k, msubst g (trm_lit k) = trm_lit k.
Proof. induction g as [|[x v] g IH]; simpl; intros; auto. rewrite IH; auto. Qed.

Lemma msubst_deg : forall g e n, gok g -> deg n e -> deg n (msubst g e).
Proof.
  induction g as [|[x v] g IH]; simpl; intros e n Hg Hd; auto.
  inversion Hg; subst. simpl in *. destruct H1.
  eapply deg_subst; [eapply IH; eauto | eapply deg_weak_le with (n:=0); eauto; lia].
Qed.

Lemma fv_subst_closed : forall e u x, closed u -> fv_exp (subst_exp u x e) [<=] fv_exp e.
Proof.
  induction e; simpl; intros u y Hc; try fsetdec;
  try (destruct (x == y); simpl; [intros z Hz; exfalso; apply (Hc z); exact Hz | fsetdec]);
  try (apply IHe; auto; fail);
  try (pose proof (IHe1 u y Hc); pose proof (IHe2 u y Hc); fsetdec).
Qed.

Lemma msubst_fv : forall g e, gok g -> fv_exp (msubst g e) [<=] fv_exp e.
Proof.
  induction g as [|[x v] g IH]; simpl; intros e Hg; try fsetdec.
  inversion Hg; subst. simpl in *. destruct H1.
  specialize (IH e H2). pose proof (fv_subst_closed (msubst g e) v x H). fsetdec.
Qed.

Lemma msubst_closed : forall g e, gok g -> closed e -> closed (msubst g e).
Proof.
  intros. unfold closed in *. intros z Hz. apply (msubst_fv g e H z) in Hz. apply (H0 z); auto.
Qed.

Lemma msubst_notin_var : forall g x, x `notin` dom g -> msubst g (trm_var_f x) = trm_var_f x.
Proof.
  induction g as [|[y v] g IH]; simpl; intros; auto.
  rewrite IH; [|fsetdec]. simpl. destruct (x == y); [fsetdec | auto].
Qed.

Lemma msubst_open_var : forall g e k y, gok g -> y `notin` dom g ->
  msubst g (open_exp_wrt_exp_rec k (trm_var_f y) e) = open_exp_wrt_exp_rec k (trm_var_f y) (msubst g e).
Proof.
  induction g as [|[x v] g IH]; simpl; intros e k y Hg Hy; auto.
  inversion Hg; subst. simpl in *. destruct H1.
  rewrite IH; auto. rewrite subst_open_rec; auto.
  simpl. destruct (y == x); [fsetdec | auto].
Qed.

Lemma msubst_close : forall g e n x, gok g -> x `notin` dom g ->
  msubst g (close_exp_wrt_exp_rec n x e) = close_exp_wrt_exp_rec n x (msubst g e).
Proof.
  induction g as [|[y v] g IH]; simpl; intros e n x Hg Hx; auto.
  inversion Hg; subst. simpl in *. destruct H1.
  rewrite IH; auto. apply subst_close; auto; try fsetdec.
Qed.

(** ---------- determinism of evaluation ---------- *)
Lemma value_no_step : forall v, value v -> forall e, ~ step v e.
Proof.
  induction 1; intros e0 Hs; inversion Hs; subst;
  try (eapply IHvalue; eauto; fail);
  try (eapply IHvalue1; eauto; fail);
  try (eapply IHvalue2; eauto; fail).
Qed.

Lemma step_det : forall e e1, step e e1 -> forall e2, step e e2 -> e1 = e2.
Proof.
  intros a b H; induction H; intros z H2; inversion H2; subst;
  try reflexivity;
  try (exfalso; match goal with Hs : step ?x _ |- _ =>
         eapply (value_no_step x); [solve [repeat (first [assumption | constructor])] | exact Hs] end; fail);
  try (f_equal; eauto; fail).
Qed.

Lemma star_value : forall v, value v -> forall e, v ->* e -> e = v.
Proof.
  intros v Hv e H. inversion H; subst; auto. exfalso. eapply value_no_step; eauto.
Qed.

Lemma eval_det : forall e v1 v2, e ->* v1 -> e ->* v2 -> value v1 -> value v2 -> v1 = v2.
Proof.
  intros e v1 v2 H; induction H; intros H2 Hv1 Hv2.
  - symmetry. apply star_value; auto.
  - inversion H2; subst.
    + exfalso. eapply value_no_step; eauto.
    + assert (b0 = b) by (eapply step_det; eauto). subst. eauto.
Qed.

(* ===== A3 ===== *)

(** ---------- logical relations ---------- *)
Fixpoint Uv (A : styp) (v : exp) : Prop :=
  match A with
  | styp_top => v = trm_unit
  | styp_nat => exists k, v = trm_lit k
  | styp_and A1 A2 => exists v1 v2, v = trm_pair v1 v2 /\ Uv A1 v1 /\ Uv A2 v2
  | styp_arrow A1 A2 => value v /\ closed v /\
      (forall x, Uv A1 x -> exists v', trm_app v x ->* v' /\ Uv A2 v')
  | styp_rcd l A' => exists v', v = trm_rcd l v' /\ Uv A' v'
  end.

Definition dflt (A B : styp) (v w : exp) : Prop := Uv A v /\ Uv B w.

Fixpoint VR (A : styp) : styp -> exp -> exp -> Prop :=
  match A with
  | styp_and A1 A2 => fun B v w => exists v1 v2, v = trm_pair v1 v2 /\ VR A1 B v1 w /\ VR A2 B v2 w
  | _ => fix G (B : styp) (v w : exp) {struct B} : Prop :=
      match B with
      | styp_and B1 B2 => exists w1 w2, w = trm_pair w1 w2 /\ G B1 v w1 /\ G B2 v w2
      | _ => match A, B with
          | styp_nat, styp_nat => exists k, v = trm_lit k /\ w = trm_lit k
          | styp_arrow A1 A2, styp_arrow B1 B2 =>
              Uv A v /\ Uv B w /\ forall x y, VR A1 B1 x y ->
                exists v' w', trm_app v x ->* v' /\ trm_app w y ->* w' /\ VR A2 B2 v' w'
          | styp_rcd l A', styp_rcd l' B' =>
              if Nat.eq_dec l l' then exists v' w', v = trm_rcd l v' /\ w = trm_rcd l w' /\ VR A' B' v' w'
              else dflt A B v w
          | _, _ => dflt A B v w
          end
      end
  end.

Lemma VR_and_l : forall A1 A2 B v w, VR (styp_and A1 A2) B v w <->
  exists v1 v2, v = trm_pair v1 v2 /\ VR A1 B v1 w /\ VR A2 B v2 w.
Proof. intros; reflexivity. Qed.

Definition notand (A : styp) : Prop := match A with styp_and _ _ => False | _ => True end.

Lemma VR_and_r0 : forall A B1 B2 v w, notand A -> VR A (styp_and B1 B2) v w <->
  exists w1 w2, w = trm_pair w1 w2 /\ VR A B1 v w1 /\ VR A B2 v w2.
Proof. intros A B1 B2 v w H; destruct A; try (simpl in H; contradiction); reflexivity. Qed.

Lemma VR_and_r : forall A B1 B2 v w, VR A (styp_and B1 B2) v w <->
  exists w1 w2, w = trm_pair w1 w2 /\ VR A B1 v w1 /\ VR A B2 v w2.
Proof.
  induction A; intros B1 B2 v w; try (apply VR_and_r0; exact I).
  rewrite VR_and_l. split.
  - intros (v1 & v2 & -> & H1 & H2).
    apply IHA1 in H1. apply IHA2 in H2.
    destruct H1 as (w1 & w2 & -> & H1 & H1'). destruct H2 as (w1' & w2' & Heq & H2 & H2').
    injection Heq as <- <-. exists w1, w2. split; auto. split; rewrite VR_and_l; eauto.
  - intros (w1 & w2 & -> & H1 & H2).
    rewrite VR_and_l in H1, H2.
    destruct H1 as (v1 & v2 & -> & H1 & H1'). destruct H2 as (v1' & v2' & Heq & H2 & H2').
    injection Heq as <- <-. exists v1, v2. split; auto. split; [rewrite IHA1 | rewrite IHA2]; eauto 10.
Qed.

Fixpoint size_styp (A : styp) : nat :=
  match A with
  | styp_and A B => S (size_styp A + size_styp B)
  | styp_arrow A B => S (size_styp A + size_styp B)
  | styp_rcd _ A => S (size_styp A)
  | _ => 1
  end.

Lemma size_pos : forall A, 1 <= size_styp A.
Proof. destruct A; simpl; lia. Qed.

Lemma Uv_value : forall A v, Uv A v -> value v /\ closed v.
Proof.
  induction A; simpl; intros v H.
  - subst. split; [constructor | intros x; simpl; fsetdec].
  - destruct H as [k ->]. split; [constructor | intros x; simpl; fsetdec].
  - destruct H as (v1 & v2 & -> & H1 & H2).
    destruct (IHA1 _ H1) as [Hv1 Hc1], (IHA2 _ H2) as [Hv2 Hc2]. split; [apply value_pair; auto | intros x; simpl; unfold closed in *; specialize (Hc1 x); specialize (Hc2 x); fsetdec].
  - destruct H as (H1 & H2 & _). auto.
  - destruct H as (v' & -> & H). destruct (IHA _ H). split; [apply value_rcd; auto | intros x; simpl; unfold closed in *; auto].
Qed.

Lemma VR_Uv_n : forall n A B v w, size_styp A + size_styp B <= n -> VR A B v w -> Uv A v /\ Uv B w.
Proof.
  induction n; intros A B v w Hs H.
  - pose proof (size_pos A). lia.
  - destruct B as [|?|B1 B2|B1 B2|l' B'] eqn:EB.
    3: { rewrite VR_and_r in H; destruct H as (w1 & w2 & -> & H1 & H2).
         eapply IHn in H1; [|simpl in Hs |- *; lia].
         eapply IHn in H2; [|simpl in Hs |- *; lia].
         destruct H1 as [Ha Hb]; destruct H2 as [_ Hc].
         split; [exact Ha | exists w1, w2; auto]. }
    all: destruct A as [|?|A1 A2|A1 A2|l A'] eqn:EA;
         try (rewrite VR_and_l in H; destruct H as (v1 & v2 & -> & H1 & H2);
              eapply IHn in H1; [|simpl in Hs |- *; lia];
              eapply IHn in H2; [|simpl in Hs |- *; lia];
              destruct H1 as [Ha Hb]; destruct H2 as [Hc _];
              split; [exists v1, v2; auto | exact Hb]; fail).
    all: try (exact H).
    + simpl in H. destruct H as (k & -> & ->). split; exists k; auto.
    + simpl in H. destruct H as (Ha & Hb & _). auto.
    + simpl in H. destruct (Nat.eq_dec l l').
      * subst. destruct H as (v' & w' & -> & -> & H').
        eapply IHn in H'; [|simpl in Hs |- *; lia]. destruct H' as [Ha Hb].
        split; [exists v' | exists w']; auto.
      * exact H.
Qed.

Lemma VR_Uv : forall A B v w, VR A B v w -> Uv A v /\ Uv B w.
Proof. intros; eapply VR_Uv_n; eauto. Qed.

Lemma VR_rcd_eq : forall l A B v w, VR (styp_rcd l A) (styp_rcd l B) v w <->
  exists v' w', v = trm_rcd l v' /\ w = trm_rcd l w' /\ VR A B v' w'.
Proof. intros. simpl. destruct (Nat.eq_dec l l); [reflexivity | congruence]. Qed.

Lemma VR_rcd_neq : forall l l' A B v w, l <> l' -> VR (styp_rcd l A) (styp_rcd l' B) v w <->
  (Uv (styp_rcd l A) v /\ Uv (styp_rcd l' B) w).
Proof. intros. simpl. destruct (Nat.eq_dec l l'); [congruence | reflexivity]. Qed.

Lemma VR_sym_n : forall n A B v w, size_styp A + size_styp B <= n -> VR A B v w -> VR B A w v.
Proof.
  induction n; intros A B v w Hs H.
  - pose proof (size_pos A). lia.
  - destruct B as [|?|B1 B2|B1 B2|l' B'] eqn:EB.
    3: { rewrite VR_and_r in H; destruct H as (w1 & w2 & -> & H1 & H2).
         rewrite VR_and_l. exists w1, w2. split; [auto|].
         split; eapply IHn; try eassumption; simpl in Hs |- *; lia. }
    all: destruct A as [|?|A1 A2|A1 A2|l A'] eqn:EA;
         try (rewrite VR_and_l in H; destruct H as (v1 & v2 & -> & H1 & H2);
              rewrite VR_and_r; exists v1, v2; split; [auto|];
              split; eapply IHn; try eassumption; simpl in Hs |- *; lia; fail).
    all: try (destruct H as [H1 H2]; exact (conj H2 H1)).
    + simpl in H. destruct H as (k & -> & ->). simpl. exists k; auto.
    + simpl in H. destruct H as (Ha & Hb & Hc). simpl. split; [exact Hb | split; [exact Ha|]].
      intros x y Hxy.
      destruct (Hc y x) as (v' & w' & E1 & E2 & Hr);
        [eapply IHn; try eassumption; simpl in Hs |- *; lia|].
      exists w', v'. split; [exact E2 | split; [exact E1 |]].
      eapply IHn; try eassumption; simpl in Hs |- *; lia.
    + simpl in H. destruct (Nat.eq_dec l l').
      * subst. destruct H as (v' & w' & -> & -> & H').
        rewrite VR_rcd_eq. exists w', v'. repeat split; auto. eapply IHn; try eassumption; simpl in Hs |- *; lia.
      * rewrite VR_rcd_neq; [|congruence]. destruct H as [H1 H2]. exact (conj H2 H1).
Qed.

Lemma VR_sym : forall A B v w, VR A B v w -> VR B A w v.
Proof. intros; eapply VR_sym_n; eauto. Qed.

Lemma VR_top_l : forall B w, Uv B w -> VR styp_top B trm_unit w.
Proof.
  induction B; intros w H.
  - exact (conj eq_refl H).
  - exact (conj eq_refl H).
  - rewrite VR_and_r. destruct H as (w1 & w2 & -> & H1 & H2). exists w1, w2. auto.
  - exact (conj eq_refl H).
  - exact (conj eq_refl H).
Qed.

Lemma VR_top_r : forall A v, Uv A v -> VR A styp_top v trm_unit.
Proof. intros. apply VR_sym. apply VR_top_l; auto. Qed.

(** lifting from non-conjunctive B *)
Lemma VR_lift : forall A v A' v',
  (forall B w, notand B -> VR A B v w -> VR A' B v' w) ->
  forall B w, VR A B v w -> VR A' B v' w.
Proof.
  intros A v A' v' H B. induction B; intros w Hw; try (apply H; [exact I | exact Hw]).
  rewrite VR_and_r in Hw. destruct Hw as (w1 & w2 & -> & H1 & H2).
  rewrite VR_and_r. exists w1, w2. auto.
Qed.

Lemma VR_arr : forall A1 A2 B1 B2 v w, VR (styp_arrow A1 A2) (styp_arrow B1 B2) v w <->
  (Uv (styp_arrow A1 A2) v /\ Uv (styp_arrow B1 B2) w /\ forall x y, VR A1 B1 x y ->
     exists v' w', trm_app v x ->* v' /\ trm_app w y ->* w' /\ VR A2 B2 v' w').
Proof. intros; reflexivity. Qed.

Lemma VR_nat : forall v w, VR styp_nat styp_nat v w <-> exists k, v = trm_lit k /\ w = trm_lit k.
Proof. intros; reflexivity. Qed.

Lemma VR_dflt : forall A B v w, notand A -> notand B -> (forall A1 A2 B1 B2, A = styp_arrow A1 A2 -> B = styp_arrow B1 B2 -> False) ->
  (forall l A' l' B', A = styp_rcd l A' -> B = styp_rcd l' B' -> l = l' -> False) ->
  (A = styp_nat -> B = styp_nat -> False) ->
  Uv A v -> Uv B w -> VR A B v w.
Proof.
  intros A B v w HA HB H1 H2 H3 Hv Hw.
  destruct A; destruct B; try contradiction; try exact (conj Hv Hw).
  - exfalso; apply H3; auto.
  - exfalso; eapply H1; eauto.
  - simpl. destruct (Nat.eq_dec l l0); [exfalso; eapply H2; eauto | exact (conj Hv Hw)].
Qed.

(* ===== A4 ===== *)

Lemma closed_capp : forall c v, closed v -> closed (trm_capp c v).
Proof. unfold closed; intros; simpl; auto. Qed.
Lemma closed_rcd : forall l v, closed v -> closed (trm_rcd l v).
Proof. unfold closed; intros; simpl; auto. Qed.
Lemma closed_unit : closed trm_unit.
Proof. unfold closed; intros; simpl; fsetdec. Qed.
Lemma closed_pair : forall v1 v2, closed v1 -> closed v2 -> closed (trm_pair v1 v2).
Proof. unfold closed; intros; simpl. specialize (H x); specialize (H0 x); fsetdec. Qed.
Lemma closed_lit : forall k, closed (trm_lit k).
Proof. unfold closed; intros; simpl; fsetdec. Qed.

Lemma Uv_top_unit : Uv styp_top trm_unit.
Proof. reflexivity. Qed.

Lemma Uv_rcd : forall l A v, Uv A v -> Uv (styp_rcd l A) (trm_rcd l v).
Proof. intros; exists v; auto. Qed.
Lemma Uv_pair : forall A B v w, Uv A v -> Uv B w -> Uv (styp_and A B) (trm_pair v w).
Proof. intros; exists v, w; auto. Qed.

Lemma Uv_topArr : Uv (styp_arrow styp_top styp_top) (trm_capp co_topArr trm_unit).
Proof.
  simpl. split; [apply value_topArr; constructor | split; [apply closed_capp, closed_unit |]].
  intros x ->. exists trm_unit. split; [apply star_one; apply step_topArr | reflexivity].
Qed.

Lemma eval_arr : forall c1 c2 v x x' v1 v3, value v -> value x ->
  trm_capp c1 x ->* x' -> trm_app v x' ->* v1 -> trm_capp c2 v1 ->* v3 ->
  trm_app (trm_capp (co_arr c1 c2) v) x ->* v3.
Proof.
  intros. eapply star_step; [apply step_arr; auto|].
  eapply star_trans; [apply star_capp; apply star_app2; eauto |].
  eapply star_trans; [apply star_capp; eauto | auto].
Qed.

Lemma eval_dist : forall f g x f' g', value f -> value g -> value x ->
  trm_app f x ->* f' -> trm_app g x ->* g' -> value f' ->
  trm_app (trm_capp co_distArr (trm_pair f g)) x ->* trm_pair f' g'.
Proof.
  intros. eapply star_step; [apply step_distArr; auto|].
  apply star_pair; auto. constructor; apply value_lc; auto.
Qed.

Ltac dflt_leaf H Hu := exact (conj Hu (proj2 (VR_Uv _ _ _ _ H))).

Lemma Mono : forall A A' c, sub A A' c -> forall v, Uv A v ->
  exists v', trm_capp c v ->* v' /\ Uv A' v' /\ (forall B w, VR A B v w -> VR A' B v' w).
Proof.
  induction 1; intros v Hv.
  - exists v. destruct (Uv_value _ _ Hv) as [Hval Hcl].
    split; [apply star_one; apply step_id; auto | split; auto].
  - destruct (Uv_value _ _ Hv) as [Hval Hcl].
    destruct (IHsub2 v Hv) as (v2 & E2 & U2 & R2).
    destruct (IHsub1 v2 U2) as (v3 & E3 & U3 & R3).
    exists v3. refine (conj _ (conj U3 (fun B w HH => R3 B w (R2 B w HH)))).
    eapply star_trans; [apply star_one; apply step_trans; auto|].
    eapply star_trans; [apply star_capp; exact E2 | exact E3].
  - destruct (Uv_value _ _ Hv) as [Hval Hcl].
    exists trm_unit. split; [apply star_one; apply step_top; auto | split; [reflexivity|]].
    intros B w HH. apply VR_top_l. apply (proj2 (VR_Uv _ _ _ _ HH)).
  - simpl in Hv. subst. exists (trm_capp co_topArr trm_unit).
    split; [apply star_refl | split; [apply Uv_topArr |]].
    apply VR_lift. intros B w HB HH. destruct B as [|?|B1 B2|B1 B2|l' B']; simpl in HB; try contradiction.
    + dflt_leaf HH Uv_topArr.
    + dflt_leaf HH Uv_topArr.
    + pose proof (proj2 (VR_Uv _ _ _ _ HH)) as Hw.
      apply VR_arr. split; [exact Uv_topArr | split; [exact Hw|]].
      intros x y Hxy. destruct (VR_Uv _ _ _ _ Hxy) as [Hx Hy]. simpl in Hx. subst x.
      destruct Hw as (Hwv & Hwc & Hwa). destruct (Hwa y Hy) as (w' & Ew & Uw').
      exists trm_unit, w'. split; [apply star_one; apply step_topArr | split; [exact Ew |]].
      apply VR_top_l. auto.
    + dflt_leaf HH Uv_topArr.
  - simpl in Hv. subst. exists (trm_rcd l trm_unit).
    split; [apply star_one; apply step_topRcd | split; [apply Uv_rcd; reflexivity |]].
    apply VR_lift. intros B w HB HH. destruct B as [|?|B1 B2|B1 B2|l' B']; simpl in HB; try contradiction.
    + dflt_leaf HH (Uv_rcd l styp_top trm_unit eq_refl).
    + dflt_leaf HH (Uv_rcd l styp_top trm_unit eq_refl).
    + dflt_leaf HH (Uv_rcd l styp_top trm_unit eq_refl).
    + destruct (Nat.eq_dec l l').
      * subst. pose proof (proj2 (VR_Uv _ _ _ _ HH)) as Hw. destruct Hw as (w' & -> & Hw').
        apply VR_rcd_eq. exists trm_unit, w'. repeat split; auto. apply VR_top_l; auto.
      * rewrite VR_rcd_neq; [|auto]. dflt_leaf HH (Uv_rcd l styp_top trm_unit eq_refl).
  - destruct (Uv_value _ _ Hv) as [Hval Hcl]. destruct Hv as (_ & _ & Hap).
    assert (Hu : Uv (styp_arrow B1 B2) (trm_capp (co_arr c1 c2) v)).
    { split; [apply value_cabs; auto | split; [apply closed_capp; auto |]].
      intros x Hx. destruct (Uv_value _ _ Hx) as [Hxv _].
      destruct (IHsub1 x Hx) as (x' & Ex & Ux' & Rx).
      destruct (Hap x' Ux') as (v1 & Ev1 & Uv1).
      destruct (IHsub2 v1 Uv1) as (v3 & E3 & U3 & R3).
      exists v3. split; [|auto]. eapply eval_arr; eauto. }
    exists (trm_capp (co_arr c1 c2) v). split; [apply star_refl | split; [exact Hu|]].
    apply VR_lift. intros B w HB HH. destruct B as [|?|B1' B2'|D1 D2|l' B']; simpl in HB; try contradiction;
      try (dflt_leaf HH Hu).
    apply VR_arr. destruct (proj1 (VR_arr _ _ _ _ _ _) HH) as (_ & Hw & Hf).
    split; [exact Hu | split; [exact Hw|]].
    intros x y Hxy. destruct (VR_Uv _ _ _ _ Hxy) as [Ux Uy]. destruct (Uv_value _ _ Ux) as [Hxv _].
    destruct (IHsub1 x Ux) as (x' & Ex & Ux' & Rx).
    destruct (Hf x' y (Rx _ _ Hxy)) as (v1 & w1 & Ev1 & Ew1 & Rv1).
    destruct (IHsub2 v1 (proj1 (VR_Uv _ _ _ _ Rv1))) as (v3 & E3 & U3 & R3).
    exists v3, w1. split; [eapply eval_arr; eauto | split; [exact Ew1 | apply R3; exact Rv1]].
  - destruct (Uv_value _ _ Hv) as [Hval Hcl].
    destruct (IHsub1 v Hv) as (v2 & E2 & U2 & R2).
    destruct (IHsub2 v Hv) as (v3 & E3 & U3 & R3).
    exists (trm_pair v2 v3).
    refine (conj _ (conj (Uv_pair _ _ _ _ U2 U3) _)).
    + eapply star_step; [apply step_pair; auto|].
      apply star_pair; auto. apply (proj1 (Uv_value _ _ U2)).
      constructor. apply value_lc; auto.
    + intros B w HH. rewrite VR_and_l. exists v2, v3. split; [reflexivity|]. split; [apply R2 | apply R3]; auto.
  - destruct Hv as (v1 & v2 & -> & U1 & U2).
    destruct (Uv_value _ _ U1) as [V1 _]. destruct (Uv_value _ _ U2) as [V2 _].
    exists v1. refine (conj _ (conj U1 _)).
    + apply star_one. apply step_projl; auto.
    + intros B w HH. rewrite VR_and_l in HH. destruct HH as (a & b & Heq & H1 & H2).
      injection Heq as <- <-. auto.
  - destruct Hv as (v1 & v2 & -> & U1 & U2).
    destruct (Uv_value _ _ U1) as [V1 _]. destruct (Uv_value _ _ U2) as [V2 _].
    exists v2. refine (conj _ (conj U2 _)).
    + apply star_one. apply step_projr; auto.
    + intros B w HH. rewrite VR_and_l in HH. destruct HH as (a & b & Heq & H1 & H2).
      injection Heq as <- <-. auto.
  - destruct Hv as (f & g & -> & Uf & Ug).
    destruct (Uv_value _ _ Uf) as [Vf Cf]. destruct (Uv_value _ _ Ug) as [Vg Cg].
    destruct Uf as (_ & _ & Haf). destruct Ug as (_ & _ & Hag).
    assert (Uf : Uv (styp_arrow A1 A2) f) by (split; [auto | split; auto]).
    assert (Ug : Uv (styp_arrow A1 A3) g) by (split; [auto | split; auto]).
    assert (Hu : Uv (styp_arrow A1 (styp_and A2 A3)) (trm_capp co_distArr (trm_pair f g))).
    { split; [apply value_cpair; apply value_pair; auto | split; [apply closed_capp, closed_pair; auto |]].
      intros x Hx. destruct (Uv_value _ _ Hx) as [Hxv _].
      destruct (Haf x Hx) as (f' & Ef & Uf'). destruct (Hag x Hx) as (g' & Eg & Ug').
      exists (trm_pair f' g'). split; [|apply Uv_pair; auto].
      apply eval_dist; auto. apply (proj1 (Uv_value _ _ Uf')). }
    exists (trm_capp co_distArr (trm_pair f g)). split; [apply star_refl | split; [exact Hu|]].
    apply VR_lift. intros B w HB HH. rewrite VR_and_l in HH. destruct HH as (f0 & g0 & Heq & H1 & H2).
    injection Heq as <- <-.
    destruct B as [|?|D1 D2|D1 D2|l' B']; simpl in HB; try contradiction;
      try (dflt_leaf H1 Hu).
    + apply VR_arr. destruct (proj1 (VR_arr _ _ _ _ _ _) H1) as (_ & Hw & Hf).
      destruct (proj1 (VR_arr _ _ _ _ _ _) H2) as (_ & _ & Hg).
      split; [exact Hu | split; [exact Hw|]].
      intros x y Hxy. destruct (VR_Uv _ _ _ _ Hxy) as [Ux Uy]. destruct (Uv_value _ _ Ux) as [Hxv _].
      destruct (Hf x y Hxy) as (f' & w1 & Ef & Ew1 & Rf).
      destruct (Hg x y Hxy) as (g' & w2 & Eg & Ew2 & Rg).
      destruct (VR_Uv _ _ _ _ Rf) as [Uf' Uw1]. destruct (VR_Uv _ _ _ _ Rg) as [Ug' Uw2].
      destruct (Uv_value _ _ Uw1) as [Vw1 _]. destruct (Uv_value _ _ Uw2) as [Vw2 _].
      assert (w2 = w1) by (eapply eval_det; eauto). subst w2.
      exists (trm_pair f' g'), w1. split; [|split; [exact Ew1|]].
      * apply eval_dist; auto. apply (proj1 (Uv_value _ _ Uf')).
      * rewrite VR_and_l. exists f', g'. auto.
  - destruct Hv as (v0 & -> & U0).
    destruct (IHsub v0 U0) as (v0' & E & U & R).
    destruct (Uv_value _ _ U0) as [V0 _].
    exists (trm_rcd l v0'). 
    assert (Hu : Uv (styp_rcd l B) (trm_rcd l v0')) by (apply Uv_rcd; auto).
    refine (conj _ (conj Hu _)).
    + eapply star_step; [apply step_crcd; auto|]. apply star_rcd; auto.
    + apply VR_lift. intros D w HD HH. destruct D as [|?|D1 D2|D1 D2|l' D']; simpl in HD; try contradiction;
        try (dflt_leaf HH Hu).
      destruct (Nat.eq_dec l l').
      * subst. apply VR_rcd_eq. apply VR_rcd_eq in HH. destruct HH as (a & w' & Heq & -> & HH').
        injection Heq as <-. exists v0', w'. repeat split; auto.
      * rewrite VR_rcd_neq; [|auto]. dflt_leaf HH Hu.
  - destruct Hv as (r1 & r2 & -> & (a & -> & Ua) & (b & -> & Ub)).
    destruct (Uv_value _ _ Ua) as [Va _]. destruct (Uv_value _ _ Ub) as [Vb _].
    exists (trm_rcd l (trm_pair a b)).
    assert (Hu : Uv (styp_rcd l (styp_and A B)) (trm_rcd l (trm_pair a b)))
      by (apply Uv_rcd; apply Uv_pair; auto).
    refine (conj _ (conj Hu _)).
    + apply star_one. apply step_distRcd; auto.
    + apply VR_lift. intros D w HD HH. rewrite VR_and_l in HH. destruct HH as (x1 & x2 & Heq & H1 & H2).
      injection Heq as <- <-.
      destruct D as [|?|D1 D2|D1 D2|l' D']; simpl in HD; try contradiction;
        try (dflt_leaf H1 Hu).
      destruct (Nat.eq_dec l l').
      * subst. apply VR_rcd_eq. apply VR_rcd_eq in H1. apply VR_rcd_eq in H2.
        destruct H1 as (a' & w1 & Ea & -> & Ra). destruct H2 as (b' & w2 & Eb & Ew & Rb).
        injection Ea as <-. injection Eb as <-. injection Ew as <-.
        exists (trm_pair a b), w1. repeat split; auto.
        rewrite VR_and_l. exists a, b. auto.
      * rewrite VR_rcd_neq; [|auto]. dflt_leaf H1 Hu.
Qed.

(* ===== A5 ===== *)

Lemma disjoint_VR : forall A B, disjoint A B -> forall v w, Uv A v -> Uv B w -> VR A B v w.
Proof.
  induction 1; intros v w Hv Hw.
  - simpl in Hv. subst. apply VR_top_l; auto.
  - simpl in Hw. subst. apply VR_top_r; auto.
  - apply VR_arr. split; [exact Hv | split; [exact Hw|]].
    intros x y Hxy. destruct (VR_Uv _ _ _ _ Hxy) as [Ux Uy].
    destruct Hv as (_ & _ & Hv). destruct Hw as (_ & _ & Hw).
    destruct (Hv x Ux) as (v' & E1 & U1). destruct (Hw y Uy) as (w' & E2 & U2).
    exists v', w'. auto.
  - destruct Hv as (v1 & v2 & -> & U1 & U2). rewrite VR_and_l. exists v1, v2. auto.
  - destruct Hw as (w1 & w2 & -> & U1 & U2). rewrite VR_and_r. exists w1, w2. auto.
  - destruct Hv as (v' & -> & Hv'). destruct Hw as (w' & -> & Hw').
    apply VR_rcd_eq. exists v', w'. auto.
  - rewrite VR_rcd_neq; auto.
  - exact (conj Hv Hw).
  - exact (conj Hv Hw).
  - exact (conj Hv Hw).
  - exact (conj Hv Hw).
  - exact (conj Hv Hw).
  - exact (conj Hv Hw).
Qed.

(** ---------- typing facts ---------- *)
Lemma has_type_lc : forall G E d A e, has_type G E d A e -> lc_exp e.
Proof.
  induction 1; try (constructor; auto; fail); try assumption.
  constructor. intros x.
  destruct (atom_fresh L) as [y Hy].
  pose proof (lc_deg _ (H0 y Hy)) as H1. unfold open_exp_wrt_exp in H1.
  pose proof (deg_open_inv _ _ _ _ (le_n 0) H1) as H2.
  apply deg_lc. unfold open_exp_wrt_exp. apply deg_open; simpl; auto; lia.
Qed.

Lemma fv_open_lower : forall e k u, fv_exp e [<=] fv_exp (open_exp_wrt_exp_rec k u e).
Proof.
  induction e; simpl; intros k u; try fsetdec;
  try (destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; fsetdec);
  try (apply IHe; fail);
  try (pose proof (IHe1 k u); pose proof (IHe2 k u); fsetdec).
Qed.

Lemma has_type_fv : forall G E d A e, has_type G E d A e -> fv_exp e [<=] dom G.
Proof.
  induction 1; simpl; try fsetdec.
  - apply binds_In in H0. fsetdec.
  - intros y Hy.
    destruct (atom_fresh (L `union` singleton y)) as [x Hx].
    assert (Hxl : x `notin` L) by fsetdec.
    pose proof (H0 x Hxl) as H1. simpl in H1.
    pose proof (fv_open_lower e 0 (trm_var_f x)) as H2. unfold open_exp_wrt_exp in H1.
    assert (y `in` fv_exp (open_exp_wrt_exp_rec 0 (trm_var_f x) e)) by (apply H2; auto).
    apply H1 in H3. assert (y <> x) by fsetdec. fsetdec.
Qed.

Lemma inf_unique : forall G E A e, has_type G E Inf A e -> forall A' e', has_type G E Inf A' e' -> A = A'.
Proof.
  intros G E A e H. remember Inf as d eqn:Ed. revert Ed.
  induction H; intros Ed A' e' H'; inversion Ed; subst; inversion H'; subst; auto.
  - eapply binds_unique; eauto.
  - repeat match goal with
    | IH : Inf = Inf -> forall A' e', has_type ?G ?E Inf A' e' -> _, Hh : has_type ?G ?E Inf _ _ |- _ =>
       let X := fresh "X" in pose proof (IH eq_refl _ _ Hh) as X; clear IH;
       try (injection X as X); try (injection X as X)
    end; subst; auto.
  - repeat match goal with
    | IH : Inf = Inf -> forall A' e', has_type ?G ?E Inf A' e' -> _, Hh : has_type ?G ?E Inf _ _ |- _ =>
       let X := fresh "X" in pose proof (IH eq_refl _ _ Hh) as X; clear IH;
       try (injection X as X); try (injection X as X)
    end; subst; auto.
  - repeat match goal with
    | IH : Inf = Inf -> forall A' e', has_type ?G ?E Inf A' e' -> _, Hh : has_type ?G ?E Inf _ _ |- _ =>
       let X := fresh "X" in pose proof (IH eq_refl _ _ Hh) as X; clear IH;
       try (injection X as X); try (injection X as X)
    end; subst; auto.
  - repeat match goal with
    | IH : Inf = Inf -> forall A' e', has_type ?G ?E Inf A' e' -> _, Hh : has_type ?G ?E Inf _ _ |- _ =>
       let X := fresh "X" in pose proof (IH eq_refl _ _ Hh) as X; clear IH;
       try (injection X as X); try (injection X as X)
    end; subst; auto.
Qed.

(* ===== A6 ===== *)

Inductive env_u : sctx -> subst_list -> Prop :=
  | eu_nil : env_u nil nil
  | eu_cons : forall G g x A v, env_u G g -> x `notin` dom G -> Uv A v ->
      env_u ((x, A) :: G) ((x, v) :: g).

Inductive env_rel : sctx -> subst_list -> subst_list -> Prop :=
  | er_nil : env_rel nil nil nil
  | er_cons : forall G g1 g2 x A v w, env_rel G g1 g2 -> x `notin` dom G -> VR A A v w ->
      env_rel ((x, A) :: G) ((x, v) :: g1) ((x, w) :: g2).

Lemma Uv_deg : forall A v, Uv A v -> deg 0 v.
Proof. intros. apply lc_deg. apply value_lc. apply (proj1 (Uv_value _ _ H)). Qed.

Lemma env_u_dom : forall G g, env_u G g -> dom g = dom G.
Proof. induction 1; simpl; auto. rewrite IHenv_u; auto. Qed.

Lemma env_u_gok : forall G g, env_u G g -> gok g.
Proof.
  induction 1; unfold gok; constructor; auto.
  simpl. destruct (Uv_value _ _ H1). split; auto. eapply Uv_deg; eauto.
Qed.

Lemma env_u_lookup : forall G g, env_u G g -> forall x A, binds x A G ->
  exists v, msubst g (trm_var_f x) = v /\ Uv A v.
Proof.
  induction 1; intros y B Hb.
  - apply binds_nil_iff in Hb. contradiction.
  - apply binds_cons_iff in Hb. destruct Hb as [[<- <-]|Hb].
    + exists v. split; auto. simpl. rewrite msubst_notin_var; [|apply env_u_dom in H; rewrite H; auto].
      simpl. destruct (y == y); [auto | congruence].
    + destruct (IHenv_u _ _ Hb) as (v' & E & U). exists v'. split; auto.
      simpl. rewrite E. apply subst_fresh. destruct (Uv_value _ _ U) as [_ Hc]. apply Hc.
Qed.

Lemma env_rel_dom : forall G g1 g2, env_rel G g1 g2 -> dom g1 = dom G /\ dom g2 = dom G.
Proof. induction 1; simpl; auto. destruct IHenv_rel. rewrite H2, H3; auto. Qed.

Lemma env_rel_u1 : forall G g1 g2, env_rel G g1 g2 -> env_u G g1.
Proof. induction 1; constructor; auto. apply (proj1 (VR_Uv _ _ _ _ H1)). Qed.

Lemma env_rel_u2 : forall G g1 g2, env_rel G g1 g2 -> env_u G g2.
Proof. induction 1; constructor; auto. apply (proj2 (VR_Uv _ _ _ _ H1)). Qed.

Lemma env_rel_lookup : forall G g1 g2, env_rel G g1 g2 -> forall x A, binds x A G ->
  exists v w, msubst g1 (trm_var_f x) = v /\ msubst g2 (trm_var_f x) = w /\ VR A A v w.
Proof.
  induction 1; intros y B Hb.
  - apply binds_nil_iff in Hb. contradiction.
  - apply binds_cons_iff in Hb. destruct Hb as [[<- <-]|Hb].
    + exists v, w. destruct (env_rel_dom _ _ _ H) as [D1 D2]. repeat split; auto;
      simpl; [rewrite msubst_notin_var; [|rewrite D1; auto] | rewrite msubst_notin_var; [|rewrite D2; auto]];
      simpl; destruct (y == y); auto; congruence.
    + destruct (IHenv_rel _ _ Hb) as (v' & w' & E1 & E2 & R').
      exists v', w'. repeat split; auto; simpl.
      * rewrite E1. apply subst_fresh. destruct (VR_Uv _ _ _ _ R') as [U _]. destruct (Uv_value _ _ U). apply H3.
      * rewrite E2. apply subst_fresh. destruct (VR_Uv _ _ _ _ R') as [_ U]. destruct (Uv_value _ _ U). apply H3.
Qed.

Lemma env_rel_gok : forall G g1 g2, env_rel G g1 g2 -> gok g1 /\ gok g2.
Proof. intros. split; [eapply env_u_gok, env_rel_u1 | eapply env_u_gok, env_rel_u2]; eauto. Qed.

Lemma fv_subst_closed' : forall e u x, closed u -> fv_exp (subst_exp u x e) [<=] AtomSetImpl.remove x (fv_exp e).
Proof.
  induction e; simpl; intros u y Hc; try fsetdec;
  try (destruct (x == y); simpl; [intros z Hz; exfalso; apply (Hc z); exact Hz | fsetdec]);
  try (apply IHe; auto; fail);
  try (pose proof (IHe1 u y Hc); pose proof (IHe2 u y Hc); fsetdec).
Qed.

Lemma msubst_fv_dom : forall g e, gok g -> fv_exp (msubst g e) [<=] AtomSetImpl.diff (fv_exp e) (dom g).
Proof.
  induction g as [|[x v] g IH]; simpl; intros e Hg; try fsetdec.
  inversion Hg; subst. simpl in *. destruct H1.
  specialize (IH e H2). pose proof (fv_subst_closed' (msubst g e) v x H). fsetdec.
Qed.

Lemma msubst_closed_dom : forall g e, gok g -> fv_exp e [<=] dom g -> closed (msubst g e).
Proof.
  intros g e Hg Hs z Hz. pose proof (msubst_fv_dom g e Hg). fsetdec.
Qed.

Lemma lc_msubst : forall g e, gok g -> lc_exp e -> lc_exp (msubst g e).
Proof. intros. apply deg_lc. apply msubst_deg; auto. apply lc_deg; auto. Qed.

Lemma abs_open : forall g e y x, gok g -> y `notin` dom g -> y `notin` fv_exp e -> closed x -> deg 0 x ->
  msubst ((y, x) :: g) (open_exp_wrt_exp e (trm_var_f y)) = open_exp_wrt_exp (msubst g e) x.
Proof.
  intros. simpl. unfold open_exp_wrt_exp. rewrite msubst_open_var; auto.
  symmetry. apply subst_intro.
  intros Hin. pose proof (msubst_fv g e H y) as Hs. apply Hs in Hin. contradiction.
Qed.

Theorem UFT : forall G E d A e, has_type G E d A e -> forall g, env_u G g ->
  exists v, msubst g e ->* v /\ Uv A v.
Proof.
  induction 1; intros g Hg.
  - exists trm_unit. rewrite msubst_unit. split; [apply star_refl | reflexivity].
  - exists (trm_lit i5). rewrite msubst_lit. split; [apply star_refl | exists i5; reflexivity].
  - destruct (env_u_lookup _ _ Hg _ _ H0) as (v & E & U). exists v. rewrite E. split; [apply star_refl | auto].
  - destruct (IHhas_type1 g Hg) as (v1 & E1 & U1). destruct (IHhas_type2 g Hg) as (v2 & E2 & U2).
    destruct U1 as (V1 & C1 & Ha). destruct (Ha v2 U2) as (v' & Ev & Uv').
    exists v'. split; [|auto]. rewrite msubst_app.
    eapply star_trans; [|exact Ev]. apply star_app; auto.
    apply lc_msubst; [eapply env_u_gok; eauto | eapply has_type_lc; eauto].
  - destruct (IHhas_type1 g Hg) as (v1 & E1 & U1). destruct (IHhas_type2 g Hg) as (v2 & E2 & U2).
    exists (trm_pair v1 v2). split; [|apply Uv_pair; auto]. rewrite msubst_pair.
    apply star_pair; auto. apply (proj1 (Uv_value _ _ U1)).
    apply lc_msubst; [eapply env_u_gok; eauto | eapply has_type_lc; eauto].
  - destruct (IHhas_type g Hg) as (v & E & U). exists (trm_rcd l v). split; [|apply Uv_rcd; auto].
    rewrite msubst_rcd. apply star_rcd; auto.
  - destruct (IHhas_type g Hg) as (v & E & U). destruct U as (v' & -> & U').
    exists v'. split; [|auto]. rewrite msubst_proj.
    eapply star_trans; [apply star_proj; exact E|]. apply star_one. apply step_projRcd.
    apply (proj1 (Uv_value _ _ U')).
  - apply IHhas_type; auto.
  - assert (Hty : has_type GG (e_abs ee) Chk (styp_arrow A B) (trm_abs e)) by (eapply T_abs; eauto).
    pose proof (env_u_gok _ _ Hg) as Hgok.
    pose proof (lc_msubst g _ Hgok (has_type_lc _ _ _ _ _ Hty)) as Hlc. rewrite msubst_abs in Hlc.
    pose proof (msubst_closed_dom g (trm_abs e) Hgok) as Hcl.
    pose proof (has_type_fv _ _ _ _ _ Hty) as Hfv. simpl in Hfv.
    rewrite <- (env_u_dom _ _ Hg) in Hfv. specialize (Hcl Hfv). rewrite msubst_abs in Hcl. simpl in Hcl.
    exists (trm_abs (msubst g e)). rewrite msubst_abs. split; [apply star_refl|].
    split; [apply value_abs; auto | split; [exact Hcl |]].
    intros x Hx. destruct (Uv_value _ _ Hx) as [Hxv Hxc].
    destruct (atom_fresh (L `union` dom GG `union` fv_exp e)) as [y Hy].
    assert (Hu : env_u ((y, A) :: GG) ((y, x) :: g)).
    { constructor; auto. }
    destruct (H0 y ltac:(fsetdec) ((y, x) :: g) Hu) as (v' & E' & U').
    rewrite abs_open in E'; auto; try fsetdec; [|rewrite (env_u_dom _ _ Hg); fsetdec|apply (Uv_deg _ _ Hx)].
    exists v'. split; [|auto]. eapply star_step; [apply step_beta; auto | exact E'].
  - destruct (IHhas_type g Hg) as (v & E & U). destruct (Mono _ _ _ H0 v U) as (v' & E' & U' & _).
    exists v'. split; [|auto]. rewrite msubst_capp. eapply star_trans; [apply star_capp; exact E | exact E'].
Qed.

(* ===== A7 ===== *)

Lemma Mono2 : forall B A c c', sub B A c -> sub B A c' -> forall v w, VR B B v w ->
  exists v' w', trm_capp c v ->* v' /\ trm_capp c' w ->* w' /\ VR A A v' w'.
Proof.
  intros B A c c' S1 S2 v w H. destruct (VR_Uv _ _ _ _ H) as [Uv1 Uw1].
  destruct (Mono _ _ _ S1 v Uv1) as (v' & E1 & U1 & R1).
  destruct (Mono _ _ _ S2 w Uw1) as (w' & E2 & U2 & R2).
  exists v', w'. split; [exact E1 | split; [exact E2|]].
  pose proof (R1 B w H) as H1. apply VR_sym in H1. apply R2 in H1. apply VR_sym in H1. exact H1.
Qed.

Theorem FT : forall G E d A e1, has_type G E d A e1 -> forall e2, has_type G E d A e2 ->
  forall g1 g2, env_rel G g1 g2 ->
  exists v w, msubst g1 e1 ->* v /\ msubst g2 e2 ->* w /\ VR A A v w.
Proof.
  induction 1 as [ G u | G i u | G x A u b | G ee1 ee2 A2 e1 e2 A1 h1 IH1 h2 IH2 | G ee1 ee2 A1 A2 e1 e2 h1 IH1 h2 IH2 dd
    | G l ee A e h IH | G ee l A e h IH | G ee A e h IH | L G ee A B e h IH | G ee A c e B h IH s ];
    intros e2' H2 g1 g2 R.
  - inversion H2; subst. exists trm_unit, trm_unit. rewrite !msubst_unit. repeat split; try apply star_refl; reflexivity.
  - inversion H2; subst. exists (trm_lit i), (trm_lit i). rewrite !msubst_lit.
    split; [apply star_refl | split; [apply star_refl|]]. apply VR_nat. exists i; auto.
  - inversion H2; subst.
    destruct (env_rel_lookup _ _ _ R _ _ b) as (v & w & E1 & E2 & R').
    exists v, w. rewrite E1, E2. split; [apply star_refl | split; [apply star_refl | auto]].
  - inversion H2 as [ | | | G' ee1' ee2' A2' e1' e2'' A1' Hx1 Hx2 | | | | | | ]; subst.
    pose proof (inf_unique _ _ _ _ h1 _ _ Hx1) as Heq. injection Heq as <-.
    destruct (IH1 _ Hx1 g1 g2 R) as (v1 & w1 & E1 & F1 & R1).
    destruct (IH2 _ Hx2 g1 g2 R) as (v2 & w2 & E2 & F2 & R2).
    destruct (proj1 (VR_arr _ _ _ _ _ _) R1) as (U1 & U1' & Hf).
    destruct (Hf _ _ R2) as (v' & w' & Ev & Ew & R').
    destruct (Uv_value _ _ U1) as [V1 _]. destruct (Uv_value _ _ U1') as [V1' _].
    destruct (env_rel_gok _ _ _ R) as [Gk1 Gk2].
    exists v', w'. rewrite !msubst_app. split; [|split; auto].
    + eapply star_trans; [|exact Ev]. apply star_app; auto.
      apply lc_msubst; auto. eapply has_type_lc; eauto.
    + eapply star_trans; [|exact Ew]. apply star_app; auto.
      apply lc_msubst; auto. eapply has_type_lc; eauto.
  - inversion H2 as [ | | | | G' ee1' ee2' A1' A2' e1' e2'' Hx1 Hx2 Hd' | | | | | ]; subst.
    destruct (IH1 _ Hx1 g1 g2 R) as (v1 & w1 & E1 & F1 & R1).
    destruct (IH2 _ Hx2 g1 g2 R) as (v2 & w2 & E2 & F2 & R2).
    destruct (VR_Uv _ _ _ _ R1) as [Uv1 Uw1]. destruct (VR_Uv _ _ _ _ R2) as [Uv2 Uw2].
    destruct (env_rel_gok _ _ _ R) as [Gk1 Gk2].
    exists (trm_pair v1 v2), (trm_pair w1 w2). rewrite !msubst_pair. split; [|split].
    + apply star_pair; auto. apply (proj1 (Uv_value _ _ Uv1)).
      apply lc_msubst; auto. eapply has_type_lc; eauto.
    + apply star_pair; auto. apply (proj1 (Uv_value _ _ Uw1)).
      apply lc_msubst; auto. eapply has_type_lc; eauto.
    + rewrite VR_and_l. exists v1, v2. split; [reflexivity|]. split; rewrite VR_and_r; exists w1, w2;
        split; try reflexivity; split; auto.
      * apply disjoint_VR; auto.
      * apply VR_sym. apply disjoint_VR; auto.
  - inversion H2 as [ | | | | | G' l' ee' A' e' Hx | | | | ]; subst.
    destruct (IH _ Hx g1 g2 R) as (v & w & E1 & F1 & R1).
    exists (trm_rcd l v), (trm_rcd l w). rewrite !msubst_rcd. split; [|split].
    + apply star_rcd; auto.
    + apply star_rcd; auto.
    + apply VR_rcd_eq. exists v, w. auto.
  - inversion H2 as [ | | | | | | G' ee' l' A' e' Hx | | | ]; subst.
    destruct (IH _ Hx g1 g2 R) as (v & w & E1 & F1 & R1).
    apply VR_rcd_eq in R1. destruct R1 as (v' & w' & -> & -> & R1).
    destruct (VR_Uv _ _ _ _ R1) as [Uv1 Uw1].
    exists v', w'. rewrite !msubst_proj. split; [|split; auto].
    + eapply star_trans; [apply star_proj; exact E1|]. apply star_one. apply step_projRcd. apply (proj1 (Uv_value _ _ Uv1)).
    + eapply star_trans; [apply star_proj; exact F1|]. apply star_one. apply step_projRcd. apply (proj1 (Uv_value _ _ Uw1)).
  - inversion H2 as [ | | | | | | | G' ee' A' e' Hx | | ]; subst. eapply IH; eauto.
  - inversion H2 as [ | | | | | | | | L' G' ee' A' B' e'' Hx | G' ee' A' c' e' B' Hx s' ]; subst; [|inversion Hx].
    pose proof (env_rel_gok _ _ _ R) as [Gk1 Gk2].
    pose proof (env_rel_dom _ _ _ R) as [D1 D2].
    assert (Hty1 : has_type G (e_abs ee) Chk (styp_arrow A B) (trm_abs e)) by (eapply T_abs; eauto).
    assert (Hty2 : has_type G (e_abs ee) Chk (styp_arrow A B) (trm_abs e'')) by (eapply T_abs; eauto).
    assert (Hv1 : forall g e0, gok g -> has_type G (e_abs ee) Chk (styp_arrow A B) (trm_abs e0) -> env_u G g ->
              Uv (styp_arrow A B) (trm_abs (msubst g e0)) /\ lc_exp (trm_abs (msubst g e0))).
    { intros g e0 Gk Ht Hu.
      pose proof (lc_msubst g _ Gk (has_type_lc _ _ _ _ _ Ht)) as Hlc. rewrite msubst_abs in Hlc.
      destruct (UFT _ _ _ _ _ Ht g Hu) as (v & E & U). rewrite msubst_abs in E.
      assert (Hval : value (trm_abs (msubst g e0))) by (apply value_abs; auto).
      pose proof (star_value _ Hval _ E) as ->. auto. }
    destruct (Hv1 g1 e Gk1 Hty1 (env_rel_u1 _ _ _ R)) as [U1 Lc1].
    destruct (Hv1 g2 e'' Gk2 Hty2 (env_rel_u2 _ _ _ R)) as [U2 Lc2].
    exists (trm_abs (msubst g1 e)), (trm_abs (msubst g2 e'')). rewrite !msubst_abs.
    split; [apply star_refl | split; [apply star_refl|]].
    apply VR_arr. split; [exact U1 | split; [exact U2|]].
    intros x y Rxy. destruct (VR_Uv _ _ _ _ Rxy) as [Ux Uy].
    destruct (Uv_value _ _ Ux) as [Vx Cx]. destruct (Uv_value _ _ Uy) as [Vy Cy].
    destruct (atom_fresh (L `union` L' `union` dom G `union` fv_exp e `union` fv_exp e'')) as [y0 Hy0].
    assert (HR : env_rel ((y0, A) :: G) ((y0, x) :: g1) ((y0, y) :: g2)) by (constructor; auto).
    destruct (IH y0 ltac:(fsetdec) _ (Hx y0 ltac:(fsetdec)) _ _ HR) as (v' & w' & E & F & RB).
    assert (E1' : msubst ((y0, x) :: g1) (open_exp_wrt_exp e (trm_var_f y0)) = open_exp_wrt_exp (msubst g1 e) x).
    { apply abs_open; auto; try fsetdec; try (rewrite D1; fsetdec); apply (Uv_deg _ _ Ux). }
    assert (E2' : msubst ((y0, y) :: g2) (open_exp_wrt_exp e'' (trm_var_f y0)) = open_exp_wrt_exp (msubst g2 e'') y).
    { apply abs_open; auto; try fsetdec; try (rewrite D2; fsetdec); apply (Uv_deg _ _ Uy). }
    rewrite E1' in E. rewrite E2' in F.
    exists v', w'. refine (conj _ (conj _ RB)).
    + eapply star_step; [apply step_beta; auto | exact E].
    + eapply star_step; [apply step_beta; auto | exact F].
  - inversion H2 as [ | | | | | | | | L' G' ee' A' B' e'' Hx | G' ee' A' c' e' B' Hx s' ]; subst; [inversion h|].
    pose proof (inf_unique _ _ _ _ h _ _ Hx) as Heq. subst.
    destruct (IH _ Hx g1 g2 R) as (v & w & E & F & R1).
    destruct (Mono2 _ _ _ _ s s' v w R1) as (v' & w' & E1 & E2 & R2).
    exists v', w'. rewrite !msubst_capp. split; [|split; auto].
    + eapply star_trans; [apply star_capp; exact E | exact E1].
    + eapply star_trans; [apply star_capp; exact F | exact E2].
Qed.

(* ===== A8 ===== *)

Definition Un (G : sctx) (A : styp) (t : exp) : Prop :=
  forall g, env_u G g -> exists v, msubst g t ->* v /\ Uv A v.
Definition Bi (G : sctx) (A : styp) (t1 t2 : exp) : Prop :=
  forall g1 g2, env_rel G g1 g2 -> exists v w, msubst g1 t1 ->* v /\ msubst g2 t2 ->* w /\ VR A A v w.
Definition Rel (G : sctx) (A : styp) (t1 t2 : exp) : Prop :=
  lc_exp t1 /\ lc_exp t2 /\ fv_exp t1 [<=] dom G /\ fv_exp t2 [<=] dom G /\
  Un G A t1 /\ Un G A t2 /\ Bi G A t1 t2.

Lemma Rel_of_typing : forall G E d A e, has_type G E d A e -> Rel G A e e.
Proof.
  intros. unfold Rel. repeat split.
  - eapply has_type_lc; eauto.
  - eapply has_type_lc; eauto.
  - eapply has_type_fv; eauto.
  - eapply has_type_fv; eauto.
  - intros g Hg. eapply UFT; eauto.
  - intros g Hg. eapply UFT; eauto.
  - intros g1 g2 R. eapply FT; eauto.
Qed.

Lemma Rel_app : forall G A1 A2 a1 a2 b1 b2, Rel G (styp_arrow A1 A2) a1 a2 -> Rel G A1 b1 b2 ->
  Rel G A2 (trm_app a1 b1) (trm_app a2 b2).
Proof.
  intros G A1 A2 a1 a2 b1 b2 (La1 & La2 & Fa1 & Fa2 & Ua1 & Ua2 & Ba) (Lb1 & Lb2 & Fb1 & Fb2 & Ub1 & Ub2 & Bb).
  unfold Rel. repeat split.
  - constructor; auto.
  - constructor; auto.
  - simpl. fsetdec.
  - simpl. fsetdec.
  - intros g Hg. destruct (Ua1 g Hg) as (v1 & E1 & U1). destruct (Ub1 g Hg) as (v2 & E2 & U2).
    destruct U1 as (V1 & C1 & Ha). destruct (Ha v2 U2) as (v' & Ev & Uv').
    exists v'. split; [|auto]. rewrite msubst_app.
    eapply star_trans; [|exact Ev]. apply star_app; auto.
    apply lc_msubst; [eapply env_u_gok; eauto | auto].
  - intros g Hg. destruct (Ua2 g Hg) as (v1 & E1 & U1). destruct (Ub2 g Hg) as (v2 & E2 & U2).
    destruct U1 as (V1 & C1 & Ha). destruct (Ha v2 U2) as (v' & Ev & Uv').
    exists v'. split; [|auto]. rewrite msubst_app.
    eapply star_trans; [|exact Ev]. apply star_app; auto.
    apply lc_msubst; [eapply env_u_gok; eauto | auto].
  - intros g1 g2 R.
    destruct (Ba g1 g2 R) as (v1 & w1 & E1 & F1 & R1). destruct (Bb g1 g2 R) as (v2 & w2 & E2 & F2 & R2).
    destruct (proj1 (VR_arr _ _ _ _ _ _) R1) as (U1 & U1' & Hf).
    destruct (Hf _ _ R2) as (v' & w' & Ev & Ew & R').
    destruct (Uv_value _ _ U1) as [V1 _]. destruct (Uv_value _ _ U1') as [V1' _].
    destruct (env_rel_gok _ _ _ R) as [Gk1 Gk2].
    exists v', w'. rewrite !msubst_app. split; [|split; auto].
    + eapply star_trans; [|exact Ev]. apply star_app; auto. apply lc_msubst; auto.
    + eapply star_trans; [|exact Ew]. apply star_app; auto. apply lc_msubst; auto.
Qed.

Lemma Rel_pair : forall G A1 A2 a1 a2 b1 b2, Rel G A1 a1 a2 -> Rel G A2 b1 b2 -> disjoint A1 A2 ->
  Rel G (styp_and A1 A2) (trm_pair a1 b1) (trm_pair a2 b2).
Proof.
  intros G A1 A2 a1 a2 b1 b2 (La1 & La2 & Fa1 & Fa2 & Ua1 & Ua2 & Ba) (Lb1 & Lb2 & Fb1 & Fb2 & Ub1 & Ub2 & Bb) Hd.
  unfold Rel. repeat split.
  - constructor; auto.
  - constructor; auto.
  - simpl. fsetdec.
  - simpl. fsetdec.
  - intros g Hg. destruct (Ua1 g Hg) as (v1 & E1 & U1). destruct (Ub1 g Hg) as (v2 & E2 & U2).
    exists (trm_pair v1 v2). split; [|apply Uv_pair; auto]. rewrite msubst_pair.
    apply star_pair; auto. apply (proj1 (Uv_value _ _ U1)).
    apply lc_msubst; [eapply env_u_gok; eauto | auto].
  - intros g Hg. destruct (Ua2 g Hg) as (v1 & E1 & U1). destruct (Ub2 g Hg) as (v2 & E2 & U2).
    exists (trm_pair v1 v2). split; [|apply Uv_pair; auto]. rewrite msubst_pair.
    apply star_pair; auto. apply (proj1 (Uv_value _ _ U1)).
    apply lc_msubst; [eapply env_u_gok; eauto | auto].
  - intros g1 g2 R.
    destruct (Ba g1 g2 R) as (v1 & w1 & E1 & F1 & R1). destruct (Bb g1 g2 R) as (v2 & w2 & E2 & F2 & R2).
    destruct (VR_Uv _ _ _ _ R1) as [Uv1 Uw1]. destruct (VR_Uv _ _ _ _ R2) as [Uv2 Uw2].
    destruct (env_rel_gok _ _ _ R) as [Gk1 Gk2].
    exists (trm_pair v1 v2), (trm_pair w1 w2). rewrite !msubst_pair. split; [|split].
    + apply star_pair; auto. apply (proj1 (Uv_value _ _ Uv1)). apply lc_msubst; auto.
    + apply star_pair; auto. apply (proj1 (Uv_value _ _ Uw1)). apply lc_msubst; auto.
    + rewrite VR_and_l. exists v1, v2. split; [reflexivity|]. split; rewrite VR_and_r; exists w1, w2;
        split; try reflexivity; split; auto.
      * apply disjoint_VR; auto.
      * apply VR_sym. apply disjoint_VR; auto.
Qed.

Lemma Rel_rcd : forall G l A a1 a2, Rel G A a1 a2 -> Rel G (styp_rcd l A) (trm_rcd l a1) (trm_rcd l a2).
Proof.
  intros G l A a1 a2 (La1 & La2 & Fa1 & Fa2 & Ua1 & Ua2 & Ba).
  unfold Rel. repeat split.
  - constructor; auto.
  - constructor; auto.
  - simpl. fsetdec.
  - simpl. fsetdec.
  - intros g Hg. destruct (Ua1 g Hg) as (v & E & U). exists (trm_rcd l v). split; [|apply Uv_rcd; auto].
    rewrite msubst_rcd. apply star_rcd; auto.
  - intros g Hg. destruct (Ua2 g Hg) as (v & E & U). exists (trm_rcd l v). split; [|apply Uv_rcd; auto].
    rewrite msubst_rcd. apply star_rcd; auto.
  - intros g1 g2 R. destruct (Ba g1 g2 R) as (v & w & E & F & R1).
    exists (trm_rcd l v), (trm_rcd l w). rewrite !msubst_rcd. split; [|split].
    + apply star_rcd; auto.
    + apply star_rcd; auto.
    + apply VR_rcd_eq. exists v, w. auto.
Qed.

Lemma Rel_proj : forall G l A a1 a2, Rel G (styp_rcd l A) a1 a2 -> Rel G A (trm_proj a1 l) (trm_proj a2 l).
Proof.
  intros G l A a1 a2 (La1 & La2 & Fa1 & Fa2 & Ua1 & Ua2 & Ba).
  unfold Rel. repeat split.
  - constructor; auto.
  - constructor; auto.
  - simpl. fsetdec.
  - simpl. fsetdec.
  - intros g Hg. destruct (Ua1 g Hg) as (v & E & U). destruct U as (v' & -> & U').
    exists v'. split; [|auto]. rewrite msubst_proj.
    eapply star_trans; [apply star_proj; exact E|]. apply star_one. apply step_projRcd.
    apply (proj1 (Uv_value _ _ U')).
  - intros g Hg. destruct (Ua2 g Hg) as (v & E & U). destruct U as (v' & -> & U').
    exists v'. split; [|auto]. rewrite msubst_proj.
    eapply star_trans; [apply star_proj; exact E|]. apply star_one. apply step_projRcd.
    apply (proj1 (Uv_value _ _ U')).
  - intros g1 g2 R. destruct (Ba g1 g2 R) as (v & w & E & F & R1).
    apply VR_rcd_eq in R1. destruct R1 as (v' & w' & -> & -> & R1).
    destruct (VR_Uv _ _ _ _ R1) as [Uv1 Uw1].
    exists v', w'. rewrite !msubst_proj. split; [|split; auto].
    + eapply star_trans; [apply star_proj; exact E|]. apply star_one. apply step_projRcd. apply (proj1 (Uv_value _ _ Uv1)).
    + eapply star_trans; [apply star_proj; exact F|]. apply star_one. apply step_projRcd. apply (proj1 (Uv_value _ _ Uw1)).
Qed.

Lemma fv_close_sub : forall e n a, fv_exp (close_exp_wrt_exp_rec n a e) [<=] AtomSetImpl.remove a (fv_exp e).
Proof.
  induction e; simpl; intros m a; try fsetdec;
  try (destruct (a == x); simpl; fsetdec);
  try (destruct (lt_ge_dec n m); simpl; fsetdec);
  try (apply IHe; fail);
  try (pose proof (IHe1 m a); pose proof (IHe2 m a); fsetdec).
Qed.

Lemma lam_open : forall g t x x0, gok g -> x `notin` dom g -> deg 0 t ->
  open_exp_wrt_exp (msubst g (close_exp_wrt_exp x t)) x0 = msubst ((x, x0) :: g) t.
Proof.
  intros. unfold open_exp_wrt_exp, close_exp_wrt_exp. rewrite msubst_close; auto.
  rewrite open_close; [reflexivity|]. apply msubst_deg; auto.
Qed.

Lemma lc_lam : forall t x, lc_exp t -> lc_exp (trm_abs (close_exp_wrt_exp x t)).
Proof.
  intros. apply deg_lc. simpl. apply deg_close. apply lc_deg; auto.
Qed.

Lemma Lam_unary : forall G x A1 A2 t, lc_exp t -> fv_exp t [<=] dom ((x, A1) :: G) ->
  Un ((x, A1) :: G) A2 t -> x `notin` dom G ->
  forall g, env_u G g -> Uv (styp_arrow A1 A2) (msubst g (trm_abs (close_exp_wrt_exp x t))).
Proof.
  intros G x A1 A2 t Lt Ft Ut Hx g Hg.
  pose proof (env_u_gok _ _ Hg) as Gk. pose proof (env_u_dom _ _ Hg) as Dg.
  pose proof (lc_msubst g _ Gk (lc_lam t x Lt)) as Hlc. rewrite msubst_abs in Hlc.
  assert (Hcl : closed (msubst g (trm_abs (close_exp_wrt_exp x t)))).
  { apply msubst_closed_dom; auto. simpl. unfold close_exp_wrt_exp.
    pose proof (fv_close_sub t 0 x). simpl in Ft. rewrite Dg. fsetdec. }
  rewrite msubst_abs in Hcl |- *.
  split; [apply value_abs; auto | split; [exact Hcl|]].
  intros x0 Hx0. destruct (Uv_value _ _ Hx0) as [Vx _].
  assert (Hu : env_u ((x, A1) :: G) ((x, x0) :: g)) by (constructor; auto).
  destruct (Ut _ Hu) as (v' & E & U'). exists v'. split; [|auto].
  eapply star_step; [apply step_beta; auto|].
  rewrite (lam_open g t x x0 Gk ltac:(rewrite Dg; auto) (lc_deg _ Lt)). exact E.
Qed.

Lemma Rel_lam : forall G x A1 A2 t1 t2, Rel ((x, A1) :: G) A2 t1 t2 -> x `notin` dom G ->
  Rel G (styp_arrow A1 A2) (trm_abs (close_exp_wrt_exp x t1)) (trm_abs (close_exp_wrt_exp x t2)).
Proof.
  intros G x A1 A2 t1 t2 (L1 & L2 & F1 & F2 & U1 & U2 & B) Hx.
  unfold Rel. repeat split.
  - apply lc_lam; auto.
  - apply lc_lam; auto.
  - simpl. unfold close_exp_wrt_exp. pose proof (fv_close_sub t1 0 x). simpl in F1. fsetdec.
  - simpl. unfold close_exp_wrt_exp. pose proof (fv_close_sub t2 0 x). simpl in F2. fsetdec.
  - intros g Hg. exists (msubst g (trm_abs (close_exp_wrt_exp x t1))). split; [apply star_refl|].
    eapply Lam_unary; eauto.
  - intros g Hg. exists (msubst g (trm_abs (close_exp_wrt_exp x t2))). split; [apply star_refl|].
    eapply Lam_unary; eauto.
  - intros g1 g2 R.
    pose proof (env_rel_gok _ _ _ R) as [Gk1 Gk2]. pose proof (env_rel_dom _ _ _ R) as [D1 D2].
    pose proof (Lam_unary _ _ _ _ _ L1 F1 U1 Hx g1 (env_rel_u1 _ _ _ R)) as V1.
    pose proof (Lam_unary _ _ _ _ _ L2 F2 U2 Hx g2 (env_rel_u2 _ _ _ R)) as V2.
    exists (msubst g1 (trm_abs (close_exp_wrt_exp x t1))), (msubst g2 (trm_abs (close_exp_wrt_exp x t2))).
    split; [apply star_refl | split; [apply star_refl|]].
    apply VR_arr. split; [exact V1 | split; [exact V2|]].
    intros x0 y0 Rxy. destruct (VR_Uv _ _ _ _ Rxy) as [Ux Uy].
    destruct (Uv_value _ _ Ux) as [Vx _]. destruct (Uv_value _ _ Uy) as [Vy _].
    assert (HR : env_rel ((x, A1) :: G) ((x, x0) :: g1) ((x, y0) :: g2)) by (constructor; auto).
    destruct (B _ _ HR) as (v' & w' & E & F & RB).
    pose proof (lc_msubst g1 _ Gk1 (lc_lam t1 x L1)) as Lc1. rewrite msubst_abs in Lc1.
    pose proof (lc_msubst g2 _ Gk2 (lc_lam t2 x L2)) as Lc2. rewrite msubst_abs in Lc2.
    exists v', w'. rewrite !msubst_abs. refine (conj _ (conj _ RB)).
    + eapply star_step; [apply step_beta; auto|].
      rewrite (lam_open g1 t1 x x0 Gk1 ltac:(rewrite D1; auto) (lc_deg _ L1)). exact E.
    + eapply star_step; [apply step_beta; auto|].
      rewrite (lam_open g2 t2 x y0 Gk2 ltac:(rewrite D2; auto) (lc_deg _ L2)). exact F.
Qed.

Theorem ctx_lemma : forall C GG d A GG' d' B c, CTyp C GG d A GG' d' B c ->
  forall h1 h2, Rel GG A h1 h2 -> Rel GG' B (appctx c h1) (appctx c h2).
Proof.
  induction 1; intros h1 h2 Hh; simpl; auto.
  - eapply Rel_app; [apply IHCTyp; auto | eapply Rel_of_typing; eauto].
  - eapply Rel_app; [apply IHCTyp; auto | eapply Rel_of_typing; eauto].
  - eapply Rel_app; [eapply Rel_of_typing; eauto | apply IHCTyp; auto].
  - eapply Rel_app; [eapply Rel_of_typing; eauto | apply IHCTyp; auto].
  - eapply Rel_pair; [apply IHCTyp; auto | eapply Rel_of_typing; eauto | auto].
  - eapply Rel_pair; [apply IHCTyp; auto | eapply Rel_of_typing; eauto | auto].
  - eapply Rel_pair; [eapply Rel_of_typing; eauto | apply IHCTyp; auto | auto].
  - eapply Rel_pair; [eapply Rel_of_typing; eauto | apply IHCTyp; auto | auto].
  - apply Rel_rcd. apply IHCTyp; auto.
  - apply Rel_rcd. apply IHCTyp; auto.
  - apply Rel_proj. apply IHCTyp; auto.
  - apply Rel_proj. apply IHCTyp; auto.
  - apply Rel_lam; [apply IHCTyp; auto | auto].
  - apply Rel_lam; [apply IHCTyp; auto | auto].
Qed.


Definition ctx_equiv Γ E1 E2 A := forall e1 e2 dir dir' C c,
    has_type Γ E1 dir A e1 ->
    has_type Γ E2 dir A e2 ->
    CTyp C Γ dir A nil dir' styp_nat c ->
    kleene_equiv (appctx c e1) (appctx c e2).

Theorem coherence_thm : forall Γ E A,
    ctx_equiv Γ E E A.
Proof.
  intros Γ E A e1 e2 dir dir' C c H1 H2 Hc.
  assert (Hrel : Rel Γ A e1 e2).
  { unfold Rel. repeat split.
    - eapply has_type_lc; eauto.
    - eapply has_type_lc; eauto.
    - eapply has_type_fv; eauto.
    - eapply has_type_fv; eauto.
    - intros g Hg. eapply UFT; eauto.
    - intros g Hg. eapply UFT; eauto.
    - intros g1 g2 R. eapply FT; eauto. }
  pose proof (ctx_lemma _ _ _ _ _ _ _ _ Hc e1 e2 Hrel) as (_ & _ & _ & _ & _ & _ & Bi).
  destruct (Bi nil nil er_nil) as (v & w & E1 & F1 & R1). simpl in E1, F1.
  apply VR_nat in R1. destruct R1 as (k & -> & ->).
  exists k. split; auto.
Qed.
