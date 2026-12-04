From Qual Require Import Qualitative_ott.
Require Import Metalib.Metatheory.

Set Implicit Arguments.

Unset Strict Implicit.

Unset Printing Implicit Defensive.

Local Open Scope order_scope.

Unset Implicit Arguments.


From Stdlib Require Import Lia.

(* ===================== PART 1: locally nameless syntax basics ===================== *)

Fixpoint fv_tm_tm_tm (a : tm) : vars :=
  match a with
  | a_TyUnit => {}
  | a_TmUnit => {}
  | a_Pi psi A B => (fv_tm_tm_tm A) `union` (fv_tm_tm_tm B)
  | a_Abs psi A a => (fv_tm_tm_tm A) `union` (fv_tm_tm_tm a)
  | a_App a psi b => (fv_tm_tm_tm a) `union` (fv_tm_tm_tm b)
  | a_Type s => {}
  | a_Var_b n => {}
  | a_Var_f x => {{x}}
  | a_CEq psi a b psi0 A => (fv_tm_tm_tm a) `union` (fv_tm_tm_tm b) `union` (fv_tm_tm_tm A)
  | a_Refl => {}
  | a_Transp a b => (fv_tm_tm_tm a) `union` (fv_tm_tm_tm b)
  | a_T psi A => (fv_tm_tm_tm A)
  | a_Box psi a => (fv_tm_tm_tm a)
  | a_Unbox psi a => (fv_tm_tm_tm a)
  | a_SSigma psi A B => (fv_tm_tm_tm A) `union` (fv_tm_tm_tm B)
  | a_SPair a psi b => (fv_tm_tm_tm a) `union` (fv_tm_tm_tm b)
  | a_Proj1 psi a => (fv_tm_tm_tm a)
  | a_Proj2 psi a => (fv_tm_tm_tm a)
  | a_Bool => {}
  | a_True => {}
  | a_False => {}
  | a_If a b0 b1 => (fv_tm_tm_tm a) `union` (fv_tm_tm_tm b0) `union` (fv_tm_tm_tm b1)
  end.

(* subst_tm_tm u x t  =  t[u/x] *)
Fixpoint subst_tm_tm (a5 : tm) (x5 : tmvar) (a_6 : tm) {struct a_6} : tm :=
  match a_6 with
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_Pi psi A B => a_Pi psi (subst_tm_tm a5 x5 A) (subst_tm_tm a5 x5 B)
  | a_Abs psi A a => a_Abs psi (subst_tm_tm a5 x5 A) (subst_tm_tm a5 x5 a)
  | a_App a psi b => a_App (subst_tm_tm a5 x5 a) psi (subst_tm_tm a5 x5 b)
  | a_Type s => a_Type s
  | a_Var_b n => a_Var_b n
  | a_Var_f x => (if (x == x5) then a5 else (a_Var_f x))
  | a_CEq psi a b psi0 A => a_CEq psi (subst_tm_tm a5 x5 a) (subst_tm_tm a5 x5 b) psi0 (subst_tm_tm a5 x5 A)
  | a_Refl => a_Refl
  | a_Transp a b => a_Transp (subst_tm_tm a5 x5 a) (subst_tm_tm a5 x5 b)
  | a_T psi A => a_T psi (subst_tm_tm a5 x5 A)
  | a_Box psi a => a_Box psi (subst_tm_tm a5 x5 a)
  | a_Unbox psi a => a_Unbox psi (subst_tm_tm a5 x5 a)
  | a_SSigma psi A B => a_SSigma psi (subst_tm_tm a5 x5 A) (subst_tm_tm a5 x5 B)
  | a_SPair a psi b => a_SPair (subst_tm_tm a5 x5 a) psi (subst_tm_tm a5 x5 b)
  | a_Proj1 psi a => a_Proj1 psi (subst_tm_tm a5 x5 a)
  | a_Proj2 psi a => a_Proj2 psi (subst_tm_tm a5 x5 a)
  | a_Bool => a_Bool
  | a_True => a_True
  | a_False => a_False
  | a_If a b0 b1 => a_If (subst_tm_tm a5 x5 a) (subst_tm_tm a5 x5 b0) (subst_tm_tm a5 x5 b1)
  end.

(* close_tm_wrt_tm x t : abstract the free variable x of t *)
Fixpoint close_tm_wrt_tm_rec (n : nat) (x5 : tmvar) (a_6 : tm) {struct a_6} : tm :=
  match a_6 with
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_Pi psi A B => a_Pi psi (close_tm_wrt_tm_rec n x5 A) (close_tm_wrt_tm_rec (S n) x5 B)
  | a_Abs psi A a => a_Abs psi (close_tm_wrt_tm_rec n x5 A) (close_tm_wrt_tm_rec (S n) x5 a)
  | a_App a psi b => a_App (close_tm_wrt_tm_rec n x5 a) psi (close_tm_wrt_tm_rec n x5 b)
  | a_Type s => a_Type s
  | a_Var_b m => (if (lt_ge_dec m n) then (a_Var_b m) else (a_Var_b (S m)))
  | a_Var_f x => (if (x == x5) then (a_Var_b n) else (a_Var_f x))
  | a_CEq psi a b psi0 A => a_CEq psi (close_tm_wrt_tm_rec n x5 a) (close_tm_wrt_tm_rec n x5 b) psi0 (close_tm_wrt_tm_rec n x5 A)
  | a_Refl => a_Refl
  | a_Transp a b => a_Transp (close_tm_wrt_tm_rec n x5 a) (close_tm_wrt_tm_rec n x5 b)
  | a_T psi A => a_T psi (close_tm_wrt_tm_rec n x5 A)
  | a_Box psi a => a_Box psi (close_tm_wrt_tm_rec n x5 a)
  | a_Unbox psi a => a_Unbox psi (close_tm_wrt_tm_rec n x5 a)
  | a_SSigma psi A B => a_SSigma psi (close_tm_wrt_tm_rec n x5 A) (close_tm_wrt_tm_rec (S n) x5 B)
  | a_SPair a psi b => a_SPair (close_tm_wrt_tm_rec n x5 a) psi (close_tm_wrt_tm_rec n x5 b)
  | a_Proj1 psi a => a_Proj1 psi (close_tm_wrt_tm_rec n x5 a)
  | a_Proj2 psi a => a_Proj2 psi (close_tm_wrt_tm_rec n x5 a)
  | a_Bool => a_Bool
  | a_True => a_True
  | a_False => a_False
  | a_If a b0 b1 => a_If (close_tm_wrt_tm_rec n x5 a) (close_tm_wrt_tm_rec n x5 b0) (close_tm_wrt_tm_rec n x5 b1)
  end.

Definition close_tm_wrt_tm (x1 : tmvar) (a1 : tm) := close_tm_wrt_tm_rec 0 x1 a1.

Fixpoint hs1_lc_at (n : nat) (a : tm) {struct a} : Prop :=
  match a with
  | a_TyUnit => True
  | a_TmUnit => True
  | a_Pi psi A B => hs1_lc_at n A /\ hs1_lc_at (S n) B
  | a_Abs psi A a => hs1_lc_at n A /\ hs1_lc_at (S n) a
  | a_App a psi b => hs1_lc_at n a /\ hs1_lc_at n b
  | a_Type s => True
  | a_Var_b m => (m < n)%nat
  | a_Var_f x => True
  | a_CEq psi a b psi0 A => hs1_lc_at n a /\ hs1_lc_at n b /\ hs1_lc_at n A
  | a_Refl => True
  | a_Transp a b => hs1_lc_at n a /\ hs1_lc_at n b
  | a_T psi A => hs1_lc_at n A
  | a_Box psi a => hs1_lc_at n a
  | a_Unbox psi a => hs1_lc_at n a
  | a_SSigma psi A B => hs1_lc_at n A /\ hs1_lc_at (S n) B
  | a_SPair a psi b => hs1_lc_at n a /\ hs1_lc_at n b
  | a_Proj1 psi a => hs1_lc_at n a
  | a_Proj2 psi a => hs1_lc_at n a
  | a_Bool => True
  | a_True => True
  | a_False => True
  | a_If a b0 b1 => hs1_lc_at n a /\ hs1_lc_at n b0 /\ hs1_lc_at n b1
  end.

Fixpoint hs1_size (a : tm) : nat :=
  match a with
  | a_Pi psi A B => S (hs1_size A + hs1_size B)
  | a_Abs psi A a => S (hs1_size A + hs1_size a)
  | a_App a psi b => S (hs1_size a + hs1_size b)
  | a_CEq psi a b psi0 A => S (hs1_size a + hs1_size b + hs1_size A)
  | a_Transp a b => S (hs1_size a + hs1_size b)
  | a_T psi A => S (hs1_size A)
  | a_Box psi a => S (hs1_size a)
  | a_Unbox psi a => S (hs1_size a)
  | a_SSigma psi A B => S (hs1_size A + hs1_size B)
  | a_SPair a psi b => S (hs1_size a + hs1_size b)
  | a_Proj1 psi a => S (hs1_size a)
  | a_Proj2 psi a => S (hs1_size a)
  | a_If a b0 b1 => S (hs1_size a + hs1_size b0 + hs1_size b1)
  | _ => 1
  end.

Ltac hs1_dc :=
  repeat match goal with H : _ /\ _ |- _ => destruct H end.

Lemma hs1_size_open : forall t k x, hs1_size (open_tm_wrt_tm_rec k (a_Var_f x) t) = hs1_size t.
Proof.
  induction t; intros; simpl; try reflexivity; try (rewrite ?IHt1 ?IHt2 ?IHt3 ?IHt; reflexivity).
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; reflexivity.
Qed.

Lemma hs1_lc_at_S : forall t n, hs1_lc_at n t -> hs1_lc_at (S n) t.
Proof.
  induction t; intros; simpl in *; hs1_dc; try (repeat split; eauto; fail); try exact I.
  all: try lia.
Qed.

Lemma hs1_lc_at_open_var : forall t k n x, (k <= n)%nat -> hs1_lc_at n (open_tm_wrt_tm_rec k (a_Var_f x) t) -> hs1_lc_at (S n) t.
Proof.
  induction t; intros; simpl in *; hs1_dc; try (repeat split; try eapply IHt; try eapply IHt1; try eapply IHt2; try eapply IHt3; try eassumption; try lia; fail); try exact I.
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl in *; lia.
Qed.

Lemma hs1_lc_at_open : forall t n u, hs1_lc_at (S n) t -> hs1_lc_at n u -> hs1_lc_at n (open_tm_wrt_tm_rec n u t).
Proof.
  intros t. induction t; intros n0 u H Hu; simpl in *; hs1_dc; try (repeat split; eauto using hs1_lc_at_S; fail); try exact I.
  - destruct (lt_eq_lt_dec n n0) as [[?|?]|?]; simpl in *; try lia; auto.
Qed.

Lemma hs1_lc_tm_at : forall t, lc_tm t -> hs1_lc_at 0 t.
Proof.
  intros t H; induction H; simpl; try exact I; try (repeat split; auto; fail);
  (split; [auto|]; destruct (atom_fresh empty) as [x _]; eapply hs1_lc_at_open_var with (k:=0) (x:=x); [lia|]; apply H1).
Qed.

Lemma hs1_at_lc_tm : forall m t, (hs1_size t <= m)%nat -> hs1_lc_at 0 t -> lc_tm t.
Proof.
  induction m; intros t Hs H.
  - destruct t; simpl in *; lia.
  - destruct t; simpl in Hs, H; hs1_dc; try (exfalso; lia); try constructor;
    first [ (intro x; eapply IHm; [rewrite hs1_size_open; lia | apply hs1_lc_at_open; [assumption | exact I]])
          | (eapply IHm; [lia | assumption]) ].
Qed.

Lemma hs1_at_lc : forall t, hs1_lc_at 0 t -> lc_tm t.
Proof. intros; eapply hs1_at_lc_tm; eauto. Qed.

Lemma hs1_open_rec_at : forall t n k u, (n <= k)%nat -> hs1_lc_at n t -> open_tm_wrt_tm_rec k u t = t.
Proof.
  induction t; intros; simpl in *; hs1_dc; try reflexivity;
  try (f_equal; eauto with arith; fail).
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; try lia; reflexivity.
Qed.

Lemma s1_open_lc : forall t u, lc_tm t -> open_tm_wrt_tm t u = t.
Proof.
  intros. apply hs1_open_rec_at with (n:=0); [lia|]. apply hs1_lc_tm_at; auto.
Qed.

Lemma s1_subst_fresh : forall t u x, x `notin` fv_tm_tm_tm t -> subst_tm_tm u x t = t.
Proof.
  induction t; intros; simpl in *; try reflexivity; try (f_equal; auto; fail).
  destruct (x == x0); [subst; fsetdec | reflexivity].
Qed.

Lemma hs1_fv_open_upper : forall t k u, fv_tm_tm_tm (open_tm_wrt_tm_rec k u t) [<=] fv_tm_tm_tm t `union` fv_tm_tm_tm u.
Proof.
  induction t; intros; simpl; try fsetdec;
  try (repeat match goal with H : forall k u, _ |- _ => specialize (H k u) end; fsetdec).
  all: try (pose proof (IHt2 (S k) u); pose proof (IHt1 k u); fsetdec).
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; fsetdec.
Qed.

Lemma s1_fv_open_upper : forall t u, fv_tm_tm_tm (open_tm_wrt_tm t u) [<=] fv_tm_tm_tm t `union` fv_tm_tm_tm u.
Proof. intros; apply hs1_fv_open_upper. Qed.

Lemma hs1_fv_open_lower : forall t k u, fv_tm_tm_tm t [<=] fv_tm_tm_tm (open_tm_wrt_tm_rec k u t).
Proof.
  induction t; intros; simpl; try fsetdec;
  try (repeat match goal with H : forall k u, _ |- _ => specialize (H k u) end; fsetdec).
  all: try (pose proof (IHt2 (S k) u); pose proof (IHt1 k u); fsetdec).
Qed.

Lemma s1_fv_open_lower : forall t u, fv_tm_tm_tm t [<=] fv_tm_tm_tm (open_tm_wrt_tm t u).
Proof. intros; apply hs1_fv_open_lower. Qed.

Lemma s1_fv_subst_upper : forall t u x, fv_tm_tm_tm (subst_tm_tm u x t) [<=] fv_tm_tm_tm u `union` remove x (fv_tm_tm_tm t).
Proof.
  induction t; intros; simpl; try fsetdec;
  try (repeat match goal with H : forall u x, _ |- _ => specialize (H u x) end; fsetdec).
  destruct (x == x0); simpl; fsetdec.
Qed.

Lemma hs1_subst_open_rec : forall t k v u x, lc_tm u -> subst_tm_tm u x (open_tm_wrt_tm_rec k v t) = open_tm_wrt_tm_rec k (subst_tm_tm u x v) (subst_tm_tm u x t).
Proof.
  induction t; intros; simpl; try reflexivity; try (f_equal; auto; fail).
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; reflexivity.
  - destruct (x == x0); simpl; [symmetry; apply hs1_open_rec_at with (n:=0); [lia | apply hs1_lc_tm_at; auto] | reflexivity].
Qed.

Lemma s1_subst_open : forall t v u x, lc_tm u -> subst_tm_tm u x (open_tm_wrt_tm t v) = open_tm_wrt_tm (subst_tm_tm u x t) (subst_tm_tm u x v).
Proof. intros; apply hs1_subst_open_rec; auto. Qed.

Lemma s1_subst_open_var : forall t u x y, x <> y -> lc_tm u -> open_tm_wrt_tm (subst_tm_tm u x t) (a_Var_f y) = subst_tm_tm u x (open_tm_wrt_tm t (a_Var_f y)).
Proof.
  intros. rewrite s1_subst_open; auto. simpl. destruct (y == x); [congruence|reflexivity].
Qed.

Lemma hs1_eqx : forall (x : tmvar) (a b : tm), (if (x == x) then a else b) = a.
Proof. intros. destruct (x == x); [reflexivity | congruence]. Qed.

Lemma hs1_subst_intro_rec : forall t k u x, x `notin` fv_tm_tm_tm t -> open_tm_wrt_tm_rec k u t = subst_tm_tm u x (open_tm_wrt_tm_rec k (a_Var_f x) t).
Proof.
  induction t; intros; simpl in *; try reflexivity; try (f_equal; auto; fail).
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; try reflexivity.
    rewrite hs1_eqx; reflexivity.
  - destruct (x == x0); simpl; [subst; fsetdec | reflexivity].
Qed.

Lemma s1_subst_intro : forall t u x, x `notin` fv_tm_tm_tm t -> open_tm_wrt_tm t u = subst_tm_tm u x (open_tm_wrt_tm t (a_Var_f x)).
Proof. intros; apply hs1_subst_intro_rec; auto. Qed.

Lemma hs1_lc_at_subst : forall t n u x, hs1_lc_at n t -> hs1_lc_at n u -> hs1_lc_at n (subst_tm_tm u x t).
Proof.
  induction t; intros; simpl in *; hs1_dc; try (repeat split; eauto using hs1_lc_at_S; fail); try exact I.
  all: destruct (x == x0); simpl; [assumption | exact I].
Qed.

Lemma s1_lc_subst : forall t u x, lc_tm t -> lc_tm u -> lc_tm (subst_tm_tm u x t).
Proof.
  intros. apply hs1_at_lc. apply hs1_lc_at_subst; apply hs1_lc_tm_at; auto.
Qed.

Lemma s1_lc_body_all : forall t x, x `notin` fv_tm_tm_tm t -> lc_tm (open_tm_wrt_tm t (a_Var_f x)) -> forall y, lc_tm (open_tm_wrt_tm t (a_Var_f y)).
Proof.
  intros. apply hs1_at_lc. eapply hs1_lc_at_open; [|exact I].
  eapply hs1_lc_at_open_var with (k:=0) (x:=x); [lia|]. apply hs1_lc_tm_at; auto.
Qed.

Lemma s1_lc_open : forall t u x, x `notin` fv_tm_tm_tm t -> lc_tm (open_tm_wrt_tm t (a_Var_f x)) -> lc_tm u -> lc_tm (open_tm_wrt_tm t u).
Proof.
  intros. apply hs1_at_lc. apply hs1_lc_at_open; [|apply hs1_lc_tm_at; auto].
  eapply hs1_lc_at_open_var with (k:=0) (x:=x); [lia|]. apply hs1_lc_tm_at; auto.
Qed.

Lemma hs1_close_open_rec : forall t n k x, (n <= k)%nat -> hs1_lc_at n t -> open_tm_wrt_tm_rec k (a_Var_f x) (close_tm_wrt_tm_rec k x t) = t.
Proof.
  induction t; intros; simpl in *; hs1_dc; try reflexivity; try (f_equal; eauto with arith; fail).
  - destruct (lt_ge_dec n k); simpl.
    + destruct (lt_eq_lt_dec n k) as [[?|?]|?]; try lia; reflexivity.
    + lia.
  - destruct (x == x0); simpl.
    + subst. destruct (lt_eq_lt_dec k k) as [[?|?]|?]; try lia; reflexivity.
    + reflexivity.
Qed.

Lemma s1_close_open : forall t x, lc_tm t -> open_tm_wrt_tm (close_tm_wrt_tm x t) (a_Var_f x) = t.
Proof.
  intros. eapply hs1_close_open_rec with (n:=0); [lia|]. apply hs1_lc_tm_at; auto.
Qed.

Lemma hs1_fv_close_rec : forall t k x, fv_tm_tm_tm (close_tm_wrt_tm_rec k x t) [=] remove x (fv_tm_tm_tm t).
Proof.
  induction t; intros; simpl; try fsetdec;
  try (repeat match goal with H : forall k x, _ |- _ => specialize (H k x) end; fsetdec).
  all: try (pose proof (IHt2 (S k) x); pose proof (IHt1 k x); fsetdec).
  all: try (destruct (x == x0); simpl; fsetdec).
  all: try (match goal with |- context [lt_ge_dec ?a ?b] => destruct (lt_ge_dec a b); simpl; fsetdec end).
Qed.

Lemma s1_fv_close : forall t x, fv_tm_tm_tm (close_tm_wrt_tm x t) [=] remove x (fv_tm_tm_tm t).
Proof. intros; apply hs1_fv_close_rec. Qed.

Lemma hs1_subst_var_close_rec : forall t n k x y, (n <= k)%nat -> hs1_lc_at n t -> subst_tm_tm (a_Var_f y) x t = open_tm_wrt_tm_rec k (a_Var_f y) (close_tm_wrt_tm_rec k x t).
Proof.
  induction t; intros; simpl in *; hs1_dc; try reflexivity; try (f_equal; eauto with arith; fail).
  - destruct (lt_ge_dec n k); simpl.
    + destruct (lt_eq_lt_dec n k) as [[?|?]|?]; try lia; reflexivity.
    + lia.
  - destruct (x == x0); simpl.
    + destruct (lt_eq_lt_dec k k) as [[?|?]|?]; try lia; reflexivity.
    + reflexivity.
Qed.

Lemma s1_subst_var_close : forall t x y, lc_tm t -> subst_tm_tm (a_Var_f y) x t = open_tm_wrt_tm (close_tm_wrt_tm x t) (a_Var_f y).
Proof.
  intros. eapply hs1_subst_var_close_rec with (n:=0); [lia|]. apply hs1_lc_tm_at; auto.
Qed.

Lemma hs1_subst_comm_var : forall (z x y : tmvar) u v, x <> y -> y `notin` fv_tm_tm_tm u ->
  subst_tm_tm u x (subst_tm_tm v y (a_Var_f z)) = subst_tm_tm (subst_tm_tm u x v) y (subst_tm_tm u x (a_Var_f z)).
Proof.
  intros. simpl.
  destruct (z == y) as [e|ne]; simpl.
  - subst z. destruct (y == x) as [e|ne]; [congruence|]. simpl. try rewrite hs1_eqx. reflexivity.
  - destruct (z == x) as [e|ne2]; simpl.
    + subst z. symmetry. apply s1_subst_fresh; auto.
    + destruct (z == y) as [e|ne3]; [congruence|reflexivity].
Qed.

Lemma s1_subst_comm_fresh : forall t u x y v, x <> y -> y `notin` fv_tm_tm_tm u -> lc_tm u -> lc_tm v ->
  subst_tm_tm u x (subst_tm_tm v y t) = subst_tm_tm (subst_tm_tm u x v) y (subst_tm_tm u x t).
Proof.
  induction t; intros; try (apply hs1_subst_comm_var; auto; fail); simpl; try reflexivity; try (f_equal; auto; fail).
Qed.

From Stdlib Require Import Lia.
(* ===================== PART 2: parallel reduction, confluence ===================== *)

Inductive Par : tm -> tm -> Prop :=
 | Par_TyUnit : Par a_TyUnit a_TyUnit
 | Par_TmUnit : Par a_TmUnit a_TmUnit
 | Par_Type : forall s, Par (a_Type s) (a_Type s)
 | Par_Var : forall x, Par (a_Var_f x) (a_Var_f x)
 | Par_Refl : Par a_Refl a_Refl
 | Par_Bool : Par a_Bool a_Bool
 | Par_True : Par a_True a_True
 | Par_False : Par a_False a_False
 | Par_Pi : forall L psi A A' B B',
     Par A A' ->
     (forall x, x \notin L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     Par (a_Pi psi A B) (a_Pi psi A' B')
 | Par_Abs : forall L psi A A' a a',
     Par A A' ->
     (forall x, x \notin L -> Par (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x))) ->
     Par (a_Abs psi A a) (a_Abs psi A' a')
 | Par_App : forall a a' psi b b',
     Par a a' -> Par b b' ->
     Par (a_App a psi b) (a_App a' psi b')
 | Par_AppAbs : forall L psi A A' a a' b b',
     Par A A' ->
     (forall x, x \notin L -> Par (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x))) ->
     Par b b' ->
     Par (a_App (a_Abs psi A a) psi b) (open_tm_wrt_tm a' b')
 | Par_CEq : forall psi a a' b b' psi0 A A',
     Par a a' -> Par b b' -> Par A A' ->
     Par (a_CEq psi a b psi0 A) (a_CEq psi a' b' psi0 A')
 | Par_Transp : forall a a' b b',
     Par a a' -> Par b b' ->
     Par (a_Transp a b) (a_Transp a' b')
 | Par_TranspRefl : forall b b',
     Par b b' ->
     Par (a_Transp a_Refl b) b'
 | Par_T : forall psi A A',
     Par A A' -> Par (a_T psi A) (a_T psi A')
 | Par_Box : forall psi a a',
     Par a a' -> Par (a_Box psi a) (a_Box psi a')
 | Par_Unbox : forall psi a a',
     Par a a' -> Par (a_Unbox psi a) (a_Unbox psi a')
 | Par_UnboxBox : forall psi a a',
     Par a a' -> Par (a_Unbox psi (a_Box psi a)) a'
 | Par_SSigma : forall L psi A A' B B',
     Par A A' ->
     (forall x, x \notin L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     Par (a_SSigma psi A B) (a_SSigma psi A' B')
 | Par_SPair : forall a a' psi b b',
     Par a a' -> Par b b' ->
     Par (a_SPair a psi b) (a_SPair a' psi b')
 | Par_Proj1 : forall psi a a',
     Par a a' -> Par (a_Proj1 psi a) (a_Proj1 psi a')
 | Par_Proj2 : forall psi a a',
     Par a a' -> Par (a_Proj2 psi a) (a_Proj2 psi a')
 | Par_Proj1Beta : forall psi a1 a1' a2 a2',
     Par a1 a1' -> Par a2 a2' ->
     Par (a_Proj1 psi (a_SPair a1 psi a2)) a1'
 | Par_Proj2Beta : forall psi a1 a1' a2 a2',
     Par a1 a1' -> Par a2 a2' ->
     Par (a_Proj2 psi (a_SPair a1 psi a2)) a2'
 | Par_If : forall a a' b0 b0' b1 b1',
     Par a a' -> Par b0 b0' -> Par b1 b1' ->
     Par (a_If a b0 b1) (a_If a' b0' b1')
 | Par_IfTrue : forall b0 b0' b1 b1',
     Par b0 b0' -> Par b1 b1' ->
     Par (a_If a_True b0 b1) b0'
 | Par_IfFalse : forall b0 b0' b1 b1',
     Par b0 b0' -> Par b1 b1' ->
     Par (a_If a_False b0 b1) b1'.

(* multi-step, only on locally closed terms *)
Inductive Pars : tm -> tm -> Prop :=
 | Pars_refl : forall a, lc_tm a -> Pars a a
 | Pars_step : forall a b c, Par a b -> Pars b c -> Pars a c.

Lemma hs2_lc_body : forall L B, (forall x, x \notin L -> lc_tm (open_tm_wrt_tm B (a_Var_f x))) ->
  forall y, lc_tm (open_tm_wrt_tm B (a_Var_f y)).
Proof.
  intros L B H y.
  pick fresh x for (L `union` fv_tm_tm_tm B).
  apply s1_lc_body_all with x; auto.
Qed.

Lemma s2_Par_lc_l : forall a b, Par a b -> lc_tm a.
Proof.
  intros a b H. induction H; eauto 6 using hs2_lc_body, lc_tm.
Qed.

Lemma s2_Par_lc_r : forall a b, Par a b -> lc_tm b.
Proof.
  intros a b H. induction H; try solve [eauto 6 using hs2_lc_body, lc_tm].
  pick fresh x for (L `union` fv_tm_tm_tm a').
  apply s1_lc_open with x; auto.
Qed.

Lemma s2_Par_refl : forall a, lc_tm a -> Par a a.
Proof.
  intros a H. induction H;
    first [ apply Par_Pi with (L := empty); auto; fail
          | apply Par_Abs with (L := empty); auto; fail
          | apply Par_SSigma with (L := empty); auto; fail
          | econstructor; eauto ].
Qed.

Lemma s2_Par_subst : forall a a' b b' x, Par a a' -> Par b b' ->
  Par (subst_tm_tm b x a) (subst_tm_tm b' x a').
Proof.
  intros a a' b b' x H Hb.
  assert (Hlc : lc_tm b) by (eapply s2_Par_lc_l; eauto).
  assert (Hlc' : lc_tm b') by (eapply s2_Par_lc_r; eauto).
  induction H; simpl; try solve [econstructor; eauto].
  - destruct (x0 == x); auto. constructor.
  - apply Par_Pi with (L := L `union` singleton x); auto.
    intros y Hy. rewrite s1_subst_open_var; auto. rewrite s1_subst_open_var; auto.
  - apply Par_Abs with (L := L `union` singleton x); auto.
    intros y Hy. rewrite s1_subst_open_var; auto. rewrite s1_subst_open_var; auto.
  - rewrite s1_subst_open; auto.
    apply Par_AppAbs with (L := L `union` singleton x) (A' := subst_tm_tm b' x A'); auto.
    intros y Hy. rewrite s1_subst_open_var; auto. rewrite s1_subst_open_var; auto.
  - apply Par_SSigma with (L := L `union` singleton x); auto.
    intros y Hy. rewrite s1_subst_open_var; auto. rewrite s1_subst_open_var; auto.
Qed.

Lemma s2_Par_open_body : forall L a a' b b',
  (forall x, x \notin L -> Par (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x))) ->
  Par b b' -> Par (open_tm_wrt_tm a b) (open_tm_wrt_tm a' b').
Proof.
  intros L a a' b b' H Hb.
  pick fresh x for (L `union` fv_tm_tm_tm a `union` fv_tm_tm_tm a').
  rewrite (s1_subst_intro a b x); [|auto].
  rewrite (s1_subst_intro a' b' x); [|auto].
  apply s2_Par_subst; auto.
Qed.

Lemma hs2_lc_open_inv : forall B A psi, lc_tm (a_Abs psi A B) -> forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x)).
Proof. intros B A psi H x. inversion H; auto. Qed.

Lemma s2_Red_Par : forall a b, Red a b -> Par a b.
Proof.
  intros a b H. induction H.
  - constructor; auto using s2_Par_refl.
  - inversion H0; subst.
    apply Par_AppAbs with (L := empty) (A' := A); auto using s2_Par_refl.
  - constructor; auto using s2_Par_refl.
  - constructor; auto using s2_Par_refl.
  - constructor; auto.
  - constructor; auto using s2_Par_refl.
  - constructor; auto.
  - constructor; auto.
  - apply Par_Proj1Beta with (a2' := a2); auto using s2_Par_refl.
  - apply Par_Proj2Beta with (a1' := a1); auto using s2_Par_refl.
  - constructor; auto using s2_Par_refl.
  - apply Par_IfTrue with (b1' := b1); auto using s2_Par_refl.
  - apply Par_IfFalse with (b0' := b0); auto using s2_Par_refl.
Qed.

Lemma s2_Pars_lc_l : forall a b, Pars a b -> lc_tm a.
Proof. intros a b H. induction H; auto. eapply s2_Par_lc_l; eauto. Qed.
Lemma s2_Pars_lc_r : forall a b, Pars a b -> lc_tm b.
Proof. intros a b H. induction H; auto. Qed.
Lemma s2_Par_Pars : forall a b, Par a b -> Pars a b.
Proof. intros a b H. econstructor; eauto. constructor. eapply s2_Par_lc_r; eauto. Qed.
Lemma s2_Pars_trans : forall a b c, Pars a b -> Pars b c -> Pars a c.
Proof. intros a b c H. induction H; intros; auto. econstructor; eauto. Qed.

Lemma hs2_Pars_subst_r : forall a b b' x, lc_tm a -> Pars b b' ->
  Pars (subst_tm_tm b x a) (subst_tm_tm b' x a).
Proof.
  intros a b b' x Ha H. induction H.
  - constructor. apply s1_lc_subst; auto.
  - econstructor; [|exact IHPars].
    apply s2_Par_subst; auto using s2_Par_refl.
Qed.

Lemma hs2_Pars_subst_l : forall a a' b x, Pars a a' -> lc_tm b ->
  Pars (subst_tm_tm b x a) (subst_tm_tm b x a').
Proof.
  intros a a' b x H Hb. induction H.
  - constructor. apply s1_lc_subst; auto.
  - econstructor; [|exact IHPars].
    apply s2_Par_subst; auto using s2_Par_refl.
Qed.

Lemma s2_Pars_subst : forall a a' b b' x, Pars a a' -> Pars b b' ->
  Pars (subst_tm_tm b x a) (subst_tm_tm b' x a').
Proof.
  intros a a' b b' x H Hb.
  eapply s2_Pars_trans.
  - apply hs2_Pars_subst_l; eauto using s2_Pars_lc_l.
  - apply hs2_Pars_subst_r; eauto using s2_Pars_lc_r.
Qed.

Lemma s2_Pars_open_body : forall L a a' b b',
  (forall x, x \notin L -> Pars (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x))) ->
  Pars b b' -> Pars (open_tm_wrt_tm a b) (open_tm_wrt_tm a' b').
Proof.
  intros L a a' b b' H Hb.
  pick fresh x for (L `union` fv_tm_tm_tm a `union` fv_tm_tm_tm a').
  rewrite (s1_subst_intro a b x); [|auto].
  rewrite (s1_subst_intro a' b' x); [|auto].
  apply s2_Pars_subst; auto.
Qed.

Lemma s2_Pars_body_exists : forall B x c, x `notin` fv_tm_tm_tm B ->
  Pars (open_tm_wrt_tm B (a_Var_f x)) c ->
  exists B', (forall y, Pars (open_tm_wrt_tm B (a_Var_f y)) (open_tm_wrt_tm B' (a_Var_f y))) /\
             c = open_tm_wrt_tm B' (a_Var_f x) /\ x `notin` fv_tm_tm_tm B'.
Proof.
  intros B x c Hx H.
  assert (Hc : lc_tm c) by (eapply s2_Pars_lc_r; eauto).
  exists (close_tm_wrt_tm x c). split; [|split].
  - intros y.
    rewrite (s1_subst_intro B (a_Var_f y) x); auto.
    rewrite <- s1_subst_var_close; auto.
    apply s2_Pars_subst; auto. constructor; constructor.
  - rewrite s1_close_open; auto.
  - pose proof (s1_fv_close c x) as E. rewrite E. fsetdec.
Qed.

Lemma hs2_close_open_rec : forall t k (x : tmvar), x `notin` fv_tm_tm_tm t ->
  close_tm_wrt_tm_rec k x (open_tm_wrt_tm_rec k (a_Var_f x) t) = t.
Proof.
  induction t; intros k z Hx; simpl in Hx |- *; try reflexivity;
    try (destruct_notin; f_equal; auto; fail).
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?].
    + simpl. destruct (lt_ge_dec n k); [reflexivity | lia].
    + subst. simpl. destruct (z == z); [reflexivity | congruence].
    + simpl. destruct (lt_ge_dec (n-1) k); [lia | simpl; f_equal; lia].
  - destruct (x == z).
    + subst. exfalso. apply Hx. fsetdec.
    + simpl. destruct (x == z); [congruence | reflexivity].
Qed.

Lemma hs2_close_open_var : forall t x, x `notin` fv_tm_tm_tm t ->
  close_tm_wrt_tm x (open_tm_wrt_tm t (a_Var_f x)) = t.
Proof. intros. apply hs2_close_open_rec; auto. Qed.

Lemma hs2_open_inj : forall B B' x, x `notin` fv_tm_tm_tm B -> x `notin` fv_tm_tm_tm B' ->
  open_tm_wrt_tm B (a_Var_f x) = open_tm_wrt_tm B' (a_Var_f x) -> B = B'.
Proof.
  intros B B' x H1 H2 E.
  rewrite <- (hs2_close_open_var B x H1), <- (hs2_close_open_var B' x H2), E. reflexivity.
Qed.

Lemma hs2_Par_body_exists : forall B x c, x `notin` fv_tm_tm_tm B ->
  Par (open_tm_wrt_tm B (a_Var_f x)) c ->
  exists B', (forall y, Par (open_tm_wrt_tm B (a_Var_f y)) (open_tm_wrt_tm B' (a_Var_f y))) /\
             c = open_tm_wrt_tm B' (a_Var_f x) /\ x `notin` fv_tm_tm_tm B'.
Proof.
  intros B x c Hx H.
  assert (Hc : lc_tm c) by (eapply s2_Par_lc_r; eauto).
  exists (close_tm_wrt_tm x c). split; [|split].
  - intros y.
    rewrite (s1_subst_intro B (a_Var_f y) x); auto.
    rewrite <- s1_subst_var_close; auto.
    apply s2_Par_subst; auto. constructor.
  - rewrite s1_close_open; auto.
  - pose proof (s1_fv_close c x) as E. rewrite E. fsetdec.
Qed.

(* uniform body chains *)
Inductive hs2_PB : tm -> tm -> Prop :=
  | hs2_PB_refl : forall B, (forall y, lc_tm (open_tm_wrt_tm B (a_Var_f y))) -> hs2_PB B B
  | hs2_PB_step : forall B B1 B2, (forall y, Par (open_tm_wrt_tm B (a_Var_f y)) (open_tm_wrt_tm B1 (a_Var_f y))) ->
      hs2_PB B1 B2 -> hs2_PB B B2.

Lemma hs2_PB_lc : forall B B', hs2_PB B B' -> forall y, lc_tm (open_tm_wrt_tm B (a_Var_f y)).
Proof.
  intros B B' H. induction H; auto.
  intros y. eapply s2_Par_lc_l; eauto.
Qed.

Lemma hs2_PB_lc_r : forall B B', hs2_PB B B' -> forall y, lc_tm (open_tm_wrt_tm B' (a_Var_f y)).
Proof.
  intros B B' H. induction H; auto.
Qed.

Lemma hs2_PB_of_Pars : forall b c, Pars b c -> forall x B, b = open_tm_wrt_tm B (a_Var_f x) ->
  x `notin` fv_tm_tm_tm B ->
  exists B', hs2_PB B B' /\ c = open_tm_wrt_tm B' (a_Var_f x) /\ x `notin` fv_tm_tm_tm B'.
Proof.
  intros b c H. induction H; intros x B E Hx; subst.
  - exists B. split; [|split]; auto.
    constructor. apply s1_lc_body_all with x; auto.
  - destruct (hs2_Par_body_exists B x b Hx H) as [B1 [H1 [H2 H3]]].
    destruct (IHPars x B1 H2 H3) as [B' [H4 [H5 H6]]].
    exists B'. split; [|split]; auto.
    econstructor; eauto.
Qed.

Lemma hs2_PB_gen : forall (mk : tm -> tm -> tm),
  (forall A A' B B', Par A A' -> (forall y, Par (open_tm_wrt_tm B (a_Var_f y)) (open_tm_wrt_tm B' (a_Var_f y))) ->
     Par (mk A B) (mk A' B')) ->
  (forall A B, lc_tm A -> (forall y, lc_tm (open_tm_wrt_tm B (a_Var_f y))) -> lc_tm (mk A B)) ->
  forall A A' B B', Pars A A' -> hs2_PB B B' -> Pars (mk A B) (mk A' B').
Proof.
  intros mk Hpar Hlc A A' B B' HA HB.
  assert (HlcB := hs2_PB_lc _ _ HB).
  eapply s2_Pars_trans.
  - clear HB. induction HA.
    + constructor. auto.
    + econstructor; [|exact IHHA].
      apply Hpar; auto. intros y. apply s2_Par_refl; auto.
  - assert (HlcA' := s2_Pars_lc_r _ _ HA). clear HA HlcB.
    induction HB.
    + constructor. auto.
    + econstructor; [|exact IHHB].
      apply Hpar; auto. apply s2_Par_refl; auto.
Qed.

Lemma hs2_Pars_binder : forall (mk : tm -> tm -> tm),
  (forall A A' B B', Par A A' -> (forall y, Par (open_tm_wrt_tm B (a_Var_f y)) (open_tm_wrt_tm B' (a_Var_f y))) ->
     Par (mk A B) (mk A' B')) ->
  (forall A B, lc_tm A -> (forall y, lc_tm (open_tm_wrt_tm B (a_Var_f y))) -> lc_tm (mk A B)) ->
  forall L A A' B B', Pars A A' ->
  (forall x, x \notin L -> Pars (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
  Pars (mk A B) (mk A' B').
Proof.
  intros mk Hpar Hlc L A A' B B' HA HB.
  pick fresh x for (L `union` fv_tm_tm_tm B `union` fv_tm_tm_tm B').
  destruct (hs2_PB_of_Pars _ _ (HB x ltac:(auto)) x B eq_refl ltac:(auto)) as [B1 [H1 [H2 H3]]].
  assert (B1 = B') by (apply hs2_open_inj with x; auto). subst B1.
  eapply hs2_PB_gen; eauto.
Qed.

Lemma s2_Pars_Pi : forall L psi A A' B B', Pars A A' ->
  (forall x, x \notin L -> Pars (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
  Pars (a_Pi psi A B) (a_Pi psi A' B').
Proof.
  intros. eapply (hs2_Pars_binder (fun A B => a_Pi psi A B)); eauto.
  - intros. apply Par_Pi with (L := empty); auto.
  - intros. constructor; auto.
Qed.
Lemma s2_Pars_Abs : forall L psi A A' a a', Pars A A' ->
  (forall x, x \notin L -> Pars (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x))) ->
  Pars (a_Abs psi A a) (a_Abs psi A' a').
Proof.
  intros. eapply (hs2_Pars_binder (fun A B => a_Abs psi A B)); eauto.
  - intros. apply Par_Abs with (L := empty); auto.
  - intros. constructor; auto.
Qed.
Lemma s2_Pars_SSigma : forall L psi A A' B B', Pars A A' ->
  (forall x, x \notin L -> Pars (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
  Pars (a_SSigma psi A B) (a_SSigma psi A' B').
Proof.
  intros. eapply (hs2_Pars_binder (fun A B => a_SSigma psi A B)); eauto.
  - intros. apply Par_SSigma with (L := empty); auto.
  - intros. constructor; auto.
Qed.

Lemma hs2_cong1 : forall (f : tm -> tm),
  (forall a, lc_tm a -> lc_tm (f a)) ->
  (forall a a', Par a a' -> Par (f a) (f a')) ->
  forall a a', Pars a a' -> Pars (f a) (f a').
Proof.
  intros f Hlc Hpar a a' H. induction H.
  - constructor. auto.
  - econstructor; eauto.
Qed.

Lemma hs2_cong2 : forall (f : tm -> tm -> tm),
  (forall a b, lc_tm a -> lc_tm b -> lc_tm (f a b)) ->
  (forall a a' b b', Par a a' -> Par b b' -> Par (f a b) (f a' b')) ->
  forall a a' b b', Pars a a' -> Pars b b' -> Pars (f a b) (f a' b').
Proof.
  intros f Hlc Hpar a a' b b' Ha Hb.
  assert (lc_tm b) by (eapply s2_Pars_lc_l; eauto).
  assert (lc_tm a') by (eapply s2_Pars_lc_r; eauto).
  eapply s2_Pars_trans.
  - apply (hs2_cong1 (fun x => f x b)); simpl; eauto using s2_Par_refl.
  - apply (hs2_cong1 (fun y => f a' y)); simpl; eauto using s2_Par_refl.
Qed.

Lemma hs2_cong3 : forall (f : tm -> tm -> tm -> tm),
  (forall a b c, lc_tm a -> lc_tm b -> lc_tm c -> lc_tm (f a b c)) ->
  (forall a a' b b' c c', Par a a' -> Par b b' -> Par c c' -> Par (f a b c) (f a' b' c')) ->
  forall a a' b b' c c', Pars a a' -> Pars b b' -> Pars c c' -> Pars (f a b c) (f a' b' c').
Proof.
  intros f Hlc Hpar a a' b b' c c' Ha Hb Hc.
  assert (lc_tm c) by (eapply s2_Pars_lc_l; eauto).
  assert (lc_tm a') by (eapply s2_Pars_lc_r; eauto).
  assert (lc_tm b') by (eapply s2_Pars_lc_r; eauto).
  eapply s2_Pars_trans.
  - apply (hs2_cong2 (fun x y => f x y c)); simpl; eauto using s2_Par_refl.
  - apply (hs2_cong1 (fun z => f a' b' z)); simpl; eauto using s2_Par_refl.
Qed.

Lemma s2_Pars_App : forall a a' psi b b', Pars a a' -> Pars b b' -> Pars (a_App a psi b) (a_App a' psi b').
Proof.
  intros. apply (hs2_cong2 (fun a b => a_App a psi b)); auto.
  - intros. constructor; auto.
  - intros. constructor; auto.
Qed.
Lemma s2_Pars_CEq : forall psi a a' b b' psi0 A A', Pars a a' -> Pars b b' -> Pars A A' ->
  Pars (a_CEq psi a b psi0 A) (a_CEq psi a' b' psi0 A').
Proof.
  intros. apply (hs2_cong3 (fun a b A => a_CEq psi a b psi0 A)); auto.
  - intros. constructor; auto.
  - intros. constructor; auto.
Qed.
Lemma s2_Pars_Transp : forall a a' b b', Pars a a' -> Pars b b' -> Pars (a_Transp a b) (a_Transp a' b').
Proof.
  intros. apply (hs2_cong2 (fun a b => a_Transp a b)); auto.
  - intros. constructor; auto.
  - intros. constructor; auto.
Qed.
Lemma s2_Pars_T : forall psi A A', Pars A A' -> Pars (a_T psi A) (a_T psi A').
Proof.
  intros. apply (hs2_cong1 (fun a => a_T psi a)); auto.
  - intros. constructor; auto.
  - intros. constructor; auto.
Qed.
Lemma s2_Pars_Box : forall psi a a', Pars a a' -> Pars (a_Box psi a) (a_Box psi a').
Proof.
  intros. apply (hs2_cong1 (fun a => a_Box psi a)); auto.
  - intros. constructor; auto.
  - intros. constructor; auto.
Qed.
Lemma s2_Pars_Unbox : forall psi a a', Pars a a' -> Pars (a_Unbox psi a) (a_Unbox psi a').
Proof.
  intros. apply (hs2_cong1 (fun a => a_Unbox psi a)); auto.
  - intros. constructor; auto.
  - intros. constructor; auto.
Qed.
Lemma s2_Pars_SPair : forall a a' psi b b', Pars a a' -> Pars b b' -> Pars (a_SPair a psi b) (a_SPair a' psi b').
Proof.
  intros. apply (hs2_cong2 (fun a b => a_SPair a psi b)); auto.
  - intros. constructor; auto.
  - intros. constructor; auto.
Qed.
Lemma s2_Pars_Proj1 : forall psi a a', Pars a a' -> Pars (a_Proj1 psi a) (a_Proj1 psi a').
Proof.
  intros. apply (hs2_cong1 (fun a => a_Proj1 psi a)); auto.
  - intros. constructor; auto.
  - intros. constructor; auto.
Qed.
Lemma s2_Pars_Proj2 : forall psi a a', Pars a a' -> Pars (a_Proj2 psi a) (a_Proj2 psi a').
Proof.
  intros. apply (hs2_cong1 (fun a => a_Proj2 psi a)); auto.
  - intros. constructor; auto.
  - intros. constructor; auto.
Qed.
Lemma s2_Pars_If : forall a a' b0 b0' b1 b1', Pars a a' -> Pars b0 b0' -> Pars b1 b1' ->
  Pars (a_If a b0 b1) (a_If a' b0' b1').
Proof.
  intros. apply (hs2_cong3 (fun a b c => a_If a b c)); auto.
  - intros. constructor; auto.
  - intros. constructor; auto.
Qed.

Lemma hs2_Par_Pi_inv : forall psi A B X, Par (a_Pi psi A B) X ->
  exists A' B' L, X = a_Pi psi A' B' /\ Par A A' /\
    (forall x, x \notin L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))).
Proof. intros psi A B X H. inversion H; subst. eauto 10. Qed.
Lemma hs2_Par_SSigma_inv : forall psi A B X, Par (a_SSigma psi A B) X ->
  exists A' B' L, X = a_SSigma psi A' B' /\ Par A A' /\
    (forall x, x \notin L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))).
Proof. intros psi A B X H. inversion H; subst. eauto 10. Qed.
Lemma hs2_Par_Abs_inv : forall psi A a X, Par (a_Abs psi A a) X ->
  exists A' a' L, X = a_Abs psi A' a' /\ Par A A' /\
    (forall x, x \notin L -> Par (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x))).
Proof. intros psi A B X H. inversion H; subst. eauto 10. Qed.

Lemma hs2_Pars_binder_inv : forall (mk : tm -> tm -> tm),
  (forall A B A' B' L, Par A A' ->
     (forall x, x \notin L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     Par (mk A B) (mk A' B')) ->
  (forall A B, lc_tm (mk A B) -> lc_tm A /\ (forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x)))) ->
  (forall A B X, Par (mk A B) X ->
     exists A' B' L, X = mk A' B' /\ Par A A' /\
       (forall x, x \notin L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)))) ->
  forall A B X, Pars (mk A B) X ->
  exists A' B' L, X = mk A' B' /\ Pars A A' /\
    (forall x, x \notin L -> Pars (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))).
Proof.
  intros mk Hpar Hlc Hinv A B X H.
  remember (mk A B) as t eqn:E. revert A B E.
  induction H; intros A0 B0 E; subst.
  - destruct (Hlc _ _ H) as [H1 H2].
    exists A0, B0, empty. split; [reflexivity|split].
    + constructor; auto.
    + intros x _. constructor; auto.
  - destruct (Hinv _ _ _ H) as [A1 [B1 [L1 [E1 [E2 E3]]]]]. subst.
    destruct (IHPars A1 B1 eq_refl) as [A' [B' [L' [F1 [F2 F3]]]]].
    exists A', B', (L1 `union` L'). split; [exact F1|split].
    + eapply Pars_step; eauto.
    + intros x Hx. eapply Pars_step; [apply E3 | apply F3]; auto.
Qed.

Lemma s2_Pars_Pi_inv : forall psi A B X, Pars (a_Pi psi A B) X ->
  exists A' B' L, X = a_Pi psi A' B' /\ Pars A A' /\
    (forall x, x \notin L -> Pars (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))).
Proof.
  intros psi A B X H.
  apply (hs2_Pars_binder_inv (fun A B => a_Pi psi A B)); auto.
  - intros. eapply Par_Pi; eauto.
  - intros. inversion H0; auto.
  - intros. apply hs2_Par_Pi_inv; auto.
Qed.
Lemma s2_Pars_SSigma_inv : forall psi A B X, Pars (a_SSigma psi A B) X ->
  exists A' B' L, X = a_SSigma psi A' B' /\ Pars A A' /\
    (forall x, x \notin L -> Pars (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))).
Proof.
  intros psi A B X H.
  apply (hs2_Pars_binder_inv (fun A B => a_SSigma psi A B)); auto.
  - intros. eapply Par_SSigma; eauto.
  - intros. inversion H0; auto.
  - intros. apply hs2_Par_SSigma_inv; auto.
Qed.
Lemma s2_Pars_Abs_inv : forall psi A a X, Pars (a_Abs psi A a) X ->
  exists A' a' L, X = a_Abs psi A' a' /\ Pars A A' /\
    (forall x, x \notin L -> Pars (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x))).
Proof.
  intros psi A B X H.
  apply (hs2_Pars_binder_inv (fun A B => a_Abs psi A B)); auto.
  - intros. eapply Par_Abs; eauto.
  - intros. inversion H0; auto.
  - intros. apply hs2_Par_Abs_inv; auto.
Qed.

Lemma s2_Pars_CEq_inv : forall psi a b psi0 A X, Pars (a_CEq psi a b psi0 A) X ->
  exists a' b' A', X = a_CEq psi a' b' psi0 A' /\ Pars a a' /\ Pars b b' /\ Pars A A'.
Proof.
  intros psi a b psi0 A X H.
  remember (a_CEq psi a b psi0 A) as t eqn:E. revert a b A E.
  induction H; intros a0 b0 A0 E; subst.
  - inversion H; subst. exists a0, b0, A0. repeat split; auto; constructor; auto.
  - inversion H; subst.
    destruct (IHPars _ _ _ eq_refl) as [na [nb [nA [F1 [F2 [F3 F4]]]]]].
    exists na, nb, nA. repeat split; auto; eapply Pars_step; eauto.
Qed.
Lemma s2_Pars_T_inv : forall psi A X, Pars (a_T psi A) X -> exists A', X = a_T psi A' /\ Pars A A'.
Proof.
  intros psi A X H.
  remember (a_T psi A) as t eqn:E. revert A E.
  induction H; intros A0 E; subst.
  - inversion H; subst. exists A0. split; auto; constructor; auto.
  - inversion H; subst.
    destruct (IHPars _ eq_refl) as [nA [F1 F2]].
    exists nA. split; auto; eapply Pars_step; eauto.
Qed.
Lemma s2_Pars_Box_inv : forall psi a X, Pars (a_Box psi a) X -> exists a', X = a_Box psi a' /\ Pars a a'.
Proof.
  intros psi A X H.
  remember (a_Box psi A) as t eqn:E. revert A E.
  induction H; intros A0 E; subst.
  - inversion H; subst. exists A0. split; auto; constructor; auto.
  - inversion H; subst.
    destruct (IHPars _ eq_refl) as [nA [F1 F2]].
    exists nA. split; auto; eapply Pars_step; eauto.
Qed.
Lemma s2_Pars_SPair_inv : forall a psi b X, Pars (a_SPair a psi b) X ->
  exists a' b', X = a_SPair a' psi b' /\ Pars a a' /\ Pars b b'.
Proof.
  intros a psi b X H.
  remember (a_SPair a psi b) as t eqn:E. revert a b E.
  induction H; intros a0 b0 E; subst.
  - inversion H; subst. exists a0, b0. repeat split; auto; constructor; auto.
  - inversion H; subst.
    destruct (IHPars _ _ eq_refl) as [na [nb [F1 [F2 F3]]]].
    exists na, nb. repeat split; auto; eapply Pars_step; eauto.
Qed.

Lemma hs2_Pars_const_inv : forall t X, Pars t X ->
  (forall Y, Par t Y -> Y = t) -> X = t.
Proof.
  intros t X H. induction H; intros Hc; auto.
  pose proof (Hc _ H) as E. subst. auto.
Qed.

Lemma s2_Pars_Type_inv : forall s X, Pars (a_Type s) X -> X = a_Type s.
Proof. intros. apply hs2_Pars_const_inv; auto. intros. inversion H0; auto. Qed.
Lemma s2_Pars_TyUnit_inv : forall X, Pars a_TyUnit X -> X = a_TyUnit.
Proof. intros. apply hs2_Pars_const_inv; auto. intros. inversion H0; auto. Qed.
Lemma s2_Pars_Bool_inv : forall X, Pars a_Bool X -> X = a_Bool.
Proof. intros. apply hs2_Pars_const_inv; auto. intros. inversion H0; auto. Qed.
Lemma s2_Pars_Refl_inv : forall X, Pars a_Refl X -> X = a_Refl.
Proof. intros. apply hs2_Pars_const_inv; auto. intros. inversion H0; auto. Qed.
Lemma s2_Pars_True_inv : forall X, Pars a_True X -> X = a_True.
Proof. intros. apply hs2_Pars_const_inv; auto. intros. inversion H0; auto. Qed.
Lemma s2_Pars_False_inv : forall X, Pars a_False X -> X = a_False.
Proof. intros. apply hs2_Pars_const_inv; auto. intros. inversion H0; auto. Qed.

(* ---------- complete developments (relational, cofinite) ---------- *)
Lemma hs2_grade_dec : forall p q : grade, p = q \/ p <> q.
Proof.
  intros p q. destruct (eqtype.eqP (x:=p) (y:=q)) as [E|E]; [left|right]; exact E.
Qed.

Inductive hs2_CD : tm -> tm -> Prop :=
 | hs2_CD_TyUnit : hs2_CD a_TyUnit a_TyUnit
 | hs2_CD_TmUnit : hs2_CD a_TmUnit a_TmUnit
 | hs2_CD_Type : forall s, hs2_CD (a_Type s) (a_Type s)
 | hs2_CD_Var : forall x, hs2_CD (a_Var_f x) (a_Var_f x)
 | hs2_CD_Refl : hs2_CD a_Refl a_Refl
 | hs2_CD_Bool : hs2_CD a_Bool a_Bool
 | hs2_CD_True : hs2_CD a_True a_True
 | hs2_CD_False : hs2_CD a_False a_False
 | hs2_CD_Pi : forall L psi A A' B B',
     hs2_CD A A' ->
     (forall x, x \notin L -> hs2_CD (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     hs2_CD (a_Pi psi A B) (a_Pi psi A' B')
 | hs2_CD_Abs : forall L psi A A' a a',
     hs2_CD A A' ->
     (forall x, x \notin L -> hs2_CD (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x))) ->
     hs2_CD (a_Abs psi A a) (a_Abs psi A' a')
 | hs2_CD_App : forall a a' psi b b',
     (forall A a0, a <> a_Abs psi A a0) ->
     hs2_CD a a' -> hs2_CD b b' ->
     hs2_CD (a_App a psi b) (a_App a' psi b')
 | hs2_CD_AppAbs : forall L psi A A' a a' b b',
     hs2_CD A A' ->
     (forall x, x \notin L -> hs2_CD (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x))) ->
     hs2_CD b b' ->
     hs2_CD (a_App (a_Abs psi A a) psi b) (open_tm_wrt_tm a' b')
 | hs2_CD_CEq : forall psi a a' b b' psi0 A A',
     hs2_CD a a' -> hs2_CD b b' -> hs2_CD A A' ->
     hs2_CD (a_CEq psi a b psi0 A) (a_CEq psi a' b' psi0 A')
 | hs2_CD_Transp : forall a a' b b',
     a <> a_Refl ->
     hs2_CD a a' -> hs2_CD b b' ->
     hs2_CD (a_Transp a b) (a_Transp a' b')
 | hs2_CD_TranspRefl : forall b b',
     hs2_CD b b' ->
     hs2_CD (a_Transp a_Refl b) b'
 | hs2_CD_T : forall psi A A',
     hs2_CD A A' -> hs2_CD (a_T psi A) (a_T psi A')
 | hs2_CD_Box : forall psi a a',
     hs2_CD a a' -> hs2_CD (a_Box psi a) (a_Box psi a')
 | hs2_CD_Unbox : forall psi a a',
     (forall a0, a <> a_Box psi a0) ->
     hs2_CD a a' -> hs2_CD (a_Unbox psi a) (a_Unbox psi a')
 | hs2_CD_UnboxBox : forall psi a a',
     hs2_CD a a' -> hs2_CD (a_Unbox psi (a_Box psi a)) a'
 | hs2_CD_SSigma : forall L psi A A' B B',
     hs2_CD A A' ->
     (forall x, x \notin L -> hs2_CD (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     hs2_CD (a_SSigma psi A B) (a_SSigma psi A' B')
 | hs2_CD_SPair : forall a a' psi b b',
     hs2_CD a a' -> hs2_CD b b' ->
     hs2_CD (a_SPair a psi b) (a_SPair a' psi b')
 | hs2_CD_Proj1 : forall psi a a',
     (forall a1 a2, a <> a_SPair a1 psi a2) ->
     hs2_CD a a' -> hs2_CD (a_Proj1 psi a) (a_Proj1 psi a')
 | hs2_CD_Proj2 : forall psi a a',
     (forall a1 a2, a <> a_SPair a1 psi a2) ->
     hs2_CD a a' -> hs2_CD (a_Proj2 psi a) (a_Proj2 psi a')
 | hs2_CD_Proj1Beta : forall psi a1 a1' a2 a2',
     hs2_CD a1 a1' -> hs2_CD a2 a2' ->
     hs2_CD (a_Proj1 psi (a_SPair a1 psi a2)) a1'
 | hs2_CD_Proj2Beta : forall psi a1 a1' a2 a2',
     hs2_CD a1 a1' -> hs2_CD a2 a2' ->
     hs2_CD (a_Proj2 psi (a_SPair a1 psi a2)) a2'
 | hs2_CD_If : forall a a' b0 b0' b1 b1',
     a <> a_True -> a <> a_False ->
     hs2_CD a a' -> hs2_CD b0 b0' -> hs2_CD b1 b1' ->
     hs2_CD (a_If a b0 b1) (a_If a' b0' b1')
 | hs2_CD_IfTrue : forall b0 b0' b1 b1',
     hs2_CD b0 b0' -> hs2_CD b1 b1' ->
     hs2_CD (a_If a_True b0 b1) b0'
 | hs2_CD_IfFalse : forall b0 b0' b1 b1',
     hs2_CD b0 b0' -> hs2_CD b1 b1' ->
     hs2_CD (a_If a_False b0 b1) b1'.

Lemma hs2_CD_Par : forall t u, hs2_CD t u -> Par t u.
Proof.
  intros t u H. induction H; try solve [econstructor; eauto].
Qed.

Ltac hs2_dvar :=
  match goal with H : context [if ?c then _ else _] |- _ => destruct c end.

Lemma hs2_nAbs : forall a psi y x, (forall A a0, a <> a_Abs psi A a0) ->
  forall A a0, subst_tm_tm (a_Var_f y) x a <> a_Abs psi A a0.
Proof.
  intros a psi y x H A a0 E.
  destruct a; simpl in E; try discriminate; try (hs2_dvar; discriminate).
  inversion E; subst. eapply H; reflexivity.
Qed.
Lemma hs2_nBox : forall a psi y x, (forall a0, a <> a_Box psi a0) ->
  forall a0, subst_tm_tm (a_Var_f y) x a <> a_Box psi a0.
Proof.
  intros a psi y x H a0 E.
  destruct a; simpl in E; try discriminate; try (hs2_dvar; discriminate).
  inversion E; subst. eapply H; reflexivity.
Qed.
Lemma hs2_nSPair : forall a psi y x, (forall a1 a2, a <> a_SPair a1 psi a2) ->
  forall a1 a2, subst_tm_tm (a_Var_f y) x a <> a_SPair a1 psi a2.
Proof.
  intros a psi y x H a1 a2 E.
  destruct a; simpl in E; try discriminate; try (hs2_dvar; discriminate).
  inversion E; subst. eapply H; reflexivity.
Qed.
Lemma hs2_nRefl : forall a y x, a <> a_Refl -> subst_tm_tm (a_Var_f y) x a <> a_Refl.
Proof.
  intros a y x H E.
  destruct a; simpl in E; try discriminate; try (hs2_dvar; discriminate).
  apply H; reflexivity.
Qed.
Lemma hs2_nTrue : forall a y x, a <> a_True -> subst_tm_tm (a_Var_f y) x a <> a_True.
Proof.
  intros a y x H E.
  destruct a; simpl in E; try discriminate; try (hs2_dvar; discriminate).
  apply H; reflexivity.
Qed.
Lemma hs2_nFalse : forall a y x, a <> a_False -> subst_tm_tm (a_Var_f y) x a <> a_False.
Proof.
  intros a y x H E.
  destruct a; simpl in E; try discriminate; try (hs2_dvar; discriminate).
  apply H; reflexivity.
Qed.

Ltac hs2_ren :=
  intros z Hz; rewrite s1_subst_open_var; [|fsetdec|constructor];
  rewrite s1_subst_open_var; [|fsetdec|constructor]; auto.

Lemma hs2_CD_rename : forall t u, hs2_CD t u -> forall x y,
  hs2_CD (subst_tm_tm (a_Var_f y) x t) (subst_tm_tm (a_Var_f y) x u).
Proof.
  intros t u H. induction H; intros x0 y; simpl;
    try solve [econstructor; eauto using hs2_nAbs, hs2_nBox, hs2_nSPair, hs2_nRefl, hs2_nTrue, hs2_nFalse].
  - destruct (x == x0); constructor.
  - apply hs2_CD_Pi with (L := L `union` singleton x0); auto. hs2_ren.
  - apply hs2_CD_Abs with (L := L `union` singleton x0); auto. hs2_ren.
  - rewrite s1_subst_open; [|constructor].
    apply hs2_CD_AppAbs with (L := L `union` singleton x0) (A' := subst_tm_tm (a_Var_f y) x0 A'); auto. hs2_ren.
  - apply hs2_CD_SSigma with (L := L `union` singleton x0); auto. hs2_ren.
Qed.

Lemma hs2_CD_Abs_inv : forall psi A a X, hs2_CD (a_Abs psi A a) X ->
  exists A' a' L, X = a_Abs psi A' a' /\ hs2_CD A A' /\
    (forall x, x \notin L -> hs2_CD (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x))).
Proof. intros psi A a X H. inversion H; subst. eauto 10. Qed.
Lemma hs2_CD_Box_inv : forall psi a X, hs2_CD (a_Box psi a) X ->
  exists a', X = a_Box psi a' /\ hs2_CD a a'.
Proof. intros psi a X H. inversion H; subst. eauto 10. Qed.
Lemma hs2_CD_SPair_inv : forall a psi b X, hs2_CD (a_SPair a psi b) X ->
  exists a' b', X = a_SPair a' psi b' /\ hs2_CD a a' /\ hs2_CD b b'.
Proof. intros a psi b X H. inversion H; subst. eauto 10. Qed.

Lemma hs2_CD_body_exists : forall B, (forall x, exists u, hs2_CD (open_tm_wrt_tm B (a_Var_f x)) u) ->
  exists B', forall y, hs2_CD (open_tm_wrt_tm B (a_Var_f y)) (open_tm_wrt_tm B' (a_Var_f y)).
Proof.
  intros B H.
  pick fresh x for (fv_tm_tm_tm B).
  destruct (H x) as [u Hu].
  assert (lc_tm u) by (eapply s2_Par_lc_r; apply hs2_CD_Par; eauto).
  exists (close_tm_wrt_tm x u). intros y.
  rewrite (s1_subst_intro B (a_Var_f y) x); [|auto].
  rewrite <- s1_subst_var_close; auto.
  apply hs2_CD_rename; auto.
Qed.

Lemma hs2_CD_total : forall t, lc_tm t -> exists u, hs2_CD t u.
Proof.
  intros t H. induction H.
  - eexists; constructor.
  - eexists; constructor.
  - destruct IHlc_tm as [A' HA]. destruct (hs2_CD_body_exists B H1) as [B' HB].
    exists (a_Pi psi A' B'). apply hs2_CD_Pi with (L := empty); auto.
  - destruct IHlc_tm as [A' HA]. destruct (hs2_CD_body_exists a H1) as [B' HB].
    exists (a_Abs psi A' B'). apply hs2_CD_Abs with (L := empty); auto.
  - destruct IHlc_tm1 as [a' Ha]. destruct IHlc_tm2 as [b' Hb].
    destruct a; try (eexists; apply hs2_CD_App; [intros ? ? E; discriminate E | eassumption | eassumption]; fail).



    match goal with |- context [a_App (a_Abs ?q _ _) ?p _] => destruct (hs2_grade_dec q p) as [E|E] end.
    + subst. destruct (hs2_CD_Abs_inv _ _ _ _ Ha) as [nA [na [nL [E1 [E2 E3]]]]]. subst.
      exists (open_tm_wrt_tm na b'). eapply hs2_CD_AppAbs; eauto.
    + eexists. apply hs2_CD_App; eauto.
      intros ? ? E'. inversion E'; congruence.
  - eexists; constructor.
  - eexists; constructor.
  - destruct IHlc_tm1 as [a' Ha]. destruct IHlc_tm2 as [b' Hb]. destruct IHlc_tm3 as [A' HA].
    eexists; constructor; eauto.
  - eexists; constructor.
  - destruct IHlc_tm1 as [a' Ha]. destruct IHlc_tm2 as [b' Hb].
    destruct a; try (eexists; apply hs2_CD_Transp;
      [intros E; discriminate E | eassumption | eassumption]; fail).
    exists b'. constructor; auto.
  - destruct IHlc_tm as [A' HA]. eexists; constructor; eauto.
  - destruct IHlc_tm as [A' HA]. eexists; constructor; eauto.
  - destruct IHlc_tm as [a' Ha].
    destruct a; try (eexists; apply hs2_CD_Unbox;
      [intros ? E; discriminate E | eassumption]; fail).
    match goal with |- context [a_Unbox ?p (a_Box ?q _)] => destruct (hs2_grade_dec q p) as [E|E] end.
    + subst. destruct (hs2_CD_Box_inv _ _ _ Ha) as [na [E1 E2]]. subst. exists na. constructor; auto.
    + eexists. apply hs2_CD_Unbox; eauto.
      intros ? E'. inversion E'; congruence.
  - destruct IHlc_tm as [A' HA]. destruct (hs2_CD_body_exists B H1) as [B' HB].
    exists (a_SSigma psi A' B'). apply hs2_CD_SSigma with (L := empty); auto.
  - destruct IHlc_tm1 as [a' Ha]. destruct IHlc_tm2 as [b' Hb].
    eexists; constructor; eauto.
  - destruct IHlc_tm as [a' Ha].
    destruct a; try (eexists; apply hs2_CD_Proj1;
      [intros ? ? E; discriminate E | eassumption]; fail).
    match goal with |- context [a_Proj1 ?p (a_SPair _ ?q _)] => destruct (hs2_grade_dec q p) as [E|E] end.
    + subst. destruct (hs2_CD_SPair_inv _ _ _ _ Ha) as [na [nb [E1 [E2 E3]]]]. subst. exists na. eapply hs2_CD_Proj1Beta; eauto.
    + eexists. apply hs2_CD_Proj1; eauto.
      intros ? ? E'. inversion E'; congruence.
  - destruct IHlc_tm as [a' Ha].
    destruct a; try (eexists; apply hs2_CD_Proj2;
      [intros ? ? E; discriminate E | eassumption]; fail).
    match goal with |- context [a_Proj2 ?p (a_SPair _ ?q _)] => destruct (hs2_grade_dec q p) as [E|E] end.
    + subst. destruct (hs2_CD_SPair_inv _ _ _ _ Ha) as [na [nb [E1 [E2 E3]]]]. subst. exists nb. eapply hs2_CD_Proj2Beta; eauto.
    + eexists. apply hs2_CD_Proj2; eauto.
      intros ? ? E'. inversion E'; congruence.
  - eexists; constructor.
  - eexists; constructor.
  - eexists; constructor.
  - destruct IHlc_tm1 as [a' Ha]. destruct IHlc_tm2 as [b0' Hb0]. destruct IHlc_tm3 as [b1' Hb1].
    destruct a; try (eexists; apply hs2_CD_If;
      [intros E; discriminate E | intros E; discriminate E | eassumption | eassumption | eassumption]; fail).
    + exists b0'. apply hs2_CD_IfTrue with (b1' := b1'); auto.
    + exists b1'. apply hs2_CD_IfFalse with (b0' := b0'); auto.
Qed.

Lemma hs2_Par_Box_inv : forall psi a X, Par (a_Box psi a) X -> exists a', X = a_Box psi a' /\ Par a a'.
Proof. intros psi a X H. inversion H; subst. eauto. Qed.
Lemma hs2_Par_SPair_inv : forall a psi b X, Par (a_SPair a psi b) X ->
  exists a' b', X = a_SPair a' psi b' /\ Par a a' /\ Par b b'.
Proof. intros a psi b X H. inversion H; subst. eauto. Qed.
Lemma hs2_Par_Refl_inv : forall X, Par a_Refl X -> X = a_Refl.
Proof. intros X H. inversion H; subst. auto. Qed.
Lemma hs2_Par_True_inv : forall X, Par a_True X -> X = a_True.
Proof. intros X H. inversion H; subst. auto. Qed.
Lemma hs2_Par_False_inv : forall X, Par a_False X -> X = a_False.
Proof. intros X H. inversion H; subst. auto. Qed.

Lemma hs2_AppAbs_case : forall psi A a a' b b' A2 a2 b2 L2,
  (forall u, hs2_CD (a_Abs psi A a) u -> Par a' u) ->
  Par (a_Abs psi A a) a' ->
  (forall u, hs2_CD b u -> Par b' u) ->
  hs2_CD A A2 -> (forall x, x \notin L2 -> hs2_CD (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a2 (a_Var_f x))) ->
  hs2_CD b b2 ->
  Par (a_App a' psi b') (open_tm_wrt_tm a2 b2).
Proof.
  intros psi A a a' b b' A2 a2 b2 L2 IH Hp IHb HA HB Hb.
  destruct (hs2_Par_Abs_inv _ _ _ _ Hp) as [A1 [a1 [L1 [E [HA1 HB1]]]]]. subst a'.
  pose proof (IH _ (hs2_CD_Abs L2 psi A A2 a a2 HA HB)) as H2.
  destruct (hs2_Par_Abs_inv _ _ _ _ H2) as [A3 [a3 [L3 [E3 [HA3 HB3]]]]].
  injection E3 as E4 E5. subst A3 a3.
  eapply Par_AppAbs with (L := L3); eauto.
Qed.

Lemma hs2_UnboxBox_case : forall psi a a' a2,
  Par (a_Box psi a) a' ->
  (forall u, hs2_CD (a_Box psi a) u -> Par a' u) ->
  hs2_CD a a2 -> Par (a_Unbox psi a') a2.
Proof.
  intros psi a a' a2 Hp IH HC.
  destruct (hs2_Par_Box_inv _ _ _ Hp) as [a1 [E Ha1]]. subst a'.
  pose proof (IH _ (hs2_CD_Box psi a a2 HC)) as H2.
  destruct (hs2_Par_Box_inv _ _ _ H2) as [a3 [E3 H3]].
  injection E3 as E4. subst a3.
  apply Par_UnboxBox. auto.
Qed.

Lemma hs2_Proj1_case : forall psi a1 a2 a' b1 b2,
  Par (a_SPair a1 psi a2) a' ->
  (forall u, hs2_CD (a_SPair a1 psi a2) u -> Par a' u) ->
  hs2_CD a1 b1 -> hs2_CD a2 b2 -> Par (a_Proj1 psi a') b1.
Proof.
  intros psi a1 a2 a' b1 b2 Hp IH H1 H2.
  destruct (hs2_Par_SPair_inv _ _ _ _ Hp) as [c1 [c2 [E [Hc1 Hc2]]]]. subst a'.
  pose proof (IH _ (hs2_CD_SPair a1 b1 psi a2 b2 H1 H2)) as H3.
  destruct (hs2_Par_SPair_inv _ _ _ _ H3) as [d1 [d2 [E3 [Hd1 Hd2]]]].
  injection E3 as E4 E5. subst d1 d2.
  eapply Par_Proj1Beta; eauto.
Qed.

Lemma hs2_Proj2_case : forall psi a1 a2 a' b1 b2,
  Par (a_SPair a1 psi a2) a' ->
  (forall u, hs2_CD (a_SPair a1 psi a2) u -> Par a' u) ->
  hs2_CD a1 b1 -> hs2_CD a2 b2 -> Par (a_Proj2 psi a') b2.
Proof.
  intros psi a1 a2 a' b1 b2 Hp IH H1 H2.
  destruct (hs2_Par_SPair_inv _ _ _ _ Hp) as [c1 [c2 [E [Hc1 Hc2]]]]. subst a'.
  pose proof (IH _ (hs2_CD_SPair a1 b1 psi a2 b2 H1 H2)) as H3.
  destruct (hs2_Par_SPair_inv _ _ _ _ H3) as [d1 [d2 [E3 [Hd1 Hd2]]]].
  injection E3 as E4 E5. subst d1 d2.
  eapply Par_Proj2Beta; eauto.
Qed.

Ltac hs2_contra :=
  first
  [ match goal with H : context [a_Abs ?p ?A ?a <> _] |- _ => exfalso; apply (H A a); reflexivity end
  | match goal with H : context [a_Box ?p ?a <> _] |- _ => exfalso; apply (H a); reflexivity end
  | match goal with H : context [a_SPair ?a ?p ?b <> _] |- _ => exfalso; apply (H a b); reflexivity end
  | match goal with H : a_Refl <> a_Refl |- _ => exfalso; apply H; reflexivity end
  | match goal with H : a_True <> a_True |- _ => exfalso; apply H; reflexivity end
  | match goal with H : a_False <> a_False |- _ => exfalso; apply H; reflexivity end ].

Ltac hs2_body_cases L :=
  match goal with HCB : forall x, x \notin ?L0 -> hs2_CD _ _ |- _ => 
    first [ apply Par_Pi with (L := L `union` L0) | apply Par_Abs with (L := L `union` L0)
          | apply Par_SSigma with (L := L `union` L0) ]
  end;
  [ eauto | intros x Hx; destruct_notin; eauto ].

Lemma hs2_Par_CD : forall t v, Par t v -> forall u, hs2_CD t u -> Par v u.
Proof.
  intros t v H. induction H; intros u Hcd.
  1-8: inversion Hcd; subst; constructor.
  - (* Pi *) inversion Hcd; subst. hs2_body_cases L.
  - (* Abs *) inversion Hcd; subst. hs2_body_cases L.
  - (* App *) inversion Hcd; subst.
    + constructor; eauto.
    + match goal with HCB : forall x, x \notin ?L0 -> hs2_CD _ _ |- _ => 
        eapply hs2_AppAbs_case with (L2 := L0) end; eauto.
  - (* AppAbs *) inversion Hcd; subst.
    + hs2_contra.
    + match goal with HCB : forall x, x \notin ?L0 -> hs2_CD _ _ |- _ =>
        apply s2_Par_open_body with (L := L `union` L0) end.
      * intros x Hx. destruct_notin. eauto.
      * eauto.
  - (* CEq *) inversion Hcd; subst. constructor; eauto.
  - (* Transp *) inversion Hcd; subst.
    + constructor; eauto.
    + match goal with H : Par a_Refl ?x |- _ => pose proof (hs2_Par_Refl_inv _ H); subst end.
      apply Par_TranspRefl; eauto.
  - (* TranspRefl *) inversion Hcd; subst.
    + hs2_contra.
    + eauto.
  - (* T *) inversion Hcd; subst. constructor; eauto.
  - (* Box *) inversion Hcd; subst. constructor; eauto.
  - (* Unbox *) inversion Hcd; subst.
    + constructor; eauto.
    + eapply hs2_UnboxBox_case; eauto.
  - (* UnboxBox *) inversion Hcd; subst.
    + hs2_contra.
    + eauto.
  - (* SSigma *) inversion Hcd; subst. hs2_body_cases L.
  - (* SPair *) inversion Hcd; subst. constructor; eauto.
  - (* Proj1 *) inversion Hcd; subst.
    + constructor; eauto.
    + eapply hs2_Proj1_case; eauto.
  - (* Proj2 *) inversion Hcd; subst.
    + constructor; eauto.
    + eapply hs2_Proj2_case; eauto.
  - (* Proj1Beta *) inversion Hcd; subst.
    + hs2_contra.
    + eauto.
  - (* Proj2Beta *) inversion Hcd; subst.
    + hs2_contra.
    + eauto.
  - (* If *) inversion Hcd; subst.
    + constructor; eauto.
    + match goal with H : Par a_True ?x |- _ => pose proof (hs2_Par_True_inv _ H); subst end.
      eapply Par_IfTrue; eauto.
    + match goal with H : Par a_False ?x |- _ => pose proof (hs2_Par_False_inv _ H); subst end.
      eapply Par_IfFalse; eauto.
  - (* IfTrue *) inversion Hcd; subst.
    + hs2_contra.
    + eauto.
  - (* IfFalse *) inversion Hcd; subst.
    + hs2_contra.
    + eauto.
Qed.

Lemma hs2_diamond : forall t v1 v2, Par t v1 -> Par t v2 -> exists d, Par v1 d /\ Par v2 d.
Proof.
  intros t v1 v2 H1 H2.
  destruct (hs2_CD_total t (s2_Par_lc_l _ _ H1)) as [u Hu].
  exists u. split; eapply hs2_Par_CD; eauto.
Qed.

Lemma hs2_strip : forall a c, Pars a c -> forall b, Par a b -> exists d, Pars b d /\ Par c d.
Proof.
  intros a c H. induction H; intros b0 Hb.
  - exists b0. split; auto. constructor. eapply s2_Par_lc_r; eauto.
  - destruct (hs2_diamond _ _ _ H Hb) as [e [He1 He2]].
    destruct (IHPars _ He1) as [d [Hd1 Hd2]].
    exists d. split; auto. econstructor; eauto.
Qed.

Lemma s2_Pars_confluence : forall a b c, Pars a b -> Pars a c -> exists d, Pars b d /\ Pars c d.
Proof.
  intros a b c H. revert c. induction H; intros c0 Hc.
  - exists c0. split; auto. constructor. eapply s2_Pars_lc_r; eauto.
  - destruct (hs2_strip _ _ Hc _ H) as [e [He1 He2]].
    destruct (IHPars _ He1) as [d [Hd1 Hd2]].
    exists d. split; auto. econstructor; eauto.
Qed.

(* ===================== PART 3: GE0, the congruence fragment of GDefEq ===================== *)

(* GE0 has exactly the structural (non Sym/Trans/beta) rules of GDefEq. *)
Inductive GE0 : econtext -> grade -> tm -> tm -> Prop :=
 | G0_Var : forall (P:econtext) (psi:grade) (x:tmvar) (psi0:grade),
      uniq P -> ( psi0 <= psi ) -> binds x psi0 P ->
     GE0 P psi (a_Var_f x) (a_Var_f x)
 | G0_Type : forall (P:econtext) (psi:grade) (s:Qual.sort_sig.sort),
      uniq P -> GE0 P psi (a_Type s) (a_Type s)
 | G0_App : forall (P:econtext) (psi:grade) (b0:tm) (psi0:grade) (a0 b1 a1:tm),
     GE0 P psi b0 b1 ->
     CG0 P psi psi0 a0 a1 ->
     GE0 P psi (a_App b0 psi0 a0) (a_App b1 psi0 a1)
 | G0_Abs : forall (L:vars) (P:econtext) (psi psi0:grade) (A0 b0 A1 b1:tm),
     lc_tm A0 -> lc_tm A1 ->
     ( forall x , x \notin L -> GE0 ( ( x ~ psi0 ) ++ P ) psi ( open_tm_wrt_tm b0 (a_Var_f x) ) ( open_tm_wrt_tm b1 (a_Var_f x) ) ) ->
     GE0 P psi (a_Abs psi0 A0 b0) (a_Abs psi0 A1 b1)
 | G0_Pi : forall (L:vars) (P:econtext) (psi psi0:grade) (A0 B0 A1 B1:tm),
     GE0 P psi A0 A1 ->
     ( forall x , x \notin L -> GE0 ( ( x ~ psi0 ) ++ P ) psi ( open_tm_wrt_tm B0 (a_Var_f x) ) ( open_tm_wrt_tm B1 (a_Var_f x) ) ) ->
     GE0 P psi (a_Pi psi0 A0 B0) (a_Pi psi0 A1 B1)
 | G0_Refl : forall (P:econtext) (psi:grade),
      uniq P -> GE0 P psi a_Refl a_Refl
 | G0_Transp : forall (P:econtext) (psi:grade) (a0 b0 a1 b1:tm),
     GE0 P psi a0 a1 ->
     GE0 P psi b0 b1 ->
     GE0 P psi (a_Transp a0 b0) (a_Transp a1 b1)
 | G0_CEq : forall (P:econtext) (psi psi0:grade) (a0 b0:tm) (psi1:grade) (A0 a1 b1 A1:tm),
     lc_tm A0 -> lc_tm A1 ->
     GE0 P psi a0 a1 ->
     GE0 P psi b0 b1 ->
     ( psi0 <= psi ) ->
     GE0 P psi (a_CEq psi0 a0 b0 psi1 A0) (a_CEq psi0 a1 b1 psi1 A1)
 | G0_T : forall (P:econtext) (psi psi0:grade) (A B:tm),
     GE0 P psi A B ->
     GE0 P psi (a_T psi0 A) (a_T psi0 B)
 | G0_Box : forall (P:econtext) (psi psi0:grade) (a b:tm),
     CG0 P psi psi0 a b ->
     GE0 P psi (a_Box psi0 a) (a_Box psi0 b)
 | G0_Unbox : forall (P:econtext) (psi psi0:grade) (a b:tm),
     GE0 P psi a b ->
     ( psi0 <= psi ) ->
     GE0 P psi (a_Unbox psi0 a) (a_Unbox psi0 b)
 | G0_Proj1 : forall (P:econtext) (psi psi0:grade) (a0 a1:tm),
     GE0 P psi a0 a1 ->
     ( psi0 <= psi ) ->
     GE0 P psi (a_Proj1 psi0 a0) (a_Proj1 psi0 a1)
 | G0_Proj2 : forall (P:econtext) (psi psi0:grade) (a0 a1:tm),
     GE0 P psi a0 a1 ->
     GE0 P psi (a_Proj2 psi0 a0) (a_Proj2 psi0 a1)
 | G0_SPair : forall (P:econtext) (psi:grade) (a0:tm) (psi0:grade) (b0 a1 b1:tm),
     CG0 P psi psi0 a0 a1 ->
     GE0 P psi b0 b1 ->
     GE0 P psi (a_SPair a0 psi0 b0) (a_SPair a1 psi0 b1)
 | G0_SSigma : forall (L:vars) (P:econtext) (psi psi0:grade) (A0 B0 A1 B1:tm),
     GE0 P psi A0 A1 ->
     ( forall x , x \notin L -> GE0 ( ( x ~ psi0 ) ++ P ) psi ( open_tm_wrt_tm B0 (a_Var_f x) ) ( open_tm_wrt_tm B1 (a_Var_f x) ) ) ->
     GE0 P psi (a_SSigma psi0 A0 B0) (a_SSigma psi0 A1 B1)
 | G0_TyUnit : forall (P:econtext) (psi:grade),
      uniq P -> GE0 P psi a_TyUnit a_TyUnit
 | G0_TmUnit : forall (P:econtext) (psi:grade),
      uniq P -> GE0 P psi a_TmUnit a_TmUnit
 | G0_Bool : forall (P:econtext) (psi:grade),
      uniq P -> GE0 P psi a_Bool a_Bool
 | G0_True : forall (P:econtext) (psi:grade),
      uniq P -> GE0 P psi a_True a_True
 | G0_False : forall (P:econtext) (psi:grade),
      uniq P -> GE0 P psi a_False a_False
 | G0_If : forall (P:econtext) (psi:grade) (a0 b0 b1 a1 b2 b3:tm),
     GE0 P psi a0 a1 ->
     GE0 P psi b0 b2 ->
     GE0 P psi b1 b3 ->
     GE0 P psi (a_If a0 b0 b1) (a_If a1 b2 b3)
with CG0 : econtext -> grade -> grade -> tm -> tm -> Prop :=
 | CG0_Leq : forall (P:econtext) (psi psi0:grade) (a b:tm),
      ( psi0 <= psi ) ->
     GE0 P psi a b ->
     CG0 P psi psi0 a b
 | CG0_NLeq : forall (P:econtext) (psi psi0:grade) (a b:tm),
     lc_tm a ->
     lc_tm b ->
      not ( psi0 <= psi ) ->
      uniq P ->
     CG0 P psi psi0 a b.

Scheme GE0_mut_ind := Induction for GE0 Sort Prop
  with CG0_mut_ind := Induction for CG0 Sort Prop.
Combined Scheme GE0_CG0_mutind from GE0_mut_ind, CG0_mut_ind.

Lemma hs3_uniq_tail : forall (P:econtext) x p, uniq ((x ~ p) ++ P) -> uniq P.
Proof. intros. eapply uniq_app_2; eauto. Qed.

Lemma hs3_lc_body : forall (L:vars) b, (forall x, x \notin L -> lc_tm (open_tm_wrt_tm b (a_Var_f x))) ->
  forall y, lc_tm (open_tm_wrt_tm b (a_Var_f y)).
Proof.
  intros L b H y.
  destruct (atom_fresh (L `union` fv_tm_tm_tm b)) as [z Hz].
  apply s1_lc_body_all with (x := z).
  - auto.
  - apply H. auto.
Qed.

Lemma s3_GE0_uniq : forall P psi a b, GE0 P psi a b -> uniq P.
Proof.
  intros P psi a b H. revert P psi a b H.
  apply (GE0_CG0_mutind (fun P psi a b _ => uniq P) (fun P psi p a b _ => uniq P)); intros; auto.
  all: try (match goal with
    | H : forall x, x \notin ?L -> uniq _ |- _ =>
        pick_fresh z; apply hs3_uniq_tail with (x := z) (p := psi0); apply H; auto
    end).
Qed.

Lemma s3_CG0_uniq : forall P psi p a b, CG0 P psi p a b -> uniq P.
Proof.
  intros. inversion H; subst; auto. eapply s3_GE0_uniq; eauto.
Qed.

Lemma s3_GE0_lc : forall P psi a b, GE0 P psi a b -> lc_tm a /\ lc_tm b.
Proof.
  intros P psi a b H. revert P psi a b H.
  apply (GE0_CG0_mutind (fun P psi a b _ => lc_tm a /\ lc_tm b) (fun P psi p a b _ => lc_tm a /\ lc_tm b)); intros;
    try (match goal with H : forall x, x \notin ?L -> _ /\ _ |- _ =>
      split; constructor; try tauto;
      apply (hs3_lc_body L); intros; apply H; auto end);
    try (split; constructor; tauto).
  all: try solve [split; constructor].
  all: try assumption.
  all: try (split; assumption).
Qed.

Lemma s3_CG0_lc : forall P psi p a b, CG0 P psi p a b -> lc_tm a /\ lc_tm b.
Proof.
  intros. inversion H; subst; auto. eapply s3_GE0_lc; eauto.
Qed.

Lemma s3_GE0_sym : forall P psi a b, GE0 P psi a b -> GE0 P psi b a.
Proof.
  intros P psi a b H. revert P psi a b H.
  apply (GE0_CG0_mutind (fun P psi a b _ => GE0 P psi b a) (fun P psi p a b _ => CG0 P psi p b a)); intros;
    first [apply CG0_NLeq; solve [eauto] | econstructor; eauto].
Qed.

Lemma s3_CG0_sym : forall P psi p a b, CG0 P psi p a b -> CG0 P psi p b a.
Proof.
  intros. inversion H; subst.
  - constructor; auto. apply s3_GE0_sym; auto.
  - apply CG0_NLeq; auto.
Qed.

Ltac hs3_bodytac L L0 :=
  intros ?x ?Hx;
  match goal with
  | IH : forall x, x \notin L -> forall c, _, G : forall x, x \notin L0 -> _ |- _ =>
      apply IH; [auto | apply G; auto]
  end.

Lemma s3_GE0_trans : forall P psi a b c, GE0 P psi a b -> GE0 P psi b c -> GE0 P psi a c.
Proof.
  intros P psi a b c H. revert P psi a b H c.
  apply (GE0_CG0_mutind (fun P psi a b _ => forall c, GE0 P psi b c -> GE0 P psi a c)
                        (fun P psi p a b _ => forall c, CG0 P psi p b c -> CG0 P psi p a c)); intros.
  all: match goal with H : _ |- _ => inversion H; subst end.
  all: try (first [assumption | constructor; eauto 2; fail]).
  - apply G0_Abs with (L := L `union` L0); [assumption | assumption | hs3_bodytac L L0].
  - apply G0_Pi with (L := L `union` L0); [eauto | hs3_bodytac L L0].
  - apply G0_SSigma with (L := L `union` L0); [eauto | hs3_bodytac L L0].
  all: first [ (apply CG0_Leq; auto; fail) | (apply CG0_NLeq; auto; fail) | contradiction ].
Qed.

Lemma s3_CG0_trans : forall P psi p a b c, CG0 P psi p a b -> CG0 P psi p b c -> CG0 P psi p a c.
Proof.
  intros P psi p a b c H1 H2. inversion H1; subst; inversion H2; subst.
  - apply CG0_Leq; auto. eapply s3_GE0_trans; eauto.
  - contradiction.
  - contradiction.
  - apply CG0_NLeq; auto.
Qed.

Lemma s3_GE0_refl_l : forall P psi a b, GE0 P psi a b -> GE0 P psi a a.
Proof. intros. eapply s3_GE0_trans; eauto using s3_GE0_sym. Qed.

Lemma s3_CG0_refl_l : forall P psi p a b, CG0 P psi p a b -> CG0 P psi p a a.
Proof. intros. eapply s3_CG0_trans; eauto using s3_CG0_sym. Qed.

Lemma hs3_uniq_cons_tail : forall (P3 P1 P2 : econtext) x p, uniq (P3 ++ P1 ++ P2) -> x `notin` dom (P3 ++ P1 ++ P2) ->
  uniq ((x ~ p) ++ (P3 ++ P1 ++ P2)).
Proof. intros. apply uniq_cons; auto. Qed.

Ltac hs3_bind_weak L P3 P1 P2 :=
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx;
  match goal with
  | IH : forall x, x \notin L -> forall P3' P2' P1', _ |- _ =>
      apply (IH x ltac:(auto) ((x ~ _) ++ P3) P2 P1 eq_refl);
      apply hs3_uniq_cons_tail; [ assumption | auto ]
  end.

Lemma hs3_weaken_both : (forall P psi a b, GE0 P psi a b -> forall P3 P2 P1, P = P3 ++ P2 -> uniq (P3 ++ P1 ++ P2) -> GE0 (P3 ++ P1 ++ P2) psi a b)
  /\ (forall P psi p a b, CG0 P psi p a b -> forall P3 P2 P1, P = P3 ++ P2 -> uniq (P3 ++ P1 ++ P2) -> CG0 (P3 ++ P1 ++ P2) psi p a b).
Proof.
  apply (GE0_CG0_mutind (fun P psi a b _ => forall P3 P2 P1, P = P3 ++ P2 -> uniq (P3 ++ P1 ++ P2) -> GE0 (P3 ++ P1 ++ P2) psi a b)
                        (fun P psi p a b _ => forall P3 P2 P1, P = P3 ++ P2 -> uniq (P3 ++ P1 ++ P2) -> CG0 (P3 ++ P1 ++ P2) psi p a b)); intros.
  all: subst.
  all: try (constructor; eauto 2; fail).
  - apply G0_Var with psi0; auto.
  - apply G0_Abs with (L := L `union` dom (P3 ++ P1 ++ P2)); auto. hs3_bind_weak L P3 P1 P2.
  - apply G0_Pi with (L := L `union` dom (P3 ++ P1 ++ P2)); auto. hs3_bind_weak L P3 P1 P2.
  - apply G0_SSigma with (L := L `union` dom (P3 ++ P1 ++ P2)); auto. hs3_bind_weak L P3 P1 P2.
Qed.

Lemma s3_GE0_weaken : forall P3 P2 P1 psi a b, GE0 (P3 ++ P2) psi a b -> uniq (P3 ++ P1 ++ P2) ->
  GE0 (P3 ++ P1 ++ P2) psi a b.
Proof. intros. destruct hs3_weaken_both as [H1 _]. eapply H1; eauto. Qed.

Lemma s3_CG0_weaken : forall P3 P2 P1 psi p a b, CG0 (P3 ++ P2) psi p a b -> uniq (P3 ++ P1 ++ P2) ->
  CG0 (P3 ++ P1 ++ P2) psi p a b.
Proof. intros. destruct hs3_weaken_both as [_ H1]. eapply H1; eauto. Qed.

Lemma hs3_CG0_GE0 : forall P psi q a b, CG0 P psi q a b -> q <= psi -> GE0 P psi a b.
Proof. intros. inversion H; subst; auto. contradiction. Qed.

Ltac hs3_sb L u v x P1 P2 Hcg :=
  intros ?y ?Hy;
  match goal with
  | Hy : ?y \notin _ |- _ =>
  assert (Hne : x <> y) by (clear -Hy; fsetdec);
  assert (Hlu : lc_tm u) by (apply (proj1 (s3_CG0_lc _ _ _ _ _ Hcg)));
  assert (Hlv : lc_tm v) by (apply (proj2 (s3_CG0_lc _ _ _ _ _ Hcg)));
  rewrite (s1_subst_open_var _ u x y Hne Hlu); rewrite (s1_subst_open_var _ v x y Hne Hlv);
  match goal with IH : forall y, y \notin L -> forall P1' P2', _ |- _ =>
     apply (IH y ltac:(clear -Hy; fsetdec) ((y ~ _) ++ P1) P2 eq_refl);
     eapply s3_CG0_weaken with (P3 := nil) (P2 := P1 ++ P2) (P1 := y ~ _); [exact Hcg |];
     simpl; apply uniq_cons; [ eapply s3_CG0_uniq; exact Hcg | clear -Hy; fsetdec ]
  end end.

Lemma hs3_subst_both : forall x p u v,
  (forall P psi a b, GE0 P psi a b -> forall P1 P2, P = P1 ++ (x ~ p) ++ P2 -> CG0 (P1 ++ P2) psi p u v ->
      GE0 (P1 ++ P2) psi (subst_tm_tm u x a) (subst_tm_tm v x b))
  /\ (forall P psi q a b, CG0 P psi q a b -> forall P1 P2, P = P1 ++ (x ~ p) ++ P2 -> CG0 (P1 ++ P2) psi p u v ->
      CG0 (P1 ++ P2) psi q (subst_tm_tm u x a) (subst_tm_tm v x b)).
Proof.
  intros x p u v.
  apply (GE0_CG0_mutind (fun P psi a b _ => forall P1 P2, P = P1 ++ (x ~ p) ++ P2 -> CG0 (P1 ++ P2) psi p u v ->
      GE0 (P1 ++ P2) psi (subst_tm_tm u x a) (subst_tm_tm v x b))
    (fun P psi q a b _ => forall P1 P2, P = P1 ++ (x ~ p) ++ P2 -> CG0 (P1 ++ P2) psi p u v ->
      CG0 (P1 ++ P2) psi q (subst_tm_tm u x a) (subst_tm_tm v x b))); intros.
  all: subst.
  all: try (simpl; constructor; eauto 3; fail).
  - (* var *)
    simpl. destruct (x0 == x) as [->|n].
    + assert (Hb : binds x p (P1 ++ x ~ p ++ P2)) by (apply binds_app_r; apply binds_app_l; apply binds_one; reflexivity).
      assert (psi0 = p) by (eapply binds_unique; eauto). subst.
      eapply hs3_CG0_GE0; eauto.
    + apply G0_Var with psi0; auto.
      * eapply uniq_remove_mid; eauto.
      * eapply binds_remove_mid; eauto.
  - match goal with Hc : CG0 _ _ _ _ _ |- _ => rename Hc into Hcg end.
    assert (Hl := s3_CG0_lc _ _ _ _ _ Hcg).
    simpl. apply G0_Abs with (L := L `union` {{x}} `union` dom (P1 ++ P2)).
    + apply s1_lc_subst; tauto.
    + apply s1_lc_subst; tauto.
    + hs3_sb L u v x P1 P2 Hcg.
  - match goal with Hc : CG0 _ _ _ _ _ |- _ => rename Hc into Hcg end.
    simpl. apply G0_Pi with (L := L `union` {{x}} `union` dom (P1 ++ P2)).
    + eapply H; [reflexivity | exact Hcg].
    + hs3_sb L u v x P1 P2 Hcg.
  - match goal with Hc : CG0 _ _ _ _ _ |- _ => rename Hc into Hcg end.
    assert (Hl := s3_CG0_lc _ _ _ _ _ Hcg).
    simpl. constructor; try (apply s1_lc_subst; tauto); eauto.
  - match goal with Hc : CG0 _ _ _ _ _ |- _ => rename Hc into Hcg end.
    simpl. apply G0_SSigma with (L := L `union` {{x}} `union` dom (P1 ++ P2)).
    + eapply H; [reflexivity | exact Hcg].
    + hs3_sb L u v x P1 P2 Hcg.
  - assert (Hl := s3_CG0_lc _ _ _ _ _ H0).
    apply CG0_NLeq; try (apply s1_lc_subst; tauto); auto; eapply s3_CG0_uniq; eauto.
Qed.

Lemma s3_GE0_subst : forall P1 x p P2 psi a b u v,
  GE0 (P1 ++ (x ~ p) ++ P2) psi a b -> CG0 (P1 ++ P2) psi p u v ->
  GE0 (P1 ++ P2) psi (subst_tm_tm u x a) (subst_tm_tm v x b).
Proof. intros. destruct (hs3_subst_both x p u v) as [H1 _]. eapply H1; eauto. Qed.

Lemma s3_CG0_subst : forall P1 x p P2 psi q a b u v,
  CG0 (P1 ++ (x ~ p) ++ P2) psi q a b -> CG0 (P1 ++ P2) psi p u v ->
  CG0 (P1 ++ P2) psi q (subst_tm_tm u x a) (subst_tm_tm v x b).
Proof. intros. destruct (hs3_subst_both x p u v) as [_ H1]. eapply H1; eauto. Qed.

Lemma hs3_subst_self : forall t x, lc_tm t -> subst_tm_tm (a_Var_f x) x t = t.
Proof. intros. rewrite s1_subst_var_close; auto. apply s1_close_open; auto. Qed.

Lemma s3_GE0_rename : forall P x p y psi a b,
  GE0 ((x ~ p) ++ P) psi a b -> y `notin` dom P ->
  GE0 ((y ~ p) ++ P) psi (subst_tm_tm (a_Var_f y) x a) (subst_tm_tm (a_Var_f y) x b).
Proof.
  intros P x p y psi a b H Hy.
  destruct (y == x) as [->|n].
  - destruct (s3_GE0_lc _ _ _ _ H) as [l1 l2].
    rewrite hs3_subst_self; auto. rewrite hs3_subst_self; auto.
  - assert (Hu := s3_GE0_uniq _ _ _ _ H).
    assert (Hx : x `notin` dom P) by (inversion Hu; auto).
    assert (Hu2 : uniq (y ~ p ++ P)) by (apply uniq_cons; auto; eapply uniq_app_2; eauto).
    assert (Hu3 : uniq (x ~ p ++ y ~ p ++ P)) by (apply uniq_cons; auto; simpl; fsetdec).
    pose proof (s3_GE0_weaken (x ~ p) P (y ~ p) psi a b H Hu3) as W.
    refine (s3_GE0_subst nil x p (y ~ p ++ P) psi a b (a_Var_f y) (a_Var_f y) W _).
    destruct (boolP (p <= psi)) as [Hle|Hnle].
    + apply CG0_Leq; auto. apply G0_Var with p; auto.
    + apply CG0_NLeq; [constructor | constructor | exact (elimT negP Hnle) | exact Hu2].
Qed.

Lemma hs3_CG0_sim : forall P psi q b b1 b',
  CG0 P psi q b b1 -> Par b b' ->
  (GE0 P psi b b1 -> exists c, Par b1 c /\ GE0 P psi b' c) ->
  exists c, Par b1 c /\ CG0 P psi q b' c.
Proof.
  intros P psi q b b1 b' H Hp IH. inversion H; subst.
  - destruct IH as [c [? ?]]; auto. exists c; split; auto. apply CG0_Leq; auto.
  - exists b1. split. apply s2_Par_refl; auto.
    apply CG0_NLeq; auto. eapply s2_Par_lc_r; eauto.
Qed.

Lemma hs3_body : forall P psi psi0 (B B' B1 : tm) (L L1 : vars),
  (forall x, x \notin L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
  (forall x, x \notin L -> forall c, GE0 ((x ~ psi0) ++ P) psi (open_tm_wrt_tm B (a_Var_f x)) c ->
     exists c', Par c c' /\ GE0 ((x ~ psi0) ++ P) psi (open_tm_wrt_tm B' (a_Var_f x)) c') ->
  (forall x, x \notin L1 -> GE0 ((x ~ psi0) ++ P) psi (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B1 (a_Var_f x))) ->
  exists B1' L2, (forall y, Par (open_tm_wrt_tm B1 (a_Var_f y)) (open_tm_wrt_tm B1' (a_Var_f y))) /\
    (forall y, y \notin L2 -> GE0 ((y ~ psi0) ++ P) psi (open_tm_wrt_tm B' (a_Var_f y)) (open_tm_wrt_tm B1' (a_Var_f y))).
Proof.
  intros P psi psi0 B B' B1 L L1 HP HS HG.
  destruct (atom_fresh (L `union` L1 `union` fv_tm_tm_tm B `union` fv_tm_tm_tm B' `union` fv_tm_tm_tm B1)) as [z Hz].
  destruct (HS z ltac:(auto) _ (HG z ltac:(auto))) as [c [Hc1 Hc2]].
  assert (Hlc : lc_tm c) by (eapply s2_Par_lc_r; eauto).
  exists (close_tm_wrt_tm z c), (dom P). split.
  - intro y. rewrite <- s1_subst_var_close; auto.
    rewrite (s1_subst_intro B1 (a_Var_f y) z); [| auto].
    apply s2_Par_subst; auto. apply s2_Par_refl. constructor.
  - intros y Hy.
    pose proof (s3_GE0_rename _ _ _ y _ _ _ Hc2 Hy) as R.
    assert (Hfc : z `notin` fv_tm_tm_tm (close_tm_wrt_tm z c)) by (rewrite s1_fv_close; fsetdec).
    rewrite (s1_subst_intro B' (a_Var_f y) z); [| auto].
    rewrite <- s1_subst_var_close; auto.
Qed.

Lemma hs3_inv_Pi : forall P psi psi0 A B X, GE0 P psi (a_Pi psi0 A B) X ->
  exists A1 B1 L, X = a_Pi psi0 A1 B1 /\ GE0 P psi A A1 /\
   (forall x, x \notin L -> GE0 ((x ~ psi0) ++ P) psi (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B1 (a_Var_f x))).
Proof. intros. inversion H; subst. do 3 eexists. repeat split; try reflexivity; eassumption. Qed.

Lemma hs3_inv_SSigma : forall P psi psi0 A B X, GE0 P psi (a_SSigma psi0 A B) X ->
  exists A1 B1 L, X = a_SSigma psi0 A1 B1 /\ GE0 P psi A A1 /\
   (forall x, x \notin L -> GE0 ((x ~ psi0) ++ P) psi (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B1 (a_Var_f x))).
Proof. intros. inversion H; subst. do 3 eexists. repeat split; try reflexivity; eassumption. Qed.

Lemma hs3_inv_Abs : forall P psi psi0 A b X, GE0 P psi (a_Abs psi0 A b) X ->
  exists A1 b1 L, X = a_Abs psi0 A1 b1 /\ lc_tm A /\ lc_tm A1 /\
   (forall x, x \notin L -> GE0 ((x ~ psi0) ++ P) psi (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b1 (a_Var_f x))).
Proof. intros. inversion H; subst. do 3 eexists. repeat split; try reflexivity; eassumption. Qed.

Lemma hs3_inv_App : forall P psi a psi0 b X, GE0 P psi (a_App a psi0 b) X ->
  exists a1 b1, X = a_App a1 psi0 b1 /\ GE0 P psi a a1 /\ CG0 P psi psi0 b b1.
Proof. intros. inversion H; subst. do 2 eexists. repeat split; try reflexivity; eassumption. Qed.

Lemma hs3_inv_CEq : forall P psi psi0 a b psi1 A X, GE0 P psi (a_CEq psi0 a b psi1 A) X ->
  exists a1 b1 A1, X = a_CEq psi0 a1 b1 psi1 A1 /\ lc_tm A /\ lc_tm A1 /\ GE0 P psi a a1 /\ GE0 P psi b b1 /\ psi0 <= psi.
Proof. intros. inversion H; subst. do 3 eexists. repeat split; try reflexivity; eassumption. Qed.

Lemma hs3_inv_Transp : forall P psi a b X, GE0 P psi (a_Transp a b) X ->
  exists a1 b1, X = a_Transp a1 b1 /\ GE0 P psi a a1 /\ GE0 P psi b b1.
Proof. intros. inversion H; subst. do 2 eexists. repeat split; try reflexivity; eassumption. Qed.

Lemma hs3_inv_T : forall P psi psi0 A X, GE0 P psi (a_T psi0 A) X ->
  exists A1, X = a_T psi0 A1 /\ GE0 P psi A A1.
Proof. intros. inversion H; subst. do 1 eexists. repeat split; try reflexivity; eassumption. Qed.

Lemma hs3_inv_Box : forall P psi psi0 a X, GE0 P psi (a_Box psi0 a) X ->
  exists a1, X = a_Box psi0 a1 /\ CG0 P psi psi0 a a1.
Proof. intros. inversion H; subst. do 1 eexists. repeat split; try reflexivity; eassumption. Qed.

Lemma hs3_inv_Unbox : forall P psi psi0 a X, GE0 P psi (a_Unbox psi0 a) X ->
  exists a1, X = a_Unbox psi0 a1 /\ GE0 P psi a a1 /\ psi0 <= psi.
Proof. intros. inversion H; subst. do 1 eexists. repeat split; try reflexivity; eassumption. Qed.

Lemma hs3_inv_Proj1 : forall P psi psi0 a X, GE0 P psi (a_Proj1 psi0 a) X ->
  exists a1, X = a_Proj1 psi0 a1 /\ GE0 P psi a a1 /\ psi0 <= psi.
Proof. intros. inversion H; subst. do 1 eexists. repeat split; try reflexivity; eassumption. Qed.

Lemma hs3_inv_Proj2 : forall P psi psi0 a X, GE0 P psi (a_Proj2 psi0 a) X ->
  exists a1, X = a_Proj2 psi0 a1 /\ GE0 P psi a a1.
Proof. intros. inversion H; subst. do 1 eexists. repeat split; try reflexivity; eassumption. Qed.

Lemma hs3_inv_SPair : forall P psi a psi0 b X, GE0 P psi (a_SPair a psi0 b) X ->
  exists a1 b1, X = a_SPair a1 psi0 b1 /\ CG0 P psi psi0 a a1 /\ GE0 P psi b b1.
Proof. intros. inversion H; subst. do 2 eexists. repeat split; try reflexivity; eassumption. Qed.

Lemma hs3_inv_If : forall P psi a b0 b1 X, GE0 P psi (a_If a b0 b1) X ->
  exists a1 b2 b3, X = a_If a1 b2 b3 /\ GE0 P psi a a1 /\ GE0 P psi b0 b2 /\ GE0 P psi b1 b3.
Proof. intros. inversion H; subst. do 3 eexists. repeat split; try reflexivity; eassumption. Qed.

Lemma hs3_inv_Refl : forall P psi X, GE0 P psi a_Refl X -> X = a_Refl.
Proof. intros. inversion H; subst. reflexivity. Qed.
Lemma hs3_inv_True : forall P psi X, GE0 P psi a_True X -> X = a_True.
Proof. intros. inversion H; subst. reflexivity. Qed.
Lemma hs3_inv_False : forall P psi X, GE0 P psi a_False X -> X = a_False.
Proof. intros. inversion H; subst. reflexivity. Qed.

Ltac hs3_atom H := solve [inversion H; subst; eexists; split; [solve [constructor] | eassumption]].

Lemma hs3_lc_l : forall P psi a b, GE0 P psi a b -> lc_tm a.
Proof. intros. apply (proj1 (s3_GE0_lc _ _ _ _ H)). Qed.
Lemma hs3_lc_r : forall P psi a b, GE0 P psi a b -> lc_tm b.
Proof. intros. apply (proj2 (s3_GE0_lc _ _ _ _ H)). Qed.

Lemma s3_GE0_Par_sim : forall P psi a b a', GE0 P psi a b -> Par a a' ->
  exists b', Par b b' /\ GE0 P psi a' b'.
Proof.
  intros P psi a b a' H Hp. revert a a' Hp P psi b H.
  apply (Par_ind (fun a a' => forall P psi b, GE0 P psi a b -> exists b', Par b b' /\ GE0 P psi a' b')).
  all: try (first [ (intros P psi b H; hs3_atom H) | (intros ? P psi b H; hs3_atom H) ]).
  - (* Pi *)
    intros L psi A A' B B' HA IHA HB IHB P psi0 b H.
    destruct (hs3_inv_Pi _ _ _ _ _ _ H) as (A1 & B1 & L0 & -> & G1 & G2).
    destruct (IHA _ _ _ G1) as (A1' & PA & GA).
    destruct (hs3_body P psi0 psi B B' B1 L L0 HB (fun x Hx c Hc => IHB x Hx _ _ c Hc) G2) as (B1' & L2 & PB & GB).
    exists (a_Pi psi A1' B1'). split.
    + apply Par_Pi with (L := empty); auto.
    + apply G0_Pi with (L := L2); auto.
  - (* Abs *)
    intros L psi A A' a a' HA IHA HB IHB P psi0 b H.
    destruct (hs3_inv_Abs _ _ _ _ _ _ H) as (A1 & b1 & L0 & -> & lA & lA1 & G2).
    destruct (hs3_body P psi0 psi a a' b1 L L0 HB (fun x Hx c Hc => IHB x Hx _ _ c Hc) G2) as (b1' & L2 & PB & GB).
    exists (a_Abs psi A1 b1'). split.
    + apply Par_Abs with (L := empty); auto. apply s2_Par_refl; auto.
    + apply G0_Abs with (L := L2); auto. eapply s2_Par_lc_r; eauto.
  - (* App *)
    intros a a' psi b b' Ha IHa Hb IHb P psi0 c H.
    destruct (hs3_inv_App _ _ _ _ _ _ H) as (a1 & b1 & -> & G1 & G2).
    destruct (IHa _ _ _ G1) as (a1' & Pa & Ga).
    destruct (hs3_CG0_sim _ _ _ _ _ _ G2 Hb (fun G => IHb _ _ _ G)) as (b1' & Pb & Gb).
    exists (a_App a1' psi b1'). split.
    + apply Par_App; auto.
    + apply G0_App; auto.
  - (* AppAbs *)
    intros L psi A A' a a' b b' HA IHA HB IHB Hb IHb P psi0 c H.
    destruct (hs3_inv_App _ _ _ _ _ _ H) as (c1 & b1 & -> & G1 & G2).
    destruct (hs3_inv_Abs _ _ _ _ _ _ G1) as (A1 & a1 & L0 & -> & lA & lA1 & G3).
    destruct (hs3_body P psi0 psi a a' a1 L L0 HB (fun x Hx c Hc => IHB x Hx _ _ c Hc) G3) as (a1' & L2 & PB & GB).
    destruct (hs3_CG0_sim _ _ _ _ _ _ G2 Hb (fun G => IHb _ _ _ G)) as (b1' & Pb & Gb).
    exists (open_tm_wrt_tm a1' b1'). split.
    + apply Par_AppAbs with (L := empty) (A := A1) (A' := A1); auto. apply s2_Par_refl; auto.
    + destruct (atom_fresh (L2 `union` fv_tm_tm_tm a' `union` fv_tm_tm_tm a1')) as [z Hz].
      rewrite (s1_subst_intro a' b' z); [| auto].
      rewrite (s1_subst_intro a1' b1' z); [| auto].
      apply (s3_GE0_subst nil z psi P psi0 _ _ b' b1'); [apply GB; clear -Hz; fsetdec | exact Gb].
  - (* CEq *)
    intros psi a a' b b' psi0 A A' Ha IHa Hb IHb HA IHA P psi1 c H.
    destruct (hs3_inv_CEq _ _ _ _ _ _ _ _ H) as (a1 & b1 & A1 & -> & lA & lA1 & G1 & G2 & Hle).
    destruct (IHa _ _ _ G1) as (a1' & Pa & Ga).
    destruct (IHb _ _ _ G2) as (b1' & Pb & Gb).
    exists (a_CEq psi a1' b1' psi0 A1). split.
    + apply Par_CEq; auto. apply s2_Par_refl; auto.
    + apply G0_CEq; auto. eapply s2_Par_lc_r; eauto.
  - (* Transp *)
    intros a a' b b' Ha IHa Hb IHb P psi c H.
    destruct (hs3_inv_Transp _ _ _ _ _ H) as (a1 & b1 & -> & G1 & G2).
    destruct (IHa _ _ _ G1) as (a1' & Pa & Ga).
    destruct (IHb _ _ _ G2) as (b1' & Pb & Gb).
    exists (a_Transp a1' b1'). split; [apply Par_Transp | apply G0_Transp]; auto.
  - (* TranspRefl *)
    intros b b' Hb IHb P psi c H.
    destruct (hs3_inv_Transp _ _ _ _ _ H) as (a1 & b1 & -> & G1 & G2).
    rewrite (hs3_inv_Refl _ _ _ G1).
    destruct (IHb _ _ _ G2) as (b1' & Pb & Gb).
    exists b1'. split; auto. apply Par_TranspRefl; auto.
  - (* T *)
    intros psi A A' HA IHA P psi0 c H.
    destruct (hs3_inv_T _ _ _ _ _ H) as (A1 & -> & G1).
    destruct (IHA _ _ _ G1) as (A1' & Pa & Ga).
    exists (a_T psi A1'). split; [apply Par_T | apply G0_T]; auto.
  - (* Box *)
    intros psi a a' Ha IHa P psi0 c H.
    destruct (hs3_inv_Box _ _ _ _ _ H) as (a1 & -> & G1).
    destruct (hs3_CG0_sim _ _ _ _ _ _ G1 Ha (fun G => IHa _ _ _ G)) as (a1' & Pa & Ga).
    exists (a_Box psi a1'). split; [apply Par_Box | apply G0_Box]; auto.
  - (* Unbox *)
    intros psi a a' Ha IHa P psi0 c H.
    destruct (hs3_inv_Unbox _ _ _ _ _ H) as (a1 & -> & G1 & Hle).
    destruct (IHa _ _ _ G1) as (a1' & Pa & Ga).
    exists (a_Unbox psi a1'). split; [apply Par_Unbox | apply G0_Unbox]; auto.
  - (* UnboxBox *)
    intros psi a a' Ha IHa P psi0 c H.
    destruct (hs3_inv_Unbox _ _ _ _ _ H) as (c1 & -> & G1 & Hle).
    destruct (hs3_inv_Box _ _ _ _ _ G1) as (b & -> & G2).
    pose proof (hs3_CG0_GE0 _ _ _ _ _ G2 Hle) as G3.
    destruct (IHa _ _ _ G3) as (b' & Pb & Gb).
    exists b'. split; auto. apply Par_UnboxBox; auto.
  - (* SSigma *)
    intros L psi A A' B B' HA IHA HB IHB P psi0 b H.
    destruct (hs3_inv_SSigma _ _ _ _ _ _ H) as (A1 & B1 & L0 & -> & G1 & G2).
    destruct (IHA _ _ _ G1) as (A1' & PA & GA).
    destruct (hs3_body P psi0 psi B B' B1 L L0 HB (fun x Hx c Hc => IHB x Hx _ _ c Hc) G2) as (B1' & L2 & PB & GB).
    exists (a_SSigma psi A1' B1'). split.
    + apply Par_SSigma with (L := empty); auto.
    + apply G0_SSigma with (L := L2); auto.
  - (* SPair *)
    intros a a' psi b b' Ha IHa Hb IHb P psi0 c H.
    destruct (hs3_inv_SPair _ _ _ _ _ _ H) as (a1 & b1 & -> & G1 & G2).
    destruct (hs3_CG0_sim _ _ _ _ _ _ G1 Ha (fun G => IHa _ _ _ G)) as (a1' & Pa & Ga).
    destruct (IHb _ _ _ G2) as (b1' & Pb & Gb).
    exists (a_SPair a1' psi b1'). split; [apply Par_SPair | apply G0_SPair]; auto.
  - (* Proj1 *)
    intros psi a a' Ha IHa P psi0 c H.
    destruct (hs3_inv_Proj1 _ _ _ _ _ H) as (a1 & -> & G1 & Hle).
    destruct (IHa _ _ _ G1) as (a1' & Pa & Ga).
    exists (a_Proj1 psi a1'). split; [apply Par_Proj1 | apply G0_Proj1]; auto.
  - (* Proj2 *)
    intros psi a a' Ha IHa P psi0 c H.
    destruct (hs3_inv_Proj2 _ _ _ _ _ H) as (a1 & -> & G1).
    destruct (IHa _ _ _ G1) as (a1' & Pa & Ga).
    exists (a_Proj2 psi a1'). split; [apply Par_Proj2 | apply G0_Proj2]; auto.
  - (* Proj1Beta *)
    intros psi a1 a1' a2 a2' Ha1 IHa1 Ha2 IHa2 P psi0 c H.
    destruct (hs3_inv_Proj1 _ _ _ _ _ H) as (c1 & -> & G1 & Hle).
    destruct (hs3_inv_SPair _ _ _ _ _ _ G1) as (b1 & b2 & -> & G2 & G3).
    pose proof (hs3_CG0_GE0 _ _ _ _ _ G2 Hle) as G4.
    destruct (IHa1 _ _ _ G4) as (b1' & Pb & Gb).
    exists b1'. split; auto.
    apply Par_Proj1Beta with (a2' := b2); auto. apply s2_Par_refl. eapply hs3_lc_r; eauto.
  - (* Proj2Beta *)
    intros psi a1 a1' a2 a2' Ha1 IHa1 Ha2 IHa2 P psi0 c H.
    destruct (hs3_inv_Proj2 _ _ _ _ _ H) as (c1 & -> & G1).
    destruct (hs3_inv_SPair _ _ _ _ _ _ G1) as (b1 & b2 & -> & G2 & G3).
    destruct (IHa2 _ _ _ G3) as (b2' & Pb & Gb).
    exists b2'. split; auto.
    apply Par_Proj2Beta with (a1' := b1); auto. apply s2_Par_refl.
    destruct (s3_CG0_lc _ _ _ _ _ G2) as [_ ?]; auto.
  - (* If *)
    intros a a' b0 b0' b1 b1' Ha IHa Hb0 IHb0 Hb1 IHb1 P psi c H.
    destruct (hs3_inv_If _ _ _ _ _ _ H) as (a1 & b2 & b3 & -> & G1 & G2 & G3).
    destruct (IHa _ _ _ G1) as (a1' & Pa & Ga).
    destruct (IHb0 _ _ _ G2) as (b2' & Pb2 & Gb2).
    destruct (IHb1 _ _ _ G3) as (b3' & Pb3 & Gb3).
    exists (a_If a1' b2' b3'). split; [apply Par_If | apply G0_If]; auto.
  - (* IfTrue *)
    intros b0 b0' b1 b1' Hb0 IHb0 Hb1 IHb1 P psi c H.
    destruct (hs3_inv_If _ _ _ _ _ _ H) as (a1 & b2 & b3 & -> & G1 & G2 & G3).
    rewrite (hs3_inv_True _ _ _ G1).
    destruct (IHb0 _ _ _ G2) as (b2' & Pb2 & Gb2).
    exists b2'. split; auto.
    apply Par_IfTrue with (b1' := b3); auto. apply s2_Par_refl. eapply hs3_lc_r; eauto.
  - (* IfFalse *)
    intros b0 b0' b1 b1' Hb0 IHb0 Hb1 IHb1 P psi c H.
    destruct (hs3_inv_If _ _ _ _ _ _ H) as (a1 & b2 & b3 & -> & G1 & G2 & G3).
    rewrite (hs3_inv_False _ _ _ G1).
    destruct (IHb1 _ _ _ G3) as (b3' & Pb3 & Gb3).
    exists b3'. split; auto.
    apply Par_IfFalse with (b0' := b2); auto. apply s2_Par_refl. eapply hs3_lc_r; eauto.
Qed.

Lemma s3_GE0_Pars_sim : forall P psi a b a', GE0 P psi a b -> Pars a a' ->
  exists b', Pars b b' /\ GE0 P psi a' b'.
Proof.
  intros P psi a b a' H Hp. revert P psi b H. induction Hp; intros P psi b0 Hg.
  - exists b0. split; auto. constructor. eapply hs3_lc_r; eauto.
  - destruct (s3_GE0_Par_sim _ _ _ _ _ Hg H) as (b1 & Pb & Gb).
    destruct (IHHp _ _ _ Gb) as (c1 & Pc & Gc).
    exists c1. split; auto. eapply Pars_step; eauto.
Qed.

Lemma s3_GE0_Par_refl : forall P psi a b, GE0 P psi a a -> Par a b -> GE0 P psi b b.
Proof.
  intros. destruct (s3_GE0_Par_sim _ _ _ _ _ H H0) as (b' & _ & G).
  eapply s3_GE0_refl_l; eauto.
Qed.

Lemma s3_GE0_Pars_refl : forall P psi a b, GE0 P psi a a -> Pars a b -> GE0 P psi b b.
Proof.
  intros. destruct (s3_GE0_Pars_sim _ _ _ _ _ H H0) as (b' & _ & G).
  eapply s3_GE0_refl_l; eauto.
Qed.

Lemma s3_GE0_GDefEq : forall P psi a b, GE0 P psi a b -> GDefEq P psi a b.
Proof.
  intros P psi a b H. revert P psi a b H.
  apply (GE0_CG0_mutind (fun P psi a b _ => GDefEq P psi a b) (fun P psi p a b _ => CGDefEq P psi p a b)); intros.
  all: first [ (apply CGE_NLeq; auto; fail) | (apply CGE_Leq; auto; fail) | (first [ eapply GE_Var | eapply GE_Type | eapply GE_App | eapply GE_Abs | eapply GE_Pi | eapply GE_Refl | eapply GE_Transp | eapply GE_CEq | eapply GE_T | eapply GE_Box | eapply GE_Unbox | eapply GE_Proj1Cong | eapply GE_Proj2Cong | eapply GE_SPair | eapply GE_SSigma | eapply GE_TyUnit | eapply GE_TmUnit | eapply GE_Bool | eapply GE_True | eapply GE_False | eapply GE_If ]; eauto) ].
Qed.

Lemma s3_CG0_CGDefEq : forall P psi p a b, CG0 P psi p a b -> CGDefEq P psi p a b.
Proof.
  intros. inversion H; subst.
  - apply CGE_Leq; auto. apply s3_GE0_GDefEq; auto.
  - apply CGE_NLeq; auto.
Qed.

(* ===================== PART 4: basic metatheory of GDefEq / DefEq ===================== *)

Scheme hs4_GDefEq_ind2 := Induction for GDefEq Sort Prop
  with hs4_CGDefEq_ind2 := Induction for CGDefEq Sort Prop.
Combined Scheme hs4_GC_ind from hs4_GDefEq_ind2, hs4_CGDefEq_ind2.

Lemma hs4_uniq_c : (forall P psi a b, GDefEq P psi a b -> uniq P) /\
  (forall P psi p a b, CGDefEq P psi p a b -> uniq P).
Proof.
  apply hs4_GC_ind; intros; auto.
  - pick fresh x for L. specialize (H x ltac:(fsetdec)). eapply uniq_app_2; eauto.
Qed.

Lemma s4_GDefEq_uniq : forall P psi a b, GDefEq P psi a b -> uniq P.
Proof. exact (proj1 hs4_uniq_c). Qed.
Lemma s4_CGDefEq_uniq : forall P psi p a b, CGDefEq P psi p a b -> uniq P.
Proof. exact (proj2 hs4_uniq_c). Qed.

Lemma hs4_lc_body : forall L b0 b1,
  (forall x, x `notin` L -> lc_tm (open_tm_wrt_tm b0 (a_Var_f x)) /\ lc_tm (open_tm_wrt_tm b1 (a_Var_f x))) ->
  (forall x, lc_tm (open_tm_wrt_tm b0 (a_Var_f x))) /\ (forall x, lc_tm (open_tm_wrt_tm b1 (a_Var_f x))).
Proof.
  intros L b0 b1 H.
  pick fresh z for (L `union` fv_tm_tm_tm b0 `union` fv_tm_tm_tm b1).
  destruct (H z ltac:(fsetdec)) as [H0 H1].
  split; intro y; eapply s1_lc_body_all with (x := z); auto.
Qed.

Ltac hs4_lcs :=
  repeat match goal with
  | H : lc_tm _ /\ lc_tm _ |- _ => destruct H
  end.

Lemma hs4_lc_abs_open : forall psi A a0 b1, lc_tm (a_Abs psi A a0) -> lc_tm b1 -> lc_tm A /\ lc_tm (open_tm_wrt_tm a0 b1).
Proof.
  intros psi A a0 b1 H H1. inversion H; subst. split; auto.
  pick fresh z for (fv_tm_tm_tm a0).
  eapply s1_lc_open with (x := z); auto.
Qed.

Lemma hs4_lc_c : (forall P psi a b, GDefEq P psi a b -> lc_tm a /\ lc_tm b) /\
  (forall P psi p a b, CGDefEq P psi p a b -> lc_tm a /\ lc_tm b).
Proof.
  apply hs4_GC_ind; intros; hs4_lcs.
  - split; constructor.
  - split; constructor.
  - tauto.
  - tauto.
  - split; constructor; auto.
  - (* Abs *)
    destruct (hs4_lc_body L b0 b1) as [B0 B1].
    + intros x Hx. apply (H x Hx).
    + split; constructor; auto.
  - destruct (hs4_lc_body L B0 B1) as [B0' B1'].
    + intros x Hx. apply (H0 x Hx).
    + split; constructor; auto.
  - (* AppAbs *)
    destruct (hs4_lc_abs_open psi0 A a0 b1) as [? ?]; auto.
    split; auto. constructor; auto.
  - split; constructor.
  - split; constructor; auto.
  - split; constructor; auto.
  - split; [constructor|]; auto.
  - split; constructor; auto.
  - split; constructor; auto.
  - split; constructor; auto.
  - split; auto. constructor; auto. inversion H0; auto.
  - split; constructor; auto.
  - split; constructor; auto.
  - split; auto. constructor; auto. inversion H0; auto.
  - split; auto. constructor; auto. inversion H0; auto.
  - split; constructor; auto.
  - destruct (hs4_lc_body L B0 B1) as [B0' B1'].
    + intros x Hx. apply (H0 x Hx).
    + split; constructor; auto.
  - split; constructor.
  - split; constructor.
  - split; constructor.
  - split; constructor.
  - split; constructor.
  - split; constructor; auto.
  - split; auto. constructor; auto.
  - split; auto. constructor; auto.
  - split; auto.
  - split; auto.
Qed.

Lemma s4_GDefEq_lc : forall P psi a b, GDefEq P psi a b -> lc_tm a /\ lc_tm b.
Proof. exact (proj1 hs4_lc_c). Qed.
Lemma s4_CGDefEq_lc : forall P psi p a b, CGDefEq P psi p a b -> lc_tm a /\ lc_tm b.
Proof. exact (proj2 hs4_lc_c). Qed.

Lemma s4_CGDefEq_sym : forall P psi p a b, CGDefEq P psi p a b -> CGDefEq P psi p b a.
Proof.
  intros P psi p a b H. destruct H.
  - apply CGE_Leq; auto. apply GE_Sym; auto.
  - apply CGE_NLeq; auto.
Qed.
Lemma s4_CGDefEq_trans : forall P psi p a b c, CGDefEq P psi p a b -> CGDefEq P psi p b c -> CGDefEq P psi p a c.
Proof.
  intros P psi p a b c H H0. destruct H; destruct H0.
  - apply CGE_Leq; auto. eapply GE_Trans; eauto.
  - contradiction.
  - contradiction.
  - apply CGE_NLeq; auto.
Qed.

Lemma hs4_weaken_c : (forall P psi a b, GDefEq P psi a b -> forall P3 P2 P1, P = P3 ++ P2 -> uniq (P3 ++ P1 ++ P2) ->
    GDefEq (P3 ++ P1 ++ P2) psi a b) /\
  (forall P psi p a b, CGDefEq P psi p a b -> forall P3 P2 P1, P = P3 ++ P2 -> uniq (P3 ++ P1 ++ P2) ->
    CGDefEq (P3 ++ P1 ++ P2) psi p a b).
Proof.
  apply hs4_GC_ind; intros; subst; eauto using GDefEq, CGDefEq.
  - apply GE_Abs with (L := L `union` dom (P3 ++ P1 ++ P2)); auto.
    intros x Hx. apply (H x ltac:(fsetdec) ((x ~ psi0) ++ P3) P2 P1); auto.
    apply uniq_push; auto.
  - apply GE_Pi with (L := L `union` dom (P3 ++ P1 ++ P2)); auto.
    intros x Hx. apply (H0 x ltac:(fsetdec) ((x ~ psi0) ++ P3) P2 P1); auto.
    apply uniq_push; auto.
  - apply GE_SSigma with (L := L `union` dom (P3 ++ P1 ++ P2)); auto.
    intros x Hx. apply (H0 x ltac:(fsetdec) ((x ~ psi0) ++ P3) P2 P1); auto.
    apply uniq_push; auto.
Qed.

Lemma s4_GDefEq_weaken : forall P3 P2 P1 psi a b, GDefEq (P3 ++ P2) psi a b -> uniq (P3 ++ P1 ++ P2) ->
  GDefEq (P3 ++ P1 ++ P2) psi a b.
Proof. intros. eapply (proj1 hs4_weaken_c); eauto. Qed.
Lemma s4_CGDefEq_weaken : forall P3 P2 P1 psi p a b, CGDefEq (P3 ++ P2) psi p a b -> uniq (P3 ++ P1 ++ P2) ->
  CGDefEq (P3 ++ P1 ++ P2) psi p a b.
Proof. intros. eapply (proj2 hs4_weaken_c); eauto. Qed.

Lemma hs4_cglc : forall P psi p a b, CGDefEq P psi p a b -> lc_tm a /\ lc_tm b.
Proof. exact s4_CGDefEq_lc. Qed.
Arguments hs4_cglc {P psi p a b} _.

Lemma hs4_cg_ext : forall R1 R2 x psi0 r psi u v, CGDefEq (R1 ++ R2) psi r u v -> x `notin` dom (R1 ++ R2) ->
  CGDefEq ((x ~ psi0) ++ R1 ++ R2) psi r u v.
Proof.
  intros R1 R2 x psi0 r psi u v H Hx.
  apply (s4_CGDefEq_weaken nil (R1 ++ R2) (x ~ psi0)); auto.
  apply uniq_push; auto. eapply s4_CGDefEq_uniq; eauto.
Qed.

Lemma hs4_cg_vv : forall R psi r u v, CGDefEq R psi r u v -> CGDefEq R psi r v v.
Proof.
  intros. eapply s4_CGDefEq_trans; [apply s4_CGDefEq_sym; eauto | eauto].
Qed.

Ltac hs4_inst0 R1 z0 r R2 u v Hr :=
  repeat match goal with
  | K : _ |- _ => specialize (K R1 z0 r R2 u v eq_refl Hr)
  end.

Lemma hs4_subst_c :
  (forall P psi a b, GDefEq P psi a b -> forall R1 z0 r R2 u v, forall (Heq : P = R1 ++ (z0 ~ r) ++ R2)
     (Hr : CGDefEq (R1 ++ R2) psi r u v), GDefEq (R1 ++ R2) psi (subst_tm_tm u z0 a) (subst_tm_tm v z0 b)) /\
  (forall P psi q a b, CGDefEq P psi q a b -> forall R1 z0 r R2 u v, forall (Heq : P = R1 ++ (z0 ~ r) ++ R2)
     (Hr : CGDefEq (R1 ++ R2) psi r u v), CGDefEq (R1 ++ R2) psi q (subst_tm_tm u z0 a) (subst_tm_tm v z0 b)).
Proof.
  apply hs4_GC_ind; intros; subst.
  - (* Var *)
    cbn [subst_tm_tm]. destruct (x == z0).
    + subst. assert (psi0 = r) by (eapply binds_mid_eq; eauto). subst.
      inversion Hr; subst; auto. contradiction.
    + apply GE_Var with (psi0 := psi0); auto.
      * eapply uniq_remove_mid; eauto.
      * eapply binds_remove_mid; eauto.
  - cbn [subst_tm_tm]. apply GE_Type. eapply uniq_remove_mid; eauto.
  - (* Sym *)
    apply GE_Sym. apply (H R1 z0 r R2 v u eq_refl). apply s4_CGDefEq_sym; auto.
  - (* Trans *)
    eapply GE_Trans.
    + apply (H R1 z0 r R2 u v eq_refl); auto.
    + apply (H0 R1 z0 r R2 v v eq_refl). eapply hs4_cg_vv; eauto.
  - (* App *)
    hs4_inst0 R1 z0 r R2 u v Hr. cbn [subst_tm_tm]. apply GE_App; auto.
  - (* Abs *)
    destruct (hs4_cglc Hr) as [lu lv].
    cbn [subst_tm_tm]. apply GE_Abs with (L := L `union` {{z0}} `union` dom (R1 ++ R2)).
    + apply s1_lc_subst; auto.
    + apply s1_lc_subst; auto.
    + intros x Hx. assert (x <> z0) by fsetdec.
      rewrite (s1_subst_open_var b0 u z0 x ltac:(auto) lu).
      rewrite (s1_subst_open_var b1 v z0 x ltac:(auto) lv).
      exact (H x ltac:(fsetdec) ((x ~ psi0) ++ R1) z0 r R2 u v eq_refl
        (hs4_cg_ext R1 R2 x psi0 r psi u v Hr ltac:(fsetdec))).
  - (* Pi *)
    destruct (hs4_cglc Hr) as [lu lv].
    cbn [subst_tm_tm]. apply GE_Pi with (L := L `union` {{z0}} `union` dom (R1 ++ R2)).
    + apply (H R1 z0 r R2 u v eq_refl); auto.
    + intros x Hx. assert (x <> z0) by fsetdec.
      rewrite (s1_subst_open_var B0 u z0 x ltac:(auto) lu).
      rewrite (s1_subst_open_var B1 v z0 x ltac:(auto) lv).
      exact (H0 x ltac:(fsetdec) ((x ~ psi0) ++ R1) z0 r R2 u v eq_refl
        (hs4_cg_ext R1 R2 x psi0 r psi u v Hr ltac:(fsetdec))).
  - (* AppAbs *)
    destruct (hs4_cglc Hr) as [lu lv].
    hs4_inst0 R1 z0 r R2 u v Hr. cbn [subst_tm_tm] in *.
    rewrite s1_subst_open; auto. eapply GE_AppAbs; eauto.
  - cbn [subst_tm_tm]. apply GE_Refl. eapply uniq_remove_mid; eauto.
  - hs4_inst0 R1 z0 r R2 u v Hr. cbn [subst_tm_tm]. apply GE_Transp; auto.
  - (* CEq *)
    destruct (hs4_cglc Hr) as [lu lv].
    hs4_inst0 R1 z0 r R2 u v Hr. cbn [subst_tm_tm]. apply GE_CEq; auto; apply s1_lc_subst; auto.
  - hs4_inst0 R1 z0 r R2 u v Hr. cbn [subst_tm_tm] in *. eapply GE_TranspRefl; eauto.
  - hs4_inst0 R1 z0 r R2 u v Hr. cbn [subst_tm_tm]. apply GE_T; auto.
  - hs4_inst0 R1 z0 r R2 u v Hr. cbn [subst_tm_tm]. apply GE_Box; auto.
  - hs4_inst0 R1 z0 r R2 u v Hr. cbn [subst_tm_tm]. apply GE_Unbox; auto.
  - hs4_inst0 R1 z0 r R2 u v Hr. cbn [subst_tm_tm] in *. eapply GE_UnboxBox; eauto.
  - hs4_inst0 R1 z0 r R2 u v Hr. cbn [subst_tm_tm]. apply GE_Proj1Cong; auto.
  - hs4_inst0 R1 z0 r R2 u v Hr. cbn [subst_tm_tm]. apply GE_Proj2Cong; auto.
  - hs4_inst0 R1 z0 r R2 u v Hr. cbn [subst_tm_tm] in *. eapply GE_Proj1Beta; eauto.
  - hs4_inst0 R1 z0 r R2 u v Hr. cbn [subst_tm_tm] in *. eapply GE_Proj2Beta; eauto.
  - hs4_inst0 R1 z0 r R2 u v Hr. cbn [subst_tm_tm]. apply GE_SPair; auto.
  - (* SSigma *)
    destruct (hs4_cglc Hr) as [lu lv].
    cbn [subst_tm_tm]. apply GE_SSigma with (L := L `union` {{z0}} `union` dom (R1 ++ R2)).
    + apply (H R1 z0 r R2 u v eq_refl); auto.
    + intros x Hx. assert (x <> z0) by fsetdec.
      rewrite (s1_subst_open_var B0 u z0 x ltac:(auto) lu).
      rewrite (s1_subst_open_var B1 v z0 x ltac:(auto) lv).
      exact (H0 x ltac:(fsetdec) ((x ~ psi0) ++ R1) z0 r R2 u v eq_refl
        (hs4_cg_ext R1 R2 x psi0 r psi u v Hr ltac:(fsetdec))).
  - cbn [subst_tm_tm]. apply GE_TyUnit. eapply uniq_remove_mid; eauto.
  - cbn [subst_tm_tm]. apply GE_TmUnit. eapply uniq_remove_mid; eauto.
  - cbn [subst_tm_tm]. apply GE_Bool. eapply uniq_remove_mid; eauto.
  - cbn [subst_tm_tm]. apply GE_True. eapply uniq_remove_mid; eauto.
  - cbn [subst_tm_tm]. apply GE_False. eapply uniq_remove_mid; eauto.
  - hs4_inst0 R1 z0 r R2 u v Hr. cbn [subst_tm_tm]. apply GE_If; auto.
  - hs4_inst0 R1 z0 r R2 u v Hr. cbn [subst_tm_tm] in *. eapply GE_IfTrue; eauto.
  - hs4_inst0 R1 z0 r R2 u v Hr. cbn [subst_tm_tm] in *. eapply GE_IfFalse; eauto.
  - (* CLeq *)
    hs4_inst0 R1 z0 r R2 u v Hr. apply CGE_Leq; auto.
  - (* CNLeq *)
    destruct (hs4_cglc Hr) as [lu lv].
    apply CGE_NLeq; auto; try apply s1_lc_subst; auto. eapply uniq_remove_mid; eauto.
Qed.

Lemma s4_GDefEq_subst : forall P1 x p P2 psi a b u v,
  GDefEq (P1 ++ (x ~ p) ++ P2) psi a b -> CGDefEq (P1 ++ P2) psi p u v ->
  GDefEq (P1 ++ P2) psi (subst_tm_tm u x a) (subst_tm_tm v x b).
Proof. intros. eapply (proj1 hs4_subst_c); eauto. Qed.
Lemma s4_CGDefEq_subst : forall P1 x p P2 psi q a b u v,
  CGDefEq (P1 ++ (x ~ p) ++ P2) psi q a b -> CGDefEq (P1 ++ P2) psi p u v ->
  CGDefEq (P1 ++ P2) psi q (subst_tm_tm u x a) (subst_tm_tm v x b).
Proof. intros. eapply (proj2 hs4_subst_c); eauto. Qed.

Lemma s4_DefEq_sym : forall P a b, DefEq P a b -> DefEq P b a.
Proof.
  intros P a b H. induction H.
  - eapply E_One. apply GE_Sym; eauto.
  - eapply E_Trans; eauto.
Qed.
Lemma s4_DefEq_lc : forall P a b, DefEq P a b -> lc_tm a /\ lc_tm b.
Proof.
  intros P a b H. induction H.
  - eapply s4_GDefEq_lc; eauto.
  - tauto.
Qed.
Lemma hs4_DefEq_weaken : forall P a b, DefEq P a b -> forall P3 P2 P1, P = P3 ++ P2 -> uniq (P3 ++ P1 ++ P2) ->
  DefEq (P3 ++ P1 ++ P2) a b.
Proof.
  intros P a b H. induction H; intros P3 P2 P1 E U; subst.
  - eapply E_One. apply s4_GDefEq_weaken; eauto.
  - eapply E_Trans; eauto.
Qed.
Lemma s4_DefEq_weaken : forall P3 P2 P1 a b, DefEq (P3 ++ P2) a b -> uniq (P3 ++ P1 ++ P2) ->
  DefEq (P3 ++ P1 ++ P2) a b.
Proof. intros. eapply hs4_DefEq_weaken; eauto. Qed.

Lemma hs4_DefEq_subst : forall P a b, DefEq P a b -> forall P1 x p P2 u, P = P1 ++ (x ~ p) ++ P2 ->
  (forall psi, CGDefEq (P1 ++ P2) psi p u u) ->
  DefEq (P1 ++ P2) (subst_tm_tm u x a) (subst_tm_tm u x b).
Proof.
  intros P a b H. induction H; intros P1 x p P2 u E Hu; subst.
  - eapply E_One. apply s4_GDefEq_subst with (p := p); eauto.
  - eapply E_Trans; eauto.
Qed.
Lemma s4_DefEq_subst : forall P1 x p P2 a b u,
  DefEq (P1 ++ (x ~ p) ++ P2) a b -> (forall psi, CGDefEq (P1 ++ P2) psi p u u) ->
  DefEq (P1 ++ P2) (subst_tm_tm u x a) (subst_tm_tm u x b).
Proof. intros. eapply hs4_DefEq_subst; eauto. Qed.

(* DefEq restricted to grades satisfying R *)
Inductive DefEqQ (R : grade -> Prop) : econtext -> tm -> tm -> Prop :=
 | EQ_One : forall P a b psi, R psi -> GDefEq P psi a b -> DefEqQ R P a b
 | EQ_Trans : forall P a b b0, DefEqQ R P a b0 -> DefEqQ R P b0 b -> DefEqQ R P a b.

Lemma s4_DefEqQ_sym : forall R P a b, DefEqQ R P a b -> DefEqQ R P b a.
Proof.
  intros R P a b H. induction H.
  - eapply EQ_One; eauto. apply GE_Sym; auto.
  - eapply EQ_Trans; eauto.
Qed.
Lemma s4_DefEqQ_DefEq : forall R P a b, DefEqQ R P a b -> DefEq P a b.
Proof.
  intros R P a b H. induction H.
  - eapply E_One; eauto.
  - eapply E_Trans; eauto.
Qed.
Lemma s4_DefEqQ_mono : forall (R R' : grade -> Prop) P a b, (forall psi, R psi -> R' psi) -> DefEqQ R P a b -> DefEqQ R' P a b.
Proof.
  intros R R' P a b HR H. induction H.
  - eapply EQ_One; eauto.
  - eapply EQ_Trans; eauto.
Qed.
Lemma hs4_DefEqQ_subst_rel : forall R P u v, DefEqQ R P u v -> forall P1 x p P2 t, P = P1 ++ P2 ->
  (forall psi, R psi -> p <= psi) ->
  (forall psi, R psi -> GDefEq (P1 ++ (x ~ p) ++ P2) psi t t) ->
  DefEq (P1 ++ P2) (subst_tm_tm u x t) (subst_tm_tm v x t).
Proof.
  intros R P u v H. induction H; intros P1 x p P2 t E H1 H2; subst.
  - eapply E_One. eapply s4_GDefEq_subst; eauto.
    apply CGE_Leq; auto.
  - eapply E_Trans; eauto.
Qed.
Lemma s4_DefEqQ_subst_rel : forall R P1 x p P2 t u v,
  (forall psi, R psi -> p <= psi) ->
  (forall psi, R psi -> GDefEq (P1 ++ (x ~ p) ++ P2) psi t t) ->
  DefEqQ R (P1 ++ P2) u v ->
  DefEq (P1 ++ P2) (subst_tm_tm u x t) (subst_tm_tm v x t).
Proof. intros. eapply hs4_DefEqQ_subst_rel; eauto. Qed.

(* ===================== PART 5: reduction-based characterisation, injectivity ===================== *)

Scheme hs5a_GDefEq_ind := Induction for GDefEq Sort Prop
  with hs5a_CGDefEq_ind := Induction for CGDefEq Sort Prop.
Combined Scheme hs5a_GDefEq_mutind from hs5a_GDefEq_ind, hs5a_CGDefEq_ind.

Definition hs5a_KP (P : econtext) (psi : grade) (a b : tm) : Prop :=
  GE0 P psi a a /\ GE0 P psi b b /\
  exists a' b', Pars a a' /\ Pars b b' /\ GE0 P psi a' b'.
Definition hs5a_CKP (P : econtext) (psi p : grade) (a b : tm) : Prop :=
  CG0 P psi p a a /\ CG0 P psi p b b /\
  exists a' b', Pars a a' /\ Pars b b' /\ CG0 P psi p a' b'.


(* wrappers with implicit arguments *)
Lemma hs5a_GE0_lc {P psi a b} (H : GE0 P psi a b) : lc_tm a /\ lc_tm b. Proof. exact (s3_GE0_lc _ _ _ _ H). Qed.
Lemma hs5a_CG0_lc {P psi p a b} (H : CG0 P psi p a b) : lc_tm a /\ lc_tm b. Proof. exact (s3_CG0_lc _ _ _ _ _ H). Qed.
Lemma hs5a_GE0_sym {P psi a b} (H : GE0 P psi a b) : GE0 P psi b a. Proof. exact (s3_GE0_sym _ _ _ _ H). Qed.
Lemma hs5a_GE0_trans {P psi a b c} (H : GE0 P psi a b) (H' : GE0 P psi b c) : GE0 P psi a c.
Proof. exact (s3_GE0_trans _ _ _ _ _ H H'). Qed.
Lemma hs5a_Pars_sim {P psi a b a'} (H : GE0 P psi a b) (H' : Pars a a') : exists b', Pars b b' /\ GE0 P psi a' b'.
Proof. exact (s3_GE0_Pars_sim _ _ _ _ _ H H'). Qed.
Lemma hs5a_confl {a b c} (H : Pars a b) (H' : Pars a c) : exists d, Pars b d /\ Pars c d.
Proof. exact (s2_Pars_confluence _ _ _ H H'). Qed.
Lemma hs5a_Pars_lc_r {a b} (H : Pars a b) : lc_tm b. Proof. exact (s2_Pars_lc_r _ _ H). Qed.
Lemma hs5a_Par_lc_r {a b} (H : Par a b) : lc_tm b. Proof. exact (s2_Par_lc_r _ _ H). Qed.
Lemma hs5a_Par_lc_l {a b} (H : Par a b) : lc_tm a. Proof. exact (s2_Par_lc_l _ _ H). Qed.
Lemma hs5a_Par_refl {a} (H : lc_tm a) : Par a a. Proof. exact (s2_Par_refl _ H). Qed.
Lemma hs5a_Pars_trans {a b c} (H : Pars a b) (H' : Pars b c) : Pars a c. Proof. exact (s2_Pars_trans _ _ _ H H'). Qed.
Lemma hs5a_Pars_Abs_inv {psi A a X} (H : Pars (a_Abs psi A a) X) :
  exists A' a' L, X = a_Abs psi A' a' /\ Pars A A' /\
    (forall x, x \notin L -> Pars (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x))).
Proof. exact (s2_Pars_Abs_inv _ _ _ _ H). Qed.
Lemma hs5a_Pars_Box_inv {psi a X} (H : Pars (a_Box psi a) X) : exists a', X = a_Box psi a' /\ Pars a a'.
Proof. exact (s2_Pars_Box_inv _ _ _ H). Qed.
Lemma hs5a_Pars_SPair_inv {a psi b X} (H : Pars (a_SPair a psi b) X) :
  exists a' b', X = a_SPair a' psi b' /\ Pars a a' /\ Pars b b'.
Proof. exact (s2_Pars_SPair_inv _ _ _ _ H). Qed.
Lemma hs5a_Pars_Refl_inv {X} (H : Pars a_Refl X) : X = a_Refl. Proof. exact (s2_Pars_Refl_inv _ H). Qed.
Lemma hs5a_Pars_True_inv {X} (H : Pars a_True X) : X = a_True. Proof. exact (s2_Pars_True_inv _ H). Qed.
Lemma hs5a_Pars_False_inv {X} (H : Pars a_False X) : X = a_False. Proof. exact (s2_Pars_False_inv _ H). Qed.

Lemma hs5a_CG0_GE0 : forall P psi p a b, p <= psi -> CG0 P psi p a b -> GE0 P psi a b.
Proof.
  intros P psi p a b H H0. inversion H0; subst.
  - assumption.
  - exfalso. apply H3. exact H.
Qed.

(* ---- inversion lemmas ---- *)
Lemma hs5a_Abs_both : forall P psi psi0 A0 b0 A1 b1,
  GE0 P psi (a_Abs psi0 A0 b0) (a_Abs psi0 A1 b1) ->
  lc_tm A0 /\ lc_tm A1 /\ exists L, forall x, x \notin L ->
    GE0 ((x ~ psi0) ++ P) psi (open_tm_wrt_tm b0 (a_Var_f x)) (open_tm_wrt_tm b1 (a_Var_f x)).
Proof.
  intros. inversion H; subst. split; [assumption|]. split; [assumption|]. exists L. assumption.
Qed.
Arguments hs5a_Abs_both {P psi psi0 A0 b0 A1 b1} _.
Lemma hs5a_Abs_r : forall P psi X psi0 A1 b1, GE0 P psi X (a_Abs psi0 A1 b1) ->
  exists A0 b0 L, X = a_Abs psi0 A0 b0 /\ lc_tm A0 /\ lc_tm A1 /\ forall x, x \notin L ->
    GE0 ((x ~ psi0) ++ P) psi (open_tm_wrt_tm b0 (a_Var_f x)) (open_tm_wrt_tm b1 (a_Var_f x)).
Proof.
  intros. inversion H; subst. exists A0, b0, L. repeat split; assumption.
Qed.
Arguments hs5a_Abs_r {P psi X psi0 A1 b1} _.
Lemma hs5a_Box_r : forall P psi X psi0 b, GE0 P psi X (a_Box psi0 b) ->
  exists a, X = a_Box psi0 a /\ CG0 P psi psi0 a b.
Proof.
  intros. inversion H; subst. exists a. split; [reflexivity | assumption].
Qed.
Arguments hs5a_Box_r {P psi X psi0 b} _.
Lemma hs5a_SPair_r : forall P psi X a2 psi0 b2, GE0 P psi X (a_SPair a2 psi0 b2) ->
  exists a1 b1, X = a_SPair a1 psi0 b1 /\ CG0 P psi psi0 a1 a2 /\ GE0 P psi b1 b2.
Proof.
  intros. inversion H; subst. exists a0, b0. repeat split; assumption.
Qed.
Arguments hs5a_SPair_r {P psi X a2 psi0 b2} _.
Lemma hs5a_Refl_r : forall P psi X, GE0 P psi X a_Refl -> X = a_Refl.
Proof. intros. inversion H; subst. reflexivity. Qed.
Arguments hs5a_Refl_r {P psi X} _.
Lemma hs5a_True_r : forall P psi X, GE0 P psi X a_True -> X = a_True.
Proof. intros. inversion H; subst. reflexivity. Qed.
Arguments hs5a_True_r {P psi X} _.
Lemma hs5a_False_r : forall P psi X, GE0 P psi X a_False -> X = a_False.
Proof. intros. inversion H; subst. reflexivity. Qed.
Arguments hs5a_False_r {P psi X} _.

(* ---- open / substitution ---- *)
Lemma hs5a_GE0_open : forall P psi psi0 B0 B1 L u v,
  (forall x, x \notin L -> GE0 ((x ~ psi0) ++ P) psi (open_tm_wrt_tm B0 (a_Var_f x)) (open_tm_wrt_tm B1 (a_Var_f x))) ->
  CG0 P psi psi0 u v -> GE0 P psi (open_tm_wrt_tm B0 u) (open_tm_wrt_tm B1 v).
Proof.
  intros P psi psi0 B0 B1 L u v H Hc.
  destruct (atom_fresh (L `union` fv_tm_tm_tm B0 `union` fv_tm_tm_tm B1)) as [x Hx].
  rewrite (s1_subst_intro B0 u x); [|fsetdec].
  rewrite (s1_subst_intro B1 v x); [|fsetdec].
  apply (s3_GE0_subst nil x psi0 P psi (open_tm_wrt_tm B0 (a_Var_f x)) (open_tm_wrt_tm B1 (a_Var_f x)) u v).
  - simpl. apply H. fsetdec.
  - simpl. exact Hc.
Qed.
Arguments hs5a_GE0_open {P psi psi0 B0 B1 L u v} _ _.

(* reducts of the opened bodies of a binder can be taken uniformly *)
Lemma hs5a_body_red : forall P psi psi0 B0 B1 L,
  (forall x, x \notin L -> exists c d, Pars (open_tm_wrt_tm B0 (a_Var_f x)) c /\
     Pars (open_tm_wrt_tm B1 (a_Var_f x)) d /\ GE0 ((x ~ psi0) ++ P) psi c d) ->
  exists B0' B1', (forall y, Pars (open_tm_wrt_tm B0 (a_Var_f y)) (open_tm_wrt_tm B0' (a_Var_f y))) /\
    (forall y, Pars (open_tm_wrt_tm B1 (a_Var_f y)) (open_tm_wrt_tm B1' (a_Var_f y))) /\
    (forall x, x \notin dom P -> GE0 ((x ~ psi0) ++ P) psi (open_tm_wrt_tm B0' (a_Var_f x)) (open_tm_wrt_tm B1' (a_Var_f x))).
Proof.
  intros P psi psi0 B0 B1 L H.
  destruct (atom_fresh (L `union` fv_tm_tm_tm B0 `union` fv_tm_tm_tm B1)) as [x0 Hx0].
  destruct (H x0 ltac:(fsetdec)) as [c [d [Hc [Hd Hg]]]].
  destruct (s2_Pars_body_exists B0 x0 c ltac:(fsetdec) Hc) as [B0' [HB0 [Hc' Hf0]]].
  destruct (s2_Pars_body_exists B1 x0 d ltac:(fsetdec) Hd) as [B1' [HB1 [Hd' Hf1]]].
  exists B0', B1'. split; [exact HB0|]. split; [exact HB1|].
  intros x Hx. subst c d.
  pose proof (s3_GE0_rename _ _ _ x _ _ _ Hg Hx) as Hr.
  rewrite <- (s1_subst_intro B0' (a_Var_f x) x0 Hf0) in Hr.
  rewrite <- (s1_subst_intro B1' (a_Var_f x) x0 Hf1) in Hr.
  exact Hr.
Qed.

Lemma hs5a_Pars_beta : forall psi0 A a b L,
  lc_tm A -> lc_tm b -> (forall x, x \notin L -> lc_tm (open_tm_wrt_tm a (a_Var_f x))) ->
  Pars (a_App (a_Abs psi0 A a) psi0 b) (open_tm_wrt_tm a b).
Proof.
  intros psi0 A a b L HA Hb Ha.
  assert (Hp : Par (a_App (a_Abs psi0 A a) psi0 b) (open_tm_wrt_tm a b)).
  { apply (Par_AppAbs L psi0 A A a a b b).
    - apply hs5a_Par_refl. exact HA.
    - intros x Hx. apply hs5a_Par_refl. apply Ha. exact Hx.
    - apply hs5a_Par_refl. exact Hb. }
  eapply Pars_step; [exact Hp|]. apply Pars_refl. eapply hs5a_Par_lc_r. exact Hp.
Qed.

(* ---- case lemmas ---- *)
Lemma hs5a_K_refl : forall P psi a, GE0 P psi a a -> hs5a_KP P psi a a.
Proof.
  intros P psi a H. destruct (hs5a_GE0_lc H) as [Hl _].
  split; [exact H|]. split; [exact H|].
  exists a, a. repeat split; try (apply Pars_refl; exact Hl); exact H.
Qed.

Lemma hs5a_K_Sym : forall P psi a b, hs5a_KP P psi a b -> hs5a_KP P psi b a.
Proof.
  intros P psi a b (Ha & Hb & a' & b' & Pa & Pb & G).
  split; [exact Hb|]. split; [exact Ha|]. exists b', a'. repeat split; try assumption.
  apply hs5a_GE0_sym. exact G.
Qed.

Lemma hs5a_K_Trans : forall P psi a b b0, hs5a_KP P psi a b0 -> hs5a_KP P psi b0 b -> hs5a_KP P psi a b.
Proof.
  intros P psi a b b0 (Ha & Hb0 & a' & b0' & Pa & Pb0 & G1) (_ & Hb & b0'' & b' & Pb0'' & Pb & G2).
  destruct (hs5a_confl Pb0 Pb0'') as [e [Pe1 Pe2]].
  destruct (hs5a_Pars_sim (hs5a_GE0_sym G1) Pe1) as [a'' [Pa'' G3]].
  destruct (hs5a_Pars_sim G2 Pe2) as [b'' [Pb'' G4]].
  split; [exact Ha|]. split; [exact Hb|]. exists a'', b''. split; [|split].
  - eapply hs5a_Pars_trans; eassumption.
  - eapply hs5a_Pars_trans; eassumption.
  - eapply hs5a_GE0_trans; [apply hs5a_GE0_sym; exact G3|exact G4].
Qed.

Lemma hs5a_K_App : forall P psi b0 psi0 a0 b1 a1,
  hs5a_KP P psi b0 b1 -> hs5a_CKP P psi psi0 a0 a1 ->
  hs5a_KP P psi (a_App b0 psi0 a0) (a_App b1 psi0 a1).
Proof.
  intros P psi b0 psi0 a0 b1 a1 (Hb0 & Hb1 & b0' & b1' & Pb0 & Pb1 & Gb) (Ha0 & Ha1 & a0' & a1' & Pa0 & Pa1 & Ga).
  split; [apply G0_App; assumption|]. split; [apply G0_App; assumption|].
  exists (a_App b0' psi0 a0'), (a_App b1' psi0 a1'). repeat split.
  - apply s2_Pars_App; assumption.
  - apply s2_Pars_App; assumption.
  - apply G0_App; assumption.
Qed.

Lemma hs5a_K_Abs : forall L P psi psi0 A0 b0 A1 b1,
  lc_tm A0 -> lc_tm A1 ->
  (forall x, x \notin L -> hs5a_KP ((x ~ psi0) ++ P) psi (open_tm_wrt_tm b0 (a_Var_f x)) (open_tm_wrt_tm b1 (a_Var_f x))) ->
  hs5a_KP P psi (a_Abs psi0 A0 b0) (a_Abs psi0 A1 b1).
Proof.
  intros L P psi psi0 A0 b0 A1 b1 H0 H1 H.
  split; [apply (G0_Abs L); try assumption; intros x Hx; apply H; exact Hx|].
  split; [apply (G0_Abs L); try assumption; intros x Hx; apply H; exact Hx|].
  destruct (hs5a_body_red P psi psi0 b0 b1 L (fun x Hx => proj2 (proj2 (H x Hx)))) as (B0' & B1' & HB0 & HB1 & HG).
  exists (a_Abs psi0 A0 B0'), (a_Abs psi0 A1 B1'). split; [|split].
  - apply (s2_Pars_Abs empty); [apply Pars_refl; exact H0 | intros y _; apply HB0].
  - apply (s2_Pars_Abs empty); [apply Pars_refl; exact H1 | intros y _; apply HB1].
  - apply (G0_Abs (dom P)); try assumption.
Qed.

Lemma hs5a_K_Pi : forall L P psi psi0 A0 B0 A1 B1,
  hs5a_KP P psi A0 A1 ->
  (forall x, x \notin L -> hs5a_KP ((x ~ psi0) ++ P) psi (open_tm_wrt_tm B0 (a_Var_f x)) (open_tm_wrt_tm B1 (a_Var_f x))) ->
  hs5a_KP P psi (a_Pi psi0 A0 B0) (a_Pi psi0 A1 B1).
Proof.
  intros L P psi psi0 A0 B0 A1 B1 (HA0 & HA1 & A0' & A1' & PA0 & PA1 & GA) H.
  split; [apply (G0_Pi L); [exact HA0 | intros x Hx; apply H; exact Hx]|].
  split; [apply (G0_Pi L); [exact HA1 | intros x Hx; apply H; exact Hx]|].
  destruct (hs5a_body_red P psi psi0 B0 B1 L (fun x Hx => proj2 (proj2 (H x Hx)))) as (B0' & B1' & HB0 & HB1 & HG).
  exists (a_Pi psi0 A0' B0'), (a_Pi psi0 A1' B1'). split; [|split].
  - apply (s2_Pars_Pi empty); [exact PA0 | intros y _; apply HB0].
  - apply (s2_Pars_Pi empty); [exact PA1 | intros y _; apply HB1].
  - apply (G0_Pi (dom P)); [exact GA|]. intros x Hx. apply HG. exact Hx.
Qed.

Lemma hs5a_K_SSigma : forall L P psi psi0 A0 B0 A1 B1,
  hs5a_KP P psi A0 A1 ->
  (forall x, x \notin L -> hs5a_KP ((x ~ psi0) ++ P) psi (open_tm_wrt_tm B0 (a_Var_f x)) (open_tm_wrt_tm B1 (a_Var_f x))) ->
  hs5a_KP P psi (a_SSigma psi0 A0 B0) (a_SSigma psi0 A1 B1).
Proof.
  intros L P psi psi0 A0 B0 A1 B1 (HA0 & HA1 & A0' & A1' & PA0 & PA1 & GA) H.
  split; [apply (G0_SSigma L); [exact HA0 | intros x Hx; apply H; exact Hx]|].
  split; [apply (G0_SSigma L); [exact HA1 | intros x Hx; apply H; exact Hx]|].
  destruct (hs5a_body_red P psi psi0 B0 B1 L (fun x Hx => proj2 (proj2 (H x Hx)))) as (B0' & B1' & HB0 & HB1 & HG).
  exists (a_SSigma psi0 A0' B0'), (a_SSigma psi0 A1' B1'). split; [|split].
  - apply (s2_Pars_SSigma empty); [exact PA0 | intros y _; apply HB0].
  - apply (s2_Pars_SSigma empty); [exact PA1 | intros y _; apply HB1].
  - apply (G0_SSigma (dom P)); [exact GA|]. intros x Hx. apply HG. exact Hx.
Qed.

Lemma hs5a_K_Transp : forall P psi a0 b0 a1 b1,
  hs5a_KP P psi a0 a1 -> hs5a_KP P psi b0 b1 -> hs5a_KP P psi (a_Transp a0 b0) (a_Transp a1 b1).
Proof.
  intros P psi a0 b0 a1 b1 (Ha0 & Ha1 & a0' & a1' & Pa0 & Pa1 & Ga) (Hb0 & Hb1 & b0' & b1' & Pb0 & Pb1 & Gb).
  split; [apply G0_Transp; assumption|]. split; [apply G0_Transp; assumption|].
  exists (a_Transp a0' b0'), (a_Transp a1' b1'). repeat split.
  - apply s2_Pars_Transp; assumption.
  - apply s2_Pars_Transp; assumption.
  - apply G0_Transp; assumption.
Qed.

Lemma hs5a_K_CEq : forall P psi psi0 a0 b0 psi1 A0 a1 b1 A1,
  lc_tm A0 -> lc_tm A1 -> hs5a_KP P psi a0 a1 -> hs5a_KP P psi b0 b1 -> psi0 <= psi ->
  hs5a_KP P psi (a_CEq psi0 a0 b0 psi1 A0) (a_CEq psi0 a1 b1 psi1 A1).
Proof.
  intros P psi psi0 a0 b0 psi1 A0 a1 b1 A1 H0 H1 (Ha0 & Ha1 & a0' & a1' & Pa0 & Pa1 & Ga) (Hb0 & Hb1 & b0' & b1' & Pb0 & Pb1 & Gb) Hle.
  split; [apply G0_CEq; assumption|]. split; [apply G0_CEq; assumption|].
  exists (a_CEq psi0 a0' b0' psi1 A0), (a_CEq psi0 a1' b1' psi1 A1). repeat split.
  - apply s2_Pars_CEq; try assumption. apply Pars_refl. exact H0.
  - apply s2_Pars_CEq; try assumption. apply Pars_refl. exact H1.
  - apply G0_CEq; try assumption.
Qed.

Lemma hs5a_K_T : forall P psi psi0 A B, hs5a_KP P psi A B -> hs5a_KP P psi (a_T psi0 A) (a_T psi0 B).
Proof.
  intros P psi psi0 A B (HA & HB & A' & B' & PA & PB & G).
  split; [apply G0_T; assumption|]. split; [apply G0_T; assumption|].
  exists (a_T psi0 A'), (a_T psi0 B'). repeat split.
  - apply s2_Pars_T; assumption.
  - apply s2_Pars_T; assumption.
  - apply G0_T; assumption.
Qed.

Lemma hs5a_K_Box : forall P psi psi0 a b, hs5a_CKP P psi psi0 a b -> hs5a_KP P psi (a_Box psi0 a) (a_Box psi0 b).
Proof.
  intros P psi psi0 a b (HA & HB & A' & B' & PA & PB & G).
  split; [apply G0_Box; assumption|]. split; [apply G0_Box; assumption|].
  exists (a_Box psi0 A'), (a_Box psi0 B'). repeat split.
  - apply s2_Pars_Box; assumption.
  - apply s2_Pars_Box; assumption.
  - apply G0_Box; assumption.
Qed.

Lemma hs5a_K_Unbox : forall P psi psi0 a b, hs5a_KP P psi a b -> psi0 <= psi ->
  hs5a_KP P psi (a_Unbox psi0 a) (a_Unbox psi0 b).
Proof.
  intros P psi psi0 a b (HA & HB & A' & B' & PA & PB & G) Hle.
  split; [apply G0_Unbox; assumption|]. split; [apply G0_Unbox; assumption|].
  exists (a_Unbox psi0 A'), (a_Unbox psi0 B'). repeat split.
  - apply s2_Pars_Unbox; assumption.
  - apply s2_Pars_Unbox; assumption.
  - apply G0_Unbox; assumption.
Qed.

Lemma hs5a_K_Proj1 : forall P psi psi0 a b, hs5a_KP P psi a b -> psi0 <= psi ->
  hs5a_KP P psi (a_Proj1 psi0 a) (a_Proj1 psi0 b).
Proof.
  intros P psi psi0 a b (HA & HB & A' & B' & PA & PB & G) Hle.
  split; [apply G0_Proj1; assumption|]. split; [apply G0_Proj1; assumption|].
  exists (a_Proj1 psi0 A'), (a_Proj1 psi0 B'). repeat split.
  - apply s2_Pars_Proj1; assumption.
  - apply s2_Pars_Proj1; assumption.
  - apply G0_Proj1; assumption.
Qed.

Lemma hs5a_K_Proj2 : forall P psi psi0 a b, hs5a_KP P psi a b ->
  hs5a_KP P psi (a_Proj2 psi0 a) (a_Proj2 psi0 b).
Proof.
  intros P psi psi0 a b (HA & HB & A' & B' & PA & PB & G).
  split; [apply G0_Proj2; assumption|]. split; [apply G0_Proj2; assumption|].
  exists (a_Proj2 psi0 A'), (a_Proj2 psi0 B'). repeat split.
  - apply s2_Pars_Proj2; assumption.
  - apply s2_Pars_Proj2; assumption.
  - apply G0_Proj2; assumption.
Qed.

Lemma hs5a_K_SPair : forall P psi a0 psi0 b0 a1 b1,
  hs5a_CKP P psi psi0 a0 a1 -> hs5a_KP P psi b0 b1 ->
  hs5a_KP P psi (a_SPair a0 psi0 b0) (a_SPair a1 psi0 b1).
Proof.
  intros P psi a0 psi0 b0 a1 b1 (Ha0 & Ha1 & a0' & a1' & Pa0 & Pa1 & Ga) (Hb0 & Hb1 & b0' & b1' & Pb0 & Pb1 & Gb).
  split; [apply G0_SPair; assumption|]. split; [apply G0_SPair; assumption|].
  exists (a_SPair a0' psi0 b0'), (a_SPair a1' psi0 b1'). repeat split.
  - apply s2_Pars_SPair; assumption.
  - apply s2_Pars_SPair; assumption.
  - apply G0_SPair; assumption.
Qed.

Lemma hs5a_K_If : forall P psi a0 b0 b1 a1 b2 b3,
  hs5a_KP P psi a0 a1 -> hs5a_KP P psi b0 b2 -> hs5a_KP P psi b1 b3 ->
  hs5a_KP P psi (a_If a0 b0 b1) (a_If a1 b2 b3).
Proof.
  intros P psi a0 b0 b1 a1 b2 b3 (Ha0 & Ha1 & a0' & a1' & Pa0 & Pa1 & Ga) (Hb0 & Hb1 & b0' & b1' & Pb0 & Pb1 & Gb)
    (Hc0 & Hc1 & c0' & c1' & Pc0 & Pc1 & Gc).
  split; [apply G0_If; assumption|]. split; [apply G0_If; assumption|].
  exists (a_If a0' b0' c0'), (a_If a1' b1' c1'). repeat split.
  - apply s2_Pars_If; assumption.
  - apply s2_Pars_If; assumption.
  - apply G0_If; assumption.
Qed.

Lemma hs5a_K_AppAbs : forall P psi a psi0 b0 a0 b1 A,
  hs5a_KP P psi a (a_Abs psi0 A a0) -> hs5a_CKP P psi psi0 b0 b1 ->
  hs5a_KP P psi (a_App a psi0 b0) (open_tm_wrt_tm a0 b1).
Proof.
  intros P psi a psi0 b0 a0 b1 A (Ha & Hab & a' & X & Pa & PX & GX) (Hb0 & Hb1 & b0' & b1' & Pb0 & Pb1 & Gb).
  destruct (hs5a_Abs_both Hab) as (lcA & _ & L1 & H1).
  destruct (hs5a_Pars_Abs_inv PX) as (A' & a0' & L2 & -> & PA & Pa0).
  destruct (hs5a_Abs_r GX) as (A'' & a'' & L3 & -> & lcA'' & lcA' & H3).
  split; [apply G0_App; assumption|]. split.
  - apply (hs5a_GE0_open H1 Hb1).
  - exists (open_tm_wrt_tm a'' b0'), (open_tm_wrt_tm a0' b1'). split; [|split].
    + eapply hs5a_Pars_trans; [apply s2_Pars_App; [exact Pa | exact Pb0]|].
      apply (hs5a_Pars_beta psi0 A'' a'' b0' L3); [exact lcA'' | eapply hs5a_Pars_lc_r; exact Pb0 | ].
      intros x Hx. exact (proj1 (hs5a_GE0_lc (H3 x Hx))).
    + apply (s2_Pars_open_body L2); [exact Pa0 | exact Pb1].
    + apply (hs5a_GE0_open H3 Gb).
Qed.

Lemma hs5a_K_TranspRefl : forall P psi a0 b0 b1,
  hs5a_KP P psi a0 a_Refl -> hs5a_KP P psi b0 b1 -> hs5a_KP P psi (a_Transp a0 b0) b1.
Proof.
  intros P psi a0 b0 b1 (Ha0 & _ & a' & X & Pa & PX & GX) (Hb0 & Hb1 & b0' & b1' & Pb0 & Pb1 & Gb).
  rewrite (hs5a_Pars_Refl_inv PX) in GX.
  rewrite (hs5a_Refl_r GX) in Pa.
  split; [apply G0_Transp; assumption|]. split; [exact Hb1|].
  exists b0', b1'. split; [|split]; try assumption.
  eapply hs5a_Pars_trans; [apply s2_Pars_Transp; [exact Pa | exact Pb0]|].
  eapply Pars_step; [apply Par_TranspRefl; apply hs5a_Par_refl; eapply hs5a_Pars_lc_r; exact Pb0|].
  apply Pars_refl. eapply hs5a_Pars_lc_r; exact Pb0.
Qed.

Lemma hs5a_K_UnboxBox : forall P psi psi0 a b,
  hs5a_KP P psi a (a_Box psi0 b) -> psi0 <= psi -> hs5a_KP P psi (a_Unbox psi0 a) b.
Proof.
  intros P psi psi0 a b (Ha & Hab & a' & X & Pa & PX & GX) Hle.
  destruct (hs5a_Pars_Box_inv PX) as (b' & -> & Pb).
  destruct (hs5a_Box_r GX) as (a'' & -> & Hc).
  destruct (hs5a_Box_r Hab) as (b2 & Eq & Hcb). injection Eq as Eq. subst b2.
  assert (Hbb : GE0 P psi b b) by (eapply hs5a_CG0_GE0; [exact Hle | exact Hcb]).
  split; [apply G0_Unbox; assumption|]. split; [exact Hbb|].
  exists a'', b'. split; [|split]; try assumption.
  - eapply hs5a_Pars_trans; [apply s2_Pars_Unbox; exact Pa|].
    destruct (hs5a_CG0_lc Hc) as [lca _].
    eapply Pars_step; [apply Par_UnboxBox; apply hs5a_Par_refl; exact lca|]. apply Pars_refl. exact lca.
  - eapply hs5a_CG0_GE0; eassumption.
Qed.

Lemma hs5a_K_Proj1Beta : forall P psi psi0 b a1 a2,
  hs5a_KP P psi b (a_SPair a1 psi0 a2) -> psi0 <= psi -> hs5a_KP P psi (a_Proj1 psi0 b) a1.
Proof.
  intros P psi psi0 b a1 a2 (Hb & Hab & a' & X & Pa & PX & GX) Hle.
  destruct (hs5a_Pars_SPair_inv PX) as (a1' & a2' & -> & P1 & P2).
  destruct (hs5a_SPair_r GX) as (a1'' & a2'' & -> & Hc & Hg).
  destruct (hs5a_SPair_r Hab) as (c1 & c2 & Eq & Hc1 & Hg2). injection Eq as E1 E2. subst c1 c2.
  assert (Hbb : GE0 P psi a1 a1) by (eapply hs5a_CG0_GE0; [exact Hle | exact Hc1]).
  split; [apply G0_Proj1; assumption|]. split; [exact Hbb|].
  exists a1'', a1'. split; [|split]; try assumption.
  - eapply hs5a_Pars_trans; [apply s2_Pars_Proj1; exact Pa|].
    destruct (hs5a_CG0_lc Hc) as [lca _]. destruct (hs5a_GE0_lc Hg) as [lcb _].
    eapply Pars_step; [apply (Par_Proj1Beta psi0 a1'' a1'' a2'' a2''); apply hs5a_Par_refl; assumption|]. apply Pars_refl. exact lca.
  - eapply hs5a_CG0_GE0; eassumption.
Qed.

Lemma hs5a_K_Proj2Beta : forall P psi psi0 b a2 a1,
  hs5a_KP P psi b (a_SPair a1 psi0 a2) -> hs5a_KP P psi (a_Proj2 psi0 b) a2.
Proof.
  intros P psi psi0 b a2 a1 (Hb & Hab & a' & X & Pa & PX & GX).
  destruct (hs5a_Pars_SPair_inv PX) as (a1' & a2' & -> & P1 & P2).
  destruct (hs5a_SPair_r GX) as (a1'' & a2'' & -> & Hc & Hg).
  destruct (hs5a_SPair_r Hab) as (c1 & c2 & Eq & Hc1 & Hg2). injection Eq as E1 E2. subst c1 c2.
  split; [apply G0_Proj2; assumption|]. split; [exact Hg2|].
  exists a2'', a2'. split; [|split]; try assumption.
  - eapply hs5a_Pars_trans; [apply s2_Pars_Proj2; exact Pa|].
    destruct (hs5a_CG0_lc Hc) as [lca _]. destruct (hs5a_GE0_lc Hg) as [lcb _].
    eapply Pars_step; [apply (Par_Proj2Beta psi0 a1'' a1'' a2'' a2''); apply hs5a_Par_refl; assumption|]. apply Pars_refl. exact lcb.
Qed.

Lemma hs5a_K_IfTrue : forall P psi a0 b0 b1 b2 b3,
  hs5a_KP P psi a0 a_True -> hs5a_KP P psi b0 b2 -> hs5a_KP P psi b1 b3 ->
  hs5a_KP P psi (a_If a0 b0 b1) b2.
Proof.
  intros P psi a0 b0 b1 b2 b3 (Ha0 & _ & a' & X & Pa & PX & GX) (Hb0 & Hb2 & b0' & b2' & Pb0 & Pb2 & Gb)
    (Hc0 & _ & c0' & c3' & Pc0 & Pc3 & Gc).
  rewrite (hs5a_Pars_True_inv PX) in GX.
  rewrite (hs5a_True_r GX) in Pa.
  split; [apply G0_If; assumption|]. split; [exact Hb2|].
  exists b0', b2'. split; [|split]; try assumption.
  eapply hs5a_Pars_trans; [apply s2_Pars_If; [exact Pa | exact Pb0 | exact Pc0]|].
  eapply Pars_step; [apply (Par_IfTrue b0' b0' c0' c0'); apply hs5a_Par_refl; eapply hs5a_Pars_lc_r; eassumption|].
  apply Pars_refl. eapply hs5a_Pars_lc_r; exact Pb0.
Qed.

Lemma hs5a_K_IfFalse : forall P psi a0 b0 b1 b3 b2,
  hs5a_KP P psi a0 a_False -> hs5a_KP P psi b0 b2 -> hs5a_KP P psi b1 b3 ->
  hs5a_KP P psi (a_If a0 b0 b1) b3.
Proof.
  intros P psi a0 b0 b1 b3 b2 (Ha0 & _ & a' & X & Pa & PX & GX) (Hb0 & Hb2 & b0' & b2' & Pb0 & Pb2 & Gb)
    (Hc0 & Hc3 & c0' & c3' & Pc0 & Pc3 & Gc).
  rewrite (hs5a_Pars_False_inv PX) in GX.
  rewrite (hs5a_False_r GX) in Pa.
  split; [apply G0_If; assumption|]. split; [exact Hc3|].
  exists c0', c3'. split; [|split]; try assumption.
  eapply hs5a_Pars_trans; [apply s2_Pars_If; [exact Pa | exact Pb0 | exact Pc0]|].
  eapply Pars_step; [apply (Par_IfFalse b0' b0' c0' c0'); apply hs5a_Par_refl; eapply hs5a_Pars_lc_r; eassumption|].
  apply Pars_refl. eapply hs5a_Pars_lc_r; exact Pc0.
Qed.

Lemma hs5a_CK_Leq : forall P psi p a b, p <= psi -> hs5a_KP P psi a b -> hs5a_CKP P psi p a b.
Proof.
  intros P psi p a b Hle (Ha & Hb & a' & b' & Pa & Pb & G).
  split; [apply CG0_Leq; assumption|]. split; [apply CG0_Leq; assumption|].
  exists a', b'. repeat split; try assumption. apply CG0_Leq; assumption.
Qed.

Lemma hs5a_CK_NLeq : forall P psi p a b, lc_tm a -> lc_tm b -> ~ (p <= psi) -> uniq P -> hs5a_CKP P psi p a b.
Proof.
  intros P psi p a b H1 H2 H3 H4.
  split; [apply CG0_NLeq; assumption|]. split; [apply CG0_NLeq; assumption|].
  exists a, b. repeat split; try (apply Pars_refl; assumption). apply CG0_NLeq; assumption.
Qed.


Lemma hs5a_K_all :
  (forall P psi a b, GDefEq P psi a b -> hs5a_KP P psi a b) /\
  (forall P psi p a b, CGDefEq P psi p a b -> hs5a_CKP P psi p a b).
Proof.
  apply (hs5a_GDefEq_mutind (fun P psi a b _ => hs5a_KP P psi a b) (fun P psi p a b _ => hs5a_CKP P psi p a b)).
  - intros. apply hs5a_K_refl. eapply G0_Var; eassumption.
  - intros. apply hs5a_K_refl. apply G0_Type; assumption.
  - intros. apply hs5a_K_Sym; assumption.
  - intros P psi a b b0 _ H1 _ H2. eapply hs5a_K_Trans; eassumption.
  - intros. apply hs5a_K_App; assumption.
  - intros L P psi psi0 A0 b0 A1 b1 H0 H1 _ H. apply (hs5a_K_Abs L); assumption.
  - intros L P psi psi0 A0 b0 A1 b1 _ H0 _ H. apply (hs5a_K_Pi L); assumption.
  - intros. eapply hs5a_K_AppAbs; eassumption.
  - intros. apply hs5a_K_refl. apply G0_Refl; assumption.
  - intros. apply hs5a_K_Transp; assumption.
  - intros. apply hs5a_K_CEq; assumption.
  - intros. eapply hs5a_K_TranspRefl; eassumption.
  - intros. apply hs5a_K_T; assumption.
  - intros. apply hs5a_K_Box; assumption.
  - intros. apply hs5a_K_Unbox; assumption.
  - intros. eapply hs5a_K_UnboxBox; eassumption.
  - intros. apply hs5a_K_Proj1; assumption.
  - intros. apply hs5a_K_Proj2; assumption.
  - intros. eapply hs5a_K_Proj1Beta; eassumption.
  - intros. eapply hs5a_K_Proj2Beta; eassumption.
  - intros. apply hs5a_K_SPair; assumption.
  - intros L P psi psi0 A0 B0 A1 B1 _ H0 _ H. apply (hs5a_K_SSigma L); assumption.
  - intros. apply hs5a_K_refl. apply G0_TyUnit; assumption.
  - intros. apply hs5a_K_refl. apply G0_TmUnit; assumption.
  - intros. apply hs5a_K_refl. apply G0_Bool; assumption.
  - intros. apply hs5a_K_refl. apply G0_True; assumption.
  - intros. apply hs5a_K_refl. apply G0_False; assumption.
  - intros. apply hs5a_K_If; assumption.
  - intros. eapply hs5a_K_IfTrue; eassumption.
  - intros. eapply hs5a_K_IfFalse; eassumption.
  - intros. apply hs5a_CK_Leq; assumption.
  - intros. apply hs5a_CK_NLeq; assumption.
Qed.

Lemma s5_GDefEq_K : forall P psi a b, GDefEq P psi a b ->
  GE0 P psi a a /\ GE0 P psi b b /\
  exists a' b', Pars a a' /\ Pars b b' /\ GE0 P psi a' b'.
Proof. intros. exact (proj1 hs5a_K_all P psi a b H). Qed.
Lemma s5_CGDefEq_K : forall P psi p a b, CGDefEq P psi p a b ->
  CG0 P psi p a a /\ CG0 P psi p b b /\
  exists a' b', Pars a a' /\ Pars b b' /\ CG0 P psi p a' b'.
Proof. intros. exact (proj2 hs5a_K_all P psi p a b H). Qed.

(* ---- S2 ---- *)
Lemma hs5a_CG_Par : forall P psi p b b', CG0 P psi p b b -> Par b b' ->
  (GE0 P psi b b -> GDefEq P psi b b') -> CGDefEq P psi p b b'.
Proof.
  intros P psi p b b' H Hp IH. inversion H; subst.
  - apply CGE_Leq; [assumption | apply IH; assumption].
  - apply CGE_NLeq; try assumption. eapply hs5a_Par_lc_r; exact Hp.
Qed.

Ltac hs5a_body := match goal with Hh : forall x : atom, x `notin` ?L0 -> GE0 _ _ _ _ |- _ => apply Hh; fsetdec end.

Lemma hs5a_GE0_Par_GDefEq : forall a b, Par a b -> forall P g, GE0 P g a a -> GDefEq P g a b.
Proof.
  intros a b Hp. induction Hp; intros P g Hg.
  - apply s3_GE0_GDefEq; exact Hg.
  - apply s3_GE0_GDefEq; exact Hg.
  - apply s3_GE0_GDefEq; exact Hg.
  - apply s3_GE0_GDefEq; exact Hg.
  - apply s3_GE0_GDefEq; exact Hg.
  - apply s3_GE0_GDefEq; exact Hg.
  - apply s3_GE0_GDefEq; exact Hg.
  - apply s3_GE0_GDefEq; exact Hg.
  - (* Pi *)
    inversion Hg; subst.
    apply (GE_Pi (L `union` L0)); [apply IHHp; assumption|].
    intros x Hx. apply H0; [fsetdec | hs5a_body].
  - (* Abs *)
    inversion Hg; subst.
    apply (GE_Abs (L `union` L0)); [assumption | eapply hs5a_Par_lc_r; exact Hp |].
    intros x Hx. apply H0; [fsetdec | hs5a_body].
  - (* App *)
    inversion Hg; subst.
    apply GE_App; [apply IHHp1; assumption|].
    eapply hs5a_CG_Par; [eassumption | exact Hp2 | intros; apply IHHp2; assumption].
  - (* AppAbs *)
    inversion Hg; subst.
    destruct (hs5a_Abs_both H5) as (lcA & _ & L1 & H1).
    apply (GE_AppAbs P g (a_Abs psi A a) psi b a' b' A).
    + apply (GE_Abs (L `union` L1)); [assumption | assumption |].
      intros x Hx. apply H0; [fsetdec | apply H1; fsetdec].
    + eapply hs5a_CG_Par; [eassumption | exact Hp2 | intros; apply IHHp2; assumption].
  - (* CEq *)
    inversion Hg; subst.
    apply GE_CEq; try assumption.
    + eapply hs5a_Par_lc_r; exact Hp3.
    + apply IHHp1; assumption.
    + apply IHHp2; assumption.
  - (* Transp *)
    inversion Hg; subst. apply GE_Transp; [apply IHHp1 | apply IHHp2]; assumption.
  - (* TranspRefl *)
    inversion Hg; subst.
    apply GE_TranspRefl; [apply GE_Refl; eapply s3_GE0_uniq; eassumption | apply IHHp; assumption].
  - (* T *)
    inversion Hg; subst. apply GE_T. apply IHHp; assumption.
  - (* Box *)
    inversion Hg; subst. apply GE_Box.
    eapply hs5a_CG_Par; [eassumption | exact Hp | intros; apply IHHp; assumption].
  - (* Unbox *)
    inversion Hg; subst. apply GE_Unbox; [apply IHHp; assumption | assumption].
  - (* UnboxBox *)
    inversion Hg; subst.
    destruct (hs5a_Box_r H4) as (a2 & Eq & Hc). injection Eq as Eq. subst a2.
    apply (GE_UnboxBox P g psi (a_Box psi a) a'); [|assumption].
    apply GE_Box. eapply hs5a_CG_Par; [eassumption | exact Hp | intros; apply IHHp; assumption].
  - (* SSigma *)
    inversion Hg; subst.
    apply (GE_SSigma (L `union` L0)); [apply IHHp; assumption|].
    intros x Hx. apply H0; [fsetdec | hs5a_body].
  - (* SPair *)
    inversion Hg; subst.
    apply GE_SPair; [|apply IHHp2; assumption].
    eapply hs5a_CG_Par; [eassumption | exact Hp1 | intros; apply IHHp1; assumption].
  - (* Proj1 *)
    inversion Hg; subst. apply GE_Proj1Cong; [apply IHHp; assumption | assumption].
  - (* Proj2 *)
    inversion Hg; subst. apply GE_Proj2Cong; apply IHHp; assumption.
  - (* Proj1Beta *)
    inversion Hg; subst.
    destruct (hs5a_SPair_r H4) as (c1 & c2 & Eq & Hc1 & Hg2). injection Eq as E1 E2. subst c1 c2.
    apply (GE_Proj1Beta P g psi (a_SPair a1 psi a2) a1' a2'); [|assumption].
    apply GE_SPair.
    + eapply hs5a_CG_Par; [eassumption | exact Hp1 | intros; apply IHHp1; assumption].
    + apply IHHp2; assumption.
  - (* Proj2Beta *)
    inversion Hg; subst.
    destruct (hs5a_SPair_r H2) as (c1 & c2 & Eq & Hc1 & Hg2). injection Eq as E1 E2. subst c1 c2.
    apply (GE_Proj2Beta P g psi (a_SPair a1 psi a2) a2' a1').
    apply GE_SPair.
    + eapply hs5a_CG_Par; [eassumption | exact Hp1 | intros; apply IHHp1; assumption].
    + apply IHHp2; assumption.
  - (* If *)
    inversion Hg; subst. apply GE_If; [apply IHHp1 | apply IHHp2 | apply IHHp3]; assumption.
  - (* IfTrue *)
    inversion Hg; subst.
    eapply GE_IfTrue; [apply GE_True; eapply s3_GE0_uniq; eassumption | apply IHHp1; assumption | apply IHHp2; assumption].
  - (* IfFalse *)
    inversion Hg; subst.
    eapply GE_IfFalse; [apply GE_False; eapply s3_GE0_uniq; eassumption | apply IHHp1; assumption | apply IHHp2; assumption].
Qed.

Lemma s5_GE0_Par_GDefEq : forall P psi a b, GE0 P psi a a -> Par a b -> GDefEq P psi a b.
Proof. intros. apply hs5a_GE0_Par_GDefEq; assumption. Qed.

Lemma s5_GE0_Pars_GDefEq : forall P psi a b, GE0 P psi a a -> Pars a b -> GDefEq P psi a b.
Proof.
  intros P psi a b Hg Hp. revert Hg. induction Hp; intros Hg.
  - apply s3_GE0_GDefEq; exact Hg.
  - eapply GE_Trans; [apply hs5a_GE0_Par_GDefEq; eassumption|].
    apply IHHp. eapply s3_GE0_Par_refl; eassumption.
Qed.

(* ===================== PART 5b: rigid-head injectivity of DefEq ===================== *)

Definition rigid_tag (t : tm) : nat :=
  match t with
  | a_Type _ => 0
  | a_Pi _ _ _ => 1
  | a_SSigma _ _ _ => 2
  | a_CEq _ _ _ _ _ => 3
  | a_T _ _ => 4
  | a_TyUnit => 5
  | a_Bool => 6
  | _ => 7
  end.

(* structural relatedness of rigid terms *)
Inductive hs5b_SR (P : econtext) : tm -> tm -> Prop :=
 | hs5b_SR_Type : forall s, hs5b_SR P (a_Type s) (a_Type s)
 | hs5b_SR_TyUnit : hs5b_SR P a_TyUnit a_TyUnit
 | hs5b_SR_Bool : hs5b_SR P a_Bool a_Bool
 | hs5b_SR_Pi : forall L p A A' B B', DefEq P A A' ->
     (forall x, x \notin L -> DefEq ((x ~ p) ++ P) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     hs5b_SR P (a_Pi p A B) (a_Pi p A' B')
 | hs5b_SR_SSigma : forall L p A A' B B', DefEq P A A' ->
     (forall x, x \notin L -> DefEq ((x ~ p) ++ P) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     hs5b_SR P (a_SSigma p A B) (a_SSigma p A' B')
 | hs5b_SR_T : forall p A A', DefEq P A A' -> hs5b_SR P (a_T p A) (a_T p A')
 | hs5b_SR_CEq : forall p q a a' b b' A A',
     DefEqQ (fun psi => p <= psi) P a a' -> DefEqQ (fun psi => p <= psi) P b b' ->
     hs5b_SR P (a_CEq p a b q A) (a_CEq p a' b' q A').

Lemma hs5b_SR_sym : forall P X Y, hs5b_SR P X Y -> hs5b_SR P Y X.
Proof.
  intros P X Y H. destruct H.
  - constructor.
  - constructor.
  - constructor.
  - econstructor; [apply s4_DefEq_sym; eassumption | intros; apply s4_DefEq_sym; eauto].
  - econstructor; [apply s4_DefEq_sym; eassumption | intros; apply s4_DefEq_sym; eauto].
  - constructor; apply s4_DefEq_sym; assumption.
  - constructor; apply s4_DefEqQ_sym; assumption.
Qed.

Lemma hs5b_SR_trans : forall P X Y Z, hs5b_SR P X Y -> hs5b_SR P Y Z -> hs5b_SR P X Z.
Proof.
  intros P X Y Z H1 H2.
  destruct H1 as [ | | | L1 p A A' B B' HA1 HB1 | L1 p A A' B B' HA1 HB1 | p A A' HA1 | p q a a' b b' A A' Ha1 Hb1 ];
    inversion H2 as [ | | | L2 p2 A2 A2' B2 B2' HA2 HB2 | L2 p2 A2 A2' B2 B2' HA2 HB2 | p2 A2 A2' HA2 | p2 q2 a2 a2' b2 b2' A2 A2' Ha2 Hb2 ]; subst.
  - constructor.
  - constructor.
  - constructor.
  - apply (hs5b_SR_Pi P (L1 `union` L2)); [eapply E_Trans; eassumption |].
    intros x Hx. eapply E_Trans; [apply HB1 | apply HB2]; auto.
  - apply (hs5b_SR_SSigma P (L1 `union` L2)); [eapply E_Trans; eassumption |].
    intros x Hx. eapply E_Trans; [apply HB1 | apply HB2]; auto.
  - constructor; eapply E_Trans; eassumption.
  - constructor; eapply EQ_Trans; eassumption.
Qed.

Lemma hs5b_SR_tag : forall P X Y, hs5b_SR P X Y -> rigid_tag X = rigid_tag Y.
Proof. intros P X Y H. destruct H; reflexivity. Qed.

Lemma hs5b_step : forall P psi C Cd Cy, GE0 P psi C C -> Pars C Cd -> GE0 P psi Cd Cy -> DefEq P C Cy.
Proof.
  intros. eapply E_One. eapply GE_Trans.
  - eapply s5_GE0_Pars_GDefEq; eassumption.
  - apply s3_GE0_GDefEq; eassumption.
Qed.

Lemma hs5b_stepQ : forall (R : grade -> Prop) psi P C Cd Cy, R psi -> GE0 P psi C C -> Pars C Cd -> GE0 P psi Cd Cy -> DefEqQ R P C Cy.
Proof.
  intros. eapply EQ_One; [eassumption |]. eapply GE_Trans.
  - eapply s5_GE0_Pars_GDefEq; eassumption.
  - apply s3_GE0_GDefEq; eassumption.
Qed.

Lemma hs5b_core : forall P psi X d y, GE0 P psi X X -> Pars X d -> GE0 P psi d y ->
  rigid_tag X <> 7 -> hs5b_SR P X y.
Proof.
  intros P psi X d y HX HP HG Ht.
  destruct X; simpl in Ht; try (exfalso; apply Ht; reflexivity).
  - (* TyUnit *) apply s2_Pars_TyUnit_inv in HP. subst. inversion HG; subst. constructor.
  - (* Pi *)
    apply s2_Pars_Pi_inv in HP. destruct HP as (A' & B' & L & -> & HA & HB).
    inversion HX; subst. inversion HG; subst.
    apply (hs5b_SR_Pi P (L `union` L0 `union` L1)).
    + eapply hs5b_step; eassumption.
    + intros x Hx. eapply hs5b_step; [apply H7 | apply HB | apply H8]; auto.
  - (* Type *) apply s2_Pars_Type_inv in HP. subst. inversion HG; subst. constructor.
  - (* CEq *)
    apply s2_Pars_CEq_inv in HP. destruct HP as (a' & b' & A' & -> & Ha & Hb & HA).
    inversion HX; subst. inversion HG; subst.
    constructor.
    + eapply hs5b_stepQ; [| eassumption | eassumption | eassumption]. assumption.
    + eapply hs5b_stepQ; [| eassumption | eassumption | eassumption]. assumption.
  - (* T *)
    apply s2_Pars_T_inv in HP. destruct HP as (A' & -> & HA).
    inversion HX; subst. inversion HG; subst.
    constructor. eapply hs5b_step; eassumption.
  - (* SSigma *)
    apply s2_Pars_SSigma_inv in HP. destruct HP as (A' & B' & L & -> & HA & HB).
    inversion HX; subst. inversion HG; subst.
    apply (hs5b_SR_SSigma P (L `union` L0 `union` L1)).
    + eapply hs5b_step; eassumption.
    + intros x Hx. eapply hs5b_step; [apply H7 | apply HB | apply H8]; auto.
  - (* Bool *) apply s2_Pars_Bool_inv in HP. subst. inversion HG; subst. constructor.
Qed.

Lemma hs5b_good : forall P a b, DefEq P a b -> exists psi, GE0 P psi b b.
Proof.
  intros P a b H. induction H.
  - apply s5_GDefEq_K in H. destruct H as (_ & H & _). eauto.
  - assumption.
Qed.

Lemma hs5b_claim : forall P a b, DefEq P a b -> forall X, Pars a X -> rigid_tag X <> 7 ->
  exists Y, Pars b Y /\ hs5b_SR P X Y.
Proof.
  intros P a b H. induction H; intros X HX Ht.
  - apply s5_GDefEq_K in H. destruct H as (Gaa & Gbb & a' & b' & Pa & Pb & G).
    destruct (s2_Pars_confluence _ _ _ HX Pa) as (d & PXd & Pad).
    destruct (s3_GE0_Pars_sim _ _ _ _ _ G Pad) as (b'' & Pbb & Gd).
    exists b''. split.
    + eapply s2_Pars_trans; eassumption.
    + eapply hs5b_core; [exact (s3_GE0_Pars_refl _ _ _ _ Gaa HX) | exact PXd | exact Gd | assumption].
  - destruct (IHDefEq1 X HX Ht) as (Y0 & P0 & S0).
    assert (rigid_tag Y0 <> 7) by (rewrite <- (hs5b_SR_tag _ _ _ S0); assumption).
    destruct (IHDefEq2 Y0 P0 H1) as (Y & P1 & S1).
    exists Y. split; [assumption |]. eapply hs5b_SR_trans; eassumption.
Qed.

Lemma hs5b_DefEq_SR : forall P a b, DefEq P a b -> rigid_tag a <> 7 -> rigid_tag b <> 7 -> hs5b_SR P a b.
Proof.
  intros P a b H Ha Hb.
  destruct (s4_DefEq_lc _ _ _ H) as [la lb].
  destruct (hs5b_claim _ _ _ H _ (Pars_refl _ la) Ha) as (Y & PY & SY).
  destruct (hs5b_good _ _ _ H) as (psi & Gb).
  assert (hs5b_SR P b Y).
  { eapply hs5b_core; [exact Gb | exact PY | | exact Hb].
    eapply s3_GE0_Pars_refl; eassumption. }
  eapply hs5b_SR_trans; [exact SY | apply hs5b_SR_sym; assumption].
Qed.

(* different rigid heads are never DefEq *)
Lemma s5_DefEq_rigid_tag : forall P X Y, DefEq P X Y -> rigid_tag X <> 7 -> rigid_tag Y <> 7 ->
  rigid_tag X = rigid_tag Y.
Proof.
  intros. eapply hs5b_SR_tag. eapply hs5b_DefEq_SR; eassumption.
Qed.
Lemma s5_DefEq_Type_inj : forall P s s', DefEq P (a_Type s) (a_Type s') -> s = s'.
Proof.
  intros. apply hs5b_DefEq_SR in H; [| simpl; discriminate | simpl; discriminate].
  inversion H; reflexivity.
Qed.
Lemma s5_DefEq_Pi_inj : forall P p A B p' A' B', DefEq P (a_Pi p A B) (a_Pi p' A' B') ->
  p = p' /\ DefEq P A A' /\
  exists L, forall x, x \notin L ->
    DefEq ((x ~ p) ++ P) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)).
Proof.
  intros. apply hs5b_DefEq_SR in H; [| simpl; discriminate | simpl; discriminate].
  inversion H; subst. repeat split; eauto.
Qed.
Lemma s5_DefEq_SSigma_inj : forall P p A B p' A' B', DefEq P (a_SSigma p A B) (a_SSigma p' A' B') ->
  p = p' /\ DefEq P A A' /\
  exists L, forall x, x \notin L ->
    DefEq ((x ~ p) ++ P) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)).
Proof.
  intros. apply hs5b_DefEq_SR in H; [| simpl; discriminate | simpl; discriminate].
  inversion H; subst. repeat split; eauto.
Qed.
Lemma s5_DefEq_T_inj : forall P p A p' A', DefEq P (a_T p A) (a_T p' A') -> p = p' /\ DefEq P A A'.
Proof.
  intros. apply hs5b_DefEq_SR in H; [| simpl; discriminate | simpl; discriminate].
  inversion H; subst. split; auto.
Qed.
Lemma s5_DefEq_CEq_inj : forall P p a b q A p' a' b' q' A',
  DefEq P (a_CEq p a b q A) (a_CEq p' a' b' q' A') ->
  p = p' /\ q = q' /\ DefEqQ (fun psi => p <= psi) P a a' /\ DefEqQ (fun psi => p <= psi) P b b'.
Proof.
  intros. apply hs5b_DefEq_SR in H; [| simpl; discriminate | simpl; discriminate].
  inversion H; subst. repeat split; auto.
Qed.

(* ===================== PART 6: typing basics ===================== *)

Definition subst_ctx (u : tm) (x : tmvar) (W : context) : context :=
  map (fun '(g, A) => (g, subst_tm_tm u x A)) W.

Scheme Ctx_mut_ind := Induction for Ctx Sort Prop
  with Typing_mut_ind := Induction for Typing Sort Prop.
Combined Scheme Ctx_Typing_mutind from Ctx_mut_ind, Typing_mut_ind.

Lemma s6_labels_app : forall W1 W2, labels (W1 ++ W2) = labels W1 ++ labels W2.
Proof. intros. unfold labels. apply map_app. Qed.
Lemma s6_labels_cons : forall x p A W, labels ((x ~ (p, A)) ++ W) = (x ~ p) ++ labels W.
Proof. intros. reflexivity. Qed.
Lemma s6_labels_subst_ctx : forall u x W, labels (subst_ctx u x W) = labels W.
Proof.
  intros. induction W as [|[y [g A]] W IH]; simpl; [reflexivity|].
  unfold labels, subst_ctx in *. simpl in *. f_equal. exact IH.
Qed.
Lemma s6_subst_ctx_app : forall u x W1 W2, subst_ctx u x (W1 ++ W2) = subst_ctx u x W1 ++ subst_ctx u x W2.
Proof. intros. unfold subst_ctx. apply map_app. Qed.
Lemma s6_dom_labels : forall W, dom (labels W) = dom W.
Proof.
  intros. induction W as [|[y [g A]] W IH]; simpl; [reflexivity|].
  unfold labels in *. simpl in *. f_equal. exact IH.
Qed.
Lemma s6_dom_subst_ctx : forall u x W, dom (subst_ctx u x W) = dom W.
Proof.
  intros. induction W as [|[y [g A]] W IH]; simpl; [reflexivity|].
  unfold subst_ctx in *. simpl in *. f_equal. exact IH.
Qed.
Lemma s6_uniq_labels : forall W, uniq W -> uniq (labels W).
Proof. intros. unfold labels. apply uniq_map. exact H. Qed.
Lemma s6_binds_labels : forall x p A W, binds x (p, A) W -> binds x p (labels W).
Proof.
  intros. unfold labels. 
  exact (@binds_map _ _ (fun x : grade * tm => let (u, _) := x in u) x (p, A) W H).
Qed.

Lemma s6_Ctx_uniq : forall W, Ctx W -> uniq W.
Proof.
  intros W H. induction H; [constructor|].
  constructor; auto.
Qed.

Lemma s6_Typing_Ctx : forall W psi a A, Typing W psi a A -> Ctx W.
Proof.
  intros W psi a A H. revert W psi a A H.
  eapply Typing_mut_ind with (P := fun _ _ => True) (P0 := fun W psi a A _ => Ctx W).
  all: intros; auto.
  all: try assumption.
Qed.

Lemma hs6_body : forall L B, (forall x, x `notin` L -> lc_tm (open_tm_wrt_tm B (a_Var_f x))) ->
  forall y, lc_tm (open_tm_wrt_tm B (a_Var_f y)).
Proof.
  intros L B H y.
  pick fresh z for (L `union` fv_tm_tm_tm B).
  apply (s1_lc_body_all B z); auto.
Qed.

Lemma s6_Typing_lc : forall W psi a A, Typing W psi a A -> lc_tm a.
Proof.
  intros W psi a A H. revert W psi a A H.
  eapply Typing_mut_ind with (P := fun _ _ => True) (P0 := fun W psi a A _ => lc_tm a).
  1,2: intros; exact I.
  - intros; constructor.
  - intros; constructor.
  - intros L W psi psi0 A B s3 s1 s2 t IH t0 IH0 r. constructor; [exact IH|].
    eapply hs6_body; exact IH0.
  - intros L W psi psi0 A b B psi1 s t IH t0 IH0. 
    inversion IH0; subst. constructor; [assumption|].
    eapply hs6_body; exact IH.
  - intros; first [constructor; auto | auto].
  - intros; first [constructor; auto | auto].
  - intros; constructor.
  - intros; first [constructor; auto | auto].
  - intros; first [constructor; auto | auto].
  - intros; first [constructor; auto | auto].
  - intros; first [constructor; auto | auto].
  - intros; first [constructor; auto | auto].
  - intros L W psi psi0 A B s3 s1 s2 t IH t0 IH0 r. constructor; [exact IH|].
    eapply hs6_body; exact IH0.
  - intros; first [constructor; auto | auto].
  - intros; first [constructor; auto | auto].
  - intros; first [constructor; auto | auto].
  - intros; first [constructor; auto | auto].
  - intros; first [constructor; auto | auto].
  - intros; first [constructor; auto | auto].
  - intros; first [constructor; auto | auto].
  - intros; first [constructor; auto | auto].
  - intros; first [constructor; auto | auto].
Qed.

Lemma hs6_Pi_A : forall W psi t T, Typing W psi t T -> forall p A B, t = a_Pi p A B ->
  exists q s, Typing W q A (a_Type s).
Proof.
  intros W_ psi_ t_ T_ H_.
  refine (Typing_mut_ind (fun _ _ => True) (fun W psi t T _ => forall p A B, t = a_Pi p A B -> exists q s, Typing W q A (a_Type s)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W_ psi_ t_ T_ H_).
  1,2: intros; exact I.
  all: try (intros; discriminate).
  - intros L W psi psi0 A B s3 s1 s2 t IH t0 IH0 r p A' B' E. inversion E; subst. eauto.
  - intros W psi a B A psi0 s t IH t0 IH0 d p A' B' E. eapply IH; exact E.
Qed.

Lemma s6_Typing_weaken : forall W3 W2 W1 psi a A, Typing (W3 ++ W2) psi a A -> Ctx (W3 ++ W1 ++ W2) ->
  Typing (W3 ++ W1 ++ W2) psi a A.
Proof.
  intros W3 W2 W1 psi a A H.
  assert (H' : forall W psi a A, Typing W psi a A -> forall W3 W2 W1, W = W3 ++ W2 -> Ctx (W3 ++ W1 ++ W2) ->
    Typing (W3 ++ W1 ++ W2) psi a A); [|exact (H' _ _ _ _ H W3 W2 W1 eq_refl)].
  clear W3 W2 W1 psi a A H.
  intros W_ psi_ a_ A_ H_.
  refine (Typing_mut_ind (fun _ _ => True) (fun W psi a A _ => forall W3 W2 W1, W = W3 ++ W2 -> Ctx (W3 ++ W1 ++ W2) -> Typing (W3 ++ W1 ++ W2) psi a A) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W_ psi_ a_ A_ H_).
  1,2: intros; exact I.
  - intros; apply T_Type; auto.
  - intros W psi x A psi0 c _ i b W3 W2 W1 E C. subst W.
    eapply T_Var; [exact C | exact i | apply binds_weaken; exact b].
  - intros L W psi psi0 A B s3 s1 s2 t IHA t0 IHB r W3 W2 W1 E C.
    specialize (IHA W3 W2 W1 E C).
    eapply T_Pi with (L := L `union` dom (W3 ++ W1 ++ W2)); [exact IHA | | exact r].
    intros x Hx.
    refine (IHB x _ ((x ~ (psi0, A)) ++ W3) W2 W1 _ _); [fsetdec | subst; reflexivity | ].
    eapply Ctx_Cons; [exact C | exact IHA | fsetdec].
  - intros L W psi psi0 A b B psi1 s t IHb t0 IH0 W3 W2 W1 E C.
    specialize (IH0 W3 W2 W1 E C).
    destruct (hs6_Pi_A _ _ _ _ IH0 _ _ _ eq_refl) as [q [s' HA]].
    eapply T_Abs with (L := L `union` dom (W3 ++ W1 ++ W2)); [|exact IH0].
    intros x Hx.
    refine (IHb x _ ((x ~ (psi0, A)) ++ W3) W2 W1 _ _); [fsetdec | subst; reflexivity | ].
    eapply Ctx_Cons; [exact C | exact HA | fsetdec].
  - intros; eapply T_App; eauto.
  - intros W psi a B A psi0 s t IH t0 IH0 d W3 W2 W1 E C.
    eapply T_Conv; [eapply IH; eassumption | eapply IH0; eassumption | ].
    subst W. rewrite s6_labels_app in d. rewrite !s6_labels_app.
    apply s4_DefEq_weaken; [exact d|].
    rewrite <- !s6_labels_app. apply s6_uniq_labels, s6_Ctx_uniq; exact C.
  - intros; eapply T_Refl; eauto.
  - intros; eapply T_CEq; eauto.
  - intros L W psi a b B a1 psi0 A psi1 s a0 psi2 s1 t IHB t0 IHa t1 IHb t2 IHA W3 W2 W1 E C.
    specialize (IHA W3 W2 W1 E C).
    eapply T_Transp with (L := L `union` dom (W3 ++ W1 ++ W2)); [| eapply IHa; eassumption | eapply IHb; eassumption | exact IHA].
    intros x Hx.
    refine (IHB x _ ((x ~ (psi1, A)) ++ W3) W2 W1 _ _); [fsetdec | subst; reflexivity | ].
    eapply Ctx_Cons; [exact C | exact IHA | fsetdec].
  - intros; eapply T_T; eauto.
  - intros; eapply T_Box; eauto.
  - intros; eapply T_Unbox; eauto.
  - intros L W psi psi0 A B s3 s1 s2 t IHA t0 IHB r W3 W2 W1 E C.
    specialize (IHA W3 W2 W1 E C).
    eapply T_SSigma with (L := L `union` dom (W3 ++ W1 ++ W2)); [exact IHA | | exact r].
    intros x Hx.
    refine (IHB x _ ((x ~ (psi0, A)) ++ W3) W2 W1 _ _); [fsetdec | subst; reflexivity | ].
    eapply Ctx_Cons; [exact C | exact IHA | fsetdec].
  - intros; eapply T_SPair; eauto.
  - intros; eapply T_Proj1; eauto.
  - intros; eapply T_Proj2; eauto.
  - intros; eapply T_TyUnit; eauto.
  - intros; eapply T_TmUnit; eauto.
  - intros; eapply T_Bool; eauto.
  - intros; eapply T_True; eauto.
  - intros; eapply T_False; eauto.
  - intros; eapply T_If; eauto.
Qed.

Lemma s6_Ctx_binds_typed : forall W x p A, Ctx W -> binds x (p, A) W ->
  exists q s, Typing W q A (a_Type s).
Proof.
  intros W x p A C. revert x p A.
  induction C as [|W y psi0 A0 psi s C IH t n]; intros x p A b.
  - inversion b.
  - assert (Cn : Ctx ((y ~ (psi0, A0)) ++ W)) by (eapply Ctx_Cons; eauto).
    apply binds_app_1 in b. destruct b as [b|b].
    + apply binds_one_iff in b. destruct b as [_ E]. injection E as _ E2. subst A.
      exists psi, s.
      exact (s6_Typing_weaken nil W (y ~ (psi0, A0)) psi A0 (a_Type s) t Cn).
    + destruct (IH _ _ _ b) as [q [s' T]].
      exists q, s'.
      exact (s6_Typing_weaken nil W (y ~ (psi0, A0)) q A (a_Type s') T Cn).
Qed.

Lemma hs6_le_trans : forall p q r : grade, p <= q -> q <= r -> p <= r.
Proof. intros p q r H1 H2. eapply Order.POrderTheory.le_trans; eassumption. Qed.
Hint Resolve hs6_le_trans : core.

Lemma s6_Typing_mono : forall W psi a A psi', Typing W psi a A -> psi <= psi' -> Typing W psi' a A.
Proof.
  intros W_ psi_ a_ A_ psi'_ H_. revert psi'_.
  refine (Typing_mut_ind (fun _ _ => True) (fun W psi a A _ => forall psi', psi <= psi' -> Typing W psi' a A) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W_ psi_ a_ A_ H_).
  1,2: intros; exact I.
  - intros; eapply T_Type; eauto.
  - intros; eapply T_Var; [eassumption | idtac | eassumption]; eauto.
  - intros; eapply T_Pi; eauto.
  - intros; eapply T_Abs; eauto.
  - intros; eapply T_App; eauto.
  - intros; eapply T_Conv; eauto.
  - intros; eapply T_Refl; eauto.
  - intros; eapply T_CEq; eauto.
  - intros; eapply T_Transp; eauto.
  - intros; eapply T_T; eauto.
  - intros; eapply T_Box; eauto.
  - intros; eapply T_Unbox; eauto.
  - intros; eapply T_SSigma; eauto.
  - intros; eapply T_SPair; eauto.
  - intros; eapply T_Proj1; eauto.
  - intros; eapply T_Proj2; eauto.
  - intros; eapply T_TyUnit; eauto.
  - intros; eapply T_TmUnit; eauto.
  - intros; eapply T_Bool; eauto.
  - intros; eapply T_True; eauto.
  - intros; eapply T_False; eauto.
  - intros; eapply T_If; eauto.
Qed.

Lemma hs6_uniq_ctx : forall W, Ctx W -> uniq (labels W).
Proof. intros. apply s6_uniq_labels, s6_Ctx_uniq; assumption. Qed.

Lemma hs6_CG0 : forall W q u U, Typing W q u U ->
  (forall psi, q <= psi -> GE0 (labels W) psi u u) -> forall psi, CG0 (labels W) psi q u u.
Proof.
  intros W q u U H IH psi.
  destruct (boolP (q <= psi)) as [h|h].
  - apply CG0_Leq; [exact h | apply IH; exact h].
  - apply CG0_NLeq; [eapply s6_Typing_lc; exact H | eapply s6_Typing_lc; exact H | | eapply hs6_uniq_ctx, s6_Typing_Ctx; exact H].
    exact (elimT negP h).
Qed.

Lemma hs6_Pi_lc : forall psi0 A B, lc_tm (a_Pi psi0 A B) -> lc_tm A.
Proof. intros. inversion H; assumption. Qed.
Lemma hs6_Sig_lc : forall psi0 A B, lc_tm (a_SSigma psi0 A B) -> lc_tm A.
Proof. intros. inversion H; assumption. Qed.

(* a term typed at p can be substituted for a variable of grade p *)
Lemma s6_Typing_refl : forall W g t T psi, Typing W g t T -> g <= psi -> GE0 (labels W) psi t t.
Proof.
  intros W_ g_ t_ T_ psi_ H_. revert psi_.
  refine (Typing_mut_ind (fun _ _ => True) (fun W g t T _ => forall psi, g <= psi -> GE0 (labels W) psi t t) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W_ g_ t_ T_ H_).
  1,2: intros; exact I.
  - intros W psi s1 s2 c _ ax psi' H. apply G0_Type. apply hs6_uniq_ctx; exact c.
  - intros W psi x A psi0 c _ i b psi' H. eapply G0_Var with (psi0 := psi0); [apply hs6_uniq_ctx; exact c | eapply hs6_le_trans; eassumption | eapply s6_binds_labels; exact b].
  - intros L W psi psi0 A B s3 s1 s2 t IHA t0 IHB r psi' H.
    eapply G0_Pi with (L := L); [apply IHA; exact H | intros x Hx; apply IHB; auto].
  - intros L W psi psi0 A b B psi1 s t IHb t0 IH0 psi' H.
    pose proof (s6_Typing_lc _ _ _ _ t0) as lc0.
    apply hs6_Pi_lc in lc0.
    eapply G0_Abs with (L := L); [exact lc0 | exact lc0 | intros x Hx; apply IHb; auto].
  - intros W psi b psi0 a B A t IHb t0 IHa psi' H.
    apply G0_App; [apply IHb; exact H | apply (hs6_CG0 _ _ _ _ t0 IHa)].
  - intros W psi a B A psi0 s t IH t0 IH0 d psi' H. apply IH; exact H.
  - intros W psi psi0 a psi1 A psi2 s t IH psi' H.
    apply G0_Refl. apply hs6_uniq_ctx. eapply s6_Typing_Ctx; exact t.
  - intros W psi psi0 a b psi1 A s2 psi2 s1 t IHa t0 IHb t1 IHA r i i0 psi' H.
    pose proof (s6_Typing_lc _ _ _ _ t1) as lcA.
    apply G0_CEq; [exact lcA | exact lcA | apply IHa | apply IHb | eapply hs6_le_trans; eassumption].
    + eapply hs6_le_trans; [eassumption|]. eapply hs6_le_trans; eassumption.
    + eapply hs6_le_trans; [eassumption|]. eapply hs6_le_trans; eassumption.
  - intros L W psi a b B a1 psi0 A psi1 s a0 psi2 s1 t IHB t0 IHa t1 IHb t2 IHA psi' H.
    apply G0_Transp; [apply IHa | apply IHb]; exact H.
  - intros W psi psi0 A s2 s1 t IH r psi' H. apply G0_T; apply IH; exact H.
  - intros W psi psi0 a A psi1 s t IHa t0 IH0 psi' H.
    apply G0_Box. apply (hs6_CG0 _ _ _ _ t IHa).
  - intros W psi psi0 a A t IH i psi' H.
    apply G0_Unbox; [apply IH; exact H | eapply hs6_le_trans; eassumption].
  - intros L W psi psi0 A B s3 s1 s2 t IHA t0 IHB r psi' H.
    eapply G0_SSigma with (L := L); [apply IHA; exact H | intros x Hx; apply IHB; auto].
  - intros W psi a psi0 b A B psi1 s t IH t0 IHa t1 IHb psi' H.
    apply G0_SPair; [apply (hs6_CG0 _ _ _ _ t0 IHa) | apply IHb; exact H].
  - intros W psi psi0 a A B t IH i psi' H.
    apply G0_Proj1; [apply IH; exact H | eapply hs6_le_trans; eassumption].
  - intros W psi psi0 a B A t IH t0 IH0 psi' H.
    apply G0_Proj2; apply IH; exact H.
  - intros W psi s c _ r psi' H. apply G0_TyUnit. apply hs6_uniq_ctx; exact c.
  - intros W psi psi0 s t IH psi' H. apply G0_TmUnit. apply hs6_uniq_ctx. eapply s6_Typing_Ctx; exact t.
  - intros W psi s c _ r psi' H. apply G0_Bool. apply hs6_uniq_ctx; exact c.
  - intros W psi psi0 s t IH psi' H. apply G0_True. apply hs6_uniq_ctx. eapply s6_Typing_Ctx; exact t.
  - intros W psi psi0 s t IH psi' H. apply G0_False. apply hs6_uniq_ctx. eapply s6_Typing_Ctx; exact t.
  - intros W psi a b0 b1 A t IHa t0 IHb0 t1 IHb1 psi' H.
    apply G0_If; [apply IHa | apply IHb0 | apply IHb1]; exact H.
Qed.

(* a term typed at p can be substituted for a variable of grade p *)
Lemma s6_Typing_CG : forall W p u A, Typing W p u A -> forall psi, CGDefEq (labels W) psi p u u.
Proof.
  intros W p u A H psi.
  destruct (boolP (p <= psi)) as [h|h].
  - apply CGE_Leq; [exact h | apply s3_GE0_GDefEq; eapply s6_Typing_refl; [exact H | exact h]].
  - apply CGE_NLeq; [eapply s6_Typing_lc; exact H | eapply s6_Typing_lc; exact H | | eapply hs6_uniq_ctx, s6_Typing_Ctx; exact H].
    exact (elimT negP h).
Qed.

(* ===================== PART 7: inversion of typing ===================== *)
From mathcomp Require Import order.
Import Order.TTheory.

Lemma hs7_refl_typed : forall W g X S, Typing W g X S -> DefEq (labels W) X X.
Proof.
  intros W g X S H. eapply E_One. apply s3_GE0_GDefEq. eapply s6_Typing_refl; [exact H | apply lexx].
Qed.

Lemma hs7_refl_Type : forall W (psi:grade) s, Ctx W -> DefEq (labels W) (a_Type s) (a_Type s).
Proof.
  intros W psi s H. apply (E_One _ _ _ psi). apply GE_Type. apply s6_uniq_labels. apply s6_Ctx_uniq. exact H.
Qed.

Lemma s7_inv_Abs : forall W psi p A b T, Typing W psi (a_Abs p A b) T ->
  exists B L psi1 s,
    (forall x, x \notin L -> Typing ((x ~ (p, A)) ++ W) psi (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))) /\
    Typing W psi1 (a_Pi p A B) (a_Type s) /\
    DefEq (labels W) (a_Pi p A B) T.
Proof.
  intros W psi p A b T H. remember (a_Abs p A b) as t eqn:Heq.
  induction H; try discriminate Heq.
  - inversion Heq; subst. eexists _, _, _, _. split; [eassumption|]. split; [eassumption|].
    eapply hs7_refl_typed; eassumption.
  - subst. destruct (IHTyping1 eq_refl) as (B0 & L & psi1 & s0 & K1 & K2 & K3).
    exists B0, L, psi1, s0. repeat split; try assumption. eapply E_Trans; eassumption.
Qed.

Lemma s7_inv_Refl : forall W psi T, Typing W psi a_Refl T ->
  exists p a psi1 A psi2 s, Typing W psi2 (a_CEq p a a psi1 A) (a_Type s) /\
    DefEq (labels W) (a_CEq p a a psi1 A) T.
Proof.
  intros W psi T H. remember a_Refl as t eqn:Heq.
  induction H; try discriminate Heq.
  - subst. destruct (IHTyping1 eq_refl) as (p & a0 & psi1 & A0 & psi2 & s0 & K1 & K2).
    exists p, a0, psi1, A0, psi2, s0. split; [assumption|]. eapply E_Trans; eassumption.
  - eexists _, _, _, _, _, _. split; [eassumption|]. eapply hs7_refl_typed; eassumption.
Qed.

Lemma s7_inv_Box : forall W psi p a T, Typing W psi (a_Box p a) T ->
  exists A psi1 s, Typing W p a A /\ Typing W psi1 (a_T p A) (a_Type s) /\
    DefEq (labels W) (a_T p A) T.
Proof.
  intros W psi p a T H. remember (a_Box p a) as t eqn:Heq.
  induction H; try discriminate Heq.
  - subst. destruct (IHTyping1 eq_refl) as (A0 & psi1 & s0 & K1 & K2 & K3).
    exists A0, psi1, s0. repeat split; try assumption. eapply E_Trans; eassumption.
  - inversion Heq; subst. eexists _, _, _. split; [eassumption|]. split; [eassumption|].
    eapply hs7_refl_typed; eassumption.
Qed.

Lemma s7_inv_SPair : forall W psi a p b T, Typing W psi (a_SPair a p b) T ->
  exists A B psi1 s, Typing W psi1 (a_SSigma p A B) (a_Type s) /\ Typing W p a A /\
    Typing W psi b (open_tm_wrt_tm B a) /\ DefEq (labels W) (a_SSigma p A B) T.
Proof.
  intros W psi a p b T H. remember (a_SPair a p b) as t eqn:Heq.
  induction H; try discriminate Heq.
  - subst. destruct (IHTyping1 eq_refl) as (A0 & B0 & psi1 & s0 & K1 & K2 & K3 & K4).
    exists A0, B0, psi1, s0. repeat split; try assumption. eapply E_Trans; eassumption.
  - inversion Heq; subst. eexists _, _, _, _. repeat split; try eassumption.
    eapply hs7_refl_typed; eassumption.
Qed.

Lemma s7_inv_Pi : forall W psi p A B T, Typing W psi (a_Pi p A B) T ->
  exists L s1 s2 s3, Typing W psi A (a_Type s1) /\
    (forall x, x \notin L -> Typing ((x ~ (p, A)) ++ W) psi (open_tm_wrt_tm B (a_Var_f x)) (a_Type s2)) /\
    rule_pi s1 s2 s3 /\ DefEq (labels W) (a_Type s3) T.
Proof.
  intros W psi p A B T H. remember (a_Pi p A B) as t eqn:Heq.
  induction H; try discriminate Heq.
  - inversion Heq; subst. eexists _, _, _, _. repeat split; try eassumption.
    eapply hs7_refl_Type; [exact psi | eapply s6_Typing_Ctx; eassumption].
  - subst. destruct (IHTyping1 eq_refl) as (L & s1 & s2 & s3 & K1 & K2 & K3 & K4).
    exists L, s1, s2, s3. repeat split; try assumption. eapply E_Trans; eassumption.
Qed.

Lemma s7_inv_SSigma : forall W psi p A B T, Typing W psi (a_SSigma p A B) T ->
  exists L s1 s2 s3, Typing W psi A (a_Type s1) /\
    (forall x, x \notin L -> Typing ((x ~ (p, A)) ++ W) psi (open_tm_wrt_tm B (a_Var_f x)) (a_Type s2)) /\
    rule_sig s1 s2 s3 /\ DefEq (labels W) (a_Type s3) T.
Proof.
  intros W psi p A B T H. remember (a_SSigma p A B) as t eqn:Heq.
  induction H; try discriminate Heq.
  - subst. destruct (IHTyping1 eq_refl) as (L & s1 & s2 & s3 & K1 & K2 & K3 & K4).
    exists L, s1, s2, s3. repeat split; try assumption. eapply E_Trans; eassumption.
  - inversion Heq; subst. eexists _, _, _, _. repeat split; try eassumption.
    eapply hs7_refl_Type; [exact psi | eapply s6_Typing_Ctx; eassumption].
Qed.

Lemma s7_inv_T : forall W psi p A T, Typing W psi (a_T p A) T ->
  exists s1 s2, Typing W psi A (a_Type s1) /\ rule_t s1 s2 /\ DefEq (labels W) (a_Type s2) T.
Proof.
  intros W psi p A T H. remember (a_T p A) as t eqn:Heq.
  induction H; try discriminate Heq.
  - subst. destruct (IHTyping1 eq_refl) as (s1 & s2 & K1 & K2 & K3).
    exists s1, s2. repeat split; try assumption. eapply E_Trans; eassumption.
  - inversion Heq; subst. eexists _, _. repeat split; try eassumption.
    eapply hs7_refl_Type; [exact psi | eapply s6_Typing_Ctx; eassumption].
Qed.

Lemma s7_inv_CEq : forall W psi p a b q A T, Typing W psi (a_CEq p a b q A) T ->
  exists psi2 s1 s2, Typing W q a A /\ Typing W q b A /\ Typing W psi2 A (a_Type s1) /\
    rule_eq s1 s2 /\ q <= p /\ p <= psi /\ DefEq (labels W) (a_Type s2) T.
Proof.
  intros W psi p a b q A T H. remember (a_CEq p a b q A) as t eqn:Heq.
  induction H; try discriminate Heq.
  - subst. destruct (IHTyping1 eq_refl) as (psi2 & s1 & s2 & K1 & K2 & K3 & K4 & K5 & K6 & K7).
    exists psi2, s1, s2. repeat split; try assumption. eapply E_Trans; eassumption.
  - inversion Heq; subst. eexists _, _, _. repeat split; try eassumption.
    eapply hs7_refl_Type; [exact psi | eapply s6_Typing_Ctx; eassumption].
Qed.

Lemma s7_inv_Type : forall W psi s T, Typing W psi (a_Type s) T ->
  exists s', axiom s s' /\ DefEq (labels W) (a_Type s') T.
Proof.
  intros W psi s T H. remember (a_Type s) as t eqn:Heq.
  induction H; try discriminate Heq.
  - inversion Heq; subst. eexists. split; [eassumption|].
    eapply hs7_refl_Type; [exact psi | assumption].
  - subst. destruct (IHTyping1 eq_refl) as (s' & K1 & K2).
    exists s'. split; [assumption|]. eapply E_Trans; eassumption.
Qed.

Lemma s7_inv_TyUnit : forall W psi T, Typing W psi a_TyUnit T ->
  exists s, rule_unit s /\ DefEq (labels W) (a_Type s) T.
Proof.
  intros W psi T H. remember a_TyUnit as t eqn:Heq.
  induction H; try discriminate Heq.
  - subst. destruct (IHTyping1 eq_refl) as (s' & K1 & K2).
    exists s'. split; [assumption|]. eapply E_Trans; eassumption.
  - eexists. split; [eassumption|].
    eapply hs7_refl_Type; [exact psi | assumption].
Qed.

Lemma s7_inv_Bool : forall W psi T, Typing W psi a_Bool T ->
  exists s, rule_bool s /\ DefEq (labels W) (a_Type s) T.
Proof.
  intros W psi T H. remember a_Bool as t eqn:Heq.
  induction H; try discriminate Heq.
  - subst. destruct (IHTyping1 eq_refl) as (s' & K1 & K2).
    exists s'. split; [assumption|]. eapply E_Trans; eassumption.
  - eexists. split; [eassumption|].
    eapply hs7_refl_Type; [exact psi | assumption].
Qed.

Lemma s7_inv_TmUnit : forall W psi T, Typing W psi a_TmUnit T -> DefEq (labels W) a_TyUnit T.
Proof.
  intros W psi T H. remember a_TmUnit as t eqn:Heq.
  induction H; try discriminate Heq.
  - subst. eapply E_Trans; [apply IHTyping1; reflexivity | eassumption].
  - eapply hs7_refl_typed; eassumption.
Qed.

Lemma s7_inv_True : forall W psi T, Typing W psi a_True T -> DefEq (labels W) a_Bool T.
Proof.
  intros W psi T H. remember a_True as t eqn:Heq.
  induction H; try discriminate Heq.
  - subst. eapply E_Trans; [apply IHTyping1; reflexivity | eassumption].
  - eapply hs7_refl_typed; eassumption.
Qed.

Lemma s7_inv_False : forall W psi T, Typing W psi a_False T -> DefEq (labels W) a_Bool T.
Proof.
  intros W psi T H. remember a_False as t eqn:Heq.
  induction H; try discriminate Heq.
  - subst. eapply E_Trans; [apply IHTyping1; reflexivity | eassumption].
  - eapply hs7_refl_typed; eassumption.
Qed.

(* ===================== PART 8: substitution, regularity ===================== *)

Lemma hs8_DefEq_uniq : forall P a b, DefEq P a b -> uniq P.
Proof. intros P a b H; induction H; [eapply s4_GDefEq_uniq; eauto | assumption]. Qed.

Lemma s8_DefEq_subst_typed : forall W2 x p A W1 a b u,
  DefEq (labels (W2 ++ (x ~ (p, A)) ++ W1)) a b -> Typing W1 p u A ->
  DefEq (labels (subst_ctx u x W2 ++ W1)) (subst_tm_tm u x a) (subst_tm_tm u x b).
Proof.
  intros W2 x p A W1 a b u H Hu.
  repeat rewrite s6_labels_app in H.
  rewrite s6_labels_app; rewrite s6_labels_subst_ctx.
  assert (Hl : labels (x ~ (p,A)) = x ~ p) by reflexivity.
  rewrite Hl in H.
  pose proof (hs8_DefEq_uniq _ _ _ H) as Hun.
  assert (Hun2 : uniq (labels W2 ++ labels W1)) by exact (uniq_remove_mid _ _ _ _ Hun).
  eapply s4_DefEq_subst with (P1 := labels W2) (P2 := labels W1) (p := p).
  - exact H.
  - intros psi. exact (s4_CGDefEq_weaken nil (labels W1) (labels W2) psi p u u (s6_Typing_CG _ _ _ _ Hu psi) Hun2).
Qed.

Lemma hs8_fv_body : forall B x D, x `notin` fv_tm_tm_tm B ->
  fv_tm_tm_tm (open_tm_wrt_tm B (a_Var_f x)) [<=] add x D -> fv_tm_tm_tm B [<=] D.
Proof.
  intros. pose proof s1_fv_open_lower B (a_Var_f x). fsetdec.
Qed.

Lemma hs8_fv_aux :
 (forall W, Ctx W -> forall y g A, binds y (g,A) W -> fv_tm_tm_tm A [<=] dom W) /\
 (forall W psi a A, Typing W psi a A -> fv_tm_tm_tm a [<=] dom W /\ fv_tm_tm_tm A [<=] dom W).
Proof.
  apply Ctx_Typing_mutind.
  - intros y g A H. inversion H.
  - intros W x psi0 A psi s c IHc t IHt n y g A' H.
    apply binds_cons_iff in H. destruct H as [[-> E]|H].
    + injection E as <- <-. destruct IHt as [IH1 IH2]. simpl. fsetdec.
    + pose proof (IHc _ _ _ H). simpl. fsetdec.
  - intros. simpl. split; fsetdec.
  - intros W psi y A psi0 c IHc l b. pose proof (IHc _ _ _ b). pose proof (binds_In _ _ _ _ b). simpl. split; fsetdec.
  - intros L W psi psi0 A B s3 s1 s2 tA IHA tB IHB r.
    pick fresh y for (L `union` fv_tm_tm_tm B).
    destruct (IHB y ltac:(fsetdec)) as [HB _]. simpl in HB.
    pose proof (hs8_fv_body B y (dom W) ltac:(fsetdec) ltac:(fsetdec)).
    destruct IHA as [HA _]. simpl. split; fsetdec.
  - intros L W psi psi0 A b B psi1 s tb IHb tP IHP.
    pick fresh y for (L `union` fv_tm_tm_tm b `union` fv_tm_tm_tm B).
    destruct (IHb y ltac:(fsetdec)) as [Hb HB]. simpl in Hb, HB.
    pose proof (hs8_fv_body b y (dom W) ltac:(fsetdec) ltac:(fsetdec)).
    destruct IHP as [H0 _]. simpl in H0. simpl. split; fsetdec.
  - intros W psi b psi0 a B A t1 IH1 t2 IH2.
    destruct IH1 as [H1 H2]. destruct IH2 as [H3 H4].
    simpl in H2. pose proof (s1_fv_open_upper B a). simpl. split; fsetdec.
  - intros W psi a B A psi0 s t1 IH1 t2 IH2 d.
    destruct IH1 as [H1 H2]. destruct IH2 as [H3 H4]. split; assumption.
  - intros W psi psi0 a psi1 A psi2 s t IH.
    destruct IH as [H1 H2]. simpl in H1. simpl. split; fsetdec.
  - intros W psi psi0 a b psi1 A s2 psi2 s1 t1 IH1 t2 IH2 t3 IH3 r l1 l2.
    destruct IH1 as [H1 H2]. destruct IH2 as [H3 H4]. destruct IH3 as [H5 H6].
    simpl. split; fsetdec.
  - intros L W psi a b B a1 psi0 A psi1 s a0 psi2 s1 tB IHB ta IHa tb IHb tA IHA.
    pick fresh y for (L `union` fv_tm_tm_tm B).
    destruct (IHB y ltac:(fsetdec)) as [HB _]. simpl in HB.
    pose proof (hs8_fv_body B y (dom W) ltac:(fsetdec) ltac:(fsetdec)).
    destruct IHa as [H1 H2]. destruct IHb as [H3 H4].
    simpl in H2.
    pose proof (s1_fv_open_upper B a1). simpl. split; fsetdec.
  - intros W psi psi0 A s2 s1 t IH r. destruct IH as [H1 H2]. simpl. split; fsetdec.
  - intros W psi psi0 a A psi1 s t1 IH1 t2 IH2. destruct IH1 as [H1 H2]. destruct IH2 as [H3 H4]. simpl in *. split; fsetdec.
  - intros W psi psi0 a A t IH l. destruct IH as [H1 H2]. simpl in H2. simpl. split; fsetdec.
  - intros L W psi psi0 A B s3 s1 s2 tA IHA tB IHB r.
    pick fresh y for (L `union` fv_tm_tm_tm B).
    destruct (IHB y ltac:(fsetdec)) as [HB _]. simpl in HB.
    pose proof (hs8_fv_body B y (dom W) ltac:(fsetdec) ltac:(fsetdec)).
    destruct IHA as [HA _]. simpl. split; fsetdec.
  - intros W psi a psi0 b A B psi1 s t1 IH1 t2 IH2 t3 IH3.
    destruct IH1 as [H1 H2]. destruct IH2 as [H3 H4]. destruct IH3 as [H5 H6].
    simpl in *. split; fsetdec.
  - intros W psi psi0 a A B t IH l. destruct IH as [H1 H2]. simpl in H2. simpl. split; fsetdec.
  - intros W psi psi0 a B A t1 IH1 t2 IH2. destruct IH1 as [H1 H2]. destruct IH2 as [H3 H4]. simpl in H2.
    pose proof (s1_fv_open_upper B (a_Proj1 psi0 a)). simpl in *. split; fsetdec.
  - intros. simpl. split; fsetdec.
  - intros W psi psi0 s t IH. destruct IH as [H1 H2]. simpl. split; fsetdec.
  - intros. simpl. split; fsetdec.
  - intros W psi psi0 s t IH. destruct IH as [H1 H2]. simpl. split; fsetdec.
  - intros W psi psi0 s t IH. destruct IH as [H1 H2]. simpl. split; fsetdec.
  - intros W psi a b0 b1 A t1 IH1 t2 IH2 t3 IH3.
    destruct IH1 as [H1 H2]. destruct IH2 as [H3 H4]. destruct IH3 as [H5 H6]. simpl. split; fsetdec.
Qed.

Lemma hs8_Ctx_binds_fv : forall W, Ctx W -> forall y g A, binds y (g,A) W -> fv_tm_tm_tm A [<=] dom W.
Proof. exact (proj1 hs8_fv_aux). Qed.
Lemma hs8_Typing_fv : forall W psi a A, Typing W psi a A -> fv_tm_tm_tm a [<=] dom W /\ fv_tm_tm_tm A [<=] dom W.
Proof. exact (proj2 hs8_fv_aux). Qed.

Lemma hs8_subst_ctx_cons : forall u x y g A W,
  subst_ctx u x ((y ~ (g,A)) ++ W) = (y ~ (g, subst_tm_tm u x A)) ++ subst_ctx u x W.
Proof. reflexivity. Qed.

Lemma hs8_binds_mid : forall (W2 W1 : context) x (b0 b : grade * tm),
  uniq (W2 ++ (x ~ b0) ++ W1) -> binds x b (W2 ++ (x ~ b0) ++ W1) -> b = b0.
Proof.
  intros W2 W1 x b0 b Hu Hb.
  refine (binds_unique _ x b b0 _ Hb _ Hu).
  apply binds_app_3. apply binds_app_2. apply binds_one_3; reflexivity.
Qed.

Lemma hs8_notin_tail : forall (W2 W1 : context) x (b : grade * tm),
  uniq (W2 ++ (x ~ b) ++ W1) -> x `notin` dom W1.
Proof.
  intros W2 W1 x b Hu.
  pose proof (uniq_app_2 _ _ _ Hu) as H2.
  exact (proj2 (proj1 (uniq_cons_iff _ x b W1) H2)).
Qed.

Lemma hs8_subst_aux : forall u,
 (forall W, Ctx W -> forall W2 x p AX W1, W = W2 ++ (x ~ (p,AX)) ++ W1 -> Typing W1 p u AX ->
    Ctx (subst_ctx u x W2 ++ W1)) /\
 (forall W psi a B, Typing W psi a B -> forall W2 x p AX W1, W = W2 ++ (x ~ (p,AX)) ++ W1 -> Typing W1 p u AX ->
    Typing (subst_ctx u x W2 ++ W1) psi (subst_tm_tm u x a) (subst_tm_tm u x B)).
Proof.
  intros u. apply Ctx_Typing_mutind.
  - intros W2 x p AX W1 E Hu. destruct W2; simpl in E; discriminate.
  - intros W x0 psi0 A0 psi s c IHc t IHt n W2 x p AX W1 E Hu.
    destruct W2 as [|[y [g A']] W2]; simpl in E.
    + injection E as <- <- <-. simpl. exact (s6_Typing_Ctx _ _ _ _ Hu).
    + injection E as <- <- <- E.
      rewrite hs8_subst_ctx_cons. 
      apply Ctx_Cons with (s := s) (psi := psi).
      * exact (IHc W2 x p AX W1 E Hu).
      * exact (IHt W2 x p AX W1 E Hu).
      * rewrite E in n. change (~ AtomSetImpl.In x0 (dom (W2 ++ (x ~ (p,AX)) ++ W1))) in n.
        pose proof (dom_app _ (subst_ctx u x W2) W1).
        pose proof (s6_dom_subst_ctx u x W2).
        pose proof (dom_app _ W2 ((x ~ (p,AX)) ++ W1)).
        pose proof (dom_app _ (x ~ (p,AX)) W1).
        rewrite H0 in H. change (~ AtomSetImpl.In x0 (dom (subst_ctx u x W2 ++ W1))). fsetdec.
  - (* T_Type *)
    intros W psi s1 s2 c IHc ax W2 x p AX W1 E Hu. subst W. simpl subst_tm_tm.
    apply T_Type; [exact (IHc W2 x p AX W1 eq_refl Hu) | exact ax].
  - (* T_Var *)
    intros W psi y A0 psi0 c IHc l b W2 x p AX W1 E Hu. subst W.
    pose proof (IHc W2 x p AX W1 eq_refl Hu) as Hc'.
    pose proof (s6_Ctx_uniq _ c) as Hun.
    pose proof (hs8_notin_tail _ _ _ _ Hun) as Hnx.
    simpl subst_tm_tm. destruct (y == x) as [->|ne].
    + pose proof (hs8_binds_mid _ _ _ _ _ Hun b) as Eb. injection Eb as E1 E2. rewrite E2. rewrite E1 in l.
      pose proof (hs8_Typing_fv _ _ _ _ Hu) as [_ Hfv].
      rewrite (s1_subst_fresh AX u x ltac:(fsetdec)).
      apply s6_Typing_mono with (psi := p); [|exact l].
      exact (s6_Typing_weaken nil W1 (subst_ctx u x W2) p u AX Hu Hc').
    + apply binds_app_1 in b. destruct b as [b|b].
      * apply T_Var with (psi0 := psi0); [exact Hc' | exact l |].
        apply binds_app_2.
        exact (binds_map_2 _ _ (fun '(g, A) => (g, subst_tm_tm u x A)) y (psi0,A0) W2 b).
      * apply binds_app_1 in b. destruct b as [b|b].
        -- apply binds_cons_iff in b. destruct b as [[E1 _]|b]; [congruence | inversion b].
        -- pose proof (hs8_Ctx_binds_fv _ (s6_Typing_Ctx _ _ _ _ Hu) _ _ _ b) as Hf.
           rewrite (s1_subst_fresh A0 u x ltac:(fsetdec)).
           apply T_Var with (psi0 := psi0); [exact Hc' | exact l |].
           apply binds_app_3. exact b.
  - (* T_Pi *)
    intros L W psi psi0 A B s3 s1 s2 tA IHA tB IHB r W2 x p AX W1 E Hu. subst W. simpl subst_tm_tm.
    pose proof (s6_Typing_lc _ _ _ _ Hu) as lcu.
    apply T_Pi with (L := L `union` singleton x) (s1 := s1) (s2 := s2).
    + exact (IHA W2 x p AX W1 eq_refl Hu).
    + intros y Hy. assert (Hne : x <> y) by fsetdec.
      pose proof (IHB y ltac:(fsetdec) ((y ~ (psi0,A)) ++ W2) x p AX W1 eq_refl Hu) as Hy2.
      rewrite hs8_subst_ctx_cons in Hy2.
      rewrite s1_subst_open_var; [|assumption|assumption]. exact Hy2.
    + exact r.
  - (* T_Abs *)
    intros L W psi psi0 A b B psi1 s tb IHb tP IHP W2 x p AX W1 E Hu. subst W. simpl subst_tm_tm.
    pose proof (s6_Typing_lc _ _ _ _ Hu) as lcu.
    apply T_Abs with (L := L `union` singleton x) (psi1 := psi1) (s := s).
    + intros y Hy. assert (Hne : x <> y) by fsetdec.
      pose proof (IHb y ltac:(fsetdec) ((y ~ (psi0,A)) ++ W2) x p AX W1 eq_refl Hu) as Hy2.
      rewrite hs8_subst_ctx_cons in Hy2.
      rewrite s1_subst_open_var; [|assumption|assumption].
      rewrite s1_subst_open_var; [|assumption|assumption]. exact Hy2.
    + exact (IHP W2 x p AX W1 eq_refl Hu).
  - (* T_App *)
    intros W psi b psi0 a B A t1 IH1 t2 IH2 W2 x p AX W1 E Hu. subst W.
    pose proof (s6_Typing_lc _ _ _ _ Hu) as lcu.
    rewrite s1_subst_open; [|exact lcu]. simpl subst_tm_tm.
    apply T_App with (A := subst_tm_tm u x A).
    + exact (IH1 W2 x p AX W1 eq_refl Hu).
    + exact (IH2 W2 x p AX W1 eq_refl Hu).
  - (* T_Conv *)
    intros W psi a B A psi0 s t1 IH1 t2 IH2 d W2 x p AX W1 E Hu. subst W.
    apply T_Conv with (A := subst_tm_tm u x A) (psi0 := psi0) (s := s).
    + exact (IH1 W2 x p AX W1 eq_refl Hu).
    + exact (IH2 W2 x p AX W1 eq_refl Hu).
    + exact (s8_DefEq_subst_typed W2 x p AX W1 _ _ u d Hu).
  - (* T_Refl *)
    intros W psi psi0 a psi1 A psi2 s t IH W2 x p AX W1 E Hu. subst W. simpl subst_tm_tm.
    apply T_Refl with (psi2 := psi2) (s := s).
    exact (IH W2 x p AX W1 eq_refl Hu).
  - (* T_CEq *)
    intros W psi psi0 a b psi1 A s2 psi2 s1 t1 IH1 t2 IH2 t3 IH3 r l1 l2 W2 x p AX W1 E Hu. subst W. simpl subst_tm_tm.
    apply T_CEq with (s2 := s2) (psi2 := psi2) (s1 := s1).
    + exact (IH1 W2 x p AX W1 eq_refl Hu).
    + exact (IH2 W2 x p AX W1 eq_refl Hu).
    + exact (IH3 W2 x p AX W1 eq_refl Hu).
    + exact r. + exact l1. + exact l2.
  - (* T_Transp *)
    intros L W psi a b B a1 psi0 A psi1 s a0 psi2 s1 tB IHB ta IHa tb IHb tA IHA W2 x p AX W1 E Hu. subst W.
    pose proof (s6_Typing_lc _ _ _ _ Hu) as lcu.
    rewrite s1_subst_open; [|exact lcu]. simpl subst_tm_tm.
    pose proof (IHb W2 x p AX W1 eq_refl Hu) as Hb. rewrite s1_subst_open in Hb; [|exact lcu].
    apply T_Transp with (L := L `union` singleton x) (psi0 := psi0) (psi1 := psi1) (A := subst_tm_tm u x A) (s := s)
       (a0 := subst_tm_tm u x a0) (psi2 := psi2) (s1 := s1).
    + intros y Hy. assert (Hne : x <> y) by fsetdec.
      pose proof (IHB y ltac:(fsetdec) ((y ~ (psi1,A)) ++ W2) x p AX W1 eq_refl Hu) as Hy2.
      rewrite hs8_subst_ctx_cons in Hy2.
      rewrite s1_subst_open_var; [|assumption|assumption]. exact Hy2.
    + exact (IHa W2 x p AX W1 eq_refl Hu).
    + exact Hb.
    + exact (IHA W2 x p AX W1 eq_refl Hu).
  - (* T_T *)
    intros W psi psi0 A s2 s1 t IH r W2 x p AX W1 E Hu. subst W. simpl subst_tm_tm.
    apply T_T with (s1 := s1); [|exact r].
    exact (IH W2 x p AX W1 eq_refl Hu).
  - (* T_Box *)
    intros W psi psi0 a A psi1 s t1 IH1 t2 IH2 W2 x p AX W1 E Hu. subst W. simpl subst_tm_tm.
    apply T_Box with (psi1 := psi1) (s := s).
    + exact (IH1 W2 x p AX W1 eq_refl Hu).
    + exact (IH2 W2 x p AX W1 eq_refl Hu).
  - (* T_Unbox *)
    intros W psi psi0 a A t IH l W2 x p AX W1 E Hu. subst W. simpl subst_tm_tm.
    apply T_Unbox with (psi0 := psi0); [|exact l].
    exact (IH W2 x p AX W1 eq_refl Hu).
  - (* T_SSigma *)
    intros L W psi psi0 A B s3 s1 s2 tA IHA tB IHB r W2 x p AX W1 E Hu. subst W. simpl subst_tm_tm.
    pose proof (s6_Typing_lc _ _ _ _ Hu) as lcu.
    apply T_SSigma with (L := L `union` singleton x) (s1 := s1) (s2 := s2).
    + exact (IHA W2 x p AX W1 eq_refl Hu).
    + intros y Hy. assert (Hne : x <> y) by fsetdec.
      pose proof (IHB y ltac:(fsetdec) ((y ~ (psi0,A)) ++ W2) x p AX W1 eq_refl Hu) as Hy2.
      rewrite hs8_subst_ctx_cons in Hy2.
      rewrite s1_subst_open_var; [|assumption|assumption]. exact Hy2.
    + exact r.
  - (* T_SPair *)
    intros W psi a psi0 b A B psi1 s t1 IH1 t2 IH2 t3 IH3 W2 x p AX W1 E Hu. subst W. simpl subst_tm_tm.
    pose proof (s6_Typing_lc _ _ _ _ Hu) as lcu.
    pose proof (IH3 W2 x p AX W1 eq_refl Hu) as H3. rewrite s1_subst_open in H3; [|exact lcu].
    apply T_SPair with (psi1 := psi1) (s := s).
    + exact (IH1 W2 x p AX W1 eq_refl Hu).
    + exact (IH2 W2 x p AX W1 eq_refl Hu).
    + exact H3.
  - (* T_Proj1 *)
    intros W psi psi0 a A B t IH l W2 x p AX W1 E Hu. subst W. simpl subst_tm_tm.
    apply T_Proj1 with (psi0 := psi0) (B := subst_tm_tm u x B); [|exact l].
    exact (IH W2 x p AX W1 eq_refl Hu).
  - (* T_Proj2 *)
    intros W psi psi0 a B A t1 IH1 t2 IH2 W2 x p AX W1 E Hu. subst W.
    pose proof (s6_Typing_lc _ _ _ _ Hu) as lcu.
    rewrite s1_subst_open; [|exact lcu]. simpl subst_tm_tm.
    apply T_Proj2 with (A := subst_tm_tm u x A).
    + exact (IH1 W2 x p AX W1 eq_refl Hu).
    + exact (IH2 W2 x p AX W1 eq_refl Hu).
  - (* T_TyUnit *)
    intros W psi s c IHc r W2 x p AX W1 E Hu. subst W. simpl subst_tm_tm.
    apply T_TyUnit; [exact (IHc W2 x p AX W1 eq_refl Hu) | exact r].
  - (* T_TmUnit *)
    intros W psi psi0 s t IH W2 x p AX W1 E Hu. subst W. simpl subst_tm_tm.
    apply T_TmUnit with (psi0 := psi0) (s := s).
    exact (IH W2 x p AX W1 eq_refl Hu).
  - (* T_Bool *)
    intros W psi s c IHc r W2 x p AX W1 E Hu. subst W. simpl subst_tm_tm.
    apply T_Bool; [exact (IHc W2 x p AX W1 eq_refl Hu) | exact r].
  - (* T_True *)
    intros W psi psi0 s t IH W2 x p AX W1 E Hu. subst W. simpl subst_tm_tm.
    apply T_True with (psi0 := psi0) (s := s).
    exact (IH W2 x p AX W1 eq_refl Hu).
  - (* T_False *)
    intros W psi psi0 s t IH W2 x p AX W1 E Hu. subst W. simpl subst_tm_tm.
    apply T_False with (psi0 := psi0) (s := s).
    exact (IH W2 x p AX W1 eq_refl Hu).
  - (* T_If *)
    intros W psi a b0 b1 A t1 IH1 t2 IH2 t3 IH3 W2 x p AX W1 E Hu. subst W. simpl subst_tm_tm.
    apply T_If.
    + exact (IH1 W2 x p AX W1 eq_refl Hu).
    + exact (IH2 W2 x p AX W1 eq_refl Hu).
    + exact (IH3 W2 x p AX W1 eq_refl Hu).
Qed.

Lemma s8_Typing_subst : forall W2 x p A W1 psi a B u,
  Typing (W2 ++ (x ~ (p, A)) ++ W1) psi a B -> Typing W1 p u A ->
  Typing (subst_ctx u x W2 ++ W1) psi (subst_tm_tm u x a) (subst_tm_tm u x B).
Proof.
  intros W2 x p A W1 psi a B u H Hu.
  exact (proj2 (hs8_subst_aux u) _ _ _ _ H W2 x p A W1 eq_refl Hu).
Qed.

Lemma s8_Typing_open : forall L W p A psi b B u,
  (forall x, x \notin L -> Typing ((x ~ (p, A)) ++ W) psi (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))) ->
  Typing W p u A ->
  Typing W psi (open_tm_wrt_tm b u) (open_tm_wrt_tm B u).
Proof.
  intros L W p A psi b B u H Hu.
  pick fresh x for (L `union` fv_tm_tm_tm b `union` fv_tm_tm_tm B).
  pose proof (s8_Typing_subst nil x p A W psi _ _ u (H x ltac:(fsetdec)) Hu) as H1.
  rewrite <- (s1_subst_intro b u x ltac:(fsetdec)) in H1.
  rewrite <- (s1_subst_intro B u x ltac:(fsetdec)) in H1.
  exact H1.
Qed.

Lemma hs8_reg_type : forall W, Ctx W -> forall (s : Qual.sort_sig.sort) (psi : grade), exists psi' s', Typing W psi' (a_Type s) (a_Type s').
Proof.
  intros W c s psi. destruct (sort_regularity s) as [s' ax].
  exists psi, s'. apply T_Type; assumption.
Qed.

Lemma s8_Typing_regular : forall W psi a A, Typing W psi a A -> exists psi' s, Typing W psi' A (a_Type s).
Proof.
  intros W psi a A H. induction H as
   [W psi s1 s2 c ax
   |W psi x A psi0 c l b
   |L W psi psi0 A B s3 s1 s2 tA IHA tB IHB r
   |L W psi psi0 A b B psi1 s tb IHb tP IHP
   |W psi b psi0 a B A t1 IH1 t2 IH2
   |W psi a B A psi0 s t1 IH1 t2 IH2 d
   |W psi psi0 a psi1 A psi2 s t IH
   |W psi psi0 a b psi1 A s2 psi2 s1 t1 IH1 t2 IH2 t3 IH3 r l1 l2
   |L W psi a b B a1 psi0 A psi1 s a0 psi2 s1 tB IHB ta IHa tb IHb tA IHA
   |W psi psi0 A s2 s1 t IH r
   |W psi psi0 a A psi1 s t1 IH1 t2 IH2
   |W psi psi0 a A t IH l
   |L W psi psi0 A B s3 s1 s2 tA IHA tB IHB r
   |W psi a psi0 b A B psi1 s t1 IH1 t2 IH2 t3 IH3
   |W psi psi0 a A B t IH l
   |W psi psi0 a B A t1 IH1 t2 IH2
   |W psi s c r
   |W psi psi0 s t IH
   |W psi s c r
   |W psi psi0 s t IH
   |W psi psi0 s t IH
   |W psi a b0 b1 A t1 IH1 t2 IH2 t3 IH3].
  - exact (hs8_reg_type W c s2 psi).
  - destruct (s6_Ctx_binds_typed _ _ _ _ c b) as [q [s Hq]]. exists q, s. exact Hq.
  - exact (hs8_reg_type W (s6_Typing_Ctx _ _ _ _ tA) s3 psi).
  - exists psi1, s. exact tP.
  - destruct IH1 as [q [s Hq]].
    destruct (s7_inv_Pi _ _ _ _ _ _ Hq) as [L1 [s1 [s2 [s3 [HA [HB [r d]]]]]]].
    exists q, s2. exact (s8_Typing_open L1 W psi0 A q B (a_Type s2) a HB t2).
  - exists psi0, s. exact t2.
  - exists psi2, s. exact t.
  - exact (hs8_reg_type W (s6_Typing_Ctx _ _ _ _ t1) s2 psi).
  - destruct IHa as [q [s' Hq]].
    destruct (s7_inv_CEq _ _ _ _ _ _ _ _ Hq) as [p2 [s3 [s4 [Ha0 [Ha1 _]]]]].
    exists psi0, s. exact (s8_Typing_open L W psi1 A psi0 B (a_Type s) a1 tB Ha1).
  - exact (hs8_reg_type W (s6_Typing_Ctx _ _ _ _ t) s2 psi).
  - exists psi1, s. exact t2.
  - destruct IH as [q [s' Hq]].
    destruct (s7_inv_T _ _ _ _ _ Hq) as [s1 [s2 [HA _]]].
    exists q, s1. exact HA.
  - exact (hs8_reg_type W (s6_Typing_Ctx _ _ _ _ tA) s3 psi).
  - exists psi1, s. exact t1.
  - destruct IH as [q [s' Hq]].
    destruct (s7_inv_SSigma _ _ _ _ _ _ Hq) as [L1 [s1 [s2 [s3 [HA [HB _]]]]]].
    exists q, s1. exact HA.
  - destruct IH1 as [q [s' Hq]].
    destruct (s7_inv_SSigma _ _ _ _ _ _ Hq) as [L1 [s1 [s2 [s3 [HA [HB _]]]]]].
    exists q, s2. exact (s8_Typing_open L1 W psi0 A q B (a_Type s2) (a_Proj1 psi0 a) HB t2).
  - exact (hs8_reg_type W c s psi).
  - exists psi0, s. exact t.
  - exact (hs8_reg_type W c s psi).
  - exists psi0, s. exact t.
  - exists psi0, s. exact t.
  - exact IH2.
Qed.

Lemma s8_Typing_lc_type : forall W psi a A, Typing W psi a A -> lc_tm A.
Proof.
  intros W psi a A H.
  destruct (s8_Typing_regular _ _ _ _ H) as [q [s Hq]].
  exact (s6_Typing_lc _ _ _ _ Hq).
Qed.

Lemma s8_Typing_Red_GDefEq : forall W g a A b psi, Typing W g a A -> Red a b -> g <= psi ->
  GDefEq (labels W) psi a b.
Proof.
  intros W g a A b psi H R l.
  apply s5_GE0_Pars_GDefEq.
  - exact (s6_Typing_refl _ _ _ _ _ H l).
  - apply s2_Par_Pars. apply s2_Red_Par. exact R.
Qed.

Lemma s8_Typing_body_rel : forall L W p A g B u v psi,
  (forall x, x \notin L -> exists T, Typing ((x ~ (p, A)) ++ W) g (open_tm_wrt_tm B (a_Var_f x)) T) ->
  g <= psi -> CGDefEq (labels W) psi p u v ->
  GDefEq (labels W) psi (open_tm_wrt_tm B u) (open_tm_wrt_tm B v).
Proof.
  intros L W p A g B u v psi H l C.
  pick fresh x for (L `union` fv_tm_tm_tm B).
  destruct (H x ltac:(fsetdec)) as [T HT].
  pose proof (s6_Typing_refl _ _ _ _ psi HT l) as G.
  rewrite s6_labels_cons in G.
  pose proof (s3_GE0_GDefEq _ _ _ _ G) as G'.
  pose proof (s4_GDefEq_subst nil x p (labels W) psi _ _ u v G' C) as G''.
  rewrite <- (s1_subst_intro B u x ltac:(fsetdec)) in G''.
  rewrite <- (s1_subst_intro B v x ltac:(fsetdec)) in G''.
  exact G''.
Qed.

(* ===================== PART 9: preservation and progress ===================== *)
Import Order.TTheory.
Arguments s7_inv_Abs {W psi p A b T} _.
Arguments s7_inv_Refl {W psi T} _.
Arguments s7_inv_Box {W psi p a T} _.
Arguments s7_inv_SPair {W psi a p b T} _.
Arguments s7_inv_Pi {W psi p A B T} _.
Arguments s7_inv_SSigma {W psi p A B T} _.
Arguments s7_inv_T {W psi p A T} _.
Arguments s7_inv_CEq {W psi p a b q A T} _.
Arguments s7_inv_Type {W psi s T} _.
Arguments s7_inv_TyUnit {W psi T} _.
Arguments s7_inv_Bool {W psi T} _.
Arguments s7_inv_TmUnit {W psi T} _.
Arguments s7_inv_True {W psi T} _.
Arguments s7_inv_False {W psi T} _.
Arguments s8_Typing_regular {W psi a A} _.
Arguments s8_Typing_lc_type {W psi a A} _.
Arguments s6_Typing_lc {W psi a A} _.
Arguments s6_Typing_Ctx {W psi a A} _.
Arguments s6_Typing_CG {W p u A} _ psi.
Arguments s6_Typing_mono {W psi a A psi'} _ _.
Arguments s6_Typing_refl {W g t T psi} _ _.
Arguments s8_Typing_Red_GDefEq {W g a A b psi} _ _ _.
Arguments s5_DefEq_rigid_tag {P X Y} _ _ _.
Arguments s5_DefEq_Pi_inj {P p A B p' A' B'} _.
Arguments s5_DefEq_SSigma_inj {P p A B p' A' B'} _.
Arguments s5_DefEq_T_inj {P p A p' A'} _.
Arguments s5_DefEq_CEq_inj {P p a b q A p' a' b' q' A'} _.
Arguments s4_DefEq_sym {P a b} _.
Arguments s3_GE0_GDefEq {P psi a b} _.
Arguments s3_CG0_CGDefEq {P psi p a b} _.
Arguments s4_DefEqQ_sym {R P a b} _.
Arguments s4_DefEqQ_DefEq {R P a b} _.
Arguments s4_DefEq_lc {P a b} _.

Lemma hs9_join3 : forall a b c : grade, a <= a `|` b `|` c /\ b <= a `|` b `|` c /\ c <= a `|` b `|` c.
Proof.
  intros a b c. repeat split.
  - exact: (le_trans (leUl a b) (leUl _ c)).
  - exact: (le_trans (leUr b a) (leUl _ c)).
  - exact: (leUr c (a `|` b)).
Qed.

Lemma hs9_conv : forall W psi a A B psi0 s,
  Typing W psi a A -> DefEq (labels W) A B -> Typing W psi0 B (a_Type s) -> Typing W psi a B.
Proof. intros. eapply T_Conv; eauto. Qed.

(* the body of a typed Pi/SSigma type, opened with a typed argument, is a type *)
Lemma hs9_open_Pi_typed : forall W psi p A B u s,
  Typing W psi (a_Pi p A B) (a_Type s) -> Typing W p u A ->
  exists psi' s', Typing W psi' (open_tm_wrt_tm B u) (a_Type s').
Proof.
  intros W psi p A B u s H Hu.
  destruct (s7_inv_Pi H) as (L & s1 & s2 & s3 & HA & HB & _ & _).
  exists psi, s2.
  exact (s8_Typing_open L W p A psi B (a_Type s2) u HB Hu).
Qed.

Arguments hs9_open_Pi_typed {W psi p A B u s} _ _.

Lemma hs9_open_SSigma_typed : forall W psi p A B u s,
  Typing W psi (a_SSigma p A B) (a_Type s) -> Typing W p u A ->
  exists psi' s', Typing W psi' (open_tm_wrt_tm B u) (a_Type s').
Proof.
  intros W psi p A B u s H Hu.
  destruct (s7_inv_SSigma H) as (L & s1 & s2 & s3 & HA & HB & _ & _).
  exists psi, s2.
  exact (s8_Typing_open L W p A psi B (a_Type s2) u HB Hu).
Qed.

Arguments hs9_open_SSigma_typed {W psi p A B u s} _ _.

(* DefEq of bodies opened with the same typed argument *)
Lemma hs9_DefEq_open_same : forall W p A B1 B u L,
  (forall x, x \notin L -> DefEq ((x ~ p) ++ labels W) (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))) ->
  Typing W p u A ->
  DefEq (labels W) (open_tm_wrt_tm B1 u) (open_tm_wrt_tm B u).
Proof.
  intros W p A B1 B u L H Hu.
  pick fresh x for (L `union` fv_tm_tm_tm B1 `union` fv_tm_tm_tm B).
  assert (Hx : x `notin` L) by fsetdec.
  specialize (H x Hx).
  pose proof (s4_DefEq_subst nil x p (labels W) _ _ u H (s6_Typing_CG Hu)) as H1.
  simpl in H1.
  rewrite (s1_subst_intro B1 u x ltac:(fsetdec)).
  rewrite (s1_subst_intro B u x ltac:(fsetdec)).
  exact H1.
Qed.

(* beta reduction *)
Lemma hs9_beta : forall W psi p A B A1 a1 a0,
  Typing W psi (a_Abs p A1 a1) (a_Pi p A B) -> Typing W p a0 A ->
  Typing W psi (open_tm_wrt_tm a1 a0) (open_tm_wrt_tm B a0).
Proof.
  intros W psi p A B A1 a1 a0 H Ha0.
  destruct (s7_inv_Abs H) as (B1 & L & psi1 & s & HB1 & HPi1 & HDef).
  destruct (s5_DefEq_Pi_inj HDef) as (_ & HA & L' & HBB).
  destruct (s7_inv_Pi HPi1) as (L2 & s1 & s2 & s3 & HA1 & _ & _ & _).
  assert (Ha0' : Typing W p a0 A1).
  { eapply hs9_conv; [exact Ha0 | exact (s4_DefEq_sym HA) | exact HA1]. }
  pose proof (s8_Typing_open L W p A1 psi a1 B1 a0 HB1 Ha0') as H1.
  destruct (s8_Typing_regular H) as (psi' & s' & Hreg).
  destruct (hs9_open_Pi_typed Hreg Ha0) as (psi'' & s'' & Htyp).
  eapply hs9_conv; [exact H1 | | exact Htyp].
  eapply hs9_DefEq_open_same; [exact HBB | exact Ha0'].
Qed.

Lemma hs9_transp_refl : forall W psi L B psi0 a0 a1 psi1 A b s,
  (forall x, x \notin L -> Typing ((x ~ (psi1, A)) ++ W) psi0 (open_tm_wrt_tm B (a_Var_f x)) (a_Type s)) ->
  Typing W psi a_Refl (a_CEq psi0 a0 a1 psi1 A) ->
  Typing W psi b (open_tm_wrt_tm B a0) ->
  Typing W psi b (open_tm_wrt_tm B a1).
Proof.
  intros W psi L B psi0 a0 a1 psi1 A b s HB HR Hb.
  destruct (s7_inv_Refl HR) as (p & a & q & A' & psi2 & s' & Hty & HDef).
  destruct (s5_DefEq_CEq_inj HDef) as (Hp & Hq & Hd0 & Hd1).
  destruct (s8_Typing_regular HR) as (psi' & s'' & HCEq).
  destruct (s7_inv_CEq HCEq) as (psi3 & s1 & s2 & Ha0 & Ha1 & HA & Hr & H1 & H2 & _).
  assert (Hd : DefEqQ (fun psi => p <= psi) (labels W) a0 a1).
  { eapply EQ_Trans; [apply s4_DefEqQ_sym; exact Hd0 | exact Hd1]. }
  pick fresh x for (L `union` fv_tm_tm_tm B).
  assert (HBx : Typing ((x ~ (psi1, A)) ++ W) psi0 (open_tm_wrt_tm B (a_Var_f x)) (a_Type s)).
  { apply HB. fsetdec. }
  assert (Hdef : DefEq (labels W) (open_tm_wrt_tm B a0) (open_tm_wrt_tm B a1)).
  { pose proof (s4_DefEqQ_subst_rel (fun psi => p <= psi) nil x psi1 (labels W)
       (open_tm_wrt_tm B (a_Var_f x)) a0 a1) as Hs.
    assert (Hs1 : forall psi, p <= psi -> psi1 <= psi).
    { intros g Hg. rewrite Hp in Hg. exact (le_trans H1 (le_trans (le_refl _) Hg)). }
    assert (Hs2 : forall psi, p <= psi ->
       GDefEq (nil ++ (x ~ psi1) ++ labels W) psi (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))).
    { intros g Hg. rewrite Hp in Hg.
      pose proof (s6_Typing_refl HBx Hg) as HG.
      rewrite s6_labels_cons in HG.
      exact (s3_GE0_GDefEq HG). }
    pose proof (Hs Hs1 Hs2 Hd) as Hs3. simpl in Hs3.
    rewrite <- (s1_subst_intro B a0 x ltac:(fsetdec)) in Hs3.
    rewrite <- (s1_subst_intro B a1 x ltac:(fsetdec)) in Hs3.
    exact Hs3. }
  pose proof (s8_Typing_open L W psi1 A psi0 B (a_Type s) a1 HB Ha1) as Hty1.
  eapply hs9_conv; [exact Hb | exact Hdef | exact Hty1].
Qed.

Lemma hs9_unbox_box : forall W psi p A a,
  Typing W psi (a_Box p a) (a_T p A) -> p <= psi -> Typing W psi a A.
Proof.
  intros W psi p A a H Hp.
  destruct (s7_inv_Box H) as (A' & psi1 & s & Ha & HT & HDef).
  destruct (s5_DefEq_T_inj HDef) as (_ & HA).
  destruct (s8_Typing_regular H) as (psi' & s' & Hreg).
  destruct (s7_inv_T Hreg) as (s1 & s2 & HAty & _ & _).
  eapply hs9_conv; [ | exact HA | exact HAty].
  exact (s6_Typing_mono Ha Hp).
Qed.

Lemma hs9_proj1_beta : forall W psi p A B c b,
  Typing W psi (a_SPair c p b) (a_SSigma p A B) -> p <= psi -> Typing W psi c A.
Proof.
  intros W psi p A B c b H Hp.
  destruct (s7_inv_SPair H) as (A1 & B1 & psi1 & s & HS & Hc & Hb & HDef).
  destruct (s5_DefEq_SSigma_inj HDef) as (_ & HA & L & HBB).
  destruct (s8_Typing_regular H) as (psi' & s' & Hreg).
  destruct (s7_inv_SSigma Hreg) as (L2 & s1 & s2 & s3 & HAty & _ & _ & _).
  eapply hs9_conv; [ | exact HA | exact HAty].
  exact (s6_Typing_mono Hc Hp).
Qed.

Lemma hs9_proj2_beta : forall W psi p A B c b,
  Typing W psi (a_SPair c p b) (a_SSigma p A B) ->
  Typing W p (a_Proj1 p (a_SPair c p b)) A ->
  Typing W psi b (open_tm_wrt_tm B (a_Proj1 p (a_SPair c p b))).
Proof.
  intros W psi p A B c b H Hproj.
  destruct (s7_inv_SPair H) as (A1 & B1 & psi1 & s & HS & Hc & Hb & HDef).
  destruct (s5_DefEq_SSigma_inj HDef) as (_ & HA & L & HBB).
  destruct (s8_Typing_regular H) as (psi' & s' & Hreg).
  destruct (s7_inv_SSigma Hreg) as (L2 & s1 & s2 & s3 & HAty & HBty & _ & _).
  pose proof (hs9_DefEq_open_same W p A1 B1 B c L HBB Hc) as D1.
  assert (D2 : DefEq (labels W) (open_tm_wrt_tm B c) (open_tm_wrt_tm B (a_Proj1 p (a_SPair c p b)))).
  { eapply E_One with (psi := psi `|` psi' `|` p).
    destruct (hs9_join3 psi psi' p) as (J1 & J2 & J3).
    eapply (s8_Typing_body_rel L2 W p A psi' B c (a_Proj1 p (a_SPair c p b))).
    - intros x Hx. exists (a_Type s2). apply HBty. exact Hx.
    - exact J2.
    - apply CGE_Leq; [exact J3 |].
      apply GE_Sym. eapply GE_Proj1Beta; [ | exact J3].
      exact (s3_GE0_GDefEq (s6_Typing_refl H J1)). }
  assert (Htyp : Typing W psi' (open_tm_wrt_tm B (a_Proj1 p (a_SPair c p b))) (a_Type s2)).
  { exact (s8_Typing_open L2 W p A psi' B (a_Type s2) _ HBty Hproj). }
  eapply hs9_conv; [exact Hb | | exact Htyp].
  eapply E_Trans; [exact D1 | exact D2].
Qed.

Lemma hs9_proj2_cong : forall W psi p A B a a',
  Typing W psi a (a_SSigma p A B) -> Red a a' ->
  Typing W psi a' (a_SSigma p A B) ->
  Typing W p (a_Proj1 p a) A -> Typing W p (a_Proj1 p a') A ->
  Typing W psi (a_Proj2 p a') (open_tm_wrt_tm B (a_Proj1 p a)).
Proof.
  intros W psi p A B a a' H Hred H' Hp Hp'.
  destruct (s8_Typing_regular H) as (psi' & s' & Hreg).
  destruct (s7_inv_SSigma Hreg) as (L2 & s1 & s2 & s3 & HAty & HBty & _ & _).
  assert (Htyp : Typing W psi' (open_tm_wrt_tm B (a_Proj1 p a)) (a_Type s2)).
  { exact (s8_Typing_open L2 W p A psi' B (a_Type s2) _ HBty Hp). }
  assert (Hdef : DefEq (labels W) (open_tm_wrt_tm B (a_Proj1 p a')) (open_tm_wrt_tm B (a_Proj1 p a))).
  { destruct (hs9_join3 psi psi' p) as (J1 & J2 & J3).
    eapply E_One with (psi := psi `|` psi' `|` p).
    eapply (s8_Typing_body_rel L2 W p A psi' B (a_Proj1 p a') (a_Proj1 p a)).
    - intros x Hx. exists (a_Type s2). apply HBty. exact Hx.
    - exact J2.
    - apply CGE_Leq; [exact J3 |].
      eapply GE_Proj1Cong; [ | exact J3].
      apply GE_Sym. exact (s8_Typing_Red_GDefEq H Hred J1). }
  eapply hs9_conv; [ | exact Hdef | exact Htyp].
  eapply T_Proj2; eauto.
Qed.

Theorem preservation :
    forall a b Γ ψ A,
      Typing Γ ψ a A ->
      Red a b ->
      Typing Γ ψ b A.
Proof.
  intros a b W psi A H. revert b.
  induction H; intros bb Hred; try (inversion Hred; fail).
  - (* T_App *)
    inversion Hred; subst.
    + eapply T_App; eauto.
    + eapply hs9_beta; eassumption.
  - (* T_Conv *)
    eapply T_Conv; eauto.
  - (* T_Transp *)
    inversion Hred; subst.
    + eapply T_Transp; eauto.
    + eapply hs9_transp_refl; eassumption.
  - (* T_Unbox *)
    inversion Hred; subst.
    + eapply T_Unbox; eauto.
    + eapply hs9_unbox_box; eassumption.
  - (* T_Proj1 *)
    inversion Hred; subst.
    + eapply T_Proj1; eauto.
    + eapply hs9_proj1_beta; eassumption.
  - (* T_Proj2 *)
    inversion Hred; subst.
    + eapply hs9_proj2_cong; try eassumption.
      * eapply IHTyping1; eassumption.
      * eapply IHTyping2. constructor. assumption.
    + eapply hs9_proj2_beta; eassumption.
  - (* T_If *)
    inversion Hred; subst.
    + eapply T_If; eauto.
    + assumption.
    + assumption.
Qed.

(* ------------------------------ progress ------------------------------ *)

Ltac hs9_contra HD :=
  exfalso;
  let E := fresh "E" in
  pose proof (s5_DefEq_rigid_tag HD) as E; simpl in E;
  specialize (E ltac:(discriminate) ltac:(discriminate)); discriminate E.

Ltac hs9_contra_any H :=
  first
  [ let HD := fresh "HD" in destruct (s7_inv_Abs H) as (? & ? & ? & ? & ? & ? & HD); hs9_contra HD
  | let HD := fresh "HD" in destruct (s7_inv_Refl H) as (? & ? & ? & ? & ? & ? & ? & HD); hs9_contra HD
  | let HD := fresh "HD" in destruct (s7_inv_Box H) as (? & ? & ? & ? & ? & HD); hs9_contra HD
  | let HD := fresh "HD" in destruct (s7_inv_SPair H) as (? & ? & ? & ? & ? & ? & ? & HD); hs9_contra HD
  | let HD := fresh "HD" in destruct (s7_inv_Pi H) as (? & ? & ? & ? & ? & ? & ? & HD); hs9_contra HD
  | let HD := fresh "HD" in destruct (s7_inv_SSigma H) as (? & ? & ? & ? & ? & ? & ? & HD); hs9_contra HD
  | let HD := fresh "HD" in destruct (s7_inv_T H) as (? & ? & ? & ? & HD); hs9_contra HD
  | let HD := fresh "HD" in destruct (s7_inv_CEq H) as (? & ? & ? & ? & ? & ? & ? & ? & ? & HD); hs9_contra HD
  | let HD := fresh "HD" in destruct (s7_inv_Type H) as (? & ? & HD); hs9_contra HD
  | let HD := fresh "HD" in destruct (s7_inv_TyUnit H) as (? & ? & HD); hs9_contra HD
  | let HD := fresh "HD" in destruct (s7_inv_Bool H) as (? & ? & HD); hs9_contra HD
  | let HD := fresh "HD" in pose proof (s7_inv_TmUnit H) as HD; hs9_contra HD
  | let HD := fresh "HD" in pose proof (s7_inv_True H) as HD; hs9_contra HD
  | let HD := fresh "HD" in pose proof (s7_inv_False H) as HD; hs9_contra HD ].

Lemma hs9_canon_Pi : forall psi b p A B, Typing nil psi b (a_Pi p A B) -> Value b ->
  exists A1 c, b = a_Abs p A1 c.
Proof.
  intros psi b p A B H Hv.
  destruct b; simpl in Hv; try discriminate;
  first [ hs9_contra_any H
        | destruct (s7_inv_Abs H) as (B1 & L & psi1 & s & _ & _ & HD);
          destruct (s5_DefEq_Pi_inj HD) as (Hq & _ & _); subst; eauto ].
Qed.

Lemma hs9_canon_SSigma : forall psi b p A B, Typing nil psi b (a_SSigma p A B) -> Value b ->
  exists a b2, b = a_SPair a p b2.
Proof.
  intros psi b p A B H Hv.
  destruct b; simpl in Hv; try discriminate;
  first [ hs9_contra_any H
        | destruct (s7_inv_SPair H) as (A1 & B1 & psi1 & s & _ & _ & _ & HD);
          destruct (s5_DefEq_SSigma_inj HD) as (Hq & _ & _); subst; eauto ].
Qed.

Lemma hs9_canon_CEq : forall psi b p x y q A, Typing nil psi b (a_CEq p x y q A) -> Value b -> b = a_Refl.
Proof.
  intros psi b p x y q A H Hv.
  destruct b; simpl in Hv; try discriminate;
  first [ hs9_contra_any H | reflexivity ].
Qed.

Lemma hs9_canon_T : forall psi b p A, Typing nil psi b (a_T p A) -> Value b ->
  exists c, b = a_Box p c.
Proof.
  intros psi b p A H Hv.
  destruct b; simpl in Hv; try discriminate;
  first [ hs9_contra_any H
        | destruct (s7_inv_Box H) as (A1 & psi1 & s & _ & _ & HD);
          destruct (s5_DefEq_T_inj HD) as (Hq & _); subst; eauto ].
Qed.

Lemma hs9_canon_Bool : forall psi b, Typing nil psi b a_Bool -> Value b -> b = a_True \/ b = a_False.
Proof.
  intros psi b H Hv.
  destruct b; simpl in Hv; try discriminate;
  first [ hs9_contra_any H | (left; reflexivity) | (right; reflexivity) ].
Qed.

Arguments hs9_canon_Pi {psi b p A B} _ _.
Arguments hs9_canon_SSigma {psi b p A B} _ _.
Arguments hs9_canon_CEq {psi b p x y q A} _ _.
Arguments hs9_canon_T {psi b p A} _ _.
Arguments hs9_canon_Bool {psi b} _ _.

Lemma hs9_lc_abs : forall p A c, lc_tm (a_Abs p A c) -> lc_tm A.
Proof. intros p A c H. inversion H; assumption. Qed.

Arguments hs9_lc_abs {p A c} _.

Ltac hs9_lc := first [ eapply s6_Typing_lc; eassumption | idtac "lc fail"; fail ].

Lemma hs9_progress_aux : forall W psi a A, Typing W psi a A -> W = nil ->
  Value a \/ exists b, Red a b.
Proof.
  intros W psi a A H. induction H; intro EW; subst; try (left; reflexivity).
  - (* T_Var *) inversion H1.
  - (* T_App *)
    destruct (IHTyping1 eq_refl) as [Hv | [b' Hb]].
    + right. destruct (hs9_canon_Pi H Hv) as (A1 & c & E). subst b.
      exists (open_tm_wrt_tm c a). apply (R_AppAbs psi0 A1 c a).
      * exact (hs9_lc_abs (s6_Typing_lc H)).
      * exact (s6_Typing_lc H).
      * exact (s6_Typing_lc H0).
    + right. exists (a_App b' psi0 a). apply R_App; [exact (s6_Typing_lc H0) | exact Hb].
  - (* T_Conv *)
    apply IHTyping1. reflexivity.
  - (* T_Transp *)
    right.
    destruct (IHTyping1 eq_refl) as [Hv | [t' Ht]];
    [ pose proof (hs9_canon_CEq H1 Hv) as E; subst a;
      eexists; apply R_TranspRefl; hs9_lc
    | eexists; apply R_Transp; [ hs9_lc | exact Ht ] ].
  - (* T_Unbox *)
    right.
    destruct (IHTyping eq_refl) as [Hv | [a' Ha]].
    + destruct (hs9_canon_T H Hv) as (c & E). subst a.
      exists c. apply R_UnboxBox.
      pose proof (s6_Typing_lc H) as Hlc. inversion Hlc; assumption.
    + exists (a_Unbox psi0 a'). apply R_Unbox. exact Ha.
  - (* T_Proj1 *)
    right.
    destruct (IHTyping eq_refl) as [Hv | [a' Ha]].
    + destruct (hs9_canon_SSigma H Hv) as (c & b2 & E). subst a.
      exists c. pose proof (s6_Typing_lc H) as Hlc. inversion Hlc.
      apply R_Proj1Beta; assumption.
    + exists (a_Proj1 psi0 a'). apply R_Proj1Cong. exact Ha.
  - (* T_Proj2 *)
    right.
    destruct (IHTyping1 eq_refl) as [Hv | [t' Ht]];
    [ destruct (hs9_canon_SSigma H Hv) as (c & b2 & E); subst a;
      pose proof (s6_Typing_lc H) as Hlc; inversion Hlc;
      eexists; apply R_Proj2Beta; assumption
    | eexists; apply R_Proj2Cong; exact Ht ].
  - (* T_If *)
    right.
    destruct (IHTyping1 eq_refl) as [Hv | [t' Ht]];
    [ destruct (hs9_canon_Bool H Hv) as [E | E]; subst a;
      [ eexists; apply R_IfTrue; hs9_lc | eexists; apply R_IfFalse; hs9_lc ]
    | eexists; apply R_If; [ hs9_lc | hs9_lc | exact Ht ] ].
Qed.

Arguments hs9_progress_aux {W psi a A} _ _.

Theorem progress : forall ψ a A,
  Typing nil ψ a A ->
  Value a \/ exists b, Red a b.
Proof.
  intros psi a A H. exact (hs9_progress_aux H eq_refl).
Qed.

