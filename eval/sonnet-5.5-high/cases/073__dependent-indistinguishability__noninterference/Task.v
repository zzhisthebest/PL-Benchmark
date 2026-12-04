From Qual Require Import Qualitative_ott.

Set Implicit Arguments.

Unset Strict Implicit.

Unset Printing Implicit Defensive.

Local Open Scope order_scope.

From Metalib Require Import Metatheory.
From mathcomp Require Import ssreflect ssrbool.
From Stdlib Require Import Lia.
Local Close Scope bool_scope.

(* ======== Defs ======== *)

Fixpoint fv_tm (a : tm) : vars :=
  match a with
  | a_TyUnit => {}
  | a_TmUnit => {}
  | a_Pi _ A B => fv_tm A \u fv_tm B
  | a_Abs _ A a => fv_tm A \u fv_tm a
  | a_App a _ b => fv_tm a \u fv_tm b
  | a_Type _ => {}
  | a_Var_b _ => {}
  | a_Var_f x => {{x}}
  | a_CEq _ a b _ A => fv_tm a \u fv_tm b \u fv_tm A
  | a_Refl => {}
  | a_Transp a b => fv_tm a \u fv_tm b
  | a_T _ A => fv_tm A
  | a_Box _ a => fv_tm a
  | a_Unbox _ a => fv_tm a
  | a_SSigma _ A B => fv_tm A \u fv_tm B
  | a_SPair a _ b => fv_tm a \u fv_tm b
  | a_Proj1 _ a => fv_tm a
  | a_Proj2 _ a => fv_tm a
  | a_Bool => {}
  | a_True => {}
  | a_False => {}
  | a_If a b0 b1 => fv_tm a \u fv_tm b0 \u fv_tm b1
  end.

Fixpoint subst_tm (s : tm) (x : tmvar) (t : tm) : tm :=
  match t with
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_Pi p A B => a_Pi p (subst_tm s x A) (subst_tm s x B)
  | a_Abs p A a => a_Abs p (subst_tm s x A) (subst_tm s x a)
  | a_App a p b => a_App (subst_tm s x a) p (subst_tm s x b)
  | a_Type k => a_Type k
  | a_Var_b n => a_Var_b n
  | a_Var_f y => if y == x then s else a_Var_f y
  | a_CEq p a b q A => a_CEq p (subst_tm s x a) (subst_tm s x b) q (subst_tm s x A)
  | a_Refl => a_Refl
  | a_Transp a b => a_Transp (subst_tm s x a) (subst_tm s x b)
  | a_T p A => a_T p (subst_tm s x A)
  | a_Box p a => a_Box p (subst_tm s x a)
  | a_Unbox p a => a_Unbox p (subst_tm s x a)
  | a_SSigma p A B => a_SSigma p (subst_tm s x A) (subst_tm s x B)
  | a_SPair a p b => a_SPair (subst_tm s x a) p (subst_tm s x b)
  | a_Proj1 p a => a_Proj1 p (subst_tm s x a)
  | a_Proj2 p a => a_Proj2 p (subst_tm s x a)
  | a_Bool => a_Bool
  | a_True => a_True
  | a_False => a_False
  | a_If a b0 b1 => a_If (subst_tm s x a) (subst_tm s x b0) (subst_tm s x b1)
  end.

(* ---------- graded well-formedness (diagonal of GDefEq) ---------- *)
Inductive GOk : econtext -> grade -> tm -> Prop :=
 | GO_Var : forall P psi x psi0, uniq P -> psi0 <= psi -> binds x psi0 P ->
     GOk P psi (a_Var_f x)
 | GO_Type : forall P psi s, uniq P -> GOk P psi (a_Type s)
 | GO_App : forall P psi b psi0 a, GOk P psi b -> COk P psi psi0 a ->
     GOk P psi (a_App b psi0 a)
 | GO_Abs : forall L P psi psi0 A b, lc_tm A ->
     (forall x, x \notin L -> GOk ((x ~ psi0) ++ P) psi (open_tm_wrt_tm b (a_Var_f x))) ->
     GOk P psi (a_Abs psi0 A b)
 | GO_Pi : forall L P psi psi0 A B, GOk P psi A ->
     (forall x, x \notin L -> GOk ((x ~ psi0) ++ P) psi (open_tm_wrt_tm B (a_Var_f x))) ->
     GOk P psi (a_Pi psi0 A B)
 | GO_Refl : forall P psi, uniq P -> GOk P psi a_Refl
 | GO_Transp : forall P psi a b, GOk P psi a -> GOk P psi b -> GOk P psi (a_Transp a b)
 | GO_CEq : forall P psi psi0 a b psi1 A, lc_tm A -> GOk P psi a -> GOk P psi b ->
     psi0 <= psi -> GOk P psi (a_CEq psi0 a b psi1 A)
 | GO_T : forall P psi psi0 A, GOk P psi A -> GOk P psi (a_T psi0 A)
 | GO_Box : forall P psi psi0 a, COk P psi psi0 a -> GOk P psi (a_Box psi0 a)
 | GO_Unbox : forall P psi psi0 a, GOk P psi a -> psi0 <= psi -> GOk P psi (a_Unbox psi0 a)
 | GO_Proj1 : forall P psi psi0 a, GOk P psi a -> psi0 <= psi -> GOk P psi (a_Proj1 psi0 a)
 | GO_Proj2 : forall P psi psi0 a, GOk P psi a -> GOk P psi (a_Proj2 psi0 a)
 | GO_SPair : forall P psi a psi0 b, COk P psi psi0 a -> GOk P psi b ->
     GOk P psi (a_SPair a psi0 b)
 | GO_SSigma : forall L P psi psi0 A B, GOk P psi A ->
     (forall x, x \notin L -> GOk ((x ~ psi0) ++ P) psi (open_tm_wrt_tm B (a_Var_f x))) ->
     GOk P psi (a_SSigma psi0 A B)
 | GO_TyUnit : forall P psi, uniq P -> GOk P psi a_TyUnit
 | GO_TmUnit : forall P psi, uniq P -> GOk P psi a_TmUnit
 | GO_Bool : forall P psi, uniq P -> GOk P psi a_Bool
 | GO_True : forall P psi, uniq P -> GOk P psi a_True
 | GO_False : forall P psi, uniq P -> GOk P psi a_False
 | GO_If : forall P psi a b0 b1, GOk P psi a -> GOk P psi b0 -> GOk P psi b1 ->
     GOk P psi (a_If a b0 b1)
with COk : econtext -> grade -> grade -> tm -> Prop :=
 | CO_Leq : forall P psi psi0 a, psi0 <= psi -> GOk P psi a -> COk P psi psi0 a
 | CO_NLeq : forall P psi psi0 a, lc_tm a -> ~ (psi0 <= psi) -> uniq P -> COk P psi psi0 a.

(* ---------- parallel reduction (untyped, cofinite) ---------- *)
Inductive Par : tm -> tm -> Prop :=
 | Par_TyUnit : Par a_TyUnit a_TyUnit
 | Par_TmUnit : Par a_TmUnit a_TmUnit
 | Par_Type : forall s, Par (a_Type s) (a_Type s)
 | Par_Var : forall x, Par (a_Var_f x) (a_Var_f x)
 | Par_Refl : Par a_Refl a_Refl
 | Par_Bool : Par a_Bool a_Bool
 | Par_True : Par a_True a_True
 | Par_False : Par a_False a_False
 | Par_Pi : forall L p A A' B B', Par A A' ->
     (forall x, x \notin L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     Par (a_Pi p A B) (a_Pi p A' B')
 | Par_Abs : forall L p A A' a a', Par A A' ->
     (forall x, x \notin L -> Par (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x))) ->
     Par (a_Abs p A a) (a_Abs p A' a')
 | Par_App : forall a a' p b b', Par a a' -> Par b b' -> Par (a_App a p b) (a_App a' p b')
 | Par_AppAbs : forall L p A a a' b b', lc_tm A ->
     (forall x, x \notin L -> Par (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x))) ->
     Par b b' -> Par (a_App (a_Abs p A a) p b) (open_tm_wrt_tm a' b')
 | Par_CEq : forall p a a' b b' q A A', Par a a' -> Par b b' -> Par A A' ->
     Par (a_CEq p a b q A) (a_CEq p a' b' q A')
 | Par_Transp : forall a a' b b', Par a a' -> Par b b' -> Par (a_Transp a b) (a_Transp a' b')
 | Par_TranspRefl : forall a a', Par a a' -> Par (a_Transp a_Refl a) a'
 | Par_T : forall p A A', Par A A' -> Par (a_T p A) (a_T p A')
 | Par_Box : forall p a a', Par a a' -> Par (a_Box p a) (a_Box p a')
 | Par_Unbox : forall p a a', Par a a' -> Par (a_Unbox p a) (a_Unbox p a')
 | Par_UnboxBox : forall p a a', Par a a' -> Par (a_Unbox p (a_Box p a)) a'
 | Par_SSigma : forall L p A A' B B', Par A A' ->
     (forall x, x \notin L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     Par (a_SSigma p A B) (a_SSigma p A' B')
 | Par_SPair : forall a a' p b b', Par a a' -> Par b b' -> Par (a_SPair a p b) (a_SPair a' p b')
 | Par_Proj1 : forall p a a', Par a a' -> Par (a_Proj1 p a) (a_Proj1 p a')
 | Par_Proj2 : forall p a a', Par a a' -> Par (a_Proj2 p a) (a_Proj2 p a')
 | Par_Proj1Beta : forall p a a' b, Par a a' -> lc_tm b -> Par (a_Proj1 p (a_SPair a p b)) a'
 | Par_Proj2Beta : forall p a b b', lc_tm a -> Par b b' -> Par (a_Proj2 p (a_SPair a p b)) b'
 | Par_If : forall a a' b0 b0' b1 b1', Par a a' -> Par b0 b0' -> Par b1 b1' ->
     Par (a_If a b0 b1) (a_If a' b0' b1')
 | Par_IfTrue : forall b0 b0' b1, Par b0 b0' -> lc_tm b1 -> Par (a_If a_True b0 b1) b0'
 | Par_IfFalse : forall b0 b1 b1', lc_tm b0 -> Par b1 b1' -> Par (a_If a_False b0 b1) b1'.

Inductive ParStar : tm -> tm -> Prop :=
 | PS_Refl : forall a, lc_tm a -> ParStar a a
 | PS_Step : forall a b c, Par a b -> ParStar b c -> ParStar a c.

(* ---------- erasure ---------- *)
Definition dummy : tm := a_TmUnit.

Fixpoint erase (psi : grade) (t : tm) : tm :=
  match t with
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_Pi p A B => a_Pi p (erase psi A) (erase psi B)
  | a_Abs p A a => a_Abs p dummy (erase psi a)
  | a_App a p b => a_App (erase psi a) p (if p <= psi then erase psi b else dummy)
  | a_Type k => a_Type k
  | a_Var_b n => a_Var_b n
  | a_Var_f x => a_Var_f x
  | a_CEq p a b q A => a_CEq p (erase psi a) (erase psi b) q dummy
  | a_Refl => a_Refl
  | a_Transp a b => a_Transp (erase psi a) (erase psi b)
  | a_T p A => a_T p (erase psi A)
  | a_Box p a => a_Box p (if p <= psi then erase psi a else dummy)
  | a_Unbox p a => a_Unbox p (erase psi a)
  | a_SSigma p A B => a_SSigma p (erase psi A) (erase psi B)
  | a_SPair a p b => a_SPair (if p <= psi then erase psi a else dummy) p (erase psi b)
  | a_Proj1 p a => a_Proj1 p (erase psi a)
  | a_Proj2 p a => a_Proj2 p (erase psi a)
  | a_Bool => a_Bool
  | a_True => a_True
  | a_False => a_False
  | a_If a b0 b1 => a_If (erase psi a) (erase psi b0) (erase psi b1)
  end.

(* ======== Defs2 ======== *)

Definition subst_ctx (s : tm) (x : tmvar) (G : context) : context :=
  EnvImpl.map (fun '(psi, T) => (psi, subst_tm s x T)) G.

(* chains of GDefEq steps, every step at a grade >= g *)
Inductive DefEqGe (g : grade) : econtext -> tm -> tm -> Prop :=
 | DGe_One : forall P psi a b, g <= psi -> GDefEq P psi a b -> DefEqGe g P a b
 | DGe_Trans : forall P a b b0, DefEqGe g P a b0 -> DefEqGe g P b0 b -> DefEqGe g P a b.

(* constructor tag of the value forms (0 = not a value form) *)
Definition shape (t : tm) : nat :=
  match t with
  | a_TyUnit => 1
  | a_TmUnit => 2
  | a_Pi _ _ _ => 3
  | a_Abs _ _ _ => 4
  | a_Type _ => 5
  | a_CEq _ _ _ _ _ => 6
  | a_Refl => 7
  | a_T _ _ => 8
  | a_Box _ _ => 9
  | a_SSigma _ _ _ => 10
  | a_SPair _ _ _ => 11
  | a_Bool => 12
  | a_True => 13
  | a_False => 14
  | _ => 0
  end.

(* ======== M_A ======== *)


(* ---- A_: closedness predicate (all bound indices < k) ---- *)
Fixpoint A_cl (k : nat) (t : tm) : Prop :=
  match t with
  | a_TyUnit => True
  | a_TmUnit => True
  | a_Pi _ A B => A_cl k A /\ A_cl (S k) B
  | a_Abs _ A a => A_cl k A /\ A_cl (S k) a
  | a_App a _ b => A_cl k a /\ A_cl k b
  | a_Type _ => True
  | a_Var_b n => lt n k
  | a_Var_f _ => True
  | a_CEq _ a b _ A => A_cl k a /\ A_cl k b /\ A_cl k A
  | a_Refl => True
  | a_Transp a b => A_cl k a /\ A_cl k b
  | a_T _ A => A_cl k A
  | a_Box _ a => A_cl k a
  | a_Unbox _ a => A_cl k a
  | a_SSigma _ A B => A_cl k A /\ A_cl (S k) B
  | a_SPair a _ b => A_cl k a /\ A_cl k b
  | a_Proj1 _ a => A_cl k a
  | a_Proj2 _ a => A_cl k a
  | a_Bool => True
  | a_True => True
  | a_False => True
  | a_If a b0 b1 => A_cl k a /\ A_cl k b0 /\ A_cl k b1
  end.

Fixpoint A_size (t : tm) : nat :=
  match t with
  | a_Pi _ A B => S (A_size A + A_size B)
  | a_Abs _ A a => S (A_size A + A_size a)
  | a_App a _ b => S (A_size a + A_size b)
  | a_CEq _ a b _ A => S (A_size a + A_size b + A_size A)
  | a_Transp a b => S (A_size a + A_size b)
  | a_T _ A => S (A_size A)
  | a_Box _ a => S (A_size a)
  | a_Unbox _ a => S (A_size a)
  | a_SSigma _ A B => S (A_size A + A_size B)
  | a_SPair a _ b => S (A_size a + A_size b)
  | a_Proj1 _ a => S (A_size a)
  | a_Proj2 _ a => S (A_size a)
  | a_If a b0 b1 => S (A_size a + A_size b0 + A_size b1)
  | _ => 1
  end.

Fixpoint A_close_rec (k : nat) (x : atom) (t : tm) : tm :=
  match t with
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_Pi p A B => a_Pi p (A_close_rec k x A) (A_close_rec (S k) x B)
  | a_Abs p A a => a_Abs p (A_close_rec k x A) (A_close_rec (S k) x a)
  | a_App a p b => a_App (A_close_rec k x a) p (A_close_rec k x b)
  | a_Type s => a_Type s
  | a_Var_b n => a_Var_b n
  | a_Var_f y => if y == x then a_Var_b k else a_Var_f y
  | a_CEq p a b q A => a_CEq p (A_close_rec k x a) (A_close_rec k x b) q (A_close_rec k x A)
  | a_Refl => a_Refl
  | a_Transp a b => a_Transp (A_close_rec k x a) (A_close_rec k x b)
  | a_T p A => a_T p (A_close_rec k x A)
  | a_Box p a => a_Box p (A_close_rec k x a)
  | a_Unbox p a => a_Unbox p (A_close_rec k x a)
  | a_SSigma p A B => a_SSigma p (A_close_rec k x A) (A_close_rec (S k) x B)
  | a_SPair a p b => a_SPair (A_close_rec k x a) p (A_close_rec k x b)
  | a_Proj1 p a => a_Proj1 p (A_close_rec k x a)
  | a_Proj2 p a => a_Proj2 p (A_close_rec k x a)
  | a_Bool => a_Bool
  | a_True => a_True
  | a_False => a_False
  | a_If a b0 b1 => a_If (A_close_rec k x a) (A_close_rec k x b0) (A_close_rec k x b1)
  end.

(* generic tactics *)
Ltac A_dest :=
  repeat match goal with
         | H : _ /\ _ |- _ => destruct H
         | H : True |- _ => clear H
         end.

Ltac A_vb :=
  match goal with
  | |- context [lt_eq_lt_dec ?n ?k] =>
      destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl in *; try lia
  end.

(* generalise hypotheses mentioning the match on a variable index *)
Ltac A_rev :=
  repeat match goal with
         | H : context [lt_eq_lt_dec _ _] |- _ => revert H
         end.

(* induction on a term with k generalised; each case tries to close with
   automation *)
Ltac A_ind t :=
  induction t; intros; simpl in *; A_dest;
  try (A_rev; A_vb; intros; simpl in *; try lia);
  try lia;
  repeat split; eauto.

Lemma A_cl_mono : forall t k m, A_cl k t -> le k m -> A_cl m t.
Proof.
  induction t; intros k m H Hle; simpl in *; A_dest; repeat split;
    first [ lia | eauto using le_n_S ].

Qed.

Lemma A_cl_S : forall t k, A_cl k t -> A_cl (S k) t.
Proof. intros; eapply A_cl_mono; eauto. Qed.

Lemma A_open_id : forall t k u, A_cl k t -> open_tm_wrt_tm_rec k u t = t.
Proof.
  induction t; intros k u H; simpl in *; A_dest;
    try (f_equal; eauto; fail).
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; [reflexivity|lia|lia].
Qed.

Lemma A_cl_open : forall t k u, A_cl (S k) t -> A_cl k u -> A_cl k (open_tm_wrt_tm_rec k u t).
Proof.
  induction t; intros k u H Hu; simpl in *; A_dest; repeat split;
    eauto using A_cl_S.
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; lia || exact Hu.
Qed.

Lemma A_cl_open_inv : forall t k z, A_cl k (open_tm_wrt_tm_rec k (a_Var_f z) t) -> A_cl (S k) t.
Proof.
  induction t; intros k z H; simpl in *; A_dest; repeat split; eauto.
  revert H; destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; lia.
Qed.

Lemma A_size_open : forall t k z, A_size (open_tm_wrt_tm_rec k (a_Var_f z) t) = A_size t.
Proof.
  induction t; intros k z; simpl; try (rewrite ?IHt1 ?IHt2 ?IHt3 ?IHt; reflexivity).
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; reflexivity.
Qed.

Lemma A_cl_body : forall B,
  (forall x, A_cl 0 (open_tm_wrt_tm B (a_Var_f x))) -> A_cl 1 B.
Proof.
  intros B H. exact (A_cl_open_inv (H (proj1_sig (atom_fresh empty)))).
Qed.

Lemma A_lc_cl : forall t, lc_tm t -> A_cl 0 t.
Proof.
  intros t H; induction H; simpl; repeat split; auto using A_cl_body.
Qed.

Lemma A_cl_lc : forall n t, le (A_size t) n -> A_cl 0 t -> lc_tm t.
Proof.
  induction n; intros t Hs H.
  - destruct t; simpl in Hs; lia.
  - destruct t; simpl in *; A_dest; try lia; try (constructor; eauto; fail).
    all: try (constructor; [eapply IHn; [lia|assumption] |
                intro x; eapply IHn; [rewrite A_size_open; lia|];
                apply A_cl_open; [assumption|exact I]]).
    all: constructor; (eapply IHn; [lia|assumption]).
Qed.

Lemma A_lc_iff : forall t, lc_tm t <-> A_cl 0 t.
Proof. intro t; split; [apply A_lc_cl | intro H; eapply A_cl_lc; [apply le_n | exact H]]. Qed.

(* ===================== the lemmas of Stub_A ===================== *)

Lemma lc_open_rec_id : forall t, lc_tm t -> forall k u, open_tm_wrt_tm_rec k u t = t.
Proof.
  intros t H k u. apply A_open_id. eapply A_cl_mono; [apply A_lc_cl; exact H | lia].
Qed.

Ltac A_ih :=
  match goal with
  | IH : forall _ _, _ |- _ => apply IH; fsetdec
  end.

Lemma A_subst_fresh : forall t x s, x \notin fv_tm t -> subst_tm s x t = t.
Proof.
  induction t; intros z s0 H; simpl in *; try reflexivity;
    try (destruct (x == z); [fsetdec | reflexivity]);
    f_equal; try A_ih.
Qed.

Lemma subst_tm_fresh : forall t x s, x \notin fv_tm t -> subst_tm s x t = t.
Proof. exact A_subst_fresh. Qed.

Lemma A_subst_open_rec : forall t k u s x, A_cl 0 s ->
  subst_tm s x (open_tm_wrt_tm_rec k u t) =
  open_tm_wrt_tm_rec k (subst_tm s x u) (subst_tm s x t).
Proof.
  induction t; intros k u s0 z Hs; simpl; try reflexivity;
    try (f_equal; eauto; fail).
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; reflexivity.
  - destruct (x == z); simpl; [|reflexivity].
    symmetry. apply A_open_id. eapply A_cl_mono; [exact Hs | lia].
Qed.

Lemma subst_tm_open : forall t u s x, lc_tm s ->
  subst_tm s x (open_tm_wrt_tm t u) = open_tm_wrt_tm (subst_tm s x t) (subst_tm s x u).
Proof. intros; apply A_subst_open_rec; apply A_lc_cl; assumption. Qed.

Lemma subst_tm_open_var : forall t y s x, y <> x -> lc_tm s ->
  subst_tm s x (open_tm_wrt_tm t (a_Var_f y)) = open_tm_wrt_tm (subst_tm s x t) (a_Var_f y).
Proof.
  intros t y s0 z Hne Hs. rewrite subst_tm_open; [|assumption].
  simpl. destruct (y == z); [congruence | reflexivity].
Qed.

Lemma A_atom_dec : forall x y : tmvar, x = y \/ x <> y.
Proof. intros; destruct (x == y); auto. Qed.
Lemma A_if_eq : forall (z w : tmvar) (a b : tm), z = w -> (if z == w then a else b) = a.
Proof. intros. destruct (z == w); [reflexivity | congruence]. Qed.
Lemma A_if_ne : forall (z w : tmvar) (a b : tm), z <> w -> (if z == w then a else b) = b.
Proof. intros. destruct (z == w); [congruence | reflexivity]. Qed.

Lemma A_sv_eq : forall (s : tm) (x y : tmvar), x = y -> subst_tm s y (a_Var_f x) = s.
Proof. intros. simpl. destruct (x == y); [reflexivity | congruence]. Qed.
Lemma A_sv_ne : forall (s : tm) (x y : tmvar), x <> y -> subst_tm s y (a_Var_f x) = a_Var_f x.
Proof. intros. simpl. destruct (x == y); [congruence | reflexivity]. Qed.

Lemma A_eq_refl : forall (z : atom) (a b : tm), (if z == z then a else b) = a.
Proof. intros. destruct (z == z); [reflexivity | congruence]. Qed.

Lemma A_subst_intro_rec : forall t k u x, x \notin fv_tm t ->
  open_tm_wrt_tm_rec k u t = subst_tm u x (open_tm_wrt_tm_rec k (a_Var_f x) t).
Proof.
  induction t; intros k u z H; simpl in *; try reflexivity;
    try (destruct (x == z); [fsetdec | reflexivity]);
    try (f_equal; try A_ih; fail).
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; try reflexivity.
  rewrite A_eq_refl. reflexivity.
Qed.

Lemma subst_tm_intro : forall t u x, x \notin fv_tm t ->
  open_tm_wrt_tm t u = subst_tm u x (open_tm_wrt_tm t (a_Var_f x)).
Proof. intros; apply A_subst_intro_rec; assumption. Qed.

Lemma A_cl_subst : forall t k s x, A_cl k t -> A_cl k s -> A_cl k (subst_tm s x t).
Proof.
  induction t; intros k s0 z H Hs; simpl in *; A_dest; repeat split;
    eauto using A_cl_S.
  destruct (x == z); [exact Hs | exact I].
Qed.

Lemma lc_subst_tm : forall t s x, lc_tm t -> lc_tm s -> lc_tm (subst_tm s x t).
Proof.
  intros t s0 z Ht Hs. apply A_lc_iff. apply A_cl_subst; apply A_lc_iff; assumption.
Qed.

Lemma lc_body_cofinite : forall t L,
  (forall x, x \notin L -> lc_tm (open_tm_wrt_tm t (a_Var_f x))) ->
  forall x, lc_tm (open_tm_wrt_tm t (a_Var_f x)).
Proof.
  intros t L H x.
  destruct (atom_fresh L) as [y Hy].
  apply A_lc_iff. apply A_cl_open; [|exact I].
  apply A_cl_open_inv with (z := y). apply A_lc_iff. apply H. exact Hy.
Qed.

Lemma lc_open_tm : forall t u,
  (forall x, lc_tm (open_tm_wrt_tm t (a_Var_f x))) -> lc_tm u -> lc_tm (open_tm_wrt_tm t u).
Proof.
  intros t u H Hu. apply A_lc_iff. apply A_cl_open; [|apply A_lc_iff; exact Hu].
  apply A_cl_open_inv with (z := proj1_sig (atom_fresh empty)). apply A_lc_iff. apply H.
Qed.

Lemma A_fv_open_upper : forall t k u, fv_tm (open_tm_wrt_tm_rec k u t) [<=] fv_tm t \u fv_tm u.
Proof.
  induction t; intros k u; simpl; try fsetdec;
    try (destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; fsetdec);
    repeat match goal with
           | IH : forall k u, _ |- _ =>
               let H1 := fresh in let H2 := fresh in
               pose proof (IH k u) as H1; pose proof (IH (S k) u) as H2; clear IH
           | IH : forall k, _ |- _ => idtac
           end; fsetdec.
Qed.

Lemma fv_open_upper : forall t u, fv_tm (open_tm_wrt_tm t u) [<=] fv_tm t \u fv_tm u.
Proof. intros; apply A_fv_open_upper. Qed.

Lemma A_fv_open_lower : forall t k u, fv_tm t [<=] fv_tm (open_tm_wrt_tm_rec k u t).
Proof.
  induction t; intros k u; simpl; try fsetdec;
    try (destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; fsetdec);
    repeat match goal with
           | IH : forall k u, _ |- _ =>
               let H1 := fresh in let H2 := fresh in
               pose proof (IH k u) as H1; pose proof (IH (S k) u) as H2; clear IH
           end; fsetdec.
Qed.

Lemma fv_open_lower : forall t u, fv_tm t [<=] fv_tm (open_tm_wrt_tm t u).
Proof. intros; apply A_fv_open_lower. Qed.

Lemma fv_subst_upper : forall t s x, fv_tm (subst_tm s x t) [<=] fv_tm s \u remove x (fv_tm t).
Proof.
  induction t; intros s0 z; simpl; try fsetdec;
    try (destruct (x == z); simpl; fsetdec);
    repeat match goal with
           | IH : forall s x, _ |- _ =>
               let H1 := fresh in
               pose proof (IH s0 z) as H1; clear IH
           end; fsetdec.
Qed.

Lemma subst_tm_var_self : forall t x, subst_tm (a_Var_f x) x t = t.
Proof.
  induction t; intros z; simpl; try reflexivity;
    try (destruct (x == z); [subst; reflexivity | reflexivity]);
    f_equal; auto.
Qed.

Lemma A_close_open : forall t k x, A_cl k t ->
  open_tm_wrt_tm_rec k (a_Var_f x) (A_close_rec k x t) = t.
Proof.
  induction t; intros k z H; simpl in *; A_dest; try reflexivity;
    try (f_equal; eauto; fail).
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; [reflexivity|lia|lia].
  - destruct (x == z); simpl.
    + subst. destruct (lt_eq_lt_dec k k) as [[?|?]|?]; [lia|reflexivity|lia].
    + reflexivity.
Qed.

Lemma A_close_fv : forall t k x, x \notin fv_tm (A_close_rec k x t).
Proof.
  induction t; intros k z; simpl; try fsetdec;
    try (destruct (x == z); simpl; fsetdec);
    repeat match goal with
           | IH : forall k x, _ |- _ =>
               let H1 := fresh in let H2 := fresh in
               pose proof (IH k z) as H1; pose proof (IH (S k) z) as H2; clear IH
           end; fsetdec.
Qed.

Lemma A_cl_close : forall t k x, A_cl k t -> A_cl (S k) (A_close_rec k x t).
Proof.
  induction t; intros k z H; simpl in *; A_dest; repeat split;
    eauto using A_cl_S.
  destruct (x == z); simpl; [lia | exact I].
Qed.

Lemma close_exists : forall x t, lc_tm t ->
  exists b, x \notin fv_tm b /\ open_tm_wrt_tm b (a_Var_f x) = t /\
            (forall y, lc_tm (open_tm_wrt_tm b (a_Var_f y))).
Proof.
  intros z t Ht. exists (A_close_rec 0 z t). split; [apply A_close_fv|]. split.
  - apply A_close_open. apply A_lc_cl; exact Ht.
  - intro y. apply A_lc_iff. apply A_cl_open; [|exact I].
    apply A_cl_close. apply A_lc_cl; exact Ht.
Qed.

Lemma subst_tm_subst_tm : forall t s u x y, lc_tm s -> y \notin fv_tm s -> y <> x ->
  subst_tm s x (subst_tm u y t) = subst_tm (subst_tm s x u) y (subst_tm s x t).
Proof.
  induction t; intros s0 u z w Hs Hy Hne;
    try (simpl; reflexivity); try (simpl; f_equal; eauto; fail).
  destruct (A_atom_dec x w) as [e|n]; destruct (A_atom_dec x z) as [e0|n0].
  - congruence.
  - rewrite (A_sv_eq _ e). rewrite (A_sv_ne _ n0). rewrite (A_sv_eq _ e). reflexivity.
  - rewrite (A_sv_ne _ n). rewrite (A_sv_eq _ e0). symmetry. apply A_subst_fresh. exact Hy.
  - rewrite (A_sv_ne _ n). rewrite (A_sv_ne _ n0). rewrite (A_sv_ne _ n). reflexivity.
Qed.

Lemma lc_Abs_inv : forall p A b, lc_tm (a_Abs p A b) ->
  lc_tm A /\ forall x, lc_tm (open_tm_wrt_tm b (a_Var_f x)).
Proof. intros p A b H. inversion H; subst. split; assumption. Qed.

(* ======== M_D1 ======== *)

Lemma D1_body : forall a a' L,
  (forall x, x \notin L -> lc_tm (open_tm_wrt_tm a (a_Var_f x)) /\ lc_tm (open_tm_wrt_tm a' (a_Var_f x))) ->
  (forall x, lc_tm (open_tm_wrt_tm a (a_Var_f x))) /\ (forall x, lc_tm (open_tm_wrt_tm a' (a_Var_f x))).
Proof.
  intros a a' L H. split.
  - eapply lc_body_cofinite. intros x Hx. exact (proj1 (H x Hx)).
  - eapply lc_body_cofinite. intros x Hx. exact (proj2 (H x Hx)).
Qed.

Lemma Par_lc : forall a b, Par a b -> lc_tm a /\ lc_tm b.
Proof.
  intros a b H. induction H;
    repeat match goal with
    | H : _ /\ _ |- _ => destruct H
    end;
    try (split; constructor; assumption; fail).
  - destruct (D1_body H1) as [B1 B2]. split; constructor; auto.
  - destruct (D1_body H1) as [B1 B2]. split; constructor; auto.
  - destruct (D1_body H1) as [B1 B2]. split.
    + constructor; [constructor|]; auto.
    + apply lc_open_tm; auto.
  - split; [|assumption]. constructor; [constructor|]; auto.
  - split; [|assumption]. constructor; constructor; auto.
  - destruct (D1_body H1) as [B1 B2]. split; constructor; auto.
  - split; [|assumption]. constructor; constructor; auto.
  - split; [|assumption]. constructor; constructor; auto.
  - split; [|assumption]. constructor; [constructor|auto|auto].
  - split; [|assumption]. constructor; [constructor|auto|auto].
Qed.

Lemma Par_refl : forall a, lc_tm a -> Par a a.
Proof.
  intros a H. induction H; try constructor; auto.
  - apply (Par_Pi (L := empty)); auto.
  - apply (Par_Abs (L := empty)); auto.
  - apply (Par_SSigma (L := empty)); auto.
Qed.

Lemma Par_subst : forall a a' s s' x, Par a a' -> Par s s' ->
  Par (subst_tm s x a) (subst_tm s' x a').
Proof.
  intros a a' s s' x H Hs.
  destruct (Par_lc Hs) as [Ls Ls'].
  induction H; simpl; try (constructor; auto; fail).
  - destruct (x0 == x); [exact Hs | constructor].
  - apply (Par_Pi (L := L \u {{x}})); auto.
    intros y Hy; assert (y <> x) by fsetdec; rewrite <- !subst_tm_open_var; auto; apply H1; fsetdec.
  - apply (Par_Abs (L := L \u {{x}})); auto.
    intros y Hy; assert (y <> x) by fsetdec; rewrite <- !subst_tm_open_var; auto; apply H1; fsetdec.
  - rewrite subst_tm_open; auto.
    apply (Par_AppAbs (L := L \u {{x}})); auto using lc_subst_tm.
    intros y Hy; assert (y <> x) by fsetdec; rewrite <- !subst_tm_open_var; auto; apply H1; fsetdec.
  - apply (Par_SSigma (L := L \u {{x}})); auto.
    intros y Hy; assert (y <> x) by fsetdec; rewrite <- !subst_tm_open_var; auto; apply H1; fsetdec.
  - constructor; auto using lc_subst_tm.
  - constructor; auto using lc_subst_tm.
  - constructor; auto using lc_subst_tm.
  - constructor; auto using lc_subst_tm.
Qed.

Lemma Par_open : forall L a a' b b',
  (forall x, x \notin L -> Par (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x))) ->
  Par b b' -> Par (open_tm_wrt_tm a b) (open_tm_wrt_tm a' b').
Proof.
  intros L a a' b b' H Hb.
  pick fresh x for (L \u fv_tm a \u fv_tm a').
  rewrite (subst_tm_intro (t := a) b (x := x)); [|solve_notin].
  rewrite (subst_tm_intro (t := a') b' (x := x)); [|solve_notin].
  apply Par_subst; auto.
Qed.

Lemma Red_Par : forall a b, Red a b -> Par a b.
Proof.
  intros a b H. induction H.
  - apply Par_App; [assumption | apply Par_refl; assumption].
  - destruct (lc_Abs_inv H0) as [? Hb].
    apply (Par_AppAbs (L := empty)); auto.
    + intros x _. apply Par_refl; auto.
    + apply Par_refl; auto.
  - apply Par_Transp; [assumption | apply Par_refl; assumption].
  - apply Par_TranspRefl. apply Par_refl; auto.
  - apply Par_Unbox; auto.
  - apply Par_UnboxBox. apply Par_refl; auto.
  - apply Par_Proj1; auto.
  - apply Par_Proj2; auto.
  - apply Par_Proj1Beta; [apply Par_refl; auto | auto].
  - apply Par_Proj2Beta; [auto | apply Par_refl; auto].
  - apply Par_If; [assumption | apply Par_refl; assumption | apply Par_refl; assumption].
  - apply Par_IfTrue; [apply Par_refl; auto | auto].
  - apply Par_IfFalse; [auto | apply Par_refl; auto].
Qed.


Lemma ParStar_lc : forall a b, ParStar a b -> lc_tm a /\ lc_tm b.
Proof.
  intros a b H. induction H.
  - auto.
  - split; [exact (proj1 (Par_lc H)) | exact (proj2 IHParStar)].
Qed.

Lemma Par_ParStar : forall a b, Par a b -> ParStar a b.
Proof.
  intros a b H. apply PS_Step with (b := b); [exact H|].
  apply PS_Refl. exact (proj2 (Par_lc H)).
Qed.

Lemma ParStar_trans : forall a b c, ParStar a b -> ParStar b c -> ParStar a c.
Proof.
  intros a b c H. induction H; intros H2; auto.
  eapply PS_Step; eauto.
Qed.

Lemma Reds_ParStar : forall a b, Reds a b -> ParStar a b.
Proof.
  intros a b H. induction H.
  - constructor; auto.
  - eapply PS_Step; [apply Red_Par; eassumption | auto].
Qed.

Lemma Par_True_inv : forall b, Par a_True b -> b = a_True.
Proof. intros b H. inversion H; reflexivity. Qed.
Lemma Par_False_inv : forall b, Par a_False b -> b = a_False.
Proof. intros b H. inversion H; reflexivity. Qed.
Lemma ParStar_True_inv : forall b, ParStar a_True b -> b = a_True.
Proof.
  intros b H. remember a_True as t eqn:E. induction H; subst.
  - reflexivity.
  - apply Par_True_inv in H. subst. auto.
Qed.
Lemma ParStar_False_inv : forall b, ParStar a_False b -> b = a_False.
Proof.
  intros b H. remember a_False as t eqn:E. induction H; subst.
  - reflexivity.
  - apply Par_False_inv in H. subst. auto.
Qed.
Lemma ParStar_Bool_inv : forall b, ParStar a_Bool b -> b = a_Bool.
Proof.
  intros b H. remember a_Bool as t eqn:E. induction H; subst.
  - reflexivity.
  - inversion H; subst; auto.
Qed.

(* ======== M_D2 ======== *)

Lemma D2_rename : forall B m x y, x \notin fv_tm B -> x \notin fv_tm m ->
  Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm m (a_Var_f x)) ->
  Par (open_tm_wrt_tm B (a_Var_f y)) (open_tm_wrt_tm m (a_Var_f y)).
Proof.
  intros B m x y HB Hm H.
  rewrite (subst_tm_intro (a_Var_f y) HB) (subst_tm_intro (a_Var_f y) Hm).
  exact (Par_subst x H (Par_Var y)).
Qed.

Lemma D2_body : forall L1 L2 B B' B2,
  (forall x, x \notin L1 -> forall c, Par (open_tm_wrt_tm B (a_Var_f x)) c ->
     exists d, Par (open_tm_wrt_tm B' (a_Var_f x)) d /\ Par c d) ->
  (forall x, x \notin L2 -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))) ->
  exists m, forall y, Par (open_tm_wrt_tm B' (a_Var_f y)) (open_tm_wrt_tm m (a_Var_f y)) /\
                      Par (open_tm_wrt_tm B2 (a_Var_f y)) (open_tm_wrt_tm m (a_Var_f y)).
Proof.
  intros L1 L2 B B' B2 IH H2.
  destruct (atom_fresh (L1 \u L2 \u fv_tm B' \u fv_tm B2)) as [x Hx].
  assert (Hx1 : x \notin L1) by auto.
  assert (Hx2 : x \notin L2) by auto.
  assert (Hx3 : x \notin fv_tm B') by auto.
  assert (Hx4 : x \notin fv_tm B2) by auto.
  destruct (IH x Hx1 _ (H2 x Hx2)) as [d [h1 h2]].
  destruct (Par_lc h1) as [_ Hlc].
  destruct (close_exists x Hlc) as [m [Hm [Hmd _]]].
  exists m. intros y. subst d. split; eapply D2_rename; eauto.
Qed.

Lemma D2_Abs_inv : forall p A a c, Par (a_Abs p A a) c ->
  exists L A' a', c = a_Abs p A' a' /\ Par A A' /\
   (forall x, x \notin L -> Par (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x))).
Proof.
  intros p A a c H. inversion H; subst. do 3 eexists. split; [reflexivity | split; eassumption].
Qed.
Lemma D2_Box_inv : forall p a c, Par (a_Box p a) c -> exists a', c = a_Box p a' /\ Par a a'.
Proof. intros p a c H. inversion H; subst. eauto. Qed.
Lemma D2_SPair_inv : forall p a b c, Par (a_SPair a p b) c ->
  exists a' b', c = a_SPair a' p b' /\ Par a a' /\ Par b b'.
Proof. intros p a b c H. inversion H; subst. eauto. Qed.
Lemma D2_Refl_inv : forall c, Par a_Refl c -> c = a_Refl.
Proof. intros c H. inversion H; subst. reflexivity. Qed.

Ltac D2_ih :=
  repeat match goal with
  | IH : forall c, Par ?a c -> exists d, Par ?a' d /\ Par c d, H : Par ?a ?c |- _ =>
     tryif constr_eq c a' then fail else
     let d := fresh "d" in let h1 := fresh "Hd" in let h2 := fresh "Hd" in
     destruct (IH c H) as [d [h1 h2]]; clear IH
  end.

Ltac D2_bind :=
  match goal with
  | IH : forall x : atom, @?P x, H2 : forall x : atom, @?Q x |- _ =>
     destruct (D2_body IH H2) as [m Hm]
  end.

Lemma Par_diamond : forall a b c, Par a b -> Par a c -> exists d, Par b d /\ Par c d.
Proof.
  intros a b c H. revert c.
  induction H; intros c' Hsec; inversion Hsec; subst; D2_ih;
    try (eexists; split; constructor; eassumption; fail);
    try (eexists; split; eassumption; fail).
  - D2_bind. exists (a_Pi p d0 m). split; apply (@Par_Pi empty); auto; intros; apply Hm.
  - D2_bind. exists (a_Abs p d0 m). split; apply (@Par_Abs empty); auto; intros; apply Hm.
  - destruct (D2_Abs_inv H) as [L1 [A2 [a1 [Ha' [HA HB1]]]]]; subst a'.
    assert (Hp : Par (a_Abs p A a0) (a_Abs p A a'0)).
    { apply (@Par_Abs L); [exact (Par_refl H4) | exact H6]. }
    destruct (IHPar1 _ Hp) as [d1 [Hd1 Hd1']].
    destruct (D2_Abs_inv Hd1) as [L2 [A3 [a3 [Hd1e [HA3 HB3]]]]]. subst d1.
    destruct (D2_Abs_inv Hd1') as [L3 [A4 [a4 [He [_ HB4]]]]].
    inversion He; subst.
    eexists; split;
      [ eapply Par_AppAbs; [exact (proj2 (Par_lc HA)) | exact HB3 | exact Hd]
      | eapply (@Par_open L3); [exact HB4 | exact Hd0] ].
  - destruct (D2_Abs_inv H7) as [L2 [A2 [a2 [Ha' [HA HB2]]]]]; subst a'0.
    destruct (D2_body H1 HB2) as [m Hm].
    eexists; split;
      [ eapply (@Par_open empty); [intros y _; exact (proj1 (Hm y)) | exact Hd]
      | eapply (@Par_AppAbs empty); [exact (proj2 (Par_lc HA)) | intros y _; exact (proj2 (Hm y)) | exact Hd0] ].
  - destruct (D2_body H1 H10) as [m Hm].
    eexists; split; eapply (@Par_open empty); [intros y _; apply Hm | eassumption | intros y _; apply Hm | eassumption].
  - have Ea := D2_Refl_inv H; subst a'. eexists; split; [apply Par_TranspRefl; exact Hd | exact Hd0].
  - have Ea := D2_Refl_inv H2; subst a'0. eexists; split; [exact Hd | apply Par_TranspRefl; exact Hd0].
  - destruct (D2_Box_inv H) as [a1 [Ha' Ha1]]; subst a'.
    assert (Hb : Par (a_Box p a0) (a_Box p c')) by (constructor; exact H3).
    destruct (IHPar _ Hb) as [d1 [Hd1 Hd1']].
    destruct (D2_Box_inv Hd1) as [d2 [Ed Hd2]]; subst d1.
    destruct (D2_Box_inv Hd1') as [d3 [Ed' Hd3]]. inversion Ed'; subst.
    eexists; split; [eapply Par_UnboxBox; eassumption | eassumption].
  - destruct (D2_Box_inv H3) as [a1 [Ha' Ha1]]; subst a'0.
    destruct (IHPar _ Ha1) as [d [h1 h2]].
    exists d; split; [exact h1 | eapply Par_UnboxBox; exact h2].
  - D2_bind. exists (a_SSigma p d0 m). split; apply (@Par_SSigma empty); auto; intros; apply Hm.
  - destruct (D2_SPair_inv H) as [a1 [b1 [Ea [Ha1 Hb1]]]]; subst a'.
    assert (Hb : Par (a_SPair a0 p b) (a_SPair c' p b)) by (apply Par_SPair; [assumption | apply Par_refl; assumption]).
    destruct (IHPar _ Hb) as [d1 [Hd1 Hd1']].
    destruct (D2_SPair_inv Hd1) as [e1 [e2 [Ed [He1 He2]]]]; subst d1.
    destruct (D2_SPair_inv Hd1') as [f1 [f2 [Ef [Hf1 Hf2]]]]. inversion Ef; subst.
    eexists; split; [eapply Par_Proj1Beta; [eassumption | exact (proj2 (Par_lc Hb1))] | eassumption].
  - destruct (D2_SPair_inv H) as [a1 [b1 [Ea [Ha1 Hb1]]]]; subst a'.
    assert (Hb : Par (a_SPair a0 p b) (a_SPair a0 p c')) by (apply Par_SPair; [apply Par_refl; assumption | assumption]).
    destruct (IHPar _ Hb) as [d1 [Hd1 Hd1']].
    destruct (D2_SPair_inv Hd1) as [e1 [e2 [Ed [He1 He2]]]]; subst d1.
    destruct (D2_SPair_inv Hd1') as [f1 [f2 [Ef [Hf1 Hf2]]]]. inversion Ef; subst.
    eexists; split; [eapply Par_Proj2Beta; [exact (proj2 (Par_lc Ha1)) | eassumption] | eassumption].
  - destruct (D2_SPair_inv H4) as [a1 [b1 [Ea [Ha1 Hb1]]]]; subst a'0.
    destruct (IHPar _ Ha1) as [d [h1 h2]].
    exists d; split; [exact h1 | eapply Par_Proj1Beta; [exact h2 | exact (proj2 (Par_lc Hb1))]].
  - destruct (D2_SPair_inv H4) as [a1 [b1 [Ea [Ha1 Hb1]]]]; subst a'.
    destruct (IHPar _ Hb1) as [d [h1 h2]].
    exists d; split; [exact h1 | eapply Par_Proj2Beta; [exact (proj2 (Par_lc Ha1)) | exact h2]].
  - have Ea := Par_True_inv H; subst a'.
    eexists; split; [eapply Par_IfTrue; [eassumption | exact (proj2 (Par_lc H1))] | eassumption].
  - have Ea := Par_False_inv H; subst a'.
    eexists; split; [eapply Par_IfFalse; [exact (proj2 (Par_lc H0)) | eassumption] | eassumption].
  - have Ea := Par_True_inv H4; subst a'.
    exists d0; split; [exact Hd | apply Par_IfTrue; [exact Hd0 | exact (proj2 (Par_lc H7))]].
  - have Ea := Par_False_inv H4; subst a'.
    exists d0; split; [exact Hd | apply Par_IfFalse; [exact (proj2 (Par_lc H6)) | exact Hd0]].
Qed.

Lemma D2_strip : forall a b, Par a b -> forall c, ParStar a c ->
  exists d, ParStar b d /\ Par c d.
Proof.
  intros a b Hab c H. revert b Hab.
  induction H as [a Hlc | a b' c Hab' Hbc IH]; intros b Hab.
  - exists b. split; [apply PS_Refl; exact (proj2 (Par_lc Hab)) | exact Hab].
  - destruct (Par_diamond Hab Hab') as [e [He1 He2]].
    destruct (IH _ He2) as [d [Hd1 Hd2]].
    exists d. split; [eapply PS_Step; eassumption | exact Hd2].
Qed.

Lemma ParStar_confluent : forall a b c, ParStar a b -> ParStar a c ->
  exists d, ParStar b d /\ ParStar c d.
Proof.
  intros a b c H. revert c.
  induction H as [a Hlc | a b' b Hab' Hbc IH]; intros c Hac.
  - exists c. split; [exact Hac | apply PS_Refl; exact (proj2 (ParStar_lc Hac))].
  - destruct (D2_strip Hab' Hac) as [d1 [Hd1 Hd1']].
    destruct (IH _ Hd1) as [d [Hd2 Hd3]].
    exists d. split; [exact Hd2 | eapply PS_Step; eassumption].
Qed.

Definition Join (a b : tm) : Prop := exists c, ParStar a c /\ ParStar b c.

Lemma Join_refl : forall a, lc_tm a -> Join a a.
Proof. intros a H. exists a. split; apply PS_Refl; exact H. Qed.
Lemma Join_sym : forall a b, Join a b -> Join b a.
Proof. intros a b [c [h1 h2]]. exists c. split; assumption. Qed.
Lemma Join_trans : forall a b c, Join a b -> Join b c -> Join a c.
Proof.
  intros a b c [c1 [h1 h2]] [c2 [h3 h4]].
  destruct (ParStar_confluent h2 h3) as [d [h5 h6]].
  exists d. split; [eapply ParStar_trans; eassumption | eapply ParStar_trans; eassumption].
Qed.
Lemma Join_lc : forall a b, Join a b -> lc_tm a /\ lc_tm b.
Proof.
  intros a b [c [h1 h2]].
  split; [exact (proj1 (ParStar_lc h1)) | exact (proj1 (ParStar_lc h2))].
Qed.
Lemma Join_ParStar : forall a b, ParStar a b -> Join a b.
Proof.
  intros a b H. exists b. split; [exact H | apply PS_Refl; exact (proj2 (ParStar_lc H))].
Qed.
Lemma Join_Par : forall a b, Par a b -> Join a b.
Proof. intros a b H. apply Join_ParStar. apply Par_ParStar. exact H. Qed.
Lemma Join_Red : forall a b, Red a b -> Join a b.
Proof. intros a b H. apply Join_Par. apply Red_Par. exact H. Qed.

Lemma D2_map : forall F, (forall x y, Par x y -> Par (F x) (F y)) ->
  forall a b, ParStar a b -> ParStar (F a) (F b).
Proof.
  intros F HF a b H.
  induction H as [a Hlc | a b c Hab Hbc IH].
  - apply PS_Refl. exact (proj1 (Par_lc (HF _ _ (Par_refl Hlc)))).
  - eapply PS_Step; [exact (HF _ _ Hab) | exact IH].
Qed.

Ltac D2_cong := intros ?x ?y ?h; cbv beta; constructor; (assumption || (apply Par_refl; assumption)).

Lemma D2_ParStar_App : forall a a' p b b', ParStar a a' -> ParStar b b' ->
  ParStar (a_App a p b) (a_App a' p b').
Proof.
  intros a a' p b b' H1 H2.
  destruct (ParStar_lc H1) as [la la']. destruct (ParStar_lc H2) as [lb lb'].
  eapply ParStar_trans.
  - exact (D2_map (F := fun x => a_App x p b) ltac:(D2_cong) H1).
  - exact (D2_map (F := fun y => a_App a' p y) ltac:(D2_cong) H2).
Qed.

Lemma D2_ParStar_CEq : forall p a a' b b' q A A', ParStar a a' -> ParStar b b' -> ParStar A A' ->
  ParStar (a_CEq p a b q A) (a_CEq p a' b' q A').
Proof.
  intros p a a' b b' q A A' H1 H2 H3.
  destruct (ParStar_lc H1) as [la la']. destruct (ParStar_lc H2) as [lb lb'].
  destruct (ParStar_lc H3) as [lA lA'].
  eapply ParStar_trans; [|eapply ParStar_trans].
  - exact (D2_map (F := fun x => a_CEq p x b q A) ltac:(D2_cong) H1).
  - exact (D2_map (F := fun x => a_CEq p a' x q A) ltac:(D2_cong) H2).
  - exact (D2_map (F := fun x => a_CEq p a' b' q x) ltac:(D2_cong) H3).
Qed.

Lemma D2_ParStar_Transp : forall a a' b b', ParStar a a' -> ParStar b b' ->
  ParStar (a_Transp a b) (a_Transp a' b').
Proof.
  intros a a' b b' H1 H2.
  destruct (ParStar_lc H1) as [la la']. destruct (ParStar_lc H2) as [lb lb'].
  eapply ParStar_trans.
  - exact (D2_map (F := fun x => a_Transp x b) ltac:(D2_cong) H1).
  - exact (D2_map (F := fun y => a_Transp a' y) ltac:(D2_cong) H2).
Qed.

Lemma D2_ParStar_T : forall p A A', ParStar A A' -> ParStar (a_T p A) (a_T p A').
Proof. intros p A A' H. exact (D2_map (F := fun x => a_T p x) ltac:(D2_cong) H). Qed.
Lemma D2_ParStar_Box : forall p a a', ParStar a a' -> ParStar (a_Box p a) (a_Box p a').
Proof. intros p A A' H. exact (D2_map (F := fun x => a_Box p x) ltac:(D2_cong) H). Qed.
Lemma D2_ParStar_Unbox : forall p a a', ParStar a a' -> ParStar (a_Unbox p a) (a_Unbox p a').
Proof. intros p A A' H. exact (D2_map (F := fun x => a_Unbox p x) ltac:(D2_cong) H). Qed.
Lemma D2_ParStar_Proj1 : forall p a a', ParStar a a' -> ParStar (a_Proj1 p a) (a_Proj1 p a').
Proof. intros p A A' H. exact (D2_map (F := fun x => a_Proj1 p x) ltac:(D2_cong) H). Qed.
Lemma D2_ParStar_Proj2 : forall p a a', ParStar a a' -> ParStar (a_Proj2 p a) (a_Proj2 p a').
Proof. intros p A A' H. exact (D2_map (F := fun x => a_Proj2 p x) ltac:(D2_cong) H). Qed.

Lemma D2_ParStar_SPair : forall a a' p b b', ParStar a a' -> ParStar b b' ->
  ParStar (a_SPair a p b) (a_SPair a' p b').
Proof.
  intros a a' p b b' H1 H2.
  destruct (ParStar_lc H1) as [la la']. destruct (ParStar_lc H2) as [lb lb'].
  eapply ParStar_trans.
  - exact (D2_map (F := fun x => a_SPair x p b) ltac:(D2_cong) H1).
  - exact (D2_map (F := fun y => a_SPair a' p y) ltac:(D2_cong) H2).
Qed.

Lemma D2_ParStar_If : forall a a' b0 b0' b1 b1', ParStar a a' -> ParStar b0 b0' -> ParStar b1 b1' ->
  ParStar (a_If a b0 b1) (a_If a' b0' b1').
Proof.
  intros a a' b0 b0' b1 b1' H1 H2 H3.
  destruct (ParStar_lc H1) as [la la']. destruct (ParStar_lc H2) as [lb lb'].
  destruct (ParStar_lc H3) as [lc lc'].
  eapply ParStar_trans; [|eapply ParStar_trans].
  - exact (D2_map (F := fun x => a_If x b0 b1) ltac:(D2_cong) H1).
  - exact (D2_map (F := fun x => a_If a' x b1) ltac:(D2_cong) H2).
  - exact (D2_map (F := fun x => a_If a' b0' x) ltac:(D2_cong) H3).
Qed.

Lemma Join_App : forall a a' p b b', Join a a' -> Join b b' -> Join (a_App a p b) (a_App a' p b').
Proof.
  intros a a' p b b' [c [h1 h2]] [d [h3 h4]].
  exists (a_App c p d). split; apply D2_ParStar_App; assumption.
Qed.
Lemma Join_CEq : forall p a a' b b' q A A', Join a a' -> Join b b' -> Join A A' ->
  Join (a_CEq p a b q A) (a_CEq p a' b' q A').
Proof.
  intros p a a' b b' q A A' [c [h1 h2]] [d [h3 h4]] [e [h5 h6]].
  exists (a_CEq p c d q e). split; apply D2_ParStar_CEq; assumption.
Qed.
Lemma Join_Transp : forall a a' b b', Join a a' -> Join b b' -> Join (a_Transp a b) (a_Transp a' b').
Proof.
  intros a a' b b' [c [h1 h2]] [d [h3 h4]].
  exists (a_Transp c d). split; apply D2_ParStar_Transp; assumption.
Qed.
Lemma Join_T : forall p A A', Join A A' -> Join (a_T p A) (a_T p A').
Proof.
  intros p A A' [c [h1 h2]]. exists (a_T p c). split; apply D2_ParStar_T; assumption.
Qed.
Lemma Join_Box : forall p a a', Join a a' -> Join (a_Box p a) (a_Box p a').
Proof.
  intros p A A' [c [h1 h2]]. exists (a_Box p c). split; apply D2_ParStar_Box; assumption.
Qed.
Lemma Join_Unbox : forall p a a', Join a a' -> Join (a_Unbox p a) (a_Unbox p a').
Proof.
  intros p A A' [c [h1 h2]]. exists (a_Unbox p c). split; apply D2_ParStar_Unbox; assumption.
Qed.
Lemma Join_SPair : forall a a' p b b', Join a a' -> Join b b' -> Join (a_SPair a p b) (a_SPair a' p b').
Proof.
  intros a a' p b b' [c [h1 h2]] [d [h3 h4]].
  exists (a_SPair c p d). split; apply D2_ParStar_SPair; assumption.
Qed.
Lemma Join_Proj1 : forall p a a', Join a a' -> Join (a_Proj1 p a) (a_Proj1 p a').
Proof.
  intros p A A' [c [h1 h2]]. exists (a_Proj1 p c). split; apply D2_ParStar_Proj1; assumption.
Qed.
Lemma Join_Proj2 : forall p a a', Join a a' -> Join (a_Proj2 p a) (a_Proj2 p a').
Proof.
  intros p A A' [c [h1 h2]]. exists (a_Proj2 p c). split; apply D2_ParStar_Proj2; assumption.
Qed.
Lemma Join_If : forall a a' b0 b0' b1 b1', Join a a' -> Join b0 b0' -> Join b1 b1' ->
  Join (a_If a b0 b1) (a_If a' b0' b1').
Proof.
  intros a a' b0 b0' b1 b1' [c [h1 h2]] [d [h3 h4]] [e [h5 h6]].
  exists (a_If c d e). split; apply D2_ParStar_If; assumption.
Qed.

(* binders *)
Lemma D2_body_star : forall (G : tm -> tm -> tm),
  (forall A A' B B' L, Par A A' ->
     (forall x, x \notin L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     Par (G A B) (G A' B')) ->
  forall x e Z, ParStar e Z -> forall B Zb A,
    e = open_tm_wrt_tm B (a_Var_f x) -> Z = open_tm_wrt_tm Zb (a_Var_f x) ->
    x \notin fv_tm B -> x \notin fv_tm Zb -> lc_tm A ->
    ParStar (G A B) (G A Zb).
Proof.
  intros G HG x e Z H.
  induction H as [e Hlc | e e' Z Hee' Hrest IH]; intros B Zb A HeB HZ HxB HxZ HA.
  - apply Par_ParStar. subst e.
    eapply (HG _ _ _ _ empty); [exact (Par_refl HA) |].
    intros y _. eapply D2_rename; [exact HxB | exact HxZ |].
    rewrite <- HZ. exact (Par_refl Hlc).
  - subst e.
    destruct (Par_lc Hee') as [_ Hlc'].
    destruct (close_exists x Hlc') as [Bm [HxBm [HBm _]]].
    eapply PS_Step.
    + eapply (HG _ _ _ _ empty); [exact (Par_refl HA) |].
      intros y _. eapply D2_rename; [exact HxB | exact HxBm |].
      rewrite HBm. exact Hee'.
    + eapply IH; [symmetry; exact HBm | exact HZ | exact HxBm | exact HxZ | exact HA].
Qed.

Lemma D2_bind_Join : forall (G : tm -> tm -> tm),
  (forall A A' B B' L, Par A A' ->
     (forall x, x \notin L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     Par (G A B) (G A' B')) ->
  forall L A A' B B', Join A A' ->
  (forall x, x \notin L -> Join (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
  Join (G A B) (G A' B').
Proof.
  intros G HG L A A' B B' [c [hA hA']] HB.
  destruct (atom_fresh (L \u fv_tm B \u fv_tm B')) as [x Hx].
  assert (HxL : x \notin L) by auto.
  assert (HxB : x \notin fv_tm B) by auto.
  assert (HxB' : x \notin fv_tm B') by auto.
  destruct (HB x HxL) as [Z [hZ hZ']].
  pose proof (proj2 (ParStar_lc hZ)) as lZ.
  destruct (close_exists x lZ) as [Zb [HxZ [HZb Hlcb]]].
  destruct (ParStar_lc hA) as [lA lc0]. destruct (ParStar_lc hA') as [lA' _].
  exists (G c Zb). split.
  - eapply ParStar_trans.
    + eapply (D2_body_star HG hZ); [reflexivity | symmetry; exact HZb | exact HxB | exact HxZ | exact lA].
    + eapply (D2_map (F := fun y => G y Zb)); [|exact hA].
      intros u v h. eapply (HG _ _ _ _ empty); [exact h |].
      intros y _. apply Par_refl. apply Hlcb.
  - eapply ParStar_trans.
    + eapply (D2_body_star HG hZ'); [reflexivity | symmetry; exact HZb | exact HxB' | exact HxZ | exact lA'].
    + eapply (D2_map (F := fun y => G y Zb)); [|exact hA'].
      intros u v h. eapply (HG _ _ _ _ empty); [exact h |].
      intros y _. apply Par_refl. apply Hlcb.
Qed.

Lemma Join_Pi : forall L p A A' B B', Join A A' ->
  (forall x, x \notin L -> Join (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
  Join (a_Pi p A B) (a_Pi p A' B').
Proof.
  intros L p A A' B B' H1 H2.
  refine (D2_bind_Join (G := a_Pi p) _ H1 H2).
  intros A0 A0' B0 B0' L0 h1 h2. eapply Par_Pi; [exact h1 | exact h2].
Qed.
Lemma Join_Abs : forall L p A A' b b', Join A A' ->
  (forall x, x \notin L -> Join (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x))) ->
  Join (a_Abs p A b) (a_Abs p A' b').
Proof.
  intros L p A A' B B' H1 H2.
  refine (D2_bind_Join (G := a_Abs p) _ H1 H2).
  intros A0 A0' B0 B0' L0 h1 h2. eapply Par_Abs; [exact h1 | exact h2].
Qed.
Lemma Join_SSigma : forall L p A A' B B', Join A A' ->
  (forall x, x \notin L -> Join (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
  Join (a_SSigma p A B) (a_SSigma p A' B').
Proof.
  intros L p A A' B B' H1 H2.
  refine (D2_bind_Join (G := a_SSigma p) _ H1 H2).
  intros A0 A0' B0 B0' L0 h1 h2. eapply Par_SSigma; [exact h1 | exact h2].
Qed.

(* rigid heads: Join of a value constructor forces the same constructor *)
Lemma Join_True_False : ~ Join a_True a_False.
Proof.
  intros [c [h1 h2]].
  rewrite (ParStar_True_inv h1) in h2. 
  have := ParStar_False_inv h2. discriminate.
Qed.

(* ======== M_D3 ======== *)

Lemma D3_Par_shape : forall t t', Par t t' -> shape t <> 0 -> shape t' = shape t.
Proof.
  intros t t' H. induction H; simpl; intros; try reflexivity; congruence.
Qed.

Lemma ParStar_shape : forall t t', ParStar t t' -> shape t <> 0 -> shape t' = shape t.
Proof.
  intros t t' H. induction H; intros Hs.
  - reflexivity.
  - pose proof (D3_Par_shape H Hs) as E.
    rewrite <- E in Hs. rewrite (IHParStar Hs). exact E.
Qed.

Lemma D3_ParStar_Pi_gen : forall s t, ParStar s t -> forall p A B, s = a_Pi p A B ->
  exists A' B' L, t = a_Pi p A' B' /\ ParStar A A' /\
    forall x, x \notin L -> ParStar (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)).
Proof.
  intros s t H. induction H; intros p0 A0 B0 E; subst.
  - inversion H; subst.
    exists A0, B0, empty. split; [reflexivity|]. split; [apply PS_Refl; assumption|].
    intros x _. apply PS_Refl. auto.
  - inversion H; subst.
    match goal with H1 : Par A0 ?A1, H2 : forall x, x \notin ?L -> _ |- _ =>
      rename H1 into HA; rename H2 into HB; rename L into L1 end.
    destruct (IHParStar _ _ _ eq_refl) as [A2 [B2 [L2 [E2 [HA2 HB2]]]]].
    exists A2, B2, (L1 \u L2). repeat split; auto.
    + eapply ParStar_trans; [apply Par_ParStar; exact HA | exact HA2].
    + intros x Hx. eapply ParStar_trans.
      * apply Par_ParStar. apply HB. auto.
      * apply HB2. auto.
Qed.

Lemma ParStar_Pi_inv : forall p A B t, ParStar (a_Pi p A B) t ->
  exists A' B' L, t = a_Pi p A' B' /\ ParStar A A' /\
    forall x, x \notin L -> ParStar (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)).
Proof.
  intros. eapply D3_ParStar_Pi_gen; eauto.
Qed.

Lemma D3_ParStar_SSigma_gen : forall s t, ParStar s t -> forall p A B, s = a_SSigma p A B ->
  exists A' B' L, t = a_SSigma p A' B' /\ ParStar A A' /\
    forall x, x \notin L -> ParStar (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)).
Proof.
  intros s t H. induction H; intros p0 A0 B0 E; subst.
  - inversion H; subst.
    exists A0, B0, empty. split; [reflexivity|]. split; [apply PS_Refl; assumption|].
    intros x _. apply PS_Refl. auto.
  - inversion H; subst.
    match goal with H1 : Par A0 ?A1, H2 : forall x, x \notin ?L -> _ |- _ =>
      rename H1 into HA; rename H2 into HB; rename L into L1 end.
    destruct (IHParStar _ _ _ eq_refl) as [A2 [B2 [L2 [E2 [HA2 HB2]]]]].
    exists A2, B2, (L1 \u L2). repeat split; auto.
    + eapply ParStar_trans; [apply Par_ParStar; exact HA | exact HA2].
    + intros x Hx. eapply ParStar_trans.
      * apply Par_ParStar. apply HB. auto.
      * apply HB2. auto.
Qed.

Lemma ParStar_SSigma_inv : forall p A B t, ParStar (a_SSigma p A B) t ->
  exists A' B' L, t = a_SSigma p A' B' /\ ParStar A A' /\
    forall x, x \notin L -> ParStar (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)).
Proof.
  intros. eapply D3_ParStar_SSigma_gen; eauto.
Qed.

Lemma D3_ParStar_T_gen : forall s t, ParStar s t -> forall p A, s = a_T p A ->
  exists A', t = a_T p A' /\ ParStar A A'.
Proof.
  intros s t H. induction H; intros p0 A0 E; subst.
  - inversion H; subst. exists A0. split; auto. apply PS_Refl; auto.
  - inversion H; subst.
    destruct (IHParStar _ _ eq_refl) as [A2 [E2 HA2]].
    exists A2. split; auto.
    eapply ParStar_trans; [apply Par_ParStar; eassumption | exact HA2].
Qed.

Lemma ParStar_T_inv : forall p A t, ParStar (a_T p A) t ->
  exists A', t = a_T p A' /\ ParStar A A'.
Proof.
  intros. eapply D3_ParStar_T_gen; eauto.
Qed.

Lemma D3_ParStar_CEq_gen : forall s t, ParStar s t -> forall p a b q A, s = a_CEq p a b q A ->
  exists a' b' A', t = a_CEq p a' b' q A' /\ ParStar a a' /\ ParStar b b'.
Proof.
  intros s t H. induction H; intros p0 a0 b0 q0 A0 E; subst.
  - inversion H; subst. exists a0, b0, A0. repeat split; apply PS_Refl; auto.
  - inversion H; subst.
    destruct (IHParStar _ _ _ _ _ eq_refl) as [a2 [b2 [A2 [E2 [H1 H2]]]]].
    exists a2, b2, A2. repeat split; auto.
    + eapply ParStar_trans; [apply Par_ParStar; eassumption | exact H1].
    + eapply ParStar_trans; [apply Par_ParStar; eassumption | exact H2].
Qed.

Lemma ParStar_CEq_inv : forall p a b q A t, ParStar (a_CEq p a b q A) t ->
  exists a' b' A', t = a_CEq p a' b' q A' /\ ParStar a a' /\ ParStar b b'.
Proof.
  intros. eapply D3_ParStar_CEq_gen; eauto.
Qed.

(* ======== M_C ======== *)

Scheme C_GOk_ind2 := Induction for GOk Sort Prop
with C_COk_ind2 := Induction for COk Sort Prop.
Combined Scheme C_GOk_mut from C_GOk_ind2, C_COk_ind2.

Scheme C_GDefEq_ind2 := Induction for GDefEq Sort Prop
with C_CGDefEq_ind2 := Induction for CGDefEq Sort Prop.
Combined Scheme C_GDefEq_mut from C_GDefEq_ind2, C_CGDefEq_ind2.

Lemma C_uniq_tail : forall (x : atom) (p : grade) (P : econtext),
  uniq (x ~ p ++ P) -> uniq P.
Proof. intros. eapply uniq_cons_1. exact H. Qed.


Lemma C_uniq_both :
  (forall P psi a, GOk P psi a -> uniq P) /\
  (forall P psi psi0 a, COk P psi psi0 a -> uniq P).
Proof.
  apply (C_GOk_mut (P := fun P psi a _ => uniq P) (P0 := fun P psi psi0 a _ => uniq P));
    intros; try assumption.
  destruct (atom_fresh L) as [x Hx]. exact (C_uniq_tail (H x Hx)).
Qed.
Lemma GOk_uniq : forall P psi a, GOk P psi a -> uniq P.
Proof. exact (proj1 C_uniq_both). Qed.
Lemma COk_uniq : forall P psi psi0 a, COk P psi psi0 a -> uniq P.
Proof. exact (proj2 C_uniq_both). Qed.

Lemma C_lc_both :
  (forall P psi a, GOk P psi a -> lc_tm a) /\
  (forall P psi psi0 a, COk P psi psi0 a -> lc_tm a).
Proof.
  apply (C_GOk_mut (P := fun P psi a _ => lc_tm a) (P0 := fun P psi psi0 a _ => lc_tm a));
    intros; first [assumption | (constructor; try assumption; try exact (lc_body_cofinite H); try exact (lc_body_cofinite H0))].
Qed.

Lemma GOk_lc : forall P psi a, GOk P psi a -> lc_tm a.
Proof. exact (proj1 C_lc_both). Qed.
Lemma COk_lc : forall P psi psi0 a, COk P psi psi0 a -> lc_tm a.
Proof. exact (proj2 C_lc_both). Qed.

Lemma C_binds_push : forall (P P' : econtext) x q,
  (forall y p, binds y p P -> binds y p P') ->
  forall y p, binds y p (x ~ q ++ P) -> binds y p (x ~ q ++ P').
Proof.
  intros P P' x q H y p Hb.
  apply binds_app_iff in Hb. apply binds_app_iff.
  destruct Hb as [Hb|Hb]; [left; exact Hb | right; exact (H _ _ Hb)].
Qed.

Lemma C_weaken_both :
  (forall P psi a, GOk P psi a -> forall P', uniq P' ->
    (forall x p, binds x p P -> binds x p P') -> GOk P' psi a) /\
  (forall P psi psi0 a, COk P psi psi0 a -> forall P', uniq P' ->
    (forall x p, binds x p P -> binds x p P') -> COk P' psi psi0 a).
Proof.
  apply (C_GOk_mut
    (P := fun P psi a _ => forall P', uniq P' ->
       (forall x p, binds x p P -> binds x p P') -> GOk P' psi a)
    (P0 := fun P psi psi0 a _ => forall P', uniq P' ->
       (forall x p, binds x p P -> binds x p P') -> COk P' psi psi0 a));
    intros.
  - eapply GO_Var; eauto.
  - apply GO_Type; assumption.
  - eapply GO_App; eauto.
  - apply (GO_Abs (L := L \u dom P')); [assumption|].
    intros x Hx.
    apply H; [solve_notin|..].
    + apply uniq_push; [assumption | solve_notin].
    + apply C_binds_push; assumption.
  - apply (GO_Pi (L := L \u dom P')); [eauto|].
    intros x Hx.
    apply H0; [solve_notin|..].
    + apply uniq_push; [assumption | solve_notin].
    + apply C_binds_push; assumption.
  - apply GO_Refl; assumption.
  - apply GO_Transp; eauto.
  - eapply GO_CEq; eauto.
  - apply GO_T; eauto.
  - apply GO_Box; eauto.
  - apply GO_Unbox; eauto.
  - apply GO_Proj1; eauto.
  - apply GO_Proj2; eauto.
  - apply GO_SPair; eauto.
  - apply (GO_SSigma (L := L \u dom P')); [eauto|].
    intros x Hx.
    apply H0; [solve_notin|..].
    + apply uniq_push; [assumption | solve_notin].
    + apply C_binds_push; assumption.
  - apply GO_TyUnit; assumption.
  - apply GO_TmUnit; assumption.
  - apply GO_Bool; assumption.
  - apply GO_True; assumption.
  - apply GO_False; assumption.
  - apply GO_If; eauto.
  - apply CO_Leq; eauto.
  - apply CO_NLeq; assumption.
Qed.

Lemma GOk_weaken : forall P psi a, GOk P psi a -> forall P', uniq P' ->
  (forall x p, binds x p P -> binds x p P') -> GOk P' psi a.
Proof. exact (proj1 C_weaken_both). Qed.
Lemma COk_weaken : forall P psi psi0 a, COk P psi psi0 a -> forall P', uniq P' ->
  (forall x p, binds x p P -> binds x p P') -> COk P' psi psi0 a.
Proof. exact (proj2 C_weaken_both). Qed.

Lemma C_uniq_rm : forall (E F G : econtext), uniq (E ++ F ++ G) -> uniq (E ++ G).
Proof. intros. eapply uniq_remove_mid. exact H. Qed.

Lemma C_COk_GOk : forall P psi psi0 a, COk P psi psi0 a -> psi0 <= psi -> GOk P psi a.
Proof.
  intros P psi psi0 a H Hle. destruct H as [P psi psi0 a h g | P psi psi0 a l n u].
  - exact g.
  - exfalso. apply n. exact Hle.
Qed.

Lemma C_subst_both :
  (forall P psi c, GOk P psi c -> forall P2 x psi0 P1 s,
    P = P2 ++ (x ~ psi0) ++ P1 -> COk P1 psi psi0 s ->
    GOk (P2 ++ P1) psi (subst_tm s x c)) /\
  (forall P psi psi1 c, COk P psi psi1 c -> forall P2 x psi0 P1 s,
    P = P2 ++ (x ~ psi0) ++ P1 -> COk P1 psi psi0 s ->
    COk (P2 ++ P1) psi psi1 (subst_tm s x c)).
Proof.
  apply (C_GOk_mut
    (P := fun P psi c _ => forall P2 x psi0 P1 s,
      P = P2 ++ (x ~ psi0) ++ P1 -> COk P1 psi psi0 s ->
      GOk (P2 ++ P1) psi (subst_tm s x c))
    (P0 := fun P psi psi1 c _ => forall P2 x psi0 P1 s,
      P = P2 ++ (x ~ psi0) ++ P1 -> COk P1 psi psi0 s ->
      COk (P2 ++ P1) psi psi1 (subst_tm s x c))).
  - (* Var *)
    intros P psi y psi1 u i b P2 x psi0 P1 s E Hs. subst P. simpl.
    match goal with |- context [is_left ?c] => destruct c as [e|n] end.
    + subst y.
      have Heq : psi1 = psi0 by eapply binds_mid_eq; eassumption. subst psi1.
      apply (GOk_weaken (C_COk_GOk Hs i)).
      * exact (C_uniq_rm u).
      * intros z p Hz. apply binds_app_3. exact Hz.
    + eapply GO_Var.
      * exact (C_uniq_rm u).
      * exact i.
      * eapply binds_remove_mid; [exact b | exact n].
  - intros; subst; simpl. apply GO_Type. exact (C_uniq_rm u).
  - intros; subst; simpl. eapply GO_App; eauto.
  - (* Abs *)
    intros L P psi psi1 A b l g IH P2 x psi0 P1 s E Hs. subst P. simpl.
    apply (GO_Abs (L := L \u {{x}})).
    + exact (lc_subst_tm _ l (COk_lc Hs)).
    + intros y Hy.
      have Hyx : y <> x by solve_notin.
      rewrite <- (subst_tm_open_var b Hyx (COk_lc Hs)).
      exact (IH y ltac:(solve_notin) (y ~ psi1 ++ P2) x psi0 P1 s eq_refl Hs).
  - (* Pi *)
    intros L P psi psi1 A B g IHA g0 IHB P2 x psi0 P1 s E Hs. subst P. simpl.
    apply (GO_Pi (L := L \u {{x}})).
    + exact (IHA P2 x psi0 P1 s eq_refl Hs).
    + intros y Hy.
      have Hyx : y <> x by solve_notin.
      rewrite <- (subst_tm_open_var B Hyx (COk_lc Hs)).
      exact (IHB y ltac:(solve_notin) (y ~ psi1 ++ P2) x psi0 P1 s eq_refl Hs).
  - intros; subst; simpl. apply GO_Refl. exact (C_uniq_rm u).
  - intros; subst; simpl. apply GO_Transp; eauto.
  - intros P psi psi1 a b psi2 A l g IHa g0 IHb i P2 x psi0 P1 s E Hs. subst P. simpl.
    apply GO_CEq; [exact (lc_subst_tm _ l (COk_lc Hs)) | eauto | eauto | exact i].
  - intros; subst; simpl. apply GO_T; eauto.
  - intros; subst; simpl. apply GO_Box; eauto.
  - intros; subst; simpl. apply GO_Unbox; eauto.
  - intros; subst; simpl. apply GO_Proj1; eauto.
  - intros; subst; simpl. apply GO_Proj2; eauto.
  - intros; subst; simpl. apply GO_SPair; eauto.
  - (* SSigma *)
    intros L P psi psi1 A B g IHA g0 IHB P2 x psi0 P1 s E Hs. subst P. simpl.
    apply (GO_SSigma (L := L \u {{x}})).
    + exact (IHA P2 x psi0 P1 s eq_refl Hs).
    + intros y Hy.
      have Hyx : y <> x by solve_notin.
      rewrite <- (subst_tm_open_var B Hyx (COk_lc Hs)).
      exact (IHB y ltac:(solve_notin) (y ~ psi1 ++ P2) x psi0 P1 s eq_refl Hs).
  - intros; subst; simpl. apply GO_TyUnit. exact (C_uniq_rm u).
  - intros; subst; simpl. apply GO_TmUnit. exact (C_uniq_rm u).
  - intros; subst; simpl. apply GO_Bool. exact (C_uniq_rm u).
  - intros; subst; simpl. apply GO_True. exact (C_uniq_rm u).
  - intros; subst; simpl. apply GO_False. exact (C_uniq_rm u).
  - intros; subst; simpl. apply GO_If; eauto.
  - intros P psi psi1 c h g IH P2 x psi0 P1 s E Hs. subst P.
    apply CO_Leq; [exact h | eapply IH; [reflexivity | exact Hs]].
  - intros P psi psi1 c l n u P2 x psi0 P1 s E Hs. subst P.
    apply CO_NLeq.
    + exact (lc_subst_tm _ l (COk_lc Hs)).
    + exact n.
    + exact (C_uniq_rm u).
Qed.

Lemma GOk_subst : forall P psi c, GOk P psi c -> forall P2 x psi0 P1 s,
  P = P2 ++ (x ~ psi0) ++ P1 -> COk P1 psi psi0 s -> GOk (P2 ++ P1) psi (subst_tm s x c).
Proof. exact (proj1 C_subst_both). Qed.

Lemma GOk_open : forall L P psi psi0 b s,
  (forall x, x \notin L -> GOk ((x ~ psi0) ++ P) psi (open_tm_wrt_tm b (a_Var_f x))) ->
  COk P psi psi0 s -> GOk P psi (open_tm_wrt_tm b s).
Proof.
  intros L P psi psi0 b s H Hs.
  destruct (atom_fresh (L \u fv_tm b)) as [x Hx].
  have Hfv : x \notin fv_tm b by solve_notin.
  have E := subst_tm_intro s Hfv. rewrite E.
  exact (GOk_subst (P2 := nil) (H x ltac:(solve_notin)) eq_refl Hs).
Qed.

Lemma C_inv_GOk_Abs : forall P psi p A a, GOk P psi (a_Abs p A a) ->
  exists L, lc_tm A /\
    (forall x, x \notin L -> GOk ((x ~ p) ++ P) psi (open_tm_wrt_tm a (a_Var_f x))).
Proof. intros. inversion H; subst. eexists. split; eassumption. Qed.

Lemma C_inv_GOk_Box : forall P psi p a, GOk P psi (a_Box p a) -> COk P psi p a.
Proof. intros. inversion H; subst. assumption. Qed.

Lemma C_inv_GOk_SPair : forall P psi p a b, GOk P psi (a_SPair a p b) ->
  COk P psi p a /\ GOk P psi b.
Proof. intros. inversion H; subst. split; assumption. Qed.

Lemma C_GDefEq_both :
  (forall P psi a b, GDefEq P psi a b -> GOk P psi a /\ GOk P psi b) /\
  (forall P psi psi0 a b, CGDefEq P psi psi0 a b -> COk P psi psi0 a /\ COk P psi psi0 b).
Proof.
  apply (C_GDefEq_mut
    (P := fun P psi a b _ => GOk P psi a /\ GOk P psi b)
    (P0 := fun P psi psi0 a b _ => COk P psi psi0 a /\ COk P psi psi0 b)).
  - intros P psi x psi0 u i b. split; eapply GO_Var; eassumption.
  - intros P psi s u. split; apply GO_Type; assumption.
  - intros P psi b a g IH. destruct IH as [? ?]. split; assumption.
  - intros P psi a b b0 g1 IH1 g2 IH2. split; [exact (proj1 IH1) | exact (proj2 IH2)].
  - intros P psi b0 psi0 a0 b1 a1 g IHg c IHc.
    split; apply GO_App; first [exact (proj1 IHg) | exact (proj2 IHg) | exact (proj1 IHc) | exact (proj2 IHc)].
  - intros L P psi psi0 A0 b0 A1 b1 l0 l1 g IH. split.
    + apply (GO_Abs (L := L)); [exact l0 | intros x Hx; exact (proj1 (IH x Hx))].
    + apply (GO_Abs (L := L)); [exact l1 | intros x Hx; exact (proj2 (IH x Hx))].
  - intros L P psi psi0 A0 B0 A1 B1 g IHA g0 IHB. split.
    + apply (GO_Pi (L := L)); [exact (proj1 IHA) | intros x Hx; exact (proj1 (IHB x Hx))].
    + apply (GO_Pi (L := L)); [exact (proj2 IHA) | intros x Hx; exact (proj2 (IHB x Hx))].
  - intros P psi a psi0 b0 a0 b1 A g IHg c IHc. split.
    + exact (GO_App (proj1 IHg) (proj1 IHc)).
    + destruct (C_inv_GOk_Abs (proj2 IHg)) as [L [lA Hb]].
      exact (GOk_open Hb (proj2 IHc)).
  - intros P psi u. split; apply GO_Refl; assumption.
  - intros P psi a0 b0 a1 b1 g IH g0 IH0. split; apply GO_Transp;
      first [exact (proj1 IH) | exact (proj2 IH) | exact (proj1 IH0) | exact (proj2 IH0)].
  - intros P psi psi0 a0 b0 psi1 A0 a1 b1 A1 l0 l1 g IH g0 IH0 i. split.
    + apply GO_CEq; [exact l0 | exact (proj1 IH) | exact (proj1 IH0) | exact i].
    + apply GO_CEq; [exact l1 | exact (proj2 IH) | exact (proj2 IH0) | exact i].
  - intros P psi a0 b0 b1 g IH g0 IH0. split.
    + exact (GO_Transp (proj1 IH) (proj1 IH0)).
    + exact (proj2 IH0).
  - intros P psi psi0 A B g IH. split; apply GO_T;
      first [exact (proj1 IH) | exact (proj2 IH)].
  - intros P psi psi0 a b c IH. split; apply GO_Box;
      first [exact (proj1 IH) | exact (proj2 IH)].
  - intros P psi psi0 a b g IH i. split; apply GO_Unbox; try exact i;
      first [exact (proj1 IH) | exact (proj2 IH)].
  - intros P psi psi0 a b g IH i. split.
    + exact (GO_Unbox (proj1 IH) i).
    + exact (C_COk_GOk (C_inv_GOk_Box (proj2 IH)) i).
  - intros P psi psi0 a0 a1 g IH i. split; apply GO_Proj1; try exact i;
      first [exact (proj1 IH) | exact (proj2 IH)].
  - intros P psi psi0 a0 a1 g IH. split; apply GO_Proj2;
      first [exact (proj1 IH) | exact (proj2 IH)].
  - intros P psi psi0 b a1 a2 g IH i. split.
    + exact (GO_Proj1 (proj1 IH) i).
    + exact (C_COk_GOk (proj1 (C_inv_GOk_SPair (proj2 IH))) i).
  - intros P psi psi0 b a2 a1 g IH. split.
    + exact (GO_Proj2 _ (proj1 IH)).
    + exact (proj2 (C_inv_GOk_SPair (proj2 IH))).
  - intros P psi a0 psi0 b0 a1 b1 c IHc g IH. split; apply GO_SPair;
      first [exact (proj1 IHc) | exact (proj2 IHc) | exact (proj1 IH) | exact (proj2 IH)].
  - intros L P psi psi0 A0 B0 A1 B1 g IHA g0 IHB. split.
    + apply (GO_SSigma (L := L)); [exact (proj1 IHA) | intros x Hx; exact (proj1 (IHB x Hx))].
    + apply (GO_SSigma (L := L)); [exact (proj2 IHA) | intros x Hx; exact (proj2 (IHB x Hx))].
  - intros P psi u. split; apply GO_TyUnit; assumption.
  - intros P psi u. split; apply GO_TmUnit; assumption.
  - intros P psi u. split; apply GO_Bool; assumption.
  - intros P psi u. split; apply GO_True; assumption.
  - intros P psi u. split; apply GO_False; assumption.
  - intros P psi a0 b0 b1 a1 b2 b3 g1 IH1 g2 IH2 g3 IH3. split; apply GO_If;
      first [exact (proj1 IH1) | exact (proj2 IH1) | exact (proj1 IH2) | exact (proj2 IH2)
            | exact (proj1 IH3) | exact (proj2 IH3)].
  - intros P psi a0 b0 b1 b2 b3 g1 IH1 g2 IH2 g3 IH3. split.
    + exact (GO_If (proj1 IH1) (proj1 IH2) (proj1 IH3)).
    + exact (proj2 IH2).
  - intros P psi a0 b0 b1 b3 b2 g1 IH1 g2 IH2 g3 IH3. split.
    + exact (GO_If (proj1 IH1) (proj1 IH2) (proj1 IH3)).
    + exact (proj2 IH3).
  - intros P psi psi0 a b i g IH. split; apply CO_Leq; try exact i;
      first [exact (proj1 IH) | exact (proj2 IH)].
  - intros P psi psi0 a b l0 l1 n u. split; apply CO_NLeq; assumption.
Qed.

Lemma GDefEq_GOk : forall P psi a b, GDefEq P psi a b -> GOk P psi a /\ GOk P psi b.
Proof. exact (proj1 C_GDefEq_both). Qed.
Lemma CGDefEq_COk : forall P psi psi0 a b, CGDefEq P psi psi0 a b ->
  COk P psi psi0 a /\ COk P psi psi0 b.
Proof. exact (proj2 C_GDefEq_both). Qed.

Lemma C_GOk_GDefEq_both :
  (forall P psi a, GOk P psi a -> GDefEq P psi a a) /\
  (forall P psi psi0 a, COk P psi psi0 a -> CGDefEq P psi psi0 a a).
Proof.
  apply (C_GOk_mut
    (P := fun P psi a _ => GDefEq P psi a a)
    (P0 := fun P psi psi0 a _ => CGDefEq P psi psi0 a a)).
  - intros P psi x psi0 u i b. eapply GE_Var; eassumption.
  - intros P psi s u. apply GE_Type; assumption.
  - intros P psi b psi0 a g IH c IHc. apply GE_App; assumption.
  - intros L P psi psi0 A b l g IH. apply (GE_Abs L); assumption.
  - intros L P psi psi0 A B g IHA g0 IHB. apply (GE_Pi L); assumption.
  - intros P psi u. apply GE_Refl; assumption.
  - intros P psi a b g IH g0 IH0. apply GE_Transp; assumption.
  - intros P psi psi0 a b psi1 A l g IH g0 IH0 i. apply GE_CEq; assumption.
  - intros P psi psi0 A g IH. apply GE_T; assumption.
  - intros P psi psi0 a c IHc. apply GE_Box; assumption.
  - intros P psi psi0 a g IH i. apply GE_Unbox; assumption.
  - intros P psi psi0 a g IH i. apply GE_Proj1Cong; assumption.
  - intros P psi psi0 a g IH. apply GE_Proj2Cong; assumption.
  - intros P psi a psi0 b c IHc g IH. apply GE_SPair; assumption.
  - intros L P psi psi0 A B g IHA g0 IHB. apply (GE_SSigma L); assumption.
  - intros P psi u. apply GE_TyUnit; assumption.
  - intros P psi u. apply GE_TmUnit; assumption.
  - intros P psi u. apply GE_Bool; assumption.
  - intros P psi u. apply GE_True; assumption.
  - intros P psi u. apply GE_False; assumption.
  - intros P psi a b0 b1 g IH g0 IH0 g1 IH1. apply GE_If; assumption.
  - intros P psi psi0 a h g IH. apply CGE_Leq; assumption.
  - intros P psi psi0 a l n u. apply CGE_NLeq; assumption.
Qed.

Lemma GOk_GDefEq : forall P psi a, GOk P psi a -> GDefEq P psi a a.
Proof. exact (proj1 C_GOk_GDefEq_both). Qed.
Lemma COk_CGDefEq : forall P psi psi0 a, COk P psi psi0 a -> CGDefEq P psi psi0 a a.
Proof. exact (proj2 C_GOk_GDefEq_both). Qed.

Lemma C_inv_GOk_Pi : forall P psi p A B, GOk P psi (a_Pi p A B) ->
  GOk P psi A /\ exists L,
    (forall x, x \notin L -> GOk ((x ~ p) ++ P) psi (open_tm_wrt_tm B (a_Var_f x))).
Proof. intros. inversion H; subst. split; [assumption|]. eexists. eassumption. Qed.

Lemma C_inv_GOk_SSigma : forall P psi p A B, GOk P psi (a_SSigma p A B) ->
  GOk P psi A /\ exists L,
    (forall x, x \notin L -> GOk ((x ~ p) ++ P) psi (open_tm_wrt_tm B (a_Var_f x))).
Proof. intros. inversion H; subst. split; [assumption|]. eexists. eassumption. Qed.

Lemma C_inv_GOk_App : forall P psi b p a, GOk P psi (a_App b p a) ->
  GOk P psi b /\ COk P psi p a.
Proof. intros. inversion H; subst. split; assumption. Qed.

Lemma C_inv_GOk_CEq : forall P psi p a b q A, GOk P psi (a_CEq p a b q A) ->
  lc_tm A /\ GOk P psi a /\ GOk P psi b /\ p <= psi.
Proof. intros. inversion H; subst. repeat split; assumption. Qed.

Lemma C_inv_GOk_Transp : forall P psi a b, GOk P psi (a_Transp a b) ->
  GOk P psi a /\ GOk P psi b.
Proof. intros. inversion H; subst. split; assumption. Qed.

Lemma C_inv_GOk_T : forall P psi p A, GOk P psi (a_T p A) -> GOk P psi A.
Proof. intros. inversion H; subst. assumption. Qed.

Lemma C_inv_GOk_Unbox : forall P psi p a, GOk P psi (a_Unbox p a) ->
  GOk P psi a /\ p <= psi.
Proof. intros. inversion H; subst. split; assumption. Qed.

Lemma C_inv_GOk_Proj1 : forall P psi p a, GOk P psi (a_Proj1 p a) ->
  GOk P psi a /\ p <= psi.
Proof. intros. inversion H; subst. split; assumption. Qed.

Lemma C_inv_GOk_Proj2 : forall P psi p a, GOk P psi (a_Proj2 p a) -> GOk P psi a.
Proof. intros. inversion H; subst. assumption. Qed.

Lemma C_inv_GOk_If : forall P psi a b0 b1, GOk P psi (a_If a b0 b1) ->
  GOk P psi a /\ GOk P psi b0 /\ GOk P psi b1.
Proof. intros. inversion H; subst. repeat split; assumption. Qed.

Lemma C_Par_COk : forall P psi psi0 b b', Par b b' ->
  (GOk P psi b -> GOk P psi b' /\ GDefEq P psi b b') ->
  COk P psi psi0 b -> COk P psi psi0 b' /\ CGDefEq P psi psi0 b b'.
Proof.
  intros P psi psi0 b b' Hp IH Hc.
  destruct Hc as [P psi psi0 b h g | P psi psi0 b l n u].
  - destruct (IH g) as [g' d]. split; [apply CO_Leq | apply CGE_Leq]; assumption.
  - split; [apply CO_NLeq | apply CGE_NLeq]; try assumption.
    + exact (proj2 (Par_lc Hp)).
    + exact (proj2 (Par_lc Hp)).
Qed.

Lemma GOk_Par : forall a b, Par a b -> forall P psi, GOk P psi a -> GOk P psi b /\ GDefEq P psi a b.
Proof.
  induction 1 as
    [ | | s | x | | | | |
      L p A A' B B' h IHA h0 IHB
    | L p A A' a a' h IHA h0 IHa
    | a a' p b b' h IHa h0 IHb
    | L p A a a' b b' lA h0 IH0 h1 IH1
    | p a a' b b' q A A' h1 IH1 h2 IH2 h3 IH3
    | a a' b b' h IH h0 IH0
    | a a' h IH
    | p A A' h IH
    | p a a' h IH
    | p a a' h IH
    | p a a' h IH
    | L p A A' B B' h IHA h0 IHB
    | a a' p b b' h IH h0 IH0
    | p a a' h IH
    | p a a' h IH
    | p a a' b h IH lb
    | p a b b' la h IH
    | a a' b0 b0' b1 b1' h IH h0 IH0 h1 IH1
    | b0 b0' b1 h IH lb1
    | b0 b1 b1' lb0 h IH ];
    intros P psi Hok.
  all: try (split; [exact Hok | exact (GOk_GDefEq Hok)]).
  - (* Pi *)
    destruct (C_inv_GOk_Pi Hok) as [gA [L1 gB]].
    destruct (IHA P psi gA) as [gA' dA].
    split.
    + apply (GO_Pi (L := L \u L1)); [exact gA' |].
      intros x Hx.
      exact (proj1 (IHB x ltac:(solve_notin) (x ~ p ++ P) psi (gB x ltac:(solve_notin)))).
    + apply (GE_Pi (L \u L1)); [exact dA |].
      intros x Hx.
      exact (proj2 (IHB x ltac:(solve_notin) (x ~ p ++ P) psi (gB x ltac:(solve_notin)))).
  - (* Abs *)
    destruct (C_inv_GOk_Abs Hok) as [L1 [lA' gB]].
    split.
    + apply (GO_Abs (L := L \u L1)); [exact (proj2 (Par_lc h)) |].
      intros x Hx.
      exact (proj1 (IHa x ltac:(solve_notin) (x ~ p ++ P) psi (gB x ltac:(solve_notin)))).
    + apply (GE_Abs (L \u L1)); [exact lA' | exact (proj2 (Par_lc h)) |].
      intros x Hx.
      exact (proj2 (IHa x ltac:(solve_notin) (x ~ p ++ P) psi (gB x ltac:(solve_notin)))).
  - (* App *)
    destruct (C_inv_GOk_App Hok) as [gb cb].
    destruct (IHa P psi gb) as [gb' db].
    destruct (C_Par_COk h0 (IHb P psi) cb) as [cb' db0].
    split; [exact (GO_App gb' cb') | eapply GE_App; [exact db | exact db0]].
  - (* AppAbs *)
    destruct (C_inv_GOk_App Hok) as [gAbs cb].
    destruct (C_inv_GOk_Abs gAbs) as [L1 [lA' gB]].
    destruct (C_Par_COk h1 (IH1 P psi) cb) as [cb' db].
    split.
    + apply (GOk_open (L := L \u L1) (psi0 := p)); [|exact cb'].
      intros x Hx.
      exact (proj1 (IH0 x ltac:(solve_notin) (x ~ p ++ P) psi (gB x ltac:(solve_notin)))).
    + apply (GE_AppAbs P psi (a_Abs p A a) p b a' b' A); [|exact db].
      apply (GE_Abs (L \u L1)); [exact lA | exact lA |].
      intros x Hx.
      exact (proj2 (IH0 x ltac:(solve_notin) (x ~ p ++ P) psi (gB x ltac:(solve_notin)))).
  - (* CEq *)
    destruct (C_inv_GOk_CEq Hok) as [lA' [ga [gb i]]].
    destruct (IH1 P psi ga) as [ga' da]. destruct (IH2 P psi gb) as [gb' db].
    split.
    + exact (GO_CEq _ (proj2 (Par_lc h3)) ga' gb' i).
    + eapply GE_CEq; [exact lA' | exact (proj2 (Par_lc h3)) | exact da | exact db | exact i].
  - (* Transp *)
    destruct (C_inv_GOk_Transp Hok) as [ga gb].
    destruct (IH P psi ga) as [ga' da]. destruct (IH0 P psi gb) as [gb' db].
    split; [exact (GO_Transp ga' gb') | eapply GE_Transp; [exact da | exact db]].
  - (* TranspRefl *)
    destruct (C_inv_GOk_Transp Hok) as [gr ga].
    destruct (IH P psi ga) as [ga' da].
    split; [exact ga' |].
    eapply GE_TranspRefl; [exact (GE_Refl P psi (GOk_uniq gr)) | exact da].
  - (* T *)
    destruct (IH P psi (C_inv_GOk_T Hok)) as [gA' dA].
    split; [exact (GO_T _ gA') | eapply GE_T; exact dA].
  - (* Box *)
    destruct (C_Par_COk h (IH P psi) (C_inv_GOk_Box Hok)) as [c' d].
    split; [exact (GO_Box c') | eapply GE_Box; exact d].
  - (* Unbox *)
    destruct (C_inv_GOk_Unbox Hok) as [ga i].
    destruct (IH P psi ga) as [ga' da].
    split; [exact (GO_Unbox ga' i) | eapply GE_Unbox; [exact da | exact i]].
  - (* UnboxBox *)
    destruct (C_inv_GOk_Unbox Hok) as [gbx i].
    destruct (IH P psi (C_COk_GOk (C_inv_GOk_Box gbx) i)) as [ga' da].
    split; [exact ga' |].
    eapply GE_UnboxBox; [eapply GE_Box; eapply CGE_Leq; [exact i | exact da] | exact i].
  - (* SSigma *)
    destruct (C_inv_GOk_SSigma Hok) as [gA [L1 gB]].
    destruct (IHA P psi gA) as [gA' dA].
    split.
    + apply (GO_SSigma (L := L \u L1)); [exact gA' |].
      intros x Hx.
      exact (proj1 (IHB x ltac:(solve_notin) (x ~ p ++ P) psi (gB x ltac:(solve_notin)))).
    + apply (GE_SSigma (L \u L1)); [exact dA |].
      intros x Hx.
      exact (proj2 (IHB x ltac:(solve_notin) (x ~ p ++ P) psi (gB x ltac:(solve_notin)))).
  - (* SPair *)
    destruct (C_inv_GOk_SPair Hok) as [ca gb].
    destruct (C_Par_COk h (IH P psi) ca) as [ca' da].
    destruct (IH0 P psi gb) as [gb' db].
    split; [exact (GO_SPair ca' gb') | eapply GE_SPair; [exact da | exact db]].
  - (* Proj1 *)
    destruct (C_inv_GOk_Proj1 Hok) as [ga i].
    destruct (IH P psi ga) as [ga' da].
    split; [exact (GO_Proj1 ga' i) | eapply GE_Proj1Cong; [exact da | exact i]].
  - (* Proj2 *)
    destruct (IH P psi (C_inv_GOk_Proj2 Hok)) as [ga' da].
    split; [exact (GO_Proj2 _ ga') | eapply GE_Proj2Cong; exact da].
  - (* Proj1Beta *)
    destruct (C_inv_GOk_Proj1 Hok) as [gsp i].
    destruct (C_inv_GOk_SPair gsp) as [ca gb].
    destruct (IH P psi (C_COk_GOk ca i)) as [ga' da].
    split; [exact ga' |].
    eapply GE_Proj1Beta; [eapply GE_SPair; [eapply CGE_Leq; [exact i | exact da] | exact (GOk_GDefEq gb)] | exact i].
  - (* Proj2Beta *)
    pose proof (C_inv_GOk_Proj2 Hok) as gsp.
    destruct (C_inv_GOk_SPair gsp) as [ca gb].
    destruct (IH P psi gb) as [gb' db].
    split; [exact gb' |].
    eapply GE_Proj2Beta; eapply GE_SPair; [exact (COk_CGDefEq ca) | exact db].
  - (* If *)
    destruct (C_inv_GOk_If Hok) as [ga [g0 g1]].
    destruct (IH P psi ga) as [ga' da]. destruct (IH0 P psi g0) as [g0' d0].
    destruct (IH1 P psi g1) as [g1' d1].
    split; [exact (GO_If ga' g0' g1') | eapply GE_If; [exact da | exact d0 | exact d1]].
  - (* IfTrue *)
    destruct (C_inv_GOk_If Hok) as [ga [g0 g1]].
    destruct (IH P psi g0) as [g0' d0].
    split; [exact g0' |].
    eapply GE_IfTrue; [exact (GE_True P psi (GOk_uniq ga)) | exact d0 | exact (GOk_GDefEq g1)].
  - (* IfFalse *)
    destruct (C_inv_GOk_If Hok) as [ga [g0 g1]].
    destruct (IH P psi g1) as [g1' d1].
    split; [exact g1' |].
    eapply GE_IfFalse; [exact (GE_False P psi (GOk_uniq ga)) | exact (GOk_GDefEq g0) | exact d1].
Qed.

Lemma GOk_ParStar : forall a b, ParStar a b -> forall P psi, GOk P psi a -> GOk P psi b /\ GDefEq P psi a b.
Proof.
  induction 1 as [a l | a b c h hs IH]; intros P psi Hok.
  - split; [exact Hok | exact (GOk_GDefEq Hok)].
  - destruct (GOk_Par h Hok) as [gb db].
    destruct (IH P psi gb) as [gc dc].
    split; [exact gc | eapply GE_Trans; [exact db | exact dc]].
Qed.

(* ======== M_E1 ======== *)

Lemma erase_open_rec : forall t u k psi,
  erase psi (open_tm_wrt_tm_rec k u t) = open_tm_wrt_tm_rec k (erase psi u) (erase psi t).
Proof.
  induction t; intros u k g; simpl; auto;
    try (rewrite ?IHt ?IHt1 ?IHt2 ?IHt3; reflexivity).
  all: try (destruct (psi <= g); rewrite ?IHt ?IHt1 ?IHt2; reflexivity).
  destruct (lt_eq_lt_dec n k) as [[|]|]; reflexivity.
Qed.

Lemma erase_open : forall psi t u,
  erase psi (open_tm_wrt_tm t u) = open_tm_wrt_tm (erase psi t) (erase psi u).
Proof.
  intros. unfold open_tm_wrt_tm. apply erase_open_rec.
Qed.

Lemma erase_subst : forall psi t s x,
  erase psi (subst_tm s x t) = subst_tm (erase psi s) x (erase psi t).
Proof.
  intros psi t s x. induction t; simpl; auto;
    try (rewrite ?IHt ?IHt1 ?IHt2 ?IHt3; reflexivity).
  all: try (destruct (psi0 <= psi); rewrite ?IHt ?IHt1 ?IHt2; reflexivity).
  destruct (x0 == x); reflexivity.
Qed.

Lemma erase_shape : forall psi t, shape (erase psi t) = shape t.
Proof.
  intros psi t. destruct t; simpl; try reflexivity.
Qed.

Lemma erase_lc : forall psi a, lc_tm a -> lc_tm (erase psi a).
Proof.
  intros psi a H. induction H; simpl;
    try (econstructor; eauto; fail).
  all: try (constructor; auto; destruct (psi0 <= psi); auto; constructor; fail).
  all: try (constructor; [auto|]; intros x;
    match goal with Hx : forall x, lc_tm (erase _ (open_tm_wrt_tm _ _)) |- _ =>
      specialize (Hx x); rewrite erase_open in Hx; simpl in Hx; exact Hx end).
  constructor; [constructor|]. intros x.
  match goal with Hx : forall x, lc_tm (erase _ (open_tm_wrt_tm _ _)) |- _ =>
      specialize (Hx x); rewrite erase_open in Hx; simpl in Hx; exact Hx end.
Qed.

Lemma erase_Pi_inv : forall psi t p X Y, erase psi t = a_Pi p X Y ->
  exists A B, t = a_Pi p A B /\ erase psi A = X /\ erase psi B = Y.
Proof.
  intros psi t p X Y H. destruct t; simpl in H; try discriminate;
    try (destruct (_ <= psi); discriminate).
  inversion H; subst. eauto.
Qed.

Lemma erase_SSigma_inv : forall psi t p X Y, erase psi t = a_SSigma p X Y ->
  exists A B, t = a_SSigma p A B /\ erase psi A = X /\ erase psi B = Y.
Proof.
  intros psi t p X Y H. destruct t; simpl in H; try discriminate;
    try (destruct (_ <= psi); discriminate).
  inversion H; subst. eauto.
Qed.

Lemma erase_T_inv : forall psi t p X, erase psi t = a_T p X ->
  exists A, t = a_T p A /\ erase psi A = X.
Proof.
  intros psi t p X H. destruct t; simpl in H; try discriminate;
    try (destruct (_ <= psi); discriminate).
  inversion H; subst. eauto.
Qed.

Lemma erase_CEq_inv : forall psi t p X Y q Z, erase psi t = a_CEq p X Y q Z ->
  exists a b A, t = a_CEq p a b q A /\ erase psi a = X /\ erase psi b = Y.
Proof.
  intros psi t p X Y q Z H. destruct t; simpl in H; try discriminate;
    try (destruct (_ <= psi); discriminate).
  inversion H; subst. exists t1, t2, t3. repeat split.
Qed.

Scheme E1_GOk_ind := Induction for GOk Sort Prop
  with E1_COk_ind := Induction for COk Sort Prop.
Combined Scheme E1_GOk_mut from E1_GOk_ind, E1_COk_ind.

Lemma E1_fv_erase_open : forall psi b y,
  fv_tm (erase psi b) [<=] fv_tm (erase psi (open_tm_wrt_tm b (a_Var_f y))).
Proof.
  intros. rewrite erase_open. simpl. apply fv_open_lower.
Qed.

Ltac E1_leaf :=
  match goal with
  | |- _ \notin fv_tm (if ?c then _ else _) =>
      destruct c eqn:E1_E; simpl; [ try solve [eauto] | apply notin_empty_1 ]
  | |- _ \notin union _ _ => apply notin_union; E1_leaf
  | |- _ \notin empty => apply notin_empty_1
  | _ => solve [eauto]
  end.

Lemma E1_binder : forall L P psi psi0 b x psi1,
  (forall y, y \notin L -> forall x psi1, binds x psi1 ((y ~ psi0) ++ P) -> ~ (psi1 <= psi) ->
     x \notin fv_tm (erase psi (open_tm_wrt_tm b (a_Var_f y)))) ->
  binds x psi1 P -> ~ (psi1 <= psi) -> x \notin fv_tm (erase psi b).
Proof.
  intros L P psi psi0 b x psi1 IH hb hn.
  pick_fresh y. assert (y <> x) by (intro; subst; auto).
  assert (Hb : binds x psi1 ((y ~ psi0) ++ P)) by (apply binds_app_iff; auto).
  specialize (IH y ltac:(auto) x psi1 Hb hn).
  intro h. apply IH. eapply E1_fv_erase_open. exact h.
Qed.

Lemma E1_irrel_mut :
  (forall P psi c, GOk P psi c ->
    forall x psi0, binds x psi0 P -> ~ (psi0 <= psi) -> x \notin fv_tm (erase psi c)) /\
  (forall P psi psi1 c, COk P psi psi1 c ->
    forall x psi0, binds x psi0 P -> ~ (psi0 <= psi) -> psi1 <= psi -> x \notin fv_tm (erase psi c)).
Proof.
  apply E1_GOk_mut.
  - intros P psi y psi1 u le b x psi0 hb hn. simpl.
    apply notin_singleton. intro; subst.
    pose proof (binds_unique _ _ _ _ _ b hb u). subst. contradiction.
  - intros; simpl; apply notin_empty_1.
  - intros P psi b psi0 a _ IH1 _ IH2 x psi1 hb hn. simpl.
    apply notin_union; [eauto|].
    destruct (psi0 <= psi) eqn:E.
    + eapply IH2; eauto.
    + simpl. apply notin_empty_1.
  - intros L P psi psi0 A b hA _ IH x psi1 hb hn. simpl.
    apply notin_union; [apply notin_empty_1|].
    eapply E1_binder; eauto.
  - intros L P psi psi0 A B _ IH1 _ IH2 x psi1 hb hn. simpl.
    apply notin_union; [eauto|].
    eapply E1_binder; eauto.
  - intros; simpl; apply notin_empty_1.
  - intros P psi a b _ IH1 _ IH2 x psi1 hb hn. simpl. apply notin_union; eauto.
  - intros P psi psi0 a b psi1 A _ _ IH1 _ IH2 _ x psi2 hb hn. simpl.
    apply notin_union; [eauto|]. apply notin_union; [eauto|]. apply notin_empty_1.
  - intros P psi psi0 A _ IH x psi1 hb hn. simpl. eauto.
  - intros P psi psi0 a _ IH x psi1 hb hn. simpl.
    destruct (psi0 <= psi) eqn:E.
    + eapply IH; eauto.
    + simpl. apply notin_empty_1.
  - intros P psi psi0 a _ IH _ x psi1 hb hn. simpl. eauto.
  - intros P psi psi0 a _ IH _ x psi1 hb hn. simpl. eauto.
  - intros P psi psi0 a _ IH x psi1 hb hn. simpl. eauto.
  - intros P psi a psi0 b _ IH1 _ IH2 x psi1 hb hn. simpl.
    apply notin_union; [|eauto].
    destruct (psi0 <= psi) eqn:E.
    + eapply IH1; eauto.
    + simpl. apply notin_empty_1.
  - intros L P psi psi0 A B _ IH1 _ IH2 x psi1 hb hn. simpl.
    apply notin_union; [eauto|].
    eapply E1_binder; eauto.
  - intros; simpl; apply notin_empty_1.
  - intros; simpl; apply notin_empty_1.
  - intros; simpl; apply notin_empty_1.
  - intros; simpl; apply notin_empty_1.
  - intros; simpl; apply notin_empty_1.
  - intros P psi a b0 b1 _ IH1 _ IH2 _ IH3 x psi1 hb hn. simpl.
    apply notin_union; [eauto|]. apply notin_union; eauto.
  - intros P psi psi0 a le _ IH x psi1 hb hn _. eauto.
  - intros P psi psi0 a _ hn u x psi1 hb hn1 le. contradiction.
Qed.

Lemma erase_irrel : forall P psi c, GOk P psi c ->
  forall x psi0, binds x psi0 P -> ~ (psi0 <= psi) -> x \notin fv_tm (erase psi c).
Proof. exact (proj1 E1_irrel_mut). Qed.

Lemma erase_open_irrel : forall L P psi psi0 b,
  (forall x, x \notin L -> GOk ((x ~ psi0) ++ P) psi (open_tm_wrt_tm b (a_Var_f x))) ->
  ~ (psi0 <= psi) ->
  forall d1 d2, open_tm_wrt_tm (erase psi b) d1 = open_tm_wrt_tm (erase psi b) d2.
Proof.
  intros L P psi psi0 b H hn d1 d2.
  pick_fresh x.
  assert (Hx : x \notin fv_tm (erase psi (open_tm_wrt_tm b (a_Var_f x)))).
  { eapply erase_irrel; [apply H; auto| |exact hn]. apply binds_app_iff. left. apply binds_one_iff. auto. }
  assert (Hy : x \notin fv_tm (erase psi b)).
  { intro h. apply Hx. apply E1_fv_erase_open. exact h. }
  rewrite erase_open in Hx. simpl in Hx.
  rewrite (subst_tm_intro d1 Hy).
  rewrite (subst_tm_intro d2 Hy).
  rewrite (subst_tm_fresh d1 Hx). rewrite (subst_tm_fresh d2 Hx). reflexivity.
Qed.

Lemma E1_COk_cond : forall P psi p b b', COk P psi p b ->
  (GOk P psi b -> Par (erase psi b) (erase psi b')) ->
  Par (if p <= psi then erase psi b else dummy) (if p <= psi then erase psi b' else dummy).
Proof.
  intros P psi p b b' H IH.
  destruct (p <= psi) eqn:E.
  - inversion H; subst; [apply IH; auto | rewrite E in H1; contradiction H1; auto].
  - unfold dummy. constructor.
Qed.

Lemma E1_COk_cond_lc : forall P psi p b, COk P psi p b ->
  lc_tm (if p <= psi then erase psi b else dummy).
Proof.
  intros P psi p b H. apply COk_lc in H.
  destruct (p <= psi).
  - apply erase_lc; auto.
  - unfold dummy; constructor.
Qed.

Lemma E1_COk_true : forall P psi p b, COk P psi p b -> p <= psi -> GOk P psi b.
Proof.
  intros P psi p b H E. inversion H; subst; auto. contradiction.
Qed.

Lemma E1_true : forall (p g : grade), is_true (p <= g) -> (p <= g) = true.
Proof. intros p g H. exact H. Qed.

Lemma E1_body : forall L L0 P g p B B',
  (forall x, x \notin L -> forall P psi, GOk P psi (open_tm_wrt_tm B (a_Var_f x)) ->
     Par (erase psi (open_tm_wrt_tm B (a_Var_f x))) (erase psi (open_tm_wrt_tm B' (a_Var_f x)))) ->
  (forall x, x \notin L0 -> GOk ((x ~ p) ++ P) g (open_tm_wrt_tm B (a_Var_f x))) ->
  forall x, x \notin L \u L0 ->
    Par (open_tm_wrt_tm (erase g B) (a_Var_f x)) (open_tm_wrt_tm (erase g B') (a_Var_f x)).
Proof.
  intros L L0 P g p B B' IH HG x Hx.
  assert (Hx1 : x \notin L) by fsetdec. assert (Hx2 : x \notin L0) by fsetdec.
  pose proof (IH x Hx1 _ _ (HG x Hx2)) as h.
  rewrite !erase_open in h. simpl in h. exact h.
Qed.

Lemma Par_erase : forall a b, Par a b -> forall P psi, GOk P psi a ->
  Par (erase psi a) (erase psi b).
Proof.
  intros a b H. induction H as
   [ | | | | | | | |
     L p A A' B B' HA IHA HB IHB
   | L p A A' a a' HA IHA Hb IHb
   | a a' p b b' Ha IHa Hb IHb
   | L p A a a' b b' hlc Ha IHa Hb IHb
   | p a a' b b' q A A' Ha IHa Hb IHb HA IHA
   | a a' b b' Ha IHa Hb IHb
   | a a' Ha IHa
   | p A A' H IH
   | p a a' H IH
   | p a a' H IH
   | p a a' H IH
   | L p A A' B B' HA IHA HB IHB
   | a a' p b b' Ha IHa Hb IHb
   | p a a' H IH
   | p a a' H IH
   | p a a' b H IH hb
   | p a b b' ha H IH
   | a a' b0 b0' b1 b1' Ha IHa H0 IH0 H1 IH1
   | b0 b0' b1 H IH hb
   | b0 b1 b1' hb H IH ];
   intros P g HG; simpl; try (constructor; fail).
  - (* Pi *)
    inversion HG; subst.
    eapply Par_Pi with (L := L \u L0); [eauto|].
    eapply E1_body; eauto.
  - (* Abs *)
    inversion HG; subst.
    eapply Par_Abs with (L := L \u L0); [constructor|].
    eapply E1_body; eauto.
  - (* App *)
    inversion HG; subst.
    constructor; [eauto|]. eapply E1_COk_cond; eauto.
  - (* AppAbs *)
    inversion HG; subst. inversion H3; subst.
    rename H5 into Hcok. rename H7 into Hab.
    assert (Hb' : Par (if p <= g then erase g b else dummy) (if p <= g then erase g b' else dummy))
      by (eapply E1_COk_cond; eauto).
    assert (Heq : open_tm_wrt_tm (erase g a') (if p <= g then erase g b' else dummy)
                  = open_tm_wrt_tm (erase g a') (erase g b')).
    { destruct (p <= g) eqn:E; [reflexivity|].
      eapply erase_open_irrel with (L := L \u L0) (P := P) (psi0 := p).
      - intros x Hx. assert (Hx1 : x \notin L) by fsetdec. assert (Hx2 : x \notin L0) by fsetdec.
        apply (GOk_Par (Ha x Hx1) (Hab x Hx2)).
      - rewrite E. auto. }
    rewrite erase_open -Heq.
    eapply Par_AppAbs with (L := L \u L0); [constructor| |exact Hb'].
    eapply E1_body; eauto.
  - (* CEq *)
    inversion HG; subst. constructor; eauto. constructor.
  - (* Transp *)
    inversion HG; subst. constructor; eauto.
  - (* TranspRefl *)
    inversion HG; subst. constructor; eauto.
  - inversion HG; subst. constructor; eauto.
  - inversion HG; subst. constructor. eapply E1_COk_cond; eauto.
  - inversion HG; subst. constructor; eauto.
  - (* UnboxBox *)
    inversion HG; subst. inversion H4; subst.
    rewrite (E1_true H5).
    constructor. apply (IH P g). eapply E1_COk_true; eauto.
  - (* SSigma *)
    inversion HG; subst.
    eapply Par_SSigma with (L := L \u L0); [eauto|].
    eapply E1_body; eauto.
  - (* SPair *)
    inversion HG; subst.
    constructor; [|eauto]. eapply E1_COk_cond; eauto.
  - inversion HG; subst. constructor; eauto.
  - inversion HG; subst. constructor; eauto.
  - (* Proj1Beta *)
    inversion HG; subst. inversion H4; subst.
    rewrite (E1_true H5).
    constructor; [|apply erase_lc; eapply GOk_lc; eauto].
    apply (IH P g). eapply E1_COk_true; eauto.
  - (* Proj2Beta *)
    inversion HG; subst. inversion H3; subst.
    constructor; [eapply E1_COk_cond_lc; eauto | eauto].
  - inversion HG; subst. constructor; eauto.
  - inversion HG; subst. constructor; [eauto|].
    apply erase_lc. eauto using GOk_lc.
  - inversion HG; subst. constructor; [apply erase_lc; eauto using GOk_lc | eauto].
Qed.

Lemma ParStar_erase : forall a b, ParStar a b -> forall P psi, GOk P psi a ->
  ParStar (erase psi a) (erase psi b).
Proof.
  intros a b H. induction H; intros P g HG.
  - constructor. apply erase_lc. exact H.
  - econstructor.
    + eapply Par_erase; eauto.
    + apply (IHParStar P g). eapply GOk_Par; eauto.
Qed.


(* ======== M_E2 ======== *)

Scheme E2_GOk_ind2 := Induction for GOk Sort Prop
with E2_COk_ind2 := Induction for COk Sort Prop.
Combined Scheme E2_GOk_mut from E2_GOk_ind2, E2_COk_ind2.

Lemma E2_fv_erase : forall psi t, fv_tm (erase psi t) [<=] fv_tm t.
Proof.
  intros psi t. induction t; simpl; try fsetdec;
    try (destruct (_ <= psi); simpl; fsetdec).
Qed.

Lemma E2_open_inj_rec : forall s t k z, z \notin fv_tm s -> z \notin fv_tm t ->
  open_tm_wrt_tm_rec k (a_Var_f z) s = open_tm_wrt_tm_rec k (a_Var_f z) t -> s = t.
Proof.
  induction s; intros t k z Hs Ht H; destruct t; simpl in *;
    repeat match goal with
    | H : context [lt_eq_lt_dec ?a ?b] |- _ => destruct (lt_eq_lt_dec a b) as [[?|?]|?]
    end;
    try discriminate; try reflexivity;
    try (injection H; intros; subst; f_equal; eauto; fail);
    try (subst; reflexivity); try (injection H; intros; f_equal; lia);
    try (injection H; intros; subst; exfalso; fsetdec).
Qed.

Lemma E2_open_inj : forall s t z, z \notin fv_tm s -> z \notin fv_tm t ->
  open_tm_wrt_tm s (a_Var_f z) = open_tm_wrt_tm t (a_Var_f z) -> s = t.
Proof. intros. eapply E2_open_inj_rec; eauto. Qed.

Lemma E2_erase_Abs_inv : forall psi t p X Y, erase psi t = a_Abs p X Y ->
  exists A h, t = a_Abs p A h /\ X = dummy /\ erase psi h = Y.
Proof.
  intros psi t p X Y H. destruct t; simpl in H; try discriminate.
  injection H; intros; subst. eauto.
Qed.

Lemma E2_erase_Box_inv : forall psi t p X, erase psi t = a_Box p X ->
  exists a, t = a_Box p a /\ X = (if p <= psi then erase psi a else dummy).
Proof.
  intros psi t p X H. destruct t; simpl in H; try discriminate.
  injection H; intros; subst. eauto.
Qed.

Lemma E2_erase_SPair_inv : forall psi t p X Y, erase psi t = a_SPair X p Y ->
  exists a b, t = a_SPair a p b /\ X = (if p <= psi then erase psi a else dummy)
    /\ Y = erase psi b.
Proof.
  intros psi t p X Y H. destruct t; simpl in H; try discriminate.
  injection H; intros; subst. eauto.
Qed.

Lemma E2_erase_Refl_inv : forall psi t, erase psi t = a_Refl -> t = a_Refl.
Proof. intros psi t H. destruct t; simpl in H; try discriminate. reflexivity. Qed.
Lemma E2_erase_True_inv : forall psi t, erase psi t = a_True -> t = a_True.
Proof. intros psi t H. destruct t; simpl in H; try discriminate. reflexivity. Qed.
Lemma E2_erase_False_inv : forall psi t, erase psi t = a_False -> t = a_False.
Proof. intros psi t H. destruct t; simpl in H; try discriminate. reflexivity. Qed.

Lemma E2_Par_dummy_inv : forall u, Par dummy u -> u = dummy.
Proof. intros u H. inversion H; reflexivity. Qed.

(* lifting a binder body *)
Lemma E2_lift_body : forall psi B B'' L L',
  (forall x, x \notin L -> forall u, Par (erase psi (open_tm_wrt_tm B (a_Var_f x))) u ->
     exists w, Par (open_tm_wrt_tm B (a_Var_f x)) w /\ erase psi w = u) ->
  (forall x, x \notin L' -> Par (open_tm_wrt_tm (erase psi B) (a_Var_f x)) (open_tm_wrt_tm B'' (a_Var_f x))) ->
  exists wb, (forall y, Par (open_tm_wrt_tm B (a_Var_f y)) (open_tm_wrt_tm wb (a_Var_f y)))
    /\ erase psi wb = B''.
Proof.
  intros psi B B'' L L' IH Hp.
  destruct (atom_fresh (L \u L' \u fv_tm B \u fv_tm B'')) as [x Hx].
  assert (HxL : x \notin L) by fsetdec.
  assert (HxL' : x \notin L') by fsetdec.
  assert (HxB : x \notin fv_tm B) by fsetdec.
  assert (HxB' : x \notin fv_tm B'') by fsetdec.
  specialize (Hp x HxL').
  assert (Hp' : Par (erase psi (open_tm_wrt_tm B (a_Var_f x))) (open_tm_wrt_tm B'' (a_Var_f x)))
    by (rewrite erase_open; exact Hp).
  destruct (IH x HxL _ Hp') as [w [Hw1 Hw2]].
  destruct (Par_lc Hw1) as [_ lcw].
  destruct (close_exists x lcw) as [wb [Hwb1 [Hwb2 Hwb3]]].
  exists wb. split.
  - intros y. 
    rewrite (subst_tm_intro (a_Var_f y) HxB).
    rewrite (subst_tm_intro (a_Var_f y) Hwb1).
    apply Par_subst; [|constructor].
    rewrite Hwb2. exact Hw1.
  - apply E2_open_inj with (z := x).
    + pose proof (E2_fv_erase (psi:=psi) (t:=wb)). fsetdec.
    + exact HxB'.
    + transitivity (erase psi (open_tm_wrt_tm wb (a_Var_f x))); [rewrite erase_open; reflexivity|].
      rewrite Hwb2. exact Hw2.
Qed.

Lemma E2_notle : forall p psi : grade, (p <= psi) = false -> ~ (p <= psi).
Proof. intros p psi H H'. rewrite H in H'. discriminate. Qed.

Lemma E2_lift_both :
  (forall P psi a, GOk P psi a -> forall u, Par (erase psi a) u ->
     exists b, Par a b /\ erase psi b = u) /\
  (forall P psi psi0 a, COk P psi psi0 a -> psi0 <= psi -> forall u, Par (erase psi a) u ->
     exists b, Par a b /\ erase psi b = u).
Proof.
  apply (E2_GOk_mut
    (P := fun P psi a _ => forall u, Par (erase psi a) u -> exists b, Par a b /\ erase psi b = u)
    (P0 := fun P psi psi0 a _ => psi0 <= psi -> forall u, Par (erase psi a) u ->
       exists b, Par a b /\ erase psi b = u)).
  - (* Var *) intros P psi x psi0 _ _ _ u Hu. simpl in Hu. inversion Hu; subst.
    exists (a_Var_f x). split; constructor.
  - (* Type *) intros P psi s _ u Hu. simpl in Hu. inversion Hu; subst.
    exists (a_Type s). split; constructor.
  - (* App *) intros P psi b p a Gb IHb Ca IHa u Hu. simpl in Hu. inversion Hu; subst.
    + destruct (IHb _ H3) as [b1 [Pb1 Eb1]].
      destruct (Sumbool.sumbool_of_bool (p <= psi)) as [Ep|Ep].
      * rewrite Ep in H4. destruct (IHa Ep _ H4) as [a1 [Pa1 Ea1]].
        exists (a_App b1 p a1). split; [constructor; assumption|].
        simpl. rewrite Ep. congruence.
      * rewrite Ep in H4. rewrite (E2_Par_dummy_inv H4).
        exists (a_App b1 p a). split.
        { constructor; [assumption|]. apply Par_refl. exact (COk_lc Ca). }
        { simpl. rewrite Ep. congruence. }
    + symmetry in H. destruct (E2_erase_Abs_inv H) as [A1 [h [Hb [HA Eh]]]].
      subst A b. 
      inversion Gb; subst.
      assert (Pabs : Par (erase psi (a_Abs p A1 h)) (a_Abs p dummy a')).
      { simpl. eapply Par_Abs; [constructor|exact H4]. }
      destruct (IHb _ Pabs) as [bb [Pb Eb]].
      destruct (E2_erase_Abs_inv Eb) as [A2 [h2 [-> [_ Eh2]]]].
      inversion Pb; subst.
      destruct (Sumbool.sumbool_of_bool (p <= psi)) as [Ep|Ep].
      * rewrite Ep in H5. destruct (IHa Ep _ H5) as [a1 [Pa1 Ea1]].
        exists (open_tm_wrt_tm h2 a1). split.
        { eapply Par_AppAbs; eassumption. }
        { rewrite erase_open. subst. reflexivity. }
      * rewrite Ep in H5. rewrite (E2_Par_dummy_inv H5).
        exists (open_tm_wrt_tm h2 a). split.
        { eapply Par_AppAbs; try eassumption. apply Par_refl. exact (COk_lc Ca). }
        { rewrite erase_open.
          eapply (erase_open_irrel (L := L0 \u L1) (P := P)); [|apply E2_notle; exact Ep].
          intros x Hx.
          destruct (GOk_Par (H11 x ltac:(fsetdec)) (H9 x ltac:(fsetdec))) as [G _]. exact G. }
  - (* Abs *) intros L P psi p A b0 lcA Gb IH u Hu. simpl in Hu. inversion Hu; subst.
    rename H3 into HA. rewrite (E2_Par_dummy_inv HA).
    destruct (E2_lift_body (psi:=psi) (B:=b0) (L:=L) IH H4) as [wb [Pwb Ewb]].
    exists (a_Abs p A wb). split.
    + eapply (Par_Abs (L := empty)); [apply Par_refl; exact lcA|intros; apply Pwb].
    + simpl. rewrite Ewb. reflexivity.
  - (* Pi *) intros L P psi p A B GA IHA GB IHB u Hu. simpl in Hu. inversion Hu; subst.
    destruct (IHA _ H3) as [a1 [Pa1 Ea1]].
    destruct (E2_lift_body (psi:=psi) (B:=B) (L:=L) IHB H4) as [wb [Pwb Ewb]].
    exists (a_Pi p a1 wb). split.
    + eapply (Par_Pi (L := empty)); [exact Pa1|intros; apply Pwb].
    + simpl. rewrite Ewb Ea1. reflexivity.
  - (* Refl *) intros P psi _ u Hu. simpl in Hu. inversion Hu; subst.
    exists a_Refl. split; constructor.
  - (* Transp *) intros P psi a b Ga IHa Gb IHb u Hu. simpl in Hu. inversion Hu; subst.
    + destruct (IHa _ H1) as [a1 [Pa1 Ea1]]. destruct (IHb _ H3) as [b1 [Pb1 Eb1]].
      exists (a_Transp a1 b1). split; [constructor; assumption|].
      simpl. rewrite Ea1 Eb1. reflexivity.
    + symmetry in H. pose proof (E2_erase_Refl_inv H). subst a.
      destruct (IHb _ H2) as [b1 [Pb1 Eb1]].
      exists b1. split; [constructor; assumption|assumption].
  - (* CEq *) intros P psi p a b q A lcA Ga IHa Gb IHb le u Hu. simpl in Hu. inversion Hu; subst.
    destruct (IHa _ H5) as [a1 [Pa1 Ea1]]. destruct (IHb _ H6) as [b1 [Pb1 Eb1]].
    rewrite (E2_Par_dummy_inv H7).
    exists (a_CEq p a1 b1 q A). split.
    + constructor; [assumption|assumption|apply Par_refl; exact lcA].
    + simpl. rewrite Ea1 Eb1. reflexivity.
  - (* T *) intros P psi p A GA IHA u Hu. simpl in Hu. inversion Hu; subst.
    destruct (IHA _ H2) as [a1 [Pa1 Ea1]].
    exists (a_T p a1). split; [constructor; assumption|].
    simpl. rewrite Ea1. reflexivity.
  - (* Box *) intros P psi p a Ca IHa u Hu. simpl in Hu. inversion Hu; subst.
    destruct (Sumbool.sumbool_of_bool (p <= psi)) as [Ep|Ep].
    + rewrite Ep in H2. destruct (IHa Ep _ H2) as [a1 [Pa1 Ea1]].
      exists (a_Box p a1). split; [constructor; assumption|].
      simpl. rewrite Ep Ea1. reflexivity.
    + rewrite Ep in H2. rewrite (E2_Par_dummy_inv H2).
      exists (a_Box p a). split.
      * constructor. apply Par_refl. exact (COk_lc Ca).
      * simpl. rewrite Ep. reflexivity.
  - (* Unbox *) intros P psi p a Ga IHa le u Hu. simpl in Hu. inversion Hu; subst.
    + destruct (IHa _ H2) as [a1 [Pa1 Ea1]].
      exists (a_Unbox p a1). split; [constructor; assumption|].
      simpl. rewrite Ea1. reflexivity.
    + symmetry in H1. destruct (E2_erase_Box_inv H1) as [a1 [-> Ha0]].
      rewrite le in Ha0. subst a0.
      destruct (IHa (a_Box p u) ltac:(simpl; rewrite le; constructor; assumption))
        as [bb [Pb Eb]].
      destruct (E2_erase_Box_inv Eb) as [b1 [-> Hb1]].
      rewrite le in Hb1. inversion Pb; subst.
      exists b1. split; [constructor; assumption|]. first [reflexivity|exact Hb1|(symmetry; exact Hb1)].
  - (* Proj1 *) intros P psi p a Ga IHa le u Hu. simpl in Hu. inversion Hu; subst.
    + destruct (IHa _ H2) as [a1 [Pa1 Ea1]].
      exists (a_Proj1 p a1). split; [constructor; assumption|].
      simpl. rewrite Ea1. reflexivity.
    + symmetry in H0. destruct (E2_erase_SPair_inv H0) as [a1 [b1 [-> [Ha0 Hb]]]].
      rewrite le in Ha0. subst a0 b.
      destruct (IHa (a_SPair u p (erase psi b1)) ltac:(simpl; rewrite le; constructor;
        [assumption|apply Par_refl; assumption])) as [bb [Pb Eb]].
      destruct (E2_erase_SPair_inv Eb) as [c [d [-> [Hc Hd]]]].
      rewrite le in Hc. inversion Pb; subst.
      pose proof (GOk_lc Ga) as lcs. inversion lcs; subst.
      exists c. split; [constructor; assumption|]. first [reflexivity|exact Hc|(symmetry; exact Hc)].
  - (* Proj2 *) intros P psi p a Ga IHa u Hu. simpl in Hu. inversion Hu; subst.
    + destruct (IHa _ H2) as [a1 [Pa1 Ea1]].
      exists (a_Proj2 p a1). split; [constructor; assumption|].
      simpl. rewrite Ea1. reflexivity.
    + symmetry in H0. destruct (E2_erase_SPair_inv H0) as [a1 [b1 [-> [Ha0 Hb]]]].
      subst a0 b.
      destruct (IHa (a_SPair (if p <= psi then erase psi a1 else dummy) p u) ltac:(simpl;
        constructor; [apply Par_refl; assumption|assumption])) as [bb [Pb Eb]].
      destruct (E2_erase_SPair_inv Eb) as [c [d [-> [Hc Hd]]]].
      inversion Pb; subst.
      pose proof (GOk_lc Ga) as lcs. inversion lcs; subst.
      exists d. split; [constructor; assumption|]. first [reflexivity|exact Hd|(symmetry; exact Hd)].
  - (* SPair *) intros P psi a p b Ca IHa Gb IHb u Hu. simpl in Hu. inversion Hu; subst.
    destruct (IHb _ H4) as [b1 [Pb1 Eb1]].
    destruct (Sumbool.sumbool_of_bool (p <= psi)) as [Ep|Ep].
    + rewrite Ep in H3. destruct (IHa Ep _ H3) as [a1 [Pa1 Ea1]].
      exists (a_SPair a1 p b1). split; [constructor; assumption|].
      simpl. rewrite Ep Ea1 Eb1. reflexivity.
    + rewrite Ep in H3. rewrite (E2_Par_dummy_inv H3).
      exists (a_SPair a p b1). split.
      * constructor; [apply Par_refl; exact (COk_lc Ca)|assumption].
      * simpl. rewrite Ep Eb1. reflexivity.
  - (* SSigma *) intros L P psi p A B GA IHA GB IHB u Hu. simpl in Hu. inversion Hu; subst.
    destruct (IHA _ H3) as [a1 [Pa1 Ea1]].
    destruct (E2_lift_body (psi:=psi) (B:=B) (L:=L) IHB H4) as [wb [Pwb Ewb]].
    exists (a_SSigma p a1 wb). split.
    + eapply (Par_SSigma (L := empty)); [exact Pa1|intros; apply Pwb].
    + simpl. rewrite Ewb Ea1. reflexivity.
  - (* TyUnit *) intros P psi _ u Hu. simpl in Hu. inversion Hu; subst.
    exists a_TyUnit. split; constructor.
  - (* TmUnit *) intros P psi _ u Hu. simpl in Hu. inversion Hu; subst.
    exists a_TmUnit. split; constructor.
  - (* Bool *) intros P psi _ u Hu. simpl in Hu. inversion Hu; subst.
    exists a_Bool. split; constructor.
  - (* True *) intros P psi _ u Hu. simpl in Hu. inversion Hu; subst.
    exists a_True. split; constructor.
  - (* False *) intros P psi _ u Hu. simpl in Hu. inversion Hu; subst.
    exists a_False. split; constructor.
  - (* If *) intros P psi a b0 b1 Ga IHa G0 IH0 G1 IH1 u Hu. simpl in Hu. inversion Hu; subst.
    + destruct (IHa _ H2) as [a1 [Pa1 Ea1]].
      destruct (IH0 _ H4) as [c0 [Pc0 Ec0]].
      destruct (IH1 _ H5) as [c1 [Pc1 Ec1]].
      exists (a_If a1 c0 c1). split; [constructor; assumption|].
      simpl. rewrite Ea1 Ec0 Ec1. reflexivity.
    + symmetry in H. pose proof (E2_erase_True_inv H). subst a.
      destruct (IH0 _ H3) as [c0 [Pc0 Ec0]].
      exists c0. split; [|assumption]. constructor; [assumption|exact (GOk_lc G1)].
    + symmetry in H. pose proof (E2_erase_False_inv H). subst a.
      destruct (IH1 _ H4) as [c1 [Pc1 Ec1]].
      exists c1. split; [|assumption]. constructor; [exact (GOk_lc G0)|assumption].
  - (* CO_Leq *) intros P psi psi0 a le G IH hle. exact IH.
  - (* CO_NLeq *) intros P psi psi0 a lc nle un hle. exfalso. exact (nle hle).
Qed.

Lemma Par_erase_lift : forall P psi a, GOk P psi a -> forall u,
  Par (erase psi a) u -> exists b, Par a b /\ erase psi b = u.
Proof. intros P psi a G u H. exact (proj1 E2_lift_both P psi a G u H). Qed.

Lemma ParStar_erase_lift : forall P psi a, GOk P psi a -> forall u,
  ParStar (erase psi a) u -> exists b, ParStar a b /\ erase psi b = u.
Proof.
  intros P psi a G u H. remember (erase psi a) as s. revert a G Heqs.
  induction H; intros a0 G0 Heqs.
  - exists a0. split; [constructor; exact (GOk_lc G0)|symmetry; exact Heqs].
  - subst a. destruct (Par_erase_lift G0 H) as [b1 [Pb1 Eb1]].
    destruct (GOk_Par Pb1 G0) as [Gb1 _].
    destruct (IHParStar b1 Gb1 (eq_sym Eb1)) as [d [Pd Ed]].
    exists d. split; [|exact Ed]. eapply PS_Step; eassumption.
Qed.

Lemma E2_GDE_both :
  (forall P psi a, GOk P psi a -> forall b, GOk P psi b -> erase psi a = erase psi b ->
     GDefEq P psi a b) /\
  (forall P psi psi0 a, COk P psi psi0 a -> forall b, COk P psi psi0 b ->
     (psi0 <= psi -> erase psi a = erase psi b) -> CGDefEq P psi psi0 a b).
Proof.
  apply (E2_GOk_mut
    (P := fun P psi a _ => forall b, GOk P psi b -> erase psi a = erase psi b -> GDefEq P psi a b)
    (P0 := fun P psi psi0 a _ => forall b, COk P psi psi0 b ->
       (psi0 <= psi -> erase psi a = erase psi b) -> CGDefEq P psi psi0 a b)).
  - (* Var *) intros P psi x psi0 un le bi b Gb He.
    destruct b; simpl in He; try discriminate. injection He; intros; subst.
    eapply GE_Var; eassumption.
  - (* Type *) intros P psi s un b Gb He.
    destruct b; simpl in He; try discriminate. injection He; intros; subst.
    apply GE_Type; assumption.
  - (* App *) intros P psi b p a Gb IHb Ca IHa b2 G2 He.
    destruct b2; simpl in He; try discriminate. injection He as E1 E2 E3. subst.
    inversion G2; subst.
    apply GE_App.
    + apply IHb; assumption.
    + apply IHa; [assumption|]. intros hle. rewrite hle in E3. exact E3.
  - (* Abs *) intros L P psi p A a0 lcA Ga IH b Gb He.
    destruct b; simpl in He; try discriminate. injection He as E1 E2. subst.
    inversion Gb; subst.
    apply (@GE_Abs (L \u L0)); [assumption|assumption|].
    intros x Hx. apply IH; [fsetdec|apply H5; fsetdec|].
    rewrite 2!erase_open E2. reflexivity.
  - (* Pi *) intros L P psi p A B GA IHA GB IHB b Gb He.
    destruct b; simpl in He; try discriminate. injection He as E1 E2 E3. subst.
    inversion Gb; subst.
    apply (@GE_Pi (L \u L0)); [apply IHA; assumption|].
    intros x Hx. apply IHB; [fsetdec|apply H5; fsetdec|].
    rewrite 2!erase_open E3. reflexivity.
  - (* Refl *) intros P psi un b Gb He.
    destruct b; simpl in He; try discriminate. apply GE_Refl; assumption.
  - (* Transp *) intros P psi a b Ga IHa Gb IHb x G2 He.
    destruct x; simpl in He; try discriminate. injection He as E1 E2. subst.
    inversion G2; subst.
    apply GE_Transp; [apply IHa; assumption|apply IHb; assumption].
  - (* CEq *) intros P psi p a b q A lcA Ga IHa Gb IHb le x G2 He.
    destruct x; simpl in He; try discriminate. injection He as E1 E2 E3 E4. subst.
    inversion G2; subst.
    apply GE_CEq; [assumption|assumption|apply IHa; assumption|apply IHb; assumption|assumption].
  - (* T *) intros P psi p A GA IHA x G2 He.
    destruct x; simpl in He; try discriminate. injection He as E1 E2. subst.
    inversion G2; subst.
    apply GE_T; apply IHA; assumption.
  - (* Box *) intros P psi p a Ca IHa x G2 He.
    destruct x; simpl in He; try discriminate. injection He as E1 E2. subst.
    inversion G2; subst.
    apply GE_Box; apply IHa; [assumption|]. intros hle. rewrite hle in E2. exact E2.
  - (* Unbox *) intros P psi p a Ga IHa le x G2 He.
    destruct x; simpl in He; try discriminate. injection He as E1 E2. subst.
    inversion G2; subst.
    apply GE_Unbox; [apply IHa; assumption|assumption].
  - (* Proj1 *) intros P psi p a Ga IHa le x G2 He.
    destruct x; simpl in He; try discriminate. injection He as E1 E2. subst.
    inversion G2; subst.
    apply GE_Proj1Cong; [apply IHa; assumption|assumption].
  - (* Proj2 *) intros P psi p a Ga IHa x G2 He.
    destruct x; simpl in He; try discriminate. injection He as E1 E2. subst.
    inversion G2; subst.
    apply GE_Proj2Cong; apply IHa; assumption.
  - (* SPair *) intros P psi a p b Ca IHa Gb IHb x G2 He.
    destruct x; simpl in He; try discriminate. injection He as E1 E2 E3. subst.
    inversion G2; subst.
    apply GE_SPair; [|apply IHb; assumption].
    apply IHa; [assumption|]. intros hle. rewrite hle in E1. exact E1.
  - (* SSigma *) intros L P psi p A B GA IHA GB IHB b Gb He.
    destruct b; simpl in He; try discriminate. injection He as E1 E2 E3. subst.
    inversion Gb; subst.
    apply (@GE_SSigma (L \u L0)); [apply IHA; assumption|].
    intros x Hx. apply IHB; [fsetdec|apply H5; fsetdec|].
    rewrite 2!erase_open E3. reflexivity.
  - (* TyUnit *) intros P psi un b Gb He.
    destruct b; simpl in He; try discriminate. apply GE_TyUnit; assumption.
  - (* TmUnit *) intros P psi un b Gb He.
    destruct b; simpl in He; try discriminate. apply GE_TmUnit; assumption.
  - (* Bool *) intros P psi un b Gb He.
    destruct b; simpl in He; try discriminate. apply GE_Bool; assumption.
  - (* True *) intros P psi un b Gb He.
    destruct b; simpl in He; try discriminate. apply GE_True; assumption.
  - (* False *) intros P psi un b Gb He.
    destruct b; simpl in He; try discriminate. apply GE_False; assumption.
  - (* If *) intros P psi a b0 b1 Ga IHa G0 IH0 G1 IH1 x G2 He.
    destruct x; simpl in He; try discriminate. injection He as E1 E2 E3. subst.
    inversion G2; subst.
    apply GE_If; [apply IHa; assumption|apply IH0; assumption|apply IH1; assumption].
  - (* CO_Leq *) intros P psi psi0 a le G IH x Cx He.
    inversion Cx; subst.
    + apply CGE_Leq; [assumption|]. apply IH; [assumption|]. apply He. assumption.
    + exfalso. match goal with H : ~ _ |- _ => exact (H le) end.
  - (* CO_NLeq *) intros P psi psi0 a lc nle un x Cx He.
    inversion Cx; subst.
    + exfalso. apply nle. assumption.
    + apply CGE_NLeq; assumption.
Qed.

Lemma erase_GDefEq : forall P psi a b, GOk P psi a -> GOk P psi b ->
  erase psi a = erase psi b -> GDefEq P psi a b.
Proof. intros P psi a b Ga Gb He. exact (proj1 E2_GDE_both P psi a Ga b Gb He). Qed.

(* ======== M_E3 ======== *)

Scheme E3_GDefEq_ind2 := Induction for GDefEq Sort Prop
with E3_CGDefEq_ind2 := Induction for CGDefEq Sort Prop.
Combined Scheme E3_GDefEq_mut from E3_GDefEq_ind2, E3_CGDefEq_ind2.

Lemma E3_ParStar_open : forall c s t,
  (forall x, lc_tm (open_tm_wrt_tm c (a_Var_f x))) ->
  ParStar s t -> ParStar (open_tm_wrt_tm c s) (open_tm_wrt_tm c t).
Proof.
  intros c s t hc h. induction h.
  - apply PS_Refl. apply lc_open_tm; auto.
  - eapply PS_Step; [|exact IHh].
    apply (Par_open (L := empty)).
    + intros x _. apply Par_refl. apply hc.
    + exact H.
Qed.

Lemma E3_Join_open : forall c s t,
  (forall x, lc_tm (open_tm_wrt_tm c (a_Var_f x))) ->
  Join s t -> Join (open_tm_wrt_tm c s) (open_tm_wrt_tm c t).
Proof.
  intros c s t hc [r [h1 h2]].
  exists (open_tm_wrt_tm c r). split; apply E3_ParStar_open; auto.
Qed.

Lemma E3_erase_var : forall psi x, erase psi (a_Var_f x) = a_Var_f x.
Proof. reflexivity. Qed.

Lemma E3_cof : forall psi (b0 b1 : tm) x,
  Join (erase psi (open_tm_wrt_tm b0 (a_Var_f x))) (erase psi (open_tm_wrt_tm b1 (a_Var_f x))) ->
  Join (open_tm_wrt_tm (erase psi b0) (a_Var_f x)) (open_tm_wrt_tm (erase psi b1) (a_Var_f x)).
Proof. intros. rewrite !erase_open in H. exact H. Qed.

Ltac E3_atom := intros; simpl; apply Join_refl; repeat constructor.

Theorem GDefEq_Join : forall P psi a b, GDefEq P psi a b -> Join (erase psi a) (erase psi b).
Proof.
  intros P psi a b H.
  revert P psi a b H.
  eapply proj1; apply (@E3_GDefEq_mut
    (fun (P:econtext) (psi:grade) (a b:tm) (_:GDefEq P psi a b) => Join (erase psi a) (erase psi b))
    (fun (P:econtext) (psi psi0:grade) (a b:tm) (_:CGDefEq P psi psi0 a b) => Join (if psi0 <= psi then erase psi a else dummy)
                                  (if psi0 <= psi then erase psi b else dummy))).
  - E3_atom.
  - E3_atom.
  - intros; apply Join_sym; auto.
  - intros P psi a b b0 _ h1 _ h2. eapply Join_trans; eauto.
  - intros; simpl; apply Join_App; auto.
  - intros L P psi psi0 A0 b0 A1 b1 _ _ _ ih. simpl.
    apply (Join_Abs (L := L)).
    + apply Join_refl. unfold dummy. constructor.
    + intros x hx. apply E3_cof. apply ih; auto.
  - intros L P psi psi0 A0 B0 A1 B1 _ ihA _ ihB. simpl.
    apply (Join_Pi (L := L)); auto.
    intros x hx. apply E3_cof. apply ihB; auto.
  - (* AppAbs *)
    intros P psi a p b0 a0 b1 A hg ih hc ihc.
    destruct (GDefEq_GOk hg) as [_ hok].
    pose proof (GOk_lc hok) as hlc.
    apply (@erase_lc psi) in hlc. simpl in hlc.
    destruct (lc_Abs_inv hlc) as [_ hbody].
    rewrite erase_open. simpl in ih.
    destruct (Join_lc ihc) as [lce0 _].
    eapply Join_trans.
    { apply Join_App; [exact ih|apply Join_refl; exact lce0]. }
    eapply Join_trans.
    { apply Join_Red. apply R_AppAbs; [constructor|exact hlc|exact lce0]. }
    destruct (p <= psi) eqn:E.
    + apply E3_Join_open; auto.
    + inversion hok; subst.
      match goal with Hb : forall x, x \notin ?L0 -> GOk _ _ _ |- _ =>
        assert (Hirr : forall d1 d2, open_tm_wrt_tm (erase psi a0) d1 = open_tm_wrt_tm (erase psi a0) d2)
          by (apply (erase_open_irrel (L := L0) (P := P) (psi0 := p) (b := a0)); [exact Hb|rewrite E; intro; discriminate])
      end.
      rewrite (Hirr (erase psi b1) dummy).
      apply Join_refl. apply lc_open_tm; [exact hbody|unfold dummy; constructor].
  - E3_atom.
  - intros; simpl; apply Join_Transp; auto.
  - intros P psi psi0 a0 b0 psi1 A0 a1 b1 A1 _ _ _ iha _ ihb _. simpl.
    apply Join_CEq; auto. apply Join_refl. unfold dummy; constructor.
  - (* TranspRefl *)
    intros P psi a0 b0 b1 _ ih1 _ ih2. simpl.
    destruct (Join_lc ih2) as [lc0 _].
    eapply Join_trans.
    { apply Join_Transp; [exact ih1|apply Join_refl; exact lc0]. }
    eapply Join_trans; [|exact ih2].
    apply Join_Red. apply R_TranspRefl. exact lc0.
  - intros; simpl; apply Join_T; auto.
  - intros; simpl; apply Join_Box; auto.
  - intros; simpl; apply Join_Unbox; auto.
  - (* UnboxBox *)
    intros P psi p a b _ ih hp. simpl in ih. rewrite hp in ih.
    destruct (Join_lc ih) as [_ lcb]. inversion lcb; subst.
    eapply Join_trans.
    { apply Join_Unbox. exact ih. }
    apply Join_Red. apply R_UnboxBox. assumption.
  - intros; simpl; apply Join_Proj1; auto.
  - intros; simpl; apply Join_Proj2; auto.
  - (* Proj1Beta *)
    intros P psi p b a1 a2 _ ih hp. simpl in ih. rewrite hp in ih.
    destruct (Join_lc ih) as [_ lcb]. inversion lcb; subst.
    eapply Join_trans.
    { apply Join_Proj1. exact ih. }
    apply Join_Red. apply R_Proj1Beta; assumption.
  - (* Proj2Beta *)
    intros P psi p b a2 a1 _ ih. simpl in ih.
    destruct (Join_lc ih) as [_ lcb]. inversion lcb; subst.
    eapply Join_trans.
    { apply Join_Proj2. exact ih. }
    apply Join_Red. apply R_Proj2Beta; assumption.
  - intros; simpl; apply Join_SPair; auto.
  - intros L P psi psi0 A0 B0 A1 B1 _ ihA _ ihB. simpl.
    apply (Join_SSigma (L := L)); auto.
    intros x hx. apply E3_cof. apply ihB; auto.
  - E3_atom.
  - E3_atom.
  - E3_atom.
  - E3_atom.
  - E3_atom.
  - intros; simpl; apply Join_If; auto.
  - (* IfTrue *)
    intros P psi a0 b0 b1 b2 b3 _ ih1 _ ih2 _ ih3. simpl.
    destruct (Join_lc ih2) as [lc0 _]. destruct (Join_lc ih3) as [lc1 _].
    eapply Join_trans.
    { apply Join_If; [exact ih1|apply Join_refl; exact lc0|apply Join_refl; exact lc1]. }
    eapply Join_trans; [|exact ih2].
    apply Join_Red. apply R_IfTrue; assumption.
  - intros P psi a0 b0 b1 b3 b2 _ ih1 _ ih2 _ ih3. simpl.
    destruct (Join_lc ih2) as [lc0 _]. destruct (Join_lc ih3) as [lc1 _].
    eapply Join_trans.
    { apply Join_If; [exact ih1|apply Join_refl; exact lc0|apply Join_refl; exact lc1]. }
    eapply Join_trans; [|exact ih3].
    apply Join_Red. apply R_IfFalse; assumption.
  - intros P psi psi0 a b hp _ ih. rewrite hp. exact ih.
  - intros P psi psi0 a b _ _ hn _.
    cbv beta. destruct (psi0 <= psi) eqn:E.
    + exfalso. apply hn. reflexivity.
    + apply Join_refl. unfold dummy; constructor.
Qed.

Theorem GDefEq_reducts : forall P psi a b, GDefEq P psi a b ->
  exists a' b', ParStar a a' /\ ParStar b b' /\ erase psi a' = erase psi b'.
Proof.
  intros P psi a b H.
  destruct (GDefEq_GOk H) as [ha hb].
  destruct (GDefEq_Join H) as [c [h1 h2]].
  destruct (ParStar_erase_lift ha h1) as [a' [h1' e1]].
  destruct (ParStar_erase_lift hb h2) as [b' [h2' e2]].
  exists a', b'. split; [exact h1'|]. split; [exact h2'|]. congruence.
Qed.

(* ======== M_H ======== *)

Scheme H_GDefEq_ind2 := Induction for GDefEq Sort Prop
with H_CGDefEq_ind2 := Induction for CGDefEq Sort Prop.
Combined Scheme H_GDefEq_mut from H_GDefEq_ind2, H_CGDefEq_ind2.

Lemma H_lc_both :
  (forall P psi a b, GDefEq P psi a b -> lc_tm a /\ lc_tm b) /\
  (forall P psi psi0 a b, CGDefEq P psi psi0 a b -> lc_tm a /\ lc_tm b).
Proof.
  split.
  - intros P psi a b H. destruct (GDefEq_GOk H) as [h1 h2].
    split; [exact (GOk_lc h1) | exact (GOk_lc h2)].
  - intros P psi psi0 a b H. destruct (CGDefEq_COk H) as [h1 h2].
    split; [exact (COk_lc h1) | exact (COk_lc h2)].
Qed.

Lemma GDefEq_lc : forall P psi a b, GDefEq P psi a b -> lc_tm a /\ lc_tm b.
Proof. exact (proj1 H_lc_both). Qed.
Lemma CGDefEq_lc : forall P psi psi0 a b, CGDefEq P psi psi0 a b -> lc_tm a /\ lc_tm b.
Proof. exact (proj2 H_lc_both). Qed.

Lemma H_binds_push : forall (P P' : econtext) x q,
  (forall y p, binds y p P -> binds y p P') ->
  forall y p, binds y p (x ~ q ++ P) -> binds y p (x ~ q ++ P').
Proof.
  intros P P' x q H y p Hb.
  apply binds_app_iff in Hb. apply binds_app_iff.
  destruct Hb as [Hb|Hb]; [left; exact Hb | right; exact (H _ _ Hb)].
Qed.

Lemma H_weaken_both :
  (forall P psi a b, GDefEq P psi a b -> forall P', uniq P' ->
    (forall x p, binds x p P -> binds x p P') -> GDefEq P' psi a b) /\
  (forall P psi psi0 a b, CGDefEq P psi psi0 a b -> forall P', uniq P' ->
    (forall x p, binds x p P -> binds x p P') -> CGDefEq P' psi psi0 a b).
Proof.
  apply (H_GDefEq_mut
    (P := fun P psi a b _ => forall P', uniq P' ->
       (forall x p, binds x p P -> binds x p P') -> GDefEq P' psi a b)
    (P0 := fun P psi psi0 a b _ => forall P', uniq P' ->
       (forall x p, binds x p P -> binds x p P') -> CGDefEq P' psi psi0 a b));
    intros.
  - eapply GE_Var; eauto.
  - apply GE_Type; assumption.
  - apply GE_Sym; eauto.
  - eapply GE_Trans; eauto.
  - apply GE_App; eauto.
  - apply (GE_Abs (L \u dom P')); [assumption | assumption |].
    intros x Hx.
    apply H; [solve_notin|..].
    + apply uniq_push; [assumption | solve_notin].
    + apply H_binds_push; assumption.
  - apply (GE_Pi (L \u dom P')); [eauto|].
    intros x Hx.
    apply H0; [solve_notin|..].
    + apply uniq_push; [assumption | solve_notin].
    + apply H_binds_push; assumption.
  - eapply GE_AppAbs; eauto.
  - apply GE_Refl; assumption.
  - apply GE_Transp; eauto.
  - apply GE_CEq; eauto.
  - eapply GE_TranspRefl; eauto.
  - apply GE_T; eauto.
  - apply GE_Box; eauto.
  - apply GE_Unbox; eauto.
  - eapply GE_UnboxBox; eauto.
  - apply GE_Proj1Cong; eauto.
  - apply GE_Proj2Cong; eauto.
  - eapply GE_Proj1Beta; eauto.
  - eapply GE_Proj2Beta; eauto.
  - apply GE_SPair; eauto.
  - apply (GE_SSigma (L \u dom P')); [eauto|].
    intros x Hx.
    apply H0; [solve_notin|..].
    + apply uniq_push; [assumption | solve_notin].
    + apply H_binds_push; assumption.
  - apply GE_TyUnit; assumption.
  - apply GE_TmUnit; assumption.
  - apply GE_Bool; assumption.
  - apply GE_True; assumption.
  - apply GE_False; assumption.
  - apply GE_If; eauto.
  - eapply GE_IfTrue; eauto.
  - eapply GE_IfFalse; eauto.
  - apply CGE_Leq; eauto.
  - apply CGE_NLeq; assumption.
Qed.

Lemma GDefEq_weaken : forall P psi a b, GDefEq P psi a b -> forall P', uniq P' ->
  (forall x p, binds x p P -> binds x p P') -> GDefEq P' psi a b.
Proof. exact (proj1 H_weaken_both). Qed.
Lemma CGDefEq_weaken : forall P psi psi0 a b, CGDefEq P psi psi0 a b -> forall P', uniq P' ->
  (forall x p, binds x p P -> binds x p P') -> CGDefEq P' psi psi0 a b.
Proof. exact (proj2 H_weaken_both). Qed.

Lemma CGDefEq_sym : forall P psi psi0 a b, CGDefEq P psi psi0 a b -> CGDefEq P psi psi0 b a.
Proof.
  intros P psi psi0 a b H. destruct H as [P psi psi0 a b h g | P psi psi0 a b l1 l2 n u].
  - apply CGE_Leq; [exact h | apply GE_Sym; exact g].
  - apply CGE_NLeq; assumption.
Qed.

Lemma CGDefEq_refl_r : forall P psi psi0 a b, CGDefEq P psi psi0 a b -> CGDefEq P psi psi0 b b.
Proof.
  intros P psi psi0 a b H. destruct H as [P psi psi0 a b h g | P psi psi0 a b l1 l2 n u].
  - apply CGE_Leq; [exact h | eapply GE_Trans; [apply GE_Sym; exact g | exact g]].
  - apply CGE_NLeq; assumption.
Qed.

Lemma H_uniq_rm : forall (E F G : econtext), uniq (E ++ F ++ G) -> uniq (E ++ G).
Proof. intros. eapply uniq_remove_mid. exact H. Qed.

Lemma H_subst_both :
  (forall P psi a b, GDefEq P psi a b ->
    forall P2 x psi0 P1 s t, P = P2 ++ (x ~ psi0) ++ P1 -> CGDefEq P1 psi psi0 s t ->
    GDefEq (P2 ++ P1) psi (subst_tm s x a) (subst_tm t x b)) /\
  (forall P psi psi' a b, CGDefEq P psi psi' a b ->
    forall P2 x psi0 P1 s t, P = P2 ++ (x ~ psi0) ++ P1 -> CGDefEq P1 psi psi0 s t ->
    CGDefEq (P2 ++ P1) psi psi' (subst_tm s x a) (subst_tm t x b)).
Proof.
  apply (H_GDefEq_mut
    (P := fun P psi a b _ =>
      forall P2 x psi0 P1 s t, P = P2 ++ (x ~ psi0) ++ P1 -> CGDefEq P1 psi psi0 s t ->
      GDefEq (P2 ++ P1) psi (subst_tm s x a) (subst_tm t x b))
    (P0 := fun P psi psi' a b _ =>
      forall P2 x psi0 P1 s t, P = P2 ++ (x ~ psi0) ++ P1 -> CGDefEq P1 psi psi0 s t ->
      CGDefEq (P2 ++ P1) psi psi' (subst_tm s x a) (subst_tm t x b))).
  - (* Var *)
    intros P psi y psi1 u i b P2 x psi0 P1 s t E Hs. subst P. simpl.
    match goal with |- context [is_left ?c] => destruct c as [e|n] end.
    + subst y.
      have Heq : psi1 = psi0 by eapply binds_mid_eq; eassumption. subst psi1.
      destruct Hs as [Q q1 q2 qa qb qh qg | Q q1 q2 qa qb ql1 ql2 qn qu].
      * apply (GDefEq_weaken qg).
        -- exact (H_uniq_rm u).
        -- intros z p Hz. apply binds_app_3. exact Hz.
      * exfalso. apply qn. exact i.
    + eapply GE_Var.
      * exact (H_uniq_rm u).
      * exact i.
      * eapply binds_remove_mid; [exact b | exact n].
  - intros; subst; simpl. apply GE_Type. exact (H_uniq_rm u).
  - (* Sym *)
    intros P psi b a h IH P2 x psi0 P1 s t E Hs. subst P.
    apply GE_Sym. exact (IH P2 x psi0 P1 t s eq_refl (CGDefEq_sym Hs)).
  - (* Trans *)
    intros P psi a b b0 h1 IH1 h2 IH2 P2 x psi0 P1 s t E Hs. subst P.
    eapply GE_Trans.
    + exact (IH1 P2 x psi0 P1 s t eq_refl Hs).
    + exact (IH2 P2 x psi0 P1 t t eq_refl (CGDefEq_refl_r Hs)).
  - (* App *)
    intros P psi b0 psi1 a0 b1 a1 h IH c IHc P2 x psi0 P1 s t E Hs. subst P. simpl.
    apply GE_App.
    + exact (IH P2 x psi0 P1 s t eq_refl Hs).
    + exact (IHc P2 x psi0 P1 s t eq_refl Hs).
  - (* Abs *)
    intros L P psi psi1 A0 b0 A1 b1 l0 l1 h IH P2 x psi0 P1 s t E Hs. subst P. simpl.
    have [ls lt] := CGDefEq_lc Hs.
    apply (GE_Abs (L \u {{x}})).
    + exact (lc_subst_tm _ l0 ls).
    + exact (lc_subst_tm _ l1 lt).
    + intros y Hy.
      have Hyx : y <> x by solve_notin.
      rewrite <- (subst_tm_open_var b0 Hyx ls).
      rewrite <- (subst_tm_open_var b1 Hyx lt).
      exact (IH y ltac:(solve_notin) (y ~ psi1 ++ P2) x psi0 P1 s t eq_refl Hs).
  - (* Pi *)
    intros L P psi psi1 A0 B0 A1 B1 h IHA h0 IHB P2 x psi0 P1 s t E Hs. subst P. simpl.
    have [ls lt] := CGDefEq_lc Hs.
    apply (GE_Pi (L \u {{x}})).
    + exact (IHA P2 x psi0 P1 s t eq_refl Hs).
    + intros y Hy.
      have Hyx : y <> x by solve_notin.
      rewrite <- (subst_tm_open_var B0 Hyx ls).
      rewrite <- (subst_tm_open_var B1 Hyx lt).
      exact (IHB y ltac:(solve_notin) (y ~ psi1 ++ P2) x psi0 P1 s t eq_refl Hs).
  - (* AppAbs *)
    intros P psi a psi1 b0 a0 b1 A h IH c IHc P2 x psi0 P1 s t E Hs. subst P. simpl.
    have [ls lt] := CGDefEq_lc Hs.
    rewrite (subst_tm_open a0 b1 x lt).
    eapply GE_AppAbs.
    + exact (IH P2 x psi0 P1 s t eq_refl Hs).
    + exact (IHc P2 x psi0 P1 s t eq_refl Hs).
  - intros; subst; simpl. apply GE_Refl. exact (H_uniq_rm u).
  - intros; subst; simpl. apply GE_Transp; eauto.
  - intros P psi psi1 a0 b0 psi2 A0 a1 b1 A1 l0 l1 h1 IH1 h2 IH2 i P2 x psi0 P1 s t E Hs. subst P. simpl.
    have [ls lt] := CGDefEq_lc Hs.
    apply GE_CEq.
    + exact (lc_subst_tm _ l0 ls).
    + exact (lc_subst_tm _ l1 lt).
    + exact (IH1 P2 x psi0 P1 s t eq_refl Hs).
    + exact (IH2 P2 x psi0 P1 s t eq_refl Hs).
    + exact i.
  - intros; subst; simpl. eapply GE_TranspRefl; eauto.
  - intros; subst; simpl. apply GE_T; eauto.
  - intros; subst; simpl. apply GE_Box; eauto.
  - intros; subst; simpl. apply GE_Unbox; eauto.
  - intros; subst; simpl. eapply GE_UnboxBox; eauto.
  - intros; subst; simpl. apply GE_Proj1Cong; eauto.
  - intros; subst; simpl. apply GE_Proj2Cong; eauto.
  - intros; subst; simpl. eapply GE_Proj1Beta; eauto.
  - intros; subst; simpl. eapply GE_Proj2Beta; eauto.
  - intros; subst; simpl. apply GE_SPair; eauto.
  - (* SSigma *)
    intros L P psi psi1 A0 B0 A1 B1 h IHA h0 IHB P2 x psi0 P1 s t E Hs. subst P. simpl.
    have [ls lt] := CGDefEq_lc Hs.
    apply (GE_SSigma (L \u {{x}})).
    + exact (IHA P2 x psi0 P1 s t eq_refl Hs).
    + intros y Hy.
      have Hyx : y <> x by solve_notin.
      rewrite <- (subst_tm_open_var B0 Hyx ls).
      rewrite <- (subst_tm_open_var B1 Hyx lt).
      exact (IHB y ltac:(solve_notin) (y ~ psi1 ++ P2) x psi0 P1 s t eq_refl Hs).
  - intros; subst; simpl. apply GE_TyUnit. exact (H_uniq_rm u).
  - intros; subst; simpl. apply GE_TmUnit. exact (H_uniq_rm u).
  - intros; subst; simpl. apply GE_Bool. exact (H_uniq_rm u).
  - intros; subst; simpl. apply GE_True. exact (H_uniq_rm u).
  - intros; subst; simpl. apply GE_False. exact (H_uniq_rm u).
  - intros; subst; simpl. apply GE_If; eauto.
  - intros; subst; simpl. eapply GE_IfTrue; eauto.
  - intros; subst; simpl. eapply GE_IfFalse; eauto.
  - intros P psi psi1 a b h g IH P2 x psi0 P1 s t E Hs. subst P.
    apply CGE_Leq; [exact h | exact (IH P2 x psi0 P1 s t eq_refl Hs)].
  - intros P psi psi1 a b l0 l1 n u P2 x psi0 P1 s t E Hs. subst P.
    have [ls lt] := CGDefEq_lc Hs.
    apply CGE_NLeq.
    + exact (lc_subst_tm _ l0 ls).
    + exact (lc_subst_tm _ l1 lt).
    + exact n.
    + exact (H_uniq_rm u).
Qed.

Lemma GDefEq_subst : forall P psi a b, GDefEq P psi a b ->
  forall P2 x psi0 P1 s t, P = P2 ++ (x ~ psi0) ++ P1 -> CGDefEq P1 psi psi0 s t ->
  GDefEq (P2 ++ P1) psi (subst_tm s x a) (subst_tm t x b).
Proof. exact (proj1 H_subst_both). Qed.
Lemma CGDefEq_subst : forall P psi psi' a b, CGDefEq P psi psi' a b ->
  forall P2 x psi0 P1 s t, P = P2 ++ (x ~ psi0) ++ P1 -> CGDefEq P1 psi psi0 s t ->
  CGDefEq (P2 ++ P1) psi psi' (subst_tm s x a) (subst_tm t x b).
Proof. exact (proj2 H_subst_both). Qed.

Lemma GDefEq_open : forall L P psi psi0 a b s t,
  (forall x, x \notin L -> GDefEq ((x ~ psi0) ++ P) psi
        (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x))) ->
  CGDefEq P psi psi0 s t -> GDefEq P psi (open_tm_wrt_tm a s) (open_tm_wrt_tm b t).
Proof.
  intros L P psi psi0 a b s t H Hs.
  destruct (atom_fresh (L \u fv_tm a \u fv_tm b)) as [x Hx].
  have Ha : x \notin fv_tm a by solve_notin.
  have Hb : x \notin fv_tm b by solve_notin.
  rewrite (subst_tm_intro s Ha). rewrite (subst_tm_intro t Hb).
  exact (GDefEq_subst (P2 := nil) (H x ltac:(solve_notin)) eq_refl Hs).
Qed.

Lemma DefEq_sym : forall P a b, DefEq P a b -> DefEq P b a.
Proof.
  intros P a b H. induction H.
  - eapply E_One. apply GE_Sym. exact H.
  - eapply E_Trans; eassumption.
Qed.

Lemma DefEqGe_sym : forall g P a b, DefEqGe g P a b -> DefEqGe g P b a.
Proof.
  intros g P a b H. induction H.
  - eapply DGe_One; [exact H | apply GE_Sym; exact H0].
  - eapply DGe_Trans; eassumption.
Qed.

Lemma DefEqGe_DefEq : forall g P a b, DefEqGe g P a b -> DefEq P a b.
Proof.
  intros g P a b H. induction H.
  - eapply E_One. exact H0.
  - eapply E_Trans; eassumption.
Qed.

(* ======== M_F1 ======== *)

Lemma labels_app : forall G1 G2, labels (G1 ++ G2) = labels G1 ++ labels G2.
Proof.
  induction G1 as [|[x [p A]] G1 IH]; intros G2; simpl; [reflexivity|].
  unfold labels in *. simpl. f_equal. apply IH.
Qed.

Lemma labels_cons : forall x psi A W, labels ((x ~ (psi, A)) ++ W) = (x ~ psi) ++ labels W.
Proof. intros. reflexivity. Qed.

Lemma labels_subst_ctx : forall s x G, labels (subst_ctx s x G) = labels G.
Proof.
  intros s x G. induction G as [|[y [p A]] G IH]; simpl; [reflexivity|].
  unfold labels, subst_ctx in *. simpl. f_equal. apply IH.
Qed.

Lemma F1_uniq_labels : forall W, uniq W -> uniq (labels W).
Proof.
  induction W as [|[y [p A]] W IH]; intros H; [constructor|].
  unfold labels in *. simpl.
  inversion H; subst. constructor; [apply IH; assumption|].
  rewrite dom_map. assumption.
Qed.

Lemma F1_binds_labels : forall x p A W, binds x (p, A) W -> binds x p (labels W).
Proof.
  intros. unfold labels.
  change p with ((fun '(u, _) => u) (p, A)).
  apply binds_map. assumption.
Qed.

Scheme F1_Ctx_ind2 := Induction for Ctx Sort Prop
with F1_Typing_ind2 := Induction for Typing Sort Prop.
Combined Scheme F1_Ctx_Typing_mut from F1_Ctx_ind2, F1_Typing_ind2.

Lemma F1_Ctx_uniq_aux :
  (forall W, Ctx W -> uniq W) /\ (forall W psi a A, Typing W psi a A -> True).
Proof.
  split.
  - intros W H. induction H using F1_Ctx_ind2 with (P0 := fun W psi a A _ => True); auto.
  - intros; exact I.
Qed.

Lemma Ctx_uniq : forall W, Ctx W -> uniq W.
Proof. exact (proj1 F1_Ctx_uniq_aux). Qed.

Lemma Typing_Ctx : forall W psi a A, Typing W psi a A -> Ctx W.
Proof.
  assert (H0 : (forall W, Ctx W -> Ctx W) /\ (forall W psi a A, Typing W psi a A -> Ctx W)).
  { apply (F1_Ctx_Typing_mut (P := fun W _ => Ctx W) (P0 := fun W psi a A _ => Ctx W));
      intros; try assumption.
    - constructor.
    - eapply Ctx_Cons; eassumption. }
  exact (proj2 H0).
Qed.

Lemma F1_lc_Pi_inv : forall p A B, lc_tm (a_Pi p A B) ->
  lc_tm A /\ forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x)).
Proof. intros. inversion H; subst. split; assumption. Qed.

Lemma F1_lc_SSigma_inv : forall p A B, lc_tm (a_SSigma p A B) ->
  lc_tm A /\ forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x)).
Proof. intros. inversion H; subst. split; assumption. Qed.

Lemma F1_lc_CEq_inv : forall p a b q A, lc_tm (a_CEq p a b q A) ->
  lc_tm a /\ lc_tm b /\ lc_tm A.
Proof. intros. inversion H; subst. repeat split; assumption. Qed.

Lemma F1_lc_T_inv : forall p A, lc_tm (a_T p A) -> lc_tm A.
Proof. intros. inversion H; subst. assumption. Qed.

Lemma Typing_lc : forall W psi a A, Typing W psi a A -> lc_tm a /\ lc_tm A.
Proof.
  assert (H : (forall W, Ctx W -> forall x psi A, binds x (psi, A) W -> lc_tm A) /\
              (forall W psi a A, Typing W psi a A -> lc_tm a /\ lc_tm A)).
  { apply (F1_Ctx_Typing_mut
      (P := fun W _ => forall x psi A, binds x (psi, A) W -> lc_tm A)
      (P0 := fun W psi a A _ => lc_tm a /\ lc_tm A)).
    - intros x psi A Hb. inversion Hb.
    - intros W x psi0 A psi s c IHc t IHt n y p B Hb.
      apply binds_cons_iff in Hb. destruct Hb as [[? E]|?].
      + inversion E; subst. exact (proj1 IHt).
      + eapply IHc; eassumption.
    - intros. split; constructor.
    - intros W psi x A psi0 c IHc le b. split; [constructor|]. eapply IHc; eassumption.
    - intros L W psi psi0 A B s3 s1 s2 tA IHA tB IHB r.
      destruct IHA as [HA _].
      assert (Hb : forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x))).
      { eapply lc_body_cofinite. intros x Hx. exact (proj1 (IHB x Hx)). }
      split; constructor; assumption.
    - intros L W psi psi0 A b B psi1 s tb IHb tP IHP.
      destruct IHP as [IHP _].
      apply F1_lc_Pi_inv in IHP. destruct IHP as [HA HB].
      assert (Hb : forall x, lc_tm (open_tm_wrt_tm b (a_Var_f x))).
      { eapply lc_body_cofinite. intros x Hx. exact (proj1 (IHb x Hx)). }
      split; constructor; assumption.
    - intros W psi b psi0 a B A tb IHb ta IHa.
      destruct IHb as [Hb HP], IHa as [Ha HA].
      apply F1_lc_Pi_inv in HP. destruct HP as [_ HB].
      split; [constructor; assumption|].
      apply lc_open_tm; assumption.
    - intros W psi a B A psi0 s ta IHa tB IHB d. split; [exact (proj1 IHa)|exact (proj1 IHB)].
    - intros W psi psi0 a psi1 A psi2 s t IH.
      destruct IH as [IH _]. split; [constructor|assumption].
    - intros W psi psi0 a b psi1 A s2 psi2 s1 ta IHa tb IHb tA IHA r le1 le2.
      destruct IHa as [Ha HA], IHb as [Hb _].
      split; [|constructor]; constructor; assumption.
    - intros L W psi a b B a1 psi0 A psi1 s a0 psi2 s1 tB IHB ta IHa tb IHb tA IHA.
      destruct IHa as [Ha HC], IHb as [Hb HBa0].
      apply F1_lc_CEq_inv in HC. destruct HC as [Ha0 [Ha1 _]].
      assert (HB : forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x))).
      { eapply lc_body_cofinite. intros x Hx. exact (proj1 (IHB x Hx)). }
      split; [constructor; assumption|].
      apply lc_open_tm; assumption.
    - intros W psi psi0 A s2 s1 t IH r.
      split; [|constructor]; constructor; exact (proj1 IH).
    - intros W psi psi0 a A psi1 s ta IHa tT IHT.
      destruct IHa as [Ha HA], IHT as [HT _]. split; [constructor; assumption|assumption].
    - intros W psi psi0 a A t IH le.
      destruct IH as [Ha HT]. apply F1_lc_T_inv in HT. split; [constructor; assumption|assumption].
    - intros L W psi psi0 A B s3 s1 s2 tA IHA tB IHB r.
      destruct IHA as [HA _].
      assert (Hb : forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x))).
      { eapply lc_body_cofinite. intros x Hx. exact (proj1 (IHB x Hx)). }
      split; constructor; assumption.
    - intros W psi a psi0 b A B psi1 s tS IHS ta IHa tb IHb.
      destruct IHS as [HS _], IHa as [Ha _], IHb as [Hb _].
      split; [constructor; assumption|exact HS].
    - intros W psi psi0 a A B t IH le.
      destruct IH as [Ha HS]. apply F1_lc_SSigma_inv in HS. destruct HS as [HA _].
      split; [constructor; assumption|assumption].
    - intros W psi psi0 a B A t IH t1 IH1.
      destruct IH as [Ha HS]. apply F1_lc_SSigma_inv in HS. destruct HS as [HA HB].
      destruct IH1 as [Hp _].
      split; [constructor; assumption|].
      apply lc_open_tm; assumption.
    - intros. split; constructor.
    - intros. split; constructor.
    - intros. split; constructor.
    - intros. split; constructor.
    - intros. split; constructor.
    - intros W psi a b0 b1 A ta IHa tb0 IHb0 tb1 IHb1.
      destruct IHa as [Ha _], IHb0 as [Hb HA], IHb1 as [Hc _].
      split; [constructor; assumption|assumption]. }
  exact (proj2 H).
Qed.

Lemma F1_le_trans : forall (a b c : grade), a <= b -> b <= c -> a <= c.
Proof. intros a b c H1 H2. exact (Order.POrderTheory.le_trans H1 H2). Qed.

Lemma Typing_mono : forall W psi a A, Typing W psi a A -> forall psi', psi <= psi' ->
  Typing W psi' a A.
Proof.
  assert (H : (forall W, Ctx W -> True) /\
              (forall W psi a A, Typing W psi a A -> forall psi', psi <= psi' -> Typing W psi' a A)).
  { apply (F1_Ctx_Typing_mut
      (P := fun W _ => True)
      (P0 := fun W psi a A _ => forall psi', psi <= psi' -> Typing W psi' a A)).
    - intros; exact I.
    - intros; exact I.
    - intros W psi s1 s2 c _ ax psi' le. eapply T_Type; eassumption.
    - intros W psi x A psi0 c _ le b psi' le'. eapply T_Var; [exact c|exact (F1_le_trans le le')|exact b].
    - intros L W psi psi0 A B s3 s1 s2 tA IHA tB IHB r psi' le.
      eapply T_Pi with (L := L); [apply IHA; exact le| |exact r].
      intros x Hx. apply IHB; assumption.
    - intros L W psi psi0 A b B psi1 s tb IHb tP IHP psi' le.
      eapply T_Abs with (L := L); [|exact tP].
      intros x Hx. apply IHb; assumption.
    - intros W psi b psi0 a B A tb IHb ta IHa psi' le.
      eapply T_App; [apply IHb; exact le|exact ta].
    - intros W psi a B A psi0 s ta IHa tB IHB d psi' le.
      eapply T_Conv; [apply IHa; exact le|exact tB|exact d].
    - intros W psi psi0 a psi1 A psi2 s t IH psi' le.
      eapply T_Refl; exact t.
    - intros W psi psi0 a b psi1 A s2 psi2 s1 ta IHa tb IHb tA IHA r le1 le2 psi' le.
      eapply T_CEq; try eassumption. exact (F1_le_trans le2 le).
    - intros L W psi a b B a1 psi0 A psi1 s a0 psi2 s1 tB IHB ta IHa tb IHb tA IHA psi' le.
      eapply T_Transp; [exact tB|apply IHa; exact le|apply IHb; exact le|exact tA].
    - intros W psi psi0 A s2 s1 t IH r psi' le.
      eapply T_T; [apply IH; exact le|exact r].
    - intros W psi psi0 a A psi1 s ta IHa tT IHT psi' le.
      eapply T_Box; eassumption.
    - intros W psi psi0 a A t IH le psi' le'.
      eapply T_Unbox; [apply IH; exact le'|exact (F1_le_trans le le')].
    - intros L W psi psi0 A B s3 s1 s2 tA IHA tB IHB r psi' le.
      eapply T_SSigma with (L := L); [apply IHA; exact le| |exact r].
      intros x Hx. apply IHB; assumption.
    - intros W psi a psi0 b A B psi1 s tS IHS ta IHa tb IHb psi' le.
      eapply T_SPair; [exact tS|exact ta|apply IHb; exact le].
    - intros W psi psi0 a A B t IH le psi' le'.
      eapply T_Proj1; [apply IH; exact le'|exact (F1_le_trans le le')].
    - intros W psi psi0 a B A t IH t1 IH1 psi' le.
      eapply T_Proj2; [apply IH; exact le|exact t1].
    - intros W psi s c _ r psi' le. eapply T_TyUnit; eassumption.
    - intros W psi psi0 s t IH psi' le. eapply T_TmUnit; exact t.
    - intros W psi s c _ r psi' le. eapply T_Bool; eassumption.
    - intros W psi psi0 s t IH psi' le. eapply T_True; exact t.
    - intros W psi psi0 s t IH psi' le. eapply T_False; exact t.
    - intros W psi a b0 b1 A ta IHa tb0 IHb0 tb1 IHb1 psi' le.
      eapply T_If; [apply IHa; exact le|apply IHb0; exact le|apply IHb1; exact le]. }
  exact (proj2 H).
Qed.

Lemma F1_fv_cof : forall (B : tm) (L : atoms) (p : grade) (A : tm) (W : context),
  (forall x, x \notin L -> fv_tm (open_tm_wrt_tm B (a_Var_f x)) [<=] dom ((x ~ (p, A)) ++ W)) ->
  fv_tm B [<=] dom W.
Proof.
  intros B L p A W H.
  destruct (atom_fresh (L \u fv_tm B)) as [x Hx].
  assert (HL : x \notin L) by fsetdec.
  assert (HB : x \notin fv_tm B) by fsetdec.
  specialize (H x HL).
  pose proof (@fv_open_lower B (a_Var_f x)) as H1.
  simpl in H.
  intros a Ha.
  assert (a `in` fv_tm (open_tm_wrt_tm B (a_Var_f x))) by (apply H1; exact Ha).
  specialize (H a H0).
  destruct (a == x) as [E|E].
  - subst. contradiction.
  - fsetdec.
Qed.

Lemma F1_fv_open : forall B a D, fv_tm B [<=] D -> fv_tm a [<=] D ->
  fv_tm (open_tm_wrt_tm B a) [<=] D.
Proof.
  intros B a D H1 H2.
  pose proof (@fv_open_upper B a) as H3.
  intros y Hy. apply H3 in Hy. apply union_iff in Hy. destruct Hy as [Hy|Hy]; [apply H1|apply H2]; exact Hy.
Qed.

Lemma Typing_fv : forall W psi a A, Typing W psi a A ->
  fv_tm a [<=] dom W /\ fv_tm A [<=] dom W.
Proof.
  assert (H : (forall W, Ctx W -> forall x psi A, binds x (psi, A) W -> fv_tm A [<=] dom W) /\
              (forall W psi a A, Typing W psi a A -> fv_tm a [<=] dom W /\ fv_tm A [<=] dom W)).
  { apply (F1_Ctx_Typing_mut
      (P := fun W _ => forall x psi A, binds x (psi, A) W -> fv_tm A [<=] dom W)
      (P0 := fun W psi a A _ => fv_tm a [<=] dom W /\ fv_tm A [<=] dom W)).
    - intros x psi A Hb. inversion Hb.
    - intros W x psi0 A psi s c IHc t IHt n y p B Hb.
      apply binds_cons_iff in Hb. destruct Hb as [[? E]|?].
      + inversion E; subst. destruct IHt as [IHt _]. simpl. fsetdec.
      + pose proof (IHc _ _ _ H) as H1. simpl. fsetdec.
    - intros. simpl. split; fsetdec.
    - intros W psi x A psi0 c IHc le b. split.
      + simpl. apply binds_In in b. fsetdec.
      + eapply IHc; eassumption.
    - intros L W psi psi0 A B s3 s1 s2 tA IHA tB IHB r.
      destruct IHA as [IHA _].
      assert (HB : fv_tm B [<=] dom W).
      { eapply F1_fv_cof. intros x Hx. exact (proj1 (IHB x Hx)). }
      simpl. split; fsetdec.
    - intros L W psi psi0 A b B psi1 s tb IHb tP IHP.
      destruct IHP as [IHP _]. simpl in IHP.
      assert (Hb : fv_tm b [<=] dom W).
      { eapply F1_fv_cof. intros x Hx. exact (proj1 (IHb x Hx)). }
      simpl. split; fsetdec.
    - intros W psi b psi0 a B A tb IHb ta IHa.
      destruct IHb as [Hb HP], IHa as [Ha HA]. simpl in HP. simpl.
      split; [fsetdec|].
      apply F1_fv_open; [fsetdec|exact Ha].
    - intros W psi a B A psi0 s ta IHa tB IHB d.
      split; [exact (proj1 IHa)|exact (proj1 IHB)].
    - intros W psi psi0 a psi1 A psi2 s t IH.
      destruct IH as [IH _]. simpl in IH. simpl. split; fsetdec.
    - intros W psi psi0 a b psi1 A s2 psi2 s1 ta IHa tb IHb tA IHA r le1 le2.
      destruct IHa as [Ha _], IHb as [Hb _], IHA as [HA _]. simpl. split; fsetdec.
    - intros L W psi a b B a1 psi0 A psi1 s a0 psi2 s1 tB IHB ta IHa tb IHb tA IHA.
      destruct IHa as [Ha HC], IHb as [Hb _]. simpl in HC.
      assert (HB : fv_tm B [<=] dom W).
      { eapply F1_fv_cof. intros x Hx. exact (proj1 (IHB x Hx)). }
      simpl. split; [fsetdec|].
      apply F1_fv_open; [exact HB|fsetdec].
    - intros W psi psi0 A s2 s1 t IH r.
      destruct IH as [IH _]. simpl. split; fsetdec.
    - intros W psi psi0 a A psi1 s ta IHa tT IHT.
      destruct IHa as [Ha HA], IHT as [HT _]. simpl in HT. simpl. split; fsetdec.
    - intros W psi psi0 a A t IH le.
      destruct IH as [Ha HT]. simpl in HT. simpl. split; fsetdec.
    - intros L W psi psi0 A B s3 s1 s2 tA IHA tB IHB r.
      destruct IHA as [IHA _].
      assert (HB : fv_tm B [<=] dom W).
      { eapply F1_fv_cof. intros x Hx. exact (proj1 (IHB x Hx)). }
      simpl. split; fsetdec.
    - intros W psi a psi0 b A B psi1 s tS IHS ta IHa tb IHb.
      destruct IHS as [HS _], IHa as [Ha _], IHb as [Hb _]. simpl in HS. simpl.
      split; fsetdec.
    - intros W psi psi0 a A B t IH le.
      destruct IH as [Ha HS]. simpl in HS. simpl. split; fsetdec.
    - intros W psi psi0 a B A t IH t1 IH1.
      destruct IH as [Ha HS]. simpl in HS. simpl.
      split; [fsetdec|].
      apply F1_fv_open; [fsetdec|simpl; exact Ha].
    - intros. simpl. split; fsetdec.
    - intros. simpl. split; fsetdec.
    - intros. simpl. split; fsetdec.
    - intros. simpl. split; fsetdec.
    - intros. simpl. split; fsetdec.
    - intros W psi a b0 b1 A ta IHa tb0 IHb0 tb1 IHb1.
      destruct IHa as [Ha _], IHb0 as [Hb HA], IHb1 as [Hc _]. simpl.
      split; fsetdec. }
  exact (proj2 H).
Qed.

Lemma F1_COk_of : forall W psi' psi0 a, lc_tm a -> uniq (labels W) ->
  (psi0 <= psi' -> GOk (labels W) psi' a) -> COk (labels W) psi' psi0 a.
Proof.
  intros W psi' psi0 a Hlc Hu H.
  destruct (psi0 <= psi') eqn:E.
  - apply CO_Leq; [exact E|]. apply H. reflexivity.
  - apply CO_NLeq; [exact Hlc| |exact Hu].
    intro H1. unfold is_true in H1. rewrite E in H1. discriminate.
Qed.

Lemma F1_uniq_Typing : forall W psi a A, Typing W psi a A -> uniq (labels W).
Proof.
  intros. apply F1_uniq_labels. apply Ctx_uniq. eapply Typing_Ctx. eassumption.
Qed.

Lemma Typing_GOk : forall W psi a A, Typing W psi a A -> forall psi', psi <= psi' ->
  GOk (labels W) psi' a.
Proof.
  assert (H : (forall W, Ctx W -> True) /\
              (forall W psi a A, Typing W psi a A -> forall psi', psi <= psi' -> GOk (labels W) psi' a)).
  { apply (F1_Ctx_Typing_mut
      (P := fun W _ => True)
      (P0 := fun W psi a A _ => forall psi', psi <= psi' -> GOk (labels W) psi' a)).
    - intros; exact I.
    - intros; exact I.
    - intros W psi s1 s2 c _ ax psi' le.
      apply GO_Type. apply F1_uniq_labels. apply Ctx_uniq. exact c.
    - intros W psi x A psi0 c _ le b psi' le'.
      eapply GO_Var; [|exact (F1_le_trans le le')|].
      + apply F1_uniq_labels. apply Ctx_uniq. exact c.
      + eapply F1_binds_labels. exact b.
    - intros L W psi psi0 A B s3 s1 s2 tA IHA tB IHB r psi' le.
      eapply GO_Pi with (L := L); [apply IHA; exact le|].
      intros x Hx. apply IHB; assumption.
    - intros L W psi psi0 A b B psi1 s tb IHb tP IHP psi' le.
      eapply GO_Abs with (L := L).
      + apply Typing_lc in tP. destruct tP as [tP _]. apply F1_lc_Pi_inv in tP. exact (proj1 tP).
      + intros x Hx. apply IHb; assumption.
    - intros W psi b psi0 a B A tb IHb ta IHa psi' le.
      apply GO_App; [apply IHb; exact le|].
      apply F1_COk_of.
      + exact (proj1 (Typing_lc ta)).
      + eapply F1_uniq_Typing. exact ta.
      + intros. apply IHa. assumption.
    - intros W psi a B A psi0 s ta IHa tB IHB d psi' le. apply IHa; exact le.
    - intros W psi psi0 a psi1 A psi2 s t IH psi' le.
      apply GO_Refl. eapply F1_uniq_Typing. exact t.
    - intros W psi psi0 a b psi1 A s2 psi2 s1 ta IHa tb IHb tA IHA r le1 le2 psi' le.
      assert (le3 : psi0 <= psi') by exact (F1_le_trans le2 le).
      apply GO_CEq.
      + exact (proj1 (Typing_lc tA)).
      + apply IHa. exact (F1_le_trans le1 le3).
      + apply IHb. exact (F1_le_trans le1 le3).
      + exact le3.
    - intros L W psi a b B a1 psi0 A psi1 s a0 psi2 s1 tB IHB ta IHa tb IHb tA IHA psi' le.
      apply GO_Transp; [apply IHa; exact le|apply IHb; exact le].
    - intros W psi psi0 A s2 s1 t IH r psi' le.
      apply GO_T. apply IH. exact le.
    - intros W psi psi0 a A psi1 s ta IHa tT IHT psi' le.
      apply GO_Box. apply F1_COk_of.
      + exact (proj1 (Typing_lc ta)).
      + eapply F1_uniq_Typing. exact ta.
      + intros. apply IHa. assumption.
    - intros W psi psi0 a A t IH le psi' le'.
      apply GO_Unbox; [apply IH; exact le'|exact (F1_le_trans le le')].
    - intros L W psi psi0 A B s3 s1 s2 tA IHA tB IHB r psi' le.
      eapply GO_SSigma with (L := L); [apply IHA; exact le|].
      intros x Hx. apply IHB; assumption.
    - intros W psi a psi0 b A B psi1 s tS IHS ta IHa tb IHb psi' le.
      apply GO_SPair; [|apply IHb; exact le].
      apply F1_COk_of.
      + exact (proj1 (Typing_lc ta)).
      + eapply F1_uniq_Typing. exact ta.
      + intros. apply IHa. assumption.
    - intros W psi psi0 a A B t IH le psi' le'.
      apply GO_Proj1; [apply IH; exact le'|exact (F1_le_trans le le')].
    - intros W psi psi0 a B A t IH t1 IH1 psi' le.
      apply GO_Proj2. apply IH. exact le.
    - intros W psi s c _ r psi' le. apply GO_TyUnit. apply F1_uniq_labels. apply Ctx_uniq. exact c.
    - intros W psi psi0 s t IH psi' le. apply GO_TmUnit. eapply F1_uniq_Typing. exact t.
    - intros W psi s c _ r psi' le. apply GO_Bool. apply F1_uniq_labels. apply Ctx_uniq. exact c.
    - intros W psi psi0 s t IH psi' le. apply GO_True. eapply F1_uniq_Typing. exact t.
    - intros W psi psi0 s t IH psi' le. apply GO_False. eapply F1_uniq_Typing. exact t.
    - intros W psi a b0 b1 A ta IHa tb0 IHb0 tb1 IHb1 psi' le.
      apply GO_If; [apply IHa; exact le|apply IHb0; exact le|apply IHb1; exact le]. }
  exact (proj2 H).
Qed.

Lemma Typing_refl : forall W psi a A, Typing W psi a A -> forall psi', psi <= psi' ->
  GDefEq (labels W) psi' a a.
Proof.
  intros W psi a A H psi' le.
  apply GOk_GDefEq. eapply Typing_GOk; eassumption.
Qed.


(* ======== M_F2 ======== *)

Scheme F2_Typing_ind := Induction for Typing Sort Prop
  with F2_Ctx_ind := Induction for Ctx Sort Prop.
Combined Scheme F2_Typing_mutind from F2_Typing_ind, F2_Ctx_ind.

Lemma F2_uniq_labels : forall W, uniq W -> uniq (labels W).
Proof.
  induction W as [|[y [p A]] W IH]; intros H; [constructor|].
  unfold labels in *. simpl.
  inversion H; subst. constructor; [apply IH; assumption|].
  rewrite dom_map. assumption.
Qed.

Lemma F2_binds_labels_weaken : forall x p G2 G1 G3,
  binds x p (labels (G2 ++ G1)) -> binds x p (labels (G2 ++ G3 ++ G1)).
Proof.
  intros x p G2 G1 G3 H. rewrite labels_app in H. rewrite labels_app.
  destruct (binds_app_1 _ _ _ _ _ H) as [H1|H1].
  - apply binds_app_2. exact H1.
  - apply binds_app_3. rewrite labels_app. apply binds_app_3. exact H1.
Qed.

Lemma F2_binds_weaken : forall x a (G2 G1 G3 : context),
  binds x a (G2 ++ G1) -> binds x a (G2 ++ G3 ++ G1).
Proof.
  intros x a G2 G1 G3 H.
  destruct (binds_app_1 _ _ _ _ _ H) as [H1|H1].
  - apply binds_app_2. exact H1.
  - apply binds_app_3. apply binds_app_3. exact H1.
Qed.

Lemma F2_DefEq_weaken : forall P A B, DefEq P A B -> forall G2 G1 G3,
  P = labels (G2 ++ G1) -> Ctx (G2 ++ G3 ++ G1) ->
  DefEq (labels (G2 ++ G3 ++ G1)) A B.
Proof.
  intros P A B H. induction H as [P a b psi H | P a b b0 H1 IH1 H2 IH2];
    intros G2 G1 G3 Heq HC.
  - apply E_One with (psi := psi). subst P.
    apply (GDefEq_weaken H).
    + apply F2_uniq_labels. exact (Ctx_uniq HC).
    + intros x p Hb. apply F2_binds_labels_weaken. exact Hb.
  - eapply E_Trans; [apply IH1|apply IH2]; eauto.
Qed.

Lemma F2_Pi_inv : forall W psi t C, Typing W psi t C -> forall p A B, t = a_Pi p A B ->
  exists s psi', Typing W psi' A (a_Type s).
Proof.
  intros W psi t C H.
  induction H as [W psi s1 s2 HC Hax | W psi x A psi0 HC Hle Hb
    | L W psi psi0 A B s3 s1 s2 HA IHA HB IHB Hr | L W psi psi0 A b B psi1 s HB IHB HP IHP
    | W psi b psi0 a B A H1 IH1 H2 IH2 | W psi a B A psi0 s H1 IH1 H2 IH2 HD
    | | | | | | | | | | | | | | | | ];
    intros p0 A0 B0 Heq; try discriminate Heq.
  - injection Heq as -> -> ->. eauto.
  - eapply IH1; eauto.
Qed.

Lemma F2_CG : forall P psi psi0 s t, (psi0 <= psi -> GDefEq P psi s t) ->
  lc_tm s -> lc_tm t -> uniq P -> CGDefEq P psi psi0 s t.
Proof.
  intros P psi psi0 s t H l1 l2 u.
  destruct (Bool.bool_dec (psi0 <= psi) true) as [Hle|Hle].
  - apply CGE_Leq; [exact Hle|exact (H Hle)].
  - apply CGE_NLeq; assumption.
Qed.

Lemma Typing_weaken : forall G psi a A, Typing G psi a A -> forall G2 G1 G3,
  G = G2 ++ G1 -> Ctx (G2 ++ G3 ++ G1) -> Typing (G2 ++ G3 ++ G1) psi a A.
Proof.
  intros G psi a A H.
  induction H as [ W psi s1 s2 HCt Hax | W psi x A psi0 HCt Hle Hb
    | L W psi psi0 A B s3 s1 s2 HA IHA HB IHB Hr
    | L W psi psi0 A b B psi1 s HB IHB HP IHP
    | W psi b psi0 a B A H1 IH1 H2 IH2
    | W psi a B A psi0 s H1 IH1 H2 IH2 HD
    | W psi psi0 a psi1 A psi2 s H IH
    | W psi psi0 a b psi1 A s2 psi2 s1 H1 IH1 H2 IH2 H3 IH3 Hr Hl1 Hl2
    | L W psi a b B a1 psi0 A psi1 s a0 psi2 s1 HB IHB H1 IH1 H2 IH2 H3 IH3
    | W psi psi0 A s2 s1 H IH Hr
    | W psi psi0 a A psi1 s H1 IH1 H2 IH2
    | W psi psi0 a A H IH Hl
    | L W psi psi0 A B s3 s1 s2 HA IHA HB IHB Hr
    | W psi a psi0 b A B psi1 s H1 IH1 H2 IH2 H3 IH3
    | W psi psi0 a A B H IH Hl
    | W psi psi0 a B A H1 IH1 H2 IH2
    | W psi s HCt Hr
    | W psi psi0 s H IH
    | W psi s HCt Hr
    | W psi psi0 s H IH
    | W psi psi0 s H IH
    | W psi a b0 b1 A H1 IH1 H2 IH2 H3 IH3 ];
    intros G2' G1' G3' Heq HC; subst.
  - apply T_Type; assumption.
  - apply T_Var with (psi0 := psi0); try assumption. apply F2_binds_weaken. assumption.
  - (* Pi *)
    pose proof (IHA G2' G1' G3' eq_refl HC) as HA'.
    apply T_Pi with (L := L \u dom (G2' ++ G3' ++ G1')) (s1 := s1) (s2 := s2); try assumption.
    intros y Hy.
    assert (HyL : y \notin L) by fsetdec.
    assert (HyD : y \notin dom (G2' ++ G3' ++ G1')) by fsetdec.
    apply (IHB y HyL ((y ~ (psi0, A)) ++ G2') G1' G3' eq_refl).
    exact (Ctx_Cons _ _ psi0 _ _ _ HC HA' HyD).
  - (* Abs *)
    pose proof (IHP G2' G1' G3' eq_refl HC) as HP'.
    destruct (F2_Pi_inv HP' eq_refl) as [s1 [psi' HA']].
    apply T_Abs with (L := L \u dom (G2' ++ G3' ++ G1')) (psi1 := psi1) (s := s); try assumption.
    intros y Hy.
    assert (HyL : y \notin L) by fsetdec.
    assert (HyD : y \notin dom (G2' ++ G3' ++ G1')) by fsetdec.
    apply (IHB y HyL ((y ~ (psi0, A)) ++ G2') G1' G3' eq_refl).
    exact (Ctx_Cons _ _ psi0 _ _ _ HC HA' HyD).
  - eapply T_App; eauto.
  - eapply T_Conv; eauto.
    eapply F2_DefEq_weaken; eauto.
  - eapply T_Refl; eauto.
  - eapply T_CEq; eauto.
  - (* Transp *)
    pose proof (IH3 G2' G1' G3' eq_refl HC) as HA'.
    eapply T_Transp with (L := L \u dom (G2' ++ G3' ++ G1')) (A := A) (psi1 := psi1) (psi0 := psi0) (a0 := a0) (psi2 := psi2) (s1 := s1) (s := s);
      try solve [eauto].
    intros y Hy.
    assert (HyL : y \notin L) by fsetdec.
    assert (HyD : y \notin dom (G2' ++ G3' ++ G1')) by fsetdec.
    apply (IHB y HyL ((y ~ (psi1, A)) ++ G2') G1' G3' eq_refl).
    exact (Ctx_Cons _ _ psi1 _ _ _ HC HA' HyD).
  - eapply T_T; eauto.
  - eapply T_Box; eauto.
  - eapply T_Unbox; eauto.
  - (* SSigma *)
    pose proof (IHA G2' G1' G3' eq_refl HC) as HA'.
    apply T_SSigma with (L := L \u dom (G2' ++ G3' ++ G1')) (s1 := s1) (s2 := s2); try assumption.
    intros y Hy.
    assert (HyL : y \notin L) by fsetdec.
    assert (HyD : y \notin dom (G2' ++ G3' ++ G1')) by fsetdec.
    apply (IHB y HyL ((y ~ (psi0, A)) ++ G2') G1' G3' eq_refl).
    exact (Ctx_Cons _ _ psi0 _ _ _ HC HA' HyD).
  - eapply T_SPair; eauto.
  - eapply T_Proj1; eauto.
  - eapply T_Proj2; eauto.
  - eapply T_TyUnit; eauto.
  - eapply T_TmUnit; eauto.
  - eapply T_Bool; eauto.
  - eapply T_True; eauto.
  - eapply T_False; eauto.
  - eapply T_If; eauto.
Qed.

Lemma F2_weaken_front : forall G1 G3 psi a A, Typing G1 psi a A -> Ctx (G3 ++ G1) ->
  Typing (G3 ++ G1) psi a A.
Proof.
  intros G1 G3 psi a A H HC.
  exact (@Typing_weaken G1 psi a A H nil G1 G3 eq_refl HC).
Qed.

Lemma Ctx_binds_typing : forall W x psi0 A, Ctx W -> binds x (psi0, A) W ->
  exists psi s, Typing W psi A (a_Type s).
Proof.
  intros W x psi0 A HC. revert x psi0 A.
  induction HC as [|W y p B psi s HC IHC HT Hn]; intros x psi0 A Hb.
  - inversion Hb.
  - assert (HC' : Ctx (y ~ (p, B) ++ W)) by exact (Ctx_Cons _ _ _ _ _ _ HC HT Hn).
    destruct (binds_cons_iff _ x y (psi0, A) (p, B) W) as [Hi _].
    destruct (Hi Hb) as [[-> E]|Hb'].
    + injection E as <- <-. exists psi, s.
      exact (F2_weaken_front HT HC').
    + destruct (IHC _ _ _ Hb') as [psi' [s' HT']]. exists psi', s'.
      exact (F2_weaken_front HT' HC').
Qed.

Lemma DefEq_subst : forall P X Y, DefEq P X Y ->
  forall G2 x psi0 A G1 s, P = labels (G2 ++ (x ~ (psi0, A)) ++ G1) -> Typing G1 psi0 s A ->
  DefEq (labels (subst_ctx s x G2 ++ G1)) (subst_tm s x X) (subst_tm s x Y).
Proof.
  intros P X Y H. induction H as [P a b psi H | P a b b0 H1 IH1 H2 IH2];
    intros G2 x psi0 A G1 s Heq Hs.
  - apply E_One with (psi := psi).
    rewrite labels_app labels_subst_ctx.
    refine (@GDefEq_subst P psi a b H (labels G2) x psi0 (labels G1) s s _ _).
    + rewrite Heq labels_app labels_app. reflexivity.
    + destruct (Typing_lc Hs) as [lcs _].
      apply F2_CG; try assumption.
      * intros Hle. exact (Typing_refl Hs Hle).
      * apply F2_uniq_labels. exact (Ctx_uniq (Typing_Ctx Hs)).
  - eapply E_Trans; [eapply IH1|eapply IH2]; eauto.
Qed.

Lemma F2_dom_subst_ctx : forall s x G, dom (subst_ctx s x G) [=] dom G.
Proof. intros. unfold subst_ctx. apply dom_map. Qed.

Lemma F2_binds_subst_ctx : forall s x y p A G, binds y (p, A) G ->
  binds y (p, subst_tm s x A) (subst_ctx s x G).
Proof.
  intros. unfold subst_ctx.
  change (p, subst_tm s x A) with ((fun '(psi, T) => (psi, subst_tm s x T)) (p, A)).
  apply binds_map. assumption.
Qed.

Lemma F2_notin_subst : forall s x G2 (a : grade * tm) G1 y,
  y \notin dom (G2 ++ (x ~ a) ++ G1) -> y \notin dom (subst_ctx s x G2 ++ G1).
Proof.
  intros s x G2 a G1 y H.
  pose proof (dom_app _ G2 ((x ~ a) ++ G1)).
  pose proof (dom_app _ (x ~ a) G1).
  pose proof (F2_dom_subst_ctx s x G2).
  pose proof (dom_app _ (subst_ctx s x G2) G1).
  fsetdec.
Qed.

Lemma F2_uniq_notin : forall G2 x (a : grade * tm) G1,
  uniq (G2 ++ (x ~ a) ++ G1) -> x \notin dom G1.
Proof.
  intros G2 x a G1 H.
  apply uniq_app_2 in H. apply uniq_cons_iff in H. destruct H as [_ H]. exact H.
Qed.

Lemma F2_fv_binds : forall G x psi0 A z, Ctx G -> binds x (psi0, A) G ->
  z \in fv_tm A -> z \in dom G.
Proof.
  intros G x psi0 A z HC Hb Hz.
  destruct (Ctx_binds_typing HC Hb) as [psi [s HT]].
  exact (proj1 (Typing_fv HT) z Hz).
Qed.

Lemma F2_subst_aux :
  (forall W psi c C, Typing W psi c C ->
   forall G2 x psi0 A G1 s, W = G2 ++ (x ~ (psi0, A)) ++ G1 -> Typing G1 psi0 s A ->
   Typing (subst_ctx s x G2 ++ G1) psi (subst_tm s x c) (subst_tm s x C)) /\
  (forall W, Ctx W ->
   forall G2 x psi0 A G1 s, W = G2 ++ (x ~ (psi0, A)) ++ G1 -> Typing G1 psi0 s A ->
   Ctx (subst_ctx s x G2 ++ G1)).
Proof.
  apply (@F2_Typing_mutind
    (fun (W:context) (psi:grade) (c C:tm) (_:Typing W psi c C) => forall G2 x psi0 A G1 s, W = G2 ++ (x ~ (psi0, A)) ++ G1 -> Typing G1 psi0 s A ->
       Typing (subst_ctx s x G2 ++ G1) psi (subst_tm s x c) (subst_tm s x C))
    (fun (W:context) (_:Ctx W) => forall G2 x psi0 A G1 s, W = G2 ++ (x ~ (psi0, A)) ++ G1 -> Typing G1 psi0 s A ->
       Ctx (subst_ctx s x G2 ++ G1))).
  - (* Type *)
    intros W psi s1 s2 HCt IHC Hax G2 x psi0 A G1 s Heq Hs. cbn [subst_tm].
    apply T_Type; [exact (IHC G2 x psi0 A G1 s Heq Hs)|assumption].
  - (* Var *)
    intros W psi y A' psi0' HCt IHC Hle Hb G2 x psi0 A G1 s Heq Hs. subst W.
    pose proof (IHC G2 x psi0 A G1 s eq_refl Hs) as HC2.
    pose proof (Ctx_uniq HCt) as Hu.
    pose proof (F2_uniq_notin Hu) as Hnx.
    destruct (Typing_lc Hs) as [lcs _].
    cbn [subst_tm].
    destruct (y == x) as [->|Hne].
    + assert (Hb2 : binds x (psi0, A) (G2 ++ (x ~ (psi0, A)) ++ G1)).
      { apply binds_app_3. apply binds_app_2. apply binds_one_iff. split; reflexivity. }
      pose proof (binds_unique _ _ _ _ _ Hb Hb2 Hu) as E.
      injection E as <- <-.
      assert (Hfr : x \notin fv_tm A').
      { intro Hin. apply Hnx. exact (proj2 (Typing_fv Hs) x Hin). }
      rewrite (subst_tm_fresh s Hfr).
      exact (Typing_mono (F2_weaken_front Hs HC2) Hle).
    + destruct (binds_app_1 _ _ _ _ _ Hb) as [Hb1|Hb1].
      * apply T_Var with (psi0 := psi0'); try assumption.
        apply binds_app_2. apply F2_binds_subst_ctx. assumption.
      * destruct (binds_app_1 _ _ _ _ _ Hb1) as [Hb2|Hb2].
        { exfalso. apply binds_one_iff in Hb2. destruct Hb2 as [E _]. apply Hne. exact E. }
        { assert (Hfr : x \notin fv_tm A').
          { intro Hin. apply Hnx.
            exact (F2_fv_binds (Typing_Ctx Hs) Hb2 Hin). }
          rewrite (subst_tm_fresh s Hfr).
          apply T_Var with (psi0 := psi0'); try assumption.
          apply binds_app_3. assumption. }
  - (* Pi *)
    intros L W psi psi0 A B s3 s1 s2 HA IHA HB IHB Hr G2 x psi0' A' G1 s Heq Hs. subst W.
    destruct (Typing_lc Hs) as [lcs _].
    cbn [subst_tm].
    apply T_Pi with (L := L \u {{x}}) (s1 := s1) (s2 := s2); try assumption.
    + exact (IHA G2 x psi0' A' G1 s eq_refl Hs).
    + intros y Hy.
      assert (HyL : y \notin L) by fsetdec.
      assert (Hyx : y <> x) by fsetdec.
      pose proof (IHB y HyL ((y ~ (psi0, A)) ++ G2) x psi0' A' G1 s eq_refl Hs) as H.
      rewrite (subst_tm_open_var B Hyx lcs) in H.
      exact H.
  - (* Abs *)
    intros L W psi psi0 A b B psi1 s HB IHB HP IHP G2 x psi0' A' G1 s0 Heq Hs. subst W.
    destruct (Typing_lc Hs) as [lcs _].
    cbn [subst_tm].
    apply T_Abs with (L := L \u {{x}}) (psi1 := psi1) (s := s).
    + intros y Hy.
      assert (HyL : y \notin L) by fsetdec.
      assert (Hyx : y <> x) by fsetdec.
      pose proof (IHB y HyL ((y ~ (psi0, A)) ++ G2) x psi0' A' G1 s0 eq_refl Hs) as H.
      rewrite (subst_tm_open_var b Hyx lcs) in H.
      rewrite (subst_tm_open_var B Hyx lcs) in H.
      exact H.
    + exact (IHP G2 x psi0' A' G1 s0 eq_refl Hs).
  - (* App *)
    intros W psi b psi0 a B A H1 IH1 H2 IH2 G2 x psi0' A' G1 s Heq Hs.
    destruct (Typing_lc Hs) as [lcs _].
    cbn [subst_tm]. rewrite (subst_tm_open B a x lcs).
    eapply T_App; [exact (IH1 G2 x psi0' A' G1 s Heq Hs)|exact (IH2 G2 x psi0' A' G1 s Heq Hs)].
  - (* Conv *)
    intros W psi a B A psi0 s H1 IH1 H2 IH2 HD G2 x psi0' A' G1 s0 Heq Hs.
    eapply T_Conv.
    + exact (IH1 G2 x psi0' A' G1 s0 Heq Hs).
    + exact (IH2 G2 x psi0' A' G1 s0 Heq Hs).
    + subst W. exact (@DefEq_subst _ _ _ HD G2 x psi0' A' G1 s0 eq_refl Hs).
  - (* Refl *)
    intros W psi psi0 a psi1 A psi2 s H IH G2 x psi0' A' G1 s0 Heq Hs.
    cbn [subst_tm].
    eapply T_Refl. exact (IH G2 x psi0' A' G1 s0 Heq Hs).
  - (* CEq *)
    intros W psi psi0 a b psi1 A s2 psi2 s1 H1 IH1 H2 IH2 H3 IH3 Hr Hl1 Hl2 G2 x psi0' A' G1 s Heq Hs.
    cbn [subst_tm].
    eapply T_CEq; try eassumption.
    + exact (IH1 G2 x psi0' A' G1 s Heq Hs).
    + exact (IH2 G2 x psi0' A' G1 s Heq Hs).
    + exact (IH3 G2 x psi0' A' G1 s Heq Hs).
  - (* Transp *)
    intros L W psi a b B a1 psi0 A psi1 s a0 psi2 s1 HB IHB H1 IH1 H2 IH2 H3 IH3
      G2 x psi0' A' G1 s' Heq Hs.
    subst W.
    destruct (Typing_lc Hs) as [lcs _].
    cbn [subst_tm]. rewrite (subst_tm_open B a1 x lcs).
    pose proof (IH2 G2 x psi0' A' G1 s' eq_refl Hs) as H2'.
    rewrite (subst_tm_open B a0 x lcs) in H2'.
    eapply T_Transp with (L := L \u {{x}}) (s := s) (s1 := s1) (psi2 := psi2).
    + intros y Hy.
      assert (HyL : y \notin L) by fsetdec.
      assert (Hyx : y <> x) by fsetdec.
      pose proof (IHB y HyL ((y ~ (psi1, A)) ++ G2) x psi0' A' G1 s' eq_refl Hs) as H.
      rewrite (subst_tm_open_var B Hyx lcs) in H.
      exact H.
    + exact (IH1 G2 x psi0' A' G1 s' eq_refl Hs).
    + exact H2'.
    + exact (IH3 G2 x psi0' A' G1 s' eq_refl Hs).
  - (* T *)
    intros W psi psi0 A s2 s1 H IH Hr G2 x psi0' A' G1 s Heq Hs. cbn [subst_tm].
    eapply T_T; [exact (IH G2 x psi0' A' G1 s Heq Hs)|exact Hr].
  - (* Box *)
    intros W psi psi0 a A psi1 s H1 IH1 H2 IH2 G2 x psi0' A' G1 s' Heq Hs. cbn [subst_tm].
    eapply T_Box; [exact (IH1 G2 x psi0' A' G1 s' Heq Hs)|exact (IH2 G2 x psi0' A' G1 s' Heq Hs)].
  - (* Unbox *)
    intros W psi psi0 a A H IH Hl G2 x psi0' A' G1 s Heq Hs. cbn [subst_tm].
    eapply T_Unbox; [exact (IH G2 x psi0' A' G1 s Heq Hs)|exact Hl].
  - (* SSigma *)
    intros L W psi psi0 A B s3 s1 s2 HA IHA HB IHB Hr G2 x psi0' A' G1 s Heq Hs. subst W.
    destruct (Typing_lc Hs) as [lcs _].
    cbn [subst_tm].
    apply T_SSigma with (L := L \u {{x}}) (s1 := s1) (s2 := s2); try assumption.
    + exact (IHA G2 x psi0' A' G1 s eq_refl Hs).
    + intros y Hy.
      assert (HyL : y \notin L) by fsetdec.
      assert (Hyx : y <> x) by fsetdec.
      pose proof (IHB y HyL ((y ~ (psi0, A)) ++ G2) x psi0' A' G1 s eq_refl Hs) as H.
      rewrite (subst_tm_open_var B Hyx lcs) in H.
      exact H.
  - (* SPair *)
    intros W psi a psi0 b A B psi1 s H1 IH1 H2 IH2 H3 IH3 G2 x psi0' A' G1 s' Heq Hs.
    destruct (Typing_lc Hs) as [lcs _].
    cbn [subst_tm].
    pose proof (IH3 G2 x psi0' A' G1 s' Heq Hs) as H3'.
    rewrite (subst_tm_open B a x lcs) in H3'.
    eapply T_SPair; [exact (IH1 G2 x psi0' A' G1 s' Heq Hs)|exact (IH2 G2 x psi0' A' G1 s' Heq Hs)|exact H3'].
  - (* Proj1 *)
    intros W psi psi0 a A B H IH Hl G2 x psi0' A' G1 s Heq Hs. cbn [subst_tm].
    eapply T_Proj1; [exact (IH G2 x psi0' A' G1 s Heq Hs)|exact Hl].
  - (* Proj2 *)
    intros W psi psi0 a B A H1 IH1 H2 IH2 G2 x psi0' A' G1 s Heq Hs.
    destruct (Typing_lc Hs) as [lcs _].
    cbn [subst_tm]. 
    pose proof (subst_tm_open B (a_Proj1 psi0 a) x lcs) as E. cbn [subst_tm] in E. rewrite E.
    eapply T_Proj2; [exact (IH1 G2 x psi0' A' G1 s Heq Hs)|exact (IH2 G2 x psi0' A' G1 s Heq Hs)].
  - (* TyUnit *)
    intros W psi s HCt IHC Hr G2 x psi0 A G1 s' Heq Hs. cbn [subst_tm].
    apply T_TyUnit; [exact (IHC G2 x psi0 A G1 s' Heq Hs)|assumption].
  - (* TmUnit *)
    intros W psi psi0 s H IH G2 x psi0' A' G1 s' Heq Hs. cbn [subst_tm].
    eapply T_TmUnit. exact (IH G2 x psi0' A' G1 s' Heq Hs).
  - (* Bool *)
    intros W psi s HCt IHC Hr G2 x psi0 A G1 s' Heq Hs. cbn [subst_tm].
    apply T_Bool; [exact (IHC G2 x psi0 A G1 s' Heq Hs)|assumption].
  - (* True *)
    intros W psi psi0 s H IH G2 x psi0' A' G1 s' Heq Hs. cbn [subst_tm].
    eapply T_True. exact (IH G2 x psi0' A' G1 s' Heq Hs).
  - (* False *)
    intros W psi psi0 s H IH G2 x psi0' A' G1 s' Heq Hs. cbn [subst_tm].
    eapply T_False. exact (IH G2 x psi0' A' G1 s' Heq Hs).
  - (* If *)
    intros W psi a b0 b1 A H1 IH1 H2 IH2 H3 IH3 G2 x psi0' A' G1 s Heq Hs. cbn [subst_tm].
    eapply T_If; [exact (IH1 G2 x psi0' A' G1 s Heq Hs)|exact (IH2 G2 x psi0' A' G1 s Heq Hs)
      |exact (IH3 G2 x psi0' A' G1 s Heq Hs)].
  - (* Ctx nil *)
    intros G2 x psi0 A G1 s Heq Hs. destruct G2; discriminate.
  - (* Ctx cons *)
    intros W y p B psi s HC IHC HT IHT Hn G2 x psi0 A G1 s' Heq Hs.
    destruct G2 as [|[y' [p' B']] G2'].
    + simpl in Heq. injection Heq as _ _ _ <-. exact HC.
    + injection Heq as E1 E2 E3 E4. subst y' p' B' W.
      simpl. 
      eapply Ctx_Cons.
      * exact (IHC G2' x psi0 A G1 s' eq_refl Hs).
      * exact (IHT G2' x psi0 A G1 s' eq_refl Hs).
      * exact (F2_notin_subst Hn).
Qed.

Lemma Typing_subst : forall W psi c C, Typing W psi c C ->
  forall G2 x psi0 A G1 s, W = G2 ++ (x ~ (psi0, A)) ++ G1 -> Typing G1 psi0 s A ->
  Typing (subst_ctx s x G2 ++ G1) psi (subst_tm s x c) (subst_tm s x C).
Proof. exact (proj1 F2_subst_aux). Qed.

Lemma Typing_open : forall L W psi psi0 A c C s,
  (forall x, x \notin L -> Typing ((x ~ (psi0, A)) ++ W) psi
        (open_tm_wrt_tm c (a_Var_f x)) (open_tm_wrt_tm C (a_Var_f x))) ->
  Typing W psi0 s A -> Typing W psi (open_tm_wrt_tm c s) (open_tm_wrt_tm C s).
Proof.
  intros L W psi psi0 A c C s H Hs.
  destruct (atom_fresh (L \u fv_tm c \u fv_tm C)) as [x Hx].
  assert (HxL : x \notin L) by fsetdec.
  assert (Hxc : x \notin fv_tm c) by fsetdec.
  assert (HxC : x \notin fv_tm C) by fsetdec.
  pose proof (@Typing_subst _ _ _ _ (H x HxL) nil x psi0 A W s eq_refl Hs) as H1.
  simpl in H1.
  rewrite <- (subst_tm_intro s Hxc) in H1.
  rewrite <- (subst_tm_intro s HxC) in H1.
  exact H1.
Qed.

Lemma DefEq_open : forall L W psi0 A X Y s,
  (forall x, x \notin L -> DefEq ((x ~ psi0) ++ labels W)
        (open_tm_wrt_tm X (a_Var_f x)) (open_tm_wrt_tm Y (a_Var_f x))) ->
  Typing W psi0 s A -> DefEq (labels W) (open_tm_wrt_tm X s) (open_tm_wrt_tm Y s).
Proof.
  intros L W psi0 A X Y s H Hs.
  destruct (atom_fresh (L \u fv_tm X \u fv_tm Y)) as [x Hx].
  assert (HxL : x \notin L) by fsetdec.
  assert (HxX : x \notin fv_tm X) by fsetdec.
  assert (HxY : x \notin fv_tm Y) by fsetdec.
  pose proof (@DefEq_subst _ _ _ (H x HxL) nil x psi0 A W s eq_refl Hs) as H1.
  simpl in H1.
  rewrite <- (subst_tm_intro s HxX) in H1.
  rewrite <- (subst_tm_intro s HxY) in H1.
  exact H1.
Qed.

Lemma DefEq_transport : forall L W psi0 psi1 A B s a0 a1,
  (forall x, x \notin L -> Typing ((x ~ (psi1, A)) ++ W) psi0
        (open_tm_wrt_tm B (a_Var_f x)) (a_Type s)) ->
  DefEqGe psi0 (labels W) a0 a1 ->
  DefEq (labels W) (open_tm_wrt_tm B a0) (open_tm_wrt_tm B a1).
Proof.
  intros L W psi0 psi1 A B s a0 a1 H Hd.
  remember (labels W) as P eqn:HP.
  induction Hd as [P psi a b Hle Hg | P a b b0 H1 IH1 H2 IH2]; subst P.
  - apply E_One with (psi := psi).
    destruct (GDefEq_lc Hg) as [lc0 lc1].
    destruct (GDefEq_GOk Hg) as [Hok _].
    apply (GDefEq_open (L := L) (psi0 := psi1)).
    + intros y Hy.
      apply GOk_GDefEq.
      pose proof (Typing_GOk (H y Hy) Hle) as H'.
      exact H'.
    + apply F2_CG; try assumption.
      * intros _. exact Hg.
      * exact (GOk_uniq Hok).
  - eapply E_Trans; [exact (IH1 eq_refl)|exact (IH2 eq_refl)].
Qed.

(* ======== M_I ======== *)

Ltac I_ih E := match goal with IH : _ = _ -> _ |- _ => constr:(IH E) end.

Lemma I_DefEq_Type : forall W psi a A s, Typing W psi a A -> DefEq (labels W) (a_Type s) (a_Type s).
Proof.
  intros W psi a A s H.
  apply (E_One _ _ _ psi).
  apply GE_Type. eapply GOk_uniq. eapply Typing_GOk; [exact H | apply Order.POrderTheory.lexx].
  Unshelve. all: try exact psi.
Qed.

Lemma Typing_Pi_inv : forall W psi p A B T, Typing W psi (a_Pi p A B) T ->
  exists L s1 s2 s3, Typing W psi A (a_Type s1) /\
    (forall x, x \notin L -> Typing ((x ~ (p, A)) ++ W) psi (open_tm_wrt_tm B (a_Var_f x)) (a_Type s2)) /\
    rule_pi s1 s2 s3 /\ DefEq (labels W) (a_Type s3) T.
Proof.
  intros W psi p A B T H.
  remember (a_Pi p A B) as t eqn:E.
  induction H; try discriminate.
  - injection E as <- <- <-.
    exists L, s1, s2, s3. repeat split; auto.
    eapply I_DefEq_Type; eassumption.
  - destruct (ltac:(let c := I_ih E in exact c)) as (L & s1 & s2 & s3 & h1 & h2 & h3 & h4).
    exists L, s1, s2, s3. repeat split; auto.
    eapply E_Trans; eauto.
Qed.

Lemma Typing_SSigma_inv : forall W psi p A B T, Typing W psi (a_SSigma p A B) T ->
  exists L s1 s2 s3, Typing W psi A (a_Type s1) /\
    (forall x, x \notin L -> Typing ((x ~ (p, A)) ++ W) psi (open_tm_wrt_tm B (a_Var_f x)) (a_Type s2)) /\
    rule_sig s1 s2 s3 /\ DefEq (labels W) (a_Type s3) T.
Proof.
  intros W psi p A B T H.
  remember (a_SSigma p A B) as t eqn:E.
  induction H; try discriminate.
  - destruct (ltac:(let c := I_ih E in exact c)) as (L & s1 & s2 & s3 & h1 & h2 & h3 & h4).
    exists L, s1, s2, s3. repeat split; auto.
    eapply E_Trans; eauto.
  - injection E as <- <- <-.
    exists L, s1, s2, s3. repeat split; auto.
    eapply I_DefEq_Type; eassumption.
Qed.

Lemma Typing_T_inv : forall W psi p A T, Typing W psi (a_T p A) T ->
  exists s1 s2, Typing W psi A (a_Type s1) /\ rule_t s1 s2 /\ DefEq (labels W) (a_Type s2) T.
Proof.
  intros W psi p A T H.
  remember (a_T p A) as t eqn:E.
  induction H; try discriminate.
  - destruct (ltac:(let c := I_ih E in exact c)) as (s1 & s2 & h1 & h2 & h3).
    exists s1, s2. repeat split; auto.
    eapply E_Trans; eauto.
  - injection E as <- <-.
    exists s1, s2. repeat split; auto.
    eapply I_DefEq_Type; eassumption.
Qed.

Lemma Typing_CEq_inv : forall W psi p a b q A T, Typing W psi (a_CEq p a b q A) T ->
  exists s1 s2 psi2, Typing W q a A /\ Typing W q b A /\ Typing W psi2 A (a_Type s1) /\
    rule_eq s1 s2 /\ q <= p /\ p <= psi /\ DefEq (labels W) (a_Type s2) T.
Proof.
  intros W psi p a b q A T H.
  remember (a_CEq p a b q A) as t eqn:E.
  induction H; try discriminate.
  - destruct (ltac:(let c := I_ih E in exact c)) as (s1 & s2 & psi2 & h1 & h2 & h3 & h4 & h5 & h6 & h7).
    exists s1, s2, psi2. repeat split; auto.
    eapply E_Trans; eauto.
  - injection E as <- <- <- <- <-.
    exists s1, s2, psi2. repeat split; auto.
    eapply I_DefEq_Type; eassumption.
Qed.

Lemma I_DefEq_self : forall W psi1 a s, Typing W psi1 a (a_Type s) -> DefEq (labels W) a a.
Proof.
  intros W psi1 a s H.
  apply (E_One _ _ _ psi1).
  exact (Typing_refl H (Order.POrderTheory.lexx psi1)).
Qed.

Lemma Typing_Abs_inv : forall W psi p A b T, Typing W psi (a_Abs p A b) T ->
  exists L B s psi1,
    (forall x, x \notin L -> Typing ((x ~ (p, A)) ++ W) psi (open_tm_wrt_tm b (a_Var_f x))
                                    (open_tm_wrt_tm B (a_Var_f x))) /\
    Typing W psi1 (a_Pi p A B) (a_Type s) /\ DefEq (labels W) (a_Pi p A B) T.
Proof.
  intros W psi p A b T H.
  remember (a_Abs p A b) as t eqn:E.
  induction H; try discriminate.
  - injection E as <- <- <-.
    exists L, B, s, psi1. repeat split; auto.
    eapply I_DefEq_self; eauto.
  - destruct (ltac:(let c := I_ih E in exact c)) as (L & B' & s' & psi1 & h1 & h2 & h3).
    exists L, B', s', psi1. repeat split; auto.
    eapply E_Trans; eauto.
Qed.

Lemma Typing_Refl_inv : forall W psi T, Typing W psi a_Refl T ->
  exists p a psi1 A psi2 s, Typing W psi2 (a_CEq p a a psi1 A) (a_Type s) /\
    DefEq (labels W) (a_CEq p a a psi1 A) T.
Proof.
  intros W psi T H.
  remember a_Refl as t eqn:E.
  induction H; try discriminate.
  - destruct (ltac:(let c := I_ih E in exact c)) as (p & a' & psi1 & A' & psi2 & s' & h1 & h2).
    exists p, a', psi1, A', psi2, s'. split; auto.
    eapply E_Trans; eauto.
  - exists psi0, a, psi1, A, psi2, s. split; auto.
    eapply I_DefEq_self; eauto.
Qed.

Lemma Typing_Box_inv : forall W psi p a T, Typing W psi (a_Box p a) T ->
  exists A psi1 s, Typing W p a A /\ Typing W psi1 (a_T p A) (a_Type s) /\
    DefEq (labels W) (a_T p A) T.
Proof.
  intros W psi p a T H.
  remember (a_Box p a) as t eqn:E.
  induction H; try discriminate.
  - destruct (ltac:(let c := I_ih E in exact c)) as (A' & psi1 & s' & h1 & h2 & h3).
    exists A', psi1, s'. repeat split; auto.
    eapply E_Trans; eauto.
  - injection E as <- <-.
    exists A, psi1, s. repeat split; auto.
    eapply I_DefEq_self; eauto.
Qed.

Lemma Typing_SPair_inv : forall W psi a p b T, Typing W psi (a_SPair a p b) T ->
  exists A B psi1 s, Typing W psi1 (a_SSigma p A B) (a_Type s) /\ Typing W p a A /\
    Typing W psi b (open_tm_wrt_tm B a) /\ DefEq (labels W) (a_SSigma p A B) T.
Proof.
  intros W psi a p b T H.
  remember (a_SPair a p b) as t eqn:E.
  induction H; try discriminate.
  - destruct (ltac:(let c := I_ih E in exact c)) as (A' & B' & psi1 & s' & h1 & h2 & h3 & h4).
    exists A', B', psi1, s'. repeat split; auto.
    eapply E_Trans; eauto.
  - injection E as <- <- <-.
    exists A, B, psi1, s. repeat split; auto.
    eapply I_DefEq_self; eauto.
Qed.

Lemma I_App_type : forall W psi b p a A B,
  (exists psi' s, Typing W psi' (a_Pi p A B) (a_Type s)) -> Typing W psi b (a_Pi p A B) ->
  Typing W p a A -> exists psi' s, Typing W psi' (open_tm_wrt_tm B a) (a_Type s).
Proof.
  intros W psi b p a A B (psi' & s & H1) H2 H3.
  destruct (Typing_Pi_inv H1) as (L & s1 & s2 & s3 & h1 & h2 & h3 & h4).
  exists psi', s2.
  exact (Typing_open (C := a_Type s2) h2 H3).
Qed.

Lemma Typing_regular : forall W psi a A, Typing W psi a A ->
  exists psi' s, Typing W psi' A (a_Type s).
Proof.
  intros W psi a A H.
  induction H.
  - destruct (sort_regularity s2) as [s3 Hs3].
    exists psi, s3. apply T_Type; auto.
  - eapply Ctx_binds_typing; eauto.
  - destruct (sort_regularity s3) as [s4 Hs4].
    exists psi, s4. apply T_Type; auto. eapply Typing_Ctx; eauto.
  - eauto.
  - eapply I_App_type; eauto.
  - eauto.
  - eauto.
  - destruct (sort_regularity s2) as [s3 Hs3].
    exists psi, s3. apply T_Type; auto. eapply Typing_Ctx; eauto.
  - destruct IHTyping1 as (psi3 & s4 & IH1).
    destruct (Typing_CEq_inv IH1) as (s1' & s2' & psi2' & h1 & h2 & h3).
    exists psi0, s.
    exact (Typing_open (C := a_Type s) H h2).
  - destruct (sort_regularity s2) as [s3 Hs3].
    exists psi, s3. apply T_Type; auto. eapply Typing_Ctx; eauto.
  - eauto.
  - destruct IHTyping as (psi3 & s4 & IH1).
    destruct (Typing_T_inv IH1) as (s1 & s2 & h1 & h2 & h3). eauto.
  - destruct (sort_regularity s3) as [s4 Hs4].
    exists psi, s4. apply T_Type; auto. eapply Typing_Ctx; eauto.
  - eauto.
  - destruct IHTyping as (psi3 & s4 & IH1).
    destruct (Typing_SSigma_inv IH1) as (L & s1 & s2 & s3 & h1 & h2 & h3 & h4). eauto.
  - destruct IHTyping1 as (psi3 & s4 & IH1).
    destruct (Typing_SSigma_inv IH1) as (L & s1 & s2 & s3 & h1 & h2 & h3 & h4).
    exists psi3, s2.
    exact (Typing_open (C := a_Type s2) h2 H0).
  - destruct (sort_regularity s) as [s3 Hs3].
    exists psi, s3. apply T_Type; auto.
  - eauto.
  - destruct (sort_regularity s) as [s3 Hs3].
    exists psi, s3. apply T_Type; auto.
  - eauto.
  - eauto.
  - assumption.
Qed.

Lemma Typing_App_inv : forall W psi b p a T, Typing W psi (a_App b p a) T ->
  exists A B, Typing W psi b (a_Pi p A B) /\ Typing W p a A /\
    DefEq (labels W) (open_tm_wrt_tm B a) T.
Proof.
  intros W psi b p a T H.
  remember (a_App b p a) as t eqn:E.
  induction H; try discriminate.
  - injection E as <- <- <-.
    exists A, B. repeat split; auto.
    destruct (I_App_type (Typing_regular H) H H0) as (psi' & s & h).
    apply (E_One _ _ _ psi').
    exact (Typing_refl h (Order.POrderTheory.lexx psi')).
  - destruct (ltac:(let c := I_ih E in exact c)) as (A' & B' & h1 & h2 & h3).
    exists A', B'. repeat split; auto.
    eapply E_Trans; eauto.
Qed.


(* ======== M_J ======== *)

Lemma DefEq_shape : forall P X Y, DefEq P X Y -> forall X', ParStar X X' -> shape X' <> 0 ->
  exists Y', ParStar Y Y' /\ shape Y' = shape X'.
Proof.
  intros P X Y H. induction H as [P a b psi H | P a b b0 H1 IH1 H2 IH2].
  - intros X' HX Hs.
    destruct (GDefEq_GOk H) as [HOa HOb].
    destruct (GOk_ParStar HX HOa) as [HO' HD].
    assert (H2 : GDefEq P psi X' b) by (eapply GE_Trans; [apply GE_Sym; exact HD | exact H]).
    destruct (GDefEq_reducts H2) as [a' [b' [h1 [h2 h3]]]].
    exists b'. split; [exact h2|].
    rewrite <- (erase_shape psi b'). rewrite <- h3. rewrite erase_shape.
    apply ParStar_shape; assumption.
  - intros X' HX Hs.
    destruct (IH1 X' HX Hs) as [Y' [HY Hs']].
    destruct (IH2 Y' HY) as [Z' [HZ Hs'']].
    + rewrite Hs'. exact Hs.
    + exists Z'. split; [exact HZ | congruence].
Qed.

Lemma DefEq_Bool : forall P X, DefEq P X a_Bool -> lc_tm X -> shape X <> 0 -> X = a_Bool.
Proof.
  intros P X H Hlc Hs.
  destruct (DefEq_shape H (PS_Refl Hlc) Hs) as [Y' [HY Hsh]].
  rewrite (ParStar_Bool_inv HY) in Hsh. simpl in Hsh.
  destruct X; simpl in Hsh; try discriminate; try reflexivity.
Qed.

(* ---- GOk inversions ---- *)
Lemma J_GOk_Pi_inv : forall P psi p A B, GOk P psi (a_Pi p A B) ->
  GOk P psi A /\ exists L, forall x, x \notin L -> GOk ((x ~ p) ++ P) psi (open_tm_wrt_tm B (a_Var_f x)).
Proof.
  intros P psi p A B H. inversion H; subst. split; [assumption|]. eexists; eassumption.
Qed.

Lemma J_GOk_SSigma_inv : forall P psi p A B, GOk P psi (a_SSigma p A B) ->
  GOk P psi A /\ exists L, forall x, x \notin L -> GOk ((x ~ p) ++ P) psi (open_tm_wrt_tm B (a_Var_f x)).
Proof.
  intros P psi p A B H. inversion H; subst. split; [assumption|]. eexists; eassumption.
Qed.

Lemma J_GOk_T_inv : forall P psi p A, GOk P psi (a_T p A) -> GOk P psi A.
Proof. intros P psi p A H. inversion H; subst. assumption. Qed.

Lemma J_GOk_CEq_inv : forall P psi p a b q A, GOk P psi (a_CEq p a b q A) ->
  GOk P psi a /\ GOk P psi b /\ p <= psi.
Proof. intros P psi p a b q A H. inversion H; subst. auto. Qed.

Lemma J_erase_open_var : forall psi B x,
  erase psi (open_tm_wrt_tm B (a_Var_f x)) = open_tm_wrt_tm (erase psi B) (a_Var_f x).
Proof. intros. rewrite erase_open. reflexivity. Qed.

(* ---- Pi ---- *)
Lemma J_Pi_INV : forall P X Y, DefEq P X Y -> forall p A B, ParStar X (a_Pi p A B) ->
  exists A1 B1 L, ParStar Y (a_Pi p A1 B1) /\ DefEq P A A1 /\
    forall x, x \notin L -> DefEq ((x ~ p) ++ P) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B1 (a_Var_f x)).
Proof.
  intros P X Y H. induction H as [P a b psi H | P a b b0 H1 IH1 H2 IH2].
  - intros p A B HX.
    destruct (GDefEq_GOk H) as [HOa HOb].
    destruct (GOk_ParStar HX HOa) as [HO' HD].
    assert (H2 : GDefEq P psi (a_Pi p A B) b) by (eapply GE_Trans; [apply GE_Sym; exact HD | exact H]).
    destruct (GDefEq_reducts H2) as [a' [b' [h1 [h2 h3]]]].
    destruct (ParStar_Pi_inv h1) as [A'' [B'' [L1 [-> [hA hB]]]]].
    simpl in h3. symmetry in h3.
    destruct (erase_Pi_inv h3) as [A3 [B3 [-> [eA eB]]]].
    destruct (J_GOk_Pi_inv HO') as [HOA [L2 HOB]].
    destruct (GOk_ParStar hA HOA) as [HOA'' HDA].
    destruct (GOk_ParStar h2 HOb) as [HOb' HDb].
    destruct (J_GOk_Pi_inv HOb') as [HOA3 [L3 HOB3]].
    exists A3, B3, (L1 \u L2 \u L3). split; [exact h2|]. split.
    + eapply E_One. eapply GE_Trans; [exact HDA|].
      apply erase_GDefEq; [exact HOA'' | exact HOA3 | congruence].
    + intros x Hx.
      assert (n1 : x \notin L1) by fsetdec.
      assert (n2 : x \notin L2) by fsetdec.
      assert (n3 : x \notin L3) by fsetdec.
      destruct (GOk_ParStar (hB x n1) (HOB x n2)) as [HOB'' HDB].
      eapply E_One. eapply GE_Trans; [exact HDB|].
      apply erase_GDefEq; [exact HOB'' | exact (HOB3 x n3) |].
      rewrite !J_erase_open_var. congruence.
  - intros p A B HX.
    destruct (IH1 p A B HX) as [A1 [B1 [L [h1 [h2 h3]]]]].
    destruct (IH2 p A1 B1 h1) as [A2 [B2 [L' [h1' [h2' h3']]]]].
    exists A2, B2, (L \u L'). split; [exact h1'|]. split.
    + eapply E_Trans; eassumption.
    + intros x Hx.
      eapply E_Trans; [apply h3 | apply h3']; fsetdec.
Qed.

Lemma DefEq_Pi_inj : forall P p A B p1 A1 B1 g,
  DefEq P (a_Pi p A B) (a_Pi p1 A1 B1) -> lc_tm (a_Pi p A B) -> GOk P g (a_Pi p1 A1 B1) ->
  p = p1 /\ DefEq P A A1 /\
  exists L, forall x, x \notin L ->
    DefEq ((x ~ p) ++ P) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B1 (a_Var_f x)).
Proof.
  intros P p A B p1 A1 B1 g H Hlc HO.
  destruct (J_Pi_INV H (PS_Refl Hlc)) as [A2 [B2 [L [h1 [h2 h3]]]]].
  destruct (ParStar_Pi_inv h1) as [A' [B' [L' [E [hA hB]]]]].
  injection E as E1 E2 E3. subst p1 A' B'.
  destruct (J_GOk_Pi_inv HO) as [HOA [L2 HOB]].
  destruct (GOk_ParStar hA HOA) as [_ HDA].
  split; [reflexivity|]. split.
  - eapply E_Trans; [exact h2|]. apply DefEq_sym. eapply E_One; exact HDA.
  - exists (L \u L' \u L2). intros x Hx.
    assert (n1 : x \notin L) by fsetdec.
    assert (n2 : x \notin L') by fsetdec.
    assert (n3 : x \notin L2) by fsetdec.
    eapply E_Trans; [apply h3; exact n1|].
    destruct (GOk_ParStar (hB x n2) (HOB x n3)) as [_ HDB].
    apply DefEq_sym. eapply E_One; exact HDB.
Qed.

(* ---- SSigma ---- *)
Lemma J_SSigma_INV : forall P X Y, DefEq P X Y -> forall p A B, ParStar X (a_SSigma p A B) ->
  exists A1 B1 L, ParStar Y (a_SSigma p A1 B1) /\ DefEq P A A1 /\
    forall x, x \notin L -> DefEq ((x ~ p) ++ P) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B1 (a_Var_f x)).
Proof.
  intros P X Y H. induction H as [P a b psi H | P a b b0 H1 IH1 H2 IH2].
  - intros p A B HX.
    destruct (GDefEq_GOk H) as [HOa HOb].
    destruct (GOk_ParStar HX HOa) as [HO' HD].
    assert (H2 : GDefEq P psi (a_SSigma p A B) b) by (eapply GE_Trans; [apply GE_Sym; exact HD | exact H]).
    destruct (GDefEq_reducts H2) as [a' [b' [h1 [h2 h3]]]].
    destruct (ParStar_SSigma_inv h1) as [A'' [B'' [L1 [-> [hA hB]]]]].
    simpl in h3. symmetry in h3.
    destruct (erase_SSigma_inv h3) as [A3 [B3 [-> [eA eB]]]].
    destruct (J_GOk_SSigma_inv HO') as [HOA [L2 HOB]].
    destruct (GOk_ParStar hA HOA) as [HOA'' HDA].
    destruct (GOk_ParStar h2 HOb) as [HOb' HDb].
    destruct (J_GOk_SSigma_inv HOb') as [HOA3 [L3 HOB3]].
    exists A3, B3, (L1 \u L2 \u L3). split; [exact h2|]. split.
    + eapply E_One. eapply GE_Trans; [exact HDA|].
      apply erase_GDefEq; [exact HOA'' | exact HOA3 | congruence].
    + intros x Hx.
      assert (n1 : x \notin L1) by fsetdec.
      assert (n2 : x \notin L2) by fsetdec.
      assert (n3 : x \notin L3) by fsetdec.
      destruct (GOk_ParStar (hB x n1) (HOB x n2)) as [HOB'' HDB].
      eapply E_One. eapply GE_Trans; [exact HDB|].
      apply erase_GDefEq; [exact HOB'' | exact (HOB3 x n3) |].
      rewrite !J_erase_open_var. congruence.
  - intros p A B HX.
    destruct (IH1 p A B HX) as [A1 [B1 [L [h1 [h2 h3]]]]].
    destruct (IH2 p A1 B1 h1) as [A2 [B2 [L' [h1' [h2' h3']]]]].
    exists A2, B2, (L \u L'). split; [exact h1'|]. split.
    + eapply E_Trans; eassumption.
    + intros x Hx.
      eapply E_Trans; [apply h3 | apply h3']; fsetdec.
Qed.

Lemma DefEq_SSigma_inj : forall P p A B p1 A1 B1 g,
  DefEq P (a_SSigma p A B) (a_SSigma p1 A1 B1) -> lc_tm (a_SSigma p A B) -> GOk P g (a_SSigma p1 A1 B1) ->
  p = p1 /\ DefEq P A A1 /\
  exists L, forall x, x \notin L ->
    DefEq ((x ~ p) ++ P) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B1 (a_Var_f x)).
Proof.
  intros P p A B p1 A1 B1 g H Hlc HO.
  destruct (J_SSigma_INV H (PS_Refl Hlc)) as [A2 [B2 [L [h1 [h2 h3]]]]].
  destruct (ParStar_SSigma_inv h1) as [A' [B' [L' [E [hA hB]]]]].
  injection E as E1 E2 E3. subst p1 A' B'.
  destruct (J_GOk_SSigma_inv HO) as [HOA [L2 HOB]].
  destruct (GOk_ParStar hA HOA) as [_ HDA].
  split; [reflexivity|]. split.
  - eapply E_Trans; [exact h2|]. apply DefEq_sym. eapply E_One; exact HDA.
  - exists (L \u L' \u L2). intros x Hx.
    assert (n1 : x \notin L) by fsetdec.
    assert (n2 : x \notin L') by fsetdec.
    assert (n3 : x \notin L2) by fsetdec.
    eapply E_Trans; [apply h3; exact n1|].
    destruct (GOk_ParStar (hB x n2) (HOB x n3)) as [_ HDB].
    apply DefEq_sym. eapply E_One; exact HDB.
Qed.

(* ---- T ---- *)
Lemma J_T_INV : forall P X Y, DefEq P X Y -> forall p A, ParStar X (a_T p A) ->
  exists A1, ParStar Y (a_T p A1) /\ DefEq P A A1.
Proof.
  intros P X Y H. induction H as [P a b psi H | P a b b0 H1 IH1 H2 IH2].
  - intros p A HX.
    destruct (GDefEq_GOk H) as [HOa HOb].
    destruct (GOk_ParStar HX HOa) as [HO' HD].
    assert (H2 : GDefEq P psi (a_T p A) b) by (eapply GE_Trans; [apply GE_Sym; exact HD | exact H]).
    destruct (GDefEq_reducts H2) as [a' [b' [h1 [h2 h3]]]].
    destruct (ParStar_T_inv h1) as [A'' [-> hA]].
    simpl in h3. symmetry in h3.
    destruct (erase_T_inv h3) as [A3 [-> eA]].
    pose proof (J_GOk_T_inv HO') as HOA.
    destruct (GOk_ParStar hA HOA) as [HOA'' HDA].
    destruct (GOk_ParStar h2 HOb) as [HOb' HDb].
    pose proof (J_GOk_T_inv HOb') as HOA3.
    exists A3. split; [exact h2|].
    eapply E_One. eapply GE_Trans; [exact HDA|].
    apply erase_GDefEq; [exact HOA'' | exact HOA3 | congruence].
  - intros p A HX.
    destruct (IH1 p A HX) as [A1 [h1 h2]].
    destruct (IH2 p A1 h1) as [A2 [h1' h2']].
    exists A2. split; [exact h1'|]. eapply E_Trans; eassumption.
Qed.

Lemma DefEq_T_inj : forall P p A p1 A1 g,
  DefEq P (a_T p A) (a_T p1 A1) -> lc_tm (a_T p A) -> GOk P g (a_T p1 A1) ->
  p = p1 /\ DefEq P A A1.
Proof.
  intros P p A p1 A1 g H Hlc HO.
  destruct (J_T_INV H (PS_Refl Hlc)) as [A2 [h1 h2]].
  destruct (ParStar_T_inv h1) as [A' [E hA]].
  injection E as E1 E2. subst p1 A'.
  pose proof (J_GOk_T_inv HO) as HOA.
  destruct (GOk_ParStar hA HOA) as [_ HDA].
  split; [reflexivity|].
  eapply E_Trans; [exact h2|]. apply DefEq_sym. eapply E_One; exact HDA.
Qed.

(* ---- CEq ---- *)
Lemma J_CEq_INV : forall P X Y, DefEq P X Y -> forall p a b q A, ParStar X (a_CEq p a b q A) ->
  exists a1 b1 A1, ParStar Y (a_CEq p a1 b1 q A1) /\ DefEqGe p P a a1 /\ DefEqGe p P b b1.
Proof.
  intros P X Y H. induction H as [P x y psi H | P x y y0 H1 IH1 H2 IH2].
  - intros p a b q A HX.
    destruct (GDefEq_GOk H) as [HOa HOb].
    destruct (GOk_ParStar HX HOa) as [HO' HD].
    assert (H2 : GDefEq P psi (a_CEq p a b q A) y) by (eapply GE_Trans; [apply GE_Sym; exact HD | exact H]).
    destruct (GDefEq_reducts H2) as [a' [b' [h1 [h2 h3]]]].
    destruct (ParStar_CEq_inv h1) as [a'' [b'' [A'' [-> [ha hb]]]]].
    simpl in h3. symmetry in h3.
    destruct (erase_CEq_inv h3) as [a3 [b3 [A3 [-> [ea eb]]]]].
    destruct (J_GOk_CEq_inv HO') as [HOa0 [HOb0 Hle]].
    destruct (GOk_ParStar ha HOa0) as [HOa'' HDa].
    destruct (GOk_ParStar hb HOb0) as [HOb'' HDb].
    destruct (GOk_ParStar h2 HOb) as [HOy' HDy].
    destruct (J_GOk_CEq_inv HOy') as [HOa3 [HOb3 _]].
    exists a3, b3, A3. split; [exact h2|]. split.
    + eapply DGe_One; [exact Hle|]. eapply GE_Trans; [exact HDa|].
      apply erase_GDefEq; [exact HOa'' | exact HOa3 | congruence].
    + eapply DGe_One; [exact Hle|]. eapply GE_Trans; [exact HDb|].
      apply erase_GDefEq; [exact HOb'' | exact HOb3 | congruence].
  - intros p a b q A HX.
    destruct (IH1 p a b q A HX) as [a1 [b1 [A1 [h1 [h2 h3]]]]].
    destruct (IH2 p a1 b1 q A1 h1) as [a2 [b2 [A2 [h1' [h2' h3']]]]].
    exists a2, b2, A2. split; [exact h1'|]. split; eapply DGe_Trans; eassumption.
Qed.

Lemma DefEq_CEq_inj : forall P p a b q A p1 a1 b1 q1 A1 g,
  DefEq P (a_CEq p a b q A) (a_CEq p1 a1 b1 q1 A1) -> lc_tm (a_CEq p a b q A) ->
  GOk P g (a_CEq p1 a1 b1 q1 A1) ->
  p = p1 /\ q = q1 /\ DefEqGe p P a a1 /\ DefEqGe p P b b1.
Proof.
  intros P p a b q A p1 a1 b1 q1 A1 g H Hlc HO.
  destruct (J_CEq_INV H (PS_Refl Hlc)) as [a2 [b2 [A2 [h1 [h2 h3]]]]].
  destruct (ParStar_CEq_inv h1) as [a' [b' [A' [E [ha hb]]]]].
  injection E as E1 E2 E3 E4 E5. subst p1 q1 a' b' A'.
  destruct (J_GOk_CEq_inv HO) as [HOa [HOb Hle]].
  destruct (GOk_ParStar ha HOa) as [_ HDa].
  destruct (GOk_ParStar hb HOb) as [_ HDb].
  repeat split.
  - eapply DGe_Trans; [exact h2|]. apply DefEqGe_sym. eapply DGe_One; [exact Hle | exact HDa].
  - eapply DGe_Trans; [exact h3|]. apply DefEqGe_sym. eapply DGe_One; [exact Hle | exact HDb].
Qed.

(* ======== M_K1 ======== *)

Scheme K1_Ctx_ind2 := Induction for Ctx Sort Prop
with K1_Typing_ind2 := Induction for Typing Sort Prop.

(* conversion using regularity of a typing with the target type *)
Lemma K1_conv : forall W psi0 e T psi a A,
  Typing W psi0 e T -> Typing W psi a A -> DefEq (labels W) A T -> Typing W psi a T.
Proof.
  intros W psi0 e T psi a A H1 H2 H3.
  destruct (Typing_regular H1) as [p [s Hs]].
  eapply T_Conv; eauto.
Qed.

Lemma SR_IfTrue : forall W psi b0 b1 T, Typing W psi (a_If a_True b0 b1) T -> Typing W psi b0 T.
Proof.
  intros W psi b0 b1 T H.
  remember (a_If a_True b0 b1) as e eqn:Heq.
  revert b0 b1 Heq.
  induction H using K1_Typing_ind2 with (P := fun _ _ => True); intros; try discriminate; auto.
  - eapply T_Conv; [ eapply IHTyping1; eauto | eauto | eauto ].
  - inversion Heq; subst. eauto.
Qed.

Lemma SR_IfFalse : forall W psi b0 b1 T, Typing W psi (a_If a_False b0 b1) T -> Typing W psi b1 T.
Proof.
  intros W psi b0 b1 T H.
  remember (a_If a_False b0 b1) as e eqn:Heq.
  revert b0 b1 Heq.
  induction H using K1_Typing_ind2 with (P := fun _ _ => True); intros; try discriminate; auto.
  - eapply T_Conv; [ eapply IHTyping1; eauto | eauto | eauto ].
  - inversion Heq; subst. eauto.
Qed.

Lemma K1_Box_core : forall W psi p a A,
  Typing W psi (a_Box p a) (a_T p A) -> p <= psi -> Typing W psi a A.
Proof.
  intros W psi p a A H Hp.
  destruct (Typing_Box_inv H) as [A' [psi1 [s [H1 [H2 H3]]]]].
  destruct (Typing_regular H) as [psi2 [s2 Hr]].
  destruct (Typing_T_inv Hr) as [s1 [s3 [HA _]]].
  pose proof (Typing_GOk Hr (Order.POrderTheory.lexx psi2)) as Hg.
  destruct (Typing_lc H2) as [Hlc _].
  destruct (DefEq_T_inj H3 Hlc Hg) as [_ HE].
  eapply Typing_mono; [ | exact Hp ].
  eapply T_Conv; [ exact H1 | exact HA | exact HE ].
Qed.

Lemma SR_UnboxBox : forall W psi p a T, Typing W psi (a_Unbox p (a_Box p a)) T -> Typing W psi a T.
Proof.
  intros W psi p a T H.
  remember (a_Unbox p (a_Box p a)) as e eqn:Heq.
  revert p a Heq.
  induction H using K1_Typing_ind2 with (P := fun _ _ => True); intros; try discriminate; auto.
  - eapply T_Conv; [ eapply IHTyping1; eauto | eauto | eauto ].
  - inversion Heq; subst. eapply K1_Box_core; eauto.
Qed.

Lemma K1_SPair_core : forall W psi p a b A B,
  Typing W psi (a_SPair a p b) (a_SSigma p A B) ->
  Typing W p a A /\ Typing W psi b (open_tm_wrt_tm B a).
Proof.
  intros W psi p a b A B H.
  destruct (Typing_SPair_inv H) as [A' [B' [psi1 [s [H1 [H2 [H3 H4]]]]]]].
  destruct (Typing_regular H) as [psi2 [s2 Hr]].
  destruct (Typing_SSigma_inv Hr) as [L [s1 [s3 [s4 [HA [HB [Hrule _]]]]]]].
  pose proof (Typing_GOk Hr (Order.POrderTheory.lexx psi2)) as Hg.
  destruct (Typing_lc H1) as [Hlc _].
  destruct (DefEq_SSigma_inj H4 Hlc Hg) as [_ [HE [L2 HE2]]].
  have Ha : Typing W p a A by eapply T_Conv; [ exact H2 | exact HA | exact HE ].
  split; [ exact Ha | ].
  have Hty : Typing W psi2 (open_tm_wrt_tm B a) (a_Type s3).
  { eapply (Typing_open (L := L) (psi0 := p) (A := A) (c := B) (C := a_Type s3)); [ | exact Ha ].
    intros x Hx. exact (HB x Hx). }
  have Hde : DefEq (labels W) (open_tm_wrt_tm B' a) (open_tm_wrt_tm B a).
  { eapply (DefEq_open (L := L2) (psi0 := p) (A := A')); [ | exact H2 ].
    intros x Hx. exact (HE2 x Hx). }
  eapply T_Conv; [ exact H3 | exact Hty | exact Hde ].
Qed.

Lemma SR_Proj1Beta : forall W psi p a b T, Typing W psi (a_Proj1 p (a_SPair a p b)) T ->
  Typing W psi a T.
Proof.
  intros W psi p a b T H.
  remember (a_Proj1 p (a_SPair a p b)) as e eqn:Heq.
  revert p a b Heq.
  induction H using K1_Typing_ind2 with (P := fun _ _ => True); intros; try discriminate; auto.
  - eapply T_Conv; [ eapply IHTyping1; eauto | eauto | eauto ].
  - inversion Heq; subst.
    destruct (K1_SPair_core H) as [Ha _].
    eapply Typing_mono; [ exact Ha | assumption ].
Qed.

Lemma SR_Proj2Beta : forall W psi p a b T, Typing W psi (a_Proj2 p (a_SPair a p b)) T ->
  Typing W psi b T.
Proof.
  intros W psi p a b T H.
  remember (a_Proj2 p (a_SPair a p b)) as e eqn:Heq.
  revert p a b Heq.
  induction H using K1_Typing_ind2 with (P := fun _ _ => True); intros; try discriminate; auto.
  - eapply T_Conv; [ eapply IHTyping1; eauto | eauto | eauto ].
  - inversion Heq; subst.
    destruct (K1_SPair_core H) as [Ha Hb].
    destruct (Typing_regular H) as [g0 [s0 Hr]].
    destruct (Typing_SSigma_inv Hr) as [L [s1 [s2 [s3 [HA [HB [Hrule _]]]]]]].
    set (g := (g0 `|` p) `|` psi).
    have Hg0 : g0 <= g by rewrite /g; apply (Order.POrderTheory.le_trans (y := g0 `|` p)); apply Order.LatticeTheoryJoin.leUl.
    have Hgp : p <= g by rewrite /g; apply (Order.POrderTheory.le_trans (y := g0 `|` p)); [apply Order.LatticeTheoryJoin.leUr | apply Order.LatticeTheoryJoin.leUl].
    have Hgpsi : psi <= g by rewrite /g; apply Order.LatticeTheoryJoin.leUr.
    have HB' : forall x, x \notin L -> Typing ((x ~ (p, A)) ++ W) g (open_tm_wrt_tm B (a_Var_f x)) (a_Type s2).
    { intros x Hx. eapply Typing_mono; [apply HB; exact Hx | exact Hg0]. }
    have Hok := Typing_GOk H Hgpsi.
    have Hd : DefEqGe g (labels W) a0 (a_Proj1 p (a_SPair a0 p b)).
    { apply DGe_One with (psi := g); [apply Order.POrderTheory.lexx|].
      apply GE_Sym. eapply GE_Proj1Beta; [ | exact Hgp ].
      apply GOk_GDefEq. exact Hok. }
    have Hde := DefEq_transport HB' Hd.
    have Hty : Typing W g0 (open_tm_wrt_tm B (a_Proj1 p (a_SPair a0 p b))) (a_Type s2).
    { eapply (Typing_open (L := L) (psi0 := p) (A := A) (c := B) (C := a_Type s2)); [ | exact H0 ].
      intros x Hx. exact (HB x Hx). }
    eapply T_Conv; [ exact Hb | exact Hty | exact Hde ].
Qed.

Lemma K1_AppAbs_core : forall W psi p A0 c A B b,
  Typing W psi (a_Abs p A0 c) (a_Pi p A B) -> Typing W p b A ->
  Typing W psi (open_tm_wrt_tm c b) (open_tm_wrt_tm B b).
Proof.
  intros W psi p A0 c A B b H H0.
  destruct (Typing_Abs_inv H) as [L [B1 [s [psi1 [Hc [Hpi HE]]]]]].
  destruct (Typing_regular H) as [g [sg Hr]].
  pose proof (Typing_GOk Hr (Order.POrderTheory.lexx g)) as Hg.
  destruct (Typing_lc Hpi) as [Hlc _].
  destruct (DefEq_Pi_inj HE Hlc Hg) as [_ [HEA [L2 HEB]]].
  destruct (Typing_Pi_inv Hpi) as [L4 [s1 [s2 [s3 [HA0 [HB1 _]]]]]].
  destruct (Typing_Pi_inv Hr) as [L3 [t1 [t2 [t3 [HA [HB _]]]]]].
  have Hb : Typing W p b A0.
  { eapply T_Conv; [ exact H0 | exact HA0 | apply DefEq_sym; exact HEA ]. }
  have H1 : Typing W psi (open_tm_wrt_tm c b) (open_tm_wrt_tm B1 b).
  { eapply (Typing_open (L := L) (psi0 := p) (A := A0)); [ | exact Hb ].
    intros x Hx. exact (Hc x Hx). }
  have Hde : DefEq (labels W) (open_tm_wrt_tm B1 b) (open_tm_wrt_tm B b).
  { eapply (DefEq_open (L := L2) (psi0 := p) (A := A0)); [ | exact Hb ].
    intros x Hx. exact (HEB x Hx). }
  have Hty : Typing W g (open_tm_wrt_tm B b) (a_Type t2).
  { eapply (Typing_open (L := L3) (psi0 := p) (A := A) (c := B) (C := a_Type t2)); [ | exact H0 ].
    intros x Hx. exact (HB x Hx). }
  eapply T_Conv; [ exact H1 | exact Hty | exact Hde ].
Qed.

Lemma SR_AppAbs : forall W psi p A c b T, Typing W psi (a_App (a_Abs p A c) p b) T ->
  Typing W psi (open_tm_wrt_tm c b) T.
Proof.
  intros W psi p A c b T H.
  remember (a_App (a_Abs p A c) p b) as e eqn:Heq.
  revert p A c b Heq.
  induction H using K1_Typing_ind2 with (P := fun _ _ => True); intros; try discriminate; auto.
  - inversion Heq; subst. eapply K1_AppAbs_core; eauto.
  - eapply T_Conv; [ eapply IHTyping1; eauto | eauto | eauto ].
Qed.

Lemma SR_TranspRefl : forall W psi b T, Typing W psi (a_Transp a_Refl b) T -> Typing W psi b T.
Proof.
  intros W psi b T H.
  remember (a_Transp a_Refl b) as e eqn:Heq.
  revert b Heq.
  induction H using K1_Typing_ind2 with (P := fun _ _ => True); intros; try discriminate; auto.
  - eapply T_Conv; [ eapply IHTyping1; eauto | eauto | eauto ].
  - inversion Heq; subst.
    rename t into HB0. rename H0 into HR. rename H1 into Hb.
    destruct (Typing_Refl_inv HR) as [p [a' [psi1' [A' [psi2' [s' [HC HE]]]]]]].
    destruct (Typing_regular HR) as [g [sg Hr]].
    pose proof (Typing_GOk Hr (Order.POrderTheory.lexx g)) as Hg.
    destruct (Typing_lc HC) as [Hlc _].
    destruct (DefEq_CEq_inj HE Hlc Hg) as [Hp [Hq [Hd0 Hd1]]].
    subst.
    destruct (Typing_CEq_inv Hr) as [t1 [t2 [t3 [Ha0 [Ha1 _]]]]].
    have Hd : DefEqGe psi0 (labels W) a0 a1.
    { eapply DGe_Trans; [ apply DefEqGe_sym; exact Hd0 | exact Hd1 ]. }
    have Hde := DefEq_transport HB0 Hd.
    have Hty : Typing W psi0 (open_tm_wrt_tm B a1) (a_Type s).
    { eapply (Typing_open (psi0 := psi1) (A := A) (c := B) (C := a_Type s)); [ | exact Ha1 ].
      intros x Hx. exact (HB0 x Hx). }
    eapply T_Conv; [ exact Hb | exact Hty | exact Hde ].
Qed.

(* ======== M_K2 ======== *)

Lemma K2_Proj2_cong : forall W psi p a a' A B,
  Typing W psi a (a_SSigma p A B) ->
  Typing W p (a_Proj1 p a) A ->
  Red a a' ->
  Typing W psi a' (a_SSigma p A B) ->
  Typing W p (a_Proj1 p a') A ->
  Typing W psi (a_Proj2 p a') (open_tm_wrt_tm B (a_Proj1 p a)).
Proof.
  intros W psi p a a' A B H1 H2 R H1' H2'.
  destruct (Typing_regular H1) as [g0 [s0 Hr]].
  destruct (Typing_SSigma_inv Hr) as [L [s1 [s2 [s3 [HA [HB [Hrule _]]]]]]].
  set (g := (g0 `|` p) `|` psi).
  have Hg0 : g0 <= g by rewrite /g; apply (Order.POrderTheory.le_trans (y := g0 `|` p)); apply Order.LatticeTheoryJoin.leUl.
  have Hgp : p <= g by rewrite /g; apply (Order.POrderTheory.le_trans (y := g0 `|` p)); [apply Order.LatticeTheoryJoin.leUr | apply Order.LatticeTheoryJoin.leUl].
  have Hgpsi : psi <= g by rewrite /g; apply Order.LatticeTheoryJoin.leUr.
  have HB' : forall x, x \notin L -> Typing ((x ~ (p, A)) ++ W) g (open_tm_wrt_tm B (a_Var_f x)) (a_Type s2).
  { intros x Hx. eapply Typing_mono; [apply HB; exact Hx | exact Hg0]. }
  have Hok := Typing_GOk H1 Hgpsi.
  destruct (GOk_Par (Red_Par R) Hok) as [_ Hge].
  have Hd : DefEqGe g (labels W) (a_Proj1 p a') (a_Proj1 p a).
  { apply DefEqGe_sym. apply DGe_One with (psi := g); [apply Order.POrderTheory.le_refl|].
    apply GE_Proj1Cong; auto. }
  have Hde := DefEq_transport HB' Hd.
  have Hfin := @T_Proj2 W psi p a' B A H1' H2'.
  have Hty : Typing W g (open_tm_wrt_tm B (a_Proj1 p a)) (a_Type s2).
  { have Ht := Typing_open (L := L) (W := W) (psi := g) (psi0 := p) (A := A) (c := B) (C := a_Type s2) (s := a_Proj1 p a).
    apply Ht; [| exact H2].
    intros x Hx. exact (HB' x Hx). }
  eapply T_Conv; [exact Hfin | exact Hty | exact Hde].
Qed.

Theorem SR : forall W psi a A, Typing W psi a A -> forall b, Red a b -> Typing W psi b A.
Proof.
  intros W psi a A H.
  induction H; intros b' R; try (inversion R; fail).
  - (* App *)
    have Hf := @T_App _ _ _ _ _ _ _ H H0.
    inversion R; subst.
    + eapply T_App; [apply IHTyping1; assumption | exact H0].
    + eapply SR_AppAbs; exact Hf.
  - (* Conv *)
    eapply T_Conv; [apply IHTyping1; assumption | exact H0 | exact H1].
  - (* Transp *)
    have Hf := @T_Transp _ _ _ _ _ _ _ _ _ _ _ _ _ _ H H1 H2 H3.
    inversion R; subst.
    + eapply T_Transp; [exact H | apply IHTyping1; assumption | exact H2 | exact H3].
    + eapply SR_TranspRefl; exact Hf.
  - (* Unbox *)
    have Hf := @T_Unbox _ _ _ _ _ H H0.
    inversion R; subst.
    + eapply T_Unbox; [apply IHTyping; assumption | exact H0].
    + eapply SR_UnboxBox; exact Hf.
  - (* Proj1 *)
    have Hf := @T_Proj1 _ _ _ _ _ _ H H0.
    inversion R; subst.
    + eapply T_Proj1; [apply IHTyping; assumption | exact H0].
    + eapply SR_Proj1Beta; exact Hf.
  - (* Proj2 *)
    have Hf := @T_Proj2 _ _ _ _ _ _ H H0.
    inversion R; subst.
    + eapply K2_Proj2_cong; [exact H | exact H0 | eassumption | apply IHTyping1; assumption
        | apply IHTyping2; apply R_Proj1Cong; assumption].
    + eapply SR_Proj2Beta; exact Hf.
  - (* If *)
    have Hf := @T_If _ _ _ _ _ _ H H0 H1.
    inversion R; subst.
    + eapply T_If; [apply IHTyping1; assumption | exact H0 | exact H1].
    + eapply SR_IfTrue; exact Hf.
    + eapply SR_IfFalse; exact Hf.
Qed.

Lemma SR_Reds : forall W psi a A, Typing W psi a A -> forall b, Reds a b -> Typing W psi b A.
Proof.
  intros W psi a A HT b Hs. revert W psi A HT.
  induction Hs; intros W psi A HT; [exact HT|].
  apply IHHs. eapply SR; eassumption.
Qed.

Lemma canonical_Bool : forall W psi v C, Typing W psi v C -> Value v = true ->
  DefEq (labels W) C a_Bool -> v = a_True \/ v = a_False.
Proof.
  intros W psi v C Ht.
  have Hlc0 := proj2 (Typing_lc Ht).
  revert Hlc0.
  induction Ht; intros Hlc Hv Hd; try (simpl in Hv; discriminate Hv).
  all: first
    [ (left; reflexivity) | (right; reflexivity)
    | (eapply IHHt1; [ exact (proj2 (Typing_lc Ht1)) | exact Hv | eapply E_Trans; eassumption ])
    | (exfalso; have E := DefEq_Bool Hd Hlc ltac:(simpl; discriminate); discriminate E) ].
Qed.

(* ======== final theorem ======== *)
Theorem non_interference
    ψ a0 b0 v0 v1
    (h0 : GDefEq nil ψ a0 b0)
    (h1 : Typing nil ψ a0 a_Bool)
    (h2 : Typing nil ψ b0 a_Bool)
    (h3 : Reds a0 v0)
    (h4 : Reds b0 v1)
    (hv0 : Value v0)
    (hv1 : Value v1) :
    v0 = v1.
Proof.
  have [Ha Hb] := GDefEq_GOk h0.
  have e0 : GDefEq nil ψ a0 v0 := proj2 (GOk_ParStar (Reds_ParStar h3) Ha).
  have e1 : GDefEq nil ψ b0 v1 := proj2 (GOk_ParStar (Reds_ParStar h4) Hb).
  have hv : GDefEq nil ψ v0 v1.
  { eapply GE_Trans; [ | exact e1 ].
    eapply GE_Trans; [ | exact h0 ].
    eapply GE_Sym; exact e0. }
  have T0 := SR_Reds h1 h3.
  have T1 := SR_Reds h2 h4.
  have hB : DefEq (labels nil) a_Bool a_Bool.
  { apply (E_One (labels nil) a_Bool a_Bool ψ). apply GE_Bool. apply uniq_nil. }
  have c0 := canonical_Bool T0 hv0 hB.
  have c1 := canonical_Bool T1 hv1 hB.
  have J := GDefEq_Join hv.
  destruct c0 as [E0|E0]; destruct c1 as [E1'|E1']; subst v0 v1.
  - reflexivity.
  - exfalso; apply Join_True_False; exact J.
  - exfalso; apply Join_True_False; apply Join_sym; exact J.
  - reflexivity.
Qed.
