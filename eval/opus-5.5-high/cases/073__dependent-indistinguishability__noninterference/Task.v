From Qual Require Import Qualitative_ott.

Set Implicit Arguments.

Unset Strict Implicit.

Unset Printing Implicit Defensive.

Local Open Scope order_scope.

(* ================================================================== *)
(* Helper development: graded parallel reduction, confluence,          *)
(* consistency of definitional equality, and type soundness.          *)
(* ================================================================== *)

Require Import Metalib.Metatheory.
From Stdlib Require Import Lia.
Unset Implicit Arguments.

(* ---------------- Infra ---------------- *)

(* ================================================================ *)
(* Locally nameless infrastructure                                    *)
(* ================================================================ *)


Fixpoint fv_tm (t : tm) : atoms :=
  match t with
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

Fixpoint subst_tm (u : tm) (y : atom) (t : tm) : tm :=
  match t with
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_Pi psi A B => a_Pi psi (subst_tm u y A) (subst_tm u y B)
  | a_Abs psi A a => a_Abs psi (subst_tm u y A) (subst_tm u y a)
  | a_App a psi b => a_App (subst_tm u y a) psi (subst_tm u y b)
  | a_Type s => a_Type s
  | a_Var_b n => a_Var_b n
  | a_Var_f x => if eq_dec x y then u else a_Var_f x
  | a_CEq psi a b psi0 A => a_CEq psi (subst_tm u y a) (subst_tm u y b) psi0 (subst_tm u y A)
  | a_Refl => a_Refl
  | a_Transp a b => a_Transp (subst_tm u y a) (subst_tm u y b)
  | a_T psi A => a_T psi (subst_tm u y A)
  | a_Box psi a => a_Box psi (subst_tm u y a)
  | a_Unbox psi a => a_Unbox psi (subst_tm u y a)
  | a_SSigma psi A B => a_SSigma psi (subst_tm u y A) (subst_tm u y B)
  | a_SPair a psi b => a_SPair (subst_tm u y a) psi (subst_tm u y b)
  | a_Proj1 psi a => a_Proj1 psi (subst_tm u y a)
  | a_Proj2 psi a => a_Proj2 psi (subst_tm u y a)
  | a_Bool => a_Bool
  | a_True => a_True
  | a_False => a_False
  | a_If a b0 b1 => a_If (subst_tm u y a) (subst_tm u y b0) (subst_tm u y b1)
  end.

Fixpoint close_rec (k : nat) (y : atom) (t : tm) : tm :=
  match t with
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_Pi psi A B => a_Pi psi (close_rec k y A) (close_rec (S k) y B)
  | a_Abs psi A a => a_Abs psi (close_rec k y A) (close_rec (S k) y a)
  | a_App a psi b => a_App (close_rec k y a) psi (close_rec k y b)
  | a_Type s => a_Type s
  | a_Var_b n => a_Var_b n
  | a_Var_f x => if eq_dec x y then a_Var_b k else a_Var_f x
  | a_CEq psi a b psi0 A => a_CEq psi (close_rec k y a) (close_rec k y b) psi0 (close_rec k y A)
  | a_Refl => a_Refl
  | a_Transp a b => a_Transp (close_rec k y a) (close_rec k y b)
  | a_T psi A => a_T psi (close_rec k y A)
  | a_Box psi a => a_Box psi (close_rec k y a)
  | a_Unbox psi a => a_Unbox psi (close_rec k y a)
  | a_SSigma psi A B => a_SSigma psi (close_rec k y A) (close_rec (S k) y B)
  | a_SPair a psi b => a_SPair (close_rec k y a) psi (close_rec k y b)
  | a_Proj1 psi a => a_Proj1 psi (close_rec k y a)
  | a_Proj2 psi a => a_Proj2 psi (close_rec k y a)
  | a_Bool => a_Bool
  | a_True => a_True
  | a_False => a_False
  | a_If a b0 b1 => a_If (close_rec k y a) (close_rec k y b0) (close_rec k y b1)
  end.

Definition close_tm (y : atom) (t : tm) := close_rec 0 y t.

Fixpoint deg (n : nat) (t : tm) : Prop :=
  match t with
  | a_TyUnit => True
  | a_TmUnit => True
  | a_Pi _ A B => deg n A /\ deg (S n) B
  | a_Abs _ A a => deg n A /\ deg (S n) a
  | a_App a _ b => deg n a /\ deg n b
  | a_Type _ => True
  | a_Var_b k => (k < n)%nat
  | a_Var_f x => True
  | a_CEq _ a b _ A => deg n a /\ deg n b /\ deg n A
  | a_Refl => True
  | a_Transp a b => deg n a /\ deg n b
  | a_T _ A => deg n A
  | a_Box _ a => deg n a
  | a_Unbox _ a => deg n a
  | a_SSigma _ A B => deg n A /\ deg (S n) B
  | a_SPair a _ b => deg n a /\ deg n b
  | a_Proj1 _ a => deg n a
  | a_Proj2 _ a => deg n a
  | a_Bool => True
  | a_True => True
  | a_False => True
  | a_If a b0 b1 => deg n a /\ deg n b0 /\ deg n b1
  end.

Fixpoint size_tm (t : tm) : nat :=
  match t with
  | a_Pi _ A B => S (size_tm A + size_tm B)
  | a_Abs _ A a => S (size_tm A + size_tm a)
  | a_App a _ b => S (size_tm a + size_tm b)
  | a_CEq _ a b _ A => S (size_tm a + size_tm b + size_tm A)
  | a_Transp a b => S (size_tm a + size_tm b)
  | a_T _ A => S (size_tm A)
  | a_Box _ a => S (size_tm a)
  | a_Unbox _ a => S (size_tm a)
  | a_SSigma _ A B => S (size_tm A + size_tm B)
  | a_SPair a _ b => S (size_tm a + size_tm b)
  | a_Proj1 _ a => S (size_tm a)
  | a_Proj2 _ a => S (size_tm a)
  | a_If a b0 b1 => S (size_tm a + size_tm b0 + size_tm b1)
  | _ => 1
  end.

Ltac tm_ind t := induction t; intros; simpl in *.
Ltac case_eq_dec := match goal with |- context[@eq_dec ?T ?i ?a ?b] =>
  destruct (@eq_dec T i a b); cbn [is_left] end.

Lemma size_open_var : forall t k x,
  size_tm (open_tm_wrt_tm_rec k (a_Var_f x) t) = size_tm t.
Proof.
  tm_ind t; auto;
  try (destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto).
Qed.

Lemma deg_mono : forall t n m, deg n t -> (n <= m)%nat -> deg m t.
Proof.
  tm_ind t; intuition (eauto; try lia).
  all: eapply IHt2; eauto; lia.
Qed.

Lemma open_rec_deg : forall t n k u, deg n t -> (n <= k)%nat ->
  open_tm_wrt_tm_rec k u t = t.
Proof.
  tm_ind t; f_equal; intuition (eauto; try lia).
  all: try (eapply IHt2; eauto; lia).
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; auto; lia.
Qed.

Lemma deg_open_rec : forall t n u, deg (S n) t -> deg n u ->
  deg n (open_tm_wrt_tm_rec n u t).
Proof.
  tm_ind t; intuition (eauto using deg_mono).
  destruct (lt_eq_lt_dec n n0) as [[?|?]|?]; simpl; auto; lia.
Qed.

Lemma deg_open_rec_inv : forall t n u, deg n (open_tm_wrt_tm_rec n u t) -> deg (S n) t.
Proof.
  tm_ind t; intuition eauto.
  destruct (lt_eq_lt_dec n n0) as [[?|?]|?]; simpl in *; lia.
Qed.

Lemma lc_deg : forall t, lc_tm t -> deg 0 t.
Proof.
  induction 1; simpl; intuition eauto;
  match goal with H : forall x, deg 0 (open_tm_wrt_tm _ (a_Var_f x)) |- _ =>
    eapply deg_open_rec_inv; apply (H (fresh nil)) end.
Qed.

Lemma deg_lc_size : forall n t, (size_tm t < n)%nat -> deg 0 t -> lc_tm t.
Proof.
  induction n; intros t Hs Hd; [lia|].
  destruct t; simpl in *; intuition (try constructor; eauto; try lia).
  all: try (intros x; apply IHn; [rewrite size_open_var; lia| apply deg_open_rec; simpl; auto]).
  all: try (apply IHn; [lia|auto]).
Qed.

Lemma deg_lc : forall t, deg 0 t -> lc_tm t.
Proof. intros; eapply deg_lc_size; eauto. Qed.

Lemma lc_open : forall t u, (forall x, lc_tm (open_tm_wrt_tm t (a_Var_f x))) -> lc_tm u ->
  lc_tm (open_tm_wrt_tm t u).
Proof.
  intros. apply deg_lc. unfold open_tm_wrt_tm in *. apply deg_open_rec.
  - eapply deg_open_rec_inv. apply lc_deg. apply (H (fresh nil)).
  - apply lc_deg; auto.
Qed.

Lemma open_lc : forall t k u, lc_tm t -> open_tm_wrt_tm_rec k u t = t.
Proof. intros. eapply open_rec_deg; eauto using lc_deg. lia. Qed.

Lemma subst_deg : forall t n u y, deg n t -> deg 0 u -> deg n (subst_tm u y t).
Proof.
  tm_ind t; intuition eauto.
  case_eq_dec; simpl; eauto. eapply deg_mono; eauto; lia.
Qed.

Lemma lc_subst : forall t u y, lc_tm t -> lc_tm u -> lc_tm (subst_tm u y t).
Proof. intros. apply deg_lc. apply subst_deg; apply lc_deg; auto. Qed.

Lemma subst_fresh : forall t u y, y `notin` fv_tm t -> subst_tm u y t = t.
Proof.
  tm_ind t; f_equal; eauto.
  case_eq_dec; subst; auto. fsetdec.
Qed.

Lemma subst_open_rec : forall t u y v k, lc_tm u ->
  subst_tm u y (open_tm_wrt_tm_rec k v t) =
  open_tm_wrt_tm_rec k (subst_tm u y v) (subst_tm u y t).
Proof.
  tm_ind t; f_equal; eauto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
  - case_eq_dec; simpl; auto. rewrite open_lc; auto.
Qed.

Lemma subst_open : forall t u y v, lc_tm u ->
  subst_tm u y (open_tm_wrt_tm t v) = open_tm_wrt_tm (subst_tm u y t) (subst_tm u y v).
Proof. intros. unfold open_tm_wrt_tm. apply subst_open_rec; auto. Qed.

Lemma subst_open_var : forall t u y x, x <> y -> lc_tm u ->
  subst_tm u y (open_tm_wrt_tm t (a_Var_f x)) = open_tm_wrt_tm (subst_tm u y t) (a_Var_f x).
Proof.
  intros. rewrite subst_open; auto. simpl. case_eq_dec; [contradiction|auto].
Qed.

Lemma subst_intro_rec : forall t u x k, x `notin` fv_tm t ->
  open_tm_wrt_tm_rec k u t = subst_tm u x (open_tm_wrt_tm_rec k (a_Var_f x) t).
Proof.
  tm_ind t; f_equal; eauto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
    case_eq_dec; congruence.
  - case_eq_dec; subst; auto. fsetdec.
Qed.

Lemma subst_intro : forall t u x, x `notin` fv_tm t ->
  open_tm_wrt_tm t u = subst_tm u x (open_tm_wrt_tm t (a_Var_f x)).
Proof. intros. apply subst_intro_rec; auto. Qed.

Lemma subst_same : forall t x, subst_tm (a_Var_f x) x t = t.
Proof.
  tm_ind t; f_equal; eauto.
  case_eq_dec; subst; auto.
Qed.

Lemma fv_open_lower : forall t k u, fv_tm t [<=] fv_tm (open_tm_wrt_tm_rec k u t).
Proof.
  tm_ind t; try fsetdec.
  all: repeat match goal with H : forall k u, _ |- _ =>
         pose proof (H k u); pose proof (H (S k) u); clear H end; try fsetdec.
Qed.

Lemma fv_open_upper : forall t k u, fv_tm (open_tm_wrt_tm_rec k u t) [<=] fv_tm u \u fv_tm t.
Proof.
  tm_ind t; try fsetdec.
  all: repeat match goal with H : forall k u, _ |- _ =>
         pose proof (H k u); pose proof (H (S k) u); clear H end; try fsetdec.
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; fsetdec.
Qed.

Lemma fv_subst_upper : forall t u x, fv_tm (subst_tm u x t) [<=] fv_tm u \u remove x (fv_tm t).
Proof.
  tm_ind t; try fsetdec.
  all: repeat match goal with H : forall u x, _ |- _ => specialize (H u x) end; try fsetdec.
  case_eq_dec; simpl; fsetdec.
Qed.

Lemma close_fresh : forall t k x, x `notin` fv_tm (close_rec k x t).
Proof.
  tm_ind t; auto.
  case_eq_dec; simpl; auto.
Qed.

Lemma open_close_rec : forall t k x, deg k t ->
  open_tm_wrt_tm_rec k (a_Var_f x) (close_rec k x t) = t.
Proof.
  tm_ind t; f_equal; intuition eauto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; auto; lia.
  - case_eq_dec; subst; simpl; auto.
    destruct (lt_eq_lt_dec k k) as [[?|?]|?]; auto; lia.
Qed.

Lemma deg_close : forall t k x, deg k t -> deg (S k) (close_rec k x t).
Proof.
  tm_ind t; intuition eauto.
  case_eq_dec; simpl; auto.
Qed.

Lemma open_close : forall t x, lc_tm t -> open_tm_wrt_tm (close_tm x t) (a_Var_f x) = t.
Proof. intros. apply open_close_rec. apply lc_deg; auto. Qed.

Lemma lc_open_close : forall t x u, lc_tm t -> lc_tm u -> lc_tm (open_tm_wrt_tm (close_tm x t) u).
Proof.
  intros. apply deg_lc. apply deg_open_rec. apply deg_close. apply lc_deg; auto.
  apply lc_deg; auto.
Qed.

Lemma subst_var_close : forall c x y, lc_tm c ->
  subst_tm (a_Var_f y) x c = open_tm_wrt_tm (close_tm x c) (a_Var_f y).
Proof.
  intros. rewrite (@subst_intro (close_tm x c) (a_Var_f y) x).
  rewrite open_close; auto. apply close_fresh.
Qed.

Lemma open_open_comm : forall t j k w v, (j <= k)%nat -> lc_tm w -> lc_tm v ->
  open_tm_wrt_tm_rec k w (open_tm_wrt_tm_rec j v t) =
  open_tm_wrt_tm_rec j v (open_tm_wrt_tm_rec (S k) w t).
Proof.
  induction t; intros j k w v Hjk Hw Hv; simpl; try reflexivity;
  try solve [f_equal; first [apply IHt1 | apply IHt2 | apply IHt3 | apply IHt]; auto; lia].
  repeat (first [ match goal with |- context [lt_eq_lt_dec ?a ?b] =>
                     destruct (lt_eq_lt_dec a b) as [[?|?]|?] end | progress simpl ]);
    try lia; subst; auto; try (rewrite open_lc; auto); f_equal; lia.
Qed.

(* ---------------- Par ---------------- *)

Ltac gather_atoms ::=
  let A := gather_atoms_with (fun x : atoms => x) in
  let B := gather_atoms_with (fun x : atom => singleton x) in
  let C := gather_atoms_with (fun x : tm => fv_tm x) in
  let D := gather_atoms_with (fun x : econtext => dom x) in
  let E := gather_atoms_with (fun x : context => dom x) in
  constr:(A \u B \u C \u D \u E).

Notation open := open_tm_wrt_tm.

(* Graded parallel reduction; with [bt = false] there are no beta rules,
   and [Par false P psi a a] expresses that [a] is well-graded. *)
Inductive Par (bt : bool) : econtext -> grade -> tm -> tm -> Prop :=
 | P_Var : forall P psi x psi0,
     uniq P -> psi0 <= psi -> binds x psi0 P ->
     Par bt P psi (a_Var_f x) (a_Var_f x)
 | P_Type : forall P psi s, uniq P -> Par bt P psi (a_Type s) (a_Type s)
 | P_App : forall P psi b0 b1 psi0 a0 a1,
     Par bt P psi b0 b1 -> CPar bt P psi psi0 a0 a1 ->
     Par bt P psi (a_App b0 psi0 a0) (a_App b1 psi0 a1)
 | P_AppAbs : forall L P psi psi0 A b0 b1 a0 a1,
     bt = true -> lc_tm A ->
     (forall x, x `notin` L -> Par bt (x ~ psi0 ++ P) psi (open b0 (a_Var_f x)) (open b1 (a_Var_f x))) ->
     CPar bt P psi psi0 a0 a1 ->
     Par bt P psi (a_App (a_Abs psi0 A b0) psi0 a0) (open b1 a1)
 | P_Abs : forall L P psi psi0 A0 A1 b0 b1,
     lc_tm A0 -> lc_tm A1 ->
     (forall x, x `notin` L -> Par bt (x ~ psi0 ++ P) psi (open b0 (a_Var_f x)) (open b1 (a_Var_f x))) ->
     Par bt P psi (a_Abs psi0 A0 b0) (a_Abs psi0 A1 b1)
 | P_Pi : forall L P psi psi0 A0 A1 B0 B1,
     Par bt P psi A0 A1 ->
     (forall x, x `notin` L -> Par bt (x ~ psi0 ++ P) psi (open B0 (a_Var_f x)) (open B1 (a_Var_f x))) ->
     Par bt P psi (a_Pi psi0 A0 B0) (a_Pi psi0 A1 B1)
 | P_Refl : forall P psi, uniq P -> Par bt P psi a_Refl a_Refl
 | P_Transp : forall P psi a0 a1 b0 b1,
     Par bt P psi a0 a1 -> Par bt P psi b0 b1 ->
     Par bt P psi (a_Transp a0 b0) (a_Transp a1 b1)
 | P_TranspRefl : forall P psi b0 b1,
     bt = true -> Par bt P psi b0 b1 ->
     Par bt P psi (a_Transp a_Refl b0) b1
 | P_CEq : forall P psi psi0 a0 a1 b0 b1 psi1 A0 A1,
     lc_tm A0 -> lc_tm A1 ->
     Par bt P psi a0 a1 -> Par bt P psi b0 b1 -> psi0 <= psi ->
     Par bt P psi (a_CEq psi0 a0 b0 psi1 A0) (a_CEq psi0 a1 b1 psi1 A1)
 | P_T : forall P psi psi0 A B,
     Par bt P psi A B -> Par bt P psi (a_T psi0 A) (a_T psi0 B)
 | P_Box : forall P psi psi0 a b,
     CPar bt P psi psi0 a b -> Par bt P psi (a_Box psi0 a) (a_Box psi0 b)
 | P_Unbox : forall P psi psi0 a b,
     Par bt P psi a b -> psi0 <= psi -> Par bt P psi (a_Unbox psi0 a) (a_Unbox psi0 b)
 | P_UnboxBox : forall P psi psi0 a b,
     bt = true -> Par bt P psi a b -> psi0 <= psi ->
     Par bt P psi (a_Unbox psi0 (a_Box psi0 a)) b
 | P_Proj1 : forall P psi psi0 a b,
     Par bt P psi a b -> psi0 <= psi -> Par bt P psi (a_Proj1 psi0 a) (a_Proj1 psi0 b)
 | P_Proj2 : forall P psi psi0 a b,
     Par bt P psi a b -> Par bt P psi (a_Proj2 psi0 a) (a_Proj2 psi0 b)
 | P_Proj1Beta : forall P psi psi0 a1 a1' a2 a2',
     bt = true -> Par bt P psi a1 a1' -> Par bt P psi a2 a2' -> psi0 <= psi ->
     Par bt P psi (a_Proj1 psi0 (a_SPair a1 psi0 a2)) a1'
 | P_Proj2Beta : forall P psi psi0 a1 a1' a2 a2',
     bt = true -> CPar bt P psi psi0 a1 a1' -> Par bt P psi a2 a2' ->
     Par bt P psi (a_Proj2 psi0 (a_SPair a1 psi0 a2)) a2'
 | P_SPair : forall P psi psi0 a0 a1 b0 b1,
     CPar bt P psi psi0 a0 a1 -> Par bt P psi b0 b1 ->
     Par bt P psi (a_SPair a0 psi0 b0) (a_SPair a1 psi0 b1)
 | P_SSigma : forall L P psi psi0 A0 A1 B0 B1,
     Par bt P psi A0 A1 ->
     (forall x, x `notin` L -> Par bt (x ~ psi0 ++ P) psi (open B0 (a_Var_f x)) (open B1 (a_Var_f x))) ->
     Par bt P psi (a_SSigma psi0 A0 B0) (a_SSigma psi0 A1 B1)
 | P_TyUnit : forall P psi, uniq P -> Par bt P psi a_TyUnit a_TyUnit
 | P_TmUnit : forall P psi, uniq P -> Par bt P psi a_TmUnit a_TmUnit
 | P_Bool : forall P psi, uniq P -> Par bt P psi a_Bool a_Bool
 | P_True : forall P psi, uniq P -> Par bt P psi a_True a_True
 | P_False : forall P psi, uniq P -> Par bt P psi a_False a_False
 | P_If : forall P psi a0 a1 b0 b1 c0 c1,
     Par bt P psi a0 a1 -> Par bt P psi b0 b1 -> Par bt P psi c0 c1 ->
     Par bt P psi (a_If a0 b0 c0) (a_If a1 b1 c1)
 | P_IfTrue : forall P psi b0 b1 c0 c1,
     bt = true -> Par bt P psi b0 b1 -> Par bt P psi c0 c1 ->
     Par bt P psi (a_If a_True b0 c0) b1
 | P_IfFalse : forall P psi b0 b1 c0 c1,
     bt = true -> Par bt P psi b0 b1 -> Par bt P psi c0 c1 ->
     Par bt P psi (a_If a_False b0 c0) c1
with CPar (bt : bool) : econtext -> grade -> grade -> tm -> tm -> Prop :=
 | CP_Leq : forall P psi psi0 a b,
     psi0 <= psi -> Par bt P psi a b -> CPar bt P psi psi0 a b
 | CP_NLeq : forall P psi psi0 a b,
     lc_tm a -> lc_tm b -> ~ (psi0 <= psi) -> uniq P -> CPar bt P psi psi0 a b.

Scheme Par_mut := Induction for Par Sort Prop
  with CPar_mut := Induction for CPar Sort Prop.
Combined Scheme Par_CPar_mut from Par_mut, CPar_mut.

Notation Grade P psi a := (Par false P psi a a).
Notation CGrade P psi psi0 a := (CPar false P psi psi0 a a).

(* ---------------------------------------------------------------- *)
(* basic properties                                                   *)

Lemma par_uniq_mut : forall bt,
  (forall P psi a b, Par bt P psi a b -> uniq P) /\
  (forall P psi psi0 a b, CPar bt P psi psi0 a b -> uniq P).
Proof.
  intros bt; apply Par_CPar_mut; intros; auto;
  try (pick fresh x; repeat match goal with H : forall x, x `notin` _ -> uniq _ |- _ =>
      specialize (H x ltac:(fsetdec)) end; destruct_uniq; auto).
Qed.

Lemma par_uniq : forall bt P psi a b, Par bt P psi a b -> uniq P.
Proof. intros. exact (proj1 (par_uniq_mut bt) _ _ _ _ H). Qed.
Lemma cpar_uniq : forall bt P psi psi0 a b, CPar bt P psi psi0 a b -> uniq P.
Proof. intros. exact (proj2 (par_uniq_mut bt) _ _ _ _ _ H). Qed.

Lemma lc_binder : forall L b,
  (forall x, x `notin` L -> lc_tm (open b (a_Var_f x))) ->
  forall x, lc_tm (open b (a_Var_f x)).
Proof.
  intros. pick fresh y for (L \u fv_tm b).
  rewrite (@subst_intro b (a_Var_f x) y); auto.
  apply lc_subst; [apply H; fsetdec | constructor].
Qed.

Lemma lc_binder2 : forall L b0 b1,
  (forall x, x `notin` L -> lc_tm (open b0 (a_Var_f x)) /\ lc_tm (open b1 (a_Var_f x))) ->
  (forall x, lc_tm (open b0 (a_Var_f x))) /\ (forall x, lc_tm (open b1 (a_Var_f x))).
Proof. intros; split; apply (@lc_binder L); intros; eapply H; eauto. Qed.

Lemma par_lc_mut : forall bt,
  (forall P psi a b, Par bt P psi a b -> lc_tm a /\ lc_tm b) /\
  (forall P psi psi0 a b, CPar bt P psi psi0 a b -> lc_tm a /\ lc_tm b).
Proof.
  intros bt; apply Par_CPar_mut; intros;
  repeat match goal with H : forall x, x `notin` _ -> _ /\ _ |- _ => apply lc_binder2 in H; destruct H end;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  split; repeat constructor; auto using lc_open.
Qed.

Lemma par_lc1 : forall bt P psi a b, Par bt P psi a b -> lc_tm a.
Proof. intros. destruct (proj1 (par_lc_mut bt) _ _ _ _ H); auto. Qed.
Lemma par_lc2 : forall bt P psi a b, Par bt P psi a b -> lc_tm b.
Proof. intros. destruct (proj1 (par_lc_mut bt) _ _ _ _ H); auto. Qed.
Lemma cpar_lc1 : forall bt P psi psi0 a b, CPar bt P psi psi0 a b -> lc_tm a.
Proof. intros. destruct (proj2 (par_lc_mut bt) _ _ _ _ _ H); auto. Qed.
Lemma cpar_lc2 : forall bt P psi psi0 a b, CPar bt P psi psi0 a b -> lc_tm b.
Proof. intros. destruct (proj2 (par_lc_mut bt) _ _ _ _ _ H); auto. Qed.

Ltac lc_tac :=
  match goal with
  | H : lc_tm ?a |- lc_tm ?a => exact H
  | |- lc_tm (subst_tm _ _ _) => apply lc_subst; lc_tac
  | H : Par _ _ _ ?a _ |- lc_tm ?a => exact (par_lc1 _ _ _ _ _ H)
  | H : Par _ _ _ _ ?a |- lc_tm ?a => exact (par_lc2 _ _ _ _ _ H)
  | H : CPar _ _ _ _ ?a _ |- lc_tm ?a => exact (cpar_lc1 _ _ _ _ _ _ H)
  | H : CPar _ _ _ _ _ ?a |- lc_tm ?a => exact (cpar_lc2 _ _ _ _ _ _ H)
  end.

Ltac uniq_tac := first [assumption | eapply par_uniq; eassumption | eapply cpar_uniq; eassumption].

Ltac neq_solve := let H := fresh in intro H; subst;
  match goal with Hy : _ `notin` _ |- False => apply Hy; clear; fsetdec end.
Ltac fresh_solve := match goal with H : _ `notin` _ |- _ `notin` _ => clear - H; fsetdec end.

(* ---------------------------------------------------------------- *)
(* weakening                                                          *)

Ltac rewrite_binder_env F G P0 :=
  match goal with |- context [?x ~ ?g ++ F ++ G ++ P0] => rewrite_env ((x ~ g ++ F) ++ G ++ P0) end.

Ltac par_binder_ctor :=
  let LL := gather_atoms in
  first [ eapply P_Abs with (L := LL) | eapply P_Pi with (L := LL)
        | eapply P_SSigma with (L := LL) | eapply P_AppAbs with (L := LL) ].

Lemma par_weaken_mut : forall bt,
  (forall P psi a b, Par bt P psi a b -> forall F G P0, P = F ++ P0 ->
      uniq (F ++ G ++ P0) -> Par bt (F ++ G ++ P0) psi a b) /\
  (forall P psi psi0 a b, CPar bt P psi psi0 a b -> forall F G P0, P = F ++ P0 ->
      uniq (F ++ G ++ P0) -> CPar bt (F ++ G ++ P0) psi psi0 a b).
Proof.
  intros bt; apply Par_CPar_mut; intros; subst;
  match goal with
  | H : forall x, x `notin` _ -> forall _ _ _, _ |- _ =>
    par_binder_ctor; try (match goal with |- forall _, _ => fail 1 | _ => solve [eauto] end);
    intros x Hx;
    rewrite_binder_env F G P0; eapply H; [fresh_solve | simpl_env; reflexivity | solve_uniq]
  | |- Par _ _ _ (a_Var_f _) _ => eapply P_Var; [| eassumption |]; eauto using binds_weaken
  | |- CPar _ _ _ _ _ _ => first [solve [eapply CP_Leq; eauto] | solve [eapply CP_NLeq; eauto]]
  | _ => econstructor; eauto
  end.
Qed.

Lemma par_weaken : forall bt F G P0 psi a b, Par bt (F ++ P0) psi a b ->
  uniq (F ++ G ++ P0) -> Par bt (F ++ G ++ P0) psi a b.
Proof. intros. eapply par_weaken_mut; eauto. Qed.

Lemma cpar_weaken : forall bt F G P0 psi psi0 a b, CPar bt (F ++ P0) psi psi0 a b ->
  uniq (F ++ G ++ P0) -> CPar bt (F ++ G ++ P0) psi psi0 a b.
Proof. intros. eapply par_weaken_mut; eauto. Qed.

Lemma par_weaken_front : forall bt G P0 psi a b, Par bt P0 psi a b ->
  uniq (G ++ P0) -> Par bt (G ++ P0) psi a b.
Proof. intros. rewrite_env (nil ++ G ++ P0). apply par_weaken; simpl_env; auto. Qed.

(* ---------------------------------------------------------------- *)
(* substitution                                                       *)

Ltac push_subst_open :=
  repeat match goal with |- context [open (subst_tm ?u ?x ?b) (a_Var_f ?y)] =>
    rewrite <- (@subst_open_var b u x y); [| neq_solve | lc_tac] end.

Ltac sub_ih :=
  match goal with H : forall _ _ _ _ _ _, _ = _ -> _ |- _ =>
    eapply H; [reflexivity | eassumption] end.

Ltac subst_case :=
  match goal with
  | H : forall x, x `notin` _ -> forall _ _ _ _ _ _, _ |- _ =>
    par_binder_ctor;
    try (match goal with |- forall _, _ => fail 1 | _ => first [reflexivity | lc_tac | sub_ih] end);
    intros y Hy; push_subst_open;
    match goal with |- Par _ (?y ~ ?g ++ ?F ++ ?P0) _ _ _ => rewrite_env ((y ~ g ++ F) ++ P0) end;
    eapply H; [fresh_solve | simpl_env; reflexivity | eassumption]
  | |- Par _ _ _ (if _ then _ else _) _ =>
    case_eq_dec; subst;
    [ match goal with H : binds ?x ?g (?F ++ ?x ~ ?g0 ++ ?P0) |- _ =>
        assert (g = g0) by (eapply binds_mid_eq; eassumption); subst end;
      match goal with H : CPar _ _ _ _ _ _ |- _ => inversion H; subst; [|contradiction] end;
      apply par_weaken_front; [assumption | eapply uniq_remove_mid; eassumption]
    | eapply P_Var; [eapply uniq_remove_mid; eassumption | eassumption | eapply binds_remove_mid; eassumption] ]
  | |- CPar _ _ _ _ _ _ =>
    first [ eapply CP_Leq; [assumption | sub_ih]
          | eapply CP_NLeq; [lc_tac | lc_tac | assumption | eapply uniq_remove_mid; eassumption]]
  | _ => econstructor; first [reflexivity | assumption | sub_ih | lc_tac | eapply uniq_remove_mid; eassumption]
  end.

Lemma par_subst_mut : forall bt,
  (forall P psi a b, Par bt P psi a b -> forall F x psi0 P0 u v,
      P = F ++ x ~ psi0 ++ P0 -> CPar bt P0 psi psi0 u v ->
      Par bt (F ++ P0) psi (subst_tm u x a) (subst_tm v x b)) /\
  (forall P psi psi1 a b, CPar bt P psi psi1 a b -> forall F x psi0 P0 u v,
      P = F ++ x ~ psi0 ++ P0 -> CPar bt P0 psi psi0 u v ->
      CPar bt (F ++ P0) psi psi1 (subst_tm u x a) (subst_tm v x b)).
Proof.
  intros bt; apply Par_CPar_mut; intros; subst; simpl;
  try match goal with |- context [subst_tm ?v ?x (open ?b ?a)] =>
        rewrite (@subst_open b v x a); [| lc_tac] end.
  all: subst_case.
Qed.

Lemma par_subst : forall bt F x psi0 P0 psi a b u v,
  Par bt (F ++ x ~ psi0 ++ P0) psi a b -> CPar bt P0 psi psi0 u v ->
  Par bt (F ++ P0) psi (subst_tm u x a) (subst_tm v x b).
Proof. intros. eapply par_subst_mut; eauto. Qed.

Lemma cpar_subst : forall bt F x psi0 P0 psi psi1 a b u v,
  CPar bt (F ++ x ~ psi0 ++ P0) psi psi1 a b -> CPar bt P0 psi psi0 u v ->
  CPar bt (F ++ P0) psi psi1 (subst_tm u x a) (subst_tm v x b).
Proof. intros. eapply par_subst_mut; eauto. Qed.

(* opening a binder body with a related argument *)
Lemma par_open : forall bt L P psi psi0 b0 b1 u v,
  (forall x, x `notin` L -> Par bt (x ~ psi0 ++ P) psi (open b0 (a_Var_f x)) (open b1 (a_Var_f x))) ->
  CPar bt P psi psi0 u v ->
  Par bt P psi (open b0 u) (open b1 v).
Proof.
  intros. pick fresh x for (L \u fv_tm b0 \u fv_tm b1).
  rewrite (@subst_intro b0 u x); auto. rewrite (@subst_intro b1 v x); auto.
  rewrite_env (nil ++ P). eapply par_subst; eauto.
Qed.

(* ---------------- Par2 ---------------- *)
Import Order.Theory.

(* ---------------------------------------------------------------- *)
(* grade arithmetic                                                   *)

Lemma gtrans : forall (a b c : grade), a <= b -> b <= c -> a <= c.
Proof. intros. eapply le_trans; eauto. Qed.

Lemma gmeet : forall (a g1 g2 : grade), a <= g1 -> a <= g2 -> a <= g1 `&` g2.
Proof. intros. rewrite lexI. apply/andP; split; auto. Qed.

Lemma gmeet_l : forall (g1 g2 : grade), g1 `&` g2 <= g1.
Proof. intros. apply leIl. Qed.

Lemma gmeet_r : forall (g1 g2 : grade), g1 `&` g2 <= g2.
Proof. intros. apply leIr. Qed.

Lemma gjoin_l : forall (g1 g2 : grade), g1 <= g1 `|` g2.
Proof. intros. apply leUl. Qed.

Lemma gjoin_r : forall (g1 g2 : grade), g2 <= g1 `|` g2.
Proof. intros. apply leUr. Qed.

Lemma grefl : forall (g : grade), g <= g.
Proof. intros. apply lexx. Qed.

Lemma gdec : forall (a b : grade), (a <= b) \/ ~ (a <= b).
Proof. intros. destruct (a <= b); auto. Qed.

Ltac gle := first [ assumption | apply grefl
  | match goal with H : _ |- _ => eapply (gtrans _ _ _ H); assumption end ].

(* ---------------------------------------------------------------- *)
(* inversion helpers                                                  *)

Ltac inv_grade :=
  repeat match goal with
  | H : Par false _ _ ?t _ |- _ =>
      tryif is_var t then fail else (inversion H; clear H; subst; try discriminate)
  end.

Ltac fresh_solve' := first [fresh_solve | fsetdec].

Create HintDb ih.
#[export] Hint Resolve eq_refl : ih.

(* ---------------------------------------------------------------- *)
(* monotonicity in the beta flag                                      *)

Lemma par_false_mut : forall bt,
  (forall P psi a b, Par bt P psi a b -> bt = false -> forall bt', Par bt' P psi a b) /\
  (forall P psi psi0 a b, CPar bt P psi psi0 a b -> bt = false -> forall bt', CPar bt' P psi psi0 a b).
Proof.
  intros bt; apply Par_CPar_mut; intros; subst; try discriminate;
  match goal with
  | H : forall x, x `notin` _ -> _ = false -> _ |- _ =>
    par_binder_ctor; try (match goal with |- forall _, _ => fail 1 | _ => solve [eauto 3 with ih nocore] end);
    intros x Hx; eapply H; [fresh_solve | reflexivity]
  | |- Par _ _ _ (a_Var_f _) _ => eapply P_Var; eassumption
  | |- CPar _ _ _ _ _ _ => first [solve [eapply CP_Leq; eauto 3 with ih nocore] | solve [eapply CP_NLeq; eauto 3 with ih nocore]]
  | _ => econstructor; eauto 3 with ih nocore
  end.
Qed.

Lemma par_false : forall bt P psi a b, Par false P psi a b -> Par bt P psi a b.
Proof. intros. eapply par_false_mut; eauto. Qed.

Lemma cpar_false : forall bt P psi psi0 a b, CPar false P psi psi0 a b -> CPar bt P psi psi0 a b.
Proof. intros. eapply par_false_mut; eauto. Qed.

(* ---------------------------------------------------------------- *)
(* renaming and closing                                               *)

Lemma par_rename : forall bt x y psi0 P psi a b,
  Par bt (x ~ psi0 ++ P) psi a b -> y `notin` dom P ->
  Par bt (y ~ psi0 ++ P) psi (subst_tm (a_Var_f y) x a) (subst_tm (a_Var_f y) x b).
Proof.
  intros. destruct (eq_dec x y).
  - subst. rewrite !subst_same. auto.
  - assert (uniq (x ~ psi0 ++ P)) by (eapply par_uniq; eauto).
    rewrite_env (nil ++ y ~ psi0 ++ P).
    eapply par_subst with (psi0 := psi0).
    + simpl_env. rewrite_env (x ~ psi0 ++ y ~ psi0 ++ P).
      apply par_weaken with (F := x ~ psi0); auto.
    + destruct (gdec psi0 psi).
      * apply CP_Leq; auto. eapply P_Var; [| eassumption | simpl; auto].
        destruct_uniq; apply uniq_push; auto.
      * apply CP_NLeq; [constructor | constructor | assumption |].
        destruct_uniq; apply uniq_push; auto.
Qed.

Lemma open_subst_var : forall b x y, x `notin` fv_tm b ->
  subst_tm (a_Var_f y) x (open b (a_Var_f x)) = open b (a_Var_f y).
Proof. intros. rewrite <- subst_intro; auto. Qed.

(* choose a single body from a pointwise existential *)
Lemma par_close2 : forall bt1 bt2 L P g1 g2 psi0 b0 b1,
  (forall x, x `notin` L -> exists e,
      Par bt1 (x ~ psi0 ++ P) g1 (open b0 (a_Var_f x)) e /\
      Par bt2 (x ~ psi0 ++ P) g2 e (open b1 (a_Var_f x))) ->
  exists c, forall y, y `notin` dom P ->
      Par bt1 (y ~ psi0 ++ P) g1 (open b0 (a_Var_f y)) (open c (a_Var_f y)) /\
      Par bt2 (y ~ psi0 ++ P) g2 (open c (a_Var_f y)) (open b1 (a_Var_f y)).
Proof.
  intros. pick fresh x for (L \u fv_tm b0 \u fv_tm b1).
  destruct (H x ltac:(fsetdec)) as [e [He1 He2]].
  exists (close_tm x e). intros y Hy.
  rewrite <- (@open_subst_var b0 x y); [|fsetdec].
  rewrite <- (@open_subst_var b1 x y); [|fsetdec].
  rewrite <- subst_var_close; [| eapply par_lc2; eauto].
  split; apply par_rename; auto.
Qed.

Lemma par_close1 : forall bt L P g psi0 b0,
  (forall x, x `notin` L -> exists e, Par bt (x ~ psi0 ++ P) g (open b0 (a_Var_f x)) e) ->
  exists c, forall y, y `notin` dom P ->
      Par bt (y ~ psi0 ++ P) g (open b0 (a_Var_f y)) (open c (a_Var_f y)).
Proof.
  intros. pick fresh x for (L \u fv_tm b0).
  destruct (H x ltac:(fsetdec)) as [e He1].
  exists (close_tm x e). intros y Hy.
  rewrite <- (@open_subst_var b0 x y); [|fsetdec].
  rewrite <- subst_var_close; [| eapply par_lc2; eauto].
  apply par_rename; auto.
Qed.

(* ---------------------------------------------------------------- *)
(* regularity                                                         *)

Lemma par_regular_mut : forall bt,
  (forall P psi a b, Par bt P psi a b -> Grade P psi a /\ Grade P psi b) /\
  (forall P psi psi0 a b, CPar bt P psi psi0 a b -> CGrade P psi psi0 a /\ CGrade P psi psi0 b).
Proof.
  intros bt; apply Par_CPar_mut; intros;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  try solve [split; econstructor; eauto 3 with ih nocore].
  - (* AppAbs *)
    split.
    + eapply P_App; auto. eapply P_Abs; eauto. intros x Hx. eapply H; eauto.
    + eapply par_open; eauto. intros x Hx. eapply H; eauto.
  - split; eapply P_Abs; eauto; intros x Hx; eapply H; eauto.
  - split; eapply P_Pi; eauto; intros x Hx; eapply H0; eauto.
  - split; [eapply P_Transp; [eapply P_Refl; eapply par_uniq; eassumption | assumption] | assumption].
  - split; [eapply P_Unbox; [eapply P_Box; eapply CP_Leq; eassumption | assumption] | assumption].
  - split; [eapply P_Proj1; [eapply P_SPair; [eapply CP_Leq; eassumption | eassumption] | assumption] | assumption].
  - split; [eapply P_Proj2; eapply P_SPair; eassumption | assumption].
  - split; eapply P_SSigma; eauto; intros x Hx; eapply H0; eauto.
  - split; [eapply P_If; [eapply P_True; eapply par_uniq; eassumption | eassumption | eassumption] | assumption].
  - split; [eapply P_If; [eapply P_False; eapply par_uniq; eassumption | eassumption | eassumption] | assumption].
Qed.

Lemma par_grade1 : forall bt P psi a b, Par bt P psi a b -> Grade P psi a.
Proof. intros. destruct (proj1 (par_regular_mut bt) _ _ _ _ H); auto. Qed.
Lemma par_grade2 : forall bt P psi a b, Par bt P psi a b -> Grade P psi b.
Proof. intros. destruct (proj1 (par_regular_mut bt) _ _ _ _ H); auto. Qed.
Lemma cpar_grade1 : forall bt P psi psi0 a b, CPar bt P psi psi0 a b -> CGrade P psi psi0 a.
Proof. intros. destruct (proj2 (par_regular_mut bt) _ _ _ _ _ H); auto. Qed.
Lemma cpar_grade2 : forall bt P psi psi0 a b, CPar bt P psi psi0 a b -> CGrade P psi psi0 b.
Proof. intros. destruct (proj2 (par_regular_mut bt) _ _ _ _ _ H); auto. Qed.

Lemma grade_par : forall bt P psi a, Grade P psi a -> Par bt P psi a a.
Proof. intros. apply par_false; auto. Qed.
Lemma cgrade_cpar : forall bt P psi psi0 a, CGrade P psi psi0 a -> CPar bt P psi psi0 a a.
Proof. intros. apply cpar_false; auto. Qed.

Lemma cpar_leq : forall bt P psi psi0 a b, CPar bt P psi psi0 a b -> psi0 <= psi -> Par bt P psi a b.
Proof. intros. inversion H; subst; auto. contradiction. Qed.

Ltac binder_grade_ih H :=
  intros ?x ?Hx; eapply H; [fresh_solve' | ..];
  try match goal with H' : forall x, x `notin` _ -> Par false _ _ _ _ |- Par false _ _ _ _ =>
        eapply H'; fresh_solve' end.

(* ---------------- Par3 ---------------- *)
Import Order.Theory.

(* ---------------------------------------------------------------- *)
(* meet of grades                                                     *)

Lemma par_meet_mut :
  (forall P g1 a b, Par false P g1 a b -> forall g2, Par false P g2 a b -> Par false P (g1 `&` g2) a b) /\
  (forall P g1 psi0 a b, CPar false P g1 psi0 a b -> forall g2, CPar false P g2 psi0 a b ->
     CPar false P (g1 `&` g2) psi0 a b).
Proof.
  apply (Par_CPar_mut false); intros; try discriminate;
  match goal with
  | H : CPar false _ ?g2 _ _ _ |- CPar _ _ (_ `&` ?g2) _ _ _ => idtac
  | H : Par false _ _ _ _ |- _ => inversion H; clear H; subst; try discriminate
  end;
  match goal with
  | H : forall x, x `notin` _ -> forall _, _ -> _ |- _ =>
    par_binder_ctor;
    try (match goal with |- forall _, _ => fail 1 | _ => solve [eauto 3 with ih nocore] end);
    binder_grade_ih H
  | H1 : binds ?x ?g1 ?P, H2 : binds ?x ?g2 ?P |- Par _ _ _ (a_Var_f _) _ =>
    assert (g1 = g2) by (eapply binds_unique; eauto); subst;
    eapply P_Var; [ | | eassumption]; eauto using gmeet
  | H : CPar false _ ?g2 _ _ _ |- CPar _ _ (?g1 `&` ?g2) ?psi0 _ _ =>
    destruct (gdec psi0 (g1 `&` g2)) as [Hle|Hnle];
    [ assert (psi0 <= g1) by (eapply gtrans; [exact Hle | apply gmeet_l]);
      assert (psi0 <= g2) by (eapply gtrans; [exact Hle | apply gmeet_r]);
      first [ contradiction
            | eapply CP_Leq; [ assumption | ];
              match goal with IH : forall _, _ -> _ |- _ => apply IH end;
              eapply cpar_leq; eassumption ]
    | eapply CP_NLeq; [lc_tac | lc_tac | assumption | uniq_tac] ]
  | _ => econstructor; eauto 3 using gmeet with ih nocore
  end.
Qed.

Lemma grade_meet : forall P g1 g2 a, Grade P g1 a -> Grade P g2 a -> Grade P (g1 `&` g2) a.
Proof. intros. eapply par_meet_mut; eauto. Qed.

(* ---------------------------------------------------------------- *)
(* reduction at a higher grade restricts to a lower grade              *)

Lemma par_down_mut : forall bt,
  (forall P psi a b, Par bt P psi a b -> forall m, Grade P m a -> m <= psi -> Par bt P m a b) /\
  (forall P psi psi0 a b, CPar bt P psi psi0 a b -> forall m, CGrade P m psi0 a -> m <= psi ->
     CPar bt P m psi0 a b).
Proof.
  intros bt; apply Par_CPar_mut; intros; inv_grade;
  match goal with
  | H : forall x, x `notin` _ -> forall _, _ -> _ |- _ =>
    par_binder_ctor;
    try (match goal with |- forall _, _ => fail 1 | _ => solve [eauto 3 with ih nocore] end);
    binder_grade_ih H; eauto 3 with ih nocore
  | |- Par _ _ _ (a_Var_f _) _ => eapply P_Var; eassumption
  | H : CPar false _ ?m ?psi0 _ _ |- CPar _ _ ?m ?psi0 _ _ =>
    destruct (gdec psi0 m) as [Hle|Hnle];
    [ first [ exfalso; match goal with n : ~ _ |- _ => apply n; eapply gtrans; eassumption end
            | eapply CP_Leq; [ assumption | ];
              match goal with IH : forall _, _ -> _ |- _ => apply IH end;
              [eapply cpar_leq; eassumption | assumption] ]
    | eapply CP_NLeq; [lc_tac | lc_tac | assumption | uniq_tac] ]
  | _ => econstructor; eauto 4 using cpar_leq, gtrans with ih nocore
  end.
Qed.

Lemma par_down : forall bt P psi m a b, Par bt P psi a b -> Grade P m a -> m <= psi -> Par bt P m a b.
Proof. intros. eapply par_down_mut; eauto. Qed.

(* ---------------------------------------------------------------- *)
(* similarity (Par false) followed by reduction                       *)

Ltac inv_sim :=
  repeat match goal with
  | H : Par false _ _ _ ?t |- _ =>
      tryif is_var t then fail else (inversion H; clear H; subst; try discriminate)
  end.

Lemma sim_par_mut :
  (forall P m b c, Par true P m b c -> forall a, Par false P m a b -> Par true P m a c) /\
  (forall P m psi0 b c, CPar true P m psi0 b c -> forall a, CPar false P m psi0 a b ->
     CPar true P m psi0 a c).
Proof.
  apply (Par_CPar_mut true); intros; inv_sim;
  match goal with
  | H : forall x, x `notin` _ -> forall _, _ -> _ |- _ =>
    par_binder_ctor;
    try (match goal with |- forall _, _ => fail 1 | _ => solve [eauto 3 with ih nocore] end);
    binder_grade_ih H
  | |- Par _ _ _ (a_Var_f _) _ => eapply P_Var; eassumption
  | H : CPar false _ ?m ?psi0 _ _ |- CPar _ _ ?m ?psi0 _ _ =>
    inversion H; subst;
    first [ exfalso; match goal with n : ~ _ |- _ => apply n; assumption end
          | eapply CP_Leq; [ assumption | match goal with IH : forall _, _ -> _ |- _ => apply IH end; assumption ]
          | eapply CP_NLeq; [lc_tac | lc_tac | assumption | uniq_tac] ]
  | _ => econstructor; eauto 4 using cpar_leq with ih nocore
  end.
Qed.

Lemma sim_par : forall P m a b c, Par false P m a b -> Par true P m b c -> Par true P m a c.
Proof. intros. eapply sim_par_mut; eauto. Qed.

(* ---------------- Par4 ---------------- *)
Import Order.Theory.

Ltac up_ihs :=
  repeat match goal with IH : forall g, _ -> _ -> exists _, _ |- _ =>
    edestruct IH as [?e [? ?]]; [eassumption | eassumption | clear IH] end.

Ltac up_binder H L0 :=
  let Hpre := fresh "Hpre" in
  match goal with G : forall x, x `notin` ?L1 -> Par false _ _ _ _ |- _ =>
    epose proof (par_close2 true false (L0 \u L1)) as Hpre;
    edestruct Hpre as [?c ?Hc];
    [ intros ?x ?Hx; eapply H; [fresh_solve' | eassumption | eapply G; fresh_solve'] | ];
    clear Hpre end.

Lemma par_up_mut :
  (forall P m d e, Par true P m d e -> forall g2, m <= g2 -> Grade P g2 d ->
     exists e', Par true P g2 d e' /\ Par false P m e' e) /\
  (forall P m psi0 d e, CPar true P m psi0 d e -> forall g2, m <= g2 -> CGrade P g2 psi0 d ->
     exists e', CPar true P g2 psi0 d e' /\ CPar false P m psi0 e' e).
Proof.
  apply (Par_CPar_mut true); intros; inv_grade; up_ihs.
  all: first
   [ solve [eexists; split; econstructor; eauto 3 using gtrans with ih nocore]
   | match goal with
     | |- exists _, Par _ _ _ (a_Var_f _) _ /\ _ =>
       eexists; split;
       match goal with Hb : binds ?x ?g _ |- Par _ _ _ (a_Var_f ?x) _ =>
         eapply P_Var with (psi0 := g); [assumption | gle | exact Hb] end
     | |- exists _, Par _ _ _ (a_App (a_Abs _ _ _) _ _) _ /\ _ =>
       match goal with H : forall x, x `notin` ?L -> forall _, _ |- _ => up_binder H L end;
       eexists; split;
       [ eapply P_AppAbs with (L := dom P); [reflexivity | assumption | intros y Hy; apply (proj1 (Hc y Hy)) | eassumption]
       | eapply par_open with (L := dom P); [intros y Hy; apply (proj2 (Hc y Hy)) | eassumption] ]
     | |- exists _, Par _ _ _ (a_Abs _ _ _) _ /\ _ =>
       match goal with H : forall x, x `notin` ?L -> forall _, _ |- _ => up_binder H L end;
       eexists; split;
       [ eapply P_Abs with (L := dom P); [eassumption | eassumption | intros y Hy; apply (proj1 (Hc y Hy))]
       | eapply P_Abs with (L := dom P); [eassumption | eassumption | intros y Hy; apply (proj2 (Hc y Hy))] ]
     | |- exists _, Par _ _ _ (a_Pi _ _ _) _ /\ _ =>
       match goal with H : forall x, x `notin` ?L -> forall _, _ |- _ => up_binder H L end;
       eexists; split;
       [ eapply P_Pi with (L := dom P); [eassumption | intros y Hy; apply (proj1 (Hc y Hy))]
       | eapply P_Pi with (L := dom P); [eassumption | intros y Hy; apply (proj2 (Hc y Hy))] ]
     | |- exists _, Par _ _ _ (a_SSigma _ _ _) _ /\ _ =>
       match goal with H : forall x, x `notin` ?L -> forall _, _ |- _ => up_binder H L end;
       eexists; split;
       [ eapply P_SSigma with (L := dom P); [eassumption | intros y Hy; apply (proj1 (Hc y Hy))]
       | eapply P_SSigma with (L := dom P); [eassumption | intros y Hy; apply (proj2 (Hc y Hy))] ]
     | |- exists _, Par _ _ _ (a_Transp a_Refl _) _ /\ _ =>
       eexists; split; [eapply P_TranspRefl; [reflexivity | eassumption] | eassumption]
     | |- exists _, Par _ _ _ (a_Unbox _ (a_Box _ _)) _ /\ _ =>
       match goal with Hc : CPar false _ _ _ ?a ?a, IH : forall g, _ -> Par false _ _ ?a ?a -> _ |- _ =>
         edestruct IH as [?e' [? ?]]; [eassumption | eapply cpar_leq; [eassumption | gle] | ] end;
       eexists; split; [eapply P_UnboxBox; [reflexivity | eassumption | gle] | eassumption]
     | |- exists _, Par _ _ _ (a_Proj1 _ (a_SPair _ _ _)) _ /\ _ =>
       match goal with Hc : CPar false _ _ _ ?a ?a, IH : forall g, _ -> Par false _ _ ?a ?a -> _ |- _ =>
         edestruct IH as [?e' [? ?]]; [eassumption | eapply cpar_leq; [eassumption | gle] | ] end;
       eexists; split; [eapply P_Proj1Beta; [reflexivity | eassumption | eassumption | gle] | eassumption]
     | |- exists _, Par _ _ _ (a_Proj2 _ (a_SPair _ _ _)) _ /\ _ =>
       eexists; split; [eapply P_Proj2Beta; [reflexivity | eassumption | eassumption] | eassumption]
     | |- exists _, Par _ _ _ (a_If a_True _ _) _ /\ _ =>
       eexists; split; [eapply P_IfTrue; [reflexivity | eassumption | eassumption] | eassumption]
     | |- exists _, Par _ _ _ (a_If a_False _ _) _ /\ _ =>
       eexists; split; [eapply P_IfFalse; [reflexivity | eassumption | eassumption] | eassumption]
     | |- exists _, CPar _ _ _ _ _ _ /\ _ =>
       match goal with Hc : CPar false _ _ _ _ _ |- _ => inversion Hc; subst end;
       first
       [ exfalso; match goal with n : ~ _ |- _ => apply n; gle end
       | match goal with H : forall g, _ -> _ -> exists _, _ |- _ =>
           edestruct H as [?e' [? ?]]; [eassumption | eassumption | ] end;
         eexists; split; apply CP_Leq; eauto; gle
       | eexists; split; [apply cgrade_cpar; eassumption | apply CP_NLeq; [lc_tac | lc_tac | assumption | uniq_tac]] ]
     end ].
Qed.

Lemma par_up : forall P m g2 d e, Par true P m d e -> m <= g2 -> Grade P g2 d ->
  exists e', Par true P g2 d e' /\ Par false P m e' e.
Proof. intros. eapply par_up_mut; eauto. Qed.

(* ---------------- Conf ---------------- *)
Import Order.Theory.

Lemma par_close_join : forall L P g psi0 b1 b2,
  (forall x, x `notin` L -> exists e,
      Par true (x ~ psi0 ++ P) g (open b1 (a_Var_f x)) e /\
      Par true (x ~ psi0 ++ P) g (open b2 (a_Var_f x)) e) ->
  exists c, forall y, y `notin` dom P ->
      Par true (y ~ psi0 ++ P) g (open b1 (a_Var_f y)) (open c (a_Var_f y)) /\
      Par true (y ~ psi0 ++ P) g (open b2 (a_Var_f y)) (open c (a_Var_f y)).
Proof.
  intros. pick fresh x for (L \u fv_tm b1 \u fv_tm b2).
  destruct (H x ltac:(fsetdec)) as [e [He1 He2]].
  exists (close_tm x e). intros y Hy.
  rewrite <- (@open_subst_var b1 x y); [|fsetdec].
  rewrite <- (@open_subst_var b2 x y); [|fsetdec].
  rewrite <- subst_var_close; [| eapply par_lc2; eauto].
  split; apply par_rename; auto.
Qed.

Ltac dia_ihs :=
  repeat match goal with
  | IH : forall c, Par true ?P ?psi ?a c -> exists d, Par true _ _ ?b d /\ _,
    H : Par true ?P ?psi ?a ?c |- _ =>
      tryif unify c b then fail else (destruct (IH c H) as [?d [? ?]]; clear IH)
  | IH : forall c, CPar true ?P ?psi ?g ?a c -> exists d, CPar true _ _ _ ?b d /\ _,
    H : CPar true ?P ?psi ?g ?a ?c |- _ =>
      tryif unify c b then fail else (destruct (IH c H) as [?d [? ?]]; clear IH)
  end.

Ltac dia_binder :=
  match goal with
  | IH : forall x, x `notin` ?L -> forall c, Par true _ _ (open ?b (a_Var_f x)) c -> _,
    H2 : forall x, x `notin` ?L2 -> Par true _ _ (open ?b (a_Var_f x)) _ |- _ =>
      let Hc := fresh "Hc" in
      destruct (par_close_join (L \u L2) _ _ _ _ _
                 ltac:(intros ?x ?Hx; eapply IH; [fresh_solve' | eapply H2; fresh_solve']))
        as [?cb Hc]; clear IH
  end.

Ltac inv_pt :=
  repeat match goal with
  | H : Par true _ _ ?s ?t |- _ =>
      is_var t;
      lazymatch s with
      | a_Refl => idtac | a_True => idtac | a_False => idtac
      | a_Abs _ _ _ => idtac | a_Box _ _ => idtac | a_SPair _ _ _ => idtac end;
      inversion H; clear H; subst; try discriminate
  end.

Ltac dia_binder_to b3 :=
  match goal with
  | IH : forall x, x `notin` ?L -> forall c, Par true _ _ (open ?b (a_Var_f x)) c -> _,
    H2 : forall x, x `notin` ?L2 -> Par true _ _ (open ?b (a_Var_f x)) (open b3 (a_Var_f x)) |- _ =>
      let Hc := fresh "Hc" in
      destruct (par_close_join (L \u L2) _ _ _ _ _
                 ltac:(intros ?x ?Hx; eapply IH; [fresh_solve' | eapply H2; fresh_solve']))
        as [?cb Hc]; clear IH
  end.

Ltac s_appabs_both :=
  match goal with |- exists _, Par _ _ _ (open ?b1 ?a1) _ /\ Par _ _ _ (open ?b3 ?a3) _ =>
    dia_binder_to b3;
    match goal with Hc : forall y, y `notin` _ -> Par _ _ _ _ (open ?cb (a_Var_f y)) /\ _ ,
                    Ha1 : CPar true _ _ _ a1 ?d, Ha3 : CPar true _ _ _ a3 ?d |- _ =>
      exists (open cb d); split;
      [ eapply par_open; [intros ?y ?Hy; apply (proj1 (Hc y Hy)) | exact Ha1]
      | eapply par_open; [intros ?y ?Hy; apply (proj2 (Hc y Hy)) | exact Ha3] ]
    end
  end.

Ltac s_appabs_app :=
  match goal with |- exists _, Par _ _ _ (open ?b1 ?a1) _ /\ Par _ _ _ (a_App (a_Abs _ ?A1 ?b4) _ ?a3) _ =>
    dia_binder_to b4;
    match goal with Hc : forall y, y `notin` _ -> Par _ _ _ _ (open ?cb (a_Var_f y)) /\ _ ,
                    Ha1 : CPar true _ _ _ a1 ?d, Ha3 : CPar true _ _ _ a3 ?d |- _ =>
      exists (open cb d); split;
      [ eapply par_open; [intros ?y ?Hy; apply (proj1 (Hc y Hy)) | exact Ha1]
      | eapply P_AppAbs; [reflexivity | lc_tac | intros ?y ?Hy; apply (proj2 (Hc y Hy)) | exact Ha3] ]
    end
  end.

Ltac s_app_appabs :=
  match goal with |- exists _, Par _ _ _ (a_App (a_Abs ?g ?A1 ?b4) _ ?a1) _ /\ Par _ _ _ (open ?b3 ?a3) _ =>
    match goal with
    | IH : forall c, Par true ?P ?psi (a_Abs g ?A ?b2) c -> _,
      H2 : forall x, x `notin` ?L2 -> Par true _ _ (open ?b2 (a_Var_f x)) (open b3 (a_Var_f x)) |- _ =>
      let LL := gather_atoms in
      edestruct (IH (a_Abs g A b3)) as [?dd [?Hd1 ?Hd2]];
      [ eapply P_Abs with (L := LL); [lc_tac | lc_tac | intros ?x ?Hx; eapply H2; fresh_solve'] | ];
      inversion Hd1; clear Hd1; subst; inversion Hd2; clear Hd2; subst;
      match goal with
      | Hb1 : forall x, x `notin` _ -> Par true _ _ (open b4 (a_Var_f x)) (open ?db (a_Var_f x)),
        Hb2 : forall x, x `notin` _ -> Par true _ _ (open b3 (a_Var_f x)) (open ?db (a_Var_f x)),
        Ha1 : CPar true _ _ _ a1 ?d, Ha3 : CPar true _ _ _ a3 ?d |- _ =>
        exists (open db d); split;
        [ eapply P_AppAbs; [reflexivity | lc_tac | exact Hb1 | exact Ha1]
        | eapply par_open; [exact Hb2 | exact Ha3] ]
      end
    end
  end.

Ltac s_binder_cong :=
  match goal with
  | |- exists _, Par _ _ _ (a_Abs ?g ?A1 ?b1) _ /\ Par _ _ _ (a_Abs _ ?A3 ?b3) _ =>
    dia_binder_to b3;
    match goal with Hc : forall y, y `notin` _ -> Par _ _ _ _ (open ?cb (a_Var_f y)) /\ _ |- _ =>
      exists (a_Abs g A1 cb); split;
      [ eapply P_Abs; [lc_tac | lc_tac | intros ?y ?Hy; apply (proj1 (Hc y Hy))]
      | eapply P_Abs; [lc_tac | lc_tac | intros ?y ?Hy; apply (proj2 (Hc y Hy))] ]
    end
  | |- exists _, Par _ _ _ (a_Pi ?g ?A1 ?b1) _ /\ Par _ _ _ (a_Pi _ ?A3 ?b3) _ =>
    dia_binder_to b3;
    match goal with Hc : forall y, y `notin` _ -> Par _ _ _ _ (open ?cb (a_Var_f y)) /\ _,
                    HA1 : Par true _ _ A1 ?dA, HA3 : Par true _ _ A3 ?dA |- _ =>
      exists (a_Pi g dA cb); split;
      [ eapply P_Pi; [exact HA1 | intros ?y ?Hy; apply (proj1 (Hc y Hy))]
      | eapply P_Pi; [exact HA3 | intros ?y ?Hy; apply (proj2 (Hc y Hy))] ]
    end
  | |- exists _, Par _ _ _ (a_SSigma ?g ?A1 ?b1) _ /\ Par _ _ _ (a_SSigma _ ?A3 ?b3) _ =>
    dia_binder_to b3;
    match goal with Hc : forall y, y `notin` _ -> Par _ _ _ _ (open ?cb (a_Var_f y)) /\ _,
                    HA1 : Par true _ _ A1 ?dA, HA3 : Par true _ _ A3 ?dA |- _ =>
      exists (a_SSigma g dA cb); split;
      [ eapply P_SSigma; [exact HA1 | intros ?y ?Hy; apply (proj1 (Hc y Hy))]
      | eapply P_SSigma; [exact HA3 | intros ?y ?Hy; apply (proj2 (Hc y Hy))] ]
    end
  end.

Ltac s_simple_beta :=
  match goal with
  | |- exists _, Par _ _ _ (a_Transp a_Refl ?b1) _ /\ Par _ _ _ ?c _ =>
    match goal with Hb : Par true _ _ b1 ?d, Hc : Par true _ _ c ?d |- _ =>
      exists d; split; [eapply P_TranspRefl; [reflexivity | exact Hb] | exact Hc] end
  | |- exists _, Par _ _ _ ?c _ /\ Par _ _ _ (a_Transp a_Refl ?b1) _ =>
    match goal with Hb : Par true _ _ b1 ?d, Hc : Par true _ _ c ?d |- _ =>
      exists d; split; [exact Hc | eapply P_TranspRefl; [reflexivity | exact Hb]] end
  | |- exists _, Par _ _ _ (a_If a_True ?b1 ?c1) _ /\ Par _ _ _ ?c _ =>
    match goal with Hb : Par true _ _ b1 ?d, Hc : Par true _ _ c ?d |- _ =>
      exists d; split; [eapply P_IfTrue; [reflexivity | exact Hb | apply grade_par; eapply par_grade2; eassumption] | exact Hc] end
  | |- exists _, Par _ _ _ ?c _ /\ Par _ _ _ (a_If a_True ?b1 ?c1) _ =>
    match goal with Hb : Par true _ _ b1 ?d, Hc : Par true _ _ c ?d |- _ =>
      exists d; split; [exact Hc | eapply P_IfTrue; [reflexivity | exact Hb | apply grade_par; eapply par_grade2; eassumption]] end
  | |- exists _, Par _ _ _ (a_If a_False ?b1 ?c1) _ /\ Par _ _ _ ?c _ =>
    match goal with Hb : Par true _ _ c1 ?d, Hc : Par true _ _ c ?d |- _ =>
      exists d; split; [eapply P_IfFalse; [reflexivity | apply grade_par; eapply par_grade2; eassumption | exact Hb] | exact Hc] end
  | |- exists _, Par _ _ _ ?c _ /\ Par _ _ _ (a_If a_False ?b1 ?c1) _ =>
    match goal with Hb : Par true _ _ c1 ?d, Hc : Par true _ _ c ?d |- _ =>
      exists d; split; [exact Hc | eapply P_IfFalse; [reflexivity | apply grade_par; eapply par_grade2; eassumption | exact Hb]] end
  end.

Ltac s_box_beta :=
  match goal with
  | IH : forall c, Par true ?P ?psi (a_Box ?g ?a0) c -> exists d, Par true _ _ (a_Box _ ?b0) d /\ _,
    H6 : Par true ?P ?psi ?a0 ?c |- _ =>
    edestruct (IH (a_Box g c)) as [?dd [?Hd1 ?Hd2]];
    [ eapply P_Box; eapply CP_Leq; [gle | exact H6] | ];
    inversion Hd1; clear Hd1; subst; inversion Hd2; clear Hd2; subst;
    match goal with Hx : CPar true _ _ _ b0 ?d', Hy : CPar true _ _ _ c ?d' |- _ =>
      exists d'; split;
      first [ eapply P_UnboxBox; [reflexivity | eapply cpar_leq; [exact Hx | gle] | gle]
            | eapply cpar_leq; [exact Hy | gle] ] end
  end.

Ltac s_pair_beta :=
  match goal with
  | IH : forall c, Par true ?P ?psi (a_SPair ?a1 ?g ?a2) c -> exists d, Par true _ _ (a_SPair ?b1 _ ?b2) d /\ _ |- _ =>
    match goal with
    | |- context [a_Proj1 _ _] =>
      match goal with H6 : Par true P psi a1 ?c, H7 : Par true P psi a2 ?c2 |- _ =>
        edestruct (IH (a_SPair c g c2)) as [?dd [?Hd1 ?Hd2]];
        [ eapply P_SPair; [eapply CP_Leq; [gle | exact H6] | exact H7] | ];
        inversion Hd1; clear Hd1; subst; inversion Hd2; clear Hd2; subst;
        match goal with Hx : CPar true _ _ _ b1 ?d', Hy : CPar true _ _ _ c ?d',
                        Hz : Par true _ _ b2 ?d2 |- _ =>
          exists d'; split;
          first [ eapply P_Proj1Beta; [reflexivity | eapply cpar_leq; [exact Hx | gle] | exact Hz | gle]
                | eapply cpar_leq; [exact Hy | gle] ] end
      end
    | |- context [a_Proj2 _ _] =>
      match goal with H6 : CPar true P psi g a1 ?c, H7 : Par true P psi a2 ?c2 |- _ =>
        edestruct (IH (a_SPair c g c2)) as [?dd [?Hd1 ?Hd2]];
        [ eapply P_SPair; [exact H6 | exact H7] | ];
        inversion Hd1; clear Hd1; subst; inversion Hd2; clear Hd2; subst;
        match goal with Hx : CPar true _ _ _ b1 ?d1, Hy : Par true _ _ c2 ?d',
                        Hz : Par true _ _ b2 ?d' |- _ =>
          exists d'; split;
          first [ eapply P_Proj2Beta; [reflexivity | exact Hx | exact Hz]
                | exact Hy ] end
      end
    end
  end.

Ltac s_beta_first :=
  match goal with
  | |- exists _, Par _ _ _ ?b _ /\ Par _ _ _ (a_Unbox ?g (a_Box _ ?b1)) _ =>
    match goal with IH : forall c, Par true ?P ?psi ?a c -> exists d, Par true _ _ b d /\ _,
                    H8 : CPar true _ _ _ ?a b1 |- _ =>
      edestruct (IH b1) as [?d [? ?]]; [eapply cpar_leq; [exact H8 | gle] | ];
      eexists; split; [eassumption | eapply P_UnboxBox; [reflexivity | eassumption | gle]] end
  | |- exists _, Par _ _ _ ?a1' _ /\ Par _ _ _ (a_Proj1 ?g (a_SPair ?a3 _ ?b1)) _ =>
    match goal with IH : forall c, Par true ?P ?psi ?a1 c -> exists d, Par true _ _ a1' d /\ _,
                    H8 : CPar true _ _ _ ?a1 a3 |- _ =>
      edestruct (IH a3) as [?d [? ?]]; [eapply cpar_leq; [exact H8 | gle] | ];
      eexists; split; [eassumption | eapply P_Proj1Beta; [reflexivity | eassumption | eassumption | gle]] end
  | |- exists _, Par _ _ _ ?a2' _ /\ Par _ _ _ (a_Proj2 ?g (a_SPair ?a3 _ ?b1)) _ =>
      eexists; split; [eassumption | eapply P_Proj2Beta; [reflexivity | eassumption | eassumption]]
  end.

Lemma par_diamond_mut :
  (forall P psi a b, Par true P psi a b -> forall c, Par true P psi a c ->
     exists d, Par true P psi b d /\ Par true P psi c d) /\
  (forall P psi psi0 a b, CPar true P psi psi0 a b -> forall c, CPar true P psi psi0 a c ->
     exists d, CPar true P psi psi0 b d /\ CPar true P psi psi0 c d).
Proof.
  apply (Par_CPar_mut true); intros;
  match goal with H : Par true _ _ _ ?c |- exists _, _ /\ Par _ _ _ ?c _ => inversion H; subst
                | H : CPar true _ _ _ _ ?c |- exists _, _ /\ CPar _ _ _ _ ?c _ => inversion H; subst end.
  all: try discriminate.
  all: dia_ihs.
  all: try solve [eexists; split; econstructor; eauto 3 with ih nocore].
  all: try solve [eexists; split; eassumption].
  all: inv_pt.
  all: try solve [eexists; split; econstructor; eauto 3 with ih nocore].
  all: try solve [s_appabs_both | s_app_appabs | s_appabs_app].
  all: try solve [s_binder_cong].
  all: try solve [s_simple_beta].
  all: try solve [s_box_beta | s_pair_beta].
  all: dia_ihs.
  all: try solve [s_beta_first].
  all: exfalso; match goal with n : ~ _ |- _ => apply n; assumption end.
Qed.

(* ---------------- Conf2 ---------------- *)
Import Order.Theory.

Lemma par_diamond : forall P psi a b c, Par true P psi a b -> Par true P psi a c ->
  exists d, Par true P psi b d /\ Par true P psi c d.
Proof. intros. eapply par_diamond_mut; eauto. Qed.

Inductive Pars (P : econtext) (psi : grade) : tm -> tm -> Prop :=
| Ps_refl : forall a, Grade P psi a -> Pars P psi a a
| Ps_step : forall a b c, Par true P psi a b -> Pars P psi b c -> Pars P psi a c.

Lemma pars_grade1 : forall P psi a b, Pars P psi a b -> Grade P psi a.
Proof. induction 1; eauto using par_grade1. Qed.
Lemma pars_grade2 : forall P psi a b, Pars P psi a b -> Grade P psi b.
Proof. induction 1; eauto. Qed.

Lemma pars_one : forall P psi a b, Par true P psi a b -> Pars P psi a b.
Proof. intros. eapply Ps_step; eauto. apply Ps_refl. eapply par_grade2; eauto. Qed.

Lemma pars_trans : forall P psi a b c, Pars P psi a b -> Pars P psi b c -> Pars P psi a c.
Proof. induction 1; intros; eauto using Ps_step. Qed.

Lemma pars_snoc : forall P psi a b c, Pars P psi a b -> Par true P psi b c -> Pars P psi a c.
Proof. intros. eapply pars_trans; eauto using pars_one. Qed.

Lemma par_strip : forall P psi a b c, Par true P psi a b -> Pars P psi a c ->
  exists d, Pars P psi b d /\ Par true P psi c d.
Proof.
  intros P psi a b c H H0. revert b H. induction H0; intros.
  - exists b. split; auto. apply Ps_refl. eapply par_grade2; eauto.
  - destruct (par_diamond _ _ _ _ _ H1 H) as [e [He1 He2]].
    destruct (IHPars _ He2) as [d [Hd1 Hd2]].
    exists d. split; eauto using Ps_step.
Qed.

Lemma pars_confluence : forall P psi a b c, Pars P psi a b -> Pars P psi a c ->
  exists d, Pars P psi b d /\ Pars P psi c d.
Proof.
  intros P psi a b c H. revert c. induction H; intros.
  - exists c. split; auto. apply Ps_refl. eapply pars_grade2; eauto.
  - destruct (par_strip _ _ _ _ _ H H1) as [e [He1 He2]].
    destruct (IHPars _ He1) as [d [Hd1 Hd2]].
    exists d. split; eauto using Ps_step.
Qed.

Definition Joinable P psi a b := exists c, Pars P psi a c /\ Pars P psi b c.

Definition CJ P psi psi0 a b :=
  (psi0 <= psi /\ Joinable P psi a b) \/ (~ psi0 <= psi /\ lc_tm a /\ lc_tm b /\ uniq P).

Lemma join_refl : forall P psi a, Grade P psi a -> Joinable P psi a a.
Proof. intros. exists a. split; apply Ps_refl; auto. Qed.

Lemma join_sym : forall P psi a b, Joinable P psi a b -> Joinable P psi b a.
Proof. intros. destruct H as [c [? ?]]. exists c. auto. Qed.

Lemma join_trans : forall P psi a b c, Joinable P psi a b -> Joinable P psi b c -> Joinable P psi a c.
Proof.
  intros. destruct H as [d1 [? ?]]. destruct H0 as [d2 [? ?]].
  destruct (pars_confluence _ _ _ _ _ H1 H0) as [e [? ?]].
  exists e. split; eapply pars_trans; eauto.
Qed.

Lemma pars_map : forall P psi P' psi' (f : tm -> tm),
  (forall x y, Par true P psi x y -> Par true P' psi' (f x) (f y)) ->
  forall a b, Pars P psi a b -> Pars P' psi' (f a) (f b).
Proof.
  intros P psi P' psi' f Hf. induction 1.
  - apply Ps_refl. eapply par_grade1. apply Hf. apply grade_par; auto.
  - eapply Ps_step; eauto.
Qed.

Lemma join_grade1 : forall P psi a b, Joinable P psi a b -> Grade P psi a.
Proof. intros. destruct H as [c [? ?]]. eapply pars_grade1; eauto. Qed.
Lemma join_grade2 : forall P psi a b, Joinable P psi a b -> Grade P psi b.
Proof. intros. destruct H as [c [? ?]]. eapply pars_grade1; eauto. Qed.

(* ---------------------------------------------------------------- *)
(* closing helpers                                                    *)

Lemma close_open_rec : forall t k y, deg (S k) t -> y `notin` fv_tm t ->
  close_rec k y (open_tm_wrt_tm_rec k (a_Var_f y) t) = t.
Proof.
  tm_ind t; f_equal; intuition eauto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
    + subst. case_eq_dec; congruence.
    + lia.
  - case_eq_dec; subst; auto. fsetdec.
Qed.

Lemma close_open : forall t y, deg 1 t -> y `notin` fv_tm t ->
  close_tm y (open t (a_Var_f y)) = t.
Proof. intros. apply close_open_rec; auto. Qed.

Lemma lift_binder : forall bt y g P psi x1 x2,
  Par bt (y ~ g ++ P) psi x1 x2 ->
  forall z, z `notin` dom P ->
  Par bt (z ~ g ++ P) psi (open (close_tm y x1) (a_Var_f z)) (open (close_tm y x2) (a_Var_f z)).
Proof.
  intros. rewrite <- !subst_var_close; eauto using par_lc1, par_lc2.
  apply par_rename; auto.
Qed.

Lemma deg_body_abs : forall g A b, lc_tm (a_Abs g A b) -> deg 1 b.
Proof. intros. apply lc_deg in H. simpl in H. tauto. Qed.
Lemma deg_body_pi : forall g A b, lc_tm (a_Pi g A b) -> deg 1 b.
Proof. intros. apply lc_deg in H. simpl in H. tauto. Qed.
Lemma deg_body_sig : forall g A b, lc_tm (a_SSigma g A b) -> deg 1 b.
Proof. intros. apply lc_deg in H. simpl in H. tauto. Qed.

(* ---------------------------------------------------------------- *)
(* inversion of multi-step reduction from head forms                  *)

Lemma pars_binder_compose : forall L1 L2 P g psi b0 b1 b2,
  (forall x, x `notin` L1 -> Par true (x ~ g ++ P) psi (open b0 (a_Var_f x)) (open b1 (a_Var_f x))) ->
  (forall x, x `notin` L2 -> Pars (x ~ g ++ P) psi (open b1 (a_Var_f x)) (open b2 (a_Var_f x))) ->
  forall x, x `notin` L1 \u L2 -> Pars (x ~ g ++ P) psi (open b0 (a_Var_f x)) (open b2 (a_Var_f x)).
Proof. intros. eapply Ps_step; eauto. Qed.

Lemma pars_abs_inv : forall P psi g A b c, Pars P psi (a_Abs g A b) c ->
  exists A' b' L, c = a_Abs g A' b' /\ lc_tm A' /\
    forall x, x `notin` L -> Pars (x ~ g ++ P) psi (open b (a_Var_f x)) (open b' (a_Var_f x)).
Proof.
  intros. remember (a_Abs g A b) as t. revert A b Heqt. induction H; intros; subst.
  - inversion H; subst; try discriminate. exists A, b, L. repeat split; auto.
    intros. apply Ps_refl; auto.
  - inversion H; subst; try discriminate.
    destruct (IHPars _ _ eq_refl) as [A' [b' [L' [? [? ?]]]]]. subst.
    exists A', b', (L \u L'). repeat split; auto.
    all: try (eapply pars_binder_compose; eauto).
Qed.

Lemma pars_pi_inv : forall P psi g A B c, Pars P psi (a_Pi g A B) c ->
  exists A' B' L, c = a_Pi g A' B' /\ Pars P psi A A' /\
    forall x, x `notin` L -> Pars (x ~ g ++ P) psi (open B (a_Var_f x)) (open B' (a_Var_f x)).
Proof.
  intros. remember (a_Pi g A B) as t. revert A B Heqt. induction H; intros; subst.
  - inversion H; subst; try discriminate. exists A, B, L. repeat split; auto using Ps_refl.
  - inversion H; subst; try discriminate.
    destruct (IHPars _ _ eq_refl) as [A' [B' [L' [? [? ?]]]]]. subst.
    exists A', B', (L \u L'). repeat split; eauto using Ps_step.
    all: try (eapply pars_binder_compose; eauto).
Qed.

Lemma pars_sig_inv : forall P psi g A B c, Pars P psi (a_SSigma g A B) c ->
  exists A' B' L, c = a_SSigma g A' B' /\ Pars P psi A A' /\
    forall x, x `notin` L -> Pars (x ~ g ++ P) psi (open B (a_Var_f x)) (open B' (a_Var_f x)).
Proof.
  intros. remember (a_SSigma g A B) as t. revert A B Heqt. induction H; intros; subst.
  - inversion H; subst; try discriminate. exists A, B, L. repeat split; auto using Ps_refl.
  - inversion H; subst; try discriminate.
    destruct (IHPars _ _ eq_refl) as [A' [B' [L' [? [? ?]]]]]. subst.
    exists A', B', (L \u L'). repeat split; eauto using Ps_step.
    all: try (eapply pars_binder_compose; eauto).
Qed.

Lemma pars_t_inv : forall P psi g A c, Pars P psi (a_T g A) c ->
  exists A', c = a_T g A' /\ Pars P psi A A'.
Proof.
  intros. remember (a_T g A) as t. revert A Heqt. induction H; intros; subst.
  - inversion H; subst; try discriminate. eauto using Ps_refl.
  - inversion H; subst; try discriminate.
    destruct (IHPars _ eq_refl) as [A' [? ?]]. subst. eauto using Ps_step.
Qed.

Lemma pars_ceq_inv : forall P psi g a b g1 A c, Pars P psi (a_CEq g a b g1 A) c ->
  exists a' b' A', c = a_CEq g a' b' g1 A' /\ Pars P psi a a' /\ Pars P psi b b' /\ g <= psi.
Proof.
  intros. remember (a_CEq g a b g1 A) as t. revert a b A Heqt. induction H; intros; subst.
  - inversion H; subst; try discriminate. exists a0, b, A. repeat split; auto using Ps_refl.
  - inversion H; subst; try discriminate.
    destruct (IHPars _ _ _ eq_refl) as [a' [b' [A' [? [? [? ?]]]]]]. subst.
    exists a', b', A'. repeat split; eauto using Ps_step.
Qed.

Lemma pars_box_inv : forall P psi g a c, Pars P psi (a_Box g a) c ->
  exists a', c = a_Box g a' /\ (g <= psi -> Pars P psi a a').
Proof.
  intros. remember (a_Box g a) as t. revert a Heqt. induction H; intros; subst.
  - inversion H; subst; try discriminate. exists a0. split; auto. intros.
    apply Ps_refl. eapply cpar_leq; eauto.
  - inversion H; subst; try discriminate.
    destruct (IHPars _ eq_refl) as [a' [? ?]]. subst. exists a'. split; auto.
    intros. eapply Ps_step; eauto. eapply cpar_leq; eauto.
Qed.

Lemma pars_spair_inv : forall P psi g a1 a2 c, Pars P psi (a_SPair a1 g a2) c ->
  exists a1' a2', c = a_SPair a1' g a2' /\ (g <= psi -> Pars P psi a1 a1') /\ Pars P psi a2 a2' /\
     CPar true P psi g a1' a1'.
Proof.
  intros. remember (a_SPair a1 g a2) as t. revert a1 a2 Heqt. induction H; intros; subst.
  - inversion H; subst; try discriminate. exists a1, a2. repeat split; auto using Ps_refl.
    + intros. apply Ps_refl. eapply cpar_leq; eauto.
    + apply cgrade_cpar; auto.
  - inversion H; subst; try discriminate.
    destruct (IHPars _ _ eq_refl) as [a1' [a2' [? [? [? ?]]]]]. subst. exists a1', a2'.
    repeat split; eauto using Ps_step.
    intros. eapply Ps_step; eauto. eapply cpar_leq; eauto.
Qed.

Ltac pars_const_inv :=
  intros; match goal with H : Pars _ _ ?s _ |- _ =>
    remember s as t eqn:Heqt; induction H; subst; auto;
    match goal with H' : Par true _ _ _ _ |- _ => inversion H'; subst; try discriminate end; auto end.

Lemma pars_refl_inv : forall P psi c, Pars P psi a_Refl c -> c = a_Refl.
Proof. pars_const_inv. Qed.
Lemma pars_true_inv : forall P psi c, Pars P psi a_True c -> c = a_True.
Proof. pars_const_inv. Qed.
Lemma pars_false_inv : forall P psi c, Pars P psi a_False c -> c = a_False.
Proof. pars_const_inv. Qed.
Lemma pars_bool_inv : forall P psi c, Pars P psi a_Bool c -> c = a_Bool.
Proof. pars_const_inv. Qed.
Lemma pars_tyunit_inv : forall P psi c, Pars P psi a_TyUnit c -> c = a_TyUnit.
Proof. pars_const_inv. Qed.
Lemma pars_tmunit_inv : forall P psi c, Pars P psi a_TmUnit c -> c = a_TmUnit.
Proof. pars_const_inv. Qed.
Lemma pars_type_inv : forall P psi s c, Pars P psi (a_Type s) c -> c = a_Type s.
Proof. pars_const_inv. Qed.

(* ---------------- Conf3 ---------------- *)
Import Order.Theory.

Definition CPars P psi g a b :=
  (g <= psi /\ Pars P psi a b) \/ (~ g <= psi /\ lc_tm a /\ lc_tm b /\ uniq P).

Lemma cpars_cgrade1 : forall P psi g a b, CPars P psi g a b -> CGrade P psi g a.
Proof.
  intros. destruct H as [[? ?]|[? [? [? ?]]]].
  - apply CP_Leq; auto. eapply pars_grade1; eauto.
  - apply CP_NLeq; auto.
Qed.
Lemma cpars_cgrade2 : forall P psi g a b, CPars P psi g a b -> CGrade P psi g b.
Proof.
  intros. destruct H as [[? ?]|[? [? [? ?]]]].
  - apply CP_Leq; auto. eapply pars_grade2; eauto.
  - apply CP_NLeq; auto.
Qed.

Lemma cj_exists : forall P psi g a b, CJ P psi g a b ->
  exists c, CPars P psi g a c /\ CPars P psi g b c.
Proof.
  intros. destruct H as [[? [c [? ?]]]|[? [? [? ?]]]].
  - exists c. split; left; auto.
  - exists a. split; right; auto.
Qed.
Arguments cj_exists {P psi g a b}.

Lemma cpars_map : forall P psi g P' psi' (f : tm -> tm),
  (forall x y, CPar true P psi g x y -> Par true P' psi' (f x) (f y)) ->
  forall a b, CPars P psi g a b -> Pars P' psi' (f a) (f b).
Proof.
  intros. destruct H0 as [[? ?]|[? [? [? ?]]]].
  - eapply pars_map; [| eassumption]. intros. apply H. apply CP_Leq; auto.
  - apply pars_one. apply H. apply CP_NLeq; auto.
Qed.

Ltac gr := first [ apply grade_par; first [ eapply pars_grade1; eassumption | eapply pars_grade2; eassumption | assumption ]
                 | apply cgrade_cpar; first [ eapply cpars_cgrade1; eassumption | eapply cpars_cgrade2; eassumption | assumption ] ].

Ltac pmap f tac := eapply (pars_map _ _ _ _ f); [ | eassumption]; intros; tac.
Ltac cmap f tac := eapply (cpars_map _ _ _ _ _ f); [ | eassumption]; intros; tac.

(* ---------------------------------------------------------------- *)
(* congruences                                                        *)

Lemma join_app : forall P psi g b0 b1 a0 a1,
  Joinable P psi b0 b1 -> CJ P psi g a0 a1 ->
  Joinable P psi (a_App b0 g a0) (a_App b1 g a1).
Proof.
  intros. destruct H as [c [Hb0 Hb1]]. destruct (cj_exists H0) as [ca [Ha0 Ha1]].
  exists (a_App c g ca). split; eapply pars_trans.
  - pmap (fun x => a_App x g a0) ltac:(apply P_App; [eassumption | gr]).
  - cmap (fun x => a_App c g x) ltac:(apply P_App; [gr | eassumption]).
  - pmap (fun x => a_App x g a1) ltac:(apply P_App; [eassumption | gr]).
  - cmap (fun x => a_App c g x) ltac:(apply P_App; [gr | eassumption]).
Qed.

Lemma join_transp : forall P psi a0 a1 b0 b1,
  Joinable P psi a0 a1 -> Joinable P psi b0 b1 ->
  Joinable P psi (a_Transp a0 b0) (a_Transp a1 b1).
Proof.
  intros. destruct H as [c [Ha0 Ha1]]. destruct H0 as [d [Hb0 Hb1]].
  exists (a_Transp c d). split; eapply pars_trans.
  - pmap (fun x => a_Transp x b0) ltac:(apply P_Transp; [eassumption | gr]).
  - pmap (fun x => a_Transp c x) ltac:(apply P_Transp; [gr | eassumption]).
  - pmap (fun x => a_Transp x b1) ltac:(apply P_Transp; [eassumption | gr]).
  - pmap (fun x => a_Transp c x) ltac:(apply P_Transp; [gr | eassumption]).
Qed.

Lemma join_ceq : forall P psi g a0 a1 b0 b1 g1 A0 A1,
  lc_tm A0 -> lc_tm A1 -> g <= psi ->
  Joinable P psi a0 a1 -> Joinable P psi b0 b1 ->
  Joinable P psi (a_CEq g a0 b0 g1 A0) (a_CEq g a1 b1 g1 A1).
Proof.
  intros. destruct H2 as [c [Ha0 Ha1]]. destruct H3 as [d [Hb0 Hb1]].
  exists (a_CEq g c d g1 A0). split.
  - eapply pars_trans.
    + pmap (fun x => a_CEq g x b0 g1 A0) ltac:(apply P_CEq; [auto | auto | eassumption | gr | auto]).
    + pmap (fun x => a_CEq g c x g1 A0) ltac:(apply P_CEq; [auto | auto | gr | eassumption | auto]).
  - eapply pars_snoc. eapply pars_trans.
    + pmap (fun x => a_CEq g x b1 g1 A1) ltac:(apply P_CEq; [auto | auto | eassumption | gr | auto]).
    + pmap (fun x => a_CEq g c x g1 A1) ltac:(apply P_CEq; [auto | auto | gr | eassumption | auto]).
    + apply P_CEq; [auto | auto | gr | gr | auto].
Qed.

Lemma join_t : forall P psi g A B, Joinable P psi A B -> Joinable P psi (a_T g A) (a_T g B).
Proof.
  intros. destruct H as [c [? ?]]. exists (a_T g c).
  split; pmap (fun x => a_T g x) ltac:(apply P_T; eassumption).
Qed.

Lemma join_box : forall P psi g a b, CJ P psi g a b -> Joinable P psi (a_Box g a) (a_Box g b).
Proof.
  intros. destruct (cj_exists H) as [c [? ?]]. exists (a_Box g c).
  split; cmap (fun x => a_Box g x) ltac:(apply P_Box; eassumption).
Qed.

Lemma join_unbox : forall P psi g a b, g <= psi -> Joinable P psi a b ->
  Joinable P psi (a_Unbox g a) (a_Unbox g b).
Proof.
  intros. destruct H0 as [c [? ?]]. exists (a_Unbox g c).
  split; pmap (fun x => a_Unbox g x) ltac:(apply P_Unbox; eassumption).
Qed.

Lemma join_proj1 : forall P psi g a b, g <= psi -> Joinable P psi a b ->
  Joinable P psi (a_Proj1 g a) (a_Proj1 g b).
Proof.
  intros. destruct H0 as [c [? ?]]. exists (a_Proj1 g c).
  split; pmap (fun x => a_Proj1 g x) ltac:(apply P_Proj1; eassumption).
Qed.

Lemma join_proj2 : forall P psi g a b, Joinable P psi a b ->
  Joinable P psi (a_Proj2 g a) (a_Proj2 g b).
Proof.
  intros. destruct H as [c [? ?]]. exists (a_Proj2 g c).
  split; pmap (fun x => a_Proj2 g x) ltac:(apply P_Proj2; eassumption).
Qed.

Lemma join_spair : forall P psi g a0 a1 b0 b1,
  CJ P psi g a0 a1 -> Joinable P psi b0 b1 ->
  Joinable P psi (a_SPair a0 g b0) (a_SPair a1 g b1).
Proof.
  intros. destruct (cj_exists H) as [c [Ha0 Ha1]]. destruct H0 as [d [Hb0 Hb1]].
  exists (a_SPair c g d). split; eapply pars_trans.
  - cmap (fun x => a_SPair x g b0) ltac:(apply P_SPair; [eassumption | gr]).
  - pmap (fun x => a_SPair c g x) ltac:(apply P_SPair; [gr | eassumption]).
  - cmap (fun x => a_SPair x g b1) ltac:(apply P_SPair; [eassumption | gr]).
  - pmap (fun x => a_SPair c g x) ltac:(apply P_SPair; [gr | eassumption]).
Qed.

Lemma join_if : forall P psi a0 a1 b0 b1 c0 c1,
  Joinable P psi a0 a1 -> Joinable P psi b0 b1 -> Joinable P psi c0 c1 ->
  Joinable P psi (a_If a0 b0 c0) (a_If a1 b1 c1).
Proof.
  intros. destruct H as [a [Ha0 Ha1]]. destruct H0 as [b [Hb0 Hb1]]. destruct H1 as [c [Hc0 Hc1]].
  exists (a_If a b c). split; eapply pars_trans; [| eapply pars_trans | | eapply pars_trans].
  - pmap (fun x => a_If x b0 c0) ltac:(apply P_If; [eassumption | gr | gr]).
  - pmap (fun x => a_If a x c0) ltac:(apply P_If; [gr | eassumption | gr]).
  - pmap (fun x => a_If a b x) ltac:(apply P_If; [gr | gr | eassumption]).
  - pmap (fun x => a_If x b1 c1) ltac:(apply P_If; [eassumption | gr | gr]).
  - pmap (fun x => a_If a x c1) ltac:(apply P_If; [gr | eassumption | gr]).
  - pmap (fun x => a_If a b x) ltac:(apply P_If; [gr | gr | eassumption]).
Qed.

(* binders *)

Lemma join_binder_pick : forall L P psi g b0 b1,
  (forall x, x `notin` L -> Joinable (x ~ g ++ P) psi (open b0 (a_Var_f x)) (open b1 (a_Var_f x))) ->
  exists y c, y `notin` L \u fv_tm b0 \u fv_tm b1 \u dom P /\
    Pars (y ~ g ++ P) psi (open b0 (a_Var_f y)) c /\ Pars (y ~ g ++ P) psi (open b1 (a_Var_f y)) c.
Proof.
  intros. pick fresh y for (L \u fv_tm b0 \u fv_tm b1 \u dom P).
  destruct (H y ltac:(fsetdec)) as [c [? ?]]. exists y, c. repeat split; auto.
Qed.

Lemma par_abs_lift : forall y g P psi A A' x1 x2, lc_tm A -> lc_tm A' ->
  Par true (y ~ g ++ P) psi x1 x2 ->
  Par true P psi (a_Abs g A (close_tm y x1)) (a_Abs g A' (close_tm y x2)).
Proof.
  intros. apply P_Abs with (L := dom P); auto. intros. eapply lift_binder; eauto.
Qed.

Lemma par_pi_lift : forall y g P psi A A' x1 x2, Par true P psi A A' ->
  Par true (y ~ g ++ P) psi x1 x2 ->
  Par true P psi (a_Pi g A (close_tm y x1)) (a_Pi g A' (close_tm y x2)).
Proof.
  intros. apply P_Pi with (L := dom P); auto. intros. eapply lift_binder; eauto.
Qed.

Lemma par_sig_lift : forall y g P psi A A' x1 x2, Par true P psi A A' ->
  Par true (y ~ g ++ P) psi x1 x2 ->
  Par true P psi (a_SSigma g A (close_tm y x1)) (a_SSigma g A' (close_tm y x2)).
Proof.
  intros. apply P_SSigma with (L := dom P); auto. intros. eapply lift_binder; eauto.
Qed.

Lemma join_abs : forall L P psi g A0 A1 b0 b1, lc_tm A0 -> lc_tm A1 ->
  (forall x, x `notin` L -> Joinable (x ~ g ++ P) psi (open b0 (a_Var_f x)) (open b1 (a_Var_f x))) ->
  Joinable P psi (a_Abs g A0 b0) (a_Abs g A1 b1).
Proof.
  intros. destruct (join_binder_pick _ _ _ _ _ _ H1) as [y [c [Hy [H2 H3]]]].
  assert (D0 : deg 1 b0).
  { apply deg_open_rec_inv with (u := a_Var_f y). apply lc_deg. eapply pars_grade1 in H2. eauto using par_lc1. }
  assert (D1 : deg 1 b1).
  { apply deg_open_rec_inv with (u := a_Var_f y). apply lc_deg. eapply pars_grade1 in H3. eauto using par_lc1. }
  exists (a_Abs g A0 (close_tm y c)). split.
  - rewrite <- (close_open b0 y); auto.
    pmap (fun x => a_Abs g A0 (close_tm y x)) ltac:(apply par_abs_lift; auto).
  - eapply pars_snoc.
    + rewrite <- (close_open b1 y); auto.
      pmap (fun x => a_Abs g A1 (close_tm y x)) ltac:(apply par_abs_lift; auto).
    + apply par_abs_lift; auto. gr.
Qed.

Lemma join_pi : forall L P psi g A0 A1 b0 b1, Joinable P psi A0 A1 ->
  (forall x, x `notin` L -> Joinable (x ~ g ++ P) psi (open b0 (a_Var_f x)) (open b1 (a_Var_f x))) ->
  Joinable P psi (a_Pi g A0 b0) (a_Pi g A1 b1).
Proof.
  intros. destruct H as [cA [HA0 HA1]].
  destruct (join_binder_pick _ _ _ _ _ _ H0) as [y [c [Hy [H2 H3]]]].
  assert (D0 : deg 1 b0).
  { apply deg_open_rec_inv with (u := a_Var_f y). apply lc_deg. eapply pars_grade1 in H2. eauto using par_lc1. }
  assert (D1 : deg 1 b1).
  { apply deg_open_rec_inv with (u := a_Var_f y). apply lc_deg. eapply pars_grade1 in H3. eauto using par_lc1. }
  exists (a_Pi g cA (close_tm y c)). split.
  - rewrite <- (close_open b0 y); auto. eapply pars_trans.
    + pmap (fun x => a_Pi g x (close_tm y (open b0 (a_Var_f y)))) ltac:(apply par_pi_lift; auto; gr).
    + pmap (fun x => a_Pi g cA (close_tm y x)) ltac:(apply par_pi_lift; auto; gr).
  - rewrite <- (close_open b1 y); auto. eapply pars_trans.
    + pmap (fun x => a_Pi g x (close_tm y (open b1 (a_Var_f y)))) ltac:(apply par_pi_lift; auto; gr).
    + pmap (fun x => a_Pi g cA (close_tm y x)) ltac:(apply par_pi_lift; auto; gr).
Qed.

Lemma join_sig : forall L P psi g A0 A1 b0 b1, Joinable P psi A0 A1 ->
  (forall x, x `notin` L -> Joinable (x ~ g ++ P) psi (open b0 (a_Var_f x)) (open b1 (a_Var_f x))) ->
  Joinable P psi (a_SSigma g A0 b0) (a_SSigma g A1 b1).
Proof.
  intros. destruct H as [cA [HA0 HA1]].
  destruct (join_binder_pick _ _ _ _ _ _ H0) as [y [c [Hy [H2 H3]]]].
  assert (D0 : deg 1 b0).
  { apply deg_open_rec_inv with (u := a_Var_f y). apply lc_deg. eapply pars_grade1 in H2. eauto using par_lc1. }
  assert (D1 : deg 1 b1).
  { apply deg_open_rec_inv with (u := a_Var_f y). apply lc_deg. eapply pars_grade1 in H3. eauto using par_lc1. }
  exists (a_SSigma g cA (close_tm y c)). split.
  - rewrite <- (close_open b0 y); auto. eapply pars_trans.
    + pmap (fun x => a_SSigma g x (close_tm y (open b0 (a_Var_f y)))) ltac:(apply par_sig_lift; auto; gr).
    + pmap (fun x => a_SSigma g cA (close_tm y x)) ltac:(apply par_sig_lift; auto; gr).
  - rewrite <- (close_open b1 y); auto. eapply pars_trans.
    + pmap (fun x => a_SSigma g x (close_tm y (open b1 (a_Var_f y)))) ltac:(apply par_sig_lift; auto; gr).
    + pmap (fun x => a_SSigma g cA (close_tm y x)) ltac:(apply par_sig_lift; auto; gr).
Qed.

(* ---------------- Conf4 ---------------- *)
Import Order.Theory.

Lemma pars_subst_var : forall x g P psi t1 t2 u,
  Pars (x ~ g ++ P) psi t1 t2 -> CPar true P psi g u u ->
  Pars P psi (subst_tm u x t1) (subst_tm u x t2).
Proof.
  intros. pmap (fun t => subst_tm u x t) ltac:(rewrite_env (nil ++ P); eapply par_subst; simpl_env; eauto).
Qed.

Lemma pars_open_body : forall L g P psi b b' u,
  (forall x, x `notin` L -> Pars (x ~ g ++ P) psi (open b (a_Var_f x)) (open b' (a_Var_f x))) ->
  CGrade P psi g u -> Pars P psi (open b u) (open b' u).
Proof.
  intros. pick fresh x for (L \u fv_tm b \u fv_tm b').
  rewrite (@subst_intro b u x); auto. rewrite (@subst_intro b' u x); auto.
  eapply pars_subst_var; eauto. apply cgrade_cpar; auto.
Qed.

Lemma pars_open_arg : forall L g P psi b u v,
  (forall x, x `notin` L -> Grade (x ~ g ++ P) psi (open b (a_Var_f x))) ->
  CPars P psi g u v -> Pars P psi (open b u) (open b v).
Proof.
  intros. cmap (fun t => open b t) ltac:(eapply par_open; [intros; apply grade_par; eauto | eassumption]).
Qed.

Lemma join_appabs : forall P psi g a A a0 b0 b1,
  Joinable P psi a (a_Abs g A a0) -> CJ P psi g b0 b1 ->
  Joinable P psi (a_App a g b0) (open a0 b1).
Proof.
  intros. destruct H as [c [Ha Hab]].
  destruct (pars_abs_inv _ _ _ _ _ _ Hab) as [A' [cb [L [? [? Hb]]]]]. subst.
  destruct (cj_exists H0) as [e [He0 He1]].
  assert (Gb : forall x, x `notin` L -> Grade (x ~ g ++ P) psi (open cb (a_Var_f x))).
  { intros. eapply pars_grade2; eauto. }
  exists (open cb e). split.
  - eapply pars_snoc. eapply pars_trans.
    + pmap (fun x => a_App x g b0) ltac:(apply P_App; [eassumption | gr]).
    + cmap (fun x => a_App (a_Abs g A' cb) g x) ltac:(apply P_App; [gr | eassumption]).
    + eapply P_AppAbs with (L := L); auto.
      * intros. apply grade_par; auto.
      * gr.
  - eapply pars_trans.
    + eapply pars_open_body; eauto. eapply cpars_cgrade1; eauto.
    + eapply pars_open_arg; eauto.
Qed.

Lemma join_transprefl : forall P psi a0 b0 b1,
  Joinable P psi a0 a_Refl -> Joinable P psi b0 b1 ->
  Joinable P psi (a_Transp a0 b0) b1.
Proof.
  intros. destruct H as [c [Ha Hr]]. apply pars_refl_inv in Hr. subst.
  destruct H0 as [d [Hb0 Hb1]].
  exists d. split; auto.
  eapply pars_snoc. eapply pars_trans.
  - pmap (fun x => a_Transp x b0) ltac:(apply P_Transp; [eassumption | gr]).
  - pmap (fun x => a_Transp a_Refl x) ltac:(apply P_Transp; [gr | eassumption]).
  - apply P_TranspRefl; auto. gr.
Qed.

Lemma join_unboxbox : forall P psi g a b,
  Joinable P psi a (a_Box g b) -> g <= psi -> Joinable P psi (a_Unbox g a) b.
Proof.
  intros. destruct H as [c [Ha Hb]].
  destruct (pars_box_inv _ _ _ _ _ Hb) as [c' [? Hc]]. subst. specialize (Hc H0).
  exists c'. split; auto.
  eapply pars_snoc.
  - pmap (fun x => a_Unbox g x) ltac:(apply P_Unbox; [eassumption | auto]).
  - apply P_UnboxBox; auto. gr.
Qed.

Lemma join_proj1beta : forall P psi g b a1 a2,
  Joinable P psi b (a_SPair a1 g a2) -> g <= psi -> Joinable P psi (a_Proj1 g b) a1.
Proof.
  intros. destruct H as [c [Ha Hb]].
  destruct (pars_spair_inv _ _ _ _ _ _ Hb) as [c1 [c2 [? [Hc1 [Hc2 Hc3]]]]]. subst. specialize (Hc1 H0).
  exists c1. split; auto.
  eapply pars_snoc.
  - pmap (fun x => a_Proj1 g x) ltac:(apply P_Proj1; [eassumption | auto]).
  - eapply P_Proj1Beta; auto; gr.
Qed.

Lemma join_proj2beta : forall P psi g b a1 a2,
  Joinable P psi b (a_SPair a1 g a2) -> Joinable P psi (a_Proj2 g b) a2.
Proof.
  intros. destruct H as [c [Ha Hb]].
  destruct (pars_spair_inv _ _ _ _ _ _ Hb) as [c1 [c2 [? [Hc1 [Hc2 Hc3]]]]]. subst.
  exists c2. split; auto.
  eapply pars_snoc.
  - pmap (fun x => a_Proj2 g x) ltac:(apply P_Proj2; eassumption).
  - eapply P_Proj2Beta; eauto. gr.
Qed.

Lemma join_iftrue : forall P psi a0 b0 b1 b2 b3,
  Joinable P psi a0 a_True -> Joinable P psi b0 b2 -> Joinable P psi b1 b3 ->
  Joinable P psi (a_If a0 b0 b1) b2.
Proof.
  intros. destruct H as [c [Ha Ht]]. apply pars_true_inv in Ht. subst.
  destruct H0 as [d [Hb0 Hb2]]. destruct H1 as [e [Hb1 Hb3]].
  exists d. split; auto.
  eapply pars_snoc. eapply pars_trans.
  - pmap (fun x => a_If x b0 b1) ltac:(apply P_If; [eassumption | gr | gr]).
  - pmap (fun x => a_If a_True x b1) ltac:(apply P_If; [gr | eassumption | gr]).
  - eapply P_IfTrue; auto; gr.
Qed.

Lemma join_iffalse : forall P psi a0 b0 b1 b2 b3,
  Joinable P psi a0 a_False -> Joinable P psi b0 b2 -> Joinable P psi b1 b3 ->
  Joinable P psi (a_If a0 b0 b1) b3.
Proof.
  intros. destruct H as [c [Ha Ht]]. apply pars_false_inv in Ht. subst.
  destruct H0 as [d [Hb0 Hb2]]. destruct H1 as [e [Hb1 Hb3]].
  exists e. split; auto.
  eapply pars_snoc. eapply pars_trans.
  - pmap (fun x => a_If x b0 b1) ltac:(apply P_If; [eassumption | gr | gr]).
  - pmap (fun x => a_If a_False b0 x) ltac:(apply P_If; [gr | gr | eassumption]).
  - eapply P_IfFalse; auto; gr.
Qed.

Scheme GDefEq_mut := Induction for GDefEq Sort Prop
  with CGDefEq_mut := Induction for CGDefEq Sort Prop.
Combined Scheme GDefEq_CGDefEq_mut from GDefEq_mut, CGDefEq_mut.

Lemma gdefeq_join_mut :
  (forall P psi a b, GDefEq P psi a b -> Joinable P psi a b) /\
  (forall P psi g a b, CGDefEq P psi g a b -> CJ P psi g a b).
Proof.
  apply GDefEq_CGDefEq_mut; intros;
  eauto using join_sym, join_trans, join_app, join_abs, join_pi, join_appabs, join_transp,
    join_ceq, join_transprefl, join_t, join_box, join_unbox, join_unboxbox, join_proj1,
    join_proj2, join_proj1beta, join_proj2beta, join_spair, join_sig, join_if,
    join_iftrue, join_iffalse;
  try (apply join_refl; econstructor; eauto; fail).
  - left; auto.
  - right; auto.
Qed.

Lemma gdefeq_join : forall P psi a b, GDefEq P psi a b -> Joinable P psi a b.
Proof. intros. eapply gdefeq_join_mut; eauto. Qed.

(* ---------------------------------------------------------------- *)
(* and back                                                           *)

Lemma gdefeq_refl_l : forall P psi a b, GDefEq P psi a b -> GDefEq P psi a a.
Proof. intros. eapply GE_Trans; eauto using GE_Sym. Qed.

Lemma cgdefeq_refl_l : forall P psi g a b, CGDefEq P psi g a b -> CGDefEq P psi g a a.
Proof. intros. inversion H; subst. apply CGE_Leq; eauto using gdefeq_refl_l. apply CGE_NLeq; auto. Qed.

Lemma par_gdefeq_mut : forall bt,
  (forall P psi a b, Par bt P psi a b -> GDefEq P psi a b) /\
  (forall P psi g a b, CPar bt P psi g a b -> CGDefEq P psi g a b).
Proof.
  intros bt; apply Par_CPar_mut; intros; try solve [econstructor; eauto].
  - eapply GE_AppAbs; eauto. eapply GE_Abs; eauto.
  - eapply GE_TranspRefl; eauto. apply GE_Refl. uniq_tac.
  - eapply GE_UnboxBox; [apply GE_Box; apply CGE_Leq; assumption | assumption].
  - apply GE_Trans with (b0 := a1); [| assumption]. eapply GE_Proj1Beta; auto.
    apply GE_SPair. apply CGE_Leq; auto. eapply gdefeq_refl_l; eauto. eapply gdefeq_refl_l; eauto.
  - apply GE_Trans with (b0 := a2); [| assumption]. eapply GE_Proj2Beta.
    apply GE_SPair. eapply cgdefeq_refl_l; eauto. eapply gdefeq_refl_l; eauto.
  - eapply GE_IfTrue; eauto. apply GE_True. uniq_tac.
  - eapply GE_IfFalse; eauto. apply GE_False. uniq_tac.
Qed.

Lemma par_gdefeq : forall bt P psi a b, Par bt P psi a b -> GDefEq P psi a b.
Proof. intros. eapply par_gdefeq_mut; eauto. Qed.

Lemma grade_gdefeq : forall P psi a, Grade P psi a -> GDefEq P psi a a.
Proof. intros. eapply par_gdefeq; eauto. Qed.

Lemma pars_gdefeq : forall P psi a b, Pars P psi a b -> GDefEq P psi a b.
Proof.
  induction 1; eauto using grade_gdefeq.
  eapply GE_Trans; eauto using par_gdefeq.
Qed.

Lemma join_gdefeq : forall P psi a b, Joinable P psi a b -> GDefEq P psi a b.
Proof.
  intros. destruct H as [c [? ?]]. eapply GE_Trans; eauto using pars_gdefeq, GE_Sym.
Qed.

Lemma gdefeq_grade1 : forall P psi a b, GDefEq P psi a b -> Grade P psi a.
Proof. intros. eapply join_grade1. eapply gdefeq_join; eauto. Qed.
Lemma gdefeq_grade2 : forall P psi a b, GDefEq P psi a b -> Grade P psi b.
Proof. intros. eapply join_grade2. eapply gdefeq_join; eauto. Qed.

(* ---------------- Cons ---------------- *)
Import Order.Theory.

Lemma defeq_sym : forall P a b, DefEq P a b -> DefEq P b a.
Proof. induction 1; eauto using E_One, E_Trans, GE_Sym. Qed.

Inductive DefEqG (P : econtext) (g0 : grade) : tm -> tm -> Prop :=
 | DG_One : forall g a b, g0 <= g -> GDefEq P g a b -> DefEqG P g0 a b
 | DG_Trans : forall a b c, DefEqG P g0 a b -> DefEqG P g0 b c -> DefEqG P g0 a c.

Lemma defeqg_sym : forall P g0 a b, DefEqG P g0 a b -> DefEqG P g0 b a.
Proof. induction 1; eauto using DG_One, DG_Trans, GE_Sym. Qed.

Inductive Head : tm -> Prop :=
 | H_Pi : forall g A B, Head (a_Pi g A B)
 | H_Sig : forall g A B, Head (a_SSigma g A B)
 | H_T : forall g A, Head (a_T g A)
 | H_CEq : forall g a b g1 A, Head (a_CEq g a b g1 A)
 | H_Bool : Head a_Bool
 | H_TyUnit : Head a_TyUnit
 | H_Type : forall s, Head (a_Type s).

Inductive HRel (P : econtext) : tm -> tm -> Prop :=
 | HR_Pi : forall L g A A' B B', DefEq P A A' ->
     (forall x, x `notin` L -> DefEq (x ~ g ++ P) (open B (a_Var_f x)) (open B' (a_Var_f x))) ->
     HRel P (a_Pi g A B) (a_Pi g A' B')
 | HR_Sig : forall L g A A' B B', DefEq P A A' ->
     (forall x, x `notin` L -> DefEq (x ~ g ++ P) (open B (a_Var_f x)) (open B' (a_Var_f x))) ->
     HRel P (a_SSigma g A B) (a_SSigma g A' B')
 | HR_T : forall g A A', DefEq P A A' -> HRel P (a_T g A) (a_T g A')
 | HR_CEq : forall g a a' b b' g1 A A', DefEqG P g a a' -> DefEqG P g b b' ->
     HRel P (a_CEq g a b g1 A) (a_CEq g a' b' g1 A')
 | HR_Bool : HRel P a_Bool a_Bool
 | HR_TyUnit : HRel P a_TyUnit a_TyUnit
 | HR_Type : forall s, HRel P (a_Type s) (a_Type s).

Lemma hrel_sym : forall P a b, HRel P a b -> HRel P b a.
Proof.
  induction 1; econstructor; eauto using defeq_sym, defeqg_sym.
Qed.

Lemma hrel_trans : forall P a b c, HRel P a b -> HRel P b c -> HRel P a c.
Proof.
  intros. inversion H; subst; inversion H0; subst;
  try (econstructor; eauto using E_Trans, DG_Trans; fail).
  - eapply HR_Pi with (L := L \u L0); eauto using E_Trans.
  - eapply HR_Sig with (L := L \u L0); eauto using E_Trans.
Qed.

Lemma hrel_head2 : forall P a b, HRel P a b -> Head b.
Proof. induction 1; constructor. Qed.

Lemma pars_head : forall P psi v w, Pars P psi v w -> Head v -> HRel P v w.
Proof.
  intros. inversion H0; subst.
  - destruct (pars_pi_inv _ _ _ _ _ _ H) as [A' [B' [L [? [? ?]]]]]. subst.
    eapply HR_Pi with (L := L); intros; eapply E_One; eapply pars_gdefeq; eauto.
  - destruct (pars_sig_inv _ _ _ _ _ _ H) as [A' [B' [L [? [? ?]]]]]. subst.
    eapply HR_Sig with (L := L); intros; eapply E_One; eapply pars_gdefeq; eauto.
  - destruct (pars_t_inv _ _ _ _ _ H) as [A' [? ?]]. subst.
    apply HR_T. eapply E_One; eapply pars_gdefeq; eauto.
  - destruct (pars_ceq_inv _ _ _ _ _ _ _ _ H) as [a' [b' [A' [? [? [? ?]]]]]]. subst.
    apply HR_CEq; eapply DG_One; eauto; eapply pars_gdefeq; eauto.
  - apply pars_bool_inv in H; subst; constructor.
  - apply pars_tyunit_inv in H; subst; constructor.
  - apply pars_type_inv in H; subst; constructor.
Qed.

Lemma sim_head : forall P m v' v, Par false P m v' v -> Head v -> HRel P v' v.
Proof.
  intros. inversion H0; subst; inversion H; subst; try discriminate; try constructor.
  - eapply HR_Pi with (L := L); intros; eapply E_One; eapply par_gdefeq; eauto.
  - eapply HR_Sig with (L := L); intros; eapply E_One; eapply par_gdefeq; eauto.
  - eapply E_One; eapply par_gdefeq; eauto.
  - eapply DG_One; eauto. eapply par_gdefeq; eauto.
  - eapply DG_One; eauto. eapply par_gdefeq; eauto.
Qed.

Lemma pars_down : forall P g m t v, Pars P g t v -> Grade P m t -> m <= g -> Pars P m t v.
Proof.
  induction 1; intros.
  - apply Ps_refl; auto.
  - assert (Par true P m a b) by (eapply par_down; eauto).
    eapply Ps_step; eauto. apply IHPars; auto. eapply par_grade2; eauto.
Qed.

Lemma pars_up : forall P m t v, Pars P m t v -> forall psi t', m <= psi ->
  Par false P m t' t -> Grade P psi t' ->
  exists v', Pars P psi t' v' /\ Par false P m v' v.
Proof.
  induction 1; intros.
  - exists t'. split; auto. apply Ps_refl; auto.
  - assert (Par true P m t' b) by (eapply sim_par; eauto).
    destruct (par_up _ _ _ _ _ H4 H1 H3) as [b' [? ?]].
    destruct (IHPars psi b' H1 H6 ltac:(eapply par_grade2; eauto)) as [v' [? ?]].
    exists v'. split; auto. eapply Ps_step; eauto.
Qed.

Definition Inv P t0 t := exists g v, Pars P g t v /\ HRel P t0 v.

Lemma inv_step : forall P psi t t' t0, GDefEq P psi t t' -> Inv P t0 t -> Inv P t0 t'.
Proof.
  intros. destruct H0 as [g [v [Hp Hr]]].
  assert (Gt : Grade P g t) by (eapply pars_grade1; eauto).
  assert (Gt' : Grade P psi t) by (eapply gdefeq_grade1; eauto).
  assert (Gm : Grade P (g `&` psi) t) by (apply grade_meet; auto).
  assert (Hpm : Pars P (g `&` psi) t v) by (eapply pars_down; eauto; apply gmeet_l).
  destruct (pars_up _ _ _ _ Hpm psi t (gmeet_r g psi) Gm Gt') as [v' [Hv' Hs]].
  destruct (gdefeq_join _ _ _ _ H) as [u [Hu1 Hu2]].
  destruct (pars_confluence _ _ _ _ _ Hv' Hu1) as [w [Hw1 Hw2]].
  exists psi, w. split.
  - eapply pars_trans; eauto.
  - eapply hrel_trans; [eassumption|]. eapply hrel_trans.
    + apply hrel_sym. eapply sim_head; eauto. eapply hrel_head2; eauto.
    + eapply pars_head; eauto. eapply hrel_head2. apply hrel_sym. eapply sim_head; eauto.
      eapply hrel_head2; eauto.
Qed.

Lemma inv_defeq : forall P a b t0, DefEq P a b -> Inv P t0 a -> Inv P t0 b.
Proof. induction 1; intros; eauto using inv_step. Qed.

Lemma defeq_grade1 : forall P a b, DefEq P a b -> exists g, Grade P g a.
Proof. induction 1; eauto using gdefeq_grade1. Qed.

Lemma hrel_refl : forall P g t, Head t -> Grade P g t -> HRel P t t.
Proof.
  intros. inversion H; subst; inversion H0; subst; try discriminate; try constructor.
  - eapply HR_Pi with (L := L); intros; eapply E_One; apply grade_gdefeq; eauto.
  - eapply HR_Sig with (L := L); intros; eapply E_One; apply grade_gdefeq; eauto.
  - eapply E_One; apply grade_gdefeq; eauto.
  - eapply DG_One; eauto. apply grade_gdefeq; eauto.
  - eapply DG_One; eauto. apply grade_gdefeq; eauto.
Qed.

Theorem defeq_consistent : forall P a b, DefEq P a b -> Head a -> Head b -> HRel P a b.
Proof.
  intros. destruct (defeq_grade1 _ _ _ H) as [g Hg].
  assert (Inv P a a) by (exists g, a; split; [apply Ps_refl; auto | eapply hrel_refl; eauto]).
  destruct (inv_defeq _ _ _ _ H H2) as [g' [v [Hp Hr]]].
  eapply hrel_trans; eauto. apply hrel_sym. eapply pars_head; eauto.
Qed.

(* ---------------- Typ1 ---------------- *)
Import Order.Theory.

Lemma labels_app : forall (F W : context), labels (F ++ W) = labels F ++ labels W.
Proof. intros. unfold labels. apply map_app. Qed.

Lemma labels_one : forall x (g : grade) (A : tm), labels (x ~ (g, A)) = x ~ g.
Proof. reflexivity. Qed.

Lemma labels_dom : forall (W : context), dom (labels W) [=] dom W.
Proof. intros. unfold labels. apply dom_map. Qed.

Lemma binds_labels : forall x g A (W : context), binds x (g, A) W -> binds x g (labels W).
Proof. intros. unfold labels. apply (binds_map_2 _ _ (fun p : grade * tm => let (u, _) := p in u) x (g, A)). auto. Qed.

Lemma uniq_labels : forall (W : context), uniq W -> uniq (labels W).
Proof. intros. unfold labels. apply uniq_map_2; auto. Qed.

Lemma ctx_uniq : forall W, Ctx W -> uniq W.
Proof. induction 1; try apply uniq_push; auto. Qed.

Lemma typing_ctx : forall W psi a A, Typing W psi a A -> Ctx W.
Proof. induction 1; auto. Qed.

Lemma typing_uniq_labels : forall W psi a A, Typing W psi a A -> uniq (labels W).
Proof. intros. apply uniq_labels. apply ctx_uniq. eapply typing_ctx; eauto. Qed.

Ltac lab := repeat match goal with
  | H : context [labels (_ ++ _)] |- _ => rewrite labels_app in H
  | |- context [labels (_ ++ _)] => rewrite labels_app
  | H : context [labels (_ ~ (_, _))] |- _ => rewrite labels_one in H
  | |- context [labels (_ ~ (_, _))] => rewrite labels_one end.

(* ---------------------------------------------------------------- *)
(* typed terms are well graded at all higher grades                   *)

Lemma typing_grade : forall W psi a A, Typing W psi a A ->
  forall g, psi <= g -> Grade (labels W) g a.
Proof.
  induction 1; intros.
  - apply P_Type. apply uniq_labels; apply ctx_uniq; assumption.
  - eapply P_Var with (psi0 := psi0); [apply uniq_labels; apply ctx_uniq; assumption | eapply gtrans; eauto | eapply binds_labels; eauto].
  - eapply P_Pi with (L := L); auto. intros y Hy. specialize (H1 y Hy g ltac:(assumption)). lab. auto.
  - eapply P_Abs with (L := L).
    + specialize (IHTyping psi1 (grefl _)). apply par_lc1 in IHTyping. inversion IHTyping; auto.
    + specialize (IHTyping psi1 (grefl _)). apply par_lc1 in IHTyping. inversion IHTyping; auto.
    + intros y Hy. specialize (H0 y Hy g ltac:(assumption)). lab. auto.
  - eapply P_App; auto. destruct (gdec psi0 g).
    + apply CP_Leq; auto.
    + apply CP_NLeq; auto. eapply par_lc1. apply IHTyping2. apply grefl.
      eapply par_lc1. apply IHTyping2. apply grefl.
      eapply typing_uniq_labels; eauto.
  - auto.
  - apply P_Refl. eapply par_uniq. apply (IHTyping psi2 (grefl _)).
  - apply P_CEq; auto.
    + eapply par_lc1. apply (IHTyping3 psi2 (grefl _)).
    + eapply par_lc1. apply (IHTyping3 psi2 (grefl _)).
    + apply IHTyping1. eapply gtrans; [eassumption|]. eapply gtrans; eassumption.
    + apply IHTyping2. eapply gtrans; [eassumption|]. eapply gtrans; eassumption.
    + eapply gtrans; eassumption.
  - apply P_Transp; auto.
  - apply P_T; auto.
  - apply P_Box. destruct (gdec psi0 g).
    + apply CP_Leq; auto.
    + apply CP_NLeq; auto. eapply par_lc1. apply IHTyping1. apply grefl.
      eapply par_lc1. apply IHTyping1. apply grefl.
      eapply typing_uniq_labels; eauto.
  - apply P_Unbox; auto. eapply gtrans; eassumption.
  - eapply P_SSigma with (L := L); auto. intros y Hy. specialize (H1 y Hy g ltac:(assumption)). lab. auto.
  - apply P_SPair; auto. destruct (gdec psi0 g).
    + apply CP_Leq; auto.
    + apply CP_NLeq; auto. eapply par_lc1. apply IHTyping2. apply grefl.
      eapply par_lc1. apply IHTyping2. apply grefl.
      eapply typing_uniq_labels; eauto.
  - apply P_Proj1; auto. eapply gtrans; eassumption.
  - apply P_Proj2; auto.
  - apply P_TyUnit. apply uniq_labels; apply ctx_uniq; assumption.
  - apply P_TmUnit. eapply par_uniq. apply (IHTyping psi0 (grefl _)).
  - apply P_Bool. apply uniq_labels; apply ctx_uniq; assumption.
  - apply P_True. eapply par_uniq. apply (IHTyping psi0 (grefl _)).
  - apply P_False. eapply par_uniq. apply (IHTyping psi0 (grefl _)).
  - apply P_If; auto.
Qed.

Lemma typing_lc : forall W psi a A, Typing W psi a A -> lc_tm a.
Proof. intros. eapply par_lc1. eapply typing_grade; [eassumption | apply grefl]. Qed.

(* ---------------------------------------------------------------- *)
(* free variables                                                     *)

Lemma typing_fv : forall W psi a A, Typing W psi a A -> fv_tm a [<=] dom W.
Proof.
  induction 1; simpl in *; try fsetdec.
  - match goal with Hb : binds _ _ _ |- _ => apply binds_In in Hb end. fsetdec.
  - pick fresh x for (L \u fv_tm B). specialize (H1 x ltac:(fsetdec)). simpl in H1.
    pose proof (fv_open_lower B 0 (a_Var_f x)). unfold open in *. fsetdec.
  - pick fresh x for (L \u fv_tm b). specialize (H0 x ltac:(fsetdec)). simpl in H0.
    pose proof (fv_open_lower b 0 (a_Var_f x)). unfold open in *. fsetdec.
  - pick fresh x for (L \u fv_tm B). specialize (H1 x ltac:(fsetdec)). simpl in H1.
    pose proof (fv_open_lower B 0 (a_Var_f x)). unfold open in *. fsetdec.
Qed.

Lemma ctx_fv : forall W, Ctx W -> forall x g A, binds x (g, A) W -> fv_tm A [<=] dom W.
Proof.
  induction 1; intros.
  - inversion H.
  - simpl. apply binds_cons_1 in H2. destruct H2 as [[? ?]|?].
    + inversion H3; subst. apply typing_fv in H0. fsetdec.
    + specialize (IHCtx _ _ _ H2). fsetdec.
Qed.

(* ---------------------------------------------------------------- *)
(* GDefEq / DefEq weakening and substitution via joinability          *)

Lemma pars_weaken : forall F G P0 psi a b, Pars (F ++ P0) psi a b -> uniq (F ++ G ++ P0) ->
  Pars (F ++ G ++ P0) psi a b.
Proof.
  intros. pmap (fun t : tm => t) ltac:(apply par_weaken; auto).
Qed.

Lemma gdefeq_weaken : forall F G P0 psi a b, GDefEq (F ++ P0) psi a b -> uniq (F ++ G ++ P0) ->
  GDefEq (F ++ G ++ P0) psi a b.
Proof.
  intros. apply join_gdefeq. destruct (gdefeq_join _ _ _ _ H) as [c [? ?]].
  exists c. split; apply pars_weaken; auto.
Qed.

Lemma defeq_weaken : forall F G P0 a b, DefEq (F ++ P0) a b -> uniq (F ++ G ++ P0) ->
  DefEq (F ++ G ++ P0) a b.
Proof.
  intros. remember (F ++ P0) as P. revert F P0 HeqP H0. induction H; intros; subst.
  - eapply E_One. eapply gdefeq_weaken; eauto.
  - eapply E_Trans; eauto.
Qed.

Lemma cgdefeq_cpar : forall P psi g u, CGDefEq P psi g u u -> CPar true P psi g u u.
Proof.
  intros. destruct (proj2 gdefeq_join_mut _ _ _ _ _ H) as [[? ?]|[? [? [? ?]]]].
  - apply CP_Leq; auto. apply grade_par. eapply join_grade1; eauto.
  - apply CP_NLeq; auto.
Qed.

Lemma gdefeq_subst : forall F x g P0 psi a b u, GDefEq (F ++ x ~ g ++ P0) psi a b ->
  CGDefEq P0 psi g u u -> GDefEq (F ++ P0) psi (subst_tm u x a) (subst_tm u x b).
Proof.
  intros. apply join_gdefeq. destruct (gdefeq_join _ _ _ _ H) as [c [? ?]].
  apply cgdefeq_cpar in H0.
  exists (subst_tm u x c). split;
  pmap (fun t => subst_tm u x t) ltac:(eapply par_subst; eauto).
Qed.

Lemma defeq_subst : forall F x g P0 a b u, DefEq (F ++ x ~ g ++ P0) a b ->
  (forall psi, CGDefEq P0 psi g u u) -> DefEq (F ++ P0) (subst_tm u x a) (subst_tm u x b).
Proof.
  intros. remember (F ++ x ~ g ++ P0) as P. revert F HeqP. induction H; intros; subst.
  - eapply E_One. eapply gdefeq_subst; eauto.
  - eapply E_Trans; eauto.
Qed.

(* ---------------------------------------------------------------- *)
(* simple generation, weakening, subsumption                          *)

Lemma gen_pi_dom : forall W psi g A B T, Typing W psi (a_Pi g A B) T ->
  exists s, Typing W psi A (a_Type s).
Proof.
  intros. remember (a_Pi g A B) as t. induction H; inversion Heqt; subst; eauto.
Qed.

Lemma typing_weaken : forall W psi a A, Typing W psi a A ->
  forall F G W0, W = F ++ W0 -> Ctx (F ++ G ++ W0) -> Typing (F ++ G ++ W0) psi a A.
Proof.
  induction 1; intros; subst.
  - eapply T_Type; eauto.
  - eapply T_Var; [assumption | eassumption | apply binds_weaken; eassumption].
  - eapply T_Pi with (L := L \u dom (F ++ G ++ W0)); [eauto | | eassumption].
    intros y Hy. rewrite_env ((y ~ (psi0, A) ++ F) ++ G ++ W0). eapply H1; [fsetdec | simpl_env; reflexivity |].
    simpl_env. apply Ctx_Cons with (psi := psi) (s := s1); eauto.
  - assert (Typing (F ++ G ++ W0) psi1 (a_Pi psi0 A B) (a_Type s)) by eauto.
    destruct (gen_pi_dom _ _ _ _ _ _ H2) as [s1 ?].
    eapply T_Abs with (L := L \u dom (F ++ G ++ W0)); [| eassumption].
    intros y Hy. rewrite_env ((y ~ (psi0, A) ++ F) ++ G ++ W0). eapply H0; [fsetdec | simpl_env; reflexivity |].
    simpl_env. apply Ctx_Cons with (psi := psi1) (s := s1); eauto.
  - eapply T_App; eauto.
  - eapply T_Conv; eauto. rewrite !labels_app. apply defeq_weaken. rewrite <- labels_app. auto.
    rewrite <- !labels_app. apply uniq_labels. apply ctx_uniq; auto.
  - eapply T_Refl; eauto.
  - eapply T_CEq; eauto.
  - eapply T_Transp with (L := L \u dom (F ++ G ++ W0)); [| eauto | eauto | eauto].
    intros y Hy. rewrite_env ((y ~ (psi1, A) ++ F) ++ G ++ W0). eapply H0; [fsetdec | simpl_env; reflexivity |].
    simpl_env. apply Ctx_Cons with (psi := psi2) (s := s1); eauto.
  - eapply T_T; eauto.
  - eapply T_Box; eauto.
  - eapply T_Unbox; eauto.
  - eapply T_SSigma with (L := L \u dom (F ++ G ++ W0)); [eauto | | eassumption].
    intros y Hy. rewrite_env ((y ~ (psi0, A) ++ F) ++ G ++ W0). eapply H1; [fsetdec | simpl_env; reflexivity |].
    simpl_env. apply Ctx_Cons with (psi := psi) (s := s1); eauto.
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

Lemma typing_weaken_front : forall G W psi a A, Typing W psi a A -> Ctx (G ++ W) ->
  Typing (G ++ W) psi a A.
Proof. intros. rewrite_env (nil ++ G ++ W). eapply typing_weaken; eauto. Qed.

Lemma typing_sub : forall W psi a A, Typing W psi a A -> forall psi', psi <= psi' ->
  Typing W psi' a A.
Proof.
  induction 1; intros.
  - eapply T_Type; eauto.
  - eapply T_Var with (psi0 := psi0); [assumption | gle | assumption].
  - pick fresh y and apply T_Pi; eauto.
  - pick fresh y and apply T_Abs; eauto.
  - eapply T_App; eauto.
  - eapply T_Conv; eauto.
  - eapply T_Refl; eauto.
  - eapply T_CEq; try eassumption; gle.
  - pick fresh y and apply T_Transp; eauto.
  - eapply T_T; eauto.
  - eapply T_Box; eauto.
  - eapply T_Unbox; [eauto | gle].
  - pick fresh y and apply T_SSigma; eauto.
  - eapply T_SPair; eauto.
  - eapply T_Proj1; [eauto | gle].
  - eapply T_Proj2; eauto.
  - eapply T_TyUnit; eauto.
  - eapply T_TmUnit; eauto.
  - eapply T_Bool; eauto.
  - eapply T_True; eauto.
  - eapply T_False; eauto.
  - eapply T_If; eauto.
Qed.

(* ---------------- Typ2 ---------------- *)
Import Order.Theory.

Definition substctx (a : tm) (x : atom) (F : context) : context :=
  map (fun p : grade * tm => let (g, T) := p in (g, subst_tm a x T)) F.

Lemma labels_substctx : forall a x F, labels (substctx a x F) = labels F.
Proof.
  induction F as [|[y [g T]] F]; simpl; auto. unfold labels in *. simpl. f_equal. auto.
Qed.

Lemma dom_substctx : forall a x F, dom (substctx a x F) [=] dom F.
Proof. intros. unfold substctx. apply dom_map. Qed.

Lemma substctx_cons : forall a x y g T F,
  substctx a x (y ~ (g, T) ++ F) = y ~ (g, subst_tm a x T) ++ substctx a x F.
Proof. reflexivity. Qed.

Lemma binds_substctx : forall a x y g T F, binds y (g, T) F -> binds y (g, subst_tm a x T) (substctx a x F).
Proof.
  intros. unfold substctx.
  apply (binds_map_2 _ _ (fun p : grade * tm => let (g, T) := p in (g, subst_tm a x T)) y (g, T)). auto.
Qed.

Lemma ctx_strengthen : forall F W, Ctx (F ++ W) -> Ctx W.
Proof.
  induction F as [|[y p] F]; intros; simpl in *; auto.
  inversion H; subst. eauto.
Qed.

Lemma ctx_binds_typing : forall W x g A, Ctx W -> binds x (g, A) W ->
  exists W1 W2 psi s, W = W1 ++ x ~ (g, A) ++ W2 /\ Typing W2 psi A (a_Type s).
Proof.
  induction 1; intros.
  - inversion H.
  - apply binds_cons_1 in H2. destruct H2 as [[? ?]|?].
    + inversion H3; subst. exists nil, W, psi, s. split; auto.
    + destruct (IHCtx H2) as [W1 [W2 [psi1 [s1 [? ?]]]]]. subst.
      exists (x0 ~ (psi0, A0) ++ W1), W2, psi1, s1. split; auto.
Qed.

Lemma typed_cgdefeq : forall W0 g a A, Typing W0 g a A ->
  forall psi, CGDefEq (labels W0) psi g a a.
Proof.
  intros. destruct (gdec g psi).
  - apply CGE_Leq; auto. apply grade_gdefeq. eapply typing_grade; eauto.
  - apply CGE_NLeq; auto. eapply typing_lc; eauto. eapply typing_lc; eauto.
    eapply typing_uniq_labels; eauto.
Qed.

Lemma subst_var_case : forall F x g A W0 a y psi0 T psi,
  Ctx (F ++ x ~ (g, A) ++ W0) -> Ctx (substctx a x F ++ W0) -> psi0 <= psi ->
  binds y (psi0, T) (F ++ x ~ (g, A) ++ W0) -> Typing W0 g a A ->
  Typing (substctx a x F ++ W0) psi (subst_tm a x (a_Var_f y)) (subst_tm a x T).
Proof.
  intros. assert (Hu : uniq (F ++ x ~ (g, A) ++ W0)) by (apply ctx_uniq; auto).
  assert (Hx : x `notin` dom W0) by (eapply fresh_mid_tail; eauto).
  assert (Hw : Ctx (x ~ (g, A) ++ W0)) by (eapply ctx_strengthen; eauto).
  inversion Hw; subst.
  simpl. case_eq_dec.
  - subst. assert (Heq : (psi0, T) = (g, A)) by (eapply binds_mid_eq; eauto). inversion Heq; subst.
    rewrite subst_fresh; [| match goal with Ht : Typing W0 _ A _ |- _ => apply typing_fv in Ht end; fsetdec].
    apply typing_weaken_front; auto. eapply typing_sub; eauto.
  - apply binds_app_1 in H2. destruct H2 as [Hb|Hb].
    + eapply T_Var with (psi0 := psi0); eauto. apply binds_app_2. apply binds_substctx; auto.
    + apply binds_app_1 in Hb. destruct Hb as [Hb|Hb].
      * destruct Hb as [Hb|[]]. inversion Hb; subst; contradiction.
      * rewrite subst_fresh; [| eapply ctx_fv in Hb; eauto; fsetdec].
        eapply T_Var with (psi0 := psi0); eauto.
Qed.

Scheme Ctx_mut := Induction for Ctx Sort Prop
  with Typing_mut := Induction for Typing Sort Prop.
Combined Scheme Ctx_Typing_mut from Ctx_mut, Typing_mut.

Ltac push_sub :=
  repeat match goal with |- context [subst_tm ?u ?x (open ?b ?v)] =>
    rewrite (@subst_open b u x v); [| eapply typing_lc; eassumption] end.

Ltac binder_sub IH :=
  intros ?y ?Hy;
  match goal with Ha : Typing ?W0 ?g ?a ?A |- _ =>
    match goal with |- context [?y ~ (?g', subst_tm a ?x ?T0) ++ substctx a ?x ?F ++ W0] =>
      repeat (rewrite <- (@subst_open_var _ a x y); [| neq_solve | eapply typing_lc; eassumption]);
      change (y ~ (g', subst_tm a x T0) ++ substctx a x F ++ W0) with (substctx a x (y ~ (g', T0) ++ F) ++ W0);
      first [ eapply (IH y ltac:(fresh_solve') (y ~ (g', T0) ++ F) x g A W0 a); [simpl_env; reflexivity | exact Ha]
            | idtac ]
    end
  end.

Ltac sih := match goal with IH : forall _ _ _ _ _ _, _ = _ -> _ -> Typing _ _ _ _ |- Typing _ _ _ _ =>
  eapply IH; [reflexivity | eassumption] end.
Ltac sih_open := match goal with IH : forall _ _ _ _ _ _, _ = _ -> _ -> Typing _ _ _ _ |- Typing _ _ _ _ =>
  let Hn := fresh in epose proof (IH _ _ _ _ _ _ eq_refl ltac:(eassumption)) as Hn;
  rewrite subst_open in Hn; [exact Hn | eapply typing_lc; eassumption] end.
Ltac prem := first [ sih | sih_open | eassumption | eauto ].

Lemma typing_subst_mut :
  (forall W, Ctx W -> forall F x g A W0 a, W = F ++ x ~ (g, A) ++ W0 -> Typing W0 g a A ->
     Ctx (substctx a x F ++ W0)) /\
  (forall W psi b B, Typing W psi b B -> forall F x g A W0 a, W = F ++ x ~ (g, A) ++ W0 ->
     Typing W0 g a A -> Typing (substctx a x F ++ W0) psi (subst_tm a x b) (subst_tm a x B)).
Proof.
  apply Ctx_Typing_mut; intros; subst; simpl.
  - (* Ctx_Empty *) destruct F; discriminate.
  - (* Ctx_Cons *)
    destruct F as [|[y0 [g0 T0]] F]; simpl in *; inversion H1; subst.
    + auto.
    + apply Ctx_Cons with (psi := psi) (s := s).
      * eapply H; eauto.
      * eapply H0; [reflexivity | eassumption].
      * match goal with |- context [substctx ?a ?x ?F] => pose proof (dom_substctx a x F) end. simpl_env in *. fsetdec.
  - (* T_Type *) eapply T_Type; eauto.
  - (* T_Var *) eapply subst_var_case; eauto.
  - (* T_Pi *)
    eapply T_Pi with (L := L \u {{x}} \u dom F \u dom W0); [eapply H; eauto | | eauto].
    binder_sub H0.
  - (* T_Abs *)
    eapply T_Abs with (L := L \u {{x}} \u dom F \u dom W0); [| eapply H0; eauto].
    binder_sub H.
  - (* T_App *) push_sub. eapply T_App; eauto.
  - (* T_Conv *)
    eapply T_Conv; [eapply H; eauto | eapply H0; eauto |].
    rewrite labels_app labels_substctx. match goal with Hd : DefEq _ _ _ |- _ => rewrite !labels_app labels_one in Hd; eapply defeq_subst; [exact Hd | intros; eapply typed_cgdefeq; eassumption] end.

  - (* T_Refl *) eapply T_Refl. eapply H; eauto.
  - (* T_CEq *) eapply T_CEq; eauto.
  - (* T_Transp *)
    push_sub.
    pose proof (H1 F x g A0 W0 a2 eq_refl H4) as Hb. rewrite subst_open in Hb; [| eapply typing_lc; eauto].
    pose proof (H0 F x g A0 W0 a2 eq_refl H4) as Ha. simpl in Ha.
    pose proof (H2 F x g A0 W0 a2 eq_refl H4) as HA. simpl in HA.
    eapply T_Transp with (L := L \u {{x}} \u dom F \u dom W0); [| exact Ha | exact Hb | exact HA].
    binder_sub H.
  - (* T_T *) eapply T_T; prem.
  - (* T_Box *) eapply T_Box; prem.
  - (* T_Unbox *) eapply T_Unbox; prem.
  - (* T_SSigma *)
    eapply T_SSigma with (L := L \u {{x}} \u dom F \u dom W0); [prem | | prem].
    binder_sub H0.
  - (* T_SPair *) push_sub. eapply T_SPair; prem.
  - (* T_Proj1 *) eapply T_Proj1; prem.
  - (* T_Proj2 *) push_sub. simpl. eapply T_Proj2; prem.
  - eapply T_TyUnit; prem.
  - eapply T_TmUnit; prem.
  - eapply T_Bool; prem.
  - eapply T_True; prem.
  - eapply T_False; prem.
  - eapply T_If; prem.
Qed.

Lemma typing_subst : forall F x g A W0 psi a b B,
  Typing (F ++ x ~ (g, A) ++ W0) psi b B -> Typing W0 g a A ->
  Typing (substctx a x F ++ W0) psi (subst_tm a x b) (subst_tm a x B).
Proof. intros. eapply typing_subst_mut; eauto. Qed.

Lemma typing_open : forall L g A W psi b B a,
  (forall x, x `notin` L -> Typing (x ~ (g, A) ++ W) psi (open b (a_Var_f x)) (open B (a_Var_f x))) ->
  Typing W g a A -> Typing W psi (open b a) (open B a).
Proof.
  intros. pick fresh x for (L \u fv_tm b \u fv_tm B).
  rewrite (@subst_intro b a x); auto. rewrite (@subst_intro B a x); auto.
  rewrite_env (substctx a x nil ++ W). eapply typing_subst; simpl_env; eauto.
Qed.

Lemma typing_open_type : forall L g A W psi B a s,
  (forall x, x `notin` L -> Typing (x ~ (g, A) ++ W) psi (open B (a_Var_f x)) (a_Type s)) ->
  Typing W g a A -> Typing W psi (open B a) (a_Type s).
Proof.
  intros. pick fresh x for (L \u fv_tm B).
  rewrite (@subst_intro B a x); auto.
  replace (a_Type s) with (subst_tm a x (a_Type s)) by reflexivity.
  rewrite_env (substctx a x nil ++ W). eapply typing_subst; simpl_env; eauto.
Qed.

(* ---------------- Typ3 ---------------- *)
Import Order.Theory.

Definition DR P X T := X = T \/ DefEq P X T.

Lemma dr_refl : forall P X, DR P X X.
Proof. left; auto. Qed.

Lemma dr_sym : forall P X Y, DR P X Y -> DR P Y X.
Proof. intros. destruct H; [left; auto | right; apply defeq_sym; auto]. Qed.

Lemma dr_trans : forall P X Y Z, DR P X Y -> DR P Y Z -> DR P X Z.
Proof.
  intros. destruct H; destruct H0; subst; try (left; auto; fail); right; eauto using E_Trans.
Qed.

Lemma dr_defeq : forall P X Y Z, DR P X Y -> DefEq P Y Z -> DefEq P X Z.
Proof. intros. destruct H; subst; eauto using E_Trans. Qed.

Lemma dr_conv : forall W psi a A B psi' s, Typing W psi a A -> DR (labels W) A B ->
  Typing W psi' B (a_Type s) -> Typing W psi a B.
Proof. intros. destruct H0; subst; eauto using T_Conv. Qed.

(* ---------------------------------------------------------------- *)
(* generation                                                         *)

Ltac gen_tac := intros; match goal with H : Typing _ _ ?t _ |- _ =>
  remember t as tt eqn:Heqt; induction H; inversion Heqt; subst end.

Lemma gen_abs : forall W psi g A b T, Typing W psi (a_Abs g A b) T ->
  exists B L psi1 s, (forall x, x `notin` L -> Typing (x ~ (g, A) ++ W) psi (open b (a_Var_f x)) (open B (a_Var_f x)))
    /\ Typing W psi1 (a_Pi g A B) (a_Type s) /\ DR (labels W) (a_Pi g A B) T.
Proof.
  gen_tac.
  - exists B, L, psi1, s. repeat split; auto. apply dr_refl.
  - destruct (IHTyping1 eq_refl) as [B0 [L [psi1 [s1 [? [? ?]]]]]].
    exists B0, L, psi1, s1. repeat split; auto. eapply dr_trans; eauto. right; auto.
Qed.

Lemma gen_refl : forall W psi T, Typing W psi a_Refl T ->
  exists g a g1 A psi2 s, Typing W psi2 (a_CEq g a a g1 A) (a_Type s) /\ DR (labels W) (a_CEq g a a g1 A) T.
Proof.
  gen_tac.
  - destruct (IHTyping1 eq_refl) as [g [c [g1 [A1 [psi2 [s1 [? ?]]]]]]].
    exists g, c, g1, A1, psi2, s1. split; auto. eapply dr_trans; eauto. right; auto.
  - exists psi0, a, psi1, A, psi2, s. split; auto. apply dr_refl.
Qed.

Lemma gen_box : forall W psi g a T, Typing W psi (a_Box g a) T ->
  exists A psi1 s, Typing W g a A /\ Typing W psi1 (a_T g A) (a_Type s) /\ DR (labels W) (a_T g A) T.
Proof.
  gen_tac.
  - destruct (IHTyping1 eq_refl) as [A1 [psi1 [s1 [? [? ?]]]]].
    exists A1, psi1, s1. repeat split; auto. eapply dr_trans; eauto. right; auto.
  - exists A, psi1, s. repeat split; auto. apply dr_refl.
Qed.

Lemma gen_spair : forall W psi a g b T, Typing W psi (a_SPair a g b) T ->
  exists A B psi1 s, Typing W psi1 (a_SSigma g A B) (a_Type s) /\ Typing W g a A /\
    Typing W psi b (open B a) /\ DR (labels W) (a_SSigma g A B) T.
Proof.
  gen_tac.
  - destruct (IHTyping1 eq_refl) as [A1 [B1 [psi1 [s1 [? [? [? ?]]]]]]].
    exists A1, B1, psi1, s1. repeat split; auto. eapply dr_trans; eauto. right; auto.
  - exists A, B, psi1, s. repeat split; auto. apply dr_refl.
Qed.

Lemma gen_pi : forall W psi g A B T, Typing W psi (a_Pi g A B) T ->
  exists s1 s2 L, Typing W psi A (a_Type s1) /\
    (forall x, x `notin` L -> Typing (x ~ (g, A) ++ W) psi (open B (a_Var_f x)) (a_Type s2)).
Proof. gen_tac; eauto. Qed.

Lemma gen_sig : forall W psi g A B T, Typing W psi (a_SSigma g A B) T ->
  exists s1 s2 L, Typing W psi A (a_Type s1) /\
    (forall x, x `notin` L -> Typing (x ~ (g, A) ++ W) psi (open B (a_Var_f x)) (a_Type s2)).
Proof. gen_tac; eauto. Qed.

Lemma gen_t : forall W psi g A T, Typing W psi (a_T g A) T -> exists s1, Typing W psi A (a_Type s1).
Proof. gen_tac; eauto. Qed.

Lemma gen_ceq : forall W psi g a b g1 A T, Typing W psi (a_CEq g a b g1 A) T ->
  Typing W g1 a A /\ Typing W g1 b A /\ exists psi2 s1, Typing W psi2 A (a_Type s1).
Proof. gen_tac; eauto. Qed.

(* ---------------------------------------------------------------- *)
(* regularity                                                         *)

Lemma typing_type_type : forall W (psi : grade) s, Ctx W -> exists psi' s', Typing W psi' (a_Type s) (a_Type s').
Proof.
  intros. destruct (sort_regularity s) as [s' ?]. exists psi, s'. apply T_Type; auto.
Qed.

Lemma typing_regular : forall W psi a A, Typing W psi a A ->
  exists psi' s, Typing W psi' A (a_Type s).
Proof.
  induction 1; eauto using typing_type_type, typing_ctx.
  - (* Var *)
    destruct (ctx_binds_typing _ _ _ _ H H1) as [W1 [W2 [psi1 [s [? ?]]]]]. subst.
    exists psi1, s. rewrite_env ((W1 ++ x ~ (psi0, A)) ++ W2). apply typing_weaken_front; auto.
    simpl_env. auto.
  - (* App *)
    destruct IHTyping1 as [psi' [s ?]].
    destruct (gen_pi _ _ _ _ _ _ H1) as [s1 [s2 [L [? ?]]]].
    exists psi', s2. eapply typing_open_type; eauto.
  - (* Transp *)
    destruct IHTyping1 as [psi' [s' ?]].
    destruct (gen_ceq _ _ _ _ _ _ _ _ H4) as [? [? ?]].
    exists psi0, s. eapply typing_open_type; eauto.
  - (* Unbox *)
    destruct IHTyping as [psi' [s Hr]]. destruct (gen_t _ _ _ _ _ Hr) as [s1 ?]. eauto.
  - (* Proj1 *)
    destruct IHTyping as [psi' [s Hr]]. destruct (gen_sig _ _ _ _ _ _ Hr) as [s1 [s2 [L [? ?]]]]. eauto.
  - (* Proj2 *)
    destruct IHTyping1 as [psi' [s Hr]]. destruct (gen_sig _ _ _ _ _ _ Hr) as [s1 [s2 [L [? ?]]]].
    exists psi', s2. eapply typing_open_type; eauto.
Qed.

(* ---------------------------------------------------------------- *)
(* injectivity via consistency                                        *)

Lemma pi_inj : forall P g A B g' A' B', DR P (a_Pi g A B) (a_Pi g' A' B') ->
  g = g' /\ DR P A A' /\ exists L, forall x, x `notin` L ->
    DR (x ~ g ++ P) (open B (a_Var_f x)) (open B' (a_Var_f x)).
Proof.
  intros. destruct H.
  - inversion H; subst. repeat split; try apply dr_refl. exists {}. intros; apply dr_refl.
  - apply defeq_consistent in H; [| constructor | constructor]. inversion H; subst.
    repeat split; try (right; auto).
    match goal with Hb : forall x, x `notin` ?L0 -> DefEq _ _ _ |- _ => exists L0; intros; right; auto end.
Qed.

Lemma sig_inj : forall P g A B g' A' B', DR P (a_SSigma g A B) (a_SSigma g' A' B') ->
  g = g' /\ DR P A A' /\ exists L, forall x, x `notin` L ->
    DR (x ~ g ++ P) (open B (a_Var_f x)) (open B' (a_Var_f x)).
Proof.
  intros. destruct H.
  - inversion H; subst. repeat split; try apply dr_refl. exists {}. intros; apply dr_refl.
  - apply defeq_consistent in H; [| constructor | constructor]. inversion H; subst.
    repeat split; try (right; auto).
    match goal with Hb : forall x, x `notin` ?L0 -> DefEq _ _ _ |- _ => exists L0; intros; right; auto end.
Qed.

Lemma t_inj : forall P g A g' A', DR P (a_T g A) (a_T g' A') -> g = g' /\ DR P A A'.
Proof.
  intros. destruct H.
  - inversion H; subst. split; auto. apply dr_refl.
  - apply defeq_consistent in H; [| constructor | constructor]. inversion H; subst. split; auto. right; auto.
Qed.

Definition DRG P g a b := a = b \/ DefEqG P g a b.

Lemma drg_sym : forall P g a b, DRG P g a b -> DRG P g b a.
Proof. intros. destruct H; [left; auto | right; apply defeqg_sym; auto]. Qed.

Lemma drg_trans : forall P g a b c, DRG P g a b -> DRG P g b c -> DRG P g a c.
Proof.
  intros. destruct H; destruct H0; subst; try (left; auto; fail); right; eauto using DG_Trans.
Qed.

Lemma ceq_inj : forall P g a b g1 A g' a' b' g1' A',
  DR P (a_CEq g a b g1 A) (a_CEq g' a' b' g1' A') ->
  g = g' /\ DRG P g a a' /\ DRG P g b b'.
Proof.
  intros. destruct H.
  - inversion H; subst. repeat split; left; auto.
  - apply defeq_consistent in H; [| constructor | constructor]. inversion H; subst. repeat split; right; auto.
Qed.

(* ---------------------------------------------------------------- *)
(* conversion helpers for substituted bodies                          *)

Lemma dr_open : forall L g P B B' W a A0, P = labels W ->
  (forall x, x `notin` L -> DR (x ~ g ++ P) (open B (a_Var_f x)) (open B' (a_Var_f x))) ->
  Typing W g a A0 -> DR P (open B a) (open B' a).
Proof.
  intros. subst. pick fresh x for (L \u fv_tm B \u fv_tm B').
  rewrite (@subst_intro B a x); auto. rewrite (@subst_intro B' a x); auto.
  destruct (H0 x ltac:(fsetdec)).
  - left. rewrite H. auto.
  - right. rewrite_env (nil ++ labels W). eapply defeq_subst; simpl_env; eauto.
    intros. eapply typed_cgdefeq; eauto.
Qed.

Lemma defeqg_open : forall P g0 c c', DefEqG P g0 c c' ->
  forall L g1 B, (forall x, x `notin` L -> forall g, g0 <= g -> Grade (x ~ g1 ++ P) g (open B (a_Var_f x))) ->
  DefEq P (open B c) (open B c').
Proof.
  induction 1; intros.
  - eapply E_One with (psi := g). apply join_gdefeq.
    destruct (gdefeq_join _ _ _ _ H0) as [e [He1 He2]].
    assert (Hc : forall u v, Pars P g u v -> CPars P g g1 u v).
    { intros. destruct (gdec g1 g); [left; auto | right; repeat split; auto].
      eapply par_lc1; eapply pars_grade1; eauto. eapply par_lc1; eapply pars_grade2; eauto.
      eapply par_uniq; eapply pars_grade1; eauto. }
    exists (open B e). split; eapply pars_open_arg; eauto; intros; apply H1; auto.
  - eapply E_Trans; eauto.
Qed.

Lemma red_par : forall a b, Red a b -> forall P g, Grade P g a -> Par true P g a b.
Proof.
  induction 1; intros; inv_grade.
  - apply P_App; auto. apply cgrade_cpar; auto.
  - eapply P_AppAbs; eauto. intros. apply grade_par; eauto. apply cgrade_cpar; auto.
  - apply P_Transp; auto. apply grade_par; auto.
  - apply P_TranspRefl; auto. apply grade_par; auto.
  - apply P_Unbox; auto.
  - apply P_UnboxBox; auto. apply grade_par. eapply cpar_leq; eauto.
  - apply P_Proj1; auto.
  - apply P_Proj2; auto.
  - eapply P_Proj1Beta; eauto; apply grade_par; eauto. eapply cpar_leq; eauto.
  - eapply P_Proj2Beta; eauto. apply cgrade_cpar; auto. apply grade_par; auto.
  - apply P_If; auto; apply grade_par; auto.
  - eapply P_IfTrue; eauto; apply grade_par; auto.
  - eapply P_IfFalse; eauto; apply grade_par; auto.
Qed.

Lemma reds_pars : forall a b, Reds a b -> forall P g, Grade P g a -> Pars P g a b.
Proof.
  induction 1; intros.
  - apply Ps_refl; auto.
  - assert (Par true P g a0 b) by (apply red_par; auto).
    eapply Ps_step; eauto. apply IHReds. eapply par_grade2; eauto.
Qed.

(* ---------------- Typ4 ---------------- *)
Import Order.Theory.

Lemma binder_grade : forall L (g : grade) A W psi B T,
  (forall x, x `notin` L -> Typing (x ~ (g, A) ++ W) psi (open B (a_Var_f x)) T) ->
  forall x, x `notin` L -> forall g', psi <= g' -> Grade (x ~ g ++ labels W) g' (open B (a_Var_f x)).
Proof.
  intros. pose proof (typing_grade _ _ _ _ (H x H0) g' H1). exact H2.
Qed.

Lemma open_conv_par : forall L A W psiS B s c c' psi0 (g' : grade),
  (forall x, x `notin` L -> Typing (x ~ (psi0, A) ++ W) psiS (open B (a_Var_f x)) (a_Type s)) ->
  psiS <= g' -> psi0 <= g' -> Par true (labels W) g' c c' ->
  DefEq (labels W) (open B c') (open B c).
Proof.
  intros. eapply E_One with (psi := g'). apply GE_Sym. eapply par_gdefeq.
  eapply par_open with (L := L).
  - intros. apply grade_par. eapply binder_grade; eauto.
  - apply CP_Leq; [assumption | eassumption].
Qed.

Lemma preservation : forall W psi a A, Typing W psi a A -> forall c, Red a c -> Typing W psi c A.
Proof.
  induction 1; intros c Hred.
  - inversion Hred.
  - inversion Hred.
  - inversion Hred.
  - inversion Hred.
  - (* App *)
    inversion Hred; subst.
    + eapply T_App; eauto.
    + destruct (gen_abs _ _ _ _ _ _ H) as [B' [L [psi1 [s [Hb [Hpi Hdr]]]]]].
      destruct (pi_inj _ _ _ _ _ _ _ Hdr) as [_ [HA [L2 HB]]].
      destruct (gen_pi _ _ _ _ _ _ Hpi) as [s1 [s2 [L3 [HA0 HB']]]].
      assert (Ha0 : Typing W psi0 a A0) by (eapply dr_conv; [exact H0 | apply dr_sym; exact HA | exact HA0]).
      assert (Hbody : Typing W psi (open a0 a) (open B' a)) by (eapply typing_open; eauto).
      destruct (typing_regular _ _ _ _ H) as [psi2 [s3 HPi]].
      destruct (gen_pi _ _ _ _ _ _ HPi) as [t1 [t2 [L4 [_ HB2]]]].
      assert (Hwf : Typing W psi2 (open B a) (a_Type t2)) by (eapply typing_open_type; eauto).
      eapply dr_conv; [exact Hbody | eapply dr_open; eauto | exact Hwf].
  - (* Conv *) eapply T_Conv; eauto.
  - inversion Hred.
  - inversion Hred.
  - (* Transp *)
    inversion Hred; subst.
    + eapply T_Transp; eauto.
    + destruct (gen_refl _ _ _ H1) as [g [cc [g1 [A' [psi3 [s3 [Hceq Hdr]]]]]]].
      destruct (ceq_inj _ _ _ _ _ _ _ _ _ _ _ Hdr) as [? [Hc0 Hc1]]. subst g.
      assert (Hd : DRG (labels W) psi0 a0 a1) by (eapply drg_trans; [apply drg_sym; eauto | eauto]).
      destruct (typing_regular _ _ _ _ H1) as [psi4 [s4 Hceq2]].
      destruct (gen_ceq _ _ _ _ _ _ _ _ Hceq2) as [_ [Ha1 _]].
      assert (Hwf : Typing W psi0 (open B a1) (a_Type s)) by (eapply typing_open_type; eauto).
      destruct Hd as [<-|Hd]; auto.
      eapply T_Conv; [eassumption | exact Hwf | ].
      eapply defeqg_open; eauto. intros. eapply binder_grade; eauto.
  - inversion Hred.
  - inversion Hred.
  - (* Unbox *)
    inversion Hred; subst.
    + eapply T_Unbox; eauto.
    + destruct (gen_box _ _ _ _ _ H) as [A' [psi1 [s [Ha [HT Hdr]]]]].
      destruct (t_inj _ _ _ _ _ Hdr) as [_ HAA].
      destruct (typing_regular _ _ _ _ H) as [psi2 [s2 HT2]].
      destruct (gen_t _ _ _ _ _ HT2) as [s3 HAwf].
      eapply dr_conv; [eapply typing_sub; eauto | exact HAA | exact HAwf].
  - inversion Hred.
  - inversion Hred.
  - (* Proj1 *)
    inversion Hred; subst.
    + eapply T_Proj1; eauto.
    + destruct (gen_spair _ _ _ _ _ _ H) as [A' [B' [psi1 [s [Hsig [Ha1 [Ha2 Hdr]]]]]]].
      destruct (sig_inj _ _ _ _ _ _ _ Hdr) as [_ [HAA _]].
      destruct (typing_regular _ _ _ _ H) as [psi2 [s2 HS]].
      destruct (gen_sig _ _ _ _ _ _ HS) as [t1 [t2 [L [HAwf _]]]].
      eapply dr_conv; [eapply typing_sub; eauto | exact HAA | exact HAwf].
  - (* Proj2 *)
    destruct (typing_regular _ _ _ _ H) as [psiS [sS HS]].
    destruct (gen_sig _ _ _ _ _ _ HS) as [t1 [t2 [L [_ HB]]]].
    assert (Hwf : Typing W psiS (open B (a_Proj1 psi0 a)) (a_Type t2)) by (eapply typing_open_type; eauto).
    set (g' := psiS `|` (psi `|` psi0)).
    assert (G1 : psiS <= g') by apply gjoin_l.
    assert (G2 : psi <= g') by (eapply gtrans; [apply gjoin_l | apply gjoin_r]).
    assert (G3 : psi0 <= g') by (eapply gtrans; [apply gjoin_r | apply gjoin_r]).
    inversion Hred; subst.
    + assert (Ha' : Typing W psi a' (a_SSigma psi0 A B)) by eauto.
      assert (Hp' : Typing W psi0 (a_Proj1 psi0 a') A) by (apply IHTyping2; apply R_Proj1Cong; auto).
      eapply T_Conv; [eapply T_Proj2; eauto | exact Hwf |].
      eapply open_conv_par; eauto.
      apply P_Proj1; auto. apply red_par; auto. eapply typing_grade; eauto.
    + destruct (gen_spair _ _ _ _ _ _ H) as [A' [B' [psi1 [s [Hsig [Ha1 [Ha2 Hdr]]]]]]].
      destruct (sig_inj _ _ _ _ _ _ _ Hdr) as [_ [_ [L2 HBB]]].
      eapply T_Conv; [exact Ha2 | exact Hwf |].
      eapply dr_defeq; [eapply dr_open; eauto |].
      eapply open_conv_par; eauto.
      eapply P_Proj1Beta; auto; apply grade_par; eapply typing_grade; eauto.
  - inversion Hred.
  - inversion Hred.
  - inversion Hred.
  - inversion Hred.
  - inversion Hred.
  - (* If *)
    inversion Hred; subst; eauto. eapply T_If; eauto.
Qed.

Lemma preservation_reds : forall a b, Reds a b -> forall W psi A, Typing W psi a A -> Typing W psi b A.
Proof. induction 1; intros; eauto using preservation. Qed.

(* ---------------------------------------------------------------- *)
(* canonical forms for booleans                                       *)

Lemma not_bool : forall P t, DefEq P t a_Bool -> Head t -> t = a_Bool.
Proof.
  intros. apply defeq_consistent in H; [| auto | constructor]. inversion H; auto.
Qed.

Lemma canonical_bool : forall W psi v T, Typing W psi v T ->
  (T = a_Bool \/ DefEq (labels W) T a_Bool) -> Value v -> v = a_True \/ v = a_False.
Proof.
  induction 1; intros HT Hv; simpl in Hv; try discriminate; auto;
  try (destruct HT as [HT|HT]; [discriminate | apply not_bool in HT; [discriminate | constructor]]).
  apply IHTyping1; auto. right. destruct HT; subst; eauto using E_Trans.
Qed.

Set Implicit Arguments.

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
  assert (t0 : Typing nil ψ v0 a_Bool) by (eapply preservation_reds; eauto).
  assert (t1 : Typing nil ψ v1 a_Bool) by (eapply preservation_reds; eauto).
  assert (c0 : v0 = a_True \/ v0 = a_False) by (eapply canonical_bool; eauto).
  assert (c1 : v1 = a_True \/ v1 = a_False) by (eapply canonical_bool; eauto).
  assert (P0 : Pars nil ψ a0 v0) by (eapply reds_pars; eauto; eapply gdefeq_grade1; eauto).
  assert (P1 : Pars nil ψ b0 v1) by (eapply reds_pars; eauto; eapply gdefeq_grade2; eauto).
  assert (J0 : Joinable nil ψ a0 v0) by (exists v0; split; auto; apply Ps_refl; eapply pars_grade2; eauto).
  assert (J1 : Joinable nil ψ b0 v1) by (exists v1; split; auto; apply Ps_refl; eapply pars_grade2; eauto).
  assert (J : Joinable nil ψ v0 v1).
  { eapply join_trans; [eapply join_trans; [apply join_sym; exact J0 | eapply gdefeq_join; eauto] | exact J1]. }
  destruct J as [e [E0 E1]].
  destruct c0; destruct c1; subst; auto.
  - apply pars_true_inv in E0. apply pars_false_inv in E1. congruence.
  - apply pars_false_inv in E0. apply pars_true_inv in E1. congruence.
Qed.
