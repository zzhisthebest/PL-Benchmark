Require Import Qual.geq.
Require Import Qual.defeq.

Set Implicit Arguments.

(* The proof erases the subterms that are invisible at the ambient grade,
   shows that definitional equality implies joinability of the erased terms
   under a confluent parallel reduction, and reads off consistency from the
   head constructors of joinable value types. *)

Require Import Stdlib.Arith.Arith Stdlib.micromega.Lia.

Unset Implicit Arguments.
Set Warnings "-intuition-auto-with-star".
Set Warnings "-deprecated".


Fixpoint fv_tm (t:tm) : atoms :=
  match t with
  | a_TyUnit => {}
  | a_TmUnit => {}
  | a_Pi _ A B => fv_tm A `union` fv_tm B
  | a_Abs _ A a => fv_tm A `union` fv_tm a
  | a_App a _ b => fv_tm a `union` fv_tm b
  | a_Type _ => {}
  | a_Var_b _ => {}
  | a_Var_f x => {{x}}
  | a_Sum A B => fv_tm A `union` fv_tm B
  | a_Inj1 a => fv_tm a
  | a_Inj2 a => fv_tm a
  | a_Case _ a b1 b2 => fv_tm a `union` fv_tm b1 `union` fv_tm b2
  | a_WSigma _ A B => fv_tm A `union` fv_tm B
  | a_WPair a _ b => fv_tm a `union` fv_tm b
  | a_LetPair _ a b => fv_tm a `union` fv_tm b
  | a_SSigma _ A B => fv_tm A `union` fv_tm B
  | a_SPair a _ b => fv_tm a `union` fv_tm b
  | a_Proj1 _ a => fv_tm a
  | a_Proj2 _ a => fv_tm a
  end.

Fixpoint size_tm (t:tm) : nat :=
  match t with
  | a_TyUnit => 1
  | a_TmUnit => 1
  | a_Pi _ A B => S (size_tm A + size_tm B)
  | a_Abs _ A a => S (size_tm A + size_tm a)
  | a_App a _ b => S (size_tm a + size_tm b)
  | a_Type _ => 1
  | a_Var_b _ => 1
  | a_Var_f x => 1
  | a_Sum A B => S (size_tm A + size_tm B)
  | a_Inj1 a => S (size_tm a)
  | a_Inj2 a => S (size_tm a)
  | a_Case _ a b1 b2 => S (size_tm a + size_tm b1 + size_tm b2)
  | a_WSigma _ A B => S (size_tm A + size_tm B)
  | a_WPair a _ b => S (size_tm a + size_tm b)
  | a_LetPair _ a b => S (size_tm a + size_tm b)
  | a_SSigma _ A B => S (size_tm A + size_tm B)
  | a_SPair a _ b => S (size_tm a + size_tm b)
  | a_Proj1 _ a => S (size_tm a)
  | a_Proj2 _ a => S (size_tm a)
  end%nat.

Fixpoint deg (k:nat) (t:tm) : Prop :=
  match t with
  | a_TyUnit => True
  | a_TmUnit => True
  | a_Pi _ A B => deg k A /\ deg (S k) B
  | a_Abs _ A a => deg k A /\ deg (S k) a
  | a_App a _ b => deg k a /\ deg k b
  | a_Type _ => True
  | a_Var_b n => lt n k
  | a_Var_f x => True
  | a_Sum A B => deg k A /\ deg k B
  | a_Inj1 a => deg k a
  | a_Inj2 a => deg k a
  | a_Case _ a b1 b2 => deg k a /\ deg k b1 /\ deg k b2
  | a_WSigma _ A B => deg k A /\ deg (S k) B
  | a_WPair a _ b => deg k a /\ deg k b
  | a_LetPair _ a b => deg k a /\ deg (S k) b
  | a_SSigma _ A B => deg k A /\ deg (S k) B
  | a_SPair a _ b => deg k a /\ deg k b
  | a_Proj1 _ a => deg k a
  | a_Proj2 _ a => deg k a
  end.

Fixpoint subst_tm (u:tm) (x:atom) (t:tm) : tm :=
  match t with
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_Pi psi A B => a_Pi psi (subst_tm u x A) (subst_tm u x B)
  | a_Abs psi A a => a_Abs psi (subst_tm u x A) (subst_tm u x a)
  | a_App a psi b => a_App (subst_tm u x a) psi (subst_tm u x b)
  | a_Type s => a_Type s
  | a_Var_b n => a_Var_b n
  | a_Var_f y => if (y == x) then u else a_Var_f y
  | a_Sum A B => a_Sum (subst_tm u x A) (subst_tm u x B)
  | a_Inj1 a => a_Inj1 (subst_tm u x a)
  | a_Inj2 a => a_Inj2 (subst_tm u x a)
  | a_Case psi a b1 b2 => a_Case psi (subst_tm u x a) (subst_tm u x b1) (subst_tm u x b2)
  | a_WSigma psi A B => a_WSigma psi (subst_tm u x A) (subst_tm u x B)
  | a_WPair a psi b => a_WPair (subst_tm u x a) psi (subst_tm u x b)
  | a_LetPair psi a b => a_LetPair psi (subst_tm u x a) (subst_tm u x b)
  | a_SSigma psi A B => a_SSigma psi (subst_tm u x A) (subst_tm u x B)
  | a_SPair a psi b => a_SPair (subst_tm u x a) psi (subst_tm u x b)
  | a_Proj1 psi a => a_Proj1 psi (subst_tm u x a)
  | a_Proj2 psi a => a_Proj2 psi (subst_tm u x a)
  end.

Fixpoint close_rec (k:nat) (x:atom) (t:tm) : tm :=
  match t with
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_Pi psi A B => a_Pi psi (close_rec k x A) (close_rec (S k) x B)
  | a_Abs psi A a => a_Abs psi (close_rec k x A) (close_rec (S k) x a)
  | a_App a psi b => a_App (close_rec k x a) psi (close_rec k x b)
  | a_Type s => a_Type s
  | a_Var_b n => a_Var_b n
  | a_Var_f y => if (y == x) then a_Var_b k else a_Var_f y
  | a_Sum A B => a_Sum (close_rec k x A) (close_rec k x B)
  | a_Inj1 a => a_Inj1 (close_rec k x a)
  | a_Inj2 a => a_Inj2 (close_rec k x a)
  | a_Case psi a b1 b2 => a_Case psi (close_rec k x a) (close_rec k x b1) (close_rec k x b2)
  | a_WSigma psi A B => a_WSigma psi (close_rec k x A) (close_rec (S k) x B)
  | a_WPair a psi b => a_WPair (close_rec k x a) psi (close_rec k x b)
  | a_LetPair psi a b => a_LetPair psi (close_rec k x a) (close_rec (S k) x b)
  | a_SSigma psi A B => a_SSigma psi (close_rec k x A) (close_rec (S k) x B)
  | a_SPair a psi b => a_SPair (close_rec k x a) psi (close_rec k x b)
  | a_Proj1 psi a => a_Proj1 psi (close_rec k x a)
  | a_Proj2 psi a => a_Proj2 psi (close_rec k x a)
  end.

(* Erasure of the parts of a term that are invisible at grade phi. *)
Fixpoint erase (phi:grade) (t:tm) : tm :=
  match t with
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_Pi psi A B => a_Pi psi (erase phi A) (erase phi B)
  | a_Abs psi A a => a_Abs psi a_TmUnit (erase phi a)
  | a_App a psi b => a_App (erase phi a) psi (if q_leb psi phi then erase phi b else a_TmUnit)
  | a_Type s => a_Type s
  | a_Var_b n => a_Var_b n
  | a_Var_f y => a_Var_f y
  | a_Sum A B => a_Sum (erase phi A) (erase phi B)
  | a_Inj1 a => a_Inj1 (erase phi a)
  | a_Inj2 a => a_Inj2 (erase phi a)
  | a_Case psi a b1 b2 => a_Case psi (erase phi a) (erase phi b1) (erase phi b2)
  | a_WSigma psi A B => a_WSigma psi (erase phi A) (erase phi B)
  | a_WPair a psi b => a_WPair (if q_leb psi phi then erase phi a else a_TmUnit) psi (erase phi b)
  | a_LetPair psi a b => a_LetPair psi (erase phi a) (erase phi b)
  | a_SSigma psi A B => a_SSigma psi (erase phi A) (erase phi B)
  | a_SPair a psi b => a_SPair (if q_leb psi phi then erase phi a else a_TmUnit) psi (erase phi b)
  | a_Proj1 psi a => a_Proj1 psi (erase phi a)
  | a_Proj2 psi a => a_Proj2 psi (erase phi a)
  end.

Ltac gather_atoms ::=
  let A := gather_atoms_with (fun x : atoms => x) in
  let B := gather_atoms_with (fun x : atom => singleton x) in
  let C := gather_atoms_with (fun x : tm => fv_tm x) in
  let D := gather_atoms_with (fun x : econtext => dom x) in
  constr:(A `union` B `union` C `union` D).

Ltac vb_case :=
  match goal with
  | |- context [lt_eq_lt_dec ?n ?k] => destruct (lt_eq_lt_dec n k) as [[?|?]|?]
  | H : context [lt_eq_lt_dec ?n ?k] |- _ => destruct (lt_eq_lt_dec n k) as [[?|?]|?]
  end.


(* ---------- degree / local closure ---------- *)

Lemma deg_mono : forall a j k, deg j a -> (j <= k)%nat -> deg k a.
Proof. induction a; intros; simpl in *; intuition eauto with arith; lia. Qed.

Lemma open_deg_id : forall a j k u, deg j a -> (j <= k)%nat -> open_tm_wrt_tm_rec k u a = a.
Proof.
  induction a; intros; simpl in *; intuition;
    try (f_equal; eauto with arith; fail).
  vb_case; auto; lia.
Qed.

Lemma deg_open : forall a k u, deg (S k) a -> deg k u -> deg k (open_tm_wrt_tm_rec k u a).
Proof.
  induction a; intros; simpl in *; intuition eauto using deg_mono.
  vb_case; simpl; auto; lia.
Qed.

Lemma deg_open_inv : forall a k u, deg k (open_tm_wrt_tm_rec k u a) -> deg (S k) a.
Proof.
  induction a; intros; simpl in *; intuition eauto.
  vb_case; simpl in *; lia.
Qed.

Lemma lc_deg : forall a, lc_tm a -> deg 0 a.
Proof.
  induction 1; simpl; intuition eauto;
    eapply deg_open_inv; eauto.
  Unshelve. all: exact (fresh nil).
Qed.

Lemma size_open_var : forall a k x, size_tm (open_tm_wrt_tm_rec k (a_Var_f x) a) = size_tm a.
Proof. induction a; intros; simpl; auto; try vb_case; simpl; auto. Qed.

Lemma deg_lc_aux : forall n a, (size_tm a < n)%nat -> deg 0 a -> lc_tm a.
Proof.
  induction n; intros a Hs Hd; [lia|].
  destruct a; simpl in *; intuition; try lia; constructor; auto;
    try (apply IHn; [lia | auto]; fail);
    intro x; apply IHn;
    try (unfold open_tm_wrt_tm; rewrite size_open_var; lia);
    apply deg_open; simpl; auto.
Qed.

Lemma deg_lc : forall a, deg 0 a -> lc_tm a.
Proof. intros. eapply deg_lc_aux; eauto. Qed.

Ltac dif := match goal with
  | |- context [if ?c then _ else _] => destruct c
  | H : context [if ?c then _ else _] |- _ => destruct c
  end.

(* ---------- free variables, substitution, close ---------- *)

Lemma fv_open_lower : forall a k u, fv_tm a [<=] fv_tm (open_tm_wrt_tm_rec k u a).
Proof. induction a; intros; simpl; try fsetdec;
  repeat match goal with H : forall k u, _ [<=] _ |- _ =>
     let h := fresh in pose proof (H k u) as h; pose proof (H (S k) u); clear H end;
  fsetdec.
Qed.

Lemma fv_open_upper : forall a k u, fv_tm (open_tm_wrt_tm_rec k u a) [<=] fv_tm a `union` fv_tm u.
Proof. induction a; intros; simpl; try fsetdec;
  try (vb_case; simpl; fsetdec);
  repeat match goal with H : forall k u, _ [<=] _ |- _ =>
     let h := fresh in pose proof (H k u) as h; pose proof (H (S k) u); clear H end;
  fsetdec.
Qed.

Lemma fv_erase : forall phi a, fv_tm (erase phi a) [<=] fv_tm a.
Proof. induction a; simpl; try destruct (q_leb psi phi); simpl; fsetdec. Qed.

Lemma open_irrel : forall a k x u v, x `notin` fv_tm (open_tm_wrt_tm_rec k (a_Var_f x) a) ->
  open_tm_wrt_tm_rec k u a = open_tm_wrt_tm_rec k v a.
Proof.
  induction a; intros; simpl in *; f_equal; eauto.
  vb_case; simpl in *; auto. fsetdec.
Qed.

Lemma subst_fresh : forall a u x, x `notin` fv_tm a -> subst_tm u x a = a.
Proof.
  induction a; intros; simpl in *; f_equal; auto.
  dif; subst; auto. fsetdec.
Qed.

Lemma subst_open : forall a u x v k, deg 0 u ->
  subst_tm u x (open_tm_wrt_tm_rec k v a) = open_tm_wrt_tm_rec k (subst_tm u x v) (subst_tm u x a).
Proof.
  induction a; intros; simpl in *; f_equal; auto.
  - vb_case; simpl; auto.
  - dif; simpl; auto. rewrite open_deg_id with (j := 0); auto with arith.
Qed.

Lemma subst_open_var : forall a u x y k, deg 0 u -> y <> x ->
  subst_tm u x (open_tm_wrt_tm_rec k (a_Var_f y) a) = open_tm_wrt_tm_rec k (a_Var_f y) (subst_tm u x a).
Proof.
  intros. rewrite subst_open; auto. simpl. dif; [contradiction | auto].
Qed.

Lemma subst_intro : forall a u x k, x `notin` fv_tm a ->
  open_tm_wrt_tm_rec k u a = subst_tm u x (open_tm_wrt_tm_rec k (a_Var_f x) a).
Proof.
  induction a; intros; simpl in *; f_equal; auto.
  - vb_case; simpl; auto. dif; congruence.
  - dif; subst; auto. fsetdec.
Qed.

Lemma deg_subst : forall a u x k, deg k a -> deg 0 u -> deg k (subst_tm u x a).
Proof.
  induction a; intros; simpl in *; intuition auto.
  dif; simpl; auto. eapply deg_mono; eauto with arith.
Qed.

Lemma open_close : forall a x k, deg k a ->
  open_tm_wrt_tm_rec k (a_Var_f x) (close_rec k x a) = a.
Proof.
  induction a; intros; simpl in *; intuition (f_equal; auto).
  - vb_case; auto; lia.
  - dif; simpl; subst; auto. vb_case; auto; lia.
Qed.

Lemma close_open : forall a x k, x `notin` fv_tm a -> deg (S k) a ->
  close_rec k x (open_tm_wrt_tm_rec k (a_Var_f x) a) = a.
Proof.
  induction a; intros; simpl in *; intuition (f_equal; auto).
  - vb_case; simpl; auto; try lia. dif; subst; congruence.
  - dif; subst; auto. fsetdec.
Qed.

Lemma fv_close : forall a x k, x `notin` fv_tm (close_rec k x a).
Proof.
  induction a; intros; simpl in *; auto.
  dif; simpl; auto.
Qed.

Lemma deg_close : forall a x k, deg k a -> deg (S k) (close_rec k x a).
Proof.
  induction a; intros; simpl in *; intuition auto.
  dif; simpl; auto.
Qed.

(* ---------- erasure ---------- *)

Lemma erase_open : forall phi a u k,
  erase phi (open_tm_wrt_tm_rec k u a) = open_tm_wrt_tm_rec k (erase phi u) (erase phi a).
Proof.
  induction a; intros; simpl in *; try (destruct (q_leb psi phi)); simpl; f_equal; auto.
  vb_case; auto.
Qed.

Lemma deg_erase : forall phi a k, deg k a -> deg k (erase phi a).
Proof. induction a; intros; simpl in *; try (destruct (q_leb psi phi)); simpl; intuition auto. Qed.

Lemma lc_erase : forall phi a, lc_tm a -> lc_tm (erase phi a).
Proof. intros. apply deg_lc. apply deg_erase. apply lc_deg; auto. Qed.

Lemma lc_open : forall a u, deg 1 a -> lc_tm u -> lc_tm (open_tm_wrt_tm a u).
Proof. intros. apply deg_lc. apply deg_open; auto. apply lc_deg; auto. Qed.

Lemma lc_body : forall a x, lc_tm (open_tm_wrt_tm a (a_Var_f x)) -> deg 1 a.
Proof. intros. eapply deg_open_inv. apply lc_deg. eauto. Qed.

(* ---------- parallel reduction ---------- *)

Inductive Par : tm -> tm -> Prop :=
 | P_TyUnit : Par a_TyUnit a_TyUnit
 | P_TmUnit : Par a_TmUnit a_TmUnit
 | P_Type : forall s, Par (a_Type s) (a_Type s)
 | P_Var : forall x, Par (a_Var_f x) (a_Var_f x)
 | P_Pi : forall L psi A B A' B', Par A A' ->
     (forall x, x `notin` L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     Par (a_Pi psi A B) (a_Pi psi A' B')
 | P_Abs : forall L psi A B A' B', Par A A' ->
     (forall x, x `notin` L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     Par (a_Abs psi A B) (a_Abs psi A' B')
 | P_App : forall a psi b a' b', Par a a' -> Par b b' -> Par (a_App a psi b) (a_App a' psi b')
 | P_Beta : forall L psi A a b A' a' b', Par A A' ->
     (forall x, x `notin` L -> Par (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x))) ->
     Par b b' ->
     Par (a_App (a_Abs psi A a) psi b) (open_tm_wrt_tm a' b')
 | P_Sum : forall A B A' B', Par A A' -> Par B B' -> Par (a_Sum A B) (a_Sum A' B')
 | P_Inj1 : forall a a', Par a a' -> Par (a_Inj1 a) (a_Inj1 a')
 | P_Inj2 : forall a a', Par a a' -> Par (a_Inj2 a) (a_Inj2 a')
 | P_Case : forall psi a b1 b2 a' b1' b2', Par a a' -> Par b1 b1' -> Par b2 b2' ->
     Par (a_Case psi a b1 b2) (a_Case psi a' b1' b2')
 | P_Case1 : forall psi a b1 b2 a' b1' b2', Par a a' -> Par b1 b1' -> Par b2 b2' ->
     Par (a_Case psi (a_Inj1 a) b1 b2) (a_App b1' psi a')
 | P_Case2 : forall psi a b1 b2 a' b1' b2', Par a a' -> Par b1 b1' -> Par b2 b2' ->
     Par (a_Case psi (a_Inj2 a) b1 b2) (a_App b2' psi a')
 | P_WSigma : forall L psi A B A' B', Par A A' ->
     (forall x, x `notin` L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     Par (a_WSigma psi A B) (a_WSigma psi A' B')
 | P_WPair : forall a psi b a' b', Par a a' -> Par b b' -> Par (a_WPair a psi b) (a_WPair a' psi b')
 | P_LetPair : forall L psi a B a' B', Par a a' ->
     (forall x, x `notin` L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     Par (a_LetPair psi a B) (a_LetPair psi a' B')
 | P_LetPairBeta : forall L psi a1 a2 B a1' a2' B', Par a1 a1' -> Par a2 a2' ->
     (forall x, x `notin` L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     Par (a_LetPair psi (a_WPair a1 psi a2) B) (a_App (open_tm_wrt_tm B' a1') q_Bot a2')
 | P_SSigma : forall L psi A B A' B', Par A A' ->
     (forall x, x `notin` L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     Par (a_SSigma psi A B) (a_SSigma psi A' B')
 | P_SPair : forall a psi b a' b', Par a a' -> Par b b' -> Par (a_SPair a psi b) (a_SPair a' psi b')
 | P_Proj1 : forall psi a a', Par a a' -> Par (a_Proj1 psi a) (a_Proj1 psi a')
 | P_Proj2 : forall psi a a', Par a a' -> Par (a_Proj2 psi a) (a_Proj2 psi a')
 | P_Proj1Beta : forall psi a1 a2 a1' a2', Par a1 a1' -> Par a2 a2' ->
     Par (a_Proj1 psi (a_SPair a1 psi a2)) a1'
 | P_Proj2Beta : forall psi a1 a2 a1' a2', Par a1 a1' -> Par a2 a2' ->
     Par (a_Proj2 psi (a_SPair a1 psi a2)) a2'.

Hint Constructors Par : core.

Lemma Par_deg : forall a b, Par a b -> deg 0 a /\ deg 0 b.
Proof.
  induction 1; simpl;
  repeat match goal with
  | H : forall x, x `notin` ?L -> _ /\ _ |- _ =>
      let y := fresh "y" in pick fresh y for L;
      destruct (H y ltac:(auto)); clear H
  end;
  unfold open_tm_wrt_tm in *;
  intuition eauto using deg_open_inv, deg_open.
Qed.

Lemma Par_lc1 : forall a b, Par a b -> deg 0 a.
Proof. apply Par_deg. Qed.
Lemma Par_lc2 : forall a b, Par a b -> deg 0 b.
Proof. apply Par_deg. Qed.

Lemma Par_refl : forall a, lc_tm a -> Par a a.
Proof. induction 1; eauto. Unshelve. all: exact {}. Qed.

Lemma Par_refl_deg : forall a, deg 0 a -> Par a a.
Proof. intros. apply Par_refl. apply deg_lc. auto. Qed.

Lemma Par_subst : forall a a' u u' x, Par a a' -> Par u u' ->
  Par (subst_tm u x a) (subst_tm u' x a').
Proof.
  intros a a' u u' x H Hu.
  pose proof (Par_lc1 _ _ Hu). pose proof (Par_lc2 _ _ Hu).
  induction H; simpl; unfold open_tm_wrt_tm in *;
    try (dif; auto);
    try (rewrite subst_open; auto);
    econstructor; eauto;
    try (match goal with |- forall y, y `notin` ?E -> _ => unify E (L `union` {{x}}) end;
         intros y Hy; unfold open_tm_wrt_tm; rewrite <- !subst_open_var; eauto; fsetdec).
Qed.

Lemma Par_rename : forall x y a b, x `notin` fv_tm a -> x `notin` fv_tm b ->
  Par (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x)) ->
  Par (open_tm_wrt_tm a (a_Var_f y)) (open_tm_wrt_tm b (a_Var_f y)).
Proof.
  intros. unfold open_tm_wrt_tm in *.
  rewrite (subst_intro a (a_Var_f y) x 0); auto.
  rewrite (subst_intro b (a_Var_f y) x 0); auto.
  apply Par_subst; auto.
Qed.

Lemma Par_open : forall L a b u u',
  (forall x, x `notin` L -> Par (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x))) ->
  Par u u' -> Par (open_tm_wrt_tm a u) (open_tm_wrt_tm b u').
Proof.
  intros. pick fresh x. unfold open_tm_wrt_tm in *.
  rewrite (subst_intro a u x 0); auto.
  rewrite (subst_intro b u' x 0); auto.
  apply Par_subst; auto.
Qed.

Lemma body_close : forall x a d, x `notin` fv_tm a ->
  Par (open_tm_wrt_tm a (a_Var_f x)) d ->
  forall y, y `notin` fv_tm a `union` {{x}} ->
  Par (open_tm_wrt_tm a (a_Var_f y)) (open_tm_wrt_tm (close_rec 0 x d) (a_Var_f y)).
Proof.
  intros. eapply Par_rename with (x := x); auto using fv_close.
  unfold open_tm_wrt_tm. rewrite open_close; auto. eapply Par_lc2; eauto.
Qed.

Lemma body_join : forall L1 L2 a a1 a2,
  (forall x, x `notin` L1 -> forall c, Par (open_tm_wrt_tm a (a_Var_f x)) c ->
      exists d, Par (open_tm_wrt_tm a1 (a_Var_f x)) d /\ Par c d) ->
  (forall x, x `notin` L2 -> Par (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a2 (a_Var_f x))) ->
  exists D L, (forall x, x `notin` L -> Par (open_tm_wrt_tm a1 (a_Var_f x)) (open_tm_wrt_tm D (a_Var_f x)))
    /\ (forall x, x `notin` L -> Par (open_tm_wrt_tm a2 (a_Var_f x)) (open_tm_wrt_tm D (a_Var_f x))).
Proof.
  intros L1 L2 a a1 a2 H H0. pick fresh x.
  destruct (H x ltac:(auto) _ (H0 x ltac:(auto))) as [d [Hd1 Hd2]].
  exists (close_rec 0 x d). exists (fv_tm a1 `union` fv_tm a2 `union` {{x}}).
  split; intros; apply body_close; auto.
Qed.

Lemma Par_Abs_inv : forall psi A a c, Par (a_Abs psi A a) c ->
  exists A' a' L, c = a_Abs psi A' a' /\ Par A A' /\
    (forall x, x `notin` L -> Par (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x))).
Proof. intros. inversion H; subst. eauto 6. Qed.

Lemma Par_Inj1_inv : forall a c, Par (a_Inj1 a) c -> exists a', c = a_Inj1 a' /\ Par a a'.
Proof. intros. inversion H; subst. eauto. Qed.

Lemma Par_Inj2_inv : forall a c, Par (a_Inj2 a) c -> exists a', c = a_Inj2 a' /\ Par a a'.
Proof. intros. inversion H; subst. eauto. Qed.

Lemma Par_SPair_inv : forall a psi b c, Par (a_SPair a psi b) c ->
  exists a' b', c = a_SPair a' psi b' /\ Par a a' /\ Par b b'.
Proof. intros. inversion H; subst. eauto. Qed.

Lemma Par_WPair_inv : forall a psi b c, Par (a_WPair a psi b) c ->
  exists a' b', c = a_WPair a' psi b' /\ Par a a' /\ Par b b'.
Proof. intros. inversion H; subst. eauto. Qed.

Ltac use_ih :=
  repeat match goal with
  | IH : forall c, Par ?t c -> exists d, _ /\ _, H : Par ?t ?c0 |- _ =>
      destruct (IH _ H) as [? [? ?]]; clear IH
  | IH : forall x, x `notin` ?L1 -> forall c, Par _ c -> exists d, _ /\ _,
    H : forall x, x `notin` ?L2 -> Par _ _ |- _ =>
      let D := fresh "D" in let LL := fresh "LL" in
      destruct (body_join _ _ _ _ _ IH H) as [D [LL [? ?]]]; clear IH
  end.


Ltac inv_ctor_par :=
  repeat match goal with
  | H : Par (a_Abs _ _ _) _ |- _ => inversion H; subst; clear H
  | H : Par (a_Inj1 _) _ |- _ => inversion H; subst; clear H
  | H : Par (a_Inj2 _) _ |- _ => inversion H; subst; clear H
  | H : Par (a_SPair _ _ _) _ |- _ => inversion H; subst; clear H
  | H : Par (a_WPair _ _ _) _ |- _ => inversion H; subst; clear H
  end.

Ltac use_ctor_ih :=
  repeat match goal with
  | IH : forall c, Par (a_Abs ?psi ?A ?a) c -> exists d, _ /\ _,
    HA : Par ?A ?A2,
    HB : forall x, x `notin` ?L -> Par (open_tm_wrt_tm ?a (a_Var_f x)) (open_tm_wrt_tm ?a2 (a_Var_f x)) |- _ =>
      destruct (IH (a_Abs psi A2 a2) (P_Abs L psi A a A2 a2 HA HB)) as [? [? ?]]; clear IH
  | IH : forall c, Par (a_Inj1 ?a) c -> exists d, _ /\ _, HA : Par ?a ?a2 |- _ =>
      destruct (IH (a_Inj1 a2) (P_Inj1 _ _ HA)) as [? [? ?]]; clear IH
  | IH : forall c, Par (a_Inj2 ?a) c -> exists d, _ /\ _, HA : Par ?a ?a2 |- _ =>
      destruct (IH (a_Inj2 a2) (P_Inj2 _ _ HA)) as [? [? ?]]; clear IH
  | IH : forall c, Par (a_SPair ?a ?psi ?b) c -> exists d, _ /\ _, HA : Par ?a ?a2, HB : Par ?b ?b2 |- _ =>
      destruct (IH (a_SPair a2 psi b2) (P_SPair _ _ _ _ _ HA HB)) as [? [? ?]]; clear IH
  | IH : forall c, Par (a_WPair ?a ?psi ?b) c -> exists d, _ /\ _, HA : Par ?a ?a2, HB : Par ?b ?b2 |- _ =>
      destruct (IH (a_WPair a2 psi b2) (P_WPair _ _ _ _ _ HA HB)) as [? [? ?]]; clear IH
  end.

Ltac use_ih2 :=
  repeat match goal with
  | IH : forall c, Par ?t c -> exists d, Par ?t' d /\ _, H : Par ?t ?c0 |- _ =>
      assert_fails (constr_eq c0 t');
      destruct (IH _ H) as [? [? ?]]; clear IH
  | IH : forall x, x `notin` ?L1 -> forall c, Par _ c -> exists d, Par (open_tm_wrt_tm ?a' _) d /\ _,
    H : forall x, x `notin` ?L2 -> Par _ (open_tm_wrt_tm ?a2 (a_Var_f x)) |- _ =>
      assert_fails (constr_eq a2 a');
      let D := fresh "D" in let LL := fresh "LL" in
      destruct (body_join _ _ _ _ _ IH H) as [D [LL [? ?]]]; clear IH
  end.

Ltac dia_tac1 := first [ eapply P_Beta | eapply P_Case1 | eapply P_Case2 | eapply P_LetPairBeta
                       | eapply P_Proj1Beta | eapply P_Proj2Beta | eapply Par_open
                       | (eapply P_App; [eapply Par_open | ]) | eapply P_App
                       | eassumption ].

Lemma Par_diamond : forall a b, Par a b -> forall c, Par a c -> exists d, Par b d /\ Par c d.
Proof.
  induction 1; intros c Hc; inversion Hc; subst;
    try (use_ih; eexists; split; econstructor; eauto; fail).
  all: clear Hc; use_ctor_ih; inv_ctor_par; use_ih2.
  all: try (eexists; split; dia_tac1; eauto using Par_refl_deg, Par_lc2; fail).
Qed.

(* ---------- multi-step reduction, confluence, joinability ---------- *)

Inductive Pars : tm -> tm -> Prop :=
 | Pars_refl : forall a, Pars a a
 | Pars_step : forall a b c, Par a b -> Pars b c -> Pars a c.

Hint Constructors Pars : core.

Lemma Pars_trans : forall a b c, Pars a b -> Pars b c -> Pars a c.
Proof. induction 1; eauto. Qed.

Lemma Pars_deg : forall a b, Pars a b -> deg 0 a -> deg 0 b.
Proof. induction 1; eauto using Par_lc2. Qed.

Lemma strip : forall a c, Pars a c -> forall b, Par a b -> exists d, Pars b d /\ Par c d.
Proof.
  induction 1; intros.
  - eauto.
  - destruct (Par_diamond _ _ H _ H1) as [e [He1 He2]].
    destruct (IHPars _ He1) as [d [Hd1 Hd2]]. eauto.
Qed.

Lemma confluence : forall a b, Pars a b -> forall c, Pars a c -> exists d, Pars b d /\ Pars c d.
Proof.
  induction 1; intros.
  - eauto.
  - destruct (strip _ _ H1 _ H) as [e [He1 He2]].
    destruct (IHPars _ He1) as [d [Hd1 Hd2]]. eauto.
Qed.

Definition joins a b := exists c, Pars a c /\ Pars b c.

Lemma joins_refl : forall a, joins a a.
Proof. intros. exists a. auto. Qed.

Lemma joins_sym : forall a b, joins a b -> joins b a.
Proof. intros a b [c [? ?]]. exists c. auto. Qed.

Lemma joins_trans : forall a b c, joins a b -> joins b c -> joins a c.
Proof.
  intros a b c [d1 [H1 H2]] [d2 [H3 H4]].
  destruct (confluence _ _ H2 _ H3) as [e [He1 He2]].
  exists e. split; eapply Pars_trans; eauto.
Qed.

Lemma Pars_cong1 : forall (F : tm -> tm), (forall a a', Par a a' -> Par (F a) (F a')) ->
  forall a a', Pars a a' -> Pars (F a) (F a').
Proof. induction 2; eauto. Qed.

Lemma Pars_cong2 : forall (F : tm -> tm -> tm),
  (forall a a' b b', Par a a' -> Par b b' -> Par (F a b) (F a' b')) ->
  forall a a' b b', Pars a a' -> Pars b b' -> deg 0 a -> deg 0 b -> Pars (F a b) (F a' b').
Proof.
  intros F HF a a' b b' Ha Hb Da Db.
  apply Pars_trans with (b := F a' b).
  - induction Ha; eauto. eapply Pars_step; [apply HF; eauto using Par_refl_deg | eauto using Par_lc2].
  - assert (deg 0 a') by eauto using Pars_deg.
    clear Ha Da. induction Hb; eauto. eapply Pars_step; [apply HF; eauto using Par_refl_deg | eauto using Par_lc2].
Qed.

Lemma Pars_cong3 : forall (F : tm -> tm -> tm -> tm),
  (forall a a' b b' c c', Par a a' -> Par b b' -> Par c c' -> Par (F a b c) (F a' b' c')) ->
  forall a a' b b' c c', Pars a a' -> Pars b b' -> Pars c c' -> deg 0 a -> deg 0 b -> deg 0 c ->
  Pars (F a b c) (F a' b' c').
Proof.
  intros F HF a a' b b' c c' Ha Hb Hc Da Db Dc.
  apply Pars_trans with (b := F a' b c).
  - induction Ha; eauto. eapply Pars_step; [apply HF; eauto using Par_refl_deg | eauto using Par_lc2].
  - assert (deg 0 a') by eauto using Pars_deg.
    apply Pars_cong2 with (F := F a'); auto.
    intros. apply HF; auto using Par_refl_deg.
Qed.

Lemma Pars_bind : forall (G : tm -> tm),
  (forall L B B', (forall x, x `notin` L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)))
     -> Par (G B) (G B')) ->
  forall c0 c, Pars c0 c -> forall x B, c0 = open_tm_wrt_tm B (a_Var_f x) -> x `notin` fv_tm B ->
  deg 1 B -> Pars (G B) (G (close_rec 0 x c)).
Proof.
  intros G HG c0 c H. induction H; intros; subst.
  - unfold open_tm_wrt_tm. rewrite close_open; auto.
  - assert (Hd : deg 0 b) by eauto using Par_lc2.
    eapply Pars_step.
    + apply HG with (L := fv_tm B `union` {{x}}). intros. apply body_close; eauto.
    + apply IHPars; auto using fv_close.
      * unfold open_tm_wrt_tm. rewrite open_close; auto.
      * apply deg_close; auto.
Qed.

Lemma joins_bind : forall (G : tm -> tm),
  (forall L B B', (forall x, x `notin` L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)))
     -> Par (G B) (G B')) ->
  forall L B1 B2, (forall x, x `notin` L -> joins (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))) ->
  deg 1 B1 -> deg 1 B2 -> joins (G B1) (G B2).
Proof.
  intros G HG L B1 B2 H D1 D2. pick fresh x.
  destruct (H x ltac:(auto)) as [c [Hc1 Hc2]].
  exists (G (close_rec 0 x c)).
  split; [apply Pars_bind with (c0 := open_tm_wrt_tm B1 (a_Var_f x)) | apply Pars_bind with (c0 := open_tm_wrt_tm B2 (a_Var_f x))]; auto.
Qed.

Lemma joins_cong1 : forall (F : tm -> tm), (forall a a', Par a a' -> Par (F a) (F a')) ->
  forall a a', joins a a' -> joins (F a) (F a').
Proof. intros F HF a a' [c [H1 H2]]. exists (F c). split; apply Pars_cong1; auto. Qed.

Lemma joins_cong2 : forall (F : tm -> tm -> tm),
  (forall a a' b b', Par a a' -> Par b b' -> Par (F a b) (F a' b')) ->
  forall a a' b b', joins a a' -> joins b b' -> deg 0 a -> deg 0 b -> deg 0 a' -> deg 0 b' ->
  joins (F a b) (F a' b').
Proof.
  intros F HF a a' b b' [c [H1 H2]] [d [H3 H4]] ? ? ? ?.
  exists (F c d). split; apply Pars_cong2; auto.
Qed.

Lemma joins_cong3 : forall (F : tm -> tm -> tm -> tm),
  (forall a a' b b' c c', Par a a' -> Par b b' -> Par c c' -> Par (F a b c) (F a' b' c')) ->
  forall a a' b b' c c', joins a a' -> joins b b' -> joins c c' ->
  deg 0 a -> deg 0 b -> deg 0 c -> deg 0 a' -> deg 0 b' -> deg 0 c' ->
  joins (F a b c) (F a' b' c').
Proof.
  intros F HF a a' b b' c c' [d1 [H1 H2]] [d2 [H3 H4]] [d3 [H5 H6]] ? ? ? ? ? ?.
  exists (F d1 d2 d3). split; apply Pars_cong3; auto.
Qed.

Lemma Pars_subst : forall t t' u u' x, Pars t t' -> Pars u u' -> deg 0 t -> deg 0 u ->
  Pars (subst_tm u x t) (subst_tm u' x t').
Proof.
  intros t t' u u' x Ht Hu Dt Du.
  apply Pars_trans with (b := subst_tm u x t').
  - induction Ht; eauto.
    eapply Pars_step; [ apply Par_subst; eauto using Par_refl_deg | eauto using Par_lc2 ].
  - assert (deg 0 t') by eauto using Pars_deg. clear Ht Dt.
    induction Hu; eauto.
    eapply Pars_step; [ apply Par_subst; eauto using Par_refl_deg | eauto using Par_lc2 ].
Qed.

Lemma Pars_open : forall L B D u u',
  (forall x, x `notin` L -> Pars (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm D (a_Var_f x))) ->
  Pars u u' -> deg 1 B -> deg 0 u -> Pars (open_tm_wrt_tm B u) (open_tm_wrt_tm D u').
Proof.
  intros. pick fresh x. unfold open_tm_wrt_tm in *.
  rewrite (subst_intro B u x 0); auto.
  rewrite (subst_intro D u' x 0); auto.
  apply Pars_subst; auto. apply deg_open; simpl; auto.
Qed.

(* inversion of multi-step reduction on type formers *)


Lemma Pars_Pi_inv : forall psi A B c, Pars (a_Pi psi A B) c ->
  exists A' B' L, c = a_Pi psi A' B' /\ Pars A A' /\
    (forall x, x `notin` L -> Pars (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))).
Proof.
  intros psi A B c H. remember (a_Pi psi A B) as t. generalize dependent B. generalize dependent A.
  induction H; intros; subst.
  - exists A, B, {}. auto.
  - inversion H; subst.
    destruct (IHPars _ _ (Logic.eq_refl _)) as [A2 [B2 [L2 [? [? ?]]]]]. subst.
    exists A2, B2, (L `union` L2). repeat split; eauto.
Qed.

Lemma Pars_WSigma_inv : forall psi A B c, Pars (a_WSigma psi A B) c ->
  exists A' B' L, c = a_WSigma psi A' B' /\ Pars A A' /\
    (forall x, x `notin` L -> Pars (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))).
Proof.
  intros psi A B c H. remember (a_WSigma psi A B) as t. generalize dependent B. generalize dependent A.
  induction H; intros; subst.
  - exists A, B, {}. auto.
  - inversion H; subst.
    destruct (IHPars _ _ (Logic.eq_refl _)) as [A2 [B2 [L2 [? [? ?]]]]]. subst.
    exists A2, B2, (L `union` L2). repeat split; eauto.
Qed.

Lemma Pars_SSigma_inv : forall psi A B c, Pars (a_SSigma psi A B) c ->
  exists A' B' L, c = a_SSigma psi A' B' /\ Pars A A' /\
    (forall x, x `notin` L -> Pars (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))).
Proof.
  intros psi A B c H. remember (a_SSigma psi A B) as t. generalize dependent B. generalize dependent A.
  induction H; intros; subst.
  - exists A, B, {}. auto.
  - inversion H; subst.
    destruct (IHPars _ _ (Logic.eq_refl _)) as [A2 [B2 [L2 [? [? ?]]]]]. subst.
    exists A2, B2, (L `union` L2). repeat split; eauto.
Qed.

Lemma Pars_Sum_inv : forall A B c, Pars (a_Sum A B) c ->
  exists A' B', c = a_Sum A' B' /\ Pars A A' /\ Pars B B'.
Proof.
  intros A B c H. remember (a_Sum A B) as t. generalize dependent B. generalize dependent A.
  induction H; intros; subst.
  - eauto.
  - inversion H; subst.
    destruct (IHPars _ _ (Logic.eq_refl _)) as [A2 [B2 [? [? ?]]]]. subst. exists A2, B2; repeat split; eauto.
Qed.

(* value heads *)

Inductive vh : Set :=
 | VType (s:sort) | VUnit | VPi (psi:grade) | VWS (psi:grade) | VSS (psi:grade) | VSum.

Definition vhead (t:tm) : option vh :=
  match t with
  | a_Type s => Some (VType s)
  | a_TyUnit => Some VUnit
  | a_Pi psi _ _ => Some (VPi psi)
  | a_WSigma psi _ _ => Some (VWS psi)
  | a_SSigma psi _ _ => Some (VSS psi)
  | a_Sum _ _ => Some VSum
  | _ => None
  end.

Lemma Par_vhead : forall a b h, Par a b -> vhead a = Some h -> vhead b = Some h.
Proof. intros. destruct H; simpl in *; congruence. Qed.

Lemma Pars_vhead : forall a b h, Pars a b -> vhead a = Some h -> vhead b = Some h.
Proof. induction 1; eauto using Par_vhead. Qed.

Lemma vhead_erase : forall phi a, vhead (erase phi a) = vhead a.
Proof. destruct a; reflexivity. Qed.

Lemma joins_vhead : forall a b h1 h2, joins a b -> vhead a = Some h1 -> vhead b = Some h2 -> h1 = h2.
Proof.
  intros a b h1 h2 [c [H1 H2]] E1 E2.
  pose proof (Pars_vhead _ _ _ H1 E1). pose proof (Pars_vhead _ _ _ H2 E2). congruence.
Qed.

(* ---------- grades, visibility and erasure ---------- *)

Lemma Bot_leq : forall phi, q_Bot <= phi.
Proof. intros. apply leq_meet. rewrite meet_comm. apply meet_Bot_r. Qed.

Definition fvok (P:econtext) (phi:grade) (t:tm) :=
  forall y psi, binds y psi P -> ~ (psi <= phi) -> y `notin` fv_tm (erase phi t).

Definition Vis P phi t := lc_tm t /\ fvok P phi t.

Lemma fvok_body : forall L P phi psi B,
  (forall x, x `notin` L -> fvok (x ~ psi ++ P) phi (open_tm_wrt_tm B (a_Var_f x))) ->
  fvok P phi B.
Proof.
  intros L P phi psi B H y psi' Hb Hn.
  pick fresh x for (L `union` {{y}}).
  assert (Hb' : binds y psi' (x ~ psi ++ P)) by (unfold binds in *; simpl; auto).
  specialize (H x ltac:(auto) y psi' Hb' Hn).
  unfold open_tm_wrt_tm in H. rewrite erase_open in H.
  pose proof (fv_open_lower (erase phi B) 0 (erase phi (a_Var_f x))). fsetdec.
Qed.

Lemma lc_body_all : forall L B, (forall x, x `notin` L -> lc_tm (open_tm_wrt_tm B (a_Var_f x))) ->
  forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x)).
Proof.
  intros. pick fresh y for L. apply lc_open; [eapply lc_body; eauto | constructor].
Qed.

Lemma deg_body : forall L B, (forall x, x `notin` L -> lc_tm (open_tm_wrt_tm B (a_Var_f x))) -> deg 1 B.
Proof. intros. pick fresh y for L. eapply lc_body; eauto. Qed.

Ltac fvok_tac :=
  let y := fresh "y" in let ps := fresh "ps" in let Hb := fresh "Hb" in let Hn := fresh "Hn" in
  unfold fvok in *; intros y ps Hb Hn; simpl;
  repeat match goal with
  | H : forall y psi, binds y psi ?P -> _ -> _ `notin` _ |- _ => specialize (H y ps Hb Hn)
  | H : _ -> forall y psi, binds y psi ?P -> _ -> _ `notin` _ |- _ =>
      let h := fresh in assert (h := fun z => H z y ps Hb Hn); clear H
  end;
  repeat dif; simpl; try fsetdec;
  repeat match goal with
  | H : is_true ?b -> _ `notin` _ |- _ => specialize (H ltac:(auto))
  end; fsetdec.

Scheme Grade_mut := Induction for Grade Sort Prop
  with CGrade_mut := Induction for CGrade Sort Prop.
Combined Scheme Grade_CGrade_mut from Grade_mut, CGrade_mut.

Lemma Grade_Vis_mut :
  (forall P phi a, Grade P phi a -> Vis P phi a) /\
  (forall P phi psi0 a, CGrade P phi psi0 a -> lc_tm a /\ (psi0 <= phi -> fvok P phi a)).
Proof.
  apply Grade_CGrade_mut; intros; unfold Vis in *;
  repeat match goal with
  | H : forall x, x `notin` ?L -> _ /\ _ |- _ =>
      let h1 := fresh in let h2 := fresh in
      assert (h1 := fun x Hx => proj1 (H x Hx)); assert (h2 := fun x Hx => proj2 (H x Hx));
      clear H;
      pose proof (lc_body_all _ _ h1); clear h1;
      pose proof (fvok_body _ _ _ _ _ h2); clear h2
  | H : _ /\ _ |- _ => destruct H
  end;
  try (split; [constructor; auto | ]).
  all: try (fvok_tac; fail).
  all: try (split; auto; fail).
  all: try (intros; exfalso; auto; fail).
  - (* Var *)
    unfold fvok; intros y ps Hb Hn; simpl.
    destruct (y == x); subst; auto.
    assert (ps = psi0) by (eapply binds_unique; eauto). subst. contradiction.
  - split; [auto | intros; contradiction].
Qed.

Lemma Grade_Vis : forall P phi a, Grade P phi a -> Vis P phi a.
Proof. apply Grade_Vis_mut. Qed.


Lemma Grade_lc : forall P phi a, Grade P phi a -> lc_tm a.
Proof. apply Grade_Vis. Qed.

Lemma erase_refl : forall phi a, lc_tm a -> Par (erase phi a) (erase phi a).
Proof. intros. apply Par_refl. apply lc_erase. auto. Qed.

Lemma erase_body_refl : forall phi a x, deg 1 a ->
  Par (open_tm_wrt_tm (erase phi a) (a_Var_f x)) (open_tm_wrt_tm (erase phi a) (a_Var_f x)).
Proof. intros. apply Par_refl_deg. apply deg_open; simpl; auto. apply deg_erase; auto. Qed.

Lemma not_leq : forall psi phi, q_leb psi phi = false -> ~ (psi <= phi).
Proof. intros psi phi H H1. unfold is_true in H1. congruence. Qed.

Lemma invisible_body : forall L P phi psi a u v,
  (forall x, x `notin` L -> Grade (x ~ psi ++ P) phi (open_tm_wrt_tm a (a_Var_f x))) ->
  ~ (psi <= phi) ->
  open_tm_wrt_tm (erase phi a) u = open_tm_wrt_tm (erase phi a) v.
Proof.
  intros. pick fresh x for L.
  destruct (Grade_Vis _ _ _ (H x ltac:(auto))) as [_ Hf].
  assert (Hb : binds x psi (x ~ psi ++ P)) by (unfold binds; simpl; auto).
  specialize (Hf x psi Hb H0).
  unfold open_tm_wrt_tm in *. rewrite erase_open in Hf. simpl in Hf.
  eapply open_irrel; eauto.
Qed.

Lemma Step_Par : forall a b, Step a b -> forall P phi, Grade P phi a -> Par (erase phi a) (erase phi b).
Proof.
  induction 1; intros P phi HG; inversion HG; subst; simpl.
  - (* AppCong *)
    apply P_App; eauto. dif; auto using erase_refl.
  - (* Beta *)
    match goal with H : Grade _ _ (a_Abs _ _ _) |- _ => inversion H; subst end.
    match goal with H : lc_tm (a_Abs _ _ _) |- _ => inversion H; subst end.
    assert (Da : deg 1 a) by (apply (lc_body _ (fresh nil)); auto).
    unfold open_tm_wrt_tm. rewrite erase_open. fold (open_tm_wrt_tm (erase phi a) (erase phi b)).
    case_eq (q_leb psi phi); intro E.
    + apply P_Beta with (L := {}) (A' := a_TmUnit); auto using erase_refl, erase_body_refl.
    + erewrite (invisible_body _ _ _ _ a (erase phi b) a_TmUnit); eauto using not_leq.
      apply P_Beta with (L := {}) (A' := a_TmUnit); auto using erase_body_refl.
  - (* CaseCong *)
    apply P_Case; eauto using erase_refl.
  - (* Case1Beta *)
    match goal with H : is_true (q_leb _ _) |- _ => rewrite H end.
    apply P_Case1 with (b2' := erase phi b2); auto using erase_refl.
  - (* Case2Beta *)
    match goal with H : is_true (q_leb _ _) |- _ => rewrite H end.
    apply P_Case2 with (b1' := erase phi b1); auto using erase_refl.
  - apply P_Proj1; eauto.
  - apply P_Proj2; eauto.
  - (* Proj1Beta *)
    match goal with H : is_true (q_leb _ _) |- _ => rewrite H end.
    apply P_Proj1Beta with (a2' := erase phi a2); auto using erase_refl.
  - (* Proj2Beta *)
    apply P_Proj2Beta with (a1' := if q_leb psi phi then erase phi a1 else a_TmUnit);
      auto using erase_refl. dif; auto using erase_refl.
  - (* LetPairCong *)
    match goal with H : lc_tm (a_LetPair _ _ _) |- _ => inversion H; subst end.
    assert (Db : deg 1 b) by (apply (lc_body _ (fresh nil)); auto).
    apply P_LetPair with (L := {}); eauto using erase_body_refl.
  - (* LetPairBeta *)
    match goal with H : lc_tm (a_LetPair _ _ _) |- _ => inversion H; subst end.
    assert (Db : deg 1 b) by (apply (lc_body _ (fresh nil)); auto).
    rewrite (Bot_leq phi).
    unfold open_tm_wrt_tm. rewrite erase_open. fold (open_tm_wrt_tm (erase phi b) (erase phi a1)).
    case_eq (q_leb psi phi); intro E.
    + apply P_LetPairBeta with (L := {}); auto using erase_refl, erase_body_refl.
    + erewrite (invisible_body _ _ _ _ b (erase phi a1) a_TmUnit); eauto using not_leq.
      apply P_LetPairBeta with (L := {}); auto using erase_refl, erase_body_refl.
Qed.

(* ---------- definitional equality implies joinability of erasures ---------- *)

Lemma lc_erase_deg : forall phi a, lc_tm a -> deg 0 (erase phi a).
Proof. intros. apply lc_deg. apply lc_erase. auto. Qed.

Lemma deg_erase_body : forall phi L B, (forall x, x `notin` L -> lc_tm (open_tm_wrt_tm B (a_Var_f x))) ->
  deg 1 (erase phi B).
Proof. intros. apply deg_erase. eapply deg_body; eauto. Qed.

Lemma erase_open_var : forall phi B x,
  erase phi (open_tm_wrt_tm B (a_Var_f x)) = open_tm_wrt_tm (erase phi B) (a_Var_f x).
Proof. intros. unfold open_tm_wrt_tm. rewrite erase_open. reflexivity. Qed.

Lemma joins_body_erase : forall phi L B1 B2,
  (forall x, x `notin` L -> joins (erase phi (open_tm_wrt_tm B1 (a_Var_f x))) (erase phi (open_tm_wrt_tm B2 (a_Var_f x)))) ->
  forall x, x `notin` L -> joins (open_tm_wrt_tm (erase phi B1) (a_Var_f x)) (open_tm_wrt_tm (erase phi B2) (a_Var_f x)).
Proof. intros. rewrite <- !erase_open_var. auto. Qed.

Lemma fvok_open : forall P phi B a, fvok P phi B -> fvok P phi a -> fvok P phi (open_tm_wrt_tm B a).
Proof.
  unfold fvok. intros. unfold open_tm_wrt_tm. rewrite erase_open.
  pose proof (fv_open_upper (erase phi B) 0 (erase phi a)).
  specialize (H y psi H1 H2). specialize (H0 y psi H1 H2). fsetdec.
Qed.

Lemma joins_K : forall (K : tm -> tm -> tm),
  (forall L A A' B B', Par A A' ->
     (forall x, x `notin` L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     Par (K A B) (K A' B')) ->
  forall L A1 A2 B1 B2, joins A1 A2 ->
  (forall x, x `notin` L -> joins (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))) ->
  deg 0 A1 -> deg 0 A2 -> deg 1 B1 -> deg 1 B2 -> joins (K A1 B1) (K A2 B2).
Proof.
  intros K HK L A1 A2 B1 B2 HA HB D1 D2 D3 D4.
  apply joins_trans with (b := K A2 B1).
  - apply joins_cong1 with (F := fun A => K A B1); auto.
    intros. apply HK with (L := {}); auto.
    intros. apply Par_refl_deg. apply deg_open; simpl; auto.
  - apply joins_bind with (G := K A2) (L := L); auto.
    intros. apply HK with (L := L0); auto using Par_refl_deg.
Qed.

Lemma joins_Pi_fst : forall psi A1 B1 A2 B2, joins (a_Pi psi A1 B1) (a_Pi psi A2 B2) -> joins A1 A2.
Proof.
  intros psi A1 B1 A2 B2 [c [H1 H2]].
  destruct (Pars_Pi_inv _ _ _ _ H1) as [A1' [B1' [L1 [E1 [HA1 HB1]]]]].
  destruct (Pars_Pi_inv _ _ _ _ H2) as [A2' [B2' [L2 [E2 [HA2 HB2]]]]].
  subst. inversion E2; subst. exists A2'. auto.
Qed.

Lemma joins_Pi_snd : forall psi A1 B1 A2 B2 u1 u2,
  joins (a_Pi psi A1 B1) (a_Pi psi A2 B2) -> joins u1 u2 ->
  deg 1 B1 -> deg 1 B2 -> deg 0 u1 -> deg 0 u2 ->
  joins (open_tm_wrt_tm B1 u1) (open_tm_wrt_tm B2 u2).
Proof.
  intros psi A1 B1 A2 B2 u1 u2 [c [H1 H2]] [e [He1 He2]] ? ? ? ?.
  destruct (Pars_Pi_inv _ _ _ _ H1) as [A1' [B1' [L1 [E1 [HA1 HB1]]]]].
  destruct (Pars_Pi_inv _ _ _ _ H2) as [A2' [B2' [L2 [E2 [HA2 HB2]]]]].
  subst. inversion E2; subst.
  exists (open_tm_wrt_tm B2' e).
  split; [apply Pars_open with (L := L1) | apply Pars_open with (L := L2)]; auto.
Qed.

Lemma joins_WSigma_fst : forall psi A1 B1 A2 B2, joins (a_WSigma psi A1 B1) (a_WSigma psi A2 B2) -> joins A1 A2.
Proof.
  intros psi A1 B1 A2 B2 [c [H1 H2]].
  destruct (Pars_WSigma_inv _ _ _ _ H1) as [A1' [B1' [L1 [E1 [HA1 HB1]]]]].
  destruct (Pars_WSigma_inv _ _ _ _ H2) as [A2' [B2' [L2 [E2 [HA2 HB2]]]]].
  subst. inversion E2; subst. exists A2'. auto.
Qed.

Lemma joins_WSigma_snd : forall psi A1 B1 A2 B2 u1 u2,
  joins (a_WSigma psi A1 B1) (a_WSigma psi A2 B2) -> joins u1 u2 ->
  deg 1 B1 -> deg 1 B2 -> deg 0 u1 -> deg 0 u2 ->
  joins (open_tm_wrt_tm B1 u1) (open_tm_wrt_tm B2 u2).
Proof.
  intros psi A1 B1 A2 B2 u1 u2 [c [H1 H2]] [e [He1 He2]] ? ? ? ?.
  destruct (Pars_WSigma_inv _ _ _ _ H1) as [A1' [B1' [L1 [E1 [HA1 HB1]]]]].
  destruct (Pars_WSigma_inv _ _ _ _ H2) as [A2' [B2' [L2 [E2 [HA2 HB2]]]]].
  subst. inversion E2; subst.
  exists (open_tm_wrt_tm B2' e).
  split; [apply Pars_open with (L := L1) | apply Pars_open with (L := L2)]; auto.
Qed.

Lemma joins_SSigma_fst : forall psi A1 B1 A2 B2, joins (a_SSigma psi A1 B1) (a_SSigma psi A2 B2) -> joins A1 A2.
Proof.
  intros psi A1 B1 A2 B2 [c [H1 H2]].
  destruct (Pars_SSigma_inv _ _ _ _ H1) as [A1' [B1' [L1 [E1 [HA1 HB1]]]]].
  destruct (Pars_SSigma_inv _ _ _ _ H2) as [A2' [B2' [L2 [E2 [HA2 HB2]]]]].
  subst. inversion E2; subst. exists A2'. auto.
Qed.

Lemma joins_SSigma_snd : forall psi A1 B1 A2 B2 u1 u2,
  joins (a_SSigma psi A1 B1) (a_SSigma psi A2 B2) -> joins u1 u2 ->
  deg 1 B1 -> deg 1 B2 -> deg 0 u1 -> deg 0 u2 ->
  joins (open_tm_wrt_tm B1 u1) (open_tm_wrt_tm B2 u2).
Proof.
  intros psi A1 B1 A2 B2 u1 u2 [c [H1 H2]] [e [He1 He2]] ? ? ? ?.
  destruct (Pars_SSigma_inv _ _ _ _ H1) as [A1' [B1' [L1 [E1 [HA1 HB1]]]]].
  destruct (Pars_SSigma_inv _ _ _ _ H2) as [A2' [B2' [L2 [E2 [HA2 HB2]]]]].
  subst. inversion E2; subst.
  exists (open_tm_wrt_tm B2' e).
  split; [apply Pars_open with (L := L1) | apply Pars_open with (L := L2)]; auto.
Qed.

Lemma joins_Sum_inv : forall A1 B1 A2 B2, joins (a_Sum A1 B1) (a_Sum A2 B2) -> joins A1 A2 /\ joins B1 B2.
Proof.
  intros A1 B1 A2 B2 [c [H1 H2]].
  destruct (Pars_Sum_inv _ _ _ H1) as [A1' [B1' [E1 [HA1 HB1]]]].
  destruct (Pars_Sum_inv _ _ _ H2) as [A2' [B2' [E2 [HA2 HB2]]]].
  subst. inversion E2; subst. split; [exists A2' | exists B2']; auto.
Qed.

Definition Inv P phi a b := Vis P phi a /\ Vis P phi b /\ joins (erase phi a) (erase phi b).

Scheme DefEq_mut := Induction for DefEq Sort Prop
  with CDefEq_mut := Induction for CDefEq Sort Prop.
Combined Scheme DefEq_CDefEq_mut from DefEq_mut, CDefEq_mut.

Ltac inv_pre :=
  unfold Inv, Vis in *;
  repeat match goal with
  | H : forall x, x `notin` ?L -> (lc_tm _ /\ _) /\ (lc_tm _ /\ _) /\ joins _ _ |- _ =>
      let h1 := fresh "lcB" in let h2 := fresh "fvB" in let h3 := fresh "lcB" in
      let h4 := fresh "fvB" in let h5 := fresh "jB" in
      assert (h1 := fun x Hx => proj1 (proj1 (H x Hx)));
      assert (h2 := fun x Hx => proj2 (proj1 (H x Hx)));
      assert (h3 := fun x Hx => proj1 (proj1 (proj2 (H x Hx))));
      assert (h4 := fun x Hx => proj2 (proj1 (proj2 (H x Hx))));
      assert (h5 := joins_body_erase _ _ _ _ (fun x Hx => proj2 (proj2 (H x Hx))));
      clear H;
      pose proof (lc_body_all _ _ h1); pose proof (lc_body_all _ _ h3);
      pose proof (deg_body _ _ h1); pose proof (deg_body _ _ h3);
      pose proof (fvok_body _ _ _ _ _ h2); pose proof (fvok_body _ _ _ _ _ h4)
  | H : ?X -> _ /\ _ |- _ =>
      let h1 := fresh in let h2 := fresh in
      assert (h1 := fun hx : X => proj1 (H hx)); assert (h2 := fun hx : X => proj2 (H hx)); clear H
  | H : _ /\ _ |- _ => destruct H
  end.

Ltac fvok_tac2 :=
  let y := fresh "y" in let ps := fresh "ps" in let Hb := fresh "Hb" in let Hn := fresh "Hn" in
  unfold fvok in *; intros y ps Hb Hn; simpl;
  repeat match goal with
  | H : forall y psi, binds y psi ?P -> _ -> _ `notin` _ |- _ => specialize (H y ps Hb Hn)
  | H : _ -> forall y psi, binds y psi ?P -> _ -> _ `notin` _ |- _ =>
      let h := fresh in assert (h := fun z => H z y ps Hb Hn); clear H
  end;
  simpl in *;
  repeat dif; simpl in *; try fsetdec;
  repeat match goal with
  | H : is_true ?b -> _ `notin` _ |- _ => specialize (H ltac:(auto))
  end; fsetdec.

Ltac lc_inv :=
  repeat match goal with
  | H : lc_tm (a_Pi _ _ _) |- _ => inversion H; subst; clear H
  | H : lc_tm (a_WSigma _ _ _) |- _ => inversion H; subst; clear H
  | H : lc_tm (a_SSigma _ _ _) |- _ => inversion H; subst; clear H
  | H : lc_tm (a_Sum _ _) |- _ => inversion H; subst; clear H
  end.


Lemma deg_erase_all : forall phi B, (forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x))) -> deg 1 (erase phi B).
Proof. intros. apply deg_erase. apply (lc_body _ (fresh nil)); auto. Qed.

Ltac grade_vis :=
  repeat match goal with
  | H : Grade _ _ _ |- _ => destruct (Grade_Vis _ _ _ H); clear H
  end.

Ltac spec_true :=
  repeat match goal with
  | H : is_true ?b -> _, E : ?b = true |- _ => specialize (H E)
  end.

Ltac auto_deg :=
  try (intros; econstructor; eauto; fail);
  eauto using lc_erase_deg, deg_erase, joins_refl, deg_erase_all;
  simpl; auto.

Ltac fin_inv :=
  split; [split | split; [split | ]];
  [ solve [assumption | constructor; eauto] | fvok_tac2 | solve [assumption | constructor; eauto] | fvok_tac2 | simpl ].

Ltac fin_snd :=
  split; [split | split; [split | ]];
  [ apply lc_open; auto; apply (lc_body _ (fresh nil)); auto
  | apply fvok_open; [fvok_tac2 | auto]
  | apply lc_open; auto; apply (lc_body _ (fresh nil)); auto
  | apply fvok_open; [fvok_tac2 | auto]
  | unfold open_tm_wrt_tm; rewrite !erase_open;
    simpl in * ].
Lemma DefEq_Inv_mut :
  (forall P phi a b, DefEq P phi a b -> Inv P phi a b) /\
  (forall P phi psi0 a b, CDefEq P phi psi0 a b -> lc_tm a /\ lc_tm b /\ (psi0 <= phi -> Inv P phi a b)).
Proof.
  apply DefEq_CDefEq_mut; intros.
  - (* Refl *) grade_vis; inv_pre; repeat split; auto using joins_refl.
  - (* Trans *) inv_pre; repeat split; auto. eapply joins_trans; eauto.
  - (* Sym *) inv_pre; repeat split; auto. apply joins_sym; auto.
  - (* Beta *)
    assert (Par (erase psi a) (erase psi b)) by (eapply Step_Par; eauto).
    grade_vis; inv_pre; repeat split; auto. exists (erase psi b); split; eauto.
  - (* Pi *)
    inv_pre; fin_inv; apply joins_K with (L := L); auto_deg.
  - (* Abs *)
    inv_pre; fin_inv; apply joins_K with (L := L); auto_deg; apply joins_refl.
  - (* App *)
    inv_pre; fin_inv; destruct (q_leb psi0 psi) eqn:E; spec_true;
    apply joins_cong2 with (F := fun a b => a_App a psi0 b); auto_deg; apply joins_refl.
  - (* PiFst *)
    inv_pre; lc_inv; fin_inv; simpl in *; eapply joins_Pi_fst; eauto.
  - (* PiSnd *)
    inv_pre; lc_inv; fin_snd; eapply joins_Pi_snd; eauto; auto_deg.
  - (* WSigma *)
    inv_pre; fin_inv; apply joins_K with (L := L); auto_deg.
  - (* WSigmaFst *)
    inv_pre; lc_inv; fin_inv; simpl in *; eapply joins_WSigma_fst; eauto.
  - (* WSigmaSnd *)
    grade_vis; inv_pre; lc_inv; fin_snd; eapply joins_WSigma_snd; eauto using joins_refl; auto_deg.
  - (* WPair *)
    inv_pre; fin_inv; destruct (q_leb psi0 psi) eqn:E; spec_true;
    apply joins_cong2 with (F := fun a b => a_WPair a psi0 b); auto_deg; apply joins_refl.
  - (* LetPair *)
    inv_pre; fin_inv; apply joins_K with (L := L); auto_deg.
  - (* SSigma *)
    inv_pre; fin_inv; apply joins_K with (L := L); auto_deg.
  - (* SSigmaFst *)
    inv_pre; lc_inv; fin_inv; simpl in *; eapply joins_SSigma_fst; eauto.
  - (* SSigmaSnd *)
    inv_pre; lc_inv; fin_snd; eapply joins_SSigma_snd; eauto; auto_deg.
  - (* SPair *)
    inv_pre; fin_inv; destruct (q_leb psi0 psi) eqn:E; spec_true;
    apply joins_cong2 with (F := fun a b => a_SPair a psi0 b); auto_deg; apply joins_refl.
  - (* Proj1 *)
    inv_pre; fin_inv; apply joins_cong1 with (F := a_Proj1 psi0); auto.
  - (* Proj2 *)
    inv_pre; fin_inv; apply joins_cong1 with (F := a_Proj2 psi0); auto.
  - (* Sum *)
    inv_pre; fin_inv; apply joins_cong2 with (F := a_Sum); auto_deg.
  - (* SumFst *)
    inv_pre; lc_inv; fin_inv; simpl in *; match goal with H : joins (a_Sum _ _) (a_Sum _ _) |- _ => apply (proj1 (joins_Sum_inv _ _ _ _ H)) end.
  - (* SumSnd *)
    inv_pre; lc_inv; fin_inv; simpl in *; match goal with H : joins (a_Sum _ _) (a_Sum _ _) |- _ => apply (proj2 (joins_Sum_inv _ _ _ _ H)) end.
  - (* Inj1 *)
    inv_pre; fin_inv; apply joins_cong1 with (F := a_Inj1); auto.
  - (* Inj2 *)
    inv_pre; fin_inv; apply joins_cong1 with (F := a_Inj2); auto.
  - (* Case *)
    inv_pre; fin_inv; apply joins_cong3 with (F := a_Case psi0); auto_deg.
  - (* TyUnit *) unfold Inv, Vis, fvok; repeat split; auto using joins_refl, lc_a_TyUnit.
  - (* TmUnit *) unfold Inv, Vis, fvok; repeat split; auto using joins_refl, lc_a_TmUnit.
  - (* SubstIrrel *)
    match goal with Hn : ~ (psi <= phi) |- _ => rename Hn into Hnl end.
    match goal with H : forall x, x `notin` L -> Inv _ _ _ _ |- _ => rename H into HI end.
    unfold Inv, Vis in *.
    pick fresh x for (L `union` fv_tm b1 `union` fv_tm b2).
    destruct (HI x ltac:(auto)) as [[Hl1 Hf1] [[Hl2 Hf2] Hj]].
    assert (Hb : binds x psi (x ~ psi ++ P)) by (unfold binds; simpl; auto).
    assert (E1 : erase phi (open_tm_wrt_tm b1 a1) = erase phi (open_tm_wrt_tm b1 (a_Var_f x))).
    { pose proof (Hf1 x psi Hb Hnl) as Hx. unfold open_tm_wrt_tm in *.
      rewrite !erase_open in *. simpl in *. eapply open_irrel; eauto. }
    assert (E2 : erase phi (open_tm_wrt_tm b2 a2) = erase phi (open_tm_wrt_tm b2 (a_Var_f x))).
    { pose proof (Hf2 x psi Hb Hnl) as Hx. unfold open_tm_wrt_tm in *.
      rewrite !erase_open in *. simpl in *. eapply open_irrel; eauto. }
    assert (D1 : deg 1 b1) by (eapply lc_body; eauto).
    assert (D2 : deg 1 b2) by (eapply lc_body; eauto).
    split; [split | split; [split | ]].
    + apply lc_open; auto.
    + intros y ps Hy Hn. rewrite E1. apply (Hf1 y ps); [unfold binds in *; simpl; auto | auto].
    + apply lc_open; auto.
    + intros y ps Hy Hn. rewrite E2. apply (Hf2 y ps); [unfold binds in *; simpl; auto | auto].
    + rewrite E1, E2. auto.
  - (* CDefEq_Leq *) inv_pre; repeat split; auto.
  - (* CDefEq_Nleq *) split; [auto | split; [auto | intros; contradiction]].
Qed.

Lemma DefEq_Inv : forall P phi a b, DefEq P phi a b -> Inv P phi a b.
Proof. apply DefEq_Inv_mut. Qed.

(* ---------- consistency ---------- *)

Lemma ValueType_dec : forall a, lc_tm a -> ValueType a \/ ~ ValueType a.
Proof.
  intros a H. destruct a; try (right; intro Hv; inversion Hv; fail);
    left; inversion H; subst; constructor; auto.
Qed.

Lemma Consistent_heads : forall A B, lc_tm A -> lc_tm B ->
  (forall h1 h2, vhead A = Some h1 -> vhead B = Some h2 -> h1 = h2) -> Consistent A B.
Proof.
  intros A B HA HB Hh.
  destruct (ValueType_dec A HA) as [VA | NA]; [ | apply Consistent_a_Step_R; auto].
  destruct (ValueType_dec B HB) as [VB | NB]; [ | apply Consistent_a_Step_L; auto].
  destruct VA; destruct VB; simpl in Hh;
    specialize (Hh _ _ (Logic.eq_refl _) (Logic.eq_refl _));
    try discriminate; try (inversion Hh; subst);
    constructor; auto.
Qed.

Set Implicit Arguments.

Theorem DefEq_Consistent : forall S D A B, DefEq S D A B -> Consistent A B.
Proof.
  intros S D A B H.
  destruct (DefEq_Inv _ _ _ _ H) as [[HA _] [[HB _] J]].
  apply Consistent_heads; auto.
  intros h1 h2 E1 E2.
  rewrite <- (vhead_erase D) in E1, E2.
  eapply joins_vhead; eauto.
Qed.
