From Qual Require Import Qualitative_ott.

Set Implicit Arguments.

Unset Strict Implicit.

Unset Printing Implicit Defensive.

Local Open Scope order_scope.

(* ===================== Helper development ===================== *)

Require Import Metalib.Metatheory.
From Stdlib Require Import PeanoNat Lia Program.Equality.

Local Close Scope order_scope.



Fixpoint fv_tm (a:tm) : atoms :=
  match a with
  | a_TyUnit => {}
  | a_TmUnit => {}
  | a_Pi _ A B => fv_tm A \u fv_tm B
  | a_Abs _ A b => fv_tm A \u fv_tm b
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
  | a_If a b c => fv_tm a \u fv_tm b \u fv_tm c
  end.

Fixpoint subst_tm (u:tm) (y:tmvar) (a:tm) : tm :=
  match a with
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_Pi p A B => a_Pi p (subst_tm u y A) (subst_tm u y B)
  | a_Abs p A b => a_Abs p (subst_tm u y A) (subst_tm u y b)
  | a_App a p b => a_App (subst_tm u y a) p (subst_tm u y b)
  | a_Type s => a_Type s
  | a_Var_b n => a_Var_b n
  | a_Var_f x => if eq_dec x y then u else a_Var_f x
  | a_CEq p a b p1 A => a_CEq p (subst_tm u y a) (subst_tm u y b) p1 (subst_tm u y A)
  | a_Refl => a_Refl
  | a_Transp a b => a_Transp (subst_tm u y a) (subst_tm u y b)
  | a_T p A => a_T p (subst_tm u y A)
  | a_Box p a => a_Box p (subst_tm u y a)
  | a_Unbox p a => a_Unbox p (subst_tm u y a)
  | a_SSigma p A B => a_SSigma p (subst_tm u y A) (subst_tm u y B)
  | a_SPair a p b => a_SPair (subst_tm u y a) p (subst_tm u y b)
  | a_Proj1 p a => a_Proj1 p (subst_tm u y a)
  | a_Proj2 p a => a_Proj2 p (subst_tm u y a)
  | a_Bool => a_Bool
  | a_True => a_True
  | a_False => a_False
  | a_If a b c => a_If (subst_tm u y a) (subst_tm u y b) (subst_tm u y c)
  end.

Fixpoint close_rec (k:nat) (y:tmvar) (a:tm) : tm :=
  match a with
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_Pi p A B => a_Pi p (close_rec k y A) (close_rec (S k) y B)
  | a_Abs p A b => a_Abs p (close_rec k y A) (close_rec (S k) y b)
  | a_App a p b => a_App (close_rec k y a) p (close_rec k y b)
  | a_Type s => a_Type s
  | a_Var_b n => a_Var_b n
  | a_Var_f x => if eq_dec x y then a_Var_b k else a_Var_f x
  | a_CEq p a b p1 A => a_CEq p (close_rec k y a) (close_rec k y b) p1 (close_rec k y A)
  | a_Refl => a_Refl
  | a_Transp a b => a_Transp (close_rec k y a) (close_rec k y b)
  | a_T p A => a_T p (close_rec k y A)
  | a_Box p a => a_Box p (close_rec k y a)
  | a_Unbox p a => a_Unbox p (close_rec k y a)
  | a_SSigma p A B => a_SSigma p (close_rec k y A) (close_rec (S k) y B)
  | a_SPair a p b => a_SPair (close_rec k y a) p (close_rec k y b)
  | a_Proj1 p a => a_Proj1 p (close_rec k y a)
  | a_Proj2 p a => a_Proj2 p (close_rec k y a)
  | a_Bool => a_Bool
  | a_True => a_True
  | a_False => a_False
  | a_If a b c => a_If (close_rec k y a) (close_rec k y b) (close_rec k y c)
  end.

Definition close_tm y a := close_rec 0 y a.

Fixpoint deg (k:nat) (a:tm) : Prop :=
  match a with
  | a_Pi _ A B => deg k A /\ deg (S k) B
  | a_Abs _ A b => deg k A /\ deg (S k) b
  | a_App a _ b => deg k a /\ deg k b
  | a_Var_b n => n < k
  | a_CEq _ a b _ A => deg k a /\ deg k b /\ deg k A
  | a_Transp a b => deg k a /\ deg k b
  | a_T _ A => deg k A
  | a_Box _ a => deg k a
  | a_Unbox _ a => deg k a
  | a_SSigma _ A B => deg k A /\ deg (S k) B
  | a_SPair a _ b => deg k a /\ deg k b
  | a_Proj1 _ a => deg k a
  | a_Proj2 _ a => deg k a
  | a_If a b c => deg k a /\ deg k b /\ deg k c
  | _ => True
  end.

Fixpoint size (a:tm) : nat :=
  match a with
  | a_Pi _ A B => S (size A + size B)
  | a_Abs _ A b => S (size A + size b)
  | a_App a _ b => S (size a + size b)
  | a_CEq _ a b _ A => S (size a + size b + size A)
  | a_Transp a b => S (size a + size b)
  | a_T _ A => S (size A)
  | a_Box _ a => S (size a)
  | a_Unbox _ a => S (size a)
  | a_SSigma _ A B => S (size A + size B)
  | a_SPair a _ b => S (size a + size b)
  | a_Proj1 _ a => S (size a)
  | a_Proj2 _ a => S (size a)
  | a_If a b c => S (size a + size b + size c)
  | _ => 1
  end.

Ltac gather_atoms ::=
  let A := gather_atoms_with (fun x : vars => x) in
  let B := gather_atoms_with (fun x : var => {{ x }}) in
  let C := gather_atoms_with (fun x : tm => fv_tm x) in
  let D := gather_atoms_with (fun x : context => dom x) in
  let E := gather_atoms_with (fun x : econtext => dom x) in
  constr:(A \u B \u C \u D \u E).

Ltac dsplit := repeat match goal with H : _ /\ _ |- _ => destruct H end.

Ltac case_vars :=
  repeat (match goal with
          | |- context [lt_eq_lt_dec ?a ?b] => destruct (lt_eq_lt_dec a b) as [[?|?]|?]
          | |- context [is_left ?t] => destruct t
          end; simpl; subst; auto).

Lemma deg_mono : forall a k, deg k a -> forall k', k <= k' -> deg k' a.
Proof. induction a; simpl; intros; dsplit; repeat split; eauto with arith; try lia. Qed.

Lemma open_deg_id : forall a k u, deg k a -> open_tm_wrt_tm_rec k u a = a.
Proof.
  induction a; simpl; intros; dsplit; f_equal; eauto.
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; auto; lia.
Qed.

Lemma deg_open_inv : forall a k u, deg k (open_tm_wrt_tm_rec k u a) -> deg (S k) a.
Proof.
  induction a; simpl; intros; dsplit; repeat split; eauto.
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl in *; lia.
Qed.

Lemma deg_open : forall a k u, deg (S k) a -> deg k u -> deg k (open_tm_wrt_tm_rec k u a).
Proof.
  induction a; simpl; intros; dsplit; repeat split; eauto using deg_mono with arith.
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl in *; auto; lia.
Qed.

Lemma lc_deg : forall a, lc_tm a -> deg 0 a.
Proof.
  induction 1; simpl; repeat split; auto;
  try (eapply deg_open_inv; apply (H1 (fresh nil))).
Qed.

Lemma size_open_var : forall a k x, size (open_tm_wrt_tm_rec k (a_Var_f x) a) = size a.
Proof.
  induction a; simpl; intros; auto.
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; auto.
Qed.

Lemma deg_lc_aux : forall n a, size a < n -> deg 0 a -> lc_tm a.
Proof.
  induction n; intros a Hs Hd; [lia|].
  destruct a; simpl in *; dsplit;
  try solve [constructor; eauto; apply IHn; auto; lia];
  try lia.
  all: constructor; [apply IHn; auto; lia|]; intro x;
       apply IHn; [unfold open_tm_wrt_tm; rewrite size_open_var; lia|];
       apply deg_open; simpl; auto.
Qed.

Lemma deg_lc : forall a, deg 0 a -> lc_tm a.
Proof. intros. eapply deg_lc_aux; eauto. Qed.

Lemma open_lc_id : forall a k u, lc_tm a -> open_tm_wrt_tm_rec k u a = a.
Proof. intros. apply open_deg_id. eapply deg_mono. apply lc_deg; auto. lia. Qed.

Lemma lc_open : forall a u, deg 1 a -> lc_tm u -> lc_tm (open_tm_wrt_tm a u).
Proof. intros. apply deg_lc. apply deg_open; auto. apply lc_deg; auto. Qed.

Lemma lc_open_inv : forall a u, lc_tm (open_tm_wrt_tm a u) -> deg 1 a.
Proof. intros. eapply deg_open_inv. apply lc_deg; eauto. Qed.

Lemma lc_body_any : forall a x y, lc_tm (open_tm_wrt_tm a (a_Var_f x)) -> lc_tm (open_tm_wrt_tm a (a_Var_f y)).
Proof. intros. apply lc_open; [eapply lc_open_inv; eauto | constructor]. Qed.

Lemma subst_fresh : forall a u x, x `notin` fv_tm a -> subst_tm u x a = a.
Proof.
  induction a; simpl; intros; f_equal; eauto.
  case_vars. fsetdec.
Qed.

Lemma subst_open_rec : forall a u x v k, lc_tm u ->
  subst_tm u x (open_tm_wrt_tm_rec k v a) = open_tm_wrt_tm_rec k (subst_tm u x v) (subst_tm u x a).
Proof.
  induction a; simpl; intros; f_equal; eauto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; auto.
  - case_vars. rewrite open_lc_id; auto.
Qed.

Lemma subst_open : forall a u x v, lc_tm u ->
  subst_tm u x (open_tm_wrt_tm a v) = open_tm_wrt_tm (subst_tm u x a) (subst_tm u x v).
Proof. intros. apply subst_open_rec; auto. Qed.

Lemma subst_open_var : forall a u x y, lc_tm u -> y <> x ->
  subst_tm u x (open_tm_wrt_tm a (a_Var_f y)) = open_tm_wrt_tm (subst_tm u x a) (a_Var_f y).
Proof.
  intros. rewrite subst_open; auto. simpl. case_vars. congruence.
Qed.

Lemma subst_intro_rec : forall a u x k, x `notin` fv_tm a ->
  open_tm_wrt_tm_rec k u a = subst_tm u x (open_tm_wrt_tm_rec k (a_Var_f x) a).
Proof.
  induction a; simpl; intros; f_equal; eauto.
  all: case_vars; try congruence; try fsetdec.
Qed.

Lemma subst_intro : forall a u x, x `notin` fv_tm a ->
  open_tm_wrt_tm a u = subst_tm u x (open_tm_wrt_tm a (a_Var_f x)).
Proof. intros. apply subst_intro_rec; auto. Qed.

Lemma deg_subst : forall a u x k, deg k a -> lc_tm u -> deg k (subst_tm u x a).
Proof.
  induction a; simpl; intros; dsplit; repeat split; eauto.
  case_vars. eapply deg_mono. apply lc_deg; auto. lia.
Qed.

Lemma lc_subst : forall a u x, lc_tm a -> lc_tm u -> lc_tm (subst_tm u x a).
Proof. intros. apply deg_lc. apply deg_subst; auto. apply lc_deg; auto. Qed.

Ltac inst_ih u k :=
  repeat match goal with IH : forall (_:tm) (_:nat), _ |- _ =>
    pose proof (IH u k); pose proof (IH u (S k)); clear IH end.

Lemma fv_open_lower : forall a u k, fv_tm a [<=] fv_tm (open_tm_wrt_tm_rec k u a).
Proof. induction a; intros u k; simpl; inst_ih u k; try fsetdec. Qed.

Lemma fv_open_upper : forall a u k, fv_tm (open_tm_wrt_tm_rec k u a) [<=] fv_tm a \u fv_tm u.
Proof.
  induction a; intros u k; simpl; inst_ih u k; try fsetdec.
  case_vars; fsetdec.
Qed.

Lemma fv_subst_upper : forall a u x, fv_tm (subst_tm u x a) [<=] remove x (fv_tm a) \u fv_tm u.
Proof.
  induction a; intros u y; simpl;
  repeat match goal with IH : forall (_:tm) (_:tmvar), _ |- _ => pose proof (IH u y); clear IH end; try fsetdec.
  case_vars; fsetdec.
Qed.

Lemma fv_close : forall a x k, x `notin` fv_tm (close_rec k x a).
Proof. induction a; simpl; intros; auto. case_vars. Qed.

Lemma open_close_rec : forall a x k, deg k a ->
  open_tm_wrt_tm_rec k (a_Var_f x) (close_rec k x a) = a.
Proof.
  induction a; simpl; intros; dsplit; f_equal; eauto.
  all: case_vars; try lia.
Qed.

Lemma open_close : forall a x, lc_tm a -> open_tm_wrt_tm (close_tm x a) (a_Var_f x) = a.
Proof. intros. apply open_close_rec. apply lc_deg; auto. Qed.

Lemma open_rename : forall a x y, x `notin` fv_tm a ->
  open_tm_wrt_tm a (a_Var_f y) = subst_tm (a_Var_f y) x (open_tm_wrt_tm a (a_Var_f x)).
Proof. intros. apply subst_intro; auto. Qed.


Lemma lc_cof : forall L B, (forall x, x `notin` L -> lc_tm (open_tm_wrt_tm B (a_Var_f x))) ->
  forall y, lc_tm (open_tm_wrt_tm B (a_Var_f y)).
Proof. intros. pick fresh x. eapply lc_body_any; eauto. Qed.

Lemma lc_open_body : forall B u, (forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x))) -> lc_tm u ->
  lc_tm (open_tm_wrt_tm B u).
Proof. intros. apply lc_open; auto. eapply lc_open_inv. apply (H (fresh nil)). Qed.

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
     (forall x, x `notin` L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     Par (a_Pi p A B) (a_Pi p A' B')
 | Par_Abs : forall L p A A' B B', Par A A' ->
     (forall x, x `notin` L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     Par (a_Abs p A B) (a_Abs p A' B')
 | Par_SSigma : forall L p A A' B B', Par A A' ->
     (forall x, x `notin` L -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     Par (a_SSigma p A B) (a_SSigma p A' B')
 | Par_App : forall a a' p b b', Par a a' -> Par b b' -> Par (a_App a p b) (a_App a' p b')
 | Par_AppAbs : forall p A A' b b' a a', Par (a_Abs p A b) (a_Abs p A' b') -> Par a a' ->
     Par (a_App (a_Abs p A b) p a) (open_tm_wrt_tm b' a')
 | Par_CEq : forall p a a' b b' p1 A A', Par a a' -> Par b b' -> Par A A' ->
     Par (a_CEq p a b p1 A) (a_CEq p a' b' p1 A')
 | Par_Transp : forall a a' b b', Par a a' -> Par b b' -> Par (a_Transp a b) (a_Transp a' b')
 | Par_TranspRefl : forall b b', Par b b' -> Par (a_Transp a_Refl b) b'
 | Par_T : forall p A A', Par A A' -> Par (a_T p A) (a_T p A')
 | Par_Box : forall p a a', Par a a' -> Par (a_Box p a) (a_Box p a')
 | Par_Unbox : forall p a a', Par a a' -> Par (a_Unbox p a) (a_Unbox p a')
 | Par_UnboxBox : forall p a a', Par a a' -> Par (a_Unbox p (a_Box p a)) a'
 | Par_SPair : forall a a' p b b', Par a a' -> Par b b' -> Par (a_SPair a p b) (a_SPair a' p b')
 | Par_Proj1 : forall p a a', Par a a' -> Par (a_Proj1 p a) (a_Proj1 p a')
 | Par_Proj2 : forall p a a', Par a a' -> Par (a_Proj2 p a) (a_Proj2 p a')
 | Par_Proj1Beta : forall p a1 a1' a2 a2', Par a1 a1' -> Par a2 a2' ->
     Par (a_Proj1 p (a_SPair a1 p a2)) a1'
 | Par_Proj2Beta : forall p a1 a1' a2 a2', Par a1 a1' -> Par a2 a2' ->
     Par (a_Proj2 p (a_SPair a1 p a2)) a2'
 | Par_If : forall a a' b b' c c', Par a a' -> Par b b' -> Par c c' -> Par (a_If a b c) (a_If a' b' c')
 | Par_IfTrue : forall b b' c c', Par b b' -> Par c c' -> Par (a_If a_True b c) b'
 | Par_IfFalse : forall b b' c c', Par b b' -> Par c c' -> Par (a_If a_False b c) c'.

Hint Constructors Par lc_tm : core.

Lemma Par_lc : forall a b, Par a b -> lc_tm a /\ lc_tm b.
Proof.
  induction 1; dsplit; split; eauto;
  try solve [constructor; eauto; eapply lc_cof; intros; eapply H1; eauto].
  - inversion H4; subst. apply lc_open_body; auto.
Qed.

Lemma Par_lc1 : forall a b, Par a b -> lc_tm a. Proof. apply Par_lc. Qed.
Lemma Par_lc2 : forall a b, Par a b -> lc_tm b. Proof. apply Par_lc. Qed.
Hint Resolve Par_lc1 Par_lc2 : core.

Lemma Par_refl : forall a, lc_tm a -> Par a a.
Proof.
  induction 1; try solve [constructor; auto];
  [apply (@Par_Pi empty) | apply (@Par_Abs empty) | apply (@Par_SSigma empty)]; auto.
Qed.
Hint Resolve Par_refl : core.

Lemma Par_subst : forall a a' u u' x, Par a a' -> Par u u' ->
  Par (subst_tm u x a) (subst_tm u' x a').
Proof.
  induction 1; intros; simpl; eauto;
  try solve [case_vars; eauto];
  try solve [pick fresh y and apply Par_Pi; eauto;
             rewrite <- !subst_open_var; eauto];
  try solve [pick fresh y and apply Par_Abs; eauto;
             rewrite <- !subst_open_var; eauto];
  try solve [pick fresh y and apply Par_SSigma; eauto;
             rewrite <- !subst_open_var; eauto].
  rewrite subst_open; eauto.
Qed.

Lemma Par_rename : forall b b' x y,
  x `notin` fv_tm b \u fv_tm b' ->
  Par (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x)) ->
  Par (open_tm_wrt_tm b (a_Var_f y)) (open_tm_wrt_tm b' (a_Var_f y)).
Proof.
  intros. rewrite (@open_rename b x y); try fsetdec. rewrite (@open_rename b' x y); try fsetdec.
  apply Par_subst; auto.
Qed.

Lemma binder_join : forall L L2 (B B' B'' : tm),
  (forall x, x `notin` L -> forall c, Par (open_tm_wrt_tm B (a_Var_f x)) c ->
     exists d, Par (open_tm_wrt_tm B' (a_Var_f x)) d /\ Par c d) ->
  (forall x, x `notin` L2 -> Par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B'' (a_Var_f x))) ->
  exists D, (forall y, Par (open_tm_wrt_tm B' (a_Var_f y)) (open_tm_wrt_tm D (a_Var_f y))) /\
       (forall y, Par (open_tm_wrt_tm B'' (a_Var_f y)) (open_tm_wrt_tm D (a_Var_f y))).
Proof.
  intros. pick fresh x. destruct (H x ltac:(auto) _ (H0 x ltac:(auto))) as [d [Hd1 Hd2]].
  exists (close_tm x d).
  assert (Ex : open_tm_wrt_tm (close_tm x d) (a_Var_f x) = d) by (apply open_close; eauto).
  assert (x `notin` fv_tm (close_tm x d)) by apply fv_close.
  split; intro y; eapply Par_rename with (x := x); try rewrite Ex; auto.
Qed.

Ltac par_inv :=
  repeat match goal with
  | H : Par (a_Abs _ _ _) ?Y |- _ => is_var Y; inversion H; subst
  | H : Par (a_Box _ _) ?Y |- _ => is_var Y; inversion H; subst
  | H : Par (a_SPair _ _ _) ?Y |- _ => is_var Y; inversion H; subst
  | H : Par a_Refl ?Y |- _ => is_var Y; inversion H; subst
  | H : Par a_True ?Y |- _ => is_var Y; inversion H; subst
  | H : Par a_False ?Y |- _ => is_var Y; inversion H; subst
  end.

Lemma Par_open_cof : forall L b b' u u',
  (forall x, x `notin` L -> Par (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x))) ->
  Par u u' -> Par (open_tm_wrt_tm b u) (open_tm_wrt_tm b' u').
Proof.
  intros. pick fresh x. rewrite (@subst_intro b u x); auto. rewrite (@subst_intro b' u' x); auto.
  apply Par_subst; auto.
Qed.

Lemma Par_Abs_open : forall p p' A A' b b' u u', Par (a_Abs p A b) (a_Abs p' A' b') -> Par u u' ->
  Par (open_tm_wrt_tm b u) (open_tm_wrt_tm b' u').
Proof. intros. inversion H; subst. eapply Par_open_cof; eauto. Qed.

Ltac use_ih :=
  repeat match goal with
  | IH : forall c, Par ?X c -> exists d, Par ?Y d /\ _ , H : Par ?X ?Z |- _ =>
      lazymatch Z with Y => fail | _ =>
      let d := fresh "d" in destruct (IH _ H) as [d [? ?]]; clear H end
  end.

Lemma Par_diamond : forall a b, Par a b -> forall c, Par a c -> exists d, Par b d /\ Par c d.
Proof.
  induction 1; intros cc Hc; inversion Hc; subst;
  repeat match goal with
  | IH : forall c, Par (a_Box ?p ?a) c -> _, H : Par ?a ?Y |- _ =>
      lazymatch goal with _ : Par (a_Box p a) (a_Box p Y) |- _ => fail | _ => pose proof (Par_Box p H) end
  | IH : forall c, Par (a_SPair ?a ?p ?b) c -> _, H : Par ?a ?Y, H' : Par ?b ?Z |- _ =>
      lazymatch goal with _ : Par (a_SPair a p b) (a_SPair Y p Z) |- _ => fail | _ => pose proof (Par_SPair p H H') end
  end;
  par_inv; use_ih; par_inv; try solve [eauto 6].
  all: try match goal with
       | H1 : forall x, x `notin` ?L -> forall c, Par (open_tm_wrt_tm ?B _) c -> _,
         H2 : forall x, x `notin` ?L2 -> Par (open_tm_wrt_tm ?B _) _ |- _ =>
         destruct (binder_join H1 H2) as [D [? ?]]
       end.
  all: try solve [eexists; split; [apply (@Par_Pi empty) | apply (@Par_Pi empty)]; eauto].
  all: try solve [eexists; split; [apply (@Par_Abs empty) | apply (@Par_Abs empty)]; eauto].
  all: try solve [eexists; split; [apply (@Par_SSigma empty) | apply (@Par_SSigma empty)]; eauto].
  all: try solve [eexists; split; [eapply Par_AppAbs; [eapply Par_Abs; eauto | eauto] | eapply Par_open_cof; eauto]].
  all: try solve [eexists; split; [eapply Par_open_cof; eauto | eapply Par_AppAbs; [eapply Par_Abs; eauto | eauto]]].
  all: try solve [eexists; split; [eapply Par_Abs_open; eauto | eapply Par_AppAbs; eauto]].
  all: try solve [eexists; split; [eapply Par_AppAbs; eauto | eapply Par_Abs_open; eauto]].
  all: try solve [eexists; split; eapply Par_Abs_open; eauto].
  all: repeat match goal with H : Par (a_Box _ _) (a_Box _ _) |- _ => inversion H; subst; clear H
                            | H : Par (a_SPair _ _ _) (a_SPair _ _ _) |- _ => inversion H; subst; clear H end; eauto.
Qed.

(* ---------- multi-step ---------- *)

Inductive Pars : tm -> tm -> Prop :=
 | Pars_refl : forall a, lc_tm a -> Pars a a
 | Pars_step : forall a b c, Par a b -> Pars b c -> Pars a c.
Hint Constructors Pars : core.

Lemma Pars_lc : forall a b, Pars a b -> lc_tm a /\ lc_tm b.
Proof. induction 1; dsplit; eauto. Qed.
Lemma Pars_lc1 : forall a b, Pars a b -> lc_tm a. Proof. apply Pars_lc. Qed.
Lemma Pars_lc2 : forall a b, Pars a b -> lc_tm b. Proof. apply Pars_lc. Qed.
Hint Resolve Pars_lc1 Pars_lc2 : core.

Lemma Pars_one : forall a b, Par a b -> Pars a b.
Proof. eauto. Qed.
Hint Resolve Pars_one : core.

Lemma Pars_trans : forall a b c, Pars a b -> Pars b c -> Pars a c.
Proof. induction 1; eauto. Qed.

Lemma Pars_snoc : forall a b c, Pars a b -> Par b c -> Pars a c.
Proof. intros. eapply Pars_trans; eauto. Qed.

Lemma Par_strip : forall a c, Pars a c -> forall b, Par a b -> exists d, Pars b d /\ Par c d.
Proof.
  induction 1; intros.
  - eauto.
  - destruct (Par_diamond H H1) as [d1 [? ?]].
    destruct (IHPars _ H2) as [d2 [? ?]]. eauto.
Qed.

Lemma Pars_confluent : forall a b, Pars a b -> forall c, Pars a c -> exists d, Pars b d /\ Pars c d.
Proof.
  induction 1; intros.
  - eauto.
  - destruct (Par_strip H1 H) as [d1 [? ?]].
    destruct (IHPars _ H2) as [d2 [? ?]]. eauto using Pars_trans.
Qed.

Lemma Pars_cong : forall (f : tm -> tm), (forall u v, Par u v -> Par (f u) (f v)) ->
  forall a b, Pars a b -> Pars (f a) (f b).
Proof. intros f Hf. induction 1; eauto. Qed.

Lemma Pars_subst1 : forall a a' u x, Pars a a' -> lc_tm u -> Pars (subst_tm u x a) (subst_tm u x a').
Proof. induction 1; intros; eauto using lc_subst, Par_subst. Qed.

Lemma Pars_subst2 : forall a u u' x, lc_tm a -> Pars u u' -> Pars (subst_tm u x a) (subst_tm u' x a).
Proof. induction 2; intros; eauto using lc_subst, Par_subst. Qed.

Lemma Pars_subst : forall a a' u u' x, Pars a a' -> Pars u u' -> Pars (subst_tm u x a) (subst_tm u' x a').
Proof. intros. eapply Pars_trans. eapply Pars_subst1; eauto. eapply Pars_subst2; eauto. Qed.

Lemma Pars_open_cof : forall L b b' u u',
  (forall x, x `notin` L -> Pars (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x))) ->
  Pars u u' -> Pars (open_tm_wrt_tm b u) (open_tm_wrt_tm b' u').
Proof.
  intros. pick fresh x. rewrite (@subst_intro b u x); auto. rewrite (@subst_intro b' u' x); auto.
  apply Pars_subst; auto.
Qed.

Lemma Pars_body : forall (K : tm -> tm) b t x,
  (forall L b b', (forall y, y `notin` L -> Par (open_tm_wrt_tm b (a_Var_f y)) (open_tm_wrt_tm b' (a_Var_f y))) -> Par (K b) (K b')) ->
  x `notin` fv_tm b ->
  Pars (open_tm_wrt_tm b (a_Var_f x)) t ->
  Pars (K b) (K (close_tm x t)).
Proof.
  intros K b t x HK Hx H. remember (open_tm_wrt_tm b (a_Var_f x)) as s. revert b Hx Heqs.
  induction H; intros; subst.
  - apply Pars_one. apply (HK empty). intros.
    assert (Ex : open_tm_wrt_tm (close_tm x (open_tm_wrt_tm b (a_Var_f x))) (a_Var_f x) = open_tm_wrt_tm b (a_Var_f x)) by (apply open_close; auto).
    pose proof (@fv_close (open_tm_wrt_tm b (a_Var_f x)) x 0). rewrite (@open_rename (close_tm x _) x y); auto. rewrite Ex.
    rewrite <- open_rename; auto. apply Par_refl. eapply lc_body_any; eauto.
  - assert (Ex : open_tm_wrt_tm (close_tm x b) (a_Var_f x) = b) by (apply open_close; eauto).
    eapply Pars_step. 2: { apply (IHPars (close_tm x b)); [apply fv_close | symmetry; exact Ex]. }
    apply (HK empty). intros.
    eapply Par_rename with (x := x). pose proof (@fv_close b x 0). unfold close_tm in *. fsetdec.
    rewrite Ex. auto.
Qed.

Lemma Pars_Pi_inv : forall p A B X, Pars (a_Pi p A B) X ->
  exists A' B', X = a_Pi p A' B' /\ Pars A A' /\ exists L, forall x, x `notin` L ->
     Pars (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)).
Proof.
  intros. dependent induction H.
  - inversion H; subst. exists A, B. split; [reflexivity|]. split; [auto|].
    exists empty. intros. apply Pars_refl. auto.
  - inversion H; subst. edestruct IHPars as [A2 [B2 [? [? [L2 ?]]]]]; [reflexivity|]. subst.
    exists A2, B2. split; [reflexivity|]. split; [eauto|]. exists (L \u L2). intros. eauto.
Qed.

Lemma Pars_SSigma_inv : forall p A B X, Pars (a_SSigma p A B) X ->
  exists A' B', X = a_SSigma p A' B' /\ Pars A A' /\ exists L, forall x, x `notin` L ->
     Pars (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)).
Proof.
  intros. dependent induction H.
  - inversion H; subst. exists A, B. split; [reflexivity|]. split; [auto|].
    exists empty. intros. apply Pars_refl. auto.
  - inversion H; subst. edestruct IHPars as [A2 [B2 [? [? [L2 ?]]]]]; [reflexivity|]. subst.
    exists A2, B2. split; [reflexivity|]. split; [eauto|]. exists (L \u L2). intros. eauto.
Qed.

Lemma Pars_Abs_inv : forall p A B X, Pars (a_Abs p A B) X ->
  exists A' B', X = a_Abs p A' B' /\ Pars A A' /\ exists L, forall x, x `notin` L ->
     Pars (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)).
Proof.
  intros. dependent induction H.
  - inversion H; subst. exists A, B. split; [reflexivity|]. split; [auto|].
    exists empty. intros. apply Pars_refl. auto.
  - inversion H; subst. edestruct IHPars as [A2 [B2 [? [? [L2 ?]]]]]; [reflexivity|]. subst.
    exists A2, B2. split; [reflexivity|]. split; [eauto|]. exists (L \u L2). intros. eauto.
Qed.

Lemma Pars_CEq_inv : forall p a b p1 A X, Pars (a_CEq p a b p1 A) X ->
  exists a' b' A', X = a_CEq p a' b' p1 A' /\ Pars a a' /\ Pars b b' /\ Pars A A'.
Proof.
  intros. dependent induction H.
  - inversion H; subst. exists a, b, A. auto.
  - inversion H; subst. edestruct IHPars as [a2 [b2 [A2 [? [? [? ?]]]]]]; [reflexivity|]. subst.
    exists a2, b2, A2. eauto 7.
Qed.

Lemma Pars_T_inv : forall p A X, Pars (a_T p A) X -> exists A', X = a_T p A' /\ Pars A A'.
Proof.
  intros. dependent induction H.
  - inversion H; subst. eauto.
  - inversion H; subst. edestruct IHPars as [A2 [? ?]]; [reflexivity|]. subst. eauto.
Qed.

Lemma Pars_Box_inv : forall p A X, Pars (a_Box p A) X -> exists A', X = a_Box p A' /\ Pars A A'.
Proof.
  intros. dependent induction H.
  - inversion H; subst. eauto.
  - inversion H; subst. edestruct IHPars as [A2 [? ?]]; [reflexivity|]. subst. eauto.
Qed.

Lemma Pars_SPair_inv : forall p a1 a2 X, Pars (a_SPair a1 p a2) X ->
  exists a1' a2', X = a_SPair a1' p a2' /\ Pars a1 a1' /\ Pars a2 a2'.
Proof.
  intros. dependent induction H.
  - inversion H; subst. exists a1, a2. auto.
  - inversion H; subst. match goal with IH : forall _ _ _, _ |- _ => edestruct IH as [a3 [b3 [? [? ?]]]]; [reflexivity|] end. subst. exists a3, b3. split; [auto| split; eapply Pars_step; eauto].
Qed.

Lemma Pars_atom_inv : forall a X, Pars a X ->
  (a = a_TyUnit \/ a = a_TmUnit \/ (exists s, a = a_Type s) \/ a = a_Refl \/ a = a_Bool \/ a = a_True \/ a = a_False) ->
  X = a.
Proof.
  induction 1; intros; auto.
  assert (b = a) by (destruct H1 as [?|[?|[[? ?]|[?|[?|[?|?]]]]]]; subst; inversion H; auto). subst. auto.
Qed.

Import Order.Theory.
Local Open Scope order_scope.



Lemma le_dec : forall (p g : grade), {is_true (p <= g)} + {~ is_true (p <= g)}.
Proof. intros. destruct (p <= g); [left|right]; auto. Defined.

Inductive GEq : econtext -> grade -> tm -> tm -> Prop :=
 | GEq_Var : forall P g x p0, uniq P -> binds x p0 P -> p0 <= g -> GEq P g (a_Var_f x) (a_Var_f x)
 | GEq_Type : forall P g s, uniq P -> GEq P g (a_Type s) (a_Type s)
 | GEq_TyUnit : forall P g, uniq P -> GEq P g a_TyUnit a_TyUnit
 | GEq_TmUnit : forall P g, uniq P -> GEq P g a_TmUnit a_TmUnit
 | GEq_Refl : forall P g, uniq P -> GEq P g a_Refl a_Refl
 | GEq_Bool : forall P g, uniq P -> GEq P g a_Bool a_Bool
 | GEq_True : forall P g, uniq P -> GEq P g a_True a_True
 | GEq_False : forall P g, uniq P -> GEq P g a_False a_False
 | GEq_Pi : forall L P g p A0 A1 B0 B1, GEq P g A0 A1 ->
     (forall x, x `notin` L -> GEq (x ~ p ++ P) g (open_tm_wrt_tm B0 (a_Var_f x)) (open_tm_wrt_tm B1 (a_Var_f x))) ->
     GEq P g (a_Pi p A0 B0) (a_Pi p A1 B1)
 | GEq_Abs : forall L P g p A0 A1 B0 B1, lc_tm A0 -> lc_tm A1 ->
     (forall x, x `notin` L -> GEq (x ~ p ++ P) g (open_tm_wrt_tm B0 (a_Var_f x)) (open_tm_wrt_tm B1 (a_Var_f x))) ->
     GEq P g (a_Abs p A0 B0) (a_Abs p A1 B1)
 | GEq_SSigma : forall L P g p A0 A1 B0 B1, GEq P g A0 A1 ->
     (forall x, x `notin` L -> GEq (x ~ p ++ P) g (open_tm_wrt_tm B0 (a_Var_f x)) (open_tm_wrt_tm B1 (a_Var_f x))) ->
     GEq P g (a_SSigma p A0 B0) (a_SSigma p A1 B1)
 | GEq_AppR : forall P g a0 a1 p b0 b1, GEq P g a0 a1 -> p <= g -> GEq P g b0 b1 ->
     GEq P g (a_App a0 p b0) (a_App a1 p b1)
 | GEq_AppI : forall P g a0 a1 p b0 b1, GEq P g a0 a1 -> ~ (p <= g) -> lc_tm b0 -> lc_tm b1 ->
     GEq P g (a_App a0 p b0) (a_App a1 p b1)
 | GEq_CEq : forall P g p0 a0 a1 b0 b1 p1 A0 A1, lc_tm A0 -> lc_tm A1 ->
     GEq P g a0 a1 -> GEq P g b0 b1 -> p0 <= g ->
     GEq P g (a_CEq p0 a0 b0 p1 A0) (a_CEq p0 a1 b1 p1 A1)
 | GEq_Transp : forall P g a0 a1 b0 b1, GEq P g a0 a1 -> GEq P g b0 b1 ->
     GEq P g (a_Transp a0 b0) (a_Transp a1 b1)
 | GEq_T : forall P g p A B, GEq P g A B -> GEq P g (a_T p A) (a_T p B)
 | GEq_BoxR : forall P g p a b, p <= g -> GEq P g a b -> GEq P g (a_Box p a) (a_Box p b)
 | GEq_BoxI : forall P g p a b, ~ (p <= g) -> lc_tm a -> lc_tm b -> uniq P -> GEq P g (a_Box p a) (a_Box p b)
 | GEq_Unbox : forall P g p a b, GEq P g a b -> p <= g -> GEq P g (a_Unbox p a) (a_Unbox p b)
 | GEq_Proj1 : forall P g p a b, GEq P g a b -> p <= g -> GEq P g (a_Proj1 p a) (a_Proj1 p b)
 | GEq_Proj2 : forall P g p a b, GEq P g a b -> GEq P g (a_Proj2 p a) (a_Proj2 p b)
 | GEq_SPairR : forall P g a0 a1 p b0 b1, p <= g -> GEq P g a0 a1 -> GEq P g b0 b1 ->
     GEq P g (a_SPair a0 p b0) (a_SPair a1 p b1)
 | GEq_SPairI : forall P g a0 a1 p b0 b1, ~ (p <= g) -> lc_tm a0 -> lc_tm a1 -> GEq P g b0 b1 ->
     GEq P g (a_SPair a0 p b0) (a_SPair a1 p b1)
 | GEq_If : forall P g a0 a1 b0 b1 c0 c1, GEq P g a0 a1 -> GEq P g b0 b1 -> GEq P g c0 c1 ->
     GEq P g (a_If a0 b0 c0) (a_If a1 b1 c1).

Lemma lc_Pi_cof : forall L p A B, lc_tm A -> (forall x, x `notin` L -> lc_tm (open_tm_wrt_tm B (a_Var_f x))) -> lc_tm (a_Pi p A B).
Proof. intros. constructor; auto. eapply lc_cof; eauto. Qed.
Lemma lc_Abs_cof : forall L p A B, lc_tm A -> (forall x, x `notin` L -> lc_tm (open_tm_wrt_tm B (a_Var_f x))) -> lc_tm (a_Abs p A B).
Proof. intros. constructor; auto. eapply lc_cof; eauto. Qed.
Lemma lc_SSigma_cof : forall L p A B, lc_tm A -> (forall x, x `notin` L -> lc_tm (open_tm_wrt_tm B (a_Var_f x))) -> lc_tm (a_SSigma p A B).
Proof. intros. constructor; auto. eapply lc_cof; eauto. Qed.

Ltac body_lc :=
  match goal with
  | IH : forall x, x `notin` ?L -> _ /\ _ /\ _ |- lc_tm (?C ?p ?A ?B) =>
      apply (@lc_Pi_cof L) || apply (@lc_Abs_cof L) || apply (@lc_SSigma_cof L); auto;
      intros y Hy; destruct (IH y Hy) as [? [? ?]]; auto
  end.

Lemma GEq_regular : forall P g a b, GEq P g a b -> uniq P /\ lc_tm a /\ lc_tm b.
Proof.
  induction 1; dsplit; repeat split; auto.
  all: try body_lc.
  match goal with IH : forall x, x `notin` ?L -> uniq _ /\ _ |- uniq _ =>
     let x := fresh in pick fresh x; destruct (IH x ltac:(fsetdec)) as [Hu _]; inversion Hu; auto end.
Qed.

Lemma GEq_uniq : forall P g a b, GEq P g a b -> uniq P. Proof. apply GEq_regular. Qed.
Lemma GEq_lc1 : forall P g a b, GEq P g a b -> lc_tm a. Proof. apply GEq_regular. Qed.
Lemma GEq_lc2 : forall P g a b, GEq P g a b -> lc_tm b. Proof. apply GEq_regular. Qed.
Hint Resolve GEq_uniq GEq_lc1 GEq_lc2 : core.

Lemma GEq_sym : forall P g a b, GEq P g a b -> GEq P g b a.
Proof.
  induction 1; try solve [econstructor; eauto].
  all: econstructor; eauto.
Qed.

Lemma GEq_trans : forall P g a b, GEq P g a b -> forall c, GEq P g b c -> GEq P g a c.
Proof.
  induction 1; intros cc Hc; inversion Hc; subst; try contradiction.
  all: try solve [econstructor; eauto 3].
  - apply (@GEq_Pi (L \u L0)); eauto.
  - apply (@GEq_Abs (L \u L0)); eauto.
  - apply (@GEq_SSigma (L \u L0)); eauto.
Qed.

Lemma GEq_refl1 : forall P g a b, GEq P g a b -> GEq P g a a.
Proof. intros. eapply GEq_trans; [exact H | apply GEq_sym; exact H]. Qed.
Lemma GEq_refl2 : forall P g a b, GEq P g a b -> GEq P g b b.
Proof. intros. eapply GEq_trans; [apply GEq_sym; exact H | exact H]. Qed.

Lemma GEq_weaken : forall P g a b, GEq P g a b ->
  forall P1 P2 P3, P = P2 ++ P1 -> uniq (P2 ++ P3 ++ P1) -> GEq (P2 ++ P3 ++ P1) g a b.
Proof.
  induction 1; intros; subst.
  all: try solve [econstructor; eauto 3].
  all: try solve [eapply GEq_Var; eauto; apply binds_weaken; auto].
  - pick fresh x and apply GEq_Pi; eauto.
    rewrite_env ((x ~ p ++ P2) ++ P3 ++ P1). apply H1; auto. simpl_env. solve_uniq.
  - pick fresh x and apply GEq_Abs; eauto.
    rewrite_env ((x ~ p ++ P2) ++ P3 ++ P1). apply H2; auto. simpl_env. solve_uniq.
  - pick fresh x and apply GEq_SSigma; eauto.
    rewrite_env ((x ~ p ++ P2) ++ P3 ++ P1). apply H1; auto. simpl_env. solve_uniq.
Qed.

Lemma GEq_weaken_head : forall P g a b x p, GEq P g a b -> x `notin` dom P -> GEq (x ~ p ++ P) g a b.
Proof.
  intros. rewrite_env (nil ++ x ~ p ++ P). eapply GEq_weaken; eauto.
Qed.

Lemma GEq_subst : forall P g a1 a2, GEq P g a1 a2 ->
  forall P1 P2 x p u1 u2, P = P2 ++ x ~ p ++ P1 -> lc_tm u1 -> lc_tm u2 ->
  (p <= g -> GEq P1 g u1 u2) ->
  GEq (P2 ++ P1) g (subst_tm u1 x a1) (subst_tm u2 x a2).
Proof.
  induction 1; intros; subst; simpl.
  all: try solve [econstructor; eauto 3 using uniq_remove_mid, lc_subst].
  all: try solve [match goal with |- context [is_left ?t] => destruct t end; simpl; subst;
    [ assert (p0 = p) by (eapply binds_mid_eq; eauto); subst;
      rewrite_env (nil ++ P2 ++ P1); eapply GEq_weaken; simpl_env; eauto using uniq_remove_mid
    | eapply GEq_Var; eauto using uniq_remove_mid; eapply binds_remove_mid; eauto ]].
  all: first [pick fresh y and apply GEq_Pi | pick fresh y and apply GEq_Abs | pick fresh y and apply GEq_SSigma];
    eauto using lc_subst;
    rewrite <- !subst_open_var; auto;
    rewrite_env ((y ~ p ++ P2) ++ P1);
    match goal with IH : forall x, x `notin` _ -> forall _ _ _ _ _ _, _ -> _ |- _ => eapply IH; eauto; simpl_env; reflexivity end.
Qed.


Lemma GEq_rename : forall P g p b1 b2 x y,
  x `notin` fv_tm b1 \u fv_tm b2 \u dom P -> y `notin` dom P ->
  GEq (x ~ p ++ P) g (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x)) ->
  GEq (y ~ p ++ P) g (open_tm_wrt_tm b1 (a_Var_f y)) (open_tm_wrt_tm b2 (a_Var_f y)).
Proof.
  intros. destruct (eq_dec x y). subst; auto.
  pose proof (GEq_uniq H1) as Hu. inversion Hu; subst.
  assert (Hy : uniq (y ~ p ++ P)) by (apply uniq_push; auto).
  assert (Hw : GEq (x ~ p ++ y ~ p ++ P) g (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))).
  { rewrite_env (x ~ p ++ (y ~ p) ++ P). rewrite_env (x ~ p ++ nil ++ P) in H1.
    eapply GEq_weaken; eauto. }
  rewrite (@open_rename b1 x y); auto. rewrite (@open_rename b2 x y); auto.
  rewrite_env (nil ++ y ~ p ++ P).
  apply (GEq_subst Hw (P1 := y ~ p ++ P) (P2 := nil) (x := x) (p := p)); auto.
  intros. eapply GEq_Var; eauto.
Qed.

Lemma GEq_GDefEq : forall P g a b, GEq P g a b -> GDefEq P g a b.
Proof.
  induction 1; try solve [econstructor; eauto 3 using GDefEq, CGDefEq].
  all: econstructor; eauto; first [apply CGE_NLeq | apply CGE_Leq]; eauto.
Qed.

Lemma GEq_open : forall L P g p B B' u u',
  (forall x, x `notin` L -> GEq (x ~ p ++ P) g (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
  lc_tm u -> lc_tm u' -> (p <= g -> GEq P g u u') ->
  GEq P g (open_tm_wrt_tm B u) (open_tm_wrt_tm B' u').
Proof.
  intros. pick fresh x. rewrite (@subst_intro B u x); auto. rewrite (@subst_intro B' u' x); auto.
  rewrite_env (nil ++ P). apply (GEq_subst (H x ltac:(auto)) (P1 := P) (P2 := nil) (x := x) (p := p)); auto.
Qed.

Lemma GEq_Abs_open : forall P g p A A' B B' u u',
  GEq P g (a_Abs p A B) (a_Abs p A' B') ->
  lc_tm u -> lc_tm u' -> (p <= g -> GEq P g u u') ->
  GEq P g (open_tm_wrt_tm B u) (open_tm_wrt_tm B' u').
Proof. intros. inversion H; subst. eapply GEq_open; eauto. Qed.

Lemma sim_binder : forall L L2 P g p B0 B1 B0',
  (forall x, x `notin` L -> forall a', Par (open_tm_wrt_tm B0 (a_Var_f x)) a' ->
     exists b', Par (open_tm_wrt_tm B1 (a_Var_f x)) b' /\ GEq (x ~ p ++ P) g a' b') ->
  (forall x, x `notin` L2 -> Par (open_tm_wrt_tm B0 (a_Var_f x)) (open_tm_wrt_tm B0' (a_Var_f x))) ->
  exists D, (forall y, Par (open_tm_wrt_tm B1 (a_Var_f y)) (open_tm_wrt_tm D (a_Var_f y))) /\
       (forall y, y `notin` dom P -> GEq (y ~ p ++ P) g (open_tm_wrt_tm B0' (a_Var_f y)) (open_tm_wrt_tm D (a_Var_f y))).
Proof.
  intros. pick fresh x. destruct (H x ltac:(auto) _ (H0 x ltac:(auto))) as [d [Hd1 Hd2]].
  exists (close_tm x d).
  assert (Ex : open_tm_wrt_tm (close_tm x d) (a_Var_f x) = d) by (apply open_close; eauto).
  assert (x `notin` fv_tm (close_tm x d)) by apply fv_close.
  split; intro y; intros.
  - eapply Par_rename with (x := x); try rewrite Ex; auto.
  - eapply GEq_rename with (x := x); try rewrite Ex; auto.
Qed.

Ltac sim_ih :=
  repeat match goal with
  | IH : forall a', Par ?X a' -> exists b', _ , H : Par ?X ?Z |- _ =>
      let d := fresh "d" in destruct (IH _ H) as [d [? ?]]; clear H
  end.

Ltac geq_inv :=
  repeat match goal with
  | H : GEq _ _ (a_Abs _ _ _) ?Y |- _ => is_var Y; inversion H; subst
  | H : GEq _ _ (a_Box _ _) ?Y |- _ => is_var Y; inversion H; subst
  | H : GEq _ _ (a_SPair _ _ _) ?Y |- _ => is_var Y; inversion H; subst
  | H : GEq _ _ a_Refl ?Y |- _ => is_var Y; inversion H; subst
  | H : GEq _ _ a_True ?Y |- _ => is_var Y; inversion H; subst
  | H : GEq _ _ a_False ?Y |- _ => is_var Y; inversion H; subst
  | H : Par (a_Abs _ _ _) ?Y |- _ => is_var Y; inversion H; subst
  | H : Par (a_Box _ _) ?Y |- _ => is_var Y; inversion H; subst
  | H : Par (a_SPair _ _ _) ?Y |- _ => is_var Y; inversion H; subst
  end.

Lemma GEq_sim : forall P g a b, GEq P g a b -> forall a', Par a a' -> exists b', Par b b' /\ GEq P g a' b'.
Proof.
  induction 1; intros a' Hp; inversion Hp; subst.
  all: try solve [eexists; split; [constructor | econstructor; eauto]].
  all: try match goal with
       | H1 : forall x, x `notin` ?L -> forall a', Par (open_tm_wrt_tm ?B _) a' -> _,
         H2 : forall x, x `notin` ?L2 -> Par (open_tm_wrt_tm ?B _) _ |- _ =>
         destruct (sim_binder H1 H2) as [D [? ?]]
       end.
  all: repeat match goal with
  | IH : forall a', Par (a_Box ?p ?a) a' -> _, H : Par ?a ?Y |- _ =>
      lazymatch goal with _ : Par (a_Box p a) (a_Box p Y) |- _ => fail | _ => pose proof (Par_Box p H) end
  | IH : forall a', Par (a_SPair ?a ?p ?b) a' -> _, H : Par ?a ?Y, H' : Par ?b ?Z |- _ =>
      lazymatch goal with _ : Par (a_SPair a p b) (a_SPair Y p Z) |- _ => fail | _ => pose proof (Par_SPair p H H') end
  end.
  all: sim_ih; geq_inv; try contradiction.
  all: try solve [eexists; split; [apply (@Par_Pi empty) | apply (@GEq_Pi (dom P))]; eauto 3].
  all: try solve [eexists; split; [apply (@Par_Abs empty) | apply (@GEq_Abs (dom P))]; eauto 3].
  all: try solve [eexists; split; [apply (@Par_SSigma empty) | apply (@GEq_SSigma (dom P))]; eauto 3].
  all: try solve [eexists; split; econstructor; eauto 3].
  all: try solve [eexists; split; [eapply Par_AppAbs; eauto 3 | eapply GEq_Abs_open; eauto 3; intros; contradiction]].
  all: repeat match goal with H : Par (a_Box _ _) (a_Box _ _) |- _ => inversion H; subst; clear H
                            | H : Par (a_SPair _ _ _) (a_SPair _ _ _) |- _ => inversion H; subst; clear H end.
  all: try solve [eexists; split; eauto 3].
  all: eexists; split; [first [eapply Par_Proj1Beta | eapply Par_Proj2Beta]; eassumption | eassumption].
Qed.


Lemma GEq_sims : forall a a', Pars a a' -> forall P g b, GEq P g a b -> exists b', Pars b b' /\ GEq P g a' b'.
Proof.
  induction 1; intros.
  - exists b. split; eauto.
  - destruct (GEq_sim H1 H) as [b1 [? ?]]. destruct (IHPars _ _ _ H3) as [b2 [? ?]]. eauto.
Qed.

Lemma GEq_grade_pars : forall P g a a', GEq P g a a -> Pars a a' -> GEq P g a' a'.
Proof.
  intros. destruct (GEq_sims H0 H) as [b' [? ?]]. eapply GEq_refl1; eauto.
Qed.

Definition Join P g a b := exists c d, Pars a c /\ Pars b d /\ GEq P g c d.

Lemma Join_sym : forall P g a b, Join P g a b -> Join P g b a.
Proof. intros. destruct H as [c [d [? [? ?]]]]. exists d, c. auto using GEq_sym. Qed.

Lemma Join_trans : forall P g a b c, Join P g a b -> Join P g b c -> Join P g a c.
Proof.
  intros. destruct H as [c1 [d1 [? [? ?]]]]. destruct H0 as [c2 [d2 [? [? ?]]]].
  destruct (Pars_confluent H1 H0) as [e [He1 He2]].
  destruct (GEq_sims He1 (GEq_sym H2)) as [c1' [? ?]].
  destruct (GEq_sims He2 H4) as [d2' [? ?]].
  exists c1', d2'. split; [eapply Pars_trans; eauto|]. split; [eapply Pars_trans; eauto|].
  eapply GEq_trans; [apply GEq_sym; eauto | eauto].
Qed.

(* congruence for multi-step *)
Lemma Pars_App : forall a a' p b b', Pars a a' -> Pars b b' -> Pars (a_App a p b) (a_App a' p b').
Proof.
  intros. eapply Pars_trans.
  - apply (@Pars_cong (fun u => a_App u p b)); [intros; constructor; eauto | eauto].
  - apply (@Pars_cong (fun u => a_App a' p u)); [intros; constructor; eauto | eauto].
Qed.
Lemma Pars_Transp : forall a a' b b', Pars a a' -> Pars b b' -> Pars (a_Transp a b) (a_Transp a' b').
Proof.
  intros. eapply Pars_trans.
  - apply (@Pars_cong (fun u => a_Transp u b)); [intros; constructor; eauto | eauto].
  - apply (@Pars_cong (fun u => a_Transp a' u)); [intros; constructor; eauto | eauto].
Qed.
Lemma Pars_SPair : forall a a' p b b', Pars a a' -> Pars b b' -> Pars (a_SPair a p b) (a_SPair a' p b').
Proof.
  intros. eapply Pars_trans.
  - apply (@Pars_cong (fun u => a_SPair u p b)); [intros; constructor; eauto | eauto].
  - apply (@Pars_cong (fun u => a_SPair a' p u)); [intros; constructor; eauto | eauto].
Qed.
Lemma Pars_CEq : forall p a a' b b' p1 A A', Pars a a' -> Pars b b' -> Pars A A' -> Pars (a_CEq p a b p1 A) (a_CEq p a' b' p1 A').
Proof.
  intros. apply (@Pars_trans _ (a_CEq p a' b p1 A)). { apply (@Pars_cong (fun u => a_CEq p u b p1 A)); [intros; constructor; eauto | eauto]. }
  apply (@Pars_trans _ (a_CEq p a' b' p1 A)). { apply (@Pars_cong (fun u => a_CEq p a' u p1 A)); [intros; constructor; eauto | eauto]. }
  apply (@Pars_cong (fun u => a_CEq p a' b' p1 u)); [intros; constructor; eauto | eauto].
Qed.
Lemma Pars_If : forall a a' b b' c c', Pars a a' -> Pars b b' -> Pars c c' -> Pars (a_If a b c) (a_If a' b' c').
Proof.
  intros. apply (@Pars_trans _ (a_If a' b c)). { apply (@Pars_cong (fun u => a_If u b c)); [intros; constructor; eauto | eauto]. }
  apply (@Pars_trans _ (a_If a' b' c)). { apply (@Pars_cong (fun u => a_If a' u c)); [intros; constructor; eauto | eauto]. }
  apply (@Pars_cong (fun u => a_If a' b' u)); [intros; constructor; eauto | eauto].
Qed.
Lemma Pars_T : forall p a a', Pars a a' -> Pars (a_T p a) (a_T p a').
Proof. intros. apply (@Pars_cong (fun u => a_T p u)); [intros; constructor; eauto | eauto]. Qed.
Lemma Pars_Box : forall p a a', Pars a a' -> Pars (a_Box p a) (a_Box p a').
Proof. intros. apply (@Pars_cong (fun u => a_Box p u)); [intros; constructor; eauto | eauto]. Qed.
Lemma Pars_Unbox : forall p a a', Pars a a' -> Pars (a_Unbox p a) (a_Unbox p a').
Proof. intros. apply (@Pars_cong (fun u => a_Unbox p u)); [intros; constructor; eauto | eauto]. Qed.
Lemma Pars_Proj1 : forall p a a', Pars a a' -> Pars (a_Proj1 p a) (a_Proj1 p a').
Proof. intros. apply (@Pars_cong (fun u => a_Proj1 p u)); [intros; constructor; eauto | eauto]. Qed.
Lemma Pars_Proj2 : forall p a a', Pars a a' -> Pars (a_Proj2 p a) (a_Proj2 p a').
Proof. intros. apply (@Pars_cong (fun u => a_Proj2 p u)); [intros; constructor; eauto | eauto]. Qed.

Lemma Pars_beta_Proj2 : forall b a1 p a2, Pars b (a_SPair a1 p a2) -> Pars (a_Proj2 p b) a2.
Proof. intros. pose proof (Pars_lc2 H) as Hl. inversion Hl; subst. eapply Pars_snoc. apply Pars_Proj2; eauto. eapply Par_Proj2Beta; eauto. Qed.

Definition HKcond (K : tm -> tm) := forall L b b',
  (forall y, y `notin` L -> Par (open_tm_wrt_tm b (a_Var_f y)) (open_tm_wrt_tm b' (a_Var_f y))) -> Par (K b) (K b').

Lemma join_binder : forall L P g p b0 b1,
  (forall x, x `notin` L -> Join (x ~ p ++ P) g (open_tm_wrt_tm b0 (a_Var_f x)) (open_tm_wrt_tm b1 (a_Var_f x))) ->
  exists c d, (forall K, HKcond K -> Pars (K b0) (K c)) /\ (forall K, HKcond K -> Pars (K b1) (K d)) /\
     (forall y, y `notin` dom P -> GEq (y ~ p ++ P) g (open_tm_wrt_tm c (a_Var_f y)) (open_tm_wrt_tm d (a_Var_f y))) /\
     (forall y, lc_tm (open_tm_wrt_tm b0 (a_Var_f y))) /\ (forall y, lc_tm (open_tm_wrt_tm b1 (a_Var_f y))).
Proof.
  intros. pick fresh x. destruct (H x ltac:(auto)) as [c [d [Hc [Hd Hg]]]].
  exists (close_tm x c), (close_tm x d).
  assert (Ec : open_tm_wrt_tm (close_tm x c) (a_Var_f x) = c) by (apply open_close; eauto).
  assert (Ed : open_tm_wrt_tm (close_tm x d) (a_Var_f x) = d) by (apply open_close; eauto).
  pose proof (@fv_close c x 0). pose proof (@fv_close d x 0). unfold close_tm in *.
  repeat split.
  - intros. apply Pars_body; auto.
  - intros. apply Pars_body; auto.
  - intros. eapply GEq_rename with (x := x). fsetdec. auto. rewrite Ec; rewrite Ed; auto.
  - intro y. eapply lc_body_any. eapply Pars_lc1; eauto.
  - intro y. eapply lc_body_any. eapply Pars_lc1; eauto.
Qed.

Scheme GDefEq_ind' := Induction for GDefEq Sort Prop
  with CGDefEq_ind' := Induction for CGDefEq Sort Prop.
Combined Scheme GDefEq_mutind from GDefEq_ind', CGDefEq_ind'.

Definition CJoin P g p a b := (p <= g /\ Join P g a b) \/ (~ (p <= g) /\ lc_tm a /\ lc_tm b /\ uniq P).

Ltac jn H := let c := fresh "c" in let d := fresh "d" in destruct H as [c [d [? [? ?]]]].

Lemma GDefEq_join :
  (forall P g a b, GDefEq P g a b -> Join P g a b) /\
  (forall P g p a b, CGDefEq P g p a b -> CJoin P g p a b).
Proof.
  apply GDefEq_mutind; intros; unfold Join in *.
  all: try match goal with |- exists c d, Pars ?a c /\ Pars ?a d /\ _ =>
         solve [exists a, a; split; [apply Pars_refl; auto | split; [apply Pars_refl; auto | econstructor; eauto 2]]] end.
  - (* Sym *) apply Join_sym; auto.
  - (* Trans *) eapply Join_trans; eauto.
  - (* App *) jn H. destruct H0 as [[? Hj]|[? [? [? ?]]]].
    + jn Hj. do 2 eexists. split; [apply Pars_App; eauto|]. split; [apply Pars_App; eauto|].
      apply GEq_AppR; auto.
    + do 2 eexists. split; [apply Pars_App; eauto|]. split; [apply Pars_App; eauto|].
      apply GEq_AppI; auto.
  - (* Abs *) destruct (join_binder H) as [c [d [Hc [Hd [Hg [Hl0 Hl1]]]]]].
    exists (a_Abs psi0 A0 c), (a_Abs psi0 A1 d). split; [|split].
    + apply (Hc (fun b => a_Abs psi0 A0 b)). intros ? ? ? ?. apply (@Par_Abs L0); auto.
    + apply (Hd (fun b => a_Abs psi0 A1 b)). intros ? ? ? ?. apply (@Par_Abs L0); auto.
    + apply (@GEq_Abs (dom P)); auto.
  - (* Pi *) jn H. destruct (join_binder H0) as [c' [d' [Hc [Hd [Hg [Hl0 Hl1]]]]]].
    exists (a_Pi psi0 c c'), (a_Pi psi0 d d'). split; [|split].
    + apply (@Pars_trans _ (a_Pi psi0 c B0)).
      * apply (@Pars_cong (fun u => a_Pi psi0 u B0)); [intros; apply (@Par_Pi empty); auto | auto].
      * apply (Hc (fun b => a_Pi psi0 c b)). intros ? ? ? ?. apply (@Par_Pi L0); eauto.
    + apply (@Pars_trans _ (a_Pi psi0 d B1)).
      * apply (@Pars_cong (fun u => a_Pi psi0 u B1)); [intros; apply (@Par_Pi empty); auto | auto].
      * apply (Hd (fun b => a_Pi psi0 d b)). intros ? ? ? ?. apply (@Par_Pi L0); eauto.
    + apply (@GEq_Pi (dom P)); auto.
  - (* AppAbs *) destruct H as [cc [dd [Hac [Had Hcd]]]].
    destruct (Pars_Abs_inv Had) as [A' [a0' [? [? [L ?]]]]]. subst.
    inversion Hcd; subst.
    assert (exists e0 e1, Pars b0 e0 /\ Pars b1 e1 /\ lc_tm e0 /\ lc_tm e1 /\ (psi0 <= psi -> GEq P psi e0 e1)) as [e0 [e1 [? [? [? [? ?]]]]]].
    { destruct H0 as [[? Hj]|[? [? [? ?]]]].
      - destruct Hj as [c2 [d2 [? [? ?]]]]. exists c2, d2. repeat split; eauto.
      - exists b0, b1. repeat split; eauto. intros; contradiction. }
    exists (open_tm_wrt_tm B0 e0), (open_tm_wrt_tm a0' e1). split; [|split].
    + eapply Pars_snoc. apply Pars_App; eauto.
      eapply Par_AppAbs; eauto.
    + eapply Pars_open_cof; eauto.
    + eapply GEq_Abs_open; eauto.
  - (* Transp *) jn H. jn H0. exists (a_Transp c c0), (a_Transp d d0). split; [apply Pars_Transp|split; [apply Pars_Transp|]]; eauto; econstructor; eauto.
  - (* CEq *) jn H. jn H0. exists (a_CEq psi0 c c0 psi1 A0), (a_CEq psi0 d d0 psi1 A1).
    split; [apply Pars_CEq|split; [apply Pars_CEq|]]; eauto; econstructor; eauto.
  - (* TranspRefl *) destruct H as [cc [dd [Hac [Had Hcd]]]]. destruct H0 as [c0 [d0 [? [? ?]]]].
    assert (dd = a_Refl) by (apply (Pars_atom_inv Had); intuition). subst.
    inversion Hcd; subst.
    exists c0, d0. split; [|split]; auto.
    eapply Pars_snoc. apply Pars_Transp; eauto. apply Par_TranspRefl; eauto.
  - (* T *) jn H. exists (a_T psi0 c), (a_T psi0 d). split; [apply Pars_T|split; [apply Pars_T|]]; eauto; econstructor; eauto.
  - (* Box *) destruct H as [[? Hj]|[? [? [? ?]]]].
    + destruct Hj as [c1 [d1 [? [? ?]]]]. exists (a_Box psi0 c1), (a_Box psi0 d1). split; [apply Pars_Box|split; [apply Pars_Box|]]; eauto; econstructor; eauto.
    + exists (a_Box psi0 a), (a_Box psi0 b). split; [|split]; eauto using Pars_refl. apply GEq_BoxI; auto.
  - (* Unbox *) jn H. exists (a_Unbox psi0 c), (a_Unbox psi0 d). split; [apply Pars_Unbox|split; [apply Pars_Unbox|]]; eauto; econstructor; eauto.
  - (* UnboxBox *) destruct H as [cc [dd [Hac [Had Hcd]]]]. destruct (Pars_Box_inv Had) as [b' [? ?]]. subst.
    inversion Hcd; subst; try contradiction.
    exists a0, b'. split; [|split]; auto.
    eapply Pars_snoc. apply Pars_Unbox; eauto. apply Par_UnboxBox; eauto.
  - (* Proj1Cong *) jn H. exists (a_Proj1 psi0 c), (a_Proj1 psi0 d). split; [apply Pars_Proj1|split; [apply Pars_Proj1|]]; eauto; econstructor; eauto.
  - (* Proj2Cong *) jn H. exists (a_Proj2 psi0 c), (a_Proj2 psi0 d). split; [apply Pars_Proj2|split; [apply Pars_Proj2|]]; eauto; econstructor; eauto.
  - (* Proj1Beta *) destruct H as [cc [dd [Hac [Had Hcd]]]]. destruct (Pars_SPair_inv Had) as [a1' [a2' [? [? ?]]]]. subst.
    inversion Hcd; subst; try contradiction.
    exists a0, a1'. split; [|split]; auto.
    eapply Pars_snoc. apply Pars_Proj1; eauto. eapply Par_Proj1Beta; eauto.
  - (* Proj2Beta *) destruct H as [cc [dd [Hac [Had Hcd]]]]. destruct (Pars_SPair_inv Had) as [a1' [a2' [? [? ?]]]]. subst.
    inversion Hcd; subst; (match goal with H : GEq _ _ ?x a2' |- _ => exists x, a2' end); (split; [|split]); auto;
      eapply Pars_beta_Proj2; eauto.
  - (* SPair *) destruct H0 as [c3 [d3 [? [? ?]]]]. destruct H as [[? Hj]|[? [? [? ?]]]].
    + destruct Hj as [c1 [d1 [? [? ?]]]]. exists (a_SPair c1 psi0 c3), (a_SPair d1 psi0 d3). split; [apply Pars_SPair|split; [apply Pars_SPair|]]; eauto; econstructor; eauto.
    + exists (a_SPair a0 psi0 c3), (a_SPair a1 psi0 d3). split; [apply Pars_SPair|split; [apply Pars_SPair|]]; eauto; apply GEq_SPairI; auto.
  - (* SSigma *) jn H. destruct (join_binder H0) as [c' [d' [Hc [Hd [Hg [Hl0 Hl1]]]]]].
    exists (a_SSigma psi0 c c'), (a_SSigma psi0 d d'). split; [|split].
    + apply (@Pars_trans _ (a_SSigma psi0 c B0)).
      * apply (@Pars_cong (fun u => a_SSigma psi0 u B0)); [intros; apply (@Par_SSigma empty); auto | auto].
      * apply (Hc (fun b => a_SSigma psi0 c b)). intros ? ? ? ?. apply (@Par_SSigma L0); eauto.
    + apply (@Pars_trans _ (a_SSigma psi0 d B1)).
      * apply (@Pars_cong (fun u => a_SSigma psi0 u B1)); [intros; apply (@Par_SSigma empty); auto | auto].
      * apply (Hd (fun b => a_SSigma psi0 d b)). intros ? ? ? ?. apply (@Par_SSigma L0); eauto.
    + apply (@GEq_SSigma (dom P)); auto.
  - (* If *) jn H. jn H0. jn H1. exists (a_If c c0 c1), (a_If d d0 d1).
    split; [apply Pars_If|split; [apply Pars_If|]]; eauto; econstructor; eauto.
  - (* IfTrue *) destruct H as [cc [dd [Hac [Had Hcd]]]]. destruct H0 as [c0 [d0 [? [? ?]]]]. destruct H1 as [c1 [d1 [? [? ?]]]].
    assert (dd = a_True) by (apply (Pars_atom_inv Had); intuition). subst. inversion Hcd; subst.
    exists c0, d0. split; [|split]; auto.
    eapply Pars_snoc. apply Pars_If; eauto. eapply Par_IfTrue; eauto.
  - (* IfFalse *) destruct H as [cc [dd [Hac [Had Hcd]]]]. destruct H0 as [c0 [d0 [? [? ?]]]]. destruct H1 as [c1 [d1 [? [? ?]]]].
    assert (dd = a_False) by (apply (Pars_atom_inv Had); intuition). subst. inversion Hcd; subst.
    exists c1, d1. split; [|split]; auto.
    eapply Pars_snoc. apply Pars_If; eauto. eapply Par_IfFalse; eauto.
  - left. split; auto.
  - right. auto.
Qed.


Ltac cg := first [apply CGE_Leq; solve [eauto 3] | apply CGE_NLeq; solve [eauto 3]].

Ltac gcong :=
  first [ eapply GE_Var; solve [eauto 3] | eapply GE_Type; solve [eauto 3]
        | eapply GE_Refl; solve [eauto 3] | eapply GE_TyUnit; solve [eauto 3]
        | eapply GE_TmUnit; solve [eauto 3] | eapply GE_Bool; solve [eauto 3]
        | eapply GE_True; solve [eauto 3] | eapply GE_False; solve [eauto 3]
        | eapply GE_App; [solve [eauto 3] | cg]
        | eapply GE_Transp; solve [eauto 3]
        | eapply GE_CEq; solve [eauto 3]
        | eapply GE_T; solve [eauto 3]
        | eapply GE_Box; cg
        | eapply GE_Unbox; solve [eauto 3]
        | eapply GE_Proj1Cong; solve [eauto 3]
        | eapply GE_Proj2Cong; solve [eauto 3]
        | eapply GE_SPair; [cg | solve [eauto 3]]
        | eapply GE_If; solve [eauto 3] ].

(* reduction of a graded term is a definitional equality *)
Lemma Par_GDefEq : forall x y, Par x y -> forall P g, GEq P g x x -> GDefEq P g x y.
Proof.
  induction 1; intros P g Hg; inversion Hg; subst; try contradiction.
  all: try solve [gcong].
  all: try solve [pick fresh z and apply GE_Pi; eauto 3].
  all: try solve [pick fresh z and apply GE_Abs; eauto 3].
  all: try solve [pick fresh z and apply GE_SSigma; eauto 3].
  all: try solve [eapply GE_AppAbs; [eauto 3 | cg]].
  all: try solve [eapply GE_TranspRefl; [eapply GE_Refl | ]; eauto 3].
  all: try solve [eapply GE_IfTrue; [eapply GE_True | |]; eauto 3].
  all: try solve [eapply GE_IfFalse; [eapply GE_False | |]; eauto 3].
  all: match goal with H : GEq _ _ (a_Box _ _) _ |- _ => inversion H; subst; try contradiction
                     | H : GEq _ _ (a_SPair _ _ _) _ |- _ => inversion H; subst; try contradiction end.
  all: first [ eapply GE_UnboxBox; [eapply GE_Box; cg | auto]
             | eapply GE_Proj1Beta; [eapply GE_SPair; [cg | eauto 3] | auto]
             | eapply GE_Proj2Beta; eapply GE_SPair; [cg | eauto 3] ].
Qed.

Lemma Pars_GDefEq : forall x y, Pars x y -> forall P g, GEq P g x x -> GDefEq P g x y.
Proof.
  induction 1; intros.
  - apply GEq_GDefEq; auto.
  - eapply GE_Trans. eapply Par_GDefEq; eauto. apply IHPars.
    destruct (GEq_sim H1 H) as [b' [? ?]]. eapply GEq_refl1; eauto.
Qed.

Definition CGrade P g p a := (p <= g -> GEq P g a a) /\ lc_tm a /\ uniq P.

Lemma GDefEq_graded :
  (forall P g a b, GDefEq P g a b -> GEq P g a a /\ GEq P g b b) /\
  (forall P g p a b, CGDefEq P g p a b -> CGrade P g p a /\ CGrade P g p b).
Proof.
  apply GDefEq_mutind; intros; unfold CGrade in *; dsplit.
  all: try solve [split; econstructor; eauto 3].
  - split; auto.
  - split; auto.
  - (* App *) destruct (le_dec psi0 psi).
    + split; apply GEq_AppR; auto.
    + split; apply GEq_AppI; auto.
  - (* Abs *) split; apply (@GEq_Abs L); auto; intros; edestruct H; eauto.
  - split; apply (@GEq_Pi L); auto; intros; edestruct H0; eauto.
  - (* AppAbs *) split.
    + destruct (le_dec psi0 psi); [apply GEq_AppR | apply GEq_AppI]; auto.
    + eapply GEq_Abs_open; eauto.
  - split; auto. apply GEq_Transp; auto.
  - destruct (le_dec psi0 psi).
    + split; apply GEq_BoxR; auto.
    + split; apply GEq_BoxI; auto.
  - match goal with H : GEq _ _ (a_Box _ _) _ |- _ => inversion H; subst; try contradiction end.
    split; auto. apply GEq_Unbox; auto.
  - match goal with H : GEq _ _ (a_SPair _ _ _) _ |- _ => inversion H; subst; try contradiction end.
    split; auto. apply GEq_Proj1; auto.
  - match goal with H : GEq _ _ (a_SPair _ _ _) _ |- _ => inversion H; subst; try contradiction end.
    + split; auto. apply GEq_Proj2; auto.
    + split; auto. apply GEq_Proj2; auto.
  - destruct (le_dec psi0 psi).
    + split; apply GEq_SPairR; auto.
    + split; apply GEq_SPairI; auto.
  - split; apply (@GEq_SSigma L); auto; intros; edestruct H0; eauto.
  - split; auto. apply GEq_If; auto.
  - split; auto. apply GEq_If; auto.
  - repeat split; intros; auto; eauto using GEq_lc1, GEq_uniq.
  - repeat split; intros; auto; contradiction.
Qed.

Lemma GDefEq_graded1 : forall P g a b, GDefEq P g a b -> GEq P g a a.
Proof. intros. apply GDefEq_graded in H. tauto. Qed.
Lemma GDefEq_graded2 : forall P g a b, GDefEq P g a b -> GEq P g b b.
Proof. intros. apply GDefEq_graded in H. tauto. Qed.

(* equality at grades above p *)
Inductive DEA (P : econtext) (p : grade) : tm -> tm -> Prop :=
 | DEA_one : forall g a b, p <= g -> GDefEq P g a b -> DEA P p a b
 | DEA_trans : forall a b c, DEA P p a b -> DEA P p b c -> DEA P p a c.

Lemma DEA_sym : forall P p a b, DEA P p a b -> DEA P p b a.
Proof. induction 1. eapply DEA_one; eauto. apply GE_Sym; auto. eapply DEA_trans; eauto. Qed.

Lemma DefEq_sym : forall P a b, DefEq P a b -> DefEq P b a.
Proof. induction 1. eapply E_One. apply GE_Sym; eauto. eapply E_Trans; eauto. Qed.

Definition M (P : econtext) (x y : tm) : Prop :=
  match x with
  | a_Pi p A1 B1 => exists A2 B2, y = a_Pi p A2 B2 /\ DefEq P A1 A2 /\
      exists L, forall z, z `notin` L -> DefEq (z ~ p ++ P) (open_tm_wrt_tm B1 (a_Var_f z)) (open_tm_wrt_tm B2 (a_Var_f z))
  | a_SSigma p A1 B1 => exists A2 B2, y = a_SSigma p A2 B2 /\ DefEq P A1 A2 /\
      exists L, forall z, z `notin` L -> DefEq (z ~ p ++ P) (open_tm_wrt_tm B1 (a_Var_f z)) (open_tm_wrt_tm B2 (a_Var_f z))
  | a_T p A1 => exists A2, y = a_T p A2 /\ DefEq P A1 A2
  | a_CEq p a1 b1 p1 A1 => exists a2 b2 A2, y = a_CEq p a2 b2 p1 A2 /\ DEA P p a1 a2 /\ DEA P p b1 b2
  | a_Type s => y = a_Type s
  | a_TyUnit => y = a_TyUnit
  | a_Bool => y = a_Bool
  | _ => True
  end.

Lemma M_trans : forall P x y z, M P x y -> M P y z -> M P x z.
Proof.
  intros. destruct x; simpl in *; auto; dsplit; subst; simpl in *; auto.
  - destruct H as [A2 [B2 [? [? [L ?]]]]]. subst. simpl in H0.
    destruct H0 as [A3 [B3 [? [? [L' ?]]]]]. subst.
    exists A3, B3. split; auto. split. eapply E_Trans; eauto. exists (L \u L'). intros. eapply E_Trans; eauto.
  - destruct H as [a2 [b2 [A2 [? [? ?]]]]]. subst. simpl in H0.
    destruct H0 as [a3 [b3 [A3 [? [? ?]]]]]. subst.
    exists a3, b3, A3. split; auto. split; eapply DEA_trans; eauto.
  - destruct H as [A2 [? ?]]. subst. simpl in H0. destruct H0 as [A3 [? ?]]. subst.
    exists A3. split; auto. eapply E_Trans; eauto.
  - destruct H as [A2 [B2 [? [? [L ?]]]]]. subst. simpl in H0.
    destruct H0 as [A3 [B3 [? [? [L' ?]]]]]. subst.
    exists A3, B3. split; auto. split. eapply E_Trans; eauto. exists (L \u L'). intros. eapply E_Trans; eauto.
Qed.

Definition Conv P a b := forall a', Pars a a' -> exists b', Pars b b' /\ M P a' b'.

Lemma Conv_trans : forall P a b c, Conv P a b -> Conv P b c -> Conv P a c.
Proof.
  unfold Conv. intros. destruct (H _ H1) as [b' [? ?]]. destruct (H0 _ H2) as [c' [? ?]].
  exists c'. split; auto. eapply M_trans; eauto.
Qed.

Lemma Pars_DefEq : forall P g x y, Pars x y -> GEq P g x x -> DefEq P x y.
Proof. intros. eapply E_One. eapply Pars_GDefEq; eauto. Qed.

(* the key step: a single link *)
Lemma GDefEq_Conv : forall P g a b, GDefEq P g a b -> Conv P a b.
Proof.
  intros P g a b H. unfold Conv. intros a' Ha'.
  destruct (proj1 GDefEq_join _ _ _ _ H) as [c [d [Hac [Hbd Hcd]]]].
  pose proof (GDefEq_graded1 H) as Ga.
  destruct (Pars_confluent Ha' Hac) as [e [Ha'e Hce]].
  destruct (GEq_sims Hce Hcd) as [d' [Hdd' Hed']].
  exists d'. split. eapply Pars_trans; eauto.
  pose proof (GEq_grade_pars Ga Ha') as Ga'.
  destruct a'; simpl; auto.
  - assert (e = a_TyUnit) by (apply (Pars_atom_inv Ha'e); intuition). subst. inversion Hed'; auto.
  - (* Pi *)
    destruct (Pars_Pi_inv Ha'e) as [A' [B' [? [? [L ?]]]]]. subst.
    inversion Hed'; subst. inversion Ga'; subst.
    exists A1, B1. split; auto. split.
    + eapply E_Trans. eapply Pars_DefEq; eauto. eapply E_One. apply GEq_GDefEq; eauto.
    + exists (L \u L0 \u L1). intros.
      eapply E_Trans; [eapply Pars_DefEq | eapply E_One; apply GEq_GDefEq]; match goal with H : forall x, x `notin` _ -> _ |- _ => apply H; fsetdec end.
  - assert (e = a_Type s) by (apply (Pars_atom_inv Ha'e); intuition eauto). subst. inversion Hed'; auto.
  - (* CEq *)
    destruct (Pars_CEq_inv Ha'e) as [a2 [b2 [A2 [? [? [? ?]]]]]]. subst.
    inversion Hed'; subst. inversion Ga'; subst.
    exists a1, b1, A1. split; auto. split.
    + eapply DEA_one; eauto. eapply GE_Trans. eapply Pars_GDefEq; eauto. apply GEq_GDefEq; eauto.
    + eapply DEA_one; eauto. eapply GE_Trans. eapply Pars_GDefEq; eauto. apply GEq_GDefEq; eauto.
  - destruct (Pars_T_inv Ha'e) as [A' [? ?]]. subst. inversion Hed'; subst. inversion Ga'; subst.
    exists B. split; auto.
    eapply E_Trans. eapply Pars_DefEq; eauto. eapply E_One. apply GEq_GDefEq; eauto.
  - destruct (Pars_SSigma_inv Ha'e) as [A' [B' [? [? [L ?]]]]]. subst.
    inversion Hed'; subst. inversion Ga'; subst.
    exists A1, B1. split; auto. split.
    + eapply E_Trans. eapply Pars_DefEq; eauto. eapply E_One. apply GEq_GDefEq; eauto.
    + exists (L \u L0 \u L1). intros.
      eapply E_Trans; [eapply Pars_DefEq | eapply E_One; apply GEq_GDefEq]; match goal with H : forall x, x `notin` _ -> _ |- _ => apply H; fsetdec end.
  - assert (e = a_Bool) by (apply (Pars_atom_inv Ha'e); intuition). subst. inversion Hed'; auto.
Qed.

Lemma DefEq_Conv : forall P a b, DefEq P a b -> Conv P a b /\ Conv P b a.
Proof.
  induction 1; dsplit.
  - split; eapply GDefEq_Conv; eauto. apply GE_Sym; eauto.
  - split; eapply Conv_trans; eauto.
Qed.

Lemma DefEq_graded2 : forall P a b, DefEq P a b -> exists g, GEq P g b b.
Proof. induction 1; eauto using GDefEq_graded2. Qed.
Lemma DefEq_graded1 : forall P a b, DefEq P a b -> exists g, GEq P g a a.
Proof. induction 1; eauto using GDefEq_graded1. Qed.

Ltac cof_apply := match goal with H : forall x, x `notin` _ -> _ |- _ => apply H; fsetdec end.

Lemma Pi_inj : forall P p A B p' A' B', DefEq P (a_Pi p A B) (a_Pi p' A' B') ->
  p = p' /\ DefEq P A A' /\ exists L, forall x, x `notin` L ->
     DefEq (x ~ p ++ P) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)).
Proof.
  intros. destruct (DefEq_graded1 H) as [g1 G1]. destruct (DefEq_graded2 H) as [g G].
  destruct (proj1 (DefEq_Conv H) (a_Pi p A B)) as [X [HX HM]]. eauto.
  simpl in HM. destruct HM as [A2 [B2 [? [? [L ?]]]]]. subst.
  destruct (Pars_Pi_inv HX) as [A3 [B3 [Heq [? [L' ?]]]]]. inversion Heq; subst.
  inversion G; subst.
  split; auto. split.
  - eapply E_Trans; eauto. apply DefEq_sym. eapply Pars_DefEq; eauto.
  - exists (L \u L' \u L0). intros. eapply E_Trans. cof_apply.
    apply DefEq_sym. eapply Pars_DefEq; cof_apply.
Qed.

Lemma SSigma_inj : forall P p A B p' A' B', DefEq P (a_SSigma p A B) (a_SSigma p' A' B') ->
  p = p' /\ DefEq P A A' /\ exists L, forall x, x `notin` L ->
     DefEq (x ~ p ++ P) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)).
Proof.
  intros. destruct (DefEq_graded1 H) as [g1 G1]. destruct (DefEq_graded2 H) as [g G].
  destruct (proj1 (DefEq_Conv H) (a_SSigma p A B)) as [X [HX HM]]. eauto.
  simpl in HM. destruct HM as [A2 [B2 [? [? [L ?]]]]]. subst.
  destruct (Pars_SSigma_inv HX) as [A3 [B3 [Heq [? [L' ?]]]]]. inversion Heq; subst.
  inversion G; subst.
  split; auto. split.
  - eapply E_Trans; eauto. apply DefEq_sym. eapply Pars_DefEq; eauto.
  - exists (L \u L' \u L0). intros. eapply E_Trans. cof_apply.
    apply DefEq_sym. eapply Pars_DefEq; cof_apply.
Qed.

Lemma T_inj : forall P p A p' A', DefEq P (a_T p A) (a_T p' A') -> p = p' /\ DefEq P A A'.
Proof.
  intros. destruct (DefEq_graded1 H) as [g1 G1]. destruct (DefEq_graded2 H) as [g G].
  destruct (proj1 (DefEq_Conv H) (a_T p A)) as [X [HX HM]]. eauto.
  simpl in HM. destruct HM as [A2 [? ?]]. subst.
  destruct (Pars_T_inv HX) as [A3 [Heq ?]]. inversion Heq; subst.
  inversion G; subst.
  split; auto. eapply E_Trans; eauto. apply DefEq_sym. eapply Pars_DefEq; eauto.
Qed.

Lemma CEq_inj : forall P p a b p1 A p' a' b' p1' A', DefEq P (a_CEq p a b p1 A) (a_CEq p' a' b' p1' A') ->
  p = p' /\ p1 = p1' /\ DEA P p a a' /\ DEA P p b b'.
Proof.
  intros. destruct (DefEq_graded1 H) as [g1 G1]. destruct (DefEq_graded2 H) as [g G].
  destruct (proj1 (DefEq_Conv H) (a_CEq p a b p1 A)) as [X [HX HM]]. eauto.
  simpl in HM. destruct HM as [a2 [b2 [A2 [? [? ?]]]]]. subst.
  destruct (Pars_CEq_inv HX) as [a3 [b3 [A3 [Heq [? [? ?]]]]]]. inversion Heq; subst.
  inversion G; subst.
  repeat split; auto.
  - eapply DEA_trans; eauto. apply DEA_sym. eapply DEA_one; eauto. eapply Pars_GDefEq; eauto.
  - eapply DEA_trans; eauto. apply DEA_sym. eapply DEA_one; eauto. eapply Pars_GDefEq; eauto.
Qed.

Definition hd (a : tm) : nat :=
  match a with
  | a_Pi _ _ _ => 1
  | a_SSigma _ _ _ => 2
  | a_T _ _ => 3
  | a_CEq _ _ _ _ _ => 4
  | a_Type _ => 5
  | a_TyUnit => 6
  | a_Bool => 7
  | _ => 0
  end.

Lemma Pars_hd : forall Y Y', Pars Y Y' -> hd Y <> 0 -> hd Y' = hd Y.
Proof.
  intros. destruct Y; simpl in H0; try congruence.
  - rewrite (Pars_atom_inv H); auto.
  - destruct (Pars_Pi_inv H) as [? [? [? _]]]. subst; auto.
  - rewrite (Pars_atom_inv H); eauto 7.
  - destruct (Pars_CEq_inv H) as [? [? [? [? _]]]]. subst; auto.
  - destruct (Pars_T_inv H) as [? [? _]]. subst; auto.
  - destruct (Pars_SSigma_inv H) as [? [? [? _]]]. subst; auto.
  - rewrite (Pars_atom_inv H); auto 8.
Qed.

Lemma DefEq_hd : forall P X Y, DefEq P X Y -> hd X <> 0 -> hd Y <> 0 -> hd X = hd Y.
Proof.
  intros. destruct (DefEq_graded1 H) as [g1 G1].
  destruct (proj1 (DefEq_Conv H) X) as [Y' [HY HM]]. eauto.
  rewrite <- (Pars_hd HY H1).
  destruct X; simpl in H0; try congruence; simpl in HM; dsplit; subst; simpl; auto;
  repeat match goal with H : exists _, _ |- _ => destruct H end; dsplit; subst; auto.
Qed.


Lemma GDefEq_regular : forall P g a b, GDefEq P g a b -> uniq P /\ lc_tm a /\ lc_tm b.
Proof.
  intros. destruct (proj1 GDefEq_graded _ _ _ _ H). repeat split; eauto.
Qed.
Lemma CGDefEq_regular : forall P g p a b, CGDefEq P g p a b -> uniq P /\ lc_tm a /\ lc_tm b.
Proof.
  intros. destruct (proj2 GDefEq_graded _ _ _ _ _ H) as [[? [? ?]] [? [? ?]]]. auto.
Qed.

Lemma CGDefEq_sym : forall P g p a b, CGDefEq P g p a b -> CGDefEq P g p b a.
Proof. intros. inversion H; subst. apply CGE_Leq; auto. apply GE_Sym; auto. apply CGE_NLeq; auto. Qed.
Lemma CGDefEq_refl1 : forall P g p a b, CGDefEq P g p a b -> CGDefEq P g p a a.
Proof.
  intros. inversion H; subst. apply CGE_Leq; auto. eapply GE_Trans; eauto. apply GE_Sym; auto.
  apply CGE_NLeq; auto.
Qed.

Ltac gd_simple :=
  first [ eapply GE_Var; solve [eauto 3] | eapply GE_Type; solve [eauto 3]
        | eapply GE_Refl; solve [eauto 3] | eapply GE_TyUnit; solve [eauto 3]
        | eapply GE_TmUnit; solve [eauto 3] | eapply GE_Bool; solve [eauto 3]
        | eapply GE_True; solve [eauto 3] | eapply GE_False; solve [eauto 3]
        | eapply GE_App; solve [eauto 3]
        | eapply GE_AppAbs; solve [eauto 3]
        | eapply GE_Transp; solve [eauto 3]
        | eapply GE_CEq; solve [eauto 3]
        | eapply GE_TranspRefl; solve [eauto 3]
        | eapply GE_T; solve [eauto 3]
        | eapply GE_Box; solve [eauto 3]
        | eapply GE_Unbox; solve [eauto 3]
        | eapply GE_UnboxBox; solve [eauto 3]
        | eapply GE_Proj1Cong; solve [eauto 3]
        | eapply GE_Proj2Cong; solve [eauto 3]
        | eapply GE_Proj1Beta; solve [eauto 3]
        | eapply GE_Proj2Beta; solve [eauto 3]
        | eapply GE_SPair; solve [eauto 3]
        | eapply GE_If; solve [eauto 3]
        | eapply GE_IfTrue; solve [eauto 3]
        | eapply GE_IfFalse; solve [eauto 3]
        | eapply CGE_Leq; solve [eauto 3]
        | eapply CGE_NLeq; solve [eauto 3]
        | eapply GE_Sym; solve [eauto 3]
        | eapply GE_Trans; solve [eauto 3] ].

Lemma GDefEq_weaken_mut :
  (forall P g a b, GDefEq P g a b -> forall P1 P2 P3, P = P2 ++ P1 -> uniq (P2 ++ P3 ++ P1) -> GDefEq (P2 ++ P3 ++ P1) g a b) /\
  (forall P g p a b, CGDefEq P g p a b -> forall P1 P2 P3, P = P2 ++ P1 -> uniq (P2 ++ P3 ++ P1) -> CGDefEq (P2 ++ P3 ++ P1) g p a b).
Proof.
  apply GDefEq_mutind; intros; subst.
  all: try solve [gd_simple].
  all: try solve [eapply GE_Var; eauto; apply binds_weaken; auto].
  all: try solve [pick fresh x and apply GE_Abs; auto; rewrite_env ((x ~ psi0 ++ P2) ++ P3 ++ P1); match goal with H : forall x, x `notin` _ -> forall _ _ _, _ |- _ => eapply H; eauto; simpl_env; solve_uniq end].
  all: first [pick fresh x and apply GE_Pi | pick fresh x and apply GE_SSigma]; [solve [eauto 3] | rewrite_env ((x ~ psi0 ++ P2) ++ P3 ++ P1); match goal with H : forall x, x `notin` _ -> forall _ _ _, _ |- _ => eapply H; eauto; simpl_env; solve_uniq end].
Qed.

Lemma GDefEq_weaken : forall P1 P2 P3 g a b, GDefEq (P2 ++ P1) g a b -> uniq (P2 ++ P3 ++ P1) -> GDefEq (P2 ++ P3 ++ P1) g a b.
Proof. intros. eapply GDefEq_weaken_mut; eauto. Qed.

Lemma GDefEq_subst_mut :
  (forall P g a1 a2, GDefEq P g a1 a2 -> forall P1 P2 x p u1 u2, P = P2 ++ x ~ p ++ P1 -> CGDefEq P1 g p u1 u2 ->
     GDefEq (P2 ++ P1) g (subst_tm u1 x a1) (subst_tm u2 x a2)) /\
  (forall P g p0 a1 a2, CGDefEq P g p0 a1 a2 -> forall P1 P2 x p u1 u2, P = P2 ++ x ~ p ++ P1 -> CGDefEq P1 g p u1 u2 ->
     CGDefEq (P2 ++ P1) g p0 (subst_tm u1 x a1) (subst_tm u2 x a2)).
Proof.
  apply GDefEq_mutind; intros; subst; simpl.
  all: match goal with H : CGDefEq _ _ _ ?u1 ?u2 |- _ =>
         pose proof (CGDefEq_regular H) as [? [? ?]]; pose proof (CGDefEq_sym H); pose proof (CGDefEq_refl1 H) end.
  all: try solve [gd_simple].
  - (* Var *) match goal with |- context [is_left ?t] => destruct t end; simpl; subst.
    + match goal with Hb : binds ?y ?q (?P2 ++ ?y ~ ?p ++ ?P1) |- _ => assert (q = p) by (eapply binds_mid_eq; eauto); subst end.
      match goal with H : CGDefEq _ _ _ u1 u2 |- _ => inversion H; subst; try contradiction end.
      rewrite_env (nil ++ P2 ++ P1). apply GDefEq_weaken; simpl_env; eauto using uniq_remove_mid.
    + eapply GE_Var; eauto using uniq_remove_mid.
  - pick fresh y and apply GE_Abs; eauto using lc_subst.
    rewrite <- !subst_open_var; auto. rewrite_env ((y ~ psi0 ++ P2) ++ P1).
    match goal with H : forall x, x `notin` _ -> forall _ _ _ _ _ _, _ |- _ => eapply H; eauto; simpl_env; reflexivity end.
  - pick fresh y and apply GE_Pi; eauto.
    rewrite <- !subst_open_var; auto. rewrite_env ((y ~ psi0 ++ P2) ++ P1).
    match goal with H : forall x, x `notin` _ -> forall _ _ _ _ _ _, _ |- _ => eapply H; eauto; simpl_env; reflexivity end.
  - rewrite subst_open; auto. eapply GE_AppAbs; eauto.
  - eapply GE_CEq; eauto using lc_subst.
  - pick fresh y and apply GE_SSigma; eauto.
    rewrite <- !subst_open_var; auto. rewrite_env ((y ~ psi0 ++ P2) ++ P1).
    match goal with H : forall x, x `notin` _ -> forall _ _ _ _ _ _, _ |- _ => eapply H; eauto; simpl_env; reflexivity end.
  - apply CGE_NLeq; eauto using lc_subst, uniq_remove_mid.
Qed.

Lemma GDefEq_subst : forall P1 P2 x p u1 u2 g a1 a2, GDefEq (P2 ++ x ~ p ++ P1) g a1 a2 -> CGDefEq P1 g p u1 u2 ->
  GDefEq (P2 ++ P1) g (subst_tm u1 x a1) (subst_tm u2 x a2).
Proof. intros. eapply GDefEq_subst_mut; eauto. Qed.

Lemma DefEq_weaken : forall P1 P2 P3 a b, DefEq (P2 ++ P1) a b -> uniq (P2 ++ P3 ++ P1) -> DefEq (P2 ++ P3 ++ P1) a b.
Proof.
  intros. remember (P2 ++ P1) as P. induction H; subst.
  - eapply E_One. apply GDefEq_weaken; eauto.
  - eapply E_Trans; eauto.
Qed.

(* substitution of the same term, with a grading witness for every level above p *)
Lemma DefEq_subst : forall P1 P2 x p u a1 a2, DefEq (P2 ++ x ~ p ++ P1) a1 a2 ->
  lc_tm u -> uniq P1 -> (forall g, p <= g -> GDefEq P1 g u u) ->
  DefEq (P2 ++ P1) (subst_tm u x a1) (subst_tm u x a2).
Proof.
  intros. remember (P2 ++ x ~ p ++ P1) as P. induction H; subst.
  - eapply E_One. eapply GDefEq_subst; eauto.
    destruct (le_dec p psi). apply CGE_Leq; auto. apply CGE_NLeq; auto.
  - eapply E_Trans; eauto.
Qed.


Scheme Ctx_ind' := Induction for Ctx Sort Prop
  with Typing_ind' := Induction for Typing Sort Prop.
Combined Scheme Typing_mutind from Ctx_ind', Typing_ind'.

Lemma labels_cons : forall x p A (W:context), labels (x ~ (p, A) ++ W) = x ~ p ++ labels W.
Proof. reflexivity. Qed.
Lemma labels_app : forall (W1 W2:context), labels (W1 ++ W2) = labels W1 ++ labels W2.
Proof. intros. unfold labels. apply map_app. Qed.
Lemma dom_labels : forall (W:context), dom (labels W) [=] dom W.
Proof. intros. unfold labels. intro. apply dom_map. Qed.
Lemma uniq_labels : forall (W:context), uniq W -> uniq (labels W).
Proof. intros. unfold labels. apply uniq_map_2; auto. Qed.
Lemma binds_labels : forall x p A (W:context), binds x (p, A) W -> binds x p (labels W).
Proof. intros. unfold labels. eapply binds_map_2 with (f := fun '(u, s) => u) in H. auto. Qed.
Hint Resolve uniq_labels binds_labels : core.

Lemma Ctx_uniq : forall W, Ctx W -> uniq W.
Proof. induction 1; auto. Qed.
Hint Resolve Ctx_uniq : core.

Lemma Typing_Ctx : forall W psi a A, Typing W psi a A -> Ctx W.
Proof. induction 1; auto. Qed.
Hint Resolve Typing_Ctx : core.

Lemma Typing_lc_mut :
  (forall W, Ctx W -> forall x p A, binds x (p, A) W -> lc_tm A) /\
  (forall W psi a A, Typing W psi a A -> lc_tm a /\ lc_tm A).
Proof.
  apply Typing_mutind; intros; dsplit; try solve [repeat split; eauto 2].
  - match goal with H : binds _ _ nil |- _ => inversion H end.
  - match goal with H : binds _ _ (_ ++ _) |- _ => destruct H as [Hb|Hb]; [inversion Hb; subst; auto | eauto 3] end.
  - split; auto. eapply lc_Pi_cof; eauto 3. intros; edestruct H0; eauto 3.
  - match goal with H : lc_tm (a_Pi _ _ _) |- _ => inversion H; subst end.
    split; auto. eapply lc_Abs_cof; eauto 3. intros; edestruct H; eauto 3.
  - split; auto. match goal with H : lc_tm (a_Pi _ _ _) |- _ => inversion H; subst end. apply lc_open_body; auto.
  - split; auto. match goal with H : lc_tm (a_CEq _ _ _ _ _) |- _ => inversion H; subst end. apply lc_open_body; auto.
    eapply lc_cof. intros. edestruct H; eauto 3.
  - match goal with H : lc_tm (a_T _ _) |- _ => inversion H; subst end. auto.
  - split; auto. eapply lc_SSigma_cof; eauto 3. intros; edestruct H0; eauto 3.
  - match goal with H : lc_tm (a_SSigma _ _ _) |- _ => inversion H; subst end. auto.
  - match goal with H : lc_tm (a_SSigma _ _ _) |- _ => inversion H; subst end. split; auto. apply lc_open_body; auto.
Qed.

Lemma Typing_lc1 : forall W psi a A, Typing W psi a A -> lc_tm a. Proof. apply Typing_lc_mut. Qed.
Lemma Typing_lc2 : forall W psi a A, Typing W psi a A -> lc_tm A. Proof. apply Typing_lc_mut. Qed.
Hint Resolve Typing_lc1 Typing_lc2 : core.

Lemma Typing_fv_mut :
  (forall W, Ctx W -> forall x p A, binds x (p, A) W -> fv_tm A [<=] dom W) /\
  (forall W psi a A, Typing W psi a A -> fv_tm a [<=] dom W /\ fv_tm A [<=] dom W).
Proof.
  apply Typing_mutind; intros; dsplit; simpl in *.
  all: try solve [split; fsetdec].
  - inversion H.
  - destruct H1 as [Hb|Hb]; [inversion Hb; subst; fsetdec | pose proof (H _ _ _ Hb); fsetdec].
  - split; [|eauto]. apply binds_In in b. fsetdec.
  - split; [|fsetdec]. pick fresh y. destruct (H0 y ltac:(auto)). simpl in *.
    pose proof (@fv_open_lower B (a_Var_f y) 0). unfold open_tm_wrt_tm in *. fsetdec.
  - simpl in H1. split; [|auto]. pick fresh y. destruct (H y ltac:(auto)). simpl in *.
    pose proof (@fv_open_lower b (a_Var_f y) 0). unfold open_tm_wrt_tm in *. fsetdec.
  - split; [fsetdec|]. pose proof (@fv_open_upper B a 0). unfold open_tm_wrt_tm in *. fsetdec.
  - split; [fsetdec|].
    assert (HB : fv_tm B [<=] dom W).
    { pick fresh y. destruct (H y ltac:(auto)) as [Hy _]. simpl in Hy.
      pose proof (@fv_open_lower B (a_Var_f y) 0) as Hl. unfold open_tm_wrt_tm in *.
      clear - Hy Hl Fr. fsetdec. }
    pose proof (@fv_open_upper B a1 0) as Hu. unfold open_tm_wrt_tm in *.
    match goal with H : ?S [<=] dom W |- _ => match S with context [fv_tm a1] => clear - HB Hu H; fsetdec end end.
  - split; [|fsetdec]. pick fresh y. destruct (H0 y ltac:(auto)). simpl in *.
    pose proof (@fv_open_lower B (a_Var_f y) 0). unfold open_tm_wrt_tm in *. fsetdec.
  - split; [fsetdec|]. pose proof (@fv_open_upper B (a_Proj1 psi0 a) 0). unfold open_tm_wrt_tm in *. simpl in *. fsetdec.
Qed.

Lemma Typing_fv1 : forall W psi a A, Typing W psi a A -> fv_tm a [<=] dom W. Proof. apply Typing_fv_mut. Qed.
Lemma Typing_fv2 : forall W psi a A, Typing W psi a A -> fv_tm A [<=] dom W. Proof. apply Typing_fv_mut. Qed.
Lemma Ctx_fv : forall W x p A, Ctx W -> binds x (p, A) W -> fv_tm A [<=] dom W.
Proof. intros. apply (proj1 Typing_fv_mut W H x p A H0). Qed.

Lemma Typing_raise : forall W psi a A, Typing W psi a A -> forall psi', psi <= psi' -> Typing W psi' a A.
Proof.
  induction 1; intros.
  all: try solve [econstructor; eauto 2 using le_trans].
  all: try solve [eapply T_Var with (psi0 := psi0); eauto; eapply le_trans; eauto].
  all: try solve [pick fresh x and apply T_Pi; eauto].
  all: try solve [pick fresh x and apply T_Abs; eauto].
  all: try solve [eapply T_CEq; eauto; eapply le_trans; eauto].
  all: try solve [pick fresh x and apply T_Transp; eauto].
  all: try solve [eapply T_Unbox; eauto; eapply le_trans; eauto].
  all: try solve [pick fresh x and apply T_SSigma; eauto].
  all: try solve [eapply T_Proj1; eauto; eapply le_trans; eauto].
Qed.

Ltac lab_body :=
  match goal with
  | H : forall x, x `notin` _ -> forall g, _ -> GEq (labels (x ~ (?p, ?A) ++ ?W)) _ _ _
    |- GEq (?y ~ ?p ++ labels ?W) _ _ _ =>
      change (y ~ p ++ labels W) with (labels (y ~ (p, A) ++ W)); apply H; auto
  end.

Lemma Typing_GEq : forall W psi a A, Typing W psi a A -> forall g, psi <= g -> GEq (labels W) g a a.
Proof.
  induction 1; intros g Hg;
  match goal with |- GEq (labels ?W) _ _ _ => assert (Hu : uniq (labels W)) by (apply uniq_labels; apply Ctx_uniq;
     first [assumption | match goal with H : Typing W _ _ _ |- _ => exact (Typing_Ctx H) end]) end.
  all: try solve [econstructor; eauto 2].
  all: try solve [eauto 3].
  all: try solve [eapply GEq_Var; eauto; eapply le_trans; eauto].
  all: try solve [pick fresh x and apply GEq_Pi; [eauto | lab_body]].
  all: try solve [match goal with H : Typing _ _ (a_Pi _ _ _) _ |- _ => pose proof (Typing_lc1 H) as HP end; inversion HP; subst;
    pick fresh x and apply GEq_Abs; [auto | auto | lab_body]].
  all: try solve [destruct (le_dec psi0 g); [apply GEq_AppR | apply GEq_AppI]; eauto].
  all: try solve [apply GEq_CEq; eauto; [apply IHTyping1 | apply IHTyping2];
                  repeat (eapply le_trans; [eassumption|]); auto].
  all: try solve [destruct (le_dec psi0 g); [apply GEq_BoxR | apply GEq_BoxI]; eauto].
  all: try solve [apply GEq_Unbox; eauto; eapply le_trans; eauto].
  all: try solve [pick fresh x and apply GEq_SSigma; [eauto | lab_body]].
  all: try solve [destruct (le_dec psi0 g); [apply GEq_SPairR | apply GEq_SPairI]; eauto].
  all: try solve [apply GEq_Proj1; eauto; eapply le_trans; eauto].
  all: assert (psi0 <= g) by (eapply le_trans; [eassumption | eassumption]);
       assert (psi1 <= g) by (eapply le_trans; [eassumption | eassumption]).
  all: apply GEq_CEq; eauto.
Qed.

Lemma Typing_GDefEq : forall W psi a A, Typing W psi a A -> forall g, psi <= g -> GDefEq (labels W) g a a.
Proof. intros. apply GEq_GDefEq. eapply Typing_GEq; eauto. Qed.

Lemma Typing_DefEq_refl : forall W psi a A, Typing W psi a A -> DefEq (labels W) a a.
Proof. intros. eapply E_One. eapply Typing_GDefEq; eauto. Qed.

Lemma Pi_gen : forall W psi p A B C, Typing W psi (a_Pi p A B) C ->
  exists s1 L s2, Typing W psi A (a_Type s1) /\
    (forall x, x `notin` L -> Typing (x ~ (p, A) ++ W) psi (open_tm_wrt_tm B (a_Var_f x)) (a_Type s2)).
Proof. intros. dependent induction H; eauto 6. Qed.

Lemma SSigma_gen : forall W psi p A B C, Typing W psi (a_SSigma p A B) C ->
  exists s1 L s2, Typing W psi A (a_Type s1) /\
    (forall x, x `notin` L -> Typing (x ~ (p, A) ++ W) psi (open_tm_wrt_tm B (a_Var_f x)) (a_Type s2)).
Proof. intros. dependent induction H; eauto 6. Qed.

Lemma T_gen : forall W psi p A C, Typing W psi (a_T p A) C -> exists s1, Typing W psi A (a_Type s1).
Proof. intros. dependent induction H; eauto. Qed.

Lemma CEq_gen : forall W psi p0 a b p1 A C, Typing W psi (a_CEq p0 a b p1 A) C ->
  Typing W p1 a A /\ Typing W p1 b A /\ (exists psi2 s1, Typing W psi2 A (a_Type s1)) /\ p1 <= p0 /\ p0 <= psi.
Proof. intros. dependent induction H; [eapply IHTyping1; eauto | repeat split; eauto]. Qed.

Lemma Typing_weaken : forall W psi a A, Typing W psi a A ->
  forall W1 W2 W3, W = W2 ++ W1 -> Ctx (W2 ++ W3 ++ W1) -> Typing (W2 ++ W3 ++ W1) psi a A.
Proof.
  induction 1; intros; subst.
  all: try solve [econstructor; eauto 3].
  all: try solve [eapply T_Var; eauto; apply binds_weaken; auto].
  all: try solve [eapply T_Conv; eauto; rewrite !labels_app; apply DefEq_weaken; [rewrite <- !labels_app; auto | rewrite <- !labels_app; auto]].
  - pick fresh x and apply T_Pi; eauto.
    rewrite_env ((x ~ (psi0, A) ++ W2) ++ W3 ++ W1). apply H1; auto.
    simpl_env. eapply Ctx_Cons; eauto.
  - assert (HP : Typing (W2 ++ W3 ++ W1) psi1 (a_Pi psi0 A B) (a_Type s)) by eauto.
    destruct (Pi_gen HP) as [s1 [L1 [s2 [HA _]]]].
    pick fresh x and apply T_Abs; eauto.
    rewrite_env ((x ~ (psi0, A) ++ W2) ++ W3 ++ W1). apply H0; auto.
    simpl_env. eapply Ctx_Cons; eauto.
  - pick fresh x and apply T_Transp; eauto.
    rewrite_env ((x ~ (psi1, A) ++ W2) ++ W3 ++ W1). apply H0; auto.
    simpl_env. eapply Ctx_Cons; eauto.
  - pick fresh x and apply T_SSigma; eauto.
    rewrite_env ((x ~ (psi0, A) ++ W2) ++ W3 ++ W1). apply H1; auto.
    simpl_env. eapply Ctx_Cons; eauto.
Qed.

Lemma Typing_weaken_head : forall W psi a A x p B psi' s, Typing W psi a A ->
  Typing W psi' B (a_Type s) -> x `notin` dom W -> Typing (x ~ (p, B) ++ W) psi a A.
Proof.
  intros. rewrite_env (nil ++ x ~ (p, B) ++ W). eapply Typing_weaken; eauto.
  simpl_env. eapply Ctx_Cons; eauto.
Qed.

Definition subst_ctx (u:tm) (x:tmvar) (W:context) : context :=
  map (fun pa : grade * tm => (fst pa, subst_tm u x (snd pa))) W.

Lemma labels_subst_ctx : forall u x W, labels (subst_ctx u x W) = labels W.
Proof. induction W as [|[y [p A]] W]; simpl; auto. f_equal; auto. Qed.

Lemma dom_subst_ctx : forall u x W, dom (subst_ctx u x W) [=] dom W.
Proof. intros. unfold subst_ctx. intro. apply dom_map. Qed.

Lemma binds_subst_ctx : forall u x y p A W, binds y (p, A) W -> binds y (p, subst_tm u x A) (subst_ctx u x W).
Proof. intros. unfold subst_ctx. apply (binds_map_2 _ _ (fun pa : grade * tm => (fst pa, subst_tm u x (snd pa))) _ _ _ H). Qed.

Lemma subst_ctx_cons : forall u x y p A W, subst_ctx u x (y ~ (p, A) ++ W) = y ~ (p, subst_tm u x A) ++ subst_ctx u x W.
Proof. reflexivity. Qed.

Lemma Typing_subst_mut :
  (forall W', Ctx W' -> forall Wa Wb xx pp AA uu, W' = Wb ++ xx ~ (pp, AA) ++ Wa -> Typing Wa pp uu AA ->
     Ctx (subst_ctx uu xx Wb ++ Wa)) /\
  (forall W' psi a B, Typing W' psi a B -> forall Wa Wb xx pp AA uu, W' = Wb ++ xx ~ (pp, AA) ++ Wa -> Typing Wa pp uu AA ->
     Typing (subst_ctx uu xx Wb ++ Wa) psi (subst_tm uu xx a) (subst_tm uu xx B)).
Proof.
  apply Typing_mutind; intros; subst.
  - destruct Wb; simpl in *; discriminate.
  - destruct Wb as [|[z [q C]] Wb']; simpl in *.
    + inversion H1; subst. simpl. auto.
    + inversion H1; subst. rewrite_env (z ~ (q, subst_tm uu xx C) ++ (subst_ctx uu xx Wb' ++ Wa)).
      eapply Ctx_Cons; eauto.
      simpl_env in n. rewrite dom_app. rewrite dom_subst_ctx. fsetdec.
  - simpl. eapply T_Type; eauto.
  - (* Var *)
    assert (Hu : uniq (Wb ++ xx ~ (pp, AA) ++ Wa)) by auto.
    assert (Hc1 : Ctx Wa) by eauto.
    assert (Hx : xx `notin` dom Wa) by (pose proof (uniq_app_2 _ _ _ Hu) as Hu2; inversion Hu2; auto).
    simpl. match goal with |- context [is_left ?t] => destruct t end; simpl; subst.
    + assert (Heq : (psi0, A) = (pp, AA)) by (eapply binds_mid_eq; eauto). inversion Heq; subst.
      rewrite subst_fresh. 2: { match goal with Ht : Typing Wa _ uu _ |- _ => pose proof (Typing_fv2 Ht) end. fsetdec. }
      rewrite_env (nil ++ subst_ctx uu xx Wb ++ Wa). eapply Typing_weaken; eauto.
      eapply Typing_raise; eauto.
    + destruct (binds_app_1 _ _ _ _ _ b) as [Hb|Hb].
      * eapply T_Var; eauto; apply binds_app_l; apply binds_subst_ctx; auto.
      * destruct (binds_app_1 _ _ _ _ _ Hb) as [Hb2|Hb2].
        { inversion Hb2 as [Heq|Heq]; [inversion Heq; congruence | inversion Heq]. }
        rewrite subst_fresh. 2: { pose proof (Ctx_fv Hc1 Hb2). fsetdec. }
        eapply T_Var; eauto; apply binds_app_r; auto.
  all: match goal with |- Typing (subst_ctx ?uu ?xx ?Wb ++ ?Wa) _ _ _ => match goal with Ht : Typing Wa ?pp uu ?AA |- _ =>
         assert (Hlu : lc_tm uu) by exact (Typing_lc1 Ht);
         assert (Hlab : labels (Wb ++ xx ~ (pp, AA) ++ Wa) = labels Wb ++ xx ~ pp ++ labels Wa) by (rewrite !labels_app; reflexivity);
         repeat match goal with H : forall (Wa0 Wb0 : list _) (xx0 : atom) (pp0 : _) (AA0 uu0 : tm), _ |- _ =>
           specialize (H Wa Wb xx pp AA uu eq_refl Ht); simpl in H end end end.
  all: simpl; repeat match goal with H : context [subst_tm ?u ?x (open_tm_wrt_tm ?b ?v)], Hl : lc_tm ?u |- _ => rewrite (@subst_open b u x v Hl) in H end;
       repeat match goal with Hl : lc_tm ?u |- context [subst_tm ?u ?x (open_tm_wrt_tm ?b ?v)] => rewrite (@subst_open b u x v Hl) end; simpl in *.
  all: try solve [econstructor; eauto 3].
  all: try solve [eapply T_Conv; eauto; rewrite labels_app labels_subst_ctx -labels_app;
                  eapply DefEq_subst; [rewrite <- Hlab; eauto | auto | eauto | intros; eapply Typing_GDefEq; eauto]].
  all: try solve [eapply T_SPair; eauto 3].
  all: try solve [match goal with Ha : Typing _ _ (subst_tm _ _ ?a) (subst_tm _ _ ?A), Hd : DefEq _ ?A ?B, Ht : Typing ?Wa _ _ _ |- Typing _ _ (subst_tm _ _ ?a) (subst_tm _ _ ?B) =>
         eapply T_Conv with (A := subst_tm _ _ A); [exact Ha | eauto | ];
         rewrite labels_app labels_subst_ctx; rewrite Hlab in Hd;
         eapply DefEq_subst; [exact Hd | auto | apply uniq_labels; apply Ctx_uniq; eapply Typing_Ctx; exact Ht | intros; eapply Typing_GDefEq; eauto] end].
  all: try first [pick fresh y and apply T_Pi | pick fresh y and apply T_Abs | pick fresh y and apply T_Transp | pick fresh y and apply T_SSigma].
  all: try solve [eauto 3].
  all: try match goal with
    | Hl : lc_tm ?uu |- Typing (?y ~ (?p, subst_tm ?uu ?xx ?A) ++ subst_ctx ?uu ?xx ?Wb ++ ?Wa) _ _ _ =>
        let Hne := fresh in assert (Hne : y <> xx) by auto;
        repeat rewrite <- (@subst_open_var _ uu xx y Hl Hne);
        match goal with H : forall x, x `notin` _ -> forall (Wa0 Wb0 : list _) (xx0 : atom) (pp0 : _) (AA0 uu0 : tm), _ |- _ =>
          eapply (H y ltac:(auto) Wa (y ~ (p, A) ++ Wb) xx); [reflexivity | eassumption] end
    end.
Qed.

Lemma Typing_subst : forall x p A W u psi a B, Typing (x ~ (p, A) ++ W) psi a B -> Typing W p u A ->
  Typing W psi (subst_tm u x a) (subst_tm u x B).
Proof.
  intros. rewrite_env (subst_ctx u x nil ++ W). eapply Typing_subst_mut; eauto. simpl_env. reflexivity.
Qed.

Lemma Typing_open : forall L p A W u psi b B,
  (forall x, x `notin` L -> Typing (x ~ (p, A) ++ W) psi (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))) ->
  Typing W p u A -> Typing W psi (open_tm_wrt_tm b u) (open_tm_wrt_tm B u).
Proof.
  intros. pick fresh x. rewrite (@subst_intro b u x); auto. rewrite (@subst_intro B u x); auto.
  eapply Typing_subst; eauto.
Qed.

Lemma Typing_open_type : forall L p A W u psi B s,
  (forall x, x `notin` L -> Typing (x ~ (p, A) ++ W) psi (open_tm_wrt_tm B (a_Var_f x)) (a_Type s)) ->
  Typing W p u A -> Typing W psi (open_tm_wrt_tm B u) (a_Type s).
Proof.
  intros. pick fresh x. rewrite (@subst_intro B u x); auto.
  replace (a_Type s) with (subst_tm u x (a_Type s)) by reflexivity.
  eapply Typing_subst; eauto.
Qed.

Lemma Type_typed : forall W psi s, Ctx W -> exists s', Typing W psi (a_Type s) (a_Type s').
Proof. intros. destruct (sort_regularity s) as [s' ?]. exists s'. constructor; auto. Qed.

Lemma Ctx_binds_typed : forall W, Ctx W -> forall x p A, binds x (p, A) W -> exists psi s, Typing W psi A (a_Type s).
Proof.
  induction 1; intros.
  - inversion H.
  - destruct H2 as [Hb|Hb].
    + inversion Hb; subst. exists psi, s. eapply Typing_weaken_head; eauto.
    + destruct (IHCtx _ _ _ Hb) as [psi' [s' ?]]. exists psi', s'. eapply Typing_weaken_head; eauto.
Qed.

Lemma Typing_regular : forall W psi a A, Typing W psi a A -> exists psi' s, Typing W psi' A (a_Type s).
Proof.
  induction 1.
  all: try solve [destruct (@Type_typed W psi s2) as [s' ?]; eauto].
  all: try solve [destruct (@Type_typed W psi s3) as [s' ?]; eauto].
  all: try solve [destruct (@Type_typed W psi s) as [s' ?]; eauto].
  all: try solve [eauto].
  - eapply Ctx_binds_typed; eauto.
  - destruct IHTyping1 as [psi' [s' HP]]. destruct (Pi_gen HP) as [s1 [L [s2 [_ HB]]]].
    exists psi', s2. eapply Typing_open_type; eauto.
  - destruct IHTyping1 as [psi' [s' HC]]. destruct (CEq_gen HC) as [_ [Ha1 _]].
    exists psi0, s. eapply Typing_open_type; eauto.
  - destruct IHTyping as [psi' [s' HT]]. destruct (T_gen HT) as [s1 ?]. eauto.
  - destruct IHTyping as [psi' [s' HS]]. destruct (SSigma_gen HS) as [s1 [L [s2 [? _]]]]. eauto.
  - destruct IHTyping1 as [psi' [s' HS]]. destruct (SSigma_gen HS) as [s1 [L [s2 [_ HB]]]].
    exists psi', s2. eapply Typing_open_type; eauto.
Qed.


Lemma Ctx_labels_uniq : forall W psi a A, Typing W psi a A -> uniq (labels W).
Proof. intros. apply uniq_labels. apply Ctx_uniq. eapply Typing_Ctx; eauto. Qed.

Lemma Abs_gen : forall W psi p A0 b C, Typing W psi (a_Abs p A0 b) C ->
  exists L B0 psi1 s, (forall x, x `notin` L -> Typing (x ~ (p, A0) ++ W) psi (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B0 (a_Var_f x)))
    /\ Typing W psi1 (a_Pi p A0 B0) (a_Type s) /\ DefEq (labels W) (a_Pi p A0 B0) C.
Proof.
  intros. dependent induction H.
  - exists L, B, psi1, s. repeat split; auto. eapply Typing_DefEq_refl; eauto.
  - edestruct IHTyping1 as [L [B0 [psi1 [s1 [? [? ?]]]]]]; eauto.
    exists L, B0, psi1, s1. repeat split; auto. eapply E_Trans; eauto.
Qed.

Lemma Refl_gen : forall W psi C, Typing W psi a_Refl C ->
  exists p0 a p1 A, DefEq (labels W) (a_CEq p0 a a p1 A) C.
Proof.
  intros. dependent induction H.
  - edestruct IHTyping1 as [p0 [a0 [p1 [A0 ?]]]]; eauto. exists p0, a0, p1, A0. eapply E_Trans; eauto.
  - exists psi0, a, psi1, A. eapply Typing_DefEq_refl; eauto.
Qed.

Lemma Box_gen : forall W psi p a C, Typing W psi (a_Box p a) C ->
  exists A, Typing W p a A /\ DefEq (labels W) (a_T p A) C.
Proof.
  intros. dependent induction H.
  - edestruct IHTyping1 as [A0 [? ?]]; eauto. exists A0. split; auto. eapply E_Trans; eauto.
  - exists A. split; auto. eapply Typing_DefEq_refl; eauto.
Qed.

Lemma SPair_gen : forall W psi a1 p a2 C, Typing W psi (a_SPair a1 p a2) C ->
  exists A B psi1 s, Typing W psi1 (a_SSigma p A B) (a_Type s) /\ Typing W p a1 A /\
     Typing W psi a2 (open_tm_wrt_tm B a1) /\ DefEq (labels W) (a_SSigma p A B) C.
Proof.
  intros. dependent induction H.
  - edestruct IHTyping1 as [A0 [B0 [psi2 [s1 [? [? [? ?]]]]]]]; eauto.
    exists A0, B0, psi2, s1. repeat split; auto. eapply E_Trans; eauto.
  - exists A, B, psi1, s. repeat split; auto. eapply Typing_DefEq_refl; eauto.
Qed.

Definition VH (v D : tm) : Prop :=
  match v with
  | a_Abs p _ _ => exists A B, D = a_Pi p A B
  | a_SPair _ p _ => exists A B, D = a_SSigma p A B
  | a_Box p _ => exists A, D = a_T p A
  | a_Refl => exists p0 a p1 A, D = a_CEq p0 a a p1 A
  | a_TmUnit => D = a_TyUnit
  | a_True => D = a_Bool
  | a_False => D = a_Bool
  | _ => exists s, D = a_Type s
  end.

Lemma val_gen : forall W psi v C, Typing W psi v C -> Value v ->
  exists D, DefEq (labels W) D C /\ VH v D.
Proof.
  induction 1; intros Hv; simpl in Hv; try discriminate.
  all: try solve [eexists; split; [apply E_One with (psi := psi); constructor; eapply Ctx_labels_uniq; eauto | simpl; eauto 6]].
  all: try solve [eexists; split; [eapply Typing_DefEq_refl; eauto | simpl; eauto 6]].
  all: try solve [match goal with IH : _ -> exists D, DefEq _ D _ /\ _ |- _ => destruct (IH Hv) as [D [? ?]]; exists D; split; [eapply E_Trans; eauto | auto] end].
  all: match goal with |- exists D, DefEq _ D (a_Type ?s) /\ _ => exists (a_Type s); split; [apply E_One with (psi := psi); apply GE_Type; apply uniq_labels; apply Ctx_uniq; assumption | simpl; eauto] end.
Qed.

Ltac hd_contra HD :=
  exfalso; let Hh := fresh in pose proof (DefEq_hd HD) as Hh; simpl in Hh;
  specialize (Hh ltac:(congruence) ltac:(congruence)); discriminate.

Ltac canon_tac :=
  match goal with H : Typing _ _ ?v _, Hv : is_true (Value ?v) |- _ =>
    let D := fresh "D" in let HD := fresh "HD" in let HV := fresh "HV" in
    destruct (val_gen H Hv) as [D [HD HV]];
    destruct v; simpl in Hv; try discriminate; simpl in HV;
    repeat match goal with Hx : exists _, _ |- _ => destruct Hx end; subst
  end.

Lemma canon_Pi : forall W psi v p A B, Typing W psi v (a_Pi p A B) -> Value v -> exists A' b, v = a_Abs p A' b.
Proof.
  intros. canon_tac; try hd_contra HD.
  destruct (Pi_inj HD) as [? _]. subst. eauto.
Qed.

Lemma canon_SSigma : forall W psi v p A B, Typing W psi v (a_SSigma p A B) -> Value v -> exists a1 a2, v = a_SPair a1 p a2.
Proof.
  intros. canon_tac; try hd_contra HD.
  destruct (SSigma_inj HD) as [? _]. subst. eauto.
Qed.

Lemma canon_T : forall W psi v p A, Typing W psi v (a_T p A) -> Value v -> exists a, v = a_Box p a.
Proof.
  intros. canon_tac; try hd_contra HD.
  destruct (T_inj HD) as [? _]. subst. eauto.
Qed.

Lemma canon_CEq : forall W psi v p0 a b p1 A, Typing W psi v (a_CEq p0 a b p1 A) -> Value v -> v = a_Refl.
Proof. intros. canon_tac; try hd_contra HD. auto. Qed.

Lemma canon_Bool : forall W psi v, Typing W psi v a_Bool -> Value v -> v = a_True \/ v = a_False.
Proof. intros. canon_tac; try hd_contra HD; auto. Qed.

Lemma Red_Par : forall a b, Red a b -> Par a b.
Proof.
  induction 1; eauto; eapply Par_AppAbs; eauto.
Qed.

Lemma DefEq_open : forall L P p B1 B2 u,
  (forall x, x `notin` L -> DefEq (x ~ p ++ P) (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))) ->
  lc_tm u -> uniq P -> (forall g, p <= g -> GDefEq P g u u) ->
  DefEq P (open_tm_wrt_tm B1 u) (open_tm_wrt_tm B2 u).
Proof.
  intros. pick fresh x. rewrite (@subst_intro B1 u x); auto. rewrite (@subst_intro B2 u x); auto.
  rewrite_env (nil ++ P). eapply DefEq_subst; simpl_env; eauto.
Qed.

Lemma DEA_open : forall P p u v, DEA P p u v -> forall L q B,
  (forall x, x `notin` L -> forall g, p <= g -> GDefEq (x ~ q ++ P) g (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))) ->
  DefEq P (open_tm_wrt_tm B u) (open_tm_wrt_tm B v).
Proof.
  induction 1; intros.
  - apply E_One with (psi := g). pick fresh x.
    destruct (GDefEq_regular H0) as [? [? ?]].
    rewrite (@subst_intro B a x); auto. rewrite (@subst_intro B b x); auto.
    rewrite_env (nil ++ P). eapply GDefEq_subst; simpl_env; eauto.
    destruct (le_dec q g). apply CGE_Leq; auto. apply CGE_NLeq; auto.
  - eapply E_Trans; eauto.
Qed.

Lemma join3 : forall a b c : grade, a <= (a `|` b) `|` c /\ b <= (a `|` b) `|` c /\ c <= (a `|` b) `|` c.
Proof.
  intros. repeat split.
  - eapply le_trans. apply leUl. apply leUl.
  - eapply le_trans. apply leUr. apply leUl.
  - apply leUr.
Qed.

Theorem preservation :
    forall a b Γ ψ A,
      Typing Γ ψ a A ->
      Red a b ->
      Typing Γ ψ b A.
Proof.
  intros a b G psi A H. revert b. induction H; intros bb Hr; inversion Hr; subst.
  all: try solve [eapply T_App; eauto].
  all: try solve [eapply T_Conv; eauto].
  all: try solve [eapply T_Transp; eauto].
  all: try solve [eapply T_Unbox; eauto].
  all: try solve [eapply T_Proj1; eauto].
  all: try solve [eapply T_If; eauto].
  all: try assumption.
  - (* AppAbs *)
    match goal with Hf : Typing ?W ?psi (a_Abs ?p ?A0 ?body) (a_Pi ?p ?A ?B), Ha : Typing ?W ?p ?u ?A |- _ =>
      destruct (Abs_gen Hf) as [L [B0 [psi1 [s [Hb [HP HD]]]]]];
      destruct (Pi_inj HD) as [_ [HA [L2 HB]]];
      destruct (Pi_gen HP) as [s1 [L3 [s2 [HA0 _]]]];
      assert (Ha0 : Typing W p u A0) by (eapply T_Conv; [exact Ha | exact HA0 | apply DefEq_sym; exact HA]);
      destruct (Typing_regular Hf) as [psi' [s' HP']];
      destruct (Pi_gen HP') as [s3 [L4 [s4 [_ HBt]]]];
      eapply T_Conv with (A := open_tm_wrt_tm B0 u);
      [ eapply Typing_open; [exact Hb | exact Ha0]
      | eapply Typing_open_type; [exact HBt | exact Ha]
      | eapply DefEq_open; [exact HB | eauto | eapply Ctx_labels_uniq; eauto | intros; eapply Typing_GDefEq; eauto] ]
    end.
  - (* TranspRefl *)
    destruct (Refl_gen H1) as [q0 [c [q1 [C HD]]]].
    destruct (CEq_inj HD) as [? [? [Hc0 Hc1]]]. subst.
    destruct (Typing_regular H1) as [psi' [s' HC]].
    destruct (CEq_gen HC) as [_ [Ha1 _]].
    eapply T_Conv with (A := open_tm_wrt_tm B a0).
    + exact H2.
    + eapply Typing_open_type; [exact H | exact Ha1].
    + eapply DEA_open with (L := L) (q := psi1). eapply DEA_trans; [apply DEA_sym; exact Hc0 | exact Hc1].
      intros. change (x ~ psi1 ++ labels W) with (labels (x ~ (psi1, A) ++ W)). eapply Typing_GDefEq; [apply H; auto | auto].
  - (* UnboxBox *)
    match goal with Ha : Typing ?W ?psi (a_Box ?p ?a') (a_T ?p ?A), Hle : is_true (?p <= ?psi) |- _ =>
      destruct (Box_gen Ha) as [A0 [Ha0 HD]]; destruct (T_inj HD) as [_ HA];
      destruct (Typing_regular Ha) as [? [? HT]]; destruct (T_gen HT) as [s1 HAt];
      eapply T_Conv; [eapply Typing_raise; [exact Ha0 | exact Hle] | exact HAt | exact HA]
    end.
  - (* Proj1Beta *)
    match goal with Ha : Typing ?W ?psi (a_SPair ?a1 ?p ?a2) (a_SSigma ?p ?A ?B), Hle : is_true (?p <= ?psi) |- _ =>
      destruct (SPair_gen Ha) as [A0 [B0 [psi1 [s [HS [Ha1 [Ha2 HD]]]]]]];
      destruct (SSigma_inj HD) as [_ [HA _]];
      destruct (Typing_regular Ha) as [? [? HS']]; destruct (SSigma_gen HS') as [s1 [L [s2 [HAt _]]]];
      eapply T_Conv; [eapply Typing_raise; [exact Ha1 | exact Hle] | exact HAt | exact HA]
    end.
  - (* Proj2Cong *)
    match goal with Hr' : Red a a' |- _ =>
      pose proof (IHTyping1 a' Hr') as Ha'; pose proof (IHTyping2 _ (@R_Proj1Cong psi0 _ _ Hr')) as Hp1' end.
    destruct (Typing_regular H) as [psi' [s' HS]]. destruct (SSigma_gen HS) as [s1 [L [s2 [_ HBt]]]].
    destruct (join3 psi psi' psi0) as [J1 [J2 J3]].
    eapply T_Conv with (A := open_tm_wrt_tm B (a_Proj1 psi0 a')).
    + eapply T_Proj2; eauto.
    + eapply Typing_open_type; [exact HBt | exact H0].
    + eapply DEA_open with (L := L) (q := psi0) (p := (psi `|` psi') `|` psi0).
      * eapply DEA_one; [apply lexx|]. apply GE_Proj1Cong; auto. apply GE_Sym.
        eapply Par_GDefEq. apply Red_Par; eauto. eapply Typing_GEq; eauto.
      * intros. change (x ~ psi0 ++ labels W) with (labels (x ~ (psi0, A) ++ W)).
        eapply Typing_GDefEq; [apply HBt; auto | eapply le_trans; eauto].
  - (* Proj2Beta *)
    destruct (SPair_gen H) as [A0 [B0 [psi1 [s [HS0 [Ha1 [Ha2 HD]]]]]]].
    destruct (SSigma_inj HD) as [_ [HA [L HB]]].
    destruct (Typing_regular H) as [psi' [s' HS]]. destruct (SSigma_gen HS) as [s1 [L1 [s2 [_ HBt]]]].
    destruct (join3 psi psi' psi0) as [J1 [J2 J3]].
    eapply T_Conv with (A := open_tm_wrt_tm B0 a1); [exact Ha2 | eapply Typing_open_type; [exact HBt | exact H0] | ].
    eapply E_Trans with (b0 := open_tm_wrt_tm B a1).
    + eapply DefEq_open; [exact HB | eauto | eapply Ctx_labels_uniq; eauto | intros; eapply Typing_GDefEq; [exact Ha1 | auto]].
    + eapply DEA_open with (L := L1) (q := psi0) (p := (psi `|` psi') `|` psi0).
      * eapply DEA_one; [apply lexx|]. apply GE_Sym. eapply GE_Proj1Beta; [ | exact J3].
        eapply Typing_GDefEq; [exact H | exact J1].
      * intros. change (x ~ psi0 ++ labels W) with (labels (x ~ (psi0, A) ++ W)).
        eapply Typing_GDefEq; [apply HBt; auto | eapply le_trans; eauto].
Qed.

Theorem progress : forall ψ a A,
  Typing nil ψ a A ->
  Value a \/ exists b, Red a b.
Proof.
  intros psi a A H. remember nil as W. induction H; subst; try (left; reflexivity).
  - match goal with Hb : binds _ _ nil |- _ => inversion Hb end.
  - right. destruct IHTyping1 as [Hv|[b' Hr]]; auto.
    + destruct (canon_Pi H Hv) as [A' [body ?]]. subst.
      pose proof (Typing_lc1 H) as Hl. inversion Hl; subst.
      eexists. apply R_AppAbs; eauto.
    + eexists. apply R_App; eauto.
  - auto.
  - right. destruct IHTyping1 as [Hv|[b' Hr]]; auto.
    + rewrite (canon_CEq H1 Hv). eexists. apply R_TranspRefl; eauto.
    + eexists. apply R_Transp; eauto.
  - right. destruct IHTyping as [Hv|[b' Hr]]; auto.
    + destruct (canon_T H Hv) as [a' ?]. subst. pose proof (Typing_lc1 H) as Hl. inversion Hl; subst.
      eexists. apply R_UnboxBox; eauto.
    + eexists. apply R_Unbox; eauto.
  - right. destruct IHTyping as [Hv|[b' Hr]]; auto.
    + destruct (canon_SSigma H Hv) as [a1 [a2 ?]]. subst. pose proof (Typing_lc1 H) as Hl. inversion Hl; subst.
      eexists. apply R_Proj1Beta; eauto.
    + eexists. apply R_Proj1Cong; eauto.
  - right. destruct IHTyping1 as [Hv|[b' Hr]]; auto.
    + destruct (canon_SSigma H Hv) as [a1 [a2 ?]]. subst. pose proof (Typing_lc1 H) as Hl. inversion Hl; subst.
      eexists. apply R_Proj2Beta; eauto.
    + eexists. apply R_Proj2Cong; eauto.
  - right. destruct IHTyping1 as [Hv|[b' Hr]]; auto.
    + destruct (canon_Bool H Hv) as [?|?]; subst; eexists; [apply R_IfTrue | apply R_IfFalse]; eauto.
    + eexists. apply R_If; eauto.
Qed.
