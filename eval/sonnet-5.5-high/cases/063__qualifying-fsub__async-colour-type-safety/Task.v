From Fsub.FuncColour Require Import Fsub_LetSum_Definitions.

(* ===== stub/Defs ===== *)

(** * Free atoms (all sorts of variables: term, type and qualifier variables) *)

Fixpoint fv_q (Q : qua) : atoms :=
  match Q with
  | qua_top => {}
  | qua_bvar _ => {}
  | qua_fvar X => {{X}}
  | qua_meet Q1 Q2 => fv_q Q1 `union` fv_q Q2
  | qua_join Q1 Q2 => fv_q Q1 `union` fv_q Q2
  | qua_bot => {}
  end.

Fixpoint fv_t (T : typ) : atoms :=
  match T with
  | typ_top => {}
  | typ_bvar _ => {}
  | typ_fvar X => {{X}}
  | typ_arrow T1 T2 => fv_qt T1 `union` fv_qt T2
  | typ_all T1 T2 => fv_t T1 `union` fv_qt T2
  | typ_qall Q T1 => fv_q Q `union` fv_qt T1
  | typ_sum T1 T2 => fv_qt T1 `union` fv_qt T2
  | typ_pair T1 T2 => fv_qt T1 `union` fv_qt T2
  | typ_ref T1 => fv_qt T1
  end
with fv_qt (T : qtyp) : atoms :=
  match T with
  | qtyp_qtyp Q T1 => fv_q Q `union` fv_t T1
  end.

Fixpoint fv_e (e : exp) : atoms :=
  match e with
  | exp_bvar _ => {}
  | exp_fvar x => {{x}}
  | exp_abs P V e1 => fv_q P `union` fv_qt V `union` fv_e e1
  | exp_app e1 e2 => fv_e e1 `union` fv_e e2
  | exp_tabs P V e1 => fv_q P `union` fv_t V `union` fv_e e1
  | exp_tapp e1 V => fv_e e1 `union` fv_t V
  | exp_qabs P Q e1 => fv_q P `union` fv_q Q `union` fv_e e1
  | exp_qapp e1 Q => fv_e e1 `union` fv_q Q
  | exp_let e1 e2 => fv_e e1 `union` fv_e e2
  | exp_inl P e1 => fv_q P `union` fv_e e1
  | exp_inr P e1 => fv_q P `union` fv_e e1
  | exp_case e1 e2 e3 => fv_e e1 `union` fv_e e2 `union` fv_e e3
  | exp_pair P e1 e2 => fv_q P `union` fv_e e1 `union` fv_e e2
  | exp_first e1 => fv_e e1
  | exp_second e1 => fv_e e1
  | exp_ref P e1 => fv_q P `union` fv_e e1
  | exp_ref_label P l => fv_q P
  | exp_deref e1 => fv_e e1
  | exp_set_ref e1 e2 => fv_e e1 `union` fv_e e2
  | exp_upqual P e1 => fv_q P `union` fv_e e1
  | exp_check P e1 => fv_q P `union` fv_e e1
  end.

(** * Substitution of a qualifier variable in a qualifier *)

Fixpoint subst_qq (Z : atom) (R : qua) (Q : qua) {struct Q} : qua :=
  match Q with
  | qua_top => qua_top
  | qua_bvar J => qua_bvar J
  | qua_fvar X => if X == Z then R else qua_fvar X
  | qua_meet Q1 Q2 => qua_meet (subst_qq Z R Q1) (subst_qq Z R Q2)
  | qua_join Q1 Q2 => qua_join (subst_qq Z R Q1) (subst_qq Z R Q2)
  | qua_bot => qua_bot
  end.

(** * Substitution of a type variable in a type *)

Fixpoint subst_tt (Z : atom) (U : typ) (T : typ) {struct T} : typ :=
  match T with
  | typ_top => typ_top
  | typ_bvar J => typ_bvar J
  | typ_fvar X => if X == Z then U else typ_fvar X
  | typ_arrow T1 T2 => typ_arrow (subst_tqt Z U T1) (subst_tqt Z U T2)
  | typ_all T1 T2 => typ_all (subst_tt Z U T1) (subst_tqt Z U T2)
  | typ_qall Q T1 => typ_qall Q (subst_tqt Z U T1)
  | typ_sum T1 T2 => typ_sum (subst_tqt Z U T1) (subst_tqt Z U T2)
  | typ_pair T1 T2 => typ_pair (subst_tqt Z U T1) (subst_tqt Z U T2)
  | typ_ref T1 => typ_ref (subst_tqt Z U T1)
  end
with subst_tqt (Z : atom) (U : typ) (T : qtyp) {struct T} : qtyp :=
  match T with
  | qtyp_qtyp Q T1 => qtyp_qtyp Q (subst_tt Z U T1)
  end.

(** * Substitution of a qualifier variable in a type *)

Fixpoint subst_qt (Z : atom) (R : qua) (T : typ) {struct T} : typ :=
  match T with
  | typ_top => typ_top
  | typ_bvar J => typ_bvar J
  | typ_fvar X => typ_fvar X
  | typ_arrow T1 T2 => typ_arrow (subst_qqt Z R T1) (subst_qqt Z R T2)
  | typ_all T1 T2 => typ_all (subst_qt Z R T1) (subst_qqt Z R T2)
  | typ_qall Q T1 => typ_qall (subst_qq Z R Q) (subst_qqt Z R T1)
  | typ_sum T1 T2 => typ_sum (subst_qqt Z R T1) (subst_qqt Z R T2)
  | typ_pair T1 T2 => typ_pair (subst_qqt Z R T1) (subst_qqt Z R T2)
  | typ_ref T1 => typ_ref (subst_qqt Z R T1)
  end
with subst_qqt (Z : atom) (R : qua) (T : qtyp) {struct T} : qtyp :=
  match T with
  | qtyp_qtyp Q T1 => qtyp_qtyp (subst_qq Z R Q) (subst_qt Z R T1)
  end.

(** * Substitutions in expressions *)

Fixpoint subst_te (Z : atom) (U : typ) (e : exp) {struct e} : exp :=
  match e with
  | exp_bvar i => exp_bvar i
  | exp_fvar x => exp_fvar x
  | exp_abs P V e1 => exp_abs P (subst_tqt Z U V) (subst_te Z U e1)
  | exp_app e1 e2 => exp_app (subst_te Z U e1) (subst_te Z U e2)
  | exp_tabs P V e1 => exp_tabs P (subst_tt Z U V) (subst_te Z U e1)
  | exp_tapp e1 V => exp_tapp (subst_te Z U e1) (subst_tt Z U V)
  | exp_qabs P Q e1 => exp_qabs P Q (subst_te Z U e1)
  | exp_qapp e1 Q => exp_qapp (subst_te Z U e1) Q
  | exp_let e1 e2 => exp_let (subst_te Z U e1) (subst_te Z U e2)
  | exp_inl P e1 => exp_inl P (subst_te Z U e1)
  | exp_inr P e1 => exp_inr P (subst_te Z U e1)
  | exp_case e1 e2 e3 =>
      exp_case (subst_te Z U e1) (subst_te Z U e2) (subst_te Z U e3)
  | exp_pair P e1 e2 => exp_pair P (subst_te Z U e1) (subst_te Z U e2)
  | exp_first e1 => exp_first (subst_te Z U e1)
  | exp_second e1 => exp_second (subst_te Z U e1)
  | exp_ref P e1 => exp_ref P (subst_te Z U e1)
  | exp_ref_label P l => exp_ref_label P l
  | exp_deref e1 => exp_deref (subst_te Z U e1)
  | exp_set_ref e1 e2 => exp_set_ref (subst_te Z U e1) (subst_te Z U e2)
  | exp_upqual P e1 => exp_upqual P (subst_te Z U e1)
  | exp_check P e1 => exp_check P (subst_te Z U e1)
  end.

Fixpoint subst_qe (Z : atom) (R : qua) (e : exp) {struct e} : exp :=
  match e with
  | exp_bvar i => exp_bvar i
  | exp_fvar x => exp_fvar x
  | exp_abs P V e1 => exp_abs (subst_qq Z R P) (subst_qqt Z R V) (subst_qe Z R e1)
  | exp_app e1 e2 => exp_app (subst_qe Z R e1) (subst_qe Z R e2)
  | exp_tabs P V e1 => exp_tabs (subst_qq Z R P) (subst_qt Z R V) (subst_qe Z R e1)
  | exp_tapp e1 V => exp_tapp (subst_qe Z R e1) (subst_qt Z R V)
  | exp_qabs P Q e1 => exp_qabs (subst_qq Z R P) (subst_qq Z R Q) (subst_qe Z R e1)
  | exp_qapp e1 Q => exp_qapp (subst_qe Z R e1) (subst_qq Z R Q)
  | exp_let e1 e2 => exp_let (subst_qe Z R e1) (subst_qe Z R e2)
  | exp_inl P e1 => exp_inl (subst_qq Z R P) (subst_qe Z R e1)
  | exp_inr P e1 => exp_inr (subst_qq Z R P) (subst_qe Z R e1)
  | exp_case e1 e2 e3 =>
      exp_case (subst_qe Z R e1) (subst_qe Z R e2) (subst_qe Z R e3)
  | exp_pair P e1 e2 => exp_pair (subst_qq Z R P) (subst_qe Z R e1) (subst_qe Z R e2)
  | exp_first e1 => exp_first (subst_qe Z R e1)
  | exp_second e1 => exp_second (subst_qe Z R e1)
  | exp_ref P e1 => exp_ref (subst_qq Z R P) (subst_qe Z R e1)
  | exp_ref_label P l => exp_ref_label (subst_qq Z R P) l
  | exp_deref e1 => exp_deref (subst_qe Z R e1)
  | exp_set_ref e1 e2 => exp_set_ref (subst_qe Z R e1) (subst_qe Z R e2)
  | exp_upqual P e1 => exp_upqual (subst_qq Z R P) (subst_qe Z R e1)
  | exp_check P e1 => exp_check (subst_qq Z R P) (subst_qe Z R e1)
  end.

Fixpoint subst_ee (z : atom) (u : exp) (e : exp) {struct e} : exp :=
  match e with
  | exp_bvar i => exp_bvar i
  | exp_fvar x => if x == z then u else exp_fvar x
  | exp_abs P V e1 => exp_abs P V (subst_ee z u e1)
  | exp_app e1 e2 => exp_app (subst_ee z u e1) (subst_ee z u e2)
  | exp_tabs P V e1 => exp_tabs P V (subst_ee z u e1)
  | exp_tapp e1 V => exp_tapp (subst_ee z u e1) V
  | exp_qabs P Q e1 => exp_qabs P Q (subst_ee z u e1)
  | exp_qapp e1 Q => exp_qapp (subst_ee z u e1) Q
  | exp_let e1 e2 => exp_let (subst_ee z u e1) (subst_ee z u e2)
  | exp_inl P e1 => exp_inl P (subst_ee z u e1)
  | exp_inr P e1 => exp_inr P (subst_ee z u e1)
  | exp_case e1 e2 e3 =>
      exp_case (subst_ee z u e1) (subst_ee z u e2) (subst_ee z u e3)
  | exp_pair P e1 e2 => exp_pair P (subst_ee z u e1) (subst_ee z u e2)
  | exp_first e1 => exp_first (subst_ee z u e1)
  | exp_second e1 => exp_second (subst_ee z u e1)
  | exp_ref P e1 => exp_ref P (subst_ee z u e1)
  | exp_ref_label P l => exp_ref_label P l
  | exp_deref e1 => exp_deref (subst_ee z u e1)
  | exp_set_ref e1 e2 => exp_set_ref (subst_ee z u e1) (subst_ee z u e2)
  | exp_upqual P e1 => exp_upqual P (subst_ee z u e1)
  | exp_check P e1 => exp_check P (subst_ee z u e1)
  end.

(** * Substitution in bindings *)

Definition subst_tb (Z : atom) (U : typ) (b : binding) : binding :=
  match b with
  | bind_sub T => bind_sub (subst_tt Z U T)
  | bind_typ T => bind_typ (subst_tqt Z U T)
  | bind_qua Q => bind_qua Q
  end.

Definition subst_qb (Z : atom) (R : qua) (b : binding) : binding :=
  match b with
  | bind_sub T => bind_sub (subst_qt Z R T)
  | bind_typ T => bind_typ (subst_qqt Z R T)
  | bind_qua Q => bind_qua (subst_qq Z R Q)
  end.

(* ===== real/A ===== *)
Require Import Fsub.FqMeta.LibLNgen.

Scheme A_typ_ind' := Induction for typ Sort Prop with A_qtyp_ind' := Induction for qtyp Sort Prop.
Combined Scheme A_typ_mutind from A_typ_ind', A_qtyp_ind'.
Scheme A_type_ind' := Induction for type Sort Prop with A_qtype_ind' := Induction for qtype Sort Prop.
Combined Scheme A_type_mutind from A_type_ind', A_qtype_ind'.

Lemma A_neqS : forall i j : nat, i <> j -> S i <> S j.
Proof. intros; congruence. Qed.
#[local] Hint Resolve A_neqS : core.
Ltac A_inv := match goal with H : _ = _ |- _ => injection H; clear H; intros end.

Lemma A_qq_qq : forall Q i j U V, i <> j ->
  open_qq_rec i U (open_qq_rec j V Q) = open_qq_rec j V Q -> open_qq_rec i U Q = Q.
Proof.
  induction Q; intros; simpl in *; try congruence.
  - destruct (j == n); subst; simpl in *; destruct (i == n); subst; simpl in *; congruence.
  - A_inv; f_equal; eauto.
  - A_inv; f_equal; eauto.
Qed.

Lemma A_tt_tt : (forall T i j U V, i <> j ->
  open_tt_rec i U (open_tt_rec j V T) = open_tt_rec j V T -> open_tt_rec i U T = T) /\
  (forall T i j U V, i <> j ->
  open_tqt_rec i U (open_tqt_rec j V T) = open_tqt_rec j V T -> open_tqt_rec i U T = T).
Proof.
  apply A_typ_mutind; intros; simpl in *; try congruence.
  { destruct (j == n); subst; simpl in *; destruct (i == n); subst; simpl in *; congruence. }
  all: A_inv; f_equal; eauto.
Qed.

Lemma A_qt_qt : (forall T i j U V, i <> j ->
  open_qt_rec i U (open_qt_rec j V T) = open_qt_rec j V T -> open_qt_rec i U T = T) /\
  (forall T i j U V, i <> j ->
  open_qqt_rec i U (open_qqt_rec j V T) = open_qqt_rec j V T -> open_qqt_rec i U T = T).
Proof.
  apply A_typ_mutind; intros; simpl in *; try congruence.
  all: A_inv; f_equal; eauto using A_qq_qq.
Qed.

Lemma A_qt_tt : (forall T i j (X:atom) R,
  open_qt_rec i R (open_tt_rec j X T) = open_tt_rec j X T -> open_qt_rec i R T = T) /\
  (forall T i j (X:atom) R,
  open_qqt_rec i R (open_tqt_rec j X T) = open_tqt_rec j X T -> open_qqt_rec i R T = T).
Proof.
  apply A_typ_mutind; intros; simpl in *; try congruence.
  all: A_inv; f_equal; eauto.
Qed.

Lemma A_tt_qt : (forall T i j (X:atom) U,
  open_tt_rec i U (open_qt_rec j X T) = open_qt_rec j X T -> open_tt_rec i U T = T) /\
  (forall T i j (X:atom) U,
  open_tqt_rec i U (open_qqt_rec j X T) = open_qqt_rec j X T -> open_tqt_rec i U T = T).
Proof.
  apply A_typ_mutind; intros; simpl in *; try congruence.
  all: A_inv; f_equal; eauto.
Qed.

(** * Section A: locally nameless syntactic lemmas
    (fresh substitution, local closure of opening, opening/substitution commutation,
    "intro" lemmas).  Notation: [open_te e U := open_te_rec 0 U e], etc. *)

(** ** qualifiers *)

Lemma open_qq_rec_qual : forall K R Q, qual Q -> open_qq_rec K R Q = Q.
Proof.
  intros K R Q H; induction H; simpl; congruence.
Qed.

Lemma subst_qq_fresh : forall Z R Q, Z `notin` fv_q Q -> subst_qq Z R Q = Q.
Proof.
  induction Q; intros; simpl in *.
  - reflexivity.
  - reflexivity.
  - destruct (a == Z); [ exfalso; fsetdec | reflexivity ].
  - rewrite IHQ1 by fsetdec. rewrite IHQ2 by fsetdec. reflexivity.
  - rewrite IHQ1 by fsetdec. rewrite IHQ2 by fsetdec. reflexivity.
  - reflexivity.
Qed.

Lemma subst_qq_open_qq_rec : forall Z R' K R Q,
  qual R' ->
  subst_qq Z R' (open_qq_rec K R Q) =
    open_qq_rec K (subst_qq Z R' R) (subst_qq Z R' Q).
Proof.
  induction Q; intros; simpl.
  - reflexivity.
  - destruct (K == n); simpl; reflexivity.
  - destruct (a == Z); simpl.
    + symmetry. apply open_qq_rec_qual; auto.
    + reflexivity.
  - rewrite IHQ1, IHQ2; auto.
  - rewrite IHQ1, IHQ2; auto.
  - reflexivity.
Qed.

Lemma A_qq_intro : forall X R Q K,
  X `notin` fv_q Q ->
  open_qq_rec K R Q = subst_qq X R (open_qq_rec K (qua_fvar X) Q).
Proof.
  induction Q; intros; simpl in *.
  - reflexivity.
  - destruct (K == n); simpl.
    + destruct (X == X); [ reflexivity | congruence ].
    + reflexivity.
  - destruct (a == X); [ exfalso; fsetdec | reflexivity ].
  - rewrite <- IHQ1, <- IHQ2 by fsetdec. reflexivity.
  - rewrite <- IHQ1, <- IHQ2 by fsetdec. reflexivity.
  - reflexivity.
Qed.

Lemma subst_qq_intro : forall X R Q,
  X `notin` fv_q Q -> qual R ->
  open_qq_rec 0 R Q = subst_qq X R (open_qq_rec 0 (qua_fvar X) Q).
Proof.
  intros. apply A_qq_intro; auto.
Qed.

(** ** types (qualified types) *)

Lemma A_tt_type : (forall T, type T -> forall K U, open_tt_rec K U T = T) /\
  (forall T, qtype T -> forall K U, open_tqt_rec K U T = T).
Proof.
  apply A_type_mutind; intros; simpl; f_equal; auto.
  - pick fresh X for L. eapply (proj2 A_tt_tt); [ | apply (H0 X ltac:(auto)) ]; auto.
  - pick fresh X for L. eapply (proj2 A_tt_qt); [ apply (H X ltac:(auto)) ]; auto.
Qed.

Lemma A_qt_type : (forall T, type T -> forall K R, open_qt_rec K R T = T) /\
  (forall T, qtype T -> forall K R, open_qqt_rec K R T = T).
Proof.
  apply A_type_mutind; intros; simpl; f_equal; auto using open_qq_rec_qual.
  - pick fresh X for L. eapply (proj2 A_qt_tt); apply (H0 X ltac:(auto)).
  - pick fresh X for L. eapply (proj2 A_qt_qt); [ | apply (H X ltac:(auto)) ]; auto.
Qed.

Ltac A_fresh :=
  intros; simpl in *;
  repeat (match goal with H : _ `notin` _ -> _ = _ |- _ => rewrite H by fsetdec; clear H end
          || rewrite subst_qq_fresh by fsetdec);
  try (match goal with |- context [if ?a == ?b then _ else _] =>
         destruct (a == b); [ exfalso; fsetdec | ] end);
  reflexivity.

Lemma A_tt_fresh : forall Z U,
  (forall T, Z `notin` fv_t T -> subst_tt Z U T = T) /\
  (forall T, Z `notin` fv_qt T -> subst_tqt Z U T = T).
Proof. intros Z U. apply A_typ_mutind; A_fresh. Qed.

Lemma A_qt_fresh : forall Z R,
  (forall T, Z `notin` fv_t T -> subst_qt Z R T = T) /\
  (forall T, Z `notin` fv_qt T -> subst_qqt Z R T = T).
Proof. intros Z U. apply A_typ_mutind; A_fresh. Qed.

Lemma subst_tqt_fresh : forall Z U T, Z `notin` fv_qt T -> subst_tqt Z U T = T.
Proof. intros. apply (proj2 (A_tt_fresh Z U)); auto. Qed.

Lemma subst_tt_fresh : forall Z U T, Z `notin` fv_t T -> subst_tt Z U T = T.
Proof. intros. apply (proj1 (A_tt_fresh Z U)); auto. Qed.

Lemma subst_qqt_fresh : forall Z R T, Z `notin` fv_qt T -> subst_qqt Z R T = T.
Proof. intros. apply (proj2 (A_qt_fresh Z R)); auto. Qed.

Lemma subst_qt_fresh : forall Z R T, Z `notin` fv_t T -> subst_qt Z R T = T.
Proof. intros. apply (proj1 (A_qt_fresh Z R)); auto. Qed.

(** commutation of substitution and opening, at the level of (q)types *)

Lemma A_subst_tt_open_tt : forall Z P, type P ->
  (forall T K U, subst_tt Z P (open_tt_rec K U T) =
     open_tt_rec K (subst_tt Z P U) (subst_tt Z P T)) /\
  (forall T K U, subst_tqt Z P (open_tqt_rec K U T) =
     open_tqt_rec K (subst_tt Z P U) (subst_tqt Z P T)).
Proof.
  intros Z P HP. apply A_typ_mutind; intros; simpl; try reflexivity.
  - destruct (K == n); simpl; reflexivity.
  - destruct (a == Z); simpl.
    + symmetry. apply (proj1 A_tt_type); auto.
    + reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
Qed.

Lemma A_subst_tt_open_qt : forall Z P, type P ->
  (forall T K R, subst_tt Z P (open_qt_rec K R T) =
     open_qt_rec K R (subst_tt Z P T)) /\
  (forall T K R, subst_tqt Z P (open_qqt_rec K R T) =
     open_qqt_rec K R (subst_tqt Z P T)).
Proof.
  intros Z P HP. apply A_typ_mutind; intros; simpl; try reflexivity.
  - destruct (a == Z); simpl.
    + symmetry. apply (proj1 A_qt_type); auto.
    + reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
Qed.

Lemma A_subst_qt_open_tt : forall Z R',
  (forall T K U, subst_qt Z R' (open_tt_rec K U T) =
     open_tt_rec K (subst_qt Z R' U) (subst_qt Z R' T)) /\
  (forall T K U, subst_qqt Z R' (open_tqt_rec K U T) =
     open_tqt_rec K (subst_qt Z R' U) (subst_qqt Z R' T)).
Proof.
  intros Z P. apply A_typ_mutind; intros; simpl; try reflexivity.
  - destruct (K == n); simpl; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
Qed.

Lemma A_subst_qt_open_qt : forall Z R', qual R' ->
  (forall T K R, subst_qt Z R' (open_qt_rec K R T) =
     open_qt_rec K (subst_qq Z R' R) (subst_qt Z R' T)) /\
  (forall T K R, subst_qqt Z R' (open_qqt_rec K R T) =
     open_qqt_rec K (subst_qq Z R' R) (subst_qqt Z R' T)).
Proof.
  intros Z P HP. apply A_typ_mutind; intros; simpl; try reflexivity.
  all: repeat (match goal with H : forall _ _, _ = _ |- _ => rewrite H end);
    try rewrite subst_qq_open_qq_rec by auto; reflexivity.
Qed.

Lemma subst_tqt_open_tqt : forall Z P T U,
  type P ->
  subst_tqt Z P (open_tqt T U) = open_tqt (subst_tqt Z P T) (subst_tt Z P U).
Proof. intros. apply (proj2 (A_subst_tt_open_tt Z P H)). Qed.

Lemma subst_tqt_open_qqt : forall Z P T R,
  type P ->
  subst_tqt Z P (open_qqt T R) = open_qqt (subst_tqt Z P T) R.
Proof. intros. apply (proj2 (A_subst_tt_open_qt Z P H)). Qed.

Lemma subst_qqt_open_tqt : forall Z R' T U,
  subst_qqt Z R' (open_tqt T U) = open_tqt (subst_qqt Z R' T) (subst_qt Z R' U).
Proof. intros. apply (proj2 (A_subst_qt_open_tt Z R')). Qed.

Lemma subst_qqt_open_qqt : forall Z R' T R,
  qual R' ->
  subst_qqt Z R' (open_qqt T R) = open_qqt (subst_qqt Z R' T) (subst_qq Z R' R).
Proof. intros. apply (proj2 (A_subst_qt_open_qt Z R' H)). Qed.

Lemma A_tt_intro : forall X U,
  (forall T K, X `notin` fv_t T -> open_tt_rec K U T = subst_tt X U (open_tt_rec K X T)) /\
  (forall T K, X `notin` fv_qt T -> open_tqt_rec K U T = subst_tqt X U (open_tqt_rec K X T)).
Proof.
  intros X U. apply A_typ_mutind; intros; simpl in *; try reflexivity.
  - destruct (K == n); simpl.
    + destruct (X == X); [ reflexivity | congruence ].
    + reflexivity.
  - destruct (a == X); [ exfalso; fsetdec | reflexivity ].
  - rewrite <- H, <- H0 by fsetdec. reflexivity.
  - rewrite <- H, <- H0 by fsetdec. reflexivity.
  - rewrite <- H by fsetdec. reflexivity.
  - rewrite <- H, <- H0 by fsetdec. reflexivity.
  - rewrite <- H, <- H0 by fsetdec. reflexivity.
  - rewrite <- H by fsetdec. reflexivity.
  - rewrite <- H by fsetdec. reflexivity.
Qed.

Lemma A_qt_intro : forall X R,
  (forall T K, X `notin` fv_t T -> open_qt_rec K R T = subst_qt X R (open_qt_rec K X T)) /\
  (forall T K, X `notin` fv_qt T -> open_qqt_rec K R T = subst_qqt X R (open_qqt_rec K X T)).
Proof.
  intros X U. apply A_typ_mutind; intros; simpl in *; try reflexivity.
  all: repeat (match goal with H : forall _, _ -> _ = _ |- _ => rewrite <- H by fsetdec end);
    try rewrite <- A_qq_intro by fsetdec; reflexivity.
Qed.

Lemma subst_tqt_intro : forall X T U,
  X `notin` fv_qt T -> type U ->
  open_tqt T U = subst_tqt X U (open_tqt T (typ_fvar X)).
Proof. intros. apply (proj2 (A_tt_intro X U)); auto. Qed.

Lemma subst_qqt_intro : forall X T R,
  X `notin` fv_qt T -> qual R ->
  open_qqt T R = subst_qqt X R (open_qqt T (qua_fvar X)).
Proof. intros. apply (proj2 (A_qt_intro X R)); auto. Qed.

Definition A_tt_tt1 := proj1 A_tt_tt.
Definition A_tt_tt2 := proj2 A_tt_tt.
Definition A_tt_qt1 := proj1 A_tt_qt.
Definition A_tt_qt2 := proj2 A_tt_qt.
Definition A_qt_tt1 := proj1 A_qt_tt.
Definition A_qt_tt2 := proj2 A_qt_tt.
Definition A_qt_qt1 := proj1 A_qt_qt.
Definition A_qt_qt2 := proj2 A_qt_qt.

(** ** expressions: local closure kills opening *)

Lemma A_open_tt_type : forall T K U, type T -> open_tt_rec K U T = T.
Proof. intros. apply (proj1 A_tt_type); auto. Qed.
Lemma A_open_tqt_type : forall T K U, qtype T -> open_tqt_rec K U T = T.
Proof. intros. apply (proj2 A_tt_type); auto. Qed.
Lemma A_open_qt_type : forall T K R, type T -> open_qt_rec K R T = T.
Proof. intros. apply (proj1 A_qt_type); auto. Qed.
Lemma A_open_qqt_type : forall T K R, qtype T -> open_qqt_rec K R T = T.
Proof. intros. apply (proj2 A_qt_type); auto. Qed.
#[local] Hint Resolve A_open_tt_type A_open_tqt_type A_open_qt_type A_open_qqt_type
  open_qq_rec_qual : A_hints.

Lemma A_ee_ee : forall e i j u (y:atom), i <> j ->
  open_ee_rec i u (open_ee_rec j y e) = open_ee_rec j y e -> open_ee_rec i u e = e.
Proof.
  induction e; intros; simpl in *; try congruence.
  { destruct (j == n); subst; simpl in *; destruct (i == n); subst; simpl in *; congruence. }
  all: A_inv; f_equal; eauto.
Qed.

Lemma A_ee_te : forall e i j u (y:atom),
  open_ee_rec i u (open_te_rec j y e) = open_te_rec j y e -> open_ee_rec i u e = e.
Proof.
  induction e; intros; simpl in *; try congruence.
  all: A_inv; f_equal; eauto.
Qed.

Lemma A_ee_qe : forall e i j u (y:atom),
  open_ee_rec i u (open_qe_rec j y e) = open_qe_rec j y e -> open_ee_rec i u e = e.
Proof.
  induction e; intros; simpl in *; try congruence.
  all: A_inv; f_equal; eauto.
Qed.

Lemma A_te_ee : forall e i j U (y:atom),
  open_te_rec i U (open_ee_rec j y e) = open_ee_rec j y e -> open_te_rec i U e = e.
Proof.
  induction e; intros; simpl in *; try congruence.
  all: A_inv; f_equal; eauto.
Qed.

Lemma A_te_te : forall e i j U (y:atom), i <> j ->
  open_te_rec i U (open_te_rec j y e) = open_te_rec j y e -> open_te_rec i U e = e.
Proof.
  induction e; intros; simpl in *; try congruence.
  all: A_inv; f_equal; eauto using A_tt_tt1, A_tt_tt2.
Qed.

Lemma A_te_qe : forall e i j U (y:atom),
  open_te_rec i U (open_qe_rec j y e) = open_qe_rec j y e -> open_te_rec i U e = e.
Proof.
  induction e; intros; simpl in *; try congruence.
  all: A_inv; f_equal; eauto using A_tt_qt1, A_tt_qt2.
Qed.

Lemma A_qe_ee : forall e i j R (y:atom),
  open_qe_rec i R (open_ee_rec j y e) = open_ee_rec j y e -> open_qe_rec i R e = e.
Proof.
  induction e; intros; simpl in *; try congruence.
  all: A_inv; f_equal; eauto.
Qed.

Lemma A_qe_te : forall e i j R (y:atom),
  open_qe_rec i R (open_te_rec j y e) = open_te_rec j y e -> open_qe_rec i R e = e.
Proof.
  induction e; intros; simpl in *; try congruence.
  all: A_inv; f_equal; eauto using A_qt_tt1, A_qt_tt2.
Qed.

Lemma A_qe_qe : forall e i j R (y:atom), i <> j ->
  open_qe_rec i R (open_qe_rec j y e) = open_qe_rec j y e -> open_qe_rec i R e = e.
Proof.
  induction e; intros; simpl in *; try congruence.
  all: A_inv; f_equal; eauto using A_qt_qt1, A_qt_qt2, A_qq_qq.
Qed.

Lemma open_ee_rec_expr : forall e K u, expr e -> open_ee_rec K u e = e.
Proof.
  intros e K u H. revert K u. induction H; intros K u; simpl; f_equal; auto.
  all: try (multimatch goal with
       | H : forall x : atom, x `notin` ?L -> _ |- _ =>
         pick fresh x for L; specialize (H x ltac:(auto));
         first [ apply (A_ee_ee _ _ 0 _ x); [ congruence | apply H ]
               | apply (A_ee_te _ _ 0 _ x); apply H
               | apply (A_ee_qe _ _ 0 _ x); apply H ]
       end).
Qed.

Lemma open_te_rec_expr : forall e K U, expr e -> open_te_rec K U e = e.
Proof.
  intros e K u H. revert K u. induction H; intros K u; simpl; f_equal; auto with A_hints.
  all: try (multimatch goal with
       | H : forall x : atom, x `notin` ?L -> _ |- _ =>
         pick fresh x for L; specialize (H x ltac:(auto));
         first [ apply (A_te_ee _ _ 0 _ x); apply H
               | apply (A_te_te _ _ 0 _ x); [ congruence | apply H ]
               | apply (A_te_qe _ _ 0 _ x); apply H ]
       end).
Qed.

Lemma open_qe_rec_expr : forall e K R, expr e -> open_qe_rec K R e = e.
Proof.
  intros e K u H. revert K u. induction H; intros K u; simpl; f_equal; auto with A_hints.
  all: try (multimatch goal with
       | H : forall x : atom, x `notin` ?L -> _ |- _ =>
         pick fresh x for L; specialize (H x ltac:(auto));
         first [ apply (A_qe_ee _ _ 0 _ x); apply H
               | apply (A_qe_te _ _ 0 _ x); apply H
               | apply (A_qe_qe _ _ 0 _ x); [ congruence | apply H ] ]
       end).
Qed.

(** ** expressions: fresh substitution *)

Ltac A_fresh2 :=
  intros; simpl in *;
  repeat (match goal with H : _ `notin` _ -> _ = _ |- _ => rewrite H by fsetdec; clear H end
          || (rewrite subst_qq_fresh by fsetdec)
          || (rewrite subst_tt_fresh by fsetdec)
          || (rewrite subst_tqt_fresh by fsetdec)
          || (rewrite subst_qt_fresh by fsetdec)
          || (rewrite subst_qqt_fresh by fsetdec));
  try (match goal with |- context [if ?a == ?b then _ else _] =>
         destruct (a == b); [ exfalso; fsetdec | ] end);
  reflexivity.

Lemma subst_ee_fresh : forall z u e, z `notin` fv_e e -> subst_ee z u e = e.
Proof. induction e; A_fresh2. Qed.

Lemma subst_te_fresh : forall Z U e, Z `notin` fv_e e -> subst_te Z U e = e.
Proof. induction e; A_fresh2. Qed.

Lemma subst_qe_fresh : forall Z R e, Z `notin` fv_e e -> subst_qe Z R e = e.
Proof. induction e; A_fresh2. Qed.

(** ** expressions: substitution commutes with opening by a variable *)

Lemma A_ott_stt : forall Z P (X:atom) T K, X <> Z -> type P ->
  open_tt_rec K X (subst_tt Z P T) = subst_tt Z P (open_tt_rec K X T).
Proof.
  intros. rewrite (proj1 (A_subst_tt_open_tt Z P H0)). simpl.
  destruct (X == Z); [ congruence | reflexivity ].
Qed.

Lemma A_otqt_stqt : forall Z P (X:atom) T K, X <> Z -> type P ->
  open_tqt_rec K X (subst_tqt Z P T) = subst_tqt Z P (open_tqt_rec K X T).
Proof.
  intros. rewrite (proj2 (A_subst_tt_open_tt Z P H0)). simpl.
  destruct (X == Z); [ congruence | reflexivity ].
Qed.

Lemma A_oqt_stt : forall Z P (X:atom) T K, type P ->
  open_qt_rec K X (subst_tt Z P T) = subst_tt Z P (open_qt_rec K X T).
Proof. intros. rewrite (proj1 (A_subst_tt_open_qt Z P H)). reflexivity. Qed.

Lemma A_oqqt_stqt : forall Z P (X:atom) T K, type P ->
  open_qqt_rec K X (subst_tqt Z P T) = subst_tqt Z P (open_qqt_rec K X T).
Proof. intros. rewrite (proj2 (A_subst_tt_open_qt Z P H)). reflexivity. Qed.

Lemma A_ott_sqt : forall Z R (X:atom) T K,
  open_tt_rec K X (subst_qt Z R T) = subst_qt Z R (open_tt_rec K X T).
Proof. intros. rewrite (proj1 (A_subst_qt_open_tt Z R)). reflexivity. Qed.

Lemma A_otqt_sqqt : forall Z R (X:atom) T K,
  open_tqt_rec K X (subst_qqt Z R T) = subst_qqt Z R (open_tqt_rec K X T).
Proof. intros. rewrite (proj2 (A_subst_qt_open_tt Z R)). reflexivity. Qed.

Lemma A_oqq_sqq : forall Z R (X:atom) Q K, X <> Z -> qual R ->
  open_qq_rec K X (subst_qq Z R Q) = subst_qq Z R (open_qq_rec K X Q).
Proof.
  intros. rewrite subst_qq_open_qq_rec by auto. simpl.
  destruct (X == Z); [ congruence | reflexivity ].
Qed.

Lemma A_oqt_sqt : forall Z R (X:atom) T K, X <> Z -> qual R ->
  open_qt_rec K X (subst_qt Z R T) = subst_qt Z R (open_qt_rec K X T).
Proof.
  intros. rewrite (proj1 (A_subst_qt_open_qt Z R H0)). simpl.
  destruct (X == Z); [ congruence | reflexivity ].
Qed.

Lemma A_oqqt_sqqt : forall Z R (X:atom) T K, X <> Z -> qual R ->
  open_qqt_rec K X (subst_qqt Z R T) = subst_qqt Z R (open_qqt_rec K X T).
Proof.
  intros. rewrite (proj2 (A_subst_qt_open_qt Z R H0)). simpl.
  destruct (X == Z); [ congruence | reflexivity ].
Qed.

Lemma A_subst_ee_open_ee : forall (x y : atom) u e K, y <> x -> expr u ->
  open_ee_rec K y (subst_ee x u e) = subst_ee x u (open_ee_rec K y e).
Proof.
  intros x y u. induction e; intros; simpl.
  { destruct (K == n); simpl; [ destruct (y == x); [ congruence | reflexivity ] | reflexivity ]. }
  { destruct (a == x); simpl; [ apply open_ee_rec_expr; auto | reflexivity ]. }
  all: f_equal; auto.
Qed.

Lemma A_subst_ee_open_te : forall (x : atom) (X:atom) u e K, expr u ->
  open_te_rec K X (subst_ee x u e) = subst_ee x u (open_te_rec K X e).
Proof.
  intros x X u. induction e; intros; simpl.
  { reflexivity. }
  { destruct (a == x); simpl; [ apply open_te_rec_expr; auto | reflexivity ]. }
  all: f_equal; auto.
Qed.

Lemma A_subst_ee_open_qe : forall (x:atom) (X:atom) u e K, expr u ->
  open_qe_rec K X (subst_ee x u e) = subst_ee x u (open_qe_rec K X e).
Proof.
  intros x X u. induction e; intros; simpl.
  { reflexivity. }
  { destruct (a == x); simpl; [ apply open_qe_rec_expr; auto | reflexivity ]. }
  all: f_equal; auto.
Qed.

Lemma A_subst_te_open_ee : forall (Z y:atom) P e K,
  open_ee_rec K y (subst_te Z P e) = subst_te Z P (open_ee_rec K y e).
Proof.
  intros Z P y. induction e; intros; simpl.
  { destruct (K == n); simpl; reflexivity. }
  all: f_equal; auto.
Qed.

Lemma A_subst_te_open_te : forall (Z:atom) P (X:atom) e K, X <> Z -> type P ->
  open_te_rec K X (subst_te Z P e) = subst_te Z P (open_te_rec K X e).
Proof.
  intros Z P X. induction e; intros; simpl; f_equal; auto using A_ott_stt, A_otqt_stqt.
Qed.

Lemma A_subst_te_open_qe : forall (Z:atom) P (X:atom) e K, type P ->
  open_qe_rec K X (subst_te Z P e) = subst_te Z P (open_qe_rec K X e).
Proof.
  intros Z P X. induction e; intros; simpl; f_equal; auto using A_oqt_stt, A_oqqt_stqt.
Qed.

Lemma A_subst_qe_open_ee : forall (Z y : atom) R e K,
  open_ee_rec K y (subst_qe Z R e) = subst_qe Z R (open_ee_rec K y e).
Proof.
  intros Z P y. induction e; intros; simpl.
  { destruct (K == n); simpl; reflexivity. }
  all: f_equal; auto.
Qed.

Lemma A_subst_qe_open_te : forall (Z:atom) R (X:atom) e K,
  open_te_rec K X (subst_qe Z R e) = subst_qe Z R (open_te_rec K X e).
Proof.
  intros Z P X. induction e; intros; simpl; f_equal; auto using A_ott_sqt, A_otqt_sqqt.
Qed.

Lemma A_subst_qe_open_qe : forall (Z:atom) R (X:atom) e K, X <> Z -> qual R ->
  open_qe_rec K X (subst_qe Z R e) = subst_qe Z R (open_qe_rec K X e).
Proof.
  intros Z P X. induction e; intros; simpl; f_equal; auto using A_oqq_sqq, A_oqt_sqt, A_oqqt_sqqt.
Qed.

Lemma subst_ee_open_ee_var : forall x y u e,
  y <> x -> expr u ->
  open_ee (subst_ee x u e) (exp_fvar y) = subst_ee x u (open_ee e (exp_fvar y)).
Proof. intros. apply A_subst_ee_open_ee; auto. Qed.

Lemma subst_ee_open_te_var : forall x u e X,
  expr u ->
  open_te (subst_ee x u e) (typ_fvar X) = subst_ee x u (open_te e (typ_fvar X)).
Proof. intros. apply A_subst_ee_open_te; auto. Qed.

Lemma subst_ee_open_qe_var : forall x u e X,
  expr u ->
  open_qe (subst_ee x u e) (qua_fvar X) = subst_ee x u (open_qe e (qua_fvar X)).
Proof. intros. apply A_subst_ee_open_qe; auto. Qed.

Lemma subst_te_open_ee_var : forall Z P e y,
  open_ee (subst_te Z P e) (exp_fvar y) = subst_te Z P (open_ee e (exp_fvar y)).
Proof. intros. apply A_subst_te_open_ee; auto. Qed.

Lemma subst_te_open_te_var : forall Z P e X,
  X <> Z -> type P ->
  open_te (subst_te Z P e) (typ_fvar X) = subst_te Z P (open_te e (typ_fvar X)).
Proof. intros. apply A_subst_te_open_te; auto. Qed.

Lemma subst_te_open_qe_var : forall Z P e X,
  type P ->
  open_qe (subst_te Z P e) (qua_fvar X) = subst_te Z P (open_qe e (qua_fvar X)).
Proof. intros. apply A_subst_te_open_qe; auto. Qed.

Lemma subst_qe_open_ee_var : forall Z R e y,
  open_ee (subst_qe Z R e) (exp_fvar y) = subst_qe Z R (open_ee e (exp_fvar y)).
Proof. intros. apply A_subst_qe_open_ee; auto. Qed.

Lemma subst_qe_open_te_var : forall Z R e X,
  open_te (subst_qe Z R e) (typ_fvar X) = subst_qe Z R (open_te e (typ_fvar X)).
Proof. intros. apply A_subst_qe_open_te; auto. Qed.

Lemma subst_qe_open_qe_var : forall Z R e X,
  X <> Z -> qual R ->
  open_qe (subst_qe Z R e) (qua_fvar X) = subst_qe Z R (open_qe e (qua_fvar X)).
Proof. intros. apply A_subst_qe_open_qe; auto. Qed.

(** ** expressions: "intro" lemmas *)

Lemma A_subst_ee_intro : forall (x:atom) u e K,
  x `notin` fv_e e ->
  open_ee_rec K u e = subst_ee x u (open_ee_rec K x e).
Proof.
  intros x u. induction e; intros; simpl in *.
  { destruct (K == n); simpl; [ destruct (x == x); [ reflexivity | congruence ] | reflexivity ]. }
  { destruct (a == x); [ exfalso; fsetdec | reflexivity ]. }
  all: f_equal; auto; fsetdec.
Qed.

Lemma A_tt_intro1 : forall X U T K, X `notin` fv_t T ->
  open_tt_rec K U T = subst_tt X U (open_tt_rec K X T).
Proof. intros. apply (proj1 (A_tt_intro X U)); auto. Qed.
Lemma A_tt_intro2 : forall X U T K, X `notin` fv_qt T ->
  open_tqt_rec K U T = subst_tqt X U (open_tqt_rec K X T).
Proof. intros. apply (proj2 (A_tt_intro X U)); auto. Qed.
Lemma A_qt_intro1 : forall X R T K, X `notin` fv_t T ->
  open_qt_rec K R T = subst_qt X R (open_qt_rec K X T).
Proof. intros. apply (proj1 (A_qt_intro X R)); auto. Qed.
Lemma A_qt_intro2 : forall X R T K, X `notin` fv_qt T ->
  open_qqt_rec K R T = subst_qqt X R (open_qqt_rec K X T).
Proof. intros. apply (proj2 (A_qt_intro X R)); auto. Qed.

Lemma A_subst_te_intro : forall (X:atom) U e K,
  X `notin` fv_e e ->
  open_te_rec K U e = subst_te X U (open_te_rec K X e).
Proof.
  intros X U. induction e; intros; simpl in *.
  { reflexivity. }
  { reflexivity. }
  all: f_equal; first [ apply IHe | apply IHe1 | apply IHe2 | apply IHe3 | apply A_tt_intro1 | apply A_tt_intro2 | idtac ]; fsetdec.
Qed.

Lemma A_subst_qe_intro : forall (X:atom) R e K,
  X `notin` fv_e e ->
  open_qe_rec K R e = subst_qe X R (open_qe_rec K X e).
Proof.
  intros X U. induction e; intros; simpl in *.
  { reflexivity. }
  { reflexivity. }
  all: f_equal; first [ apply IHe | apply IHe1 | apply IHe2 | apply IHe3 | apply A_qt_intro1 | apply A_qt_intro2 | apply A_qq_intro | idtac ]; fsetdec.
Qed.

Lemma subst_ee_intro : forall x u e,
  x `notin` fv_e e -> expr u ->
  open_ee e u = subst_ee x u (open_ee e (exp_fvar x)).
Proof. intros. apply A_subst_ee_intro; auto. Qed.

Lemma subst_te_intro : forall X U e,
  X `notin` fv_e e -> type U ->
  open_te e U = subst_te X U (open_te e (typ_fvar X)).
Proof. intros. apply A_subst_te_intro; auto. Qed.

Lemma subst_qe_intro : forall X R e,
  X `notin` fv_e e -> qual R ->
  open_qe e R = subst_qe X R (open_qe e (qua_fvar X)).
Proof. intros. apply A_subst_qe_intro; auto. Qed.

(* ===== real/B ===== *)

(** * Section B: well-formedness of qualifiers, types and environments *)

(** ** helper schemes and facts *)

Scheme B_wf_typ_ind := Induction for wf_typ Sort Prop
  with B_wf_qtyp_ind := Induction for wf_qtyp Sort Prop.
Combined Scheme B_wf_mut from B_wf_typ_ind, B_wf_qtyp_ind.

Scheme B_typ_ind := Induction for typ Sort Prop
  with B_qtyp_ind := Induction for qtyp Sort Prop.
Combined Scheme B_typ_mut from B_typ_ind, B_qtyp_ind.

Lemma B_binds_split : forall (x y : atom) (a b : binding) F E,
  binds x a (F ++ y ~ b ++ E) ->
  binds x a F \/ (x = y /\ a = b) \/ binds x a E.
Proof.
  intros x y a b F E H.
  apply binds_app_iff in H. destruct H as [H | H]; [left; exact H | right].
  change (y ~ b ++ E) with ((y, b) :: E) in H.
  rewrite binds_cons_iff in H. exact H.
Qed.

(** ** basic facts *)

Lemma wf_env_uniq : forall E, wf_env E -> uniq E.
Proof.
  intros E H. induction H.
  - constructor.
  - apply uniq_push; assumption.
  - apply uniq_push; assumption.
  - apply uniq_push; assumption.
Qed.

Lemma wf_qua_qual : forall E Q, wf_qua E Q -> qual Q.
Proof.
  intros E Q H. induction H; constructor; assumption.
Qed.

Lemma B_wf_type_aux :
  (forall E T, wf_typ E T -> type T) /\ (forall E T, wf_qtyp E T -> qtype T).
Proof.
  apply B_wf_mut; intros.
  - constructor.
  - constructor.
  - constructor; assumption.
  - econstructor; [eassumption | exact H0].
  - econstructor; [eapply wf_qua_qual; eassumption | exact H].
  - constructor; assumption.
  - constructor; assumption.
  - constructor; [eapply wf_qua_qual; eassumption | assumption].
Qed.

Lemma wf_typ_type : forall E T, wf_typ E T -> type T.
Proof. intros. eapply (proj1 B_wf_type_aux); eassumption. Qed.

Lemma wf_qtyp_qtype : forall E T, wf_qtyp E T -> qtype T.
Proof. intros. eapply (proj2 B_wf_type_aux); eassumption. Qed.

(** ** weakening (note: [binds] needs no uniqueness) *)

Lemma wf_qua_weakening : forall E F G Q,
  wf_qua (F ++ E) Q -> wf_qua (F ++ G ++ E) Q.
Proof.
  intros E F G Q H. remember (F ++ E) as E0 eqn:Heq.
  induction H; subst; try constructor; auto.
  econstructor. apply binds_weaken. eassumption.
Qed.

Lemma B_wf_weak_aux :
  (forall E0 T, wf_typ E0 T -> forall F E G, E0 = F ++ E -> wf_typ (F ++ G ++ E) T) /\
  (forall E0 T, wf_qtyp E0 T -> forall F E G, E0 = F ++ E -> wf_qtyp (F ++ G ++ E) T).
Proof.
  apply B_wf_mut.
  - intros; constructor.
  - intros; econstructor. apply binds_weaken. subst. eassumption.
  - intros; constructor; auto.
  - intros L E T1 T2 W1 IH1 W2 IH2 F E0 G Heq. subst.
    econstructor; [auto|].
    intros X HX. rewrite_env ((X ~ bind_sub T1 ++ F) ++ G ++ E0).
    apply IH2; auto.
  - intros L E T1 T2 W1 W2 IH2 F E0 G Heq. subst.
    econstructor; [apply wf_qua_weakening; assumption|].
    intros X HX. rewrite_env ((X ~ bind_qua T1 ++ F) ++ G ++ E0).
    apply IH2; auto.
  - intros; subst; constructor; auto.
  - intros; subst; constructor; auto.
  - intros; subst; constructor; [apply wf_qua_weakening; assumption | auto].
Qed.

Lemma wf_typ_weakening : forall E F G T,
  wf_typ (F ++ E) T -> wf_typ (F ++ G ++ E) T.
Proof. intros. eapply (proj1 B_wf_weak_aux); eauto. Qed.

Lemma wf_qtyp_weakening : forall E F G T,
  wf_qtyp (F ++ E) T -> wf_qtyp (F ++ G ++ E) T.
Proof. intros. eapply (proj2 B_wf_weak_aux); eauto. Qed.

(** ** free atoms of well-formed things are bound *)

Lemma wf_qua_fv : forall E Q, wf_qua E Q -> fv_q Q [<=] dom E.
Proof.
  intros E Q H. induction H; simpl.
  - fsetdec.
  - apply binds_In in H. fsetdec.
  - fsetdec.
  - fsetdec.
  - fsetdec.
Qed.

Lemma B_fv_open_aux :
  (forall T K U, fv_t T [<=] fv_t (open_tt_rec K U T)) /\
  (forall T K U, fv_qt T [<=] fv_qt (open_tqt_rec K U T)).
Proof.
  apply B_typ_mut; intros; simpl; try fsetdec.
  - pose proof (H K U). pose proof (H0 (S K) U). fsetdec.
  - pose proof (H K U). pose proof (H0 (S K) U). fsetdec.
  - pose proof (H (S K) U). fsetdec.
  - pose proof (H K U). pose proof (H0 K U). fsetdec.
  - pose proof (H K U). pose proof (H0 K U). fsetdec.
  - pose proof (H K U). fsetdec.
  - pose proof (H K U). fsetdec.
Qed.

Lemma B_fv_open_qq_aux : forall Q K R, fv_q Q [<=] fv_q (open_qq_rec K R Q).
Proof.
  induction Q; intros; simpl; try fsetdec.
  - pose proof (IHQ1 K R). pose proof (IHQ2 K R). fsetdec.
  - pose proof (IHQ1 K R). pose proof (IHQ2 K R). fsetdec.
Qed.

Lemma B_fv_open_q_aux :
  (forall T K R, fv_t T [<=] fv_t (open_qt_rec K R T)) /\
  (forall T K R, fv_qt T [<=] fv_qt (open_qqt_rec K R T)).
Proof.
  apply B_typ_mut; intros; simpl; try fsetdec.
  - pose proof (H K R). pose proof (H0 (S K) R). fsetdec.
  - pose proof (H K R). pose proof (H0 (S K) R). fsetdec.
  - pose proof (H (S K) R). pose proof (B_fv_open_qq_aux q K R). fsetdec.
  - pose proof (H K R). pose proof (H0 K R). fsetdec.
  - pose proof (H K R). pose proof (H0 K R). fsetdec.
  - pose proof (H K R). fsetdec.
  - pose proof (H K R). pose proof (B_fv_open_qq_aux q K R). fsetdec.
Qed.

Lemma B_wf_fv_aux :
  (forall E T, wf_typ E T -> fv_t T [<=] dom E) /\
  (forall E T, wf_qtyp E T -> fv_qt T [<=] dom E).
Proof.
  apply B_wf_mut.
  - intros; simpl; fsetdec.
  - intros U E X Hb; simpl. apply binds_In in Hb. fsetdec.
  - intros E T1 T2 W1 IH1 W2 IH2; simpl. fsetdec.
  - intros L E T1 T2 W1 IH1 W2 IH2; simpl.
    pick fresh X for (L `union` fv_qt T2).
    assert (HX : X `notin` L) by fsetdec.
    pose proof (IH2 X HX) as H1. simpl in H1.
    pose proof (proj2 B_fv_open_aux T2 0 (typ_fvar X)) as H2. unfold open_tqt in H1.
    simpl in H2. fsetdec.
  - intros L E T1 T2 W1 W2 IH2; simpl.
    pick fresh X for (L `union` fv_qt T2).
    assert (HX : X `notin` L) by fsetdec.
    pose proof (IH2 X HX) as H1. simpl in H1.
    pose proof (proj2 B_fv_open_q_aux T2 0 (qua_fvar X)) as H2. unfold open_qqt in H1.
    pose proof (wf_qua_fv _ _ W1).
    simpl in H2. fsetdec.
  - intros E T1 T2 W1 IH1 W2 IH2; simpl. fsetdec.
  - intros E T1 T2 W1 IH1 W2 IH2; simpl. fsetdec.
  - intros E Q T W1 W2 IH; simpl. pose proof (wf_qua_fv _ _ W1). fsetdec.
Qed.

Lemma wf_typ_fv : forall E T, wf_typ E T -> fv_t T [<=] dom E.
Proof. intros. eapply (proj1 B_wf_fv_aux); eauto. Qed.

Lemma wf_qtyp_fv : forall E T, wf_qtyp E T -> fv_qt T [<=] dom E.
Proof. intros. eapply (proj2 B_wf_fv_aux); eauto. Qed.

Lemma wf_env_binds_typ_fresh : forall E x T Z,
  wf_env E -> binds x (bind_typ T) E -> Z `notin` dom E -> Z `notin` fv_qt T.
Proof.
  intros E x T Z H. induction H; intros Hb HZ.
  - inversion Hb.
  - simpl in HZ. change (X ~ bind_sub T0 ++ E) with ((X, bind_sub T0) :: E) in Hb.
    rewrite binds_cons_iff in Hb. destruct Hb as [[_ Hc] | Hb]; [discriminate|].
    apply IHwf_env; [exact Hb | fsetdec].
  - simpl in HZ. change (x0 ~ bind_typ T0 ++ E) with ((x0, bind_typ T0) :: E) in Hb.
    rewrite binds_cons_iff in Hb. destruct Hb as [[_ Hc] | Hb].
    + injection Hc as Hc. subst T.
      pose proof (wf_qtyp_fv _ _ H0) as Hs. intro Hin. apply Hs in Hin. fsetdec.
    + apply IHwf_env; [exact Hb | fsetdec].
  - simpl in HZ. change (X ~ bind_qua Q ++ E) with ((X, bind_qua Q) :: E) in Hb.
    rewrite binds_cons_iff in Hb. destruct Hb as [[_ Hc] | Hb]; [discriminate|].
    apply IHwf_env; [exact Hb | fsetdec].
Qed.

Lemma wf_env_binds_sub_fresh : forall E x T Z,
  wf_env E -> binds x (bind_sub T) E -> Z `notin` dom E -> Z `notin` fv_t T.
Proof.
  intros E x T Z H. induction H; intros Hb HZ.
  - inversion Hb.
  - simpl in HZ. change (X ~ bind_sub T0 ++ E) with ((X, bind_sub T0) :: E) in Hb.
    rewrite binds_cons_iff in Hb. destruct Hb as [[_ Hc] | Hb].
    + injection Hc as Hc. subst T0.
      pose proof (wf_typ_fv _ _ H0) as Hs. intro Hin. apply Hs in Hin. fsetdec.
    + apply IHwf_env; [exact Hb | fsetdec].
  - simpl in HZ. change (x0 ~ bind_typ T0 ++ E) with ((x0, bind_typ T0) :: E) in Hb.
    rewrite binds_cons_iff in Hb. destruct Hb as [[_ Hc] | Hb]; [discriminate|].
    apply IHwf_env; [exact Hb | fsetdec].
  - simpl in HZ. change (X ~ bind_qua Q ++ E) with ((X, bind_qua Q) :: E) in Hb.
    rewrite binds_cons_iff in Hb. destruct Hb as [[_ Hc] | Hb]; [discriminate|].
    apply IHwf_env; [exact Hb | fsetdec].
Qed.

Lemma wf_env_binds_qua_fresh : forall E x Q Z,
  wf_env E -> binds x (bind_qua Q) E -> Z `notin` dom E -> Z `notin` fv_q Q.
Proof.
  intros E x Q0 Z H. induction H; intros Hb HZ.
  - inversion Hb.
  - simpl in HZ. change (X ~ bind_sub T ++ E) with ((X, bind_sub T) :: E) in Hb.
    rewrite binds_cons_iff in Hb. destruct Hb as [[_ Hc] | Hb]; [discriminate|].
    apply IHwf_env; [exact Hb | fsetdec].
  - simpl in HZ. change (x0 ~ bind_typ T ++ E) with ((x0, bind_typ T) :: E) in Hb.
    rewrite binds_cons_iff in Hb. destruct Hb as [[_ Hc] | Hb]; [discriminate|].
    apply IHwf_env; [exact Hb | fsetdec].
  - simpl in HZ. change (X ~ bind_qua Q ++ E) with ((X, bind_qua Q) :: E) in Hb.
    rewrite binds_cons_iff in Hb. destruct Hb as [[_ Hc] | Hb].
    + injection Hc as Hc. subst Q.
      pose proof (wf_qua_fv _ _ H0) as Hs. intro Hin. apply Hs in Hin. fsetdec.
    + apply IHwf_env; [exact Hb | fsetdec].
Qed.

(** ** strengthening: removing a term-variable binding *)

Lemma B_binds_strengthen_typ : forall x y a V F E,
  binds x a (F ++ y ~ bind_typ V ++ E) ->
  (forall T, a <> bind_typ T) ->
  binds x a (F ++ E).
Proof.
  intros x y a V F E H Hn.
  apply B_binds_split in H. apply binds_app_iff.
  destruct H as [H | [[_ Ha] | H]]; [left; exact H | | right; exact H].
  exfalso. eapply Hn. exact Ha.
Qed.

Lemma wf_qua_strengthen_typ : forall F x V E Q,
  wf_qua (F ++ x ~ bind_typ V ++ E) Q -> wf_qua (F ++ E) Q.
Proof.
  intros F x V E Q H. remember (F ++ x ~ bind_typ V ++ E) as E0 eqn:Heq.
  induction H; subst; try constructor; auto.
  econstructor. eapply B_binds_strengthen_typ; [eassumption | intros; discriminate].
Qed.

Lemma B_wf_strengthen_aux : forall x V,
  (forall E0 T, wf_typ E0 T -> forall F E, E0 = F ++ x ~ bind_typ V ++ E -> wf_typ (F ++ E) T) /\
  (forall E0 T, wf_qtyp E0 T -> forall F E, E0 = F ++ x ~ bind_typ V ++ E -> wf_qtyp (F ++ E) T).
Proof.
  intros x V. apply B_wf_mut.
  - intros; constructor.
  - intros U E X Hb F E0 Heq. subst. econstructor.
    eapply B_binds_strengthen_typ; [eassumption | intros; discriminate].
  - intros; subst; constructor; auto.
  - intros L E T1 T2 W1 IH1 W2 IH2 F E0 Heq. subst.
    econstructor; [auto|].
    intros X HX. rewrite_env ((X ~ bind_sub T1 ++ F) ++ E0).
    apply IH2; auto.
  - intros L E T1 T2 W1 W2 IH2 F E0 Heq. subst.
    econstructor; [eapply wf_qua_strengthen_typ; eassumption|].
    intros X HX. rewrite_env ((X ~ bind_qua T1 ++ F) ++ E0).
    apply IH2; auto.
  - intros; subst; constructor; auto.
  - intros; subst; constructor; auto.
  - intros; subst; constructor; [eapply wf_qua_strengthen_typ; eassumption | auto].
Qed.

Lemma wf_typ_strengthen_typ : forall F x V E T,
  wf_typ (F ++ x ~ bind_typ V ++ E) T -> wf_typ (F ++ E) T.
Proof. intros. eapply (proj1 (B_wf_strengthen_aux x V)); eauto. Qed.

Lemma wf_qtyp_strengthen_typ : forall F x V E T,
  wf_qtyp (F ++ x ~ bind_typ V ++ E) T -> wf_qtyp (F ++ E) T.
Proof. intros. eapply (proj2 (B_wf_strengthen_aux x V)); eauto. Qed.

Lemma B_dom_repl : forall F Z (b b' : binding) E x,
  x `in` dom (F ++ Z ~ b ++ E) -> x `in` dom (F ++ Z ~ b' ++ E).
Proof.
  intros. repeat rewrite dom_app in *. simpl in *. fsetdec.
Qed.

Lemma B_notin_dom_repl : forall F Z (b b' : binding) E x,
  x `notin` dom (F ++ Z ~ b ++ E) -> x `notin` dom (F ++ Z ~ b' ++ E).
Proof.
  intros F Z b b' E x H Hin. apply H. eapply B_dom_repl. exact Hin.
Qed.

Lemma wf_env_strengthen_typ : forall F x V E,
  wf_env (F ++ x ~ bind_typ V ++ E) -> wf_env (F ++ E).
Proof.
  induction F as [|[a b] F IH]; intros x V E H; simpl in H.
  - inversion H; subst; assumption.
  - destruct b as [T|T|T]; inversion H; subst.
    + simpl. constructor.
      * eapply IH with (x := x) (V := V) (E := E); assumption.
      * eapply wf_typ_strengthen_typ with (x := x) (V := V); assumption.
      * repeat rewrite dom_app in *. simpl in *. fsetdec.
    + simpl. constructor.
      * eapply IH with (x := x) (V := V) (E := E); assumption.
      * eapply wf_qtyp_strengthen_typ with (x := x) (V := V); assumption.
      * repeat rewrite dom_app in *. simpl in *. fsetdec.
    + simpl. constructor.
      * eapply IH with (x := x) (V := V) (E := E); assumption.
      * eapply wf_qua_strengthen_typ with (x := x) (V := V); assumption.
      * repeat rewrite dom_app in *. simpl in *. fsetdec.
Qed.

(** ** narrowing / replacing a bound (wf does not look at bounds) *)

Lemma B_binds_repl : forall x Z (a b b' : binding) F E,
  binds x a (F ++ Z ~ b ++ E) ->
  binds x a (F ++ Z ~ b' ++ E) \/ (x = Z /\ a = b).
Proof.
  intros x Z a b b' F E H.
  apply B_binds_split in H.
  destruct H as [H | [H | H]].
  - left. apply binds_app_iff. left. exact H.
  - right. exact H.
  - left. apply binds_app_iff. right.
    change (Z ~ b' ++ E) with ((Z, b') :: E). rewrite binds_cons_iff. right. exact H.
Qed.

Lemma B_binds_repl_here : forall Z (b' : binding) F E,
  binds Z b' (F ++ Z ~ b' ++ E).
Proof.
  intros. apply binds_app_iff. right.
  change (Z ~ b' ++ E) with ((Z, b') :: E). rewrite binds_cons_iff. left. auto.
Qed.

Section B_repl.
Variables (Z : atom) (b b' : binding).
Variable Hsub : forall U, b = bind_sub U -> exists U', b' = bind_sub U'.
Variable Hqua : forall U, b = bind_qua U -> exists U', b' = bind_qua U'.

Lemma B_wf_qua_repl : forall F E A,
  wf_qua (F ++ Z ~ b ++ E) A -> wf_qua (F ++ Z ~ b' ++ E) A.
Proof.
  intros F E A H. remember (F ++ Z ~ b ++ E) as E0 eqn:Heq.
  induction H; subst.
  - constructor.
  - eapply B_binds_repl with (b' := b') in H. destruct H as [H | [H1 H2]].
    + econstructor. exact H.
    + subst X. destruct (Hqua _ (eq_sym H2)) as [U' HU']. subst b'.
      econstructor. apply B_binds_repl_here.
  - constructor; auto.
  - constructor; auto.
  - constructor.
Qed.

Lemma B_wf_repl_aux :
  (forall E0 T, wf_typ E0 T -> forall F E, E0 = F ++ Z ~ b ++ E -> wf_typ (F ++ Z ~ b' ++ E) T) /\
  (forall E0 T, wf_qtyp E0 T -> forall F E, E0 = F ++ Z ~ b ++ E -> wf_qtyp (F ++ Z ~ b' ++ E) T).
Proof.
  apply B_wf_mut.
  - intros; constructor.
  - intros U E X Hb F E0 Heq. subst.
    eapply B_binds_repl with (b' := b') in Hb. destruct Hb as [H | [H1 H2]].
    + econstructor. exact H.
    + subst X. destruct (Hsub _ (eq_sym H2)) as [U' HU']. subst b'.
      econstructor. apply B_binds_repl_here.
  - intros; subst; constructor; auto.
  - intros L E T1 T2 W1 IH1 W2 IH2 F E0 Heq. subst.
    econstructor; [auto|].
    intros X HX. rewrite_env ((X ~ bind_sub T1 ++ F) ++ Z ~ b' ++ E0).
    apply IH2; auto.
  - intros L E T1 T2 W1 W2 IH2 F E0 Heq. subst.
    econstructor; [apply B_wf_qua_repl; assumption|].
    intros X HX. rewrite_env ((X ~ bind_qua T1 ++ F) ++ Z ~ b' ++ E0).
    apply IH2; auto.
  - intros; subst; constructor; auto.
  - intros; subst; constructor; auto.
  - intros; subst; constructor; [apply B_wf_qua_repl; assumption | auto].
Qed.
End B_repl.


Ltac B_repl_side := first [ intros ? HB; discriminate HB | intros ? ?; eexists; reflexivity ].

Lemma wf_qua_narrow_sub : forall F Z Q P E A,
  wf_qua (F ++ Z ~ bind_sub Q ++ E) A -> wf_qua (F ++ Z ~ bind_sub P ++ E) A.
Proof.
  intros F Z Q P E A H.
  eapply (B_wf_qua_repl Z (bind_sub Q) (bind_sub P)); [ B_repl_side | B_repl_side | exact H ].
Qed.

Lemma wf_typ_narrow_sub : forall F Z Q P E T,
  wf_typ (F ++ Z ~ bind_sub Q ++ E) T -> wf_typ (F ++ Z ~ bind_sub P ++ E) T.
Proof.
  intros F Z Q P E T H.
  eapply (proj1 (B_wf_repl_aux Z (bind_sub Q) (bind_sub P) _ _)); [ exact H | reflexivity ].
  Unshelve. all: B_repl_side.
Qed.

Lemma wf_qtyp_narrow_sub : forall F Z Q P E T,
  wf_qtyp (F ++ Z ~ bind_sub Q ++ E) T -> wf_qtyp (F ++ Z ~ bind_sub P ++ E) T.
Proof.
  intros F Z Q P E T H.
  eapply (proj2 (B_wf_repl_aux Z (bind_sub Q) (bind_sub P) _ _)); [ exact H | reflexivity ].
  Unshelve. all: B_repl_side.
Qed.

Lemma wf_qua_narrow_qua : forall F Z Q P E A,
  wf_qua (F ++ Z ~ bind_qua Q ++ E) A -> wf_qua (F ++ Z ~ bind_qua P ++ E) A.
Proof.
  intros F Z Q P E A H.
  eapply (B_wf_qua_repl Z (bind_qua Q) (bind_qua P)); [ B_repl_side | B_repl_side | exact H ].
Qed.

Lemma wf_typ_narrow_qua : forall F Z Q P E T,
  wf_typ (F ++ Z ~ bind_qua Q ++ E) T -> wf_typ (F ++ Z ~ bind_qua P ++ E) T.
Proof.
  intros F Z Q P E T H.
  eapply (proj1 (B_wf_repl_aux Z (bind_qua Q) (bind_qua P) _ _)); [ exact H | reflexivity ].
  Unshelve. all: B_repl_side.
Qed.

Lemma wf_qtyp_narrow_qua : forall F Z Q P E T,
  wf_qtyp (F ++ Z ~ bind_qua Q ++ E) T -> wf_qtyp (F ++ Z ~ bind_qua P ++ E) T.
Proof.
  intros F Z Q P E T H.
  eapply (proj2 (B_wf_repl_aux Z (bind_qua Q) (bind_qua P) _ _)); [ exact H | reflexivity ].
  Unshelve. all: B_repl_side.
Qed.

Lemma wf_env_narrow_sub : forall F Z Q P E,
  wf_env (F ++ Z ~ bind_sub Q ++ E) -> wf_typ E P ->
  wf_env (F ++ Z ~ bind_sub P ++ E).
Proof.
  induction F as [|[a b] F IH]; intros Z Q P E H HP; simpl in H.
  - inversion H; subst. simpl. constructor; assumption.
  - destruct b as [T|T|T]; inversion H; subst; simpl.
    + constructor.
      * eapply IH with (Q := Q); assumption.
      * eapply wf_typ_narrow_sub with (Q := Q); assumption.
      * eapply B_notin_dom_repl with (b := bind_sub Q); assumption.
    + constructor.
      * eapply IH with (Q := Q); assumption.
      * eapply wf_qtyp_narrow_sub with (Q := Q); assumption.
      * eapply B_notin_dom_repl with (b := bind_sub Q); assumption.
    + constructor.
      * eapply IH with (Q := Q); assumption.
      * eapply wf_qua_narrow_sub with (Q := Q); assumption.
      * eapply B_notin_dom_repl with (b := bind_sub Q); assumption.
Qed.

Lemma wf_env_narrow_qua : forall F Z Q P E,
  wf_env (F ++ Z ~ bind_qua Q ++ E) -> wf_qua E P ->
  wf_env (F ++ Z ~ bind_qua P ++ E).
Proof.
  induction F as [|[a b] F IH]; intros Z Q P E H HP; simpl in H.
  - inversion H; subst. simpl. constructor; assumption.
  - destruct b as [T|T|T]; inversion H; subst; simpl.
    + constructor.
      * eapply IH with (Q := Q); assumption.
      * eapply wf_typ_narrow_qua with (Q := Q); assumption.
      * eapply B_notin_dom_repl with (b := bind_qua Q); assumption.
    + constructor.
      * eapply IH with (Q := Q); assumption.
      * eapply wf_qtyp_narrow_qua with (Q := Q); assumption.
      * eapply B_notin_dom_repl with (b := bind_qua Q); assumption.
    + constructor.
      * eapply IH with (Q := Q); assumption.
      * eapply wf_qua_narrow_qua with (Q := Q); assumption.
      * eapply B_notin_dom_repl with (b := bind_qua Q); assumption.
Qed.

(** ** substitution of a type variable *)

Lemma B_subst_tt_fvar_neq : forall X Z P, X <> Z -> subst_tt Z P (typ_fvar X) = typ_fvar X.
Proof.
  intros X Z P H. simpl. destruct (X == Z); [contradiction | reflexivity].
Qed.

Lemma B_subst_qq_fvar_neq : forall X Z R, X <> Z -> subst_qq Z R (qua_fvar X) = qua_fvar X.
Proof.
  intros X Z R H. simpl. destruct (X == Z); [contradiction | reflexivity].
Qed.


Lemma wf_qua_subst_tb : forall F Z Q E P A,
  wf_qua (F ++ Z ~ bind_sub Q ++ E) A ->
  wf_qua (map (subst_tb Z P) F ++ E) A.
Proof.
  intros F Z Q E P A H. remember (F ++ Z ~ bind_sub Q ++ E) as E0 eqn:Heq.
  induction H; subst.
  - constructor.
  - apply B_binds_split in H. econstructor. apply binds_app_iff.
    destruct H as [H | [[_ H] | H]].
    + left. apply (binds_map_2 _ _ (subst_tb Z P)) in H. exact H.
    + discriminate.
    + right. exact H.
  - constructor; auto.
  - constructor; auto.
  - constructor.
Qed.

Lemma B_wf_subst_tb_aux : forall Z Q E P,
  wf_typ E P ->
  (forall E0 T, wf_typ E0 T -> forall F, E0 = F ++ Z ~ bind_sub Q ++ E ->
     wf_typ (map (subst_tb Z P) F ++ E) (subst_tt Z P T)) /\
  (forall E0 T, wf_qtyp E0 T -> forall F, E0 = F ++ Z ~ bind_sub Q ++ E ->
     wf_qtyp (map (subst_tb Z P) F ++ E) (subst_tqt Z P T)).
Proof.
  intros Z Q E P HP.
  assert (HPt : type P) by (eapply wf_typ_type; eassumption).
  apply B_wf_mut.
  - intros; constructor.
  - intros U E0 X Hb F Heq. subst. simpl.
    destruct (X == Z).
    + subst X. exact (wf_typ_weakening E nil (map (subst_tb Z P) F) P HP).
    + apply B_binds_split in Hb. 
      destruct Hb as [H | [[H _] | H]].
      * apply (binds_map_2 _ _ (subst_tb Z P)) in H. econstructor.
        apply binds_app_iff. left. exact H.
      * contradiction.
      * econstructor. apply binds_app_iff. right. exact H.
  - intros; subst; simpl; constructor; auto.
  - intros L E0 T1 T2 W1 IH1 W2 IH2 F Heq. subst. simpl.
    apply wf_typ_all with (L := L `union` {{Z}}); [auto|].
    intros X HX.
    assert (HXL : X `notin` L) by fsetdec.
    assert (HXZ : X <> Z) by fsetdec.
    pose proof (IH2 X HXL (X ~ bind_sub T1 ++ F) eq_refl) as H.
    rewrite subst_tqt_open_tqt in H; [|exact HPt].
    rewrite B_subst_tt_fvar_neq in H; [|exact HXZ].
    exact H.
  - intros L E0 T1 T2 W1 W2 IH2 F Heq. subst. simpl.
    apply wf_typ_qall with (L := L `union` {{Z}}); [eapply wf_qua_subst_tb; eassumption|].
    intros X HX.
    assert (HXL : X `notin` L) by fsetdec.
    pose proof (IH2 X HXL (X ~ bind_qua T1 ++ F) eq_refl) as H.
    rewrite subst_tqt_open_qqt in H; [|exact HPt].
    exact H.
  - intros; subst; simpl; constructor; auto.
  - intros; subst; simpl; constructor; auto.
  - intros E0 Q0 T W1 W2 IH F Heq. subst. simpl. constructor; auto.
    eapply wf_qua_subst_tb; eassumption.
Qed.

Lemma wf_typ_subst_tb : forall F Z Q E P T,
  wf_typ (F ++ Z ~ bind_sub Q ++ E) T -> wf_typ E P ->
  wf_typ (map (subst_tb Z P) F ++ E) (subst_tt Z P T).
Proof.
  intros F Z Q E P T H HP.
  eapply (proj1 (B_wf_subst_tb_aux Z Q E P HP)); [exact H | reflexivity].
Qed.

Lemma wf_qtyp_subst_tb : forall F Z Q E P T,
  wf_qtyp (F ++ Z ~ bind_sub Q ++ E) T -> wf_typ E P ->
  wf_qtyp (map (subst_tb Z P) F ++ E) (subst_tqt Z P T).
Proof.
  intros F Z Q E P T H HP.
  eapply (proj2 (B_wf_subst_tb_aux Z Q E P HP)); [exact H | reflexivity].
Qed.

Lemma B_notin_dom_map_app : forall (f : binding -> binding) F E a (Z : atom) (b : binding),
  a `notin` dom (F ++ Z ~ b ++ E) -> a `notin` dom (map f F ++ E).
Proof.
  intros f F E a Z b H.
  pose proof (dom_map _ _ f F) as Hm.
  repeat rewrite dom_app in *. simpl in *. fsetdec.
Qed.

Lemma wf_env_subst_tb : forall F Z Q E P,
  wf_env (F ++ Z ~ bind_sub Q ++ E) -> wf_typ E P ->
  wf_env (map (subst_tb Z P) F ++ E).
Proof.
  induction F as [|[a b] F IH]; intros Z Q E P H HP; simpl in H.
  - inversion H; subst. simpl. assumption.
  - destruct b as [T|T|T]; inversion H; subst; simpl.
    + constructor.
      * eapply IH with (Q := Q); assumption.
      * eapply wf_typ_subst_tb with (Q := Q); assumption.
      * eapply B_notin_dom_map_app with (Z := Z) (b := bind_sub Q); assumption.
    + constructor.
      * eapply IH with (Q := Q); assumption.
      * eapply wf_qtyp_subst_tb with (Q := Q); assumption.
      * eapply B_notin_dom_map_app with (Z := Z) (b := bind_sub Q); assumption.
    + constructor.
      * eapply IH with (Q := Q); assumption.
      * eapply wf_qua_subst_tb with (Q := Q); assumption.
      * eapply B_notin_dom_map_app with (Z := Z) (b := bind_sub Q); assumption.
Qed.

(** ** substitution of a qualifier variable *)

Lemma wf_qua_subst_qb : forall F Z Q E R A,
  wf_qua (F ++ Z ~ bind_qua Q ++ E) A -> wf_qua E R ->
  wf_qua (map (subst_qb Z R) F ++ E) (subst_qq Z R A).
Proof.
  intros F Z Q E R A H HR. remember (F ++ Z ~ bind_qua Q ++ E) as E0 eqn:Heq.
  induction H; subst; simpl.
  - constructor.
  - destruct (X == Z).
    + subst X. exact (wf_qua_weakening E nil (map (subst_qb Z R) F) R HR).
    + apply B_binds_split in H.
      destruct H as [H | [[H _] | H]].
      * apply (binds_map_2 _ _ (subst_qb Z R)) in H. econstructor.
        apply binds_app_iff. left. exact H.
      * contradiction.
      * econstructor. apply binds_app_iff. right. exact H.
  - constructor; auto.
  - constructor; auto.
  - constructor.
Qed.

Lemma B_wf_subst_qb_aux : forall Z Q E R,
  wf_qua E R ->
  (forall E0 T, wf_typ E0 T -> forall F, E0 = F ++ Z ~ bind_qua Q ++ E ->
     wf_typ (map (subst_qb Z R) F ++ E) (subst_qt Z R T)) /\
  (forall E0 T, wf_qtyp E0 T -> forall F, E0 = F ++ Z ~ bind_qua Q ++ E ->
     wf_qtyp (map (subst_qb Z R) F ++ E) (subst_qqt Z R T)).
Proof.
  intros Z Q E R HR.
  assert (HRq : qual R) by (eapply wf_qua_qual; eassumption).
  apply B_wf_mut.
  - intros; constructor.
  - intros U E0 X Hb F Heq. subst. simpl.
    apply B_binds_split in Hb.
    destruct Hb as [H | [[_ H] | H]].
    * apply (binds_map_2 _ _ (subst_qb Z R)) in H. econstructor.
      apply binds_app_iff. left. exact H.
    * discriminate.
    * econstructor. apply binds_app_iff. right. exact H.
  - intros; subst; simpl; constructor; auto.
  - intros L E0 T1 T2 W1 IH1 W2 IH2 F Heq. subst. simpl.
    apply wf_typ_all with (L := L); [auto|].
    intros X HX.
    pose proof (IH2 X HX (X ~ bind_sub T1 ++ F) eq_refl) as H.
    rewrite subst_qqt_open_tqt in H.
    exact H.
  - intros L E0 T1 T2 W1 W2 IH2 F Heq. subst. simpl.
    apply wf_typ_qall with (L := L `union` {{Z}}); [eapply wf_qua_subst_qb; eassumption|].
    intros X HX.
    assert (HXL : X `notin` L) by fsetdec.
    assert (HXZ : X <> Z) by fsetdec.
    pose proof (IH2 X HXL (X ~ bind_qua T1 ++ F) eq_refl) as H.
    rewrite subst_qqt_open_qqt in H; [|exact HRq].
    rewrite B_subst_qq_fvar_neq in H; [|exact HXZ].
    exact H.
  - intros; subst; simpl; constructor; auto.
  - intros; subst; simpl; constructor; auto.
  - intros E0 Q0 T W1 W2 IH F Heq. subst. simpl. constructor; auto.
    eapply wf_qua_subst_qb; eassumption.
Qed.

Lemma wf_typ_subst_qb : forall F Z Q E R T,
  wf_typ (F ++ Z ~ bind_qua Q ++ E) T -> wf_qua E R ->
  wf_typ (map (subst_qb Z R) F ++ E) (subst_qt Z R T).
Proof.
  intros F Z Q E R T H HR.
  eapply (proj1 (B_wf_subst_qb_aux Z Q E R HR)); [exact H | reflexivity].
Qed.

Lemma wf_qtyp_subst_qb : forall F Z Q E R T,
  wf_qtyp (F ++ Z ~ bind_qua Q ++ E) T -> wf_qua E R ->
  wf_qtyp (map (subst_qb Z R) F ++ E) (subst_qqt Z R T).
Proof.
  intros F Z Q E R T H HR.
  eapply (proj2 (B_wf_subst_qb_aux Z Q E R HR)); [exact H | reflexivity].
Qed.

Lemma wf_env_subst_qb : forall F Z Q E R,
  wf_env (F ++ Z ~ bind_qua Q ++ E) -> wf_qua E R ->
  wf_env (map (subst_qb Z R) F ++ E).
Proof.
  induction F as [|[a b] F IH]; intros Z Q E R H HR; simpl in H.
  - inversion H; subst. simpl. assumption.
  - destruct b as [T|T|T]; inversion H; subst; simpl.
    + constructor.
      * eapply IH with (Q := Q); assumption.
      * eapply wf_typ_subst_qb with (Q := Q); assumption.
      * eapply B_notin_dom_map_app with (Z := Z) (b := bind_qua Q); assumption.
    + constructor.
      * eapply IH with (Q := Q); assumption.
      * eapply wf_qtyp_subst_qb with (Q := Q); assumption.
      * eapply B_notin_dom_map_app with (Z := Z) (b := bind_qua Q); assumption.
    + constructor.
      * eapply IH with (Q := Q); assumption.
      * eapply wf_qua_subst_qb with (Q := Q); assumption.
      * eapply B_notin_dom_map_app with (Z := Z) (b := bind_qua Q); assumption.
Qed.

(* ===== real/C ===== *)
From Stdlib Require Import Lia.

(** * Section C: the qualifier ordering [subqual] *)

Fixpoint C_qsize (Q : qua) : nat :=
  match Q with
  | qua_meet Q1 Q2 => S (C_qsize Q1 + C_qsize Q2)
  | qua_join Q1 Q2 => S (C_qsize Q1 + C_qsize Q2)
  | _ => 1
  end.

Lemma C_binds_mid : forall (F E : env) X Z (b c : binding),
  binds X b (F ++ Z ~ c ++ E) ->
  binds X b F \/ (X = Z /\ b = c) \/ binds X b E.
Proof.
  intros F E X Z b c H.
  apply binds_app_1 in H. destruct H as [H | H]; [left; exact H|].
  right. unfold binds in H. simpl in H. destruct H as [H | H].
  - left. inversion H; auto.
  - right. exact H.
Qed.

Lemma C_wf_env_tail : forall F E, wf_env (F ++ E) -> wf_env E.
Proof.
  induction F as [|[x b] F IH]; intros E H; simpl in H; auto.
  inversion H; subst; apply IH; auto.
Qed.

Lemma C_wf_qua_bound : forall F Z Q E,
  wf_env (F ++ Z ~ bind_qua Q ++ E) -> wf_env E /\ wf_qua E Q /\ Z `notin` dom E.
Proof.
  intros F Z Q E H.
  apply C_wf_env_tail in H. simpl_env in H. inversion H; subst.
  repeat split; auto.
Qed.

Lemma C_wf_abstractize : forall E s, wf_qua E (abstractize s).
Proof. intros E [|]; simpl; constructor. Qed.

Lemma subqual_regular : forall E A B,
  subqual E A B -> wf_env E /\ wf_qua E A /\ wf_qua E B.
Proof.
  intros E A B H. induction H;
    try (destruct IHsubqual as [? [? ?]]);
    try (destruct IHsubqual1 as [? [? ?]]);
    try (destruct IHsubqual2 as [? [? ?]]);
    repeat split; auto using wf_qua_join, wf_qua_meet, wf_qua_top, wf_qua_bot.
  eapply wf_qua_fvar; eauto.
Qed.

Lemma C_subqual_wf_env : forall E A B, subqual E A B -> wf_env E.
Proof. intros. apply subqual_regular in H. tauto. Qed.
Lemma C_subqual_wf_l : forall E A B, subqual E A B -> wf_qua E A.
Proof. intros. apply subqual_regular in H. tauto. Qed.
Lemma C_subqual_wf_r : forall E A B, subqual E A B -> wf_qua E B.
Proof. intros. apply subqual_regular in H. tauto. Qed.

Lemma C_subqual_weakening : forall E' A B, subqual E' A B ->
  forall F E G, E' = F ++ E -> wf_env (F ++ G ++ E) -> subqual (F ++ G ++ E) A B.
Proof.
  intros E' A B H. induction H; intros F0 E0 G Heq Hwf; subst.
  - apply subqual_top; auto. apply wf_qua_weakening; auto.
  - apply subqual_bot; auto. apply wf_qua_weakening; auto.
  - apply subqual_refl_qvar; auto. apply wf_qua_weakening; auto.
  - eapply subqual_trans_qvar; [|apply IHsubqual; auto].
    apply binds_weaken; auto.
  - apply subqual_join_inl; auto. apply wf_qua_weakening; auto.
  - apply subqual_join_inr; auto. apply wf_qua_weakening; auto.
  - apply subqual_join_elim; auto.
  - apply subqual_meet_eliml; auto. apply wf_qua_weakening; auto.
  - apply subqual_meet_elimr; auto. apply wf_qua_weakening; auto.
  - apply subqual_meet_intro; auto.
Qed.

Lemma subqual_weakening : forall E F G A B,
  subqual (F ++ E) A B -> wf_env (F ++ G ++ E) -> subqual (F ++ G ++ E) A B.
Proof. intros. eapply C_subqual_weakening; eauto. Qed.

Lemma C_subqual_strengthen_typ : forall E' A B, subqual E' A B ->
  forall F x V E, E' = F ++ x ~ bind_typ V ++ E -> subqual (F ++ E) A B.
Proof.
  intros E' A B H. induction H; intros F0 x V E0 Heq; subst.
  - apply subqual_top; [eapply wf_env_strengthen_typ|eapply wf_qua_strengthen_typ]; eauto.
  - apply subqual_bot; [eapply wf_env_strengthen_typ|eapply wf_qua_strengthen_typ]; eauto.
  - apply subqual_refl_qvar; [eapply wf_env_strengthen_typ|eapply wf_qua_strengthen_typ]; eauto.
  - eapply subqual_trans_qvar; [|eapply IHsubqual; eauto].
    apply C_binds_mid in H as [H|[[? ?]|H]]; try discriminate.
    + apply binds_app_l; auto.
    + apply binds_app_r; auto.
  - apply subqual_join_inl; [eapply IHsubqual|eapply wf_qua_strengthen_typ]; eauto.
  - apply subqual_join_inr; [eapply wf_qua_strengthen_typ|eapply IHsubqual]; eauto.
  - apply subqual_join_elim; [eapply IHsubqual1|eapply IHsubqual2]; eauto.
  - apply subqual_meet_eliml; [eapply IHsubqual|eapply wf_qua_strengthen_typ]; eauto.
  - apply subqual_meet_elimr; [eapply wf_qua_strengthen_typ|eapply IHsubqual]; eauto.
  - apply subqual_meet_intro; [eapply IHsubqual1|eapply IHsubqual2]; eauto.
Qed.

Lemma subqual_strengthen_typ : forall F x V E A B,
  subqual (F ++ x ~ bind_typ V ++ E) A B -> subqual (F ++ E) A B.
Proof. intros. eapply C_subqual_strengthen_typ; eauto. Qed.

Lemma subqual_refl : forall E A, wf_env E -> wf_qua E A -> subqual E A A.
Proof.
  intros E A HE H. induction H.
  - apply subqual_top; auto; constructor.
  - apply subqual_refl_qvar; auto; eapply wf_qua_fvar; eauto.
  - apply subqual_meet_intro.
    + apply subqual_meet_eliml; auto.
    + apply subqual_meet_elimr; auto.
  - apply subqual_join_elim.
    + apply subqual_join_inl; auto.
    + apply subqual_join_inr; auto.
  - apply subqual_bot; auto; constructor.
Qed.

Lemma C_cut : forall n E A B, subqual E A B -> C_qsize B = n ->
  forall C, subqual E B C -> subqual E A C.
Proof.
  intro n. induction n as [n IHn] using lt_wf_ind.
  intros E A B d1. induction d1; intros Hn C d2.
  - (* top *)
    remember qua_top as B eqn:HB. induction d2; try discriminate HB.
    + apply subqual_top; auto.
    + apply subqual_join_inl; auto.
    + apply subqual_join_inr; auto.
    + apply subqual_meet_intro; auto.
  - (* bot *)
    apply subqual_bot; auto. eapply C_subqual_wf_r; eauto.
  - (* refl *) exact d2.
  - (* trans_qvar *)
    eapply subqual_trans_qvar; eauto.
  - (* join_inl *)
    subst n. remember (qua_join R1 R2) as B eqn:HB. induction d2; try discriminate HB.
    + apply subqual_top; [eapply C_subqual_wf_env|eapply C_subqual_wf_l]; eauto.
    + apply subqual_join_inl; auto.
    + apply subqual_join_inr; auto.
    + inversion HB; subst. eapply (IHn (C_qsize R1) ltac:(simpl; lia) _ _ R1 d1 eq_refl); eassumption.
    + apply subqual_meet_intro; auto.
  - (* join_inr *)
    subst n. remember (qua_join R1 R2) as B eqn:HB. induction d2; try discriminate HB.
    + apply subqual_top; [eapply C_subqual_wf_env|eapply C_subqual_wf_l]; eauto.
    + apply subqual_join_inl; auto.
    + apply subqual_join_inr; auto.
    + inversion HB; subst. eapply (IHn (C_qsize R2) ltac:(simpl; lia) _ _ R2 d1 eq_refl); eassumption.
    + apply subqual_meet_intro; auto.
  - (* join_elim *)
    apply subqual_join_elim; auto.
  - apply subqual_meet_eliml; auto.
  - apply subqual_meet_elimr; auto.
  - (* meet_intro *)
    subst n. remember (qua_meet R1 R2) as B eqn:HB. induction d2; try discriminate HB.
    + apply subqual_top; [eapply C_subqual_wf_env|eapply C_subqual_wf_l]; eauto.
    + apply subqual_join_inl; auto.
    + apply subqual_join_inr; auto.
    + inversion HB; subst. eapply (IHn (C_qsize R1) ltac:(simpl; lia) _ _ R1 d1_1 eq_refl); eassumption.
    + inversion HB; subst. eapply (IHn (C_qsize R2) ltac:(simpl; lia) _ _ R2 d1_2 eq_refl); eassumption.
    + apply subqual_meet_intro; auto.
Qed.

Lemma subqual_trans : forall E A B C,
  subqual E A B -> subqual E B C -> subqual E A C.
Proof. intros. eapply C_cut; eauto. Qed.

(** Narrowing a qualifier bound. *)
Lemma C_subqual_narrowing_qua : forall E' A B, subqual E' A B ->
  forall F Z Q P E, E' = F ++ Z ~ bind_qua Q ++ E -> subqual E P Q ->
  subqual (F ++ Z ~ bind_qua P ++ E) A B.
Proof.
  intros E' A B H. induction H; intros F0 Z0 Q0 P0 E0 Heq HPQ; subst.
  - apply subqual_top; [eapply wf_env_narrow_qua|eapply wf_qua_narrow_qua]; eauto;
      eapply C_subqual_wf_l; eauto.
  - apply subqual_bot; [eapply wf_env_narrow_qua|eapply wf_qua_narrow_qua]; eauto;
      eapply C_subqual_wf_l; eauto.
  - apply subqual_refl_qvar; [eapply wf_env_narrow_qua|eapply wf_qua_narrow_qua]; eauto;
      eapply C_subqual_wf_l; eauto.
  - assert (HE := C_subqual_wf_env _ _ _ H0).
    assert (Hwf : wf_env (F0 ++ Z0 ~ bind_qua P0 ++ E0)).
    { eapply wf_env_narrow_qua; eauto. eapply C_subqual_wf_l; eauto. }
    apply C_binds_mid in H as [H|[[? Hb]|H]].
    + eapply subqual_trans_qvar; [|eapply IHsubqual; eauto].
      apply binds_app_l; auto.
    + subst. injection Hb as Hb. subst.
      eapply subqual_trans_qvar with (R := P0).
      * apply binds_app_r. simpl. unfold binds. simpl. auto.
      * assert (HW : subqual (F0 ++ Z0 ~ bind_qua P0 ++ E0) P0 Q0).
        { rewrite_env (nil ++ (F0 ++ Z0 ~ bind_qua P0) ++ E0).
          apply subqual_weakening; [exact HPQ|]. simpl_env. auto. }
        eapply subqual_trans; [exact HW|]. eapply IHsubqual; eauto.
    + eapply subqual_trans_qvar; [|eapply IHsubqual; eauto].
      apply binds_app_r. apply binds_app_r; auto.
  - apply subqual_join_inl; [eapply IHsubqual; eauto|]. eapply wf_qua_narrow_qua; eauto.
  - apply subqual_join_inr; [|eapply IHsubqual; eauto]. eapply wf_qua_narrow_qua; eauto.
  - apply subqual_join_elim; [eapply IHsubqual1|eapply IHsubqual2]; eauto.
  - apply subqual_meet_eliml; [eapply IHsubqual; eauto|]. eapply wf_qua_narrow_qua; eauto.
  - apply subqual_meet_elimr; [|eapply IHsubqual; eauto]. eapply wf_qua_narrow_qua; eauto.
  - apply subqual_meet_intro; [eapply IHsubqual1|eapply IHsubqual2]; eauto.
Qed.

Lemma subqual_narrowing_qua : forall F Z Q P E A B,
  subqual (F ++ Z ~ bind_qua Q ++ E) A B -> subqual E P Q ->
  subqual (F ++ Z ~ bind_qua P ++ E) A B.
Proof. intros. eapply C_subqual_narrowing_qua; eauto. Qed.

(** Replacing a type bound: [subqual] does not look at type bounds. *)
Lemma C_subqual_narrowing_sub : forall E' A B, subqual E' A B ->
  forall F Z Q P E, E' = F ++ Z ~ bind_sub Q ++ E -> wf_typ E P ->
  subqual (F ++ Z ~ bind_sub P ++ E) A B.
Proof.
  intros E' A B H. induction H; intros F0 Z0 Q0 P0 E0 Heq HP; subst.
  - apply subqual_top; [eapply wf_env_narrow_sub|eapply wf_qua_narrow_sub]; eauto.
  - apply subqual_bot; [eapply wf_env_narrow_sub|eapply wf_qua_narrow_sub]; eauto.
  - apply subqual_refl_qvar; [eapply wf_env_narrow_sub|eapply wf_qua_narrow_sub]; eauto.
  - eapply subqual_trans_qvar; [|eapply IHsubqual; eauto].
    apply C_binds_mid in H as [H|[[? Hb]|H]]; try discriminate.
    + apply binds_app_l; auto.
    + apply binds_app_r. apply binds_app_r; auto.
  - apply subqual_join_inl; [eapply IHsubqual; eauto|]. eapply wf_qua_narrow_sub; eauto.
  - apply subqual_join_inr; [|eapply IHsubqual; eauto]. eapply wf_qua_narrow_sub; eauto.
  - apply subqual_join_elim; [eapply IHsubqual1|eapply IHsubqual2]; eauto.
  - apply subqual_meet_eliml; [eapply IHsubqual; eauto|]. eapply wf_qua_narrow_sub; eauto.
  - apply subqual_meet_elimr; [|eapply IHsubqual; eauto]. eapply wf_qua_narrow_sub; eauto.
  - apply subqual_meet_intro; [eapply IHsubqual1|eapply IHsubqual2]; eauto.
Qed.

Lemma subqual_narrowing_sub : forall F Z Q P E A B,
  subqual (F ++ Z ~ bind_sub Q ++ E) A B -> wf_typ E P ->
  subqual (F ++ Z ~ bind_sub P ++ E) A B.
Proof. intros. eapply C_subqual_narrowing_sub; eauto. Qed.

Lemma C_subqual_subst_tb : forall E' A B, subqual E' A B ->
  forall F Z Q E P, E' = F ++ Z ~ bind_sub Q ++ E -> wf_typ E P ->
  subqual (map (subst_tb Z P) F ++ E) A B.
Proof.
  intros E' A B H. induction H; intros F0 Z0 Q0 E0 P0 Heq HP; subst.
  - apply subqual_top; [eapply wf_env_subst_tb|eapply wf_qua_subst_tb]; eauto.
  - apply subqual_bot; [eapply wf_env_subst_tb|eapply wf_qua_subst_tb]; eauto.
  - apply subqual_refl_qvar; [eapply wf_env_subst_tb|eapply wf_qua_subst_tb]; eauto.
  - eapply subqual_trans_qvar; [|eapply IHsubqual; eauto].
    apply C_binds_mid in H as [H|[[? Hb]|H]]; try discriminate.
    + apply binds_app_l. apply (binds_map _ _ (subst_tb Z0 P0)) in H. exact H.
    + apply binds_app_r; auto.
  - apply subqual_join_inl; [eapply IHsubqual; eauto|]. eapply wf_qua_subst_tb; eauto.
  - apply subqual_join_inr; [|eapply IHsubqual; eauto]. eapply wf_qua_subst_tb; eauto.
  - apply subqual_join_elim; [eapply IHsubqual1|eapply IHsubqual2]; eauto.
  - apply subqual_meet_eliml; [eapply IHsubqual; eauto|]. eapply wf_qua_subst_tb; eauto.
  - apply subqual_meet_elimr; [|eapply IHsubqual; eauto]. eapply wf_qua_subst_tb; eauto.
  - apply subqual_meet_intro; [eapply IHsubqual1|eapply IHsubqual2]; eauto.
Qed.

Lemma subqual_subst_tb : forall F Z Q E P A B,
  subqual (F ++ Z ~ bind_sub Q ++ E) A B -> wf_typ E P ->
  subqual (map (subst_tb Z P) F ++ E) A B.
Proof. intros. eapply C_subqual_subst_tb; eauto. Qed.

Lemma C_subst_qb_ctx : forall F Z Q E R,
  wf_env (F ++ Z ~ bind_qua Q ++ E) -> subqual E R Q ->
  wf_env (map (subst_qb Z R) F ++ E) /\ wf_qua (map (subst_qb Z R) F ++ E) R /\
  subqual (map (subst_qb Z R) F ++ E) R Q /\ Z `notin` fv_q Q.
Proof.
  intros F Z Q E R HE HRQ.
  destruct (C_wf_qua_bound _ _ _ _ HE) as [HE' [HQ HZ]].
  assert (HRwf : wf_qua E R) by (eapply C_subqual_wf_l; eauto).
  assert (Hnew : wf_env (map (subst_qb Z R) F ++ E)).
  { eapply wf_env_subst_qb; eauto. }
  assert (Hsq : subqual (map (subst_qb Z R) F ++ E) R Q).
  { rewrite_env (nil ++ (map (subst_qb Z R) F) ++ E).
    apply subqual_weakening; [exact HRQ|]. simpl_env. auto. }
  repeat split; auto.
  - eapply C_subqual_wf_l; eauto.
  - intro Hin. apply wf_qua_fv in HQ. apply HQ in Hin. contradiction.
Qed.

Lemma C_subqual_subst_qb : forall E' A B, subqual E' A B ->
  forall F Z Q E R, E' = F ++ Z ~ bind_qua Q ++ E -> subqual E R Q ->
  subqual (map (subst_qb Z R) F ++ E) (subst_qq Z R A) (subst_qq Z R B).
Proof.
  intros E' A B H. induction H; intros F0 Z0 Q0 E0 R0 Heq HRQ; subst.
  - destruct (C_subst_qb_ctx _ _ _ _ _ H HRQ) as [? [? [? ?]]].
    simpl. apply subqual_top; auto. eapply wf_qua_subst_qb; eauto; eapply C_subqual_wf_l; eauto.
  - destruct (C_subst_qb_ctx _ _ _ _ _ H HRQ) as [? [? [? ?]]].
    simpl. apply subqual_bot; auto. eapply wf_qua_subst_qb; eauto; eapply C_subqual_wf_l; eauto.
  - destruct (C_subst_qb_ctx _ _ _ _ _ H HRQ) as [? [? [? ?]]].
    destruct (X == Z0) as [->|Hne].
    + simpl. destruct (Z0 == Z0); [|congruence]. apply subqual_refl; auto.
    + simpl. destruct (X == Z0); [congruence|].
      apply subqual_refl_qvar; auto.
      assert (Hw := wf_qua_subst_qb _ _ _ _ _ _ H0 ltac:(eapply C_subqual_wf_l; eauto)).
      simpl in Hw. destruct (X == Z0); [congruence|]. auto.
  - assert (HE := C_subqual_wf_env _ _ _ H0).
    destruct (C_subst_qb_ctx _ _ _ _ _ HE HRQ) as [Hn [HRw [HRQ' HZQ]]].
    destruct (C_wf_qua_bound _ _ _ _ HE) as [HE' [HQ HZ]].
    specialize (IHsubqual _ _ _ _ _ eq_refl HRQ).
    apply C_binds_mid in H as [H|[[? Hb]|H]].
    + destruct (X == Z0) as [->|Hne].
      * exfalso. apply binds_In in H.
        eapply fresh_mid_head; eauto using wf_env_uniq.
      * simpl. destruct (X == Z0); [congruence|].
        eapply subqual_trans_qvar; [|exact IHsubqual].
        apply binds_app_l. apply (binds_map _ _ (subst_qb Z0 R0)) in H. exact H.
    + subst. injection Hb as Hb. subst.
      simpl. destruct (Z0 == Z0); [|congruence].
      rewrite (subst_qq_fresh _ _ _ HZQ) in IHsubqual.
      eapply subqual_trans; eauto.
    + destruct (X == Z0) as [->|Hne].
      * exfalso. apply binds_In in H. contradiction.
      * simpl. destruct (X == Z0); [congruence|].
        rewrite (subst_qq_fresh Z0 R0 R (wf_env_binds_qua_fresh _ _ _ _ HE' H HZ)) in IHsubqual.
        eapply subqual_trans_qvar; [|exact IHsubqual].
        apply binds_app_r; auto.
  - simpl. apply subqual_join_inl; [eapply IHsubqual; eauto|]. eapply wf_qua_subst_qb; eauto; eapply C_subqual_wf_l; eauto.
  - simpl. apply subqual_join_inr; [|eapply IHsubqual; eauto]. eapply wf_qua_subst_qb; eauto; eapply C_subqual_wf_l; eauto.
  - simpl. apply subqual_join_elim; [eapply IHsubqual1|eapply IHsubqual2]; eauto.
  - simpl. apply subqual_meet_eliml; [eapply IHsubqual; eauto|]. eapply wf_qua_subst_qb; eauto; eapply C_subqual_wf_l; eauto.
  - simpl. apply subqual_meet_elimr; [|eapply IHsubqual; eauto]. eapply wf_qua_subst_qb; eauto; eapply C_subqual_wf_l; eauto.
  - simpl. apply subqual_meet_intro; [eapply IHsubqual1|eapply IHsubqual2]; eauto.
Qed.

Lemma subqual_subst_qb : forall F Z Q E R A B,
  subqual (F ++ Z ~ bind_qua Q ++ E) A B -> subqual E R Q ->
  subqual (map (subst_qb Z R) F ++ E) (subst_qq Z R A) (subst_qq Z R B).
Proof. intros. eapply C_subqual_subst_qb; eauto. Qed.

(** ** concrete qualifiers *)

Lemma wf_qua_concretize : forall E Q,
  wf_qua E Q ->
  (forall X R, ~ binds X (bind_qua R) E) ->
  exists s, concretize Q = Some s.
Proof.
  intros E Q H HB. induction H; simpl.
  - eauto.
  - exfalso. eapply HB; eauto.
  - destruct IHwf_qua1 as [s1 H1]; auto. rewrite H1. destruct s1; auto.
    eauto.
  - destruct IHwf_qua1 as [s1 H1]; auto. rewrite H1. destruct s1; auto.
    eauto.
  - eauto.
Qed.

Lemma concretize_subqual : forall E Q s,
  wf_env E -> wf_qua E Q -> concretize Q = Some s ->
  subqual E Q (abstractize s) /\ subqual E (abstractize s) Q.
Proof.
  intros E Q s HE H. revert s. induction H; intros s Hc; simpl in Hc.
  - inversion Hc; subst; simpl. split; apply subqual_top; auto; constructor.
  - discriminate.
  - destruct (concretize Q1) as [[|]|] eqn:H1; try discriminate.
    + destruct (IHwf_qua1 HE _ eq_refl) as [A1 B1].
      destruct (IHwf_qua2 HE _ Hc) as [A2 B2].
      simpl in A1, B1. split.
      * apply subqual_meet_elimr; auto.
      * apply subqual_meet_intro; auto.
        eapply subqual_trans; [|exact B1]. apply subqual_top; auto. apply C_wf_abstractize.
    + inversion Hc; subst. destruct (IHwf_qua1 HE _ eq_refl) as [A1 B1]. simpl in A1 |- *.
      split.
      * apply subqual_meet_eliml; auto.
      * apply subqual_bot; auto. apply wf_qua_meet; auto.
  - destruct (concretize Q1) as [[|]|] eqn:H1; try discriminate.
    + inversion Hc; subst. destruct (IHwf_qua1 HE _ eq_refl) as [A1 B1]. simpl in A1, B1 |- *.
      split.
      * apply subqual_top; auto. apply wf_qua_join; auto.
      * apply subqual_join_inl; auto.
    + destruct (IHwf_qua1 HE _ eq_refl) as [A1 B1].
      destruct (IHwf_qua2 HE _ Hc) as [A2 B2]. simpl in A1, B1. split.
      * apply subqual_join_elim; auto.
        eapply subqual_trans; [exact A1|]. apply subqual_bot; auto. apply C_wf_abstractize.
      * apply subqual_join_inr; auto.
  - inversion Hc; subst; simpl. split; apply subqual_bot; auto; constructor.
Qed.

Lemma subqual_abstractize_intro : forall E a b,
  wf_env E -> a ≤ b -> subqual E (abstractize a) (abstractize b).
Proof.
  intros E a b HE H. destruct H.
  - apply subqual_refl; auto. apply C_wf_abstractize.
  - simpl. apply subqual_bot; auto. constructor.
Qed.

Lemma subqual_abstractize_inv : forall E a b,
  subqual E (abstractize a) (abstractize b) -> a ≤ b.
Proof.
  intros E a b H. destruct a, b; simpl in H; try constructor; inversion H.
Qed.

(* ===== real/D ===== *)
Require Import Fsub.FqMeta.LibLNgen.
From Stdlib Require Import Lia.

(** * Section D: subtyping *)

Scheme D_sub_ind' := Induction for sub Sort Prop
with D_subqtype_ind' := Induction for subqtype Sort Prop.
Combined Scheme D_sub_mutind from D_sub_ind', D_subqtype_ind'.
Scheme D_wf_typ_ind' := Induction for wf_typ Sort Prop
with D_wf_qtyp_ind' := Induction for wf_qtyp Sort Prop.
Combined Scheme D_wf_mutind from D_wf_typ_ind', D_wf_qtyp_ind'.

Lemma D_sub_regular_aux :
  (forall E S T, sub E S T -> wf_env E /\ wf_typ E S /\ wf_typ E T) /\
  (forall E S T, subqtype E S T -> wf_env E /\ wf_qtyp E S /\ wf_qtyp E T).
Proof.
  apply D_sub_mutind; intros.
  - repeat split; auto using wf_typ_top.
  - repeat split; auto.
  - destruct H as [? [? ?]]. repeat split; auto.
    eapply wf_typ_var; eauto.
  - destruct H as [? [? ?]]. destruct H0 as [_ [? ?]].
    repeat split; auto using wf_typ_arrow.
  - destruct H as [? [? ?]].
    repeat split; auto.
    + apply wf_typ_all with L; auto.
      intros X HX. destruct (H0 X HX) as [_ [W _]].
      exact (wf_qtyp_narrow_sub nil X T1 S1 E _ W).
    + apply wf_typ_all with L; auto.
      intros X HX. destruct (H0 X HX) as [_ [_ W]]. exact W.
  - destruct (subqual_regular _ _ _ s) as [? [? ?]].
    repeat split; auto.
    + apply wf_typ_qall with L; auto.
      intros X HX. destruct (H X HX) as [_ [W _]].
      exact (wf_qtyp_narrow_qua nil X T1 S1 E _ W).
    + apply wf_typ_qall with L; auto.
      intros X HX. destruct (H X HX) as [_ [_ W]]. exact W.
  - destruct H as [? [? ?]]. destruct H0 as [_ [? ?]].
    repeat split; auto using wf_typ_sum.
  - destruct H as [? [? ?]]. destruct H0 as [_ [? ?]].
    repeat split; auto using wf_typ_pair.
  - destruct (subqual_regular _ _ _ s) as [? [? ?]].
    destruct H as [_ [? ?]].
    repeat split; auto using wf_qtyp_qtyp.
Qed.

Lemma sub_regular : forall E S T,
  sub E S T -> wf_env E /\ wf_typ E S /\ wf_typ E T.
Proof. exact (proj1 D_sub_regular_aux). Qed.

Lemma subqtype_regular : forall E S T,
  subqtype E S T -> wf_env E /\ wf_qtyp E S /\ wf_qtyp E T.
Proof. exact (proj2 D_sub_regular_aux). Qed.

Lemma D_wf_env_sub_cons : forall E X T,
  wf_env (X ~ bind_sub T ++ E) -> wf_env E /\ wf_typ E T /\ X `notin` dom E.
Proof. intros. inversion H; subst; auto. Qed.

Lemma D_sub_weakening_aux :
  (forall E S T, sub E S T -> forall F E0 G, E = F ++ E0 -> wf_env (F ++ G ++ E0) ->
     sub (F ++ G ++ E0) S T) /\
  (forall E S T, subqtype E S T -> forall F E0 G, E = F ++ E0 -> wf_env (F ++ G ++ E0) ->
     subqtype (F ++ G ++ E0) S T).
Proof.
  apply D_sub_mutind; intros; subst.
  - apply sub_top; auto. apply wf_typ_weakening; auto.
  - apply sub_refl_tvar; auto. apply wf_typ_weakening; auto.
  - eapply sub_trans_tvar; [|eapply H; eauto]. apply binds_weaken; auto.
  - apply sub_arrow; eauto.
  - apply sub_all with (L := L `union` dom (F ++ G ++ E0)); [eauto|].
    intros X HX.
    assert (Hw: wf_typ (F ++ G ++ E0) T1).
    { apply wf_typ_weakening. apply (proj1 (proj2 (sub_regular _ _ _ s))). }
    assert (Hx : X `notin` dom (F ++ G ++ E0)) by fsetdec.
    assert (HH := H0 X ltac:(fsetdec) (X ~ bind_sub T1 ++ F) E0 G ltac:(simpl_env; reflexivity)
                   ltac:(simpl_env; apply wf_env_sub; auto)).
    simpl_env in HH. exact HH.
  - apply sub_qall with (L := L `union` dom (F ++ G ++ E0)); [apply subqual_weakening; auto|].
    intros X HX.
    assert (Hw: wf_qua (F ++ G ++ E0) T1).
    { apply wf_qua_weakening. apply (proj1 (proj2 (subqual_regular _ _ _ s))). }
    assert (Hx : X `notin` dom (F ++ G ++ E0)) by fsetdec.
    assert (HH := H X ltac:(fsetdec) (X ~ bind_qua T1 ++ F) E0 G ltac:(simpl_env; reflexivity)
                   ltac:(simpl_env; apply wf_env_qua; auto)).
    simpl_env in HH. exact HH.
  - apply sub_sum; eauto.
  - apply sub_pair; eauto.
  - apply sub_qtyp_qtyp; eauto. apply subqual_weakening; auto.
Qed.

Lemma sub_weakening : forall E F G S T,
  sub (F ++ E) S T -> wf_env (F ++ G ++ E) -> sub (F ++ G ++ E) S T.
Proof. intros. eapply (proj1 D_sub_weakening_aux); eauto. Qed.

Lemma subqtype_weakening : forall E F G S T,
  subqtype (F ++ E) S T -> wf_env (F ++ G ++ E) -> subqtype (F ++ G ++ E) S T.
Proof. intros. eapply (proj2 D_sub_weakening_aux); eauto. Qed.

Lemma D_sub_strengthen_typ_aux :
  (forall E S T, sub E S T -> forall F x V E0, E = F ++ x ~ bind_typ V ++ E0 -> sub (F ++ E0) S T) /\
  (forall E S T, subqtype E S T -> forall F x V E0, E = F ++ x ~ bind_typ V ++ E0 -> subqtype (F ++ E0) S T).
Proof.
  apply D_sub_mutind; intros; subst.
  - apply sub_top; [eapply wf_env_strengthen_typ|eapply wf_typ_strengthen_typ]; eauto.
  - apply sub_refl_tvar; [eapply wf_env_strengthen_typ|eapply wf_typ_strengthen_typ]; eauto.
  - eapply sub_trans_tvar; [|eapply H; eauto].
    apply binds_app_iff in b. destruct b as [b|b].
    + apply binds_app_iff; auto.
    + apply binds_cons_iff in b. destruct b as [[? ?]|b]; [discriminate|].
      apply binds_app_iff; auto.
  - apply sub_arrow; eauto.
  - apply sub_all with L; [eauto|].
    intros X HX.
    assert (HH := H0 X HX (X ~ bind_sub T1 ++ F) x V E0 ltac:(simpl_env; reflexivity)).
    simpl_env in HH. exact HH.
  - apply sub_qall with L; [eapply subqual_strengthen_typ; eauto|].
    intros X HX.
    assert (HH := H X HX (X ~ bind_qua T1 ++ F) x V E0 ltac:(simpl_env; reflexivity)).
    simpl_env in HH. exact HH.
  - apply sub_sum; eauto.
  - apply sub_pair; eauto.
  - apply sub_qtyp_qtyp; eauto. eapply subqual_strengthen_typ; eauto.
Qed.

Lemma sub_strengthen_typ : forall F x V E S T,
  sub (F ++ x ~ bind_typ V ++ E) S T -> sub (F ++ E) S T.
Proof. intros. eapply (proj1 D_sub_strengthen_typ_aux); eauto. Qed.

Lemma subqtype_strengthen_typ : forall F x V E S T,
  subqtype (F ++ x ~ bind_typ V ++ E) S T -> subqtype (F ++ E) S T.
Proof. intros. eapply (proj2 D_sub_strengthen_typ_aux); eauto. Qed.

Lemma D_sub_refl_aux :
  (forall E T, wf_typ E T -> wf_env E -> sub E T T) /\
  (forall E T, wf_qtyp E T -> wf_env E -> subqtype E T T).
Proof.
  apply D_wf_mutind; intros.
  - apply sub_top; auto using wf_typ_top.
  - apply sub_refl_tvar; auto. eapply wf_typ_var; eauto.
  - apply sub_arrow; auto.
  - apply sub_all with (L := L `union` dom E); auto.
    intros X HX.
    apply H0; [fsetdec|]. apply wf_env_sub; auto; try fsetdec.
  - apply sub_qall with (L := L `union` dom E); [apply subqual_refl; auto|].
    intros X HX.
    apply H; [fsetdec|]. apply wf_env_qua; auto; try fsetdec.
  - apply sub_sum; auto.
  - apply sub_pair; auto.
  - apply sub_qtyp_qtyp; auto. apply subqual_refl; auto.
Qed.

Lemma sub_refl : forall E T, wf_env E -> wf_typ E T -> sub E T T.
Proof. intros. apply (proj1 D_sub_refl_aux); auto. Qed.

Lemma subqtype_refl : forall E T, wf_env E -> wf_qtyp E T -> subqtype E T T.
Proof. intros. apply (proj2 D_sub_refl_aux); auto. Qed.

(** ** sizes *)

Fixpoint D_typ_size (T : typ) : nat :=
  match T with
  | typ_top => 1
  | typ_bvar _ => 1
  | typ_fvar _ => 1
  | typ_arrow T1 T2 => S (D_qtyp_size T1 + D_qtyp_size T2)
  | typ_all T1 T2 => S (D_typ_size T1 + D_qtyp_size T2)
  | typ_qall _ T1 => S (D_qtyp_size T1)
  | typ_sum T1 T2 => S (D_qtyp_size T1 + D_qtyp_size T2)
  | typ_pair T1 T2 => S (D_qtyp_size T1 + D_qtyp_size T2)
  | typ_ref T1 => S (D_qtyp_size T1)
  end
with D_qtyp_size (T : qtyp) : nat :=
  match T with
  | qtyp_qtyp _ T1 => D_typ_size T1
  end.

Scheme D_typ_ind' := Induction for typ Sort Prop
with D_qtyp_ind' := Induction for qtyp Sort Prop.
Combined Scheme D_typ_mutind from D_typ_ind', D_qtyp_ind'.

Lemma D_typ_size_pos_aux :
  (forall T, 1 <= D_typ_size T) /\ (forall T, 1 <= D_qtyp_size T).
Proof.
  apply D_typ_mutind; intros; simpl; try lia.
Qed.

Lemma D_typ_size_pos : forall T, 1 <= D_typ_size T.
Proof. exact (proj1 D_typ_size_pos_aux). Qed.

Lemma D_size_open_tt_aux :
  (forall T K X, D_typ_size (open_tt_rec K (typ_fvar X) T) = D_typ_size T) /\
  (forall T K X, D_qtyp_size (open_tqt_rec K (typ_fvar X) T) = D_qtyp_size T).
Proof.
  apply D_typ_mutind; intros; simpl;
    try (destruct (K == n); simpl; reflexivity);
    repeat match goal with H : forall K X, _ = _ |- _ => rewrite H end; auto.
Qed.

Lemma D_size_open_tqt : forall T X, D_qtyp_size (open_tqt T (typ_fvar X)) = D_qtyp_size T.
Proof. intros. exact (proj2 D_size_open_tt_aux T 0 X). Qed.

Lemma D_size_open_qt_aux :
  (forall T K R, D_typ_size (open_qt_rec K R T) = D_typ_size T) /\
  (forall T K R, D_qtyp_size (open_qqt_rec K R T) = D_qtyp_size T).
Proof.
  apply D_typ_mutind; intros; simpl;
    repeat match goal with H : forall K R, _ = _ |- _ => rewrite H end; auto.
Qed.

Lemma D_size_open_qqt : forall T R, D_qtyp_size (open_qqt T R) = D_qtyp_size T.
Proof. intros. exact (proj2 D_size_open_qt_aux T 0 R). Qed.

(** ** binds helper *)

Lemma D_binds_mid : forall x (a : binding) F y b G,
  binds x a (F ++ y ~ b ++ G) -> (x = y /\ a = b) \/ binds x a (F ++ G).
Proof.
  intros. apply binds_app_iff in H. destruct H as [H|H].
  - right. apply binds_app_iff; auto.
  - apply binds_cons_iff in H. destruct H as [[? ?]|H]; [left; auto|].
    right. apply binds_app_iff; auto.
Qed.

Lemma D_wf_env_tail : forall F G, wf_env (F ++ G) -> wf_env G.
Proof.
  induction F; simpl; intros; auto.
  destruct a as [x b]. inversion H; subst; apply IHF; auto.
Qed.

(** ** transitivity, narrowing *)

Definition D_trans_on (Q : typ) : Prop :=
  forall E S T, sub E S Q -> sub E Q T -> sub E S T.

Definition D_transqt_on (Q : qtyp) : Prop :=
  forall E S T, subqtype E S Q -> subqtype E Q T -> subqtype E S T.

Lemma D_transqt_from_trans : forall q T, D_trans_on T -> D_transqt_on (qtyp_qtyp q T).
Proof.
  intros q T Ht E S U H1 H2.
  inversion H1; subst. inversion H2; subst.
  apply sub_qtyp_qtyp.
  - eapply subqual_trans; eauto.
  - eapply Ht; eauto.
Qed.

Lemma D_trans_qt_of : forall n,
  (forall Q, D_typ_size Q <= n -> D_trans_on Q) ->
  forall q, D_qtyp_size q <= n -> D_transqt_on q.
Proof.
  intros n IH [q T] H. apply D_transqt_from_trans. apply IH. simpl in H. auto.
Qed.

Lemma D_narrow_sub_aux : forall Q, D_trans_on Q ->
  (forall E S T, sub E S T -> forall F Z E0 P, E = F ++ Z ~ bind_sub Q ++ E0 ->
     sub E0 P Q -> sub (F ++ Z ~ bind_sub P ++ E0) S T) /\
  (forall E S T, subqtype E S T -> forall F Z E0 P, E = F ++ Z ~ bind_sub Q ++ E0 ->
     sub E0 P Q -> subqtype (F ++ Z ~ bind_sub P ++ E0) S T).
Proof.
  intros Q Htr. apply D_sub_mutind.
  - intros E S w w0 F Z E0 P Heq HP. subst.
    destruct (sub_regular _ _ _ HP) as [_ [HP' _]].
    apply sub_top; [eapply wf_env_narrow_sub; eauto|eapply wf_typ_narrow_sub; eauto].
  - intros E X w w0 F Z E0 P Heq HP. subst.
    destruct (sub_regular _ _ _ HP) as [_ [HP' _]].
    apply sub_refl_tvar; [eapply wf_env_narrow_sub; eauto|eapply wf_typ_narrow_sub; eauto].
  - intros U E T X b s IH F Z E0 P Heq HP. subst.
    destruct (sub_regular _ _ _ s) as [Hw [HU _]].
    destruct (sub_regular _ _ _ HP) as [_ [HP' _]].
    assert (Hu : uniq (F ++ Z ~ bind_sub Q ++ E0)) by (apply wf_env_uniq; auto).
    assert (Hw' : wf_env (F ++ Z ~ bind_sub P ++ E0)) by (eapply wf_env_narrow_sub; eauto).
    destruct (D_binds_mid _ _ _ _ _ _ b) as [[? Hb]|Hb].
    + subst X. injection Hb as HUQ. subst U.
      assert (HPQ : sub (F ++ Z ~ bind_sub P ++ E0) P Q).
      { assert (HH := sub_weakening E0 nil (F ++ Z ~ bind_sub P) P Q HP).
        simpl_env in HH. apply HH. simpl_env. auto. }
      assert (HT := IH F Z E0 P eq_refl HP).
      assert (HT2 := Htr _ _ _ HPQ HT).
      eapply sub_trans_tvar; [|exact HT2].
      apply binds_app_iff. right. apply binds_cons_iff. left. auto.
    + eapply sub_trans_tvar; [|eapply IH; eauto].
      apply binds_weaken. auto.
  - intros E S1 S2 T1 T2 s IH s0 IH0 F Z E0 P Heq HP. subst.
    apply sub_arrow; eauto.
  - intros L E S1 S2 T1 T2 s IH s0 IH0 F Z E0 P Heq HP. subst.
    apply sub_all with L; [eauto|].
    intros X HX.
    assert (HH := IH0 X HX (X ~ bind_sub T1 ++ F) Z E0 P ltac:(simpl_env; reflexivity) HP).
    simpl_env in HH. exact HH.
  - intros L E S1 S2 T1 T2 s s0 IH0 F Z E0 P Heq HP. subst.
    destruct (sub_regular _ _ _ HP) as [_ [HP' _]].
    apply sub_qall with L; [eapply subqual_narrowing_sub; eauto|].
    intros X HX.
    assert (HH := IH0 X HX (X ~ bind_qua T1 ++ F) Z E0 P ltac:(simpl_env; reflexivity) HP).
    simpl_env in HH. exact HH.
  - intros E S1 S2 T1 T2 s IH s0 IH0 F Z E0 P Heq HP. subst.
    apply sub_sum; eauto.
  - intros E S1 S2 T1 T2 s IH s0 IH0 F Z E0 P Heq HP. subst.
    apply sub_pair; eauto.
  - intros E Q1 T1 Q2 T2 s s0 IH F Z E0 P Heq HP. subst.
    destruct (sub_regular _ _ _ HP) as [_ [HP' _]].
    apply sub_qtyp_qtyp; eauto. eapply subqual_narrowing_sub; eauto.
Qed.

Lemma D_narrow_qua_aux :
  (forall E S T, sub E S T -> forall F Z E0 Q P, E = F ++ Z ~ bind_qua Q ++ E0 ->
     subqual E0 P Q -> sub (F ++ Z ~ bind_qua P ++ E0) S T) /\
  (forall E S T, subqtype E S T -> forall F Z E0 Q P, E = F ++ Z ~ bind_qua Q ++ E0 ->
     subqual E0 P Q -> subqtype (F ++ Z ~ bind_qua P ++ E0) S T).
Proof.
  apply D_sub_mutind.
  - intros E S w w0 F Z E0 Q P Heq HP. subst.
    destruct (subqual_regular _ _ _ HP) as [_ [HP' _]].
    apply sub_top; [eapply wf_env_narrow_qua; eauto|eapply wf_typ_narrow_qua; eauto].
  - intros E X w w0 F Z E0 Q P Heq HP. subst.
    destruct (subqual_regular _ _ _ HP) as [_ [HP' _]].
    apply sub_refl_tvar; [eapply wf_env_narrow_qua; eauto|eapply wf_typ_narrow_qua; eauto].
  - intros U E T X b s IH F Z E0 Q P Heq HP. subst.
    eapply sub_trans_tvar; [|eapply IH; eauto].
    destruct (D_binds_mid _ _ _ _ _ _ b) as [[? Hb]|Hb]; [discriminate|].
    apply binds_weaken. auto.
  - intros E S1 S2 T1 T2 s IH s0 IH0 F Z E0 Q P Heq HP. subst.
    apply sub_arrow; eauto.
  - intros L E S1 S2 T1 T2 s IH s0 IH0 F Z E0 Q P Heq HP. subst.
    apply sub_all with L; [eauto|].
    intros X HX.
    assert (HH := IH0 X HX (X ~ bind_sub T1 ++ F) Z E0 Q P ltac:(simpl_env; reflexivity) HP).
    simpl_env in HH. exact HH.
  - intros L E S1 S2 T1 T2 s s0 IH0 F Z E0 Q P Heq HP. subst.
    apply sub_qall with L; [eapply subqual_narrowing_qua; eauto|].
    intros X HX.
    assert (HH := IH0 X HX (X ~ bind_qua T1 ++ F) Z E0 Q P ltac:(simpl_env; reflexivity) HP).
    simpl_env in HH. exact HH.
  - intros E S1 S2 T1 T2 s IH s0 IH0 F Z E0 Q P Heq HP. subst.
    apply sub_sum; eauto.
  - intros E S1 S2 T1 T2 s IH s0 IH0 F Z E0 Q P Heq HP. subst.
    apply sub_pair; eauto.
  - intros E Q1 T1 Q2 T2 s s0 IH F Z E0 Q P Heq HP. subst.
    apply sub_qtyp_qtyp; eauto. eapply subqual_narrowing_qua; eauto.
Qed.

(** inversion lemmas *)

Lemma D_top_of : forall E S Q, sub E S Q -> sub E S typ_top.
Proof.
  intros. destruct (sub_regular _ _ _ H) as [? [? ?]]. apply sub_top; auto.
Qed.

Lemma D_inv_arrow : forall E S1 S2 T, sub E (typ_arrow S1 S2) T ->
  T = typ_top \/ exists T1 T2, T = typ_arrow T1 T2 /\ subqtype E T1 S1 /\ subqtype E S2 T2.
Proof. intros. inversion H; subst; eauto 6. Qed.

Lemma D_inv_sum : forall E S1 S2 T, sub E (typ_sum S1 S2) T ->
  T = typ_top \/ exists T1 T2, T = typ_sum T1 T2 /\ subqtype E S1 T1 /\ subqtype E S2 T2.
Proof. intros. inversion H; subst; eauto 6. Qed.

Lemma D_inv_pair : forall E S1 S2 T, sub E (typ_pair S1 S2) T ->
  T = typ_top \/ exists T1 T2, T = typ_pair T1 T2 /\ subqtype E S1 T1 /\ subqtype E S2 T2.
Proof. intros. inversion H; subst; eauto 6. Qed.

Lemma D_inv_all : forall E S1 S2 T, sub E (typ_all S1 S2) T ->
  T = typ_top \/ exists L T1 T2, T = typ_all T1 T2 /\ sub E T1 S1 /\
    forall X : atom, X `notin` L ->
      subqtype (X ~ bind_sub T1 ++ E) (open_tqt S2 X) (open_tqt T2 X).
Proof. intros. inversion H; subst; eauto 8. Qed.

Lemma D_inv_qall : forall E S1 S2 T, sub E (typ_qall S1 S2) T ->
  T = typ_top \/ exists L T1 T2, T = typ_qall T1 T2 /\ subqual E T1 S1 /\
    forall X : atom, X `notin` L ->
      subqtype (X ~ bind_qua T1 ++ E) (open_qqt S2 X) (open_qqt T2 X).
Proof. intros. inversion H; subst; eauto 8. Qed.

Lemma D_inv_top : forall E T, sub E typ_top T -> T = typ_top.
Proof. intros. inversion H; subst; auto. Qed.

Lemma D_trans_step : forall n,
  (forall Q, D_typ_size Q <= n -> D_trans_on Q) ->
  (forall E A Q, sub E A Q -> forall T, sub E Q T -> D_typ_size Q <= S n -> sub E A T) /\
  (forall E A B, subqtype E A B -> True).
Proof.
  intros n IHn. apply D_sub_mutind; try (intros; exact I).
  - intros E A w w0 T H HS.
    rewrite (D_inv_top _ _ H). apply sub_top; auto.
  - intros E X w w0 T H HS. exact H.
  - intros U E T X b s IH T0 H HS.
    eapply sub_trans_tvar; [exact b|]. apply IH; auto.
  - intros E S1 S2 T1 T2 s _ s0 _ T H HS.
    destruct (D_inv_arrow _ _ _ _ H) as [->|[U1 [U2 [-> [Ha Hb]]]]].
    + exact (D_top_of _ _ _ (sub_arrow E S1 S2 T1 T2 s s0)).
    + simpl in HS. apply sub_arrow.
      * eapply (D_trans_qt_of n IHn T1 ltac:(lia)); eassumption.
      * eapply (D_trans_qt_of n IHn T2 ltac:(lia)); eassumption.
  - intros L E S1 S2 T1 T2 s _ s0 _ T H HS.
    destruct (D_inv_all _ _ _ _ H) as [->|[L' [U1 [U2 [-> [Ha Hb]]]]]].
    + exact (D_top_of _ _ _ (sub_all L E S1 S2 T1 T2 s s0)).
    + simpl in HS.
      assert (Htr1 : D_trans_on T1) by (apply IHn; lia).
      apply sub_all with (L := L `union` L').
      * eapply Htr1; eassumption.
      * intros X HX.
        assert (HB := s0 X ltac:(fsetdec)).
        assert (HN := proj2 (D_narrow_sub_aux T1 Htr1) _ _ _ HB nil X E U1 eq_refl Ha).
        eapply (D_trans_qt_of n IHn (open_tqt T2 X)).
        { rewrite D_size_open_tqt. lia. }
        { exact HN. }
        { apply Hb. fsetdec. }
  - intros L E S1 S2 T1 T2 s s0 _ T H HS.
    destruct (D_inv_qall _ _ _ _ H) as [->|[L' [U1 [U2 [-> [Ha Hb]]]]]].
    + exact (D_top_of _ _ _ (sub_qall L E S1 S2 T1 T2 s s0)).
    + simpl in HS.
      apply sub_qall with (L := L `union` L').
      * eapply subqual_trans; eassumption.
      * intros X HX.
        assert (HB := s0 X ltac:(fsetdec)).
        assert (HN := proj2 D_narrow_qua_aux _ _ _ HB nil X E T1 U1 eq_refl Ha).
        eapply (D_trans_qt_of n IHn (open_qqt T2 X)).
        { rewrite D_size_open_qqt. lia. }
        { exact HN. }
        { apply Hb. fsetdec. }
  - intros E S1 S2 T1 T2 s _ s0 _ T H HS.
    destruct (D_inv_sum _ _ _ _ H) as [->|[U1 [U2 [-> [Ha Hb]]]]].
    + exact (D_top_of _ _ _ (sub_sum E S1 S2 T1 T2 s s0)).
    + simpl in HS. apply sub_sum.
      * eapply (D_trans_qt_of n IHn T1 ltac:(lia)); eassumption.
      * eapply (D_trans_qt_of n IHn T2 ltac:(lia)); eassumption.
  - intros E S1 S2 T1 T2 s _ s0 _ T H HS.
    destruct (D_inv_pair _ _ _ _ H) as [->|[U1 [U2 [-> [Ha Hb]]]]].
    + exact (D_top_of _ _ _ (sub_pair E S1 S2 T1 T2 s s0)).
    + simpl in HS. apply sub_pair.
      * eapply (D_trans_qt_of n IHn T1 ltac:(lia)); eassumption.
      * eapply (D_trans_qt_of n IHn T2 ltac:(lia)); eassumption.
Qed.

Lemma D_trans_all : forall Q, D_trans_on Q.
Proof.
  assert (Hn : forall n Q, D_typ_size Q <= n -> D_trans_on Q).
  { induction n; intros Q HQ.
    - pose proof (D_typ_size_pos Q). lia.
    - intros E A T H1 H2. exact (proj1 (D_trans_step n IHn) E A Q H1 T H2 HQ). }
  intros Q. apply (Hn (D_typ_size Q)). lia.
Qed.

Lemma sub_narrowing_sub : forall F Z Q P E S T,
  sub (F ++ Z ~ bind_sub Q ++ E) S T -> sub E P Q ->
  sub (F ++ Z ~ bind_sub P ++ E) S T.
Proof. intros. eapply (proj1 (D_narrow_sub_aux Q (D_trans_all Q))); eauto. Qed.

Lemma subqtype_narrowing_sub : forall F Z Q P E S T,
  subqtype (F ++ Z ~ bind_sub Q ++ E) S T -> sub E P Q ->
  subqtype (F ++ Z ~ bind_sub P ++ E) S T.
Proof. intros. eapply (proj2 (D_narrow_sub_aux Q (D_trans_all Q))); eauto. Qed.
Lemma sub_narrowing_qua : forall F Z Q P E S T,
  sub (F ++ Z ~ bind_qua Q ++ E) S T -> subqual E P Q ->
  sub (F ++ Z ~ bind_qua P ++ E) S T.
Proof. intros. eapply (proj1 D_narrow_qua_aux); eauto. Qed.

Lemma subqtype_narrowing_qua : forall F Z Q P E S T,
  subqtype (F ++ Z ~ bind_qua Q ++ E) S T -> subqual E P Q ->
  subqtype (F ++ Z ~ bind_qua P ++ E) S T.
Proof. intros. eapply (proj2 D_narrow_qua_aux); eauto. Qed.

Lemma sub_trans : forall E S Q T, sub E S Q -> sub E Q T -> sub E S T.
Proof. intros. eapply D_trans_all; eauto. Qed.

Lemma subqtype_trans : forall E S Q T,
  subqtype E S Q -> subqtype E Q T -> subqtype E S T.
Proof.
  intros E S [q Q] T. intros. eapply D_transqt_from_trans; eauto using D_trans_all.
Qed.

Lemma D_wf_env_mid_sub : forall F Z Q E,
  wf_env (F ++ Z ~ bind_sub Q ++ E) -> wf_env E /\ Z `notin` dom E /\ Z `notin` fv_t Q.
Proof.
  intros F Z Q E H.
  apply D_wf_env_tail in H. inversion H; subst.
  repeat split; auto.
  assert (Hf := wf_typ_fv _ _ H4). fsetdec.
Qed.

Lemma D_wf_env_mid_qua : forall F Z Q E,
  wf_env (F ++ Z ~ bind_qua Q ++ E) -> wf_env E /\ Z `notin` dom E.
Proof.
  intros F Z Q E H.
  apply D_wf_env_tail in H. inversion H; subst.
  repeat split; auto.
Qed.

Lemma D_subst_tt_aux : forall Q E0 P, sub E0 P Q ->
  (forall E A B, sub E A B -> forall F Z, E = F ++ Z ~ bind_sub Q ++ E0 ->
     sub (map (subst_tb Z P) F ++ E0) (subst_tt Z P A) (subst_tt Z P B)) /\
  (forall E A B, subqtype E A B -> forall F Z, E = F ++ Z ~ bind_sub Q ++ E0 ->
     subqtype (map (subst_tb Z P) F ++ E0) (subst_tqt Z P A) (subst_tqt Z P B)).
Proof.
  intros Q E0 P HP.
  destruct (sub_regular _ _ _ HP) as [HE0 [HPwf _]].
  assert (Htp : type P) by (eapply wf_typ_type; eauto).
  apply D_sub_mutind.
  - intros E A w w0 F Z Heq. subst.
    simpl subst_tt at 2. apply sub_top.
    + eapply wf_env_subst_tb; eauto.
    + eapply wf_typ_subst_tb; eauto.
  - intros E X w w0 F Z Heq. subst.
    apply sub_refl.
    + eapply wf_env_subst_tb; eauto.
    + eapply wf_typ_subst_tb; eauto.
  - intros U E T X b s IH F Z Heq. subst.
    destruct (sub_regular _ _ _ s) as [Hw [HU _]].
    destruct (D_wf_env_mid_sub _ _ _ _ Hw) as [HE0' [HZ HZQ]].
    assert (Hwm : wf_env (map (subst_tb Z P) F ++ E0)) by (eapply wf_env_subst_tb; eauto).
    destruct (X == Z) as [e|n].
    + subst X.
      assert (Hu : uniq (F ++ Z ~ bind_sub Q ++ E0)) by (apply wf_env_uniq; auto).
      assert (HUQ := binds_mid_eq _ _ _ _ _ _ b Hu). injection HUQ as HUQ. subst U.
      assert (HW : sub (map (subst_tb Z P) F ++ E0) P Q).
      { assert (HH := sub_weakening E0 nil (map (subst_tb Z P) F) P Q HP).
        simpl in HH. apply HH. auto. }
      assert (IH' := IH F Z eq_refl).
      rewrite (subst_tt_fresh _ _ _ HZQ) in IH'.
      simpl subst_tt at 1. destruct (Z == Z); [|congruence].
      eapply sub_trans; eauto.
    + assert (Hb : binds X (bind_sub U) (F ++ E0)).
      { eapply binds_remove_mid; eauto. }
      assert (IH' := IH F Z eq_refl).
      simpl subst_tt at 1. destruct (X == Z); [contradiction|].
      eapply sub_trans_tvar; [|exact IH'].
      apply binds_app_iff in Hb. apply binds_app_iff. destruct Hb as [Hb|Hb].
      * left. apply (binds_map_2 _ _ (subst_tb Z P)) in Hb. exact Hb.
      * right.
        assert (HF := wf_env_binds_sub_fresh E0 X U Z HE0' Hb HZ).
        rewrite (subst_tt_fresh _ _ _ HF). auto.
  - intros E S1 S2 T1 T2 s IH s0 IH0 F Z Heq. subst.
    simpl. apply sub_arrow; eauto.
  - intros L E S1 S2 T1 T2 s IH s0 IH0 F Z Heq. subst.
    simpl. apply sub_all with (L := L `union` {{Z}}); [eauto|].
    intros X HX.
    assert (Hxz : X <> Z) by fsetdec.
    assert (HH := IH0 X ltac:(fsetdec) (X ~ bind_sub T1 ++ F) Z eq_refl).
    assert (Hs : subst_tt Z P (typ_fvar X) = typ_fvar X).
    { simpl. destruct (X == Z); [contradiction|reflexivity]. }
    rewrite !subst_tqt_open_tqt, !Hs in HH by assumption.
    exact HH.
  - intros L E S1 S2 T1 T2 s s0 IH0 F Z Heq. subst.
    simpl. apply sub_qall with (L := L `union` {{Z}});
      [eapply subqual_subst_tb; eauto|].
    intros X HX.
    assert (HH := IH0 X ltac:(fsetdec) (X ~ bind_qua T1 ++ F) Z eq_refl).
    rewrite !subst_tqt_open_qqt in HH by assumption.
    exact HH.
  - intros E S1 S2 T1 T2 s IH s0 IH0 F Z Heq. subst.
    simpl. apply sub_sum; eauto.
  - intros E S1 S2 T1 T2 s IH s0 IH0 F Z Heq. subst.
    simpl. apply sub_pair; eauto.
  - intros E Q1 T1 Q2 T2 s s0 IH F Z Heq. subst.
    simpl. apply sub_qtyp_qtyp; [|eauto].
    eapply subqual_subst_tb; eauto.
Qed.

Lemma D_subst_qt_aux : forall Q E0 R, subqual E0 R Q ->
  (forall E A B, sub E A B -> forall F Z, E = F ++ Z ~ bind_qua Q ++ E0 ->
     sub (map (subst_qb Z R) F ++ E0) (subst_qt Z R A) (subst_qt Z R B)) /\
  (forall E A B, subqtype E A B -> forall F Z, E = F ++ Z ~ bind_qua Q ++ E0 ->
     subqtype (map (subst_qb Z R) F ++ E0) (subst_qqt Z R A) (subst_qqt Z R B)).
Proof.
  intros Q E0 R HR.
  destruct (subqual_regular _ _ _ HR) as [HE0 [HRwf _]].
  assert (Hqr : qual R) by (eapply wf_qua_qual; eauto).
  apply D_sub_mutind.
  - intros E A w w0 F Z Heq. subst.
    simpl subst_qt at 2. apply sub_top.
    + eapply wf_env_subst_qb; eauto.
    + eapply wf_typ_subst_qb; eauto.
  - intros E X w w0 F Z Heq. subst.
    apply sub_refl.
    + eapply wf_env_subst_qb; eauto.
    + eapply wf_typ_subst_qb; eauto.
  - intros U E T X b s IH F Z Heq. subst.
    destruct (sub_regular _ _ _ s) as [Hw [HU _]].
    destruct (D_wf_env_mid_qua _ _ _ _ Hw) as [HE0' HZ].
    destruct (D_binds_mid _ _ _ _ _ _ b) as [[? Hb]|Hb]; [discriminate|].
    assert (IH' := IH F Z eq_refl).
    simpl subst_qt at 1.
    eapply sub_trans_tvar; [|exact IH'].
    apply binds_app_iff in Hb. apply binds_app_iff. destruct Hb as [Hb|Hb].
    + left. apply (binds_map_2 _ _ (subst_qb Z R)) in Hb. exact Hb.
    + right.
      assert (HF := wf_env_binds_sub_fresh E0 X U Z HE0' Hb HZ).
      rewrite (subst_qt_fresh _ _ _ HF). auto.
  - intros E S1 S2 T1 T2 s IH s0 IH0 F Z Heq. subst.
    simpl. apply sub_arrow; eauto.
  - intros L E S1 S2 T1 T2 s IH s0 IH0 F Z Heq. subst.
    simpl. apply sub_all with (L := L); [eauto|].
    intros X HX.
    assert (HH := IH0 X HX (X ~ bind_sub T1 ++ F) Z eq_refl).
    rewrite !subst_qqt_open_tqt in HH.
    exact HH.
  - intros L E S1 S2 T1 T2 s s0 IH0 F Z Heq. subst.
    simpl. apply sub_qall with (L := L `union` {{Z}});
      [eapply subqual_subst_qb; eauto|].
    intros X HX.
    assert (Hxz : X <> Z) by fsetdec.
    assert (HH := IH0 X ltac:(fsetdec) (X ~ bind_qua T1 ++ F) Z eq_refl).
    assert (Hs : subst_qq Z R (qua_fvar X) = qua_fvar X).
    { simpl. destruct (X == Z); [contradiction|reflexivity]. }
    rewrite !subst_qqt_open_qqt, !Hs in HH by assumption.
    exact HH.
  - intros E S1 S2 T1 T2 s IH s0 IH0 F Z Heq. subst.
    simpl. apply sub_sum; eauto.
  - intros E S1 S2 T1 T2 s IH s0 IH0 F Z Heq. subst.
    simpl. apply sub_pair; eauto.
  - intros E Q1 T1 Q2 T2 s s0 IH F Z Heq. subst.
    simpl. apply sub_qtyp_qtyp; [|eauto].
    eapply subqual_subst_qb; eauto.
Qed.

Lemma sub_subst_tt : forall F Z Q E P S T,
  sub (F ++ Z ~ bind_sub Q ++ E) S T -> sub E P Q ->
  sub (map (subst_tb Z P) F ++ E) (subst_tt Z P S) (subst_tt Z P T).
Proof. intros. eapply (proj1 (D_subst_tt_aux Q E P H0)); eauto. Qed.

Lemma subqtype_subst_tt : forall F Z Q E P S T,
  subqtype (F ++ Z ~ bind_sub Q ++ E) S T -> sub E P Q ->
  subqtype (map (subst_tb Z P) F ++ E) (subst_tqt Z P S) (subst_tqt Z P T).
Proof. intros. eapply (proj2 (D_subst_tt_aux Q E P H0)); eauto. Qed.

Lemma sub_subst_qt : forall F Z Q E R S T,
  sub (F ++ Z ~ bind_qua Q ++ E) S T -> subqual E R Q ->
  sub (map (subst_qb Z R) F ++ E) (subst_qt Z R S) (subst_qt Z R T).
Proof. intros. eapply (proj1 (D_subst_qt_aux Q E R H0)); eauto. Qed.

Lemma subqtype_subst_qt : forall F Z Q E R S T,
  subqtype (F ++ Z ~ bind_qua Q ++ E) S T -> subqual E R Q ->
  subqtype (map (subst_qb Z R) F ++ E) (subst_qqt Z R S) (subst_qqt Z R T).
Proof. intros. eapply (proj2 (D_subst_qt_aux Q E R H0)); eauto. Qed.

(** Opening a bounded body with a type that is below the bound. *)
Lemma subqtype_open_tqt : forall L E V S T U,
  (forall X : atom, X `notin` L ->
     subqtype (X ~ bind_sub V ++ E) (open_tqt S X) (open_tqt T X)) ->
  sub E U V ->
  subqtype E (open_tqt S U) (open_tqt T U).
Proof.
  intros L E V S T U H HU.
  pick fresh X for (L `union` fv_qt S `union` fv_qt T `union` dom E).
  assert (HX := H X ltac:(fsetdec)).
  assert (Htu : type U).
  { destruct (sub_regular _ _ _ HU) as [_ [? _]]. eapply wf_typ_type; eauto. }
  assert (HH := subqtype_subst_tt nil X V E U _ _ HX HU).
  rewrite (subst_tqt_intro X S U) by auto.
  rewrite (subst_tqt_intro X T U) by auto.
  exact HH.
Qed.

(** Opening a bounded body with a qualifier that is below the bound. *)
Lemma subqtype_open_qqt : forall L E V S T R,
  (forall X : atom, X `notin` L ->
     subqtype (X ~ bind_qua V ++ E) (open_qqt S X) (open_qqt T X)) ->
  subqual E R V ->
  subqtype E (open_qqt S R) (open_qqt T R).
Proof.
  intros L E V S T R H HR.
  pick fresh X for (L `union` fv_qt S `union` fv_qt T `union` dom E).
  assert (HX := H X ltac:(fsetdec)).
  assert (Hq : qual R).
  { destruct (subqual_regular _ _ _ HR) as [_ [? _]]. eapply wf_qua_qual; eauto. }
  assert (HH := subqtype_subst_qt nil X V E R _ _ HX HR).
  rewrite (subst_qqt_intro X S R) by auto.
  rewrite (subst_qqt_intro X T R) by auto.
  exact HH.
Qed.

(* ===== real/E1 ===== *)

(** * Section E1: typing -- regularity, weakening, substitution *)


Lemma E1_wf_env_inv_typ : forall E x V,
  wf_env (x ~ bind_typ V ++ E) -> wf_env E /\ wf_qtyp E V /\ x `notin` dom E.
Proof. intros E x V H. inversion H; subst. auto. Qed.

Lemma E1_wf_env_inv_sub : forall E x V,
  wf_env (x ~ bind_sub V ++ E) -> wf_env E /\ wf_typ E V /\ x `notin` dom E.
Proof. intros E x V H. inversion H; subst. auto. Qed.

Lemma E1_wf_env_inv_qua : forall E x V,
  wf_env (x ~ bind_qua V ++ E) -> wf_env E /\ wf_qua E V /\ x `notin` dom E.
Proof. intros E x V H. inversion H; subst. auto. Qed.

Lemma E1_wf_qua_strengthen_head : forall E x b P,
  wf_qua (x ~ b ++ E) P -> x `notin` fv_q P -> wf_qua E P.
Proof.
  intros E x b P H. remember (x ~ b ++ E) as E0 eqn:HE. revert E x b HE.
  induction H; intros E0 x b HE; simpl; intros Hn; subst; try solve [constructor; auto].
  - apply binds_cons_iff in H as [[-> _] | H].
    + simpl in Hn. exfalso. apply Hn. fsetdec.
    + econstructor; eauto.
  - constructor; [eapply IHwf_qua1 | eapply IHwf_qua2]; eauto; fsetdec.
  - constructor; [eapply IHwf_qua1 | eapply IHwf_qua2]; eauto; fsetdec.
Qed.

Lemma E1_wf_env_binds_typ : forall E x T,
  wf_env E -> binds x (bind_typ T) E -> wf_qtyp E T.
Proof.
  intros E x T H. revert x T. induction H; intros y U Hb.
  - inversion Hb.
  - apply binds_cons_iff in Hb as [[_ Hb] | Hb]; [discriminate|].
    rewrite_env (nil ++ (X ~ bind_sub T) ++ E). apply wf_qtyp_weakening. simpl. eauto.
  - apply binds_cons_iff in Hb as [[_ Hb] | Hb].
    + inversion Hb; subst.
      rewrite_env (nil ++ (x ~ bind_typ T) ++ E). apply wf_qtyp_weakening. simpl. auto.
    + rewrite_env (nil ++ (x ~ bind_typ T) ++ E). apply wf_qtyp_weakening. simpl. eauto.
  - apply binds_cons_iff in Hb as [[_ Hb] | Hb]; [discriminate|].
    rewrite_env (nil ++ (X ~ bind_qua Q) ++ E). apply wf_qtyp_weakening. simpl. eauto.
Qed.

Lemma E1_wf_qtyp_inv : forall E P T, wf_qtyp E (qtyp_qtyp P T) -> wf_qua E P /\ wf_typ E T.
Proof. intros. inversion H; auto. Qed.

Lemma E1_open_tqt_wf : forall E T1 T2 T,
  wf_qtyp E (qtyp_qtyp T1 (typ_all T T2)) -> wf_qua E T1 /\ wf_typ E T /\
  exists L, forall X : atom, X `notin` L -> wf_qtyp (X ~ bind_sub T ++ E) (open_tqt T2 X).
Proof.
  intros. inversion H; subst. inversion H4; subst. repeat split; eauto.
Qed.

Lemma E1_inv_arrow : forall E P A B, wf_qtyp E (qtyp_qtyp P (typ_arrow A B)) ->
  wf_qua E P /\ wf_qtyp E A /\ wf_qtyp E B.
Proof. intros. inversion H as [? ? ? Hq Ht]; subst. inversion Ht; subst. auto. Qed.

Lemma E1_inv_pair : forall E P A B, wf_qtyp E (qtyp_qtyp P (typ_pair A B)) ->
  wf_qua E P /\ wf_qtyp E A /\ wf_qtyp E B.
Proof. intros. inversion H as [? ? ? Hq Ht]; subst. inversion Ht; subst. auto. Qed.

Lemma E1_inv_sum : forall E P A B, wf_qtyp E (qtyp_qtyp P (typ_sum A B)) ->
  wf_qua E P /\ wf_qtyp E A /\ wf_qtyp E B.
Proof. intros. inversion H as [? ? ? Hq Ht]; subst. inversion Ht; subst. auto. Qed.

Lemma E1_inv_qall : forall E P A B, wf_qtyp E (qtyp_qtyp P (typ_qall A B)) ->
  wf_qua E P /\ wf_qua E A /\ exists L, forall X : atom, X `notin` L ->
    wf_qtyp (X ~ bind_qua A ++ E) (open_qqt B X).
Proof. intros. inversion H as [? ? ? Hq Ht]; subst. inversion Ht; subst. split; auto. split; auto. eauto. Qed.

Lemma typing_regular : forall E Q e T,
  typing E Q e T -> wf_env E /\ wf_qua E Q /\ expr e /\ wf_qtyp E T.
Proof.
  intros E Q e T H. induction H.
  - (* var *)
    refine (conj _ (conj _ (conj _ _))); eauto using expr_var, wf_qua_bot, E1_wf_env_binds_typ.
  - (* abs *)
    pick fresh x. destruct (H0 x ltac:(auto)) as (W & WQ & Ex & WT).
    apply E1_wf_env_inv_typ in W as (W & WV & _).
    refine (conj W (conj (wf_qua_bot _) (conj _ _))).
    + eapply expr_abs with (L := L); eauto using wf_qua_qual, wf_qtyp_qtype.
      intros y Hy. destruct (H0 y Hy) as (_ & _ & ?  & _). auto.
    + constructor.
      * exact (wf_qua_strengthen_typ nil _ _ _ _ WQ).
      * constructor; [auto|].
        exact (wf_qtyp_strengthen_typ nil _ _ _ _ WT).
  - (* app *)
    destruct IHtyping1 as (W & WQ & E1 & WT). destruct IHtyping2 as (_ & _ & E2 & _).
    apply E1_inv_arrow in WT as (_ & _ & ?).
    refine (conj W (conj WQ (conj (expr_app _ _ E1 E2) _))); auto.
  - (* tabs *)
    pick fresh X for (L `union` fv_q P). destruct (H0 X ltac:(auto)) as (W & WQ & Ex & WT).
    apply E1_wf_env_inv_sub in W as (W & WV & _).
    assert (WP : wf_qua E P) by (eapply E1_wf_qua_strengthen_head; eauto).
    refine (conj W (conj (wf_qua_bot _) (conj _ _))).
    + eapply expr_tabs with (L := L); eauto using wf_qua_qual, wf_typ_type.
      intros y Hy. destruct (H0 y Hy) as (_ & _ & ?  & _). auto.
    + constructor; auto.
      econstructor; eauto.
      intros y Hy. destruct (H0 y Hy) as (_ & _ & _ & ?). auto.
  - (* tapp *)
    destruct IHtyping as (W & WQ & E1 & WT).
    apply sub_regular in H0 as (_ & WT0 & WT1).
    apply E1_open_tqt_wf in WT as (_ & _ & L & HL).
    pick fresh X for (L `union` dom E `union` fv_qt T2).
    refine (conj W (conj WQ (conj (expr_tapp _ _ E1 (wf_typ_type _ _ WT0)) _))).
    replace (open_tqt T2 T) with (subst_tqt X T (open_tqt T2 X)).
    + eapply wf_qtyp_subst_tb with (F := nil) (Q := T1); [apply HL; auto | exact WT0].
    + symmetry. apply subst_tqt_intro; [fsetdec | exact (wf_typ_type _ _ WT0)].
  - (* qabs *)
    pick fresh X. destruct (H1 X ltac:(auto)) as (W & WQ & Ex & WT).
    apply E1_wf_env_inv_qua in W as (W & WV & _).
    refine (conj W (conj (wf_qua_bot _) (conj _ _))).
    + eapply expr_qabs with (L := L); eauto using wf_qua_qual.
      intros y Hy. destruct (H1 y Hy) as (_ & _ & ?  & _). auto.
    + constructor; auto.
      econstructor; eauto.
      intros y Hy. destruct (H1 y Hy) as (_ & _ & _ & ?). auto.
  - (* qapp *)
    destruct IHtyping as (W & WQ & E1 & WT).
    apply E1_inv_qall in WT as (_ & _ & L0 & HL).
    refine (conj W (conj WQ (conj (expr_qapp _ _ E1 (wf_qua_qual _ _ WQ)) _))).
    pick fresh X for (L0 `union` dom E `union` fv_qt T).
    replace (open_qqt T Q) with (subst_qqt X Q (open_qqt T X)).
    + eapply wf_qtyp_subst_qb with (F := nil) (Q := Q1); [apply HL; auto | exact WQ].
    + symmetry. apply subst_qqt_intro; [fsetdec | exact (wf_qua_qual _ _ WQ)].
  - (* sub *)
    destruct IHtyping as (W & WQ & E1 & WT).
    apply subqtype_regular in H0 as (_ & _ & ?). auto.
  - (* subqual *)
    destruct IHtyping as (W & WQ & E1 & WT).
    apply subqual_regular in H0 as (_ & _ & ?). auto.
  - (* let *)
    destruct IHtyping as (W & WQ & E1 & WT).
    pick fresh x. destruct (H1 x ltac:(auto)) as (W2 & WQ2 & Ex & WT2).
    refine (conj W (conj WQ (conj _ _))).
    + eapply expr_let with (L := L); auto.
      intros y Hy. destruct (H1 y Hy) as (_ & _ & ?  & _). auto.
    + exact (wf_qtyp_strengthen_typ nil _ _ _ _ WT2).
  - (* inl *)
    destruct IHtyping as (W & WQ & E1 & WT).
    refine (conj W (conj WQ (conj (expr_inl _ _ (wf_qua_qual _ _ H) E1) _))).
    repeat constructor; auto.
  - (* inr *)
    destruct IHtyping as (W & WQ & E1 & WT).
    refine (conj W (conj WQ (conj (expr_inr _ _ (wf_qua_qual _ _ H) E1) _))).
    repeat constructor; auto.
  - (* case *)
    destruct IHtyping as (W & WQ & E1 & WT).
    pick fresh x. destruct (H1 x ltac:(auto)) as (W2 & WQ2 & Ex & WT2).
    refine (conj W (conj WQ (conj _ _))).
    + eapply expr_case with (L := L); auto.
      * intros y Hy. destruct (H1 y Hy) as (_ & _ & ?  & _). auto.
      * intros y Hy. destruct (H3 y Hy) as (_ & _ & ?  & _). auto.
    + exact (wf_qtyp_strengthen_typ nil _ _ _ _ WT2).
  - (* pair *)
    destruct IHtyping1 as (W & WQ & E1 & WT1). destruct IHtyping2 as (_ & _ & E2 & WT2).
    refine (conj W (conj WQ (conj (expr_pair _ _ _ (wf_qua_qual _ _ H) E1 E2) _))).
    repeat constructor; auto.
  - (* first *)
    destruct IHtyping as (W & WQ & E1 & WT).
    apply E1_inv_pair in WT as (_ & ? & _).
    refine (conj W (conj WQ (conj (expr_first _ E1) _))); auto.
  - (* second *)
    destruct IHtyping as (W & WQ & E1 & WT).
    apply E1_inv_pair in WT as (_ & _ & ?).
    refine (conj W (conj WQ (conj (expr_second _ E1) _))); auto.
  - (* upqual *)
    destruct IHtyping as (W & WQ & E1 & WT).
    inversion WT; subst.
    apply subqual_regular in H0 as (_ & _ & ?).
    refine (conj W (conj WQ (conj (expr_upqual _ _ (wf_qua_qual _ _ H0) E1) _))).
    constructor; auto.
  - (* check *)
    destruct IHtyping as (W & WQ & E1 & WT).
    apply subqual_regular in H0 as (_ & _ & ?).
    refine (conj W (conj WQ (conj (expr_check _ _ (wf_qua_qual _ _ H0) E1) _))).
    auto.
Qed.

Lemma E1_wf_env_ext_typ : forall E F G x V,
  wf_env (x ~ bind_typ V ++ F ++ E) -> wf_env (F ++ G ++ E) ->
  x `notin` dom (F ++ G ++ E) -> wf_env (x ~ bind_typ V ++ F ++ G ++ E).
Proof.
  intros E F G x V H1 H2 H3. apply E1_wf_env_inv_typ in H1 as (_ & H1 & _).
  constructor; auto. apply wf_qtyp_weakening. auto.
Qed.

Lemma E1_wf_env_ext_sub : forall E F G x V,
  wf_env (x ~ bind_sub V ++ F ++ E) -> wf_env (F ++ G ++ E) ->
  x `notin` dom (F ++ G ++ E) -> wf_env (x ~ bind_sub V ++ F ++ G ++ E).
Proof.
  intros E F G x V H1 H2 H3. apply E1_wf_env_inv_sub in H1 as (_ & H1 & _).
  constructor; auto. apply wf_typ_weakening. auto.
Qed.

Lemma E1_wf_env_ext_qua : forall E F G x V,
  wf_env (x ~ bind_qua V ++ F ++ E) -> wf_env (F ++ G ++ E) ->
  x `notin` dom (F ++ G ++ E) -> wf_env (x ~ bind_qua V ++ F ++ G ++ E).
Proof.
  intros E F G x V H1 H2 H3. apply E1_wf_env_inv_qua in H1 as (_ & H1 & _).
  constructor; auto. apply wf_qua_weakening. auto.
Qed.

Lemma E1_weakening_gen : forall E0 Q e T,
  typing E0 Q e T -> forall E F G, E0 = F ++ E -> wf_env (F ++ G ++ E) ->
  typing (F ++ G ++ E) Q e T.
Proof.
  intros E0 Q e T H. induction H; intros E' F G HE WE; subst.
  - apply typing_var; [auto | apply binds_weaken; auto].
  - apply typing_abs with (L := L `union` dom (F ++ G ++ E')). intros y Hy.
    assert (Hr := proj1 (typing_regular _ _ _ _ (H y ltac:(auto)))).
    rewrite_env ((y ~ bind_typ V ++ F) ++ G ++ E').
    apply H0; auto. simpl_env.
    apply E1_wf_env_ext_typ; auto.
  - eapply typing_app; eauto.
  - apply typing_tabs with (L := L `union` dom (F ++ G ++ E')). intros y Hy.
    assert (Hr := proj1 (typing_regular _ _ _ _ (H y ltac:(auto)))).
    rewrite_env ((y ~ bind_sub V ++ F) ++ G ++ E').
    apply H0; auto. simpl_env.
    apply E1_wf_env_ext_sub; auto.
  - eapply typing_tapp; eauto using sub_weakening.
  - apply typing_qabs with (L := L `union` dom (F ++ G ++ E')).
    + apply wf_qua_weakening; auto.
    + intros y Hy.
      assert (Hr := proj1 (typing_regular _ _ _ _ (H0 y ltac:(auto)))).
      rewrite_env ((y ~ bind_qua Q ++ F) ++ G ++ E').
      apply H1; auto. simpl_env.
      apply E1_wf_env_ext_qua; auto.
  - eapply typing_qapp; eauto using subqual_weakening.
  - eapply typing_sub; eauto using subqtype_weakening.
  - eapply typing_subqual; eauto using subqual_weakening.
  - eapply typing_let with (L := L `union` dom (F ++ G ++ E')); eauto. intros y Hy.
    assert (Hr := proj1 (typing_regular _ _ _ _ (H0 y ltac:(auto)))).
    rewrite_env ((y ~ bind_typ T1 ++ F) ++ G ++ E').
    apply H1; auto. simpl_env.
    apply E1_wf_env_ext_typ; auto.
  - eapply typing_inl; eauto using wf_qua_weakening, wf_qtyp_weakening.
  - eapply typing_inr; eauto using wf_qua_weakening, wf_qtyp_weakening.
  - eapply typing_case with (L := L `union` dom (F ++ G ++ E')); eauto.
    + intros y Hy.
      assert (Hr := proj1 (typing_regular _ _ _ _ (H0 y ltac:(auto)))).
      rewrite_env ((y ~ bind_typ T1 ++ F) ++ G ++ E').
      apply H1; auto. simpl_env.
      apply E1_wf_env_ext_typ; auto.
    + intros y Hy.
      assert (Hr := proj1 (typing_regular _ _ _ _ (H2 y ltac:(auto)))).
      rewrite_env ((y ~ bind_typ T2 ++ F) ++ G ++ E').
      apply H3; auto. simpl_env.
      apply E1_wf_env_ext_typ; auto.
  - eapply typing_pair; eauto using wf_qua_weakening.
  - eapply typing_first; eauto.
  - eapply typing_second; eauto.
  - eapply typing_upqual; eauto using subqual_weakening.
  - eapply typing_check; eauto using subqual_weakening.
Qed.

Lemma typing_weakening : forall E F G Q e T,
  typing (F ++ E) Q e T -> wf_env (F ++ G ++ E) -> typing (F ++ G ++ E) Q e T.
Proof. intros. eapply E1_weakening_gen; eauto. Qed.

Lemma E1_binds_split : forall (F : env) Z (b0 : binding) E y b,
  binds y b (F ++ Z ~ b0 ++ E) -> binds y b F \/ (y = Z /\ b = b0) \/ binds y b E.
Proof.
  intros F Z b0 E y b H. apply binds_app_iff in H as [H | H]; auto.
  apply binds_cons_iff in H as [[? ?] | H]; auto.
Qed.

Lemma E1_expr_of_typing : forall E Q e T, typing E Q e T -> expr e.
Proof. intros. destruct (typing_regular _ _ _ _ H) as (_ & _ & ? & _). auto. Qed.

Lemma E1_subst_ee_gen : forall E0 Q e T, typing E0 Q e T ->
  forall F E x V u, E0 = F ++ x ~ bind_typ V ++ E -> typing E qua_bot u V ->
  typing (F ++ E) Q (subst_ee x u e) T.
Proof.
  intros E0 Q e T H. induction H; intros F E' x0 V0 u HE Hu; subst.
  - (* var *)
    assert (Hwf : wf_env (F ++ E')) by (eapply wf_env_strengthen_typ; eauto).
    assert (Hun := wf_env_uniq _ H).
    destruct (E1_binds_split _ _ _ _ _ _ H0) as [Hb | [[-> Heq] | Hb]].
    + simpl. destruct (x == x0) as [-> | Hne].
      * exfalso. apply binds_In in Hb. eapply fresh_mid_head in Hun. apply Hun. auto.
      * eapply typing_var; eauto using binds_app_2.
    + simpl. destruct (x0 == x0) as [_ | Hne]; [|congruence].
      inversion Heq; subst.
      rewrite_env (nil ++ F ++ E').
      apply typing_weakening; auto.
    + simpl. destruct (x == x0) as [-> | Hne].
      * exfalso. apply binds_In in Hb. eapply fresh_mid_tail in Hun. apply Hun. auto.
      * eapply typing_var; eauto using binds_app_3.
  - (* abs *)
    simpl. apply typing_abs with (L := L `union` {{x0}}). intros y Hy.
    rewrite subst_ee_open_ee_var by (try fsetdec; eauto using E1_expr_of_typing).
    eapply (H0 y ltac:(fsetdec) (y ~ _ ++ F) E' x0 V0 u eq_refl Hu).
  - (* app *)
    simpl. eapply typing_app; eauto.
  - (* tabs *)
    simpl. apply typing_tabs with (L := L `union` {{x0}}). intros y Hy.
    rewrite subst_ee_open_te_var by eauto using E1_expr_of_typing.
    eapply (H0 y ltac:(fsetdec) (y ~ _ ++ F) E' x0 V0 u eq_refl Hu).
  - (* tapp *)
    simpl. eapply typing_tapp; eauto using sub_strengthen_typ.
  - (* qabs *)
    simpl. apply typing_qabs with (L := L `union` {{x0}}).
    + eapply wf_qua_strengthen_typ; eauto.
    + intros y Hy.
      rewrite subst_ee_open_qe_var by eauto using E1_expr_of_typing.
      eapply (H1 y ltac:(fsetdec) (y ~ _ ++ F) E' x0 V0 u eq_refl Hu).
  - (* qapp *)
    simpl. eapply typing_qapp; eauto using subqual_strengthen_typ.
  - (* sub *)
    eapply typing_sub; eauto using subqtype_strengthen_typ.
  - (* subqual *)
    eapply typing_subqual; eauto using subqual_strengthen_typ.
  - (* let *)
    simpl. apply typing_let with (L := L `union` {{x0}}) (T1 := T1); [eauto|]. intros y Hy.
    rewrite subst_ee_open_ee_var by (try fsetdec; eauto using E1_expr_of_typing).
    eapply (H1 y ltac:(fsetdec) (y ~ _ ++ F) E' x0 V0 u eq_refl Hu).
  - (* inl *)
    simpl. eapply typing_inl; eauto using wf_qua_strengthen_typ, wf_qtyp_strengthen_typ.
  - (* inr *)
    simpl. eapply typing_inr; eauto using wf_qua_strengthen_typ, wf_qtyp_strengthen_typ.
  - (* case *)
    simpl. apply typing_case with (L := L `union` {{x0}}) (T1 := T1) (T2 := T2) (P := P); [eauto| |].
    + intros y Hy.
      rewrite subst_ee_open_ee_var by (try fsetdec; eauto using E1_expr_of_typing).
      eapply (H1 y ltac:(fsetdec) (y ~ _ ++ F) E' x0 V0 u eq_refl Hu).
    + intros y Hy.
      rewrite subst_ee_open_ee_var by (try fsetdec; eauto using E1_expr_of_typing).
      eapply (H3 y ltac:(fsetdec) (y ~ _ ++ F) E' x0 V0 u eq_refl Hu).
  - (* pair *)
    simpl. eapply typing_pair; eauto using wf_qua_strengthen_typ.
  - (* first *)
    simpl. eapply typing_first; eauto.
  - (* second *)
    simpl. eapply typing_second; eauto.
  - (* upqual *)
    simpl. eapply typing_upqual; eauto using subqual_strengthen_typ.
  - (* check *)
    simpl. eapply typing_check; eauto using subqual_strengthen_typ.
Qed.

Lemma typing_subst_ee : forall F E x V u Q e T,
  typing (F ++ x ~ bind_typ V ++ E) Q e T ->
  typing E qua_bot u V ->
  typing (F ++ E) Q (subst_ee x u e) T.
Proof. intros. eapply E1_subst_ee_gen; eauto. Qed.

Lemma E1_subst_tqt_open_var : forall Z U T X,
  X <> Z -> type U ->
  open_tqt (subst_tqt Z U T) (typ_fvar X) = subst_tqt Z U (open_tqt T (typ_fvar X)).
Proof.
  intros. rewrite subst_tqt_open_tqt by auto. simpl.
  destruct (X == Z); [congruence | reflexivity].
Qed.

Lemma E1_wf_env_dom_tail : forall F Z b E, wf_env (F ++ Z ~ b ++ E) -> Z `notin` dom E.
Proof. intros. eapply fresh_mid_tail. apply wf_env_uniq. eauto. Qed.

Lemma E1_subst_te_gen : forall E0 Q e T, typing E0 Q e T ->
  forall F E Z B U, E0 = F ++ Z ~ bind_sub B ++ E -> sub E U B ->
  typing (map (subst_tb Z U) F ++ E) Q (subst_te Z U e) (subst_tqt Z U T).
Proof.
  intros E0 Q e T H. induction H; intros F E' Z0 B U HE Hs; subst.
  all: assert (HU : wf_typ E' U) by (apply sub_regular in Hs as (_ & ? & _); auto).
  all: assert (HUt : type U) by (eapply wf_typ_type; eauto).
  - (* var *)
    assert (Hwf : wf_env (map (subst_tb Z0 U) F ++ E')) by (eapply wf_env_subst_tb; eauto).
    simpl.
    destruct (E1_binds_split _ _ _ _ _ _ H0) as [Hb | [[-> Heq] | Hb]].
    + eapply typing_var; eauto.
      apply binds_app_2. exact (binds_map_2 _ _ (subst_tb Z0 U) _ _ _ Hb).
    + discriminate.
    + assert (Hfr : Z0 `notin` fv_qt T).
      { apply sub_regular in Hs as (WE' & _).
        exact (wf_env_binds_typ_fresh _ _ _ _ WE' Hb (E1_wf_env_dom_tail _ _ _ _ H)). }
      rewrite subst_tqt_fresh by auto.
      eapply typing_var; eauto using binds_app_3.
  - (* abs *)
    simpl. apply typing_abs with (L := L `union` {{Z0}}). intros y Hy.
    rewrite subst_te_open_ee_var.
    eapply (H0 y ltac:(fsetdec) (y ~ _ ++ F) E' Z0 B U eq_refl Hs).
  - (* app *)
    simpl. eapply typing_app; [exact (IHtyping1 _ _ _ _ _ eq_refl Hs) | exact (IHtyping2 _ _ _ _ _ eq_refl Hs)].
  - (* tabs *)
    simpl. apply typing_tabs with (L := L `union` {{Z0}}). intros y Hy.
    rewrite subst_te_open_te_var by (auto; fsetdec).
    rewrite E1_subst_tqt_open_var by (auto; fsetdec).
    eapply (H0 y ltac:(fsetdec) (y ~ _ ++ F) E' Z0 B U eq_refl Hs).
  - (* tapp *)
    simpl. rewrite subst_tqt_open_tqt by auto.
    eapply typing_tapp.
    + exact (IHtyping _ _ _ _ _ eq_refl Hs).
    + eapply sub_subst_tt; eauto.
  - (* qabs *)
    simpl. apply typing_qabs with (L := L `union` {{Z0}}).
    + eapply wf_qua_subst_tb; eauto.
    + intros y Hy.
      rewrite subst_te_open_qe_var by auto.
      rewrite <- subst_tqt_open_qqt by auto.
      eapply (H1 y ltac:(fsetdec) (y ~ _ ++ F) E' Z0 B U eq_refl Hs).
  - (* qapp *)
    simpl. rewrite subst_tqt_open_qqt by auto.
    eapply typing_qapp.
    + exact (IHtyping _ _ _ _ _ eq_refl Hs).
    + eapply subqual_subst_tb; eauto.
  - (* sub *)
    eapply typing_sub; [exact (IHtyping _ _ _ _ _ eq_refl Hs) | eapply subqtype_subst_tt; eauto].
  - (* subqual *)
    eapply typing_subqual; [exact (IHtyping _ _ _ _ _ eq_refl Hs) | eapply subqual_subst_tb; eauto].
  - (* let *)
    simpl. apply typing_let with (L := L `union` {{Z0}}) (T1 := subst_tqt Z0 U T1).
    + exact (IHtyping _ _ _ _ _ eq_refl Hs).
    + intros y Hy.
      rewrite subst_te_open_ee_var.
      eapply (H1 y ltac:(fsetdec) (y ~ _ ++ F) E' Z0 B U eq_refl Hs).
  - (* inl *)
    simpl. eapply typing_inl.
    + eapply wf_qua_subst_tb; eauto.
    + exact (IHtyping _ _ _ _ _ eq_refl Hs).
    + eapply wf_qtyp_subst_tb; eauto.
  - (* inr *)
    simpl. eapply typing_inr.
    + eapply wf_qua_subst_tb; eauto.
    + exact (IHtyping _ _ _ _ _ eq_refl Hs).
    + eapply wf_qtyp_subst_tb; eauto.
  - (* case *)
    simpl. apply typing_case with (L := L `union` {{Z0}}) (T1 := subst_tqt Z0 U T1)
      (T2 := subst_tqt Z0 U T2) (P := P).
    + exact (IHtyping _ _ _ _ _ eq_refl Hs).
    + intros y Hy.
      rewrite subst_te_open_ee_var.
      eapply (H1 y ltac:(fsetdec) (y ~ _ ++ F) E' Z0 B U eq_refl Hs).
    + intros y Hy.
      rewrite subst_te_open_ee_var.
      eapply (H3 y ltac:(fsetdec) (y ~ _ ++ F) E' Z0 B U eq_refl Hs).
  - (* pair *)
    simpl. eapply typing_pair.
    + eapply wf_qua_subst_tb; eauto.
    + exact (IHtyping1 _ _ _ _ _ eq_refl Hs).
    + exact (IHtyping2 _ _ _ _ _ eq_refl Hs).
  - (* first *)
    simpl. eapply typing_first. exact (IHtyping _ _ _ _ _ eq_refl Hs).
  - (* second *)
    simpl. eapply typing_second. exact (IHtyping _ _ _ _ _ eq_refl Hs).
  - (* upqual *)
    simpl. eapply typing_upqual.
    + exact (IHtyping _ _ _ _ _ eq_refl Hs).
    + eapply subqual_subst_tb; eauto.
  - (* check *)
    simpl. eapply typing_check.
    + exact (IHtyping _ _ _ _ _ eq_refl Hs).
    + eapply subqual_subst_tb; eauto.
Qed.

Lemma typing_subst_te : forall F E Z B U Q e T,
  typing (F ++ Z ~ bind_sub B ++ E) Q e T ->
  sub E U B ->
  typing (map (subst_tb Z U) F ++ E) Q (subst_te Z U e) (subst_tqt Z U T).
Proof. intros. eapply E1_subst_te_gen; eauto. Qed.

Lemma E1_subst_qqt_open_tvar : forall Z R T X,
  open_tqt (subst_qqt Z R T) (typ_fvar X) = subst_qqt Z R (open_tqt T (typ_fvar X)).
Proof. intros. rewrite subst_qqt_open_tqt. reflexivity. Qed.

Lemma E1_subst_qqt_open_qvar : forall Z R T X,
  X <> Z -> qual R ->
  open_qqt (subst_qqt Z R T) (qua_fvar X) = subst_qqt Z R (open_qqt T (qua_fvar X)).
Proof.
  intros. rewrite subst_qqt_open_qqt by auto. simpl.
  destruct (X == Z); [congruence | reflexivity].
Qed.

Lemma E1_subst_qe_gen : forall E0 Q e T, typing E0 Q e T ->
  forall F E Z B R, E0 = F ++ Z ~ bind_qua B ++ E -> subqual E R B ->
  typing (map (subst_qb Z R) F ++ E) (subst_qq Z R Q) (subst_qe Z R e) (subst_qqt Z R T).
Proof.
  intros E0 Q e T H. induction H; intros F E' Z0 B R0 HE Hs; subst.
  all: assert (HR : wf_qua E' R0) by (apply subqual_regular in Hs as (_ & ? & _); auto).
  all: assert (HRq : qual R0) by (eapply wf_qua_qual; eauto).
  - (* var *)
    assert (Hwf : wf_env (map (subst_qb Z0 R0) F ++ E')) by (eapply wf_env_subst_qb; eauto).
    simpl.
    destruct (E1_binds_split _ _ _ _ _ _ H0) as [Hb | [[-> Heq] | Hb]].
    + eapply typing_var; eauto.
      apply binds_app_2. exact (binds_map_2 _ _ (subst_qb Z0 R0) _ _ _ Hb).
    + discriminate.
    + assert (Hfr : Z0 `notin` fv_qt T).
      { apply subqual_regular in Hs as (WE' & _).
        exact (wf_env_binds_typ_fresh _ _ _ _ WE' Hb (E1_wf_env_dom_tail _ _ _ _ H)). }
      rewrite subst_qqt_fresh by auto.
      eapply typing_var; eauto using binds_app_3.
  - (* abs *)
    simpl. apply typing_abs with (L := L `union` {{Z0}}). intros y Hy.
    rewrite subst_qe_open_ee_var.
    eapply (H0 y ltac:(fsetdec) (y ~ _ ++ F) E' Z0 B R0 eq_refl Hs).
  - (* app *)
    simpl. eapply typing_app; [exact (IHtyping1 _ _ _ _ _ eq_refl Hs) | exact (IHtyping2 _ _ _ _ _ eq_refl Hs)].
  - (* tabs *)
    simpl. apply typing_tabs with (L := L `union` {{Z0}}). intros y Hy.
    rewrite subst_qe_open_te_var.
    rewrite E1_subst_qqt_open_tvar.
    eapply (H0 y ltac:(fsetdec) (y ~ _ ++ F) E' Z0 B R0 eq_refl Hs).
  - (* tapp *)
    simpl. rewrite subst_qqt_open_tqt.
    eapply typing_tapp.
    + exact (IHtyping _ _ _ _ _ eq_refl Hs).
    + eapply sub_subst_qt; eauto.
  - (* qabs *)
    simpl. apply typing_qabs with (L := L `union` {{Z0}}).
    + eapply wf_qua_subst_qb; eauto.
    + intros y Hy.
      rewrite subst_qe_open_qe_var by (auto; fsetdec).
      rewrite E1_subst_qqt_open_qvar by (auto; fsetdec).
      eapply (H1 y ltac:(fsetdec) (y ~ _ ++ F) E' Z0 B R0 eq_refl Hs).
  - (* qapp *)
    simpl. rewrite subst_qqt_open_qqt by auto.
    eapply typing_qapp.
    + exact (IHtyping _ _ _ _ _ eq_refl Hs).
    + eapply subqual_subst_qb; eauto.
  - (* sub *)
    eapply typing_sub; [exact (IHtyping _ _ _ _ _ eq_refl Hs) | eapply subqtype_subst_qt; eauto].
  - (* subqual *)
    eapply typing_subqual; [exact (IHtyping _ _ _ _ _ eq_refl Hs) | eapply subqual_subst_qb; eauto].
  - (* let *)
    simpl. apply typing_let with (L := L `union` {{Z0}}) (T1 := subst_qqt Z0 R0 T1).
    + exact (IHtyping _ _ _ _ _ eq_refl Hs).
    + intros y Hy.
      rewrite subst_qe_open_ee_var.
      eapply (H1 y ltac:(fsetdec) (y ~ _ ++ F) E' Z0 B R0 eq_refl Hs).
  - (* inl *)
    simpl. eapply typing_inl.
    + eapply wf_qua_subst_qb; eauto.
    + exact (IHtyping _ _ _ _ _ eq_refl Hs).
    + eapply wf_qtyp_subst_qb; eauto.
  - (* inr *)
    simpl. eapply typing_inr.
    + eapply wf_qua_subst_qb; eauto.
    + exact (IHtyping _ _ _ _ _ eq_refl Hs).
    + eapply wf_qtyp_subst_qb; eauto.
  - (* case *)
    simpl. apply typing_case with (L := L `union` {{Z0}}) (T1 := subst_qqt Z0 R0 T1)
      (T2 := subst_qqt Z0 R0 T2) (P := subst_qq Z0 R0 P).
    + exact (IHtyping _ _ _ _ _ eq_refl Hs).
    + intros y Hy.
      rewrite subst_qe_open_ee_var.
      eapply (H1 y ltac:(fsetdec) (y ~ _ ++ F) E' Z0 B R0 eq_refl Hs).
    + intros y Hy.
      rewrite subst_qe_open_ee_var.
      eapply (H3 y ltac:(fsetdec) (y ~ _ ++ F) E' Z0 B R0 eq_refl Hs).
  - (* pair *)
    simpl. eapply typing_pair.
    + eapply wf_qua_subst_qb; eauto.
    + exact (IHtyping1 _ _ _ _ _ eq_refl Hs).
    + exact (IHtyping2 _ _ _ _ _ eq_refl Hs).
  - (* first *)
    simpl. eapply typing_first. exact (IHtyping _ _ _ _ _ eq_refl Hs).
  - (* second *)
    simpl. eapply typing_second. exact (IHtyping _ _ _ _ _ eq_refl Hs).
  - (* upqual *)
    simpl. eapply typing_upqual.
    + exact (IHtyping _ _ _ _ _ eq_refl Hs).
    + eapply subqual_subst_qb; eauto.
  - (* check *)
    simpl. eapply typing_check.
    + exact (IHtyping _ _ _ _ _ eq_refl Hs).
    + eapply subqual_subst_qb; eauto.
Qed.

Lemma typing_subst_qe : forall F E Z B R Q e T,
  typing (F ++ Z ~ bind_qua B ++ E) Q e T ->
  subqual E R B ->
  typing (map (subst_qb Z R) F ++ E) (subst_qq Z R Q) (subst_qe Z R e)
         (subst_qqt Z R T).
Proof. intros. eapply E1_subst_qe_gen; eauto. Qed.

Lemma typing_open_ee : forall L E V Q e T u,
  (forall x : atom, x `notin` L ->
     typing (x ~ bind_typ V ++ E) Q (open_ee e x) T) ->
  typing E qua_bot u V ->
  typing E Q (open_ee e u) T.
Proof.
  intros L E V Q e T u H Hu.
  pick fresh x for (L `union` fv_e e).
  rewrite (subst_ee_intro x u e) by (auto; eapply E1_expr_of_typing; eauto).
  exact (typing_subst_ee nil E x V u Q _ T (H x ltac:(auto)) Hu).
Qed.

Lemma typing_open_te : forall L E V Q e T U,
  (forall X : atom, X `notin` L ->
     typing (X ~ bind_sub V ++ E) Q (open_te e X) (open_tqt T X)) ->
  sub E U V ->
  typing E Q (open_te e U) (open_tqt T U).
Proof.
  intros L E V Q e T U H Hs.
  assert (HUt : type U) by (apply sub_regular in Hs as (_ & ? & _); eapply wf_typ_type; eauto).
  pick fresh X for (L `union` fv_e e `union` fv_qt T).
  rewrite (subst_te_intro X U e) by auto.
  rewrite (subst_tqt_intro X T U) by auto.
  exact (typing_subst_te nil E X V U Q _ _ (H X ltac:(auto)) Hs).
Qed.

Lemma typing_open_qe : forall L E V Q e T R,
  wf_qua E Q ->
  (forall X : atom, X `notin` L ->
     typing (X ~ bind_qua V ++ E) Q (open_qe e X) (open_qqt T X)) ->
  subqual E R V ->
  typing E Q (open_qe e R) (open_qqt T R).
Proof.
  intros L E V Q e T R HQ H Hs.
  assert (HRq : qual R) by (apply subqual_regular in Hs as (_ & ? & _); eapply wf_qua_qual; eauto).
  pick fresh X for (L `union` fv_e e `union` fv_qt T `union` dom E).
  assert (HQX : X `notin` fv_q Q).
  { intro Hin. apply (wf_qua_fv _ _ HQ) in Hin. auto. }
  rewrite (subst_qe_intro X R e) by auto.
  rewrite (subst_qqt_intro X T R) by auto.
  pose proof (typing_subst_qe nil E X V R Q _ _ (H X ltac:(auto)) Hs) as Hr.
  rewrite (subst_qq_fresh X R Q HQX) in Hr. exact Hr.
Qed.

(* ===== real/E2 ===== *)

(** * Section E2: typing -- inversion lemmas *)

Ltac E2_reg H :=
  let h := fresh "Hreg" in
  pose proof (typing_regular _ _ _ _ H) as h;
  destruct h as [?E2wfE [?E2wfQ [?E2ex ?E2wfT]]].

Ltac E2_conj := repeat match goal with |- _ /\ _ => split end.

Lemma value_typing_bot : forall E Q v T,
  value v -> typing E Q v T -> typing E qua_bot v T.
Proof.
  intros E Q v T Hv H. revert Hv.
  induction H; intros Hv; try (inversion Hv; fail).
  - apply typing_abs with (L := L); auto.
  - apply typing_tabs with (L := L); auto.
  - apply typing_qabs with (L := L); auto.
  - eapply typing_sub; eauto.
  - auto.
  - inversion Hv; subst. eapply typing_inl; eauto.
  - inversion Hv; subst. eapply typing_inr; eauto.
  - inversion Hv; subst. eapply typing_pair; eauto.
Qed.

Lemma typing_inv_bvar : forall E R n T, typing E R (exp_bvar n) T -> False.
Proof.
  intros E R n T H. remember (exp_bvar n) as e eqn:Heq.
  induction H; try discriminate Heq; auto.
Qed.

Lemma typing_inv_ref : forall E R P e T, typing E R (exp_ref P e) T -> False.
Proof.
  intros E R P e T H. remember (exp_ref P e) as e0 eqn:Heq.
  induction H; try discriminate Heq; auto.
Qed.

Lemma typing_inv_ref_label : forall E R P l T, typing E R (exp_ref_label P l) T -> False.
Proof.
  intros E R P l T H. remember (exp_ref_label P l) as e0 eqn:Heq.
  induction H; try discriminate Heq; auto.
Qed.

Lemma typing_inv_deref : forall E R e T, typing E R (exp_deref e) T -> False.
Proof.
  intros E R e T H. remember (exp_deref e) as e0 eqn:Heq.
  induction H; try discriminate Heq; auto.
Qed.

Lemma typing_inv_set_ref : forall E R e1 e2 T, typing E R (exp_set_ref e1 e2) T -> False.
Proof.
  intros E R e1 e2 T H. remember (exp_set_ref e1 e2) as e0 eqn:Heq.
  induction H; try discriminate Heq; auto.
Qed.

Lemma typing_inv_var : forall E R x T,
  typing E R (exp_fvar x) T ->
  exists T', wf_env E /\ binds x (bind_typ T') E /\ subqtype E T' T.
Proof.
  intros E R x T H. remember (exp_fvar x) as e eqn:Heq.
  induction H; try discriminate Heq.
  - inversion Heq; subst. E2_reg (typing_var _ _ _ H H0).
    exists T. E2_conj; auto. apply subqtype_refl; auto.
  - destruct (IHtyping Heq) as [T' [h1 [h2 h3]]].
    exists T'. E2_conj; auto. eapply subqtype_trans; eauto.
  - auto.
Qed.

Lemma typing_inv_abs : forall E R P V e1 T,
  typing E R (exp_abs P V e1) T ->
  exists T1 L,
    (forall x : atom, x `notin` L ->
       typing (x ~ bind_typ V ++ E) P (open_ee e1 x) T1) /\
    subqtype E (qtyp_qtyp P (typ_arrow V T1)) T.
Proof.
  intros E R P V e1 T H. remember (exp_abs P V e1) as e eqn:Heq.
  induction H; try discriminate Heq.
  - inversion Heq; subst. E2_reg (typing_abs _ _ _ _ _ _ H).
    exists T1, L. split; auto. apply subqtype_refl; auto.
  - destruct (IHtyping Heq) as [T1 [L [h1 h2]]].
    exists T1, L. split; auto. eapply subqtype_trans; eauto.
  - auto.
Qed.

Lemma typing_inv_tabs : forall E R P V e1 T,
  typing E R (exp_tabs P V e1) T ->
  exists T1 L,
    (forall X : atom, X `notin` L ->
       typing (X ~ bind_sub V ++ E) P (open_te e1 X) (open_tqt T1 X)) /\
    subqtype E (qtyp_qtyp P (typ_all V T1)) T.
Proof.
  intros E R P V e1 T H. remember (exp_tabs P V e1) as e eqn:Heq.
  induction H; try discriminate Heq.
  - inversion Heq; subst. E2_reg (typing_tabs _ _ _ _ _ _ H).
    exists T1, L. split; auto. apply subqtype_refl; auto.
  - destruct (IHtyping Heq) as [T1 [L [h1 h2]]].
    exists T1, L. split; auto. eapply subqtype_trans; eauto.
  - auto.
Qed.

Lemma typing_inv_qabs : forall E R P Q e1 T,
  typing E R (exp_qabs P Q e1) T ->
  exists T1 L,
    wf_qua E P /\
    (forall X : atom, X `notin` L ->
       typing (X ~ bind_qua Q ++ E) P (open_qe e1 X) (open_qqt T1 X)) /\
    subqtype E (qtyp_qtyp P (typ_qall Q T1)) T.
Proof.
  intros E R P Q e1 T H. remember (exp_qabs P Q e1) as e eqn:Heq.
  induction H; try discriminate Heq.
  - inversion Heq; subst. E2_reg (typing_qabs _ _ _ _ _ _ H H0).
    exists T1, L. E2_conj; auto. apply subqtype_refl; auto.
  - destruct (IHtyping Heq) as [T1 [L [h0 [h1 h2]]]].
    exists T1, L. E2_conj; auto. eapply subqtype_trans; eauto.
  - auto.
Qed.

Lemma typing_inv_app : forall E R e1 e2 T,
  typing E R (exp_app e1 e2) T ->
  exists Q T1 T2,
    subqual E Q R /\
    typing E Q e1 (qtyp_qtyp Q (typ_arrow T1 T2)) /\
    typing E Q e2 T1 /\
    subqtype E T2 T.
Proof.
  intros E R e1 e2 T H. remember (exp_app e1 e2) as e eqn:Heq.
  induction H; try discriminate Heq.
  - inversion Heq; subst. E2_reg (typing_app _ _ _ _ _ _ H H0).
    exists Q, T1, T2. E2_conj; auto; [apply subqual_refl | apply subqtype_refl]; auto.
  - destruct (IHtyping Heq) as [Q' [T1 [T2 [h1 [h2 [h3 h4]]]]]].
    exists Q', T1, T2. E2_conj; auto. eapply subqtype_trans; eauto.
  - destruct (IHtyping Heq) as [Q' [T1 [T2 [h1 [h2 [h3 h4]]]]]].
    exists Q', T1, T2. E2_conj; auto. eapply subqual_trans; eauto.
Qed.

Lemma typing_inv_tapp : forall E R e1 V T,
  typing E R (exp_tapp e1 V) T ->
  exists Q T1 T2,
    subqual E Q R /\
    typing E Q e1 (qtyp_qtyp Q (typ_all T1 T2)) /\
    sub E V T1 /\
    subqtype E (open_tqt T2 V) T.
Proof.
  intros E R e1 V T H. remember (exp_tapp e1 V) as e eqn:Heq.
  induction H; try discriminate Heq.
  - inversion Heq; subst. E2_reg (typing_tapp _ _ _ _ _ _ H H0).
    exists Q, T1, T2. E2_conj; auto; [apply subqual_refl | apply subqtype_refl]; auto.
  - destruct (IHtyping Heq) as [Q' [T1 [T2 [h1 [h2 [h3 h4]]]]]].
    exists Q', T1, T2. E2_conj; auto. eapply subqtype_trans; eauto.
  - destruct (IHtyping Heq) as [Q' [T1 [T2 [h1 [h2 [h3 h4]]]]]].
    exists Q', T1, T2. E2_conj; auto. eapply subqual_trans; eauto.
Qed.

Lemma typing_inv_qapp : forall E R e1 R1 T,
  typing E R (exp_qapp e1 R1) T ->
  exists Q Q1 T2,
    R1 = Q /\
    subqual E Q R /\
    typing E Q e1 (qtyp_qtyp Q (typ_qall Q1 T2)) /\
    subqual E Q Q1 /\
    subqtype E (open_qqt T2 Q) T.
Proof.
  intros E R e1 R1 T H. remember (exp_qapp e1 R1) as e eqn:Heq.
  induction H; try discriminate Heq.
  - inversion Heq; subst. E2_reg (typing_qapp _ _ _ _ _ H H0).
    exists R1, Q1, T. E2_conj; auto; try (apply subqual_refl; auto; fail); try (apply subqtype_refl; auto; fail).
  - destruct (IHtyping Heq) as [Q' [Q1 [T2 [h0 [h1 [h2 [h3 h4]]]]]]].
    exists Q', Q1, T2. E2_conj; auto. eapply subqtype_trans; eauto.
  - destruct (IHtyping Heq) as [Q' [Q1 [T2 [h0 [h1 [h2 [h3 h4]]]]]]].
    exists Q', Q1, T2. E2_conj; auto. eapply subqual_trans; [exact h1 | exact H0].
Qed.

Lemma typing_inv_let : forall E R e1 e2 T,
  typing E R (exp_let e1 e2) T ->
  exists Q T1 T2 L,
    subqual E Q R /\
    typing E Q e1 T1 /\
    (forall x : atom, x `notin` L ->
       typing (x ~ bind_typ T1 ++ E) Q (open_ee e2 x) T2) /\
    subqtype E T2 T.
Proof.
  intros E R e1 e2 T H. remember (exp_let e1 e2) as e eqn:Heq.
  induction H; try discriminate Heq.
  - destruct (IHtyping Heq) as [Q' [T1 [T2 [L [h1 [h2 [h3 h4]]]]]]].
    exists Q', T1, T2, L. E2_conj; auto. eapply subqtype_trans; eauto.
  - destruct (IHtyping Heq) as [Q' [T1 [T2 [L [h1 [h2 [h3 h4]]]]]]].
    exists Q', T1, T2, L. E2_conj; auto. eapply subqual_trans; eauto.
  - inversion Heq; subst. E2_reg (typing_let _ _ _ _ _ _ _ H H0).
    exists Q, T1, T2, L. E2_conj; auto; [apply subqual_refl | apply subqtype_refl]; auto.
Qed.

Lemma typing_inv_inl : forall E R P e1 T,
  typing E R (exp_inl P e1) T ->
  exists Q T1 T2,
    subqual E Q R /\
    wf_qua E P /\
    typing E Q e1 T1 /\
    wf_qtyp E T2 /\
    subqtype E (qtyp_qtyp P (typ_sum T1 T2)) T.
Proof.
  intros E R P e1 T H. remember (exp_inl P e1) as e eqn:Heq.
  induction H; try discriminate Heq.
  - destruct (IHtyping Heq) as [Q' [T1 [T2 [h1 [h2 [h3 [h4 h5]]]]]]].
    exists Q', T1, T2. E2_conj; auto. eapply subqtype_trans; eauto.
  - destruct (IHtyping Heq) as [Q' [T1 [T2 [h1 [h2 [h3 [h4 h5]]]]]]].
    exists Q', T1, T2. E2_conj; auto. eapply subqual_trans; eauto.
  - inversion Heq; subst. E2_reg (typing_inl _ _ _ _ _ _ H H0 H1).
    exists Q, T1, T2. E2_conj; auto; [apply subqual_refl | apply subqtype_refl]; auto.
Qed.

Lemma typing_inv_inr : forall E R P e1 T,
  typing E R (exp_inr P e1) T ->
  exists Q T1 T2,
    subqual E Q R /\
    wf_qua E P /\
    typing E Q e1 T2 /\
    wf_qtyp E T1 /\
    subqtype E (qtyp_qtyp P (typ_sum T1 T2)) T.
Proof.
  intros E R P e1 T H. remember (exp_inr P e1) as e eqn:Heq.
  induction H; try discriminate Heq.
  - destruct (IHtyping Heq) as [Q' [T1 [T2 [h1 [h2 [h3 [h4 h5]]]]]]].
    exists Q', T1, T2. E2_conj; auto. eapply subqtype_trans; eauto.
  - destruct (IHtyping Heq) as [Q' [T1 [T2 [h1 [h2 [h3 [h4 h5]]]]]]].
    exists Q', T1, T2. E2_conj; auto. eapply subqual_trans; eauto.
  - inversion Heq; subst. E2_reg (typing_inr _ _ _ _ _ _ H H0 H1).
    exists Q, T1, T2. E2_conj; auto; [apply subqual_refl | apply subqtype_refl]; auto.
Qed.

Lemma typing_inv_case : forall E R e1 e2 e3 T,
  typing E R (exp_case e1 e2 e3) T ->
  exists Q P T1 T2 T' L,
    subqual E Q R /\
    typing E Q e1 (qtyp_qtyp P (typ_sum T1 T2)) /\
    (forall x : atom, x `notin` L ->
       typing (x ~ bind_typ T1 ++ E) Q (open_ee e2 x) T') /\
    (forall x : atom, x `notin` L ->
       typing (x ~ bind_typ T2 ++ E) Q (open_ee e3 x) T') /\
    subqtype E T' T.
Proof.
  intros E R e1 e2 e3 T H. remember (exp_case e1 e2 e3) as e eqn:Heq.
  induction H; try discriminate Heq.
  - destruct (IHtyping Heq) as [Q' [P [T1 [T2 [T' [L [h1 [h2 [h3 [h4 h5]]]]]]]]]].
    exists Q', P, T1, T2, T', L. E2_conj; auto. eapply subqtype_trans; eauto.
  - destruct (IHtyping Heq) as [Q' [P [T1 [T2 [T' [L [h1 [h2 [h3 [h4 h5]]]]]]]]]].
    exists Q', P, T1, T2, T', L. E2_conj; auto. eapply subqual_trans; eauto.
  - inversion Heq; subst. E2_reg (typing_case _ _ _ _ _ _ _ _ _ _ H H0 H2).
    exists Q, P, T1, T2, T, L. E2_conj; auto; [apply subqual_refl | apply subqtype_refl]; auto.
Qed.

Lemma typing_inv_pair : forall E R P e1 e2 T,
  typing E R (exp_pair P e1 e2) T ->
  exists Q T1 T2,
    subqual E Q R /\
    wf_qua E P /\
    typing E Q e1 T1 /\
    typing E Q e2 T2 /\
    subqtype E (qtyp_qtyp P (typ_pair T1 T2)) T.
Proof.
  intros E R P e1 e2 T H. remember (exp_pair P e1 e2) as e eqn:Heq.
  induction H; try discriminate Heq.
  - destruct (IHtyping Heq) as [Q' [T1 [T2 [h1 [h2 [h3 [h4 h5]]]]]]].
    exists Q', T1, T2. E2_conj; auto. eapply subqtype_trans; eauto.
  - destruct (IHtyping Heq) as [Q' [T1 [T2 [h1 [h2 [h3 [h4 h5]]]]]]].
    exists Q', T1, T2. E2_conj; auto. eapply subqual_trans; eauto.
  - inversion Heq; subst. E2_reg (typing_pair _ _ _ _ _ _ _ H H0 H1).
    exists Q, T1, T2. E2_conj; auto; [apply subqual_refl | apply subqtype_refl]; auto.
Qed.

Lemma typing_inv_first : forall E R e T,
  typing E R (exp_first e) T ->
  exists Q P T1 T2,
    subqual E Q R /\
    typing E Q e (qtyp_qtyp P (typ_pair T1 T2)) /\
    subqtype E T1 T.
Proof.
  intros E R e T H. remember (exp_first e) as e0 eqn:Heq.
  induction H; try discriminate Heq.
  - destruct (IHtyping Heq) as [Q' [P [T1 [T2 [h1 [h2 h3]]]]]].
    exists Q', P, T1, T2. E2_conj; auto. eapply subqtype_trans; eauto.
  - destruct (IHtyping Heq) as [Q' [P [T1 [T2 [h1 [h2 h3]]]]]].
    exists Q', P, T1, T2. E2_conj; auto. eapply subqual_trans; eauto.
  - inversion Heq; subst. E2_reg (typing_first _ _ _ _ _ _ H).
    exists Q, P, T1, T2. E2_conj; auto; [apply subqual_refl | apply subqtype_refl]; auto.
Qed.

Lemma typing_inv_second : forall E R e T,
  typing E R (exp_second e) T ->
  exists Q P T1 T2,
    subqual E Q R /\
    typing E Q e (qtyp_qtyp P (typ_pair T1 T2)) /\
    subqtype E T2 T.
Proof.
  intros E R e T H. remember (exp_second e) as e0 eqn:Heq.
  induction H; try discriminate Heq.
  - destruct (IHtyping Heq) as [Q' [P [T1 [T2 [h1 [h2 h3]]]]]].
    exists Q', P, T1, T2. E2_conj; auto. eapply subqtype_trans; eauto.
  - destruct (IHtyping Heq) as [Q' [P [T1 [T2 [h1 [h2 h3]]]]]].
    exists Q', P, T1, T2. E2_conj; auto. eapply subqual_trans; eauto.
  - inversion Heq; subst. E2_reg (typing_second _ _ _ _ _ _ H).
    exists Q, P, T1, T2. E2_conj; auto; [apply subqual_refl | apply subqtype_refl]; auto.
Qed.

Lemma typing_inv_upqual : forall E R P e T,
  typing E R (exp_upqual P e) T ->
  exists Q0 Q T1,
    subqual E Q0 R /\
    typing E Q0 e (qtyp_qtyp Q T1) /\
    subqual E Q P /\
    subqtype E (qtyp_qtyp P T1) T.
Proof.
  intros E R P e T H. remember (exp_upqual P e) as e0 eqn:Heq.
  induction H; try discriminate Heq.
  - destruct (IHtyping Heq) as [Q0 [Q' [T1 [h1 [h2 [h3 h4]]]]]].
    exists Q0, Q', T1. E2_conj; auto. eapply subqtype_trans; eauto.
  - destruct (IHtyping Heq) as [Q0 [Q' [T1 [h1 [h2 [h3 h4]]]]]].
    exists Q0, Q', T1. E2_conj; auto. eapply subqual_trans; eauto.
  - inversion Heq; subst. E2_reg (typing_upqual _ _ _ _ _ _ H H0).
    exists R, Q, T. E2_conj; auto; [apply subqual_refl | apply subqtype_refl]; auto.
Qed.

Lemma typing_inv_check : forall E R P e T,
  typing E R (exp_check P e) T ->
  exists Q0 Q T1,
    subqual E Q0 R /\
    typing E Q0 e (qtyp_qtyp Q T1) /\
    subqual E Q P /\
    subqtype E (qtyp_qtyp Q T1) T.
Proof.
  intros E R P e T H. remember (exp_check P e) as e0 eqn:Heq.
  induction H; try discriminate Heq.
  - destruct (IHtyping Heq) as [Q0 [Q' [T1 [h1 [h2 [h3 h4]]]]]].
    exists Q0, Q', T1. E2_conj; auto. eapply subqtype_trans; eauto.
  - destruct (IHtyping Heq) as [Q0 [Q' [T1 [h1 [h2 [h3 h4]]]]]].
    exists Q0, Q', T1. E2_conj; auto. eapply subqual_trans; eauto.
  - inversion Heq; subst. E2_reg (typing_check _ _ _ _ _ _ H H0).
    exists R, Q, T. E2_conj; auto; [apply subqual_refl | apply subqtype_refl]; auto.
Qed.

(* ===== real/F1 ===== *)

Require Import Fsub.FqMeta.LibLNgen.

(** * Section F1: typing of evaluation contexts -- regularity and inversion *)

Lemma F1_wf_abstractize : forall E t, wf_qua E (abstractize t).
Proof. intros E []; simpl; constructor. Qed.

Lemma F1_wf_env_typ_inv : forall E x T, wf_env (x ~ bind_typ T ++ E) -> wf_qtyp E T.
Proof. intros E x T H. inversion H; subst. assumption. Qed.

Lemma F1_wf_qtyp_inv : forall E P T, wf_qtyp E (qtyp_qtyp P T) -> wf_qua E P /\ wf_typ E T.
Proof. intros E P T H. inversion H; subst. auto. Qed.

Lemma F1_wf_arrow_inv : forall E T1 T2, wf_typ E (typ_arrow T1 T2) -> wf_qtyp E T1 /\ wf_qtyp E T2.
Proof. intros E T1 T2 H. inversion H; subst. auto. Qed.

Lemma F1_wf_sum_inv : forall E T1 T2, wf_typ E (typ_sum T1 T2) -> wf_qtyp E T1 /\ wf_qtyp E T2.
Proof. intros E T1 T2 H. inversion H; subst. auto. Qed.

Lemma F1_wf_pair_inv : forall E T1 T2, wf_typ E (typ_pair T1 T2) -> wf_qtyp E T1 /\ wf_qtyp E T2.
Proof. intros E T1 T2 H. inversion H; subst. auto. Qed.

Ltac F1_s3 := refine (conj _ (conj _ _)).

Lemma ctx_regular : forall E Q c T,
  typing_ctx E Q c T -> wf_env E /\ wf_qua E Q /\ wf_qtyp E T.
Proof.
  intros E Q c T H. induction H.
  - auto.
  - (* abs *)
    destruct IHtyping_ctx as (wE & wQ & wT2).
    destruct (typing_regular _ _ _ _ H0) as (_ & _ & _ & wT1).
    F1_s3; auto.
    constructor; auto. constructor; auto.
  - (* app *)
    destruct IHtyping_ctx as (wE & wQ & wT2).
    destruct (typing_regular _ _ _ _ H1) as (_ & _ & _ & wA).
    apply F1_wf_qtyp_inv in wA as [_ wA]. apply F1_wf_arrow_inv in wA as [wT1 _].
    auto.
  - (* tabs *)
    destruct IHtyping_ctx as (wE & wQ & wT2).
    destruct (sub_regular _ _ _ H0) as (_ & _ & wT1).
    F1_s3; auto.
    constructor; auto.
    econstructor; eauto.
  - (* qabs *)
    destruct IHtyping_ctx as (wE & wQ & wT2).
    destruct (subqual_regular _ _ _ H0) as (_ & _ & wR).
    F1_s3; auto.
    constructor; auto.
    econstructor; eauto.
  - (* let *)
    destruct IHtyping_ctx as (wE & wQ & wT2).
    pick fresh x for L.
    destruct (typing_regular _ _ _ _ (H0 x ltac:(fsetdec))) as (wE' & _).
    F1_s3; auto.
    eapply F1_wf_env_typ_inv; eassumption.
  - (* inl *)
    destruct IHtyping_ctx as (wE & wQ & wT).
    apply F1_wf_qtyp_inv in wT as [_ wT]. apply F1_wf_sum_inv in wT as [? ?].
    auto.
  - (* inr *)
    destruct IHtyping_ctx as (wE & wQ & wT).
    apply F1_wf_qtyp_inv in wT as [_ wT]. apply F1_wf_sum_inv in wT as [? ?].
    auto.
  - (* case *)
    destruct IHtyping_ctx as (wE & wQ & wT).
    pick fresh x for L.
    destruct (typing_regular _ _ _ _ (H1 x ltac:(fsetdec))) as (wE1 & _).
    destruct (typing_regular _ _ _ _ (H2 x ltac:(fsetdec))) as (wE2 & _).
    apply F1_wf_env_typ_inv in wE1. apply F1_wf_env_typ_inv in wE2.
    F1_s3; auto.
    constructor; auto. constructor; auto.
  - (* pair_1 *)
    destruct IHtyping_ctx as (wE & wQ & wT).
    apply F1_wf_qtyp_inv in wT as [_ wT]. apply F1_wf_pair_inv in wT as [? ?].
    auto.
  - (* pair_2 *)
    destruct IHtyping_ctx as (wE & wQ & wT).
    apply F1_wf_qtyp_inv in wT as [_ wT]. apply F1_wf_pair_inv in wT as [? ?].
    auto.
  - (* first *)
    destruct IHtyping_ctx as (wE & wQ & wT).
    F1_s3; auto.
    constructor; auto. constructor; auto.
  - (* second *)
    destruct IHtyping_ctx as (wE & wQ & wT).
    F1_s3; auto.
    constructor; auto. constructor; auto.
  - (* barrier *)
    destruct IHtyping_ctx as (wE & wQ & wT).
    F1_s3; auto. apply F1_wf_abstractize.
  - (* upqual *)
    auto.
  - (* check *)
    destruct IHtyping_ctx as (wE & wQ & wT).
    apply F1_wf_qtyp_inv in wT as [wP wT].
    F1_s3; auto.
    constructor; auto. constructor; auto.
  - (* sub *)
    destruct IHtyping_ctx as (wE & wQ & wT).
    destruct (subqtype_regular _ _ _ H0) as (_ & ? & _). auto.
  - (* subqual *)
    destruct IHtyping_ctx as (wE & wQ & wT).
    destruct (subqual_regular _ _ _ H0) as (_ & ? & _). auto.
Qed.

(** ** Helpers for the inversion lemmas *)

Ltac F1_ex := repeat match goal with |- ex _ => eexists end.

Ltac F1_base :=
  F1_ex; repeat apply conj;
  first [ (apply subqual_refl; assumption)
        | (apply subqtype_refl; assumption)
        | eassumption ].

Ltac F1_reg ctor :=
  let Hr := fresh "Hr" in
  assert (Hr := ctx_regular _ _ _ _ ltac:(eapply ctor; eassumption));
  destruct Hr as (?wE & ?wR & ?wT).

Ltac F1_close :=
  repeat apply conj;
  first [ eassumption | eauto using subqual_trans, subqtype_trans ].

Lemma F1_subqual_abstractize_trans : forall E t s Q,
  wf_env E -> wf_qua E Q -> concretize Q = Some s -> t ≤ s ->
  subqual E (abstractize t) Q.
Proof.
  intros E t s Q wE wQ Hc Hle.
  eapply subqual_trans.
  - apply subqual_abstractize_intro; eauto.
  - eapply concretize_subqual; eauto.
Qed.

Lemma ctx_barrier_compat : forall E R c T,
  typing_ctx E R c T ->
  forall t, subqual E (abstractize t) R -> barrier_compatible c t.
Proof.
  intros E R c T H.
  induction H; intros t0 Hs;
    try (apply barrier_compatible_other;
         [ apply IHtyping_ctx; assumption | intros; discriminate ]).
  - constructor.
  - (* barrier *)
    destruct (ctx_regular _ _ _ _ H) as (wE & wQ & wT).
    apply barrier_compatible_frame.
    + apply IHtyping_ctx.
      eapply subqual_trans; [exact Hs|].
      apply F1_subqual_abstractize_trans with s; auto.
    + eapply subqual_abstractize_inv; eassumption.
  - (* sub *)
    apply IHtyping_ctx; assumption.
  - (* subqual *)
    apply IHtyping_ctx. eapply subqual_trans; eassumption.
Qed.

Lemma ctx_inv_abs : forall E R e1 c T,
  typing_ctx E R (frame_abs e1 :: c) T ->
  exists Q T1 T2,
    subqual E R Q /\
    subqtype E T (qtyp_qtyp Q (typ_arrow T1 T2)) /\
    typing_ctx E Q c T2 /\
    typing E Q e1 T1.
Proof.
  intros E R e1 c T H. remember (frame_abs e1 :: c) as k.
  induction H; try discriminate.
  - inversion Heqk; subst. F1_reg typing_ctx_abs. F1_base.
  - destruct (IHtyping_ctx Heqk) as (Q' & T1 & T2 & H1 & H2 & H3 & H4).
    exists Q', T1, T2. F1_close.
  - destruct (IHtyping_ctx Heqk) as (Q' & T1 & T2 & H1 & H2 & H3 & H4).
    exists Q', T1, T2. F1_close.
Qed.

Lemma ctx_inv_app : forall E R f c T,
  typing_ctx E R (frame_app f :: c) T ->
  exists Q T1 T2,
    subqual E R Q /\
    subqtype E T T1 /\
    typing_ctx E Q c T2 /\
    value f /\
    typing E Q f (qtyp_qtyp Q (typ_arrow T1 T2)).
Proof.
  intros E R f c T H. remember (frame_app f :: c) as k.
  induction H; try discriminate.
  - inversion Heqk; subst. F1_reg typing_ctx_app. F1_base.
  - destruct (IHtyping_ctx Heqk) as (Q' & T1 & T2 & H1 & H2 & H3 & H4 & H5).
    exists Q', T1, T2. F1_close.
  - destruct (IHtyping_ctx Heqk) as (Q' & T1 & T2 & H1 & H2 & H3 & H4 & H5).
    exists Q', T1, T2. F1_close.
Qed.

Lemma ctx_inv_tabs : forall E R V c T,
  typing_ctx E R (frame_tabs V :: c) T ->
  exists Q T1 T2 L,
    subqual E R Q /\
    subqtype E T (qtyp_qtyp Q (typ_all T1 T2)) /\
    typing_ctx E Q c (open_tqt T2 V) /\
    sub E V T1 /\
    (forall X : atom, X `notin` L ->
       wf_qtyp (X ~ bind_sub T1 ++ E) (open_tqt T2 X)).
Proof.
  intros E R V c T H. remember (frame_tabs V :: c) as k.
  induction H; try discriminate.
  - inversion Heqk; subst. F1_reg typing_ctx_tabs. F1_base.
  - destruct (IHtyping_ctx Heqk) as (Q' & T1 & T2 & L' & H1 & H2 & H3 & H4 & H5).
    exists Q', T1, T2, L'. F1_close.
  - destruct (IHtyping_ctx Heqk) as (Q' & T1 & T2 & L' & H1 & H2 & H3 & H4 & H5).
    exists Q', T1, T2, L'. F1_close.
Qed.

Lemma ctx_inv_qabs : forall E R R' c T,
  typing_ctx E R (frame_qabs R' :: c) T ->
  exists Q R1 T2 L,
    subqual E R Q /\
    subqtype E T (qtyp_qtyp Q (typ_qall R1 T2)) /\
    typing_ctx E Q c (open_qqt T2 R') /\
    subqual E R' R1 /\
    (forall X : atom, X `notin` L ->
       wf_qtyp (X ~ bind_qua R1 ++ E) (open_qqt T2 X)).
Proof.
  intros E R R' c T H. remember (frame_qabs R' :: c) as k.
  induction H; try discriminate.
  - inversion Heqk; subst. F1_reg typing_ctx_qabs. F1_base.
  - destruct (IHtyping_ctx Heqk) as (Q' & T1 & T2 & L' & H1 & H2 & H3 & H4 & H5).
    exists Q', T1, T2, L'. F1_close.
  - destruct (IHtyping_ctx Heqk) as (Q' & T1 & T2 & L' & H1 & H2 & H3 & H4 & H5).
    exists Q', T1, T2, L'. F1_close.
Qed.

Lemma ctx_inv_let : forall E R e1 c T,
  typing_ctx E R (frame_let e1 :: c) T ->
  exists Q T1 T2 L,
    subqual E R Q /\
    subqtype E T T1 /\
    typing_ctx E Q c T2 /\
    (forall x : atom, x `notin` L ->
       typing (x ~ bind_typ T1 ++ E) Q (open_ee e1 x) T2).
Proof.
  intros E R e1 c T H. remember (frame_let e1 :: c) as k.
  induction H; try discriminate.
  - inversion Heqk; subst. F1_reg typing_ctx_let. F1_base.
  - destruct (IHtyping_ctx Heqk) as (Q' & T1 & T2 & L' & H1 & H2 & H3 & H4).
    exists Q', T1, T2, L'. F1_close.
  - destruct (IHtyping_ctx Heqk) as (Q' & T1 & T2 & L' & H1 & H2 & H3 & H4).
    exists Q', T1, T2, L'. F1_close.
Qed.

Lemma ctx_inv_inl : forall E R P c T,
  typing_ctx E R (frame_inl P :: c) T ->
  exists Q T1 T2,
    subqual E R Q /\
    subqtype E T T1 /\
    typing_ctx E Q c (qtyp_qtyp P (typ_sum T1 T2)).
Proof.
  intros E R P c T H. remember (frame_inl P :: c) as k.
  induction H; try discriminate.
  - inversion Heqk; subst. F1_reg typing_ctx_inl. F1_base.
  - destruct (IHtyping_ctx Heqk) as (Q' & T1 & T2 & H1 & H2 & H3).
    exists Q', T1, T2. F1_close.
  - destruct (IHtyping_ctx Heqk) as (Q' & T1 & T2 & H1 & H2 & H3).
    exists Q', T1, T2. F1_close.
Qed.

Lemma ctx_inv_inr : forall E R P c T,
  typing_ctx E R (frame_inr P :: c) T ->
  exists Q T1 T2,
    subqual E R Q /\
    subqtype E T T2 /\
    typing_ctx E Q c (qtyp_qtyp P (typ_sum T1 T2)).
Proof.
  intros E R P c T H. remember (frame_inr P :: c) as k.
  induction H; try discriminate.
  - inversion Heqk; subst. F1_reg typing_ctx_inr. F1_base.
  - destruct (IHtyping_ctx Heqk) as (Q' & T1 & T2 & H1 & H2 & H3).
    exists Q', T1, T2. F1_close.
  - destruct (IHtyping_ctx Heqk) as (Q' & T1 & T2 & H1 & H2 & H3).
    exists Q', T1, T2. F1_close.
Qed.

Lemma ctx_inv_case : forall E R e2 e3 c T,
  typing_ctx E R (frame_case e2 e3 :: c) T ->
  exists Q P T1 T2 T' L,
    subqual E R Q /\
    subqtype E T (qtyp_qtyp P (typ_sum T1 T2)) /\
    wf_qua E P /\
    typing_ctx E Q c T' /\
    (forall x : atom, x `notin` L ->
       typing (x ~ bind_typ T1 ++ E) Q (open_ee e2 x) T') /\
    (forall x : atom, x `notin` L ->
       typing (x ~ bind_typ T2 ++ E) Q (open_ee e3 x) T').
Proof.
  intros E R e2 e3 c T H. remember (frame_case e2 e3 :: c) as k.
  induction H; try discriminate.
  - inversion Heqk; subst. destruct (ctx_regular _ _ _ _ (typing_ctx_case _ _ _ _ _ _ _ _ _ _ H H0 H1 H2)) as (wE & wR & wT). F1_base.
  - destruct (IHtyping_ctx Heqk) as (Q' & P & T1 & T2 & T' & L' & H1 & H2 & H3 & H4 & H5 & H6).
    exists Q', P, T1, T2, T', L'. F1_close.
  - destruct (IHtyping_ctx Heqk) as (Q' & P & T1 & T2 & T' & L' & H1 & H2 & H3 & H4 & H5 & H6).
    exists Q', P, T1, T2, T', L'. F1_close.
Qed.

Lemma ctx_inv_pair_1 : forall E R P e c T,
  typing_ctx E R (frame_pair_1 P e :: c) T ->
  exists Q T1 T2,
    subqual E R Q /\
    subqtype E T T1 /\
    wf_qua E P /\
    typing_ctx E Q c (qtyp_qtyp P (typ_pair T1 T2)) /\
    typing E Q e T2.
Proof.
  intros E R P e c T H. remember (frame_pair_1 P e :: c) as k.
  induction H; try discriminate.
  - inversion Heqk; subst. F1_reg typing_ctx_pair_1. F1_base.
  - destruct (IHtyping_ctx Heqk) as (Q' & T1 & T2 & H1 & H2 & H3 & H4 & H5).
    exists Q', T1, T2. F1_close.
  - destruct (IHtyping_ctx Heqk) as (Q' & T1 & T2 & H1 & H2 & H3 & H4 & H5).
    exists Q', T1, T2. F1_close.
Qed.

Lemma ctx_inv_pair_2 : forall E R P v c T,
  typing_ctx E R (frame_pair_2 P v :: c) T ->
  exists Q T1 T2,
    subqual E R Q /\
    subqtype E T T2 /\
    wf_qua E P /\
    typing_ctx E Q c (qtyp_qtyp P (typ_pair T1 T2)) /\
    value v /\
    typing E Q v T1.
Proof.
  intros E R P v c T H. remember (frame_pair_2 P v :: c) as k.
  induction H; try discriminate.
  - inversion Heqk; subst. F1_reg typing_ctx_pair_2. F1_base.
  - destruct (IHtyping_ctx Heqk) as (Q' & T1 & T2 & H1 & H2 & H3 & H4 & H5 & H6).
    exists Q', T1, T2. F1_close.
  - destruct (IHtyping_ctx Heqk) as (Q' & T1 & T2 & H1 & H2 & H3 & H4 & H5 & H6).
    exists Q', T1, T2. F1_close.
Qed.

Lemma ctx_inv_first : forall E R c T,
  typing_ctx E R (frame_first :: c) T ->
  exists Q P T1 T2,
    subqual E R Q /\
    subqtype E T (qtyp_qtyp P (typ_pair T1 T2)) /\
    wf_qua E P /\
    typing_ctx E Q c T1 /\
    wf_qtyp E T2.
Proof.
  intros E R c T H. remember (frame_first :: c) as k.
  induction H; try discriminate.
  - inversion Heqk; subst. F1_reg typing_ctx_first. F1_base.
  - destruct (IHtyping_ctx Heqk) as (Q' & P & T1 & T2 & H1 & H2 & H3 & H4 & H5).
    exists Q', P, T1, T2. F1_close.
  - destruct (IHtyping_ctx Heqk) as (Q' & P & T1 & T2 & H1 & H2 & H3 & H4 & H5).
    exists Q', P, T1, T2. F1_close.
Qed.

Lemma ctx_inv_second : forall E R c T,
  typing_ctx E R (frame_second :: c) T ->
  exists Q P T1 T2,
    subqual E R Q /\
    subqtype E T (qtyp_qtyp P (typ_pair T1 T2)) /\
    wf_qua E P /\
    typing_ctx E Q c T2 /\
    wf_qtyp E T1.
Proof.
  intros E R c T H. remember (frame_second :: c) as k.
  induction H; try discriminate.
  - inversion Heqk; subst. F1_reg typing_ctx_second. F1_base.
  - destruct (IHtyping_ctx Heqk) as (Q' & P & T1 & T2 & H1 & H2 & H3 & H4 & H5).
    exists Q', P, T1, T2. F1_close.
  - destruct (IHtyping_ctx Heqk) as (Q' & P & T1 & T2 & H1 & H2 & H3 & H4 & H5).
    exists Q', P, T1, T2. F1_close.
Qed.

Lemma ctx_inv_barrier : forall E R t c T,
  typing_ctx E R (frame_barrier t :: c) T ->
  exists Q s T',
    subqual E R (abstractize t) /\
    subqtype E T T' /\
    typing_ctx E Q c T' /\
    concretize Q = Some s /\
    t ≤ s.
Proof.
  intros E R t c T H. remember (frame_barrier t :: c) as k.
  induction H; try discriminate.
  - inversion Heqk; subst. F1_reg typing_ctx_barrier. F1_base.
  - destruct (IHtyping_ctx Heqk) as (Q' & s & T' & H1 & H2 & H3 & H4 & H5).
    exists Q', s, T'. F1_close.
  - destruct (IHtyping_ctx Heqk) as (Q' & s & T' & H1 & H2 & H3 & H4 & H5).
    exists Q', s, T'. F1_close.
Qed.

Lemma ctx_inv_upqual : forall E R P c T,
  typing_ctx E R (frame_upqual P :: c) T ->
  exists Q T0,
    subqual E R Q /\
    subqtype E T (qtyp_qtyp P T0) /\
    typing_ctx E Q c (qtyp_qtyp P T0).
Proof.
  intros E R P c T H. remember (frame_upqual P :: c) as k.
  induction H; try discriminate.
  - inversion Heqk; subst. F1_reg typing_ctx_upqual. F1_base.
  - destruct (IHtyping_ctx Heqk) as (Q' & T0 & H1 & H2 & H3).
    exists Q', T0. F1_close.
  - destruct (IHtyping_ctx Heqk) as (Q' & T0 & H1 & H2 & H3).
    exists Q', T0. F1_close.
Qed.

Lemma ctx_inv_check : forall E R P c T,
  typing_ctx E R (frame_check P :: c) T ->
  exists Q P' T0,
    subqual E R Q /\
    wf_qua E P /\
    subqtype E T (qtyp_qtyp (qua_meet P' P) T0) /\
    typing_ctx E Q c (qtyp_qtyp P' T0).
Proof.
  intros E R P c T H. remember (frame_check P :: c) as k.
  induction H; try discriminate.
  - inversion Heqk; subst. F1_reg typing_ctx_check. F1_base.
  - destruct (IHtyping_ctx Heqk) as (Q' & P' & T0 & H1 & H2 & H3 & H4).
    exists Q', P', T0. F1_close.
  - destruct (IHtyping_ctx Heqk) as (Q' & P' & T0 & H1 & H2 & H3 & H4).
    exists Q', P', T0. F1_close.
Qed.

(* ===== real/F2a ===== *)

(** * Section F2a: preservation lemmas, one per step rule *)

Lemma pres_step_barrier : forall E e s k, value e ->
  typing_state E 〈 e | frame_barrier s :: k 〉 ->
  typing_state E 〈 e | k 〉.
Proof.
  intros E e s k Hv Hs. inversion Hs as [? Qx ? ? ? H H0]; subst.
  destruct (ctx_inv_barrier _ _ _ _ _ H0) as (Q' & s' & T' & H1 & H2 & H3 & H4 & H5).
  destruct (ctx_regular _ _ _ _ H3) as (Hw & Hq & _).
  destruct (concretize_subqual _ _ _ Hw Hq H4) as [_ H6].
  assert (Hq' : subqual E Qx Q').
  { eapply subqual_trans; [exact H1|].
    eapply subqual_trans; [|exact H6].
    apply subqual_abstractize_intro; auto. }
  econstructor; [|exact H3].
  eapply typing_sub; [|exact H2].
  eapply typing_subqual; eauto.
Qed.

Lemma pres_step_app_1 : forall E e1 e2 k,
  typing_state E 〈 (exp_app e1 e2) | k 〉 ->
  typing_state E 〈 e1 | frame_abs e2 :: k 〉.
Proof.
  intros E e1 e2 k Hs. inversion Hs as [? Qx ? ? ? H H0]; subst.
  destruct (typing_inv_app _ _ _ _ _ H) as (Q0 & T1 & T2 & H1 & H2 & H3 & H4).
  econstructor; [exact H2|].
  apply typing_ctx_abs; [|exact H3].
  eapply typing_ctx_sub; [|exact H4].
  eapply typing_ctx_subqual; eauto.
Qed.

Lemma pres_step_app_2 : forall E v e2 k, value v ->
  typing_state E 〈 v | frame_abs e2 :: k 〉 ->
  typing_state E 〈 e2 | frame_app v :: k 〉.
Proof.
  intros E v e2 k Hv Hs. inversion Hs as [? Qx ? ? ? H H0]; subst.
  destruct (ctx_inv_abs _ _ _ _ _ H0) as (Q' & T1 & T2 & H1 & H2 & H3 & H4).
  econstructor; [exact H4|].
  eapply typing_ctx_app; [exact H3|exact Hv|].
  eapply typing_sub; [|exact H2].
  eapply typing_subqual; eauto.
Qed.

Lemma pres_step_tapp : forall E e1 T k,
  typing_state E 〈 (exp_tapp e1 T) | k 〉 ->
  typing_state E 〈 e1 | frame_tabs T :: k 〉.
Proof.
  intros E e1 T k Hs. inversion Hs as [? Qx ? ? ? H H0]; subst.
  destruct (typing_inv_tapp _ _ _ _ _ H) as (Q0 & T1 & T2 & H1 & H2 & H3 & H4).
  destruct (typing_regular _ _ _ _ H2) as (_ & _ & _ & Hw).
  inversion Hw; subst. inversion H9; subst.
  econstructor; [exact H2|].
  eapply typing_ctx_tabs; [|exact H3|eauto].
  eapply typing_ctx_sub; [|exact H4].
  eapply typing_ctx_subqual; eauto.
Qed.

Lemma pres_step_qapp : forall E e1 Q k,
  typing_state E 〈 (exp_qapp e1 Q) | k 〉 ->
  typing_state E 〈 e1 | frame_qabs Q :: k 〉.
Proof.
  intros E e1 Q k Hs. inversion Hs as [? Qx ? ? ? H H0]; subst.
  destruct (typing_inv_qapp _ _ _ _ _ H) as (Q0 & Q1 & T2 & H0' & H1 & H2 & H3 & H4).
  subst.
  destruct (typing_regular _ _ _ _ H2) as (_ & _ & _ & Hw).
  inversion Hw; subst. inversion H9; subst.
  econstructor; [exact H2|].
  eapply typing_ctx_qabs; [|exact H3|eauto].
  eapply typing_ctx_sub; [|exact H4].
  eapply typing_ctx_subqual; eauto.
Qed.

Lemma pres_step_let : forall E e1 e2 k,
  typing_state E 〈 (exp_let e1 e2) | k 〉 ->
  typing_state E 〈 e1 | frame_let e2 :: k 〉.
Proof.
  intros E e1 e2 k Hs. inversion Hs as [? Qx ? ? ? H H0]; subst.
  destruct (typing_inv_let _ _ _ _ _ H) as (Q0 & T1 & T2 & L & H1 & H2 & H3 & H4).
  econstructor; [exact H2|].
  eapply typing_ctx_let; [|exact H3].
  eapply typing_ctx_sub; [|exact H4].
  eapply typing_ctx_subqual; eauto.
Qed.

Lemma pres_step_inl : forall E e1 P k,
  typing_state E 〈 (exp_inl P e1) | k 〉 ->
  typing_state E 〈 e1 | frame_inl P :: k 〉.
Proof.
  intros E e1 P k Hs. inversion Hs as [? Qx ? ? ? H H0]; subst.
  destruct (typing_inv_inl _ _ _ _ _ H) as (Q0 & T1 & T2 & H1 & H2 & H3 & H4 & H5).
  econstructor; [exact H3|].
  eapply typing_ctx_inl.
  eapply typing_ctx_sub; [|exact H5].
  eapply typing_ctx_subqual; eauto.
Qed.

Lemma pres_step_inr : forall E e1 k P,
  typing_state E 〈 (exp_inr P e1) | k 〉 ->
  typing_state E 〈 e1 | frame_inr P :: k 〉.
Proof.
  intros E e1 k P Hs. inversion Hs as [? Qx ? ? ? H H0]; subst.
  destruct (typing_inv_inr _ _ _ _ _ H) as (Q0 & T1 & T2 & H1 & H2 & H3 & H4 & H5).
  econstructor; [exact H3|].
  eapply typing_ctx_inr.
  eapply typing_ctx_sub; [|exact H5].
  eapply typing_ctx_subqual; eauto.
Qed.

Lemma pres_step_case : forall E e1 e2 e3 k,
  typing_state E 〈 (exp_case e1 e2 e3) | k 〉 ->
  typing_state E 〈 e1 | frame_case e2 e3 :: k 〉.
Proof.
  intros E e1 e2 e3 k Hs. inversion Hs as [? Qx ? ? ? H H0]; subst.
  destruct (typing_inv_case _ _ _ _ _ _ H) as (Q0 & P & T1 & T2 & T' & L & H1 & H2 & H3 & H4 & H5).
  destruct (typing_regular _ _ _ _ H2) as (_ & _ & _ & Hw).
  inversion Hw; subst.
  econstructor; [exact H2|].
  eapply typing_ctx_case; [assumption| |exact H3|exact H4].
  eapply typing_ctx_sub; [|exact H5].
  eapply typing_ctx_subqual; eauto.
Qed.

Lemma pres_step_pair_1 : forall E P e1 e2 k,
  typing_state E 〈 (exp_pair P e1 e2) | k 〉 ->
  typing_state E 〈 e1 | frame_pair_1 P e2 :: k 〉.
Proof.
  intros E P e1 e2 k Hs. inversion Hs as [? Qx ? ? ? H H0]; subst.
  destruct (typing_inv_pair _ _ _ _ _ _ H) as (Q0 & T1 & T2 & H1 & H2 & H3 & H4 & H5).
  econstructor; [exact H3|].
  eapply typing_ctx_pair_1; [exact H2| |exact H4].
  eapply typing_ctx_sub; [|exact H5].
  eapply typing_ctx_subqual; eauto.
Qed.

Lemma pres_step_pair_2 : forall E P v e2 k, value v ->
  typing_state E 〈 v | frame_pair_1 P e2 :: k 〉 ->
  typing_state E 〈 e2 | frame_pair_2 P v :: k 〉.
Proof.
  intros E P v e2 k Hv Hs. inversion Hs as [? Qx ? ? ? H H0]; subst.
  destruct (ctx_inv_pair_1 _ _ _ _ _ _ H0) as (Q' & T1 & T2 & H1 & H2 & H3 & H4 & H5).
  econstructor; [exact H5|].
  eapply typing_ctx_pair_2; [exact H3|exact H4|exact Hv|].
  eapply typing_sub; [|exact H2].
  eapply typing_subqual; eauto.
Qed.

Lemma pres_step_first : forall E e1 k,
  typing_state E 〈 (exp_first e1) | k 〉 ->
  typing_state E 〈 e1 | frame_first :: k 〉.
Proof.
  intros E e1 k Hs. inversion Hs as [? Qx ? ? ? H H0]; subst.
  destruct (typing_inv_first _ _ _ _ H) as (Q0 & P & T1 & T2 & H1 & H2 & H3).
  destruct (typing_regular _ _ _ _ H2) as (_ & _ & _ & Hw).
  inversion Hw; subst. inversion H8; subst.
  econstructor; [exact H2|].
  eapply typing_ctx_first; [assumption| |assumption].
  eapply typing_ctx_sub; [|exact H3].
  eapply typing_ctx_subqual; eauto.
Qed.

Lemma pres_step_second : forall E e1 k,
  typing_state E 〈 (exp_second e1) | k 〉 ->
  typing_state E 〈 e1 | frame_second :: k 〉.
Proof.
  intros E e1 k Hs. inversion Hs as [? Qx ? ? ? H H0]; subst.
  destruct (typing_inv_second _ _ _ _ H) as (Q0 & P & T1 & T2 & H1 & H2 & H3).
  destruct (typing_regular _ _ _ _ H2) as (_ & _ & _ & Hw).
  inversion Hw; subst. inversion H8; subst.
  econstructor; [exact H2|].
  eapply typing_ctx_second; [assumption| |assumption].
  eapply typing_ctx_sub; [|exact H3].
  eapply typing_ctx_subqual; eauto.
Qed.

(* ===== real/F2b ===== *)

(** * Section F2b: preservation lemmas, one per step rule *)

(** ** helpers *)

Lemma F2b_inv_arrow : forall E Q1 Q2 A B C D,
  subqtype E (qtyp_qtyp Q1 (typ_arrow A B)) (qtyp_qtyp Q2 (typ_arrow C D)) ->
  subqual E Q1 Q2 /\ subqtype E C A /\ subqtype E B D.
Proof.
  intros. inversion H; subst. inversion H6; subst. auto.
Qed.

Lemma F2b_inv_all : forall E Q1 Q2 A B C D,
  subqtype E (qtyp_qtyp Q1 (typ_all A B)) (qtyp_qtyp Q2 (typ_all C D)) ->
  subqual E Q1 Q2 /\ exists L, sub E C A /\
    (forall X : atom, X `notin` L ->
      subqtype (X ~ bind_sub C ++ E) (open_tqt B X) (open_tqt D X)).
Proof.
  intros. inversion H; subst. inversion H6; subst. split; auto. eauto.
Qed.

Lemma F2b_inv_qall : forall E Q1 Q2 A B C D,
  subqtype E (qtyp_qtyp Q1 (typ_qall A B)) (qtyp_qtyp Q2 (typ_qall C D)) ->
  subqual E Q1 Q2 /\ exists L, subqual E C A /\
    (forall X : atom, X `notin` L ->
      subqtype (X ~ bind_qua C ++ E) (open_qqt B X) (open_qqt D X)).
Proof.
  intros. inversion H; subst. inversion H6; subst. split; auto. eauto.
Qed.

Lemma F2b_inv_sum : forall E Q1 Q2 A B C D,
  subqtype E (qtyp_qtyp Q1 (typ_sum A B)) (qtyp_qtyp Q2 (typ_sum C D)) ->
  subqual E Q1 Q2 /\ subqtype E A C /\ subqtype E B D.
Proof.
  intros. inversion H; subst. inversion H6; subst. auto.
Qed.

Lemma F2b_inv_pair : forall E Q1 Q2 A B C D,
  subqtype E (qtyp_qtyp Q1 (typ_pair A B)) (qtyp_qtyp Q2 (typ_pair C D)) ->
  subqual E Q1 Q2 /\ subqtype E A C /\ subqtype E B D.
Proof.
  intros. inversion H; subst. inversion H6; subst. auto.
Qed.

(** a value typed at some qualifier, subsumed in type, retyped at any wf qualifier *)
Lemma F2b_val : forall E R v T Q T',
  value v -> typing E R v T -> subqtype E T T' -> wf_qua E Q ->
  typing E Q v T'.
Proof.
  intros E R v T Q T' Hv Ht Hs Hq.
  pose proof (typing_regular _ _ _ _ Ht) as [Henv _].
  eapply typing_subqual with (Q := qua_bot).
  - eapply typing_sub; [ eapply value_typing_bot; eauto | eauto ].
  - apply subqual_bot; auto.
Qed.

Lemma F2b_val_bot : forall E R v T T',
  value v -> typing E R v T -> subqtype E T T' -> typing E qua_bot v T'.
Proof.
  intros. eapply typing_sub; [ eapply value_typing_bot; eauto | eauto ].
Qed.

Lemma F2b_wf_sum : forall E P A B,
  wf_qtyp E (qtyp_qtyp P (typ_sum A B)) -> wf_qua E P /\ wf_qtyp E A /\ wf_qtyp E B.
Proof.
  intros. inversion H; subst. inversion H4; subst. auto.
Qed.

Lemma F2b_concretize_abs : forall t, concretize (abstractize t) = Some t.
Proof. destruct t; reflexivity. Qed.

Lemma F2b_refl_cqua : forall t : concrete_qua, t ≤ t.
Proof. intros. constructor. Qed.

(** Entering a barrier. *)
Lemma F2b_barrier : forall E Qa Q t c T e T0,
  concretize Qa = Some t ->
  subqual E Qa Q ->
  typing_ctx E Q c T ->
  typing E Qa e T0 ->
  subqtype E T0 T ->
  typing_state E 〈 e | frame_barrier t :: c 〉.
Proof.
  intros E Qa Q t c T e T0 Hc Hq Hctx Hty Hs.
  pose proof (typing_regular _ _ _ _ Hty) as [Henv [Hwf _]].
  destruct (concretize_subqual E Qa t Henv Hwf Hc) as [H1 H2].
  econstructor.
  - eapply typing_subqual; [ eapply typing_sub; [ exact Hty | exact Hs ] | exact H1 ].
  - eapply typing_ctx_barrier with (s := t).
    + eapply typing_ctx_subqual; [ exact Hctx | eapply subqual_trans; [ exact H2 | exact Hq ] ].
    + apply F2b_concretize_abs.
    + apply F2b_refl_cqua.
Qed.

Lemma pres_step_app_abs : forall E Q V e1 e2 t k, value e2 -> concretize Q = Some t -> barrier_compatible k t ->
  typing_state E 〈 e2 | frame_app (exp_abs Q V e1) :: k 〉 ->
  typing_state E 〈 (open_ee e1 e2) | frame_barrier t :: k 〉.
Proof.
  intros E Q V e1 e2 t k Hv Hc Hb Ht.
  inversion Ht as [Es Qs es cs Ts H H0]; subst.
  destruct (ctx_inv_app _ _ _ _ _ H0) as (Q' & T1 & T2 & Hq & Hs & Hk & _ & Habs).
  destruct (typing_inv_abs _ _ _ _ _ _ Habs) as (T1' & L & Hbody & Hsub).
  destruct (F2b_inv_arrow _ _ _ _ _ _ _ Hsub) as (Hqa & Hs1 & Hs2).
  eapply F2b_barrier; [ exact Hc | exact Hqa | exact Hk | | exact Hs2 ].
  eapply typing_open_ee; [ exact Hbody | ].
  eapply F2b_val_bot; [ exact Hv | exact H | ].
  eapply subqtype_trans; eauto.
Qed.

Lemma pres_step_app_tabs : forall E P T e1 V t k, type V -> concretize P = Some t -> barrier_compatible k t ->
  typing_state E 〈 (exp_tabs P T e1) | frame_tabs V :: k 〉 ->
  typing_state E 〈 (open_te e1 V) | frame_barrier t :: k 〉.
Proof.
  intros E P T e1 V t k Hv Hc Hb Ht.
  inversion Ht as [Es Qs es cs Ts H H0]; subst.
  destruct (ctx_inv_tabs _ _ _ _ _ H0) as (Q' & T1 & T2 & L & Hq & Hs & Hk & HV & _).
  destruct (typing_inv_tabs _ _ _ _ _ _ H) as (T1' & L' & Hbody & Hsub).
  pose proof (subqtype_trans _ _ _ _ Hsub Hs) as Hsub2.
  destruct (F2b_inv_all _ _ _ _ _ _ _ Hsub2) as (Hqa & L'' & HT & Hs2).
  assert (HVT : sub E V T) by (eapply sub_trans; eauto).
  eapply F2b_barrier; [ exact Hc | exact Hqa | exact Hk | | ].
  - eapply typing_open_te; [ exact Hbody | exact HVT ].
  - eapply subqtype_open_tqt; eauto.
Qed.

Lemma pres_step_app_qabs : forall E P Q e1 R t k, qual R -> concretize P = Some t -> barrier_compatible k t ->
  typing_state E 〈 (exp_qabs P Q e1) | frame_qabs R :: k 〉 ->
  typing_state E 〈 (open_qe e1 R) | frame_barrier t :: k 〉.
Proof.
  intros E P Q e1 R t k Hv Hc Hb Ht.
  inversion Ht as [Es Qs es cs Ts H H0]; subst.
  destruct (ctx_inv_qabs _ _ _ _ _ H0) as (Q' & R1 & T2 & L & Hq & Hs & Hk & HR & _).
  destruct (typing_inv_qabs _ _ _ _ _ _ H) as (T1' & L' & Hwf & Hbody & Hsub).
  pose proof (subqtype_trans _ _ _ _ Hsub Hs) as Hsub2.
  destruct (F2b_inv_qall _ _ _ _ _ _ _ Hsub2) as (Hqa & L'' & HT & Hs2).
  assert (HRQ : subqual E R Q) by (eapply subqual_trans; eauto).
  eapply F2b_barrier; [ exact Hc | exact Hqa | exact Hk | | ].
  - eapply typing_open_qe; [ exact Hwf | exact Hbody | exact HRQ ].
  - eapply subqtype_open_qqt; eauto.
Qed.

Lemma pres_step_let_value : forall E v1 e2 k, value v1 ->
  typing_state E 〈 v1 | frame_let e2 :: k 〉 ->
  typing_state E 〈 (open_ee e2 v1) | k 〉.
Proof.
  intros E v1 e2 k Hv Ht.
  inversion Ht as [Es Qs es cs Ts H H0]; subst.
  destruct (ctx_inv_let _ _ _ _ _ H0) as (Q & T1 & T2 & L & Hq & Hs & Hk & Hbody).
  econstructor; [ | exact Hk ].
  eapply typing_open_ee; [ exact Hbody | ].
  eapply F2b_val_bot; eauto.
Qed.

Lemma pres_step_case_inl : forall E P v1 e2 e3 k, value v1 ->
  typing_state E 〈 (exp_inl P v1) | frame_case e2 e3 :: k 〉 ->
  typing_state E 〈 (open_ee e2 v1) | k 〉.
Proof.
  intros E P v1 e2 e3 k Hv Ht.
  inversion Ht as [Es Qs es cs Ts H H0]; subst.
  destruct (ctx_inv_case _ _ _ _ _ _ H0) as (Q & P' & T1 & T2 & T' & L & Hq & Hs & _ & Hk & Hb2 & Hb3).
  destruct (typing_inv_inl _ _ _ _ _ H) as (Q0 & U1 & U2 & _ & _ & Hv1 & _ & Hsub).
  pose proof (subqtype_trans _ _ _ _ Hsub Hs) as Hsub2.
  destruct (F2b_inv_sum _ _ _ _ _ _ _ Hsub2) as (_ & Hs1 & _).
  econstructor; [ | exact Hk ].
  eapply typing_open_ee; [ exact Hb2 | ].
  eapply F2b_val_bot; eauto.
Qed.

Lemma pres_step_case_inr : forall E P v1 e2 e3 k, value v1 ->
  typing_state E 〈 (exp_inr P v1) | frame_case e2 e3 :: k 〉 ->
  typing_state E 〈 (open_ee e3 v1) | k 〉.
Proof.
  intros E P v1 e2 e3 k Hv Ht.
  inversion Ht as [Es Qs es cs Ts H H0]; subst.
  destruct (ctx_inv_case _ _ _ _ _ _ H0) as (Q & P' & T1 & T2 & T' & L & Hq & Hs & _ & Hk & Hb2 & Hb3).
  destruct (typing_inv_inr _ _ _ _ _ H) as (Q0 & U1 & U2 & _ & _ & Hv1 & _ & Hsub).
  pose proof (subqtype_trans _ _ _ _ Hsub Hs) as Hsub2.
  destruct (F2b_inv_sum _ _ _ _ _ _ _ Hsub2) as (_ & _ & Hs1).
  econstructor; [ | exact Hk ].
  eapply typing_open_ee; [ exact Hb3 | ].
  eapply F2b_val_bot; eauto.
Qed.

Lemma pres_step_first_pair : forall E P v1 v2 k, value v1 -> value v2 ->
  typing_state E 〈 (exp_pair P v1 v2) | frame_first :: k 〉 ->
  typing_state E 〈 v1 | k 〉.
Proof.
  intros E P v1 v2 k Hv1 Hv2 Ht.
  inversion Ht as [Es Qs es cs Ts H H0]; subst.
  destruct (ctx_inv_first _ _ _ _ H0) as (Q & P' & T1 & T2 & Hq & Hs & _ & Hk & _).
  destruct (typing_inv_pair _ _ _ _ _ _ H) as (Q0 & U1 & U2 & _ & _ & Hu1 & Hu2 & Hsub).
  pose proof (subqtype_trans _ _ _ _ Hsub Hs) as Hsub2.
  destruct (F2b_inv_pair _ _ _ _ _ _ _ Hsub2) as (_ & Hs1 & _).
  pose proof (ctx_regular _ _ _ _ Hk) as (_ & Hwq & _).
  econstructor; [ | exact Hk ].
  eapply F2b_val; eauto.
Qed.

Lemma pres_step_second_pair : forall E P v1 v2 k, value v1 -> value v2 ->
  typing_state E 〈 (exp_pair P v1 v2) | frame_second :: k 〉 ->
  typing_state E 〈 v2 | k 〉.
Proof.
  intros E P v1 v2 k Hv1 Hv2 Ht.
  inversion Ht as [Es Qs es cs Ts H H0]; subst.
  destruct (ctx_inv_second _ _ _ _ H0) as (Q & P' & T1 & T2 & Hq & Hs & _ & Hk & _).
  destruct (typing_inv_pair _ _ _ _ _ _ H) as (Q0 & U1 & U2 & _ & _ & Hu1 & Hu2 & Hsub).
  pose proof (subqtype_trans _ _ _ _ Hsub Hs) as Hsub2.
  destruct (F2b_inv_pair _ _ _ _ _ _ _ Hsub2) as (_ & _ & Hs1).
  pose proof (ctx_regular _ _ _ _ Hk) as (_ & Hwq & _).
  econstructor; [ | exact Hk ].
  eapply F2b_val; eauto.
Qed.

Lemma pres_step_make_inl : forall E P v1 k, value v1 ->
  typing_state E 〈 v1 | frame_inl P :: k 〉 ->
  typing_state E 〈 (exp_inl P v1) | k 〉.
Proof.
  intros E P v1 k Hv Ht.
  inversion Ht as [Es Qs es cs Ts H H0]; subst.
  destruct (ctx_inv_inl _ _ _ _ _ H0) as (Q & T1 & T2 & Hq & Hs & Hk).
  pose proof (ctx_regular _ _ _ _ Hk) as (_ & Hwq & Hwt).
  apply F2b_wf_sum in Hwt; destruct Hwt as (HwP & HwA & HwB).
  econstructor; [ | exact Hk ].
  apply typing_inl; auto.
  eapply F2b_val; eauto.
Qed.

Lemma pres_step_make_inr : forall E P v1 k, value v1 ->
  typing_state E 〈 v1 | frame_inr P :: k 〉 ->
  typing_state E 〈 (exp_inr P v1) | k 〉.
Proof.
  intros E P v1 k Hv Ht.
  inversion Ht as [Es Qs es cs Ts H H0]; subst.
  destruct (ctx_inv_inr _ _ _ _ _ H0) as (Q & T1 & T2 & Hq & Hs & Hk).
  pose proof (ctx_regular _ _ _ _ Hk) as (_ & Hwq & Hwt).
  apply F2b_wf_sum in Hwt; destruct Hwt as (HwP & HwA & HwB).
  econstructor; [ | exact Hk ].
  apply typing_inr; auto.
  eapply F2b_val; eauto.
Qed.

Lemma pres_step_make_pair : forall E P v1 v2 k, value v2 -> value v1 ->
  typing_state E 〈 v2 | frame_pair_2 P v1 :: k 〉 ->
  typing_state E 〈 (exp_pair P v1 v2) | k 〉.
Proof.
  intros E P v1 v2 k Hv2 Hv1 Ht.
  inversion Ht as [Es Qs es cs Ts H H0]; subst.
  destruct (ctx_inv_pair_2 _ _ _ _ _ _ H0) as (Q & T1 & T2 & Hq & Hs & Hwp & Hk & _ & Hu1).
  econstructor; [ | exact Hk ].
  apply typing_pair; auto.
  eapply F2b_val; eauto.
  pose proof (ctx_regular _ _ _ _ Hk) as (_ & Hwq & _). auto.
Qed.

(* ===== real/F2c ===== *)

(** * Section F2c: preservation lemmas, one per step rule *)

Lemma F2c_wf_qtyp_inv : forall E Q T, wf_qtyp E (qtyp_qtyp Q T) -> wf_qua E Q /\ wf_typ E T.
Proof. intros. inversion H; subst. auto. Qed.

Lemma F2c_sq_inv : forall E Q1 T1 Q2 T2,
  subqtype E (qtyp_qtyp Q1 T1) (qtyp_qtyp Q2 T2) -> subqual E Q1 Q2 /\ sub E T1 T2.
Proof. intros. inversion H; subst. auto. Qed.

(** finishing lemma for the upqual value rules *)
Lemma F2c_up_fin : forall E R Q' e c P T0 T1,
  typing E R e (qtyp_qtyp P T1) -> sub E T1 T0 -> subqual E R Q' ->
  typing_ctx E Q' c (qtyp_qtyp P T0) -> typing_state E 〈 e | c 〉.
Proof.
  intros E R Q' e c P T0 T1 Ht Hs Hr Hc.
  destruct (typing_regular _ _ _ _ Ht) as [Hwe [_ [_ Hw]]].
  apply F2c_wf_qtyp_inv in Hw as [Hwq _].
  apply typing_step with (Q := Q') (T := qtyp_qtyp P T0); [|exact Hc].
  eapply typing_subqual; [|exact Hr].
  eapply typing_sub; [exact Ht|].
  apply sub_qtyp_qtyp; [apply subqual_refl; auto | exact Hs].
Qed.

Lemma F2c_check_gen : forall E P e k,
  typing_state E 〈 e | frame_check P :: k 〉 -> typing_state E 〈 e | k 〉.
Proof.
  intros E P e k H. inversion H as [E0 R e0 c T Ht Hc]; subst.
  destruct (ctx_inv_check _ _ _ _ _ Hc) as [Q' [P' [T0 [HR [HP [HT Hc']]]]]].
  destruct (ctx_regular _ _ _ _ Hc') as [Hwe [Hwq Hwt]].
  apply F2c_wf_qtyp_inv in Hwt as [HwP' HwT0].
  apply typing_step with (Q := Q') (T := qtyp_qtyp P' T0); [|exact Hc'].
  eapply typing_sub with (S := T); [eapply typing_subqual; [exact Ht | exact HR] |].
  eapply subqtype_trans; [exact HT|].
  apply sub_qtyp_qtyp; [apply subqual_meet_eliml; [apply subqual_refl; auto | exact HP]
                       | apply sub_refl; auto].
Qed.

Lemma pres_step_upqual_1 : forall E P e1 k,
  typing_state E 〈 (exp_upqual P e1) | k 〉 ->
  typing_state E 〈 e1 | (frame_upqual P :: k) 〉.
Proof.
  intros E P e1 k H. inversion H as [E0 R e0 c T Ht Hc]; subst.
  destruct (typing_inv_upqual _ _ _ _ _ Ht) as [Q0 [Qq [T1 [H0 [H1 [H2 H3]]]]]].
  destruct (typing_regular _ _ _ _ H1) as [Hwe [_ [_ Hw]]].
  apply F2c_wf_qtyp_inv in Hw as [Hwq Hwt].
  apply typing_step with (Q := Q0) (T := qtyp_qtyp Qq T1); [exact H1|].
  eapply typing_ctx_sub with (T := qtyp_qtyp P T1).
  - apply typing_ctx_upqual.
    eapply typing_ctx_subqual; [|exact H0].
    eapply typing_ctx_sub; [exact Hc | exact H3].
  - apply sub_qtyp_qtyp; [exact H2 | apply sub_refl; auto].
Qed.

Lemma pres_step_upqual_abs : forall E P Q cP cQ V e1 k, concretize P = Some cP -> concretize Q = Some cQ -> cQ ≤ cP ->
  typing_state E 〈 (exp_abs Q V e1) | frame_upqual P :: k 〉 ->
  typing_state E 〈 (exp_abs P V e1) | k 〉.
Proof.
  intros E P Q cP cQ V e1 k _ _ _ H. inversion H as [E0 R e0 c T Ht Hc]; subst.
  destruct (ctx_inv_upqual _ _ _ _ _ Hc) as [Q' [T0 [HR [HT Hc']]]].
  destruct (typing_inv_abs _ _ _ _ _ _ Ht) as [T1 [L [Hb Hs]]].
  destruct (F2c_sq_inv _ _ _ _ _ (subqtype_trans _ _ _ _ Hs HT)) as [Hq Hsub].
  destruct (ctx_regular _ _ _ _ Hc') as [Hwe [Hwq _]].
  eapply F2c_up_fin with (R := qua_bot) (Q' := Q') (T1 := typ_arrow V T1); [| exact Hsub | | exact Hc'].
  - eapply typing_abs with (L := L). intros x Hx.
    pose proof (Hb x Hx) as Hbx.
    destruct (typing_regular _ _ _ _ Hbx) as [Hwe' _].
    eapply typing_subqual; [exact Hbx|].
    exact (subqual_weakening E nil (x ~ bind_typ V) _ _ Hq Hwe').
  - apply subqual_bot; auto.
Qed.

Lemma pres_step_upqual_tabs : forall E P Q cP cQ V e1 k, concretize P = Some cP -> concretize Q = Some cQ -> cQ ≤ cP ->
  typing_state E 〈 (exp_tabs Q V e1) | frame_upqual P :: k 〉 ->
  typing_state E 〈 (exp_tabs P V e1) | k 〉.
Proof.
  intros E P Q cP cQ V e1 k _ _ _ H. inversion H as [E0 R e0 c T Ht Hc]; subst.
  destruct (ctx_inv_upqual _ _ _ _ _ Hc) as [Q' [T0 [HR [HT Hc']]]].
  destruct (typing_inv_tabs _ _ _ _ _ _ Ht) as [T1 [L [Hb Hs]]].
  destruct (F2c_sq_inv _ _ _ _ _ (subqtype_trans _ _ _ _ Hs HT)) as [Hq Hsub].
  destruct (ctx_regular _ _ _ _ Hc') as [Hwe [Hwq _]].
  eapply F2c_up_fin with (R := qua_bot) (Q' := Q') (T1 := typ_all V T1); [| exact Hsub | | exact Hc'].
  - eapply typing_tabs with (L := L). intros x Hx.
    pose proof (Hb x Hx) as Hbx.
    destruct (typing_regular _ _ _ _ Hbx) as [Hwe' _].
    eapply typing_subqual; [exact Hbx|].
    exact (subqual_weakening E nil (x ~ bind_sub V) _ _ Hq Hwe').
  - apply subqual_bot; auto.
Qed.

Lemma pres_step_upqual_qabs : forall E P Q cP cQ V e1 k, concretize P = Some cP -> concretize Q = Some cQ -> cQ ≤ cP ->
  typing_state E 〈 (exp_qabs Q V e1) | frame_upqual P :: k 〉 ->
  typing_state E 〈 (exp_qabs P V e1) | k 〉.
Proof.
  intros E P Q cP cQ V e1 k _ _ _ H. inversion H as [E0 R e0 c T Ht Hc]; subst.
  destruct (ctx_inv_upqual _ _ _ _ _ Hc) as [Q' [T0 [HR [HT Hc']]]].
  destruct (typing_inv_qabs _ _ _ _ _ _ Ht) as [T1 [L [Hwa [Hb Hs]]]].
  destruct (F2c_sq_inv _ _ _ _ _ (subqtype_trans _ _ _ _ Hs HT)) as [Hq Hsub].
  destruct (ctx_regular _ _ _ _ Hc') as [Hwe [Hwq _]].
  destruct (subqual_regular _ _ _ Hq) as [_ [_ HwP]].
  eapply F2c_up_fin with (R := qua_bot) (Q' := Q') (T1 := typ_qall V T1); [| exact Hsub | | exact Hc'].
  - eapply typing_qabs with (L := L); [exact HwP|]. intros x Hx.
    pose proof (Hb x Hx) as Hbx.
    destruct (typing_regular _ _ _ _ Hbx) as [Hwe' _].
    eapply typing_subqual; [exact Hbx|].
    exact (subqual_weakening E nil (x ~ bind_qua V) _ _ Hq Hwe').
  - apply subqual_bot; auto.
Qed.

Lemma pres_step_upqual_inl : forall E P Q cP cQ v1 k, value v1 -> concretize P = Some cP -> concretize Q = Some cQ -> cQ ≤ cP ->
  typing_state E 〈 (exp_inl Q v1) | frame_upqual P :: k 〉 ->
  typing_state E 〈 (exp_inl P v1) | k 〉.
Proof.
  intros E P Q cP cQ v1 k _ _ _ _ H. inversion H as [E0 R e0 c T Ht Hc]; subst.
  destruct (ctx_inv_upqual _ _ _ _ _ Hc) as [Q' [T0 [HR [HT Hc']]]].
  destruct (typing_inv_inl _ _ _ _ _ Ht) as [Q1 [T1 [T2 [H1 [Hwa [Hv [Hw2 Hs]]]]]]].
  destruct (F2c_sq_inv _ _ _ _ _ (subqtype_trans _ _ _ _ Hs HT)) as [Hq Hsub].
  destruct (subqual_regular _ _ _ Hq) as [_ [_ HwP]].
  eapply F2c_up_fin with (R := Q1) (Q' := Q') (T1 := typ_sum T1 T2); [| exact Hsub | | exact Hc'].
  - eapply typing_inl; eauto.
  - eapply subqual_trans; eauto.
Qed.

Lemma pres_step_upqual_inr : forall E P Q cP cQ v1 k, value v1 -> concretize P = Some cP -> concretize Q = Some cQ -> cQ ≤ cP ->
  typing_state E 〈 (exp_inr Q v1) | frame_upqual P :: k 〉 ->
  typing_state E 〈 (exp_inr P v1) | k 〉.
Proof.
  intros E P Q cP cQ v1 k _ _ _ _ H. inversion H as [E0 R e0 c T Ht Hc]; subst.
  destruct (ctx_inv_upqual _ _ _ _ _ Hc) as [Q' [T0 [HR [HT Hc']]]].
  destruct (typing_inv_inr _ _ _ _ _ Ht) as [Q1 [T1 [T2 [H1 [Hwa [Hv [Hw2 Hs]]]]]]].
  destruct (F2c_sq_inv _ _ _ _ _ (subqtype_trans _ _ _ _ Hs HT)) as [Hq Hsub].
  destruct (subqual_regular _ _ _ Hq) as [_ [_ HwP]].
  eapply F2c_up_fin with (R := Q1) (Q' := Q') (T1 := typ_sum T1 T2); [| exact Hsub | | exact Hc'].
  - eapply typing_inr; eauto.
  - eapply subqual_trans; eauto.
Qed.

Lemma pres_step_upqual_pair : forall E P Q cP cQ v1 v2 k, value v1 -> value v2 -> cQ ≤ cP -> concretize P = Some cP -> concretize Q = Some cQ ->
  typing_state E 〈 (exp_pair Q v1 v2) | frame_upqual P :: k 〉 ->
  typing_state E 〈 (exp_pair P v1 v2) | k 〉.
Proof.
  intros E P Q cP cQ v1 v2 k _ _ _ _ _ H. inversion H as [E0 R e0 c T Ht Hc]; subst.
  destruct (ctx_inv_upqual _ _ _ _ _ Hc) as [Q' [T0 [HR [HT Hc']]]].
  destruct (typing_inv_pair _ _ _ _ _ _ Ht) as [Q1 [T1 [T2 [H1 [Hwa [Hv1 [Hv2 Hs]]]]]]].
  destruct (F2c_sq_inv _ _ _ _ _ (subqtype_trans _ _ _ _ Hs HT)) as [Hq Hsub].
  destruct (subqual_regular _ _ _ Hq) as [_ [_ HwP]].
  eapply F2c_up_fin with (R := Q1) (Q' := Q') (T1 := typ_pair T1 T2); [| exact Hsub | | exact Hc'].
  - eapply typing_pair; eauto.
  - eapply subqual_trans; eauto.
Qed.

Lemma pres_step_check_1 : forall E P e1 k,
  typing_state E 〈 (exp_check P e1) | k 〉 ->
  typing_state E 〈 e1 | (frame_check P :: k) 〉.
Proof.
  intros E P e1 k H. inversion H as [E0 R e0 c T Ht Hc]; subst.
  destruct (typing_inv_check _ _ _ _ _ Ht) as [Q0 [Qq [T1 [H0 [H1 [H2 H3]]]]]].
  destruct (typing_regular _ _ _ _ H1) as [Hwe [_ [_ Hw]]].
  apply F2c_wf_qtyp_inv in Hw as [Hwq Hwt].
  destruct (subqual_regular _ _ _ H2) as [_ [_ HwP]].
  apply typing_step with (Q := Q0) (T := qtyp_qtyp Qq T1); [exact H1|].
  eapply typing_ctx_sub with (T := qtyp_qtyp (qua_meet Qq P) T1).
  - apply typing_ctx_check; [exact HwP|].
    eapply typing_ctx_subqual; [|exact H0].
    eapply typing_ctx_sub; [exact Hc | exact H3].
  - apply sub_qtyp_qtyp; [apply subqual_meet_intro; [apply subqual_refl; auto | exact H2]
                         | apply sub_refl; auto].
Qed.

Lemma pres_step_check_abs : forall E P Q cP cQ V e1 k, concretize P = Some cP -> concretize Q = Some cQ -> cQ ≤ cP ->
  typing_state E 〈 (exp_abs Q V e1) | frame_check P :: k 〉 ->
  typing_state E 〈 (exp_abs Q V e1) | k 〉.
Proof. intros; eapply F2c_check_gen; eauto. Qed.

Lemma pres_step_check_tabs : forall E P Q cP cQ V e1 k, concretize P = Some cP -> concretize Q = Some cQ -> cQ ≤ cP ->
  typing_state E 〈 (exp_tabs Q V e1) | frame_check P :: k 〉 ->
  typing_state E 〈 (exp_tabs Q V e1) | k 〉.
Proof. intros; eapply F2c_check_gen; eauto. Qed.

Lemma pres_step_check_qabs : forall E P Q cP cQ V e1 k, concretize P = Some cP -> concretize Q = Some cQ -> cQ ≤ cP ->
  typing_state E 〈 (exp_qabs Q V e1) | frame_check P :: k 〉 ->
  typing_state E 〈 (exp_qabs Q V e1) | k 〉.
Proof. intros; eapply F2c_check_gen; eauto. Qed.

Lemma pres_step_check_inl : forall E P Q cP cQ v1 k, value v1 -> concretize P = Some cP -> concretize Q = Some cQ -> cQ ≤ cP ->
  typing_state E 〈 (exp_inl Q v1) | frame_check P :: k 〉 ->
  typing_state E 〈 (exp_inl Q v1) | k 〉.
Proof. intros; eapply F2c_check_gen; eauto. Qed.

Lemma pres_step_check_inr : forall E P Q cP cQ v1 k, value v1 -> concretize P = Some cP -> concretize Q = Some cQ -> cQ ≤ cP ->
  typing_state E 〈 (exp_inr Q v1) | frame_check P :: k 〉 ->
  typing_state E 〈 (exp_inr Q v1) | k 〉.
Proof. intros; eapply F2c_check_gen; eauto. Qed.

Lemma pres_step_check_pair : forall E P Q cP cQ v1 v2 k, value v1 -> value v2 -> concretize P = Some cP -> concretize Q = Some cQ ->
  typing_state E 〈 (exp_pair Q v1 v2) | frame_check P :: k 〉 ->
  typing_state E 〈 (exp_pair Q v1 v2) | k 〉.
Proof. intros; eapply F2c_check_gen; eauto. Qed.

(* ===== preservation ===== *)
Theorem preservation : forall E s s',
  typing_state E s ->
  s --> s' ->
  typing_state E s'.
Proof.
  intros E s s' Ht Hs.
  inversion Hs; subst; try (
  first [ eapply pres_step_barrier; try exact Ht; eauto; fail
        | eapply pres_step_app_1; try exact Ht; eauto; fail
        | eapply pres_step_app_2; try exact Ht; eauto; fail
        | eapply pres_step_tapp; try exact Ht; eauto; fail
        | eapply pres_step_qapp; try exact Ht; eauto; fail
        | eapply pres_step_let; try exact Ht; eauto; fail
        | eapply pres_step_inl; try exact Ht; eauto; fail
        | eapply pres_step_inr; try exact Ht; eauto; fail
        | eapply pres_step_case; try exact Ht; eauto; fail
        | eapply pres_step_pair_1; try exact Ht; eauto; fail
        | eapply pres_step_pair_2; try exact Ht; eauto; fail
        | eapply pres_step_first; try exact Ht; eauto; fail
        | eapply pres_step_second; try exact Ht; eauto; fail
        | eapply pres_step_app_abs; try exact Ht; eauto; fail
        | eapply pres_step_app_tabs; try exact Ht; eauto; fail
        | eapply pres_step_app_qabs; try exact Ht; eauto; fail
        | eapply pres_step_let_value; try exact Ht; eauto; fail
        | eapply pres_step_case_inl; try exact Ht; eauto; fail
        | eapply pres_step_case_inr; try exact Ht; eauto; fail
        | eapply pres_step_first_pair; try exact Ht; eauto; fail
        | eapply pres_step_second_pair; try exact Ht; eauto; fail
        | eapply pres_step_make_inl; try exact Ht; eauto; fail
        | eapply pres_step_make_inr; try exact Ht; eauto; fail
        | eapply pres_step_make_pair; try exact Ht; eauto; fail
        | eapply pres_step_upqual_1; try exact Ht; eauto; fail
        | eapply pres_step_upqual_abs; try exact Ht; eauto; fail
        | eapply pres_step_upqual_tabs; try exact Ht; eauto; fail
        | eapply pres_step_upqual_qabs; try exact Ht; eauto; fail
        | eapply pres_step_upqual_inl; try exact Ht; eauto; fail
        | eapply pres_step_upqual_inr; try exact Ht; eauto; fail
        | eapply pres_step_upqual_pair; try exact Ht; eauto; fail
        | eapply pres_step_check_1; try exact Ht; eauto; fail
        | eapply pres_step_check_abs; try exact Ht; eauto; fail
        | eapply pres_step_check_tabs; try exact Ht; eauto; fail
        | eapply pres_step_check_qabs; try exact Ht; eauto; fail
        | eapply pres_step_check_inl; try exact Ht; eauto; fail
        | eapply pres_step_check_inr; try exact Ht; eauto; fail
        | eapply pres_step_check_pair; try exact Ht; eauto; fail ]).
Qed.

(* ===== F3 ===== *)

(** * Section F3: progress *)

Lemma F3_closed_conc : forall Q, wf_qua empty Q -> exists s, concretize Q = Some s.
Proof.
  intros Q H. refine (wf_qua_concretize _ _ H _).
  intros X R Hb. inversion Hb.
Qed.

Lemma F3_subqual_conc : forall A B, subqual empty A B ->
  exists a b, concretize A = Some a /\ concretize B = Some b /\ a ≤ b.
Proof.
  intros A B H.
  destruct (subqual_regular _ _ _ H) as [Hw [HA HB]].
  destruct (F3_closed_conc _ HA) as [a Ha].
  destruct (F3_closed_conc _ HB) as [b Hb].
  exists a, b. split; [exact Ha | split; [exact Hb|]].
  destruct (concretize_subqual _ _ _ Hw HA Ha) as [_ H1].
  destruct (concretize_subqual _ _ _ Hw HB Hb) as [H2 _].
  apply (subqual_abstractize_inv empty).
  eapply subqual_trans; [exact H1|].
  eapply subqual_trans; [exact H| exact H2].
Qed.

Lemma F3_barrier : forall A Q k T t,
  subqual empty A Q -> concretize A = Some t -> typing_ctx empty Q k T ->
  barrier_compatible k t.
Proof.
  intros A Q k T t H Ha Hc.
  destruct (subqual_regular _ _ _ H) as [Hw [HA HB]].
  destruct (concretize_subqual _ _ _ Hw HA Ha) as [_ H1].
  eapply ctx_barrier_compat; [exact Hc|].
  eapply subqual_trans; [exact H1 | exact H].
Qed.

(** subqual between closure qualifier and a qualifier: concretize both and barrier *)
Lemma F3_subqual_barrier : forall A Q k T,
  subqual empty A Q -> typing_ctx empty Q k T ->
  exists t, concretize A = Some t /\ barrier_compatible k t.
Proof.
  intros A Q k T H Hc.
  destruct (subqual_regular _ _ _ H) as [Hw [HA HB]].
  destruct (F3_closed_conc _ HA) as [t Ht].
  exists t. split; [exact Ht | eapply F3_barrier; eauto].
Qed.

Ltac F3_contra :=
  match goal with
  | H1 : subqtype ?E (qtyp_qtyp _ _) ?T, H2 : subqtype ?E ?T (qtyp_qtyp _ _) |- _ =>
    let Hc := fresh "Hc" in
    pose proof (subqtype_trans _ _ _ _ H1 H2) as Hc;
    inversion Hc; subst;
    match goal with Hs : sub _ _ _ |- _ => solve [inversion Hs] end
  end.

Ltac F3_contra1 H :=
  inversion H; subst;
  match goal with Hs : sub _ _ _ |- _ => solve [inversion Hs] end.

Lemma F3_app_frame : forall f c Q T,
  typing_ctx empty Q (frame_app f :: c) T ->
  exists Pf Vf ef t, f = exp_abs Pf Vf ef /\ concretize Pf = Some t /\
    barrier_compatible c t.
Proof.
  intros f c Q T H.
  destruct (ctx_inv_app _ _ _ _ _ H) as [Q' [T1 [T2 [HQ [Hs [Hc [Hv Hf]]]]]]].
  destruct Hv.
  - destruct (typing_inv_abs _ _ _ _ _ _ Hf) as [T1' [L [_ Hsub]]].
    inversion Hsub as [? ? ? ? ? H3 ?]; subst.
    destruct (F3_subqual_barrier _ _ _ _ H3 Hc) as [t [Ht Hb]].
    exists P, T0, e1, t. auto.
  - exfalso. destruct (typing_inv_tabs _ _ _ _ _ _ Hf) as [T1' [L [_ Hsub]]].
    F3_contra1 Hsub.
  - exfalso. destruct (typing_inv_qabs _ _ _ _ _ _ Hf) as [T1' [L [_ [_ Hsub]]]].
    F3_contra1 Hsub.
  - exfalso. destruct (typing_inv_inl _ _ _ _ _ Hf) as [? [? [? [_ [_ [_ [_ Hsub]]]]]]].
    F3_contra1 Hsub.
  - exfalso. destruct (typing_inv_inr _ _ _ _ _ Hf) as [? [? [? [_ [_ [_ [_ Hsub]]]]]]].
    F3_contra1 Hsub.
  - exfalso. destruct (typing_inv_pair _ _ _ _ _ _ Hf) as [? [? [? [_ [_ [_ [_ Hsub]]]]]]].
    F3_contra1 Hsub.
Qed.

Lemma F3_tabs_frame : forall Pa V1 T1 V' c Q T,
  subqtype empty (qtyp_qtyp Pa (typ_all V1 T1)) T ->
  typing_ctx empty Q (frame_tabs V' :: c) T ->
  exists t, type V' /\ concretize Pa = Some t /\ barrier_compatible c t.
Proof.
  intros Pa V1 T1 V' c Q T Hs H.
  destruct (ctx_inv_tabs _ _ _ _ _ H) as [Q' [T1' [T2 [L [HQ [Hs2 [Hc [Hsub Hwf]]]]]]]].
  pose proof (subqtype_trans _ _ _ _ Hs Hs2) as Hs3.
  inversion Hs3 as [? ? ? ? ? H3 ?]; subst.
  destruct (F3_subqual_barrier _ _ _ _ H3 Hc) as [t [Ht Hb]].
  exists t. repeat split; auto.
  destruct (sub_regular _ _ _ Hsub) as [_ [Hw _]]. eapply wf_typ_type; eauto.
Qed.

Lemma F3_qabs_frame : forall Pa V1 T1 R c Q T,
  subqtype empty (qtyp_qtyp Pa (typ_qall V1 T1)) T ->
  typing_ctx empty Q (frame_qabs R :: c) T ->
  exists t, qual R /\ concretize Pa = Some t /\ barrier_compatible c t.
Proof.
  intros Pa V1 T1 R c Q T Hs H.
  destruct (ctx_inv_qabs _ _ _ _ _ H) as [Q' [R1 [T2 [L [HQ [Hs2 [Hc [Hsub Hwf]]]]]]]].
  pose proof (subqtype_trans _ _ _ _ Hs Hs2) as Hs3.
  inversion Hs3 as [? ? ? ? ? H3 ?]; subst.
  destruct (F3_subqual_barrier _ _ _ _ H3 Hc) as [t [Ht Hb]].
  exists t. repeat split; auto.
  destruct (subqual_regular _ _ _ Hsub) as [_ [Hw _]]. eapply wf_qua_qual; eauto.
Qed.

Lemma F3_upqual_frame : forall Pa U P c Q T,
  subqtype empty (qtyp_qtyp Pa U) T ->
  typing_ctx empty Q (frame_upqual P :: c) T ->
  exists cP cQ, concretize P = Some cP /\ concretize Pa = Some cQ /\ cQ ≤ cP.
Proof.
  intros Pa U P c Q T Hs H.
  destruct (ctx_inv_upqual _ _ _ _ _ H) as [Q' [T0 [HQ [Hs2 Hc]]]].
  pose proof (subqtype_trans _ _ _ _ Hs Hs2) as Hs3.
  inversion Hs3 as [? ? ? ? ? H3 ?]; subst.
  destruct (F3_subqual_conc _ _ H3) as [a [b [Ha [Hb Hab]]]].
  exists b, a. auto.
Qed.

Lemma F3_check_frame : forall Pa U P c Q T,
  subqtype empty (qtyp_qtyp Pa U) T ->
  typing_ctx empty Q (frame_check P :: c) T ->
  exists cP cQ, concretize P = Some cP /\ concretize Pa = Some cQ /\ cQ ≤ cP.
Proof.
  intros Pa U P c Q T Hs H.
  destruct (ctx_inv_check _ _ _ _ _ H) as [Q' [P' [T0 [HQ [Hwf [Hs2 Hc]]]]]].
  pose proof (subqtype_trans _ _ _ _ Hs Hs2) as Hs3.
  inversion Hs3 as [? ? ? ? ? H3 ?]; subst.
  destruct (subqual_regular _ _ _ H3) as [Hw [HA HB]].
  inversion HB; subst.
  assert (Hm : subqual empty (qua_meet P' P) P).
  { apply subqual_meet_elimr; [assumption | apply subqual_refl; assumption]. }
  destruct (F3_subqual_conc _ _ (subqual_trans _ _ _ _ H3 Hm)) as [a [b [Ha [Hb Hab]]]].
  exists b, a. auto.
Qed.

Ltac F3_common_frames :=
    match goal with
    | |- exists s', step (state_step _ (frame_abs _ :: _)) s' => eexists; apply step_app_2; auto
    | |- exists s', step (state_step _ (frame_let _ :: _)) s' => eexists; apply step_let_value; auto
    | |- exists s', step (state_step _ (frame_inl _ :: _)) s' => eexists; apply step_make_inl; auto
    | |- exists s', step (state_step _ (frame_inr _ :: _)) s' => eexists; apply step_make_inr; auto
    | |- exists s', step (state_step _ (frame_pair_1 _ _ :: _)) s' => eexists; apply step_pair_2; auto
    | |- exists s', step (state_step _ (frame_barrier _ :: _)) s' => eexists; apply step_barrier; auto
    end.

Lemma F3_abs_case : forall Q P V e1 c T,
  typing empty Q (exp_abs P V e1) T ->
  typing_ctx empty Q c T ->
  done_state (state_step (exp_abs P V e1) c) \/
  exists s', step (state_step (exp_abs P V e1) c) s'.
Proof.
  intros Q P V e1 c T H Hc.
  destruct (typing_regular _ _ _ _ H) as [_ [_ [He _]]].
  assert (Hv : value (exp_abs P V e1)) by (constructor; auto).
  destruct (typing_inv_abs _ _ _ _ _ _ H) as [T1 [L [_ Hsub]]].
  destruct c as [|f c].
  - left. constructor; auto.
  - right. destruct f; try F3_common_frames.
    + destruct (F3_app_frame _ _ _ _ Hc) as [Pf [Vf [ef [t [Hf [Ht Hb]]]]]]. subst.
      eexists. apply step_app_abs; eauto.
    + exfalso. destruct (ctx_inv_tabs _ _ _ _ _ Hc) as [? [? [? [? [? [Hs2 _]]]]]]. F3_contra.
    + exfalso. destruct (ctx_inv_qabs _ _ _ _ _ Hc) as [? [? [? [? [? [Hs2 _]]]]]]. F3_contra.
    + exfalso. destruct (ctx_inv_case _ _ _ _ _ _ Hc) as [? [? [? [? [? [? [? [Hs2 _]]]]]]]]. F3_contra.
    + destruct (ctx_inv_pair_2 _ _ _ _ _ _ Hc) as [? [? [? [? [? [? [? [Hv2 ?]]]]]]]].
      eexists. apply step_make_pair; auto.
    + exfalso. destruct (ctx_inv_first _ _ _ _ Hc) as [? [? [? [? [? [Hs2 _]]]]]]. F3_contra.
    + exfalso. destruct (ctx_inv_second _ _ _ _ Hc) as [? [? [? [? [? [Hs2 _]]]]]]. F3_contra.
    + destruct (F3_upqual_frame _ _ _ _ _ _ Hsub Hc) as [cP [cQ [H1 [H2 H3]]]].
      eexists. eapply step_upqual_abs; eauto.
    + destruct (F3_check_frame _ _ _ _ _ _ Hsub Hc) as [cP [cQ [H1 [H2 H3]]]].
      eexists. eapply step_check_abs; eauto.
Qed.

Lemma F3_tabs_case : forall Q P V e1 c T,
  typing empty Q (exp_tabs P V e1) T ->
  typing_ctx empty Q c T ->
  done_state (state_step (exp_tabs P V e1) c) \/
  exists s', step (state_step (exp_tabs P V e1) c) s'.
Proof.
  intros Q P V e1 c T H Hc.
  destruct (typing_regular _ _ _ _ H) as [_ [_ [He _]]].
  assert (Hv : value (exp_tabs P V e1)) by (constructor; auto).
  destruct (typing_inv_tabs _ _ _ _ _ _ H) as [T1 [L [_ Hsub]]].
  destruct c as [|f c].
  - left. constructor; auto.
  - right. destruct f; try F3_common_frames.
    + destruct (F3_app_frame _ _ _ _ Hc) as [Pf [Vf [ef [t [Hf [Ht Hb]]]]]]; subst; eexists; apply step_app_abs; eauto.
    + destruct (F3_tabs_frame _ _ _ _ _ _ _ Hsub Hc) as [t [H1 [H2 H3]]].
      eexists. eapply step_app_tabs; eauto.
    + exfalso. destruct (ctx_inv_qabs _ _ _ _ _ Hc) as [? [? [? [? [? [Hs2 _]]]]]]. F3_contra.
    + exfalso. destruct (ctx_inv_case _ _ _ _ _ _ Hc) as [? [? [? [? [? [? [? [Hs2 _]]]]]]]]. F3_contra.
    + destruct (ctx_inv_pair_2 _ _ _ _ _ _ Hc) as [? [? [? [? [? [? [? [Hv2 ?]]]]]]]].
      eexists. apply step_make_pair; auto.
    + exfalso. destruct (ctx_inv_first _ _ _ _ Hc) as [? [? [? [? [? [Hs2 _]]]]]]. F3_contra.
    + exfalso. destruct (ctx_inv_second _ _ _ _ Hc) as [? [? [? [? [? [Hs2 _]]]]]]. F3_contra.
    + destruct (F3_upqual_frame _ _ _ _ _ _ Hsub Hc) as [cP [cQ [H1 [H2 H3]]]].
      eexists. eapply step_upqual_tabs; eauto.
    + destruct (F3_check_frame _ _ _ _ _ _ Hsub Hc) as [cP [cQ [H1 [H2 H3]]]].
      eexists. eapply step_check_tabs; eauto.
Qed.

Lemma F3_qabs_case : forall Q P V e1 c T,
  typing empty Q (exp_qabs P V e1) T ->
  typing_ctx empty Q c T ->
  done_state (state_step (exp_qabs P V e1) c) \/
  exists s', step (state_step (exp_qabs P V e1) c) s'.
Proof.
  intros Q P V e1 c T H Hc.
  destruct (typing_regular _ _ _ _ H) as [_ [_ [He _]]].
  assert (Hv : value (exp_qabs P V e1)) by (constructor; auto).
  destruct (typing_inv_qabs _ _ _ _ _ _ H) as [T1 [L [_ [_ Hsub]]]].
  destruct c as [|f c].
  - left. constructor; auto.
  - right. destruct f; try F3_common_frames.
    + destruct (F3_app_frame _ _ _ _ Hc) as [Pf [Vf [ef [t [Hf [Ht Hb]]]]]]; subst; eexists; apply step_app_abs; eauto.
    + exfalso. destruct (ctx_inv_tabs _ _ _ _ _ Hc) as [? [? [? [? [? [Hs2 _]]]]]]. F3_contra.
    + destruct (F3_qabs_frame _ _ _ _ _ _ _ Hsub Hc) as [t [H1 [H2 H3]]].
      eexists. eapply step_app_qabs; eauto.
    + exfalso. destruct (ctx_inv_case _ _ _ _ _ _ Hc) as [? [? [? [? [? [? [? [Hs2 _]]]]]]]]. F3_contra.
    + destruct (ctx_inv_pair_2 _ _ _ _ _ _ Hc) as [? [? [? [? [? [? [? [Hv2 ?]]]]]]]].
      eexists. apply step_make_pair; auto.
    + exfalso. destruct (ctx_inv_first _ _ _ _ Hc) as [? [? [? [? [? [Hs2 _]]]]]]. F3_contra.
    + exfalso. destruct (ctx_inv_second _ _ _ _ Hc) as [? [? [? [? [? [Hs2 _]]]]]]. F3_contra.
    + destruct (F3_upqual_frame _ _ _ _ _ _ Hsub Hc) as [cP [cQ [H1 [H2 H3]]]].
      eexists. eapply step_upqual_qabs; eauto.
    + destruct (F3_check_frame _ _ _ _ _ _ Hsub Hc) as [cP [cQ [H1 [H2 H3]]]].
      eexists. eapply step_check_qabs; eauto.
Qed.

Theorem progress : forall s,
  typing_state empty s ->
  done_state s \/ exists s', s --> s'.
Proof.
  intros s H. inversion H as [E Q e c T Ht Hc]; subst.
  destruct e.
  - exfalso. eapply typing_inv_bvar; eauto.
  - exfalso. destruct (typing_inv_var _ _ _ _ Ht) as [T' [_ [Hb _]]]. inversion Hb.
  - eapply F3_abs_case; eauto.
  - right. eexists. apply step_app_1.
  - eapply F3_tabs_case; eauto.
  - right. eexists. apply step_tapp.
  - eapply F3_qabs_case; eauto.
  - right. eexists. apply step_qapp.
  - right. eexists. apply step_let.
  - right. eexists. apply step_inl.
  - right. eexists. apply step_inr.
  - right. eexists. apply step_case.
  - right. eexists. apply step_pair_1.
  - right. eexists. apply step_first.
  - right. eexists. apply step_second.
  - exfalso. eapply typing_inv_ref; eauto.
  - exfalso. eapply typing_inv_ref_label; eauto.
  - exfalso. eapply typing_inv_deref; eauto.
  - exfalso. eapply typing_inv_set_ref; eauto.
  - right. eexists. apply step_upqual_1.
  - right. eexists. apply step_check_1.
Qed.

