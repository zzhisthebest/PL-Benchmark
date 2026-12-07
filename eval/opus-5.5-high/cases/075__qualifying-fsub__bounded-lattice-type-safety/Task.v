From Fsub.ExtendedBase Require Import Fsub_LetSum_Definitions.
From Stdlib Require Import Lia.

(* ================================================================== *)

(* ------------------------------------------------------------------ *)
(* Free variables (all sorts together)                                 *)

Fixpoint fv_q (Q : qua) : atoms :=
  match Q with
  | qua_base _ => {}
  | qua_bvar _ => {}
  | qua_fvar X => {{ X }}
  | qua_meet Q1 Q2 => fv_q Q1 `union` fv_q Q2
  | qua_join Q1 Q2 => fv_q Q1 `union` fv_q Q2
  end.

Fixpoint fv_t (T : typ) : atoms :=
  match T with
  | typ_top => {}
  | typ_bvar _ => {}
  | typ_fvar X => {{ X }}
  | typ_arrow T1 T2 => fv_qt T1 `union` fv_qt T2
  | typ_all T1 T2 => fv_t T1 `union` fv_qt T2
  | typ_qall Q T => fv_q Q `union` fv_qt T
  | typ_sum T1 T2 => fv_qt T1 `union` fv_qt T2
  | typ_pair T1 T2 => fv_qt T1 `union` fv_qt T2
  | typ_ref T1 => fv_qt T1
  end
with fv_qt (T : qtyp) : atoms :=
  match T with
  | qtyp_qtyp Q T => fv_q Q `union` fv_t T
  end.

Fixpoint fv_e (e : exp) : atoms :=
  match e with
  | exp_bvar _ => {}
  | exp_fvar x => {{ x }}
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
  | exp_ref_label P _ => fv_q P
  | exp_deref e1 => fv_e e1
  | exp_set_ref e1 e2 => fv_e e1 `union` fv_e e2
  | exp_upqual P e1 => fv_q P `union` fv_e e1
  | exp_check P e1 => fv_q P `union` fv_e e1
  end.

(* ------------------------------------------------------------------ *)
(* Substitution                                                        *)

Fixpoint subst_qq (Z : atom) (R : qua) (Q : qua) : qua :=
  match Q with
  | qua_base b => qua_base b
  | qua_bvar n => qua_bvar n
  | qua_fvar X => if X == Z then R else qua_fvar X
  | qua_meet Q1 Q2 => qua_meet (subst_qq Z R Q1) (subst_qq Z R Q2)
  | qua_join Q1 Q2 => qua_join (subst_qq Z R Q1) (subst_qq Z R Q2)
  end.

Fixpoint subst_qt (Z : atom) (R : qua) (T : typ) : typ :=
  match T with
  | typ_top => typ_top
  | typ_bvar n => typ_bvar n
  | typ_fvar X => typ_fvar X
  | typ_arrow T1 T2 => typ_arrow (subst_qqt Z R T1) (subst_qqt Z R T2)
  | typ_all T1 T2 => typ_all (subst_qt Z R T1) (subst_qqt Z R T2)
  | typ_qall Q T => typ_qall (subst_qq Z R Q) (subst_qqt Z R T)
  | typ_sum T1 T2 => typ_sum (subst_qqt Z R T1) (subst_qqt Z R T2)
  | typ_pair T1 T2 => typ_pair (subst_qqt Z R T1) (subst_qqt Z R T2)
  | typ_ref T1 => typ_ref (subst_qqt Z R T1)
  end
with subst_qqt (Z : atom) (R : qua) (T : qtyp) : qtyp :=
  match T with
  | qtyp_qtyp Q T => qtyp_qtyp (subst_qq Z R Q) (subst_qt Z R T)
  end.

Fixpoint subst_tt (Z : atom) (U : typ) (T : typ) : typ :=
  match T with
  | typ_top => typ_top
  | typ_bvar n => typ_bvar n
  | typ_fvar X => if X == Z then U else typ_fvar X
  | typ_arrow T1 T2 => typ_arrow (subst_tqt Z U T1) (subst_tqt Z U T2)
  | typ_all T1 T2 => typ_all (subst_tt Z U T1) (subst_tqt Z U T2)
  | typ_qall Q T => typ_qall Q (subst_tqt Z U T)
  | typ_sum T1 T2 => typ_sum (subst_tqt Z U T1) (subst_tqt Z U T2)
  | typ_pair T1 T2 => typ_pair (subst_tqt Z U T1) (subst_tqt Z U T2)
  | typ_ref T1 => typ_ref (subst_tqt Z U T1)
  end
with subst_tqt (Z : atom) (U : typ) (T : qtyp) : qtyp :=
  match T with
  | qtyp_qtyp Q T => qtyp_qtyp Q (subst_tt Z U T)
  end.

Fixpoint subst_te (Z : atom) (U : typ) (e : exp) : exp :=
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

Fixpoint subst_qe (Z : atom) (R : qua) (e : exp) : exp :=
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

Fixpoint subst_ee (z : atom) (u : exp) (e : exp) : exp :=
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

Definition subst_tb (Z : atom) (P : typ) (b : binding) : binding :=
  match b with
  | bind_sub T => bind_sub (subst_tt Z P T)
  | bind_typ T => bind_typ (subst_tqt Z P T)
  | bind_qua Q => bind_qua Q
  end.

Definition subst_qb (Z : atom) (R : qua) (b : binding) : binding :=
  match b with
  | bind_sub T => bind_sub (subst_qt Z R T)
  | bind_typ T => bind_typ (subst_qqt Z R T)
  | bind_qua Q => bind_qua (subst_qq Z R Q)
  end.

(* ------------------------------------------------------------------ *)
(* Closedness w.r.t. bound indices                                     *)

Fixpoint closed_q (k : nat) (Q : qua) : Prop :=
  match Q with
  | qua_base _ => True
  | qua_bvar n => n < k
  | qua_fvar _ => True
  | qua_meet Q1 Q2 => closed_q k Q1 /\ closed_q k Q2
  | qua_join Q1 Q2 => closed_q k Q1 /\ closed_q k Q2
  end.

Fixpoint closed_t (k : nat) (T : typ) : Prop :=
  match T with
  | typ_top => True
  | typ_bvar n => n < k
  | typ_fvar _ => True
  | typ_arrow T1 T2 => closed_qt k T1 /\ closed_qt (S k) T2
  | typ_all T1 T2 => closed_t k T1 /\ closed_qt (S k) T2
  | typ_qall Q T => closed_q k Q /\ closed_qt (S k) T
  | typ_sum T1 T2 => closed_qt k T1 /\ closed_qt k T2
  | typ_pair T1 T2 => closed_qt k T1 /\ closed_qt k T2
  | typ_ref T1 => closed_qt k T1
  end
with closed_qt (k : nat) (T : qtyp) : Prop :=
  match T with
  | qtyp_qtyp Q T => closed_q k Q /\ closed_t k T
  end.

Fixpoint closed_e (k : nat) (e : exp) : Prop :=
  match e with
  | exp_bvar n => n < k
  | exp_fvar _ => True
  | exp_abs P V e1 => closed_q k P /\ closed_qt k V /\ closed_e (S k) e1
  | exp_app e1 e2 => closed_e k e1 /\ closed_e k e2
  | exp_tabs P V e1 => closed_q k P /\ closed_t k V /\ closed_e (S k) e1
  | exp_tapp e1 V => closed_e k e1 /\ closed_t k V
  | exp_qabs P Q e1 => closed_q k P /\ closed_q k Q /\ closed_e (S k) e1
  | exp_qapp e1 Q => closed_e k e1 /\ closed_q k Q
  | exp_let e1 e2 => closed_e k e1 /\ closed_e (S k) e2
  | exp_inl P e1 => closed_q k P /\ closed_e k e1
  | exp_inr P e1 => closed_q k P /\ closed_e k e1
  | exp_case e1 e2 e3 => closed_e k e1 /\ closed_e (S k) e2 /\ closed_e (S k) e3
  | exp_pair P e1 e2 => closed_q k P /\ closed_e k e1 /\ closed_e k e2
  | exp_first e1 => closed_e k e1
  | exp_second e1 => closed_e k e1
  | exp_ref P e1 => closed_q k P /\ closed_e k e1
  | exp_ref_label P _ => closed_q k P
  | exp_deref e1 => closed_e k e1
  | exp_set_ref e1 e2 => closed_e k e1 /\ closed_e k e2
  | exp_upqual P e1 => closed_q k P /\ closed_e k e1
  | exp_check P e1 => closed_q k P /\ closed_e k e1
  end.

Scheme typ_mut := Induction for typ Sort Prop
  with qtyp_mut := Induction for qtyp Sort Prop.
Combined Scheme typ_qtyp_mut from typ_mut, qtyp_mut.

Scheme type_mut := Induction for type Sort Prop
  with qtype_mut := Induction for qtype Sort Prop.
Combined Scheme type_qtype_mut from type_mut, qtype_mut.

Ltac des_eq :=
  repeat match goal with
  | |- context [ ?a == ?b ] => destruct (a == b); subst; try congruence
  | H : context [ ?a == ?b ] |- _ => destruct (a == b); subst; try congruence
  end.

Ltac des_and := repeat match goal with H : _ /\ _ |- _ => destruct H end.

#[local] Hint Extern 1 (_ < _) => lia : core.
#[local] Hint Extern 1 (_ <= _) => lia : core.

Ltac ifs := simpl in *; des_and; des_eq; try lia; f_equal; eauto.

(* closed => opening is the identity *)

Lemma closed_q_open : forall Q k j R,
  closed_q k Q -> k <= j -> open_qq_rec j R Q = Q.
Proof. induction Q; intros; ifs. Qed.

Lemma closed_t_open_t :
  (forall T k j U, closed_t k T -> k <= j -> open_tt_rec j U T = T) /\
  (forall T k j U, closed_qt k T -> k <= j -> open_tqt_rec j U T = T).
Proof. apply typ_qtyp_mut; intros; ifs. Qed.

Lemma closed_t_open_q :
  (forall T k j R, closed_t k T -> k <= j -> open_qt_rec j R T = T) /\
  (forall T k j R, closed_qt k T -> k <= j -> open_qqt_rec j R T = T).
Proof. apply typ_qtyp_mut; intros; ifs; eauto using closed_q_open. Qed.

Definition closed_t_open_tt := proj1 closed_t_open_t.
Definition closed_qt_open_tqt := proj2 closed_t_open_t.
Definition closed_t_open_qt := proj1 closed_t_open_q.
Definition closed_qt_open_qqt := proj2 closed_t_open_q.

Lemma closed_e_open_e : forall e k j u,
  closed_e k e -> k <= j -> open_ee_rec j u e = e.
Proof. induction e; intros; ifs. Qed.

Lemma closed_e_open_t : forall e k j U,
  closed_e k e -> k <= j -> open_te_rec j U e = e.
Proof. induction e; intros; ifs; eauto using closed_qt_open_tqt, closed_t_open_tt. Qed.

Lemma closed_e_open_q : forall e k j R,
  closed_e k e -> k <= j -> open_qe_rec j R e = e.
Proof.
  induction e; intros; ifs;
  eauto using closed_qt_open_qqt, closed_t_open_qt, closed_q_open.
Qed.

(* inverse: closedness of an opening *)

Ltac pifs := simpl in *; des_and; des_eq; try lia; repeat split; eauto.

Lemma closed_q_mono : forall Q k j, closed_q k Q -> k <= j -> closed_q j Q.
Proof. induction Q; intros; pifs. Qed.

Lemma closed_t_mono :
  (forall T k j, closed_t k T -> k <= j -> closed_t j T) /\
  (forall T k j, closed_qt k T -> k <= j -> closed_qt j T).
Proof. apply typ_qtyp_mut; intros; pifs; eauto using closed_q_mono. Qed.
Definition closed_t_mono1 := proj1 closed_t_mono.
Definition closed_qt_mono := proj2 closed_t_mono.

Lemma closed_q_open_inv : forall Q k R,
  closed_q k (open_qq_rec k R Q) -> closed_q (S k) Q.
Proof. induction Q; intros; pifs. Qed.

Lemma closed_t_open_t_inv :
  (forall T k U, closed_t k (open_tt_rec k U T) -> closed_t (S k) T) /\
  (forall T k U, closed_qt k (open_tqt_rec k U T) -> closed_qt (S k) T).
Proof. apply typ_qtyp_mut; intros; pifs; eauto using closed_q_mono. Qed.

Lemma closed_t_open_q_inv :
  (forall T k R, closed_t k (open_qt_rec k R T) -> closed_t (S k) T) /\
  (forall T k R, closed_qt k (open_qqt_rec k R T) -> closed_qt (S k) T).
Proof. apply typ_qtyp_mut; intros; pifs; eauto using closed_q_open_inv. Qed.

Definition closed_t_open_tt_inv := proj1 closed_t_open_t_inv.
Definition closed_qt_open_tqt_inv := proj2 closed_t_open_t_inv.
Definition closed_t_open_qt_inv := proj1 closed_t_open_q_inv.
Definition closed_qt_open_qqt_inv := proj2 closed_t_open_q_inv.

Lemma closed_e_open_e_inv : forall e k u,
  closed_e k (open_ee_rec k u e) -> closed_e (S k) e.
Proof. induction e; intros; pifs; eauto using closed_q_mono, closed_t_mono1, closed_qt_mono. Qed.

Lemma closed_e_open_t_inv : forall e k U,
  closed_e k (open_te_rec k U e) -> closed_e (S k) e.
Proof.
  induction e; intros; pifs;
  eauto using closed_t_open_tt_inv, closed_qt_open_tqt_inv, closed_q_mono, closed_t_mono1, closed_qt_mono.
Qed.

Lemma closed_e_open_q_inv : forall e k R,
  closed_e k (open_qe_rec k R e) -> closed_e (S k) e.
Proof.
  induction e; intros; pifs;
  eauto using closed_t_open_qt_inv, closed_qt_open_qqt_inv, closed_q_open_inv, closed_q_mono, closed_t_mono1, closed_qt_mono.
Qed.

(* locally closed terms are closed *)

Ltac inst_cof :=
  repeat match goal with
  | H : forall x : atom, x `notin` ?L -> _ |- _ =>
      let y := fresh "y" in pick fresh y for L;
      let H' := fresh in assert (H' := H y ltac:(auto)); clear H
  end.

Lemma qual_closed : forall Q, qual Q -> closed_q 0 Q.
Proof. induction 1; simpl; auto. Qed.

Lemma type_closed :
  (forall T, type T -> closed_t 0 T) /\ (forall T, qtype T -> closed_qt 0 T).
Proof.
  apply type_qtype_mut; intros; simpl; inst_cof; unfold open_tqt, open_qqt in *;
  repeat split; eauto using closed_qt_open_tqt_inv, closed_qt_open_qqt_inv, qual_closed, closed_qt_mono.
Qed.

Definition type_closed_t := proj1 type_closed.
Definition qtype_closed_qt := proj2 type_closed.

Lemma expr_closed : forall e, expr e -> closed_e 0 e.
Proof.
  induction 1; simpl;
  repeat match goal with
  | H : forall x : atom, x `notin` ?L -> _ |- _ =>
      let y := fresh "y" in pick fresh y for L;
      let H' := fresh in assert (H' := H y ltac:(auto)); clear H
  end;
  repeat split;
  eauto using qual_closed, type_closed_t, qtype_closed_qt,
    closed_e_open_e_inv, closed_e_open_t_inv, closed_e_open_q_inv.
Qed.

Lemma qual_open_id : forall Q k R, qual Q -> open_qq_rec k R Q = Q.
Proof. intros. eapply closed_q_open; eauto using qual_closed. Qed.

Lemma type_open_tt_id : forall T k U, type T -> open_tt_rec k U T = T.
Proof. intros. eapply closed_t_open_tt; eauto using type_closed_t. Qed.
Lemma type_open_qt_id : forall T k R, type T -> open_qt_rec k R T = T.
Proof. intros. eapply closed_t_open_qt; eauto using type_closed_t. Qed.
Lemma qtype_open_tqt_id : forall T k U, qtype T -> open_tqt_rec k U T = T.
Proof. intros. eapply closed_qt_open_tqt; eauto using qtype_closed_qt. Qed.
Lemma qtype_open_qqt_id : forall T k R, qtype T -> open_qqt_rec k R T = T.
Proof. intros. eapply closed_qt_open_qqt; eauto using qtype_closed_qt. Qed.
Lemma expr_open_ee_id : forall e k u, expr e -> open_ee_rec k u e = e.
Proof. intros. eapply closed_e_open_e; eauto using expr_closed. Qed.
Lemma expr_open_te_id : forall e k U, expr e -> open_te_rec k U e = e.
Proof. intros. eapply closed_e_open_t; eauto using expr_closed. Qed.
Lemma expr_open_qe_id : forall e k R, expr e -> open_qe_rec k R e = e.
Proof. intros. eapply closed_e_open_q; eauto using expr_closed. Qed.

(* substitution of fresh variables *)

Ltac sifs := intros; simpl in *; destruct_notin; des_eq; try fsetdec; f_equal; eauto.

Lemma subst_qq_fresh : forall Z R Q, Z `notin` fv_q Q -> subst_qq Z R Q = Q.
Proof. induction Q; sifs. Qed.

Lemma subst_qt_fresh :
  (forall T Z R, Z `notin` fv_t T -> subst_qt Z R T = T) /\
  (forall T Z R, Z `notin` fv_qt T -> subst_qqt Z R T = T).
Proof. apply typ_qtyp_mut; sifs; eauto using subst_qq_fresh. Qed.

Lemma subst_tt_fresh :
  (forall T Z U, Z `notin` fv_t T -> subst_tt Z U T = T) /\
  (forall T Z U, Z `notin` fv_qt T -> subst_tqt Z U T = T).
Proof. apply typ_qtyp_mut; sifs. Qed.

Definition subst_tt_fresh1 := proj1 subst_tt_fresh.
Definition subst_tqt_fresh := proj2 subst_tt_fresh.
Definition subst_qt_fresh1 := proj1 subst_qt_fresh.
Definition subst_qqt_fresh := proj2 subst_qt_fresh.

Lemma subst_te_fresh : forall e Z U, Z `notin` fv_e e -> subst_te Z U e = e.
Proof. induction e; sifs; eauto using subst_tt_fresh1, subst_tqt_fresh. Qed.

Lemma subst_qe_fresh : forall e Z R, Z `notin` fv_e e -> subst_qe Z R e = e.
Proof.
  induction e; sifs;
  eauto using subst_qq_fresh, subst_qt_fresh1, subst_qqt_fresh.
Qed.

Lemma subst_ee_fresh : forall e z u, z `notin` fv_e e -> subst_ee z u e = e.
Proof. induction e; sifs. Qed.

(* ------------------------------------------------------------------ *)
(* Substitution commutes with opening                                  *)

Ltac cifs :=
  intros; simpl in *; des_eq; f_equal; eauto;
  try solve [ symmetry; eauto using closed_q_open, closed_t_open_tt, closed_t_open_qt,
                closed_e_open_e, closed_e_open_t, closed_e_open_q ].

Lemma subst_qq_open_qq : forall Q Z R R' k, closed_q 0 R ->
  subst_qq Z R (open_qq_rec k R' Q) = open_qq_rec k (subst_qq Z R R') (subst_qq Z R Q).
Proof. induction Q; cifs. Qed.

Lemma subst_tt_open_tt :
  (forall T Z P U k, closed_t 0 P ->
    subst_tt Z P (open_tt_rec k U T) = open_tt_rec k (subst_tt Z P U) (subst_tt Z P T)) /\
  (forall T Z P U k, closed_t 0 P ->
    subst_tqt Z P (open_tqt_rec k U T) = open_tqt_rec k (subst_tt Z P U) (subst_tqt Z P T)).
Proof. apply typ_qtyp_mut; cifs. Qed.

Lemma subst_tt_open_qt :
  (forall T Z P R k, closed_t 0 P ->
    subst_tt Z P (open_qt_rec k R T) = open_qt_rec k R (subst_tt Z P T)) /\
  (forall T Z P R k, closed_t 0 P ->
    subst_tqt Z P (open_qqt_rec k R T) = open_qqt_rec k R (subst_tqt Z P T)).
Proof. apply typ_qtyp_mut; cifs. Qed.

Lemma subst_qt_open_tt :
  (forall T Z R U k,
    subst_qt Z R (open_tt_rec k U T) = open_tt_rec k (subst_qt Z R U) (subst_qt Z R T)) /\
  (forall T Z R U k,
    subst_qqt Z R (open_tqt_rec k U T) = open_tqt_rec k (subst_qt Z R U) (subst_qqt Z R T)).
Proof. apply typ_qtyp_mut; cifs. Qed.

Lemma subst_qt_open_qt :
  (forall T Z R R' k, closed_q 0 R ->
    subst_qt Z R (open_qt_rec k R' T) = open_qt_rec k (subst_qq Z R R') (subst_qt Z R T)) /\
  (forall T Z R R' k, closed_q 0 R ->
    subst_qqt Z R (open_qqt_rec k R' T) = open_qqt_rec k (subst_qq Z R R') (subst_qqt Z R T)).
Proof. apply typ_qtyp_mut; cifs; eauto using subst_qq_open_qq. Qed.

Definition subst_tt_open_tt1 := proj1 subst_tt_open_tt.
Definition subst_tqt_open_tqt := proj2 subst_tt_open_tt.
Definition subst_tt_open_qt1 := proj1 subst_tt_open_qt.
Definition subst_tqt_open_qqt := proj2 subst_tt_open_qt.
Definition subst_qt_open_tt1 := proj1 subst_qt_open_tt.
Definition subst_qqt_open_tqt := proj2 subst_qt_open_tt.
Definition subst_qt_open_qt1 := proj1 subst_qt_open_qt.
Definition subst_qqt_open_qqt := proj2 subst_qt_open_qt.

Lemma subst_ee_open_ee : forall e z u u' k, closed_e 0 u ->
  subst_ee z u (open_ee_rec k u' e) = open_ee_rec k (subst_ee z u u') (subst_ee z u e).
Proof. induction e; cifs. Qed.

Lemma subst_ee_open_te : forall e z u U k, closed_e 0 u ->
  subst_ee z u (open_te_rec k U e) = open_te_rec k U (subst_ee z u e).
Proof. induction e; cifs. Qed.

Lemma subst_ee_open_qe : forall e z u R k, closed_e 0 u ->
  subst_ee z u (open_qe_rec k R e) = open_qe_rec k R (subst_ee z u e).
Proof. induction e; cifs. Qed.

Lemma subst_te_open_ee : forall e Z P u k,
  subst_te Z P (open_ee_rec k u e) = open_ee_rec k (subst_te Z P u) (subst_te Z P e).
Proof. induction e; cifs. Qed.

Lemma subst_te_open_te : forall e Z P U k, closed_t 0 P ->
  subst_te Z P (open_te_rec k U e) = open_te_rec k (subst_tt Z P U) (subst_te Z P e).
Proof. induction e; cifs; eauto using subst_tt_open_tt1, subst_tqt_open_tqt. Qed.

Lemma subst_te_open_qe : forall e Z P R k, closed_t 0 P ->
  subst_te Z P (open_qe_rec k R e) = open_qe_rec k R (subst_te Z P e).
Proof. induction e; cifs; eauto using subst_tt_open_qt1, subst_tqt_open_qqt. Qed.

Lemma subst_qe_open_ee : forall e Z R u k,
  subst_qe Z R (open_ee_rec k u e) = open_ee_rec k (subst_qe Z R u) (subst_qe Z R e).
Proof. induction e; cifs. Qed.

Lemma subst_qe_open_te : forall e Z R U k,
  subst_qe Z R (open_te_rec k U e) = open_te_rec k (subst_qt Z R U) (subst_qe Z R e).
Proof. induction e; cifs; eauto using subst_qt_open_tt1, subst_qqt_open_tqt. Qed.

Lemma subst_qe_open_qe : forall e Z R R' k, closed_q 0 R ->
  subst_qe Z R (open_qe_rec k R' e) = open_qe_rec k (subst_qq Z R R') (subst_qe Z R e).
Proof. induction e; cifs; eauto using subst_qq_open_qq, subst_qt_open_qt1, subst_qqt_open_qqt. Qed.

Ltac vifs L :=
  intros; unfold open_ee, open_te, open_qe, open_tqt, open_qqt;
  rewrite L; simpl; des_eq; auto.

Lemma subst_ee_open_ee_var : forall e z u (x : atom), x <> z -> closed_e 0 u ->
  subst_ee z u (open_ee e x) = open_ee (subst_ee z u e) x.
Proof. vifs subst_ee_open_ee. Qed.
Lemma subst_ee_open_te_var : forall e z u (X : atom), closed_e 0 u ->
  subst_ee z u (open_te e X) = open_te (subst_ee z u e) X.
Proof. vifs subst_ee_open_te. Qed.
Lemma subst_ee_open_qe_var : forall e z u (X : atom), closed_e 0 u ->
  subst_ee z u (open_qe e X) = open_qe (subst_ee z u e) X.
Proof. vifs subst_ee_open_qe. Qed.
Lemma subst_te_open_ee_var : forall e Z P (x : atom),
  subst_te Z P (open_ee e x) = open_ee (subst_te Z P e) x.
Proof. vifs subst_te_open_ee. Qed.
Lemma subst_te_open_te_var : forall e Z P (X : atom), X <> Z -> closed_t 0 P ->
  subst_te Z P (open_te e X) = open_te (subst_te Z P e) X.
Proof. vifs subst_te_open_te. Qed.
Lemma subst_te_open_qe_var : forall e Z P (X : atom), closed_t 0 P ->
  subst_te Z P (open_qe e X) = open_qe (subst_te Z P e) X.
Proof. vifs subst_te_open_qe. Qed.
Lemma subst_qe_open_ee_var : forall e Z R (x : atom),
  subst_qe Z R (open_ee e x) = open_ee (subst_qe Z R e) x.
Proof. vifs subst_qe_open_ee. Qed.
Lemma subst_qe_open_te_var : forall e Z R (X : atom),
  subst_qe Z R (open_te e X) = open_te (subst_qe Z R e) X.
Proof. vifs subst_qe_open_te. Qed.
Lemma subst_qe_open_qe_var : forall e Z R (X : atom), X <> Z -> closed_q 0 R ->
  subst_qe Z R (open_qe e X) = open_qe (subst_qe Z R e) X.
Proof. vifs subst_qe_open_qe. Qed.
Lemma subst_tqt_open_tqt_var : forall T Z P (X : atom), X <> Z -> closed_t 0 P ->
  subst_tqt Z P (open_tqt T X) = open_tqt (subst_tqt Z P T) X.
Proof. vifs subst_tqt_open_tqt. Qed.
Lemma subst_tqt_open_qqt_var : forall T Z P (X : atom), closed_t 0 P ->
  subst_tqt Z P (open_qqt T X) = open_qqt (subst_tqt Z P T) X.
Proof. vifs subst_tqt_open_qqt. Qed.
Lemma subst_qqt_open_tqt_var : forall T Z R (X : atom),
  subst_qqt Z R (open_tqt T X) = open_tqt (subst_qqt Z R T) X.
Proof. vifs subst_qqt_open_tqt. Qed.
Lemma subst_qqt_open_qqt_var : forall T Z R (X : atom), X <> Z -> closed_q 0 R ->
  subst_qqt Z R (open_qqt T X) = open_qqt (subst_qqt Z R T) X.
Proof. vifs subst_qqt_open_qqt. Qed.

Lemma subst_ee_intro : forall e x u, x `notin` fv_e e -> closed_e 0 u ->
  open_ee e u = subst_ee x u (open_ee e x).
Proof.
  intros. unfold open_ee. rewrite subst_ee_open_ee; auto. simpl. des_eq.
  rewrite subst_ee_fresh; auto.
Qed.
Lemma subst_te_intro : forall e X U, X `notin` fv_e e -> closed_t 0 U ->
  open_te e U = subst_te X U (open_te e X).
Proof.
  intros. unfold open_te. rewrite subst_te_open_te; auto. simpl. des_eq.
  rewrite subst_te_fresh; auto.
Qed.
Lemma subst_qe_intro : forall e X R, X `notin` fv_e e -> closed_q 0 R ->
  open_qe e R = subst_qe X R (open_qe e X).
Proof.
  intros. unfold open_qe. rewrite subst_qe_open_qe; auto. simpl. des_eq.
  rewrite subst_qe_fresh; auto.
Qed.
Lemma subst_tqt_intro : forall T X U, X `notin` fv_qt T -> closed_t 0 U ->
  open_tqt T U = subst_tqt X U (open_tqt T X).
Proof.
  intros. unfold open_tqt. rewrite subst_tqt_open_tqt; auto. simpl. des_eq.
  rewrite subst_tqt_fresh; auto.
Qed.
Lemma subst_qqt_intro : forall T X R, X `notin` fv_qt T -> closed_q 0 R ->
  open_qqt T R = subst_qqt X R (open_qqt T X).
Proof.
  intros. unfold open_qqt. rewrite subst_qqt_open_qqt; auto. simpl. des_eq.
  rewrite subst_qqt_fresh; auto.
Qed.

(* ================================================================== *)

Ltac gather_atoms ::=
  let A := gather_atoms_with (fun x : atoms => x) in
  let B := gather_atoms_with (fun x : atom => singleton x) in
  let C := gather_atoms_with (fun x : env => dom x) in
  let D := gather_atoms_with fv_q in
  let E := gather_atoms_with fv_t in
  let F := gather_atoms_with fv_qt in
  let G := gather_atoms_with fv_e in
  constr:(A `union` B `union` C `union` D `union` E `union` F `union` G).

(* ------------------------------------------------------------------ *)
(* Environment maps                                                    *)

Definition qmap (E E' : env) :=
  forall X R, binds X (bind_qua R) E -> exists R', binds X (bind_qua R') E'.
Definition tmap (E E' : env) :=
  forall X U, binds X (bind_sub U) E -> exists U', binds X (bind_sub U') E'.

Lemma binds_cons_inv : forall (X Y : atom) (a b : binding) E,
  binds X a (Y ~ b ++ E) -> (X = Y /\ a = b) \/ binds X a E.
Proof. intros. apply binds_cons_1. auto. Qed.

Lemma qmap_ext : forall E E' X b, qmap E E' -> qmap (X ~ b ++ E) (X ~ b ++ E').
Proof.
  unfold qmap; intros. destruct (binds_cons_inv _ _ _ _ _ H0) as [[? ?]|?]; subst.
  - eauto.
  - destruct (H _ _ H1). eauto.
Qed.
Lemma tmap_ext : forall E E' X b, tmap E E' -> tmap (X ~ b ++ E) (X ~ b ++ E').
Proof.
  unfold tmap; intros. destruct (binds_cons_inv _ _ _ _ _ H0) as [[? ?]|?]; subst.
  - eauto.
  - destruct (H _ _ H1). eauto.
Qed.
Lemma qmap_weaken : forall F G E, qmap (F ++ E) (F ++ G ++ E).
Proof. unfold qmap; intros. eauto using binds_weaken. Qed.
Lemma tmap_weaken : forall F G E, tmap (F ++ E) (F ++ G ++ E).
Proof. unfold tmap; intros. eauto using binds_weaken. Qed.
Lemma qmap_head : forall G E, qmap E (G ++ E).
Proof. unfold qmap; intros. eauto. Qed.
Lemma tmap_head : forall G E, tmap E (G ++ E).
Proof. unfold tmap; intros. eauto. Qed.
#[export] Hint Resolve qmap_ext tmap_ext qmap_weaken tmap_weaken qmap_head tmap_head : core.

Scheme wf_typ_mut := Induction for wf_typ Sort Prop
  with wf_qtyp_mut := Induction for wf_qtyp Sort Prop.
Combined Scheme wf_typ_qtyp_mut from wf_typ_mut, wf_qtyp_mut.

Lemma wf_qua_env : forall E Q, wf_qua E Q -> forall E', qmap E E' -> wf_qua E' Q.
Proof.
  induction 1; intros; eauto using wf_qua.
  destruct (H0 _ _ H). eauto using wf_qua.
Qed.

Lemma wf_typ_env :
  (forall E T, wf_typ E T -> forall E', qmap E E' -> tmap E E' -> wf_typ E' T) /\
  (forall E T, wf_qtyp E T -> forall E', qmap E E' -> tmap E E' -> wf_qtyp E' T).
Proof.
  apply wf_typ_qtyp_mut; intros; eauto using wf_typ, wf_qtyp, wf_qua_env.
  - destruct (H0 _ _ b). eauto using wf_typ.
  - apply wf_typ_all with L; eauto.
  - apply wf_typ_qall with L; eauto using wf_qua_env.
Qed.
Definition wf_typ_env1 := proj1 wf_typ_env.
Definition wf_qtyp_env := proj2 wf_typ_env.

Lemma wf_qua_weaken : forall F G E Q, wf_qua (F ++ E) Q -> wf_qua (F ++ G ++ E) Q.
Proof. eauto using wf_qua_env. Qed.
Lemma wf_typ_weaken : forall F G E T, wf_typ (F ++ E) T -> wf_typ (F ++ G ++ E) T.
Proof. eauto using wf_typ_env1. Qed.
Lemma wf_qtyp_weaken : forall F G E T, wf_qtyp (F ++ E) T -> wf_qtyp (F ++ G ++ E) T.
Proof. eauto using wf_qtyp_env. Qed.
Lemma wf_qua_weaken_head : forall G E Q, wf_qua E Q -> wf_qua (G ++ E) Q.
Proof. eauto using wf_qua_env. Qed.
Lemma wf_typ_weaken_head : forall G E T, wf_typ E T -> wf_typ (G ++ E) T.
Proof. eauto using wf_typ_env1. Qed.
Lemma wf_qtyp_weaken_head : forall G E T, wf_qtyp E T -> wf_qtyp (G ++ E) T.
Proof. eauto using wf_qtyp_env. Qed.

(* well-formed things are locally closed *)

Lemma wf_qua_qual : forall E Q, wf_qua E Q -> qual Q.
Proof. induction 1; eauto using qual. Qed.

Lemma wf_typ_type :
  (forall E T, wf_typ E T -> type T) /\ (forall E T, wf_qtyp E T -> qtype T).
Proof. apply wf_typ_qtyp_mut; intros; eauto using type, qtype, wf_qua_qual. Qed.
Definition wf_typ_type1 := proj1 wf_typ_type.
Definition wf_qtyp_qtype := proj2 wf_typ_type.

(* free variables *)

Ltac spec_ih k :=
  repeat match goal with
  | H : forall (_ : nat) (_ : ?A), _ |- _ =>
      let H1 := fresh in let H2 := fresh in
      pose proof (H k) as H1; pose proof (H (S k)) as H2; clear H
  end.

Lemma fv_q_open : forall Q k R, fv_q Q [<=] fv_q (open_qq_rec k R Q).
Proof. induction Q; intros; simpl; des_eq; try fsetdec; specialize (IHQ1 k R); specialize (IHQ2 k R); fsetdec. Qed.

Lemma fv_t_open_t :
  (forall T k U, fv_t T [<=] fv_t (open_tt_rec k U T)) /\
  (forall T k U, fv_qt T [<=] fv_qt (open_tqt_rec k U T)).
Proof.
  apply typ_qtyp_mut; intros; simpl; des_eq; try fsetdec;
  repeat match goal with
  | H : forall (_ : nat) (_ : typ), _ |- _ =>
      let H1 := fresh in let H2 := fresh in
      pose proof (H k U) as H1; pose proof (H (S k) U) as H2; clear H
  end; fsetdec.
Qed.

Lemma fv_t_open_q :
  (forall T k R, fv_t T [<=] fv_t (open_qt_rec k R T)) /\
  (forall T k R, fv_qt T [<=] fv_qt (open_qqt_rec k R T)).
Proof.
  apply typ_qtyp_mut; intros; simpl; des_eq; try fsetdec;
  repeat match goal with
  | H : forall (_ : nat) (_ : qua), _ |- _ =>
      let H1 := fresh in let H2 := fresh in
      pose proof (H k R) as H1; pose proof (H (S k) R) as H2; clear H
  end;
  repeat match goal with
  | |- context [ fv_q (open_qq_rec ?k ?R ?Q) ] =>
      let H := fresh in pose proof (fv_q_open Q k R) as H;
      revert H; generalize (fv_q (open_qq_rec k R Q)); intros
  end; fsetdec.
Qed.

Lemma wf_qua_fv : forall E Q, wf_qua E Q -> fv_q Q [<=] dom E.
Proof.
  induction 1; simpl; try fsetdec.
  assert (X `in` dom E) by (eapply binds_In; eauto). fsetdec.
Qed.

Lemma wf_typ_fv :
  (forall E T, wf_typ E T -> fv_t T [<=] dom E) /\
  (forall E T, wf_qtyp E T -> fv_qt T [<=] dom E).
Proof.
  apply wf_typ_qtyp_mut; intros; simpl; try fsetdec.
  - assert (X `in` dom E) by (eapply binds_In; eauto). fsetdec.
  - pick fresh X. assert (Fr' : X `notin` L) by auto.
    specialize (H0 X Fr'). simpl in H0.
    pose proof (proj2 fv_t_open_t T2 0 X). unfold open_tqt in *. fsetdec.
  - pick fresh X. assert (Fr' : X `notin` L) by auto.
    specialize (H X Fr'). simpl in H.
    pose proof (proj2 fv_t_open_q T2 0 X). unfold open_qqt in *.
    pose proof (wf_qua_fv _ _ w). fsetdec.
  - pose proof (wf_qua_fv _ _ w). fsetdec.
Qed.
Definition wf_typ_fv1 := proj1 wf_typ_fv.
Definition wf_qtyp_fv := proj2 wf_typ_fv.

(* wf_env *)

Lemma wf_env_uniq : forall E, wf_env E -> uniq E.
Proof. induction 1; auto. Qed.
#[export] Hint Resolve wf_env_uniq : core.

Lemma wf_env_tail : forall F E, wf_env (F ++ E) -> wf_env E.
Proof.
  induction F as [|[? ?] F]; simpl; intros; auto.
  inversion H; subst; eauto.
Qed.

Lemma wf_env_binds :
  forall E, wf_env E ->
  (forall X U, binds X (bind_sub U) E -> wf_typ E U) /\
  (forall x T, binds x (bind_typ T) E -> wf_qtyp E T) /\
  (forall X R, binds X (bind_qua R) E -> wf_qua E R).
Proof.
  induction 1; repeat split; intros; try solve [inversion H];
  destruct IHwf_env as [? [? ?]];
  match goal with H : binds _ _ (_ ~ _ ++ _) |- _ =>
    destruct (binds_cons_inv _ _ _ _ _ H) as [[? Heq]|?]; try inversion Heq; subst end;
  eauto using wf_typ_weaken_head, wf_qtyp_weaken_head, wf_qua_weaken_head.
Qed.

Lemma wf_env_binds_sub : forall E X U, wf_env E -> binds X (bind_sub U) E -> wf_typ E U.
Proof. intros. eapply wf_env_binds; eauto. Qed.
Lemma wf_env_binds_typ : forall E x T, wf_env E -> binds x (bind_typ T) E -> wf_qtyp E T.
Proof. intros. eapply wf_env_binds; eauto. Qed.
Lemma wf_env_binds_qua : forall E X R, wf_env E -> binds X (bind_qua R) E -> wf_qua E R.
Proof. intros. eapply wf_env_binds; eauto. Qed.

Lemma binds_mid_cases : forall X (a : binding) Z b F E,
  uniq (F ++ Z ~ b ++ E) -> binds X a (F ++ Z ~ b ++ E) ->
  (X = Z /\ a = b) \/ (X <> Z /\ (binds X a F \/ binds X a E)).
Proof.
  intros. destruct (X == Z); subst.
  - left. split; auto. eapply binds_mid_eq; eauto.
  - right. split; auto. apply binds_app_1 in H0. destruct H0; auto.
    apply binds_app_1 in H0. destruct H0; auto.
    apply binds_one_1 in H0. congruence.
Qed.

(* ------------------------------------------------------------------ *)
(* Subqualifying                                                       *)

Lemma subqual_regular : forall E A B,
  subqual E A B -> wf_env E /\ wf_qua E A /\ wf_qua E B.
Proof. induction 1; des_and; repeat split; eauto using wf_qua. Qed.

Lemma subqual_refl : forall E Q, wf_env E -> wf_qua E Q -> subqual E Q Q.
Proof.
  induction 2.
  - apply subqual_lift_elem; auto. apply reflexive.
  - apply subqual_refl_qvar; eauto using wf_qua.
  - apply subqual_meet_intro; eauto using subqual.
  - apply subqual_join_elim; eauto using subqual.
Qed.

Lemma subqual_join_inv : forall E Q C, subqual E Q C ->
  forall R1 R2, Q = qua_join R1 R2 -> subqual E R1 C /\ subqual E R2 C.
Proof.
  induction 1; intros; subst; try discriminate;
  repeat match goal with
  | IH : forall _ _, qua_join _ _ = qua_join _ _ -> _ |- _ =>
      edestruct IH; [reflexivity|]; clear IH
  end;
  try match goal with H : wf_qua _ (qua_join _ _) |- _ => inversion H; subst end;
  try match goal with H : qua_join _ _ = qua_join _ _ |- _ => inversion H; subst end;
  split; eauto using subqual.
Qed.

Lemma subqual_meet_trans : forall E M C, subqual E M C ->
  forall A R1 R2, M = qua_meet R1 R2 -> wf_qua E A ->
  (forall C, subqual E R1 C -> subqual E A C) ->
  (forall C, subqual E R2 C -> subqual E A C) ->
  subqual E A C.
Proof.
  induction 1; intros; subst; try discriminate;
  try match goal with H : qua_meet _ _ = qua_meet _ _ |- _ => inversion H; subst end;
  eauto using subqual.
Qed.

Lemma subqual_trans : forall E A B C,
  subqual E A B -> subqual E B C -> subqual E A C.
Proof.
  intros E A B C H. revert C. induction H; intros C HBC.
  - eapply subqual_eval_intro with (Q' := qua_base top); simpl; eauto using subqual.
  - apply subqual_regular in HBC. des_and. apply subqual_bot; auto.
  - apply subqual_eval_elim with (Q' := Q') (b := b); eauto.
  - apply subqual_eval_intro with (Q' := Q') (b := b); eauto.
  - eapply subqual_eval_intro with (Q' := qua_base b2); simpl; eauto using subqual.
  - auto.
  - eapply subqual_trans_qvar; eauto.
  - destruct (subqual_join_inv _ _ _ HBC _ _ eq_refl). eauto.
  - destruct (subqual_join_inv _ _ _ HBC _ _ eq_refl). eauto.
  - apply subqual_join_elim; eauto.
  - apply subqual_meet_eliml; eauto.
  - apply subqual_meet_elimr; eauto.
  - eapply subqual_meet_trans; eauto.
    apply subqual_regular in H. des_and. auto.
Qed.

Definition qmap_sub (E E' : env) :=
  forall X R, binds X (bind_qua R) E ->
    exists R', binds X (bind_qua R') E' /\ (R' = R \/ subqual E' R' R).

Lemma qmap_sub_qmap : forall E E', qmap_sub E E' -> qmap E E'.
Proof. unfold qmap_sub, qmap. intros. destruct (H _ _ H0) as [? [? ?]]. eauto. Qed.
#[export] Hint Resolve qmap_sub_qmap : core.

Lemma subqual_env : forall E A B, subqual E A B ->
  forall E', wf_env E' -> qmap_sub E E' -> subqual E' A B.
Proof.
  induction 1; intros; eauto using subqual, wf_qua_env.
  match goal with Hm : qmap_sub _ _ |- _ => destruct (Hm _ _ H) as [R' [? [?|?]]] end; subst; eauto using subqual, subqual_trans.
Qed.

Lemma subqual_weaken : forall F G E A B,
  subqual (F ++ E) A B -> wf_env (F ++ G ++ E) -> subqual (F ++ G ++ E) A B.
Proof.
  intros. eapply subqual_env; eauto.
  unfold qmap_sub; intros. exists R. split; auto.
Qed.

Lemma subqual_weaken_head : forall G E A B,
  subqual E A B -> wf_env (G ++ E) -> subqual (G ++ E) A B.
Proof.
  intros. eapply subqual_env; eauto.
  unfold qmap_sub; intros. exists R. split; auto.
Qed.

Lemma subqual_narrow : forall F Z Q P E A B,
  subqual (F ++ Z ~ bind_qua Q ++ E) A B ->
  subqual E P Q ->
  wf_env (F ++ Z ~ bind_qua P ++ E) ->
  subqual (F ++ Z ~ bind_qua P ++ E) A B.
Proof.
  intros. eapply subqual_env; eauto.
  unfold qmap_sub; intros.
  assert (uniq (F ++ Z ~ bind_qua Q ++ E)) by
    (apply subqual_regular in H; des_and; auto).
  destruct (binds_mid_cases _ _ _ _ _ _ H3 H2) as [[? Heq]|[? [?|?]]].
  - inversion Heq; subst. exists P. split; auto. right.
    rewrite_alist ((F ++ Z ~ bind_qua P) ++ E).
    apply subqual_weaken_head; simpl_env; auto.
  - exists R; auto.
  - exists R; auto.
Qed.

Lemma concretize_subst : forall Q b Z R,
  concretize Q = Some b -> subst_qq Z R Q = Q.
Proof.
  induction Q; simpl; intros; try discriminate; auto;
  destruct (concretize Q1) eqn:?; destruct (concretize Q2) eqn:?; try discriminate;
  f_equal; eauto.
Qed.

(* ================================================================== *)

Scheme sub_mut := Induction for sub Sort Prop
  with subqtype_mut := Induction for subqtype Sort Prop.
Combined Scheme sub_subqtype_mut from sub_mut, subqtype_mut.

Lemma tmap_swap_sub : forall X A B E, tmap (X ~ bind_sub A ++ E) (X ~ bind_sub B ++ E).
Proof.
  unfold tmap; intros. destruct (binds_cons_inv _ _ _ _ _ H) as [[? Heq]|?]; subst; eauto.
Qed.
Lemma qmap_swap_sub : forall X A B E, qmap (X ~ bind_sub A ++ E) (X ~ bind_sub B ++ E).
Proof.
  unfold qmap; intros. destruct (binds_cons_inv _ _ _ _ _ H) as [[? Heq]|?]; subst; eauto.
  discriminate.
Qed.
Lemma tmap_swap_qua : forall X A B E, tmap (X ~ bind_qua A ++ E) (X ~ bind_qua B ++ E).
Proof.
  unfold tmap; intros. destruct (binds_cons_inv _ _ _ _ _ H) as [[? Heq]|?]; subst; eauto.
  discriminate.
Qed.
Lemma qmap_swap_qua : forall X A B E, qmap (X ~ bind_qua A ++ E) (X ~ bind_qua B ++ E).
Proof.
  unfold qmap; intros. destruct (binds_cons_inv _ _ _ _ _ H) as [[? Heq]|?]; subst; eauto.
Qed.
#[export] Hint Resolve tmap_swap_sub qmap_swap_sub tmap_swap_qua qmap_swap_qua : core.

Lemma sub_regular :
  (forall E S T, sub E S T -> wf_env E /\ wf_typ E S /\ wf_typ E T) /\
  (forall E S T, subqtype E S T -> wf_env E /\ wf_qtyp E S /\ wf_qtyp E T).
Proof.
  apply sub_subqtype_mut; intros; des_and;
  try match goal with H : subqual _ _ _ |- _ => destruct (subqual_regular _ _ _ H) as [? [? ?]] end;
  repeat split; eauto using wf_typ, wf_qtyp.
  all: match goal with H : forall X : atom, X `notin` ?L -> _ /\ _ /\ _ |- _ =>
    first [apply wf_typ_all with (L := L) | apply wf_typ_qall with (L := L)]; auto;
    intros X HX; destruct (H X HX) as [? [? ?]]; eauto using wf_qtyp_env end.
Qed.

Lemma sub_regular1 : forall E S T, sub E S T -> wf_env E /\ wf_typ E S /\ wf_typ E T.
Proof. apply sub_regular. Qed.
Lemma subqtype_regular : forall E S T, subqtype E S T -> wf_env E /\ wf_qtyp E S /\ wf_qtyp E T.
Proof. apply sub_regular. Qed.

Lemma sub_refl :
  (forall E T, wf_typ E T -> wf_env E -> sub E T T) /\
  (forall E T, wf_qtyp E T -> wf_env E -> subqtype E T T).
Proof.
  apply wf_typ_qtyp_mut; intros; eauto using sub, subqtype, subqual_refl, wf_typ.
  - apply sub_all with (L `union` dom E); auto.
    intros. apply H0; auto. apply wf_env_sub; auto.
  - apply sub_qall with (L `union` dom E); auto using subqual_refl.
    intros. apply H; auto. apply wf_env_qua; auto.
Qed.
Lemma sub_refl1 : forall E T, wf_env E -> wf_typ E T -> sub E T T.
Proof. intros. apply sub_refl; auto. Qed.
Lemma subqtype_refl : forall E T, wf_env E -> wf_qtyp E T -> subqtype E T T.
Proof. intros. apply sub_refl; auto. Qed.

(* generic environment change *)

Definition tmap_sub (E E' : env) :=
  forall X U, binds X (bind_sub U) E ->
    exists U', binds X (bind_sub U') E' /\
      (forall F T, sub (F ++ E') U T -> sub (F ++ E') U' T).

Lemma tmap_sub_tmap : forall E E', tmap_sub E E' -> tmap E E'.
Proof. unfold tmap_sub, tmap. intros. destruct (H _ _ H0) as [? [? ?]]. eauto. Qed.
#[export] Hint Resolve tmap_sub_tmap : core.

Lemma qmap_sub_ext : forall E E' X b,
  qmap_sub E E' -> wf_env (X ~ b ++ E') -> qmap_sub (X ~ b ++ E) (X ~ b ++ E').
Proof.
  unfold qmap_sub; intros.
  destruct (binds_cons_inv _ _ _ _ _ H1) as [[? Heq]|?]; subst.
  - exists R. split; auto.
  - destruct (H _ _ H2) as [R' [? [?|?]]]; exists R'; split; auto.
    right. apply subqual_weaken_head; auto.
Qed.

Lemma tmap_sub_ext : forall E E' X b,
  tmap_sub E E' -> tmap_sub (X ~ b ++ E) (X ~ b ++ E').
Proof.
  unfold tmap_sub; intros.
  destruct (binds_cons_inv _ _ _ _ _ H0) as [[? Heq]|?]; subst.
  - exists U. split; auto.
  - destruct (H _ _ H1) as [U' [? ?]]. exists U'. split; auto.
    intros. rewrite_alist ((F ++ X ~ b) ++ E'). apply H3. simpl_env. auto.
Qed.

Lemma sub_env :
  (forall E S T, sub E S T ->
     forall E', wf_env E' -> qmap_sub E E' -> tmap_sub E E' -> sub E' S T) /\
  (forall E S T, subqtype E S T ->
     forall E', wf_env E' -> qmap_sub E E' -> tmap_sub E E' -> subqtype E' S T).
Proof.
  apply sub_subqtype_mut; intros;
    eauto using sub, subqtype, subqual_env, wf_typ_env1.
  - destruct (H2 _ _ b) as [U' [? ?]]. eapply sub_trans_tvar; eauto.
    apply (H4 nil). simpl. auto.
  - apply sub_all with (L `union` dom E'); auto.
    intros. assert (wf_env (X ~ bind_sub T1 ++ E')).
    { apply wf_env_sub; auto. destruct (sub_regular1 _ _ _ s) as [? [? ?]].
      eapply wf_typ_env1; eauto. }
    apply H0; auto using qmap_sub_ext, tmap_sub_ext.
  - apply sub_qall with (L `union` dom E'); eauto using subqual_env.
    intros. assert (wf_env (X ~ bind_qua T1 ++ E')).
    { apply wf_env_qua; auto. destruct (subqual_regular _ _ _ s) as [? [? ?]].
      eapply wf_qua_env; eauto. }
    apply H; auto using qmap_sub_ext, tmap_sub_ext.
Qed.
Definition sub_env1 := proj1 sub_env.
Definition subqtype_env := proj2 sub_env.

Lemma qmap_sub_weaken : forall F G E, qmap_sub (F ++ E) (F ++ G ++ E).
Proof. unfold qmap_sub; intros. exists R. split; auto. Qed.
Lemma tmap_sub_weaken : forall F G E, tmap_sub (F ++ E) (F ++ G ++ E).
Proof. unfold tmap_sub; intros. exists U. split; auto. Qed.
Lemma qmap_sub_head : forall G E, qmap_sub E (G ++ E).
Proof. unfold qmap_sub; intros. exists R. split; auto. Qed.
Lemma tmap_sub_head : forall G E, tmap_sub E (G ++ E).
Proof. unfold tmap_sub; intros. exists U. split; auto. Qed.
#[export] Hint Resolve qmap_sub_weaken tmap_sub_weaken qmap_sub_head tmap_sub_head : core.

Lemma sub_weaken : forall F G E S T,
  sub (F ++ E) S T -> wf_env (F ++ G ++ E) -> sub (F ++ G ++ E) S T.
Proof. intros. eapply sub_env1; eauto. Qed.
Lemma subqtype_weaken : forall F G E S T,
  subqtype (F ++ E) S T -> wf_env (F ++ G ++ E) -> subqtype (F ++ G ++ E) S T.
Proof. intros. eapply subqtype_env; eauto. Qed.
Lemma sub_weaken_head : forall G E S T,
  sub E S T -> wf_env (G ++ E) -> sub (G ++ E) S T.
Proof. intros. eapply sub_env1; eauto. Qed.
Lemma subqtype_weaken_head : forall G E S T,
  subqtype E S T -> wf_env (G ++ E) -> subqtype (G ++ E) S T.
Proof. intros. eapply subqtype_env; eauto. Qed.

(* narrowing of qualifier bounds *)

Lemma qmap_sub_narrow_qua : forall F Z Q P E,
  uniq (F ++ Z ~ bind_qua Q ++ E) -> subqual E P Q ->
  wf_env (F ++ Z ~ bind_qua P ++ E) ->
  qmap_sub (F ++ Z ~ bind_qua Q ++ E) (F ++ Z ~ bind_qua P ++ E).
Proof.
  unfold qmap_sub; intros.
  destruct (binds_mid_cases _ _ _ _ _ _ H H2) as [[? Heq]|[? [?|?]]].
  - inversion Heq; subst. exists P. split; auto. right.
    rewrite_alist ((F ++ Z ~ bind_qua P) ++ E).
    apply subqual_weaken_head; simpl_env; auto.
  - exists R; auto.
  - exists R; auto.
Qed.

Lemma tmap_sub_narrow_qua : forall F Z Q P E,
  uniq (F ++ Z ~ bind_qua Q ++ E) ->
  tmap_sub (F ++ Z ~ bind_qua Q ++ E) (F ++ Z ~ bind_qua P ++ E).
Proof.
  unfold tmap_sub; intros.
  destruct (binds_mid_cases _ _ _ _ _ _ H H0) as [[? Heq]|[? [?|?]]].
  - discriminate.
  - exists U; auto.
  - exists U; auto.
Qed.

Lemma wf_env_narrow : forall F Z b b' E,
  wf_env (F ++ Z ~ b ++ E) ->
  qmap (Z ~ b ++ E) (Z ~ b' ++ E) -> tmap (Z ~ b ++ E) (Z ~ b' ++ E) ->
  wf_env (Z ~ b' ++ E) ->
  wf_env (F ++ Z ~ b' ++ E).
Proof.
  induction F as [|[Y c] F]; simpl; intros; auto.
  assert (Hq : qmap (F ++ Z ~ b ++ E) (F ++ Z ~ b' ++ E)).
  { unfold qmap in *; intros. apply binds_app_1 in H3. destruct H3; eauto.
    destruct (H0 _ _ H3). eauto. }
  assert (Ht : tmap (F ++ Z ~ b ++ E) (F ++ Z ~ b' ++ E)).
  { unfold tmap in *; intros. apply binds_app_1 in H3. destruct H3; eauto.
    destruct (H1 _ _ H3). eauto. }
  inversion H; subst.
  - apply wf_env_sub; eauto using wf_typ_env1. simpl_env in *. auto. eapply IHF; eauto.
  - apply wf_env_typ; eauto using wf_qtyp_env. simpl_env in *. auto. eapply IHF; eauto.
  - apply wf_env_qua; eauto using wf_qua_env. simpl_env in *. auto. eapply IHF; eauto.
Qed.

Lemma wf_env_narrow_qua : forall F Z Q P E,
  wf_env (F ++ Z ~ bind_qua Q ++ E) -> wf_qua E P ->
  wf_env (F ++ Z ~ bind_qua P ++ E).
Proof.
  intros. eapply wf_env_narrow; eauto.
  pose proof (wf_env_tail _ _ H). inversion H1; subst. apply wf_env_qua; auto.
Qed.

Lemma wf_env_narrow_sub : forall F Z Q P E,
  wf_env (F ++ Z ~ bind_sub Q ++ E) -> wf_typ E P ->
  wf_env (F ++ Z ~ bind_sub P ++ E).
Proof.
  intros. eapply wf_env_narrow; eauto.
  pose proof (wf_env_tail _ _ H). inversion H1; subst. apply wf_env_sub; auto.
Qed.

Lemma sub_narrow_qua :
  forall F Z Q P E S T,
  sub (F ++ Z ~ bind_qua Q ++ E) S T -> subqual E P Q ->
  sub (F ++ Z ~ bind_qua P ++ E) S T.
Proof.
  intros. destruct (sub_regular1 _ _ _ H) as [? _].
  destruct (subqual_regular _ _ _ H0) as [? [? ?]].
  assert (wf_env (F ++ Z ~ bind_qua P ++ E)) by eauto using wf_env_narrow_qua.
  eapply sub_env1; eauto using qmap_sub_narrow_qua, tmap_sub_narrow_qua.
Qed.

Lemma subqtype_narrow_qua :
  forall F Z Q P E S T,
  subqtype (F ++ Z ~ bind_qua Q ++ E) S T -> subqual E P Q ->
  subqtype (F ++ Z ~ bind_qua P ++ E) S T.
Proof.
  intros. destruct (subqtype_regular _ _ _ H) as [? _].
  destruct (subqual_regular _ _ _ H0) as [? [? ?]].
  assert (wf_env (F ++ Z ~ bind_qua P ++ E)) by eauto using wf_env_narrow_qua.
  eapply subqtype_env; eauto using qmap_sub_narrow_qua, tmap_sub_narrow_qua.
Qed.

(* transitivity and narrowing of type bounds *)

Definition transitivity_on (Q : typ) :=
  forall E S T, sub E S Q -> sub E Q T -> sub E S T.
Definition qtransitivity_on (Q : qtyp) :=
  forall E S T, subqtype E S Q -> subqtype E Q T -> subqtype E S T.

Lemma tmap_sub_narrow_sub : forall F Z Q P E,
  uniq (F ++ Z ~ bind_sub Q ++ E) -> sub E P Q -> transitivity_on Q ->
  tmap_sub (F ++ Z ~ bind_sub Q ++ E) (F ++ Z ~ bind_sub P ++ E).
Proof.
  unfold tmap_sub; intros.
  destruct (binds_mid_cases _ _ _ _ _ _ H H2) as [[? Heq]|[? [?|?]]].
  - inversion Heq; subst. exists P. split; auto.
    intros. unfold transitivity_on in H1. apply H1; auto.
    rewrite_alist ((F0 ++ F ++ Z ~ bind_sub P) ++ E).
    apply sub_weaken_head; auto. simpl_env.
    match goal with Hs : sub _ Q _ |- _ => destruct (sub_regular1 _ _ _ Hs) as [? _] end. auto.
  - exists U; auto.
  - exists U; auto.
Qed.

Lemma qmap_sub_narrow_sub : forall F Z Q P E,
  uniq (F ++ Z ~ bind_sub Q ++ E) ->
  qmap_sub (F ++ Z ~ bind_sub Q ++ E) (F ++ Z ~ bind_sub P ++ E).
Proof.
  unfold qmap_sub; intros.
  destruct (binds_mid_cases _ _ _ _ _ _ H H0) as [[? Heq]|[? [?|?]]].
  - discriminate.
  - exists R; auto.
  - exists R; auto.
Qed.

Lemma sub_narrow_aux : forall Q F Z P E S T,
  transitivity_on Q ->
  sub (F ++ Z ~ bind_sub Q ++ E) S T -> sub E P Q ->
  sub (F ++ Z ~ bind_sub P ++ E) S T.
Proof.
  intros. destruct (sub_regular1 _ _ _ H0) as [? _].
  destruct (sub_regular1 _ _ _ H1) as [? [? ?]].
  assert (wf_env (F ++ Z ~ bind_sub P ++ E)) by eauto using wf_env_narrow_sub.
  eapply sub_env1; eauto using qmap_sub_narrow_sub, tmap_sub_narrow_sub.
Qed.

Lemma subqtype_narrow_aux : forall Q F Z P E S T,
  transitivity_on Q ->
  subqtype (F ++ Z ~ bind_sub Q ++ E) S T -> sub E P Q ->
  subqtype (F ++ Z ~ bind_sub P ++ E) S T.
Proof.
  intros. destruct (subqtype_regular _ _ _ H0) as [? _].
  destruct (sub_regular1 _ _ _ H1) as [? [? ?]].
  assert (wf_env (F ++ Z ~ bind_sub P ++ E)) by eauto using wf_env_narrow_sub.
  eapply subqtype_env; eauto using qmap_sub_narrow_sub, tmap_sub_narrow_sub.
Qed.

Lemma sub_transitivity_aux :
  (forall Q, type Q -> transitivity_on Q) /\
  (forall Q, qtype Q -> qtransitivity_on Q).
Proof.
  apply type_qtype_mut; unfold transitivity_on, qtransitivity_on; intros.
  - (* top *)
    inversion H0; subst. apply sub_regular1 in H. des_and. apply sub_top; auto.
  - (* var *)
    remember (typ_fvar X) as Q. induction H; inversion HeqQ; subst; eauto using sub.
  - (* arrow *)
    remember (typ_arrow T1 T2) as Q. induction H1; inversion HeqQ; subst; eauto using sub.
    inversion H2; subst.
    + apply sub_top; auto. apply sub_regular1 in H2. des_and. auto.
      destruct (subqtype_regular _ _ _ H1) as [? [? ?]].
      destruct (subqtype_regular _ _ _ H3) as [? [? ?]]. eauto using wf_typ_arrow, wf_typ_sum, wf_typ_pair.
    + apply sub_arrow; eauto.
  - (* all *)
    remember (typ_all T1 T2) as Q. induction H1; inversion HeqQ; subst; eauto using sub.
    inversion H2; subst.
    + apply sub_top; auto. apply sub_regular1 in H2. des_and. auto.
      destruct (sub_regular1 _ _ _ (sub_all _ _ _ _ _ _ H1 H3)) as [? [? ?]]. auto.
    + apply sub_all with (L `union` L0 `union` L1); eauto.
      intros. apply H0 with X; auto.
      rewrite_alist (nil ++ X ~ bind_sub T0 ++ E).
      eapply subqtype_narrow_aux; eauto.
  - (* qall *)
    remember (typ_qall Q T) as Q'. induction H0; inversion HeqQ'; subst; eauto using sub.
    inversion H1; subst.
    + apply sub_top; auto. apply sub_regular1 in H1. des_and. auto.
      destruct (sub_regular1 _ _ _ (sub_qall _ _ _ _ _ _ H0 H2)) as [? [? ?]]. auto.
    + apply sub_qall with (L `union` L0 `union` L1); eauto using subqual_trans.
      intros. apply H with X; auto.
      rewrite_alist (nil ++ X ~ bind_qua T1 ++ E).
      eapply subqtype_narrow_qua; eauto.
  - (* sum *)
    remember (typ_sum T1 T2) as Q. induction H1; inversion HeqQ; subst; eauto using sub.
    inversion H2; subst.
    + apply sub_top; auto. apply sub_regular1 in H2. des_and. auto.
      destruct (subqtype_regular _ _ _ H1) as [? [? ?]].
      destruct (subqtype_regular _ _ _ H3) as [? [? ?]]. eauto using wf_typ_arrow, wf_typ_sum, wf_typ_pair.
    + apply sub_sum; eauto.
  - (* pair *)
    remember (typ_pair T1 T2) as Q. induction H1; inversion HeqQ; subst; eauto using sub.
    inversion H2; subst.
    + apply sub_top; auto. apply sub_regular1 in H2. des_and. auto.
      destruct (subqtype_regular _ _ _ H1) as [? [? ?]].
      destruct (subqtype_regular _ _ _ H3) as [? [? ?]]. eauto using wf_typ_arrow, wf_typ_sum, wf_typ_pair.
    + apply sub_pair; eauto.
  - (* qtyp *)
    inversion H0; subst. inversion H1; subst.
    apply sub_qtyp_qtyp; eauto using subqual_trans.
Qed.

Lemma sub_trans : forall E S Q T, sub E S Q -> sub E Q T -> sub E S T.
Proof.
  intros. destruct (sub_regular1 _ _ _ H) as [? [? ?]].
  eapply (proj1 sub_transitivity_aux); eauto using wf_typ_type1.
Qed.

Lemma subqtype_trans : forall E S Q T, subqtype E S Q -> subqtype E Q T -> subqtype E S T.
Proof.
  intros. destruct (subqtype_regular _ _ _ H) as [? [? ?]].
  eapply (proj2 sub_transitivity_aux); eauto using wf_qtyp_qtype.
Qed.

Lemma sub_narrow : forall F Z Q P E S T,
  sub (F ++ Z ~ bind_sub Q ++ E) S T -> sub E P Q ->
  sub (F ++ Z ~ bind_sub P ++ E) S T.
Proof.
  intros. eapply sub_narrow_aux; eauto. unfold transitivity_on. eauto using sub_trans.
Qed.

Lemma subqtype_narrow : forall F Z Q P E S T,
  subqtype (F ++ Z ~ bind_sub Q ++ E) S T -> sub E P Q ->
  subqtype (F ++ Z ~ bind_sub P ++ E) S T.
Proof.
  intros. eapply subqtype_narrow_aux; eauto. unfold transitivity_on. eauto using sub_trans.
Qed.

(* ================================================================== *)

Lemma wf_env_head_inv : forall x b E, wf_env (x ~ b ++ E) ->
  wf_env E /\ x `notin` dom E /\
  match b with
  | bind_sub T => wf_typ E T
  | bind_typ T => wf_qtyp E T
  | bind_qua Q => wf_qua E Q
  end.
Proof. intros. inversion H; subst; auto. Qed.

Ltac use_cof_ih :=
  let z := fresh "z" in let Hz := fresh "Hz" in
  intros z Hz;
  match goal with H : forall x : atom, x `notin` _ -> _ /\ _ |- _ =>
    let Ha := fresh in destruct (H z ltac:(auto)) as [_ Ha]; exact Ha end.

Lemma typing_regular : forall E e T, typing E e T -> wf_env E /\ expr e.
Proof.
  induction 1; des_and; split; auto using expr_var.
  all: try match goal with
  | H : forall x : atom, x `notin` ?L -> wf_env (x ~ _ ++ ?E) /\ _ |- wf_env ?E =>
      pick fresh y for L; destruct (H y ltac:(auto)) as [Hw _];
      apply wf_env_head_inv in Hw; simpl in Hw; des_and; auto
  end.
  all: try match goal with
  | H : forall x : atom, x `notin` ?L -> wf_env (x ~ ?b ++ ?E) /\ _ |- _ =>
      let y := fresh "y" in
      pick fresh y for L; destruct (H y ltac:(auto)) as [Hw _];
      apply wf_env_head_inv in Hw; simpl in Hw; des_and
  end.
  all: try match goal with
  | H : subqual _ _ _ |- _ => apply subqual_regular in H; des_and
  | H : sub _ _ _ |- _ => apply sub_regular1 in H; des_and
  end.
  - apply expr_abs with L; eauto using wf_qua_qual, wf_qtyp_qtype.
    use_cof_ih.
  - apply expr_app; auto.
  - apply expr_tabs with L; eauto using wf_qua_qual, wf_typ_type1.
    use_cof_ih.
  - apply expr_tapp; eauto using wf_typ_type1.
  - apply expr_qabs with L; eauto using wf_qua_qual.
    use_cof_ih.
  - apply expr_qapp; eauto using wf_qua_qual.
  - apply expr_let with L; auto. use_cof_ih.
  - apply expr_inl; eauto using wf_qua_qual.
  - apply expr_inr; eauto using wf_qua_qual.
  - apply expr_case with L; auto.
    + use_cof_ih.
    + use_cof_ih.
  - apply expr_pair; eauto using wf_qua_qual.
  - apply expr_first; auto.
  - apply expr_second; auto.
  - apply expr_upqual; eauto using wf_qua_qual.
  - apply expr_check; eauto using wf_qua_qual.
Qed.

Ltac head_wf H y :=
  let Hw := fresh "Hw" in
  destruct (typing_regular _ _ _ (H y ltac:(auto))) as [Hw _];
  apply wf_env_head_inv in Hw; simpl in Hw; des_and.

Definition xmap (E E' : env) :=
  forall x T, binds x (bind_typ T) E -> binds x (bind_typ T) E'.

Lemma xmap_ext : forall E E' X b, xmap E E' -> xmap (X ~ b ++ E) (X ~ b ++ E').
Proof.
  unfold xmap; intros. destruct (binds_cons_inv _ _ _ _ _ H0) as [[? ?]|?]; subst; auto.
Qed.
#[export] Hint Resolve xmap_ext qmap_sub_ext tmap_sub_ext : core.

Lemma typing_env : forall E e T, typing E e T ->
  forall E', wf_env E' -> xmap E E' -> qmap_sub E E' -> tmap_sub E E' -> typing E' e T.
Proof.
  induction 1; intros.
  - apply typing_var; auto.
  - pick fresh y for L. head_wf H0 y.
    apply typing_abs with (L `union` dom E'); eauto using wf_qua_env.
    intros. assert (wf_env (x ~ bind_typ V ++ E')) by (apply wf_env_typ; eauto using wf_qtyp_env).
    apply H1; auto.
  - eapply typing_app; eauto.
  - pick fresh y for L. head_wf H0 y.
    apply typing_tabs with (L `union` dom E'); eauto using wf_qua_env.
    intros. assert (wf_env (X ~ bind_sub V ++ E')) by (apply wf_env_sub; eauto using wf_typ_env1).
    apply H1; auto.
  - eapply typing_tapp; eauto using sub_env1.
  - pick fresh y for L. head_wf H0 y.
    apply typing_qabs with (L `union` dom E'); eauto using wf_qua_env.
    intros. assert (wf_env (X ~ bind_qua Q ++ E')) by (apply wf_env_qua; eauto using wf_qua_env).
    apply H1; auto.
  - eapply typing_qapp; eauto using subqual_env.
  - eapply typing_sub; eauto using subqtype_env.
  - pick fresh y for L. head_wf H0 y.
    apply typing_let with (L `union` dom E') T1; eauto.
    intros. assert (wf_env (x ~ bind_typ T1 ++ E')) by (apply wf_env_typ; eauto using wf_qtyp_env).
    apply H1; auto.
  - apply typing_inl; eauto using wf_qua_env, wf_qtyp_env.
  - apply typing_inr; eauto using wf_qua_env, wf_qtyp_env.
  - pick fresh y for L. head_wf H0 y. head_wf H2 y.
    apply typing_case with (L `union` dom E') Q T1 T2; eauto.
    + intros. assert (wf_env (x ~ bind_typ T1 ++ E')) by (apply wf_env_typ; eauto using wf_qtyp_env).
      apply H1; auto.
    + intros. assert (wf_env (x ~ bind_typ T2 ++ E')) by (apply wf_env_typ; eauto using wf_qtyp_env).
      apply H3; auto.
  - apply typing_pair; eauto using wf_qua_env.
  - eapply typing_first; eauto.
  - eapply typing_second; eauto.
  - eapply typing_upqual; eauto using subqual_env.
  - eapply typing_check; eauto using subqual_env.
Qed.

Lemma xmap_weaken : forall F G E, xmap (F ++ E) (F ++ G ++ E).
Proof. unfold xmap; intros. auto. Qed.
Lemma xmap_head : forall G E, xmap E (G ++ E).
Proof. unfold xmap; intros. auto. Qed.
#[export] Hint Resolve xmap_weaken xmap_head : core.

Lemma typing_weaken : forall F G E e T,
  typing (F ++ E) e T -> wf_env (F ++ G ++ E) -> typing (F ++ G ++ E) e T.
Proof. intros. eapply typing_env; eauto. Qed.
Lemma typing_weaken_head : forall G E e T,
  typing E e T -> wf_env (G ++ E) -> typing (G ++ E) e T.
Proof. intros. eapply typing_env; eauto. Qed.

Lemma binds_remove_kind : forall X (a : binding) z b F E,
  binds X a (F ++ z ~ b ++ E) -> a <> b -> binds X a (F ++ E).
Proof.
  intros. apply binds_app_1 in H. destruct H; auto.
  apply binds_app_1 in H. destruct H; auto.
  apply binds_one_2 in H. congruence.
Qed.

Lemma binds_change_kind : forall X (a : binding) z b b' F E,
  binds X a (F ++ z ~ b ++ E) -> a <> b -> binds X a (F ++ z ~ b' ++ E).
Proof.
  intros. apply binds_app_1 in H. destruct H; auto.
  apply binds_app_1 in H. destruct H; auto.
  apply binds_one_2 in H. congruence.
Qed.

Lemma xmap_narrow : forall F Z b b' E, (forall T, b <> bind_typ T) ->
  xmap (F ++ Z ~ b ++ E) (F ++ Z ~ b' ++ E).
Proof.
  unfold xmap; intros. eapply binds_change_kind; eauto.

Qed.

Lemma typing_narrow_sub : forall F Z Q P E e T,
  typing (F ++ Z ~ bind_sub Q ++ E) e T -> sub E P Q ->
  typing (F ++ Z ~ bind_sub P ++ E) e T.
Proof.
  intros. destruct (typing_regular _ _ _ H) as [? _].
  destruct (sub_regular1 _ _ _ H0) as [? [? ?]].
  assert (wf_env (F ++ Z ~ bind_sub P ++ E)) by eauto using wf_env_narrow_sub.
  eapply typing_env; eauto using qmap_sub_narrow_sub, tmap_sub_narrow_sub.
  - apply xmap_narrow. intros. discriminate.
  - apply tmap_sub_narrow_sub; auto. unfold transitivity_on. eauto using sub_trans.
Qed.

Lemma typing_narrow_qua : forall F Z Q P E e T,
  typing (F ++ Z ~ bind_qua Q ++ E) e T -> subqual E P Q ->
  typing (F ++ Z ~ bind_qua P ++ E) e T.
Proof.
  intros. destruct (typing_regular _ _ _ H) as [? _].
  destruct (subqual_regular _ _ _ H0) as [? [? ?]].
  assert (wf_env (F ++ Z ~ bind_qua P ++ E)) by eauto using wf_env_narrow_qua.
  eapply typing_env; eauto using qmap_sub_narrow_qua, tmap_sub_narrow_qua.
  apply xmap_narrow. intros. discriminate.
Qed.

(* strengthening: removing a term binding *)

Lemma qmap_sub_remove_typ : forall F z U E,
  qmap_sub (F ++ z ~ bind_typ U ++ E) (F ++ E).
Proof.
  unfold qmap_sub; intros. exists R. split; auto.
  eapply binds_remove_kind; eauto. discriminate.
Qed.
Lemma tmap_sub_remove_typ : forall F z U E,
  tmap_sub (F ++ z ~ bind_typ U ++ E) (F ++ E).
Proof.
  unfold tmap_sub; intros. exists U0. split; auto.
  eapply binds_remove_kind; eauto. discriminate.
Qed.
#[export] Hint Resolve qmap_sub_remove_typ tmap_sub_remove_typ : core.

Lemma wf_env_strengthen : forall F z U E,
  wf_env (F ++ z ~ bind_typ U ++ E) -> wf_env (F ++ E).
Proof.
  induction F as [|[Y c] F]; intros.
  - simpl in *. inversion H; auto.
  - simpl_env in *. inversion H; subst; change ((z, bind_typ U) :: E) with (z ~ bind_typ U ++ E) in *.
    + apply wf_env_sub; [eapply IHF; eauto | eapply wf_typ_env1; eauto using qmap_sub_qmap, tmap_sub_tmap, qmap_sub_remove_typ, tmap_sub_remove_typ | simpl_env in *; fsetdec].
    + apply wf_env_typ; [eapply IHF; eauto | eapply wf_qtyp_env; eauto using qmap_sub_qmap, tmap_sub_tmap, qmap_sub_remove_typ, tmap_sub_remove_typ | simpl_env in *; fsetdec].
    + apply wf_env_qua; [eapply IHF; eauto | eapply wf_qua_env; eauto using qmap_sub_qmap, tmap_sub_tmap, qmap_sub_remove_typ, tmap_sub_remove_typ | simpl_env in *; fsetdec].
Qed.

Lemma subqual_strengthen : forall F z U E A B,
  subqual (F ++ z ~ bind_typ U ++ E) A B -> subqual (F ++ E) A B.
Proof.
  intros. destruct (subqual_regular _ _ _ H) as [? _].
  eapply subqual_env; eauto using wf_env_strengthen.
Qed.
Lemma sub_strengthen : forall F z U E S T,
  sub (F ++ z ~ bind_typ U ++ E) S T -> sub (F ++ E) S T.
Proof.
  intros. destruct (sub_regular1 _ _ _ H) as [? _].
  eapply sub_env1; eauto using wf_env_strengthen.
Qed.
Lemma subqtype_strengthen : forall F z U E S T,
  subqtype (F ++ z ~ bind_typ U ++ E) S T -> subqtype (F ++ E) S T.
Proof.
  intros. destruct (subqtype_regular _ _ _ H) as [? _].
  eapply subqtype_env; eauto using wf_env_strengthen.
Qed.
Lemma wf_qua_strengthen : forall F z U E Q,
  wf_qua (F ++ z ~ bind_typ U ++ E) Q -> wf_qua (F ++ E) Q.
Proof. intros. eapply wf_qua_env; eauto. Qed.
Lemma wf_qtyp_strengthen : forall F z U E T,
  wf_qtyp (F ++ z ~ bind_typ U ++ E) T -> wf_qtyp (F ++ E) T.
Proof. intros. eapply wf_qtyp_env; eauto. Qed.

(* ================================================================== *)

Lemma wf_typ_closed : forall E T, wf_typ E T -> closed_t 0 T.
Proof. intros. apply type_closed_t. eapply wf_typ_type1; eauto. Qed.
Lemma wf_qua_closed : forall E Q, wf_qua E Q -> closed_q 0 Q.
Proof. intros. apply qual_closed. eapply wf_qua_qual; eauto. Qed.

Lemma wf_env_tail_mid : forall F Z b E, wf_env (F ++ Z ~ b ++ E) ->
  wf_env E /\ Z `notin` dom E /\
  match b with
  | bind_sub T => wf_typ E T
  | bind_typ T => wf_qtyp E T
  | bind_qua Q => wf_qua E Q
  end.
Proof. intros. apply wf_env_tail in H. apply wf_env_head_inv in H. auto. Qed.

Lemma notin_fv_wf_typ : forall E T X, wf_typ E T -> X `notin` dom E -> X `notin` fv_t T.
Proof. intros. apply wf_typ_fv1 in H. fsetdec. Qed.
Lemma notin_fv_wf_qtyp : forall E T X, wf_qtyp E T -> X `notin` dom E -> X `notin` fv_qt T.
Proof. intros. apply wf_qtyp_fv in H. fsetdec. Qed.
Lemma notin_fv_wf_qua : forall E Q X, wf_qua E Q -> X `notin` dom E -> X `notin` fv_q Q.
Proof. intros. apply wf_qua_fv in H. fsetdec. Qed.

Lemma binds_mid_split : forall X (a : binding) F Z b E,
  binds X a (F ++ Z ~ b ++ E) -> binds X a F \/ (X = Z /\ a = b) \/ binds X a E.
Proof.
  intros. apply binds_app_1 in H. destruct H; auto.
  apply binds_app_1 in H. destruct H; auto.
  right. left. split. eapply binds_one_1; eauto. eapply binds_one_2; eauto.
Qed.

(* ------------------------------------------------------------------ *)
(* Type substitution                                                   *)

Lemma wf_qua_subst_tb : forall F Z Q P E A,
  wf_qua (F ++ Z ~ bind_sub Q ++ E) A -> wf_qua (map (subst_tb Z P) F ++ E) A.
Proof.
  intros. eapply wf_qua_env; eauto. unfold qmap; intros. exists R.
  destruct (binds_mid_split _ _ _ _ _ _ H0) as [?|[[? ?]|?]].
  - apply binds_app_2. apply (binds_map_2 _ _ (subst_tb Z P) _ _ _ H1).
  - discriminate.
  - apply binds_app_3. auto.
Qed.

Lemma wf_typ_subst_tb :
  (forall E0 T, wf_typ E0 T -> forall F Z U0 G P,
     E0 = F ++ Z ~ bind_sub U0 ++ G -> wf_typ G P ->
     wf_typ (map (subst_tb Z P) F ++ G) (subst_tt Z P T)) /\
  (forall E0 T, wf_qtyp E0 T -> forall F Z U0 G P,
     E0 = F ++ Z ~ bind_sub U0 ++ G -> wf_typ G P ->
     wf_qtyp (map (subst_tb Z P) F ++ G) (subst_tqt Z P T)).
Proof.
  apply wf_typ_qtyp_mut; intros; subst; simpl.
  - apply wf_typ_top.
  - des_eq.
    + apply wf_typ_weaken_head; auto.
    + destruct (binds_mid_split _ _ _ _ _ _ b) as [?|[[? ?]|?]].
      * apply wf_typ_var with (subst_tt Z P U). apply binds_app_2.
        apply (binds_map_2 _ _ (subst_tb Z P) _ _ _ H).
      * congruence.
      * apply wf_typ_var with U. apply binds_app_3. auto.
  - apply wf_typ_arrow; eauto.
  - apply wf_typ_all with (L `union` singleton Z); eauto.
    intros. rewrite <- subst_tqt_open_tqt_var; eauto using wf_typ_closed.
    rewrite_alist (map (subst_tb Z P) (X ~ bind_sub T1 ++ F) ++ G).
    eapply H0; eauto; simpl_env; reflexivity.
  - apply wf_typ_qall with (L `union` singleton Z); eauto using wf_qua_subst_tb.
    intros. rewrite <- subst_tqt_open_qqt_var; eauto using wf_typ_closed.
    rewrite_alist (map (subst_tb Z P) (X ~ bind_qua T1 ++ F) ++ G).
    eapply H; eauto; simpl_env; reflexivity.
  - apply wf_typ_sum; eauto.
  - apply wf_typ_pair; eauto.
  - apply wf_qtyp_qtyp; eauto using wf_qua_subst_tb.
Qed.

Lemma wf_typ_subst_tb1 : forall F Z Q E P T,
  wf_typ (F ++ Z ~ bind_sub Q ++ E) T -> wf_typ E P ->
  wf_typ (map (subst_tb Z P) F ++ E) (subst_tt Z P T).
Proof. intros. eapply wf_typ_subst_tb; eauto. Qed.
Lemma wf_qtyp_subst_tb : forall F Z Q E P T,
  wf_qtyp (F ++ Z ~ bind_sub Q ++ E) T -> wf_typ E P ->
  wf_qtyp (map (subst_tb Z P) F ++ E) (subst_tqt Z P T).
Proof. intros. eapply wf_typ_subst_tb; eauto. Qed.

Lemma wf_env_subst_tb : forall F Z Q E P,
  wf_env (F ++ Z ~ bind_sub Q ++ E) -> wf_typ E P ->
  wf_env (map (subst_tb Z P) F ++ E).
Proof.
  induction F as [|[Y c] F]; intros.
  - simpl in *. inversion H; auto.
  - simpl_env in *. inversion H; subst;
    change ((Z, bind_sub Q) :: E) with (Z ~ bind_sub Q ++ E) in *; simpl.
    + apply wf_env_sub; eauto using wf_typ_subst_tb1; simpl_env in *; fsetdec.
    + apply wf_env_typ; eauto using wf_qtyp_subst_tb; simpl_env in *; fsetdec.
    + apply wf_env_qua; eauto using wf_qua_subst_tb; simpl_env in *; fsetdec.
Qed.

Lemma subqual_subst_tb : forall F Z Q E P A B,
  subqual (F ++ Z ~ bind_sub Q ++ E) A B -> wf_typ E P ->
  subqual (map (subst_tb Z P) F ++ E) A B.
Proof.
  intros. destruct (subqual_regular _ _ _ H) as [? _].
  eapply subqual_env; eauto using wf_env_subst_tb.
  unfold qmap_sub; intros. exists R. split; auto.
  destruct (binds_mid_split _ _ _ _ _ _ H2) as [?|[[? ?]|?]].
  - apply binds_app_2. apply (binds_map_2 _ _ (subst_tb Z P) _ _ _ H3).
  - discriminate.
  - apply binds_app_3. auto.
Qed.

Lemma sub_subst_tb :
  (forall E0 S T, sub E0 S T -> forall F Z U0 G P,
     E0 = F ++ Z ~ bind_sub U0 ++ G -> sub G P U0 ->
     sub (map (subst_tb Z P) F ++ G) (subst_tt Z P S) (subst_tt Z P T)) /\
  (forall E0 S T, subqtype E0 S T -> forall F Z U0 G P,
     E0 = F ++ Z ~ bind_sub U0 ++ G -> sub G P U0 ->
     subqtype (map (subst_tb Z P) F ++ G) (subst_tqt Z P S) (subst_tqt Z P T)).
Proof.
  apply sub_subqtype_mut; intros;
  match goal with Hsub : sub ?G ?P ?U0, Heq : _ = _ ++ ?Z ~ bind_sub ?U0 ++ ?G |- _ =>
    destruct (sub_regular1 _ _ _ Hsub) as [? [? ?]] end; subst; simpl.
  - apply sub_top; eauto using wf_env_subst_tb, wf_typ_subst_tb1.
  - assert (wf_env (map (subst_tb Z P) F ++ G)) by eauto using wf_env_subst_tb.
    des_eq.
    + apply sub_refl1; auto. apply wf_typ_weaken_head; auto.
    + apply sub_refl_tvar; auto.
      pose proof (wf_typ_subst_tb1 _ _ _ _ P _ w0 ltac:(eassumption)) as Hx. simpl in Hx. des_eq.
  - assert (Hw : wf_env (F ++ Z ~ bind_sub U0 ++ G)) by
      (destruct (sub_regular1 _ _ _ s); auto).
    assert (wf_env (map (subst_tb Z P) F ++ G)) by eauto using wf_env_subst_tb.
    destruct (wf_env_tail_mid _ _ _ _ Hw) as [? [? ?]].
    des_eq.
    + assert (U = U0).
      { assert (Hb : binds Z (bind_sub U) (F ++ Z ~ bind_sub U0 ++ G)) by auto.
        apply binds_mid_eq in Hb; auto. congruence. }
      subst.
      specialize (H F Z U0 G P eq_refl ltac:(eassumption)).
      rewrite (subst_tt_fresh1 U0) in H; eauto using notin_fv_wf_typ.
      eapply sub_trans; eauto. apply sub_weaken_head; auto.
    + destruct (binds_mid_split _ _ _ _ _ _ b) as [?|[[? ?]|?]].
      * apply sub_trans_tvar with (subst_tt Z P U); eauto.
        apply binds_app_2. apply (binds_map_2 _ _ (subst_tb Z P) _ _ _ ltac:(eassumption)).
      * congruence.
      * apply sub_trans_tvar with U; eauto.
        specialize (H F Z U0 G P eq_refl ltac:(eassumption)).
        rewrite (subst_tt_fresh1 U) in H; auto.
        eapply notin_fv_wf_typ; eauto. eapply wf_env_binds_sub; eauto.
  - apply sub_arrow; eauto.
  - apply sub_all with (L `union` singleton Z); eauto.
    intros. rewrite <- 2 subst_tqt_open_tqt_var; eauto using wf_typ_closed.
    rewrite_alist (map (subst_tb Z P) (X ~ bind_sub T1 ++ F) ++ G).
    eapply H0; eauto; simpl_env; reflexivity.
  - apply sub_qall with (L `union` singleton Z); eauto using subqual_subst_tb.
    intros. rewrite <- 2 subst_tqt_open_qqt_var; eauto using wf_typ_closed.
    rewrite_alist (map (subst_tb Z P) (X ~ bind_qua T1 ++ F) ++ G).
    eapply H; eauto; simpl_env; reflexivity.
  - apply sub_sum; eauto.
  - apply sub_pair; eauto.
  - apply sub_qtyp_qtyp; eauto using subqual_subst_tb.
Qed.

Lemma sub_subst_tb1 : forall F Z Q E P S T,
  sub (F ++ Z ~ bind_sub Q ++ E) S T -> sub E P Q ->
  sub (map (subst_tb Z P) F ++ E) (subst_tt Z P S) (subst_tt Z P T).
Proof. intros. eapply sub_subst_tb; eauto. Qed.
Lemma subqtype_subst_tb : forall F Z Q E P S T,
  subqtype (F ++ Z ~ bind_sub Q ++ E) S T -> sub E P Q ->
  subqtype (map (subst_tb Z P) F ++ E) (subst_tqt Z P S) (subst_tqt Z P T).
Proof. intros. eapply sub_subst_tb; eauto. Qed.

(* ------------------------------------------------------------------ *)
(* Qualifier substitution                                              *)

Lemma wf_qua_subst_qb : forall E0 A, wf_qua E0 A -> forall F Z U0 G R,
  E0 = F ++ Z ~ bind_qua U0 ++ G -> wf_qua G R ->
  wf_qua (map (subst_qb Z R) F ++ G) (subst_qq Z R A).
Proof.
  induction 1; intros; subst; simpl; eauto using wf_qua.
  des_eq.
  - apply wf_qua_weaken_head; auto.
  - destruct (binds_mid_split _ _ _ _ _ _ H) as [?|[[? ?]|?]].
    + apply wf_qua_fvar with (subst_qq Z R0 R). apply binds_app_2.
      apply (binds_map_2 _ _ (subst_qb Z R0) _ _ _ ltac:(eassumption)).
    + congruence.
    + apply wf_qua_fvar with R. apply binds_app_3. auto.
Qed.

Lemma wf_qua_subst_qb1 : forall F Z U0 G R A,
  wf_qua (F ++ Z ~ bind_qua U0 ++ G) A -> wf_qua G R ->
  wf_qua (map (subst_qb Z R) F ++ G) (subst_qq Z R A).
Proof. intros. eapply wf_qua_subst_qb; eauto. Qed.

Lemma wf_typ_subst_qb :
  (forall E0 T, wf_typ E0 T -> forall F Z U0 G R,
     E0 = F ++ Z ~ bind_qua U0 ++ G -> wf_qua G R ->
     wf_typ (map (subst_qb Z R) F ++ G) (subst_qt Z R T)) /\
  (forall E0 T, wf_qtyp E0 T -> forall F Z U0 G R,
     E0 = F ++ Z ~ bind_qua U0 ++ G -> wf_qua G R ->
     wf_qtyp (map (subst_qb Z R) F ++ G) (subst_qqt Z R T)).
Proof.
  apply wf_typ_qtyp_mut; intros; subst; simpl.
  - apply wf_typ_top.
  - destruct (binds_mid_split _ _ _ _ _ _ b) as [?|[[? ?]|?]].
    + apply wf_typ_var with (subst_qt Z R U). apply binds_app_2.
      apply (binds_map_2 _ _ (subst_qb Z R) _ _ _ H).
    + congruence.
    + apply wf_typ_var with U. apply binds_app_3. auto.
  - apply wf_typ_arrow; eauto.
  - apply wf_typ_all with (L `union` singleton Z); eauto.
    intros. rewrite <- subst_qqt_open_tqt_var.
    rewrite_alist (map (subst_qb Z R) (X ~ bind_sub T1 ++ F) ++ G).
    eapply H0; eauto; simpl_env; reflexivity.
  - apply wf_typ_qall with (L `union` singleton Z); eauto using wf_qua_subst_qb1.
    intros. rewrite <- subst_qqt_open_qqt_var; eauto using wf_qua_closed.
    rewrite_alist (map (subst_qb Z R) (X ~ bind_qua T1 ++ F) ++ G).
    eapply H; eauto; simpl_env; reflexivity.
  - apply wf_typ_sum; eauto.
  - apply wf_typ_pair; eauto.
  - apply wf_qtyp_qtyp; eauto using wf_qua_subst_qb1.
Qed.

Lemma wf_typ_subst_qb1 : forall F Z U0 G R T,
  wf_typ (F ++ Z ~ bind_qua U0 ++ G) T -> wf_qua G R ->
  wf_typ (map (subst_qb Z R) F ++ G) (subst_qt Z R T).
Proof. intros. eapply wf_typ_subst_qb; eauto. Qed.
Lemma wf_qtyp_subst_qb : forall F Z U0 G R T,
  wf_qtyp (F ++ Z ~ bind_qua U0 ++ G) T -> wf_qua G R ->
  wf_qtyp (map (subst_qb Z R) F ++ G) (subst_qqt Z R T).
Proof. intros. eapply wf_typ_subst_qb; eauto. Qed.

Lemma wf_env_subst_qb : forall F Z Q E R,
  wf_env (F ++ Z ~ bind_qua Q ++ E) -> wf_qua E R ->
  wf_env (map (subst_qb Z R) F ++ E).
Proof.
  induction F as [|[Y c] F]; intros.
  - simpl in *. inversion H; auto.
  - simpl_env in *. inversion H; subst;
    change ((Z, bind_qua Q) :: E) with (Z ~ bind_qua Q ++ E) in *; simpl.
    + apply wf_env_sub; eauto using wf_typ_subst_qb1; simpl_env in *; fsetdec.
    + apply wf_env_typ; eauto using wf_qtyp_subst_qb; simpl_env in *; fsetdec.
    + apply wf_env_qua; eauto using wf_qua_subst_qb1; simpl_env in *; fsetdec.
Qed.

Lemma subqual_subst_qb : forall E0 A B, subqual E0 A B -> forall F Z U0 G R',
  E0 = F ++ Z ~ bind_qua U0 ++ G -> subqual G R' U0 ->
  subqual (map (subst_qb Z R') F ++ G) (subst_qq Z R' A) (subst_qq Z R' B).
Proof.
  intros E0 A B H. induction H; intros F Z U0 G R' Heq Hs.
  all: destruct (subqual_regular _ _ _ Hs) as [? [? ?]]; subst; simpl.
  all: try match goal with Hw : wf_env (?F ++ ?Z ~ bind_qua ?U0 ++ ?G), Hs : subqual ?G ?R ?U0 |- _ =>
    assert (wf_env (map (subst_qb Z R) F ++ G)) by eauto using wf_env_subst_qb end.
  - apply subqual_top; eauto using wf_qua_subst_qb1.
  - apply subqual_bot; eauto using wf_qua_subst_qb1.
  - apply subqual_eval_elim with (Q' := Q') (b := b); auto.
    + rewrite <- (concretize_subst Q' b Z R'); eauto.
    + specialize (IHsubqual2 _ _ _ _ _ eq_refl Hs). simpl in *. auto.
  - apply subqual_eval_intro with (Q' := Q') (b := b); auto.
    + rewrite <- (concretize_subst Q' b Z R'); eauto.
    + specialize (IHsubqual2 _ _ _ _ _ eq_refl Hs). simpl in *. auto.
  - apply subqual_lift_elem; auto.
  - des_eq.
    + apply subqual_refl; auto. apply wf_qua_weaken_head; auto.
    + apply subqual_refl_qvar; auto.
      pose proof (wf_qua_subst_qb1 _ _ _ _ R' _ H0 ltac:(eassumption)) as Hx.
      simpl in Hx. des_eq.
  - assert (Hw : wf_env (F ++ Z ~ bind_qua U0 ++ G)) by
      (destruct (subqual_regular _ _ _ H0); auto).
    assert (wf_env (map (subst_qb Z R') F ++ G)) by eauto using wf_env_subst_qb.
    destruct (wf_env_tail_mid _ _ _ _ Hw) as [? [? ?]].
    specialize (IHsubqual F Z U0 G R' eq_refl Hs).
    des_eq.
    + assert (R = U0).
      { assert (Hb : binds Z (bind_qua R) (F ++ Z ~ bind_qua U0 ++ G)) by auto.
        apply binds_mid_eq in Hb; auto. congruence. }
      subst.
      rewrite (subst_qq_fresh Z R' U0) in IHsubqual; eauto using notin_fv_wf_qua.
      eapply subqual_trans; eauto. apply subqual_weaken_head; auto.
    + destruct (binds_mid_split _ _ _ _ _ _ H) as [?|[[? ?]|?]].
      * apply subqual_trans_qvar with (subst_qq Z R' R); eauto.
        apply binds_app_2. apply (binds_map_2 _ _ (subst_qb Z R') _ _ _ ltac:(eassumption)).
      * congruence.
      * apply subqual_trans_qvar with R; eauto.
        rewrite (subst_qq_fresh Z R' R) in IHsubqual; auto.
        eapply notin_fv_wf_qua; eauto. eapply wf_env_binds_qua; eauto.
  - apply subqual_join_inl; eauto using wf_qua_subst_qb1.
  - apply subqual_join_inr; eauto using wf_qua_subst_qb1.
  - apply subqual_join_elim; eauto.
  - apply subqual_meet_eliml; eauto using wf_qua_subst_qb1.
  - apply subqual_meet_elimr; eauto using wf_qua_subst_qb1.
  - apply subqual_meet_intro; eauto.
Qed.

Lemma subqual_subst_qb1 : forall F Z U0 G R A B,
  subqual (F ++ Z ~ bind_qua U0 ++ G) A B -> subqual G R U0 ->
  subqual (map (subst_qb Z R) F ++ G) (subst_qq Z R A) (subst_qq Z R B).
Proof. intros. eapply subqual_subst_qb; eauto. Qed.

Lemma sub_subst_qb :
  (forall E0 S T, sub E0 S T -> forall F Z U0 G R',
     E0 = F ++ Z ~ bind_qua U0 ++ G -> subqual G R' U0 ->
     sub (map (subst_qb Z R') F ++ G) (subst_qt Z R' S) (subst_qt Z R' T)) /\
  (forall E0 S T, subqtype E0 S T -> forall F Z U0 G R',
     E0 = F ++ Z ~ bind_qua U0 ++ G -> subqual G R' U0 ->
     subqtype (map (subst_qb Z R') F ++ G) (subst_qqt Z R' S) (subst_qqt Z R' T)).
Proof.
  apply sub_subqtype_mut; intros;
  match goal with Hsub : subqual ?G ?P ?U0, Heq : _ = _ ++ ?Z ~ bind_qua ?U0 ++ ?G |- _ =>
    destruct (subqual_regular _ _ _ Hsub) as [? [? ?]] end; subst; simpl.
  - apply sub_top; eauto using wf_env_subst_qb, wf_typ_subst_qb1.
  - apply sub_refl_tvar; eauto using wf_env_subst_qb.
    pose proof (wf_typ_subst_qb1 _ _ _ _ R' _ w0 ltac:(eassumption)) as Hx. simpl in Hx. auto.
  - assert (Hw : wf_env (F ++ Z ~ bind_qua U0 ++ G)) by
      (destruct (sub_regular1 _ _ _ s); auto).
    specialize (H F Z U0 G R' eq_refl ltac:(eassumption)).
    destruct (binds_mid_split _ _ _ _ _ _ b) as [?|[[? ?]|?]].
    + apply sub_trans_tvar with (subst_qt Z R' U); eauto.
      apply binds_app_2. apply (binds_map_2 _ _ (subst_qb Z R') _ _ _ ltac:(eassumption)).
    + congruence.
    + apply sub_trans_tvar with U; eauto.
      rewrite (subst_qt_fresh1 U) in H; auto.
      eapply notin_fv_wf_typ.
      * eapply (wf_env_binds_sub G); eauto.
      * destruct (wf_env_tail_mid _ _ _ _ Hw) as [? [? ?]]. auto.
  - apply sub_arrow; eauto.
  - apply sub_all with (L `union` singleton Z); eauto.
    intros. rewrite <- 2 subst_qqt_open_tqt_var.
    rewrite_alist (map (subst_qb Z R') (X ~ bind_sub T1 ++ F) ++ G).
    eapply H0; eauto; simpl_env; reflexivity.
  - apply sub_qall with (L `union` singleton Z); eauto using subqual_subst_qb1.
    intros. rewrite <- 2 subst_qqt_open_qqt_var; eauto using wf_qua_closed.
    rewrite_alist (map (subst_qb Z R') (X ~ bind_qua T1 ++ F) ++ G).
    eapply H; eauto; simpl_env; reflexivity.
  - apply sub_sum; eauto.
  - apply sub_pair; eauto.
  - apply sub_qtyp_qtyp; eauto using subqual_subst_qb1.
Qed.

Lemma sub_subst_qb1 : forall F Z U0 G R S T,
  sub (F ++ Z ~ bind_qua U0 ++ G) S T -> subqual G R U0 ->
  sub (map (subst_qb Z R) F ++ G) (subst_qt Z R S) (subst_qt Z R T).
Proof. intros. eapply sub_subst_qb; eauto. Qed.
Lemma subqtype_subst_qb : forall F Z U0 G R S T,
  subqtype (F ++ Z ~ bind_qua U0 ++ G) S T -> subqual G R U0 ->
  subqtype (map (subst_qb Z R) F ++ G) (subst_qqt Z R S) (subst_qqt Z R T).
Proof. intros. eapply sub_subst_qb; eauto. Qed.

(* ================================================================== *)

Lemma typing_closed : forall E e T, typing E e T -> closed_e 0 e.
Proof. intros. apply expr_closed. eapply typing_regular; eauto. Qed.

Lemma typing_subst_ee : forall E0 e T, typing E0 e T -> forall F0 z0 U0 G0 u0,
  E0 = F0 ++ z0 ~ bind_typ U0 ++ G0 -> typing G0 u0 U0 ->
  typing (F0 ++ G0) (subst_ee z0 u0 e) T.
Proof.
  intros E0 e T H. induction H; intros F0 z0 U0 G0 u0 Heq Hu; subst; simpl.
  all: try match goal with |- _ => idtac end.
  - assert (wf_env (F0 ++ G0)) by eauto using wf_env_strengthen.
    des_eq.
    + assert (Hbe : bind_typ T = bind_typ U0) by (eapply binds_mid_eq; eauto). inversion Hbe; subst.
      apply typing_weaken_head; auto.
    + apply typing_var; auto. eapply binds_remove_mid; eauto.
  - apply typing_abs with (L `union` singleton z0); eauto using wf_qua_strengthen.
    intros. rewrite <- subst_ee_open_ee_var; eauto using typing_closed.
    rewrite_alist ((x ~ bind_typ V ++ F0) ++ G0).
    eapply H1; eauto; simpl_env; reflexivity.
  - eapply typing_app; eauto.
  - apply typing_tabs with (L `union` singleton z0); eauto using wf_qua_strengthen.
    intros. rewrite <- subst_ee_open_te_var; eauto using typing_closed.
    rewrite_alist ((X ~ bind_sub V ++ F0) ++ G0).
    eapply H1; eauto; simpl_env; reflexivity.
  - eapply typing_tapp; eauto using sub_strengthen.
  - apply typing_qabs with (L `union` singleton z0); eauto using wf_qua_strengthen.
    intros. rewrite <- subst_ee_open_qe_var; eauto using typing_closed.
    rewrite_alist ((X ~ bind_qua Q ++ F0) ++ G0).
    eapply H1; eauto; simpl_env; reflexivity.
  - eapply typing_qapp; eauto using subqual_strengthen.
  - eapply typing_sub; eauto using subqtype_strengthen.
  - apply typing_let with (L `union` singleton z0) T1; eauto.
    intros. rewrite <- subst_ee_open_ee_var; eauto using typing_closed.
    rewrite_alist ((x ~ bind_typ T1 ++ F0) ++ G0).
    eapply H1; eauto; simpl_env; reflexivity.
  - apply typing_inl; eauto using wf_qua_strengthen, wf_qtyp_strengthen.
  - apply typing_inr; eauto using wf_qua_strengthen, wf_qtyp_strengthen.
  - apply typing_case with (L `union` singleton z0) Q T1 T2; eauto.
    + intros. rewrite <- subst_ee_open_ee_var; eauto using typing_closed.
      rewrite_alist ((x ~ bind_typ T1 ++ F0) ++ G0).
      eapply H1; eauto; simpl_env; reflexivity.
    + intros. rewrite <- subst_ee_open_ee_var; eauto using typing_closed.
      rewrite_alist ((x ~ bind_typ T2 ++ F0) ++ G0).
      eapply H3; eauto; simpl_env; reflexivity.
  - apply typing_pair; eauto using wf_qua_strengthen.
  - eapply typing_first; eauto.
  - eapply typing_second; eauto.
  - eapply typing_upqual; eauto using subqual_strengthen.
  - eapply typing_check; eauto using subqual_strengthen.
Qed.

Lemma typing_subst_te : forall E0 e T, typing E0 e T -> forall F0 Z0 U0 G0 P0,
  E0 = F0 ++ Z0 ~ bind_sub U0 ++ G0 -> sub G0 P0 U0 ->
  typing (map (subst_tb Z0 P0) F0 ++ G0) (subst_te Z0 P0 e) (subst_tqt Z0 P0 T).
Proof.
  intros E0 e T H. induction H; intros F0 Z0 U0 G0 P0 Heq Hs; subst; simpl.
  all: destruct (sub_regular1 _ _ _ Hs) as [? [? ?]].
  all: assert (Hcl : closed_t 0 P0) by eauto using wf_typ_closed.
  - assert (wf_env (map (subst_tb Z0 P0) F0 ++ G0)) by eauto using wf_env_subst_tb.
    apply typing_var; auto.
    destruct (binds_mid_split _ _ _ _ _ _ H0) as [?|[[? ?]|?]].
    + apply binds_app_2. apply (binds_map_2 _ _ (subst_tb Z0 P0) _ _ _ H5).
    + discriminate.
    + apply binds_app_3. destruct (wf_env_tail_mid _ _ _ _ H) as [? [? ?]].
      rewrite subst_tqt_fresh; auto.
      eapply notin_fv_wf_qtyp; eauto. eapply wf_env_binds_typ; eauto.
  - apply typing_abs with (L `union` singleton Z0); eauto using wf_qua_subst_tb.
    intros. rewrite <- subst_te_open_ee_var.
    rewrite_alist (map (subst_tb Z0 P0) (x ~ bind_typ V ++ F0) ++ G0).
    eapply H1; eauto; simpl_env; reflexivity.
  - specialize (IHtyping1 _ _ _ _ _ eq_refl Hs). simpl in IHtyping1.
    eapply typing_app; eauto.
  - apply typing_tabs with (L `union` singleton Z0); eauto using wf_qua_subst_tb.
    intros. rewrite <- subst_te_open_te_var; auto. rewrite <- subst_tqt_open_tqt_var; auto.
    rewrite_alist (map (subst_tb Z0 P0) (X ~ bind_sub V ++ F0) ++ G0).
    eapply H1; eauto; simpl_env; reflexivity.
  - specialize (IHtyping _ _ _ _ _ eq_refl Hs). simpl in IHtyping.
    unfold open_tqt. rewrite subst_tqt_open_tqt; auto.
    eapply typing_tapp; eauto using sub_subst_tb1.
  - apply typing_qabs with (L `union` singleton Z0); eauto using wf_qua_subst_tb.
    intros. rewrite <- subst_te_open_qe_var; auto. rewrite <- subst_tqt_open_qqt_var; auto.
    rewrite_alist (map (subst_tb Z0 P0) (X ~ bind_qua Q ++ F0) ++ G0).
    eapply H1; eauto; simpl_env; reflexivity.
  - specialize (IHtyping _ _ _ _ _ eq_refl Hs). simpl in IHtyping.
    unfold open_qqt. rewrite subst_tqt_open_qqt; auto.
    eapply typing_qapp; eauto using subqual_subst_tb.
  - eapply typing_sub; eauto using subqtype_subst_tb.
  - apply typing_let with (L `union` singleton Z0) (subst_tqt Z0 P0 T1); eauto.
    intros. rewrite <- subst_te_open_ee_var.
    rewrite_alist (map (subst_tb Z0 P0) (x ~ bind_typ T1 ++ F0) ++ G0).
    eapply H1; eauto; simpl_env; reflexivity.
  - apply typing_inl; eauto using wf_qua_subst_tb, wf_qtyp_subst_tb.
  - apply typing_inr; eauto using wf_qua_subst_tb, wf_qtyp_subst_tb.
  - specialize (IHtyping _ _ _ _ _ eq_refl Hs). simpl in IHtyping.
    apply typing_case with (L `union` singleton Z0) Q (subst_tqt Z0 P0 T1)
      (subst_tqt Z0 P0 T2); eauto.
    + intros. rewrite <- subst_te_open_ee_var.
      rewrite_alist (map (subst_tb Z0 P0) (x ~ bind_typ T1 ++ F0) ++ G0).
      eapply H1; eauto; simpl_env; reflexivity.
    + intros. rewrite <- subst_te_open_ee_var.
      rewrite_alist (map (subst_tb Z0 P0) (x ~ bind_typ T2 ++ F0) ++ G0).
      eapply H3; eauto; simpl_env; reflexivity.
  - apply typing_pair; eauto using wf_qua_subst_tb.
  - specialize (IHtyping _ _ _ _ _ eq_refl Hs). simpl in IHtyping.
    eapply typing_first; eauto.
  - specialize (IHtyping _ _ _ _ _ eq_refl Hs). simpl in IHtyping.
    eapply typing_second; eauto.
  - specialize (IHtyping _ _ _ _ _ eq_refl Hs). simpl in IHtyping.
    eapply typing_upqual; eauto using subqual_subst_tb.
  - specialize (IHtyping _ _ _ _ _ eq_refl Hs). simpl in IHtyping.
    eapply typing_check; eauto using subqual_subst_tb.
Qed.

Lemma typing_subst_qe : forall E0 e T, typing E0 e T -> forall F0 Z0 U0 G0 R0,
  E0 = F0 ++ Z0 ~ bind_qua U0 ++ G0 -> subqual G0 R0 U0 ->
  typing (map (subst_qb Z0 R0) F0 ++ G0) (subst_qe Z0 R0 e) (subst_qqt Z0 R0 T).
Proof.
  intros E0 e T H. induction H; intros F0 Z0 U0 G0 R0 Heq Hs; subst; simpl.
  all: destruct (subqual_regular _ _ _ Hs) as [? [? ?]].
  all: assert (Hcl : closed_q 0 R0) by eauto using wf_qua_closed.
  - assert (wf_env (map (subst_qb Z0 R0) F0 ++ G0)) by eauto using wf_env_subst_qb.
    apply typing_var; auto.
    destruct (binds_mid_split _ _ _ _ _ _ H0) as [?|[[? ?]|?]].
    + apply binds_app_2. apply (binds_map_2 _ _ (subst_qb Z0 R0) _ _ _ H5).
    + discriminate.
    + apply binds_app_3. destruct (wf_env_tail_mid _ _ _ _ H) as [? [? ?]].
      rewrite subst_qqt_fresh; auto.
      eapply notin_fv_wf_qtyp; eauto. eapply wf_env_binds_typ; eauto.
  - apply typing_abs with (L `union` singleton Z0); eauto using wf_qua_subst_qb1.
    intros. rewrite <- subst_qe_open_ee_var.
    rewrite_alist (map (subst_qb Z0 R0) (x ~ bind_typ V ++ F0) ++ G0).
    eapply H1; eauto; simpl_env; reflexivity.
  - specialize (IHtyping1 _ _ _ _ _ eq_refl Hs). simpl in IHtyping1.
    eapply typing_app; eauto.
  - apply typing_tabs with (L `union` singleton Z0); eauto using wf_qua_subst_qb1.
    intros. rewrite <- subst_qe_open_te_var. rewrite <- subst_qqt_open_tqt_var.
    rewrite_alist (map (subst_qb Z0 R0) (X ~ bind_sub V ++ F0) ++ G0).
    eapply H1; eauto; simpl_env; reflexivity.
  - specialize (IHtyping _ _ _ _ _ eq_refl Hs). simpl in IHtyping.
    unfold open_tqt. rewrite subst_qqt_open_tqt.
    eapply typing_tapp; eauto using sub_subst_qb1.
  - apply typing_qabs with (L `union` singleton Z0); eauto using wf_qua_subst_qb1.
    intros. rewrite <- subst_qe_open_qe_var; auto. rewrite <- subst_qqt_open_qqt_var; auto.
    rewrite_alist (map (subst_qb Z0 R0) (X ~ bind_qua Q ++ F0) ++ G0).
    eapply H1; eauto; simpl_env; reflexivity.
  - specialize (IHtyping _ _ _ _ _ eq_refl Hs). simpl in IHtyping.
    unfold open_qqt. rewrite subst_qqt_open_qqt; auto.
    eapply typing_qapp; eauto using subqual_subst_qb1.
  - eapply typing_sub; eauto using subqtype_subst_qb.
  - apply typing_let with (L `union` singleton Z0) (subst_qqt Z0 R0 T1); eauto.
    intros. rewrite <- subst_qe_open_ee_var.
    rewrite_alist (map (subst_qb Z0 R0) (x ~ bind_typ T1 ++ F0) ++ G0).
    eapply H1; eauto; simpl_env; reflexivity.
  - apply typing_inl; eauto using wf_qua_subst_qb1, wf_qtyp_subst_qb.
  - apply typing_inr; eauto using wf_qua_subst_qb1, wf_qtyp_subst_qb.
  - specialize (IHtyping _ _ _ _ _ eq_refl Hs). simpl in IHtyping.
    apply typing_case with (L `union` singleton Z0) (subst_qq Z0 R0 Q) (subst_qqt Z0 R0 T1)
      (subst_qqt Z0 R0 T2); eauto.
    + intros. rewrite <- subst_qe_open_ee_var.
      rewrite_alist (map (subst_qb Z0 R0) (x ~ bind_typ T1 ++ F0) ++ G0).
      eapply H1; eauto; simpl_env; reflexivity.
    + intros. rewrite <- subst_qe_open_ee_var.
      rewrite_alist (map (subst_qb Z0 R0) (x ~ bind_typ T2 ++ F0) ++ G0).
      eapply H3; eauto; simpl_env; reflexivity.
  - apply typing_pair; eauto using wf_qua_subst_qb1.
  - specialize (IHtyping _ _ _ _ _ eq_refl Hs). simpl in IHtyping.
    eapply typing_first; eauto.
  - specialize (IHtyping _ _ _ _ _ eq_refl Hs). simpl in IHtyping.
    eapply typing_second; eauto.
  - specialize (IHtyping _ _ _ _ _ eq_refl Hs). simpl in IHtyping.
    eapply typing_upqual; eauto using subqual_subst_qb1.
  - specialize (IHtyping _ _ _ _ _ eq_refl Hs). simpl in IHtyping.
    eapply typing_check; eauto using subqual_subst_qb1.
Qed.

(* ================================================================== *)

(* ------------------------------------------------------------------ *)
(* Lattice facts                                                       *)

Lemma le_trans : forall a b c : B, a ≤ b -> b ≤ c -> a ≤ c.
Proof. intros. eapply transitive; eauto. Qed.

Lemma le_top : forall a : B, a ≤ top.
Proof. intros. apply meet_consistent. rewrite meet_top. auto. Qed.

Lemma bot_le : forall a : B, bot ≤ a.
Proof. intros. apply meet_consistent. rewrite meet_commutative, meet_bot. auto. Qed.

Lemma join_ub_l : forall a b : B, a ≤ a ⊔ b.
Proof.
  intros. apply join_consistent. rewrite <- join_associative, join_idempotent. auto.
Qed.

Lemma join_ub_r : forall a b : B, b ≤ a ⊔ b.
Proof. intros. rewrite join_commutative. apply join_ub_l. Qed.

Lemma join_lub : forall a b c : B, a ≤ c -> b ≤ c -> a ⊔ b ≤ c.
Proof.
  intros. apply join_consistent in H, H0. apply join_consistent.
  rewrite join_associative, <- H0, <- H. auto.
Qed.

Lemma meet_lb_l : forall a b : B, a ⊓ b ≤ a.
Proof.
  intros. apply meet_consistent.
  rewrite meet_associative, (meet_commutative b a), <- meet_associative, meet_idempotent.
  auto.
Qed.

Lemma meet_lb_r : forall a b : B, a ⊓ b ≤ b.
Proof.
  intros. apply meet_consistent. rewrite meet_associative, meet_idempotent. auto.
Qed.

Lemma meet_glb : forall a b c : B, c ≤ a -> c ≤ b -> c ≤ a ⊓ b.
Proof.
  intros. apply meet_consistent in H, H0. apply meet_consistent.
  rewrite <- meet_associative, <- H, <- H0. auto.
Qed.

Lemma concretize_wf_empty : forall Q, wf_qua empty Q -> exists c, concretize Q = Some c.
Proof.
  intros Q H. remember empty as E. induction H; subst; simpl.
  - eauto.
  - inversion H.
  - destruct IHwf_qua1 as [c1 Hc1]; auto. destruct IHwf_qua2 as [c2 Hc2]; auto.
    rewrite Hc1, Hc2. eauto.
  - destruct IHwf_qua1 as [c1 Hc1]; auto. destruct IHwf_qua2 as [c2 Hc2]; auto.
    rewrite Hc1, Hc2. eauto.
Qed.

Lemma subqual_sound : forall E A B, subqual E A B -> E = empty ->
  forall a b, concretize A = Some a -> concretize B = Some b -> a ≤ b.
Proof.
  induction 1; intros; subst; simpl in *;
  try match goal with H : binds _ _ empty |- _ => inversion H end;
  repeat match goal with
  | H : Some _ = Some _ |- _ => inversion H; subst; clear H
  | H : match concretize ?Q with _ => _ end = _ |- _ =>
      destruct (concretize Q) eqn:?; try discriminate
  | H : match ?x with _ => _ end = _ |- _ => destruct x; try discriminate
  end.
  all: try discriminate.
  all: first [ solve [apply le_top] | solve [apply bot_le] | solve [auto]
             | solve [eapply le_trans; eauto]
             | solve [eapply le_trans; [|apply join_ub_l]; eauto]
             | solve [eapply le_trans; [|apply join_ub_r]; eauto]
             | solve [apply join_lub; eauto]
             | solve [eapply le_trans; [apply meet_lb_l|]; eauto]
             | solve [eapply le_trans; [apply meet_lb_r|]; eauto]
             | solve [apply meet_glb; eauto] ].
Qed.

(* ------------------------------------------------------------------ *)
(* Inversion lemmas                                                    *)

Definition subqtype_eq E S T := S = T \/ subqtype E S T.

Lemma subqtype_eq_trans : forall E S U T,
  subqtype E S U -> subqtype_eq E U T -> subqtype_eq E S T.
Proof.
  unfold subqtype_eq; intros. right. destruct H0; subst; eauto using subqtype_trans.
Qed.

Lemma typing_sub_eq : forall E e S T, typing E e S -> subqtype_eq E S T -> typing E e T.
Proof. unfold subqtype_eq; intros. destruct H0; subst; eauto using typing_sub. Qed.

Lemma typing_inv_abs : forall E e U, typing E e U ->
  forall P V e1 Q T1 T2, e = exp_abs P V e1 ->
  subqtype_eq E U (qtyp_qtyp Q (typ_arrow T1 T2)) ->
  subqtype_eq E T1 V /\
  exists L, forall x, x `notin` L -> typing (x ~ bind_typ V ++ E) (open_ee e1 x) T2.
Proof.
  induction 1; intros; try discriminate.
  - inversion H2; subst. destruct H3 as [Heq|Hs].
    + inversion Heq; subst. split. left; auto. exists L; auto.
    + inversion Hs; subst; match goal with Hsub : sub _ _ _ |- _ => inversion Hsub; subst end. split. right; auto.
      exists (L `union` dom E). intros. eapply typing_sub; eauto.
      rewrite_alist (nil ++ x ~ bind_typ V0 ++ E).
      apply subqtype_weaken; simpl_env; auto.
      destruct (typing_regular _ _ _ (H0 x ltac:(auto))). auto.
  - eapply IHtyping; eauto using subqtype_eq_trans.
Qed.

Lemma typing_inv_tabs : forall E e U, typing E e U ->
  forall P V e1 Q T1 T2, e = exp_tabs P V e1 ->
  subqtype_eq E U (qtyp_qtyp Q (typ_all T1 T2)) ->
  exists L, forall X, X `notin` L ->
    typing (X ~ bind_sub T1 ++ E) (open_te e1 X) (open_tqt T2 X).
Proof.
  induction 1; intros; try discriminate.
  - inversion H2; subst. destruct H3 as [Heq|Hs].
    + inversion Heq; subst. exists L; auto.
    + inversion Hs; subst; match goal with Hsub : sub _ _ _ |- _ => inversion Hsub; subst end.
      exists (L `union` L0 `union` dom E). intros. eapply typing_sub; eauto.
      rewrite_alist (nil ++ X ~ bind_sub T0 ++ E).
      eapply typing_narrow_sub; simpl_env; eauto.
  - eapply IHtyping; eauto using subqtype_eq_trans.
Qed.

Lemma typing_inv_qabs : forall E e U, typing E e U ->
  forall P Q0 e1 Q R1 T2, e = exp_qabs P Q0 e1 ->
  subqtype_eq E U (qtyp_qtyp Q (typ_qall R1 T2)) ->
  subqual E R1 Q0 /\
  exists L, forall X, X `notin` L ->
    typing (X ~ bind_qua R1 ++ E) (open_qe e1 X) (open_qqt T2 X).
Proof.
  induction 1; intros; try discriminate.
  - inversion H2; subst. destruct H3 as [Heq|Hs].
    + inversion Heq; subst. split.
      * pick fresh X. destruct (typing_regular _ _ _ (H0 X ltac:(auto))) as [Hw _].
        inversion Hw; subst. apply subqual_refl; auto.
      * exists L; auto.
    + inversion Hs; subst; match goal with Hsub : sub _ _ _ |- _ => inversion Hsub; subst end. split; auto.
      exists (L `union` L0 `union` dom E). intros. eapply typing_sub; eauto.
      rewrite_alist (nil ++ X ~ bind_qua R1 ++ E).
      eapply typing_narrow_qua; simpl_env; eauto.
  - eapply IHtyping; eauto using subqtype_eq_trans.
Qed.

Lemma typing_inv_inl : forall E e U, typing E e U ->
  forall P e1 Q T1 T2, e = exp_inl P e1 ->
  subqtype_eq E U (qtyp_qtyp Q (typ_sum T1 T2)) -> typing E e1 T1.
Proof.
  induction 1; intros; try discriminate.
  - eapply IHtyping; eauto using subqtype_eq_trans.
  - inversion H2; subst. destruct H3 as [Heq|Hs].
    + inversion Heq; subst. auto.
    + inversion Hs; subst; match goal with Hsub : sub _ _ _ |- _ => inversion Hsub; subst end. eapply typing_sub; eauto.
Qed.

Lemma typing_inv_inr : forall E e U, typing E e U ->
  forall P e1 Q T1 T2, e = exp_inr P e1 ->
  subqtype_eq E U (qtyp_qtyp Q (typ_sum T1 T2)) -> typing E e1 T2.
Proof.
  induction 1; intros; try discriminate.
  - eapply IHtyping; eauto using subqtype_eq_trans.
  - inversion H2; subst. destruct H3 as [Heq|Hs].
    + inversion Heq; subst. auto.
    + inversion Hs; subst; match goal with Hsub : sub _ _ _ |- _ => inversion Hsub; subst end. eapply typing_sub; eauto.
Qed.

Lemma typing_inv_pair : forall E e U, typing E e U ->
  forall P e1 e2 Q T1 T2, e = exp_pair P e1 e2 ->
  subqtype_eq E U (qtyp_qtyp Q (typ_pair T1 T2)) -> typing E e1 T1 /\ typing E e2 T2.
Proof.
  induction 1; intros; try discriminate.
  - eapply IHtyping; eauto using subqtype_eq_trans.
  - inversion H2; subst. destruct H3 as [Heq|Hs].
    + inversion Heq; subst. auto.
    + inversion Hs; subst; match goal with Hsub : sub _ _ _ |- _ => inversion Hsub; subst end. split; eapply typing_sub; eauto.
Qed.

(* ------------------------------------------------------------------ *)
(* Requalifying an introduction form                                   *)

Definition requal (P : qua) (e : exp) : exp :=
  match e with
  | exp_abs _ V e1 => exp_abs P V e1
  | exp_tabs _ V e1 => exp_tabs P V e1
  | exp_qabs _ Q e1 => exp_qabs P Q e1
  | exp_inl _ e1 => exp_inl P e1
  | exp_inr _ e1 => exp_inr P e1
  | exp_pair _ e1 e2 => exp_pair P e1 e2
  | _ => e
  end.

Definition intro_form (e : exp) : Prop :=
  match e with
  | exp_abs _ _ _ | exp_tabs _ _ _ | exp_qabs _ _ _
  | exp_inl _ _ | exp_inr _ _ | exp_pair _ _ _ => True
  | _ => False
  end.

Lemma typing_requal : forall E e U, typing E e U -> intro_form e ->
  forall Q0 T P, U = qtyp_qtyp Q0 T -> wf_qua E P ->
  typing E (requal P e) (qtyp_qtyp P T).
Proof.
  induction 1; simpl; intros Hi; intros; try contradiction;
  try match goal with H : qtyp_qtyp _ _ = qtyp_qtyp _ _ |- _ => inversion H; subst end.
  - eapply typing_abs; eauto.
  - eapply typing_tabs; eauto.
  - eapply typing_qabs; eauto.
  - inversion H0; subst.
    destruct (typing_regular _ _ _ H) as [? _].
    eapply typing_sub; [eapply IHtyping; eauto|].
    match goal with Heq : qtyp_qtyp _ _ = qtyp_qtyp _ _ |- _ => inversion Heq; subst end.
    apply sub_qtyp_qtyp; auto. apply subqual_refl; auto.
  - eapply typing_inl; eauto.
  - eapply typing_inr; eauto.
  - eapply typing_pair; eauto.
Qed.

(* ------------------------------------------------------------------ *)
(* Canonical forms                                                     *)

Lemma canonical_abs : forall E v U, typing E v U -> value v ->
  forall Q T1 T2, subqtype_eq E U (qtyp_qtyp Q (typ_arrow T1 T2)) ->
  exists P V e1, v = exp_abs P V e1.
Proof.
  induction 1; intros Hv; intros; try solve [inversion Hv];
  try solve [destruct H2 as [Heq|Hs]; [inversion Heq|inversion Hs; subst;
             match goal with Hsub : sub _ _ _ |- _ => inversion Hsub end]];
  try solve [destruct H3 as [Heq|Hs]; [inversion Heq|inversion Hs; subst;
             match goal with Hsub : sub _ _ _ |- _ => inversion Hsub end]];
  eauto using subqtype_eq_trans.
Qed.

Lemma canonical_tabs : forall E v U, typing E v U -> value v ->
  forall Q T1 T2, subqtype_eq E U (qtyp_qtyp Q (typ_all T1 T2)) ->
  exists P V e1, v = exp_tabs P V e1.
Proof.
  induction 1; intros Hv; intros; try solve [inversion Hv];
  try solve [destruct H2 as [Heq|Hs]; [inversion Heq|inversion Hs; subst;
             match goal with Hsub : sub _ _ _ |- _ => inversion Hsub end]];
  try solve [destruct H3 as [Heq|Hs]; [inversion Heq|inversion Hs; subst;
             match goal with Hsub : sub _ _ _ |- _ => inversion Hsub end]];
  eauto using subqtype_eq_trans.
Qed.

Lemma canonical_qabs : forall E v U, typing E v U -> value v ->
  forall Q R T, subqtype_eq E U (qtyp_qtyp Q (typ_qall R T)) ->
  exists P Q1 e1, v = exp_qabs P Q1 e1.
Proof.
  induction 1; intros Hv; intros; try solve [inversion Hv];
  try solve [destruct H2 as [Heq|Hs]; [inversion Heq|inversion Hs; subst;
             match goal with Hsub : sub _ _ _ |- _ => inversion Hsub end]];
  try solve [destruct H3 as [Heq|Hs]; [inversion Heq|inversion Hs; subst;
             match goal with Hsub : sub _ _ _ |- _ => inversion Hsub end]];
  eauto using subqtype_eq_trans.
Qed.

Lemma canonical_sum : forall E v U, typing E v U -> value v ->
  forall Q T1 T2, subqtype_eq E U (qtyp_qtyp Q (typ_sum T1 T2)) ->
  exists P v1, v = exp_inl P v1 \/ v = exp_inr P v1.
Proof.
  induction 1; intros Hv; intros; try solve [inversion Hv];
  try solve [destruct H2 as [Heq|Hs]; [inversion Heq|inversion Hs; subst;
             match goal with Hsub : sub _ _ _ |- _ => inversion Hsub end]];
  try solve [destruct H3 as [Heq|Hs]; [inversion Heq|inversion Hs; subst;
             match goal with Hsub : sub _ _ _ |- _ => inversion Hsub end]];
  eauto using subqtype_eq_trans.
Qed.

Lemma canonical_pair : forall E v U, typing E v U -> value v ->
  forall Q T1 T2, subqtype_eq E U (qtyp_qtyp Q (typ_pair T1 T2)) ->
  exists P v1 v2, v = exp_pair P v1 v2.
Proof.
  induction 1; intros Hv; intros; try solve [inversion Hv];
  try solve [destruct H2 as [Heq|Hs]; [inversion Heq|inversion Hs; subst;
             match goal with Hsub : sub _ _ _ |- _ => inversion Hsub end]];
  try solve [destruct H3 as [Heq|Hs]; [inversion Heq|inversion Hs; subst;
             match goal with Hsub : sub _ _ _ |- _ => inversion Hsub end]];
  eauto using subqtype_eq_trans.
Qed.

Definition vqual (v : exp) : qua :=
  match v with
  | exp_abs P _ _ | exp_tabs P _ _ | exp_qabs P _ _
  | exp_inl P _ | exp_inr P _ | exp_pair P _ _ => P
  | _ => qua_base bot
  end.

Lemma typing_vqual : forall E v U, typing E v U -> value v ->
  forall Q T, U = qtyp_qtyp Q T ->
  wf_qua E (vqual v) /\ (vqual v = Q \/ subqual E (vqual v) Q).
Proof.
  induction 1; intros Hv; intros; try solve [inversion Hv];
  try match goal with H : qtyp_qtyp _ _ = qtyp_qtyp _ _ |- _ => inversion H; subst end;
  simpl; auto.
  inversion H0; subst.
  match goal with Heq : qtyp_qtyp _ _ = qtyp_qtyp _ _ |- _ => inversion Heq; subst end.
  destruct (IHtyping Hv _ _ eq_refl) as [? [Heq|?]]; split; auto; right;
    [rewrite Heq; auto | eauto using subqual_trans].
Qed.

Lemma value_expr : forall v, value v -> expr v.
Proof. induction 1; auto using expr_inl, expr_inr, expr_pair. Qed.

(* ================================================================== *)

Theorem preservation : forall E e e' T,
  typing E e T ->
  red e e' ->
  typing E e' T.
Proof.
  intros E e e' T Typ. revert e'.
  induction Typ; intros e' Red; inversion Red; subst.
  all: try assumption.
  all: try solve [ eapply typing_app; eauto | eapply typing_tapp; eauto
                 | eapply typing_qapp; eauto | eapply typing_sub; eauto
                 | eapply typing_let; eauto | eapply typing_inl; eauto
                 | eapply typing_inr; eauto | eapply typing_case; eauto
                 | eapply typing_pair; eauto | eapply typing_first; eauto
                 | eapply typing_second; eauto | eapply typing_upqual; eauto
                 | eapply typing_check; eauto ].
  all: try match goal with
       | Ht : typing _ ?v (qtyp_qtyp ?Q ?T), Hq : subqual _ ?Q ?P |- _ =>
           destruct (subqual_regular _ _ _ Hq) as [? [? ?]];
           pose proof (typing_requal _ _ _ Ht I Q T P eq_refl ltac:(assumption)) as Hr;
           simpl in Hr; exact Hr
       end.
  - (* red_abs *)
    match goal with H : typing _ (exp_abs _ _ _) _ |- _ =>
      destruct (typing_inv_abs _ _ _ H _ _ _ _ _ _ eq_refl (or_introl eq_refl))
        as [Hs [L Hb]] end.
    pick fresh x. rewrite (subst_ee_intro e0 x); eauto using typing_closed.
    eapply (typing_subst_ee _ _ _ (Hb x ltac:(auto)) nil); simpl; eauto.
    eapply typing_sub_eq; eauto.
  - (* red_tabs *)
    match goal with H : typing _ (exp_tabs _ _ _) _ |- _ =>
      destruct (typing_inv_tabs _ _ _ H _ _ _ _ _ _ eq_refl (or_introl eq_refl))
        as [L Hb] end.
    match goal with H : sub _ _ _ |- _ =>
      destruct (sub_regular1 _ _ _ H) as [? [? ?]] end.
    pick fresh X. rewrite (subst_te_intro e0 X); eauto using wf_typ_closed.
    rewrite (subst_tqt_intro T2 X); eauto using wf_typ_closed.
    eapply (typing_subst_te _ _ _ (Hb X ltac:(auto)) nil); simpl; eauto.
  - (* red_qabs *)
    match goal with H : typing _ (exp_qabs _ _ _) _ |- _ =>
      destruct (typing_inv_qabs _ _ _ H _ _ _ _ _ _ eq_refl (or_introl eq_refl))
        as [_ [L Hb]] end.
    match goal with H : subqual _ _ _ |- _ =>
      destruct (subqual_regular _ _ _ H) as [? [? ?]] end.
    pick fresh X. rewrite (subst_qe_intro e0 X); eauto using wf_qua_closed.
    rewrite (subst_qqt_intro T X); eauto using wf_qua_closed.
    eapply (typing_subst_qe _ _ _ (Hb X ltac:(auto)) nil); simpl; eauto.
  - (* red_let *)
    pick fresh x. rewrite (subst_ee_intro e2 x); eauto using typing_closed.
    eapply (typing_subst_ee _ _ _ (H x ltac:(auto)) nil); simpl; eauto.
  - (* red_case_inl *)
    match goal with H : typing _ (exp_inl _ _) _ |- _ =>
      pose proof (typing_inv_inl _ _ _ H _ _ _ _ _ eq_refl (or_introl eq_refl)) end.
    pick fresh x. rewrite (subst_ee_intro e2 x); eauto using typing_closed.
    eapply (typing_subst_ee _ _ _ (H x ltac:(auto)) nil); simpl; eauto.
  - (* red_case_inr *)
    match goal with H : typing _ (exp_inr _ _) _ |- _ =>
      pose proof (typing_inv_inr _ _ _ H _ _ _ _ _ eq_refl (or_introl eq_refl)) end.
    pick fresh x. rewrite (subst_ee_intro e3 x); eauto using typing_closed.
    eapply (typing_subst_ee _ _ _ (H1 x ltac:(auto)) nil); simpl; eauto.
  - (* red_pair_first_2 *)
    match goal with H : typing _ (exp_pair _ _ _) _ |- _ =>
      destruct (typing_inv_pair _ _ _ H _ _ _ _ _ _ eq_refl (or_introl eq_refl)) end.
    auto.
  - (* red_pair_second_2 *)
    match goal with H : typing _ (exp_pair _ _ _) _ |- _ =>
      destruct (typing_inv_pair _ _ _ H _ _ _ _ _ _ eq_refl (or_introl eq_refl)) end.
    auto.
Qed.

Lemma body_of_cof : forall L e, (forall x : atom, x `notin` L -> expr (open_ee e x)) -> body_e e.
Proof. intros. exists L. auto. Qed.

Ltac canon_qual Typ Hv Hq :=
  let Hw := fresh "Hw" in let Hs := fresh "Hs" in
  destruct (typing_vqual _ _ _ Typ Hv _ _ eq_refl) as [Hw Hs];
  destruct (subqual_regular _ _ _ Hq) as [_ [_ HwP]];
  destruct (concretize_wf_empty _ HwP) as [cP HcP];
  destruct (concretize_wf_empty _ Hw) as [cQ HcQ];
  assert (Hle : cQ ≤ cP) by
    (destruct Hs as [Heq|Hs];
     [ rewrite Heq in HcQ; eapply (subqual_sound _ _ _ Hq eq_refl); eauto
     | eapply (subqual_sound _ _ _ (subqual_trans _ _ _ _ Hs Hq) eq_refl); eauto ]).

Theorem progress : forall e T,
  typing empty e T ->
  value e \/ exists e', red e e'.
Proof.
  intros e T Typ. remember empty as E.
  assert (Hx : expr e) by (eapply typing_regular; eauto).
  revert Hx. induction Typ; intros Hx; subst.
  - (* var *) match goal with H : binds _ _ empty |- _ => inversion H end.
  - left. apply value_abs; auto.
  - inversion Hx; subst.
    right. destruct IHTyp1 as [Hv1|[e1' Hr1]]; auto.
    + destruct IHTyp2 as [Hv2|[e2' Hr2]]; auto.
      * destruct (canonical_abs _ _ _ Typ1 Hv1 _ _ _ (or_introl eq_refl)) as [P [V [e0 ->]]].
        eexists. apply red_abs; auto using value_expr.
      * eexists. apply red_app_2; eauto.
    + eexists. apply red_app_1; eauto.
  - left. apply value_tabs; auto.
  - inversion Hx; subst.
    right. destruct IHTyp as [Hv1|[e1' Hr1]]; auto.
    + destruct (canonical_tabs _ _ _ Typ Hv1 _ _ _ (or_introl eq_refl)) as [P [V [e0 ->]]].
      eexists. apply red_tabs; auto using value_expr.
    + eexists. apply red_tapp; eauto.
  - left. apply value_qabs; auto.
  - inversion Hx; subst.
    right. destruct IHTyp as [Hv1|[e1' Hr1]]; auto.
    + destruct (canonical_qabs _ _ _ Typ Hv1 _ _ _ (or_introl eq_refl)) as [P [V [e0 ->]]].
      eexists. apply red_qabs; auto using value_expr.
    + eexists. apply red_qapp; eauto.
  - (* sub *) apply IHTyp; auto.
  - inversion Hx; subst.
    right. destruct IHTyp as [Hv1|[e1' Hr1]]; auto.
    + eexists. apply red_let; eauto using body_of_cof.
    + eexists. apply red_let_1; eauto using body_of_cof.
  - inversion Hx; subst.
    destruct IHTyp as [Hv1|[e1' Hr1]]; auto.
    + left. apply value_inl; auto.
    + right. eexists. apply red_inl_1; eauto.
  - inversion Hx; subst.
    destruct IHTyp as [Hv1|[e1' Hr1]]; auto.
    + left. apply value_inr; auto.
    + right. eexists. apply red_inr_1; eauto.
  - inversion Hx; subst.
    right. destruct IHTyp as [Hv1|[e1' Hr1]]; auto.
    + destruct (canonical_sum _ _ _ Typ Hv1 _ _ _ (or_introl eq_refl))
        as [P [v1 [->| ->]]]; inversion Hv1; subst.
      * eexists. apply red_case_inl; eauto using body_of_cof.
      * eexists. apply red_case_inr; eauto using body_of_cof.
    + eexists. apply red_case_1; eauto using body_of_cof.
  - inversion Hx; subst.
    destruct IHTyp1 as [Hv1|[e1' Hr1]]; auto.
    + destruct IHTyp2 as [Hv2|[e2' Hr2]]; auto.
      * left. apply value_pair; auto.
      * right. eexists. apply red_pair_2; eauto.
    + right. eexists. apply red_pair_1; eauto.
  - inversion Hx; subst.
    right. destruct IHTyp as [Hv1|[e1' Hr1]]; auto.
    + destruct (canonical_pair _ _ _ Typ Hv1 _ _ _ (or_introl eq_refl))
        as [P [v1 [v2 ->]]]; inversion Hv1; subst.
      eexists. apply red_pair_first_2; eauto.
    + eexists. apply red_pair_first_1; eauto.
  - inversion Hx; subst.
    right. destruct IHTyp as [Hv1|[e1' Hr1]]; auto.
    + destruct (canonical_pair _ _ _ Typ Hv1 _ _ _ (or_introl eq_refl))
        as [P [v1 [v2 ->]]]; inversion Hv1; subst.
      eexists. apply red_pair_second_2; eauto.
    + eexists. apply red_pair_second_1; eauto.
  - inversion Hx; subst.
    right. destruct IHTyp as [Hv1|[e1' Hr1]]; auto.
    + canon_qual Typ Hv1 H.
      destruct Hv1; simpl in *; eexists.
      * eapply red_upqual_abs; eauto using wf_qua_qual.
      * eapply red_upqual_tabs; eauto using wf_qua_qual.
      * eapply red_upqual_qabs; eauto using wf_qua_qual.
      * eapply red_upqual_inl; eauto using wf_qua_qual, expr_inl, value_expr.
      * eapply red_upqual_inr; eauto using wf_qua_qual, expr_inr, value_expr.
      * eapply red_upqual_pair; eauto using wf_qua_qual, expr_pair, value_expr.
    + eexists. apply red_upqual_1; eauto.
  - inversion Hx; subst.
    right. destruct IHTyp as [Hv1|[e1' Hr1]]; auto.
    + canon_qual Typ Hv1 H.
      destruct Hv1; simpl in *; eexists.
      * eapply red_check_abs; eauto using wf_qua_qual.
      * eapply red_check_tabs; eauto using wf_qua_qual.
      * eapply red_check_qabs; eauto using wf_qua_qual.
      * eapply red_check_inl; eauto using wf_qua_qual, expr_inl, value_expr.
      * eapply red_check_inr; eauto using wf_qua_qual, expr_inr, value_expr.
      * eapply red_check_pair; eauto using wf_qua_qual, expr_pair, value_expr.
    + eexists. apply red_check_1; eauto.
Qed.
