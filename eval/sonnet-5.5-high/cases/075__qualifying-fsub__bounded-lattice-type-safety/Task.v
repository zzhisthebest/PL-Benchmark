From Fsub.ExtendedBase Require Import Fsub_LetSum_Definitions.
From Stdlib Require Import Lia.

(** ===== Part 0: free variables, substitution, local closure ===== *)

(** * Free variables *)

Fixpoint fv_qq (Q : qua) : atoms :=
  match Q with
  | qua_base _ => {}
  | qua_bvar _ => {}
  | qua_fvar X => {{X}}
  | qua_meet Q1 Q2 => fv_qq Q1 `union` fv_qq Q2
  | qua_join Q1 Q2 => fv_qq Q1 `union` fv_qq Q2
  end.

(* type variables occurring in types *)
Fixpoint fv_tt (T : typ) : atoms :=
  match T with
  | typ_top => {}
  | typ_bvar _ => {}
  | typ_fvar X => {{X}}
  | typ_arrow T1 T2 => fv_tqt T1 `union` fv_tqt T2
  | typ_all T1 T2 => fv_tt T1 `union` fv_tqt T2
  | typ_qall Q T => fv_tqt T
  | typ_sum T1 T2 => fv_tqt T1 `union` fv_tqt T2
  | typ_pair T1 T2 => fv_tqt T1 `union` fv_tqt T2
  | typ_ref T1 => fv_tqt T1
  end
with fv_tqt (T : qtyp) : atoms :=
  match T with
  | qtyp_qtyp Q T => fv_tt T
  end.

(* qualifier variables occurring in types *)
Fixpoint fv_qt (T : typ) : atoms :=
  match T with
  | typ_top => {}
  | typ_bvar _ => {}
  | typ_fvar X => {}
  | typ_arrow T1 T2 => fv_qqt T1 `union` fv_qqt T2
  | typ_all T1 T2 => fv_qt T1 `union` fv_qqt T2
  | typ_qall Q T => fv_qq Q `union` fv_qqt T
  | typ_sum T1 T2 => fv_qqt T1 `union` fv_qqt T2
  | typ_pair T1 T2 => fv_qqt T1 `union` fv_qqt T2
  | typ_ref T1 => fv_qqt T1
  end
with fv_qqt (T : qtyp) : atoms :=
  match T with
  | qtyp_qtyp Q T => fv_qq Q `union` fv_qt T
  end.

(* type variables occurring in expressions *)
Fixpoint fv_te (e : exp) : atoms :=
  match e with
  | exp_bvar _ => {}
  | exp_fvar _ => {}
  | exp_abs P V e1 => fv_tqt V `union` fv_te e1
  | exp_app e1 e2 => fv_te e1 `union` fv_te e2
  | exp_tabs P V e1 => fv_tt V `union` fv_te e1
  | exp_tapp e1 V => fv_te e1 `union` fv_tt V
  | exp_qabs P Q e1 => fv_te e1
  | exp_qapp e1 Q => fv_te e1
  | exp_let e1 e2 => fv_te e1 `union` fv_te e2
  | exp_inl P e1 => fv_te e1
  | exp_inr P e1 => fv_te e1
  | exp_case e1 e2 e3 => fv_te e1 `union` fv_te e2 `union` fv_te e3
  | exp_pair P e1 e2 => fv_te e1 `union` fv_te e2
  | exp_first e1 => fv_te e1
  | exp_second e1 => fv_te e1
  | exp_ref P e1 => fv_te e1
  | exp_ref_label P l => {}
  | exp_deref e1 => fv_te e1
  | exp_set_ref e1 e2 => fv_te e1 `union` fv_te e2
  | exp_upqual P e1 => fv_te e1
  | exp_check P e1 => fv_te e1
  end.

(* qualifier variables occurring in expressions *)
Fixpoint fv_qe (e : exp) : atoms :=
  match e with
  | exp_bvar _ => {}
  | exp_fvar _ => {}
  | exp_abs P V e1 => fv_qq P `union` fv_qqt V `union` fv_qe e1
  | exp_app e1 e2 => fv_qe e1 `union` fv_qe e2
  | exp_tabs P V e1 => fv_qq P `union` fv_qt V `union` fv_qe e1
  | exp_tapp e1 V => fv_qe e1 `union` fv_qt V
  | exp_qabs P Q e1 => fv_qq P `union` fv_qq Q `union` fv_qe e1
  | exp_qapp e1 Q => fv_qe e1 `union` fv_qq Q
  | exp_let e1 e2 => fv_qe e1 `union` fv_qe e2
  | exp_inl P e1 => fv_qq P `union` fv_qe e1
  | exp_inr P e1 => fv_qq P `union` fv_qe e1
  | exp_case e1 e2 e3 => fv_qe e1 `union` fv_qe e2 `union` fv_qe e3
  | exp_pair P e1 e2 => fv_qq P `union` fv_qe e1 `union` fv_qe e2
  | exp_first e1 => fv_qe e1
  | exp_second e1 => fv_qe e1
  | exp_ref P e1 => fv_qq P `union` fv_qe e1
  | exp_ref_label P l => fv_qq P
  | exp_deref e1 => fv_qe e1
  | exp_set_ref e1 e2 => fv_qe e1 `union` fv_qe e2
  | exp_upqual P e1 => fv_qq P `union` fv_qe e1
  | exp_check P e1 => fv_qq P `union` fv_qe e1
  end.

(* term variables occurring in expressions *)
Fixpoint fv_ee (e : exp) : atoms :=
  match e with
  | exp_bvar _ => {}
  | exp_fvar x => {{x}}
  | exp_abs P V e1 => fv_ee e1
  | exp_app e1 e2 => fv_ee e1 `union` fv_ee e2
  | exp_tabs P V e1 => fv_ee e1
  | exp_tapp e1 V => fv_ee e1
  | exp_qabs P Q e1 => fv_ee e1
  | exp_qapp e1 Q => fv_ee e1
  | exp_let e1 e2 => fv_ee e1 `union` fv_ee e2
  | exp_inl P e1 => fv_ee e1
  | exp_inr P e1 => fv_ee e1
  | exp_case e1 e2 e3 => fv_ee e1 `union` fv_ee e2 `union` fv_ee e3
  | exp_pair P e1 e2 => fv_ee e1 `union` fv_ee e2
  | exp_first e1 => fv_ee e1
  | exp_second e1 => fv_ee e1
  | exp_ref P e1 => fv_ee e1
  | exp_ref_label P l => {}
  | exp_deref e1 => fv_ee e1
  | exp_set_ref e1 e2 => fv_ee e1 `union` fv_ee e2
  | exp_upqual P e1 => fv_ee e1
  | exp_check P e1 => fv_ee e1
  end.

(** * Substitution *)

Fixpoint subst_qq (Z : atom) (P : qua) (Q : qua) : qua :=
  match Q with
  | qua_base b => qua_base b
  | qua_bvar J => qua_bvar J
  | qua_fvar X => if X == Z then P else qua_fvar X
  | qua_meet Q1 Q2 => qua_meet (subst_qq Z P Q1) (subst_qq Z P Q2)
  | qua_join Q1 Q2 => qua_join (subst_qq Z P Q1) (subst_qq Z P Q2)
  end.

(* substitute a type for a type variable *)
Fixpoint subst_tt (Z : atom) (U : typ) (T : typ) : typ :=
  match T with
  | typ_top => typ_top
  | typ_bvar J => typ_bvar J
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

(* substitute a qualifier for a qualifier variable *)
Fixpoint subst_qt (Z : atom) (P : qua) (T : typ) : typ :=
  match T with
  | typ_top => typ_top
  | typ_bvar J => typ_bvar J
  | typ_fvar X => typ_fvar X
  | typ_arrow T1 T2 => typ_arrow (subst_qqt Z P T1) (subst_qqt Z P T2)
  | typ_all T1 T2 => typ_all (subst_qt Z P T1) (subst_qqt Z P T2)
  | typ_qall Q T => typ_qall (subst_qq Z P Q) (subst_qqt Z P T)
  | typ_sum T1 T2 => typ_sum (subst_qqt Z P T1) (subst_qqt Z P T2)
  | typ_pair T1 T2 => typ_pair (subst_qqt Z P T1) (subst_qqt Z P T2)
  | typ_ref T1 => typ_ref (subst_qqt Z P T1)
  end
with subst_qqt (Z : atom) (P : qua) (T : qtyp) : qtyp :=
  match T with
  | qtyp_qtyp Q T => qtyp_qtyp (subst_qq Z P Q) (subst_qt Z P T)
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

(** * Bindings *)

Definition subst_tb (Z : atom) (U : typ) (b : binding) : binding :=
  match b with
  | bind_sub T => bind_sub (subst_tt Z U T)
  | bind_typ T => bind_typ (subst_tqt Z U T)
  | bind_qua Q => bind_qua Q
  end.

Definition subst_qb (Z : atom) (P : qua) (b : binding) : binding :=
  match b with
  | bind_sub T => bind_sub (subst_qt Z P T)
  | bind_typ T => bind_typ (subst_qqt Z P T)
  | bind_qua Q => bind_qua (subst_qq Z P Q)
  end.

Definition bkind (b : binding) : nat :=
  match b with
  | bind_sub _ => 0
  | bind_typ _ => 1
  | bind_qua _ => 2
  end.

Definition wf_binding (E : env) (b : binding) : Prop :=
  match b with
  | bind_sub T => wf_typ E T
  | bind_typ T => wf_qtyp E T
  | bind_qua Q => wf_qua E Q
  end.

(** * Local closure, unified de Bruijn levels *)

Fixpoint lc_qq (k : nat) (Q : qua) : Prop :=
  match Q with
  | qua_base _ => True
  | qua_bvar n => n < k
  | qua_fvar _ => True
  | qua_meet Q1 Q2 => lc_qq k Q1 /\ lc_qq k Q2
  | qua_join Q1 Q2 => lc_qq k Q1 /\ lc_qq k Q2
  end.

Fixpoint lc_tt (k : nat) (T : typ) : Prop :=
  match T with
  | typ_top => True
  | typ_bvar n => n < k
  | typ_fvar _ => True
  | typ_arrow T1 T2 => lc_tqt k T1 /\ lc_tqt (S k) T2
  | typ_all T1 T2 => lc_tt k T1 /\ lc_tqt (S k) T2
  | typ_qall Q T => lc_qq k Q /\ lc_tqt (S k) T
  | typ_sum T1 T2 => lc_tqt k T1 /\ lc_tqt k T2
  | typ_pair T1 T2 => lc_tqt k T1 /\ lc_tqt k T2
  | typ_ref T1 => lc_tqt k T1
  end
with lc_tqt (k : nat) (T : qtyp) : Prop :=
  match T with
  | qtyp_qtyp Q T => lc_qq k Q /\ lc_tt k T
  end.

Fixpoint lc_e (k : nat) (e : exp) : Prop :=
  match e with
  | exp_bvar n => n < k
  | exp_fvar _ => True
  | exp_abs P V e1 => lc_qq k P /\ lc_tqt k V /\ lc_e (S k) e1
  | exp_app e1 e2 => lc_e k e1 /\ lc_e k e2
  | exp_tabs P V e1 => lc_qq k P /\ lc_tt k V /\ lc_e (S k) e1
  | exp_tapp e1 V => lc_e k e1 /\ lc_tt k V
  | exp_qabs P Q e1 => lc_qq k P /\ lc_qq k Q /\ lc_e (S k) e1
  | exp_qapp e1 Q => lc_e k e1 /\ lc_qq k Q
  | exp_let e1 e2 => lc_e k e1 /\ lc_e (S k) e2
  | exp_inl P e1 => lc_qq k P /\ lc_e k e1
  | exp_inr P e1 => lc_qq k P /\ lc_e k e1
  | exp_case e1 e2 e3 => lc_e k e1 /\ lc_e (S k) e2 /\ lc_e (S k) e3
  | exp_pair P e1 e2 => lc_qq k P /\ lc_e k e1 /\ lc_e k e2
  | exp_first e1 => lc_e k e1
  | exp_second e1 => lc_e k e1
  | exp_ref P e1 => lc_qq k P /\ lc_e k e1
  | exp_ref_label P l => lc_qq k P
  | exp_deref e1 => lc_e k e1
  | exp_set_ref e1 e2 => lc_e k e1 /\ lc_e k e2
  | exp_upqual P e1 => lc_qq k P /\ lc_e k e1
  | exp_check P e1 => lc_qq k P /\ lc_e k e1
  end.

(** ===== Part 1: syntactic lemmas ===== *)
Section SyntacticLemmas.

(** ---- helper infrastructure ---- *)
Scheme typ_ind' := Induction for typ Sort Prop
  with qtyp_ind' := Induction for qtyp Sort Prop.
Combined Scheme typ_qtyp_mutind from typ_ind', qtyp_ind'.

Scheme type_ind' := Induction for type Sort Prop
  with qtype_ind' := Induction for qtype Sort Prop.
Combined Scheme type_qtype_mutind from type_ind', qtype_ind'.

Local Hint Extern 1 (_ <= _) => lia : core.
Local Hint Extern 1 (_ < _) => lia : core.

Ltac splits_hyps :=
  repeat match goal with H : _ /\ _ |- _ => destruct H end.

(* case analysis on a bound-variable test, in a hypothesis or in the goal *)
Ltac bvcase :=
  match goal with
  | H : context [if ?a == ?b then _ else _] |- _ =>
      revert H; destruct (a == b); simpl; intro H
  | |- context [if ?a == ?b then _ else _] =>
      destruct (a == b); simpl
  end.

Ltac ifcase :=
  repeat (match goal with
          | |- context [if ?a == ?b then _ else _] =>
              destruct (a == b); try simpl
          end).

(** monotonicity *)
Lemma lc_qq_mono : forall Q j k, lc_qq j Q -> j <= k -> lc_qq k Q.
Proof.
  induction Q; simpl; intros j k H Hjk; try exact I; try lia;
    destruct H; split; eauto.
Qed.

Lemma lc_tt_mono_mut :
  (forall T j k, lc_tt j T -> j <= k -> lc_tt k T) /\
  (forall T j k, lc_tqt j T -> j <= k -> lc_tqt k T).
Proof.
  apply typ_qtyp_mutind; simpl; intros; try exact I; try lia;
    splits_hyps; repeat split; eauto using lc_qq_mono.
Qed.

Lemma lc_tt_mono : forall T j k, lc_tt j T -> j <= k -> lc_tt k T.
Proof. exact (proj1 lc_tt_mono_mut). Qed.
Lemma lc_tqt_mono : forall T j k, lc_tqt j T -> j <= k -> lc_tqt k T.
Proof. exact (proj2 lc_tt_mono_mut). Qed.

(** inverse opening *)
Lemma lc_qq_open_inv : forall Q k X,
  lc_qq k (open_qq_rec k (qua_fvar X) Q) -> lc_qq (S k) Q.
Proof.
  induction Q; simpl; intros k X H; try exact I.
  - revert H; destruct (k == n); simpl; intro H; lia.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
Qed.

Lemma lc_tt_open_tt_inv_mut :
  (forall T k X, lc_tt k (open_tt_rec k (typ_fvar X) T) -> lc_tt (S k) T) /\
  (forall T k X, lc_tqt k (open_tqt_rec k (typ_fvar X) T) -> lc_tqt (S k) T).
Proof.
  apply typ_qtyp_mutind; simpl; intros; try exact I;
    try bvcase; splits_hyps; try lia; repeat split;
    eauto using lc_qq_mono.
Qed.

Lemma lc_tt_open_tt_inv : forall T k X,
  lc_tt k (open_tt_rec k (typ_fvar X) T) -> lc_tt (S k) T.
Proof. exact (proj1 lc_tt_open_tt_inv_mut). Qed.
Lemma lc_tqt_open_tqt_inv : forall T k X,
  lc_tqt k (open_tqt_rec k (typ_fvar X) T) -> lc_tqt (S k) T.
Proof. exact (proj2 lc_tt_open_tt_inv_mut). Qed.

Lemma lc_tt_open_qt_inv_mut :
  (forall T k X, lc_tt k (open_qt_rec k (qua_fvar X) T) -> lc_tt (S k) T) /\
  (forall T k X, lc_tqt k (open_qqt_rec k (qua_fvar X) T) -> lc_tqt (S k) T).
Proof.
  apply typ_qtyp_mutind; simpl; intros; try exact I;
    try bvcase; splits_hyps; try lia; repeat split;
    eauto using lc_qq_mono, lc_qq_open_inv.
Qed.

Lemma lc_tt_open_qt_inv : forall T k X,
  lc_tt k (open_qt_rec k (qua_fvar X) T) -> lc_tt (S k) T.
Proof. exact (proj1 lc_tt_open_qt_inv_mut). Qed.
Lemma lc_tqt_open_qqt_inv : forall T k X,
  lc_tqt k (open_qqt_rec k (qua_fvar X) T) -> lc_tqt (S k) T.
Proof. exact (proj2 lc_tt_open_qt_inv_mut). Qed.

Lemma lc_e_open_ee_inv : forall e k x,
  lc_e k (open_ee_rec k (exp_fvar x) e) -> lc_e (S k) e.
Proof.
  induction e; simpl; intros k x H; try exact I;
    try bvcase; splits_hyps; try lia; repeat split;
    eauto using lc_qq_mono, lc_tt_mono, lc_tqt_mono.
Qed.

Lemma lc_e_open_te_inv : forall e k X,
  lc_e k (open_te_rec k (typ_fvar X) e) -> lc_e (S k) e.
Proof.
  induction e; simpl; intros k x H; try exact I;
    try lia; splits_hyps; repeat split;
    eauto using lc_qq_mono, lc_tt_open_tt_inv, lc_tqt_open_tqt_inv.
Qed.

Lemma lc_e_open_qe_inv : forall e k X,
  lc_e k (open_qe_rec k (qua_fvar X) e) -> lc_e (S k) e.
Proof.
  induction e; simpl; intros k x H; try exact I;
    try lia; splits_hyps; repeat split;
    eauto using lc_qq_open_inv, lc_tt_open_qt_inv, lc_tqt_open_qqt_inv.
Qed.

(** ---- local closure ---- *)
Lemma qual_lc : forall Q, qual Q -> lc_qq 0 Q.
Proof.
  induction 1; simpl; try exact I; split; auto.
Qed.

Lemma type_qtype_lc_mut :
  (forall T, type T -> lc_tt 0 T) /\ (forall T, qtype T -> lc_tqt 0 T).
Proof.
  apply (type_qtype_mutind (fun T _ => lc_tt 0 T) (fun T _ => lc_tqt 0 T)); simpl.
  - exact I.
  - intros; exact I.
  - intros T1 T2 _ I1 _ I2. split; [assumption | eapply lc_tqt_mono; eauto].
  - intros L T1 T2 t IH1 q IH2. split; [assumption |].
    destruct (atom_fresh L) as [x Hx].
    apply (lc_tqt_open_tqt_inv T2 0 x). exact (IH2 x Hx).
  - intros L Q T q q0 IH. split; [apply qual_lc; assumption |].
    destruct (atom_fresh L) as [x Hx].
    apply (lc_tqt_open_qqt_inv T 0 x). exact (IH x Hx).
  - intros T1 T2 _ I1 _ I2. split; assumption.
  - intros T1 T2 _ I1 _ I2. split; assumption.
  - intros Q T q t IH. split; [apply qual_lc; assumption | assumption].
Qed.

Lemma type_lc : forall T, type T -> lc_tt 0 T.
Proof. exact (proj1 type_qtype_lc_mut). Qed.
Lemma qtype_lc : forall T, qtype T -> lc_tqt 0 T.
Proof. exact (proj2 type_qtype_lc_mut). Qed.

Lemma expr_lc : forall e, expr e -> lc_e 0 e.
Proof.
  induction 1; unfold open_ee, open_te, open_qe in *; simpl; repeat split;
    try (apply qual_lc; assumption); try (apply type_lc; assumption);
    try (apply qtype_lc; assumption); try assumption;
    destruct (atom_fresh L) as [x Hx].
  - apply (lc_e_open_ee_inv e1 0 x). eauto.
  - apply (lc_e_open_te_inv e1 0 x). eauto.
  - apply (lc_e_open_qe_inv e1 0 x). eauto.
  - apply (lc_e_open_ee_inv e2 0 x). eauto.
  - apply (lc_e_open_ee_inv e2 0 x). eauto.
  - apply (lc_e_open_ee_inv e3 0 x). eauto.
Qed.

(** ---- opening a locally closed term is the identity ---- *)
Lemma lc_qq_open_id : forall Q j k R, lc_qq j Q -> j <= k -> open_qq_rec k R Q = Q.
Proof.
  induction Q; simpl; intros j k R H Hjk; try reflexivity.
  - destruct (k == n); [exfalso; lia | reflexivity].
  - destruct H; f_equal; eauto.
  - destruct H; f_equal; eauto.
Qed.

Lemma lc_tt_open_tt_id_mut :
  (forall T j k U, lc_tt j T -> j <= k -> open_tt_rec k U T = T) /\
  (forall T j k U, lc_tqt j T -> j <= k -> open_tqt_rec k U T = T).
Proof.
  apply typ_qtyp_mutind; simpl; intros; try reflexivity;
    try (destruct (k == n); [exfalso; lia | reflexivity]);
    splits_hyps; f_equal; eauto.
Qed.

Lemma lc_tt_open_tt_id : forall T j k U, lc_tt j T -> j <= k -> open_tt_rec k U T = T.
Proof. exact (proj1 lc_tt_open_tt_id_mut). Qed.
Lemma lc_tqt_open_tqt_id : forall T j k U, lc_tqt j T -> j <= k -> open_tqt_rec k U T = T.
Proof. exact (proj2 lc_tt_open_tt_id_mut). Qed.

Lemma lc_tt_open_qt_id_mut :
  (forall T j k R, lc_tt j T -> j <= k -> open_qt_rec k R T = T) /\
  (forall T j k R, lc_tqt j T -> j <= k -> open_qqt_rec k R T = T).
Proof.
  apply typ_qtyp_mutind; simpl; intros; try reflexivity;
    splits_hyps; f_equal; eauto using lc_qq_open_id.
Qed.

Lemma lc_tt_open_qt_id : forall T j k R, lc_tt j T -> j <= k -> open_qt_rec k R T = T.
Proof. exact (proj1 lc_tt_open_qt_id_mut). Qed.
Lemma lc_tqt_open_qqt_id : forall T j k R, lc_tqt j T -> j <= k -> open_qqt_rec k R T = T.
Proof. exact (proj2 lc_tt_open_qt_id_mut). Qed.

Lemma lc_e_open_ee_id : forall e j k u, lc_e j e -> j <= k -> open_ee_rec k u e = e.
Proof.
  induction e; simpl; intros j k u H Hjk; try reflexivity;
    try (destruct (k == n); [exfalso; lia | reflexivity]);
    splits_hyps; f_equal; eauto.
Qed.

Lemma lc_e_open_te_id : forall e j k U, lc_e j e -> j <= k -> open_te_rec k U e = e.
Proof.
  induction e; simpl; intros j k U H Hjk; try reflexivity;
    splits_hyps; f_equal;
    eauto using lc_tt_open_tt_id, lc_tqt_open_tqt_id.
Qed.

Lemma lc_e_open_qe_id : forall e j k R, lc_e j e -> j <= k -> open_qe_rec k R e = e.
Proof.
  induction e; simpl; intros j k R H Hjk; try reflexivity;
    splits_hyps; f_equal;
    eauto using lc_qq_open_id, lc_tt_open_qt_id, lc_tqt_open_qqt_id.
Qed.

Lemma qual_open_qq : forall Q k R, qual Q -> open_qq_rec k R Q = Q.
Proof. intros. eapply lc_qq_open_id; [apply qual_lc; eassumption | lia]. Qed.
Lemma type_open_tt : forall T k U, type T -> open_tt_rec k U T = T.
Proof. intros. eapply lc_tt_open_tt_id; [apply type_lc; eassumption | lia]. Qed.
Lemma type_open_qt : forall T k R, type T -> open_qt_rec k R T = T.
Proof. intros. eapply lc_tt_open_qt_id; [apply type_lc; eassumption | lia]. Qed.
Lemma qtype_open_tqt : forall T k U, qtype T -> open_tqt_rec k U T = T.
Proof. intros. eapply lc_tqt_open_tqt_id; [apply qtype_lc; eassumption | lia]. Qed.
Lemma qtype_open_qqt : forall T k R, qtype T -> open_qqt_rec k R T = T.
Proof. intros. eapply lc_tqt_open_qqt_id; [apply qtype_lc; eassumption | lia]. Qed.
Lemma expr_open_ee : forall e k u, expr e -> open_ee_rec k u e = e.
Proof. intros. eapply lc_e_open_ee_id; [apply expr_lc; eassumption | lia]. Qed.
Lemma expr_open_te : forall e k U, expr e -> open_te_rec k U e = e.
Proof. intros. eapply lc_e_open_te_id; [apply expr_lc; eassumption | lia]. Qed.
Lemma expr_open_qe : forall e k R, expr e -> open_qe_rec k R e = e.
Proof. intros. eapply lc_e_open_qe_id; [apply expr_lc; eassumption | lia]. Qed.

(** ---- substitution commutes with opening ---- *)
(* qualifier-variable substitution *)
Lemma subst_qq_open_qq : forall P Z Q R k, qual P ->
  subst_qq Z P (open_qq_rec k R Q) = open_qq_rec k (subst_qq Z P R) (subst_qq Z P Q).
Proof.
  induction Q; simpl; intros R k Hq; ifcase; try reflexivity;
    try (rewrite qual_open_qq by assumption; reflexivity);
    f_equal; auto.
Qed.

Lemma subst_qt_open_qt_mut : forall P Z R, qual P ->
  (forall T k, subst_qt Z P (open_qt_rec k R T) = open_qt_rec k (subst_qq Z P R) (subst_qt Z P T)) /\
  (forall T k, subst_qqt Z P (open_qqt_rec k R T) = open_qqt_rec k (subst_qq Z P R) (subst_qqt Z P T)).
Proof.
  intros P Z R Hq. apply typ_qtyp_mutind; simpl; intros; try reflexivity;
    f_equal; eauto using subst_qq_open_qq.
Qed.

Lemma subst_qt_open_qt : forall P Z T R k, qual P ->
  subst_qt Z P (open_qt_rec k R T) = open_qt_rec k (subst_qq Z P R) (subst_qt Z P T).
Proof. intros. exact (proj1 (subst_qt_open_qt_mut P Z R H) T k). Qed.
Lemma subst_qqt_open_qqt : forall P Z T R k, qual P ->
  subst_qqt Z P (open_qqt_rec k R T) = open_qqt_rec k (subst_qq Z P R) (subst_qqt Z P T).
Proof. intros. exact (proj2 (subst_qt_open_qt_mut P Z R H) T k). Qed.

Lemma subst_qt_open_tt_mut : forall P Z U,
  (forall T k, subst_qt Z P (open_tt_rec k U T) = open_tt_rec k (subst_qt Z P U) (subst_qt Z P T)) /\
  (forall T k, subst_qqt Z P (open_tqt_rec k U T) = open_tqt_rec k (subst_qt Z P U) (subst_qqt Z P T)).
Proof.
  intros P Z U. apply typ_qtyp_mutind; simpl; intros; ifcase; try reflexivity;
    f_equal; eauto.
Qed.

Lemma subst_qt_open_tt : forall P Z T U k,
  subst_qt Z P (open_tt_rec k U T) = open_tt_rec k (subst_qt Z P U) (subst_qt Z P T).
Proof. intros. exact (proj1 (subst_qt_open_tt_mut P Z U) T k). Qed.
Lemma subst_qqt_open_tqt : forall P Z T U k,
  subst_qqt Z P (open_tqt_rec k U T) = open_tqt_rec k (subst_qt Z P U) (subst_qqt Z P T).
Proof. intros. exact (proj2 (subst_qt_open_tt_mut P Z U) T k). Qed.

Lemma subst_qe_open_ee : forall P Z e u k,
  subst_qe Z P (open_ee_rec k u e) = open_ee_rec k (subst_qe Z P u) (subst_qe Z P e).
Proof.
  intros P Z e. induction e; intros u k; simpl; ifcase; try reflexivity;
    f_equal; eauto.
Qed.

Lemma subst_qe_open_te : forall P Z e U k,
  subst_qe Z P (open_te_rec k U e) = open_te_rec k (subst_qt Z P U) (subst_qe Z P e).
Proof.
  intros P Z e. induction e; intros U k; simpl; try reflexivity;
    f_equal; eauto using subst_qt_open_tt, subst_qqt_open_tqt.
Qed.

Lemma subst_qe_open_qe : forall P Z e R k, qual P ->
  subst_qe Z P (open_qe_rec k R e) = open_qe_rec k (subst_qq Z P R) (subst_qe Z P e).
Proof.
  intros P Z e R k Hq. revert k. induction e; intros k; simpl; try reflexivity;
    f_equal; eauto using subst_qq_open_qq, subst_qt_open_qt, subst_qqt_open_qqt.
Qed.

(* type-variable substitution *)
Lemma subst_tt_open_tt_mut : forall U Z V, type U ->
  (forall T k, subst_tt Z U (open_tt_rec k V T) = open_tt_rec k (subst_tt Z U V) (subst_tt Z U T)) /\
  (forall T k, subst_tqt Z U (open_tqt_rec k V T) = open_tqt_rec k (subst_tt Z U V) (subst_tqt Z U T)).
Proof.
  intros U Z V Hu. apply typ_qtyp_mutind; simpl; intros; ifcase; try reflexivity;
    try (rewrite type_open_tt by assumption; reflexivity);
    f_equal; eauto.
Qed.

Lemma subst_tt_open_tt : forall U Z T V k, type U ->
  subst_tt Z U (open_tt_rec k V T) = open_tt_rec k (subst_tt Z U V) (subst_tt Z U T).
Proof. intros. exact (proj1 (subst_tt_open_tt_mut U Z V H) T k). Qed.
Lemma subst_tqt_open_tqt : forall U Z T V k, type U ->
  subst_tqt Z U (open_tqt_rec k V T) = open_tqt_rec k (subst_tt Z U V) (subst_tqt Z U T).
Proof. intros. exact (proj2 (subst_tt_open_tt_mut U Z V H) T k). Qed.

Lemma subst_tt_open_qt_mut : forall U Z R, type U ->
  (forall T k, subst_tt Z U (open_qt_rec k R T) = open_qt_rec k R (subst_tt Z U T)) /\
  (forall T k, subst_tqt Z U (open_qqt_rec k R T) = open_qqt_rec k R (subst_tqt Z U T)).
Proof.
  intros U Z R Hu. apply typ_qtyp_mutind; simpl; intros; ifcase; try reflexivity;
    try (rewrite type_open_qt by assumption; reflexivity);
    f_equal; eauto.
Qed.

Lemma subst_tt_open_qt : forall U Z T R k, type U ->
  subst_tt Z U (open_qt_rec k R T) = open_qt_rec k R (subst_tt Z U T).
Proof. intros. exact (proj1 (subst_tt_open_qt_mut U Z R H) T k). Qed.
Lemma subst_tqt_open_qqt : forall U Z T R k, type U ->
  subst_tqt Z U (open_qqt_rec k R T) = open_qqt_rec k R (subst_tqt Z U T).
Proof. intros. exact (proj2 (subst_tt_open_qt_mut U Z R H) T k). Qed.

Lemma subst_te_open_ee : forall U Z e u k,
  subst_te Z U (open_ee_rec k u e) = open_ee_rec k (subst_te Z U u) (subst_te Z U e).
Proof.
  intros U Z e. induction e; intros u k; simpl; ifcase; try reflexivity;
    f_equal; eauto.
Qed.

Lemma subst_te_open_te : forall U Z e V k, type U ->
  subst_te Z U (open_te_rec k V e) = open_te_rec k (subst_tt Z U V) (subst_te Z U e).
Proof.
  intros U Z e V k Hu. revert k. induction e; intros k; simpl; try reflexivity;
    f_equal; eauto using subst_tt_open_tt, subst_tqt_open_tqt.
Qed.

Lemma subst_te_open_qe : forall U Z e R k, type U ->
  subst_te Z U (open_qe_rec k R e) = open_qe_rec k R (subst_te Z U e).
Proof.
  intros U Z e R k Hu. revert k. induction e; intros k; simpl; try reflexivity;
    f_equal; eauto using subst_tt_open_qt, subst_tqt_open_qqt.
Qed.

(* term-variable substitution *)
Lemma subst_ee_open_ee : forall u Z e v k, expr u ->
  subst_ee Z u (open_ee_rec k v e) = open_ee_rec k (subst_ee Z u v) (subst_ee Z u e).
Proof.
  intros u Z e v k Hu. revert k. induction e; intros k; simpl; ifcase; try reflexivity;
    try (rewrite expr_open_ee by assumption; reflexivity);
    f_equal; eauto.
Qed.

Lemma subst_ee_open_te : forall u Z e U k, expr u ->
  subst_ee Z u (open_te_rec k U e) = open_te_rec k U (subst_ee Z u e).
Proof.
  intros u Z e U k Hu. revert k. induction e; intros k; simpl; ifcase; try reflexivity;
    try (rewrite expr_open_te by assumption; reflexivity);
    f_equal; eauto.
Qed.

Lemma subst_ee_open_qe : forall u Z e R k, expr u ->
  subst_ee Z u (open_qe_rec k R e) = open_qe_rec k R (subst_ee Z u e).
Proof.
  intros u Z e R k Hu. revert k. induction e; intros k; simpl; ifcase; try reflexivity;
    try (rewrite expr_open_qe by assumption; reflexivity);
    f_equal; eauto.
Qed.

(** ---- "intro": opening with a term = opening with a fresh variable, then substituting ---- *)
Ltac fin_intro :=
  try reflexivity; try (exfalso; fsetdec); try congruence.

Lemma subst_qq_intro : forall X Q P k, X `notin` fv_qq Q ->
  open_qq_rec k P Q = subst_qq X P (open_qq_rec k (qua_fvar X) Q).
Proof.
  induction Q; simpl; intros P k H; ifcase; fin_intro; try destruct_notin;
    f_equal; auto.
Qed.

Lemma subst_qt_intro_mut : forall X P,
  (forall T k, X `notin` fv_qt T ->
    open_qt_rec k P T = subst_qt X P (open_qt_rec k (qua_fvar X) T)) /\
  (forall T k, X `notin` fv_qqt T ->
    open_qqt_rec k P T = subst_qqt X P (open_qqt_rec k (qua_fvar X) T)).
Proof.
  intros X P. apply typ_qtyp_mutind; simpl; intros; try reflexivity;
    destruct_notin; f_equal; eauto using subst_qq_intro.
Qed.

Lemma subst_qt_intro : forall X T P k, X `notin` fv_qt T ->
  open_qt_rec k P T = subst_qt X P (open_qt_rec k (qua_fvar X) T).
Proof. intros. exact (proj1 (subst_qt_intro_mut X P) T k H). Qed.
Lemma subst_qqt_intro : forall X T P k, X `notin` fv_qqt T ->
  open_qqt_rec k P T = subst_qqt X P (open_qqt_rec k (qua_fvar X) T).
Proof. intros. exact (proj2 (subst_qt_intro_mut X P) T k H). Qed.

Lemma subst_tt_intro_mut : forall X U,
  (forall T k, X `notin` fv_tt T ->
    open_tt_rec k U T = subst_tt X U (open_tt_rec k (typ_fvar X) T)) /\
  (forall T k, X `notin` fv_tqt T ->
    open_tqt_rec k U T = subst_tqt X U (open_tqt_rec k (typ_fvar X) T)).
Proof.
  intros X U. apply typ_qtyp_mutind; simpl; intros; ifcase; fin_intro;
    destruct_notin; f_equal; eauto.
Qed.

Lemma subst_tt_intro : forall X T U k, X `notin` fv_tt T ->
  open_tt_rec k U T = subst_tt X U (open_tt_rec k (typ_fvar X) T).
Proof. intros. exact (proj1 (subst_tt_intro_mut X U) T k H). Qed.
Lemma subst_tqt_intro : forall X T U k, X `notin` fv_tqt T ->
  open_tqt_rec k U T = subst_tqt X U (open_tqt_rec k (typ_fvar X) T).
Proof. intros. exact (proj2 (subst_tt_intro_mut X U) T k H). Qed.

Lemma subst_te_intro : forall X e U k, X `notin` fv_te e ->
  open_te_rec k U e = subst_te X U (open_te_rec k (typ_fvar X) e).
Proof.
  intros X e U. induction e; intros k H; simpl in *; destruct_notin;
    try reflexivity; f_equal; eauto using subst_tt_intro, subst_tqt_intro.
Qed.

Lemma subst_qe_intro : forall X e P k, X `notin` fv_qe e ->
  open_qe_rec k P e = subst_qe X P (open_qe_rec k (qua_fvar X) e).
Proof.
  intros X e P. induction e; intros k H; simpl in *; destruct_notin;
    try reflexivity;
    f_equal; eauto using subst_qq_intro, subst_qt_intro, subst_qqt_intro.
Qed.

Lemma subst_ee_intro : forall x e u k, x `notin` fv_ee e ->
  open_ee_rec k u e = subst_ee x u (open_ee_rec k (exp_fvar x) e).
Proof.
  intros x e u. induction e; intros k H; simpl in *; destruct_notin; ifcase;
    fin_intro; f_equal; eauto.
Qed.

(** ---- substituting a fresh variable is the identity ---- *)
Lemma subst_qq_fresh : forall X Q P, X `notin` fv_qq Q -> subst_qq X P Q = Q.
Proof.
  induction Q; simpl; intros P H; ifcase; fin_intro; destruct_notin; f_equal; auto.
Qed.

Lemma subst_qt_fresh_mut : forall X P,
  (forall T, X `notin` fv_qt T -> subst_qt X P T = T) /\
  (forall T, X `notin` fv_qqt T -> subst_qqt X P T = T).
Proof.
  intros X P. apply typ_qtyp_mutind; simpl; intros; try reflexivity;
    destruct_notin; f_equal; eauto using subst_qq_fresh.
Qed.

Lemma subst_qt_fresh : forall X T P, X `notin` fv_qt T -> subst_qt X P T = T.
Proof. intros. exact (proj1 (subst_qt_fresh_mut X P) T H). Qed.
Lemma subst_qqt_fresh : forall X T P, X `notin` fv_qqt T -> subst_qqt X P T = T.
Proof. intros. exact (proj2 (subst_qt_fresh_mut X P) T H). Qed.

Lemma subst_tt_fresh_mut : forall X U,
  (forall T, X `notin` fv_tt T -> subst_tt X U T = T) /\
  (forall T, X `notin` fv_tqt T -> subst_tqt X U T = T).
Proof.
  intros X U. apply typ_qtyp_mutind; simpl; intros; ifcase; fin_intro;
    destruct_notin; f_equal; eauto.
Qed.

Lemma subst_tt_fresh : forall X T U, X `notin` fv_tt T -> subst_tt X U T = T.
Proof. intros. exact (proj1 (subst_tt_fresh_mut X U) T H). Qed.
Lemma subst_tqt_fresh : forall X T U, X `notin` fv_tqt T -> subst_tqt X U T = T.
Proof. intros. exact (proj2 (subst_tt_fresh_mut X U) T H). Qed.

(** ---- opening only grows the set of free variables ---- *)
Lemma fv_qq_open_qq_lower : forall Q R k, fv_qq Q [<=] fv_qq (open_qq_rec k R Q).
Proof.
  induction Q; intros R k; simpl; try fsetdec;
    try (destruct (k == n); fsetdec);
    pose proof (IHQ1 R k); pose proof (IHQ2 R k); fsetdec.
Qed.

Ltac inst_ihs k :=
  repeat match goal with
    | IH : forall k0 : nat, _ |- _ =>
        let H1 := fresh in let H2 := fresh in
        pose proof (IH k) as H1; pose proof (IH (S k)) as H2; clear IH
    end.

Lemma fv_tt_open_tt_lower_mut : forall U,
  (forall T k, fv_tt T [<=] fv_tt (open_tt_rec k U T)) /\
  (forall T k, fv_tqt T [<=] fv_tqt (open_tqt_rec k U T)).
Proof.
  intros U. apply typ_qtyp_mutind; simpl; intros; try fsetdec;
    inst_ihs k; fsetdec.
Qed.

Lemma fv_tt_open_tt_lower : forall T U k, fv_tt T [<=] fv_tt (open_tt_rec k U T).
Proof. intros. exact (proj1 (fv_tt_open_tt_lower_mut U) T k). Qed.
Lemma fv_tqt_open_tqt_lower : forall T U k, fv_tqt T [<=] fv_tqt (open_tqt_rec k U T).
Proof. intros. exact (proj2 (fv_tt_open_tt_lower_mut U) T k). Qed.

Lemma fv_qt_open_tt_lower_mut : forall U,
  (forall T k, fv_qt T [<=] fv_qt (open_tt_rec k U T)) /\
  (forall T k, fv_qqt T [<=] fv_qqt (open_tqt_rec k U T)).
Proof.
  intros U. apply typ_qtyp_mutind; simpl; intros; try fsetdec;
    inst_ihs k; fsetdec.
Qed.

Lemma fv_qt_open_tt_lower : forall T U k, fv_qt T [<=] fv_qt (open_tt_rec k U T).
Proof. intros. exact (proj1 (fv_qt_open_tt_lower_mut U) T k). Qed.
Lemma fv_qqt_open_tqt_lower : forall T U k, fv_qqt T [<=] fv_qqt (open_tqt_rec k U T).
Proof. intros. exact (proj2 (fv_qt_open_tt_lower_mut U) T k). Qed.

Lemma fv_tt_open_qt_lower_mut : forall R,
  (forall T k, fv_tt T [<=] fv_tt (open_qt_rec k R T)) /\
  (forall T k, fv_tqt T [<=] fv_tqt (open_qqt_rec k R T)).
Proof.
  intros R. apply typ_qtyp_mutind; simpl; intros; try fsetdec;
    inst_ihs k; fsetdec.
Qed.

Lemma fv_tt_open_qt_lower : forall T R k, fv_tt T [<=] fv_tt (open_qt_rec k R T).
Proof. intros. exact (proj1 (fv_tt_open_qt_lower_mut R) T k). Qed.
Lemma fv_tqt_open_qqt_lower : forall T R k, fv_tqt T [<=] fv_tqt (open_qqt_rec k R T).
Proof. intros. exact (proj2 (fv_tt_open_qt_lower_mut R) T k). Qed.

Lemma fv_qt_open_qt_lower_mut : forall R,
  (forall T k, fv_qt T [<=] fv_qt (open_qt_rec k R T)) /\
  (forall T k, fv_qqt T [<=] fv_qqt (open_qqt_rec k R T)).
Proof.
  intros R. apply typ_qtyp_mutind; simpl; intros; try fsetdec;
    inst_ihs k;
    try match goal with q : qua |- _ => pose proof (fv_qq_open_qq_lower q R k) end;
    fsetdec.
Qed.

Lemma fv_qt_open_qt_lower : forall T R k, fv_qt T [<=] fv_qt (open_qt_rec k R T).
Proof. intros. exact (proj1 (fv_qt_open_qt_lower_mut R) T k). Qed.
Lemma fv_qqt_open_qqt_lower : forall T R k, fv_qqt T [<=] fv_qqt (open_qqt_rec k R T).
Proof. intros. exact (proj2 (fv_qt_open_qt_lower_mut R) T k). Qed.
End SyntacticLemmas.

(** ===== Part 2: well-formedness ===== *)

Scheme wf_typ_mut := Induction for wf_typ Sort Prop
  with wf_qtyp_mut := Induction for wf_qtyp Sort Prop.

Definition env_sim (E1 E2 : env) : Prop :=
  forall x b, binds x b E1 -> bkind b <> 1 ->
    exists b', binds x b' E2 /\ bkind b' = bkind b.

Lemma env_sim_cons : forall E1 E2 x b,
  env_sim E1 E2 -> env_sim (x ~ b ++ E1) (x ~ b ++ E2).
Proof.
  intros E1 E2 x b H y c Hb Hk.
  simpl_env in Hb.
  destruct (binds_cons_1 _ _ _ _ _ _ Hb) as [[-> ->]|Hb'].
  - exists b; split; [apply binds_cons_2; auto | auto].
  - destruct (H _ _ Hb' Hk) as [b' [? ?]]. exists b'; split; [|auto].
    simpl_env. apply binds_cons; auto.
Qed.

Lemma env_sim_weaken : forall F G E, env_sim (F ++ E) (F ++ G ++ E).
Proof.
  intros F G E x b Hb Hk. exists b; split; [apply binds_weaken; auto|auto].
Qed.

Lemma env_sim_narrow : forall F X b b' E,
  bkind b = bkind b' -> env_sim (F ++ X ~ b ++ E) (F ++ X ~ b' ++ E).
Proof.
  intros F X b b' E Hk x c Hb Hc.
  apply binds_app_iff in Hb. destruct Hb as [Hb|Hb].
  - exists c; split; [apply binds_app_l; auto|auto].
  - simpl_env in Hb. apply binds_cons_iff in Hb. destruct Hb as [[-> ->]|Hb].
    + exists b'; split; [apply binds_app_r; apply binds_cons_2; auto|auto].
    + exists c; split; [apply binds_app_r; simpl_env; apply binds_cons; auto|auto].
Qed.

Lemma env_sim_strengthen : forall F x T E,
  env_sim (F ++ x ~ bind_typ T ++ E) (F ++ E).
Proof.
  intros F x T E y c Hb Hc.
  apply binds_app_iff in Hb. destruct Hb as [Hb|Hb].
  - exists c; split; [apply binds_app_l; auto|auto].
  - simpl_env in Hb. apply binds_cons_iff in Hb. destruct Hb as [[-> ->]|Hb].
    + simpl in Hc. congruence.
    + exists c; split; [apply binds_app_r; auto|auto].
Qed.

Lemma wf_qua_sim : forall E1 Q, wf_qua E1 Q ->
  forall E2, env_sim E1 E2 -> wf_qua E2 Q.
Proof.
  induction 1; intros E2 Hs; eauto using wf_qua.
  destruct (Hs _ _ H) as [b' [Hb Hk]]; [simpl; congruence|].
  destruct b'; simpl in Hk; try discriminate. eauto using wf_qua.
Qed.

Lemma wf_typ_sim_aux :
  (forall E1 T, wf_typ E1 T -> forall E2, env_sim E1 E2 -> wf_typ E2 T) /\
  (forall E1 T, wf_qtyp E1 T -> forall E2, env_sim E1 E2 -> wf_qtyp E2 T).
Proof.
  split.
  - intros E1 T H. 
    apply (wf_typ_mut
     (fun E1 T _ => forall E2, env_sim E1 E2 -> wf_typ E2 T)
     (fun E1 T _ => forall E2, env_sim E1 E2 -> wf_qtyp E2 T)); 
     intros; eauto using wf_typ, wf_qtyp, wf_qua_sim.
    + destruct (H0 _ _ b) as [b' [Hb Hk]]; [simpl; congruence|].
      destruct b'; simpl in Hk; try discriminate. eauto using wf_typ.
    + apply wf_typ_all with (L := L); eauto. intros.
      apply H1; auto. apply env_sim_cons; auto.
    + apply wf_typ_qall with (L := L); eauto using wf_qua_sim. intros.
      apply H0; auto. apply env_sim_cons; auto.
  - intros E1 T H. 
    apply (wf_qtyp_mut
     (fun E1 T _ => forall E2, env_sim E1 E2 -> wf_typ E2 T)
     (fun E1 T _ => forall E2, env_sim E1 E2 -> wf_qtyp E2 T)); 
     intros; eauto using wf_typ, wf_qtyp, wf_qua_sim.
    + destruct (H0 _ _ b) as [b' [Hb Hk]]; [simpl; congruence|].
      destruct b'; simpl in Hk; try discriminate. eauto using wf_typ.
    + apply wf_typ_all with (L := L); eauto. intros.
      apply H1; auto. apply env_sim_cons; auto.
    + apply wf_typ_qall with (L := L); eauto using wf_qua_sim. intros.
      apply H0; auto. apply env_sim_cons; auto.
Qed.

Combined Scheme wf_comb from wf_typ_mut, wf_qtyp_mut.

Lemma wf_typ_sim : forall E1 T, wf_typ E1 T -> forall E2, env_sim E1 E2 -> wf_typ E2 T.
Proof. intros. destruct wf_typ_sim_aux as [H1 _]. eauto. Qed.
Lemma wf_qtyp_sim : forall E1 T, wf_qtyp E1 T -> forall E2, env_sim E1 E2 -> wf_qtyp E2 T.
Proof. intros. destruct wf_typ_sim_aux as [_ H1]. eauto. Qed.

Lemma wf_qua_weaken : forall F G E Q, wf_qua (F ++ E) Q -> wf_qua (F ++ G ++ E) Q.
Proof. intros. eapply wf_qua_sim; eauto using env_sim_weaken. Qed.
Lemma wf_typ_weaken : forall F G E T, wf_typ (F ++ E) T -> wf_typ (F ++ G ++ E) T.
Proof. intros. eapply wf_typ_sim; eauto using env_sim_weaken. Qed.
Lemma wf_qtyp_weaken : forall F G E T, wf_qtyp (F ++ E) T -> wf_qtyp (F ++ G ++ E) T.
Proof. intros. eapply wf_qtyp_sim; eauto using env_sim_weaken. Qed.

Lemma wf_qua_narrow : forall F X b b' E Q,
  bkind b = bkind b' -> wf_qua (F ++ X ~ b ++ E) Q -> wf_qua (F ++ X ~ b' ++ E) Q.
Proof. intros. eapply wf_qua_sim; eauto using env_sim_narrow. Qed.
Lemma wf_typ_narrow : forall F X b b' E T,
  bkind b = bkind b' -> wf_typ (F ++ X ~ b ++ E) T -> wf_typ (F ++ X ~ b' ++ E) T.
Proof. intros. eapply wf_typ_sim; eauto using env_sim_narrow. Qed.
Lemma wf_qtyp_narrow : forall F X b b' E T,
  bkind b = bkind b' -> wf_qtyp (F ++ X ~ b ++ E) T -> wf_qtyp (F ++ X ~ b' ++ E) T.
Proof. intros. eapply wf_qtyp_sim; eauto using env_sim_narrow. Qed.

Lemma wf_qua_strengthen : forall F x T E Q,
  wf_qua (F ++ x ~ bind_typ T ++ E) Q -> wf_qua (F ++ E) Q.
Proof. intros. eapply wf_qua_sim; eauto using env_sim_strengthen. Qed.
Lemma wf_typ_strengthen : forall F x U E T,
  wf_typ (F ++ x ~ bind_typ U ++ E) T -> wf_typ (F ++ E) T.
Proof. intros. eapply wf_typ_sim; eauto using env_sim_strengthen. Qed.
Lemma wf_qtyp_strengthen : forall F x U E T,
  wf_qtyp (F ++ x ~ bind_typ U ++ E) T -> wf_qtyp (F ++ E) T.
Proof. intros. eapply wf_qtyp_sim; eauto using env_sim_strengthen. Qed.

Lemma wf_env_uniq : forall E, wf_env E -> uniq E.
Proof.
  induction 1; simpl_env; auto; apply uniq_push; auto.
Qed.

Lemma wf_qua_qual : forall E Q, wf_qua E Q -> qual Q.
Proof. induction 1; eauto using qual. Qed.

Lemma wf_typ_type_aux :
  (forall E T, wf_typ E T -> type T) /\ (forall E T, wf_qtyp E T -> qtype T).
Proof.
  apply (wf_comb (fun E T _ => type T) (fun E T _ => qtype T)); intros;
    eauto using type, qtype, wf_qua_qual.
Qed.
Lemma wf_typ_type : forall E T, wf_typ E T -> type T.
Proof. intros. destruct wf_typ_type_aux as [H1 _]. eauto. Qed.
Lemma wf_qtyp_qtype : forall E T, wf_qtyp E T -> qtype T.
Proof. intros. destruct wf_typ_type_aux as [_ H1]. eauto. Qed.

Lemma dom_narrow : forall (F : env) X b b' E,
  dom (F ++ X ~ b ++ E) [=] dom (F ++ X ~ b' ++ E).
Proof. intros. simpl_env. fsetdec. Qed.

Lemma wf_env_narrow : forall F X b b' E,
  wf_env (F ++ X ~ b ++ E) -> wf_binding E b' -> bkind b = bkind b' ->
  wf_env (F ++ X ~ b' ++ E).
Proof.
  induction F as [|[y c] F IH]; intros X b b' E Hw Hb Hk.
  - simpl_env in *. inversion Hw; subst; destruct b'; simpl in *; try discriminate;
      constructor; auto.
  - rewrite_env (y ~ c ++ (F ++ X ~ b ++ E)) in Hw.
    rewrite_env (y ~ c ++ (F ++ X ~ b' ++ E)).
    inversion Hw; subst; clear Hw.
    + apply wf_env_sub; [exact (IH _ _ _ _ H2 Hb Hk) | exact (wf_typ_narrow _ _ _ _ _ _ Hk H3) | simpl_env in *; fsetdec].
    + apply wf_env_typ; [exact (IH _ _ _ _ H2 Hb Hk) | exact (wf_qtyp_narrow _ _ _ _ _ _ Hk H3) | simpl_env in *; fsetdec].
    + apply wf_env_qua; [exact (IH _ _ _ _ H2 Hb Hk) | exact (wf_qua_narrow _ _ _ _ _ _ Hk H3) | simpl_env in *; fsetdec].
Qed.

Lemma wf_env_strengthen : forall F x T E,
  wf_env (F ++ x ~ bind_typ T ++ E) -> wf_env (F ++ E).
Proof.
  induction F as [|[y c] F IH]; intros x T E Hw.
  - simpl_env in *. inversion Hw; auto.
  - rewrite_env (y ~ c ++ (F ++ x ~ bind_typ T ++ E)) in Hw.
    rewrite_env (y ~ c ++ (F ++ E)).
    inversion Hw; subst; clear Hw.
    + apply wf_env_sub; [exact (IH _ _ _ H2) | exact (wf_typ_strengthen _ _ _ _ _ H3) | simpl_env in *; fsetdec].
    + apply wf_env_typ; [exact (IH _ _ _ H2) | exact (wf_qtyp_strengthen _ _ _ _ _ H3) | simpl_env in *; fsetdec].
    + apply wf_env_qua; [exact (IH _ _ _ H2) | exact (wf_qua_strengthen _ _ _ _ _ H3) | simpl_env in *; fsetdec].
Qed.

Lemma wf_qua_fv : forall E Q, wf_qua E Q -> fv_qq Q [<=] dom E.
Proof.
  induction 1; simpl; try fsetdec.
  apply binds_In in H. fsetdec.
Qed.

Ltac destr_conj := repeat match goal with H : _ /\ _ |- _ => destruct H end.

Lemma wf_typ_fv_aux :
  (forall E T, wf_typ E T -> fv_tt T [<=] dom E /\ fv_qt T [<=] dom E) /\
  (forall E T, wf_qtyp E T -> fv_tqt T [<=] dom E /\ fv_qqt T [<=] dom E).
Proof.
  apply (wf_comb (fun E T _ => fv_tt T [<=] dom E /\ fv_qt T [<=] dom E)
                 (fun E T _ => fv_tqt T [<=] dom E /\ fv_qqt T [<=] dom E)); intros;
    simpl; destr_conj; try (split; fsetdec).
  - apply binds_In in b. split; fsetdec.
  - pick fresh X for (L `union` fv_tqt T2 `union` fv_qqt T2 `union` dom E).
    destruct (H0 X) as [HA HB]; [fsetdec|].
    pose proof (fv_tqt_open_tqt_lower T2 (typ_fvar X) 0).
    pose proof (fv_qqt_open_tqt_lower T2 (typ_fvar X) 0).
    simpl_env in *. split; fsetdec.
  - pick fresh X for (L `union` fv_tqt T2 `union` fv_qqt T2 `union` dom E).
    destruct (H X) as [HA HB]; [fsetdec|].
    pose proof (fv_tqt_open_qqt_lower T2 (qua_fvar X) 0).
    pose proof (fv_qqt_open_qqt_lower T2 (qua_fvar X) 0).
    pose proof (wf_qua_fv _ _ w).
    simpl_env in *. split; fsetdec.
  - pose proof (wf_qua_fv _ _ w). split; fsetdec.
Qed.

Lemma binds_mid_split : forall (A : Type) (F E : list (atom * A)) X b0 Y b,
  binds Y b (F ++ X ~ b0 ++ E) ->
  binds Y b F \/ (Y = X /\ b = b0) \/ binds Y b E.
Proof.
  intros A F E X b0 Y b H.
  apply binds_app_iff in H. destruct H as [H|H]; [left; auto|right].
  simpl_env in H. apply binds_cons_iff in H. destruct H as [[? ?]|H]; auto.
Qed.

Lemma subst_tqt_open_tqt_var : forall X P Y T, type P -> Y <> X ->
  subst_tqt X P (open_tqt T (typ_fvar Y)) = open_tqt (subst_tqt X P T) (typ_fvar Y).
Proof.
  intros. unfold open_tqt. rewrite subst_tqt_open_tqt; auto.
  simpl. destruct (Y == X); [congruence|auto].
Qed.

Lemma subst_tqt_open_qqt_var : forall X P Y T, type P ->
  subst_tqt X P (open_qqt T (qua_fvar Y)) = open_qqt (subst_tqt X P T) (qua_fvar Y).
Proof.
  intros. unfold open_qqt. rewrite subst_tqt_open_qqt; auto.
Qed.

Lemma subst_qqt_open_tqt_var : forall X P Y T,
  subst_qqt X P (open_tqt T (typ_fvar Y)) = open_tqt (subst_qqt X P T) (typ_fvar Y).
Proof.
  intros. unfold open_tqt. rewrite subst_qqt_open_tqt; auto.
Qed.

Lemma subst_qqt_open_qqt_var : forall X P Y T, qual P -> Y <> X ->
  subst_qqt X P (open_qqt T (qua_fvar Y)) = open_qqt (subst_qqt X P T) (qua_fvar Y).
Proof.
  intros. unfold open_qqt. rewrite subst_qqt_open_qqt; auto.
  simpl. destruct (Y == X); [congruence|auto].
Qed.

Lemma wf_qua_subst_t : forall F X Q E P R,
  wf_qua (F ++ X ~ bind_sub Q ++ E) R ->
  wf_qua (map (subst_tb X P) F ++ E) R.
Proof.
  intros F X Q E P R H. remember (F ++ X ~ bind_sub Q ++ E) as E1.
  induction H; subst; eauto using wf_qua.
  apply binds_mid_split in H. destruct H as [H|[[? ?]|H]].
  - apply wf_qua_fvar with (R := R). apply binds_app_l.
    apply (binds_map _ _ (subst_tb X P)) in H. auto.
  - discriminate.
  - apply wf_qua_fvar with (R := R). apply binds_app_r; auto.
Qed.

Lemma wf_qua_subst_q : forall F X Q E P R,
  wf_qua (F ++ X ~ bind_qua Q ++ E) R -> wf_qua E P ->
  wf_qua (map (subst_qb X P) F ++ E) (subst_qq X P R).
Proof.
  intros F X Q E P R H HP. remember (F ++ X ~ bind_qua Q ++ E) as E1.
  induction H; subst; simpl; eauto using wf_qua.
  destruct (X0 == X) as [->|n].
  - apply (wf_qua_weaken nil (map (subst_qb X P) F) E); auto.
  - apply binds_mid_split in H. destruct H as [H|[[? ?]|H]].
    + apply wf_qua_fvar with (R := subst_qq X P R). apply binds_app_l.
      apply (binds_map _ _ (subst_qb X P)) in H. auto.
    + congruence.
    + apply wf_qua_fvar with (R := R). apply binds_app_r; auto.
Qed.

Ltac wfsubst_gen :=
  try (intros; subst; simpl;
       eauto using wf_typ, wf_qtyp, wf_qua_subst_t; fail).

Lemma wf_typ_subst_t_aux :
  (forall E1 T, wf_typ E1 T -> forall F X Q E P, E1 = F ++ X ~ bind_sub Q ++ E ->
     wf_typ E P -> wf_typ (map (subst_tb X P) F ++ E) (subst_tt X P T)) /\
  (forall E1 T, wf_qtyp E1 T -> forall F X Q E P, E1 = F ++ X ~ bind_sub Q ++ E ->
     wf_typ E P -> wf_qtyp (map (subst_tb X P) F ++ E) (subst_tqt X P T)).
Proof.
  apply (wf_comb
    (fun E1 T _ => forall F X Q E P, E1 = F ++ X ~ bind_sub Q ++ E ->
     wf_typ E P -> wf_typ (map (subst_tb X P) F ++ E) (subst_tt X P T))
    (fun E1 T _ => forall F X Q E P, E1 = F ++ X ~ bind_sub Q ++ E ->
     wf_typ E P -> wf_qtyp (map (subst_tb X P) F ++ E) (subst_tqt X P T)));
    wfsubst_gen.
  - intros U E1 Y b F X Q E P HE HP. subst. simpl.
    destruct (Y == X) as [->|n].
    + apply (wf_typ_weaken nil (map (subst_tb X P) F) E); auto.
    + apply binds_mid_split in b. destruct b as [H|[[? ?]|H]].
      * apply wf_typ_var with (U := subst_tt X P U). apply binds_app_l.
        apply (binds_map _ _ (subst_tb X P)) in H. auto.
      * congruence.
      * apply wf_typ_var with (U := U). apply binds_app_r; auto.
  - intros L E1 T1 T2 w1 IH1 w2 IH2 F X Q E P HE HP. subst. simpl.
    apply wf_typ_all with (L := L `union` {{X}}); eauto. intros Y HY.
    assert (Y <> X) by fsetdec.
    specialize (IH2 Y ltac:(fsetdec) (Y ~ bind_sub T1 ++ F) X Q E P).
    rewrite (subst_tqt_open_tqt_var X P Y T2 (wf_typ_type _ _ HP) H) in IH2.
    simpl_env in IH2. apply IH2; auto.
  - intros L E1 T1 T2 w1 w2 IH2 F X Q E P HE HP. subst. simpl.
    apply wf_typ_qall with (L := L `union` {{X}}).
    + eauto using wf_qua_subst_t.
    + intros Y HY.
      specialize (IH2 Y ltac:(fsetdec) (Y ~ bind_qua T1 ++ F) X Q E P).
      rewrite (subst_tqt_open_qqt_var X P Y T2 (wf_typ_type _ _ HP)) in IH2.
      simpl_env in IH2. apply IH2; auto.
Qed.

Ltac wfsubst_gen' :=
  try (intros; subst; simpl;
       eauto using wf_typ, wf_qtyp, wf_qua_subst_q; fail).

Lemma wf_typ_subst_q_aux :
  (forall E1 T, wf_typ E1 T -> forall F X Q E P, E1 = F ++ X ~ bind_qua Q ++ E ->
     wf_qua E P -> wf_typ (map (subst_qb X P) F ++ E) (subst_qt X P T)) /\
  (forall E1 T, wf_qtyp E1 T -> forall F X Q E P, E1 = F ++ X ~ bind_qua Q ++ E ->
     wf_qua E P -> wf_qtyp (map (subst_qb X P) F ++ E) (subst_qqt X P T)).
Proof.
  apply (wf_comb
    (fun E1 T _ => forall F X Q E P, E1 = F ++ X ~ bind_qua Q ++ E ->
     wf_qua E P -> wf_typ (map (subst_qb X P) F ++ E) (subst_qt X P T))
    (fun E1 T _ => forall F X Q E P, E1 = F ++ X ~ bind_qua Q ++ E ->
     wf_qua E P -> wf_qtyp (map (subst_qb X P) F ++ E) (subst_qqt X P T)));
    wfsubst_gen'.
  - intros U E1 Y b F X Q E P HE HP. subst. simpl.
    apply binds_mid_split in b. destruct b as [H|[[? ?]|H]].
    + apply wf_typ_var with (U := subst_qt X P U). apply binds_app_l.
      apply (binds_map _ _ (subst_qb X P)) in H. auto.
    + discriminate.
    + apply wf_typ_var with (U := U). apply binds_app_r; auto.
  - intros L E1 T1 T2 w1 IH1 w2 IH2 F X Q E P HE HP. subst. simpl.
    apply wf_typ_all with (L := L `union` {{X}}); eauto. intros Y HY.
    specialize (IH2 Y ltac:(fsetdec) (Y ~ bind_sub T1 ++ F) X Q E P).
    rewrite subst_qqt_open_tqt_var in IH2.
    simpl_env in IH2. apply IH2; auto.
  - intros L E1 T1 T2 w1 w2 IH2 F X Q E P HE HP. subst. simpl.
    apply wf_typ_qall with (L := L `union` {{X}}).
    + eauto using wf_qua_subst_q.
    + intros Y HY.
      assert (Y <> X) by fsetdec.
      specialize (IH2 Y ltac:(fsetdec) (Y ~ bind_qua T1 ++ F) X Q E P).
      rewrite (subst_qqt_open_qqt_var X P Y T2 (wf_qua_qual _ _ HP) H) in IH2.
      simpl_env in IH2. apply IH2; auto.
Qed.

Lemma wf_typ_subst_t : forall F X Q E P T,
  wf_typ (F ++ X ~ bind_sub Q ++ E) T -> wf_typ E P ->
  wf_typ (map (subst_tb X P) F ++ E) (subst_tt X P T).
Proof. intros. destruct wf_typ_subst_t_aux as [H1 _]. eauto. Qed.
Lemma wf_qtyp_subst_t : forall F X Q E P T,
  wf_qtyp (F ++ X ~ bind_sub Q ++ E) T -> wf_typ E P ->
  wf_qtyp (map (subst_tb X P) F ++ E) (subst_tqt X P T).
Proof. intros. destruct wf_typ_subst_t_aux as [_ H1]. eauto. Qed.
Lemma wf_typ_subst_q : forall F X Q E P T,
  wf_typ (F ++ X ~ bind_qua Q ++ E) T -> wf_qua E P ->
  wf_typ (map (subst_qb X P) F ++ E) (subst_qt X P T).
Proof. intros. destruct wf_typ_subst_q_aux as [H1 _]. eauto. Qed.
Lemma wf_qtyp_subst_q : forall F X Q E P T,
  wf_qtyp (F ++ X ~ bind_qua Q ++ E) T -> wf_qua E P ->
  wf_qtyp (map (subst_qb X P) F ++ E) (subst_qqt X P T).
Proof. intros. destruct wf_typ_subst_q_aux as [_ H1]. eauto. Qed.

Lemma wf_env_subst_t : forall F X Q E P,
  wf_env (F ++ X ~ bind_sub Q ++ E) -> wf_typ E P ->
  wf_env (map (subst_tb X P) F ++ E).
Proof.
  induction F as [|[y c] F IH]; intros X Q E P Hw HP.
  - simpl_env in *. inversion Hw; auto.
  - rewrite_env (y ~ c ++ (F ++ X ~ bind_sub Q ++ E)) in Hw.
    inversion Hw; subst; clear Hw; simpl_env.
    + apply wf_env_sub; [exact (IH _ _ _ _ H2 HP) | | ].
      * exact (wf_typ_subst_t _ _ _ _ _ _ H3 HP).
      * simpl_env in *. fsetdec.
    + apply wf_env_typ; [exact (IH _ _ _ _ H2 HP) | | ].
      * exact (wf_qtyp_subst_t _ _ _ _ _ _ H3 HP).
      * simpl_env in *. fsetdec.
    + apply wf_env_qua; [exact (IH _ _ _ _ H2 HP) | | ].
      * exact (wf_qua_subst_t _ _ _ _ _ _ H3).
      * simpl_env in *. fsetdec.
Qed.

Lemma wf_env_subst_q : forall F X Q E P,
  wf_env (F ++ X ~ bind_qua Q ++ E) -> wf_qua E P ->
  wf_env (map (subst_qb X P) F ++ E).
Proof.
  induction F as [|[y c] F IH]; intros X Q E P Hw HP.
  - simpl_env in *. inversion Hw; auto.
  - rewrite_env (y ~ c ++ (F ++ X ~ bind_qua Q ++ E)) in Hw.
    inversion Hw; subst; clear Hw; simpl_env.
    + apply wf_env_sub; [exact (IH _ _ _ _ H2 HP) | | ].
      * exact (wf_typ_subst_q _ _ _ _ _ _ H3 HP).
      * simpl_env in *. fsetdec.
    + apply wf_env_typ; [exact (IH _ _ _ _ H2 HP) | | ].
      * exact (wf_qtyp_subst_q _ _ _ _ _ _ H3 HP).
      * simpl_env in *. fsetdec.
    + apply wf_env_qua; [exact (IH _ _ _ _ H2 HP) | | ].
      * exact (wf_qua_subst_q _ _ _ _ _ _ H3 HP).
      * simpl_env in *. fsetdec.
Qed.

(** ===== Part 3: qualifier subtyping ===== *)

(** * Helper lemmas on the lattice order *)

Lemma sq_le_refl : forall a : B, a ≤ a.
Proof. intros; apply reflexive. Qed.

Lemma sq_le_trans : forall a b c : B, a ≤ b -> b ≤ c -> a ≤ c.
Proof. intros a b c H1 H2; eapply transitive; eauto. Qed.

Lemma sq_le_top : forall a : B, a ≤ top.
Proof.
  intros a. apply meet_consistent. rewrite meet_top. reflexivity.
Qed.

Lemma sq_bot_le : forall a : B, bot ≤ a.
Proof.
  intros a. apply meet_consistent. rewrite meet_commutative, meet_bot. reflexivity.
Qed.

Lemma sq_le_join_l : forall a b : B, a ≤ a ⊔ b.
Proof.
  intros a b. apply join_consistent.
  rewrite <- join_associative, join_idempotent. reflexivity.
Qed.

Lemma sq_le_join_r : forall a b : B, b ≤ a ⊔ b.
Proof.
  intros a b. rewrite join_commutative. apply sq_le_join_l.
Qed.

Lemma sq_meet_le_l : forall a b : B, a ⊓ b ≤ a.
Proof.
  intros a b. apply meet_consistent.
  rewrite (meet_commutative a b).
  rewrite meet_associative, meet_idempotent.
  reflexivity.
Qed.

Lemma sq_meet_le_r : forall a b : B, a ⊓ b ≤ b.
Proof.
  intros a b. rewrite meet_commutative. apply sq_meet_le_l.
Qed.

Lemma sq_join_le : forall a b c : B, a ≤ c -> b ≤ c -> a ⊔ b ≤ c.
Proof.
  intros a b c H1 H2. apply join_consistent.
  apply join_consistent in H1. apply join_consistent in H2.
  rewrite join_associative. rewrite <- H2. rewrite <- H1. reflexivity.
Qed.

Lemma sq_le_meet : forall a b c : B, c ≤ a -> c ≤ b -> c ≤ a ⊓ b.
Proof.
  intros a b c H1 H2. apply meet_consistent.
  apply meet_consistent in H1. apply meet_consistent in H2.
  rewrite <- meet_associative. rewrite <- H1. rewrite <- H2. reflexivity.
Qed.

(** * Helper lemmas on qualifiers and environments *)

Lemma sq_binds3 : forall (Y : atom) (b : binding) F X c E,
  binds Y b (F ++ X ~ c ++ E) ->
  binds Y b F \/ (Y = X /\ b = c) \/ binds Y b E.
Proof.
  intros Y b F X c E H.
  apply binds_app_iff in H. destruct H as [H | H]; [left; auto | right].
  apply binds_app_iff in H. destruct H as [H | H]; [left | right; auto].
  change (X ~ c) with ((X, c) :: nil) in H.
  apply binds_cons_iff in H. destruct H as [H | H]; [auto | inversion H].
Qed.

Lemma sq_binds_F : forall (Y : atom) (b : binding) F G E,
  binds Y b F -> binds Y b (F ++ G ++ E).
Proof.
  intros. apply binds_app_iff. left; auto.
Qed.

Lemma sq_binds_E : forall (Y : atom) (b : binding) F X c E,
  binds Y b E -> binds Y b (F ++ X ~ c ++ E).
Proof.
  intros. apply binds_app_iff. right. apply binds_app_iff. right; auto.
Qed.

Lemma sq_binds_mid : forall (Y : atom) (b : binding) F X c E,
  Y = X -> b = c -> binds Y b (F ++ X ~ c ++ E).
Proof.
  intros. subst. apply binds_app_iff. right. apply binds_app_iff. left.
  change (X ~ c) with ((X, c) :: nil). apply binds_cons_iff. left; auto.
Qed.

Lemma sq_binds_cons : forall (Y : atom) (b : binding) X c E,
  binds Y b (X ~ c ++ E) -> (Y = X /\ b = c) \/ binds Y b E.
Proof.
  intros Y b X c E H.
  change (X ~ c ++ E) with ((X, c) :: E) in H.
  apply binds_cons_iff in H. auto.
Qed.

Lemma sq_wf_qua_empty : forall E Q, wf_qua E Q -> E = empty ->
  exists b, concretize Q = Some b.
Proof.
  induction 1; intros; subst; simpl.
  - eauto.
  - exfalso. inversion H.
  - destruct (IHwf_qua1 eq_refl) as [b1 H1]. destruct (IHwf_qua2 eq_refl) as [b2 H2].
    rewrite H1, H2. eauto.
  - destruct (IHwf_qua1 eq_refl) as [b1 H1]. destruct (IHwf_qua2 eq_refl) as [b2 H2].
    rewrite H1, H2. eauto.
Qed.

Lemma sq_subst_qq_conc : forall X P Q b,
  concretize Q = Some b -> subst_qq X P Q = Q.
Proof.
  intros X P Q. induction Q as [c | n | a | Q1 IHQ1 Q2 IHQ2 | Q1 IHQ1 Q2 IHQ2]; intros b H; simpl in H; try discriminate.
  - reflexivity.
  - destruct (concretize Q1) eqn:E1; destruct (concretize Q2) eqn:E2; try discriminate.
    simpl. erewrite IHQ1, IHQ2; eauto.
  - destruct (concretize Q1) eqn:E1; destruct (concretize Q2) eqn:E2; try discriminate.
    simpl. erewrite IHQ1, IHQ2; eauto.
Qed.

Lemma sq_subst_qq_fresh : forall X P Q,
  X `notin` fv_qq Q -> subst_qq X P Q = Q.
Proof.
  intros X P Q. induction Q; intros H; simpl in *; auto.
  - destruct (a == X); [subst; exfalso; apply H; fsetdec | reflexivity].
  - rewrite IHQ1, IHQ2; auto.
  - rewrite IHQ1, IHQ2; auto.
Qed.

Lemma sq_wf_env_binds_qua : forall E, wf_env E ->
  forall X R, binds X (bind_qua R) E -> wf_qua E R.
Proof.
  induction 1; intros Y R Hb.
  - inversion Hb.
  - apply sq_binds_cons in Hb. destruct Hb as [[? Hb] | Hb]; [discriminate Hb|].
    apply (wf_qua_weaken nil (X ~ bind_sub T) E). eauto.
  - apply sq_binds_cons in Hb. destruct Hb as [[? Hb] | Hb]; [discriminate Hb|].
    apply (wf_qua_weaken nil (x ~ bind_typ T) E). eauto.
  - apply sq_binds_cons in Hb. destruct Hb as [[Hb1 Hb2] | Hb].
    + inversion Hb2; subst. apply (wf_qua_weaken nil (X ~ bind_qua Q) E). auto.
    + apply (wf_qua_weaken nil (X ~ bind_qua Q) E). eauto.
Qed.

(** * Regularity *)

Lemma subqual_regular : forall E A B,
  subqual E A B -> wf_env E /\ wf_qua E A /\ wf_qua E B.
Proof.
  intros E A B H. induction H;
    try (destruct IHsubqual as [? [? ?]]);
    try (destruct IHsubqual1 as [? [? ?]]);
    try (destruct IHsubqual2 as [? [? ?]]);
    repeat split; auto using wf_qua_base, wf_qua_meet, wf_qua_join.
  - apply wf_qua_fvar with (R := R); auto.
Qed.

Lemma subqual_refl : forall E A, wf_env E -> wf_qua E A -> subqual E A A.
Proof.
  intros E A Hwf H. induction H.
  - apply subqual_lift_elem; auto. apply sq_le_refl.
  - apply subqual_refl_qvar; auto. eapply wf_qua_fvar; eauto.
  - apply subqual_meet_intro.
    + apply subqual_meet_eliml; auto.
    + apply subqual_meet_elimr; auto.
  - apply subqual_join_elim.
    + apply subqual_join_inl; auto.
    + apply subqual_join_inr; auto.
Qed.

(** * Generic transfer of derivations between environments *)

Lemma subqual_transfer : forall E A B, subqual E A B ->
  forall E', (wf_env E -> wf_env E') ->
  (forall Q, wf_qua E Q -> wf_qua E' Q) ->
  (forall X R, binds X (bind_qua R) E -> binds X (bind_qua R) E') ->
  subqual E' A B.
Proof.
  intros E A B H. induction H; intros E' Henv Hq Hb.
  - apply subqual_top; auto.
  - apply subqual_bot; auto.
  - eapply subqual_eval_elim; eauto.
  - eapply subqual_eval_intro; eauto.
  - apply subqual_lift_elem; auto.
  - apply subqual_refl_qvar; auto.
  - eapply subqual_trans_qvar; eauto.
  - apply subqual_join_inl; auto.
  - apply subqual_join_inr; auto.
  - apply subqual_join_elim; auto.
  - apply subqual_meet_eliml; auto.
  - apply subqual_meet_elimr; auto.
  - apply subqual_meet_intro; auto.
Qed.

Lemma subqual_weaken : forall F G E A B,
  subqual (F ++ E) A B -> wf_env (F ++ G ++ E) -> subqual (F ++ G ++ E) A B.
Proof.
  intros F G E A B H Hwf.
  eapply subqual_transfer; [exact H | auto | intros Q HQ; apply wf_qua_weaken; auto | intros X R Hb; apply binds_weaken; auto].
Qed.

(** * Inversion lemmas *)

Lemma sq_join_inv : forall E R1 R2 C,
  subqual E (qua_join R1 R2) C -> subqual E R1 C /\ subqual E R2 C.
Proof.
  intros E R1 R2 C H.
  remember (qua_join R1 R2) as J eqn:EJ in H.
  induction H; try discriminate.
  - subst. inversion H0; subst.
    split; apply subqual_top; auto.
  - subst. destruct (IHsubqual1 eq_refl) as [? ?]. split; eapply subqual_eval_elim; eauto.
  - subst. destruct (IHsubqual2 eq_refl) as [? ?]. split; eapply subqual_eval_intro; eauto.
  - subst. destruct (IHsubqual eq_refl) as [? ?]. split; apply subqual_join_inl; auto.
  - subst. destruct (IHsubqual eq_refl) as [? ?]. split; apply subqual_join_inr; auto.
  - inversion EJ; subst. auto.
  - subst. destruct (IHsubqual1 eq_refl) as [? ?]. destruct (IHsubqual2 eq_refl) as [? ?].
    split; apply subqual_meet_intro; auto.
Qed.

Lemma sq_meet_inv : forall E A R1 R2,
  subqual E A (qua_meet R1 R2) -> subqual E A R1 /\ subqual E A R2.
Proof.
  intros E A R1 R2 H.
  remember (qua_meet R1 R2) as M eqn:EM in H.
  induction H; try discriminate.
  - subst. inversion H0; subst.
    split; apply subqual_bot; auto.
  - subst. destruct (IHsubqual2 eq_refl) as [? ?]. split; eapply subqual_eval_elim; eauto.
  - subst. destruct (IHsubqual1 eq_refl) as [? ?]. split; eapply subqual_eval_intro; eauto.
  - subst. destruct (IHsubqual eq_refl) as [? ?]. split; eapply subqual_trans_qvar; eauto.
  - subst. destruct (IHsubqual1 eq_refl) as [? ?]. destruct (IHsubqual2 eq_refl) as [? ?].
    split; apply subqual_join_elim; auto.
  - subst. destruct (IHsubqual eq_refl) as [? ?]. split; apply subqual_meet_eliml; auto.
  - subst. destruct (IHsubqual eq_refl) as [? ?]. split; apply subqual_meet_elimr; auto.
  - inversion EM; subst. auto.
Qed.

(** * Transitivity *)

Lemma sq_trans_fvar : forall E X A C,
  subqual E A (qua_fvar X) -> subqual E (qua_fvar X) C -> subqual E A C.
Proof.
  intros E X A C H1 H2.
  remember (qua_fvar X) as T eqn:ET in H1.
  induction H1; try discriminate.
  - destruct (subqual_regular _ _ _ H2) as [? [? ?]]. apply subqual_bot; auto.
  - subst. eapply subqual_eval_elim; eauto.
  - subst. eapply subqual_eval_intro with (Q' := Q'); [apply IHsubqual1; auto | eassumption | eassumption].
  - inversion ET; subst. auto.
  - subst. eapply subqual_trans_qvar; eauto.
  - subst. apply subqual_join_elim; auto.
  - subst. apply subqual_meet_eliml; auto.
  - subst. apply subqual_meet_elimr; auto.
Qed.

Lemma sq_trans_join : forall E R1 R2 A C,
  subqual E R1 C -> subqual E R2 C ->
  (forall A, subqual E A R1 -> subqual E A C) ->
  (forall A, subqual E A R2 -> subqual E A C) ->
  subqual E A (qua_join R1 R2) -> subqual E A C.
Proof.
  intros E R1 R2 A C HC1 HC2 F1 F2 H1.
  remember (qua_join R1 R2) as J eqn:EJ in H1.
  induction H1; try discriminate.
  - destruct (subqual_regular _ _ _ HC1) as [? [? ?]]. apply subqual_bot; auto.
  - subst. eapply subqual_eval_elim with (Q' := Q'); [exact H1_ | eassumption | apply IHsubqual2; auto].
  - subst. eapply subqual_eval_intro with (Q' := Q'); [apply IHsubqual1; auto | eassumption | eassumption].
  - subst. eapply subqual_trans_qvar; [eassumption | apply IHsubqual; auto].
  - inversion EJ; subst. auto.
  - inversion EJ; subst. auto.
  - subst. apply subqual_join_elim; [apply IHsubqual1 | apply IHsubqual2]; auto.
  - subst. apply subqual_meet_eliml; auto. 
  - subst. apply subqual_meet_elimr; auto.
Qed.

Lemma sq_trans_meet : forall E R1 R2 A C,
  subqual E A R1 -> subqual E A R2 ->
  (forall C, subqual E R1 C -> subqual E A C) ->
  (forall C, subqual E R2 C -> subqual E A C) ->
  subqual E (qua_meet R1 R2) C -> subqual E A C.
Proof.
  intros E R1 R2 A C HA1 HA2 F1 F2 H2.
  remember (qua_meet R1 R2) as M eqn:EM in H2.
  revert HA1 HA2 F1 F2.
  induction H2; intros HA1 HA2 F1 F2; try discriminate.
  - destruct (subqual_regular _ _ _ HA1) as [? [? ?]]. apply subqual_top; auto.
  - subst. eapply subqual_eval_elim with (Q' := Q'); [apply IHsubqual1; auto | eassumption | eassumption].
  - subst. eapply subqual_eval_intro with (Q' := Q'); [eassumption | eassumption | apply IHsubqual2; auto].
  - subst. apply subqual_join_inl; [apply IHsubqual; auto | auto].
  - subst. apply subqual_join_inr; [auto | apply IHsubqual; auto].
  - inversion EM; subst. apply F1; auto.
  - inversion EM; subst. apply F2; auto.
  - subst. apply subqual_meet_intro; [apply IHsubqual1 | apply IHsubqual2]; auto.
Qed.

Lemma sq_trans_gen : forall B E A C,
  subqual E A B -> subqual E B C -> subqual E A C.
Proof.
  induction B as [c | n | X | R1 IHB1 R2 IHB2 | R1 IHB1 R2 IHB2]; intros E A C H1 H2.
  - eapply subqual_eval_elim; [exact H1 | reflexivity | exact H2].
  - destruct (subqual_regular _ _ _ H1) as [? [? Hw]]. inversion Hw.
  - eapply sq_trans_fvar; eauto.
  - destruct (sq_meet_inv _ _ _ _ H1) as [HA1 HA2].
    eapply sq_trans_meet; [exact HA1 | exact HA2 | intros C0 H | intros C0 H | exact H2].
    + eapply IHB1; [exact HA1 | exact H].
    + eapply IHB2; [exact HA2 | exact H].
  - destruct (sq_join_inv _ _ _ _ H2) as [HC1 HC2].
    eapply sq_trans_join; [exact HC1 | exact HC2 | intros A0 H | intros A0 H | exact H1].
    + eapply IHB1; [exact H | exact HC1].
    + eapply IHB2; [exact H | exact HC2].
Qed.

Lemma subqual_trans : forall E A B C,
  subqual E A B -> subqual E B C -> subqual E A C.
Proof.
  intros. eapply sq_trans_gen; eauto.
Qed.

(** * Narrowing *)

Lemma sq_wf_narrow_q : forall F X Q P E R,
  wf_qua (F ++ X ~ bind_qua Q ++ E) R -> wf_qua (F ++ X ~ bind_qua P ++ E) R.
Proof.
  intros. eapply (wf_qua_narrow F X (bind_qua Q) (bind_qua P)); [reflexivity | auto].
Qed.

Lemma sq_wf_narrow_t : forall F X Q P E R,
  wf_qua (F ++ X ~ bind_sub Q ++ E) R -> wf_qua (F ++ X ~ bind_sub P ++ E) R.
Proof.
  intros. eapply (wf_qua_narrow F X (bind_sub Q) (bind_sub P)); [reflexivity | auto].
Qed.

Lemma subqual_narrow_q : forall F X Q P E A B,
  subqual (F ++ X ~ bind_qua Q ++ E) A B -> subqual E P Q ->
  subqual (F ++ X ~ bind_qua P ++ E) A B.
Proof.
  intros F X Q P E A B H HPQ.
  destruct (subqual_regular _ _ _ HPQ) as [HwE [HwP HwQ]].
  destruct (subqual_regular _ _ _ H) as [Hwf0 _].
  assert (Hwf1 : wf_env (F ++ X ~ bind_qua P ++ E)).
  { eapply wf_env_narrow; eauto. }
  remember (F ++ X ~ bind_qua Q ++ E) as E0 eqn:HE in H.
  induction H; subst.
  - apply subqual_top; auto. eapply sq_wf_narrow_q; eauto.
  - apply subqual_bot; auto. eapply sq_wf_narrow_q; eauto.
  - eapply subqual_eval_elim; eauto.
  - eapply subqual_eval_intro; eauto.
  - apply subqual_lift_elem; auto.
  - apply subqual_refl_qvar; auto. eapply sq_wf_narrow_q; eauto.
  - destruct (sq_binds3 _ _ _ _ _ _ H) as [Hb | [[Hb1 Hb2] | Hb]].
    + eapply subqual_trans_qvar; [apply binds_app_iff; left; exact Hb | apply IHsubqual; auto].
    + inversion Hb2; subst.
      assert (Hw : subqual (F ++ X ~ bind_qua P ++ E) P Q).
      { pose proof (subqual_weaken nil (F ++ X ~ bind_qua P) E _ _ HPQ) as Hx.
        simpl_env in Hx. exact (Hx Hwf1). }
      eapply subqual_trans_qvar.
      * apply sq_binds_mid; reflexivity.
      * eapply subqual_trans; [exact Hw | apply IHsubqual; auto].
    + eapply subqual_trans_qvar; [apply binds_app_iff; right; apply binds_app_iff; right; exact Hb | apply IHsubqual; auto].
  - apply subqual_join_inl; auto. eapply sq_wf_narrow_q; eauto.
  - apply subqual_join_inr; auto. eapply sq_wf_narrow_q; eauto.
  - apply subqual_join_elim; auto.
  - apply subqual_meet_eliml; auto. eapply sq_wf_narrow_q; eauto.
  - apply subqual_meet_elimr; auto. eapply sq_wf_narrow_q; eauto.
  - apply subqual_meet_intro; auto.
Qed.

Lemma subqual_narrow_t : forall F X Q P E A B,
  subqual (F ++ X ~ bind_sub Q ++ E) A B -> wf_typ E P ->
  subqual (F ++ X ~ bind_sub P ++ E) A B.
Proof.
  intros F X Q P E A B H HP.
  refine (subqual_transfer _ _ _ H _ _ _ _).
  - intros Hwf. apply (wf_env_narrow F X (bind_sub Q) (bind_sub P) E); [exact Hwf | exact HP | reflexivity].
  - intros Q0 HQ. exact (sq_wf_narrow_t F X Q P E Q0 HQ).
  - intros Y R Hb. destruct (sq_binds3 _ _ _ _ _ _ Hb) as [Hb' | [[? Hb2] | Hb']].
    + apply binds_app_iff. left; auto.
    + inversion Hb2.
    + apply binds_app_iff. right; apply binds_app_iff. right; auto.
Qed.

Lemma subqual_strengthen : forall F x T E A B,
  subqual (F ++ x ~ bind_typ T ++ E) A B -> subqual (F ++ E) A B.
Proof.
  intros F x T E A B H.
  refine (subqual_transfer _ _ _ H _ _ _ _).
  - intros Hwf. eapply wf_env_strengthen; eauto.
  - intros Q0 HQ. eapply wf_qua_strengthen; eauto.
  - intros Y R Hb. destruct (sq_binds3 _ _ _ _ _ _ Hb) as [Hb' | [[? Hb2] | Hb']].
    + apply binds_app_iff. left; auto.
    + inversion Hb2.
    + apply binds_app_iff. right; auto.
Qed.

(** * Substitution *)

Lemma subqual_subst_q : forall F X Q P E A B,
  subqual (F ++ X ~ bind_qua Q ++ E) A B -> subqual E P Q ->
  subqual (map (subst_qb X P) F ++ E) (subst_qq X P A) (subst_qq X P B).
Proof.
  intros F X Q P E A B H HPQ.
  destruct (subqual_regular _ _ _ HPQ) as [HwE [HwP HwQ]].
  destruct (subqual_regular _ _ _ H) as [Hwf0 _].
  assert (Hwf1 : wf_env (map (subst_qb X P) F ++ E)).
  { eapply wf_env_subst_q; eauto. }
  assert (Huniq : uniq (F ++ X ~ bind_qua Q ++ E)) by (apply wf_env_uniq; auto).
  remember (F ++ X ~ bind_qua Q ++ E) as E0 eqn:HE in H.
  induction H; subst.
  - simpl. apply subqual_top; auto. eapply wf_qua_subst_q; eauto.
  - simpl. apply subqual_bot; auto. eapply wf_qua_subst_q; eauto.
  - eapply subqual_eval_elim.
    + apply IHsubqual1; auto.
    + erewrite sq_subst_qq_conc; eauto.
    + apply IHsubqual2; auto.
  - eapply subqual_eval_intro.
    + apply IHsubqual1; auto.
    + erewrite sq_subst_qq_conc; eauto.
    + apply IHsubqual2; auto.
  - simpl. apply subqual_lift_elem; auto.
  - apply subqual_refl; auto. eapply wf_qua_subst_q; eauto.
  - destruct (sq_binds3 _ _ _ _ _ _ H) as [Hb | [[Hb1 Hb2] | Hb]].
    + assert (HYX : X0 <> X).
      { intro Heq. subst X0. apply binds_In in Hb.
        pose proof (fresh_mid_head _ _ _ _ _ Huniq). fsetdec. }
      simpl. destruct (X0 == X); [contradiction |].
      eapply subqual_trans_qvar.
      * apply binds_app_iff. left. apply (binds_map _ _ (subst_qb X P) _ _ _ Hb).
      * apply IHsubqual; auto.
    + injection Hb2 as HRQ. subst X0. subst R. simpl. destruct (X == X); [| contradiction].
      assert (Hfr : subst_qq X P Q = Q).
      { apply sq_subst_qq_fresh. pose proof (wf_qua_fv _ _ HwQ) as Hfv.
        pose proof (fresh_mid_tail _ _ _ _ _ Huniq). fsetdec. }
      specialize (IHsubqual eq_refl). rewrite Hfr in IHsubqual.
      eapply subqual_trans; [| exact IHsubqual].
      pose proof (subqual_weaken nil (map (subst_qb X P) F) E _ _ HPQ Hwf1) as Hx.
      exact Hx.
    + assert (HYX : X0 <> X).
      { intro Heq. subst X0. apply binds_In in Hb.
        pose proof (fresh_mid_tail _ _ _ _ _ Huniq). fsetdec. }
      simpl. destruct (X0 == X); [contradiction |].
      assert (Hfr : subst_qq X P R = R).
      { apply sq_subst_qq_fresh.
        pose proof (sq_wf_env_binds_qua _ HwE _ _ Hb) as Hw.
        pose proof (wf_qua_fv _ _ Hw) as Hfv.
        pose proof (fresh_mid_tail _ _ _ _ _ Huniq). fsetdec. }
      specialize (IHsubqual eq_refl). rewrite Hfr in IHsubqual.
      eapply subqual_trans_qvar; [| exact IHsubqual].
      apply binds_app_iff. right; auto.
  - simpl. apply subqual_join_inl; auto. eapply wf_qua_subst_q; eauto.
  - simpl. apply subqual_join_inr; auto. eapply wf_qua_subst_q; eauto.
  - simpl. apply subqual_join_elim; auto.
  - simpl. apply subqual_meet_eliml; auto. eapply wf_qua_subst_q; eauto.
  - simpl. apply subqual_meet_elimr; auto. eapply wf_qua_subst_q; eauto.
  - simpl. apply subqual_meet_intro; auto.
Qed.

Lemma subqual_subst_t : forall F X Q P E A B,
  subqual (F ++ X ~ bind_sub Q ++ E) A B -> wf_typ E P ->
  subqual (map (subst_tb X P) F ++ E) A B.
Proof.
  intros F X Q P E A B H HP.
  eapply subqual_transfer; eauto.
  - intros Hwf. eapply wf_env_subst_t; eauto.
  - intros Q0 HQ. eapply wf_qua_subst_t; eauto.
  - intros Y R Hb. destruct (sq_binds3 _ _ _ _ _ _ Hb) as [Hb' | [[? Hb2] | Hb']].
    + apply binds_app_iff. left.
      apply (binds_map _ _ (subst_tb X P) _ _ _ Hb').
    + inversion Hb2.
    + apply binds_app_iff. right; auto.
Qed.

(** * Closed environments *)

Lemma sq_empty_gen : forall E A B, subqual E A B -> E = empty ->
  exists a b, concretize A = Some a /\ concretize B = Some b /\ a ≤ b.
Proof.
  intros E A B H. induction H; intros HE; subst.
  - destruct (sq_wf_qua_empty _ _ H0 eq_refl) as [a Ha].
    exists a, top. simpl. repeat split; auto. apply sq_le_top.
  - destruct (sq_wf_qua_empty _ _ H0 eq_refl) as [a Ha].
    exists bot, a. simpl. repeat split; auto. apply sq_bot_le.
  - destruct (IHsubqual1 eq_refl) as [a [b1 [Ha [Hb1 Hab]]]].
    destruct (IHsubqual2 eq_refl) as [b2 [c [Hb2 [Hc Hbc]]]].
    rewrite H0 in Hb1. inversion Hb1; subst. simpl in Hb2. inversion Hb2; subst.
    exists a, c. repeat split; auto. eapply sq_le_trans; eauto.
  - destruct (IHsubqual1 eq_refl) as [b1 [c [Hb1 [Hc Hbc]]]].
    destruct (IHsubqual2 eq_refl) as [a [b2 [Ha [Hb2 Hab]]]].
    rewrite H0 in Hb1. inversion Hb1; subst. simpl in Hb2. inversion Hb2; subst.
    exists a, c. repeat split; auto. eapply sq_le_trans; eauto.
  - exists b1, b2. simpl. repeat split; auto.
  - destruct (sq_wf_qua_empty _ _ H0 eq_refl) as [a Ha].
    exists a, a. repeat split; auto. apply sq_le_refl.
  - inversion H.
  - destruct (IHsubqual eq_refl) as [a [b1 [Ha [Hb1 Hab]]]].
    destruct (sq_wf_qua_empty _ _ H0 eq_refl) as [b2 Hb2].
    exists a, (b1 ⊔ b2). simpl. rewrite Hb1, Hb2. repeat split; auto.
    eapply sq_le_trans; eauto. apply sq_le_join_l.
  - destruct (IHsubqual eq_refl) as [a [b2 [Ha [Hb2 Hab]]]].
    destruct (sq_wf_qua_empty _ _ H eq_refl) as [b1 Hb1].
    exists a, (b1 ⊔ b2). simpl. rewrite Hb1, Hb2. repeat split; auto.
    eapply sq_le_trans; eauto. apply sq_le_join_r.
  - destruct (IHsubqual1 eq_refl) as [a1 [c1 [Ha1 [Hc1 H1]]]].
    destruct (IHsubqual2 eq_refl) as [a2 [c2 [Ha2 [Hc2 H2]]]].
    rewrite Hc1 in Hc2. inversion Hc2; subst.
    exists (a1 ⊔ a2), c2. simpl. rewrite Ha1, Ha2. repeat split; auto.
    apply sq_join_le; auto.
  - destruct (IHsubqual eq_refl) as [a1 [c [Ha1 [Hc H1]]]].
    destruct (sq_wf_qua_empty _ _ H0 eq_refl) as [a2 Ha2].
    exists (a1 ⊓ a2), c. simpl. rewrite Ha1, Ha2. repeat split; auto.
    eapply sq_le_trans; eauto. apply sq_meet_le_l.
  - destruct (IHsubqual eq_refl) as [a2 [c [Ha2 [Hc H1]]]].
    destruct (sq_wf_qua_empty _ _ H eq_refl) as [a1 Ha1].
    exists (a1 ⊓ a2), c. simpl. rewrite Ha1, Ha2. repeat split; auto.
    eapply sq_le_trans; eauto. apply sq_meet_le_r.
  - destruct (IHsubqual1 eq_refl) as [a [b1 [Ha [Hb1 H1]]]].
    destruct (IHsubqual2 eq_refl) as [a' [b2 [Ha' [Hb2 H2]]]].
    rewrite Ha in Ha'. inversion Ha'; subst.
    exists a', (b1 ⊓ b2). simpl. rewrite Hb1, Hb2. repeat split; auto.
    apply sq_le_meet; auto.
Qed.

Lemma subqual_empty : forall A B,
  subqual empty A B ->
  exists a b, concretize A = Some a /\ concretize B = Some b /\ a ≤ b.
Proof.
  intros. eapply sq_empty_gen; eauto.
Qed.

(** ===== Part 4: subtyping ===== *)

Scheme sub_mut := Induction for sub Sort Prop
  with subqtype_mut := Induction for subqtype Sort Prop.
Combined Scheme sub_comb from sub_mut, subqtype_mut.

(** sizes *)
Fixpoint typ_size (T : typ) : nat :=
  match T with
  | typ_top => 1
  | typ_bvar _ => 1
  | typ_fvar _ => 1
  | typ_arrow T1 T2 => S (qtyp_size T1 + qtyp_size T2)
  | typ_all T1 T2 => S (typ_size T1 + qtyp_size T2)
  | typ_qall Q T => S (qtyp_size T)
  | typ_sum T1 T2 => S (qtyp_size T1 + qtyp_size T2)
  | typ_pair T1 T2 => S (qtyp_size T1 + qtyp_size T2)
  | typ_ref T1 => S (qtyp_size T1)
  end
with qtyp_size (T : qtyp) : nat :=
  match T with
  | qtyp_qtyp Q T => S (typ_size T)
  end.

Lemma typ_size_open_tt_aux :
  (forall T k X, typ_size (open_tt_rec k (typ_fvar X) T) = typ_size T) /\
  (forall T k X, qtyp_size (open_tqt_rec k (typ_fvar X) T) = qtyp_size T).
Proof.
  apply typ_qtyp_mutind; intros; simpl; auto.
  - destruct (k == n); simpl; auto.
Qed.

Lemma typ_size_open_qt_aux :
  (forall T k X, typ_size (open_qt_rec k (qua_fvar X) T) = typ_size T) /\
  (forall T k X, qtyp_size (open_qqt_rec k (qua_fvar X) T) = qtyp_size T).
Proof.
  apply typ_qtyp_mutind; intros; simpl; auto.
Qed.

Lemma qtyp_size_open_tqt : forall T X, qtyp_size (open_tqt T (typ_fvar X)) = qtyp_size T.
Proof. intros. destruct typ_size_open_tt_aux as [_ H]. apply H. Qed.
Lemma qtyp_size_open_qqt : forall T X, qtyp_size (open_qqt T (qua_fvar X)) = qtyp_size T.
Proof. intros. destruct typ_size_open_qt_aux as [_ H]. apply H. Qed.

(** regularity *)
Lemma sub_regular_aux :
  (forall E S T, sub E S T -> wf_env E /\ wf_typ E S /\ wf_typ E T) /\
  (forall E S T, subqtype E S T -> wf_env E /\ wf_qtyp E S /\ wf_qtyp E T).
Proof.
  apply (sub_comb
    (fun E S T _ => wf_env E /\ wf_typ E S /\ wf_typ E T)
    (fun E S T _ => wf_env E /\ wf_qtyp E S /\ wf_qtyp E T)).
  - intros. repeat split; eauto using wf_typ, wf_qtyp.
  - intros. repeat split; eauto using wf_typ, wf_qtyp.
  - intros U E T X b s IH. destr_conj. repeat split; auto. eauto using wf_typ, wf_qtyp.
  - intros E S1 S2 T1 T2 s1 IH1 s2 IH2. destr_conj. repeat split; eauto using wf_typ, wf_qtyp.
  - intros L E S1 S2 T1 T2 s IH c IH2. destr_conj. repeat split; auto.
    + apply wf_typ_all with (L := L); auto. intros X HX.
      destruct (IH2 X HX) as [_ [HA _]].
      exact (wf_qtyp_narrow nil X (bind_sub T1) (bind_sub S1) E _ eq_refl HA).
    + apply wf_typ_all with (L := L); auto. intros X HX.
      destruct (IH2 X HX) as [_ [_ HA]]. exact HA.
  - intros L E S1 S2 T1 T2 s c IH2.
    destruct (subqual_regular _ _ _ s) as [? [? ?]]. repeat split; auto.
    + apply wf_typ_qall with (L := L); auto. intros X HX.
      destruct (IH2 X HX) as [_ [HA _]].
      exact (wf_qtyp_narrow nil X (bind_qua T1) (bind_qua S1) E _ eq_refl HA).
    + apply wf_typ_qall with (L := L); auto. intros X HX.
      destruct (IH2 X HX) as [_ [_ HA]]. exact HA.
  - intros. destr_conj. repeat split; eauto using wf_typ, wf_qtyp.
  - intros. destr_conj. repeat split; eauto using wf_typ, wf_qtyp.
  - intros E Q1 T1 Q2 T2 s s2 IH. destruct (subqual_regular _ _ _ s) as [? [? ?]].
    destr_conj. repeat split; eauto using wf_typ, wf_qtyp.
Qed.

Lemma sub_regular : forall E S T, sub E S T -> wf_env E /\ wf_typ E S /\ wf_typ E T.
Proof. intros. destruct sub_regular_aux as [H1 _]. eauto. Qed.
Lemma subqtype_regular : forall E S T, subqtype E S T -> wf_env E /\ wf_qtyp E S /\ wf_qtyp E T.
Proof. intros. destruct sub_regular_aux as [_ H1]. eauto. Qed.

(** reflexivity *)
Lemma sub_refl_aux :
  (forall E T, wf_typ E T -> wf_env E -> sub E T T) /\
  (forall E T, wf_qtyp E T -> wf_env E -> subqtype E T T).
Proof.
  apply (wf_comb
    (fun E T _ => wf_env E -> sub E T T)
    (fun E T _ => wf_env E -> subqtype E T T)).
  - intros. apply sub_top; auto using wf_typ_top.
  - intros. apply sub_refl_tvar; eauto using wf_typ, wf_qtyp.
  - intros. apply sub_arrow; auto.
  - intros L E T1 T2 w1 IH1 w2 IH2 HE.
    apply sub_all with (L := L `union` dom E); auto. intros X HX.
    apply IH2; [fsetdec|]. apply wf_env_sub; auto; fsetdec.
  - intros L E Q T w1 w2 IH2 HE.
    apply sub_qall with (L := L `union` dom E).
    + apply subqual_refl; auto.
    + intros X HX. apply IH2; [fsetdec|]. apply wf_env_qua; auto; fsetdec.
  - intros. apply sub_sum; auto.
  - intros. apply sub_pair; auto.
  - intros. apply sub_qtyp_qtyp; auto using subqual_refl.
Qed.

Lemma sub_refl : forall E T, wf_env E -> wf_typ E T -> sub E T T.
Proof. intros. destruct sub_refl_aux as [H1 _]. eauto. Qed.
Lemma subqtype_refl : forall E T, wf_env E -> wf_qtyp E T -> subqtype E T T.
Proof. intros. destruct sub_refl_aux as [_ H1]. eauto. Qed.

(** weakening *)
Lemma sub_weaken_aux :
  (forall E1 S T, sub E1 S T -> forall F G E, E1 = F ++ E -> wf_env (F ++ G ++ E) ->
     sub (F ++ G ++ E) S T) /\
  (forall E1 S T, subqtype E1 S T -> forall F G E, E1 = F ++ E -> wf_env (F ++ G ++ E) ->
     subqtype (F ++ G ++ E) S T).
Proof.
  apply (sub_comb
    (fun E1 S T _ => forall F G E, E1 = F ++ E -> wf_env (F ++ G ++ E) ->
     sub (F ++ G ++ E) S T)
    (fun E1 S T _ => forall F G E, E1 = F ++ E -> wf_env (F ++ G ++ E) ->
     subqtype (F ++ G ++ E) S T)).
  - intros E1 S wE wS F G E He HW. subst. apply sub_top; auto using wf_typ_weaken.
  - intros E1 X wE wS F G E He HW. subst. apply sub_refl_tvar; auto using wf_typ_weaken.
  - intros U E1 T X b s IH F G E He HW. subst.
    apply sub_trans_tvar with (U := U); [apply binds_weaken; auto | apply IH; auto].
  - intros E1 S1 S2 T1 T2 s1 IH1 s2 IH2 F G E He HW. subst. apply sub_arrow; eauto.
  - intros L E1 S1 S2 T1 T2 s IH c IH2 F G E He HW. subst.
    destruct (sub_regular _ _ _ s) as [_ [HT1 _]].
    apply sub_all with (L := L `union` dom (F ++ G ++ E)); [apply IH; auto|].
    intros X HX.
    rewrite_env ((X ~ bind_sub T1 ++ F) ++ G ++ E).
    apply (IH2 X ltac:(fsetdec) (X ~ bind_sub T1 ++ F) G E); [simpl_env; auto|].
    simpl_env. apply wf_env_sub; auto using wf_typ_weaken; try fsetdec.
  - intros L E1 S1 S2 T1 T2 s c IH2 F G E He HW. subst.
    destruct (subqual_regular _ _ _ s) as [_ [HT1 _]].
    apply sub_qall with (L := L `union` dom (F ++ G ++ E)); [apply subqual_weaken; auto|].
    intros X HX.
    rewrite_env ((X ~ bind_qua T1 ++ F) ++ G ++ E).
    apply (IH2 X ltac:(fsetdec) (X ~ bind_qua T1 ++ F) G E); [simpl_env; auto|].
    simpl_env. apply wf_env_qua; auto using wf_qua_weaken; try fsetdec.
  - intros E1 S1 S2 T1 T2 s1 IH1 s2 IH2 F G E He HW. subst. apply sub_sum; eauto.
  - intros E1 S1 S2 T1 T2 s1 IH1 s2 IH2 F G E He HW. subst. apply sub_pair; eauto.
  - intros E1 Q1 T1 Q2 T2 s s2 IH F G E He HW. subst.
    apply sub_qtyp_qtyp; [apply subqual_weaken; auto | apply IH; auto].
Qed.

Lemma sub_weaken : forall F G E S T,
  sub (F ++ E) S T -> wf_env (F ++ G ++ E) -> sub (F ++ G ++ E) S T.
Proof. intros. destruct sub_weaken_aux as [H1 _]. eapply H1; eauto. Qed.
Lemma subqtype_weaken : forall F G E S T,
  subqtype (F ++ E) S T -> wf_env (F ++ G ++ E) -> subqtype (F ++ G ++ E) S T.
Proof. intros. destruct sub_weaken_aux as [_ H1]. eapply H1; eauto. Qed.

(** strengthening: dropping a term variable *)
Lemma sub_strengthen_aux :
  (forall E1 S T, sub E1 S T -> forall F x U E, E1 = F ++ x ~ bind_typ U ++ E ->
     sub (F ++ E) S T) /\
  (forall E1 S T, subqtype E1 S T -> forall F x U E, E1 = F ++ x ~ bind_typ U ++ E ->
     subqtype (F ++ E) S T).
Proof.
  apply (sub_comb
    (fun E1 S T _ => forall F x U E, E1 = F ++ x ~ bind_typ U ++ E -> sub (F ++ E) S T)
    (fun E1 S T _ => forall F x U E, E1 = F ++ x ~ bind_typ U ++ E -> subqtype (F ++ E) S T)).
  - intros E1 S wE wS F x U E He. subst.
    apply sub_top; eauto using wf_env_strengthen, wf_typ_strengthen.
  - intros E1 X wE wS F x U E He. subst.
    apply sub_refl_tvar; eauto using wf_env_strengthen, wf_typ_strengthen.
  - intros U0 E1 T X b s IH F x U E He. subst.
    apply binds_mid_split in b. destruct b as [H|[[? ?]|H]].
    + apply sub_trans_tvar with (U := U0); [apply binds_app_l; auto | eapply IH; eauto].
    + discriminate.
    + apply sub_trans_tvar with (U := U0); [apply binds_app_r; auto | eapply IH; eauto].
  - intros E1 S1 S2 T1 T2 s1 IH1 s2 IH2 F x U E He. subst. apply sub_arrow; eauto.
  - intros L E1 S1 S2 T1 T2 s IH c IH2 F x U E He. subst.
    apply sub_all with (L := L); [eapply IH; eauto|].
    intros X HX. rewrite_env ((X ~ bind_sub T1 ++ F) ++ E).
    eapply (IH2 X HX (X ~ bind_sub T1 ++ F)); simpl_env; eauto.
  - intros L E1 S1 S2 T1 T2 s c IH2 F x U E He. subst.
    apply sub_qall with (L := L); [eapply subqual_strengthen; eauto|].
    intros X HX. rewrite_env ((X ~ bind_qua T1 ++ F) ++ E).
    eapply (IH2 X HX (X ~ bind_qua T1 ++ F)); simpl_env; eauto.
  - intros E1 S1 S2 T1 T2 s1 IH1 s2 IH2 F x U E He. subst. apply sub_sum; eauto.
  - intros E1 S1 S2 T1 T2 s1 IH1 s2 IH2 F x U E He. subst. apply sub_pair; eauto.
  - intros E1 Q1 T1 Q2 T2 s s2 IH F x U E He. subst.
    apply sub_qtyp_qtyp; [eapply subqual_strengthen; eauto | eapply IH; eauto].
Qed.

Lemma sub_strengthen : forall F x U E S T,
  sub (F ++ x ~ bind_typ U ++ E) S T -> sub (F ++ E) S T.
Proof. intros. destruct sub_strengthen_aux as [H1 _]. eapply H1; eauto. Qed.
Lemma subqtype_strengthen : forall F x U E S T,
  subqtype (F ++ x ~ bind_typ U ++ E) S T -> subqtype (F ++ E) S T.
Proof. intros. destruct sub_strengthen_aux as [_ H1]. eapply H1; eauto. Qed.

(** narrowing a qualifier bound *)
Lemma sub_narrow_q_aux :
  (forall E1 S T, sub E1 S T -> forall F X Q P E, E1 = F ++ X ~ bind_qua Q ++ E ->
     subqual E P Q -> sub (F ++ X ~ bind_qua P ++ E) S T) /\
  (forall E1 S T, subqtype E1 S T -> forall F X Q P E, E1 = F ++ X ~ bind_qua Q ++ E ->
     subqual E P Q -> subqtype (F ++ X ~ bind_qua P ++ E) S T).
Proof.
  apply (sub_comb
    (fun E1 S T _ => forall F X Q P E, E1 = F ++ X ~ bind_qua Q ++ E ->
       subqual E P Q -> sub (F ++ X ~ bind_qua P ++ E) S T)
    (fun E1 S T _ => forall F X Q P E, E1 = F ++ X ~ bind_qua Q ++ E ->
       subqual E P Q -> subqtype (F ++ X ~ bind_qua P ++ E) S T)).
  - intros E1 S wE wS F X Q P E He HP. subst.
    destruct (subqual_regular _ _ _ HP) as [_ [HP' _]].
    apply sub_top; [exact (wf_env_narrow _ _ (bind_qua Q) (bind_qua P) _ wE HP' eq_refl)|
                    exact (wf_typ_narrow _ _ (bind_qua Q) (bind_qua P) _ _ eq_refl wS)].
  - intros E1 Y wE wS F X Q P E He HP. subst.
    destruct (subqual_regular _ _ _ HP) as [_ [HP' _]].
    apply sub_refl_tvar; [exact (wf_env_narrow _ _ (bind_qua Q) (bind_qua P) _ wE HP' eq_refl)|
                    exact (wf_typ_narrow _ _ (bind_qua Q) (bind_qua P) _ _ eq_refl wS)].
  - intros U E1 T Y b s IH F X Q P E He HP. subst.
    apply binds_mid_split in b. destruct b as [H|[[? ?]|H]].
    + apply sub_trans_tvar with (U := U); [apply binds_app_l; auto | eapply IH; eauto].
    + discriminate.
    + apply sub_trans_tvar with (U := U); [apply binds_app_r; simpl_env; apply binds_cons; auto
                                          | eapply IH; eauto].
  - intros E1 S1 S2 T1 T2 s1 IH1 s2 IH2 F X Q P E He HP. subst. apply sub_arrow; eauto.
  - intros L E1 S1 S2 T1 T2 s IH c IH2 F X Q P E He HP. subst.
    apply sub_all with (L := L); [eapply IH; eauto|].
    intros Y HY. rewrite_env ((Y ~ bind_sub T1 ++ F) ++ X ~ bind_qua P ++ E).
    eapply (IH2 Y HY (Y ~ bind_sub T1 ++ F)); simpl_env; eauto.
  - intros L E1 S1 S2 T1 T2 s c IH2 F X Q P E He HP. subst.
    apply sub_qall with (L := L); [eapply subqual_narrow_q; eauto|].
    intros Y HY. rewrite_env ((Y ~ bind_qua T1 ++ F) ++ X ~ bind_qua P ++ E).
    eapply (IH2 Y HY (Y ~ bind_qua T1 ++ F)); simpl_env; eauto.
  - intros E1 S1 S2 T1 T2 s1 IH1 s2 IH2 F X Q P E He HP. subst. apply sub_sum; eauto.
  - intros E1 S1 S2 T1 T2 s1 IH1 s2 IH2 F X Q P E He HP. subst. apply sub_pair; eauto.
  - intros E1 Q1 T1 Q2 T2 s s2 IH F X Q P E He HP. subst.
    apply sub_qtyp_qtyp; [eapply subqual_narrow_q; eauto | eapply IH; eauto].
Qed.

Lemma sub_narrow_q : forall F X Q P E S T,
  sub (F ++ X ~ bind_qua Q ++ E) S T -> subqual E P Q ->
  sub (F ++ X ~ bind_qua P ++ E) S T.
Proof. intros. destruct sub_narrow_q_aux as [H1 _]. eapply H1; eauto. Qed.
Lemma subqtype_narrow_q : forall F X Q P E S T,
  subqtype (F ++ X ~ bind_qua Q ++ E) S T -> subqual E P Q ->
  subqtype (F ++ X ~ bind_qua P ++ E) S T.
Proof. intros. destruct sub_narrow_q_aux as [_ H1]. eapply H1; eauto. Qed.

(** narrowing a type bound, given transitivity at the bound *)
Definition TR (Q : typ) : Prop :=
  forall E S T, sub E S Q -> sub E Q T -> sub E S T.

Lemma sub_narrow_t_aux : forall Q, TR Q ->
  (forall E1 S T, sub E1 S T -> forall F X P E, E1 = F ++ X ~ bind_sub Q ++ E ->
     sub E P Q -> sub (F ++ X ~ bind_sub P ++ E) S T) /\
  (forall E1 S T, subqtype E1 S T -> forall F X P E, E1 = F ++ X ~ bind_sub Q ++ E ->
     sub E P Q -> subqtype (F ++ X ~ bind_sub P ++ E) S T).
Proof.
  intros Q TRQ.
  apply (sub_comb
    (fun E1 S T _ => forall F X P E, E1 = F ++ X ~ bind_sub Q ++ E ->
       sub E P Q -> sub (F ++ X ~ bind_sub P ++ E) S T)
    (fun E1 S T _ => forall F X P E, E1 = F ++ X ~ bind_sub Q ++ E ->
       sub E P Q -> subqtype (F ++ X ~ bind_sub P ++ E) S T)).
  - intros E1 S wE wS F X P E He HP. subst.
    destruct (sub_regular _ _ _ HP) as [_ [HP' _]].
    apply sub_top; [exact (wf_env_narrow _ _ (bind_sub Q) (bind_sub P) _ wE HP' eq_refl)|
                    exact (wf_typ_narrow _ _ (bind_sub Q) (bind_sub P) _ _ eq_refl wS)].
  - intros E1 Y wE wS F X P E He HP. subst.
    destruct (sub_regular _ _ _ HP) as [_ [HP' _]].
    apply sub_refl_tvar; [exact (wf_env_narrow _ _ (bind_sub Q) (bind_sub P) _ wE HP' eq_refl)|
                    exact (wf_typ_narrow _ _ (bind_sub Q) (bind_sub P) _ _ eq_refl wS)].
  - intros U E1 T Y b s IH F X P E He HP. subst.
    apply binds_mid_split in b. destruct b as [H|[[? ?]|H]].
    + apply sub_trans_tvar with (U := U); [apply binds_app_l; auto | eapply IH; eauto].
    + match goal with Hq : bind_sub _ = bind_sub _ |- _ => injection Hq as Hq; subst end.
      specialize (IH F X P E eq_refl HP).
      destruct (sub_regular _ _ _ IH) as [HW _].
      apply sub_trans_tvar with (U := P); [apply binds_app_r; apply binds_cons_2; auto|].
      eapply TRQ; [|exact IH].
      rewrite_env (nil ++ (F ++ X ~ bind_sub P) ++ E).
      apply sub_weaken; simpl_env; auto.
    + apply sub_trans_tvar with (U := U); [apply binds_app_r; simpl_env; apply binds_cons; auto
                                          | eapply IH; eauto].
  - intros E1 S1 S2 T1 T2 s1 IH1 s2 IH2 F X P E He HP. subst. apply sub_arrow; eauto.
  - intros L E1 S1 S2 T1 T2 s IH c IH2 F X P E He HP. subst.
    apply sub_all with (L := L); [eapply IH; eauto|].
    intros Y HY. rewrite_env ((Y ~ bind_sub T1 ++ F) ++ X ~ bind_sub P ++ E).
    eapply (IH2 Y HY (Y ~ bind_sub T1 ++ F)); simpl_env; eauto.
  - intros L E1 S1 S2 T1 T2 s c IH2 F X P E He HP. subst.
    destruct (sub_regular _ _ _ HP) as [_ [HP' _]].
    apply sub_qall with (L := L); [eapply subqual_narrow_t; eauto|].
    intros Y HY. rewrite_env ((Y ~ bind_qua T1 ++ F) ++ X ~ bind_sub P ++ E).
    eapply (IH2 Y HY (Y ~ bind_qua T1 ++ F)); simpl_env; eauto.
  - intros E1 S1 S2 T1 T2 s1 IH1 s2 IH2 F X P E He HP. subst. apply sub_sum; eauto.
  - intros E1 S1 S2 T1 T2 s1 IH1 s2 IH2 F X P E He HP. subst. apply sub_pair; eauto.
  - intros E1 Q1 T1 Q2 T2 s s2 IH F X P E He HP. subst.
    destruct (sub_regular _ _ _ HP) as [_ [HP' _]].
    apply sub_qtyp_qtyp; [eapply subqual_narrow_t; eauto | eapply IH; eauto].
Qed.

Lemma sub_narrow_t : forall Q, TR Q -> forall F X P E S T,
  sub (F ++ X ~ bind_sub Q ++ E) S T -> sub E P Q ->
  sub (F ++ X ~ bind_sub P ++ E) S T.
Proof. intros. destruct (sub_narrow_t_aux Q H) as [HH _]. eapply HH; eauto. Qed.
Lemma subqtype_narrow_t : forall Q, TR Q -> forall F X P E S T,
  subqtype (F ++ X ~ bind_sub Q ++ E) S T -> sub E P Q ->
  subqtype (F ++ X ~ bind_sub P ++ E) S T.
Proof. intros. destruct (sub_narrow_t_aux Q H) as [_ HH]. eapply HH; eauto. Qed.

Definition TRq (T : qtyp) : Prop :=
  forall E S U, subqtype E S T -> subqtype E T U -> subqtype E S U.

Lemma TRq_of : forall n, (forall Q, typ_size Q < n -> TR Q) ->
  forall T, qtyp_size T <= n -> TRq T.
Proof.
  intros n IH [q t] Hs E S U H1 H2. simpl in Hs.
  inversion H1; subst. inversion H2; subst.
  apply sub_qtyp_qtyp; [eapply subqual_trans; eauto|].
  eapply (IH t ltac:(lia)); eauto.
Qed.

Lemma sub_inv_top : forall E T, sub E typ_top T -> T = typ_top.
Proof. intros. inversion H; subst; reflexivity. Qed.

Lemma sub_inv_arrow : forall E S1 S2 T, sub E (typ_arrow S1 S2) T ->
  T = typ_top \/ exists T1 T2, T = typ_arrow T1 T2 /\ subqtype E T1 S1 /\ subqtype E S2 T2.
Proof. intros. inversion H; subst; [left; reflexivity | right; do 2 eexists; eauto]. Qed.

Lemma sub_inv_all : forall E S1 S2 T, sub E (typ_all S1 S2) T ->
  T = typ_top \/ exists T1 T2 L, T = typ_all T1 T2 /\ sub E T1 S1 /\
    forall X : atom, X `notin` L ->
      subqtype (X ~ bind_sub T1 ++ E) (open_tqt S2 X) (open_tqt T2 X).
Proof. intros. inversion H; subst; [left; reflexivity | right; do 3 eexists; eauto]. Qed.

Lemma sub_inv_qall : forall E S1 S2 T, sub E (typ_qall S1 S2) T ->
  T = typ_top \/ exists T1 T2 L, T = typ_qall T1 T2 /\ subqual E T1 S1 /\
    forall X : atom, X `notin` L ->
      subqtype (X ~ bind_qua T1 ++ E) (open_qqt S2 X) (open_qqt T2 X).
Proof. intros. inversion H; subst; [left; reflexivity | right; do 3 eexists; eauto]. Qed.

Lemma sub_inv_sum : forall E S1 S2 T, sub E (typ_sum S1 S2) T ->
  T = typ_top \/ exists T1 T2, T = typ_sum T1 T2 /\ subqtype E S1 T1 /\ subqtype E S2 T2.
Proof. intros. inversion H; subst; [left; reflexivity | right; do 2 eexists; eauto]. Qed.

Lemma sub_inv_pair : forall E S1 S2 T, sub E (typ_pair S1 S2) T ->
  T = typ_top \/ exists T1 T2, T = typ_pair T1 T2 /\ subqtype E S1 T1 /\ subqtype E S2 T2.
Proof. intros. inversion H; subst; [left; reflexivity | right; do 2 eexists; eauto]. Qed.

Lemma trans_aux : forall n Q, typ_size Q < n -> TR Q.
Proof.
  induction n as [|n IHn]; [intros; lia|].
  intros Q Hn E S T H1. revert T Hn.
  induction H1 as [E S wE wS | E X wE wS | U E T X b s IH
                  | E S1 S2 T1 T2 s1 s2 | L E S1 S2 T1 T2 s IHs c | L E S1 S2 T1 T2 s c
                  | E S1 S2 T1 T2 s1 s2 | E S1 S2 T1 T2 s1 s2]; intros T0 Hn H2.
  - rewrite (sub_inv_top _ _ H2). apply sub_top; auto.
  - exact H2.
  - apply sub_trans_tvar with (U := U); [auto | apply IH; auto].
  - destruct (sub_inv_arrow _ _ _ _ H2) as [->|[U1 [U2 [-> [h1 h2]]]]].
    + apply sub_top; [|]; destruct (sub_regular _ _ _ (sub_arrow _ _ _ _ _ s1 s2)) as [? [? ?]]; auto.
    + simpl in Hn. apply sub_arrow.
      * eapply (TRq_of n IHn T1); [lia| |]; eauto.
      * eapply (TRq_of n IHn T2); [lia| |]; eauto.
  - destruct (sub_inv_all _ _ _ _ H2) as [->|[U1 [U2 [L0 [-> [h1 h2]]]]]].
    + apply sub_top; destruct (sub_regular _ _ _ (sub_all _ _ _ _ _ _ s c)) as [? [? ?]]; auto.
    + simpl in Hn.
      assert (TRT1 : TR T1) by (eapply IHn; lia).
      apply sub_all with (L := L `union` L0).
      * eapply TRT1; eauto.
      * intros X HX.
        assert (HA : subqtype (X ~ bind_sub U1 ++ E) (open_tqt S2 X) (open_tqt T2 X)).
        { rewrite_env (nil ++ X ~ bind_sub U1 ++ E).
          eapply subqtype_narrow_t; [exact TRT1| |auto].
          simpl_env. apply c; fsetdec. }
        eapply (TRq_of n IHn (open_tqt T2 X)); [rewrite qtyp_size_open_tqt; lia| exact HA |].
        apply h2; fsetdec.
  - destruct (sub_inv_qall _ _ _ _ H2) as [->|[U1 [U2 [L0 [-> [h1 h2]]]]]].
    + apply sub_top; destruct (sub_regular _ _ _ (sub_qall _ _ _ _ _ _ s c)) as [? [? ?]]; auto.
    + simpl in Hn.
      apply sub_qall with (L := L `union` L0).
      * eapply subqual_trans; eauto.
      * intros X HX.
        assert (HA : subqtype (X ~ bind_qua U1 ++ E) (open_qqt S2 X) (open_qqt T2 X)).
        { rewrite_env (nil ++ X ~ bind_qua U1 ++ E).
          eapply subqtype_narrow_q; [|eauto].
          simpl_env. apply c; fsetdec. }
        eapply (TRq_of n IHn (open_qqt T2 X)); [rewrite qtyp_size_open_qqt; lia| exact HA |].
        apply h2; fsetdec.
  - destruct (sub_inv_sum _ _ _ _ H2) as [->|[U1 [U2 [-> [h1 h2]]]]].
    + apply sub_top; destruct (sub_regular _ _ _ (sub_sum _ _ _ _ _ s1 s2)) as [? [? ?]]; auto.
    + simpl in Hn. apply sub_sum.
      * eapply (TRq_of n IHn T1); [lia| |]; eauto.
      * eapply (TRq_of n IHn T2); [lia| |]; eauto.
  - destruct (sub_inv_pair _ _ _ _ H2) as [->|[U1 [U2 [-> [h1 h2]]]]].
    + apply sub_top; destruct (sub_regular _ _ _ (sub_pair _ _ _ _ _ s1 s2)) as [? [? ?]]; auto.
    + simpl in Hn. apply sub_pair.
      * eapply (TRq_of n IHn T1); [lia| |]; eauto.
      * eapply (TRq_of n IHn T2); [lia| |]; eauto.
Qed.

Lemma sub_trans : forall E S1 Q T, sub E S1 Q -> sub E Q T -> sub E S1 T.
Proof. intros. eapply (trans_aux (S (typ_size Q)) Q); eauto. Qed.

Lemma subqtype_trans : forall E S1 Q T, subqtype E S1 Q -> subqtype E Q T -> subqtype E S1 T.
Proof.
  intros E S1 [q t] T H1 H2.
  eapply (TRq_of (S (typ_size t)) (fun Q Hq => trans_aux (S (typ_size t)) Q Hq) (qtyp_qtyp q t)); eauto.
Qed.

Lemma sub_narrow_tv : forall F X Q P E S T,
  sub (F ++ X ~ bind_sub Q ++ E) S T -> sub E P Q ->
  sub (F ++ X ~ bind_sub P ++ E) S T.
Proof.
  intros. eapply sub_narrow_t; eauto. exact (fun E0 S0 T0 h1 h2 => sub_trans E0 S0 Q T0 h1 h2).
Qed.
Lemma subqtype_narrow_tv : forall F X Q P E S T,
  subqtype (F ++ X ~ bind_sub Q ++ E) S T -> sub E P Q ->
  subqtype (F ++ X ~ bind_sub P ++ E) S T.
Proof.
  intros. eapply subqtype_narrow_t; eauto. exact (fun E0 S0 T0 h1 h2 => sub_trans E0 S0 Q T0 h1 h2).
Qed.

Lemma wf_binding_weaken : forall G E b, wf_binding E b -> wf_binding (G ++ E) b.
Proof.
  intros. destruct b; simpl in *.
  - apply (wf_typ_weaken nil G E); auto.
  - apply (wf_qtyp_weaken nil G E); auto.
  - apply (wf_qua_weaken nil G E); auto.
Qed.

Lemma wf_env_binds : forall E x b, wf_env E -> binds x b E -> wf_binding E b.
Proof.
  intros E x b H. induction H; intros Hb.
  - inversion Hb.
  - simpl_env in Hb. apply binds_cons_iff in Hb. destruct Hb as [[-> ->]|Hb].
    + apply wf_binding_weaken; simpl; auto.
    + apply wf_binding_weaken. auto.
  - simpl_env in Hb. apply binds_cons_iff in Hb. destruct Hb as [[-> ->]|Hb].
    + apply wf_binding_weaken; simpl; auto.
    + apply wf_binding_weaken. auto.
  - simpl_env in Hb. apply binds_cons_iff in Hb. destruct Hb as [[-> ->]|Hb].
    + apply wf_binding_weaken; simpl; auto.
    + apply wf_binding_weaken. auto.
Qed.

Lemma wf_env_mid : forall F X b E,
  wf_env (F ++ X ~ b ++ E) -> wf_env E /\ wf_binding E b /\ X `notin` dom E.
Proof.
  induction F as [|[y c] F IH]; intros X b E Hw.
  - simpl_env in Hw. inversion Hw; subst; simpl; auto.
  - rewrite_env (y ~ c ++ (F ++ X ~ b ++ E)) in Hw.
    inversion Hw; subst; eapply IH; eauto.
Qed.

Lemma wf_typ_fv : forall E T, wf_typ E T -> fv_tt T [<=] dom E /\ fv_qt T [<=] dom E.
Proof. intros. destruct wf_typ_fv_aux as [H1 _]. eauto. Qed.

Lemma sub_subst_t_aux :
  (forall E1 S1 T, sub E1 S1 T -> forall F X Q E P, E1 = F ++ X ~ bind_sub Q ++ E ->
     sub E P Q -> sub (map (subst_tb X P) F ++ E) (subst_tt X P S1) (subst_tt X P T)) /\
  (forall E1 S1 T, subqtype E1 S1 T -> forall F X Q E P, E1 = F ++ X ~ bind_sub Q ++ E ->
     sub E P Q -> subqtype (map (subst_tb X P) F ++ E) (subst_tqt X P S1) (subst_tqt X P T)).
Proof.
  apply (sub_comb
    (fun E1 S1 T _ => forall F X Q E P, E1 = F ++ X ~ bind_sub Q ++ E ->
       sub E P Q -> sub (map (subst_tb X P) F ++ E) (subst_tt X P S1) (subst_tt X P T))
    (fun E1 S1 T _ => forall F X Q E P, E1 = F ++ X ~ bind_sub Q ++ E ->
       sub E P Q -> subqtype (map (subst_tb X P) F ++ E) (subst_tqt X P S1) (subst_tqt X P T))).
  - intros E1 S1 wE wS F X Q E P He HP. subst.
    destruct (sub_regular _ _ _ HP) as [_ [HPw _]].
    simpl. apply sub_top; [eapply wf_env_subst_t; eauto | eapply wf_typ_subst_t; eauto].
  - intros E1 Y wE wS F X Q E P He HP. subst.
    destruct (sub_regular _ _ _ HP) as [_ [HPw _]].
    assert (Hw := wf_env_subst_t _ _ _ _ _ wE HPw).
    assert (Hy := wf_typ_subst_t _ _ _ _ _ _ wS HPw). simpl in Hy |- *.
    destruct (Y == X).
    + apply sub_refl; auto.
    + apply sub_refl_tvar; auto.
  - intros U E1 T Y b s IH F X Q E P He HP. subst.
    destruct (sub_regular _ _ _ s) as [wE _].
    destruct (sub_regular _ _ _ HP) as [_ [HPw _]].
    assert (Hw := wf_env_subst_t _ _ _ _ _ wE HPw).
    simpl. destruct (Y == X) as [->|n].
    + pose proof (binds_mid_eq _ _ _ _ _ _ b (wf_env_uniq _ wE)) as Heq.
      injection Heq as <-.
      destruct (wf_env_mid _ _ _ _ wE) as [_ [HQ HX]]. simpl in HQ.
      destruct (wf_typ_fv _ _ HQ) as [Hf _].
      specialize (IH F X U E P eq_refl HP).
      rewrite (subst_tt_fresh X U P) in IH by fsetdec.
      eapply sub_trans; [|exact IH].
      rewrite_env (nil ++ map (subst_tb X P) F ++ E).
      apply sub_weaken; simpl_env; auto.
    + apply binds_mid_split in b. destruct b as [H|[[? ?]|H]].
      * apply sub_trans_tvar with (U := subst_tt X P U); [apply binds_app_l|].
        { apply (binds_map _ _ (subst_tb X P)) in H. auto. }
        { eapply IH; eauto. }
      * congruence.
      * destruct (wf_env_mid _ _ _ _ wE) as [wE' [_ HX]].
        pose proof (wf_env_binds _ _ _ wE' H) as HU. simpl in HU.
        destruct (wf_typ_fv _ _ HU) as [Hf _].
        specialize (IH F X Q E P eq_refl HP).
        rewrite (subst_tt_fresh X U P) in IH by fsetdec.
        apply sub_trans_tvar with (U := U); [apply binds_app_r; auto | exact IH].
  - intros E1 S1 S2 T1 T2 s1 IH1 s2 IH2 F X Q E P He HP. subst. simpl. apply sub_arrow; eauto.
  - intros L E1 S1 S2 T1 T2 s IH c IH2 F X Q E P He HP. subst.
    destruct (sub_regular _ _ _ HP) as [_ [HPw _]].
    simpl. apply sub_all with (L := L `union` {{X}}); [eapply IH; eauto|].
    intros Y HY. assert (Y <> X) by fsetdec.
    specialize (IH2 Y ltac:(fsetdec) (Y ~ bind_sub T1 ++ F) X Q E P).
    rewrite (subst_tqt_open_tqt_var X P Y S2 (wf_typ_type _ _ HPw) H) in IH2.
    rewrite (subst_tqt_open_tqt_var X P Y T2 (wf_typ_type _ _ HPw) H) in IH2.
    simpl_env in IH2. apply IH2; auto.
  - intros L E1 S1 S2 T1 T2 s c IH2 F X Q E P He HP. subst.
    destruct (sub_regular _ _ _ HP) as [_ [HPw _]].
    simpl. apply sub_qall with (L := L `union` {{X}}); [eapply subqual_subst_t; eauto|].
    intros Y HY.
    specialize (IH2 Y ltac:(fsetdec) (Y ~ bind_qua T1 ++ F) X Q E P).
    rewrite (subst_tqt_open_qqt_var X P Y S2 (wf_typ_type _ _ HPw)) in IH2.
    rewrite (subst_tqt_open_qqt_var X P Y T2 (wf_typ_type _ _ HPw)) in IH2.
    simpl_env in IH2. apply IH2; auto.
  - intros E1 S1 S2 T1 T2 s1 IH1 s2 IH2 F X Q E P He HP. subst. simpl. apply sub_sum; eauto.
  - intros E1 S1 S2 T1 T2 s1 IH1 s2 IH2 F X Q E P He HP. subst. simpl. apply sub_pair; eauto.
  - intros E1 Q1 T1 Q2 T2 s s2 IH F X Q E P He HP. subst.
    destruct (sub_regular _ _ _ HP) as [_ [HPw _]].
    simpl. apply sub_qtyp_qtyp; [eapply subqual_subst_t; eauto | eapply IH; eauto].
Qed.

Lemma sub_subst_t : forall F X Q E P S1 T,
  sub (F ++ X ~ bind_sub Q ++ E) S1 T -> sub E P Q ->
  sub (map (subst_tb X P) F ++ E) (subst_tt X P S1) (subst_tt X P T).
Proof. intros. destruct sub_subst_t_aux as [HH _]. eapply HH; eauto. Qed.
Lemma subqtype_subst_t : forall F X Q E P S1 T,
  subqtype (F ++ X ~ bind_sub Q ++ E) S1 T -> sub E P Q ->
  subqtype (map (subst_tb X P) F ++ E) (subst_tqt X P S1) (subst_tqt X P T).
Proof. intros. destruct sub_subst_t_aux as [_ HH]. eapply HH; eauto. Qed.

Lemma sub_subst_q_aux :
  (forall E1 S1 T, sub E1 S1 T -> forall F X Q E P, E1 = F ++ X ~ bind_qua Q ++ E ->
     subqual E P Q -> sub (map (subst_qb X P) F ++ E) (subst_qt X P S1) (subst_qt X P T)) /\
  (forall E1 S1 T, subqtype E1 S1 T -> forall F X Q E P, E1 = F ++ X ~ bind_qua Q ++ E ->
     subqual E P Q -> subqtype (map (subst_qb X P) F ++ E) (subst_qqt X P S1) (subst_qqt X P T)).
Proof.
  apply (sub_comb
    (fun E1 S1 T _ => forall F X Q E P, E1 = F ++ X ~ bind_qua Q ++ E ->
       subqual E P Q -> sub (map (subst_qb X P) F ++ E) (subst_qt X P S1) (subst_qt X P T))
    (fun E1 S1 T _ => forall F X Q E P, E1 = F ++ X ~ bind_qua Q ++ E ->
       subqual E P Q -> subqtype (map (subst_qb X P) F ++ E) (subst_qqt X P S1) (subst_qqt X P T))).
  - intros E1 S1 wE wS F X Q E P He HP. subst.
    destruct (subqual_regular _ _ _ HP) as [_ [HPw _]].
    simpl. apply sub_top; [eapply wf_env_subst_q; eauto | eapply wf_typ_subst_q; eauto].
  - intros E1 Y wE wS F X Q E P He HP. subst.
    destruct (subqual_regular _ _ _ HP) as [_ [HPw _]].
    assert (Hw := wf_env_subst_q _ _ _ _ _ wE HPw).
    assert (Hy := wf_typ_subst_q _ _ _ _ _ _ wS HPw). simpl in Hy |- *.
    apply sub_refl_tvar; auto.
  - intros U E1 T Y b s IH F X Q E P He HP. subst.
    destruct (sub_regular _ _ _ s) as [wE _].
    destruct (subqual_regular _ _ _ HP) as [_ [HPw _]].
    simpl. apply binds_mid_split in b. destruct b as [H|[[? ?]|H]].
    + apply sub_trans_tvar with (U := subst_qt X P U); [apply binds_app_l|].
      { apply (binds_map _ _ (subst_qb X P)) in H. auto. }
      { eapply IH; eauto. }
    + discriminate.
    + destruct (wf_env_mid _ _ _ _ wE) as [wE' [_ HX]].
      pose proof (wf_env_binds _ _ _ wE' H) as HU. simpl in HU.
      destruct (wf_typ_fv _ _ HU) as [_ Hf].
      specialize (IH F X Q E P eq_refl HP).
      rewrite (subst_qt_fresh X U P) in IH by fsetdec.
      apply sub_trans_tvar with (U := U); [apply binds_app_r; auto | exact IH].
  - intros E1 S1 S2 T1 T2 s1 IH1 s2 IH2 F X Q E P He HP. subst. simpl. apply sub_arrow; eauto.
  - intros L E1 S1 S2 T1 T2 s IH c IH2 F X Q E P He HP. subst.
    simpl. apply sub_all with (L := L); [eapply IH; eauto|].
    intros Y HY.
    specialize (IH2 Y HY (Y ~ bind_sub T1 ++ F) X Q E P).
    rewrite subst_qqt_open_tqt_var in IH2.
    rewrite subst_qqt_open_tqt_var in IH2.
    simpl_env in IH2. apply IH2; auto.
  - intros L E1 S1 S2 T1 T2 s c IH2 F X Q E P He HP. subst.
    destruct (subqual_regular _ _ _ HP) as [_ [HPw _]].
    simpl. apply sub_qall with (L := L `union` {{X}}); [eapply subqual_subst_q; eauto|].
    intros Y HY. assert (Y <> X) by fsetdec.
    specialize (IH2 Y ltac:(fsetdec) (Y ~ bind_qua T1 ++ F) X Q E P).
    rewrite (subst_qqt_open_qqt_var X P Y S2 (wf_qua_qual _ _ HPw) H) in IH2.
    rewrite (subst_qqt_open_qqt_var X P Y T2 (wf_qua_qual _ _ HPw) H) in IH2.
    simpl_env in IH2. apply IH2; auto.
  - intros E1 S1 S2 T1 T2 s1 IH1 s2 IH2 F X Q E P He HP. subst. simpl. apply sub_sum; eauto.
  - intros E1 S1 S2 T1 T2 s1 IH1 s2 IH2 F X Q E P He HP. subst. simpl. apply sub_pair; eauto.
  - intros E1 Q1 T1 Q2 T2 s s2 IH F X Q E P He HP. subst.
    simpl. apply sub_qtyp_qtyp; [eapply subqual_subst_q; eauto | eapply IH; eauto].
Qed.

Lemma sub_subst_q : forall F X Q E P S1 T,
  sub (F ++ X ~ bind_qua Q ++ E) S1 T -> subqual E P Q ->
  sub (map (subst_qb X P) F ++ E) (subst_qt X P S1) (subst_qt X P T).
Proof. intros. destruct sub_subst_q_aux as [HH _]. eapply HH; eauto. Qed.
Lemma subqtype_subst_q : forall F X Q E P S1 T,
  subqtype (F ++ X ~ bind_qua Q ++ E) S1 T -> subqual E P Q ->
  subqtype (map (subst_qb X P) F ++ E) (subst_qqt X P S1) (subst_qqt X P T).
Proof. intros. destruct sub_subst_q_aux as [_ HH]. eapply HH; eauto. Qed.

(** ===== Part 5: typing, preservation, progress ===== *)

Lemma wf_env_tail : forall x b E, wf_env (x ~ b ++ E) -> wf_env E.
Proof. intros. destruct (wf_env_mid nil x b E H) as [? _]. auto. Qed.

Lemma wf_qtyp_fv : forall E T, wf_qtyp E T -> fv_tqt T [<=] dom E /\ fv_qqt T [<=] dom E.
Proof. intros. destruct wf_typ_fv_aux as [_ H1]. eauto. Qed.

Lemma typing_wf_env : forall E e T, typing E e T -> wf_env E.
Proof.
  induction 1; eauto.
  all: try (match goal with L0 : atoms |- _ => pick fresh x for L0; eapply wf_env_tail;
       match goal with IH : forall x0, x0 `notin` L0 -> wf_env (_ ~ _ ++ _) |- _ => apply IH; auto end end; fail).
Qed.

Lemma typing_weaken : forall E1 e T, typing E1 e T ->
  forall F G E, E1 = F ++ E -> wf_env (F ++ G ++ E) -> typing (F ++ G ++ E) e T.
Proof.
  induction 1; intros F0 G E0 He HW; subst.
  - apply typing_var; [auto | apply binds_weaken; auto].
  - apply typing_abs with (L := L `union` dom (F0 ++ G ++ E0)); [apply wf_qua_weaken; auto|].
    intros x Hx.
    destruct (wf_env_mid nil x (bind_typ V) (F0 ++ E0)
      (typing_wf_env _ _ _ (H0 x ltac:(fsetdec)))) as [_ [HV _]]. simpl in HV.
    rewrite_env ((x ~ bind_typ V ++ F0) ++ G ++ E0).
    apply (H1 x ltac:(fsetdec) (x ~ bind_typ V ++ F0) G E0); [simpl_env; auto|].
    simpl_env. apply wf_env_typ; [auto | apply wf_qtyp_weaken; auto | fsetdec].
  - eapply typing_app; eauto.
  - apply typing_tabs with (L := L `union` dom (F0 ++ G ++ E0)); [apply wf_qua_weaken; auto|].
    intros x Hx.
    destruct (wf_env_mid nil x (bind_sub V) (F0 ++ E0)
      (typing_wf_env _ _ _ (H0 x ltac:(fsetdec)))) as [_ [HV _]]. simpl in HV.
    rewrite_env ((x ~ bind_sub V ++ F0) ++ G ++ E0).
    apply (H1 x ltac:(fsetdec) (x ~ bind_sub V ++ F0) G E0); [simpl_env; auto|].
    simpl_env. apply wf_env_sub; [auto | apply wf_typ_weaken; auto | fsetdec].
  - eapply typing_tapp; [eauto | apply sub_weaken; auto].
  - apply typing_qabs with (L := L `union` dom (F0 ++ G ++ E0)); [apply wf_qua_weaken; auto|].
    intros x Hx.
    destruct (wf_env_mid nil x (bind_qua Q) (F0 ++ E0)
      (typing_wf_env _ _ _ (H0 x ltac:(fsetdec)))) as [_ [HV _]]. simpl in HV.
    rewrite_env ((x ~ bind_qua Q ++ F0) ++ G ++ E0).
    apply (H1 x ltac:(fsetdec) (x ~ bind_qua Q ++ F0) G E0); [simpl_env; auto|].
    simpl_env. apply wf_env_qua; [auto | apply wf_qua_weaken; auto | fsetdec].
  - eapply typing_qapp; [eauto | apply subqual_weaken; auto].
  - eapply typing_sub; [eauto | apply subqtype_weaken; auto].
  - apply typing_let with (L := L `union` dom (F0 ++ G ++ E0)) (T1 := T1); [eauto|].
    intros x Hx.
    destruct (wf_env_mid nil x (bind_typ T1) (F0 ++ E0)
      (typing_wf_env _ _ _ (H0 x ltac:(fsetdec)))) as [_ [HV _]]. simpl in HV.
    rewrite_env ((x ~ bind_typ T1 ++ F0) ++ G ++ E0).
    apply (H1 x ltac:(fsetdec) (x ~ bind_typ T1 ++ F0) G E0); [simpl_env; auto|].
    simpl_env. apply wf_env_typ; [auto | apply wf_qtyp_weaken; auto | fsetdec].
  - apply typing_inl; [apply wf_qua_weaken; auto | eauto | apply wf_qtyp_weaken; auto].
  - apply typing_inr; [apply wf_qua_weaken; auto | eauto | apply wf_qtyp_weaken; auto].
  - apply typing_case with (L := L `union` dom (F0 ++ G ++ E0)) (Q := Q) (T1 := T1) (T2 := T2); [eauto| |].
    + intros x Hx.
      destruct (wf_env_mid nil x (bind_typ T1) (F0 ++ E0)
        (typing_wf_env _ _ _ (H0 x ltac:(fsetdec)))) as [_ [HV _]]. simpl in HV.
      rewrite_env ((x ~ bind_typ T1 ++ F0) ++ G ++ E0).
      apply (H1 x ltac:(fsetdec) (x ~ bind_typ T1 ++ F0) G E0); [simpl_env; auto|].
      simpl_env. apply wf_env_typ; [auto | apply wf_qtyp_weaken; auto | fsetdec].
    + intros x Hx.
      destruct (wf_env_mid nil x (bind_typ T2) (F0 ++ E0)
        (typing_wf_env _ _ _ (H2 x ltac:(fsetdec)))) as [_ [HV _]]. simpl in HV.
      rewrite_env ((x ~ bind_typ T2 ++ F0) ++ G ++ E0).
      apply (H3 x ltac:(fsetdec) (x ~ bind_typ T2 ++ F0) G E0); [simpl_env; auto|].
      simpl_env. apply wf_env_typ; [auto | apply wf_qtyp_weaken; auto | fsetdec].
  - apply typing_pair; [apply wf_qua_weaken; auto | eauto | eauto].
  - eapply typing_first; eauto.
  - eapply typing_second; eauto.
  - eapply typing_upqual; [eauto | apply subqual_weaken; auto].
  - eapply typing_check; [eauto | apply subqual_weaken; auto].
Qed.

Lemma typing_expr : forall E e T, typing E e T -> expr e.
Proof.
  induction 1.
  - constructor.
  - pick fresh x for L.
    destruct (wf_env_mid nil x (bind_typ V) E (typing_wf_env _ _ _ (H0 x ltac:(fsetdec)))) as [_ [HV _]].
    simpl in HV.
    apply expr_abs with (L := L); eauto using wf_qua_qual, wf_qtyp_qtype.
  - constructor; auto.
  - pick fresh x for L.
    destruct (wf_env_mid nil x (bind_sub V) E (typing_wf_env _ _ _ (H0 x ltac:(fsetdec)))) as [_ [HV _]].
    simpl in HV.
    apply expr_tabs with (L := L); eauto using wf_qua_qual, wf_typ_type.
  - destruct (sub_regular _ _ _ H0) as [_ [HT _]]. constructor; eauto using wf_typ_type.
  - pick fresh x for L.
    destruct (wf_env_mid nil x (bind_qua Q) E (typing_wf_env _ _ _ (H0 x ltac:(fsetdec)))) as [_ [HV _]].
    simpl in HV.
    apply expr_qabs with (L := L); eauto using wf_qua_qual.
  - destruct (subqual_regular _ _ _ H0) as [_ [HT _]]. constructor; eauto using wf_qua_qual.
  - auto.
  - apply expr_let with (L := L); auto.
  - constructor; eauto using wf_qua_qual.
  - constructor; eauto using wf_qua_qual.
  - apply expr_case with (L := L); auto.
  - constructor; eauto using wf_qua_qual.
  - constructor; auto.
  - constructor; auto.
  - destruct (subqual_regular _ _ _ H0) as [_ [_ HT]]. constructor; eauto using wf_qua_qual.
  - destruct (subqual_regular _ _ _ H0) as [_ [_ HT]]. constructor; eauto using wf_qua_qual.
Qed.

Lemma value_expr : forall e, value e -> expr e.
Proof. induction 1; auto; constructor; auto. Qed.

(** commutation lemmas specialised to variables *)
Lemma subst_ee_open_ee_var : forall x u y e, expr u -> y <> x ->
  subst_ee x u (open_ee e (exp_fvar y)) = open_ee (subst_ee x u e) (exp_fvar y).
Proof.
  intros. unfold open_ee. rewrite subst_ee_open_ee by auto. simpl.
  destruct (y == x); [congruence|auto].
Qed.
Lemma subst_ee_open_te_var : forall x u X e, expr u ->
  subst_ee x u (open_te e (typ_fvar X)) = open_te (subst_ee x u e) (typ_fvar X).
Proof. intros. unfold open_te. rewrite subst_ee_open_te by auto. reflexivity. Qed.
Lemma subst_ee_open_qe_var : forall x u X e, expr u ->
  subst_ee x u (open_qe e (qua_fvar X)) = open_qe (subst_ee x u e) (qua_fvar X).
Proof. intros. unfold open_qe. rewrite subst_ee_open_qe by auto. reflexivity. Qed.

Lemma subst_te_open_ee_var : forall X P y e,
  subst_te X P (open_ee e (exp_fvar y)) = open_ee (subst_te X P e) (exp_fvar y).
Proof. intros. unfold open_ee. rewrite subst_te_open_ee. simpl. reflexivity. Qed.
Lemma subst_te_open_te_var : forall X P Y e, type P -> Y <> X ->
  subst_te X P (open_te e (typ_fvar Y)) = open_te (subst_te X P e) (typ_fvar Y).
Proof.
  intros. unfold open_te. rewrite subst_te_open_te by auto. simpl.
  destruct (Y == X); [congruence|auto].
Qed.
Lemma subst_te_open_qe_var : forall X P Y e, type P ->
  subst_te X P (open_qe e (qua_fvar Y)) = open_qe (subst_te X P e) (qua_fvar Y).
Proof. intros. unfold open_qe. rewrite subst_te_open_qe by auto. reflexivity. Qed.

Lemma subst_qe_open_ee_var : forall X P y e,
  subst_qe X P (open_ee e (exp_fvar y)) = open_ee (subst_qe X P e) (exp_fvar y).
Proof. intros. unfold open_ee. rewrite subst_qe_open_ee. simpl. reflexivity. Qed.
Lemma subst_qe_open_te_var : forall X P Y e,
  subst_qe X P (open_te e (typ_fvar Y)) = open_te (subst_qe X P e) (typ_fvar Y).
Proof. intros. unfold open_te. rewrite subst_qe_open_te. simpl. reflexivity. Qed.
Lemma subst_qe_open_qe_var : forall X P Y e, qual P -> Y <> X ->
  subst_qe X P (open_qe e (qua_fvar Y)) = open_qe (subst_qe X P e) (qua_fvar Y).
Proof.
  intros. unfold open_qe. rewrite subst_qe_open_qe by auto. simpl.
  destruct (Y == X); [congruence|auto].
Qed.

(** term substitution *)
Lemma typing_subst_ee_aux : forall E1 e T, typing E1 e T ->
  forall F x U E u, E1 = F ++ x ~ bind_typ U ++ E -> typing E u U -> expr u ->
  typing (F ++ E) (subst_ee x u e) T.
Proof.
  induction 1; intros F0 x0 U0 E0 u He Hu Hex; subst; simpl.
  - destruct (x == x0) as [->|n].
    + pose proof (binds_mid_eq _ _ _ _ _ _ H0 (wf_env_uniq _ H)) as Heq.
      injection Heq as <-.
      rewrite_env (nil ++ F0 ++ E0). apply typing_weaken with (E1 := nil ++ E0); auto.
      simpl_env. eauto using wf_env_strengthen.
    + apply typing_var; [eapply wf_env_strengthen; eauto|].
      apply binds_mid_split in H0. destruct H0 as [H0|[[? ?]|H0]];
        [apply binds_app_l | congruence | apply binds_app_r]; auto.
  - apply typing_abs with (L := L `union` {{x0}}); [eapply wf_qua_strengthen; eauto|].
    intros y Hy. rewrite <- (subst_ee_open_ee_var x0 u y e1 Hex ltac:(fsetdec)).
    specialize (H1 y ltac:(fsetdec) (y ~ bind_typ V ++ F0) x0 U0 E0 u eq_refl Hu Hex).
    simpl_env in H1. exact H1.
  - eapply typing_app; eauto.
  - apply typing_tabs with (L := L `union` {{x0}}); [eapply wf_qua_strengthen; eauto|].
    intros y Hy. rewrite <- (subst_ee_open_te_var x0 u y e1 Hex).
    specialize (H1 y ltac:(fsetdec) (y ~ bind_sub V ++ F0) x0 U0 E0 u eq_refl Hu Hex).
    simpl_env in H1. exact H1.
  - eapply typing_tapp; [eauto | eapply sub_strengthen; eauto].
  - apply typing_qabs with (L := L `union` {{x0}}); [eapply wf_qua_strengthen; eauto|].
    intros y Hy. rewrite <- (subst_ee_open_qe_var x0 u y e1 Hex).
    specialize (H1 y ltac:(fsetdec) (y ~ bind_qua Q ++ F0) x0 U0 E0 u eq_refl Hu Hex).
    simpl_env in H1. exact H1.
  - eapply typing_qapp; [eauto | eapply subqual_strengthen; eauto].
  - eapply typing_sub; [eauto | eapply subqtype_strengthen; eauto].
  - apply typing_let with (L := L `union` {{x0}}) (T1 := T1); [eauto|].
    intros y Hy. rewrite <- (subst_ee_open_ee_var x0 u y e2 Hex ltac:(fsetdec)).
    specialize (H1 y ltac:(fsetdec) (y ~ bind_typ T1 ++ F0) x0 U0 E0 u eq_refl Hu Hex).
    simpl_env in H1. exact H1.
  - apply typing_inl; [eapply wf_qua_strengthen; eauto | eauto | eapply wf_qtyp_strengthen; eauto].
  - apply typing_inr; [eapply wf_qua_strengthen; eauto | eauto | eapply wf_qtyp_strengthen; eauto].
  - apply typing_case with (L := L `union` {{x0}}) (Q := Q) (T1 := T1) (T2 := T2); [eauto| |].
    + intros y Hy. rewrite <- (subst_ee_open_ee_var x0 u y e2 Hex ltac:(fsetdec)).
      specialize (H1 y ltac:(fsetdec) (y ~ bind_typ T1 ++ F0) x0 U0 E0 u eq_refl Hu Hex).
      simpl_env in H1. exact H1.
    + intros y Hy. rewrite <- (subst_ee_open_ee_var x0 u y e3 Hex ltac:(fsetdec)).
      specialize (H3 y ltac:(fsetdec) (y ~ bind_typ T2 ++ F0) x0 U0 E0 u eq_refl Hu Hex).
      simpl_env in H3. exact H3.
  - apply typing_pair; [eapply wf_qua_strengthen; eauto | eauto | eauto].
  - eapply typing_first; eauto.
  - eapply typing_second; eauto.
  - eapply typing_upqual; [eauto | eapply subqual_strengthen; eauto].
  - eapply typing_check; [eauto | eapply subqual_strengthen; eauto].
Qed.

Lemma typing_subst_ee : forall F x U E e u T,
  typing (F ++ x ~ bind_typ U ++ E) e T -> typing E u U -> expr u ->
  typing (F ++ E) (subst_ee x u e) T.
Proof. intros. eapply typing_subst_ee_aux; eauto. Qed.

Lemma typing_open_ee : forall L E U e u T,
  (forall x : atom, x `notin` L -> typing (x ~ bind_typ U ++ E) (open_ee e x) T) ->
  typing E u U -> expr u -> typing E (open_ee e u) T.
Proof.
  intros L E U e u T H Hu Hex.
  pick fresh y for (L `union` fv_ee e).
  unfold open_ee. rewrite (subst_ee_intro y e u 0) by fsetdec.
  rewrite_env (nil ++ E).
  eapply typing_subst_ee; eauto.
Qed.

(** type substitution *)
Lemma typing_subst_te_aux : forall E1 e T, typing E1 e T ->
  forall F X V E P, E1 = F ++ X ~ bind_sub V ++ E -> sub E P V ->
  typing (map (subst_tb X P) F ++ E) (subst_te X P e) (subst_tqt X P T).
Proof.
  induction 1; intros F0 X0 V0 E0 P0 He HP; subst; simpl;
    destruct (sub_regular _ _ _ HP) as [_ [HPw _]];
    assert (HPt := wf_typ_type _ _ HPw);
    repeat match goal with IH : forall (F : env) (X : atom) (V : typ) (E : env) (P : typ), _ |- _ => specialize (IH F0 X0 V0 E0 P0 eq_refl HP); simpl in IH end.
  - apply typing_var; [eapply wf_env_subst_t; eauto|].
    apply binds_mid_split in H0. destruct H0 as [H0|[[? ?]|H0]].
    + apply binds_app_l. apply (binds_map _ _ (subst_tb X0 P0)) in H0. auto.
    + discriminate.
    + destruct (wf_env_mid _ _ _ _ H) as [wE' [_ HX]].
      pose proof (wf_env_binds _ _ _ wE' H0) as HT. simpl in HT.
      destruct (wf_qtyp_fv _ _ HT) as [Hf _].
      rewrite (subst_tqt_fresh X0 T P0) by fsetdec.
      apply binds_app_r; auto.
  - apply typing_abs with (L := L `union` {{X0}}); [eapply wf_qua_subst_t; eauto|].
    intros y Hy. rewrite <- (subst_te_open_ee_var X0 P0 y e1).
    specialize (H1 y ltac:(fsetdec) (y ~ bind_typ V ++ F0) X0 V0 E0 P0 eq_refl HP).
    simpl_env in H1. exact H1.
  - eapply typing_app; eauto.
  - apply typing_tabs with (L := L `union` {{X0}}); [eapply wf_qua_subst_t; eauto|].
    intros y Hy. assert (y <> X0) by fsetdec.
    rewrite <- (subst_te_open_te_var X0 P0 y e1 HPt ltac:(fsetdec)).
    rewrite <- (subst_tqt_open_tqt_var X0 P0 y T1 HPt ltac:(fsetdec)).
    specialize (H1 y ltac:(fsetdec) (y ~ bind_sub V ++ F0) X0 V0 E0 P0 eq_refl HP).
    simpl_env in H1. exact H1.
  - replace (subst_tqt X0 P0 (open_tqt T2 T)) with (open_tqt (subst_tqt X0 P0 T2) (subst_tt X0 P0 T)).
    + eapply typing_tapp; [eauto | eapply sub_subst_t; eauto].
    + unfold open_tqt. rewrite subst_tqt_open_tqt by auto. reflexivity.
  - apply typing_qabs with (L := L `union` {{X0}}); [eapply wf_qua_subst_t; eauto|].
    intros y Hy.
    rewrite <- (subst_te_open_qe_var X0 P0 y e1 HPt).
    rewrite <- (subst_tqt_open_qqt_var X0 P0 y T1 HPt).
    specialize (H1 y ltac:(fsetdec) (y ~ bind_qua Q ++ F0) X0 V0 E0 P0 eq_refl HP).
    simpl_env in H1. exact H1.
  - replace (subst_tqt X0 P0 (open_qqt T Q)) with (open_qqt (subst_tqt X0 P0 T) Q).
    + eapply typing_qapp; [eauto | eapply subqual_subst_t; eauto].
    + unfold open_qqt. rewrite subst_tqt_open_qqt by auto. reflexivity.
  - eapply typing_sub; [eauto | eapply subqtype_subst_t; eauto].
  - apply typing_let with (L := L `union` {{X0}}) (T1 := subst_tqt X0 P0 T1); [eauto|].
    intros y Hy. rewrite <- (subst_te_open_ee_var X0 P0 y e2).
    specialize (H1 y ltac:(fsetdec) (y ~ bind_typ T1 ++ F0) X0 V0 E0 P0 eq_refl HP).
    simpl_env in H1. exact H1.
  - apply typing_inl; [eapply wf_qua_subst_t; eauto | eauto | eapply wf_qtyp_subst_t; eauto].
  - apply typing_inr; [eapply wf_qua_subst_t; eauto | eauto | eapply wf_qtyp_subst_t; eauto].
  - apply typing_case with (L := L `union` {{X0}}) (Q := Q) (T1 := subst_tqt X0 P0 T1)
      (T2 := subst_tqt X0 P0 T2); [eauto| |].
    + intros y Hy. rewrite <- (subst_te_open_ee_var X0 P0 y e2).
      specialize (H1 y ltac:(fsetdec) (y ~ bind_typ T1 ++ F0) X0 V0 E0 P0 eq_refl HP).
      simpl_env in H1. exact H1.
    + intros y Hy. rewrite <- (subst_te_open_ee_var X0 P0 y e3).
      specialize (H3 y ltac:(fsetdec) (y ~ bind_typ T2 ++ F0) X0 V0 E0 P0 eq_refl HP).
      simpl_env in H3. exact H3.
  - apply typing_pair; [eapply wf_qua_subst_t; eauto | eauto | eauto].
  - eapply typing_first; eauto.
  - eapply typing_second; eauto.
  - eapply typing_upqual; [eauto | eapply subqual_subst_t; eauto].
  - eapply typing_check; [eauto | eapply subqual_subst_t; eauto].
Qed.

(** qualifier substitution *)
Lemma typing_subst_qe_aux : forall E1 e T, typing E1 e T ->
  forall F X R E P, E1 = F ++ X ~ bind_qua R ++ E -> subqual E P R ->
  typing (map (subst_qb X P) F ++ E) (subst_qe X P e) (subst_qqt X P T).
Proof.
  induction 1; intros F0 X0 R0 E0 P0 He HP; subst; simpl;
    destruct (subqual_regular _ _ _ HP) as [_ [HPw _]];
    assert (HPt := wf_qua_qual _ _ HPw);
    repeat match goal with IH : forall (F : env) (X : atom) (V : qua) (E : env) (P : qua), _ |- _ => specialize (IH F0 X0 R0 E0 P0 eq_refl HP); simpl in IH end.
  - apply typing_var; [eapply wf_env_subst_q; eauto|].
    apply binds_mid_split in H0. destruct H0 as [H0|[[? ?]|H0]].
    + apply binds_app_l. apply (binds_map _ _ (subst_qb X0 P0)) in H0. auto.
    + discriminate.
    + destruct (wf_env_mid _ _ _ _ H) as [wE' [_ HX]].
      pose proof (wf_env_binds _ _ _ wE' H0) as HT. simpl in HT.
      destruct (wf_qtyp_fv _ _ HT) as [_ Hf].
      rewrite (subst_qqt_fresh X0 T P0) by fsetdec.
      apply binds_app_r; auto.
  - apply typing_abs with (L := L `union` {{X0}}); [eapply wf_qua_subst_q; eauto|].
    intros y Hy. rewrite <- (subst_qe_open_ee_var X0 P0 y e1).
    specialize (H1 y ltac:(fsetdec) (y ~ bind_typ V ++ F0) X0 R0 E0 P0 eq_refl HP).
    simpl_env in H1. exact H1.
  - eapply typing_app; eauto.
  - apply typing_tabs with (L := L `union` {{X0}}); [eapply wf_qua_subst_q; eauto|].
    intros y Hy.
    rewrite <- (subst_qe_open_te_var X0 P0 y e1).
    rewrite <- (subst_qqt_open_tqt_var X0 P0 y T1).
    specialize (H1 y ltac:(fsetdec) (y ~ bind_sub V ++ F0) X0 R0 E0 P0 eq_refl HP).
    simpl_env in H1. exact H1.
  - replace (subst_qqt X0 P0 (open_tqt T2 T)) with (open_tqt (subst_qqt X0 P0 T2) (subst_qt X0 P0 T)).
    + eapply typing_tapp; [eauto | eapply sub_subst_q; eauto].
    + unfold open_tqt. rewrite subst_qqt_open_tqt by auto. reflexivity.
  - apply typing_qabs with (L := L `union` {{X0}}); [eapply wf_qua_subst_q; eauto|].
    intros y Hy. assert (y <> X0) by fsetdec.
    rewrite <- (subst_qe_open_qe_var X0 P0 y e1 HPt ltac:(fsetdec)).
    rewrite <- (subst_qqt_open_qqt_var X0 P0 y T1 HPt ltac:(fsetdec)).
    specialize (H1 y ltac:(fsetdec) (y ~ bind_qua Q ++ F0) X0 R0 E0 P0 eq_refl HP).
    simpl_env in H1. exact H1.
  - replace (subst_qqt X0 P0 (open_qqt T Q)) with (open_qqt (subst_qqt X0 P0 T) (subst_qq X0 P0 Q)).
    + eapply typing_qapp; [eauto | eapply subqual_subst_q; eauto].
    + unfold open_qqt. rewrite subst_qqt_open_qqt by auto. reflexivity.
  - eapply typing_sub; [eauto | eapply subqtype_subst_q; eauto].
  - apply typing_let with (L := L `union` {{X0}}) (T1 := subst_qqt X0 P0 T1); [eauto|].
    intros y Hy. rewrite <- (subst_qe_open_ee_var X0 P0 y e2).
    specialize (H1 y ltac:(fsetdec) (y ~ bind_typ T1 ++ F0) X0 R0 E0 P0 eq_refl HP).
    simpl_env in H1. exact H1.
  - apply typing_inl; [eapply wf_qua_subst_q; eauto | eauto | eapply wf_qtyp_subst_q; eauto].
  - apply typing_inr; [eapply wf_qua_subst_q; eauto | eauto | eapply wf_qtyp_subst_q; eauto].
  - apply typing_case with (L := L `union` {{X0}}) (Q := subst_qq X0 P0 Q) (T1 := subst_qqt X0 P0 T1)
      (T2 := subst_qqt X0 P0 T2); [eauto| |].
    + intros y Hy. rewrite <- (subst_qe_open_ee_var X0 P0 y e2).
      specialize (H1 y ltac:(fsetdec) (y ~ bind_typ T1 ++ F0) X0 R0 E0 P0 eq_refl HP).
      simpl_env in H1. exact H1.
    + intros y Hy. rewrite <- (subst_qe_open_ee_var X0 P0 y e3).
      specialize (H3 y ltac:(fsetdec) (y ~ bind_typ T2 ++ F0) X0 R0 E0 P0 eq_refl HP).
      simpl_env in H3. exact H3.
  - apply typing_pair; [eapply wf_qua_subst_q; eauto | eauto | eauto].
  - eapply typing_first; eauto.
  - eapply typing_second; eauto.
  - eapply typing_upqual; [eauto | eapply subqual_subst_q; eauto].
  - eapply typing_check; [eauto | eapply subqual_subst_q; eauto].
Qed.

Lemma subqtype_inv : forall E Q1 T1 Q2 T2,
  subqtype E (qtyp_qtyp Q1 T1) (qtyp_qtyp Q2 T2) -> subqual E Q1 Q2 /\ sub E T1 T2.
Proof. intros. inversion H; subst; auto. Qed.

Lemma typing_open_te : forall L E V e T1 P,
  (forall X : atom, X `notin` L ->
     typing (X ~ bind_sub V ++ E) (open_te e X) (open_tqt T1 X)) ->
  sub E P V -> typing E (open_te e P) (open_tqt T1 P).
Proof.
  intros L E V e T1 P H HP.
  destruct (sub_regular _ _ _ HP) as [_ [HPw _]].
  pick fresh X for (L `union` fv_te e `union` fv_tqt T1).
  unfold open_te, open_tqt.
  rewrite (subst_te_intro X e P 0) by fsetdec.
  rewrite (subst_tqt_intro X T1 P 0) by fsetdec.
  pose proof (typing_subst_te_aux _ _ _ (H X ltac:(fsetdec)) nil X V E P eq_refl HP) as Hs.
  simpl_env in Hs. exact Hs.
Qed.

Lemma typing_open_qe : forall L E R e T1 P,
  (forall X : atom, X `notin` L ->
     typing (X ~ bind_qua R ++ E) (open_qe e X) (open_qqt T1 X)) ->
  subqual E P R -> typing E (open_qe e P) (open_qqt T1 P).
Proof.
  intros L E R e T1 P H HP.
  pick fresh X for (L `union` fv_qe e `union` fv_qqt T1).
  unfold open_qe, open_qqt.
  rewrite (subst_qe_intro X e P 0) by fsetdec.
  rewrite (subst_qqt_intro X T1 P 0) by fsetdec.
  pose proof (typing_subst_qe_aux _ _ _ (H X ltac:(fsetdec)) nil X R E P eq_refl HP) as Hs.
  simpl_env in Hs. exact Hs.
Qed.

Lemma subqtype_open_t : forall L E V A B P,
  (forall X : atom, X `notin` L ->
     subqtype (X ~ bind_sub V ++ E) (open_tqt A X) (open_tqt B X)) ->
  sub E P V -> subqtype E (open_tqt A P) (open_tqt B P).
Proof.
  intros L E V A B P H HP.
  pick fresh X for (L `union` fv_tqt A `union` fv_tqt B).
  unfold open_tqt.
  rewrite (subst_tqt_intro X A P 0) by fsetdec.
  rewrite (subst_tqt_intro X B P 0) by fsetdec.
  pose proof (subqtype_subst_t nil X V E P _ _ (H X ltac:(fsetdec)) HP) as Hs.
  simpl_env in Hs. exact Hs.
Qed.

Lemma subqtype_open_q : forall L E R A B P,
  (forall X : atom, X `notin` L ->
     subqtype (X ~ bind_qua R ++ E) (open_qqt A X) (open_qqt B X)) ->
  subqual E P R -> subqtype E (open_qqt A P) (open_qqt B P).
Proof.
  intros L E R A B P H HP.
  pick fresh X for (L `union` fv_qqt A `union` fv_qqt B).
  unfold open_qqt.
  rewrite (subst_qqt_intro X A P 0) by fsetdec.
  rewrite (subst_qqt_intro X B P 0) by fsetdec.
  pose proof (subqtype_subst_q nil X R E P _ _ (H X ltac:(fsetdec)) HP) as Hs.
  simpl_env in Hs. exact Hs.
Qed.

(** subtyping or equal *)
Definition sqe (E : env) (A B : qtyp) : Prop := A = B \/ subqtype E A B.

Lemma typing_sqe : forall E e A B, typing E e A -> sqe E A B -> typing E e B.
Proof. intros E e A B H [->|H1]; [auto | eapply typing_sub; eauto]. Qed.

Lemma sqe_trans_sub : forall E A B C, sqe E A B -> subqtype E B C -> sqe E A C.
Proof.
  intros E A B C [->|H1] H2; right; [auto | eapply subqtype_trans; eauto].
Qed.

Lemma sqe_qual : forall E Q T Q' T',
  sqe E (qtyp_qtyp Q T) (qtyp_qtyp Q' T') -> Q = Q' \/ subqual E Q Q'.
Proof.
  intros E Q T Q' T' [H|H]; [inversion H; auto|].
  right. destruct (subqtype_inv _ _ _ _ _ H); auto.
Qed.

Lemma sqe_arrow : forall E Q V T1 Q' V' T1',
  sqe E (qtyp_qtyp Q (typ_arrow V T1)) (qtyp_qtyp Q' (typ_arrow V' T1')) ->
  sqe E V' V /\ sqe E T1 T1'.
Proof.
  intros E Q V T1 Q' V' T1' [H|H].
  - inversion H; subst. split; left; reflexivity.
  - destruct (subqtype_inv _ _ _ _ _ H) as [_ H1].
    destruct (sub_inv_arrow _ _ _ _ H1) as [H2|[U1 [U2 [H2 [H3 H4]]]]]; [discriminate|].
    inversion H2; subst. split; right; auto.
Qed.

Lemma sqe_sum : forall E Q A B Q' A' B',
  sqe E (qtyp_qtyp Q (typ_sum A B)) (qtyp_qtyp Q' (typ_sum A' B')) ->
  sqe E A A' /\ sqe E B B'.
Proof.
  intros E Q A B Q' A' B' [H|H].
  - inversion H; subst. split; left; reflexivity.
  - destruct (subqtype_inv _ _ _ _ _ H) as [_ H1].
    destruct (sub_inv_sum _ _ _ _ H1) as [H2|[U1 [U2 [H2 [H3 H4]]]]]; [discriminate|].
    inversion H2; subst. split; right; auto.
Qed.

Lemma sqe_pair : forall E Q A B Q' A' B',
  sqe E (qtyp_qtyp Q (typ_pair A B)) (qtyp_qtyp Q' (typ_pair A' B')) ->
  sqe E A A' /\ sqe E B B'.
Proof.
  intros E Q A B Q' A' B' [H|H].
  - inversion H; subst. split; left; reflexivity.
  - destruct (subqtype_inv _ _ _ _ _ H) as [_ H1].
    destruct (sub_inv_pair _ _ _ _ H1) as [H2|[U1 [U2 [H2 [H3 H4]]]]]; [discriminate|].
    inversion H2; subst. split; right; auto.
Qed.

Lemma sqe_all : forall E Q V T1 Q' V' T1',
  sqe E (qtyp_qtyp Q (typ_all V T1)) (qtyp_qtyp Q' (typ_all V' T1')) ->
  (V = V' /\ T1 = T1') \/
  (sub E V' V /\ exists L, forall X : atom, X `notin` L ->
     subqtype (X ~ bind_sub V' ++ E) (open_tqt T1 X) (open_tqt T1' X)).
Proof.
  intros E Q V T1 Q' V' T1' [H|H].
  - inversion H; subst. left; auto.
  - destruct (subqtype_inv _ _ _ _ _ H) as [_ H1].
    destruct (sub_inv_all _ _ _ _ H1) as [H2|[U1 [U2 [L [H2 [H3 H4]]]]]]; [discriminate|].
    inversion H2; subst. right. split; auto. exists L; auto.
Qed.

Lemma sqe_qall : forall E Q V T1 Q' V' T1',
  sqe E (qtyp_qtyp Q (typ_qall V T1)) (qtyp_qtyp Q' (typ_qall V' T1')) ->
  (V = V' /\ T1 = T1') \/
  (subqual E V' V /\ exists L, forall X : atom, X `notin` L ->
     subqtype (X ~ bind_qua V' ++ E) (open_qqt T1 X) (open_qqt T1' X)).
Proof.
  intros E Q V T1 Q' V' T1' [H|H].
  - inversion H; subst. left; auto.
  - destruct (subqtype_inv _ _ _ _ _ H) as [_ H1].
    destruct (sub_inv_qall _ _ _ _ H1) as [H2|[U1 [U2 [L [H2 [H3 H4]]]]]]; [discriminate|].
    inversion H2; subst. right. split; auto. exists L; auto.
Qed.

Lemma sqe_requal : forall E Q T Q' T' P,
  wf_env E -> wf_qua E P ->
  sqe E (qtyp_qtyp Q T) (qtyp_qtyp Q' T') -> sqe E (qtyp_qtyp P T) (qtyp_qtyp P T').
Proof.
  intros E Q T Q' T' P HE HP [H|H].
  - inversion H; subst. left; reflexivity.
  - destruct (subqtype_inv _ _ _ _ _ H) as [_ H1].
    right. apply sub_qtyp_qtyp; auto using subqual_refl.
Qed.

(** inversion of typing for values *)
Lemma abs_inv : forall E e S, typing E e S -> forall Q V e1, e = exp_abs Q V e1 ->
  exists T1 L, wf_qua E Q /\
    (forall x : atom, x `notin` L -> typing (x ~ bind_typ V ++ E) (open_ee e1 x) T1) /\
    sqe E (qtyp_qtyp Q (typ_arrow V T1)) S.
Proof.
  induction 1; intros Q0 V0 e0 Heq; try discriminate.
  - inversion Heq; subst. exists T1, L. repeat split; auto. left; reflexivity.
  - destruct (IHtyping Q0 V0 e0 Heq) as [T1 [L [h1 [h2 h3]]]].
    exists T1, L. repeat split; auto. eapply sqe_trans_sub; eauto.
Qed.

Lemma tabs_inv : forall E e S, typing E e S -> forall Q V e1, e = exp_tabs Q V e1 ->
  exists T1 L, wf_qua E Q /\
    (forall X : atom, X `notin` L ->
       typing (X ~ bind_sub V ++ E) (open_te e1 X) (open_tqt T1 X)) /\
    sqe E (qtyp_qtyp Q (typ_all V T1)) S.
Proof.
  induction 1; intros Q0 V0 e0 Heq; try discriminate.
  - inversion Heq; subst. exists T1, L. repeat split; auto. left; reflexivity.
  - destruct (IHtyping Q0 V0 e0 Heq) as [T1 [L [h1 [h2 h3]]]].
    exists T1, L. repeat split; auto. eapply sqe_trans_sub; eauto.
Qed.

Lemma qabs_inv : forall E e S, typing E e S -> forall Q R e1, e = exp_qabs Q R e1 ->
  exists T1 L, wf_qua E Q /\
    (forall X : atom, X `notin` L ->
       typing (X ~ bind_qua R ++ E) (open_qe e1 X) (open_qqt T1 X)) /\
    sqe E (qtyp_qtyp Q (typ_qall R T1)) S.
Proof.
  induction 1; intros Q0 V0 e0 Heq; try discriminate.
  - inversion Heq; subst. exists T1, L. repeat split; auto. left; reflexivity.
  - destruct (IHtyping Q0 V0 e0 Heq) as [T1 [L [h1 [h2 h3]]]].
    exists T1, L. repeat split; auto. eapply sqe_trans_sub; eauto.
Qed.

Lemma inl_inv : forall E e S, typing E e S -> forall P e1, e = exp_inl P e1 ->
  exists T1 T2, wf_qua E P /\ typing E e1 T1 /\ wf_qtyp E T2 /\
    sqe E (qtyp_qtyp P (typ_sum T1 T2)) S.
Proof.
  induction 1; intros P0 e0 Heq; try discriminate.
  - destruct (IHtyping P0 e0 Heq) as [T1' [T2' [h1 [h2 [h3 h4]]]]].
    exists T1', T2'. repeat split; auto. eapply sqe_trans_sub; eauto.
  - inversion Heq; subst. exists T1, T2. repeat split; auto. left; reflexivity.
Qed.

Lemma inr_inv : forall E e S, typing E e S -> forall P e1, e = exp_inr P e1 ->
  exists T1 T2, wf_qua E P /\ typing E e1 T2 /\ wf_qtyp E T1 /\
    sqe E (qtyp_qtyp P (typ_sum T1 T2)) S.
Proof.
  induction 1; intros P0 e0 Heq; try discriminate.
  - destruct (IHtyping P0 e0 Heq) as [T1' [T2' [h1 [h2 [h3 h4]]]]].
    exists T1', T2'. repeat split; auto. eapply sqe_trans_sub; eauto.
  - inversion Heq; subst. exists T1, T2. repeat split; auto. left; reflexivity.
Qed.

Lemma pair_inv : forall E e S, typing E e S -> forall P e1 e2, e = exp_pair P e1 e2 ->
  exists T1 T2, wf_qua E P /\ typing E e1 T1 /\ typing E e2 T2 /\
    sqe E (qtyp_qtyp P (typ_pair T1 T2)) S.
Proof.
  induction 1; intros P0 e0 e9 Heq; try discriminate.
  - destruct (IHtyping P0 e0 e9 Heq) as [T1' [T2' [h1 [h2 [h3 h4]]]]].
    exists T1', T2'. repeat split; auto. eapply sqe_trans_sub; eauto.
  - inversion Heq; subst. exists T1, T2. repeat split; auto. left; reflexivity.
Qed.

Lemma check_inv : forall E e S, typing E e S -> forall P e1, e = exp_check P e1 ->
  typing E e1 S.
Proof.
  induction 1; intros P0 e0 Heq; try discriminate.
  - eapply typing_sub; eauto.
  - inversion Heq; subst. auto.
Qed.

(** root reductions *)
Lemma root_app_abs : forall E e T, typing E e T ->
  forall P V e1 v2, e = exp_app (exp_abs P V e1) v2 -> value v2 ->
  typing E (open_ee e1 v2) T.
Proof.
  induction 1; intros P0 V0 e0 v Heq Hv; try discriminate.
  - inversion Heq; subst.
    destruct (abs_inv _ _ _ H P0 V0 e0 eq_refl) as [T1' [L [hP [hb hs]]]].
    destruct (sqe_arrow _ _ _ _ _ _ _ hs) as [hV hT].
    eapply typing_sqe; [|exact hT].
    eapply typing_open_ee; [exact hb | eapply typing_sqe; [exact H0| exact hV] | apply value_expr; auto].
  - eapply typing_sub; [eapply IHtyping; eauto | auto].
Qed.

Lemma root_tapp_tabs : forall E e T, typing E e T ->
  forall P V e1 T2, e = exp_tapp (exp_tabs P V e1) T2 -> typing E (open_te e1 T2) T.
Proof.
  induction 1; intros P0 V0 e0 T2' Heq; try discriminate.
  - inversion Heq; subst.
    destruct (tabs_inv _ _ _ H P0 V0 e0 eq_refl) as [T1' [L [hP [hb hs]]]].
    destruct (sqe_all _ _ _ _ _ _ _ hs) as [[Hv Ht]|[hsub [L2 hb2]]].
    + subst. eapply typing_open_te; [exact hb | exact H0].
    + eapply typing_sub.
      * eapply typing_open_te; [exact hb | eapply sub_trans; [exact H0 | exact hsub]].
      * eapply subqtype_open_t; [exact hb2 | exact H0].
  - eapply typing_sub; [eapply IHtyping; eauto | auto].
Qed.

Lemma root_qapp_qabs : forall E e T, typing E e T ->
  forall P R e1 Q2, e = exp_qapp (exp_qabs P R e1) Q2 -> typing E (open_qe e1 Q2) T.
Proof.
  induction 1; intros P0 V0 e0 Q2' Heq; try discriminate.
  - inversion Heq; subst.
    destruct (qabs_inv _ _ _ H P0 V0 e0 eq_refl) as [T1' [L [hP [hb hs]]]].
    destruct (sqe_qall _ _ _ _ _ _ _ hs) as [[Hv Ht]|[hsub [L2 hb2]]].
    + subst. eapply typing_open_qe; [exact hb | exact H0].
    + eapply typing_sub.
      * eapply typing_open_qe; [exact hb | eapply subqual_trans; [exact H0 | exact hsub]].
      * eapply subqtype_open_q; [exact hb2 | exact H0].
  - eapply typing_sub; [eapply IHtyping; eauto | auto].
Qed.

Lemma root_let : forall E e T, typing E e T ->
  forall v1 e2, e = exp_let v1 e2 -> value v1 -> typing E (open_ee e2 v1) T.
Proof.
  induction 1; intros v e2' Heq Hv; try discriminate.
  - eapply typing_sub; [eapply IHtyping; eauto | auto].
  - inversion Heq; subst.
    eapply typing_open_ee; [exact H0 | exact H | apply value_expr; auto].
Qed.

Lemma root_case_inl : forall E e T, typing E e T ->
  forall P v e2 e3, e = exp_case (exp_inl P v) e2 e3 -> value v ->
  typing E (open_ee e2 v) T.
Proof.
  induction 1; intros P0 v e2' e3' Heq Hv; try discriminate.
  - eapply typing_sub; [eapply IHtyping; eauto | auto].
  - inversion Heq; subst.
    destruct (inl_inv _ _ _ H P0 v eq_refl) as [A [B [hP [hv [hB hs]]]]].
    destruct (sqe_sum _ _ _ _ _ _ _ hs) as [hA _].
    eapply typing_open_ee; [exact H0 | eapply typing_sqe; [exact hv | exact hA] | apply value_expr; auto].
Qed.

Lemma root_case_inr : forall E e T, typing E e T ->
  forall P v e2 e3, e = exp_case (exp_inr P v) e2 e3 -> value v ->
  typing E (open_ee e3 v) T.
Proof.
  induction 1; intros P0 v e2' e3' Heq Hv; try discriminate.
  - eapply typing_sub; [eapply IHtyping; eauto | auto].
  - inversion Heq; subst.
    destruct (inr_inv _ _ _ H P0 v eq_refl) as [A [B [hP [hv [hB hs]]]]].
    destruct (sqe_sum _ _ _ _ _ _ _ hs) as [_ hA].
    eapply typing_open_ee; [exact H2 | eapply typing_sqe; [exact hv | exact hA] | apply value_expr; auto].
Qed.

Lemma root_first : forall E e T, typing E e T ->
  forall P v1 v2, e = exp_first (exp_pair P v1 v2) -> typing E v1 T.
Proof.
  induction 1; intros P0 v1 v2 Heq; try discriminate.
  - eapply typing_sub; [eapply IHtyping; eauto | auto].
  - inversion Heq; subst.
    destruct (pair_inv _ _ _ H P0 v1 v2 eq_refl) as [A [B [hP [h1 [h2 hs]]]]].
    destruct (sqe_pair _ _ _ _ _ _ _ hs) as [hA _].
    eapply typing_sqe; [exact h1 | exact hA].
Qed.

Lemma root_second : forall E e T, typing E e T ->
  forall P v1 v2, e = exp_second (exp_pair P v1 v2) -> typing E v2 T.
Proof.
  induction 1; intros P0 v1 v2 Heq; try discriminate.
  - eapply typing_sub; [eapply IHtyping; eauto | auto].
  - inversion Heq; subst.
    destruct (pair_inv _ _ _ H P0 v1 v2 eq_refl) as [A [B [hP [h1 [h2 hs]]]]].
    destruct (sqe_pair _ _ _ _ _ _ _ hs) as [_ hB].
    eapply typing_sqe; [exact h2 | exact hB].
Qed.

(** raising a qualifier *)
Lemma root_upqual_abs : forall E e T, typing E e T ->
  forall P Q V e1, e = exp_upqual P (exp_abs Q V e1) -> typing E (exp_abs P V e1) T.
Proof.
  induction 1; intros P0 Q0 V0 e0 Heq; try discriminate.
  - eapply typing_sub; [eapply IHtyping; eauto | auto].
  - inversion Heq; subst.
    destruct (abs_inv _ _ _ H Q0 V0 e0 eq_refl) as [T1' [L [hQ [hb hs]]]].
    destruct (subqual_regular _ _ _ H0) as [HE [_ HP]].
    eapply typing_sqe; [eapply typing_abs; [exact HP | exact hb]|].
    eapply sqe_requal; eauto.
Qed.

Lemma root_upqual_tabs : forall E e T, typing E e T ->
  forall P Q V e1, e = exp_upqual P (exp_tabs Q V e1) -> typing E (exp_tabs P V e1) T.
Proof.
  induction 1; intros P0 Q0 V0 e0 Heq; try discriminate.
  - eapply typing_sub; [eapply IHtyping; eauto | auto].
  - inversion Heq; subst.
    destruct (tabs_inv _ _ _ H Q0 V0 e0 eq_refl) as [T1' [L [hQ [hb hs]]]].
    destruct (subqual_regular _ _ _ H0) as [HE [_ HP]].
    eapply typing_sqe; [eapply typing_tabs; [exact HP | exact hb]|].
    eapply sqe_requal; eauto.
Qed.

Lemma root_upqual_qabs : forall E e T, typing E e T ->
  forall P Q V e1, e = exp_upqual P (exp_qabs Q V e1) -> typing E (exp_qabs P V e1) T.
Proof.
  induction 1; intros P0 Q0 V0 e0 Heq; try discriminate.
  - eapply typing_sub; [eapply IHtyping; eauto | auto].
  - inversion Heq; subst.
    destruct (qabs_inv _ _ _ H Q0 V0 e0 eq_refl) as [T1' [L [hQ [hb hs]]]].
    destruct (subqual_regular _ _ _ H0) as [HE [_ HP]].
    eapply typing_sqe; [eapply typing_qabs; [exact HP | exact hb]|].
    eapply sqe_requal; eauto.
Qed.

Lemma root_upqual_inl : forall E e T, typing E e T ->
  forall P Q e1, e = exp_upqual P (exp_inl Q e1) -> typing E (exp_inl P e1) T.
Proof.
  induction 1; intros P0 Q0 e0 Heq; try discriminate.
  - eapply typing_sub; [eapply IHtyping; eauto | auto].
  - inversion Heq; subst.
    destruct (inl_inv _ _ _ H Q0 e0 eq_refl) as [A [B [hQ [hv [hB hs]]]]].
    destruct (subqual_regular _ _ _ H0) as [HE [_ HP]].
    eapply typing_sqe; [eapply typing_inl; [exact HP | exact hv | exact hB]|].
    eapply sqe_requal; eauto.
Qed.

Lemma root_upqual_inr : forall E e T, typing E e T ->
  forall P Q e1, e = exp_upqual P (exp_inr Q e1) -> typing E (exp_inr P e1) T.
Proof.
  induction 1; intros P0 Q0 e0 Heq; try discriminate.
  - eapply typing_sub; [eapply IHtyping; eauto | auto].
  - inversion Heq; subst.
    destruct (inr_inv _ _ _ H Q0 e0 eq_refl) as [A [B [hQ [hv [hB hs]]]]].
    destruct (subqual_regular _ _ _ H0) as [HE [_ HP]].
    eapply typing_sqe; [eapply typing_inr; [exact HP | exact hv | exact hB]|].
    eapply sqe_requal; eauto.
Qed.

Lemma root_upqual_pair : forall E e T, typing E e T ->
  forall P Q e1 e2, e = exp_upqual P (exp_pair Q e1 e2) -> typing E (exp_pair P e1 e2) T.
Proof.
  induction 1; intros P0 Q0 e0 e9 Heq; try discriminate.
  - eapply typing_sub; [eapply IHtyping; eauto | auto].
  - inversion Heq; subst.
    destruct (pair_inv _ _ _ H Q0 e0 e9 eq_refl) as [A [B [hQ [h1 [h2 hs]]]]].
    destruct (subqual_regular _ _ _ H0) as [HE [_ HP]].
    eapply typing_sqe; [eapply typing_pair; [exact HP | exact h1 | exact h2]|].
    eapply sqe_requal; eauto.
Qed.

Theorem preservation : forall E e e' T,
  typing E e T ->
  red e e' ->
  typing E e' T.
Proof.
  intros E e e' T H. revert e'.
  induction H; intros e' Hr.
  - inversion Hr.
  - inversion Hr.
  - inversion Hr; subst.
    + eapply typing_app; [apply IHtyping1; eassumption | eassumption].
    + eapply typing_app; [eassumption | apply IHtyping2; eassumption].
    + eapply root_app_abs; [|reflexivity|assumption]. eapply typing_app; eassumption.
  - inversion Hr.
  - inversion Hr; subst.
    + eapply typing_tapp; [apply IHtyping; eassumption | assumption].
    + eapply root_tapp_tabs; [|reflexivity]. eapply typing_tapp; eassumption.
  - inversion Hr.
  - inversion Hr; subst.
    + eapply typing_qapp; [apply IHtyping; eassumption | assumption].
    + eapply root_qapp_qabs; [|reflexivity]. eapply typing_qapp; eassumption.
  - eapply typing_sub; [apply IHtyping; assumption | assumption].
  - inversion Hr; subst.
    + eapply typing_let; [apply IHtyping; eassumption | eassumption].
    + eapply root_let; [|reflexivity|assumption]. eapply typing_let; eassumption.
  - inversion Hr; subst.
    eapply typing_inl; [assumption | apply IHtyping; assumption | assumption].
  - inversion Hr; subst.
    eapply typing_inr; [assumption | apply IHtyping; assumption | assumption].
  - inversion Hr; subst.
    + eapply typing_case; [apply IHtyping; eassumption | eassumption | eassumption].
    + eapply root_case_inl; [|reflexivity|assumption]. eapply typing_case; eassumption.
    + eapply root_case_inr; [|reflexivity|assumption]. eapply typing_case; eassumption.
  - inversion Hr; subst.
    + eapply typing_pair; [assumption | apply IHtyping1; assumption | assumption].
    + eapply typing_pair; [assumption | assumption | apply IHtyping2; assumption].
  - inversion Hr; subst.
    + eapply typing_first; apply IHtyping; assumption.
    + eapply root_first; [|reflexivity]. eapply typing_first; eassumption.
  - inversion Hr; subst.
    + eapply typing_second; apply IHtyping; assumption.
    + eapply root_second; [|reflexivity]. eapply typing_second; eassumption.
  - inversion Hr; subst.
    + eapply typing_upqual; [apply IHtyping; assumption | assumption].
    + eapply root_upqual_abs; [|reflexivity]. eapply typing_upqual; eassumption.
    + eapply root_upqual_tabs; [|reflexivity]. eapply typing_upqual; eassumption.
    + eapply root_upqual_qabs; [|reflexivity]. eapply typing_upqual; eassumption.
    + eapply root_upqual_inl; [|reflexivity]. eapply typing_upqual; eassumption.
    + eapply root_upqual_inr; [|reflexivity]. eapply typing_upqual; eassumption.
    + eapply root_upqual_pair; [|reflexivity]. eapply typing_upqual; eassumption.
  - inversion Hr; subst.
    + eapply typing_check; [apply IHtyping; assumption | assumption].
    + assumption.
    + assumption.
    + assumption.
    + assumption.
    + assumption.
    + assumption.
Qed.

(** canonical forms *)
Definition shape (T : typ) : nat :=
  match T with
  | typ_arrow _ _ => 0
  | typ_all _ _ => 1
  | typ_qall _ _ => 2
  | typ_sum _ _ => 3
  | typ_pair _ _ => 4
  | _ => 5
  end.

Lemma sqe_shape : forall E Q A Q' B,
  sqe E (qtyp_qtyp Q A) (qtyp_qtyp Q' B) -> shape A <= 4 -> shape B <= 4 -> shape A = shape B.
Proof.
  intros E Q A Q' B [H|H] HA HB.
  - inversion H; reflexivity.
  - destruct (subqtype_inv _ _ _ _ _ H) as [_ Hs].
    destruct A; simpl in HA; try lia.
    + destruct (sub_inv_arrow _ _ _ _ Hs) as [->|[U1 [U2 [-> _]]]]; simpl in *; lia.
    + destruct (sub_inv_all _ _ _ _ Hs) as [->|[U1 [U2 [L [-> _]]]]]; simpl in *; lia.
    + destruct (sub_inv_qall _ _ _ _ Hs) as [->|[U1 [U2 [L [-> _]]]]]; simpl in *; lia.
    + destruct (sub_inv_sum _ _ _ _ Hs) as [->|[U1 [U2 [-> _]]]]; simpl in *; lia.
    + destruct (sub_inv_pair _ _ _ _ Hs) as [->|[U1 [U2 [-> _]]]]; simpl in *; lia.
Qed.

Ltac shape_contra hs :=
  let h := fresh in
  pose proof (sqe_shape _ _ _ _ _ hs ltac:(simpl; lia) ltac:(simpl; lia)) as h;
  simpl in h; discriminate h.

Lemma canon_arrow : forall e Q T1 T2,
  typing empty e (qtyp_qtyp Q (typ_arrow T1 T2)) -> value e ->
  exists P V e1, e = exp_abs P V e1.
Proof.
  intros e Q T1 T2 H Hv. inversion Hv; subst.
  - eauto.
  - destruct (tabs_inv _ _ _ H _ _ _ eq_refl) as [? [? [_ [_ hs]]]]. shape_contra hs.
  - destruct (qabs_inv _ _ _ H _ _ _ eq_refl) as [? [? [_ [_ hs]]]]. shape_contra hs.
  - destruct (inl_inv _ _ _ H _ _ eq_refl) as [? [? [_ [_ [_ hs]]]]]. shape_contra hs.
  - destruct (inr_inv _ _ _ H _ _ eq_refl) as [? [? [_ [_ [_ hs]]]]]. shape_contra hs.
  - destruct (pair_inv _ _ _ H _ _ _ eq_refl) as [? [? [_ [_ [_ hs]]]]]. shape_contra hs.
Qed.

Lemma canon_all : forall e Q T1 T2,
  typing empty e (qtyp_qtyp Q (typ_all T1 T2)) -> value e ->
  exists P V e1, e = exp_tabs P V e1.
Proof.
  intros e Q T1 T2 H Hv. inversion Hv; subst.
  - destruct (abs_inv _ _ _ H _ _ _ eq_refl) as [? [? [_ [_ hs]]]]. shape_contra hs.
  - eauto.
  - destruct (qabs_inv _ _ _ H _ _ _ eq_refl) as [? [? [_ [_ hs]]]]. shape_contra hs.
  - destruct (inl_inv _ _ _ H _ _ eq_refl) as [? [? [_ [_ [_ hs]]]]]. shape_contra hs.
  - destruct (inr_inv _ _ _ H _ _ eq_refl) as [? [? [_ [_ [_ hs]]]]]. shape_contra hs.
  - destruct (pair_inv _ _ _ H _ _ _ eq_refl) as [? [? [_ [_ [_ hs]]]]]. shape_contra hs.
Qed.

Lemma canon_qall : forall e Q T1 T2,
  typing empty e (qtyp_qtyp Q (typ_qall T1 T2)) -> value e ->
  exists P V e1, e = exp_qabs P V e1.
Proof.
  intros e Q T1 T2 H Hv. inversion Hv; subst.
  - destruct (abs_inv _ _ _ H _ _ _ eq_refl) as [? [? [_ [_ hs]]]]. shape_contra hs.
  - destruct (tabs_inv _ _ _ H _ _ _ eq_refl) as [? [? [_ [_ hs]]]]. shape_contra hs.
  - eauto.
  - destruct (inl_inv _ _ _ H _ _ eq_refl) as [? [? [_ [_ [_ hs]]]]]. shape_contra hs.
  - destruct (inr_inv _ _ _ H _ _ eq_refl) as [? [? [_ [_ [_ hs]]]]]. shape_contra hs.
  - destruct (pair_inv _ _ _ H _ _ _ eq_refl) as [? [? [_ [_ [_ hs]]]]]. shape_contra hs.
Qed.

Lemma canon_sum : forall e Q T1 T2,
  typing empty e (qtyp_qtyp Q (typ_sum T1 T2)) -> value e ->
  (exists P e1, e = exp_inl P e1 /\ qual P /\ value e1) \/
  (exists P e1, e = exp_inr P e1 /\ qual P /\ value e1).
Proof.
  intros e Q T1 T2 H Hv. inversion Hv; subst.
  - destruct (abs_inv _ _ _ H _ _ _ eq_refl) as [? [? [_ [_ hs]]]]. shape_contra hs.
  - destruct (tabs_inv _ _ _ H _ _ _ eq_refl) as [? [? [_ [_ hs]]]]. shape_contra hs.
  - destruct (qabs_inv _ _ _ H _ _ _ eq_refl) as [? [? [_ [_ hs]]]]. shape_contra hs.
  - left. eauto 6.
  - right. eauto 6.
  - destruct (pair_inv _ _ _ H _ _ _ eq_refl) as [? [? [_ [_ [_ hs]]]]]. shape_contra hs.
Qed.

Lemma canon_pair : forall e Q T1 T2,
  typing empty e (qtyp_qtyp Q (typ_pair T1 T2)) -> value e ->
  exists P v1 v2, e = exp_pair P v1 v2 /\ qual P /\ value v1 /\ value v2.
Proof.
  intros e Q T1 T2 H Hv. inversion Hv; subst.
  - destruct (abs_inv _ _ _ H _ _ _ eq_refl) as [? [? [_ [_ hs]]]]. shape_contra hs.
  - destruct (tabs_inv _ _ _ H _ _ _ eq_refl) as [? [? [_ [_ hs]]]]. shape_contra hs.
  - destruct (qabs_inv _ _ _ H _ _ _ eq_refl) as [? [? [_ [_ hs]]]]. shape_contra hs.
  - destruct (inl_inv _ _ _ H _ _ eq_refl) as [? [? [_ [_ [_ hs]]]]]. shape_contra hs.
  - destruct (inr_inv _ _ _ H _ _ eq_refl) as [? [? [_ [_ [_ hs]]]]]. shape_contra hs.
  - eauto 8.
Qed.

(** progress *)
Lemma conc_le_full : forall Q' Q P,
  (Q' = Q \/ subqual empty Q' Q) -> subqual empty Q P ->
  exists cQ cP, concretize Q' = Some cQ /\ concretize P = Some cP /\ cQ ≤ cP.
Proof.
  intros Q' Q P Hq H.
  destruct (subqual_empty _ _ H) as [a [b [h1 [h2 h3]]]].
  destruct Hq as [->|Hq].
  - exists a, b; auto.
  - destruct (subqual_empty _ _ Hq) as [a' [a'' [g1 [g2 g3]]]].
    rewrite g2 in h1. injection h1 as <-. exists a', b. repeat split; auto.
    eapply transitive; eauto.
Qed.

Lemma value_qual_step : forall v Q T P, value v ->
  typing empty v (qtyp_qtyp Q T) -> subqual empty Q P ->
  (exists e', red (exp_upqual P v) e') /\ (exists e', red (exp_check P v) e').
Proof.
  intros v Q T P Hv H Hs.
  destruct (subqual_regular _ _ _ Hs) as [_ [_ HP]].
  pose proof (wf_qua_qual _ _ HP) as qP.
  pose proof (typing_expr _ _ _ H) as hex.
  inversion Hv; subst.
  - destruct (abs_inv _ _ _ H _ _ _ eq_refl) as [T1 [L [hQ [_ hs]]]].
    destruct (conc_le_full _ _ _ (sqe_qual _ _ _ _ _ hs) Hs) as [cQ [cP [c1 [c2 c3]]]].
    pose proof (wf_qua_qual _ _ hQ) as qQ.
    split; eexists; [eapply red_upqual_abs | eapply red_check_abs]; eauto.
  - destruct (tabs_inv _ _ _ H _ _ _ eq_refl) as [T1 [L [hQ [_ hs]]]].
    destruct (conc_le_full _ _ _ (sqe_qual _ _ _ _ _ hs) Hs) as [cQ [cP [c1 [c2 c3]]]].
    pose proof (wf_qua_qual _ _ hQ) as qQ.
    split; eexists; [eapply red_upqual_tabs | eapply red_check_tabs]; eauto.
  - destruct (qabs_inv _ _ _ H _ _ _ eq_refl) as [T1 [L [hQ [_ hs]]]].
    destruct (conc_le_full _ _ _ (sqe_qual _ _ _ _ _ hs) Hs) as [cQ [cP [c1 [c2 c3]]]].
    pose proof (wf_qua_qual _ _ hQ) as qQ.
    split; eexists; [eapply red_upqual_qabs | eapply red_check_qabs]; eauto.
  - destruct (inl_inv _ _ _ H _ _ eq_refl) as [A [B [hQ [_ [_ hs]]]]].
    destruct (conc_le_full _ _ _ (sqe_qual _ _ _ _ _ hs) Hs) as [cQ [cP [c1 [c2 c3]]]].
    pose proof (wf_qua_qual _ _ hQ) as qQ.
    split; eexists; [eapply red_upqual_inl | eapply red_check_inl]; eauto.
  - destruct (inr_inv _ _ _ H _ _ eq_refl) as [A [B [hQ [_ [_ hs]]]]].
    destruct (conc_le_full _ _ _ (sqe_qual _ _ _ _ _ hs) Hs) as [cQ [cP [c1 [c2 c3]]]].
    pose proof (wf_qua_qual _ _ hQ) as qQ.
    split; eexists; [eapply red_upqual_inr | eapply red_check_inr]; eauto.
  - destruct (pair_inv _ _ _ H _ _ _ eq_refl) as [A [B [hQ [_ [_ hs]]]]].
    destruct (conc_le_full _ _ _ (sqe_qual _ _ _ _ _ hs) Hs) as [cQ [cP [c1 [c2 c3]]]].
    pose proof (wf_qua_qual _ _ hQ) as qQ.
    split; eexists; [eapply red_upqual_pair | eapply red_check_pair]; eauto.
Qed.

Theorem progress : forall e T,
  typing empty e T ->
  value e \/ exists e', red e e'.
Proof.
  intros e T H. remember (@nil (atom * binding)) as E eqn:HE.
  induction H; subst.
  - inversion H0.
  - left. apply value_abs. eapply typing_expr. eapply typing_abs; eassumption.
  - right.
    destruct (IHtyping1 eq_refl) as [Hv1 | [e1' Hr1]].
    + destruct (IHtyping2 eq_refl) as [Hv2 | [e2' Hr2]].
      * destruct (canon_arrow _ _ _ _ H Hv1) as [P [V [e0 ->]]].
        exists (open_ee e0 e2). apply red_abs; [eapply typing_expr; eassumption | assumption].
      * exists (exp_app e1 e2'). apply red_app_2; assumption.
    + exists (exp_app e1' e2). apply red_app_1; [eapply typing_expr; eassumption | assumption].
  - left. apply value_tabs. eapply typing_expr. eapply typing_tabs; eassumption.
  - right.
    destruct (sub_regular _ _ _ H0) as [_ [HT _]].
    destruct (IHtyping eq_refl) as [Hv1 | [e1' Hr1]].
    + destruct (canon_all _ _ _ _ H Hv1) as [P [V [e0 ->]]].
      exists (open_te e0 T). apply red_tabs; [eapply typing_expr; eassumption | eauto using wf_typ_type].
    + exists (exp_tapp e1' T). apply red_tapp; eauto using wf_typ_type.
  - left. apply value_qabs. eapply typing_expr. eapply typing_qabs; eassumption.
  - right.
    destruct (subqual_regular _ _ _ H0) as [_ [HQ _]].
    destruct (IHtyping eq_refl) as [Hv1 | [e1' Hr1]].
    + destruct (canon_qall _ _ _ _ H Hv1) as [P [V [e0 ->]]].
      exists (open_qe e0 Q). apply red_qabs; [eapply typing_expr; eassumption | eauto using wf_qua_qual].
    + exists (exp_qapp e1' Q). apply red_qapp; eauto using wf_qua_qual.
  - exact (IHtyping eq_refl).
  - right.
    assert (Hb : body_e e2) by (exists L; intros x Hx; eapply typing_expr; apply H0; auto).
    destruct (IHtyping eq_refl) as [Hv1 | [e1' Hr1]].
    + exists (open_ee e2 e1). apply red_let; assumption.
    + exists (exp_let e1' e2). apply red_let_1; assumption.
  - destruct (IHtyping eq_refl) as [Hv1 | [e1' Hr1]].
    + left. apply value_inl; eauto using wf_qua_qual.
    + right. exists (exp_inl P e1'). apply red_inl_1; eauto using wf_qua_qual.
  - destruct (IHtyping eq_refl) as [Hv1 | [e1' Hr1]].
    + left. apply value_inr; eauto using wf_qua_qual.
    + right. exists (exp_inr P e1'). apply red_inr_1; eauto using wf_qua_qual.
  - right.
    assert (Hb2 : body_e e2) by (exists L; intros x Hx; eapply typing_expr; apply H0; auto).
    assert (Hb3 : body_e e3) by (exists L; intros x Hx; eapply typing_expr; apply H2; auto).
    destruct (IHtyping eq_refl) as [Hv1 | [e1' Hr1]].
    + destruct (canon_sum _ _ _ _ H Hv1) as [[P [v [-> [qP vv]]]]|[P [v [-> [qP vv]]]]].
      * exists (open_ee e2 v). apply red_case_inl; assumption.
      * exists (open_ee e3 v). apply red_case_inr; assumption.
    + exists (exp_case e1' e2 e3). apply red_case_1; assumption.
  - assert (qP : qual P) by eauto using wf_qua_qual.
    destruct (IHtyping1 eq_refl) as [Hv1 | [e1' Hr1]].
    + destruct (IHtyping2 eq_refl) as [Hv2 | [e2' Hr2]].
      * left. apply value_pair; assumption.
      * right. exists (exp_pair P e1 e2'). apply red_pair_2; assumption.
    + right. exists (exp_pair P e1' e2). apply red_pair_1; [assumption | assumption | eapply typing_expr; eassumption].
  - right. destruct (IHtyping eq_refl) as [Hv1 | [e1' Hr1]].
    + destruct (canon_pair _ _ _ _ H Hv1) as [P [v1 [v2 [-> [qP [vv1 vv2]]]]]].
      exists v1. apply red_pair_first_2; assumption.
    + exists (exp_first e1'). apply red_pair_first_1; assumption.
  - right. destruct (IHtyping eq_refl) as [Hv1 | [e1' Hr1]].
    + destruct (canon_pair _ _ _ _ H Hv1) as [P [v1 [v2 [-> [qP [vv1 vv2]]]]]].
      exists v2. apply red_pair_second_2; assumption.
    + exists (exp_second e1'). apply red_pair_second_1; assumption.
  - right. destruct (subqual_regular _ _ _ H0) as [_ [_ HP]].
    destruct (IHtyping eq_refl) as [Hv1 | [e1' Hr1]].
    + destruct (value_qual_step _ _ _ _ Hv1 H H0) as [[e' Hr] _]. exists e'. exact Hr.
    + exists (exp_upqual P e1'). apply red_upqual_1; eauto using wf_qua_qual.
  - right. destruct (subqual_regular _ _ _ H0) as [_ [_ HP]].
    destruct (IHtyping eq_refl) as [Hv1 | [e1' Hr1]].
    + destruct (value_qual_step _ _ _ _ Hv1 H H0) as [_ [e' Hr]]. exists e'. exact Hr.
    + exists (exp_check P e1'). apply red_check_1; eauto using wf_qua_qual.
Qed.
