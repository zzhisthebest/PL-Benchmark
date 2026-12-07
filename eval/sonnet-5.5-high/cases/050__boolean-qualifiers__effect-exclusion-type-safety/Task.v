Require Import Fsub.EffectExclusion.Tactics.

Require Import Coq.Program.Equality.

Require Export Fsub.EffectExclusion.Fsub_LetSum_Lemmas.

Require Import Coq.micromega.Lia.




(* ===================== free variables ===================== *)

Fixpoint fv_qq (Q : qua) : atoms :=
  match Q with
  | qua_base _ => {}
  | qua_bvar _ => {}
  | qua_fvar X => {{X}}
  | qua_meet Q1 Q2 => fv_qq Q1 `union` fv_qq Q2
  | qua_join Q1 Q2 => fv_qq Q1 `union` fv_qq Q2
  | qua_negate Q1 => fv_qq Q1
  end.

(* free type variables of types *)
Fixpoint fv_tt (T : typ) : atoms :=
  match T with
  | typ_top => {}
  | typ_int => {}
  | typ_bvar _ => {}
  | typ_fvar X => {{X}}
  | typ_arrow T1 T2 => fv_tqt T1 `union` fv_tqt T2
  | typ_all T1 T2 => fv_tt T1 `union` fv_tqt T2
  | typ_qall Q T1 => fv_tqt T1
  | typ_sum T1 T2 => fv_tqt T1 `union` fv_tqt T2
  | typ_pair T1 T2 => fv_tqt T1 `union` fv_tqt T2
  | typ_ref T1 => fv_tqt T1
  end
with fv_tqt (T : qtyp) : atoms :=
  match T with
  | qtyp_qtyp Q T1 => fv_tt T1
  end.

(* free qualifier variables of types *)
Fixpoint fv_qt (T : typ) : atoms :=
  match T with
  | typ_top => {}
  | typ_int => {}
  | typ_bvar _ => {}
  | typ_fvar X => {}
  | typ_arrow T1 T2 => fv_qqt T1 `union` fv_qqt T2
  | typ_all T1 T2 => fv_qt T1 `union` fv_qqt T2
  | typ_qall Q T1 => fv_qq Q `union` fv_qqt T1
  | typ_sum T1 T2 => fv_qqt T1 `union` fv_qqt T2
  | typ_pair T1 T2 => fv_qqt T1 `union` fv_qqt T2
  | typ_ref T1 => fv_qqt T1
  end
with fv_qqt (T : qtyp) : atoms :=
  match T with
  | qtyp_qtyp Q T1 => fv_qq Q `union` fv_qt T1
  end.

(* free type variables of expressions *)
Fixpoint fv_te (e : exp) : atoms :=
  match e with
  | exp_int _ _ => {}
  | exp_bvar _ => {}
  | exp_fvar _ => {}
  | exp_abs _ V e1 => fv_tqt V `union` fv_te e1
  | exp_app e1 e2 => fv_te e1 `union` fv_te e2
  | exp_tabs _ V e1 => fv_tt V `union` fv_te e1
  | exp_tapp e1 V => fv_te e1 `union` fv_tt V
  | exp_qabs _ _ e1 => fv_te e1
  | exp_qapp e1 _ => fv_te e1
  | exp_let e1 e2 => fv_te e1 `union` fv_te e2
  | exp_inl _ e1 => fv_te e1
  | exp_inr _ e1 => fv_te e1
  | exp_case e1 e2 e3 => fv_te e1 `union` fv_te e2 `union` fv_te e3
  | exp_pair _ e1 e2 => fv_te e1 `union` fv_te e2
  | exp_first e1 => fv_te e1
  | exp_second e1 => fv_te e1
  | exp_ref _ e1 => fv_te e1
  | exp_ref_label _ _ => {}
  | exp_deref e1 => fv_te e1
  | exp_set_ref e1 e2 => fv_te e1 `union` fv_te e2
  | exp_upqual _ e1 => fv_te e1
  | exp_check _ e1 => fv_te e1
  | exp_without _ e1 => fv_te e1
  | exp_do _ => {}
  | exp_if0 e1 e2 e3 => fv_te e1 `union` fv_te e2 `union` fv_te e3
  end.

(* free qualifier variables of expressions *)
Fixpoint fv_qe (e : exp) : atoms :=
  match e with
  | exp_int P _ => fv_qq P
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
  | exp_ref_label P _ => fv_qq P
  | exp_deref e1 => fv_qe e1
  | exp_set_ref e1 e2 => fv_qe e1 `union` fv_qe e2
  | exp_upqual P e1 => fv_qq P `union` fv_qe e1
  | exp_check P e1 => fv_qq P `union` fv_qe e1
  | exp_without P e1 => fv_qq P `union` fv_qe e1
  | exp_do _ => {}
  | exp_if0 e1 e2 e3 => fv_qe e1 `union` fv_qe e2 `union` fv_qe e3
  end.

(* free term variables of expressions *)
Fixpoint fv_ee (e : exp) : atoms :=
  match e with
  | exp_int _ _ => {}
  | exp_bvar _ => {}
  | exp_fvar x => {{x}}
  | exp_abs _ _ e1 => fv_ee e1
  | exp_app e1 e2 => fv_ee e1 `union` fv_ee e2
  | exp_tabs _ _ e1 => fv_ee e1
  | exp_tapp e1 _ => fv_ee e1
  | exp_qabs _ _ e1 => fv_ee e1
  | exp_qapp e1 _ => fv_ee e1
  | exp_let e1 e2 => fv_ee e1 `union` fv_ee e2
  | exp_inl _ e1 => fv_ee e1
  | exp_inr _ e1 => fv_ee e1
  | exp_case e1 e2 e3 => fv_ee e1 `union` fv_ee e2 `union` fv_ee e3
  | exp_pair _ e1 e2 => fv_ee e1 `union` fv_ee e2
  | exp_first e1 => fv_ee e1
  | exp_second e1 => fv_ee e1
  | exp_ref _ e1 => fv_ee e1
  | exp_ref_label _ _ => {}
  | exp_deref e1 => fv_ee e1
  | exp_set_ref e1 e2 => fv_ee e1 `union` fv_ee e2
  | exp_upqual _ e1 => fv_ee e1
  | exp_check _ e1 => fv_ee e1
  | exp_without _ e1 => fv_ee e1
  | exp_do _ => {}
  | exp_if0 e1 e2 e3 => fv_ee e1 `union` fv_ee e2 `union` fv_ee e3
  end.

(* ===================== substitution ===================== *)

Fixpoint subst_qq (Z : atom) (R : qua) (Q : qua) : qua :=
  match Q with
  | qua_base b => qua_base b
  | qua_bvar J => qua_bvar J
  | qua_fvar X => if X == Z then R else qua_fvar X
  | qua_meet Q1 Q2 => qua_meet (subst_qq Z R Q1) (subst_qq Z R Q2)
  | qua_join Q1 Q2 => qua_join (subst_qq Z R Q1) (subst_qq Z R Q2)
  | qua_negate Q1 => qua_negate (subst_qq Z R Q1)
  end.

(* substitute a type for a type variable, in types *)
Fixpoint subst_tt (Z : atom) (U : typ) (T : typ) : typ :=
  match T with
  | typ_top => typ_top
  | typ_int => typ_int
  | typ_bvar J => typ_bvar J
  | typ_fvar X => if X == Z then U else typ_fvar X
  | typ_arrow T1 T2 => typ_arrow (subst_tqt Z U T1) (subst_tqt Z U T2)
  | typ_all T1 T2 => typ_all (subst_tt Z U T1) (subst_tqt Z U T2)
  | typ_qall Q T1 => typ_qall Q (subst_tqt Z U T1)
  | typ_sum T1 T2 => typ_sum (subst_tqt Z U T1) (subst_tqt Z U T2)
  | typ_pair T1 T2 => typ_pair (subst_tqt Z U T1) (subst_tqt Z U T2)
  | typ_ref T1 => typ_ref (subst_tqt Z U T1)
  end
with subst_tqt (Z : atom) (U : typ) (T : qtyp) : qtyp :=
  match T with
  | qtyp_qtyp Q T1 => qtyp_qtyp Q (subst_tt Z U T1)
  end.

(* substitute a qualifier for a qualifier variable, in types *)
Fixpoint subst_qt (Z : atom) (R : qua) (T : typ) : typ :=
  match T with
  | typ_top => typ_top
  | typ_int => typ_int
  | typ_bvar J => typ_bvar J
  | typ_fvar X => typ_fvar X
  | typ_arrow T1 T2 => typ_arrow (subst_qqt Z R T1) (subst_qqt Z R T2)
  | typ_all T1 T2 => typ_all (subst_qt Z R T1) (subst_qqt Z R T2)
  | typ_qall Q T1 => typ_qall (subst_qq Z R Q) (subst_qqt Z R T1)
  | typ_sum T1 T2 => typ_sum (subst_qqt Z R T1) (subst_qqt Z R T2)
  | typ_pair T1 T2 => typ_pair (subst_qqt Z R T1) (subst_qqt Z R T2)
  | typ_ref T1 => typ_ref (subst_qqt Z R T1)
  end
with subst_qqt (Z : atom) (R : qua) (T : qtyp) : qtyp :=
  match T with
  | qtyp_qtyp Q T1 => qtyp_qtyp (subst_qq Z R Q) (subst_qt Z R T1)
  end.

Fixpoint subst_te (Z : atom) (U : typ) (e : exp) : exp :=
  match e with
  | exp_int Q i => exp_int Q i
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
  | exp_without P e1 => exp_without P (subst_te Z U e1)
  | exp_do b => exp_do b
  | exp_if0 e1 e2 e3 =>
      exp_if0 (subst_te Z U e1) (subst_te Z U e2) (subst_te Z U e3)
  end.

Fixpoint subst_qe (Z : atom) (R : qua) (e : exp) : exp :=
  match e with
  | exp_int Q i => exp_int (subst_qq Z R Q) i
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
  | exp_without P e1 => exp_without (subst_qq Z R P) (subst_qe Z R e1)
  | exp_do b => exp_do b
  | exp_if0 e1 e2 e3 =>
      exp_if0 (subst_qe Z R e1) (subst_qe Z R e2) (subst_qe Z R e3)
  end.

Fixpoint subst_ee (z : atom) (u : exp) (e : exp) : exp :=
  match e with
  | exp_int Q i => exp_int Q i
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
  | exp_without P e1 => exp_without P (subst_ee z u e1)
  | exp_do b => exp_do b
  | exp_if0 e1 e2 e3 =>
      exp_if0 (subst_ee z u e1) (subst_ee z u e2) (subst_ee z u e3)
  end.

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


Scheme a_typ_ind := Induction for typ Sort Prop
  with a_qtyp_ind := Induction for qtyp Sort Prop.
Combined Scheme a_typ_qtyp_mutind from a_typ_ind, a_qtyp_ind.

Scheme a_type_ind := Induction for type Sort Prop
  with a_qtype_ind := Induction for qtype Sort Prop.
Combined Scheme a_type_qtype_mutind from a_type_ind, a_qtype_ind.

Ltac a_extra := fail.

Ltac a_cross_close :=
  first [ reflexivity | eassumption
        | match goal with
          | [ IH : _ |- _ ] =>
              solve [ eapply IH; [ | eassumption ]; lia ]
          end
        | a_extra ].

Lemma a_cr_qq : forall Q i j V W,
  i <> j -> open_qq_rec i W (open_qq_rec j V Q) = open_qq_rec j V Q ->
  open_qq_rec i W Q = Q.
Proof.
  induction Q; intros i j V W Hij H; simpl in *;
    try (injection H; intros; f_equal; a_cross_close; fail);
    try reflexivity.
  destruct (j == n); destruct (i == n); subst; simpl in *; try congruence.
  destruct (n == n); congruence.
Qed.

Ltac a_extra ::= solve [ eapply a_cr_qq; [ | eassumption ]; lia ].

Ltac a_bvar :=
  repeat (match goal with
    | [ |- context[if ?a == ?b then _ else _] ] => destruct (a == b)
    | [ H : context[if ?a == ?b then _ else _] |- _ ] => destruct (a == b)
    end; simpl in *);
  subst; try congruence.

Ltac a_cr_typ :=
  apply a_typ_qtyp_mutind; intros;
  first [ (simpl; reflexivity)
        | match goal with [ Hh : _ = _ |- _ ] =>
            simpl in *;
            first [ assumption
            | (injection Hh; intros; f_equal; a_cross_close; fail)
            | a_bvar ] end ].

Lemma a_cr_tt_tt :
  (forall T i j V W, i <> j -> open_tt_rec i W (open_tt_rec j V T) = open_tt_rec j V T ->
     open_tt_rec i W T = T) /\
  (forall T i j V W, i <> j -> open_tqt_rec i W (open_tqt_rec j V T) = open_tqt_rec j V T ->
     open_tqt_rec i W T = T).
Proof. a_cr_typ. Qed.

Lemma a_cr_tt_qt :
  (forall T i j V W, i <> j -> open_qt_rec i W (open_tt_rec j V T) = open_tt_rec j V T ->
     open_qt_rec i W T = T) /\
  (forall T i j V W, i <> j -> open_qqt_rec i W (open_tqt_rec j V T) = open_tqt_rec j V T ->
     open_qqt_rec i W T = T).
Proof. a_cr_typ. Qed.

Lemma a_cr_qt_tt :
  (forall T i j V W, i <> j -> open_tt_rec i W (open_qt_rec j V T) = open_qt_rec j V T ->
     open_tt_rec i W T = T) /\
  (forall T i j V W, i <> j -> open_tqt_rec i W (open_qqt_rec j V T) = open_qqt_rec j V T ->
     open_tqt_rec i W T = T).
Proof. a_cr_typ. Qed.

Lemma a_cr_qt_qt :
  (forall T i j V W, i <> j -> open_qt_rec i W (open_qt_rec j V T) = open_qt_rec j V T ->
     open_qt_rec i W T = T) /\
  (forall T i j V W, i <> j -> open_qqt_rec i W (open_qqt_rec j V T) = open_qqt_rec j V T ->
     open_qqt_rec i W T = T).
Proof. a_cr_typ. Qed.

Ltac a_extra ::=
  first [ solve [ eapply a_cr_qq; [ | eassumption ]; lia ]
  | solve [ eapply (proj1 a_cr_tt_tt); [ | eassumption ]; lia ]
  | solve [ eapply (proj2 a_cr_tt_tt); [ | eassumption ]; lia ]
  | solve [ eapply (proj1 a_cr_tt_qt); [ | eassumption ]; lia ]
  | solve [ eapply (proj2 a_cr_tt_qt); [ | eassumption ]; lia ]
  | solve [ eapply (proj1 a_cr_qt_tt); [ | eassumption ]; lia ]
  | solve [ eapply (proj2 a_cr_qt_tt); [ | eassumption ]; lia ]
  | solve [ eapply (proj1 a_cr_qt_qt); [ | eassumption ]; lia ]
  | solve [ eapply (proj2 a_cr_qt_qt); [ | eassumption ]; lia ] ].

Ltac a_cr_exp :=
  let e := fresh "e" in intro e; induction e; intros i j V W Hij Hh; simpl in *;
  first [ reflexivity | assumption
        | (injection Hh; intros; f_equal; a_cross_close; fail) | (a_bvar; fail) ].

Lemma a_cr_ee_te : forall e i j V W, i <> j ->
  open_te_rec i W (open_ee_rec j V e) = open_ee_rec j V e -> open_te_rec i W e = e.
Proof. a_cr_exp. Qed.

Lemma a_cr_ee_qe : forall e i j V W, i <> j ->
  open_qe_rec i W (open_ee_rec j V e) = open_ee_rec j V e -> open_qe_rec i W e = e.
Proof. a_cr_exp. Qed.

Lemma a_cr_te_te : forall e i j V W, i <> j ->
  open_te_rec i W (open_te_rec j V e) = open_te_rec j V e -> open_te_rec i W e = e.
Proof. a_cr_exp. Qed.

Lemma a_cr_te_qe : forall e i j V W, i <> j ->
  open_qe_rec i W (open_te_rec j V e) = open_te_rec j V e -> open_qe_rec i W e = e.
Proof. a_cr_exp. Qed.

Lemma a_cr_qe_te : forall e i j V W, i <> j ->
  open_te_rec i W (open_qe_rec j V e) = open_qe_rec j V e -> open_te_rec i W e = e.
Proof. a_cr_exp. Qed.

Lemma a_cr_qe_qe : forall e i j V W, i <> j ->
  open_qe_rec i W (open_qe_rec j V e) = open_qe_rec j V e -> open_qe_rec i W e = e.
Proof. a_cr_exp. Qed.
Lemma a_cr_ee_ee : forall e i j V W, i <> j ->
  open_ee_rec i W (open_ee_rec j V e) = open_ee_rec j V e -> open_ee_rec i W e = e.
Proof. a_cr_exp. Qed.

Lemma a_cr_te_ee : forall e i j V W, i <> j ->
  open_ee_rec i W (open_te_rec j V e) = open_te_rec j V e -> open_ee_rec i W e = e.
Proof. a_cr_exp. Qed.

Lemma a_cr_qe_ee : forall e i j V W, i <> j ->
  open_ee_rec i W (open_qe_rec j V e) = open_qe_rec j V e -> open_ee_rec i W e = e.
Proof. a_cr_exp. Qed.

Lemma a_qual_open : forall Q, qual Q -> forall k R, open_qq_rec k R Q = Q.
Proof.
  induction 1; intros; simpl; auto; f_equal; auto.
Qed.

Lemma a_type_open_tt :
  (forall T, type T -> forall k U, open_tt_rec k U T = T) /\
  (forall T, qtype T -> forall k U, open_tqt_rec k U T = T).
Proof.
  apply a_type_qtype_mutind; intros; simpl; f_equal; auto.
  - pick fresh X for L. eapply (proj2 a_cr_tt_tt); [ | apply (H0 X ltac:(fsetdec) (S k) U) ]. lia.
  - pick fresh X for L. eapply (proj2 a_cr_qt_tt); [ | apply (H X ltac:(fsetdec) (S k) U) ]. lia.
Qed.

Lemma a_type_open_qt :
  (forall T, type T -> forall k R, open_qt_rec k R T = T) /\
  (forall T, qtype T -> forall k R, open_qqt_rec k R T = T).
Proof.
  apply a_type_qtype_mutind; intros; simpl; f_equal; auto using a_qual_open.
  - pick fresh X for L. eapply (proj2 a_cr_tt_qt); [ | apply (H0 X ltac:(fsetdec) (S k) R) ]. lia.
  - pick fresh X for L. eapply (proj2 a_cr_qt_qt); [ | apply (H X ltac:(fsetdec) (S k) R) ]. lia.
Qed.

Lemma a_type_tt : forall T, type T -> forall k U, open_tt_rec k U T = T.
Proof. exact (proj1 a_type_open_tt). Qed.
Lemma a_qtype_tt : forall T, qtype T -> forall k U, open_tqt_rec k U T = T.
Proof. exact (proj2 a_type_open_tt). Qed.
Lemma a_type_qt : forall T, type T -> forall k R, open_qt_rec k R T = T.
Proof. exact (proj1 a_type_open_qt). Qed.
Lemma a_qtype_qt : forall T, qtype T -> forall k R, open_qqt_rec k R T = T.
Proof. exact (proj2 a_type_open_qt). Qed.
Hint Resolve a_type_tt a_qtype_tt a_type_qt a_qtype_qt a_qual_open : a_db.

Ltac a_binder L :=
  let x := fresh "x" in
  pick fresh x for L;
  match goal with [ IH : _ |- _ ] =>
    first [ solve [ eapply a_cr_ee_te; [ | eapply (IH x); fsetdec ]; lia ]
          | solve [ eapply a_cr_te_te; [ | eapply (IH x); fsetdec ]; lia ]
          | solve [ eapply a_cr_qe_te; [ | eapply (IH x); fsetdec ]; lia ]
          | solve [ eapply a_cr_ee_qe; [ | eapply (IH x); fsetdec ]; lia ]
          | solve [ eapply a_cr_te_qe; [ | eapply (IH x); fsetdec ]; lia ]
          | solve [ eapply a_cr_qe_qe; [ | eapply (IH x); fsetdec ]; lia ]
          | solve [ eapply a_cr_ee_ee; [ | eapply (IH x); fsetdec ]; lia ]
          | solve [ eapply a_cr_te_ee; [ | eapply (IH x); fsetdec ]; lia ]
          | solve [ eapply a_cr_qe_ee; [ | eapply (IH x); fsetdec ]; lia ] ] end.

Lemma a_expr_open_te : forall e, expr e -> forall k T, open_te_rec k T e = e.
Proof.
  induction 1; intros; simpl; f_equal; auto with a_db;
  match goal with [ H : forall x : atom, x `notin` ?L -> _ |- _ ] => a_binder L end.
Qed.

Lemma a_expr_open_qe : forall e, expr e -> forall k R, open_qe_rec k R e = e.
Proof.
  induction 1; intros; simpl; f_equal; auto with a_db;
  match goal with [ H : forall x : atom, x `notin` ?L -> _ |- _ ] => a_binder L end.
Qed.

Lemma a_expr_open_ee : forall e, expr e -> forall k u, open_ee_rec k u e = e.
Proof.
  induction 1; intros; simpl; f_equal; auto with a_db;
  match goal with [ H : forall x : atom, x `notin` ?L -> _ |- _ ] => a_binder L end.
Qed.
Hint Resolve a_expr_open_ee : a_db.

Hint Extern 1 (_ `notin` _) => fsetdec : a_db.

Ltac a_dest :=
  repeat (match goal with
    | [ |- context[if ?a == ?b then _ else _] ] => destruct (a == b)
    end; simpl).

Ltac a_fresh_fv :=
  match goal with
  | [ |- context[if ?a == ?b then _ else _] ] =>
      destruct (a == b); [ exfalso; fsetdec | reflexivity ]
  end.

Lemma a_sqq_fresh : forall Z R Q, Z `notin` fv_qq Q -> subst_qq Z R Q = Q.
Proof.
  induction Q; intros; simpl in *; first [ reflexivity | a_fresh_fv | (f_equal; auto with a_db; fail) ].
Qed.

Lemma a_stt_fresh :
  (forall T Z U, Z `notin` fv_tt T -> subst_tt Z U T = T) /\
  (forall T Z U, Z `notin` fv_tqt T -> subst_tqt Z U T = T).
Proof.
  apply a_typ_qtyp_mutind; intros; simpl in *; first [ reflexivity | a_fresh_fv | (f_equal; auto with a_db; fail) ].
Qed.

Lemma a_sqt_fresh :
  (forall T Z U, Z `notin` fv_qt T -> subst_qt Z U T = T) /\
  (forall T Z U, Z `notin` fv_qqt T -> subst_qqt Z U T = T).
Proof.
  apply a_typ_qtyp_mutind; intros; simpl in *; first [ reflexivity | a_fresh_fv | (f_equal; auto using a_sqq_fresh with a_db; fail) ].
Qed.

Ltac a_leaf :=
  a_dest; first [ reflexivity | (symmetry; auto with a_db; fail) ].

Ltac a_sub_typ :=
  apply a_typ_qtyp_mutind; intros; simpl;
  first [ reflexivity | (f_equal; auto with a_db; fail) | a_leaf ].

Lemma a_sqq_oqq : forall R', qual R' -> forall Q Z k R,
  subst_qq Z R' (open_qq_rec k R Q) = open_qq_rec k (subst_qq Z R' R) (subst_qq Z R' Q).
Proof.
  intros R' H; induction Q; intros; simpl;
  first [ reflexivity | (f_equal; auto with a_db; fail) | a_leaf ].
Qed.
Hint Resolve a_sqq_oqq : a_db.

Lemma a_stt_ott : forall Z U', type U' ->
  (forall T k U, subst_tt Z U' (open_tt_rec k U T) = open_tt_rec k (subst_tt Z U' U) (subst_tt Z U' T)) /\
  (forall T k U, subst_tqt Z U' (open_tqt_rec k U T) = open_tqt_rec k (subst_tt Z U' U) (subst_tqt Z U' T)).
Proof. intros Z U' H. a_sub_typ. Qed.

Lemma a_stt_oqt : forall Z U', type U' ->
  (forall T k R, subst_tt Z U' (open_qt_rec k R T) = open_qt_rec k R (subst_tt Z U' T)) /\
  (forall T k R, subst_tqt Z U' (open_qqt_rec k R T) = open_qqt_rec k R (subst_tqt Z U' T)).
Proof. intros Z U' H. a_sub_typ. Qed.

Lemma a_sqt_oqt : forall Z R', qual R' ->
  (forall T k R, subst_qt Z R' (open_qt_rec k R T) = open_qt_rec k (subst_qq Z R' R) (subst_qt Z R' T)) /\
  (forall T k R, subst_qqt Z R' (open_qqt_rec k R T) = open_qqt_rec k (subst_qq Z R' R) (subst_qqt Z R' T)).
Proof. intros Z U' H. a_sub_typ. Qed.

Lemma a_sqt_ott : forall Z R',
  (forall T k U, subst_qt Z R' (open_tt_rec k U T) = open_tt_rec k (subst_qt Z R' U) (subst_qt Z R' T)) /\
  (forall T k U, subst_qqt Z R' (open_tqt_rec k U T) = open_tqt_rec k (subst_qt Z R' U) (subst_qqt Z R' T)).
Proof. intros Z U'. a_sub_typ. Qed.

Ltac a_leaf2 :=
  a_dest; first [ reflexivity | congruence | (exfalso; fsetdec) ].

Lemma a_intro_qq : forall Q (Z : atom) R k, Z `notin` fv_qq Q ->
  open_qq_rec k R Q = subst_qq Z R (open_qq_rec k (qua_fvar Z) Q).
Proof.
  induction Q; intros; simpl in *;
  first [ reflexivity | (f_equal; auto with a_db; fail) | a_leaf2 ].
Qed.
Hint Resolve a_intro_qq : a_db.

Lemma a_intro_tt :
  (forall T (Z : atom) U k, Z `notin` fv_tt T ->
    open_tt_rec k U T = subst_tt Z U (open_tt_rec k (typ_fvar Z) T)) /\
  (forall T (Z : atom) U k, Z `notin` fv_tqt T ->
    open_tqt_rec k U T = subst_tqt Z U (open_tqt_rec k (typ_fvar Z) T)).
Proof.
  apply a_typ_qtyp_mutind; intros; simpl in *;
  first [ reflexivity | (f_equal; auto with a_db; fail) | a_leaf2 ].
Qed.

Lemma a_intro_qt :
  (forall T (Z : atom) R k, Z `notin` fv_qt T ->
    open_qt_rec k R T = subst_qt Z R (open_qt_rec k (qua_fvar Z) T)) /\
  (forall T (Z : atom) R k, Z `notin` fv_qqt T ->
    open_qqt_rec k R T = subst_qqt Z R (open_qqt_rec k (qua_fvar Z) T)).
Proof.
  apply a_typ_qtyp_mutind; intros; simpl in *;
  first [ reflexivity | (f_equal; auto with a_db; fail) | a_leaf2 ].
Qed.

Lemma a_stt_ott1 : forall Z U', type U' -> forall T k U, subst_tt Z U' (open_tt_rec k U T) = open_tt_rec k (subst_tt Z U' U) (subst_tt Z U' T).
Proof. intros Z U' H; exact (proj1 (a_stt_ott Z U' H)). Qed.
Lemma a_stt_ott2 : forall Z U', type U' -> forall T k U, subst_tqt Z U' (open_tqt_rec k U T) = open_tqt_rec k (subst_tt Z U' U) (subst_tqt Z U' T).
Proof. intros Z U' H; exact (proj2 (a_stt_ott Z U' H)). Qed.
Lemma a_stt_oqt1 : forall Z U', type U' -> forall T k R, subst_tt Z U' (open_qt_rec k R T) = open_qt_rec k R (subst_tt Z U' T).
Proof. intros Z U' H; exact (proj1 (a_stt_oqt Z U' H)). Qed.
Lemma a_stt_oqt2 : forall Z U', type U' -> forall T k R, subst_tqt Z U' (open_qqt_rec k R T) = open_qqt_rec k R (subst_tqt Z U' T).
Proof. intros Z U' H; exact (proj2 (a_stt_oqt Z U' H)). Qed.
Lemma a_sqt_oqt1 : forall Z R', qual R' -> forall T k R, subst_qt Z R' (open_qt_rec k R T) = open_qt_rec k (subst_qq Z R' R) (subst_qt Z R' T).
Proof. intros Z U' H; exact (proj1 (a_sqt_oqt Z U' H)). Qed.
Lemma a_sqt_oqt2 : forall Z R', qual R' -> forall T k R, subst_qqt Z R' (open_qqt_rec k R T) = open_qqt_rec k (subst_qq Z R' R) (subst_qqt Z R' T).
Proof. intros Z U' H; exact (proj2 (a_sqt_oqt Z U' H)). Qed.
Lemma a_sqt_ott1 : forall Z R' T k U, subst_qt Z R' (open_tt_rec k U T) = open_tt_rec k (subst_qt Z R' U) (subst_qt Z R' T).
Proof. intros Z R'; exact (proj1 (a_sqt_ott Z R')). Qed.
Lemma a_sqt_ott2 : forall Z R' T k U, subst_qqt Z R' (open_tqt_rec k U T) = open_tqt_rec k (subst_qt Z R' U) (subst_qqt Z R' T).
Proof. intros Z R'; exact (proj2 (a_sqt_ott Z R')). Qed.
Lemma a_intro_tt1 : forall T (Z : atom) U k, Z `notin` fv_tt T ->
    open_tt_rec k U T = subst_tt Z U (open_tt_rec k (typ_fvar Z) T).
Proof. exact (proj1 a_intro_tt). Qed.
Lemma a_intro_tt2 : forall T (Z : atom) U k, Z `notin` fv_tqt T ->
    open_tqt_rec k U T = subst_tqt Z U (open_tqt_rec k (typ_fvar Z) T).
Proof. exact (proj2 a_intro_tt). Qed.
Lemma a_intro_qt1 : forall T (Z : atom) R k, Z `notin` fv_qt T ->
    open_qt_rec k R T = subst_qt Z R (open_qt_rec k (qua_fvar Z) T).
Proof. exact (proj1 a_intro_qt). Qed.
Lemma a_intro_qt2 : forall T (Z : atom) R k, Z `notin` fv_qqt T ->
    open_qqt_rec k R T = subst_qqt Z R (open_qqt_rec k (qua_fvar Z) T).
Proof. exact (proj2 a_intro_qt). Qed.
Hint Resolve a_stt_ott1 a_stt_ott2 a_stt_oqt1 a_stt_oqt2 a_sqt_oqt1 a_sqt_oqt2 a_sqt_ott1 a_sqt_ott2
  a_intro_tt1 a_intro_tt2 a_intro_qt1 a_intro_qt2 a_expr_open_te a_expr_open_qe : a_db.

(* ---- expressions ---- *)

Ltac a_exp_tac e :=
  induction e; intros; simpl in *;
  first [ reflexivity | (f_equal; auto with a_db; fail) | a_leaf ].

Lemma a_see_oee : forall z u, expr u -> forall e k e',
  subst_ee z u (open_ee_rec k e' e) = open_ee_rec k (subst_ee z u e') (subst_ee z u e).
Proof. intros z u H e; a_exp_tac e. Qed.

Lemma a_see_ote : forall z u, expr u -> forall e k T,
  subst_ee z u (open_te_rec k T e) = open_te_rec k T (subst_ee z u e).
Proof. intros z u H e; a_exp_tac e. Qed.

Lemma a_see_oqe : forall z u, expr u -> forall e k R,
  subst_ee z u (open_qe_rec k R e) = open_qe_rec k R (subst_ee z u e).
Proof. intros z u H e; a_exp_tac e. Qed.

Lemma a_ste_oee : forall Z U e k e',
  subst_te Z U (open_ee_rec k e' e) = open_ee_rec k (subst_te Z U e') (subst_te Z U e).
Proof. intros Z U e; a_exp_tac e. Qed.

Lemma a_ste_ote : forall Z U, type U -> forall e k T,
  subst_te Z U (open_te_rec k T e) = open_te_rec k (subst_tt Z U T) (subst_te Z U e).
Proof. intros Z U H e; a_exp_tac e. Qed.

Lemma a_ste_oqe : forall Z U, type U -> forall e k R,
  subst_te Z U (open_qe_rec k R e) = open_qe_rec k R (subst_te Z U e).
Proof. intros Z U H e; a_exp_tac e. Qed.

Lemma a_sqe_oee : forall Z R' e k e',
  subst_qe Z R' (open_ee_rec k e' e) = open_ee_rec k (subst_qe Z R' e') (subst_qe Z R' e).
Proof. intros Z U e; a_exp_tac e. Qed.

Lemma a_sqe_ote : forall Z R' e k T,
  subst_qe Z R' (open_te_rec k T e) = open_te_rec k (subst_qt Z R' T) (subst_qe Z R' e).
Proof. intros Z U e; a_exp_tac e. Qed.

Lemma a_sqe_oqe : forall Z R', qual R' -> forall e k R,
  subst_qe Z R' (open_qe_rec k R e) = open_qe_rec k (subst_qq Z R' R) (subst_qe Z R' e).
Proof. intros Z U H e; a_exp_tac e. Qed.

Ltac a_exp_tac2 e :=
  induction e; intros; simpl in *;
  first [ reflexivity | (f_equal; auto with a_db; fail) | a_leaf2 ].

Lemma a_intro_ee : forall e (x : atom) u k, x `notin` fv_ee e ->
  open_ee_rec k u e = subst_ee x u (open_ee_rec k (exp_fvar x) e).
Proof. intros e; a_exp_tac2 e. Qed.

Lemma a_intro_te : forall e (Z : atom) U k, Z `notin` fv_te e ->
  open_te_rec k U e = subst_te Z U (open_te_rec k (typ_fvar Z) e).
Proof. intros e; a_exp_tac2 e. Qed.

Lemma a_intro_qe : forall e (Z : atom) R k, Z `notin` fv_qe e ->
  open_qe_rec k R e = subst_qe Z R (open_qe_rec k (qua_fvar Z) e).
Proof. intros e; a_exp_tac2 e. Qed.

(* ================= the specified lemmas ================= *)

Lemma subst_tqt_open_tqt : forall Z U' T U,
  type U' ->
  subst_tqt Z U' (open_tqt T U) = open_tqt (subst_tqt Z U' T) (subst_tt Z U' U).
Proof. intros; apply a_stt_ott2; auto. Qed.

Lemma subst_tqt_open_qqt : forall Z U' T (R : qua),
  type U' ->
  subst_tqt Z U' (open_qqt T R) = open_qqt (subst_tqt Z U' T) R.
Proof. intros; apply a_stt_oqt2; auto. Qed.

Lemma subst_qqt_open_qqt : forall Z R' T (R : qua),
  qual R' ->
  subst_qqt Z R' (open_qqt T R) = open_qqt (subst_qqt Z R' T) (subst_qq Z R' R).
Proof. intros; apply a_sqt_oqt2; auto. Qed.

Lemma subst_qqt_open_tqt : forall Z R' T U,
  qual R' ->
  subst_qqt Z R' (open_tqt T U) = open_tqt (subst_qqt Z R' T) (subst_qt Z R' U).
Proof. intros; apply a_sqt_ott2; auto. Qed.

Lemma subst_tqt_intro : forall (Z : atom) T U,
  Z `notin` fv_tqt T ->
  type U ->
  open_tqt T U = subst_tqt Z U (open_tqt T (typ_fvar Z)).
Proof. intros; apply a_intro_tt2; auto. Qed.

Lemma subst_qqt_intro : forall (Z : atom) T (R : qua),
  Z `notin` fv_qqt T ->
  qual R ->
  open_qqt T R = subst_qqt Z R (open_qqt T (qua_fvar Z)).
Proof. intros; apply a_intro_qt2; auto. Qed.

(* ---- freshness: substituting a variable that does not occur is the identity ---- *)

Lemma subst_qq_fresh : forall Z R Q, Z `notin` fv_qq Q -> subst_qq Z R Q = Q.
Proof. intros; apply a_sqq_fresh; auto. Qed.

Lemma subst_tt_fresh : forall Z U T, Z `notin` fv_tt T -> subst_tt Z U T = T.
Proof. intros; apply (proj1 a_stt_fresh); auto. Qed.

Lemma subst_tqt_fresh : forall Z U T, Z `notin` fv_tqt T -> subst_tqt Z U T = T.
Proof. intros; apply (proj2 a_stt_fresh); auto. Qed.

Lemma subst_qt_fresh : forall Z R T, Z `notin` fv_qt T -> subst_qt Z R T = T.
Proof. intros; apply (proj1 a_sqt_fresh); auto. Qed.

Lemma subst_qqt_fresh : forall Z R T, Z `notin` fv_qqt T -> subst_qqt Z R T = T.
Proof. intros; apply (proj2 a_sqt_fresh); auto. Qed.

(* a closed (concretizable) qualifier has no variables *)
Lemma concretize_fv_qq : forall Q b, concretize Q = Some b -> fv_qq Q [=] {}.
Proof.
  induction Q as [b|n|X|Q1 IHQ1 Q2 IHQ2|Q1 IHQ1 Q2 IHQ2|Q1 IHQ1]; intros bb H; simpl in H; try discriminate; try (simpl; fsetdec);
  simpl; try (
  destruct (concretize Q1) eqn:E1; destruct (concretize Q2) eqn:E2; try discriminate;
    pose proof (IHQ1 _ eq_refl); pose proof (IHQ2 _ eq_refl); fsetdec).
  destruct (concretize Q1) eqn:E1; try discriminate; pose proof (IHQ1 _ eq_refl); fsetdec.
Qed.

Lemma concretize_subst_qq : forall Z R Q b,
  concretize Q = Some b -> subst_qq Z R Q = Q.
Proof.
  intros. apply subst_qq_fresh. apply concretize_fv_qq in H. fsetdec.
Qed.

Lemma concretize_qual : forall Q b, concretize Q = Some b -> qual Q.
Proof.
  induction Q as [b|n|X|Q1 IHQ1 Q2 IHQ2|Q1 IHQ1 Q2 IHQ2|Q1 IHQ1]; intros bb H; simpl in H; try discriminate.
  - constructor.
  - destruct (concretize Q1) eqn:E1; destruct (concretize Q2) eqn:E2; try discriminate;
       constructor; [ apply (IHQ1 _ eq_refl) | apply (IHQ2 _ eq_refl) ].
  - destruct (concretize Q1) eqn:E1; destruct (concretize Q2) eqn:E2; try discriminate;
       constructor; [ apply (IHQ1 _ eq_refl) | apply (IHQ2 _ eq_refl) ].
  - destruct (concretize Q1) eqn:E1; try discriminate; constructor; apply (IHQ1 _ eq_refl).
Qed.

(* ---- the same for expressions ---- *)

Lemma subst_ee_open_ee : forall z u e1 e2,
  expr u ->
  subst_ee z u (open_ee e1 e2) = open_ee (subst_ee z u e1) (subst_ee z u e2).
Proof. intros; apply a_see_oee; auto. Qed.

Lemma subst_ee_open_te : forall z u e T,
  expr u ->
  subst_ee z u (open_te e T) = open_te (subst_ee z u e) T.
Proof. intros; apply a_see_ote; auto. Qed.

Lemma subst_ee_open_qe : forall z u e (R : qua),
  expr u ->
  subst_ee z u (open_qe e R) = open_qe (subst_ee z u e) R.
Proof. intros; apply a_see_oqe; auto. Qed.

Lemma subst_te_open_ee : forall Z U e1 e2,
  type U ->
  subst_te Z U (open_ee e1 e2) = open_ee (subst_te Z U e1) (subst_te Z U e2).
Proof. intros; apply a_ste_oee; auto. Qed.

Lemma subst_te_open_te : forall Z U e T,
  type U ->
  subst_te Z U (open_te e T) = open_te (subst_te Z U e) (subst_tt Z U T).
Proof. intros; apply a_ste_ote; auto. Qed.

Lemma subst_te_open_qe : forall Z U e (R : qua),
  type U ->
  subst_te Z U (open_qe e R) = open_qe (subst_te Z U e) R.
Proof. intros; apply a_ste_oqe; auto. Qed.

Lemma subst_qe_open_ee : forall Z R' e1 e2,
  qual R' ->
  subst_qe Z R' (open_ee e1 e2) = open_ee (subst_qe Z R' e1) (subst_qe Z R' e2).
Proof. intros; apply a_sqe_oee; auto. Qed.

Lemma subst_qe_open_te : forall Z R' e T,
  qual R' ->
  subst_qe Z R' (open_te e T) = open_te (subst_qe Z R' e) (subst_qt Z R' T).
Proof. intros; apply a_sqe_ote; auto. Qed.

Lemma subst_qe_open_qe : forall Z R' e (R : qua),
  qual R' ->
  subst_qe Z R' (open_qe e R) = open_qe (subst_qe Z R' e) (subst_qq Z R' R).
Proof. intros; apply a_sqe_oqe; auto. Qed.

Lemma subst_ee_intro : forall (x : atom) e u,
  x `notin` fv_ee e ->
  expr u ->
  open_ee e u = subst_ee x u (open_ee e (exp_fvar x)).
Proof. intros; apply a_intro_ee; auto. Qed.

Lemma subst_te_intro : forall (Z : atom) e U,
  Z `notin` fv_te e ->
  type U ->
  open_te e U = subst_te Z U (open_te e (typ_fvar Z)).
Proof. intros; apply a_intro_te; auto. Qed.

Lemma subst_qe_intro : forall (Z : atom) e (R : qua),
  Z `notin` fv_qe e ->
  qual R ->
  open_qe e R = subst_qe Z R (open_qe e (qua_fvar Z)).
Proof. intros; apply a_intro_qe; auto. Qed.

(* ---- values are locally closed ---- *)

Lemma value_expr : forall v, value v -> expr v.
Proof.
  induction 1; try assumption; constructor; assumption.
Qed.


(* ========== Segment B1: environments and well-formedness ========== *)

Scheme b1_wf_typ_ind := Induction for wf_typ Sort Prop
  with b1_wf_qtyp_ind := Induction for wf_qtyp Sort Prop.
Combined Scheme b1_wf_mutind from b1_wf_typ_ind, b1_wf_qtyp_ind.

Lemma wf_env_uniq : forall E, wf_env E -> uniq E.
Proof.
  induction 1; auto using uniq_push; constructor.
Qed.

(* well formed implies locally closed *)
Lemma wf_qua_lc : forall E Q, wf_qua E Q -> qual Q.
Proof.
  induction 1; constructor; auto.
Qed.

Lemma b1_wf_lc : (forall E T, wf_typ E T -> type T) /\ (forall E T, wf_qtyp E T -> qtype T).
Proof.
  apply (b1_wf_mutind (fun E T _ => type T) (fun E T _ => qtype T)); intros;
    try (constructor; auto; fail).
  - eapply type_all; eauto.
  - eapply type_qall; eauto using wf_qua_lc.
  - constructor; eauto using wf_qua_lc.
Qed.

Lemma wf_typ_lc : forall E T, wf_typ E T -> type T.
Proof. exact (proj1 b1_wf_lc). Qed.
Lemma wf_qtyp_lc : forall E T, wf_qtyp E T -> qtype T.
Proof. exact (proj2 b1_wf_lc). Qed.

(* well-formedness only depends on which variables are bound as sub/qua *)
Definition env_kinds (E1 E2 : env) : Prop :=
  (forall x U, binds x (bind_sub U) E1 -> exists U', binds x (bind_sub U') E2) /\
  (forall x Q, binds x (bind_qua Q) E1 -> exists Q', binds x (bind_qua Q') E2).

Lemma wf_qua_kinds : forall E1 E2 Q, env_kinds E1 E2 -> wf_qua E1 Q -> wf_qua E2 Q.
Proof.
  intros E1 E2 Q [_ Hk] H. induction H; try (constructor; auto; fail).
  destruct (Hk _ _ H) as [Q' ?]. econstructor; eauto.
Qed.

Lemma env_kinds_cons : forall E1 E2 x b,
  env_kinds E1 E2 -> env_kinds (x ~ b ++ E1) (x ~ b ++ E2).
Proof.
  intros E1 E2 x b [H1 H2]. split; intros y U Hb.
  - rewrite binds_app_iff in Hb. destruct Hb as [Hb | Hb].
    + rewrite binds_one_iff in Hb. destruct Hb as [-> <-].
      eexists. apply binds_app_2. apply binds_one_iff. auto.
    + destruct (H1 _ _ Hb) as [U' ?]. exists U'. apply binds_app_3. auto.
  - rewrite binds_app_iff in Hb. destruct Hb as [Hb | Hb].
    + rewrite binds_one_iff in Hb. destruct Hb as [-> <-].
      eexists. apply binds_app_2. apply binds_one_iff. auto.
    + destruct (H2 _ _ Hb) as [U' ?]. exists U'. apply binds_app_3. auto.
Qed.

Lemma b1_wf_kinds :
  (forall E1 T, wf_typ E1 T -> forall E2, env_kinds E1 E2 -> wf_typ E2 T) /\
  (forall E1 T, wf_qtyp E1 T -> forall E2, env_kinds E1 E2 -> wf_qtyp E2 T).
Proof.
  apply (b1_wf_mutind
    (fun E1 T _ => forall E2, env_kinds E1 E2 -> wf_typ E2 T)
    (fun E1 T _ => forall E2, env_kinds E1 E2 -> wf_qtyp E2 T)).
  - intros; constructor.
  - intros; constructor.
  - intros U E X b E2 Hk. destruct Hk as [Hk _].
    destruct (Hk _ _ b) as [U' ?]. econstructor; eauto.
  - intros; constructor; eauto.
  - intros L E T1 T2 w IH1 w2 IH2 E2 Hk.
    apply wf_typ_all with (L := L); eauto.
    intros. apply IH2; auto. apply env_kinds_cons; auto.
  - intros L E T1 T2 w w2 IH2 E2 Hk.
    apply wf_typ_qall with (L := L); eauto using wf_qua_kinds.
    intros. apply IH2; auto. apply env_kinds_cons; auto.
  - intros; constructor; eauto.
  - intros; constructor; eauto.
  - intros; constructor; eauto using wf_qua_kinds.
Qed.

Lemma wf_typ_kinds : forall E1 E2 T, env_kinds E1 E2 -> wf_typ E1 T -> wf_typ E2 T.
Proof. intros. eapply (proj1 b1_wf_kinds); eauto. Qed.
Lemma wf_qtyp_kinds : forall E1 E2 T, env_kinds E1 E2 -> wf_qtyp E1 T -> wf_qtyp E2 T.
Proof. intros. eapply (proj2 b1_wf_kinds); eauto. Qed.

Lemma b1_binds_mid : forall (x : atom) (a : binding) F y b E,
  binds x a (F ++ y ~ b ++ E) ->
  binds x a F \/ (x = y /\ a = b) \/ binds x a E.
Proof.
  intros. rewrite binds_app_iff in H. destruct H; auto.
  rewrite binds_app_iff in H. destruct H.
  - rewrite binds_one_iff in H. auto.
  - auto.
Qed.

Lemma env_kinds_weaken : forall G F E, env_kinds (G ++ E) (G ++ F ++ E).
Proof.
  intros. split; intros; eexists; apply binds_weaken; eauto.
Qed.
Ltac b1_kinds_tac :=
  match goal with
  | Hb : binds ?x _ (?G ++ ?Z ~ _ ++ ?E) |- _ =>
    apply b1_binds_mid in Hb; destruct Hb as [Hb | [[-> Heq] | Hb]];
    [ eexists; apply binds_app_2; eauto
    | try discriminate; first [ injection Heq as Heq'; subst | idtac ]; eexists;
      apply binds_app_3; apply binds_app_2; apply binds_one_iff; split; reflexivity
    | eexists; apply binds_app_3; apply binds_app_3; eauto ]
  end.

Lemma env_kinds_narrow_sub : forall G Z Q P E,
  env_kinds (G ++ Z ~ bind_sub Q ++ E) (G ++ Z ~ bind_sub P ++ E).
Proof.
  intros. split; intros x U Hb; b1_kinds_tac.
Qed.
Lemma env_kinds_narrow_qua : forall G Z Q P E,
  env_kinds (G ++ Z ~ bind_qua Q ++ E) (G ++ Z ~ bind_qua P ++ E).
Proof.
  intros. split; intros x U Hb; b1_kinds_tac.
Qed.
Lemma env_kinds_strengthen : forall G x V E,
  env_kinds (G ++ x ~ bind_typ V ++ E) (G ++ E).
Proof.
  intros. split; intros y U Hb; apply b1_binds_mid in Hb;
    destruct Hb as [Hb | [[-> Heq] | Hb]]; try discriminate;
    eexists; first [ (apply binds_app_2; eauto; fail) | (apply binds_app_3; eauto) ].
Qed.

(* convenient corollaries *)
Lemma wf_qua_weaken : forall G F E Q, wf_qua (G ++ E) Q -> wf_qua (G ++ F ++ E) Q.
Proof. intros. eapply wf_qua_kinds; eauto using env_kinds_weaken. Qed.
Lemma wf_typ_weaken : forall G F E T, wf_typ (G ++ E) T -> wf_typ (G ++ F ++ E) T.
Proof. intros. eapply wf_typ_kinds; eauto using env_kinds_weaken. Qed.
Lemma wf_qtyp_weaken : forall G F E T, wf_qtyp (G ++ E) T -> wf_qtyp (G ++ F ++ E) T.
Proof. intros. eapply wf_qtyp_kinds; eauto using env_kinds_weaken. Qed.

(* free variables of opened terms contain those of the original *)
Scheme b1_typ_ind := Induction for typ Sort Prop
  with b1_qtyp_ind := Induction for qtyp Sort Prop.
Combined Scheme b1_typ_mutind from b1_typ_ind, b1_qtyp_ind.

Ltac b1_inst_ihs K U :=
  repeat match goal with
  | H : forall (K0 : nat) (U0 : _), _ /\ _ |- _ =>
    let H1 := fresh "IH" in let H2 := fresh "IH" in
    pose proof (H K U) as H1; pose proof (H (S K) U) as H2; clear H
  end;
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  end.

Lemma b1_fv_open_tt :
  (forall T K U, fv_tt T [<=] fv_tt (open_tt_rec K U T) /\ fv_qt T [<=] fv_qt (open_tt_rec K U T)) /\
  (forall T K U, fv_tqt T [<=] fv_tqt (open_tqt_rec K U T) /\ fv_qqt T [<=] fv_qqt (open_tqt_rec K U T)).
Proof.
  apply b1_typ_mutind; intros; simpl; try (b1_inst_ihs K U; split; fsetdec; fail).
Qed.

Lemma b1_fv_open_qq : forall Q K R, fv_qq Q [<=] fv_qq (open_qq_rec K R Q).
Proof.
  induction Q; intros; simpl; try fsetdec.
  - pose proof (IHQ1 K R); pose proof (IHQ2 K R); fsetdec.
  - pose proof (IHQ1 K R); pose proof (IHQ2 K R); fsetdec.
  - pose proof (IHQ K R); fsetdec.
Qed.

Lemma b1_fv_open_qt :
  (forall T K U, fv_tt T [<=] fv_tt (open_qt_rec K U T) /\ fv_qt T [<=] fv_qt (open_qt_rec K U T)) /\
  (forall T K U, fv_tqt T [<=] fv_tqt (open_qqt_rec K U T) /\ fv_qqt T [<=] fv_qqt (open_qqt_rec K U T)).
Proof.
  apply b1_typ_mutind; intros; simpl; try (b1_inst_ihs K U; split; fsetdec; fail);
    b1_inst_ihs K U; match goal with |- context [open_qq_rec _ _ ?q] => pose proof (b1_fv_open_qq q K U) end;
    split; fsetdec.
Qed.

(* free variables of wf things are bound *)
Lemma wf_qua_fv : forall E Q, wf_qua E Q -> fv_qq Q [<=] dom E.
Proof.
  induction 1; simpl; try fsetdec.
  pose proof (binds_In _ _ _ _ H). fsetdec.
Qed.

Lemma b1_wf_fv :
  (forall E T, wf_typ E T -> fv_tt T [<=] dom E /\ fv_qt T [<=] dom E) /\
  (forall E T, wf_qtyp E T -> fv_tqt T [<=] dom E /\ fv_qqt T [<=] dom E).
Proof.
  apply (b1_wf_mutind
    (fun E T _ => fv_tt T [<=] dom E /\ fv_qt T [<=] dom E)
    (fun E T _ => fv_tqt T [<=] dom E /\ fv_qqt T [<=] dom E)); intros; simpl;
    try (repeat match goal with H : _ /\ _ |- _ => destruct H end; split; fsetdec; fail).
  - pose proof (binds_In _ _ _ _ b). split; fsetdec.
  - destruct H as [H1 H1'].
    pick fresh X for (L `union` fv_tqt T2 `union` fv_qqt T2).
    destruct (H0 X ltac:(fsetdec)) as [h1 h2].
    pose proof (proj2 b1_fv_open_tt T2 0 (typ_fvar X)) as [h3 h4].
    unfold open_tqt in *. simpl in *.
    split; fsetdec.
  - pose proof (wf_qua_fv _ _ w).
    pick fresh X for (L `union` fv_tqt T2 `union` fv_qqt T2).
    destruct (H X ltac:(fsetdec)) as [h1 h2].
    pose proof (proj2 b1_fv_open_qt T2 0 (qua_fvar X)) as [h3 h4].
    unfold open_qqt in *. simpl in *.
    split; fsetdec.
  - pose proof (wf_qua_fv _ _ w). destruct H. split; fsetdec.
Qed.

Lemma wf_typ_fv : forall E T, wf_typ E T -> fv_tt T [<=] dom E /\ fv_qt T [<=] dom E.
Proof. exact (proj1 b1_wf_fv). Qed.
Lemma wf_qtyp_fv : forall E T, wf_qtyp E T -> fv_tqt T [<=] dom E /\ fv_qqt T [<=] dom E.
Proof. exact (proj2 b1_wf_fv). Qed.

(* wf_env facts *)
Lemma wf_env_split : forall G E, wf_env (G ++ E) -> wf_env E.
Proof.
  induction G as [|[x b] G IH]; simpl; auto.
  intros E H. destruct b; inversion H; subst; apply IH; auto.
Qed.

Ltac b1_env_case IH ctor wfk kinds :=
  apply ctor;
  [ apply IH; assumption
  | eapply wfk; [ apply kinds | assumption ]
  | repeat rewrite dom_app in *; simpl in *; fsetdec ].

Lemma wf_env_narrow_sub : forall G Z Q P E,
  wf_env (G ++ Z ~ bind_sub Q ++ E) -> wf_typ E P ->
  wf_env (G ++ Z ~ bind_sub P ++ E).
Proof.
  induction G as [|[x b] G IH]; simpl; intros Z Q P E H HP.
  - inversion H; subst. apply wf_env_sub; assumption.
  - destruct b; inversion H; subst.
    + b1_env_case (IH Z Q P E) wf_env_sub wf_typ_kinds (env_kinds_narrow_sub G Z Q P E).
    + b1_env_case (IH Z Q P E) wf_env_typ wf_qtyp_kinds (env_kinds_narrow_sub G Z Q P E).
    + b1_env_case (IH Z Q P E) wf_env_qua wf_qua_kinds (env_kinds_narrow_sub G Z Q P E).
Qed.

Lemma wf_env_narrow_qua : forall G Z Q P E,
  wf_env (G ++ Z ~ bind_qua Q ++ E) -> wf_qua E P ->
  wf_env (G ++ Z ~ bind_qua P ++ E).
Proof.
  induction G as [|[x b] G IH]; simpl; intros Z Q P E H HP.
  - inversion H; subst. apply wf_env_qua; assumption.
  - destruct b; inversion H; subst.
    + b1_env_case (IH Z Q P E) wf_env_sub wf_typ_kinds (env_kinds_narrow_qua G Z Q P E).
    + b1_env_case (IH Z Q P E) wf_env_typ wf_qtyp_kinds (env_kinds_narrow_qua G Z Q P E).
    + b1_env_case (IH Z Q P E) wf_env_qua wf_qua_kinds (env_kinds_narrow_qua G Z Q P E).
Qed.

Lemma wf_env_strengthen : forall G x V E,
  wf_env (G ++ x ~ bind_typ V ++ E) -> wf_env (G ++ E).
Proof.
  induction G as [|[y b] G IH]; simpl; intros x V E H.
  - inversion H; subst; assumption.
  - destruct b; inversion H; subst.
    + b1_env_case (IH x V E) wf_env_sub wf_typ_kinds (env_kinds_strengthen G x V E).
    + b1_env_case (IH x V E) wf_env_typ wf_qtyp_kinds (env_kinds_strengthen G x V E).
    + b1_env_case (IH x V E) wf_env_qua wf_qua_kinds (env_kinds_strengthen G x V E).
Qed.

Lemma b1_binds_cons : forall (x : atom) (a : binding) y b E,
  binds x a (y ~ b ++ E) -> (x = y /\ a = b) \/ binds x a E.
Proof.
  intros. rewrite binds_app_iff in H. destruct H; auto.
  rewrite binds_one_iff in H. auto.
Qed.

Lemma b1_wf_qua_cons : forall E x b Q, wf_qua E Q -> wf_qua (x ~ b ++ E) Q.
Proof. intros. apply (wf_qua_weaken nil (x ~ b) E). auto. Qed.
Lemma b1_wf_typ_cons : forall E x b T, wf_typ E T -> wf_typ (x ~ b ++ E) T.
Proof. intros. apply (wf_typ_weaken nil (x ~ b) E). auto. Qed.
Lemma b1_wf_qtyp_cons : forall E x b T, wf_qtyp E T -> wf_qtyp (x ~ b ++ E) T.
Proof. intros. apply (wf_qtyp_weaken nil (x ~ b) E). auto. Qed.

Lemma binds_typ_wf : forall E x T,
  wf_env E -> binds x (bind_typ T) E -> wf_qtyp E T.
Proof.
  induction 1; intros Hb.
  - inversion Hb.
  - apply b1_binds_cons in Hb. destruct Hb as [[-> Heq] | Hb]; [discriminate|].
    apply b1_wf_qtyp_cons. auto.
  - apply b1_binds_cons in Hb. destruct Hb as [[-> Heq] | Hb].
    + injection Heq as <-. apply b1_wf_qtyp_cons. auto.
    + apply b1_wf_qtyp_cons. auto.
  - apply b1_binds_cons in Hb. destruct Hb as [[-> Heq] | Hb]; [discriminate|].
    apply b1_wf_qtyp_cons. auto.
Qed.

Lemma binds_sub_wf : forall E X U,
  wf_env E -> binds X (bind_sub U) E -> wf_typ E U.
Proof.
  induction 1; intros Hb.
  - inversion Hb.
  - apply b1_binds_cons in Hb. destruct Hb as [[-> Heq] | Hb].
    + injection Heq as <-. apply b1_wf_typ_cons. auto.
    + apply b1_wf_typ_cons. auto.
  - apply b1_binds_cons in Hb. destruct Hb as [[-> Heq] | Hb]; [discriminate|].
    apply b1_wf_typ_cons. auto.
  - apply b1_binds_cons in Hb. destruct Hb as [[-> Heq] | Hb]; [discriminate|].
    apply b1_wf_typ_cons. auto.
Qed.

Lemma binds_qua_wf : forall E X Q,
  wf_env E -> binds X (bind_qua Q) E -> wf_qua E Q.
Proof.
  induction 1; intros Hb.
  - inversion Hb.
  - apply b1_binds_cons in Hb. destruct Hb as [[-> Heq] | Hb]; [discriminate|].
    apply b1_wf_qua_cons. auto.
  - apply b1_binds_cons in Hb. destruct Hb as [[-> Heq] | Hb]; [discriminate|].
    apply b1_wf_qua_cons. auto.
  - apply b1_binds_cons in Hb. destruct Hb as [[-> Heq] | Hb].
    + injection Heq as <-. apply b1_wf_qua_cons. auto.
    + apply b1_wf_qua_cons. auto.
Qed.

(* wf under substitution *)
Lemma b1_subst_tt_var : forall (X Z : atom) U, X <> Z -> subst_tt Z U (typ_fvar X) = typ_fvar X.
Proof. intros. simpl. destruct (X == Z); [congruence | reflexivity]. Qed.

Lemma b1_subst_qq_var : forall (X Z : atom) R, X <> Z -> subst_qq Z R (qua_fvar X) = qua_fvar X.
Proof. intros. simpl. destruct (X == Z); [congruence | reflexivity]. Qed.

Lemma b1_wf_qua_subst_qb : forall F X R E Q R',
  wf_qua (F ++ X ~ bind_qua R ++ E) Q -> wf_qua E R' ->
  wf_qua (map (subst_qb X R') F ++ E) (subst_qq X R' Q).
Proof.
  intros F X R E Q R' Hw HR.
  remember (F ++ X ~ bind_qua R ++ E) as E0 eqn:HE. revert F HE.
  induction Hw; intros F HE; subst; simpl; try (constructor; eauto; fail).
  - destruct (X0 == X).
    + exact (wf_qua_weaken nil _ _ _ HR).
    + apply b1_binds_mid in H. destruct H as [H | [[? ?] | H]].
      * eapply wf_qua_fvar. apply binds_app_2.
        exact (binds_map_2 _ _ (subst_qb X R') X0 (bind_qua R0) F H).
      * congruence.
      * eapply wf_qua_fvar. apply binds_app_3. exact H.
Qed.

Lemma b1_wf_qua_subst_tb : forall F X V E Q T',
  wf_qua (F ++ X ~ bind_sub V ++ E) Q ->
  wf_qua (map (subst_tb X T') F ++ E) Q.
Proof.
  intros F X V E Q T' Hw.
  remember (F ++ X ~ bind_sub V ++ E) as E0 eqn:HE. revert F HE.
  induction Hw; intros F HE; subst; try (constructor; eauto; fail).
  apply b1_binds_mid in H. destruct H as [H | [[? ?] | H]].
  - eapply wf_qua_fvar. apply binds_app_2.
    exact (binds_map_2 _ _ (subst_tb X T') X0 (bind_qua R) F H).
  - discriminate.
  - eapply wf_qua_fvar. apply binds_app_3. exact H.
Qed.

Lemma wf_qua_subst_qb : forall F X R E Q R',
  uniq (F ++ X ~ bind_qua R ++ E) ->
  wf_qua (F ++ X ~ bind_qua R ++ E) Q -> wf_qua E R' ->
  wf_qua (map (subst_qb X R') F ++ E) (subst_qq X R' Q).
Proof. intros. eapply b1_wf_qua_subst_qb; eauto. Qed.

Lemma wf_qua_subst_tb : forall F X V E Q T',
  uniq (F ++ X ~ bind_sub V ++ E) ->
  wf_qua (F ++ X ~ bind_sub V ++ E) Q -> wf_typ E T' ->
  wf_qua (map (subst_tb X T') F ++ E) Q.
Proof. intros. eapply b1_wf_qua_subst_tb; eauto. Qed.

Lemma b1_wf_subst_qb : forall X R E R', wf_qua E R' ->
  (forall E0 T, wf_typ E0 T -> forall F, E0 = F ++ X ~ bind_qua R ++ E ->
     wf_typ (map (subst_qb X R') F ++ E) (subst_qt X R' T)) /\
  (forall E0 T, wf_qtyp E0 T -> forall F, E0 = F ++ X ~ bind_qua R ++ E ->
     wf_qtyp (map (subst_qb X R') F ++ E) (subst_qqt X R' T)).
Proof.
  intros X R E R' HR.
  pose proof (wf_qua_lc _ _ HR) as HRq.
  apply (b1_wf_mutind
    (fun E0 T _ => forall F, E0 = F ++ X ~ bind_qua R ++ E ->
       wf_typ (map (subst_qb X R') F ++ E) (subst_qt X R' T))
    (fun E0 T _ => forall F, E0 = F ++ X ~ bind_qua R ++ E ->
       wf_qtyp (map (subst_qb X R') F ++ E) (subst_qqt X R' T))).
  - intros; simpl; constructor.
  - intros; simpl; constructor.
  - intros U E0 Y b F HE; subst; simpl.
    apply b1_binds_mid in b. destruct b as [b | [[? ?] | b]].
    + eapply wf_typ_var. apply binds_app_2.
      exact (binds_map_2 _ _ (subst_qb X R') Y (bind_sub U) F b).
    + discriminate.
    + eapply wf_typ_var. apply binds_app_3. exact b.
  - intros E0 T1 T2 w1 IH1 w2 IH2 F HE; subst; simpl. constructor; auto.
  - intros L E0 T1 T2 w1 IH1 w2 IH2 F HE; subst; simpl.
    apply wf_typ_all with (L := L).
    + auto.
    + intros Y HY.
      pose proof (IH2 Y HY (Y ~ bind_sub T1 ++ F) eq_refl) as H.
      rewrite subst_qqt_open_tqt in H by exact HRq.
      exact H.
  - intros L E0 T1 T2 w1 w2 IH2 F HE; subst; simpl.
    apply wf_typ_qall with (L := L `union` {{X}}).
    + eapply b1_wf_qua_subst_qb; eauto.
    + intros Y HY.
      pose proof (IH2 Y ltac:(fsetdec) (Y ~ bind_qua T1 ++ F) eq_refl) as H.
      rewrite subst_qqt_open_qqt in H by exact HRq.
      rewrite b1_subst_qq_var in H by fsetdec.
      exact H.
  - intros E0 T1 T2 w1 IH1 w2 IH2 F HE; subst; simpl. constructor; auto.
  - intros E0 T1 T2 w1 IH1 w2 IH2 F HE; subst; simpl. constructor; auto.
  - intros E0 Q T w w1 IH F HE; subst; simpl. constructor; auto.
    eapply b1_wf_qua_subst_qb; eauto.
Qed.

Lemma wf_typ_subst_qb : forall F X R E T R',
  uniq (F ++ X ~ bind_qua R ++ E) ->
  wf_typ (F ++ X ~ bind_qua R ++ E) T -> wf_qua E R' ->
  wf_typ (map (subst_qb X R') F ++ E) (subst_qt X R' T).
Proof. intros. eapply (proj1 (b1_wf_subst_qb X R E R' H1)); eauto. Qed.
Lemma wf_qtyp_subst_qb : forall F X R E T R',
  uniq (F ++ X ~ bind_qua R ++ E) ->
  wf_qtyp (F ++ X ~ bind_qua R ++ E) T -> wf_qua E R' ->
  wf_qtyp (map (subst_qb X R') F ++ E) (subst_qqt X R' T).
Proof. intros. eapply (proj2 (b1_wf_subst_qb X R E R' H1)); eauto. Qed.

Lemma b1_wf_subst_tb : forall X V E T', wf_typ E T' ->
  (forall E0 T, wf_typ E0 T -> forall F, E0 = F ++ X ~ bind_sub V ++ E ->
     wf_typ (map (subst_tb X T') F ++ E) (subst_tt X T' T)) /\
  (forall E0 T, wf_qtyp E0 T -> forall F, E0 = F ++ X ~ bind_sub V ++ E ->
     wf_qtyp (map (subst_tb X T') F ++ E) (subst_tqt X T' T)).
Proof.
  intros X V E T' HT.
  pose proof (wf_typ_lc _ _ HT) as HTt.
  apply (b1_wf_mutind
    (fun E0 T _ => forall F, E0 = F ++ X ~ bind_sub V ++ E ->
       wf_typ (map (subst_tb X T') F ++ E) (subst_tt X T' T))
    (fun E0 T _ => forall F, E0 = F ++ X ~ bind_sub V ++ E ->
       wf_qtyp (map (subst_tb X T') F ++ E) (subst_tqt X T' T))).
  - intros; simpl; constructor.
  - intros; simpl; constructor.
  - intros U E0 Y b F HE; subst; simpl.
    destruct (Y == X).
    + exact (wf_typ_weaken nil _ _ _ HT).
    + apply b1_binds_mid in b. destruct b as [b | [[? ?] | b]].
      * eapply wf_typ_var. apply binds_app_2.
        exact (binds_map_2 _ _ (subst_tb X T') Y (bind_sub U) F b).
      * congruence.
      * eapply wf_typ_var. apply binds_app_3. exact b.
  - intros E0 T1 T2 w1 IH1 w2 IH2 F HE; subst; simpl. constructor; auto.
  - intros L E0 T1 T2 w1 IH1 w2 IH2 F HE; subst; simpl.
    apply wf_typ_all with (L := L `union` {{X}}).
    + auto.
    + intros Y HY.
      pose proof (IH2 Y ltac:(fsetdec) (Y ~ bind_sub T1 ++ F) eq_refl) as H.
      rewrite subst_tqt_open_tqt in H by exact HTt.
      rewrite b1_subst_tt_var in H by fsetdec.
      exact H.
  - intros L E0 T1 T2 w1 w2 IH2 F HE; subst; simpl.
    apply wf_typ_qall with (L := L).
    + eapply b1_wf_qua_subst_tb; eauto.
    + intros Y HY.
      pose proof (IH2 Y HY (Y ~ bind_qua T1 ++ F) eq_refl) as H.
      rewrite subst_tqt_open_qqt in H by exact HTt.
      exact H.
  - intros E0 T1 T2 w1 IH1 w2 IH2 F HE; subst; simpl. constructor; auto.
  - intros E0 T1 T2 w1 IH1 w2 IH2 F HE; subst; simpl. constructor; auto.
  - intros E0 Q T w w1 IH F HE; subst; simpl. constructor; auto.
    eapply b1_wf_qua_subst_tb; eauto.
Qed.

Lemma wf_typ_subst_tb : forall F X V E T T',
  uniq (F ++ X ~ bind_sub V ++ E) ->
  wf_typ (F ++ X ~ bind_sub V ++ E) T -> wf_typ E T' ->
  wf_typ (map (subst_tb X T') F ++ E) (subst_tt X T' T).
Proof. intros. eapply (proj1 (b1_wf_subst_tb X V E T' H1)); eauto. Qed.
Lemma wf_qtyp_subst_tb : forall F X V E T T',
  uniq (F ++ X ~ bind_sub V ++ E) ->
  wf_qtyp (F ++ X ~ bind_sub V ++ E) T -> wf_typ E T' ->
  wf_qtyp (map (subst_tb X T') F ++ E) (subst_tqt X T' T).
Proof. intros. eapply (proj2 (b1_wf_subst_tb X V E T' H1)); eauto. Qed.

Ltac b1_env_subst_case IH ctor lem :=
  apply ctor;
  [ apply IH; assumption
  | apply lem; [ apply wf_env_uniq; assumption | assumption | assumption ]
  | repeat rewrite dom_app in *; rewrite dom_map; simpl in *; fsetdec ].

Lemma wf_env_subst_qb : forall F X R E R',
  wf_env (F ++ X ~ bind_qua R ++ E) -> wf_qua E R' ->
  wf_env (map (subst_qb X R') F ++ E).
Proof.
  induction F as [|[y b] F IH]; simpl; intros X R E R' H HR.
  - inversion H; subst. assumption.
  - destruct b; inversion H; subst; simpl.
    + b1_env_subst_case (IH X R E R') wf_env_sub (wf_typ_subst_qb F X R E t R').
    + b1_env_subst_case (IH X R E R') wf_env_typ (wf_qtyp_subst_qb F X R E q R').
    + apply wf_env_qua.
      * apply (IH X R E R'); assumption.
      * apply wf_qua_subst_qb with (R := R); [apply wf_env_uniq; assumption | assumption | assumption].
      * repeat rewrite dom_app in *; rewrite dom_map; simpl in *; fsetdec.
Qed.

Lemma wf_env_subst_tb : forall F X V E T',
  wf_env (F ++ X ~ bind_sub V ++ E) -> wf_typ E T' ->
  wf_env (map (subst_tb X T') F ++ E).
Proof.
  induction F as [|[y b] F IH]; simpl; intros X V E T' H HR.
  - inversion H; subst. assumption.
  - destruct b; inversion H; subst; simpl.
    + b1_env_subst_case (IH X V E T') wf_env_sub (wf_typ_subst_tb F X V E t T').
    + b1_env_subst_case (IH X V E T') wf_env_typ (wf_qtyp_subst_tb F X V E q T').
    + b1_env_subst_case (IH X V E T') wf_env_qua (wf_qua_subst_tb F X V E q T').
Qed.


(* ========== Segment B2: qualifiers ========== *)


(* ---- lattice helper lemmas ---- *)
Lemma b2_ord_refl : forall a : B, a ≤ a.
Proof. intros. apply reflexive. Qed.

Lemma b2_ord_trans : forall a b c : B, a ≤ b -> b ≤ c -> a ≤ c.
Proof. intros. eapply transitive; eauto. Qed.

Lemma b2_ord_top : forall a : B, a ≤ top.
Proof. intros. apply (join_consistent a top). rewrite join_top. reflexivity. Qed.

Lemma b2_ord_bot : forall a : B, bot ≤ a.
Proof. intros. apply (join_consistent bot a). rewrite join_commutative, join_bot. reflexivity. Qed.

Lemma b2_ord_join_l : forall a b c : B, a ≤ b -> a ≤ b ⊔ c.
Proof.
  intros a b c H. apply join_consistent in H. apply join_consistent.
  rewrite <- join_associative. rewrite <- H. reflexivity.
Qed.

Lemma b2_ord_join_r : forall a b c : B, a ≤ c -> a ≤ b ⊔ c.
Proof.
  intros a b c H. rewrite join_commutative. apply b2_ord_join_l. auto.
Qed.

Lemma b2_ord_join_elim : forall a b c : B, a ≤ c -> b ≤ c -> a ⊔ b ≤ c.
Proof.
  intros a b c H1 H2. apply join_consistent in H1. apply join_consistent in H2.
  apply join_consistent.
  rewrite join_associative. rewrite <- H2. rewrite <- H1. reflexivity.
Qed.

Lemma b2_ord_meet_l : forall a b c : B, a ≤ c -> a ⊓ b ≤ c.
Proof.
  intros a b c H. apply meet_consistent in H. apply meet_consistent.
  rewrite meet_associative. rewrite (meet_commutative b c).
  rewrite <- meet_associative. rewrite <- H. reflexivity.
Qed.

Lemma b2_ord_meet_r : forall a b c : B, b ≤ c -> a ⊓ b ≤ c.
Proof.
  intros a b c H. rewrite meet_commutative. apply b2_ord_meet_l. auto.
Qed.

Lemma b2_ord_meet_intro : forall a b c : B, a ≤ b -> a ≤ c -> a ≤ b ⊓ c.
Proof.
  intros a b c H1 H2. apply meet_consistent in H1. apply meet_consistent in H2.
  apply meet_consistent.
  rewrite <- meet_associative. rewrite <- H1. exact H2.
Qed.

Lemma b2_ord_dist : forall a b c : B, a ⊓ (b ⊔ c) ≤ (a ⊓ b) ⊔ (a ⊓ c).
Proof.
  intros. rewrite distrib. apply b2_ord_refl.
Qed.

Lemma b2_ord_negate_intro : forall a : B, top ≤ a ⊔ negate a.
Proof.
  intros. rewrite negate_bot. apply b2_ord_refl.
Qed.

Lemma b2_ord_negate_elim : forall a : B, a ⊓ negate a ≤ bot.
Proof.
  intros. rewrite negate_top. apply b2_ord_refl.
Qed.

(* ---- concretize ---- *)

Lemma concretize_wf : forall E Q b, concretize Q = Some b -> wf_qua E Q.
Proof.
  intros E Q. induction Q; intros bb H; simpl in H; try discriminate.
  - constructor.
  - destruct (concretize Q1) eqn:E1; destruct (concretize Q2) eqn:E2; try discriminate.
    constructor; eauto.
  - destruct (concretize Q1) eqn:E1; destruct (concretize Q2) eqn:E2; try discriminate.
    constructor; eauto.
  - destruct (concretize Q) eqn:E1; try discriminate.
    constructor; eauto.
Qed.

Lemma b2_wf_qua_empty_concretize : forall E Q,
  wf_qua E Q -> E = empty -> exists b, concretize Q = Some b.
Proof.
  intros E Q H. induction H; intro Heq; subst; simpl.
  - eauto.
  - inversion H.
  - destruct (IHwf_qua1 eq_refl) as [b1 ->]. destruct (IHwf_qua2 eq_refl) as [b2 ->]. eauto.
  - destruct (IHwf_qua1 eq_refl) as [b1 ->]. destruct (IHwf_qua2 eq_refl) as [b2 ->]. eauto.
  - destruct (IHwf_qua eq_refl) as [b1 ->]. eauto.
Qed.

Lemma wf_qua_empty_concretize : forall Q,
  wf_qua empty Q -> exists b, concretize Q = Some b.
Proof. intros. eapply b2_wf_qua_empty_concretize; eauto. Qed.

Lemma subqual_wf : forall E Q R,
  subqual E Q R -> wf_env E /\ wf_qua E Q /\ wf_qua E R.
Proof.
  intros E Q R H. induction H; repeat match goal with
    | [ H : _ /\ _ |- _ ] => destruct H end;
    repeat split; auto.
  all: try solve [repeat first [assumption | constructor]].
  all: try solve [eapply concretize_wf; eauto].
  all: try solve [econstructor; eauto].
Qed.

Lemma subqual_refl : forall E Q, wf_env E -> wf_qua E Q -> subqual E Q Q.
Proof.
  intros E Q Hwf H. induction H.
  - apply subqual_lift_elem; auto. apply b2_ord_refl.
  - apply subqual_refl_qvar; auto. econstructor; eauto.
  - apply subqual_meet_intro.
    + apply subqual_meet_eliml; auto.
    + apply subqual_meet_elimr; auto.
  - apply subqual_join_elim.
    + apply subqual_join_inl; auto.
    + apply subqual_join_inr; auto.
  - apply subqual_refl_negate; auto.
Qed.

Lemma subqual_to_base : forall E Q b,
  wf_env E -> concretize Q = Some b -> subqual E Q (qua_base b).
Proof.
  intros. eapply subqual_eval_elim with (Q' := Q) (b := b).
  - apply subqual_refl; auto. eapply concretize_wf; eauto.
  - auto.
  - apply subqual_lift_elem; auto. apply b2_ord_refl.
Qed.

Lemma subqual_from_base : forall E Q b,
  wf_env E -> concretize Q = Some b -> subqual E (qua_base b) Q.
Proof.
  intros. eapply subqual_eval_intro with (Q' := Q) (b := b).
  - apply subqual_refl; auto. eapply concretize_wf; eauto.
  - auto.
  - apply subqual_lift_elem; auto. apply b2_ord_refl.
Qed.

Lemma subqual_concrete : forall E Q R a b,
  wf_env E -> concretize Q = Some a -> concretize R = Some b -> a ≤ b ->
  subqual E Q R.
Proof.
  intros. eapply subqual_trans.
  - apply subqual_to_base; eauto.
  - eapply subqual_trans.
    + apply subqual_lift_elem; eauto.
    + apply subqual_from_base; eauto.
Qed.

Lemma b2_binds_empty : forall (x : atom) (a : binding), binds x a empty -> False.
Proof. intros x a H. inversion H. Qed.

Lemma b2_subqual_sound_empty : forall E Q R,
  subqual E Q R -> E = empty ->
  exists a b, concretize Q = Some a /\ concretize R = Some b /\ a ≤ b.
Proof.
  intros E Q R H. induction H; intro Heq; subst.
  - destruct (wf_qua_empty_concretize _ H0) as [a Ha]. exists a, top. simpl.
    repeat split; auto. apply b2_ord_top.
  - destruct (wf_qua_empty_concretize _ H0) as [a Ha]. exists bot, a. simpl.
    repeat split; auto. apply b2_ord_bot.
  - destruct (IHsubqual1 eq_refl) as (a & b1 & Ha & Hb1 & Hab).
    destruct (IHsubqual2 eq_refl) as (b2 & c & Hb2 & Hc & Hbc). simpl in Hb2.
    rewrite H0 in Hb1. inversion Hb1; subst. inversion Hb2; subst.
    exists a, c. repeat split; auto. eapply b2_ord_trans; eauto.
  - destruct (IHsubqual1 eq_refl) as (a & b1 & Ha & Hb1 & Hab).
    destruct (IHsubqual2 eq_refl) as (a2 & b2 & Ha2 & Hb2 & Hbc). simpl in Hb2.
    rewrite H0 in Ha. inversion Ha; subst. inversion Ha2; subst. inversion Hb2; subst.
    exists a2, b1. repeat split; auto. eapply b2_ord_trans; eauto.
  - exists b1, b2. simpl. repeat split; auto.
  - exfalso. inversion H0; subst. eapply b2_binds_empty; eauto.
  - exfalso. eapply b2_binds_empty; eauto.
  - destruct (IHsubqual eq_refl) as (a & b & Ha & Hb & Hab).
    destruct (wf_qua_empty_concretize _ H0) as [c Hc].
    exists a, (b ⊔ c). simpl. rewrite Hb, Hc. repeat split; auto. apply b2_ord_join_l; auto.
  - destruct (IHsubqual eq_refl) as (a & b & Ha & Hb & Hab).
    destruct (wf_qua_empty_concretize _ H) as [c Hc].
    exists a, (c ⊔ b). simpl. rewrite Hb, Hc. repeat split; auto. apply b2_ord_join_r; auto.
  - destruct (IHsubqual1 eq_refl) as (a & b & Ha & Hb & Hab).
    destruct (IHsubqual2 eq_refl) as (a2 & b2 & Ha2 & Hb2 & Hab2).
    assert (b2 = b) by congruence; subst b2.
    exists (a ⊔ a2), b. simpl. rewrite Ha, Ha2. repeat split; auto.
    apply b2_ord_join_elim; auto.
  - destruct (IHsubqual eq_refl) as (a & b & Ha & Hb & Hab).
    destruct (wf_qua_empty_concretize _ H0) as [c Hc].
    exists (a ⊓ c), b. simpl. rewrite Ha, Hc. repeat split; auto. apply b2_ord_meet_l; auto.
  - destruct (IHsubqual eq_refl) as (a & b & Ha & Hb & Hab).
    destruct (wf_qua_empty_concretize _ H) as [c Hc].
    exists (c ⊓ a), b. simpl. rewrite Ha, Hc. repeat split; auto. apply b2_ord_meet_r; auto.
  - destruct (IHsubqual1 eq_refl) as (a & b & Ha & Hb & Hab).
    destruct (IHsubqual2 eq_refl) as (a2 & c & Ha2 & Hc & Hac).
    assert (a2 = a) by congruence; subst a2.
    exists a, (b ⊓ c). simpl. rewrite Hb, Hc. repeat split; auto.
    apply b2_ord_meet_intro; auto.
  - destruct (wf_qua_empty_concretize _ H0) as [a Ha].
    destruct (wf_qua_empty_concretize _ H1) as [b Hb].
    destruct (wf_qua_empty_concretize _ H2) as [c Hc].
    exists (a ⊓ (b ⊔ c)), ((a ⊓ b) ⊔ (a ⊓ c)). simpl. rewrite Ha, Hb, Hc.
    repeat split; auto. apply b2_ord_dist.
  - destruct (IHsubqual1 eq_refl) as (a & b & Ha & Hb & Hab).
    destruct (IHsubqual2 eq_refl) as (b2 & c & Hb2 & Hc & Hbc).
    assert (b2 = b) by congruence; subst b2.
    exists a, c. repeat split; auto. eapply b2_ord_trans; eauto.
  - destruct (wf_qua_empty_concretize _ H0) as [a Ha].
    exists top, (a ⊔ negate a). simpl. rewrite Ha. repeat split; auto. apply b2_ord_negate_intro.
  - destruct (wf_qua_empty_concretize _ H0) as [a Ha].
    exists (a ⊓ negate a), bot. simpl. rewrite Ha. repeat split; auto. apply b2_ord_negate_elim.
  - destruct (wf_qua_empty_concretize _ H0) as [a Ha].
    exists (negate a), (negate a). simpl. rewrite Ha. repeat split; auto. apply b2_ord_refl.
Qed.

Lemma subqual_sound_empty : forall Q R,
  subqual empty Q R ->
  exists a b, concretize Q = Some a /\ concretize R = Some b /\ a ≤ b.
Proof. intros. eapply b2_subqual_sound_empty; eauto. Qed.

(* ---- subqual: structural lemmas ---- *)

Lemma b2_binds_mid : forall (X : atom) (a : binding) G y b E,
  binds X a (G ++ y ~ b ++ E) -> binds X a G \/ (X = y /\ a = b) \/ binds X a E.
Proof.
  intros. apply binds_app_iff in H as [H|H]; auto.
  apply binds_app_iff in H as [H|H]; auto.
  apply binds_one_iff in H; auto.
Qed.

Lemma b2_subqual_weaken : forall E0 Q R, subqual E0 Q R ->
  forall G F E, E0 = G ++ E -> wf_env (G ++ F ++ E) -> subqual (G ++ F ++ E) Q R.
Proof.
  intros E0 Q R H. induction H; intros G F E1 Heq Hwf; subst;
    try (econstructor; eauto using wf_qua_weaken; fail).
Qed.

Lemma subqual_weaken : forall G F E Q R,
  subqual (G ++ E) Q R -> wf_env (G ++ F ++ E) -> subqual (G ++ F ++ E) Q R.
Proof. intros. eapply b2_subqual_weaken; eauto. Qed.

Lemma b2_subqual_strengthen : forall E0 Q R, subqual E0 Q R ->
  forall G x V E, E0 = G ++ x ~ bind_typ V ++ E -> subqual (G ++ E) Q R.
Proof.
  intros E0 Q R H. induction H; intros G x V E1 Heq; subst;
    try (econstructor; eauto using wf_env_strengthen, wf_qua_kinds, env_kinds_strengthen; fail).
  - eapply subqual_trans_qvar; [|eauto].
    destruct (b2_binds_mid _ _ _ _ _ _ H) as [|[[? ?]|]].
    + apply binds_app_l; auto.
    + discriminate.
    + apply binds_app_r; auto.
Qed.

Lemma subqual_strengthen : forall G x V E Q R,
  subqual (G ++ x ~ bind_typ V ++ E) Q R -> subqual (G ++ E) Q R.
Proof. intros. eapply b2_subqual_strengthen; eauto. Qed.

Lemma b2_subqual_narrow_sub : forall E0 A B, subqual E0 A B ->
  forall G Z Q P E, E0 = G ++ Z ~ bind_sub Q ++ E -> wf_typ E P ->
  subqual (G ++ Z ~ bind_sub P ++ E) A B.
Proof.
  intros E0 A B H. induction H; intros G Z Q0 P E1 Heq HP; subst;
    try (econstructor; eauto using wf_env_narrow_sub, wf_qua_kinds, env_kinds_narrow_sub; fail).
  - eapply subqual_trans_qvar; [|eauto].
    destruct (b2_binds_mid _ _ _ _ _ _ H) as [|[[? ?]|]].
    + apply binds_app_l; auto.
    + discriminate.
    + apply binds_app_r; auto.
Qed.

Lemma subqual_narrow_sub : forall G Z Q P E A B,
  subqual (G ++ Z ~ bind_sub Q ++ E) A B -> wf_typ E P ->
  subqual (G ++ Z ~ bind_sub P ++ E) A B.
Proof. intros. eapply b2_subqual_narrow_sub; eauto. Qed.

Lemma b2_subqual_narrow_qua : forall E0 A B, subqual E0 A B ->
  forall G Z Q P E, E0 = G ++ Z ~ bind_qua Q ++ E -> subqual E P Q ->
  wf_env (G ++ Z ~ bind_qua P ++ E) ->
  subqual (G ++ Z ~ bind_qua P ++ E) A B.
Proof.
  intros E0 A B H. induction H; intros G Z Q0 P E1 Heq HP Hwf; subst;
    try (econstructor; eauto using wf_qua_kinds, env_kinds_narrow_qua; fail).
  - destruct (b2_binds_mid _ _ _ _ _ _ H) as [|[[? ?]|]].
    + eapply subqual_trans_qvar; [|eauto]. apply binds_app_l; auto.
    + inversion H2; subst. eapply subqual_trans_qvar with (R := P).
      * apply binds_app_r. apply binds_app_l. apply binds_one_iff; auto.
      * eapply subqual_trans; [|eauto].
        change (subqual (nil ++ (G ++ Z ~ bind_qua P ++ E1)) P Q0).
        replace (G ++ Z ~ bind_qua P ++ E1) with ((G ++ Z ~ bind_qua P) ++ E1) by (simpl_env; auto).
        eapply subqual_weaken; simpl_env; eauto.
    + eapply subqual_trans_qvar; [|eauto]. apply binds_app_r. apply binds_app_r; auto.
Qed.

Lemma subqual_narrow_qua : forall G Z Q P E A B,
  subqual (G ++ Z ~ bind_qua Q ++ E) A B -> subqual E P Q ->
  subqual (G ++ Z ~ bind_qua P ++ E) A B.
Proof.
  intros. eapply b2_subqual_narrow_qua; eauto.
  destruct (subqual_wf _ _ _ H) as [Hw _].
  eapply wf_env_narrow_qua; eauto.
  destruct (subqual_wf _ _ _ H0) as (_ & ? & _); auto.
Qed.

Lemma b2_subqual_subst_tb : forall E0 A B, subqual E0 A B ->
  forall F X V E1 T', E0 = F ++ X ~ bind_sub V ++ E1 -> wf_env E0 -> wf_typ E1 T' ->
  subqual (map (subst_tb X T') F ++ E1) A B.
Proof.
  intros E0 A B H. induction H; intros F X0 V E1 T' Heq Hwf HT;
    pose proof (wf_env_uniq _ Hwf) as Hu;
    try (subst; econstructor; eauto using wf_env_subst_tb, wf_qua_subst_tb; fail).
  - subst. destruct (b2_binds_mid _ _ _ _ _ _ H) as [|[[? ?]|]].
    + eapply subqual_trans_qvar.
      * apply binds_app_l. apply (binds_map _ _ (subst_tb X0 T')) in H1. exact H1.
      * eapply IHsubqual; eauto.
    + discriminate.
    + eapply subqual_trans_qvar; [|eapply IHsubqual; eauto]. apply binds_app_r; auto.
Qed.

Lemma subqual_subst_tb : forall F X V E A B T',
  subqual (F ++ X ~ bind_sub V ++ E) A B -> wf_typ E T' ->
  subqual (map (subst_tb X T') F ++ E) A B.
Proof. intros. eapply b2_subqual_subst_tb; [eassumption | reflexivity | exact (proj1 (subqual_wf _ _ _ H)) | auto]. Qed.

Lemma b2_subqual_subst_qb : forall E0 A B, subqual E0 A B ->
  forall F X V E1 R', E0 = F ++ X ~ bind_qua V ++ E1 -> wf_env E0 -> subqual E1 R' V ->
  subqual (map (subst_qb X R') F ++ E1) (subst_qq X R' A) (subst_qq X R' B).
Proof.
  intros E0 A B H. induction H; intros F X0 V E1 R' Heq Hwf HR; subst;
    pose proof (wf_env_uniq _ Hwf) as Hu;
    assert (HwR : wf_qua E1 R') by (destruct (subqual_wf _ _ _ HR) as (? & ? & ?); auto);
    assert (Hwf' : wf_env (map (subst_qb X0 R') F ++ E1)) by (eapply wf_env_subst_qb; eauto);
    simpl;
    try (econstructor; eauto using wf_qua_subst_qb; fail).
  - (* eval_elim *)
    eapply subqual_eval_elim with (Q' := subst_qq X0 R' Q') (b := b).
    + eapply IHsubqual1; eauto.
    + rewrite (concretize_subst_qq X0 R' _ _ H0); auto.
    + exact (IHsubqual2 _ _ _ _ _ eq_refl Hwf HR).
  - eapply subqual_eval_intro with (Q' := subst_qq X0 R' Q') (b := b).
    + eapply IHsubqual1; eauto.
    + rewrite (concretize_subst_qq X0 R' _ _ H0); auto.
    + exact (IHsubqual2 _ _ _ _ _ eq_refl Hwf HR).
  - (* refl_qvar *)
    pose proof (wf_qua_subst_qb _ _ _ _ _ _ Hu H0 HwR) as Hw. simpl in Hw.
    destruct (X == X0).
    + apply subqual_refl; auto.
    + apply subqual_refl_qvar; auto.
  - (* trans_qvar *)
    pose proof (fresh_mid_tail _ _ _ _ _ Hu) as Hn.
    pose proof (fresh_mid_head _ _ _ _ _ Hu) as Hn'.
    pose proof (wf_env_split (F ++ X0 ~ bind_qua V) E1) as Hwe. simpl_env in Hwe.
    specialize (Hwe Hwf).
    destruct (b2_binds_mid _ _ _ _ _ _ H) as [HB|[[? ?]|HB]].
    + destruct (X == X0).
      * subst. exfalso. apply Hn'. eapply binds_In; eauto.
      * eapply subqual_trans_qvar.
        -- apply binds_app_l. apply (binds_map _ _ (subst_qb X0 R')) in HB. exact HB.
        -- eapply IHsubqual; eauto.
    + match goal with [ H1 : _ = _, H2 : bind_qua _ = bind_qua _ |- _ ] =>
        subst; injection H2 as H2; subst end.
      destruct (X0 == X0) as [_|n]; [|congruence].
      pose proof (wf_env_split F (X0 ~ bind_qua V ++ E1) Hwf) as Hw0.
      inversion Hw0; subst.
      match goal with [ Hq : wf_qua E1 V |- _ ] => pose proof (wf_qua_fv _ _ Hq) as Hfv end.
      assert (Hfr : subst_qq X0 R' V = V) by (apply subst_qq_fresh; intro Hin; apply Hn; apply Hfv; auto).
      pose proof (IHsubqual F X0 V E1 R' eq_refl Hwf HR) as IH. rewrite Hfr in IH.
      eapply subqual_trans; [|exact IH].
      exact (subqual_weaken nil (map (subst_qb X0 R') F) E1 R' V HR Hwf').
    + destruct (X == X0).
      * subst. exfalso. apply Hn. eapply binds_In; eauto.
      * pose proof (binds_qua_wf _ _ _ Hwe HB) as HwV.
        pose proof (wf_qua_fv _ _ HwV) as Hfv.
        assert (Hfr : subst_qq X0 R' R = R) by (apply subst_qq_fresh; intro Hin; apply Hn; apply Hfv; auto).
        pose proof (IHsubqual F X0 V E1 R' eq_refl Hwf HR) as IH. rewrite Hfr in IH.
        eapply subqual_trans_qvar; [|exact IH]. apply binds_app_r; auto.
Qed.

Lemma subqual_subst_qb : forall F X V E A B R',
  subqual (F ++ X ~ bind_qua V ++ E) A B -> subqual E R' V ->
  subqual (map (subst_qb X R') F ++ E) (subst_qq X R' A) (subst_qq X R' B).
Proof.
  intros. eapply b2_subqual_subst_qb; eauto.
  exact (proj1 (subqual_wf _ _ _ H)).
Qed.


(* ========== Segment C1: subtyping (structure, trans, narrowing) ========== *)

Scheme c1_sub_ind := Induction for sub Sort Prop
  with c1_subqtype_ind := Induction for subqtype Sort Prop.
Combined Scheme c1_sub_mutind from c1_sub_ind, c1_subqtype_ind.

Scheme c1_wf_typ_ind := Induction for wf_typ Sort Prop
  with c1_wf_qtyp_ind := Induction for wf_qtyp Sort Prop.
Combined Scheme c1_wf_mutind from c1_wf_typ_ind, c1_wf_qtyp_ind.

Scheme c1_typ_ind := Induction for typ Sort Prop
  with c1_qtyp_ind := Induction for qtyp Sort Prop.
Combined Scheme c1_typ_mutind from c1_typ_ind, c1_qtyp_ind.

(* ---- binding helper ---- *)

Lemma c1_binds_mid : forall G Z (b0 : binding) E X (b : binding),
  uniq (G ++ Z ~ b0 ++ E) -> binds X b (G ++ Z ~ b0 ++ E) ->
  (X = Z /\ b = b0) \/ (X <> Z /\ forall b1, binds X b (G ++ Z ~ b1 ++ E)).
Proof.
  intros G Z b0 E X b Hu Hb.
  destruct (X == Z).
  - subst. left. split; auto. eapply binds_mid_eq; eauto.
  - right. split; auto. intros b1.
    apply binds_app_iff in Hb. apply binds_app_iff.
    destruct Hb as [Hb | Hb]; [left; auto | right].
    apply binds_cons_iff in Hb. apply binds_cons_iff.
    destruct Hb as [[? ?] | Hb]; [congruence | right; auto].
Qed.

Lemma c1_wf_typ_narrow_sub : forall G Z Q P E T,
  wf_typ (G ++ Z ~ bind_sub Q ++ E) T -> wf_typ (G ++ Z ~ bind_sub P ++ E) T.
Proof. intros. eapply wf_typ_kinds; [apply env_kinds_narrow_sub | eauto]. Qed.
Lemma c1_wf_qtyp_narrow_sub : forall G Z Q P E T,
  wf_qtyp (G ++ Z ~ bind_sub Q ++ E) T -> wf_qtyp (G ++ Z ~ bind_sub P ++ E) T.
Proof. intros. eapply wf_qtyp_kinds; [apply env_kinds_narrow_sub | eauto]. Qed.
Lemma c1_wf_typ_narrow_qua : forall G Z Q P E T,
  wf_typ (G ++ Z ~ bind_qua Q ++ E) T -> wf_typ (G ++ Z ~ bind_qua P ++ E) T.
Proof. intros. eapply wf_typ_kinds; [apply env_kinds_narrow_qua | eauto]. Qed.
Lemma c1_wf_qtyp_narrow_qua : forall G Z Q P E T,
  wf_qtyp (G ++ Z ~ bind_qua Q ++ E) T -> wf_qtyp (G ++ Z ~ bind_qua P ++ E) T.
Proof. intros. eapply wf_qtyp_kinds; [apply env_kinds_narrow_qua | eauto]. Qed.

(* ---- regularity ---- *)

Lemma c1_sub_wf_aux :
  (forall E S T, sub E S T -> wf_env E /\ wf_typ E S /\ wf_typ E T) /\
  (forall E S T, subqtype E S T -> wf_env E /\ wf_qtyp E S /\ wf_qtyp E T).
Proof.
  apply c1_sub_mutind.
  - intros E S wE wS. auto using wf_typ_top.
  - intros E wE. auto using wf_typ_int.
  - intros E X wE wX. auto.
  - intros U E T X b s [wE [wU wT]]. repeat split; auto.
    eapply wf_typ_var; eauto.
  - intros E S1 S2 T1 T2 s [wE [w1 w2]] s0 [_ [w3 w4]].
    repeat split; auto; apply wf_typ_arrow; auto.
  - intros L E S1 S2 T1 T2 s [wE [wT1 wS1]] s0 H0.
    repeat split; auto.
    + apply wf_typ_all with L; auto. intros X HX.
      destruct (H0 X HX) as [_ [w1 _]].
      exact (c1_wf_qtyp_narrow_sub nil X T1 S1 E _ w1).
    + apply wf_typ_all with L; auto. intros X HX.
      destruct (H0 X HX) as [_ [_ w1]]. exact w1.
  - intros L E S1 S2 T1 T2 s s0 H0.
    destruct (subqual_wf _ _ _ s) as [wE [wT1 wS1]].
    repeat split; auto.
    + apply wf_typ_qall with L; auto. intros X HX.
      destruct (H0 X HX) as [_ [w1 _]].
      exact (c1_wf_qtyp_narrow_qua nil X T1 S1 E _ w1).
    + apply wf_typ_qall with L; auto. intros X HX.
      destruct (H0 X HX) as [_ [_ w1]]. exact w1.
  - intros E S1 S2 T1 T2 s [wE [w1 w2]] s0 [_ [w3 w4]].
    repeat split; auto; apply wf_typ_sum; auto.
  - intros E S1 S2 T1 T2 s [wE [w1 w2]] s0 [_ [w3 w4]].
    repeat split; auto; apply wf_typ_pair; auto.
  - intros E Q1 T1 Q2 T2 s s0 [wE [w1 w2]].
    destruct (subqual_wf _ _ _ s) as [_ [? ?]].
    repeat split; auto; apply wf_qtyp_qtyp; auto.
Qed.

Lemma sub_wf : forall E S T,
  sub E S T -> wf_env E /\ wf_typ E S /\ wf_typ E T.
Proof. exact (proj1 c1_sub_wf_aux). Qed.

Lemma subqtype_wf : forall E S T,
  subqtype E S T -> wf_env E /\ wf_qtyp E S /\ wf_qtyp E T.
Proof. exact (proj2 c1_sub_wf_aux). Qed.

(* ---- weakening ---- *)

Lemma c1_sub_weaken_aux :
  (forall E S T, sub E S T -> forall G F E0, E = G ++ E0 ->
     wf_env (G ++ F ++ E0) -> sub (G ++ F ++ E0) S T) /\
  (forall E S T, subqtype E S T -> forall G F E0, E = G ++ E0 ->
     wf_env (G ++ F ++ E0) -> subqtype (G ++ F ++ E0) S T).
Proof.
  apply c1_sub_mutind; intros; subst.
  - apply sub_top; auto using wf_typ_weaken.
  - apply sub_refl_int; auto.
  - apply sub_refl_tvar; auto using wf_typ_weaken.
  - apply sub_trans_tvar with U; [apply binds_weaken; auto | auto].
  - apply sub_arrow; eauto.
  - destruct (sub_wf _ _ _ s) as [_ [w _]].
    apply sub_all with (L `union` dom (G ++ F ++ E0)); eauto.
    intros X HX.
    refine (H0 X _ (X ~ bind_sub T1 ++ G) F E0 eq_refl _); [fsetdec |].
    apply wf_env_sub; [auto | apply wf_typ_weaken; auto | fsetdec].
  - destruct (subqual_wf _ _ _ s) as [_ [w _]].
    apply sub_qall with (L `union` dom (G ++ F ++ E0)).
    + apply subqual_weaken; auto.
    + intros X HX.
      refine (H X _ (X ~ bind_qua T1 ++ G) F E0 eq_refl _); [fsetdec |].
      apply wf_env_qua; [auto | apply wf_qua_weaken; auto | fsetdec].
  - apply sub_sum; eauto.
  - apply sub_pair; eauto.
  - apply sub_qtyp_qtyp; eauto. apply subqual_weaken; auto.
Qed.

Lemma sub_weaken : forall G F E S T,
  sub (G ++ E) S T -> wf_env (G ++ F ++ E) -> sub (G ++ F ++ E) S T.
Proof. intros. eapply (proj1 c1_sub_weaken_aux); eauto. Qed.

Lemma subqtype_weaken : forall G F E S T,
  subqtype (G ++ E) S T -> wf_env (G ++ F ++ E) -> subqtype (G ++ F ++ E) S T.
Proof. intros. eapply (proj2 c1_sub_weaken_aux); eauto. Qed.

(* ---- strengthening ---- *)

Lemma c1_sub_strengthen_aux :
  (forall E S T, sub E S T -> forall G x V E0, E = G ++ x ~ bind_typ V ++ E0 ->
     sub (G ++ E0) S T) /\
  (forall E S T, subqtype E S T -> forall G x V E0, E = G ++ x ~ bind_typ V ++ E0 ->
     subqtype (G ++ E0) S T).
Proof.
  apply c1_sub_mutind; intros; subst.
  - apply sub_top; [eapply wf_env_strengthen; eauto |].
    eapply wf_typ_kinds; [| eassumption]; apply env_kinds_strengthen.
  - apply sub_refl_int. eapply wf_env_strengthen; eauto.
  - apply sub_refl_tvar; [eapply wf_env_strengthen; eauto |].
    eapply wf_typ_kinds; [| eassumption]; apply env_kinds_strengthen.
  - destruct (sub_wf _ _ _ s) as [wE _].
    destruct (c1_binds_mid _ _ _ _ _ _ (wf_env_uniq _ wE) b) as [[? ?] | [? ?]].
    + discriminate.
    + apply sub_trans_tvar with U; eauto using binds_remove_mid.
  - apply sub_arrow; eauto.
  - apply sub_all with L; eauto.
    intros X HX.
    refine (H0 X HX (X ~ bind_sub T1 ++ G) x V E0 eq_refl).
  - apply sub_qall with L.
    + eapply subqual_strengthen; eauto.
    + intros X HX.
      refine (H X HX (X ~ bind_qua T1 ++ G) x V E0 eq_refl).
  - apply sub_sum; eauto.
  - apply sub_pair; eauto.
  - apply sub_qtyp_qtyp; eauto. eapply subqual_strengthen; eauto.
Qed.

Lemma sub_strengthen : forall G x V E S T,
  sub (G ++ x ~ bind_typ V ++ E) S T -> sub (G ++ E) S T.
Proof. intros. eapply (proj1 c1_sub_strengthen_aux); eauto. Qed.

Lemma subqtype_strengthen : forall G x V E S T,
  subqtype (G ++ x ~ bind_typ V ++ E) S T -> subqtype (G ++ E) S T.
Proof. intros. eapply (proj2 c1_sub_strengthen_aux); eauto. Qed.

(* ---- reflexivity ---- *)

Lemma c1_sub_refl_aux :
  (forall E T, wf_typ E T -> wf_env E -> sub E T T) /\
  (forall E T, wf_qtyp E T -> wf_env E -> subqtype E T T).
Proof.
  apply c1_wf_mutind; intros.
  - apply sub_top; auto using wf_typ_top.
  - apply sub_refl_int; auto.
  - apply sub_refl_tvar; auto. eapply wf_typ_var; eauto.
  - apply sub_arrow; auto.
  - apply sub_all with (L `union` dom E); auto.
    intros X HX. apply H0; [fsetdec |].
    apply wf_env_sub; [auto | auto | fsetdec].
  - apply sub_qall with (L `union` dom E).
    + apply subqual_refl; auto.
    + intros X HX. apply H; [fsetdec |].
      apply wf_env_qua; [auto | auto | fsetdec].
  - apply sub_sum; auto.
  - apply sub_pair; auto.
  - apply sub_qtyp_qtyp; auto. apply subqual_refl; auto.
Qed.

Lemma sub_refl : forall E T, wf_env E -> wf_typ E T -> sub E T T.
Proof. intros. apply (proj1 c1_sub_refl_aux); auto. Qed.

Lemma subqtype_refl : forall E T, wf_env E -> wf_qtyp E T -> subqtype E T T.
Proof. intros. apply (proj2 c1_sub_refl_aux); auto. Qed.

(* ---- narrowing of qualifier bounds ---- *)

Lemma c1_sub_narrow_qua_aux : forall Q,
  (forall E S T, sub E S T -> forall G Z P E0, E = G ++ Z ~ bind_qua Q ++ E0 ->
     subqual E0 P Q -> sub (G ++ Z ~ bind_qua P ++ E0) S T) /\
  (forall E S T, subqtype E S T -> forall G Z P E0, E = G ++ Z ~ bind_qua Q ++ E0 ->
     subqual E0 P Q -> subqtype (G ++ Z ~ bind_qua P ++ E0) S T).
Proof.
  intro Q. apply c1_sub_mutind.
  - intros E S wE wS G Z P E0 Eq HP. subst.
    destruct (subqual_wf _ _ _ HP) as [_ [wP _]].
    apply sub_top.
    + eapply wf_env_narrow_qua; eassumption.
    + eapply c1_wf_typ_narrow_qua; eassumption.
  - intros E wE G Z P E0 Eq HP. subst.
    destruct (subqual_wf _ _ _ HP) as [_ [wP _]].
    apply sub_refl_int. eapply wf_env_narrow_qua; eassumption.
  - intros E X wE wX G Z P E0 Eq HP. subst.
    destruct (subqual_wf _ _ _ HP) as [_ [wP _]].
    apply sub_refl_tvar; [eapply wf_env_narrow_qua; eassumption |].
    eapply c1_wf_typ_narrow_qua; eassumption.
  - intros U E T X b s IH G Z P E0 Eq HP. subst.
    destruct (c1_binds_mid _ _ _ _ _ _ (wf_env_uniq _ (proj1 (sub_wf _ _ _ s))) b)
      as [[? ?] | [? ?]].
    + discriminate.
    + apply sub_trans_tvar with U; eauto.
  - intros E S1 S2 T1 T2 s IH s0 IH0 G Z P E0 Eq HP. subst.
    apply sub_arrow; eauto.
  - intros L E S1 S2 T1 T2 s IH s0 IH0 G Z P E0 Eq HP. subst.
    apply sub_all with L; eauto.
    intros X HX.
    refine (IH0 X HX (X ~ bind_sub T1 ++ G) Z P E0 eq_refl _); auto.
  - intros L E S1 S2 T1 T2 s s0 IH0 G Z P E0 Eq HP. subst.
    apply sub_qall with L.
    + eapply subqual_narrow_qua; eauto.
    + intros X HX.
      refine (IH0 X HX (X ~ bind_qua T1 ++ G) Z P E0 eq_refl _); auto.
  - intros E S1 S2 T1 T2 s IH s0 IH0 G Z P E0 Eq HP. subst.
    apply sub_sum; eauto.
  - intros E S1 S2 T1 T2 s IH s0 IH0 G Z P E0 Eq HP. subst.
    apply sub_pair; eauto.
  - intros E Q1 T1 Q2 T2 s s0 IH0 G Z P E0 Eq HP. subst.
    apply sub_qtyp_qtyp; eauto. eapply subqual_narrow_qua; eauto.
Qed.

Lemma sub_narrow_qua : forall G Z Q P E S T,
  sub (G ++ Z ~ bind_qua Q ++ E) S T -> subqual E P Q ->
  sub (G ++ Z ~ bind_qua P ++ E) S T.
Proof. intros. eapply (proj1 (c1_sub_narrow_qua_aux Q)); eauto. Qed.

Lemma subqtype_narrow_qua : forall G Z Q P E S T,
  subqtype (G ++ Z ~ bind_qua Q ++ E) S T -> subqual E P Q ->
  subqtype (G ++ Z ~ bind_qua P ++ E) S T.
Proof. intros. eapply (proj2 (c1_sub_narrow_qua_aux Q)); eauto. Qed.

(* ---- narrowing of type bounds, parametrised by transitivity at the middle type ---- *)

Lemma c1_weaken_P : forall G Z P Q E,
  wf_env (G ++ Z ~ bind_sub P ++ E) -> sub E P Q ->
  sub (G ++ Z ~ bind_sub P ++ E) P Q.
Proof.
  intros G Z P Q E wE H.
  pose proof (sub_weaken nil (G ++ Z ~ bind_sub P) E P Q H) as H1.
  simpl_env in H1. apply H1. simpl_env. auto.
Qed.

Lemma c1_sub_narrow_sub_aux : forall Q,
  (forall E S T, sub E S Q -> sub E Q T -> sub E S T) ->
  (forall E S T, sub E S T -> forall G Z P E0, E = G ++ Z ~ bind_sub Q ++ E0 ->
     sub E0 P Q -> sub (G ++ Z ~ bind_sub P ++ E0) S T) /\
  (forall E S T, subqtype E S T -> forall G Z P E0, E = G ++ Z ~ bind_sub Q ++ E0 ->
     sub E0 P Q -> subqtype (G ++ Z ~ bind_sub P ++ E0) S T).
Proof.
  intros Q Htrans. apply c1_sub_mutind.
  - intros E S wE wS G Z P E0 Eq HP. subst.
    destruct (sub_wf _ _ _ HP) as [_ [wP _]].
    apply sub_top.
    + eapply wf_env_narrow_sub; eassumption.
    + eapply c1_wf_typ_narrow_sub; eassumption.
  - intros E wE G Z P E0 Eq HP. subst.
    destruct (sub_wf _ _ _ HP) as [_ [wP _]].
    apply sub_refl_int. eapply wf_env_narrow_sub; eassumption.
  - intros E X wE wX G Z P E0 Eq HP. subst.
    destruct (sub_wf _ _ _ HP) as [_ [wP _]].
    apply sub_refl_tvar; [eapply wf_env_narrow_sub; eassumption |].
    eapply c1_wf_typ_narrow_sub; eassumption.
  - intros U E T X b s IH G Z P E0 Eq HP. subst.
    destruct (sub_wf _ _ _ HP) as [_ [wP _]].
    destruct (sub_wf _ _ _ s) as [wE _].
    assert (wE' : wf_env (G ++ Z ~ bind_sub P ++ E0))
      by (eapply wf_env_narrow_sub; eassumption).
    destruct (c1_binds_mid _ _ _ _ _ _ (wf_env_uniq _ wE) b)
      as [[? Heq] | [? ?]].
    + subst. inversion Heq; subst U.
      apply sub_trans_tvar with P.
      * apply binds_app_iff. right. apply binds_cons_iff. left. auto.
      * apply (Htrans _ P T); [apply c1_weaken_P; auto | eapply IH; eauto].
    + apply sub_trans_tvar with U; eauto.
  - intros E S1 S2 T1 T2 s IH s0 IH0 G Z P E0 Eq HP. subst.
    apply sub_arrow; eauto.
  - intros L E S1 S2 T1 T2 s IH s0 IH0 G Z P E0 Eq HP. subst.
    apply sub_all with L; eauto.
    intros X HX.
    refine (IH0 X HX (X ~ bind_sub T1 ++ G) Z P E0 eq_refl _); auto.
  - intros L E S1 S2 T1 T2 s s0 IH0 G Z P E0 Eq HP. subst.
    destruct (sub_wf _ _ _ HP) as [_ [wP _]].
    apply sub_qall with L.
    + eapply subqual_narrow_sub; eauto.
    + intros X HX.
      refine (IH0 X HX (X ~ bind_qua T1 ++ G) Z P E0 eq_refl _); auto.
  - intros E S1 S2 T1 T2 s IH s0 IH0 G Z P E0 Eq HP. subst.
    apply sub_sum; eauto.
  - intros E S1 S2 T1 T2 s IH s0 IH0 G Z P E0 Eq HP. subst.
    apply sub_pair; eauto.
  - intros E Q1 T1 Q2 T2 s s0 IH0 G Z P E0 Eq HP. subst.
    destruct (sub_wf _ _ _ HP) as [_ [wP _]].
    apply sub_qtyp_qtyp; eauto. eapply subqual_narrow_sub; eauto.
Qed.

(* ---- size measure ---- *)

Fixpoint c1_size_tt (T : typ) : nat :=
  match T with
  | typ_top => 1
  | typ_int => 1
  | typ_bvar _ => 1
  | typ_fvar _ => 1
  | typ_arrow T1 T2 => S (c1_size_tqt T1 + c1_size_tqt T2)
  | typ_all T1 T2 => S (c1_size_tt T1 + c1_size_tqt T2)
  | typ_qall _ T1 => S (c1_size_tqt T1)
  | typ_sum T1 T2 => S (c1_size_tqt T1 + c1_size_tqt T2)
  | typ_pair T1 T2 => S (c1_size_tqt T1 + c1_size_tqt T2)
  | typ_ref T1 => S (c1_size_tqt T1)
  end
with c1_size_tqt (T : qtyp) : nat :=
  match T with
  | qtyp_qtyp _ T1 => S (c1_size_tt T1)
  end.

Lemma c1_size_open_aux :
  (forall T K (X : atom), c1_size_tt (open_tt_rec K (typ_fvar X) T) = c1_size_tt T /\
                          c1_size_tt (open_qt_rec K (qua_fvar X) T) = c1_size_tt T) /\
  (forall T K (X : atom), c1_size_tqt (open_tqt_rec K (typ_fvar X) T) = c1_size_tqt T /\
                          c1_size_tqt (open_qqt_rec K (qua_fvar X) T) = c1_size_tqt T).
Proof.
  apply c1_typ_mutind; intros; simpl.
  - split; reflexivity.
  - split; reflexivity.
  - split; [destruct (K == n); simpl; auto | reflexivity].
  - split; reflexivity.
  - destruct (H K X), (H0 (S K) X). split; congruence.
  - destruct (H K X), (H0 (S K) X). split; congruence.
  - destruct (H (S K) X). split; congruence.
  - destruct (H K X), (H0 K X). split; congruence.
  - destruct (H K X), (H0 K X). split; congruence.
  - destruct (H K X). split; congruence.
  - destruct (H K X). split; congruence.
Qed.

Lemma c1_size_open_tqt : forall T (X : atom),
  c1_size_tqt (open_tqt T X) = c1_size_tqt T.
Proof. intros. unfold open_tqt. apply (proj1 (proj2 c1_size_open_aux T 0 X)). Qed.

Lemma c1_size_open_qqt : forall T (X : atom),
  c1_size_tqt (open_qqt T X) = c1_size_tqt T.
Proof. intros. unfold open_qqt. apply (proj2 (proj2 c1_size_open_aux T 0 X)). Qed.

(* ---- transitivity ---- *)

Lemma c1_sub_trans_aux : forall n,
  (forall Q, c1_size_tt Q < n -> forall E S T, sub E S Q -> sub E Q T -> sub E S T) /\
  (forall Q, c1_size_tqt Q < n -> forall E S T,
     subqtype E S Q -> subqtype E Q T -> subqtype E S T).
Proof.
  induction n as [| n [IHt IHq]].
  - split; intros; lia.
  - split.
    + intros Q HQ E S T H1.
      revert HQ T.
      induction H1 as [E S wE wS | E wE | E X wE wX | U E T0 X b s IH
        | E S1 S2 T1 T2 s s0 | L E S1 S2 T1 T2 s IH s0 | L E S1 S2 T1 T2 s s0
        | E S1 S2 T1 T2 s s0 | E S1 S2 T1 T2 s s0];
        intros HQ T H2.
      * (* top *)
        inversion H2; subst. apply sub_top; auto.
      * exact H2.
      * exact H2.
      * (* trans_tvar *)
        apply sub_trans_tvar with U; [exact b | apply IH; auto].
      * (* arrow *)
        pose proof (sub_arrow _ _ _ _ _ s s0) as Hs.
        destruct (sub_wf _ _ _ Hs) as [wE [wS _]].
        inversion H2; subst.
        -- apply sub_top; auto.
        -- simpl in HQ. apply sub_arrow.
           ++ eapply IHq; [| eauto | eauto]; lia.
           ++ eapply IHq; [| eauto | eauto]; lia.
      * (* all *)
        pose proof (sub_all L _ _ _ _ _ s s0) as Hs.
        destruct (sub_wf _ _ _ Hs) as [wE [wS _]].
        inversion H2; subst.
        -- apply sub_top; auto.
        -- simpl in HQ.
           assert (Htr : forall E0 S0 T0, sub E0 S0 T1 -> sub E0 T1 T0 -> sub E0 S0 T0)
             by (intros; eapply IHt; [| eauto | eauto]; lia).
           apply sub_all with (L `union` L0).
           ++ eapply IHt; [| eauto | eauto]; lia.
           ++ intros X HX.
              pose proof (proj2 (c1_sub_narrow_sub_aux T1 Htr) _ _ _
                (s0 X ltac:(fsetdec)) nil X _ E eq_refl ltac:(eauto)) as Hn.
              eapply IHq; [| exact Hn | eauto]; rewrite c1_size_open_tqt; lia.
      * (* qall *)
        pose proof (sub_qall L _ _ _ _ _ s s0) as Hs.
        destruct (sub_wf _ _ _ Hs) as [wE [wS _]].
        inversion H2; subst.
        -- apply sub_top; auto.
        -- simpl in HQ.
           apply sub_qall with (L `union` L0).
           ++ eapply subqual_trans; eauto.
           ++ intros X HX.
              pose proof (subqtype_narrow_qua nil X _ _ E _ _
                (s0 X ltac:(fsetdec)) ltac:(eauto)) as Hn.
              eapply IHq; [| exact Hn | eauto]; rewrite c1_size_open_qqt; lia.
      * (* sum *)
        pose proof (sub_sum _ _ _ _ _ s s0) as Hs.
        destruct (sub_wf _ _ _ Hs) as [wE [wS _]].
        inversion H2; subst.
        -- apply sub_top; auto.
        -- simpl in HQ. apply sub_sum.
           ++ eapply IHq; [| eauto | eauto]; lia.
           ++ eapply IHq; [| eauto | eauto]; lia.
      * (* pair *)
        pose proof (sub_pair _ _ _ _ _ s s0) as Hs.
        destruct (sub_wf _ _ _ Hs) as [wE [wS _]].
        inversion H2; subst.
        -- apply sub_top; auto.
        -- simpl in HQ. apply sub_pair.
           ++ eapply IHq; [| eauto | eauto]; lia.
           ++ eapply IHq; [| eauto | eauto]; lia.
    + intros Q HQ E S T H1 H2.
      inversion H1; subst. inversion H2; subst.
      simpl in HQ.
      apply sub_qtyp_qtyp; [eapply subqual_trans; eauto | eapply IHt; [| eauto | eauto]; lia].
Qed.

Lemma sub_trans : forall E S Q T, sub E S Q -> sub E Q T -> sub E S T.
Proof.
  intros. eapply (proj1 (c1_sub_trans_aux (Nat.succ (c1_size_tt Q))) Q); eauto.
Qed.

Lemma subqtype_trans : forall E S Q T,
  subqtype E S Q -> subqtype E Q T -> subqtype E S T.
Proof.
  intros. eapply (proj2 (c1_sub_trans_aux (Nat.succ (c1_size_tqt Q))) Q); eauto.
Qed.

(* ---- narrowing of type bounds ---- *)

Lemma sub_narrow_sub : forall G Z Q P E S T,
  sub (G ++ Z ~ bind_sub Q ++ E) S T -> sub E P Q ->
  sub (G ++ Z ~ bind_sub P ++ E) S T.
Proof.
  intros. eapply (proj1 (c1_sub_narrow_sub_aux Q (fun E S T => sub_trans E S Q T))); eauto.
Qed.

Lemma subqtype_narrow_sub : forall G Z Q P E S T,
  subqtype (G ++ Z ~ bind_sub Q ++ E) S T -> sub E P Q ->
  subqtype (G ++ Z ~ bind_sub P ++ E) S T.
Proof.
  intros. eapply (proj2 (c1_sub_narrow_sub_aux Q (fun E S T => sub_trans E S Q T))); eauto.
Qed.


(* ========== Segment C2: subtyping under substitution ========== *)

Scheme c2_sub_ind' := Induction for sub Sort Prop
with c2_subqtype_ind' := Induction for subqtype Sort Prop.
Combined Scheme c2_sub_subqtype_mutind from c2_sub_ind', c2_subqtype_ind'.

Lemma c2_notin_F : forall (X : atom) b (F E : env),
  uniq (F ++ X ~ b ++ E) -> X `notin` dom F.
Proof.
  intros X b F E H.
  apply uniq_app_iff in H as [_ [_ Hd]].
  unfold disjoint in Hd. simpl in Hd. fsetdec.
Qed.

Lemma c2_binds_split : forall (Z X : atom) a b (F E : env),
  uniq (F ++ X ~ b ++ E) ->
  binds Z a (F ++ X ~ b ++ E) ->
  (binds Z a F /\ Z <> X) \/ (Z = X /\ a = b) \/ (Z <> X /\ binds Z a E).
Proof.
  intros Z X a b F E Hu H.
  apply binds_app_iff in H. destruct H as [H | H].
  - left. split; auto. intro; subst.
    apply binds_In in H. pose proof (c2_notin_F _ _ _ _ Hu). fsetdec.
  - right.
    apply binds_cons_iff in H. destruct H as [[? ?] | H]; auto.
    right. split; auto. intro; subst.
    apply binds_In in H.
    apply uniq_app_iff in Hu as [_ [Hu2 _]].
    inversion Hu2; subst. contradiction.
Qed.

Lemma c2_split_wf : forall F X b E,
  wf_env (F ++ X ~ b ++ E) -> wf_env E /\ X `notin` dom E.
Proof.
  intros F X b E H.
  apply wf_env_split in H. inversion H; subst; auto.
Qed.

(* the bound of a binding in E does not mention X *)
Lemma c2_bound_fresh : forall F X b E Z U,
  wf_env (F ++ X ~ b ++ E) -> binds Z (bind_sub U) E ->
  X `notin` fv_tt U /\ X `notin` fv_qt U.
Proof.
  intros F X b E Z U Hwe Hb.
  destruct (c2_split_wf _ _ _ _ Hwe) as [HwE0 Hnin].
  pose proof (binds_sub_wf _ _ _ HwE0 Hb) as HU.
  pose proof (wf_typ_fv _ _ HU) as [H1 H2].
  split; intro Hin; [apply H1 in Hin | apply H2 in Hin]; contradiction.
Qed.

Lemma c2_sub_tb_mut :
  (forall E S T, sub E S T -> forall F X V E0 T',
    E = F ++ X ~ bind_sub V ++ E0 -> sub E0 T' V ->
    sub (map (subst_tb X T') F ++ E0) (subst_tt X T' S) (subst_tt X T' T)) /\
  (forall E S T, subqtype E S T -> forall F X V E0 T',
    E = F ++ X ~ bind_sub V ++ E0 -> sub E0 T' V ->
    subqtype (map (subst_tb X T') F ++ E0) (subst_tqt X T' S) (subst_tqt X T' T)).
Proof.
  apply c2_sub_subqtype_mutind.
  - (* top *)
    intros E S Hwf Hwt F X V E0 T' ? Hs; subst.
    pose proof (sub_wf _ _ _ Hs) as [? [HT' ?]].
    simpl. apply sub_top.
    + eapply wf_env_subst_tb; eauto.
    + eapply wf_typ_subst_tb; eauto using wf_env_uniq.
  - intros E Hwf F X V E0 T' ? Hs; subst.
    pose proof (sub_wf _ _ _ Hs) as [? [HT' ?]].
    simpl. apply sub_refl_int. eapply wf_env_subst_tb; eauto.
  - intros E Z Hwf Hwt F X V E0 T' ? Hs; subst.
    pose proof (sub_wf _ _ _ Hs) as [? [HT' ?]].
    pose proof (wf_typ_subst_tb _ _ _ _ _ _ (wf_env_uniq _ Hwf) Hwt HT') as Hw.
    assert (Hwe := wf_env_subst_tb _ _ _ _ _ Hwf HT').
    simpl in *. destruct (Z == X).
    + subst Z.
      apply sub_refl; auto.
    + apply sub_refl_tvar; auto.
  - intros U E T Z Hb Hs IH F X V E0 T' ? Hs'; subst.
    pose proof (sub_wf _ _ _ Hs) as [Hwe [HU HT]].
    pose proof (sub_wf _ _ _ Hs') as [? [HT' ?]].
    specialize (IH F X V E0 T' eq_refl Hs').
    destruct (c2_split_wf _ _ _ _ Hwe) as [HwE0 Hnin].
    destruct (c2_binds_split _ _ _ _ _ _ (wf_env_uniq _ Hwe) Hb)
      as [[Hb1 Hne] | [[? Heq] | [Hne Hb2]]].
    + simpl. destruct (Z == X); [congruence|].
      eapply sub_trans_tvar; [|eauto].
      pose proof (binds_map_2 _ _ (subst_tb X T') _ _ _ Hb1) as H2.
      simpl in H2. apply binds_app_2. exact H2.
    + subst Z. inversion Heq; subst U. clear Heq.
      destruct (c2_split_wf _ _ _ _ Hwe) as [_ _].

      pose proof (wf_typ_fv _ _ H0) as [Hf _].
      rewrite (subst_tt_fresh X T' V) in IH by (intro Hin; apply Hf in Hin; contradiction).
      simpl. destruct (X == X); [|congruence].
      eapply sub_trans; [|exact IH].
      replace (map (subst_tb X T') F ++ E0) with (nil ++ map (subst_tb X T') F ++ E0) by reflexivity.
      apply sub_weaken; simpl; [exact Hs'|].
      eapply wf_env_subst_tb; eauto.
    + simpl. destruct (Z == X); [congruence|].
      destruct (c2_bound_fresh _ _ _ _ _ _ Hwe Hb2) as [Hf1 _].
      rewrite (subst_tt_fresh X T' U Hf1) in IH.
      eapply sub_trans_tvar; [|eauto].
      apply binds_app_3. exact Hb2.
  - (* arrow *)
    intros E S1 S2 T1 T2 H1 IH1 H2 IH2 F X V E0 T' ? Hs; subst.
    simpl. apply sub_arrow; eauto.
  - (* all *)
    intros L E S1 S2 T1 T2 H1 IH1 H2 IH2 F X V E0 T' ? Hs; subst.
    pose proof (sub_wf _ _ _ Hs) as [? [HT' ?]].
    pose proof (sub_wf _ _ _ H1) as [Hwe _].
    pose proof (wf_typ_lc _ _ HT') as Hty.
    simpl. apply sub_all with (L := L `union` singleton X).
    + eauto.
    + intros Y HY.
      assert (HY1 : Y `notin` L) by fsetdec.
      assert (HY2 : Y <> X) by fsetdec.
      specialize (IH2 Y HY1 (Y ~ bind_sub T1 ++ F) X V E0 T' eq_refl Hs).
      simpl in IH2.
      rewrite subst_tqt_open_tqt in IH2 by exact Hty.
      rewrite subst_tqt_open_tqt in IH2 by exact Hty.
      simpl in IH2. destruct (Y == X); [congruence|].
      exact IH2.
  - (* qall *)
    intros L E S1 S2 T1 T2 H1 H2 IH2 F X V E0 T' ? Hs; subst.
    pose proof (sub_wf _ _ _ Hs) as [? [HT' ?]].
    pose proof (wf_typ_lc _ _ HT') as Hty.
    simpl. apply sub_qall with (L := L `union` singleton X).
    + eapply subqual_subst_tb; eauto.
    + intros Y HY.
      assert (HY1 : Y `notin` L) by fsetdec.
      specialize (IH2 Y HY1 (Y ~ bind_qua T1 ++ F) X V E0 T' eq_refl Hs).
      simpl in IH2.
      rewrite subst_tqt_open_qqt in IH2 by exact Hty.
      rewrite subst_tqt_open_qqt in IH2 by exact Hty.
      exact IH2.
  - intros E S1 S2 T1 T2 H1 IH1 H2 IH2 F X V E0 T' ? Hs; subst.
    simpl. apply sub_sum; eauto.
  - intros E S1 S2 T1 T2 H1 IH1 H2 IH2 F X V E0 T' ? Hs; subst.
    simpl. apply sub_pair; eauto.
  - intros E Q1 T1 Q2 T2 Hq H IH F X V E0 T' ? Hs; subst.
    pose proof (sub_wf _ _ _ Hs) as [? [HT' ?]].
    simpl. apply sub_qtyp_qtyp; eauto.
    eapply subqual_subst_tb; eauto.
Qed.

Lemma c2_sub_qb_mut :
  (forall E S T, sub E S T -> forall F X V E0 R',
    E = F ++ X ~ bind_qua V ++ E0 -> subqual E0 R' V ->
    sub (map (subst_qb X R') F ++ E0) (subst_qt X R' S) (subst_qt X R' T)) /\
  (forall E S T, subqtype E S T -> forall F X V E0 R',
    E = F ++ X ~ bind_qua V ++ E0 -> subqual E0 R' V ->
    subqtype (map (subst_qb X R') F ++ E0) (subst_qqt X R' S) (subst_qqt X R' T)).
Proof.
  apply c2_sub_subqtype_mutind.
  - intros E S Hwf Hwt F X V E0 R' ? Hs; subst.
    pose proof (subqual_wf _ _ _ Hs) as [? [HR' ?]].
    simpl. apply sub_top.
    + eapply wf_env_subst_qb; eauto.
    + eapply wf_typ_subst_qb; eauto using wf_env_uniq.
  - intros E Hwf F X V E0 R' ? Hs; subst.
    pose proof (subqual_wf _ _ _ Hs) as [? [HR' ?]].
    simpl. apply sub_refl_int. eapply wf_env_subst_qb; eauto.
  - intros E Z Hwf Hwt F X V E0 R' ? Hs; subst.
    pose proof (subqual_wf _ _ _ Hs) as [? [HR' ?]].
    pose proof (wf_typ_subst_qb _ _ _ _ _ _ (wf_env_uniq _ Hwf) Hwt HR') as Hw.
    assert (Hwe := wf_env_subst_qb _ _ _ _ _ Hwf HR').
    simpl in *. apply sub_refl_tvar; auto.
  - intros U E T Z Hb Hs IH F X V E0 R' ? Hs'; subst.
    pose proof (sub_wf _ _ _ Hs) as [Hwe [HU HT]].
    pose proof (subqual_wf _ _ _ Hs') as [? [HR' ?]].
    specialize (IH F X V E0 R' eq_refl Hs').
    destruct (c2_split_wf _ _ _ _ Hwe) as [HwE0 Hnin].
    destruct (c2_binds_split _ _ _ _ _ _ (wf_env_uniq _ Hwe) Hb)
      as [[Hb1 Hne] | [[? Heq] | [Hne Hb2]]].
    + simpl. eapply sub_trans_tvar; [|eauto].
      pose proof (binds_map_2 _ _ (subst_qb X R') _ _ _ Hb1) as H2.
      simpl in H2. apply binds_app_2. exact H2.
    + discriminate Heq.
    + simpl.
      destruct (c2_bound_fresh _ _ _ _ _ _ Hwe Hb2) as [_ Hf1].
      rewrite (subst_qt_fresh X R' U Hf1) in IH.
      eapply sub_trans_tvar; [|eauto].
      apply binds_app_3. exact Hb2.
  - intros E S1 S2 T1 T2 H1 IH1 H2 IH2 F X V E0 R' ? Hs; subst.
    simpl. apply sub_arrow; eauto.
  - intros L E S1 S2 T1 T2 H1 IH1 H2 IH2 F X V E0 R' ? Hs; subst.
    pose proof (subqual_wf _ _ _ Hs) as [? [HR' ?]].
    pose proof (wf_qua_lc _ _ HR') as Hq.
    simpl. apply sub_all with (L := L `union` singleton X).
    + eauto.
    + intros Y HY.
      assert (HY1 : Y `notin` L) by fsetdec.
      assert (HY2 : Y <> X) by fsetdec.
      specialize (IH2 Y HY1 (Y ~ bind_sub T1 ++ F) X V E0 R' eq_refl Hs).
      simpl in IH2.
      rewrite subst_qqt_open_tqt in IH2 by exact Hq.
      rewrite subst_qqt_open_tqt in IH2 by exact Hq.
      exact IH2.
  - intros L E S1 S2 T1 T2 H1 H2 IH2 F X V E0 R' ? Hs; subst.
    pose proof (subqual_wf _ _ _ Hs) as [? [HR' ?]].
    pose proof (wf_qua_lc _ _ HR') as Hq.
    simpl. apply sub_qall with (L := L `union` singleton X).
    + eapply subqual_subst_qb; eauto.
    + intros Y HY.
      assert (HY1 : Y `notin` L) by fsetdec.
      assert (HY2 : Y <> X) by fsetdec.
      specialize (IH2 Y HY1 (Y ~ bind_qua T1 ++ F) X V E0 R' eq_refl Hs).
      simpl in IH2.
      rewrite subst_qqt_open_qqt in IH2 by exact Hq.
      rewrite subst_qqt_open_qqt in IH2 by exact Hq.
      simpl in IH2. destruct (Y == X); [congruence|].
      exact IH2.
  - intros E S1 S2 T1 T2 H1 IH1 H2 IH2 F X V E0 R' ? Hs; subst.
    simpl. apply sub_sum; eauto.
  - intros E S1 S2 T1 T2 H1 IH1 H2 IH2 F X V E0 R' ? Hs; subst.
    simpl. apply sub_pair; eauto.
  - intros E Q1 T1 Q2 T2 Hq H IH F X V E0 R' ? Hs; subst.
    simpl. apply sub_qtyp_qtyp; eauto.
    eapply subqual_subst_qb; eauto.
Qed.

Lemma sub_subst_tb : forall F X V E S T T',
  sub (F ++ X ~ bind_sub V ++ E) S T -> sub E T' V ->
  sub (map (subst_tb X T') F ++ E) (subst_tt X T' S) (subst_tt X T' T).
Proof.
  intros. destruct c2_sub_tb_mut as [H1 _]. eapply H1; eauto.
Qed.

Lemma subqtype_subst_tb : forall F X V E S T T',
  subqtype (F ++ X ~ bind_sub V ++ E) S T -> sub E T' V ->
  subqtype (map (subst_tb X T') F ++ E) (subst_tqt X T' S) (subst_tqt X T' T).
Proof.
  intros. destruct c2_sub_tb_mut as [_ H1]. eapply H1; eauto.
Qed.

Lemma sub_subst_qb : forall F X V E S T R',
  sub (F ++ X ~ bind_qua V ++ E) S T -> subqual E R' V ->
  sub (map (subst_qb X R') F ++ E) (subst_qt X R' S) (subst_qt X R' T).
Proof.
  intros. destruct c2_sub_qb_mut as [H1 _]. eapply H1; eauto.
Qed.

Lemma subqtype_subst_qb : forall F X V E S T R',
  subqtype (F ++ X ~ bind_qua V ++ E) S T -> subqual E R' V ->
  subqtype (map (subst_qb X R') F ++ E) (subst_qqt X R' S) (subst_qqt X R' T).
Proof.
  intros. destruct c2_sub_qb_mut as [_ H1]. eapply H1; eauto.
Qed.


(* ========== Segment D1: typing regularity ========== *)

(* ---- helpers ---- *)

Lemma d1_inv_typ : forall x V E,
  wf_env (x ~ bind_typ V ++ E) -> wf_env E /\ wf_qtyp E V /\ x `notin` dom E.
Proof. intros x V E H. inversion H; subst; auto. Qed.

Lemma d1_inv_sub : forall x V E,
  wf_env (x ~ bind_sub V ++ E) -> wf_env E /\ wf_typ E V /\ x `notin` dom E.
Proof. intros x V E H. inversion H; subst; auto. Qed.

Lemma d1_inv_qua : forall x V E,
  wf_env (x ~ bind_qua V ++ E) -> wf_env E /\ wf_qua E V /\ x `notin` dom E.
Proof. intros x V E H. inversion H; subst; auto. Qed.

Lemma d1_str_qua : forall x V E Q,
  wf_qua (x ~ bind_typ V ++ E) Q -> wf_qua E Q.
Proof.
  intros. eapply wf_qua_kinds; [ | eassumption ].
  exact (env_kinds_strengthen nil x V E).
Qed.

Lemma d1_str_typ : forall x V E T,
  wf_typ (x ~ bind_typ V ++ E) T -> wf_typ E T.
Proof.
  intros. eapply wf_typ_kinds; [ | eassumption ].
  exact (env_kinds_strengthen nil x V E).
Qed.

Lemma d1_str_qtyp : forall x V E T,
  wf_qtyp (x ~ bind_typ V ++ E) T -> wf_qtyp E T.
Proof.
  intros. eapply wf_qtyp_kinds; [ | eassumption ].
  exact (env_kinds_strengthen nil x V E).
Qed.

Lemma d1_str_qua_sub : forall x V E Q,
  wf_qua (x ~ bind_sub V ++ E) Q -> wf_qua E Q.
Proof.
  intros x V E Q H. remember (x ~ bind_sub V ++ E) as E0 eqn:Heq.
  induction H; subst; try (constructor; auto; fail).
  eapply wf_qua_fvar. apply binds_cons_1 in H. destruct H as [[? ?] | ?]; [congruence | eassumption].
Qed.

Lemma d1_inv_qtyp : forall E Q T,
  wf_qtyp E (qtyp_qtyp Q T) -> wf_qua E Q /\ wf_typ E T.
Proof. intros E Q T H. inversion H; subst; auto. Qed.

Lemma d1_inv_arrow : forall E T1 T2,
  wf_typ E (typ_arrow T1 T2) -> wf_qtyp E T1 /\ wf_qtyp E T2.
Proof. intros E T1 T2 H. inversion H; subst; auto. Qed.

Lemma d1_inv_sum : forall E T1 T2,
  wf_typ E (typ_sum T1 T2) -> wf_qtyp E T1 /\ wf_qtyp E T2.
Proof. intros E T1 T2 H. inversion H; subst; auto. Qed.

Lemma d1_inv_pair : forall E T1 T2,
  wf_typ E (typ_pair T1 T2) -> wf_qtyp E T1 /\ wf_qtyp E T2.
Proof. intros E T1 T2 H. inversion H; subst; auto. Qed.

Lemma d1_wf_open_tqt : forall E Q T1 T2 T,
  wf_env E -> wf_qtyp E (qtyp_qtyp Q (typ_all T1 T2)) -> wf_typ E T ->
  wf_qtyp E (open_tqt T2 T).
Proof.
  intros E Q T1 T2 T WE H HT.
  destruct (d1_inv_qtyp _ _ _ H) as [_ H1].
  inversion H1; subst.
  pick fresh X for (L `union` fv_tqt T2 `union` dom E).
  assert (Fr1 : X `notin` L) by auto.
  assert (Fr2 : X `notin` fv_tqt T2) by auto.
  assert (Fr3 : X `notin` dom E) by auto.
  pose proof (H5 X Fr1) as W.
  assert (Hu : uniq (nil ++ X ~ bind_sub T1 ++ E)).
  { simpl. constructor; auto. apply wf_env_uniq; auto. }
  pose proof (wf_qtyp_subst_tb nil X T1 E _ T Hu W HT) as K.
  simpl in K.
  rewrite (subst_tqt_intro X T2 T Fr2 (wf_typ_lc _ _ HT)).
  exact K.
Qed.

Lemma d1_wf_open_qqt : forall E Q Q1 T2 R,
  wf_env E -> wf_qtyp E (qtyp_qtyp Q (typ_qall Q1 T2)) -> wf_qua E R ->
  wf_qtyp E (open_qqt T2 R).
Proof.
  intros E Q Q1 T2 R WE H HR.
  destruct (d1_inv_qtyp _ _ _ H) as [_ H1].
  inversion H1; subst.
  pick fresh X for (L `union` fv_qqt T2 `union` dom E).
  assert (Fr1 : X `notin` L) by auto.
  assert (Fr2 : X `notin` fv_qqt T2) by auto.
  assert (Fr3 : X `notin` dom E) by auto.
  pose proof (H5 X Fr1) as W.
  assert (Hu : uniq (nil ++ X ~ bind_qua Q1 ++ E)).
  { simpl. constructor; auto. apply wf_env_uniq; auto. }
  pose proof (wf_qtyp_subst_qb nil X Q1 E _ R Hu W HR) as K.
  simpl in K.
  rewrite (subst_qqt_intro X T2 R Fr2 (wf_qua_lc _ _ HR)).
  exact K.
Qed.

Lemma typing_wf : forall E Q e T,
  typing E Q e T -> wf_env E /\ wf_qua E Q /\ wf_qtyp E T.
Proof.
  intros E Q e T Ht.
  induction Ht as
    [ E P i W WP
    | E x T W B
    | L E P V e1 T1 Hb IH
    | Q T1 E e1 e2 T2 H1 IH1 H2 IH2
    | L E P V e1 T1 Hb IH
    | Q T1 E e1 T T2 H IH Hs
    | L E P Q e1 T1 WP Hb IH
    | Q E e1 Q1 T H IH Hs
    | S E Q e T H IH Hs
    | E Q R e T H IH Hs
    | L T1 T2 e1 e2 E Q H1 IH1 Hb IHb
    | T1 T2 P e1 E Q WP H IH WT
    | T1 T2 P e1 E Q WP H IH WT
    | L T1 T2 P T e1 e2 e3 E Q H IH Hb1 IHb1 Hb2 IHb2
    | T1 T2 P e1 e2 E Q WP H1 IH1 H2 IH2
    | Q T1 T2 P e E H IH
    | Q T1 T2 P e E H IH
    | E R Q T P e H IH Hs
    | E R Q T P e H IH Hs
    | E R Q T P e H IH Hs
    | E b W
    | E R Q e1 e2 e3 T H1 IH1 H2 IH2 H3 IH3 ].
  - (* int *)
    repeat split; auto. constructor; auto. constructor.
  - repeat split; auto. constructor. eapply binds_typ_wf; eauto.
  - (* abs *)
    pick fresh x for L. destruct (IH x Fr) as [W [WP WT]].
    destruct (d1_inv_typ _ _ _ W) as [WE [WV Hx]].
    assert (wf_qua E P) by (eapply d1_str_qua; eauto).
    assert (wf_qtyp E T1) by (eapply d1_str_qtyp; eauto).
    repeat split; auto.
    constructor; auto. constructor; auto.
  - (* app *)
    destruct IH1 as [WE [WQ WT]].
    destruct (d1_inv_qtyp _ _ _ WT) as [_ WT'].
    destruct (d1_inv_arrow _ _ _ WT'). repeat split; auto.
  - (* tabs *)
    pick fresh x for L. destruct (IH x Fr) as [W [WP WT]].
    destruct (d1_inv_sub _ _ _ W) as [WE [WV Hx]].
    assert (wf_qua E P) by (eapply d1_str_qua_sub; eauto).
    repeat split; auto.
    constructor; auto.
    apply (wf_typ_all L); auto.
        intros X HX. destruct (IH X HX) as [_ [_ ?]]. auto.
  - (* tapp *)
    destruct IH as [WE [WQ WT]].
    repeat split; auto.
    destruct (sub_wf _ _ _ Hs) as [_ [? _]]. eapply d1_wf_open_tqt; eauto.
  - (* qabs *)
    pick fresh x for L. destruct (IH x Fr) as [W [_ _]].
    destruct (d1_inv_qua _ _ _ W) as [WE [WV Hx]].
    repeat split; auto.
    constructor; auto.
    apply (wf_typ_qall L); auto.
    intros X HX. destruct (IH X HX) as [_ [_ ?]]. auto.
  - (* qapp *)
    destruct IH as [WE [WQ WT]].
    repeat split; auto.
    eapply d1_wf_open_qqt; eauto.
  - (* sub *)
    destruct IH as [WE [WQ WT]].
    destruct (subqtype_wf _ _ _ Hs) as [_ [_ ?]]. auto.
  - destruct IH as [WE [WQ WT]].
    destruct (subqual_wf _ _ _ Hs) as [_ [_ ?]]. auto.
  - (* let *)
    destruct IH1 as [WE [WQ WT]].
    pick fresh x for L. destruct (IHb x Fr) as [_ [_ ?]].
    repeat split; auto. eapply d1_str_qtyp; eauto.
  - (* inl *)
    destruct IH as [WE [WQ WT']].
    repeat split; auto. constructor; auto.
  - destruct IH as [WE [WQ WT']].
    repeat split; auto. constructor; auto.
  - (* case *)
    destruct IH as [WE [WQ WT']].
    pick fresh x for L. destruct (IHb1 x Fr) as [_ [_ ?]].
    repeat split; auto. eapply d1_str_qtyp; eauto.
  - (* pair *)
    destruct IH1 as [WE [WQ WT1]]. destruct IH2 as [_ [_ WT2]].
    repeat split; auto. constructor; auto.
  - (* first *)
    destruct IH as [WE [WQ WT]].
    destruct (d1_inv_qtyp _ _ _ WT) as [_ WT'].
    destruct (d1_inv_pair _ _ _ WT'). repeat split; auto.
  - destruct IH as [WE [WQ WT]].
    destruct (d1_inv_qtyp _ _ _ WT) as [_ WT'].
    destruct (d1_inv_pair _ _ _ WT'). repeat split; auto.
  - (* upqual *)
    destruct IH as [WE [WQ WT]].
    destruct (d1_inv_qtyp _ _ _ WT) as [_ WT'].
    destruct (subqual_wf _ _ _ Hs) as [_ [_ ?]].
    repeat split; auto.
  - (* check *)
    destruct IH as [WE [WQ WT]]. exact (conj WE (conj WQ WT)).
  - (* without *)
    destruct IH as [WE [WQ WT]]. exact (conj WE (conj WQ WT)).
  - (* do *)
    refine (conj W (conj _ _)); repeat constructor.
  - (* if0 *)
    destruct IH1 as [WE [WQ WT1]]. destruct IH2 as [_ [_ WT2]].
    repeat split; auto.
Qed.

Lemma d1_inv_neg : forall E P, wf_qua E (qua_negate P) -> wf_qua E P.
Proof. intros E P H. inversion H; subst; auto. Qed.

Lemma typing_expr : forall E Q e T, typing E Q e T -> expr e.
Proof.
  intros E Q e T Ht.
  induction Ht as
    [ E P i W WP
    | E x T W B
    | L E P V e1 T1 Hb IH
    | Q T1 E e1 e2 T2 H1 IH1 H2 IH2
    | L E P V e1 T1 Hb IH
    | Q T1 E e1 T T2 H IH Hs
    | L E P Q e1 T1 WP Hb IH
    | Q E e1 Q1 T H IH Hs
    | S E Q e T H IH Hs
    | E Q R e T H IH Hs
    | L T1 T2 e1 e2 E Q H1 IH1 Hb IHb
    | T1 T2 P e1 E Q WP H IH WT
    | T1 T2 P e1 E Q WP H IH WT
    | L T1 T2 P T e1 e2 e3 E Q H IH Hb1 IHb1 Hb2 IHb2
    | T1 T2 P e1 e2 E Q WP H1 IH1 H2 IH2
    | Q T1 T2 P e E H IH
    | Q T1 T2 P e E H IH
    | E R Q T P e H IH Hs
    | E R Q T P e H IH Hs
    | E R Q T P e H IH Hs
    | E b W
    | E R Q e1 e2 e3 T H1 IH1 H2 IH2 H3 IH3 ].
  - constructor. eapply wf_qua_lc; eauto.
  - constructor.
  - pick fresh x for L.
    destruct (typing_wf _ _ _ _ (Hb x Fr)) as [W [WP _]].
    destruct (d1_inv_typ _ _ _ W) as [_ [WV _]].
    apply (expr_abs L); auto.
    + eapply wf_qua_lc; eauto.
    + eapply wf_qtyp_lc; eauto.
    + eapply wf_qua_lc; eauto.
  - constructor; auto.
  - pick fresh x for L.
    destruct (typing_wf _ _ _ _ (Hb x Fr)) as [W [WP _]].
    destruct (d1_inv_sub _ _ _ W) as [_ [WV _]]. 
    apply (expr_tabs L); auto.
    + eapply wf_qua_lc; eauto.
    + eapply wf_typ_lc; eauto.
  - constructor; auto.
    destruct (sub_wf _ _ _ Hs) as [_ [? _]]. eapply wf_typ_lc; eauto.
  - pick fresh x for L.
    destruct (typing_wf _ _ _ _ (Hb x Fr)) as [W _].
    destruct (d1_inv_qua _ _ _ W) as [_ [WV _]].
    apply (expr_qabs L); auto.
    + eapply wf_qua_lc; eauto.
    + eapply wf_qua_lc; eauto.
  - constructor; auto.
    destruct (typing_wf _ _ _ _ H) as [_ [? _]]. eapply wf_qua_lc; eauto.
  - auto.
  - auto.
  - apply (expr_let L); auto.
  - constructor; auto. eapply wf_qua_lc; eauto.
  - constructor; auto. eapply wf_qua_lc; eauto.
  - apply (expr_case L); auto.
  - constructor; auto. eapply wf_qua_lc; eauto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
    destruct (subqual_wf _ _ _ Hs) as [_ [_ ?]]. eapply wf_qua_lc; eauto.
  - constructor; auto.
    destruct (subqual_wf _ _ _ Hs) as [_ [_ ?]]. eapply wf_qua_lc; eauto.
  - constructor; auto.
    destruct (subqual_wf _ _ _ Hs) as [_ [_ ?]]. apply d1_inv_neg in H0.
    eapply wf_qua_lc; eauto.
  - constructor.
  - constructor; auto.
Qed.

Lemma typing_value_bot : forall E Q v T,
  value v -> typing E Q v T -> typing E (qua_base bot) v T.
Proof.
  intros E Q v T Hv Ht. revert Hv.
  induction Ht; intros Hv; try (inversion Hv; fail).
  - constructor; auto.
  - eapply typing_abs; eauto.
  - eapply typing_tabs; eauto.
  - eapply typing_qabs; eauto.
  - eapply typing_sub; eauto.
  - auto.
  - inversion Hv; subst. eapply typing_inl; eauto.
  - inversion Hv; subst. eapply typing_inr; eauto.
  - inversion Hv; subst. eapply typing_pair; eauto.
Qed.

Lemma d1_ext_typ : forall G F E x V,
  wf_env (x ~ bind_typ V ++ G ++ E) -> wf_env (G ++ F ++ E) ->
  x `notin` dom (G ++ F ++ E) ->
  wf_env (x ~ bind_typ V ++ G ++ F ++ E).
Proof.
  intros. apply d1_inv_typ in H as [_ [WV _]].
  constructor; auto. apply wf_qtyp_weaken; auto.
Qed.

Lemma d1_ext_sub : forall G F E x V,
  wf_env (x ~ bind_sub V ++ G ++ E) -> wf_env (G ++ F ++ E) ->
  x `notin` dom (G ++ F ++ E) ->
  wf_env (x ~ bind_sub V ++ G ++ F ++ E).
Proof.
  intros. apply d1_inv_sub in H as [_ [WV _]].
  constructor; auto. apply wf_typ_weaken; auto.
Qed.

Lemma d1_ext_qua : forall G F E x V,
  wf_env (x ~ bind_qua V ++ G ++ E) -> wf_env (G ++ F ++ E) ->
  x `notin` dom (G ++ F ++ E) ->
  wf_env (x ~ bind_qua V ++ G ++ F ++ E).
Proof.
  intros. apply d1_inv_qua in H as [_ [WV _]].
  constructor; auto. apply wf_qua_weaken; auto.
Qed.

Lemma typing_weaken : forall G F E Q e T,
  typing (G ++ E) Q e T -> wf_env (G ++ F ++ E) ->
  typing (G ++ F ++ E) Q e T.
Proof.
  intros G F E Q e T Ht.
  remember (G ++ E) as E1 eqn:Heq. revert G Heq.
  induction Ht as
    [ E1 P i W WP
    | E1 x T W B
    | L E1 P V e1 T1 Hb IH
    | Q T1 E1 e1 e2 T2 H1 IH1 H2 IH2
    | L E1 P V e1 T1 Hb IH
    | Q T1 E1 e1 T T2 H IH Hs
    | L E1 P Q e1 T1 WP Hb IH
    | Q E1 e1 Q1 T H IH Hs
    | S E1 Q e T H IH Hs
    | E1 Q R e T H IH Hs
    | L T1 T2 e1 e2 E1 Q H1 IH1 Hb IHb
    | T1 T2 P e1 E1 Q WP H IH WT
    | T1 T2 P e1 E1 Q WP H IH WT
    | L T1 T2 P T e1 e2 e3 E1 Q H IH Hb1 IHb1 Hb2 IHb2
    | T1 T2 P e1 e2 E1 Q WP H1 IH1 H2 IH2
    | Q T1 T2 P e E1 H IH
    | Q T1 T2 P e E1 H IH
    | E1 R Q T P e H IH Hs
    | E1 R Q T P e H IH Hs
    | E1 R Q T P e H IH Hs
    | E1 b W
    | E1 R Q e1 e2 e3 T H1 IH1 H2 IH2 H3 IH3 ];
    intros G Heq WF; subst.
  - apply typing_int; auto. apply wf_qua_weaken; auto.
  - apply typing_var; auto using binds_weaken.
  - apply (typing_abs (L `union` dom (G ++ F ++ E))). intros x Hx.
    assert (Fr : x `notin` L) by fsetdec.
    assert (Fr' : x `notin` dom (G ++ F ++ E)) by fsetdec.
    destruct (typing_wf _ _ _ _ (Hb x Fr)) as [W _].
    apply (IH x Fr (x ~ bind_typ V ++ G)); [reflexivity | ].
    apply d1_ext_typ; auto.
  - eapply typing_app; eauto.
  - apply (typing_tabs (L `union` dom (G ++ F ++ E))). intros x Hx.
    assert (Fr : x `notin` L) by fsetdec.
    assert (Fr' : x `notin` dom (G ++ F ++ E)) by fsetdec.
    destruct (typing_wf _ _ _ _ (Hb x Fr)) as [W _].
    apply (IH x Fr (x ~ bind_sub V ++ G)); [reflexivity | ].
    apply d1_ext_sub; auto.
  - eapply typing_tapp; eauto. apply sub_weaken; auto.
  - apply (typing_qabs (L `union` dom (G ++ F ++ E))).
    + apply wf_qua_weaken; auto.
    + intros x Hx.
      assert (Fr : x `notin` L) by fsetdec.
      assert (Fr' : x `notin` dom (G ++ F ++ E)) by fsetdec.
      destruct (typing_wf _ _ _ _ (Hb x Fr)) as [W _].
      apply (IH x Fr (x ~ bind_qua Q ++ G)); [reflexivity | ].
      apply d1_ext_qua; auto.
  - eapply typing_qapp; eauto. apply subqual_weaken; auto.
  - eapply typing_sub; eauto. apply subqtype_weaken; auto.
  - eapply typing_subqual; eauto. apply subqual_weaken; auto.
  - destruct (typing_wf _ _ _ _ H1) as [_ [_ WT1]].
    apply (typing_let (L `union` dom (G ++ F ++ E)) T1); [eauto | ].
    intros x Hx.
    assert (Fr : x `notin` L) by fsetdec.
    assert (Fr' : x `notin` dom (G ++ F ++ E)) by fsetdec.
    apply (IHb x Fr (x ~ bind_typ T1 ++ G)); [reflexivity | ].
    apply d1_ext_typ; auto.
    destruct (typing_wf _ _ _ _ (Hb x Fr)) as [W _]. auto.
  - eapply typing_inl; eauto.
    + apply wf_qua_weaken; auto.
    + apply wf_qtyp_weaken; auto.
  - eapply typing_inr; eauto.
    + apply wf_qua_weaken; auto.
    + apply wf_qtyp_weaken; auto.
  - destruct (typing_wf _ _ _ _ H) as [_ [_ WT]].
    destruct (d1_inv_qtyp _ _ _ WT) as [_ WT'].
    destruct (d1_inv_sum _ _ _ WT') as [WT1 WT2].
    apply (typing_case (L `union` dom (G ++ F ++ E)) T1 T2 P); [eauto | | ].
    + intros x Hx.
      assert (Fr : x `notin` L) by fsetdec.
      assert (Fr' : x `notin` dom (G ++ F ++ E)) by fsetdec.
      apply (IHb1 x Fr (x ~ bind_typ T1 ++ G)); [reflexivity | ].
      apply d1_ext_typ; auto.
      destruct (typing_wf _ _ _ _ (Hb1 x Fr)) as [W _]. auto.
    + intros x Hx.
      assert (Fr : x `notin` L) by fsetdec.
      assert (Fr' : x `notin` dom (G ++ F ++ E)) by fsetdec.
      apply (IHb2 x Fr (x ~ bind_typ T2 ++ G)); [reflexivity | ].
      apply d1_ext_typ; auto.
      destruct (typing_wf _ _ _ _ (Hb2 x Fr)) as [W _]. auto.
  - eapply typing_pair; eauto. apply wf_qua_weaken; auto.
  - eapply typing_first; eauto.
  - eapply typing_second; eauto.
  - eapply typing_upqual; eauto. apply subqual_weaken; auto.
  - eapply typing_check; eauto. apply subqual_weaken; auto.
  - eapply typing_without; eauto. apply subqual_weaken; auto.
  - apply typing_do; auto.
  - eapply typing_if0; eauto.
Qed.


(* ========== Segment D2a: term substitution in typing ========== *)

Lemma d2a_wf_qua : forall F x V E Q,
  wf_qua (F ++ x ~ bind_typ V ++ E) Q -> wf_qua (F ++ E) Q.
Proof. intros. eapply wf_qua_kinds; [apply env_kinds_strengthen | eassumption]. Qed.

Lemma d2a_wf_qtyp : forall F x V E T,
  wf_qtyp (F ++ x ~ bind_typ V ++ E) T -> wf_qtyp (F ++ E) T.
Proof. intros. eapply wf_qtyp_kinds; [apply env_kinds_strengthen | eassumption]. Qed.

Lemma d2a_open_ee : forall z u e (y : atom),
  expr u -> y <> z ->
  open_ee (subst_ee z u e) y = subst_ee z u (open_ee e y).
Proof.
  intros. rewrite subst_ee_open_ee by assumption. simpl.
  destruct (y == z); [congruence | reflexivity].
Qed.

Ltac d2a_ih :=
  match goal with
  | IH : forall (F : env) (x : atom) (V : qtyp) (E : env) (v : exp),
      _ = _ -> _ -> _ |- _ =>
    eapply IH; [reflexivity | eassumption]
  end.

Ltac d2a_fin := first [d2a_ih | eauto using wf_env_strengthen, d2a_wf_qua, d2a_wf_qtyp,
  sub_strengthen, subqtype_strengthen, subqual_strengthen].

Lemma d2a_main : forall G Q e T,
  typing G Q e T ->
  forall F x V E v,
  G = F ++ x ~ bind_typ V ++ E ->
  typing E (qua_base bot) v V ->
  typing (F ++ E) Q (subst_ee x v e) T.
Proof.
  induction 1; intros F0 x0 V0 E0 v0 HG Hv; subst; simpl.
  - (* int *)
    apply typing_int; eauto using wf_env_strengthen, d2a_wf_qua.
  - (* var *)
    destruct (x == x0) as [-> | Hne].
    + assert (Hu : uniq (F0 ++ x0 ~ bind_typ V0 ++ E0)) by (apply wf_env_uniq; auto).
      assert (Hb : bind_typ T = bind_typ V0) by exact (binds_mid_eq binding x0 _ _ E0 F0 H0 Hu).
      injection Hb as Hb; subst.
      destruct (typing_wf _ _ _ _ Hv) as [Hw _].
      eapply (typing_weaken nil F0 E0); auto.
      try (simpl_env; eauto using wf_env_strengthen).
    + apply typing_var; [eauto using wf_env_strengthen | eapply binds_remove_mid; eauto].
  - (* abs *)
    apply typing_abs with (L := L `union` {{x0}}).
    intros y Hy.
    assert (y <> x0) by fsetdec.
    rewrite (d2a_open_ee x0 v0 _ y) by first [eapply typing_expr; eauto | assumption].
    rewrite_env ((y ~ bind_typ V ++ F0) ++ E0).
    refine (H0 y _ (y ~ _ ++ F0) x0 V0 E0 v0 _ Hv); [fsetdec | simpl_env; reflexivity].
  - (* app *)
    eapply typing_app; d2a_fin.
  - (* tabs *)
    apply typing_tabs with (L := L `union` {{x0}}).
    intros y Hy.
    rewrite <- subst_ee_open_te by (eapply typing_expr; eauto).
    rewrite_env ((y ~ bind_sub V ++ F0) ++ E0).
    refine (H0 y _ (y ~ _ ++ F0) x0 V0 E0 v0 _ Hv); [fsetdec | simpl_env; reflexivity].
  - (* tapp *)
    eapply typing_tapp; d2a_fin.
  - (* qabs *)
    apply typing_qabs with (L := L `union` {{x0}}).
    + eauto using d2a_wf_qua.
    + intros y Hy.
      rewrite <- subst_ee_open_qe by (eapply typing_expr; eauto).
      rewrite_env ((y ~ bind_qua Q ++ F0) ++ E0).
      refine (H1 y _ (y ~ _ ++ F0) x0 V0 E0 v0 _ Hv); [fsetdec | simpl_env; reflexivity].
  - (* qapp *)
    eapply typing_qapp; d2a_fin.
  - (* sub *)
    eapply typing_sub; d2a_fin.
  - (* subqual *)
    eapply typing_subqual; d2a_fin.
  - (* let *)
    apply typing_let with (L := L `union` {{x0}}) (T1 := T1).
    + d2a_ih.
    + intros y Hy.
      assert (y <> x0) by fsetdec.
      rewrite (d2a_open_ee x0 v0 _ y) by first [eapply typing_expr; eauto | assumption].
      rewrite_env ((y ~ bind_typ T1 ++ F0) ++ E0).
      refine (H1 y _ (y ~ _ ++ F0) x0 V0 E0 v0 _ Hv); [fsetdec | simpl_env; reflexivity].
  - (* inl *)
    eapply typing_inl; d2a_fin.
  - (* inr *)
    eapply typing_inr; d2a_fin.
  - (* case *)
    apply typing_case with (L := L `union` {{x0}}) (T1 := T1) (T2 := T2) (P := P).
    + d2a_ih.
    + intros y Hy.
      assert (y <> x0) by fsetdec.
      rewrite (d2a_open_ee x0 v0 _ y) by first [eapply typing_expr; eauto | assumption].
      rewrite_env ((y ~ bind_typ T1 ++ F0) ++ E0).
      refine (H1 y _ (y ~ _ ++ F0) x0 V0 E0 v0 _ Hv); [fsetdec | simpl_env; reflexivity].
    + intros y Hy.
      assert (y <> x0) by fsetdec.
      rewrite (d2a_open_ee x0 v0 _ y) by first [eapply typing_expr; eauto | assumption].
      rewrite_env ((y ~ bind_typ T2 ++ F0) ++ E0).
      refine (H3 y _ (y ~ _ ++ F0) x0 V0 E0 v0 _ Hv); [fsetdec | simpl_env; reflexivity].
  - (* pair *)
    eapply typing_pair; d2a_fin.
  - eapply typing_first; d2a_fin.
  - eapply typing_second; d2a_fin.
  - eapply typing_upqual; d2a_fin.
  - eapply typing_check; d2a_fin.
  - eapply typing_without; d2a_fin.
  - apply typing_do; d2a_fin.
  - eapply typing_if0; d2a_fin.
Qed.

Lemma typing_subst_ee : forall F x V E Q e T v,
  typing (F ++ x ~ bind_typ V ++ E) Q e T ->
  typing E (qua_base bot) v V ->
  typing (F ++ E) Q (subst_ee x v e) T.
Proof. intros. eapply d2a_main; eauto. Qed.

Lemma typing_open_ee : forall L E Q V e T v,
  (forall x : atom, x `notin` L ->
     typing (x ~ bind_typ V ++ E) Q (open_ee e x) T) ->
  typing E (qua_base bot) v V ->
  typing E Q (open_ee e v) T.
Proof.
  intros L E Q V e T v H Hv.
  pose proof (typing_expr _ _ _ _ Hv) as Hexpr.
  pick fresh x for (L `union` fv_ee e).
  rewrite (subst_ee_intro x e v) by auto.
  rewrite_env (nil ++ E).
  eapply typing_subst_ee with (V := V); eauto.
Qed.



(* ========== Segment D2b: type substitution in typing ========== *)

Lemma d2b_wf_env_of_typing : forall E Q e T, typing E Q e T -> wf_env E.
Proof. intros. destruct (typing_wf _ _ _ _ H). auto. Qed.

Lemma d2b_subst_tt_fvar_ne : forall (x X : atom) U,
  x <> X -> subst_tt X U (typ_fvar x) = typ_fvar x.
Proof. intros. simpl. destruct (x == X); [congruence | reflexivity]. Qed.

Ltac d2b_uniq :=
  match goal with
  | Hx : typing _ _ _ _ |- _ =>
      let Hu := fresh "Hu" in
      pose proof (wf_env_uniq _ (d2b_wf_env_of_typing _ _ _ _ Hx)) as Hu
  end.

Lemma typing_subst_te : forall F X V E Q e T T',
  typing (F ++ X ~ bind_sub V ++ E) Q e T -> sub E T' V ->
  typing (map (subst_tb X T') F ++ E) Q (subst_te X T' e) (subst_tqt X T' T).
Proof.
  intros F X V E Q e T T' H Hs.
  assert (HT' : type T').
  { destruct (sub_wf _ _ _ Hs) as [? [? ?]]. eauto using wf_typ_lc. }
  assert (HwT' : wf_typ E T').
  { destruct (sub_wf _ _ _ Hs) as [? [? ?]]. auto. }
  remember (F ++ X ~ bind_sub V ++ E) as G eqn:HeqG.
  revert F HeqG.
  induction H; intros F0 HeqG; subst; simpl.
  - (* int *)
    constructor.
    + eapply wf_env_subst_tb; eauto.
    + eapply wf_qua_subst_tb; eauto using wf_env_uniq.
  - (* var *)
    assert (Hu := wf_env_uniq _ H).
    apply binds_app_iff in H0.
    destruct H0 as [H0 | H0].
    + constructor.
      * eapply wf_env_subst_tb; eauto.
      * apply binds_app_2.
        change (bind_typ (subst_tqt X T' T)) with (subst_tb X T' (bind_typ T)).
        apply binds_map_2; auto.
    + apply binds_app_iff in H0 as [H0 | H0].
      * apply binds_one_iff in H0 as [? ?]. discriminate.
      * assert (Hwf : wf_qtyp E T).
        { eapply binds_typ_wf; [| eauto].
          eapply wf_env_split with (G := X ~ bind_sub V).
          eapply wf_env_split with (G := F0). eauto. }
        assert (HXE : X `notin` dom E) by (eapply fresh_mid_tail; eauto).
        destruct (wf_qtyp_fv _ _ Hwf) as [Hf _].
        rewrite subst_tqt_fresh; [| intro Hin; apply HXE; apply Hf; auto].
        constructor.
        -- eapply wf_env_subst_tb; eauto.
        -- apply binds_app_r; auto.
  - (* abs *)
    apply typing_abs with (L := L `union` {{X}}).
    intros x Hx.
    specialize (H0 x ltac:(fsetdec) (x ~ bind_typ V0 ++ F0) eq_refl).
    rewrite subst_te_open_ee in H0 by auto. simpl in H0. exact H0.
  - (* app *)
    eapply typing_app.
    + exact (IHtyping1 F0 eq_refl).
    + apply IHtyping2; auto.
  - (* tabs *)
    apply typing_tabs with (L := L `union` {{X}}).
    intros x Hx.
    specialize (H0 x ltac:(fsetdec) (x ~ bind_sub V0 ++ F0) eq_refl).
    rewrite subst_te_open_te in H0 by auto.
    rewrite subst_tqt_open_tqt in H0 by auto.
    rewrite d2b_subst_tt_fvar_ne in H0 by fsetdec. simpl in H0. exact H0.
  - (* tapp *)
    rewrite subst_tqt_open_tqt by auto.
    eapply typing_tapp.
    + apply IHtyping; auto.
    + exact (sub_subst_tb F0 X V E _ _ T' H0 Hs).
  - (* qabs *)
    assert (Hu : uniq (F0 ++ X ~ bind_sub V ++ E)).
    { pick fresh y for L.
      apply wf_env_uniq.
      eapply (wf_env_split (y ~ _)).
      eapply d2b_wf_env_of_typing. eapply H0. fsetdec. }
    apply typing_qabs with (L := L `union` {{X}}).
    + eapply wf_qua_subst_tb; eauto.
    + intros x Hx.
      specialize (H1 x ltac:(fsetdec) (x ~ _ ++ F0) eq_refl).
      rewrite subst_te_open_qe in H1 by auto.
      rewrite subst_tqt_open_qqt in H1 by auto.
      simpl in H1. exact H1.
  - (* qapp *)
    rewrite subst_tqt_open_qqt by auto.
    eapply typing_qapp.
    + apply IHtyping; auto.
    + eapply subqual_subst_tb; eauto.
  - (* sub *)
    eapply typing_sub.
    + apply IHtyping; auto.
    + eapply subqtype_subst_tb; eauto.
  - (* subqual *)
    eapply typing_subqual.
    + apply IHtyping; auto.
    + eapply subqual_subst_tb; eauto.
  - (* let *)
    apply typing_let with (L := L `union` {{X}}) (T1 := subst_tqt X T' T1).
    + apply IHtyping; auto.
    + intros x Hx.
      specialize (H1 x ltac:(fsetdec) (x ~ bind_typ T1 ++ F0) eq_refl).
      rewrite subst_te_open_ee in H1 by auto. simpl in H1. exact H1.
  - (* inl *)
    d2b_uniq.
    constructor.
    + eapply wf_qua_subst_tb; eauto.
    + apply IHtyping; auto.
    + eapply wf_qtyp_subst_tb; eauto.
  - (* inr *)
    d2b_uniq.
    constructor.
    + eapply wf_qua_subst_tb; eauto.
    + apply IHtyping; auto.
    + eapply wf_qtyp_subst_tb; eauto.
  - (* case *)
    apply typing_case with (L := L `union` {{X}}) (P := P) (T1 := subst_tqt X T' T1) (T2 := subst_tqt X T' T2).
    + exact (IHtyping F0 eq_refl).
    + intros x Hx.
      specialize (H1 x ltac:(fsetdec) (x ~ bind_typ T1 ++ F0) eq_refl).
      rewrite subst_te_open_ee in H1 by auto. simpl in H1. exact H1.
    + intros x Hx.
      specialize (H3 x ltac:(fsetdec) (x ~ bind_typ T2 ++ F0) eq_refl).
      rewrite subst_te_open_ee in H3 by auto. simpl in H3. exact H3.
  - (* pair *)
    d2b_uniq.
    constructor.
    + eapply wf_qua_subst_tb; eauto.
    + apply IHtyping1; auto.
    + apply IHtyping2; auto.
  - (* first *)
    eapply typing_first. exact (IHtyping F0 eq_refl).
  - (* second *)
    eapply typing_second. exact (IHtyping F0 eq_refl).
  - (* upqual *)
    eapply typing_upqual.
    + exact (IHtyping F0 eq_refl).
    + eapply subqual_subst_tb; eauto.
  - (* check *)
    eapply typing_check.
    + exact (IHtyping F0 eq_refl).
    + eapply subqual_subst_tb; eauto.
  - (* without *)
    eapply typing_without.
    + exact (IHtyping F0 eq_refl).
    + eapply subqual_subst_tb; eauto.
  - (* do *)
    constructor. eapply wf_env_subst_tb; eauto.
  - (* if0 *)
    eapply typing_if0.
    + exact (IHtyping1 F0 eq_refl).
    + apply IHtyping2; auto.
    + apply IHtyping3; auto.
Qed.

Lemma typing_open_te : forall L E Q V e T T',
  (forall X : atom, X `notin` L ->
     typing (X ~ bind_sub V ++ E) Q (open_te e X) (open_tqt T X)) ->
  sub E T' V ->
  typing E Q (open_te e T') (open_tqt T T').
Proof.
  intros L E Q V e T T' H Hs.
  assert (HT' : type T').
  { destruct (sub_wf _ _ _ Hs) as [? [? ?]]. eauto using wf_typ_lc. }
  pick fresh X for (L `union` fv_te e `union` fv_tqt T `union` dom E).
  specialize (H X ltac:(auto)).
  eapply typing_subst_te with (F := nil) (T' := T') in H; [| exact Hs].
  simpl in H.
  rewrite (subst_te_intro X e T') by auto.
  rewrite (subst_tqt_intro X T T') by auto.
  exact H.
Qed.


(* ========== Segment D2c: qualifier substitution in typing ========== *)

Lemma d2c_wf_env_qb : forall V E R',
  subqual E R' V -> wf_qua E R'.
Proof.
  intros. destruct (subqual_wf _ _ _ H) as [? [? ?]]. auto.
Qed.

Lemma d2c_qual : forall V E R',
  subqual E R' V -> qual R'.
Proof.
  intros. eapply wf_qua_lc. eapply d2c_wf_env_qb; eauto.
Qed.

Lemma d2c_wf_qua : forall F X V E Q R',
  wf_env (F ++ X ~ bind_qua V ++ E) -> subqual E R' V ->
  wf_qua (F ++ X ~ bind_qua V ++ E) Q ->
  wf_qua (map (subst_qb X R') F ++ E) (subst_qq X R' Q).
Proof.
  intros. eapply wf_qua_subst_qb; eauto using wf_env_uniq, d2c_wf_env_qb.
Qed.

Lemma d2c_wf_qtyp : forall F X V E T R',
  wf_env (F ++ X ~ bind_qua V ++ E) -> subqual E R' V ->
  wf_qtyp (F ++ X ~ bind_qua V ++ E) T ->
  wf_qtyp (map (subst_qb X R') F ++ E) (subst_qqt X R' T).
Proof.
  intros. eapply wf_qtyp_subst_qb; eauto using wf_env_uniq, d2c_wf_env_qb.
Qed.

Lemma d2c_wf_env : forall F X V E R',
  wf_env (F ++ X ~ bind_qua V ++ E) -> subqual E R' V ->
  wf_env (map (subst_qb X R') F ++ E).
Proof.
  intros. eapply wf_env_subst_qb; eauto using d2c_wf_env_qb.
Qed.

Lemma d2c_X_notin : forall F X V E,
  wf_env (F ++ X ~ bind_qua V ++ E) -> X `notin` dom E.
Proof.
  intros. apply wf_env_split in H. simpl_env in H.
  inversion H; subst. auto.
Qed.

Ltac d2c_fin IH := first [exact IH | (simpl_env in IH; exact IH)].

Lemma typing_subst_qe : forall F X V E Q e T R',
  typing (F ++ X ~ bind_qua V ++ E) Q e T -> subqual E R' V ->
  typing (map (subst_qb X R') F ++ E) (subst_qq X R' Q)
         (subst_qe X R' e) (subst_qqt X R' T).
Proof.
  intros F X V E Q e T R' Ht Hsq.
  assert (Hq : qual R') by (eapply d2c_qual; eauto).
  remember (F ++ X ~ bind_qua V ++ E) as G eqn:HeqG.
  generalize dependent F.
  induction Ht as
    [ E' P i H1 H2
    | E' x T H1 H2
    | L E' P V0 e1 T1 H IH
    | Q T1 E' e1 e2 T2 H1 IH1 H2 IH2
    | L E' P V0 e1 T1 H IH
    | Q T1 E' e1 T T2 H IH Hs
    | L E' P Q0 e1 T1 Hw H IH
    | Q E' e1 Q1 T H IH Hs
    | S E' Q e T H IH Hs
    | E' Q R e T H IH Hs
    | L T1 T2 e1 e2 E' Q H IH H2 IH2
    | T1 T2 P e1 E' Q Hw H IH Hw2
    | T1 T2 P e1 E' Q Hw H IH Hw2
    | L T1 T2 P T e1 e2 e3 E' Q H IH H2 IH2 H3 IH3
    | T1 T2 P e1 e2 E' Q Hw H1 IH1 H2 IH2
    | Q T1 T2 P e E' H IH
    | Q T1 T2 P e E' H IH
    | E' R Q T P e H IH Hs
    | E' R Q T P e H IH Hs
    | E' R Q T P e H IH Hs
    | E' b Hw
    | E' R Q e1 e2 e3 T H1 IH1 H2 IH2 H3 IH3 ];
    intros F0 HeqG; subst.
  - (* int *)
    simpl. constructor; eauto using d2c_wf_env, d2c_wf_qua.
  - (* var *)
    simpl. constructor; [eauto using d2c_wf_env|].
    destruct (binds_app_1 _ _ _ _ _ H2) as [Hb | Hb].
    + apply binds_app_2. apply (binds_map_2 _ _ (subst_qb X R')) in Hb. exact Hb.
    + apply binds_app_3.
      destruct (binds_app_1 _ _ _ _ _ Hb) as [Hb1 | Hb1].
      * apply binds_one_iff in Hb1. destruct Hb1 as [? Hc]. discriminate Hc.
      * pose proof (wf_env_split _ _ H1) as Hw1.
        pose proof (wf_env_split _ _ Hw1) as Hw2.
        pose proof (d2c_X_notin _ _ _ _ H1) as Hn.
        pose proof (binds_typ_wf _ _ _ Hw2 Hb1) as Hwt.
        destruct (wf_qtyp_fv _ _ Hwt) as [_ Hfv].
        rewrite (subst_qqt_fresh X R' T).
        { exact Hb1. }
        { intro Hin. apply Hn. apply Hfv. exact Hin. }
  - (* abs *)
    simpl. apply typing_abs with (L := L). intros x Hx.
    specialize (IH x Hx (x ~ bind_typ V0 ++ F0) eq_refl).
    rewrite subst_qe_open_ee in IH by auto. d2c_fin IH.
  - (* app *)
    simpl. eapply typing_app; [exact (IH1 F0 eq_refl) | exact (IH2 F0 eq_refl)].
  - (* tabs *)
    simpl. apply typing_tabs with (L := L). intros x Hx.
    specialize (IH x Hx (x ~ bind_sub V0 ++ F0) eq_refl).
    rewrite subst_qe_open_te in IH by auto.
    rewrite subst_qqt_open_tqt in IH by auto. d2c_fin IH.
  - (* tapp *)
    rewrite subst_qqt_open_tqt by auto. simpl subst_qe.
    eapply typing_tapp; [exact (IH F0 eq_refl) |].
    exact (sub_subst_qb _ _ _ _ _ _ _ Hs Hsq).
  - (* qabs *)
    simpl. apply typing_qabs with (L := L `union` {{X}}).
    + pick fresh x for L.
      pose proof (typing_wf _ _ _ _ (H x ltac:(fsetdec))) as [Hw1 _].
      pose proof (wf_env_split (x ~ bind_qua Q0) _ Hw1) as Hw2.
      eauto using d2c_wf_qua, d2c_wf_env_qb.
    + intros x Hx.
      assert (Hxx : subst_qq X R' (qua_fvar x) = qua_fvar x).
      { simpl. destruct (x == X); [exfalso; fsetdec | reflexivity]. }
      specialize (IH x ltac:(fsetdec) (x ~ bind_qua Q0 ++ F0) eq_refl).
      rewrite subst_qe_open_qe in IH by auto.
      rewrite subst_qqt_open_qqt in IH by auto.
      rewrite Hxx in IH. d2c_fin IH.
  - (* qapp *)
    rewrite subst_qqt_open_qqt by auto. simpl subst_qe.
    eapply typing_qapp; [exact (IH F0 eq_refl) |].
    exact (subqual_subst_qb _ _ _ _ _ _ _ Hs Hsq).
  - (* sub *)
    eapply typing_sub; [exact (IH F0 eq_refl) |].
    exact (subqtype_subst_qb _ _ _ _ _ _ _ Hs Hsq).
  - (* subqual *)
    eapply typing_subqual; [exact (IH F0 eq_refl) |].
    exact (subqual_subst_qb _ _ _ _ _ _ _ Hs Hsq).
  - (* let *)
    simpl subst_qe. apply typing_let with (L := L) (T1 := subst_qqt X R' T1).
    + exact (IH F0 eq_refl).
    + intros x Hx.
      specialize (IH2 x Hx (x ~ bind_typ T1 ++ F0) eq_refl).
      rewrite subst_qe_open_ee in IH2 by auto. d2c_fin IH2.
  - (* inl *)
    simpl. pose proof (typing_wf _ _ _ _ H) as [Hwe [_ _]]. constructor.
    + eauto using d2c_wf_qua.
    + exact (IH F0 eq_refl).
    + eauto using d2c_wf_qtyp.
  - (* inr *)
    simpl. pose proof (typing_wf _ _ _ _ H) as [Hwe [_ _]]. constructor.
    + eauto using d2c_wf_qua.
    + exact (IH F0 eq_refl).
    + eauto using d2c_wf_qtyp.
  - (* case *)
    simpl subst_qe.
    apply typing_case with (L := L) (T1 := subst_qqt X R' T1)
      (T2 := subst_qqt X R' T2) (P := subst_qq X R' P).
    + exact (IH F0 eq_refl).
    + intros x Hx.
      specialize (IH2 x Hx (x ~ bind_typ T1 ++ F0) eq_refl).
      rewrite subst_qe_open_ee in IH2 by auto. d2c_fin IH2.
    + intros x Hx.
      specialize (IH3 x Hx (x ~ bind_typ T2 ++ F0) eq_refl).
      rewrite subst_qe_open_ee in IH3 by auto. d2c_fin IH3.
  - (* pair *)
    simpl. pose proof (typing_wf _ _ _ _ H1) as [Hwe [_ _]]. constructor.
    + eauto using d2c_wf_qua.
    + exact (IH1 F0 eq_refl).
    + exact (IH2 F0 eq_refl).
  - (* first *)
    simpl subst_qe. eapply typing_first. exact (IH F0 eq_refl).
  - (* second *)
    simpl subst_qe. eapply typing_second. exact (IH F0 eq_refl).
  - (* upqual *)
    simpl. eapply typing_upqual; [exact (IH F0 eq_refl) |].
    exact (subqual_subst_qb _ _ _ _ _ _ _ Hs Hsq).
  - (* check *)
    simpl. eapply typing_check; [exact (IH F0 eq_refl) |].
    exact (subqual_subst_qb _ _ _ _ _ _ _ Hs Hsq).
  - (* without *)
    simpl. eapply typing_without; [exact (IH F0 eq_refl) |].
    exact (subqual_subst_qb _ _ _ _ _ _ _ Hs Hsq).
  - (* do *)
    simpl. constructor. eauto using d2c_wf_env.
  - (* if0 *)
    simpl subst_qe. eapply typing_if0;
      [exact (IH1 F0 eq_refl) | exact (IH2 F0 eq_refl) | exact (IH3 F0 eq_refl)].
Qed.

Lemma typing_open_qe : forall L E Q V e T R',
  (forall X : atom, X `notin` L ->
     typing (X ~ bind_qua V ++ E) Q (open_qe e X) (open_qqt T X)) ->
  subqual E R' V ->
  typing E Q (open_qe e R') (open_qqt T R').
Proof.
  intros L E Q V e T R' H Hsq.
  assert (Hq : qual R') by (eapply d2c_qual; eauto).
  pick fresh X for (L `union` fv_qe e `union` fv_qqt T `union` fv_qq Q `union` dom E).
  assert (Ht := H X ltac:(fsetdec)).
  pose proof (typing_subst_qe nil X V E Q (open_qe e X) (open_qqt T X) R' Ht Hsq) as H1.
  simpl in H1.
  rewrite <- subst_qe_intro in H1 by auto.
  rewrite <- subst_qqt_intro in H1 by auto.
  rewrite subst_qq_fresh in H1 by auto.
  exact H1.
Qed.



(* ========== Segment E: inversion, preservation, progress ========== *)

Lemma subqtype_inv : forall E Q1 T1 Q2 T2,
  subqtype E (qtyp_qtyp Q1 T1) (qtyp_qtyp Q2 T2) ->
  subqual E Q1 Q2 /\ sub E T1 T2.
Proof. intros. inversion H; subst; auto. Qed.

(* ---- inversion of typing ---- *)

Ltac inv_typ_prep :=
  repeat match goal with
  | H : typing _ _ ?e _ |- _ => fail 1
  end.

Lemma typing_inv_int : forall E Q P z T,
  typing E Q (exp_int P z) T -> subqtype E (qtyp_qtyp P typ_int) T.
Proof.
  intros E Q P z T H.
  remember (exp_int P z) as e eqn:Heq.
  induction H; inversion Heq; subst; try discriminate.
  - apply subqtype_refl; auto. constructor; auto. constructor.
  - eapply subqtype_trans; eauto.
  - eauto.
Qed.

Lemma typing_inv_abs : forall E Q P V e1 T,
  typing E Q (exp_abs P V e1) T ->
  exists T1 L, (forall x : atom, x `notin` L ->
     typing (x ~ bind_typ V ++ E) P (open_ee e1 x) T1) /\
     subqtype E (qtyp_qtyp P (typ_arrow V T1)) T.
Proof.
  intros E Q P V e1 T H.
  remember (exp_abs P V e1) as e eqn:Heq.
  induction H; inversion Heq; subst; try discriminate.
  - exists T1, L. split; auto.
    apply subqtype_refl.
    + eapply typing_wf; eauto using typing_abs.
    + eapply typing_wf; eauto using typing_abs.
  - destruct IHtyping as (T1x & Lx & h1 & h2); auto.
    exists T1x, Lx. split; auto. eapply subqtype_trans; eauto.
  - eauto.
Qed.

Lemma typing_inv_tabs : forall E Q P V e1 T,
  typing E Q (exp_tabs P V e1) T ->
  exists T1 L, (forall X : atom, X `notin` L ->
     typing (X ~ bind_sub V ++ E) P (open_te e1 X) (open_tqt T1 X)) /\
     subqtype E (qtyp_qtyp P (typ_all V T1)) T.
Proof.
  intros E Q P V e1 T H.
  remember (exp_tabs P V e1) as e eqn:Heq.
  induction H; inversion Heq; subst; try discriminate.
  - exists T1, L. split; auto.
    apply subqtype_refl.
    + eapply typing_wf; eauto using typing_tabs.
    + eapply typing_wf; eauto using typing_tabs.
  - destruct IHtyping as (T1x & Lx & h1 & h2); auto.
    exists T1x, Lx. split; auto. eapply subqtype_trans; eauto.
  - eauto.
Qed.

Lemma typing_inv_qabs : forall E Q P Q1 e1 T,
  typing E Q (exp_qabs P Q1 e1) T ->
  exists T1 L, (forall X : atom, X `notin` L ->
     typing (X ~ bind_qua Q1 ++ E) P (open_qe e1 X) (open_qqt T1 X)) /\
     subqtype E (qtyp_qtyp P (typ_qall Q1 T1)) T.
Proof.
  intros E Q P Q1 e1 T H.
  remember (exp_qabs P Q1 e1) as e eqn:Heq.
  induction H; inversion Heq; subst; try discriminate.
  - exists T1, L. split; auto.
    apply subqtype_refl.
    + eapply typing_wf; eauto using typing_qabs.
    + eapply typing_wf; eauto using typing_qabs.
  - destruct IHtyping as (T1x & Lx & h1 & h2); auto.
    exists T1x, Lx. split; auto. eapply subqtype_trans; eauto.
  - eauto.
Qed.

Lemma typing_inv_inl : forall E Q P e1 T,
  typing E Q (exp_inl P e1) T ->
  exists Q0 T1 T2, typing E Q0 e1 T1 /\ subqual E Q0 Q /\ wf_qtyp E T2 /\
     subqtype E (qtyp_qtyp P (typ_sum T1 T2)) T.
Proof.
  intros E Q P e1 T H.
  remember (exp_inl P e1) as e eqn:Heq.
  induction H; inversion Heq; subst; try discriminate.
  - destruct IHtyping as (Q0x & T1x & T2x & h1 & h2 & h3 & h4); auto.
    exists Q0x, T1x, T2x. repeat split; auto. eapply subqtype_trans; eauto.
  - destruct IHtyping as (Q0x & T1x & T2x & h1 & h2 & h3 & h4); auto.
    exists Q0x, T1x, T2x. repeat split; auto. eapply subqual_trans; eauto.
  - pose proof (typing_wf _ _ _ _ H0) as (Hw1 & Hw2 & Hw3).
    exists Q, T1, T2. repeat split; auto.
    all: first [ apply subqual_refl; auto | (apply sub_refl; auto; apply wf_typ_sum; auto) ].
Qed.

Lemma typing_inv_inr : forall E Q P e1 T,
  typing E Q (exp_inr P e1) T ->
  exists Q0 T1 T2, typing E Q0 e1 T2 /\ subqual E Q0 Q /\ wf_qtyp E T1 /\
     subqtype E (qtyp_qtyp P (typ_sum T1 T2)) T.
Proof.
  intros E Q P e1 T H.
  remember (exp_inr P e1) as e eqn:Heq.
  induction H; inversion Heq; subst; try discriminate.
  - destruct IHtyping as (Q0x & T1x & T2x & h1 & h2 & h3 & h4); auto.
    exists Q0x, T1x, T2x. repeat split; auto. eapply subqtype_trans; eauto.
  - destruct IHtyping as (Q0x & T1x & T2x & h1 & h2 & h3 & h4); auto.
    exists Q0x, T1x, T2x. repeat split; auto. eapply subqual_trans; eauto.
  - pose proof (typing_wf _ _ _ _ H0) as (Hw1 & Hw2 & Hw3).
    exists Q, T1, T2. repeat split; auto.
    all: first [ apply subqual_refl; auto | (apply sub_refl; auto; apply wf_typ_sum; auto) ].
Qed.

Lemma typing_inv_pair : forall E Q P e1 e2 T,
  typing E Q (exp_pair P e1 e2) T ->
  exists Q0 T1 T2, typing E Q0 e1 T1 /\ typing E Q0 e2 T2 /\ subqual E Q0 Q /\
     subqtype E (qtyp_qtyp P (typ_pair T1 T2)) T.
Proof.
  intros E Q P e1 e2 T H.
  remember (exp_pair P e1 e2) as e eqn:Heq.
  induction H; inversion Heq; subst; try discriminate.
  - destruct IHtyping as (Q0x & T1x & T2x & h1 & h2 & h3 & h4); auto.
    exists Q0x, T1x, T2x. repeat split; auto. eapply subqtype_trans; eauto.
  - destruct IHtyping as (Q0x & T1x & T2x & h1 & h2 & h3 & h4); auto.
    exists Q0x, T1x, T2x. repeat split; auto. eapply subqual_trans; eauto.
  - pose proof (typing_wf _ _ _ _ H0) as (Hw1 & Hw2 & Hw3).
    pose proof (typing_wf _ _ _ _ H1) as (Hv1 & Hv2 & Hv3).
    exists Q, T1, T2. repeat split; auto.
    all: first [ apply subqual_refl; auto | (apply sub_refl; auto; apply wf_typ_pair; auto) ].
Qed.

(* ---- inversion for well-formedness ---- *)

Lemma wf_qtyp_inv : forall E Q T, wf_qtyp E (qtyp_qtyp Q T) -> wf_qua E Q /\ wf_typ E T.
Proof. intros. inversion H; subst; auto. Qed.

Lemma wf_typ_arrow_inv : forall E A B,
  wf_typ E (typ_arrow A B) -> wf_qtyp E A /\ wf_qtyp E B.
Proof. intros. inversion H; subst; auto. Qed.

Lemma wf_typ_sum_inv : forall E A B,
  wf_typ E (typ_sum A B) -> wf_qtyp E A /\ wf_qtyp E B.
Proof. intros. inversion H; subst; auto. Qed.

Lemma wf_typ_pair_inv : forall E A B,
  wf_typ E (typ_pair A B) -> wf_qtyp E A /\ wf_qtyp E B.
Proof. intros. inversion H; subst; auto. Qed.

Lemma wf_typ_all_inv : forall E A B,
  wf_typ E (typ_all A B) -> wf_typ E A /\
  exists L, forall X : atom, X `notin` L -> wf_qtyp (X ~ bind_sub A ++ E) (open_tqt B X).
Proof. intros. inversion H; subst; eauto. Qed.

Lemma wf_typ_qall_inv : forall E R B,
  wf_typ E (typ_qall R B) -> wf_qua E R /\
  exists L, forall X : atom, X `notin` L -> wf_qtyp (X ~ bind_qua R ++ E) (open_qqt B X).
Proof. intros. inversion H; subst; eauto. Qed.

(* ---- inversion of typing for eliminators/pushable forms ---- *)

Lemma typing_inv_app : forall E Q e1 e2 T,
  typing E Q (exp_app e1 e2) T ->
  exists Q0 T1 T2, typing E Q0 e1 (qtyp_qtyp Q0 (typ_arrow T1 T2)) /\
     typing E Q0 e2 T1 /\ subqual E Q0 Q /\ subqtype E T2 T.
Proof.
  intros E Q e1 e2 T H.
  remember (exp_app e1 e2) as e eqn:Heq.
  induction H; inversion Heq; subst; try discriminate.
  - pose proof (typing_wf _ _ _ _ H) as (Hw1 & Hw2 & Hw3).
    apply wf_qtyp_inv in Hw3 as (_ & Hw3). apply wf_typ_arrow_inv in Hw3 as (_ & Hw3).
    exists Q, T1, T2. repeat split; auto using subqual_refl, subqtype_refl.
    all: first [ apply subqual_refl; auto | apply sub_refl; auto ].
  - destruct IHtyping as (Q0x & T1x & T2x & h1 & h2 & h3 & h4); auto.
    exists Q0x, T1x, T2x. repeat split; auto. eapply subqtype_trans; eauto.
  - destruct IHtyping as (Q0x & T1x & T2x & h1 & h2 & h3 & h4); auto.
    exists Q0x, T1x, T2x. repeat split; auto. eapply subqual_trans; eauto.
Qed.

Lemma typing_inv_tapp : forall E Q e1 V T,
  typing E Q (exp_tapp e1 V) T ->
  exists Q0 T1 T2, typing E Q0 e1 (qtyp_qtyp Q0 (typ_all T1 T2)) /\ sub E V T1 /\
     subqual E Q0 Q /\ subqtype E (open_tqt T2 V) T.
Proof.
  intros E Q e1 V T H.
  remember (exp_tapp e1 V) as e eqn:Heq.
  induction H; inversion Heq; subst; try discriminate.
  - pose proof (typing_wf _ _ _ _ (typing_tapp _ _ _ _ _ _ H H0)) as (Hw1 & Hw2 & Hw3).
    exists Q, T1, T2. repeat split; auto using subqual_refl, subqtype_refl.
  - destruct IHtyping as (Q0x & T1x & T2x & h1 & h2 & h3 & h4); auto.
    exists Q0x, T1x, T2x. repeat split; auto. eapply subqtype_trans; eauto.
  - destruct IHtyping as (Q0x & T1x & T2x & h1 & h2 & h3 & h4); auto.
    exists Q0x, T1x, T2x. repeat split; auto. eapply subqual_trans; eauto.
Qed.

Lemma typing_inv_qapp : forall E Q e1 R T,
  typing E Q (exp_qapp e1 R) T ->
  exists Q1 T1, typing E R e1 (qtyp_qtyp R (typ_qall Q1 T1)) /\ subqual E R Q1 /\
     subqual E R Q /\ subqtype E (open_qqt T1 R) T.
Proof.
  intros E Q e1 R T H.
  remember (exp_qapp e1 R) as e eqn:Heq.
  induction H; inversion Heq; subst; try discriminate.
  - pose proof (typing_wf _ _ _ _ (typing_qapp _ _ _ _ _ H H0)) as (Hw1 & Hw2 & Hw3).
    exists Q1, T. repeat split; auto using subqual_refl, subqtype_refl.
  - destruct IHtyping as (Q1x & T1x & h1 & h2 & h3 & h4); auto.
    exists Q1x, T1x. repeat split; auto. eapply subqtype_trans; eauto.
  - destruct IHtyping as (Q1x & T1x & h1 & h2 & h3 & h4); auto.
    exists Q1x, T1x. repeat split; auto. eapply subqual_trans; eauto.
Qed.

Lemma typing_inv_let : forall E Q e1 e2 T,
  typing E Q (exp_let e1 e2) T ->
  exists L Q0 T1 T2, typing E Q0 e1 T1 /\
     (forall x : atom, x `notin` L -> typing (x ~ bind_typ T1 ++ E) Q0 (open_ee e2 x) T2) /\
     subqual E Q0 Q /\ subqtype E T2 T.
Proof.
  intros E Q e1 e2 T H.
  remember (exp_let e1 e2) as e eqn:Heq.
  induction H; inversion Heq; subst; try discriminate.
  - destruct IHtyping as (Lx & Q0x & T1x & T2x & h1 & h2 & h3 & h4); auto.
    exists Lx, Q0x, T1x, T2x. repeat split; auto. eapply subqtype_trans; eauto.
  - destruct IHtyping as (Lx & Q0x & T1x & T2x & h1 & h2 & h3 & h4); auto.
    exists Lx, Q0x, T1x, T2x. repeat split; auto. eapply subqual_trans; eauto.
  - pose proof (typing_wf _ _ _ _ (typing_let _ _ _ _ _ _ _ H H0)) as (Hw1 & Hw2 & Hw3).
    exists L, Q, T1, T2. repeat split; auto using subqual_refl, subqtype_refl.
Qed.

Lemma typing_inv_case : forall E Q e1 e2 e3 T,
  typing E Q (exp_case e1 e2 e3) T ->
  exists L Q0 P T1 T2 T0, typing E Q0 e1 (qtyp_qtyp P (typ_sum T1 T2)) /\
     (forall x : atom, x `notin` L -> typing (x ~ bind_typ T1 ++ E) Q0 (open_ee e2 x) T0) /\
     (forall x : atom, x `notin` L -> typing (x ~ bind_typ T2 ++ E) Q0 (open_ee e3 x) T0) /\
     subqual E Q0 Q /\ subqtype E T0 T.
Proof.
  intros E Q e1 e2 e3 T H.
  remember (exp_case e1 e2 e3) as e eqn:Heq.
  induction H; inversion Heq; subst; try discriminate.
  - destruct IHtyping as (Lx & Q0x & Px & T1x & T2x & T0x & h1 & h2 & h3 & h4 & h5); auto.
    exists Lx, Q0x, Px, T1x, T2x, T0x. repeat split; auto. eapply subqtype_trans; eauto.
  - destruct IHtyping as (Lx & Q0x & Px & T1x & T2x & T0x & h1 & h2 & h3 & h4 & h5); auto.
    exists Lx, Q0x, Px, T1x, T2x, T0x. repeat split; auto. eapply subqual_trans; eauto.
  - pose proof (typing_wf _ _ _ _ (typing_case _ _ _ _ _ _ _ _ _ _ H H0 H2)) as (Hw1 & Hw2 & Hw3).
    exists L, Q, P, T1, T2, T. repeat split; auto using subqual_refl, subqtype_refl.
Qed.

Lemma typing_inv_first : forall E Q e1 T,
  typing E Q (exp_first e1) T ->
  exists Q0 P T1 T2, typing E Q0 e1 (qtyp_qtyp P (typ_pair T1 T2)) /\
     subqual E Q0 Q /\ subqtype E T1 T.
Proof.
  intros E Q e1 T H.
  remember (exp_first e1) as e eqn:Heq.
  induction H; inversion Heq; subst; try discriminate.
  - destruct IHtyping as (Q0x & Px & T1x & T2x & h1 & h2 & h3); auto.
    exists Q0x, Px, T1x, T2x. repeat split; auto. eapply subqtype_trans; eauto.
  - destruct IHtyping as (Q0x & Px & T1x & T2x & h1 & h2 & h3); auto.
    exists Q0x, Px, T1x, T2x. repeat split; auto. eapply subqual_trans; eauto.
  - pose proof (typing_wf _ _ _ _ (typing_first _ _ _ _ _ _ H)) as (Hw1 & Hw2 & Hw3).
    exists Q, P, T1, T2. repeat split; auto using subqual_refl, subqtype_refl.
Qed.

Lemma typing_inv_second : forall E Q e1 T,
  typing E Q (exp_second e1) T ->
  exists Q0 P T1 T2, typing E Q0 e1 (qtyp_qtyp P (typ_pair T1 T2)) /\
     subqual E Q0 Q /\ subqtype E T2 T.
Proof.
  intros E Q e1 T H.
  remember (exp_second e1) as e eqn:Heq.
  induction H; inversion Heq; subst; try discriminate.
  - destruct IHtyping as (Q0x & Px & T1x & T2x & h1 & h2 & h3); auto.
    exists Q0x, Px, T1x, T2x. repeat split; auto. eapply subqtype_trans; eauto.
  - destruct IHtyping as (Q0x & Px & T1x & T2x & h1 & h2 & h3); auto.
    exists Q0x, Px, T1x, T2x. repeat split; auto. eapply subqual_trans; eauto.
  - pose proof (typing_wf _ _ _ _ (typing_second _ _ _ _ _ _ H)) as (Hw1 & Hw2 & Hw3).
    exists Q, P, T1, T2. repeat split; auto using subqual_refl, subqtype_refl.
Qed.

Lemma typing_inv_upqual : forall E Q P e1 T,
  typing E Q (exp_upqual P e1) T ->
  exists Q0 Q1 T1, typing E Q0 e1 (qtyp_qtyp Q1 T1) /\ subqual E Q1 P /\
     subqual E Q0 Q /\ subqtype E (qtyp_qtyp P T1) T.
Proof.
  intros E Q P e1 T H.
  remember (exp_upqual P e1) as e eqn:Heq.
  induction H; inversion Heq; subst; try discriminate.
  - destruct IHtyping as (Q0x & Q1x & T1x & h1 & h2 & h3 & h4); auto.
    exists Q0x, Q1x, T1x. repeat split; auto. eapply subqtype_trans; eauto.
  - destruct IHtyping as (Q0x & Q1x & T1x & h1 & h2 & h3 & h4); auto.
    exists Q0x, Q1x, T1x. repeat split; auto. eapply subqual_trans; eauto.
  - pose proof (typing_wf _ _ _ _ (typing_upqual _ _ _ _ _ _ H H0)) as (Hw1 & Hw2 & Hw3).
    apply wf_qtyp_inv in Hw3 as (Hw4 & Hw5).
    exists R, Q, T. repeat split; auto using subqual_refl, subqtype_refl, sub_refl.
Qed.

Lemma typing_inv_check : forall E Q P e1 T,
  typing E Q (exp_check P e1) T ->
  exists Q0 Q1 T1, typing E Q0 e1 (qtyp_qtyp Q1 T1) /\ subqual E Q1 P /\
     subqual E Q0 Q /\ subqtype E (qtyp_qtyp Q1 T1) T.
Proof.
  intros E Q P e1 T H.
  remember (exp_check P e1) as e eqn:Heq.
  induction H; inversion Heq; subst; try discriminate.
  - destruct IHtyping as (Q0x & Q1x & T1x & h1 & h2 & h3 & h4); auto.
    exists Q0x, Q1x, T1x. repeat split; auto. eapply subqtype_trans; eauto.
  - destruct IHtyping as (Q0x & Q1x & T1x & h1 & h2 & h3 & h4); auto.
    exists Q0x, Q1x, T1x. repeat split; auto. eapply subqual_trans; eauto.
  - pose proof (typing_wf _ _ _ _ (typing_check _ _ _ _ _ _ H H0)) as (Hw1 & Hw2 & Hw3).
    apply wf_qtyp_inv in Hw3 as (Hw4 & Hw5).
    exists R, Q, T. repeat split; auto using subqual_refl, subqtype_refl, sub_refl.
Qed.

Lemma typing_inv_without : forall E Q P e1 T,
  typing E Q (exp_without P e1) T ->
  exists Q0 Q1 T1, typing E Q0 e1 (qtyp_qtyp Q1 T1) /\ subqual E Q0 (qua_negate P) /\
     subqual E Q0 Q /\ subqtype E (qtyp_qtyp Q1 T1) T.
Proof.
  intros E Q P e1 T H.
  remember (exp_without P e1) as e eqn:Heq.
  induction H; inversion Heq; subst; try discriminate.
  - destruct IHtyping as (Q0x & Q1x & T1x & h1 & h2 & h3 & h4); auto.
    exists Q0x, Q1x, T1x. repeat split; auto. eapply subqtype_trans; eauto.
  - destruct IHtyping as (Q0x & Q1x & T1x & h1 & h2 & h3 & h4); auto.
    exists Q0x, Q1x, T1x. repeat split; auto. eapply subqual_trans; eauto.
  - pose proof (typing_wf _ _ _ _ (typing_without _ _ _ _ _ _ H H0)) as (Hw1 & Hw2 & Hw3).
    apply wf_qtyp_inv in Hw3 as (Hw4 & Hw5).
    exists R, Q, T. repeat split; auto using subqual_refl, subqtype_refl, sub_refl.
Qed.

Lemma typing_inv_do : forall E Q b T,
  typing E Q (exp_do b) T ->
  subqual E (qua_base b) Q /\ subqtype E (qtyp_qtyp (qua_base bot) typ_int) T.
Proof.
  intros E Q b T H.
  remember (exp_do b) as e eqn:Heq.
  induction H; inversion Heq; subst; try discriminate.
  - destruct IHtyping as (h1 & h2); auto. split; auto. eapply subqtype_trans; eauto.
  - destruct IHtyping as (h1 & h2); auto. split; auto. eapply subqual_trans; eauto.
  - split.
    + apply subqual_refl; auto. constructor.
    + apply subqtype_refl; auto. apply wf_qtyp_qtyp; constructor.
Qed.

Lemma typing_inv_if0 : forall E Q e1 e2 e3 T,
  typing E Q (exp_if0 e1 e2 e3) T ->
  exists Q0 Q1 T0, typing E Q0 e1 (qtyp_qtyp Q1 typ_int) /\ typing E Q0 e2 T0 /\
     typing E Q0 e3 T0 /\ subqual E Q0 Q /\ subqtype E T0 T.
Proof.
  intros E Q e1 e2 e3 T H.
  remember (exp_if0 e1 e2 e3) as e eqn:Heq.
  induction H; inversion Heq; subst; try discriminate.
  - destruct IHtyping as (Q0x & Q1x & T0x & h1 & h2 & h3 & h4 & h5); auto.
    exists Q0x, Q1x, T0x. repeat split; auto. eapply subqtype_trans; eauto.
  - destruct IHtyping as (Q0x & Q1x & T0x & h1 & h2 & h3 & h4 & h5); auto.
    exists Q0x, Q1x, T0x. repeat split; auto. eapply subqual_trans; eauto.
  - pose proof (typing_wf _ _ _ _ (typing_if0 _ _ _ _ _ _ _ H H0 H1)) as (Hw1 & Hw2 & Hw3).
    exists R, Q, T. repeat split; auto using subqual_refl, subqtype_refl, sub_refl.
Qed.

Lemma typing_inv_var : forall E Q x T,
  typing E Q (exp_fvar x) T -> exists T', binds x (bind_typ T') E.
Proof.
  intros E Q x T H.
  remember (exp_fvar x) as e eqn:Heq.
  induction H; inversion Heq; subst; try discriminate; eauto.
Qed.

Lemma typing_no_bvar : forall E Q n T, typing E Q (exp_bvar n) T -> False.
Proof.
  intros E Q n T H. remember (exp_bvar n) as e eqn:Heq.
  induction H; inversion Heq; subst; try discriminate; eauto.
Qed.

Lemma typing_no_ref : forall E Q P e1 T, typing E Q (exp_ref P e1) T -> False.
Proof.
  intros E Q P e1 T H. remember (exp_ref P e1) as e eqn:Heq.
  induction H; inversion Heq; subst; try discriminate; eauto.
Qed.

Lemma typing_no_ref_label : forall E Q P l T, typing E Q (exp_ref_label P l) T -> False.
Proof.
  intros E Q P l T H. remember (exp_ref_label P l) as e eqn:Heq.
  induction H; inversion Heq; subst; try discriminate; eauto.
Qed.

Lemma typing_no_deref : forall E Q e1 T, typing E Q (exp_deref e1) T -> False.
Proof.
  intros E Q e1 T H. remember (exp_deref e1) as e eqn:Heq.
  induction H; inversion Heq; subst; try discriminate; eauto.
Qed.

Lemma typing_no_set_ref : forall E Q e1 e2 T, typing E Q (exp_set_ref e1 e2) T -> False.
Proof.
  intros E Q e1 e2 T H. remember (exp_set_ref e1 e2) as e eqn:Heq.
  induction H; inversion Heq; subst; try discriminate; eauto.
Qed.

(* ---- regularity of typing_ctx ---- *)

Lemma wf_env_typ_inv : forall E x T, wf_env (x ~ bind_typ T ++ E) -> wf_qtyp E T.
Proof. intros. inversion H; subst; auto. Qed.
Ltac sp3 := split; [ | split ].

Lemma typing_ctx_wf : forall E Q c T U,
  typing_ctx E Q c T U -> wf_env E /\ wf_qua E Q /\ wf_qtyp E T.
Proof.
  intros E Q c T U H.
  induction H.
  - auto.
  - destruct IHtyping_ctx as (h1 & h2 & h3).
    pose proof (typing_wf _ _ _ _ H0) as (_ & _ & h4).
    sp3; auto. apply wf_qtyp_qtyp; auto.
    apply wf_typ_arrow; auto.
  - destruct IHtyping_ctx as (h1 & h2 & h3).
    pose proof (typing_wf _ _ _ _ H1) as (_ & _ & h4).
    apply wf_qtyp_inv in h4 as (_ & h4). apply wf_typ_arrow_inv in h4 as (h4 & _).
    auto.
  - destruct IHtyping_ctx as (h1 & h2 & h3).
    pose proof (sub_wf _ _ _ H0) as (_ & _ & h4).
    sp3; auto. apply wf_qtyp_qtyp; auto. eapply wf_typ_all; eauto.
  - destruct IHtyping_ctx as (h1 & h2 & h3).
    pose proof (subqual_wf _ _ _ H0) as (_ & _ & h4).
    sp3; auto. apply wf_qtyp_qtyp; auto. eapply wf_typ_qall; eauto.
  - destruct IHtyping_ctx as (h1 & h2 & h3).
    pick fresh x for L.
    pose proof (typing_wf _ _ _ _ (H0 x ltac:(auto))) as (h4 & _ & _).
    apply wf_env_typ_inv in h4. auto.
  - destruct IHtyping_ctx as (h1 & h2 & h3).
    apply wf_qtyp_inv in h3 as (_ & h3). apply wf_typ_sum_inv in h3 as (h3 & _). auto.
  - destruct IHtyping_ctx as (h1 & h2 & h3).
    apply wf_qtyp_inv in h3 as (_ & h3). apply wf_typ_sum_inv in h3 as (_ & h3). auto.
  - destruct IHtyping_ctx as (h1 & h2 & h3).
    pick fresh x for L.
    pose proof (typing_wf _ _ _ _ (H1 x ltac:(auto))) as (h4 & _ & _).
    pose proof (typing_wf _ _ _ _ (H2 x ltac:(auto))) as (h5 & _ & _).
    apply wf_env_typ_inv in h4. apply wf_env_typ_inv in h5.
    sp3; auto. apply wf_qtyp_qtyp; auto. apply wf_typ_sum; auto.
  - destruct IHtyping_ctx as (h1 & h2 & h3).
    apply wf_qtyp_inv in h3 as (_ & h3). apply wf_typ_pair_inv in h3 as (h3 & _). auto.
  - destruct IHtyping_ctx as (h1 & h2 & h3).
    apply wf_qtyp_inv in h3 as (_ & h3). apply wf_typ_pair_inv in h3 as (_ & h3). auto.
  - destruct IHtyping_ctx as (h1 & h2 & h3).
    sp3; auto. apply wf_qtyp_qtyp; auto. apply wf_typ_pair; auto.
  - destruct IHtyping_ctx as (h1 & h2 & h3).
    sp3; auto. apply wf_qtyp_qtyp; auto. apply wf_typ_pair; auto.
  - destruct IHtyping_ctx as (h1 & h2 & h3).
    sp3; auto. constructor.
  - auto.
  - destruct IHtyping_ctx as (h1 & h2 & h3).
    apply wf_qtyp_inv in h3 as (h3 & h4).
    sp3; auto. apply wf_qtyp_qtyp; auto. apply wf_qua_meet; auto.
  - destruct IHtyping_ctx as (h1 & h2 & h3).
    pose proof (subqtype_wf _ _ _ H0) as (_ & h4 & _). auto.
  - destruct IHtyping_ctx as (h1 & h2 & h3).
    pose proof (subqual_wf _ _ _ H0) as (_ & h4 & _). auto.
  - destruct IHtyping_ctx as (h1 & h2 & h3).
    sp3; auto. apply wf_qua_meet; auto. constructor.
  - destruct IHtyping_ctx as (h1 & h2 & h3).
    sp3; auto. apply wf_qtyp_qtyp; auto. constructor.
Qed.

(* ---- small helpers ---- *)

Lemma ty_lift : forall E Q0 Q e T0 T,
  typing E Q0 e T0 -> subqual E Q0 Q -> subqtype E T0 T -> typing E Q e T.
Proof. intros. eapply typing_sub; [ eapply typing_subqual | ]; eauto. Qed.

Lemma ty_lift_q : forall E Q0 Q e X,
  typing E Q0 e (qtyp_qtyp Q0 X) -> subqual E Q0 Q -> typing E Q e (qtyp_qtyp Q X).
Proof.
  intros. pose proof (typing_wf _ _ _ _ H) as (h1 & h2 & h3).
  apply wf_qtyp_inv in h3 as (h3 & h4).
  eapply ty_lift; eauto. apply sub_qtyp_qtyp; auto. apply sub_refl; auto.
Qed.

Lemma subqual_weaken1 : forall E x b Q R,
  subqual E Q R -> wf_env (x ~ b ++ E) -> subqual (x ~ b ++ E) Q R.
Proof. intros. apply (subqual_weaken nil (x ~ b) E); auto. Qed.

Lemma value_typing_any : forall E Q v T R,
  value v -> typing E Q v T -> wf_qua E R -> typing E R v T.
Proof.
  intros. pose proof (typing_wf _ _ _ _ H0) as (h1 & h2 & h3).
  eapply typing_subqual. eapply typing_value_bot; eauto.
  apply subqual_bot; auto.
Qed.

Lemma enter_barrier : forall E Q c T U P t,
  typing_ctx E Q c T U -> subqual E P Q -> concretize P = Some t ->
  typing_ctx E (qua_base t) (frame_barrier t :: c) T U.
Proof.
  intros.
  pose proof (typing_ctx_wf _ _ _ _ _ H) as (h1 & h2 & h3).
  pose proof (subqual_wf _ _ _ H0) as (_ & h4 & _).
  assert (Hb : subqual E (qua_base t) Q).
  { eapply subqual_trans; [ apply subqual_from_base; eauto | eauto ]. }
  assert (Hc : typing_ctx E (qua_base t) c T U) by (eapply typing_ctx_subqual; eauto).
  apply (typing_ctx_barrier E (qua_base t) c t t T U Hc); simpl; auto.
  apply reflexive.
Qed.

(* ---- preservation for pushing steps ---- *)

Lemma pres_app : forall E Q e1 e2 T U k,
  typing E Q (exp_app e1 e2) T -> typing_ctx E Q k T U ->
  typing_state E 〈 e1 | frame_abs e2 :: k 〉 U.
Proof.
  intros E Q e1 e2 T U k Ht Hc.
  destruct (typing_inv_app _ _ _ _ _ Ht) as (Q0 & T1 & T2 & h1 & h2 & h3 & h4).
  eapply typing_step with (Q := Q) (T := qtyp_qtyp Q (typ_arrow T1 T2)).
  - eapply ty_lift_q; eauto.
  - apply typing_ctx_abs.
    + eapply typing_ctx_sub; eauto.
    + eapply typing_subqual; eauto.
Qed.

Lemma pres_tapp : forall E Q e1 V T U k,
  typing E Q (exp_tapp e1 V) T -> typing_ctx E Q k T U ->
  typing_state E 〈 e1 | frame_tabs V :: k 〉 U.
Proof.
  intros E Q e1 V T U k Ht Hc.
  destruct (typing_inv_tapp _ _ _ _ _ Ht) as (Q0 & T1 & T2 & h1 & h2 & h3 & h4).
  pose proof (typing_wf _ _ _ _ h1) as (_ & _ & hw).
  apply wf_qtyp_inv in hw as (_ & hw). apply wf_typ_all_inv in hw as (_ & L & hw).
  eapply typing_step with (Q := Q) (T := qtyp_qtyp Q (typ_all T1 T2)).
  - eapply ty_lift_q; eauto.
  - eapply typing_ctx_tabs; eauto.
    eapply typing_ctx_sub; eauto.
Qed.

Lemma pres_qapp : forall E Q e1 R T U k,
  typing E Q (exp_qapp e1 R) T -> typing_ctx E Q k T U ->
  typing_state E 〈 e1 | frame_qabs R :: k 〉 U.
Proof.
  intros E Q e1 R T U k Ht Hc.
  destruct (typing_inv_qapp _ _ _ _ _ Ht) as (Q1 & T1 & h1 & h2 & h3 & h4).
  pose proof (typing_wf _ _ _ _ h1) as (_ & _ & hw).
  apply wf_qtyp_inv in hw as (_ & hw). apply wf_typ_qall_inv in hw as (_ & L & hw).
  eapply typing_step with (Q := Q) (T := qtyp_qtyp Q (typ_qall Q1 T1)).
  - eapply ty_lift_q; eauto.
  - eapply typing_ctx_qabs; eauto.
    eapply typing_ctx_sub; eauto.
Qed.

Lemma pres_let : forall E Q e1 e2 T U k,
  typing E Q (exp_let e1 e2) T -> typing_ctx E Q k T U ->
  typing_state E 〈 e1 | frame_let e2 :: k 〉 U.
Proof.
  intros E Q e1 e2 T U k Ht Hc.
  destruct (typing_inv_let _ _ _ _ _ Ht) as (L & Q0 & T1 & T2 & h1 & h2 & h3 & h4).
  eapply typing_step with (Q := Q) (T := T1).
  - eapply typing_subqual; eauto.
  - eapply typing_ctx_let with (L := L) (T2 := T2).
    + eapply typing_ctx_sub; eauto.
    + intros x Hx.
      pose proof (h2 x Hx) as hx.
      pose proof (typing_wf _ _ _ _ hx) as (hw & _ & _).
      eapply typing_subqual; eauto.
      apply subqual_weaken1; auto.
Qed.

Lemma pres_inl : forall E Q P e1 T U k,
  typing E Q (exp_inl P e1) T -> typing_ctx E Q k T U ->
  typing_state E 〈 e1 | frame_inl P :: k 〉 U.
Proof.
  intros E Q P e1 T U k Ht Hc.
  destruct (typing_inv_inl _ _ _ _ _ Ht) as (Q0 & T1 & T2 & h1 & h2 & h3 & h4).
  eapply typing_step with (Q := Q) (T := T1).
  - eapply typing_subqual; eauto.
  - eapply typing_ctx_inl. eapply typing_ctx_sub; eauto.
Qed.

Lemma pres_inr : forall E Q P e1 T U k,
  typing E Q (exp_inr P e1) T -> typing_ctx E Q k T U ->
  typing_state E 〈 e1 | frame_inr P :: k 〉 U.
Proof.
  intros E Q P e1 T U k Ht Hc.
  destruct (typing_inv_inr _ _ _ _ _ Ht) as (Q0 & T1 & T2 & h1 & h2 & h3 & h4).
  eapply typing_step with (Q := Q) (T := T2).
  - eapply typing_subqual; eauto.
  - eapply typing_ctx_inr. eapply typing_ctx_sub; eauto.
Qed.

Lemma pres_case : forall E Q e1 e2 e3 T U k,
  typing E Q (exp_case e1 e2 e3) T -> typing_ctx E Q k T U ->
  typing_state E 〈 e1 | frame_case e2 e3 :: k 〉 U.
Proof.
  intros E Q e1 e2 e3 T U k Ht Hc.
  destruct (typing_inv_case _ _ _ _ _ _ Ht) as (L & Q0 & P & T1 & T2 & T0 & h1 & h2 & h3 & h4 & h5).
  pose proof (typing_wf _ _ _ _ h1) as (_ & _ & hw).
  apply wf_qtyp_inv in hw as (hwp & _).
  eapply typing_step with (Q := Q) (T := qtyp_qtyp P (typ_sum T1 T2)).
  - eapply typing_subqual; eauto.
  - eapply typing_ctx_case with (L := L) (T := T0); auto.
    + eapply typing_ctx_sub; eauto.
    + intros x Hx.
      pose proof (h2 x Hx) as hx.
      pose proof (typing_wf _ _ _ _ hx) as (hw1 & _ & _).
      eapply typing_subqual; eauto. apply subqual_weaken1; auto.
    + intros x Hx.
      pose proof (h3 x Hx) as hx.
      pose proof (typing_wf _ _ _ _ hx) as (hw1 & _ & _).
      eapply typing_subqual; eauto. apply subqual_weaken1; auto.
Qed.

Lemma pres_pair1 : forall E Q P e1 e2 T U k,
  typing E Q (exp_pair P e1 e2) T -> typing_ctx E Q k T U ->
  typing_state E 〈 e1 | frame_pair_1 P e2 :: k 〉 U.
Proof.
  intros E Q P e1 e2 T U k Ht Hc.
  destruct (typing_inv_pair _ _ _ _ _ _ Ht) as (Q0 & T1 & T2 & h1 & h2 & h3 & h4).
  pose proof (subqtype_wf _ _ _ h4) as (_ & hw & _).
  apply wf_qtyp_inv in hw as (hwp & _).
  eapply typing_step with (Q := Q) (T := T1).
  - eapply typing_subqual; eauto.
  - eapply typing_ctx_pair_1; auto.
    + eapply typing_ctx_sub; eauto.
    + eapply typing_subqual; eauto.
Qed.

Lemma pres_first : forall E Q e1 T U k,
  typing E Q (exp_first e1) T -> typing_ctx E Q k T U ->
  typing_state E 〈 e1 | frame_first :: k 〉 U.
Proof.
  intros E Q e1 T U k Ht Hc.
  destruct (typing_inv_first _ _ _ _ Ht) as (Q0 & P & T1 & T2 & h1 & h2 & h3).
  pose proof (typing_wf _ _ _ _ h1) as (_ & _ & hw).
  apply wf_qtyp_inv in hw as (hwp & hw). apply wf_typ_pair_inv in hw as (_ & hw2).
  eapply typing_step with (Q := Q) (T := qtyp_qtyp P (typ_pair T1 T2)).
  - eapply typing_subqual; eauto.
  - eapply typing_ctx_first; auto.
    eapply typing_ctx_sub; eauto.
Qed.

Lemma pres_second : forall E Q e1 T U k,
  typing E Q (exp_second e1) T -> typing_ctx E Q k T U ->
  typing_state E 〈 e1 | frame_second :: k 〉 U.
Proof.
  intros E Q e1 T U k Ht Hc.
  destruct (typing_inv_second _ _ _ _ Ht) as (Q0 & P & T1 & T2 & h1 & h2 & h3).
  pose proof (typing_wf _ _ _ _ h1) as (_ & _ & hw).
  apply wf_qtyp_inv in hw as (hwp & hw). apply wf_typ_pair_inv in hw as (hw1 & _).
  eapply typing_step with (Q := Q) (T := qtyp_qtyp P (typ_pair T1 T2)).
  - eapply typing_subqual; eauto.
  - eapply typing_ctx_second; auto.
    eapply typing_ctx_sub; eauto.
Qed.

Lemma pres_upqual : forall E Q P e1 T U k,
  typing E Q (exp_upqual P e1) T -> typing_ctx E Q k T U ->
  typing_state E 〈 e1 | frame_upqual P :: k 〉 U.
Proof.
  intros E Q P e1 T U k Ht Hc.
  destruct (typing_inv_upqual _ _ _ _ _ Ht) as (Q0 & Q1 & T1 & h1 & h2 & h3 & h4).
  pose proof (typing_wf _ _ _ _ h1) as (_ & _ & hw).
  apply wf_qtyp_inv in hw as (hwq & hwt).
  pose proof (subqual_wf _ _ _ h2) as (hwe & _ & hwp).
  eapply typing_step with (Q := Q) (T := qtyp_qtyp P T1).
  - eapply ty_lift; [ exact h1 | exact h3 | ].
    apply sub_qtyp_qtyp; auto. apply sub_refl; auto.
  - apply typing_ctx_upqual. eapply typing_ctx_sub; eauto.
Qed.

Lemma pres_check : forall E Q P e1 T U k,
  typing E Q (exp_check P e1) T -> typing_ctx E Q k T U ->
  typing_state E 〈 e1 | frame_check P :: k 〉 U.
Proof.
  intros E Q P e1 T U k Ht Hc.
  destruct (typing_inv_check _ _ _ _ _ Ht) as (Q0 & Q1 & T1 & h1 & h2 & h3 & h4).
  pose proof (typing_wf _ _ _ _ h1) as (_ & _ & hw).
  apply wf_qtyp_inv in hw as (hwq & hwt).
  pose proof (subqual_wf _ _ _ h2) as (hwe & _ & hwp).
  eapply typing_step with (Q := Q) (T := qtyp_qtyp (qua_meet Q1 P) T1).
  - eapply ty_lift; [ exact h1 | exact h3 | ].
    apply sub_qtyp_qtyp; auto using sub_refl.
    apply subqual_meet_intro; auto. apply subqual_refl; auto.
  - apply typing_ctx_check; auto.
    eapply typing_ctx_sub; eauto.
Qed.

Lemma pres_without : forall E Q P e1 t T U k,
  typing E Q (exp_without P e1) T -> typing_ctx E Q k T U -> concretize P = Some t ->
  typing_state E 〈 e1 | frame_without t :: k 〉 U.
Proof.
  intros E Q P e1 t T U k Ht Hc Hp.
  destruct (typing_inv_without _ _ _ _ _ Ht) as (Q0 & Q1 & T1 & h1 & h2 & h3 & h4).
  pose proof (typing_wf _ _ _ _ h1) as (hwe & _ & hw).
  assert (Hn : concretize (qua_negate P) = Some (negate t)) by (simpl; rewrite Hp; auto).
  assert (Hs : subqual E Q0 (qua_meet (abstractize (negate t)) Q)).
  { apply subqual_meet_intro; auto.
    eapply subqual_trans; [ exact h2 | ].
    apply subqual_to_base; auto. }
  eapply typing_step with (Q := qua_meet (abstractize (negate t)) Q) (T := qtyp_qtyp Q1 T1).
  - eapply typing_subqual; eauto.
  - apply typing_ctx_without. eapply typing_ctx_sub; eauto.
Qed.

Lemma pres_do : forall E Q b T U k,
  typing E Q (exp_do b) T -> typing_ctx E Q k T U ->
  typing_state E 〈 exp_int (qua_base bot) 42 | k 〉 U.
Proof.
  intros E Q b T U k Ht Hc.
  destruct (typing_inv_do _ _ _ _ Ht) as (h1 & h2).
  pose proof (typing_wf _ _ _ _ Ht) as (hwe & hwq & hwt).
  eapply typing_step with (Q := Q) (T := T); auto.
  eapply ty_lift with (Q0 := qua_base bot) (T0 := qtyp_qtyp (qua_base bot) typ_int).
  - apply typing_int; auto. constructor.
  - apply subqual_bot; auto.
  - exact h2.
Qed.

Lemma pres_if0 : forall E Q e1 e2 e3 T U k,
  typing E Q (exp_if0 e1 e2 e3) T -> typing_ctx E Q k T U ->
  typing_state E 〈 e1 | frame_if0 e2 e3 :: k 〉 U.
Proof.
  intros E Q e1 e2 e3 T U k Ht Hc.
  destruct (typing_inv_if0 _ _ _ _ _ _ Ht) as (Q0 & Q1 & T0 & h1 & h2 & h3 & h4 & h5).
  pose proof (typing_wf _ _ _ _ h1) as (_ & _ & hw).
  apply wf_qtyp_inv in hw as (hwq & _).
  eapply typing_step with (Q := Q) (T := qtyp_qtyp Q1 typ_int).
  - eapply typing_subqual; eauto.
  - eapply typing_ctx_if0; auto.
    + eapply typing_ctx_sub; eauto.
    + eapply typing_subqual; eauto.
    + eapply typing_subqual; eauto.
Qed.

(* ---- inversion of subtyping between like shapes ---- *)

Lemma sub_arrow_inv : forall E S1 S2 T1 T2,
  sub E (typ_arrow S1 S2) (typ_arrow T1 T2) -> subqtype E T1 S1 /\ subqtype E S2 T2.
Proof. intros. inversion H; subst; auto. Qed.

Lemma sub_sum_inv : forall E S1 S2 T1 T2,
  sub E (typ_sum S1 S2) (typ_sum T1 T2) -> subqtype E S1 T1 /\ subqtype E S2 T2.
Proof. intros. inversion H; subst; auto. Qed.

Lemma sub_pair_inv : forall E S1 S2 T1 T2,
  sub E (typ_pair S1 S2) (typ_pair T1 T2) -> subqtype E S1 T1 /\ subqtype E S2 T2.
Proof. intros. inversion H; subst; auto. Qed.

Lemma sub_all_inv : forall E S1 S2 T1 T2,
  sub E (typ_all S1 S2) (typ_all T1 T2) ->
  sub E T1 S1 /\ exists L, forall X : atom, X `notin` L ->
    subqtype (X ~ bind_sub T1 ++ E) (open_tqt S2 X) (open_tqt T2 X).
Proof. intros. inversion H; subst; eauto. Qed.

Lemma sub_qall_inv : forall E S1 S2 T1 T2,
  sub E (typ_qall S1 S2) (typ_qall T1 T2) ->
  subqual E T1 S1 /\ exists L, forall X : atom, X `notin` L ->
    subqtype (X ~ bind_qua T1 ++ E) (open_qqt S2 X) (open_qqt T2 X).
Proof. intros. inversion H; subst; eauto. Qed.

(* ---- instantiating subtyping bodies ---- *)

Lemma subqtype_open_tqt : forall L E V S T T',
  (forall X : atom, X `notin` L ->
     subqtype (X ~ bind_sub V ++ E) (open_tqt S X) (open_tqt T X)) ->
  sub E T' V ->
  subqtype E (open_tqt S T') (open_tqt T T').
Proof.
  intros L E V S T T' H Hs.
  pose proof (sub_wf _ _ _ Hs) as (_ & Hw & _).
  pose proof (wf_typ_lc _ _ Hw) as Hl.
  pick fresh X for (L `union` fv_tqt S `union` fv_tqt T).
  pose proof (subqtype_subst_tb nil X V E _ _ T' (H X ltac:(auto)) Hs) as H1.
  simpl in H1.
  rewrite <- (subst_tqt_intro X S T') in H1 by auto.
  rewrite <- (subst_tqt_intro X T T') in H1 by auto.
  exact H1.
Qed.

Lemma subqtype_open_qqt : forall L E V S T R',
  (forall X : atom, X `notin` L ->
     subqtype (X ~ bind_qua V ++ E) (open_qqt S X) (open_qqt T X)) ->
  subqual E R' V ->
  subqtype E (open_qqt S R') (open_qqt T R').
Proof.
  intros L E V S T R' H Hs.
  pose proof (subqual_wf _ _ _ Hs) as (_ & Hw & _).
  pose proof (wf_qua_lc _ _ Hw) as Hl.
  pick fresh X for (L `union` fv_qqt S `union` fv_qqt T).
  pose proof (subqtype_subst_qb nil X V E _ _ R' (H X ltac:(auto)) Hs) as H1.
  simpl in H1.
  rewrite <- (subst_qqt_intro X S R') in H1 by auto.
  rewrite <- (subst_qqt_intro X T R') in H1 by auto.
  exact H1.
Qed.

(* ---- retyping values at a larger qualifier (used by upqual) ---- *)

Lemma retype_int : forall E Q Q0 P T z,
  typing E Q (exp_int Q0 z) (qtyp_qtyp P T) -> typing E Q (exp_int P z) (qtyp_qtyp P T).
Proof.
  intros E Q Q0 P T z H.
  pose proof (typing_inv_int _ _ _ _ _ H) as Hs.
  pose proof (typing_wf _ _ _ _ H) as (h1 & h2 & h3).
  apply subqtype_inv in Hs as (hq & hs).
  pose proof (subqual_wf _ _ _ hq) as (_ & _ & hp).
  eapply ty_lift with (Q0 := qua_base bot).
  - apply typing_int; auto.
  - apply subqual_bot; auto.
  - apply sub_qtyp_qtyp; auto. apply subqual_refl; auto.
Qed.

Lemma retype_abs : forall E Q Q0 P T V e1,
  typing E Q (exp_abs Q0 V e1) (qtyp_qtyp P T) -> typing E Q (exp_abs P V e1) (qtyp_qtyp P T).
Proof.
  intros E Q Q0 P T V e1 H.
  destruct (typing_inv_abs _ _ _ _ _ _ H) as (T1 & L & hb & hs).
  pose proof (typing_wf _ _ _ _ H) as (h1 & h2 & h3).
  apply subqtype_inv in hs as (hq & hs).
  pose proof (subqual_wf _ _ _ hq) as (_ & _ & hp).
  eapply ty_lift with (Q0 := qua_base bot) (T0 := qtyp_qtyp P (typ_arrow V T1)).
  - eapply typing_abs. intros x Hx.
    pose proof (hb x Hx) as hx. pose proof (typing_wf _ _ _ _ hx) as (hw & _ & _).
    eapply typing_subqual; eauto. apply subqual_weaken1; auto.
  - apply subqual_bot; auto.
  - apply sub_qtyp_qtyp; auto. apply subqual_refl; auto.
Qed.

Lemma retype_tabs : forall E Q Q0 P T V e1,
  typing E Q (exp_tabs Q0 V e1) (qtyp_qtyp P T) -> typing E Q (exp_tabs P V e1) (qtyp_qtyp P T).
Proof.
  intros E Q Q0 P T V e1 H.
  destruct (typing_inv_tabs _ _ _ _ _ _ H) as (T1 & L & hb & hs).
  pose proof (typing_wf _ _ _ _ H) as (h1 & h2 & h3).
  apply subqtype_inv in hs as (hq & hs).
  pose proof (subqual_wf _ _ _ hq) as (_ & _ & hp).
  eapply ty_lift with (Q0 := qua_base bot) (T0 := qtyp_qtyp P (typ_all V T1)).
  - eapply typing_tabs. intros x Hx.
    pose proof (hb x Hx) as hx. pose proof (typing_wf _ _ _ _ hx) as (hw & _ & _).
    eapply typing_subqual; eauto. apply subqual_weaken1; auto.
  - apply subqual_bot; auto.
  - apply sub_qtyp_qtyp; auto. apply subqual_refl; auto.
Qed.

Lemma retype_qabs : forall E Q Q0 P T V e1,
  typing E Q (exp_qabs Q0 V e1) (qtyp_qtyp P T) -> typing E Q (exp_qabs P V e1) (qtyp_qtyp P T).
Proof.
  intros E Q Q0 P T V e1 H.
  destruct (typing_inv_qabs _ _ _ _ _ _ H) as (T1 & L & hb & hs).
  pose proof (typing_wf _ _ _ _ H) as (h1 & h2 & h3).
  apply subqtype_inv in hs as (hq & hs).
  pose proof (subqual_wf _ _ _ hq) as (_ & _ & hp).
  eapply ty_lift with (Q0 := qua_base bot) (T0 := qtyp_qtyp P (typ_qall V T1)).
  - eapply typing_qabs; auto. intros x Hx.
    pose proof (hb x Hx) as hx. pose proof (typing_wf _ _ _ _ hx) as (hw & _ & _).
    eapply typing_subqual; eauto. apply subqual_weaken1; auto.
  - apply subqual_bot; auto.
  - apply sub_qtyp_qtyp; auto. apply subqual_refl; auto.
Qed.

Lemma retype_inl : forall E Q Q0 P T e1,
  typing E Q (exp_inl Q0 e1) (qtyp_qtyp P T) -> typing E Q (exp_inl P e1) (qtyp_qtyp P T).
Proof.
  intros E Q Q0 P T e1 H.
  destruct (typing_inv_inl _ _ _ _ _ H) as (Q' & T1 & T2 & hb & hq' & hw & hs).
  pose proof (typing_wf _ _ _ _ H) as (h1 & h2 & h3).
  apply subqtype_inv in hs as (hq & hs).
  pose proof (subqual_wf _ _ _ hq) as (_ & _ & hp).
  eapply ty_lift with (Q0 := Q) (T0 := qtyp_qtyp P (typ_sum T1 T2)).
  - eapply typing_inl; auto. eapply typing_subqual; eauto.
  - apply subqual_refl; auto.
  - apply sub_qtyp_qtyp; auto. apply subqual_refl; auto.
Qed.

Lemma retype_inr : forall E Q Q0 P T e1,
  typing E Q (exp_inr Q0 e1) (qtyp_qtyp P T) -> typing E Q (exp_inr P e1) (qtyp_qtyp P T).
Proof.
  intros E Q Q0 P T e1 H.
  destruct (typing_inv_inr _ _ _ _ _ H) as (Q' & T1 & T2 & hb & hq' & hw & hs).
  pose proof (typing_wf _ _ _ _ H) as (h1 & h2 & h3).
  apply subqtype_inv in hs as (hq & hs).
  pose proof (subqual_wf _ _ _ hq) as (_ & _ & hp).
  eapply ty_lift with (Q0 := Q) (T0 := qtyp_qtyp P (typ_sum T1 T2)).
  - eapply typing_inr; auto. eapply typing_subqual; eauto.
  - apply subqual_refl; auto.
  - apply sub_qtyp_qtyp; auto. apply subqual_refl; auto.
Qed.

Lemma retype_pair : forall E Q Q0 P T e1 e2,
  typing E Q (exp_pair Q0 e1 e2) (qtyp_qtyp P T) -> typing E Q (exp_pair P e1 e2) (qtyp_qtyp P T).
Proof.
  intros E Q Q0 P T e1 e2 H.
  destruct (typing_inv_pair _ _ _ _ _ _ H) as (Q' & T1 & T2 & hb1 & hb2 & hq' & hs).
  pose proof (typing_wf _ _ _ _ H) as (h1 & h2 & h3).
  apply subqtype_inv in hs as (hq & hs).
  pose proof (subqual_wf _ _ _ hq) as (_ & _ & hp).
  eapply ty_lift with (Q0 := Q) (T0 := qtyp_qtyp P (typ_pair T1 T2)).
  - eapply typing_pair; auto; eapply typing_subqual; eauto.
  - apply subqual_refl; auto.
  - apply sub_qtyp_qtyp; auto. apply subqual_refl; auto.
Qed.

(* ---- preservation for popping steps (value + frame) ---- *)

Ltac kill_nonvalue :=
  try (match goal with Hv : value _ |- _ => inversion Hv; fail end).

Ltac push_tac :=
  first [ eapply pres_inl; eassumption
        | eapply pres_inr; eassumption
        | eapply pres_pair1; eassumption ].

Lemma pres_val : forall E Q c T U,
  typing_ctx E Q c T U ->
  forall w s', value w -> typing E Q w T -> typing_ctx E Q c T U ->
  step 〈 w | c 〉 s' -> typing_state E s' U.
Proof.
  intros E Q c T U H.
  induction H; intros w s' Hv Ht Hc Hs.
  - (* done *)
    inversion Hs; subst; kill_nonvalue; push_tac.
  - (* abs *)
    inversion Hs; subst; kill_nonvalue; try push_tac.
    eapply typing_step with (Q := Q) (T := T1); [ assumption | ].
    eapply typing_ctx_app; eauto.
  - (* app *)
    inversion Hs; subst; kill_nonvalue; try push_tac.
    destruct (typing_inv_abs _ _ _ _ _ _ H1) as (T1b & Lb & hb & hs).
    apply subqtype_inv in hs as (hq & hs).
    apply sub_arrow_inv in hs as (hs1 & hs2).
    pose proof (typing_wf _ _ _ _ Ht) as (hwe & _ & _).
    assert (Hv0 : typing E (qua_base bot) w V).
    { eapply typing_sub; [ eapply typing_value_bot; eauto | eauto ]. }
    pose proof (typing_open_ee Lb E Q0 V e0 T1b w hb Hv0) as Hopen.
    eapply typing_step with (Q := qua_base t) (T := T2).
    + eapply ty_lift; [ exact Hopen | apply subqual_to_base; eauto | exact hs2 ].
    + eapply enter_barrier; eauto.
  - (* tabs *)
    inversion Hs; subst; kill_nonvalue; try push_tac.
    destruct (typing_inv_tabs _ _ _ _ _ _ Ht) as (T1b & Lb & hb & hs).
    apply subqtype_inv in hs as (hq & hs).
    apply sub_all_inv in hs as (hs1 & L2 & hs2).
    pose proof (typing_wf _ _ _ _ Ht) as (hwe & _ & _).
    assert (Hs0 : sub E T1' T) by (eapply sub_trans; eauto).
    pose proof (typing_open_te Lb E P T e1 T1b T1' hb Hs0) as Hopen.
    pose proof (subqtype_open_tqt L2 E T1 T1b T2 T1' hs2 H0) as Hsq.
    eapply typing_step with (Q := qua_base t) (T := open_tqt T2 T1').
    + eapply ty_lift; [ exact Hopen | apply subqual_to_base; eauto | exact Hsq ].
    + eapply enter_barrier; eauto.
  - (* qabs *)
    inversion Hs; subst; kill_nonvalue; try push_tac.
    destruct (typing_inv_qabs _ _ _ _ _ _ Ht) as (T1b & Lb & hb & hs).
    apply subqtype_inv in hs as (hq & hs).
    apply sub_qall_inv in hs as (hs1 & L2 & hs2).
    pose proof (typing_wf _ _ _ _ Ht) as (hwe & _ & _).
    assert (Hs0 : subqual E R' Q0) by (eapply subqual_trans; eauto).
    pose proof (typing_open_qe Lb E P Q0 e1 T1b R' hb Hs0) as Hopen.
    pose proof (subqtype_open_qqt L2 E R T1b T2 R' hs2 H0) as Hsq.
    eapply typing_step with (Q := qua_base t) (T := open_qqt T2 R').
    + eapply ty_lift; [ exact Hopen | apply subqual_to_base; eauto | exact Hsq ].
    + eapply enter_barrier; eauto.
  - (* let *)
    inversion Hs; subst; kill_nonvalue; try push_tac.
    eapply typing_step with (Q := Q) (T := T2); [ | assumption ].
    eapply typing_open_ee with (L := L); [ exact H0 | eapply typing_value_bot; eauto ].
  - (* inl frame *)
    inversion Hs; subst; kill_nonvalue; try push_tac.
    pose proof (typing_ctx_wf _ _ _ _ _ H) as (_ & _ & hw).
    apply wf_qtyp_inv in hw as (hP & hw). apply wf_typ_sum_inv in hw as (hw1 & hw2).
    eapply typing_step with (Q := Q) (T := qtyp_qtyp P (typ_sum T1 T2)); [ | assumption ].
    eapply typing_inl; eauto.
  - (* inr frame *)
    inversion Hs; subst; kill_nonvalue; try push_tac.
    pose proof (typing_ctx_wf _ _ _ _ _ H) as (_ & _ & hw).
    apply wf_qtyp_inv in hw as (hP & hw). apply wf_typ_sum_inv in hw as (hw1 & hw2).
    eapply typing_step with (Q := Q) (T := qtyp_qtyp P (typ_sum T1 T2)); [ | assumption ].
    eapply typing_inr; eauto.
  - (* case *)
    inversion Hs; subst; kill_nonvalue; try push_tac.
    + destruct (typing_inv_inl _ _ _ _ _ Ht) as (Q' & T1' & T2' & h1 & h2 & h3 & h4).
      apply subqtype_inv in h4 as (hq & hs').
      apply sub_sum_inv in hs' as (hs1 & hs2).
      inversion Hv; subst.
      assert (Hv0 : typing E (qua_base bot) v1 T1).
      { eapply typing_sub; [ eapply typing_value_bot; eauto | eauto ]. }
      eapply typing_step with (Q := Q) (T := T); [ | assumption ].
      eapply typing_open_ee; eauto.
    + destruct (typing_inv_inr _ _ _ _ _ Ht) as (Q' & T1' & T2' & h1 & h2 & h3 & h4).
      apply subqtype_inv in h4 as (hq & hs').
      apply sub_sum_inv in hs' as (hs1 & hs2).
      inversion Hv; subst.
      assert (Hv0 : typing E (qua_base bot) v1 T2).
      { eapply typing_sub; [ eapply typing_value_bot; eauto | eauto ]. }
      eapply typing_step with (Q := Q) (T := T); [ | assumption ].
      eapply typing_open_ee; eauto.
  - (* pair_1 *)
    inversion Hs; subst; kill_nonvalue; try push_tac.
    eapply typing_step with (Q := Q) (T := T2); [ assumption | ].
    eapply typing_ctx_pair_2; eauto.
  - (* pair_2 *)
    inversion Hs; subst; kill_nonvalue; try push_tac.
    eapply typing_step with (Q := Q) (T := qtyp_qtyp P (typ_pair T1 T2)); [ | assumption ].
    eapply typing_pair; eauto.
  - (* first *)
    inversion Hs; subst; kill_nonvalue; try push_tac.
    destruct (typing_inv_pair _ _ _ _ _ _ Ht) as (Q' & T1' & T2' & h1 & h2 & h3 & h4).
    apply subqtype_inv in h4 as (hq & hs').
    apply sub_pair_inv in hs' as (hs1 & hs2).
    inversion Hv; subst.
    eapply typing_step with (Q := Q) (T := T1); [ | assumption ].
    eapply typing_sub; [ | exact hs1 ].
    eapply value_typing_any; [ eassumption | exact h1 | ].
    pose proof (typing_ctx_wf _ _ _ _ _ H0) as (_ & hwq & _). exact hwq.
  - (* second *)
    inversion Hs; subst; kill_nonvalue; try push_tac.
    destruct (typing_inv_pair _ _ _ _ _ _ Ht) as (Q' & T1' & T2' & h1 & h2 & h3 & h4).
    apply subqtype_inv in h4 as (hq & hs').
    apply sub_pair_inv in hs' as (hs1 & hs2).
    inversion Hv; subst.
    eapply typing_step with (Q := Q) (T := T2); [ | assumption ].
    eapply typing_sub; [ | exact hs2 ].
    eapply value_typing_any; [ eassumption | exact h2 | ].
    pose proof (typing_ctx_wf _ _ _ _ _ H0) as (_ & hwq & _). exact hwq.
  - (* barrier *)
    inversion Hs; subst; kill_nonvalue; try push_tac.
    pose proof (typing_ctx_wf _ _ _ _ _ H) as (_ & hwq & _).
    eapply typing_step with (Q := Q) (T := T); [ | assumption ].
    eapply value_typing_any; eauto.
  - (* upqual *)
    inversion Hs; subst; kill_nonvalue; try push_tac.
    all: (eapply typing_step with (Q := Q) (T := qtyp_qtyp P T); [ | assumption ];
      first [ eapply retype_int; eassumption | eapply retype_abs; eassumption
            | eapply retype_tabs; eassumption | eapply retype_qabs; eassumption
            | eapply retype_inl; eassumption | eapply retype_inr; eassumption
            | eapply retype_pair; eassumption ]).
  - (* check *)
    inversion Hs; subst; kill_nonvalue; try push_tac.
    all: (pose proof (typing_ctx_wf _ _ _ _ _ H0) as (hwe & _ & hw);
      apply wf_qtyp_inv in hw as (hwp & hwt);
      eapply typing_step with (Q := Q) (T := qtyp_qtyp P T); [ | assumption ];
      eapply typing_sub; [ eassumption | ];
      apply sub_qtyp_qtyp; [ | apply sub_refl; auto ];
      apply subqual_meet_eliml; [ apply subqual_refl; auto | auto ]).
  - (* sub *)
    eapply IHtyping_ctx; eauto. eapply typing_sub; eauto.
  - (* subqual *)
    eapply IHtyping_ctx; eauto. eapply typing_subqual; eauto.
  - (* without *)
    inversion Hs; subst; kill_nonvalue; try push_tac.
    pose proof (typing_ctx_wf _ _ _ _ _ H) as (_ & hwq & _).
    eapply typing_step with (Q := Q) (T := T); [ | assumption ].
    eapply value_typing_any; eauto.
  - (* if0 *)
    inversion Hs; subst; kill_nonvalue; try push_tac.
    + eapply typing_step with (Q := R) (T := T); assumption.
    + eapply typing_step with (Q := R) (T := T); assumption.
Qed.

(* ---- typed constructors that are values ---- *)

Lemma val_int : forall E Q P z T, typing E Q (exp_int P z) T -> value (exp_int P z).
Proof. intros. pose proof (typing_expr _ _ _ _ H) as Hx. inversion Hx; subst. constructor; auto. Qed.
Lemma val_abs : forall E Q P V e T, typing E Q (exp_abs P V e) T -> value (exp_abs P V e).
Proof. intros. constructor. eapply typing_expr; eauto. Qed.
Lemma val_tabs : forall E Q P V e T, typing E Q (exp_tabs P V e) T -> value (exp_tabs P V e).
Proof. intros. constructor. eapply typing_expr; eauto. Qed.
Lemma val_qabs : forall E Q P R e T, typing E Q (exp_qabs P R e) T -> value (exp_qabs P R e).
Proof. intros. constructor. eapply typing_expr; eauto. Qed.
Lemma val_inl : forall E Q P e T, typing E Q (exp_inl P e) T -> value e -> value (exp_inl P e).
Proof. intros. pose proof (typing_expr _ _ _ _ H) as Hx. inversion Hx; subst. constructor; auto. Qed.
Lemma val_inr : forall E Q P e T, typing E Q (exp_inr P e) T -> value e -> value (exp_inr P e).
Proof. intros. pose proof (typing_expr _ _ _ _ H) as Hx. inversion Hx; subst. constructor; auto. Qed.
Lemma val_pair : forall E Q P e1 e2 T, typing E Q (exp_pair P e1 e2) T ->
  value e1 -> value e2 -> value (exp_pair P e1 e2).
Proof. intros. pose proof (typing_expr _ _ _ _ H) as Hx. inversion Hx; subst. constructor; auto. Qed.

Ltac get_value Ht :=
  first [ assumption
        | (eapply val_int; exact Ht) | (eapply val_abs; exact Ht)
        | (eapply val_tabs; exact Ht) | (eapply val_qabs; exact Ht)
        | (eapply val_inl; [ exact Ht | assumption ])
        | (eapply val_inr; [ exact Ht | assumption ])
        | (eapply val_pair; [ exact Ht | assumption | assumption ]) ].

Theorem preservation : forall E s s' U,
  typing_state E s U ->
  s --> s' ->
  typing_state E s' U.
Proof.
  intros E s s' U Hts Hs.
  inversion Hts as [E0 Q e c T U0 Ht Hc]; subst.
  pose proof Hs as Hs0.
  inversion Hs; subst.
  all: first
    [ (eapply pres_app; eassumption) | (eapply pres_tapp; eassumption)
    | (eapply pres_qapp; eassumption) | (eapply pres_let; eassumption)
    | (eapply pres_inl; eassumption) | (eapply pres_inr; eassumption)
    | (eapply pres_case; eassumption) | (eapply pres_pair1; eassumption)
    | (eapply pres_first; eassumption) | (eapply pres_second; eassumption)
    | (eapply pres_upqual; eassumption) | (eapply pres_check; eassumption)
    | (eapply pres_without; eassumption) | (eapply pres_do; eassumption)
    | (eapply pres_if0; eassumption)
    | (refine (pres_val _ _ _ _ _ Hc _ _ ?[hv] Ht Hc Hs0); get_value Ht) ].
Qed.

(* ====================== progress ====================== *)

Lemma ord_meet_split : forall a b c : B, a ≤ b ⊓ c -> a ≤ b /\ a ≤ c.
Proof.
  intros a b c H. split.
  - eapply b2_ord_trans; [ exact H | apply b2_ord_meet_l; apply b2_ord_refl ].
  - eapply b2_ord_trans; [ exact H | apply b2_ord_meet_r; apply b2_ord_refl ].
Qed.

Lemma ctx_barrier_compat : forall E Q c T U,
  typing_ctx E Q c T U -> E = empty ->
  forall q b, concretize Q = Some q -> b ≤ q -> barrier_compatible c b.
Proof.
  intros E Q c T U H.
  induction H; intros HE q b Hq Hb; subst.
  - constructor.
  - apply barrier_compatible_other; [ eapply IHtyping_ctx; eauto | intros; discriminate | intros; discriminate ].
  - apply barrier_compatible_other; [ eapply IHtyping_ctx; eauto | intros; discriminate | intros; discriminate ].
  - apply barrier_compatible_other; [ eapply IHtyping_ctx; eauto | intros; discriminate | intros; discriminate ].
  - apply barrier_compatible_other; [ eapply IHtyping_ctx; eauto | intros; discriminate | intros; discriminate ].
  - apply barrier_compatible_other; [ eapply IHtyping_ctx; eauto | intros; discriminate | intros; discriminate ].
  - apply barrier_compatible_other; [ eapply IHtyping_ctx; eauto | intros; discriminate | intros; discriminate ].
  - apply barrier_compatible_other; [ eapply IHtyping_ctx; eauto | intros; discriminate | intros; discriminate ].
  - apply barrier_compatible_other; [ eapply IHtyping_ctx; eauto | intros; discriminate | intros; discriminate ].
  - apply barrier_compatible_other; [ eapply IHtyping_ctx; eauto | intros; discriminate | intros; discriminate ].
  - apply barrier_compatible_other; [ eapply IHtyping_ctx; eauto | intros; discriminate | intros; discriminate ].
  - apply barrier_compatible_other; [ eapply IHtyping_ctx; eauto | intros; discriminate | intros; discriminate ].
  - apply barrier_compatible_other; [ eapply IHtyping_ctx; eauto | intros; discriminate | intros; discriminate ].
  - (* barrier *)
    simpl in Hq. inversion Hq; subst.
    apply barrier_compatible_frame; [ | exact Hb ].
    eapply IHtyping_ctx; [ reflexivity | eassumption | ].
    eapply b2_ord_trans; eauto.
  - apply barrier_compatible_other; [ eapply IHtyping_ctx; eauto | intros; discriminate | intros; discriminate ].
  - apply barrier_compatible_other; [ eapply IHtyping_ctx; eauto | intros; discriminate | intros; discriminate ].
  - (* sub *) eapply IHtyping_ctx; eauto.
  - (* subqual *)
    destruct (subqual_sound_empty _ _ H0) as (a & b0 & Ha & Hb0 & Hab).
    rewrite Hq in Ha. inversion Ha; subst.
    eapply IHtyping_ctx; [ reflexivity | exact Hb0 | eapply b2_ord_trans; eauto ].
  - (* without *)
    simpl in Hq. destruct (concretize Q) as [q0|] eqn:Hq0; [ | discriminate ].
    inversion Hq; subst.
    apply ord_meet_split in Hb as (Hb1 & Hb2).
    apply barrier_compatible_without; [ | exact Hb1 ].
    eapply IHtyping_ctx; eauto.
  - apply barrier_compatible_other; [ eapply IHtyping_ctx; eauto | intros; discriminate | intros; discriminate ].
Qed.

(* ---- canonical forms ---- *)

Lemma canon_arrow : forall E Q v R A B,
  value v -> typing E Q v (qtyp_qtyp R (typ_arrow A B)) ->
  exists P V e1, v = exp_abs P V e1 /\ subqual E P R.
Proof.
  intros E Q v R A B Hv Ht. inversion Hv; subst.
  - apply typing_inv_int in Ht. apply subqtype_inv in Ht as (_ & Hs). inversion Hs.
  - apply typing_inv_abs in Ht as (T1 & L & _ & Hs). apply subqtype_inv in Hs as (Hq & _).
    eauto.
  - apply typing_inv_tabs in Ht as (T1 & L & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
  - apply typing_inv_qabs in Ht as (T1 & L & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
  - apply typing_inv_inl in Ht as (? & ? & ? & _ & _ & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
  - apply typing_inv_inr in Ht as (? & ? & ? & _ & _ & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
  - apply typing_inv_pair in Ht as (? & ? & ? & _ & _ & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
Qed.

Lemma canon_all : forall E Q v R A B,
  value v -> typing E Q v (qtyp_qtyp R (typ_all A B)) ->
  exists P V e1, v = exp_tabs P V e1 /\ subqual E P R.
Proof.
  intros E Q v R A B Hv Ht. inversion Hv; subst.
  - apply typing_inv_int in Ht. apply subqtype_inv in Ht as (_ & Hs). inversion Hs.
  - apply typing_inv_abs in Ht as (T1 & L & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
  - apply typing_inv_tabs in Ht as (T1 & L & _ & Hs). apply subqtype_inv in Hs as (Hq & _).
    eauto.
  - apply typing_inv_qabs in Ht as (T1 & L & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
  - apply typing_inv_inl in Ht as (? & ? & ? & _ & _ & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
  - apply typing_inv_inr in Ht as (? & ? & ? & _ & _ & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
  - apply typing_inv_pair in Ht as (? & ? & ? & _ & _ & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
Qed.

Lemma canon_qall : forall E Q v R A B,
  value v -> typing E Q v (qtyp_qtyp R (typ_qall A B)) ->
  exists P V e1, v = exp_qabs P V e1 /\ subqual E P R.
Proof.
  intros E Q v R A B Hv Ht. inversion Hv; subst.
  - apply typing_inv_int in Ht. apply subqtype_inv in Ht as (_ & Hs). inversion Hs.
  - apply typing_inv_abs in Ht as (T1 & L & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
  - apply typing_inv_tabs in Ht as (T1 & L & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
  - apply typing_inv_qabs in Ht as (T1 & L & _ & Hs). apply subqtype_inv in Hs as (Hq & _).
    eauto.
  - apply typing_inv_inl in Ht as (? & ? & ? & _ & _ & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
  - apply typing_inv_inr in Ht as (? & ? & ? & _ & _ & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
  - apply typing_inv_pair in Ht as (? & ? & ? & _ & _ & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
Qed.

Lemma canon_sum : forall E Q v R A B,
  value v -> typing E Q v (qtyp_qtyp R (typ_sum A B)) ->
  exists P v1, (v = exp_inl P v1 \/ v = exp_inr P v1) /\ value v1.
Proof.
  intros E Q v R A B Hv Ht. inversion Hv; subst.
  - apply typing_inv_int in Ht. apply subqtype_inv in Ht as (_ & Hs). inversion Hs.
  - apply typing_inv_abs in Ht as (T1 & L & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
  - apply typing_inv_tabs in Ht as (T1 & L & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
  - apply typing_inv_qabs in Ht as (T1 & L & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
  - eauto.
  - eauto.
  - apply typing_inv_pair in Ht as (? & ? & ? & _ & _ & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
Qed.

Lemma canon_pair : forall E Q v R A B,
  value v -> typing E Q v (qtyp_qtyp R (typ_pair A B)) ->
  exists P v1 v2, v = exp_pair P v1 v2 /\ value v1 /\ value v2.
Proof.
  intros E Q v R A B Hv Ht. inversion Hv; subst.
  - apply typing_inv_int in Ht. apply subqtype_inv in Ht as (_ & Hs). inversion Hs.
  - apply typing_inv_abs in Ht as (T1 & L & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
  - apply typing_inv_tabs in Ht as (T1 & L & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
  - apply typing_inv_qabs in Ht as (T1 & L & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
  - apply typing_inv_inl in Ht as (? & ? & ? & _ & _ & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
  - apply typing_inv_inr in Ht as (? & ? & ? & _ & _ & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
  - exists P, e1, e2; auto.
Qed.

Lemma canon_int : forall E Q v R,
  value v -> typing E Q v (qtyp_qtyp R typ_int) ->
  exists P z, v = exp_int P z.
Proof.
  intros E Q v R Hv Ht. inversion Hv; subst.
  - eauto.
  - apply typing_inv_abs in Ht as (T1 & L & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
  - apply typing_inv_tabs in Ht as (T1 & L & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
  - apply typing_inv_qabs in Ht as (T1 & L & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
  - apply typing_inv_inl in Ht as (? & ? & ? & _ & _ & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
  - apply typing_inv_inr in Ht as (? & ? & ? & _ & _ & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
  - apply typing_inv_pair in Ht as (? & ? & ? & _ & _ & _ & Hs). apply subqtype_inv in Hs as (_ & Hs). inversion Hs.
Qed.

Inductive hasq : exp -> qua -> Prop :=
  | hasq_int : forall P z, hasq (exp_int P z) P
  | hasq_abs : forall P V e, hasq (exp_abs P V e) P
  | hasq_tabs : forall P V e, hasq (exp_tabs P V e) P
  | hasq_qabs : forall P R e, hasq (exp_qabs P R e) P
  | hasq_inl : forall P e, hasq (exp_inl P e) P
  | hasq_inr : forall P e, hasq (exp_inr P e) P
  | hasq_pair : forall P e1 e2, hasq (exp_pair P e1 e2) P.

Lemma value_qual : forall E Q v P T,
  value v -> typing E Q v (qtyp_qtyp P T) ->
  exists P0, hasq v P0 /\ subqual E P0 P.
Proof.
  intros E Q v P T Hv Ht. inversion Hv; subst.
  - apply typing_inv_int in Ht. apply subqtype_inv in Ht as (Hq & _). eauto using hasq.
  - apply typing_inv_abs in Ht as (T1 & L & _ & Hs). apply subqtype_inv in Hs as (Hq & _). eauto using hasq.
  - apply typing_inv_tabs in Ht as (T1 & L & _ & Hs). apply subqtype_inv in Hs as (Hq & _). eauto using hasq.
  - apply typing_inv_qabs in Ht as (T1 & L & _ & Hs). apply subqtype_inv in Hs as (Hq & _). eauto using hasq.
  - apply typing_inv_inl in Ht as (? & ? & ? & _ & _ & _ & Hs). apply subqtype_inv in Hs as (Hq & _). eauto using hasq.
  - apply typing_inv_inr in Ht as (? & ? & ? & _ & _ & _ & Hs). apply subqtype_inv in Hs as (Hq & _). eauto using hasq.
  - apply typing_inv_pair in Ht as (? & ? & ? & _ & _ & _ & Hs). apply subqtype_inv in Hs as (Hq & _). eauto using hasq.
Qed.

Lemma progress_upqual : forall Q v P T k,
  value v -> typing empty Q v (qtyp_qtyp P T) ->
  exists s', step 〈 v | frame_upqual P :: k 〉 s'.
Proof.
  intros Q v P T k Hv Ht.
  destruct (value_qual _ _ _ _ _ Hv Ht) as (P0 & Hq & Hsq).
  destruct (subqual_sound_empty _ _ Hsq) as (a & b & Ha & Hb & Hab).
  inversion Hv; subst; inversion Hq; subst; eexists.
  - eapply step_upqual_int; eauto.
  - eapply step_upqual_abs; eauto.
  - eapply step_upqual_tabs; eauto.
  - eapply step_upqual_qabs; eauto.
  - eapply step_upqual_inl; eauto.
  - eapply step_upqual_inr; eauto.
  - eapply step_upqual_pair; eauto.
Qed.

Lemma progress_check : forall Q v P R T k,
  value v -> typing empty Q v (qtyp_qtyp (qua_meet P R) T) -> wf_qua empty P -> wf_qua empty R ->
  exists s', step 〈 v | frame_check R :: k 〉 s'.
Proof.
  intros Q v P R T k Hv Ht HwP HwR.
  destruct (value_qual _ _ _ _ _ Hv Ht) as (P0 & Hq & Hsq).
  assert (Hsq' : subqual empty P0 R).
  { eapply subqual_trans; [ exact Hsq | ].
    apply subqual_meet_elimr; [ exact HwP | ].
    pose proof (typing_wf _ _ _ _ Ht) as (hwe & _ & _).
    apply subqual_refl; auto. }
  destruct (subqual_sound_empty _ _ Hsq') as (a & b & Ha & Hb & Hab).
  inversion Hv; subst; inversion Hq; subst; eexists.
  - eapply step_check_int; eauto.
  - eapply step_check_abs; eauto.
  - eapply step_check_tabs; eauto.
  - eapply step_check_qabs; eauto.
  - eapply step_check_inl; eauto.
  - eapply step_check_inr; eauto.
  - eapply step_check_pair; eauto.
Qed.

Lemma pro_val : forall E Q c T U,
  typing_ctx E Q c T U -> E = empty ->
  forall v, value v -> typing E Q v T -> c = done \/ exists s', step 〈 v | c 〉 s'.
Proof.
  intros E Q c T U H.
  induction H; intros HE w Hv Ht; subst.
  - left; reflexivity.
  - (* abs *) right. eexists. apply step_app_2; auto.
  - (* app *)
    right.
    destruct (canon_arrow _ _ _ _ _ _ H0 H1) as (P & V & e1' & -> & Hq).
    destruct (subqual_sound_empty _ _ Hq) as (a & b & Ha & Hb & Hab).
    eexists. eapply step_app_abs; eauto.
    eapply ctx_barrier_compat; eauto.
  - (* tabs *)
    right.
    destruct (canon_all _ _ _ _ _ _ Hv Ht) as (P & V & e1' & -> & Hq).
    destruct (subqual_sound_empty _ _ Hq) as (a & b & Ha & Hb & Hab).
    pose proof (sub_wf _ _ _ H0) as (_ & Hw & _).
    eexists. eapply step_app_tabs; eauto using wf_typ_lc.
    eapply ctx_barrier_compat; eauto.
  - (* qabs *)
    right.
    destruct (canon_qall _ _ _ _ _ _ Hv Ht) as (P & V & e1' & -> & Hq).
    destruct (subqual_sound_empty _ _ Hq) as (a & b & Ha & Hb & Hab).
    pose proof (subqual_wf _ _ _ H0) as (_ & Hw & _).
    eexists. eapply step_app_qabs; eauto using wf_qua_lc.
    eapply ctx_barrier_compat; eauto.
  - (* let *) right. eexists. apply step_let_value; auto.
  - (* inl *) right. eexists. apply step_make_inl; auto.
  - (* inr *) right. eexists. apply step_make_inr; auto.
  - (* case *)
    right.
    destruct (canon_sum _ _ _ _ _ _ Hv Ht) as (P' & v1 & [-> | ->] & Hv1).
    + eexists. apply step_case_inl; auto.
    + eexists. apply step_case_inr; auto.
  - (* pair_1 *) right. eexists. apply step_pair_2; auto.
  - (* pair_2 *) right. eexists. apply step_make_pair; auto.
  - (* first *)
    right.
    destruct (canon_pair _ _ _ _ _ _ Hv Ht) as (P' & v1 & v2 & -> & Hv1 & Hv2).
    eexists. apply step_first_pair; auto.
  - (* second *)
    right.
    destruct (canon_pair _ _ _ _ _ _ Hv Ht) as (P' & v1 & v2 & -> & Hv1 & Hv2).
    eexists. apply step_second_pair; auto.
  - (* barrier *) right. eexists. apply step_barrier; auto.
  - (* upqual *)
    right. eapply progress_upqual; eauto.
  - (* check *)
    right.
    pose proof (typing_ctx_wf _ _ _ _ _ H0) as (_ & _ & hw).
    apply wf_qtyp_inv in hw as (hwP & _).
    eapply progress_check; eauto.
  - (* sub *)
    eapply IHtyping_ctx; eauto. eapply typing_sub; eauto.
  - (* subqual *)
    eapply IHtyping_ctx; eauto. eapply typing_subqual; eauto.
  - (* without *) right. eexists. apply step_elim_without; auto.
  - (* if0 *)
    right.
    destruct (canon_int _ _ _ _ Hv Ht) as (P' & z & ->).
    destruct (Z.eq_dec z 0) as [-> | Hz].
    + eexists. apply step_if0_zero.
    + eexists. apply step_if0_nonzero; auto.
Qed.

Theorem progress : forall s U,
  typing_state empty s U ->
  done_state s \/ exists s', s --> s'.
Proof.
  intros s U Hts.
  inversion Hts as [E0 Q e c T U0 Ht Hc]; subst.
  destruct e.
  - (* int *) 
    destruct (pro_val _ _ _ _ _ Hc eq_refl _ (val_int _ _ _ _ _ Ht) Ht) as [-> | [s' Hs']];
      [ left; apply done_value; eapply val_int; eauto | right; eauto ].
  - exfalso. eapply typing_no_bvar; eauto.
  - exfalso. destruct (typing_inv_var _ _ _ _ Ht) as (T' & Hb). inversion Hb.
  - (* abs *)
    destruct (pro_val _ _ _ _ _ Hc eq_refl _ (val_abs _ _ _ _ _ _ Ht) Ht) as [-> | [s' Hs']];
      [ left; apply done_value; eapply val_abs; eauto | right; eauto ].
  - right. eexists. apply step_app_1.
  - (* tabs *)
    destruct (pro_val _ _ _ _ _ Hc eq_refl _ (val_tabs _ _ _ _ _ _ Ht) Ht) as [-> | [s' Hs']];
      [ left; apply done_value; eapply val_tabs; eauto | right; eauto ].
  - right. eexists. apply step_tapp.
  - (* qabs *)
    destruct (pro_val _ _ _ _ _ Hc eq_refl _ (val_qabs _ _ _ _ _ _ Ht) Ht) as [-> | [s' Hs']];
      [ left; apply done_value; eapply val_qabs; eauto | right; eauto ].
  - right. eexists. apply step_qapp.
  - right. eexists. apply step_let.
  - right. eexists. apply step_inl.
  - right. eexists. apply step_inr.
  - right. eexists. apply step_case.
  - right. eexists. apply step_pair_1.
  - right. eexists. apply step_first.
  - right. eexists. apply step_second.
  - exfalso. eapply typing_no_ref; eauto.
  - exfalso. eapply typing_no_ref_label; eauto.
  - exfalso. eapply typing_no_deref; eauto.
  - exfalso. eapply typing_no_set_ref; eauto.
  - right. eexists. apply step_upqual_1.
  - right. eexists. apply step_check_1.
  - (* without *)
    right.
    destruct (typing_inv_without _ _ _ _ _ Ht) as (Q0 & Q1 & T1 & h1 & h2 & h3 & h4).
    pose proof (subqual_wf _ _ _ h2) as (_ & _ & hw).
    inversion hw; subst.
    match goal with Hw : wf_qua empty _ |- _ => destruct (wf_qua_empty_concretize _ Hw) as (t & Ht0) end.
    eexists. apply step_without; eauto.
  - (* do *)
    right.
    destruct (typing_inv_do _ _ _ _ Ht) as (h1 & h2).
    destruct (subqual_sound_empty _ _ h1) as (a0 & b0 & Ha & Hb & Hab).
    simpl in Ha. inversion Ha; subst.
    eexists. apply step_do.
    eapply ctx_barrier_compat; eauto.
  - right. eexists. apply step_if0.
Qed.

