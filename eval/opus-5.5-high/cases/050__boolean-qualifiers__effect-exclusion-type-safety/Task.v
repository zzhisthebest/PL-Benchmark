Require Import Fsub.EffectExclusion.Tactics.
Require Import Coq.Program.Equality.
Require Export Fsub.EffectExclusion.Fsub_LetSum_Lemmas.

(* ********************************************************************** *)
(** * Free variables and substitution *)

Fixpoint fv_qq (Q : qua) : atoms :=
  match Q with
  | qua_base _ => {}
  | qua_bvar _ => {}
  | qua_fvar X => singleton X
  | qua_meet Q1 Q2 => fv_qq Q1 `union` fv_qq Q2
  | qua_join Q1 Q2 => fv_qq Q1 `union` fv_qq Q2
  | qua_negate Q1 => fv_qq Q1
  end.

Fixpoint fv_tt (T : typ) : atoms :=
  match T with
  | typ_top => {}
  | typ_int => {}
  | typ_bvar _ => {}
  | typ_fvar X => singleton X
  | typ_arrow T1 T2 => fv_tqt T1 `union` fv_tqt T2
  | typ_all T1 T2 => fv_tt T1 `union` fv_tqt T2
  | typ_qall Q T => fv_qq Q `union` fv_tqt T
  | typ_sum T1 T2 => fv_tqt T1 `union` fv_tqt T2
  | typ_pair T1 T2 => fv_tqt T1 `union` fv_tqt T2
  | typ_ref T1 => fv_tqt T1
  end
with fv_tqt (T : qtyp) : atoms :=
  match T with
  | qtyp_qtyp Q T => fv_qq Q `union` fv_tt T
  end.

Fixpoint fv_exp (e : exp) : atoms :=
  match e with
  | exp_int P _ => fv_qq P
  | exp_bvar _ => {}
  | exp_fvar x => singleton x
  | exp_abs P V e1 => fv_qq P `union` fv_tqt V `union` fv_exp e1
  | exp_app e1 e2 => fv_exp e1 `union` fv_exp e2
  | exp_tabs P V e1 => fv_qq P `union` fv_tt V `union` fv_exp e1
  | exp_tapp e1 V => fv_exp e1 `union` fv_tt V
  | exp_qabs P Q e1 => fv_qq P `union` fv_qq Q `union` fv_exp e1
  | exp_qapp e1 Q => fv_exp e1 `union` fv_qq Q
  | exp_let e1 e2 => fv_exp e1 `union` fv_exp e2
  | exp_inl P e1 => fv_qq P `union` fv_exp e1
  | exp_inr P e1 => fv_qq P `union` fv_exp e1
  | exp_case e1 e2 e3 => fv_exp e1 `union` fv_exp e2 `union` fv_exp e3
  | exp_pair P e1 e2 => fv_qq P `union` fv_exp e1 `union` fv_exp e2
  | exp_first e1 => fv_exp e1
  | exp_second e1 => fv_exp e1
  | exp_ref P e1 => fv_qq P `union` fv_exp e1
  | exp_ref_label P _ => fv_qq P
  | exp_deref e1 => fv_exp e1
  | exp_set_ref e1 e2 => fv_exp e1 `union` fv_exp e2
  | exp_upqual P e1 => fv_qq P `union` fv_exp e1
  | exp_check P e1 => fv_qq P `union` fv_exp e1
  | exp_without P e1 => fv_qq P `union` fv_exp e1
  | exp_do _ => {}
  | exp_if0 e1 e2 e3 => fv_exp e1 `union` fv_exp e2 `union` fv_exp e3
  end.

Fixpoint subst_qq (Z : atom) (R : qua) (Q : qua) : qua :=
  match Q with
  | qua_base b => qua_base b
  | qua_bvar n => qua_bvar n
  | qua_fvar X => if X == Z then R else qua_fvar X
  | qua_meet Q1 Q2 => qua_meet (subst_qq Z R Q1) (subst_qq Z R Q2)
  | qua_join Q1 Q2 => qua_join (subst_qq Z R Q1) (subst_qq Z R Q2)
  | qua_negate Q1 => qua_negate (subst_qq Z R Q1)
  end.

Fixpoint subst_tt (Z : atom) (U : typ) (T : typ) : typ :=
  match T with
  | typ_top => typ_top
  | typ_int => typ_int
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

Fixpoint subst_qt (Z : atom) (R : qua) (T : typ) : typ :=
  match T with
  | typ_top => typ_top
  | typ_int => typ_int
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

Fixpoint subst_te (Z : atom) (U : typ) (e : exp) : exp :=
  match e with
  | exp_int P i => exp_int P i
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
  | exp_case e1 e2 e3 => exp_case (subst_te Z U e1) (subst_te Z U e2) (subst_te Z U e3)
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
  | exp_if0 e1 e2 e3 => exp_if0 (subst_te Z U e1) (subst_te Z U e2) (subst_te Z U e3)
  end.

Fixpoint subst_qe (Z : atom) (R : qua) (e : exp) : exp :=
  match e with
  | exp_int P i => exp_int (subst_qq Z R P) i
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
  | exp_case e1 e2 e3 => exp_case (subst_qe Z R e1) (subst_qe Z R e2) (subst_qe Z R e3)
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
  | exp_if0 e1 e2 e3 => exp_if0 (subst_qe Z R e1) (subst_qe Z R e2) (subst_qe Z R e3)
  end.

Fixpoint subst_ee (z : atom) (u : exp) (e : exp) : exp :=
  match e with
  | exp_int P i => exp_int P i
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
  | exp_case e1 e2 e3 => exp_case (subst_ee z u e1) (subst_ee z u e2) (subst_ee z u e3)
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
  | exp_if0 e1 e2 e3 => exp_if0 (subst_ee z u e1) (subst_ee z u e2) (subst_ee z u e3)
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

Definition fv_b (b : binding) : atoms :=
  match b with
  | bind_sub T => fv_tt T
  | bind_typ T => fv_tqt T
  | bind_qua Q => fv_qq Q
  end.

Ltac gather_atoms ::=
  let A := gather_atoms_with (fun x : atoms => x) in
  let B := gather_atoms_with (fun x : atom => singleton x) in
  let C := gather_atoms_with (fun x : exp => fv_exp x) in
  let D := gather_atoms_with (fun x : typ => fv_tt x) in
  let D' := gather_atoms_with (fun x : qtyp => fv_tqt x) in
  let F := gather_atoms_with (fun x : qua => fv_qq x) in
  let G := gather_atoms_with (fun x : env => dom x) in
  constr:(A `union` B `union` C `union` D `union` D' `union` F `union` G).

Scheme typ_mut := Induction for typ Sort Prop
  with qtyp_mut := Induction for qtyp Sort Prop.
Combined Scheme typ_qtyp_mutind from typ_mut, qtyp_mut.

Scheme type_mut := Induction for type Sort Prop
  with qtype_mut := Induction for qtype Sort Prop.
Combined Scheme type_qtype_mutind from type_mut, qtype_mut.

Scheme wf_typ_mut := Induction for wf_typ Sort Prop
  with wf_qtyp_mut := Induction for wf_qtyp Sort Prop.
Combined Scheme wf_typ_qtyp_mutind from wf_typ_mut, wf_qtyp_mut.

Scheme sub_mut := Induction for sub Sort Prop
  with subqtype_mut := Induction for subqtype Sort Prop.
Combined Scheme sub_qtyp_mutind from sub_mut, subqtype_mut.

(* ********************************************************************** *)
(** * Local closure core lemmas *)

Ltac inj_all :=
  repeat match goal with
  | H : ?C _ = ?C _ |- _ => injection H; clear H; intros
  | H : ?C _ _ = ?C _ _ |- _ => injection H; clear H; intros
  | H : ?C _ _ _ = ?C _ _ _ |- _ => injection H; clear H; intros
  end.

Ltac core_solve :=
  intros; simpl in *; inj_all;
  try solve [ f_equal; eauto ];
  try solve [ repeat (match goal with
                     | |- context [if ?c then _ else _] => destruct c
                     | H : context [if ?c then _ else _] |- _ => destruct c
                     end; simpl in * ); subst; simpl in *; try congruence; auto ].

Lemma open_qq_rec_core : forall Q j V i U,
  i <> j ->
  open_qq_rec j V (open_qq_rec i U Q) = open_qq_rec i U Q ->
  open_qq_rec j V Q = Q.
Proof.
  induction Q; core_solve; f_equal; eauto.
Qed.

Lemma open_tt_rec_core :
  (forall T j V i U, i <> j ->
    open_tt_rec j V (open_tt_rec i U T) = open_tt_rec i U T ->
    open_tt_rec j V T = T) /\
  (forall T j V i U, i <> j ->
    open_tqt_rec j V (open_tqt_rec i U T) = open_tqt_rec i U T ->
    open_tqt_rec j V T = T).
Proof.
  apply typ_qtyp_mutind; core_solve; f_equal; eauto.
Qed.

Lemma open_tt_qt_rec_core :
  (forall T j V i U,
    open_tt_rec j V (open_qt_rec i U T) = open_qt_rec i U T ->
    open_tt_rec j V T = T) /\
  (forall T j V i U,
    open_tqt_rec j V (open_qqt_rec i U T) = open_qqt_rec i U T ->
    open_tqt_rec j V T = T).
Proof.
  apply typ_qtyp_mutind; core_solve; f_equal; eauto.
Qed.

Lemma open_qt_tt_rec_core :
  (forall T j V i U,
    open_qt_rec j V (open_tt_rec i U T) = open_tt_rec i U T ->
    open_qt_rec j V T = T) /\
  (forall T j V i U,
    open_qqt_rec j V (open_tqt_rec i U T) = open_tqt_rec i U T ->
    open_qqt_rec j V T = T).
Proof.
  apply typ_qtyp_mutind; core_solve; f_equal; eauto.
Qed.

Lemma open_qt_rec_core :
  (forall T j V i U, i <> j ->
    open_qt_rec j V (open_qt_rec i U T) = open_qt_rec i U T ->
    open_qt_rec j V T = T) /\
  (forall T j V i U, i <> j ->
    open_qqt_rec j V (open_qqt_rec i U T) = open_qqt_rec i U T ->
    open_qqt_rec j V T = T).
Proof.
  apply typ_qtyp_mutind; core_solve; f_equal; eauto using open_qq_rec_core.
Qed.

Lemma qual_open_qq_rec : forall Q k R,
  qual Q -> open_qq_rec k R Q = Q.
Proof.
  intros Q k R H; revert k; induction H; intros; simpl; f_equal; auto.
Qed.

Lemma type_open_rec :
  (forall T, type T -> forall k U R,
    open_tt_rec k U T = T /\ open_qt_rec k R T = T) /\
  (forall T, qtype T -> forall k U R,
    open_tqt_rec k U T = T /\ open_qqt_rec k R T = T).
Proof.
  apply type_qtype_mutind; intros; simpl; auto.
  - edestruct (H k U R); edestruct (H0 (S k) U R); split; f_equal; auto.
  - edestruct (H k U R). split; f_equal; auto.
    + pick fresh X. edestruct (H0 X ltac:(auto) (S k) U R).
      eapply (proj2 open_tt_rec_core); [|eauto]. auto.
    + pick fresh X. edestruct (H0 X ltac:(auto) (S k) U R).
      eapply (proj2 open_qt_tt_rec_core); eauto.
  - split; f_equal; auto using qual_open_qq_rec.
    + pick fresh X. edestruct (H X ltac:(auto) (S k) U R).
      eapply (proj2 open_tt_qt_rec_core); eauto.
    + pick fresh X. edestruct (H X ltac:(auto) (S k) U R).
      eapply (proj2 open_qt_rec_core); [|eauto]. auto.
  - edestruct (H k U R); edestruct (H0 k U R); split; f_equal; auto.
  - edestruct (H k U R); edestruct (H0 k U R); split; f_equal; auto.
  - edestruct (H k U R); split; f_equal; auto using qual_open_qq_rec.
Qed.

Lemma type_open_tt_rec : forall T k U, type T -> open_tt_rec k U T = T.
Proof. intros. apply (proj1 type_open_rec T H k U (qua_base bot)). Qed.
Lemma type_open_qt_rec : forall T k R, type T -> open_qt_rec k R T = T.
Proof. intros. apply (proj1 type_open_rec T H k typ_top R). Qed.
Lemma qtype_open_tqt_rec : forall T k U, qtype T -> open_tqt_rec k U T = T.
Proof. intros. apply (proj2 type_open_rec T H k U (qua_base bot)). Qed.
Lemma qtype_open_qqt_rec : forall T k R, qtype T -> open_qqt_rec k R T = T.
Proof. intros. apply (proj2 type_open_rec T H k typ_top R). Qed.

Definition open_tt_rec_core1 := proj1 open_tt_rec_core.
Definition open_tqt_rec_core1 := proj2 open_tt_rec_core.
Definition open_tt_qt_rec_core1 := proj1 open_tt_qt_rec_core.
Definition open_tqt_qqt_rec_core1 := proj2 open_tt_qt_rec_core.
Definition open_qt_tt_rec_core1 := proj1 open_qt_tt_rec_core.
Definition open_qqt_tqt_rec_core1 := proj2 open_qt_tt_rec_core.
Definition open_qt_rec_core1 := proj1 open_qt_rec_core.
Definition open_qqt_rec_core1 := proj2 open_qt_rec_core.

#[local] Hint Extern 1 (S _ <> S _) => congruence : core.

Ltac core_solve2 lems :=
  intros; simpl in *; inj_all;
  try solve [ f_equal; eauto using lems ];
  try solve [ repeat (match goal with
                     | |- context [if ?c then _ else _] => destruct c
                     | H : context [if ?c then _ else _] |- _ => destruct c
                     end; simpl in * ); subst; simpl in *; try congruence; auto ].

Lemma open_ee_rec_core : forall e j v i u, i <> j ->
  open_ee_rec j v (open_ee_rec i u e) = open_ee_rec i u e ->
  open_ee_rec j v e = e.
Proof. induction e; core_solve2 open_qq_rec_core; f_equal; eauto. Qed.

Lemma open_ee_te_rec_core : forall e j v i u,
  open_ee_rec j v (open_te_rec i u e) = open_te_rec i u e ->
  open_ee_rec j v e = e.
Proof. induction e; core_solve2 open_qq_rec_core; f_equal; eauto. Qed.

Lemma open_ee_qe_rec_core : forall e j v i u,
  open_ee_rec j v (open_qe_rec i u e) = open_qe_rec i u e ->
  open_ee_rec j v e = e.
Proof. induction e; core_solve2 open_qq_rec_core; f_equal; eauto. Qed.

Lemma open_te_ee_rec_core : forall e j v i u,
  open_te_rec j v (open_ee_rec i u e) = open_ee_rec i u e ->
  open_te_rec j v e = e.
Proof. induction e; core_solve2 open_qq_rec_core; f_equal; eauto. Qed.

Lemma open_te_rec_core : forall e j v i u, i <> j ->
  open_te_rec j v (open_te_rec i u e) = open_te_rec i u e ->
  open_te_rec j v e = e.
Proof.
  induction e; core_solve2 open_tt_rec_core1; f_equal;
    eauto using open_tt_rec_core1, open_tqt_rec_core1.
Qed.

Lemma open_te_qe_rec_core : forall e j v i u,
  open_te_rec j v (open_qe_rec i u e) = open_qe_rec i u e ->
  open_te_rec j v e = e.
Proof.
  induction e; core_solve2 open_tt_qt_rec_core1; f_equal;
    eauto using open_tt_qt_rec_core1, open_tqt_qqt_rec_core1.
Qed.

Lemma open_qe_ee_rec_core : forall e j v i u,
  open_qe_rec j v (open_ee_rec i u e) = open_ee_rec i u e ->
  open_qe_rec j v e = e.
Proof. induction e; core_solve2 open_qq_rec_core; f_equal; eauto. Qed.

Lemma open_qe_te_rec_core : forall e j v i u,
  open_qe_rec j v (open_te_rec i u e) = open_te_rec i u e ->
  open_qe_rec j v e = e.
Proof.
  induction e; core_solve2 open_qt_tt_rec_core1; f_equal;
    eauto using open_qt_tt_rec_core1, open_qqt_tqt_rec_core1.
Qed.

Lemma open_qe_rec_core : forall e j v i u, i <> j ->
  open_qe_rec j v (open_qe_rec i u e) = open_qe_rec i u e ->
  open_qe_rec j v e = e.
Proof.
  induction e; core_solve2 open_qq_rec_core; f_equal;
    eauto using open_qq_rec_core, open_qt_rec_core1, open_qqt_rec_core1.
Qed.

Ltac expr_open_solve core_ee core_te core_qe :=
  intros; simpl; f_equal;
  auto using qual_open_qq_rec, type_open_tt_rec, type_open_qt_rec,
    qtype_open_tqt_rec, qtype_open_qqt_rec;
  unfold open_ee, open_te, open_qe in *;
  let y := fresh "y" in pick fresh y;
  repeat match goal with
         | H : forall x, x `notin` ?L -> _ |- _ => specialize (H y ltac:(auto))
         end;
  first [ solve [eapply core_ee with (i := 0); [auto | eauto]]
        | solve [eapply core_ee with (i := 0); eauto]
        | solve [eapply core_te with (i := 0); eauto]
        | solve [eapply core_qe with (i := 0); eauto] ].

Lemma expr_open_ee_rec : forall e, expr e -> forall k u, open_ee_rec k u e = e.
Proof.
  induction 1;
    try solve [expr_open_solve open_ee_rec_core open_ee_te_rec_core open_ee_qe_rec_core].
Qed.

Lemma expr_open_te_rec : forall e, expr e -> forall k u, open_te_rec k u e = e.
Proof.
  induction 1;
    try solve [expr_open_solve open_te_rec_core open_te_ee_rec_core open_te_qe_rec_core].
Qed.

Lemma expr_open_qe_rec : forall e, expr e -> forall k u, open_qe_rec k u e = e.
Proof.
  induction 1;
    try solve [expr_open_solve open_qe_rec_core open_qe_ee_rec_core open_qe_te_rec_core].
Qed.


#[local] Hint Extern 1 (S _ <> S _) => congruence : core.

Ltac destr_ifs :=
  repeat (match goal with
          | |- context [if ?c then _ else _] => destruct c
          | H : context [if ?c then _ else _] |- _ => destruct c
          end; simpl in * ); subst.

(* fresh *)
Ltac fresh_solve :=
  intros; simpl in *; destruct_notin; destr_ifs; try solve [f_equal; eauto];
  try solve [exfalso; auto].

Lemma subst_qq_fresh : forall Z R Q, Z `notin` fv_qq Q -> subst_qq Z R Q = Q.
Proof. induction Q; fresh_solve. Qed.

Lemma subst_tt_fresh_mut :
  (forall T Z U, Z `notin` fv_tt T -> subst_tt Z U T = T) /\
  (forall T Z U, Z `notin` fv_tqt T -> subst_tqt Z U T = T).
Proof. apply typ_qtyp_mutind; fresh_solve. Qed.

Lemma subst_tt_fresh : forall Z U T, Z `notin` fv_tt T -> subst_tt Z U T = T.
Proof. intros; apply subst_tt_fresh_mut; auto. Qed.
Lemma subst_tqt_fresh : forall Z U T, Z `notin` fv_tqt T -> subst_tqt Z U T = T.
Proof. intros; apply subst_tt_fresh_mut; auto. Qed.

Lemma subst_qt_fresh_mut :
  (forall T Z U, Z `notin` fv_tt T -> subst_qt Z U T = T) /\
  (forall T Z U, Z `notin` fv_tqt T -> subst_qqt Z U T = T).
Proof. apply typ_qtyp_mutind; fresh_solve; f_equal; eauto using subst_qq_fresh. Qed.

Lemma subst_qt_fresh : forall Z U T, Z `notin` fv_tt T -> subst_qt Z U T = T.
Proof. intros; apply subst_qt_fresh_mut; auto. Qed.
Lemma subst_qqt_fresh : forall Z U T, Z `notin` fv_tqt T -> subst_qqt Z U T = T.
Proof. intros; apply subst_qt_fresh_mut; auto. Qed.

Lemma subst_te_fresh : forall Z U e, Z `notin` fv_exp e -> subst_te Z U e = e.
Proof.
  induction e; fresh_solve; f_equal; eauto using subst_tt_fresh, subst_tqt_fresh.
Qed.

Lemma subst_qe_fresh : forall Z U e, Z `notin` fv_exp e -> subst_qe Z U e = e.
Proof.
  induction e; fresh_solve; f_equal;
    eauto using subst_qt_fresh, subst_qqt_fresh, subst_qq_fresh.
Qed.

Lemma subst_ee_fresh : forall Z U e, Z `notin` fv_exp e -> subst_ee Z U e = e.
Proof. induction e; fresh_solve. Qed.

(* open / subst commute *)

Create HintDb lngen.
#[local] Hint Resolve qual_open_qq_rec type_open_tt_rec type_open_qt_rec
  qtype_open_tqt_rec qtype_open_qqt_rec expr_open_ee_rec expr_open_te_rec
  expr_open_qe_rec subst_qq_fresh : lngen.

Ltac comm_solve :=
  intros; simpl; destr_ifs; simpl;
  try solve [f_equal; eauto with lngen];
  try solve [symmetry; eauto with lngen].

Lemma subst_qq_open_qq_rec : forall P Z R k Q, qual R ->
  subst_qq Z R (open_qq_rec k Q P) = open_qq_rec k (subst_qq Z R Q) (subst_qq Z R P).
Proof. induction P; comm_solve. Qed.
#[local] Hint Resolve subst_qq_open_qq_rec : lngen.

Lemma subst_tt_open_tt_rec_mut :
  (forall T Z P k U, type P ->
    subst_tt Z P (open_tt_rec k U T) = open_tt_rec k (subst_tt Z P U) (subst_tt Z P T)) /\
  (forall T Z P k U, type P ->
    subst_tqt Z P (open_tqt_rec k U T) = open_tqt_rec k (subst_tt Z P U) (subst_tqt Z P T)).
Proof. apply typ_qtyp_mutind; comm_solve. Qed.

Lemma subst_tt_open_qt_rec_mut :
  (forall T Z P k R, type P ->
    subst_tt Z P (open_qt_rec k R T) = open_qt_rec k R (subst_tt Z P T)) /\
  (forall T Z P k R, type P ->
    subst_tqt Z P (open_qqt_rec k R T) = open_qqt_rec k R (subst_tqt Z P T)).
Proof. apply typ_qtyp_mutind; comm_solve. Qed.

Lemma subst_qt_open_tt_rec_mut :
  (forall T Z R k U,
    subst_qt Z R (open_tt_rec k U T) = open_tt_rec k (subst_qt Z R U) (subst_qt Z R T)) /\
  (forall T Z R k U,
    subst_qqt Z R (open_tqt_rec k U T) = open_tqt_rec k (subst_qt Z R U) (subst_qqt Z R T)).
Proof. apply typ_qtyp_mutind; comm_solve. Qed.

Lemma subst_qt_open_qt_rec_mut :
  (forall T Z R k Q, qual R ->
    subst_qt Z R (open_qt_rec k Q T) = open_qt_rec k (subst_qq Z R Q) (subst_qt Z R T)) /\
  (forall T Z R k Q, qual R ->
    subst_qqt Z R (open_qqt_rec k Q T) = open_qqt_rec k (subst_qq Z R Q) (subst_qqt Z R T)).
Proof. apply typ_qtyp_mutind; comm_solve. Qed.

Definition subst_tt_open_tt_rec := proj1 subst_tt_open_tt_rec_mut.
Definition subst_tqt_open_tqt_rec := proj2 subst_tt_open_tt_rec_mut.
Definition subst_tt_open_qt_rec := proj1 subst_tt_open_qt_rec_mut.
Definition subst_tqt_open_qqt_rec := proj2 subst_tt_open_qt_rec_mut.
Definition subst_qt_open_tt_rec := proj1 subst_qt_open_tt_rec_mut.
Definition subst_qqt_open_tqt_rec := proj2 subst_qt_open_tt_rec_mut.
Definition subst_qt_open_qt_rec := proj1 subst_qt_open_qt_rec_mut.
Definition subst_qqt_open_qqt_rec := proj2 subst_qt_open_qt_rec_mut.
#[local] Hint Resolve subst_qq_open_qq_rec subst_tt_open_tt_rec subst_tqt_open_tqt_rec
  subst_tt_open_qt_rec subst_tqt_open_qqt_rec subst_qt_open_tt_rec
  subst_qqt_open_tqt_rec subst_qt_open_qt_rec subst_qqt_open_qqt_rec : lngen.

Lemma subst_te_open_te_rec : forall e Z P k U, type P ->
  subst_te Z P (open_te_rec k U e) = open_te_rec k (subst_tt Z P U) (subst_te Z P e).
Proof. induction e; comm_solve. Qed.

Lemma subst_te_open_qe_rec : forall e Z P k R, type P ->
  subst_te Z P (open_qe_rec k R e) = open_qe_rec k R (subst_te Z P e).
Proof. induction e; comm_solve. Qed.

Lemma subst_te_open_ee_rec : forall e Z P k u,
  subst_te Z P (open_ee_rec k u e) = open_ee_rec k (subst_te Z P u) (subst_te Z P e).
Proof. induction e; comm_solve. Qed.

Lemma subst_qe_open_te_rec : forall e Z R k U,
  subst_qe Z R (open_te_rec k U e) = open_te_rec k (subst_qt Z R U) (subst_qe Z R e).
Proof. induction e; comm_solve. Qed.

Lemma subst_qe_open_qe_rec : forall e Z R k Q, qual R ->
  subst_qe Z R (open_qe_rec k Q e) = open_qe_rec k (subst_qq Z R Q) (subst_qe Z R e).
Proof.
  induction e;
    comm_solve.
Qed.

Lemma subst_qe_open_ee_rec : forall e Z R k u,
  subst_qe Z R (open_ee_rec k u e) = open_ee_rec k (subst_qe Z R u) (subst_qe Z R e).
Proof. induction e; comm_solve. Qed.

Lemma subst_ee_open_ee_rec : forall e z u k v, expr u ->
  subst_ee z u (open_ee_rec k v e) = open_ee_rec k (subst_ee z u v) (subst_ee z u e).
Proof. induction e; comm_solve. Qed.

Lemma subst_ee_open_te_rec : forall e z u k U, expr u ->
  subst_ee z u (open_te_rec k U e) = open_te_rec k U (subst_ee z u e).
Proof. induction e; comm_solve. Qed.

Lemma subst_ee_open_qe_rec : forall e z u k R, expr u ->
  subst_ee z u (open_qe_rec k R e) = open_qe_rec k R (subst_ee z u e).
Proof. induction e; comm_solve. Qed.

(* intro *)

Ltac intro_solve :=
  intros; simpl in *; destruct_notin; destr_ifs; simpl;
  try solve [f_equal; eauto with lngen];
  try solve [exfalso; auto].

Lemma subst_qq_intro_rec : forall Q X R k, X `notin` fv_qq Q ->
  open_qq_rec k R Q = subst_qq X R (open_qq_rec k (qua_fvar X) Q).
Proof. induction Q; intro_solve. Qed.
#[local] Hint Resolve subst_qq_intro_rec : lngen.

Lemma subst_tt_intro_rec_mut :
  (forall T X U k, X `notin` fv_tt T ->
    open_tt_rec k U T = subst_tt X U (open_tt_rec k (typ_fvar X) T)) /\
  (forall T X U k, X `notin` fv_tqt T ->
    open_tqt_rec k U T = subst_tqt X U (open_tqt_rec k (typ_fvar X) T)).
Proof. apply typ_qtyp_mutind; intro_solve. Qed.
Definition subst_tt_intro_rec := proj1 subst_tt_intro_rec_mut.
Definition subst_tqt_intro_rec := proj2 subst_tt_intro_rec_mut.
#[local] Hint Resolve subst_tt_intro_rec subst_tqt_intro_rec : lngen.

Lemma subst_qt_intro_rec_mut :
  (forall T X R k, X `notin` fv_tt T ->
    open_qt_rec k R T = subst_qt X R (open_qt_rec k (qua_fvar X) T)) /\
  (forall T X R k, X `notin` fv_tqt T ->
    open_qqt_rec k R T = subst_qqt X R (open_qqt_rec k (qua_fvar X) T)).
Proof. apply typ_qtyp_mutind; intro_solve. Qed.
Definition subst_qt_intro_rec := proj1 subst_qt_intro_rec_mut.
Definition subst_qqt_intro_rec := proj2 subst_qt_intro_rec_mut.
#[local] Hint Resolve subst_qt_intro_rec subst_qqt_intro_rec : lngen.

Lemma subst_te_intro_rec : forall e X U k, X `notin` fv_exp e ->
  open_te_rec k U e = subst_te X U (open_te_rec k (typ_fvar X) e).
Proof.
  induction e; intro_solve.
Qed.

Lemma subst_qe_intro_rec : forall e X R k, X `notin` fv_exp e ->
  open_qe_rec k R e = subst_qe X R (open_qe_rec k (qua_fvar X) e).
Proof.
  induction e;
    intro_solve.
Qed.

Lemma subst_ee_intro_rec : forall e x u k, x `notin` fv_exp e ->
  open_ee_rec k u e = subst_ee x u (open_ee_rec k (exp_fvar x) e).
Proof. induction e; intro_solve. Qed.

Lemma subst_tqt_intro : forall X T U, X `notin` fv_tqt T ->
  open_tqt T U = subst_tqt X U (open_tqt T X).
Proof. intros; apply subst_tt_intro_rec_mut; auto. Qed.

Lemma subst_qqt_intro : forall X T R, X `notin` fv_tqt T ->
  open_qqt T R = subst_qqt X R (open_qqt T X).
Proof. intros; apply subst_qt_intro_rec_mut; auto. Qed.

Lemma subst_te_intro : forall X e U, X `notin` fv_exp e ->
  open_te e U = subst_te X U (open_te e X).
Proof. intros; apply subst_te_intro_rec; auto. Qed.

Lemma subst_qe_intro : forall X e R, X `notin` fv_exp e ->
  open_qe e R = subst_qe X R (open_qe e X).
Proof. intros; apply subst_qe_intro_rec; auto. Qed.

Lemma subst_ee_intro : forall x e u, x `notin` fv_exp e ->
  open_ee e u = subst_ee x u (open_ee e x).
Proof. intros; apply subst_ee_intro_rec; auto. Qed.

(* var versions *)

Lemma subst_tqt_open_tqt_var : forall Z P (X : atom) T, X <> Z -> type P ->
  open_tqt (subst_tqt Z P T) X = subst_tqt Z P (open_tqt T X).
Proof.
  intros; unfold open_tqt; rewrite subst_tqt_open_tqt_rec; simpl; auto.
  destruct (X == Z); congruence.
Qed.

Lemma subst_tqt_open_qqt_var : forall Z P (X : atom) T, type P ->
  open_qqt (subst_tqt Z P T) X = subst_tqt Z P (open_qqt T X).
Proof. intros; unfold open_qqt; rewrite subst_tqt_open_qqt_rec; auto. Qed.

Lemma subst_qqt_open_tqt_var : forall Z R (X : atom) T,
  open_tqt (subst_qqt Z R T) X = subst_qqt Z R (open_tqt T X).
Proof. intros; unfold open_tqt; rewrite subst_qqt_open_tqt_rec; auto. Qed.

Lemma subst_qqt_open_qqt_var : forall Z R (X : atom) T, X <> Z -> qual R ->
  open_qqt (subst_qqt Z R T) X = subst_qqt Z R (open_qqt T X).
Proof.
  intros; unfold open_qqt; rewrite subst_qqt_open_qqt_rec; simpl; auto.
  destruct (X == Z); congruence.
Qed.

Lemma subst_tqt_open_tqt : forall Z P T U, type P ->
  subst_tqt Z P (open_tqt T U) = open_tqt (subst_tqt Z P T) (subst_tt Z P U).
Proof. intros; unfold open_tqt; rewrite subst_tqt_open_tqt_rec; auto. Qed.

Lemma subst_tqt_open_qqt : forall Z P T R, type P ->
  subst_tqt Z P (open_qqt T R) = open_qqt (subst_tqt Z P T) R.
Proof. intros; unfold open_qqt; rewrite subst_tqt_open_qqt_rec; auto. Qed.

Lemma subst_qqt_open_tqt : forall Z R T U,
  subst_qqt Z R (open_tqt T U) = open_tqt (subst_qqt Z R T) (subst_qt Z R U).
Proof. intros; unfold open_tqt; rewrite subst_qqt_open_tqt_rec; auto. Qed.

Lemma subst_qqt_open_qqt : forall Z R T Q, qual R ->
  subst_qqt Z R (open_qqt T Q) = open_qqt (subst_qqt Z R T) (subst_qq Z R Q).
Proof. intros; unfold open_qqt; rewrite subst_qqt_open_qqt_rec; auto. Qed.

Lemma subst_te_open_ee_var : forall Z P (x : atom) e,
  open_ee (subst_te Z P e) x = subst_te Z P (open_ee e x).
Proof. intros; unfold open_ee; rewrite subst_te_open_ee_rec; auto. Qed.

Lemma subst_te_open_te_var : forall Z P (X : atom) e, X <> Z -> type P ->
  open_te (subst_te Z P e) X = subst_te Z P (open_te e X).
Proof.
  intros; unfold open_te; rewrite subst_te_open_te_rec; simpl; auto.
  destruct (X == Z); congruence.
Qed.

Lemma subst_te_open_qe_var : forall Z P (X : atom) e, type P ->
  open_qe (subst_te Z P e) X = subst_te Z P (open_qe e X).
Proof. intros; unfold open_qe; rewrite subst_te_open_qe_rec; auto. Qed.

Lemma subst_qe_open_ee_var : forall Z R (x : atom) e,
  open_ee (subst_qe Z R e) x = subst_qe Z R (open_ee e x).
Proof. intros; unfold open_ee; rewrite subst_qe_open_ee_rec; auto. Qed.

Lemma subst_qe_open_te_var : forall Z R (X : atom) e,
  open_te (subst_qe Z R e) X = subst_qe Z R (open_te e X).
Proof. intros; unfold open_te; rewrite subst_qe_open_te_rec; auto. Qed.

Lemma subst_qe_open_qe_var : forall Z R (X : atom) e, X <> Z -> qual R ->
  open_qe (subst_qe Z R e) X = subst_qe Z R (open_qe e X).
Proof.
  intros; unfold open_qe; rewrite subst_qe_open_qe_rec; simpl; auto.
  destruct (X == Z); congruence.
Qed.

Lemma subst_ee_open_ee_var : forall z u (x : atom) e, x <> z -> expr u ->
  open_ee (subst_ee z u e) x = subst_ee z u (open_ee e x).
Proof.
  intros; unfold open_ee; rewrite subst_ee_open_ee_rec; simpl; auto.
  destruct (x == z); congruence.
Qed.

Lemma subst_ee_open_te_var : forall z u (X : atom) e, expr u ->
  open_te (subst_ee z u e) X = subst_ee z u (open_te e X).
Proof. intros; unfold open_te; rewrite subst_ee_open_te_rec; auto. Qed.

Lemma subst_ee_open_qe_var : forall z u (X : atom) e, expr u ->
  open_qe (subst_ee z u e) X = subst_ee z u (open_qe e X).
Proof. intros; unfold open_qe; rewrite subst_ee_open_qe_rec; auto. Qed.


(* ********************************************************************** *)
(** * Free variables under opening *)

Lemma notin_fv_open_qq_rec : forall Q k R X,
  X `notin` fv_qq (open_qq_rec k R Q) -> X `notin` fv_qq Q.
Proof. induction Q; intros; simpl in *; destruct_notin; eauto. Qed.

Lemma notin_fv_open_tt_rec_mut :
  (forall T k U X, X `notin` fv_tt (open_tt_rec k U T) -> X `notin` fv_tt T) /\
  (forall T k U X, X `notin` fv_tqt (open_tqt_rec k U T) -> X `notin` fv_tqt T).
Proof. apply typ_qtyp_mutind; intros; simpl in *; destruct_notin; eauto. Qed.

Lemma notin_fv_open_qt_rec_mut :
  (forall T k U X, X `notin` fv_tt (open_qt_rec k U T) -> X `notin` fv_tt T) /\
  (forall T k U X, X `notin` fv_tqt (open_qqt_rec k U T) -> X `notin` fv_tqt T).
Proof.
  apply typ_qtyp_mutind; intros; simpl in *; destruct_notin; eauto using notin_fv_open_qq_rec.
Qed.

Lemma notin_fv_open_tqt : forall X T U,
  X `notin` fv_tqt (open_tqt T U) -> X `notin` fv_tqt T.
Proof. intros. eapply notin_fv_open_tt_rec_mut; eauto. Qed.

Lemma notin_fv_open_qqt : forall X T R,
  X `notin` fv_tqt (open_qqt T R) -> X `notin` fv_tqt T.
Proof. intros. eapply notin_fv_open_qt_rec_mut; eauto. Qed.

(* ********************************************************************** *)
(** * Environment monotonicity for well-formedness *)

Definition env_qsub (E E' : env) : Prop :=
  forall X R, binds X (bind_qua R) E -> exists R', binds X (bind_qua R') E'.

Definition env_tsub (E E' : env) : Prop :=
  forall X U, binds X (bind_sub U) E -> exists U', binds X (bind_sub U') E'.

Lemma env_qsub_cons : forall E E' X b,
  env_qsub E E' -> env_qsub (X ~ b ++ E) (X ~ b ++ E').
Proof.
  unfold env_qsub; intros; analyze_binds H0; eauto.
  edestruct H as [R' ?]; eauto.
Qed.

Lemma env_tsub_cons : forall E E' X b,
  env_tsub E E' -> env_tsub (X ~ b ++ E) (X ~ b ++ E').
Proof.
  unfold env_tsub; intros; analyze_binds H0; eauto.
  edestruct H as [R' ?]; eauto.
Qed.

#[export] Hint Resolve env_qsub_cons env_tsub_cons : core.

Lemma wf_qua_mono : forall E Q, wf_qua E Q -> forall E', env_qsub E E' -> wf_qua E' Q.
Proof.
  induction 1; intros; eauto using wf_qua.
  destruct (H0 _ _ H) as [R' ?]. eauto using wf_qua.
Qed.

Lemma wf_typ_mono_mut :
  (forall E T, wf_typ E T -> forall E', env_qsub E E' -> env_tsub E E' -> wf_typ E' T) /\
  (forall E T, wf_qtyp E T -> forall E', env_qsub E E' -> env_tsub E E' -> wf_qtyp E' T).
Proof.
  apply wf_typ_qtyp_mutind; intros; eauto using wf_typ, wf_qtyp, wf_qua_mono.
  - unfold env_tsub in *. edestruct H0 as [U' ?]; eauto using wf_typ.
  - eapply wf_typ_all with (L := L); eauto.
  - eapply wf_typ_qall with (L := L); eauto using wf_qua_mono.
Qed.

Lemma wf_typ_mono : forall E T E',
  wf_typ E T -> env_qsub E E' -> env_tsub E E' -> wf_typ E' T.
Proof. intros; eapply wf_typ_mono_mut; eauto. Qed.

Lemma wf_qtyp_mono : forall E T E',
  wf_qtyp E T -> env_qsub E E' -> env_tsub E E' -> wf_qtyp E' T.
Proof. intros; eapply wf_typ_mono_mut; eauto. Qed.

Lemma env_qsub_weaken : forall G F E, env_qsub (G ++ E) (G ++ F ++ E).
Proof. unfold env_qsub; intros; eauto using binds_weaken. Qed.
Lemma env_tsub_weaken : forall G F E, env_tsub (G ++ E) (G ++ F ++ E).
Proof. unfold env_tsub; intros; eauto using binds_weaken. Qed.

Lemma env_qsub_weaken_head : forall F E, env_qsub E (F ++ E).
Proof. unfold env_qsub; intros; eauto. Qed.
Lemma env_tsub_weaken_head : forall F E, env_tsub E (F ++ E).
Proof. unfold env_tsub; intros; eauto. Qed.

Lemma env_qsub_narrow_sub : forall G X U V E,
  env_qsub (G ++ X ~ bind_sub U ++ E) (G ++ X ~ bind_sub V ++ E).
Proof. unfold env_qsub; intros; analyze_binds H; eauto. Qed.
Lemma env_tsub_narrow_sub : forall G X U V E,
  env_tsub (G ++ X ~ bind_sub U ++ E) (G ++ X ~ bind_sub V ++ E).
Proof. unfold env_tsub; intros; analyze_binds H; eauto. Qed.
Lemma env_qsub_narrow_qua : forall G X U V E,
  env_qsub (G ++ X ~ bind_qua U ++ E) (G ++ X ~ bind_qua V ++ E).
Proof. unfold env_qsub; intros; analyze_binds H; eauto. Qed.
Lemma env_tsub_narrow_qua : forall G X U V E,
  env_tsub (G ++ X ~ bind_qua U ++ E) (G ++ X ~ bind_qua V ++ E).
Proof. unfold env_tsub; intros; analyze_binds H; eauto. Qed.
Lemma env_qsub_strengthen_typ : forall G x U E,
  env_qsub (G ++ x ~ bind_typ U ++ E) (G ++ E).
Proof. unfold env_qsub; intros; analyze_binds H; eauto. Qed.
Lemma env_tsub_strengthen_typ : forall G x U E,
  env_tsub (G ++ x ~ bind_typ U ++ E) (G ++ E).
Proof. unfold env_tsub; intros; analyze_binds H; eauto. Qed.
Lemma env_qsub_strengthen_sub : forall G x U E,
  env_qsub (G ++ x ~ bind_sub U ++ E) (G ++ E).
Proof. unfold env_qsub; intros; analyze_binds H; eauto. Qed.

#[export] Hint Resolve env_qsub_weaken env_tsub_weaken env_qsub_weaken_head
  env_tsub_weaken_head env_qsub_narrow_sub env_tsub_narrow_sub
  env_qsub_narrow_qua env_tsub_narrow_qua env_qsub_strengthen_typ
  env_tsub_strengthen_typ env_qsub_strengthen_sub : core.

Lemma wf_qua_weakening : forall G F E Q,
  wf_qua (G ++ E) Q -> wf_qua (G ++ F ++ E) Q.
Proof. eauto using wf_qua_mono. Qed.
Lemma wf_typ_weakening : forall G F E T,
  wf_typ (G ++ E) T -> wf_typ (G ++ F ++ E) T.
Proof. eauto using wf_typ_mono. Qed.
Lemma wf_qtyp_weakening : forall G F E T,
  wf_qtyp (G ++ E) T -> wf_qtyp (G ++ F ++ E) T.
Proof. eauto using wf_qtyp_mono. Qed.
Lemma wf_qua_weaken_head : forall F E Q, wf_qua E Q -> wf_qua (F ++ E) Q.
Proof. eauto using wf_qua_mono. Qed.
Lemma wf_typ_weaken_head : forall F E T, wf_typ E T -> wf_typ (F ++ E) T.
Proof. eauto using wf_typ_mono. Qed.
Lemma wf_qtyp_weaken_head : forall F E T, wf_qtyp E T -> wf_qtyp (F ++ E) T.
Proof. eauto using wf_qtyp_mono. Qed.

(* ********************************************************************** *)
(** * Well-formed implies locally closed; free variables *)

Lemma wf_qua_qual : forall E Q, wf_qua E Q -> qual Q.
Proof. induction 1; eauto using qual. Qed.

Lemma wf_typ_type_mut :
  (forall E T, wf_typ E T -> type T) /\ (forall E T, wf_qtyp E T -> qtype T).
Proof. apply wf_typ_qtyp_mutind; intros; eauto using type, qtype, wf_qua_qual. Qed.

Lemma wf_typ_type : forall E T, wf_typ E T -> type T.
Proof. intros; eapply wf_typ_type_mut; eauto. Qed.
Lemma wf_qtyp_qtype : forall E T, wf_qtyp E T -> qtype T.
Proof. intros; eapply wf_typ_type_mut; eauto. Qed.

#[export] Hint Resolve wf_qua_qual wf_typ_type wf_qtyp_qtype : core.

Lemma wf_qua_fv : forall E Q, wf_qua E Q -> forall X, X `notin` dom E -> X `notin` fv_qq Q.
Proof.
  induction 1; intros; simpl; auto.
  apply binds_In in H. destruct (X0 == X); subst; [contradiction | auto].
Qed.

Lemma wf_typ_fv_mut :
  (forall E T, wf_typ E T -> forall X, X `notin` dom E -> X `notin` fv_tt T) /\
  (forall E T, wf_qtyp E T -> forall X, X `notin` dom E -> X `notin` fv_tqt T).
Proof.
  apply wf_typ_qtyp_mutind; intros; simpl;
  eauto using wf_qua_fv;
  match goal with
  | Hb : binds ?Y _ _ , Hn : ?Z `notin` dom _ |- ?Z `notin` singleton ?Y =>
      apply binds_In in Hb; destruct (Z == Y); subst; [contradiction | auto]
  | Hn : ?Z `notin` dom _ |- _ =>
      let Y := fresh "Y" in pick fresh Y;
      match goal with
      | H : forall X, X `notin` ?L -> forall Z, Z `notin` dom _ -> _ |- _ =>
          specialize (H Y ltac:(auto) Z ltac:(simpl_env; auto));
          first [apply notin_fv_open_tqt in H | apply notin_fv_open_qqt in H]
      end; eauto using wf_qua_fv
  end.
Qed.

Lemma wf_typ_fv : forall E T X, wf_typ E T -> X `notin` dom E -> X `notin` fv_tt T.
Proof. intros; eapply wf_typ_fv_mut; eauto. Qed.
Lemma wf_qtyp_fv : forall E T X, wf_qtyp E T -> X `notin` dom E -> X `notin` fv_tqt T.
Proof. intros; eapply wf_typ_fv_mut; eauto. Qed.

(* ********************************************************************** *)
(** * Well-formed environments *)

Lemma wf_env_uniq : forall E, wf_env E -> uniq E.
Proof. induction 1; auto. Qed.

#[export] Hint Resolve wf_env_uniq : core.

Lemma wf_env_tail : forall F E, wf_env (F ++ E) -> wf_env E.
Proof.
  induction F as [|[Y b] F]; simpl; intros; auto.
  inversion H; subst; auto.
Qed.

Lemma binds_wf_mut : forall E, wf_env E ->
  (forall X U, binds X (bind_sub U) E -> wf_typ E U) /\
  (forall x T, binds x (bind_typ T) E -> wf_qtyp E T) /\
  (forall X R, binds X (bind_qua R) E -> wf_qua E R).
Proof.
  induction 1.
  - repeat split; intros ? ? Hb; inversion Hb.
  - destruct IHwf_env as [IH1 [IH2 IH3]];
    repeat split; intros ? ? Hb; analyze_binds Hb; try discriminate;
    repeat match goal with H : ?C _ = ?C _ |- _ => inversion H; subst; clear H end;
    eauto using wf_typ_weaken_head, wf_qtyp_weaken_head, wf_qua_weaken_head.
  - destruct IHwf_env as [IH1 [IH2 IH3]];
    repeat split; intros ? ? Hb; analyze_binds Hb; try discriminate;
    repeat match goal with H : ?C _ = ?C _ |- _ => inversion H; subst; clear H end;
    eauto using wf_typ_weaken_head, wf_qtyp_weaken_head, wf_qua_weaken_head.
  - destruct IHwf_env as [IH1 [IH2 IH3]];
    repeat split; intros ? ? Hb; analyze_binds Hb; try discriminate;
    repeat match goal with H : ?C _ = ?C _ |- _ => inversion H; subst; clear H end;
    eauto using wf_typ_weaken_head, wf_qtyp_weaken_head, wf_qua_weaken_head.
Qed.

Lemma binds_sub_wf : forall E X U, wf_env E -> binds X (bind_sub U) E -> wf_typ E U.
Proof. intros. eapply binds_wf_mut; eauto. Qed.
Lemma binds_typ_wf : forall E x T, wf_env E -> binds x (bind_typ T) E -> wf_qtyp E T.
Proof. intros. eapply binds_wf_mut; eauto. Qed.
Lemma binds_qua_wf : forall E X R, wf_env E -> binds X (bind_qua R) E -> wf_qua E R.
Proof. intros. eapply binds_wf_mut; eauto. Qed.

Lemma wf_env_narrow_sub : forall F X U V E,
  wf_env (F ++ X ~ bind_sub U ++ E) -> wf_typ E V -> wf_env (F ++ X ~ bind_sub V ++ E).
Proof.
  induction F as [|[Y b] F]; simpl; intros.
  - inversion H; subst. constructor; auto.
  - inversion H; subst; constructor; simpl_env in *; eauto using wf_typ_mono, wf_qtyp_mono, wf_qua_mono.
Qed.

Lemma wf_env_narrow_qua : forall F X U V E,
  wf_env (F ++ X ~ bind_qua U ++ E) -> wf_qua E V -> wf_env (F ++ X ~ bind_qua V ++ E).
Proof.
  induction F as [|[Y b] F]; simpl; intros.
  - inversion H; subst. constructor; auto.
  - inversion H; subst; constructor; simpl_env in *; eauto using wf_typ_mono, wf_qtyp_mono, wf_qua_mono.
Qed.

Lemma wf_env_strengthen_typ : forall F x U E,
  wf_env (F ++ x ~ bind_typ U ++ E) -> wf_env (F ++ E).
Proof.
  induction F as [|[Y b] F]; simpl; intros.
  - inversion H; subst; auto.
  - inversion H; subst; constructor; simpl_env in *; eauto using wf_typ_mono, wf_qtyp_mono, wf_qua_mono.
Qed.

Lemma map_subst_tb_id : forall E Z P,
  wf_env E -> Z `notin` dom E -> map (subst_tb Z P) E = E.
Proof.
  induction 1; intros; simpl_env in *; auto; rewrite IHwf_env; auto; simpl;
  f_equal; f_equal; f_equal;
  eauto using subst_tt_fresh, subst_tqt_fresh, wf_typ_fv, wf_qtyp_fv.
Qed.

Lemma map_subst_qb_id : forall E Z P,
  wf_env E -> Z `notin` dom E -> map (subst_qb Z P) E = E.
Proof.
  induction 1; intros; simpl_env in *; auto; rewrite IHwf_env; auto; simpl;
  f_equal; f_equal; f_equal;
  eauto using subst_qt_fresh, subst_qqt_fresh, subst_qq_fresh, wf_typ_fv,
    wf_qtyp_fv, wf_qua_fv.
Qed.


Ltac inv_eqs :=
  try discriminate;
  repeat match goal with H : ?C _ = ?C _ |- _ => inversion H; subst; clear H end.

(* ********************************************************************** *)
(** * Substitution in well-formedness *)

Lemma binds_map_subst_tb : forall X b F Z P,
  binds X b F -> binds X (subst_tb Z P b) (map (subst_tb Z P) F).
Proof. intros. apply binds_map. auto. Qed.

Lemma binds_map_subst_qb : forall X b F Z P,
  binds X b F -> binds X (subst_qb Z P b) (map (subst_qb Z P) F).
Proof. intros. apply binds_map. auto. Qed.

Lemma env_qsub_subst_tb : forall F Z Q E P,
  env_qsub (F ++ Z ~ bind_sub Q ++ E) (map (subst_tb Z P) F ++ E).
Proof.
  unfold env_qsub; intros; analyze_binds H; inv_eqs.
  - exists R. apply binds_app_2. apply (binds_map_subst_tb _ _ _ Z P) in BindsTac. auto.
  - eauto.
Qed.

Lemma env_tsub_subst_qb : forall F Z Q E R,
  env_tsub (F ++ Z ~ bind_qua Q ++ E) (map (subst_qb Z R) F ++ E).
Proof.
  unfold env_tsub; intros; analyze_binds H; inv_eqs.
  - eexists. apply binds_app_2. apply (binds_map_subst_qb _ _ _ Z R) in BindsTac. eauto.
  - eauto.
Qed.

Lemma wf_qua_subst_tb : forall F Z Q E P R,
  wf_qua (F ++ Z ~ bind_sub Q ++ E) R -> wf_qua (map (subst_tb Z P) F ++ E) R.
Proof. intros. eapply wf_qua_mono; eauto using env_qsub_subst_tb. Qed.

Lemma wf_typ_subst_tb_mut :
  (forall E' T, wf_typ E' T -> forall F Z Q E P,
    E' = F ++ Z ~ bind_sub Q ++ E -> wf_typ E P ->
    wf_typ (map (subst_tb Z P) F ++ E) (subst_tt Z P T)) /\
  (forall E' T, wf_qtyp E' T -> forall F Z Q E P,
    E' = F ++ Z ~ bind_sub Q ++ E -> wf_typ E P ->
    wf_qtyp (map (subst_tb Z P) F ++ E) (subst_tqt Z P T)).
Proof.
  apply wf_typ_qtyp_mutind; intros; subst; simpl;
    eauto using wf_typ, wf_qtyp, wf_qua_subst_tb.
  - destruct (X == Z); subst.
    + apply wf_typ_weaken_head; auto.
    + analyze_binds b; inv_eqs.
      * apply (binds_map_subst_tb _ _ _ Z P) in BindsTac. eauto using wf_typ.
      * eauto using wf_typ.
  - apply wf_typ_all with (L := L `union` singleton Z); eauto.
    intros Y HY.
    rewrite subst_tqt_open_tqt_var; eauto.
    eapply (H0 Y ltac:(auto) (Y ~ bind_sub T1 ++ F)); simpl_env; eauto.
  - apply wf_typ_qall with (L := L `union` singleton Z); eauto using wf_qua_subst_tb.
    intros Y HY.
    rewrite subst_tqt_open_qqt_var; eauto.
    eapply (H Y ltac:(auto) (Y ~ bind_qua T1 ++ F)); simpl_env; eauto.
Qed.

Lemma wf_typ_subst_tb : forall F Z Q E P T,
  wf_typ (F ++ Z ~ bind_sub Q ++ E) T -> wf_typ E P ->
  wf_typ (map (subst_tb Z P) F ++ E) (subst_tt Z P T).
Proof. intros; eapply wf_typ_subst_tb_mut; eauto. Qed.

Lemma wf_qtyp_subst_tb : forall F Z Q E P T,
  wf_qtyp (F ++ Z ~ bind_sub Q ++ E) T -> wf_typ E P ->
  wf_qtyp (map (subst_tb Z P) F ++ E) (subst_tqt Z P T).
Proof. intros; eapply wf_typ_subst_tb_mut; eauto. Qed.

Lemma wf_qua_subst_qb : forall F Z Q E R A,
  wf_qua (F ++ Z ~ bind_qua Q ++ E) A -> wf_qua E R ->
  wf_qua (map (subst_qb Z R) F ++ E) (subst_qq Z R A).
Proof.
  intros F Z Q E R A H; remember (F ++ Z ~ bind_qua Q ++ E) as E' eqn:HE.
  revert F HE; induction H; intros; subst; simpl; eauto using wf_qua.
  destruct (X == Z); subst.
  - apply wf_qua_weaken_head; auto.
  - analyze_binds H; inv_eqs.
    + apply (binds_map_subst_qb _ _ _ Z R) in BindsTac. eauto using wf_qua.
    + eauto using wf_qua.
Qed.

Lemma wf_typ_subst_qb_mut :
  (forall E' T, wf_typ E' T -> forall F Z Q E R,
    E' = F ++ Z ~ bind_qua Q ++ E -> wf_qua E R ->
    wf_typ (map (subst_qb Z R) F ++ E) (subst_qt Z R T)) /\
  (forall E' T, wf_qtyp E' T -> forall F Z Q E R,
    E' = F ++ Z ~ bind_qua Q ++ E -> wf_qua E R ->
    wf_qtyp (map (subst_qb Z R) F ++ E) (subst_qqt Z R T)).
Proof.
  apply wf_typ_qtyp_mutind; intros; subst; simpl;
    eauto using wf_typ, wf_qtyp, wf_qua_subst_qb.
  - analyze_binds b; inv_eqs.
    + apply (binds_map_subst_qb _ _ _ Z R) in BindsTac. eauto using wf_typ.
    + eauto using wf_typ.
  - apply wf_typ_all with (L := L `union` singleton Z); eauto.
    intros Y HY.
    rewrite subst_qqt_open_tqt_var; eauto.
    eapply (H0 Y ltac:(auto) (Y ~ bind_sub T1 ++ F)); simpl_env; eauto.
  - apply wf_typ_qall with (L := L `union` singleton Z); eauto using wf_qua_subst_qb.
    intros Y HY.
    rewrite subst_qqt_open_qqt_var; eauto.
    eapply (H Y ltac:(auto) (Y ~ bind_qua T1 ++ F)); simpl_env; eauto.
Qed.

Lemma wf_typ_subst_qb : forall F Z Q E R T,
  wf_typ (F ++ Z ~ bind_qua Q ++ E) T -> wf_qua E R ->
  wf_typ (map (subst_qb Z R) F ++ E) (subst_qt Z R T).
Proof. intros; eapply wf_typ_subst_qb_mut; eauto. Qed.

Lemma wf_qtyp_subst_qb : forall F Z Q E R T,
  wf_qtyp (F ++ Z ~ bind_qua Q ++ E) T -> wf_qua E R ->
  wf_qtyp (map (subst_qb Z R) F ++ E) (subst_qqt Z R T).
Proof. intros; eapply wf_typ_subst_qb_mut; eauto. Qed.

Lemma wf_env_subst_tb : forall F Z Q E P,
  wf_env (F ++ Z ~ bind_sub Q ++ E) -> wf_typ E P ->
  wf_env (map (subst_tb Z P) F ++ E).
Proof.
  induction F as [|[Y b] F]; simpl; intros.
  - inversion H; subst; auto.
  - inversion H; subst; simpl; constructor; simpl_env in *;
      eauto using wf_typ_subst_tb, wf_qtyp_subst_tb, wf_qua_subst_tb.
Qed.

Lemma wf_env_subst_qb : forall F Z Q E R,
  wf_env (F ++ Z ~ bind_qua Q ++ E) -> wf_qua E R ->
  wf_env (map (subst_qb Z R) F ++ E).
Proof.
  induction F as [|[Y b] F]; simpl; intros.
  - inversion H; subst; auto.
  - inversion H; subst; simpl; constructor; simpl_env in *;
      eauto using wf_typ_subst_qb, wf_qtyp_subst_qb, wf_qua_subst_qb.
Qed.

Lemma wf_env_mid : forall F E X b, wf_env (F ++ X ~ b ++ E) -> wf_env E /\ X `notin` dom E.
Proof.
  intros. split.
  - apply (wf_env_tail (F ++ X ~ b)). simpl_env; auto.
  - eapply fresh_mid_tail; eauto.
Qed.

Lemma binds_subst_tb : forall F Z bZ E X b P,
  wf_env (F ++ Z ~ bZ ++ E) -> binds X b (F ++ Z ~ bZ ++ E) -> X <> Z ->
  binds X (subst_tb Z P b) (map (subst_tb Z P) F ++ E).
Proof.
  intros. destruct (wf_env_mid _ _ _ _ H).
  analyze_binds H0.
  all: try congruence.
  all: match goal with
       | Hb : binds _ _ ?G |- binds _ _ (map _ ?G ++ _) => apply binds_app_l; apply binds_map_subst_tb; auto
       | Hb : binds _ _ ?G |- binds _ _ (_ ++ ?G) =>
           apply binds_app_r; rewrite <- (map_subst_tb_id G Z P); auto;
           apply binds_map_subst_tb; auto
       end.
Qed.

Lemma binds_subst_qb : forall F Z bZ E X b R,
  wf_env (F ++ Z ~ bZ ++ E) -> binds X b (F ++ Z ~ bZ ++ E) -> X <> Z ->
  binds X (subst_qb Z R b) (map (subst_qb Z R) F ++ E).
Proof.
  intros. destruct (wf_env_mid _ _ _ _ H).
  analyze_binds H0.
  all: try congruence.
  all: match goal with
       | Hb : binds _ _ ?G |- binds _ _ (map _ ?G ++ _) => apply binds_app_l; apply binds_map_subst_qb; auto
       | Hb : binds _ _ ?G |- binds _ _ (_ ++ ?G) =>
           apply binds_app_r; rewrite <- (map_subst_qb_id G Z R); auto;
           apply binds_map_subst_qb; auto
       end.
Qed.


(* ********************************************************************** *)
(** * Subqualifying *)

Lemma subqual_regular : forall E Q R,
  subqual E Q R -> wf_env E /\ wf_qua E Q /\ wf_qua E R.
Proof. induction 1; intuition eauto using wf_qua. Qed.

Lemma ord_refl : forall b : B, b ≤ b.
Proof. intros. apply reflexive. Qed.

Lemma ord_trans : forall a b c : B, a ≤ b -> b ≤ c -> a ≤ c.
Proof. intros. eapply transitive; eauto. Qed.

Lemma subqual_refl : forall E Q, wf_env E -> wf_qua E Q -> subqual E Q Q.
Proof.
  intros E Q Henv H; induction H.
  - apply subqual_lift_elem; auto using ord_refl.
  - apply subqual_refl_qvar; eauto using wf_qua.
  - apply subqual_meet_intro; [apply subqual_meet_eliml | apply subqual_meet_elimr]; auto.
  - apply subqual_join_elim; [apply subqual_join_inl | apply subqual_join_inr]; auto.
  - apply subqual_refl_negate; auto.
Qed.

Definition env_qeq (E E' : env) : Prop :=
  forall X R, binds X (bind_qua R) E -> binds X (bind_qua R) E'.

Lemma env_qeq_qsub : forall E E', env_qeq E E' -> env_qsub E E'.
Proof. unfold env_qeq, env_qsub; eauto. Qed.

#[export] Hint Resolve env_qeq_qsub : core.

Lemma subqual_mono : forall E Q R, subqual E Q R ->
  forall E', wf_env E' -> env_qeq E E' -> subqual E' Q R.
Proof.
  induction 1; intros; try (apply subqual_dist);
    eauto 6 using subqual, wf_qua_mono, env_qeq_qsub.
Qed.

Lemma env_qeq_weaken : forall G F E, env_qeq (G ++ E) (G ++ F ++ E).
Proof. unfold env_qeq; intros; eauto using binds_weaken. Qed.
Lemma env_qeq_weaken_head : forall F E, env_qeq E (F ++ E).
Proof. unfold env_qeq; intros; eauto. Qed.
Lemma env_qeq_strengthen_typ : forall G x U E,
  env_qeq (G ++ x ~ bind_typ U ++ E) (G ++ E).
Proof. unfold env_qeq; intros; analyze_binds H; eauto. Qed.
Lemma env_qeq_narrow_sub : forall G X U V E,
  env_qeq (G ++ X ~ bind_sub U ++ E) (G ++ X ~ bind_sub V ++ E).
Proof. unfold env_qeq; intros; analyze_binds H; eauto. Qed.
Lemma env_qeq_subst_tb : forall F Z Q E P,
  env_qeq (F ++ Z ~ bind_sub Q ++ E) (map (subst_tb Z P) F ++ E).
Proof.
  unfold env_qeq; intros; analyze_binds H; try discriminate;
  try (apply binds_app_l; apply (binds_map_subst_tb _ _ _ Z P) in BindsTac; assumption); auto.
Qed.

#[export] Hint Resolve env_qeq_weaken env_qeq_weaken_head env_qeq_strengthen_typ
  env_qeq_narrow_sub env_qeq_subst_tb : core.

Lemma subqual_weakening : forall G F E Q R,
  subqual (G ++ E) Q R -> wf_env (G ++ F ++ E) -> subqual (G ++ F ++ E) Q R.
Proof. eauto using subqual_mono. Qed.

Lemma subqual_weaken_head : forall F E Q R,
  subqual E Q R -> wf_env (F ++ E) -> subqual (F ++ E) Q R.
Proof. eauto using subqual_mono. Qed.

Lemma subqual_narrow_qua_aux : forall E' A B, subqual E' A B ->
  forall F X Q E P, E' = F ++ X ~ bind_qua Q ++ E -> subqual E P Q ->
  wf_env (F ++ X ~ bind_qua P ++ E) ->
  subqual (F ++ X ~ bind_qua P ++ E) A B.
Proof.
  induction 1; intros; subst; try (apply subqual_dist);
    eauto 6 using subqual, wf_qua_mono.
  (* trans_qvar *)
  match goal with
  | Hb : binds ?Y (bind_qua ?R0) (?F ++ ?X ~ bind_qua ?Q ++ ?E),
    HPQ : subqual ?E ?P ?Q,
    Hw : wf_env (?F ++ ?X ~ bind_qua ?P ++ ?E),
    HRQ : subqual _ ?R0 _ |- _ =>
      rename Hb into Hbinds; rename HPQ into HPQ'; rename Hw into Hwf;
      rename HRQ into HR
  end.
  destruct (X == X0); subst.
  - assert (Huniq : uniq (F ++ X0 ~ bind_qua Q0 ++ E0)).
    { apply subqual_regular in HR. intuition auto. }
    pose proof (binds_mid_eq _ _ _ _ _ _ Hbinds Huniq) as Heq. inversion Heq; subst.
    apply subqual_trans_qvar with (R := P); auto.
    apply subqual_trans with (R := Q0); eauto.
    apply subqual_weaken_head with (F := F ++ X0 ~ bind_qua P) in HPQ'; simpl_env in *; auto.
  - apply subqual_trans_qvar with (R := R); eauto; analyze_binds Hbinds; auto.

Qed.

Lemma subqual_narrow_qua : forall F X Q E P A B,
  subqual (F ++ X ~ bind_qua Q ++ E) A B -> subqual E P Q ->
  subqual (F ++ X ~ bind_qua P ++ E) A B.
Proof.
  intros. eapply subqual_narrow_qua_aux; eauto.
  apply subqual_regular in H. apply subqual_regular in H0.
  eapply wf_env_narrow_qua; intuition eauto.
Qed.

Lemma subqual_narrow_sub : forall F X U V E A B,
  subqual (F ++ X ~ bind_sub U ++ E) A B -> wf_typ E V ->
  subqual (F ++ X ~ bind_sub V ++ E) A B.
Proof.
  intros. eapply subqual_mono; eauto.
  apply subqual_regular in H. eapply wf_env_narrow_sub; intuition eauto.
Qed.

Lemma subqual_strengthen_typ : forall F x U E A B,
  subqual (F ++ x ~ bind_typ U ++ E) A B ->
  subqual (F ++ E) A B.
Proof.
  intros. eapply subqual_mono; eauto.
  apply subqual_regular in H. eapply wf_env_strengthen_typ; intuition eauto.
Qed.

Lemma subqual_subst_tb : forall F Z Q E P A B,
  subqual (F ++ Z ~ bind_sub Q ++ E) A B -> wf_typ E P ->
  subqual (map (subst_tb Z P) F ++ E) A B.
Proof.
  intros. eapply subqual_mono; eauto.
  apply subqual_regular in H. eapply wf_env_subst_tb; intuition eauto.
Qed.

Lemma concretize_subst_qq : forall Q Z R b,
  concretize Q = Some b -> subst_qq Z R Q = Q.
Proof.
  induction Q; simpl; intros; try discriminate; auto;
  repeat match goal with
         | H : context [match concretize ?Q with _ => _ end] |- _ =>
             destruct (concretize Q) eqn:?; try discriminate
         end;
  f_equal; eauto.
Qed.

Lemma subqual_subst_qb_aux : forall E' A B, subqual E' A B ->
  forall F Z Q E R, E' = F ++ Z ~ bind_qua Q ++ E -> subqual E R Q ->
  wf_qua E R -> wf_qua E Q -> wf_env E' -> wf_env (map (subst_qb Z R) F ++ E) ->
  subqual (map (subst_qb Z R) F ++ E) (subst_qq Z R A) (subst_qq Z R B).
Proof.
  induction 1; intros F Z Q0 E0 R0 Heq HRQ HwfR HwfQ Hwf' Hwf; subst; simpl;
  try solve [ econstructor; eauto using wf_qua_subst_qb ];
  try solve [ apply subqual_lift_elem; auto ];
  try solve [ apply subqual_dist; eauto using wf_qua_subst_qb ].
  - (* eval_elim *)
    match goal with H : concretize ?Q' = Some ?b |- _ =>
      apply subqual_eval_elim with (Q' := subst_qq Z R0 Q') (b := b); eauto;
      rewrite concretize_subst_qq with (b := b); auto
    end.
  - (* eval_intro *)
    match goal with H : concretize ?Q' = Some ?b |- _ =>
      apply subqual_eval_intro with (Q' := subst_qq Z R0 Q') (b := b); eauto;
      rewrite concretize_subst_qq with (b := b); auto
    end.
  - (* refl_qvar *)
    apply subqual_refl; auto.
    change (wf_qua (map (subst_qb Z R0) F ++ E0) (subst_qq Z R0 (qua_fvar X))).
    eapply wf_qua_subst_qb; eauto.
  - (* trans_qvar *)
    destruct (X == Z); subst.
    + assert (Huniq : uniq (F ++ Z ~ bind_qua Q0 ++ E0)) by auto.
      pose proof (binds_mid_eq _ _ _ _ _ _ H Huniq) as Heq. inversion Heq; subst.
      apply subqual_trans with (R := Q0).
      * apply subqual_weaken_head; auto.
      * replace Q0 with (subst_qq Z R0 Q0) at 1; eauto.
        apply subst_qq_fresh. eapply wf_qua_fv; eauto.
        eapply fresh_mid_tail; eauto.
    + apply subqual_trans_qvar with (R := subst_qq Z R0 R); eauto.
      apply (binds_subst_qb _ _ _ _ _ _ R0) in H; auto.
Qed.

Lemma subqual_subst_qb : forall F Z Q E R A B,
  subqual (F ++ Z ~ bind_qua Q ++ E) A B -> subqual E R Q ->
  subqual (map (subst_qb Z R) F ++ E) (subst_qq Z R A) (subst_qq Z R B).
Proof.
  intros. pose proof (subqual_regular _ _ _ H). pose proof (subqual_regular _ _ _ H0).
  eapply subqual_subst_qb_aux; intuition eauto.
  eapply wf_env_subst_qb; eauto.
Qed.

(* ********************************************************************** *)
(** * Concrete qualifiers *)

Lemma subqual_concrete_le : forall E Q q,
  wf_env E -> wf_qua E Q -> concretize Q = Some q -> subqual E Q (qua_base q).
Proof.
  intros. apply subqual_eval_elim with (Q' := Q) (b := q); auto using subqual_refl.
  apply subqual_lift_elem; auto using ord_refl.
Qed.

Lemma subqual_concrete_ge : forall E Q q,
  wf_env E -> wf_qua E Q -> concretize Q = Some q -> subqual E (qua_base q) Q.
Proof.
  intros. apply subqual_eval_intro with (Q' := Q) (b := q); auto using subqual_refl.
  apply subqual_lift_elem; auto using ord_refl.
Qed.

Lemma subqual_concrete : forall E Q P q p,
  wf_env E -> wf_qua E Q -> wf_qua E P ->
  concretize Q = Some q -> concretize P = Some p -> q ≤ p ->
  subqual E Q P.
Proof.
  intros. apply subqual_trans with (R := qua_base q); auto using subqual_concrete_le.
  apply subqual_trans with (R := qua_base p); auto using subqual_concrete_ge.
  apply subqual_lift_elem; auto.
Qed.

Lemma wf_qua_empty_concrete : forall Q, wf_qua empty Q -> exists q, concretize Q = Some q.
Proof.
  intros Q H. remember empty as E. revert HeqE.
  induction H; intro HE; subst; simpl.
  - eauto.
  - apply binds_nil_iff in H; contradiction.
  - destruct (IHwf_qua1 eq_refl) as [q1 ->]; destruct (IHwf_qua2 eq_refl) as [q2 ->]; eauto.
  - destruct (IHwf_qua1 eq_refl) as [q1 ->]; destruct (IHwf_qua2 eq_refl) as [q2 ->]; eauto.
  - destruct (IHwf_qua eq_refl) as [q1 ->]; eauto.
Qed.

Lemma ord_top : forall q : B, q ≤ top.
Proof. intros. apply join_consistent; auto. rewrite join_top. auto. Qed.

Lemma ord_bot : forall q : B, bot ≤ q.
Proof. intros. apply join_consistent; auto. rewrite join_commutative, join_bot. auto. Qed.

Ltac conc_clean :=
  repeat match goal with
         | IH : empty = empty -> _ |- _ => specialize (IH eq_refl)
         | H : exists _, _ |- _ => destruct H
         | H : _ /\ _ |- _ => destruct H
         | H : wf_qua empty ?Q |- _ =>
             let q := fresh "q" in
             destruct (wf_qua_empty_concrete Q H) as [q ?]; clear H
         | H : concretize (qua_base _) = _ |- _ => simpl in H
         | H : Some _ = Some _ |- _ => inversion H; subst; clear H
         | H1 : ?c = Some _, H2 : ?c = Some _ |- _ => rewrite H1 in H2
         end.

Ltac conc_goal :=
  repeat match goal with
         | H : concretize ?Q = Some _ |- context [concretize ?Q] => rewrite H
         end; simpl.

Lemma subqual_sound : forall E A B, subqual E A B -> E = empty ->
  exists a b, concretize A = Some a /\ concretize B = Some b /\ a ≤ b.
Proof.
  induction 1; intros; subst; simpl;
  try solve [match goal with
             | H : binds _ _ empty |- _ => apply binds_nil_iff in H; contradiction
             | H : wf_qua empty (qua_fvar _) |- _ =>
                 inversion H; subst;
                 match goal with
                 | H' : binds _ _ empty |- _ => apply binds_nil_iff in H'; contradiction
                 end
             end];
  conc_clean; conc_goal;
  eexists _, _; (split; [reflexivity | split; [reflexivity | ]]);
  first [ solve [eauto using ord_refl, ord_trans, ord_top, ord_bot]
        | solve [apply join_prime; auto]
        | solve [apply join_is_lub; auto]
        | solve [apply meet_prime; auto]
        | solve [apply meet_is_glb; auto]
        | solve [rewrite distrib; auto using ord_refl]
        | solve [rewrite negate_bot; auto using ord_refl]
        | solve [rewrite negate_top; auto using ord_refl] ].
Qed.


(* ********************************************************************** *)
(** * Subtyping: regularity, reflexivity, monotonicity *)

Lemma sub_regular_mut :
  (forall E S T, sub E S T -> wf_env E /\ wf_typ E S /\ wf_typ E T) /\
  (forall E S T, subqtype E S T -> wf_env E /\ wf_qtyp E S /\ wf_qtyp E T).
Proof.
  apply sub_qtyp_mutind; intros;
    repeat match goal with
           | H : subqual _ _ _ |- _ => apply subqual_regular in H
           end;
    intuition eauto using wf_typ, wf_qtyp.
  all: match goal with
       | |- wf_typ _ (typ_all _ _) =>
           apply wf_typ_all with (L := L); auto; intros X HX;
           match goal with IH : forall X, _ -> _ /\ _ /\ _ |- _ =>
             destruct (IH X HX) as [? [? ?]] end;
           eapply wf_qtyp_mono;
             [eassumption | apply (env_qsub_narrow_sub nil) | apply (env_tsub_narrow_sub nil)]
       | |- wf_typ _ (typ_qall _ _) =>
           apply wf_typ_qall with (L := L); auto; intros X HX;
           match goal with IH : forall X, _ -> _ /\ _ /\ _ |- _ =>
             destruct (IH X HX) as [? [? ?]] end;
           eapply wf_qtyp_mono;
             [eassumption | apply (env_qsub_narrow_qua nil) | apply (env_tsub_narrow_qua nil)]
       end.
Qed.

Lemma sub_regular : forall E S T, sub E S T -> wf_env E /\ wf_typ E S /\ wf_typ E T.
Proof. intros; eapply sub_regular_mut; eauto. Qed.
Lemma subqtype_regular : forall E S T,
  subqtype E S T -> wf_env E /\ wf_qtyp E S /\ wf_qtyp E T.
Proof. intros; eapply sub_regular_mut; eauto. Qed.

Lemma sub_refl_mut :
  (forall E T, wf_typ E T -> wf_env E -> sub E T T) /\
  (forall E T, wf_qtyp E T -> wf_env E -> subqtype E T T).
Proof.
  apply wf_typ_qtyp_mutind; intros; eauto using sub, subqtype, subqual_refl, wf_typ.
  - apply sub_all with (L := L `union` dom E); auto.
    intros X HX. apply H0; auto using wf_env.
  - apply sub_qall with (L := L `union` dom E); auto using subqual_refl.
    intros X HX. apply H; auto using wf_env.
Qed.

Lemma sub_refl : forall E T, wf_env E -> wf_typ E T -> sub E T T.
Proof. intros; eapply sub_refl_mut; eauto. Qed.
Lemma subqtype_refl : forall E T, wf_env E -> wf_qtyp E T -> subqtype E T T.
Proof. intros; eapply sub_refl_mut; eauto. Qed.

Definition env_teq (E E' : env) : Prop :=
  forall X U, binds X (bind_sub U) E -> binds X (bind_sub U) E'.

Lemma env_teq_tsub : forall E E', env_teq E E' -> env_tsub E E'.
Proof. unfold env_teq, env_tsub; eauto. Qed.

Lemma env_qeq_cons : forall E E' X b, env_qeq E E' -> env_qeq (X ~ b ++ E) (X ~ b ++ E').
Proof. unfold env_qeq; intros; analyze_binds H0; eauto. Qed.
Lemma env_teq_cons : forall E E' X b, env_teq E E' -> env_teq (X ~ b ++ E) (X ~ b ++ E').
Proof. unfold env_teq; intros; analyze_binds H0; eauto. Qed.

Lemma env_teq_weaken : forall G F E, env_teq (G ++ E) (G ++ F ++ E).
Proof. unfold env_teq; intros; eauto using binds_weaken. Qed.
Lemma env_teq_weaken_head : forall F E, env_teq E (F ++ E).
Proof. unfold env_teq; intros; eauto. Qed.
Lemma env_teq_strengthen_typ : forall G x U E,
  env_teq (G ++ x ~ bind_typ U ++ E) (G ++ E).
Proof. unfold env_teq; intros; analyze_binds H; eauto. Qed.

#[export] Hint Resolve env_teq_tsub env_qeq_cons env_teq_cons env_teq_weaken
  env_teq_weaken_head env_teq_strengthen_typ : core.

Lemma sub_mono_mut :
  (forall E S T, sub E S T -> forall E', wf_env E' -> env_qeq E E' -> env_teq E E' ->
     sub E' S T) /\
  (forall E S T, subqtype E S T -> forall E', wf_env E' -> env_qeq E E' -> env_teq E E' ->
     subqtype E' S T).
Proof.
  apply sub_qtyp_mutind; intros;
    eauto using sub, subqtype, wf_typ_mono, subqual_mono.
  - apply sub_all with (L := L `union` dom E'); eauto.
    intros X HX. apply H0; auto.
    apply wf_env_sub; auto.
    apply sub_regular in s. eapply wf_typ_mono; intuition eauto.
  - apply sub_qall with (L := L `union` dom E'); eauto using subqual_mono.
    intros X HX. apply H; auto.
    apply wf_env_qua; auto.
    apply subqual_regular in s. eapply wf_qua_mono; intuition eauto.
Qed.

Lemma sub_weakening : forall G F E S T,
  sub (G ++ E) S T -> wf_env (G ++ F ++ E) -> sub (G ++ F ++ E) S T.
Proof. intros; eapply sub_mono_mut; eauto. Qed.
Lemma subqtype_weakening : forall G F E S T,
  subqtype (G ++ E) S T -> wf_env (G ++ F ++ E) -> subqtype (G ++ F ++ E) S T.
Proof. intros; eapply sub_mono_mut; eauto. Qed.
Lemma sub_weaken_head : forall F E S T,
  sub E S T -> wf_env (F ++ E) -> sub (F ++ E) S T.
Proof. intros; eapply sub_mono_mut; eauto. Qed.
Lemma subqtype_weaken_head : forall F E S T,
  subqtype E S T -> wf_env (F ++ E) -> subqtype (F ++ E) S T.
Proof. intros; eapply sub_mono_mut; eauto. Qed.
Lemma sub_strengthen_typ : forall F x U E S T,
  sub (F ++ x ~ bind_typ U ++ E) S T -> sub (F ++ E) S T.
Proof.
  intros; eapply sub_mono_mut; eauto.
  apply sub_regular in H. eapply wf_env_strengthen_typ; intuition eauto.
Qed.
Lemma subqtype_strengthen_typ : forall F x U E S T,
  subqtype (F ++ x ~ bind_typ U ++ E) S T -> subqtype (F ++ E) S T.
Proof.
  intros; eapply sub_mono_mut; eauto.
  apply subqtype_regular in H. eapply wf_env_strengthen_typ; intuition eauto.
Qed.

(* ********************************************************************** *)
(** * Narrowing of qualifier bounds *)

Lemma sub_narrow_qua_mut :
  (forall E' S T, sub E' S T -> forall F X Q E P,
    E' = F ++ X ~ bind_qua Q ++ E -> subqual E P Q ->
    wf_env (F ++ X ~ bind_qua P ++ E) ->
    sub (F ++ X ~ bind_qua P ++ E) S T) /\
  (forall E' S T, subqtype E' S T -> forall F X Q E P,
    E' = F ++ X ~ bind_qua Q ++ E -> subqual E P Q ->
    wf_env (F ++ X ~ bind_qua P ++ E) ->
    subqtype (F ++ X ~ bind_qua P ++ E) S T).
Proof.
  apply sub_qtyp_mutind; intros; subst;
    eauto using sub, subqtype, wf_typ_mono, subqual_narrow_qua.
  - (* trans_tvar *)
    apply sub_trans_tvar with (U := U); eauto.
    analyze_binds b; eauto.
  - (* all *)
    apply sub_all with (L := L `union` dom (F ++ X ~ bind_qua P ++ E0)); eauto.
    intros Y HY.
    eapply (H0 Y ltac:(auto) (Y ~ bind_sub T1 ++ F)); simpl_env; eauto.
    apply wf_env_sub; auto.
    apply sub_regular in s. eapply wf_typ_mono; intuition eauto.
  - (* qall *)
    apply sub_qall with (L := L `union` dom (F ++ X ~ bind_qua P ++ E0));
      eauto using subqual_narrow_qua.
    intros Y HY.
    eapply (H Y ltac:(auto) (Y ~ bind_qua T1 ++ F)); simpl_env; eauto.
    apply wf_env_qua; auto.
    apply subqual_regular in s. eapply wf_qua_mono; intuition eauto.
Qed.

Lemma subqtype_narrow_qua : forall F X Q E P S T,
  subqtype (F ++ X ~ bind_qua Q ++ E) S T -> subqual E P Q ->
  subqtype (F ++ X ~ bind_qua P ++ E) S T.
Proof.
  intros. eapply sub_narrow_qua_mut; eauto.
  apply subqtype_regular in H. apply subqual_regular in H0.
  eapply wf_env_narrow_qua; intuition eauto.
Qed.

(* ********************************************************************** *)
(** * Narrowing of type bounds and transitivity *)

Definition transitivity_on Q := forall E S T, sub E S Q -> sub E Q T -> sub E S T.
Definition transitivity_on_q Q :=
  forall E S T, subqtype E S Q -> subqtype E Q T -> subqtype E S T.

Lemma sub_narrowing_aux_mut :
  (forall E' S T, sub E' S T -> forall F Z Q E P,
    E' = F ++ Z ~ bind_sub Q ++ E -> transitivity_on Q -> sub E P Q ->
    wf_env (F ++ Z ~ bind_sub P ++ E) ->
    sub (F ++ Z ~ bind_sub P ++ E) S T) /\
  (forall E' S T, subqtype E' S T -> forall F Z Q E P,
    E' = F ++ Z ~ bind_sub Q ++ E -> transitivity_on Q -> sub E P Q ->
    wf_env (F ++ Z ~ bind_sub P ++ E) ->
    subqtype (F ++ Z ~ bind_sub P ++ E) S T).
Proof.
  apply sub_qtyp_mutind; intros; subst;
    eauto using sub, subqtype, wf_typ_mono, subqual_narrow_sub, subqual_mono.
  - (* trans_tvar *)
    destruct (X == Z); subst.
    + assert (Huniq : uniq (F ++ Z ~ bind_sub Q ++ E0)).
      { apply sub_regular in s. intuition auto. }
      pose proof (binds_mid_eq _ _ _ _ _ _ b Huniq) as Heq. inversion Heq; subst.
      apply sub_trans_tvar with (U := P); auto.
      apply H1; eauto.
      apply sub_weaken_head with (F := F ++ Z ~ bind_sub P) in H2; simpl_env in *; auto.
    + apply sub_trans_tvar with (U := U); eauto; analyze_binds b; eauto.
  - (* all *)
    apply sub_all with (L := L `union` dom (F ++ Z ~ bind_sub P ++ E0)); eauto.
    intros Y HY.
    eapply (H0 Y ltac:(auto) (Y ~ bind_sub T1 ++ F)); simpl_env; eauto.
    apply wf_env_sub; auto.
    apply sub_regular in s. eapply wf_typ_mono; intuition eauto.
  - (* qall *)
    apply sub_qall with (L := L `union` dom (F ++ Z ~ bind_sub P ++ E0)).
    + eapply subqual_narrow_sub; eauto.
      match goal with Hs : sub _ P _ |- _ => apply sub_regular in Hs; intuition auto end.
    + intros Y HY.
      eapply (H Y ltac:(auto) (Y ~ bind_qua T1 ++ F)); simpl_env; eauto.
      apply wf_env_qua; auto.
      apply subqual_regular in s. eapply wf_qua_mono; intuition eauto.
Qed.

Lemma sub_top_of_regular : forall E S T, sub E S T -> sub E S typ_top.
Proof. intros. apply sub_regular in H. apply sub_top; intuition. Qed.

Lemma sub_transitivity_mut :
  (forall Q, type Q -> transitivity_on Q) /\ (forall Q, qtype Q -> transitivity_on_q Q).
Proof.
  apply type_qtype_mutind; unfold transitivity_on, transitivity_on_q.
  - (* top *)
    intros E S T SsubQ QsubT. inversion QsubT; subst; auto.
  - (* int *)
    intros E S T SsubQ QsubT. inversion QsubT; subst; eauto using sub_top_of_regular.
  - (* var *)
    intros X E S T SsubQ QsubT.
    remember (typ_fvar X) as Q eqn:EQ. revert T QsubT.
    induction SsubQ; intros; try discriminate; eauto using sub.
  - (* arrow *)
    intros T1 T2 _ IH1 _ IH2 E S T SsubQ QsubT.
    inversion QsubT; subst; eauto using sub_top_of_regular.
    remember (typ_arrow T1 T2) as Q eqn:EQ. clear QsubT.
    induction SsubQ; try discriminate; eauto using sub.
    inversion EQ; subst. apply sub_arrow; eauto.
  - (* all *)
    intros L T1 T2 _ IH1 _ IH2 E S T SsubQ QsubT.
    inversion QsubT; subst; eauto using sub_top_of_regular.
    remember (typ_all T1 T2) as Q eqn:EQ. clear QsubT.
    induction SsubQ; try discriminate; eauto using sub.
    inversion EQ; subst.
    rename L0 into L1, L1 into L2.
    apply sub_all with (L := L `union` L1 `union` L2 `union` dom E); eauto.
    intros X HX.
    apply (IH2 X ltac:(auto)).
    + eapply (proj2 sub_narrowing_aux_mut) with (F := nil) (Q := T1); simpl_env; eauto.
      apply wf_env_sub; auto; apply sub_regular in H2; intuition.
    + auto.
  - (* qall *)
    intros L Q0 T0 _ _ IH E S T SsubQ QsubT.
    inversion QsubT; subst; eauto using sub_top_of_regular.
    remember (typ_qall Q0 T0) as Q eqn:EQ. clear QsubT.
    induction SsubQ; try discriminate; eauto using sub.
    inversion EQ; subst.
    pick fresh X and apply sub_qall; [eapply subqual_trans; eauto|].
    apply (IH X ltac:(auto)).
    + eapply subqtype_narrow_qua with (F := nil); simpl_env; eauto.
    + auto.
  - (* sum *)
    intros T1 T2 _ IH1 _ IH2 E S T SsubQ QsubT.
    inversion QsubT; subst; eauto using sub_top_of_regular.
    remember (typ_sum T1 T2) as Q eqn:EQ. clear QsubT.
    induction SsubQ; try discriminate; eauto using sub.
    inversion EQ; subst. apply sub_sum; eauto.
  - (* pair *)
    intros T1 T2 _ IH1 _ IH2 E S T SsubQ QsubT.
    inversion QsubT; subst; eauto using sub_top_of_regular.
    remember (typ_pair T1 T2) as Q eqn:EQ. clear QsubT.
    induction SsubQ; try discriminate; eauto using sub.
    inversion EQ; subst. apply sub_pair; eauto.
  - (* qtyp *)
    intros Q T _ _ IH E S U SsubQ QsubT.
    inversion SsubQ; inversion QsubT; subst.
    apply sub_qtyp_qtyp; eauto using subqual_trans.
Qed.

Lemma sub_trans : forall E S Q T, sub E S Q -> sub E Q T -> sub E S T.
Proof.
  intros. eapply (proj1 sub_transitivity_mut); eauto.
  apply sub_regular in H. intuition eauto.
Qed.

Lemma subqtype_trans : forall E S Q T, subqtype E S Q -> subqtype E Q T -> subqtype E S T.
Proof.
  intros. eapply (proj2 sub_transitivity_mut); eauto.
  apply subqtype_regular in H. intuition eauto.
Qed.

Lemma sub_narrow_sub_mut :
  (forall F Z Q E P S T, sub (F ++ Z ~ bind_sub Q ++ E) S T -> sub E P Q ->
     sub (F ++ Z ~ bind_sub P ++ E) S T) /\
  (forall F Z Q E P S T, subqtype (F ++ Z ~ bind_sub Q ++ E) S T -> sub E P Q ->
     subqtype (F ++ Z ~ bind_sub P ++ E) S T).
Proof.
  split; intros.
  - eapply (proj1 sub_narrowing_aux_mut); eauto.
    + unfold transitivity_on; eauto using sub_trans.
    + apply sub_regular in H. apply sub_regular in H0.
      eapply wf_env_narrow_sub; intuition eauto.
  - eapply (proj2 sub_narrowing_aux_mut); eauto.
    + unfold transitivity_on; eauto using sub_trans.
    + apply subqtype_regular in H. apply sub_regular in H0.
      eapply wf_env_narrow_sub; intuition eauto.
Qed.


(* ********************************************************************** *)
(** * Substitution in subtyping *)

Lemma sub_subst_tb_mut :
  (forall E' S T, sub E' S T -> forall F Z Q E P,
    E' = F ++ Z ~ bind_sub Q ++ E -> sub E P Q ->
    wf_typ E P -> wf_typ E Q -> Z `notin` dom E ->
    wf_env (map (subst_tb Z P) F ++ E) ->
    sub (map (subst_tb Z P) F ++ E) (subst_tt Z P S) (subst_tt Z P T)) /\
  (forall E' S T, subqtype E' S T -> forall F Z Q E P,
    E' = F ++ Z ~ bind_sub Q ++ E -> sub E P Q ->
    wf_typ E P -> wf_typ E Q -> Z `notin` dom E ->
    wf_env (map (subst_tb Z P) F ++ E) ->
    subqtype (map (subst_tb Z P) F ++ E) (subst_tqt Z P S) (subst_tqt Z P T)).
Proof.
  apply sub_qtyp_mutind; intros; subst.
  - (* top *)
    simpl. apply sub_top; auto. eapply wf_typ_subst_tb; eauto.
  - (* int *) simpl. apply sub_refl_int; auto.
  - (* refl_tvar *)
    apply sub_refl; auto. eapply wf_typ_subst_tb; eauto.
  - (* trans_tvar *)
    simpl. destruct (X == Z); subst.
    + assert (Huniq : uniq (F ++ Z ~ bind_sub Q ++ E0)).
      { apply sub_regular in s. intuition auto. }
      pose proof (binds_mid_eq _ _ _ _ _ _ b Huniq) as Heq. inversion Heq; subst.
      apply sub_trans with (Q := Q).
      * apply sub_weaken_head; auto.
      * replace Q with (subst_tt Z P Q) at 1; eauto.
        apply subst_tt_fresh. eapply wf_typ_fv; eauto.
    + apply sub_trans_tvar with (U := subst_tt Z P U); eauto.
      apply (binds_subst_tb _ _ _ _ _ _ P) in b; auto.
      apply sub_regular in s; intuition.
  - (* arrow *) simpl. apply sub_arrow; eauto.
  - (* all *)
    simpl. pick fresh Y and apply sub_all; eauto.
    rewrite 2 subst_tqt_open_tqt_var; eauto.
    eapply (H0 Y ltac:(auto) (Y ~ bind_sub T1 ++ F)); simpl_env; eauto.
    simpl. apply wf_env_sub; auto.
    assert (Hs : sub (map (subst_tb Z P) F ++ E0) (subst_tt Z P T1) (subst_tt Z P S1)) by eauto.
    apply sub_regular in Hs; intuition.
  - (* qall *)
    simpl. pick fresh Y and apply sub_qall.
    + eapply subqual_subst_tb; eauto.
    + rewrite 2 subst_tqt_open_qqt_var; eauto.
      eapply (H Y ltac:(auto) (Y ~ bind_qua T1 ++ F)); simpl_env; eauto.
      simpl. apply wf_env_qua; auto.
      apply subqual_regular in s. eapply wf_qua_mono; intuition eauto.
  - (* sum *) simpl. apply sub_sum; eauto.
  - (* pair *) simpl. apply sub_pair; eauto.
  - (* qtyp *)
    simpl. apply sub_qtyp_qtyp; eauto.
    eapply subqual_subst_tb; eauto.
Qed.

Lemma subst_tb_prems : forall F Z Q E P,
  wf_env (F ++ Z ~ bind_sub Q ++ E) -> sub E P Q ->
  wf_typ E P /\ wf_typ E Q /\ Z `notin` dom E /\ wf_env (map (subst_tb Z P) F ++ E).
Proof.
  intros. pose proof (sub_regular _ _ _ H0). intuition auto.
  - eapply fresh_mid_tail; eauto.
  - eapply wf_env_subst_tb; eauto.
Qed.

Lemma sub_subst_tb : forall F Z Q E P S T,
  sub (F ++ Z ~ bind_sub Q ++ E) S T -> sub E P Q ->
  sub (map (subst_tb Z P) F ++ E) (subst_tt Z P S) (subst_tt Z P T).
Proof.
  intros. pose proof (sub_regular _ _ _ H).
  destruct (subst_tb_prems F Z Q E P) as [? [? [? ?]]]; intuition auto.
  eapply (proj1 sub_subst_tb_mut); eauto.
Qed.

Lemma subqtype_subst_tb : forall F Z Q E P S T,
  subqtype (F ++ Z ~ bind_sub Q ++ E) S T -> sub E P Q ->
  subqtype (map (subst_tb Z P) F ++ E) (subst_tqt Z P S) (subst_tqt Z P T).
Proof.
  intros. pose proof (subqtype_regular _ _ _ H).
  destruct (subst_tb_prems F Z Q E P) as [? [? [? ?]]]; intuition auto.
  eapply (proj2 sub_subst_tb_mut); eauto.
Qed.

Lemma sub_subst_qb_mut :
  (forall E' S T, sub E' S T -> forall F Z Q E R,
    E' = F ++ Z ~ bind_qua Q ++ E -> subqual E R Q ->
    wf_env (map (subst_qb Z R) F ++ E) ->
    sub (map (subst_qb Z R) F ++ E) (subst_qt Z R S) (subst_qt Z R T)) /\
  (forall E' S T, subqtype E' S T -> forall F Z Q E R,
    E' = F ++ Z ~ bind_qua Q ++ E -> subqual E R Q ->
    wf_env (map (subst_qb Z R) F ++ E) ->
    subqtype (map (subst_qb Z R) F ++ E) (subst_qqt Z R S) (subst_qqt Z R T)).
Proof.
  apply sub_qtyp_mutind; intros; subst;
    try (assert (wf_qua E0 R) by (apply subqual_regular in H; intuition));
    try (assert (wf_qua E0 R) by (apply subqual_regular in H0; intuition));
    try (assert (wf_qua E0 R) by (apply subqual_regular in H1; intuition)).
  - (* top *)
    simpl. apply sub_top; auto. eapply wf_typ_subst_qb; eauto.
  - (* int *) simpl. apply sub_refl_int; auto.
  - (* refl_tvar *)
    apply sub_refl; auto. eapply wf_typ_subst_qb; eauto.
  - (* trans_tvar *)
    simpl. destruct (X == Z); subst.
    + assert (Huniq : uniq (F ++ Z ~ bind_qua Q ++ E0)).
      { apply sub_regular in s. intuition auto. }
      pose proof (binds_mid_eq _ _ _ _ _ _ b Huniq) as Heq. inversion Heq.
    + apply sub_trans_tvar with (U := subst_qt Z R U); eauto.
      apply (binds_subst_qb _ _ _ _ _ _ R) in b; auto.
      apply sub_regular in s; intuition.
  - (* arrow *) simpl. apply sub_arrow; eauto.
  - (* all *)
    simpl. pick fresh Y and apply sub_all; eauto.
    rewrite 2 subst_qqt_open_tqt_var; eauto.
    eapply (H0 Y ltac:(auto) (Y ~ bind_sub T1 ++ F)); simpl_env; eauto.
    simpl. apply wf_env_sub; auto.
    assert (Hs : sub (map (subst_qb Z R) F ++ E0) (subst_qt Z R T1) (subst_qt Z R S1)) by eauto.
    apply sub_regular in Hs; intuition.
  - (* qall *)
    simpl. pick fresh Y and apply sub_qall.
    + eapply subqual_subst_qb; eauto.
    + rewrite 2 subst_qqt_open_qqt_var; eauto.
      eapply (H Y ltac:(auto) (Y ~ bind_qua T1 ++ F)); simpl_env; eauto.
      simpl. apply wf_env_qua; auto.
      assert (Hs : subqual (map (subst_qb Z R) F ++ E0) (subst_qq Z R T1) (subst_qq Z R S1))
        by (eapply subqual_subst_qb; eauto).
      apply subqual_regular in Hs; intuition.
  - (* sum *) simpl. apply sub_sum; eauto.
  - (* pair *) simpl. apply sub_pair; eauto.
  - (* qtyp *)
    simpl. apply sub_qtyp_qtyp; eauto.
    eapply subqual_subst_qb; eauto.
Qed.

Lemma sub_subst_qb : forall F Z Q E R S T,
  sub (F ++ Z ~ bind_qua Q ++ E) S T -> subqual E R Q ->
  sub (map (subst_qb Z R) F ++ E) (subst_qt Z R S) (subst_qt Z R T).
Proof.
  intros. eapply (proj1 sub_subst_qb_mut); eauto.
  apply sub_regular in H. apply subqual_regular in H0.
  eapply wf_env_subst_qb; intuition eauto.
Qed.

Lemma subqtype_subst_qb : forall F Z Q E R S T,
  subqtype (F ++ Z ~ bind_qua Q ++ E) S T -> subqual E R Q ->
  subqtype (map (subst_qb Z R) F ++ E) (subst_qqt Z R S) (subst_qqt Z R T).
Proof.
  intros. eapply (proj2 sub_subst_qb_mut); eauto.
  apply subqtype_regular in H. apply subqual_regular in H0.
  eapply wf_env_subst_qb; intuition eauto.
Qed.


(* ********************************************************************** *)
(** * Typing: regularity *)

Lemma wf_qtyp_open_tqt : forall E T1 T2 T,
  wf_typ E (typ_all T1 T2) -> wf_typ E T -> wf_qtyp E (open_tqt T2 T).
Proof.
  intros. inversion H; subst.
  pick fresh X. rewrite (subst_tqt_intro X); auto.
  rewrite_env (map (subst_tb X T) nil ++ E).
  eapply wf_qtyp_subst_tb; simpl_env; eauto.
Qed.

Lemma wf_qtyp_open_qqt : forall E Q1 T Q,
  wf_typ E (typ_qall Q1 T) -> wf_qua E Q -> wf_qtyp E (open_qqt T Q).
Proof.
  intros. inversion H; subst.
  pick fresh X. rewrite (subst_qqt_intro X); auto.
  rewrite_env (map (subst_qb X Q) nil ++ E).
  eapply wf_qtyp_subst_qb; simpl_env; eauto.
Qed.

Lemma wf_env_head_inv : forall x b E,
  wf_env (x ~ b ++ E) -> wf_env E.
Proof. intros. inversion H; auto. Qed.

Lemma wf_qua_strengthen_head : forall x b E Q,
  wf_qua (x ~ b ++ E) Q -> (forall R, b <> bind_qua R) -> wf_qua E Q.
Proof.
  intros. eapply wf_qua_mono; eauto.
  unfold env_qsub; intros. analyze_binds H1; eauto.
  exfalso; eapply H0; eauto.
Qed.

Lemma wf_qtyp_strengthen_typ_head : forall x U E T,
  wf_qtyp (x ~ bind_typ U ++ E) T -> wf_qtyp E T.
Proof.
  intros. eapply wf_qtyp_mono; eauto.
  - apply (env_qsub_strengthen_typ nil).
  - apply (env_tsub_strengthen_typ nil).
Qed.

Ltac reg_destruct :=
  repeat (match goal with
     | H : subqual _ _ _ |- _ => apply subqual_regular in H
     | H : sub _ _ _ |- _ => apply sub_regular in H
     | H : subqtype _ _ _ |- _ => apply subqtype_regular in H
     | H : _ /\ _ |- _ => destruct H
     | H : wf_qtyp _ (qtyp_qtyp _ _) |- _ => inversion H; subst; clear H
     | H : wf_typ _ (typ_arrow _ _) |- _ => inversion H; subst; clear H
     | H : wf_typ _ (typ_sum _ _) |- _ => inversion H; subst; clear H
     | H : wf_typ _ (typ_pair _ _) |- _ => inversion H; subst; clear H
     | H : wf_qua _ (qua_negate _) |- _ => inversion H; subst; clear H
     end).

Lemma typing_regular : forall E Q e T,
  typing E Q e T -> wf_env E /\ wf_qua E Q /\ expr e /\ wf_qtyp E T.
Proof.
  induction 1; reg_destruct;
    try solve [intuition eauto using wf_qua, wf_typ, wf_qtyp, expr, binds_typ_wf,
                 wf_qtyp_open_tqt, wf_qtyp_open_qqt].
  - (* abs *)
    pick fresh x. destruct (H0 x ltac:(auto)) as [Hwf [HP [He HT]]].
    inversion Hwf; subst.
    refine (conj _ (conj _ (conj _ _))); eauto using wf_qua.
    + apply expr_abs with (L := L); eauto;
      try (eapply wf_qua_qual; eapply wf_qua_strengthen_head; [eassumption | congruence]).
      intros y Hy. destruct (H0 y Hy); intuition.
    + apply wf_qtyp_qtyp.
      * eapply wf_qua_strengthen_head; [eassumption | congruence].
      * apply wf_typ_arrow; eauto using wf_qtyp_strengthen_typ_head.
  - (* tabs *)
    pick fresh X. destruct (H0 X ltac:(auto)) as [Hwf [HP [He HT]]].
    inversion Hwf; subst.
    refine (conj _ (conj _ (conj _ _))); eauto using wf_qua.
    + apply expr_tabs with (L := L); eauto;
      try (eapply wf_qua_qual; eapply wf_qua_strengthen_head; [eassumption | congruence]).
      intros y Hy. destruct (H0 y Hy); intuition.
    + apply wf_qtyp_qtyp.
      * eapply wf_qua_strengthen_head; [eassumption | congruence].
      * apply wf_typ_all with (L := L); auto.
        intros y Hy. destruct (H0 y Hy); intuition.
  - (* qabs *)
    pick fresh X. destruct (H1 X ltac:(auto)) as [Hwf [HP [He HT]]].
    inversion Hwf; subst.
    refine (conj _ (conj _ (conj _ _))); eauto using wf_qua.
    + apply expr_qabs with (L := L); eauto.
      intros y Hy. destruct (H1 y Hy); intuition.
    + apply wf_qtyp_qtyp; auto.
      apply wf_typ_qall with (L := L); auto.
      intros y Hy. destruct (H1 y Hy); intuition.
  - (* let *)
    pick fresh x. destruct (H1 x ltac:(auto)) as [Hwf [HP [He HT]]].
    refine (conj _ (conj _ (conj _ _))); eauto using wf_qtyp_strengthen_typ_head.
    apply expr_let with (L := L); auto.
    intros y Hy. destruct (H1 y Hy); intuition.
  - (* case *)
    pick fresh x. destruct (H1 x ltac:(auto)) as [Hwf [HP [He HT]]].
    refine (conj _ (conj _ (conj _ _))); eauto using wf_qtyp_strengthen_typ_head.
    apply expr_case with (L := L); auto.
    + intros y Hy. destruct (H1 y Hy); intuition.
    + intros y Hy. destruct (H3 y Hy); intuition.
Qed.

(* ********************************************************************** *)
(** * Typing: weakening *)

Definition env_xeq (E E' : env) : Prop :=
  forall x T, binds x (bind_typ T) E -> binds x (bind_typ T) E'.

Lemma env_xeq_cons : forall E E' X b, env_xeq E E' -> env_xeq (X ~ b ++ E) (X ~ b ++ E').
Proof. unfold env_xeq; intros; analyze_binds H0; eauto. Qed.
Lemma env_xeq_weaken : forall G F E, env_xeq (G ++ E) (G ++ F ++ E).
Proof. unfold env_xeq; intros; eauto using binds_weaken. Qed.
Lemma env_xeq_weaken_head : forall F E, env_xeq E (F ++ E).
Proof. unfold env_xeq; intros; eauto. Qed.

#[export] Hint Resolve env_xeq_cons env_xeq_weaken env_xeq_weaken_head : core.

Lemma wf_env_cons_mono : forall E E' x b,
  wf_env (x ~ b ++ E) -> wf_env E' -> env_qeq E E' -> env_teq E E' ->
  x `notin` dom E' -> wf_env (x ~ b ++ E').
Proof.
  intros. inversion H; subst; constructor;
    eauto using wf_typ_mono, wf_qtyp_mono, wf_qua_mono.
Qed.

Ltac wf_from_body :=
  match goal with
  | |- wf_env (?y ~ ?b ++ ?E') =>
    match goal with
    | Hty : forall x, x `notin` ?L -> typing (x ~ b ++ ?E) _ _ _ |- _ =>
        apply wf_env_cons_mono with (E := E); auto;
        apply (proj1 (typing_regular _ _ _ _ (Hty y ltac:(auto))))
    end
  end.

Lemma typing_mono : forall E Q e T, typing E Q e T ->
  forall E', wf_env E' -> env_qeq E E' -> env_teq E E' -> env_xeq E E' ->
  typing E' Q e T.
Proof.
  induction 1; intros.
  - apply typing_int; eauto using wf_qua_mono.
  - apply typing_var; eauto.
  - pick fresh y and apply typing_abs. apply H0; auto. wf_from_body.
  - eapply typing_app; eauto.
  - pick fresh y and apply typing_tabs. apply H0; auto. wf_from_body.
  - eapply typing_tapp; eauto. eapply (proj1 sub_mono_mut); eauto.
  - pick fresh y and apply typing_qabs; eauto using wf_qua_mono.
    apply H1; auto. wf_from_body.
  - eapply typing_qapp; eauto using subqual_mono.
  - eapply typing_sub; eauto. eapply (proj2 sub_mono_mut); eauto.
  - eapply typing_subqual; eauto using subqual_mono.
  - pick fresh y and apply typing_let; eauto. apply H1; auto. wf_from_body.
  - eapply typing_inl; eauto using wf_qua_mono, wf_qtyp_mono.
  - eapply typing_inr; eauto using wf_qua_mono, wf_qtyp_mono.
  - pick fresh y and apply typing_case; eauto.
    + apply H1; auto. wf_from_body.
    + apply H3; auto. wf_from_body.
  - eapply typing_pair; eauto using wf_qua_mono.
  - eapply typing_first; eauto.
  - eapply typing_second; eauto.
  - eapply typing_upqual; eauto using subqual_mono.
  - eapply typing_check; eauto using subqual_mono.
  - eapply typing_without; eauto using subqual_mono.
  - eapply typing_do; eauto.
  - eapply typing_if0; eauto.
Qed.

Lemma typing_weakening : forall G F E Q e T,
  typing (G ++ E) Q e T -> wf_env (G ++ F ++ E) -> typing (G ++ F ++ E) Q e T.
Proof. intros; eapply typing_mono; eauto. Qed.

Lemma typing_weaken_head : forall F E Q e T,
  typing E Q e T -> wf_env (F ++ E) -> typing (F ++ E) Q e T.
Proof. intros; eapply typing_mono; eauto. Qed.


(* ********************************************************************** *)
(** * Typing: substitution *)

Lemma wf_qua_strengthen_typ : forall F x U E Q,
  wf_qua (F ++ x ~ bind_typ U ++ E) Q -> wf_qua (F ++ E) Q.
Proof. intros; eapply wf_qua_mono; eauto. Qed.

Lemma wf_qtyp_strengthen_typ : forall F x U E T,
  wf_qtyp (F ++ x ~ bind_typ U ++ E) T -> wf_qtyp (F ++ E) T.
Proof. intros; eapply wf_qtyp_mono; eauto. Qed.

Lemma typing_subst_ee_aux : forall E' Q e T, typing E' Q e T ->
  forall F x U E u, E' = F ++ x ~ bind_typ U ++ E ->
  typing E (qua_base bot) u U ->
  typing (F ++ E) Q (subst_ee x u e) T.
Proof.
  induction 1; intros; subst; simpl;
    try (match goal with |- context [subst_ee _ ?u _] =>
           match goal with Hu : typing _ _ u _ |- _ =>
             assert (expr u) by (apply typing_regular in Hu; intuition) end end).
  - apply typing_int; eauto using wf_env_strengthen_typ, wf_qua_strengthen_typ.
  - destruct (x == x0); subst.
    + assert (Huniq : uniq (F ++ x0 ~ bind_typ U ++ E0)) by auto.
      pose proof (binds_mid_eq _ _ _ _ _ _ H0 Huniq) as Heq. inversion Heq; subst.
      apply typing_weaken_head; eauto using wf_env_strengthen_typ.
    + apply typing_var; eauto using wf_env_strengthen_typ, binds_remove_mid.
  - pick fresh y and apply typing_abs.
    rewrite subst_ee_open_ee_var; auto.
    eapply (H0 y ltac:(auto) (y ~ bind_typ V ++ F)); simpl_env; eauto.
  - eapply typing_app; eauto.
  - pick fresh y and apply typing_tabs.
    rewrite subst_ee_open_te_var; auto.
    eapply (H0 y ltac:(auto) (y ~ bind_sub V ++ F)); simpl_env; eauto.
  - eapply typing_tapp; eauto using sub_strengthen_typ.
  - pick fresh y and apply typing_qabs; eauto using wf_qua_strengthen_typ.
    rewrite subst_ee_open_qe_var; auto.
    eapply (H1 y ltac:(auto) (y ~ bind_qua Q ++ F)); simpl_env; eauto.
  - eapply typing_qapp; eauto using subqual_strengthen_typ.
  - eapply typing_sub; eauto using subqtype_strengthen_typ.
  - eapply typing_subqual; eauto using subqual_strengthen_typ.
  - pick fresh y and apply typing_let; eauto.
    rewrite subst_ee_open_ee_var; auto.
    eapply (H1 y ltac:(auto) (y ~ bind_typ T1 ++ F)); simpl_env; eauto.
  - eapply typing_inl; eauto using wf_qua_strengthen_typ, wf_qtyp_strengthen_typ.
  - eapply typing_inr; eauto using wf_qua_strengthen_typ, wf_qtyp_strengthen_typ.
  - pick fresh y and apply typing_case; eauto.
    + rewrite subst_ee_open_ee_var; auto.
      eapply (H1 y ltac:(auto) (y ~ bind_typ T1 ++ F)); simpl_env; eauto.
    + rewrite subst_ee_open_ee_var; auto.
      eapply (H3 y ltac:(auto) (y ~ bind_typ T2 ++ F)); simpl_env; eauto.
  - eapply typing_pair; eauto using wf_qua_strengthen_typ.
  - eapply typing_first; eauto.
  - eapply typing_second; eauto.
  - eapply typing_upqual; eauto using subqual_strengthen_typ.
  - eapply typing_check; eauto using subqual_strengthen_typ.
  - eapply typing_without; eauto using subqual_strengthen_typ.
  - eapply typing_do; eauto using wf_env_strengthen_typ.
  - eapply typing_if0; eauto.
Qed.

Lemma typing_subst_ee : forall F x U E Q e T u,
  typing (F ++ x ~ bind_typ U ++ E) Q e T ->
  typing E (qua_base bot) u U ->
  typing (F ++ E) Q (subst_ee x u e) T.
Proof. intros; eapply typing_subst_ee_aux; eauto. Qed.

Lemma typing_subst_tb_aux : forall E' R e T, typing E' R e T ->
  forall F Z Q E P, E' = F ++ Z ~ bind_sub Q ++ E -> sub E P Q ->
  typing (map (subst_tb Z P) F ++ E) R (subst_te Z P e) (subst_tqt Z P T).
Proof.
  induction 1; intros; subst; simpl;
    try (match goal with Hs : sub _ ?P _ |- typing (map (subst_tb _ ?P) _ ++ _) _ _ _ =>
           assert (type P) by (apply sub_regular in Hs; intuition eauto) end);
    try (match goal with Hs : sub ?E ?P _ |- typing (map (subst_tb _ ?P) _ ++ _) _ _ _ =>
           assert (wf_typ E P) by (apply sub_regular in Hs; intuition eauto) end);
    repeat match goal with
           | IH : forall F Z Q E P, _ = F ++ Z ~ bind_sub Q ++ E -> sub E P Q -> _ ,
             Hs : sub ?E0 ?P ?Q0 |- typing (map (subst_tb ?Z ?P) ?F ++ ?E0) _ _ _ =>
               specialize (IH F Z Q0 E0 P eq_refl Hs); simpl in IH
           end.
  - apply typing_int; eauto using wf_env_subst_tb, wf_qua_subst_tb.
  - apply typing_var; [eapply wf_env_subst_tb; eauto | ].
    destruct (x == Z); subst.
      * assert (Huniq : uniq (F ++ Z ~ bind_sub Q ++ E0)) by auto.
        pose proof (binds_mid_eq _ _ _ _ _ _ H0 Huniq) as Heq. inversion Heq.
      * apply (binds_subst_tb _ _ _ _ _ _ P) in H0; auto.
  - pick fresh y and apply typing_abs.
    rewrite subst_te_open_ee_var; auto.
    eapply (H0 y ltac:(auto) (y ~ bind_typ V ++ F)); simpl_env; eauto.
  - eapply typing_app; eauto.
  - pick fresh y and apply typing_tabs.
    rewrite subst_te_open_te_var; auto.
    rewrite subst_tqt_open_tqt_var; auto.
    eapply (H0 y ltac:(auto) (y ~ bind_sub V ++ F)); simpl_env; eauto.
  - rewrite subst_tqt_open_tqt; auto.
    eapply typing_tapp; eauto using sub_subst_tb.
  - pick fresh y and apply typing_qabs; eauto using wf_qua_subst_tb.
    rewrite subst_te_open_qe_var; auto.
    rewrite subst_tqt_open_qqt_var; auto.
    eapply (H1 y ltac:(auto) (y ~ bind_qua Q ++ F)); simpl_env; eauto.
  - rewrite subst_tqt_open_qqt; auto.
    eapply typing_qapp; eauto using subqual_subst_tb.
  - eapply typing_sub; eauto using subqtype_subst_tb.
  - eapply typing_subqual; eauto using subqual_subst_tb.
  - pick fresh y and apply typing_let; eauto.
    rewrite subst_te_open_ee_var; auto.
    eapply (H1 y ltac:(auto) (y ~ bind_typ T1 ++ F)); simpl_env; eauto.
  - eapply typing_inl; eauto using wf_qua_subst_tb, wf_qtyp_subst_tb.
  - eapply typing_inr; eauto using wf_qua_subst_tb, wf_qtyp_subst_tb.
  - pick fresh y and apply typing_case; eauto.
    + rewrite subst_te_open_ee_var; auto.
      eapply (H1 y ltac:(auto) (y ~ bind_typ T1 ++ F)); simpl_env; eauto.
    + rewrite subst_te_open_ee_var; auto.
      eapply (H3 y ltac:(auto) (y ~ bind_typ T2 ++ F)); simpl_env; eauto.
  - eapply typing_pair; eauto using wf_qua_subst_tb.
  - eapply typing_first; eauto.
  - eapply typing_second; eauto.
  - eapply typing_upqual; eauto using subqual_subst_tb.
  - eapply typing_check; eauto using subqual_subst_tb.
  - eapply typing_without; eauto using subqual_subst_tb.
  - eapply typing_do; eauto using wf_env_subst_tb.
  - eapply typing_if0; eauto.
Qed.

Lemma typing_subst_tb : forall F Z Q E P R e T,
  typing (F ++ Z ~ bind_sub Q ++ E) R e T -> sub E P Q ->
  typing (map (subst_tb Z P) F ++ E) R (subst_te Z P e) (subst_tqt Z P T).
Proof. intros; eapply typing_subst_tb_aux; eauto. Qed.

Lemma typing_subst_qb_aux : forall E' R e T, typing E' R e T ->
  forall F Z Q E P, E' = F ++ Z ~ bind_qua Q ++ E -> subqual E P Q ->
  typing (map (subst_qb Z P) F ++ E) (subst_qq Z P R) (subst_qe Z P e) (subst_qqt Z P T).
Proof.
  induction 1; intros; subst; simpl;
    try (match goal with Hs : subqual _ ?P _ |- typing (map (subst_qb _ ?P) _ ++ _) _ _ _ =>
           assert (qual P) by (apply subqual_regular in Hs; intuition eauto) end);
    try (match goal with Hs : subqual ?E ?P _ |- typing (map (subst_qb _ ?P) _ ++ _) _ _ _ =>
           assert (wf_qua E P) by (apply subqual_regular in Hs; intuition eauto) end);
    repeat match goal with
           | IH : forall F Z Q E P, _ = F ++ Z ~ bind_qua Q ++ E -> subqual E P Q -> _ ,
             Hs : subqual ?E0 ?P ?Q0 |- typing (map (subst_qb ?Z ?P) ?F ++ ?E0) _ _ _ =>
               specialize (IH F Z Q0 E0 P eq_refl Hs); simpl in IH
           end.
  - apply typing_int; eauto using wf_env_subst_qb, wf_qua_subst_qb.
  - apply typing_var; [eapply wf_env_subst_qb; eauto | ].
    destruct (x == Z); subst.
      * assert (Huniq : uniq (F ++ Z ~ bind_qua Q ++ E0)) by auto.
        pose proof (binds_mid_eq _ _ _ _ _ _ H0 Huniq) as Heq. inversion Heq.
      * apply (binds_subst_qb _ _ _ _ _ _ P) in H0; auto.
  - pick fresh y and apply typing_abs.
    rewrite subst_qe_open_ee_var; auto.
    eapply (H0 y ltac:(auto) (y ~ bind_typ V ++ F)); simpl_env; eauto.
  - eapply typing_app; eauto.
  - pick fresh y and apply typing_tabs.
    rewrite subst_qe_open_te_var; auto.
    rewrite subst_qqt_open_tqt_var; auto.
    eapply (H0 y ltac:(auto) (y ~ bind_sub V ++ F)); simpl_env; eauto.
  - rewrite subst_qqt_open_tqt; auto.
    eapply typing_tapp; eauto using sub_subst_qb.
  - pick fresh y and apply typing_qabs; eauto using wf_qua_subst_qb.
    rewrite subst_qe_open_qe_var; auto.
    rewrite subst_qqt_open_qqt_var; auto.
    eapply (H1 y ltac:(auto) (y ~ bind_qua Q ++ F)); simpl_env; eauto.
  - rewrite subst_qqt_open_qqt; auto.
    eapply typing_qapp; eauto using subqual_subst_qb.
  - eapply typing_sub; eauto using subqtype_subst_qb.
  - eapply typing_subqual; eauto using subqual_subst_qb.
  - pick fresh y and apply typing_let; eauto.
    rewrite subst_qe_open_ee_var; auto.
    eapply (H1 y ltac:(auto) (y ~ bind_typ T1 ++ F)); simpl_env; eauto.
  - eapply typing_inl; eauto using wf_qua_subst_qb, wf_qtyp_subst_qb.
  - eapply typing_inr; eauto using wf_qua_subst_qb, wf_qtyp_subst_qb.
  - pick fresh y and apply typing_case; eauto.
    + rewrite subst_qe_open_ee_var; auto.
      eapply (H1 y ltac:(auto) (y ~ bind_typ T1 ++ F)); simpl_env; eauto.
    + rewrite subst_qe_open_ee_var; auto.
      eapply (H3 y ltac:(auto) (y ~ bind_typ T2 ++ F)); simpl_env; eauto.
  - eapply typing_pair; eauto using wf_qua_subst_qb.
  - eapply typing_first; eauto.
  - eapply typing_second; eauto.
  - eapply typing_upqual; eauto using subqual_subst_qb.
  - eapply typing_check; eauto using subqual_subst_qb.
  - eapply typing_without; eauto.
    change (qua_negate (subst_qq Z P0 P)) with (subst_qq Z P0 (qua_negate P)).
    eapply subqual_subst_qb; eauto.
  - eapply typing_do; eauto using wf_env_subst_qb.
  - eapply typing_if0; eauto.
Qed.

Lemma typing_subst_qb : forall F Z Q E P R e T,
  typing (F ++ Z ~ bind_qua Q ++ E) R e T -> subqual E P Q ->
  typing (map (subst_qb Z P) F ++ E) (subst_qq Z P R) (subst_qe Z P e) (subst_qqt Z P T).
Proof. intros; eapply typing_subst_qb_aux; eauto. Qed.


(* ********************************************************************** *)
(** * Values can be typed at any effect *)

Lemma value_retype : forall E R v T, typing E R v T -> value v ->
  forall R', wf_env E -> wf_qua E R' -> typing E R' v T.
Proof.
  induction 1; intros Hv R' Henv HR'; inversion Hv; subst.
  - eapply typing_subqual; [apply typing_int; auto | apply subqual_bot; auto].
  - eapply typing_subqual; [eapply typing_abs; eauto | apply subqual_bot; auto].
  - eapply typing_subqual; [eapply typing_tabs; eauto | apply subqual_bot; auto].
  - eapply typing_subqual; [eapply typing_qabs; eauto | apply subqual_bot; auto].
  - eapply typing_sub; eauto.
  - eapply typing_sub; eauto.
  - eapply typing_sub; eauto.
  - eapply typing_sub; eauto.
  - eapply typing_sub; eauto.
  - eapply typing_sub; eauto.
  - eapply typing_sub; eauto.
  - eauto.
  - eauto.
  - eauto.
  - eauto.
  - eauto.
  - eauto.
  - eauto.
  - eapply typing_inl; eauto.
  - eapply typing_inr; eauto.
  - eapply typing_pair; eauto.
Qed.

(* ********************************************************************** *)
(** * Inversion of subtyping *)

Lemma subqtype_inv : forall E Q1 T1 Q2 T2,
  subqtype E (qtyp_qtyp Q1 T1) (qtyp_qtyp Q2 T2) -> subqual E Q1 Q2 /\ sub E T1 T2.
Proof. intros. inversion H; subst; auto. Qed.

Lemma sub_inv_arrow : forall E S1 S2 T1 T2,
  sub E (typ_arrow S1 S2) (typ_arrow T1 T2) -> subqtype E T1 S1 /\ subqtype E S2 T2.
Proof. intros. inversion H; subst; auto. Qed.

Lemma sub_inv_all : forall E S1 S2 T1 T2,
  sub E (typ_all S1 S2) (typ_all T1 T2) ->
  sub E T1 S1 /\ exists L, forall X, X `notin` L ->
    subqtype (X ~ bind_sub T1 ++ E) (open_tqt S2 X) (open_tqt T2 X).
Proof. intros. inversion H; subst; eauto. Qed.

Lemma sub_inv_qall : forall E S1 S2 T1 T2,
  sub E (typ_qall S1 S2) (typ_qall T1 T2) ->
  subqual E T1 S1 /\ exists L, forall X, X `notin` L ->
    subqtype (X ~ bind_qua T1 ++ E) (open_qqt S2 X) (open_qqt T2 X).
Proof. intros. inversion H; subst; eauto. Qed.

Lemma sub_inv_sum : forall E S1 S2 T1 T2,
  sub E (typ_sum S1 S2) (typ_sum T1 T2) -> subqtype E S1 T1 /\ subqtype E S2 T2.
Proof. intros. inversion H; subst; auto. Qed.

Lemma sub_inv_pair : forall E S1 S2 T1 T2,
  sub E (typ_pair S1 S2) (typ_pair T1 T2) -> subqtype E S1 T1 /\ subqtype E S2 T2.
Proof. intros. inversion H; subst; auto. Qed.

Lemma subqtype_refl_of : forall E Q e T, typing E Q e T -> subqtype E T T.
Proof. intros. apply typing_regular in H. apply subqtype_refl; intuition. Qed.

(* ********************************************************************** *)
(** * Inversion of typing *)

Lemma typing_inv_int : forall E R P i S,
  typing E R (exp_int P i) S -> subqtype E (qtyp_qtyp P typ_int) S.
Proof.
  intros. remember (exp_int P i) as e. induction H; inversion Heqe; subst; eauto.
  - apply subqtype_refl; auto. apply wf_qtyp_qtyp; [assumption | apply wf_typ_int].
  - eapply subqtype_trans; eauto.
Qed.

Lemma typing_inv_abs : forall E R P V e1 S,
  typing E R (exp_abs P V e1) S ->
  exists L T1, (forall x, x `notin` L -> typing (x ~ bind_typ V ++ E) P (open_ee e1 x) T1) /\
    subqtype E (qtyp_qtyp P (typ_arrow V T1)) S.
Proof.
  intros. remember (exp_abs P V e1) as e. induction H; inversion Heqe; subst; eauto.
  - exists L, T1. split; auto. eapply subqtype_refl_of. eapply typing_abs; eauto.
  - destruct IHtyping as [L [T1 [? ?]]]; auto. exists L, T1; split; eauto using subqtype_trans.
Qed.

Lemma typing_inv_tabs : forall E R P V e1 S,
  typing E R (exp_tabs P V e1) S ->
  exists L T1, (forall X, X `notin` L ->
      typing (X ~ bind_sub V ++ E) P (open_te e1 X) (open_tqt T1 X)) /\
    subqtype E (qtyp_qtyp P (typ_all V T1)) S.
Proof.
  intros. remember (exp_tabs P V e1) as e. induction H; inversion Heqe; subst; eauto.
  - exists L, T1. split; auto. eapply subqtype_refl_of. eapply typing_tabs; eauto.
  - destruct IHtyping as [L [T1 [? ?]]]; auto. exists L, T1; split; eauto using subqtype_trans.
Qed.

Lemma typing_inv_qabs : forall E R P Q e1 S,
  typing E R (exp_qabs P Q e1) S ->
  exists L T1, wf_qua E P /\ (forall X, X `notin` L ->
      typing (X ~ bind_qua Q ++ E) P (open_qe e1 X) (open_qqt T1 X)) /\
    subqtype E (qtyp_qtyp P (typ_qall Q T1)) S.
Proof.
  intros. remember (exp_qabs P Q e1) as e. induction H; inversion Heqe; subst; eauto.
  - exists L, T1. refine (conj _ (conj _ _)); auto. eapply subqtype_refl_of. eapply typing_qabs; eauto.
  - destruct IHtyping as [L [T1 [? [? ?]]]]; auto.
    exists L, T1; refine (conj _ (conj _ _)); eauto using subqtype_trans.
Qed.

Lemma typing_inv_inl : forall E R P e1 S,
  typing E R (exp_inl P e1) S ->
  exists T1 T2, typing E R e1 T1 /\ wf_qtyp E T2 /\ wf_qua E P /\
    subqtype E (qtyp_qtyp P (typ_sum T1 T2)) S.
Proof.
  intros. remember (exp_inl P e1) as e. induction H; inversion Heqe; subst; eauto.
  - destruct IHtyping as [T1 [T2 [? [? [? ?]]]]]; auto.
    exists T1, T2; refine (conj _ (conj _ (conj _ _))); eauto using subqtype_trans.
  - destruct IHtyping as [T1 [T2 [? [? [? ?]]]]]; auto.
    exists T1, T2; refine (conj _ (conj _ (conj _ _))); eauto using typing_subqual.
  - exists T1, T2. refine (conj _ (conj _ (conj _ _))); auto. eapply subqtype_refl_of. eapply typing_inl; eauto.
Qed.

Lemma typing_inv_inr : forall E R P e1 S,
  typing E R (exp_inr P e1) S ->
  exists T1 T2, typing E R e1 T2 /\ wf_qtyp E T1 /\ wf_qua E P /\
    subqtype E (qtyp_qtyp P (typ_sum T1 T2)) S.
Proof.
  intros. remember (exp_inr P e1) as e. induction H; inversion Heqe; subst; eauto.
  - destruct IHtyping as [T1 [T2 [? [? [? ?]]]]]; auto.
    exists T1, T2; refine (conj _ (conj _ (conj _ _))); eauto using subqtype_trans.
  - destruct IHtyping as [T1 [T2 [? [? [? ?]]]]]; auto.
    exists T1, T2; refine (conj _ (conj _ (conj _ _))); eauto using typing_subqual.
  - exists T1, T2. refine (conj _ (conj _ (conj _ _))); auto. eapply subqtype_refl_of. eapply typing_inr; eauto.
Qed.

Lemma typing_inv_pair : forall E R P e1 e2 S,
  typing E R (exp_pair P e1 e2) S ->
  exists T1 T2, typing E R e1 T1 /\ typing E R e2 T2 /\ wf_qua E P /\
    subqtype E (qtyp_qtyp P (typ_pair T1 T2)) S.
Proof.
  intros. remember (exp_pair P e1 e2) as e. induction H; inversion Heqe; subst; eauto.
  - destruct IHtyping as [T1 [T2 [? [? [? ?]]]]]; auto.
    exists T1, T2; refine (conj _ (conj _ (conj _ _))); eauto using subqtype_trans.
  - destruct IHtyping as [T1 [T2 [? [? [? ?]]]]]; auto.
    exists T1, T2; refine (conj _ (conj _ (conj _ _))); eauto using typing_subqual.
  - exists T1, T2. refine (conj _ (conj _ (conj _ _))); auto. eapply subqtype_refl_of. eapply typing_pair; eauto.
Qed.

Lemma subqtype_qual_widen : forall E Q R T,
  subqual E Q R -> wf_typ E T -> subqtype E (qtyp_qtyp Q T) (qtyp_qtyp R T).
Proof.
  intros. apply sub_qtyp_qtyp; auto. apply sub_refl; auto.
  apply subqual_regular in H; intuition.
Qed.

Lemma typing_wf_typ : forall E R e Q T, typing E R e (qtyp_qtyp Q T) -> wf_typ E T.
Proof. intros. apply typing_regular in H. destruct H as [? [? [? H]]]. inversion H; auto. Qed.

Lemma typing_wf_qual : forall E R e Q T, typing E R e (qtyp_qtyp Q T) -> wf_qua E Q.
Proof. intros. apply typing_regular in H. destruct H as [? [? [? H]]]. inversion H; auto. Qed.

Lemma typing_wf_env : forall E R e T, typing E R e T -> wf_env E.
Proof. intros. apply typing_regular in H. intuition. Qed.

Lemma typing_wf_eff : forall E R e T, typing E R e T -> wf_qua E R.
Proof. intros. apply typing_regular in H. intuition. Qed.

Lemma typing_wf_qtyp : forall E R e T, typing E R e T -> wf_qtyp E T.
Proof. intros. apply typing_regular in H. intuition. Qed.

Lemma wf_typ_arrow_inv : forall E T1 T2, wf_typ E (typ_arrow T1 T2) -> wf_qtyp E T1 /\ wf_qtyp E T2.
Proof. intros. inversion H; auto. Qed.

Lemma typing_inv_app : forall E R e1 e2 S,
  typing E R (exp_app e1 e2) S ->
  exists T1 T2, typing E R e1 (qtyp_qtyp R (typ_arrow T1 T2)) /\ typing E R e2 T1 /\
    subqtype E T2 S.
Proof.
  intros. remember (exp_app e1 e2) as e. induction H; inversion Heqe; subst; eauto.
  - exists T1, T2. refine (conj _ (conj _ _)); auto.
    apply subqtype_refl; eauto using typing_wf_env.
    apply typing_wf_typ in H. apply wf_typ_arrow_inv in H. intuition.
  - destruct IHtyping as [T1 [T2 [? [? ?]]]]; auto.
    exists T1, T2; refine (conj _ (conj _ _)); eauto using subqtype_trans.
  - destruct IHtyping as [T1 [T2 [? [? ?]]]]; auto.
    exists T1, T2; refine (conj _ (conj _ _)); eauto using typing_subqual.
    eapply typing_sub. eapply typing_subqual; eauto.
    apply subqtype_qual_widen; eauto using typing_wf_typ.
Qed.

Lemma typing_inv_tapp : forall E R e1 T S,
  typing E R (exp_tapp e1 T) S ->
  exists T1 T2, typing E R e1 (qtyp_qtyp R (typ_all T1 T2)) /\ sub E T T1 /\
    subqtype E (open_tqt T2 T) S.
Proof.
  intros. remember (exp_tapp e1 T) as e. induction H; inversion Heqe; subst; eauto.
  - exists T1, T2. refine (conj _ (conj _ _)); auto.
    apply subqtype_refl; eauto using typing_wf_env.
    apply sub_regular in H0. eapply wf_qtyp_open_tqt; intuition eauto using typing_wf_typ.
  - destruct IHtyping as [T1 [T2 [? [? ?]]]]; auto.
    exists T1, T2; refine (conj _ (conj _ _)); eauto using subqtype_trans.
  - destruct IHtyping as [T1 [T2 [? [? ?]]]]; auto.
    exists T1, T2; refine (conj _ (conj _ _)); eauto.
    eapply typing_sub. eapply typing_subqual; eauto.
    apply subqtype_qual_widen; eauto using typing_wf_typ.
Qed.

Lemma typing_inv_qapp : forall E R e1 Q S,
  typing E R (exp_qapp e1 Q) S ->
  exists Q1 T, typing E Q e1 (qtyp_qtyp Q (typ_qall Q1 T)) /\ subqual E Q Q1 /\
    subqual E Q R /\ subqtype E (open_qqt T Q) S.
Proof.
  intros. remember (exp_qapp e1 Q) as e. induction H; inversion Heqe; subst; eauto.
  - exists Q1, T. refine (conj _ (conj _ (conj _ _))); auto.
    + apply subqual_refl; eauto using typing_wf_env, typing_wf_eff.
    + apply subqtype_refl; eauto using typing_wf_env.
      eapply wf_qtyp_open_qqt; eauto using typing_wf_typ, typing_wf_eff.
  - destruct IHtyping as [Q1 [T1 [? [? [? ?]]]]]; auto.
    exists Q1, T1; refine (conj _ (conj _ (conj _ _))); eauto using subqtype_trans.
  - destruct IHtyping as [Q1 [T1 [? [? [? ?]]]]]; auto.
    exists Q1, T1; refine (conj _ (conj _ (conj _ _))); eauto using subqual_trans.
Qed.
Lemma typing_inv_let : forall E R e1 e2 S,
  typing E R (exp_let e1 e2) S ->
  exists L T1, typing E R e1 T1 /\
    forall x, x `notin` L -> typing (x ~ bind_typ T1 ++ E) R (open_ee e2 x) S.
Proof.
  intros. remember (exp_let e1 e2) as e. induction H; inversion Heqe; subst; eauto.
  - destruct IHtyping as [L [T1 [He1 Hb]]]; auto.
    exists (L `union` dom E), T1; split; auto.
    intros x Hx. eapply typing_sub; eauto.
    apply subqtype_weaken_head with (F := x ~ bind_typ T1); auto.
    apply (typing_wf_env _ _ _ _ (Hb x ltac:(auto))).
  - destruct IHtyping as [L [T1 [He1 Hb]]]; auto.
    exists (L `union` dom E), T1; split; eauto using typing_subqual.
    intros x Hx. eapply typing_subqual; eauto.
    apply subqual_weaken_head with (F := x ~ bind_typ T1); auto.
    apply (typing_wf_env _ _ _ _ (Hb x ltac:(auto))).
Qed.

Lemma typing_inv_case : forall E R e1 e2 e3 S,
  typing E R (exp_case e1 e2 e3) S ->
  exists L P T1 T2, typing E R e1 (qtyp_qtyp P (typ_sum T1 T2)) /\
    (forall x, x `notin` L -> typing (x ~ bind_typ T1 ++ E) R (open_ee e2 x) S) /\
    (forall x, x `notin` L -> typing (x ~ bind_typ T2 ++ E) R (open_ee e3 x) S).
Proof.
  intros. remember (exp_case e1 e2 e3) as e. induction H; inversion Heqe; subst; eauto.
  - destruct IHtyping as [L [P [T1 [T2 [He1 [Hb1 Hb2]]]]]]; auto.
    exists (L `union` dom E), P, T1, T2; refine (conj _ (conj _ _)); auto.
    + intros x Hx. eapply typing_sub; eauto.
      apply subqtype_weaken_head with (F := x ~ bind_typ T1); auto.
      apply (typing_wf_env _ _ _ _ (Hb1 x ltac:(auto))).
    + intros x Hx. eapply typing_sub; eauto.
      apply subqtype_weaken_head with (F := x ~ bind_typ T2); auto.
      apply (typing_wf_env _ _ _ _ (Hb2 x ltac:(auto))).
  - destruct IHtyping as [L [P [T1 [T2 [He1 [Hb1 Hb2]]]]]]; auto.
    exists (L `union` dom E), P, T1, T2; refine (conj _ (conj _ _)); eauto using typing_subqual.
    + intros x Hx. eapply typing_subqual; eauto.
      apply subqual_weaken_head with (F := x ~ bind_typ T1); auto.
      apply (typing_wf_env _ _ _ _ (Hb1 x ltac:(auto))).
    + intros x Hx. eapply typing_subqual; eauto.
      apply subqual_weaken_head with (F := x ~ bind_typ T2); auto.
      apply (typing_wf_env _ _ _ _ (Hb2 x ltac:(auto))).
  - exists L, P, T1, T2; auto.
Qed.

Lemma typing_inv_first : forall E R e S,
  typing E R (exp_first e) S ->
  exists P T1 T2, typing E R e (qtyp_qtyp P (typ_pair T1 T2)) /\ subqtype E T1 S.
Proof.
  intros. remember (exp_first e) as e'. induction H; inversion Heqe'; subst; eauto.
  - destruct IHtyping as [P [T1 [T2 [? ?]]]]; auto.
    exists P, T1, T2; split; eauto using subqtype_trans.
  - destruct IHtyping as [P [T1 [T2 [? ?]]]]; auto.
    exists P, T1, T2; split; eauto using typing_subqual.
  - exists P, T1, T2; split; auto.
    apply subqtype_refl; eauto using typing_wf_env.
    apply typing_wf_typ in H. inversion H; auto.
Qed.

Lemma typing_inv_second : forall E R e S,
  typing E R (exp_second e) S ->
  exists P T1 T2, typing E R e (qtyp_qtyp P (typ_pair T1 T2)) /\ subqtype E T2 S.
Proof.
  intros. remember (exp_second e) as e'. induction H; inversion Heqe'; subst; eauto.
  - destruct IHtyping as [P [T1 [T2 [? ?]]]]; auto.
    exists P, T1, T2; split; eauto using subqtype_trans.
  - destruct IHtyping as [P [T1 [T2 [? ?]]]]; auto.
    exists P, T1, T2; split; eauto using typing_subqual.
  - exists P, T1, T2; split; auto.
    apply subqtype_refl; eauto using typing_wf_env.
    apply typing_wf_typ in H. inversion H; auto.
Qed.

Lemma typing_inv_upqual : forall E R P e S,
  typing E R (exp_upqual P e) S ->
  exists Q T, typing E R e (qtyp_qtyp Q T) /\ subqual E Q P /\
    subqtype E (qtyp_qtyp P T) S.
Proof.
  intros. remember (exp_upqual P e) as e'. induction H; inversion Heqe'; subst; eauto.
  - destruct IHtyping as [Q0 [T0 [? [? ?]]]]; auto.
    exists Q0, T0; refine (conj _ (conj _ _)); eauto using subqtype_trans.
  - destruct IHtyping as [Q0 [T0 [? [? ?]]]]; auto.
    exists Q0, T0; refine (conj _ (conj _ _)); eauto using typing_subqual.
  - exists Q, T; refine (conj _ (conj _ _)); auto.
    apply subqtype_refl; eauto using typing_wf_env.
    apply wf_qtyp_qtyp; eauto using typing_wf_typ.
    apply subqual_regular in H0; intuition.
Qed.

Lemma typing_inv_check : forall E R P e S,
  typing E R (exp_check P e) S ->
  exists Q T, typing E R e (qtyp_qtyp Q T) /\ subqual E Q P /\
    subqtype E (qtyp_qtyp Q T) S.
Proof.
  intros. remember (exp_check P e) as e'. induction H; inversion Heqe'; subst; eauto.
  - destruct IHtyping as [Q0 [T0 [? [? ?]]]]; auto.
    exists Q0, T0; refine (conj _ (conj _ _)); eauto using subqtype_trans.
  - destruct IHtyping as [Q0 [T0 [? [? ?]]]]; auto.
    exists Q0, T0; refine (conj _ (conj _ _)); eauto using typing_subqual.
  - exists Q, T; refine (conj _ (conj _ _)); auto.
    eapply subqtype_refl_of; eauto.
Qed.

Lemma typing_inv_without : forall E R P e S,
  typing E R (exp_without P e) S ->
  exists R' Q T, typing E R' e (qtyp_qtyp Q T) /\ subqual E R' R /\
    subqual E R' (qua_negate P) /\ subqtype E (qtyp_qtyp Q T) S.
Proof.
  intros. remember (exp_without P e) as e'. induction H; inversion Heqe'; subst; eauto.
  - destruct IHtyping as [R' [Q0 [T0 [? [? [? ?]]]]]]; auto.
    exists R', Q0, T0; refine (conj _ (conj _ (conj _ _))); eauto using subqtype_trans.
  - destruct IHtyping as [R' [Q0 [T0 [? [? [? ?]]]]]]; auto.
    exists R', Q0, T0; refine (conj _ (conj _ (conj _ _))); eauto using subqual_trans.
  - exists R, Q, T; refine (conj _ (conj _ (conj _ _))); auto.
    + apply subqual_refl; eauto using typing_wf_env, typing_wf_eff.
    + eapply subqtype_refl_of; eauto.
Qed.

Lemma typing_inv_do : forall E R b S,
  typing E R (exp_do b) S ->
  subqual E (qua_base b) R /\ subqtype E (qtyp_qtyp (qua_base bot) typ_int) S.
Proof.
  intros. remember (exp_do b) as e'. induction H; inversion Heqe'; subst; eauto.
  - destruct IHtyping; auto. split; eauto using subqtype_trans.
  - destruct IHtyping; auto. split; eauto using subqual_trans.
  - split.
    + apply subqual_lift_elem; auto using ord_refl.
    + apply subqtype_refl; auto. apply wf_qtyp_qtyp; [apply wf_qua_base | apply wf_typ_int].
Qed.

Lemma typing_inv_if0 : forall E R e1 e2 e3 S,
  typing E R (exp_if0 e1 e2 e3) S ->
  exists Q, typing E R e1 (qtyp_qtyp Q typ_int) /\ typing E R e2 S /\ typing E R e3 S.
Proof.
  intros. remember (exp_if0 e1 e2 e3) as e'. induction H; inversion Heqe'; subst; eauto.
  - destruct IHtyping as [Q0 [? [? ?]]]; auto. exists Q0; eauto 7 using typing_sub.
  - destruct IHtyping as [Q0 [? [? ?]]]; auto. exists Q0; eauto 7 using typing_subqual.
Qed.

Lemma typing_inv_var : forall E R x S,
  typing E R (exp_fvar x) S -> exists T, binds x (bind_typ T) E.
Proof.
  intros. remember (exp_fvar x) as e'. induction H; inversion Heqe'; subst; eauto.
Qed.

Lemma typing_inv_bvar : forall E R n S, typing E R (exp_bvar n) S -> False.
Proof.
  intros. apply typing_regular in H. destruct H as [? [? [He ?]]]. inversion He.
Qed.


(* ********************************************************************** *)
(** * Context typing *)

Lemma typing_ctx_regular : forall E Q c T U,
  typing_ctx E Q c T U -> wf_env E /\ wf_qua E Q /\ wf_qtyp E T.
Proof.
  induction 1;
    repeat match goal with
           | H : typing _ _ _ _ |- _ => apply typing_regular in H
           end;
    reg_destruct; unfold abstractize in *;
    try solve [intuition eauto using wf_qua, wf_typ, wf_qtyp].
  - (* let *)
    pick fresh x. destruct (typing_regular _ _ _ _ (H0 x ltac:(auto))) as [Hwf ?].
    inversion Hwf; subst. auto.
  - (* case *)
    pick fresh x. destruct (typing_regular _ _ _ _ (H1 x ltac:(auto))) as [Hwf1 ?].
    destruct (typing_regular _ _ _ _ (H2 x ltac:(auto))) as [Hwf2 ?].
    inversion Hwf1; inversion Hwf2; subst.
    refine (conj _ (conj _ _)); eauto using wf_qtyp, wf_typ.
Qed.

Lemma subqtype_refl_ctx : forall E Q c T U, typing_ctx E Q c T U -> subqtype E T T.
Proof. intros. apply typing_ctx_regular in H. apply subqtype_refl; intuition. Qed.

Ltac ctx_inv_tac :=
  match goal with
  | IH : _ = _ -> exists _, _ |- _ =>
      destruct IH as [? IH]; [reflexivity |];
      repeat match type of IH with
             | exists _, _ => let x := fresh "x" in destruct IH as [x IH]
             end;
      repeat match type of IH with
             | _ /\ _ => let h := fresh "h" in destruct IH as [h IH]
             end
  end.

Lemma ctx_inv_abs : forall E R e2 k S U,
  typing_ctx E R (frame_abs e2 :: k) S U ->
  exists Q T1 T2, typing_ctx E Q k T2 U /\ typing E Q e2 T1 /\
    subqtype E S (qtyp_qtyp Q (typ_arrow T1 T2)).
Proof.
  intros. remember (frame_abs e2 :: k) as c. induction H; inversion Heqc; subst; eauto.
  - exists Q, T1, T2. refine (conj _ (conj _ _)); auto.
    eapply subqtype_refl_ctx. eapply typing_ctx_abs; eauto.
  - destruct IHtyping_ctx as [Q0 [T1 [T2 [? [? ?]]]]]; auto.
    exists Q0, T1, T2; refine (conj _ (conj _ _)); eauto using subqtype_trans.
Qed.

Lemma ctx_inv_app : forall E R f k S U,
  typing_ctx E R (frame_app f :: k) S U ->
  exists Q T1 T2, typing_ctx E Q k T2 U /\ value f /\
    typing E Q f (qtyp_qtyp Q (typ_arrow T1 T2)) /\ subqtype E S T1.
Proof.
  intros. remember (frame_app f :: k) as c. induction H; inversion Heqc; subst; eauto.
  - exists Q, T1, T2. refine (conj _ (conj _ (conj _ _))); auto.
    eapply subqtype_refl_ctx. eapply typing_ctx_app; eauto.
  - destruct IHtyping_ctx as [Q0 [T1 [T2 [? [? [? ?]]]]]]; auto.
    exists Q0, T1, T2; refine (conj _ (conj _ (conj _ _))); eauto using subqtype_trans.
Qed.

Lemma ctx_inv_tabs : forall E R V k S U,
  typing_ctx E R (frame_tabs V :: k) S U ->
  exists Q L T1 T2, typing_ctx E Q k (open_tqt T2 V) U /\ sub E V T1 /\
    (forall X, X `notin` L -> wf_qtyp (X ~ bind_sub T1 ++ E) (open_tqt T2 X)) /\
    subqtype E S (qtyp_qtyp Q (typ_all T1 T2)).
Proof.
  intros. remember (frame_tabs V :: k) as c. induction H; inversion Heqc; subst; eauto.
  - exists Q, L, T1, T2. refine (conj _ (conj _ (conj _ _))); auto.
    eapply subqtype_refl_ctx. eapply typing_ctx_tabs; eauto.
  - destruct IHtyping_ctx as [Q0 [L [T1 [T2 [? [? [? ?]]]]]]]; auto.
    exists Q0, L, T1, T2; refine (conj _ (conj _ (conj _ _))); eauto using subqtype_trans.
Qed.

Lemma ctx_inv_qabs : forall E R R' k S U,
  typing_ctx E R (frame_qabs R' :: k) S U ->
  exists Q L R0 T2, typing_ctx E Q k (open_qqt T2 R') U /\ subqual E R' R0 /\
    (forall X, X `notin` L -> wf_qtyp (X ~ bind_qua R0 ++ E) (open_qqt T2 X)) /\
    subqtype E S (qtyp_qtyp Q (typ_qall R0 T2)).
Proof.
  intros. remember (frame_qabs R' :: k) as c. induction H; inversion Heqc; subst; eauto.
  - exists Q, L, R, T2. refine (conj _ (conj _ (conj _ _))); auto.
    eapply subqtype_refl_ctx. eapply typing_ctx_qabs; eauto.
  - destruct IHtyping_ctx as [Q0 [L [R0 [T2 [? [? [? ?]]]]]]]; auto.
    exists Q0, L, R0, T2; refine (conj _ (conj _ (conj _ _))); eauto using subqtype_trans.
Qed.

Lemma ctx_inv_let : forall E R e k S U,
  typing_ctx E R (frame_let e :: k) S U ->
  exists Q L T1 T2, typing_ctx E Q k T2 U /\
    (forall x, x `notin` L -> typing (x ~ bind_typ T1 ++ E) Q (open_ee e x) T2) /\
    subqtype E S T1.
Proof.
  intros. remember (frame_let e :: k) as c. induction H; inversion Heqc; subst; eauto.
  - exists Q, L, T1, T2. refine (conj _ (conj _ _)); auto.
    eapply subqtype_refl_ctx. eapply typing_ctx_let; eauto.
  - destruct IHtyping_ctx as [Q0 [L [T1 [T2 [? [? ?]]]]]]; auto.
    exists Q0, L, T1, T2; refine (conj _ (conj _ _)); eauto using subqtype_trans.
Qed.

Lemma ctx_inv_inl : forall E R P k S U,
  typing_ctx E R (frame_inl P :: k) S U ->
  exists Q T1 T2, typing_ctx E Q k (qtyp_qtyp P (typ_sum T1 T2)) U /\ subqtype E S T1.
Proof.
  intros. remember (frame_inl P :: k) as c. induction H; inversion Heqc; subst; eauto.
  - exists Q, T1, T2. split; auto.
    eapply subqtype_refl_ctx. eapply typing_ctx_inl; eauto.
  - destruct IHtyping_ctx as [Q0 [T1 [T2 [? ?]]]]; auto.
    exists Q0, T1, T2; split; eauto using subqtype_trans.
Qed.

Lemma ctx_inv_inr : forall E R P k S U,
  typing_ctx E R (frame_inr P :: k) S U ->
  exists Q T1 T2, typing_ctx E Q k (qtyp_qtyp P (typ_sum T1 T2)) U /\ subqtype E S T2.
Proof.
  intros. remember (frame_inr P :: k) as c. induction H; inversion Heqc; subst; eauto.
  - exists Q, T1, T2. split; auto.
    eapply subqtype_refl_ctx. eapply typing_ctx_inr; eauto.
  - destruct IHtyping_ctx as [Q0 [T1 [T2 [? ?]]]]; auto.
    exists Q0, T1, T2; split; eauto using subqtype_trans.
Qed.

Lemma ctx_inv_case : forall E R e2 e3 k S U,
  typing_ctx E R (frame_case e2 e3 :: k) S U ->
  exists Q L P T1 T2 T, typing_ctx E Q k T U /\
    (forall x, x `notin` L -> typing (x ~ bind_typ T1 ++ E) Q (open_ee e2 x) T) /\
    (forall x, x `notin` L -> typing (x ~ bind_typ T2 ++ E) Q (open_ee e3 x) T) /\
    subqtype E S (qtyp_qtyp P (typ_sum T1 T2)).
Proof.
  intros. remember (frame_case e2 e3 :: k) as c. induction H; inversion Heqc; subst; eauto.
  - exists Q, L, P, T1, T2, T. refine (conj _ (conj _ (conj _ _))); auto.
    eapply subqtype_refl_ctx. eapply typing_ctx_case; eauto.
  - destruct IHtyping_ctx as [Q0 [L [P [T1 [T2 [T0 [? [? [? ?]]]]]]]]]; auto.
    exists Q0, L, P, T1, T2, T0; refine (conj _ (conj _ (conj _ _))); eauto using subqtype_trans.
Qed.

Lemma ctx_inv_pair_1 : forall E R P e k S U,
  typing_ctx E R (frame_pair_1 P e :: k) S U ->
  exists Q T1 T2, wf_qua E P /\ typing_ctx E Q k (qtyp_qtyp P (typ_pair T1 T2)) U /\
    typing E Q e T2 /\ subqtype E S T1.
Proof.
  intros. remember (frame_pair_1 P e :: k) as c. induction H; inversion Heqc; subst; eauto.
  - exists Q, T1, T2. refine (conj _ (conj _ (conj _ _))); auto.
    eapply subqtype_refl_ctx. eapply typing_ctx_pair_1; eauto.
  - destruct IHtyping_ctx as [Q0 [T1 [T2 [? [? [? ?]]]]]]; auto.
    exists Q0, T1, T2; refine (conj _ (conj _ (conj _ _))); eauto using subqtype_trans.
Qed.

Lemma ctx_inv_pair_2 : forall E R P v k S U,
  typing_ctx E R (frame_pair_2 P v :: k) S U ->
  exists Q T1 T2, wf_qua E P /\ typing_ctx E Q k (qtyp_qtyp P (typ_pair T1 T2)) U /\
    value v /\ typing E Q v T1 /\ subqtype E S T2.
Proof.
  intros. remember (frame_pair_2 P v :: k) as c. induction H; inversion Heqc; subst; eauto.
  - exists Q, T1, T2. refine (conj _ (conj _ (conj _ (conj _ _)))); auto.
    eapply subqtype_refl_ctx. eapply typing_ctx_pair_2; eauto.
  - destruct IHtyping_ctx as [Q0 [T1 [T2 [? [? [? [? ?]]]]]]]; auto.
    exists Q0, T1, T2; refine (conj _ (conj _ (conj _ (conj _ _)))); eauto using subqtype_trans.
Qed.

Lemma ctx_inv_first : forall E R k S U,
  typing_ctx E R (frame_first :: k) S U ->
  exists Q P T1 T2, typing_ctx E Q k T1 U /\ subqtype E S (qtyp_qtyp P (typ_pair T1 T2)).
Proof.
  intros. remember (frame_first :: k) as c. induction H; inversion Heqc; subst; eauto.
  - exists Q, P, T1, T2. split; auto.
    eapply subqtype_refl_ctx. eapply typing_ctx_first; eauto.
  - destruct IHtyping_ctx as [Q0 [P [T1 [T2 [? ?]]]]]; auto.
    exists Q0, P, T1, T2; split; eauto using subqtype_trans.
Qed.

Lemma ctx_inv_second : forall E R k S U,
  typing_ctx E R (frame_second :: k) S U ->
  exists Q P T1 T2, typing_ctx E Q k T2 U /\ subqtype E S (qtyp_qtyp P (typ_pair T1 T2)).
Proof.
  intros. remember (frame_second :: k) as c. induction H; inversion Heqc; subst; eauto.
  - exists Q, P, T1, T2. split; auto.
    eapply subqtype_refl_ctx. eapply typing_ctx_second; eauto.
  - destruct IHtyping_ctx as [Q0 [P [T1 [T2 [? ?]]]]]; auto.
    exists Q0, P, T1, T2; split; eauto using subqtype_trans.
Qed.

Lemma ctx_inv_barrier : forall E R s k S U,
  typing_ctx E R (frame_barrier s :: k) S U ->
  exists Q s' T, typing_ctx E Q k T U /\ concretize Q = Some s' /\ s ≤ s' /\
    subqtype E S T.
Proof.
  intros. remember (frame_barrier s :: k) as c. induction H; inversion Heqc; subst; eauto.
  - exists Q, s0, T. refine (conj _ (conj _ (conj _ _))); auto.
    eapply subqtype_refl_ctx; eauto.
  - destruct IHtyping_ctx as [Q0 [s' [T0 [? [? [? ?]]]]]]; auto.
    exists Q0, s', T0; refine (conj _ (conj _ (conj _ _))); eauto using subqtype_trans.
Qed.

Lemma ctx_inv_upqual : forall E R P k S U,
  typing_ctx E R (frame_upqual P :: k) S U ->
  exists Q T, typing_ctx E Q k (qtyp_qtyp P T) U /\ subqtype E S (qtyp_qtyp P T).
Proof.
  intros. remember (frame_upqual P :: k) as c. induction H; inversion Heqc; subst; eauto.
  - exists Q, T. split; auto. eapply subqtype_refl_ctx; eauto.
  - destruct IHtyping_ctx as [Q0 [T0 [? ?]]]; auto.
    exists Q0, T0; split; eauto using subqtype_trans.
Qed.

Lemma ctx_inv_check : forall E R P k S U,
  typing_ctx E R (frame_check P :: k) S U ->
  exists Q P' T, wf_qua E P /\ typing_ctx E Q k (qtyp_qtyp P' T) U /\
    subqtype E S (qtyp_qtyp (qua_meet P' P) T).
Proof.
  intros. remember (frame_check P :: k) as c. induction H; inversion Heqc; subst; eauto.
  - exists Q, P0, T. refine (conj _ (conj _ _)); auto.
    eapply subqtype_refl_ctx. eapply typing_ctx_check; eauto.
  - destruct IHtyping_ctx as [Q0 [P' [T0 [? [? ?]]]]]; auto.
    exists Q0, P', T0; refine (conj _ (conj _ _)); eauto using subqtype_trans.
Qed.

Lemma ctx_inv_without : forall E R s k S U,
  typing_ctx E R (frame_without s :: k) S U ->
  exists Q T, typing_ctx E Q k T U /\ subqtype E S T.
Proof.
  intros. remember (frame_without s :: k) as c. induction H; inversion Heqc; subst; eauto.
  - destruct IHtyping_ctx as [Q0 [T0 [? ?]]]; auto.
    exists Q0, T0; split; eauto using subqtype_trans.
  - exists Q, T. split; auto. eapply subqtype_refl_ctx; eauto.
Qed.

Lemma ctx_inv_if0 : forall E R e2 e3 k S U,
  typing_ctx E R (frame_if0 e2 e3 :: k) S U ->
  exists Q Q' T, typing_ctx E Q k T U /\ typing E Q e2 T /\ typing E Q e3 T /\
    subqtype E S (qtyp_qtyp Q' typ_int).
Proof.
  intros. remember (frame_if0 e2 e3 :: k) as c. induction H; inversion Heqc; subst; eauto.
  - destruct IHtyping_ctx as [Q0 [Q' [T0 [? [? [? ?]]]]]]; auto.
    exists Q0, Q', T0; refine (conj _ (conj _ (conj _ _))); eauto using subqtype_trans.
  - exists R, Q, T. refine (conj _ (conj _ (conj _ _))); auto.
    eapply subqtype_refl_ctx. eapply typing_ctx_if0; eauto.
Qed.


(* ********************************************************************** *)
(** * Preservation helpers *)

Lemma value_retype_sub : forall E R v S T Q,
  value v -> typing E R v S -> subqtype E S T -> wf_qua E Q -> typing E Q v T.
Proof.
  intros. eapply value_retype; eauto using typing_sub, typing_wf_env.
Qed.

Lemma ctx_wf_eff : forall E Q c T U, typing_ctx E Q c T U -> wf_qua E Q.
Proof. intros. apply typing_ctx_regular in H. intuition. Qed.

Lemma ctx_wf_qtyp : forall E Q c T U, typing_ctx E Q c T U -> wf_qtyp E T.
Proof. intros. apply typing_ctx_regular in H. intuition. Qed.

Lemma ctx_wf_env : forall E Q c T U, typing_ctx E Q c T U -> wf_env E.
Proof. intros. apply typing_ctx_regular in H. intuition. Qed.

Lemma subqtype_wf_l : forall E S T, subqtype E S T -> wf_qtyp E S.
Proof. intros. apply subqtype_regular in H. intuition. Qed.

Lemma subqtype_wf_r : forall E S T, subqtype E S T -> wf_qtyp E T.
Proof. intros. apply subqtype_regular in H. intuition. Qed.

Lemma wf_qtyp_inv : forall E Q T, wf_qtyp E (qtyp_qtyp Q T) -> wf_qua E Q /\ wf_typ E T.
Proof. intros. inversion H; auto. Qed.

Lemma subqual_concrete_eff : forall E Q q,
  wf_env E -> wf_qua E Q -> concretize Q = Some q -> subqual E Q (abstractize q).
Proof. intros. unfold abstractize. apply subqual_concrete_le; auto. Qed.

Lemma ctx_barrier_intro : forall E Q Q' k T T' U t,
  typing_ctx E Q' k T' U -> subqual E Q Q' -> subqtype E T T' ->
  concretize Q = Some t ->
  typing_ctx E (abstractize t) (frame_barrier t :: k) T U.
Proof.
  intros. eapply typing_ctx_barrier with (Q := Q); eauto using ord_refl.
  eapply typing_ctx_sub; eauto. eapply typing_ctx_subqual; eauto.
Qed.

Lemma value_of_typing_int : forall E R Q z S,
  typing E R (exp_int Q z) S -> value (exp_int Q z).
Proof.
  intros. apply typing_regular in H. destruct H as [? [? [He ?]]].
  inversion He; subst. constructor; auto.
Qed.

Lemma value_of_expr_abs : forall E R Q V e S,
  typing E R (exp_abs Q V e) S -> value (exp_abs Q V e).
Proof.
  intros. apply typing_regular in H. destruct H as [? [? [He ?]]]. constructor; auto.
Qed.

Lemma value_of_expr_tabs : forall E R Q V e S,
  typing E R (exp_tabs Q V e) S -> value (exp_tabs Q V e).
Proof.
  intros. apply typing_regular in H. destruct H as [? [? [He ?]]]. constructor; auto.
Qed.

Lemma value_of_expr_qabs : forall E R Q V e S,
  typing E R (exp_qabs Q V e) S -> value (exp_qabs Q V e).
Proof.
  intros. apply typing_regular in H. destruct H as [? [? [He ?]]]. constructor; auto.
Qed.


(* ********************************************************************** *)
(** * Preservation: individual cases *)

Lemma pres_barrier : forall E R e s k S U,
  value e -> typing E R e S -> typing_ctx E R (frame_barrier s :: k) S U ->
  typing_state E 〈 e | k 〉 U.
Proof.
  intros. apply ctx_inv_barrier in H1. destruct H1 as [Q [s' [T [? [? [? ?]]]]]].
  apply typing_step with (Q := Q) (T := T); eauto. eapply value_retype_sub; eauto using ctx_wf_eff.
Qed.

Lemma pres_app_1 : forall E R e1 e2 k S U,
  typing E R (exp_app e1 e2) S -> typing_ctx E R k S U ->
  typing_state E 〈 e1 | frame_abs e2 :: k 〉 U.
Proof.
  intros. apply typing_inv_app in H. destruct H as [T1 [T2 [? [? ?]]]].
  apply typing_step with (Q := R) (T := qtyp_qtyp R (typ_arrow T1 T2)); eauto. eapply typing_ctx_abs; eauto. eapply typing_ctx_sub; eauto.
Qed.

Lemma pres_app_2 : forall E R v e2 k S U,
  value v -> typing E R v S -> typing_ctx E R (frame_abs e2 :: k) S U ->
  typing_state E 〈 e2 | frame_app v :: k 〉 U.
Proof.
  intros. apply ctx_inv_abs in H1. destruct H1 as [Q [T1 [T2 [? [? ?]]]]].
  apply typing_step with (Q := Q) (T := T1); eauto. eapply typing_ctx_app; eauto.
  eapply value_retype_sub; eauto using ctx_wf_eff.
Qed.

Lemma pres_tapp : forall E R e1 T k S U,
  typing E R (exp_tapp e1 T) S -> typing_ctx E R k S U ->
  typing_state E 〈 e1 | frame_tabs T :: k 〉 U.
Proof.
  intros. apply typing_inv_tapp in H. destruct H as [T1 [T2 [? [? ?]]]].
  pose proof (typing_wf_typ _ _ _ _ _ H) as Hwf. inversion Hwf; subst.
  apply typing_step with (Q := R) (T := qtyp_qtyp R (typ_all T1 T2)); eauto. eapply typing_ctx_tabs; eauto. eapply typing_ctx_sub; eauto.
Qed.

Lemma pres_qapp : forall E R e1 Q k S U,
  typing E R (exp_qapp e1 Q) S -> typing_ctx E R k S U ->
  typing_state E 〈 e1 | frame_qabs Q :: k 〉 U.
Proof.
  intros. apply typing_inv_qapp in H. destruct H as [Q1 [T [? [? [? ?]]]]].
  pose proof (typing_wf_typ _ _ _ _ _ H) as Hwf.
  apply typing_step with (Q := R) (T := qtyp_qtyp R (typ_qall Q1 T)).
  - eapply typing_sub. eapply typing_subqual; eauto.
    apply subqtype_qual_widen; eauto.
  - inversion Hwf; subst.
    eapply typing_ctx_qabs; eauto. eapply typing_ctx_sub; eauto.
Qed.

Lemma pres_let : forall E R e1 e2 k S U,
  typing E R (exp_let e1 e2) S -> typing_ctx E R k S U ->
  typing_state E 〈 e1 | frame_let e2 :: k 〉 U.
Proof.
  intros. apply typing_inv_let in H. destruct H as [L [T1 [? ?]]].
  apply typing_step with (Q := R) (T := T1); eauto. eapply typing_ctx_let; eauto.
Qed.

Lemma pres_inl : forall E R P e1 k S U,
  typing E R (exp_inl P e1) S -> typing_ctx E R k S U ->
  typing_state E 〈 e1 | frame_inl P :: k 〉 U.
Proof.
  intros. apply typing_inv_inl in H. destruct H as [T1 [T2 [? [? [? ?]]]]].
  apply typing_step with (Q := R) (T := T1); eauto. eapply typing_ctx_inl; eauto. eapply typing_ctx_sub; eauto.
Qed.

Lemma pres_inr : forall E R P e1 k S U,
  typing E R (exp_inr P e1) S -> typing_ctx E R k S U ->
  typing_state E 〈 e1 | frame_inr P :: k 〉 U.
Proof.
  intros. apply typing_inv_inr in H. destruct H as [T1 [T2 [? [? [? ?]]]]].
  apply typing_step with (Q := R) (T := T2); eauto. eapply typing_ctx_inr; eauto. eapply typing_ctx_sub; eauto.
Qed.

Lemma pres_case : forall E R e1 e2 e3 k S U,
  typing E R (exp_case e1 e2 e3) S -> typing_ctx E R k S U ->
  typing_state E 〈 e1 | frame_case e2 e3 :: k 〉 U.
Proof.
  intros. apply typing_inv_case in H. destruct H as [L [P [T1 [T2 [? [? ?]]]]]].
  apply typing_step with (Q := R) (T := qtyp_qtyp P (typ_sum T1 T2)); eauto. eapply typing_ctx_case; eauto using typing_wf_qual.
Qed.

Lemma pres_pair_1 : forall E R P e1 e2 k S U,
  typing E R (exp_pair P e1 e2) S -> typing_ctx E R k S U ->
  typing_state E 〈 e1 | frame_pair_1 P e2 :: k 〉 U.
Proof.
  intros. apply typing_inv_pair in H. destruct H as [T1 [T2 [? [? [? ?]]]]].
  apply typing_step with (Q := R) (T := T1); eauto. eapply typing_ctx_pair_1; eauto. eapply typing_ctx_sub; eauto.
Qed.

Lemma pres_pair_2 : forall E R P v e2 k S U,
  value v -> typing E R v S -> typing_ctx E R (frame_pair_1 P e2 :: k) S U ->
  typing_state E 〈 e2 | frame_pair_2 P v :: k 〉 U.
Proof.
  intros. apply ctx_inv_pair_1 in H1. destruct H1 as [Q [T1 [T2 [? [? [? ?]]]]]].
  apply typing_step with (Q := Q) (T := T2); eauto. eapply typing_ctx_pair_2; eauto.
  eapply value_retype_sub; eauto using ctx_wf_eff.
Qed.

Lemma pres_first : forall E R e1 k S U,
  typing E R (exp_first e1) S -> typing_ctx E R k S U ->
  typing_state E 〈 e1 | frame_first :: k 〉 U.
Proof.
  intros. apply typing_inv_first in H. destruct H as [P [T1 [T2 [? ?]]]].
  pose proof (typing_wf_typ _ _ _ _ _ H) as Hwf. inversion Hwf; subst.
  apply typing_step with (Q := R) (T := qtyp_qtyp P (typ_pair T1 T2)); eauto. eapply typing_ctx_first; eauto using typing_wf_qual.
  eapply typing_ctx_sub; eauto.
Qed.

Lemma pres_second : forall E R e1 k S U,
  typing E R (exp_second e1) S -> typing_ctx E R k S U ->
  typing_state E 〈 e1 | frame_second :: k 〉 U.
Proof.
  intros. apply typing_inv_second in H. destruct H as [P [T1 [T2 [? ?]]]].
  pose proof (typing_wf_typ _ _ _ _ _ H) as Hwf. inversion Hwf; subst.
  apply typing_step with (Q := R) (T := qtyp_qtyp P (typ_pair T1 T2)); eauto. eapply typing_ctx_second; eauto using typing_wf_qual.
  eapply typing_ctx_sub; eauto.
Qed.

Lemma pres_app_abs : forall E R Q V e1 e2 t k S U,
  value e2 -> concretize Q = Some t ->
  typing E R e2 S -> typing_ctx E R (frame_app (exp_abs Q V e1) :: k) S U ->
  typing_state E 〈 open_ee e1 e2 | frame_barrier t :: k 〉 U.
Proof.
  intros. apply ctx_inv_app in H2. destruct H2 as [Q' [T1 [T2 [Hk [Hv [Hf HS]]]]]].
  pose proof Hf as Hf'.
  apply typing_inv_abs in Hf. destruct Hf as [L [Tb [Hbody Hsub]]].
  apply subqtype_inv in Hsub. destruct Hsub as [HQQ' Harr].
  apply sub_inv_arrow in Harr. destruct Harr as [HT1V HTbT2].
  assert (Henv : wf_env E) by eauto using ctx_wf_env.
  assert (HwQ : wf_qua E Q) by (apply subqual_regular in HQQ'; intuition).
  assert (He2 : typing E (qua_base bot) e2 V).
  { eapply value_retype_sub; eauto using subqtype_trans, wf_qua. }
  apply typing_step with (Q := abstractize t) (T := Tb).
  - pick fresh x. rewrite (subst_ee_intro x); auto.
    eapply typing_subqual; [ | eapply subqual_concrete_eff; eauto].
    rewrite_env (nil ++ E). eapply typing_subst_ee; simpl_env; eauto.
  - eapply ctx_barrier_intro; eauto.
Qed.

Lemma pres_app_tabs : forall E R P T e1 V t k S U,
  concretize P = Some t ->
  typing E R (exp_tabs P T e1) S -> typing_ctx E R (frame_tabs V :: k) S U ->
  typing_state E 〈 open_te e1 V | frame_barrier t :: k 〉 U.
Proof.
  intros. apply ctx_inv_tabs in H1. destruct H1 as [Q [L [T1 [T2 [Hk [HV [Hwf HS]]]]]]].
  apply typing_inv_tabs in H0. destruct H0 as [L' [Tb [Hbody Hsub]]].
  assert (Hsub' := subqtype_trans _ _ _ _ Hsub HS).
  apply subqtype_inv in Hsub'. destruct Hsub' as [HPQ Hall].
  apply sub_inv_all in Hall. destruct Hall as [HT1T [L'' Hbsub]].
  assert (Henv : wf_env E) by eauto using ctx_wf_env.
  assert (HwP : wf_qua E P) by (apply subqual_regular in HPQ; intuition).
  apply typing_step with (Q := abstractize t) (T := open_tqt Tb V).
  - pick fresh X. rewrite (subst_te_intro X); auto. rewrite (subst_tqt_intro X); auto.
    eapply typing_subqual; [ | eapply subqual_concrete_eff; eauto].
    rewrite_env (map (subst_tb X V) nil ++ E). eapply typing_subst_tb; simpl_env; eauto.
    eapply sub_trans; eauto.
  - eapply ctx_barrier_intro; eauto.
    pick fresh X. rewrite (subst_tqt_intro X Tb); auto. rewrite (subst_tqt_intro X T2); auto.
    rewrite_env (map (subst_tb X V) nil ++ E). eapply subqtype_subst_tb; simpl_env; eauto.
Qed.

Lemma pres_app_qabs : forall E R P Q e1 R' t k S U,
  concretize P = Some t ->
  typing E R (exp_qabs P Q e1) S -> typing_ctx E R (frame_qabs R' :: k) S U ->
  typing_state E 〈 open_qe e1 R' | frame_barrier t :: k 〉 U.
Proof.
  intros. apply ctx_inv_qabs in H1. destruct H1 as [Q0 [L [R0 [T2 [Hk [HR' [Hwf HS]]]]]]].
  apply typing_inv_qabs in H0. destruct H0 as [L' [Tb [HwP [Hbody Hsub]]]].
  assert (Hsub' := subqtype_trans _ _ _ _ Hsub HS).
  apply subqtype_inv in Hsub'. destruct Hsub' as [HPQ Hall].
  apply sub_inv_qall in Hall. destruct Hall as [HR0Q [L'' Hbsub]].
  assert (Henv : wf_env E) by eauto using ctx_wf_env.
  apply typing_step with (Q := abstractize t) (T := open_qqt Tb R').
  - pick fresh X. rewrite (subst_qe_intro X); auto. rewrite (subst_qqt_intro X); auto.
    eapply typing_subqual; [ | eapply subqual_concrete_eff; eauto].
    rewrite <- (subst_qq_fresh X R' P); auto.
    rewrite_env (map (subst_qb X R') nil ++ E). eapply typing_subst_qb; simpl_env; eauto.
    eapply subqual_trans; eauto.
  - eapply ctx_barrier_intro; eauto.
    pick fresh X. rewrite (subst_qqt_intro X Tb); auto. rewrite (subst_qqt_intro X T2); auto.
    rewrite_env (map (subst_qb X R') nil ++ E). eapply subqtype_subst_qb; simpl_env; eauto.
Qed.

Lemma pres_let_value : forall E R v1 e2 k S U,
  value v1 -> typing E R v1 S -> typing_ctx E R (frame_let e2 :: k) S U ->
  typing_state E 〈 open_ee e2 v1 | k 〉 U.
Proof.
  intros. apply ctx_inv_let in H1. destruct H1 as [Q [L [T1 [T2 [Hk [Hb HS]]]]]].
  assert (Henv : wf_env E) by eauto using ctx_wf_env.
  apply typing_step with (Q := Q) (T := T2); auto.
  pick fresh x. rewrite (subst_ee_intro x); auto.
  rewrite_env (nil ++ E). eapply typing_subst_ee; simpl_env; eauto.
  eapply value_retype_sub; eauto using wf_qua.
Qed.

Lemma pres_case_inl : forall E R P v1 e2 e3 k S U,
  value v1 -> typing E R (exp_inl P v1) S ->
  typing_ctx E R (frame_case e2 e3 :: k) S U ->
  typing_state E 〈 open_ee e2 v1 | k 〉 U.
Proof.
  intros. apply ctx_inv_case in H1. destruct H1 as [Q [L [P' [T1 [T2 [T [Hk [Hb1 [Hb2 HS]]]]]]]]].
  apply typing_inv_inl in H0. destruct H0 as [T1' [T2' [Hv [? [? Hsub]]]]].
  assert (Hsub' := subqtype_trans _ _ _ _ Hsub HS).
  apply subqtype_inv in Hsub'. destruct Hsub' as [_ Hsum].
  apply sub_inv_sum in Hsum. destruct Hsum as [HT1 HT2].
  assert (Henv : wf_env E) by eauto using ctx_wf_env.
  apply typing_step with (Q := Q) (T := T); auto.
  pick fresh x. rewrite (subst_ee_intro x); auto.
  rewrite_env (nil ++ E). eapply typing_subst_ee; simpl_env; eauto.
  eapply value_retype_sub; eauto using wf_qua.
Qed.

Lemma pres_case_inr : forall E R P v1 e2 e3 k S U,
  value v1 -> typing E R (exp_inr P v1) S ->
  typing_ctx E R (frame_case e2 e3 :: k) S U ->
  typing_state E 〈 open_ee e3 v1 | k 〉 U.
Proof.
  intros. apply ctx_inv_case in H1. destruct H1 as [Q [L [P' [T1 [T2 [T [Hk [Hb1 [Hb2 HS]]]]]]]]].
  apply typing_inv_inr in H0. destruct H0 as [T1' [T2' [Hv [? [? Hsub]]]]].
  assert (Hsub' := subqtype_trans _ _ _ _ Hsub HS).
  apply subqtype_inv in Hsub'. destruct Hsub' as [_ Hsum].
  apply sub_inv_sum in Hsum. destruct Hsum as [HT1 HT2].
  assert (Henv : wf_env E) by eauto using ctx_wf_env.
  apply typing_step with (Q := Q) (T := T); auto.
  pick fresh x. rewrite (subst_ee_intro x); auto.
  rewrite_env (nil ++ E). eapply typing_subst_ee; simpl_env; eauto.
  eapply value_retype_sub; eauto using wf_qua.
Qed.

Lemma pres_first_pair : forall E R P v1 v2 k S U,
  value v1 -> typing E R (exp_pair P v1 v2) S ->
  typing_ctx E R (frame_first :: k) S U ->
  typing_state E 〈 v1 | k 〉 U.
Proof.
  intros. apply ctx_inv_first in H1. destruct H1 as [Q [P' [T1 [T2 [Hk HS]]]]].
  apply typing_inv_pair in H0. destruct H0 as [T1' [T2' [Hv1 [Hv2 [? Hsub]]]]].
  assert (Hsub' := subqtype_trans _ _ _ _ Hsub HS).
  apply subqtype_inv in Hsub'. destruct Hsub' as [_ Hp].
  apply sub_inv_pair in Hp. destruct Hp as [HT1 HT2].
  apply typing_step with (Q := Q) (T := T1); auto.
  eapply value_retype_sub; eauto using ctx_wf_eff.
Qed.

Lemma pres_second_pair : forall E R P v1 v2 k S U,
  value v2 -> typing E R (exp_pair P v1 v2) S ->
  typing_ctx E R (frame_second :: k) S U ->
  typing_state E 〈 v2 | k 〉 U.
Proof.
  intros. apply ctx_inv_second in H1. destruct H1 as [Q [P' [T1 [T2 [Hk HS]]]]].
  apply typing_inv_pair in H0. destruct H0 as [T1' [T2' [Hv1 [Hv2 [? Hsub]]]]].
  assert (Hsub' := subqtype_trans _ _ _ _ Hsub HS).
  apply subqtype_inv in Hsub'. destruct Hsub' as [_ Hp].
  apply sub_inv_pair in Hp. destruct Hp as [HT1 HT2].
  apply typing_step with (Q := Q) (T := T2); auto.
  eapply value_retype_sub; eauto using ctx_wf_eff.
Qed.

Lemma pres_make_inl : forall E R P v1 k S U,
  value v1 -> typing E R v1 S -> typing_ctx E R (frame_inl P :: k) S U ->
  typing_state E 〈 exp_inl P v1 | k 〉 U.
Proof.
  intros. apply ctx_inv_inl in H1. destruct H1 as [Q [T1 [T2 [Hk HS]]]].
  pose proof (ctx_wf_qtyp _ _ _ _ _ Hk) as Hw. inversion Hw; subst.
  match goal with H : wf_typ _ (typ_sum _ _) |- _ => inversion H; subst end.
  apply typing_step with (Q := Q) (T := qtyp_qtyp P (typ_sum T1 T2)); auto.
  apply typing_inl; auto. eapply value_retype_sub; eauto using ctx_wf_eff.
Qed.

Lemma pres_make_inr : forall E R P v1 k S U,
  value v1 -> typing E R v1 S -> typing_ctx E R (frame_inr P :: k) S U ->
  typing_state E 〈 exp_inr P v1 | k 〉 U.
Proof.
  intros. apply ctx_inv_inr in H1. destruct H1 as [Q [T1 [T2 [Hk HS]]]].
  pose proof (ctx_wf_qtyp _ _ _ _ _ Hk) as Hw. inversion Hw; subst.
  match goal with H : wf_typ _ (typ_sum _ _) |- _ => inversion H; subst end.
  apply typing_step with (Q := Q) (T := qtyp_qtyp P (typ_sum T1 T2)); auto.
  apply typing_inr; auto. eapply value_retype_sub; eauto using ctx_wf_eff.
Qed.

Lemma pres_make_pair : forall E R P v1 v2 k S U,
  value v2 -> typing E R v2 S -> typing_ctx E R (frame_pair_2 P v1 :: k) S U ->
  typing_state E 〈 exp_pair P v1 v2 | k 〉 U.
Proof.
  intros. apply ctx_inv_pair_2 in H1. destruct H1 as [Q [T1 [T2 [HP [Hk [Hv1 [Ht1 HS]]]]]]].
  apply typing_step with (Q := Q) (T := qtyp_qtyp P (typ_pair T1 T2)); auto.
  apply typing_pair; auto. eapply value_retype_sub; eauto using ctx_wf_eff.
Qed.

Lemma pres_upqual_1 : forall E R P e1 k S U,
  typing E R (exp_upqual P e1) S -> typing_ctx E R k S U ->
  typing_state E 〈 e1 | frame_upqual P :: k 〉 U.
Proof.
  intros. apply typing_inv_upqual in H. destruct H as [Q [T [He [HQP HS]]]].
  apply typing_step with (Q := R) (T := qtyp_qtyp Q T); auto.
  eapply typing_ctx_sub. apply typing_ctx_upqual. eapply typing_ctx_sub; eauto.
  apply subqtype_qual_widen; eauto using typing_wf_typ.
Qed.

Lemma pres_check_1 : forall E R P e1 k S U,
  typing E R (exp_check P e1) S -> typing_ctx E R k S U ->
  typing_state E 〈 e1 | frame_check P :: k 〉 U.
Proof.
  intros. apply typing_inv_check in H. destruct H as [Q [T [He [HQP HS]]]].
  assert (Henv : wf_env E) by eauto using typing_wf_env.
  assert (HwQ : wf_qua E Q) by eauto using typing_wf_qual.
  assert (HwP : wf_qua E P) by (apply subqual_regular in HQP; intuition).
  apply typing_step with (Q := R) (T := qtyp_qtyp Q T); auto.
  eapply typing_ctx_sub. apply typing_ctx_check; auto. eapply typing_ctx_sub; eauto.
  apply subqtype_qual_widen; eauto using typing_wf_typ.
  apply subqual_meet_intro; auto using subqual_refl.
Qed.

Lemma pres_without : forall E R Q e1 t k S U,
  concretize Q = Some t ->
  typing E R (exp_without Q e1) S -> typing_ctx E R k S U ->
  typing_state E 〈 e1 | frame_without t :: k 〉 U.
Proof.
  intros. apply typing_inv_without in H0. destruct H0 as [R' [Q0 [T [He [HR'R [HR'Q HS]]]]]].
  assert (Henv : wf_env E) by eauto using typing_wf_env.
  apply typing_step with (Q := qua_meet (abstractize (negate t)) R) (T := S).
  - eapply typing_sub; eauto. eapply typing_subqual; eauto.
    apply subqual_meet_intro; auto.
    eapply subqual_trans; eauto.
    unfold abstractize. apply subqual_concrete_le; auto.
    + apply subqual_regular in HR'Q; intuition.
    + simpl. rewrite H. auto.
  - apply typing_ctx_without; auto.
Qed.

Lemma pres_elim_without : forall E R e s k S U,
  value e -> typing E R e S -> typing_ctx E R (frame_without s :: k) S U ->
  typing_state E 〈 e | k 〉 U.
Proof.
  intros. apply ctx_inv_without in H1. destruct H1 as [Q [T [Hk HS]]].
  apply typing_step with (Q := Q) (T := T); auto.
  eapply value_retype_sub; eauto using ctx_wf_eff.
Qed.

Lemma pres_do : forall E R b k S U,
  typing E R (exp_do b) S -> typing_ctx E R k S U ->
  typing_state E 〈 exp_int (qua_base bot) 42 | k 〉 U.
Proof.
  intros. apply typing_inv_do in H. destruct H as [Hb HS].
  assert (Henv : wf_env E) by eauto using ctx_wf_env.
  apply typing_step with (Q := R) (T := S); auto.
  eapply typing_sub; eauto. eapply typing_subqual.
  - apply typing_int; [assumption | apply wf_qua_base].
  - apply subqual_bot; eauto using ctx_wf_eff.
Qed.

Lemma pres_if0 : forall E R e1 e2 e3 k S U,
  typing E R (exp_if0 e1 e2 e3) S -> typing_ctx E R k S U ->
  typing_state E 〈 e1 | frame_if0 e2 e3 :: k 〉 U.
Proof.
  intros. apply typing_inv_if0 in H. destruct H as [Q [He1 [He2 He3]]].
  apply typing_step with (Q := R) (T := qtyp_qtyp Q typ_int); auto.
  apply typing_ctx_if0 with (T := S); eauto using typing_wf_qual.
Qed.

Lemma pres_if0_branch : forall E R v e2 e3 k S U,
  typing E R v S -> typing_ctx E R (frame_if0 e2 e3 :: k) S U ->
  typing_state E 〈 e2 | k 〉 U /\ typing_state E 〈 e3 | k 〉 U.
Proof.
  intros. apply ctx_inv_if0 in H0. destruct H0 as [Q [Q' [T [Hk [He2 [He3 HS]]]]]].
  split; eapply typing_step; eauto.
Qed.

Lemma pres_check_val : forall E R v P k S U,
  value v -> typing E R v S -> typing_ctx E R (frame_check P :: k) S U ->
  typing_state E 〈 v | k 〉 U.
Proof.
  intros. apply ctx_inv_check in H1. destruct H1 as [Q [P' [T [HP [Hk HS]]]]].
  assert (Henv : wf_env E) by eauto using ctx_wf_env.
  pose proof (ctx_wf_qtyp _ _ _ _ _ Hk) as Hw. apply wf_qtyp_inv in Hw. destruct Hw.
  apply typing_step with (Q := Q) (T := qtyp_qtyp P' T); auto.
  eapply value_retype_sub; eauto using ctx_wf_eff.
  eapply subqtype_trans; eauto.
  apply subqtype_qual_widen; auto.
  apply subqual_meet_eliml; auto using subqual_refl.
Qed.

Lemma qual_of_inl : forall E R Q v S, typing E R (exp_inl Q v) S -> qual Q.
Proof.
  intros. apply typing_regular in H. destruct H as [? [? [He ?]]]. inversion He; auto.
Qed.
Lemma qual_of_inr : forall E R Q v S, typing E R (exp_inr Q v) S -> qual Q.
Proof.
  intros. apply typing_regular in H. destruct H as [? [? [He ?]]]. inversion He; auto.
Qed.
Lemma qual_of_pair : forall E R Q v1 v2 S, typing E R (exp_pair Q v1 v2) S -> qual Q.
Proof.
  intros. apply typing_regular in H. destruct H as [? [? [He ?]]]. inversion He; auto.
Qed.

Ltac upq_start :=
  match goal with
  | Hc : typing_ctx _ _ (frame_upqual _ :: _) _ _ |- _ =>
      apply ctx_inv_upqual in Hc; destruct Hc as [Q' [T [Hk HS]]]
  end;
  match goal with
  | Hk : typing_ctx ?E _ _ _ _ |- _ =>
      assert (Henv : wf_env E) by eauto using ctx_wf_env;
      pose proof (ctx_wf_qtyp _ _ _ _ _ Hk) as Hw; apply wf_qtyp_inv in Hw;
      destruct Hw as [HwP HwT];
      pose proof (ctx_wf_eff _ _ _ _ _ Hk) as HwQ'
  end.

Lemma pres_upqual_int : forall E R P Q z k S U,
  typing E R (exp_int Q z) S -> typing_ctx E R (frame_upqual P :: k) S U ->
  typing_state E 〈 exp_int P z | k 〉 U.
Proof.
  intros. upq_start.
  apply typing_inv_int in H.
  assert (Hs := subqtype_trans _ _ _ _ H HS). apply subqtype_inv in Hs. destruct Hs as [_ HT].
  apply typing_step with (Q := Q') (T := qtyp_qtyp P T); auto.
  eapply typing_sub.
  - eapply typing_subqual; [apply typing_int; auto | apply subqual_bot; auto].
  - apply sub_qtyp_qtyp; auto using subqual_refl.
Qed.

Lemma pres_upqual_abs : forall E R P Q cP cQ V e1 k S U,
  concretize P = Some cP -> concretize Q = Some cQ -> cQ ≤ cP ->
  typing E R (exp_abs Q V e1) S -> typing_ctx E R (frame_upqual P :: k) S U ->
  typing_state E 〈 exp_abs P V e1 | k 〉 U.
Proof.
  intros. upq_start.
  apply typing_inv_abs in H2. destruct H2 as [L [Tb [Hb Hsub]]].
  assert (HwQ : wf_qua E Q) by (apply subqtype_wf_l in Hsub; apply wf_qtyp_inv in Hsub; intuition).
  assert (HQP : subqual E Q P) by (eapply subqual_concrete; eauto).
  assert (Hs := subqtype_trans _ _ _ _ Hsub HS). apply subqtype_inv in Hs. destruct Hs as [_ HT].
  apply typing_step with (Q := Q') (T := qtyp_qtyp P T); auto.
  eapply typing_sub.
  - eapply typing_subqual; [ | apply subqual_bot; auto].
    apply typing_abs with (L := L `union` dom E). intros x Hx.
    eapply typing_subqual; eauto.
    apply subqual_weaken_head with (F := x ~ bind_typ V); auto.
    apply (typing_wf_env _ _ _ _ (Hb x ltac:(auto))).
  - apply sub_qtyp_qtyp; auto using subqual_refl.
Qed.

Lemma pres_upqual_tabs : forall E R P Q cP cQ V e1 k S U,
  concretize P = Some cP -> concretize Q = Some cQ -> cQ ≤ cP ->
  typing E R (exp_tabs Q V e1) S -> typing_ctx E R (frame_upqual P :: k) S U ->
  typing_state E 〈 exp_tabs P V e1 | k 〉 U.
Proof.
  intros. upq_start.
  apply typing_inv_tabs in H2. destruct H2 as [L [Tb [Hb Hsub]]].
  assert (HwQ : wf_qua E Q) by (apply subqtype_wf_l in Hsub; apply wf_qtyp_inv in Hsub; intuition).
  assert (HQP : subqual E Q P) by (eapply subqual_concrete; eauto).
  assert (Hs := subqtype_trans _ _ _ _ Hsub HS). apply subqtype_inv in Hs. destruct Hs as [_ HT].
  apply typing_step with (Q := Q') (T := qtyp_qtyp P T); auto.
  eapply typing_sub.
  - eapply typing_subqual; [ | apply subqual_bot; auto].
    apply typing_tabs with (L := L `union` dom E). intros X HX.
    eapply typing_subqual; eauto.
    apply subqual_weaken_head with (F := X ~ bind_sub V); auto.
    apply (typing_wf_env _ _ _ _ (Hb X ltac:(auto))).
  - apply sub_qtyp_qtyp; auto using subqual_refl.
Qed.

Lemma pres_upqual_qabs : forall E R P Q cP cQ V e1 k S U,
  concretize P = Some cP -> concretize Q = Some cQ -> cQ ≤ cP ->
  typing E R (exp_qabs Q V e1) S -> typing_ctx E R (frame_upqual P :: k) S U ->
  typing_state E 〈 exp_qabs P V e1 | k 〉 U.
Proof.
  intros. upq_start.
  apply typing_inv_qabs in H2. destruct H2 as [L [Tb [HwQ [Hb Hsub]]]].
  assert (HQP : subqual E Q P) by (eapply subqual_concrete; eauto).
  assert (Hs := subqtype_trans _ _ _ _ Hsub HS). apply subqtype_inv in Hs. destruct Hs as [_ HT].
  apply typing_step with (Q := Q') (T := qtyp_qtyp P T); auto.
  eapply typing_sub.
  - eapply typing_subqual; [ | apply subqual_bot; auto].
    apply typing_qabs with (L := L `union` dom E); auto. intros X HX.
    eapply typing_subqual; eauto.
    apply subqual_weaken_head with (F := X ~ bind_qua V); auto.
    apply (typing_wf_env _ _ _ _ (Hb X ltac:(auto))).
  - apply sub_qtyp_qtyp; auto using subqual_refl.
Qed.

Lemma pres_upqual_inl : forall E R P Q v1 k S U,
  value v1 ->
  typing E R (exp_inl Q v1) S -> typing_ctx E R (frame_upqual P :: k) S U ->
  typing_state E 〈 exp_inl P v1 | k 〉 U.
Proof.
  intros. upq_start.
  apply typing_inv_inl in H0. destruct H0 as [T1 [T2 [Hv [HT2 [_ Hsub]]]]].
  assert (Hs := subqtype_trans _ _ _ _ Hsub HS). apply subqtype_inv in Hs. destruct Hs as [_ HT].
  apply typing_step with (Q := Q') (T := qtyp_qtyp P T); auto.
  eapply typing_sub.
  - apply typing_inl; eauto. eapply value_retype; eauto.
  - apply sub_qtyp_qtyp; eauto using subqual_refl.
Qed.

Lemma pres_upqual_inr : forall E R P Q v1 k S U,
  value v1 ->
  typing E R (exp_inr Q v1) S -> typing_ctx E R (frame_upqual P :: k) S U ->
  typing_state E 〈 exp_inr P v1 | k 〉 U.
Proof.
  intros. upq_start.
  apply typing_inv_inr in H0. destruct H0 as [T1 [T2 [Hv [HT1 [_ Hsub]]]]].
  assert (Hs := subqtype_trans _ _ _ _ Hsub HS). apply subqtype_inv in Hs. destruct Hs as [_ HT].
  apply typing_step with (Q := Q') (T := qtyp_qtyp P T); auto.
  eapply typing_sub.
  - apply typing_inr; eauto. eapply value_retype; eauto.
  - apply sub_qtyp_qtyp; eauto using subqual_refl.
Qed.

Lemma pres_upqual_pair : forall E R P Q v1 v2 k S U,
  value v1 -> value v2 ->
  typing E R (exp_pair Q v1 v2) S -> typing_ctx E R (frame_upqual P :: k) S U ->
  typing_state E 〈 exp_pair P v1 v2 | k 〉 U.
Proof.
  intros. upq_start.
  apply typing_inv_pair in H1. destruct H1 as [T1 [T2 [Hv1 [Hv2 [_ Hsub]]]]].
  assert (Hs := subqtype_trans _ _ _ _ Hsub HS). apply subqtype_inv in Hs. destruct Hs as [_ HT].
  apply typing_step with (Q := Q') (T := qtyp_qtyp P T); auto.
  eapply typing_sub.
  - apply typing_pair; eauto; eapply value_retype; eauto.
  - apply sub_qtyp_qtyp; eauto using subqual_refl.
Qed.


Theorem preservation : forall E s s' U,
  typing_state E s U ->
  s --> s' ->
  typing_state E s' U.
Proof.
  intros E s s' U Hs Hstep.
  inversion Hs as [E0 R e c S U0 Hty Hctx]; subst.
  inversion Hstep; subst.
  - eapply pres_barrier; eauto.
  - eapply pres_app_1; eauto.
  - eapply pres_app_2; eauto.
  - eapply pres_tapp; eauto.
  - eapply pres_qapp; eauto.
  - eapply pres_let; eauto.
  - eapply pres_inl; eauto.
  - eapply pres_inr; eauto.
  - eapply pres_case; eauto.
  - eapply pres_pair_1; eauto.
  - eapply pres_pair_2; eauto.
  - eapply pres_first; eauto.
  - eapply pres_second; eauto.
  - eapply pres_app_abs; eauto.
  - eapply pres_app_tabs; eauto.
  - eapply pres_app_qabs; eauto.
  - eapply pres_let_value; eauto.
  - eapply pres_case_inl; eauto.
  - eapply pres_case_inr; eauto.
  - eapply pres_first_pair; eauto.
  - eapply pres_second_pair; eauto.
  - eapply pres_make_inl; eauto.
  - eapply pres_make_inr; eauto.
  - eapply pres_make_pair; eauto.
  - eapply pres_upqual_1; eauto.
  - eapply pres_upqual_int; eauto.
  - eapply pres_upqual_abs; eauto.
  - eapply pres_upqual_tabs; eauto.
  - eapply pres_upqual_qabs; eauto.
  - eapply pres_upqual_inl; eauto.
  - eapply pres_upqual_inr; eauto.
  - eapply pres_upqual_pair; eauto.
  - eapply pres_check_1; eauto.
  - eapply pres_check_val; eauto using value_of_typing_int.
  - eapply pres_check_val; eauto using value_of_expr_abs.
  - eapply pres_check_val; eauto using value_of_expr_tabs.
  - eapply pres_check_val; eauto using value_of_expr_qabs.
  - eapply pres_check_val; eauto. constructor; eauto using qual_of_inl.
  - eapply pres_check_val; eauto. constructor; eauto using qual_of_inr.
  - eapply pres_check_val; eauto. constructor; eauto using qual_of_pair.
  - eapply pres_without; eauto.
  - eapply pres_elim_without; eauto.
  - eapply pres_do; eauto.
  - eapply pres_if0; eauto.
  - destruct (pres_if0_branch _ _ _ _ _ _ _ _ Hty Hctx); auto.
  - destruct (pres_if0_branch _ _ _ _ _ _ _ _ Hty Hctx); auto.
Qed.


(* ********************************************************************** *)
(** * Progress helpers *)

Lemma subqual_sound_empty : forall A Bq a b,
  subqual empty A Bq -> concretize A = Some a -> concretize Bq = Some b -> a ≤ b.
Proof.
  intros. destruct (subqual_sound _ _ _ H eq_refl) as [a' [b' [? [? ?]]]].
  congruence.
Qed.

Lemma bc_lemma : forall E Q k T U, typing_ctx E Q k T U -> E = empty ->
  forall q t, concretize Q = Some q -> t ≤ q -> barrier_compatible k t.
Proof.
  induction 1; intros HE q0 t0 Hq Ht; subst;
    try solve [apply barrier_compatible_other; eauto; intros; discriminate].
  - apply barrier_compatible_done.
  - (* barrier *)
    unfold abstractize in Hq. simpl in Hq. inversion Hq; subst.
    apply barrier_compatible_frame; auto.
    eapply IHtyping_ctx; eauto. eapply ord_trans; eauto.
  - (* sub *) eauto.
  - (* subqual *)
    destruct (subqual_sound _ _ _ H0 eq_refl) as [r [q' [Hr [Hq' Hle]]]].
    rewrite Hq in Hr. inversion Hr; subst.
    eapply IHtyping_ctx; eauto. eapply ord_trans; eauto.
  - (* without *)
    unfold abstractize in Hq. simpl in Hq.
    destruct (concretize Q) as [q1|] eqn:HQ; try discriminate.
    inversion Hq; subst.
    apply meet_is_glb in Ht; auto. destruct Ht.
    apply barrier_compatible_without; eauto.
Qed.

Lemma subqtype_head_contra : forall E P A Q B,
  subqtype E (qtyp_qtyp P A) (qtyp_qtyp Q B) -> sub E A B.
Proof. intros. inversion H; auto. Qed.

Ltac sub_contra :=
  match goal with
  | H : sub _ ?A ?B |- _ =>
      solve [inversion H]
  end.

Lemma canon_arrow : forall E R v S Q T1 T2,
  value v -> typing E R v S -> subqtype E S (qtyp_qtyp Q (typ_arrow T1 T2)) ->
  exists P V e1, v = exp_abs P V e1.
Proof.
  intros. inversion H; subst; eauto.
  - apply typing_inv_int in H0. pose proof (subqtype_trans _ _ _ _ H0 H1) as Hs.
    apply subqtype_head_contra in Hs. sub_contra.
  - apply typing_inv_tabs in H0. destruct H0 as [L [Tb [_ Hs0]]].
    pose proof (subqtype_trans _ _ _ _ Hs0 H1) as Hs. apply subqtype_head_contra in Hs. sub_contra.
  - apply typing_inv_qabs in H0. destruct H0 as [L [Tb [_ [_ Hs0]]]].
    pose proof (subqtype_trans _ _ _ _ Hs0 H1) as Hs. apply subqtype_head_contra in Hs. sub_contra.
  - apply typing_inv_inl in H0. destruct H0 as [T1' [T2' [_ [_ [_ Hs0]]]]].
    pose proof (subqtype_trans _ _ _ _ Hs0 H1) as Hs. apply subqtype_head_contra in Hs. sub_contra.
  - apply typing_inv_inr in H0. destruct H0 as [T1' [T2' [_ [_ [_ Hs0]]]]].
    pose proof (subqtype_trans _ _ _ _ Hs0 H1) as Hs. apply subqtype_head_contra in Hs. sub_contra.
  - apply typing_inv_pair in H0. destruct H0 as [T1' [T2' [_ [_ [_ Hs0]]]]].
    pose proof (subqtype_trans _ _ _ _ Hs0 H1) as Hs. apply subqtype_head_contra in Hs. sub_contra.
Qed.

Ltac canon_tac :=
  match goal with
  | H0 : typing _ _ ?v _, H1 : subqtype _ _ _ |- _ =>
    let Hs := fresh "Hs" in let Hs0 := fresh "Hs0" in
    first
    [ apply typing_inv_int in H0;
      pose proof (subqtype_trans _ _ _ _ H0 H1) as Hs
    | apply typing_inv_abs in H0; destruct H0 as [? [? [_ Hs0]]];
      pose proof (subqtype_trans _ _ _ _ Hs0 H1) as Hs
    | apply typing_inv_tabs in H0; destruct H0 as [? [? [_ Hs0]]];
      pose proof (subqtype_trans _ _ _ _ Hs0 H1) as Hs
    | apply typing_inv_qabs in H0; destruct H0 as [? [? [_ [_ Hs0]]]];
      pose proof (subqtype_trans _ _ _ _ Hs0 H1) as Hs
    | apply typing_inv_inl in H0; destruct H0 as [? [? [_ [_ [_ Hs0]]]]];
      pose proof (subqtype_trans _ _ _ _ Hs0 H1) as Hs
    | apply typing_inv_inr in H0; destruct H0 as [? [? [_ [_ [_ Hs0]]]]];
      pose proof (subqtype_trans _ _ _ _ Hs0 H1) as Hs
    | apply typing_inv_pair in H0; destruct H0 as [? [? [_ [_ [_ Hs0]]]]];
      pose proof (subqtype_trans _ _ _ _ Hs0 H1) as Hs ];
    apply subqtype_head_contra in Hs; sub_contra
  end.

Lemma canon_all : forall E R v S Q T1 T2,
  value v -> typing E R v S -> subqtype E S (qtyp_qtyp Q (typ_all T1 T2)) ->
  exists P V e1, v = exp_tabs P V e1.
Proof. intros. inversion H; subst; eauto; canon_tac. Qed.

Lemma canon_qall : forall E R v S Q T1 T2,
  value v -> typing E R v S -> subqtype E S (qtyp_qtyp Q (typ_qall T1 T2)) ->
  exists P V e1, v = exp_qabs P V e1.
Proof. intros. inversion H; subst; eauto; canon_tac. Qed.

Lemma canon_sum : forall E R v S Q T1 T2,
  value v -> typing E R v S -> subqtype E S (qtyp_qtyp Q (typ_sum T1 T2)) ->
  exists P v1, value v1 /\ (v = exp_inl P v1 \/ v = exp_inr P v1).
Proof. intros. inversion H; subst; eauto; canon_tac. Qed.

Lemma canon_pair : forall E R v S Q T1 T2,
  value v -> typing E R v S -> subqtype E S (qtyp_qtyp Q (typ_pair T1 T2)) ->
  exists P v1 v2, value v1 /\ value v2 /\ v = exp_pair P v1 v2.
Proof. intros. inversion H; subst; eauto 7; canon_tac. Qed.

Lemma canon_int : forall E R v S Q,
  value v -> typing E R v S -> subqtype E S (qtyp_qtyp Q typ_int) ->
  exists P z, v = exp_int P z.
Proof. intros. inversion H; subst; eauto; canon_tac. Qed.

Lemma empty_concrete_of_subqual_l : forall A B0,
  subqual empty A B0 -> exists a, concretize A = Some a.
Proof.
  intros. apply subqual_regular in H. destruct H as [_ [H _]].
  apply wf_qua_empty_concrete; auto.
Qed.

Lemma empty_concrete_of_subqual_r : forall A B0,
  subqual empty A B0 -> exists b, concretize B0 = Some b.
Proof.
  intros. apply subqual_regular in H. destruct H as [_ [_ H]].
  apply wf_qua_empty_concrete; auto.
Qed.

Lemma bc_of_subqual : forall Q k T U P t,
  typing_ctx empty Q k T U -> subqual empty P Q -> concretize P = Some t ->
  barrier_compatible k t.
Proof.
  intros. destruct (empty_concrete_of_subqual_r _ _ H0) as [q Hq].
  eapply bc_lemma; eauto. eapply subqual_sound_empty; eauto.
Qed.

Ltac not_val_form :=
  match goal with
  | H : forall P v1, ?v <> exp_inl P v1 |- _ => solve [exfalso; eapply H; eauto]
  | H : forall P v1, ?v <> exp_inr P v1 |- _ => solve [exfalso; eapply H; eauto]
  | H : forall P v1 v2, ?v <> exp_pair P v1 v2 |- _ => solve [exfalso; eapply H; eauto]
  end.

Lemma progress_val : forall R v S f k U,
  value v ->
  (forall P v1, v <> exp_inl P v1) -> (forall P v1, v <> exp_inr P v1) ->
  (forall P v1 v2, v <> exp_pair P v1 v2) ->
  typing empty R v S -> typing_ctx empty R (f :: k) S U ->
  exists s', 〈 v | f :: k 〉 --> s'.
Proof.
  intros R v S f k U Hv Hnl Hnr Hnp Hty Hctx.
  destruct f.
  - (* abs *) eexists; apply step_app_2; auto.
  - (* app *)
    apply ctx_inv_app in Hctx. destruct Hctx as [Q' [T1 [T2 [Hk [Hvf [Htf HS]]]]]].
    destruct (canon_arrow _ _ _ _ _ _ _ Hvf Htf (subqtype_refl_of _ _ _ _ Htf))
      as [P [V [e1 ->]]].
    apply typing_inv_abs in Htf. destruct Htf as [L [Tb [_ Hsub]]].
    apply subqtype_inv in Hsub. destruct Hsub as [HPQ _].
    destruct (empty_concrete_of_subqual_l _ _ HPQ) as [t Ht].
    eexists; apply step_app_abs; eauto using bc_of_subqual.
  - (* tabs *)
    apply ctx_inv_tabs in Hctx. destruct Hctx as [Q' [L [T1 [T2 [Hk [HT [Hwf HS]]]]]]].
    destruct (canon_all _ _ _ _ _ _ _ Hv Hty HS) as [P [V [e1 ->]]].
    apply typing_inv_tabs in Hty. destruct Hty as [L' [Tb [_ Hsub]]].
    pose proof (subqtype_trans _ _ _ _ Hsub HS) as Hs.
    apply subqtype_inv in Hs. destruct Hs as [HPQ _].
    destruct (empty_concrete_of_subqual_l _ _ HPQ) as [t Ht].
    eexists; apply step_app_tabs; eauto using bc_of_subqual.
    apply sub_regular in HT. intuition eauto.
  - (* qabs *)
    apply ctx_inv_qabs in Hctx. destruct Hctx as [Q' [L [Rb [T2 [Hk [HR [Hwf HS]]]]]]].
    destruct (canon_qall _ _ _ _ _ _ _ Hv Hty HS) as [P [V [e1 ->]]].
    apply typing_inv_qabs in Hty. destruct Hty as [L' [Tb [_ [_ Hsub]]]].
    pose proof (subqtype_trans _ _ _ _ Hsub HS) as Hs.
    apply subqtype_inv in Hs. destruct Hs as [HPQ _].
    destruct (empty_concrete_of_subqual_l _ _ HPQ) as [t Ht].
    eexists; apply step_app_qabs; eauto using bc_of_subqual.
    apply subqual_regular in HR. intuition eauto.
  - (* let *) eexists; apply step_let_value; auto.
  - (* inl *) eexists; apply step_make_inl; auto.
  - (* inr *) eexists; apply step_make_inr; auto.
  - (* case *)
    apply ctx_inv_case in Hctx.
    destruct Hctx as [Q' [L [P [T1 [T2 [T [Hk [_ [_ HS]]]]]]]]].
    destruct (canon_sum _ _ _ _ _ _ _ Hv Hty HS) as [P' [v1 [_ [-> | ->]]]]; not_val_form.
  - (* pair_1 *) eexists; apply step_pair_2; auto.
  - (* pair_2 *)
    apply ctx_inv_pair_2 in Hctx. destruct Hctx as [Q' [T1 [T2 [_ [_ [Hv1 _]]]]]].
    eexists; apply step_make_pair; auto.
  - (* first *)
    apply ctx_inv_first in Hctx. destruct Hctx as [Q' [P [T1 [T2 [_ HS]]]]].
    destruct (canon_pair _ _ _ _ _ _ _ Hv Hty HS) as [P' [v1 [v2 [_ [_ ->]]]]]; not_val_form.
  - (* second *)
    apply ctx_inv_second in Hctx. destruct Hctx as [Q' [P [T1 [T2 [_ HS]]]]].
    destruct (canon_pair _ _ _ _ _ _ _ Hv Hty HS) as [P' [v1 [v2 [_ [_ ->]]]]]; not_val_form.
  - (* upqual *)
    apply ctx_inv_upqual in Hctx. destruct Hctx as [Q' [T [Hk HS]]].
    pose proof (ctx_wf_qtyp _ _ _ _ _ Hk) as Hw. apply wf_qtyp_inv in Hw.
    destruct Hw as [HwP _].
    destruct (wf_qua_empty_concrete _ HwP) as [cP HcP].
    destruct Hv; try not_val_form.
    + apply typing_inv_int in Hty.
      pose proof (subqtype_trans _ _ _ _ Hty HS) as Hs.
      apply subqtype_inv in Hs. destruct Hs as [HQP _].
      destruct (empty_concrete_of_subqual_l _ _ HQP) as [cQ HcQ].
      eexists; eapply step_upqual_int; eauto using subqual_sound_empty.
    + apply typing_inv_abs in Hty. destruct Hty as [L [Tb [_ Hsub]]].
      pose proof (subqtype_trans _ _ _ _ Hsub HS) as Hs.
      apply subqtype_inv in Hs. destruct Hs as [HQP _].
      destruct (empty_concrete_of_subqual_l _ _ HQP) as [cQ HcQ].
      eexists; eapply step_upqual_abs; eauto using subqual_sound_empty.
    + apply typing_inv_tabs in Hty. destruct Hty as [L [Tb [_ Hsub]]].
      pose proof (subqtype_trans _ _ _ _ Hsub HS) as Hs.
      apply subqtype_inv in Hs. destruct Hs as [HQP _].
      destruct (empty_concrete_of_subqual_l _ _ HQP) as [cQ HcQ].
      eexists; eapply step_upqual_tabs; eauto using subqual_sound_empty.
    + apply typing_inv_qabs in Hty. destruct Hty as [L [Tb [_ [_ Hsub]]]].
      pose proof (subqtype_trans _ _ _ _ Hsub HS) as Hs.
      apply subqtype_inv in Hs. destruct Hs as [HQP _].
      destruct (empty_concrete_of_subqual_l _ _ HQP) as [cQ HcQ].
      eexists; eapply step_upqual_qabs; eauto using subqual_sound_empty.
  - (* check *)
    apply ctx_inv_check in Hctx. destruct Hctx as [Q' [P' [T [HwP [Hk HS]]]]].
    pose proof (ctx_wf_qtyp _ _ _ _ _ Hk) as Hw. apply wf_qtyp_inv in Hw.
    destruct Hw as [HwP' _].
    destruct (wf_qua_empty_concrete _ HwP) as [cP HcP].
    assert (Hmeet : subqual empty (qua_meet P' P) P).
    { apply subqual_meet_elimr; auto. apply subqual_refl; auto using wf_env. }
    destruct Hv; try not_val_form.
    + apply typing_inv_int in Hty.
      pose proof (subqtype_trans _ _ _ _ Hty HS) as Hs.
      apply subqtype_inv in Hs. destruct Hs as [HQP _].
      pose proof (subqual_trans _ _ _ _ HQP Hmeet) as HQP'.
      destruct (empty_concrete_of_subqual_l _ _ HQP) as [cQ HcQ].
      eexists; eapply step_check_int; eauto using subqual_sound_empty.
    + apply typing_inv_abs in Hty. destruct Hty as [L [Tb [_ Hsub]]].
      pose proof (subqtype_trans _ _ _ _ Hsub HS) as Hs.
      apply subqtype_inv in Hs. destruct Hs as [HQP _].
      pose proof (subqual_trans _ _ _ _ HQP Hmeet) as HQP'.
      destruct (empty_concrete_of_subqual_l _ _ HQP) as [cQ HcQ].
      eexists; eapply step_check_abs; eauto using subqual_sound_empty.
    + apply typing_inv_tabs in Hty. destruct Hty as [L [Tb [_ Hsub]]].
      pose proof (subqtype_trans _ _ _ _ Hsub HS) as Hs.
      apply subqtype_inv in Hs. destruct Hs as [HQP _].
      pose proof (subqual_trans _ _ _ _ HQP Hmeet) as HQP'.
      destruct (empty_concrete_of_subqual_l _ _ HQP) as [cQ HcQ].
      eexists; eapply step_check_tabs; eauto using subqual_sound_empty.
    + apply typing_inv_qabs in Hty. destruct Hty as [L [Tb [_ [_ Hsub]]]].
      pose proof (subqtype_trans _ _ _ _ Hsub HS) as Hs.
      apply subqtype_inv in Hs. destruct Hs as [HQP _].
      pose proof (subqual_trans _ _ _ _ HQP Hmeet) as HQP'.
      destruct (empty_concrete_of_subqual_l _ _ HQP) as [cQ HcQ].
      eexists; eapply step_check_qabs; eauto using subqual_sound_empty.
  - (* without *) eexists; apply step_elim_without; auto.
  - (* barrier *) eexists; apply step_barrier; auto.
  - (* if0 *)
    apply ctx_inv_if0 in Hctx. destruct Hctx as [Q' [Q'' [T [_ [_ [_ HS]]]]]].
    destruct (canon_int _ _ _ _ _ Hv Hty HS) as [P [z ->]].
    destruct (Z.eq_dec z 0); subst.
    + eexists; apply step_if0_zero.
    + eexists; apply step_if0_nonzero; auto.
Qed.

Lemma progress_value_state : forall R v S c U,
  value v ->
  (forall P v1, v <> exp_inl P v1) -> (forall P v1, v <> exp_inr P v1) ->
  (forall P v1 v2, v <> exp_pair P v1 v2) ->
  typing empty R v S -> typing_ctx empty R c S U ->
  done_state 〈 v | c 〉 \/ exists s', 〈 v | c 〉 --> s'.
Proof.
  intros. destruct c as [|f k].
  - left. constructor. auto.
  - right. eapply progress_val; eauto.
Qed.

Theorem progress : forall s U,
  typing_state empty s U ->
  done_state s \/ exists s', s --> s'.
Proof.
  intros s U H. inversion H as [E R e c S U0 Hty Hctx]; subst.
  assert (He : expr e) by (apply typing_regular in Hty; intuition).
  destruct e; try solve [inversion He];
    try solve [right; eexists; constructor].
  - (* int *)
    eapply progress_value_state; eauto using value_of_typing_int; intros; discriminate.
  - (* fvar *)
    apply typing_inv_var in Hty. destruct Hty as [T HT].
    apply binds_nil_iff in HT. contradiction.
  - (* abs *)
    eapply progress_value_state; eauto using value_of_expr_abs; intros; discriminate.
  - (* tabs *)
    eapply progress_value_state; eauto using value_of_expr_tabs; intros; discriminate.
  - (* qabs *)
    eapply progress_value_state; eauto using value_of_expr_qabs; intros; discriminate.
  - (* without *)
    apply typing_inv_without in Hty. destruct Hty as [R' [Q0 [T [_ [_ [Hneg _]]]]]].
    destruct (empty_concrete_of_subqual_r _ _ Hneg) as [n Hn].
    simpl in Hn. destruct (concretize q) as [t|] eqn:Ht; try discriminate.
    right. eexists. apply step_without; eauto.
  - (* do *)
    apply typing_inv_do in Hty. destruct Hty as [Hb _].
    right. eexists. apply step_do.
    eapply bc_of_subqual; eauto.
Qed.
