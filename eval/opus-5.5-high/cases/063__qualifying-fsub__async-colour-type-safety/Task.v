From Fsub.FuncColour Require Import Fsub_LetSum_Definitions.
From Stdlib Require Import Lia.

(* ------------------------------------------------------------------ *)
(* Syntactic infrastructure                                             *)

Scheme typ_ind' := Induction for typ Sort Prop
  with qtyp_ind' := Induction for qtyp Sort Prop.
Combined Scheme typ_qtyp_ind from typ_ind', qtyp_ind'.

Fixpoint fv_q (Q : qua) : atoms :=
  match Q with
  | qua_fvar X => singleton X
  | qua_meet Q1 Q2 => fv_q Q1 `union` fv_q Q2
  | qua_join Q1 Q2 => fv_q Q1 `union` fv_q Q2
  | _ => {}
  end.

Fixpoint fv_t (T : typ) : atoms :=
  match T with
  | typ_top => {}
  | typ_bvar _ => {}
  | typ_fvar X => singleton X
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
  | exp_fvar x => singleton x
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

Definition fv_b (b : binding) : atoms :=
  match b with
  | bind_sub T => fv_t T
  | bind_typ T => fv_qt T
  | bind_qua Q => fv_q Q
  end.

Ltac gather_atoms ::=
  let A := gather_atoms_with (fun x : atoms => x) in
  let B := gather_atoms_with (fun x : atom => singleton x) in
  let C := gather_atoms_with (fun x : qua => fv_q x) in
  let D := gather_atoms_with (fun x : typ => fv_t x) in
  let D2 := gather_atoms_with (fun x : qtyp => fv_qt x) in
  let F := gather_atoms_with (fun x : exp => fv_e x) in
  let G := gather_atoms_with (fun x : env => dom x) in
  constr:(A `union` B `union` C `union` D `union` D2 `union` F `union` G).

Fixpoint subst_qq (Z : atom) (U : qua) (Q : qua) : qua :=
  match Q with
  | qua_fvar X => if X == Z then U else Q
  | qua_meet Q1 Q2 => qua_meet (subst_qq Z U Q1) (subst_qq Z U Q2)
  | qua_join Q1 Q2 => qua_join (subst_qq Z U Q1) (subst_qq Z U Q2)
  | _ => Q
  end.

Fixpoint subst_tt (Z : atom) (U : typ) (T : typ) : typ :=
  match T with
  | typ_top => typ_top
  | typ_bvar n => typ_bvar n
  | typ_fvar X => if X == Z then U else T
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

Fixpoint subst_qt (Z : atom) (U : qua) (T : typ) : typ :=
  match T with
  | typ_top => typ_top
  | typ_bvar n => typ_bvar n
  | typ_fvar X => typ_fvar X
  | typ_arrow T1 T2 => typ_arrow (subst_qqt Z U T1) (subst_qqt Z U T2)
  | typ_all T1 T2 => typ_all (subst_qt Z U T1) (subst_qqt Z U T2)
  | typ_qall Q T => typ_qall (subst_qq Z U Q) (subst_qqt Z U T)
  | typ_sum T1 T2 => typ_sum (subst_qqt Z U T1) (subst_qqt Z U T2)
  | typ_pair T1 T2 => typ_pair (subst_qqt Z U T1) (subst_qqt Z U T2)
  | typ_ref T1 => typ_ref (subst_qqt Z U T1)
  end
with subst_qqt (Z : atom) (U : qua) (T : qtyp) : qtyp :=
  match T with
  | qtyp_qtyp Q T => qtyp_qtyp (subst_qq Z U Q) (subst_qt Z U T)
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
  end.

Fixpoint subst_qe (Z : atom) (U : qua) (e : exp) : exp :=
  match e with
  | exp_bvar i => exp_bvar i
  | exp_fvar x => exp_fvar x
  | exp_abs P V e1 => exp_abs (subst_qq Z U P) (subst_qqt Z U V) (subst_qe Z U e1)
  | exp_app e1 e2 => exp_app (subst_qe Z U e1) (subst_qe Z U e2)
  | exp_tabs P V e1 => exp_tabs (subst_qq Z U P) (subst_qt Z U V) (subst_qe Z U e1)
  | exp_tapp e1 V => exp_tapp (subst_qe Z U e1) (subst_qt Z U V)
  | exp_qabs P Q e1 => exp_qabs (subst_qq Z U P) (subst_qq Z U Q) (subst_qe Z U e1)
  | exp_qapp e1 Q => exp_qapp (subst_qe Z U e1) (subst_qq Z U Q)
  | exp_let e1 e2 => exp_let (subst_qe Z U e1) (subst_qe Z U e2)
  | exp_inl P e1 => exp_inl (subst_qq Z U P) (subst_qe Z U e1)
  | exp_inr P e1 => exp_inr (subst_qq Z U P) (subst_qe Z U e1)
  | exp_case e1 e2 e3 => exp_case (subst_qe Z U e1) (subst_qe Z U e2) (subst_qe Z U e3)
  | exp_pair P e1 e2 => exp_pair (subst_qq Z U P) (subst_qe Z U e1) (subst_qe Z U e2)
  | exp_first e1 => exp_first (subst_qe Z U e1)
  | exp_second e1 => exp_second (subst_qe Z U e1)
  | exp_ref P e1 => exp_ref (subst_qq Z U P) (subst_qe Z U e1)
  | exp_ref_label P l => exp_ref_label (subst_qq Z U P) l
  | exp_deref e1 => exp_deref (subst_qe Z U e1)
  | exp_set_ref e1 e2 => exp_set_ref (subst_qe Z U e1) (subst_qe Z U e2)
  | exp_upqual P e1 => exp_upqual (subst_qq Z U P) (subst_qe Z U e1)
  | exp_check P e1 => exp_check (subst_qq Z U P) (subst_qe Z U e1)
  end.

Fixpoint subst_ee (z : atom) (u : exp) (e : exp) : exp :=
  match e with
  | exp_bvar i => exp_bvar i
  | exp_fvar x => if x == z then u else e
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

(* local closure at a level *)
Fixpoint lcq (k : nat) (Q : qua) : Prop :=
  match Q with
  | qua_bvar n => n < k
  | qua_meet Q1 Q2 => lcq k Q1 /\ lcq k Q2
  | qua_join Q1 Q2 => lcq k Q1 /\ lcq k Q2
  | _ => True
  end.

Fixpoint lct (k : nat) (T : typ) : Prop :=
  match T with
  | typ_top => True
  | typ_bvar n => n < k
  | typ_fvar _ => True
  | typ_arrow T1 T2 => lcqt k T1 /\ lcqt (S k) T2
  | typ_all T1 T2 => lct k T1 /\ lcqt (S k) T2
  | typ_qall Q T => lcq k Q /\ lcqt (S k) T
  | typ_sum T1 T2 => lcqt k T1 /\ lcqt k T2
  | typ_pair T1 T2 => lcqt k T1 /\ lcqt k T2
  | typ_ref T1 => lcqt k T1
  end
with lcqt (k : nat) (T : qtyp) : Prop :=
  match T with
  | qtyp_qtyp Q T => lcq k Q /\ lct k T
  end.

Fixpoint lce (k : nat) (e : exp) : Prop :=
  match e with
  | exp_bvar n => n < k
  | exp_fvar _ => True
  | exp_abs P V e1 => lcq k P /\ lcqt k V /\ lce (S k) e1
  | exp_app e1 e2 => lce k e1 /\ lce k e2
  | exp_tabs P V e1 => lcq k P /\ lct k V /\ lce (S k) e1
  | exp_tapp e1 V => lce k e1 /\ lct k V
  | exp_qabs P Q e1 => lcq k P /\ lcq k Q /\ lce (S k) e1
  | exp_qapp e1 Q => lce k e1 /\ lcq k Q
  | exp_let e1 e2 => lce k e1 /\ lce (S k) e2
  | exp_inl P e1 => lcq k P /\ lce k e1
  | exp_inr P e1 => lcq k P /\ lce k e1
  | exp_case e1 e2 e3 => lce k e1 /\ lce (S k) e2 /\ lce (S k) e3
  | exp_pair P e1 e2 => lcq k P /\ lce k e1 /\ lce k e2
  | exp_first e1 => lce k e1
  | exp_second e1 => lce k e1
  | exp_ref P e1 => lcq k P /\ lce k e1
  | exp_ref_label P _ => lcq k P
  | exp_deref e1 => lce k e1
  | exp_set_ref e1 e2 => lce k e1 /\ lce k e2
  | exp_upqual P e1 => lcq k P /\ lce k e1
  | exp_check P e1 => lcq k P /\ lce k e1
  end.

Ltac syn :=
  repeat (first [progress simpl in * |
    match goal with
    | H : _ /\ _ |- _ => destruct H
    | |- _ /\ _ => split
    | |- context [?a == ?b] => destruct (a == b); subst; try lia
    | H : context [?a == ?b] |- _ => destruct (a == b); subst; try lia
    | H : forall _, _ |- _ => progress (rewrite H by (eauto; try lia))
    | |- _ => progress f_equal
    end]); eauto; try lia.

(* monotonicity *)
Lemma lcq_mono : forall Q k k', lcq k Q -> k <= k' -> lcq k' Q.
Proof. induction Q; intros; syn. Qed.

Lemma lct_mono :
  (forall T k k', lct k T -> k <= k' -> lct k' T) /\
  (forall T k k', lcqt k T -> k <= k' -> lcqt k' T).
Proof.
  apply typ_qtyp_ind; intros; simpl in *; intuition (eauto using lcq_mono, le_n_S; lia).
Qed.

Lemma lct_mono_t : forall T k k', lct k T -> k <= k' -> lct k' T.
Proof. apply lct_mono. Qed.
Lemma lct_mono_qt : forall T k k', lcqt k T -> k <= k' -> lcqt k' T.
Proof. apply lct_mono. Qed.

Lemma lce_mono : forall e k k', lce k e -> k <= k' -> lce k' e.
Proof.
  induction e; intros; simpl in *;
  intuition (eauto using lcq_mono, lct_mono_t, lct_mono_qt, le_n_S; lia).
Qed.

(* opening a locally closed term is the identity *)
Ltac lc_tac :=
  intros; simpl in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  try (match goal with |- context [?a == ?b] => destruct (a == b); [subst; lia | ] end);
  f_equal; eauto using le_n_S.

Lemma open_qq_lc : forall Q k, lcq k Q -> forall j R, k <= j -> open_qq_rec j R Q = Q.
Proof. induction Q; lc_tac. Qed.

Lemma open_tt_lc_mut :
  (forall T k, lct k T -> forall j U, k <= j -> open_tt_rec j U T = T) /\
  (forall T k, lcqt k T -> forall j U, k <= j -> open_tqt_rec j U T = T).
Proof. apply typ_qtyp_ind; lc_tac. Qed.
Lemma open_tt_lc : forall T k, lct k T -> forall j U, k <= j -> open_tt_rec j U T = T.
Proof. apply open_tt_lc_mut. Qed.
Lemma open_tqt_lc : forall T k, lcqt k T -> forall j U, k <= j -> open_tqt_rec j U T = T.
Proof. apply open_tt_lc_mut. Qed.

Lemma open_qt_lc_mut :
  (forall T k, lct k T -> forall j U, k <= j -> open_qt_rec j U T = T) /\
  (forall T k, lcqt k T -> forall j U, k <= j -> open_qqt_rec j U T = T).
Proof. apply typ_qtyp_ind; lc_tac; eapply open_qq_lc; eauto. Qed.
Lemma open_qt_lc : forall T k, lct k T -> forall j U, k <= j -> open_qt_rec j U T = T.
Proof. apply open_qt_lc_mut. Qed.
Lemma open_qqt_lc : forall T k, lcqt k T -> forall j U, k <= j -> open_qqt_rec j U T = T.
Proof. apply open_qt_lc_mut. Qed.

Lemma open_te_lc : forall e k, lce k e -> forall j U, k <= j -> open_te_rec j U e = e.
Proof. induction e; lc_tac; eauto using open_tt_lc, open_tqt_lc. Qed.
Lemma open_qe_lc : forall e k, lce k e -> forall j U, k <= j -> open_qe_rec j U e = e.
Proof. induction e; lc_tac; eauto using open_qt_lc, open_qqt_lc, open_qq_lc. Qed.
Lemma open_ee_lc : forall e k, lce k e -> forall j U, k <= j -> open_ee_rec j U e = e.
Proof. induction e; lc_tac. Qed.

(* reverse: local closure of an opened term *)
Ltac lcrev_tac :=
  intros; simpl in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  try (match goal with H : context [?a == ?b] |- _ => destruct (a == b); [subst; lia | simpl in *; lia ] end);
  repeat split; eauto.

Lemma lcq_open_rev : forall Q k R, lcq k (open_qq_rec k R Q) -> lcq (S k) Q.
Proof. induction Q; lcrev_tac. Qed.

Lemma lct_open_tt_rev_mut :
  (forall T k U, lct k (open_tt_rec k U T) -> lct (S k) T) /\
  (forall T k U, lcqt k (open_tqt_rec k U T) -> lcqt (S k) T).
Proof. apply typ_qtyp_ind; lcrev_tac; eapply lcq_mono; eauto. Qed.
Lemma lct_open_tt_rev : forall T k U, lct k (open_tt_rec k U T) -> lct (S k) T.
Proof. apply lct_open_tt_rev_mut. Qed.
Lemma lcqt_open_tqt_rev : forall T k U, lcqt k (open_tqt_rec k U T) -> lcqt (S k) T.
Proof. apply lct_open_tt_rev_mut. Qed.

Lemma lct_open_qt_rev_mut :
  (forall T k U, lct k (open_qt_rec k U T) -> lct (S k) T) /\
  (forall T k U, lcqt k (open_qqt_rec k U T) -> lcqt (S k) T).
Proof. apply typ_qtyp_ind; lcrev_tac; eauto using lcq_open_rev. Qed.
Lemma lct_open_qt_rev : forall T k U, lct k (open_qt_rec k U T) -> lct (S k) T.
Proof. apply lct_open_qt_rev_mut. Qed.
Lemma lcqt_open_qqt_rev : forall T k U, lcqt k (open_qqt_rec k U T) -> lcqt (S k) T.
Proof. apply lct_open_qt_rev_mut. Qed.

Lemma lce_open_te_rev : forall e k U, lce k (open_te_rec k U e) -> lce (S k) e.
Proof.
  induction e; lcrev_tac;
  eauto using lcq_mono, lct_open_tt_rev, lcqt_open_tqt_rev.
Qed.
Lemma lce_open_qe_rev : forall e k U, lce k (open_qe_rec k U e) -> lce (S k) e.
Proof.
  induction e; lcrev_tac;
  eauto using lcq_open_rev, lct_open_qt_rev, lcqt_open_qqt_rev.
Qed.
Lemma lce_open_ee_rev : forall e k U, lce k (open_ee_rec k U e) -> lce (S k) e.
Proof.
  induction e; lcrev_tac;
  eauto using lcq_mono, lct_mono_t, lct_mono_qt.
Qed.

Scheme type_ind' := Induction for type Sort Prop
  with qtype_ind' := Induction for qtype Sort Prop.
Combined Scheme type_qtype_ind from type_ind', qtype_ind'.

Lemma qual_lc : forall Q, qual Q -> lcq 0 Q.
Proof. induction 1; simpl; auto. Qed.

Lemma type_lc_mut :
  (forall T, type T -> lct 0 T) /\ (forall T, qtype T -> lcqt 0 T).
Proof.
  apply type_qtype_ind; intros; simpl; unfold open_tqt, open_qqt in *;
  repeat split; auto using qual_lc;
  first [ eapply lct_mono_qt; [eassumption | lia]
        | pick fresh X; eauto using lcqt_open_tqt_rev, lcqt_open_qqt_rev ].
Qed.
Lemma type_lc : forall T, type T -> lct 0 T.
Proof. apply type_lc_mut. Qed.
Lemma qtype_lc : forall T, qtype T -> lcqt 0 T.
Proof. apply type_lc_mut. Qed.

Lemma expr_lc : forall e, expr e -> lce 0 e.
Proof.
  induction 1; simpl; repeat split; auto using qual_lc, type_lc, qtype_lc;
  try (pick fresh x; eauto using lce_open_ee_rev, lce_open_te_rev, lce_open_qe_rev).
Qed.

(* substitution of fresh variables *)
Ltac fresh_tac :=
  intros; simpl in *; destruct_notin;
  try (match goal with |- context [?a == ?b] => destruct (a == b); [subst; fsetdec | ] end);
  f_equal; eauto.

Lemma subst_qq_fresh : forall Q Z U, Z `notin` fv_q Q -> subst_qq Z U Q = Q.
Proof. induction Q; fresh_tac. Qed.

Lemma subst_tt_fresh_mut :
  (forall T Z U, Z `notin` fv_t T -> subst_tt Z U T = T) /\
  (forall T Z U, Z `notin` fv_qt T -> subst_tqt Z U T = T).
Proof. apply typ_qtyp_ind; fresh_tac. Qed.
Lemma subst_tt_fresh : forall T Z U, Z `notin` fv_t T -> subst_tt Z U T = T.
Proof. apply subst_tt_fresh_mut. Qed.
Lemma subst_tqt_fresh : forall T Z U, Z `notin` fv_qt T -> subst_tqt Z U T = T.
Proof. apply subst_tt_fresh_mut. Qed.

Lemma subst_qt_fresh_mut :
  (forall T Z U, Z `notin` fv_t T -> subst_qt Z U T = T) /\
  (forall T Z U, Z `notin` fv_qt T -> subst_qqt Z U T = T).
Proof. apply typ_qtyp_ind; fresh_tac; eauto using subst_qq_fresh. Qed.
Lemma subst_qt_fresh : forall T Z U, Z `notin` fv_t T -> subst_qt Z U T = T.
Proof. apply subst_qt_fresh_mut. Qed.
Lemma subst_qqt_fresh : forall T Z U, Z `notin` fv_qt T -> subst_qqt Z U T = T.
Proof. apply subst_qt_fresh_mut. Qed.

Lemma subst_te_fresh : forall e Z U, Z `notin` fv_e e -> subst_te Z U e = e.
Proof. induction e; fresh_tac; eauto using subst_tt_fresh, subst_tqt_fresh. Qed.
Lemma subst_qe_fresh : forall e Z U, Z `notin` fv_e e -> subst_qe Z U e = e.
Proof. induction e; fresh_tac; eauto using subst_qt_fresh, subst_qqt_fresh, subst_qq_fresh. Qed.
Lemma subst_ee_fresh : forall e Z U, Z `notin` fv_e e -> subst_ee Z U e = e.
Proof. induction e; fresh_tac. Qed.

(* substitution commutes with opening *)
Ltac so_tac :=
  intros; simpl;
  repeat match goal with
         | |- context [?a == ?b] => destruct (a == b); subst; simpl
         end;
  f_equal; eauto.

Lemma subst_qq_open_qq : forall Q Z R R' k, lcq 0 R ->
  subst_qq Z R (open_qq_rec k R' Q) = open_qq_rec k (subst_qq Z R R') (subst_qq Z R Q).
Proof.
  induction Q; so_tac; try congruence.
  symmetry; eapply open_qq_lc; eauto; lia.
Qed.

Lemma subst_tt_open_tt_mut :
  (forall T Z P U k, lct 0 P ->
    subst_tt Z P (open_tt_rec k U T) = open_tt_rec k (subst_tt Z P U) (subst_tt Z P T)) /\
  (forall T Z P U k, lct 0 P ->
    subst_tqt Z P (open_tqt_rec k U T) = open_tqt_rec k (subst_tt Z P U) (subst_tqt Z P T)).
Proof.
  apply typ_qtyp_ind; so_tac; try congruence.
  symmetry; eapply open_tt_lc; eauto; lia.
Qed.
Lemma subst_tqt_open_tqt : forall T Z P U k, lct 0 P ->
    subst_tqt Z P (open_tqt_rec k U T) = open_tqt_rec k (subst_tt Z P U) (subst_tqt Z P T).
Proof. apply subst_tt_open_tt_mut. Qed.
Lemma subst_tt_open_tt : forall T Z P U k, lct 0 P ->
    subst_tt Z P (open_tt_rec k U T) = open_tt_rec k (subst_tt Z P U) (subst_tt Z P T).
Proof. apply subst_tt_open_tt_mut. Qed.

Lemma subst_tt_open_qt_mut :
  (forall T Z P R k, lct 0 P ->
    subst_tt Z P (open_qt_rec k R T) = open_qt_rec k R (subst_tt Z P T)) /\
  (forall T Z P R k, lct 0 P ->
    subst_tqt Z P (open_qqt_rec k R T) = open_qqt_rec k R (subst_tqt Z P T)).
Proof.
  apply typ_qtyp_ind; so_tac.
  symmetry; eapply open_qt_lc; eauto; lia.
Qed.
Lemma subst_tqt_open_qqt : forall T Z P R k, lct 0 P ->
    subst_tqt Z P (open_qqt_rec k R T) = open_qqt_rec k R (subst_tqt Z P T).
Proof. apply subst_tt_open_qt_mut. Qed.
Lemma subst_tt_open_qt : forall T Z P R k, lct 0 P ->
    subst_tt Z P (open_qt_rec k R T) = open_qt_rec k R (subst_tt Z P T).
Proof. apply subst_tt_open_qt_mut. Qed.

Lemma subst_qt_open_tt_mut :
  (forall T Z R U k,
    subst_qt Z R (open_tt_rec k U T) = open_tt_rec k (subst_qt Z R U) (subst_qt Z R T)) /\
  (forall T Z R U k,
    subst_qqt Z R (open_tqt_rec k U T) = open_tqt_rec k (subst_qt Z R U) (subst_qqt Z R T)).
Proof. apply typ_qtyp_ind; so_tac. Qed.
Lemma subst_qqt_open_tqt : forall T Z R U k,
    subst_qqt Z R (open_tqt_rec k U T) = open_tqt_rec k (subst_qt Z R U) (subst_qqt Z R T).
Proof. apply subst_qt_open_tt_mut. Qed.
Lemma subst_qt_open_tt : forall T Z R U k,
    subst_qt Z R (open_tt_rec k U T) = open_tt_rec k (subst_qt Z R U) (subst_qt Z R T).
Proof. apply subst_qt_open_tt_mut. Qed.

Lemma subst_qt_open_qt_mut :
  (forall T Z R R' k, lcq 0 R ->
    subst_qt Z R (open_qt_rec k R' T) = open_qt_rec k (subst_qq Z R R') (subst_qt Z R T)) /\
  (forall T Z R R' k, lcq 0 R ->
    subst_qqt Z R (open_qqt_rec k R' T) = open_qqt_rec k (subst_qq Z R R') (subst_qqt Z R T)).
Proof. apply typ_qtyp_ind; so_tac; apply subst_qq_open_qq; auto. Qed.
Lemma subst_qqt_open_qqt : forall T Z R R' k, lcq 0 R ->
    subst_qqt Z R (open_qqt_rec k R' T) = open_qqt_rec k (subst_qq Z R R') (subst_qqt Z R T).
Proof. apply subst_qt_open_qt_mut. Qed.
Lemma subst_qt_open_qt : forall T Z R R' k, lcq 0 R ->
    subst_qt Z R (open_qt_rec k R' T) = open_qt_rec k (subst_qq Z R R') (subst_qt Z R T).
Proof. apply subst_qt_open_qt_mut. Qed.

Lemma subst_te_open_te : forall e Z P U k, lct 0 P ->
  subst_te Z P (open_te_rec k U e) = open_te_rec k (subst_tt Z P U) (subst_te Z P e).
Proof. induction e; so_tac; auto using subst_tt_open_tt, subst_tqt_open_tqt. Qed.
Lemma subst_te_open_qe : forall e Z P R k, lct 0 P ->
  subst_te Z P (open_qe_rec k R e) = open_qe_rec k R (subst_te Z P e).
Proof. induction e; so_tac; auto using subst_tt_open_qt, subst_tqt_open_qqt. Qed.
Lemma subst_te_open_ee : forall e Z P f k,
  subst_te Z P (open_ee_rec k f e) = open_ee_rec k (subst_te Z P f) (subst_te Z P e).
Proof. induction e; so_tac. Qed.

Lemma subst_qe_open_te : forall e Z R U k,
  subst_qe Z R (open_te_rec k U e) = open_te_rec k (subst_qt Z R U) (subst_qe Z R e).
Proof. induction e; so_tac; auto using subst_qt_open_tt, subst_qqt_open_tqt. Qed.
Lemma subst_qe_open_qe : forall e Z R R' k, lcq 0 R ->
  subst_qe Z R (open_qe_rec k R' e) = open_qe_rec k (subst_qq Z R R') (subst_qe Z R e).
Proof. induction e; so_tac; auto using subst_qt_open_qt, subst_qqt_open_qqt, subst_qq_open_qq. Qed.
Lemma subst_qe_open_ee : forall e Z R f k,
  subst_qe Z R (open_ee_rec k f e) = open_ee_rec k (subst_qe Z R f) (subst_qe Z R e).
Proof. induction e; so_tac. Qed.

Lemma subst_ee_open_ee : forall e z u f k, lce 0 u ->
  subst_ee z u (open_ee_rec k f e) = open_ee_rec k (subst_ee z u f) (subst_ee z u e).
Proof.
  induction e; so_tac; try congruence.
  symmetry; eapply open_ee_lc; eauto; lia.
Qed.
Lemma subst_ee_open_te : forall e z u U k, lce 0 u ->
  subst_ee z u (open_te_rec k U e) = open_te_rec k U (subst_ee z u e).
Proof.
  induction e; so_tac.
  symmetry; eapply open_te_lc; eauto; lia.
Qed.
Lemma subst_ee_open_qe : forall e z u R k, lce 0 u ->
  subst_ee z u (open_qe_rec k R e) = open_qe_rec k R (subst_ee z u e).
Proof.
  induction e; so_tac.
  symmetry; eapply open_qe_lc; eauto; lia.
Qed.

(* introduction of substitution *)
Lemma subst_tqt_intro : forall X T U, X `notin` fv_qt T -> lct 0 U ->
  open_tqt T U = subst_tqt X U (open_tqt T X).
Proof.
  intros. unfold open_tqt. rewrite subst_tqt_open_tqt; auto.
  simpl. destruct (X == X); [|congruence]. rewrite subst_tqt_fresh; auto.
Qed.
Lemma subst_qqt_intro : forall X T U, X `notin` fv_qt T -> lcq 0 U ->
  open_qqt T U = subst_qqt X U (open_qqt T X).
Proof.
  intros. unfold open_qqt. rewrite subst_qqt_open_qqt; auto.
  simpl. destruct (X == X); [|congruence]. rewrite subst_qqt_fresh; auto.
Qed.
Lemma subst_te_intro : forall X e U, X `notin` fv_e e -> lct 0 U ->
  open_te e U = subst_te X U (open_te e X).
Proof.
  intros. unfold open_te. rewrite subst_te_open_te; auto.
  simpl. destruct (X == X); [|congruence]. rewrite subst_te_fresh; auto.
Qed.
Lemma subst_qe_intro : forall X e U, X `notin` fv_e e -> lcq 0 U ->
  open_qe e U = subst_qe X U (open_qe e X).
Proof.
  intros. unfold open_qe. rewrite subst_qe_open_qe; auto.
  simpl. destruct (X == X); [|congruence]. rewrite subst_qe_fresh; auto.
Qed.
Lemma subst_ee_intro : forall x e u, x `notin` fv_e e -> lce 0 u ->
  open_ee e u = subst_ee x u (open_ee e x).
Proof.
  intros. unfold open_ee. rewrite subst_ee_open_ee; auto.
  simpl. destruct (x == x); [|congruence]. rewrite subst_ee_fresh; auto.
Qed.

(* opening with a variable different from the substituted one *)
Lemma subst_tqt_open_tqt_var : forall T Z P (Y : atom), Y <> Z -> lct 0 P ->
  open_tqt (subst_tqt Z P T) Y = subst_tqt Z P (open_tqt T Y).
Proof.
  intros. unfold open_tqt. rewrite subst_tqt_open_tqt; auto.
  simpl. destruct (Y == Z); congruence.
Qed.
Lemma subst_tqt_open_qqt_var : forall T Z P (Y : atom), lct 0 P ->
  open_qqt (subst_tqt Z P T) Y = subst_tqt Z P (open_qqt T Y).
Proof. intros. unfold open_qqt. rewrite subst_tqt_open_qqt; simpl; auto. Qed.
Lemma subst_qqt_open_tqt_var : forall T Z R (Y : atom),
  open_tqt (subst_qqt Z R T) Y = subst_qqt Z R (open_tqt T Y).
Proof. intros. unfold open_tqt. rewrite subst_qqt_open_tqt; simpl; auto. Qed.
Lemma subst_qqt_open_qqt_var : forall T Z R (Y : atom), Y <> Z -> lcq 0 R ->
  open_qqt (subst_qqt Z R T) Y = subst_qqt Z R (open_qqt T Y).
Proof.
  intros. unfold open_qqt. rewrite subst_qqt_open_qqt; auto.
  simpl. destruct (Y == Z); congruence.
Qed.

Lemma subst_te_open_te_var : forall e Z P (Y : atom), Y <> Z -> lct 0 P ->
  open_te (subst_te Z P e) Y = subst_te Z P (open_te e Y).
Proof.
  intros. unfold open_te. rewrite subst_te_open_te; auto.
  simpl. destruct (Y == Z); congruence.
Qed.
Lemma subst_te_open_qe_var : forall e Z P (Y : atom), lct 0 P ->
  open_qe (subst_te Z P e) Y = subst_te Z P (open_qe e Y).
Proof. intros. unfold open_qe. rewrite subst_te_open_qe; simpl; auto. Qed.
Lemma subst_te_open_ee_var : forall e Z P (y : atom),
  open_ee (subst_te Z P e) y = subst_te Z P (open_ee e y).
Proof. intros. unfold open_ee. rewrite subst_te_open_ee; simpl; auto. Qed.

Lemma subst_qe_open_te_var : forall e Z R (Y : atom),
  open_te (subst_qe Z R e) Y = subst_qe Z R (open_te e Y).
Proof. intros. unfold open_te. rewrite subst_qe_open_te; simpl; auto. Qed.
Lemma subst_qe_open_qe_var : forall e Z R (Y : atom), Y <> Z -> lcq 0 R ->
  open_qe (subst_qe Z R e) Y = subst_qe Z R (open_qe e Y).
Proof.
  intros. unfold open_qe. rewrite subst_qe_open_qe; auto.
  simpl. destruct (Y == Z); congruence.
Qed.
Lemma subst_qe_open_ee_var : forall e Z R (y : atom),
  open_ee (subst_qe Z R e) y = subst_qe Z R (open_ee e y).
Proof. intros. unfold open_ee. rewrite subst_qe_open_ee; simpl; auto. Qed.

Lemma subst_ee_open_ee_var : forall e z u (y : atom), y <> z -> lce 0 u ->
  open_ee (subst_ee z u e) y = subst_ee z u (open_ee e y).
Proof.
  intros. unfold open_ee. rewrite subst_ee_open_ee; auto.
  simpl. destruct (y == z); congruence.
Qed.
Lemma subst_ee_open_te_var : forall e z u (Y : atom), lce 0 u ->
  open_te (subst_ee z u e) Y = subst_ee z u (open_te e Y).
Proof. intros. unfold open_te. rewrite subst_ee_open_te; simpl; auto. Qed.
Lemma subst_ee_open_qe_var : forall e z u (Y : atom), lce 0 u ->
  open_qe (subst_ee z u e) Y = subst_ee z u (open_qe e Y).
Proof. intros. unfold open_qe. rewrite subst_ee_open_qe; simpl; auto. Qed.


(* free variables of opened terms *)
Lemma fv_open_qq : forall Q k R x, x `in` fv_q Q -> x `in` fv_q (open_qq_rec k R Q).
Proof. induction Q; intros; simpl in *; try fsetdec; repeat rewrite union_iff in *; intuition eauto. Qed.

Lemma fv_open_tt_mut :
  (forall T k U x, x `in` fv_t T -> x `in` fv_t (open_tt_rec k U T)) /\
  (forall T k U x, x `in` fv_qt T -> x `in` fv_qt (open_tqt_rec k U T)).
Proof.
  apply typ_qtyp_ind; intros; simpl in *; try fsetdec;
  repeat rewrite union_iff in *; intuition eauto.
Qed.
Lemma fv_open_tqt : forall T k U x, x `in` fv_qt T -> x `in` fv_qt (open_tqt_rec k U T).
Proof. apply fv_open_tt_mut. Qed.

Lemma fv_open_qt_mut :
  (forall T k U x, x `in` fv_t T -> x `in` fv_t (open_qt_rec k U T)) /\
  (forall T k U x, x `in` fv_qt T -> x `in` fv_qt (open_qqt_rec k U T)).
Proof.
  apply typ_qtyp_ind; intros; simpl in *; try fsetdec;
  repeat rewrite union_iff in *; intuition eauto using fv_open_qq.
Qed.
Lemma fv_open_qqt : forall T k U x, x `in` fv_qt T -> x `in` fv_qt (open_qqt_rec k U T).
Proof. apply fv_open_qt_mut. Qed.


(* ------------------------------------------------------------------ *)
(* Well-formedness                                                      *)

Definition wf_b (E : env) (b : binding) : Prop :=
  match b with
  | bind_sub T => wf_typ E T
  | bind_typ T => wf_qtyp E T
  | bind_qua Q => wf_qua E Q
  end.

Definition qincl (E F : env) :=
  forall X R, binds X (bind_qua R) E -> exists R', binds X (bind_qua R') F.
Definition tincl (E F : env) :=
  forall X U, binds X (bind_sub U) E -> exists U', binds X (bind_sub U') F.

Lemma qincl_cons : forall E F X b, qincl E F -> qincl (X ~ b ++ E) (X ~ b ++ F).
Proof.
  unfold qincl; intros. apply binds_app_1 in H0. destruct H0.
  - exists R; auto.
  - destruct (H _ _ H0) as [R' ?]. exists R'; auto.
Qed.
Lemma tincl_cons : forall E F X b, tincl E F -> tincl (X ~ b ++ E) (X ~ b ++ F).
Proof.
  unfold tincl; intros. apply binds_app_1 in H0. destruct H0.
  - exists U; auto.
  - destruct (H _ _ H0) as [U' ?]. exists U'; auto.
Qed.
Lemma qincl_app : forall F E, qincl E (F ++ E).
Proof. unfold qincl; eauto. Qed.
Lemma tincl_app : forall F E, tincl E (F ++ E).
Proof. unfold tincl; eauto. Qed.
#[export] Hint Resolve qincl_cons tincl_cons qincl_app tincl_app : core.

Lemma wf_qua_transport : forall E Q, wf_qua E Q -> forall F, qincl E F -> wf_qua F Q.
Proof.
  induction 1; intros; eauto using wf_qua.
  destruct (H0 _ _ H) as [? ?]; eauto using wf_qua.
Qed.

Scheme wf_typ_ind' := Induction for wf_typ Sort Prop
  with wf_qtyp_ind' := Induction for wf_qtyp Sort Prop.
Combined Scheme wf_typ_qtyp_ind from wf_typ_ind', wf_qtyp_ind'.

Lemma wf_typ_transport_mut :
  (forall E T, wf_typ E T -> forall F, qincl E F -> tincl E F -> wf_typ F T) /\
  (forall E T, wf_qtyp E T -> forall F, qincl E F -> tincl E F -> wf_qtyp F T).
Proof.
  apply wf_typ_qtyp_ind; intros; eauto using wf_typ, wf_qtyp, wf_qua_transport.
  - match goal with H : tincl _ _, B : binds _ _ _ |- _ =>
      destruct (H _ _ B) as [? ?] end; eauto using wf_typ.
  - apply wf_typ_all with (L := L); eauto.
  - apply wf_typ_qall with (L := L); eauto using wf_qua_transport.
Qed.
Lemma wf_typ_transport : forall E T, wf_typ E T -> forall F, qincl E F -> tincl E F -> wf_typ F T.
Proof. apply wf_typ_transport_mut. Qed.
Lemma wf_qtyp_transport : forall E T, wf_qtyp E T -> forall F, qincl E F -> tincl E F -> wf_qtyp F T.
Proof. apply wf_typ_transport_mut. Qed.
Lemma wf_b_transport : forall E b, wf_b E b -> forall F, qincl E F -> tincl E F -> wf_b F b.
Proof.
  destruct b; simpl; eauto using wf_typ_transport, wf_qtyp_transport, wf_qua_transport.
Qed.

Lemma wf_qua_weaken_head : forall F E Q, wf_qua E Q -> wf_qua (F ++ E) Q.
Proof. eauto using wf_qua_transport. Qed.
Lemma wf_typ_weaken_head : forall F E T, wf_typ E T -> wf_typ (F ++ E) T.
Proof. eauto using wf_typ_transport. Qed.
Lemma wf_qtyp_weaken_head : forall F E T, wf_qtyp E T -> wf_qtyp (F ++ E) T.
Proof. eauto using wf_qtyp_transport. Qed.
Lemma wf_b_weaken_head : forall F E b, wf_b E b -> wf_b (F ++ E) b.
Proof. eauto using wf_b_transport. Qed.

Lemma wf_env_cons : forall E X b, wf_env E -> wf_b E b -> X `notin` dom E -> wf_env (X ~ b ++ E).
Proof. destruct b; simpl; intros; constructor; auto. Qed.

Lemma wf_env_cons_inv : forall E X b, wf_env (X ~ b ++ E) ->
  wf_env E /\ wf_b E b /\ X `notin` dom E.
Proof. intros. inversion H; subst; simpl; auto. Qed.

Lemma wf_env_uniq : forall E, wf_env E -> uniq E.
Proof. induction 1; auto. Qed.

Lemma wf_env_tail : forall F E, wf_env (F ++ E) -> wf_env E.
Proof.
  induction F as [|[? ?] F]; intros; simpl in *; auto.
  apply (wf_env_cons_inv (F ++ E) a b) in H. intuition eauto.
Qed.

Lemma wf_env_binds : forall E X b, wf_env E -> binds X b E -> wf_b E b.
Proof.
  intros E X b H; revert X b; induction H; intros Y c Hb.
  1: inversion Hb.
  all: apply binds_app_1 in Hb; destruct Hb as [Hb|Hb];
       [apply binds_one_iff in Hb; destruct Hb; subst|];
       apply (wf_b_weaken_head (_ ~ _)); simpl; eauto.
Qed.

Lemma wf_env_binds_sub : forall E X U, wf_env E -> binds X (bind_sub U) E -> wf_typ E U.
Proof. intros. apply (wf_env_binds _ _ _ H H0). Qed.
Lemma wf_env_binds_typ : forall E X U, wf_env E -> binds X (bind_typ U) E -> wf_qtyp E U.
Proof. intros. apply (wf_env_binds _ _ _ H H0). Qed.
Lemma wf_env_binds_qua : forall E X U, wf_env E -> binds X (bind_qua U) E -> wf_qua E U.
Proof. intros. apply (wf_env_binds _ _ _ H H0). Qed.

(* well-formed things are locally closed *)
Lemma wf_qua_qual : forall E Q, wf_qua E Q -> qual Q.
Proof. induction 1; eauto using qual. Qed.

Lemma wf_typ_type_mut :
  (forall E T, wf_typ E T -> type T) /\ (forall E T, wf_qtyp E T -> qtype T).
Proof.
  apply wf_typ_qtyp_ind; intros; eauto using type, qtype, wf_qua_qual.
Qed.
Lemma wf_typ_type : forall E T, wf_typ E T -> type T.
Proof. apply wf_typ_type_mut. Qed.
Lemma wf_qtyp_qtype : forall E T, wf_qtyp E T -> qtype T.
Proof. apply wf_typ_type_mut. Qed.

Lemma wf_qua_lc : forall E Q, wf_qua E Q -> lcq 0 Q.
Proof. eauto using wf_qua_qual, qual_lc. Qed.
Lemma wf_typ_lc : forall E T, wf_typ E T -> lct 0 T.
Proof. eauto using wf_typ_type, type_lc. Qed.
Lemma wf_qtyp_lc : forall E T, wf_qtyp E T -> lcqt 0 T.
Proof. eauto using wf_qtyp_qtype, qtype_lc. Qed.

(* free variables of well-formed things *)
Lemma wf_qua_fv : forall E Q, wf_qua E Q -> forall x, x `in` fv_q Q -> x `in` dom E.
Proof.
  induction 1; intros; simpl in *; try fsetdec;
  try (rewrite union_iff in *; intuition eauto; fail).
  assert (x = X) by fsetdec; subst. eauto using binds_In.
Qed.

Lemma wf_typ_fv_mut :
  (forall E T, wf_typ E T -> forall x, x `in` fv_t T -> x `in` dom E) /\
  (forall E T, wf_qtyp E T -> forall x, x `in` fv_qt T -> x `in` dom E).
Proof.
  apply wf_typ_qtyp_ind; intros; simpl in *; try fsetdec;
  try (rewrite union_iff in *; intuition eauto using wf_qua_fv; fail).
  - assert (x = X) by fsetdec; subst. eauto using binds_In.
  - rewrite union_iff in *. destruct H1; eauto.
    pick fresh Y for (L `union` singleton x).
    assert (x `in` dom (Y ~ bind_sub T1 ++ E)).
    { eapply H0; eauto. apply fv_open_tqt; auto. }
    simpl in H2. fsetdec.
  - rewrite union_iff in *. destruct H0; eauto using wf_qua_fv.
    pick fresh Y for (L `union` singleton x).
    assert (x `in` dom (Y ~ bind_qua T1 ++ E)).
    { eapply H; eauto. apply fv_open_qqt; auto. }
    simpl in H1. fsetdec.
Qed.
Lemma wf_typ_fv : forall E T, wf_typ E T -> forall x, x `in` fv_t T -> x `in` dom E.
Proof. apply wf_typ_fv_mut. Qed.
Lemma wf_qtyp_fv : forall E T, wf_qtyp E T -> forall x, x `in` fv_qt T -> x `in` dom E.
Proof. apply wf_typ_fv_mut. Qed.

Lemma wf_b_fv : forall E b, wf_b E b -> forall x, x `in` fv_b b -> x `in` dom E.
Proof. destruct b; simpl; eauto using wf_typ_fv, wf_qtyp_fv, wf_qua_fv. Qed.

Lemma wf_qua_notin : forall E Q x, wf_qua E Q -> x `notin` dom E -> x `notin` fv_q Q.
Proof. intros. intro. eauto using wf_qua_fv. Qed.
Lemma wf_typ_notin : forall E T x, wf_typ E T -> x `notin` dom E -> x `notin` fv_t T.
Proof. intros. intro. eauto using wf_typ_fv. Qed.
Lemma wf_qtyp_notin : forall E T x, wf_qtyp E T -> x `notin` dom E -> x `notin` fv_qt T.
Proof. intros. intro. eauto using wf_qtyp_fv. Qed.

(* environment surgery *)
Definition same_kind (b b' : binding) : Prop :=
  match b, b' with
  | bind_sub _, bind_sub _ => True
  | bind_typ _, bind_typ _ => True
  | bind_qua _, bind_qua _ => True
  | _, _ => False
  end.

Lemma qincl_mid : forall F X b b' E, same_kind b b' ->
  qincl (F ++ X ~ b ++ E) (F ++ X ~ b' ++ E).
Proof.
  unfold qincl; intros. apply binds_app_1 in H0. destruct H0 as [H0|H0]; eauto.
  apply binds_app_1 in H0. destruct H0 as [H0|H0]; eauto.
  apply binds_one_iff in H0. destruct H0; subst.
  destruct b'; simpl in H; try contradiction. eauto.
Qed.
Lemma tincl_mid : forall F X b b' E, same_kind b b' ->
  tincl (F ++ X ~ b ++ E) (F ++ X ~ b' ++ E).
Proof.
  unfold tincl; intros. apply binds_app_1 in H0. destruct H0 as [H0|H0]; eauto.
  apply binds_app_1 in H0. destruct H0 as [H0|H0]; eauto.
  apply binds_one_iff in H0. destruct H0; subst.
  destruct b'; simpl in H; try contradiction. eauto.
Qed.
Lemma qincl_remove_typ : forall F x U E, qincl (F ++ x ~ bind_typ U ++ E) (F ++ E).
Proof.
  unfold qincl; intros. apply binds_app_1 in H. destruct H as [H|H]; eauto.
  apply binds_app_1 in H. destruct H as [H|H]; eauto.
  apply binds_one_iff in H. destruct H; discriminate.
Qed.
Lemma tincl_remove_typ : forall F x U E, tincl (F ++ x ~ bind_typ U ++ E) (F ++ E).
Proof.
  unfold tincl; intros. apply binds_app_1 in H. destruct H as [H|H]; eauto.
  apply binds_app_1 in H. destruct H as [H|H]; eauto.
  apply binds_one_iff in H. destruct H; discriminate.
Qed.

Lemma wf_env_narrow : forall F E X b b',
  wf_env (F ++ X ~ b ++ E) -> wf_b E b' -> same_kind b b' ->
  wf_env (F ++ X ~ b' ++ E).
Proof.
  induction F as [|[Y c] F]; simpl; intros.
  - apply (wf_env_cons_inv E X b) in H. intuition. apply wf_env_cons; auto.
  - apply (wf_env_cons_inv (F ++ X ~ b ++ E) Y c) in H. destruct H as [? [? ?]].
    apply (wf_env_cons (F ++ X ~ b' ++ E) Y c); eauto.
    all: try (eapply wf_b_transport; eauto using qincl_mid, tincl_mid; fail).
    all: try (simpl_env in *; fsetdec).
Qed.

Lemma wf_env_remove_typ : forall F E x U,
  wf_env (F ++ x ~ bind_typ U ++ E) -> wf_env (F ++ E).
Proof.
  induction F as [|[Y c] F]; simpl; intros.
  - apply (wf_env_cons_inv E x _) in H. intuition.
  - apply (wf_env_cons_inv (F ++ x ~ bind_typ U ++ E) Y c) in H. destruct H as [? [? ?]].
    apply (wf_env_cons (F ++ E) Y c); eauto.
    all: try (eapply wf_b_transport; eauto using qincl_remove_typ, tincl_remove_typ; fail).
    all: try (simpl_env in *; fsetdec).
Qed.

(* substitution in well-formedness *)
Lemma binds_mid_cases : forall (X Z : atom) (b c : binding) (F E : env),
  binds X b (F ++ Z ~ c ++ E) ->
  binds X b F \/ (X = Z /\ b = c) \/ binds X b E.
Proof.
  intros. apply binds_app_1 in H. destruct H; auto.
  apply binds_app_1 in H. destruct H; auto.
  apply binds_one_iff in H. auto.
Qed.

Lemma qincl_subst_tb : forall F Z Q P E,
  qincl (F ++ Z ~ bind_sub Q ++ E) (map (subst_tb Z P) F ++ E).
Proof.
  unfold qincl; intros. apply binds_mid_cases in H. destruct H as [H|[[? ?]|H]].
  - exists R. apply binds_app_2. apply (binds_map_2 _ _ (subst_tb Z P)) in H. auto.
  - discriminate.
  - eauto.
Qed.
Lemma tincl_subst_qb : forall F Z Q R E,
  tincl (F ++ Z ~ bind_qua Q ++ E) (map (subst_qb Z R) F ++ E).
Proof.
  unfold tincl; intros. apply binds_mid_cases in H. destruct H as [H|[[? ?]|H]].
  - exists (subst_qt Z R U). apply binds_app_2. apply (binds_map_2 _ _ (subst_qb Z R)) in H. auto.
  - discriminate.
  - eauto.
Qed.

Lemma wf_qua_subst_qb : forall E' A, wf_qua E' A ->
  forall F E Z Q R, E' = F ++ Z ~ bind_qua Q ++ E -> wf_qua E R ->
  wf_qua (map (subst_qb Z R) F ++ E) (subst_qq Z R A).
Proof.
  induction 1; intros F E0 Z Q R0 Heq HR; subst; simpl; eauto using wf_qua.
  destruct (X == Z); subst.
  - apply wf_qua_weaken_head; auto.
  - apply binds_mid_cases in H. destruct H as [H|[[? ?]|H]].
    + apply (binds_map_2 _ _ (subst_qb Z R0)) in H. simpl in H. eauto using wf_qua.
    + contradiction.
    + eauto using wf_qua.
Qed.

Lemma wf_typ_subst_qb_mut :
  (forall E' T, wf_typ E' T ->
    forall F0 E0 Z0 Q0 R0, E' = F0 ++ Z0 ~ bind_qua Q0 ++ E0 -> wf_qua E0 R0 ->
    wf_typ (map (subst_qb Z0 R0) F0 ++ E0) (subst_qt Z0 R0 T)) /\
  (forall E' T, wf_qtyp E' T ->
    forall F0 E0 Z0 Q0 R0, E' = F0 ++ Z0 ~ bind_qua Q0 ++ E0 -> wf_qua E0 R0 ->
    wf_qtyp (map (subst_qb Z0 R0) F0 ++ E0) (subst_qqt Z0 R0 T)).
Proof.
  apply wf_typ_qtyp_ind; intros; subst; simpl; eauto using wf_typ, wf_qtyp, wf_qua_subst_qb.
  - apply binds_mid_cases in b. destruct b as [H|[[? ?]|H]].
    + apply (binds_map_2 _ _ (subst_qb Z0 R0)) in H. simpl in H. eauto using wf_typ.
    + discriminate.
    + eauto using wf_typ.
  - apply wf_typ_all with (L := L `union` singleton Z0); eauto.
    intros Y Fr. rewrite subst_qqt_open_tqt_var.
    apply (H0 Y ltac:(auto) (Y ~ bind_sub T1 ++ F0) E0 Z0 Q0 R0); auto.
  - apply wf_typ_qall with (L := L `union` singleton Z0); eauto using wf_qua_subst_qb.
    intros Y Fr. rewrite subst_qqt_open_qqt_var; eauto using wf_qua_lc.
    apply (H Y ltac:(auto) (Y ~ bind_qua T1 ++ F0) E0 Z0 Q0 R0); auto.
Qed.
Lemma wf_typ_subst_qb : forall F E Z Q R T,
  wf_typ (F ++ Z ~ bind_qua Q ++ E) T -> wf_qua E R ->
  wf_typ (map (subst_qb Z R) F ++ E) (subst_qt Z R T).
Proof. intros. eapply wf_typ_subst_qb_mut; eauto. Qed.
Lemma wf_qtyp_subst_qb : forall F E Z Q R T,
  wf_qtyp (F ++ Z ~ bind_qua Q ++ E) T -> wf_qua E R ->
  wf_qtyp (map (subst_qb Z R) F ++ E) (subst_qqt Z R T).
Proof. intros. eapply wf_typ_subst_qb_mut; eauto. Qed.

Lemma wf_typ_subst_tb_mut :
  (forall E' T, wf_typ E' T ->
    forall F0 E0 Z0 Q0 P0, E' = F0 ++ Z0 ~ bind_sub Q0 ++ E0 -> wf_typ E0 P0 ->
    wf_typ (map (subst_tb Z0 P0) F0 ++ E0) (subst_tt Z0 P0 T)) /\
  (forall E' T, wf_qtyp E' T ->
    forall F0 E0 Z0 Q0 P0, E' = F0 ++ Z0 ~ bind_sub Q0 ++ E0 -> wf_typ E0 P0 ->
    wf_qtyp (map (subst_tb Z0 P0) F0 ++ E0) (subst_tqt Z0 P0 T)).
Proof.
  apply wf_typ_qtyp_ind; intros; subst; simpl; eauto using wf_typ, wf_qtyp.
  - destruct (X == Z0); subst.
    + apply wf_typ_weaken_head; auto.
    + apply binds_mid_cases in b. destruct b as [H|[[? ?]|H]].
      * apply (binds_map_2 _ _ (subst_tb Z0 P0)) in H. simpl in H. eauto using wf_typ.
      * contradiction.
      * eauto using wf_typ.
  - apply wf_typ_all with (L := L `union` singleton Z0); eauto.
    intros Y Fr. rewrite subst_tqt_open_tqt_var; eauto using wf_typ_lc.
    apply (H0 Y ltac:(auto) (Y ~ bind_sub T1 ++ F0) E0 Z0 Q0 P0); auto.
  - apply wf_typ_qall with (L := L `union` singleton Z0).
    + eapply wf_qua_transport; eauto using qincl_subst_tb.
    + intros Y Fr. rewrite subst_tqt_open_qqt_var; eauto using wf_typ_lc.
      apply (H Y ltac:(auto) (Y ~ bind_qua T1 ++ F0) E0 Z0 Q0 P0); auto.
  - constructor; eauto. eapply wf_qua_transport; eauto using qincl_subst_tb.
Qed.
Lemma wf_typ_subst_tb : forall F E Z Q P T,
  wf_typ (F ++ Z ~ bind_sub Q ++ E) T -> wf_typ E P ->
  wf_typ (map (subst_tb Z P) F ++ E) (subst_tt Z P T).
Proof. intros. eapply wf_typ_subst_tb_mut; eauto. Qed.
Lemma wf_qtyp_subst_tb : forall F E Z Q P T,
  wf_qtyp (F ++ Z ~ bind_sub Q ++ E) T -> wf_typ E P ->
  wf_qtyp (map (subst_tb Z P) F ++ E) (subst_tqt Z P T).
Proof. intros. eapply wf_typ_subst_tb_mut; eauto. Qed.

Lemma wf_env_subst_tb : forall F E Z Q P,
  wf_env (F ++ Z ~ bind_sub Q ++ E) -> wf_typ E P ->
  wf_env (map (subst_tb Z P) F ++ E).
Proof.
  induction F as [|[Y c] F]; simpl; intros.
  - apply (wf_env_cons_inv E Z _) in H. intuition.
  - apply (wf_env_cons_inv (F ++ Z ~ bind_sub Q ++ E) Y c) in H. destruct H as [? [? ?]].
    apply (wf_env_cons (map (subst_tb Z P) F ++ E) Y (subst_tb Z P c)); eauto.
    + destruct c; cbn [wf_b subst_tb] in *; eauto using wf_typ_subst_tb, wf_qtyp_subst_tb.
      eapply wf_qua_transport; eauto using qincl_subst_tb.
    all: try (simpl_env in *; fsetdec).
Qed.

Lemma wf_env_subst_qb : forall F E Z Q R,
  wf_env (F ++ Z ~ bind_qua Q ++ E) -> wf_qua E R ->
  wf_env (map (subst_qb Z R) F ++ E).
Proof.
  induction F as [|[Y c] F]; simpl; intros.
  - apply (wf_env_cons_inv E Z _) in H. intuition.
  - apply (wf_env_cons_inv (F ++ Z ~ bind_qua Q ++ E) Y c) in H. destruct H as [? [? ?]].
    apply (wf_env_cons (map (subst_qb Z R) F ++ E) Y (subst_qb Z R c)); eauto.
    + destruct c; cbn [wf_b subst_qb] in *; eauto using wf_typ_subst_qb, wf_qtyp_subst_qb, wf_qua_subst_qb.
    all: try (simpl_env in *; fsetdec).
Qed.


(* ------------------------------------------------------------------ *)
(* Binding substitution                                                 *)

Lemma subst_tb_fresh : forall Z P b, Z `notin` fv_b b -> subst_tb Z P b = b.
Proof.
  destruct b; simpl; intros; f_equal; auto using subst_tt_fresh, subst_tqt_fresh.
Qed.
Lemma subst_qb_fresh : forall Z R b, Z `notin` fv_b b -> subst_qb Z R b = b.
Proof.
  destruct b; simpl; intros; f_equal;
  auto using subst_qt_fresh, subst_qqt_fresh, subst_qq_fresh.
Qed.

Lemma binds_tail_fresh : forall F Z c E X b,
  wf_env (F ++ Z ~ c ++ E) -> binds X b E -> Z `notin` fv_b b.
Proof.
  intros. pose proof (wf_env_tail _ _ H) as W.
  pose proof (wf_env_uniq _ H) as U.
  apply (wf_env_tail (Z ~ c)) in W.
  assert (Z `notin` dom E) by (eapply fresh_mid_tail; eauto).
  intro. apply H1. eapply wf_b_fv; eauto using wf_env_binds.
Qed.

Lemma binds_subst_tb : forall F Z Q E X b P,
  wf_env (F ++ Z ~ bind_sub Q ++ E) ->
  binds X b (F ++ Z ~ bind_sub Q ++ E) -> X <> Z ->
  binds X (subst_tb Z P b) (map (subst_tb Z P) F ++ E).
Proof.
  intros. apply binds_mid_cases in H0. destruct H0 as [H0|[[? ?]|H0]].
  - apply binds_app_2. apply binds_map_2. auto.
  - contradiction.
  - rewrite subst_tb_fresh; eauto using binds_tail_fresh.
Qed.
Lemma binds_subst_qb : forall F Z Q E X b R,
  wf_env (F ++ Z ~ bind_qua Q ++ E) ->
  binds X b (F ++ Z ~ bind_qua Q ++ E) -> X <> Z ->
  binds X (subst_qb Z R b) (map (subst_qb Z R) F ++ E).
Proof.
  intros. apply binds_mid_cases in H0. destruct H0 as [H0|[[? ?]|H0]].
  - apply binds_app_2. apply binds_map_2. auto.
  - contradiction.
  - rewrite subst_qb_fresh; eauto using binds_tail_fresh.
Qed.

Lemma binds_mid_same : forall F Z c E b,
  wf_env (F ++ Z ~ c ++ E) -> binds Z b (F ++ Z ~ c ++ E) -> b = c.
Proof. intros. eapply binds_mid_eq; eauto using wf_env_uniq. Qed.

Lemma mid_fresh_tail : forall F Z c E,
  wf_env (F ++ Z ~ c ++ E) -> Z `notin` dom E.
Proof. intros. eapply fresh_mid_tail; eauto using wf_env_uniq. Qed.

(* ------------------------------------------------------------------ *)
(* Subqualifying                                                        *)

Lemma subqual_regular : forall E A B, subqual E A B ->
  wf_env E /\ wf_qua E A /\ wf_qua E B.
Proof. induction 1; intuition eauto using wf_qua. Qed.

Lemma subqual_refl : forall E Q, wf_env E -> wf_qua E Q -> subqual E Q Q.
Proof.
  induction 2; eauto using subqual, wf_qua.
  - apply subqual_meet_intro; eauto using subqual.
  - apply subqual_join_elim; eauto using subqual.
Qed.

Lemma subqual_top_inv : forall E C, subqual E qua_top C ->
  forall A, wf_qua E A -> subqual E A C.
Proof.
  intros E C H. remember qua_top as T. induction H; intros; subst;
  try discriminate; eauto using subqual.
Qed.

Lemma subqual_join_inv : forall E A1 A2 C, subqual E (qua_join A1 A2) C ->
  subqual E A1 C /\ subqual E A2 C.
Proof.
  intros. remember (qua_join A1 A2) as J. induction H; subst; try discriminate.
  - inversion H0; subst. split; eauto using subqual.
  - destruct IHsubqual; auto. split; eauto using subqual.
  - destruct IHsubqual; auto. split; eauto using subqual.
  - inversion HeqJ; subst; auto.
  - destruct IHsubqual1; destruct IHsubqual2; auto. split; eauto using subqual.
Qed.

Lemma subqual_trans : forall E A B C, subqual E A B -> subqual E B C -> subqual E A C.
Proof.
  intros E A B C H. revert C. induction H; intros C HBC.
  - apply subqual_top_inv; auto.
  - apply subqual_bot; auto. apply (subqual_regular _ _ _ HBC).
  - auto.
  - eapply subqual_trans_qvar; eauto.
  - apply subqual_join_inv in HBC. destruct HBC. auto.
  - apply subqual_join_inv in HBC. destruct HBC. auto.
  - apply subqual_join_elim; auto.
  - apply subqual_meet_eliml; auto.
  - apply subqual_meet_elimr; auto.
  - remember (qua_meet R1 R2) as M. induction HBC; subst; try discriminate.
    + apply subqual_top; auto. apply (subqual_regular _ _ _ H).
    + apply subqual_join_inl; auto.
    + apply subqual_join_inr; auto.
    + inversion HeqM; subst; auto.
    + inversion HeqM; subst; auto.
    + apply subqual_meet_intro; auto.
Qed.

(* transport of subqualifying along environment changes *)
Definition qrel (E F : env) := forall X R, binds X (bind_qua R) E ->
  binds X (bind_qua R) F \/ exists R', binds X (bind_qua R') F /\ subqual F R' R.

Lemma qrel_qincl : forall E F, qrel E F -> qincl E F.
Proof.
  unfold qrel, qincl; intros. destruct (H _ _ H0) as [?|[? [? ?]]]; eauto.
Qed.
#[export] Hint Resolve qrel_qincl : core.

Lemma subqual_transport : forall E A B, subqual E A B ->
  forall F, wf_env F -> qrel E F -> subqual F A B.
Proof.
  induction 1; intros; eauto using subqual, wf_qua_transport.
  destruct (H2 X R H) as [Hb | [R' [Hb Hs]]].
  - eapply subqual_trans_qvar; eauto.
  - eapply subqual_trans_qvar; eauto using subqual_trans.
Qed.

Lemma qrel_app : forall F E, qrel E (F ++ E).
Proof. unfold qrel; auto. Qed.

Lemma subqual_weaken_head : forall F E A B, subqual E A B -> wf_env (F ++ E) ->
  subqual (F ++ E) A B.
Proof. eauto using subqual_transport, qrel_app. Qed.

Lemma qrel_cons : forall E F X b, qrel E F -> wf_env (X ~ b ++ F) ->
  qrel (X ~ b ++ E) (X ~ b ++ F).
Proof.
  unfold qrel; intros. apply binds_app_1 in H1. destruct H1.
  - left; auto.
  - destruct (H _ _ H1) as [?|[R' [? ?]]]; auto.
    right. exists R'. split; auto. apply (subqual_weaken_head (X ~ b)); auto.
Qed.

Lemma qrel_mid_same : forall F X b b' E,
  (forall R, b <> bind_qua R) -> qrel (F ++ X ~ b ++ E) (F ++ X ~ b' ++ E).
Proof.
  unfold qrel; intros. apply binds_mid_cases in H0. destruct H0 as [?|[[? ?]|?]]; subst; auto.
  exfalso; eapply H; eauto.
Qed.

Lemma qrel_remove_typ : forall F x U E, qrel (F ++ x ~ bind_typ U ++ E) (F ++ E).
Proof.
  unfold qrel; intros. apply binds_mid_cases in H. destruct H as [?|[[? ?]|?]]; auto.
  discriminate.
Qed.

Lemma qrel_narrow : forall F X Q P E,
  wf_env (F ++ X ~ bind_qua P ++ E) -> subqual E P Q ->
  qrel (F ++ X ~ bind_qua Q ++ E) (F ++ X ~ bind_qua P ++ E).
Proof.
  unfold qrel; intros. apply binds_mid_cases in H1. destruct H1 as [?|[[? ?]|?]]; subst; auto.
  inversion H2; subst. right. exists P. split; auto.
  replace (F ++ X ~ bind_qua P ++ E) with ((F ++ X ~ bind_qua P) ++ E)
    by (rewrite app_assoc; auto).
  apply subqual_weaken_head; auto. rewrite app_assoc; auto.
Qed.

Lemma qrel_subst_tb : forall F Z Q P E,
  qrel (F ++ Z ~ bind_sub Q ++ E) (map (subst_tb Z P) F ++ E).
Proof.
  unfold qrel; intros. left. apply binds_mid_cases in H. destruct H as [H|[[? ?]|H]].
  - apply binds_app_2. apply (binds_map_2 _ _ (subst_tb Z P)) in H. auto.
  - discriminate.
  - auto.
Qed.

Lemma subqual_subst_tb : forall F Z Q E P A B,
  subqual (F ++ Z ~ bind_sub Q ++ E) A B -> wf_typ E P ->
  subqual (map (subst_tb Z P) F ++ E) A B.
Proof.
  intros. eapply subqual_transport; eauto using qrel_subst_tb.
  eapply wf_env_subst_tb; eauto. apply (subqual_regular _ _ _ H).
Qed.

Lemma subqual_subst_qb : forall E' A B, subqual E' A B ->
  forall F0 Z0 Q0 E0 R0, E' = F0 ++ Z0 ~ bind_qua Q0 ++ E0 -> subqual E0 R0 Q0 ->
  subqual (map (subst_qb Z0 R0) F0 ++ E0) (subst_qq Z0 R0 A) (subst_qq Z0 R0 B).
Proof.
  intros E' A B H. induction H; intros F0 Z0 Q0 E0 R0 Heq HR; subst; simpl;
  assert (WR : wf_qua E0 R0) by (apply (subqual_regular _ _ _ HR));
  try (assert (WE : wf_env (map (subst_qb Z0 R0) F0 ++ E0))
        by (eapply wf_env_subst_qb; eauto));
  eauto using subqual, wf_qua_subst_qb.
  - destruct (X == Z0); subst.
    + apply subqual_refl; auto. apply wf_qua_weaken_head; auto.
    + apply subqual_refl_qvar; auto. apply (wf_qua_subst_qb _ _ H0 F0 E0 Z0 Q0 R0) in WR; auto.
      simpl in WR. destruct (X == Z0); congruence.
  - assert (WE' : wf_env (F0 ++ Z0 ~ bind_qua Q0 ++ E0)) by (apply (subqual_regular _ _ _ H0)).
    assert (WE : wf_env (map (subst_qb Z0 R0) F0 ++ E0)) by (eapply wf_env_subst_qb; eauto).
    destruct (X == Z0); subst.
    + apply binds_mid_same in H; auto. inversion H; subst.
      specialize (IHsubqual F0 Z0 Q0 E0 R0 eq_refl HR).
      rewrite subst_qq_fresh in IHsubqual.
      * eapply subqual_trans; eauto. apply subqual_weaken_head; auto.
      * assert (Z0 `notin` dom E0) by (eauto using mid_fresh_tail).
        eapply wf_qua_notin; eauto. apply (subqual_regular _ _ _ HR).
    + apply (binds_subst_qb _ _ _ _ _ _ R0) in H; auto.
      simpl in H. eapply subqual_trans_qvar; eauto.
Qed.

(* ------------------------------------------------------------------ *)
(* Concrete qualifiers                                                  *)

Lemma cqua_trans : forall a b c, a ≤ b -> b ≤ c -> a ≤ c.
Proof. intros. inversion H; inversion H0; subst; try discriminate; eauto using cqua_compatible. Qed.

Lemma cqua_top : forall a, a ≤ cqua_top.
Proof. destruct a; constructor. Qed.
Lemma cqua_bot : forall a, cqua_bot ≤ a.
Proof. destruct a; constructor. Qed.

Lemma conc_subqual : forall E A B, subqual E A B ->
  forall a b, concretize A = Some a -> concretize B = Some b -> a ≤ b.
Proof.
  induction 1; intros a b HA HB; simpl in *;
  repeat match goal with
  | H : Some _ = Some _ |- _ => inversion H; subst; clear H
  | H : None = Some _ |- _ => discriminate
  | H : (match concretize ?X with _ => _ end) = Some _ |- _ =>
      destruct (concretize X) as [[|]|] eqn:?
  end;
  repeat match goal with IH : forall a b, _ = Some a -> _ = Some b -> _ |- _ =>
    first [ specialize (IH _ _ eq_refl eq_refl)
          | specialize (IH _ _ eq_refl ltac:(eassumption))
          | specialize (IH _ _ ltac:(eassumption) eq_refl)
          | specialize (IH _ _ ltac:(eassumption) ltac:(eassumption))
          | clear IH ] end;
  repeat match goal with H : _ ≤ _ |- _ => inversion H; subst; clear H end;
  try destruct a; try destruct b; try constructor; try discriminate.
Qed.

Lemma wf_qua_abstractize : forall E t, wf_qua E (abstractize t).
Proof. destruct t; simpl; constructor. Qed.

Lemma conc_abstractize : forall E Q t, wf_env E -> wf_qua E Q -> concretize Q = Some t ->
  subqual E Q (abstractize t) /\ subqual E (abstractize t) Q.
Proof.
  intros E Q; induction Q; intros t WE WQ HC; simpl in *; try discriminate;
  inversion WQ; subst.
  - inversion HC; subst; simpl; split; eauto using subqual, wf_qua.
  - destruct (concretize Q1) as [[|]|] eqn:E1; try discriminate.
    + destruct (IHQ1 _ WE H2 eq_refl) as [A1 B1]. simpl in *.
      destruct (IHQ2 _ WE H3 HC) as [A2 B2]. simpl in *.
      split.
      * apply subqual_meet_elimr; auto.
      * apply subqual_meet_intro; auto.
        apply subqual_trans with (B := qua_top); [|exact B1].
        apply subqual_top; auto using wf_qua_abstractize.
    + inversion HC; subst. simpl.
      destruct (IHQ1 _ WE H2 eq_refl) as [A1 B1]. simpl in *.
      split.
      * apply subqual_meet_eliml; auto.
      * apply subqual_bot; eauto using wf_qua.
  - destruct (concretize Q1) as [[|]|] eqn:E1; try discriminate.
    + inversion HC; subst. simpl.
      destruct (IHQ1 _ WE H2 eq_refl) as [A1 B1]. simpl in *.
      split.
      * apply subqual_top; eauto using wf_qua.
      * apply subqual_join_inl; auto.
    + destruct (IHQ1 _ WE H2 eq_refl) as [A1 B1]. simpl in *.
      destruct (IHQ2 _ WE H3 HC) as [A2 B2]. simpl in *.
      split.
      * apply subqual_join_elim; auto.
        apply subqual_trans with (B := qua_bot); [exact A1|].
        apply subqual_bot; auto using wf_qua_abstractize.
      * apply subqual_join_inr; auto.
  - inversion HC; subst; simpl; split; eauto using subqual, wf_qua.
Qed.

Lemma wf_qua_empty_conc : forall Q, wf_qua empty Q -> exists q, concretize Q = Some q.
Proof.
  intros. remember empty as E. induction H; subst; simpl; eauto.
  - apply binds_nil_iff in H. contradiction.
  - destruct IHwf_qua1 as [[|] E1]; auto; rewrite E1; eauto.
  - destruct IHwf_qua1 as [[|] E1]; auto; rewrite E1; eauto.
Qed.

Lemma conc_abstractize_id : forall t, concretize (abstractize t) = Some t.
Proof. destruct t; reflexivity. Qed.


Lemma barrier_compatible_mono : forall c s s', barrier_compatible c s -> s' ≤ s ->
  barrier_compatible c s'.
Proof.
  induction 1; intros; eauto using barrier_compatible, cqua_trans.
Qed.



(* ------------------------------------------------------------------ *)
(* Subtyping                                                            *)

Scheme sub_ind' := Induction for sub Sort Prop
  with subqtype_ind' := Induction for subqtype Sort Prop.
Combined Scheme sub_subqtype_ind from sub_ind', subqtype_ind'.

Lemma wf_typ_rebind_nil : forall X b b' E T, same_kind b b' ->
  wf_qtyp (X ~ b ++ E) T -> wf_qtyp (X ~ b' ++ E) T.
Proof.
  intros. eapply wf_qtyp_transport; eauto.
  apply (qincl_mid nil); auto. apply (tincl_mid nil); auto.
Qed.

Ltac sq_reg := match goal with Hs : subqual _ _ _ |- _ => apply (subqual_regular _ _ _ Hs) end.

Lemma sub_regular_mut :
  (forall E S T, sub E S T -> wf_env E /\ wf_typ E S /\ wf_typ E T) /\
  (forall E S T, subqtype E S T -> wf_env E /\ wf_qtyp E S /\ wf_qtyp E T).
Proof.
  apply sub_subqtype_ind; intros; intuition eauto using wf_typ, wf_qtyp.
  - apply wf_typ_all with (L := L); auto. intros Y HY.
    match goal with IH : forall X, _ -> _ /\ _ /\ _ |- _ =>
      destruct (IH Y HY) as [_ [W _]] end.
    eapply wf_typ_rebind_nil with (b := bind_sub T1); [simpl; auto | exact W].
  - apply wf_typ_all with (L := L); auto. intros Y HY.
    match goal with IH : forall X, _ -> _ /\ _ /\ _ |- _ =>
      destruct (IH Y HY) as [_ [_ W]] end. auto.
  - sq_reg.
  - apply wf_typ_qall with (L := L); auto. sq_reg. intros Y HY.
    match goal with IH : forall X, _ -> _ /\ _ /\ _ |- _ =>
      destruct (IH Y HY) as [_ [W _]] end.
    eapply wf_typ_rebind_nil with (b := bind_qua T1); [simpl; auto | exact W].
  - apply wf_typ_qall with (L := L); auto. sq_reg. intros Y HY.
    match goal with IH : forall X, _ -> _ /\ _ /\ _ |- _ =>
      destruct (IH Y HY) as [_ [_ W]] end. auto.
  - constructor; auto. sq_reg.
  - constructor; auto. sq_reg.
Qed.

Lemma sub_regular : forall E S T, sub E S T -> wf_env E /\ wf_typ E S /\ wf_typ E T.
Proof. apply sub_regular_mut. Qed.
Lemma subqtype_regular : forall E S T, subqtype E S T -> wf_env E /\ wf_qtyp E S /\ wf_qtyp E T.
Proof. apply sub_regular_mut. Qed.

Lemma sub_refl_mut :
  (forall E T, wf_typ E T -> wf_env E -> sub E T T) /\
  (forall E T, wf_qtyp E T -> wf_env E -> subqtype E T T).
Proof.
  apply wf_typ_qtyp_ind; intros; eauto using sub, subqtype, wf_typ.
  - apply sub_all with (L := L `union` dom E); auto. intros.
    apply H0; auto. apply wf_env_cons; auto.
  - apply sub_qall with (L := L `union` dom E); auto using subqual_refl. intros.
    apply H; auto. apply wf_env_cons; auto.
  - constructor; auto using subqual_refl.
Qed.
Lemma sub_refl : forall E T, wf_env E -> wf_typ E T -> sub E T T.
Proof. intros. apply sub_refl_mut; auto. Qed.
Lemma subqtype_refl : forall E T, wf_env E -> wf_qtyp E T -> subqtype E T T.
Proof. intros. apply sub_refl_mut; auto. Qed.

(* weakening-style transport *)
Definition tsame (E F : env) := forall X U, binds X (bind_sub U) E -> binds X (bind_sub U) F.

Lemma tsame_tincl : forall E F, tsame E F -> tincl E F.
Proof. unfold tsame, tincl; eauto. Qed.
Lemma tsame_cons : forall E F X b, tsame E F -> tsame (X ~ b ++ E) (X ~ b ++ F).
Proof.
  unfold tsame; intros. apply binds_app_1 in H0. destruct H0; auto.
Qed.
#[export] Hint Resolve tsame_tincl tsame_cons : core.

Lemma sub_weaken_mut :
  (forall E S T, sub E S T -> forall F, wf_env F -> qrel E F -> tsame E F -> sub F S T) /\
  (forall E S T, subqtype E S T -> forall F, wf_env F -> qrel E F -> tsame E F -> subqtype F S T).
Proof.
  apply sub_subqtype_ind; intros;
  eauto using sub, subqtype, wf_typ_transport, subqual_transport, qrel_qincl.
  - apply sub_all with (L := L `union` dom F); eauto. intros.
    assert (wf_typ F T1) by (eapply (sub_regular F T1 S1); eauto).
    apply H0; auto using wf_env_cons, qrel_cons.
  - assert (wf_qua F T1) by (eapply (subqual_regular F T1 S1); eauto using subqual_transport).
    apply sub_qall with (L := L `union` dom F); eauto using subqual_transport. intros.
    apply H; auto using wf_env_cons, qrel_cons.
Qed.

Lemma sub_weaken_head : forall F E S T, sub E S T -> wf_env (F ++ E) -> sub (F ++ E) S T.
Proof. intros. eapply sub_weaken_mut; eauto using qrel_app. unfold tsame; auto. Qed.
Lemma subqtype_weaken_head : forall F E S T, subqtype E S T -> wf_env (F ++ E) ->
  subqtype (F ++ E) S T.
Proof. intros. eapply sub_weaken_mut; eauto using qrel_app. unfold tsame; auto. Qed.

(* general transport, allowing narrowing of type bounds *)
Definition transitivity_on (Q : typ) := forall E S T, sub E S Q -> sub E Q T -> sub E S T.

Definition trel (E F : env) := forall X U, binds X (bind_sub U) E ->
  binds X (bind_sub U) F \/
  exists U', binds X (bind_sub U') F /\ sub F U' U /\ transitivity_on U.

Lemma trel_tincl : forall E F, trel E F -> tincl E F.
Proof.
  unfold trel, tincl; intros. destruct (H _ _ H0) as [?|[? [? ?]]]; eauto.
Qed.
#[export] Hint Resolve trel_tincl : core.

Lemma trel_cons : forall E F X b, trel E F -> wf_env (X ~ b ++ F) ->
  trel (X ~ b ++ E) (X ~ b ++ F).
Proof.
  unfold trel; intros. apply binds_app_1 in H1. destruct H1.
  - left; auto.
  - destruct (H _ _ H1) as [?|[U' [? [? ?]]]]; auto.
    right. exists U'. split; auto. split; auto. apply (sub_weaken_head (X ~ b)); auto.
Qed.

Lemma sub_transport_mut :
  (forall E S T, sub E S T -> forall F, wf_env F -> qrel E F -> trel E F -> sub F S T) /\
  (forall E S T, subqtype E S T -> forall F, wf_env F -> qrel E F -> trel E F -> subqtype F S T).
Proof.
  apply sub_subqtype_ind; intros;
  eauto using sub, subqtype, wf_typ_transport, subqual_transport, qrel_qincl.
  - match goal with Ht : trel _ _, Hb : binds X (bind_sub U) _ |- _ =>
      destruct (Ht X U Hb) as [?|[U' [? [? Htr]]]] end;
    [ eauto using sub | eapply sub_trans_tvar; [eassumption | eapply Htr; eauto] ].
  - apply sub_all with (L := L `union` dom F); eauto. intros.
    assert (wf_typ F T1) by (eapply (sub_regular F T1 S1); eauto).
    apply H0; auto using wf_env_cons, qrel_cons, trel_cons.
  - assert (wf_qua F T1) by (eapply (subqual_regular F T1 S1); eauto using subqual_transport).
    apply sub_qall with (L := L `union` dom F); eauto using subqual_transport. intros.
    apply H; auto using wf_env_cons, qrel_cons, trel_cons.
Qed.

Lemma sub_transport : forall E S T, sub E S T -> forall F, wf_env F -> qrel E F -> trel E F -> sub F S T.
Proof. apply sub_transport_mut. Qed.
Lemma subqtype_transport : forall E S T, subqtype E S T -> forall F, wf_env F -> qrel E F -> trel E F ->
  subqtype F S T.
Proof. apply sub_transport_mut. Qed.

Lemma trel_same : forall E F, tsame E F -> trel E F.
Proof. unfold tsame, trel; auto. Qed.

Lemma tsame_mid_qua : forall F X Q P E,
  tsame (F ++ X ~ bind_qua Q ++ E) (F ++ X ~ bind_qua P ++ E).
Proof.
  unfold tsame; intros. apply binds_mid_cases in H. destruct H as [?|[[? ?]|?]]; auto.
  discriminate.
Qed.

Lemma subqtype_narrow_qua : forall F X Q P E S T,
  subqtype (F ++ X ~ bind_qua Q ++ E) S T -> subqual E P Q ->
  subqtype (F ++ X ~ bind_qua P ++ E) S T.
Proof.
  intros.
  assert (wf_env (F ++ X ~ bind_qua P ++ E)).
  { eapply wf_env_narrow. apply (subqtype_regular _ _ _ H). simpl. apply (subqual_regular _ _ _ H0).
    simpl; auto. }
  eapply subqtype_transport; eauto using qrel_narrow, trel_same, tsame_mid_qua.
Qed.

Lemma trel_narrow : forall F Z Q P E,
  wf_env (F ++ Z ~ bind_sub P ++ E) -> sub E P Q -> transitivity_on Q ->
  trel (F ++ Z ~ bind_sub Q ++ E) (F ++ Z ~ bind_sub P ++ E).
Proof.
  unfold trel; intros. apply binds_mid_cases in H2. destruct H2 as [?|[[? ?]|?]]; subst; auto.
  inversion H3; subst. right. exists P. split; auto. split; auto.
  rewrite <- app_assoc. apply sub_weaken_head; auto. rewrite app_assoc; auto.
Qed.

Lemma subqtype_narrowing_aux : forall Q F E Z P S T,
  transitivity_on Q ->
  subqtype (F ++ Z ~ bind_sub Q ++ E) S T ->
  sub E P Q ->
  subqtype (F ++ Z ~ bind_sub P ++ E) S T.
Proof.
  intros.
  assert (wf_env (F ++ Z ~ bind_sub P ++ E)).
  { eapply wf_env_narrow. apply (subqtype_regular _ _ _ H0). simpl. apply (sub_regular _ _ _ H1).
    simpl; auto. }
  eapply subqtype_transport; eauto using trel_narrow.
  apply qrel_mid_same. intros; discriminate.
Qed.

Definition qtransitivity_on (Q : qtyp) := forall E S T,
  subqtype E S Q -> subqtype E Q T -> subqtype E S T.

Ltac top_case :=
  apply sub_top; [ solve [auto] |
  match goal with |- wf_typ ?E ?S =>
    let HH := fresh in
    assert (HH : exists M, sub E S M) by
      (eexists; solve [first [eapply sub_arrow | eapply sub_all | eapply sub_qall
                             | eapply sub_sum | eapply sub_pair]; eauto]);
    destruct HH as [? HH]; apply (sub_regular _ _ _ HH)
  end ].

Lemma sub_transitivity_mut :
  (forall Q, type Q -> transitivity_on Q) /\ (forall Q, qtype Q -> qtransitivity_on Q).
Proof.
  apply type_qtype_ind; unfold transitivity_on, qtransitivity_on; intros;
  match goal with
  | HS : sub _ _ ?M, HT : sub _ ?M _ |- _ => rename HS into HS0; rename HT into HT0
  | HS : subqtype _ _ ?M, HT : subqtype _ ?M _ |- _ => rename HS into HS0; rename HT into HT0
  end.
  - (* top *)
    inversion HT0; subst; auto.
  - (* var *)
    remember (typ_fvar X) as M. induction HS0; subst; try discriminate; eauto using sub.
  - (* arrow *)
    remember (typ_arrow T1 T2) as M. induction HS0; subst; try discriminate; eauto using sub.
    inversion HeqM; subst.
    inversion HT0; subst.
    + top_case.
    + apply sub_arrow; eauto.
  - (* all *)
    remember (typ_all T1 T2) as M. induction HS0; subst; try discriminate; eauto using sub.
    inversion HeqM; subst.
    inversion HT0; subst.
    + top_case.
    + apply sub_all with (L := L `union` L0 `union` L1); eauto.
      intros Y HY.
      eapply H0; eauto.
      apply (subqtype_narrowing_aux T1 nil); simpl; auto;
      match goal with Hb : forall X, X `notin` L0 -> _ |- _ => apply Hb; fsetdec end.
  - (* qall *)
    remember (typ_qall Q T) as M. induction HS0; subst; try discriminate; eauto using sub.
    inversion HeqM; subst.
    inversion HT0; subst.
    + top_case.
    + apply sub_qall with (L := L `union` L0 `union` L1); eauto using subqual_trans.
      intros Y HY.
      eapply H; eauto.
      eapply (subqtype_narrow_qua nil); simpl; eauto;
      match goal with Hb : forall X, X `notin` L0 -> _ |- _ => apply Hb; fsetdec end.
  - (* sum *)
    remember (typ_sum T1 T2) as M. induction HS0; subst; try discriminate; eauto using sub.
    inversion HeqM; subst.
    inversion HT0; subst.
    + top_case.
    + apply sub_sum; eauto.
  - (* pair *)
    remember (typ_pair T1 T2) as M. induction HS0; subst; try discriminate; eauto using sub.
    inversion HeqM; subst.
    inversion HT0; subst.
    + top_case.
    + apply sub_pair; eauto.
  - (* qtyp *)
    inversion HS0; subst. inversion HT0; subst.
    constructor; eauto using subqual_trans.
Qed.

Lemma sub_trans : forall E S Q T, sub E S Q -> sub E Q T -> sub E S T.
Proof.
  intros. eapply (proj1 sub_transitivity_mut); eauto.
  eapply wf_typ_type. apply (sub_regular _ _ _ H).
Qed.
Lemma subqtype_trans : forall E S Q T, subqtype E S Q -> subqtype E Q T -> subqtype E S T.
Proof.
  intros. eapply (proj2 sub_transitivity_mut); eauto.
  eapply wf_qtyp_qtype. apply (subqtype_regular _ _ _ H).
Qed.

(* substitution for subtyping *)
Lemma sub_subst_tb_mut :
  (forall E' S T, sub E' S T ->
    forall F0 Z0 Q0 E0 P0, E' = F0 ++ Z0 ~ bind_sub Q0 ++ E0 -> sub E0 P0 Q0 ->
    sub (map (subst_tb Z0 P0) F0 ++ E0) (subst_tt Z0 P0 S) (subst_tt Z0 P0 T)) /\
  (forall E' S T, subqtype E' S T ->
    forall F0 Z0 Q0 E0 P0, E' = F0 ++ Z0 ~ bind_sub Q0 ++ E0 -> sub E0 P0 Q0 ->
    subqtype (map (subst_tb Z0 P0) F0 ++ E0) (subst_tqt Z0 P0 S) (subst_tqt Z0 P0 T)).
Proof.
  apply sub_subqtype_ind.
  - intros E S HwE HwS F0 Z0 Q0 E0 P0 Heq HP; subst. simpl.
    assert (WP : wf_typ E0 P0) by (apply (sub_regular _ _ _ HP)).
    apply sub_top; eauto using wf_env_subst_tb, wf_typ_subst_tb.
  - intros E X HwE HwX F0 Z0 Q0 E0 P0 Heq HP; subst. simpl.
    assert (WP : wf_typ E0 P0) by (apply (sub_regular _ _ _ HP)).
    assert (WE : wf_env (map (subst_tb Z0 P0) F0 ++ E0)) by eauto using wf_env_subst_tb.
    destruct (X == Z0); subst.
    + apply sub_refl; auto. apply wf_typ_weaken_head; auto.
    + apply sub_refl_tvar; auto.
      apply (wf_typ_subst_tb _ _ _ _ P0) in HwX; auto. simpl in HwX.
      destruct (X == Z0); congruence.
  - intros U E T X Hb Hs IH F0 Z0 Q0 E0 P0 Heq HP; subst. simpl.
    assert (WP : wf_typ E0 P0) by (apply (sub_regular _ _ _ HP)).
    assert (WE' : wf_env (F0 ++ Z0 ~ bind_sub Q0 ++ E0)) by (apply (sub_regular _ _ _ Hs)).
    assert (WE : wf_env (map (subst_tb Z0 P0) F0 ++ E0)) by eauto using wf_env_subst_tb.
    specialize (IH F0 Z0 Q0 E0 P0 eq_refl HP).
    destruct (X == Z0); subst.
    + apply binds_mid_same in Hb; auto. inversion Hb; subst.
      rewrite subst_tt_fresh in IH.
      * eapply sub_trans; eauto. apply sub_weaken_head; auto.
      * assert (Z0 `notin` dom E0) by (eauto using mid_fresh_tail).
        eapply wf_typ_notin; eauto. apply (sub_regular _ _ _ HP).
    + apply (binds_subst_tb _ _ _ _ _ _ P0) in Hb; auto.
      simpl in Hb. eapply sub_trans_tvar; eauto.
  - intros E S1 S2 T1 T2 H1 IH1 H2 IH2 F0 Z0 Q0 E0 P0 Heq HP; subst. simpl.
    apply sub_arrow; eauto.
  - intros L E S1 S2 T1 T2 Hs IHs Hb IHb F0 Z0 Q0 E0 P0 Heq HP; subst. simpl.
    assert (WP : wf_typ E0 P0) by (apply (sub_regular _ _ _ HP)).
    apply sub_all with (L := L `union` singleton Z0); eauto.
    intros Y HY.
    rewrite 2 subst_tqt_open_tqt_var; eauto using wf_typ_lc.
    apply (IHb Y ltac:(auto) (Y ~ bind_sub T1 ++ F0) Z0 Q0 E0 P0); auto.
  - intros L E S1 S2 T1 T2 Hq Hb IHb F0 Z0 Q0 E0 P0 Heq HP; subst. simpl.
    assert (WP : wf_typ E0 P0) by (apply (sub_regular _ _ _ HP)).
    apply sub_qall with (L := L `union` singleton Z0); eauto using subqual_subst_tb.
    intros Y HY.
    rewrite 2 subst_tqt_open_qqt_var; eauto using wf_typ_lc.
    apply (IHb Y ltac:(auto) (Y ~ bind_qua T1 ++ F0) Z0 Q0 E0 P0); auto.
  - intros E S1 S2 T1 T2 H1 IH1 H2 IH2 F0 Z0 Q0 E0 P0 Heq HP; subst. simpl.
    apply sub_sum; eauto.
  - intros E S1 S2 T1 T2 H1 IH1 H2 IH2 F0 Z0 Q0 E0 P0 Heq HP; subst. simpl.
    apply sub_pair; eauto.
  - intros E Q1 T1 Q2 T2 Hq Hs IHs F0 Z0 Q0 E0 P0 Heq HP; subst. simpl.
    assert (WP : wf_typ E0 P0) by (apply (sub_regular _ _ _ HP)).
    constructor; eauto using subqual_subst_tb.
Qed.

Lemma sub_subst_tb : forall F Z Q E P S T,
  sub (F ++ Z ~ bind_sub Q ++ E) S T -> sub E P Q ->
  sub (map (subst_tb Z P) F ++ E) (subst_tt Z P S) (subst_tt Z P T).
Proof. intros. eapply sub_subst_tb_mut; eauto. Qed.
Lemma subqtype_subst_tb : forall F Z Q E P S T,
  subqtype (F ++ Z ~ bind_sub Q ++ E) S T -> sub E P Q ->
  subqtype (map (subst_tb Z P) F ++ E) (subst_tqt Z P S) (subst_tqt Z P T).
Proof. intros. eapply sub_subst_tb_mut; eauto. Qed.

Lemma sub_subst_qb_mut :
  (forall E' S T, sub E' S T ->
    forall F0 Z0 Q0 E0 R0, E' = F0 ++ Z0 ~ bind_qua Q0 ++ E0 -> subqual E0 R0 Q0 ->
    sub (map (subst_qb Z0 R0) F0 ++ E0) (subst_qt Z0 R0 S) (subst_qt Z0 R0 T)) /\
  (forall E' S T, subqtype E' S T ->
    forall F0 Z0 Q0 E0 R0, E' = F0 ++ Z0 ~ bind_qua Q0 ++ E0 -> subqual E0 R0 Q0 ->
    subqtype (map (subst_qb Z0 R0) F0 ++ E0) (subst_qqt Z0 R0 S) (subst_qqt Z0 R0 T)).
Proof.
  apply sub_subqtype_ind.
  - intros E S HwE HwS F0 Z0 Q0 E0 R0 Heq HR; subst. simpl.
    assert (WR : wf_qua E0 R0) by (apply (subqual_regular _ _ _ HR)).
    apply sub_top; eauto using wf_env_subst_qb, wf_typ_subst_qb.
  - intros E X HwE HwX F0 Z0 Q0 E0 R0 Heq HR; subst. simpl.
    assert (WR : wf_qua E0 R0) by (apply (subqual_regular _ _ _ HR)).
    apply sub_refl_tvar; eauto using wf_env_subst_qb.
    apply (wf_typ_subst_qb _ _ _ _ R0) in HwX; auto.
  - intros U E T X Hb Hs IH F0 Z0 Q0 E0 R0 Heq HR; subst. simpl.
    assert (WE' : wf_env (F0 ++ Z0 ~ bind_qua Q0 ++ E0)) by (apply (sub_regular _ _ _ Hs)).
    specialize (IH F0 Z0 Q0 E0 R0 eq_refl HR).
    destruct (X == Z0); subst.
    + apply binds_mid_same in Hb; auto. discriminate.
    + apply (binds_subst_qb _ _ _ _ _ _ R0) in Hb; auto.
      simpl in Hb. eapply sub_trans_tvar; eauto.
  - intros E S1 S2 T1 T2 H1 IH1 H2 IH2 F0 Z0 Q0 E0 R0 Heq HR; subst. simpl.
    apply sub_arrow; eauto.
  - intros L E S1 S2 T1 T2 Hs IHs Hb IHb F0 Z0 Q0 E0 R0 Heq HR; subst. simpl.
    apply sub_all with (L := L `union` singleton Z0); eauto.
    intros Y HY.
    rewrite 2 subst_qqt_open_tqt_var.
    apply (IHb Y ltac:(auto) (Y ~ bind_sub T1 ++ F0) Z0 Q0 E0 R0); auto.
  - intros L E S1 S2 T1 T2 Hq Hb IHb F0 Z0 Q0 E0 R0 Heq HR; subst. simpl.
    assert (WR : wf_qua E0 R0) by (apply (subqual_regular _ _ _ HR)).
    apply sub_qall with (L := L `union` singleton Z0).
    + eapply subqual_subst_qb; eauto.
    + intros Y HY.
      rewrite 2 subst_qqt_open_qqt_var; eauto using wf_qua_lc.
      apply (IHb Y ltac:(auto) (Y ~ bind_qua T1 ++ F0) Z0 Q0 E0 R0); auto.
  - intros E S1 S2 T1 T2 H1 IH1 H2 IH2 F0 Z0 Q0 E0 R0 Heq HR; subst. simpl.
    apply sub_sum; eauto.
  - intros E S1 S2 T1 T2 H1 IH1 H2 IH2 F0 Z0 Q0 E0 R0 Heq HR; subst. simpl.
    apply sub_pair; eauto.
  - intros E Q1 T1 Q2 T2 Hq Hs IHs F0 Z0 Q0 E0 R0 Heq HR; subst. simpl.
    constructor; eauto. eapply subqual_subst_qb; eauto.
Qed.

Lemma sub_subst_qb : forall F Z Q E R S T,
  sub (F ++ Z ~ bind_qua Q ++ E) S T -> subqual E R Q ->
  sub (map (subst_qb Z R) F ++ E) (subst_qt Z R S) (subst_qt Z R T).
Proof. intros. eapply sub_subst_qb_mut; eauto. Qed.
Lemma subqtype_subst_qb : forall F Z Q E R S T,
  subqtype (F ++ Z ~ bind_qua Q ++ E) S T -> subqual E R Q ->
  subqtype (map (subst_qb Z R) F ++ E) (subst_qqt Z R S) (subst_qqt Z R T).
Proof. intros. eapply sub_subst_qb_mut; eauto. Qed.



(* ------------------------------------------------------------------ *)
(* Typing: regularity                                                   *)

Lemma qincl_head_nonqua : forall X b E, (forall R, b <> bind_qua R) -> qincl (X ~ b ++ E) E.
Proof.
  unfold qincl; intros. apply binds_app_1 in H0. destruct H0; eauto.
  apply binds_one_iff in H0. destruct H0; subst. exfalso; eapply H; eauto.
Qed.
Lemma tincl_head_nonsub : forall X b E, (forall U, b <> bind_sub U) -> tincl (X ~ b ++ E) E.
Proof.
  unfold tincl; intros. apply binds_app_1 in H0. destruct H0; eauto.
  apply binds_one_iff in H0. destruct H0; subst. exfalso; eapply H; eauto.
Qed.

Lemma wf_qua_strip : forall X b E Q, wf_qua (X ~ b ++ E) Q ->
  (forall R, b <> bind_qua R) -> wf_qua E Q.
Proof. intros. eapply wf_qua_transport; eauto using qincl_head_nonqua. Qed.
Lemma wf_qtyp_strip_typ : forall x U E T, wf_qtyp (x ~ bind_typ U ++ E) T -> wf_qtyp E T.
Proof.
  intros. eapply wf_qtyp_transport; eauto.
  apply qincl_head_nonqua; intros; discriminate.
  apply tincl_head_nonsub; intros; discriminate.
Qed.

Ltac split4 := split; [|split; [|split]].
Ltac inv_wf := repeat match goal with
  | H : wf_qtyp _ (qtyp_qtyp _ _) |- _ => inversion H; subst; clear H
  | H : wf_typ _ (typ_arrow _ _) |- _ => inversion H; subst; clear H
  | H : wf_typ _ (typ_sum _ _) |- _ => inversion H; subst; clear H
  | H : wf_typ _ (typ_pair _ _) |- _ => inversion H; subst; clear H
  | H : wf_typ _ (typ_all _ _) |- _ => inversion H; subst; clear H
  | H : wf_typ _ (typ_qall _ _) |- _ => inversion H; subst; clear H
  end.

Lemma typing_regular : forall E Q e T, typing E Q e T ->
  wf_env E /\ wf_qua E Q /\ expr e /\ wf_qtyp E T.
Proof.
  induction 1.
  - (* var *)
    split4; eauto using wf_qua, expr, wf_env_binds_typ.
  - (* abs *)
    pick fresh x. destruct (H0 x ltac:(auto)) as [W [WQ [_ WT]]].
    apply (wf_env_cons_inv E x) in W. destruct W as [WE [WV _]]. simpl in WV.
    assert (wf_qua E P) by (eapply wf_qua_strip; eauto; intros; discriminate).
    split4; eauto using wf_qua.
    + apply expr_abs with (L := L); eauto using wf_qua_qual, wf_qtyp_qtype.
      intros y Hy. destruct (H0 y Hy) as [_ [_ [? _]]]; auto.
    + apply wf_qtyp_qtyp; [auto | apply wf_typ_arrow; [auto | eapply wf_qtyp_strip_typ; eauto]].
  - (* app *)
    destruct IHtyping1 as [? [? [? W1]]]. destruct IHtyping2 as [? [? [? W2]]].
    inv_wf.
    split4; eauto using expr.
  - (* tabs *)
    pick fresh X. destruct (H0 X ltac:(auto)) as [W [WQ [_ WT]]].
    apply (wf_env_cons_inv E X) in W. destruct W as [WE [WV _]]. simpl in WV.
    assert (wf_qua E P) by (eapply wf_qua_strip; eauto; intros; discriminate).
    split4; eauto using wf_qua.
    + apply expr_tabs with (L := L); eauto using wf_qua_qual, wf_typ_type.
      intros Y HY. destruct (H0 Y HY) as [_ [_ [? _]]]; auto.
    + constructor; auto. apply wf_typ_all with (L := L); auto.
      intros Y HY. destruct (H0 Y HY) as [_ [_ [_ ?]]]; auto.
  - (* tapp *)
    destruct IHtyping as [WE [WQ [Ee W1]]].
    destruct (sub_regular _ _ _ H0) as [_ [WT _]].
    inv_wf.
    split4; eauto using expr, wf_typ_type.
    pick fresh X.
    rewrite (subst_tqt_intro X); eauto using wf_typ_lc.
    apply (wf_qtyp_subst_tb nil E X T1 T); simpl; auto. apply H7; fsetdec.
  - (* qabs *)
    pick fresh X. destruct (H1 X ltac:(auto)) as [W [WQ [_ WT]]].
    apply (wf_env_cons_inv E X) in W. destruct W as [WE [WV _]]. simpl in WV.
    split4; eauto using wf_qua.
    + apply expr_qabs with (L := L); eauto using wf_qua_qual.
      intros Y HY. destruct (H1 Y HY) as [_ [_ [? _]]]; auto.
    + constructor; auto. apply wf_typ_qall with (L := L); auto.
      intros Y HY. destruct (H1 Y HY) as [_ [_ [_ ?]]]; auto.
  - (* qapp *)
    destruct IHtyping as [WE [WQ [Ee W1]]].
    inv_wf.
    split4; eauto using expr, wf_qua_qual.
    pick fresh X.
    rewrite (subst_qqt_intro X); eauto using wf_qua_lc.
    apply (wf_qtyp_subst_qb nil E X Q1 Q); simpl; auto. apply H7; fsetdec.
  - (* sub *)
    destruct IHtyping as [WE [WQ [Ee W1]]].
    split4; auto. apply (subqtype_regular _ _ _ H0).
  - (* subqual *)
    destruct IHtyping as [WE [WQ [Ee W1]]].
    split4; auto. apply (subqual_regular _ _ _ H0).
  - (* let *)
    destruct IHtyping as [WE [WQ [Ee W1]]].
    pick fresh x. destruct (H1 x ltac:(auto)) as [_ [_ [_ WT]]].
    split4; eauto using wf_qtyp_strip_typ.
    apply expr_let with (L := L); auto.
    intros y Hy. destruct (H1 y Hy) as [_ [_ [? _]]]; auto.
  - (* inl *)
    destruct IHtyping as [WE [WQ [Ee W1]]].
    split4; eauto using expr, wf_qua_qual, wf_qtyp, wf_typ.
  - (* inr *)
    destruct IHtyping as [WE [WQ [Ee W1]]].
    split4; eauto using expr, wf_qua_qual, wf_qtyp, wf_typ.
  - (* case *)
    destruct IHtyping as [WE [WQ [Ee W1]]].
    pick fresh x. destruct (H1 x ltac:(auto)) as [_ [_ [_ WT]]].
    split4; eauto using wf_qtyp_strip_typ.
    apply expr_case with (L := L); auto.
    + intros y Hy. destruct (H1 y Hy) as [_ [_ [? _]]]; auto.
    + intros y Hy. destruct (H3 y Hy) as [_ [_ [? _]]]; auto.
  - (* pair *)
    destruct IHtyping1 as [WE [WQ [Ee W1]]].
    destruct IHtyping2 as [_ [_ [Ee2 W2]]].
    split4; eauto using expr, wf_qua_qual, wf_qtyp, wf_typ.
  - (* first *)
    destruct IHtyping as [WE [WQ [Ee W1]]].
    inv_wf.
    split4; eauto using expr.
  - (* second *)
    destruct IHtyping as [WE [WQ [Ee W1]]].
    inv_wf.
    split4; eauto using expr.
  - (* upqual *)
    destruct IHtyping as [WE [WQ [Ee W1]]].
    destruct (subqual_regular _ _ _ H0) as [_ [_ WP]].
    inv_wf.
    split4; eauto using expr, wf_qua_qual, wf_qtyp.
  - (* check *)
    destruct IHtyping as [WE [WQ [Ee W1]]].
    destruct (subqual_regular _ _ _ H0) as [_ [_ WP]].
    split4; eauto using expr, wf_qua_qual.
Qed.

(* ------------------------------------------------------------------ *)
(* Typing: weakening and strengthening                                  *)

Definition incl_env (E F : env) := forall x b, binds x b E -> binds x b F.

Lemma incl_env_cons : forall E F x b, incl_env E F -> incl_env (x ~ b ++ E) (x ~ b ++ F).
Proof. unfold incl_env; intros. apply binds_app_1 in H0. destruct H0; auto. Qed.
Lemma incl_qrel : forall E F, incl_env E F -> qrel E F.
Proof. unfold incl_env, qrel; auto. Qed.
Lemma incl_tsame : forall E F, incl_env E F -> tsame E F.
Proof. unfold incl_env, tsame; auto. Qed.
Lemma incl_qincl : forall E F, incl_env E F -> qincl E F.
Proof. unfold incl_env, qincl; eauto. Qed.
Lemma incl_tincl : forall E F, incl_env E F -> tincl E F.
Proof. unfold incl_env, tincl; eauto. Qed.
#[export] Hint Resolve incl_env_cons incl_qrel incl_tsame incl_qincl incl_tincl : core.

Lemma sub_incl : forall E F S T, sub E S T -> wf_env F -> incl_env E F -> sub F S T.
Proof. intros. eapply sub_weaken_mut; eauto. Qed.
Lemma subqtype_incl : forall E F S T, subqtype E S T -> wf_env F -> incl_env E F -> subqtype F S T.
Proof. intros. eapply sub_weaken_mut; eauto. Qed.
Lemma subqual_incl : forall E F S T, subqual E S T -> wf_env F -> incl_env E F -> subqual F S T.
Proof. intros. eapply subqual_transport; eauto. Qed.
Lemma wf_qua_incl : forall E F Q, wf_qua E Q -> incl_env E F -> wf_qua F Q.
Proof. intros. eapply wf_qua_transport; eauto. Qed.
Lemma wf_typ_incl : forall E F T, wf_typ E T -> incl_env E F -> wf_typ F T.
Proof. intros. eapply wf_typ_transport; eauto. Qed.
Lemma wf_qtyp_incl : forall E F T, wf_qtyp E T -> incl_env E F -> wf_qtyp F T.
Proof. intros. eapply wf_qtyp_transport; eauto. Qed.

Ltac typ_reg H :=
  let W := fresh "W" in
  destruct (typing_regular _ _ _ _ H) as [W _].

Lemma typing_incl : forall E Q e T, typing E Q e T ->
  forall F, wf_env F -> incl_env E F -> typing F Q e T.
Proof.
  induction 1; intros F WF Inc;
  eauto using typing, sub_incl, subqtype_incl, subqual_incl, wf_qua_incl, wf_qtyp_incl.
  - apply typing_abs with (L := L `union` dom F). intros x Hx.
    apply H0; auto.
    pick fresh y. destruct (typing_regular _ _ _ _ (H y ltac:(auto))) as [W _].
    apply wf_env_cons_inv in W. destruct W as [_ [WV _]].
    apply wf_env_cons; auto. simpl in *. eapply wf_qtyp_incl; eauto.
  - apply typing_tabs with (L := L `union` dom F). intros X HX.
    apply H0; auto.
    pick fresh y. destruct (typing_regular _ _ _ _ (H y ltac:(auto))) as [W _].
    apply wf_env_cons_inv in W. destruct W as [_ [WV _]].
    apply wf_env_cons; auto. simpl in *. eapply wf_typ_incl; eauto.
  - apply typing_qabs with (L := L `union` dom F); eauto using wf_qua_incl. intros X HX.
    apply H1; auto.
    pick fresh y. destruct (typing_regular _ _ _ _ (H0 y ltac:(auto))) as [W _].
    apply wf_env_cons_inv in W. destruct W as [_ [WV _]].
    apply wf_env_cons; auto. simpl in *. eapply wf_qua_incl; eauto.
  - apply typing_let with (L := L `union` dom F) (T1 := T1); eauto. intros x Hx.
    apply H1; auto.
    destruct (typing_regular _ _ _ _ H) as [_ [_ [_ WT]]].
    apply wf_env_cons; auto. simpl in *. eapply wf_qtyp_incl; eauto.
  - destruct (typing_regular _ _ _ _ H) as [_ [_ [_ WT]]]. inv_wf.
    apply typing_case with (L := L `union` dom F) (T1 := T1) (T2 := T2) (P := P); eauto.
    + intros x Hx. apply H1; auto.
      apply wf_env_cons; auto. simpl in *. eapply wf_qtyp_incl; eauto.
    + intros x Hx. apply H3; auto.
      apply wf_env_cons; auto. simpl in *. eapply wf_qtyp_incl; eauto.
Qed.

Lemma typing_weaken_head : forall F E Q e T, typing E Q e T -> wf_env (F ++ E) ->
  typing (F ++ E) Q e T.
Proof. intros. eapply typing_incl; eauto. unfold incl_env; auto. Qed.

(* values *)
Lemma typing_value_bot : forall E Q v T, typing E Q v T -> value v -> typing E qua_bot v T.
Proof.
  induction 1; intros Hv; inversion Hv; subst; eauto using typing.
Qed.

Lemma typing_value_any : forall E Q v T R, typing E Q v T -> value v -> wf_qua E R ->
  typing E R v T.
Proof.
  intros. apply typing_value_bot in H; auto.
  apply typing_subqual with (Q := qua_bot); auto.
  apply subqual_bot; auto. apply (typing_regular _ _ _ _ H).
Qed.

(* removing a term binding *)
Lemma tsame_remove_typ : forall F x U E, tsame (F ++ x ~ bind_typ U ++ E) (F ++ E).
Proof.
  unfold tsame; intros. apply binds_mid_cases in H. destruct H as [?|[[? ?]|?]]; auto.
  discriminate.
Qed.

Lemma sub_remove_typ : forall F x U E S T, sub (F ++ x ~ bind_typ U ++ E) S T -> sub (F ++ E) S T.
Proof.
  intros. eapply sub_weaken_mut; eauto using qrel_remove_typ, tsame_remove_typ.
  eapply wf_env_remove_typ. apply (sub_regular _ _ _ H).
Qed.
Lemma subqtype_remove_typ : forall F x U E S T,
  subqtype (F ++ x ~ bind_typ U ++ E) S T -> subqtype (F ++ E) S T.
Proof.
  intros. eapply sub_weaken_mut; eauto using qrel_remove_typ, tsame_remove_typ.
  eapply wf_env_remove_typ. apply (subqtype_regular _ _ _ H).
Qed.
Lemma subqual_remove_typ : forall F x U E S T,
  subqual (F ++ x ~ bind_typ U ++ E) S T -> subqual (F ++ E) S T.
Proof.
  intros. eapply subqual_transport; eauto using qrel_remove_typ.
  eapply wf_env_remove_typ. apply (subqual_regular _ _ _ H).
Qed.
Lemma wf_qua_remove_typ : forall F x U E Q, wf_qua (F ++ x ~ bind_typ U ++ E) Q -> wf_qua (F ++ E) Q.
Proof. intros. eapply wf_qua_transport; eauto using qincl_remove_typ. Qed.
Lemma wf_qtyp_remove_typ : forall F x U E T, wf_qtyp (F ++ x ~ bind_typ U ++ E) T -> wf_qtyp (F ++ E) T.
Proof. intros. eapply wf_qtyp_transport; eauto using qincl_remove_typ, tincl_remove_typ. Qed.

(* ------------------------------------------------------------------ *)
(* Typing: substitution                                                 *)

Lemma typing_subst_ee : forall E' Q e T, typing E' Q e T ->
  forall F0 x0 U0 E0 u, E' = F0 ++ x0 ~ bind_typ U0 ++ E0 -> typing E0 qua_bot u U0 ->
  typing (F0 ++ E0) Q (subst_ee x0 u e) T.
Proof.
  induction 1; intros F0 x0 U0 E0 u Heq Hu; subst; simpl;
  assert (Lu : lce 0 u) by (apply expr_lc; apply (typing_regular _ _ _ _ Hu));
  eauto using typing, sub_remove_typ, subqtype_remove_typ, subqual_remove_typ,
    wf_qua_remove_typ, wf_qtyp_remove_typ.
  - (* var *)
    assert (WE : wf_env (F0 ++ E0)) by (eapply wf_env_remove_typ; eauto).
    destruct (x == x0); subst.
    + apply binds_mid_same in H0; auto. inversion H0; subst.
      apply typing_weaken_head; auto.
    + apply typing_var; auto. eapply binds_remove_mid; eauto.
  - (* abs *)
    apply typing_abs with (L := L `union` singleton x0). intros y Hy.
    rewrite subst_ee_open_ee_var; auto.
    apply (H0 y ltac:(auto) (y ~ bind_typ V ++ F0) x0 U0 E0 u); auto.
  - (* tabs *)
    apply typing_tabs with (L := L `union` singleton x0). intros Y HY.
    rewrite subst_ee_open_te_var; auto.
    apply (H0 Y ltac:(auto) (Y ~ bind_sub V ++ F0) x0 U0 E0 u); auto.
  - (* qabs *)
    apply typing_qabs with (L := L `union` singleton x0); eauto using wf_qua_remove_typ.
    intros Y HY.
    rewrite subst_ee_open_qe_var; auto.
    apply (H1 Y ltac:(auto) (Y ~ bind_qua Q ++ F0) x0 U0 E0 u); auto.
  - (* let *)
    apply typing_let with (L := L `union` singleton x0) (T1 := T1); eauto.
    intros y Hy.
    rewrite subst_ee_open_ee_var; auto.
    apply (H1 y ltac:(auto) (y ~ bind_typ T1 ++ F0) x0 U0 E0 u); auto.
  - (* case *)
    apply typing_case with (L := L `union` singleton x0) (T1 := T1) (T2 := T2) (P := P); eauto.
    + intros y Hy.
      rewrite subst_ee_open_ee_var; auto.
      apply (H1 y ltac:(auto) (y ~ bind_typ T1 ++ F0) x0 U0 E0 u); auto.
    + intros y Hy.
      rewrite subst_ee_open_ee_var; auto.
      apply (H3 y ltac:(auto) (y ~ bind_typ T2 ++ F0) x0 U0 E0 u); auto.
Qed.

Lemma wf_qua_subst_tb : forall F Z Q P E A,
  wf_qua (F ++ Z ~ bind_sub Q ++ E) A -> wf_qua (map (subst_tb Z P) F ++ E) A.
Proof. intros. eapply wf_qua_transport; eauto using qincl_subst_tb. Qed.

Lemma typing_subst_tb : forall E' R e T, typing E' R e T ->
  forall F0 Z0 Q0 E0 P0, E' = F0 ++ Z0 ~ bind_sub Q0 ++ E0 -> sub E0 P0 Q0 ->
  typing (map (subst_tb Z0 P0) F0 ++ E0) R (subst_te Z0 P0 e) (subst_tqt Z0 P0 T).
Proof.
  induction 1; intros F0 Z0 Q0 E0 P0 Heq HP; subst; simpl;
  assert (WP : wf_typ E0 P0) by (apply (sub_regular _ _ _ HP));
  assert (LP : lct 0 P0) by (eapply wf_typ_lc; eauto);
  eauto using typing, subqtype_subst_tb, subqual_subst_tb, wf_qtyp_subst_tb, wf_qua_subst_tb.
  - (* var *)
    destruct (x == Z0); subst.
    + apply binds_mid_same in H0; auto. discriminate.
    + apply typing_var; eauto using wf_env_subst_tb.
      apply (binds_subst_tb _ _ _ _ _ _ P0) in H0; auto.
  - (* abs *)
    apply typing_abs with (L := L `union` singleton Z0). intros y Hy.
    rewrite subst_te_open_ee_var.
    apply (H0 y ltac:(auto) (y ~ bind_typ V ++ F0) Z0 Q0 E0 P0); auto.
  - (* app *)
    eapply typing_app; eauto. apply (IHtyping1 F0 Z0 Q0 E0 P0); auto.
  - (* tabs *)
    apply typing_tabs with (L := L `union` singleton Z0). intros Y HY.
    rewrite subst_te_open_te_var; auto. rewrite subst_tqt_open_tqt_var; auto.
    apply (H0 Y ltac:(auto) (Y ~ bind_sub V ++ F0) Z0 Q0 E0 P0); auto.
  - (* tapp *)
    unfold open_tqt. rewrite subst_tqt_open_tqt; auto.
    eapply typing_tapp; eauto using sub_subst_tb.
    apply (IHtyping F0 Z0 Q0 E0 P0); auto.
  - (* qabs *)
    apply typing_qabs with (L := L `union` singleton Z0); eauto using wf_qua_subst_tb.
    intros Y HY.
    rewrite subst_te_open_qe_var; auto. rewrite subst_tqt_open_qqt_var; auto.
    apply (H1 Y ltac:(auto) (Y ~ bind_qua Q ++ F0) Z0 Q0 E0 P0); auto.
  - (* qapp *)
    unfold open_qqt. rewrite subst_tqt_open_qqt; auto.
    eapply typing_qapp; eauto using subqual_subst_tb.
    apply (IHtyping F0 Z0 Q0 E0 P0); auto.
  - (* let *)
    apply typing_let with (L := L `union` singleton Z0) (T1 := subst_tqt Z0 P0 T1); eauto.
    intros y Hy.
    rewrite subst_te_open_ee_var.
    apply (H1 y ltac:(auto) (y ~ bind_typ T1 ++ F0) Z0 Q0 E0 P0); auto.
  - (* case *)
    apply typing_case with (L := L `union` singleton Z0)
      (T1 := subst_tqt Z0 P0 T1) (T2 := subst_tqt Z0 P0 T2) (P := P).
    + apply (IHtyping F0 Z0 Q0 E0 P0); auto.
    + intros y Hy.
      rewrite subst_te_open_ee_var.
      apply (H1 y ltac:(auto) (y ~ bind_typ T1 ++ F0) Z0 Q0 E0 P0); auto.
    + intros y Hy.
      rewrite subst_te_open_ee_var.
      apply (H3 y ltac:(auto) (y ~ bind_typ T2 ++ F0) Z0 Q0 E0 P0); auto.
  - (* first *)
    eapply typing_first. apply (IHtyping F0 Z0 Q0 E0 P0); auto.
  - (* second *)
    eapply typing_second. apply (IHtyping F0 Z0 Q0 E0 P0); auto.
Qed.

Lemma typing_subst_qb : forall E' R e T, typing E' R e T ->
  forall F0 Z0 Q0 E0 R0, E' = F0 ++ Z0 ~ bind_qua Q0 ++ E0 -> subqual E0 R0 Q0 ->
  typing (map (subst_qb Z0 R0) F0 ++ E0) (subst_qq Z0 R0 R) (subst_qe Z0 R0 e) (subst_qqt Z0 R0 T).
Proof.
  induction 1; intros F0 Z0 Q0 E0 R0 Heq HR; subst; simpl;
  assert (WR : wf_qua E0 R0) by (apply (subqual_regular _ _ _ HR));
  assert (LR : lcq 0 R0) by (eapply wf_qua_lc; eauto);
  eauto using typing, subqtype_subst_qb, subqual_subst_qb, wf_qtyp_subst_qb, wf_qua_subst_qb.
  - (* var *)
    destruct (x == Z0); subst.
    + apply binds_mid_same in H0; auto. discriminate.
    + apply typing_var; eauto using wf_env_subst_qb.
      apply (binds_subst_qb _ _ _ _ _ _ R0) in H0; auto.
  - (* abs *)
    apply typing_abs with (L := L `union` singleton Z0). intros y Hy.
    rewrite subst_qe_open_ee_var.
    apply (H0 y ltac:(auto) (y ~ bind_typ V ++ F0) Z0 Q0 E0 R0); auto.
  - (* app *)
    eapply typing_app; eauto. apply (IHtyping1 F0 Z0 Q0 E0 R0); auto.
  - (* tabs *)
    apply typing_tabs with (L := L `union` singleton Z0). intros Y HY.
    rewrite subst_qe_open_te_var; auto. rewrite subst_qqt_open_tqt_var; auto.
    apply (H0 Y ltac:(auto) (Y ~ bind_sub V ++ F0) Z0 Q0 E0 R0); auto.
  - (* tapp *)
    unfold open_tqt. rewrite subst_qqt_open_tqt; auto.
    eapply typing_tapp; eauto using sub_subst_qb.
    apply (IHtyping F0 Z0 Q0 E0 R0); auto.
  - (* qabs *)
    apply typing_qabs with (L := L `union` singleton Z0); eauto using wf_qua_subst_qb.
    intros Y HY.
    rewrite subst_qe_open_qe_var; auto. rewrite subst_qqt_open_qqt_var; auto.
    apply (H1 Y ltac:(auto) (Y ~ bind_qua Q ++ F0) Z0 Q0 E0 R0); auto.
  - (* qapp *)
    unfold open_qqt. rewrite subst_qqt_open_qqt; auto.
    eapply typing_qapp; eauto using subqual_subst_qb.
    apply (IHtyping F0 Z0 Q0 E0 R0); auto.
  - (* let *)
    apply typing_let with (L := L `union` singleton Z0) (T1 := subst_qqt Z0 R0 T1); eauto.
    intros y Hy.
    rewrite subst_qe_open_ee_var.
    apply (H1 y ltac:(auto) (y ~ bind_typ T1 ++ F0) Z0 Q0 E0 R0); auto.
  - (* case *)
    apply typing_case with (L := L `union` singleton Z0)
      (T1 := subst_qqt Z0 R0 T1) (T2 := subst_qqt Z0 R0 T2) (P := subst_qq Z0 R0 P).
    + apply (IHtyping F0 Z0 Q0 E0 R0); auto.
    + intros y Hy.
      rewrite subst_qe_open_ee_var.
      apply (H1 y ltac:(auto) (y ~ bind_typ T1 ++ F0) Z0 Q0 E0 R0); auto.
    + intros y Hy.
      rewrite subst_qe_open_ee_var.
      apply (H3 y ltac:(auto) (y ~ bind_typ T2 ++ F0) Z0 Q0 E0 R0); auto.
  - (* first *)
    eapply typing_first. apply (IHtyping F0 Z0 Q0 E0 R0); auto.
  - (* second *)
    eapply typing_second. apply (IHtyping F0 Z0 Q0 E0 R0); auto.
Qed.



(* ------------------------------------------------------------------ *)
(* Inversion of typing                                                  *)

Inductive typing_head : env -> qua -> exp -> qtyp -> Prop :=
  | th_var : forall E x T,
      wf_env E -> binds x (bind_typ T) E ->
      typing_head E qua_bot (exp_fvar x) T
  | th_abs : forall L E P V e1 T1,
      (forall x : atom, x `notin` L -> typing (x ~ bind_typ V ++ E) P (open_ee e1 x) T1) ->
      typing_head E qua_bot (exp_abs P V e1) (qtyp_qtyp P (typ_arrow V T1))
  | th_app : forall Q T1 E e1 e2 T2,
      typing E Q e1 (qtyp_qtyp Q (typ_arrow T1 T2)) ->
      typing E Q e2 T1 ->
      typing_head E Q (exp_app e1 e2) T2
  | th_tabs : forall L E P V e1 T1,
      (forall X : atom, X `notin` L ->
        typing (X ~ bind_sub V ++ E) P (open_te e1 X) (open_tqt T1 X)) ->
      typing_head E qua_bot (exp_tabs P V e1) (qtyp_qtyp P (typ_all V T1))
  | th_tapp : forall Q T1 E e1 T T2,
      typing E Q e1 (qtyp_qtyp Q (typ_all T1 T2)) ->
      sub E T T1 ->
      typing_head E Q (exp_tapp e1 T) (open_tqt T2 T)
  | th_qabs : forall L E P Q e1 T1,
      wf_qua E P ->
      (forall X : atom, X `notin` L ->
        typing (X ~ bind_qua Q ++ E) P (open_qe e1 X) (open_qqt T1 X)) ->
      typing_head E qua_bot (exp_qabs P Q e1) (qtyp_qtyp P (typ_qall Q T1))
  | th_qapp : forall Q E e1 Q1 T,
      typing E Q e1 (qtyp_qtyp Q (typ_qall Q1 T)) ->
      subqual E Q Q1 ->
      typing_head E Q (exp_qapp e1 Q) (open_qqt T Q)
  | th_let : forall L T1 T2 e1 e2 E Q,
      typing E Q e1 T1 ->
      (forall x : atom, x `notin` L ->
        typing (x ~ bind_typ T1 ++ E) Q (open_ee e2 x) T2) ->
      typing_head E Q (exp_let e1 e2) T2
  | th_inl : forall T1 T2 P e1 E Q,
      wf_qua E P -> typing E Q e1 T1 -> wf_qtyp E T2 ->
      typing_head E Q (exp_inl P e1) (qtyp_qtyp P (typ_sum T1 T2))
  | th_inr : forall T1 T2 P e1 E Q,
      wf_qua E P -> typing E Q e1 T2 -> wf_qtyp E T1 ->
      typing_head E Q (exp_inr P e1) (qtyp_qtyp P (typ_sum T1 T2))
  | th_case : forall L T1 T2 P T e1 e2 e3 E Q,
      typing E Q e1 (qtyp_qtyp P (typ_sum T1 T2)) ->
      (forall x : atom, x `notin` L ->
        typing (x ~ bind_typ T1 ++ E) Q (open_ee e2 x) T) ->
      (forall x : atom, x `notin` L ->
        typing (x ~ bind_typ T2 ++ E) Q (open_ee e3 x) T) ->
      typing_head E Q (exp_case e1 e2 e3) T
  | th_pair : forall T1 T2 P e1 e2 E Q,
      wf_qua E P -> typing E Q e1 T1 -> typing E Q e2 T2 ->
      typing_head E Q (exp_pair P e1 e2) (qtyp_qtyp P (typ_pair T1 T2))
  | th_first : forall Q T1 T2 P e E,
      typing E Q e (qtyp_qtyp P (typ_pair T1 T2)) ->
      typing_head E Q (exp_first e) T1
  | th_second : forall Q T1 T2 P e E,
      typing E Q e (qtyp_qtyp P (typ_pair T1 T2)) ->
      typing_head E Q (exp_second e) T2
  | th_upqual : forall E R Q T P e,
      typing E R e (qtyp_qtyp Q T) -> subqual E Q P ->
      typing_head E R (exp_upqual P e) (qtyp_qtyp P T)
  | th_check : forall E R Q T P e,
      typing E R e (qtyp_qtyp Q T) -> subqual E Q P ->
      typing_head E R (exp_check P e) (qtyp_qtyp Q T).

Lemma typing_inv : forall E Q e T, typing E Q e T ->
  exists Q' T', typing_head E Q' e T' /\ subqual E Q' Q /\ subqtype E T' T.
Proof.
  intros E Q e T H.
  assert (HT := H).
  induction H.
  all: try (exists Q, T; split; [econstructor; eauto | ];
            destruct (typing_regular _ _ _ _ HT) as [? [? [? ?]]];
            split; auto using subqual_refl, subqtype_refl; fail).
  all: try (match goal with |- exists Q' T', typing_head ?E Q' ?e T' /\ subqual ?E Q' ?Q /\ subqtype ?E T' ?T =>
              exists Q, T end; split; [econstructor; eauto | ];
            destruct (typing_regular _ _ _ _ HT) as [? [? [? ?]]];
            split; auto using subqual_refl, subqtype_refl; fail).
  - (* sub *)
    destruct IHtyping as [Q' [T' [? [? ?]]]]; auto.
    exists Q', T'. intuition eauto using subqtype_trans.
  - (* subqual *)
    destruct IHtyping as [Q' [T' [? [? ?]]]]; auto.
    exists Q', T'. intuition eauto using subqual_trans.
Qed.

(* ------------------------------------------------------------------ *)
(* Contexts                                                             *)

Lemma typing_ctx_regular : forall E Q c T, typing_ctx E Q c T ->
  wf_env E /\ wf_qua E Q /\ wf_qtyp E T.
Proof.
  induction 1; try (destruct IHtyping_ctx as [WE [WQ WT]]).
  - auto.
  - destruct (typing_regular _ _ _ _ H0) as [_ [_ [_ W1]]].
    intuition eauto using wf_qtyp, wf_typ.
  - destruct (typing_regular _ _ _ _ H1) as [_ [_ [_ W1]]]. inv_wf.
    intuition eauto.
  - destruct (sub_regular _ _ _ H0) as [_ [_ W1]].
    split; [auto | split; [auto | ]].
    constructor; auto. apply wf_typ_all with (L := L); auto.
  - destruct (subqual_regular _ _ _ H0) as [_ [_ W1]].
    split; [auto | split; [auto | ]].
    constructor; auto. apply wf_typ_qall with (L := L); auto.
  - pick fresh x. destruct (typing_regular _ _ _ _ (H0 x ltac:(auto))) as [W _].
    apply wf_env_cons_inv in W. destruct W as [_ [W _]]. simpl in W.
    intuition.
  - inv_wf. intuition.
  - inv_wf. intuition.
  - pick fresh x. destruct (typing_regular _ _ _ _ (H1 x ltac:(auto))) as [W _].
    apply wf_env_cons_inv in W. destruct W as [_ [W1 _]]. simpl in W1.
    destruct (typing_regular _ _ _ _ (H2 x ltac:(auto))) as [W _].
    apply wf_env_cons_inv in W. destruct W as [_ [W2 _]]. simpl in W2.
    intuition eauto using wf_qtyp, wf_typ.
  - inv_wf. intuition.
  - inv_wf. intuition.
  - intuition eauto using wf_qtyp, wf_typ.
  - intuition eauto using wf_qtyp, wf_typ.
  - intuition eauto using wf_qua_abstractize.
  - intuition.
  - inv_wf. intuition eauto using wf_qtyp, wf_qua.
  - destruct (subqtype_regular _ _ _ H0) as [_ [? _]]. intuition.
  - destruct (subqual_regular _ _ _ H0) as [_ [? _]]. intuition.
Qed.

Inductive ctx_head : env -> qua -> ctx -> qtyp -> Prop :=
  | ch_done : forall E Q T,
      wf_env E -> wf_qua E Q -> wf_qtyp E T ->
      ctx_head E Q done T
  | ch_abs : forall E Q c e1 T1 T2,
      typing_ctx E Q c T2 ->
      typing E Q e1 T1 ->
      ctx_head E Q (frame_abs e1 :: c) (qtyp_qtyp Q (typ_arrow T1 T2))
  | ch_app : forall E Q c e1 T1 T2,
      typing_ctx E Q c T2 ->
      value e1 ->
      typing E Q e1 (qtyp_qtyp Q (typ_arrow T1 T2)) ->
      ctx_head E Q (frame_app e1 :: c) T1
  | ch_tabs : forall L E Q c T1 T1' T2,
      typing_ctx E Q c (open_tqt T2 T1') ->
      sub E T1' T1 ->
      (forall X : atom, X `notin` L ->
          wf_qtyp (X ~ bind_sub T1 ++ E) (open_tqt T2 X)) ->
      ctx_head E Q (frame_tabs T1' :: c) (qtyp_qtyp Q (typ_all T1 T2))
  | ch_qabs : forall L E Q c R R' T2,
      typing_ctx E Q c (open_qqt T2 R') ->
      subqual E R' R ->
      (forall X : atom, X `notin` L ->
          wf_qtyp (X ~ bind_qua R ++ E) (open_qqt T2 X)) ->
      ctx_head E Q (frame_qabs R' :: c) (qtyp_qtyp Q (typ_qall R T2))
  | ch_let : forall L E Q c e1 T1 T2,
      typing_ctx E Q c T2 ->
      (forall x, x `notin` L -> typing (x ~ bind_typ T1 ++ E) Q (open_ee e1 x) T2) ->
      ctx_head E Q (frame_let e1 :: c) T1
  | ch_inl : forall E P Q c T1 T2,
      typing_ctx E Q c (qtyp_qtyp P (typ_sum T1 T2)) ->
      ctx_head E Q (frame_inl P :: c) T1
  | ch_inr : forall E P Q c T1 T2,
      typing_ctx E Q c (qtyp_qtyp P (typ_sum T1 T2)) ->
      ctx_head E Q (frame_inr P :: c) T2
  | ch_case : forall L E P Q c T T1 T2 e2 e3,
      wf_qua E P ->
      typing_ctx E Q c T ->
      (forall x : atom, x `notin` L ->
        typing (x ~ bind_typ T1 ++ E) Q (open_ee e2 x) T) ->
      (forall x : atom, x `notin` L ->
        typing (x ~ bind_typ T2 ++ E) Q (open_ee e3 x) T) ->
      ctx_head E Q (frame_case e2 e3 :: c) (qtyp_qtyp P (typ_sum T1 T2))
  | ch_pair_1 : forall E P Q c e T1 T2,
      wf_qua E P ->
      typing_ctx E Q c (qtyp_qtyp P (typ_pair T1 T2)) ->
      typing E Q e T2 ->
      ctx_head E Q (frame_pair_1 P e :: c) T1
  | ch_pair_2 : forall E P Q c v T1 T2,
      wf_qua E P ->
      typing_ctx E Q c (qtyp_qtyp P (typ_pair T1 T2)) ->
      value v ->
      typing E Q v T1 ->
      ctx_head E Q (frame_pair_2 P v :: c) T2
  | ch_first : forall E P Q c T1 T2,
      wf_qua E P ->
      typing_ctx E Q c T1 ->
      wf_qtyp E T2 ->
      ctx_head E Q (frame_first :: c) (qtyp_qtyp P (typ_pair T1 T2))
  | ch_second : forall E P Q c T1 T2,
      wf_qua E P ->
      typing_ctx E Q c T2 ->
      wf_qtyp E T1 ->
      ctx_head E Q (frame_second :: c) (qtyp_qtyp P (typ_pair T1 T2))
  | ch_barrier : forall E Q c s t T,
      typing_ctx E Q c T ->
      (concretize Q) = Some s ->
      t ≤ s ->
      ctx_head E (abstractize t) (frame_barrier t :: c) T
  | ch_upqual : forall E Q c P T,
      typing_ctx E Q c (qtyp_qtyp P T) ->
      ctx_head E Q (frame_upqual P :: c) (qtyp_qtyp P T)
  | ch_check :  forall E Q c R P T,
      wf_qua E R ->
      typing_ctx E Q c (qtyp_qtyp P T) ->
      ctx_head E Q (frame_check R :: c) (qtyp_qtyp (qua_meet P R) T).

Lemma ctx_inv : forall E Q c T, typing_ctx E Q c T ->
  exists Q' T', ctx_head E Q' c T' /\ subqual E Q Q' /\ subqtype E T T'.
Proof.
  intros E Q c T H.
  assert (HT := H).
  induction H.
  all: try (match goal with |- exists Q' T', ctx_head ?E Q' ?c T' /\ subqual ?E ?Q Q' /\ subqtype ?E ?T T' =>
              exists Q, T end; split; [econstructor; eauto | ];
            destruct (typing_ctx_regular _ _ _ _ HT) as [? [? ?]];
            split; auto using subqual_refl, subqtype_refl; fail).
  - (* sub *)
    destruct IHtyping_ctx as [Q' [T' [? [? ?]]]]; auto.
    exists Q', T'. intuition eauto using subqtype_trans.
  - (* subqual *)
    destruct IHtyping_ctx as [Q' [T' [? [? ?]]]]; auto.
    exists Q', T'. intuition eauto using subqual_trans.
Qed.

Lemma ctx_lower : forall E Q c T Q' T', typing_ctx E Q c T ->
  subqual E Q' Q -> subqtype E T' T -> typing_ctx E Q' c T'.
Proof. intros. eapply typing_ctx_subqual; eauto. eapply typing_ctx_sub; eauto. Qed.

(* barrier invariant *)
Lemma ctx_barrier_compatible : forall Q c T, typing_ctx empty Q c T ->
  forall q, concretize Q = Some q -> barrier_compatible c q.
Proof.
  intros Q c T H. remember empty as E. induction H; intros; subst;
  try (apply barrier_compatible_other; [eauto | intros; discriminate]).
  - apply barrier_compatible_done.
  - rewrite conc_abstractize_id in H2. inversion H2; subst.
    apply barrier_compatible_frame; [|constructor].
    eapply barrier_compatible_mono; eauto.
  - eauto.
  - destruct (typing_ctx_regular _ _ _ _ H) as [_ [WQ _]].
    destruct (wf_qua_empty_conc _ WQ) as [q' Hq'].
    eapply barrier_compatible_mono; eauto.
    eapply conc_subqual; eauto.
Qed.



(* ------------------------------------------------------------------ *)
(* Helpers for preservation                                             *)

Lemma subqtype_inv : forall E Q1 T1 Q2 T2,
  subqtype E (qtyp_qtyp Q1 T1) (qtyp_qtyp Q2 T2) -> subqual E Q1 Q2 /\ sub E T1 T2.
Proof. intros. inversion H; subst; auto. Qed.

Lemma abstractize_sub : forall E a b, wf_env E -> a ≤ b ->
  subqual E (abstractize a) (abstractize b).
Proof.
  intros. inversion H0; subst.
  - apply subqual_refl; auto using wf_qua_abstractize.
  - simpl. apply subqual_top; eauto using wf_qua.
Qed.

Lemma conc_sub : forall E A B a b, wf_env E -> wf_qua E A -> wf_qua E B ->
  concretize A = Some a -> concretize B = Some b -> a ≤ b -> subqual E A B.
Proof.
  intros.
  destruct (conc_abstractize E A a) as [HA _]; auto.
  destruct (conc_abstractize E B b) as [_ HB]; auto.
  eapply subqual_trans; eauto. eapply subqual_trans; eauto using abstractize_sub.
Qed.

Ltac tinv H :=
  let Q0 := fresh "Q0" in let T0 := fresh "T0" in let Hh := fresh "Hh" in
  let HQ := fresh "HQ" in let HT := fresh "HT" in
  destruct (typing_inv _ _ _ _ H) as [Q0 [T0 [Hh [HQ HT]]]];
  inversion Hh; subst.

Ltac cinv H :=
  let Q1 := fresh "Q1" in let T1 := fresh "T1" in let Hh := fresh "Hh" in
  let HQ := fresh "HQc" in let HT := fresh "HTc" in
  destruct (ctx_inv _ _ _ _ H) as [Q1 [T1 [Hh [HQ HT]]]];
  inversion Hh; subst.

Lemma typing_lift : forall E Q e T Q' T', typing E Q e T ->
  subqual E Q Q' -> subqtype E T T' -> typing E Q' e T'.
Proof. intros. eapply typing_sub; eauto. eapply typing_subqual; eauto. Qed.

(* ------------------------------------------------------------------ *)
(* Preservation, case by case                                           *)

Ltac get_ctx k :=
  match goal with Hk : typing_ctx _ _ k _ |- _ => idtac end.

Lemma pres_barrier : forall E Q v T s k, typing E Q v T -> value v ->
  typing_ctx E Q (frame_barrier s :: k) T -> typing_state E 〈 v | k 〉.
Proof.
  intros. cinv H1.
  match goal with Hk : typing_ctx _ ?Qk k ?Tk |- _ =>
    destruct (typing_ctx_regular _ _ _ _ Hk) as [_ [WQ _]];
    apply typing_step with (Q := Qk) (T := Tk); auto
  end.
  eapply typing_sub; eauto. eapply typing_value_any; eauto.
Qed.

Lemma pres_app_1 : forall E Q e1 e2 k T, typing E Q (exp_app e1 e2) T -> typing_ctx E Q k T ->
  typing_state E 〈 e1 | frame_abs e2 :: k 〉.
Proof.
  intros. tinv H.
  match goal with H1 : typing _ ?Q0 e1 (qtyp_qtyp _ (typ_arrow ?A ?B)) |- _ =>
    apply typing_step with (Q := Q0) (T := qtyp_qtyp Q0 (typ_arrow A B)); auto;
    apply typing_ctx_abs; auto; eapply ctx_lower; eauto
  end.
Qed.

Lemma pres_app_2 : forall E Q v e2 k T, typing E Q v T -> value v ->
  typing_ctx E Q (frame_abs e2 :: k) T -> typing_state E 〈 e2 | frame_app v :: k 〉.
Proof.
  intros. cinv H1.
  match goal with H2 : typing _ ?Q1 e2 ?A |- _ =>
    apply typing_step with (Q := Q1) (T := A); auto
  end.
  eapply typing_ctx_app; eauto. eapply typing_lift; eauto.
Qed.

Lemma pres_tapp : forall E Q e1 V k T, typing E Q (exp_tapp e1 V) T -> typing_ctx E Q k T ->
  typing_state E 〈 e1 | frame_tabs V :: k 〉.
Proof.
  intros. tinv H.
  match goal with H1 : typing _ ?Q0 e1 ?A |- _ =>
    destruct (typing_regular _ _ _ _ H1) as [_ [_ [_ W]]];
    apply typing_step with (Q := Q0) (T := A); auto
  end.
  inv_wf. eapply typing_ctx_tabs; eauto. eapply ctx_lower; eauto.
Qed.

Lemma pres_qapp : forall E Q e1 R k T, typing E Q (exp_qapp e1 R) T -> typing_ctx E Q k T ->
  typing_state E 〈 e1 | frame_qabs R :: k 〉.
Proof.
  intros. tinv H.
  match goal with H1 : typing _ ?Q0 e1 ?A |- _ =>
    destruct (typing_regular _ _ _ _ H1) as [_ [_ [_ W]]];
    apply typing_step with (Q := Q0) (T := A); auto
  end.
  inv_wf. eapply typing_ctx_qabs; eauto. eapply ctx_lower; eauto.
Qed.

Lemma pres_let : forall E Q e1 e2 k T, typing E Q (exp_let e1 e2) T -> typing_ctx E Q k T ->
  typing_state E 〈 e1 | frame_let e2 :: k 〉.
Proof.
  intros. tinv H.
  match goal with H1 : typing _ ?Q0 e1 ?A |- _ =>
    apply typing_step with (Q := Q0) (T := A); auto
  end.
  eapply typing_ctx_let; eauto. eapply ctx_lower; eauto.
Qed.

Lemma pres_inl : forall E Q e1 P k T, typing E Q (exp_inl P e1) T -> typing_ctx E Q k T ->
  typing_state E 〈 e1 | frame_inl P :: k 〉.
Proof.
  intros. tinv H.
  match goal with H1 : typing _ ?Q0 e1 ?A |- _ =>
    apply typing_step with (Q := Q0) (T := A); auto
  end.
  eapply typing_ctx_inl; eauto. eapply ctx_lower; eauto.
Qed.

Lemma pres_inr : forall E Q e1 P k T, typing E Q (exp_inr P e1) T -> typing_ctx E Q k T ->
  typing_state E 〈 e1 | frame_inr P :: k 〉.
Proof.
  intros. tinv H.
  match goal with H1 : typing _ ?Q0 e1 ?A |- _ =>
    apply typing_step with (Q := Q0) (T := A); auto
  end.
  eapply typing_ctx_inr; eauto. eapply ctx_lower; eauto.
Qed.

Lemma pres_case : forall E Q e1 e2 e3 k T, typing E Q (exp_case e1 e2 e3) T ->
  typing_ctx E Q k T -> typing_state E 〈 e1 | frame_case e2 e3 :: k 〉.
Proof.
  intros. tinv H.
  match goal with H1 : typing _ ?Q0 e1 ?A |- _ =>
    destruct (typing_regular _ _ _ _ H1) as [_ [_ [_ W]]];
    apply typing_step with (Q := Q0) (T := A); auto
  end.
  inv_wf. eapply typing_ctx_case; eauto. eapply ctx_lower; eauto.
Qed.

Lemma pres_pair_1 : forall E Q e1 e2 P k T, typing E Q (exp_pair P e1 e2) T ->
  typing_ctx E Q k T -> typing_state E 〈 e1 | frame_pair_1 P e2 :: k 〉.
Proof.
  intros. tinv H.
  match goal with H1 : typing _ ?Q0 e1 ?A |- _ =>
    apply typing_step with (Q := Q0) (T := A); auto
  end.
  eapply typing_ctx_pair_1; eauto. eapply ctx_lower; eauto.
Qed.

Lemma pres_pair_2 : forall E Q v e2 P k T, typing E Q v T -> value v ->
  typing_ctx E Q (frame_pair_1 P e2 :: k) T -> typing_state E 〈 e2 | frame_pair_2 P v :: k 〉.
Proof.
  intros. cinv H1.
  match goal with H2 : typing _ ?Q1 e2 ?A |- _ =>
    apply typing_step with (Q := Q1) (T := A); auto
  end.
  eapply typing_ctx_pair_2; eauto. eapply typing_lift; eauto.
Qed.

Lemma pres_first : forall E Q e1 k T, typing E Q (exp_first e1) T -> typing_ctx E Q k T ->
  typing_state E 〈 e1 | frame_first :: k 〉.
Proof.
  intros. tinv H.
  match goal with H1 : typing _ ?Q0 e1 ?A |- _ =>
    destruct (typing_regular _ _ _ _ H1) as [_ [_ [_ W]]];
    apply typing_step with (Q := Q0) (T := A); auto
  end.
  inv_wf. eapply typing_ctx_first; eauto. eapply ctx_lower; eauto.
Qed.

Lemma pres_second : forall E Q e1 k T, typing E Q (exp_second e1) T -> typing_ctx E Q k T ->
  typing_state E 〈 e1 | frame_second :: k 〉.
Proof.
  intros. tinv H.
  match goal with H1 : typing _ ?Q0 e1 ?A |- _ =>
    destruct (typing_regular _ _ _ _ H1) as [_ [_ [_ W]]];
    apply typing_step with (Q := Q0) (T := A); auto
  end.
  inv_wf. eapply typing_ctx_second; eauto. eapply ctx_lower; eauto.
Qed.

Lemma barrier_state : forall E P e k t T2 Q1 Tb,
  typing E P e Tb -> subqtype E Tb T2 -> subqual E P Q1 ->
  typing_ctx E Q1 k T2 -> concretize P = Some t ->
  typing_state E 〈 e | frame_barrier t :: k 〉.
Proof.
  intros.
  destruct (typing_ctx_regular _ _ _ _ H2) as [WE [WQ1 WT2]].
  destruct (typing_regular _ _ _ _ H) as [_ [WP _]].
  destruct (conc_abstractize E P t) as [HPt HtP]; auto.
  apply typing_step with (Q := abstractize t) (T := T2).
  - eapply typing_lift; eauto.
  - eapply typing_ctx_barrier with (Q := abstractize t) (s := t).
    + eapply ctx_lower; eauto. eapply subqual_trans; eauto.
      apply subqtype_refl; auto.
    + apply conc_abstractize_id.
    + constructor.
Qed.

Lemma pres_app_abs_core : forall E L P V e1 Tb v Q1 T2 k t,
  (forall x, x `notin` L -> typing (x ~ bind_typ V ++ E) P (open_ee e1 x) Tb) ->
  typing E qua_bot v V -> subqual E P Q1 -> subqtype E Tb T2 -> typing_ctx E Q1 k T2 ->
  concretize P = Some t ->
  typing_state E 〈 open_ee e1 v | frame_barrier t :: k 〉.
Proof.
  intros.
  pick fresh x.
  assert (Hx := H x ltac:(auto)).
  eapply barrier_state; eauto.
  rewrite (subst_ee_intro x); auto.
  - apply (typing_subst_ee _ _ _ _ Hx nil x V E v); auto.
  - apply expr_lc. apply (typing_regular _ _ _ _ H0).
Qed.

Lemma pres_app_abs : forall E Q v P V e1 k T t, typing E Q v T -> value v ->
  typing_ctx E Q (frame_app (exp_abs P V e1) :: k) T -> concretize P = Some t ->
  typing_state E 〈 open_ee e1 v | frame_barrier t :: k 〉.
Proof.
  intros. cinv H1.
  match goal with Hf : typing _ _ (exp_abs P V e1) _ |- _ => tinv Hf end.
  match goal with Hs : subqtype _ (qtyp_qtyp P (typ_arrow V _)) _ |- _ =>
    apply subqtype_inv in Hs; destruct Hs as [HPQ Hsa]; inversion Hsa; subst
  end.
  eapply pres_app_abs_core; eauto.
  apply typing_value_bot with (Q := Q); auto.
  eapply typing_sub; eauto. eapply subqtype_trans; eauto.
Qed.

Lemma pres_app_tabs_core : forall E L P T0 e1 T1b V T1 T2 Q1 k t L2,
  (forall X, X `notin` L -> typing (X ~ bind_sub T0 ++ E) P (open_te e1 X) (open_tqt T1b X)) ->
  (forall X, X `notin` L2 -> subqtype (X ~ bind_sub T1 ++ E) (open_tqt T1b X) (open_tqt T2 X)) ->
  sub E V T1 -> sub E T1 T0 -> subqual E P Q1 ->
  typing_ctx E Q1 k (open_tqt T2 V) -> concretize P = Some t ->
  typing_state E 〈 open_te e1 V | frame_barrier t :: k 〉.
Proof.
  intros.
  assert (LV : lct 0 V) by (eapply wf_typ_lc; apply (sub_regular _ _ _ H1)).
  pick fresh X.
  assert (Hx := H X ltac:(auto)).
  assert (Hs := H0 X ltac:(auto)).
  eapply barrier_state with (Tb := open_tqt T1b V); eauto.
  - rewrite (subst_te_intro X); auto. rewrite (subst_tqt_intro X T1b); auto.
    apply (typing_subst_tb _ _ _ _ Hx nil X T0 E V); auto.
    eapply sub_trans; eauto.
  - rewrite (subst_tqt_intro X T1b); auto. rewrite (subst_tqt_intro X T2); auto.
    apply (subqtype_subst_tb nil X T1 E V _ _ Hs); auto.
Qed.

Lemma pres_app_tabs : forall E Q P T0 e1 V k T t,
  typing E Q (exp_tabs P T0 e1) T ->
  typing_ctx E Q (frame_tabs V :: k) T -> concretize P = Some t ->
  typing_state E 〈 open_te e1 V | frame_barrier t :: k 〉.
Proof.
  intros. cinv H0. tinv H.
  match goal with H1 : subqtype _ _ T, H2 : subqtype _ T _ |- _ =>
    assert (Hs := subqtype_trans _ _ _ _ H1 H2)
  end.
  apply subqtype_inv in Hs. destruct Hs as [HPQ Hsa]. inversion Hsa; subst.
  eapply pres_app_tabs_core; eauto.
Qed.

Lemma pres_app_qabs_core : forall E L P Qb e1 T1b R' Rb T2 Q1 k t L2,
  wf_qua E P ->
  (forall X, X `notin` L -> typing (X ~ bind_qua Qb ++ E) P (open_qe e1 X) (open_qqt T1b X)) ->
  (forall X, X `notin` L2 -> subqtype (X ~ bind_qua Rb ++ E) (open_qqt T1b X) (open_qqt T2 X)) ->
  subqual E R' Rb -> subqual E Rb Qb -> subqual E P Q1 ->
  typing_ctx E Q1 k (open_qqt T2 R') -> concretize P = Some t ->
  typing_state E 〈 open_qe e1 R' | frame_barrier t :: k 〉.
Proof.
  intros.
  assert (LR : lcq 0 R') by (eapply wf_qua_lc; apply (subqual_regular _ _ _ H2)).
  pick fresh X.
  assert (Hx := H0 X ltac:(auto)).
  assert (Hs := H1 X ltac:(auto)).
  eapply barrier_state with (Tb := open_qqt T1b R'); eauto.
  - rewrite (subst_qe_intro X); auto. rewrite (subst_qqt_intro X T1b); auto.
    replace P with (subst_qq X R' P) by (apply subst_qq_fresh; auto).
    apply (typing_subst_qb _ _ _ _ Hx nil X Qb E R'); auto.
    eapply subqual_trans; eauto.
  - rewrite (subst_qqt_intro X T1b); auto. rewrite (subst_qqt_intro X T2); auto.
    apply (subqtype_subst_qb nil X Rb E R' _ _ Hs); auto.
Qed.

Lemma pres_app_qabs : forall E Q P Qb e1 R k T t,
  typing E Q (exp_qabs P Qb e1) T ->
  typing_ctx E Q (frame_qabs R :: k) T -> concretize P = Some t ->
  typing_state E 〈 open_qe e1 R | frame_barrier t :: k 〉.
Proof.
  intros. cinv H0. tinv H.
  match goal with H1 : subqtype _ _ T, H2 : subqtype _ T _ |- _ =>
    assert (Hs := subqtype_trans _ _ _ _ H1 H2)
  end.
  apply subqtype_inv in Hs. destruct Hs as [HPQ Hsa]. inversion Hsa; subst.
  eapply pres_app_qabs_core; eauto.
Qed.

Lemma subst_body : forall E L T1 Q e2 T2 v,
  (forall x, x `notin` L -> typing (x ~ bind_typ T1 ++ E) Q (open_ee e2 x) T2) ->
  typing E qua_bot v T1 -> typing E Q (open_ee e2 v) T2.
Proof.
  intros. pick fresh x.
  rewrite (subst_ee_intro x); auto.
  - apply (typing_subst_ee _ _ _ _ (H x ltac:(auto)) nil x T1 E v); auto.
  - apply expr_lc. apply (typing_regular _ _ _ _ H0).
Qed.

Lemma pres_let_value : forall E Q v e2 k T, typing E Q v T -> value v ->
  typing_ctx E Q (frame_let e2 :: k) T -> typing_state E 〈 open_ee e2 v | k 〉.
Proof.
  intros. cinv H1.
  match goal with Hk : typing_ctx _ ?Q1 k ?T2 |- _ =>
    apply typing_step with (Q := Q1) (T := T2); auto
  end.
  eapply subst_body; eauto.
  apply typing_value_bot with (Q := Q); auto. eapply typing_sub; eauto.
Qed.

Lemma pres_case_inl : forall E Q P v1 e2 e3 k T, typing E Q (exp_inl P v1) T -> value v1 ->
  typing_ctx E Q (frame_case e2 e3 :: k) T -> typing_state E 〈 open_ee e2 v1 | k 〉.
Proof.
  intros. cinv H1. tinv H.
  match goal with H1 : subqtype _ _ T, H2 : subqtype _ T _ |- _ =>
    assert (Hs := subqtype_trans _ _ _ _ H1 H2)
  end.
  apply subqtype_inv in Hs. destruct Hs as [HPQ Hsa]. inversion Hsa; subst.
  match goal with Hk : typing_ctx _ ?Q1 k ?T2 |- _ =>
    apply typing_step with (Q := Q1) (T := T2); auto
  end.
  eapply subst_body; eauto.
  eapply typing_sub; eauto. eapply typing_value_bot; eauto.
Qed.

Lemma pres_case_inr : forall E Q P v1 e2 e3 k T, typing E Q (exp_inr P v1) T -> value v1 ->
  typing_ctx E Q (frame_case e2 e3 :: k) T -> typing_state E 〈 open_ee e3 v1 | k 〉.
Proof.
  intros. cinv H1. tinv H.
  match goal with H1 : subqtype _ _ T, H2 : subqtype _ T _ |- _ =>
    assert (Hs := subqtype_trans _ _ _ _ H1 H2)
  end.
  apply subqtype_inv in Hs. destruct Hs as [HPQ Hsa]. inversion Hsa; subst.
  match goal with Hk : typing_ctx _ ?Q1 k ?T2 |- _ =>
    apply typing_step with (Q := Q1) (T := T2); auto
  end.
  eapply subst_body; eauto.
  eapply typing_sub; eauto. eapply typing_value_bot; eauto.
Qed.

Lemma pres_first_pair : forall E Q P v1 v2 k T, typing E Q (exp_pair P v1 v2) T ->
  typing_ctx E Q (frame_first :: k) T -> typing_state E 〈 v1 | k 〉.
Proof.
  intros. cinv H0. tinv H.
  match goal with H1 : subqtype _ _ T, H2 : subqtype _ T _ |- _ =>
    assert (Hs := subqtype_trans _ _ _ _ H1 H2)
  end.
  apply subqtype_inv in Hs. destruct Hs as [HPQ Hsa]. inversion Hsa; subst.
  match goal with Hk : typing_ctx _ ?Q1 k ?T2 |- _ =>
    apply typing_step with (Q := Q1) (T := T2); auto
  end.
  eapply typing_lift; eauto. eapply subqual_trans; eauto.
Qed.

Lemma pres_second_pair : forall E Q P v1 v2 k T, typing E Q (exp_pair P v1 v2) T ->
  typing_ctx E Q (frame_second :: k) T -> typing_state E 〈 v2 | k 〉.
Proof.
  intros. cinv H0. tinv H.
  match goal with H1 : subqtype _ _ T, H2 : subqtype _ T _ |- _ =>
    assert (Hs := subqtype_trans _ _ _ _ H1 H2)
  end.
  apply subqtype_inv in Hs. destruct Hs as [HPQ Hsa]. inversion Hsa; subst.
  match goal with Hk : typing_ctx _ ?Q1 k ?T2 |- _ =>
    apply typing_step with (Q := Q1) (T := T2); auto
  end.
  eapply typing_lift; eauto. eapply subqual_trans; eauto.
Qed.

Lemma pres_make_inl : forall E Q v1 P k T, typing E Q v1 T ->
  typing_ctx E Q (frame_inl P :: k) T -> typing_state E 〈 exp_inl P v1 | k 〉.
Proof.
  intros. cinv H0.
  match goal with Hk : typing_ctx _ ?Q1 k ?T2 |- _ =>
    destruct (typing_ctx_regular _ _ _ _ Hk) as [_ [_ W]];
    apply typing_step with (Q := Q1) (T := T2); auto
  end.
  inv_wf. apply typing_inl; auto. eapply typing_lift; eauto.
Qed.

Lemma pres_make_inr : forall E Q v1 P k T, typing E Q v1 T ->
  typing_ctx E Q (frame_inr P :: k) T -> typing_state E 〈 exp_inr P v1 | k 〉.
Proof.
  intros. cinv H0.
  match goal with Hk : typing_ctx _ ?Q1 k ?T2 |- _ =>
    destruct (typing_ctx_regular _ _ _ _ Hk) as [_ [_ W]];
    apply typing_step with (Q := Q1) (T := T2); auto
  end.
  inv_wf. apply typing_inr; auto. eapply typing_lift; eauto.
Qed.

Lemma pres_make_pair : forall E Q v2 P v1 k T, typing E Q v2 T ->
  typing_ctx E Q (frame_pair_2 P v1 :: k) T -> typing_state E 〈 exp_pair P v1 v2 | k 〉.
Proof.
  intros. cinv H0.
  match goal with Hk : typing_ctx _ ?Q1 k ?T2 |- _ =>
    apply typing_step with (Q := Q1) (T := T2); auto
  end.
  apply typing_pair; auto. eapply typing_lift; eauto.
Qed.

Lemma pres_upqual_1 : forall E Q P e1 k T, typing E Q (exp_upqual P e1) T ->
  typing_ctx E Q k T -> typing_state E 〈 e1 | frame_upqual P :: k 〉.
Proof.
  intros. tinv H.
  match goal with H1 : typing _ ?Q0 e1 ?A |- _ =>
    destruct (typing_regular _ _ _ _ H1) as [WE [_ [_ W]]];
    apply typing_step with (Q := Q0) (T := A); auto
  end.
  inv_wf.
  eapply typing_ctx_sub.
  - apply typing_ctx_upqual. eapply ctx_lower; eauto.
  - constructor; auto. apply sub_refl; auto.
Qed.

Lemma pres_check_1 : forall E Q P e1 k T, typing E Q (exp_check P e1) T ->
  typing_ctx E Q k T -> typing_state E 〈 e1 | frame_check P :: k 〉.
Proof.
  intros. tinv H.
  match goal with H1 : typing _ ?Q0 e1 ?A |- _ =>
    destruct (typing_regular _ _ _ _ H1) as [WE [_ [_ W]]]
  end.
  inv_wf.
  match goal with Hq : subqual _ ?Qe P |- _ =>
    destruct (subqual_regular _ _ _ Hq) as [_ [WQe WP]];
    apply typing_step with (Q := Q0) (T := qtyp_qtyp (qua_meet Qe P) T1)
  end.
  - eapply typing_sub; eauto. constructor.
    + apply subqual_meet_intro; auto using subqual_refl.
    + apply sub_refl; auto.
  - apply typing_ctx_check; auto. eapply ctx_lower; eauto.
Qed.

Lemma pres_check_val : forall E Q v P k T, typing E Q v T ->
  typing_ctx E Q (frame_check P :: k) T -> typing_state E 〈 v | k 〉.
Proof.
  intros. cinv H0.
  match goal with Hk : typing_ctx _ ?Q1 k ?T2 |- _ =>
    destruct (typing_ctx_regular _ _ _ _ Hk) as [WE [_ W]];
    apply typing_step with (Q := Q1) (T := T2); auto
  end.
  inv_wf.
  eapply typing_lift; eauto.
  eapply subqtype_trans; eauto. constructor.
  - apply subqual_meet_eliml; auto using subqual_refl.
  - apply sub_refl; auto.
Qed.

Lemma lift_body : forall X b E Qa P e T, typing (X ~ b ++ E) Qa e T -> subqual E Qa P ->
  typing (X ~ b ++ E) P e T.
Proof.
  intros. eapply typing_subqual; eauto.
  apply subqual_weaken_head; auto. apply (typing_regular _ _ _ _ H).
Qed.

Ltac upq_setup H H0 :=
  cinv H0; tinv H;
  let HPQ := fresh "HPQ" in let Hsa := fresh "Hsa" in
  match goal with H1 : subqtype _ _ ?T, H2 : subqtype _ ?T _ |- _ =>
    let Hs := fresh "Hs" in
    assert (Hs := subqtype_trans _ _ _ _ H1 H2);
    apply subqtype_inv in Hs; destruct Hs as [HPQ Hsa]
  end;
  match goal with Hk : typing_ctx _ ?Q1 _ ?T2 |- _ =>
    destruct (typing_ctx_regular _ _ _ _ Hk) as [WE [WQ1 WT2]];
    apply typing_step with (Q := Q1) (T := T2); auto
  end;
  destruct (subqual_regular _ _ _ HPQ) as [_ [WQa WP]].

Lemma pres_upqual_abs : forall E Q Qa V e1 P k T, typing E Q (exp_abs Qa V e1) T ->
  typing_ctx E Q (frame_upqual P :: k) T -> typing_state E 〈 exp_abs P V e1 | k 〉.
Proof.
  intros. upq_setup H H0.
  eapply typing_lift.
  - apply typing_abs with (L := L). intros x Hx. eapply lift_body; eauto.
  - apply subqual_bot; auto.
  - constructor; auto. apply subqual_refl; auto.
Qed.

Lemma pres_upqual_tabs : forall E Q Qa V e1 P k T, typing E Q (exp_tabs Qa V e1) T ->
  typing_ctx E Q (frame_upqual P :: k) T -> typing_state E 〈 exp_tabs P V e1 | k 〉.
Proof.
  intros. upq_setup H H0.
  eapply typing_lift.
  - apply typing_tabs with (L := L). intros x Hx. eapply lift_body; eauto.
  - apply subqual_bot; auto.
  - constructor; auto. apply subqual_refl; auto.
Qed.

Lemma pres_upqual_qabs : forall E Q Qa V e1 P k T, typing E Q (exp_qabs Qa V e1) T ->
  typing_ctx E Q (frame_upqual P :: k) T -> typing_state E 〈 exp_qabs P V e1 | k 〉.
Proof.
  intros. upq_setup H H0.
  eapply typing_lift.
  - apply typing_qabs with (L := L); auto. intros x Hx. eapply lift_body; eauto.
  - apply subqual_bot; auto.
  - constructor; auto. apply subqual_refl; auto.
Qed.

Lemma pres_upqual_inl : forall E Q Qa v1 P k T, typing E Q (exp_inl Qa v1) T ->
  typing_ctx E Q (frame_upqual P :: k) T -> typing_state E 〈 exp_inl P v1 | k 〉.
Proof.
  intros. upq_setup H H0.
  eapply typing_sub; [ | constructor; [apply subqual_refl; eauto | exact Hsa] ].
  apply typing_inl; auto. eapply typing_subqual; eauto. eapply subqual_trans; eauto.
Qed.

Lemma pres_upqual_inr : forall E Q Qa v1 P k T, typing E Q (exp_inr Qa v1) T ->
  typing_ctx E Q (frame_upqual P :: k) T -> typing_state E 〈 exp_inr P v1 | k 〉.
Proof.
  intros. upq_setup H H0.
  eapply typing_sub; [ | constructor; [apply subqual_refl; eauto | exact Hsa] ].
  apply typing_inr; auto. eapply typing_subqual; eauto. eapply subqual_trans; eauto.
Qed.

Lemma pres_upqual_pair : forall E Q Qa v1 v2 P k T, typing E Q (exp_pair Qa v1 v2) T ->
  typing_ctx E Q (frame_upqual P :: k) T -> typing_state E 〈 exp_pair P v1 v2 | k 〉.
Proof.
  intros. upq_setup H H0.
  eapply typing_sub; [ | constructor; [apply subqual_refl; eauto | exact Hsa] ].
  apply typing_pair; auto.
  + eapply typing_subqual; eauto. eapply subqual_trans; eauto.
  + eapply typing_subqual; eauto. eapply subqual_trans; eauto.
Qed.

Lemma preservation_aux : forall E s s',
  typing_state E s ->
  s --> s' ->
  typing_state E s'.
Proof.
  intros E s s' Hty Hstep.
  inversion Hty as [? Q e c T He Hc]; subst.
  inversion Hstep; subst;
  eauto using pres_barrier, pres_app_1, pres_app_2, pres_tapp, pres_qapp, pres_let,
    pres_inl, pres_inr, pres_case, pres_pair_1, pres_pair_2, pres_first, pres_second,
    pres_app_abs, pres_app_tabs, pres_app_qabs, pres_let_value, pres_case_inl,
    pres_case_inr, pres_first_pair, pres_second_pair, pres_make_inl, pres_make_inr,
    pres_make_pair, pres_upqual_1, pres_upqual_abs, pres_upqual_tabs, pres_upqual_qabs,
    pres_upqual_inl, pres_upqual_inr, pres_upqual_pair, pres_check_1, pres_check_val.
Qed.

Theorem preservation : forall E s s',
  typing_state E s ->
  s --> s' ->
  typing_state E s'.
Proof. exact preservation_aux. Qed.


(* ------------------------------------------------------------------ *)
(* Progress                                                             *)

Ltac sub_contra :=
  match goal with H : subqtype _ (qtyp_qtyp _ _) (qtyp_qtyp _ _) |- _ =>
    let H' := fresh in
    apply subqtype_inv in H; destruct H as [_ H']; inversion H'; fail
  end.

Lemma canonical_abs : forall E R f Q T1 T2, value f ->
  typing E R f (qtyp_qtyp Q (typ_arrow T1 T2)) ->
  exists P V e1, f = exp_abs P V e1 /\ subqual E P Q.
Proof.
  intros. inversion H; subst; tinv H0; try sub_contra.
  apply subqtype_inv in HT. destruct HT. eauto.
Qed.

Lemma wf_qua_empty_conc' : forall Q, wf_qua empty Q -> exists q, concretize Q = Some q.
Proof. apply wf_qua_empty_conc. Qed.

Ltac conc_of Q :=
  let q := fresh "q" in let Hq := fresh "Hq" in
  match goal with
  | W : wf_qua empty Q |- _ => destruct (wf_qua_empty_conc Q W) as [q Hq]
  end.

Lemma frame_app_progress : forall Q v f k T, value v ->
  typing_ctx empty Q (frame_app f :: k) T ->
  exists s', 〈 v | frame_app f :: k 〉 --> s'.
Proof.
  intros. cinv H0.
  match goal with Hf : typing _ ?Q1 f (qtyp_qtyp ?Q1 (typ_arrow _ _)),
                  Hk : typing_ctx _ ?Q1 k _ |- _ =>
    destruct (canonical_abs _ _ _ _ _ _ ltac:(eauto) Hf) as [P [V [e1 [? HPQ]]]];
    subst;
    destruct (typing_ctx_regular _ _ _ _ Hk) as [_ [WQ1 _]];
    destruct (subqual_regular _ _ _ HPQ) as [_ [WP _]];
    destruct (wf_qua_empty_conc _ WP) as [t Ht];
    destruct (wf_qua_empty_conc _ WQ1) as [q1 Hq1];
    exists 〈 open_ee e1 v | frame_barrier t :: k 〉;
    apply step_app_abs; auto;
    eapply barrier_compatible_mono;
    [ eapply ctx_barrier_compatible; eauto | eapply conc_subqual; eauto ]
  end.
Qed.

Ltac prog_frame_common :=
  first
  [ (* frame_abs *) eexists; apply step_app_2; auto
  | eexists; apply step_let_value; auto
  | eexists; apply step_make_inl; auto
  | eexists; apply step_make_inr; auto
  | eexists; apply step_pair_2; auto
  | eexists; apply step_make_pair; auto
  | eexists; apply step_barrier; auto ].

Lemma subqual_meet_right : forall E A P Q, subqual E A (qua_meet P Q) -> subqual E A Q.
Proof.
  intros. destruct (subqual_regular _ _ _ H) as [WE [_ W]]. inversion W; subst.
  eapply subqual_trans; eauto. apply subqual_meet_elimr; auto. apply subqual_refl; auto.
Qed.

Lemma progress_abs : forall Q P V e1 c T,
  typing empty Q (exp_abs P V e1) T -> typing_ctx empty Q c T ->
  done_state 〈 exp_abs P V e1 | c 〉 \/ exists s', 〈 exp_abs P V e1 | c 〉 --> s'.
Proof.
  intros.
  assert (Hv : value (exp_abs P V e1)) by (constructor; apply (typing_regular _ _ _ _ H)).
  destruct c as [|f k].
  - left. constructor; auto.
  - right.
    destruct f; try (cinv H0; prog_frame_common; fail);
    try (eapply frame_app_progress; eauto; fail);
    tinv H; cinv H0;
    match goal with H1 : subqtype _ _ T, H2 : subqtype _ T _ |- _ =>
      assert (Hs := subqtype_trans _ _ _ _ H1 H2)
    end; try sub_contra;
    apply subqtype_inv in Hs; destruct Hs as [HPQ _];
    destruct (subqual_regular _ _ _ HPQ) as [_ [WP WP']].
    + (* upqual *)
      destruct (wf_qua_empty_conc _ WP) as [cQ HcQ].
      destruct (wf_qua_empty_conc _ WP') as [cP HcP].
      eexists. eapply step_upqual_abs; eauto. eapply conc_subqual; eauto.
    + (* check *)
      apply subqual_meet_right in HPQ.
      destruct (subqual_regular _ _ _ HPQ) as [_ [_ WR]].
      destruct (wf_qua_empty_conc _ WP) as [cQ HcQ].
      destruct (wf_qua_empty_conc _ WR) as [cP HcP].
      eexists. eapply step_check_abs; eauto. eapply conc_subqual; eauto.
Qed.

Lemma progress_tabs : forall Q P V e1 c T,
  typing empty Q (exp_tabs P V e1) T -> typing_ctx empty Q c T ->
  done_state 〈 exp_tabs P V e1 | c 〉 \/ exists s', 〈 exp_tabs P V e1 | c 〉 --> s'.
Proof.
  intros.
  assert (Hv : value (exp_tabs P V e1)) by (constructor; apply (typing_regular _ _ _ _ H)).
  destruct c as [|f k].
  - left. constructor; auto.
  - right.
    destruct f; try (cinv H0; prog_frame_common; fail);
    try (eapply frame_app_progress; eauto; fail);
    tinv H; cinv H0;
    match goal with H1 : subqtype _ _ T, H2 : subqtype _ T _ |- _ =>
      assert (Hs := subqtype_trans _ _ _ _ H1 H2)
    end; try sub_contra;
    apply subqtype_inv in Hs; destruct Hs as [HPQ _];
    destruct (subqual_regular _ _ _ HPQ) as [_ [WP WP']].
    + (* tabs *)
      destruct (wf_qua_empty_conc _ WP) as [t Ht].
      destruct (wf_qua_empty_conc _ WP') as [q1 Hq1].
      eexists. apply step_app_tabs; eauto.
      * match goal with |- type ?X => match goal with Hs : sub _ X _ |- _ =>
          apply (wf_typ_type empty); apply (sub_regular _ _ _ Hs) end end.
      * eapply barrier_compatible_mono;
        [ eapply ctx_barrier_compatible; eauto | eapply conc_subqual; eauto ].
    + (* upqual *)
      destruct (wf_qua_empty_conc _ WP) as [cQ HcQ].
      destruct (wf_qua_empty_conc _ WP') as [cP HcP].
      eexists. eapply step_upqual_tabs; eauto. eapply conc_subqual; eauto.
    + (* check *)
      apply subqual_meet_right in HPQ.
      destruct (subqual_regular _ _ _ HPQ) as [_ [_ WR]].
      destruct (wf_qua_empty_conc _ WP) as [cQ HcQ].
      destruct (wf_qua_empty_conc _ WR) as [cP HcP].
      eexists. eapply step_check_tabs; eauto. eapply conc_subqual; eauto.
Qed.

Lemma progress_qabs : forall Q P V e1 c T,
  typing empty Q (exp_qabs P V e1) T -> typing_ctx empty Q c T ->
  done_state 〈 exp_qabs P V e1 | c 〉 \/ exists s', 〈 exp_qabs P V e1 | c 〉 --> s'.
Proof.
  intros.
  assert (Hv : value (exp_qabs P V e1)) by (constructor; apply (typing_regular _ _ _ _ H)).
  destruct c as [|f k].
  - left. constructor; auto.
  - right.
    destruct f; try (cinv H0; prog_frame_common; fail);
    try (eapply frame_app_progress; eauto; fail);
    tinv H; cinv H0;
    match goal with H1 : subqtype _ _ T, H2 : subqtype _ T _ |- _ =>
      assert (Hs := subqtype_trans _ _ _ _ H1 H2)
    end; try sub_contra;
    apply subqtype_inv in Hs; destruct Hs as [HPQ _];
    destruct (subqual_regular _ _ _ HPQ) as [_ [WP WP']].
    + (* qabs *)
      destruct (wf_qua_empty_conc _ WP) as [t Ht].
      destruct (wf_qua_empty_conc _ WP') as [q1 Hq1].
      eexists. apply step_app_qabs; eauto.
      * match goal with |- qual ?X => match goal with Hs : subqual _ X _ |- _ =>
          apply (wf_qua_qual empty); apply (subqual_regular _ _ _ Hs) end end.
      * eapply barrier_compatible_mono;
        [ eapply ctx_barrier_compatible; eauto | eapply conc_subqual; eauto ].
    + (* upqual *)
      destruct (wf_qua_empty_conc _ WP) as [cQ HcQ].
      destruct (wf_qua_empty_conc _ WP') as [cP HcP].
      eexists. eapply step_upqual_qabs; eauto. eapply conc_subqual; eauto.
    + (* check *)
      apply subqual_meet_right in HPQ.
      destruct (subqual_regular _ _ _ HPQ) as [_ [_ WR]].
      destruct (wf_qua_empty_conc _ WP) as [cQ HcQ].
      destruct (wf_qua_empty_conc _ WR) as [cP HcP].
      eexists. eapply step_check_qabs; eauto. eapply conc_subqual; eauto.
Qed.

Lemma progress_aux : forall s,
  typing_state empty s ->
  done_state s \/ exists s', s --> s'.
Proof.
  intros s Hs. inversion Hs as [E Q e c T He Hc]; subst.
  destruct e;
  try (right; eexists; econstructor; fail);
  eauto using progress_abs, progress_tabs, progress_qabs;
  tinv He.
  match goal with Hb : binds _ _ empty |- _ => apply binds_nil_iff in Hb; contradiction end.
Qed.

Theorem progress : forall s,
  typing_state empty s ->
  done_state s \/ exists s', s --> s'.
Proof. exact progress_aux. Qed.
