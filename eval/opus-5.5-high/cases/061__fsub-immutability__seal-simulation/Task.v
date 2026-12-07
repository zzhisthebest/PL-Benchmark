From Fsub Require Import Fm_Definitions.

(* ====================================================================== *)

(* ********************************************************************** *)
(** * Locally nameless infrastructure *)

Scheme exp_mut2 := Induction for exp Sort Prop
  with rec_comp_mut2 := Induction for rec_comp Sort Prop.
Combined Scheme exp_rec_mutind from exp_mut2, rec_comp_mut2.

#[export] Hint Constructors type expr record_comp wf_typ wf_env wf_sig value value_record_comp : core.

Scheme expr_mut2 := Induction for expr Sort Prop
  with record_comp_mut2 := Induction for record_comp Sort Prop.
Combined Scheme expr_rec_mutind from expr_mut2, record_comp_mut2.

Scheme typing_mut2 := Induction for typing Sort Prop
  with typing_record_comp_mut2 := Induction for typing_record_comp Sort Prop.
Combined Scheme typing_rec_mutind from typing_mut2, typing_record_comp_mut2.

Scheme red_mut2 := Induction for red Sort Prop
  with red_record_comp_mut2 := Induction for red_record_comp Sort Prop.
Combined Scheme red_rec_mutind from red_mut2, red_record_comp_mut2.

Scheme sealcomp_mut2 := Induction for sealcomp Sort Prop
  with sealcomp_rec_comp_mut2 := Induction for sealcomp_rec_comp Sort Prop.
Combined Scheme sealcomp_rec_mutind from sealcomp_mut2, sealcomp_rec_comp_mut2.

Fixpoint fv_tt (T : typ) {struct T} : atoms :=
  match T with
  | typ_top => {}
  | typ_bvar J => {}
  | typ_fvar X => {{ X }}
  | typ_arrow T1 T2 => (fv_tt T1) `union` (fv_tt T2)
  | typ_all T1 T2 => (fv_tt T1) `union` (fv_tt T2)
  | typ_box T => fv_tt T
  | typ_mut _ T => fv_tt T
  | typ_int T1 T2 => (fv_tt T1) `union` (fv_tt T2)
  | typ_record _ T => fv_tt T
  end.

Fixpoint fv_te (e : exp) {struct e} : atoms :=
  match e with
  | exp_bvar i => {}
  | exp_fvar x => {}
  | exp_abs V e1 => (fv_tt V) `union` (fv_te e1)
  | exp_app e1 e2 => (fv_te e1) `union` (fv_te e2)
  | exp_tabs V e1 => (fv_tt V) `union` (fv_te e1)
  | exp_tapp e1 V => (fv_tt V) `union` (fv_te e1)
  | exp_let e1 e2 => (fv_te e1) `union` (fv_te e2)
  | exp_box e => fv_te e
  | exp_unbox e => fv_te e
  | exp_set_box e1 e2 => (fv_te e1) `union` (fv_te e2)
  | exp_ref l => {}
  | exp_seal e => fv_te e
  | exp_record r => fv_te_rec r
  | exp_record_read e a => fv_te e
  | exp_record_write e1 a e2 => (fv_te e1) `union` (fv_te e2)
  end
with fv_te_rec (r : rec_comp) {struct r} : atoms :=
  match r with
  | rec_empty => {}
  | rec_exp a e r => (fv_te e) `union` (fv_te_rec r)
  | rec_ref a l r => fv_te_rec r
  end.

Fixpoint fv_ee (e : exp) {struct e} : atoms :=
  match e with
  | exp_bvar i => {}
  | exp_fvar x => {{ x }}
  | exp_abs V e1 => (fv_ee e1)
  | exp_app e1 e2 => (fv_ee e1) `union` (fv_ee e2)
  | exp_tabs V e1 => (fv_ee e1)
  | exp_tapp e1 V => (fv_ee e1)
  | exp_let e1 e2 => (fv_ee e1) `union` (fv_ee e2)
  | exp_box e => fv_ee e
  | exp_unbox e => fv_ee e
  | exp_set_box e1 e2 => (fv_ee e1) `union` (fv_ee e2)
  | exp_ref l => {}
  | exp_seal e => fv_ee e
  | exp_record r => fv_ee_rec r
  | exp_record_read e a => fv_ee e
  | exp_record_write e1 a e2 => (fv_ee e1) `union` (fv_ee e2)
  end
with fv_ee_rec (r : rec_comp) {struct r} : atoms :=
  match r with
  | rec_empty => {}
  | rec_exp a e r => (fv_ee e) `union` (fv_ee_rec r)
  | rec_ref a l r => fv_ee_rec r
  end.

Fixpoint subst_tt (Z : atom) (U : typ) (T : typ) {struct T} : typ :=
  match T with
  | typ_top => typ_top
  | typ_bvar J => typ_bvar J
  | typ_fvar X => if X == Z then U else T
  | typ_arrow T1 T2 => typ_arrow (subst_tt Z U T1) (subst_tt Z U T2)
  | typ_all T1 T2 => typ_all (subst_tt Z U T1) (subst_tt Z U T2)
  | typ_box T => typ_box (subst_tt Z U T)
  | typ_mut m T => typ_mut m (subst_tt Z U T)
  | typ_int T1 T2 => typ_int (subst_tt Z U T1) (subst_tt Z U T2)
  | typ_record a T => typ_record a (subst_tt Z U T)
  end.

Fixpoint subst_te (Z : atom) (U : typ) (e : exp) {struct e} : exp :=
  match e with
  | exp_bvar i => exp_bvar i
  | exp_fvar x => exp_fvar x
  | exp_abs V e1 => exp_abs (subst_tt Z U V) (subst_te Z U e1)
  | exp_app e1 e2 => exp_app (subst_te Z U e1) (subst_te Z U e2)
  | exp_tabs V e1 => exp_tabs (subst_tt Z U V) (subst_te Z U e1)
  | exp_tapp e1 V => exp_tapp (subst_te Z U e1) (subst_tt Z U V)
  | exp_let e1 e2 => exp_let (subst_te Z U e1) (subst_te Z U e2)
  | exp_box e => exp_box (subst_te Z U e)
  | exp_unbox e => exp_unbox (subst_te Z U e)
  | exp_set_box e1 e2 => exp_set_box (subst_te Z U e1) (subst_te Z U e2)
  | exp_ref l => exp_ref l
  | exp_seal e => exp_seal (subst_te Z U e)
  | exp_record r => exp_record (subst_te_rec Z U r)
  | exp_record_read e a => exp_record_read (subst_te Z U e) a
  | exp_record_write e1 a e2 =>
      exp_record_write (subst_te Z U e1) a (subst_te Z U e2)
  end
with subst_te_rec (Z : atom) (U : typ) (r : rec_comp) {struct r} : rec_comp :=
  match r with
  | rec_empty => rec_empty
  | rec_exp a e r => rec_exp a (subst_te Z U e) (subst_te_rec Z U r)
  | rec_ref a l r => rec_ref a l (subst_te_rec Z U r)
  end.

Fixpoint subst_ee (z : atom) (u : exp) (e : exp) {struct e} : exp :=
  match e with
  | exp_bvar i => exp_bvar i
  | exp_fvar x => if x == z then u else e
  | exp_abs V e1 => exp_abs V (subst_ee z u e1)
  | exp_app e1 e2 => exp_app (subst_ee z u e1) (subst_ee z u e2)
  | exp_tabs V e1 => exp_tabs V (subst_ee z u e1)
  | exp_tapp e1 V => exp_tapp (subst_ee z u e1) V
  | exp_let e1 e2 => exp_let (subst_ee z u e1) (subst_ee z u e2)
  | exp_box e => exp_box (subst_ee z u e)
  | exp_unbox e => exp_unbox (subst_ee z u e)
  | exp_set_box e1 e2 => exp_set_box (subst_ee z u e1) (subst_ee z u e2)
  | exp_ref l => exp_ref l
  | exp_seal e => exp_seal (subst_ee z u e)
  | exp_record r => exp_record (subst_ee_rec z u r)
  | exp_record_read e a => exp_record_read (subst_ee z u e) a
  | exp_record_write e1 a e2 =>
      exp_record_write (subst_ee z u e1) a (subst_ee z u e2)
  end
with subst_ee_rec (z : atom) (u : exp) (r : rec_comp) {struct r} : rec_comp :=
  match r with
  | rec_empty => rec_empty
  | rec_exp a e r => rec_exp a (subst_ee z u e) (subst_ee_rec z u r)
  | rec_ref a l r => rec_ref a l (subst_ee_rec z u r)
  end.

Definition subst_tb (Z : atom) (P : typ) (b : binding) : binding :=
  match b with
  | bind_sub T => bind_sub (subst_tt Z P T)
  | bind_typ T => bind_typ (subst_tt Z P T)
  end.

Ltac gather_atoms ::=
  let A := gather_atoms_with (fun x : atoms => x) in
  let B := gather_atoms_with (fun x : atom => singleton x) in
  let C := gather_atoms_with (fun x : exp => fv_te x) in
  let D := gather_atoms_with (fun x : exp => fv_ee x) in
  let E := gather_atoms_with (fun x : typ => fv_tt x) in
  let F := gather_atoms_with (fun x : env => dom x) in
  constr:(A `union` B `union` C `union` D `union` E `union` F).

(* ---------------------------------------------------------------------- *)
(** ** Types *)

Lemma open_tt_rec_type_aux : forall T j V i U,
  i <> j ->
  open_tt_rec j V T = open_tt_rec i U (open_tt_rec j V T) ->
  T = open_tt_rec i U T.
Proof with congruence || eauto.
  induction T; intros j V i U Neq H; simpl in *; inversion H; f_equal...
  destruct (j == n)... destruct (i == n)...
Qed.

Lemma open_tt_rec_type : forall T U k,
  type T ->
  T = open_tt_rec k U T.
Proof with auto.
  intros T U k Htyp. revert k.
  induction Htyp; intros k; simpl; f_equal...
  unfold open_tt in *.
  pick fresh X.
  apply (open_tt_rec_type_aux T2 0 (typ_fvar X))...
Qed.

Lemma subst_tt_fresh : forall Z U T,
   Z `notin` fv_tt T ->
   T = subst_tt Z U T.
Proof with auto.
  induction T; simpl; intro H; f_equal...
  destruct (a == Z)... fsetdec.
Qed.

Lemma subst_tt_open_tt_rec : forall T1 T2 X P k,
  type P ->
  subst_tt X P (open_tt_rec k T2 T1) =
    open_tt_rec k (subst_tt X P T2) (subst_tt X P T1).
Proof with auto.
  intros T1 T2 X P k WP. revert k.
  induction T1; intros k; simpl; f_equal...
  destruct (k == n); subst...
  destruct (a == X); subst... apply open_tt_rec_type...
Qed.

Lemma subst_tt_open_tt : forall T1 T2 (X:atom) P,
  type P ->
  subst_tt X P (open_tt T1 T2) = open_tt (subst_tt X P T1) (subst_tt X P T2).
Proof with auto.
  intros. unfold open_tt. apply subst_tt_open_tt_rec...
Qed.

Lemma subst_tt_open_tt_var : forall (X Y:atom) P T,
  Y <> X ->
  type P ->
  open_tt (subst_tt X P T) Y = subst_tt X P (open_tt T Y).
Proof with congruence || auto.
  intros X Y P T Neq Wu.
  unfold open_tt.
  rewrite subst_tt_open_tt_rec...
  simpl.
  destruct (Y == X)...
Qed.

Lemma subst_tt_intro_rec : forall X T2 U k,
  X `notin` fv_tt T2 ->
  open_tt_rec k U T2 = subst_tt X U (open_tt_rec k (typ_fvar X) T2).
Proof with congruence || auto.
  induction T2; intros U k Fr; simpl in *; f_equal...
  destruct (k == n)... simpl. destruct (X == X)...
  destruct (a == X)... fsetdec.
Qed.

Lemma subst_tt_intro : forall X T2 U,
  X `notin` fv_tt T2 ->
  open_tt T2 U = subst_tt X U (open_tt T2 X).
Proof with auto.
  intros X T2 U Fr.
  unfold open_tt.
  apply subst_tt_intro_rec...
Qed.

Lemma subst_tt_type : forall Z P T,
  type T ->
  type P ->
  type (subst_tt Z P T).
Proof with auto.
  intros Z P T HT HP.
  induction HT; simpl; auto.
  - match goal with |- context [eq_dec ?a ?b] => destruct (eq_dec a b) end; auto.
  - pick fresh Y and apply type_all; auto.
    rewrite subst_tt_open_tt_var; auto.
Qed.

(* ---------------------------------------------------------------------- *)
(** ** Expressions *)

Lemma open_te_rec_expr_aux :
  (forall e j u i P,
    open_ee_rec j u e = open_te_rec i P (open_ee_rec j u e) ->
    e = open_te_rec i P e) /\
  (forall r j u i P,
    open_ee_record_rec j u r = open_te_record_rec i P (open_ee_record_rec j u r) ->
    r = open_te_record_rec i P r).
Proof with congruence || eauto.
  apply exp_rec_mutind; intros; simpl in *; try (match goal with H: _ = _ |- _ => inversion H end); f_equal...
Qed.

Lemma open_te_rec_type_aux :
  (forall e j Q i P,
    i <> j ->
    open_te_rec j Q e = open_te_rec i P (open_te_rec j Q e) ->
    e = open_te_rec i P e) /\
  (forall r j Q i P,
    i <> j ->
    open_te_record_rec j Q r = open_te_record_rec i P (open_te_record_rec j Q r) ->
    r = open_te_record_rec i P r).
Proof.
  apply exp_rec_mutind; intros; simpl in *; try (match goal with H: _ = _ |- _ => inversion H end); f_equal;
    eauto using open_tt_rec_type_aux.
Qed.

Lemma open_te_rec_expr_both :
  (forall e, expr e -> forall U k, e = open_te_rec k U e) /\
  (forall r, record_comp r -> forall U k, r = open_te_record_rec k U r).
Proof.
  apply expr_rec_mutind; intros; simpl; f_equal; auto using open_tt_rec_type.
  - unfold open_ee in *. pick fresh x.
    eapply (proj1 open_te_rec_expr_aux) with (j := 0) (u := exp_fvar x).
    auto.
  - unfold open_te in *. pick fresh X.
    eapply (proj1 open_te_rec_type_aux) with (j := 0) (Q := typ_fvar X).
    auto. auto.
  - unfold open_ee in *. pick fresh x.
    eapply (proj1 open_te_rec_expr_aux) with (j := 0) (u := exp_fvar x).
    auto.
Qed.

Lemma open_te_rec_expr : forall e U k,
  expr e -> e = open_te_rec k U e.
Proof. intros. apply open_te_rec_expr_both; auto. Qed.

Lemma open_ee_rec_expr_aux :
  (forall e j v u i,
    i <> j ->
    open_ee_rec j v e = open_ee_rec i u (open_ee_rec j v e) ->
    e = open_ee_rec i u e) /\
  (forall r j v u i,
    i <> j ->
    open_ee_record_rec j v r = open_ee_record_rec i u (open_ee_record_rec j v r) ->
    r = open_ee_record_rec i u r).
Proof with congruence || eauto.
  apply exp_rec_mutind; intros; simpl in *; try (match goal with H: _ = _ |- _ => inversion H end); f_equal...
  destruct (j == n)... destruct (i == n)...
Qed.

Lemma open_ee_rec_type_aux :
  (forall e j V u i,
    open_te_rec j V e = open_ee_rec i u (open_te_rec j V e) ->
    e = open_ee_rec i u e) /\
  (forall r j V u i,
    open_te_record_rec j V r = open_ee_record_rec i u (open_te_record_rec j V r) ->
    r = open_ee_record_rec i u r).
Proof with congruence || eauto.
  apply exp_rec_mutind; intros; simpl in *; try (match goal with H: _ = _ |- _ => inversion H end); f_equal...
Qed.

Lemma open_ee_rec_expr_both :
  (forall e, expr e -> forall u k, e = open_ee_rec k u e) /\
  (forall r, record_comp r -> forall u k, r = open_ee_record_rec k u r).
Proof.
  apply expr_rec_mutind; intros; simpl; f_equal; auto.
  - unfold open_ee in *. pick fresh x.
    eapply (proj1 open_ee_rec_expr_aux) with (j := 0) (v := exp_fvar x).
    auto. auto.
  - unfold open_te in *. pick fresh X.
    eapply (proj1 open_ee_rec_type_aux) with (j := 0) (V := typ_fvar X).
    auto.
  - unfold open_ee in *. pick fresh x.
    eapply (proj1 open_ee_rec_expr_aux) with (j := 0) (v := exp_fvar x).
    auto. auto.
Qed.

Lemma open_ee_rec_expr : forall u e k,
  expr e -> e = open_ee_rec k u e.
Proof. intros. apply open_ee_rec_expr_both; auto. Qed.

Lemma subst_te_fresh_both : forall X U,
  (forall e, X `notin` fv_te e -> e = subst_te X U e) /\
  (forall r, X `notin` fv_te_rec r -> r = subst_te_rec X U r).
Proof.
  intros X U. apply exp_rec_mutind; intros; simpl in *; f_equal;
    auto using subst_tt_fresh.
Qed.

Lemma subst_te_fresh : forall X U e,
  X `notin` fv_te e -> e = subst_te X U e.
Proof. intros. apply subst_te_fresh_both; auto. Qed.

Lemma subst_te_open_te_rec_both : forall X P, type P ->
  (forall e T k, subst_te X P (open_te_rec k T e) =
    open_te_rec k (subst_tt X P T) (subst_te X P e)) /\
  (forall r T k, subst_te_rec X P (open_te_record_rec k T r) =
    open_te_record_rec k (subst_tt X P T) (subst_te_rec X P r)).
Proof.
  intros X P HP. apply exp_rec_mutind; intros; simpl in *; f_equal;
    auto using subst_tt_open_tt_rec.
Qed.

Lemma subst_te_open_te : forall e T X U,
  type U ->
  subst_te X U (open_te e T) = open_te (subst_te X U e) (subst_tt X U T).
Proof. intros. unfold open_te. apply subst_te_open_te_rec_both; auto. Qed.

Lemma subst_te_open_te_var : forall (X Y:atom) U e,
  Y <> X ->
  type U ->
  open_te (subst_te X U e) Y = subst_te X U (open_te e Y).
Proof with congruence || auto.
  intros X Y U e Neq WU.
  rewrite subst_te_open_te...
  simpl. destruct (Y == X)...
Qed.

Lemma subst_te_intro_rec_both : forall X U,
  (forall e k, X `notin` fv_te e ->
    open_te_rec k U e = subst_te X U (open_te_rec k (typ_fvar X) e)) /\
  (forall r k, X `notin` fv_te_rec r ->
    open_te_record_rec k U r = subst_te_rec X U (open_te_record_rec k (typ_fvar X) r)).
Proof.
  intros X U. apply exp_rec_mutind; intros; simpl in *; f_equal;
    auto using subst_tt_intro_rec.
Qed.

Lemma subst_te_intro : forall X e U,
  X `notin` fv_te e ->
  open_te e U = subst_te X U (open_te e X).
Proof. intros. unfold open_te. apply subst_te_intro_rec_both; auto. Qed.

Lemma subst_ee_fresh_both : forall x u,
  (forall e, x `notin` fv_ee e -> e = subst_ee x u e) /\
  (forall r, x `notin` fv_ee_rec r -> r = subst_ee_rec x u r).
Proof.
  intros x u. apply exp_rec_mutind; intros; simpl in *; f_equal; auto.
  destruct (a == x); auto. fsetdec.
Qed.

Lemma subst_ee_fresh : forall (x: atom) u e,
  x `notin` fv_ee e -> e = subst_ee x u e.
Proof. intros. apply subst_ee_fresh_both; auto. Qed.

Lemma subst_ee_open_ee_rec_both : forall x u, expr u ->
  (forall e1 e2 k, subst_ee x u (open_ee_rec k e2 e1) =
    open_ee_rec k (subst_ee x u e2) (subst_ee x u e1)) /\
  (forall r e2 k, subst_ee_rec x u (open_ee_record_rec k e2 r) =
    open_ee_record_rec k (subst_ee x u e2) (subst_ee_rec x u r)).
Proof.
  intros x u Hu. apply exp_rec_mutind; intros; simpl in *; f_equal; auto.
  - destruct (k == n); subst; simpl; auto.
  - destruct (a == x); subst; simpl; auto. apply open_ee_rec_expr; auto.
Qed.

Lemma subst_ee_open_ee : forall e1 e2 x u,
  expr u ->
  subst_ee x u (open_ee e1 e2) =
    open_ee (subst_ee x u e1) (subst_ee x u e2).
Proof. intros. unfold open_ee. apply subst_ee_open_ee_rec_both; auto. Qed.

Lemma subst_ee_open_ee_var : forall (x y:atom) u e,
  y <> x ->
  expr u ->
  open_ee (subst_ee x u e) y = subst_ee x u (open_ee e y).
Proof with congruence || auto.
  intros x y u e Neq Wu.
  unfold open_ee.
  rewrite (proj1 (subst_ee_open_ee_rec_both x u Wu))...
  simpl. destruct (y == x)...
Qed.

Lemma subst_te_open_ee_rec_both : forall Z P,
  (forall e1 e2 k, subst_te Z P (open_ee_rec k e2 e1) =
    open_ee_rec k (subst_te Z P e2) (subst_te Z P e1)) /\
  (forall r e2 k, subst_te_rec Z P (open_ee_record_rec k e2 r) =
    open_ee_record_rec k (subst_te Z P e2) (subst_te_rec Z P r)).
Proof.
  intros Z P. apply exp_rec_mutind; intros; simpl in *; f_equal; auto.
  destruct (k == n); subst; simpl; auto.
Qed.

Lemma subst_te_open_ee_var : forall Z (x:atom) P e,
  open_ee (subst_te Z P e) x = subst_te Z P (open_ee e x).
Proof.
  intros. unfold open_ee. rewrite (proj1 (subst_te_open_ee_rec_both Z P)). auto.
Qed.

Lemma subst_ee_open_te_rec_both : forall z u, expr u ->
  (forall e P k, subst_ee z u (open_te_rec k P e) =
    open_te_rec k P (subst_ee z u e)) /\
  (forall r P k, subst_ee_rec z u (open_te_record_rec k P r) =
    open_te_record_rec k P (subst_ee_rec z u r)).
Proof.
  intros z u Hu. apply exp_rec_mutind; intros; simpl in *; f_equal; auto.
  destruct (a == z); subst; simpl; auto. apply open_te_rec_expr; auto.
Qed.

Lemma subst_ee_open_te_var : forall z (X:atom) u e,
  expr u ->
  open_te (subst_ee z u e) X = subst_ee z u (open_te e X).
Proof.
  intros. unfold open_te. rewrite (proj1 (subst_ee_open_te_rec_both z u H)). auto.
Qed.

Lemma subst_ee_intro_rec_both : forall x u,
  (forall e k, x `notin` fv_ee e ->
    open_ee_rec k u e = subst_ee x u (open_ee_rec k (exp_fvar x) e)) /\
  (forall r k, x `notin` fv_ee_rec r ->
    open_ee_record_rec k u r = subst_ee_rec x u (open_ee_record_rec k (exp_fvar x) r)).
Proof.
  intros x u. apply exp_rec_mutind; intros; simpl in *; f_equal; auto.
  - destruct (k == n); subst; simpl; auto. destruct (x == x); congruence.
  - destruct (a == x); subst; auto. fsetdec.
Qed.

Lemma subst_ee_intro : forall x e u,
  x `notin` fv_ee e ->
  open_ee e u = subst_ee x u (open_ee e x).
Proof. intros. unfold open_ee. apply subst_ee_intro_rec_both; auto. Qed.

(* ====================================================================== *)

Tactic Notation "rewrite_env" constr(E) :=
  match goal with
  | |- context[?x] => change x with E
  | |- context[?x] => replace x with E;
                      [ | try reflexivity; simpl_env; reflexivity ]
  end.

(* ---------------------------------------------------------------------- *)
(** ** Well-formedness *)

Lemma type_from_wf_typ : forall E T,
  wf_typ E T -> type T.
Proof.
  intros E T H; induction H; eauto.
Qed.

Lemma wf_typ_weakening : forall T E F G,
  wf_typ (G ++ E) T ->
  uniq (G ++ F ++ E) ->
  wf_typ (G ++ F ++ E) T.
Proof with simpl_env; eauto.
  intros T E F G Hwf_typ Hk.
  remember (G ++ E) as F'.
  generalize dependent G.
  induction Hwf_typ; intros G Hok Heq; subst...
  - pick fresh Y and apply wf_typ_all...
    rewrite_env ((Y ~ bind_sub T1 ++ G) ++ F ++ E).
    apply H0...
Qed.

Lemma wf_typ_weaken_head : forall T E F,
  wf_typ E T ->
  uniq (F ++ E) ->
  wf_typ (F ++ E) T.
Proof.
  intros.
  rewrite_env (nil ++ F ++ E).
  apply wf_typ_weakening; simpl_env; auto.
Qed.

Lemma wf_typ_narrowing : forall V U T E F X,
  wf_typ (F ++ X ~ bind_sub V ++ E) T ->
  wf_typ (F ++ X ~ bind_sub U ++ E) T.
Proof with simpl_env; eauto.
  intros V U T E F X Hwf_typ.
  remember (F ++ X ~ bind_sub V ++ E) as G.
  generalize dependent F.
  induction Hwf_typ; intros F Heq; subst...
  - analyze_binds H...
  - pick fresh Y and apply wf_typ_all...
    rewrite_env ((Y ~ bind_sub T1 ++ F) ++ X ~ bind_sub U ++ E).
    apply H0...
Qed.

Lemma wf_typ_strengthening : forall E F x U T,
 wf_typ (F ++ x ~ bind_typ U ++ E) T ->
 wf_typ (F ++ E) T.
Proof with simpl_env; eauto.
  intros E F x U T H.
  remember (F ++ x ~ bind_typ U ++ E) as G.
  generalize dependent F.
  induction H; intros F Heq; subst...
  - analyze_binds H...
  - pick fresh Y and apply wf_typ_all...
    rewrite_env ((Y ~ bind_sub T1 ++ F) ++ E).
    apply H1...
Qed.

Lemma wf_typ_subst_tb : forall F Q E Z P T,
  wf_typ (F ++ Z ~ bind_sub Q ++ E) T ->
  wf_typ E P ->
  uniq (map (subst_tb Z P) F ++ E) ->
  wf_typ (map (subst_tb Z P) F ++ E) (subst_tt Z P T).
Proof with simpl_env; eauto using wf_typ_weaken_head, type_from_wf_typ.
  intros F Q E Z P T WT WP.
  remember (F ++ Z ~ bind_sub Q ++ E) as G.
  generalize dependent F.
  induction WT; intros F EQ Ok; subst; simpl subst_tt...
  - destruct (X == Z); subst...
    analyze_binds H...
    apply (wf_typ_var (subst_tt Z P U)).
    apply binds_app_2.
    change (bind_sub (subst_tt Z P U)) with (subst_tb Z P (bind_sub U)).
    apply binds_map_2. auto.
  - pick fresh Y and apply wf_typ_all...
    rewrite subst_tt_open_tt_var...
    rewrite_env (map (subst_tb Z P) (Y ~ bind_sub T1 ++ F) ++ E).
    apply H0...
Qed.

Lemma wf_typ_open : forall E U T1 T2,
  uniq E ->
  wf_typ E (typ_all T1 T2) ->
  wf_typ E U ->
  wf_typ E (open_tt T2 U).
Proof with simpl_env; eauto.
  intros E U T1 T2 Ok WA WU.
  inversion WA; subst.
  pick fresh X.
  rewrite (subst_tt_intro X)...
  rewrite_env (map (subst_tb X U) nil ++ E).
  eapply wf_typ_subst_tb...
Qed.

Lemma uniq_from_wf_env : forall E,
  wf_env E ->
  uniq E.
Proof.
  intros E H; induction H; auto.
Qed.

#[export] Hint Resolve uniq_from_wf_env : core.

Lemma wf_typ_from_binds_typ : forall x U E,
  wf_env E ->
  binds x (bind_typ U) E ->
  wf_typ E U.
Proof with auto using wf_typ_weaken_head.
  induction 1; intros J; analyze_binds J...
  - injection BindsTacVal; intros; subst...
Qed.

Lemma wf_typ_from_binds_sub : forall x U E,
  wf_env E ->
  binds x (bind_sub U) E ->
  wf_typ E U.
Proof with auto using wf_typ_weaken_head.
  induction 1; intros J; analyze_binds J...
  - injection BindsTacVal; intros; subst...
Qed.

Lemma wf_typ_from_wf_env_typ : forall x T E,
  wf_env (x ~ bind_typ T ++ E) ->
  wf_typ E T.
Proof.
  intros x T E H. inversion H; auto.
Qed.

Lemma wf_typ_from_wf_env_sub : forall x T E,
  wf_env (x ~ bind_sub T ++ E) ->
  wf_typ E T.
Proof.
  intros x T E H. inversion H; auto.
Qed.

Lemma wf_env_narrowing : forall V E F U X,
  wf_env (F ++ X ~ bind_sub V ++ E) ->
  wf_typ E U ->
  wf_env (F ++ X ~ bind_sub U ++ E).
Proof with eauto using wf_typ_narrowing.
  induction F; intros U X Wf_env Wf;
    inversion Wf_env; subst; simpl_env in *...
Qed.

Lemma wf_env_strengthening : forall x T E F,
  wf_env (F ++ x ~ bind_typ T ++ E) ->
  wf_env (F ++ E).
Proof with eauto using wf_typ_strengthening.
  induction F; intros Wf_env; inversion Wf_env; subst; simpl_env in *...
Qed.

Lemma notin_fv_tt_open : forall (Y X : atom) T,
  X `notin` fv_tt (open_tt T Y) ->
  X `notin` fv_tt T.
Proof.
 intros Y X T. unfold open_tt.
 generalize 0.
 induction T; simpl; intros k Fr; eauto.
Qed.

Lemma notin_fv_wf : forall (E : env) (X : atom) (T : typ),
  wf_typ E T ->
  X `notin` dom E ->
  X `notin` fv_tt T.
Proof with auto.
  intros E X T Wf_typ.
  induction Wf_typ; intros Fr; simpl...
  - assert (X0 `in` (dom E))...
    eapply binds_In; eauto.
    fsetdec.
  - apply notin_union...
    pick fresh Y.
    apply (notin_fv_tt_open Y)...
Qed.

Lemma map_subst_tb_id : forall G Z P,
  wf_env G ->
  Z `notin` dom G ->
  G = map (subst_tb Z P) G.
Proof with auto.
  intros G Z P H.
  induction H; simpl; intros Fr; simpl_env...
  - rewrite <- IHwf_env...
    rewrite <- subst_tt_fresh... eapply notin_fv_wf; eauto.
  - rewrite <- IHwf_env...
    rewrite <- subst_tt_fresh... eapply notin_fv_wf; eauto.
Qed.

Lemma wf_env_subst_tb : forall Q Z P E F,
  wf_env (F ++ Z ~ bind_sub Q ++ E) ->
  wf_typ E P ->
  wf_env (map (subst_tb Z P) F ++ E).
Proof with eauto 6 using wf_typ_subst_tb.
  induction F; intros Wf_env WP; simpl_env;
    inversion Wf_env; simpl_env in *; simpl subst_tb...
Qed.

(* ====================================================================== *)

(* ---------------------------------------------------------------------- *)
(** ** Signatures *)

Lemma wf_env_from_wf_sig : forall E R, wf_sig E R -> wf_env E.
Proof. induction 1; auto. Qed.

#[export] Hint Resolve wf_env_from_wf_sig : core.

Lemma wf_sig_weakening : forall E F G R,
  wf_sig (G ++ E) R -> wf_env (G ++ F ++ E) -> wf_sig (G ++ F ++ E) R.
Proof.
  intros E F G R H. remember (G ++ E) as E0. revert HeqE0.
  induction H; intros; subst; auto.
  apply wf_sig_typ; auto. apply wf_typ_weakening; auto.
Qed.

Lemma wf_sig_weaken_head : forall E F R,
  wf_sig E R -> wf_env (F ++ E) -> wf_sig (F ++ E) R.
Proof.
  intros. rewrite_env (nil ++ F ++ E). apply wf_sig_weakening; simpl_env; auto.
Qed.

Lemma wf_sig_from_empty : forall E R,
  wf_sig empty R -> wf_env E -> wf_sig E R.
Proof.
  intros. rewrite_env (E ++ empty). apply wf_sig_weaken_head; simpl_env; auto.
Qed.

Lemma wf_sig_strengthening : forall E F x U R,
  wf_sig (F ++ x ~ bind_typ U ++ E) R -> wf_sig (F ++ E) R.
Proof.
  intros E F x U R H. remember (F ++ x ~ bind_typ U ++ E) as E0. revert HeqE0.
  induction H; intros; subst.
  - apply wf_sig_empty. eapply wf_env_strengthening; eauto.
  - apply wf_sig_typ; auto. eapply wf_typ_strengthening; eauto.
Qed.

Lemma wf_sig_binds : forall E R l T,
  wf_sig E R -> Signatures.binds l (bind_sig T) R -> wf_typ E T.
Proof.
  induction 1; intros Hb.
  - inversion Hb.
  - destruct Hb as [Hb | Hb].
    + inversion Hb; subst; auto.
    + auto.
Qed.

Lemma wf_sig_uniq : forall E R, wf_sig E R -> Signatures.uniq R.
Proof.
  induction 1; [apply Signatures.uniq_nil |].
  apply Signatures.uniq_push; auto.
Qed.

Lemma wf_sig_binds_unique : forall E R l T1 T2,
  wf_sig E R ->
  Signatures.binds l (bind_sig T1) R ->
  Signatures.binds l (bind_sig T2) R -> T1 = T2.
Proof.
  intros.
  assert (bind_sig T1 = bind_sig T2).
  { eapply Signatures.binds_unique; eauto using wf_sig_uniq. }
  inversion H2; auto.
Qed.

(* ---------------------------------------------------------------------- *)
(** ** Subtyping basics *)

Lemma sub_regular : forall E S T,
  sub E S T -> wf_env E /\ wf_typ E S /\ wf_typ E T.
Proof.
  intros E S T H.
  induction H; repeat (match goal with H : _ /\ _ |- _ => destruct H end);
    repeat split; eauto.
  - pick fresh Y and apply wf_typ_all; auto.
    destruct (H1 Y) as [_ [Hw _]]; auto.
    rewrite_env (nil ++ Y ~ bind_sub S1 ++ E).
    apply (wf_typ_narrowing T1). simpl_env. auto.
  - pick fresh Y and apply wf_typ_all; auto.
    destruct (H1 Y) as [_ [_ Hw]]; auto.
Qed.

Lemma sub_reflexivity : forall E T,
  wf_env E -> wf_typ E T -> sub E T T.
Proof.
  intros E T Ok Wf. induction Wf.
  - apply sub_top; auto.
  - apply sub_refl_tvar; eauto.
  - apply sub_arrow; auto.
  - apply sub_all with (L := L `union` dom E); auto.
  - apply sub_box; auto.
  - apply sub_readonly; auto.
  - apply sub_inter; [apply sub_inter_left | apply sub_inter_right]; auto.
  - apply sub_record; auto.
Qed.

Lemma sub_weakening : forall E F G S T,
  sub (G ++ E) S T -> wf_env (G ++ F ++ E) -> sub (G ++ F ++ E) S T.
Proof.
  intros E F G S T Sub.
  remember (G ++ E) as H.
  generalize dependent G.
  induction Sub; intros G EQ Ok; subst.
  - apply sub_top; eauto using wf_typ_weakening, uniq_from_wf_env.
  - apply sub_refl_tvar; eauto using wf_typ_weakening, uniq_from_wf_env.
  - apply (sub_trans_tvar U); eauto using binds_weaken.
  - apply sub_arrow; auto.
  - pick fresh Y and apply sub_all; auto.
    rewrite_env ((Y ~ bind_sub T1 ++ G) ++ F ++ E).
    apply H0; auto.
    simpl_env. apply wf_env_sub; auto.
    apply wf_typ_weakening; eauto using uniq_from_wf_env.
    apply (proj1 (proj2 (sub_regular _ _ _ Sub))).
  - apply sub_box; auto.
  - apply sub_readonly; auto.
  - apply sub_readonly_mutable; auto.
  - apply sub_trans with T2; auto.
  - apply sub_inter_left; eauto using wf_typ_weakening, uniq_from_wf_env.
  - apply sub_inter_right; eauto using wf_typ_weakening, uniq_from_wf_env.
  - apply sub_inter; auto.
  - apply sub_record; auto.
  - apply sub_readonly_record; auto.
  - apply sub_denormalize; eauto using wf_typ_weakening, uniq_from_wf_env.
Qed.

Lemma sub_weaken_head : forall E F S T,
  sub E S T -> wf_env (F ++ E) -> sub (F ++ E) S T.
Proof.
  intros. rewrite_env (nil ++ F ++ E). apply sub_weakening; simpl_env; auto.
Qed.

Lemma sub_narrowing : forall Q F E Z P S T,
  sub E P Q ->
  sub (F ++ Z ~ bind_sub Q ++ E) S T ->
  sub (F ++ Z ~ bind_sub P ++ E) S T.
Proof.
  intros Q F E Z P S T PsubQ SsubT.
  destruct (sub_regular _ _ _ PsubQ) as [HE [HP HQ]].
  remember (F ++ Z ~ bind_sub Q ++ E) as G. generalize dependent F.
  induction SsubT; intros F EQ; subst.
  - apply sub_top; eauto using wf_env_narrowing, wf_typ_narrowing.
  - apply sub_refl_tvar; eauto using wf_env_narrowing, wf_typ_narrowing.
  - destruct (X == Z).
    + subst.
      assert (U = Q).
      { assert (bind_sub U = bind_sub Q).
        { eapply binds_mid_eq; eauto.
          apply uniq_from_wf_env. apply (proj1 (sub_regular _ _ _ SsubT)). }
        inversion H0; auto. }
      subst.
      apply (sub_trans_tvar P); auto.
      apply sub_trans with Q; auto.
      rewrite_env (nil ++ (F ++ Z ~ bind_sub P) ++ E).
      apply sub_weakening; simpl_env; auto.
      eapply wf_env_narrowing; eauto. apply (proj1 (sub_regular _ _ _ SsubT)).
    + apply (sub_trans_tvar U); auto.
      analyze_binds H.
  - apply sub_arrow; auto.
  - pick fresh Y and apply sub_all; auto.
    rewrite_env ((Y ~ bind_sub T1 ++ F) ++ Z ~ bind_sub P ++ E).
    apply H0; auto.
  - apply sub_box; auto.
  - apply sub_readonly; auto.
  - apply sub_readonly_mutable; auto.
  - apply sub_trans with T2; auto.
  - apply sub_inter_left; eauto using wf_env_narrowing, wf_typ_narrowing.
  - apply sub_inter_right; eauto using wf_env_narrowing, wf_typ_narrowing.
  - apply sub_inter; auto.
  - apply sub_record; auto.
  - apply sub_readonly_record; auto.
  - apply sub_denormalize; eauto using wf_env_narrowing, wf_typ_narrowing.
Qed.

Lemma sub_strengthening : forall x U E F S T,
  sub (F ++ x ~ bind_typ U ++ E) S T -> sub (F ++ E) S T.
Proof.
  intros x U E F S T H.
  remember (F ++ x ~ bind_typ U ++ E) as G. generalize dependent F.
  induction H; intros F EQ; subst.
  - apply sub_top; eauto using wf_env_strengthening, wf_typ_strengthening.
  - apply sub_refl_tvar; eauto using wf_env_strengthening, wf_typ_strengthening.
  - apply (sub_trans_tvar U0); auto. analyze_binds H.
  - apply sub_arrow; auto.
  - pick fresh Y and apply sub_all; auto.
    rewrite_env ((Y ~ bind_sub T1 ++ F) ++ E).
    apply H1; auto.
  - apply sub_box; auto.
  - apply sub_readonly; auto.
  - apply sub_readonly_mutable; auto.
  - apply sub_trans with T2; auto.
  - apply sub_inter_left; eauto using wf_env_strengthening, wf_typ_strengthening.
  - apply sub_inter_right; eauto using wf_env_strengthening, wf_typ_strengthening.
  - apply sub_inter; auto.
  - apply sub_record; auto.
  - apply sub_readonly_record; auto.
  - apply sub_denormalize; eauto using wf_env_strengthening, wf_typ_strengthening.
Qed.

(* ---------------------------------------------------------------------- *)
(** ** Normal forms *)

Lemma merge_idem : forall T m m',
  merge_mutability (merge_mutability T m) m' = merge_mutability T m.
Proof.
  intros T m1 m2. induction T; simpl; auto.
  f_equal; auto.
Qed.

Lemma nf_merge : forall T m,
  normal_form_typing (merge_mutability T m) =
  merge_mutability (normal_form_typing T) m.
Proof.
  intros T m1. induction T; simpl; auto.
  - rewrite merge_idem. auto.
  - f_equal; auto.
Qed.

Lemma nf_mut : forall m T,
  normal_form_typing (typ_mut m T) = merge_mutability (normal_form_typing T) m.
Proof. reflexivity. Qed.

Lemma nf_idem : forall T,
  normal_form_typing (normal_form_typing T) = normal_form_typing T.
Proof.
  induction T; try (simpl; f_equal; auto; fail).
  rewrite !nf_mut. rewrite nf_merge. rewrite IHT. auto.
Qed.

Lemma open_merge_var : forall T k (X : atom) m,
  open_tt_rec k (typ_fvar X) (merge_mutability T m) =
  merge_mutability (open_tt_rec k (typ_fvar X) T) m.
Proof.
  intros T k X m1. revert k. induction T; intros k; simpl; auto.
  - destruct (k == n); auto.
  - f_equal; auto.
Qed.

Lemma nf_open_var : forall T k (X : atom),
  normal_form_typing (open_tt_rec k (typ_fvar X) T) =
  open_tt_rec k (typ_fvar X) (normal_form_typing T).
Proof.
  induction T; intros k X; try (simpl; f_equal; auto; fail).
  - simpl. destruct (k == n); auto.
  - change (open_tt_rec k X (typ_mut m T)) with (typ_mut m (open_tt_rec k X T)).
    rewrite !nf_mut. rewrite IHT. rewrite open_merge_var. auto.
Qed.

Lemma nf_open_tt_var : forall T (X : atom),
  normal_form_typing (open_tt T X) = open_tt (normal_form_typing T) X.
Proof. intros. apply nf_open_var. Qed.

Lemma nf_subst_merge : forall A Z P m,
  normal_form_typing (subst_tt Z P (merge_mutability A m)) =
  merge_mutability (normal_form_typing (subst_tt Z P A)) m.
Proof.
  intros A Z P m1. induction A; simpl; auto.
  - rewrite merge_idem. auto.
  - f_equal; auto.
Qed.

Lemma nf_subst_nf : forall T Z P,
  normal_form_typing (subst_tt Z P (normal_form_typing T)) =
  normal_form_typing (subst_tt Z P T).
Proof.
  induction T; intros Z P; try (simpl; f_equal; auto; fail).
  change (subst_tt Z P (typ_mut m T)) with (typ_mut m (subst_tt Z P T)).
  rewrite !nf_mut. rewrite nf_subst_merge. rewrite IHT. auto.
Qed.

Lemma wf_merge : forall E T m,
  wf_typ E T -> wf_typ E (merge_mutability T m).
Proof.
  intros E T m H. destruct m.
  induction H; simpl; eauto.
Qed.

Lemma wf_nf : forall E T,
  wf_typ E T -> wf_typ E (normal_form_typing T).
Proof.
  intros E T H. induction H; simpl; eauto.
  - pick fresh X and apply wf_typ_all; auto.
    rewrite <- nf_open_tt_var.
    rewrite_env (nil ++ X ~ bind_sub (normal_form_typing T1) ++ E).
    apply (wf_typ_narrowing T1). simpl_env. auto.
  - apply wf_merge. auto.
Qed.

Lemma sub_nf_l : forall E T,
  wf_env E -> wf_typ E T -> sub E (normal_form_typing T) T.
Proof.
  intros. apply sub_denormalize; auto using wf_nf.
  rewrite nf_idem. apply sub_reflexivity; auto using wf_nf.
Qed.

Lemma sub_nf_r : forall E T,
  wf_env E -> wf_typ E T -> sub E T (normal_form_typing T).
Proof.
  intros. apply sub_denormalize; auto using wf_nf.
  rewrite nf_idem. apply sub_reflexivity; auto using wf_nf.
Qed.

Lemma sub_nf_both : forall E S T,
  sub E S T -> sub E (normal_form_typing S) (normal_form_typing T).
Proof.
  intros. destruct (sub_regular _ _ _ H) as [? [? ?]].
  apply sub_trans with S. apply sub_nf_l; auto.
  apply sub_trans with T; auto. apply sub_nf_r; auto.
Qed.

(* ---------------------------------------------------------------------- *)
(** ** Subtyping under type substitution *)

Lemma sub_through_subst_tt : forall Q F E Z S T P,
  sub (F ++ Z ~ bind_sub Q ++ E) S T ->
  sub E P Q ->
  sub (map (subst_tb Z P) F ++ E) (subst_tt Z P S) (subst_tt Z P T).
Proof.
  intros Q F E Z S T P SsubT PsubQ.
  destruct (sub_regular _ _ _ PsubQ) as [HE [HP HQ]].
  remember (F ++ Z ~ bind_sub Q ++ E) as G.
  generalize dependent F.
  induction SsubT; intros G EQ; subst; simpl subst_tt.
  - apply sub_top; eauto using wf_env_subst_tb.
    eapply wf_typ_subst_tb; eauto using uniq_from_wf_env, wf_env_subst_tb.
  - assert (wf_env (map (subst_tb Z P) G ++ E)) by eauto using wf_env_subst_tb.
    apply sub_reflexivity; auto.
    change (if X == Z then P else typ_fvar X) with (subst_tt Z P (typ_fvar X)).
    eapply wf_typ_subst_tb; eauto using uniq_from_wf_env.
  - assert (Hwf : wf_env (map (subst_tb Z P) G ++ E))
      by (eapply wf_env_subst_tb; eauto; apply (proj1 (sub_regular _ _ _ SsubT))).
    destruct (X == Z).
    + subst.
      assert (U = Q).
      { assert (bind_sub U = bind_sub Q).
        { eapply binds_mid_eq; eauto.
          apply uniq_from_wf_env. apply (proj1 (sub_regular _ _ _ SsubT)). }
        inversion H0; auto. }
      subst.
      apply sub_trans with Q.
      * apply sub_weaken_head; auto.
      * rewrite (subst_tt_fresh Z P Q).
        apply IHSsubT; auto.
        eapply notin_fv_wf; eauto.
        eapply fresh_mid_tail.
        apply uniq_from_wf_env. apply (proj1 (sub_regular _ _ _ SsubT)).
    + apply (sub_trans_tvar (subst_tt Z P U)); auto.
      analyze_binds H.
      * apply binds_app_2.
        change (bind_sub (subst_tt Z P U)) with (subst_tb Z P (bind_sub U)).
        apply binds_map_2. auto.
      * rewrite <- (subst_tt_fresh Z P U).
        apply binds_app_3. auto.
        apply (notin_fv_wf E).
        eapply wf_typ_from_binds_sub; eauto.
        apply (fresh_mid_tail _ Z (bind_sub Q) E G).
        apply uniq_from_wf_env. apply (proj1 (sub_regular _ _ _ SsubT)).
  - apply sub_arrow; auto.
  - pick fresh X and apply sub_all; auto.
    rewrite subst_tt_open_tt_var; eauto using type_from_wf_typ.
    rewrite subst_tt_open_tt_var; eauto using type_from_wf_typ.
    rewrite_env (map (subst_tb Z P) (X ~ bind_sub T1 ++ G) ++ E).
    apply H0; auto.
  - apply sub_box; auto.
  - apply sub_readonly; auto.
  - apply sub_readonly_mutable; auto.
  - apply sub_trans with (subst_tt Z P T2); auto.
  - assert (wf_env (map (subst_tb Z P) G ++ E)) by eauto using wf_env_subst_tb.
    apply sub_inter_left; auto;
    eapply wf_typ_subst_tb; eauto using uniq_from_wf_env.
  - assert (wf_env (map (subst_tb Z P) G ++ E)) by eauto using wf_env_subst_tb.
    apply sub_inter_right; auto;
    eapply wf_typ_subst_tb; eauto using uniq_from_wf_env.
  - apply sub_inter; auto.
  - apply sub_record; auto.
  - apply sub_readonly_record; auto.
  - assert (wf_env (map (subst_tb Z P) G ++ E)) by (apply (proj1 (sub_regular _ _ _ (IHSsubT G eq_refl)))).
    apply sub_denormalize;
      try (eapply wf_typ_subst_tb; eauto using uniq_from_wf_env).
    rewrite <- (nf_subst_nf T1). rewrite <- (nf_subst_nf T2).
    apply sub_nf_both. auto.
Qed.

(* ====================================================================== *)

(* ---------------------------------------------------------------------- *)
(** ** Typing: regularity *)

Ltac inv_wf :=
  repeat match goal with
  | H : wf_typ _ (typ_arrow _ _) |- _ => inversion H; subst; clear H
  | H : wf_typ _ (typ_box _) |- _ => inversion H; subst; clear H
  | H : wf_typ _ (typ_mut _ _) |- _ => inversion H; subst; clear H
  | H : wf_typ _ (typ_record _ _) |- _ => inversion H; subst; clear H
  | H : wf_typ _ (typ_int _ _) |- _ => inversion H; subst; clear H
  end.

Lemma typing_regular_both :
  (forall E R e T, typing E R e T -> wf_env E /\ wf_sig E R /\ wf_typ E T) /\
  (forall E R r T, typing_record_comp E R r T -> wf_env E /\ wf_sig E R /\ wf_typ E T).
Proof.
  apply typing_rec_mutind.
  - intros E R x T Hwe Hws Hb. repeat split; eauto using wf_typ_from_binds_typ.
  - intros L E R V e1 T1 Hws Ht IH.
    pick fresh x. destruct (IH x) as [Hwe [_ HT]]; auto.
    repeat split; eauto.
    apply wf_typ_arrow. eapply wf_typ_from_wf_env_typ; eauto.
    rewrite_env (nil ++ E). eapply wf_typ_strengthening. simpl_env. eauto.
  - intros T1 E R e1 e2 T2 Hws Ht1 IH1 Ht2 IH2.
    destruct IH1 as [? [? Hw]]. inv_wf. repeat split; auto.
  - intros L E R V e1 T1 Hws Ht IH.
    pick fresh X. destruct (IH X) as [Hwe _]; auto. repeat split; eauto.
    apply wf_typ_all with (L := L `union` dom E).
    eapply wf_typ_from_wf_env_sub; eauto.
    intros Y HY. destruct (IH Y) as [_ [_ Hw]]; auto.
  - intros T1 E R e1 T T2 Hws Ht IH Hs.
    destruct IH as [? [? Hw]]. repeat split; auto.
    eapply wf_typ_open; eauto. apply (sub_regular _ _ _ Hs).
  - intros S E R e T Hws Ht IH Hs.
    destruct IH as [? [? ?]]. repeat split; auto. apply (sub_regular _ _ _ Hs).
  - intros L T1 T2 e1 e2 E R Hws Ht1 IH1 Ht2 IH2.
    pick fresh x. destruct (IH2 x) as [_ [_ HT]]; auto.
    destruct IH1 as [? [? ?]]. repeat split; auto.
    rewrite_env (nil ++ E). eapply wf_typ_strengthening. simpl_env. eauto.
  - intros E R e T Hws Ht IH. destruct IH as [? [? ?]]. repeat split; auto.
  - intros E R e T Hws Ht IH. destruct IH as [? [? Hw]]. inv_wf. repeat split; auto.
  - intros E R e1 e2 T Hws Ht1 IH1 Ht2 IH2. destruct IH2 as [? [? ?]].
    repeat split; auto.
  - intros E R l T Hwe Hws Hb. repeat split; auto.
    apply wf_typ_box. eapply wf_sig_binds; eauto.
  - intros E R e T Ht IH. destruct IH as [? [? ?]]. repeat split; auto.
  - intros E R e T Ht IH. destruct IH as [? [? Hw]]. inv_wf. repeat split; auto.
  - intros E R r T Ht IH. auto.
  - intros E R e a T Ht IH. destruct IH as [? [? Hw]]. inv_wf. repeat split; auto.
  - intros E R e a T Ht IH. destruct IH as [? [? Hw]]. inv_wf. repeat split; auto.
  - intros E R e1 a e2 T Ht1 IH1 Ht2 IH2. auto.
  - intros E R Hwe Hws. repeat split; auto.
  - intros E R a e r T Tr Hn Ht1 IH1 Ht2 IH2.
    destruct IH1 as [? [? ?]]. destruct IH2 as [? [? ?]]. repeat split; auto.
  - intros E R a l r T Tr Hn Ht IH Hb.
    destruct IH as [? [? ?]]. repeat split; auto.
    apply wf_typ_intersect; auto. apply wf_typ_record. eapply wf_sig_binds; eauto.
Qed.

Lemma typing_regular : forall E R e T,
  typing E R e T -> wf_env E /\ wf_sig E R /\ wf_typ E T.
Proof. intros. eapply (proj1 typing_regular_both); eauto. Qed.

Lemma typing_record_regular : forall E R r T,
  typing_record_comp E R r T -> wf_env E /\ wf_sig E R /\ wf_typ E T.
Proof. intros. eapply (proj2 typing_regular_both); eauto. Qed.

(* ---------------------------------------------------------------------- *)
(** ** Typing: weakening *)

Lemma typing_weakening_both : forall E F,
  (forall E0 R e T, typing E0 R e T -> forall G, E0 = G ++ E ->
     wf_env (G ++ F ++ E) -> typing (G ++ F ++ E) R e T) /\
  (forall E0 R r T, typing_record_comp E0 R r T -> forall G, E0 = G ++ E ->
     wf_env (G ++ F ++ E) -> typing_record_comp (G ++ F ++ E) R r T).
Proof.
  intros E F. apply typing_rec_mutind.
  - intros E0 R x T Hwe Hws Hb G Heq Hwf; subst.
    apply typing_var; eauto using wf_sig_weakening, binds_weaken.
  - intros L E0 R V e1 T1 Hws Ht IH G Heq Hwf; subst.
    pick fresh x and apply typing_abs. eauto using wf_sig_weakening.
    rewrite_env ((x ~ bind_typ V ++ G) ++ F ++ E). apply IH; auto.
    simpl_env. apply wf_env_typ; auto.
    destruct (typing_regular _ _ _ _ (Ht x ltac:(auto))) as [Hwe _].
    apply wf_typ_weakening; auto. eapply wf_typ_from_wf_env_typ; eauto.
  - intros T1 E0 R e1 e2 T2 Hws Ht1 IH1 Ht2 IH2 G Heq Hwf; subst.
    eapply typing_app; eauto using wf_sig_weakening.
  - intros L E0 R V e1 T1 Hws Ht IH G Heq Hwf; subst.
    pick fresh X and apply typing_tabs. eauto using wf_sig_weakening.
    rewrite_env ((X ~ bind_sub V ++ G) ++ F ++ E). apply IH; auto.
    simpl_env. apply wf_env_sub; auto.
    destruct (typing_regular _ _ _ _ (Ht X ltac:(auto))) as [Hwe _].
    apply wf_typ_weakening; auto. eapply wf_typ_from_wf_env_sub; eauto.
  - intros T1 E0 R e1 T T2 Hws Ht IH Hs G Heq Hwf; subst.
    eapply typing_tapp; eauto using wf_sig_weakening, sub_weakening.
  - intros S E0 R e T Hws Ht IH Hs G Heq Hwf; subst.
    eapply typing_sub; eauto using wf_sig_weakening, sub_weakening.
  - intros L T1 T2 e1 e2 E0 R Hws Ht1 IH1 Ht2 IH2 G Heq Hwf; subst.
    pick fresh x and apply typing_let; eauto using wf_sig_weakening.
    rewrite_env ((x ~ bind_typ T1 ++ G) ++ F ++ E). apply IH2; auto.
    simpl_env. apply wf_env_typ; auto.
    destruct (typing_regular _ _ _ _ Ht1) as [_ [_ Hw]].
    apply wf_typ_weakening; auto.
  - intros E0 R e T Hws Ht IH G Heq Hwf; subst.
    apply typing_box; eauto using wf_sig_weakening.
  - intros E0 R e T Hws Ht IH G Heq Hwf; subst.
    apply typing_unbox; eauto using wf_sig_weakening.
  - intros E0 R e1 e2 T Hws Ht1 IH1 Ht2 IH2 G Heq Hwf; subst.
    apply typing_set_box; eauto using wf_sig_weakening.
  - intros E0 R l T Hwe Hws Hb G Heq Hwf; subst.
    apply typing_ref; eauto using wf_sig_weakening.
  - intros E0 R e T Ht IH G Heq Hwf; subst. apply typing_seal; auto.
  - intros E0 R e T Ht IH G Heq Hwf; subst. apply typing_unbox_readonly; auto.
  - intros E0 R r T Ht IH G Heq Hwf; subst. apply typing_record; auto.
  - intros E0 R e a T Ht IH G Heq Hwf; subst. apply typing_record_read; auto.
  - intros E0 R e a T Ht IH G Heq Hwf; subst. apply typing_record_read_readonly; auto.
  - intros E0 R e1 a e2 T Ht1 IH1 Ht2 IH2 G Heq Hwf; subst.
    apply typing_record_write; auto.
  - intros E0 R Hwe Hws G Heq Hwf; subst.
    apply typing_record_empty; eauto using wf_sig_weakening.
  - intros E0 R a e r T Tr Hn Ht1 IH1 Ht2 IH2 G Heq Hwf; subst.
    apply typing_record_exp; auto.
  - intros E0 R a l r T Tr Hn Ht IH Hb G Heq Hwf; subst.
    apply typing_record_ref; auto.
Qed.

Lemma typing_weaken_head : forall E F R e T,
  typing E R e T -> wf_env (F ++ E) -> typing (F ++ E) R e T.
Proof.
  intros. rewrite_env (nil ++ F ++ E).
  apply (proj1 (typing_weakening_both E F)) with (E0 := E); simpl_env; auto.
Qed.

(* ---------------------------------------------------------------------- *)
(** ** Typing: term substitution *)

Lemma record_dom_subst_ee : forall x u r,
  record_dom (subst_ee_rec x u r) = record_dom r.
Proof. induction r; simpl; f_equal; auto. Qed.

Lemma record_dom_subst_te : forall X P r,
  record_dom (subst_te_rec X P r) = record_dom r.
Proof. induction r; simpl; f_equal; auto. Qed.

Lemma typing_through_subst_ee_both : forall U E x u,
  expr u ->
  (forall E0 R e T, typing E0 R e T -> forall F, E0 = F ++ x ~ bind_typ U ++ E ->
     typing E R u U -> typing (F ++ E) R (subst_ee x u e) T) /\
  (forall E0 R r T, typing_record_comp E0 R r T -> forall F, E0 = F ++ x ~ bind_typ U ++ E ->
     typing E R u U -> typing_record_comp (F ++ E) R (subst_ee_rec x u r) T).
Proof.
  intros U E x u Hu. apply typing_rec_mutind.
  - intros E0 R y T Hwe Hws Hb F Heq Hu'; subst. simpl.
    destruct (y == x).
    + subst.
      assert (bind_typ T = bind_typ U).
      { eapply binds_mid_eq; eauto. }
      inversion H; subst.
      apply typing_weaken_head; auto. eapply wf_env_strengthening; eauto.
    + apply typing_var; eauto using wf_env_strengthening, wf_sig_strengthening;
      analyze_binds Hb.
  - intros L E0 R V e1 T1 Hws Ht IH F Heq Hu'; subst. simpl.
    pick fresh y and apply typing_abs. eauto using wf_sig_strengthening.
    rewrite subst_ee_open_ee_var; auto.
    rewrite_env ((y ~ bind_typ V ++ F) ++ E). apply IH; auto.
  - intros T1 E0 R e1 e2 T2 Hws Ht1 IH1 Ht2 IH2 F Heq Hu'; subst. simpl.
    eapply typing_app; eauto using wf_sig_strengthening.
  - intros L E0 R V e1 T1 Hws Ht IH F Heq Hu'; subst. simpl.
    pick fresh Y and apply typing_tabs. eauto using wf_sig_strengthening.
    rewrite subst_ee_open_te_var; auto.
    rewrite_env ((Y ~ bind_sub V ++ F) ++ E). apply IH; auto.
  - intros T1 E0 R e1 T T2 Hws Ht IH Hs F Heq Hu'; subst. simpl.
    eapply typing_tapp; eauto using wf_sig_strengthening, sub_strengthening.
  - intros S E0 R e T Hws Ht IH Hs F Heq Hu'; subst.
    eapply typing_sub; eauto using wf_sig_strengthening, sub_strengthening.
  - intros L T1 T2 e1 e2 E0 R Hws Ht1 IH1 Ht2 IH2 F Heq Hu'; subst. simpl.
    pick fresh y and apply typing_let; eauto using wf_sig_strengthening.
    rewrite subst_ee_open_ee_var; auto.
    rewrite_env ((y ~ bind_typ T1 ++ F) ++ E). apply IH2; auto.
  - intros E0 R e T Hws Ht IH F Heq Hu'; subst. simpl.
    apply typing_box; eauto using wf_sig_strengthening.
  - intros E0 R e T Hws Ht IH F Heq Hu'; subst. simpl.
    apply typing_unbox; eauto using wf_sig_strengthening.
  - intros E0 R e1 e2 T Hws Ht1 IH1 Ht2 IH2 F Heq Hu'; subst. simpl.
    apply typing_set_box; eauto using wf_sig_strengthening.
  - intros E0 R l T Hwe Hws Hb F Heq Hu'; subst. simpl.
    apply typing_ref; eauto using wf_sig_strengthening, wf_env_strengthening.
  - intros E0 R e T Ht IH F Heq Hu'; subst. simpl. apply typing_seal; auto.
  - intros E0 R e T Ht IH F Heq Hu'; subst. simpl. apply typing_unbox_readonly; auto.
  - intros E0 R r T Ht IH F Heq Hu'; subst. simpl. apply typing_record; auto.
  - intros E0 R e a T Ht IH F Heq Hu'; subst. simpl. apply typing_record_read; auto.
  - intros E0 R e a T Ht IH F Heq Hu'; subst. simpl.
    apply typing_record_read_readonly; auto.
  - intros E0 R e1 a e2 T Ht1 IH1 Ht2 IH2 F Heq Hu'; subst. simpl.
    apply typing_record_write; auto.
  - intros E0 R Hwe Hws F Heq Hu'; subst. simpl.
    apply typing_record_empty; eauto using wf_sig_strengthening, wf_env_strengthening.
  - intros E0 R a e r T Tr Hn Ht1 IH1 Ht2 IH2 F Heq Hu'; subst. simpl.
    apply typing_record_exp; auto. rewrite record_dom_subst_ee. auto.
  - intros E0 R a l r T Tr Hn Ht IH Hb F Heq Hu'; subst. simpl.
    apply typing_record_ref; auto. rewrite record_dom_subst_ee. auto.
Qed.

Lemma typing_through_subst_ee : forall U E R x T e u,
  typing (x ~ bind_typ U ++ E) R e T ->
  typing E R u U ->
  expr u ->
  typing E R (subst_ee x u e) T.
Proof.
  intros. rewrite_env (nil ++ E).
  eapply (proj1 (typing_through_subst_ee_both U E x u H1)); eauto.
Qed.

(* ---------------------------------------------------------------------- *)
(** ** Typing: type substitution *)

Lemma notin_fv_sig : forall E R l T Z,
  wf_sig E R -> Signatures.binds l (bind_sig T) R -> Z `notin` dom E ->
  Z `notin` fv_tt T.
Proof.
  intros. eapply notin_fv_wf; eauto. eapply wf_sig_binds; eauto.
Qed.

Lemma typing_through_subst_te_both : forall Q E Z P,
  sub E P Q ->
  (forall E0 R e T, typing E0 R e T -> forall F, E0 = F ++ Z ~ bind_sub Q ++ E ->
     wf_sig E R ->
     typing (map (subst_tb Z P) F ++ E) R (subst_te Z P e) (subst_tt Z P T)) /\
  (forall E0 R r T, typing_record_comp E0 R r T -> forall F, E0 = F ++ Z ~ bind_sub Q ++ E ->
     wf_sig E R ->
     typing_record_comp (map (subst_tb Z P) F ++ E) R (subst_te_rec Z P r) (subst_tt Z P T)).
Proof.
  intros Q E Z P PsubQ.
  destruct (sub_regular _ _ _ PsubQ) as [HE [HP HQ]].
  assert (HtP : type P) by eauto using type_from_wf_typ.
  apply typing_rec_mutind.
  - intros E0 R y T Hwe Hws Hb F Heq HR; subst. simpl.
    assert (Hwe' : wf_env (map (subst_tb Z P) F ++ E)) by eauto using wf_env_subst_tb.
    apply typing_var; auto. apply wf_sig_weaken_head; auto.
    analyze_binds Hb.
    + apply binds_app_2.
      change (bind_typ (subst_tt Z P T)) with (subst_tb Z P (bind_typ T)).
      apply binds_map_2. auto.
    + rewrite <- (subst_tt_fresh Z P T).
      apply binds_app_3. auto.
      apply (notin_fv_wf E).
      eapply wf_typ_from_binds_typ; eauto.
      apply (fresh_mid_tail _ Z (bind_sub Q) E F). auto.
  - intros L E0 R V e1 T1 Hws Ht IH F Heq HR; subst. simpl.
    assert (Hwe' : wf_env (map (subst_tb Z P) F ++ E)) by eauto using wf_env_subst_tb.
    pick fresh y and apply typing_abs. apply wf_sig_weaken_head; auto.
    rewrite subst_te_open_ee_var.
    rewrite_env (map (subst_tb Z P) (y ~ bind_typ V ++ F) ++ E). apply IH; auto.
  - intros T1 E0 R e1 e2 T2 Hws Ht1 IH1 Ht2 IH2 F Heq HR; subst. simpl.
    assert (Hwe' : wf_env (map (subst_tb Z P) F ++ E)) by eauto using wf_env_subst_tb.
    eapply typing_app. apply wf_sig_weaken_head; auto.
    apply IH1; auto. apply IH2; auto.
  - intros L E0 R V e1 T1 Hws Ht IH F Heq HR; subst. simpl.
    assert (Hwe' : wf_env (map (subst_tb Z P) F ++ E)) by eauto using wf_env_subst_tb.
    pick fresh Y and apply typing_tabs. apply wf_sig_weaken_head; auto.
    rewrite subst_te_open_te_var; auto.
    rewrite subst_tt_open_tt_var; auto.
    rewrite_env (map (subst_tb Z P) (Y ~ bind_sub V ++ F) ++ E). apply IH; auto.
  - intros T1 E0 R e1 T T2 Hws Ht IH Hs F Heq HR; subst. simpl.
    assert (Hwe' : wf_env (map (subst_tb Z P) F ++ E)) by eauto using wf_env_subst_tb.
    rewrite subst_tt_open_tt; auto.
    eapply typing_tapp. apply wf_sig_weaken_head; auto.
    apply IH; auto. eapply sub_through_subst_tt; eauto.
  - intros S E0 R e T Hws Ht IH Hs F Heq HR; subst.
    assert (Hwe' : wf_env (map (subst_tb Z P) F ++ E)) by eauto using wf_env_subst_tb.
    eapply typing_sub. apply wf_sig_weaken_head; auto.
    apply IH; auto. eapply sub_through_subst_tt; eauto.
  - intros L T1 T2 e1 e2 E0 R Hws Ht1 IH1 Ht2 IH2 F Heq HR; subst. simpl.
    assert (Hwe' : wf_env (map (subst_tb Z P) F ++ E)) by eauto using wf_env_subst_tb.
    pick fresh y and apply typing_let. apply wf_sig_weaken_head; auto.
    apply IH1; auto.
    rewrite subst_te_open_ee_var.
    rewrite_env (map (subst_tb Z P) (y ~ bind_typ T1 ++ F) ++ E). apply IH2; auto.
  - intros E0 R e T Hws Ht IH F Heq HR; subst. simpl.
    assert (Hwe' : wf_env (map (subst_tb Z P) F ++ E)) by eauto using wf_env_subst_tb.
    apply typing_box. apply wf_sig_weaken_head; auto. apply IH; auto.
  - intros E0 R e T Hws Ht IH F Heq HR; subst. simpl.
    assert (Hwe' : wf_env (map (subst_tb Z P) F ++ E)) by eauto using wf_env_subst_tb.
    apply typing_unbox. apply wf_sig_weaken_head; auto. apply IH; auto.
  - intros E0 R e1 e2 T Hws Ht1 IH1 Ht2 IH2 F Heq HR; subst. simpl.
    assert (Hwe' : wf_env (map (subst_tb Z P) F ++ E)) by eauto using wf_env_subst_tb.
    apply typing_set_box. apply wf_sig_weaken_head; auto.
    apply IH1; auto. apply IH2; auto.
  - intros E0 R l T Hwe Hws Hb F Heq HR; subst. simpl.
    assert (Hwe' : wf_env (map (subst_tb Z P) F ++ E)) by eauto using wf_env_subst_tb.
    rewrite <- (subst_tt_fresh Z P T).
    apply typing_ref; auto. apply wf_sig_weaken_head; auto.
    eapply notin_fv_sig; eauto.
    apply (fresh_mid_tail _ Z (bind_sub Q) E F). auto.
  - intros E0 R e T Ht IH F Heq HR; subst. simpl. apply typing_seal; auto.
  - intros E0 R e T Ht IH F Heq HR; subst. simpl.
    apply typing_unbox_readonly; auto.
  - intros E0 R r T Ht IH F Heq HR; subst. simpl. apply typing_record; auto.
  - intros E0 R e a T Ht IH F Heq HR; subst. simpl.
    apply typing_record_read; auto.
  - intros E0 R e a T Ht IH F Heq HR; subst. simpl.
    apply typing_record_read_readonly; auto.
  - intros E0 R e1 a e2 T Ht1 IH1 Ht2 IH2 F Heq HR; subst. simpl.
    apply typing_record_write; auto.
  - intros E0 R Hwe Hws F Heq HR; subst. simpl.
    assert (Hwe' : wf_env (map (subst_tb Z P) F ++ E)) by eauto using wf_env_subst_tb.
    apply typing_record_empty; auto. apply wf_sig_weaken_head; auto.
  - intros E0 R a e r T Tr Hn Ht1 IH1 Ht2 IH2 F Heq HR; subst. simpl.
    apply typing_record_exp; auto. rewrite record_dom_subst_te. auto.

  - intros E0 R a l r T Tr Hn Ht IH Hb F Heq HR; subst. simpl.
    destruct (typing_record_regular _ _ _ _ Ht) as [Hwe _].
    rewrite <- (subst_tt_fresh Z P T).
    apply typing_record_ref; auto. rewrite record_dom_subst_te. auto.

    eapply notin_fv_sig; eauto.
    apply (fresh_mid_tail _ Z (bind_sub Q) E F). auto.
Qed.

Lemma typing_through_subst_te : forall Q E Z R e T P,
  typing (Z ~ bind_sub Q ++ E) R e T ->
  sub E P Q ->
  wf_sig E R ->
  typing E R (subst_te Z P e) (subst_tt Z P T).
Proof.
  intros. rewrite_env (map (subst_tb Z P) nil ++ E).
  eapply (proj1 (typing_through_subst_te_both Q E Z P H0)); eauto.
Qed.

(* ---------------------------------------------------------------------- *)
(** ** Typing: signature weakening *)

Definition sig_ext (R R' : sig) :=
  forall l T, Signatures.binds l T R -> Signatures.binds l T R'.

Lemma typing_sig_weakening_both : forall R',
  wf_sig empty R' ->
  (forall E R e T, typing E R e T -> sig_ext R R' -> typing E R' e T) /\
  (forall E R r T, typing_record_comp E R r T -> sig_ext R R' ->
     typing_record_comp E R' r T).
Proof.
  intros R' HR'.
  assert (HW : forall E R, wf_sig E R -> wf_sig E R').
  { intros. apply wf_sig_from_empty; eauto. }
  apply typing_rec_mutind.
  - intros E R x T Hwe Hws Hb Hext. apply typing_var; eauto.
  - intros L E R V e1 T1 Hws Ht IH Hext.
    pick fresh x and apply typing_abs; eauto.
  - intros T1 E R e1 e2 T2 Hws Ht1 IH1 Ht2 IH2 Hext. eapply typing_app; eauto.
  - intros L E R V e1 T1 Hws Ht IH Hext.
    pick fresh X and apply typing_tabs; eauto.
  - intros T1 E R e1 T T2 Hws Ht IH Hs Hext. eapply typing_tapp; eauto.
  - intros S E R e T Hws Ht IH Hs Hext. eapply typing_sub; eauto.
  - intros L T1 T2 e1 e2 E R Hws Ht1 IH1 Ht2 IH2 Hext.
    pick fresh x and apply typing_let; eauto.
  - intros E R e T Hws Ht IH Hext. apply typing_box; eauto.
  - intros E R e T Hws Ht IH Hext. apply typing_unbox; eauto.
  - intros E R e1 e2 T Hws Ht1 IH1 Ht2 IH2 Hext. apply typing_set_box; eauto.
  - intros E R l T Hwe Hws Hb Hext. apply typing_ref; eauto.
  - intros E R e T Ht IH Hext. apply typing_seal; eauto.
  - intros E R e T Ht IH Hext. apply typing_unbox_readonly; eauto.
  - intros E R r T Ht IH Hext. apply typing_record; eauto.
  - intros E R e a T Ht IH Hext. apply typing_record_read; eauto.
  - intros E R e a T Ht IH Hext. apply typing_record_read_readonly; eauto.
  - intros E R e1 a e2 T Ht1 IH1 Ht2 IH2 Hext. apply typing_record_write; eauto.
  - intros E R Hwe Hws Hext. apply typing_record_empty; eauto.
  - intros E R a e r T Tr Hn Ht1 IH1 Ht2 IH2 Hext. apply typing_record_exp; eauto.
  - intros E R a l r T Tr Hn Ht IH Hb Hext. apply typing_record_ref; eauto.
Qed.

Lemma typing_sig_weakening : forall E R R' e T,
  typing E R e T -> wf_sig empty R' -> sig_ext R R' -> typing E R' e T.
Proof. intros. eapply typing_sig_weakening_both; eauto. Qed.

Lemma typing_record_sig_weakening : forall E R R' r T,
  typing_record_comp E R r T -> wf_sig empty R' -> sig_ext R R' ->
  typing_record_comp E R' r T.
Proof. intros. eapply typing_sig_weakening_both; eauto. Qed.

(* ====================================================================== *)

(* ---------------------------------------------------------------------- *)
(** ** Type components and subtyping inversion in the empty environment *)

Inductive comp : Set :=
  | c_arrow : typ -> typ -> comp
  | c_all : typ -> typ -> comp
  | c_box : typ -> comp
  | c_robox : typ -> comp
  | c_rec : atom -> typ -> comp
  | c_rorec : atom -> typ -> comp.

Definition ro_comp (c : comp) : comp :=
  match c with
  | c_box A => c_robox A
  | c_rec a A => c_rorec a A
  | _ => c
  end.

Definition nf_comp (c : comp) : comp :=
  match c with
  | c_arrow A B => c_arrow (normal_form_typing A) (normal_form_typing B)
  | c_all A B => c_all (normal_form_typing A) (normal_form_typing B)
  | c_box A => c_box (normal_form_typing A)
  | c_robox A => c_robox (normal_form_typing A)
  | c_rec a A => c_rec a (normal_form_typing A)
  | c_rorec a A => c_rorec a (normal_form_typing A)
  end.

Fixpoint comps (T : typ) : list comp :=
  match T with
  | typ_arrow A B => c_arrow A B :: nil
  | typ_all A B => c_all A B :: nil
  | typ_box A => c_box A :: nil
  | typ_record a A => c_rec a A :: nil
  | typ_int A B => comps A ++ comps B
  | typ_mut _ A => List.map ro_comp (comps A)
  | _ => nil
  end.

Lemma ro_comp_idem : forall c, ro_comp (ro_comp c) = ro_comp c.
Proof. destruct c; auto. Qed.

Lemma ro_nf_comm : forall c, ro_comp (nf_comp c) = nf_comp (ro_comp c).
Proof. destruct c; auto. Qed.

Lemma comps_merge : forall T m,
  comps (merge_mutability T m) = List.map ro_comp (comps T).
Proof.
  intros T m. induction T; simpl; auto.
  - rewrite List.map_map. apply List.map_ext. intros. rewrite ro_comp_idem. auto.
  - rewrite List.map_app. f_equal; auto.
Qed.

Lemma comps_nf : forall T,
  comps (normal_form_typing T) = List.map nf_comp (comps T).
Proof.
  induction T; try (simpl; auto; fail).
  - rewrite nf_mut. rewrite comps_merge. rewrite IHT. simpl.
    rewrite !List.map_map. apply List.map_ext. intros. apply ro_nf_comm.
  - change (comps (normal_form_typing (typ_int T1 T2))) with (comps (normal_form_typing T1) ++ comps (normal_form_typing T2)). rewrite IHT1, IHT2. simpl. rewrite List.map_app. auto.
Qed.

Definition wf_comp (E : env) (c : comp) : Prop :=
  match c with
  | c_arrow A B => wf_typ E A /\ wf_typ E B
  | c_all A B => wf_typ E (typ_all A B)
  | c_box A => wf_typ E A
  | c_robox A => wf_typ E A
  | c_rec _ A => wf_typ E A
  | c_rorec _ A => wf_typ E A
  end.

Lemma wf_comps : forall E T c,
  wf_typ E T -> In c (comps T) -> wf_comp E c.
Proof.
  intros E T c H. revert c.
  induction H; intros c Hin; simpl in Hin;
    try (destruct Hin as [Hin | Hin]; [subst; simpl; eauto | contradiction]);
    try contradiction.
  - apply List.in_map_iff in Hin. destruct Hin as [c' [Heq Hin]]. subst.
    specialize (IHwf_typ c' Hin). destruct c'; simpl in *; auto.
  - apply List.in_app_or in Hin. destruct Hin; auto.
Qed.

Definition crel (d c : comp) : Prop :=
  match d, c with
  | c_arrow S1 S2, c_arrow T1 T2 => sub empty T1 S1 /\ sub empty S2 T2
  | c_all S1 S2, c_all T1 T2 => sub empty T1 S1 /\
      exists L, forall X, X `notin` L ->
        sub (X ~ bind_sub T1 ++ empty) (open_tt S2 X) (open_tt T2 X)
  | c_box A, c_box B => sub empty A B /\ sub empty B A
  | c_box A, c_robox B => sub empty A B
  | c_robox A, c_robox B => sub empty A B
  | c_rec a A, c_rec b B => a = b /\ sub empty A B /\ sub empty B A
  | c_rec a A, c_rorec b B => a = b /\ sub empty A B
  | c_rorec a A, c_rorec b B => a = b /\ sub empty A B
  | _, _ => False
  end.

Lemma crel_refl : forall c, wf_comp empty c -> crel c c.
Proof.
  destruct c; simpl; intros H.
  - destruct H. split; apply sub_reflexivity; auto.
  - inversion H; subst. split. apply sub_reflexivity; auto.
    exists L. intros X HX. apply sub_reflexivity; auto. apply wf_env_sub; auto. apply (H4 X HX).
  - split; apply sub_reflexivity; auto.
  - apply sub_reflexivity; auto.
  - repeat split; auto; apply sub_reflexivity; auto.
  - split; auto; apply sub_reflexivity; auto.
Qed.

Lemma crel_trans : forall d m c, crel d m -> crel m c -> crel d c.
Proof.
  destruct d; destruct m; destruct c; simpl; intros H1 H2; try contradiction;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; subst;
    repeat split; eauto using sub_trans.
  destruct H0 as [L1 HL1]. destruct H2 as [L2 HL2].
  exists (L1 `union` L2). intros X HX.
  apply sub_trans with (open_tt t2 X).
  - rewrite_env (nil ++ X ~ bind_sub t3 ++ empty).
    apply sub_narrowing with t1; auto. apply HL2. fsetdec.
  - apply HL1. fsetdec.
Qed.

Lemma crel_ro : forall d c, crel d c -> crel (ro_comp d) (ro_comp c).
Proof.
  destruct d; destruct c; simpl; intros H; try contradiction; intuition.
Qed.

Lemma crel_ro_r : forall d c, crel d c -> crel d (ro_comp c).
Proof.
  destruct d; destruct c; simpl; intros H; try contradiction; intuition.
Qed.

Lemma wf_all_inv : forall E A B,
  wf_typ E (typ_all A B) ->
  wf_typ E A /\ exists L, forall X, X `notin` L ->
    wf_typ (X ~ bind_sub A ++ E) (open_tt B X).
Proof. intros. inversion H; subst. split; eauto. Qed.

Lemma crel_nf : forall d c,
  wf_comp empty d -> wf_comp empty c ->
  crel (nf_comp d) (nf_comp c) -> crel d c.
Proof.
  intros d c Hd Hc H.
  destruct d; destruct c; cbn [crel nf_comp wf_comp] in *; try contradiction.
  - destruct Hd, Hc, H. split; apply sub_denormalize; auto.
  - destruct H as [Hs [L HL]].
    destruct (wf_all_inv _ _ _ Hd) as [HS1 [LS HLS]].
    destruct (wf_all_inv _ _ _ Hc) as [HT1 [LT HLT]].
    split. apply sub_denormalize; auto.
    exists (L `union` LS `union` LT). intros X HX.
    assert (sub (X ~ bind_sub (normal_form_typing t1) ++ empty)
                  (open_tt t0 X) (open_tt t2 X)).
    { apply sub_denormalize.
      - rewrite_env (nil ++ X ~ bind_sub (normal_form_typing t1) ++ empty).
        apply wf_typ_narrowing with t. apply HLS. fsetdec.
      - rewrite_env (nil ++ X ~ bind_sub (normal_form_typing t1) ++ empty).
        apply wf_typ_narrowing with t1. apply HLT. fsetdec.
      - rewrite !nf_open_tt_var. apply HL. fsetdec. }
    rewrite_env (nil ++ X ~ bind_sub t1 ++ empty).
    apply sub_narrowing with (normal_form_typing t1); auto.
    apply sub_nf_r; auto.
  - destruct H; split; apply sub_denormalize; auto.
  - apply sub_denormalize; auto.
  - apply sub_denormalize; auto.
  - destruct H as [? [? ?]]; subst; repeat split; auto; apply sub_denormalize; auto.
  - destruct H as [? ?]; subst; repeat split; auto; apply sub_denormalize; auto.
  - destruct H as [? ?]; subst; repeat split; auto; apply sub_denormalize; auto.
Qed.

Lemma sub_comps : forall S T,
  sub empty S T ->
  forall c, In c (comps T) -> exists d, In d (comps S) /\ crel d c.
Proof.
  intros S T H. remember empty as E.
  induction H; intros c Hin; subst; simpl in Hin.
  - contradiction.
  - contradiction.
  - inversion H.
  - destruct Hin as [Hin | Hin]; [subst | contradiction].
    exists (c_arrow S1 S2). simpl; auto.
  - destruct Hin as [Hin | Hin]; [subst | contradiction].
    exists (c_all S1 S2). simpl. split; auto. split; auto. exists L. auto.
  - destruct Hin as [Hin | Hin]; [subst | contradiction].
    exists (c_box T1). simpl; auto.
  - apply List.in_map_iff in Hin. destruct Hin as [c' [Heq Hin]]. subst.
    destruct (IHsub eq_refl c' Hin) as [d [Hd Hc]].
    exists (ro_comp d). split. simpl. apply List.in_map; auto.
    apply crel_ro; auto.
  - apply List.in_map_iff in Hin. destruct Hin as [c' [Heq Hin]]. subst.
    destruct (IHsub eq_refl c' Hin) as [d [Hd Hc]].
    exists d. split; auto. apply crel_ro_r; auto.
  - destruct (IHsub2 eq_refl c Hin) as [m [Hm Hc]].
    destruct (IHsub1 eq_refl m Hm) as [d [Hd Hd']].
    exists d. split; auto. eapply crel_trans; eauto.
  - exists c. split. simpl. apply List.in_or_app; left; auto.
    apply crel_refl. apply (wf_comps empty T1); auto.
  - exists c. split. simpl. apply List.in_or_app; right; auto.
    apply crel_refl. apply (wf_comps empty T2); auto.
  - apply List.in_app_or in Hin. destruct Hin; auto.
  - destruct Hin as [Hin | Hin]; [subst | contradiction].
    exists (c_rec a T1). simpl; auto.
  - destruct Hin as [Hin | Hin]; [subst | contradiction].
    exists (c_rorec a T1). simpl; auto.
  - assert (Hin' : In (nf_comp c) (comps (normal_form_typing T2))).
    { rewrite comps_nf. apply List.in_map; auto. }
    destruct (IHsub eq_refl _ Hin') as [d' [Hd' Hc']].
    rewrite comps_nf in Hd'. apply List.in_map_iff in Hd'.
    destruct Hd' as [d [Heq Hd]]. subst.
    exists d. split; auto.
    apply crel_nf; auto. apply (wf_comps empty T1); auto. apply (wf_comps empty T2); auto.
Qed.

Lemma sub_arrow_inv : forall S1 S2 T1 T2,
  sub empty (typ_arrow S1 S2) (typ_arrow T1 T2) ->
  sub empty T1 S1 /\ sub empty S2 T2.
Proof.
  intros. destruct (sub_comps _ _ H (c_arrow T1 T2)) as [d [Hd Hc]].
  simpl; auto. simpl in Hd. destruct Hd as [Hd | Hd]; [subst | contradiction].
  auto.
Qed.

Lemma sub_all_inv : forall S1 S2 T1 T2,
  sub empty (typ_all S1 S2) (typ_all T1 T2) ->
  sub empty T1 S1 /\ exists L, forall X, X `notin` L ->
        sub (X ~ bind_sub T1 ++ empty) (open_tt S2 X) (open_tt T2 X).
Proof.
  intros. destruct (sub_comps _ _ H (c_all T1 T2)) as [d [Hd Hc]].
  simpl; auto. simpl in Hd. destruct Hd as [Hd | Hd]; [subst | contradiction].
  auto.
Qed.

Lemma sub_box_inv : forall A B,
  sub empty (typ_box A) (typ_box B) -> sub empty A B /\ sub empty B A.
Proof.
  intros. destruct (sub_comps _ _ H (c_box B)) as [d [Hd Hc]].
  simpl; auto. simpl in Hd. destruct Hd as [Hd | Hd]; [subst | contradiction].
  auto.
Qed.

Lemma sub_box_robox_inv : forall A B,
  sub empty (typ_box A) (typ_mut mut_readonly (typ_box B)) -> sub empty A B.
Proof.
  intros. destruct (sub_comps _ _ H (c_robox B)) as [d [Hd Hc]].
  simpl; auto. simpl in Hd. destruct Hd as [Hd | Hd]; [subst | contradiction].
  auto.
Qed.

Lemma sub_robox_robox_inv : forall A B,
  sub empty (typ_mut mut_readonly (typ_box A)) (typ_mut mut_readonly (typ_box B)) ->
  sub empty A B.
Proof.
  intros. destruct (sub_comps _ _ H (c_robox B)) as [d [Hd Hc]].
  simpl; auto. simpl in Hd. destruct Hd as [Hd | Hd]; [subst | contradiction].
  auto.
Qed.

Lemma sub_ro_box_false : forall S B,
  sub empty (typ_mut mut_readonly S) (typ_box B) -> False.
Proof.
  intros. destruct (sub_comps _ _ H (c_box B)) as [d [Hd Hc]].
  simpl; auto. simpl in Hd. apply List.in_map_iff in Hd.
  destruct Hd as [d' [Heq _]]. subst. destruct d'; simpl in Hc; auto.
Qed.

Lemma sub_ro_rec_false : forall S a B,
  sub empty (typ_mut mut_readonly S) (typ_record a B) -> False.
Proof.
  intros. destruct (sub_comps _ _ H (c_rec a B)) as [d [Hd Hc]].
  simpl; auto. simpl in Hd. apply List.in_map_iff in Hd.
  destruct Hd as [d' [Heq _]]. subst. destruct d'; simpl in Hc; auto.
Qed.

(* ---------------------------------------------------------------------- *)
(** ** Typing inversion *)

Lemma typing_abs_inv : forall E R V b T,
  typing E R (exp_abs V b) T ->
  exists T0 L,
    (forall x, x `notin` L -> typing (x ~ bind_typ V ++ E) R (open_ee b x) T0) /\
    sub E (typ_arrow V T0) T.
Proof.
  intros. remember (exp_abs V b) as e. induction H; inversion Heqe; subst.
  - exists T1, L. split; auto.
    assert (Ht : typing E R (exp_abs V b) (typ_arrow V T1)) by (eapply typing_abs; eauto).
    destruct (typing_regular _ _ _ _ Ht) as [? [? ?]].
    apply sub_reflexivity; auto.
  - destruct IHtyping as [T0 [L [? ?]]]; auto. exists T0, L. split; auto.
    eapply sub_trans; eauto.
Qed.

Lemma typing_tabs_inv : forall E R V b T,
  typing E R (exp_tabs V b) T ->
  exists T0 L,
    (forall X, X `notin` L ->
       typing (X ~ bind_sub V ++ E) R (open_te b X) (open_tt T0 X)) /\
    sub E (typ_all V T0) T.
Proof.
  intros. remember (exp_tabs V b) as e. induction H; inversion Heqe; subst.
  - exists T1, L. split; auto.
    assert (Ht : typing E R (exp_tabs V b) (typ_all V T1)) by (eapply typing_tabs; eauto).
    destruct (typing_regular _ _ _ _ Ht) as [? [? ?]].
    apply sub_reflexivity; auto.
  - destruct IHtyping as [T0 [L [? ?]]]; auto. exists T0, L. split; auto.
    eapply sub_trans; eauto.
Qed.

Lemma typing_ref_inv : forall E R l T,
  typing E R (exp_ref l) T ->
  exists U, Signatures.binds l (bind_sig U) R /\ sub E (typ_box U) T.
Proof.
  intros. remember (exp_ref l) as e. induction H; inversion Heqe; subst.
  - destruct IHtyping as [U [? ?]]; auto. exists U. split; auto.
    eapply sub_trans; eauto.
  - exists T. split; auto. apply sub_reflexivity; auto.
    apply wf_typ_box. eapply wf_sig_binds; eauto.
Qed.

Lemma typing_seal_inv : forall E R e T,
  typing E R (exp_seal e) T ->
  exists S, typing E R e S /\ sub E (typ_mut mut_readonly S) T.
Proof.
  intros. remember (exp_seal e) as e0. induction H; inversion Heqe0; subst.
  - destruct IHtyping as [S0 [? ?]]; auto. exists S0. split; auto.
    eapply sub_trans; eauto.
  - exists T. split; auto.
    destruct (typing_regular _ _ _ _ H) as [? [? ?]].
    apply sub_reflexivity; auto.
Qed.

Lemma typing_record_inv : forall E R r T,
  typing E R (exp_record r) T ->
  exists S, typing_record_comp E R r S /\ sub E S T.
Proof.
  intros. remember (exp_record r) as e0. induction H; inversion Heqe0; subst.
  - destruct IHtyping as [S0 [? ?]]; auto. exists S0. split; auto.
    eapply sub_trans; eauto.
  - exists T. split; auto.
    destruct (typing_record_regular _ _ _ _ H) as [? [? ?]].
    apply sub_reflexivity; auto.
Qed.

Lemma typing_set_box_inv : forall E R e1 e2 T,
  typing E R (exp_set_box e1 e2) T ->
  exists T1, typing E R e1 (typ_box T1).
Proof.
  intros. remember (exp_set_box e1 e2) as e0. induction H; inversion Heqe0; subst; eauto.
Qed.

Lemma typing_record_write_inv : forall E R e1 a e2 T,
  typing E R (exp_record_write e1 a e2) T ->
  exists T1, typing E R e1 (typ_record a T1).
Proof.
  intros. remember (exp_record_write e1 a e2) as e0.
  induction H; inversion Heqe0; subst; eauto.
Qed.

Lemma sealed_not_box : forall R e B,
  typing empty R (exp_seal e) (typ_box B) -> False.
Proof.
  intros. apply typing_seal_inv in H. destruct H as [S [_ Hs]].
  eapply sub_ro_box_false; eauto.
Qed.

Lemma sealed_not_record : forall R e a B,
  typing empty R (exp_seal e) (typ_record a B) -> False.
Proof.
  intros. apply typing_seal_inv in H. destruct H as [S [_ Hs]].
  eapply sub_ro_rec_false; eauto.
Qed.

(* ---------------------------------------------------------------------- *)
(** ** Records *)

Lemma lookup_dom : forall a r l,
  record_lookup_ref a r = Some l -> a `in` record_dom r.
Proof.
  induction r; simpl; intros; try discriminate.
  destruct (a == a0); subst; auto.
  apply IHr in H. fsetdec.
Qed.

Lemma rc_comps : forall E R r S,
  typing_record_comp E R r S -> value_record_comp r ->
  forall d, In d (comps S) ->
  exists a A l, d = c_rec a A /\ record_lookup_ref a r = Some l /\
    Signatures.binds l (bind_sig A) R.
Proof.
  intros E R r S H. induction H; intros Hv d Hin; simpl in Hin.
  - contradiction.
  - inversion Hv.
  - assert (Hr : value_record_comp r) by (inversion Hv; auto).
    destruct Hin as [Hin | Hin].
    + subst. exists a, T, l. split; auto. simpl. destruct (a == a); try congruence.
      auto.
    + destruct (IHtyping_record_comp Hr d Hin) as [a' [A [l' [Heq [Hlk Hb']]]]].
      exists a', A, l'. split; auto. split; auto. simpl.
      destruct (a' == a); auto. subst.
      apply lookup_dom in Hlk. contradiction.
Qed.

(* ====================================================================== *)

(* ---------------------------------------------------------------------- *)
(** ** Values, stores *)

Lemma value_rc_rc : forall r, value_record_comp r -> record_comp r.
Proof. induction 1; auto. Qed.

Lemma value_expr : forall v, value v -> expr v.
Proof.
  intros v H. inversion H; subst; auto using value_rc_rc.
Qed.

#[export] Hint Resolve value_expr value_rc_rc : core.

Lemma mapsto_in_keys : forall (s : store) l v,
  LabelMapImpl.MapsTo l v s -> In l (List.map fst (LabelMapImpl.elements s)).
Proof.
  intros. apply LabelMapFacts.elements_mapsto_iff in H.
  apply InA_alt in H. destruct H as [[l' v'] [Heq Hin]].
  destruct Heq as [Heq1 Heq2]. simpl in *. subst.
  apply (List.in_map fst) in Hin. auto.
Qed.

Lemma fresh_not_mapsto : forall (s : store) v,
  ~ LabelMapImpl.MapsTo (fresh_label_for_store s) v s.
Proof.
  intros s v H. apply mapsto_in_keys in H.
  unfold fresh_label_for_store in H. eapply Label.fresh_not_in; eauto.
Qed.

Lemma typing_store_wf : forall R s,
  typing_store empty R s -> well_formed_store s.
Proof.
  intros R s H l v Hm. destruct (H l) as [_ H2].
  destruct (H2 v Hm) as [T [? _]]. auto.
Qed.

Lemma typing_store_lookup : forall R s l v T,
  typing_store empty R s ->
  LabelMapImpl.MapsTo l v s ->
  Signatures.binds l (bind_sig T) R ->
  typing empty R v T /\ value v.
Proof.
  intros R s l v T Hst Hm Hb. destruct (Hst l) as [H1 _].
  destruct (H1 T Hb) as [v' [Hm' [Ht Hv]]].
  assert (v = v') by (eapply LabelMapFacts.MapsTo_fun; eauto). subst. auto.
Qed.

Lemma sig_ext_refl : forall R, sig_ext R R.
Proof. unfold sig_ext; auto. Qed.

Lemma sig_ext_trans : forall R1 R2 R3,
  sig_ext R1 R2 -> sig_ext R2 R3 -> sig_ext R1 R3.
Proof. unfold sig_ext; auto. Qed.

#[export] Hint Resolve sig_ext_refl : core.

Lemma typing_wf_sig : forall R e T, typing empty R e T -> wf_sig empty R.
Proof. intros. apply (typing_regular _ _ _ _ H). Qed.

Lemma typing_store_add_fresh : forall R s v T l,
  typing_store empty R s ->
  value v ->
  typing empty R v T ->
  l = fresh_label_for_store s ->
  sig_ext R (l ~ bind_sig T ++ R) /\
  wf_sig empty (l ~ bind_sig T ++ R) /\
  typing_store empty (l ~ bind_sig T ++ R) (LabelMapImpl.add l v s).
Proof.
  intros R s v T l Hst Hv Ht Hl.
  assert (Hnot : ~ LabelSetImpl.In l (Signatures.dom R)).
  { intros Hin. apply Signatures.binds_In_inv in Hin. destruct Hin as [b Hb].
    destruct b as [T'].
    destruct (Hst l) as [H1 _]. destruct (H1 T' Hb) as [v' [Hm _]].
    subst. eapply fresh_not_mapsto; eauto. }
  assert (Hext : sig_ext R (l ~ bind_sig T ++ R)).
  { unfold sig_ext. intros. right. auto. }
  assert (Hwf : wf_sig empty (l ~ bind_sig T ++ R)).
  { apply wf_sig_typ; auto. eapply typing_wf_sig; eauto.
    apply (typing_regular _ _ _ _ Ht). }
  split; auto. split; auto.
  intros l0. split.
  - intros T0 Hb. destruct Hb as [Hb | Hb].
    + inversion Hb; subst. exists v. split. apply LabelMapImpl.add_1; auto.
      split; auto. eapply typing_sig_weakening; eauto.
    + destruct (Hst l0) as [H1 _]. destruct (H1 T0 Hb) as [v0 [Hm [Ht0 Hv0]]].
      exists v0. split.
      * apply LabelMapImpl.add_2; auto. intros Heq; subst.
        apply Hnot. eapply Signatures.binds_In; eauto.
      * split; auto. eapply typing_sig_weakening; eauto.
  - intros v0 Hm. apply LabelMapFacts.add_mapsto_iff in Hm.
    destruct Hm as [[Heq Heqv] | [Hneq Hm]].
    + subst. exists T. split; auto. split. eapply typing_sig_weakening; eauto.
      left. auto.
    + destruct (Hst l0) as [_ H2]. destruct (H2 v0 Hm) as [T0 [Hv0 [Ht0 Hb]]].
      exists T0. split; auto. split. eapply typing_sig_weakening; eauto.
      right. auto.
Qed.

Lemma typing_store_update : forall R s l v T,
  typing_store empty R s ->
  wf_sig empty R ->
  Signatures.binds l (bind_sig T) R ->
  typing empty R v T ->
  value v ->
  typing_store empty R (LabelMapImpl.add l v s).
Proof.
  intros R s l v T Hst Hwf Hb Ht Hv l0. split.
  - intros T0 Hb0. destruct (l == l0).
    + subst. assert (T0 = T) by (eapply wf_sig_binds_unique; eauto). subst.
      exists v. split. apply LabelMapImpl.add_1; auto. auto.
    + destruct (Hst l0) as [H1 _]. destruct (H1 T0 Hb0) as [v0 [Hm [Ht0 Hv0]]].
      exists v0. split; auto. apply LabelMapImpl.add_2; auto.
  - intros v0 Hm. apply LabelMapFacts.add_mapsto_iff in Hm.
    destruct Hm as [[Heq Heqv] | [Hneq Hm]].
    + subst. exists T. auto.
    + destruct (Hst l0) as [_ H2]. auto.
Qed.

(* ---------------------------------------------------------------------- *)
(** ** Preservation *)

Lemma sub_ro_self : forall T,
  wf_typ empty T -> sub empty T (typ_mut mut_readonly T).
Proof.
  intros. apply sub_readonly_mutable. apply sub_reflexivity; auto.
Qed.

Lemma record_lookup_inv : forall R r S a T l,
  typing_record_comp empty R r S -> value_record_comp r ->
  record_lookup_ref a r = Some l ->
  forall d, In d (comps S) -> crel d (c_rec a T) ->
  exists A, Signatures.binds l (bind_sig A) R /\ sub empty A T /\ sub empty T A.
Proof.
  intros R r S a T l Htr Hv Hlk d Hin Hc.
  destruct (rc_comps _ _ _ _ Htr Hv d Hin) as [a' [A [l' [Heq [Hlk' Hb]]]]].
  subst. simpl in Hc. destruct Hc as [? [? ?]]. subst.
  rewrite Hlk in Hlk'. inversion Hlk'; subst. eauto.
Qed.

Lemma record_lookup_inv_ro : forall R r S a T l,
  typing_record_comp empty R r S -> value_record_comp r ->
  record_lookup_ref a r = Some l ->
  forall d, In d (comps S) -> crel d (c_rorec a T) ->
  exists A, Signatures.binds l (bind_sig A) R /\ sub empty A T.
Proof.
  intros R r S a T l Htr Hv Hlk d Hin Hc.
  destruct (rc_comps _ _ _ _ Htr Hv d Hin) as [a' [A [l' [Heq [Hlk' Hb]]]]].
  subst. simpl in Hc. destruct Hc as [? ?]. subst.
  rewrite Hlk in Hlk'. inversion Hlk'; subst. eauto.
Qed.

Ltac split4 := split; [ | split; [ | split ] ].

Ltac ih IH Hst :=
  match goal with
  | Hr : red _ _ _ _ |- _ =>
      destruct (IH eq_refl _ _ _ Hr Hst) as [?R' [?Hext [?Hwf [?Ht' ?Hst']]]]
  | Hr : red_record_comp _ _ _ _ |- _ =>
      destruct (IH eq_refl _ _ _ Hr Hst) as [?R' [?Hext [?Hwf [?Ht' ?Hst']]]]
  end.

Ltac wk :=
  match goal with
  | |- typing empty ?R' ?e ?T =>
      eapply typing_sig_weakening; [eassumption | eassumption | eassumption]
  end.

Lemma red_record_dom : forall r s r' s',
  red_record_comp r s r' s' -> record_dom r' = record_dom r.
Proof. induction 1; simpl; auto. rewrite IHred_record_comp. auto. Qed.

Lemma preservation_both :
  (forall E R e T, typing E R e T -> E = empty ->
     forall s e' s', red e s e' s' -> typing_store empty R s ->
     exists R', sig_ext R R' /\ wf_sig empty R' /\
       typing empty R' e' T /\ typing_store empty R' s') /\
  (forall E R r T, typing_record_comp E R r T -> E = empty ->
     forall s r' s', red_record_comp r s r' s' -> typing_store empty R s ->
     exists R', sig_ext R R' /\ wf_sig empty R' /\
       typing_record_comp empty R' r' T /\ typing_store empty R' s').
Proof.
  apply typing_rec_mutind.
  - (* var *)
    intros E R x T Hwe Hws Hb HE s e' s' Hred Hst. inversion Hred.
  - (* abs *)
    intros L E R V e1 T1 Hws Ht IH HE s e' s' Hred Hst. inversion Hred.
  - (* app *)
    intros T1 E R e1 e2 T2 Hws Ht1 IH1 Ht2 IH2 HE s e' s' Hred Hst; subst.
    inversion Hred; subst.
    + ih IH1 Hst.
      exists R'. split4; auto.
      eapply typing_app; eauto. eapply typing_sig_weakening; eauto.
    + ih IH2 Hst.
      exists R'. split4; auto.
      eapply typing_app; eauto. eapply typing_sig_weakening; eauto.
    + exists R. split4; auto.
      destruct (typing_abs_inv _ _ _ _ _ Ht1) as [T0 [L [Hb Hs]]].
      destruct (sub_arrow_inv _ _ _ _ Hs) as [Hs1 Hs2].
      apply typing_sub with T0; auto.
      pick fresh x.
      rewrite (subst_ee_intro x); auto.
      apply typing_through_subst_ee with T; auto.
      apply typing_sub with T1; auto.
  - (* tabs *)
    intros L E R V e1 T1 Hws Ht IH HE s e' s' Hred Hst. inversion Hred.
  - (* tapp *)
    intros T1 E R e1 T T2 Hws Ht IH Hs HE s e' s' Hred Hst; subst.
    inversion Hred; subst.
    + ih IH Hst.
      exists R'. split4; auto.
      eapply typing_tapp; eauto.
    + exists R. split4; auto.
      match goal with
      | H : typing _ _ (exp_tabs ?V ?b) _ |- typing _ _ (open_te ?b ?P) _ =>
        rename H into Htabs; rename V into V0; rename b into b0; rename P into P0
      end.
      destruct (typing_tabs_inv _ _ _ _ _ Htabs) as [U0 [L0 [Hb Hs']]].
      destruct (sub_all_inv _ _ _ _ Hs') as [Hs1 [L' Hs2]].
      pick fresh X.
      apply typing_sub with (open_tt U0 P0); auto.
      * rewrite (subst_te_intro X); auto.
        rewrite (subst_tt_intro X U0); auto.
        apply typing_through_subst_te with V0; auto.
        eapply sub_trans; eauto.
      * rewrite (subst_tt_intro X U0); auto.
        rewrite (subst_tt_intro X T2); auto.
        rewrite_env (map (subst_tb X P0) nil ++ empty).
        apply sub_through_subst_tt with T1; auto.
        apply Hs2. fsetdec.
  - (* sub *)
    intros S E R e T Hws Ht IH Hs HE s e' s' Hred Hst; subst.
    destruct (IH eq_refl _ _ _ Hred Hst) as [R' [Hext [Hwf [Ht' Hst']]]].
    exists R'. split4; auto.
    eapply typing_sub; eauto.
  - (* let *)
    intros L T1 T2 e1 e2 E R Hws Ht1 IH1 Ht2 IH2 HE s e' s' Hred Hst; subst.
    inversion Hred; subst.
    + ih IH1 Hst.
      exists R'. split4; auto.
      pick fresh x and apply typing_let; eauto.
      eapply typing_sig_weakening; eauto.
    + exists R. split4; auto.
      pick fresh x.
      rewrite (subst_ee_intro x); auto.
      apply typing_through_subst_ee with T1; auto.
  - (* box *)
    intros E R e T Hws Ht IH HE s e' s' Hred Hst; subst.
    inversion Hred; subst.
    + ih IH Hst.
      exists R'. split4; auto. apply typing_box; auto.
    + destruct (typing_store_add_fresh R s e T (fresh_label_for_store s))
        as [Hext [Hwf Hst']]; auto.
      eexists. split; eauto. split; eauto. split; [apply typing_ref; auto; left; auto | eauto].
  - (* unbox *)
    intros E R e T Hws Ht IH HE s e' s' Hred Hst; subst.
    inversion Hred; subst.
    + ih IH Hst.
      exists R'. split4; auto. apply typing_unbox; auto.
    + exists R. split4; auto.
      destruct (typing_ref_inv _ _ _ _ Ht) as [U [Hb Hs]].
      destruct (sub_box_inv _ _ Hs) as [Hs1 Hs2].
      destruct (typing_store_lookup _ _ _ _ _ Hst ltac:(eassumption) Hb).
      apply typing_sub with U; auto.
    + exfalso. eapply sealed_not_box; eauto.
  - (* set_box *)
    intros E R e1 e2 T Hws Ht1 IH1 Ht2 IH2 HE s e' s' Hred Hst; subst.
    inversion Hred; subst.
    + ih IH1 Hst.
      exists R'. split4; auto. apply typing_set_box; auto.
      eapply typing_sig_weakening; eauto.
    + ih IH2 Hst.
      exists R'. split4; auto. apply typing_set_box; auto.
      eapply typing_sig_weakening; eauto.
    + destruct (typing_ref_inv _ _ _ _ Ht1) as [U [Hb Hs]].
      destruct (sub_box_inv _ _ Hs) as [Hs1 Hs2].
      destruct (typing_store_lookup _ _ _ _ _ Hst ltac:(eassumption) Hb).
      exists R. split4; auto.
      * apply typing_sub with U; auto.
      * eapply typing_store_update; eauto.
        apply typing_sub with T; auto.
  - (* ref *)
    intros E R l T Hwe Hws Hb HE s e' s' Hred Hst. inversion Hred.
  - (* seal *)
    intros E R e T Ht IH HE s e' s' Hred Hst; subst.
    assert (Hwf : wf_sig empty R) by (eapply typing_wf_sig; eauto).
    assert (HwT : wf_typ empty T) by (apply (typing_regular _ _ _ _ Ht)).
    inversion Hred; subst;
      try (exists R; split4; auto;
           apply typing_sub with T; auto; apply sub_ro_self; auto; fail).
    ih IH Hst.
    exists R'. split4; auto. apply typing_seal; auto.
  - (* unbox_readonly *)
    intros E R e T Ht IH HE s e' s' Hred Hst; subst.
    assert (Hwf : wf_sig empty R) by (eapply typing_wf_sig; eauto).
    inversion Hred; subst.
    + ih IH Hst.
      exists R'. split4; auto. apply typing_unbox_readonly; auto.
    + exists R. split4; auto.
      destruct (typing_ref_inv _ _ _ _ Ht) as [U [Hb Hs]].
      apply sub_box_robox_inv in Hs.
      destruct (typing_store_lookup _ _ _ _ _ Hst ltac:(eassumption) Hb).
      apply typing_sub with U; auto. apply sub_readonly_mutable; auto.
    + exists R. split4; auto.
      destruct (typing_seal_inv _ _ _ _ Ht) as [S [Ht' Hs]].
      destruct (typing_ref_inv _ _ _ _ Ht') as [U [Hb Hs']].
      assert (sub empty (typ_mut mut_readonly (typ_box U))
                        (typ_mut mut_readonly (typ_box T))).
      { eapply sub_trans; [|eauto]. apply sub_readonly; auto. }
      apply sub_robox_robox_inv in H.
      destruct (typing_store_lookup _ _ _ _ _ Hst ltac:(eassumption) Hb).
      apply typing_sub with (typ_mut mut_readonly U); auto.
      apply typing_seal; auto. apply sub_readonly; auto.
  - (* record *)
    intros E R r T Ht IH HE s e' s' Hred Hst; subst.
    inversion Hred; subst.
    ih IH Hst.
    exists R'. split4; auto. apply typing_record; auto.
  - (* record_read *)
    intros E R e a T Ht IH HE s e' s' Hred Hst; subst.
    assert (Hwf : wf_sig empty R) by (eapply typing_wf_sig; eauto).
    inversion Hred; subst.
    + ih IH Hst.
      exists R'. split4; auto. apply typing_record_read; auto.
    + exists R. split4; auto.
      destruct (typing_record_inv _ _ _ _ Ht) as [S [Htr Hs]].
      destruct (sub_comps _ _ Hs (c_rec a T)) as [d [Hd Hc]]. simpl; auto.
      destruct (record_lookup_inv _ _ _ _ _ _ Htr ltac:(eassumption) ltac:(eassumption) d Hd Hc) as [A [Hb [Hs1 Hs2]]].
      destruct (typing_store_lookup _ _ _ _ _ Hst ltac:(eassumption) Hb).
      apply typing_sub with A; auto.
    + exfalso. eapply sealed_not_record; eauto.
  - (* record_read_readonly *)
    intros E R e a T Ht IH HE s e' s' Hred Hst; subst.
    assert (Hwf : wf_sig empty R) by (eapply typing_wf_sig; eauto).
    inversion Hred; subst.
    + ih IH Hst.
      exists R'. split4; auto. apply typing_record_read_readonly; auto.
    + exists R. split4; auto.
      destruct (typing_record_inv _ _ _ _ Ht) as [S [Htr Hs]].
      destruct (sub_comps _ _ Hs (c_rorec a T)) as [d [Hd Hc]]. simpl; auto.
      destruct (record_lookup_inv_ro _ _ _ _ _ _ Htr ltac:(eassumption) ltac:(eassumption) d Hd Hc) as [A [Hb Hs1]].
      destruct (typing_store_lookup _ _ _ _ _ Hst ltac:(eassumption) Hb).
      apply typing_sub with A; auto. apply sub_readonly_mutable; auto.
    + exists R. split4; auto.
      destruct (typing_seal_inv _ _ _ _ Ht) as [S0 [Ht' Hs0]].
      destruct (typing_record_inv _ _ _ _ Ht') as [S [Htr Hs]].
      assert (Hs' : sub empty (typ_mut mut_readonly S)
                              (typ_mut mut_readonly (typ_record a T))).
      { eapply sub_trans; [|eauto]. apply sub_readonly; auto. }
      destruct (sub_comps _ _ Hs' (c_rorec a T)) as [d [Hd Hc]]. simpl; auto.
      simpl in Hd. apply List.in_map_iff in Hd. destruct Hd as [d' [Heq Hd']].
      subst.
      destruct (rc_comps _ _ _ _ Htr ltac:(eassumption) d' Hd') as [a' [A [l' [Heq [Hlk' Hb]]]]].
      subst. simpl in Hc. destruct Hc as [? ?]. subst.
      assert (l' = l) by congruence. subst.
      destruct (typing_store_lookup _ _ _ _ _ Hst ltac:(eassumption) Hb).
      apply typing_sub with (typ_mut mut_readonly A); auto.
      apply typing_seal; auto. apply sub_readonly; auto.
  - (* record_write *)
    intros E R e1 a e2 T Ht1 IH1 Ht2 IH2 HE s e' s' Hred Hst; subst.
    assert (Hwf : wf_sig empty R) by (eapply typing_wf_sig; eauto).
    inversion Hred; subst.
    + ih IH1 Hst.
      exists R'. split4; auto. apply typing_record_write; auto.
      eapply typing_sig_weakening; eauto.
    + ih IH2 Hst.
      exists R'. split4; auto. apply typing_record_write; auto.
      eapply typing_sig_weakening; eauto.
    + destruct (typing_record_inv _ _ _ _ Ht1) as [S [Htr Hs]].
      destruct (sub_comps _ _ Hs (c_rec a T)) as [d [Hd Hc]]. simpl; auto.
      destruct (record_lookup_inv _ _ _ _ _ _ Htr ltac:(eassumption) ltac:(eassumption) d Hd Hc) as [A [Hb [Hs1 Hs2]]].
      destruct (typing_store_lookup _ _ _ _ _ Hst ltac:(eassumption) Hb).
      exists R. split4; auto.
      * apply typing_sub with A; auto.
      * eapply typing_store_update; eauto.
        apply typing_sub with T; auto.
  - (* record_empty *)
    intros E R Hwe Hws HE s r' s' Hred Hst. inversion Hred.
  - (* record_exp *)
    intros E R a e r T Tr Hn Htr IHr Hte IHe HE s r' s' Hred Hst; subst.
    inversion Hred; subst.
    + ih IHe Hst.
      exists R'. split4; auto. apply typing_record_exp; auto.
      eapply typing_record_sig_weakening; eauto.
    + destruct (typing_store_add_fresh R s e T (fresh_label_for_store s))
        as [Hext [Hwf Hst']]; auto.
      eexists. split; eauto. split; eauto. split; [ | eauto].
      apply typing_record_ref; auto; first [eapply typing_record_sig_weakening; eauto | left; auto].
  - (* record_ref *)
    intros E R a l r T Tr Hn Htr IH Hb HE s r' s' Hred Hst; subst.
    inversion Hred; subst.
    ih IH Hst.
    exists R'. split4; auto. apply typing_record_ref; auto.
    erewrite red_record_dom; eauto.
Qed.

Lemma preservation : forall R e T s e' s',
  typing empty R e T -> red e s e' s' -> typing_store empty R s ->
  exists R', sig_ext R R' /\ typing empty R' e' T /\ typing_store empty R' s'.
Proof.
  intros.
  destruct (proj1 preservation_both _ _ _ _ H eq_refl _ _ _ H0 H1)
    as [R' [? [? [? ?]]]].
  eauto.
Qed.

Lemma preservation_multi : forall e s e' s',
  redm e s e' s' -> forall R T,
  typing empty R e T -> typing_store empty R s ->
  exists R', sig_ext R R' /\ typing empty R' e' T /\ typing_store empty R' s'.
Proof.
  induction 1; intros R T Ht Hst; subst.
  - exists R. auto.
  - destruct (preservation _ _ _ _ _ _ Ht H Hst) as [R1 [Hx1 [Ht1 Hst1]]].
    destruct (IHredm _ _ Ht1 Hst1) as [R2 [Hx2 [Ht2 Hst2]]].
    exists R2. split; auto. eapply sig_ext_trans; eauto.
Qed.

(* ====================================================================== *)

(* ---------------------------------------------------------------------- *)
(** ** Seal comparison: structural lemmas *)

#[export] Hint Constructors sealcomp sealcomp_rec_comp : core.

Fixpoint seals (n : nat) (g : exp) : exp :=
  match n with
  | O => g
  | S n => exp_seal (seals n g)
  end.

Lemma sealcomp_open_ee_rec_both :
  (forall e f, e <e= f -> forall k u v, u <e= v ->
     open_ee_rec k u e <e= open_ee_rec k v f) /\
  (forall r1 r2, r1 <r= r2 -> forall k u v, u <e= v ->
     open_ee_record_rec k u r1 <r= open_ee_record_rec k v r2).
Proof.
  apply sealcomp_rec_mutind; intros; simpl; auto.
  destruct (k == n); auto.
Qed.

Lemma sealcomp_open_ee : forall e f u v,
  e <e= f -> u <e= v -> open_ee e u <e= open_ee f v.
Proof. intros. unfold open_ee. apply sealcomp_open_ee_rec_both; auto. Qed.

Lemma sealcomp_open_te_rec_both :
  (forall e f, e <e= f -> forall k T,
     open_te_rec k T e <e= open_te_rec k T f) /\
  (forall r1 r2, r1 <r= r2 -> forall k T,
     open_te_record_rec k T r1 <r= open_te_record_rec k T r2).
Proof.
  apply sealcomp_rec_mutind; intros; simpl; auto.
Qed.

Lemma sealcomp_open_te : forall e f T,
  e <e= f -> open_te e T <e= open_te f T.
Proof. intros. unfold open_te. apply sealcomp_open_te_rec_both; auto. Qed.

Lemma sealcomp_seals : forall n e g, e <e= g -> e <e= seals n g.
Proof. induction n; simpl; auto. Qed.

Definition sc_top (e g : exp) :=
  forall g0, g = exp_seal g0 -> exists e0, e = exp_seal e0 /\ e0 <e= g0.

Lemma sealcomp_peel : forall e f,
  e <e= f -> exists n g, f = seals n g /\ e <e= g /\ sc_top e g.
Proof.
  intros e f H. induction H;
    try (exists 0; eexists; split; [reflexivity | split; [eauto |
           intros g0 Hg0; discriminate]]).
  - exists 0, (exp_seal e2). split; auto. split; auto.
    intros g0 Hg0. inversion Hg0; subst. eauto.
  - destruct IHsealcomp as [n [g [? [? ?]]]]. subst.
    exists (S n), g. auto.
Qed.

Lemma sealcomp_seal_peel : forall e0 f,
  exp_seal e0 <e= f -> exists n g0, f = seals n (exp_seal g0) /\ e0 <e= g0.
Proof.
  intros e0 f H. destruct (sealcomp_peel _ _ H) as [n [g [? [Hsc Htop]]]]. subst.
  inversion Hsc; subst.
  - exists n, e2. auto.
  - destruct (Htop _ eq_refl) as [e1 [Heq Hsc']]. inversion Heq; subst.
    eexists; eexists; split; [reflexivity | eauto].
Qed.

Lemma sealcomp_unseal : forall e0 f,
  exp_seal e0 <e= f -> e0 <e= f.
Proof.
  intros e0 f H. remember (exp_seal e0) as e. revert e0 Heqe.
  induction H; intros; inversion Heqe; subst; auto.
Qed.

Ltac sc_inv :=
  repeat match goal with
  | H : _ <e= exp_ref _ |- _ => inversion H; subst; clear H
  | H : _ <e= exp_abs _ _ |- _ => inversion H; subst; clear H
  | H : _ <e= exp_tabs _ _ |- _ => inversion H; subst; clear H
  | H : _ <e= exp_fvar _ |- _ => inversion H; subst; clear H
  | H : _ <e= exp_record _ |- _ => inversion H; subst; clear H
  end.

(* ---------------------------------------------------------------------- *)
(** ** Seal comparison and local closure, values *)

Lemma expr_back_both :
  (forall f, expr f -> forall e, e <e= f -> expr e) /\
  (forall rf, record_comp rf -> forall r, r <r= rf -> record_comp r).
Proof.
  apply expr_rec_mutind.
  - intros x e Hsc. inversion Hsc; subst. auto.
  - intros L T e1 HT He1 IH e Hsc. inversion Hsc; subst.
    apply expr_abs with L; auto. intros x Hx.
    apply (IH x Hx). apply sealcomp_open_ee; auto.
  - intros e1 e2 H1 IH1 H2 IH2 e Hsc. inversion Hsc; subst. auto.
  - intros L T e1 HT He1 IH e Hsc. inversion Hsc; subst.
    apply expr_tabs with L; auto. intros X HX.
    apply (IH X HX). apply sealcomp_open_te; auto.
  - intros e1 V H IH HV e Hsc. inversion Hsc; subst. auto.
  - intros L e1 e2 H1 IH1 H2 IH2 e Hsc. inversion Hsc; subst.
    apply expr_let with L; auto. intros x Hx.
    apply (IH2 x Hx). apply sealcomp_open_ee; auto.
  - intros e0 H IH e Hsc. inversion Hsc; subst. auto.
  - intros e0 H IH e Hsc. inversion Hsc; subst. auto.
  - intros e1 e2 H1 IH1 H2 IH2 e Hsc. inversion Hsc; subst. auto.
  - intros l e Hsc. inversion Hsc; subst. auto.
  - intros e0 H IH e Hsc. inversion Hsc; subst; auto.
  - intros r H IH e Hsc. inversion Hsc; subst. auto.
  - intros e0 a H IH e Hsc. inversion Hsc; subst. auto.
  - intros e1 a e2 H1 IH1 H2 IH2 e Hsc. inversion Hsc; subst. auto.
  - intros r Hsc. inversion Hsc; subst. auto.
  - intros a e0 r He IHe Hr IHr r0 Hsc. inversion Hsc; subst. auto.
  - intros a l r Hr IHr r0 Hsc. inversion Hsc; subst. auto.
Qed.

Lemma expr_back : forall e f, expr f -> e <e= f -> expr e.
Proof. intros. eapply (proj1 expr_back_both); eauto. Qed.

Lemma record_comp_back : forall r rf, record_comp rf -> r <r= rf -> record_comp r.
Proof. intros. eapply (proj2 expr_back_both); eauto. Qed.

Lemma body_back : forall e f, body_e f -> e <e= f -> body_e e.
Proof.
  intros e f [L HL] H. exists L. intros x Hx.
  eapply expr_back. apply (HL x Hx). apply sealcomp_open_ee; auto.
Qed.

Lemma expr_seals : forall n g, expr g -> expr (seals n g).
Proof. induction n; simpl; auto. Qed.

Ltac peel H n g Hsc Htop :=
  destruct (sealcomp_peel _ _ H) as [n [g [? [Hsc Htop]]]]; subst.

Ltac top_inv Hsc Htop :=
  inversion Hsc; subst;
  try (let Hx := fresh in destruct (Htop _ eq_refl) as [? [Hx _]]; discriminate Hx).

Lemma expr_fwd_both :
  (forall e, expr e -> forall f, e <e= f -> expr f) /\
  (forall r, record_comp r -> forall rf, r <r= rf -> record_comp rf).
Proof.
  apply expr_rec_mutind.
  - intros x f H0. peel H0 n g Hsc Htop. apply expr_seals. top_inv Hsc Htop. auto.
  - intros L T e1 HT He1 IH f H0. peel H0 n g Hsc Htop. apply expr_seals.
    top_inv Hsc Htop.
    apply expr_abs with L; auto. intros x Hx.
    apply (IH x Hx). apply sealcomp_open_ee; auto.
  - intros e1 e2 H1 IH1 H2 IH2 f H0. peel H0 n g Hsc Htop. apply expr_seals.
    top_inv Hsc Htop. auto.
  - intros L T e1 HT He1 IH f H0. peel H0 n g Hsc Htop. apply expr_seals.
    top_inv Hsc Htop.
    apply expr_tabs with L; auto. intros X HX.
    apply (IH X HX). apply sealcomp_open_te; auto.
  - intros e1 V H IH HV f H0. peel H0 n g Hsc Htop. apply expr_seals.
    top_inv Hsc Htop. auto.
  - intros L e1 e2 H1 IH1 H2 IH2 f H0. peel H0 n g Hsc Htop. apply expr_seals.
    top_inv Hsc Htop.
    apply expr_let with L; auto. intros x Hx.
    apply (IH2 x Hx). apply sealcomp_open_ee; auto.
  - intros e0 H IH f H0. peel H0 n g Hsc Htop. apply expr_seals. top_inv Hsc Htop. auto.
  - intros e0 H IH f H0. peel H0 n g Hsc Htop. apply expr_seals. top_inv Hsc Htop. auto.
  - intros e1 e2 H1 IH1 H2 IH2 f H0. peel H0 n g Hsc Htop. apply expr_seals.
    top_inv Hsc Htop. auto.
  - intros l f H0. peel H0 n g Hsc Htop. apply expr_seals. top_inv Hsc Htop. auto.
  - intros e0 H IH f H0. destruct (sealcomp_seal_peel _ _ H0) as [n [g0 [? Hsc]]].
    subst. apply expr_seals. auto.
  - intros r H IH f H0. peel H0 n g Hsc Htop. apply expr_seals. top_inv Hsc Htop. auto.
  - intros e0 a H IH f H0. peel H0 n g Hsc Htop. apply expr_seals.
    top_inv Hsc Htop. auto.
  - intros e1 a e2 H1 IH1 H2 IH2 f H0. peel H0 n g Hsc Htop. apply expr_seals.
    top_inv Hsc Htop. auto.
  - intros rf Hsc. inversion Hsc; subst. auto.
  - intros a e0 r He IHe Hr IHr rf Hsc. inversion Hsc; subst. auto.
  - intros a l r Hr IHr rf Hsc. inversion Hsc; subst. auto.
Qed.

Lemma expr_fwd : forall e f, expr e -> e <e= f -> expr f.
Proof. intros. eapply (proj1 expr_fwd_both); eauto. Qed.

Lemma record_comp_fwd : forall r rf, record_comp r -> r <r= rf -> record_comp rf.
Proof. intros. eapply (proj2 expr_fwd_both); eauto. Qed.

Lemma body_fwd : forall e f, body_e e -> e <e= f -> body_e f.
Proof.
  intros e f [L HL] H. exists L. intros x Hx.
  eapply expr_fwd. apply (HL x Hx). apply sealcomp_open_ee; auto.
Qed.

Lemma vrc_back : forall r rf, value_record_comp rf -> r <r= rf -> value_record_comp r.
Proof.
  intros r rf H. revert r. induction H; intros r0 Hsc; inversion Hsc; subst; auto.
Qed.

Lemma vrc_fwd : forall r rf, value_record_comp r -> r <r= rf -> value_record_comp rf.
Proof.
  intros r rf H. revert rf. induction H; intros rf Hsc; inversion Hsc; subst; auto.
Qed.

Lemma lookup_sc : forall a r1 r2, r1 <r= r2 ->
  record_lookup_ref a r1 = record_lookup_ref a r2.
Proof. induction 1; simpl; auto. destruct (a == a0); auto. Qed.

Lemma value_back : forall e f, value f -> e <e= f -> value e.
Proof.
  intros e f Hv Hsc. inversion Hv; subst.
  - inversion Hsc; subst. apply value_abs. eapply expr_back; eauto.
  - inversion Hsc; subst. apply value_tabs. eapply expr_back; eauto.
  - inversion Hsc; subst. auto.
  - inversion Hsc; subst.
    + sc_inv. auto.
    + sc_inv. auto.
  - inversion Hsc; subst. apply value_record. eapply vrc_back; eauto.
  - inversion Hsc; subst.
    + match goal with H : _ <e= exp_record _ |- _ => inversion H; subst end.
      apply value_sealed_record. eapply vrc_back; eauto.
    + match goal with H : _ <e= exp_record _ |- _ => inversion H; subst end.
      apply value_record. eapply vrc_back; eauto.
Qed.

(* ---------------------------------------------------------------------- *)
(** ** Stores *)

Lemma sc_store_fwd : forall s ns l v,
  s <s= ns -> LabelMapImpl.MapsTo l v s ->
  exists v', LabelMapImpl.MapsTo l v' ns /\ v <e= v'.
Proof. intros s ns l v [H1 _] Hm. auto. Qed.

Lemma sc_store_back : forall s ns l v',
  s <s= ns -> LabelMapImpl.MapsTo l v' ns ->
  exists v, LabelMapImpl.MapsTo l v s /\ v <e= v'.
Proof. intros s ns l v' [_ H2] Hm. auto. Qed.

Lemma sc_store_add : forall s ns l v v',
  s <s= ns -> v <e= v' ->
  LabelMapImpl.add l v s <s= LabelMapImpl.add l v' ns.
Proof.
  intros s ns l v v' [H1 H2] Hv. split.
  - intros l0 v0 Hm. apply LabelMapFacts.add_mapsto_iff in Hm.
    destruct Hm as [[Heq Heqv] | [Hneq Hm]].
    + subst. exists v'. split; auto. apply LabelMapImpl.add_1; auto.
    + destruct (H1 _ _ Hm) as [v1 [? ?]]. exists v1. split; auto.
      apply LabelMapImpl.add_2; auto.
  - intros l0 v0 Hm. apply LabelMapFacts.add_mapsto_iff in Hm.
    destruct Hm as [[Heq Heqv] | [Hneq Hm]].
    + subst. exists v. split; auto. apply LabelMapImpl.add_1; auto.
    + destruct (H2 _ _ Hm) as [v1 [? ?]]. exists v1. split; auto.
      apply LabelMapImpl.add_2; auto.
Qed.

Lemma in_keys_mapsto : forall (s : store) l,
  In l (List.map fst (LabelMapImpl.elements s)) ->
  exists v, LabelMapImpl.MapsTo l v s.
Proof.
  intros s l H. apply List.in_map_iff in H. destruct H as [[l' v] [Heq Hin]].
  simpl in Heq. subst. exists v.
  apply LabelMapFacts.elements_mapsto_iff.
  apply InA_alt. exists (l, v). split; auto. split; auto.
Qed.

Lemma sc_store_fresh : forall s ns,
  s <s= ns -> fresh_label_for_store s = fresh_label_for_store ns.
Proof.
  intros s ns [H1 H2]. unfold fresh_label_for_store.
  apply Label.fresh_permute. intros l. split; intros Hin.
  - apply in_keys_mapsto in Hin. destruct Hin as [v Hm].
    destruct (H1 _ _ Hm) as [v' [Hm' _]]. eapply mapsto_in_keys; eauto.
  - apply in_keys_mapsto in Hin. destruct Hin as [v Hm].
    destruct (H2 _ _ Hm) as [v' [Hm' _]]. eapply mapsto_in_keys; eauto.
Qed.

Lemma wf_store_add : forall s l v,
  well_formed_store s -> value v -> well_formed_store (LabelMapImpl.add l v s).
Proof.
  intros s l v H Hv l0 v0 Hm. apply LabelMapFacts.add_mapsto_iff in Hm.
  destruct Hm as [[Heq Heqv] | [Hneq Hm]]; subst; eauto.
Qed.

Lemma red_wf_both :
  (forall e s e' s', red e s e' s' ->
     well_formed_store s /\ well_formed_store s') /\
  (forall r s r' s', red_record_comp r s r' s' ->
     well_formed_store s /\ well_formed_store s').
Proof.
  apply red_rec_mutind; intros; subst; intuition auto using wf_store_add.
Qed.

Lemma red_wf_rhs : forall e s e' s', red e s e' s' -> well_formed_store s'.
Proof. intros. apply (proj1 red_wf_both _ _ _ _ H). Qed.

Lemma red_expr_both :
  (forall e s e' s', red e s e' s' -> expr e) /\
  (forall r s r' s', red_record_comp r s r' s' -> record_comp r).
Proof.
  apply red_rec_mutind; intros; subst; auto.
  - inversion b. apply expr_let with x; auto.
  - inversion b. apply expr_let with x; auto.
Qed.

Lemma red_expr : forall e s e' s', red e s e' s' -> expr e.
Proof. intros. apply (proj1 red_expr_both _ _ _ _ H). Qed.

(* ---------------------------------------------------------------------- *)
(** ** Multi-step reduction *)

Lemma redm_trans : forall e1 s1 e2 s2 e3 s3,
  redm e1 s1 e2 s2 -> redm e2 s2 e3 s3 -> redm e1 s1 e3 s3.
Proof.
  induction 1; intros; subst; auto. eapply redm_step; eauto.
Qed.

Lemma redm_one : forall e s e' s', red e s e' s' -> redm e s e' s'.
Proof. intros. eapply redm_step; eauto. apply redm_eq; auto. Qed.

Lemma redm_refl : forall e s, redm e s e s.
Proof. intros. apply redm_eq; auto. Qed.

#[export] Hint Resolve redm_one redm_refl : core.

Lemma redm_ctx : forall (C : exp -> exp),
  (forall e s e' s', red e s e' s' -> red (C e) s (C e') s') ->
  forall e s e' s', redm e s e' s' -> redm (C e) s (C e') s'.
Proof.
  intros C HC. induction 1; subst; auto. eapply redm_step; eauto.
Qed.

Lemma red_seals : forall n e s e' s',
  red e s e' s' -> red (seals n e) s (seals n e') s'.
Proof. induction n; simpl; intros; auto. apply red_seal_1; auto. Qed.

Lemma redm_seals : forall n e s e' s',
  redm e s e' s' -> redm (seals n e) s (seals n e') s'.
Proof. intros n. apply redm_ctx. apply red_seals. Qed.

Lemma redm_record_ref : forall a l e s e' s',
  redm e s e' s' -> forall r r', e = exp_record r -> e' = exp_record r' ->
  redm (exp_record (rec_ref a l r)) s (exp_record (rec_ref a l r')) s'.
Proof.
  induction 1; intros r r' Heq Heq'; subst.
  - match goal with H : exp_record _ = exp_record _ |- _ => inversion H; subst end. auto.
  - inversion H; subst.
    eapply redm_step. apply red_record. apply red_record_ref. eauto.
    eapply IHredm; eauto.
Qed.

(* ---------------------------------------------------------------------- *)
(** ** Removing extra seals from a value *)

Lemma seal_value_step : forall g0 ns,
  value g0 -> well_formed_store ns ->
  exists g, redm (exp_seal g0) ns g ns /\ value g /\
    (g = g0 \/ g = exp_seal g0).
Proof.
  intros g0 ns Hv Hwf. inversion Hv; subst.
  - exists (exp_abs T e1). split; auto. apply redm_one. apply red_seal_abs; auto.
  - exists (exp_tabs T e1). split; auto. apply redm_one. apply red_seal_tabs; auto.
  - exists (exp_seal (exp_ref l)). split; auto.
  - exists (exp_seal (exp_ref l)). split; auto.
    apply redm_one. apply red_seal_sealed_ref; auto.
  - exists (exp_seal (exp_record r)). split; auto.
  - exists (exp_seal (exp_record r)). split; auto.
    apply redm_one. apply red_seal_sealed_record; auto.
Qed.

(* Shapes of values that are above a given value. *)

Lemma value_abs_shape : forall T b g,
  value g -> exp_abs T b <e= g -> exists b', g = exp_abs T b' /\ b <e= b'.
Proof.
  intros T b g Hv Hsc. inversion Hsc; subst; eauto.
  inversion Hv; subst; sc_inv.
Qed.

Lemma value_tabs_shape : forall T b g,
  value g -> exp_tabs T b <e= g -> exists b', g = exp_tabs T b' /\ b <e= b'.
Proof.
  intros T b g Hv Hsc. inversion Hsc; subst; eauto.
  inversion Hv; subst; sc_inv.
Qed.

Lemma value_ref_shape : forall l g,
  value g -> exp_ref l <e= g -> g = exp_ref l \/ g = exp_seal (exp_ref l).
Proof.
  intros l g Hv Hsc. inversion Hsc; subst; auto.
  inversion Hv; subst; sc_inv; auto.
Qed.

Lemma value_sref_shape : forall l g,
  value g -> exp_seal (exp_ref l) <e= g -> g = exp_seal (exp_ref l).
Proof.
  intros l g Hv Hsc. inversion Hv; subst; inversion Hsc; subst; sc_inv; auto.
Qed.

Lemma value_rec_shape : forall r g,
  value g -> exp_record r <e= g ->
  exists r', (g = exp_record r' \/ g = exp_seal (exp_record r')) /\ r <r= r'.
Proof.
  intros r g Hv Hsc. inversion Hsc; subst; eauto.
  inversion Hv; subst; sc_inv; eauto.
Qed.

Lemma value_srec_shape : forall r g,
  value g -> exp_seal (exp_record r) <e= g ->
  exists r', g = exp_seal (exp_record r') /\ r <r= r'.
Proof.
  intros r g Hv Hsc. inversion Hv; subst; inversion Hsc; subst; sc_inv; eauto.
Qed.

Lemma value_lift : forall e f ns,
  value e -> e <e= f -> well_formed_store ns ->
  exists g, redm f ns g ns /\ value g /\ e <e= g.
Proof.
  intros e f ns Hv Hsc Hwf. induction Hsc; inversion Hv; subst.
  - exists (exp_abs T e2). split; auto. split; auto.
    apply value_abs. eapply expr_fwd; eauto.
  - exists (exp_tabs T e2). split; auto. split; auto.
    apply value_tabs. eapply expr_fwd; eauto.
  - exists (exp_ref l). auto.
  - (* seal (ref l) *)
    destruct IHHsc as [g1 [Hr [Hv1 Hsc1]]]; auto.
    destruct (value_ref_shape _ _ Hv1 Hsc1); subst.
    + exists (exp_seal (exp_ref l)). split; auto.
      apply redm_seals with (n := 1). auto.
    + exists (exp_seal (exp_ref l)). split; auto.
      eapply redm_trans. apply redm_seals with (n := 1). eauto.
      apply redm_one. apply red_seal_sealed_ref; auto.
  - (* seal (record r) *)
    destruct IHHsc as [g1 [Hr [Hv1 Hsc1]]]; auto.
    destruct (value_rec_shape _ _ Hv1 Hsc1) as [r' [[? | ?] Hr']]; subst;
      assert (Hvr : value_record_comp r') by (eapply vrc_fwd; eauto).
    + exists (exp_seal (exp_record r')).
      split; [ | split; auto].
      apply redm_seals with (n := 1). auto.
    + exists (exp_seal (exp_record r')).
      split; [ | split; auto].
      eapply redm_trans. apply redm_seals with (n := 1). eauto.
      apply redm_one. apply red_seal_sealed_record; auto.
  - exists (exp_record r2). split; auto. split; auto.
    apply value_record. eapply vrc_fwd; eauto.
  - (* multiple seal *)
    destruct IHHsc as [g1 [Hr [Hv1 Hsc1]]]; auto.
    destruct (seal_value_step g1 ns Hv1 Hwf) as [g [Hr' [Hvg Hg]]].
    exists g. split.
    + eapply redm_trans. apply redm_seals with (n := 1). eauto. auto.
    + split; auto. destruct Hg; subst; auto.
  - destruct IHHsc as [g1 [Hr [Hv1 Hsc1]]]; auto.
    destruct (seal_value_step g1 ns Hv1 Hwf) as [g [Hr' [Hvg Hg]]].
    exists g. split.
    + eapply redm_trans. apply redm_seals with (n := 1). eauto. auto.
    + split; auto. destruct Hg; subst; auto.
  - destruct IHHsc as [g1 [Hr [Hv1 Hsc1]]]; auto.
    destruct (seal_value_step g1 ns Hv1 Hwf) as [g [Hr' [Hvg Hg]]].
    exists g. split.
    + eapply redm_trans. apply redm_seals with (n := 1). eauto. auto.
    + split; auto. destruct Hg; subst; auto.
  - destruct IHHsc as [g1 [Hr [Hv1 Hsc1]]]; auto.
    destruct (seal_value_step g1 ns Hv1 Hwf) as [g [Hr' [Hvg Hg]]].
    exists g. split.
    + eapply redm_trans. apply redm_seals with (n := 1). eauto. auto.
    + split; auto. destruct Hg; subst; auto.
  - destruct IHHsc as [g1 [Hr [Hv1 Hsc1]]]; auto.
    destruct (seal_value_step g1 ns Hv1 Hwf) as [g [Hr' [Hvg Hg]]].
    exists g. split.
    + eapply redm_trans. apply redm_seals with (n := 1). eauto. auto.
    + split; auto. destruct Hg; subst; auto.
  - destruct IHHsc as [g1 [Hr [Hv1 Hsc1]]]; auto.
    destruct (seal_value_step g1 ns Hv1 Hwf) as [g [Hr' [Hvg Hg]]].
    exists g. split.
    + eapply redm_trans. apply redm_seals with (n := 1). eauto. auto.
    + split; auto. destruct Hg; subst; auto.
Qed.


(* ====================================================================== *)

(* ---------------------------------------------------------------------- *)
(** ** Inversion of seal comparison *)

Lemma sc_app_inv : forall e f1 f2, e <e= exp_app f1 f2 ->
  exists e1 e2, e = exp_app e1 e2 /\ e1 <e= f1 /\ e2 <e= f2.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma sc_tapp_inv : forall e f1 T, e <e= exp_tapp f1 T ->
  exists e1, e = exp_tapp e1 T /\ e1 <e= f1.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma sc_abs_inv : forall e T b, e <e= exp_abs T b ->
  exists b', e = exp_abs T b' /\ b' <e= b.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma sc_tabs_inv : forall e T b, e <e= exp_tabs T b ->
  exists b', e = exp_tabs T b' /\ b' <e= b.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma sc_let_inv : forall e f1 f2, e <e= exp_let f1 f2 ->
  exists e1 e2, e = exp_let e1 e2 /\ e1 <e= f1 /\ e2 <e= f2.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma sc_box_inv : forall e f1, e <e= exp_box f1 ->
  exists e1, e = exp_box e1 /\ e1 <e= f1.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma sc_unbox_inv : forall e f1, e <e= exp_unbox f1 ->
  exists e1, e = exp_unbox e1 /\ e1 <e= f1.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma sc_set_box_inv : forall e f1 f2, e <e= exp_set_box f1 f2 ->
  exists e1 e2, e = exp_set_box e1 e2 /\ e1 <e= f1 /\ e2 <e= f2.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma sc_ref_inv : forall e l, e <e= exp_ref l -> e = exp_ref l.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma sc_seal_inv : forall e f, e <e= exp_seal f ->
  (exists e0, e = exp_seal e0 /\ e0 <e= f) \/ e <e= f.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma sc_record_inv : forall e rf, e <e= exp_record rf ->
  exists r, e = exp_record r /\ r <r= rf.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma sc_read_inv : forall e f1 a, e <e= exp_record_read f1 a ->
  exists e1, e = exp_record_read e1 a /\ e1 <e= f1.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma sc_write_inv : forall e f1 a f2, e <e= exp_record_write f1 a f2 ->
  exists e1 e2, e = exp_record_write e1 a e2 /\ e1 <e= f1 /\ e2 <e= f2.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma sc_rec_exp_inv : forall r a f rf, r <r= rec_exp a f rf ->
  exists e r', r = rec_exp a e r' /\ e <e= f /\ r' <r= rf.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma sc_rec_ref_inv : forall r a l rf, r <r= rec_ref a l rf ->
  exists r', r = rec_ref a l r' /\ r' <r= rf.
Proof. intros. inversion H; subst; eauto. Qed.

(* ---------------------------------------------------------------------- *)
(** ** Zero or one step *)

Definition step01 {A : Type} (Rel : A -> store -> A -> store -> Prop)
  (x : A) (s : store) (x' : A) (s' : store) :=
  (x' = x /\ s' = s) \/ Rel x s x' s'.

Lemma step01_ctx : forall (A B : Type) (RA : A -> store -> A -> store -> Prop)
  (RB : B -> store -> B -> store -> Prop) (C : A -> B),
  (forall x s x' s', RA x s x' s' -> RB (C x) s (C x') s') ->
  forall x s x' s', step01 RA x s x' s' -> step01 RB (C x) s (C x') s'.
Proof.
  intros. destruct H0 as [[? ?] | ?]; subst; [left; auto | right; auto].
Qed.

Lemma step01_redm : forall e s e' s', step01 red e s e' s' -> redm e s e' s'.
Proof. intros. destruct H as [[? ?] | ?]; subst; auto. Qed.

(* ---------------------------------------------------------------------- *)
(** ** Removing seals: every step of the sealed term is simulated *)

Ltac fin_read :=
  match goal with
  | Hr : ?r1 <r= ?r2 |- value_record_comp ?r1 => apply (vrc_back _ r2); assumption
  | Hr : ?r1 <r= ?r2 |- record_lookup_ref ?a ?r1 = _ => rewrite (lookup_sc a _ _ Hr); assumption
  | H : ?x <e= ?y |- value ?x => apply (value_back _ y); assumption
  end.

Lemma sim2_both :
  (forall f ns f' ns', red f ns f' ns' ->
     forall e s, e <e= f -> s <s= ns -> well_formed_store s ->
     exists e' s', step01 red e s e' s' /\ e' <e= f' /\ s' <s= ns') /\
  (forall rf ns rf' ns', red_record_comp rf ns rf' ns' ->
     forall r s, r <r= rf -> s <s= ns -> well_formed_store s ->
     exists r' s', step01 red_record_comp r s r' s' /\ r' <r= rf' /\ s' <s= ns').
Proof.
  apply red_rec_mutind.
  - (* red_app_1 *)
    intros f1 ns f1' ns' f2 Hexp Hred IH e s Hsc Hss Hwf.
    destruct (sc_app_inv _ _ _ Hsc) as [e1 [e2 [? [H1 H2]]]]; subst.
    destruct (IH _ _ H1 Hss Hwf) as [e1' [s' [Hst [Hsc' Hss']]]].
    exists (exp_app e1' e2), s'. split; auto.
    apply (step01_ctx _ _ red red (fun x => exp_app x e2)); auto.
    intros. apply red_app_1; auto. eapply expr_back; eauto.
  - (* red_app_2 *)
    intros f1 f2 ns f2' ns' Hv Hred IH e s Hsc Hss Hwf.
    destruct (sc_app_inv _ _ _ Hsc) as [e1 [e2 [? [H1 H2]]]]; subst.
    destruct (IH _ _ H2 Hss Hwf) as [e2' [s' [Hst [Hsc' Hss']]]].
    exists (exp_app e1 e2'), s'. split; auto.
    apply (step01_ctx _ _ red red (fun x => exp_app e1 x)); auto.
    intros. apply red_app_2; auto. eapply value_back; eauto.
  - (* red_tapp *)
    intros f1 f1' ns ns' V HV Hred IH e s Hsc Hss Hwf.
    destruct (sc_tapp_inv _ _ _ Hsc) as [e1 [? H1]]; subst.
    destruct (IH _ _ H1 Hss Hwf) as [e1' [s' [Hst [Hsc' Hss']]]].
    exists (exp_tapp e1' V), s'. split; auto.
    apply (step01_ctx _ _ red red (fun x => exp_tapp x V)); auto.
    intros. apply red_tapp; auto.
  - (* red_abs *)
    intros T b ns v2 Hwfn Hexp Hv2 e s Hsc Hss Hwf.
    destruct (sc_app_inv _ _ _ Hsc) as [e1 [e2 [? [H1 H2]]]]; subst.
    destruct (sc_abs_inv _ _ _ H1) as [b' [? Hb]]; subst.
    exists (open_ee b' e2), s. split.
    + right. apply red_abs; auto. eapply expr_back; eauto. eapply value_back; eauto.
    + split; auto. apply sealcomp_open_ee; auto.
  - (* red_tabs *)
    intros T1 b ns T2 Hwfn Hexp HT2 e s Hsc Hss Hwf.
    destruct (sc_tapp_inv _ _ _ Hsc) as [e1 [? H1]]; subst.
    destruct (sc_tabs_inv _ _ _ H1) as [b' [? Hb]]; subst.
    exists (open_te b' T2), s. split.
    + right. apply red_tabs; auto. eapply expr_back; eauto.
    + split; auto. apply sealcomp_open_te; auto.
  - (* red_let_1 *)
    intros f1 f1' ns ns' f2 Hred IH Hbody e s Hsc Hss Hwf.
    destruct (sc_let_inv _ _ _ Hsc) as [e1 [e2 [? [H1 H2]]]]; subst.
    destruct (IH _ _ H1 Hss Hwf) as [e1' [s' [Hst [Hsc' Hss']]]].
    exists (exp_let e1' e2), s'. split; auto.
    apply (step01_ctx _ _ red red (fun x => exp_let x e2)); auto.
    intros. apply red_let_1; auto. eapply body_back; eauto.
  - (* red_let *)
    intros v1 f2 ns Hwfn Hv1 Hbody e s Hsc Hss Hwf.
    destruct (sc_let_inv _ _ _ Hsc) as [e1 [e2 [? [H1 H2]]]]; subst.
    exists (open_ee e2 e1), s. split.
    + right. apply red_let; auto. eapply value_back; eauto. eapply body_back; eauto.
    + split; auto. apply sealcomp_open_ee; auto.
  - (* red_box_1 *)
    intros f1 f1' ns ns' Hred IH e s Hsc Hss Hwf.
    destruct (sc_box_inv _ _ Hsc) as [e1 [? H1]]; subst.
    destruct (IH _ _ H1 Hss Hwf) as [e1' [s' [Hst [Hsc' Hss']]]].
    exists (exp_box e1'), s'. split; auto.
    apply (step01_ctx _ _ red red exp_box); auto.
    intros. apply red_box_1; auto.
  - (* red_box_ref *)
    intros v1 l ns Hwfn Hv1 Hl e s Hsc Hss Hwf; subst.
    destruct (sc_box_inv _ _ Hsc) as [e1 [? H1]]; subst.
    exists (exp_ref (fresh_label_for_store s)),
           (LabelMapImpl.add (fresh_label_for_store s) e1 s). split.
    + right. apply red_box_ref; auto. eapply value_back; eauto.
    + rewrite (sc_store_fresh _ _ Hss). split; auto. apply sc_store_add; auto.
  - (* red_unbox_1 *)
    intros f1 f1' ns ns' Hred IH e s Hsc Hss Hwf.
    destruct (sc_unbox_inv _ _ Hsc) as [e1 [? H1]]; subst.
    destruct (IH _ _ H1 Hss Hwf) as [e1' [s' [Hst [Hsc' Hss']]]].
    exists (exp_unbox e1'), s'. split; auto.
    apply (step01_ctx _ _ red red exp_unbox); auto.
    intros. apply red_unbox_1; auto.
  - (* red_unbox_ref *)
    intros l v1 ns Hwfn Hv1 Hm e s Hsc Hss Hwf.
    destruct (sc_unbox_inv _ _ Hsc) as [e1 [? H1]]; subst.
    apply sc_ref_inv in H1. subst.
    destruct (sc_store_back _ _ _ _ Hss Hm) as [v [Hm' Hv]].
    exists v, s. split; auto.
    right. apply red_unbox_ref; auto. eapply value_back; eauto.
  - (* red_unbox_sealed_ref *)
    intros l v1 ns Hwfn Hv1 Hm e s Hsc Hss Hwf.
    destruct (sc_unbox_inv _ _ Hsc) as [e1 [? H1]]; subst.
    destruct (sc_store_back _ _ _ _ Hss Hm) as [v [Hm' Hv]].
    destruct (sc_seal_inv _ _ H1) as [[e0 [? H0]] | H0]; subst.
    + apply sc_ref_inv in H0. subst.
      exists (exp_seal v), s. split; auto.
      right. apply red_unbox_sealed_ref; auto. eapply value_back; eauto.
    + apply sc_ref_inv in H0. subst.
      exists v, s. split; auto.
      right. apply red_unbox_ref; auto. eapply value_back; eauto.
  - (* red_set_box_1 *)
    intros f1 ns f1' ns' f2 Hexp Hred IH e s Hsc Hss Hwf.
    destruct (sc_set_box_inv _ _ _ Hsc) as [e1 [e2 [? [H1 H2]]]]; subst.
    destruct (IH _ _ H1 Hss Hwf) as [e1' [s' [Hst [Hsc' Hss']]]].
    exists (exp_set_box e1' e2), s'. split; auto.
    apply (step01_ctx _ _ red red (fun x => exp_set_box x e2)); auto.
    intros. apply red_set_box_1; auto. eapply expr_back; eauto.
  - (* red_set_box_2 *)
    intros f1 f2 ns f2' ns' Hv Hred IH e s Hsc Hss Hwf.
    destruct (sc_set_box_inv _ _ _ Hsc) as [e1 [e2 [? [H1 H2]]]]; subst.
    destruct (IH _ _ H2 Hss Hwf) as [e2' [s' [Hst [Hsc' Hss']]]].
    exists (exp_set_box e1 e2'), s'. split; auto.
    apply (step01_ctx _ _ red red (fun x => exp_set_box e1 x)); auto.
    intros. apply red_set_box_2; auto. eapply value_back; eauto.
  - (* red_set_box_ref *)
    intros l v1 v2 ns Hwfn Hv1 Hv2 Hm e s Hsc Hss Hwf.
    destruct (sc_set_box_inv _ _ _ Hsc) as [e1 [e2 [? [H1 H2]]]]; subst.
    apply sc_ref_inv in H1. subst.
    destruct (sc_store_back _ _ _ _ Hss Hm) as [v [Hm' Hv]].
    exists v, (LabelMapImpl.add l e2 s). split.
    + right. apply red_set_box_ref; auto; first [apply (value_back _ v1); auto; fail | apply (value_back _ v2); auto].
    + split; auto. apply sc_store_add; auto.
  - (* red_seal_1 *)
    intros f1 ns f1' ns' Hred IH e s Hsc Hss Hwf.
    destruct (sc_seal_inv _ _ Hsc) as [[e0 [? H0]] | H0]; subst.
    + destruct (IH _ _ H0 Hss Hwf) as [e0' [s' [Hst [Hsc' Hss']]]].
      exists (exp_seal e0'), s'. split; auto.
      apply (step01_ctx _ _ red red exp_seal); auto.
      intros. apply red_seal_1; auto.
    + destruct (IH _ _ H0 Hss Hwf) as [e' [s' [Hst [Hsc' Hss']]]].
      exists e', s'. split; auto.
  - (* red_seal_abs *)
    intros T b ns Hwfn Hexp e s Hsc Hss Hwf.
    destruct (sc_seal_inv _ _ Hsc) as [[e0 [? H0]] | H0]; subst.
    + destruct (sc_abs_inv _ _ _ H0) as [b' [? Hb]]; subst.
      exists (exp_abs T b'), s. split; auto.
      right. apply red_seal_abs; auto. eapply expr_back; eauto.
    + exists e, s. split; auto. left; auto.
  - (* red_seal_tabs *)
    intros T b ns Hwfn Hexp e s Hsc Hss Hwf.
    destruct (sc_seal_inv _ _ Hsc) as [[e0 [? H0]] | H0]; subst.
    + destruct (sc_tabs_inv _ _ _ H0) as [b' [? Hb]]; subst.
      exists (exp_tabs T b'), s. split; auto.
      right. apply red_seal_tabs; auto. eapply expr_back; eauto.
    + exists e, s. split; auto. left; auto.
  - (* red_seal_sealed_ref *)
    intros l ns Hwfn e s Hsc Hss Hwf.
    destruct (sc_seal_inv _ _ Hsc) as [[e0 [? H0]] | H0]; subst.
    + destruct (sc_seal_inv _ _ H0) as [[e00 [? H00]] | H00]; subst.
      * apply sc_ref_inv in H00. subst.
        exists (exp_seal (exp_ref l)), s. split; auto.
        right. apply red_seal_sealed_ref; auto.
      * apply sc_ref_inv in H00. subst.
        exists (exp_seal (exp_ref l)), s. split; auto. left; auto.
    + exists e, s. split; auto. left; auto.
  - (* red_seal_sealed_record *)
    intros r ns Hwfn Hvr e s Hsc Hss Hwf.
    destruct (sc_seal_inv _ _ Hsc) as [[e0 [? H0]] | H0]; subst.
    + destruct (sc_seal_inv _ _ H0) as [[e00 [? H00]] | H00]; subst.
      * destruct (sc_record_inv _ _ H00) as [r' [? Hr]]; subst.
        exists (exp_seal (exp_record r')), s. split; auto.
        right. apply red_seal_sealed_record; auto. eapply vrc_back; eauto.
      * exists (exp_seal e0), s. split; auto. left; auto.
    + exists e, s. split; auto. left; auto.
  - (* red_record *)
    intros r1 ns r1' ns' Hred IH e s Hsc Hss Hwf.
    destruct (sc_record_inv _ _ Hsc) as [r [? H1]]; subst.
    destruct (IH _ _ H1 Hss Hwf) as [r' [s' [Hst [Hsc' Hss']]]].
    exists (exp_record r'), s'. split; auto.
    apply (step01_ctx _ _ red_record_comp red exp_record); auto.
    intros. apply red_record; auto.
  - (* red_record_read_1 *)
    intros a f1 f1' ns ns' Hred IH e s Hsc Hss Hwf.
    destruct (sc_read_inv _ _ _ Hsc) as [e1 [? H1]]; subst.
    destruct (IH _ _ H1 Hss Hwf) as [e1' [s' [Hst [Hsc' Hss']]]].
    exists (exp_record_read e1' a), s'. split; auto.
    apply (step01_ctx _ _ red red (fun x => exp_record_read x a)); auto.
    intros. apply red_record_read_1; auto.
  - (* red_record_read_ref *)
    intros r a l v1 ns Hwfn Hvr Hlk Hv1 Hm e s Hsc Hss Hwf.
    destruct (sc_read_inv _ _ _ Hsc) as [e1 [? H1]]; subst.
    destruct (sc_record_inv _ _ H1) as [r' [? Hr]]; subst.
    destruct (sc_store_back _ _ _ _ Hss Hm) as [v [Hm' Hv]].
    exists v, s. split; auto.
    right. apply red_record_read_ref with (l := l); auto; fin_read.
  - (* red_sealed_record_read_ref *)
    intros r a l v1 ns Hwfn Hvr Hlk Hv1 Hm e s Hsc Hss Hwf.
    destruct (sc_read_inv _ _ _ Hsc) as [e1 [? H1]]; subst.
    destruct (sc_store_back _ _ _ _ Hss Hm) as [v [Hm' Hv]].
    destruct (sc_seal_inv _ _ H1) as [[e0 [? H0]] | H0]; subst.
    + destruct (sc_record_inv _ _ H0) as [r' [? Hr]]; subst.
      exists (exp_seal v), s. split; auto.
      right. apply red_sealed_record_read_ref with (l := l); auto; fin_read.
    + destruct (sc_record_inv _ _ H0) as [r' [? Hr]]; subst.
      exists v, s. split; auto.
      right. apply red_record_read_ref with (l := l); auto; fin_read.
  - (* red_record_write_1 *)
    intros a f1 ns f1' ns' f2 Hexp Hred IH e s Hsc Hss Hwf.
    destruct (sc_write_inv _ _ _ _ Hsc) as [e1 [e2 [? [H1 H2]]]]; subst.
    destruct (IH _ _ H1 Hss Hwf) as [e1' [s' [Hst [Hsc' Hss']]]].
    exists (exp_record_write e1' a e2), s'. split; auto.
    apply (step01_ctx _ _ red red (fun x => exp_record_write x a e2)); auto.
    intros. apply red_record_write_1; auto. eapply expr_back; eauto.
  - (* red_record_write_2 *)
    intros a f1 f2 ns f2' ns' Hv Hred IH e s Hsc Hss Hwf.
    destruct (sc_write_inv _ _ _ _ Hsc) as [e1 [e2 [? [H1 H2]]]]; subst.
    destruct (IH _ _ H2 Hss Hwf) as [e2' [s' [Hst [Hsc' Hss']]]].
    exists (exp_record_write e1 a e2'), s'. split; auto.
    apply (step01_ctx _ _ red red (fun x => exp_record_write e1 a x)); auto.
    intros. apply red_record_write_2; auto. eapply value_back; eauto.
  - (* red_record_write_ref *)
    intros a l r v1 v2 ns Hwfn Hvr Hlk Hv1 Hv2 Hm e s Hsc Hss Hwf.
    destruct (sc_write_inv _ _ _ _ Hsc) as [e1 [e2 [? [H1 H2]]]]; subst.
    destruct (sc_record_inv _ _ H1) as [r' [? Hr]]; subst.
    destruct (sc_store_back _ _ _ _ Hss Hm) as [v [Hm' Hv]].
    exists v, (LabelMapImpl.add l e2 s). split.
    + right. apply red_record_write_ref with (l := l); auto; fin_read.
    + split; auto. apply sc_store_add; auto.
  - (* red_record_exp_1 *)
    intros a f1 ns f1' ns' rf Hrc Hred IH r s Hsc Hss Hwf.
    destruct (sc_rec_exp_inv _ _ _ _ Hsc) as [e1 [r1 [? [H1 H2]]]]; subst.
    destruct (IH _ _ H1 Hss Hwf) as [e1' [s' [Hst [Hsc' Hss']]]].
    exists (rec_exp a e1' r1), s'. split; auto.
    apply (step01_ctx _ _ red red_record_comp (fun x => rec_exp a x r1)); auto.
    intros. apply red_record_exp_1; auto. eapply record_comp_back; eauto.
  - (* red_record_exp_2 *)
    intros a v rf ns l Hwfn Hrc Hv Hl r s Hsc Hss Hwf; subst.
    destruct (sc_rec_exp_inv _ _ _ _ Hsc) as [e1 [r1 [? [H1 H2]]]]; subst.
    exists (rec_ref a (fresh_label_for_store s) r1),
           (LabelMapImpl.add (fresh_label_for_store s) e1 s). split.
    + right. apply red_record_exp_2; auto. eapply record_comp_back; eauto.
      eapply value_back; eauto.
    + rewrite (sc_store_fresh _ _ Hss). split; auto. apply sc_store_add; auto.
  - (* red_record_ref *)
    intros a l rf ns rf' ns' Hred IH r s Hsc Hss Hwf.
    destruct (sc_rec_ref_inv _ _ _ _ Hsc) as [r1 [? H1]]; subst.
    destruct (IH _ _ H1 Hss Hwf) as [r1' [s' [Hst [Hsc' Hss']]]].
    exists (rec_ref a l r1'), s'. split; auto.
    apply (step01_ctx _ _ red_record_comp red_record_comp (fun x => rec_ref a l x)); auto.
    intros. apply red_record_ref; auto.
Qed.

Lemma sim2_multi : forall f ns f' ns', redm f ns f' ns' -> value f' ->
  forall e s, e <e= f -> s <s= ns -> well_formed_store s ->
  exists e' s', redm e s e' s' /\ s' <s= ns' /\ e' <e= f' /\ value e'.
Proof.
  induction 1; intros Hv e0 s0 Hsc Hss Hwf; subst.
  - exists e0, s0. split; auto. split; auto. split; auto. eapply value_back; eauto.
  - destruct (proj1 sim2_both _ _ _ _ H _ _ Hsc Hss Hwf) as [e1 [s1 [Hst [Hsc1 Hss1]]]].
    assert (Hwf1 : well_formed_store s1).
    { destruct Hst as [[? ?] | Hst]; subst; auto. eapply red_wf_rhs; eauto. }
    destruct (IHredm Hv _ _ Hsc1 Hss1 Hwf1) as [e2 [s2 [Hr [? [? ?]]]]].
    exists e2, s2. split; auto.
    apply redm_trans with e1 s1; [apply step01_redm; auto | auto].
Qed.

(* ====================================================================== *)

(* ---------------------------------------------------------------------- *)
(** ** Peeling extra seals off the sealed term *)

Ltac peel_tac :=
  intros;
  match goal with H : _ <e= _ |- _ =>
    let n := fresh "n" in let g := fresh "g" in
    let Hsc := fresh "Hsc" in let Htop := fresh "Htop" in
    destruct (sealcomp_peel _ _ H) as [n [g [? [Hsc Htop]]]]; subst;
    inversion Hsc; subst;
    [ eauto 8
    | let Hx := fresh in destruct (Htop _ eq_refl) as [? [Hx _]]; discriminate Hx ]
  end.

Lemma peel_app : forall e1 e2 f, exp_app e1 e2 <e= f ->
  exists n g1 g2, f = seals n (exp_app g1 g2) /\ e1 <e= g1 /\ e2 <e= g2.
Proof. peel_tac. Qed.

Lemma peel_tapp : forall e1 T f, exp_tapp e1 T <e= f ->
  exists n g1, f = seals n (exp_tapp g1 T) /\ e1 <e= g1.
Proof. peel_tac. Qed.

Lemma peel_let : forall e1 e2 f, exp_let e1 e2 <e= f ->
  exists n g1 g2, f = seals n (exp_let g1 g2) /\ e1 <e= g1 /\ e2 <e= g2.
Proof. peel_tac. Qed.

Lemma peel_box : forall e1 f, exp_box e1 <e= f ->
  exists n g1, f = seals n (exp_box g1) /\ e1 <e= g1.
Proof. peel_tac. Qed.

Lemma peel_unbox : forall e1 f, exp_unbox e1 <e= f ->
  exists n g1, f = seals n (exp_unbox g1) /\ e1 <e= g1.
Proof. peel_tac. Qed.

Lemma peel_set_box : forall e1 e2 f, exp_set_box e1 e2 <e= f ->
  exists n g1 g2, f = seals n (exp_set_box g1 g2) /\ e1 <e= g1 /\ e2 <e= g2.
Proof. peel_tac. Qed.

Lemma peel_record : forall r f, exp_record r <e= f ->
  exists n rf, f = seals n (exp_record rf) /\ r <r= rf.
Proof. peel_tac. Qed.

Lemma peel_read : forall e1 a f, exp_record_read e1 a <e= f ->
  exists n g1, f = seals n (exp_record_read g1 a) /\ e1 <e= g1.
Proof. peel_tac. Qed.

Lemma peel_write : forall e1 a e2 f, exp_record_write e1 a e2 <e= f ->
  exists n g1 g2, f = seals n (exp_record_write g1 a g2) /\ e1 <e= g1 /\ e2 <e= g2.
Proof. peel_tac. Qed.

Lemma sc_rec_exp_inv_l : forall a e r rf, rec_exp a e r <r= rf ->
  exists f rf', rf = rec_exp a f rf' /\ e <e= f /\ r <r= rf'.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma sc_rec_ref_inv_l : forall a l r rf, rec_ref a l r <r= rf ->
  exists rf', rf = rec_ref a l rf' /\ r <r= rf'.
Proof. intros. inversion H; subst; eauto. Qed.

(* ---------------------------------------------------------------------- *)
(** ** Typing of subterms *)

Ltac ty_sub_tac :=
  intros;
  match goal with H : typing _ _ ?e _ |- _ =>
    let e0 := fresh "e" in let Heq := fresh "Heq" in
    remember e as e0 eqn:Heq; revert Heq;
    induction H; intros Heq; inversion Heq; subst; eauto
  end.

Lemma ty_seal : forall E R g T, typing E R (exp_seal g) T -> exists T', typing E R g T'.
Proof. intros. destruct (typing_seal_inv _ _ _ _ H) as [S [? _]]. eauto. Qed.

Lemma ty_seals : forall n E R g T, typing E R (seals n g) T -> exists T', typing E R g T'.
Proof.
  induction n; simpl; intros; eauto.
  destruct (ty_seal _ _ _ _ H) as [T' ?]. eauto.
Qed.

Lemma ty_app : forall E R e1 e2 T, typing E R (exp_app e1 e2) T ->
  (exists T1, typing E R e1 T1) /\ (exists T2, typing E R e2 T2).
Proof. ty_sub_tac. Qed.

Lemma ty_tapp : forall E R e1 V T, typing E R (exp_tapp e1 V) T ->
  exists T1, typing E R e1 T1.
Proof. ty_sub_tac. Qed.

Lemma ty_let : forall E R e1 e2 T, typing E R (exp_let e1 e2) T ->
  exists T1, typing E R e1 T1.
Proof. ty_sub_tac. Qed.

Lemma ty_box : forall E R e1 T, typing E R (exp_box e1) T ->
  exists T1, typing E R e1 T1.
Proof. ty_sub_tac. Qed.

Lemma ty_unbox : forall E R e1 T, typing E R (exp_unbox e1) T ->
  exists T1, typing E R e1 T1.
Proof. ty_sub_tac. Qed.

Lemma ty_set_box : forall E R e1 e2 T, typing E R (exp_set_box e1 e2) T ->
  (exists T1, typing E R e1 T1) /\ (exists T2, typing E R e2 T2).
Proof. ty_sub_tac. Qed.

Lemma ty_read : forall E R e1 a T, typing E R (exp_record_read e1 a) T ->
  exists T1, typing E R e1 T1.
Proof. ty_sub_tac. Qed.

Lemma ty_write : forall E R e1 a e2 T, typing E R (exp_record_write e1 a e2) T ->
  (exists T1, typing E R e1 T1) /\ (exists T2, typing E R e2 T2).
Proof. ty_sub_tac. Qed.

Lemma ty_rc_exp : forall E R a e r T, typing_record_comp E R (rec_exp a e r) T ->
  (exists T1, typing E R e T1) /\ (exists T2, typing_record_comp E R r T2).
Proof. intros. inversion H; subst; eauto. Qed.

Lemma ty_rc_ref : forall E R a l r T, typing_record_comp E R (rec_ref a l r) T ->
  exists T2, typing_record_comp E R r T2.
Proof. intros. inversion H; subst; eauto. Qed.

(* ---------------------------------------------------------------------- *)
(** ** Adding seals: every step of the unsealed term is simulated *)

Lemma concl_seals : forall n g ns e1 s1,
  (exists g1 ns1, redm g ns g1 ns1 /\ e1 <e= g1 /\ s1 <s= ns1) ->
  exists f1 ns1, redm (seals n g) ns f1 ns1 /\ e1 <e= f1 /\ s1 <s= ns1.
Proof.
  intros n g ns e1 s1 [g1 [ns1 [Hr [Hsc Hss]]]].
  exists (seals n g1), ns1. split. apply redm_seals; auto.
  split; auto. apply sealcomp_seals; auto.
Qed.


Lemma no_sealed_box_after : forall R g ns g' T,
  typing empty R g (typ_box T) -> typing_store empty R ns ->
  redm g ns g' ns -> forall l, g' = exp_seal (exp_ref l) -> False.
Proof.
  intros. subst.
  destruct (preservation_multi _ _ _ _ H1 _ _ H H0) as [R' [_ [Ht' _]]].
  eapply sealed_not_box; eauto.
Qed.

Lemma no_sealed_record_after : forall R g ns g' a T,
  typing empty R g (typ_record a T) -> typing_store empty R ns ->
  redm g ns g' ns -> forall r, g' = exp_seal (exp_record r) -> False.
Proof.
  intros. subst.
  destruct (preservation_multi _ _ _ _ H1 _ _ H H0) as [R' [_ [Ht' _]]].
  eapply sealed_not_record; eauto.
Qed.

Ltac exfwd :=
  match goal with |- expr ?g => match goal with H : ?x <e= g |- _ =>
    apply (expr_fwd x); [ first [ assumption | apply value_expr; assumption ] | assumption ] end end.

Ltac bdfwd :=
  match goal with |- body_e ?g => match goal with H : ?x <e= g |- _ =>
    apply (body_fwd x); assumption end end.

Ltac rcfwd :=
  match goal with |- record_comp ?g => match goal with H : ?x <r= g |- _ =>
    apply (record_comp_fwd x); assumption end end.

Lemma sim1_both :
  (forall e s e1 s1, red e s e1 s1 ->
     forall f ns R T, e <e= f -> s <s= ns ->
     typing empty R f T -> typing_store empty R ns ->
     exists f1 ns1, redm f ns f1 ns1 /\ e1 <e= f1 /\ s1 <s= ns1) /\
  (forall r s r1 s1, red_record_comp r s r1 s1 ->
     forall rf ns R T, r <r= rf -> s <s= ns ->
     typing_record_comp empty R rf T -> typing_store empty R ns ->
     exists rf1 ns1, redm (exp_record rf) ns (exp_record rf1) ns1 /\
       r1 <r= rf1 /\ s1 <s= ns1).
Proof.
  apply red_rec_mutind.
  - (* red_app_1 *)
    intros e1 s e1' s' e2 Hexp Hred IH f ns R Tf Hsc Hss Ht Hst.
    destruct (peel_app _ _ _ Hsc) as [n [g1 [g2 [? [H1 H2]]]]]; subst.
    apply concl_seals.
    destruct (ty_seals _ _ _ _ _ Ht) as [T' Ht'].
    destruct (ty_app _ _ _ _ _ Ht') as [[T1 Ht1] _].
    destruct (IH _ _ _ _ H1 Hss Ht1 Hst) as [g1' [ns' [Hr [Hsc' Hss']]]].
    exists (exp_app g1' g2), ns'. split; auto.
    apply (redm_ctx (fun x => exp_app x g2)); auto.
    intros. apply red_app_1; auto. exfwd.
  - (* red_app_2 *)
    intros e1 e2 s e2' s' Hv Hred IH f ns R Tf Hsc Hss Ht Hst.
    destruct (peel_app _ _ _ Hsc) as [n [g1 [g2 [? [H1 H2]]]]]; subst.
    apply concl_seals.
    destruct (ty_seals _ _ _ _ _ Ht) as [T' Ht'].
    destruct (ty_app _ _ _ _ _ Ht') as [_ [T2 Ht2]].
    destruct (value_lift _ _ ns Hv H1) as [g1v [Hr1 [Hv1 Hsc1]]].
    eapply typing_store_wf; eauto.
    destruct (IH _ _ _ _ H2 Hss Ht2 Hst) as [g2' [ns' [Hr [Hsc' Hss']]]].
    exists (exp_app g1v g2'), ns'. split; auto.
    apply redm_trans with (exp_app g1v g2) ns.
    + apply (redm_ctx (fun x => exp_app x g2)); auto.
      intros. apply red_app_1; auto. apply (expr_fwd e2); [eapply red_expr; eauto | auto].
    + apply (redm_ctx (fun x => exp_app g1v x)); auto.
      intros. apply red_app_2; auto.
  - (* red_tapp *)
    intros e1 e1' s s' V HV Hred IH f ns R Tf Hsc Hss Ht Hst.
    destruct (peel_tapp _ _ _ Hsc) as [n [g1 [? H1]]]; subst.
    apply concl_seals.
    destruct (ty_seals _ _ _ _ _ Ht) as [T' Ht'].
    destruct (ty_tapp _ _ _ _ _ Ht') as [T1 Ht1].
    destruct (IH _ _ _ _ H1 Hss Ht1 Hst) as [g1' [ns' [Hr [Hsc' Hss']]]].
    exists (exp_tapp g1' V), ns'. split; auto.
    apply (redm_ctx (fun x => exp_tapp x V)); auto.
    intros. apply red_tapp; auto.
  - (* red_abs *)
    intros T b s v2 Hwf Hexp Hv2 f ns R Tf Hsc Hss Ht Hst.
    assert (Hwfn : well_formed_store ns) by (eapply typing_store_wf; eauto).
    destruct (peel_app _ _ _ Hsc) as [n [g1 [g2 [? [H1 H2]]]]]; subst.
    apply concl_seals.
    destruct (value_lift _ _ ns (value_abs _ _ Hexp) H1 Hwfn) as [g1v [Hr1 [Hv1 Hsc1]]].
    destruct (value_abs_shape _ _ _ Hv1 Hsc1) as [b' [? Hb]]; subst.
    destruct (value_lift _ _ ns Hv2 H2 Hwfn) as [g2v [Hr2 [Hv2' Hsc2]]].
    exists (open_ee b' g2v), ns. split.
    + apply redm_trans with (exp_app (exp_abs T b') g2) ns.
      { apply (redm_ctx (fun x => exp_app x g2)); auto.
        intros. apply red_app_1; auto. exfwd. }
      apply redm_trans with (exp_app (exp_abs T b') g2v) ns.
      { apply (redm_ctx (fun x => exp_app (exp_abs T b') x)); auto.
        intros. apply red_app_2; auto. }
      apply redm_one. apply red_abs; auto.
    + split; auto. apply sealcomp_open_ee; auto.
  - (* red_tabs *)
    intros T1 b s T2 Hwf Hexp HT2 f ns R Tf Hsc Hss Ht Hst.
    assert (Hwfn : well_formed_store ns) by (eapply typing_store_wf; eauto).
    destruct (peel_tapp _ _ _ Hsc) as [n [g1 [? H1]]]; subst.
    apply concl_seals.
    destruct (value_lift _ _ ns (value_tabs _ _ Hexp) H1 Hwfn) as [g1v [Hr1 [Hv1 Hsc1]]].
    destruct (value_tabs_shape _ _ _ Hv1 Hsc1) as [b' [? Hb]]; subst.
    exists (open_te b' T2), ns. split.
    + apply redm_trans with (exp_tapp (exp_tabs T1 b') T2) ns.
      { apply (redm_ctx (fun x => exp_tapp x T2)); auto.
        intros. apply red_tapp; auto. }
      apply redm_one. apply red_tabs; auto.
    + split; auto. apply sealcomp_open_te; auto.
  - (* red_let_1 *)
    intros e1 e1' s s' e2 Hred IH Hbody f ns R Tf Hsc Hss Ht Hst.
    destruct (peel_let _ _ _ Hsc) as [n [g1 [g2 [? [H1 H2]]]]]; subst.
    apply concl_seals.
    destruct (ty_seals _ _ _ _ _ Ht) as [T' Ht'].
    destruct (ty_let _ _ _ _ _ Ht') as [T1 Ht1].
    destruct (IH _ _ _ _ H1 Hss Ht1 Hst) as [g1' [ns' [Hr [Hsc' Hss']]]].
    exists (exp_let g1' g2), ns'. split; auto.
    apply (redm_ctx (fun x => exp_let x g2)); auto.
    intros. apply red_let_1; auto. bdfwd.
  - (* red_let *)
    intros v1 e2 s Hwf Hv1 Hbody f ns R Tf Hsc Hss Ht Hst.
    assert (Hwfn : well_formed_store ns) by (eapply typing_store_wf; eauto).
    destruct (peel_let _ _ _ Hsc) as [n [g1 [g2 [? [H1 H2]]]]]; subst.
    apply concl_seals.
    destruct (value_lift _ _ ns Hv1 H1 Hwfn) as [g1v [Hr1 [Hv1' Hsc1]]].
    exists (open_ee g2 g1v), ns. split.
    + apply redm_trans with (exp_let g1v g2) ns.
      { apply (redm_ctx (fun x => exp_let x g2)); auto.
        intros. apply red_let_1; auto. bdfwd. }
      apply redm_one. apply red_let; auto. bdfwd.
    + split; auto. apply sealcomp_open_ee; auto.
  - (* red_box_1 *)
    intros e1 e1' s s' Hred IH f ns R Tf Hsc Hss Ht Hst.
    destruct (peel_box _ _ Hsc) as [n [g1 [? H1]]]; subst.
    apply concl_seals.
    destruct (ty_seals _ _ _ _ _ Ht) as [T' Ht'].
    destruct (ty_box _ _ _ _ Ht') as [T1 Ht1].
    destruct (IH _ _ _ _ H1 Hss Ht1 Hst) as [g1' [ns' [Hr [Hsc' Hss']]]].
    exists (exp_box g1'), ns'. split; auto.
    apply (redm_ctx exp_box); auto.
    intros. apply red_box_1; auto.
  - (* red_box_ref *)
    intros v1 l s Hwf Hv1 Hl f ns R Tf Hsc Hss Ht Hst; subst.
    assert (Hwfn : well_formed_store ns) by (eapply typing_store_wf; eauto).
    destruct (peel_box _ _ Hsc) as [n [g1 [? H1]]]; subst.
    apply concl_seals.
    destruct (value_lift _ _ ns Hv1 H1 Hwfn) as [g1v [Hr1 [Hv1' Hsc1]]].
    exists (exp_ref (fresh_label_for_store ns)),
           (LabelMapImpl.add (fresh_label_for_store ns) g1v ns). split.
    + apply redm_trans with (exp_box g1v) ns.
      { apply (redm_ctx exp_box); auto. intros. apply red_box_1; auto. }
      apply redm_one. apply red_box_ref; auto.
    + rewrite (sc_store_fresh _ _ Hss). split; auto. apply sc_store_add; auto.
  - (* red_unbox_1 *)
    intros e1 e1' s s' Hred IH f ns R Tf Hsc Hss Ht Hst.
    destruct (peel_unbox _ _ Hsc) as [n [g1 [? H1]]]; subst.
    apply concl_seals.
    destruct (ty_seals _ _ _ _ _ Ht) as [T' Ht'].
    destruct (ty_unbox _ _ _ _ Ht') as [T1 Ht1].
    destruct (IH _ _ _ _ H1 Hss Ht1 Hst) as [g1' [ns' [Hr [Hsc' Hss']]]].
    exists (exp_unbox g1'), ns'. split; auto.
    apply (redm_ctx exp_unbox); auto.
    intros. apply red_unbox_1; auto.
  - (* red_unbox_ref *)
    intros l v1 s Hwf Hv1 Hm f ns R Tf Hsc Hss Ht Hst.
    assert (Hwfn : well_formed_store ns) by (eapply typing_store_wf; eauto).
    destruct (peel_unbox _ _ Hsc) as [n [g1 [? H1]]]; subst.
    apply concl_seals.
    destruct (value_lift _ _ ns (value_ref l) H1 Hwfn) as [g1v [Hr1 [Hv1' Hsc1]]].
    destruct (sc_store_fwd _ _ _ _ Hss Hm) as [v1' [Hm' Hv']].
    assert (Hvv : value v1') by (eapply Hwfn; eauto).
    destruct (value_ref_shape _ _ Hv1' Hsc1); subst.
    + exists v1', ns. split; auto.
      apply redm_trans with (exp_unbox (exp_ref l)) ns.
      { apply (redm_ctx exp_unbox); auto. intros. apply red_unbox_1; auto. }
      apply redm_one. apply red_unbox_ref; auto.
    + exists (exp_seal v1'), ns. split; auto.
      apply redm_trans with (exp_unbox (exp_seal (exp_ref l))) ns.
      { apply (redm_ctx exp_unbox); auto. intros. apply red_unbox_1; auto. }
      apply redm_one. apply red_unbox_sealed_ref; auto.
  - (* red_unbox_sealed_ref *)
    intros l v1 s Hwf Hv1 Hm f ns R Tf Hsc Hss Ht Hst.
    assert (Hwfn : well_formed_store ns) by (eapply typing_store_wf; eauto).
    destruct (peel_unbox _ _ Hsc) as [n [g1 [? H1]]]; subst.
    apply concl_seals.
    destruct (value_lift _ _ ns (value_sealed_ref l) H1 Hwfn) as [g1v [Hr1 [Hv1' Hsc1]]].
    destruct (sc_store_fwd _ _ _ _ Hss Hm) as [v1' [Hm' Hv']].
    assert (Hvv : value v1') by (eapply Hwfn; eauto).
    rewrite (value_sref_shape _ _ Hv1' Hsc1) in Hr1.
    exists (exp_seal v1'), ns. split; auto.
    apply redm_trans with (exp_unbox (exp_seal (exp_ref l))) ns.
    { apply (redm_ctx exp_unbox); auto. intros. apply red_unbox_1; auto. }
    apply redm_one. apply red_unbox_sealed_ref; auto.
  - (* red_set_box_1 *)
    intros e1 s e1' s' e2 Hexp Hred IH f ns R Tf Hsc Hss Ht Hst.
    destruct (peel_set_box _ _ _ Hsc) as [n [g1 [g2 [? [H1 H2]]]]]; subst.
    apply concl_seals.
    destruct (ty_seals _ _ _ _ _ Ht) as [T' Ht'].
    destruct (ty_set_box _ _ _ _ _ Ht') as [[T1 Ht1] _].
    destruct (IH _ _ _ _ H1 Hss Ht1 Hst) as [g1' [ns' [Hr [Hsc' Hss']]]].
    exists (exp_set_box g1' g2), ns'. split; auto.
    apply (redm_ctx (fun x => exp_set_box x g2)); auto.
    intros. apply red_set_box_1; auto. exfwd.
  - (* red_set_box_2 *)
    intros v1 e2 s e2' s' Hv Hred IH f ns R Tf Hsc Hss Ht Hst.
    destruct (peel_set_box _ _ _ Hsc) as [n [g1 [g2 [? [H1 H2]]]]]; subst.
    apply concl_seals.
    destruct (ty_seals _ _ _ _ _ Ht) as [T' Ht'].
    destruct (ty_set_box _ _ _ _ _ Ht') as [_ [T2 Ht2]].
    destruct (value_lift _ _ ns Hv H1) as [g1v [Hr1 [Hv1 Hsc1]]].
    eapply typing_store_wf; eauto.
    destruct (IH _ _ _ _ H2 Hss Ht2 Hst) as [g2' [ns' [Hr [Hsc' Hss']]]].
    exists (exp_set_box g1v g2'), ns'. split; auto.
    apply redm_trans with (exp_set_box g1v g2) ns.
    + apply (redm_ctx (fun x => exp_set_box x g2)); auto.
      intros. apply red_set_box_1; auto. apply (expr_fwd e2); [eapply red_expr; eauto | auto].
    + apply (redm_ctx (fun x => exp_set_box g1v x)); auto.
      intros. apply red_set_box_2; auto.
  - (* red_set_box_ref *)
    intros l v1 v2 s Hwf Hv1 Hv2 Hm f ns R Tf Hsc Hss Ht Hst.
    assert (Hwfn : well_formed_store ns) by (eapply typing_store_wf; eauto).
    destruct (peel_set_box _ _ _ Hsc) as [n [g1 [g2 [? [H1 H2]]]]]; subst.
    apply concl_seals.
    destruct (ty_seals _ _ _ _ _ Ht) as [T' Ht'].
    destruct (typing_set_box_inv _ _ _ _ _ Ht') as [T1 Ht1].
    destruct (value_lift _ _ ns (value_ref l) H1 Hwfn) as [g1v [Hr1 [Hv1' Hsc1]]].
    destruct (value_lift _ _ ns Hv2 H2 Hwfn) as [g2v [Hr2 [Hv2' Hsc2]]].
    destruct (sc_store_fwd _ _ _ _ Hss Hm) as [v1' [Hm' Hv']].
    assert (Hvv : value v1') by (eapply Hwfn; eauto).
    destruct (value_ref_shape _ _ Hv1' Hsc1); subst.
    + exists v1', (LabelMapImpl.add l g2v ns). split.
      * apply redm_trans with (exp_set_box (exp_ref l) g2) ns.
        { apply (redm_ctx (fun x => exp_set_box x g2)); auto.
          intros. apply red_set_box_1; auto. exfwd. }
        apply redm_trans with (exp_set_box (exp_ref l) g2v) ns.
        { apply (redm_ctx (fun x => exp_set_box (exp_ref l) x)); auto.
          intros. apply red_set_box_2; auto. }
        apply redm_one. apply red_set_box_ref; auto.
      * split; auto. apply sc_store_add; auto.
    + exfalso. eapply no_sealed_box_after; eauto.
  - (* red_seal_1 *)
    intros e0 s e0' s' Hred IH f ns R Tf Hsc Hss Ht Hst.
    destruct (sealcomp_seal_peel _ _ Hsc) as [n [g0 [? H0]]]; subst.
    apply concl_seals.
    destruct (ty_seals _ _ _ _ _ Ht) as [T' Ht'].
    destruct (ty_seal _ _ _ _ Ht') as [T0 Ht0].
    destruct (IH _ _ _ _ H0 Hss Ht0 Hst) as [g0' [ns' [Hr [Hsc' Hss']]]].
    exists (exp_seal g0'), ns'. split; auto.
    apply (redm_ctx exp_seal); auto.
    intros. apply red_seal_1; auto.
  - (* red_seal_abs *)
    intros T b s Hwf Hexp f ns R Tf Hsc Hss Ht Hst.
    assert (Hwfn : well_formed_store ns) by (eapply typing_store_wf; eauto).
    destruct (value_lift _ _ ns (value_abs _ _ Hexp) (sealcomp_unseal _ _ Hsc) Hwfn)
      as [g [Hr [Hv Hsc']]].
    exists g, ns. auto.
  - (* red_seal_tabs *)
    intros T b s Hwf Hexp f ns R Tf Hsc Hss Ht Hst.
    assert (Hwfn : well_formed_store ns) by (eapply typing_store_wf; eauto).
    destruct (value_lift _ _ ns (value_tabs _ _ Hexp) (sealcomp_unseal _ _ Hsc) Hwfn)
      as [g [Hr [Hv Hsc']]].
    exists g, ns. auto.
  - (* red_seal_sealed_ref *)
    intros l s Hwf f ns R Tf Hsc Hss Ht Hst.
    assert (Hwfn : well_formed_store ns) by (eapply typing_store_wf; eauto).
    destruct (value_lift _ _ ns (value_sealed_ref l) (sealcomp_unseal _ _ Hsc) Hwfn)
      as [g [Hr [Hv Hsc']]].
    exists g, ns. auto.
  - (* red_seal_sealed_record *)
    intros r s Hwf Hvr f ns R Tf Hsc Hss Ht Hst.
    assert (Hwfn : well_formed_store ns) by (eapply typing_store_wf; eauto).
    destruct (value_lift _ _ ns (value_sealed_record r Hvr) (sealcomp_unseal _ _ Hsc) Hwfn)
      as [g [Hr [Hv Hsc']]].
    exists g, ns. auto.
  - (* red_record *)
    intros r s r' s' Hred IH f ns R Tf Hsc Hss Ht Hst.
    destruct (peel_record _ _ Hsc) as [n [rf [? H1]]]; subst.
    apply concl_seals.
    destruct (ty_seals _ _ _ _ _ Ht) as [T' Ht'].
    destruct (typing_record_inv _ _ _ _ Ht') as [S [Htr _]].
    destruct (IH _ _ _ _ H1 Hss Htr Hst) as [rf' [ns' [Hr [Hsc' Hss']]]].
    exists (exp_record rf'), ns'. auto.
  - (* red_record_read_1 *)
    intros a e1 e1' s s' Hred IH f ns R Tf Hsc Hss Ht Hst.
    destruct (peel_read _ _ _ Hsc) as [n [g1 [? H1]]]; subst.
    apply concl_seals.
    destruct (ty_seals _ _ _ _ _ Ht) as [T' Ht'].
    destruct (ty_read _ _ _ _ _ Ht') as [T1 Ht1].
    destruct (IH _ _ _ _ H1 Hss Ht1 Hst) as [g1' [ns' [Hr [Hsc' Hss']]]].
    exists (exp_record_read g1' a), ns'. split; auto.
    apply (redm_ctx (fun x => exp_record_read x a)); auto.
    intros. apply red_record_read_1; auto.
  - (* red_record_read_ref *)
    intros r a l v1 s Hwf Hvr Hlk Hv1 Hm f ns R Tf Hsc Hss Ht Hst.
    assert (Hwfn : well_formed_store ns) by (eapply typing_store_wf; eauto).
    destruct (peel_read _ _ _ Hsc) as [n [g1 [? H1]]]; subst.
    apply concl_seals.
    destruct (value_lift _ _ ns (value_record r Hvr) H1 Hwfn) as [g1v [Hr1 [Hv1' Hsc1]]].
    destruct (sc_store_fwd _ _ _ _ Hss Hm) as [v1' [Hm' Hv']].
    assert (Hvv : value v1') by (eapply Hwfn; eauto).
    destruct (value_rec_shape _ _ Hv1' Hsc1) as [r' [[? | ?] Hr']]; subst.
    + exists v1', ns. split; auto.
      apply redm_trans with (exp_record_read (exp_record r') a) ns.
      { apply (redm_ctx (fun x => exp_record_read x a)); auto.
        intros. apply red_record_read_1; auto. }
      apply redm_one. apply red_record_read_ref with (l := l); auto.
      eapply vrc_fwd; eauto. rewrite <- (lookup_sc a _ _ Hr'). auto.
    + exists (exp_seal v1'), ns. split; auto.
      apply redm_trans with (exp_record_read (exp_seal (exp_record r')) a) ns.
      { apply (redm_ctx (fun x => exp_record_read x a)); auto.
        intros. apply red_record_read_1; auto. }
      apply redm_one. apply red_sealed_record_read_ref with (l := l); auto.
      eapply vrc_fwd; eauto. rewrite <- (lookup_sc a _ _ Hr'). auto.
  - (* red_sealed_record_read_ref *)
    intros r a l v1 s Hwf Hvr Hlk Hv1 Hm f ns R Tf Hsc Hss Ht Hst.
    assert (Hwfn : well_formed_store ns) by (eapply typing_store_wf; eauto).
    destruct (peel_read _ _ _ Hsc) as [n [g1 [? H1]]]; subst.
    apply concl_seals.
    destruct (value_lift _ _ ns (value_sealed_record r Hvr) H1 Hwfn)
      as [g1v [Hr1 [Hv1' Hsc1]]].
    destruct (sc_store_fwd _ _ _ _ Hss Hm) as [v1' [Hm' Hv']].
    assert (Hvv : value v1') by (eapply Hwfn; eauto).
    destruct (value_srec_shape _ _ Hv1' Hsc1) as [r' [? Hr']]; subst.
    exists (exp_seal v1'), ns. split; auto.
    apply redm_trans with (exp_record_read (exp_seal (exp_record r')) a) ns.
    { apply (redm_ctx (fun x => exp_record_read x a)); auto.
      intros. apply red_record_read_1; auto. }
    apply redm_one. apply red_sealed_record_read_ref with (l := l); auto.
    eapply vrc_fwd; eauto. rewrite <- (lookup_sc a _ _ Hr'). auto.
  - (* red_record_write_1 *)
    intros a e1 s e1' s' e2 Hexp Hred IH f ns R Tf Hsc Hss Ht Hst.
    destruct (peel_write _ _ _ _ Hsc) as [n [g1 [g2 [? [H1 H2]]]]]; subst.
    apply concl_seals.
    destruct (ty_seals _ _ _ _ _ Ht) as [T' Ht'].
    destruct (ty_write _ _ _ _ _ _ Ht') as [[T1 Ht1] _].
    destruct (IH _ _ _ _ H1 Hss Ht1 Hst) as [g1' [ns' [Hr [Hsc' Hss']]]].
    exists (exp_record_write g1' a g2), ns'. split; auto.
    apply (redm_ctx (fun x => exp_record_write x a g2)); auto.
    intros. apply red_record_write_1; auto. exfwd.
  - (* red_record_write_2 *)
    intros a v1 e2 s e2' s' Hv Hred IH f ns R Tf Hsc Hss Ht Hst.
    destruct (peel_write _ _ _ _ Hsc) as [n [g1 [g2 [? [H1 H2]]]]]; subst.
    apply concl_seals.
    destruct (ty_seals _ _ _ _ _ Ht) as [T' Ht'].
    destruct (ty_write _ _ _ _ _ _ Ht') as [_ [T2 Ht2]].
    destruct (value_lift _ _ ns Hv H1) as [g1v [Hr1 [Hv1 Hsc1]]].
    eapply typing_store_wf; eauto.
    destruct (IH _ _ _ _ H2 Hss Ht2 Hst) as [g2' [ns' [Hr [Hsc' Hss']]]].
    exists (exp_record_write g1v a g2'), ns'. split; auto.
    apply redm_trans with (exp_record_write g1v a g2) ns.
    + apply (redm_ctx (fun x => exp_record_write x a g2)); auto.
      intros. apply red_record_write_1; auto.
      apply (expr_fwd e2); [eapply red_expr; eauto | auto].
    + apply (redm_ctx (fun x => exp_record_write g1v a x)); auto.
      intros. apply red_record_write_2; auto.
  - (* red_record_write_ref *)
    intros a l r v1 v2 s Hwf Hvr Hlk Hv1 Hv2 Hm f ns R Tf Hsc Hss Ht Hst.
    assert (Hwfn : well_formed_store ns) by (eapply typing_store_wf; eauto).
    destruct (peel_write _ _ _ _ Hsc) as [n [g1 [g2 [? [H1 H2]]]]]; subst.
    apply concl_seals.
    destruct (ty_seals _ _ _ _ _ Ht) as [T' Ht'].
    destruct (typing_record_write_inv _ _ _ _ _ _ Ht') as [T1 Ht1].
    destruct (value_lift _ _ ns (value_record r Hvr) H1 Hwfn) as [g1v [Hr1 [Hv1' Hsc1]]].
    destruct (value_lift _ _ ns Hv2 H2 Hwfn) as [g2v [Hr2 [Hv2' Hsc2]]].
    destruct (sc_store_fwd _ _ _ _ Hss Hm) as [v1' [Hm' Hv']].
    assert (Hvv : value v1') by (eapply Hwfn; eauto).
    destruct (value_rec_shape _ _ Hv1' Hsc1) as [r' [[? | ?] Hr']]; subst.
    + exists v1', (LabelMapImpl.add l g2v ns). split.
      * apply redm_trans with (exp_record_write (exp_record r') a g2) ns.
        { apply (redm_ctx (fun x => exp_record_write x a g2)); auto.
          intros. apply red_record_write_1; auto. exfwd. }
        apply redm_trans with (exp_record_write (exp_record r') a g2v) ns.
        { apply (redm_ctx (fun x => exp_record_write (exp_record r') a x)); auto.
          intros. apply red_record_write_2; auto.
        }
        apply redm_one. apply red_record_write_ref with (l := l) (r := r'); auto.
        eapply vrc_fwd; eauto. rewrite <- (lookup_sc a _ _ Hr'). auto.
      * split; auto. apply sc_store_add; auto.
    + exfalso. eapply no_sealed_record_after; eauto.
  - (* red_record_exp_1 *)
    intros a e1 s e1' s' r1 Hrc Hred IH rf ns R Tf Hsc Hss Ht Hst.
    destruct (sc_rec_exp_inv_l _ _ _ _ Hsc) as [f1 [rf1 [? [H1 H2]]]]; subst.
    destruct (ty_rc_exp _ _ _ _ _ _ Ht) as [[T1 Ht1] _].
    destruct (IH _ _ _ _ H1 Hss Ht1 Hst) as [f1' [ns' [Hr [Hsc' Hss']]]].
    exists (rec_exp a f1' rf1), ns'. split; auto.
    apply (redm_ctx (fun x => exp_record (rec_exp a x rf1))); auto.
    intros. apply red_record. apply red_record_exp_1; auto.
    rcfwd.
  - (* red_record_exp_2 *)
    intros a v r1 s l Hwf Hrc Hv Hl rf ns R Tf Hsc Hss Ht Hst; subst.
    assert (Hwfn : well_formed_store ns) by (eapply typing_store_wf; eauto).
    destruct (sc_rec_exp_inv_l _ _ _ _ Hsc) as [f1 [rf1 [? [H1 H2]]]]; subst.
    destruct (value_lift _ _ ns Hv H1 Hwfn) as [f1v [Hr1 [Hv1 Hsc1]]].
    exists (rec_ref a (fresh_label_for_store ns) rf1),
           (LabelMapImpl.add (fresh_label_for_store ns) f1v ns). split.
    + apply redm_trans with (exp_record (rec_exp a f1v rf1)) ns.
      { apply (redm_ctx (fun x => exp_record (rec_exp a x rf1))); auto.
        intros. apply red_record. apply red_record_exp_1; auto.
        rcfwd. }
      apply redm_one. apply red_record. apply red_record_exp_2; auto.
      rcfwd.
    + rewrite (sc_store_fresh _ _ Hss). split; auto. apply sc_store_add; auto.
  - (* red_record_ref *)
    intros a l r1 s r1' s' Hred IH rf ns R Tf Hsc Hss Ht Hst.
    destruct (sc_rec_ref_inv_l _ _ _ _ Hsc) as [rf1 [? H1]]; subst.
    destruct (ty_rc_ref _ _ _ _ _ _ Ht) as [T1 Ht1].
    destruct (IH _ _ _ _ H1 Hss Ht1 Hst) as [rf1' [ns' [Hr [Hsc' Hss']]]].
    exists (rec_ref a l rf1'), ns'. split; auto.
    eapply redm_record_ref; eauto.
Qed.

Lemma sim1_multi : forall e s e' s', redm e s e' s' -> value e' ->
  forall f ns R T, e <e= f -> s <s= ns ->
  typing empty R f T -> typing_store empty R ns ->
  exists f' ns', e' <e= f' /\ s' <s= ns' /\ value f' /\ redm f ns f' ns'.
Proof.
  induction 1; intros Hv f ns R T Hsc Hss Ht Hst; subst.
  - destruct (value_lift _ _ ns Hv Hsc) as [g [Hr [Hvg Hscg]]].
    eapply typing_store_wf; eauto.
    exists g, ns. auto.
  - destruct (proj1 sim1_both _ _ _ _ H _ _ _ _ Hsc Hss Ht Hst)
      as [f1 [ns1 [Hr1 [Hsc1 Hss1]]]].
    destruct (preservation_multi _ _ _ _ Hr1 _ _ Ht Hst) as [R1 [_ [Ht1 Hst1]]].
    destruct (IHredm Hv _ _ _ _ Hsc1 Hss1 Ht1 Hst1) as [f2 [ns2 [? [? [? ?]]]]].
    exists f2, ns2. split; auto. split; auto. split; auto.
    eapply redm_trans; eauto.
Qed.

(* ====================================================================== *)
(** * Target theorems *)

Theorem safety_value_multistep : forall e s e' s' f ns R T,
  sealcomp_store s ns ->
  sealcomp e f ->
  redm e s e' s' ->
  value e' ->
  typing_store empty R ns ->
  typing empty R f T ->
  exists f' ns', sealcomp e' f' /\ sealcomp_store s' ns' /\ value f' /\ redm f ns f' ns'.
Proof.
  intros e s e' s' f ns R T Hss Hsc Hred Hv Hst Ht.
  eapply sim1_multi; eauto.
Qed.

Theorem safety_value_multistep' : forall e s f ns f' ns',
  expr f ->
  expr e ->
  well_formed_store s ->
  sealcomp_store s ns ->
  sealcomp e f ->
  redm f ns f' ns' ->
  value f' ->
  (exists e' s', redm e s e' s' /\ sealcomp_store s' ns' /\ sealcomp e' f' /\ value e').
Proof.
  intros e s f ns f' ns' Hf He Hwf Hss Hsc Hred Hv.
  eapply sim2_multi; eauto.
Qed.
