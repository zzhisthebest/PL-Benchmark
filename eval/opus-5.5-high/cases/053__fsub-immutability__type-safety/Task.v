From Fsub Require Import Fm_Definitions.

(* ********************************************************************** *)
(** * Free variables and substitution *)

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
  | exp_ref _ => {}
  | exp_seal e => fv_te e
  | exp_record r => fv_tr r
  | exp_record_read e _ => fv_te e
  | exp_record_write e1 _ e2 => (fv_te e1) `union` (fv_te e2)
  end
with fv_tr (r : rec_comp) {struct r} : atoms :=
  match r with
  | rec_empty => {}
  | rec_exp _ e r => (fv_te e) `union` (fv_tr r)
  | rec_ref _ _ r => fv_tr r
  end.

Fixpoint fv_ee (e : exp) {struct e} : atoms :=
  match e with
  | exp_bvar i => {}
  | exp_fvar x => {{ x }}
  | exp_abs V e1 => fv_ee e1
  | exp_app e1 e2 => (fv_ee e1) `union` (fv_ee e2)
  | exp_tabs V e1 => fv_ee e1
  | exp_tapp e1 V => fv_ee e1
  | exp_let e1 e2 => (fv_ee e1) `union` (fv_ee e2)
  | exp_box e => fv_ee e
  | exp_unbox e => fv_ee e
  | exp_set_box e1 e2 => (fv_ee e1) `union` (fv_ee e2)
  | exp_ref _ => {}
  | exp_seal e => fv_ee e
  | exp_record r => fv_er r
  | exp_record_read e _ => fv_ee e
  | exp_record_write e1 _ e2 => (fv_ee e1) `union` (fv_ee e2)
  end
with fv_er (r : rec_comp) {struct r} : atoms :=
  match r with
  | rec_empty => {}
  | rec_exp _ e r => (fv_ee e) `union` (fv_er r)
  | rec_ref _ _ r => fv_er r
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
  | exp_record r => exp_record (subst_tr Z U r)
  | exp_record_read e a => exp_record_read (subst_te Z U e) a
  | exp_record_write e1 a e2 => exp_record_write (subst_te Z U e1) a (subst_te Z U e2)
  end
with subst_tr (Z : atom) (U : typ) (r : rec_comp) {struct r} : rec_comp :=
  match r with
  | rec_empty => rec_empty
  | rec_exp a e r => rec_exp a (subst_te Z U e) (subst_tr Z U r)
  | rec_ref a l r => rec_ref a l (subst_tr Z U r)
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
  | exp_record r => exp_record (subst_er z u r)
  | exp_record_read e a => exp_record_read (subst_ee z u e) a
  | exp_record_write e1 a e2 => exp_record_write (subst_ee z u e1) a (subst_ee z u e2)
  end
with subst_er (z : atom) (u : exp) (r : rec_comp) {struct r} : rec_comp :=
  match r with
  | rec_empty => rec_empty
  | rec_exp a e r => rec_exp a (subst_ee z u e) (subst_er z u r)
  | rec_ref a l r => rec_ref a l (subst_er z u r)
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
  let G := gather_atoms_with (fun x : rec_comp => fv_tr x) in
  let H := gather_atoms_with (fun x : rec_comp => fv_er x) in
  constr:(A `union` B `union` C `union` D `union` E `union` F `union` G `union` H).

Scheme exp_mut := Induction for exp Sort Prop
  with rec_comp_mut := Induction for rec_comp Sort Prop.
Combined Scheme exp_rec_comp_mut from exp_mut, rec_comp_mut.

Scheme expr_mut := Induction for expr Sort Prop
  with record_comp_mut := Induction for record_comp Sort Prop.
Combined Scheme expr_record_comp_mut from expr_mut, record_comp_mut.

Scheme typing_mut := Induction for typing Sort Prop
  with typing_record_comp_mut := Induction for typing_record_comp Sort Prop.
Combined Scheme typing_typing_record_comp_mut from typing_mut, typing_record_comp_mut.

(* ********************************************************************** *)
(** * Properties of opening and substitution on types *)

Lemma open_tt_rec_type_aux : forall T j V i U,
  i <> j ->
  open_tt_rec j V T = open_tt_rec i U (open_tt_rec j V T) ->
  T = open_tt_rec i U T.
Proof.
  induction T; intros j V i U Neq H; simpl in *; inversion H; f_equal; eauto.
  destruct (j == n); destruct (i == n); subst; simpl in *; try congruence.
  destruct (n == n); congruence.
Qed.

Lemma open_tt_rec_type : forall T U k,
  type T ->
  T = open_tt_rec k U T.
Proof.
  intros T U k Htyp. revert k.
  induction Htyp; intros k; simpl; f_equal; auto.
  unfold open_tt in *.
  pick fresh X.
  apply (open_tt_rec_type_aux T2 0 (typ_fvar X)); auto.
Qed.

Lemma subst_tt_fresh : forall Z U T,
   Z `notin` fv_tt T ->
   T = subst_tt Z U T.
Proof.
  induction T; simpl; intro H; f_equal; auto.
  destruct (a == Z); subst; auto. fsetdec.
Qed.

Lemma subst_tt_open_tt_rec : forall T1 T2 X P k,
  type P ->
  subst_tt X P (open_tt_rec k T2 T1) =
    open_tt_rec k (subst_tt X P T2) (subst_tt X P T1).
Proof.
  intros T1 T2 X P k WP. revert k.
  induction T1; intros k; simpl; f_equal; auto.
  destruct (k == n); subst; auto.
  destruct (a == X); subst; auto.
  apply open_tt_rec_type; auto.
Qed.

Lemma subst_tt_open_tt : forall T1 T2 (X:atom) P,
  type P ->
  subst_tt X P (open_tt T1 T2) = open_tt (subst_tt X P T1) (subst_tt X P T2).
Proof.
  intros. unfold open_tt. apply subst_tt_open_tt_rec; auto.
Qed.

Lemma subst_tt_open_tt_var : forall (X Y:atom) P T,
  Y <> X ->
  type P ->
  open_tt (subst_tt X P T) Y = subst_tt X P (open_tt T Y).
Proof.
  intros X Y P T Neq Wu.
  rewrite subst_tt_open_tt; auto.
  simpl. destruct (Y == X); subst; congruence.
Qed.

Lemma subst_tt_intro_rec : forall X T2 U k,
  X `notin` fv_tt T2 ->
  open_tt_rec k U T2 = subst_tt X U (open_tt_rec k (typ_fvar X) T2).
Proof.
  induction T2; intros U k Fr; simpl in *; f_equal; auto.
  destruct (k == n); simpl; auto. destruct (X == X); congruence.
  destruct (a == X); subst; auto. fsetdec.
Qed.

Lemma subst_tt_intro : forall X T2 U,
  X `notin` fv_tt T2 ->
  open_tt T2 U = subst_tt X U (open_tt T2 X).
Proof.
  intros. unfold open_tt. apply subst_tt_intro_rec; auto.
Qed.

(* ********************************************************************** *)
(** * Properties of opening and substitution on expressions *)

Ltac inj_all :=
  repeat match goal with
  | H : ?f _ = ?f _ |- _ => injection H; clear H; intros
  | H : ?f _ _ = ?f _ _ |- _ => injection H; clear H; intros
  | H : ?f _ _ _ = ?f _ _ _ |- _ => injection H; clear H; intros
  end.

Lemma open_te_rec_expr_aux :
  (forall e j u i P,
    open_ee_rec j u e = open_te_rec i P (open_ee_rec j u e) ->
    e = open_te_rec i P e) /\
  (forall r j u i P,
    open_ee_record_rec j u r = open_te_record_rec i P (open_ee_record_rec j u r) ->
    r = open_te_record_rec i P r).
Proof.
  apply exp_rec_comp_mut; intros; simpl in *; inj_all; f_equal; eauto.
Qed.

Lemma open_te_rec_type_aux :
  (forall e j Q i P, i <> j ->
    open_te_rec j Q e = open_te_rec i P (open_te_rec j Q e) ->
    e = open_te_rec i P e) /\
  (forall r j Q i P, i <> j ->
    open_te_record_rec j Q r = open_te_record_rec i P (open_te_record_rec j Q r) ->
    r = open_te_record_rec i P r).
Proof.
  apply exp_rec_comp_mut; intros; simpl in *; inj_all; f_equal; eauto;
    eapply open_tt_rec_type_aux; eauto.
Qed.

Lemma open_te_rec_expr :
  (forall e, expr e -> forall U k, e = open_te_rec k U e) /\
  (forall r, record_comp r -> forall U k, r = open_te_record_rec k U r).
Proof.
  apply expr_record_comp_mut; intros; simpl; f_equal; auto using open_tt_rec_type.
  - pick fresh x. eapply (proj1 open_te_rec_expr_aux). apply H; auto.
  - pick fresh X. eapply (proj1 open_te_rec_type_aux) with (j := 0) (Q := typ_fvar X); auto.
    apply H; auto.
  - pick fresh x. eapply (proj1 open_te_rec_expr_aux). apply H0; auto.
Qed.

Lemma open_ee_rec_expr_aux :
  (forall e j v u i, i <> j ->
    open_ee_rec j v e = open_ee_rec i u (open_ee_rec j v e) ->
    e = open_ee_rec i u e) /\
  (forall r j v u i, i <> j ->
    open_ee_record_rec j v r = open_ee_record_rec i u (open_ee_record_rec j v r) ->
    r = open_ee_record_rec i u r).
Proof.
  apply exp_rec_comp_mut; intros; simpl in *; inj_all; f_equal; eauto.
  destruct (j == n); destruct (i == n); subst; simpl in *; try congruence.
  destruct (n == n); congruence.
Qed.

Lemma open_ee_rec_type_aux :
  (forall e j V u i,
    open_te_rec j V e = open_ee_rec i u (open_te_rec j V e) ->
    e = open_ee_rec i u e) /\
  (forall r j V u i,
    open_te_record_rec j V r = open_ee_record_rec i u (open_te_record_rec j V r) ->
    r = open_ee_record_rec i u r).
Proof.
  apply exp_rec_comp_mut; intros; simpl in *; inj_all; f_equal; eauto.
Qed.

Lemma open_ee_rec_expr :
  (forall e, expr e -> forall u k, e = open_ee_rec k u e) /\
  (forall r, record_comp r -> forall u k, r = open_ee_record_rec k u r).
Proof.
  apply expr_record_comp_mut; intros; simpl; f_equal; auto.
  - pick fresh x. eapply (proj1 open_ee_rec_expr_aux) with (j := 0) (v := exp_fvar x); auto.
    apply H; auto.
  - pick fresh X. eapply (proj1 open_ee_rec_type_aux) with (j := 0) (V := typ_fvar X).
    apply H; auto.
  - pick fresh x. eapply (proj1 open_ee_rec_expr_aux) with (j := 0) (v := exp_fvar x); auto.
    apply H0; auto.
Qed.

Lemma subst_te_fresh :
  (forall e X U, X `notin` fv_te e -> e = subst_te X U e) /\
  (forall r X U, X `notin` fv_tr r -> r = subst_tr X U r).
Proof.
  apply exp_rec_comp_mut; intros; simpl in *; f_equal; auto using subst_tt_fresh.
Qed.

Lemma subst_te_open_te_rec :
  (forall e T X U k, type U ->
    subst_te X U (open_te_rec k T e) =
      open_te_rec k (subst_tt X U T) (subst_te X U e)) /\
  (forall r T X U k, type U ->
    subst_tr X U (open_te_record_rec k T r) =
      open_te_record_rec k (subst_tt X U T) (subst_tr X U r)).
Proof.
  apply exp_rec_comp_mut; intros; simpl; f_equal; auto using subst_tt_open_tt_rec.
Qed.

Lemma subst_te_open_te : forall e T X U,
  type U ->
  subst_te X U (open_te e T) = open_te (subst_te X U e) (subst_tt X U T).
Proof.
  intros. unfold open_te. apply subst_te_open_te_rec; auto.
Qed.

Lemma subst_te_open_te_var : forall (X Y:atom) U e,
  Y <> X ->
  type U ->
  open_te (subst_te X U e) Y = subst_te X U (open_te e Y).
Proof.
  intros X Y U e Neq WU.
  rewrite subst_te_open_te; auto.
  simpl. destruct (Y == X); subst; congruence.
Qed.

Lemma subst_te_intro_rec :
  (forall e X U k, X `notin` fv_te e ->
    open_te_rec k U e = subst_te X U (open_te_rec k (typ_fvar X) e)) /\
  (forall r X U k, X `notin` fv_tr r ->
    open_te_record_rec k U r = subst_tr X U (open_te_record_rec k (typ_fvar X) r)).
Proof.
  apply exp_rec_comp_mut; intros; simpl in *; f_equal; auto using subst_tt_intro_rec.
Qed.

Lemma subst_te_intro : forall X e U,
  X `notin` fv_te e ->
  open_te e U = subst_te X U (open_te e X).
Proof.
  intros. unfold open_te. apply subst_te_intro_rec; auto.
Qed.

Lemma subst_ee_fresh :
  (forall e x u, x `notin` fv_ee e -> e = subst_ee x u e) /\
  (forall r x u, x `notin` fv_er r -> r = subst_er x u r).
Proof.
  apply exp_rec_comp_mut; intros; simpl in *; f_equal; auto.
  destruct (a == x); subst; auto. fsetdec.
Qed.

Lemma subst_ee_open_ee_rec :
  (forall e1 e2 x u k, expr u ->
    subst_ee x u (open_ee_rec k e2 e1) =
      open_ee_rec k (subst_ee x u e2) (subst_ee x u e1)) /\
  (forall r e2 x u k, expr u ->
    subst_er x u (open_ee_record_rec k e2 r) =
      open_ee_record_rec k (subst_ee x u e2) (subst_er x u r)).
Proof.
  apply exp_rec_comp_mut; intros; simpl; f_equal; auto.
  - destruct (k == n); subst; auto.
  - destruct (a == x); subst; auto. apply (proj1 open_ee_rec_expr); auto.
Qed.

Lemma subst_ee_open_ee : forall e1 e2 x u,
  expr u ->
  subst_ee x u (open_ee e1 e2) =
    open_ee (subst_ee x u e1) (subst_ee x u e2).
Proof.
  intros. unfold open_ee. apply subst_ee_open_ee_rec; auto.
Qed.

Lemma subst_ee_open_ee_var : forall (x y:atom) u e,
  y <> x ->
  expr u ->
  open_ee (subst_ee x u e) y = subst_ee x u (open_ee e y).
Proof.
  intros x y u e Neq Wu.
  rewrite subst_ee_open_ee; auto.
  simpl. destruct (y == x); subst; congruence.
Qed.

Lemma subst_te_open_ee_rec :
  (forall e1 e2 Z P k,
    subst_te Z P (open_ee_rec k e2 e1) =
      open_ee_rec k (subst_te Z P e2) (subst_te Z P e1)) /\
  (forall r e2 Z P k,
    subst_tr Z P (open_ee_record_rec k e2 r) =
      open_ee_record_rec k (subst_te Z P e2) (subst_tr Z P r)).
Proof.
  apply exp_rec_comp_mut; intros; simpl; f_equal; auto.
  destruct (k == n); subst; auto.
Qed.

Lemma subst_te_open_ee_var : forall Z (x:atom) P e,
  open_ee (subst_te Z P e) x = subst_te Z P (open_ee e x).
Proof.
  intros. unfold open_ee. rewrite (proj1 subst_te_open_ee_rec); auto.
Qed.

Lemma subst_ee_open_te_rec :
  (forall e P z u k, expr u ->
    subst_ee z u (open_te_rec k P e) = open_te_rec k P (subst_ee z u e)) /\
  (forall r P z u k, expr u ->
    subst_er z u (open_te_record_rec k P r) = open_te_record_rec k P (subst_er z u r)).
Proof.
  apply exp_rec_comp_mut; intros; simpl; f_equal; auto.
  destruct (a == z); subst; auto. apply (proj1 open_te_rec_expr); auto.
Qed.

Lemma subst_ee_open_te_var : forall z (X:atom) u e,
  expr u ->
  open_te (subst_ee z u e) X = subst_ee z u (open_te e X).
Proof.
  intros. unfold open_te. rewrite (proj1 subst_ee_open_te_rec); auto.
Qed.

Lemma subst_ee_intro_rec :
  (forall e x u k, x `notin` fv_ee e ->
    open_ee_rec k u e = subst_ee x u (open_ee_rec k (exp_fvar x) e)) /\
  (forall r x u k, x `notin` fv_er r ->
    open_ee_record_rec k u r = subst_er x u (open_ee_record_rec k (exp_fvar x) r)).
Proof.
  apply exp_rec_comp_mut; intros; simpl in *; f_equal; auto.
  - destruct (k == n); simpl; auto. destruct (x == x); congruence.
  - destruct (a == x); subst; auto. fsetdec.
Qed.

Lemma subst_ee_intro : forall x e u,
  x `notin` fv_ee e ->
  open_ee e u = subst_ee x u (open_ee e x).
Proof.
  intros. unfold open_ee. apply subst_ee_intro_rec; auto.
Qed.

Notation nf := normal_form_typing.
Notation merge := merge_mutability.

Local Arguments normal_form_typing T : simpl nomatch.
Local Arguments merge_mutability T m : simpl nomatch.

Ltac destr_eq := repeat match goal with |- context [?x == ?y] => destruct (x == y) end.

#[export] Hint Constructors type wf_typ wf_env wf_sig expr record_comp value value_record_comp : core.

Lemma binds_mid_inv : forall (A : Type) x (b : A) F y c E,
  binds x b (F ++ y ~ c ++ E) -> binds x b F \/ (x = y /\ b = c) \/ binds x b E.
Proof.
  unfold binds. intros. apply in_app_or in H. destruct H as [H|H]; auto.
  simpl in H. destruct H as [H|H]; [inversion H; auto | auto].
Qed.

Lemma binds_mid_l : forall (A : Type) x (b : A) F G E,
  binds x b F -> binds x b (F ++ G ++ E).
Proof. unfold binds. intros. apply in_or_app. auto. Qed.

Lemma binds_mid_r : forall (A : Type) x (b : A) F G E,
  binds x b E -> binds x b (F ++ G ++ E).
Proof. unfold binds. intros. apply in_or_app. right. apply in_or_app. auto. Qed.

Lemma binds_mid_m : forall (A : Type) x (b : A) F E,
  binds x b (F ++ x ~ b ++ E).
Proof. unfold binds. intros. apply in_or_app. right. simpl. auto. Qed.

Lemma binds_app_l : forall (A : Type) x (b : A) F E,
  binds x b F -> binds x b (F ++ E).
Proof. unfold binds. intros. apply in_or_app. auto. Qed.

Lemma binds_app_r : forall (A : Type) x (b : A) F E,
  binds x b E -> binds x b (F ++ E).
Proof. unfold binds. intros. apply in_or_app. auto. Qed.

#[export] Hint Resolve binds_mid_l binds_mid_r binds_mid_m binds_app_l binds_app_r : core.

(* ********************************************************************** *)
(** * Well-formedness *)

Lemma type_from_wf_typ : forall E T,
  wf_typ E T -> type T.
Proof.
  intros E T H; induction H; eauto.
Qed.

Lemma wf_typ_weakening : forall T E F G,
  wf_typ (G ++ E) T ->
  uniq (G ++ F ++ E) ->
  wf_typ (G ++ F ++ E) T.
Proof.
  intros T E F G Hwf Hk.
  remember (G ++ E) as F'. generalize dependent G.
  induction Hwf; intros G Hok Heq; subst; eauto.
  - pick fresh Y and apply wf_typ_all; auto.
    rewrite <- app_assoc. apply H0; auto.
    simpl_env. apply uniq_push; auto.
Qed.

Lemma wf_typ_weaken_head : forall T E F,
  wf_typ E T ->
  uniq (F ++ E) ->
  wf_typ (F ++ E) T.
Proof.
  intros. rewrite_env (nil ++ F ++ E). apply wf_typ_weakening; auto.
Qed.

Lemma wf_typ_narrowing : forall V U T E F X,
  wf_typ (F ++ X ~ bind_sub V ++ E) T ->
  wf_typ (F ++ X ~ bind_sub U ++ E) T.
Proof.
  intros V U T E F X Hwf.
  remember (F ++ X ~ bind_sub V ++ E) as G. generalize dependent F.
  induction Hwf; intros F Heq; subst; eauto.
  - apply binds_mid_inv in H. destruct H as [H|[[H1 H2]|H]]; subst; eauto.
  - pick fresh Y and apply wf_typ_all; auto.
    rewrite <- app_assoc. apply H0; auto.
Qed.

Lemma wf_typ_strengthening : forall E F x U T,
 wf_typ (F ++ x ~ bind_typ U ++ E) T ->
 wf_typ (F ++ E) T.
Proof.
  intros E F x U T H.
  remember (F ++ x ~ bind_typ U ++ E) as G. generalize dependent F.
  induction H; intros F Heq; subst; eauto.
  - apply binds_mid_inv in H. destruct H as [H|[[H1 H2]|H]]; subst; try discriminate; eauto.
  - pick fresh Y and apply wf_typ_all; auto.
    rewrite <- app_assoc. apply H1; auto.
Qed.

Lemma wf_typ_subst_tb : forall F Q E Z P T,
  wf_typ (F ++ Z ~ bind_sub Q ++ E) T ->
  wf_typ E P ->
  uniq (map (subst_tb Z P) F ++ E) ->
  wf_typ (map (subst_tb Z P) F ++ E) (subst_tt Z P T).
Proof.
  intros F Q E Z P T WT WP. revert P WP.
  remember (F ++ Z ~ bind_sub Q ++ E) as G. generalize dependent F.
  induction WT; intros F EQ P WP Uq; subst; simpl subst_tt; eauto.
  - destruct (X == Z); subst.
    + apply wf_typ_weaken_head; auto.
    + apply binds_mid_inv in H. destruct H as [H|[[H1 H2]|H]]; subst; try congruence.
      * apply (wf_typ_var (subst_tt Z P U)). apply binds_app_l.
        apply (binds_map _ _ (subst_tb Z P)) in H. simpl in H. auto.
      * eauto.
  - pick fresh Y and apply wf_typ_all; auto.
    rewrite subst_tt_open_tt_var; auto; [|eapply type_from_wf_typ; eauto].
    rewrite_env (map (subst_tb Z P) (Y ~ bind_sub T1 ++ F) ++ E).
    apply H0; auto.
    simpl_env. apply uniq_push; auto.
Qed.

Lemma wf_typ_open : forall E U T1 T2,
  uniq E ->
  wf_typ E (typ_all T1 T2) ->
  wf_typ E U ->
  wf_typ E (open_tt T2 U).
Proof.
  intros E U T1 T2 Ok WA WU.
  inversion WA; subst.
  pick fresh X.
  rewrite (subst_tt_intro X); auto.
  rewrite_env (map (subst_tb X U) nil ++ E).
  eapply wf_typ_subst_tb; simpl_env; auto.
Qed.

Lemma uniq_from_wf_env : forall E,
  wf_env E -> uniq E.
Proof.
  intros E H; induction H; auto.
Qed.

#[export] Hint Resolve uniq_from_wf_env : core.

Lemma wf_typ_from_binds_typ : forall x U E,
  wf_env E -> binds x (bind_typ U) E -> wf_typ E U.
Proof.
  induction 1; intros J; [inversion J|..];
    simpl in J; destruct J as [J|J]; try (inversion J; subst);
    apply wf_typ_weaken_head; simpl_env; eauto; apply uniq_push; auto.
Qed.

Lemma wf_typ_from_binds_sub : forall x U E,
  wf_env E -> binds x (bind_sub U) E -> wf_typ E U.
Proof.
  induction 1; intros J; [inversion J|..];
    simpl in J; destruct J as [J|J]; try (inversion J; subst);
    apply wf_typ_weaken_head; simpl_env; eauto; apply uniq_push; auto.
Qed.

Lemma wf_typ_from_wf_env_typ : forall x T E,
  wf_env (x ~ bind_typ T ++ E) -> wf_typ E T.
Proof. intros. inversion H; auto. Qed.

Lemma wf_typ_from_wf_env_sub : forall x T E,
  wf_env (x ~ bind_sub T ++ E) -> wf_typ E T.
Proof. intros. inversion H; auto. Qed.

Lemma wf_env_narrowing : forall V E F U X,
  wf_env (F ++ X ~ bind_sub V ++ E) ->
  wf_typ E U ->
  wf_env (F ++ X ~ bind_sub U ++ E).
Proof.
  induction F; intros U X Wf_env Wf; simpl_env in *;
    inversion Wf_env; subst; simpl_env in *; auto.
  - apply wf_env_sub; eauto using wf_typ_narrowing.
  - apply wf_env_typ; eauto using wf_typ_narrowing.
Qed.

Lemma wf_env_strengthening : forall x T E F,
  wf_env (F ++ x ~ bind_typ T ++ E) ->
  wf_env (F ++ E).
Proof.
  induction F; intros Wf_env; inversion Wf_env; subst; simpl_env in *; auto.
  - apply wf_env_sub; eauto using wf_typ_strengthening.
  - apply wf_env_typ; eauto using wf_typ_strengthening.
Qed.

Lemma wf_env_subst_tb : forall Q Z P E F,
  wf_env (F ++ Z ~ bind_sub Q ++ E) ->
  wf_typ E P ->
  wf_env (map (subst_tb Z P) F ++ E).
Proof.
  induction F as [|[y b] F]; intros Wf_env WP; simpl_env in *.
  - inversion Wf_env; auto.
  - inversion Wf_env; subst; simpl subst_tb; simpl_env in *.
    + apply wf_env_sub; auto. eapply wf_typ_subst_tb; eauto.

    + apply wf_env_typ; auto. eapply wf_typ_subst_tb; eauto.

Qed.

Lemma uniq_subst_tb : forall Q Z P E F,
  wf_env (F ++ Z ~ bind_sub Q ++ E) ->
  wf_typ E P ->
  uniq (map (subst_tb Z P) F ++ E).
Proof. intros. apply uniq_from_wf_env. eapply wf_env_subst_tb; eauto. Qed.

Lemma wf_env_tail : forall F E, wf_env (F ++ E) -> wf_env E.
Proof.
  induction F as [|[y b] F]; intros E H; simpl_env in *; auto.
  inversion H; subst; auto.
Qed.

Lemma fv_open_tt_rec : forall T k U,
  fv_tt T [<=] fv_tt (open_tt_rec k U T).
Proof.
  induction T; intros; simpl; try fsetdec.
  - specialize (IHT1 k U); specialize (IHT2 k U); fsetdec.
  - specialize (IHT1 k U); specialize (IHT2 (S k) U); fsetdec.
  - apply IHT.
  - apply IHT.
  - specialize (IHT1 k U); specialize (IHT2 k U); fsetdec.
  - apply IHT.
Qed.

Lemma notin_fv_wf : forall E (X : atom) T,
  wf_typ E T ->
  X `notin` dom E ->
  X `notin` fv_tt T.
Proof.
  intros E X T Wf_T; induction Wf_T; intros Fr; simpl; auto.
  - apply binds_In in H. fsetdec.
  - apply notin_union; auto.
    pick fresh Y.
    assert (X `notin` fv_tt (open_tt T2 Y)) by (apply H0; auto).
    pose proof (fv_open_tt_rec T2 0 Y). unfold open_tt in *. fsetdec.
Qed.

Lemma map_subst_tb_id : forall G Z P,
  wf_env G ->
  Z `notin` dom G ->
  G = map (subst_tb Z P) G.
Proof.
  intros G Z P H. induction H; intros Fr; simpl_env; auto.
  - rewrite <- IHwf_env; auto. simpl subst_tb.
    rewrite <- subst_tt_fresh; auto. eapply notin_fv_wf; eauto.
  - rewrite <- IHwf_env; auto. simpl subst_tb.
    rewrite <- subst_tt_fresh; auto. eapply notin_fv_wf; eauto.
Qed.

(* ********************************************************************** *)
(** * Signatures *)

Lemma wf_sig_wf_env : forall E R, wf_sig E R -> wf_env E.
Proof. induction 1; auto. Qed.

#[export] Hint Resolve wf_sig_wf_env : core.

Lemma wf_sig_binds : forall E R l T,
  wf_sig E R -> Signatures.binds l (bind_sig T) R -> wf_typ E T.
Proof.
  induction 1; intros B; [inversion B|].
  simpl in B. destruct B as [B|B]; [inversion B; subst|]; auto.
Qed.

Lemma wf_sig_binds_unique : forall E R l T1 T2,
  wf_sig E R ->
  Signatures.binds l (bind_sig T1) R ->
  Signatures.binds l (bind_sig T2) R -> T1 = T2.
Proof.
  induction 1; intros B1 B2; [inversion B1|].
  simpl in B1, B2.
  destruct B1 as [B1|B1]; destruct B2 as [B2|B2];
    try (inversion B1; subst); try (inversion B2; subst); auto.
  - exfalso. apply H1. eapply Signatures.binds_In; eauto.
  - exfalso. apply H1. eapply Signatures.binds_In; eauto.
Qed.

Lemma wf_sig_env_change : forall E E' R,
  wf_sig E R ->
  wf_env E' ->
  (forall l T, Signatures.binds l (bind_sig T) R -> wf_typ E T -> wf_typ E' T) ->
  wf_sig E' R.
Proof.
  induction 1; intros W H'; auto.
  apply wf_sig_typ; auto.
  - apply IHwf_sig; auto. intros. apply (H' l0); simpl; auto.
  - apply (H' l); simpl; auto.
Qed.

Lemma wf_sig_weakening : forall E F G R,
  wf_sig (G ++ E) R ->
  wf_env (G ++ F ++ E) ->
  wf_sig (G ++ F ++ E) R.
Proof.
  intros. eapply wf_sig_env_change; eauto.
  intros. apply wf_typ_weakening; auto.
Qed.

Lemma wf_sig_narrowing : forall E F X V U R,
  wf_sig (F ++ X ~ bind_sub V ++ E) R ->
  wf_env (F ++ X ~ bind_sub U ++ E) ->
  wf_sig (F ++ X ~ bind_sub U ++ E) R.
Proof.
  intros. eapply wf_sig_env_change; eauto.
  intros. eapply wf_typ_narrowing; eauto.
Qed.

Lemma wf_sig_strengthening : forall E F x U R,
  wf_sig (F ++ x ~ bind_typ U ++ E) R ->
  wf_sig (F ++ E) R.
Proof.
  intros. eapply wf_sig_env_change; eauto.
  - eapply wf_env_strengthening; eauto.
  - intros. eapply wf_typ_strengthening; eauto.
Qed.

Lemma wf_sig_subst_tb : forall E F Z Q P R,
  wf_sig (F ++ Z ~ bind_sub Q ++ E) R ->
  wf_typ E P ->
  (forall l T, Signatures.binds l (bind_sig T) R -> Z `notin` fv_tt T) ->
  wf_sig (map (subst_tb Z P) F ++ E) R.
Proof.
  intros. assert (wf_env (map (subst_tb Z P) F ++ E)) by (eapply wf_env_subst_tb; eauto).
  eapply wf_sig_env_change; eauto.
  intros. rewrite (subst_tt_fresh Z P T); eauto.
  eapply wf_typ_subst_tb; eauto.
Qed.

(* ********************************************************************** *)
(** * Normal forms *)

Lemma merge_idem : forall T m m',
  merge (merge T m) m' = merge T m.
Proof.
  intros T; induction T; intros m1 m2; destruct m1; destruct m2; simpl; auto.
  rewrite IHT1, IHT2. auto.
Qed.

Lemma nf_merge : forall T m,
  nf (merge T m) = merge (nf T) m.
Proof.
  intros T; induction T; intros m1; destruct m1; simpl; auto.
  - rewrite merge_idem. auto.
  - rewrite IHT1, IHT2. auto.
Qed.

Lemma nf_idem : forall T, nf (nf T) = nf T.
Proof.
  induction T; simpl; try congruence.
  rewrite nf_merge. rewrite IHT. auto.
Qed.

Lemma open_merge_var : forall T k (X : atom) m,
  open_tt_rec k X (merge T m) = merge (open_tt_rec k X T) m.
Proof.
  intros T; induction T; intros k X m1; destruct m1; simpl; auto.
  - destruct (k == n); auto.
  - rewrite IHT1, IHT2; auto.
Qed.

Lemma open_nf_var : forall T k (X : atom),
  open_tt_rec k X (nf T) = nf (open_tt_rec k X T).
Proof.
  induction T; intros; simpl; try congruence.
  - destruct (k == n); auto.
  - rewrite open_merge_var. rewrite IHT. auto.
Qed.

Lemma wf_merge : forall E T m,
  wf_typ E T -> wf_typ E (merge T m).
Proof.
  intros E T m H; induction H; destruct m; simpl; eauto.
Qed.

Lemma wf_nf : forall E T,
  wf_typ E T -> wf_typ E (nf T).
Proof.
  intros E T H; induction H; simpl; eauto.
  - pick fresh X and apply wf_typ_all; auto.
    unfold open_tt. rewrite open_nf_var.
    rewrite_env (nil ++ X ~ bind_sub (nf T1) ++ E).
    eapply wf_typ_narrowing. simpl_env. apply H1; auto.
  - apply wf_merge; auto.
Qed.

Lemma nf_subst_merge : forall W Z P m,
  nf (subst_tt Z P (merge W m)) = merge (nf (subst_tt Z P W)) m.
Proof.
  intros W; induction W; intros Z P m1; destruct m1; simpl; auto;
    try (destr_eq; simpl; auto; fail);
    try (rewrite merge_idem; auto; fail);
    try (rewrite IHW1, IHW2; auto).
Qed.

Lemma nf_subst_nf : forall T Z P,
  nf (subst_tt Z P (nf T)) = nf (subst_tt Z P T).
Proof.
  induction T; intros; simpl; try congruence.
  - rewrite nf_subst_merge. rewrite IHT. auto.
Qed.

(* ********************************************************************** *)
(** * Subtyping *)

Lemma sub_reflexivity : forall E T,
  wf_env E -> wf_typ E T -> sub E T T.
Proof.
  intros E T Ok Wf. induction Wf.
  - apply sub_top; auto.
  - apply sub_refl_tvar; eauto.
  - apply sub_arrow; auto.
  - pick fresh Y and apply sub_all; auto.
  - apply sub_box; auto.
  - apply sub_readonly; auto.
  - apply sub_inter; [apply sub_inter_left|apply sub_inter_right]; auto.
  - apply sub_record; auto.
Qed.

Lemma sub_nf : forall E T,
  wf_env E -> wf_typ E T -> sub E T (nf T) /\ sub E (nf T) T.
Proof.
  intros. assert (wf_typ E (nf T)) by (apply wf_nf; auto).
  split; apply sub_denormalize; auto; rewrite nf_idem; apply sub_reflexivity; auto.
Qed.

Lemma sub_regular : forall E S T,
  sub E S T -> wf_env E /\ wf_typ E S /\ wf_typ E T.
Proof.
  intros E S T H; induction H; intuition eauto.
  - pick fresh Y and apply wf_typ_all; auto.
    rewrite_env (nil ++ Y ~ bind_sub S1 ++ E). eapply wf_typ_narrowing.
    simpl_env. apply H1; auto.
  - pick fresh Y and apply wf_typ_all; auto.
    apply H1; auto.
Qed.

Lemma sub_weakening : forall E F G S T,
  sub (G ++ E) S T ->
  wf_env (G ++ F ++ E) ->
  sub (G ++ F ++ E) S T.
Proof.
  intros E F G S T Sub Ok.
  remember (G ++ E) as H. generalize dependent G.
  induction Sub; intros G Ok EQ; subst.
  - apply sub_top; auto. apply wf_typ_weakening; auto.
  - apply sub_refl_tvar; auto. apply wf_typ_weakening; auto.
  - eapply sub_trans_tvar; [apply binds_weaken; eassumption | auto].
  - apply sub_arrow; auto.
  - pick fresh Y and apply sub_all; auto.
    rewrite <- app_assoc. apply H0; auto.
    simpl_env. apply wf_env_sub; auto.
    apply wf_typ_weakening; [apply (proj1 (proj2 (sub_regular _ _ _ Sub))) | auto].
  - apply sub_box; auto.
  - apply sub_readonly; auto.
  - apply sub_readonly_mutable; auto.
  - eapply sub_trans; eauto.
  - apply sub_inter_left; auto; apply wf_typ_weakening; auto.
  - apply sub_inter_right; auto; apply wf_typ_weakening; auto.
  - apply sub_inter; auto.
  - apply sub_record; auto.
  - apply sub_readonly_record; auto.
  - apply sub_denormalize; auto; apply wf_typ_weakening; auto.
Qed.

Lemma sub_weaken_head : forall E F S T,
  sub E S T -> wf_env (F ++ E) -> sub (F ++ E) S T.
Proof.
  intros. rewrite_env (nil ++ F ++ E). apply sub_weakening; auto.
Qed.

Lemma sub_narrowing : forall Q F E Z P S T,
  sub E P Q ->
  sub (F ++ Z ~ bind_sub Q ++ E) S T ->
  sub (F ++ Z ~ bind_sub P ++ E) S T.
Proof.
  intros Q F E Z P S T PsubQ SsubT.
  assert (WP : wf_typ E P) by (apply (proj1 (proj2 (sub_regular _ _ _ PsubQ)))).
  remember (F ++ Z ~ bind_sub Q ++ E) as G. generalize dependent F.
  induction SsubT; intros F EQ; subst.
  - apply sub_top; eauto using wf_env_narrowing, wf_typ_narrowing.
  - apply sub_refl_tvar; eauto using wf_env_narrowing, wf_typ_narrowing.
  - destruct (X == Z); subst.
    + assert (Henv : wf_env (F ++ Z ~ bind_sub Q ++ E))
        by (apply (proj1 (sub_regular _ _ _ SsubT))).
      assert (U = Q).
      { pose proof (binds_mid_eq _ _ _ _ _ _ H (uniq_from_wf_env _ Henv)). congruence. }
      subst.
      apply (sub_trans_tvar P); auto.
      eapply sub_trans; [|apply IHSsubT; auto].
      rewrite_env ((F ++ Z ~ bind_sub P) ++ E). apply sub_weaken_head; auto.
      rewrite app_assoc. eapply wf_env_narrowing; eauto.
    + apply binds_mid_inv in H. destruct H as [H|[[H1 H2]|H]]; subst; try congruence;
        eapply sub_trans_tvar; eauto.
  - apply sub_arrow; auto.
  - pick fresh Y and apply sub_all; auto.
    rewrite <- app_assoc. apply H0; auto.
  - apply sub_box; auto.
  - apply sub_readonly; auto.
  - apply sub_readonly_mutable; auto.
  - eapply sub_trans; eauto.
  - apply sub_inter_left; eauto using wf_env_narrowing, wf_typ_narrowing.
  - apply sub_inter_right; eauto using wf_env_narrowing, wf_typ_narrowing.
  - apply sub_inter; auto.
  - apply sub_record; auto.
  - apply sub_readonly_record; auto.
  - apply sub_denormalize; eauto using wf_typ_narrowing.
Qed.

Lemma sub_strengthening : forall x U E F S T,
  sub (F ++ x ~ bind_typ U ++ E) S T ->
  sub (F ++ E) S T.
Proof.
  intros x U E F S T SsubT.
  remember (F ++ x ~ bind_typ U ++ E) as G. generalize dependent F.
  induction SsubT; intros F EQ; subst.
  - apply sub_top; eauto using wf_env_strengthening, wf_typ_strengthening.
  - apply sub_refl_tvar; eauto using wf_env_strengthening, wf_typ_strengthening.
  - apply binds_mid_inv in H. destruct H as [H|[[H1 H2]|H]]; subst; try discriminate;
      eapply sub_trans_tvar; eauto.
  - apply sub_arrow; auto.
  - pick fresh Y and apply sub_all; auto.
    rewrite <- app_assoc. apply H0; auto.
  - apply sub_box; auto.
  - apply sub_readonly; auto.
  - apply sub_readonly_mutable; auto.
  - eapply sub_trans; eauto.
  - apply sub_inter_left; eauto using wf_env_strengthening, wf_typ_strengthening.
  - apply sub_inter_right; eauto using wf_env_strengthening, wf_typ_strengthening.
  - apply sub_inter; auto.
  - apply sub_record; auto.
  - apply sub_readonly_record; auto.
  - apply sub_denormalize; eauto using wf_typ_strengthening.
Qed.

Lemma sub_through_subst_tt : forall Q F E Z S T P,
  sub (F ++ Z ~ bind_sub Q ++ E) S T ->
  sub E P Q ->
  sub (map (subst_tb Z P) F ++ E) (subst_tt Z P S) (subst_tt Z P T).
Proof.
  intros Q F E Z S T P SsubT PsubQ.
  assert (WP : wf_typ E P) by (apply (proj1 (proj2 (sub_regular _ _ _ PsubQ)))).
  assert (TP : type P) by (eapply type_from_wf_typ; eauto).
  remember (F ++ Z ~ bind_sub Q ++ E) as G. generalize dependent F.
  induction SsubT; intros F EQ; subst; simpl subst_tt.
  - apply sub_top; eauto using wf_env_subst_tb.
    eapply wf_typ_subst_tb; eauto using uniq_subst_tb.
  - assert (wf_env (map (subst_tb Z P) F ++ E)) by eauto using wf_env_subst_tb.
    destruct (X == Z); subst.
    + apply sub_reflexivity; auto. apply wf_typ_weaken_head; auto.
    + apply sub_refl_tvar; auto.
      apply (wf_typ_subst_tb F Q E Z P) in H0; auto.
      simpl in H0. destruct (X == Z); congruence.
  - assert (Henv : wf_env (F ++ Z ~ bind_sub Q ++ E)) by (apply (proj1 (sub_regular _ _ _ SsubT))).
    assert (wf_env (map (subst_tb Z P) F ++ E)) by eauto using wf_env_subst_tb.
    assert (HZE : Z `notin` dom E).
    { apply uniq_from_wf_env in Henv. eapply fresh_mid_tail; eauto. }
    destruct (X == Z); subst.
    + assert (U = Q).
      { pose proof (binds_mid_eq _ _ _ _ _ _ H (uniq_from_wf_env _ Henv)). congruence. }
      subst.
      eapply sub_trans; [|apply IHSsubT; auto].
      rewrite <- (subst_tt_fresh Z P Q).
      * apply sub_weaken_head; auto.
      * eapply notin_fv_wf; eauto. apply (proj2 (proj2 (sub_regular _ _ _ PsubQ))).
    + apply binds_mid_inv in H. destruct H as [H|[[H1 H2]|H]]; subst; try congruence.
      * apply (sub_trans_tvar (subst_tt Z P U)); auto.
        apply binds_app_l. apply (binds_map _ _ (subst_tb Z P)) in H. auto.
      * apply (sub_trans_tvar U); auto.
        rewrite (subst_tt_fresh Z P U); auto.
        eapply notin_fv_wf; [|exact HZE].
        eapply wf_typ_from_binds_sub; eauto.
        apply (wf_env_tail (F ++ Z ~ bind_sub Q)); simpl_env; auto.
  - apply sub_arrow; auto.
  - pick fresh Y and apply sub_all; auto.
    rewrite subst_tt_open_tt_var; auto.
    rewrite subst_tt_open_tt_var; auto.
    rewrite_env (map (subst_tb Z P) (Y ~ bind_sub T1 ++ F) ++ E).
    apply H0; auto.
  - apply sub_box; auto.
  - apply sub_readonly; auto.
  - apply sub_readonly_mutable; auto.
  - eapply sub_trans; eauto.
  - apply sub_inter_left; eauto using wf_env_subst_tb;
      eapply wf_typ_subst_tb; eauto; apply uniq_from_wf_env; eauto using wf_env_subst_tb.
  - apply sub_inter_right; eauto using wf_env_subst_tb;
      eapply wf_typ_subst_tb; eauto; apply uniq_from_wf_env; eauto using wf_env_subst_tb.
  - apply sub_inter; auto.
  - apply sub_record; auto.
  - apply sub_readonly_record; auto.
  - assert (Henv : wf_env (F ++ Z ~ bind_sub Q ++ E)) by (apply (proj1 (sub_regular _ _ _ SsubT))).
    assert (Henv' : wf_env (map (subst_tb Z P) F ++ E)) by eauto using wf_env_subst_tb.
    assert (Hu : uniq (map (subst_tb Z P) F ++ E)) by auto.
    apply sub_denormalize; try (eapply wf_typ_subst_tb; eauto).
    rewrite <- (nf_subst_nf T1). rewrite <- (nf_subst_nf T2).
    assert (W1 : wf_typ (map (subst_tb Z P) F ++ E) (subst_tt Z P (nf T1)))
      by (eapply wf_typ_subst_tb; eauto using wf_nf).
    assert (W2 : wf_typ (map (subst_tb Z P) F ++ E) (subst_tt Z P (nf T2)))
      by (eapply wf_typ_subst_tb; eauto using wf_nf).
    eapply sub_trans; [apply (sub_nf _ _ Henv' W1)|].
    eapply sub_trans; [apply IHSsubT; auto|].
    apply (sub_nf _ _ Henv' W2).
Qed.


(* ********************************************************************** *)
(** * Typing: regularity *)

Lemma typing_regular :
  (forall E R e T, typing E R e T -> wf_sig E R /\ expr e /\ wf_typ E T) /\
  (forall E R r T, typing_record_comp E R r T -> wf_sig E R /\ record_comp r /\ wf_typ E T).
Proof.
  apply typing_typing_record_comp_mut.
  - (* var *) intros E R x T Hw Hs Hb. repeat split; eauto using wf_typ_from_binds_typ.
  - (* abs *) intros L E R V e1 T1 Hs Hty IH.
    pick fresh y. destruct (IH y) as [Hs' [He Ht]]; auto.
    assert (Hw : wf_env (y ~ bind_typ V ++ E)) by eauto.
    split; auto. split.
    + apply expr_abs with (L := L `union` dom E).
      * eapply type_from_wf_typ. eapply wf_typ_from_wf_env_typ; eauto.
      * intros x Hx. destruct (IH x) as [_ [? _]]; auto.
    + apply wf_typ_arrow. eapply wf_typ_from_wf_env_typ; eauto.
      rewrite_env (nil ++ E). eapply wf_typ_strengthening. simpl_env. eauto.
  - (* app *) intros T1 E R e1 e2 T2 Hs Ht1 IH1 Ht2 IH2.
    destruct IH1 as [? [? Hw]]. destruct IH2 as [? [? ?]]. inversion Hw; subst. auto.
  - (* tabs *) intros L E R V e1 T1 Hs Hty IH.
    pick fresh Y. destruct (IH Y) as [Hs' [He Ht]]; auto.
    assert (Hw : wf_env (Y ~ bind_sub V ++ E)) by eauto.
    split; auto. split.
    + apply expr_tabs with (L := L `union` dom E).
      * eapply type_from_wf_typ. eapply wf_typ_from_wf_env_sub; eauto.
      * intros X Hx. destruct (IH X) as [_ [? _]]; auto.
    + apply wf_typ_all with (L := L `union` dom E).
      * eapply wf_typ_from_wf_env_sub; eauto.
      * intros X Hx. destruct (IH X) as [_ [_ ?]]; auto.
  - (* tapp *) intros T1 E R e1 T T2 Hs Ht IH Hsub.
    destruct IH as [? [? ?]]. destruct (sub_regular _ _ _ Hsub) as [? [? ?]].
    split; auto. split.
    + apply expr_tapp; auto. eapply type_from_wf_typ; eauto.
    + eapply wf_typ_open; eauto.
  - (* sub *) intros S E R e T Hs Ht IH Hsub.
    destruct IH as [? [? ?]]. destruct (sub_regular _ _ _ Hsub) as [? [? ?]]. auto.
  - (* let *) intros L T1 T2 e1 e2 E R Hs Ht1 IH1 Ht2 IH2.
    destruct IH1 as [? [? ?]].
    split; auto. split.
    + apply expr_let with (L := L `union` dom E); auto.
      intros x Hx. destruct (IH2 x) as [_ [? _]]; auto.
    + pick fresh y. destruct (IH2 y) as [Hs' [He Ht]]; auto.
      rewrite_env (nil ++ E). eapply wf_typ_strengthening. simpl_env. eauto.
  - (* box *) intros E R e T Hs Ht IH. destruct IH as [? [? ?]]. auto.
  - (* unbox *) intros E R e T Hs Ht IH. destruct IH as [? [? Hw]]. inversion Hw; auto.
  - (* set_box *) intros E R e1 e2 T Hs Ht1 IH1 Ht2 IH2.
    destruct IH1 as [? [? ?]]. destruct IH2 as [? [? ?]]. auto.
  - (* ref *) intros E R l T Hw Hs Hb. repeat split; auto.
    apply wf_typ_box. eapply wf_sig_binds; eauto.
  - (* seal *) intros E R e T Ht IH. destruct IH as [? [? ?]]. auto.
  - (* unbox_ro *) intros E R e T Ht IH. destruct IH as [? [? Hw]].
    inversion Hw; subst. match goal with H : wf_typ _ (typ_box _) |- _ => inversion H end. auto.
  - (* record *) intros E R r T Ht IH. destruct IH as [? [? ?]]. auto.
  - (* read *) intros E R e a T Ht IH. destruct IH as [? [? Hw]]. inversion Hw; auto.
  - (* read_ro *) intros E R e a T Ht IH. destruct IH as [? [? Hw]].
    inversion Hw; subst. match goal with H : wf_typ _ (typ_record _ _) |- _ => inversion H end. auto.
  - (* write *) intros E R e1 a e2 T Ht1 IH1 Ht2 IH2.
    destruct IH1 as [? [? ?]]. destruct IH2 as [? [? ?]]. auto.
  - (* empty *) intros E R Hw Hs. auto.
  - (* exp *) intros E R a e r T Tr Hn Hr IHr Ht IHt.
    destruct IHr as [? [? ?]]. destruct IHt as [? [? ?]]. auto.
  - (* ref *) intros E R a l r T Tr Hn Hr IHr Hb.
    destruct IHr as [? [? ?]]. split; auto. split; auto.
    apply wf_typ_intersect; auto. apply wf_typ_record. eapply wf_sig_binds; eauto.
Qed.

Lemma typing_wf_sig : forall E R e T, typing E R e T -> wf_sig E R.
Proof. intros. apply (proj1 typing_regular) in H. intuition. Qed.

Lemma typing_expr : forall E R e T, typing E R e T -> expr e.
Proof. intros. apply (proj1 typing_regular) in H. intuition. Qed.

Lemma typing_wf_typ : forall E R e T, typing E R e T -> wf_typ E T.
Proof. intros. apply (proj1 typing_regular) in H. intuition. Qed.

Lemma typing_wf_env : forall E R e T, typing E R e T -> wf_env E.
Proof. intros. eapply wf_sig_wf_env. eapply typing_wf_sig; eauto. Qed.

Lemma typing_record_wf_sig : forall E R r T, typing_record_comp E R r T -> wf_sig E R.
Proof. intros. apply (proj2 typing_regular) in H. intuition. Qed.

Lemma typing_record_wf_typ : forall E R r T, typing_record_comp E R r T -> wf_typ E T.
Proof. intros. apply (proj2 typing_regular) in H. intuition. Qed.

#[export] Hint Resolve typing_wf_sig typing_expr typing_wf_typ typing_wf_env typing_record_wf_sig : core.


(* ********************************************************************** *)
(** * Typing: weakening *)

Lemma typing_weakening_aux :
  (forall E0 R e T, typing E0 R e T -> forall E F G, E0 = G ++ E ->
     wf_env (G ++ F ++ E) -> typing (G ++ F ++ E) R e T) /\
  (forall E0 R r T, typing_record_comp E0 R r T -> forall E F G, E0 = G ++ E ->
     wf_env (G ++ F ++ E) -> typing_record_comp (G ++ F ++ E) R r T).
Proof.
  apply typing_typing_record_comp_mut.
  - (* var *) intros E0 R x T Hw Hs Hb E F G -> Hw'.
    apply typing_var; eauto using wf_sig_weakening, binds_weaken.
  - (* abs *) intros L E0 R V e1 T1 Hs Hty IH E F G -> Hw'.
    pick fresh x and apply typing_abs; eauto using wf_sig_weakening.
    rewrite_env ((x ~ bind_typ V ++ G) ++ F ++ E). apply IH; simpl_env; auto.
    apply wf_env_typ; auto.
    apply wf_typ_weakening; auto.
    assert (Hw : wf_env (x ~ bind_typ V ++ G ++ E)) by eauto.
    inversion Hw; auto.
  - (* app *) intros T1 E0 R e1 e2 T2 Hs Ht1 IH1 Ht2 IH2 E F G -> Hw'.
    eapply typing_app; eauto using wf_sig_weakening.
  - (* tabs *) intros L E0 R V e1 T1 Hs Hty IH E F G -> Hw'.
    pick fresh X and apply typing_tabs; eauto using wf_sig_weakening.
    rewrite_env ((X ~ bind_sub V ++ G) ++ F ++ E). apply IH; simpl_env; auto.
    apply wf_env_sub; auto.
    apply wf_typ_weakening; auto.
    assert (Hw : wf_env (X ~ bind_sub V ++ G ++ E)) by eauto.
    inversion Hw; auto.
  - (* tapp *) intros T1 E0 R e1 T T2 Hs Ht IH Hsub E F G -> Hw'.
    eapply typing_tapp; eauto using wf_sig_weakening, sub_weakening.
  - (* sub *) intros S E0 R e T Hs Ht IH Hsub E F G -> Hw'.
    eapply typing_sub; eauto using wf_sig_weakening, sub_weakening.
  - (* let *) intros L T1 T2 e1 e2 E0 R Hs Ht1 IH1 Ht2 IH2 E F G -> Hw'.
    pick fresh x and apply typing_let; eauto using wf_sig_weakening.
    rewrite_env ((x ~ bind_typ T1 ++ G) ++ F ++ E). apply IH2; simpl_env; auto.
    apply wf_env_typ; auto.
    apply wf_typ_weakening; auto. eapply typing_wf_typ; eauto.
  - (* box *) intros E0 R e T Hs Ht IH E F G -> Hw'.
    apply typing_box; eauto using wf_sig_weakening.
  - (* unbox *) intros E0 R e T Hs Ht IH E F G -> Hw'.
    apply typing_unbox; eauto using wf_sig_weakening.
  - (* set_box *) intros E0 R e1 e2 T Hs Ht1 IH1 Ht2 IH2 E F G -> Hw'.
    eapply typing_set_box; eauto using wf_sig_weakening.
  - (* ref *) intros E0 R l T Hw Hs Hb E F G -> Hw'.
    apply typing_ref; eauto using wf_sig_weakening.
  - (* seal *) intros E0 R e T Ht IH E F G -> Hw'. apply typing_seal; eauto.
  - (* unbox_ro *) intros E0 R e T Ht IH E F G -> Hw'. apply typing_unbox_readonly; eauto.
  - (* record *) intros E0 R r T Ht IH E F G -> Hw'. apply typing_record; eauto.
  - (* read *) intros E0 R e a T Ht IH E F G -> Hw'. apply typing_record_read; eauto.
  - (* read_ro *) intros E0 R e a T Ht IH E F G -> Hw'. apply typing_record_read_readonly; eauto.
  - (* write *) intros E0 R e1 a e2 T Ht1 IH1 Ht2 IH2 E F G -> Hw'.
    apply typing_record_write; eauto.
  - (* empty *) intros E0 R Hw Hs E F G -> Hw'.
    apply typing_record_empty; eauto using wf_sig_weakening.
  - (* exp *) intros E0 R a e r T Tr Hn Hr IHr Ht IHt E F G -> Hw'.
    apply typing_record_exp; eauto.
  - (* ref *) intros E0 R a l r T Tr Hn Hr IHr Hb E F G -> Hw'.
    apply typing_record_ref; eauto.
Qed.

Lemma typing_weakening : forall E F G R e T,
  typing (G ++ E) R e T -> wf_env (G ++ F ++ E) -> typing (G ++ F ++ E) R e T.
Proof. intros. eapply (proj1 typing_weakening_aux); eauto. Qed.

Lemma typing_weaken_head : forall E F R e T,
  typing E R e T -> wf_env (F ++ E) -> typing (F ++ E) R e T.
Proof. intros. rewrite_env (nil ++ F ++ E). apply typing_weakening; auto. Qed.

Lemma wf_sig_weaken_head : forall E F R,
  wf_sig E R -> wf_env (F ++ E) -> wf_sig (F ++ E) R.
Proof. intros. rewrite_env (nil ++ F ++ E). apply wf_sig_weakening; auto. Qed.

Lemma typing_sig_weakening_aux :
  (forall E R e T, typing E R e T -> forall R', wf_sig E (R' ++ R) ->
     typing E (R' ++ R) e T) /\
  (forall E R r T, typing_record_comp E R r T -> forall R', wf_sig E (R' ++ R) ->
     typing_record_comp E (R' ++ R) r T).
Proof.
  apply typing_typing_record_comp_mut.
  - (* var *) intros E R x T Hw Hs Hb R' Hs'. apply typing_var; auto.
  - (* abs *) intros L E R V e1 T1 Hs Hty IH R' Hs'.
    pick fresh x and apply typing_abs; auto.
    apply IH; auto. apply wf_sig_weaken_head; eauto.
  - (* app *) intros T1 E R e1 e2 T2 Hs Ht1 IH1 Ht2 IH2 R' Hs'. eapply typing_app; eauto.
  - (* tabs *) intros L E R V e1 T1 Hs Hty IH R' Hs'.
    pick fresh X and apply typing_tabs; auto.
    apply IH; auto. apply wf_sig_weaken_head; eauto.
  - (* tapp *) intros T1 E R e1 T T2 Hs Ht IH Hsub R' Hs'. eapply typing_tapp; eauto.
  - (* sub *) intros S E R e T Hs Ht IH Hsub R' Hs'. eapply typing_sub; eauto.
  - (* let *) intros L T1 T2 e1 e2 E R Hs Ht1 IH1 Ht2 IH2 R' Hs'.
    pick fresh x and apply typing_let; auto.
    apply IH2; auto. apply wf_sig_weaken_head; eauto.
  - (* box *) intros E R e T Hs Ht IH R' Hs'. apply typing_box; auto.
  - (* unbox *) intros E R e T Hs Ht IH R' Hs'. apply typing_unbox; auto.
  - (* set_box *) intros E R e1 e2 T Hs Ht1 IH1 Ht2 IH2 R' Hs'. eapply typing_set_box; eauto.
  - (* ref *) intros E R l T Hw Hs Hb R' Hs'. apply typing_ref; auto.
  - (* seal *) intros E R e T Ht IH R' Hs'. apply typing_seal; auto.
  - (* unbox_ro *) intros E R e T Ht IH R' Hs'. apply typing_unbox_readonly; auto.
  - (* record *) intros E R r T Ht IH R' Hs'. apply typing_record; auto.
  - (* read *) intros E R e a T Ht IH R' Hs'. apply typing_record_read; auto.
  - (* read_ro *) intros E R e a T Ht IH R' Hs'. apply typing_record_read_readonly; auto.
  - (* write *) intros E R e1 a e2 T Ht1 IH1 Ht2 IH2 R' Hs'. apply typing_record_write; auto.
  - (* empty *) intros E R Hw Hs R' Hs'. apply typing_record_empty; auto.
  - (* exp *) intros E R a e r T Tr Hn Hr IHr Ht IHt R' Hs'. apply typing_record_exp; auto.
  - (* ref *) intros E R a l r T Tr Hn Hr IHr Hb R' Hs'. apply typing_record_ref; auto.
Qed.

Lemma typing_sig_weakening : forall E R R' e T,
  typing E R e T -> wf_sig E (R' ++ R) -> typing E (R' ++ R) e T.
Proof. intros. eapply (proj1 typing_sig_weakening_aux); eauto. Qed.

Lemma typing_record_sig_weakening : forall E R R' r T,
  typing_record_comp E R r T -> wf_sig E (R' ++ R) -> typing_record_comp E (R' ++ R) r T.
Proof. intros. eapply (proj2 typing_sig_weakening_aux); eauto. Qed.

(* ********************************************************************** *)
(** * Typing: substitution *)

Lemma record_dom_subst_er : forall r x u, record_dom (subst_er x u r) = record_dom r.
Proof. induction r; intros; simpl; f_equal; auto. Qed.

Lemma record_dom_subst_tr : forall r Z P, record_dom (subst_tr Z P r) = record_dom r.
Proof. induction r; intros; simpl; f_equal; auto. Qed.

Lemma typing_through_subst_ee_aux :
  (forall E0 R e T, typing E0 R e T -> forall F x U E u,
     E0 = F ++ x ~ bind_typ U ++ E -> typing E R u U ->
     typing (F ++ E) R (subst_ee x u e) T) /\
  (forall E0 R r T, typing_record_comp E0 R r T -> forall F x U E u,
     E0 = F ++ x ~ bind_typ U ++ E -> typing E R u U ->
     typing_record_comp (F ++ E) R (subst_er x u r) T).
Proof.
  apply typing_typing_record_comp_mut.
  - (* var *) intros E0 R y T Hw Hs Hb F x U E u -> Hu. simpl.
    destruct (y == x); subst.
    + assert (T = U).
      { pose proof (binds_mid_eq _ _ _ _ _ _ Hb (uniq_from_wf_env _ Hw)). congruence. }
      subst. apply typing_weaken_head; auto. eapply wf_env_strengthening; eauto.
    + apply binds_mid_inv in Hb. destruct Hb as [Hb|[[Hb1 Hb2]|Hb]]; try congruence;
        apply typing_var; eauto using wf_sig_strengthening, wf_env_strengthening.
  - (* abs *) intros L E0 R V e1 T1 Hs Hty IH F x U E u -> Hu. simpl.
    pick fresh y and apply typing_abs; eauto using wf_sig_strengthening.
    rewrite subst_ee_open_ee_var; eauto.
    rewrite_env ((y ~ bind_typ V ++ F) ++ E). eapply IH; simpl_env; eauto.
  - (* app *) intros T1 E0 R e1 e2 T2 Hs Ht1 IH1 Ht2 IH2 F x U E u -> Hu. simpl.
    eapply typing_app; eauto using wf_sig_strengthening.
  - (* tabs *) intros L E0 R V e1 T1 Hs Hty IH F x U E u -> Hu. simpl.
    pick fresh Y and apply typing_tabs; eauto using wf_sig_strengthening.
    rewrite subst_ee_open_te_var; eauto.
    rewrite_env ((Y ~ bind_sub V ++ F) ++ E). eapply IH; simpl_env; eauto.
  - (* tapp *) intros T1 E0 R e1 T T2 Hs Ht IH Hsub F x U E u -> Hu. simpl.
    eapply typing_tapp; eauto using wf_sig_strengthening, sub_strengthening.
  - (* sub *) intros S E0 R e T Hs Ht IH Hsub F x U E u -> Hu.
    eapply typing_sub; eauto using wf_sig_strengthening, sub_strengthening.
  - (* let *) intros L T1 T2 e1 e2 E0 R Hs Ht1 IH1 Ht2 IH2 F x U E u -> Hu. simpl.
    pick fresh y and apply typing_let; eauto using wf_sig_strengthening.
    rewrite subst_ee_open_ee_var; eauto.
    rewrite_env ((y ~ bind_typ T1 ++ F) ++ E). eapply IH2; simpl_env; eauto.
  - (* box *) intros E0 R e T Hs Ht IH F x U E u -> Hu. simpl.
    apply typing_box; eauto using wf_sig_strengthening.
  - (* unbox *) intros E0 R e T Hs Ht IH F x U E u -> Hu. simpl.
    apply typing_unbox; eauto using wf_sig_strengthening.
  - (* set_box *) intros E0 R e1 e2 T Hs Ht1 IH1 Ht2 IH2 F x U E u -> Hu. simpl.
    eapply typing_set_box; eauto using wf_sig_strengthening.
  - (* ref *) intros E0 R l T Hw Hs Hb F x U E u -> Hu. simpl.
    apply typing_ref; eauto using wf_sig_strengthening, wf_env_strengthening.
  - (* seal *) intros E0 R e T Ht IH F x U E u -> Hu. simpl. apply typing_seal; eauto.
  - (* unbox_ro *) intros E0 R e T Ht IH F x U E u -> Hu. simpl.
    apply typing_unbox_readonly; eauto.
  - (* record *) intros E0 R r T Ht IH F x U E u -> Hu. simpl. apply typing_record; eauto.
  - (* read *) intros E0 R e a T Ht IH F x U E u -> Hu. simpl.
    apply typing_record_read; eauto.
  - (* read_ro *) intros E0 R e a T Ht IH F x U E u -> Hu. simpl.
    apply typing_record_read_readonly; eauto.
  - (* write *) intros E0 R e1 a e2 T Ht1 IH1 Ht2 IH2 F x U E u -> Hu. simpl.
    apply typing_record_write; eauto.
  - (* empty *) intros E0 R Hw Hs F x U E u -> Hu. simpl.
    apply typing_record_empty; eauto using wf_sig_strengthening, wf_env_strengthening.
  - (* exp *) intros E0 R a e r T Tr Hn Hr IHr Ht IHt F x U E u -> Hu. simpl.
    apply typing_record_exp; eauto. rewrite record_dom_subst_er. auto.
  - (* ref *) intros E0 R a l r T Tr Hn Hr IHr Hb F x U E u -> Hu. simpl.
    apply typing_record_ref; eauto. rewrite record_dom_subst_er. auto.
Qed.

Lemma typing_through_subst_ee : forall F x U E R e T u,
  typing (F ++ x ~ bind_typ U ++ E) R e T ->
  typing E R u U ->
  typing (F ++ E) R (subst_ee x u e) T.
Proof. intros. eapply (proj1 typing_through_subst_ee_aux); eauto. Qed.


Definition sig_fresh (Z : atom) (R : sig) :=
  forall l T, Signatures.binds l (bind_sig T) R -> Z `notin` fv_tt T.

Lemma typing_through_subst_te_aux :
  (forall E0 R e T, typing E0 R e T -> forall F Z Q E P,
     E0 = F ++ Z ~ bind_sub Q ++ E -> sub E P Q -> sig_fresh Z R ->
     typing (map (subst_tb Z P) F ++ E) R (subst_te Z P e) (subst_tt Z P T)) /\
  (forall E0 R r T, typing_record_comp E0 R r T -> forall F Z Q E P,
     E0 = F ++ Z ~ bind_sub Q ++ E -> sub E P Q -> sig_fresh Z R ->
     typing_record_comp (map (subst_tb Z P) F ++ E) R (subst_tr Z P r) (subst_tt Z P T)).
Proof.
  apply typing_typing_record_comp_mut.
  - (* var *) intros E0 R y T Hw Hs Hb F Z Q E P -> Hsub Hfr. simpl.
    assert (WP : wf_typ E P) by (apply (proj1 (proj2 (sub_regular _ _ _ Hsub)))).
    apply typing_var; eauto using wf_sig_subst_tb, wf_env_subst_tb.
    apply binds_mid_inv in Hb. destruct Hb as [Hb|[[Hb1 Hb2]|Hb]]; try discriminate.
    + apply binds_app_l. apply (binds_map _ _ (subst_tb Z P)) in Hb. auto.
    + apply binds_app_r. rewrite <- subst_tt_fresh; auto.
      apply (notin_fv_wf E).
      * eapply wf_typ_from_binds_typ; eauto. apply (wf_env_tail (F ++ Z ~ bind_sub Q)); simpl_env; auto.
      * eapply fresh_mid_tail; eauto.
  - (* abs *) intros L E0 R V e1 T1 Hs Hty IH F Z Q E P -> Hsub Hfr. simpl.
    assert (WP : wf_typ E P) by (apply (proj1 (proj2 (sub_regular _ _ _ Hsub)))).
    pick fresh y and apply typing_abs; eauto using wf_sig_subst_tb.
    rewrite subst_te_open_ee_var.
    rewrite_env (map (subst_tb Z P) (y ~ bind_typ V ++ F) ++ E). eapply IH; simpl_env; eauto.
  - (* app *) intros T1 E0 R e1 e2 T2 Hs Ht1 IH1 Ht2 IH2 F Z Q E P -> Hsub Hfr. simpl.
    assert (WP : wf_typ E P) by (apply (proj1 (proj2 (sub_regular _ _ _ Hsub)))).
    eapply typing_app; eauto using wf_sig_subst_tb.
  - (* tabs *) intros L E0 R V e1 T1 Hs Hty IH F Z Q E P -> Hsub Hfr. simpl.
    assert (WP : wf_typ E P) by (apply (proj1 (proj2 (sub_regular _ _ _ Hsub)))).
    assert (TP : type P) by (eapply type_from_wf_typ; eauto).
    pick fresh Y and apply typing_tabs; eauto using wf_sig_subst_tb.
    rewrite subst_te_open_te_var; auto.
    rewrite subst_tt_open_tt_var; auto.
    rewrite_env (map (subst_tb Z P) (Y ~ bind_sub V ++ F) ++ E). eapply IH; simpl_env; eauto.
  - (* tapp *) intros T1 E0 R e1 T T2 Hs Ht IH Hsub0 F Z Q E P -> Hsub Hfr. simpl.
    assert (WP : wf_typ E P) by (apply (proj1 (proj2 (sub_regular _ _ _ Hsub)))).
    assert (TP : type P) by (eapply type_from_wf_typ; eauto).
    rewrite subst_tt_open_tt; auto.
    eapply typing_tapp; eauto using wf_sig_subst_tb, sub_through_subst_tt.
    all: try (apply (IH F Z Q E P); auto).
  - (* sub *) intros S E0 R e T Hs Ht IH Hsub0 F Z Q E P -> Hsub Hfr.
    assert (WP : wf_typ E P) by (apply (proj1 (proj2 (sub_regular _ _ _ Hsub)))).
    eapply typing_sub; eauto using wf_sig_subst_tb, sub_through_subst_tt.
  - (* let *) intros L T1 T2 e1 e2 E0 R Hs Ht1 IH1 Ht2 IH2 F Z Q E P -> Hsub Hfr. simpl.
    assert (WP : wf_typ E P) by (apply (proj1 (proj2 (sub_regular _ _ _ Hsub)))).
    pick fresh y and apply typing_let; eauto using wf_sig_subst_tb.
    rewrite subst_te_open_ee_var.
    rewrite_env (map (subst_tb Z P) (y ~ bind_typ T1 ++ F) ++ E). eapply IH2; simpl_env; eauto.
  - (* box *) intros E0 R e T Hs Ht IH F Z Q E P -> Hsub Hfr. simpl.
    assert (WP : wf_typ E P) by (apply (proj1 (proj2 (sub_regular _ _ _ Hsub)))).
    apply typing_box; eauto using wf_sig_subst_tb.
  - (* unbox *) intros E0 R e T Hs Ht IH F Z Q E P -> Hsub Hfr. simpl.
    assert (WP : wf_typ E P) by (apply (proj1 (proj2 (sub_regular _ _ _ Hsub)))).
    apply typing_unbox; eauto using wf_sig_subst_tb.
    all: try (apply (IH F Z Q E P); auto).
  - (* set_box *) intros E0 R e1 e2 T Hs Ht1 IH1 Ht2 IH2 F Z Q E P -> Hsub Hfr. simpl.
    assert (WP : wf_typ E P) by (apply (proj1 (proj2 (sub_regular _ _ _ Hsub)))).
    eapply typing_set_box; eauto using wf_sig_subst_tb.
    all: try (apply (IH1 F Z Q E P); auto).
  - (* ref *) intros E0 R l T Hw Hs Hb F Z Q E P -> Hsub Hfr. simpl.
    assert (WP : wf_typ E P) by (apply (proj1 (proj2 (sub_regular _ _ _ Hsub)))).
    rewrite <- subst_tt_fresh; eauto.
    apply typing_ref; eauto using wf_sig_subst_tb, wf_env_subst_tb.
  - (* seal *) intros E0 R e T Ht IH F Z Q E P -> Hsub Hfr. simpl.
    apply typing_seal; eauto.
  - (* unbox_ro *) intros E0 R e T Ht IH F Z Q E P -> Hsub Hfr. simpl.
    apply typing_unbox_readonly. apply (IH F Z Q E P); auto.
  - (* record *) intros E0 R r T Ht IH F Z Q E P -> Hsub Hfr. simpl.
    apply typing_record; eauto.
  - (* read *) intros E0 R e a T Ht IH F Z Q E P -> Hsub Hfr. simpl.
    apply typing_record_read. apply (IH F Z Q E P); auto.
  - (* read_ro *) intros E0 R e a T Ht IH F Z Q E P -> Hsub Hfr. simpl.
    apply typing_record_read_readonly. apply (IH F Z Q E P); auto.
  - (* write *) intros E0 R e1 a e2 T Ht1 IH1 Ht2 IH2 F Z Q E P -> Hsub Hfr. simpl.
    apply typing_record_write; eauto; apply (IH1 F Z Q E P); auto.
  - (* empty *) intros E0 R Hw Hs F Z Q E P -> Hsub Hfr. simpl.
    assert (WP : wf_typ E P) by (apply (proj1 (proj2 (sub_regular _ _ _ Hsub)))).
    apply typing_record_empty; eauto using wf_sig_subst_tb, wf_env_subst_tb.
  - (* exp *) intros E0 R a e r T Tr Hn Hr IHr Ht IHt F Z Q E P -> Hsub Hfr. simpl.
    apply typing_record_exp; eauto. rewrite record_dom_subst_tr. auto.
  - (* ref *) intros E0 R a l r T Tr Hn Hr IHr Hb F Z Q E P -> Hsub Hfr. simpl.
    rewrite <- (subst_tt_fresh Z P T); eauto.
    apply typing_record_ref; eauto. rewrite record_dom_subst_tr. auto.
Qed.

Lemma typing_through_subst_te : forall F Z Q E R e T P,
  typing (F ++ Z ~ bind_sub Q ++ E) R e T ->
  sub E P Q ->
  sig_fresh Z R ->
  typing (map (subst_tb Z P) F ++ E) R (subst_te Z P e) (subst_tt Z P T).
Proof. intros. eapply (proj1 typing_through_subst_te_aux); eauto. Qed.


(* ********************************************************************** *)
(** * Upward-closed shape invariants *)

Fixpoint Sup (P : bool -> typ -> Prop) (b : bool) (T : typ) {struct T} : Prop :=
  match T with
  | typ_top => True
  | typ_int T1 T2 => Sup P b T1 /\ Sup P b T2
  | typ_mut _ T1 => Sup P true T1
  | typ_arrow _ _ => P false T
  | typ_all _ _ => P false T
  | _ => P b T
  end.

Record sup_ok (E : env) (P : bool -> typ -> Prop) : Prop := {
  ok_fvar : forall b (X : atom), ~ P b (typ_fvar X);
  ok_mono : forall T, P false T -> P true T;
  ok_arrow : forall S1 S2 T1 T2,
    P false (typ_arrow S1 S2) -> sub E T1 S1 -> sub E S2 T2 -> P false (typ_arrow T1 T2);
  ok_all : forall L S1 S2 T1 T2,
    P false (typ_all S1 S2) -> sub E T1 S1 ->
    (forall X, X `notin` L -> sub (X ~ bind_sub T1 ++ E) (open_tt S2 X) (open_tt T2 X)) ->
    P false (typ_all T1 T2);
  ok_box : forall b T1 T2,
    P b (typ_box T1) -> sub E T1 T2 -> sub E T2 T1 -> P b (typ_box T2);
  ok_rec : forall b a T1 T2,
    P b (typ_record a T1) -> sub E T1 T2 -> sub E T2 T1 -> P b (typ_record a T2);
  ok_rorec : forall a T1 T2,
    P true (typ_record a T1) -> sub E T1 T2 -> P true (typ_record a T2)
}.

Lemma Sup_mono : forall E P T, sup_ok E P -> Sup P false T -> Sup P true T.
Proof.
  intros E P T Ok. induction T; simpl; intros H; intuition; apply (ok_mono E P Ok); auto.
Qed.

Lemma Sup_impl : forall (P Q : bool -> typ -> Prop),
  (forall b T, P b T -> Q b T) ->
  forall T b, Sup P b T -> Sup Q b T.
Proof.
  intros P Q HPQ T. induction T; intros b; simpl; intuition.
Qed.

Lemma Sup_merge : forall P Y m b,
  Sup P b (merge Y m) <-> Sup P true Y.
Proof.
  intros P Y. induction Y; intros m1 b; destruct m1; simpl; try tauto.
  rewrite IHY1, IHY2. tauto.
Qed.

Lemma Sup_nf : forall E P T,
  sup_ok E P -> wf_env E -> wf_typ E T ->
  forall b, Sup P b T <-> Sup P b (nf T).
Proof.
  intros E P T Ok HE WT. induction WT; intros b; simpl; try tauto.
  - (* arrow *)
    destruct (sub_nf E T1 HE WT1) as [A1 A2].
    destruct (sub_nf E T2 HE WT2) as [B1 B2].
    split; intros HP; eapply (ok_arrow E P Ok); eauto.
  - (* all *)
    destruct (sub_nf E T1 HE WT) as [A1 A2].
    split; intros HP.
    + apply (ok_all E P Ok (L `union` dom E) T1 T2); auto.
      intros X HX. unfold open_tt. rewrite open_nf_var.
      assert (W : wf_typ (X ~ bind_sub (nf T1) ++ E) (open_tt T2 X)).
      { rewrite_env (nil ++ X ~ bind_sub (nf T1) ++ E). eapply wf_typ_narrowing.
        simpl_env. apply H; auto. }
      apply sub_nf; auto. apply wf_env_sub; auto. apply wf_nf; auto.
    + apply (ok_all E P Ok (L `union` dom E) (nf T1) (nf T2)); auto.
      intros X HX. unfold open_tt. rewrite open_nf_var.
      apply sub_nf; auto.
  - (* box *)
    destruct (sub_nf E T HE WT) as [A1 A2].
    split; intros HP; eapply (ok_box E P Ok); eauto.
  - (* readonly *)
    rewrite Sup_merge. apply IHWT; auto.
  - (* int *)
    rewrite (IHWT1 Ok HE), (IHWT2 Ok HE). tauto.
  - (* record *)
    destruct (sub_nf E T1 HE WT) as [A1 A2].
    split; intros HP; eapply (ok_rec E P Ok); eauto.
Qed.

Lemma Sup_sub : forall E S T,
  sub E S T -> forall P, sup_ok E P -> forall b, Sup P b S -> Sup P b T.
Proof.
  intros E S T H. induction H; intros P Ok b HS; simpl in *; auto.
  - (* trans_tvar *) exfalso. eapply (ok_fvar E P Ok); eauto.
  - (* arrow *) eapply (ok_arrow E P Ok); eauto.
  - (* all *) eapply (ok_all E P Ok); eauto.
  - (* box *) eapply (ok_box E P Ok); eauto.
  - (* readonly_mutable *) apply IHsub; auto.
    destruct b; auto. eapply Sup_mono; eauto.
  - (* inter_left *) tauto.
  - (* inter_right *) tauto.
  - (* record *) eapply (ok_rec E P Ok); eauto.
  - (* readonly record *) eapply (ok_rorec E P Ok); eauto.
  - (* denormalize *)
    assert (HE : wf_env E) by (apply (proj1 (sub_regular _ _ _ H1))).
    apply (Sup_nf E P T2 Ok HE H0). apply IHsub; auto.
    apply (Sup_nf E P T1 Ok HE H). auto.
Qed.


Definition P_abs (E : env) (V S : typ) (b : bool) (T : typ) : Prop :=
  match T with
  | typ_arrow A B => sub E A V /\ sub E S B
  | _ => False
  end.

Definition P_tabs (E : env) (V S : typ) (b : bool) (T : typ) : Prop :=
  match T with
  | typ_all A B => sub E A V /\ exists L, forall X, X `notin` L ->
      sub (X ~ bind_sub A ++ E) (open_tt S X) (open_tt B X)
  | _ => False
  end.

Definition P_ref (E : env) (U : typ) (b : bool) (T : typ) : Prop :=
  match T with
  | typ_box B => if b then sub E U B else (sub E U B /\ sub E B U)
  | _ => False
  end.

Definition P_sref (E : env) (U : typ) (b : bool) (T : typ) : Prop :=
  match T with
  | typ_box B => b = true /\ sub E U B
  | _ => False
  end.

Definition P_rec (E : env) (R : sig) (r : rec_comp) (b : bool) (T : typ) : Prop :=
  match T with
  | typ_record a B => exists l U, record_lookup_ref a r = Some l /\
      Signatures.binds l (bind_sig U) R /\
      (if b then sub E U B else (sub E U B /\ sub E B U))
  | _ => False
  end.

Definition P_srec (E : env) (R : sig) (r : rec_comp) (b : bool) (T : typ) : Prop :=
  match T with
  | typ_record a B => b = true /\ exists l U, record_lookup_ref a r = Some l /\
      Signatures.binds l (bind_sig U) R /\ sub E U B
  | _ => False
  end.

Lemma P_abs_ok : forall E V S, sup_ok E (P_abs E V S).
Proof.
  intros. constructor; unfold P_abs; intros; simpl in *; auto.
  - destruct H. split; eapply sub_trans; eauto.
Qed.

Lemma P_tabs_ok : forall E V S, sup_ok E (P_tabs E V S).
Proof.
  intros. constructor; unfold P_tabs; intros; simpl in *; auto.
  destruct H as [Ha [L1 Hb]]. split; [eapply sub_trans; eauto|].
  exists (L `union` L1). intros X HX.
  eapply sub_trans; [|apply H1; auto].
  rewrite_env (nil ++ X ~ bind_sub T1 ++ E).
  eapply sub_narrowing; eauto. simpl_env. apply Hb; auto.
Qed.

Lemma P_ref_ok : forall E U, sup_ok E (P_ref E U).
Proof.
  intros. constructor; unfold P_ref; intros; simpl in *; auto.
  - destruct T; intuition.
  - destruct b; intuition (eapply sub_trans; eauto).
Qed.

Lemma P_sref_ok : forall E U, sup_ok E (P_sref E U).
Proof.
  intros. constructor; unfold P_sref; intros; simpl in *; auto.
  - destruct T; intuition.
  - intuition (eapply sub_trans; eauto).
Qed.

Lemma P_rec_ok : forall E R r, sup_ok E (P_rec E R r).
Proof.
  intros. constructor; unfold P_rec; intros; simpl in *; auto.
  - destruct T; auto. destruct H as [l [U [? [? [? ?]]]]]. exists l, U. auto.
  - destruct H as [l [U [? [? ?]]]]. exists l, U.
    destruct b; intuition (eapply sub_trans; eauto).
  - destruct H as [l [U [? [? ?]]]]. exists l, U.
    intuition (eapply sub_trans; eauto).
Qed.

Lemma P_srec_ok : forall E R r, sup_ok E (P_srec E R r).
Proof.
  intros. constructor; unfold P_srec; intros; simpl in *; auto.
  - destruct T; intuition.
  - destruct H as [? [l [U [? [? ?]]]]]. split; auto. exists l, U.
    intuition (eapply sub_trans; eauto).
  - destruct H as [? [l [U [? [? ?]]]]]. split; auto. exists l, U.
    intuition (eapply sub_trans; eauto).
Qed.

Lemma ref_to_sref : forall E U T b,
  Sup (P_ref E U) b T -> Sup (P_sref E U) true T.
Proof.
  intros E U T. induction T; intros b; simpl; unfold P_ref, P_sref; intuition eauto.
  destruct b; intuition.
Qed.

Lemma rec_to_srec : forall E R r T b,
  Sup (P_rec E R r) b T -> Sup (P_srec E R r) true T.
Proof.
  intros E R r T. induction T; intros b; simpl; unfold P_rec, P_srec; intuition eauto.
  destruct H as [l [U [? [? ?]]]]. exists l, U.
  destruct b; intuition.
Qed.

Lemma lookup_dom : forall a r l,
  record_lookup_ref a r = Some l -> a `in` record_dom r.
Proof.
  induction r; simpl; intros; try discriminate.
  destruct (a == a0); subst; try fsetdec.
  apply IHr in H. fsetdec.
Qed.

(* ********************************************************************** *)
(** * Inversion of value typing *)

Lemma inv_abs : forall E R e T, typing E R e T -> forall V e1, e = exp_abs V e1 ->
  exists S L, (forall x, x `notin` L -> typing (x ~ bind_typ V ++ E) R (open_ee e1 x) S) /\
     Sup (P_abs E V S) false T.
Proof.
  intros E R e T H. induction H; intros V0 e0 Heq; try discriminate.
  - inversion Heq; subst. exists T1, L. split; auto. simpl.
    assert (W : wf_typ E (typ_arrow V0 T1)) by (eapply typing_wf_typ; eapply typing_abs; eauto).
    inversion W; subst. split; apply sub_reflexivity; eauto.
  - destruct (IHtyping V0 e0 Heq) as [S0 [L [Hb Hs]]]. exists S0, L. split; auto.
    eapply Sup_sub; eauto. apply P_abs_ok.
Qed.

Lemma inv_tabs : forall E R e T, typing E R e T -> forall V e1, e = exp_tabs V e1 ->
  exists S L, (forall X, X `notin` L ->
       typing (X ~ bind_sub V ++ E) R (open_te e1 X) (open_tt S X)) /\
     Sup (P_tabs E V S) false T.
Proof.
  intros E R e T H. induction H; intros V0 e0 Heq; try discriminate.
  - inversion Heq; subst. exists T1, L. split; auto. simpl.
    assert (W : wf_typ E (typ_all V0 T1)) by (eapply typing_wf_typ; eapply typing_tabs; eauto).
    split; [apply sub_reflexivity; eauto; inversion W; auto|].
    exists L. intros X HX. apply sub_reflexivity; [eapply typing_wf_env|eapply typing_wf_typ]; apply H0; auto.
  - destruct (IHtyping V0 e0 Heq) as [S0 [L [Hb Hs]]]. exists S0, L. split; auto.
    eapply Sup_sub; eauto. apply P_tabs_ok.
Qed.

Lemma inv_ref : forall E R e T, typing E R e T -> forall l, e = exp_ref l ->
  exists U, Signatures.binds l (bind_sig U) R /\ Sup (P_ref E U) false T.
Proof.
  intros E R e T H. induction H; intros l0 Heq; try discriminate.
  - destruct (IHtyping l0 Heq) as [U [Hb Hs]]. exists U. split; auto.
    eapply Sup_sub; eauto. apply P_ref_ok.
  - inversion Heq; subst. exists T. split; auto. simpl.
    assert (wf_typ E T) by (eapply wf_sig_binds; eauto).
    split; apply sub_reflexivity; auto.
Qed.

Lemma inv_sref : forall E R e T, typing E R e T -> forall l, e = exp_seal (exp_ref l) ->
  exists U, Signatures.binds l (bind_sig U) R /\ Sup (P_sref E U) false T.
Proof.
  intros E R e T H. induction H; intros l0 Heq; try discriminate.
  - destruct (IHtyping l0 Heq) as [U [Hb Hs]]. exists U. split; auto.
    eapply Sup_sub; eauto. apply P_sref_ok.
  - inversion Heq; subst.
    destruct (inv_ref _ _ _ _ H l0 eq_refl) as [U [Hb Hs]]. exists U. split; auto.
    simpl. eapply ref_to_sref; eauto.
Qed.

Lemma rec_comp_sup : forall E R r T,
  typing_record_comp E R r T -> value_record_comp r -> Sup (P_rec E R r) false T.
Proof.
  intros E R r T H. induction H; intros Hv; simpl; auto.
  - inversion Hv.
  - inversion Hv; subst.
    assert (Hs : wf_sig E R) by (eapply typing_record_wf_sig; eauto).
    assert (wf_typ E T) by (eapply wf_sig_binds; eauto).
    assert (wf_env E) by (apply (wf_sig_wf_env E R); auto).
    split.
    + unfold P_rec. exists l, T. simpl. destruct (a == a); [|congruence].
      split; auto. split; auto. split; apply sub_reflexivity; auto.
    + eapply Sup_impl; [|apply IHtyping_record_comp; auto].
      intros b T0. unfold P_rec. destruct T0; auto.
      intros [l0 [U [Hl [Hb Hs']]]]. exists l0, U. split; auto.
      simpl. destruct (a0 == a); subst; auto.
      apply lookup_dom in Hl. contradiction.
Qed.

Lemma inv_rec : forall E R e T, typing E R e T -> forall r, e = exp_record r ->
  value_record_comp r -> Sup (P_rec E R r) false T.
Proof.
  intros E R e T H. induction H; intros r0 Heq Hv; try discriminate.
  - eapply Sup_sub; eauto. apply P_rec_ok.
  - inversion Heq; subst. apply rec_comp_sup; auto.
Qed.

Lemma inv_srec : forall E R e T, typing E R e T -> forall r, e = exp_seal (exp_record r) ->
  value_record_comp r -> Sup (P_srec E R r) false T.
Proof.
  intros E R e T H. induction H; intros r0 Heq Hv; try discriminate.
  - eapply Sup_sub; eauto. apply P_srec_ok.
  - inversion Heq; subst. simpl. eapply rec_to_srec.
    eapply inv_rec; eauto.
Qed.

(* ********************************************************************** *)
(** * Canonical forms *)

Ltac sup_contra :=
  match goal with
  | H : typing _ _ (exp_abs _ _) _ |- _ =>
      let S := fresh in let L := fresh in let Hb := fresh in let Hs := fresh in
      destruct (inv_abs _ _ _ _ H _ _ eq_refl) as [S [L [Hb Hs]]]; simpl in Hs; unfold P_abs in Hs;
      solve [intuition]
  | H : typing _ _ (exp_tabs _ _) _ |- _ =>
      let S := fresh in let L := fresh in let Hb := fresh in let Hs := fresh in
      destruct (inv_tabs _ _ _ _ H _ _ eq_refl) as [S [L [Hb Hs]]]; simpl in Hs; unfold P_tabs in Hs;
      solve [intuition]
  | H : typing _ _ (exp_ref _) _ |- _ =>
      let U := fresh in let Hb := fresh in let Hs := fresh in
      destruct (inv_ref _ _ _ _ H _ eq_refl) as [U [Hb Hs]]; simpl in Hs; unfold P_ref in Hs;
      solve [intuition]
  | H : typing _ _ (exp_seal (exp_ref _)) _ |- _ =>
      let U := fresh in let Hb := fresh in let Hs := fresh in
      destruct (inv_sref _ _ _ _ H _ eq_refl) as [U [Hb Hs]]; simpl in Hs; unfold P_sref in Hs;
      solve [intuition; discriminate]
  | H : typing _ _ (exp_record ?r) _, Hv : value_record_comp ?r |- _ =>
      let Hs := fresh in
      pose proof (inv_rec _ _ _ _ H _ eq_refl Hv) as Hs; simpl in Hs; unfold P_rec in Hs;
      solve [intuition]
  | H : typing _ _ (exp_seal (exp_record ?r)) _, Hv : value_record_comp ?r |- _ =>
      let Hs := fresh in
      pose proof (inv_srec _ _ _ _ H _ eq_refl Hv) as Hs; simpl in Hs; unfold P_srec in Hs;
      solve [intuition; discriminate]
  end.

Lemma canonical_arrow : forall E R v A B,
  value v -> typing E R v (typ_arrow A B) -> exists V e1, v = exp_abs V e1.
Proof. intros E R v A B Hv Ht. inversion Hv; subst; eauto; sup_contra. Qed.

Lemma canonical_all : forall E R v A B,
  value v -> typing E R v (typ_all A B) -> exists V e1, v = exp_tabs V e1.
Proof. intros E R v A B Hv Ht. inversion Hv; subst; eauto; sup_contra. Qed.

Lemma canonical_box : forall E R v T,
  value v -> typing E R v (typ_box T) -> exists l, v = exp_ref l.
Proof. intros E R v T Hv Ht. inversion Hv; subst; eauto; sup_contra. Qed.

Lemma canonical_robox : forall E R v T,
  value v -> typing E R v (typ_mut mut_readonly (typ_box T)) ->
  exists l, v = exp_ref l \/ v = exp_seal (exp_ref l).
Proof. intros E R v T Hv Ht. inversion Hv; subst; eauto; sup_contra. Qed.

Lemma canonical_rec : forall E R v a T,
  value v -> typing E R v (typ_record a T) ->
  exists r, v = exp_record r /\ value_record_comp r.
Proof. intros E R v a T Hv Ht. inversion Hv; subst; eauto; sup_contra. Qed.

Lemma canonical_rorec : forall E R v a T,
  value v -> typing E R v (typ_mut mut_readonly (typ_record a T)) ->
  exists r, (v = exp_record r \/ v = exp_seal (exp_record r)) /\ value_record_comp r.
Proof. intros E R v a T Hv Ht. inversion Hv; subst; eauto; sup_contra. Qed.


(* ********************************************************************** *)
(** * Stores *)

Lemma typing_store_wf : forall E R s, typing_store E R s -> well_formed_store s.
Proof.
  intros E R s H l v Hm. destruct (proj2 (H l) v Hm) as [T [Hv _]]. auto.
Qed.

Lemma fresh_label_not_mapsto : forall (s : store) v,
  ~ LabelMapImpl.MapsTo (fresh_label_for_store s) v s.
Proof.
  intros s v Hm. apply LabelMapImpl.elements_1 in Hm.
  unfold fresh_label_for_store in *.
  apply (Label.fresh_not_in (List.map fst (LabelMapImpl.elements s))).
  apply InA_alt in Hm. destruct Hm as [[k w] [[Heq1 Heq2] Hin]].
  simpl in Heq1, Heq2. rewrite Heq1.
  apply in_map_iff. exists (k, w). auto.
Qed.

Lemma store_lookup : forall E R s l U v,
  typing_store E R s -> Signatures.binds l (bind_sig U) R ->
  LabelMapImpl.MapsTo l v s -> typing E R v U.
Proof.
  intros E R s l U v Hs Hb Hm. destruct (proj1 (Hs l) U Hb) as [v' [Hm' [Ht _]]].
  rewrite (LabelMapFacts.MapsTo_fun Hm Hm'). auto.
Qed.

Lemma store_update : forall E R s l U v,
  typing_store E R s -> wf_sig E R ->
  Signatures.binds l (bind_sig U) R -> typing E R v U -> value v ->
  typing_store E R (LabelMapImpl.add l v s).
Proof.
  intros E R s l U v Hs Hw Hb Ht Hv l0. split.
  - intros T Hb0. destruct (l == l0).
    + subst. assert (T = U) by (eapply wf_sig_binds_unique; eauto). subst.
      exists v. split; auto. apply LabelMapImpl.add_1; auto.
    + destruct (proj1 (Hs l0) T Hb0) as [v0 [Hm [Ht0 Hv0]]].
      exists v0. split; auto. apply LabelMapImpl.add_2; auto.
  - intros v0 Hm. apply LabelMapFacts.add_mapsto_iff in Hm.
    destruct Hm as [[Heq Hveq]|[Hneq Hm]].
    + subst. exists U. auto.
    + apply (proj2 (Hs l0) v0 Hm).
Qed.

Lemma fresh_label_not_in_sig : forall E R s,
  typing_store E R s -> LabelSetImpl.notin (fresh_label_for_store s) (Signatures.dom R).
Proof.
  intros E R s Hs Hin.
  apply Signatures.binds_In_inv in Hin. destruct Hin as [[T] Hb].
  destruct (proj1 (Hs _) T Hb) as [v [Hm _]].
  eapply fresh_label_not_mapsto; eauto.
Qed.

Lemma store_alloc : forall E R s v T,
  typing_store E R s -> wf_sig E R -> typing E R v T -> value v ->
  wf_sig E (fresh_label_for_store s ~ bind_sig T ++ R) /\
  typing_store E (fresh_label_for_store s ~ bind_sig T ++ R)
    (LabelMapImpl.add (fresh_label_for_store s) v s).
Proof.
  intros E R s v T Hs Hw Ht Hv.
  set (l := fresh_label_for_store s).
  assert (Hw' : wf_sig E (l ~ bind_sig T ++ R)).
  { apply wf_sig_typ; eauto. eapply fresh_label_not_in_sig; eauto. }
  split; auto.
  intros l0. split.
  - intros T0 Hb0. simpl in Hb0. destruct Hb0 as [Hb0|Hb0].
    + inversion Hb0; subst. exists v. split; [apply LabelMapImpl.add_1; auto|].
      split; auto. apply typing_sig_weakening; auto.
    + destruct (proj1 (Hs l0) T0 Hb0) as [v0 [Hm [Ht0 Hv0]]].
      exists v0. split.
      * apply LabelMapImpl.add_2; auto. intro; subst.
        eapply fresh_label_not_mapsto; eauto.
      * split; auto. apply typing_sig_weakening; auto.
  - intros v0 Hm. apply LabelMapFacts.add_mapsto_iff in Hm.
    destruct Hm as [[Heq Hveq]|[Hneq Hm]].
    + subst. exists T. split; auto. split.
      * apply typing_sig_weakening; auto.
      * simpl. auto.
    + destruct (proj2 (Hs l0) v0 Hm) as [T0 [Hv0 [Ht0 Hb0]]].
      exists T0. split; auto. split.
      * apply typing_sig_weakening; auto.
      * simpl. auto.
Qed.

(* ********************************************************************** *)
(** * Preservation for individual redexes *)

Lemma typing_ro : forall E R v T,
  typing E R v T -> typing E R v (typ_mut mut_readonly T).
Proof.
  intros. apply typing_sub with (S := T); eauto.
  apply sub_readonly_mutable. apply sub_reflexivity; eauto.
Qed.

Lemma pres_beta : forall E R V e1 v2 T1 T2,
  typing E R (exp_abs V e1) (typ_arrow T1 T2) -> typing E R v2 T1 ->
  typing E R (open_ee e1 v2) T2.
Proof.
  intros E R V e1 v2 T1 T2 H H2.
  destruct (inv_abs _ _ _ _ H _ _ eq_refl) as [S [L [Hb Hs]]].
  simpl in Hs. destruct Hs as [HT1 HS].
  pick fresh x. rewrite (subst_ee_intro x); auto.
  apply typing_sub with (S := S); eauto.
  apply (typing_through_subst_ee nil x V E R); [apply Hb; auto|].
  apply typing_sub with (S := T1); eauto.
Qed.

Lemma pres_tbeta : forall E R V e1 T T1 T2,
  typing E R (exp_tabs V e1) (typ_all T1 T2) -> sub E T T1 ->
  typing E R (open_te e1 T) (open_tt T2 T).
Proof.
  intros E R V e1 T T1 T2 H Hsub.
  destruct (inv_tabs _ _ _ _ H _ _ eq_refl) as [S [L [Hb Hs]]].
  simpl in Hs. destruct Hs as [HT1 [L2 HS]].
  assert (Hw : wf_sig E R) by eauto.
  pick fresh X. rewrite (subst_te_intro X); auto. rewrite (subst_tt_intro X T2); auto.
  apply typing_sub with (S := subst_tt X T (open_tt S X)); auto.
  - apply (typing_through_subst_te nil X V E R); [apply Hb; auto| eapply sub_trans; eauto|].
    intros l U HbU. eapply notin_fv_wf; [eapply wf_sig_binds; eauto|auto].
  - apply (sub_through_subst_tt T1 nil E X); auto. apply HS; auto.
Qed.

Lemma pres_let : forall L E R e2 v1 T1 T2,
  typing E R v1 T1 ->
  (forall x, x `notin` L -> typing (x ~ bind_typ T1 ++ E) R (open_ee e2 x) T2) ->
  typing E R (open_ee e2 v1) T2.
Proof.
  intros L E R e2 v1 T1 T2 H1 H2.
  pick fresh x. rewrite (subst_ee_intro x); auto.
  apply (typing_through_subst_ee nil x T1 E R); auto. apply H2. auto.
Qed.

Lemma pres_unbox : forall E R s l v T,
  typing E R (exp_ref l) (typ_box T) -> typing_store E R s ->
  LabelMapImpl.MapsTo l v s -> typing E R v T.
Proof.
  intros E R s l v T H Hs Hm.
  destruct (inv_ref _ _ _ _ H _ eq_refl) as [U [Hb HU]]. simpl in HU. destruct HU.
  apply typing_sub with (S := U); eauto. eapply store_lookup; eauto.
Qed.

Lemma pres_unbox_ro : forall E R s l v T,
  typing E R (exp_ref l) (typ_mut mut_readonly (typ_box T)) -> typing_store E R s ->
  LabelMapImpl.MapsTo l v s -> typing E R v (typ_mut mut_readonly T).
Proof.
  intros E R s l v T H Hs Hm.
  destruct (inv_ref _ _ _ _ H _ eq_refl) as [U [Hb HU]]. simpl in HU.
  apply typing_sub with (S := U); eauto.
  - eapply store_lookup; eauto.
  - apply sub_readonly_mutable; auto.
Qed.

Lemma pres_unbox_sealed_ro : forall E R s l v T,
  typing E R (exp_seal (exp_ref l)) (typ_mut mut_readonly (typ_box T)) -> typing_store E R s ->
  LabelMapImpl.MapsTo l v s -> typing E R (exp_seal v) (typ_mut mut_readonly T).
Proof.
  intros E R s l v T H Hs Hm.
  destruct (inv_sref _ _ _ _ H _ eq_refl) as [U [Hb HU]]. simpl in HU. destruct HU as [_ HU].
  apply typing_sub with (S := typ_mut mut_readonly U); eauto.
  - apply typing_seal. eapply store_lookup; eauto.
  - apply sub_readonly; auto.
Qed.

Lemma pres_sealed_box_contra : forall E R l T,
  typing E R (exp_seal (exp_ref l)) (typ_box T) -> False.
Proof.
  intros E R l T H.
  destruct (inv_sref _ _ _ _ H _ eq_refl) as [U [Hb HU]]. simpl in HU. destruct HU. discriminate.
Qed.

Lemma pres_set : forall E R s l v1 v2 T,
  typing E R (exp_ref l) (typ_box T) -> typing E R v2 T -> value v2 ->
  typing_store E R s -> LabelMapImpl.MapsTo l v1 s ->
  typing E R v1 T /\ typing_store E R (LabelMapImpl.add l v2 s).
Proof.
  intros E R s l v1 v2 T H H2 Hv Hs Hm.
  destruct (inv_ref _ _ _ _ H _ eq_refl) as [U [Hb HU]]. simpl in HU. destruct HU.
  split.
  - apply typing_sub with (S := U); eauto. eapply store_lookup; eauto.
  - eapply store_update; eauto. apply typing_sub with (S := T); eauto.
Qed.

Lemma pres_read : forall E R s r a l v T,
  value_record_comp r -> record_lookup_ref a r = Some l ->
  typing E R (exp_record r) (typ_record a T) -> typing_store E R s ->
  LabelMapImpl.MapsTo l v s -> typing E R v T.
Proof.
  intros E R s r a l v T Hv Hl H Hs Hm.
  pose proof (inv_rec _ _ _ _ H _ eq_refl Hv) as HU. simpl in HU.
  destruct HU as [l' [U [Hl' [Hb [HU1 HU2]]]]].
  rewrite Hl in Hl'. inversion Hl'; subst.
  apply typing_sub with (S := U); eauto. eapply store_lookup; eauto.
Qed.

Lemma pres_read_ro : forall E R s r a l v T,
  value_record_comp r -> record_lookup_ref a r = Some l ->
  typing E R (exp_record r) (typ_mut mut_readonly (typ_record a T)) -> typing_store E R s ->
  LabelMapImpl.MapsTo l v s -> typing E R v (typ_mut mut_readonly T).
Proof.
  intros E R s r a l v T Hv Hl H Hs Hm.
  pose proof (inv_rec _ _ _ _ H _ eq_refl Hv) as HU. simpl in HU.
  destruct HU as [l' [U [Hl' [Hb HU1]]]].
  rewrite Hl in Hl'. inversion Hl'; subst.
  apply typing_sub with (S := U); eauto.
  - eapply store_lookup; eauto.
  - apply sub_readonly_mutable; auto.
Qed.

Lemma pres_sealed_read_contra : forall E R r a T,
  value_record_comp r ->
  typing E R (exp_seal (exp_record r)) (typ_record a T) -> False.
Proof.
  intros E R r a T Hv H.
  pose proof (inv_srec _ _ _ _ H _ eq_refl Hv) as HU. simpl in HU.
  destruct HU. discriminate.
Qed.

Lemma pres_sealed_read_ro : forall E R s r a l v T,
  value_record_comp r -> record_lookup_ref a r = Some l ->
  typing E R (exp_seal (exp_record r)) (typ_mut mut_readonly (typ_record a T)) ->
  typing_store E R s ->
  LabelMapImpl.MapsTo l v s -> typing E R (exp_seal v) (typ_mut mut_readonly T).
Proof.
  intros E R s r a l v T Hv Hl H Hs Hm.
  pose proof (inv_srec _ _ _ _ H _ eq_refl Hv) as HU. simpl in HU.
  destruct HU as [_ [l' [U [Hl' [Hb HU1]]]]].
  rewrite Hl in Hl'. inversion Hl'; subst.
  apply typing_sub with (S := typ_mut mut_readonly U); eauto.
  - apply typing_seal. eapply store_lookup; eauto.
  - apply sub_readonly; auto.
Qed.

Lemma pres_write : forall E R s r a l v1 v2 T,
  value_record_comp r -> record_lookup_ref a r = Some l ->
  typing E R (exp_record r) (typ_record a T) -> typing E R v2 T -> value v2 ->
  typing_store E R s -> LabelMapImpl.MapsTo l v1 s ->
  typing E R v1 T /\ typing_store E R (LabelMapImpl.add l v2 s).
Proof.
  intros E R s r a l v1 v2 T Hv Hl H H2 Hv2 Hs Hm.
  pose proof (inv_rec _ _ _ _ H _ eq_refl Hv) as HU. simpl in HU.
  destruct HU as [l' [U [Hl' [Hb [HU1 HU2]]]]].
  rewrite Hl in Hl'. inversion Hl'; subst.
  split.
  - apply typing_sub with (S := U); eauto. eapply store_lookup; eauto.
  - eapply store_update; eauto. apply typing_sub with (S := T); eauto.
Qed.


(* ********************************************************************** *)
(** * Preservation *)

Ltac pres_congr IH :=
  match goal with
  | Hst : typing_store _ _ _, H : red _ _ _ _ |- _ =>
      let R' := fresh "R'" in let Hw := fresh "Hw" in
      let Ht := fresh "Ht" in let Hs' := fresh "Hst'" in
      destruct (IH _ _ _ Hst H) as [R' [Hw [Ht Hs']]];
      exists R'; split; [exact Hw|]; split; [|exact Hs']
  | Hst : typing_store _ _ _, H : red_record_comp _ _ _ _ |- _ =>
      let R' := fresh "R'" in let Hw := fresh "Hw" in
      let Ht := fresh "Ht" in let Hs' := fresh "Hst'" in
      destruct (IH _ _ _ Hst H) as [R' [Hw [Ht Hs']]];
      exists R'; split; [exact Hw|]; split; [|exact Hs']
  end.

Lemma red_record_dom : forall r s r' s',
  red_record_comp r s r' s' -> record_dom r' = record_dom r.
Proof. intros r s r' s' H. induction H; simpl; congruence. Qed.

Lemma preservation_aux :
  (forall E R e T, typing E R e T -> forall s e' s', typing_store E R s -> red e s e' s' ->
     exists R', wf_sig E (R' ++ R) /\ typing E (R' ++ R) e' T /\ typing_store E (R' ++ R) s') /\
  (forall E R r T, typing_record_comp E R r T -> forall s r' s', typing_store E R s ->
     red_record_comp r s r' s' ->
     exists R', wf_sig E (R' ++ R) /\ typing_record_comp E (R' ++ R) r' T /\
       typing_store E (R' ++ R) s').
Proof.
  apply typing_typing_record_comp_mut.
  - (* var *) intros E R x T Hw Hs Hb s e' s' Hst Hred. inversion Hred.
  - (* abs *) intros L E R V e1 T1 Hs Hty IH s e' s' Hst Hred. inversion Hred.
  - (* app *) intros T1 E R e1 e2 T2 Hs Ht1 IH1 Ht2 IH2 s e' s' Hst Hred.
    inversion Hred; subst; clear Hred.
    + pres_congr IH1. eapply typing_app; eauto using typing_sig_weakening.
    + pres_congr IH2. eapply typing_app; eauto using typing_sig_weakening.
    + exists nil. simpl. split; auto. split; auto. eapply pres_beta; eauto.
  - (* tabs *) intros L E R V e1 T1 Hs Hty IH s e' s' Hst Hred. inversion Hred.
  - (* tapp *) intros T1 E R e1 T T2 Hs Ht IH Hsub s e' s' Hst Hred.
    inversion Hred; subst; clear Hred.
    + pres_congr IH. eapply typing_tapp; eauto.
    + exists nil. simpl. split; auto. split; auto. eapply pres_tbeta; eauto.
  - (* sub *) intros S E R e T Hs Ht IH Hsub s e' s' Hst Hred.
    destruct (IH _ _ _ Hst Hred) as [R' [Hw [Ht' Hst']]].
    exists R'. split; auto. split; auto. eapply typing_sub; eauto.
  - (* let *) intros L T1 T2 e1 e2 E R Hs Ht1 IH1 Ht2 IH2 s e' s' Hst Hred.
    inversion Hred; subst; clear Hred.
    + pres_congr IH1.
      apply typing_let with (L := L `union` dom E) (T1 := T1); auto.
      intros x Hx. apply typing_sig_weakening; [apply Ht2; auto|].
      apply wf_sig_weaken_head; auto. eapply typing_wf_env. apply Ht2; auto.
    + exists nil. simpl. split; auto. split; auto. eapply pres_let; eauto.
  - (* box *) intros E R e T Hs Ht IH s e' s' Hst Hred.
    inversion Hred; subst; clear Hred.
    + pres_congr IH. apply typing_box; auto.
    + match goal with Hv : value ?v |- _ =>
        destruct (store_alloc E R s v T Hst Hs Ht Hv) as [Hw' Hst'] end.
      eexists. split; [exact Hw'|]. split; [|exact Hst'].
      apply typing_ref; eauto; simpl; auto.
  - (* unbox *) intros E R e T Hs Ht IH s e' s' Hst Hred.
    inversion Hred; subst; clear Hred.
    + pres_congr IH. apply typing_unbox; auto.
    + exists nil. simpl. split; auto. split; auto. eapply pres_unbox; eauto.
    + exfalso. eapply pres_sealed_box_contra; eauto.
  - (* set_box *) intros E R e1 e2 T Hs Ht1 IH1 Ht2 IH2 s e' s' Hst Hred.
    inversion Hred; subst; clear Hred.
    + pres_congr IH1. eapply typing_set_box; eauto using typing_sig_weakening.
    + pres_congr IH2. eapply typing_set_box; eauto using typing_sig_weakening.
    + exists nil. simpl. split; auto. eapply pres_set; eauto.
  - (* ref *) intros E R l T Hw Hs Hb s e' s' Hst Hred. inversion Hred.
  - (* seal *) intros E R e T Ht IH s e' s' Hst Hred.
    inversion Hred; subst; clear Hred.
    + pres_congr IH. apply typing_seal; auto.
    + exists nil. simpl. split; eauto. split; auto. apply typing_ro; auto.
    + exists nil. simpl. split; eauto. split; auto. apply typing_ro; auto.
    + exists nil. simpl. split; eauto. split; auto. apply typing_ro; auto.
    + exists nil. simpl. split; eauto. split; auto. apply typing_ro; auto.
  - (* unbox_ro *) intros E R e T Ht IH s e' s' Hst Hred.
    inversion Hred; subst; clear Hred.
    + pres_congr IH. apply typing_unbox_readonly; auto.
    + exists nil. simpl. split; eauto. split; auto. eapply pres_unbox_ro; eauto.
    + exists nil. simpl. split; eauto. split; auto. eapply pres_unbox_sealed_ro; eauto.
  - (* record *) intros E R r T Ht IH s e' s' Hst Hred.
    inversion Hred; subst; clear Hred.
    pres_congr IH. apply typing_record; auto.
  - (* read *) intros E R e a T Ht IH s e' s' Hst Hred.
    inversion Hred; subst; clear Hred.
    + pres_congr IH. apply typing_record_read; auto.
    + exists nil. simpl. split; eauto. split; auto. eapply pres_read; eauto.
    + exfalso. eapply pres_sealed_read_contra; eauto.
  - (* read_ro *) intros E R e a T Ht IH s e' s' Hst Hred.
    inversion Hred; subst; clear Hred.
    + pres_congr IH. apply typing_record_read_readonly; auto.
    + exists nil. simpl. split; eauto. split; auto. eapply pres_read_ro; eauto.
    + exists nil. simpl. split; eauto. split; auto. eapply pres_sealed_read_ro; eauto.
  - (* write *) intros E R e1 a e2 T Ht1 IH1 Ht2 IH2 s e' s' Hst Hred.
    inversion Hred; subst; clear Hred.
    + pres_congr IH1. apply typing_record_write; auto. apply typing_sig_weakening; auto.
    + pres_congr IH2. apply typing_record_write; auto. apply typing_sig_weakening; auto.
    + exists nil. simpl. split; eauto. eapply pres_write; eauto.
  - (* empty *) intros E R Hw Hs s r' s' Hst Hred. inversion Hred.
  - (* exp *) intros E R a e r T Tr Hn Hr IHr Ht IHt s r' s' Hst Hred.
    inversion Hred; subst; clear Hred.
    + pres_congr IHt. apply typing_record_exp; auto.
      apply typing_record_sig_weakening; auto.
    + assert (Hs : wf_sig E R) by eauto.
      match goal with Hv : value ?v |- _ =>
        destruct (store_alloc E R s v T Hst Hs Ht Hv) as [Hw' Hst'] end.
      eexists. split; [exact Hw'|]. split; [|exact Hst'].
      apply typing_record_ref; auto; try (apply typing_record_sig_weakening; auto); simpl; auto.
  - (* ref *) intros E R a l r T Tr Hn Hr IHr Hb s r' s' Hst Hred.
    inversion Hred; subst; clear Hred.
    pres_congr IHr. apply typing_record_ref; auto.
    match goal with H : red_record_comp r _ _ _ |- _ => rewrite (red_record_dom _ _ _ _ H) end. auto.
Qed.


(* ********************************************************************** *)
(** * Progress *)

Lemma store_has : forall E R s l U,
  typing_store E R s -> Signatures.binds l (bind_sig U) R ->
  exists v, LabelMapImpl.MapsTo l v s /\ value v.
Proof.
  intros E R s l U Hs Hb. destruct (proj1 (Hs l) U Hb) as [v [Hm [_ Hv]]]. eauto.
Qed.

Lemma progress_aux :
  (forall E R e T, typing E R e T -> E = empty -> forall s, typing_store empty R s ->
     value e \/ exists e' s', red e s e' s') /\
  (forall E R r T, typing_record_comp E R r T -> E = empty -> forall s, typing_store empty R s ->
     value_record_comp r \/ exists r' s', red_record_comp r s r' s').
Proof.
  apply typing_typing_record_comp_mut.
  - (* var *) intros E R x T Hw Hs Hb HE s Hst. subst. inversion Hb.
  - (* abs *) intros L E R V e1 T1 Hs Hty IH HE s Hst. subst.
    left. apply value_abs. eapply typing_expr. eapply typing_abs; eauto.
  - (* app *) intros T1 E R e1 e2 T2 Hs Ht1 IH1 Ht2 IH2 HE s Hst. subst.
    right. destruct (IH1 eq_refl s Hst) as [Hv1|[e1' [s' Hr]]].
    + destruct (IH2 eq_refl s Hst) as [Hv2|[e2' [s' Hr]]].
      * destruct (canonical_arrow _ _ _ _ _ Hv1 Ht1) as [V [e0 ->]].
        exists (open_ee e0 e2), s. apply red_abs; eauto using typing_store_wf.
      * exists (exp_app e1 e2'), s'. apply red_app_2; auto.
    + exists (exp_app e1' e2), s'. apply red_app_1; eauto.
  - (* tabs *) intros L E R V e1 T1 Hs Hty IH HE s Hst. subst.
    left. apply value_tabs. eapply typing_expr. eapply typing_tabs; eauto.
  - (* tapp *) intros T1 E R e1 T T2 Hs Ht IH Hsub HE s Hst. subst.
    assert (TT : type T).
    { eapply type_from_wf_typ. apply (proj1 (proj2 (sub_regular _ _ _ Hsub))). }
    right. destruct (IH eq_refl s Hst) as [Hv1|[e1' [s' Hr]]].
    + destruct (canonical_all _ _ _ _ _ Hv1 Ht) as [V [e0 ->]].
      exists (open_te e0 T), s. apply red_tabs; eauto using typing_store_wf.
    + exists (exp_tapp e1' T), s'. apply red_tapp; auto.
  - (* sub *) intros S E R e T Hs Ht IH Hsub HE s Hst. subst. auto.
  - (* let *) intros L T1 T2 e1 e2 E R Hs Ht1 IH1 Ht2 IH2 HE s Hst. subst.
    assert (Hb : body_e e2).
    { exists L. intros x Hx. eapply typing_expr. apply Ht2; auto. }
    right. destruct (IH1 eq_refl s Hst) as [Hv1|[e1' [s' Hr]]].
    + exists (open_ee e2 e1), s. apply red_let; eauto using typing_store_wf.
    + exists (exp_let e1' e2), s'. apply red_let_1; auto.
  - (* box *) intros E R e T Hs Ht IH HE s Hst. subst.
    right. destruct (IH eq_refl s Hst) as [Hv|[e' [s' Hr]]].
    + exists (exp_ref (fresh_label_for_store s)), (LabelMapImpl.add (fresh_label_for_store s) e s).
      apply red_box_ref; eauto using typing_store_wf.
    + exists (exp_box e'), s'. apply red_box_1; auto.
  - (* unbox *) intros E R e T Hs Ht IH HE s Hst. subst.
    right. destruct (IH eq_refl s Hst) as [Hv|[e' [s' Hr]]].
    + destruct (canonical_box _ _ _ _ Hv Ht) as [l ->].
      destruct (inv_ref _ _ _ _ Ht _ eq_refl) as [U [Hb _]].
      destruct (store_has _ _ _ _ _ Hst Hb) as [v [Hm Hv']].
      exists v, s. apply red_unbox_ref; eauto using typing_store_wf.
    + exists (exp_unbox e'), s'. apply red_unbox_1; auto.
  - (* set_box *) intros E R e1 e2 T Hs Ht1 IH1 Ht2 IH2 HE s Hst. subst.
    right. destruct (IH1 eq_refl s Hst) as [Hv1|[e1' [s' Hr]]].
    + destruct (IH2 eq_refl s Hst) as [Hv2|[e2' [s' Hr]]].
      * destruct (canonical_box _ _ _ _ Hv1 Ht1) as [l ->].
        destruct (inv_ref _ _ _ _ Ht1 _ eq_refl) as [U [Hb _]].
        destruct (store_has _ _ _ _ _ Hst Hb) as [v [Hm Hv']].
        exists v, (LabelMapImpl.add l e2 s). apply red_set_box_ref; eauto using typing_store_wf.
      * exists (exp_set_box e1 e2'), s'. apply red_set_box_2; auto.
    + exists (exp_set_box e1' e2), s'. apply red_set_box_1; eauto.
  - (* ref *) intros E R l T Hw Hs Hb HE s Hst. left. auto.
  - (* seal *) intros E R e T Ht IH HE s Hst. subst.
    destruct (IH eq_refl s Hst) as [Hv|[e' [s' Hr]]].
    + inversion Hv; subst.
      * right. exists (exp_abs T0 e1), s. apply red_seal_abs; eauto using typing_store_wf.
      * right. exists (exp_tabs T0 e1), s. apply red_seal_tabs; eauto using typing_store_wf.
      * left. auto.
      * right. exists (exp_seal (exp_ref l)), s. apply red_seal_sealed_ref; eauto using typing_store_wf.
      * left. auto.
      * right. exists (exp_seal (exp_record r)), s.
        apply red_seal_sealed_record; eauto using typing_store_wf.
    + right. exists (exp_seal e'), s'. apply red_seal_1; auto.
  - (* unbox_ro *) intros E R e T Ht IH HE s Hst. subst.
    right. destruct (IH eq_refl s Hst) as [Hv|[e' [s' Hr]]].
    + destruct (canonical_robox _ _ _ _ Hv Ht) as [l [->| ->]].
      * destruct (inv_ref _ _ _ _ Ht _ eq_refl) as [U [Hb _]].
        destruct (store_has _ _ _ _ _ Hst Hb) as [v [Hm Hv']].
        exists v, s. apply red_unbox_ref; eauto using typing_store_wf.
      * destruct (inv_sref _ _ _ _ Ht _ eq_refl) as [U [Hb _]].
        destruct (store_has _ _ _ _ _ Hst Hb) as [v [Hm Hv']].
        exists (exp_seal v), s. apply red_unbox_sealed_ref; eauto using typing_store_wf.
    + exists (exp_unbox e'), s'. apply red_unbox_1; auto.
  - (* record *) intros E R r T Ht IH HE s Hst. subst.
    destruct (IH eq_refl s Hst) as [Hv|[r' [s' Hr]]].
    + left. auto.
    + right. exists (exp_record r'), s'. apply red_record; auto.
  - (* read *) intros E R e a T Ht IH HE s Hst. subst.
    right. destruct (IH eq_refl s Hst) as [Hv|[e' [s' Hr]]].
    + destruct (canonical_rec _ _ _ _ _ Hv Ht) as [r [-> Hvr]].
      pose proof (inv_rec _ _ _ _ Ht _ eq_refl Hvr) as HU. simpl in HU.
      destruct HU as [l [U [Hl [Hb _]]]].
      destruct (store_has _ _ _ _ _ Hst Hb) as [v [Hm Hv']].
      exists v, s. eapply red_record_read_ref; eauto using typing_store_wf.
    + exists (exp_record_read e' a), s'. apply red_record_read_1; auto.
  - (* read_ro *) intros E R e a T Ht IH HE s Hst. subst.
    right. destruct (IH eq_refl s Hst) as [Hv|[e' [s' Hr]]].
    + destruct (canonical_rorec _ _ _ _ _ Hv Ht) as [r [[->| ->] Hvr]].
      * pose proof (inv_rec _ _ _ _ Ht _ eq_refl Hvr) as HU. simpl in HU.
        destruct HU as [l [U [Hl [Hb _]]]].
        destruct (store_has _ _ _ _ _ Hst Hb) as [v [Hm Hv']].
        exists v, s. eapply red_record_read_ref; eauto using typing_store_wf.
      * pose proof (inv_srec _ _ _ _ Ht _ eq_refl Hvr) as HU. simpl in HU.
        destruct HU as [_ [l [U [Hl [Hb _]]]]].
        destruct (store_has _ _ _ _ _ Hst Hb) as [v [Hm Hv']].
        exists (exp_seal v), s. eapply red_sealed_record_read_ref; eauto using typing_store_wf.
    + exists (exp_record_read e' a), s'. apply red_record_read_1; auto.
  - (* write *) intros E R e1 a e2 T Ht1 IH1 Ht2 IH2 HE s Hst. subst.
    right. destruct (IH1 eq_refl s Hst) as [Hv1|[e1' [s' Hr]]].
    + destruct (IH2 eq_refl s Hst) as [Hv2|[e2' [s' Hr]]].
      * destruct (canonical_rec _ _ _ _ _ Hv1 Ht1) as [r [-> Hvr]].
        pose proof (inv_rec _ _ _ _ Ht1 _ eq_refl Hvr) as HU. simpl in HU.
        destruct HU as [l [U [Hl [Hb _]]]].
        destruct (store_has _ _ _ _ _ Hst Hb) as [v [Hm Hv']].
        exists v, (LabelMapImpl.add l e2 s).
        eapply red_record_write_ref; eauto using typing_store_wf.
      * exists (exp_record_write e1 a e2'), s'. apply red_record_write_2; auto.
    + exists (exp_record_write e1' a e2), s'. apply red_record_write_1; eauto.
  - (* empty *) intros E R Hw Hs HE s Hst. left. auto.
  - (* exp *) intros E R a e r T Tr Hn Hr IHr Ht IHt HE s Hst. subst.
    assert (Hrc : record_comp r) by (apply (proj2 typing_regular) in Hr; intuition).
    right. destruct (IHt eq_refl s Hst) as [Hv|[e' [s' Hred]]].
    + exists (rec_ref a (fresh_label_for_store s) r), (LabelMapImpl.add (fresh_label_for_store s) e s).
      apply red_record_exp_2; eauto using typing_store_wf.
    + exists (rec_exp a e' r), s'. apply red_record_exp_1; auto.
  - (* ref *) intros E R a l r T Tr Hn Hr IHr Hb HE s Hst. subst.
    destruct (IHr eq_refl s Hst) as [Hv|[r' [s' Hred]]].
    + left. auto.
    + right. exists (rec_ref a l r'), s'. apply red_record_ref; auto.
Qed.

(* ********************************************************************** *)
(** * Main results *)

Theorem preservation : forall E R e s e' s' T,
  typing E R e T ->
  typing_store E R s ->
  red e s e' s' ->
  exists R', wf_sig E (R' ++ R) /\
    typing E (R' ++ R) e' T /\
    typing_store E (R' ++ R) s'
with preservation_record : forall E R r s r' s' T,
  typing_record_comp E R r T ->
  typing_store E R s ->
  red_record_comp r s r' s' ->
  exists R', wf_sig E (R' ++ R) /\
    typing_record_comp E (R' ++ R) r' T /\
    typing_store E (R' ++ R) s'.
Proof.
  - intros E R e s e' s' T H1 H2 H3.
    exact (proj1 preservation_aux E R e T H1 s e' s' H2 H3).
  - intros E R r s r' s' T H1 H2 H3.
    exact (proj2 preservation_aux E R r T H1 s r' s' H2 H3).
Qed.

Theorem progress : forall e s R T,
  typing empty R e T ->
  typing_store empty R s ->
  value e \/ exists e' s', red e s e' s'
with progress_record_comp : forall r s R T,
  typing_record_comp empty R r T ->
  typing_store empty R s ->
  value_record_comp r \/ exists r' s', red_record_comp r s r' s'.
Proof.
  - intros e s R T H1 H2.
    exact (proj1 progress_aux empty R e T H1 eq_refl s H2).
  - intros r s R T H1 H2.
    exact (proj2 progress_aux empty R r T H1 eq_refl s H2).
Qed.
