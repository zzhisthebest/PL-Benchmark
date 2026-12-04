From Fsub Require Import Fm_Definitions.


Scheme typing_ind2 := Induction for typing Sort Prop
  with typing_record_comp_ind2 := Induction for typing_record_comp Sort Prop.
Combined Scheme typing_mutind from typing_ind2, typing_record_comp_ind2.

Scheme exp_ind2 := Induction for exp Sort Prop
  with rec_comp_ind2 := Induction for rec_comp Sort Prop.
Combined Scheme exp_mutind from exp_ind2, rec_comp_ind2.

Scheme red_ind2 := Induction for red Sort Prop
  with red_record_comp_ind2 := Induction for red_record_comp Sort Prop.
Combined Scheme red_mutind from red_ind2, red_record_comp_ind2.

Scheme expr_ind2 := Induction for expr Sort Prop
  with record_comp_ind2 := Induction for record_comp Sort Prop.
Combined Scheme expr_mutind from expr_ind2, record_comp_ind2.

Scheme value_ind2 := Induction for value Sort Prop
  with value_record_comp_ind2 := Induction for value_record_comp Sort Prop.
Combined Scheme value_mutind from value_ind2, value_record_comp_ind2.

(* ---------- free variables and substitution ---------- *)

Fixpoint fv_tt (T : typ) {struct T} : atoms :=
  match T with
  | typ_top => {}
  | typ_bvar J => {}
  | typ_fvar X => {{X}}
  | typ_arrow T1 T2 => (fv_tt T1) `union` (fv_tt T2)
  | typ_all T1 T2 => (fv_tt T1) `union` (fv_tt T2)
  | typ_box T => fv_tt T
  | typ_mut M T => fv_tt T
  | typ_int T1 T2 => (fv_tt T1) `union` (fv_tt T2)
  | typ_record a T => fv_tt T
  end.

Fixpoint subst_tt (Z : atom) (U : typ) (T : typ) {struct T} : typ :=
  match T with
  | typ_top => typ_top
  | typ_bvar J => typ_bvar J
  | typ_fvar X => if X == Z then U else T
  | typ_arrow T1 T2 => typ_arrow (subst_tt Z U T1) (subst_tt Z U T2)
  | typ_all T1 T2 => typ_all (subst_tt Z U T1) (subst_tt Z U T2)
  | typ_box T => typ_box (subst_tt Z U T)
  | typ_mut M T => typ_mut M (subst_tt Z U T)
  | typ_int T1 T2 => typ_int (subst_tt Z U T1) (subst_tt Z U T2)
  | typ_record a T => typ_record a (subst_tt Z U T)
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
  | exp_set_box b e => (fv_te b) `union` (fv_te e)
  | exp_ref l => {}
  | exp_seal e => fv_te e
  | exp_record r => fv_te_record r
  | exp_record_read e a => fv_te e
  | exp_record_write e1 a e2 => (fv_te e1) `union` (fv_te e2)
  end
with fv_te_record (r : rec_comp) {struct r} : atoms :=
  match r with
  | rec_empty => {}
  | rec_exp a e r => (fv_te e) `union` (fv_te_record r)
  | rec_ref a l r => fv_te_record r
  end.

Fixpoint fv_ee (e : exp) {struct e} : atoms :=
  match e with
  | exp_bvar i => {}
  | exp_fvar x => {{x}}
  | exp_abs V e1 => (fv_ee e1)
  | exp_app e1 e2 => (fv_ee e1) `union` (fv_ee e2)
  | exp_tabs V e1 => (fv_ee e1)
  | exp_tapp e1 V => (fv_ee e1)
  | exp_let e1 e2 => (fv_ee e1) `union` (fv_ee e2)
  | exp_box e => fv_ee e
  | exp_unbox e => fv_ee e
  | exp_set_box b e => (fv_ee b) `union` (fv_ee e)
  | exp_ref l => {}
  | exp_seal e => fv_ee e
  | exp_record r => fv_ee_record r
  | exp_record_read e a => fv_ee e
  | exp_record_write e1 a e2 => (fv_ee e1) `union` (fv_ee e2)
  end
with fv_ee_record (r : rec_comp) {struct r} : atoms :=
  match r with
  | rec_empty => {}
  | rec_exp a e r => (fv_ee e) `union` (fv_ee_record r)
  | rec_ref a l r => fv_ee_record r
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
  | exp_set_box b e => exp_set_box (subst_te Z U b) (subst_te Z U e)
  | exp_ref l => exp_ref l
  | exp_seal e => exp_seal (subst_te Z U e)
  | exp_record r => exp_record (subst_te_record Z U r)
  | exp_record_read e a => exp_record_read (subst_te Z U e) a
  | exp_record_write e1 a e2 => exp_record_write (subst_te Z U e1) a (subst_te Z U e2)
  end
with subst_te_record (Z : atom) (U : typ) (r : rec_comp) {struct r} : rec_comp :=
  match r with
  | rec_empty => rec_empty
  | rec_exp a e r => rec_exp a (subst_te Z U e) (subst_te_record Z U r)
  | rec_ref a l r => rec_ref a l (subst_te_record Z U r)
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
  | exp_set_box b e => exp_set_box (subst_ee z u b) (subst_ee z u e)
  | exp_ref l => exp_ref l
  | exp_seal e => exp_seal (subst_ee z u e)
  | exp_record r => exp_record (subst_ee_record z u r)
  | exp_record_read e a => exp_record_read (subst_ee z u e) a
  | exp_record_write e1 a e2 => exp_record_write (subst_ee z u e1) a (subst_ee z u e2)
  end
with subst_ee_record (z : atom) (u : exp) (r : rec_comp) {struct r} : rec_comp :=
  match r with
  | rec_empty => rec_empty
  | rec_exp a e r => rec_exp a (subst_ee z u e) (subst_ee_record z u r)
  | rec_ref a l r => rec_ref a l (subst_ee_record z u r)
  end.

Definition subst_tb (Z : atom) (P : typ) (b : binding) : binding :=
  match b with
  | bind_sub T => bind_sub (subst_tt Z P T)
  | bind_typ T => bind_typ (subst_tt Z P T)
  end.


(* ======== Part 1: syntactic lemmas (opening, substitution, free variables) ======== *)

Lemma p1_neq_S : forall i j : nat, i <> j -> S i <> S j.
Proof. congruence. Qed.

Ltac p1_inj := match goal with H : _ = _ |- _ => injection H; clear H; intros end.

Create HintDb p1_db.
Hint Resolve p1_neq_S notin_union_1 notin_union_2 : p1_db.

(* ---- types ---- *)

Lemma subst_tt_fresh : forall Z U T,
  Z `notin` fv_tt T -> subst_tt Z U T = T.
Proof.
  induction T; simpl; intros; f_equal; eauto with p1_db.
  destruct (a == Z); auto.
  subst. exfalso. apply H. fsetdec.
Qed.

Lemma p1_open_tt_rec_type_aux : forall T j V i U,
  i <> j -> open_tt_rec j V T = open_tt_rec i U (open_tt_rec j V T) ->
  T = open_tt_rec i U T.
Proof.
  induction T; intros j V i U Neq H; simpl in *; try (inversion H; f_equal; eauto with p1_db; fail).
  destruct (j == n); destruct (i == n); simpl in *; try congruence.
  destruct (i == n) in H; congruence.
Qed.

Lemma open_tt_rec_type : forall T U k,
  type T -> T = open_tt_rec k U T.
Proof.
  intros T U k Ty. revert k.
  induction Ty; intros k; simpl; f_equal; auto.
  - pick fresh X.
    specialize (H0 X ltac:(auto) (S k)).
    unfold open_tt in H0.
    eapply p1_open_tt_rec_type_aux with (j := 0) (V := X); [discriminate|exact H0].
Qed.

Lemma subst_tt_open_tt_rec : forall T1 T2 X P k,
  type P ->
  subst_tt X P (open_tt_rec k T2 T1) =
    open_tt_rec k (subst_tt X P T2) (subst_tt X P T1).
Proof.
  induction T1; intros; simpl; f_equal; eauto.
  - destruct (k == n); simpl; auto.
  - destruct (a == X); auto.
    apply open_tt_rec_type; auto.
Qed.

Lemma subst_tt_open_tt : forall T1 T2 X P,
  type P ->
  subst_tt X P (open_tt T1 T2) = open_tt (subst_tt X P T1) (subst_tt X P T2).
Proof.
  intros. unfold open_tt. apply subst_tt_open_tt_rec; auto.
Qed.

Lemma subst_tt_open_tt_var : forall X Y P T,
  Y <> X -> type P ->
  open_tt (subst_tt X P T) Y = subst_tt X P (open_tt T Y).
Proof.
  intros. rewrite subst_tt_open_tt; auto.
  simpl. destruct (Y == X); [congruence | auto].
Qed.

Lemma p1_subst_tt_intro_rec : forall T X U k,
  X `notin` fv_tt T ->
  open_tt_rec k U T = subst_tt X U (open_tt_rec k X T).
Proof.
  induction T; intros; simpl in *; f_equal; eauto with p1_db.
  - destruct (k == n); simpl; auto.
    destruct (X == X); congruence.
  - destruct (a == X); auto.
    subst. exfalso. apply H. fsetdec.
Qed.

Lemma subst_tt_intro : forall X T2 U,
  X `notin` fv_tt T2 -> type U ->
  open_tt T2 U = subst_tt X U (open_tt T2 X).
Proof.
  intros. unfold open_tt. apply p1_subst_tt_intro_rec; auto.
Qed.

Lemma subst_tt_type : forall Z P T,
  type T -> type P -> type (subst_tt Z P T).
Proof.
  intros Z P T Ty TyP. induction Ty; simpl; try (constructor; auto; fail).
  - match goal with |- context [if ?a == Z then _ else _] => destruct (a == Z) end;
      auto using type_var.
  - apply type_all with (L := L `union` {{Z}}); auto.
    intros X Hn.
    assert (X <> Z) by fsetdec.
    rewrite subst_tt_open_tt_var; auto.
Qed.

(* ---- expressions (and record components) ---- *)

Lemma p1_open_te_rec_type_aux :
  (forall e j V i U, i <> j ->
    open_te_rec j V e = open_te_rec i U (open_te_rec j V e) ->
    e = open_te_rec i U e) /\
  (forall r j V i U, i <> j ->
    open_te_record_rec j V r = open_te_record_rec i U (open_te_record_rec j V r) ->
    r = open_te_record_rec i U r).
Proof.
  apply exp_mutind; intros; simpl in *;
    try (p1_inj; f_equal; try assumption;
         try (eapply p1_open_tt_rec_type_aux; eauto);
         eauto with p1_db; fail);
    try reflexivity.
Qed.

Lemma p1_open_te_rec_expr_aux :
  (forall e j u i P,
    open_ee_rec j u e = open_te_rec i P (open_ee_rec j u e) ->
    e = open_te_rec i P e) /\
  (forall r j u i P,
    open_ee_record_rec j u r = open_te_record_rec i P (open_ee_record_rec j u r) ->
    r = open_te_record_rec i P r).
Proof.
  apply exp_mutind; intros; simpl in *;
    try (p1_inj; f_equal; try assumption;
         eauto with p1_db; fail);
    try reflexivity.
Qed.

Lemma p1_open_ee_rec_expr_aux :
  (forall e j v u i, i <> j ->
    open_ee_rec j v e = open_ee_rec i u (open_ee_rec j v e) ->
    e = open_ee_rec i u e) /\
  (forall r j v u i, i <> j ->
    open_ee_record_rec j v r = open_ee_record_rec i u (open_ee_record_rec j v r) ->
    r = open_ee_record_rec i u r).
Proof.
  apply exp_mutind; intros; simpl in *;
    try (p1_inj; f_equal; try assumption;
         eauto with p1_db; fail);
    try reflexivity.
  destruct (j == n); destruct (i == n); simpl in *; try congruence.
  destruct (i == n) in H0; congruence.
Qed.

Lemma p1_open_ee_rec_type_aux :
  (forall e j V u i,
    open_te_rec j V e = open_ee_rec i u (open_te_rec j V e) ->
    e = open_ee_rec i u e) /\
  (forall r j V u i,
    open_te_record_rec j V r = open_ee_record_rec i u (open_te_record_rec j V r) ->
    r = open_ee_record_rec i u r).
Proof.
  apply exp_mutind; intros; simpl in *;
    try (p1_inj; f_equal; try assumption;
         eauto with p1_db; fail);
    try reflexivity; try assumption.
Qed.

Lemma p1_open_te_rec_expr :
  (forall e, expr e -> forall k U, e = open_te_rec k U e) /\
  (forall r, record_comp r -> forall k U, r = open_te_record_rec k U r).
Proof.
  apply expr_mutind; intros; simpl; f_equal; eauto using open_tt_rec_type.
  - pick fresh x.
    eapply (proj1 p1_open_te_rec_expr_aux) with (j := 0) (u := exp_fvar x).
    unfold open_ee in H. apply H. auto.
  - pick fresh x.
    eapply (proj1 p1_open_te_rec_type_aux) with (j := 0) (V := x) (i := S k);
      [discriminate|].
    unfold open_te in H. apply H. auto.
  - pick fresh x.
    eapply (proj1 p1_open_te_rec_expr_aux) with (j := 0) (u := exp_fvar x).
    unfold open_ee in H0. apply H0. auto.
Qed.

Lemma p1_open_ee_rec_expr :
  (forall e, expr e -> forall k u, e = open_ee_rec k u e) /\
  (forall r, record_comp r -> forall k u, r = open_ee_record_rec k u r).
Proof.
  apply expr_mutind; intros; simpl; f_equal; eauto.
  - pick fresh x.
    eapply (proj1 p1_open_ee_rec_expr_aux) with (j := 0) (v := exp_fvar x) (i := S k);
      [discriminate|].
    unfold open_ee in H. apply H. auto.
  - pick fresh x.
    eapply (proj1 p1_open_ee_rec_type_aux) with (j := 0) (V := x).
    unfold open_te in H. apply H. auto.
  - pick fresh x.
    eapply (proj1 p1_open_ee_rec_expr_aux) with (j := 0) (v := exp_fvar x) (i := S k);
      [discriminate|].
    unfold open_ee in H0. apply H0. auto.
Qed.

(* commutation lemmas, k-general *)

Lemma p1_subst_te_open_te_rec : forall Z P,
  type P ->
  (forall e k U, subst_te Z P (open_te_rec k U e) =
                 open_te_rec k (subst_tt Z P U) (subst_te Z P e)) /\
  (forall r k U, subst_te_record Z P (open_te_record_rec k U r) =
                 open_te_record_rec k (subst_tt Z P U) (subst_te_record Z P r)).
Proof.
  intros Z P HP.
  apply exp_mutind; intros; simpl; f_equal; eauto using subst_tt_open_tt_rec.
Qed.

Lemma p1_subst_te_open_ee_rec : forall Z P,
  (forall e k u, subst_te Z P (open_ee_rec k u e) =
                 open_ee_rec k (subst_te Z P u) (subst_te Z P e)) /\
  (forall r k u, subst_te_record Z P (open_ee_record_rec k u r) =
                 open_ee_record_rec k (subst_te Z P u) (subst_te_record Z P r)).
Proof.
  intros Z P.
  apply exp_mutind; intros; simpl; f_equal; eauto.
  destruct (k == n); simpl; auto.
Qed.

Lemma p1_subst_ee_open_ee_rec : forall z u, expr u ->
  (forall e k w, subst_ee z u (open_ee_rec k w e) =
                 open_ee_rec k (subst_ee z u w) (subst_ee z u e)) /\
  (forall r k w, subst_ee_record z u (open_ee_record_rec k w r) =
                 open_ee_record_rec k (subst_ee z u w) (subst_ee_record z u r)).
Proof.
  intros z u Hu.
  apply exp_mutind; intros; simpl; f_equal; eauto.
  - destruct (k == n); simpl; auto.
  - destruct (a == z); auto.
    apply (proj1 p1_open_ee_rec_expr); auto.
Qed.

Lemma p1_subst_ee_open_te_rec : forall z u, expr u ->
  (forall e k U, subst_ee z u (open_te_rec k U e) =
                 open_te_rec k U (subst_ee z u e)) /\
  (forall r k U, subst_ee_record z u (open_te_record_rec k U r) =
                 open_te_record_rec k U (subst_ee_record z u r)).
Proof.
  intros z u Hu.
  apply exp_mutind; intros; simpl; f_equal; eauto.
  destruct (a == z); auto.
  apply (proj1 p1_open_te_rec_expr); auto.
Qed.

Lemma subst_te_open_te_var : forall Z P e X,
  X <> Z -> type P ->
  open_te (subst_te Z P e) X = subst_te Z P (open_te e X).
Proof.
  intros. unfold open_te.
  rewrite (proj1 (p1_subst_te_open_te_rec Z P H0)).
  simpl. destruct (X == Z); [congruence | auto].
Qed.

(* NOTE: in the statement below the binder [x] is inferred to have type [exp]
   (not [atom]); with that reading the statement is FALSE (take e = bvar 0 and
   x = exp_abs (typ_fvar Z) (bvar 0) with P = typ_top).  The atom version is
   proved as [p1_subst_te_open_ee_var_atom]. *)
Lemma p1_subst_te_open_ee_var_atom : forall Z P e (x : atom),
  open_ee (subst_te Z P e) x = subst_te Z P (open_ee e x).
Proof.
  intros. unfold open_ee.
  rewrite (proj1 (p1_subst_te_open_ee_rec Z P)).
  simpl. auto.
Qed.

Lemma subst_te_open_ee_var : forall Z P e (x : atom),
  open_ee (subst_te Z P e) x = subst_te Z P (open_ee e x).
Proof. exact p1_subst_te_open_ee_var_atom. Qed.

Lemma p1_subst_te_intro_rec : forall X,
  (forall e k U, X `notin` fv_te e ->
     open_te_rec k U e = subst_te X U (open_te_rec k X e)) /\
  (forall r k U, X `notin` fv_te_record r ->
     open_te_record_rec k U r = subst_te_record X U (open_te_record_rec k X r)).
Proof.
  intros X.
  apply exp_mutind; intros; simpl in *; f_equal; eauto with p1_db;
    try (apply p1_subst_tt_intro_rec; eauto with p1_db).
Qed.

Lemma subst_te_intro : forall X U e,
  X `notin` fv_te e -> type U ->
  open_te e U = subst_te X U (open_te e X).
Proof.
  intros. unfold open_te.
  apply (proj1 (p1_subst_te_intro_rec X)); auto.
Qed.

Lemma subst_ee_open_ee_var : forall x y u e,
  y <> x -> expr u ->
  open_ee (subst_ee x u e) y = subst_ee x u (open_ee e y).
Proof.
  intros. unfold open_ee.
  rewrite (proj1 (p1_subst_ee_open_ee_rec x u H0)).
  simpl. destruct (y == x); [congruence | auto].
Qed.

Lemma subst_ee_open_te_var : forall z u e X,
  expr u ->
  open_te (subst_ee z u e) X = subst_ee z u (open_te e X).
Proof.
  intros. unfold open_te.
  rewrite (proj1 (p1_subst_ee_open_te_rec z u H)). auto.
Qed.

Lemma p1_subst_ee_intro_rec : forall x,
  (forall e k u, x `notin` fv_ee e ->
     open_ee_rec k u e = subst_ee x u (open_ee_rec k x e)) /\
  (forall r k u, x `notin` fv_ee_record r ->
     open_ee_record_rec k u r = subst_ee_record x u (open_ee_record_rec k x r)).
Proof.
  intros x.
  apply exp_mutind; intros; simpl in *; f_equal; eauto with p1_db.
  - destruct (k == n); simpl; auto.
    destruct (x == x); congruence.
  - match goal with |- context [if ?a == x then _ else _] => destruct (a == x) end; auto.
    subst. exfalso. apply H. fsetdec.
Qed.

Lemma subst_ee_intro : forall x u e,
  x `notin` fv_ee e -> expr u ->
  open_ee e u = subst_ee x u (open_ee e x).
Proof.
  intros. unfold open_ee.
  apply (proj1 (p1_subst_ee_intro_rec x)); auto.
Qed.

Lemma record_dom_subst_te : forall Z U r,
  record_dom (subst_te_record Z U r) = record_dom r.
Proof.
  induction r; simpl; auto; rewrite IHr; auto.
Qed.

Lemma record_dom_subst_ee : forall z u r,
  record_dom (subst_ee_record z u r) = record_dom r.
Proof.
  induction r; simpl; auto; rewrite IHr; auto.
Qed.


(* ======== Part 2a: well-formedness of types, environments, signatures ======== *)

(* ---- helpers (tag p2a) ---- *)

Create HintDb p2a_db.
Ltac p2a_simple :=
  try (first [apply wf_typ_top | apply wf_typ_box | apply wf_typ_readonly | apply wf_typ_record
             | apply wf_typ_arrow | apply wf_typ_intersect]; eauto).

Lemma p2a_fv_tt_open_tt_rec_l : forall T U k,
  fv_tt T [<=] fv_tt (open_tt_rec k U T).
Proof.
  induction T; intros U k; simpl; try fsetdec.
  - pose proof (IHT1 U k). pose proof (IHT2 U k). fsetdec.
  - pose proof (IHT1 U k). pose proof (IHT2 (U) (S k)). fsetdec.
  - pose proof (IHT U k). fsetdec.
  - pose proof (IHT U k). fsetdec.
  - pose proof (IHT1 U k). pose proof (IHT2 U k). fsetdec.
  - pose proof (IHT U k). fsetdec.
Qed.

Lemma p2a_wf_typ_weakening : forall T E F G,
  wf_typ (G ++ E) T -> wf_typ (G ++ F ++ E) T.
Proof.
  intros T E F G H.
  remember (G ++ E) as H0. generalize dependent G.
  induction H; intros G Heq; subst; p2a_simple.
  - eapply wf_typ_var. apply binds_weaken. eauto.
  - apply wf_typ_all with (L := L); eauto.
    intros X HX.
    rewrite_env ((X ~ bind_sub T1 ++ G) ++ F ++ E).
    apply H1; auto.
Qed.

Lemma p2a_wf_typ_narrowing : forall V U T E F X,
  wf_typ (F ++ X ~ bind_sub V ++ E) T -> wf_typ (F ++ X ~ bind_sub U ++ E) T.
Proof.
  intros V U T E F X H.
  remember (F ++ X ~ bind_sub V ++ E) as H0. generalize dependent F.
  induction H; intros F Heq; subst; p2a_simple.
  - match goal with Hb : binds ?X0 (bind_sub ?U0) _ |- _ => rename Hb into Hb end.
    destruct (binds_app_1 _ _ _ _ _ H) as [Hb | Hb].
    + eapply wf_typ_var. apply binds_app_2. eauto.
    + destruct (binds_cons_1 _ _ _ _ _ _ Hb) as [[? ?] | Hb'].
      * subst. eapply wf_typ_var. apply binds_app_3. apply binds_cons_2; eauto.
      * eapply wf_typ_var. apply binds_app_3. apply binds_cons_3. eauto.
  - apply wf_typ_all with (L := L); eauto.
    intros X0 HX0.
    rewrite_env ((X0 ~ bind_sub T1 ++ F) ++ X ~ bind_sub U ++ E).
    apply H1; auto.
Qed.

Lemma p2a_wf_typ_strengthen_typ : forall E F x U T,
  wf_typ (F ++ x ~ bind_typ U ++ E) T -> wf_typ (F ++ E) T.
Proof.
  intros E F x U T H.
  remember (F ++ x ~ bind_typ U ++ E) as H0. generalize dependent F.
  induction H; intros F Heq; subst; p2a_simple.
  - destruct (binds_app_1 _ _ _ _ _ H) as [Hb | Hb].
    + eapply wf_typ_var. apply binds_app_2. eauto.
    + destruct (binds_cons_1 _ _ _ _ _ _ Hb) as [[? ?] | Hb'].
      * discriminate.
      * eapply wf_typ_var. apply binds_app_3. eauto.
  - apply wf_typ_all with (L := L); eauto.
    intros X0 HX0.
    rewrite_env ((X0 ~ bind_sub T1 ++ F) ++ E).
    eapply H1; eauto.
Qed.

Lemma wf_env_uniq : forall E, wf_env E -> uniq E.
Proof.
  intros E H. induction H; auto.
Qed.

Lemma p2a_wf_typ_weaken_one : forall E T X b,
  wf_typ E T -> wf_typ (X ~ b ++ E) T.
Proof.
  intros. rewrite_env (nil ++ X ~ b ++ E).
  apply p2a_wf_typ_weakening. simpl_env. auto.
Qed.

Lemma wf_typ_from_binds_typ : forall x T E,
  wf_env E -> binds x (bind_typ T) E -> wf_typ E T.
Proof.
  intros x T E H. induction H; intros Hb.
  - inversion Hb.
  - destruct (binds_cons_1 _ _ _ _ _ _ Hb) as [[? ?] | Hb'].
    + discriminate.
    + apply p2a_wf_typ_weaken_one. auto.
  - destruct (binds_cons_1 _ _ _ _ _ _ Hb) as [[? ?] | Hb'].
    + inversion H3; subst. apply p2a_wf_typ_weaken_one. auto.
    + apply p2a_wf_typ_weaken_one. auto.
Qed.

Lemma wf_typ_from_binds_sub : forall x T E,
  wf_env E -> binds x (bind_sub T) E -> wf_typ E T.
Proof.
  intros x T E H. induction H; intros Hb.
  - inversion Hb.
  - destruct (binds_cons_1 _ _ _ _ _ _ Hb) as [[? ?] | Hb'].
    + inversion H3; subst. apply p2a_wf_typ_weaken_one. auto.
    + apply p2a_wf_typ_weaken_one. auto.
  - destruct (binds_cons_1 _ _ _ _ _ _ Hb) as [[? ?] | Hb'].
    + discriminate.
    + apply p2a_wf_typ_weaken_one. auto.
Qed.

Lemma wf_typ_type : forall E T, wf_typ E T -> type T.
Proof.
  intros E T H. induction H; try (constructor; auto; fail).
  eapply type_all; eauto.
Qed.

Lemma wf_typ_fv : forall E T, wf_typ E T -> fv_tt T [<=] dom E.
Proof.
  intros E T H. induction H; simpl.
  - fsetdec.
  - apply binds_In in H. fsetdec.
  - fsetdec.
  - pick fresh X for (L `union` fv_tt T2 `union` dom E).
    assert (HX : X `notin` L) by auto.
    specialize (H1 X HX).
    pose proof (p2a_fv_tt_open_tt_rec_l T2 (typ_fvar X) 0) as Hf.
    unfold open_tt in H1. simpl in H1.
    assert (X `notin` fv_tt T2) by auto.
    fsetdec.
  - auto.
  - auto.
  - fsetdec.
  - auto.
Qed.

Lemma wf_typ_weakening : forall T E F G,
  wf_typ (G ++ E) T -> uniq (G ++ F ++ E) -> wf_typ (G ++ F ++ E) T.
Proof.
  intros. apply p2a_wf_typ_weakening; auto.
Qed.

Lemma wf_typ_narrowing : forall V U T E F X,
  wf_typ (F ++ X ~ bind_sub V ++ E) T -> wf_typ (F ++ X ~ bind_sub U ++ E) T.
Proof.
  intros. eapply p2a_wf_typ_narrowing; eauto.
Qed.

Lemma wf_typ_strengthen_typ : forall E F x U T,
  wf_typ (F ++ x ~ bind_typ U ++ E) T -> uniq (F ++ x ~ bind_typ U ++ E) ->
  wf_typ (F ++ E) T.
Proof.
  intros. eapply p2a_wf_typ_strengthen_typ; eauto.
Qed.

Lemma p2a_wf_typ_subst_tb : forall F Q E Z P T,
  wf_typ (F ++ Z ~ bind_sub Q ++ E) T -> wf_typ E P ->
  wf_typ (map (subst_tb Z P) F ++ E) (subst_tt Z P T).
Proof.
  intros F Q E Z P T H HP.
  remember (F ++ Z ~ bind_sub Q ++ E) as H0. generalize dependent F.
  induction H; intros F Heq; subst; simpl; p2a_simple.
  - destruct (X == Z).
    + subst. rewrite_env (nil ++ map (subst_tb Z P) F ++ E).
      apply p2a_wf_typ_weakening. simpl_env. auto.
    + destruct (binds_app_1 _ _ _ _ _ H) as [Hb | Hb].
      * eapply wf_typ_var. apply binds_app_2.
        apply (binds_map_2 _ _ (subst_tb Z P)) in Hb. simpl in Hb. eauto.
      * destruct (binds_cons_1 _ _ _ _ _ _ Hb) as [[? ?] | Hb'].
        { exfalso. auto. }
        { eapply wf_typ_var. apply binds_app_3. eauto. }
  - apply wf_typ_all with (L := L `union` singleton Z); eauto.
    intros X HX.
    assert (X <> Z) by fsetdec.
    assert (type P) by (eapply wf_typ_type; eauto).
    rewrite subst_tt_open_tt_var; auto.
    rewrite_env (map (subst_tb Z P) (X ~ bind_sub T1 ++ F) ++ E).
    apply H1; auto.
Qed.

Lemma wf_typ_subst_tb : forall F Q E Z P T,
  wf_typ (F ++ Z ~ bind_sub Q ++ E) T -> wf_typ E P ->
  uniq (map (subst_tb Z P) F ++ E) ->
  wf_typ (map (subst_tb Z P) F ++ E) (subst_tt Z P T).
Proof.
  intros. eapply p2a_wf_typ_subst_tb; eauto.
Qed.

Lemma wf_env_narrowing : forall V E F U X,
  wf_env (F ++ X ~ bind_sub V ++ E) -> wf_typ E U ->
  wf_env (F ++ X ~ bind_sub U ++ E).
Proof.
  intros V E F U X. induction F as [|[y b] F IH]; intros H HU.
  - simpl_env in *. inversion H; subst.
    apply wf_env_sub; auto.
  - simpl in H. destruct b; inversion H; subst; simpl.
    + apply wf_env_sub.
      * apply IH; auto.
      * eapply p2a_wf_typ_narrowing; exact H4.
      * simpl_env in *. fsetdec.
    + apply wf_env_typ.
      * apply IH; auto.
      * eapply p2a_wf_typ_narrowing; exact H4.
      * simpl_env in *. fsetdec.
Qed.

Lemma wf_env_strengthen_typ : forall E F x U,
  wf_env (F ++ x ~ bind_typ U ++ E) -> wf_env (F ++ E).
Proof.
  intros E F x U. induction F as [|[y b] F IH]; intros H.
  - simpl_env in *. inversion H; subst. auto.
  - simpl in H. destruct b; inversion H; subst; simpl.
    + apply wf_env_sub.
      * apply IH; auto.
      * eapply p2a_wf_typ_strengthen_typ; exact H4.
      * simpl_env in *. fsetdec.
    + apply wf_env_typ.
      * apply IH; auto.
      * eapply p2a_wf_typ_strengthen_typ; exact H4.
      * simpl_env in *. fsetdec.
Qed.

Lemma wf_env_subst_tb : forall Q Z P E F,
  wf_env (F ++ Z ~ bind_sub Q ++ E) -> wf_typ E P ->
  wf_env (map (subst_tb Z P) F ++ E).
Proof.
  intros Q Z P E F. induction F as [|[y b] F IH]; intros H HP.
  - simpl_env in *. inversion H; subst. auto.
  - simpl in H. destruct b; inversion H; subst; simpl.
    + apply wf_env_sub.
      * apply IH; auto.
      * eapply p2a_wf_typ_subst_tb; [exact H4 | exact HP].
      * rewrite dom_app. rewrite dom_map. rewrite dom_app in *. simpl in *. fsetdec.
    + apply wf_env_typ.
      * apply IH; auto.
      * eapply p2a_wf_typ_subst_tb; [exact H4 | exact HP].
      * rewrite dom_app. rewrite dom_map. rewrite dom_app in *. simpl in *. fsetdec.
Qed.

Lemma wf_sig_wf_env : forall E R, wf_sig E R -> wf_env E.
Proof.
  intros E R H. induction H; auto.
Qed.

Lemma wf_sig_uniq : forall E R, wf_sig E R -> Signatures.uniq R.
Proof.
  intros E R H. induction H.
  - apply Signatures.uniq_nil.
  - apply Signatures.uniq_push; auto.
Qed.

Lemma wf_sig_binds_wf_typ : forall E R l T,
  wf_sig E R -> Signatures.binds l (bind_sig T) R -> wf_typ E T.
Proof.
  intros E R l T H. induction H; intros Hb.
  - apply Signatures.binds_nil_iff in Hb. contradiction.
  - destruct (Signatures.binds_cons_1 _ _ _ _ _ _ Hb) as [[? ?] | Hb'].
    + inversion H3; subst. auto.
    + auto.
Qed.

Lemma wf_sig_weakening : forall E F G R,
  wf_sig (G ++ E) R -> wf_env (G ++ F ++ E) -> wf_sig (G ++ F ++ E) R.
Proof.
  intros E F G R H.
  remember (G ++ E) as H0. generalize dependent G.
  induction H; intros G Heq Hw; subst.
  - apply wf_sig_empty; auto.
  - apply wf_sig_typ; auto.
    apply p2a_wf_typ_weakening; auto.
Qed.

Lemma wf_sig_strengthen_typ : forall E F x U R,
  wf_sig (F ++ x ~ bind_typ U ++ E) R -> wf_sig (F ++ E) R.
Proof.
  intros E F x U R H.
  remember (F ++ x ~ bind_typ U ++ E) as H0. generalize dependent F.
  induction H; intros F Heq; subst.
  - apply wf_sig_empty. eapply wf_env_strengthen_typ; eauto.
  - apply wf_sig_typ; auto.
    eapply p2a_wf_typ_strengthen_typ; eauto.
Qed.

(* signatures never mention variables outside their environment *)
Lemma wf_sig_binds_subst_fresh : forall E R l T Z P,
  wf_sig E R -> Signatures.binds l (bind_sig T) R -> Z `notin` dom E ->
  subst_tt Z P T = T.
Proof.
  intros E R l T Z P H Hb HZ.
  apply subst_tt_fresh.
  pose proof (wf_typ_fv _ _ (wf_sig_binds_wf_typ _ _ _ _ H Hb)). fsetdec.
Qed.

Lemma wf_env_binds_subst_fresh_typ : forall E x T Z P,
  wf_env E -> binds x (bind_typ T) E -> Z `notin` dom E ->
  subst_tt Z P T = T.
Proof.
  intros E x T Z P H Hb HZ.
  apply subst_tt_fresh.
  pose proof (wf_typ_fv _ _ (wf_typ_from_binds_typ _ _ _ H Hb)). fsetdec.
Qed.


(* ======== Part 2b: normal forms and subtyping ======== *)

(* equation lemmas (to avoid unfolding the fixpoints by simpl) *)
Lemma p2b_mm_top : forall m, merge_mutability typ_top m = typ_top. Proof. reflexivity. Qed.
Lemma p2b_mm_bvar : forall n m, merge_mutability (typ_bvar n) m = typ_mut m (typ_bvar n). Proof. reflexivity. Qed.
Lemma p2b_mm_fvar : forall x m, merge_mutability (typ_fvar x) m = typ_mut m (typ_fvar x). Proof. reflexivity. Qed.
Lemma p2b_mm_arrow : forall a b m, merge_mutability (typ_arrow a b) m = typ_arrow a b. Proof. reflexivity. Qed.
Lemma p2b_mm_all : forall a b m, merge_mutability (typ_all a b) m = typ_all a b. Proof. reflexivity. Qed.
Lemma p2b_mm_box : forall a m, merge_mutability (typ_box a) m = typ_mut m (typ_box a). Proof. reflexivity. Qed.
Lemma p2b_mm_mut : forall m1 a m, merge_mutability (typ_mut m1 a) m = typ_mut m1 a. Proof. reflexivity. Qed.
Lemma p2b_mm_int : forall a b m, merge_mutability (typ_int a b) m = typ_int (merge_mutability a m) (merge_mutability b m). Proof. reflexivity. Qed.
Lemma p2b_mm_record : forall x a m, merge_mutability (typ_record x a) m = typ_mut m (typ_record x a). Proof. reflexivity. Qed.

Lemma p2b_nf_top : normal_form_typing typ_top = typ_top. Proof. reflexivity. Qed.
Lemma p2b_nf_bvar : forall n, normal_form_typing (typ_bvar n) = typ_bvar n. Proof. reflexivity. Qed.
Lemma p2b_nf_fvar : forall x, normal_form_typing (typ_fvar x) = typ_fvar x. Proof. reflexivity. Qed.
Lemma p2b_nf_arrow : forall a b, normal_form_typing (typ_arrow a b) = typ_arrow (normal_form_typing a) (normal_form_typing b). Proof. reflexivity. Qed.
Lemma p2b_nf_all : forall a b, normal_form_typing (typ_all a b) = typ_all (normal_form_typing a) (normal_form_typing b). Proof. reflexivity. Qed.
Lemma p2b_nf_box : forall a, normal_form_typing (typ_box a) = typ_box (normal_form_typing a). Proof. reflexivity. Qed.
Lemma p2b_nf_mut : forall m a, normal_form_typing (typ_mut m a) = merge_mutability (normal_form_typing a) m. Proof. reflexivity. Qed.
Lemma p2b_nf_int : forall a b, normal_form_typing (typ_int a b) = typ_int (normal_form_typing a) (normal_form_typing b). Proof. reflexivity. Qed.
Lemma p2b_nf_record : forall x a, normal_form_typing (typ_record x a) = typ_record x (normal_form_typing a). Proof. reflexivity. Qed.

Ltac p2b_rw :=
  repeat rewrite ?p2b_mm_top, ?p2b_mm_bvar, ?p2b_mm_fvar, ?p2b_mm_arrow, ?p2b_mm_all, ?p2b_mm_box,
    ?p2b_mm_mut, ?p2b_mm_int, ?p2b_mm_record, ?p2b_nf_top, ?p2b_nf_bvar, ?p2b_nf_fvar, ?p2b_nf_arrow,
    ?p2b_nf_all, ?p2b_nf_box, ?p2b_nf_mut, ?p2b_nf_int, ?p2b_nf_record.

Lemma p2b_merge_idem : forall U m,
  merge_mutability (merge_mutability U m) m = merge_mutability U m.
Proof.
  induction U; intros mm; p2b_rw; auto.
  rewrite IHU1, IHU2; auto.
Qed.

Lemma p2b_nf_merge : forall U m,
  normal_form_typing (merge_mutability U m) = merge_mutability (normal_form_typing U) m.
Proof.
  induction U; intros mm; p2b_rw; auto.
  - destruct mm, m. rewrite p2b_merge_idem. reflexivity.
  - rewrite IHU1, IHU2; auto.
Qed.

Lemma nf_idem : forall T,
  normal_form_typing (normal_form_typing T) = normal_form_typing T.
Proof.
  induction T; p2b_rw; auto.
  - rewrite IHT1, IHT2; auto.
  - rewrite IHT1, IHT2; auto.
  - rewrite IHT; auto.
  - rewrite p2b_nf_merge, IHT; auto.
  - rewrite IHT1, IHT2; auto.
  - rewrite IHT; auto.
Qed.

Lemma p2b_merge_open : forall U K X m,
  merge_mutability (open_tt_rec K (typ_fvar X) U) m =
    open_tt_rec K (typ_fvar X) (merge_mutability U m).
Proof.
  induction U; intros K X mm; cbn [open_tt_rec]; p2b_rw; cbn [open_tt_rec]; auto.
  - destruct (K === n); p2b_rw; auto.
  - rewrite IHU1, IHU2; auto.
Qed.

Lemma nf_open_tt_rec_var : forall T K X,
  normal_form_typing (open_tt_rec K (typ_fvar X) T) =
    open_tt_rec K (typ_fvar X) (normal_form_typing T).
Proof.
  induction T; intros K X; cbn [open_tt_rec]; p2b_rw; cbn [open_tt_rec]; auto.
  - destruct (K === n); p2b_rw; auto.
  - rewrite IHT1, IHT2; auto.
  - rewrite IHT1, IHT2; auto.
  - rewrite IHT; auto.
  - rewrite IHT, p2b_merge_open; auto.
  - rewrite IHT1, IHT2; auto.
  - rewrite IHT; auto.
Qed.
Lemma p2b_wf_merge : forall E U m,
  wf_typ E U -> wf_typ E (merge_mutability U m).
Proof.
  intros E U m H. destruct m. induction H; p2b_rw; eauto using wf_typ.
Qed.

Lemma wf_typ_nf : forall E T, wf_typ E T -> wf_typ E (normal_form_typing T).
Proof.
  intros E T H. induction H; p2b_rw; eauto using wf_typ, p2b_wf_merge.
  eapply wf_typ_all with (L := L \u dom E); eauto.
  intros X HX.
  assert (HH : wf_typ (X ~ bind_sub T1 ++ E) (open_tt (normal_form_typing T2) X)).
  { unfold open_tt. rewrite <- nf_open_tt_rec_var. apply H1. auto. }
  apply (wf_typ_narrowing T1 (normal_form_typing T1) _ E nil X) in HH.
  exact HH.
Qed.

Lemma p2b_nf_subst_merge : forall U Z P m,
  normal_form_typing (subst_tt Z P (merge_mutability U m)) =
    merge_mutability (normal_form_typing (subst_tt Z P U)) m.
Proof.
  induction U; intros Z P mm; cbn [subst_tt]; p2b_rw; cbn [subst_tt]; p2b_rw; auto.
  - destruct mm, m. rewrite p2b_merge_idem. auto.
  - rewrite IHU1, IHU2; auto.
Qed.

Lemma nf_subst : forall T Z P,
  normal_form_typing (subst_tt Z P T) =
  normal_form_typing (subst_tt Z P (normal_form_typing T)).
Proof.
  induction T; intros Z P; cbn [subst_tt]; p2b_rw; cbn [subst_tt]; p2b_rw; auto.
  - rewrite <- IHT1, <- IHT2; auto.
  - rewrite <- IHT1, <- IHT2; auto.
  - rewrite <- IHT; auto.
  - rewrite p2b_nf_subst_merge. rewrite <- IHT; auto.
  - rewrite <- IHT1, <- IHT2; auto.
  - rewrite <- IHT; auto.
Qed.

Lemma sub_regular : forall E S T,
  sub E S T -> wf_env E /\ wf_typ E S /\ wf_typ E T.
Proof.
  intros E S T H. induction H; try (repeat split; eauto using wf_typ; fail).
  - destruct IHsub as [? [? ?]]. repeat split; auto.
    eapply wf_typ_var; eauto.
  - destruct IHsub1 as [? [? ?]]. destruct IHsub2 as [? [? ?]].
    repeat split; eauto using wf_typ.
  - destruct IHsub as [? [? ?]].
    repeat split; auto.
    + eapply wf_typ_all with (L := L); auto.
      intros X HX. destruct (H1 X HX) as [? [Ha ?]].
      apply (wf_typ_narrowing T1 S1 _ E nil X) in Ha. exact Ha.
    + eapply wf_typ_all with (L := L); auto.
      intros X HX. destruct (H1 X HX) as [? [? Hb]]. exact Hb.
  - destruct IHsub1 as [? [? ?]]. destruct IHsub2 as [? [? ?]].
    repeat split; eauto using wf_typ.
  - destruct IHsub as [? [? ?]]. repeat split; eauto using wf_typ.
  - destruct IHsub as [? [? ?]]. repeat split; eauto using wf_typ.
  - destruct IHsub1 as [? [? ?]]. destruct IHsub2 as [? [? ?]].
    repeat split; eauto using wf_typ.
  - destruct IHsub1 as [? [? ?]]. destruct IHsub2 as [? [? ?]].
    repeat split; eauto using wf_typ.
  - destruct IHsub1 as [? [? ?]]. destruct IHsub2 as [? [? ?]].
    repeat split; eauto using wf_typ.
  - destruct IHsub as [? [? ?]]. repeat split; eauto using wf_typ.
  - destruct IHsub as [? [? ?]]. repeat split; eauto using wf_typ.
Qed.

Lemma sub_refl : forall E T, wf_env E -> wf_typ E T -> sub E T T.
Proof.
  intros E T HE H. revert HE. induction H; intros HE.
  - apply sub_top; eauto using wf_typ.
  - apply sub_refl_tvar; eauto using wf_typ.
  - apply sub_arrow; auto.
  - apply sub_all with (L := L \u dom E); auto.
    intros X HX. apply H1; auto.
    apply wf_env_sub; auto.
  - apply sub_box; auto.
  - apply sub_readonly; auto.
  - apply sub_inter.
    + apply sub_inter_left; auto.
    + apply sub_inter_right; auto.
  - apply sub_record; auto.
Qed.

Lemma sub_ro_intro : forall E T,
  wf_env E -> wf_typ E T -> sub E T (typ_mut mut_readonly T).
Proof.
  intros. apply sub_readonly_mutable. apply sub_refl; auto.
Qed.

Lemma sub_nf_equiv : forall E T,
  wf_env E -> wf_typ E T ->
  sub E T (normal_form_typing T) /\ sub E (normal_form_typing T) T.
Proof.
  intros E T HE H. split.
  - apply sub_denormalize; auto using wf_typ_nf.
    rewrite nf_idem. apply sub_refl; auto using wf_typ_nf.
  - apply sub_denormalize; auto using wf_typ_nf.
    rewrite nf_idem. apply sub_refl; auto using wf_typ_nf.
Qed.

Lemma sub_nf_sound : forall E S T,
  sub E S T -> sub E (normal_form_typing S) (normal_form_typing T).
Proof.
  intros E S T H.
  destruct (sub_regular _ _ _ H) as [? [? ?]].
  eapply sub_trans. apply (proj2 (sub_nf_equiv E S H0 H1)).
  eapply sub_trans. apply H.
  apply (proj1 (sub_nf_equiv E T H0 H2)).
Qed.

Lemma sub_weakening : forall E F G S T,
  sub (G ++ E) S T -> wf_env (G ++ F ++ E) -> sub (G ++ F ++ E) S T.
Proof.
  intros E F G S T H.
  remember (G ++ E) as E0 eqn:Heq. revert G Heq.
  induction H; intros G Heq HW; subst.
  - apply sub_top; auto. apply wf_typ_weakening; auto using wf_env_uniq.
  - apply sub_refl_tvar; auto. apply wf_typ_weakening; auto using wf_env_uniq.
  - eapply sub_trans_tvar; eauto using binds_weaken.
  - apply sub_arrow; auto.
  - destruct (sub_regular _ _ _ H) as [? [? ?]].
    apply sub_all with (L := L \u dom (G ++ F ++ E)); auto.
    intros X HX.
    rewrite_env ((X ~ bind_sub T1 ++ G) ++ F ++ E).
    apply H1; auto.
    simpl_env. apply wf_env_sub; auto.
    apply wf_typ_weakening; auto using wf_env_uniq.
  - apply sub_box; auto.
  - apply sub_readonly; auto.
  - apply sub_readonly_mutable; auto.
  - eapply sub_trans; eauto.
  - apply sub_inter_left; auto; apply wf_typ_weakening; auto using wf_env_uniq.
  - apply sub_inter_right; auto; apply wf_typ_weakening; auto using wf_env_uniq.
  - apply sub_inter; auto.
  - apply sub_record; auto.
  - apply sub_readonly_record; auto.
  - apply sub_denormalize; auto; apply wf_typ_weakening; auto using wf_env_uniq.
Qed.


(* ======== Part 2c: narrowing, strengthening, type substitution for subtyping ======== *)

Ltac p2c_ih := match goal with IH : forall F, _ = F ++ _ -> _ |- _ => eapply IH; reflexivity end.

Lemma sub_narrowing : forall Q E F Z P S T,
  sub (F ++ Z ~ bind_sub Q ++ E) S T -> sub E P Q ->
  sub (F ++ Z ~ bind_sub P ++ E) S T.
Proof.
  intros Q E F Z P S T H HPQ.
  assert (HwP : wf_typ E P) by (destruct (sub_regular _ _ _ HPQ) as [? [? ?]]; auto).
  remember (F ++ Z ~ bind_sub Q ++ E) as G.
  generalize dependent F.
  induction H; intros F0 EQ; subst.
  - constructor.
    + eapply wf_env_narrowing; eauto.
    + eapply wf_typ_narrowing; eauto.
  - constructor.
    + eapply wf_env_narrowing; eauto.
    + eapply wf_typ_narrowing; eauto.
  - destruct (sub_regular _ _ _ H0) as [Hwf _].
    assert (Hwf' : wf_env (F0 ++ Z ~ bind_sub P ++ E)) by (eapply wf_env_narrowing; eauto).
    destruct (X == Z).
    + subst X.
      assert (Hu : bind_sub U = bind_sub Q).
      { eapply binds_mid_eq; eauto using wf_env_uniq. }
      inversion Hu; subst U.
      assert (HW : sub (F0 ++ Z ~ bind_sub P ++ E) P Q).
      { pose proof (sub_weakening E (F0 ++ Z ~ bind_sub P) empty P Q HPQ) as HW.
        simpl_env in HW. apply HW. simpl_env. exact Hwf'. }
      eapply sub_trans_tvar with (U := P).
      * apply binds_app_3. apply binds_app_2. constructor. reflexivity.
      * eapply sub_trans; [exact HW | apply IHsub; reflexivity].
    + eapply sub_trans_tvar with (U := U).
      * apply binds_weaken. eapply binds_remove_mid; eauto.
      * apply IHsub; reflexivity.
  - econstructor; p2c_ih.
  - apply sub_all with (L := L).
    + eauto.
    + intros X HX.
      rewrite_env ((X ~ bind_sub T1 ++ F0) ++ Z ~ bind_sub P ++ E).
      apply H1; auto.
  - econstructor; p2c_ih.
  - econstructor; p2c_ih.
  - econstructor; p2c_ih.
  - econstructor; p2c_ih.
  - constructor; try eapply wf_env_narrowing; try eapply wf_typ_narrowing; eauto.
  - constructor; try eapply wf_env_narrowing; try eapply wf_typ_narrowing; eauto.
  - econstructor; p2c_ih.
  - econstructor; p2c_ih.
  - econstructor; p2c_ih.
  - constructor; try eapply wf_typ_narrowing; eauto.
Qed.

Lemma sub_strengthen_typ : forall E F x U S T,
  sub (F ++ x ~ bind_typ U ++ E) S T -> sub (F ++ E) S T.
Proof.
  intros E F x U S T H.
  remember (F ++ x ~ bind_typ U ++ E) as G.
  generalize dependent F.
  induction H; intros F0 EQ; subst.
  - constructor.
    + eapply wf_env_strengthen_typ; eauto.
    + eapply wf_typ_strengthen_typ; eauto using wf_env_uniq.
  - constructor.
    + eapply wf_env_strengthen_typ; eauto.
    + eapply wf_typ_strengthen_typ; eauto using wf_env_uniq.
  - destruct (sub_regular _ _ _ H0) as [Hwf _].
    destruct (X == x).
    + subst X.
      assert (Hu : bind_sub U0 = bind_typ U).
      { eapply binds_mid_eq; eauto using wf_env_uniq. }
      discriminate.
    + eapply sub_trans_tvar with (U := U0).
      * eapply binds_remove_mid; eauto.
      * apply IHsub; reflexivity.
  - econstructor; p2c_ih.
  - apply sub_all with (L := L).
    + apply IHsub; reflexivity.
    + intros X HX.
      rewrite_env ((X ~ bind_sub T1 ++ F0) ++ E).
      apply H1; auto.
  - econstructor; p2c_ih.
  - econstructor; p2c_ih.
  - econstructor; p2c_ih.
  - econstructor; p2c_ih.
  - constructor; try eapply wf_env_strengthen_typ; try eapply wf_typ_strengthen_typ; eauto using wf_env_uniq.
  - constructor; try eapply wf_env_strengthen_typ; try eapply wf_typ_strengthen_typ; eauto using wf_env_uniq.
  - econstructor; p2c_ih.
  - econstructor; p2c_ih.
  - econstructor; p2c_ih.
  - destruct (sub_regular _ _ _ H1) as [Hwf _].
    constructor; try eapply wf_typ_strengthen_typ; eauto using wf_env_uniq.
Qed.

Lemma p2c_fresh : forall F Z b E,
  wf_env (F ++ Z ~ b ++ E) -> Z `notin` dom E.
Proof.
  intros F Z b E H.
  apply wf_env_uniq in H.
  apply uniq_app_2 in H.
  change (uniq ((Z, b) :: E)) in H.
  apply uniq_cons_iff in H. tauto.
Qed.

Lemma sub_through_subst_tt : forall Q E F Z S T P,
  sub (F ++ Z ~ bind_sub Q ++ E) S T -> sub E P Q ->
  sub (map (subst_tb Z P) F ++ E) (subst_tt Z P S) (subst_tt Z P T).
Proof.
  intros Q E F Z S T P H HPQ.
  destruct (sub_regular _ _ _ HPQ) as [HwE [HwP HwQ]].
  assert (HtP : type P) by (eapply wf_typ_type; eauto).
  remember (F ++ Z ~ bind_sub Q ++ E) as G.
  generalize dependent F.
  induction H; intros F0 EQ; subst.
  - assert (Hwf : wf_env (map (subst_tb Z P) F0 ++ E)) by (eapply wf_env_subst_tb; eauto).
    simpl. constructor; auto.
    eapply wf_typ_subst_tb; eauto using wf_env_uniq.
  - assert (Hwf : wf_env (map (subst_tb Z P) F0 ++ E)) by (eapply wf_env_subst_tb; eauto).
    apply sub_refl; auto.
    eapply wf_typ_subst_tb; eauto using wf_env_uniq.
  - destruct (sub_regular _ _ _ H0) as [Hwf _].
    pose proof (p2c_fresh _ _ _ _ Hwf) as HZE.
    assert (Hwf' : wf_env (map (subst_tb Z P) F0 ++ E)) by (eapply wf_env_subst_tb; eauto).
    destruct (X == Z).
    + subst X.
      assert (Hu : bind_sub U = bind_sub Q).
      { eapply binds_mid_eq; eauto using wf_env_uniq. }
      inversion Hu; subst U.
      assert (HW : sub (map (subst_tb Z P) F0 ++ E) P Q).
      { pose proof (sub_weakening E (map (subst_tb Z P) F0) empty P Q HPQ) as HW.
        simpl_env in HW. apply HW. simpl_env. exact Hwf'. }
      assert (Hfr : subst_tt Z P Q = Q).
      { apply subst_tt_fresh.
        pose proof (wf_typ_fv _ _ HwQ). fsetdec. }
      specialize (IHsub F0 eq_refl). rewrite Hfr in IHsub.
      simpl. destruct (Z == Z); [| congruence].
      eapply sub_trans; eauto.
    + simpl. destruct (X == Z); [congruence |].
      eapply sub_trans_tvar with (U := subst_tt Z P U).
      * apply binds_app_iff in H.
        destruct H as [H | H].
        -- apply binds_app_2.
           change (bind_sub (subst_tt Z P U)) with (subst_tb Z P (bind_sub U)).
           apply binds_map_2; auto.
        -- apply binds_app_iff in H. destruct H as [H | H].
           ++ apply binds_one_iff in H. destruct H as [? ?]; congruence.
           ++ assert (HwU : wf_typ E U) by (eapply wf_typ_from_binds_sub; eauto).
              rewrite (subst_tt_fresh Z P U).
              ** apply binds_app_3; auto.
              ** pose proof (wf_typ_fv _ _ HwU). fsetdec.
      * apply IHsub; reflexivity.
  - simpl. econstructor; p2c_ih.
  - simpl. apply sub_all with (L := L \u {{Z}}).
    + apply IHsub; reflexivity.
    + intros X HX.
      assert (HXZ : X <> Z) by fsetdec.
      rewrite (subst_tt_open_tt_var Z X P S2) by auto.
      rewrite (subst_tt_open_tt_var Z X P T2) by auto.
      replace (X ~ bind_sub (subst_tt Z P T1) ++ map (subst_tb Z P) F0 ++ E)
        with (map (subst_tb Z P) (X ~ bind_sub T1 ++ F0) ++ E) by (simpl; reflexivity).
      apply H1; auto.
  - simpl. econstructor; p2c_ih.
  - simpl. econstructor; p2c_ih.
  - simpl. econstructor; p2c_ih.
  - econstructor; p2c_ih.
  - assert (Hwf' : wf_env (map (subst_tb Z P) F0 ++ E)) by (eapply wf_env_subst_tb; eauto).
    simpl. constructor; auto; eapply wf_typ_subst_tb; eauto using wf_env_uniq.
  - assert (Hwf' : wf_env (map (subst_tb Z P) F0 ++ E)) by (eapply wf_env_subst_tb; eauto).
    simpl. constructor; auto; eapply wf_typ_subst_tb; eauto using wf_env_uniq.
  - simpl. econstructor; p2c_ih.
  - simpl. econstructor; p2c_ih.
  - simpl. econstructor; p2c_ih.
  - destruct (sub_regular _ _ _ H1) as [Hwf _].
    assert (Hwf' : wf_env (map (subst_tb Z P) F0 ++ E)) by (eapply wf_env_subst_tb; eauto).
    specialize (IHsub F0 eq_refl).
    apply sub_nf_sound in IHsub.
    rewrite <- (nf_subst T1 Z P), <- (nf_subst T2 Z P) in IHsub.
    apply sub_denormalize; auto; eapply wf_typ_subst_tb; eauto using wf_env_uniq.
Qed.


(* ======== Part 3a: regularity of typing, value facts ======== *)

Lemma value_expr_mut :
  (forall v, value v -> expr v) /\
  (forall r, value_record_comp r -> record_comp r).
Proof.
  apply value_mutind; intros.
  - assumption.
  - assumption.
  - constructor.
  - constructor. constructor.
  - constructor. assumption.
  - constructor. constructor. assumption.
  - constructor.
  - constructor. assumption.
Qed.

Lemma p3a_wf_env_typ_inv : forall E x V,
  wf_env (x ~ bind_typ V ++ E) -> wf_env E /\ wf_typ E V /\ x `notin` dom E.
Proof.
  intros E x V H. inversion H; subst. auto.
Qed.

Lemma p3a_wf_env_sub_inv : forall E x V,
  wf_env (x ~ bind_sub V ++ E) -> wf_env E /\ wf_typ E V /\ x `notin` dom E.
Proof.
  intros E x V H. inversion H; subst. auto.
Qed.

Lemma value_expr : forall v, value v -> expr v.
Proof. intros. exact (proj1 value_expr_mut v H). Qed.

Lemma value_record_comp_record_comp : forall r,
  value_record_comp r -> record_comp r.
Proof. intros. exact (proj2 value_expr_mut r H). Qed.

Lemma typing_regular_mut :
  (forall E R e T, typing E R e T ->
     wf_env E /\ wf_sig E R /\ wf_typ E T /\ expr e) /\
  (forall E R r T, typing_record_comp E R r T ->
     wf_env E /\ wf_sig E R /\ wf_typ E T /\ record_comp r).
Proof.
  apply typing_mutind.
  - (* var *)
    intros E R x T Hw Hs Hb.
    repeat split. all: try assumption. exact (wf_typ_from_binds_typ _ _ _ Hw Hb). apply expr_var.
  - (* abs *)
    intros L E R V e1 T1 Hs Ht IH.
    pick fresh x.
    destruct (IH x ltac:(fsetdec)) as (Hw & _ & Hty & _).
    destruct (p3a_wf_env_typ_inv _ _ _ Hw) as (Hw' & Hv & Hn).
    repeat split.
    + exact Hw'.
    + exact Hs.
    + apply wf_typ_arrow. exact Hv.
      apply (wf_typ_strengthen_typ E nil x V T1); [exact Hty | exact (wf_env_uniq _ Hw)].
    + apply (expr_abs L V e1 (wf_typ_type _ _ Hv)).
      intros y Hy. destruct (IH y Hy) as (_ & _ & _ & He). exact He.
  - (* app *)
    intros T1 E R e1 e2 T2 Hs H1 IH1 H2 IH2.
    destruct IH1 as (Hw & _ & Ht & He1).
    destruct IH2 as (_ & _ & _ & He2).
    inversion Ht; subst.
    repeat split; eauto using expr_app.
  - (* tabs *)
    intros L E R V e1 T1 Hs Ht IH.
    pick fresh x.
    destruct (IH x ltac:(fsetdec)) as (Hw & _ & Hty & _).
    destruct (p3a_wf_env_sub_inv _ _ _ Hw) as (Hw' & Hv & Hn).
    repeat split.
    + exact Hw'.
    + exact Hs.
    + apply (wf_typ_all L); [exact Hv|].
      intros y Hy. destruct (IH y Hy) as (_ & _ & H3 & _). exact H3.
    + apply (expr_tabs L V e1 (wf_typ_type _ _ Hv)).
      intros y Hy. destruct (IH y Hy) as (_ & _ & _ & He). exact He.
  - (* tapp *)
    intros T1 E R e1 T T2 Hs H1 IH1 Hsub.
    destruct IH1 as (Hw & _ & Ht & He1).
    destruct (sub_regular _ _ _ Hsub) as (_ & HT & _).
    inversion Ht as [| | | L0 E0 T1' T2' HT1 Hall | | | |]; subst.
    repeat split; auto.
    + pick fresh X for (L0 `union` fv_tt T2 `union` dom E).
      rewrite (subst_tt_intro X T2 T); [| fsetdec | eauto using wf_typ_type].
      assert (Hx : wf_typ (nil ++ X ~ bind_sub T1 ++ E) (open_tt T2 X)) by (apply Hall; fsetdec).
      pose proof (wf_typ_subst_tb nil T1 E X T (open_tt T2 X) Hx HT (wf_env_uniq _ Hw)) as H3.
      exact H3.
    + apply expr_tapp; [exact He1 | exact (wf_typ_type _ _ HT)].
  - (* sub *)
    intros S E R e T Hs H1 IH1 Hsub.
    destruct IH1 as (Hw & _ & _ & He).
    destruct (sub_regular _ _ _ Hsub) as (_ & _ & HT).
    repeat split; auto.
  - (* let *)
    intros L T1 T2 e1 e2 E R Hs H1 IH1 Ht IH.
    destruct IH1 as (Hw & _ & HT1 & He1).
    pick fresh x.
    destruct (IH x ltac:(fsetdec)) as (Hw2 & _ & Hty & _).
    repeat split; auto.
    + apply (wf_typ_strengthen_typ E nil x T1 T2); [exact Hty | exact (wf_env_uniq _ Hw2)].
    + apply (expr_let L); auto.
      intros y Hy. destruct (IH y Hy) as (_ & _ & _ & He). exact He.
  - (* box *)
    intros E R e T Hs H1 IH.
    destruct IH as (Hw & _ & Ht & He).
    repeat split; eauto using wf_typ_box, expr_box.
  - (* unbox *)
    intros E R e T Hs H1 IH.
    destruct IH as (Hw & _ & Ht & He).
    inversion Ht; subst.
    repeat split; eauto using expr_unbox.
  - (* set_box *)
    intros E R e1 e2 T Hs H1 IH1 H2 IH2.
    destruct IH1 as (Hw & _ & Ht & He1).
    destruct IH2 as (_ & _ & Ht2 & He2).
    repeat split; eauto using expr_set_box.
  - (* ref *)
    intros E R l T Hw Hs Hb.
    repeat split; eauto using wf_typ_box, expr_ref, wf_sig_binds_wf_typ.
  - (* seal *)
    intros E R e T H IH.
    destruct IH as (Hw & Hs & Ht & He).
    repeat split; eauto using wf_typ_readonly, expr_seal.
  - (* unbox_readonly *)
    intros E R e T H IH.
    destruct IH as (Hw & Hs & Ht & He).
    inversion Ht; subst.
    try match goal with Hb : wf_typ _ (typ_box _) |- _ => inversion Hb; subst end.
    try match goal with Hb : wf_typ _ (typ_record _ _) |- _ => inversion Hb; subst end.
    repeat split; eauto using wf_typ_readonly, expr_unbox.
  - (* record *)
    intros E R r T H IH.
    destruct IH as (Hw & Hs & Ht & He).
    repeat split; eauto using expr_record.
  - (* record_read *)
    intros E R e a T H IH.
    destruct IH as (Hw & Hs & Ht & He).
    inversion Ht; subst.
    repeat split; eauto using expr_record_read.
  - (* record_read_readonly *)
    intros E R e a T H IH.
    destruct IH as (Hw & Hs & Ht & He).
    inversion Ht; subst.
    try match goal with Hb : wf_typ _ (typ_box _) |- _ => inversion Hb; subst end.
    try match goal with Hb : wf_typ _ (typ_record _ _) |- _ => inversion Hb; subst end.
    repeat split; eauto using wf_typ_readonly, expr_record_read.
  - (* record_write *)
    intros E R e1 a e2 T H1 IH1 H2 IH2.
    destruct IH1 as (Hw & Hs & Ht & He1).
    destruct IH2 as (_ & _ & Ht2 & He2).
    repeat split; eauto using expr_record_write.
  - (* record_empty *)
    intros E R Hw Hs.
    repeat split; eauto using wf_typ_top, record_comp_empty.
  - (* record_exp *)
    intros E R a e r T Tr Hn H1 IH1 H2 IH2.
    destruct IH1 as (Hw & Hs & Ht & Hr).
    destruct IH2 as (_ & _ & HT & He).
    repeat split; eauto using wf_typ_intersect, wf_typ_record, record_comp_exp.
  - (* record_ref *)
    intros E R a l r T Tr Hn H1 IH1 Hb.
    destruct IH1 as (Hw & Hs & Ht & Hr).
    repeat split; eauto using wf_typ_intersect, wf_typ_record, record_comp_ref, wf_sig_binds_wf_typ.
Qed.

Lemma typing_regular : forall E R e T, typing E R e T ->
  wf_env E /\ wf_sig E R /\ wf_typ E T /\ expr e.
Proof. intros. exact (proj1 typing_regular_mut E R e T H). Qed.

Lemma typing_record_regular : forall E R r T, typing_record_comp E R r T ->
  wf_env E /\ wf_sig E R /\ wf_typ E T /\ record_comp r.
Proof. intros. exact (proj2 typing_regular_mut E R r T H). Qed.

(* ======== Part 3b: inversion of typing ======== *)

Lemma p3a_typing_refl : forall E R e T, typing E R e T -> sub E T T.
Proof.
  intros E R e T H.
  destruct (typing_regular _ _ _ _ H) as (Hw & _ & Ht & _).
  apply sub_refl; assumption.
Qed.

Lemma typing_inv_abs : forall E R V e1 T,
  typing E R (exp_abs V e1) T ->
  exists T1 L,
    (forall x, x `notin` L -> typing (x ~ bind_typ V ++ E) R (open_ee e1 x) T1) /\
    sub E (typ_arrow V T1) T.
Proof.
  intros E R V e1 T H. remember (exp_abs V e1) as e.
  induction H; inversion Heqe; subst.
  - exists T1, L. split; [assumption | eapply p3a_typing_refl; eapply typing_abs; eauto].
  - destruct (IHtyping eq_refl) as (T1 & L & J1 & J2). exists T1, L. eauto using sub_trans.
Qed.

Lemma typing_inv_tabs : forall E R V e1 T,
  typing E R (exp_tabs V e1) T ->
  exists T1 L,
    (forall X, X `notin` L ->
       typing (X ~ bind_sub V ++ E) R (open_te e1 X) (open_tt T1 X)) /\
    sub E (typ_all V T1) T.
Proof.
  intros E R V e1 T H. remember (exp_tabs V e1) as e.
  induction H; inversion Heqe; subst.
  - exists T1, L. split; [assumption | eapply p3a_typing_refl; eapply typing_tabs; eauto].
  - destruct (IHtyping eq_refl) as (T1 & L & J1 & J2). exists T1, L. eauto using sub_trans.
Qed.

Lemma typing_inv_app : forall E R e1 e2 T,
  typing E R (exp_app e1 e2) T ->
  exists T1 T2, typing E R e1 (typ_arrow T1 T2) /\ typing E R e2 T1 /\ sub E T2 T.
Proof.
  intros E R e1 e2 T H. remember (exp_app e1 e2) as e.
  induction H; inversion Heqe; subst.
  - exists T1, T2. split; [assumption | split; [assumption | eapply p3a_typing_refl; eapply typing_app; eauto]].
  - destruct (IHtyping eq_refl) as (T1 & T2 & J1 & J2 & J3). exists T1, T2. eauto using sub_trans.
Qed.

Lemma typing_inv_tapp : forall E R e1 V T,
  typing E R (exp_tapp e1 V) T ->
  exists T1 T2, typing E R e1 (typ_all T1 T2) /\ sub E V T1 /\
    sub E (open_tt T2 V) T.
Proof.
  intros E R e1 V T H. remember (exp_tapp e1 V) as e.
  induction H; inversion Heqe; subst.
  - exists T1, T2. split; [assumption | split; [assumption | eapply p3a_typing_refl; eapply typing_tapp; eauto]].
  - destruct (IHtyping eq_refl) as (T1 & T2 & J1 & J2 & J3). exists T1, T2. eauto using sub_trans.
Qed.

Lemma typing_inv_let : forall E R e1 e2 T,
  typing E R (exp_let e1 e2) T ->
  exists T1 T2 L, typing E R e1 T1 /\
    (forall x, x `notin` L -> typing (x ~ bind_typ T1 ++ E) R (open_ee e2 x) T2) /\
    sub E T2 T.
Proof.
  intros E R e1 e2 T H. remember (exp_let e1 e2) as e.
  induction H; inversion Heqe; subst.
  - destruct (IHtyping eq_refl) as (T1 & T2 & L & J1 & J2 & J3). exists T1, T2, L. eauto using sub_trans.
  - exists T1, T2, L. split; [assumption | split; [assumption | eapply p3a_typing_refl; eapply typing_let; eauto]].
Qed.

Lemma typing_inv_box : forall E R e T,
  typing E R (exp_box e) T ->
  exists T1, typing E R e T1 /\ sub E (typ_box T1) T.
Proof.
  intros E R e T H. remember (exp_box e) as e0.
  induction H; inversion Heqe0; subst.
  - destruct (IHtyping eq_refl) as (T1 & J1 & J2). exists T1. eauto using sub_trans.
  - exists T. split; [assumption | eapply p3a_typing_refl; eapply typing_box; eauto].
Qed.

Lemma typing_inv_unbox : forall E R e T,
  typing E R (exp_unbox e) T ->
  (exists T1, typing E R e (typ_box T1) /\ sub E T1 T) \/
  (exists T1, typing E R e (typ_mut mut_readonly (typ_box T1)) /\
              sub E (typ_mut mut_readonly T1) T).
Proof.
  intros E R e T H. remember (exp_unbox e) as e0.
  induction H; inversion Heqe0; subst.
  - destruct (IHtyping eq_refl) as [(T1 & J1 & J2) | (T1 & J1 & J2)].
    + left. exists T1. eauto using sub_trans.
    + right. exists T1. eauto using sub_trans.
  - left. exists T. split; [assumption | eapply p3a_typing_refl; eapply typing_unbox; eauto].
  - right. exists T. split; [assumption | eapply p3a_typing_refl; eapply typing_unbox_readonly; eauto].
Qed.

Lemma typing_inv_set_box : forall E R e1 e2 T,
  typing E R (exp_set_box e1 e2) T ->
  exists T1, typing E R e1 (typ_box T1) /\ typing E R e2 T1 /\ sub E T1 T.
Proof.
  intros E R e1 e2 T H. remember (exp_set_box e1 e2) as e.
  induction H; inversion Heqe; subst.
  - destruct (IHtyping eq_refl) as (T1 & J1 & J2 & J3). exists T1. eauto using sub_trans.
  - exists T. split; [assumption | split; [assumption | eapply p3a_typing_refl; eapply typing_set_box; eauto]].
Qed.

Lemma typing_inv_ref : forall E R l T,
  typing E R (exp_ref l) T ->
  exists T1, Signatures.binds l (bind_sig T1) R /\ sub E (typ_box T1) T.
Proof.
  intros E R l T H. remember (exp_ref l) as e.
  induction H; inversion Heqe; subst.
  - destruct (IHtyping eq_refl) as (T1 & J1 & J2). exists T1. eauto using sub_trans.
  - exists T. split; [assumption | eapply p3a_typing_refl; eapply typing_ref; eauto].
Qed.

Lemma typing_inv_seal : forall E R e T,
  typing E R (exp_seal e) T ->
  exists T1, typing E R e T1 /\ sub E (typ_mut mut_readonly T1) T.
Proof.
  intros E R e T H. remember (exp_seal e) as e0.
  induction H; inversion Heqe0; subst.
  - destruct (IHtyping eq_refl) as (T1 & J1 & J2). exists T1. eauto using sub_trans.
  - exists T. split; [assumption | eapply p3a_typing_refl; eapply typing_seal; eauto].
Qed.

Lemma typing_inv_record : forall E R r T,
  typing E R (exp_record r) T ->
  exists T1, typing_record_comp E R r T1 /\ sub E T1 T.
Proof.
  intros E R r T H. remember (exp_record r) as e.
  induction H; inversion Heqe; subst.
  - destruct (IHtyping eq_refl) as (T1 & J1 & J2). exists T1. eauto using sub_trans.
  - exists T. split; [assumption | eapply p3a_typing_refl; eapply typing_record; eauto].
Qed.

Lemma typing_inv_record_read : forall E R e a T,
  typing E R (exp_record_read e a) T ->
  (exists T1, typing E R e (typ_record a T1) /\ sub E T1 T) \/
  (exists T1, typing E R e (typ_mut mut_readonly (typ_record a T1)) /\
              sub E (typ_mut mut_readonly T1) T).
Proof.
  intros E R e a T H. remember (exp_record_read e a) as e0.
  induction H; inversion Heqe0; subst.
  - destruct (IHtyping eq_refl) as [(T1 & J1 & J2) | (T1 & J1 & J2)].
    + left. exists T1. eauto using sub_trans.
    + right. exists T1. eauto using sub_trans.
  - left. exists T. split; [assumption | eapply p3a_typing_refl; eapply typing_record_read; eauto].
  - right. exists T. split; [assumption | eapply p3a_typing_refl; eapply typing_record_read_readonly; eauto].
Qed.

Lemma typing_inv_record_write : forall E R e1 a e2 T,
  typing E R (exp_record_write e1 a e2) T ->
  exists T1, typing E R e1 (typ_record a T1) /\ typing E R e2 T1 /\ sub E T1 T.
Proof.
  intros E R e1 a e2 T H. remember (exp_record_write e1 a e2) as e.
  induction H; inversion Heqe; subst.
  - destruct (IHtyping eq_refl) as (T1 & J1 & J2 & J3). exists T1. eauto using sub_trans.
  - exists T. split; [assumption | split; [assumption | eapply p3a_typing_refl; eapply typing_record_write; eauto]].
Qed.

(* ======== Part 3c: weakening ======== *)

Lemma typing_weakening_mut :
  (forall E R e T, typing E R e T ->
     forall G F E0, E = G ++ E0 -> wf_env (G ++ F ++ E0) ->
       typing (G ++ F ++ E0) R e T) /\
  (forall E R r T, typing_record_comp E R r T ->
     forall G F E0, E = G ++ E0 -> wf_env (G ++ F ++ E0) ->
       typing_record_comp (G ++ F ++ E0) R r T).
Proof.
  apply typing_mutind.
  - (* var *)
    intros E R x T Hw Hs Hb G F E0 HE Hw'. subst E.
    apply typing_var; [exact Hw' | apply wf_sig_weakening; assumption | apply binds_weaken; assumption].
  - (* abs *)
    intros L E R V e1 T1 Hs Ht IH G F E0 HE Hw'. subst E.
    apply (typing_abs (L `union` dom (G ++ F ++ E0)));
      [apply wf_sig_weakening; assumption |].
    intros x Hx.
    destruct (typing_regular _ _ _ _ (Ht x ltac:(fsetdec))) as (Hwx & _).
    destruct (p3a_wf_env_typ_inv _ _ _ Hwx) as (Hw0 & Hv & Hn).
    assert (Hw2 : wf_env (x ~ bind_typ V ++ G ++ F ++ E0)).
    { apply wf_env_typ; [exact Hw' | | fsetdec].
      apply wf_typ_weakening; [exact Hv | exact (wf_env_uniq _ Hw')]. }
    exact (IH x ltac:(fsetdec) (x ~ bind_typ V ++ G) F E0 eq_refl Hw2).
  - (* app *)
    intros T1 E R e1 e2 T2 Hs H1 IH1 H2 IH2 G F E0 HE Hw'. subst E.
    eapply typing_app; [apply wf_sig_weakening; assumption | eapply IH1 | eapply IH2]; eauto.
  - (* tabs *)
    intros L E R V e1 T1 Hs Ht IH G F E0 HE Hw'. subst E.
    apply (typing_tabs (L `union` dom (G ++ F ++ E0)));
      [apply wf_sig_weakening; assumption |].
    intros x Hx.
    destruct (typing_regular _ _ _ _ (Ht x ltac:(fsetdec))) as (Hwx & _).
    destruct (p3a_wf_env_sub_inv _ _ _ Hwx) as (Hw0 & Hv & Hn).
    assert (Hw2 : wf_env (x ~ bind_sub V ++ G ++ F ++ E0)).
    { apply wf_env_sub; [exact Hw' | | fsetdec].
      apply wf_typ_weakening; [exact Hv | exact (wf_env_uniq _ Hw')]. }
    exact (IH x ltac:(fsetdec) (x ~ bind_sub V ++ G) F E0 eq_refl Hw2).
  - (* tapp *)
    intros T1 E R e1 T T2 Hs H1 IH1 Hsub G F E0 HE Hw'. subst E.
    eapply typing_tapp; [apply wf_sig_weakening; assumption | eapply IH1 | apply sub_weakening]; eauto.
  - (* sub *)
    intros S E R e T Hs H1 IH1 Hsub G F E0 HE Hw'. subst E.
    eapply typing_sub; [apply wf_sig_weakening; assumption | eapply IH1 | apply sub_weakening]; eauto.
  - (* let *)
    intros L T1 T2 e1 e2 E R Hs H1 IH1 Ht IH G F E0 HE Hw'. subst E.
    apply (typing_let (L `union` dom (G ++ F ++ E0)) T1);
      [apply wf_sig_weakening; assumption | eapply IH1; eauto |].
    intros x Hx.
    destruct (typing_regular _ _ _ _ (Ht x ltac:(fsetdec))) as (Hwx & _).
    destruct (p3a_wf_env_typ_inv _ _ _ Hwx) as (Hw0 & Hv & Hn).
    assert (Hw2 : wf_env (x ~ bind_typ T1 ++ G ++ F ++ E0)).
    { apply wf_env_typ; [exact Hw' | | fsetdec].
      apply wf_typ_weakening; [exact Hv | exact (wf_env_uniq _ Hw')]. }
    exact (IH x ltac:(fsetdec) (x ~ bind_typ T1 ++ G) F E0 eq_refl Hw2).
  - (* box *)
    intros E R e T Hs H1 IH G F E0 HE Hw'. subst E.
    apply typing_box; [apply wf_sig_weakening; assumption | eapply IH; eauto].
  - (* unbox *)
    intros E R e T Hs H1 IH G F E0 HE Hw'. subst E.
    apply typing_unbox; [apply wf_sig_weakening; assumption | eapply IH; eauto].
  - (* set_box *)
    intros E R e1 e2 T Hs H1 IH1 H2 IH2 G F E0 HE Hw'. subst E.
    apply typing_set_box; [apply wf_sig_weakening; assumption | eapply IH1 | eapply IH2]; eauto.
  - (* ref *)
    intros E R l T Hw Hs Hb G F E0 HE Hw'. subst E.
    apply typing_ref; [exact Hw' | apply wf_sig_weakening; assumption | assumption].
  - (* seal *)
    intros E R e T H IH G F E0 HE Hw'. subst E.
    apply typing_seal. eapply IH; eauto.
  - (* unbox_readonly *)
    intros E R e T H IH G F E0 HE Hw'. subst E.
    apply typing_unbox_readonly. eapply IH; eauto.
  - (* record *)
    intros E R r T H IH G F E0 HE Hw'. subst E.
    apply typing_record. eapply IH; eauto.
  - (* record_read *)
    intros E R e a T H IH G F E0 HE Hw'. subst E.
    apply typing_record_read. eapply IH; eauto.
  - (* record_read_readonly *)
    intros E R e a T H IH G F E0 HE Hw'. subst E.
    apply typing_record_read_readonly. eapply IH; eauto.
  - (* record_write *)
    intros E R e1 a e2 T H1 IH1 H2 IH2 G F E0 HE Hw'. subst E.
    apply typing_record_write; [eapply IH1 | eapply IH2]; eauto.
  - (* record_empty *)
    intros E R Hw Hs G F E0 HE Hw'. subst E.
    apply typing_record_empty; [exact Hw' | apply wf_sig_weakening; assumption].
  - (* record_exp *)
    intros E R a e r T Tr Hn H1 IH1 H2 IH2 G F E0 HE Hw'. subst E.
    apply typing_record_exp; [exact Hn | eapply IH1 | eapply IH2]; eauto.
  - (* record_ref *)
    intros E R a l r T Tr Hn H1 IH1 Hb G F E0 HE Hw'. subst E.
    apply typing_record_ref; [exact Hn | eapply IH1 | exact Hb]; eauto.
Qed.

Lemma typing_weakening : forall E F G R e T,
  typing (G ++ E) R e T -> wf_env (G ++ F ++ E) ->
  typing (G ++ F ++ E) R e T.
Proof. intros. exact (proj1 typing_weakening_mut _ _ _ _ H G F E eq_refl H0). Qed.

Lemma typing_record_weakening : forall E F G R r T,
  typing_record_comp (G ++ E) R r T -> wf_env (G ++ F ++ E) ->
  typing_record_comp (G ++ F ++ E) R r T.
Proof. intros. exact (proj2 typing_weakening_mut _ _ _ _ H G F E eq_refl H0). Qed.

(* extension of the store typing *)
Lemma typing_sig_weakening_mut :
  (forall E R e T, typing E R e T ->
     forall R', wf_sig E (R' ++ R) -> typing E (R' ++ R) e T) /\
  (forall E R r T, typing_record_comp E R r T ->
     forall R', wf_sig E (R' ++ R) -> typing_record_comp E (R' ++ R) r T).
Proof.
  apply typing_mutind.
  - (* var *)
    intros E R x T Hw Hs Hb R' Hs'.
    apply typing_var; assumption.
  - (* abs *)
    intros L E R V e1 T1 Hs Ht IH R' Hs'.
    apply (typing_abs L); [exact Hs' |].
    intros x Hx.
    destruct (typing_regular _ _ _ _ (Ht x Hx)) as (Hwx & _).
    apply IH; [exact Hx |].
    exact (wf_sig_weakening E (x ~ bind_typ V) nil (R' ++ R) Hs' Hwx).
  - (* app *)
    intros T1 E R e1 e2 T2 Hs H1 IH1 H2 IH2 R' Hs'.
    eapply typing_app; [exact Hs' | eapply IH1 | eapply IH2]; eauto.
  - (* tabs *)
    intros L E R V e1 T1 Hs Ht IH R' Hs'.
    apply (typing_tabs L); [exact Hs' |].
    intros x Hx.
    destruct (typing_regular _ _ _ _ (Ht x Hx)) as (Hwx & _).
    apply IH; [exact Hx |].
    exact (wf_sig_weakening E (x ~ bind_sub V) nil (R' ++ R) Hs' Hwx).
  - (* tapp *)
    intros T1 E R e1 T T2 Hs H1 IH1 Hsub R' Hs'.
    eapply typing_tapp; [exact Hs' | eapply IH1 | exact Hsub]; eauto.
  - (* sub *)
    intros S E R e T Hs H1 IH1 Hsub R' Hs'.
    eapply typing_sub; [exact Hs' | eapply IH1 | exact Hsub]; eauto.
  - (* let *)
    intros L T1 T2 e1 e2 E R Hs H1 IH1 Ht IH R' Hs'.
    apply (typing_let L T1); [exact Hs' | eapply IH1; eauto |].
    intros x Hx.
    destruct (typing_regular _ _ _ _ (Ht x Hx)) as (Hwx & _).
    apply IH; [exact Hx |].
    exact (wf_sig_weakening E (x ~ bind_typ T1) nil (R' ++ R) Hs' Hwx).
  - (* box *)
    intros E R e T Hs H1 IH R' Hs'.
    apply typing_box; [exact Hs' | eapply IH; eauto].
  - (* unbox *)
    intros E R e T Hs H1 IH R' Hs'.
    apply typing_unbox; [exact Hs' | eapply IH; eauto].
  - (* set_box *)
    intros E R e1 e2 T Hs H1 IH1 H2 IH2 R' Hs'.
    apply typing_set_box; [exact Hs' | eapply IH1 | eapply IH2]; eauto.
  - (* ref *)
    intros E R l T Hw Hs Hb R' Hs'.
    apply typing_ref; [exact Hw | exact Hs' | apply Signatures.binds_app_3; exact Hb].
  - (* seal *)
    intros E R e T H IH R' Hs'.
    apply typing_seal. eapply IH; eauto.
  - (* unbox_readonly *)
    intros E R e T H IH R' Hs'.
    apply typing_unbox_readonly. eapply IH; eauto.
  - (* record *)
    intros E R r T H IH R' Hs'.
    apply typing_record. eapply IH; eauto.
  - (* record_read *)
    intros E R e a T H IH R' Hs'.
    apply typing_record_read. eapply IH; eauto.
  - (* record_read_readonly *)
    intros E R e a T H IH R' Hs'.
    apply typing_record_read_readonly. eapply IH; eauto.
  - (* record_write *)
    intros E R e1 a e2 T H1 IH1 H2 IH2 R' Hs'.
    apply typing_record_write; [eapply IH1 | eapply IH2]; eauto.
  - (* record_empty *)
    intros E R Hw Hs R' Hs'.
    apply typing_record_empty; [exact Hw | exact Hs'].
  - (* record_exp *)
    intros E R a e r T Tr Hn H1 IH1 H2 IH2 R' Hs'.
    apply typing_record_exp; [exact Hn | eapply IH1 | eapply IH2]; eauto.
  - (* record_ref *)
    intros E R a l r T Tr Hn H1 IH1 Hb R' Hs'.
    apply typing_record_ref; [exact Hn | eapply IH1 | apply Signatures.binds_app_3; exact Hb]; eauto.
Qed.

Lemma typing_sig_weakening : forall E R R' e T,
  typing E R e T -> wf_sig E (R' ++ R) -> typing E (R' ++ R) e T.
Proof. intros. exact (proj1 typing_sig_weakening_mut _ _ _ _ H R' H0). Qed.

Lemma typing_record_sig_weakening : forall E R R' r T,
  typing_record_comp E R r T -> wf_sig E (R' ++ R) ->
  typing_record_comp E (R' ++ R) r T.
Proof. intros. exact (proj2 typing_sig_weakening_mut _ _ _ _ H R' H0). Qed.



(* ======== Part 3d: substitution ======== *)

Lemma p3b_type_P : forall E0 P Q, sub E0 P Q -> type P.
Proof.
  intros. destruct (sub_regular _ _ _ H) as [_ [? _]]. eauto using wf_typ_type.
Qed.

Lemma p3b_wf_env_te : forall F Z Q E0 P,
  wf_env (F ++ Z ~ bind_sub Q ++ E0) -> sub E0 P Q ->
  wf_env (map (subst_tb Z P) F ++ E0).
Proof.
  intros. destruct (sub_regular _ _ _ H0) as [_ [? _]].
  eapply wf_env_subst_tb; eauto.
Qed.

Lemma p3b_wf_sig_te : forall F Z Q E0 P R,
  wf_env (F ++ Z ~ bind_sub Q ++ E0) -> wf_sig E0 R -> sub E0 P Q ->
  wf_sig (map (subst_tb Z P) F ++ E0) R.
Proof.
  intros.
  exact (@wf_sig_weakening E0 (map (subst_tb Z P) F) nil R H0
           (p3b_wf_env_te _ _ _ _ _ H H1)).
Qed.

Lemma typing_through_subst_ee_mut :
  (forall E R e T, typing E R e T ->
     forall F x U E0 u, E = F ++ x ~ bind_typ U ++ E0 ->
       typing E0 R u U -> typing (F ++ E0) R (subst_ee x u e) T) /\
  (forall E R r T, typing_record_comp E R r T ->
     forall F x U E0 u, E = F ++ x ~ bind_typ U ++ E0 ->
       typing E0 R u U -> typing_record_comp (F ++ E0) R (subst_ee_record x u r) T).
Proof.
  apply typing_mutind.
  - (* var *)
    intros E R x T Hwf Hsig Hb F x0 U E0 u Heq Hu. subst. simpl.
    destruct (x == x0).
    + subst x0.
      assert (T = U) by (injection (binds_mid_eq _ _ _ _ _ _ Hb (wf_env_uniq _ Hwf)); auto).
      subst T.
      pose proof (wf_env_strengthen_typ _ _ _ _ Hwf) as Hwf'.
      pose proof (@typing_weakening E0 F nil R u U) as Hw.
      simpl_env in Hw. apply Hw; auto.
    + apply typing_var.
      * eapply wf_env_strengthen_typ; eauto.
      * eapply wf_sig_strengthen_typ; eauto.
      * eapply binds_remove_mid; eauto.
  - (* abs *)
    intros L E R V e1 T1 Hsig Hbody IH F x U E0 u Heq Hu. subst. simpl.
    assert (Hexpr : expr u) by (destruct (typing_regular _ _ _ _ Hu) as [_ [_ [_ ?]]]; auto).
    apply typing_abs with (L := L \u {{x}}).
    + eapply wf_sig_strengthen_typ; eauto.
    + intros y Hy.
      rewrite subst_ee_open_ee_var by (auto || fsetdec).
      pose proof (IH y ltac:(fsetdec) (y ~ bind_typ V ++ F) x U E0 u ltac:(simpl_env; reflexivity) Hu) as H.
      simpl_env in H. auto.
  - (* app *)
    intros T1 E R e1 e2 T2 Hsig H1 IH1 H2 IH2 F x U E0 u Heq Hu. subst. simpl.
    apply typing_app with (T1 := T1).
    + eapply wf_sig_strengthen_typ; eauto.
    + eapply IH1; eauto.
    + eapply IH2; eauto.
  - (* tabs *)
    intros L E R V e1 T1 Hsig Hbody IH F x U E0 u Heq Hu. subst. simpl.
    assert (Hexpr : expr u) by (destruct (typing_regular _ _ _ _ Hu) as [_ [_ [_ ?]]]; auto).
    apply typing_tabs with (L := L \u {{x}}).
    + eapply wf_sig_strengthen_typ; eauto.
    + intros X HX.
      rewrite subst_ee_open_te_var by auto.
      pose proof (IH X ltac:(fsetdec) (X ~ bind_sub V ++ F) x U E0 u ltac:(simpl_env; reflexivity) Hu) as H.
      simpl_env in H. auto.
  - (* tapp *)
    intros T1 E R e1 T T2 Hsig H1 IH1 Hs F x U E0 u Heq Hu. subst. simpl.
    apply typing_tapp with (T1 := T1).
    + eapply wf_sig_strengthen_typ; eauto.
    + eapply IH1; eauto.
    + eapply sub_strengthen_typ; eauto.
  - (* sub *)
    intros S E R e T Hsig H1 IH1 Hs F x U E0 u Heq Hu. subst.
    apply typing_sub with (S := S).
    + eapply wf_sig_strengthen_typ; eauto.
    + eapply IH1; eauto.
    + eapply sub_strengthen_typ; eauto.
  - (* let *)
    intros L T1 T2 e1 e2 E R Hsig H1 IH1 Hbody IH F x U E0 u Heq Hu. subst. simpl.
    assert (Hexpr : expr u) by (destruct (typing_regular _ _ _ _ Hu) as [_ [_ [_ ?]]]; auto).
    apply typing_let with (L := L \u {{x}}) (T1 := T1).
    + eapply wf_sig_strengthen_typ; eauto.
    + eapply IH1; eauto.
    + intros y Hy.
      rewrite subst_ee_open_ee_var by (auto || fsetdec).
      pose proof (IH y ltac:(fsetdec) (y ~ bind_typ T1 ++ F) x U E0 u ltac:(simpl_env; reflexivity) Hu) as H.
      simpl_env in H. auto.
  - (* box *)
    intros E R e T Hsig H1 IH1 F x U E0 u Heq Hu. subst. simpl.
    apply typing_box.
    + eapply wf_sig_strengthen_typ; eauto.
    + eapply IH1; eauto.
  - (* unbox *)
    intros E R e T Hsig H1 IH1 F x U E0 u Heq Hu. subst. simpl.
    apply typing_unbox.
    + eapply wf_sig_strengthen_typ; eauto.
    + eapply IH1; eauto.
  - (* set_box *)
    intros E R e1 e2 T Hsig H1 IH1 H2 IH2 F x U E0 u Heq Hu. subst. simpl.
    apply typing_set_box.
    + eapply wf_sig_strengthen_typ; eauto.
    + eapply IH1; eauto.
    + eapply IH2; eauto.
  - (* ref *)
    intros E R l T Hwf Hsig Hb F x U E0 u Heq Hu. subst. simpl.
    apply typing_ref; auto.
    + eapply wf_env_strengthen_typ; eauto.
    + eapply wf_sig_strengthen_typ; eauto.
  - (* seal *)
    intros E R e T H1 IH1 F x U E0 u Heq Hu. subst. simpl.
    apply typing_seal. eapply IH1; eauto.
  - (* unbox_readonly *)
    intros E R e T H1 IH1 F x U E0 u Heq Hu. subst. simpl.
    apply typing_unbox_readonly. eapply IH1; eauto.
  - (* record *)
    intros E R r T H1 IH1 F x U E0 u Heq Hu. subst. simpl.
    apply typing_record. eapply IH1; eauto.
  - (* record_read *)
    intros E R e a T H1 IH1 F x U E0 u Heq Hu. subst. simpl.
    apply typing_record_read. eapply IH1; eauto.
  - (* record_read_readonly *)
    intros E R e a T H1 IH1 F x U E0 u Heq Hu. subst. simpl.
    apply typing_record_read_readonly. eapply IH1; eauto.
  - (* record_write *)
    intros E R e1 a e2 T H1 IH1 H2 IH2 F x U E0 u Heq Hu. subst. simpl.
    apply typing_record_write with (T := T).
    + eapply IH1; eauto.
    + eapply IH2; eauto.
  - (* record_empty *)
    intros E R Hwf Hsig F x U E0 u Heq Hu. subst. simpl.
    apply typing_record_empty.
    + eapply wf_env_strengthen_typ; eauto.
    + eapply wf_sig_strengthen_typ; eauto.
  - (* record_exp *)
    intros E R a e r T Tr Hdom H1 IH1 H2 IH2 F x U E0 u Heq Hu. subst. simpl.
    apply typing_record_exp.
    + rewrite record_dom_subst_ee. auto.
    + eapply IH1; eauto.
    + eapply IH2; eauto.
  - (* record_ref *)
    intros E R a l r T Tr Hdom H1 IH1 Hb F x U E0 u Heq Hu. subst. simpl.
    apply typing_record_ref.
    + rewrite record_dom_subst_ee. auto.
    + eapply IH1; eauto.
    + auto.
Qed.

Lemma typing_through_subst_ee : forall E F x u e T U R,
  typing (F ++ x ~ bind_typ U ++ E) R e T -> typing E R u U ->
  typing (F ++ E) R (subst_ee x u e) T.
Proof. intros. exact (proj1 typing_through_subst_ee_mut _ _ _ _ H F x U E u eq_refl H0). Qed.

Lemma typing_through_subst_te_mut :
  (forall E R e T, typing E R e T ->
     forall F Z Q E0 P, E = F ++ Z ~ bind_sub Q ++ E0 ->
       wf_sig E0 R -> sub E0 P Q ->
       typing (map (subst_tb Z P) F ++ E0) R (subst_te Z P e) (subst_tt Z P T)) /\
  (forall E R r T, typing_record_comp E R r T ->
     forall F Z Q E0 P, E = F ++ Z ~ bind_sub Q ++ E0 ->
       wf_sig E0 R -> sub E0 P Q ->
       typing_record_comp (map (subst_tb Z P) F ++ E0) R
         (subst_te_record Z P r) (subst_tt Z P T)).
Proof.
  apply typing_mutind.
  - (* var *)
    intros E R x T Hwf Hsig Hb F Z Q E0 P Heq Hs HsubP. subst. simpl.
    apply typing_var.
    + eapply p3b_wf_env_te; eauto.
    + eapply p3b_wf_sig_te; eauto.
    + destruct (binds_app_1 _ _ _ _ _ Hb) as [H | H].
      * apply binds_app_2.
        exact (binds_map_2 _ _ (subst_tb Z P) x (bind_typ T) F H).
      * destruct (binds_app_1 _ _ _ _ _ H) as [H1 | H1].
        { apply binds_one_2 in H1. discriminate. }
        { assert (HZ : Z `notin` dom E0)
            by (eapply fresh_mid_tail; eapply wf_env_uniq; eauto).
          rewrite (wf_env_binds_subst_fresh_typ E0 x T Z P
                     (wf_sig_wf_env _ _ Hs) H1 HZ).
          apply binds_app_3. auto. }
  - (* abs *)
    intros L E R V e1 T1 Hsig Hbody IH F Z Q E0 P Heq Hs HsubP. subst. simpl.
    pose proof (p3b_type_P _ _ _ HsubP) as HP.
    apply typing_abs with (L := L \u {{Z}}).
    + eapply p3b_wf_sig_te; eauto using wf_sig_wf_env.
    + intros y Hy.
      rewrite subst_te_open_ee_var.
      assert (H : typing (y ~ bind_typ (subst_tt Z P V) ++ map (subst_tb Z P) F ++ E0) R
                    (subst_te Z P (open_ee e1 y)) (subst_tt Z P T1))
        by exact (IH y ltac:(fsetdec) (y ~ bind_typ V ++ F) Z Q E0 P
                    ltac:(simpl_env; reflexivity) Hs HsubP).
      exact H.
  - (* app *)
    intros T1 E R e1 e2 T2 Hsig H1 IH1 H2 IH2 F Z Q E0 P Heq Hs HsubP. subst. simpl.
    apply typing_app with (T1 := subst_tt Z P T1).
    + eapply p3b_wf_sig_te; eauto using wf_sig_wf_env.
    + exact (IH1 F Z Q E0 P eq_refl Hs HsubP).
    + exact (IH2 F Z Q E0 P eq_refl Hs HsubP).
  - (* tabs *)
    intros L E R V e1 T1 Hsig Hbody IH F Z Q E0 P Heq Hs HsubP. subst. simpl.
    pose proof (p3b_type_P _ _ _ HsubP) as HP.
    apply typing_tabs with (L := L \u {{Z}}).
    + eapply p3b_wf_sig_te; eauto using wf_sig_wf_env.
    + intros X HX.
      rewrite subst_te_open_te_var by (auto || fsetdec).
      rewrite subst_tt_open_tt_var by (auto || fsetdec).
      assert (H : typing (X ~ bind_sub (subst_tt Z P V) ++ map (subst_tb Z P) F ++ E0) R
                    (subst_te Z P (open_te e1 X)) (subst_tt Z P (open_tt T1 X)))
        by exact (IH X ltac:(fsetdec) (X ~ bind_sub V ++ F) Z Q E0 P
                    ltac:(simpl_env; reflexivity) Hs HsubP).
      exact H.
  - (* tapp *)
    intros T1 E R e1 T T2 Hsig H1 IH1 Hsb F Z Q E0 P Heq Hs HsubP. subst. simpl.
    pose proof (p3b_type_P _ _ _ HsubP) as HP.
    rewrite subst_tt_open_tt by auto.
    apply typing_tapp with (T1 := subst_tt Z P T1).
    + eapply p3b_wf_sig_te; eauto using wf_sig_wf_env.
    + exact (IH1 F Z Q E0 P eq_refl Hs HsubP).
    + eapply sub_through_subst_tt; eauto.
  - (* sub *)
    intros S E R e T Hsig H1 IH1 Hsb F Z Q E0 P Heq Hs HsubP. subst.
    apply typing_sub with (S := subst_tt Z P S).
    + eapply p3b_wf_sig_te; eauto using wf_sig_wf_env.
    + exact (IH1 F Z Q E0 P eq_refl Hs HsubP).
    + eapply sub_through_subst_tt; eauto.
  - (* let *)
    intros L T1 T2 e1 e2 E R Hsig H1 IH1 Hbody IH F Z Q E0 P Heq Hs HsubP. subst. simpl.
    apply typing_let with (L := L \u {{Z}}) (T1 := subst_tt Z P T1).
    + eapply p3b_wf_sig_te; eauto using wf_sig_wf_env.
    + exact (IH1 F Z Q E0 P eq_refl Hs HsubP).
    + intros y Hy.
      rewrite subst_te_open_ee_var.
      assert (H : typing (y ~ bind_typ (subst_tt Z P T1) ++ map (subst_tb Z P) F ++ E0) R
                    (subst_te Z P (open_ee e2 y)) (subst_tt Z P T2))
        by exact (IH y ltac:(fsetdec) (y ~ bind_typ T1 ++ F) Z Q E0 P
                    ltac:(simpl_env; reflexivity) Hs HsubP).
      exact H.
  - (* box *)
    intros E R e T Hsig H1 IH1 F Z Q E0 P Heq Hs HsubP. subst. simpl.
    apply typing_box.
    + eapply p3b_wf_sig_te; eauto using wf_sig_wf_env.
    + exact (IH1 F Z Q E0 P eq_refl Hs HsubP).
  - (* unbox *)
    intros E R e T Hsig H1 IH1 F Z Q E0 P Heq Hs HsubP. subst. simpl.
    apply typing_unbox.
    + eapply p3b_wf_sig_te; eauto using wf_sig_wf_env.
    + exact (IH1 F Z Q E0 P eq_refl Hs HsubP).
  - (* set_box *)
    intros E R e1 e2 T Hsig H1 IH1 H2 IH2 F Z Q E0 P Heq Hs HsubP. subst. simpl.
    apply typing_set_box.
    + eapply p3b_wf_sig_te; eauto using wf_sig_wf_env.
    + exact (IH1 F Z Q E0 P eq_refl Hs HsubP).
    + exact (IH2 F Z Q E0 P eq_refl Hs HsubP).
  - (* ref *)
    intros E R l T Hwf Hsig Hb F Z Q E0 P Heq Hs HsubP. subst. simpl.
    assert (HZ : Z `notin` dom E0)
      by (eapply fresh_mid_tail; eapply wf_env_uniq; eauto).
    rewrite (wf_sig_binds_subst_fresh E0 R l T Z P Hs Hb HZ).
    apply typing_ref; auto.
    + eapply p3b_wf_env_te; eauto.
    + eapply p3b_wf_sig_te; eauto.
  - (* seal *)
    intros E R e T H1 IH1 F Z Q E0 P Heq Hs HsubP. subst. simpl.
    apply typing_seal. exact (IH1 F Z Q E0 P eq_refl Hs HsubP).
  - (* unbox_readonly *)
    intros E R e T H1 IH1 F Z Q E0 P Heq Hs HsubP. subst. simpl.
    apply typing_unbox_readonly. exact (IH1 F Z Q E0 P eq_refl Hs HsubP).
  - (* record *)
    intros E R r T H1 IH1 F Z Q E0 P Heq Hs HsubP. subst. simpl.
    apply typing_record. exact (IH1 F Z Q E0 P eq_refl Hs HsubP).
  - (* record_read *)
    intros E R e a T H1 IH1 F Z Q E0 P Heq Hs HsubP. subst. simpl.
    apply typing_record_read. exact (IH1 F Z Q E0 P eq_refl Hs HsubP).
  - (* record_read_readonly *)
    intros E R e a T H1 IH1 F Z Q E0 P Heq Hs HsubP. subst. simpl.
    apply typing_record_read_readonly. exact (IH1 F Z Q E0 P eq_refl Hs HsubP).
  - (* record_write *)
    intros E R e1 a e2 T H1 IH1 H2 IH2 F Z Q E0 P Heq Hs HsubP. subst. simpl.
    apply typing_record_write with (T := subst_tt Z P T).
    + exact (IH1 F Z Q E0 P eq_refl Hs HsubP).
    + exact (IH2 F Z Q E0 P eq_refl Hs HsubP).
  - (* record_empty *)
    intros E R Hwf Hsig F Z Q E0 P Heq Hs HsubP. subst. simpl.
    apply typing_record_empty.
    + eapply p3b_wf_env_te; eauto.
    + eapply p3b_wf_sig_te; eauto.
  - (* record_exp *)
    intros E R a e r T Tr Hdom H1 IH1 H2 IH2 F Z Q E0 P Heq Hs HsubP. subst. simpl.
    apply typing_record_exp.
    + rewrite record_dom_subst_te. auto.
    + exact (IH1 F Z Q E0 P eq_refl Hs HsubP).
    + exact (IH2 F Z Q E0 P eq_refl Hs HsubP).
  - (* record_ref *)
    intros E R a l r T Tr Hdom H1 IH1 Hb F Z Q E0 P Heq Hs HsubP. subst. simpl.
    assert (HZ : Z `notin` dom E0)
      by (eapply fresh_mid_tail; eapply wf_env_uniq; eapply wf_sig_wf_env;
          eapply (proj1 (proj2 (typing_record_regular _ _ _ _ H1)))).
    pose proof (wf_sig_binds_subst_fresh E0 R l T Z P Hs Hb HZ) as Hfr.
    assert (Hb' : Signatures.binds l (bind_sig (subst_tt Z P T)) R)
      by (rewrite Hfr; auto).
    apply typing_record_ref.
    + rewrite record_dom_subst_te. auto.
    + exact (IH1 F Z Q E0 P eq_refl Hs HsubP).
    + auto.
Qed.

Lemma typing_through_subst_te : forall Q E F Z e T P R,
  typing (F ++ Z ~ bind_sub Q ++ E) R e T -> wf_sig E R -> sub E P Q ->
  typing (map (subst_tb Z P) F ++ E) R (subst_te Z P e) (subst_tt Z P T).
Proof. intros. exact (proj1 typing_through_subst_te_mut _ _ _ _ H F Z Q E P eq_refl H0 H1). Qed.

(* consequences used by preservation *)
Lemma typing_open_ee : forall E R e1 u T1 T2 L,
  (forall x, x `notin` L -> typing (x ~ bind_typ T1 ++ E) R (open_ee e1 x) T2) ->
  typing E R u T1 ->
  typing E R (open_ee e1 u) T2.
Proof.
  intros E R e1 u T1 T2 L H Hu.
  pick fresh x for (L \u fv_ee e1).
  assert (Hexpr : expr u) by (destruct (typing_regular _ _ _ _ Hu) as [_ [_ [_ ?]]]; auto).
  rewrite (subst_ee_intro x u e1) by auto.
  exact (@typing_through_subst_ee E nil x u (open_ee e1 x) T2 T1 R (H x ltac:(auto)) Hu).
Qed.


Lemma typing_open_te : forall E R e1 V T1 T2 L,
  (forall X, X `notin` L ->
     typing (X ~ bind_sub V ++ E) R (open_te e1 X) (open_tt T1 X)) ->
  wf_sig E R -> sub E T2 V ->
  typing E R (open_te e1 T2) (open_tt T1 T2).
Proof.
  intros E R e1 V T1 T2 L H Hs Hsb.
  pick fresh X for (L \u fv_te e1 \u fv_tt T1 \u dom E).
  assert (HT : type T2) by (eapply p3b_type_P; eauto).
  rewrite (subst_te_intro X T2 e1) by auto.
  rewrite (subst_tt_intro X T1 T2) by auto.
  exact (@typing_through_subst_te V E nil X (open_te e1 X) (open_tt T1 X) T2 R
           (H X ltac:(auto)) Hs Hsb).
Qed.


(* ======== Part 4a: generic "upward closed predicate" lemma for subtyping ======== *)

(* [leaf b T] says whether the atomic type T is an acceptable supertype of a
   fixed source type.  [b = true] means "we are under a readonly modality".
   Intersections are conjunctions, top is always acceptable, and a readonly
   modality flips [b] to true. *)
Fixpoint Upg (leaf : bool -> typ -> Prop) (b : bool) (T : typ) {struct T} : Prop :=
  match T with
  | typ_top => True
  | typ_mut _ T' => Upg leaf true T'
  | typ_int T1 T2 => Upg leaf b T1 /\ Upg leaf b T2
  | _ => leaf b T
  end.

Lemma Upg_mono : forall (leaf : bool -> typ -> Prop),
  (forall T, leaf false T -> leaf true T) ->
  forall T b, Upg leaf b T -> Upg leaf true T.
Proof.
  intros leaf H T. induction T; intros b; simpl; auto;
    try (destruct b; auto).
  intros [? ?]. split; eauto.
Qed.

Lemma Upg_impl : forall (leaf leaf' : bool -> typ -> Prop),
  (forall b T, leaf b T -> leaf' b T) ->
  forall T b, Upg leaf b T -> Upg leaf' b T.
Proof.
  intros leaf leaf' H T. induction T; intros b; simpl; auto.
  intros [? ?]. split; eauto.
Qed.

Lemma p4a_merge : forall (leaf : bool -> typ -> Prop),
  (forall b b' A B, leaf b (typ_arrow A B) -> leaf b' (typ_arrow A B)) ->
  (forall b b' A B, leaf b (typ_all A B) -> leaf b' (typ_all A B)) ->
  forall U b mm, Upg leaf b (merge_mutability U mm) <-> Upg leaf true U.
Proof.
  intros leaf Ha Hb U. induction U; intros b mm; simpl; try tauto.
  - split; eauto.
  - split; eauto.
  - rewrite IHU1, IHU2. tauto.
Qed.

Lemma p4a_Upg_nf : forall (leaf : bool -> typ -> Prop) E,
  (forall b b' A B, leaf b (typ_arrow A B) -> leaf b' (typ_arrow A B)) ->
  (forall b b' A B, leaf b (typ_all A B) -> leaf b' (typ_all A B)) ->
  (forall b A B, wf_typ E (typ_arrow A B) ->
     (leaf b (typ_arrow A B) <->
      leaf b (typ_arrow (normal_form_typing A) (normal_form_typing B)))) ->
  (forall b A B, wf_typ E (typ_all A B) ->
     (leaf b (typ_all A B) <->
      leaf b (typ_all (normal_form_typing A) (normal_form_typing B)))) ->
  (forall b A, wf_typ E (typ_box A) ->
     (leaf b (typ_box A) <-> leaf b (typ_box (normal_form_typing A)))) ->
  (forall b a A, wf_typ E (typ_record a A) ->
     (leaf b (typ_record a A) <-> leaf b (typ_record a (normal_form_typing A)))) ->
  forall T, wf_typ E T -> forall b, Upg leaf b (normal_form_typing T) <-> Upg leaf b T.
Proof.
  intros leaf E Ha Hb Hc Hd He Hf T. induction T; intros Hwf b; simpl; try tauto.
  - symmetry. apply Hc. auto.
  - symmetry. apply Hd. auto.
  - symmetry. apply He. auto.
  - inversion Hwf; subst.
    rewrite p4a_merge by auto.
    apply IHT; auto.
  - inversion Hwf; subst.
    rewrite IHT1, IHT2 by auto. tauto.
  - symmetry. apply Hf. auto.
Qed.

Lemma sub_upg_closure : forall E (leaf : bool -> typ -> Prop),
  wf_env E ->
  (forall b X, leaf b (typ_fvar X) -> False) ->
  (forall b J, leaf b (typ_bvar J) -> False) ->
  (forall b S1 S2 T1 T2, sub E T1 S1 -> sub E S2 T2 ->
     leaf b (typ_arrow S1 S2) -> leaf b (typ_arrow T1 T2)) ->
  (forall b S1 S2 T1 T2 L, sub E T1 S1 ->
     (forall X, X `notin` L ->
        sub (X ~ bind_sub T1 ++ E) (open_tt S2 X) (open_tt T2 X)) ->
     leaf b (typ_all S1 S2) -> leaf b (typ_all T1 T2)) ->
  (forall b T1 T2, sub E T1 T2 -> sub E T2 T1 ->
     leaf b (typ_box T1) -> leaf b (typ_box T2)) ->
  (forall b a T1 T2, sub E T1 T2 -> sub E T2 T1 ->
     leaf b (typ_record a T1) -> leaf b (typ_record a T2)) ->
  (forall a T1 T2, sub E T1 T2 ->
     leaf true (typ_record a T1) -> leaf true (typ_record a T2)) ->
  (forall T, leaf false T -> leaf true T) ->
  (forall b b' A B, leaf b (typ_arrow A B) -> leaf b' (typ_arrow A B)) ->
  (forall b b' A B, leaf b (typ_all A B) -> leaf b' (typ_all A B)) ->
  (* compatibility with normal forms *)
  (forall b A B, wf_typ E (typ_arrow A B) ->
     (leaf b (typ_arrow A B) <->
      leaf b (typ_arrow (normal_form_typing A) (normal_form_typing B)))) ->
  (forall b A B, wf_typ E (typ_all A B) ->
     (leaf b (typ_all A B) <->
      leaf b (typ_all (normal_form_typing A) (normal_form_typing B)))) ->
  (forall b A, wf_typ E (typ_box A) ->
     (leaf b (typ_box A) <-> leaf b (typ_box (normal_form_typing A)))) ->
  (forall b a A, wf_typ E (typ_record a A) ->
     (leaf b (typ_record a A) <-> leaf b (typ_record a (normal_form_typing A)))) ->
  forall M T, sub E M T -> forall b, Upg leaf b M -> Upg leaf b T.
Proof.
  intros E leaf Hwfenv H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 M T Hsub.
  remember E as E0 eqn:HE.
  induction Hsub; subst; intros b' Hu; simpl in Hu |- *.
  - exact I.
  - exfalso. eauto.
  - exfalso. eauto.
  - eauto.
  - eauto.
  - eauto.
  - apply IHHsub; auto.
  - apply IHHsub; auto. eapply Upg_mono; eauto.
  - eauto.
  - tauto.
  - tauto.
  - split; eauto.
  - eauto.
  - eauto.
  - rewrite <- (p4a_Upg_nf leaf E H9 H10 H11 H12 H13 H14 T2) by auto.
    apply IHHsub; auto.
    rewrite (p4a_Upg_nf leaf E H9 H10 H11 H12 H13 H14 T1) by auto.
    auto.
Qed.


(* ======== Part 4b: upward-closed predicates for arrow / all / box sources ======== *)

Definition leaf_arrow (E : env) (V B : typ) (b : bool) (T : typ) : Prop :=
  match T with
  | typ_arrow A C => sub E A V /\ sub E B C
  | _ => False
  end.

Definition leaf_all (E : env) (V B : typ) (b : bool) (T : typ) : Prop :=
  match T with
  | typ_all A C => sub E A V /\
      exists L, forall X, X `notin` L ->
        sub (X ~ bind_sub A ++ E) (open_tt B X) (open_tt C X)
  | _ => False
  end.

(* [s = true]: the source is a readonly box; [s = false]: a mutable box.
   Boxes are invariant even under readonly. *)
Definition leaf_box (E : env) (R : typ) (s : bool) (b : bool) (T : typ) : Prop :=
  match T with
  | typ_box T' => (s = true -> b = true) /\ sub E R T' /\ sub E T' R
  | _ => False
  end.

Ltac p4b_vac := intros; simpl in *; try tauto.

Lemma p4b_body_trans : forall E A A' B C C' L,
  sub E A' A ->
  (forall X, X `notin` L -> sub (X ~ bind_sub A ++ E) (open_tt B X) (open_tt C X)) ->
  (forall X, X `notin` L -> sub (X ~ bind_sub A' ++ E) (open_tt C X) (open_tt C' X)) ->
  forall X, X `notin` L -> sub (X ~ bind_sub A' ++ E) (open_tt B X) (open_tt C' X).
Proof.
  intros E A A' B C C' L H1 H2 H3 X Hx.
  eapply sub_trans; [ | apply H3; auto ].
  assert (Hn : sub (nil ++ X ~ bind_sub A' ++ E) (open_tt B X) (open_tt C X)).
  { eapply (sub_narrowing A E nil X A'); [ simpl_env; apply H2; auto | auto ]. }
  simpl_env in Hn. exact Hn.
Qed.

Lemma p4b_wf_all_inv : forall E A C,
  wf_typ E (typ_all A C) -> wf_typ E A /\
  exists L, forall X, X `notin` L -> wf_typ (X ~ bind_sub A ++ E) (open_tt C X).
Proof.
  intros. inversion H; subst. split; auto. exists L; auto.
Qed.

Lemma p4b_nfC : forall E A A' C,
  wf_env E -> wf_typ E (typ_all A C) -> wf_typ E A' ->
  exists L, forall X, X `notin` L ->
    sub (X ~ bind_sub A' ++ E) (open_tt C X) (open_tt (normal_form_typing C) X) /\
    sub (X ~ bind_sub A' ++ E) (open_tt (normal_form_typing C) X) (open_tt C X).
Proof.
  intros E A A' C HE Hw Hw'.
  destruct (p4b_wf_all_inv _ _ _ Hw) as [_ [L H4]].
  exists (L \u dom E). intros X Hx.
  assert (Hw1 : wf_typ (X ~ bind_sub A' ++ E) (open_tt C X)).
  { assert (H0 : wf_typ (nil ++ X ~ bind_sub A' ++ E) (open_tt C X)).
    { eapply wf_typ_narrowing. simpl_env. apply H4. auto. }
    simpl_env in H0. exact H0. }
  assert (HE' : wf_env (X ~ bind_sub A' ++ E)).
  { apply wf_env_sub; auto. }
  destruct (sub_nf_equiv _ _ HE' Hw1) as [H1 H2].
  unfold open_tt in *. rewrite nf_open_tt_rec_var in H1, H2.
  split; assumption.
Qed.

Lemma up_arrow : forall E V B T,
  sub E (typ_arrow V B) T -> Upg (leaf_arrow E V B) false T.
Proof.
  intros E V B T H.
  destruct (sub_regular _ _ _ H) as [HE [Hw _]].
  assert (HV : wf_typ E V) by (inversion Hw; auto).
  assert (HB : wf_typ E B) by (inversion Hw; auto).
  refine (sub_upg_closure E (leaf_arrow E V B) HE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H false _).
  - p4b_vac.
  - p4b_vac.
  - intros b S1 S2 T1 T2 K1 K2 [K3 K4]. simpl.
    split; eapply sub_trans; eauto.
  - p4b_vac.
  - p4b_vac.
  - p4b_vac.
  - p4b_vac.
  - intros T0 H0. destruct T0; simpl in *; tauto.
  - intros; simpl in *; tauto.
  - p4b_vac.
  - intros b A B0 Hwf. simpl.
    assert (HA : wf_typ E A) by (inversion Hwf; auto).
    assert (HB0 : wf_typ E B0) by (inversion Hwf; auto).
    destruct (sub_nf_equiv _ _ HE HA) as [HA1 HA2].
    destruct (sub_nf_equiv _ _ HE HB0) as [HB1 HB2].
    split; intros [H5 H6]; split; eapply sub_trans; eauto.
  - p4b_vac.
  - p4b_vac.
  - p4b_vac.
  - simpl. split; apply sub_refl; auto.
Qed.

Lemma up_all : forall E V B T,
  sub E (typ_all V B) T -> Upg (leaf_all E V B) false T.
Proof.
  intros E V B T H.
  destruct (sub_regular _ _ _ H) as [HE [Hw _]].
  destruct (p4b_wf_all_inv _ _ _ Hw) as [HwV [L0 HwB]].
  refine (sub_upg_closure E (leaf_all E V B) HE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H false _).
  - p4b_vac.
  - p4b_vac.
  - p4b_vac.
  - intros b S1 S2 T1 T2 L H1 H2 [H3 [L' H4]]. simpl.
    split; [ eapply sub_trans; eauto | ].
    exists (L \u L'). intros X Hx.
    refine (p4b_body_trans E S1 T1 B S2 T2 (L \u L') H1 _ _ X Hx).
    + intros Y Hy. apply H4. auto.
    + intros Y Hy. apply H2. auto.
  - p4b_vac.
  - p4b_vac.
  - p4b_vac.
  - intros T0 H0. destruct T0; simpl in *; tauto.
  - p4b_vac.
  - intros; simpl in *; tauto.
  - p4b_vac.
  - intros b A B0 Hwf.
    destruct (p4b_wf_all_inv _ _ _ Hwf) as [HwA _].
    destruct (sub_nf_equiv _ _ HE HwA) as [HA1 HA2].
    assert (HwA' := wf_typ_nf _ _ HwA).
    destruct (p4b_nfC E A A B0 HE Hwf HwA) as [L1 Hc1].
    destruct (p4b_nfC E A (normal_form_typing A) B0 HE Hwf HwA') as [L2 Hc2].
    simpl. split.
    + intros [H5 [L3 H6]]. split; [ eapply sub_trans; eauto | ].
      exists (L1 \u L2 \u L3). intros X Hx.
      refine (p4b_body_trans E A (normal_form_typing A) B B0 (normal_form_typing B0) (L1 \u L2 \u L3) HA2 _ _ X Hx).
      * intros Y Hy. apply H6. auto.
      * intros Y Hy. destruct (Hc2 Y); auto.
    + intros [H5 [L3 H6]]. split; [ eapply sub_trans; eauto | ].
      exists (L1 \u L2 \u L3). intros X Hx.
      refine (p4b_body_trans E (normal_form_typing A) A B (normal_form_typing B0) B0 (L1 \u L2 \u L3) HA1 _ _ X Hx).
      * intros Y Hy. apply H6. auto.
      * intros Y Hy. destruct (Hc1 Y); auto.
  - p4b_vac.
  - p4b_vac.
  - simpl. split; [ apply sub_refl; auto | ].
    exists (L0 \u dom E). intros X Hx. apply sub_refl.
    + apply wf_env_sub; auto.
    + apply HwB; auto.
Qed.

Lemma p4b_box_closure : forall E R s T M,
  wf_env E -> sub E M T -> forall b, Upg (leaf_box E R s) b M -> Upg (leaf_box E R s) b T.
Proof.
  intros E R s T M HE H.
  refine (sub_upg_closure E (leaf_box E R s) HE _ _ _ _ _ _ _ _ _ _ _ _ _ _ M T H).
  - p4b_vac.
  - p4b_vac.
  - p4b_vac.
  - p4b_vac.
  - intros b T1 T2 H1 H2 [H3 [H4 H5]]. simpl.
    split; [ exact H3 | split; eapply sub_trans; eauto ].
  - p4b_vac.
  - p4b_vac.
  - intros T0 H0. destruct T0; simpl in *; tauto.
  - p4b_vac.
  - p4b_vac.
  - p4b_vac.
  - p4b_vac.
  - intros b A Hwf. simpl.
    assert (HA : wf_typ E A) by (inversion Hwf; auto).
    destruct (sub_nf_equiv _ _ HE HA) as [HA1 HA2].
    split; intros [H5 [H6 H7]]; (split; [ exact H5 | split; eapply sub_trans; eauto ]).
  - p4b_vac.
Qed.

Lemma up_box : forall E R T,
  sub E (typ_box R) T -> Upg (leaf_box E R false) false T.
Proof.
  intros E R T H.
  destruct (sub_regular _ _ _ H) as [HE [Hw _]].
  assert (HR : wf_typ E R) by (inversion Hw; auto).
  eapply p4b_box_closure; [ exact HE | exact H | ].
  simpl. split; [ intros; discriminate | split; apply sub_refl; auto ].
Qed.

Lemma up_robox : forall E R T,
  sub E (typ_mut mut_readonly (typ_box R)) T -> Upg (leaf_box E R true) false T.
Proof.
  intros E R T H.
  destruct (sub_regular _ _ _ H) as [HE [Hw _]].
  assert (HR : wf_typ E R) by (inversion Hw; subst; match goal with Q : wf_typ _ (typ_box _) |- _ => inversion Q; auto end).
  eapply p4b_box_closure; [ exact HE | exact H | ].
  simpl. split; [ intros; reflexivity | split; apply sub_refl; auto ].
Qed.

Lemma sub_arrow_inv : forall E V B A C,
  sub E (typ_arrow V B) (typ_arrow A C) -> sub E A V /\ sub E B C.
Proof.
  intros. apply up_arrow in H. exact H.
Qed.

Lemma sub_all_inv : forall E V B A C,
  sub E (typ_all V B) (typ_all A C) ->
  sub E A V /\
  exists L, forall X, X `notin` L ->
    sub (X ~ bind_sub A ++ E) (open_tt B X) (open_tt C X).
Proof.
  intros. apply up_all in H. exact H.
Qed.


(* ======== Part 4c: record sources and canonical forms ======== *)

(* Atoms of a record source: [a] is the label looked up, [o] is the type
   stored in the corresponding cell (if the label is present).
   [s = true]: the source is sealed (readonly); [s = false]: mutable. *)
Definition leaf_rec (E : env) (a : atom) (o : option typ) (s b : bool) (T : typ) : Prop :=
  match T with
  | typ_record a' T' =>
      if b then
        (if a' == a then (match o with Some R => sub E R T' | None => False end) else True)
      else if s then False
      else
        (if a' == a then (match o with Some R => sub E R T' /\ sub E T' R | None => False end)
         else True)
  | _ => False
  end.

Lemma p4c_closure : forall E a o s,
  wf_env E -> forall M T, sub E M T -> forall b,
  Upg (leaf_rec E a o s) b M -> Upg (leaf_rec E a o s) b T.
Proof.
  intros E a o s HE.
  apply (sub_upg_closure E (leaf_rec E a o s) HE).
  - intros b X H. simpl in H. contradiction.
  - intros b J H. simpl in H. contradiction.
  - intros b S1 S2 T1 T2 _ _ H. simpl in H. contradiction.
  - intros b S1 S2 T1 T2 L _ _ H. simpl in H. contradiction.
  - intros b T1 T2 _ _ H. simpl in H. contradiction.
  - intros b a' T1 T2 H1 H2 H. simpl in *.
    destruct b; destruct (a' == a); try assumption.
    + destruct o; try assumption. eapply sub_trans; eauto.
    + destruct s; try assumption. destruct o; try assumption.
      destruct H as [H3 H4]. split; eapply sub_trans; eauto.
  - intros a' T1 T2 H1 H. simpl in *.
    destruct (a' == a); try assumption.
    destruct o; try assumption. eapply sub_trans; eauto.
  - intros T H. destruct T; simpl in *; try assumption.
    destruct (a0 == a); [|exact I].
    destruct s; try contradiction.
    destruct o; try contradiction. destruct H as [H3 H4]. assumption.
  - intros b b' A B H. simpl in H. contradiction.
  - intros b b' A B H. simpl in H. contradiction.
  - intros b A B _. simpl. tauto.
  - intros b A B _. simpl. tauto.
  - intros b A _. simpl. tauto.
  - intros b a' A Hwf.
    assert (HA : wf_typ E A) by (inversion Hwf; assumption).
    destruct (sub_nf_equiv E A HE HA) as [H1 H2].
    simpl.
    destruct b; destruct (a' == a); try tauto.
    + destruct o; try tauto. split; intro H; eapply sub_trans; eauto.
    + destruct s; try tauto. destruct o; try tauto.
      split; intros [H3 H4]; split; eapply sub_trans; eauto.
Qed.

Lemma p4c_notin_lookup : forall a r,
  a `notin` record_dom r -> record_lookup_ref a r = None.
Proof.
  induction r; simpl; intros H; auto.
  destruct (a === a0).
  - subst. exfalso. apply H. fsetdec.
  - apply IHr. fsetdec.
Qed.

Lemma p4c_none_some : forall E a T0 s b T,
  leaf_rec E a None s b T -> leaf_rec E a (Some T0) s b T.
Proof.
  intros. destruct T; simpl in *; try assumption.
  destruct b; destruct s; destruct (a0 == a); try exact I; try contradiction.
Qed.

Lemma p4c_comp_up : forall E R r S0,
  typing_record_comp E R r S0 -> value_record_comp r -> forall a,
  (forall l, record_lookup_ref a r = Some l ->
     exists T0, Signatures.binds l (bind_sig T0) R /\
       Upg (leaf_rec E a (Some T0) false) false S0 /\
       Upg (leaf_rec E a (Some T0) true) true S0) /\
  (record_lookup_ref a r = None ->
       Upg (leaf_rec E a None false) false S0 /\
       Upg (leaf_rec E a None true) true S0).
Proof.
  intros E R r S0 Ht. induction Ht; intros Hv a0.
  - split; simpl; intros; try discriminate. split; exact I.
  - inversion Hv.
  - inversion Hv; subst. destruct (IHHt ltac:(assumption) a0) as [IH1 IH2].
    assert (Hreg := typing_record_regular _ _ _ _ Ht).
    destruct Hreg as [HE [HR _]].
    assert (HwT : wf_typ E T) by (eapply wf_sig_binds_wf_typ; eauto).
    pose proof (sub_refl E T HE HwT) as Hrefl.
    simpl. destruct (a0 === a) as [Heq | Hne].
    + subst a0. rewrite (p4c_notin_lookup _ _ H) in IH2.
      destruct (IH2 eq_refl) as [IH3 IH4].
      split.
      * intros ll Hl. inversion Hl; subst. exists T. split; [assumption|].
        split; split.
        -- destruct (a == a); [|congruence]. split; assumption.
        -- eapply Upg_impl; [|exact IH3]. intros. apply p4c_none_some. assumption.
        -- destruct (a == a); [|congruence]. assumption.
        -- eapply Upg_impl; [|exact IH4]. intros. apply p4c_none_some. assumption.
      * intros Hl. discriminate.
    + split.
      * intros ll Hl. destruct (IH1 ll Hl) as [T0 [Hb [H3 H4]]].
        exists T0. split; [assumption|]. split; split; try assumption.
        -- destruct (a == a0); [congruence|exact I].
        -- destruct (a == a0); [congruence|exact I].
      * intros Hl. destruct (IH2 Hl) as [H3 H4]. split; split; try assumption.
        -- destruct (a == a0); [congruence|exact I].
        -- destruct (a == a0); [congruence|exact I].
Qed.

(* A value record component [r] with type [S0] : for every label [a], the
   supertypes of [S0] (resp. of [ro S0]) satisfy the predicate. *)
Lemma up_comp : forall E R r S0,
  typing_record_comp E R r S0 -> value_record_comp r -> forall a,
  (forall l, record_lookup_ref a r = Some l ->
     exists T0, Signatures.binds l (bind_sig T0) R /\
       (forall T, sub E S0 T -> Upg (leaf_rec E a (Some T0) false) false T) /\
       (forall T, sub E (typ_mut mut_readonly S0) T ->
                  Upg (leaf_rec E a (Some T0) true) false T)) /\
  (record_lookup_ref a r = None ->
       (forall T, sub E S0 T -> Upg (leaf_rec E a None false) false T) /\
       (forall T, sub E (typ_mut mut_readonly S0) T ->
                  Upg (leaf_rec E a None true) false T)).
Proof.
  intros E R r S0 Ht Hv a.
  destruct (typing_record_regular _ _ _ _ Ht) as [HE _].
  destruct (p4c_comp_up _ _ _ _ Ht Hv a) as [H1 H2].
  split.
  - intros l Hl. destruct (H1 l Hl) as [T0 [Hb [H3 H4]]].
    exists T0. split; [assumption|]. split.
    + intros T Hs. eapply p4c_closure; eauto.
    + intros T Hs. eapply p4c_closure; [exact HE|exact Hs|]. simpl. assumption.
  - intros Hl. destruct (H2 Hl) as [H3 H4]. split.
    + intros T Hs. eapply p4c_closure; eauto.
    + intros T Hs. eapply p4c_closure; [exact HE|exact Hs|]. simpl. assumption.
Qed.

Lemma p4c_ref_up : forall E R l T,
  typing E R (exp_ref l) T ->
  exists T0, Signatures.binds l (bind_sig T0) R /\ Upg (leaf_box E T0 false) false T.
Proof.
  intros. destruct (typing_inv_ref _ _ _ _ H) as [T0 [Hb Hs]].
  exists T0. split; [assumption|]. apply up_box. assumption.
Qed.

Lemma p4c_sref_up : forall E R l T,
  typing E R (exp_seal (exp_ref l)) T ->
  exists T0, Signatures.binds l (bind_sig T0) R /\ Upg (leaf_box E T0 true) false T.
Proof.
  intros. destruct (typing_inv_seal _ _ _ _ H) as [T1 [Ht Hs]].
  destruct (typing_inv_ref _ _ _ _ Ht) as [T0 [Hb Hs1]].
  exists T0. split; [assumption|]. apply up_robox.
  eapply sub_trans; [|exact Hs]. apply sub_readonly. assumption.
Qed.

Lemma p4c_rec_up : forall E R r T, value_record_comp r ->
  typing E R (exp_record r) T -> forall a,
  (forall l, record_lookup_ref a r = Some l ->
     exists T0, Signatures.binds l (bind_sig T0) R /\
       Upg (leaf_rec E a (Some T0) false) false T) /\
  (record_lookup_ref a r = None -> Upg (leaf_rec E a None false) false T).
Proof.
  intros E R r T Hv Ht a.
  destruct (typing_inv_record _ _ _ _ Ht) as [T1 [Hc Hs]].
  destruct (up_comp _ _ _ _ Hc Hv a) as [A B]. split.
  - intros l Hl. destruct (A l Hl) as [T0 [Hb [H1 H2]]].
    exists T0. split; [assumption|]. apply H1. assumption.
  - intros Hl. destruct (B Hl) as [H1 H2]. apply H1. assumption.
Qed.

Lemma p4c_srec_up : forall E R r T, value_record_comp r ->
  typing E R (exp_seal (exp_record r)) T -> forall a,
  (forall l, record_lookup_ref a r = Some l ->
     exists T0, Signatures.binds l (bind_sig T0) R /\
       Upg (leaf_rec E a (Some T0) true) false T) /\
  (record_lookup_ref a r = None -> Upg (leaf_rec E a None true) false T).
Proof.
  intros E R r T Hv Ht a.
  destruct (typing_inv_seal _ _ _ _ Ht) as [T1 [Ht1 Hs1]].
  destruct (typing_inv_record _ _ _ _ Ht1) as [T2 [Hc Hs]].
  assert (Hs' : sub E (typ_mut mut_readonly T2) T)
    by (eapply sub_trans; [apply sub_readonly; eassumption | assumption]).
  destruct (up_comp _ _ _ _ Hc Hv a) as [A B]. split.
  - intros l Hl. destruct (A l Hl) as [T0 [Hb [H1 H2]]].
    exists T0. split; [assumption|]. apply H2. assumption.
  - intros Hl. destruct (B Hl) as [H1 H2]. apply H2. assumption.
Qed.

Lemma p4c_fresh_atom : exists a : atom, True.
Proof. destruct (atom_fresh {}) as [a _]. exists a. exact I. Qed.

Lemma canon_arrow : forall E R v A C,
  value v -> typing E R v (typ_arrow A C) -> exists V e, v = exp_abs V e.
Proof.
  intros E R v A C Hv Ht. destruct p4c_fresh_atom as [a _].
  inversion Hv; subst.
  - eauto.
  - destruct (typing_inv_tabs _ _ _ _ _ Ht) as [T1 [L [_ Hs]]].
    apply up_all in Hs. simpl in Hs. contradiction.
  - destruct (p4c_ref_up _ _ _ _ Ht) as [T0 [_ H]]. simpl in H. contradiction.
  - destruct (p4c_sref_up _ _ _ _ Ht) as [T0 [_ H]]. simpl in H. contradiction.
  - destruct (p4c_rec_up _ _ _ _ H Ht a) as [A1 A2].
    destruct (record_lookup_ref a r) eqn:Hl.
    + destruct (A1 l eq_refl) as [T0 [_ H1]]. simpl in H1. contradiction.
    + specialize (A2 eq_refl). simpl in A2. contradiction.
  - destruct (p4c_srec_up _ _ _ _ H Ht a) as [A1 A2].
    destruct (record_lookup_ref a r) eqn:Hl.
    + destruct (A1 l eq_refl) as [T0 [_ H1]]. simpl in H1. contradiction.
    + specialize (A2 eq_refl). simpl in A2. contradiction.
Qed.

Lemma canon_all : forall E R v A C,
  value v -> typing E R v (typ_all A C) -> exists V e, v = exp_tabs V e.
Proof.
  intros E R v A C Hv Ht. destruct p4c_fresh_atom as [a _].
  inversion Hv; subst.
  - destruct (typing_inv_abs _ _ _ _ _ Ht) as [T1 [L [_ Hs]]].
    apply up_arrow in Hs. simpl in Hs. contradiction.
  - eauto.
  - destruct (p4c_ref_up _ _ _ _ Ht) as [T0 [_ H]]. simpl in H. contradiction.
  - destruct (p4c_sref_up _ _ _ _ Ht) as [T0 [_ H]]. simpl in H. contradiction.
  - destruct (p4c_rec_up _ _ _ _ H Ht a) as [A1 A2].
    destruct (record_lookup_ref a r) eqn:Hl.
    + destruct (A1 l eq_refl) as [T0 [_ H1]]. simpl in H1. contradiction.
    + specialize (A2 eq_refl). simpl in A2. contradiction.
  - destruct (p4c_srec_up _ _ _ _ H Ht a) as [A1 A2].
    destruct (record_lookup_ref a r) eqn:Hl.
    + destruct (A1 l eq_refl) as [T0 [_ H1]]. simpl in H1. contradiction.
    + specialize (A2 eq_refl). simpl in A2. contradiction.
Qed.

Lemma canon_box : forall E R v T,
  value v -> typing E R v (typ_box T) ->
  exists l T0, v = exp_ref l /\ Signatures.binds l (bind_sig T0) R /\
    sub E T0 T /\ sub E T T0.
Proof.
  intros E R v T Hv Ht. destruct p4c_fresh_atom as [a _].
  inversion Hv; subst.
  - destruct (typing_inv_abs _ _ _ _ _ Ht) as [T1 [L [_ Hs]]].
    apply up_arrow in Hs. simpl in Hs. contradiction.
  - destruct (typing_inv_tabs _ _ _ _ _ Ht) as [T1 [L [_ Hs]]].
    apply up_all in Hs. simpl in Hs. contradiction.
  - destruct (p4c_ref_up _ _ _ _ Ht) as [T0 [Hb H]]. simpl in H.
    destruct H as [_ [H1 H2]]. exists l, T0. auto.
  - destruct (p4c_sref_up _ _ _ _ Ht) as [T0 [_ H]]. simpl in H.
    destruct H as [H _]. discriminate H. reflexivity.
  - destruct (p4c_rec_up _ _ _ _ H Ht a) as [A1 A2].
    destruct (record_lookup_ref a r) eqn:Hl.
    + destruct (A1 l eq_refl) as [T0 [_ H1]]. simpl in H1. contradiction.
    + specialize (A2 eq_refl). simpl in A2. contradiction.
  - destruct (p4c_srec_up _ _ _ _ H Ht a) as [A1 A2].
    destruct (record_lookup_ref a r) eqn:Hl.
    + destruct (A1 l eq_refl) as [T0 [_ H1]]. simpl in H1. contradiction.
    + specialize (A2 eq_refl). simpl in A2. contradiction.
Qed.

Lemma canon_ro_box : forall E R v T,
  value v -> typing E R v (typ_mut mut_readonly (typ_box T)) ->
  exists l T0, (v = exp_ref l \/ v = exp_seal (exp_ref l)) /\
    Signatures.binds l (bind_sig T0) R /\ sub E T0 T /\ sub E T T0.
Proof.
  intros E R v T Hv Ht. destruct p4c_fresh_atom as [a _].
  inversion Hv; subst.
  - destruct (typing_inv_abs _ _ _ _ _ Ht) as [T1 [L [_ Hs]]].
    apply up_arrow in Hs. simpl in Hs. contradiction.
  - destruct (typing_inv_tabs _ _ _ _ _ Ht) as [T1 [L [_ Hs]]].
    apply up_all in Hs. simpl in Hs. contradiction.
  - destruct (p4c_ref_up _ _ _ _ Ht) as [T0 [Hb H]]. simpl in H.
    destruct H as [_ [H1 H2]]. exists l, T0. auto.
  - destruct (p4c_sref_up _ _ _ _ Ht) as [T0 [Hb H]]. simpl in H.
    destruct H as [_ [H1 H2]]. exists l, T0. auto.
  - destruct (p4c_rec_up _ _ _ _ H Ht a) as [A1 A2].
    destruct (record_lookup_ref a r) eqn:Hl.
    + destruct (A1 l eq_refl) as [T0 [_ H1]]. simpl in H1. contradiction.
    + specialize (A2 eq_refl). simpl in A2. contradiction.
  - destruct (p4c_srec_up _ _ _ _ H Ht a) as [A1 A2].
    destruct (record_lookup_ref a r) eqn:Hl.
    + destruct (A1 l eq_refl) as [T0 [_ H1]]. simpl in H1. contradiction.
    + specialize (A2 eq_refl). simpl in A2. contradiction.
Qed.

Lemma canon_record : forall E R v a T,
  value v -> typing E R v (typ_record a T) ->
  exists r l T0, v = exp_record r /\ value_record_comp r /\
    record_lookup_ref a r = Some l /\
    Signatures.binds l (bind_sig T0) R /\ sub E T0 T /\ sub E T T0.
Proof.
  intros E R v a T Hv Ht.
  inversion Hv; subst.
  - destruct (typing_inv_abs _ _ _ _ _ Ht) as [T1 [L [_ Hs]]].
    apply up_arrow in Hs. simpl in Hs. contradiction.
  - destruct (typing_inv_tabs _ _ _ _ _ Ht) as [T1 [L [_ Hs]]].
    apply up_all in Hs. simpl in Hs. contradiction.
  - destruct (p4c_ref_up _ _ _ _ Ht) as [T0 [_ H]]. simpl in H. contradiction.
  - destruct (p4c_sref_up _ _ _ _ Ht) as [T0 [_ H]]. simpl in H. contradiction.
  - destruct (p4c_rec_up _ _ _ _ H Ht a) as [A1 A2].
    destruct (record_lookup_ref a r) eqn:Hl.
    + destruct (A1 l eq_refl) as [T0 [Hb H1]]. simpl in H1.
      destruct (a == a); [|congruence].
      destruct H1 as [H2 H3]. exists r, l, T0. auto 10.
    + specialize (A2 eq_refl). simpl in A2. destruct (a == a); [|congruence]. contradiction.
  - destruct (p4c_srec_up _ _ _ _ H Ht a) as [A1 A2].
    destruct (record_lookup_ref a r) eqn:Hl.
    + destruct (A1 l eq_refl) as [T0 [_ H1]]. simpl in H1. contradiction.
    + specialize (A2 eq_refl). simpl in A2. contradiction.
Qed.

Lemma canon_ro_record : forall E R v a T,
  value v -> typing E R v (typ_mut mut_readonly (typ_record a T)) ->
  exists r l T0, (v = exp_record r \/ v = exp_seal (exp_record r)) /\
    value_record_comp r /\ record_lookup_ref a r = Some l /\
    Signatures.binds l (bind_sig T0) R /\ sub E T0 T.
Proof.
  intros E R v a T Hv Ht.
  inversion Hv; subst.
  - destruct (typing_inv_abs _ _ _ _ _ Ht) as [T1 [L [_ Hs]]].
    apply up_arrow in Hs. simpl in Hs. contradiction.
  - destruct (typing_inv_tabs _ _ _ _ _ Ht) as [T1 [L [_ Hs]]].
    apply up_all in Hs. simpl in Hs. contradiction.
  - destruct (p4c_ref_up _ _ _ _ Ht) as [T0 [_ H]]. simpl in H. contradiction.
  - destruct (p4c_sref_up _ _ _ _ Ht) as [T0 [_ H]]. simpl in H. contradiction.
  - destruct (p4c_rec_up _ _ _ _ H Ht a) as [A1 A2].
    destruct (record_lookup_ref a r) eqn:Hl.
    + destruct (A1 l eq_refl) as [T0 [Hb H1]]. simpl in H1.
      destruct (a == a); [|congruence].
      exists r, l, T0. auto 10.
    + specialize (A2 eq_refl). simpl in A2. destruct (a == a); [|congruence]. contradiction.
  - destruct (p4c_srec_up _ _ _ _ H Ht a) as [A1 A2].
    destruct (record_lookup_ref a r) eqn:Hl.
    + destruct (A1 l eq_refl) as [T0 [Hb H1]]. simpl in H1.
      destruct (a == a); [|congruence].
      exists r, l, T0. auto 10.
    + specialize (A2 eq_refl). simpl in A2. destruct (a == a); [|congruence]. contradiction.
Qed.


(* ======== Part 5a: store typing lemmas and progress ======== *)

Lemma typing_store_wf : forall E R s,
  typing_store E R s -> well_formed_store s.
Proof.
  intros E R s H l v Hm.
  destruct (H l) as [_ H2].
  destruct (H2 v Hm) as [T [Hv _]].
  exact Hv.
Qed.

Lemma typing_store_fresh : forall E R s l,
  typing_store E R s -> l = fresh_label_for_store s ->
  LabelSetImpl.notin l (Signatures.dom R).
Proof.
  intros E R s l H Hl.
  unfold LabelSetImpl.notin. intro Hin.
  destruct (Signatures.binds_In_inv _ _ _ Hin) as [[T] Hb].
  destruct (H l) as [H1 _].
  destruct (H1 T Hb) as [v [Hm _]].
  apply LabelMapFacts.elements_mapsto_iff in Hm.
  apply InA_alt in Hm.
  destruct Hm as [y [Hy Hin2]].
  destruct Hy as [Hy1 _]. simpl in Hy1.
  apply (Label.fresh_not_in (List.map fst (LabelMapImpl.elements s))).
  unfold fresh_label_for_store in Hl.
  rewrite <- Hl.
  apply in_map_iff. exists y. split; [ simpl; auto | exact Hin2 ].
Qed.

(* allocation of a fresh cell *)
Lemma typing_store_alloc : forall E R s l v T,
  typing_store E R s -> l = fresh_label_for_store s ->
  wf_sig E (l ~ bind_sig T ++ R) ->
  typing E R v T -> value v ->
  typing_store E (l ~ bind_sig T ++ R) (LabelMapImpl.add l v s).
Proof.
  intros E R s l v T Hst Hl Hwf Hty Hval.
  assert (Hnotin : ~ LabelSetImpl.In l (Signatures.dom R))
    by (eapply typing_store_fresh; eauto).
  intros l'. split.
  - intros T' Hb.
    apply Signatures.binds_cons_iff in Hb.
    destruct Hb as [[Heq1 Heq] | Hb]; [ subst l' | ].
    + injection Heq as ->.
      exists v. split; [ | split; [ | exact Hval ] ].
      * apply LabelMapFacts.add_mapsto_iff. left. auto.
      * apply (typing_sig_weakening E R (l ~ bind_sig T)); auto.
    + assert (Hne : l <> l').
      { intro Heq. subst l'. apply Hnotin. eapply Signatures.binds_In; eauto. }
      destruct (Hst l') as [H1 _].
      destruct (H1 T' Hb) as [v' [Hm [Ht Hv]]].
      exists v'. split; [ | split; [ | exact Hv ] ].
      * apply LabelMapFacts.add_mapsto_iff. right. auto.
      * apply (typing_sig_weakening E R (l ~ bind_sig T)); auto.
  - intros v' Hm.
    apply LabelMapFacts.add_mapsto_iff in Hm.
    destruct Hm as [[Heq1 Heq2] | [Hne Hm]]; [ subst l' v' | ].
    + exists T. split; [ exact Hval | split ].
      * apply (typing_sig_weakening E R (l ~ bind_sig T)); auto.
      * apply Signatures.binds_cons_2; auto.
    + destruct (Hst l') as [_ H2].
      destruct (H2 v' Hm) as [T' [Hv [Ht Hb]]].
      exists T'. split; [ exact Hv | split ].
      * apply (typing_sig_weakening E R (l ~ bind_sig T)); auto.
      * apply Signatures.binds_cons_3; auto.
Qed.

(* update of an existing cell *)
Lemma typing_store_update : forall E R s l v T,
  typing_store E R s -> Signatures.binds l (bind_sig T) R ->
  typing E R v T -> value v ->
  typing_store E R (LabelMapImpl.add l v s).
Proof.
  intros E R s l v T Hst Hb Hty Hval.
  assert (Huniq : Signatures.uniq R).
  { destruct (typing_regular _ _ _ _ Hty) as [_ [Hwf _]].
    eapply wf_sig_uniq; eauto. }
  intros l'. split.
  - intros T' Hb'.
    destruct (Label.eq_dec l l') as [Heq | Hne].
    + subst l'.
      assert (T' = T) as ->.
      { assert (bind_sig T' = bind_sig T) by (eapply Signatures.binds_unique; eauto).
        congruence. }
      exists v. split; [ | split; [ exact Hty | exact Hval ] ].
      apply LabelMapFacts.add_mapsto_iff. left. auto.
    + destruct (Hst l') as [H1 _].
      destruct (H1 T' Hb') as [v' [Hm [Ht Hv]]].
      exists v'. split; [ | split; [ exact Ht | exact Hv ] ].
      apply LabelMapFacts.add_mapsto_iff. right. auto.
  - intros v' Hm.
    apply LabelMapFacts.add_mapsto_iff in Hm.
    destruct Hm as [[Heq1 Heq2] | [Hne Hm]].
    + subst l' v'. exists T. auto.
    + destruct (Hst l') as [_ H2].
      apply H2. exact Hm.
Qed.

Lemma progress_mut :
  (forall E R e T, typing E R e T -> E = empty -> forall s,
     typing_store E R s ->
     value e \/ exists e' s', red e s e' s') /\
  (forall E R r T, typing_record_comp E R r T -> E = empty -> forall s,
     typing_store E R s ->
     value_record_comp r \/ exists r' s', red_record_comp r s r' s').
Proof.
  apply (typing_mutind
    (fun E R e T _ => E = empty -> forall s, typing_store E R s ->
       value e \/ exists e' s', red e s e' s')
    (fun E R r T _ => E = empty -> forall s, typing_store E R s ->
       value_record_comp r \/ exists r' s', red_record_comp r s r' s')).
  - (* var *)
    intros E R x T wfE wfS b Heq s Hs. subst E. inversion b.
  - (* abs *)
    intros L E R V e1 T1 wfS Ht IH Heq s Hs. left. apply value_abs.
    destruct (typing_regular _ _ _ _ (typing_abs L E R V e1 T1 wfS Ht)) as (_ & _ & _ & He).
    exact He.
  - (* app *)
    intros T1 E R e1 e2 T2 wfS Ht1 IH1 Ht2 IH2 Heq s Hs. right.
    destruct (IH1 Heq s Hs) as [V1 | [e1' [s' Hr]]].
    + destruct (IH2 Heq s Hs) as [V2 | [e2' [s' Hr]]].
      * destruct (canon_arrow _ _ _ _ _ V1 Ht1) as [V [e ->]].
        exists (open_ee e e2), s.
        apply red_abs; [ eapply typing_store_wf; eauto | apply value_expr; auto | auto ].
      * exists (exp_app e1 e2'), s'. apply red_app_2; auto.
    + exists (exp_app e1' e2), s'. apply red_app_1; [ | auto ].
      destruct (typing_regular _ _ _ _ Ht2) as (_ & _ & _ & He). exact He.
  - (* tabs *)
    intros L E R V e1 T1 wfS Ht IH Heq s Hs. left. apply value_tabs.
    destruct (typing_regular _ _ _ _ (typing_tabs L E R V e1 T1 wfS Ht)) as (_ & _ & _ & He).
    exact He.
  - (* tapp *)
    intros T1 E R e1 T T2 wfS Ht IH Hsub Heq s Hs. right.
    assert (HT : type T).
    { destruct (typing_regular _ _ _ _ (typing_tapp T1 E R e1 T T2 wfS Ht Hsub)) as (_ & _ & _ & He).
      inversion He; auto. }
    destruct (IH Heq s Hs) as [V1 | [e1' [s' Hr]]].
    + destruct (canon_all _ _ _ _ _ V1 Ht) as [V [e ->]].
      exists (open_te e T), s.
      apply red_tabs; [ eapply typing_store_wf; eauto | apply value_expr; auto | auto ].
    + exists (exp_tapp e1' T), s'. apply red_tapp; auto.
  - (* sub *)
    intros S E R e T wfS Ht IH Hsub Heq s Hs. exact (IH Heq s Hs).
  - (* let *)
    intros L T1 T2 e1 e2 E R wfS Ht1 IH1 Ht2 IH2 Heq s Hs. right.
    assert (Hb : body_e e2).
    { destruct (typing_regular _ _ _ _ (typing_let L T1 T2 e1 e2 E R wfS Ht1 Ht2)) as (_ & _ & _ & He).
      inversion He. exists L0; auto. }
    destruct (IH1 Heq s Hs) as [V1 | [e1' [s' Hr]]].
    + exists (open_ee e2 e1), s.
      apply red_let; [ eapply typing_store_wf; eauto | auto | auto ].
    + exists (exp_let e1' e2), s'. apply red_let_1; auto.
  - (* box *)
    intros E R e T wfS Ht IH Heq s Hs. right.
    destruct (IH Heq s Hs) as [V1 | [e' [s' Hr]]].
    + exists (exp_ref (fresh_label_for_store s)),
             (LabelMapImpl.add (fresh_label_for_store s) e s).
      apply red_box_ref; [ eapply typing_store_wf; eauto | auto | auto ].
    + exists (exp_box e'), s'. apply red_box_1; auto.
  - (* unbox *)
    intros E R e T wfS Ht IH Heq s Hs. right.
    destruct (IH Heq s Hs) as [V1 | [e' [s' Hr]]].
    + destruct (canon_box _ _ _ _ V1 Ht) as [l [T0 [-> [Hb _]]]].
      destruct (Hs l) as [H1 _].
      destruct (H1 T0 Hb) as [v [Hm [_ Hv]]].
      exists v, s. apply red_unbox_ref; [ eapply typing_store_wf; eauto | auto | auto ].
    + exists (exp_unbox e'), s'. apply red_unbox_1; auto.
  - (* set_box *)
    intros E R e1 e2 T wfS Ht1 IH1 Ht2 IH2 Heq s Hs. right.
    destruct (IH1 Heq s Hs) as [V1 | [e1' [s' Hr]]].
    + destruct (IH2 Heq s Hs) as [V2 | [e2' [s' Hr]]].
      * destruct (canon_box _ _ _ _ V1 Ht1) as [l [T0 [-> [Hb _]]]].
        destruct (Hs l) as [H1 _].
        destruct (H1 T0 Hb) as [v [Hm [_ Hv]]].
        exists v, (LabelMapImpl.add l e2 s).
        apply red_set_box_ref; [ eapply typing_store_wf; eauto | auto | auto | auto ].
      * exists (exp_set_box e1 e2'), s'. apply red_set_box_2; auto.
    + exists (exp_set_box e1' e2), s'. apply red_set_box_1; [ | auto ].
      destruct (typing_regular _ _ _ _ Ht2) as (_ & _ & _ & He). exact He.
  - (* ref *)
    intros E R l T wfE wfS Hb Heq s Hs. left. apply value_ref.
  - (* seal *)
    intros E R e T Ht IH Heq s Hs.
    destruct (IH Heq s Hs) as [V1 | [e' [s' Hr]]].
    + inversion V1; subst.
      * right. exists (exp_abs T0 e1), s.
        apply red_seal_abs; [ eapply typing_store_wf; eauto | auto ].
      * right. exists (exp_tabs T0 e1), s.
        apply red_seal_tabs; [ eapply typing_store_wf; eauto | auto ].
      * left. apply value_sealed_ref.
      * right. exists (exp_seal (exp_ref l)), s.
        apply red_seal_sealed_ref. eapply typing_store_wf; eauto.
      * left. apply value_sealed_record. auto.
      * right. exists (exp_seal (exp_record r)), s.
        apply red_seal_sealed_record; [ eapply typing_store_wf; eauto | auto ].
    + right. exists (exp_seal e'), s'. apply red_seal_1; auto.
  - (* unbox_readonly *)
    intros E R e T Ht IH Heq s Hs. right.
    destruct (IH Heq s Hs) as [V1 | [e' [s' Hr]]].
    + destruct (canon_ro_box _ _ _ _ V1 Ht) as [l [T0 [[-> | ->] [Hb _]]]];
      destruct (Hs l) as [H1 _];
      destruct (H1 T0 Hb) as [v [Hm [_ Hv]]].
      * exists v, s. apply red_unbox_ref; [ eapply typing_store_wf; eauto | auto | auto ].
      * exists (exp_seal v), s.
        apply red_unbox_sealed_ref; [ eapply typing_store_wf; eauto | auto | auto ].
    + exists (exp_unbox e'), s'. apply red_unbox_1; auto.
  - (* record *)
    intros E R r T Ht IH Heq s Hs.
    destruct (IH Heq s Hs) as [V1 | [r' [s' Hr]]].
    + left. apply value_record. auto.
    + right. exists (exp_record r'), s'. apply red_record; auto.
  - (* record_read *)
    intros E R e a T Ht IH Heq s Hs. right.
    destruct (IH Heq s Hs) as [V1 | [e' [s' Hr]]].
    + destruct (canon_record _ _ _ _ _ V1 Ht) as [r [l [T0 [-> [Vr [Hl [Hb _]]]]]]].
      destruct (Hs l) as [H1 _].
      destruct (H1 T0 Hb) as [v [Hm [_ Hv]]].
      exists v, s.
      eapply red_record_read_ref; [ eapply typing_store_wf; eauto | eauto | eauto | auto | auto ].
    + exists (exp_record_read e' a), s'. apply red_record_read_1; auto.
  - (* record_read_readonly *)
    intros E R e a T Ht IH Heq s Hs. right.
    destruct (IH Heq s Hs) as [V1 | [e' [s' Hr]]].
    + destruct (canon_ro_record _ _ _ _ _ V1 Ht) as [r [l [T0 [[-> | ->] [Vr [Hl [Hb _]]]]]]];
      destruct (Hs l) as [H1 _];
      destruct (H1 T0 Hb) as [v [Hm [_ Hv]]].
      * exists v, s.
        eapply red_record_read_ref; [ eapply typing_store_wf; eauto | eauto | eauto | auto | auto ].
      * exists (exp_seal v), s.
        eapply red_sealed_record_read_ref; [ eapply typing_store_wf; eauto | eauto | eauto | auto | auto ].
    + exists (exp_record_read e' a), s'. apply red_record_read_1; auto.
  - (* record_write *)
    intros E R e1 a e2 T Ht1 IH1 Ht2 IH2 Heq s Hs. right.
    destruct (IH1 Heq s Hs) as [V1 | [e1' [s' Hr]]].
    + destruct (IH2 Heq s Hs) as [V2 | [e2' [s' Hr]]].
      * destruct (canon_record _ _ _ _ _ V1 Ht1) as [r [l [T0 [-> [Vr [Hl [Hb _]]]]]]].
        destruct (Hs l) as [H1 _].
        destruct (H1 T0 Hb) as [v [Hm [_ Hv]]].
        exists v, (LabelMapImpl.add l e2 s).
        eapply red_record_write_ref;
          [ eapply typing_store_wf; eauto | eauto | eauto | auto | auto | auto ].
      * exists (exp_record_write e1 a e2'), s'. apply red_record_write_2; auto.
    + exists (exp_record_write e1' a e2), s'. apply red_record_write_1; [ | auto ].
      destruct (typing_regular _ _ _ _ Ht2) as (_ & _ & _ & He). exact He.
  - (* record_empty *)
    intros E R wfE wfS Heq s Hs. left. apply value_rec_empty.
  - (* record_exp *)
    intros E R a e r T Tr Hnot Hc IHc Ht IH Heq s Hs. right.
    destruct (typing_record_regular _ _ _ _ Hc) as (_ & _ & _ & Hrc).
    destruct (IH Heq s Hs) as [V1 | [e' [s' Hr]]].
    + exists (rec_ref a (fresh_label_for_store s) r),
             (LabelMapImpl.add (fresh_label_for_store s) e s).
      apply red_record_exp_2; [ eapply typing_store_wf; eauto | auto | auto | auto ].
    + exists (rec_exp a e' r), s'. apply red_record_exp_1; auto.
  - (* record_ref *)
    intros E R a l r T Tr Hnot Hc IHc Hb Heq s Hs.
    destruct (IHc Heq s Hs) as [V1 | [r' [s' Hr]]].
    + left. apply value_rec_ref. auto.
    + right. exists (rec_ref a l r'), s'. apply red_record_ref; auto.
Qed.


(* ======== Part 5b: preservation ======== *)

Lemma p5b_ro : forall E R e T1 T,
  typing E R e T1 -> sub E (typ_mut mut_readonly T1) T -> typing E R e T.
Proof.
  intros E R e T1 T H1 H2.
  destruct (typing_regular _ _ _ _ H1) as [Hwe [Hws [Hwt _]]].
  eapply typing_sub; [exact Hws | exact H1 |].
  eapply sub_trans; [apply sub_ro_intro; eassumption | exact H2].
Qed.

Lemma p5b_noalloc : forall E R e T s,
  wf_sig E R -> typing E R e T -> typing_store E R s ->
  exists R', wf_sig E (R' ++ R) /\ typing E (R' ++ R) e T /\
             typing_store E (R' ++ R) s.
Proof. intros. exists nil. simpl. auto. Qed.

Lemma p5b_alloc : forall E R s l v T,
  typing_store E R s -> l = fresh_label_for_store s ->
  wf_sig E R -> wf_typ E T -> typing E R v T -> value v ->
  wf_sig E (l ~ bind_sig T ++ R) /\
  typing_store E (l ~ bind_sig T ++ R) (LabelMapImpl.add l v s).
Proof.
  intros E R s l v T Hs Hl Hw Hwt Hv Hval.
  assert (Hw' : wf_sig E (l ~ bind_sig T ++ R)).
  { apply wf_sig_typ; [assumption | assumption | eapply typing_store_fresh; eauto]. }
  split; [exact Hw' |].
  eapply typing_store_alloc; eauto.
Qed.

Lemma p5b_binds_new : forall R l T,
  Signatures.binds l (bind_sig T) (l ~ bind_sig T ++ R).
Proof.
  intros. apply Signatures.binds_app_2. apply Signatures.binds_one_3; reflexivity.
Qed.

Lemma p5b_store_lookup : forall E R s l v T0,
  typing_store E R s -> Signatures.binds l (bind_sig T0) R ->
  LabelMapImpl.MapsTo l v s -> typing E R v T0.
Proof.
  intros E R s l v T0 Hs Hb HM.
  destruct ((proj1 (Hs l)) T0 Hb) as [v' [HM' [Ht Hv]]].
  pose proof (LabelMapImpl.find_1 HM) as F1.
  pose proof (LabelMapImpl.find_1 HM') as F2.
  rewrite F1 in F2. inversion F2. subst. exact Ht.
Qed.

Lemma p5b_body_weak : forall E R R' x U e T,
  wf_sig E (R' ++ R) -> wf_typ E U -> x `notin` dom E ->
  typing (x ~ bind_typ U ++ E) R e T ->
  typing (x ~ bind_typ U ++ E) (R' ++ R) e T.
Proof.
  intros E R R' x U e T Hw Hwt Hx Ht.
  apply typing_sig_weakening; [exact Ht |].
  pose proof (wf_sig_wf_env _ _ Hw) as Hwe.
  apply (wf_sig_weakening E (x ~ bind_typ U) nil (R' ++ R) Hw).
  simpl. apply wf_env_typ; eassumption.
Qed.

Lemma p5b_sub_open : forall E V B A C P,
  sub E (typ_all V B) (typ_all A C) -> sub E P A ->
  sub E (open_tt B P) (open_tt C P).
Proof.
  intros E V B A C P H H0.
  destruct (sub_all_inv _ _ _ _ _ H) as [_ [L HL]].
  destruct (sub_regular _ _ _ H0) as [Hwe [Hwp _]].
  pose proof (wf_typ_type _ _ Hwp) as Htp.
  pick fresh X for (L `union` fv_tt B `union` fv_tt C).
  assert (HX : X `notin` L) by fsetdec.
  assert (HXB : X `notin` fv_tt B) by fsetdec.
  assert (HXC : X `notin` fv_tt C) by fsetdec.
  pose proof (sub_through_subst_tt A E nil X _ _ P (HL X HX) H0) as H1.
  simpl in H1.
  rewrite <- (subst_tt_intro X B P HXB Htp) in H1.
  rewrite <- (subst_tt_intro X C P HXC Htp) in H1.
  exact H1.
Qed.

Lemma p5b_dom : forall r s r' s', red_record_comp r s r' s' -> record_dom r' = record_dom r.
Proof.
  intros r s r' s' H.
  refine (proj2 (red_mutind (fun _ _ _ _ _ => True)
                           (fun r s r' s' _ => record_dom r' = record_dom r)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) r s r' s' H).
  all: try (intros; exact I).
  - intros. reflexivity.
  - intros. reflexivity.
  - intros a l r1 s1 r1' s1' Hr IH. simpl. rewrite IH. reflexivity.
Qed.

Lemma preservation_mut :
  (forall e s e' s', red e s e' s' -> forall E R T,
    typing E R e T ->
    typing_store E R s ->
    exists R', wf_sig E (R' ++ R) /\
      typing E (R' ++ R) e' T /\
      typing_store E (R' ++ R) s') /\
  (forall r s r' s', red_record_comp r s r' s' -> forall E R T,
    typing_record_comp E R r T ->
    typing_store E R s ->
    exists R', wf_sig E (R' ++ R) /\
      typing_record_comp E (R' ++ R) r' T /\
      typing_store E (R' ++ R) s').
Proof.
  apply red_mutind.
  (* red_app_1 *)
  - intros e1 e1' s1 s1' e2 Hex Hred IH E R T Ht Hs.
    destruct (typing_inv_app _ _ _ _ _ Ht) as [T1 [T2 [H1 [H2 H3]]]].
    destruct (IH _ _ _ H1 Hs) as [R' [Hw [Ht1 Hs']]].
    exists R'. split; [exact Hw | split; [| exact Hs']].
    eapply typing_sub; [exact Hw | | exact H3].
    eapply typing_app; [exact Hw | exact Ht1 | apply typing_sig_weakening; eassumption].
  (* red_app_2 *)
  - intros e1 e2 s2 e2' s2' Hv Hred IH E R T Ht Hs.
    destruct (typing_inv_app _ _ _ _ _ Ht) as [T1 [T2 [H1 [H2 H3]]]].
    destruct (IH _ _ _ H2 Hs) as [R' [Hw [Ht2 Hs']]].
    exists R'. split; [exact Hw | split; [| exact Hs']].
    eapply typing_sub; [exact Hw | | exact H3].
    eapply typing_app; [exact Hw | apply typing_sig_weakening; [exact H1 | exact Hw] | exact Ht2].
  (* red_tapp *)
  - intros e1 e1' s1 s1' V Hty Hred IH E R T Ht Hs.
    destruct (typing_inv_tapp _ _ _ _ _ Ht) as [T1 [T2 [H1 [H2 H3]]]].
    destruct (IH _ _ _ H1 Hs) as [R' [Hw [Ht1 Hs']]].
    exists R'. split; [exact Hw | split; [| exact Hs']].
    eapply typing_sub; [exact Hw | | exact H3].
    eapply typing_tapp; [exact Hw | exact Ht1 | exact H2].
  (* red_abs *)
  - intros T e1 s1 v2 Hwf Hex Hv E R T0 Ht Hs.
    destruct (typing_regular _ _ _ _ Ht) as [Hwe [Hws _]].
    destruct (typing_inv_app _ _ _ _ _ Ht) as [T1 [T2 [H1 [H2 H3]]]].
    destruct (typing_inv_abs _ _ _ _ _ H1) as [T1' [L [Hb Hsub]]].
    destruct (sub_arrow_inv _ _ _ _ _ Hsub) as [HA HB].
    assert (Hv2 : typing E R v2 T) by (eapply typing_sub; [exact Hws | exact H2 | exact HA]).
    pose proof (typing_open_ee _ _ _ _ _ _ _ Hb Hv2) as Hop.
    apply p5b_noalloc; [exact Hws | | exact Hs].
    eapply typing_sub; [exact Hws | exact Hop |].
    eapply sub_trans; [exact HB | exact H3].
  (* red_tabs *)
  - intros T1 e1 s1 T2 Hwf Hex Hty E R T Ht Hs.
    destruct (typing_regular _ _ _ _ Ht) as [Hwe [Hws _]].
    destruct (typing_inv_tapp _ _ _ _ _ Ht) as [A [B [H1 [H2 H3]]]].
    destruct (typing_inv_tabs _ _ _ _ _ H1) as [T1' [L [Hb Hsub]]].
    destruct (sub_all_inv _ _ _ _ _ Hsub) as [HA _].
    pose proof (sub_trans _ _ _ _ H2 HA) as H2'.
    pose proof (typing_open_te _ _ _ _ _ _ _ Hb Hws H2') as Hop.
    pose proof (p5b_sub_open _ _ _ _ _ _ Hsub H2) as Hso.
    apply p5b_noalloc; [exact Hws | | exact Hs].
    eapply typing_sub; [exact Hws | exact Hop |].
    eapply sub_trans; [exact Hso | exact H3].
  (* red_let_1 *)
  - intros e1 e1' s1 s1' e2 Hred IH Hbody E R T Ht Hs.
    destruct (typing_regular _ _ _ _ Ht) as [Hwe [Hws _]].
    destruct (typing_inv_let _ _ _ _ _ Ht) as [T1 [T2 [L [H1 [H2 H3]]]]].
    destruct (IH _ _ _ H1 Hs) as [R' [Hw [Ht1 Hs']]].
    destruct (typing_regular _ _ _ _ H1) as [_ [_ [Hwt1 _]]].
    exists R'. split; [exact Hw | split; [| exact Hs']].
    eapply typing_sub; [exact Hw | | exact H3].
    eapply typing_let with (L := L `union` dom E); [exact Hw | exact Ht1 |].
    intros x Hx.
    apply p5b_body_weak; [exact Hw | exact Hwt1 | fsetdec |].
    apply H2. fsetdec.
  (* red_let *)
  - intros v1 e2 s2 Hwf Hv Hbody E R T Ht Hs.
    destruct (typing_regular _ _ _ _ Ht) as [Hwe [Hws _]].
    destruct (typing_inv_let _ _ _ _ _ Ht) as [T1 [T2 [L [H1 [H2 H3]]]]].
    pose proof (typing_open_ee _ _ _ _ _ _ _ H2 H1) as Hop.
    apply p5b_noalloc; [exact Hws | | exact Hs].
    eapply typing_sub; [exact Hws | exact Hop | exact H3].
  (* red_box_1 *)
  - intros e1 e1' s1 s1' Hred IH E R T Ht Hs.
    destruct (typing_inv_box _ _ _ _ Ht) as [T1 [H1 H2]].
    destruct (IH _ _ _ H1 Hs) as [R' [Hw [Ht1 Hs']]].
    exists R'. split; [exact Hw | split; [| exact Hs']].
    eapply typing_sub; [exact Hw | | exact H2].
    apply typing_box; eassumption.
  (* red_box_ref *)
  - intros v1 l s1 Hwf Hv Hl E R T Ht Hs.
    destruct (typing_regular _ _ _ _ Ht) as [Hwe [Hws _]].
    destruct (typing_inv_box _ _ _ _ Ht) as [T1 [H1 H2]].
    destruct (typing_regular _ _ _ _ H1) as [_ [_ [Hwt1 _]]].
    destruct (p5b_alloc _ _ _ _ _ _ Hs Hl Hws Hwt1 H1 Hv) as [Hw Hs'].
    exists (l ~ bind_sig T1). split; [exact Hw | split; [| exact Hs']].
    eapply typing_sub; [exact Hw | | exact H2].
    apply typing_ref; [exact Hwe | exact Hw | apply p5b_binds_new].
  (* red_unbox_1 *)
  - intros e1 e1' s1 s1' Hred IH E R T Ht Hs.
    destruct (typing_inv_unbox _ _ _ _ Ht) as [[T1 [H1 H2]] | [T1 [H1 H2]]];
    destruct (IH _ _ _ H1 Hs) as [R' [Hw [Ht1 Hs']]];
    exists R'; (split; [exact Hw | split; [| exact Hs']]);
    [eapply typing_sub; [exact Hw | apply typing_unbox; eassumption | exact H2]
    | eapply typing_sub; [exact Hw | apply typing_unbox_readonly; eassumption | exact H2]].
  (* red_unbox_ref *)
  - intros l v1 s1 Hwf Hv Hmt E R T Ht Hs.
    destruct (typing_regular _ _ _ _ Ht) as [Hwe [Hws _]].
    destruct (typing_inv_unbox _ _ _ _ Ht) as [[T1 [H1 H2]] | [T1 [H1 H2]]].
    + destruct (canon_box _ _ _ _ (value_ref l) H1) as [l' [T0 [Heq [Hb [S1 S2]]]]].
      injection Heq as Heq. subst l'.
      pose proof (p5b_store_lookup _ _ _ _ _ _ Hs Hb Hmt) as Hv1.
      apply p5b_noalloc; [exact Hws | | exact Hs].
      eapply typing_sub; [exact Hws | exact Hv1 |].
      eapply sub_trans; [exact S1 | exact H2].
    + destruct (canon_ro_box _ _ _ _ (value_ref l) H1) as [l' [T0 [[Heq | Heq] [Hb [S1 S2]]]]];
        [| discriminate].
      injection Heq as Heq. subst l'.
      pose proof (p5b_store_lookup _ _ _ _ _ _ Hs Hb Hmt) as Hv1.
      apply p5b_noalloc; [exact Hws | | exact Hs].
      eapply typing_sub; [exact Hws | exact Hv1 |].
      eapply sub_trans; [apply sub_readonly_mutable; exact S1 | exact H2].
  (* red_unbox_sealed_ref *)
  - intros l v1 s1 Hwf Hv Hmt E R T Ht Hs.
    destruct (typing_regular _ _ _ _ Ht) as [Hwe [Hws _]].
    destruct (typing_inv_unbox _ _ _ _ Ht) as [[T1 [H1 H2]] | [T1 [H1 H2]]].
    + destruct (canon_box _ _ _ _ (value_sealed_ref l) H1) as [l' [T0 [Heq _]]].
      discriminate.
    + destruct (canon_ro_box _ _ _ _ (value_sealed_ref l) H1) as [l' [T0 [[Heq | Heq] [Hb [S1 S2]]]]];
        [discriminate |].
      injection Heq as Heq. subst l'.
      pose proof (p5b_store_lookup _ _ _ _ _ _ Hs Hb Hmt) as Hv1.
      apply p5b_noalloc; [exact Hws | | exact Hs].
      eapply typing_sub; [exact Hws | | exact H2].
      eapply typing_sub; [exact Hws | apply typing_seal; exact Hv1 |].
      apply sub_readonly; exact S1.
  (* red_set_box_1 *)
  - intros e1 s1 e1' s1' e2 Hex Hred IH E R T Ht Hs.
    destruct (typing_inv_set_box _ _ _ _ _ Ht) as [T1 [H1 [H2 H3]]].
    destruct (IH _ _ _ H1 Hs) as [R' [Hw [Ht1 Hs']]].
    exists R'. split; [exact Hw | split; [| exact Hs']].
    eapply typing_sub; [exact Hw | | exact H3].
    eapply typing_set_box; [exact Hw | exact Ht1 | apply typing_sig_weakening; eassumption].
  (* red_set_box_2 *)
  - intros v1 e2 s2 e2' s2' Hv Hred IH E R T Ht Hs.
    destruct (typing_inv_set_box _ _ _ _ _ Ht) as [T1 [H1 [H2 H3]]].
    destruct (IH _ _ _ H2 Hs) as [R' [Hw [Ht2 Hs']]].
    exists R'. split; [exact Hw | split; [| exact Hs']].
    eapply typing_sub; [exact Hw | | exact H3].
    eapply typing_set_box; [exact Hw | apply typing_sig_weakening; eassumption | exact Ht2].
  (* red_set_box_ref *)
  - intros l v1 v2 s1 Hwf Hv1 Hv2 Hmt E R T Ht Hs.
    destruct (typing_regular _ _ _ _ Ht) as [Hwe [Hws _]].
    destruct (typing_inv_set_box _ _ _ _ _ Ht) as [T1 [H1 [H2 H3]]].
    destruct (canon_box _ _ _ _ (value_ref l) H1) as [l' [T0 [Heq [Hb [S1 S2]]]]].
    injection Heq as Heq. subst l'.
    pose proof (p5b_store_lookup _ _ _ _ _ _ Hs Hb Hmt) as Hv1t.
    assert (Hv2t : typing E R v2 T0) by (eapply typing_sub; [exact Hws | exact H2 | exact S2]).
    pose proof (typing_store_update _ _ _ _ _ _ Hs Hb Hv2t Hv2) as Hs'.
    apply p5b_noalloc; [exact Hws | | exact Hs'].
    eapply typing_sub; [exact Hws | exact Hv1t |].
    eapply sub_trans; [exact S1 | exact H3].
  (* red_seal_1 *)
  - intros e1 s1 e1' s1' Hred IH E R T Ht Hs.
    destruct (typing_inv_seal _ _ _ _ Ht) as [T1 [H1 H2]].
    destruct (IH _ _ _ H1 Hs) as [R' [Hw [Ht1 Hs']]].
    exists R'. split; [exact Hw | split; [| exact Hs']].
    eapply typing_sub; [exact Hw | | exact H2].
    apply typing_seal; exact Ht1.
  (* red_seal_abs *)
  - intros T e1 s1 Hwf Hex E R T0 Ht Hs.
    destruct (typing_regular _ _ _ _ Ht) as [Hwe [Hws _]].
    destruct (typing_inv_seal _ _ _ _ Ht) as [T1 [H1 H2]].
    apply p5b_noalloc; [exact Hws | | exact Hs].
    eapply p5b_ro; eauto.
  (* red_seal_tabs *)
  - intros T e1 s1 Hwf Hex E R T0 Ht Hs.
    destruct (typing_regular _ _ _ _ Ht) as [Hwe [Hws _]].
    destruct (typing_inv_seal _ _ _ _ Ht) as [T1 [H1 H2]].
    apply p5b_noalloc; [exact Hws | | exact Hs].
    eapply p5b_ro; eauto.
  (* red_seal_sealed_ref *)
  - intros l s1 Hwf E R T Ht Hs.
    destruct (typing_regular _ _ _ _ Ht) as [Hwe [Hws _]].
    destruct (typing_inv_seal _ _ _ _ Ht) as [T1 [H1 H2]].
    apply p5b_noalloc; [exact Hws | | exact Hs].
    eapply p5b_ro; eauto.
  (* red_seal_sealed_record *)
  - intros r s1 Hwf Hvr E R T Ht Hs.
    destruct (typing_regular _ _ _ _ Ht) as [Hwe [Hws _]].
    destruct (typing_inv_seal _ _ _ _ Ht) as [T1 [H1 H2]].
    apply p5b_noalloc; [exact Hws | | exact Hs].
    eapply p5b_ro; eauto.
  (* red_record *)
  - intros r1 s1 r1' s1' Hred IH E R T Ht Hs.
    destruct (typing_inv_record _ _ _ _ Ht) as [T1 [H1 H2]].
    destruct (IH _ _ _ H1 Hs) as [R' [Hw [Ht1 Hs']]].
    exists R'. split; [exact Hw | split; [| exact Hs']].
    eapply typing_sub; [exact Hw | | exact H2].
    apply typing_record; exact Ht1.
  (* red_record_read_1 *)
  - intros a e1 e1' s1 s1' Hred IH E R T Ht Hs.
    destruct (typing_inv_record_read _ _ _ _ _ Ht) as [[T1 [H1 H2]] | [T1 [H1 H2]]];
    destruct (IH _ _ _ H1 Hs) as [R' [Hw [Ht1 Hs']]];
    exists R'; (split; [exact Hw | split; [| exact Hs']]);
    [eapply typing_sub; [exact Hw | apply typing_record_read; eassumption | exact H2]
    | eapply typing_sub; [exact Hw | apply typing_record_read_readonly; eassumption | exact H2]].
  (* red_record_read_ref *)
  - intros r a l v1 s1 Hwf Hvr Hlk Hv1 Hmt E R T Ht Hs.
    destruct (typing_regular _ _ _ _ Ht) as [Hwe [Hws _]].
    destruct (typing_inv_record_read _ _ _ _ _ Ht) as [[T1 [H1 H2]] | [T1 [H1 H2]]].
    + destruct (canon_record _ _ _ _ _ (value_record _ Hvr) H1)
        as [r' [l' [T0 [Heq [Hvr' [Hlk' [Hb [S1 S2]]]]]]]].
      injection Heq as Heq. subst r'.
      rewrite Hlk in Hlk'. injection Hlk' as Hlk'. subst l'.
      pose proof (p5b_store_lookup _ _ _ _ _ _ Hs Hb Hmt) as Hv1t.
      apply p5b_noalloc; [exact Hws | | exact Hs].
      eapply typing_sub; [exact Hws | exact Hv1t |].
      eapply sub_trans; [exact S1 | exact H2].
    + destruct (canon_ro_record _ _ _ _ _ (value_record _ Hvr) H1)
        as [r' [l' [T0 [[Heq | Heq] [Hvr' [Hlk' [Hb S1]]]]]]]; [| discriminate].
      injection Heq as Heq. subst r'.
      rewrite Hlk in Hlk'. injection Hlk' as Hlk'. subst l'.
      pose proof (p5b_store_lookup _ _ _ _ _ _ Hs Hb Hmt) as Hv1t.
      apply p5b_noalloc; [exact Hws | | exact Hs].
      eapply typing_sub; [exact Hws | exact Hv1t |].
      eapply sub_trans; [apply sub_readonly_mutable; exact S1 | exact H2].
  (* red_sealed_record_read_ref *)
  - intros r a l v1 s1 Hwf Hvr Hlk Hv1 Hmt E R T Ht Hs.
    destruct (typing_regular _ _ _ _ Ht) as [Hwe [Hws _]].
    destruct (typing_inv_record_read _ _ _ _ _ Ht) as [[T1 [H1 H2]] | [T1 [H1 H2]]].
    + destruct (canon_record _ _ _ _ _ (value_sealed_record _ Hvr) H1)
        as [r' [l' [T0 [Heq _]]]].
      discriminate.
    + destruct (canon_ro_record _ _ _ _ _ (value_sealed_record _ Hvr) H1)
        as [r' [l' [T0 [[Heq | Heq] [Hvr' [Hlk' [Hb S1]]]]]]]; [discriminate |].
      injection Heq as Heq. subst r'.
      rewrite Hlk in Hlk'. injection Hlk' as Hlk'. subst l'.
      pose proof (p5b_store_lookup _ _ _ _ _ _ Hs Hb Hmt) as Hv1t.
      apply p5b_noalloc; [exact Hws | | exact Hs].
      eapply typing_sub; [exact Hws | | exact H2].
      eapply typing_sub; [exact Hws | apply typing_seal; exact Hv1t |].
      apply sub_readonly; exact S1.
  (* red_record_write_1 *)
  - intros a e1 s1 e1' s1' e2 Hex Hred IH E R T Ht Hs.
    destruct (typing_inv_record_write _ _ _ _ _ _ Ht) as [T1 [H1 [H2 H3]]].
    destruct (IH _ _ _ H1 Hs) as [R' [Hw [Ht1 Hs']]].
    exists R'. split; [exact Hw | split; [| exact Hs']].
    eapply typing_sub; [exact Hw | | exact H3].
    apply typing_record_write; [exact Ht1 | apply typing_sig_weakening; eassumption].
  (* red_record_write_2 *)
  - intros a v1 e2 s2 e2' s2' Hv Hred IH E R T Ht Hs.
    destruct (typing_inv_record_write _ _ _ _ _ _ Ht) as [T1 [H1 [H2 H3]]].
    destruct (IH _ _ _ H2 Hs) as [R' [Hw [Ht2 Hs']]].
    exists R'. split; [exact Hw | split; [| exact Hs']].
    eapply typing_sub; [exact Hw | | exact H3].
    apply typing_record_write; [apply typing_sig_weakening; eassumption | exact Ht2].
  (* red_record_write_ref *)
  - intros a l r v1 v2 s1 Hwf Hvr Hlk Hv1 Hv2 Hmt E R T Ht Hs.
    destruct (typing_regular _ _ _ _ Ht) as [Hwe [Hws _]].
    destruct (typing_inv_record_write _ _ _ _ _ _ Ht) as [T1 [H1 [H2 H3]]].
    destruct (canon_record _ _ _ _ _ (value_record _ Hvr) H1)
      as [r' [l' [T0 [Heq [Hvr' [Hlk' [Hb [S1 S2]]]]]]]].
    injection Heq as Heq. subst r'.
    rewrite Hlk in Hlk'. injection Hlk' as Hlk'. subst l'.
    pose proof (p5b_store_lookup _ _ _ _ _ _ Hs Hb Hmt) as Hv1t.
    assert (Hv2t : typing E R v2 T0) by (eapply typing_sub; [exact Hws | exact H2 | exact S2]).
    pose proof (typing_store_update _ _ _ _ _ _ Hs Hb Hv2t Hv2) as Hs'.
    apply p5b_noalloc; [exact Hws | | exact Hs'].
    eapply typing_sub; [exact Hws | exact Hv1t |].
    eapply sub_trans; [exact S1 | exact H3].
  (* red_record_exp_1 *)
  - intros a e1 s1 e1' s1' r1 Hrc Hred IH E R T Ht Hs.
    inversion Ht; subst.
    match goal with
    | [ Hn : ?a `notin` record_dom ?r1, Hr : typing_record_comp E R ?r1 _, He : typing E R ?e1 _ |- _ ] =>
      destruct (IH _ _ _ He Hs) as [R' [Hw [Ht1 Hs']]];
      exists R'; split; [exact Hw | split; [| exact Hs']];
      apply typing_record_exp; [exact Hn | apply typing_record_sig_weakening; eassumption | exact Ht1]
    end.
  (* red_record_exp_2 *)
  - intros a v r1 s1 l Hwf Hrc Hv Hl E R T Ht Hs.
    revert Hl. inversion Ht; subst. intro Hl.
    match goal with
    | [ Hn : ?a `notin` record_dom ?r1, Hr : typing_record_comp E R ?r1 _, He : typing E R v ?T0 |- _ ] =>
      destruct (typing_regular _ _ _ _ He) as [Hwe [Hws [Hwt _]]];
      destruct (p5b_alloc _ _ _ _ _ _ Hs Hl Hws Hwt He Hv) as [Hw Hs'];
      exists (l ~ bind_sig T0); split; [exact Hw | split; [| exact Hs']];
      apply typing_record_ref;
        [exact Hn | apply typing_record_sig_weakening; eassumption | apply p5b_binds_new]
    end.
  (* red_record_ref *)
  - intros a l r1 s1 r1' s1' Hred IH E R T Ht Hs.
    inversion Ht; subst.
    destruct (IH E R _ ltac:(eassumption) Hs) as [R' [Hw [Ht1 Hs']]].
    exists R'. split; [exact Hw | split; [| exact Hs']].
    apply typing_record_ref; [rewrite (p5b_dom _ _ _ _ Hred); eassumption | exact Ht1 | apply Signatures.binds_app_3; eassumption].
Qed.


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
  - intros. exact (proj1 preservation_mut e s e' s' H1 E R T H H0).
  - intros. exact (proj2 preservation_mut r s r' s' H1 E R T H H0).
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
  - intros. exact (proj1 progress_mut empty R e T H eq_refl s H0).
  - intros. exact (proj2 progress_mut empty R r T H eq_refl s H0).
Qed.

