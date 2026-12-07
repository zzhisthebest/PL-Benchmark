From Fsub Require Import Fm_Definitions.


(** ---- Additional definitions (shared by all packages) ---- *)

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
  | typ_record a T1 => fv_tt T1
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
  | typ_record a T1 => typ_record a (subst_tt Z U T1)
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

(** Signature extension. *)
Definition sig_ext (R R' : sig) : Prop :=
  forall l T, Signatures.binds l (bind_sig T) R -> Signatures.binds l (bind_sig T) R'.

(** n-fold seal. *)
Fixpoint seals (n : nat) (e : exp) : exp :=
  match n with
  | O => e
  | S k => exp_seal (seals k e)
  end.

(** "no mutable leaf": the type has no bare box / record / variable leaf
    (leaves taken through intersections). *)
Fixpoint nm (T : typ) : Prop :=
  match T with
  | typ_top => True
  | typ_arrow _ _ => True
  | typ_all _ _ => True
  | typ_mut _ _ => True
  | typ_int A B => nm A /\ nm B
  | _ => False
  end.

(** [lf C T]: [C] is a leaf of [T], looking through [typ_int] only. *)
Fixpoint lf (C T : typ) : Prop :=
  match T with
  | typ_int A B => lf C A \/ lf C B
  | _ => C = T
  end.

(** ================= Package A1 : locally nameless syntax ================= *)

Section LN_A1.

Scheme ln_exp_ind' := Induction for exp Sort Prop
  with ln_rec_comp_ind' := Induction for rec_comp Sort Prop.
Combined Scheme ln_exp_rec_comp_ind from ln_exp_ind', ln_rec_comp_ind'.

Scheme ln_expr_ind' := Induction for expr Sort Prop
  with ln_record_comp_ind' := Induction for record_comp Sort Prop.
Combined Scheme ln_expr_mut_ind from ln_expr_ind', ln_record_comp_ind'.

Scheme ln_red_ind' := Induction for red Sort Prop
  with ln_red_record_comp_ind' := Induction for red_record_comp Sort Prop.
Combined Scheme ln_red_mut_ind from ln_red_ind', ln_red_record_comp_ind'.

Scheme ln_value_ind' := Induction for value Sort Prop
  with ln_value_record_comp_ind' := Induction for value_record_comp Sort Prop.
Combined Scheme ln_value_mut_ind from ln_value_ind', ln_value_record_comp_ind'.

(** ---- types ---- *)

Lemma ln_open_tt_rec_type_aux : forall T j V i U,
  i <> j -> open_tt_rec j V T = open_tt_rec i U (open_tt_rec j V T) ->
  T = open_tt_rec i U T.
Proof.
  induction T; intros j V i U Neq H; simpl in *; inversion H; f_equal; eauto.
  - destruct (j === n); destruct (i === n); try congruence.
    subst. simpl in H. destruct (n === n); congruence.
Qed.

Lemma ln_open_tt_rec_type : forall T U k,
  type T -> T = open_tt_rec k U T.
Proof.
  intros T U k Typ; revert k; induction Typ; intros k; simpl; f_equal; auto.
  pick fresh X.
  apply (ln_open_tt_rec_type_aux T2 0 X (S k) U); auto.
  exact (H0 X Fr (S k)).
Qed.

Lemma ln_subst_tt_open_tt_rec : forall T1 T2 X P k,
  type P ->
  subst_tt X P (open_tt_rec k T2 T1) =
  open_tt_rec k (subst_tt X P T2) (subst_tt X P T1).
Proof.
  induction T1; intros T2 X P k WP; simpl; f_equal; auto.
  - destruct (k === n); simpl; auto.
  - destruct (a === X); subst; simpl; auto.
    apply ln_open_tt_rec_type; auto.
Qed.

Lemma ln_subst_tt_intro_rec : forall X T2 U k,
  X `notin` fv_tt T2 ->
  open_tt_rec k U T2 = subst_tt X U (open_tt_rec k (typ_fvar X) T2).
Proof.
  induction T2; intros U k Fr; simpl in *; f_equal; auto.
  - destruct (k === n); simpl; auto.
    destruct (X === X); congruence.
  - destruct (a === X); subst; simpl; auto. fsetdec.
Qed.

Lemma subst_tt_fresh : forall Z U T, Z `notin` fv_tt T -> subst_tt Z U T = T.
Proof.
  induction T; simpl; intros; f_equal; auto.
  destruct (a == Z); subst; auto. fsetdec.
Qed.

Lemma ln_neq_S : forall i j : nat, i <> j -> S i <> S j.
Proof. intros; congruence. Qed.
Local Hint Resolve ln_neq_S : core.
Local Hint Constructors type expr record_comp : core.

Lemma subst_tt_open_tt_var : forall X Y T P,
  Y <> X -> type P ->
  open_tt (subst_tt X P T) Y = subst_tt X P (open_tt T Y).
Proof.
  intros. unfold open_tt. rewrite ln_subst_tt_open_tt_rec; auto.
  simpl. destruct (Y == X); [congruence | auto].
Qed.

Lemma subst_tt_intro : forall X T2 U,
  X `notin` fv_tt T2 -> type U ->
  open_tt T2 U = subst_tt X U (open_tt T2 X).
Proof.
  intros. unfold open_tt. apply ln_subst_tt_intro_rec; auto.
Qed.
Lemma subst_tt_type : forall Z P T, type T -> type P -> type (subst_tt Z P T).
Proof.
  intros Z P T H HP. induction H; simpl; auto.
  - match goal with |- context [if ?x == ?y then _ else _] => destruct (x == y) end; auto.
  - apply type_all with (L := L `union` singleton Z); auto.
    intros. rewrite subst_tt_open_tt_var; auto.
Qed.

Lemma type_open_tt : forall L T U,
  (forall X : atom, X `notin` L -> type (open_tt T X)) -> type U ->
  type (open_tt T U).
Proof.
  intros L T U H HU.
  pick fresh X for (L `union` fv_tt T).
  rewrite (subst_tt_intro X); auto.
  apply subst_tt_type; auto.
Qed.

(** ---- expressions: open lemmas ---- *)
Ltac ln_inv_eq :=
  match goal with HH : @eq _ _ _ |- _ => injection HH; clear HH; intros end.

Lemma ln_open_te_rec_type_aux_mut :
  (forall e j Q i P, i <> j ->
     open_te_rec j Q e = open_te_rec i P (open_te_rec j Q e) ->
     e = open_te_rec i P e) /\
  (forall r j Q i P, i <> j ->
     open_te_record_rec j Q r = open_te_record_rec i P (open_te_record_rec j Q r) ->
     r = open_te_record_rec i P r).
Proof.
  apply ln_exp_rec_comp_ind; intros; simpl in *;
    try (ln_inv_eq; f_equal; eauto using ln_open_tt_rec_type_aux; fail);
    auto.
Qed.

Local Hint Extern 1 (_ `notin` _) => fsetdec : core.

Lemma ln_open_te_rec_expr_aux_mut :
  (forall e j u i P,
     open_ee_rec j u e = open_te_rec i P (open_ee_rec j u e) ->
     e = open_te_rec i P e) /\
  (forall r j u i P,
     open_ee_record_rec j u r = open_te_record_rec i P (open_ee_record_rec j u r) ->
     r = open_te_record_rec i P r).
Proof.
  apply ln_exp_rec_comp_ind; intros; simpl in *;
    try (ln_inv_eq; f_equal; eauto using ln_open_tt_rec_type_aux; fail);
    auto.
Qed.

Lemma ln_open_ee_rec_type_aux_mut :
  (forall e j V u i,
     open_te_rec j V e = open_ee_rec i u (open_te_rec j V e) ->
     e = open_ee_rec i u e) /\
  (forall r j V u i,
     open_te_record_rec j V r = open_ee_record_rec i u (open_te_record_rec j V r) ->
     r = open_ee_record_rec i u r).
Proof.
  apply ln_exp_rec_comp_ind; intros; simpl in *;
    try assumption;
    try (ln_inv_eq; f_equal; eauto; fail);
    auto.
Qed.

Lemma ln_open_ee_rec_expr_aux_mut :
  (forall e j v u i, i <> j ->
     open_ee_rec j v e = open_ee_rec i u (open_ee_rec j v e) ->
     e = open_ee_rec i u e) /\
  (forall r j v u i, i <> j ->
     open_ee_record_rec j v r = open_ee_record_rec i u (open_ee_record_rec j v r) ->
     r = open_ee_record_rec i u r).
Proof.
  apply ln_exp_rec_comp_ind; intros; simpl in *.
  1:{ revert H0; simpl;
      repeat (match goal with |- context [?a == ?b] => destruct (a == b) end);
      subst; intros; try congruence; simpl in H0; destruct (n === n); congruence. }
  all: try (ln_inv_eq; f_equal; eauto; fail).
  all: auto.
Qed.

Lemma ln_open_tt_rec_type' : forall T U k,
  type T -> open_tt_rec k U T = T.
Proof. intros; symmetry; apply ln_open_tt_rec_type; auto. Qed.
Local Hint Resolve ln_open_tt_rec_type' : core.

Lemma ln_open_te_rec_expr : forall e U k, expr e -> open_te_rec k U e = e.
Proof.
  assert (M : (forall e, expr e -> forall U k, open_te_rec k U e = e) /\
              (forall r, record_comp r -> forall U k, open_te_record_rec k U r = r)).
  { apply ln_expr_mut_ind; intros; simpl; f_equal; auto.
    - pick fresh x. symmetry.
      apply (proj1 ln_open_te_rec_expr_aux_mut e1 0 x k U).
      symmetry. exact (H x Fr U k).
    - pick fresh X. symmetry.
      apply (proj1 ln_open_te_rec_type_aux_mut e1 0 X (S k) U); auto.
      symmetry. exact (H X Fr U (S k)).
    - pick fresh x. symmetry.
      apply (proj1 ln_open_te_rec_expr_aux_mut e2 0 x k U).
      symmetry. exact (H0 x Fr U k). }
  intros; apply M; auto.
Qed.

Lemma ln_open_te_record_rec_expr : forall r U k,
  record_comp r -> open_te_record_rec k U r = r.
Proof.
  intros. revert U k.
  induction H; intros; simpl; f_equal; auto using ln_open_te_rec_expr.
Qed.

Lemma ln_open_ee_rec_expr : forall e u k, expr e -> open_ee_rec k u e = e.
Proof.
  assert (M : (forall e, expr e -> forall u k, open_ee_rec k u e = e) /\
              (forall r, record_comp r -> forall u k, open_ee_record_rec k u r = r)).
  { apply ln_expr_mut_ind; intros; simpl; f_equal; auto.
    - pick fresh x. symmetry.
      apply (proj1 ln_open_ee_rec_expr_aux_mut e1 0 x u (S k)); auto.
      symmetry. exact (H x Fr u (S k)).
    - pick fresh X. symmetry.
      apply (proj1 ln_open_ee_rec_type_aux_mut e1 0 X u k).
      symmetry. exact (H X Fr u k).
    - pick fresh x. symmetry.
      apply (proj1 ln_open_ee_rec_expr_aux_mut e2 0 x u (S k)); auto.
      symmetry. exact (H0 x Fr u (S k)). }
  intros; apply M; auto.
Qed.

(** ---- substitution on expressions ---- *)

Lemma subst_te_fresh : forall Z U e, Z `notin` fv_te e -> subst_te Z U e = e.
Proof.
  intros Z U.
  assert (M : (forall e, Z `notin` fv_te e -> subst_te Z U e = e) /\
              (forall r, Z `notin` fv_te_record r -> subst_te_record Z U r = r)).
  { apply ln_exp_rec_comp_ind; intros; simpl in *; f_equal;
      auto using subst_tt_fresh. }
  apply M.
Qed.

Lemma subst_ee_fresh : forall z u e, z `notin` fv_ee e -> subst_ee z u e = e.
Proof.
  intros z u.
  assert (M : (forall e, z `notin` fv_ee e -> subst_ee z u e = e) /\
              (forall r, z `notin` fv_ee_record r -> subst_ee_record z u r = r)).
  { apply ln_exp_rec_comp_ind; intros; simpl in *; f_equal; auto.
    destruct (a == z); auto. fsetdec. }
  apply M.
Qed.

Lemma ln_subst_te_open_ee_rec_mut : forall Z P,
  (forall e u k, subst_te Z P (open_ee_rec k u e) =
                 open_ee_rec k (subst_te Z P u) (subst_te Z P e)) /\
  (forall r u k, subst_te_record Z P (open_ee_record_rec k u r) =
                 open_ee_record_rec k (subst_te Z P u) (subst_te_record Z P r)).
Proof.
  intros Z P.
  apply ln_exp_rec_comp_ind; intros; simpl; f_equal; auto.
  destruct (k === n); simpl; auto.
Qed.

Lemma ln_subst_te_open_te_rec_mut : forall Z P, type P ->
  (forall e U k, subst_te Z P (open_te_rec k U e) =
                 open_te_rec k (subst_tt Z P U) (subst_te Z P e)) /\
  (forall r U k, subst_te_record Z P (open_te_record_rec k U r) =
                 open_te_record_rec k (subst_tt Z P U) (subst_te_record Z P r)).
Proof.
  intros Z P HP.
  apply ln_exp_rec_comp_ind; intros; simpl; f_equal; auto using ln_subst_tt_open_tt_rec.
Qed.

Lemma ln_subst_ee_open_ee_rec_mut : forall z u, expr u ->
  (forall e v k, subst_ee z u (open_ee_rec k v e) =
                 open_ee_rec k (subst_ee z u v) (subst_ee z u e)) /\
  (forall r v k, subst_ee_record z u (open_ee_record_rec k v r) =
                 open_ee_record_rec k (subst_ee z u v) (subst_ee_record z u r)).
Proof.
  intros z u Hu.
  apply ln_exp_rec_comp_ind; intros; simpl; f_equal; auto.
  - destruct (k === n); simpl; auto.
  - destruct (a == z); simpl; auto.
    symmetry. apply ln_open_ee_rec_expr; auto.
Qed.

Lemma ln_subst_ee_open_te_rec_mut : forall z u, expr u ->
  (forall e P k, subst_ee z u (open_te_rec k P e) =
                 open_te_rec k P (subst_ee z u e)) /\
  (forall r P k, subst_ee_record z u (open_te_record_rec k P r) =
                 open_te_record_rec k P (subst_ee_record z u r)).
Proof.
  intros z u Hu.
  apply ln_exp_rec_comp_ind; intros; simpl; f_equal; auto.
  destruct (a == z); simpl; auto.
  symmetry. apply ln_open_te_rec_expr; auto.
Qed.

Lemma subst_te_open_te_var : forall Z P X e,
  X <> Z -> type P -> open_te (subst_te Z P e) X = subst_te Z P (open_te e X).
Proof.
  intros. unfold open_te. rewrite (proj1 (ln_subst_te_open_te_rec_mut Z P H0)).
  simpl. destruct (X == Z); [congruence | auto].
Qed.

Lemma ln_subst_te_open_ee_gen : forall Z P y e,
  open_ee (subst_te Z P e) (subst_te Z P y) = subst_te Z P (open_ee e y).
Proof.
  intros. unfold open_ee. rewrite (proj1 (ln_subst_te_open_ee_rec_mut Z P)).
  auto.
Qed.

(* NOTE: the stub statement quantifies [y] at type [exp], which is FALSE
   (take e = 0, y = exp_abs Z _).  We prove it for [y : atom] (and the correct
   general version above). *)
Lemma subst_te_open_ee_var : forall Z P (y : atom) e,
  open_ee (subst_te Z P e) y = subst_te Z P (open_ee e y).
Proof.
  intros. rewrite <- ln_subst_te_open_ee_gen. simpl. auto.
Qed.

Lemma subst_ee_open_ee_var : forall x y u e,
  y <> x -> expr u -> open_ee (subst_ee x u e) y = subst_ee x u (open_ee e y).
Proof.
  intros. unfold open_ee. rewrite (proj1 (ln_subst_ee_open_ee_rec_mut x u H0)).
  simpl. destruct (y == x); [congruence | auto].
Qed.

Lemma subst_ee_open_te_var : forall z u X e,
  expr u -> open_te (subst_ee z u e) X = subst_ee z u (open_te e X).
Proof.
  intros. unfold open_te. rewrite (proj1 (ln_subst_ee_open_te_rec_mut z u H)).
  auto.
Qed.

Lemma ln_subst_ee_intro_rec_mut : forall x u,
  (forall e k, x `notin` fv_ee e ->
     open_ee_rec k u e = subst_ee x u (open_ee_rec k x e)) /\
  (forall r k, x `notin` fv_ee_record r ->
     open_ee_record_rec k u r = subst_ee_record x u (open_ee_record_rec k x r)).
Proof.
  intros x u.
  apply ln_exp_rec_comp_ind; intros; simpl in *; f_equal; auto.
  - destruct (k === n); simpl; auto. destruct (x == x); congruence.
  - match goal with |- context [if ?a == ?b then _ else _] => destruct (a == b) end; auto. fsetdec.
Qed.

Lemma ln_subst_te_intro_rec_mut : forall X U,
  (forall e k, X `notin` fv_te e ->
     open_te_rec k U e = subst_te X U (open_te_rec k X e)) /\
  (forall r k, X `notin` fv_te_record r ->
     open_te_record_rec k U r = subst_te_record X U (open_te_record_rec k X r)).
Proof.
  intros X U.
  apply ln_exp_rec_comp_ind; intros; simpl in *; f_equal;
    auto using ln_subst_tt_intro_rec.
Qed.

Lemma subst_ee_intro : forall x e u,
  x `notin` fv_ee e -> expr u ->
  open_ee e u = subst_ee x u (open_ee e x).
Proof.
  intros. unfold open_ee. apply (proj1 (ln_subst_ee_intro_rec_mut x u)); auto.
Qed.

Lemma subst_te_intro : forall X e U,
  X `notin` fv_te e -> type U ->
  open_te e U = subst_te X U (open_te e X).
Proof.
  intros. unfold open_te. apply (proj1 (ln_subst_te_intro_rec_mut X U)); auto.
Qed.

Lemma subst_ee_expr : forall z u e, expr e -> expr u -> expr (subst_ee z u e).
Proof.
  intros z u e He Hu.
  revert e He.
  assert (M : (forall e, expr e -> expr (subst_ee z u e)) /\
              (forall r, record_comp r -> record_comp (subst_ee_record z u r))).
  { apply ln_expr_mut_ind; intros; simpl; auto.
    - destruct (x == z); auto.
    - apply expr_abs with (L := L `union` singleton z); auto.
      intros. rewrite subst_ee_open_ee_var; auto.
    - apply expr_tabs with (L := L); auto.
      intros. rewrite subst_ee_open_te_var; auto.
    - apply expr_let with (L := L `union` singleton z); auto.
      intros. rewrite subst_ee_open_ee_var; auto. }
  apply M.
Qed.

Lemma subst_te_expr : forall Z P e, expr e -> type P -> expr (subst_te Z P e).
Proof.
  intros Z P e He HP.
  revert e He.
  assert (M : (forall e, expr e -> expr (subst_te Z P e)) /\
              (forall r, record_comp r -> record_comp (subst_te_record Z P r))).
  { apply ln_expr_mut_ind; intros; simpl; auto using subst_tt_type.
    - apply expr_abs with (L := L); auto using subst_tt_type.
      intros. rewrite subst_te_open_ee_var; auto.
    - apply expr_tabs with (L := L `union` singleton Z); auto using subst_tt_type.
      intros. rewrite subst_te_open_te_var; auto.
    - apply expr_let with (L := L); auto.
      intros. rewrite subst_te_open_ee_var; auto. }
  apply M.
Qed.

Lemma expr_open_ee : forall L e v,
  (forall x : atom, x `notin` L -> expr (open_ee e x)) -> expr v ->
  expr (open_ee e v).
Proof.
  intros L e v H Hv.
  pick fresh x for (L `union` fv_ee e).
  rewrite (subst_ee_intro x); auto.
  apply subst_ee_expr; auto.
Qed.

Lemma expr_open_te : forall L e T,
  (forall X : atom, X `notin` L -> expr (open_te e X)) -> type T ->
  expr (open_te e T).
Proof.
  intros L e T H HT.
  pick fresh X for (L `union` fv_te e).
  rewrite (subst_te_intro X); auto.
  apply subst_te_expr; auto.
Qed.

(** ---- values and reduction ---- *)

Lemma ln_value_expr_mut :
  (forall v, value v -> expr v) /\
  (forall r, value_record_comp r -> record_comp r).
Proof.
  apply ln_value_mut_ind; intros; auto.
Qed.

Lemma value_record_comp_record_comp : forall r,
  value_record_comp r -> record_comp r.
Proof. apply ln_value_expr_mut. Qed.

Lemma value_expr : forall v, value v -> expr v.
Proof. apply ln_value_expr_mut. Qed.

Local Hint Resolve value_expr value_record_comp_record_comp : core.

Lemma ln_body_e_expr_let : forall e1 e2,
  expr e1 -> body_e e2 -> expr (exp_let e1 e2).
Proof.
  intros e1 e2 H1 [L H2]. apply expr_let with (L := L); auto.
Qed.

Lemma ln_red_expr_mut :
  (forall e s e' s', red e s e' s' -> expr e -> expr e') /\
  (forall r s r' s', red_record_comp r s r' s' -> record_comp r -> record_comp r').
Proof.
  apply ln_red_mut_ind; intros;
    try (match goal with H : expr _ |- _ => inversion H; subst end);
    try (match goal with H : record_comp _ |- _ => inversion H; subst end);
    auto.
  - (* red_abs *)
    match goal with H : expr (exp_abs _ _) |- _ => inversion H; subst end.
    eapply expr_open_ee; eauto.
  - (* red_tabs *)
    match goal with H : expr (exp_tabs _ _) |- _ => inversion H; subst end.
    eapply expr_open_te; eauto.
  - apply ln_body_e_expr_let; auto.
  - eapply expr_open_ee; eauto.
Qed.

Lemma red_expr : forall e s e' s', red e s e' s' -> expr e -> expr e'.
Proof. intros. eapply (proj1 ln_red_expr_mut); eauto. Qed.

Lemma red_record_comp_expr : forall r s r' s',
  red_record_comp r s r' s' -> record_comp r -> record_comp r'.
Proof. intros. eapply (proj2 ln_red_expr_mut); eauto. Qed.

Lemma redm_expr : forall e s e' s', redm e s e' s' -> expr e -> expr e'.
Proof.
  intros e s e' s' H. induction H; intros.
  - subst; auto.
  - apply IHredm. eapply red_expr; eauto.
Qed.

Lemma ln_wf_store_add : forall s l v,
  well_formed_store s -> value v -> well_formed_store (LabelMapImpl.add l v s).
Proof.
  intros s l v Hs Hv l' v' H.
  apply LabelMapFacts.add_mapsto_iff in H.
  destruct H as [[? ?] | [? ?]]; subst; eauto.
Qed.

Lemma ln_red_wf_store_mut :
  (forall e s e' s', red e s e' s' -> well_formed_store s -> well_formed_store s') /\
  (forall r s r' s', red_record_comp r s r' s' -> well_formed_store s -> well_formed_store s').
Proof.
  apply ln_red_mut_ind; intros; auto using ln_wf_store_add.
Qed.

Lemma red_wf_store : forall e s e' s',
  red e s e' s' -> well_formed_store s -> well_formed_store s'.
Proof. intros. eapply (proj1 ln_red_wf_store_mut); eauto. Qed.

Lemma redm_wf_store : forall e s e' s',
  redm e s e' s' -> well_formed_store s -> well_formed_store s'.
Proof.
  intros e s e' s' H. induction H; intros.
  - subst; auto.
  - apply IHredm. eapply red_wf_store; eauto.
Qed.


End LN_A1.


Scheme sc_sealcomp_ind' := Induction for sealcomp Sort Prop
  with sc_sealcomp_rec_ind' := Induction for sealcomp_rec_comp Sort Prop.
Combined Scheme sc_sealcomp_mutind from sc_sealcomp_ind', sc_sealcomp_rec_ind'.

Scheme sc_expr_ind' := Induction for expr Sort Prop
  with sc_record_comp_ind' := Induction for record_comp Sort Prop.
Combined Scheme sc_expr_mutind from sc_expr_ind', sc_record_comp_ind'.

Lemma sealcomp_seals : forall n e f, sealcomp e f -> sealcomp e (seals n f).
Proof.
  induction n; intros; simpl; auto using sealcomp_multiple_seal.
Qed.

Lemma sc_inv_seal : forall e f, sealcomp e (exp_seal f) ->
  (exists e0, e = exp_seal e0 /\ sealcomp e0 f) \/ sealcomp e f.
Proof.
  intros. inversion H; subst; eauto.
Qed.

Lemma sc_inv_ref : forall e l, sealcomp e (exp_ref l) -> e = exp_ref l.
Proof. intros. inversion H; subst; auto. Qed.

Lemma sc_inv_record : forall e r, sealcomp e (exp_record r) ->
  exists r0, e = exp_record r0 /\ sealcomp_rec_comp r0 r.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma sc_inv_abs : forall e T f, sealcomp e (exp_abs T f) ->
  exists e1, e = exp_abs T e1 /\ sealcomp e1 f.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma sc_inv_tabs : forall e T f, sealcomp e (exp_tabs T f) ->
  exists e1, e = exp_tabs T e1 /\ sealcomp e1 f.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma sc_inv_app : forall e f1 f2, sealcomp e (exp_app f1 f2) ->
  exists e1 e2, e = exp_app e1 e2 /\ sealcomp e1 f1 /\ sealcomp e2 f2.
Proof. intros. inversion H; subst; eauto 6. Qed.

Lemma sc_inv_tapp : forall e f1 T, sealcomp e (exp_tapp f1 T) ->
  exists e1, e = exp_tapp e1 T /\ sealcomp e1 f1.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma sc_inv_let : forall e f1 f2, sealcomp e (exp_let f1 f2) ->
  exists e1 e2, e = exp_let e1 e2 /\ sealcomp e1 f1 /\ sealcomp e2 f2.
Proof. intros. inversion H; subst; eauto 6. Qed.

Lemma sc_inv_box : forall e f1, sealcomp e (exp_box f1) ->
  exists e1, e = exp_box e1 /\ sealcomp e1 f1.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma sc_inv_unbox : forall e f1, sealcomp e (exp_unbox f1) ->
  exists e1, e = exp_unbox e1 /\ sealcomp e1 f1.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma sc_inv_set_box : forall e f1 f2, sealcomp e (exp_set_box f1 f2) ->
  exists e1 e2, e = exp_set_box e1 e2 /\ sealcomp e1 f1 /\ sealcomp e2 f2.
Proof. intros. inversion H; subst; eauto 6. Qed.

Lemma sc_inv_record_read : forall e f1 a, sealcomp e (exp_record_read f1 a) ->
  exists e1, e = exp_record_read e1 a /\ sealcomp e1 f1.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma sc_inv_record_write : forall e f1 a f2, sealcomp e (exp_record_write f1 a f2) ->
  exists e1 e2, e = exp_record_write e1 a e2 /\ sealcomp e1 f1 /\ sealcomp e2 f2.
Proof. intros. inversion H; subst; eauto 6. Qed.

Lemma sc_inv_rec_exp : forall r a f r2, sealcomp_rec_comp r (rec_exp a f r2) ->
  exists e r1, r = rec_exp a e r1 /\ sealcomp e f /\ sealcomp_rec_comp r1 r2.
Proof. intros. inversion H; subst; eauto 6. Qed.

Lemma sc_inv_rec_ref : forall r a l r2, sealcomp_rec_comp r (rec_ref a l r2) ->
  exists r1, r = rec_ref a l r1 /\ sealcomp_rec_comp r1 r2.
Proof. intros. inversion H; subst; eauto 6. Qed.


Lemma sc_open_ee_aux :
  (forall e1 f1, sealcomp e1 f1 -> forall k e2 f2, sealcomp e2 f2 ->
     sealcomp (open_ee_rec k e2 e1) (open_ee_rec k f2 f1)) /\
  (forall r1 r2, sealcomp_rec_comp r1 r2 -> forall k e2 f2, sealcomp e2 f2 ->
     sealcomp_rec_comp (open_ee_record_rec k e2 r1) (open_ee_record_rec k f2 r2)).
Proof.
  apply sc_sealcomp_mutind; intros; simpl; try (constructor; auto; fail).
  - destruct (k == n); auto. constructor.
Qed.

Lemma sealcomp_open_ee : forall k e1 f1 e2 f2,
  sealcomp e1 f1 -> sealcomp e2 f2 ->
  sealcomp (open_ee_rec k e2 e1) (open_ee_rec k f2 f1).
Proof. intros. eapply (proj1 sc_open_ee_aux); eauto. Qed.

Lemma sc_open_te_aux :
  (forall e1 f1, sealcomp e1 f1 -> forall k T,
     sealcomp (open_te_rec k T e1) (open_te_rec k T f1)) /\
  (forall r1 r2, sealcomp_rec_comp r1 r2 -> forall k T,
     sealcomp_rec_comp (open_te_record_rec k T r1) (open_te_record_rec k T r2)).
Proof.
  apply sc_sealcomp_mutind; intros; simpl; try (constructor; auto; fail).
Qed.

Lemma sealcomp_open_te : forall k T e f,
  sealcomp e f -> sealcomp (open_te_rec k T e) (open_te_rec k T f).
Proof. intros. eapply (proj1 sc_open_te_aux); eauto. Qed.

Ltac sc_hs := match goal with Hs : sealcomp _ _ |- _ => revert Hs end.
Ltac sc_hsr := match goal with Hs : sealcomp_rec_comp _ _ |- _ => revert Hs end.

Lemma sc_expr_back_aux :
  (forall f, expr f -> forall e, sealcomp e f -> expr e) /\
  (forall r, record_comp r -> forall r0, sealcomp_rec_comp r0 r -> record_comp r0).
Proof.
  apply sc_expr_mutind; intros; first [sc_hs | sc_hsr].
  - intros H1. inversion H1; subst; constructor.
  - intros H1. apply sc_inv_abs in H1. destruct H1 as (e' & -> & H1).
    apply expr_abs with (L := L); auto.
    intros x Hx. apply (H x Hx); auto. unfold open_ee. apply sealcomp_open_ee; auto. constructor.
  - intros H1. apply sc_inv_app in H1. destruct H1 as (e1' & e2' & -> & ? & ?). constructor; auto.
  - intros H1. apply sc_inv_tabs in H1. destruct H1 as (e' & -> & H1).
    apply expr_tabs with (L := L); auto.
    intros x Hx. apply (H x Hx); auto. unfold open_te. apply sealcomp_open_te; auto.
  - intros H1. apply sc_inv_tapp in H1. destruct H1 as (e' & -> & H1). constructor; auto.
  - intros H1. apply sc_inv_let in H1. destruct H1 as (e1' & e2' & -> & ? & ?).
    apply expr_let with (L := L); auto.
    intros x Hx. apply (H0 x Hx); auto. unfold open_ee. apply sealcomp_open_ee; auto. constructor.
  - intros H1. apply sc_inv_box in H1. destruct H1 as (e' & -> & H1). constructor; auto.
  - intros H1. apply sc_inv_unbox in H1. destruct H1 as (e' & -> & H1). constructor; auto.
  - intros H1. apply sc_inv_set_box in H1. destruct H1 as (e1' & e2' & -> & ? & ?). constructor; auto.
  - intros H1. apply sc_inv_ref in H1. subst. constructor.
  - intros H1. apply sc_inv_seal in H1. destruct H1 as [(e00 & -> & H1) | H1]; eauto using expr.
  - intros H1. apply sc_inv_record in H1. destruct H1 as (r00 & -> & H1). constructor; auto.
  - intros H1. apply sc_inv_record_read in H1. destruct H1 as (e' & -> & H1). constructor; auto.
  - intros H1. apply sc_inv_record_write in H1. destruct H1 as (e1' & e2' & -> & ? & ?). constructor; auto.
  - intros H1. inversion H1; subst. constructor.
  - intros H1. apply sc_inv_rec_exp in H1. destruct H1 as (e' & r1x & -> & ? & ?). constructor; auto.
  - intros H1. apply sc_inv_rec_ref in H1. destruct H1 as (r1x & -> & ?). constructor; auto.
Qed.

Lemma sealcomp_expr_back : forall e f, sealcomp e f -> expr f -> expr e.
Proof. intros. eapply (proj1 sc_expr_back_aux); eauto. Qed.

Lemma sealcomp_rec_value_back : forall r1 r2,
  sealcomp_rec_comp r1 r2 -> value_record_comp r2 -> value_record_comp r1.
Proof.
  intros r1 r2 H. induction H; intros Hv; inversion Hv; subst; constructor; auto.
Qed.

Lemma sealcomp_rec_value_fwd : forall r1 r2,
  sealcomp_rec_comp r1 r2 -> value_record_comp r1 -> value_record_comp r2.
Proof.
  intros r1 r2 H. induction H; intros Hv; inversion Hv; subst; constructor; auto.
Qed.

Lemma sealcomp_rec_lookup : forall a r1 r2,
  sealcomp_rec_comp r1 r2 -> record_lookup_ref a r1 = record_lookup_ref a r2.
Proof.
  intros a r1 r2 H. induction H; simpl; auto.
  destruct (a == a0); auto.
Qed.

Lemma sealcomp_value_back : forall e f, sealcomp e f -> value f -> value e.
Proof.
  intros e f H Hv. inversion Hv; subst.
  - apply sc_inv_abs in H. destruct H as (e' & -> & H).
    constructor. eapply sealcomp_expr_back; [constructor; eassumption | assumption].
  - apply sc_inv_tabs in H. destruct H as (e' & -> & H).
    constructor. eapply sealcomp_expr_back; [constructor; eassumption | assumption].
  - apply sc_inv_ref in H. subst. constructor.
  - apply sc_inv_seal in H. destruct H as [(e0 & -> & H) | H];
    apply sc_inv_ref in H; subst; constructor.
  - apply sc_inv_record in H. destruct H as (r0 & -> & H).
    constructor. eapply sealcomp_rec_value_back; eauto.
  - apply sc_inv_seal in H. destruct H as [(e0 & -> & H) | H];
    apply sc_inv_record in H; destruct H as (r0 & -> & H); constructor;
    eapply sealcomp_rec_value_back; eauto.
Qed.

Lemma sc_keys_iff : forall (s : store) l,
  List.In l (List.map fst (LabelMapImpl.elements s)) <-> exists v, LabelMapImpl.MapsTo l v s.
Proof.
  intros s l. split.
  - intros H. apply List.in_map_iff in H. destruct H as ([k v] & Hk & Hin).
    simpl in Hk. subst. exists v.
    apply LabelMapFacts.elements_mapsto_iff.
    apply (proj2 (SetoidList.InA_alt _ _ _)). exists (l, v). split; [split; reflexivity | auto].
  - intros (v & H). apply LabelMapFacts.elements_mapsto_iff in H.
    apply SetoidList.InA_alt in H. destruct H as ([k v'] & [Hk Hv] & Hin).
    simpl in *. subst. apply List.in_map_iff. exists (k, v'). auto.
Qed.

Lemma sealcomp_store_fresh : forall s ns,
  sealcomp_store s ns -> fresh_label_for_store s = fresh_label_for_store ns.
Proof.
  intros s ns [H1 H2]. unfold fresh_label_for_store.
  apply Label.fresh_permute. intros l. rewrite !sc_keys_iff. split.
  - intros (v & Hv). destruct (H1 _ _ Hv) as (v' & ? & _). eauto.
  - intros (v & Hv). destruct (H2 _ _ Hv) as (v' & ? & _). eauto.
Qed.

Lemma sealcomp_store_add : forall s ns l v w,
  sealcomp_store s ns -> sealcomp v w ->
  sealcomp_store (LabelMapImpl.add l v s) (LabelMapImpl.add l w ns).
Proof.
  intros s ns l v w [H1 H2] Hvw. split.
  - intros k u Hk. apply LabelMapFacts.add_mapsto_iff in Hk.
    destruct Hk as [[-> ->] | [Hne Hk]].
    + exists w. split; auto. apply LabelMapImpl.add_1; auto.
    + destruct (H1 _ _ Hk) as (u' & ? & ?). exists u'. split; auto.
      apply LabelMapImpl.add_2; auto.
  - intros k u Hk. apply LabelMapFacts.add_mapsto_iff in Hk.
    destruct Hk as [[-> ->] | [Hne Hk]].
    + exists v. split; auto. apply LabelMapImpl.add_1; auto.
    + destruct (H2 _ _ Hk) as (u' & ? & ?). exists u'. split; auto.
      apply LabelMapImpl.add_2; auto.
Qed.

(** ================= Theorem 2 ================= *)

Scheme sc_red_ind' := Induction for red Sort Prop
  with sc_red_record_comp_ind' := Induction for red_record_comp Sort Prop.
Combined Scheme sc_red_mutind from sc_red_ind', sc_red_record_comp_ind'.

Lemma sc_redm_trans : forall e s e1 s1 e2 s2,
  redm e s e1 s1 -> redm e1 s1 e2 s2 -> redm e s e2 s2.
Proof.
  intros e s e1 s1 e2 s2 H. induction H; intros H2.
  - subst; auto.
  - eapply redm_step; eauto.
Qed.

Lemma sc_one : forall e s e' s', red e s e' s' -> redm e s e' s'.
Proof.
  intros. eapply redm_step; eauto. apply redm_eq; reflexivity.
Qed.

Lemma sc_redm_lift : forall (C : exp -> exp),
  (forall e s e' s', red e s e' s' -> red (C e) s (C e') s') ->
  forall e s e' s', redm e s e' s' -> redm (C e) s (C e') s'.
Proof.
  intros C HC e s e' s' H. induction H.
  - subst. apply redm_eq; reflexivity.
  - eapply redm_step; eauto.
Qed.

Inductive sc_redr : rec_comp -> store -> rec_comp -> store -> Prop :=
  | sc_redr_eq : forall r s r' s', r = r' -> s = s' -> sc_redr r s r' s'
  | sc_redr_step : forall r s r'' s'' r' s',
      red_record_comp r s r'' s'' -> sc_redr r'' s'' r' s' -> sc_redr r s r' s'.

Lemma sc_redr_lift : forall (C : rec_comp -> rec_comp),
  (forall r s r' s', red_record_comp r s r' s' -> red_record_comp (C r) s (C r') s') ->
  forall r s r' s', sc_redr r s r' s' -> sc_redr (C r) s (C r') s'.
Proof.
  intros C HC r s r' s' H. induction H.
  - subst. apply sc_redr_eq; reflexivity.
  - eapply sc_redr_step; eauto.
Qed.

Lemma sc_redr_exp : forall a e s e' s' r,
  redm e s e' s' -> record_comp r ->
  sc_redr (rec_exp a e r) s (rec_exp a e' r) s'.
Proof.
  intros a e s e' s' r H Hr. induction H.
  - subst. apply sc_redr_eq; reflexivity.
  - eapply sc_redr_step; eauto. apply red_record_exp_1; auto.
Qed.

Lemma sc_redr_redm : forall r s r' s',
  sc_redr r s r' s' -> redm (exp_record r) s (exp_record r') s'.
Proof.
  intros r s r' s' H. induction H.
  - subst. apply redm_eq; reflexivity.
  - eapply redm_step; eauto. apply red_record; auto.
Qed.

(** inversion of expr *)
Lemma sc_expr_inv_app : forall a b, expr (exp_app a b) -> expr a /\ expr b.
Proof. intros. inversion H; subst; auto. Qed.
Lemma sc_expr_inv_tapp : forall a T, expr (exp_tapp a T) -> expr a /\ type T.
Proof. intros. inversion H; subst; auto. Qed.
Lemma sc_expr_inv_let : forall a b, expr (exp_let a b) -> expr a /\ body_e b.
Proof. intros. inversion H; subst; split; auto. exists L; auto. Qed.
Lemma sc_expr_inv_box : forall a, expr (exp_box a) -> expr a.
Proof. intros. inversion H; subst; auto. Qed.
Lemma sc_expr_inv_unbox : forall a, expr (exp_unbox a) -> expr a.
Proof. intros. inversion H; subst; auto. Qed.
Lemma sc_expr_inv_seal : forall a, expr (exp_seal a) -> expr a.
Proof. intros. inversion H; subst; auto. Qed.
Lemma sc_expr_inv_set_box : forall a b, expr (exp_set_box a b) -> expr a /\ expr b.
Proof. intros. inversion H; subst; auto. Qed.
Lemma sc_expr_inv_record_read : forall a x, expr (exp_record_read a x) -> expr a.
Proof. intros. inversion H; subst; auto. Qed.
Lemma sc_expr_inv_record_write : forall a x b, expr (exp_record_write a x b) -> expr a /\ expr b.
Proof. intros. inversion H; subst; auto. Qed.
Lemma sc_expr_inv_record : forall r, expr (exp_record r) -> record_comp r.
Proof. intros. inversion H; subst; auto. Qed.
Lemma sc_rc_inv_exp : forall a e r, record_comp (rec_exp a e r) -> expr e /\ record_comp r.
Proof. intros. inversion H; subst; auto. Qed.
Lemma sc_rc_inv_ref : forall a l r, record_comp (rec_ref a l r) -> record_comp r.
Proof. intros. inversion H; subst; auto. Qed.

Lemma sc_seal2_ref : forall e l, sealcomp e (exp_seal (exp_seal (exp_ref l))) ->
  e = exp_seal (exp_seal (exp_ref l)) \/ sealcomp e (exp_seal (exp_ref l)).
Proof.
  intros e l H. apply sc_inv_seal in H. destruct H as [(a & -> & Ha) | H].
  - apply sc_inv_seal in Ha. destruct Ha as [(a' & -> & Ha') | Ha].
    + apply sc_inv_ref in Ha'. subst. left; reflexivity.
    + apply sc_inv_ref in Ha. subst. right. repeat constructor.
  - right; auto.
Qed.

Lemma sc_seal2_record : forall e r, sealcomp e (exp_seal (exp_seal (exp_record r))) ->
  (exists r0, e = exp_seal (exp_seal (exp_record r0)) /\ sealcomp_rec_comp r0 r) \/
  sealcomp e (exp_seal (exp_record r)).
Proof.
  intros e r H. apply sc_inv_seal in H. destruct H as [(a & -> & Ha) | H].
  - apply sc_inv_seal in Ha. destruct Ha as [(a' & -> & Ha') | Ha].
    + apply sc_inv_record in Ha'. destruct Ha' as (r0 & -> & Hr0).
      left. eauto.
    + apply sc_inv_record in Ha. destruct Ha as (r0 & -> & Hr0).
      right. repeat constructor; auto.
  - right; auto.
Qed.

Lemma sc_sim_aux :
  (forall f ns f1 ns1, red f ns f1 ns1 -> forall e s,
     expr e -> well_formed_store s -> sealcomp_store s ns -> sealcomp e f ->
     exists e1 s1, redm e s e1 s1 /\ sealcomp e1 f1 /\ sealcomp_store s1 ns1) /\
  (forall r ns r1 ns1, red_record_comp r ns r1 ns1 -> forall r0 s,
     record_comp r0 -> well_formed_store s -> sealcomp_store s ns -> sealcomp_rec_comp r0 r ->
     exists r0' s1, sc_redr r0 s r0' s1 /\ sealcomp_rec_comp r0' r1 /\ sealcomp_store s1 ns1).
Proof.
  apply sc_red_mutind.
  - (* red_app_1 *)
    intros e1 e1' s1 s1' e2 He2 Hr IH e s Hex Hwf Hst Hsc.
    apply sc_inv_app in Hsc. destruct Hsc as (a & b & -> & Ha & Hb).
    apply sc_expr_inv_app in Hex. destruct Hex as [Hxa Hxb].
    destruct (IH a s Hxa Hwf Hst Ha) as (a' & s2 & Hm & Hc & Hs2).
    exists (exp_app a' b), s2. split; [|split; auto using sealcomp].
    apply (sc_redm_lift (fun x => exp_app x b)); [|exact Hm].
    intros; apply red_app_1; auto.
  - (* red_app_2 *)
    intros e1 e2 s2 e2' s2' Hv Hr IH e s Hex Hwf Hst Hsc.
    apply sc_inv_app in Hsc. destruct Hsc as (a & b & -> & Ha & Hb).
    apply sc_expr_inv_app in Hex. destruct Hex as [Hxa Hxb].
    pose proof (sealcomp_value_back _ _ Ha Hv) as Hva.
    destruct (IH b s Hxb Hwf Hst Hb) as (b' & s3 & Hm & Hc & Hs3).
    exists (exp_app a b'), s3. split; [|split; auto using sealcomp].
    apply (sc_redm_lift (fun x => exp_app a x)); [|exact Hm].
    intros; apply red_app_2; auto.
  - (* red_tapp *)
    intros e1 e1' s1 s1' V HV Hr IH e s Hex Hwf Hst Hsc.
    apply sc_inv_tapp in Hsc. destruct Hsc as (a & -> & Ha).
    apply sc_expr_inv_tapp in Hex. destruct Hex as [Hxa _].
    destruct (IH a s Hxa Hwf Hst Ha) as (a' & s2 & Hm & Hc & Hs2).
    exists (exp_tapp a' V), s2. split; [|split; auto using sealcomp].
    apply (sc_redm_lift (fun x => exp_tapp x V)); [|exact Hm].
    intros; apply red_tapp; auto.
  - (* red_abs *)
    intros T e1 s1 v2 Hw Hx Hv e s Hex Hwf Hst Hsc.
    apply sc_inv_app in Hsc. destruct Hsc as (a & b & -> & Ha & Hb).
    pose proof (sealcomp_expr_back _ _ Ha Hx) as Hxa.
    pose proof (sealcomp_value_back _ _ Hb Hv) as Hvb.
    apply sc_inv_abs in Ha. destruct Ha as (a1 & -> & Ha).
    exists (open_ee a1 b), s. split; [|split; auto].
    + apply sc_one. apply red_abs; auto.
    + unfold open_ee. apply sealcomp_open_ee; auto.
  - (* red_tabs *)
    intros T1 e1 s1 T2 Hw Hx HT e s Hex Hwf Hst Hsc.
    apply sc_inv_tapp in Hsc. destruct Hsc as (a & -> & Ha).
    pose proof (sealcomp_expr_back _ _ Ha Hx) as Hxa.
    apply sc_inv_tabs in Ha. destruct Ha as (a1 & -> & Ha).
    exists (open_te a1 T2), s. split; [|split; auto].
    + apply sc_one. apply red_tabs; auto.
    + unfold open_te. apply sealcomp_open_te; auto.
  - (* red_let_1 *)
    intros e1 e1' s1 s1' e2 Hr IH Hbody e s Hex Hwf Hst Hsc.
    apply sc_inv_let in Hsc. destruct Hsc as (a & b & -> & Ha & Hb).
    apply sc_expr_inv_let in Hex. destruct Hex as [Hxa Hxb].
    destruct (IH a s Hxa Hwf Hst Ha) as (a' & s2 & Hm & Hc & Hs2).
    exists (exp_let a' b), s2. split; [|split; auto using sealcomp].
    apply (sc_redm_lift (fun x => exp_let x b)); [|exact Hm].
    intros; apply red_let_1; auto.
  - (* red_let *)
    intros v1 e2 s2 Hw Hv Hbody e s Hex Hwf Hst Hsc.
    apply sc_inv_let in Hsc. destruct Hsc as (a & b & -> & Ha & Hb).
    apply sc_expr_inv_let in Hex. destruct Hex as [Hxa Hxb].
    pose proof (sealcomp_value_back _ _ Ha Hv) as Hva.
    exists (open_ee b a), s. split; [|split; auto].
    + apply sc_one. apply red_let; auto.
    + unfold open_ee. apply sealcomp_open_ee; auto.
  - (* red_box_1 *)
    intros e1 e1' s1 s1' Hr IH e s Hex Hwf Hst Hsc.
    apply sc_inv_box in Hsc. destruct Hsc as (a & -> & Ha).
    apply sc_expr_inv_box in Hex.
    destruct (IH a s Hex Hwf Hst Ha) as (a' & s2 & Hm & Hc & Hs2).
    exists (exp_box a'), s2. split; [|split; auto using sealcomp].
    apply (sc_redm_lift (fun x => exp_box x)); [|exact Hm].
    intros; apply red_box_1; auto.
  - (* red_box_ref *)
    intros v1 l s1 Hw Hv Hl e s Hex Hwf Hst Hsc.
    apply sc_inv_box in Hsc. destruct Hsc as (a & -> & Ha).
    pose proof (sealcomp_value_back _ _ Ha Hv) as Hva.
    exists (exp_ref l), (LabelMapImpl.add l a s). split; [|split].
    + apply sc_one. apply red_box_ref; auto.
      rewrite (sealcomp_store_fresh _ _ Hst); auto.
    + constructor.
    + apply sealcomp_store_add; auto.
  - (* red_unbox_1 *)
    intros e1 e1' s1 s1' Hr IH e s Hex Hwf Hst Hsc.
    apply sc_inv_unbox in Hsc. destruct Hsc as (a & -> & Ha).
    apply sc_expr_inv_unbox in Hex.
    destruct (IH a s Hex Hwf Hst Ha) as (a' & s2 & Hm & Hc & Hs2).
    exists (exp_unbox a'), s2. split; [|split; auto using sealcomp].
    apply (sc_redm_lift (fun x => exp_unbox x)); [|exact Hm].
    intros; apply red_unbox_1; auto.
  - (* red_unbox_ref *)
    intros l v1 s1 Hw Hv Hm e s Hex Hwf Hst Hsc.
    apply sc_inv_unbox in Hsc. destruct Hsc as (a & -> & Ha).
    apply sc_inv_ref in Ha. subst.
    destruct (proj2 Hst _ _ Hm) as (v & Hmv & Hcv).
    exists v, s. split; [|split; auto].
    apply sc_one. eapply red_unbox_ref; eauto.
  - (* red_unbox_sealed_ref *)
    intros l v1 s1 Hw Hv Hm e s Hex Hwf Hst Hsc.
    apply sc_inv_unbox in Hsc. destruct Hsc as (a & -> & Ha).
    destruct (proj2 Hst _ _ Hm) as (v & Hmv & Hcv).
    apply sc_inv_seal in Ha. destruct Ha as [(a0 & -> & Ha0) | Ha].
    + apply sc_inv_ref in Ha0. subst.
      exists (exp_seal v), s. split; [|split; auto using sealcomp].
      apply sc_one. eapply red_unbox_sealed_ref; eauto.
    + apply sc_inv_ref in Ha. subst.
      exists v, s. split; [|split; auto using sealcomp].
      apply sc_one. eapply red_unbox_ref; eauto.
  - (* red_set_box_1 *)
    intros e1 s1 e1' s1' e2 He2 Hr IH e s Hex Hwf Hst Hsc.
    apply sc_inv_set_box in Hsc. destruct Hsc as (a & b & -> & Ha & Hb).
    apply sc_expr_inv_set_box in Hex. destruct Hex as [Hxa Hxb].
    destruct (IH a s Hxa Hwf Hst Ha) as (a' & s2 & Hm & Hc & Hs2).
    exists (exp_set_box a' b), s2. split; [|split; auto using sealcomp].
    apply (sc_redm_lift (fun x => exp_set_box x b)); [|exact Hm].
    intros; apply red_set_box_1; auto.
  - (* red_set_box_2 *)
    intros v1 e2 s2 e2' s2' Hv Hr IH e s Hex Hwf Hst Hsc.
    apply sc_inv_set_box in Hsc. destruct Hsc as (a & b & -> & Ha & Hb).
    apply sc_expr_inv_set_box in Hex. destruct Hex as [Hxa Hxb].
    pose proof (sealcomp_value_back _ _ Ha Hv) as Hva.
    destruct (IH b s Hxb Hwf Hst Hb) as (b' & s3 & Hm & Hc & Hs3).
    exists (exp_set_box a b'), s3. split; [|split; auto using sealcomp].
    apply (sc_redm_lift (fun x => exp_set_box a x)); [|exact Hm].
    intros; apply red_set_box_2; auto.
  - (* red_set_box_ref *)
    intros l v1 v2 s1 Hw Hv1 Hv2 Hm e s Hex Hwf Hst Hsc.
    apply sc_inv_set_box in Hsc. destruct Hsc as (a & b & -> & Ha & Hb).
    apply sc_inv_ref in Ha. subst.
    pose proof (sealcomp_value_back _ _ Hb Hv2) as Hvb.
    destruct (proj2 Hst _ _ Hm) as (v & Hmv & Hcv).
    exists v, (LabelMapImpl.add l b s). split; [|split; auto].
    + apply sc_one. eapply red_set_box_ref; eauto.
    + apply sealcomp_store_add; auto.
  - (* red_seal_1 *)
    intros e1 s1 e1' s1' Hr IH e s Hex Hwf Hst Hsc.
    apply sc_inv_seal in Hsc. destruct Hsc as [(a & -> & Ha) | Ha].
    + apply sc_expr_inv_seal in Hex.
      destruct (IH a s Hex Hwf Hst Ha) as (a' & s2 & Hm & Hc & Hs2).
      exists (exp_seal a'), s2. split; [|split; auto using sealcomp].
      apply (sc_redm_lift (fun x => exp_seal x)); [|exact Hm].
      intros; apply red_seal_1; auto.
    + destruct (IH e s Hex Hwf Hst Ha) as (a' & s2 & Hm & Hc & Hs2).
      exists a', s2. split; [exact Hm|split; auto using sealcomp].
  - (* red_seal_abs *)
    intros T e1 s1 Hw Hx e s Hex Hwf Hst Hsc.
    apply sc_inv_seal in Hsc. destruct Hsc as [(a & -> & Ha) | Ha].
    + pose proof (sealcomp_expr_back _ _ Ha Hx) as Hxa.
      apply sc_inv_abs in Ha. destruct Ha as (a1 & -> & Ha).
      exists (exp_abs T a1), s. split; [|split; auto using sealcomp].
      apply sc_one. apply red_seal_abs; auto.
    + exists e, s. split; auto. apply redm_eq; reflexivity.
  - (* red_seal_tabs *)
    intros T e1 s1 Hw Hx e s Hex Hwf Hst Hsc.
    apply sc_inv_seal in Hsc. destruct Hsc as [(a & -> & Ha) | Ha].
    + pose proof (sealcomp_expr_back _ _ Ha Hx) as Hxa.
      apply sc_inv_tabs in Ha. destruct Ha as (a1 & -> & Ha).
      exists (exp_tabs T a1), s. split; [|split; auto using sealcomp].
      apply sc_one. apply red_seal_tabs; auto.
    + exists e, s. split; auto. apply redm_eq; reflexivity.
  - (* red_seal_sealed_ref *)
    intros l s1 Hw e s Hex Hwf Hst Hsc.
    apply sc_seal2_ref in Hsc. destruct Hsc as [-> | Hsc].
    + exists (exp_seal (exp_ref l)), s. split; [|split; auto using sealcomp].
      apply sc_one. apply red_seal_sealed_ref; auto.
    + exists e, s. split; auto. apply redm_eq; reflexivity.
  - (* red_seal_sealed_record *)
    intros r s1 Hw Hvr e s Hex Hwf Hst Hsc.
    apply sc_seal2_record in Hsc. destruct Hsc as [(r0 & -> & Hr0) | Hsc].
    + exists (exp_seal (exp_record r0)), s. split; [|split; auto using sealcomp].
      apply sc_one. apply red_seal_sealed_record; auto.
      eapply sealcomp_rec_value_back; eauto.
    + exists e, s. split; auto. apply redm_eq; reflexivity.
  - (* red_record *)
    intros r1 s1 r1' s1' Hr IH e s Hex Hwf Hst Hsc.
    apply sc_inv_record in Hsc. destruct Hsc as (r0 & -> & Hr0).
    apply sc_expr_inv_record in Hex.
    destruct (IH r0 s Hex Hwf Hst Hr0) as (r0' & s2 & Hm & Hc & Hs2).
    exists (exp_record r0'), s2. split; [|split; auto using sealcomp].
    apply sc_redr_redm; auto.
  - (* red_record_read_1 *)
    intros a e1 e1' s1 s1' Hr IH e s Hex Hwf Hst Hsc.
    apply sc_inv_record_read in Hsc. destruct Hsc as (b & -> & Hb).
    apply sc_expr_inv_record_read in Hex.
    destruct (IH b s Hex Hwf Hst Hb) as (b' & s2 & Hm & Hc & Hs2).
    exists (exp_record_read b' a), s2. split; [|split; auto using sealcomp].
    apply (sc_redm_lift (fun x => exp_record_read x a)); [|exact Hm].
    intros; apply red_record_read_1; auto.
  - (* red_record_read_ref *)
    intros r a l v1 s1 Hw Hvr Hl Hv Hm e s Hex Hwf Hst Hsc.
    apply sc_inv_record_read in Hsc. destruct Hsc as (b & -> & Hb).
    apply sc_inv_record in Hb. destruct Hb as (r0 & -> & Hr0).
    destruct (proj2 Hst _ _ Hm) as (v & Hmv & Hcv).
    exists v, s. split; [|split; auto].
    apply sc_one. eapply red_record_read_ref; eauto.
    + eapply sealcomp_rec_value_back; eauto.
    + rewrite (sealcomp_rec_lookup _ _ _ Hr0); auto.
  - (* red_sealed_record_read_ref *)
    intros r a l v1 s1 Hw Hvr Hl Hv Hm e s Hex Hwf Hst Hsc.
    apply sc_inv_record_read in Hsc. destruct Hsc as (b & -> & Hb).
    destruct (proj2 Hst _ _ Hm) as (v & Hmv & Hcv).
    apply sc_inv_seal in Hb. destruct Hb as [(b0 & -> & Hb0) | Hb].
    + apply sc_inv_record in Hb0. destruct Hb0 as (r0 & -> & Hr0).
      exists (exp_seal v), s. split; [|split; auto using sealcomp].
      apply sc_one. eapply red_sealed_record_read_ref; eauto.
      * eapply sealcomp_rec_value_back; eauto.
      * rewrite (sealcomp_rec_lookup _ _ _ Hr0); auto.
    + apply sc_inv_record in Hb. destruct Hb as (r0 & -> & Hr0).
      exists v, s. split; [|split; auto using sealcomp].
      apply sc_one. eapply red_record_read_ref; eauto.
      * eapply sealcomp_rec_value_back; eauto.
      * rewrite (sealcomp_rec_lookup _ _ _ Hr0); auto.
  - (* red_record_write_1 *)
    intros a e1 s1 e1' s1' e2 He2 Hr IH e s Hex Hwf Hst Hsc.
    apply sc_inv_record_write in Hsc. destruct Hsc as (b & c & -> & Hb & Hc).
    apply sc_expr_inv_record_write in Hex. destruct Hex as [Hxb Hxc].
    destruct (IH b s Hxb Hwf Hst Hb) as (b' & s2 & Hm & Hc' & Hs2).
    exists (exp_record_write b' a c), s2. split; [|split; auto using sealcomp].
    apply (sc_redm_lift (fun x => exp_record_write x a c)); [|exact Hm].
    intros; apply red_record_write_1; auto.
  - (* red_record_write_2 *)
    intros a v1 e2 s2 e2' s2' Hv Hr IH e s Hex Hwf Hst Hsc.
    apply sc_inv_record_write in Hsc. destruct Hsc as (b & c & -> & Hb & Hc).
    apply sc_expr_inv_record_write in Hex. destruct Hex as [Hxb Hxc].
    pose proof (sealcomp_value_back _ _ Hb Hv) as Hvb.
    destruct (IH c s Hxc Hwf Hst Hc) as (c' & s3 & Hm & Hc' & Hs3).
    exists (exp_record_write b a c'), s3. split; [|split; auto using sealcomp].
    apply (sc_redm_lift (fun x => exp_record_write b a x)); [|exact Hm].
    intros; apply red_record_write_2; auto.
  - (* red_record_write_ref *)
    intros a l r v1 v2 s1 Hw Hvr Hl Hv1 Hv2 Hm e s Hex Hwf Hst Hsc.
    apply sc_inv_record_write in Hsc. destruct Hsc as (b & c & -> & Hb & Hc).
    apply sc_inv_record in Hb. destruct Hb as (r0 & -> & Hr0).
    pose proof (sealcomp_value_back _ _ Hc Hv2) as Hvc.
    destruct (proj2 Hst _ _ Hm) as (v & Hmv & Hcv).
    exists v, (LabelMapImpl.add l c s). split; [|split; auto].
    + apply sc_one. eapply red_record_write_ref; eauto.
      * eapply sealcomp_rec_value_back; eauto.
      * rewrite (sealcomp_rec_lookup _ _ _ Hr0); auto.
    + apply sealcomp_store_add; auto.
  - (* red_record_exp_1 *)
    intros a e1 s1 e1' s1' r1 Hrc Hr IH r0 s Hrx Hwf Hst Hsc.
    apply sc_inv_rec_exp in Hsc. destruct Hsc as (b & r0' & -> & Hb & Hr0).
    apply sc_rc_inv_exp in Hrx. destruct Hrx as [Hxb Hrx].
    destruct (IH b s Hxb Hwf Hst Hb) as (b' & s2 & Hm & Hc & Hs2).
    exists (rec_exp a b' r0'), s2. split; [|split; auto using sealcomp_rec_comp].
    apply sc_redr_exp; auto.
  - (* red_record_exp_2 *)
    intros a v r1 s1 l Hw Hrc Hv Hl r0 s Hrx Hwf Hst Hsc.
    apply sc_inv_rec_exp in Hsc. destruct Hsc as (b & r0' & -> & Hb & Hr0).
    apply sc_rc_inv_exp in Hrx. destruct Hrx as [Hxb Hrx].
    pose proof (sealcomp_value_back _ _ Hb Hv) as Hvb.
    exists (rec_ref a l r0'), (LabelMapImpl.add l b s). split; [|split].
    + eapply sc_redr_step; [|apply sc_redr_eq; reflexivity].
      apply red_record_exp_2; auto.
      rewrite (sealcomp_store_fresh _ _ Hst); auto.
    + constructor; auto.
    + apply sealcomp_store_add; auto.
  - (* red_record_ref *)
    intros a l r1 s1 r1' s1' Hr IH r0 s Hrx Hwf Hst Hsc.
    apply sc_inv_rec_ref in Hsc. destruct Hsc as (r0' & -> & Hr0).
    apply sc_rc_inv_ref in Hrx.
    destruct (IH r0' s Hrx Hwf Hst Hr0) as (r2 & s2 & Hm & Hc & Hs2).
    exists (rec_ref a l r2), s2. split; [|split; auto using sealcomp_rec_comp].
    apply (sc_redr_lift (fun x => rec_ref a l x)); [|exact Hm].
    intros; apply red_record_ref; auto.
Qed.

Lemma sc_sim : forall f ns f1 ns1 e s,
  red f ns f1 ns1 -> expr e -> well_formed_store s -> sealcomp_store s ns ->
  sealcomp e f ->
  exists e1 s1, redm e s e1 s1 /\ sealcomp e1 f1 /\ sealcomp_store s1 ns1.
Proof. intros. eapply (proj1 sc_sim_aux); eauto. Qed.


(** ---- equations for nf / merge (avoid simpl, it unfolds the fixpoints) ---- *)
Lemma sb_nf_top : normal_form_typing typ_top = typ_top. Proof. reflexivity. Qed.
Lemma sb_nf_bvar : forall J, normal_form_typing (typ_bvar J) = typ_bvar J. Proof. reflexivity. Qed.
Lemma sb_nf_fvar : forall X, normal_form_typing (typ_fvar X) = typ_fvar X. Proof. reflexivity. Qed.
Lemma sb_nf_arrow : forall A B, normal_form_typing (typ_arrow A B) = typ_arrow (normal_form_typing A) (normal_form_typing B). Proof. reflexivity. Qed.
Lemma sb_nf_all : forall A B, normal_form_typing (typ_all A B) = typ_all (normal_form_typing A) (normal_form_typing B). Proof. reflexivity. Qed.
Lemma sb_nf_box : forall A, normal_form_typing (typ_box A) = typ_box (normal_form_typing A). Proof. reflexivity. Qed.
Lemma sb_nf_int : forall A B, normal_form_typing (typ_int A B) = typ_int (normal_form_typing A) (normal_form_typing B). Proof. reflexivity. Qed.
Lemma sb_nf_record : forall a A, normal_form_typing (typ_record a A) = typ_record a (normal_form_typing A). Proof. reflexivity. Qed.
Lemma sb_nf_mut : forall m A, normal_form_typing (typ_mut m A) = merge_mutability (normal_form_typing A) m. Proof. reflexivity. Qed.

Lemma sb_mg_top : forall m, merge_mutability typ_top m = typ_top. Proof. reflexivity. Qed.
Lemma sb_mg_bvar : forall m J, merge_mutability (typ_bvar J) m = typ_mut m (typ_bvar J). Proof. reflexivity. Qed.
Lemma sb_mg_fvar : forall m X, merge_mutability (typ_fvar X) m = typ_mut m (typ_fvar X). Proof. reflexivity. Qed.
Lemma sb_mg_arrow : forall m A B, merge_mutability (typ_arrow A B) m = typ_arrow A B. Proof. reflexivity. Qed.
Lemma sb_mg_all : forall m A B, merge_mutability (typ_all A B) m = typ_all A B. Proof. reflexivity. Qed.
Lemma sb_mg_box : forall m A, merge_mutability (typ_box A) m = typ_mut m (typ_box A). Proof. reflexivity. Qed.
Lemma sb_mg_mut : forall m m' A, merge_mutability (typ_mut m' A) m = typ_mut m' A. Proof. reflexivity. Qed.
Lemma sb_mg_int : forall m A B, merge_mutability (typ_int A B) m = typ_int (merge_mutability A m) (merge_mutability B m). Proof. reflexivity. Qed.
Lemma sb_mg_record : forall m a A, merge_mutability (typ_record a A) m = typ_mut m (typ_record a A). Proof. reflexivity. Qed.

Lemma sb_op_top : forall k U, open_tt_rec k U typ_top = typ_top. Proof. reflexivity. Qed.
Lemma sb_op_bvar : forall k U J, open_tt_rec k U (typ_bvar J) = if k == J then U else typ_bvar J. Proof. reflexivity. Qed.
Lemma sb_op_fvar : forall k U X, open_tt_rec k U (typ_fvar X) = typ_fvar X. Proof. reflexivity. Qed.
Lemma sb_op_arrow : forall k U A B, open_tt_rec k U (typ_arrow A B) = typ_arrow (open_tt_rec k U A) (open_tt_rec k U B). Proof. reflexivity. Qed.
Lemma sb_op_all : forall k U A B, open_tt_rec k U (typ_all A B) = typ_all (open_tt_rec k U A) (open_tt_rec (S k) U B). Proof. reflexivity. Qed.
Lemma sb_op_box : forall k U A, open_tt_rec k U (typ_box A) = typ_box (open_tt_rec k U A). Proof. reflexivity. Qed.
Lemma sb_op_mut : forall k U m A, open_tt_rec k U (typ_mut m A) = typ_mut m (open_tt_rec k U A). Proof. reflexivity. Qed.
Lemma sb_op_int : forall k U A B, open_tt_rec k U (typ_int A B) = typ_int (open_tt_rec k U A) (open_tt_rec k U B). Proof. reflexivity. Qed.
Lemma sb_op_record : forall k U a A, open_tt_rec k U (typ_record a A) = typ_record a (open_tt_rec k U A). Proof. reflexivity. Qed.

Lemma sb_st_top : forall Z U, subst_tt Z U typ_top = typ_top. Proof. reflexivity. Qed.
Lemma sb_st_bvar : forall Z U J, subst_tt Z U (typ_bvar J) = typ_bvar J. Proof. reflexivity. Qed.
Lemma sb_st_fvar : forall Z U X, subst_tt Z U (typ_fvar X) = if X == Z then U else typ_fvar X. Proof. reflexivity. Qed.
Lemma sb_st_arrow : forall Z U A B, subst_tt Z U (typ_arrow A B) = typ_arrow (subst_tt Z U A) (subst_tt Z U B). Proof. reflexivity. Qed.
Lemma sb_st_all : forall Z U A B, subst_tt Z U (typ_all A B) = typ_all (subst_tt Z U A) (subst_tt Z U B). Proof. reflexivity. Qed.
Lemma sb_st_box : forall Z U A, subst_tt Z U (typ_box A) = typ_box (subst_tt Z U A). Proof. reflexivity. Qed.
Lemma sb_st_mut : forall Z U m A, subst_tt Z U (typ_mut m A) = typ_mut m (subst_tt Z U A). Proof. reflexivity. Qed.
Lemma sb_st_int : forall Z U A B, subst_tt Z U (typ_int A B) = typ_int (subst_tt Z U A) (subst_tt Z U B). Proof. reflexivity. Qed.
Lemma sb_st_record : forall Z U a A, subst_tt Z U (typ_record a A) = typ_record a (subst_tt Z U A). Proof. reflexivity. Qed.

Create HintDb sb_nfdb.
#[global] Hint Rewrite sb_nf_top sb_nf_bvar sb_nf_fvar sb_nf_arrow sb_nf_all sb_nf_box sb_nf_int sb_nf_record sb_nf_mut
  sb_mg_top sb_mg_bvar sb_mg_fvar sb_mg_arrow sb_mg_all sb_mg_box sb_mg_mut sb_mg_int sb_mg_record
  sb_op_top sb_op_fvar sb_op_arrow sb_op_all sb_op_box sb_op_mut sb_op_int sb_op_record
  sb_st_top sb_st_bvar sb_st_arrow sb_st_all sb_st_box sb_st_mut sb_st_int sb_st_record : sb_nfdb.

Ltac sb_rw := autorewrite with sb_nfdb.
Ltac sb_rw_in H := autorewrite with sb_nfdb in H.
Lemma sb_merge_idem : forall A m m', merge_mutability (merge_mutability A m) m' = merge_mutability A m.
Proof.
  induction A; intros; sb_rw; try reflexivity;
  try (rewrite IHA1, IHA2; reflexivity).
Qed.

Lemma sb_nf_merge : forall A m,
  normal_form_typing (merge_mutability A m) = merge_mutability (normal_form_typing A) m.
Proof.
  induction A; intros; sb_rw; try reflexivity;
  try (rewrite IHA1, IHA2; reflexivity).
  - rewrite sb_merge_idem. reflexivity.
Qed.

Lemma sb_nf_idem : forall T,
  normal_form_typing (normal_form_typing T) = normal_form_typing T.
Proof.
  induction T; sb_rw; try reflexivity;
  try (rewrite IHT1, IHT2; reflexivity);
  try (rewrite IHT; reflexivity).
  - rewrite sb_nf_merge, IHT. reflexivity.
Qed.

Lemma sb_open_merge : forall A m k X,
  open_tt_rec k (typ_fvar X) (merge_mutability A m) =
  merge_mutability (open_tt_rec k (typ_fvar X) A) m.
Proof.
  induction A; intros; sb_rw; try reflexivity;
  try (rewrite IHA1, IHA2; reflexivity).
  - rewrite sb_op_bvar. destruct (k == n); sb_rw; reflexivity.
Qed.

Lemma sb_nf_open_tt_var : forall T X k,
  normal_form_typing (open_tt_rec k (typ_fvar X) T) =
  open_tt_rec k (typ_fvar X) (normal_form_typing T).
Proof.
  induction T; intros; sb_rw; try reflexivity;
  try (rewrite IHT1, IHT2; reflexivity);
  try (rewrite IHT; reflexivity).
  - rewrite sb_op_bvar. destruct (k == n); sb_rw; reflexivity.
  - rewrite sb_open_merge, IHT. reflexivity.
Qed.

Lemma sb_nm_merge : forall A m, nm (merge_mutability A m).
Proof.
  induction A; intros; sb_rw; cbn [nm]; auto.
Qed.

Lemma sb_nm_nf : forall T, nm (normal_form_typing T) <-> nm T.
Proof.
  induction T; sb_rw; cbn [nm]; try tauto.
  - split; intros _; apply sb_nm_merge || exact I.
Qed.

(** ---- wf lemmas ---- *)
Lemma wf_env_uniq : forall E, wf_env E -> uniq E.
Proof.
  induction 1.
  - apply uniq_nil.
  - apply uniq_push; auto.
  - apply uniq_push; auto.
Qed.

Lemma wf_typ_type : forall E T, wf_typ E T -> type T.
Proof.
  induction 1; eauto using type.
Qed.

Lemma wf_typ_weakening : forall G E F T,
  wf_typ (G ++ E) T -> uniq (G ++ F ++ E) -> wf_typ (G ++ F ++ E) T.
Proof.
  intros G E F T H.
  remember (G ++ E) as E0 eqn:HE.
  generalize dependent G.
  induction H; intros G HE Hu; subst.
  - apply wf_typ_top.
  - eapply wf_typ_var. apply binds_weaken. eassumption.
  - apply wf_typ_arrow; auto.
  - apply wf_typ_all with (L := L `union` dom (G ++ F ++ E)); auto.
    intros X Hx.
    rewrite_env ((X ~ bind_sub T1 ++ G) ++ F ++ E).
    apply H1; auto. simpl_env. apply uniq_push; auto.
  - apply wf_typ_box; auto.
  - apply wf_typ_readonly; auto.
  - apply wf_typ_intersect; auto.
  - apply wf_typ_record; auto.
Qed.

Lemma sb_binds_remove_typ : forall F E x U X U0,
  binds X (bind_sub U0) (F ++ x ~ bind_typ U ++ E) -> binds X (bind_sub U0) (F ++ E).
Proof.
  intros F E x U X U0 H.
  apply binds_app_1 in H as [H | H].
  - apply binds_app_2; auto.
  - apply binds_app_3.
    apply binds_cons_iff in H as [[_ H] | H]; [discriminate | auto].
Qed.

Lemma wf_typ_strengthen_typ : forall F E x U T,
  wf_typ (F ++ x ~ bind_typ U ++ E) T -> wf_typ (F ++ E) T.
Proof.
  intros F E x U T H.
  remember (F ++ x ~ bind_typ U ++ E) as E0 eqn:HE.
  generalize dependent F.
  induction H; intros F HE; subst.
  - apply wf_typ_top.
  - eapply wf_typ_var. eapply sb_binds_remove_typ; eauto.
  - apply wf_typ_arrow; auto.
  - apply wf_typ_all with L; auto.
    intros X Hx.
    rewrite_env ((X ~ bind_sub T1 ++ F) ++ E).
    apply H1; auto.
  - apply wf_typ_box; auto.
  - apply wf_typ_readonly; auto.
  - apply wf_typ_intersect; auto.
  - apply wf_typ_record; auto.
Qed.
Lemma sb_notin_remove : forall (F E : env) x (b : binding) X,
  X `notin` dom (F ++ x ~ b ++ E) -> X `notin` dom (F ++ E).
Proof.
  intros. rewrite dom_app in *. rewrite dom_app in *. fsetdec.
Qed.

Lemma wf_env_strengthen_typ : forall F E x U,
  wf_env (F ++ x ~ bind_typ U ++ E) -> wf_env (F ++ E).
Proof.
  induction F as [|[y b] F IHF]; intros E x U H.
  - simpl_env in *. inversion H; subst; auto.
  - rewrite_env (y ~ b ++ (F ++ x ~ bind_typ U ++ E)) in H.
    rewrite_env (y ~ b ++ (F ++ E)).
    inversion H; subst; change ((x, bind_typ U) :: E) with (x ~ bind_typ U ++ E) in *; constructor; eauto using wf_typ_strengthen_typ, sb_notin_remove.
Qed.

Lemma sb_notin_map : forall (F E : env) x (b : binding) X f,
  X `notin` dom (F ++ x ~ b ++ E) -> X `notin` dom (map f F ++ E).
Proof.
  intros F E x b X f H. rewrite dom_app in H. rewrite dom_app in H. rewrite dom_app. rewrite dom_map. fsetdec.
Qed.

Lemma wf_typ_subst_tb : forall F Q E Z P T,
  wf_typ (F ++ Z ~ bind_sub Q ++ E) T -> wf_typ E P ->
  uniq (map (subst_tb Z P) F ++ E) ->
  wf_typ (map (subst_tb Z P) F ++ E) (subst_tt Z P T).
Proof.
  intros F Q E Z P T H HP.
  remember (F ++ Z ~ bind_sub Q ++ E) as G eqn:HG.
  generalize dependent F.
  induction H; intros F HG Hu; subst; sb_rw.
  - apply wf_typ_top.
  - rewrite sb_st_fvar. destruct (X == Z).
    + subst.
      pose proof (wf_typ_weakening empty E (map (subst_tb Z P) F) P) as Hw.
      simpl_env in Hw. apply Hw; auto.
    + apply binds_app_1 in H as [H | H].
      * eapply wf_typ_var. apply binds_app_2. exact (binds_map_2 _ _ (subst_tb Z P) _ _ _ H).
      * eapply wf_typ_var. apply binds_app_3.
        apply binds_cons_iff in H as [[? _] | H]; [congruence | exact H].
  - apply wf_typ_arrow; auto.
  - apply wf_typ_all with (L := L `union` {{Z}} `union` dom (map (subst_tb Z P) F ++ E)).
    + auto.
    + intros X Hx.
      rewrite (subst_tt_open_tt_var Z X T2 P) by (first [ eapply wf_typ_type; eassumption | fsetdec ]).
      assert (Hn : X `notin` L) by fsetdec.
      pose proof (H1 X Hn (X ~ bind_sub T1 ++ F)) as H2.
      rewrite_env ((X ~ bind_sub T1 ++ F) ++ Z ~ bind_sub Q ++ E) in H2.
      assert (Hu' : uniq (map (subst_tb Z P) (X ~ bind_sub T1 ++ F) ++ E)).
      { simpl_env. apply uniq_push; auto. }
      specialize (H2 eq_refl Hu'). simpl_env in H2. exact H2.
  - apply wf_typ_box; auto.
  - apply wf_typ_readonly; auto.
  - apply wf_typ_intersect; auto.
  - apply wf_typ_record; auto.
Qed.

Lemma wf_env_subst_tb : forall F Q E Z P,
  wf_env (F ++ Z ~ bind_sub Q ++ E) -> wf_typ E P ->
  wf_env (map (subst_tb Z P) F ++ E).
Proof.
  induction F as [|[y b] F IHF]; intros Q E Z P H HP.
  - simpl_env in *. inversion H; auto.
  - rewrite_env (y ~ b ++ (F ++ Z ~ bind_sub Q ++ E)) in H.
    rewrite_env (y ~ subst_tb Z P b ++ (map (subst_tb Z P) F ++ E)).
    destruct b as [T | T]; inversion H; subst;
    change (subst_tb Z P (bind_sub T)) with (bind_sub (subst_tt Z P T)) in *;
    change (subst_tb Z P (bind_typ T)) with (bind_typ (subst_tt Z P T)) in *;
    (change ((Z, bind_sub Q) :: E) with (Z ~ bind_sub Q ++ E) in * );
    pose proof (IHF _ _ _ _ ltac:(eassumption) HP) as IH;
    [apply wf_env_sub | apply wf_env_typ]; auto;
    try (eapply wf_typ_subst_tb; eauto using wf_env_uniq);
    eapply sb_notin_map; eauto.
Qed.

(** narrowing of wf *)
Lemma sb_binds_narrow : forall F Z Q P E X U,
  binds X (bind_sub U) (F ++ Z ~ bind_sub Q ++ E) ->
  exists U', binds X (bind_sub U') (F ++ Z ~ bind_sub P ++ E).
Proof.
  intros F Z Q P E X U H.
  apply binds_app_1 in H as [H | H].
  - exists U. apply binds_app_2; auto.
  - apply binds_cons_iff in H as [[H1 H2] | H].
    + subst. exists P. apply binds_app_3. apply binds_cons_iff. left. auto.
    + exists U. apply binds_app_3. apply binds_cons_iff. right. auto.
Qed.

Lemma sb_wf_typ_narrow : forall F Q P E Z T,
  wf_typ (F ++ Z ~ bind_sub Q ++ E) T -> wf_typ (F ++ Z ~ bind_sub P ++ E) T.
Proof.
  intros F Q P E Z T H.
  remember (F ++ Z ~ bind_sub Q ++ E) as G eqn:HG.
  generalize dependent F.
  induction H; intros F HG; subst.
  - apply wf_typ_top.
  - destruct (sb_binds_narrow F Z Q P E X U H) as [U' HU'].
    eapply wf_typ_var; eauto.
  - apply wf_typ_arrow; auto.
  - apply wf_typ_all with L; auto.
    intros X Hx.
    rewrite_env ((X ~ bind_sub T1 ++ F) ++ Z ~ bind_sub P ++ E).
    apply H1; auto.
  - apply wf_typ_box; auto.
  - apply wf_typ_readonly; auto.
  - apply wf_typ_intersect; auto.
  - apply wf_typ_record; auto.
Qed.

Lemma sb_notin_replace : forall (F E : env) x (b b' : binding) X,
  X `notin` dom (F ++ x ~ b ++ E) -> X `notin` dom (F ++ x ~ b' ++ E).
Proof.
  intros F E x b b' X H. repeat rewrite dom_app in *. fsetdec.
Qed.

Lemma sb_wf_env_narrow : forall F Q P E Z,
  wf_env (F ++ Z ~ bind_sub Q ++ E) -> wf_typ E P ->
  wf_env (F ++ Z ~ bind_sub P ++ E).
Proof.
  induction F as [|[y b] F IHF]; intros Q P E Z H HP.
  - simpl_env in *. inversion H; subst. apply wf_env_sub; auto.
  - rewrite_env (y ~ b ++ (F ++ Z ~ bind_sub Q ++ E)) in H.
    rewrite_env (y ~ b ++ (F ++ Z ~ bind_sub P ++ E)).
    destruct b as [T | T]; inversion H; subst;
    change ((Z, bind_sub Q) :: E) with (Z ~ bind_sub Q ++ E) in *;
    [apply wf_env_sub | apply wf_env_typ]; eauto using sb_wf_typ_narrow, IHF, sb_notin_replace.
Qed.

(** ---- wf_sig ---- *)
Lemma wf_sig_wf_env : forall E R, wf_sig E R -> wf_env E.
Proof. induction 1; auto. Qed.

Lemma wf_sig_wf_typ : forall E R l T,
  wf_sig E R -> Signatures.binds l (bind_sig T) R -> wf_typ E T.
Proof.
  intros E R l T H. induction H; intros Hb.
  - apply Signatures.binds_nil_iff in Hb. contradiction.
  - apply Signatures.binds_cons_iff in Hb as [[_ Heq] | Hb].
    + injection Heq; intros; subst; auto.
    + auto.
Qed.

Lemma wf_sig_uniq : forall E R, wf_sig E R -> Signatures.uniq R.
Proof.
  induction 1.
  - apply Signatures.uniq_nil.
  - apply Signatures.uniq_push; auto.
Qed.

Lemma wf_sig_weakening : forall G E F R,
  wf_sig (G ++ E) R -> wf_env (G ++ F ++ E) -> wf_sig (G ++ F ++ E) R.
Proof.
  intros G E F R H Hw.
  remember (G ++ E) as E0 eqn:HE.
  induction H; subst.
  - apply wf_sig_empty; auto.
  - apply wf_sig_typ; auto.
    apply wf_typ_weakening; auto using wf_env_uniq.
Qed.

Lemma wf_sig_strengthen_typ : forall F E x U R,
  wf_sig (F ++ x ~ bind_typ U ++ E) R -> wf_sig (F ++ E) R.
Proof.
  intros F E x U R H.
  remember (F ++ x ~ bind_typ U ++ E) as E0 eqn:HE.
  induction H; subst.
  - apply wf_sig_empty. eapply wf_env_strengthen_typ; eauto.
  - apply wf_sig_typ; auto.
    eapply wf_typ_strengthen_typ; eauto.
Qed.

(** ---- sub_regular and sub_refl ---- *)
Lemma sub_regular : forall E S T,
  sub E S T -> wf_env E /\ wf_typ E S /\ wf_typ E T.
Proof.
  induction 1.
  - repeat split; auto using wf_typ_top.
  - repeat split; auto.
  - destruct IHsub as [? [? ?]]. repeat split; auto. eapply wf_typ_var; eauto.
  - destruct IHsub1 as [W [A B]]. destruct IHsub2 as [_ [C D]].
    repeat split; auto using wf_typ_arrow.
  - destruct IHsub as [W [A B]].
    repeat split; auto.
    + apply wf_typ_all with L; auto.
      intros X Hx. destruct (H1 X Hx) as [_ [H2 _]].
      rewrite_env (empty ++ X ~ bind_sub S1 ++ E).
      apply sb_wf_typ_narrow with (Q := T1).
      simpl_env. auto.
    + apply wf_typ_all with L; auto.
      intros X Hx. destruct (H1 X Hx) as [_ [_ H2]]. auto.
  - destruct IHsub1 as [W [A B]]. repeat split; auto using wf_typ_box.
  - destruct IHsub as [W [A B]]. repeat split; auto using wf_typ_readonly.
  - destruct IHsub as [W [A B]]. repeat split; auto using wf_typ_readonly.
  - destruct IHsub1 as [W [A B]]. destruct IHsub2 as [_ [C D]]. repeat split; auto.
  - repeat split; auto using wf_typ_intersect.
  - repeat split; auto using wf_typ_intersect.
  - destruct IHsub1 as [W [A B]]. destruct IHsub2 as [_ [C D]].
    repeat split; auto using wf_typ_intersect.
  - destruct IHsub1 as [W [A B]]. repeat split; auto using wf_typ_record.
  - destruct IHsub as [W [A B]]. repeat split; auto using wf_typ_readonly, wf_typ_record.
  - destruct IHsub as [W _]. repeat split; auto.
Qed.

Lemma sub_refl : forall E T, wf_env E -> wf_typ E T -> sub E T T.
Proof.
  intros E T HE H. revert HE. induction H; intros HE.
  - apply sub_top; auto using wf_typ_top.
  - apply sub_refl_tvar; auto. eapply wf_typ_var; eauto.
  - apply sub_arrow; auto.
  - apply sub_all with (L := L `union` dom E); auto.
    intros X Hx. apply H1; [fsetdec |].
    apply wf_env_sub; auto.
  - apply sub_box; auto.
  - apply sub_readonly; auto.
  - apply sub_inter.
    + apply sub_inter_left; auto.
    + apply sub_inter_right; auto.
  - apply sub_record; auto.
Qed.

(** ---- nf lemmas needing wf ---- *)
Lemma sb_wf_merge : forall E A m, wf_typ E A -> wf_typ E (merge_mutability A m).
Proof.
  intros E A [] H. induction H; sb_rw.
  - apply wf_typ_top.
  - apply wf_typ_readonly. eapply wf_typ_var; eauto.
  - apply wf_typ_arrow; auto.
  - eapply wf_typ_all; eauto.
  - apply wf_typ_readonly. apply wf_typ_box; auto.
  - apply wf_typ_readonly; auto.
  - apply wf_typ_intersect; auto.
  - apply wf_typ_readonly. apply wf_typ_record; auto.
Qed.

Lemma sb_nf_wf : forall E T, wf_typ E T -> wf_typ E (normal_form_typing T).
Proof.
  intros E T H. induction H; sb_rw.
  - apply wf_typ_top.
  - eapply wf_typ_var; eauto.
  - apply wf_typ_arrow; auto.
  - apply wf_typ_all with L; auto.
    intros X Hx. specialize (H1 X Hx).
    unfold open_tt in *. rewrite sb_nf_open_tt_var in H1.
    rewrite_env (empty ++ X ~ bind_sub (normal_form_typing T1) ++ E).
    apply sb_wf_typ_narrow with (Q := T1).
    simpl_env. auto.
  - apply wf_typ_box; auto.
  - apply sb_wf_merge; auto.
  - apply wf_typ_intersect; auto.
  - apply wf_typ_record; auto.
Qed.

Lemma sb_sub_nf_equiv : forall E T,
  wf_env E -> wf_typ E T ->
  sub E T (normal_form_typing T) /\ sub E (normal_form_typing T) T.
Proof.
  intros E T HE H.
  pose proof (sb_nf_wf E T H) as Hn.
  split; apply sub_denormalize; auto; rewrite (sb_nf_idem T); apply sub_refl; auto.
Qed.

Lemma sb_sub_nf_compat : forall E S T,
  sub E S T -> sub E (normal_form_typing S) (normal_form_typing T).
Proof.
  intros E S T H.
  destruct (sub_regular _ _ _ H) as [W [HS HT]].
  destruct (sb_sub_nf_equiv E S W HS) as [_ A].
  destruct (sb_sub_nf_equiv E T W HT) as [B _].
  eapply sub_trans; [exact A |]. eapply sub_trans; [exact H | exact B].
Qed.


Lemma sb_sub_nm : forall E S T, sub E S T -> nm S -> nm T.
Proof.
  induction 1; intros Hn; cbn [nm] in *; try tauto.
  - apply sb_nm_nf. apply IHsub. apply sb_nm_nf. auto.
Qed.

(** ---- weakening / strengthening / narrowing ---- *)
Lemma sub_weakening : forall G E F S T,
  sub (G ++ E) S T -> wf_env (G ++ F ++ E) -> sub (G ++ F ++ E) S T.
Proof.
  intros G E F S T H.
  remember (G ++ E) as E0 eqn:HE.
  generalize dependent G.
  induction H; intros G HE Hw; subst.
  - apply sub_top; auto. apply wf_typ_weakening; auto using wf_env_uniq.
  - apply sub_refl_tvar; auto. apply wf_typ_weakening; auto using wf_env_uniq.
  - eapply sub_trans_tvar; [apply binds_weaken; eassumption | auto].
  - apply sub_arrow; auto.
  - pose proof (IHsub G eq_refl Hw) as IH0.
    destruct (sub_regular _ _ _ IH0) as [_ [HT1 _]].
    apply sub_all with (L := L `union` dom (G ++ F ++ E)); auto.
    intros X Hx.
    rewrite_env ((X ~ bind_sub T1 ++ G) ++ F ++ E).
    apply H1; auto.
    simpl_env. apply wf_env_sub; auto.
  - apply sub_box; auto.
  - apply sub_readonly; auto.
  - apply sub_readonly_mutable; auto.
  - eapply sub_trans; auto.
  - apply sub_inter_left; auto; apply wf_typ_weakening; auto using wf_env_uniq.
  - apply sub_inter_right; auto; apply wf_typ_weakening; auto using wf_env_uniq.
  - apply sub_inter; auto.
  - apply sub_record; auto.
  - apply sub_readonly_record; auto.
  - apply sub_denormalize; auto; apply wf_typ_weakening; auto using wf_env_uniq.
Qed.

Lemma sub_strengthen_typ : forall F E x U S T,
  sub (F ++ x ~ bind_typ U ++ E) S T -> sub (F ++ E) S T.
Proof.
  intros F E x U S T H.
  remember (F ++ x ~ bind_typ U ++ E) as E0 eqn:HE.
  generalize dependent F.
  induction H; intros F HE; subst.
  - apply sub_top; eauto using wf_env_strengthen_typ, wf_typ_strengthen_typ.
  - apply sub_refl_tvar; eauto using wf_env_strengthen_typ, wf_typ_strengthen_typ.
  - eapply sub_trans_tvar; [eapply sb_binds_remove_typ; eassumption | auto].
  - apply sub_arrow; auto.
  - apply sub_all with L; auto.
    intros X Hx.
    rewrite_env ((X ~ bind_sub T1 ++ F) ++ E).
    apply H1; auto.
  - apply sub_box; auto.
  - apply sub_readonly; auto.
  - apply sub_readonly_mutable; auto.
  - eapply sub_trans; auto.
  - apply sub_inter_left; eauto using wf_env_strengthen_typ, wf_typ_strengthen_typ.
  - apply sub_inter_right; eauto using wf_env_strengthen_typ, wf_typ_strengthen_typ.
  - apply sub_inter; auto.
  - apply sub_record; auto.
  - apply sub_readonly_record; auto.
  - apply sub_denormalize; eauto using wf_typ_strengthen_typ.
Qed.

Lemma sub_narrowing : forall F Q E Z P S T,
  sub (F ++ Z ~ bind_sub Q ++ E) S T -> sub E P Q ->
  sub (F ++ Z ~ bind_sub P ++ E) S T.
Proof.
  intros F Q E Z P S T H HPQ.
  destruct (sub_regular _ _ _ HPQ) as [HE [HP HQ]].
  remember (F ++ Z ~ bind_sub Q ++ E) as E0 eqn:HG.
  generalize dependent F.
  induction H; intros F HG; subst.
  - apply sub_top; eauto using sb_wf_env_narrow, sb_wf_typ_narrow.
  - apply sub_refl_tvar; eauto using sb_wf_env_narrow, sb_wf_typ_narrow.
  - apply binds_app_1 in H as [H | H].
    + eapply sub_trans_tvar; [apply binds_app_2; eassumption | auto].
    + apply binds_cons_iff in H as [[H1 H2] | H].
      * injection H2; intros; subst.
        eapply sub_trans_tvar.
        { apply binds_app_3. apply binds_cons_iff. left. split; [reflexivity | reflexivity]. }
        { eapply sub_trans.
          - pose proof (sub_weakening empty E (F ++ Z ~ bind_sub P) P Q HPQ) as Hw.
            simpl_env in Hw. apply Hw.
            destruct (sub_regular _ _ _ (IHsub F eq_refl)) as [Hwe _].
            simpl_env. auto.
          - auto. }
      * eapply sub_trans_tvar; [apply binds_app_3; apply binds_cons_iff; right; eassumption | auto].
  - apply sub_arrow; auto.
  - apply sub_all with L; auto.
    intros X Hx.
    rewrite_env ((X ~ bind_sub T1 ++ F) ++ Z ~ bind_sub P ++ E).
    apply H1; auto.
  - apply sub_box; auto.
  - apply sub_readonly; auto.
  - apply sub_readonly_mutable; auto.
  - eapply sub_trans; auto.
  - apply sub_inter_left; eauto using sb_wf_env_narrow, sb_wf_typ_narrow.
  - apply sub_inter_right; eauto using sb_wf_env_narrow, sb_wf_typ_narrow.
  - apply sub_inter; auto.
  - apply sub_record; auto.
  - apply sub_readonly_record; auto.
  - apply sub_denormalize; eauto using sb_wf_typ_narrow.
Qed.

(** ---- helpers for substitution ---- *)
Lemma sb_wf_env_mid : forall F E Z b,
  wf_env (F ++ Z ~ b ++ E) ->
  wf_env E /\ Z `notin` dom E /\ (forall Q, b = bind_sub Q -> wf_typ E Q).
Proof.
  induction F as [|[y b'] F IHF]; intros E Z b H.
  - simpl_env in H. inversion H; subst;
    (split; [assumption | split; [assumption | intros Q Hq; first [discriminate | (injection Hq; intros; subst; assumption)]]]).
  - rewrite_env (y ~ b' ++ (F ++ Z ~ b ++ E)) in H.
    inversion H; subst;
    change ((Z, b) :: E) with (Z ~ b ++ E) in *;
    eapply IHF; eauto.
Qed.

Lemma sb_binds_wf : forall E X U,
  wf_env E -> binds X (bind_sub U) E -> wf_typ E U.
Proof.
  intros E X U H. revert X U. induction H; intros Y V Hb.
  - apply binds_nil_iff in Hb. contradiction.
  - apply binds_cons_iff in Hb as [[_ Heq] | Hb].
    + assert (V = T) by (injection Heq; auto). subst V.
      rewrite_env (empty ++ X ~ bind_sub T ++ E). apply wf_typ_weakening; simpl_env; auto.
      apply uniq_push; auto using wf_env_uniq.
    + pose proof (IHwf_env _ _ Hb) as Hv.
      rewrite_env (empty ++ X ~ bind_sub T ++ E). apply wf_typ_weakening; simpl_env; auto.
      apply uniq_push; auto using wf_env_uniq.
  - apply binds_cons_iff in Hb as [[_ Heq] | Hb].
    + discriminate.
    + pose proof (IHwf_env _ _ Hb) as Hv.
      rewrite_env (empty ++ x ~ bind_typ T ++ E). apply wf_typ_weakening; simpl_env; auto.
      apply uniq_push; auto using wf_env_uniq.
Qed.

Lemma sb_fv_open : forall T k X, fv_tt T [<=] fv_tt (open_tt_rec k (typ_fvar X) T).
Proof.
  induction T; intros k X; sb_rw; cbn [fv_tt]; try fsetdec.
  - specialize (IHT1 k X). specialize (IHT2 k X). fsetdec.
  - specialize (IHT1 k X). specialize (IHT2 (S k) X). fsetdec.
  - specialize (IHT k X). fsetdec.
  - specialize (IHT k X). fsetdec.
  - specialize (IHT1 k X). specialize (IHT2 k X). fsetdec.
  - specialize (IHT k X). fsetdec.
Qed.

Lemma sb_wf_typ_fresh : forall E T Z,
  wf_typ E T -> Z `notin` dom E -> Z `notin` fv_tt T.
Proof.
  intros E T Z H. induction H; intros Hz; cbn [fv_tt].
  - fsetdec.
  - apply binds_In in H. fsetdec.
  - specialize (IHwf_typ1 Hz). specialize (IHwf_typ2 Hz). fsetdec.
  - pick fresh X for (L `union` {{Z}} `union` fv_tt T2).
    assert (Hn : Z `notin` dom (X ~ bind_sub T1 ++ E)).
    { rewrite dom_app. rewrite dom_one. fsetdec. }
    assert (HXL : X `notin` L) by fsetdec.
    specialize (H1 X HXL Hn).
    pose proof (sb_fv_open T2 0 X) as Hf.
    unfold open_tt in H1. specialize (IHwf_typ Hz). fsetdec.
  - auto.
  - auto.
  - specialize (IHwf_typ1 Hz). specialize (IHwf_typ2 Hz). fsetdec.
  - auto.
Qed.

Lemma sb_st_fvar_eq : forall Z U, subst_tt Z U (typ_fvar Z) = U.
Proof. intros. cbn [subst_tt]. destruct (Z == Z); [reflexivity | congruence]. Qed.
Lemma sb_st_fvar_ne : forall X Z U, X <> Z -> subst_tt Z U (typ_fvar X) = typ_fvar X.
Proof. intros. cbn [subst_tt]. destruct (X == Z); [congruence | reflexivity]. Qed.

Lemma sb_nf_merge_subst : forall A m Z P,
  normal_form_typing (subst_tt Z P (merge_mutability A m)) =
  merge_mutability (normal_form_typing (subst_tt Z P A)) m.
Proof.
  induction A as [| n | X | A1 IHA1 A2 IHA2 | A1 IHA1 A2 IHA2 | A IHA | m0 A IHA | A1 IHA1 A2 IHA2 | b A IHA]; intros; sb_rw; try reflexivity;
  try (rewrite IHA1, IHA2; reflexivity).
  - rewrite sb_merge_idem. reflexivity.
Qed.

Lemma sb_nf_subst_nf : forall S Z P,
  normal_form_typing (subst_tt Z P (normal_form_typing S)) =
  normal_form_typing (subst_tt Z P S).
Proof.
  induction S; intros; sb_rw; try reflexivity;
  try (rewrite IHS1, IHS2; reflexivity);
  try (rewrite IHS; reflexivity).
  - rewrite sb_nf_merge_subst. rewrite IHS. reflexivity.
Qed.

Lemma sb_wf_typ_subst2 : forall F Q E Z P T,
  wf_env (F ++ Z ~ bind_sub Q ++ E) -> wf_typ (F ++ Z ~ bind_sub Q ++ E) T ->
  wf_typ E P -> wf_typ (map (subst_tb Z P) F ++ E) (subst_tt Z P T).
Proof.
  intros. eapply wf_typ_subst_tb; eauto.
  apply wf_env_uniq. eapply wf_env_subst_tb; eauto.
Qed.

Lemma sub_subst : forall F Q E Z P S T,
  sub (F ++ Z ~ bind_sub Q ++ E) S T -> sub E P Q ->
  sub (map (subst_tb Z P) F ++ E) (subst_tt Z P S) (subst_tt Z P T).
Proof.
  intros F Q E Z P S T H HPQ.
  destruct (sub_regular _ _ _ HPQ) as [HE [HP HQ]].
  assert (HtP : type P) by (eapply wf_typ_type; eauto).
  remember (F ++ Z ~ bind_sub Q ++ E) as E0 eqn:HG.
  generalize dependent F.
  induction H; intros F HG; subst; sb_rw.
  - apply sub_top.
    + eapply wf_env_subst_tb; eauto.
    + eapply sb_wf_typ_subst2; eauto.
  - apply sub_refl.
    + eapply wf_env_subst_tb; eauto.
    + pose proof (sb_wf_typ_subst2 F Q E Z P (typ_fvar X) H H0 HP) as W. exact W.
  - destruct (sub_regular _ _ _ H0) as [Hw _].
    pose proof (IHsub F eq_refl) as IH.
    destruct (X == Z).
    + subst X. rewrite sb_st_fvar_eq.
      pose proof (binds_mid_eq _ _ _ _ _ _ H (wf_env_uniq _ Hw)) as Heq.
      assert (U = Q) by (injection Heq; auto). subst U.
      destruct (sb_wf_env_mid _ _ _ _ Hw) as [HwE [HZ _]].
      rewrite (subst_tt_fresh Z P Q) in IH
        by (eapply sb_wf_typ_fresh; eauto).
      eapply sub_trans; [| exact IH].
      pose proof (sub_weakening empty E (map (subst_tb Z P) F) P Q HPQ) as Hwk.
      apply Hwk. simpl_env. eapply wf_env_subst_tb; eauto.
    + rewrite sb_st_fvar_ne by assumption.
      apply binds_app_1 in H as [H | H].
      * eapply sub_trans_tvar; [| exact IH].
        apply binds_app_2. exact (binds_map_2 _ _ (subst_tb Z P) _ _ _ H).
      * apply binds_cons_iff in H as [[? _] | H]; [congruence |].
        destruct (sb_wf_env_mid _ _ _ _ Hw) as [HwE [HZ _]].
        assert (Hu : wf_typ E U) by (eapply sb_binds_wf; eauto).
        rewrite (subst_tt_fresh Z P U) in IH by (eapply sb_wf_typ_fresh; eauto).
        eapply sub_trans_tvar; [| exact IH].
        apply binds_app_3. exact H.
  - apply sub_arrow; auto.
  - apply sub_all with (L := L `union` {{Z}}); auto.
    intros X Hx.
    assert (Hn : X `notin` L) by fsetdec.
    assert (HnZ : X <> Z) by fsetdec.
    rewrite subst_tt_open_tt_var by assumption.
    rewrite subst_tt_open_tt_var by assumption.
    pose proof (H1 X Hn (X ~ bind_sub T1 ++ F)) as H2.
    rewrite_env ((X ~ bind_sub T1 ++ F) ++ Z ~ bind_sub Q ++ E) in H2.
    specialize (H2 eq_refl). simpl_env in H2. exact H2.
  - apply sub_box; auto.
  - apply sub_readonly; auto.
  - apply sub_readonly_mutable; auto.
  - eapply sub_trans; eauto.
  - apply sub_inter_left.
    + eapply wf_env_subst_tb; eauto.
    + eapply sb_wf_typ_subst2; eauto.
    + eapply sb_wf_typ_subst2; eauto.
  - apply sub_inter_right.
    + eapply wf_env_subst_tb; eauto.
    + eapply sb_wf_typ_subst2; eauto.
    + eapply sb_wf_typ_subst2; eauto.
  - apply sub_inter; auto.
  - apply sub_record; auto.
  - apply sub_readonly_record; auto.
  - destruct (sub_regular _ _ _ H1) as [Hw _].
    pose proof (IHsub F eq_refl) as IH.
    apply sub_denormalize.
    + eapply sb_wf_typ_subst2; eauto.
    + eapply sb_wf_typ_subst2; eauto.
    + apply sb_sub_nf_compat in IH.
      rewrite sb_nf_subst_nf in IH. rewrite sb_nf_subst_nf in IH. exact IH.
Qed.

(** ---- Normal forms (stub statements) ---- *)
Lemma nf_idem : forall T,
  normal_form_typing (normal_form_typing T) = normal_form_typing T.
Proof. exact sb_nf_idem. Qed.
Lemma nf_open_tt_var : forall T X k,
  normal_form_typing (open_tt_rec k (typ_fvar X) T) =
  open_tt_rec k (typ_fvar X) (normal_form_typing T).
Proof. exact sb_nf_open_tt_var. Qed.
Lemma nf_wf : forall E T, wf_typ E T -> wf_typ E (normal_form_typing T).
Proof. exact sb_nf_wf. Qed.
Lemma sub_nf_equiv : forall E T,
  wf_env E -> wf_typ E T ->
  sub E T (normal_form_typing T) /\ sub E (normal_form_typing T) T.
Proof. exact sb_sub_nf_equiv. Qed.
Lemma sub_nf_compat : forall E S T,
  sub E S T -> sub E (normal_form_typing S) (normal_form_typing T).
Proof. exact sb_sub_nf_compat. Qed.

Lemma nm_nf : forall T, nm (normal_form_typing T) <-> nm T.
Proof. exact sb_nm_nf. Qed.
Lemma sub_nm : forall E S T, sub E S T -> nm S -> nm T.
Proof. exact sb_sub_nm. Qed.

Lemma inv_lf_int : forall C A B, lf C (typ_int A B) = (lf C A \/ lf C B).
Proof. reflexivity. Qed.
Lemma inv_merge_int : forall A B m, merge_mutability (typ_int A B) m = typ_int (merge_mutability A m) (merge_mutability B m).
Proof. reflexivity. Qed.

Lemma inv_lf_wf : forall E T C, wf_typ E T -> lf C T -> wf_typ E C.
Proof.
  intros E T. induction T; intros C Hw Hl; try (simpl in Hl; subst; exact Hw).
  rewrite inv_lf_int in Hl. inversion Hw; subst. destruct Hl; eauto.
Qed.

Lemma inv_lf_merge_arrow : forall X m C D,
  lf (typ_arrow C D) (merge_mutability X m) <-> lf (typ_arrow C D) X.
Proof.
  induction X; intros; try (simpl; split; intro H; try discriminate H; assumption).
  rewrite inv_merge_int, !inv_lf_int, IHX1, IHX2. tauto.
Qed.
Lemma inv_lf_merge_all : forall X m C D,
  lf (typ_all C D) (merge_mutability X m) <-> lf (typ_all C D) X.
Proof.
  induction X; intros; try (simpl; split; intro H; try discriminate H; assumption).
  rewrite inv_merge_int, !inv_lf_int, IHX1, IHX2. tauto.
Qed.

Lemma inv_lf_merge_box : forall X m B, lf (typ_box B) (merge_mutability X m) -> False.
Proof.
  induction X; intros; try (simpl in H; discriminate H).
  rewrite inv_merge_int, inv_lf_int in H. destruct H; eauto.
Qed.

Lemma inv_lf_merge_record : forall X m a B, lf (typ_record a B) (merge_mutability X m) -> False.
Proof.
  induction X; intros; try (simpl in H; discriminate H).
  rewrite inv_merge_int, inv_lf_int in H. destruct H; eauto.
Qed.

Ltac inv_leafclose :=
  first [discriminate | tauto | (match goal with H : _ \/ _ |- _ => destruct H as [H|H]; discriminate H end)].

Lemma inv_lf_merge_robox : forall X B,
  lf (typ_mut mut_readonly (typ_box B)) (merge_mutability X mut_readonly) <->
  (lf (typ_box B) X \/ lf (typ_mut mut_readonly (typ_box B)) X).
Proof.
  induction X; intros;
    try (simpl; split; intro H; inv_leafclose; fail).
  - simpl; split; intro H; [ left; congruence | destruct H as [H|H]; congruence ].
  - destruct m. simpl; split; intro H; [ right; assumption | destruct H as [H|H]; [discriminate H | assumption] ].
  - rewrite inv_merge_int, !inv_lf_int, IHX1, IHX2. tauto.
Qed.

Lemma inv_lf_merge_rorec : forall X a B,
  lf (typ_mut mut_readonly (typ_record a B)) (merge_mutability X mut_readonly) <->
  (lf (typ_record a B) X \/ lf (typ_mut mut_readonly (typ_record a B)) X).
Proof.
  induction X; intros;
    try (simpl; split; intro H; inv_leafclose; fail).
  - destruct m. simpl; split; intro H; [ right; assumption | destruct H as [H|H]; [discriminate H | assumption] ].
  - rewrite inv_merge_int, !inv_lf_int, IHX1, IHX2. tauto.
  - simpl; split; intro H; [ left; congruence | destruct H as [H|H]; congruence ].
Qed.

(** The leaf-correspondence invariant, stated on (already normalised) types. *)
Definition inv_Q (S' T' : typ) : Prop :=
  (forall C D, lf (typ_arrow C D) T' ->
     exists A B, lf (typ_arrow A B) S' /\ sub empty C A /\ sub empty B D) /\
  (forall C D, lf (typ_all C D) T' ->
     exists A B, lf (typ_all A B) S' /\ sub empty C A /\
       exists L : atoms, forall X : atom, X `notin` L ->
         sub (X ~ bind_sub C) (open_tt B X) (open_tt D X)) /\
  (forall B, lf (typ_box B) T' ->
     exists A, lf (typ_box A) S' /\ sub empty A B /\ sub empty B A) /\
  (forall B, lf (typ_mut mut_readonly (typ_box B)) T' ->
     exists A, (lf (typ_box A) S' \/ lf (typ_mut mut_readonly (typ_box A)) S') /\
       sub empty A B) /\
  (forall a B, lf (typ_record a B) T' ->
     exists A, lf (typ_record a A) S' /\ sub empty A B /\ sub empty B A) /\
  (forall a B, lf (typ_mut mut_readonly (typ_record a B)) T' ->
     exists A, (lf (typ_record a A) S' \/ lf (typ_mut mut_readonly (typ_record a A)) S') /\
       sub empty A B).

Lemma inv_Q_top : forall S', inv_Q S' typ_top.
Proof.
  intros S'. unfold inv_Q.
  repeat split; intros; first [ discriminate | match goal with H : lf _ typ_top |- _ => exfalso; discriminate H end ].
Qed.

Lemma inv_Q_inter : forall S' T2 T3, inv_Q S' T2 -> inv_Q S' T3 -> inv_Q S' (typ_int T2 T3).
Proof.
  intros S' T2 T3 [A1 [A2 [A3 [A4 [A5 A6]]]]] [B1 [B2 [B3 [B4 [B5 B6]]]]].
  unfold inv_Q.
  repeat split; intros *; rewrite inv_lf_int; intros [H|H];
    first [ apply A1 in H | apply A2 in H | apply A3 in H | apply A4 in H | apply A5 in H | apply A6 in H
          | apply B1 in H | apply B2 in H | apply B3 in H | apply B4 in H | apply B5 in H | apply B6 in H ];
    assumption.
Qed.

Ltac inv_bad :=
  intros * H; simpl in H; discriminate H.

Lemma inv_Q_int_l : forall S' S2 T', inv_Q S' T' -> inv_Q (typ_int S' S2) T'.
Proof.
  intros S' S2 T' [A1 [A2 [A3 [A4 [A5 A6]]]]]. unfold inv_Q.
  repeat split; intros *; intro H;
    first [ apply A1 in H | apply A2 in H | apply A3 in H | apply A4 in H | apply A5 in H | apply A6 in H ];
    destruct H as [A H]; exists A; try (destruct H as [B H]; exists B);
    rewrite ?inv_lf_int; tauto.
Qed.

Lemma inv_Q_int_r : forall S' S1 T', inv_Q S' T' -> inv_Q (typ_int S1 S') T'.
Proof.
  intros S' S1 T' [A1 [A2 [A3 [A4 [A5 A6]]]]]. unfold inv_Q.
  repeat split; intros *; intro H;
    first [ apply A1 in H | apply A2 in H | apply A3 in H | apply A4 in H | apply A5 in H | apply A6 in H ];
    destruct H as [A H]; exists A; try (destruct H as [B H]; exists B);
    rewrite ?inv_lf_int; tauto.
Qed.

Lemma inv_Q_arrow : forall S1 S2 T1 T2,
  sub empty T1 S1 -> sub empty S2 T2 ->
  inv_Q (typ_arrow S1 S2) (typ_arrow T1 T2).
Proof.
  intros S1 S2 T1 T2 H1 H2. unfold inv_Q.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); try inv_bad.
  intros C D H. simpl in H. injection H as <- <-.
  exists S1, S2. split; [reflexivity | auto].
Qed.

Lemma inv_Q_all : forall S1 S2 T1 T2,
  sub empty T1 S1 ->
  (exists L : atoms, forall X : atom, X `notin` L ->
     sub (X ~ bind_sub T1) (open_tt S2 X) (open_tt T2 X)) ->
  inv_Q (typ_all S1 S2) (typ_all T1 T2).
Proof.
  intros S1 S2 T1 T2 H1 H2. unfold inv_Q.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); try inv_bad.
  intros C D H. simpl in H. injection H as <- <-.
  exists S1, S2. split; [reflexivity | auto].
Qed.

Lemma inv_Q_box : forall A B,
  sub empty A B -> sub empty B A -> inv_Q (typ_box A) (typ_box B).
Proof.
  intros A B H1 H2. unfold inv_Q.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); try inv_bad.
  intros C H. simpl in H. injection H as <-.
  exists A. split; [reflexivity | auto].
Qed.

Lemma inv_Q_record : forall a A B,
  sub empty A B -> sub empty B A -> inv_Q (typ_record a A) (typ_record a B).
Proof.
  intros a A B H1 H2. unfold inv_Q.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); try inv_bad.
  intros a' C H. simpl in H. injection H as <- <-.
  exists A. split; [reflexivity | auto].
Qed.

Lemma inv_Q_rorec : forall a A B,
  sub empty A B ->
  inv_Q (typ_mut mut_readonly (typ_record a A)) (typ_mut mut_readonly (typ_record a B)).
Proof.
  intros a A B H1. unfold inv_Q.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); try inv_bad.
  intros a' C H. simpl in H. injection H as <- <-.
  exists A. split; [right; reflexivity | auto].
Qed.

Lemma inv_Q_ro : forall S' T', inv_Q S' T' ->
  inv_Q (merge_mutability S' mut_readonly) (merge_mutability T' mut_readonly).
Proof.
  intros S' T' [A1 [A2 [A3 [A4 [A5 A6]]]]]. unfold inv_Q.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - intros C D H. apply inv_lf_merge_arrow in H.
    destruct (A1 C D H) as [A [B [h1 [h2 h3]]]].
    exists A, B. rewrite inv_lf_merge_arrow. auto.
  - intros C D H. apply inv_lf_merge_all in H.
    destruct (A2 C D H) as [A [B [h1 [h2 h3]]]].
    exists A, B. rewrite inv_lf_merge_all. auto.
  - intros B H. exfalso. eapply inv_lf_merge_box. exact H.
  - intros B H. apply inv_lf_merge_robox in H.
    destruct H as [H|H].
    + destruct (A3 B H) as [A [h1 [h2 h3]]].
      exists A. split; [|assumption]. right. apply inv_lf_merge_robox. auto.
    + destruct (A4 B H) as [A [h1 h2]].
      exists A. split; [|assumption]. right. apply inv_lf_merge_robox. tauto.
  - intros a B H. exfalso. eapply inv_lf_merge_record. exact H.
  - intros a B H. apply inv_lf_merge_rorec in H.
    destruct H as [H|H].
    + destruct (A5 a B H) as [A [h1 [h2 h3]]].
      exists A. split; [|assumption]. right. apply inv_lf_merge_rorec. auto.
    + destruct (A6 a B H) as [A [h1 h2]].
      exists A. split; [|assumption]. right. apply inv_lf_merge_rorec. tauto.
Qed.

Lemma inv_Q_romut : forall S' T', inv_Q S' T' ->
  inv_Q S' (merge_mutability T' mut_readonly).
Proof.
  intros S' T' [A1 [A2 [A3 [A4 [A5 A6]]]]]. unfold inv_Q.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - intros C D H. apply inv_lf_merge_arrow in H. auto.
  - intros C D H. apply inv_lf_merge_all in H. auto.
  - intros B H. exfalso. eapply inv_lf_merge_box. exact H.
  - intros B H. apply inv_lf_merge_robox in H.
    destruct H as [H|H].
    + destruct (A3 B H) as [A [h1 [h2 h3]]]. exists A. auto.
    + auto.
  - intros a B H. exfalso. eapply inv_lf_merge_record. exact H.
  - intros a B H. apply inv_lf_merge_rorec in H.
    destruct H as [H|H].
    + destruct (A5 a B H) as [A [h1 [h2 h3]]]. exists A. auto.
    + auto.
Qed.

Lemma inv_wf_empty_refl : forall T, wf_typ empty T -> sub empty T T.
Proof. intros. apply sub_refl; auto. constructor. Qed.

Lemma inv_Q_refl : forall T, wf_typ empty T -> inv_Q T T.
Proof.
  induction T; intros Hw.
  - apply inv_Q_top.
  - inversion Hw.
  - inversion Hw; subst. inversion H1.
  - inversion Hw; subst. apply inv_Q_arrow; apply inv_wf_empty_refl; assumption.
  - inversion Hw; subst. apply inv_Q_all.
    + apply inv_wf_empty_refl; assumption.
    + exists L. intros X Hx. apply sub_refl.
      * change (wf_env (X ~ bind_sub T1 ++ empty)). constructor; auto. constructor.
      * match goal with H : forall X, X `notin` _ -> wf_typ _ _ |- _ => apply H; auto end.
  - inversion Hw; subst. apply inv_Q_box; apply inv_wf_empty_refl; assumption.
  - destruct m. inversion Hw; subst. unfold inv_Q.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); try inv_bad.
    + intros B H. simpl in H. injection H as H. subst T.
      inversion H1; subst.
      exists B. split; [right; reflexivity | apply inv_wf_empty_refl; assumption].
    + intros a B H. simpl in H. injection H as H. subst T.
      inversion H1; subst.
      exists B. split; [right; reflexivity | apply inv_wf_empty_refl; assumption].
  - inversion Hw; subst. apply inv_Q_inter.
    + apply inv_Q_int_l. auto.
    + apply inv_Q_int_r. auto.
  - inversion Hw; subst. apply inv_Q_record; apply inv_wf_empty_refl; assumption.
Qed.

Lemma inv_Q_inl : forall T1 T2, wf_typ empty T1 -> inv_Q (typ_int T1 T2) T1.
Proof. intros. apply inv_Q_int_l. apply inv_Q_refl; auto. Qed.
Lemma inv_Q_inr : forall T1 T2, wf_typ empty T2 -> inv_Q (typ_int T1 T2) T2.
Proof. intros. apply inv_Q_int_r. apply inv_Q_refl; auto. Qed.

Lemma inv_Q_trans : forall S' M' T', inv_Q S' M' -> inv_Q M' T' -> inv_Q S' T'.
Proof.
  intros S' M' T' [A1 [A2 [A3 [A4 [A5 A6]]]]] [B1 [B2 [B3 [B4 [B5 B6]]]]].
  unfold inv_Q.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - intros C D H. destruct (B1 C D H) as [A' [B' [l [s1 s2]]]].
    destruct (A1 A' B' l) as [A [B [l2 [t1 t2]]]].
    exists A, B. split; [exact l2 |]. split; eapply sub_trans; eauto.
  - intros C D H. destruct (B2 C D H) as [A' [B' [l [s1 [L1 s2]]]]].
    destruct (A2 A' B' l) as [A [B [l2 [t1 [L2 t2]]]]].
    exists A, B. split; [exact l2 |]. split; [eapply sub_trans; eauto |].
    exists (L1 `union` L2). intros X Hx.
    assert (Hn : sub (X ~ bind_sub C) (open_tt B X) (open_tt B' X)).
    { apply (@sub_narrowing nil A' empty X C).
      - apply t2. fsetdec.
      - exact s1. }
    eapply sub_trans; [exact Hn |]. apply s2. fsetdec.
  - intros B H. destruct (B3 B H) as [A' [l [s1 s2]]].
    destruct (A3 A' l) as [A [l2 [t1 t2]]].
    exists A. split; [exact l2 |]. split; eapply sub_trans; eauto.
  - intros B H. destruct (B4 B H) as [A' [[l|l] s1]].
    + destruct (A3 A' l) as [A [l2 [t1 t2]]].
      exists A. split; [left; exact l2 | eapply sub_trans; eauto].
    + destruct (A4 A' l) as [A [l2 t1]].
      exists A. split; [exact l2 | eapply sub_trans; eauto].
  - intros a B H. destruct (B5 a B H) as [A' [l [s1 s2]]].
    destruct (A5 a A' l) as [A [l2 [t1 t2]]].
    exists A. split; [exact l2 |]. split; eapply sub_trans; eauto.
  - intros a B H. destruct (B6 a B H) as [A' [[l|l] s1]].
    + destruct (A5 a A' l) as [A [l2 [t1 t2]]].
      exists A. split; [left; exact l2 | eapply sub_trans; eauto].
    + destruct (A6 a A' l) as [A [l2 t1]].
      exists A. split; [exact l2 | eapply sub_trans; eauto].
Qed.

Lemma inv_main : forall E S T, sub E S T -> E = empty ->
  inv_Q (normal_form_typing S) (normal_form_typing T).
Proof.
  intros E S T Hs. induction Hs; intros HE; subst.
  - change (inv_Q (normal_form_typing S) typ_top). apply inv_Q_top.
  - exfalso. inversion H0; subst. match goal with Hb : binds _ _ empty |- _ => simpl in Hb; contradiction end.
  - exfalso. simpl in H. contradiction.
  - change (inv_Q (typ_arrow (normal_form_typing S1) (normal_form_typing S2))
                  (typ_arrow (normal_form_typing T1) (normal_form_typing T2))).
    apply inv_Q_arrow; apply sub_nf_compat; assumption.
  - change (inv_Q (typ_all (normal_form_typing S1) (normal_form_typing S2))
                  (typ_all (normal_form_typing T1) (normal_form_typing T2))).
    destruct (sub_regular _ _ _ Hs) as [_ [HwT1 _]].
    apply inv_Q_all.
    + apply sub_nf_compat; assumption.
    + exists L. intros X Hx.
      specialize (H X Hx); apply sub_nf_compat in H; rename H into Hbody.
      unfold open_tt in Hbody |- *. rewrite !nf_open_tt_var in Hbody.
      apply (@sub_narrowing nil T1 empty X (normal_form_typing T1)).
      * exact Hbody.
      * apply (proj2 (sub_nf_equiv empty T1 wf_env_empty HwT1)).
  - change (inv_Q (typ_box (normal_form_typing T1)) (typ_box (normal_form_typing T2))).
    apply inv_Q_box; apply sub_nf_compat; assumption.
  - change (inv_Q (merge_mutability (normal_form_typing T1) mut_readonly)
                  (merge_mutability (normal_form_typing T2) mut_readonly)).
    apply inv_Q_ro. apply IHHs. reflexivity.
  - change (inv_Q (normal_form_typing T1)
                  (merge_mutability (normal_form_typing T2) mut_readonly)).
    apply inv_Q_romut. apply IHHs. reflexivity.
  - eapply inv_Q_trans; [apply IHHs1 | apply IHHs2]; reflexivity.
  - change (inv_Q (typ_int (normal_form_typing T1) (normal_form_typing T2)) (normal_form_typing T1)).
    apply inv_Q_inl. apply nf_wf; assumption.
  - change (inv_Q (typ_int (normal_form_typing T1) (normal_form_typing T2)) (normal_form_typing T2)).
    apply inv_Q_inr. apply nf_wf; assumption.
  - change (inv_Q (normal_form_typing T1) (typ_int (normal_form_typing T2) (normal_form_typing T3))).
    apply inv_Q_inter; [apply IHHs1 | apply IHHs2]; reflexivity.
  - change (inv_Q (typ_record a (normal_form_typing T1)) (typ_record a (normal_form_typing T2))).
    apply inv_Q_record; apply sub_nf_compat; assumption.
  - change (inv_Q (typ_mut mut_readonly (typ_record a (normal_form_typing T1)))
                  (typ_mut mut_readonly (typ_record a (normal_form_typing T2)))).
    apply inv_Q_rorec. apply sub_nf_compat; assumption.
  - specialize (IHHs eq_refl). rewrite !nf_idem in IHHs. exact IHHs.
Qed.

Lemma inv_main_empty : forall S T, sub empty S T ->
  inv_Q (normal_form_typing S) (normal_form_typing T).
Proof. intros. eapply inv_main; eauto. Qed.

(** wf of a body in a rebound environment. *)
Lemma inv_wf_body_rebind : forall A B C,
  wf_typ empty (typ_all A B) -> sub empty C A ->
  exists L : atoms, forall X : atom, X `notin` L -> wf_typ (X ~ bind_sub C) (open_tt B X).
Proof.
  intros A B C Hw Hs. inversion Hw as [ | | | L E0 T10 T20 HwA HwB | | | | ]; subst.
  exists L. intros X Hx.
  assert (Hwe : wf_env (X ~ bind_sub A ++ empty)).
  { constructor; auto. constructor. }
  pose proof (sub_refl _ _ Hwe (HwB X Hx)) as Hr.
  pose proof (@sub_narrowing nil A empty X C _ _ Hr Hs) as Hn.
  destruct (sub_regular _ _ _ Hn) as [_ [? _]]. assumption.
Qed.

Lemma inv_sub_lf_nf : forall S T, sub empty S T ->
  wf_typ empty S /\ wf_typ empty T.
Proof. intros. destruct (sub_regular _ _ _ H) as [_ [? ?]]. auto. Qed.

Lemma inv_denorm : forall S T, sub empty S T ->
  sub empty (normal_form_typing S) (normal_form_typing T) -> sub empty S T.
Proof. auto. Qed.

(** Going back from a normalised component. *)
Lemma inv_from_nf : forall A B, wf_typ empty A -> wf_typ empty B ->
  sub empty (normal_form_typing A) (normal_form_typing B) -> sub empty A B.
Proof. intros. apply sub_denormalize; auto. Qed.

Lemma inv_to_nf_r : forall B A', wf_typ empty B ->
  sub empty A' (normal_form_typing B) -> sub empty A' B.
Proof.
  intros B A' Hw H. eapply sub_trans; [exact H |].
  apply (proj2 (sub_nf_equiv empty B wf_env_empty Hw)).
Qed.

Lemma inv_to_nf_l : forall B A', wf_typ empty B ->
  sub empty (normal_form_typing B) A' -> sub empty B A'.
Proof.
  intros B A' Hw H. eapply sub_trans; [| exact H].
  apply (proj1 (sub_nf_equiv empty B wf_env_empty Hw)).
Qed.

(** ============ Package B2 : subtyping inversions (empty env) ============ *)

Lemma sub_inv_arrow : forall A B C D,
  sub empty (typ_arrow A B) (typ_arrow C D) ->
  sub empty C A /\ sub empty B D.
Proof.
  intros A B C D H.
  destruct (sub_regular _ _ _ H) as [_ [HwS HwT]].
  inversion HwS; subst. inversion HwT; subst.
  destruct (inv_main_empty _ _ H) as [Q1 _].
  destruct (Q1 (normal_form_typing C) (normal_form_typing D) eq_refl)
    as [A' [B' [Hl [H1 H2]]]].
  change (typ_arrow A' B' = typ_arrow (normal_form_typing A) (normal_form_typing B)) in Hl.
  injection Hl as -> ->.
  split; apply inv_from_nf; assumption.
Qed.

Lemma sub_inv_all : forall A B C D,
  sub empty (typ_all A B) (typ_all C D) ->
  sub empty C A /\
  exists L : atoms, forall X : atom, X `notin` L ->
    sub (X ~ bind_sub C) (open_tt B X) (open_tt D X).
Proof.
  intros A B C D H.
  destruct (sub_regular _ _ _ H) as [_ [HwS HwT]].
  destruct (inv_main_empty _ _ H) as [_ [Q2 _]].
  destruct (Q2 (normal_form_typing C) (normal_form_typing D) eq_refl)
    as [A' [B' [Hl [H1 [L1 H2]]]]].
  change (typ_all A' B' = typ_all (normal_form_typing A) (normal_form_typing B)) in Hl.
  injection Hl as -> ->.
  inversion HwS as [ | | | L0 E0 T10 T20 HwA HwB | | | | ].
  inversion HwT as [ | | | L3 E3 T13 T23 HwC HwD | | | | ]; subst.
  assert (HCA : sub empty C A) by (apply inv_from_nf; assumption).
  split; [exact HCA |].
  destruct (inv_wf_body_rebind _ _ _ (HwS) HCA) as [L2 HL2].
  exists (L1 `union` (L2 `union` L3)). intros X Hx.
  assert (Hwe : wf_env (X ~ bind_sub C ++ empty)).
  { constructor; auto. constructor. }
  apply sub_denormalize.
  - apply HL2. fsetdec.
  - apply HwD. fsetdec.
  - pose proof (H2 X ltac:(fsetdec)) as Hb.
    apply (@sub_narrowing nil (normal_form_typing C) empty X C) in Hb.
    + unfold open_tt in Hb. rewrite <- !nf_open_tt_var in Hb. exact Hb.
    + apply (proj1 (sub_nf_equiv empty C wf_env_empty HwC)).
Qed.

Ltac inv_wf_all :=
  repeat match goal with
  | Hw : wf_typ _ (typ_box _) |- _ => inversion Hw; subst; clear Hw
  | Hw : wf_typ _ (typ_mut _ _) |- _ => inversion Hw; subst; clear Hw
  | Hw : wf_typ _ (typ_record _ _) |- _ => inversion Hw; subst; clear Hw
  end.

Lemma sub_inv_box : forall A B,
  sub empty (typ_box A) (typ_box B) -> sub empty A B /\ sub empty B A.
Proof.
  intros A B H.
  destruct (sub_regular _ _ _ H) as [_ [HwS HwT]].
  inversion HwS; subst. inversion HwT; subst.
  destruct (inv_main_empty _ _ H) as [_ [_ [Q3 _]]].
  destruct (Q3 (normal_form_typing B) eq_refl) as [A' [Hl [Hs1 Hs2]]].
  change (typ_box A' = typ_box (normal_form_typing A)) in Hl.
  injection Hl as ->.
  split; apply inv_from_nf; assumption.
Qed.

Lemma sub_inv_box_ro : forall A B,
  sub empty (typ_box A) (typ_mut mut_readonly (typ_box B)) -> sub empty A B.
Proof.
  intros A B H.
  destruct (sub_regular _ _ _ H) as [_ [HwS HwT]].
  inv_wf_all.
  destruct (inv_main_empty _ _ H) as [_ [_ [_ [Q4 _]]]].
  destruct (Q4 (normal_form_typing B) eq_refl) as [A' [Hl H1']].
  destruct Hl as [Hl | Hl].
  - change (typ_box A' = typ_box (normal_form_typing A)) in Hl.
    injection Hl as ->.
    apply inv_from_nf; assumption.
  - change (typ_mut mut_readonly (typ_box A') = typ_box (normal_form_typing A)) in Hl.
    discriminate Hl.
Qed.

Lemma sub_inv_ro_box : forall A B,
  sub empty (typ_mut mut_readonly (typ_box A))
            (typ_mut mut_readonly (typ_box B)) -> sub empty A B.
Proof.
  intros A B H.
  destruct (sub_regular _ _ _ H) as [_ [HwS HwT]].
  inv_wf_all.
  destruct (inv_main_empty _ _ H) as [_ [_ [_ [Q4 _]]]].
  destruct (Q4 (normal_form_typing B) eq_refl) as [A' [Hl H1']].
  destruct Hl as [Hl | Hl].
  - change (typ_box A' = typ_mut mut_readonly (typ_box (normal_form_typing A))) in Hl.
    discriminate Hl.
  - change (typ_mut mut_readonly (typ_box A') = typ_mut mut_readonly (typ_box (normal_form_typing A))) in Hl.
    injection Hl as ->.
    apply inv_from_nf; assumption.
Qed.

Lemma sub_inv_record : forall S a T,
  sub empty S (typ_record a T) ->
  exists T', lf (typ_record a T') (normal_form_typing S) /\
             sub empty T' T /\ sub empty T T'.
Proof.
  intros S a T H.
  destruct (sub_regular _ _ _ H) as [_ [HwS HwT]].
  inversion HwT; subst.
  destruct (inv_main_empty _ _ H) as [_ [_ [_ [_ [Q5 _]]]]].
  destruct (Q5 a (normal_form_typing T) eq_refl) as [A' [Hl [Hs1 Hs2]]].
  exists A'. split; [exact Hl |]. split.
  - apply inv_to_nf_r; assumption.
  - apply inv_to_nf_l; assumption.
Qed.

Lemma sub_inv_ro_record : forall S a T,
  sub empty S (typ_mut mut_readonly (typ_record a T)) ->
  exists T', (lf (typ_record a T') (normal_form_typing S) \/
              lf (typ_mut mut_readonly (typ_record a T')) (normal_form_typing S)) /\
             sub empty T' T.
Proof.
  intros S a T H.
  destruct (sub_regular _ _ _ H) as [_ [HwS HwT]].
  inv_wf_all.
  destruct (inv_main_empty _ _ H) as [_ [_ [_ [_ [_ Q6]]]]].
  destruct (Q6 a (normal_form_typing T) eq_refl) as [A' [Hl H1']].
  exists A'. split; [exact Hl |].
  apply inv_to_nf_r; assumption.
Qed.

Lemma sub_inv_ro_record_ro : forall S a T,
  sub empty (typ_mut mut_readonly S) (typ_mut mut_readonly (typ_record a T)) ->
  exists T', (lf (typ_record a T') (normal_form_typing S) \/
              lf (typ_mut mut_readonly (typ_record a T')) (normal_form_typing S)) /\
             sub empty T' T.
Proof.
  intros S a T H.
  destruct (sub_regular _ _ _ H) as [_ [HwS HwT]].
  inversion HwT; subst; match goal with Hr : wf_typ _ (typ_record _ _) |- _ => inversion Hr; subst end.
  destruct (inv_main_empty _ _ H) as [_ [_ [_ [_ [_ Q6]]]]].
  destruct (Q6 a (normal_form_typing T) eq_refl) as [A' [Hl H1']].
  exists A'. split; [| apply inv_to_nf_r; assumption].
  change (lf (typ_record a A') (merge_mutability (normal_form_typing S) mut_readonly) \/
          lf (typ_mut mut_readonly (typ_record a A')) (merge_mutability (normal_form_typing S) mut_readonly)) in Hl.
  destruct Hl as [Hl | Hl].
  - exfalso. eapply inv_lf_merge_record. exact Hl.
  - apply inv_lf_merge_rorec in Hl. exact Hl.
Qed.


(** ============ Package C1 : typing library ============ *)

Scheme ty_typing_ind' := Induction for typing Sort Prop
  with ty_typing_record_comp_ind' := Induction for typing_record_comp Sort Prop.
Combined Scheme ty_typing_mutind from ty_typing_ind', ty_typing_record_comp_ind'.

(** ---- helpers about wf ---- *)

Lemma ty_wf_env_inv_typ : forall x V E,
  wf_env (x ~ bind_typ V ++ E) -> wf_env E /\ wf_typ E V /\ x `notin` dom E.
Proof. intros x V E H. simpl in H. inversion H; subst; auto. Qed.

Lemma ty_wf_env_inv_sub : forall x V E,
  wf_env (x ~ bind_sub V ++ E) -> wf_env E /\ wf_typ E V /\ x `notin` dom E.
Proof. intros x V E H. simpl in H. inversion H; subst; auto. Qed.

Lemma ty_wf_typ_strengthen : forall x V E T,
  wf_typ (x ~ bind_typ V ++ E) T -> wf_typ E T.
Proof.
  intros. apply (wf_typ_strengthen_typ nil E x V T). simpl. exact H.
Qed.

Lemma ty_open_fv_tt : forall T U k, fv_tt T [<=] fv_tt (open_tt_rec k U T).
Proof.
  induction T; intros U k; simpl; try fsetdec.
  - pose proof (IHT1 U k); pose proof (IHT2 U k); fsetdec.
  - pose proof (IHT1 U k); pose proof (IHT2 U (S k)); fsetdec.
  - pose proof (IHT U k); fsetdec.
  - pose proof (IHT U k); fsetdec.
  - pose proof (IHT1 U k); pose proof (IHT2 U k); fsetdec.
  - pose proof (IHT U k); fsetdec.
Qed.

Lemma ty_wf_typ_fv : forall E T, wf_typ E T -> fv_tt T [<=] dom E.
Proof.
  intros E T H. induction H; simpl.
  - fsetdec.
  - apply binds_In in H. fsetdec.
  - fsetdec.
  - pick fresh X for (L `union` fv_tt T2 `union` dom E).
    assert (HX := H1 X ltac:(fsetdec)).
    pose proof (ty_open_fv_tt T2 (typ_fvar X) 0) as H3.
    unfold open_tt in HX. simpl in HX.
    assert (X `notin` fv_tt T2) by fsetdec.
    fsetdec.
  - fsetdec.
  - fsetdec.
  - fsetdec.
  - fsetdec.
Qed.

Lemma ty_wf_typ_subst_id : forall Z P E T,
  wf_typ E T -> Z `notin` dom E -> subst_tt Z P T = T.
Proof.
  intros. apply subst_tt_fresh. pose proof (ty_wf_typ_fv _ _ H). fsetdec.
Qed.

Lemma ty_wf_env_binds_typ : forall E x T,
  wf_env E -> binds x (bind_typ T) E -> wf_typ E T.
Proof.
  intros E x T H.
  induction H as [|E0 X U H IH HU HX|E0 y U H IH HU HX]; intros Hb.
  - inversion Hb.
  - pose proof (wf_env_uniq _ (wf_env_sub _ _ _ H HU HX)) as Hu.
    apply binds_cons_uniq_1 in Hb; [|exact Hu].
    destruct Hb as [[? [? ?]] | [? ?]].
    + discriminate.
    + apply (wf_typ_weakening nil E0 (X ~ bind_sub U) T).
      * simpl. apply IH; auto.
      * simpl. exact Hu.
  - pose proof (wf_env_uniq _ (wf_env_typ _ _ _ H HU HX)) as Hu.
    apply binds_cons_uniq_1 in Hb; [|exact Hu].
    destruct Hb as [[Hx [Heq Hn]] | [? ?]].
    + inversion Heq; subst.
      apply (wf_typ_weakening nil E0 (y ~ bind_typ _) _).
      * simpl. auto.
      * simpl. exact Hu.
    + apply (wf_typ_weakening nil E0 (y ~ bind_typ U) T).
      * simpl. apply IH; auto.
      * simpl. exact Hu.
Qed.

Lemma ty_wf_typ_open : forall E T1 T2 U,
  wf_env E -> wf_typ E (typ_all T1 T2) -> wf_typ E U -> wf_typ E (open_tt T2 U).
Proof.
  intros E T1 T2 U Hw H HU.
  inversion H; subst.
  match goal with Hf : forall X : atom, X `notin` ?L0 -> _ |- _ =>
    pick fresh X for (L0 `union` fv_tt T2);
    assert (HX := Hf X ltac:(fsetdec))
  end.
  pose proof (wf_typ_subst_tb nil T1 E X U _ HX HU (wf_env_uniq _ Hw)) as H1.
  simpl in H1.
  rewrite (subst_tt_intro X T2 U) by (try (eapply wf_typ_type; eassumption); fsetdec).
  exact H1.
Qed.

Lemma ty_open_tt_rec_type_aux : forall T j V i U,
  i <> j -> open_tt_rec j V T = open_tt_rec i U (open_tt_rec j V T) ->
  T = open_tt_rec i U T.
Proof.
  induction T; intros j V i U Neq H; simpl in *; inversion H; f_equal; eauto.
  - destruct (j === n); subst.
    + destruct (i === n); subst.
      * exfalso; auto.
      * simpl. destruct (i === n); auto.
    + auto.
Qed.

Lemma ty_open_tt_rec_type : forall T,
  type T -> forall U k, T = open_tt_rec k U T.
Proof.
  induction 1; intros U k; simpl; f_equal; auto.
  pick fresh X for L.
  unfold open_tt in H1.
  apply (ty_open_tt_rec_type_aux T2 0 (typ_fvar X)); auto.
Qed.

Lemma ty_subst_tt_open_tt_rec : forall T Z P U k,
  type P ->
  subst_tt Z P (open_tt_rec k U T) =
  open_tt_rec k (subst_tt Z P U) (subst_tt Z P T).
Proof.
  induction T; intros Z P U k Hp; simpl; auto;
    try (rewrite IHT1 by auto; rewrite IHT2 by auto; reflexivity);
    try (rewrite IHT by auto; reflexivity).
  - destruct (k === n); auto.
  - destruct (a == Z); subst; simpl; auto.
    apply ty_open_tt_rec_type; auto.
Qed.

Lemma ty_subst_tt_open_tt : forall T Z P U,
  type P ->
  subst_tt Z P (open_tt T U) = open_tt (subst_tt Z P T) (subst_tt Z P U).
Proof. intros. apply ty_subst_tt_open_tt_rec; auto. Qed.

Lemma ty_wf_sig_subst_id : forall Z P E R l T,
  wf_sig E R -> Signatures.binds l (bind_sig T) R -> Z `notin` dom E ->
  subst_tt Z P T = T.
Proof.
  intros. eapply ty_wf_typ_subst_id; eauto. eapply wf_sig_wf_typ; eauto.
Qed.

Lemma ty_record_dom_subst_te : forall Z P r,
  record_dom (subst_te_record Z P r) = record_dom r.
Proof. induction r; simpl; congruence. Qed.

Lemma ty_record_dom_subst_ee : forall z u r,
  record_dom (subst_ee_record z u r) = record_dom r.
Proof. induction r; simpl; congruence. Qed.

Lemma ty_wf_ro_box_inv : forall E T,
  wf_typ E (typ_mut mut_readonly (typ_box T)) -> wf_typ E T.
Proof.
  intros. inversion H; subst.
  match goal with H' : wf_typ _ (typ_box _) |- _ => inversion H'; auto end.
Qed.

Lemma ty_wf_ro_record_inv : forall E a T,
  wf_typ E (typ_mut mut_readonly (typ_record a T)) -> wf_typ E T.
Proof.
  intros. inversion H; subst.
  match goal with H' : wf_typ _ (typ_record _ _) |- _ => inversion H'; auto end.
Qed.

(** ---- regularity ---- *)

Lemma ty_regular_mut :
  (forall E R e T, typing E R e T ->
     wf_env E /\ wf_sig E R /\ expr e /\ wf_typ E T) /\
  (forall E R r T, typing_record_comp E R r T ->
     wf_env E /\ wf_sig E R /\ record_comp r /\ wf_typ E T).
Proof.
  apply ty_typing_mutind; cbv beta.
  - (* var *)
    intros E R x T Hwe Hws Hb.
    repeat split; eauto using ty_wf_env_binds_typ, expr_var.
  - (* abs *)
    intros L E R V e1 T1 Hws Hb IH.
    pick fresh x for L.
    destruct (IH x ltac:(fsetdec)) as [Hwe' [Hws' [Hex Hwt]]].
    apply ty_wf_env_inv_typ in Hwe' as [Hwe [HV Hn]].
    repeat split; auto.
    + apply expr_abs with (L := L); [eapply wf_typ_type; eauto|].
      intros y Hy. destruct (IH y Hy) as [? [? [? ?]]]; auto.
    + constructor; auto. eapply ty_wf_typ_strengthen; eauto.
  - (* app *)
    intros T1 E R e1 e2 T2 Hws H1 IH1 H2 IH2.
    destruct IH1 as [? [? [? Hw]]]. destruct IH2 as [? [? [? ?]]].
    repeat split; auto.
    + constructor; auto.
    + inversion Hw; auto.
  - (* tabs *)
    intros L E R V e1 T1 Hws Hb IH.
    pick fresh x for L.
    destruct (IH x ltac:(fsetdec)) as [Hwe' [Hws' [Hex Hwt]]].
    apply ty_wf_env_inv_sub in Hwe' as [Hwe [HV Hn]].
    repeat split; auto.
    + apply expr_tabs with (L := L); [eapply wf_typ_type; eauto|].
      intros y Hy. destruct (IH y Hy) as [? [? [? ?]]]; auto.
    + apply wf_typ_all with (L := L); auto.
      intros y Hy. destruct (IH y Hy) as [? [? [? ?]]]; auto.
  - (* tapp *)
    intros T1 E R e1 T T2 Hws H1 IH Hs.
    destruct IH as [Hwe [? [? Hw]]].
    destruct (sub_regular _ _ _ Hs) as [_ [HT _]].
    repeat split; auto.
    + constructor; auto. eapply wf_typ_type; eauto.
    + eapply ty_wf_typ_open; eauto.
  - (* sub *)
    intros S E R e T Hws H IH Hs.
    destruct IH as [? [? [? ?]]].
    destruct (sub_regular _ _ _ Hs) as [_ [_ ?]].
    repeat split; auto.
  - (* let *)
    intros L T1 T2 e1 e2 E R Hws H1 IH1 Hb IH.
    pick fresh x for L.
    destruct (IH x ltac:(fsetdec)) as [Hwe' [Hws' [Hex Hwt]]].
    apply ty_wf_env_inv_typ in Hwe' as [Hwe [HV Hn]].
    destruct IH1 as [? [? [? ?]]].
    repeat split; auto.
    + apply expr_let with (L := L); auto.
      intros y Hy. destruct (IH y Hy) as [? [? [? ?]]]; auto.
    + eapply ty_wf_typ_strengthen; eauto.
  - (* box *)
    intros E R e T Hws H IH.
    destruct IH as [? [? [? ?]]].
    repeat split; auto using expr_box, wf_typ_box.
  - (* unbox *)
    intros E R e T Hws H IH.
    destruct IH as [? [? [? Hw]]].
    repeat split; auto using expr_unbox.
    inversion Hw; auto.
  - (* set_box *)
    intros E R e1 e2 T Hws H1 IH1 H2 IH2.
    destruct IH1 as [? [? [? ?]]]. destruct IH2 as [? [? [? ?]]].
    repeat split; auto using expr_set_box.
  - (* ref *)
    intros E R l T Hwe Hws Hb.
    repeat split; auto using expr_ref.
    apply wf_typ_box. eapply wf_sig_wf_typ; eauto.
  - (* seal *)
    intros E R e T H IH.
    destruct IH as [? [? [? ?]]].
    repeat split; auto using expr_seal, wf_typ_readonly.
  - (* unbox_readonly *)
    intros E R e T H IH.
    destruct IH as [? [? [? Hw]]].
    repeat split; auto using expr_unbox.
    apply wf_typ_readonly. first [apply ty_wf_ro_box_inv in Hw | apply ty_wf_ro_record_inv in Hw]; auto.
  - (* record *)
    intros E R r T H IH.
    destruct IH as [? [? [? ?]]].
    repeat split; auto using expr_record.
  - (* record_read *)
    intros E R e a T H IH.
    destruct IH as [? [? [? Hw]]].
    repeat split; auto using expr_record_read.
    inversion Hw; auto.
  - (* record_read_readonly *)
    intros E R e a T H IH.
    destruct IH as [? [? [? Hw]]].
    repeat split; auto using expr_record_read.
    apply wf_typ_readonly. first [apply ty_wf_ro_box_inv in Hw | apply ty_wf_ro_record_inv in Hw]; auto.
  - (* record_write *)
    intros E R e1 a e2 T H1 IH1 H2 IH2.
    destruct IH1 as [? [? [? Hw]]]. destruct IH2 as [? [? [? ?]]].
    repeat split; auto using expr_record_write.
  - (* rec empty *)
    intros E R Hwe Hws.
    repeat split; auto using record_comp_empty, wf_typ_top.
  - (* rec exp *)
    intros E R a e r T Tr Hn H1 IH1 H2 IH2.
    destruct IH1 as [? [? [? ?]]]. destruct IH2 as [? [? [? ?]]].
    repeat split; auto using record_comp_exp, wf_typ_intersect, wf_typ_record.
  - (* rec ref *)
    intros E R a l r T Tr Hn H1 IH1 Hb.
    destruct IH1 as [? [? [? ?]]].
    repeat split; auto using record_comp_ref, wf_typ_intersect, wf_typ_record.
    apply wf_typ_intersect; auto. apply wf_typ_record. eapply wf_sig_wf_typ; eauto.
Qed.

Lemma typing_regular : forall E R e T,
  typing E R e T -> wf_env E /\ wf_sig E R /\ expr e /\ wf_typ E T.
Proof. exact (proj1 ty_regular_mut). Qed.

Lemma typing_record_comp_regular : forall E R r T,
  typing_record_comp E R r T ->
  wf_env E /\ wf_sig E R /\ record_comp r /\ wf_typ E T.
Proof. exact (proj2 ty_regular_mut). Qed.

(** ---- weakening in the signature ---- *)

Lemma ty_wf_sig_push : forall x b E R,
  wf_env (x ~ b ++ E) -> wf_sig E R -> wf_sig (x ~ b ++ E) R.
Proof.
  intros. apply (wf_sig_weakening nil E (x ~ b) R); simpl; auto.
Qed.

Lemma ty_weakening_sig_mut :
  (forall E R e T, typing E R e T ->
     forall R', sig_ext R R' -> wf_sig E R' -> typing E R' e T) /\
  (forall E R r T, typing_record_comp E R r T ->
     forall R', sig_ext R R' -> wf_sig E R' -> typing_record_comp E R' r T).
Proof.
  apply ty_typing_mutind; cbv beta.
  - intros E R x T Hwe Hws Hb R' Hext Hws'.
    apply typing_var; auto.
  - intros L E R V e1 T1 Hws Hb IH R' Hext Hws'.
    apply typing_abs with (L := L); auto.
    intros x Hx. apply IH; auto.
    apply ty_wf_sig_push; auto.
    destruct (typing_regular _ _ _ _ (Hb x Hx)) as [? ?]; auto.
  - intros T1 E R e1 e2 T2 Hws H1 IH1 H2 IH2 R' Hext Hws'.
    apply typing_app with (T1 := T1); auto.
  - intros L E R V e1 T1 Hws Hb IH R' Hext Hws'.
    apply typing_tabs with (L := L); auto.
    intros x Hx. apply IH; auto.
    apply ty_wf_sig_push; auto.
    destruct (typing_regular _ _ _ _ (Hb x Hx)) as [? ?]; auto.
  - intros T1 E R e1 T T2 Hws H1 IH Hs R' Hext Hws'.
    apply typing_tapp with (T1 := T1); auto.
  - intros S E R e T Hws H IH Hs R' Hext Hws'.
    apply typing_sub with (S := S); auto.
  - intros L T1 T2 e1 e2 E R Hws H1 IH1 Hb IH R' Hext Hws'.
    apply typing_let with (L := L) (T1 := T1); auto.
    intros x Hx. apply IH; auto.
    apply ty_wf_sig_push; auto.
    destruct (typing_regular _ _ _ _ (Hb x Hx)) as [? ?]; auto.
  - intros E R e T Hws H IH R' Hext Hws'.
    apply typing_box; auto.
  - intros E R e T Hws H IH R' Hext Hws'.
    apply typing_unbox; auto.
  - intros E R e1 e2 T Hws H1 IH1 H2 IH2 R' Hext Hws'.
    apply typing_set_box; auto.
  - intros E R l T Hwe Hws Hb R' Hext Hws'.
    apply typing_ref; auto.
  - intros E R e T H IH R' Hext Hws'.
    apply typing_seal; auto.
  - intros E R e T H IH R' Hext Hws'.
    apply typing_unbox_readonly; auto.
  - intros E R r T H IH R' Hext Hws'.
    apply typing_record; auto.
  - intros E R e a T H IH R' Hext Hws'.
    apply typing_record_read; auto.
  - intros E R e a T H IH R' Hext Hws'.
    apply typing_record_read_readonly; auto.
  - intros E R e1 a e2 T H1 IH1 H2 IH2 R' Hext Hws'.
    apply typing_record_write; auto.
  - intros E R Hwe Hws R' Hext Hws'.
    apply typing_record_empty; auto.
  - intros E R a e r T Tr Hn H1 IH1 H2 IH2 R' Hext Hws'.
    apply typing_record_exp; auto.
  - intros E R a l r T Tr Hn H1 IH1 Hb R' Hext Hws'.
    apply typing_record_ref; auto.
Qed.

Lemma typing_weakening_sig : forall E R R' e T,
  typing E R e T -> sig_ext R R' -> wf_sig E R' -> typing E R' e T.
Proof. intros. exact (proj1 ty_weakening_sig_mut _ _ _ _ H _ H0 H1). Qed.
Lemma typing_record_comp_weakening_sig : forall E R R' r T,
  typing_record_comp E R r T -> sig_ext R R' -> wf_sig E R' ->
  typing_record_comp E R' r T.
Proof. intros. exact (proj2 ty_weakening_sig_mut _ _ _ _ H _ H0 H1). Qed.

(** ---- weakening in the environment ---- *)

Lemma ty_wf_env_ext : forall G E0 F x b,
  wf_env (x ~ b ++ G ++ E0) -> wf_env (G ++ F ++ E0) ->
  x `notin` dom (G ++ F ++ E0) -> wf_env (x ~ b ++ G ++ F ++ E0).
Proof.
  intros G E0 F x b H1 H2 H3.
  destruct b.
  - apply ty_wf_env_inv_sub in H1 as [? [? ?]].
    apply wf_env_sub; auto.
    apply wf_typ_weakening; auto using wf_env_uniq.
  - apply ty_wf_env_inv_typ in H1 as [? [? ?]].
    apply wf_env_typ; auto.
    apply wf_typ_weakening; auto using wf_env_uniq.
Qed.

Lemma ty_weakening_mut :
  (forall E R e T, typing E R e T ->
     forall G E0 F, E = G ++ E0 -> wf_env (G ++ F ++ E0) ->
     typing (G ++ F ++ E0) R e T) /\
  (forall E R r T, typing_record_comp E R r T ->
     forall G E0 F, E = G ++ E0 -> wf_env (G ++ F ++ E0) ->
     typing_record_comp (G ++ F ++ E0) R r T).
Proof.
  apply ty_typing_mutind; cbv beta.
  - intros E R x T Hwe Hws Hb G E0 F ? Hw; subst.
    apply typing_var; auto.
    apply (wf_sig_weakening G E0 F); auto.
  - intros L E R V e1 T1 Hws Hb IH G E0 F ? Hw; subst.
    apply typing_abs with (L := L `union` dom (G ++ F ++ E0)).
    + apply (wf_sig_weakening G E0 F); auto.
    + intros x Hx.
      apply (IH x ltac:(fsetdec) (x ~ bind_typ V ++ G) E0 F); auto.
      apply ty_wf_env_ext; auto.
      destruct (typing_regular _ _ _ _ (Hb x ltac:(fsetdec))) as [? ?]; auto.
  - intros T1 E R e1 e2 T2 Hws H1 IH1 H2 IH2 G E0 F ? Hw; subst.
    apply typing_app with (T1 := T1).
    + apply (wf_sig_weakening G E0 F); auto.
    + apply IH1; auto.
    + apply IH2; auto.
  - intros L E R V e1 T1 Hws Hb IH G E0 F ? Hw; subst.
    apply typing_tabs with (L := L `union` dom (G ++ F ++ E0)).
    + apply (wf_sig_weakening G E0 F); auto.
    + intros x Hx.
      apply (IH x ltac:(fsetdec) (x ~ bind_sub V ++ G) E0 F); auto.
      apply ty_wf_env_ext; auto.
      destruct (typing_regular _ _ _ _ (Hb x ltac:(fsetdec))) as [? ?]; auto.
  - intros T1 E R e1 T T2 Hws H1 IH Hs G E0 F ? Hw; subst.
    apply typing_tapp with (T1 := T1).
    + apply (wf_sig_weakening G E0 F); auto.
    + apply IH; auto.
    + apply sub_weakening; auto.
  - intros S E R e T Hws H IH Hs G E0 F ? Hw; subst.
    apply typing_sub with (S := S).
    + apply (wf_sig_weakening G E0 F); auto.
    + apply IH; auto.
    + apply sub_weakening; auto.
  - intros L T1 T2 e1 e2 E R Hws H1 IH1 Hb IH G E0 F ? Hw; subst.
    apply typing_let with (L := L `union` dom (G ++ F ++ E0)) (T1 := T1).
    + apply (wf_sig_weakening G E0 F); auto.
    + apply IH1; auto.
    + intros x Hx.
      apply (IH x ltac:(fsetdec) (x ~ bind_typ T1 ++ G) E0 F); auto.
      apply ty_wf_env_ext; auto.
      destruct (typing_regular _ _ _ _ (Hb x ltac:(fsetdec))) as [? ?]; auto.
  - intros E R e T Hws H IH G E0 F ? Hw; subst.
    apply typing_box.
    + apply (wf_sig_weakening G E0 F); auto.
    + apply IH; auto.
  - intros E R e T Hws H IH G E0 F ? Hw; subst.
    apply typing_unbox.
    + apply (wf_sig_weakening G E0 F); auto.
    + apply IH; auto.
  - intros E R e1 e2 T Hws H1 IH1 H2 IH2 G E0 F ? Hw; subst.
    apply typing_set_box.
    + apply (wf_sig_weakening G E0 F); auto.
    + apply IH1; auto.
    + apply IH2; auto.
  - intros E R l T Hwe Hws Hb G E0 F ? Hw; subst.
    apply typing_ref; auto.
    apply (wf_sig_weakening G E0 F); auto.
  - intros E R e T H IH G E0 F ? Hw; subst.
    apply typing_seal; apply IH; auto.
  - intros E R e T H IH G E0 F ? Hw; subst.
    apply typing_unbox_readonly; apply IH; auto.
  - intros E R r T H IH G E0 F ? Hw; subst.
    apply typing_record; apply IH; auto.
  - intros E R e a T H IH G E0 F ? Hw; subst.
    apply typing_record_read; apply IH; auto.
  - intros E R e a T H IH G E0 F ? Hw; subst.
    apply typing_record_read_readonly; apply IH; auto.
  - intros E R e1 a e2 T H1 IH1 H2 IH2 G E0 F ? Hw; subst.
    apply typing_record_write; [apply IH1 | apply IH2]; auto.
  - intros E R Hwe Hws G E0 F ? Hw; subst.
    apply typing_record_empty; auto.
    apply (wf_sig_weakening G E0 F); auto.
  - intros E R a e r T Tr Hn H1 IH1 H2 IH2 G E0 F ? Hw; subst.
    apply typing_record_exp; [auto | apply IH1 | apply IH2]; auto.
  - intros E R a l r T Tr Hn H1 IH1 Hb G E0 F ? Hw; subst.
    apply typing_record_ref; auto.
Qed.

Lemma typing_weakening : forall G E F R e T,
  typing (G ++ E) R e T -> wf_env (G ++ F ++ E) ->
  typing (G ++ F ++ E) R e T.
Proof. intros. exact (proj1 ty_weakening_mut _ _ _ _ H G E F eq_refl H0). Qed.

Lemma ty_record_comp_weakening : forall G E F R r T,
  typing_record_comp (G ++ E) R r T -> wf_env (G ++ F ++ E) ->
  typing_record_comp (G ++ F ++ E) R r T.
Proof. intros. exact (proj2 ty_weakening_mut _ _ _ _ H G E F eq_refl H0). Qed.

(** ---- term substitution ---- *)

Lemma ty_binds_mid : forall F E0 x (b : binding) y c,
  uniq (F ++ x ~ b ++ E0) -> binds y c (F ++ x ~ b ++ E0) ->
  (y = x /\ c = b) \/ (y <> x /\ binds y c (F ++ E0)).
Proof.
  intros F E0 x b y c Hu Hb.
  apply binds_app_1 in Hb. destruct Hb as [Hb | Hb].
  - right. split.
    + apply binds_In in Hb. pose proof (fresh_mid_head _ _ _ _ _ Hu). intro; subst. fsetdec.
    + apply binds_app_2; auto.
  - apply binds_app_1 in Hb. destruct Hb as [Hb | Hb].
    + left. apply binds_one_iff in Hb. auto.
    + right. split.
      * apply binds_In in Hb. pose proof (fresh_mid_tail _ _ _ _ _ Hu). intro; subst. fsetdec.
      * apply binds_app_3; auto.
Qed.

Lemma ty_subst_ee_mut :
  (forall E R e T, typing E R e T ->
     forall F E0 x U u, E = F ++ x ~ bind_typ U ++ E0 -> typing E0 R u U ->
     typing (F ++ E0) R (subst_ee x u e) T) /\
  (forall E R r T, typing_record_comp E R r T ->
     forall F E0 x U u, E = F ++ x ~ bind_typ U ++ E0 -> typing E0 R u U ->
     typing_record_comp (F ++ E0) R (subst_ee_record x u r) T).
Proof.
  apply ty_typing_mutind; cbv beta.
  - intros E R y T Hwe Hws Hb F E0 x U u ? Hu; subst.
    destruct (ty_binds_mid _ _ _ _ _ _ (wf_env_uniq _ Hwe) Hb) as [[? ?] | [? ?]].
    + subst. simpl. destruct (x == x); [|congruence].
      match goal with H : bind_typ T = bind_typ U |- _ => inversion H; subst end.
      apply (typing_weakening nil E0 F); auto.
      apply (wf_env_strengthen_typ F E0 x U); auto.
    + simpl. destruct (y == x); [congruence|].
      apply typing_var.
      * apply (wf_env_strengthen_typ F E0 x U); auto.
      * apply (wf_sig_strengthen_typ F E0 x U); auto.
      * auto.
  - intros L E R V e1 T1 Hws Hb IH F E0 x U u ? Hu; subst.
    destruct (typing_regular _ _ _ _ Hu) as [? [? [Hexu ?]]].
    simpl. apply typing_abs with (L := L `union` singleton x).
    + apply (wf_sig_strengthen_typ F E0 x U); auto.
    + intros y Hy.
      rewrite subst_ee_open_ee_var by (auto; fsetdec).
      apply (IH y ltac:(fsetdec) (y ~ bind_typ V ++ F) E0 x U u); auto.
  - intros T1 E R e1 e2 T2 Hws H1 IH1 H2 IH2 F E0 x U u ? Hu; subst.
    simpl. apply typing_app with (T1 := T1).
    + apply (wf_sig_strengthen_typ F E0 x U); auto.
    + eapply IH1; eauto.
    + eapply IH2; eauto.
  - intros L E R V e1 T1 Hws Hb IH F E0 x U u ? Hu; subst.
    destruct (typing_regular _ _ _ _ Hu) as [? [? [Hexu ?]]].
    simpl. apply typing_tabs with (L := L).
    + apply (wf_sig_strengthen_typ F E0 x U); auto.
    + intros y Hy.
      rewrite subst_ee_open_te_var by auto.
      apply (IH y Hy (y ~ bind_sub V ++ F) E0 x U u); auto.
  - intros T1 E R e1 T T2 Hws H1 IH Hs F E0 x U u ? Hu; subst.
    simpl. apply typing_tapp with (T1 := T1).
    + apply (wf_sig_strengthen_typ F E0 x U); auto.
    + eapply IH; eauto.
    + apply (sub_strengthen_typ F E0 x U); auto.
  - intros S E R e T Hws H IH Hs F E0 x U u ? Hu; subst.
    apply typing_sub with (S := S).
    + apply (wf_sig_strengthen_typ F E0 x U); auto.
    + eapply IH; eauto.
    + apply (sub_strengthen_typ F E0 x U); auto.
  - intros L T1 T2 e1 e2 E R Hws H1 IH1 Hb IH F E0 x U u ? Hu; subst.
    destruct (typing_regular _ _ _ _ Hu) as [? [? [Hexu ?]]].
    simpl. apply typing_let with (L := L `union` singleton x) (T1 := T1).
    + apply (wf_sig_strengthen_typ F E0 x U); auto.
    + eapply IH1; eauto.
    + intros y Hy.
      rewrite subst_ee_open_ee_var by (auto; fsetdec).
      apply (IH y ltac:(fsetdec) (y ~ bind_typ T1 ++ F) E0 x U u); auto.
  - intros E R e T Hws H IH F E0 x U u ? Hu; subst.
    simpl. apply typing_box.
    + apply (wf_sig_strengthen_typ F E0 x U); auto.
    + eapply IH; eauto.
  - intros E R e T Hws H IH F E0 x U u ? Hu; subst.
    simpl. apply typing_unbox.
    + apply (wf_sig_strengthen_typ F E0 x U); auto.
    + eapply IH; eauto.
  - intros E R e1 e2 T Hws H1 IH1 H2 IH2 F E0 x U u ? Hu; subst.
    simpl. apply typing_set_box.
    + apply (wf_sig_strengthen_typ F E0 x U); auto.
    + eapply IH1; eauto.
    + eapply IH2; eauto.
  - intros E R l T Hwe Hws Hb F E0 x U u ? Hu; subst.
    simpl. apply typing_ref; auto.
    + apply (wf_env_strengthen_typ F E0 x U); auto.
    + apply (wf_sig_strengthen_typ F E0 x U); auto.
  - intros E R e T H IH F E0 x U u ? Hu; subst.
    simpl. apply typing_seal. eapply IH; eauto.
  - intros E R e T H IH F E0 x U u ? Hu; subst.
    simpl. apply typing_unbox_readonly. eapply IH; eauto.
  - intros E R r T H IH F E0 x U u ? Hu; subst.
    simpl. apply typing_record. eapply IH; eauto.
  - intros E R e a T H IH F E0 x U u ? Hu; subst.
    simpl. apply typing_record_read. eapply IH; eauto.
  - intros E R e a T H IH F E0 x U u ? Hu; subst.
    simpl. apply typing_record_read_readonly. eapply IH; eauto.
  - intros E R e1 a e2 T H1 IH1 H2 IH2 F E0 x U u ? Hu; subst.
    simpl. apply typing_record_write; [eapply IH1 | eapply IH2]; eauto.
  - intros E R Hwe Hws F E0 x U u ? Hu; subst.
    simpl. apply typing_record_empty.
    + apply (wf_env_strengthen_typ F E0 x U); auto.
    + apply (wf_sig_strengthen_typ F E0 x U); auto.
  - intros E R a e r T Tr Hn H1 IH1 H2 IH2 F E0 x U u ? Hu; subst.
    simpl. apply typing_record_exp.
    + rewrite ty_record_dom_subst_ee; auto.
    + eapply IH1; eauto.
    + eapply IH2; eauto.
  - intros E R a l r T Tr Hn H1 IH1 Hb F E0 x U u ? Hu; subst.
    simpl. apply typing_record_ref; auto.
    + rewrite ty_record_dom_subst_ee; auto.
    + eapply IH1; eauto.
Qed.

Lemma typing_subst_ee : forall F E R x U e u T,
  typing (F ++ x ~ bind_typ U ++ E) R e T -> typing E R u U ->
  typing (F ++ E) R (subst_ee x u e) T.
Proof.
  intros. exact (proj1 ty_subst_ee_mut _ _ _ _ H F E x U u eq_refl H0).
Qed.

(** ---- type substitution ---- *)

Lemma ty_wf_sig_subst_ctx : forall F Q E0 Z P0 R,
  wf_env (F ++ Z ~ bind_sub Q ++ E0) -> sub E0 P0 Q -> wf_sig E0 R ->
  wf_sig (map (subst_tb Z P0) F ++ E0) R.
Proof.
  intros F Q E0 Z P0 R Hwe Hs Hws.
  destruct (sub_regular _ _ _ Hs) as [_ [HP _]].
  pose proof (wf_env_subst_tb _ _ _ _ _ Hwe HP) as Hw'.
  apply (wf_sig_weakening nil E0 (map (subst_tb Z P0) F) R); simpl; auto.
Qed.

Lemma ty_subst_te_mut :
  (forall E R e T, typing E R e T ->
     forall F Q E0 Z P0, E = F ++ Z ~ bind_sub Q ++ E0 -> sub E0 P0 Q ->
     wf_sig E0 R ->
     typing (map (subst_tb Z P0) F ++ E0) R (subst_te Z P0 e) (subst_tt Z P0 T)) /\
  (forall E R r T, typing_record_comp E R r T ->
     forall F Q E0 Z P0, E = F ++ Z ~ bind_sub Q ++ E0 -> sub E0 P0 Q ->
     wf_sig E0 R ->
     typing_record_comp (map (subst_tb Z P0) F ++ E0) R (subst_te_record Z P0 r)
       (subst_tt Z P0 T)).
Proof.
  apply ty_typing_mutind; cbv beta.
  - intros E R y T Hwe Hws Hb F Q E0 Z P0 ? Hs Hws0; subst.
    destruct (sub_regular _ _ _ Hs) as [HwE0 [HP _]].
    assert (HZ : Z `notin` dom E0)
      by (apply (fresh_mid_tail _ _ _ _ _ (wf_env_uniq _ Hwe))).
    simpl.
    destruct (ty_binds_mid _ _ _ _ _ _ (wf_env_uniq _ Hwe) Hb) as [[? ?] | [? ?]].
    + discriminate.
    + apply typing_var.
      * apply (wf_env_subst_tb _ Q); auto.
      * eapply ty_wf_sig_subst_ctx; eauto.
      * apply binds_app_1 in H0. destruct H0 as [H0 | H0].
        -- apply binds_app_2.
           apply (binds_map_2 _ _ (subst_tb Z P0)) in H0. exact H0.
        -- rewrite (ty_wf_typ_subst_id Z P0 E0 T) by (eauto using ty_wf_env_binds_typ).
           apply binds_app_3; auto.
  - intros L E R V e1 T1 Hws Hb IH F Q E0 Z P0 ? Hs Hws0; subst.
    destruct (sub_regular _ _ _ Hs) as [HwE0 [HP _]].
    assert (Htp : type P0) by (eapply wf_typ_type; eauto).
    simpl. apply typing_abs with (L := L `union` singleton Z).
    + eapply ty_wf_sig_subst_ctx; eauto using wf_sig_wf_env.
    + intros y Hy.
      rewrite subst_te_open_ee_var.
      apply (IH y ltac:(fsetdec) (y ~ bind_typ V ++ F) Q E0 Z P0); auto.
  - intros T1 E R e1 e2 T2 Hws H1 IH1 H2 IH2 F Q E0 Z P0 ? Hs Hws0; subst.
    simpl. apply typing_app with (T1 := subst_tt Z P0 T1).
    + eapply ty_wf_sig_subst_ctx; eauto using wf_sig_wf_env.
    + eapply IH1; eauto.
    + eapply IH2; eauto.
  - intros L E R V e1 T1 Hws Hb IH F Q E0 Z P0 ? Hs Hws0; subst.
    destruct (sub_regular _ _ _ Hs) as [HwE0 [HP _]].
    assert (Htp : type P0) by (eapply wf_typ_type; eauto).
    simpl. apply typing_tabs with (L := L `union` singleton Z).
    + eapply ty_wf_sig_subst_ctx; eauto using wf_sig_wf_env.
    + intros y Hy.
      rewrite subst_te_open_te_var by (auto; fsetdec).
      rewrite subst_tt_open_tt_var by (auto; fsetdec).
      apply (IH y ltac:(fsetdec) (y ~ bind_sub V ++ F) Q E0 Z P0); auto.
  - intros T1 E R e1 T T2 Hws H1 IH Hs' F Q E0 Z P0 ? Hs Hws0; subst.
    destruct (sub_regular _ _ _ Hs) as [HwE0 [HP _]].
    assert (Htp : type P0) by (eapply wf_typ_type; eauto).
    simpl. rewrite ty_subst_tt_open_tt by auto.
    apply typing_tapp with (T1 := subst_tt Z P0 T1).
    + eapply ty_wf_sig_subst_ctx; eauto using wf_sig_wf_env.
    + eapply IH; eauto.
    + eapply sub_subst; eauto.
  - intros S E R e T Hws H IH Hs' F Q E0 Z P0 ? Hs Hws0; subst.
    apply typing_sub with (S := subst_tt Z P0 S).
    + eapply ty_wf_sig_subst_ctx; eauto using wf_sig_wf_env.
    + eapply IH; eauto.
    + eapply sub_subst; eauto.
  - intros L T1 T2 e1 e2 E R Hws H1 IH1 Hb IH F Q E0 Z P0 ? Hs Hws0; subst.
    destruct (sub_regular _ _ _ Hs) as [HwE0 [HP _]].
    assert (Htp : type P0) by (eapply wf_typ_type; eauto).
    simpl. apply typing_let with (L := L `union` singleton Z) (T1 := subst_tt Z P0 T1).
    + eapply ty_wf_sig_subst_ctx; eauto using wf_sig_wf_env.
    + eapply IH1; eauto.
    + intros y Hy.
      rewrite subst_te_open_ee_var.
      apply (IH y ltac:(fsetdec) (y ~ bind_typ T1 ++ F) Q E0 Z P0); auto.
  - intros E R e T Hws H IH F Q E0 Z P0 ? Hs Hws0; subst.
    simpl. apply typing_box.
    + eapply ty_wf_sig_subst_ctx; eauto using wf_sig_wf_env.
    + eapply IH; eauto.
  - intros E R e T Hws H IH F Q E0 Z P0 ? Hs Hws0; subst.
    simpl. apply typing_unbox.
    + eapply ty_wf_sig_subst_ctx; eauto using wf_sig_wf_env.
    + eapply IH; eauto.
  - intros E R e1 e2 T Hws H1 IH1 H2 IH2 F Q E0 Z P0 ? Hs Hws0; subst.
    simpl. apply typing_set_box.
    + eapply ty_wf_sig_subst_ctx; eauto using wf_sig_wf_env.
    + eapply IH1; eauto.
    + eapply IH2; eauto.
  - intros E R l T Hwe Hws Hb F Q E0 Z P0 ? Hs Hws0; subst.
    destruct (sub_regular _ _ _ Hs) as [HwE0 [HP _]].
    assert (HZ : Z `notin` dom E0)
      by (apply (fresh_mid_tail _ _ _ _ _ (wf_env_uniq _ Hwe))).
    simpl. rewrite (ty_wf_sig_subst_id Z P0 E0 R l T) by auto.
    apply typing_ref; auto.
    + apply (wf_env_subst_tb _ Q); auto.
    + eapply ty_wf_sig_subst_ctx; eauto.
  - intros E R e T H IH F Q E0 Z P0 ? Hs Hws0; subst.
    simpl. apply typing_seal. eapply IH; eauto.
  - intros E R e T H IH F Q E0 Z P0 ? Hs Hws0; subst.
    simpl. apply typing_unbox_readonly. eapply IH; eauto.
  - intros E R r T H IH F Q E0 Z P0 ? Hs Hws0; subst.
    simpl. apply typing_record. eapply IH; eauto.
  - intros E R e a T H IH F Q E0 Z P0 ? Hs Hws0; subst.
    simpl. apply typing_record_read. eapply IH; eauto.
  - intros E R e a T H IH F Q E0 Z P0 ? Hs Hws0; subst.
    simpl. apply typing_record_read_readonly. eapply IH; eauto.
  - intros E R e1 a e2 T H1 IH1 H2 IH2 F Q E0 Z P0 ? Hs Hws0; subst.
    simpl. apply typing_record_write; [eapply IH1 | eapply IH2]; eauto.
  - intros E R Hwe Hws F Q E0 Z P0 ? Hs Hws0; subst.
    simpl. apply typing_record_empty.
    + apply (wf_env_subst_tb _ Q); auto. destruct (sub_regular _ _ _ Hs) as [_ [? _]]; auto.
    + eapply ty_wf_sig_subst_ctx; eauto.
  - intros E R a e r T Tr Hn H1 IH1 H2 IH2 F Q E0 Z P0 ? Hs Hws0; subst.
    simpl. apply typing_record_exp.
    + rewrite ty_record_dom_subst_te; auto.
    + eapply IH1; eauto.
    + eapply IH2; eauto.
  - intros E R a l r T Tr Hn H1 IH1 Hb F Q E0 Z P0 ? Hs Hws0; subst.
    destruct (typing_record_comp_regular _ _ _ _ H1) as [Hwe _].
    assert (HZ : Z `notin` dom E0)
      by (apply (fresh_mid_tail _ _ _ _ _ (wf_env_uniq _ Hwe))).
    simpl. rewrite (ty_wf_sig_subst_id Z P0 E0 R l T) by auto.
    apply typing_record_ref; auto.
    + rewrite ty_record_dom_subst_te; auto.
    + eapply IH1; eauto.
Qed.

Lemma typing_subst_te : forall F Q E R Z P e T,
  typing (F ++ Z ~ bind_sub Q ++ E) R e T -> sub E P Q -> wf_sig E R ->
  typing (map (subst_tb Z P) F ++ E) R (subst_te Z P e) (subst_tt Z P T).
Proof.
  intros. exact (proj1 ty_subst_te_mut _ _ _ _ H F Q E Z P eq_refl H0 H1).
Qed.

(** ---- inversion lemmas ---- *)

Lemma ty_sub_trans_l : forall E A B C, sub E A B -> sub E B C -> sub E A C.
Proof. intros. eapply sub_trans; eauto. Qed.

Lemma ty_inv_abs_aux : forall E R e T, typing E R e T ->
  wf_env E -> wf_typ E T -> forall V e1, e = exp_abs V e1 ->
  exists T1 (L : atoms), sub E (typ_arrow V T1) T /\
    forall x : atom, x `notin` L ->
      typing (x ~ bind_typ V ++ E) R (open_ee e1 x) T1.
Proof.
  intros E R e T H. induction H as [E R x T Hwe Hws Hb | L E R V e1 T1 Hws Hb IH | T1 E R e1 e2 T2 Hws H1 IH1 H2 IH2 | L E R V e1 T1 Hws Hb IH | T1 E R e1 T T2 Hws H1 IH1 Hs | S E R e T Hws H IH Hs | L T1 T2 e1 e2 E R Hws H1 IH1 Hb IH | E R e T Hws H IH | E R e T Hws H IH | E R e1 e2 T Hws H1 IH1 H2 IH2 | E R l T Hwe Hws Hb | E R e T H IH | E R e T H IH | E R r T H | E R e a T H IH | E R e a T H IH | E R e1 a e2 T H1 IH1 H2 IH2];
    intros Hwe0 HwT V0 e0 Heq; try discriminate.
  - inversion Heq; subst. exists T1, L. split; [apply sub_refl; auto | exact Hb].
  - destruct (typing_regular _ _ _ _ H) as [_ [_ [_ HwS]]].
    destruct (IH Hwe0 HwS V0 e0 Heq) as [T1 [L [Hs1 Hb1]]].
    exists T1, L. split; [eapply sub_trans; eauto | auto].
Qed.

Lemma typing_inv_abs : forall E R V e1 T,
  typing E R (exp_abs V e1) T ->
  exists T1 (L : atoms), sub E (typ_arrow V T1) T /\
    forall x : atom, x `notin` L ->
      typing (x ~ bind_typ V ++ E) R (open_ee e1 x) T1.
Proof.
  intros. destruct (typing_regular _ _ _ _ H) as [? [? [? ?]]].
  eapply ty_inv_abs_aux; eauto.
Qed.

Lemma ty_inv_tabs_aux : forall E R e T, typing E R e T ->
  wf_env E -> wf_typ E T -> forall V e1, e = exp_tabs V e1 ->
  exists T1 (L : atoms), sub E (typ_all V T1) T /\
    forall X : atom, X `notin` L ->
      typing (X ~ bind_sub V ++ E) R (open_te e1 X) (open_tt T1 X).
Proof.
  intros E R e T H. induction H as [E R x T Hwe Hws Hb | L E R V e1 T1 Hws Hb IH | T1 E R e1 e2 T2 Hws H1 IH1 H2 IH2 | L E R V e1 T1 Hws Hb IH | T1 E R e1 T T2 Hws H1 IH1 Hs | S E R e T Hws H IH Hs | L T1 T2 e1 e2 E R Hws H1 IH1 Hb IH | E R e T Hws H IH | E R e T Hws H IH | E R e1 e2 T Hws H1 IH1 H2 IH2 | E R l T Hwe Hws Hb | E R e T H IH | E R e T H IH | E R r T H | E R e a T H IH | E R e a T H IH | E R e1 a e2 T H1 IH1 H2 IH2];
    intros Hwe0 HwT V0 e0 Heq; try discriminate.
  - inversion Heq; subst. exists T1, L. split; [apply sub_refl; auto | exact Hb].
  - destruct (typing_regular _ _ _ _ H) as [_ [_ [_ HwS]]].
    destruct (IH Hwe0 HwS V0 e0 Heq) as [T1 [L [Hs1 Hb1]]].
    exists T1, L. split; [eapply sub_trans; eauto | auto].
Qed.

Lemma typing_inv_tabs : forall E R V e1 T,
  typing E R (exp_tabs V e1) T ->
  exists T1 (L : atoms), sub E (typ_all V T1) T /\
    forall X : atom, X `notin` L ->
      typing (X ~ bind_sub V ++ E) R (open_te e1 X) (open_tt T1 X).
Proof.
  intros. destruct (typing_regular _ _ _ _ H) as [? [? [? ?]]].
  eapply ty_inv_tabs_aux; eauto.
Qed.

Lemma ty_inv_app_aux : forall E R e T, typing E R e T ->
  wf_env E -> wf_typ E T -> forall a b, e = exp_app a b ->
  exists T1 T2, typing E R a (typ_arrow T1 T2) /\ typing E R b T1 /\ sub E T2 T.
Proof.
  intros E R e T H. induction H as [E R x T Hwe Hws Hb | L E R V e1 T1 Hws Hb IH | T1 E R e1 e2 T2 Hws H1 IH1 H2 IH2 | L E R V e1 T1 Hws Hb IH | T1 E R e1 T T2 Hws H1 IH1 Hs | S E R e T Hws H IH Hs | L T1 T2 e1 e2 E R Hws H1 IH1 Hb IH | E R e T Hws H IH | E R e T Hws H IH | E R e1 e2 T Hws H1 IH1 H2 IH2 | E R l T Hwe Hws Hb | E R e T H IH | E R e T H IH | E R r T H | E R e a T H IH | E R e a T H IH | E R e1 a e2 T H1 IH1 H2 IH2];
    intros Hwe0 HwT V0 e0 Heq; try discriminate.
  - inversion Heq; subst. exists T1, T2. split; [auto | split; [auto | apply sub_refl; auto]].
  - destruct (typing_regular _ _ _ _ H) as [_ [_ [_ HwS]]].
    destruct (IH Hwe0 HwS V0 e0 Heq) as [T1 [T2 [Ha [Hb1 Hs1]]]].
    exists T1, T2. split; [auto | split; [auto | eapply sub_trans; eauto]].
Qed.

Lemma typing_inv_app : forall E R a b T,
  typing E R (exp_app a b) T ->
  exists T1 T2, typing E R a (typ_arrow T1 T2) /\ typing E R b T1 /\ sub E T2 T.
Proof.
  intros. destruct (typing_regular _ _ _ _ H) as [? [? [? ?]]].
  eapply ty_inv_app_aux; eauto.
Qed.

Lemma ty_inv_tapp_aux : forall E R e T, typing E R e T ->
  wf_env E -> wf_typ E T -> forall a U, e = exp_tapp a U ->
  exists T1 T2, typing E R a (typ_all T1 T2) /\ sub E U T1 /\
                sub E (open_tt T2 U) T.
Proof.
  intros E R e T H. induction H as [E R x T Hwe Hws Hb | L E R V e1 T1 Hws Hb IH | T1 E R e1 e2 T2 Hws H1 IH1 H2 IH2 | L E R V e1 T1 Hws Hb IH | T1 E R e1 T T2 Hws H1 IH1 Hs | S E R e T Hws H IH Hs | L T1 T2 e1 e2 E R Hws H1 IH1 Hb IH | E R e T Hws H IH | E R e T Hws H IH | E R e1 e2 T Hws H1 IH1 H2 IH2 | E R l T Hwe Hws Hb | E R e T H IH | E R e T H IH | E R r T H | E R e a T H IH | E R e a T H IH | E R e1 a e2 T H1 IH1 H2 IH2];
    intros Hwe0 HwT V0 e0 Heq; try discriminate.
  - inversion Heq; subst. exists T1, T2. split; [auto | split; [auto | apply sub_refl; auto]].
  - destruct (typing_regular _ _ _ _ H) as [_ [_ [_ HwS]]].
    destruct (IH Hwe0 HwS V0 e0 Heq) as [T1 [T2 [Ha [Hb1 Hs1]]]].
    exists T1, T2. split; [auto | split; [auto | eapply sub_trans; eauto]].
Qed.

Lemma typing_inv_tapp : forall E R a U T,
  typing E R (exp_tapp a U) T ->
  exists T1 T2, typing E R a (typ_all T1 T2) /\ sub E U T1 /\
                sub E (open_tt T2 U) T.
Proof.
  intros. destruct (typing_regular _ _ _ _ H) as [? [? [? ?]]].
  eapply ty_inv_tapp_aux; eauto.
Qed.

Lemma ty_inv_let_aux : forall E R e T, typing E R e T ->
  wf_env E -> wf_typ E T -> forall a b, e = exp_let a b ->
  exists T1 T2 (L : atoms), typing E R a T1 /\ sub E T2 T /\
    forall x : atom, x `notin` L ->
      typing (x ~ bind_typ T1 ++ E) R (open_ee b x) T2.
Proof.
  intros E R e T H. induction H as [E R x T Hwe Hws Hb | L E R V e1 T1 Hws Hb IH | T1 E R e1 e2 T2 Hws H1 IH1 H2 IH2 | L E R V e1 T1 Hws Hb IH | T1 E R e1 T T2 Hws H1 IH1 Hs | S E R e T Hws H IH Hs | L T1 T2 e1 e2 E R Hws H1 IH1 Hb IH | E R e T Hws H IH | E R e T Hws H IH | E R e1 e2 T Hws H1 IH1 H2 IH2 | E R l T Hwe Hws Hb | E R e T H IH | E R e T H IH | E R r T H | E R e a T H IH | E R e a T H IH | E R e1 a e2 T H1 IH1 H2 IH2];
    intros Hwe0 HwT V0 e0 Heq; try discriminate.
  - destruct (typing_regular _ _ _ _ H) as [_ [_ [_ HwS]]].
    destruct (IH Hwe0 HwS V0 e0 Heq) as [T1 [T2 [L [Ha [Hs1 Hb1]]]]].
    exists T1, T2, L. split; [auto | split; [eapply sub_trans; eauto | auto]].
  - inversion Heq; subst. exists T1, T2, L. split; [auto | split; [apply sub_refl; auto | auto]].

Qed.

Lemma typing_inv_let : forall E R a b T,
  typing E R (exp_let a b) T ->
  exists T1 T2 (L : atoms), typing E R a T1 /\ sub E T2 T /\
    forall x : atom, x `notin` L ->
      typing (x ~ bind_typ T1 ++ E) R (open_ee b x) T2.
Proof.
  intros. destruct (typing_regular _ _ _ _ H) as [? [? [? ?]]].
  eapply ty_inv_let_aux; eauto.
Qed.

Lemma ty_inv_box_aux : forall E R e T, typing E R e T ->
  wf_env E -> wf_typ E T -> forall a, e = exp_box a ->
  exists T1, typing E R a T1 /\ sub E (typ_box T1) T.
Proof.
  intros E R e T H. induction H as [E R x T Hwe Hws Hb | L E R V e1 T1 Hws Hb IH | T1 E R e1 e2 T2 Hws H1 IH1 H2 IH2 | L E R V e1 T1 Hws Hb IH | T1 E R e1 T T2 Hws H1 IH1 Hs | S E R e T Hws H IH Hs | L T1 T2 e1 e2 E R Hws H1 IH1 Hb IH | E R e T Hws H IH | E R e T Hws H IH | E R e1 e2 T Hws H1 IH1 H2 IH2 | E R l T Hwe Hws Hb | E R e T H IH | E R e T H IH | E R r T H | E R e a T H IH | E R e a T H IH | E R e1 a e2 T H1 IH1 H2 IH2];
    intros Hwe0 HwT V0 Heq; try discriminate.
  - destruct (typing_regular _ _ _ _ H) as [_ [_ [_ HwS]]].
    destruct (IH Hwe0 HwS V0 Heq) as [T1 [Ha Hs1]].
    exists T1. split; [auto | eapply sub_trans; eauto].
  - inversion Heq; subst. exists T. split; [auto | apply sub_refl; auto].

Qed.

Lemma typing_inv_box : forall E R a T,
  typing E R (exp_box a) T ->
  exists T1, typing E R a T1 /\ sub E (typ_box T1) T.
Proof.
  intros. destruct (typing_regular _ _ _ _ H) as [? [? [? ?]]].
  eapply ty_inv_box_aux; eauto.
Qed.

Lemma ty_inv_unbox_aux : forall E R e T, typing E R e T ->
  wf_env E -> wf_typ E T -> forall a, e = exp_unbox a ->
  (exists T1, typing E R a (typ_box T1) /\ sub E T1 T) \/
  (exists T1, typing E R a (typ_mut mut_readonly (typ_box T1)) /\
              sub E (typ_mut mut_readonly T1) T).
Proof.
  intros E R e T H. induction H as [E R x T Hwe Hws Hb | L E R V e1 T1 Hws Hb IH | T1 E R e1 e2 T2 Hws H1 IH1 H2 IH2 | L E R V e1 T1 Hws Hb IH | T1 E R e1 T T2 Hws H1 IH1 Hs | S E R e T Hws H IH Hs | L T1 T2 e1 e2 E R Hws H1 IH1 Hb IH | E R e T Hws H IH | E R e T Hws H IH | E R e1 e2 T Hws H1 IH1 H2 IH2 | E R l T Hwe Hws Hb | E R e T H IH | E R e T H IH | E R r T H | E R e a T H IH | E R e a T H IH | E R e1 a e2 T H1 IH1 H2 IH2];
    intros Hwe0 HwT V0 Heq; try discriminate.
  - destruct (typing_regular _ _ _ _ H) as [_ [_ [_ HwS]]].
    destruct (IH Hwe0 HwS V0 Heq) as [[T1 [Ha Hs1]] | [T1 [Ha Hs1]]].
    + left. exists T1. split; [auto | eapply sub_trans; eauto].
    + right. exists T1. split; [auto | eapply sub_trans; eauto].
  - inversion Heq; subst. left. exists T. split; [auto | apply sub_refl; auto].
  - inversion Heq; subst. right. exists T. split; [auto | apply sub_refl; auto].

Qed.

Lemma typing_inv_unbox : forall E R a T,
  typing E R (exp_unbox a) T ->
  (exists T1, typing E R a (typ_box T1) /\ sub E T1 T) \/
  (exists T1, typing E R a (typ_mut mut_readonly (typ_box T1)) /\
              sub E (typ_mut mut_readonly T1) T).
Proof.
  intros. destruct (typing_regular _ _ _ _ H) as [? [? [? ?]]].
  eapply ty_inv_unbox_aux; eauto.
Qed.

Lemma ty_inv_set_box_aux : forall E R e T, typing E R e T ->
  wf_env E -> wf_typ E T -> forall a b, e = exp_set_box a b ->
  exists T1, typing E R a (typ_box T1) /\ typing E R b T1 /\ sub E T1 T.
Proof.
  intros E R e T H. induction H as [E R x T Hwe Hws Hb | L E R V e1 T1 Hws Hb IH | T1 E R e1 e2 T2 Hws H1 IH1 H2 IH2 | L E R V e1 T1 Hws Hb IH | T1 E R e1 T T2 Hws H1 IH1 Hs | S E R e T Hws H IH Hs | L T1 T2 e1 e2 E R Hws H1 IH1 Hb IH | E R e T Hws H IH | E R e T Hws H IH | E R e1 e2 T Hws H1 IH1 H2 IH2 | E R l T Hwe Hws Hb | E R e T H IH | E R e T H IH | E R r T H | E R e a T H IH | E R e a T H IH | E R e1 a e2 T H1 IH1 H2 IH2];
    intros Hwe0 HwT V0 e0 Heq; try discriminate.
  - destruct (typing_regular _ _ _ _ H) as [_ [_ [_ HwS]]].
    destruct (IH Hwe0 HwS V0 e0 Heq) as [T1 [Ha [Hb1 Hs1]]].
    exists T1. split; [auto | split; [auto | eapply sub_trans; eauto]].
  - inversion Heq; subst. exists T. split; [auto | split; [auto | apply sub_refl; auto]].

Qed.

Lemma typing_inv_set_box : forall E R a b T,
  typing E R (exp_set_box a b) T ->
  exists T1, typing E R a (typ_box T1) /\ typing E R b T1 /\ sub E T1 T.
Proof.
  intros. destruct (typing_regular _ _ _ _ H) as [? [? [? ?]]].
  eapply ty_inv_set_box_aux; eauto.
Qed.

Lemma ty_inv_ref_aux : forall E R e T, typing E R e T ->
  wf_env E -> wf_typ E T -> forall l, e = exp_ref l ->
  exists T1, Signatures.binds l (bind_sig T1) R /\ sub E (typ_box T1) T.
Proof.
  intros E R e T H. induction H as [E R x T Hwe Hws Hb | L E R V e1 T1 Hws Hb IH | T1 E R e1 e2 T2 Hws H1 IH1 H2 IH2 | L E R V e1 T1 Hws Hb IH | T1 E R e1 T T2 Hws H1 IH1 Hs | S E R e T Hws H IH Hs | L T1 T2 e1 e2 E R Hws H1 IH1 Hb IH | E R e T Hws H IH | E R e T Hws H IH | E R e1 e2 T Hws H1 IH1 H2 IH2 | E R l T Hwe Hws Hb | E R e T H IH | E R e T H IH | E R r T H | E R e a T H IH | E R e a T H IH | E R e1 a e2 T H1 IH1 H2 IH2];
    intros Hwe0 HwT V0 Heq; try discriminate.
  - destruct (typing_regular _ _ _ _ H) as [_ [_ [_ HwS]]].
    destruct (IH Hwe0 HwS V0 Heq) as [T1 [Ha Hs1]].
    exists T1. split; [auto | eapply sub_trans; eauto].
  - inversion Heq; subst. exists T. split; [auto | apply sub_refl; auto].

Qed.

Lemma typing_inv_ref : forall E R l T,
  typing E R (exp_ref l) T ->
  exists T1, Signatures.binds l (bind_sig T1) R /\ sub E (typ_box T1) T.
Proof.
  intros. destruct (typing_regular _ _ _ _ H) as [? [? [? ?]]].
  eapply ty_inv_ref_aux; eauto.
Qed.

Lemma ty_inv_seal_aux : forall E R e T, typing E R e T ->
  wf_env E -> wf_typ E T -> forall a, e = exp_seal a ->
  exists T1, typing E R a T1 /\ sub E (typ_mut mut_readonly T1) T.
Proof.
  intros E R e T H. induction H as [E R x T Hwe Hws Hb | L E R V e1 T1 Hws Hb IH | T1 E R e1 e2 T2 Hws H1 IH1 H2 IH2 | L E R V e1 T1 Hws Hb IH | T1 E R e1 T T2 Hws H1 IH1 Hs | S E R e T Hws H IH Hs | L T1 T2 e1 e2 E R Hws H1 IH1 Hb IH | E R e T Hws H IH | E R e T Hws H IH | E R e1 e2 T Hws H1 IH1 H2 IH2 | E R l T Hwe Hws Hb | E R e T H IH | E R e T H IH | E R r T H | E R e a T H IH | E R e a T H IH | E R e1 a e2 T H1 IH1 H2 IH2];
    intros Hwe0 HwT V0 Heq; try discriminate.
  - destruct (typing_regular _ _ _ _ H) as [_ [_ [_ HwS]]].
    destruct (IH Hwe0 HwS V0 Heq) as [T1 [Ha Hs1]].
    exists T1. split; [auto | eapply sub_trans; eauto].
  - inversion Heq; subst. exists T. split; [auto | apply sub_refl; auto].

Qed.

Lemma typing_inv_seal : forall E R a T,
  typing E R (exp_seal a) T ->
  exists T1, typing E R a T1 /\ sub E (typ_mut mut_readonly T1) T.
Proof.
  intros. destruct (typing_regular _ _ _ _ H) as [? [? [? ?]]].
  eapply ty_inv_seal_aux; eauto.
Qed.

Lemma ty_inv_record_aux : forall E R e T, typing E R e T ->
  wf_env E -> wf_typ E T -> forall r, e = exp_record r ->
  exists Tc, typing_record_comp E R r Tc /\ sub E Tc T.
Proof.
  intros E R e T H. induction H as [E R x T Hwe Hws Hb | L E R V e1 T1 Hws Hb IH | T1 E R e1 e2 T2 Hws H1 IH1 H2 IH2 | L E R V e1 T1 Hws Hb IH | T1 E R e1 T T2 Hws H1 IH1 Hs | S E R e T Hws H IH Hs | L T1 T2 e1 e2 E R Hws H1 IH1 Hb IH | E R e T Hws H IH | E R e T Hws H IH | E R e1 e2 T Hws H1 IH1 H2 IH2 | E R l T Hwe Hws Hb | E R e T H IH | E R e T H IH | E R r T H | E R e a T H IH | E R e a T H IH | E R e1 a e2 T H1 IH1 H2 IH2];
    intros Hwe0 HwT V0 Heq; try discriminate.
  - destruct (typing_regular _ _ _ _ H) as [_ [_ [_ HwS]]].
    destruct (IH Hwe0 HwS V0 Heq) as [T1 [Ha Hs1]].
    exists T1. split; [auto | eapply sub_trans; eauto].
  - inversion Heq; subst. exists T. split; [auto | apply sub_refl; auto].

Qed.

Lemma typing_inv_record : forall E R r T,
  typing E R (exp_record r) T ->
  exists Tc, typing_record_comp E R r Tc /\ sub E Tc T.
Proof.
  intros. destruct (typing_regular _ _ _ _ H) as [? [? [? ?]]].
  eapply ty_inv_record_aux; eauto.
Qed.

Lemma ty_inv_record_read_aux : forall E R e T, typing E R e T ->
  wf_env E -> wf_typ E T -> forall a x, e = exp_record_read a x ->
  (exists T1, typing E R a (typ_record x T1) /\ sub E T1 T) \/
  (exists T1, typing E R a (typ_mut mut_readonly (typ_record x T1)) /\
              sub E (typ_mut mut_readonly T1) T).
Proof.
  intros E R e T H. induction H as [E R x T Hwe Hws Hb | L E R V e1 T1 Hws Hb IH | T1 E R e1 e2 T2 Hws H1 IH1 H2 IH2 | L E R V e1 T1 Hws Hb IH | T1 E R e1 T T2 Hws H1 IH1 Hs | S E R e T Hws H IH Hs | L T1 T2 e1 e2 E R Hws H1 IH1 Hb IH | E R e T Hws H IH | E R e T Hws H IH | E R e1 e2 T Hws H1 IH1 H2 IH2 | E R l T Hwe Hws Hb | E R e T H IH | E R e T H IH | E R r T H | E R e a T H IH | E R e a T H IH | E R e1 a e2 T H1 IH1 H2 IH2];
    intros Hwe0 HwT V0 x0 Heq; try discriminate.
  - destruct (typing_regular _ _ _ _ H) as [_ [_ [_ HwS]]].
    destruct (IH Hwe0 HwS V0 x0 Heq) as [[T1 [Ha Hs1]] | [T1 [Ha Hs1]]].
    + left. exists T1. split; [auto | eapply sub_trans; eauto].
    + right. exists T1. split; [auto | eapply sub_trans; eauto].
  - inversion Heq; subst. left. exists T. split; [auto | apply sub_refl; auto].
  - inversion Heq; subst. right. exists T. split; [auto | apply sub_refl; auto].

Qed.

Lemma typing_inv_record_read : forall E R a x T,
  typing E R (exp_record_read a x) T ->
  (exists T1, typing E R a (typ_record x T1) /\ sub E T1 T) \/
  (exists T1, typing E R a (typ_mut mut_readonly (typ_record x T1)) /\
              sub E (typ_mut mut_readonly T1) T).
Proof.
  intros. destruct (typing_regular _ _ _ _ H) as [? [? [? ?]]].
  eapply ty_inv_record_read_aux; eauto.
Qed.

Lemma ty_inv_record_write_aux : forall E R e T, typing E R e T ->
  wf_env E -> wf_typ E T -> forall a x b, e = exp_record_write a x b ->
  exists T1, typing E R a (typ_record x T1) /\ typing E R b T1 /\ sub E T1 T.
Proof.
  intros E R e T H. induction H as [E R x T Hwe Hws Hb | L E R V e1 T1 Hws Hb IH | T1 E R e1 e2 T2 Hws H1 IH1 H2 IH2 | L E R V e1 T1 Hws Hb IH | T1 E R e1 T T2 Hws H1 IH1 Hs | S E R e T Hws H IH Hs | L T1 T2 e1 e2 E R Hws H1 IH1 Hb IH | E R e T Hws H IH | E R e T Hws H IH | E R e1 e2 T Hws H1 IH1 H2 IH2 | E R l T Hwe Hws Hb | E R e T H IH | E R e T H IH | E R r T H | E R e a T H IH | E R e a T H IH | E R e1 a e2 T H1 IH1 H2 IH2];
    intros Hwe0 HwT V0 x0 e0 Heq; try discriminate.
  - destruct (typing_regular _ _ _ _ H) as [_ [_ [_ HwS]]].
    destruct (IH Hwe0 HwS V0 x0 e0 Heq) as [T1 [Ha [Hb1 Hs1]]].
    exists T1. split; [auto | split; [auto | eapply sub_trans; eauto]].
  - inversion Heq; subst. exists T. split; [auto | split; [auto | apply sub_refl; auto]].

Qed.

Lemma typing_inv_record_write : forall E R a x b T,
  typing E R (exp_record_write a x b) T ->
  exists T1, typing E R a (typ_record x T1) /\ typing E R b T1 /\ sub E T1 T.
Proof.
  intros. destruct (typing_regular _ _ _ _ H) as [? [? [? ?]]].
  eapply ty_inv_record_write_aux; eauto.
Qed.

Lemma ty_seal_nm_aux : forall E R e T, typing E R e T ->
  forall a, e = exp_seal a -> nm T.
Proof.
  intros E R e T H. induction H as [E R x T Hwe Hws Hb | L E R V e1 T1 Hws Hb IH | T1 E R e1 e2 T2 Hws H1 IH1 H2 IH2 | L E R V e1 T1 Hws Hb IH | T1 E R e1 T T2 Hws H1 IH1 Hs | S E R e T Hws H IH Hs | L T1 T2 e1 e2 E R Hws H1 IH1 Hb IH | E R e T Hws H IH | E R e T Hws H IH | E R e1 e2 T Hws H1 IH1 H2 IH2 | E R l T Hwe Hws Hb | E R e T H IH | E R e T H IH | E R r T H | E R e a T H IH | E R e a T H IH | E R e1 a e2 T H1 IH1 H2 IH2];
    intros V0 Heq; try discriminate.
  - eapply sub_nm; eauto.
  - simpl; auto.

Qed.

Lemma typing_seal_nm : forall E R a T, typing E R (exp_seal a) T -> nm T.
Proof. intros. eapply ty_seal_nm_aux; eauto. Qed.

Lemma ty_seal_remove_aux : forall E R e T, typing E R e T ->
  forall a, e = exp_seal a -> typing E R a T.
Proof.
  intros E R e T H. induction H as [E R x T Hwe Hws Hb | L E R V e1 T1 Hws Hb IH | T1 E R e1 e2 T2 Hws H1 IH1 H2 IH2 | L E R V e1 T1 Hws Hb IH | T1 E R e1 T T2 Hws H1 IH1 Hs | S E R e T Hws H IH Hs | L T1 T2 e1 e2 E R Hws H1 IH1 Hb IH | E R e T Hws H IH | E R e T Hws H IH | E R e1 e2 T Hws H1 IH1 H2 IH2 | E R l T Hwe Hws Hb | E R e T H IH | E R e T H IH | E R r T H | E R e a T H IH | E R e a T H IH | E R e1 a e2 T H1 IH1 H2 IH2];
    intros V0 Heq; try discriminate.
  - apply typing_sub with (S := S); auto.
  - inversion Heq; subst.
    destruct (typing_regular _ _ _ _ H) as [? [? [? ?]]].
    apply typing_sub with (S := T); auto.
    apply sub_readonly_mutable. apply sub_refl; auto.

Qed.

Lemma typing_seal_remove : forall E R a T,
  typing E R (exp_seal a) T -> typing E R a T.
Proof. intros. eapply ty_seal_remove_aux; eauto. Qed.

(** ============ Package C2 : preservation ============ *)

Scheme pr_red_ind := Induction for red Sort Prop
  with pr_red_record_comp_ind := Induction for red_record_comp Sort Prop.
Combined Scheme pr_red_mutind from pr_red_ind, pr_red_record_comp_ind.

(** ---- generic helpers ---- *)

Lemma pr_wf_sig : forall R e T, typing empty R e T -> wf_sig empty R.
Proof. intros. destruct (typing_regular _ _ _ _ H) as (?&?&?&?); auto. Qed.

Lemma pr_wf_typ : forall R e T, typing empty R e T -> wf_typ empty T.
Proof. intros. destruct (typing_regular _ _ _ _ H) as (?&?&?&?); auto. Qed.

Lemma pr_expr : forall R e T, typing empty R e T -> expr e.
Proof. intros. destruct (typing_regular _ _ _ _ H) as (?&?&?&?); auto. Qed.

Lemma pr_ty_sub : forall R e S T,
  typing empty R e S -> sub empty S T -> typing empty R e T.
Proof.
  intros. eapply typing_sub; [eapply pr_wf_sig; eauto | eauto | eauto].
Qed.

Lemma pr_weak : forall R R' e T,
  typing empty R e T -> sig_ext R R' -> wf_sig empty R' -> typing empty R' e T.
Proof. intros. eapply typing_weakening_sig; eauto. Qed.

Lemma pr_sig_ext_refl : forall R, sig_ext R R.
Proof. unfold sig_ext; auto. Qed.

Lemma pr_sig_ext_cons : forall l T R, sig_ext R (l ~ bind_sig T ++ R).
Proof.
  unfold sig_ext; intros. apply Signatures.binds_app_iff. right; auto.
Qed.

Lemma pr_binds_new : forall l l' T0 T R,
  l' <> l -> Signatures.binds l' (bind_sig T) (l ~ bind_sig T0 ++ R) ->
  Signatures.binds l' (bind_sig T) R.
Proof.
  intros. apply Signatures.binds_app_iff in H0. destruct H0 as [H0 | H0]; auto.
  apply Signatures.binds_one_iff in H0. destruct H0; congruence.
Qed.

Lemma pr_binds_head : forall l T R,
  Signatures.binds l (bind_sig T) (l ~ bind_sig T ++ R).
Proof.
  intros. apply Signatures.binds_app_iff. left.
  apply Signatures.binds_one_iff; auto.
Qed.

(** ---- store typing bookkeeping ---- *)

Lemma pr_store_lookup : forall R s l v T,
  typing_store empty R s -> wf_sig empty R ->
  Signatures.binds l (bind_sig T) R -> LabelMapImpl.MapsTo l v s ->
  typing empty R v T /\ value v.
Proof.
  intros R s l v T Hs Hw Hb Hm.
  destruct (Hs l) as [_ H2]. destruct (H2 v Hm) as (T' & Hv & Ht & Hb').
  assert (bind_sig T' = bind_sig T).
  { eapply Signatures.binds_unique; eauto using wf_sig_uniq. }
  inversion H. subst. auto.
Qed.

Lemma pr_store_add : forall R R' s l T0 v,
  typing_store empty R s -> sig_ext R R' -> wf_sig empty R' ->
  Signatures.binds l (bind_sig T0) R' -> typing empty R' v T0 -> value v ->
  (forall l' T, l' <> l -> Signatures.binds l' (bind_sig T) R' ->
                Signatures.binds l' (bind_sig T) R) ->
  typing_store empty R' (LabelMapImpl.add l v s).
Proof.
  intros R R' s l T0 v Hs Hext Hw Hb Ht Hv Hc l'. split.
  - intros T Hb'. destruct (Label.eq_dec l' l).
    + subst. assert (bind_sig T = bind_sig T0).
      { eapply Signatures.binds_unique; eauto using wf_sig_uniq. }
      inversion H. subst. exists v. repeat split; auto.
      apply LabelMapImpl.add_1; auto.
    + destruct (Hs l') as [H1 _]. destruct (H1 T (Hc _ _ n Hb')) as (v' & Hm & Ht' & Hv').
      exists v'. split; [apply LabelMapImpl.add_2; auto | split; [eapply typing_weakening_sig; eauto | auto]].
  - intros v' Hm. apply LabelMapFacts.add_mapsto_iff in Hm.
    destruct Hm as [[Heq Hv'] | [Hne Hm]].
    + subst. exists T0. auto.
    + destruct (Hs l') as [_ H2]. destruct (H2 _ Hm) as (T & Hv1 & Ht1 & Hb1).
      exists T. split; [exact Hv1 | split; [eapply typing_weakening_sig; eauto | apply Hext; auto]].
Qed.

Lemma pr_inA_key : forall (k : label) (v : exp) (l : list (label * exp)),
  InA (LabelMapImpl.eq_key_elt (elt:=exp)) (k, v) l -> In k (List.map fst l).
Proof.
  induction l as [|[x y] l IH]; intros Hm.
  - inversion Hm.
  - inversion Hm; subst.
    + left. destruct H0 as [H0 _]. simpl in H0. auto.
    + right. apply IH; auto.
Qed.

Lemma pr_fresh_notin : forall R s,
  typing_store empty R s -> LabelSetImpl.notin (fresh_label_for_store s) (Signatures.dom R).
Proof.
  intros R s Hs Hin.
  destruct (Signatures.binds_In_inv _ _ _ Hin) as [a Hb]. destruct a as [T].
  destruct (Hs (fresh_label_for_store s)) as [H1 _].
  destruct (H1 T Hb) as (v & Hm & _).
  apply LabelMapImpl.elements_1 in Hm.
  apply pr_inA_key in Hm.
  apply (Label.fresh_not_in (List.map fst (LabelMapImpl.elements s))).
  exact Hm.
Qed.

Lemma pr_alloc : forall R s v T1 l,
  typing_store empty R s -> typing empty R v T1 -> value v ->
  l = fresh_label_for_store s ->
  wf_sig empty (l ~ bind_sig T1 ++ R) /\ sig_ext R (l ~ bind_sig T1 ++ R) /\
  typing_store empty (l ~ bind_sig T1 ++ R) (LabelMapImpl.add l v s).
Proof.
  intros R s v T1 l Hs Ht Hv Hl.
  assert (Hw : wf_sig empty R) by (eapply pr_wf_sig; eauto).
  assert (Hw' : wf_sig empty (l ~ bind_sig T1 ++ R)).
  { apply wf_sig_typ; auto. eapply pr_wf_typ; eauto.
    subst. apply pr_fresh_notin; auto. }
  split; [exact Hw' | split; [apply pr_sig_ext_cons |]].
  eapply pr_store_add with (T0 := T1); eauto using pr_sig_ext_cons, pr_binds_head.
  - eapply pr_weak; eauto using pr_sig_ext_cons.
  - intros. eapply pr_binds_new; eauto.
Qed.

Lemma pr_dom_red : forall r s r' s',
  red_record_comp r s r' s' -> record_dom r' = record_dom r.
Proof.
  induction r; intros s r' s' H; inversion H; subst; simpl; try reflexivity.
  f_equal. eapply IHr; eauto.
Qed.

Lemma pr_lookup_dom : forall r a l, r # a = Some l -> a `in` record_dom r.
Proof.
  induction r; intros a' l' H; simpl in H; try discriminate.
  simpl. destruct (a' == a); subst; [fsetdec|].
  apply IHr in H. fsetdec.
Qed.

(** ---- leaves of record types ---- *)

Lemma pr_nf_int : forall A B,
  normal_form_typing (typ_int A B) = typ_int (normal_form_typing A) (normal_form_typing B).
Proof. reflexivity. Qed.

Lemma pr_nf_record : forall a A,
  normal_form_typing (typ_record a A) = typ_record a (normal_form_typing A).
Proof. reflexivity. Qed.

Lemma pr_nf_top : normal_form_typing typ_top = typ_top.
Proof. reflexivity. Qed.

Lemma pr_rc_leaf : forall E R r Tc,
  typing_record_comp E R r Tc -> wf_env E -> value_record_comp r ->
  forall C, lf C (normal_form_typing Tc) ->
  C = typ_top \/
  exists a T' l Tl, C = typ_record a T' /\ r # a = Some l /\
     Signatures.binds l (bind_sig Tl) R /\ sub E T' Tl /\ sub E Tl T'.
Proof.
  intros E R r Tc H. induction H; intros Hwe Hv C Hl.
  - rewrite pr_nf_top in Hl. simpl in Hl. auto.
  - inversion Hv.
  - rewrite pr_nf_int, pr_nf_record in Hl. simpl in Hl.
    inversion Hv; subst.
    destruct Hl as [Hl | Hl].
    + right. subst C.
      assert (Hwt : wf_typ E T).
      { eapply wf_sig_wf_typ; [|eauto].
        destruct (typing_record_comp_regular _ _ _ _ H0) as (?&?&?&?); auto. }
      destruct (sub_nf_equiv _ _ Hwe Hwt) as [Hq1 Hq2].
      exists a, (normal_form_typing T), l, T. simpl.
      destruct (a == a); [|congruence]. repeat split; auto.
    + destruct (IHtyping_record_comp Hwe ltac:(assumption) C Hl) as [-> | (a' & T' & l' & Tl & Hq3 & Hq4 & Hq5 & Hq6 & Hq7)].
      * auto.
      * right. exists a', T', l', Tl. repeat split; auto.
        simpl. destruct (a' == a); auto.
        subst. exfalso. apply pr_lookup_dom in Hq4. fsetdec.
Qed.

Lemma pr_rec_sub_record : forall R r S a T1 l,
  typing empty R (exp_record r) S -> value_record_comp r ->
  sub empty S (typ_record a T1) -> r # a = Some l ->
  exists Tl, Signatures.binds l (bind_sig Tl) R /\ sub empty Tl T1 /\ sub empty T1 Tl.
Proof.
  intros R r S a T1 l Ht Hv Hs Hl.
  destruct (typing_inv_record _ _ _ _ Ht) as (Tc & Hc & Hsub).
  destruct (sub_inv_record _ _ _ (sub_trans _ _ _ _ Hsub Hs)) as (T' & Hleaf & Hs1 & Hs2).
  destruct (pr_rc_leaf _ _ _ _ Hc wf_env_empty Hv _ Hleaf) as [Hd | (a0 & T0 & l0 & Tl & Heq & Hl0 & Hb & Hq1 & Hq2)].
  - discriminate.
  - inversion Heq; subst. rewrite Hl in Hl0. inversion Hl0; subst.
    exists Tl. split; [auto|]. split.
    + eapply sub_trans; eauto.
    + eapply sub_trans; eauto.
Qed.

Lemma pr_rec_sub_ro_record : forall R r S a T1 l,
  typing empty R (exp_record r) S -> value_record_comp r ->
  sub empty S (typ_mut mut_readonly (typ_record a T1)) -> r # a = Some l ->
  exists Tl, Signatures.binds l (bind_sig Tl) R /\ sub empty Tl T1.
Proof.
  intros R r S a T1 l Ht Hv Hs Hl.
  destruct (typing_inv_record _ _ _ _ Ht) as (Tc & Hc & Hsub).
  destruct (sub_inv_ro_record _ _ _ (sub_trans _ _ _ _ Hsub Hs)) as (T' & Hleaf & Hs1).
  assert (Hleaf' : lf (typ_record a T') (normal_form_typing Tc)).
  { destruct Hleaf as [Hleaf | Hleaf]; auto. exfalso.
    destruct (pr_rc_leaf _ _ _ _ Hc wf_env_empty Hv _ Hleaf) as [Hd | (a0 & T0 & l0 & Tl & Heq & _)];
      discriminate. }
  destruct (pr_rc_leaf _ _ _ _ Hc wf_env_empty Hv _ Hleaf') as [Hd | (a0 & T0 & l0 & Tl & Heq & Hl0 & Hb & Hq1 & Hq2)].
  - discriminate.
  - inversion Heq; subst. rewrite Hl in Hl0. inversion Hl0; subst.
    exists Tl. split; [auto|]. eapply sub_trans; eauto.
Qed.

(** ---- the individual reduction steps ---- *)

Lemma pr_beta : forall R V e1 v2 T,
  typing empty R (exp_app (exp_abs V e1) v2) T -> value v2 ->
  typing empty R (open_ee e1 v2) T.
Proof.
  intros R V e1 v2 T Ht Hv.
  destruct (typing_inv_app _ _ _ _ _ Ht) as (T1 & T2 & Ha & Hb & Hs).
  destruct (typing_inv_abs _ _ _ _ _ Ha) as (T1' & L & Hs1 & Hb1).
  destruct (sub_inv_arrow _ _ _ _ Hs1) as [Hs2 Hs3].
  pick fresh x for (L `union` fv_ee e1).
  rewrite (subst_ee_intro x e1 v2) by (auto using value_expr).
  assert (Hv2 : typing empty R v2 V) by (eapply pr_ty_sub; eauto).
  eapply pr_ty_sub; [|eapply sub_trans; eauto].
  apply (typing_subst_ee nil empty R x V (open_ee e1 x) v2 T1').
  - apply Hb1. auto.
  - exact Hv2.
Qed.

Lemma pr_tbeta : forall R V e1 T2 T,
  typing empty R (exp_tapp (exp_tabs V e1) T2) T -> type T2 ->
  typing empty R (open_te e1 T2) T.
Proof.
  intros R V e1 T2 T Ht Hty.
  destruct (typing_inv_tapp _ _ _ _ _ Ht) as (T1 & T3 & Ha & Hs1 & Hs2).
  destruct (typing_inv_tabs _ _ _ _ _ Ha) as (T4 & L & Hs3 & Hb).
  destruct (sub_inv_all _ _ _ _ Hs3) as [Hs4 [L' Hs5]].
  pick fresh X for (L `union` L' `union` fv_te e1 `union` fv_tt T4 `union` fv_tt T3).
  assert (HsubV : sub empty T1 V) by auto.
  assert (HsubV' : sub empty T2 V) by (eapply sub_trans; eauto).
  rewrite (subst_te_intro X e1 T2) by auto.
  eapply pr_ty_sub with (S := open_tt T4 T2).
  - rewrite (subst_tt_intro X T4 T2) by auto.
    apply (typing_subst_te nil V empty R X T2 (open_te e1 X) (open_tt T4 X)).
    + apply Hb. auto.
    + exact HsubV'.
    + eapply pr_wf_sig; eauto.
  - eapply sub_trans; [|exact Hs2].
    rewrite (subst_tt_intro X T4 T2) by auto.
    rewrite (subst_tt_intro X T3 T2) by auto.
    apply (sub_subst nil T1 empty X T2 (open_tt T4 X) (open_tt T3 X)).
    + apply Hs5. auto.
    + exact Hs1.
Qed.

Lemma pr_let_beta : forall R v1 e2 T,
  typing empty R (exp_let v1 e2) T -> value v1 ->
  typing empty R (open_ee e2 v1) T.
Proof.
  intros R v1 e2 T Ht Hv.
  destruct (typing_inv_let _ _ _ _ _ Ht) as (T1 & T2 & L & Ha & Hs & Hb).
  pick fresh x for (L `union` fv_ee e2).
  rewrite (subst_ee_intro x e2 v1) by (auto using value_expr).
  eapply pr_ty_sub; [|exact Hs].
  apply (typing_subst_ee nil empty R x T1 (open_ee e2 x) v1 T2).
  - apply Hb. auto.
  - exact Ha.
Qed.

Lemma pr_unbox_ref : forall R s l v1 T,
  typing_store empty R s -> typing empty R (exp_unbox (exp_ref l)) T ->
  LabelMapImpl.MapsTo l v1 s -> typing empty R v1 T.
Proof.
  intros R s l v1 T Hs Ht Hm.
  assert (Hw := pr_wf_sig _ _ _ Ht).
  destruct (typing_inv_unbox _ _ _ _ Ht) as [(T1 & H1 & H2) | (T1 & H1 & H2)].
  - destruct (typing_inv_ref _ _ _ _ H1) as (T0 & Hb & Hsb).
    destruct (sub_inv_box _ _ Hsb) as [Hq _].
    destruct (pr_store_lookup _ _ _ _ _ Hs Hw Hb Hm) as [Hty _].
    eapply pr_ty_sub; [exact Hty|]. eapply sub_trans; eauto.
  - destruct (typing_inv_ref _ _ _ _ H1) as (T0 & Hb & Hsb).
    pose proof (sub_inv_box_ro _ _ Hsb) as Hq.
    destruct (pr_store_lookup _ _ _ _ _ Hs Hw Hb Hm) as [Hty _].
    eapply pr_ty_sub; [exact Hty|].
    eapply sub_trans; [apply sub_readonly_mutable; exact Hq | exact H2].
Qed.

Lemma pr_unbox_sealed_ref : forall R s l v1 T,
  typing_store empty R s -> typing empty R (exp_unbox (exp_seal (exp_ref l))) T ->
  LabelMapImpl.MapsTo l v1 s -> typing empty R (exp_seal v1) T.
Proof.
  intros R s l v1 T Hs Ht Hm.
  assert (Hw := pr_wf_sig _ _ _ Ht).
  destruct (typing_inv_unbox _ _ _ _ Ht) as [(T1 & H1 & H2) | (T1 & H1 & H2)].
  - exfalso. pose proof (typing_seal_nm _ _ _ _ H1) as Hn. simpl in Hn. contradiction.
  - apply typing_seal_remove in H1.
    destruct (typing_inv_ref _ _ _ _ H1) as (T0 & Hb & Hsb).
    pose proof (sub_inv_box_ro _ _ Hsb) as Hq.
    destruct (pr_store_lookup _ _ _ _ _ Hs Hw Hb Hm) as [Hty _].
    eapply pr_ty_sub; [apply typing_seal; exact Hty|].
    eapply sub_trans; [apply sub_readonly; exact Hq | exact H2].
Qed.

Lemma pr_set_box_ref : forall R s l v1 v2 T,
  typing_store empty R s -> typing empty R (exp_set_box (exp_ref l) v2) T ->
  value v2 -> LabelMapImpl.MapsTo l v1 s ->
  typing empty R v1 T /\ typing_store empty R (LabelMapImpl.add l v2 s).
Proof.
  intros R s l v1 v2 T Hs Ht Hv Hm.
  assert (Hw := pr_wf_sig _ _ _ Ht).
  destruct (typing_inv_set_box _ _ _ _ _ Ht) as (T1 & H1 & H2 & H3).
  destruct (typing_inv_ref _ _ _ _ H1) as (T0 & Hb & Hsb).
  destruct (sub_inv_box _ _ Hsb) as [Hq1 Hq2].
  destruct (pr_store_lookup _ _ _ _ _ Hs Hw Hb Hm) as [Hty _].
  split.
  - eapply pr_ty_sub; [exact Hty|]. eapply sub_trans; eauto.
  - eapply pr_store_add with (R := R) (T0 := T0); eauto using pr_sig_ext_refl.
    eapply pr_ty_sub; eauto.
Qed.

Lemma pr_record_read_ref : forall R s r a l v1 T,
  typing_store empty R s -> typing empty R (exp_record_read (exp_record r) a) T ->
  value_record_comp r -> r # a = Some l -> LabelMapImpl.MapsTo l v1 s ->
  typing empty R v1 T.
Proof.
  intros R s r a l v1 T Hs Ht Hv Hl Hm.
  assert (Hw := pr_wf_sig _ _ _ Ht).
  destruct (typing_inv_record_read _ _ _ _ _ Ht) as [(T1 & H1 & H2) | (T1 & H1 & H2)].
  - destruct (pr_rec_sub_record _ _ _ _ _ _ H1 Hv (sub_refl _ _ wf_env_empty (pr_wf_typ _ _ _ H1)) Hl)
      as (Tl & Hb & Hq1 & Hq2).
    destruct (pr_store_lookup _ _ _ _ _ Hs Hw Hb Hm) as [Hty _].
    eapply pr_ty_sub; [exact Hty|]. eapply sub_trans; eauto.
  - destruct (pr_rec_sub_ro_record _ _ _ _ _ _ H1 Hv (sub_refl _ _ wf_env_empty (pr_wf_typ _ _ _ H1)) Hl)
      as (Tl & Hb & Hq1).
    destruct (pr_store_lookup _ _ _ _ _ Hs Hw Hb Hm) as [Hty _].
    eapply pr_ty_sub; [exact Hty|].
    eapply sub_trans; [apply sub_readonly_mutable; exact Hq1 | exact H2].
Qed.

Lemma pr_sealed_record_read_ref : forall R s r a l v1 T,
  typing_store empty R s ->
  typing empty R (exp_record_read (exp_seal (exp_record r)) a) T ->
  value_record_comp r -> r # a = Some l -> LabelMapImpl.MapsTo l v1 s ->
  typing empty R (exp_seal v1) T.
Proof.
  intros R s r a l v1 T Hs Ht Hv Hl Hm.
  assert (Hw := pr_wf_sig _ _ _ Ht).
  destruct (typing_inv_record_read _ _ _ _ _ Ht) as [(T1 & H1 & H2) | (T1 & H1 & H2)].
  - exfalso. pose proof (typing_seal_nm _ _ _ _ H1) as Hn. simpl in Hn. contradiction.
  - apply typing_seal_remove in H1.
    destruct (pr_rec_sub_ro_record _ _ _ _ _ _ H1 Hv (sub_refl _ _ wf_env_empty (pr_wf_typ _ _ _ H1)) Hl)
      as (Tl & Hb & Hq1).
    destruct (pr_store_lookup _ _ _ _ _ Hs Hw Hb Hm) as [Hty _].
    eapply pr_ty_sub; [apply typing_seal; exact Hty|].
    eapply sub_trans; [apply sub_readonly; exact Hq1 | exact H2].
Qed.

Lemma pr_record_write_ref : forall R s r a l v1 v2 T,
  typing_store empty R s ->
  typing empty R (exp_record_write (exp_record r) a v2) T ->
  value_record_comp r -> r # a = Some l -> value v2 ->
  LabelMapImpl.MapsTo l v1 s ->
  typing empty R v1 T /\ typing_store empty R (LabelMapImpl.add l v2 s).
Proof.
  intros R s r a l v1 v2 T Hs Ht Hv Hl Hv2 Hm.
  assert (Hw := pr_wf_sig _ _ _ Ht).
  destruct (typing_inv_record_write _ _ _ _ _ _ Ht) as (T1 & H1 & H2 & H3).
  destruct (pr_rec_sub_record _ _ _ _ _ _ H1 Hv (sub_refl _ _ wf_env_empty (pr_wf_typ _ _ _ H1)) Hl)
      as (Tl & Hb & Hq1 & Hq2).
  destruct (pr_store_lookup _ _ _ _ _ Hs Hw Hb Hm) as [Hty _].
  split.
  - eapply pr_ty_sub; [exact Hty|]. eapply sub_trans; eauto.
  - eapply pr_store_add with (R := R) (T0 := Tl); eauto using pr_sig_ext_refl.
    eapply pr_ty_sub; eauto.
Qed.

Lemma pr_wf_sig_ext : forall R x T1,
  wf_sig empty R -> wf_typ empty T1 -> wf_sig (x ~ bind_typ T1) R.
Proof.
  intros R x T1 Hw Ht.
  assert (Hwe : wf_env (x ~ bind_typ T1 ++ empty)).
  { apply wf_env_typ; [apply wf_env_empty | exact Ht | simpl; fsetdec]. }
  exact (wf_sig_weakening nil empty (x ~ bind_typ T1) R Hw Hwe).
Qed.

(** ---- main theorem (mutual with record components) ---- *)

Lemma pr_main :
  (forall e s e' s', red e s e' s' ->
    forall R T, typing empty R e T -> typing_store empty R s ->
    exists R', sig_ext R R' /\ typing empty R' e' T /\ typing_store empty R' s') /\
  (forall r s r' s', red_record_comp r s r' s' ->
    forall R Tc, typing_record_comp empty R r Tc -> typing_store empty R s ->
    exists R', sig_ext R R' /\ typing_record_comp empty R' r' Tc /\
               typing_store empty R' s').
Proof.
  apply pr_red_mutind.
  - (* app_1 *)
    intros e1 e1' s1 s1' e2 Hex Hr IH R T Ht Hs.
    destruct (typing_inv_app _ _ _ _ _ Ht) as (T1 & T2 & Ha & Hb & Hsb).
    destruct (IH _ _ Ha Hs) as (R' & Hext & Ha' & Hs').
    assert (Hw' := pr_wf_sig _ _ _ Ha').
    exists R'. split; [exact Hext|]. split; [|exact Hs'].
    eapply pr_ty_sub; [|exact Hsb].
    eapply typing_app; [exact Hw' | exact Ha' | eapply pr_weak; eauto].
  - (* app_2 *)
    intros e1 e2 s2 e2' s2' Hv Hr IH R T Ht Hs.
    destruct (typing_inv_app _ _ _ _ _ Ht) as (T1 & T2 & Ha & Hb & Hsb).
    destruct (IH _ _ Hb Hs) as (R' & Hext & Hb' & Hs').
    assert (Hw' := pr_wf_sig _ _ _ Hb').
    exists R'. split; [exact Hext|]. split; [|exact Hs'].
    eapply pr_ty_sub; [|exact Hsb].
    eapply typing_app; [exact Hw' | eapply pr_weak; eauto | exact Hb'].
  - (* tapp *)
    intros e1 e1' s1 s1' V Hty Hr IH R T Ht Hs.
    destruct (typing_inv_tapp _ _ _ _ _ Ht) as (T1 & T2 & Ha & Hs1 & Hs2).
    destruct (IH _ _ Ha Hs) as (R' & Hext & Ha' & Hs').
    assert (Hw' := pr_wf_sig _ _ _ Ha').
    exists R'. split; [exact Hext|]. split; [|exact Hs'].
    eapply pr_ty_sub; [|exact Hs2].
    eapply typing_tapp; [exact Hw' | exact Ha' | exact Hs1].
  - (* abs *)
    intros T e1 s1 v2 Hwf Hex Hv R T0 Ht Hs.
    exists R. split; [apply pr_sig_ext_refl|]. split; [|exact Hs].
    eapply pr_beta; eauto.
  - (* tabs *)
    intros T1 e1 s1 T2 Hwf Hex Hty R T0 Ht Hs.
    exists R. split; [apply pr_sig_ext_refl|]. split; [|exact Hs].
    eapply pr_tbeta; eauto.
  - (* let_1 *)
    intros e1 e1' s1 s1' e2 Hr IH Hbody R T Ht Hs.
    destruct (typing_inv_let _ _ _ _ _ Ht) as (T1 & T2 & L & Ha & Hsb & Hb).
    destruct (IH _ _ Ha Hs) as (R' & Hext & Ha' & Hs').
    assert (Hw' := pr_wf_sig _ _ _ Ha').
    exists R'. split; [exact Hext|]. split; [|exact Hs'].
    eapply pr_ty_sub; [|exact Hsb].
    eapply typing_let with (L := L); [exact Hw' | exact Ha' |].
    intros x Hx. eapply typing_weakening_sig; [apply Hb; exact Hx | exact Hext |].
    apply pr_wf_sig_ext; [exact Hw' | eapply pr_wf_typ; eauto].
  - (* let *)
    intros v1 e2 s2 Hwf Hv Hbody R T Ht Hs.
    exists R. split; [apply pr_sig_ext_refl|]. split; [|exact Hs].
    eapply pr_let_beta; eauto.
  - (* box_1 *)
    intros e1 e1' s1 s1' Hr IH R T Ht Hs.
    destruct (typing_inv_box _ _ _ _ Ht) as (T1 & Ha & Hsb).
    destruct (IH _ _ Ha Hs) as (R' & Hext & Ha' & Hs').
    assert (Hw' := pr_wf_sig _ _ _ Ha').
    exists R'. split; [exact Hext|]. split; [|exact Hs'].
    eapply pr_ty_sub; [|exact Hsb].
    apply typing_box; auto.
  - (* box_ref *)
    intros v1 l s1 Hwf Hv Hl R T Ht Hs.
    destruct (typing_inv_box _ _ _ _ Ht) as (T1 & Ha & Hsb).
    destruct (pr_alloc _ _ _ _ _ Hs Ha Hv Hl) as (Hw' & Hext & Hs').
    exists (l ~ bind_sig T1 ++ R). split; [exact Hext|]. split; [|exact Hs'].
    eapply pr_ty_sub; [|exact Hsb].
    apply typing_ref; [apply wf_env_empty | exact Hw' | apply pr_binds_head].
  - (* unbox_1 *)
    intros e1 e1' s1 s1' Hr IH R T Ht Hs.
    destruct (typing_inv_unbox _ _ _ _ Ht) as [(T1 & Ha & Hsb) | (T1 & Ha & Hsb)].
    + destruct (IH _ _ Ha Hs) as (R' & Hext & Ha' & Hs').
      assert (Hw' := pr_wf_sig _ _ _ Ha').
      exists R'. split; [exact Hext|]. split; [|exact Hs'].
      eapply pr_ty_sub; [|exact Hsb].
      apply typing_unbox; auto.
    + destruct (IH _ _ Ha Hs) as (R' & Hext & Ha' & Hs').
      exists R'. split; [exact Hext|]. split; [|exact Hs'].
      eapply pr_ty_sub; [|exact Hsb].
      apply typing_unbox_readonly; auto.
  - (* unbox_ref *)
    intros l v1 s1 Hwf Hv Hm R T Ht Hs.
    exists R. split; [apply pr_sig_ext_refl|]. split; [|exact Hs].
    eapply pr_unbox_ref; eauto.
  - (* unbox_sealed_ref *)
    intros l v1 s1 Hwf Hv Hm R T Ht Hs.
    exists R. split; [apply pr_sig_ext_refl|]. split; [|exact Hs].
    eapply pr_unbox_sealed_ref; eauto.
  - (* set_box_1 *)
    intros e1 s1 e1' s1' e2 Hex Hr IH R T Ht Hs.
    destruct (typing_inv_set_box _ _ _ _ _ Ht) as (T1 & Ha & Hb & Hsb).
    destruct (IH _ _ Ha Hs) as (R' & Hext & Ha' & Hs').
    assert (Hw' := pr_wf_sig _ _ _ Ha').
    exists R'. split; [exact Hext|]. split; [|exact Hs'].
    eapply pr_ty_sub; [|exact Hsb].
    apply typing_set_box; [exact Hw' | exact Ha' | eapply pr_weak; eauto].
  - (* set_box_2 *)
    intros v1 e2 s2 e2' s2' Hv Hr IH R T Ht Hs.
    destruct (typing_inv_set_box _ _ _ _ _ Ht) as (T1 & Ha & Hb & Hsb).
    destruct (IH _ _ Hb Hs) as (R' & Hext & Hb' & Hs').
    assert (Hw' := pr_wf_sig _ _ _ Hb').
    exists R'. split; [exact Hext|]. split; [|exact Hs'].
    eapply pr_ty_sub; [|exact Hsb].
    apply typing_set_box; [exact Hw' | eapply pr_weak; eauto | exact Hb'].
  - (* set_box_ref *)
    intros l v1 v2 s1 Hwf Hv1 Hv2 Hm R T Ht Hs.
    destruct (pr_set_box_ref _ _ _ _ _ _ Hs Ht Hv2 Hm) as [Hty Hs'].
    exists R. split; [apply pr_sig_ext_refl|]. split; assumption.
  - (* seal_1 *)
    intros e1 s1 e1' s1' Hr IH R T Ht Hs.
    destruct (typing_inv_seal _ _ _ _ Ht) as (T1 & Ha & Hsb).
    destruct (IH _ _ Ha Hs) as (R' & Hext & Ha' & Hs').
    exists R'. split; [exact Hext|]. split; [|exact Hs'].
    eapply pr_ty_sub; [|exact Hsb].
    apply typing_seal; auto.
  - (* seal_abs *)
    intros T e1 s1 Hwf Hex R T0 Ht Hs.
    exists R. split; [apply pr_sig_ext_refl|]. split; [|exact Hs].
    apply typing_seal_remove; auto.
  - (* seal_tabs *)
    intros T e1 s1 Hwf Hex R T0 Ht Hs.
    exists R. split; [apply pr_sig_ext_refl|]. split; [|exact Hs].
    apply typing_seal_remove; auto.
  - (* seal_sealed_ref *)
    intros l s1 Hwf R T Ht Hs.
    exists R. split; [apply pr_sig_ext_refl|]. split; [|exact Hs].
    apply typing_seal_remove; auto.
  - (* seal_sealed_record *)
    intros r s1 Hwf Hv R T Ht Hs.
    exists R. split; [apply pr_sig_ext_refl|]. split; [|exact Hs].
    apply typing_seal_remove; auto.
  - (* record *)
    intros r1 s1 r1' s1' Hr IH R T Ht Hs.
    destruct (typing_inv_record _ _ _ _ Ht) as (Tc & Hc & Hsb).
    destruct (IH _ _ Hc Hs) as (R' & Hext & Hc' & Hs').
    exists R'. split; [exact Hext|]. split; [|exact Hs'].
    eapply pr_ty_sub; [|exact Hsb].
    apply typing_record; auto.
  - (* record_read_1 *)
    intros a e1 e1' s1 s1' Hr IH R T Ht Hs.
    destruct (typing_inv_record_read _ _ _ _ _ Ht) as [(T1 & Ha & Hsb) | (T1 & Ha & Hsb)].
    + destruct (IH _ _ Ha Hs) as (R' & Hext & Ha' & Hs').
      exists R'. split; [exact Hext|]. split; [|exact Hs'].
      eapply pr_ty_sub; [|exact Hsb].
      apply typing_record_read; auto.
    + destruct (IH _ _ Ha Hs) as (R' & Hext & Ha' & Hs').
      exists R'. split; [exact Hext|]. split; [|exact Hs'].
      eapply pr_ty_sub; [|exact Hsb].
      apply typing_record_read_readonly; auto.
  - (* record_read_ref *)
    intros r a l v1 s1 Hwf Hvr Hl Hv Hm R T Ht Hs.
    exists R. split; [apply pr_sig_ext_refl|]. split; [|exact Hs].
    eapply pr_record_read_ref; eauto.
  - (* sealed_record_read_ref *)
    intros r a l v1 s1 Hwf Hvr Hl Hv Hm R T Ht Hs.
    exists R. split; [apply pr_sig_ext_refl|]. split; [|exact Hs].
    eapply pr_sealed_record_read_ref; eauto.
  - (* record_write_1 *)
    intros a e1 s1 e1' s1' e2 Hex Hr IH R T Ht Hs.
    destruct (typing_inv_record_write _ _ _ _ _ _ Ht) as (T1 & Ha & Hb & Hsb).
    destruct (IH _ _ Ha Hs) as (R' & Hext & Ha' & Hs').
    assert (Hw' := pr_wf_sig _ _ _ Ha').
    exists R'. split; [exact Hext|]. split; [|exact Hs'].
    eapply pr_ty_sub; [|exact Hsb].
    apply typing_record_write; [exact Ha' | eapply pr_weak; eauto].
  - (* record_write_2 *)
    intros a v1 e2 s2 e2' s2' Hv Hr IH R T Ht Hs.
    destruct (typing_inv_record_write _ _ _ _ _ _ Ht) as (T1 & Ha & Hb & Hsb).
    destruct (IH _ _ Hb Hs) as (R' & Hext & Hb' & Hs').
    assert (Hw' := pr_wf_sig _ _ _ Hb').
    exists R'. split; [exact Hext|]. split; [|exact Hs'].
    eapply pr_ty_sub; [|exact Hsb].
    apply typing_record_write; [eapply pr_weak; eauto | exact Hb'].
  - (* record_write_ref *)
    intros a l r v1 v2 s1 Hwf Hvr Hl Hv1 Hv2 Hm R T Ht Hs.
    destruct (pr_record_write_ref _ _ _ _ _ _ _ _ Hs Ht Hvr Hl Hv2 Hm) as [Hty Hs'].
    exists R. split; [apply pr_sig_ext_refl|]. split; assumption.
  - (* record_exp_1 *)
    intros a e1 s1 e1' s1' r1 Hrc Hr IH R Tc Ht Hs.
    inversion Ht as [| E0 R0 a0 e0 r0 T0 Tr0 Hnot Hc He | ]; subst.
    destruct (IH _ _ He Hs) as (R' & Hext & He' & Hs').
    assert (Hw' := pr_wf_sig _ _ _ He').
    exists R'. split; [exact Hext|]. split; [|exact Hs'].
    apply typing_record_exp; [exact Hnot | | exact He'].
    eapply typing_record_comp_weakening_sig; eauto.
  - (* record_exp_2 *)
    intros a v r1 s1 l Hwf Hrc Hv Hl R Tc Ht Hs.
    revert Hl. inversion Ht as [| E0 R0 a0 e0 r0 T0 Tr0 Hnot Hc He | ]; subst. intro Hl.
    destruct (pr_alloc _ _ _ _ _ Hs He Hv Hl) as (Hw' & Hext & Hs').
    exists (l ~ bind_sig T0 ++ R). split; [exact Hext|]. split; [|exact Hs'].
    apply typing_record_ref; [exact Hnot | | apply pr_binds_head].
    eapply typing_record_comp_weakening_sig; eauto.
  - (* record_ref *)
    intros a l r1 s1 r1' s1' Hr IH R Tc Ht Hs.
    inversion Ht as [| | E0 R0 a0 l0 r0 T0 Tr0 Hnot Hc Hb]; subst.
    destruct (IH _ _ Hc Hs) as (R' & Hext & Hc' & Hs').
    exists R'. split; [exact Hext|]. split; [|exact Hs'].
    apply typing_record_ref; [| exact Hc' | apply Hext; exact Hb].
    rewrite (pr_dom_red _ _ _ _ Hr). exact Hnot.
Qed.

Theorem preservation : forall R s e T e' s',
  typing empty R e T -> typing_store empty R s -> red e s e' s' ->
  exists R', sig_ext R R' /\ typing empty R' e' T /\ typing_store empty R' s'.
Proof.
  intros R s e T e' s' Ht Hs Hr.
  destruct pr_main as [H _]. eapply H; eauto.
Qed.

(** ============ Package D : Theorem 1 via simulation ============ *)

Lemma sim_seals_seals : forall a b x, seals a (seals b x) = seals (a + b) x.
Proof. induction a; intros; simpl; [reflexivity | f_equal; auto]. Qed.

(** ---- (a) sealcomp inversion lemmas ---- *)

Lemma sim_inv_app : forall a b f, sealcomp (exp_app a b) f ->
  exists n f1 f2, f = seals n (exp_app f1 f2) /\ sealcomp a f1 /\ sealcomp b f2.
Proof.
  intros a b f H. remember (exp_app a b) as e eqn:E.
  induction H; try discriminate; inversion E; subst.
  - exists 0, f1, f2. auto.
  - destruct (IHsealcomp eq_refl) as (n & f1 & f2 & -> & ?).
    exists (S n), f1, f2. auto.
Qed.

Lemma sim_inv_let : forall a b f, sealcomp (exp_let a b) f ->
  exists n f1 f2, f = seals n (exp_let f1 f2) /\ sealcomp a f1 /\ sealcomp b f2.
Proof.
  intros a b f H. remember (exp_let a b) as e eqn:E.
  induction H; try discriminate; inversion E; subst.
  - exists 0, f1, f2. auto.
  - destruct (IHsealcomp eq_refl) as (n & f1 & f2 & -> & ?).
    exists (S n), f1, f2. auto.
Qed.

Lemma sim_inv_set_box : forall a b f, sealcomp (exp_set_box a b) f ->
  exists n f1 f2, f = seals n (exp_set_box f1 f2) /\ sealcomp a f1 /\ sealcomp b f2.
Proof.
  intros a b f H. remember (exp_set_box a b) as e eqn:E.
  induction H; try discriminate; inversion E; subst.
  - exists 0, f1, f2. auto.
  - destruct (IHsealcomp eq_refl) as (n & f1 & f2 & -> & ?).
    exists (S n), f1, f2. auto.
Qed.

Lemma sim_inv_write : forall a x b f, sealcomp (exp_record_write a x b) f ->
  exists n f1 f2, f = seals n (exp_record_write f1 x f2) /\ sealcomp a f1 /\ sealcomp b f2.
Proof.
  intros a x b f H. remember (exp_record_write a x b) as e eqn:E.
  induction H; try discriminate; inversion E; subst.
  - exists 0, f1, f2. auto.
  - destruct (IHsealcomp eq_refl) as (n & f1 & f2 & -> & ?).
    exists (S n), f1, f2. auto.
Qed.

Lemma sim_inv_tapp : forall a T f, sealcomp (exp_tapp a T) f ->
  exists n f1, f = seals n (exp_tapp f1 T) /\ sealcomp a f1.
Proof.
  intros a T f H. remember (exp_tapp a T) as e eqn:E.
  induction H; try discriminate; inversion E; subst.
  - exists 0, e2. auto.
  - destruct (IHsealcomp eq_refl) as (n & f1 & -> & ?).
    exists (S n), f1. auto.
Qed.

Lemma sim_inv_box : forall a f, sealcomp (exp_box a) f ->
  exists n f1, f = seals n (exp_box f1) /\ sealcomp a f1.
Proof.
  intros a f H. remember (exp_box a) as e eqn:E.
  induction H; try discriminate; inversion E; subst.
  - exists 0, e2. auto.
  - destruct (IHsealcomp eq_refl) as (n & f1 & -> & ?).
    exists (S n), f1. auto.
Qed.

Lemma sim_inv_unbox : forall a f, sealcomp (exp_unbox a) f ->
  exists n f1, f = seals n (exp_unbox f1) /\ sealcomp a f1.
Proof.
  intros a f H. remember (exp_unbox a) as e eqn:E.
  induction H; try discriminate; inversion E; subst.
  - exists 0, e2. auto.
  - destruct (IHsealcomp eq_refl) as (n & f1 & -> & ?).
    exists (S n), f1. auto.
Qed.

Lemma sim_inv_read : forall a x f, sealcomp (exp_record_read a x) f ->
  exists n f1, f = seals n (exp_record_read f1 x) /\ sealcomp a f1.
Proof.
  intros a x f H. remember (exp_record_read a x) as e eqn:E.
  induction H; try discriminate; inversion E; subst.
  - exists 0, e2. auto.
  - destruct (IHsealcomp eq_refl) as (n & f1 & -> & ?).
    exists (S n), f1. auto.
Qed.

Lemma sim_inv_abs : forall T a f, sealcomp (exp_abs T a) f ->
  exists n g, f = seals n (exp_abs T g) /\ sealcomp a g.
Proof.
  intros T a f H. remember (exp_abs T a) as e eqn:E.
  induction H; try discriminate; inversion E; subst.
  - exists 0, e2. auto.
  - destruct (IHsealcomp eq_refl) as (n & f1 & -> & ?).
    exists (S n), f1. auto.
Qed.

Lemma sim_inv_tabs : forall T a f, sealcomp (exp_tabs T a) f ->
  exists n g, f = seals n (exp_tabs T g) /\ sealcomp a g.
Proof.
  intros T a f H. remember (exp_tabs T a) as e eqn:E.
  induction H; try discriminate; inversion E; subst.
  - exists 0, e2. auto.
  - destruct (IHsealcomp eq_refl) as (n & f1 & -> & ?).
    exists (S n), f1. auto.
Qed.

Lemma sim_inv_ref : forall l f, sealcomp (exp_ref l) f ->
  exists n, f = seals n (exp_ref l).
Proof.
  intros l f H. remember (exp_ref l) as e eqn:E.
  induction H; try discriminate; inversion E; subst.
  - exists 0. auto.
  - destruct (IHsealcomp eq_refl) as (n & ->).
    exists (S n). auto.
Qed.

Lemma sim_inv_record : forall r f, sealcomp (exp_record r) f ->
  exists n r2, f = seals n (exp_record r2) /\ sealcomp_rec_comp r r2.
Proof.
  intros r f H. remember (exp_record r) as e eqn:E.
  induction H; try discriminate; inversion E; subst.
  - exists 0, r2. auto.
  - destruct (IHsealcomp eq_refl) as (n & r2 & -> & ?).
    exists (S n), r2. auto.
Qed.

Lemma sim_inv_seal : forall a f, sealcomp (exp_seal a) f ->
  exists n g, f = seals (S n) g /\ sealcomp a g.
Proof.
  intros a f H. remember (exp_seal a) as e eqn:E.
  induction H; try discriminate; inversion E; subst.
  - exists 0, e2. auto.
  - destruct (IHsealcomp eq_refl) as (n & g & -> & ?).
    exists (S n), g. auto.
Qed.

Lemma sim_unseal : forall a f, sealcomp (exp_seal a) f -> sealcomp a f.
Proof.
  intros a f H. destruct (sim_inv_seal _ _ H) as (n & g & -> & ?).
  apply sealcomp_seals. auto.
Qed.

Lemma sim_inv_seal_ref : forall l f, sealcomp (exp_seal (exp_ref l)) f ->
  exists n, f = seals (S n) (exp_ref l).
Proof.
  intros l f H. destruct (sim_inv_seal _ _ H) as (n & g & -> & H1).
  destruct (sim_inv_ref _ _ H1) as (k & ->).
  exists (n + k). rewrite sim_seals_seals. reflexivity.
Qed.

Lemma sim_inv_seal_record : forall r f, sealcomp (exp_seal (exp_record r)) f ->
  exists n r2, f = seals (S n) (exp_record r2) /\ sealcomp_rec_comp r r2.
Proof.
  intros r f H. destruct (sim_inv_seal _ _ H) as (n & g & -> & H1).
  destruct (sim_inv_record _ _ H1) as (k & r2 & -> & H2).
  exists (n + k), r2. rewrite sim_seals_seals. auto.
Qed.

(** ---- misc facts ---- *)

Lemma sim_expr_seals : forall n g, expr (seals n g) -> expr g.
Proof. induction n; intros g H; simpl in H; [auto | inversion H; auto]. Qed.

Lemma sim_typing_seals : forall n g R T, typing empty R (seals n g) T ->
  exists T0, typing empty R g T0.
Proof.
  induction n; intros g R T H; simpl in H.
  - eauto.
  - destruct (typing_inv_seal _ _ _ _ H) as (T1 & H1 & _). eauto.
Qed.

Lemma sim_peel : forall n g R T, typing empty R (seals n g) T ->
  exists T0, typing empty R g T0 /\ expr g.
Proof.
  intros n g R T H. destruct (sim_typing_seals _ _ _ _ H) as (T0 & H0).
  exists T0. split; auto. destruct (typing_regular _ _ _ _ H0) as (_ & _ & ? & _). auto.
Qed.

Lemma sim_wf_store : forall R ns, typing_store empty R ns -> well_formed_store ns.
Proof.
  intros R ns Hst l v Hm. destruct (Hst l) as [_ H2].
  destruct (H2 v Hm) as (T & Hv & _). auto.
Qed.

Lemma sim_store_lookup : forall s ns l v, sealcomp_store s ns ->
  LabelMapImpl.MapsTo l v s -> exists v', LabelMapImpl.MapsTo l v' ns /\ sealcomp v v'.
Proof. intros s ns l v [H _] Hm. apply H; auto. Qed.

(** ---- (b) f-side helper reductions ---- *)

Lemma sim_redm_trans : forall a s b s1 c s2,
  redm a s b s1 -> redm b s1 c s2 -> redm a s c s2.
Proof.
  intros a s b s1 c s2 H. induction H; intros H2.
  - subst; auto.
  - eapply redm_step; eauto.
Qed.

Lemma sim_redm_ctx : forall (C : exp -> exp),
  (forall a s a' s', red a s a' s' -> red (C a) s (C a') s') ->
  forall a s a' s', redm a s a' s' -> redm (C a) s (C a') s'.
Proof.
  intros C HC a s a' s' H. induction H.
  - subst. apply redm_eq; auto.
  - eapply redm_step; eauto.
Qed.

Lemma sim_redm_app_1 : forall a b a' s s', expr b -> redm a s a' s' ->
  redm (exp_app a b) s (exp_app a' b) s'.
Proof.
  intros. apply (sim_redm_ctx (fun x => exp_app x b)); auto.
  intros. apply red_app_1; auto.
Qed.

Lemma sim_redm_app_2 : forall v b b' s s', value v -> redm b s b' s' ->
  redm (exp_app v b) s (exp_app v b') s'.
Proof.
  intros. apply (sim_redm_ctx (fun x => exp_app v x)); auto.
  intros. apply red_app_2; auto.
Qed.

Lemma sim_redm_tapp : forall a V a' s s', type V -> redm a s a' s' ->
  redm (exp_tapp a V) s (exp_tapp a' V) s'.
Proof.
  intros. apply (sim_redm_ctx (fun x => exp_tapp x V)); auto.
  intros. apply red_tapp; auto.
Qed.

Lemma sim_redm_let : forall a b a' s s', body_e b -> redm a s a' s' ->
  redm (exp_let a b) s (exp_let a' b) s'.
Proof.
  intros. apply (sim_redm_ctx (fun x => exp_let x b)); auto.
  intros. apply red_let_1; auto.
Qed.

Lemma sim_redm_box : forall a a' s s', redm a s a' s' ->
  redm (exp_box a) s (exp_box a') s'.
Proof.
  intros. apply (sim_redm_ctx (fun x => exp_box x)); auto.
  intros. apply red_box_1; auto.
Qed.

Lemma sim_redm_unbox : forall a a' s s', redm a s a' s' ->
  redm (exp_unbox a) s (exp_unbox a') s'.
Proof.
  intros. apply (sim_redm_ctx (fun x => exp_unbox x)); auto.
  intros. apply red_unbox_1; auto.
Qed.

Lemma sim_redm_seal : forall a a' s s', redm a s a' s' ->
  redm (exp_seal a) s (exp_seal a') s'.
Proof.
  intros. apply (sim_redm_ctx (fun x => exp_seal x)); auto.
  intros. apply red_seal_1; auto.
Qed.

Lemma sim_redm_seals : forall n a a' s s', redm a s a' s' ->
  redm (seals n a) s (seals n a') s'.
Proof.
  induction n; intros; simpl; auto. apply sim_redm_seal; auto.
Qed.

Lemma sim_redm_set_box_1 : forall a b a' s s', expr b -> redm a s a' s' ->
  redm (exp_set_box a b) s (exp_set_box a' b) s'.
Proof.
  intros. apply (sim_redm_ctx (fun x => exp_set_box x b)); auto.
  intros. apply red_set_box_1; auto.
Qed.

Lemma sim_redm_set_box_2 : forall v b b' s s', value v -> redm b s b' s' ->
  redm (exp_set_box v b) s (exp_set_box v b') s'.
Proof.
  intros. apply (sim_redm_ctx (fun x => exp_set_box v x)); auto.
  intros. apply red_set_box_2; auto.
Qed.

Lemma sim_redm_read : forall a x a' s s', redm a s a' s' ->
  redm (exp_record_read a x) s (exp_record_read a' x) s'.
Proof.
  intros. apply (sim_redm_ctx (fun y => exp_record_read y x)); auto.
  intros. apply red_record_read_1; auto.
Qed.

Lemma sim_redm_write_1 : forall a x b a' s s', expr b -> redm a s a' s' ->
  redm (exp_record_write a x b) s (exp_record_write a' x b) s'.
Proof.
  intros. apply (sim_redm_ctx (fun y => exp_record_write y x b)); auto.
  intros. apply red_record_write_1; auto.
Qed.

Lemma sim_redm_write_2 : forall v x b b' s s', value v -> redm b s b' s' ->
  redm (exp_record_write v x b) s (exp_record_write v x b') s'.
Proof.
  intros. apply (sim_redm_ctx (fun y => exp_record_write v x y)); auto.
  intros. apply red_record_write_2; auto.
Qed.

(** record component multi-step *)
Inductive sim_redr : rec_comp -> store -> rec_comp -> store -> Prop :=
  | sim_redr_refl : forall r s, sim_redr r s r s
  | sim_redr_step : forall r s r1 s1 r2 s2,
      red_record_comp r s r1 s1 -> sim_redr r1 s1 r2 s2 -> sim_redr r s r2 s2.

Lemma sim_redr_trans : forall r s r1 s1 r2 s2,
  sim_redr r s r1 s1 -> sim_redr r1 s1 r2 s2 -> sim_redr r s r2 s2.
Proof.
  intros r s r1 s1 r2 s2 H. induction H; auto.
  intros. eapply sim_redr_step; eauto.
Qed.

Lemma sim_redr_exp_1 : forall a e r s e' s', record_comp r -> redm e s e' s' ->
  sim_redr (rec_exp a e r) s (rec_exp a e' r) s'.
Proof.
  intros a e r s e' s' Hr H. induction H.
  - subst. apply sim_redr_refl.
  - eapply sim_redr_step; [apply red_record_exp_1; eauto | auto].
Qed.

Lemma sim_redr_ref : forall a l r s r' s', sim_redr r s r' s' ->
  sim_redr (rec_ref a l r) s (rec_ref a l r') s'.
Proof.
  intros a l r s r' s' H. induction H.
  - apply sim_redr_refl.
  - eapply sim_redr_step; [apply red_record_ref; eauto | auto].
Qed.

Lemma sim_redr_record : forall r s r' s', sim_redr r s r' s' ->
  redm (exp_record r) s (exp_record r') s'.
Proof.
  intros r s r' s' H. induction H.
  - apply redm_eq; auto.
  - eapply redm_step; [apply red_record; eauto | auto].
Qed.

(** seals reductions *)
Lemma sim_seals_abs : forall m T g ns, well_formed_store ns -> expr (exp_abs T g) ->
  redm (seals m (exp_abs T g)) ns (exp_abs T g) ns.
Proof.
  induction m; intros T g ns Hw He; simpl.
  - apply redm_eq; auto.
  - eapply sim_redm_trans; [apply sim_redm_seal; apply IHm; auto |].
    eapply redm_step; [apply red_seal_abs; auto | apply redm_eq; auto].
Qed.

Lemma sim_seals_tabs : forall m T g ns, well_formed_store ns -> expr (exp_tabs T g) ->
  redm (seals m (exp_tabs T g)) ns (exp_tabs T g) ns.
Proof.
  induction m; intros T g ns Hw He; simpl.
  - apply redm_eq; auto.
  - eapply sim_redm_trans; [apply sim_redm_seal; apply IHm; auto |].
    eapply redm_step; [apply red_seal_tabs; auto | apply redm_eq; auto].
Qed.

Lemma sim_seals_ref : forall m l ns, well_formed_store ns ->
  redm (seals (S m) (exp_ref l)) ns (exp_seal (exp_ref l)) ns.
Proof.
  induction m; intros l ns Hw.
  - simpl. apply redm_eq; auto.
  - eapply sim_redm_trans; [apply sim_redm_seal; apply IHm; auto |].
    eapply redm_step; [apply red_seal_sealed_ref; auto | apply redm_eq; auto].
Qed.

Lemma sim_seals_record : forall m r ns, well_formed_store ns -> value_record_comp r ->
  redm (seals (S m) (exp_record r)) ns (exp_seal (exp_record r)) ns.
Proof.
  induction m; intros r ns Hw Hv.
  - simpl. apply redm_eq; auto.
  - eapply sim_redm_trans; [apply sim_redm_seal; apply IHm; auto |].
    eapply redm_step; [apply red_seal_sealed_record; auto | apply redm_eq; auto].
Qed.

(** value collapsing *)
Lemma sim_value : forall v f ns, value v -> sealcomp v f -> expr f ->
  well_formed_store ns ->
  exists w, redm f ns w ns /\ value w /\ sealcomp v w.
Proof.
  intros v f ns Hv. destruct Hv; intros Hsc Hex Hw.
  - destruct (sim_inv_abs _ _ _ Hsc) as (n & g & -> & Hg).
    apply sim_expr_seals in Hex.
    exists (exp_abs T g). repeat split; auto using sim_seals_abs, sealcomp_abs.
    apply value_abs; auto.
  - destruct (sim_inv_tabs _ _ _ Hsc) as (n & g & -> & Hg).
    apply sim_expr_seals in Hex.
    exists (exp_tabs T g). repeat split; auto using sim_seals_tabs, sealcomp_tabs.
    apply value_tabs; auto.
  - destruct (sim_inv_ref _ _ Hsc) as (n & ->).
    destruct n.
    + exists (exp_ref l). repeat split; auto using value_ref, sealcomp_ref. apply redm_eq; auto.
    + exists (exp_seal (exp_ref l)). repeat split;
        auto using value_sealed_ref, sealcomp_ref, sealcomp_multiple_seal, sim_seals_ref.
  - destruct (sim_inv_seal_ref _ _ Hsc) as (n & ->).
    exists (exp_seal (exp_ref l)). repeat split;
      auto using value_sealed_ref, sealcomp_ref, sealcomp_seal, sim_seals_ref.
  - destruct (sim_inv_record _ _ Hsc) as (n & r2 & -> & Hr).
    pose proof (sealcomp_rec_value_fwd _ _ Hr H) as Hv2.
    destruct n.
    + exists (exp_record r2). repeat split; auto using value_record, sealcomp_record.
      apply redm_eq; auto.
    + exists (exp_seal (exp_record r2)). repeat split;
        auto using value_sealed_record, sealcomp_record, sealcomp_multiple_seal, sim_seals_record.
  - destruct (sim_inv_seal_record _ _ Hsc) as (n & r2 & -> & Hr).
    pose proof (sealcomp_rec_value_fwd _ _ Hr H) as Hv2.
    exists (exp_seal (exp_record r2)). repeat split;
      auto using value_sealed_record, sealcomp_record, sealcomp_seal, sim_seals_record.
Qed.

Lemma sim_value_typed : forall v f ns R T, value v -> sealcomp v f ->
  typing empty R f T -> typing_store empty R ns ->
  exists w, redm f ns w ns /\ value w /\ sealcomp v w.
Proof.
  intros v f ns R T Hv Hsc Hty Hst.
  destruct (typing_regular _ _ _ _ Hty) as (_ & _ & Hex & _).
  eapply sim_value; eauto using sim_wf_store.
Qed.

(** ---- (c) preservation_multi ---- *)
Lemma sim_preservation_multi : forall f ns f1 ns1, redm f ns f1 ns1 ->
  forall R T, typing empty R f T -> typing_store empty R ns ->
  exists R', typing empty R' f1 T /\ typing_store empty R' ns1.
Proof.
  intros f ns f1 ns1 H. induction H; intros R T Hty Hst.
  - subst. eauto.
  - destruct (preservation _ _ _ _ _ _ Hty Hst H) as (R' & _ & Hty' & Hst').
    eapply IHredm; eauto.
Qed.

(** ---- (d) one-step simulation ---- *)

Ltac sim_split := split; [|split].

Definition sim_P (e : exp) (s : store) (e1 : exp) (s1 : store) : Prop :=
  forall f ns R T, sealcomp e f -> sealcomp_store s ns ->
    typing empty R f T -> typing_store empty R ns ->
    exists f1 ns1, redm f ns f1 ns1 /\ sealcomp e1 f1 /\ sealcomp_store s1 ns1.

Definition sim_Q (r : rec_comp) (s : store) (r1 : rec_comp) (s1 : store) : Prop :=
  forall r2 ns R T, sealcomp_rec_comp r r2 -> sealcomp_store s ns ->
    typing_record_comp empty R r2 T -> typing_store empty R ns ->
    exists r2' ns1, sim_redr r2 ns r2' ns1 /\ sealcomp_rec_comp r1 r2' /\ sealcomp_store s1 ns1.

Lemma sim_goal_seals : forall n g e1 s1 ns,
  (exists g1 ns1, redm g ns g1 ns1 /\ sealcomp e1 g1 /\ sealcomp_store s1 ns1) ->
  exists f1 ns1, redm (seals n g) ns f1 ns1 /\ sealcomp e1 f1 /\ sealcomp_store s1 ns1.
Proof.
  intros n g e1 s1 ns (g1 & ns1 & H1 & H2 & H3).
  exists (seals n g1), ns1. sim_split; auto using sim_redm_seals, sealcomp_seals.
Qed.

Lemma sim_expr_app : forall a b, expr (exp_app a b) -> expr a /\ expr b.
Proof. intros a b H. inversion H; auto. Qed.
Lemma sim_expr_tapp : forall a V, expr (exp_tapp a V) -> expr a /\ type V.
Proof. intros a b H. inversion H; auto. Qed.
Lemma sim_expr_let : forall a b, expr (exp_let a b) -> expr a /\ body_e b.
Proof. intros a b H. inversion H; split; auto. exists L; auto. Qed.
Lemma sim_expr_set_box : forall a b, expr (exp_set_box a b) -> expr a /\ expr b.
Proof. intros a b H. inversion H; auto. Qed.
Lemma sim_expr_write : forall a x b, expr (exp_record_write a x b) -> expr a /\ expr b.
Proof. intros a x b H. inversion H; auto. Qed.

(* a general helper for "context on first subterm" cases isn't possible uniformly;
   we write each case. *)

Lemma sim_case_app_1 : forall e1 e1' s1 s1' e2, expr e2 ->
  sim_P e1 s1 e1' s1' -> sim_P (exp_app e1 e2) s1 (exp_app e1' e2) s1'.
Proof.
  intros e1 e1' s1 s1' e2 Hex IH f ns R T Hsc Hs Hty Hst.
  destruct (sim_inv_app _ _ _ Hsc) as (n & g1 & g2 & -> & H1 & H2).
  apply sim_goal_seals.
  destruct (sim_peel _ _ _ _ Hty) as (T0 & Hty0 & Hex0).
  destruct (typing_inv_app _ _ _ _ _ Hty0) as (A & B & Hg1 & Hg2 & _).
  destruct (sim_expr_app _ _ Hex0) as [Eg1 Eg2].
  destruct (IH _ _ _ _ H1 Hs Hg1 Hst) as (f1' & ns1 & Hr & Hsc' & Hs').
  exists (exp_app f1' g2), ns1. sim_split; auto using sim_redm_app_1, sealcomp_app.
Qed.

Lemma sim_case_app_2 : forall e1 e2 s2 e2' s2', value e1 ->
  sim_P e2 s2 e2' s2' -> sim_P (exp_app e1 e2) s2 (exp_app e1 e2') s2'.
Proof.
  intros e1 e2 s2 e2' s2' Hv IH f ns R T Hsc Hs Hty Hst.
  destruct (sim_inv_app _ _ _ Hsc) as (n & g1 & g2 & -> & H1 & H2).
  apply sim_goal_seals.
  destruct (sim_peel _ _ _ _ Hty) as (T0 & Hty0 & Hex0).
  destruct (typing_inv_app _ _ _ _ _ Hty0) as (A & B & Hg1 & Hg2 & _).
  destruct (sim_expr_app _ _ Hex0) as [Eg1 Eg2].
  destruct (sim_value_typed _ _ _ _ _ Hv H1 Hg1 Hst) as (w & Hr1 & Hwv & Hsw).
  destruct (IH _ _ _ _ H2 Hs Hg2 Hst) as (f2' & ns1 & Hr & Hsc' & Hs').
  exists (exp_app w f2'), ns1. split; [|split; auto using sealcomp_app].
  eapply sim_redm_trans; [apply sim_redm_app_1; eauto |].
  apply sim_redm_app_2; auto.
Qed.

Lemma sim_case_tapp : forall e1 e1' s1 s1' V, type V ->
  sim_P e1 s1 e1' s1' -> sim_P (exp_tapp e1 V) s1 (exp_tapp e1' V) s1'.
Proof.
  intros e1 e1' s1 s1' V Hty' IH f ns R T Hsc Hs Hty Hst.
  destruct (sim_inv_tapp _ _ _ Hsc) as (n & g1 & -> & H1).
  apply sim_goal_seals.
  destruct (sim_peel _ _ _ _ Hty) as (T0 & Hty0 & Hex0).
  destruct (typing_inv_tapp _ _ _ _ _ Hty0) as (A & B & Hg1 & _).
  destruct (IH _ _ _ _ H1 Hs Hg1 Hst) as (f1' & ns1 & Hr & Hsc' & Hs').
  exists (exp_tapp f1' V), ns1. sim_split; auto using sim_redm_tapp, sealcomp_tapp.
Qed.

Lemma sim_case_abs : forall T e1 s1 v2, well_formed_store s1 -> expr (exp_abs T e1) ->
  value v2 -> sim_P (exp_app (exp_abs T e1) v2) s1 (open_ee e1 v2) s1.
Proof.
  intros T e1 s1 v2 Hw Hex Hv. intros f ns R T0 Hsc Hs Hty Hst.
  destruct (sim_inv_app _ _ _ Hsc) as (n & g1 & g2 & -> & H1 & H2).
  apply sim_goal_seals.
  destruct (sim_peel _ _ _ _ Hty) as (T1 & Hty0 & Hex0).
  destruct (typing_inv_app _ _ _ _ _ Hty0) as (A & B & Hg1 & Hg2 & _).
  destruct (sim_expr_app _ _ Hex0) as [Eg1 Eg2].
  destruct (sim_inv_abs _ _ _ H1) as (m & h & -> & Hh).
  destruct (sim_value_typed _ _ _ _ _ Hv H2 Hg2 Hst) as (w & Hr2 & Hwv & Hsw).
  assert (Hwf := sim_wf_store _ _ Hst).
  assert (Eh := sim_expr_seals _ _ Eg1).
  exists (open_ee h w), ns. split; [|split; auto].
  - eapply sim_redm_trans; [apply sim_redm_app_1; [exact Eg2 | apply sim_seals_abs; auto] |].
    eapply sim_redm_trans; [apply sim_redm_app_2; [apply value_abs; auto | exact Hr2] |].
    eapply redm_step; [apply red_abs; auto | apply redm_eq; auto].
  - apply sealcomp_open_ee; auto.
Qed.

Lemma sim_case_tabs : forall T1 e1 s1 T2, well_formed_store s1 -> expr (exp_tabs T1 e1) ->
  type T2 -> sim_P (exp_tapp (exp_tabs T1 e1) T2) s1 (open_te e1 T2) s1.
Proof.
  intros T1 e1 s1 T2 Hw Hex Hty2. intros f ns R T0 Hsc Hs Hty Hst.
  destruct (sim_inv_tapp _ _ _ Hsc) as (n & g1 & -> & H1).
  apply sim_goal_seals.
  destruct (sim_peel _ _ _ _ Hty) as (T3 & Hty0 & Hex0).
  destruct (sim_expr_tapp _ _ Hex0) as [Eg1 _].
  destruct (sim_inv_tabs _ _ _ H1) as (m & h & -> & Hh).
  assert (Hwf := sim_wf_store _ _ Hst).
  assert (Eh := sim_expr_seals _ _ Eg1).
  exists (open_te h T2), ns. split; [|split; auto].
  - eapply sim_redm_trans; [apply sim_redm_tapp; [exact Hty2 | apply sim_seals_tabs; auto] |].
    eapply redm_step; [apply red_tabs; auto | apply redm_eq; auto].
  - apply sealcomp_open_te; auto.
Qed.

Lemma sim_case_let_1 : forall e1 e1' s1 s1' e2, body_e e2 ->
  sim_P e1 s1 e1' s1' -> sim_P (exp_let e1 e2) s1 (exp_let e1' e2) s1'.
Proof.
  intros e1 e1' s1 s1' e2 Hb IH f ns R T Hsc Hs Hty Hst.
  destruct (sim_inv_let _ _ _ Hsc) as (n & g1 & g2 & -> & H1 & H2).
  apply sim_goal_seals.
  destruct (sim_peel _ _ _ _ Hty) as (T0 & Hty0 & Hex0).
  destruct (typing_inv_let _ _ _ _ _ Hty0) as (A & B & L & Hg1 & _).
  destruct (sim_expr_let _ _ Hex0) as [Eg1 Eg2].
  destruct (IH _ _ _ _ H1 Hs Hg1 Hst) as (f1' & ns1 & Hr & Hsc' & Hs').
  exists (exp_let f1' g2), ns1. sim_split; auto using sim_redm_let, sealcomp_let.
Qed.

Lemma sim_case_let : forall v1 e2 s2, well_formed_store s2 -> value v1 -> body_e e2 ->
  sim_P (exp_let v1 e2) s2 (open_ee e2 v1) s2.
Proof.
  intros v1 e2 s2 Hw Hv Hb. intros f ns R T Hsc Hs Hty Hst.
  destruct (sim_inv_let _ _ _ Hsc) as (n & g1 & g2 & -> & H1 & H2).
  apply sim_goal_seals.
  destruct (sim_peel _ _ _ _ Hty) as (T0 & Hty0 & Hex0).
  destruct (typing_inv_let _ _ _ _ _ Hty0) as (A & B & L & Hg1 & _).
  destruct (sim_expr_let _ _ Hex0) as [Eg1 Eg2].
  destruct (sim_value_typed _ _ _ _ _ Hv H1 Hg1 Hst) as (w & Hr & Hwv & Hsw).
  assert (Hwf := sim_wf_store _ _ Hst).
  exists (open_ee g2 w), ns. split; [|split; auto].
  - eapply sim_redm_trans; [apply sim_redm_let; eauto |].
    eapply redm_step; [apply red_let; auto | apply redm_eq; auto].
  - apply sealcomp_open_ee; auto.
Qed.

Lemma sim_case_box_1 : forall e1 e1' s1 s1',
  sim_P e1 s1 e1' s1' -> sim_P (exp_box e1) s1 (exp_box e1') s1'.
Proof.
  intros e1 e1' s1 s1' IH f ns R T Hsc Hs Hty Hst.
  destruct (sim_inv_box _ _ Hsc) as (n & g1 & -> & H1).
  apply sim_goal_seals.
  destruct (sim_peel _ _ _ _ Hty) as (T0 & Hty0 & Hex0).
  destruct (typing_inv_box _ _ _ _ Hty0) as (A & Hg1 & _).
  destruct (IH _ _ _ _ H1 Hs Hg1 Hst) as (f1' & ns1 & Hr & Hsc' & Hs').
  exists (exp_box f1'), ns1. sim_split; auto using sim_redm_box, sealcomp_box.
Qed.

Lemma sim_case_box_ref : forall v1 l s1, well_formed_store s1 -> value v1 ->
  l = fresh_label_for_store s1 ->
  sim_P (exp_box v1) s1 (exp_ref l) (LabelMapImpl.add l v1 s1).
Proof.
  intros v1 l s1 Hw Hv El. intros f ns R T Hsc Hs Hty Hst. subst l.
  destruct (sim_inv_box _ _ Hsc) as (n & g1 & -> & H1).
  apply sim_goal_seals.
  destruct (sim_peel _ _ _ _ Hty) as (T0 & Hty0 & Hex0).
  destruct (typing_inv_box _ _ _ _ Hty0) as (A & Hg1 & _).
  destruct (sim_value_typed _ _ _ _ _ Hv H1 Hg1 Hst) as (w & Hr & Hwv & Hsw).
  assert (Hwf := sim_wf_store _ _ Hst).
  rewrite (sealcomp_store_fresh _ _ Hs). exists (exp_ref (fresh_label_for_store ns)), (LabelMapImpl.add (fresh_label_for_store ns) w ns). split; [|split].
  - eapply sim_redm_trans; [apply sim_redm_box; eauto |].
    eapply redm_step; [apply red_box_ref; auto | apply redm_eq; auto].
  - apply sealcomp_ref.
  - apply sealcomp_store_add; auto.
Qed.

Lemma sim_case_unbox_1 : forall e1 e1' s1 s1',
  sim_P e1 s1 e1' s1' -> sim_P (exp_unbox e1) s1 (exp_unbox e1') s1'.
Proof.
  intros e1 e1' s1 s1' IH f ns R T Hsc Hs Hty Hst.
  destruct (sim_inv_unbox _ _ Hsc) as (n & g1 & -> & H1).
  apply sim_goal_seals.
  destruct (sim_peel _ _ _ _ Hty) as (T0 & Hty0 & Hex0).
  assert (Hg1 : exists A, typing empty R g1 A).
  { destruct (typing_inv_unbox _ _ _ _ Hty0) as [(A & Hg1 & _) | (A & Hg1 & _)]; eauto. }
  destruct Hg1 as (A & Hg1).
  destruct (IH _ _ _ _ H1 Hs Hg1 Hst) as (f1' & ns1 & Hr & Hsc' & Hs').
  exists (exp_unbox f1'), ns1. sim_split; auto using sim_redm_unbox, sealcomp_unbox.
Qed.

Lemma sim_case_unbox_ref : forall l v1 s1, well_formed_store s1 -> value v1 ->
  LabelMapImpl.MapsTo l v1 s1 -> sim_P (exp_unbox (exp_ref l)) s1 v1 s1.
Proof.
  intros l v1 s1 Hw Hv Hm. intros f ns R T Hsc Hs Hty Hst.
  destruct (sim_inv_unbox _ _ Hsc) as (n & g1 & -> & H1).
  apply sim_goal_seals.
  destruct (sim_inv_ref _ _ H1) as (m & ->).
  destruct (sim_store_lookup _ _ _ _ Hs Hm) as (v' & Hm' & Hsc').
  assert (Hwf := sim_wf_store _ _ Hst).
  assert (Hv' := Hwf _ _ Hm').
  destruct m.
  - exists v', ns. split; [|split; auto].
    simpl. eapply redm_step; [apply (red_unbox_ref l v' ns); auto | apply redm_eq; auto].
  - exists (exp_seal v'), ns. split; [|split; auto using sealcomp_multiple_seal].
    eapply sim_redm_trans; [apply sim_redm_unbox; apply sim_seals_ref; auto |].
    eapply redm_step; [apply (red_unbox_sealed_ref l v' ns); auto | apply redm_eq; auto].
Qed.

Lemma sim_case_unbox_sealed_ref : forall l v1 s1, well_formed_store s1 -> value v1 ->
  LabelMapImpl.MapsTo l v1 s1 ->
  sim_P (exp_unbox (exp_seal (exp_ref l))) s1 (exp_seal v1) s1.
Proof.
  intros l v1 s1 Hw Hv Hm. intros f ns R T Hsc Hs Hty Hst.
  destruct (sim_inv_unbox _ _ Hsc) as (n & g1 & -> & H1).
  apply sim_goal_seals.
  destruct (sim_inv_seal_ref _ _ H1) as (m & ->).
  destruct (sim_store_lookup _ _ _ _ Hs Hm) as (v' & Hm' & Hsc').
  assert (Hwf := sim_wf_store _ _ Hst).
  assert (Hv' := Hwf _ _ Hm').
  exists (exp_seal v'), ns. split; [|split; auto using sealcomp_seal].
  eapply sim_redm_trans; [apply sim_redm_unbox; apply sim_seals_ref; auto |].
  eapply redm_step; [apply (red_unbox_sealed_ref l v' ns); auto | apply redm_eq; auto].
Qed.

Lemma sim_case_set_box_1 : forall e1 s1 e1' s1' e2, expr e2 ->
  sim_P e1 s1 e1' s1' -> sim_P (exp_set_box e1 e2) s1 (exp_set_box e1' e2) s1'.
Proof.
  intros e1 s1 e1' s1' e2 Hex IH f ns R T Hsc Hs Hty Hst.
  destruct (sim_inv_set_box _ _ _ Hsc) as (n & g1 & g2 & -> & H1 & H2).
  apply sim_goal_seals.
  destruct (sim_peel _ _ _ _ Hty) as (T0 & Hty0 & Hex0).
  destruct (typing_inv_set_box _ _ _ _ _ Hty0) as (A & Hg1 & Hg2 & _).
  destruct (sim_expr_set_box _ _ Hex0) as [Eg1 Eg2].
  destruct (IH _ _ _ _ H1 Hs Hg1 Hst) as (f1' & ns1 & Hr & Hsc' & Hs').
  exists (exp_set_box f1' g2), ns1. sim_split; auto using sim_redm_set_box_1, sealcomp_set_box.
Qed.

Lemma sim_case_set_box_2 : forall v1 e2 s2 e2' s2', value v1 ->
  sim_P e2 s2 e2' s2' -> sim_P (exp_set_box v1 e2) s2 (exp_set_box v1 e2') s2'.
Proof.
  intros v1 e2 s2 e2' s2' Hv IH f ns R T Hsc Hs Hty Hst.
  destruct (sim_inv_set_box _ _ _ Hsc) as (n & g1 & g2 & -> & H1 & H2).
  apply sim_goal_seals.
  destruct (sim_peel _ _ _ _ Hty) as (T0 & Hty0 & Hex0).
  destruct (typing_inv_set_box _ _ _ _ _ Hty0) as (A & Hg1 & Hg2 & _).
  destruct (sim_expr_set_box _ _ Hex0) as [Eg1 Eg2].
  destruct (sim_value_typed _ _ _ _ _ Hv H1 Hg1 Hst) as (w & Hr1 & Hwv & Hsw).
  destruct (IH _ _ _ _ H2 Hs Hg2 Hst) as (f2' & ns1 & Hr & Hsc' & Hs').
  exists (exp_set_box w f2'), ns1. split; [|split; auto using sealcomp_set_box].
  eapply sim_redm_trans; [apply sim_redm_set_box_1; eauto |].
  apply sim_redm_set_box_2; auto.
Qed.

Lemma sim_case_set_box_ref : forall l v1 v2 s1, well_formed_store s1 -> value v1 -> value v2 ->
  LabelMapImpl.MapsTo l v1 s1 ->
  sim_P (exp_set_box (exp_ref l) v2) s1 v1 (LabelMapImpl.add l v2 s1).
Proof.
  intros l v1 v2 s1 Hw Hv1 Hv2 Hm. intros f ns R T Hsc Hs Hty Hst.
  destruct (sim_inv_set_box _ _ _ Hsc) as (n & g1 & g2 & -> & H1 & H2).
  apply sim_goal_seals.
  destruct (sim_peel _ _ _ _ Hty) as (T0 & Hty0 & Hex0).
  destruct (typing_inv_set_box _ _ _ _ _ Hty0) as (A & Hg1 & Hg2 & _).
  destruct (sim_expr_set_box _ _ Hex0) as [Eg1 Eg2].
  destruct (sim_inv_ref _ _ H1) as (m & ->).
  destruct m.
  2: { exfalso. exact (typing_seal_nm _ _ _ _ Hg1). }
  simpl in *.
  destruct (sim_value_typed _ _ _ _ _ Hv2 H2 Hg2 Hst) as (w & Hr2 & Hwv & Hsw).
  destruct (sim_store_lookup _ _ _ _ Hs Hm) as (v' & Hm' & Hsc').
  assert (Hwf := sim_wf_store _ _ Hst).
  assert (Hv' := Hwf _ _ Hm').
  exists v', (LabelMapImpl.add l w ns). split; [|split; auto using sealcomp_store_add].
  eapply sim_redm_trans; [apply sim_redm_set_box_2; [apply value_ref | exact Hr2] |].
  eapply redm_step; [apply (red_set_box_ref l v' w ns); auto | apply redm_eq; auto].
Qed.

Lemma sim_case_seal_1 : forall e1 s1 e1' s1',
  sim_P e1 s1 e1' s1' -> sim_P (exp_seal e1) s1 (exp_seal e1') s1'.
Proof.
  intros e1 s1 e1' s1' IH f ns R T Hsc Hs Hty Hst.
  destruct (sim_inv_seal _ _ Hsc) as (n & g & -> & H1).
  simpl in Hty.
  destruct (typing_inv_seal _ _ _ _ Hty) as (A & Hg & _).
  destruct (IH (seals n g) ns R A) as (f1' & ns1 & Hr & Hsc' & Hs'); auto using sealcomp_seals.
  exists (exp_seal f1'), ns1. simpl. sim_split; auto using sim_redm_seal, sealcomp_seal.
Qed.

(** removal of a seal around a value *)
Lemma sim_case_seal_rem : forall v s1, value v -> well_formed_store s1 ->
  sim_P (exp_seal v) s1 v s1.
Proof.
  intros v s1 Hv Hw. intros f ns R T Hsc Hs Hty Hst.
  destruct (sim_value_typed _ _ _ _ _ Hv (sim_unseal _ _ Hsc) Hty Hst) as (w & Hr & _ & Hsw).
  exists w, ns. auto.
Qed.

Lemma sim_case_record : forall r1 s1 r1' s1',
  sim_Q r1 s1 r1' s1' -> sim_P (exp_record r1) s1 (exp_record r1') s1'.
Proof.
  intros r1 s1 r1' s1' IH f ns R T Hsc Hs Hty Hst.
  destruct (sim_inv_record _ _ Hsc) as (n & r2 & -> & H1).
  apply sim_goal_seals.
  destruct (sim_peel _ _ _ _ Hty) as (T0 & Hty0 & Hex0).
  destruct (typing_inv_record _ _ _ _ Hty0) as (A & Hr & _).
  destruct (IH _ _ _ _ H1 Hs Hr Hst) as (r2' & ns1 & Hr' & Hsc' & Hs').
  exists (exp_record r2'), ns1. sim_split; auto using sim_redr_record, sealcomp_record.
Qed.

Lemma sim_case_read_1 : forall a e1 e1' s1 s1',
  sim_P e1 s1 e1' s1' -> sim_P (exp_record_read e1 a) s1 (exp_record_read e1' a) s1'.
Proof.
  intros a e1 e1' s1 s1' IH f ns R T Hsc Hs Hty Hst.
  destruct (sim_inv_read _ _ _ Hsc) as (n & g1 & -> & H1).
  apply sim_goal_seals.
  destruct (sim_peel _ _ _ _ Hty) as (T0 & Hty0 & Hex0).
  assert (Hg1 : exists A, typing empty R g1 A).
  { destruct (typing_inv_record_read _ _ _ _ _ Hty0) as [(A & Hg1 & _) | (A & Hg1 & _)]; eauto. }
  destruct Hg1 as (A & Hg1).
  destruct (IH _ _ _ _ H1 Hs Hg1 Hst) as (f1' & ns1 & Hr & Hsc' & Hs').
  exists (exp_record_read f1' a), ns1. sim_split; auto using sim_redm_read, sealcomp_record_read.
Qed.

Lemma sim_case_read_ref : forall r a l v1 s1, well_formed_store s1 -> value_record_comp r ->
  record_lookup_ref a r = Some l -> value v1 -> LabelMapImpl.MapsTo l v1 s1 ->
  sim_P (exp_record_read (exp_record r) a) s1 v1 s1.
Proof.
  intros r a l v1 s1 Hw Hvr Hl Hv Hm. intros f ns R T Hsc Hs Hty Hst.
  destruct (sim_inv_read _ _ _ Hsc) as (n & g1 & -> & H1).
  apply sim_goal_seals.
  destruct (sim_inv_record _ _ H1) as (m & r2 & -> & Hr).
  pose proof (sealcomp_rec_value_fwd _ _ Hr Hvr) as Hvr2.
  pose proof (sealcomp_rec_lookup a _ _ Hr) as Hlk.
  destruct (sim_store_lookup _ _ _ _ Hs Hm) as (v' & Hm' & Hsc').
  assert (Hwf := sim_wf_store _ _ Hst).
  assert (Hv' := Hwf _ _ Hm').
  destruct m.
  - exists v', ns. split; [|split; auto].
    simpl. eapply redm_step; [eapply red_record_read_ref; eauto; rewrite <- Hlk; eauto | apply redm_eq; auto].
  - exists (exp_seal v'), ns. split; [|split; auto using sealcomp_multiple_seal].
    eapply sim_redm_trans; [apply sim_redm_read; apply sim_seals_record; auto |].
    eapply redm_step; [eapply red_sealed_record_read_ref; eauto; rewrite <- Hlk; eauto | apply redm_eq; auto].
Qed.

Lemma sim_case_sealed_read_ref : forall r a l v1 s1, well_formed_store s1 ->
  value_record_comp r -> record_lookup_ref a r = Some l -> value v1 ->
  LabelMapImpl.MapsTo l v1 s1 ->
  sim_P (exp_record_read (exp_seal (exp_record r)) a) s1 (exp_seal v1) s1.
Proof.
  intros r a l v1 s1 Hw Hvr Hl Hv Hm. intros f ns R T Hsc Hs Hty Hst.
  destruct (sim_inv_read _ _ _ Hsc) as (n & g1 & -> & H1).
  apply sim_goal_seals.
  destruct (sim_inv_seal_record _ _ H1) as (m & r2 & -> & Hr).
  pose proof (sealcomp_rec_value_fwd _ _ Hr Hvr) as Hvr2.
  pose proof (sealcomp_rec_lookup a _ _ Hr) as Hlk.
  destruct (sim_store_lookup _ _ _ _ Hs Hm) as (v' & Hm' & Hsc').
  assert (Hwf := sim_wf_store _ _ Hst).
  assert (Hv' := Hwf _ _ Hm').
  exists (exp_seal v'), ns. split; [|split; auto using sealcomp_seal].
  eapply sim_redm_trans; [apply sim_redm_read; apply sim_seals_record; auto |].
  eapply redm_step; [eapply red_sealed_record_read_ref; eauto; rewrite <- Hlk; eauto | apply redm_eq; auto].
Qed.

Lemma sim_case_write_1 : forall a e1 s1 e1' s1' e2, expr e2 ->
  sim_P e1 s1 e1' s1' -> sim_P (exp_record_write e1 a e2) s1 (exp_record_write e1' a e2) s1'.
Proof.
  intros a e1 s1 e1' s1' e2 Hex IH f ns R T Hsc Hs Hty Hst.
  destruct (sim_inv_write _ _ _ _ Hsc) as (n & g1 & g2 & -> & H1 & H2).
  apply sim_goal_seals.
  destruct (sim_peel _ _ _ _ Hty) as (T0 & Hty0 & Hex0).
  destruct (typing_inv_record_write _ _ _ _ _ _ Hty0) as (A & Hg1 & Hg2 & _).
  destruct (sim_expr_write _ _ _ Hex0) as [Eg1 Eg2].
  destruct (IH _ _ _ _ H1 Hs Hg1 Hst) as (f1' & ns1 & Hr & Hsc' & Hs').
  exists (exp_record_write f1' a g2), ns1.
  sim_split; auto using sim_redm_write_1, sealcomp_record_write.
Qed.

Lemma sim_case_write_2 : forall a v1 e2 s2 e2' s2', value v1 ->
  sim_P e2 s2 e2' s2' -> sim_P (exp_record_write v1 a e2) s2 (exp_record_write v1 a e2') s2'.
Proof.
  intros a v1 e2 s2 e2' s2' Hv IH f ns R T Hsc Hs Hty Hst.
  destruct (sim_inv_write _ _ _ _ Hsc) as (n & g1 & g2 & -> & H1 & H2).
  apply sim_goal_seals.
  destruct (sim_peel _ _ _ _ Hty) as (T0 & Hty0 & Hex0).
  destruct (typing_inv_record_write _ _ _ _ _ _ Hty0) as (A & Hg1 & Hg2 & _).
  destruct (sim_expr_write _ _ _ Hex0) as [Eg1 Eg2].
  destruct (sim_value_typed _ _ _ _ _ Hv H1 Hg1 Hst) as (w & Hr1 & Hwv & Hsw).
  destruct (IH _ _ _ _ H2 Hs Hg2 Hst) as (f2' & ns1 & Hr & Hsc' & Hs').
  exists (exp_record_write w a f2'), ns1. split; [|split; auto using sealcomp_record_write].
  eapply sim_redm_trans; [apply sim_redm_write_1; eauto |].
  apply sim_redm_write_2; auto.
Qed.

Lemma sim_case_write_ref : forall a l r v1 v2 s1, well_formed_store s1 ->
  value_record_comp r -> record_lookup_ref a r = Some l -> value v1 -> value v2 ->
  LabelMapImpl.MapsTo l v1 s1 ->
  sim_P (exp_record_write (exp_record r) a v2) s1 v1 (LabelMapImpl.add l v2 s1).
Proof.
  intros a l r v1 v2 s1 Hw Hvr Hl Hv1 Hv2 Hm. intros f ns R T Hsc Hs Hty Hst.
  destruct (sim_inv_write _ _ _ _ Hsc) as (n & g1 & g2 & -> & H1 & H2).
  apply sim_goal_seals.
  destruct (sim_peel _ _ _ _ Hty) as (T0 & Hty0 & Hex0).
  destruct (typing_inv_record_write _ _ _ _ _ _ Hty0) as (A & Hg1 & Hg2 & _).
  destruct (sim_inv_record _ _ H1) as (m & r2 & -> & Hr).
  destruct m.
  2: { exfalso. exact (typing_seal_nm _ _ _ _ Hg1). }
  simpl in *.
  pose proof (sealcomp_rec_value_fwd _ _ Hr Hvr) as Hvr2.
  pose proof (sealcomp_rec_lookup a _ _ Hr) as Hlk.
  destruct (sim_value_typed _ _ _ _ _ Hv2 H2 Hg2 Hst) as (w & Hr2 & Hwv & Hsw).
  destruct (sim_store_lookup _ _ _ _ Hs Hm) as (v' & Hm' & Hsc').
  assert (Hwf := sim_wf_store _ _ Hst).
  assert (Hv' := Hwf _ _ Hm').
  exists v', (LabelMapImpl.add l w ns). split; [|split; auto using sealcomp_store_add].
  eapply sim_redm_trans; [apply sim_redm_write_2; [apply value_record; auto | exact Hr2] |].
  eapply redm_step; [eapply red_record_write_ref; eauto; rewrite <- Hlk; eauto | apply redm_eq; auto].
Qed.

(** record components *)
Lemma sim_case_rec_exp_1 : forall a e1 s1 e1' s1' r1, record_comp r1 ->
  sim_P e1 s1 e1' s1' -> sim_Q (rec_exp a e1 r1) s1 (rec_exp a e1' r1) s1'.
Proof.
  intros a e1 s1 e1' s1' r1 Hr IH r2 ns R T Hsc Hs Hty Hst.
  inversion Hsc as [| a0 e0 g1 r0 fr Hrr Hg | ]; subst.
  inversion Hty as [| E0 R0 a0 e0 r0 T0 Tr0 Hn Hrec Hty1 | ]; subst.
  destruct (typing_record_comp_regular _ _ _ _ Hrec) as (_ & _ & Hfr & _).
  destruct (IH _ _ _ _ Hg Hs Hty1 Hst) as (f1' & ns1 & Hr1 & Hsc' & Hs').
  exists (rec_exp a f1' fr), ns1. sim_split; auto using sim_redr_exp_1, sealcomp_rec_exp.
Qed.

Lemma sim_case_rec_exp_2 : forall a v r1 s1 l, well_formed_store s1 -> record_comp r1 ->
  value v -> l = fresh_label_for_store s1 ->
  sim_Q (rec_exp a v r1) s1 (rec_ref a l r1) (LabelMapImpl.add l v s1).
Proof.
  intros a v r1 s1 l Hw Hr Hv El r2 ns R T Hsc Hs Hty Hst. subst l. rewrite (sealcomp_store_fresh _ _ Hs).
  inversion Hsc as [| a0 e0 g1 r0 fr Hrr Hg | ]; subst.
  inversion Hty as [| E0 R0 a0 e0 r0 T0 Tr0 Hn Hrec Hty1 | ]; subst.
  destruct (typing_record_comp_regular _ _ _ _ Hrec) as (_ & _ & Hfr & _).
  destruct (sim_value_typed _ _ _ _ _ Hv Hg Hty1 Hst) as (w & Hr1 & Hwv & Hsw).
  assert (Hwf := sim_wf_store _ _ Hst).
  exists (rec_ref a (fresh_label_for_store ns) fr), (LabelMapImpl.add (fresh_label_for_store ns) w ns).
  split; [|split].
  - eapply sim_redr_trans; [apply sim_redr_exp_1; eauto |].
    eapply sim_redr_step; [apply red_record_exp_2; auto | apply sim_redr_refl].
  - apply sealcomp_rec_ref; auto.
  - apply sealcomp_store_add; auto.
Qed.

Lemma sim_case_rec_ref : forall a l r1 s1 r1' s1',
  sim_Q r1 s1 r1' s1' -> sim_Q (rec_ref a l r1) s1 (rec_ref a l r1') s1'.
Proof.
  intros a l r1 s1 r1' s1' IH r2 ns R T Hsc Hs Hty Hst.
  inversion Hsc as [| | a0 l0 r0 fr Hrr ]; subst.
  inversion Hty as [| | E0 R0 a0 l0 r0 T0 Tr0 Hn Hrec Hb ]; subst.
  destruct (IH _ _ _ _ Hrr Hs Hrec Hst) as (r2' & ns1 & Hr1 & Hsc' & Hs').
  exists (rec_ref a l r2'), ns1. sim_split; auto using sim_redr_ref, sealcomp_rec_ref.
Qed.

Scheme sim_red_ind := Induction for red Sort Prop
with sim_red_record_comp_ind := Induction for red_record_comp Sort Prop.
Combined Scheme sim_red_mutind from sim_red_ind, sim_red_record_comp_ind.

Lemma sim_main :
  (forall e s e1 s1, red e s e1 s1 -> sim_P e s e1 s1) /\
  (forall r s r1 s1, red_record_comp r s r1 s1 -> sim_Q r s r1 s1).
Proof.
  apply (sim_red_mutind (fun e s e1 s1 _ => sim_P e s e1 s1)
                        (fun r s r1 s1 _ => sim_Q r s r1 s1)).
  - intros; apply sim_case_app_1; auto.
  - intros; apply sim_case_app_2; auto.
  - intros; apply sim_case_tapp; auto.
  - intros; apply sim_case_abs; auto.
  - intros; apply sim_case_tabs; auto.
  - intros; apply sim_case_let_1; auto.
  - intros; apply sim_case_let; auto.
  - intros; apply sim_case_box_1; auto.
  - intros; apply sim_case_box_ref; auto.
  - intros; apply sim_case_unbox_1; auto.
  - intros; apply sim_case_unbox_ref; auto.
  - intros; apply sim_case_unbox_sealed_ref; auto.
  - intros; apply sim_case_set_box_1; auto.
  - intros; apply sim_case_set_box_2; auto.
  - intros; apply sim_case_set_box_ref; auto.
  - intros; apply sim_case_seal_1; auto.
  - intros; apply sim_case_seal_rem; auto using value_abs, value_tabs.
  - intros; apply sim_case_seal_rem; auto using value_abs, value_tabs, value_tabs.
  - intros; apply sim_case_seal_rem; auto using value_sealed_ref.
  - intros; apply sim_case_seal_rem; auto using value_sealed_record.
  - intros; apply sim_case_record; auto.
  - intros; apply sim_case_read_1; auto.
  - intros; eapply sim_case_read_ref; eauto.
  - intros; eapply sim_case_sealed_read_ref; eauto.
  - intros; apply sim_case_write_1; auto.
  - intros; apply sim_case_write_2; auto.
  - intros; eapply sim_case_write_ref; eauto.
  - intros; apply sim_case_rec_exp_1; auto.
  - intros; apply sim_case_rec_exp_2; auto.
  - intros; apply sim_case_rec_ref; auto.
Qed.

Lemma sim_step : forall e s e1 s1, red e s e1 s1 -> sim_P e s e1 s1.
Proof. exact (proj1 sim_main). Qed.

(** ---- (e) Theorem 1 ---- *)

Theorem safety_value_multistep : forall e s e' s' f ns R T,
  sealcomp_store s ns ->
  sealcomp e f ->
  redm e s e' s' ->
  value e' ->
  typing_store empty R ns ->
  typing empty R f T ->
  exists f' ns', sealcomp e' f' /\ sealcomp_store s' ns' /\ value f' /\ redm f ns f' ns'.
Proof.
  intros e s e' s' f ns R T Hs Hsc Hm. revert f ns R T Hs Hsc.
  induction Hm; intros f ns R T Hs Hsc Hv Hst Hty.
  - subst. destruct (sim_value_typed _ _ _ _ _ Hv Hsc Hty Hst) as (w & Hr & Hw & Hsw).
    exists w, ns. auto.
  - destruct (sim_step _ _ _ _ H f ns R T Hsc Hs Hty Hst) as (f1 & ns1 & Hr & Hsc1 & Hs1).
    destruct (sim_preservation_multi _ _ _ _ Hr _ _ Hty Hst) as (R1 & Hty1 & Hst1).
    destruct (IHHm f1 ns1 R1 T Hs1 Hsc1 Hv Hst1 Hty1) as (f' & ns' & H1 & H2 & H3 & H4).
    exists f', ns'. refine (conj H1 (conj H2 (conj H3 _))); auto.
    eapply sim_redm_trans; eauto.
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
  intros e s f ns f' ns' Hf He Hw Hst Hsc Hr.
  revert e s Hf He Hw Hst Hsc.
  induction Hr; intros e0 s0 Hf He Hw Hst Hsc Hv.
  - subst. exists e0, s0. split; [apply redm_eq; reflexivity|].
    split; [auto|]. split; [auto|]. eapply sealcomp_value_back; eauto.
  - destruct (sc_sim _ _ _ _ e0 s0 H He Hw Hst Hsc) as (e1 & s1 & Hm & Hc & Hs1).
    destruct (IHHr e1 s1) as (e2 & s2 & Hm' & Hs' & Hc' & Hv').
    + eapply red_expr; eauto.
    + eapply redm_expr; eauto.
    + eapply redm_wf_store; eauto.
    + auto.
    + auto.
    + auto.
    + exists e2, s2. split; [|auto]. eapply sc_redm_trans; eauto.
Qed.

