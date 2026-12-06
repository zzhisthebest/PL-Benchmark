Require Import Rules.

Set Implicit Arguments.

Require Import Metalib.Metatheory.

Require Import Program.Equality.

(* ================================================================== *)
(* Helper development                                                  *)
(* ================================================================== *)

Unset Implicit Arguments.

(* ------------------------------------------------------------------ *)
(* Part A *)

(* ------------------------------------------------------------------ *)
(* Infrastructure *)

Fixpoint fv_tt (T : typ) {struct T} : atoms :=
  match T with
  | typ_nat => {}
  | typ_top => {}
  | typ_bvar J => {}
  | typ_fvar X => {{ X }}
  | typ_arrow T1 T2 => (fv_tt T1) `union` (fv_tt T2)
  | typ_all T1 T2 => (fv_tt T1) `union` (fv_tt T2)
  | typ_mu T => fv_tt T
  | typ_label l T => fv_tt T
  | typ_rcd_nil => {}
  | typ_rcd_cons i T1 T2 => (fv_tt T1) `union` (fv_tt T2)
  end.

Fixpoint fl_tt (T : typ) {struct T} : atoms :=
  match T with
  | typ_arrow T1 T2 => (fl_tt T1) `union` (fl_tt T2)
  | typ_all T1 T2 => (fl_tt T1) `union` (fl_tt T2)
  | typ_mu T => fl_tt T
  | typ_label l T => {{ l }} `union` fl_tt T
  | typ_rcd_cons i T1 T2 => (fl_tt T1) `union` (fl_tt T2)
  | _ => {}
  end.

Fixpoint fv_te (e : exp) {struct e} : atoms :=
  match e with
  | exp_bvar i => {}
  | exp_fvar x => {}
  | exp_abs V e1  => (fv_tt V) `union` (fv_te e1)
  | exp_app e1 e2 => (fv_te e1) `union` (fv_te e2)
  | exp_tabs V e1 => (fv_tt V) `union` (fv_te e1)
  | exp_tapp e1 V => (fv_tt V) `union` (fv_te e1)
  | exp_nat => {}
  | exp_unfold T e => (fv_tt T) `union` (fv_te e)
  | exp_fold T e => (fv_tt T) `union` (fv_te e)
  | exp_rcd_nil => {}
  | exp_rcd_cons i e1 e2 => (fv_te e1) `union` (fv_te e2)
  | exp_rcd_proj e i => fv_te e
  end.

Fixpoint fv_ee (e : exp) {struct e} : atoms :=
  match e with
  | exp_bvar i => {}
  | exp_fvar x => {{ x }}
  | exp_abs V e1 => (fv_ee e1)
  | exp_app e1 e2 => (fv_ee e1) `union` (fv_ee e2)
  | exp_tabs V e1 => (fv_ee e1)
  | exp_tapp e1 V => (fv_ee e1)
  | exp_nat => {}
  | exp_unfold T e => fv_ee e
  | exp_fold T e => fv_ee e
  | exp_rcd_nil => {}
  | exp_rcd_cons i e1 e2 => (fv_ee e1) `union` (fv_ee e2)
  | exp_rcd_proj e i => fv_ee e
  end.

Definition fv_tb (b : binding) : atoms :=
  match b with bind_sub T => fv_tt T | bind_typ T => fv_tt T end.
Definition fl_tb (b : binding) : atoms :=
  match b with bind_sub T => fl_tt T | bind_typ T => fl_tt T end.

Fixpoint fv_env (E : env) : atoms :=
  match E with
  | nil => {}
  | (x, b) :: E' => fv_tb b `union` fv_env E'
  end.
Fixpoint fl_env (E : env) : atoms :=
  match E with
  | nil => {}
  | (x, b) :: E' => fl_tb b `union` fl_env E'
  end.

Fixpoint subst_tt (Z : atom) (U : typ) (T : typ) {struct T} : typ :=
  match T with
  | typ_nat => typ_nat
  | typ_top => typ_top
  | typ_bvar J => typ_bvar J
  | typ_fvar X => if X == Z then U else T
  | typ_arrow T1 T2 => typ_arrow (subst_tt Z U T1) (subst_tt Z U T2)
  | typ_all T1 T2 => typ_all (subst_tt Z U T1) (subst_tt Z U T2)
  | typ_mu T => typ_mu (subst_tt Z U T)
  | typ_label l T => typ_label l (subst_tt Z U T)
  | typ_rcd_nil => typ_rcd_nil
  | typ_rcd_cons i T1 T2 => typ_rcd_cons i (subst_tt Z U T1) (subst_tt Z U T2)
  end.

Fixpoint subst_te (Z : atom) (U : typ) (e : exp) {struct e} : exp :=
  match e with
  | exp_bvar i => e
  | exp_fvar x => e
  | exp_abs V e1 => exp_abs  (subst_tt Z U V)  (subst_te Z U e1)
  | exp_app e1 e2 => exp_app  (subst_te Z U e1) (subst_te Z U e2)
  | exp_tabs V e1 => exp_tabs (subst_tt Z U V)  (subst_te Z U e1)
  | exp_tapp e1 V => exp_tapp (subst_te Z U e1) (subst_tt Z U V)
  | exp_nat => exp_nat
  | exp_unfold T e => exp_unfold (subst_tt Z U T) (subst_te Z U e)
  | exp_fold T e => exp_fold (subst_tt Z U T) (subst_te Z U e)
  | exp_rcd_nil => exp_rcd_nil
  | exp_rcd_cons i e1 e2 => exp_rcd_cons i (subst_te Z U e1) (subst_te Z U e2)
  | exp_rcd_proj e i => exp_rcd_proj (subst_te Z U e) i
  end.

Fixpoint subst_ee (z : atom) (u : exp) (e : exp) {struct e} : exp :=
  match e with
  | exp_bvar i => e
  | exp_fvar x => if x == z then u else e
  | exp_abs V e1 => exp_abs V (subst_ee z u e1)
  | exp_app e1 e2 => exp_app (subst_ee z u e1) (subst_ee z u e2)
  | exp_tabs V e1 => exp_tabs V (subst_ee z u e1)
  | exp_tapp e1 V => exp_tapp (subst_ee z u e1) V
  | exp_nat => exp_nat
  | exp_unfold T e => exp_unfold T (subst_ee z u e)
  | exp_fold T e => exp_fold T (subst_ee z u e)
  | exp_rcd_nil => exp_rcd_nil
  | exp_rcd_cons i e1 e2 => exp_rcd_cons i (subst_ee z u e1) (subst_ee z u e2)
  | exp_rcd_proj e i => exp_rcd_proj (subst_ee z u e) i
  end.

Definition subst_tb (Z : atom) (P : typ) (b : binding) : binding :=
  match b with
  | bind_sub T => bind_sub (subst_tt Z P T)
  | bind_typ T => bind_typ (subst_tt Z P T)
  end.

#[export] Hint Constructors type rt_type rt_expr expr wf_env : core.

Ltac gather_atoms ::=
  let A := gather_atoms_with (fun x : atoms => x) in
  let B := gather_atoms_with (fun x : atom => singleton x) in
  let C := gather_atoms_with (fun x : exp => fv_te x) in
  let D := gather_atoms_with (fun x : exp => fv_ee x) in
  let E := gather_atoms_with (fun x : typ => fv_tt x) in
  let F := gather_atoms_with (fun x : typ => fl_tt x) in
  let G := gather_atoms_with (fun x : env => dom x) in
  let H := gather_atoms_with (fun x : env => fv_env x) in
  let I := gather_atoms_with (fun x : env => fl_env x) in
  constr:(A `union` B `union` C `union` D `union` E `union` F `union` G `union` H `union` I).

Definition typ_eq_dec : forall (A B : typ), {A = B} + {A <> B}.
Proof. decide equality; try apply eq_dec; apply Nat.eq_dec. Defined.

(* opening lc things *)

Lemma open_tt_rec_type_aux : forall T j V i U,
  i <> j ->
  open_tt_rec j V T = open_tt_rec i U (open_tt_rec j V T) ->
  T = open_tt_rec i U T.
Proof with congruence || eauto.
  induction T; intros j V i U Neq H; simpl in *; inversion H; f_equal...
  destruct (j === n)... destruct (i === n)...
Qed.

Lemma open_tt_rec_type : forall T U k,
  type T ->
  T = open_tt_rec k U T.
Proof with auto.
  intros T U k Htyp. revert k.
  induction Htyp; intros k; simpl; f_equal; auto;
  try solve [
    unfold open_tt in *;
    pick fresh X;
    eapply open_tt_rec_type_aux with (j := 0) (V := X);
    auto
  ];
  try solve [
    unfold open_tt in *;
    pick fresh X;
    eapply open_tt_rec_type_aux with (j := 0) (V := X); auto with arith
  ].
Qed.

Lemma subst_tt_fresh : forall Z U T,
   Z `notin` fv_tt T ->
   T = subst_tt Z U T.
Proof with auto.
  induction T; simpl; intro H; f_equal...
  destruct (a == Z)... contradict H; fsetdec.
Qed.

Lemma subst_tt_open_tt_rec : forall T1 T2 X P k,
  type P ->
  subst_tt X P (open_tt_rec k T2 T1) =
    open_tt_rec k (subst_tt X P T2) (subst_tt X P T1).
Proof with auto.
  intros T1 T2 X P k WP. revert k.
  induction T1; intros k; simpl; f_equal...
  destruct (k === n); subst...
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
  destruct (k === n)... simpl. destruct (X == X)...
  destruct (a == X)... contradict Fr; fsetdec.
Qed.

Lemma subst_tt_intro : forall X T2 U,
  X `notin` fv_tt T2 ->
  open_tt T2 U = subst_tt X U (open_tt T2 X).
Proof with auto.
  intros.
  unfold open_tt.
  apply subst_tt_intro_rec...
Qed.

Lemma rt_type_subst : forall Z P T, rt_type T -> rt_type (subst_tt Z P T).
Proof. intros; destruct H; simpl; constructor. Qed.

Lemma rt_type_type : forall T, rt_type T -> type T -> True. Proof. auto. Qed.

Lemma subst_tt_type : forall Z P T,
  type T ->
  type P ->
  type (subst_tt Z P T).
Proof with auto.
  intros Z P T HT HP.
  induction HT; simpl; auto.
  - match goal with |- context [?a == Z] => destruct (a == Z) end; auto.
  - pick fresh Y and apply type_mu...
    rewrite subst_tt_open_tt_var...
  - pick fresh Y and apply type_all...
    rewrite subst_tt_open_tt_var...
  - constructor; auto using rt_type_subst.
Qed.

Definition notvar T := forall X, T <> typ_fvar X.

Lemma rt_type_notvar : forall T, rt_type T -> notvar T.
Proof. intros T H X; destruct H; discriminate. Qed.

Lemma collectLabel_subst : forall Z P T, type T -> notvar T ->
  collectLabel (subst_tt Z P T) = collectLabel T.
Proof.
  intros Z P T H. induction H; simpl; intros; auto.
  - edestruct H; eauto.
  - rewrite IHtype2; auto using rt_type_notvar.
Qed.

Lemma Tlookup_subst : forall Z P i T t, Tlookup i T = Some t ->
  Tlookup i (subst_tt Z P T) = Some (subst_tt Z P t).
Proof.
  induction T; simpl; intros; try discriminate.
  destruct (a == i); subst; auto. inversion H; auto.
Qed.

Lemma Tlookup_subst_inv : forall Z P i T t, type T -> notvar T ->
  Tlookup i (subst_tt Z P T) = Some t ->
  exists t', Tlookup i T = Some t' /\ t = subst_tt Z P t'.
Proof.
  intros Z P i T t H. revert t. induction H; simpl; intros; try discriminate.
  - edestruct H; eauto.
  - destruct (i0 == i); subst; eauto. inversion H3; eauto.
    apply IHtype2; auto using rt_type_notvar.
Qed.

(* expressions *)

Lemma open_te_rec_expr_aux : forall e j u i P ,
  open_ee_rec j u e = open_te_rec i P (open_ee_rec j u e) ->
  e = open_te_rec i P e.
Proof with congruence || eauto.
  induction e; intros j u i P H; simpl in *; inversion H; f_equal...
Qed.

Lemma open_te_rec_type_aux : forall e j Q i P,
  i <> j ->
  open_te_rec j Q e = open_te_rec i P (open_te_rec j Q e) ->
  e = open_te_rec i P e.
Proof.
  induction e; intros j Q i P Neq Heq; simpl in *; inversion Heq;
    f_equal; eauto using open_tt_rec_type_aux.
Qed.

Lemma rt_expr_open_te : forall e k U, rt_expr e -> rt_expr (open_te_rec k U e).
Proof. intros; destruct H; simpl; constructor. Qed.
Lemma rt_expr_open_ee : forall e k U, rt_expr e -> rt_expr (open_ee_rec k U e).
Proof. intros; destruct H; simpl; constructor. Qed.

Lemma open_te_rec_expr : forall e U k,
  expr e ->
  e = open_te_rec k U e.
Proof.
  intros e U k WF. revert k.
  induction WF; intros k; simpl; f_equal; auto using open_tt_rec_type;
  try solve [
    unfold open_ee in *;
    pick fresh x;
    eapply open_te_rec_expr_aux with (j := 0) (u := exp_fvar x);
    auto
  | unfold open_te in *;
    pick fresh X;
    eapply open_te_rec_type_aux with (j := 0) (Q := typ_fvar X);
    auto
  ].
Qed.

Lemma subst_te_fresh : forall X U e,
  X `notin` fv_te e ->
  e = subst_te X U e.
Proof.
  induction e; simpl; intros; f_equal; auto using subst_tt_fresh.
Qed.

Lemma subst_te_open_te_rec : forall e T X U k,
  type U ->
  subst_te X U (open_te_rec k T e) =
    open_te_rec k (subst_tt X U T) (subst_te X U e).
Proof.
  intros e T X U k WU. revert k.
  induction e; intros k; simpl; f_equal; auto using subst_tt_open_tt_rec.
Qed.

Lemma subst_te_open_te : forall e T X U,
  type U ->
  subst_te X U (open_te e T) = open_te (subst_te X U e) (subst_tt X U T).
Proof with auto.
  intros. unfold open_te. apply subst_te_open_te_rec...
Qed.

Lemma subst_te_open_te_var : forall (X Y:atom) U e,
  Y <> X ->
  type U ->
  open_te (subst_te X U e) Y = subst_te X U (open_te e Y).
Proof with congruence || auto.
  intros X Y U e Neq WU.
  unfold open_te.
  rewrite subst_te_open_te_rec...
  simpl.
  destruct (Y == X)...
Qed.

Lemma subst_te_intro_rec : forall X e U k,
  X `notin` fv_te e ->
  open_te_rec k U e = subst_te X U (open_te_rec k (typ_fvar X) e).
Proof.
  induction e; intros U k Fr; simpl in *; f_equal;
    auto using subst_tt_intro_rec.
Qed.

Lemma subst_te_intro : forall X e U,
  X `notin` fv_te e ->
  open_te e U = subst_te X U (open_te e X).
Proof with auto.
  intros.
  unfold open_te.
  apply subst_te_intro_rec...
Qed.

Lemma open_ee_rec_expr_aux : forall e j v u i,
  i <> j ->
  open_ee_rec j v e = open_ee_rec i u (open_ee_rec j v e) ->
  e = open_ee_rec i u e.
Proof with congruence || eauto.
  induction e; intros j v u i Neq H; simpl in *; inversion H; f_equal...
  destruct (j===n)... destruct (i===n)...
Qed.

Lemma open_ee_rec_type_aux : forall e j V u i,
  open_te_rec j V e = open_ee_rec i u (open_te_rec j V e) ->
  e = open_ee_rec i u e.
Proof.
  induction e; intros j V u i H; simpl; inversion H; f_equal; eauto.
Qed.

Lemma open_ee_rec_expr : forall u e k,
  expr e ->
  e = open_ee_rec k u e.
Proof with auto.
  intros u e k Hexpr. revert k.
  induction Hexpr; intro k; simpl; f_equal; auto;
  try solve [
    unfold open_ee in *;
    pick fresh x;
    eapply open_ee_rec_expr_aux with (j := 0) (v := exp_fvar x);
    auto
  | unfold open_te in *;
    pick fresh X;
    eapply open_ee_rec_type_aux with (j := 0) (V := typ_fvar X);
    auto
  ].
Qed.

Lemma subst_ee_fresh : forall (x: atom) u e,
  x `notin` fv_ee e ->
  e = subst_ee x u e.
Proof with auto.
  intros x u e; induction e; simpl; intro H; f_equal...
  destruct (a==x)...
  contradict H; fsetdec.
Qed.

Lemma subst_ee_open_ee_rec : forall e1 e2 x u k,
  expr u ->
  subst_ee x u (open_ee_rec k e2 e1) =
    open_ee_rec k (subst_ee x u e2) (subst_ee x u e1).
Proof with auto.
  intros e1 e2 x u k H. revert k.
  induction e1; intros k; simpl; f_equal...
  destruct (k === n); subst...
  destruct (a == x); subst... apply open_ee_rec_expr...
Qed.

Lemma subst_ee_open_ee : forall e1 e2 x u,
  expr u ->
  subst_ee x u (open_ee e1 e2) =
    open_ee (subst_ee x u e1) (subst_ee x u e2).
Proof with auto.
  intros.
  unfold open_ee.
  apply subst_ee_open_ee_rec...
Qed.

Lemma subst_ee_open_ee_var : forall (x y:atom) u e,
  y <> x ->
  expr u ->
  open_ee (subst_ee x u e) y = subst_ee x u (open_ee e y).
Proof with congruence || auto.
  intros x y u e Neq H.
  unfold open_ee.
  rewrite subst_ee_open_ee_rec...
  simpl.
  destruct (y == x)...
Qed.

Lemma subst_te_open_ee_rec : forall e1 e2 Z P k,
  subst_te Z P (open_ee_rec k e2 e1) =
    open_ee_rec k (subst_te Z P e2) (subst_te Z P e1).
Proof with auto.
  induction e1; intros e2 Z P k; simpl; f_equal...
  destruct (k === n)...
Qed.

Lemma subst_te_open_ee : forall e1 e2 Z P,
  subst_te Z P (open_ee e1 e2) = open_ee (subst_te Z P e1) (subst_te Z P e2).
Proof with auto.
  intros.
  unfold open_ee.
  apply subst_te_open_ee_rec...
Qed.

Lemma subst_te_open_ee_var : forall Z (x:atom) P e,
  open_ee (subst_te Z P e) x = subst_te Z P (open_ee e x).
Proof with auto.
  intros.
  rewrite subst_te_open_ee...
Qed.

Lemma subst_ee_open_te_rec : forall e P z u k,
  expr u ->
  subst_ee z u (open_te_rec k P e) = open_te_rec k P (subst_ee z u e).
Proof with auto.
  induction e; intros P z u k H; simpl; f_equal...
  destruct (a == z)... apply open_te_rec_expr...
Qed.

Lemma subst_ee_open_te : forall e P z u,
  expr u ->
  subst_ee z u (open_te e P) = open_te (subst_ee z u e) P.
Proof with auto.
  intros.
  unfold open_te.
  apply subst_ee_open_te_rec...
Qed.

Lemma subst_ee_open_te_var : forall z (X:atom) u e,
  expr u ->
  open_te (subst_ee z u e) X = subst_ee z u (open_te e X).
Proof with auto.
  intros z X u e H.
  rewrite subst_ee_open_te...
Qed.

Lemma subst_ee_intro_rec : forall x e u k,
  x `notin` fv_ee e ->
  open_ee_rec k u e = subst_ee x u (open_ee_rec k (exp_fvar x) e).
Proof with congruence || auto.
  induction e; intros u k Fr; simpl in *; f_equal...
  destruct (k === n)... simpl. destruct (x == x)...
  destruct (a == x)... contradict Fr; fsetdec.
Qed.

Lemma subst_ee_intro : forall x e u,
  x `notin` fv_ee e ->
  open_ee e u = subst_ee x u (open_ee e x).
Proof with auto.
  intros.
  unfold open_ee.
  apply subst_ee_intro_rec...
Qed.

Lemma rt_expr_subst_te : forall Z P e, rt_expr e -> rt_expr (subst_te Z P e).
Proof. intros; destruct H; simpl; constructor. Qed.
Lemma rt_expr_subst_ee : forall z u e, rt_expr e -> rt_expr (subst_ee z u e).
Proof. intros; destruct H; simpl; constructor. Qed.
Lemma collectLabele_subst_te : forall Z P e, collectLabele (subst_te Z P e) = collectLabele e.
Proof. induction e; simpl; auto. rewrite IHe2; auto. Qed.

(* ------------------------------------------------------------------ *)
(* Part B *)

#[export] Hint Constructors WF : core.

Lemma WF_type : forall E T, WF E T -> type T.
Proof.
  intros E T H; induction H; eauto.
Qed.
#[export] Hint Resolve WF_type : core.

Lemma WF_weakening : forall E F G T, WF (G ++ E) T -> WF (G ++ F ++ E) T.
Proof.
  intros E F G T H. remember (G ++ E) as E'. generalize dependent G.
  induction H; intros G Eq; subst; eauto.
  - pick fresh Y and apply WF_all; auto.
    rewrite_env ((Y ~ bind_sub T1 ++ G) ++ F ++ E). apply H1; auto.
  - pick fresh Y and apply WF_rec; auto.
    rewrite_env ((Y ~ bind_sub typ_top ++ G) ++ F ++ E). apply H0; auto.
    rewrite_env ((Y ~ bind_sub typ_top ++ G) ++ F ++ E). apply H2; auto.
Qed.

Lemma WF_weaken_head : forall E F T, WF E T -> WF (F ++ E) T.
Proof. intros. rewrite_env (nil ++ F ++ E). apply WF_weakening; auto. Qed.

Lemma WF_narrowing : forall E G X P Q T,
  WF (G ++ X ~ bind_sub Q ++ E) T -> WF (G ++ X ~ bind_sub P ++ E) T.
Proof.
  intros E G X P Q T H. remember (G ++ X ~ bind_sub Q ++ E) as E'. generalize dependent G.
  induction H; intros G Eq; subst; eauto.
  - analyze_binds H; eauto.
  - pick fresh Y and apply WF_all; auto.
    rewrite_env ((Y ~ bind_sub T1 ++ G) ++ X ~ bind_sub P ++ E). apply H1; auto.
  - pick fresh Y and apply WF_rec; auto.
    rewrite_env ((Y ~ bind_sub typ_top ++ G) ++ X ~ bind_sub P ++ E). apply H0; auto.
    rewrite_env ((Y ~ bind_sub typ_top ++ G) ++ X ~ bind_sub P ++ E). apply H2; auto.
Qed.

Lemma WF_strengthen_typ : forall E G x U T,
  WF (G ++ x ~ bind_typ U ++ E) T -> WF (G ++ E) T.
Proof.
  intros E G x U T H. remember (G ++ x ~ bind_typ U ++ E) as E'. generalize dependent G.
  induction H; intros G Eq; subst; eauto.
  - analyze_binds H; eauto.
  - pick fresh Y and apply WF_all; auto.
    rewrite_env ((Y ~ bind_sub T1 ++ G) ++ E). apply H1; auto.
  - pick fresh Y and apply WF_rec; auto.
    rewrite_env ((Y ~ bind_sub typ_top ++ G) ++ E). apply H0; auto.
    rewrite_env ((Y ~ bind_sub typ_top ++ G) ++ E). apply H2; auto.
Qed.

Lemma WF_fv : forall E T, WF E T -> fv_tt T [<=] dom E.
Proof.
  intros E T H; induction H; simpl; try fsetdec.
  - apply binds_In in H. fsetdec.
  - pick fresh X. specialize (H1 X ltac:(auto)).
    simpl in H1. 
    assert (fv_tt T2 [<=] fv_tt (open_tt T2 X)).
    { unfold open_tt. generalize 0. clear. induction T2; simpl; intros; try fsetdec;
      try (specialize (IHT2_1 n); specialize (IHT2_2 n); fsetdec);
      try (specialize (IHT2_1 n); specialize (IHT2_2 (S n)); fsetdec); eauto. }
    fsetdec.
  - pick fresh X. specialize (H0 X ltac:(auto)).
    simpl in H0. 
    assert (fv_tt A [<=] fv_tt (open_tt A X)).
    { unfold open_tt. generalize 0. clear. induction A; simpl; intros; try fsetdec;
      try (specialize (IHA1 n); specialize (IHA2 n); fsetdec);
      try (specialize (IHA1 n); specialize (IHA2 (S n)); fsetdec); eauto. }
    fsetdec.
Qed.

Lemma WF_subst : forall E G Z Q P T,
  WF (G ++ Z ~ bind_sub Q ++ E) T -> WF E P ->
  WF (map (subst_tb Z P) G ++ E) (subst_tt Z P T).
Proof.
  intros E G Z Q P T H. remember (G ++ Z ~ bind_sub Q ++ E) as E'. generalize dependent G.
  induction H; intros G Eq HP; subst; simpl; eauto.
  - destruct (X == Z); subst.
    + apply WF_weaken_head; auto.
    + analyze_binds H; eauto.
      apply WF_var with (U := subst_tt Z P U).
      apply binds_app_2. unfold binds in *. 
      replace (X, bind_sub (subst_tt Z P U)) with (X, subst_tb Z P (bind_sub U)) by auto.
      apply binds_map; auto.
  - pick fresh Y and apply WF_all; auto.
    rewrite subst_tt_open_tt_var; eauto.
    rewrite_env (map (subst_tb Z P) (Y ~ bind_sub T1 ++ G) ++ E). apply H1; auto.
  - pick fresh Y and apply WF_rec; auto.
    rewrite subst_tt_open_tt_var; eauto.
    rewrite_env (map (subst_tb Z P) (Y ~ bind_sub typ_top ++ G) ++ E). apply H0; auto.
    rewrite_env (map (subst_tb Z P) (Y ~ bind_sub typ_top ++ G) ++ E).
    specialize (H2 Y ltac:(auto) (Y ~ bind_sub typ_top ++ G) eq_refl HP).
    rewrite subst_tt_open_tt in H2; eauto. simpl in H2.
    rewrite <- subst_tt_open_tt_var in H2; eauto.
  - apply WF_rcd_cons; auto using rt_type_subst.
    rewrite collectLabel_subst; eauto using rt_type_notvar.
Qed.

Lemma WF_open_mu : forall E A C, WF E (typ_mu A) -> WF E C -> WF E (open_tt A C).
Proof.
  intros. inversion H; subst.
  pick fresh X. rewrite (subst_tt_intro X); auto.
  rewrite_env (map (subst_tb X C) nil ++ E). eapply WF_subst; simpl; eauto. simpl_env. eauto.
Qed.

Lemma WF_open_all : forall E T1 T2 C, WF E (typ_all T1 T2) -> WF E C -> WF E (open_tt T2 C).
Proof.
  intros. inversion H; subst.
  pick fresh X. rewrite (subst_tt_intro X); auto.
  rewrite_env (map (subst_tb X C) nil ++ E). eapply WF_subst; simpl; eauto. simpl_env. eauto.
Qed.

Lemma WF_Tlookup : forall E T i t, WF E T -> Tlookup i T = Some t -> WF E t.
Proof.
  intros E T i t H. induction H; simpl; intros; try discriminate.
  destruct (i0 == i); subst; auto. inversion H3; subst; auto.
Qed.

Lemma Tlookup_In : forall i T, i `in` collectLabel T -> exists t, Tlookup i T = Some t.
Proof.
  induction T; simpl; intros; try fsetdec.
  destruct (a == i); eauto.
  apply IHT2. fsetdec.
Qed.

Lemma Tlookup_In_rev : forall i T t, Tlookup i T = Some t -> i `in` collectLabel T.
Proof.
  intros i T; induction T; simpl; intros; try discriminate.
  destruct (a == i); subst. fsetdec.
  apply IHT2 in H. fsetdec.
Qed.

(* wf_env *)

Lemma wf_env_uniq : forall E, wf_env E -> uniq E.
Proof. intros E H; induction H; auto. Qed.
#[export] Hint Resolve wf_env_uniq : core.

Lemma wf_env_tail : forall F E, wf_env (F ++ E) -> wf_env E.
Proof.
  induction F; simpl; intros; auto. inversion H; subst; eauto.
Qed.

Lemma wf_env_binds_sub : forall E X U, wf_env E -> binds X (bind_sub U) E -> WF E U.
Proof.
  intros E X U H. induction H; intros B; [inversion B|..];
  analyze_binds B; try (inversion BindsTacVal; subst);
  apply WF_weaken_head; eauto.
Qed.

Lemma wf_env_binds_typ : forall E X U, wf_env E -> binds X (bind_typ U) E -> WF E U.
Proof.
  intros E X U H. induction H; intros B; [inversion B|..];
  analyze_binds B; try (inversion BindsTacVal; subst);
  apply WF_weaken_head; eauto.
Qed.

Lemma wf_env_strengthen_typ : forall E G x U,
  wf_env (G ++ x ~ bind_typ U ++ E) -> wf_env (G ++ E).
Proof.
  induction G; simpl; intros.
  - inversion H; auto.
  - destruct a as [y b]. inversion H; subst; simpl_env in *; constructor; eauto using WF_strengthen_typ.
Qed.

Lemma wf_env_narrowing : forall E G X P Q,
  wf_env (G ++ X ~ bind_sub Q ++ E) -> WF E P -> wf_env (G ++ X ~ bind_sub P ++ E).
Proof.
  induction G; simpl; intros.
  - inversion H; subst; constructor; auto.
  - destruct a as [y b]. inversion H; subst; simpl_env in *; constructor;
    eauto using WF_narrowing.
Qed.

Lemma wf_env_subst : forall E G Z Q P,
  wf_env (G ++ Z ~ bind_sub Q ++ E) -> WF E P ->
  wf_env (map (subst_tb Z P) G ++ E).
Proof.
  induction G; simpl; intros.
  - inversion H; subst; auto.
  - destruct a as [y b]. inversion H; subst; simpl_env in *; simpl; constructor;
    eauto using WF_subst.
Qed.

Lemma wf_env_fv : forall E, wf_env E -> fv_env E [<=] dom E.
Proof.
  intros E H; induction H; simpl; try fsetdec.
  - apply WF_fv in H0. fsetdec.
  - apply WF_fv in H0. fsetdec.
Qed.

Lemma fv_env_app : forall F E, fv_env (F ++ E) [=] fv_env F `union` fv_env E.
Proof. induction F; simpl; intros; try fsetdec. destruct a. rewrite IHF. fsetdec. Qed.

Lemma binds_fv_env_sub : forall X U E, binds X (bind_sub U) E -> fv_tt U [<=] fv_env E.
Proof. induction E; simpl; intros. inversion H. destruct a. destruct H. inversion H; subst; simpl. fsetdec.
  specialize (IHE H). fsetdec. Qed.

Lemma binds_fv_env_typ : forall X U E, binds X (bind_typ U) E -> fv_tt U [<=] fv_env E.
Proof. induction E; simpl; intros. inversion H. destruct a. destruct H. inversion H; subst; simpl. fsetdec.
  specialize (IHE H). fsetdec. Qed.

Lemma binds_fl_env_sub : forall X U E, binds X (bind_sub U) E -> fl_tt U [<=] fl_env E.
Proof. induction E; simpl; intros. inversion H. destruct a. destruct H. inversion H; subst; simpl. fsetdec.
  specialize (IHE H). fsetdec. Qed.

Lemma fl_env_app : forall F E, fl_env (F ++ E) [=] fl_env F `union` fl_env E.
Proof. induction F; simpl; intros; try fsetdec. destruct a. rewrite IHF. fsetdec. Qed.

Lemma notin_fv_wf : forall E X T, WF E T -> X `notin` dom E -> X `notin` fv_tt T.
Proof. intros. apply WF_fv in H. fsetdec. Qed.

Lemma map_subst_tb_id : forall G Z P,
  wf_env G -> Z `notin` dom G -> G = map (subst_tb Z P) G.
Proof.
  intros G Z P H. induction H; simpl; intros; auto.
  - rewrite <- IHwf_env; auto. f_equal. simpl. f_equal. f_equal. apply subst_tt_fresh.
    eapply notin_fv_wf; eauto.
  - rewrite <- IHwf_env; auto. f_equal. simpl. f_equal. f_equal. apply subst_tt_fresh.
    eapply notin_fv_wf; eauto.
Qed.

(* ------------------------------------------------------------------ *)
(* Part C *)

Lemma sub_regular : forall E S T, sub E S T -> wf_env E /\ WF E S /\ WF E T.
Proof.
  intros E S T H; induction H.
  - repeat split; auto.
  - repeat split; auto.
  - repeat split; auto.
  - destruct IHsub as [? [? ?]]. repeat split; eauto.
  - destruct IHsub1 as [? [? ?]]. destruct IHsub2 as [? [? ?]]. repeat split; auto.
  - destruct IHsub1 as [? [? ?]]. split; auto. split.
    + pick fresh Y and apply WF_all; auto.
      destruct (H2 Y ltac:(auto)) as [? [? ?]].
      rewrite_env (nil ++ Y ~ bind_sub S1 ++ E). eapply WF_narrowing; simpl_env; eauto.
    + pick fresh Y and apply WF_all; auto.
      destruct (H2 Y ltac:(auto)) as [? [? ?]]. auto.
  - pick fresh Y. destruct (H2 Y ltac:(auto)) as [He [? ?]].
    inversion He; subst. split; auto. split.
    + apply WF_rec with (L := L `union` dom E); intros; auto.
      apply H2; auto.
    + apply WF_rec with (L := L `union` dom E); intros; auto.
      apply H2; auto.
  - destruct IHsub as [? [? ?]]. repeat split; auto.
  - repeat split; auto.
Qed.

Lemma sub_wf_env : forall E S T, sub E S T -> wf_env E.
Proof. intros. apply sub_regular in H. intuition. Qed.
Lemma sub_WF_l : forall E S T, sub E S T -> WF E S.
Proof. intros. apply sub_regular in H. intuition. Qed.
Lemma sub_WF_r : forall E S T, sub E S T -> WF E T.
Proof. intros. apply sub_regular in H. intuition. Qed.
#[export] Hint Resolve sub_wf_env sub_WF_l sub_WF_r : core.

Lemma sub_refl_aux : forall E T, WF E T -> wf_env E ->
  sub E T T /\ (forall i t, Tlookup i T = Some t -> sub E t t).
Proof.
  intros E T H; induction H; intros Hwf; simpl.
  - split; [constructor; eauto | intros; discriminate].
  - split; [constructor; eauto | intros; discriminate].
  - split; [eapply sa_fvar; eauto | intros; discriminate].
  - split; [|intros; discriminate]. constructor; [apply IHWF1 | apply IHWF2]; auto.
  - split; [|intros; discriminate].
    pick fresh X and apply sa_all; try apply IHWF; auto.
    apply H1; auto.
  - split; [|intros; discriminate].
    pick fresh X and apply sa_rec; auto.
    apply H2; auto.
  - split; [|intros; discriminate]. constructor; apply IHWF; auto.
  - split; [|intros; discriminate]. apply sa_rcd; auto. fsetdec.
    intros; discriminate.
  - destruct (IHWF1 Hwf) as [? ?]. destruct (IHWF2 Hwf) as [? ?].
    assert (Hl: forall i0 t, Tlookup i0 (typ_rcd_cons i T1 T2) = Some t -> sub E t t).
    { intros. simpl in H7. destruct (i == i0); subst. inversion H7; subst; auto. eauto. }
    split; auto.
    apply sa_rcd; auto. fsetdec.
    intros i0 t1 t2 L1 L2. rewrite L1 in L2. inversion L2; subst. eauto.
Qed.

Lemma sub_refl : forall E T, wf_env E -> WF E T -> sub E T T.
Proof. intros. apply sub_refl_aux; auto. Qed.
#[export] Hint Resolve sub_refl : core.

Lemma sub_weakening : forall E F G S T,
  sub (G ++ E) S T -> wf_env (G ++ F ++ E) -> sub (G ++ F ++ E) S T.
Proof.
  intros E F G S T H. remember (G ++ E) as E'. generalize dependent G.
  induction H; intros G Eq Hwf; subst.
  - apply sa_nat; auto.
  - apply sa_fvar; auto. apply WF_weakening; auto.
  - apply sa_top; auto. apply WF_weakening; auto.
  - apply sa_trans_tvar with (U := U); auto.
  - apply sa_arrow; eauto.
  - pick fresh Y and apply sa_all; auto.
    rewrite_env ((Y ~ bind_sub S2 ++ G) ++ F ++ E). apply H2; auto.
    simpl_env. constructor; auto. apply WF_weakening; eauto.
  - pick fresh Y and apply sa_rec; auto.
    rewrite_env ((Y ~ bind_sub typ_top ++ G) ++ F ++ E). apply WF_weakening; simpl_env; auto.
    rewrite_env ((Y ~ bind_sub typ_top ++ G) ++ F ++ E). apply WF_weakening; simpl_env; auto.
    rewrite_env ((Y ~ bind_sub typ_top ++ G) ++ F ++ E). apply H2; auto.
    simpl_env. constructor; auto.
  - apply sa_label; eauto.
  - apply sa_rcd; auto using WF_weakening. intros; eauto.
Qed.

Lemma sub_weaken_head : forall E F S T, sub E S T -> wf_env (F ++ E) -> sub (F ++ E) S T.
Proof. intros. rewrite_env (nil ++ F ++ E). apply sub_weakening; auto. Qed.

Lemma sub_strengthen_typ : forall E G x U S T,
  sub (G ++ x ~ bind_typ U ++ E) S T -> sub (G ++ E) S T.
Proof.
  intros E G x U S T H. remember (G ++ x ~ bind_typ U ++ E) as E'. generalize dependent G.
  induction H; intros G Eq; subst.
  - apply sa_nat; eauto using wf_env_strengthen_typ.
  - apply sa_fvar; eauto using wf_env_strengthen_typ, WF_strengthen_typ.
  - apply sa_top; eauto using wf_env_strengthen_typ, WF_strengthen_typ.
  - apply sa_trans_tvar with (U := U0); auto. analyze_binds H; eauto.
  - apply sa_arrow; eauto.
  - pick fresh Y and apply sa_all; auto.
    rewrite_env ((Y ~ bind_sub S2 ++ G) ++ E). apply H2; auto.
  - pick fresh Y and apply sa_rec; auto.
    rewrite_env ((Y ~ bind_sub typ_top ++ G) ++ E). eapply WF_strengthen_typ; simpl_env; eauto.
    rewrite_env ((Y ~ bind_sub typ_top ++ G) ++ E). eapply WF_strengthen_typ; simpl_env; eauto.
    rewrite_env ((Y ~ bind_sub typ_top ++ G) ++ E). apply H2; auto.
  - apply sa_label; auto.
  - apply sa_rcd; eauto using WF_strengthen_typ, wf_env_strengthen_typ.
Qed.

Lemma sub_top_inv : forall E T, sub E typ_top T -> T = typ_top.
Proof. intros. inversion H; subst; auto. inversion H1. Qed.

(* ------------------------------------------------------------------ *)
(* Transitivity and narrowing *)

Definition transitivity_on Q := forall E S T, sub E S Q -> sub E Q T -> sub E S T.

Lemma sub_narrowing_aux : forall Q F E Z P S T,
  transitivity_on Q ->
  sub (F ++ Z ~ bind_sub Q ++ E) S T ->
  sub E P Q ->
  sub (F ++ Z ~ bind_sub P ++ E) S T.
Proof.
  intros Q F E Z P S T TransQ SsubT PsubQ.
  remember (F ++ Z ~ bind_sub Q ++ E) as G. generalize dependent F.
  induction SsubT; intros F EQ; subst.
  - apply sa_nat; eauto using wf_env_narrowing.
  - apply sa_fvar; eauto using wf_env_narrowing, WF_narrowing.
  - apply sa_top; eauto using wf_env_narrowing, WF_narrowing.
  - destruct (X == Z); subst.
    + assert (U = Q). { eapply binds_mid_eq in H; eauto. inversion H; auto. }
      subst.
      apply sa_trans_tvar with (U := P); auto.
      apply TransQ; auto.
      rewrite_env (nil ++ (F ++ Z ~ bind_sub P) ++ E).
      apply sub_weakening; simpl_env; auto.
      eapply wf_env_narrowing; eauto.
    + apply sa_trans_tvar with (U := U); auto.
      analyze_binds H; auto.
  - apply sa_arrow; eauto.
  - pick fresh Y and apply sa_all; auto.
    rewrite_env ((Y ~ bind_sub S2 ++ F) ++ Z ~ bind_sub P ++ E). apply H0; auto.
  - pick fresh Y and apply sa_rec; auto.
    rewrite_env ((Y ~ bind_sub typ_top ++ F) ++ Z ~ bind_sub P ++ E).
    eapply WF_narrowing; simpl_env; eauto.
    rewrite_env ((Y ~ bind_sub typ_top ++ F) ++ Z ~ bind_sub P ++ E).
    eapply WF_narrowing; simpl_env; eauto.
    rewrite_env ((Y ~ bind_sub typ_top ++ F) ++ Z ~ bind_sub P ++ E). apply H2; auto.
  - apply sa_label; auto.
  - apply sa_rcd; eauto using wf_env_narrowing, WF_narrowing.
Qed.

Lemma trans_from_nonvar : forall Q,
  (forall E S T, sub E S Q -> sub E Q T -> (forall X, S <> typ_fvar X) -> sub E S T) ->
  transitivity_on Q.
Proof.
  intros Q H E S T SQ. revert T.
  remember Q as Q'.
  induction SQ; intros T' QT; subst.
  - eapply H; [apply sa_nat; auto | exact QT | intros ? Hx; inversion Hx].
  - auto.
  - apply sub_top_inv in QT; subst. apply sa_top; auto.
  - eapply sa_trans_tvar; eauto.
  - eapply H; [apply sa_arrow; auto | exact QT | intros ? Hx; inversion Hx].
  - eapply H; [apply sa_all with (L := L); auto | exact QT | intros ? Hx; inversion Hx].
  - eapply H; [apply sa_rec with (L := L); auto | exact QT | intros ? Hx; inversion Hx].
  - eapply H; [apply sa_label; auto | exact QT | intros ? Hx; inversion Hx].
  - eapply H; [apply sa_rcd; auto | exact QT | intros ? Hx; subst; inversion H1].
Qed.

Ltac rtbad := match goal with H: rt_type ?T |- _ => solve [inversion H] end.
Ltac nvbad := match goal with NV: forall X, _ <> typ_fvar X |- _ => solve [edestruct NV; eauto] end.

Lemma sub_trans_aux : forall E0 Q, WF E0 Q ->
  transitivity_on Q /\ (forall i t, Tlookup i Q = Some t -> transitivity_on t).
Proof.
  intros E0 Q W.
  induction W as [E0|E0|U E0 X0|E0 A B|L E0 T1 T2|L E0 A|E0 A X0|E0|E0 i T1 T2];
    simpl;
    (split; [apply trans_from_nonvar; intros E S T SQ QT NV; unfold transitivity_on in * | intros; try discriminate]).
  - (* top *)
    apply sub_top_inv in QT; subst. apply sa_top; eauto.
  - (* nat *)
    inversion SQ; subst; auto; try rtbad; try nvbad.
  - (* var *)
    inversion SQ; subst; try rtbad; try nvbad.
  - (* arrow *)
    inversion SQ; subst; try rtbad; try nvbad.
    inversion QT; subst; [ apply sa_top; eauto | | rtbad ].
    apply sa_arrow.
    + apply (proj1 IHW1); auto.
    + apply (proj1 IHW2); auto.
  - (* all *)
    inversion SQ; subst; try rtbad; try nvbad.
    inversion QT; subst; [ apply sa_top; eauto | | rtbad ].
    pick fresh Y and apply sa_all.
    + apply (proj1 IHW); auto.
    + apply (proj1 IHW); auto.
    + apply (proj1 (H0 Y ltac:(auto))); [| apply H10; auto].
      rewrite_env (nil ++ Y ~ bind_sub S2 ++ E).
      apply sub_narrowing_aux with (Q := T1); simpl_env; [exact (proj1 IHW) | apply H7; auto | auto ].
  - (* mu *)
    inversion SQ; subst; try rtbad; try nvbad.
    inversion QT; subst; [ apply sa_top; eauto | | rtbad ].
    pick fresh Y and apply sa_rec; auto.
    eapply (proj1 (H2 Y ltac:(auto))); eauto.
  - (* label *)
    inversion SQ; subst; try rtbad; try nvbad.
    inversion QT; subst; [ apply sa_top; eauto | | rtbad ].
    apply sa_label. apply (proj1 IHW); auto.
  - (* rcd_nil *)
    inversion SQ; subst; try solve [edestruct NV; eauto].
    inversion QT; subst; [apply sa_top; eauto|].
    apply sa_rcd; auto. fsetdec.
    intros i t1 t2 L1 L2.
    apply Tlookup_In_rev in L2.
    assert (Hc: i `in` collectLabel typ_rcd_nil) by fsetdec.
    simpl in Hc. fsetdec.
  - (* rcd_cons *)
    assert (Hlk: forall i0 t, Tlookup i0 (typ_rcd_cons i T1 T2) = Some t -> transitivity_on t).
    { intros i0 t Hl. simpl in Hl. destruct (i == i0); subst.
      inversion Hl; subst; exact (proj1 IHW1).
      exact ((proj2 IHW2) i0 t Hl). }
    inversion SQ; subst; try solve [edestruct NV; eauto].
    inversion QT; subst; [apply sa_top; eauto|].
    apply sa_rcd; auto. fsetdec.
    intros i0 t1 t3 L1 L3.
    assert (Hin: i0 `in` collectLabel (typ_rcd_cons i T1 T2)).
    { apply Tlookup_In_rev in L3. fsetdec. }
    destruct (Tlookup_In _ _ Hin) as [t2 L2].
    apply (Hlk i0 t2 L2); eauto.
  - (* rcd_cons lookups *)
    match goal with Hl: (if ?a == ?b then _ else _) = _ |- _ =>
      destruct (a == b); subst; [inversion Hl; subst; exact (proj1 IHW1) | exact ((proj2 IHW2) _ _ Hl)] end.
Qed.

Lemma sub_transitivity : forall E S Q T, sub E S Q -> sub E Q T -> sub E S T.
Proof.
  intros. assert (WF E Q) by eauto.
  eapply (proj1 (sub_trans_aux _ _ H1)); eauto.
Qed.

Lemma sub_narrowing : forall Q F E Z P S T,
  sub (F ++ Z ~ bind_sub Q ++ E) S T ->
  sub E P Q ->
  sub (F ++ Z ~ bind_sub P ++ E) S T.
Proof.
  intros. eapply sub_narrowing_aux; eauto.
  intros ? ? ? ? ?. eapply sub_transitivity; eauto.
Qed.

(* ------------------------------------------------------------------ *)
(* Part D *)

Lemma subst_tt_double : forall Z P A (Y:atom), Y <> Z -> type P ->
  subst_tt Z P (open_tt A (typ_label Y (open_tt A Y))) =
  open_tt (subst_tt Z P A) (typ_label Y (open_tt (subst_tt Z P A) Y)).
Proof.
  intros. rewrite subst_tt_open_tt; auto. simpl. rewrite subst_tt_open_tt_var; auto.
Qed.

Lemma fresh_env_wf : forall E Z U, wf_env E -> binds Z (bind_sub U) E -> forall X, X `notin` dom E -> X `notin` fv_tt U.
Proof.
  intros. apply wf_env_binds_sub in H0; auto. eapply notin_fv_wf; eauto.
Qed.

Lemma sub_through_subst_tt : forall Q F E Z S T P,
  sub (F ++ Z ~ bind_sub Q ++ E) S T ->
  sub E P Q ->
  sub (map (subst_tb Z P) F ++ E) (subst_tt Z P S) (subst_tt Z P T).
Proof.
  intros Q F E Z S T P SsubT PsubQ.
  remember (F ++ Z ~ bind_sub Q ++ E) as G. generalize dependent F.
  assert (WP: WF E P) by eauto.
  assert (TP: type P) by eauto.
  induction SsubT; intros G0 EQ; subst.
  - apply sa_nat; eapply wf_env_subst; eauto.
  - apply sub_refl; [eapply wf_env_subst; eauto|].
    eapply WF_subst; eauto.
  - apply sa_top; [eapply wf_env_subst; eauto| eapply WF_subst; eauto].
  - assert (Hu: uniq (G0 ++ Z ~ bind_sub Q ++ E)) by eauto.
    simpl. destruct (X == Z); subst.
    + assert (U = Q). { eapply binds_mid_eq in H; eauto. inversion H; auto. }
      subst.
      apply sub_transitivity with (Q := Q).
      * apply sub_weaken_head; auto. eapply wf_env_subst; eauto.
      * rewrite (subst_tt_fresh Z P Q); auto.
        apply notin_fv_wf with (E := E); eauto using fresh_mid_tail.
    + apply sa_trans_tvar with (U := subst_tt Z P U); auto.
      analyze_binds H.
      * unfold binds. 
        replace (X, bind_sub (subst_tt Z P U)) with (X, subst_tb Z P (bind_sub U)) by auto.
        apply in_or_app. left. apply binds_map; auto.
      * rewrite <- subst_tt_fresh; auto.
        apply fresh_env_wf with (E := E) (Z := X); eauto using wf_env_tail, fresh_mid_tail.
  - simpl. apply sa_arrow; auto.
  - simpl. pick fresh Y and apply sa_all; auto.
    rewrite subst_tt_open_tt_var; auto. rewrite subst_tt_open_tt_var; auto.
    rewrite_env (map (subst_tb Z P) (Y ~ bind_sub S2 ++ G0) ++ E). apply H0; auto.
  - simpl. pick fresh Y and apply sa_rec; auto.
    + rewrite subst_tt_open_tt_var; auto.
      rewrite_env (map (subst_tb Z P) (Y ~ bind_sub typ_top ++ G0) ++ E).
      eapply WF_subst; simpl_env; eauto.
    + rewrite subst_tt_open_tt_var; auto.
      rewrite_env (map (subst_tb Z P) (Y ~ bind_sub typ_top ++ G0) ++ E).
      eapply WF_subst; simpl_env; eauto.
    + rewrite <- subst_tt_double; auto. rewrite <- subst_tt_double; auto.
      rewrite_env (map (subst_tb Z P) (Y ~ bind_sub typ_top ++ G0) ++ E). apply H2; auto.
  - simpl. apply sa_label; auto.
  - apply sa_rcd; auto using rt_type_subst.
    + eapply wf_env_subst; eauto.
    + rewrite collectLabel_subst; eauto using rt_type_notvar.
      rewrite collectLabel_subst; eauto using rt_type_notvar.
    + eapply WF_subst; eauto.
    + eapply WF_subst; eauto.
    + intros i t1 t2 L1 L2.
      apply Tlookup_subst_inv in L1; eauto using rt_type_notvar.
      apply Tlookup_subst_inv in L2; eauto using rt_type_notvar.
      destruct L1 as [t1' [L1 ->]]. destruct L2 as [t2' [L2 ->]].
      eauto.
Qed.

Lemma sub_subst_head : forall Q E Z S T P,
  sub (Z ~ bind_sub Q ++ E) S T ->
  sub E P Q ->
  sub E (subst_tt Z P S) (subst_tt Z P T).
Proof.
  intros. rewrite_env (map (subst_tb Z P) nil ++ E). eapply sub_through_subst_tt; simpl_env; eauto.
Qed.

(* ------------------------------------------------------------------ *)
(* Label substitution *)

Fixpoint lsubst (X:atom) (C:typ) (T:typ) : typ :=
  match T with
  | typ_fvar Y => if Y == X then C else T
  | typ_label Y T' => if Y == X then C else typ_label Y (lsubst X C T')
  | typ_arrow T1 T2 => typ_arrow (lsubst X C T1) (lsubst X C T2)
  | typ_all T1 T2 => typ_all (lsubst X C T1) (lsubst X C T2)
  | typ_mu T' => typ_mu (lsubst X C T')
  | typ_rcd_cons i T1 T2 => typ_rcd_cons i (lsubst X C T1) (lsubst X C T2)
  | _ => T
  end.

Definition lsubst_tb X C b :=
  match b with
  | bind_sub T => bind_sub (lsubst X C T)
  | bind_typ T => bind_typ (lsubst X C T)
  end.

Lemma lsubst_fresh : forall X C T, X `notin` fv_tt T -> X `notin` fl_tt T -> lsubst X C T = T.
Proof.
  induction T; simpl; intros; f_equal; auto.
  - destruct (a == X); subst; auto. fsetdec.
  - destruct (a == X); subst; auto. fsetdec. f_equal. auto.
Qed.

Lemma lsubst_open_rec : forall X C T U k, type C ->
  lsubst X C (open_tt_rec k U T) = open_tt_rec k (lsubst X C U) (lsubst X C T).
Proof.
  induction T; simpl; intros; f_equal; auto.
  - destruct (k === n); auto.
  - destruct (a == X); auto. apply open_tt_rec_type; auto.
  - destruct (a == X); auto. apply open_tt_rec_type; auto. simpl. f_equal; auto.
Qed.

Lemma lsubst_open_var : forall X C T (Y:atom), Y <> X -> type C ->
  open_tt (lsubst X C T) Y = lsubst X C (open_tt T Y).
Proof.
  intros. unfold open_tt. rewrite lsubst_open_rec; auto. simpl. destruct (Y == X); auto. congruence.
Qed.

Lemma lsubst_double : forall X C A (Y:atom), Y <> X -> type C ->
  lsubst X C (open_tt A (typ_label Y (open_tt A Y))) =
  open_tt (lsubst X C A) (typ_label Y (open_tt (lsubst X C A) Y)).
Proof.
  intros. unfold open_tt at 1. rewrite lsubst_open_rec; auto. simpl.
  destruct (Y == X); try congruence. rewrite lsubst_open_var; auto.
Qed.

Lemma rt_type_lsubst : forall X C T, rt_type T -> rt_type (lsubst X C T).
Proof. intros; destruct H; simpl; constructor. Qed.

Lemma collectLabel_lsubst : forall X C T, type T -> rt_type T ->
  collectLabel (lsubst X C T) = collectLabel T.
Proof.
  intros X C T H. induction H; simpl; intros Hr; inversion Hr; auto.
  rewrite IHtype2; auto.
Qed.

Lemma Tlookup_lsubst_inv : forall X C i T t, type T -> rt_type T ->
  Tlookup i (lsubst X C T) = Some t ->
  exists t', Tlookup i T = Some t' /\ t = lsubst X C t'.
Proof.
  intros X C i T t H. revert t. induction H; simpl; intros t0 Hr Hl; inversion Hr; subst;
    try discriminate.
  destruct (i0 == i); subst; eauto. inversion Hl; eauto.
Qed.

Lemma WF_lsubst : forall E G X U C T,
  WF (G ++ X ~ bind_sub U ++ E) T -> WF E C ->
  WF (map (lsubst_tb X C) G ++ E) (lsubst X C T).
Proof.
  intros E G X U C T H. remember (G ++ X ~ bind_sub U ++ E) as E'. generalize dependent G.
  induction H; intros G Eq HC; subst; simpl; eauto.
  - destruct (X0 == X); subst.
    + apply WF_weaken_head; auto.
    + analyze_binds H; eauto.
      apply WF_var with (U := lsubst X C U0).
      apply binds_app_2. unfold binds in *. 
      replace (X0, bind_sub (lsubst X C U0)) with (X0, lsubst_tb X C (bind_sub U0)) by auto.
      apply binds_map; auto.
  - pick fresh Y and apply WF_all; auto.
    rewrite lsubst_open_var; eauto.
    rewrite_env (map (lsubst_tb X C) (Y ~ bind_sub T1 ++ G) ++ E). apply H1; auto.
  - pick fresh Y and apply WF_rec; auto.
    rewrite lsubst_open_var; eauto.
    rewrite_env (map (lsubst_tb X C) (Y ~ bind_sub typ_top ++ G) ++ E). apply H0; auto.
    rewrite <- lsubst_double; eauto.
    rewrite_env (map (lsubst_tb X C) (Y ~ bind_sub typ_top ++ G) ++ E). apply H2; auto.
  - destruct (X0 == X); subst; auto.
    apply WF_weaken_head; auto.
  - apply WF_rcd_cons; auto using rt_type_lsubst.
    rewrite collectLabel_lsubst; eauto.
Qed.

Lemma wf_env_lsubst : forall E G X U C,
  wf_env (G ++ X ~ bind_sub U ++ E) -> WF E C ->
  wf_env (map (lsubst_tb X C) G ++ E).
Proof.
  induction G; simpl; intros.
  - inversion H; subst; auto.
  - destruct a as [y b]. inversion H; subst; simpl_env in *; simpl; constructor;
    eauto using WF_lsubst.
Qed.

Lemma sub_lsubst : forall G X E S T C,
  sub (G ++ X ~ bind_sub typ_top ++ E) S T ->
  WF E C ->
  X `notin` fl_env E ->
  sub (map (lsubst_tb X C) G ++ E) (lsubst X C S) (lsubst X C T).
Proof.
  intros G X E S T C H. remember (G ++ X ~ bind_sub typ_top ++ E) as E'.
  generalize dependent G.
  induction H; intros G0 EQ HC HX; subst.
  - apply sa_nat; eapply wf_env_lsubst; eauto.
  - apply sub_refl; [eapply wf_env_lsubst; eauto|].
    eapply WF_lsubst; eauto.
  - apply sa_top; [eapply wf_env_lsubst; eauto| eapply WF_lsubst; eauto].
  - assert (Hu: uniq (G0 ++ X ~ bind_sub typ_top ++ E)) by eauto.
    simpl. destruct (X0 == X); subst.
    + assert (U = typ_top). { eapply binds_mid_eq in H; eauto. inversion H; auto. }
      subst.
      specialize (IHsub G0 eq_refl HC HX). simpl in IHsub.
      apply sub_top_inv in IHsub. rewrite IHsub.
      apply sa_top. eapply wf_env_lsubst; eauto.
      apply WF_weaken_head; auto.
    + apply sa_trans_tvar with (U := lsubst X C U); auto.
      analyze_binds H.
      * unfold binds. 
        replace (X0, bind_sub (lsubst X C U)) with (X0, lsubst_tb X C (bind_sub U)) by auto.
        apply in_or_app. left. apply binds_map; auto.
      * rewrite lsubst_fresh; auto.
        apply fresh_env_wf with (E := E) (Z := X0); eauto using wf_env_tail, fresh_mid_tail.
        apply binds_fl_env_sub in BindsTac0. fsetdec.
  - simpl. apply sa_arrow; auto.
  - simpl. assert (TC: type C) by eauto. pick fresh Y and apply sa_all; auto.
    rewrite lsubst_open_var; auto. rewrite lsubst_open_var; auto.
    rewrite_env (map (lsubst_tb X C) (Y ~ bind_sub S2 ++ G0) ++ E). apply H2; auto.
  - simpl. assert (TC: type C) by eauto. pick fresh Y and apply sa_rec; auto.
    + rewrite lsubst_open_var; auto.
      rewrite_env (map (lsubst_tb X C) (Y ~ bind_sub typ_top ++ G0) ++ E).
      eapply WF_lsubst; simpl_env; eauto.
    + rewrite lsubst_open_var; auto.
      rewrite_env (map (lsubst_tb X C) (Y ~ bind_sub typ_top ++ G0) ++ E).
      eapply WF_lsubst; simpl_env; eauto.
    + rewrite <- lsubst_double; auto. rewrite <- lsubst_double; auto.
      rewrite_env (map (lsubst_tb X C) (Y ~ bind_sub typ_top ++ G0) ++ E). apply H2; auto.
  - simpl. destruct (X0 == X).
    + apply sub_refl. eapply wf_env_lsubst; eauto. apply WF_weaken_head; auto.
    + apply sa_label; auto.
  - apply sa_rcd; auto using rt_type_lsubst.
    + eapply wf_env_lsubst; eauto.
    + rewrite collectLabel_lsubst; eauto.
      rewrite collectLabel_lsubst; eauto.
    + eapply WF_lsubst; eauto.
    + eapply WF_lsubst; eauto.
    + intros i t1 t2 L1 L2.
      apply Tlookup_lsubst_inv in L1; eauto.
      apply Tlookup_lsubst_inv in L2; eauto.
      destruct L1 as [t1' [L1 ->]]. destruct L2 as [t2' [L2 ->]].
      eauto.
Qed.

Lemma sub_mu_inv : forall E A B, sub E (typ_mu A) (typ_mu B) ->
  exists L, (forall X, X `notin` L -> WF (X ~ bind_sub typ_top ++ E) (open_tt A X)) /\
    (forall X, X `notin` L -> WF (X ~ bind_sub typ_top ++ E) (open_tt B X)) /\
    (forall X, X `notin` L -> sub (X ~ bind_sub typ_top ++ E)
       (open_tt A (typ_label X (open_tt A X))) (open_tt B (typ_label X (open_tt B X)))).
Proof.
  intros. inversion H; subst; eauto. inversion H1.
Qed.

Lemma lsubst_unfold : forall X C A, X `notin` fv_tt A -> X `notin` fl_tt A -> type C ->
  lsubst X C (open_tt A (typ_label X (open_tt A X))) = open_tt A C.
Proof.
  intros. unfold open_tt at 1. rewrite lsubst_open_rec; auto. simpl.
  destruct (X == X); try congruence. rewrite lsubst_fresh; auto.
Qed.

Lemma sub_mu_open : forall E A B C,
  sub E (typ_mu A) (typ_mu B) -> WF E C -> sub E (open_tt A C) (open_tt B C).
Proof.
  intros. destruct (sub_mu_inv _ _ _ H) as [L [_ [_ Hs]]].
  pick fresh X.
  assert (TC: type C) by eauto.
  specialize (Hs X ltac:(auto)).
  rewrite_env (nil ++ X ~ bind_sub typ_top ++ E) in Hs.
  apply sub_lsubst with (C := C) in Hs; auto.
  simpl_env in Hs.
  rewrite !lsubst_unfold in Hs; auto.
Qed.

(* ------------------------------------------------------------------ *)
(* Part E *)

(* ------------------------------------------------------------------ *)
(* Strengthening *)

Lemma fv_open_rec : forall T U k, fv_tt (open_tt_rec k U T) [<=] fv_tt U `union` fv_tt T.
Proof.
  induction T; simpl; intros; try fsetdec.
  - destruct (k === n); simpl; fsetdec.
  - specialize (IHT1 U k); specialize (IHT2 U k); fsetdec.
  - specialize (IHT1 U k); specialize (IHT2 U (S k)); fsetdec.
  - specialize (IHT U (S k)); fsetdec.
  - specialize (IHT U k); fsetdec.
  - specialize (IHT1 U k); specialize (IHT2 U k); fsetdec.
Qed.

Lemma fv_double : forall A (Y:atom), fv_tt (open_tt A (typ_label Y (open_tt A Y))) [<=] singleton Y `union` fv_tt A.
Proof.
  intros. unfold open_tt. 
  pose proof (fv_open_rec A (typ_label Y (open_tt_rec 0 Y A)) 0).
  pose proof (fv_open_rec A Y 0). simpl in *. fsetdec.
Qed.

Lemma fv_open_var : forall A (Y:atom), fv_tt (open_tt A Y) [<=] singleton Y `union` fv_tt A.
Proof.
  intros. unfold open_tt. pose proof (fv_open_rec A Y 0). simpl in *. fsetdec.
Qed.

Lemma fv_Tlookup : forall i T t, Tlookup i T = Some t -> fv_tt t [<=] fv_tt T.
Proof.
  induction T; simpl; intros; try discriminate.
  destruct (a == i). inversion H; subst; fsetdec. specialize (IHT2 t H). fsetdec.
Qed.

Lemma WF_strengthen : forall G F E T, WF (G ++ F ++ E) T ->
  (forall x, x `in` fv_tt T -> x `notin` dom F) -> WF (G ++ E) T.
Proof.
  intros G F E T H. remember (G ++ F ++ E) as E'. generalize dependent G.
  induction H; intros G Eq Hd; subst; simpl in *.
  - auto.
  - auto.
  - analyze_binds H.
    + apply WF_var with (U := U); auto.
    + exfalso. apply binds_In in BindsTac0. specialize (Hd X ltac:(fsetdec)). contradiction.
    + apply WF_var with (U := U); auto.
  - apply WF_arrow; [apply IHWF1 | apply IHWF2]; auto; intros; apply Hd; fsetdec.
  - pick fresh Y and apply WF_all.
    + apply IHWF; auto; try (intros; apply Hd; fsetdec).
    + rewrite_env ((Y ~ bind_sub T1 ++ G) ++ E). apply H1; auto.
      intros. pose proof (fv_open_var T2 Y).
      destruct (x == Y); subst; auto. apply Hd. clear Fr. fsetdec.
  - pick fresh Y and apply WF_rec.
    + rewrite_env ((Y ~ bind_sub typ_top ++ G) ++ E). apply H0; auto.
      intros. pose proof (fv_open_var A Y).
      destruct (x == Y); subst; auto. apply Hd. clear Fr. fsetdec.
    + rewrite_env ((Y ~ bind_sub typ_top ++ G) ++ E). apply H2; auto.
      intros. pose proof (fv_double A Y).
      destruct (x == Y); subst; auto. apply Hd. clear Fr. fsetdec.
  - apply WF_label. apply IHWF; auto.
  - auto.
  - apply WF_rcd_cons; auto; first [apply IHWF1 | apply IHWF2]; auto; intros; apply Hd; fsetdec.
Qed.

Lemma wf_env_strengthen : forall G F E, wf_env (G ++ F ++ E) ->
  (forall x, x `in` fv_env G -> x `notin` dom F) -> wf_env (G ++ E).
Proof.
  induction G; simpl; intros F E H H0.
  - apply wf_env_tail with (F := F); auto.
  - destruct a as [y b]. simpl in H0.
    inversion H; subst; simpl_env in *.
    + apply wf_env_sub.
      * apply IHG with (F := F); auto; intros x Hx; apply H0; simpl; fsetdec.
      * apply WF_strengthen with (F := F); auto; intros x Hx; apply H0; simpl; fsetdec.
      * auto.
    + apply wf_env_typ.
      * apply IHG with (F := F); auto; intros x Hx; apply H0; simpl; fsetdec.
      * apply WF_strengthen with (F := F); auto; intros x Hx; apply H0; simpl; fsetdec.
      * auto.
Qed.

Lemma uniq_dom_disj : forall (F E : env) x, uniq (F ++ E) -> x `in` dom E -> x `notin` dom F.
Proof.
  intros. apply uniq_app_3 in H. unfold disjoint in H. fsetdec.
Qed.

Lemma sub_strengthen : forall G F E S T, sub (G ++ F ++ E) S T ->
  (forall x, x `in` fv_tt S `union` fv_tt T `union` fv_env G -> x `notin` dom F) ->
  sub (G ++ E) S T.
Proof.
  intros G F E S T H. remember (G ++ F ++ E) as E'. generalize dependent G.
  induction H; intros G Eq Hd; subst; simpl in *.
  - apply sa_nat. apply wf_env_strengthen with (F := F); auto; intros; apply Hd; fsetdec.
  - apply sa_fvar. apply wf_env_strengthen with (F := F); auto; intros; apply Hd; fsetdec.
    apply WF_strengthen with (F := F); auto; intros; apply Hd; simpl in *; fsetdec.
  - apply sa_top. apply wf_env_strengthen with (F := F); auto; intros; apply Hd; fsetdec.
    apply WF_strengthen with (F := F); auto; intros; apply Hd; simpl in *; fsetdec.
  - assert (HX: X `notin` dom F) by (apply Hd; fsetdec).
    assert (Hw: wf_env (G ++ F ++ E)) by (eapply sub_wf_env; eassumption).
    assert (HB: binds X (bind_sub U) G \/ binds X (bind_sub U) E).
    { apply binds_app_1 in H. destruct H as [H|H]; auto. apply binds_app_1 in H.
      destruct H as [H|H]; auto.
      apply binds_In in H. contradiction. }
    apply sa_trans_tvar with (U := U).
    + destruct HB; auto.
    + apply IHsub; auto. intros x Hx.
      assert (Hx': x `in` fv_tt U \/ x `in` fv_tt T \/ x `in` fv_env G) by (clear - Hx; fsetdec).
      destruct Hx' as [H1|[H1|H1]]; try (apply Hd; fsetdec).
      destruct HB as [HB|HB].
      * apply binds_fv_env_sub in HB. apply Hd. fsetdec.
      * apply wf_env_binds_sub in HB; [| apply wf_env_tail with (F := G ++ F); simpl_env; auto].
        apply WF_fv in HB.
        apply uniq_dom_disj with (E := E); [|fsetdec].
        apply uniq_app_2 with (E := G). auto.
  - apply sa_arrow; [apply IHsub1 | apply IHsub2]; auto; intros; apply Hd; fsetdec.
  - pick fresh Y and apply sa_all.
    + apply IHsub1; auto; try (intros; apply Hd; fsetdec).
    + apply IHsub2; auto; try (intros; apply Hd; fsetdec).
    + rewrite_env ((Y ~ bind_sub S2 ++ G) ++ E). apply H2; auto.
      intros x Hx. simpl in Hx.
      pose proof (fv_open_var T1 Y). pose proof (fv_open_var T2 Y).
      destruct (x == Y); subst; auto. apply Hd. clear Fr. fsetdec.
  - pick fresh Y and apply sa_rec.
    + rewrite_env ((Y ~ bind_sub typ_top ++ G) ++ E). apply WF_strengthen with (F := F); [apply H; auto|].
      intros x Hx. pose proof (fv_open_var A1 Y).
      destruct (x == Y); subst; auto. apply Hd. clear Fr. fsetdec.
    + rewrite_env ((Y ~ bind_sub typ_top ++ G) ++ E). apply WF_strengthen with (F := F); [apply H0; auto|].
      intros x Hx. pose proof (fv_open_var A2 Y).
      destruct (x == Y); subst; auto. apply Hd. clear Fr. fsetdec.
    + rewrite_env ((Y ~ bind_sub typ_top ++ G) ++ E). apply H2; auto.
      intros x Hx. simpl in Hx.
      pose proof (fv_double A1 Y). pose proof (fv_double A2 Y).
      destruct (x == Y); subst; auto. apply Hd. clear Fr. fsetdec.
  - apply sa_label. apply IHsub; auto.
  - apply sa_rcd; auto.
    + apply wf_env_strengthen with (F := F); auto; intros; apply Hd; fsetdec.
    + apply WF_strengthen with (F := F); auto; intros; apply Hd; fsetdec.
    + apply WF_strengthen with (F := F); auto; intros; apply Hd; fsetdec.
    + intros i t1 t2 L1 L2. apply H6 with (i := i); auto.
      intros. pose proof (fv_Tlookup _ _ _ L1). pose proof (fv_Tlookup _ _ _ L2).
      apply Hd. fsetdec.
Qed.

(* ------------------------------------------------------------------ *)
(* WF only depends on the domain of type-variable bindings *)

Lemma binds_ext : forall (Y:atom) b (E E' : env),
  (forall X U, binds X (bind_sub U) E -> exists U', binds X (bind_sub U') E') ->
  forall X U, binds X (bind_sub U) (Y ~ b ++ E) -> exists U', binds X (bind_sub U') (Y ~ b ++ E').
Proof.
  intros. simpl in H0. destruct H0.
  - inversion H0; subst. exists U. simpl. left; auto.
  - destruct (H X U H0) as [U' ?]. exists U'. simpl. right; auto.
Qed.

Lemma WF_dom : forall E T, WF E T -> forall E',
  (forall X U, binds X (bind_sub U) E -> exists U', binds X (bind_sub U') E') -> WF E' T.
Proof.
  intros E T H. induction H; intros E' Hb.
  - auto.
  - auto.
  - destruct (Hb X U H) as [U' HU]. eauto.
  - apply WF_arrow; auto.
  - pick fresh Y and apply WF_all; auto.
    apply H1; auto. apply binds_ext; auto.
  - pick fresh Y and apply WF_rec.
    + apply H0; auto. apply binds_ext; auto.
    + apply H2; auto. apply binds_ext; auto.
  - apply WF_label; auto.
  - auto.
  - apply WF_rcd_cons; auto.
Qed.

Lemma WF_subst_other : forall G Z U E T C D,
  WF (G ++ Z ~ bind_sub U ++ E) T -> WF E D ->
  WF (map (subst_tb Z C) G ++ E) (subst_tt Z D T).
Proof.
  intros. apply WF_dom with (E := map (subst_tb Z D) G ++ E).
  eapply WF_subst; eauto.
  intros X U0 HB. apply binds_app_1 in HB. destruct HB as [HB|HB].
  - apply binds_map_3 in HB. destruct HB as [b [Hb HB]].
    destruct b; simpl in Hb; inversion Hb; subst.
    exists (subst_tt Z C t). apply binds_app_l.
    change (bind_sub (subst_tt Z C t)) with (subst_tb Z C (bind_sub t)).
    apply binds_map_2; auto.
  - exists U0. apply binds_app_r; auto.
Qed.

(* ------------------------------------------------------------------ *)
(* Congruence: substituting equivalent types *)

Definition both E S T := sub E S T /\ sub E T S.

Lemma sub_cong_aux : forall E0 T, WF E0 T -> forall G Z U E C D,
  E0 = G ++ Z ~ bind_sub U ++ E ->
  wf_env (G ++ Z ~ bind_sub U ++ E) ->
  sub E C D -> sub E D C ->
  both (map (subst_tb Z C) G ++ E) (subst_tt Z C T) (subst_tt Z D T) /\
  (forall i t, Tlookup i T = Some t ->
     both (map (subst_tb Z C) G ++ E) (subst_tt Z C t) (subst_tt Z D t)).
Proof.
  intros E0 T W. unfold both.
  induction W; intros G0 Z U0 E1 C D Eq Hwf HCD HDC; subst;
    (assert (WC: WF E1 C) by eauto);
    (assert (WD: WF E1 D) by eauto);
    (assert (TC: type C) by eauto);
    (assert (TD: type D) by eauto);
    (assert (Hwe: wf_env (map (subst_tb Z C) G0 ++ E1)) by (eapply wf_env_subst; eauto));
    simpl.
  - split; [split; apply sa_top; auto | intros; discriminate].
  - split; [split; apply sa_nat; auto | intros; discriminate].
  - split; [|intros; discriminate].
    destruct (X == Z); subst.
    + split; apply sub_weaken_head; auto.
    + assert (WF (map (subst_tb Z C) G0 ++ E1) (subst_tt Z C X)) by (eapply WF_subst; eauto).
      simpl in H0. destruct (X == Z); try congruence.
      split; apply sub_refl; auto.
  - split; [|intros; discriminate].
    destruct (IHW1 G0 Z U0 E1 C D eq_refl Hwf HCD HDC) as [[? ?] _].
    destruct (IHW2 G0 Z U0 E1 C D eq_refl Hwf HCD HDC) as [[? ?] _].
    split; apply sa_arrow; auto.
  - split; [|intros; discriminate].
    destruct (IHW G0 Z U0 E1 C D eq_refl Hwf HCD HDC) as [[? ?] _].
    split.
    + pick fresh Y and apply sa_all; auto.
      rewrite subst_tt_open_tt_var; auto. rewrite subst_tt_open_tt_var; auto.
      rewrite_env (nil ++ Y ~ bind_sub (subst_tt Z D T1) ++ (map (subst_tb Z C) G0 ++ E1)).
      apply sub_narrowing with (Q := subst_tt Z C T1); auto.
      simpl_env.
      rewrite_env (map (subst_tb Z C) (Y ~ bind_sub T1 ++ G0) ++ E1).
      refine (proj1 (proj1 (H0 Y ltac:(auto) (Y ~ bind_sub T1 ++ G0) Z U0 E1 C D eq_refl _ HCD HDC))).
      simpl_env. constructor; auto.
    + pick fresh Y and apply sa_all; auto.
      rewrite subst_tt_open_tt_var; auto. rewrite subst_tt_open_tt_var; auto.
      rewrite_env (map (subst_tb Z C) (Y ~ bind_sub T1 ++ G0) ++ E1).
      refine (proj2 (proj1 (H0 Y ltac:(auto) (Y ~ bind_sub T1 ++ G0) Z U0 E1 C D eq_refl _ HCD HDC))).
      simpl_env. constructor; auto.
  - split; [|intros; discriminate].
    split.
    + pick fresh Y and apply sa_rec; auto.
      * rewrite subst_tt_open_tt_var; auto.
        rewrite_env (map (subst_tb Z C) (Y ~ bind_sub typ_top ++ G0) ++ E1).
        eapply WF_subst; simpl_env; eauto.
      * rewrite subst_tt_open_tt_var; auto.
        rewrite_env (map (subst_tb Z C) (Y ~ bind_sub typ_top ++ G0) ++ E1).
        eapply WF_subst_other; simpl_env; eauto.
      * rewrite <- subst_tt_double; auto. rewrite <- subst_tt_double; auto.
        rewrite_env (map (subst_tb Z C) (Y ~ bind_sub typ_top ++ G0) ++ E1).
        refine (proj1 (proj1 (H2 Y ltac:(auto) (Y ~ bind_sub typ_top ++ G0) Z U0 E1 C D eq_refl _ HCD HDC))).
        simpl_env. constructor; auto.
    + pick fresh Y and apply sa_rec; auto.
      * rewrite subst_tt_open_tt_var; auto.
        rewrite_env (map (subst_tb Z C) (Y ~ bind_sub typ_top ++ G0) ++ E1).
        eapply WF_subst_other; simpl_env; eauto.
      * rewrite subst_tt_open_tt_var; auto.
        rewrite_env (map (subst_tb Z C) (Y ~ bind_sub typ_top ++ G0) ++ E1).
        eapply WF_subst; simpl_env; eauto.
      * rewrite <- subst_tt_double; auto. rewrite <- subst_tt_double; auto.
        rewrite_env (map (subst_tb Z C) (Y ~ bind_sub typ_top ++ G0) ++ E1).
        refine (proj2 (proj1 (H2 Y ltac:(auto) (Y ~ bind_sub typ_top ++ G0) Z U0 E1 C D eq_refl _ HCD HDC))).
        simpl_env. constructor; auto.
  - split; [|intros; discriminate].
    destruct (IHW G0 Z U0 E1 C D eq_refl Hwf HCD HDC) as [[? ?] _].
    split; apply sa_label; auto.
  - split; [|intros; discriminate].
    split; apply sa_rcd; auto; try fsetdec; intros; discriminate.
  - destruct (IHW1 G0 Z U0 E1 C D eq_refl Hwf HCD HDC) as [[? ?] _].
    destruct (IHW2 G0 Z U0 E1 C D eq_refl Hwf HCD HDC) as [[? ?] Hl2].
    assert (Hlk: forall i0 t, Tlookup i0 (typ_rcd_cons i T1 T2) = Some t ->
       sub (map (subst_tb Z C) G0 ++ E1) (subst_tt Z C t) (subst_tt Z D t) /\
       sub (map (subst_tb Z C) G0 ++ E1) (subst_tt Z D t) (subst_tt Z C t)).
    { intros i0 t Hl. simpl in Hl. destruct (i == i0); subst.
      inversion Hl; subst; auto. eapply Hl2; eauto. }
    split; auto.
    assert (W: WF (G0 ++ Z ~ bind_sub U0 ++ E1) (typ_rcd_cons i T1 T2)) by auto.
    assert (WC': WF (map (subst_tb Z C) G0 ++ E1) (subst_tt Z C (typ_rcd_cons i T1 T2)))
      by (eapply WF_subst; eauto).
    assert (WD': WF (map (subst_tb Z C) G0 ++ E1) (subst_tt Z D (typ_rcd_cons i T1 T2)))
      by (eapply WF_subst_other; eauto).
    assert (Ty: type (typ_rcd_cons i T1 T2)) by eauto.
    assert (NV: notvar (typ_rcd_cons i T1 T2)) by (intros ? Hx; inversion Hx).
    assert (Hc1: collectLabel (subst_tt Z C (typ_rcd_cons i T1 T2)) = collectLabel (typ_rcd_cons i T1 T2))
      by (apply collectLabel_subst; auto).
    assert (Hc2: collectLabel (subst_tt Z D (typ_rcd_cons i T1 T2)) = collectLabel (typ_rcd_cons i T1 T2))
      by (apply collectLabel_subst; auto).
    simpl in WC', WD', Hc1, Hc2.
    split; apply sa_rcd; auto; try (simpl; rewrite Hc1, Hc2; fsetdec).
    + intros i0 t1 t2 L1 L2.
      assert (L1': Tlookup i0 (subst_tt Z C (typ_rcd_cons i T1 T2)) = Some t1) by auto.
      assert (L2': Tlookup i0 (subst_tt Z D (typ_rcd_cons i T1 T2)) = Some t2) by auto.
      apply Tlookup_subst_inv in L1'; auto. apply Tlookup_subst_inv in L2'; auto.
      destruct L1' as [t1' [L1' ->]]. destruct L2' as [t2' [L2' ->]].
      rewrite L1' in L2'. inversion L2'; subst.
      apply Hlk with (i0 := i0); auto.
    + intros i0 t1 t2 L1 L2.
      assert (L1': Tlookup i0 (subst_tt Z D (typ_rcd_cons i T1 T2)) = Some t1) by auto.
      assert (L2': Tlookup i0 (subst_tt Z C (typ_rcd_cons i T1 T2)) = Some t2) by auto.
      apply Tlookup_subst_inv in L1'; auto. apply Tlookup_subst_inv in L2'; auto.
      destruct L1' as [t1' [L1' ->]]. destruct L2' as [t2' [L2' ->]].
      rewrite L1' in L2'. inversion L2'; subst.
      apply Hlk with (i0 := i0); auto.
Qed.

Lemma sub_cong : forall Z E T C D,
  WF (Z ~ bind_sub typ_top ++ E) T ->
  wf_env (Z ~ bind_sub typ_top ++ E) ->
  sub E C D -> sub E D C ->
  sub E (subst_tt Z C T) (subst_tt Z D T).
Proof.
  intros.
  refine (proj1 (proj1 (sub_cong_aux _ T H nil Z typ_top E C D eq_refl H0 H1 H2))).
Qed.

(* ------------------------------------------------------------------ *)
(* Part F *)

Lemma WF_mu_inv : forall E A, WF E (typ_mu A) ->
  exists L, (forall X, X `notin` L -> WF (X ~ bind_sub typ_top ++ E) (open_tt A X)) /\
    (forall X, X `notin` L -> WF (X ~ bind_sub typ_top ++ E) (open_tt A (typ_label X (open_tt A X)))).
Proof. intros. inversion H; subst; eauto. Qed.

Lemma type_open_mu : forall A U, type (typ_mu A) -> type U -> type (open_tt A U).
Proof.
  intros. inversion H; subst. pick fresh Y. rewrite (subst_tt_intro Y); auto.
  apply subst_tt_type; auto.
Qed.

Lemma mu_sym : forall E A B X,
  sub E (typ_mu A) (typ_mu B) ->
  X `notin` dom E `union` fv_tt A `union` fv_tt B ->
  sub (X ~ bind_sub typ_top ++ E) (open_tt B X) (open_tt A X) ->
  sub E (typ_mu B) (typ_mu A).
Proof.
  intros E A B X Hs Fx Hx.
  assert (WA: WF E (typ_mu A)) by eauto.
  assert (WB: WF E (typ_mu B)) by eauto.
  assert (He: wf_env E) by eauto.
  destruct (WF_mu_inv _ _ WA) as [LA [WA1 WA2]].
  destruct (WF_mu_inv _ _ WB) as [LB [WB1 WB2]].
  pick fresh Y and apply sa_rec; auto.
  assert (HeY: wf_env (Y ~ bind_sub typ_top ++ E)) by auto.
  assert (HeXY: wf_env (X ~ bind_sub typ_top ++ Y ~ bind_sub typ_top ++ E)).
  { constructor; auto. }
  assert (Hx': sub (X ~ bind_sub typ_top ++ Y ~ bind_sub typ_top ++ E) (open_tt B X) (open_tt A X)).
  { rewrite_env ((X ~ bind_sub typ_top) ++ (Y ~ bind_sub typ_top) ++ E).
    apply sub_weakening; auto. }
  assert (WLB: WF (Y ~ bind_sub typ_top ++ E) (typ_label Y (open_tt B Y))).
  { apply WF_label. apply WB1; auto. }
  assert (S1: sub (Y ~ bind_sub typ_top ++ E)
                (open_tt B (typ_label Y (open_tt B Y))) (open_tt A (typ_label Y (open_tt B Y)))).
  { rewrite (subst_tt_intro X B); auto. rewrite (subst_tt_intro X A); auto.
    apply sub_subst_head with (Q := typ_top); [exact Hx' | apply sa_top; eauto]. }
  assert (S2: sub (Y ~ bind_sub typ_top ++ E) (open_tt B Y) (open_tt A Y)).
  { rewrite (subst_tt_intro X B); auto. rewrite (subst_tt_intro X A); auto.
    apply sub_subst_head with (Q := typ_top); [exact Hx' | apply sa_top; eauto]. }
  assert (S3: sub (Y ~ bind_sub typ_top ++ E) (open_tt A Y) (open_tt B Y)).
  { apply sub_mu_open; auto. apply sub_weaken_head; auto. eapply WF_var; simpl; eauto. }
  assert (S4: sub (Y ~ bind_sub typ_top ++ E)
                (open_tt A (typ_label Y (open_tt B Y))) (open_tt A (typ_label Y (open_tt A Y)))).
  { pick fresh Z.
    rewrite (subst_tt_intro Z A (typ_label Y (open_tt B Y))); auto.
    rewrite (subst_tt_intro Z A (typ_label Y (open_tt A Y))); auto.
    apply sub_cong.
    - rewrite_env (Z ~ bind_sub typ_top ++ Y ~ bind_sub typ_top ++ E).
      apply WF_weakening. simpl_env. apply WA1; auto.
    - constructor; auto.
    - apply sa_label; auto.
    - apply sa_label; auto. }
  apply sub_transitivity with (Q := open_tt A (typ_label Y (open_tt B Y))); auto.
Qed.

(* ------------------------------------------------------------------ *)
(* Part G *)

Fixpoint okX (X:atom) (A B:typ) (T:typ) : Prop :=
  match T with
  | typ_fvar Y => Y <> X
  | typ_label Y T' => if Y == X then (T' = open_tt A X \/ T' = open_tt B X) else okX X A B T'
  | typ_arrow T1 T2 => okX X A B T1 /\ okX X A B T2
  | typ_all T1 T2 => okX X A B T1 /\ okX X A B T2
  | typ_mu T' => okX X A B T'
  | typ_rcd_cons _ T1 T2 => okX X A B T1 /\ okX X A B T2
  | _ => True
  end.

Fixpoint usub (X:atom) (A B:typ) (T:typ) : typ :=
  match T with
  | typ_label Y T' => if Y == X then (if typ_eq_dec T' (open_tt A X) then typ_mu A else typ_mu B)
                      else typ_label Y (usub X A B T')
  | typ_arrow T1 T2 => typ_arrow (usub X A B T1) (usub X A B T2)
  | typ_all T1 T2 => typ_all (usub X A B T1) (usub X A B T2)
  | typ_mu T' => typ_mu (usub X A B T')
  | typ_rcd_cons i T1 T2 => typ_rcd_cons i (usub X A B T1) (usub X A B T2)
  | _ => T
  end.

Definition usub_tb X A B b :=
  match b with
  | bind_sub T => bind_sub (usub X A B T)
  | bind_typ T => bind_typ (usub X A B T)
  end.

Definition okX_tb X A B b :=
  match b with
  | bind_sub T => okX X A B T
  | bind_typ T => okX X A B T
  end.

Fixpoint okenv X A B (G:env) : Prop :=
  match G with
  | nil => True
  | (_, b) :: G' => okX_tb X A B b /\ okenv X A B G'
  end.

Lemma okX_open_rec : forall (X:atom) A B, type (open_tt A X) -> type (open_tt B X) ->
  forall T U k, okX X A B T -> okX X A B U -> okX X A B (open_tt_rec k U T).
Proof.
  intros X A B TA TB.
  induction T; simpl; intros; auto; try (destruct H; split; auto).
  - destruct (k === n); simpl; auto.
  - destruct (a == X); auto.
    destruct H as [Heq|Heq]; rewrite Heq.
    + left. rewrite <- open_tt_rec_type; auto.
    + right. rewrite <- open_tt_rec_type; auto.
Qed.

Lemma usub_open_rec : forall (X:atom) A B, type (open_tt A X) -> type (open_tt B X) ->
  type (typ_mu A) -> type (typ_mu B) ->
  forall T U k, okX X A B T ->
  usub X A B (open_tt_rec k U T) = open_tt_rec k (usub X A B U) (usub X A B T).
Proof.
  intros X A B TA TB TmA TmB.
  induction T; simpl; intros; auto; try (destruct H; f_equal; auto).
  - destruct (k === n); simpl; auto.
  - f_equal; auto.
  - destruct (a == X); [|simpl; f_equal; auto].
    destruct H as [Heq|Heq]; rewrite Heq.
    + rewrite <- (open_tt_rec_type (open_tt A X)); auto.
      destruct (typ_eq_dec (open_tt A X) (open_tt A X)); try congruence.
      apply open_tt_rec_type; auto.
    + rewrite <- (open_tt_rec_type (open_tt B X)); auto.
      destruct (typ_eq_dec (open_tt B X) (open_tt A X)); apply open_tt_rec_type; auto.
Qed.

Lemma okX_open_var : forall (X:atom) A B, type (open_tt A X) -> type (open_tt B X) ->
  forall T (Y:atom), Y <> X -> okX X A B T -> okX X A B (open_tt T Y).
Proof. intros. apply okX_open_rec; simpl; auto. Qed.

Lemma okX_double : forall (X:atom) A B, type (open_tt A X) -> type (open_tt B X) ->
  forall T (Y:atom), Y <> X -> okX X A B T ->
  okX X A B (open_tt T (typ_label Y (open_tt T Y))).
Proof.
  intros. apply okX_open_rec; auto. simpl. destruct (Y == X); try congruence.
  apply okX_open_var; auto.
Qed.

Lemma usub_open_var : forall (X:atom) A B, type (open_tt A X) -> type (open_tt B X) ->
  type (typ_mu A) -> type (typ_mu B) ->
  forall T (Y:atom), Y <> X -> okX X A B T ->
  open_tt (usub X A B T) Y = usub X A B (open_tt T Y).
Proof. intros. unfold open_tt. rewrite usub_open_rec; auto. Qed.

Lemma usub_double : forall (X:atom) A B, type (open_tt A X) -> type (open_tt B X) ->
  type (typ_mu A) -> type (typ_mu B) ->
  forall T (Y:atom), Y <> X -> okX X A B T ->
  usub X A B (open_tt T (typ_label Y (open_tt T Y))) =
  open_tt (usub X A B T) (typ_label Y (open_tt (usub X A B T) Y)).
Proof.
  intros. unfold open_tt at 1. rewrite usub_open_rec; auto. simpl.
  destruct (Y == X); try congruence. rewrite usub_open_var; auto.
Qed.

Lemma okX_Tlookup : forall X A B i T t, okX X A B T -> Tlookup i T = Some t -> okX X A B t.
Proof.
  induction T; simpl; intros; try discriminate.
  destruct H. destruct (a == i); subst; eauto. inversion H0; subst; auto.
Qed.

Lemma usub_Tlookup_inv : forall X A B i T t, type T -> rt_type T ->
  Tlookup i (usub X A B T) = Some t ->
  exists t', Tlookup i T = Some t' /\ t = usub X A B t'.
Proof.
  intros X A B i T t H. revert t. induction H; simpl; intros t0 Hr Hl; inversion Hr; subst;
    try discriminate.
  destruct (i0 == i); subst; eauto. inversion Hl; eauto.
Qed.

Lemma collectLabel_usub : forall X A B T, type T -> rt_type T ->
  collectLabel (usub X A B T) = collectLabel T.
Proof.
  intros X A B T H. induction H; simpl; intros Hr; inversion Hr; auto.
  rewrite IHtype2; auto.
Qed.

Lemma rt_type_usub : forall X A B T, rt_type T -> rt_type (usub X A B T).
Proof. intros; destruct H; simpl; constructor. Qed.

Lemma usub_fresh : forall X A B T, X `notin` fl_tt T -> usub X A B T = T.
Proof.
  induction T; simpl; intros; f_equal; auto.
  destruct (a == X); subst; auto. fsetdec. f_equal. auto.
Qed.

Lemma okX_fresh : forall X A B T, X `notin` fv_tt T -> X `notin` fl_tt T -> okX X A B T.
Proof.
  induction T; simpl; intros; repeat split; auto;
    try (apply IHT1; fsetdec); try (apply IHT2; fsetdec); try (apply IHT; fsetdec).
  - destruct (a == X); subst. fsetdec. apply IHT; fsetdec.
Qed.

Lemma okenv_binds : forall X A B G Y U, okenv X A B G -> binds Y (bind_sub U) G -> okX X A B U.
Proof.
  induction G; simpl; intros. inversion H0.
  destruct a. destruct H. destruct H0. inversion H0; subst. auto. eauto.
Qed.

Lemma WF_usub : forall E G X U T A B,
  WF (G ++ X ~ bind_sub U ++ E) T -> okX X A B T ->
  WF E (typ_mu A) -> WF E (typ_mu B) ->
  WF (map (usub_tb X A B) G ++ E) (usub X A B T).
Proof.
  intros E G X U T A B H. remember (G ++ X ~ bind_sub U ++ E) as E'. generalize dependent G.
  assert (TA: WF E (typ_mu A) -> type (open_tt A X)) by (intros; apply type_open_mu; eauto).
  assert (TB: WF E (typ_mu B) -> type (open_tt B X)) by (intros; apply type_open_mu; eauto).
  induction H; intros G Eq Hok WA WB; subst; simpl in Hok |- *.
  - auto.
  - auto.
  - apply binds_app_1 in H. destruct H as [H|H].
    + apply WF_var with (U := usub X A B U0).
      apply binds_app_l. change (bind_sub (usub X A B U0)) with (usub_tb X A B (bind_sub U0)).
      apply binds_map_2; auto.
    + apply binds_app_1 in H. destruct H as [H|H].
      * simpl in H. destruct H as [H|H]; inversion H. subst. congruence.
      * apply WF_var with (U := U0). apply binds_app_r; auto.
  - destruct Hok. apply WF_arrow; auto.
  - destruct Hok. pick fresh Y and apply WF_all; auto.
    rewrite usub_open_var; eauto.
    rewrite_env (map (usub_tb X A B) (Y ~ bind_sub T1 ++ G) ++ E). apply H1; auto.
    apply okX_open_var; auto.
  - pick fresh Y and apply WF_rec.
    + rewrite usub_open_var; eauto.
      rewrite_env (map (usub_tb X A B) (Y ~ bind_sub typ_top ++ G) ++ E). apply H0; auto.
      apply okX_open_var; auto.
    + rewrite <- usub_double; eauto.
      rewrite_env (map (usub_tb X A B) (Y ~ bind_sub typ_top ++ G) ++ E). apply H2; auto.
      apply okX_double; eauto.
  - destruct (X0 == X); subst.
    + destruct (typ_eq_dec A0 (open_tt A X)); apply WF_weaken_head; auto.
    + apply WF_label; auto.
  - auto.
  - destruct Hok. apply WF_rcd_cons; auto using rt_type_usub.
    rewrite collectLabel_usub; eauto.
Qed.

Lemma wf_env_usub : forall E G X U A B,
  wf_env (G ++ X ~ bind_sub U ++ E) -> okenv X A B G ->
  WF E (typ_mu A) -> WF E (typ_mu B) ->
  wf_env (map (usub_tb X A B) G ++ E).
Proof.
  induction G; simpl; intros.
  - inversion H; subst; auto.
  - destruct a as [y b]. destruct H0 as [Hb Hg].
    inversion H; subst; simpl in Hb |- *.
    + apply wf_env_sub; [apply IHG with (X := X) (U := U); auto | apply WF_usub with (U := U); auto | ].
      simpl_env. auto.
    + apply wf_env_typ; [apply IHG with (X := X) (U := U); auto | apply WF_usub with (U := U); auto | ].
      simpl_env. auto.
Qed.

Lemma okX_double_self : forall X A B, X `notin` fv_tt A -> X `notin` fl_tt A ->
  type (open_tt A X) -> type (open_tt B X) ->
  okX X A B (open_tt A (typ_label X (open_tt A X))).
Proof.
  intros. apply okX_open_rec; auto. apply okX_fresh; auto.
  simpl. destruct (X == X); try congruence. auto.
Qed.

Lemma okX_double_self' : forall X A B, X `notin` fv_tt B -> X `notin` fl_tt B ->
  type (open_tt A X) -> type (open_tt B X) ->
  okX X A B (open_tt B (typ_label X (open_tt B X))).
Proof.
  intros. apply okX_open_rec; auto. apply okX_fresh; auto.
  simpl. destruct (X == X); try congruence. auto.
Qed.

Lemma sub_usub : forall G X E S T A B,
  sub (G ++ X ~ bind_sub typ_top ++ E) S T ->
  okX X A B S -> okX X A B T -> okenv X A B G ->
  sub E (typ_mu A) (typ_mu B) ->
  X `notin` fv_tt A `union` fv_tt B `union` fl_env E `union` dom E ->
  sub (map (usub_tb X A B) G ++ E) (usub X A B S) (usub X A B T).
Proof.
  intros G X E S T A B H. remember (G ++ X ~ bind_sub typ_top ++ E) as E'.
  generalize dependent G.
  intros G0 Eq Hs Ht Hg Hab Fx.
  assert (WA: WF E (typ_mu A)) by eauto.
  assert (WB: WF E (typ_mu B)) by eauto.
  assert (TA: type (open_tt A X)) by (apply type_open_mu; eauto).
  assert (TB: type (open_tt B X)) by (apply type_open_mu; eauto).
  assert (TmA: type (typ_mu A)) by eauto.
  assert (TmB: type (typ_mu B)) by eauto.
  revert G0 Eq Hs Ht Hg.
  induction H; intros G0 Eq Hs Ht Hg; subst;
    try (assert (Hwe: wf_env (map (usub_tb X A B) G0 ++ E)) by (eapply wf_env_usub; eauto; eapply sub_wf_env; eassumption));
    simpl in Hs, Ht |- *.
  - (* nat *) apply sa_nat; auto.
  - (* fvar *)
    apply sub_refl; auto.
    assert (WF (map (usub_tb X A B) G0 ++ E) (usub X A B X0)) by (eapply WF_usub; eauto).
    auto.
  - (* top *)
    apply sa_top; auto. eapply WF_usub; eauto.
  - (* tvar *)
    assert (Hw: wf_env (G0 ++ X ~ bind_sub typ_top ++ E)) by (eapply sub_wf_env; eassumption).
    apply binds_app_1 in H. destruct H as [HB|HB].
    + apply sa_trans_tvar with (U := usub X A B U).
      * apply binds_app_l. change (bind_sub (usub X A B U)) with (usub_tb X A B (bind_sub U)).
        apply binds_map_2; auto.
      * apply IHsub; auto. eapply okenv_binds; eauto.
    + apply binds_app_1 in HB. destruct HB as [HB|HB].
      * simpl in HB. destruct HB as [HB|HB]; inversion HB. subst. congruence.
      * assert (WU: WF E U).
        { apply wf_env_binds_sub with (X := X0); auto.
          apply wf_env_tail with (F := G0 ++ X ~ bind_sub typ_top). simpl_env; auto. }
        assert (FU: X `notin` fl_tt U) by (apply binds_fl_env_sub in HB; fsetdec).
        assert (FU': X `notin` fv_tt U) by (eapply notin_fv_wf; eauto).
        apply sa_trans_tvar with (U := U).
        -- apply binds_app_r; auto.
        -- rewrite <- (usub_fresh X A B U); auto.
           apply IHsub; auto. apply okX_fresh; auto.
  - (* arrow *)
    destruct Hs; destruct Ht. apply sa_arrow; auto.
  - (* all *)
    destruct Hs; destruct Ht.
    pick fresh Y and apply sa_all; auto.
    rewrite usub_open_var; auto. rewrite usub_open_var; auto.
    rewrite_env (map (usub_tb X A B) (Y ~ bind_sub S2 ++ G0) ++ E).
    apply H2; auto; try (apply okX_open_var; auto).
    simpl. auto.
  - (* rec *)
    pick fresh Y and apply sa_rec; auto.
    + rewrite usub_open_var; auto.
      rewrite_env (map (usub_tb X A B) (Y ~ bind_sub typ_top ++ G0) ++ E).
      eapply WF_usub; simpl_env; eauto. apply okX_open_var; auto.
    + rewrite usub_open_var; auto.
      rewrite_env (map (usub_tb X A B) (Y ~ bind_sub typ_top ++ G0) ++ E).
      eapply WF_usub; simpl_env; eauto. apply okX_open_var; auto.
    + rewrite <- usub_double; auto. rewrite <- usub_double; auto.
      rewrite_env (map (usub_tb X A B) (Y ~ bind_sub typ_top ++ G0) ++ E).
      apply H2; auto; try (apply okX_double; auto).
      simpl. auto.
  - (* label *)
    destruct (X0 == X); [subst | apply sa_label; auto].
    assert (Hw: wf_env (G0 ++ X ~ bind_sub typ_top ++ E)) by (eapply sub_wf_env; eassumption).
    destruct (typ_eq_dec A0 (open_tt A X)) as [EA|NA];
      destruct (typ_eq_dec B0 (open_tt A X)) as [EB|NB].
    + apply sub_refl; auto. apply WF_weaken_head; auto.
    + apply sub_weaken_head; auto.
    + (* the contravariant case *)
      assert (A0 = open_tt B X) by (destruct Hs; congruence). subst.
      apply sub_weaken_head; auto.
      apply mu_sym with (X := X); auto.
      rewrite_env (nil ++ X ~ bind_sub typ_top ++ E).
      apply sub_strengthen with (F := G0). simpl_env. auto.
      intros x Hx. simpl in Hx.
      apply uniq_dom_disj with (E := X ~ bind_sub typ_top ++ E); eauto.
      pose proof (fv_open_var A X). pose proof (fv_open_var B X).
      pose proof (WF_fv _ _ WA). pose proof (WF_fv _ _ WB). simpl in *.
      fsetdec.
    + apply sub_refl; auto. apply WF_weaken_head; auto.
  - (* rcd *)
    assert (TA1: type A1) by eauto. assert (TA2: type A2) by eauto.
    apply sa_rcd; auto using rt_type_usub.
    + rewrite collectLabel_usub; auto. rewrite collectLabel_usub; auto.
    + eapply WF_usub; eauto.
    + eapply WF_usub; eauto.
    + intros i t1 t2 L1 L2.
      apply usub_Tlookup_inv in L1; auto.
      apply usub_Tlookup_inv in L2; auto.
      destruct L1 as [t1' [L1 Eq1]]. destruct L2 as [t2' [L2 Eq2]]. subst.
      apply H6 with (i := i); auto.
      eapply okX_Tlookup with (T := A1); eauto. eapply okX_Tlookup with (T := A2); eauto.
Qed.

(* ------------------------------------------------------------------ *)
(* Part H *)

Lemma open_tt_rec_inj : forall T1 T2 k (X:atom), X `notin` fv_tt T1 -> X `notin` fv_tt T2 ->
  open_tt_rec k X T1 = open_tt_rec k X T2 -> T1 = T2.
Proof.
  induction T1; destruct T2; simpl; intros k X H1 H2 Heq; auto;
  repeat match goal with H: context [?k === ?n] |- _ => destruct (k === n) end;
  subst; try discriminate; inversion Heq; subst;
  try (exfalso; fsetdec); try reflexivity; f_equal; eauto.
Qed.

Lemma sub_unfold : forall E A B, sub E (typ_mu A) (typ_mu B) ->
  sub E (open_tt A (typ_mu A)) (open_tt B (typ_mu B)).
Proof.
  intros. destruct (sub_mu_inv _ _ _ H) as [L [_ [_ Hs]]].
  assert (WA: WF E (typ_mu A)) by eauto.
  assert (WB: WF E (typ_mu B)) by eauto.
  assert (TmA: type (typ_mu A)) by eauto.
  assert (TmB: type (typ_mu B)) by eauto.
  pick fresh X.
  assert (TA: type (open_tt A X)) by (apply type_open_mu; eauto).
  assert (TB: type (open_tt B X)) by (apply type_open_mu; eauto).
  specialize (Hs X ltac:(auto)).
  rewrite_env (nil ++ X ~ bind_sub typ_top ++ E) in Hs.
  apply sub_usub with (A := A) (B := B) in Hs; simpl; auto.
  - simpl_env in Hs.
    unfold open_tt in Hs. rewrite !usub_open_rec in Hs; auto;
      try (apply okX_fresh; auto); try (simpl; destruct (X == X); try congruence; auto).
    simpl in Hs. unfold open_tt in Hs. destruct (X == X); try congruence.
    rewrite !usub_fresh in Hs; auto.
    destruct (typ_eq_dec (open_tt_rec 0 X A) (open_tt_rec 0 X A)); try congruence.
    destruct (typ_eq_dec (open_tt_rec 0 X B) (open_tt_rec 0 X A)) as [Eb|Nb]; [|unfold open_tt; auto].
    apply open_tt_rec_inj in Eb; auto. subst. apply sub_refl; eauto using WF_open_mu.
  - apply okX_double_self; auto.
  - apply okX_double_self'; auto.
Qed.

Lemma sub_unfold_gen : forall E A A' B' B,
  sub E (typ_mu A) (typ_mu A') -> sub E (typ_mu A') (typ_mu B') -> sub E (typ_mu B') (typ_mu B) ->
  sub E (open_tt A (typ_mu A')) (open_tt B (typ_mu B')).
Proof.
  intros.
  apply sub_transitivity with (Q := open_tt A' (typ_mu A')).
  - apply sub_mu_open; eauto.
  - apply sub_transitivity with (Q := open_tt B' (typ_mu B')).
    + apply sub_unfold; auto.
    + apply sub_mu_open; eauto.
Qed.

(* ------------------------------------------------------------------ *)
(* Part I *)

Ltac rtbad' := match goal with H: rt_type ?T |- _ => solve [inversion H] end.

Lemma typing_rcd_labels : forall E e T, typing E e T -> rt_expr e ->
  T = typ_top \/ (rt_type T /\ collectLabel T [<=] collectLabele e).
Proof.
  intros E e T H; induction H; intros Hr; try solve [inversion Hr].
  - destruct (IHtyping Hr) as [Ht | [Hrt Hl]].
    + subst. apply sub_top_inv in H0. auto.
    + inversion H0; subst; auto; try rtbad'.
      right. split; auto. fsetdec.
  - right. split; auto. simpl. fsetdec.
  - right. split; auto. simpl.
    destruct (IHtyping2 H2) as [Ht | [Hrt Hl]].
    + subst. inversion H1.
    + fsetdec.
Qed.

Lemma typing_regular : forall E e T, typing E e T -> wf_env E /\ expr e /\ WF E T.
Proof.
  intros E e T H; induction H.
  - repeat split; auto.
  - repeat split; auto. eapply wf_env_binds_typ; eauto.
  - pick fresh y. destruct (H0 y ltac:(auto)) as [Hw [He Ht]].
    inversion Hw; subst.
    repeat split; auto.
    + apply expr_abs with (L := L `union` dom E); eauto.
      intros. apply H0; auto.
    + apply WF_arrow; auto. rewrite_env (nil ++ E). eapply WF_strengthen_typ; simpl_env; eauto.
  - destruct IHtyping1 as [? [? ?]]. destruct IHtyping2 as [? [? ?]].
    repeat split; auto. inversion H3; auto.
  - pick fresh Y. destruct (H0 Y ltac:(auto)) as [Hw [He Ht]].
    inversion Hw; subst.
    repeat split; auto.
    + apply expr_tabs with (L := L `union` dom E); eauto.
      intros. apply H0; auto.
    + apply WF_all with (L := L `union` dom E); auto. intros. apply H0; auto.
  - destruct IHtyping as [? [? ?]]. repeat split; auto.
    + apply expr_tapp; eauto.
    + eapply WF_open_all; eauto.
  - destruct IHtyping as [? [? ?]]. repeat split; eauto.
  - destruct IHtyping as [? [? ?]]. repeat split; eauto.
    apply WF_open_mu; eauto.
  - destruct IHtyping as [? [? ?]]. repeat split; eauto.
  - destruct IHtyping as [? [? ?]]. repeat split; eauto. eapply WF_Tlookup; eauto.
  - repeat split; auto.
  - destruct IHtyping1 as [? [? ?]]. destruct IHtyping2 as [? [? ?]].
    repeat split; auto.
    apply WF_rcd_cons; auto.
    destruct (typing_rcd_labels _ _ _ H0 H2) as [Ht|[_ Hl]].
    + subst. inversion H1.
    + fsetdec.
Qed.

Lemma typing_wf_env : forall E e T, typing E e T -> wf_env E.
Proof. intros. apply typing_regular in H. intuition. Qed.
Lemma typing_expr : forall E e T, typing E e T -> expr e.
Proof. intros. apply typing_regular in H. intuition. Qed.
Lemma typing_WF : forall E e T, typing E e T -> WF E T.
Proof. intros. apply typing_regular in H. intuition. Qed.
#[export] Hint Resolve typing_wf_env typing_expr typing_WF : core.

Lemma typing_weakening : forall E F G e T,
  typing (G ++ E) e T -> wf_env (G ++ F ++ E) -> typing (G ++ F ++ E) e T.
Proof.
  intros E F G e T H. remember (G ++ E) as E'. generalize dependent G.
  induction H; intros G0 Eq Hwf; subst.
  - apply typing_nat; auto.
  - apply typing_var; auto.
  - pick fresh y and apply typing_abs.
    rewrite_env ((y ~ bind_typ V ++ G0) ++ F ++ E). apply H0; auto.
    simpl_env. constructor; auto.
    pick fresh z. destruct (typing_regular _ _ _ (H z ltac:(auto))) as [Hw _].
    inversion Hw; subst. apply WF_weakening; auto.
  - eapply typing_app; eauto.
  - pick fresh Y and apply typing_tabs.
    rewrite_env ((Y ~ bind_sub V ++ G0) ++ F ++ E). apply H0; auto.
    simpl_env. constructor; auto.
    pick fresh z. destruct (typing_regular _ _ _ (H z ltac:(auto))) as [Hw _].
    inversion Hw; subst. apply WF_weakening; auto.
  - eapply typing_tapp; eauto. apply sub_weakening; auto.
  - eapply typing_fold; eauto. apply sub_weakening; auto.
  - eapply typing_unfold; eauto. apply sub_weakening; auto.
  - eapply typing_sub; eauto. apply sub_weakening; auto.
  - eapply typing_proj; eauto.
  - apply typing_rcd_nil; auto.
  - apply typing_rcd_cons; auto.
Qed.

Lemma typing_weaken_head : forall E F e T, typing E e T -> wf_env (F ++ E) -> typing (F ++ E) e T.
Proof. intros. rewrite_env (nil ++ F ++ E). apply typing_weakening; auto. Qed.

Lemma typing_narrowing : forall Q E F X P e T,
  typing (F ++ X ~ bind_sub Q ++ E) e T ->
  sub E P Q ->
  typing (F ++ X ~ bind_sub P ++ E) e T.
Proof.
  intros Q E F X P e T H. remember (F ++ X ~ bind_sub Q ++ E) as E'. generalize dependent F.
  intros F0 Eq Hs. subst. revert Hs.
  remember (F0 ++ X ~ bind_sub Q ++ E) as E'. generalize dependent F0.
  induction H; intros F0 Eq Hs; subst.
  - apply typing_nat; eapply wf_env_narrowing; eauto.
  - apply typing_var. eapply wf_env_narrowing; eauto.
    analyze_binds H0.
  - pick fresh y and apply typing_abs.
    rewrite_env ((y ~ bind_typ V ++ F0) ++ X ~ bind_sub P ++ E). apply H0; auto.
  - eapply typing_app; eauto.
  - pick fresh Y and apply typing_tabs.
    rewrite_env ((Y ~ bind_sub V ++ F0) ++ X ~ bind_sub P ++ E). apply H0; auto.
  - eapply typing_tapp; eauto. eapply sub_narrowing; eauto.
  - eapply typing_fold; eauto. eapply sub_narrowing; eauto.
  - eapply typing_unfold; eauto. eapply sub_narrowing; eauto.
  - eapply typing_sub; eauto. eapply sub_narrowing; eauto.
  - eapply typing_proj; eauto.
  - apply typing_rcd_nil; eapply wf_env_narrowing; eauto.
  - apply typing_rcd_cons; auto.
Qed.

Lemma collectLabele_subst_ee_typing : forall E e T x u, typing E e T -> rt_expr e ->
  collectLabele (subst_ee x u e) = collectLabele e.
Proof.
  intros E e T x u H; induction H; intros Hr; try solve [inversion Hr]; auto.
  simpl. rewrite IHtyping2; auto.
Qed.

Lemma typing_through_subst_ee : forall U E F x T e u,
  typing (F ++ x ~ bind_typ U ++ E) e T ->
  typing E u U ->
  typing (F ++ E) (subst_ee x u e) T.
Proof.
  intros U E F x T e u H. remember (F ++ x ~ bind_typ U ++ E) as E'.
  generalize dependent F.
  induction H; intros F0 Eq Hu; subst; simpl.
  - apply typing_nat; eapply wf_env_strengthen_typ; eauto.
  - destruct (x0 == x); subst.
    + assert (T = U). { eapply binds_mid_eq in H0; eauto. inversion H0; auto. }
      subst. apply typing_weaken_head; auto. eapply wf_env_strengthen_typ; eauto.
    + apply typing_var. eapply wf_env_strengthen_typ; eauto.
      analyze_binds H0.
  - pick fresh y and apply typing_abs.
    rewrite subst_ee_open_ee_var; eauto.
    rewrite_env ((y ~ bind_typ V ++ F0) ++ E). apply H0; auto.
  - eapply typing_app; eauto.
  - pick fresh Y and apply typing_tabs.
    rewrite subst_ee_open_te_var; eauto.
    rewrite_env ((Y ~ bind_sub V ++ F0) ++ E). apply H0; auto.
  - eapply typing_tapp; eauto. eapply sub_strengthen_typ; eauto.
  - eapply typing_fold; eauto. eapply sub_strengthen_typ; eauto.
  - eapply typing_unfold; eauto. eapply sub_strengthen_typ; eauto.
  - eapply typing_sub; eauto. eapply sub_strengthen_typ; eauto.
  - eapply typing_proj; eauto.
  - apply typing_rcd_nil; eapply wf_env_strengthen_typ; eauto.
  - apply typing_rcd_cons; auto using rt_expr_subst_ee.
    rewrite (collectLabele_subst_ee_typing _ _ _ x u H0); auto.
Qed.

Lemma typing_through_subst_te : forall Q E F Z e T P,
  typing (F ++ Z ~ bind_sub Q ++ E) e T ->
  sub E P Q ->
  typing (map (subst_tb Z P) F ++ E) (subst_te Z P e) (subst_tt Z P T).
Proof.
  intros Q E F Z e T P H. remember (F ++ Z ~ bind_sub Q ++ E) as E'.
  generalize dependent F.
  intros F0 Eq Hs. subst. revert Hs.
  remember (F0 ++ Z ~ bind_sub Q ++ E) as E'. generalize dependent F0.
  induction H; intros F0 Eq Hs; subst; simpl;
    assert (WP: WF E P) by eauto; assert (TP: type P) by eauto.
  - apply typing_nat; eapply wf_env_subst; eauto.
  - apply typing_var. eapply wf_env_subst; eauto.
    apply binds_app_1 in H0. destruct H0 as [H0|H0].
    + apply binds_app_l. change (bind_typ (subst_tt Z P T)) with (subst_tb Z P (bind_typ T)).
      apply binds_map_2; auto.
    + apply binds_app_1 in H0. destruct H0 as [H0|H0].
      * simpl in H0. destruct H0 as [H0|H0]; inversion H0.
      * apply binds_app_r. rewrite <- subst_tt_fresh; auto.
        assert (wf_env E) by (apply wf_env_tail with (F := F0 ++ Z ~ bind_sub Q); simpl_env; auto).
        apply notin_fv_wf with (E := E). eapply wf_env_binds_typ; eauto.
        eapply fresh_mid_tail; eauto.
  - pick fresh y and apply typing_abs.
    rewrite subst_te_open_ee_var; eauto.
    rewrite_env (map (subst_tb Z P) (y ~ bind_typ V ++ F0) ++ E). apply H0; auto.
  - eapply typing_app; eauto.
  - pick fresh Y and apply typing_tabs.
    rewrite subst_te_open_te_var; eauto. rewrite subst_tt_open_tt_var; eauto.
    rewrite_env (map (subst_tb Z P) (Y ~ bind_sub V ++ F0) ++ E). apply H0; auto.
  - rewrite subst_tt_open_tt; auto. eapply typing_tapp; eauto.
    eapply sub_through_subst_tt; eauto.
  - eapply typing_fold.
    + replace (typ_mu (subst_tt Z P A)) with (subst_tt Z P (typ_mu A)) by auto.
      eapply sub_through_subst_tt; eauto.
    + rewrite <- subst_tt_open_tt; auto.
  - rewrite subst_tt_open_tt; auto. eapply typing_unfold; eauto.
    replace (typ_mu (subst_tt Z P T)) with (subst_tt Z P (typ_mu T)) by auto.
    eapply sub_through_subst_tt; eauto.
  - eapply typing_sub; eauto. eapply sub_through_subst_tt; eauto.
  - eapply typing_proj; eauto. apply Tlookup_subst; auto.
  - apply typing_rcd_nil; eapply wf_env_subst; eauto.
  - apply typing_rcd_cons; auto using rt_type_subst, rt_expr_subst_te.
    rewrite collectLabele_subst_te; auto.
Qed.

(* ------------------------------------------------------------------ *)
(* Part J *)

Lemma typing_inv_abs : forall E S1 e1 T, typing E (exp_abs S1 e1) T ->
  forall U1 U2, sub E T (typ_arrow U1 U2) ->
  sub E U1 S1 /\ exists S2 L, (forall x, x `notin` L -> typing (x ~ bind_typ S1 ++ E) (open_ee e1 x) S2)
     /\ sub E S2 U2.
Proof.
  intros E S1 e1 T H. remember (exp_abs S1 e1) as e. revert S1 e1 Heqe.
  induction H; intros S0 e0 Eq U1 U2 Hs; inversion Eq; subst.
  - inversion Hs; subst; [|inversion H3]. split; auto. exists T1, L. auto.
  - eapply IHtyping; eauto. eapply sub_transitivity; eauto.
Qed.

Lemma typing_inv_tabs : forall E S1 e1 T, typing E (exp_tabs S1 e1) T ->
  forall U1 U2, sub E T (typ_all U1 U2) ->
  sub E U1 S1 /\ sub E S1 U1 /\
  exists S2 L, (forall X, X `notin` L -> typing (X ~ bind_sub S1 ++ E) (open_te e1 X) (open_tt S2 X))
     /\ (forall X, X `notin` L -> sub (X ~ bind_sub U1 ++ E) (open_tt S2 X) (open_tt U2 X)).
Proof.
  intros E S1 e1 T H. remember (exp_tabs S1 e1) as e. revert S1 e1 Heqe.
  induction H; intros S0 e0 Eq U1 U2 Hs; inversion Eq; subst.
  - inversion Hs; subst; [|inversion H3]. split; auto. split; auto.
    exists T1, (L `union` L0). split; intros; auto.
  - eapply IHtyping; eauto. eapply sub_transitivity; eauto.
Qed.

Lemma typing_inv_fold : forall E T v U, typing E (exp_fold T v) U ->
  exists A, sub E (typ_mu A) T /\ typing E v (open_tt A T) /\ sub E T U.
Proof.
  intros E T v U H. remember (exp_fold T v) as e. revert T v Heqe.
  induction H; intros T0 v0 Eq; inversion Eq; subst.
  - exists A. repeat split; auto. apply sub_refl; eauto.
  - destruct (IHtyping T0 v0 eq_refl) as [A [? [? ?]]].
    exists A. repeat split; auto. eapply sub_transitivity; eauto.
Qed.

Lemma typing_inv_unfold : forall E S e R, typing E (exp_unfold S e) R ->
  exists B, typing E e S /\ sub E S (typ_mu B) /\ sub E (open_tt B S) R.
Proof.
  intros E S e R H. remember (exp_unfold S e) as e'. revert S e Heqe'.
  induction H; intros S0 e0 Eq; inversion Eq; subst.
  - exists T. repeat split; auto. apply sub_refl; eauto.
    apply WF_open_mu; eauto.
  - destruct (IHtyping S0 e0 eq_refl) as [B [? [? ?]]].
    exists B. repeat split; auto. eapply sub_transitivity; eauto.
Qed.

Lemma typing_rcd_lookup : forall E e T, typing E e T -> rt_expr e ->
  forall i Ti, Tlookup i T = Some Ti -> exists vi, tlookup i e = Some vi /\ typing E vi Ti.
Proof.
  intros E e T H; induction H; intros Hr i0 Ti0 Hl; try solve [inversion Hr].
  - destruct (typing_rcd_labels _ _ _ H Hr) as [Ht | [Hrt Hls]].
    + subst. apply sub_top_inv in H0. subst. discriminate.
    + inversion H0; subst; try discriminate; try rtbad'.
      * assert (Hin: i0 `in` collectLabel S) by (apply Tlookup_In_rev in Hl; fsetdec).
        destruct (Tlookup_In _ _ Hin) as [Si HSi].
        destruct (IHtyping Hr i0 Si HSi) as [vi [Hv Hvt]].
        exists vi. split; auto. eapply typing_sub; eauto.
  - discriminate.
  - simpl in Hl |- *. destruct (i == i0); subst.
    + inversion Hl; subst. eauto.
    + eauto.
Qed.

Lemma sub_from_mu : forall E A T, sub E (typ_mu A) T -> T = typ_top \/ exists B, T = typ_mu B.
Proof. intros. inversion H; subst; eauto. inversion H1. Qed.

Lemma sub_top_mu : forall E B, sub E typ_top (typ_mu B) -> False.
Proof. intros. apply sub_top_inv in H. discriminate. Qed.

Lemma step_rcd_labels : forall E e T, typing E e T -> forall e', step e e' -> rt_expr e ->
  collectLabele e' = collectLabele e /\ rt_expr e'.
Proof.
  intros E e T H; induction H; intros e' Hs Hr; try solve [inversion Hr]; eauto.
  all: inversion Hs; subst; simpl; auto.
  destruct (IHtyping2 _ H9 H2) as [Hx Hy]; rewrite Hx; auto.
Qed.

Lemma value_rt_lookup : forall e i vi, tlookup i e = Some vi -> rt_expr e.
Proof. intros. destruct e; simpl in H; try discriminate. constructor. Qed.

Lemma preservation_aux : forall E e T, typing E e T -> E = nil ->
  forall e', step e e' -> typing E e' T.
Proof.
  intros E e T H; induction H; intros Heq e' Hs; subst.
  - (* nat *) inversion Hs.
  - (* var *) inversion Hs.
  - (* abs *) inversion Hs.
  - (* app *)
    inversion Hs; subst.
    + (* beta *)
      destruct (typing_inv_abs _ _ _ _ H _ _ (sub_refl _ _ (typing_wf_env _ _ _ H) (typing_WF _ _ _ H)))
        as [HU [S2 [L [Hb Hs2]]]].
      pick fresh x. rewrite (subst_ee_intro x); auto.
      apply typing_sub with (S := S2); [| exact Hs2].
      rewrite_env (nil ++ (nil:env)). apply typing_through_subst_ee with (U := T).
      * simpl_env. apply Hb. auto.
      * eapply typing_sub; eauto.
    + eapply typing_app; eauto.
    + eapply typing_app; eauto.
  - (* tabs *) inversion Hs.
  - (* tapp *)
    inversion Hs; subst.
    + eapply typing_tapp; eauto.
    + destruct (typing_inv_tabs _ _ _ _ H _ _ (sub_refl _ _ (typing_wf_env _ _ _ H) (typing_WF _ _ _ H)))
        as [H1 [H2 [S2 [L [Hb Hs2]]]]].
      pick fresh X. rewrite (subst_te_intro X); auto. rewrite (subst_tt_intro X T2); auto.
      rewrite_env (map (subst_tb X T) nil ++ (nil:env)).
      apply typing_through_subst_te with (Q := T1); auto.
      simpl_env. apply typing_sub with (S := open_tt S2 X).
      * rewrite_env (nil ++ X ~ bind_sub T1 ++ (nil:env)).
        apply typing_narrowing with (Q := T0); auto.
        simpl_env. apply Hb; auto.
      * rewrite_env (X ~ bind_sub T1 ++ (nil:env)). apply Hs2; auto.
  - (* fold *)
    inversion Hs; subst. eapply typing_fold; eauto.
  - (* unfold *)
    inversion Hs; subst.
    + destruct (typing_inv_fold _ _ _ _ H) as [A0 [HA0 [Hv HT]]].
      destruct (sub_from_mu _ _ _ HA0) as [?|[A' ?]]; subst.
      * apply sub_top_inv in HT. subst. exfalso. eapply sub_top_mu; eauto.
      * destruct (sub_from_mu _ _ _ HT) as [?|[B' ?]]; subst.
        -- exfalso. eapply sub_top_mu; eauto.
        -- apply typing_sub with (S := open_tt A0 (typ_mu A')); auto.
           apply sub_unfold_gen; auto.
    + eapply typing_unfold; eauto.
  - (* sub *)
    eapply typing_sub; eauto.
  - (* proj *)
    inversion Hs; subst.
    + match goal with Ht: tlookup _ _ = Some _ |- _ =>
        destruct (typing_rcd_lookup _ _ _ H (value_rt_lookup _ _ _ Ht) _ _ H0) as [vi' [Hl Hv]];
        rewrite Ht in Hl; inversion Hl; subst; auto
      end.
    + eapply typing_proj; eauto.
  - (* rcd_nil *) inversion Hs.
  - (* rcd_cons *)
    inversion Hs; subst.
    + apply typing_rcd_cons; auto.
    + match goal with Hst: step e2 _ |- _ =>
        destruct (step_rcd_labels _ _ _ H0 _ Hst H2) as [Hl Hr];
        apply typing_rcd_cons; auto; rewrite Hl; auto
      end.
Qed.

Set Implicit Arguments.

Theorem preservation : forall e e' T,
    typing nil e T ->
    step e e' ->
    typing nil e' T.
Proof.
  intros e e' T Ht Hs. eapply preservation_aux; eauto.
Qed.
