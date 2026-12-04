Require Import Coq.Program.Equality.

Require Import Program.Tactics.

Require Import Metalib.Metatheory.

Require Import List.

Require Import uni.notations.

Require Import uni.algo_worklist.def_extra.

Open Scope aworklist_scope.

Open Scope dworklist_scope.
Require Import Coq.Relations.Relation_Operators.
Require Import Lia.
Require Import Stdlib.Wellfounded.Transitive_Closure.
Require Import Stdlib.Wellfounded.Inverse_Image.
Require Import Stdlib.Relations.Relation_Operators.
Require Import Coq.Sorting.Permutation.
Require Import Coq.micromega.Lia.
(* ======== module Common ======== *)

(* ===== COMMON DEFINITIONS (shared by all modules) ===== *)

(* all atoms (type variables, expression variables, binder names) occurring in a syntactic object *)
Fixpoint atoms_exp (e:exp) : atoms :=
  match e with
  | exp_unit => {}
  | exp_var_b _ => {}
  | exp_var_f x => {{x}}
  | exp_abs e1 => atoms_exp e1
  | exp_app e1 e2 => atoms_exp e1 \u atoms_exp e2
  | exp_tabs e1 => atoms_exp e1
  | exp_tapp e1 A => atoms_exp e1 \u ftvar_in_typ A
  | exp_anno e1 A => atoms_exp e1 \u ftvar_in_typ A
  end.

Fixpoint atoms_conts (cs:conts) : atoms :=
  match cs with
  | conts_infabs cd => atoms_contd cd
  | conts_inftapp A cs1 => ftvar_in_typ A \u atoms_conts cs1
  | conts_inftappunion A1 A2 cs1 => ftvar_in_typ A1 \u ftvar_in_typ A2 \u atoms_conts cs1
  | conts_unioninftapp A2 cs1 => ftvar_in_typ A2 \u atoms_conts cs1
  | conts_sub A => ftvar_in_typ A
  end
with atoms_contd (cd:contd) : atoms :=
  match cd with
  | contd_infabsunion A cd1 => ftvar_in_typ A \u atoms_contd cd1
  | contd_infapp e cs => atoms_exp e \u atoms_conts cs
  | contd_unioninfabs A B cd1 => ftvar_in_typ A \u ftvar_in_typ B \u atoms_contd cd1
  end.

Definition atoms_work (w:work) : atoms :=
  match w with
  | work_infer e cs => atoms_exp e \u atoms_conts cs
  | work_check e A => atoms_exp e \u ftvar_in_typ A
  | work_infabs A cd => ftvar_in_typ A \u atoms_contd cd
  | work_infabsunion A1 B1 A2 cd => ftvar_in_typ A1 \u ftvar_in_typ B1 \u ftvar_in_typ A2 \u atoms_contd cd
  | work_infapp A B e cs => ftvar_in_typ A \u ftvar_in_typ B \u atoms_exp e \u atoms_conts cs
  | work_inftapp A1 A2 cs => ftvar_in_typ A1 \u ftvar_in_typ A2 \u atoms_conts cs
  | work_sub A1 A2 => ftvar_in_typ A1 \u ftvar_in_typ A2
  | work_inftappunion A1 A2 B cs => ftvar_in_typ A1 \u ftvar_in_typ A2 \u ftvar_in_typ B \u atoms_conts cs
  | work_unioninftapp A1 A2 cs => ftvar_in_typ A1 \u ftvar_in_typ A2 \u atoms_conts cs
  | work_unioninfabs A1 B1 A2 B2 cd => ftvar_in_typ A1 \u ftvar_in_typ B1 \u ftvar_in_typ A2 \u ftvar_in_typ B2 \u atoms_contd cd
  | work_applys cs A => atoms_conts cs \u ftvar_in_typ A
  | work_applyd cd A B => atoms_contd cd \u ftvar_in_typ A \u ftvar_in_typ B
  end.

Definition atoms_abind (b:abind) : atoms :=
  match b with
  | abind_var_typ A => ftvar_in_typ A
  | _ => {}
  end.

Fixpoint atoms_awl (Γ:aworklist) : atoms :=
  match Γ with
  | aworklist_empty => {}
  | aworklist_cons_var Γ' X b => {{X}} \u atoms_abind b \u atoms_awl Γ'
  | aworklist_cons_work Γ' w => atoms_work w \u atoms_awl Γ'
  end.

(* ===== premises of the substitution-based cofinite rules, as predicates on the two fresh names ===== *)

Definition prem_sub_arrow1 (Γ:aworklist) (X:typvar) (A1 A2:typ) (X1 X2:typvar) : Prop :=
  forall Γ1 Γ2,
    aworklist_subst (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty) (work_sub (typ_var_f X) (typ_arrow A1 A2))) X (typ_arrow (typ_var_f X1) (typ_var_f X2)) Γ1 Γ2 ->
    a_wl_red (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X Γ2) Γ1).

Definition prem_sub_arrow2 (Γ:aworklist) (X:typvar) (A1 A2:typ) (X1 X2:typvar) : Prop :=
  forall Γ1 Γ2,
    aworklist_subst (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty) (work_sub (typ_arrow A1 A2) (typ_var_f X))) X (typ_arrow (typ_var_f X1) (typ_var_f X2)) Γ1 Γ2 ->
    a_wl_red (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X Γ2) Γ1).

Definition prem_chk_absetvar (Γ:aworklist) (X:typvar) (e:exp) (x:expvar) (X1 X2:typvar) : Prop :=
  forall Γ1 Γ2,
    aworklist_subst (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty) x (abind_var_typ (typ_var_f X1))) (work_check (open_exp_wrt_exp e (exp_var_f x)) (typ_var_f X2))) X (typ_arrow (typ_var_f X1) (typ_var_f X2)) Γ1 Γ2 ->
    a_wl_red (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X Γ2) Γ1).

Definition prem_infabs_etvar (Γ:aworklist) (X:typvar) (cd:contd) (X1 X2:typvar) : Prop :=
  forall Γ1 Γ2,
    aworklist_subst (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty) (work_infabs (typ_arrow (typ_var_f X1) (typ_var_f X2)) cd)) X (typ_arrow (typ_var_f X1) (typ_var_f X2)) Γ1 Γ2 ->
    a_wl_red (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X Γ2) Γ1).

Notation cwk := aworklist_cons_work.
Notation cvr := aworklist_cons_var.

(* ======== module Swap ======== *)

(* ===== Module S (prefix sw_): equivariance of a_wl_red under atom swaps ===== *)

Definition sw_sa (x y z : atom) : atom :=
  if eq_var z x then y else if eq_var z y then x else z.

Ltac sw_dest :=
  repeat (match goal with
          | |- context [eq_var ?a ?b] => destruct (eq_var a b)
          | H : context [eq_var ?a ?b] |- _ => destruct (eq_var a b)
          end); subst; try congruence; auto.

Lemma sw_sa_invol : forall x y z, sw_sa x y (sw_sa x y z) = z.
Proof. intros; unfold sw_sa; sw_dest. Qed.

Lemma sw_sa_inj : forall x y z w, sw_sa x y z = sw_sa x y w -> z = w.
Proof. intros. rewrite <- (sw_sa_invol x y z), H, sw_sa_invol. reflexivity. Qed.

Lemma sw_sa_l : forall x y, sw_sa x y x = y.
Proof. intros; unfold sw_sa; sw_dest. Qed.

Lemma sw_sa_r : forall x y, sw_sa x y y = x.
Proof. intros; unfold sw_sa; sw_dest. Qed.

Lemma sw_sa_n : forall x y z, z <> x -> z <> y -> sw_sa x y z = z.
Proof. intros; unfold sw_sa; sw_dest. Qed.

Lemma sw_sa_same : forall x z, sw_sa x x z = z.
Proof. intros; unfold sw_sa; sw_dest. Qed.

Lemma sw_sa_comm : forall x y z, sw_sa x y z = sw_sa y x z.
Proof. intros; unfold sw_sa; sw_dest. Qed.

(* ---------- types ---------- *)

Fixpoint sw_typ (x y : atom) (A : typ) : typ :=
  match A with
  | typ_var_f X => typ_var_f (sw_sa x y X)
  | typ_arrow A1 A2 => typ_arrow (sw_typ x y A1) (sw_typ x y A2)
  | typ_all A1 => typ_all (sw_typ x y A1)
  | typ_union A1 A2 => typ_union (sw_typ x y A1) (sw_typ x y A2)
  | typ_intersection A1 A2 => typ_intersection (sw_typ x y A1) (sw_typ x y A2)
  | _ => A
  end.

Lemma sw_typ_invol : forall x y A, sw_typ x y (sw_typ x y A) = A.
Proof. induction A; simpl; try rewrite sw_sa_invol; congruence. Qed.

Lemma sw_typ_open_rec : forall x y A B k,
  sw_typ x y (open_typ_wrt_typ_rec k A B) = open_typ_wrt_typ_rec k (sw_typ x y A) (sw_typ x y B).
Proof.
  intros x y A B; induction B; intros k; simpl; try congruence.
  destruct (lt_eq_lt_dec n k) as [[|]|]; simpl; auto.
Qed.

Lemma sw_typ_open : forall x y A B,
  sw_typ x y (open_typ_wrt_typ A B) = open_typ_wrt_typ (sw_typ x y A) (sw_typ x y B).
Proof. intros; unfold open_typ_wrt_typ; apply sw_typ_open_rec. Qed.

Lemma sw_typ_open_var : forall x y A X,
  sw_typ x y (open_typ_wrt_typ A (typ_var_f X)) = open_typ_wrt_typ (sw_typ x y A) (typ_var_f (sw_sa x y X)).
Proof. intros; rewrite sw_typ_open; reflexivity. Qed.

Lemma sw_if_refl : forall (T:Type) (z:atom) (a b:T), (if eq_var z z then a else b) = a.
Proof. intros; destruct (eq_var z z); [reflexivity | congruence]. Qed.

Lemma sw_if_neq : forall (T:Type) (z w:atom) (a b:T), z <> w -> (if eq_var z w then a else b) = b.
Proof. intros; destruct (eq_var z w); [congruence | reflexivity]. Qed.

Lemma sw_typ_subst : forall x y A X B,
  sw_typ x y (subst_typ_in_typ A X B) = subst_typ_in_typ (sw_typ x y A) (sw_sa x y X) (sw_typ x y B).
Proof.
  intros x y A X B; induction B; simpl; try congruence.
  destruct (eq_var X0 X) as [e|n].
  - subst. rewrite !sw_if_refl. reflexivity.
  - cbv beta iota. rewrite sw_if_neq; [reflexivity|].
    intro e; apply n; apply (sw_sa_inj x y); assumption.
Qed.

Lemma sw_ftvar : forall x y A z,
  z `in` ftvar_in_typ (sw_typ x y A) <-> sw_sa x y z `in` ftvar_in_typ A.
Proof.
  intros x y A z; induction A; simpl; try (split; intros; fsetdec);
    try (rewrite !AtomSetFacts.union_iff, IHA1, IHA2; tauto); try exact IHA.
  rewrite !AtomSetFacts.singleton_iff.
  split; intro H; subst; rewrite sw_sa_invol; reflexivity.
Qed.

Lemma sw_ftvar' : forall x y A z,
  sw_sa x y z `in` ftvar_in_typ (sw_typ x y A) <-> z `in` ftvar_in_typ A.
Proof. intros; rewrite sw_ftvar, sw_sa_invol; tauto. Qed.

Lemma sw_typ_fix : forall x y A,
  x `notin` ftvar_in_typ A -> y `notin` ftvar_in_typ A -> sw_typ x y A = A.
Proof.
  intros x y A; induction A; simpl; intros Hx Hy; try reflexivity;
    try (rewrite sw_sa_n; [reflexivity | fsetdec | fsetdec]);
    try (f_equal; [apply IHA1 | apply IHA2]; fsetdec);
    try (f_equal; apply IHA; fsetdec).
Qed.

Lemma sw_typ_same : forall x A, sw_typ x x A = A.
Proof. induction A; simpl; try rewrite sw_sa_same; congruence. Qed.

Lemma sw_typ_comm : forall x y A, sw_typ x y A = sw_typ y x A.
Proof. induction A; simpl; try rewrite sw_sa_comm; congruence. Qed.

(* ---------- expressions ---------- *)

Fixpoint sw_exp (x y : atom) (e : exp) : exp :=
  match e with
  | exp_unit => exp_unit
  | exp_var_b n => exp_var_b n
  | exp_var_f z => exp_var_f (sw_sa x y z)
  | exp_abs e1 => exp_abs (sw_exp x y e1)
  | exp_app e1 e2 => exp_app (sw_exp x y e1) (sw_exp x y e2)
  | exp_tabs e1 => exp_tabs (sw_exp x y e1)
  | exp_tapp e1 A => exp_tapp (sw_exp x y e1) (sw_typ x y A)
  | exp_anno e1 A => exp_anno (sw_exp x y e1) (sw_typ x y A)
  end.

Lemma sw_exp_invol : forall x y e, sw_exp x y (sw_exp x y e) = e.
Proof. intros x y e; induction e; simpl; try rewrite sw_typ_invol; try rewrite sw_sa_invol; congruence. Qed.

Lemma sw_exp_open_exp_rec : forall x y e1 e k,
  sw_exp x y (open_exp_wrt_exp_rec k e1 e) = open_exp_wrt_exp_rec k (sw_exp x y e1) (sw_exp x y e).
Proof.
  intros x y e1 e; induction e; intros k; simpl; try congruence.
  destruct (lt_eq_lt_dec n k) as [[|]|]; simpl; auto.
Qed.

Lemma sw_exp_open_exp : forall x y e1 e,
  sw_exp x y (open_exp_wrt_exp e e1) = open_exp_wrt_exp (sw_exp x y e) (sw_exp x y e1).
Proof. intros; unfold open_exp_wrt_exp; apply sw_exp_open_exp_rec. Qed.

Lemma sw_exp_open_exp_var : forall x y e z,
  sw_exp x y (open_exp_wrt_exp e (exp_var_f z)) = open_exp_wrt_exp (sw_exp x y e) (exp_var_f (sw_sa x y z)).
Proof. intros; rewrite sw_exp_open_exp; reflexivity. Qed.

Lemma sw_exp_open_typ_rec : forall x y A e k,
  sw_exp x y (open_exp_wrt_typ_rec k A e) = open_exp_wrt_typ_rec k (sw_typ x y A) (sw_exp x y e).
Proof.
  intros x y A e; induction e; intros k; simpl; try rewrite sw_typ_open_rec; try congruence.
Qed.

Lemma sw_exp_open_typ : forall x y A e,
  sw_exp x y (open_exp_wrt_typ e A) = open_exp_wrt_typ (sw_exp x y e) (sw_typ x y A).
Proof. intros; unfold open_exp_wrt_typ; apply sw_exp_open_typ_rec. Qed.

Lemma sw_exp_open_typ_var : forall x y e z,
  sw_exp x y (open_exp_wrt_typ e (typ_var_f z)) = open_exp_wrt_typ (sw_exp x y e) (typ_var_f (sw_sa x y z)).
Proof. intros; rewrite sw_exp_open_typ; reflexivity. Qed.

Lemma sw_exp_subst : forall x y A X e,
  sw_exp x y (subst_typ_in_exp A X e) = subst_typ_in_exp (sw_typ x y A) (sw_sa x y X) (sw_exp x y e).
Proof. intros x y A X e; induction e; simpl; try rewrite sw_typ_subst; congruence. Qed.

Lemma sw_exp_fix : forall x y e,
  x `notin` atoms_exp e -> y `notin` atoms_exp e -> sw_exp x y e = e.
Proof.
  intros x y e; induction e; simpl; intros Hx Hy; try reflexivity;
    try (rewrite sw_sa_n; [reflexivity | fsetdec | fsetdec]);
    try (f_equal; [apply IHe1 | apply IHe2]; fsetdec);
    try (f_equal; [apply IHe | apply sw_typ_fix]; fsetdec);
    try (f_equal; apply IHe; fsetdec).
Qed.

(* ---------- continuations ---------- *)

Fixpoint sw_conts (x y : atom) (cs : conts) : conts :=
  match cs with
  | conts_infabs cd => conts_infabs (sw_contd x y cd)
  | conts_inftapp A cs1 => conts_inftapp (sw_typ x y A) (sw_conts x y cs1)
  | conts_inftappunion A1 A2 cs1 => conts_inftappunion (sw_typ x y A1) (sw_typ x y A2) (sw_conts x y cs1)
  | conts_unioninftapp A2 cs1 => conts_unioninftapp (sw_typ x y A2) (sw_conts x y cs1)
  | conts_sub A => conts_sub (sw_typ x y A)
  end
with sw_contd (x y : atom) (cd : contd) : contd :=
  match cd with
  | contd_infabsunion A cd1 => contd_infabsunion (sw_typ x y A) (sw_contd x y cd1)
  | contd_infapp e cs => contd_infapp (sw_exp x y e) (sw_conts x y cs)
  | contd_unioninfabs A B cd1 => contd_unioninfabs (sw_typ x y A) (sw_typ x y B) (sw_contd x y cd1)
  end.

Fixpoint sw_conts_invol x y cs : sw_conts x y (sw_conts x y cs) = cs
with sw_contd_invol x y cd : sw_contd x y (sw_contd x y cd) = cd.
Proof.
  - destruct cs; simpl; try rewrite !sw_typ_invol; try rewrite sw_conts_invol; try rewrite sw_contd_invol; reflexivity.
  - destruct cd; simpl; try rewrite !sw_typ_invol; try rewrite sw_exp_invol; try rewrite sw_conts_invol;
      try rewrite sw_contd_invol; reflexivity.
Qed.

Fixpoint sw_conts_subst x y A X cs : sw_conts x y (subst_typ_in_conts A X cs) = subst_typ_in_conts (sw_typ x y A) (sw_sa x y X) (sw_conts x y cs)
with sw_contd_subst x y A X cd : sw_contd x y (subst_typ_in_contd A X cd) = subst_typ_in_contd (sw_typ x y A) (sw_sa x y X) (sw_contd x y cd).
Proof.
  - destruct cs; simpl; try rewrite !sw_typ_subst; try rewrite sw_conts_subst; try rewrite sw_contd_subst; reflexivity.
  - destruct cd; simpl; try rewrite !sw_typ_subst; try rewrite sw_exp_subst; try rewrite sw_conts_subst;
      try rewrite sw_contd_subst; reflexivity.
Qed.

Fixpoint sw_conts_fix x y cs : x `notin` atoms_conts cs -> y `notin` atoms_conts cs -> sw_conts x y cs = cs
with sw_contd_fix x y cd : x `notin` atoms_contd cd -> y `notin` atoms_contd cd -> sw_contd x y cd = cd.
Proof.
  - destruct cs; simpl; intros Hx Hy; f_equal;
      first [apply sw_typ_fix | apply sw_exp_fix | apply sw_conts_fix | apply sw_contd_fix]; fsetdec.
  - destruct cd; simpl; intros Hx Hy; f_equal;
      first [apply sw_typ_fix | apply sw_exp_fix | apply sw_conts_fix | apply sw_contd_fix]; fsetdec.
Qed.

(* ---------- work items, bindings, worklists, environments ---------- *)

Definition sw_work (x y : atom) (w : work) : work :=
  match w with
  | work_infer e cs => work_infer (sw_exp x y e) (sw_conts x y cs)
  | work_check e A => work_check (sw_exp x y e) (sw_typ x y A)
  | work_infabs A cd => work_infabs (sw_typ x y A) (sw_contd x y cd)
  | work_infabsunion A1 B1 A2 cd => work_infabsunion (sw_typ x y A1) (sw_typ x y B1) (sw_typ x y A2) (sw_contd x y cd)
  | work_infapp A B e cs => work_infapp (sw_typ x y A) (sw_typ x y B) (sw_exp x y e) (sw_conts x y cs)
  | work_inftapp A1 A2 cs => work_inftapp (sw_typ x y A1) (sw_typ x y A2) (sw_conts x y cs)
  | work_sub A1 A2 => work_sub (sw_typ x y A1) (sw_typ x y A2)
  | work_inftappunion A1 A2 B cs => work_inftappunion (sw_typ x y A1) (sw_typ x y A2) (sw_typ x y B) (sw_conts x y cs)
  | work_unioninftapp A1 A2 cs => work_unioninftapp (sw_typ x y A1) (sw_typ x y A2) (sw_conts x y cs)
  | work_unioninfabs A1 B1 A2 B2 cd => work_unioninfabs (sw_typ x y A1) (sw_typ x y B1) (sw_typ x y A2) (sw_typ x y B2) (sw_contd x y cd)
  | work_applys cs A => work_applys (sw_conts x y cs) (sw_typ x y A)
  | work_applyd cd A B => work_applyd (sw_contd x y cd) (sw_typ x y A) (sw_typ x y B)
  end.

Definition sw_abind (x y : atom) (b : abind) : abind :=
  match b with
  | abind_var_typ A => abind_var_typ (sw_typ x y A)
  | _ => b
  end.

Fixpoint sw_awl (x y : atom) (Γ : aworklist) : aworklist :=
  match Γ with
  | aworklist_empty => aworklist_empty
  | aworklist_cons_var Γ' X b => aworklist_cons_var (sw_awl x y Γ') (sw_sa x y X) (sw_abind x y b)
  | aworklist_cons_work Γ' w => aworklist_cons_work (sw_awl x y Γ') (sw_work x y w)
  end.

Definition sw_aenv (x y : atom) (E : aenv) : aenv :=
  List.map (fun p => (sw_sa x y (fst p), sw_abind x y (snd p))) E.

Lemma sw_work_invol : forall x y w, sw_work x y (sw_work x y w) = w.
Proof.
  intros; destruct w; simpl; rewrite ?sw_typ_invol, ?sw_exp_invol, ?sw_conts_invol, ?sw_contd_invol; reflexivity.
Qed.

Lemma sw_abind_invol : forall x y b, sw_abind x y (sw_abind x y b) = b.
Proof. intros; destruct b; simpl; rewrite ?sw_typ_invol; reflexivity. Qed.

Lemma sw_awl_invol : forall x y Γ, sw_awl x y (sw_awl x y Γ) = Γ.
Proof.
  intros x y Γ; induction Γ; simpl; rewrite ?sw_work_invol, ?sw_abind_invol, ?sw_sa_invol, ?IHΓ; reflexivity.
Qed.

Lemma sw_work_subst : forall x y A X w,
  sw_work x y (subst_typ_in_work A X w) = subst_typ_in_work (sw_typ x y A) (sw_sa x y X) (sw_work x y w).
Proof.
  intros; destruct w; simpl; rewrite ?sw_typ_subst, ?sw_exp_subst, ?sw_conts_subst, ?sw_contd_subst; reflexivity.
Qed.

Lemma sw_abind_subst : forall x y A X b,
  sw_abind x y (subst_typ_in_abind A X b) = subst_typ_in_abind (sw_typ x y A) (sw_sa x y X) (sw_abind x y b).
Proof. intros; destruct b; simpl; rewrite ?sw_typ_subst; reflexivity. Qed.

Lemma sw_awl_subst : forall x y A X Γ,
  sw_awl x y (subst_typ_in_aworklist A X Γ) = subst_typ_in_aworklist (sw_typ x y A) (sw_sa x y X) (sw_awl x y Γ).
Proof.
  intros x y A X Γ; induction Γ; simpl; rewrite ?sw_work_subst, ?sw_abind_subst, ?IHΓ; reflexivity.
Qed.

Lemma sw_awl_app : forall x y Γ1 Γ2,
  sw_awl x y (awl_app Γ1 Γ2) = awl_app (sw_awl x y Γ1) (sw_awl x y Γ2).
Proof. intros x y Γ1 Γ2; induction Γ1; simpl; rewrite ?IHΓ1; reflexivity. Qed.

Lemma sw_awl_to_aenv : forall x y Γ,
  sw_aenv x y (awl_to_aenv Γ) = awl_to_aenv (sw_awl x y Γ).
Proof.
  intros x y Γ; unfold sw_aenv; induction Γ; simpl in *; [reflexivity | f_equal; assumption | assumption].
Qed.

Lemma sw_work_fix : forall x y w,
  x `notin` atoms_work w -> y `notin` atoms_work w -> sw_work x y w = w.
Proof.
  intros x y w; destruct w; simpl; intros Hx Hy; f_equal;
    first [apply sw_typ_fix | apply sw_exp_fix | apply sw_conts_fix | apply sw_contd_fix]; fsetdec.
Qed.

Lemma sw_abind_fix : forall x y b,
  x `notin` atoms_abind b -> y `notin` atoms_abind b -> sw_abind x y b = b.
Proof. intros x y b; destruct b; simpl; intros Hx Hy; try reflexivity; f_equal; apply sw_typ_fix; fsetdec. Qed.

Lemma sw_awl_fix : forall x y Γ,
  x `notin` atoms_awl Γ -> y `notin` atoms_awl Γ -> sw_awl x y Γ = Γ.
Proof.
  intros x y Γ; induction Γ; simpl; intros Hx Hy; try reflexivity.
  - rewrite sw_sa_n by fsetdec. rewrite IHΓ by fsetdec. rewrite sw_abind_fix by fsetdec. reflexivity.
  - rewrite IHΓ by fsetdec. rewrite sw_work_fix by fsetdec. reflexivity.
Qed.

Lemma sw_binds : forall x y X b E,
  binds X b E -> binds (sw_sa x y X) (sw_abind x y b) (sw_aenv x y E).
Proof.
  intros x y X b E; unfold binds, sw_aenv; intro H.
  apply (in_map (fun p => (sw_sa x y (fst p), sw_abind x y (snd p)))) in H. exact H.
Qed.

Lemma sw_lc_typ : forall x y A, lc_typ A -> lc_typ (sw_typ x y A).
Proof.
  intros x y A H; induction H; simpl; try constructor; auto.
  intros X. specialize (H0 (sw_sa x y X)). rewrite sw_typ_open_var, sw_sa_invol in H0. exact H0.
Qed.

Lemma sw_a_mono_typ : forall x y E A, a_mono_typ E A -> a_mono_typ (sw_aenv x y E) (sw_typ x y A).
Proof.
  intros x y E A H; induction H; simpl; constructor; auto; apply (sw_binds x y) in H; exact H.
Qed.

Lemma sw_a_wneq_all : forall x y E A, a_wneq_all E A -> a_wneq_all (sw_aenv x y E) (sw_typ x y A).
Proof.
  intros x y E A H; induction H; simpl; try constructor; auto using sw_lc_typ;
    apply (sw_binds x y) in H; exact H.
Qed.

Lemma sw_apply_conts : forall x y cs A w,
  apply_conts cs A w -> apply_conts (sw_conts x y cs) (sw_typ x y A) (sw_work x y w).
Proof. intros x y cs A w H; destruct H; simpl; constructor. Qed.

Lemma sw_apply_contd : forall x y cd A B w,
  apply_contd cd A B w -> apply_contd (sw_contd x y cd) (sw_typ x y A) (sw_typ x y B) (sw_work x y w).
Proof. intros x y cd A B w H; destruct H; simpl; constructor. Qed.

(* ---------- equivariance of aworklist_subst ---------- *)

Lemma sw_aworklist_subst : forall x y Γ X A Γ1 Γ2,
  aworklist_subst Γ X A Γ1 Γ2 ->
  aworklist_subst (sw_awl x y Γ) (sw_sa x y X) (sw_typ x y A) (sw_awl x y Γ1) (sw_awl x y Γ2).
Proof.
  intros x y Γ X A Γ1 Γ2 H; induction H; simpl;
    try (constructor; assumption).
  - constructor; try assumption.
    + intro Heq; apply H0; apply (sw_sa_inj x y); exact Heq.
    + intro Hin; apply H1; apply (proj1 (sw_ftvar' x y A Y)); exact Hin.
  - constructor; try assumption.
    + intro Heq; apply H0; apply (sw_sa_inj x y); exact Heq.
    + intro Hin; apply H1; apply (proj1 (sw_ftvar' x y A Y)); exact Hin.
  - constructor; try assumption.
    + intro Heq; apply H0; apply (sw_sa_inj x y); exact Heq.
    + intro Hin; apply H1; apply (proj1 (sw_ftvar' x y A Y)); exact Hin.
  - rewrite sw_awl_app in IHaworklist_subst. simpl in IHaworklist_subst.
    rewrite sw_awl_app. simpl.
    constructor; try assumption.
    + intro Heq; apply H0; apply (sw_sa_inj x y); exact Heq.
    + apply (proj2 (sw_ftvar' x y A Y)); exact H1.
Qed.

(* ---------- main lemma ---------- *)

Lemma sw_sa_fresh : forall x y X, X `notin` {{x}} \u {{y}} -> sw_sa x y X = X.
Proof. intros; apply sw_sa_n; fsetdec. Qed.

Ltac sw_simp :=
  repeat (first
    [ progress cbn [sw_awl sw_work sw_typ sw_exp sw_conts sw_contd sw_abind]
    | progress rewrite ?sw_typ_open, ?sw_exp_open_exp, ?sw_exp_open_typ, ?sw_awl_app, ?sw_awl_subst ]).

Ltac sw_simp_in H :=
  repeat (first
    [ progress cbn [sw_awl sw_work sw_typ sw_exp sw_conts sw_contd sw_abind] in H
    | progress rewrite ?sw_typ_open, ?sw_exp_open_exp, ?sw_exp_open_typ, ?sw_awl_app, ?sw_awl_subst in H ]).

Ltac sw_inv_in H :=
  rewrite ?sw_awl_invol, ?sw_typ_invol, ?sw_sa_invol, ?sw_exp_invol, ?sw_work_invol, ?sw_conts_invol, ?sw_contd_invol in H.

Create HintDb sw_db.
Global Hint Constructors a_wl_red : sw_db.

Lemma sw_red : forall x y Γ, a_wl_red Γ -> a_wl_red (sw_awl x y Γ).
Proof.
  intros x y Γ H.
  induction H as
    [ (* 1 empty *)
    | Γ X b H IH (* gc_var *)
    | | | | | | (* 3-7 *)
      L Γ B1 A1 Hw H IH (* 8 sub_alll *)
    | L Γ B1 A1 H IH (* 9 sub_all *)
    | L Γ X A1 A2 Hb Hm H IH (* 10 *)
    | L Γ A1 A2 X Hb Hm H IH (* 11 *)
    | Γ Γ1 Γ2 X A Hb Hm Hn Hs H IH (* 12 *)
    | Γ Γ1 Γ2 X A Hb Hm Hn Hs H IH (* 13 *)
    | | | | | | | | (* 14-20 *)
      L Γ e A1 A2 H IH (* 21 chk_absarrow *)
    | L Γ e X Hb H IH (* 22 chk_absetvar *)
    | L Γ e H IH (* 23 chk_abstop *)
    | | | | (* 24-26 *)
      Γ x0 cs A Hb H IH (* 27 inf_var *)
    | (* 28 *)
    | L Γ e A cs H IH (* 29 inf_tabs *)
    | L Γ e cs H IH (* 30 inf_abs_mono *)
    | | | | | | (* 31-35 *)
      L Γ A cd H IH (* 36 infabs_all *)
    | | | | | | (* 37-41 *)
      L Γ X cd Hb H IH (* 42 infabs_etvar *)
    | | | | | | | | | (* 43-50 *)
      Γ w A cs Ha H IH (* 51 applys *)
    | Γ w A B cd Ha H IH (* 52 applyd *) ].
  all: try (sw_simp; match goal with IH : a_wl_red (sw_awl _ _ _) |- _ => sw_simp_in IH; solve [eauto 3 with sw_db] end).
  - (* empty *) simpl; constructor.
  - (* sub_alll *)
    sw_simp. eapply a_wl_red__sub_alll with (L := L \u {{x}} \u {{y}}).
    + rewrite <- sw_awl_to_aenv. apply sw_a_wneq_all. assumption.
    + intros X HX.
      specialize (IH X ltac:(fsetdec)). sw_simp_in IH.
      rewrite (sw_sa_fresh x y X ltac:(fsetdec)) in IH. exact IH.
  - (* sub_all *)
    sw_simp. eapply a_wl_red__sub_all with (L := L \u {{x}} \u {{y}}).
    intros X HX.
    specialize (IH X ltac:(fsetdec)). sw_simp_in IH.
    rewrite (sw_sa_fresh x y X ltac:(fsetdec)) in IH. exact IH.
  - (* sub_arrow1 *)
    sw_simp. eapply a_wl_red__sub_arrow1 with (L := L \u {{x}} \u {{y}}).
    + rewrite <- sw_awl_to_aenv. exact (sw_binds x y _ _ _ Hb).
    + intro Hm'. apply Hm. apply (sw_a_mono_typ x y) in Hm'.
      rewrite sw_awl_to_aenv, sw_awl_invol in Hm'. sw_simp_in Hm'. sw_inv_in Hm'. exact Hm'.
    + intros X1 HX1 X2 HX2 Γ1' Γ2' Hs.
      apply (sw_aworklist_subst x y) in Hs. sw_simp_in Hs. sw_inv_in Hs.
      rewrite (sw_sa_fresh x y X1 ltac:(fsetdec)), (sw_sa_fresh x y X2 ltac:(fsetdec)) in Hs.
      specialize (IH X1 ltac:(fsetdec) X2 ltac:(fsetdec) _ _ Hs). sw_simp_in IH. sw_inv_in IH.
      rewrite (sw_sa_fresh x y X1 ltac:(fsetdec)), (sw_sa_fresh x y X2 ltac:(fsetdec)) in IH. exact IH.
  - (* sub_arrow2 *)
    sw_simp. eapply a_wl_red__sub_arrow2 with (L := L \u {{x}} \u {{y}}).
    + rewrite <- sw_awl_to_aenv. exact (sw_binds x y _ _ _ Hb).
    + intro Hm'. apply Hm. apply (sw_a_mono_typ x y) in Hm'.
      rewrite sw_awl_to_aenv, sw_awl_invol in Hm'. sw_simp_in Hm'. sw_inv_in Hm'. exact Hm'.
    + intros X1 HX1 X2 HX2 Γ1' Γ2' Hs.
      apply (sw_aworklist_subst x y) in Hs. sw_simp_in Hs. sw_inv_in Hs.
      rewrite (sw_sa_fresh x y X1 ltac:(fsetdec)), (sw_sa_fresh x y X2 ltac:(fsetdec)) in Hs.
      specialize (IH X1 ltac:(fsetdec) X2 ltac:(fsetdec) _ _ Hs). sw_simp_in IH. sw_inv_in IH.
      rewrite (sw_sa_fresh x y X1 ltac:(fsetdec)), (sw_sa_fresh x y X2 ltac:(fsetdec)) in IH. exact IH.
  - (* sub_etvarmono1 *)
    sw_simp. eapply a_wl_red__sub_etvarmono1 with (Γ1 := sw_awl x y Γ1) (Γ2 := sw_awl x y Γ2).
    + rewrite <- sw_awl_to_aenv. exact (sw_binds x y _ _ _ Hb).
    + rewrite <- sw_awl_to_aenv. apply sw_a_mono_typ. assumption.
    + intro Hin. apply Hn. apply (proj1 (sw_ftvar' x y A X)). exact Hin.
    + apply sw_aworklist_subst. assumption.
    + sw_simp_in IH. exact IH.
  - (* sub_etvarmono2 *)
    sw_simp. eapply a_wl_red__sub_etvarmono2 with (Γ1 := sw_awl x y Γ1) (Γ2 := sw_awl x y Γ2).
    + rewrite <- sw_awl_to_aenv. exact (sw_binds x y _ _ _ Hb).
    + rewrite <- sw_awl_to_aenv. apply sw_a_mono_typ. assumption.
    + intro Hin. apply Hn. apply (proj1 (sw_ftvar' x y A X)). exact Hin.
    + apply sw_aworklist_subst. assumption.
    + sw_simp_in IH. exact IH.
  - (* chk_absarrow *)
    sw_simp. eapply a_wl_red__chk_absarrow with (L := L \u {{x}} \u {{y}}).
    intros X HX.
    specialize (IH X ltac:(fsetdec)). sw_simp_in IH.
    rewrite (sw_sa_fresh x y X ltac:(fsetdec)) in IH. exact IH.
  - (* chk_absetvar *)
    sw_simp. eapply a_wl_red__chk_absetvar with (L := L \u {{x}} \u {{y}}).
    + rewrite <- sw_awl_to_aenv. exact (sw_binds x y _ _ _ Hb).
    + intros x0 Hx0 X1 HX1 X2 HX2 Γ1' Γ2' Hs.
      apply (sw_aworklist_subst x y) in Hs. sw_simp_in Hs. sw_inv_in Hs.
      rewrite (sw_sa_fresh x y x0 ltac:(fsetdec)), (sw_sa_fresh x y X1 ltac:(fsetdec)),
        (sw_sa_fresh x y X2 ltac:(fsetdec)) in Hs.
      specialize (IH x0 ltac:(fsetdec) X1 ltac:(fsetdec) X2 ltac:(fsetdec) _ _ Hs). sw_simp_in IH. sw_inv_in IH.
      rewrite (sw_sa_fresh x y X1 ltac:(fsetdec)), (sw_sa_fresh x y X2 ltac:(fsetdec)) in IH. exact IH.
  - (* chk_abstop *)
    sw_simp. eapply a_wl_red__chk_abstop with (L := L \u {{x}} \u {{y}}).
    intros X HX.
    specialize (IH X ltac:(fsetdec)). sw_simp_in IH.
    rewrite (sw_sa_fresh x y X ltac:(fsetdec)) in IH. exact IH.
  - (* inf_var *)
    sw_simp. eapply a_wl_red__inf_var with (A := sw_typ x y A).
    + rewrite <- sw_awl_to_aenv. exact (sw_binds x y _ _ _ Hb).
    + sw_simp_in IH. exact IH.
  - (* inf_tabs *)
    sw_simp. eapply a_wl_red__inf_tabs with (L := L \u {{x}} \u {{y}}).
    intros X HX.
    specialize (IH X ltac:(fsetdec)). sw_simp_in IH.
    rewrite (sw_sa_fresh x y X ltac:(fsetdec)) in IH. exact IH.
  - (* inf_abs_mono *)
    sw_simp. eapply a_wl_red__inf_abs_mono with (L := L \u {{x}} \u {{y}}).
    intros x0 Hx0 X1 HX1 X2 HX2.
    specialize (IH x0 ltac:(fsetdec) X1 ltac:(fsetdec) X2 ltac:(fsetdec)). sw_simp_in IH.
    rewrite (sw_sa_fresh x y x0 ltac:(fsetdec)), (sw_sa_fresh x y X1 ltac:(fsetdec)),
        (sw_sa_fresh x y X2 ltac:(fsetdec)) in IH. exact IH.
  - (* infabs_all *)
    sw_simp. eapply a_wl_red__infabs_all with (L := L \u {{x}} \u {{y}}).
    intros X HX.
    specialize (IH X ltac:(fsetdec)). sw_simp_in IH.
    rewrite (sw_sa_fresh x y X ltac:(fsetdec)) in IH. exact IH.
  - (* infabs_etvar *)
    sw_simp. eapply a_wl_red__infabs_etvar with (L := L \u {{x}} \u {{y}}).
    + rewrite <- sw_awl_to_aenv. exact (sw_binds x y _ _ _ Hb).
    + intros X1 HX1 X2 HX2 Γ1' Γ2' Hs.
      apply (sw_aworklist_subst x y) in Hs. sw_simp_in Hs. sw_inv_in Hs.
      rewrite (sw_sa_fresh x y X1 ltac:(fsetdec)), (sw_sa_fresh x y X2 ltac:(fsetdec)) in Hs.
      specialize (IH X1 ltac:(fsetdec) X2 ltac:(fsetdec) _ _ Hs). sw_simp_in IH. sw_inv_in IH.
      rewrite (sw_sa_fresh x y X1 ltac:(fsetdec)), (sw_sa_fresh x y X2 ltac:(fsetdec)) in IH. exact IH.
  - (* applys *)
    sw_simp. eapply a_wl_red__applys with (w := sw_work x y w).
    + apply sw_apply_conts. assumption.
    + exact IH.
  - (* applyd *)
    sw_simp. eapply a_wl_red__applyd with (w := sw_work x y w).
    + apply sw_apply_contd. assumption.
    + exact IH.
Qed.

(* ---------- cleaning tactic and the renaming lemmas ---------- *)

Ltac sw_prep :=
  repeat match goal with
  | H : ?a `notin` ?s \u ?t |- _ =>
      let H1 := fresh "Hn" in let H2 := fresh "Hn" in
      assert (H1 : a `notin` s) by (eapply notin_union_1; exact H);
      assert (H2 : a `notin` t) by (eapply notin_union_2; exact H);
      clear H
  | H : ?a `notin` {{?b}} |- _ => apply notin_singleton_1 in H
  end.

Ltac sw_clean x y H :=
  sw_simp_in H;
  repeat first
   [ rewrite (sw_sa_l x y) in H
   | rewrite (sw_sa_r x y) in H
   | progress sw_inv_in H
   | match type of H with context [sw_sa x y ?z] =>
       rewrite (sw_sa_n x y z ltac:(congruence) ltac:(congruence)) in H end
   | match type of H with context [sw_awl x y ?G] =>
       rewrite (sw_awl_fix x y G ltac:(assumption) ltac:(assumption)) in H end
   | match type of H with context [sw_typ x y ?G] =>
       rewrite (sw_typ_fix x y G ltac:(assumption) ltac:(assumption)) in H end
   | match type of H with context [sw_exp x y ?G] =>
       rewrite (sw_exp_fix x y G ltac:(assumption) ltac:(assumption)) in H end
   | match type of H with context [sw_conts x y ?G] =>
       rewrite (sw_conts_fix x y G ltac:(assumption) ltac:(assumption)) in H end
   | match type of H with context [sw_contd x y ?G] =>
       rewrite (sw_contd_fix x y G ltac:(assumption) ltac:(assumption)) in H end ].

Lemma rn_sub_alll : forall Γ B1 A1 X Y,
  X \notin atoms_awl Γ \u ftvar_in_typ B1 \u ftvar_in_typ A1 ->
  Y \notin atoms_awl Γ \u ftvar_in_typ B1 \u ftvar_in_typ A1 ->
  a_wl_red (cwk (cvr Γ X abind_etvar_empty) (work_sub (open_typ_wrt_typ B1 (typ_var_f X)) A1)) ->
  a_wl_red (cwk (cvr Γ Y abind_etvar_empty) (work_sub (open_typ_wrt_typ B1 (typ_var_f Y)) A1)).
Proof.
  intros Γ B1 A1 X Y HX HY H. sw_prep.
  apply (sw_red X Y) in H. sw_clean X Y H. exact H.
Qed.

Lemma rn_sub_all : forall Γ B1 A1 X Y,
  X \notin atoms_awl Γ \u ftvar_in_typ B1 \u ftvar_in_typ A1 ->
  Y \notin atoms_awl Γ \u ftvar_in_typ B1 \u ftvar_in_typ A1 ->
  a_wl_red (cwk (cvr Γ X abind_stvar_empty) (work_sub (open_typ_wrt_typ B1 (typ_var_f X)) (open_typ_wrt_typ A1 (typ_var_f X)))) ->
  a_wl_red (cwk (cvr Γ Y abind_stvar_empty) (work_sub (open_typ_wrt_typ B1 (typ_var_f Y)) (open_typ_wrt_typ A1 (typ_var_f Y)))).
Proof.
  intros Γ B1 A1 X Y HX HY H. sw_prep.
  apply (sw_red X Y) in H. sw_clean X Y H. exact H.
Qed.

Lemma rn_chk_absarrow : forall Γ e A1 A2 x y,
  x \notin atoms_awl Γ \u atoms_exp e \u ftvar_in_typ A1 \u ftvar_in_typ A2 ->
  y \notin atoms_awl Γ \u atoms_exp e \u ftvar_in_typ A1 \u ftvar_in_typ A2 ->
  a_wl_red (cwk (cvr Γ x (abind_var_typ A1)) (work_check (open_exp_wrt_exp e (exp_var_f x)) A2)) ->
  a_wl_red (cwk (cvr Γ y (abind_var_typ A1)) (work_check (open_exp_wrt_exp e (exp_var_f y)) A2)).
Proof.
  intros Γ e A1 A2 x y Hx Hy H. sw_prep.
  apply (sw_red x y) in H. sw_clean x y H. exact H.
Qed.

Lemma rn_chk_abstop : forall Γ e x y,
  x \notin atoms_awl Γ \u atoms_exp e ->
  y \notin atoms_awl Γ \u atoms_exp e ->
  a_wl_red (cwk (cvr Γ x (abind_var_typ typ_bot)) (work_check (open_exp_wrt_exp e (exp_var_f x)) typ_top)) ->
  a_wl_red (cwk (cvr Γ y (abind_var_typ typ_bot)) (work_check (open_exp_wrt_exp e (exp_var_f y)) typ_top)).
Proof.
  intros Γ e x y Hx Hy H. sw_prep.
  apply (sw_red x y) in H. sw_clean x y H. exact H.
Qed.

Lemma rn_inf_tabs : forall Γ e A cs X Y,
  X \notin atoms_awl Γ \u atoms_exp e \u ftvar_in_typ A \u atoms_conts cs ->
  Y \notin atoms_awl Γ \u atoms_exp e \u ftvar_in_typ A \u atoms_conts cs ->
  a_wl_red (cwk (cvr (cwk Γ (work_applys cs (typ_all A))) X abind_tvar_empty) (work_check (open_exp_wrt_typ e (typ_var_f X)) (open_typ_wrt_typ A (typ_var_f X)))) ->
  a_wl_red (cwk (cvr (cwk Γ (work_applys cs (typ_all A))) Y abind_tvar_empty) (work_check (open_exp_wrt_typ e (typ_var_f Y)) (open_typ_wrt_typ A (typ_var_f Y)))).
Proof.
  intros Γ e A cs X Y HX HY H. sw_prep.
  apply (sw_red X Y) in H. sw_clean X Y H. exact H.
Qed.

Lemma rn_inf_abs_mono : forall Γ e cs x X1 X2 y Y1 Y2,
  x \notin atoms_awl Γ \u atoms_exp e \u atoms_conts cs ->
  X1 \notin atoms_awl Γ \u atoms_exp e \u atoms_conts cs ->
  X2 \notin atoms_awl Γ \u atoms_exp e \u atoms_conts cs ->
  y \notin atoms_awl Γ \u atoms_exp e \u atoms_conts cs ->
  Y1 \notin atoms_awl Γ \u atoms_exp e \u atoms_conts cs ->
  Y2 \notin atoms_awl Γ \u atoms_exp e \u atoms_conts cs ->
  x <> X1 -> x <> X2 -> X1 <> X2 -> y <> Y1 -> y <> Y2 -> Y1 <> Y2 ->
  x <> y -> x <> Y1 -> x <> Y2 -> X1 <> y -> X1 <> Y1 -> X1 <> Y2 -> X2 <> y -> X2 <> Y1 -> X2 <> Y2 ->
  a_wl_red (cwk (cvr (cwk (cvr (cvr Γ X1 abind_etvar_empty) X2 abind_etvar_empty) (work_applys cs (typ_arrow (typ_var_f X1) (typ_var_f X2)))) x (abind_var_typ (typ_var_f X1))) (work_check (open_exp_wrt_exp e (exp_var_f x)) (typ_var_f X2))) ->
  a_wl_red (cwk (cvr (cwk (cvr (cvr Γ Y1 abind_etvar_empty) Y2 abind_etvar_empty) (work_applys cs (typ_arrow (typ_var_f Y1) (typ_var_f Y2)))) y (abind_var_typ (typ_var_f Y1))) (work_check (open_exp_wrt_exp e (exp_var_f y)) (typ_var_f Y2))).
Proof.
  intros Γ e cs x X1 X2 y Y1 Y2 Hx HX1 HX2 Hy HY1 HY2 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 H. sw_prep.
  apply (sw_red X1 Y1) in H. sw_clean X1 Y1 H.
  apply (sw_red X2 Y2) in H. sw_clean X2 Y2 H.
  apply (sw_red x y) in H. sw_clean x y H.
  exact H.
Qed.

Lemma rn_infabs_all : forall Γ A cd X Y,
  X \notin atoms_awl Γ \u ftvar_in_typ A \u atoms_contd cd ->
  Y \notin atoms_awl Γ \u ftvar_in_typ A \u atoms_contd cd ->
  a_wl_red (cwk (cvr Γ X abind_etvar_empty) (work_infabs (open_typ_wrt_typ A (typ_var_f X)) cd)) ->
  a_wl_red (cwk (cvr Γ Y abind_etvar_empty) (work_infabs (open_typ_wrt_typ A (typ_var_f Y)) cd)).
Proof.
  intros Γ A cd X Y HX HY H. sw_prep.
  apply (sw_red X Y) in H. sw_clean X Y H. exact H.
Qed.

Lemma rn_sub_arrow1 : forall Γ X A1 A2 X1 X2 Y1 Y2,
  X1 \notin atoms_awl Γ \u {{X}} \u ftvar_in_typ A1 \u ftvar_in_typ A2 ->
  X2 \notin atoms_awl Γ \u {{X}} \u ftvar_in_typ A1 \u ftvar_in_typ A2 ->
  Y1 \notin atoms_awl Γ \u {{X}} \u ftvar_in_typ A1 \u ftvar_in_typ A2 ->
  Y2 \notin atoms_awl Γ \u {{X}} \u ftvar_in_typ A1 \u ftvar_in_typ A2 ->
  X1 <> X2 -> Y1 <> Y2 -> X1 <> Y1 -> X1 <> Y2 -> X2 <> Y1 -> X2 <> Y2 ->
  prem_sub_arrow1 Γ X A1 A2 X1 X2 -> prem_sub_arrow1 Γ X A1 A2 Y1 Y2.
Proof.
  intros Γ X A1 A2 X1 X2 Y1 Y2 HX1 HX2 HY1 HY2 d1 d2 d3 d4 d5 d6 Hp. sw_prep.
  unfold prem_sub_arrow1 in *. intros Γ1 Γ2 Hs.
  apply (sw_aworklist_subst Y1 X1) in Hs. sw_clean Y1 X1 Hs.
  apply (sw_aworklist_subst Y2 X2) in Hs. sw_clean Y2 X2 Hs.
  apply Hp in Hs.
  apply (sw_red Y2 X2) in Hs. sw_clean Y2 X2 Hs.
  apply (sw_red Y1 X1) in Hs. sw_clean Y1 X1 Hs.
  exact Hs.
Qed.

Lemma rn_sub_arrow2 : forall Γ X A1 A2 X1 X2 Y1 Y2,
  X1 \notin atoms_awl Γ \u {{X}} \u ftvar_in_typ A1 \u ftvar_in_typ A2 ->
  X2 \notin atoms_awl Γ \u {{X}} \u ftvar_in_typ A1 \u ftvar_in_typ A2 ->
  Y1 \notin atoms_awl Γ \u {{X}} \u ftvar_in_typ A1 \u ftvar_in_typ A2 ->
  Y2 \notin atoms_awl Γ \u {{X}} \u ftvar_in_typ A1 \u ftvar_in_typ A2 ->
  X1 <> X2 -> Y1 <> Y2 -> X1 <> Y1 -> X1 <> Y2 -> X2 <> Y1 -> X2 <> Y2 ->
  prem_sub_arrow2 Γ X A1 A2 X1 X2 -> prem_sub_arrow2 Γ X A1 A2 Y1 Y2.
Proof.
  intros Γ X A1 A2 X1 X2 Y1 Y2 HX1 HX2 HY1 HY2 d1 d2 d3 d4 d5 d6 Hp. sw_prep.
  unfold prem_sub_arrow2 in *. intros Γ1 Γ2 Hs.
  apply (sw_aworklist_subst Y1 X1) in Hs. sw_clean Y1 X1 Hs.
  apply (sw_aworklist_subst Y2 X2) in Hs. sw_clean Y2 X2 Hs.
  apply Hp in Hs.
  apply (sw_red Y2 X2) in Hs. sw_clean Y2 X2 Hs.
  apply (sw_red Y1 X1) in Hs. sw_clean Y1 X1 Hs.
  exact Hs.
Qed.

Lemma rn_chk_absetvar : forall Γ X e x X1 X2 y Y1 Y2,
  x \notin atoms_awl Γ \u {{X}} \u atoms_exp e ->
  X1 \notin atoms_awl Γ \u {{X}} \u atoms_exp e ->
  X2 \notin atoms_awl Γ \u {{X}} \u atoms_exp e ->
  y \notin atoms_awl Γ \u {{X}} \u atoms_exp e ->
  Y1 \notin atoms_awl Γ \u {{X}} \u atoms_exp e ->
  Y2 \notin atoms_awl Γ \u {{X}} \u atoms_exp e ->
  x <> X1 -> x <> X2 -> X1 <> X2 -> y <> Y1 -> y <> Y2 -> Y1 <> Y2 ->
  x <> y -> x <> Y1 -> x <> Y2 -> X1 <> y -> X1 <> Y1 -> X1 <> Y2 -> X2 <> y -> X2 <> Y1 -> X2 <> Y2 ->
  prem_chk_absetvar Γ X e x X1 X2 -> prem_chk_absetvar Γ X e y Y1 Y2.
Proof.
  intros Γ X e x X1 X2 y Y1 Y2 Hx HX1 HX2 Hy HY1 HY2 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 Hp. sw_prep.
  unfold prem_chk_absetvar in *. intros Γ1 Γ2 Hs.
  apply (sw_aworklist_subst y x) in Hs. sw_clean y x Hs.
  apply (sw_aworklist_subst Y1 X1) in Hs. sw_clean Y1 X1 Hs.
  apply (sw_aworklist_subst Y2 X2) in Hs. sw_clean Y2 X2 Hs.
  apply Hp in Hs.
  apply (sw_red Y2 X2) in Hs. sw_clean Y2 X2 Hs.
  apply (sw_red Y1 X1) in Hs. sw_clean Y1 X1 Hs.
  apply (sw_red y x) in Hs. sw_clean y x Hs.
  exact Hs.
Qed.

Lemma rn_infabs_etvar : forall Γ X cd X1 X2 Y1 Y2,
  X1 \notin atoms_awl Γ \u {{X}} \u atoms_contd cd ->
  X2 \notin atoms_awl Γ \u {{X}} \u atoms_contd cd ->
  Y1 \notin atoms_awl Γ \u {{X}} \u atoms_contd cd ->
  Y2 \notin atoms_awl Γ \u {{X}} \u atoms_contd cd ->
  X1 <> X2 -> Y1 <> Y2 -> X1 <> Y1 -> X1 <> Y2 -> X2 <> Y1 -> X2 <> Y2 ->
  prem_infabs_etvar Γ X cd X1 X2 -> prem_infabs_etvar Γ X cd Y1 Y2.
Proof.
  intros Γ X cd X1 X2 Y1 Y2 HX1 HX2 HY1 HY2 d1 d2 d3 d4 d5 d6 Hp. sw_prep.
  unfold prem_infabs_etvar in *. intros Γ1 Γ2 Hs.
  apply (sw_aworklist_subst Y1 X1) in Hs. sw_clean Y1 X1 Hs.
  apply (sw_aworklist_subst Y2 X2) in Hs. sw_clean Y2 X2 Hs.
  apply Hp in Hs.
  apply (sw_red Y2 X2) in Hs. sw_clean Y2 X2 Hs.
  apply (sw_red Y1 X1) in Hs. sw_clean Y1 X1 Hs.
  exact Hs.
Qed.


(* ======== module Subst ======== *)
(* ===== Module Sb : aworklist_subst ===== *)

Lemma sb_env_app : forall Γ2 Γ1,
  awl_to_aenv (awl_app Γ2 Γ1) = awl_to_aenv Γ2 ++ awl_to_aenv Γ1.
Proof.
  induction Γ2; intros; simpl; try rewrite IHΓ2; reflexivity.
Qed.

Lemma sb_in_dec : forall (Y:atom) S, sumbool (AtomSetImpl.In Y S) (~ AtomSetImpl.In Y S).
Proof.
  intros Y S. destruct (AtomSetImpl.mem Y S) eqn:E.
  - left. apply AtomSetImpl.mem_2. auto.
  - right. intro H. apply AtomSetImpl.mem_1 in H. congruence.
Qed.

Lemma sb_in_dom : forall Γa Γb X b,
  X `in` dom (awl_to_aenv (awl_app Γa (aworklist_cons_var Γb X b))).
Proof.
  intros. rewrite sb_env_app. simpl. rewrite dom_app. simpl. fsetdec.
Qed.

Lemma sb_in_dom_neg : forall Γa Γb X b,
  X `notin` dom (awl_to_aenv (awl_app Γa (aworklist_cons_var Γb X b))) -> False.
Proof.
  intros. pose proof (sb_in_dom Γa Γb X b). contradiction.
Qed.

Lemma sb_app_inj : forall Γa Γb Γa' Γb' X b,
  uniq (awl_to_aenv (awl_app Γa (aworklist_cons_var Γb X b))) ->
  awl_app Γa (aworklist_cons_var Γb X b) = awl_app Γa' (aworklist_cons_var Γb' X b) ->
  Γa = Γa' /\ Γb = Γb'.
Proof.
  intros Γa. induction Γa as [|Γ IH Z c|Γ IH w]; intros Γb Γa' Γb' X b Hu Heq;
    destruct Γa' as [|Γ' Z' c'|Γ' w']; simpl in *; try discriminate.
  - injection Heq; intros; subst; auto.
  - injection Heq; intros; subst.
    apply uniq_cons_2 in Hu. exfalso. eapply sb_in_dom_neg; eauto.
  - injection Heq; intros; subst.
    apply uniq_cons_2 in Hu. exfalso. eapply sb_in_dom_neg; eauto.
  - injection Heq; intros; subst.
    apply uniq_cons_1 in Hu.
    destruct (IH Γb Γ' Γb' X b) as [-> ->]; auto.
  - injection Heq; intros; subst.
    destruct (IH Γb Γ' Γb' X b) as [-> ->]; auto.
Qed.

Lemma sb_subst_found : forall Γ X A Γ1 Γ2,
  aworklist_subst Γ X A Γ1 Γ2 ->
  exists Γa Γb, Γ = awl_app Γa (aworklist_cons_var Γb X abind_etvar_empty).
Proof.
  intros Γ X A Γ1 Γ2 H. induction H.
  - exists aworklist_empty, Γ. reflexivity.
  - destruct IHaworklist_subst as [Γa [Γb ->]]. exists (aworklist_cons_var Γa Y (abind_var_typ B)), Γb. reflexivity.
  - destruct IHaworklist_subst as [Γa [Γb ->]]. exists (aworklist_cons_var Γa Y abind_tvar_empty), Γb. reflexivity.
  - destruct IHaworklist_subst as [Γa [Γb ->]]. exists (aworklist_cons_var Γa Y abind_stvar_empty), Γb. reflexivity.
  - destruct IHaworklist_subst as [Γa [Γb ->]]. exists (aworklist_cons_work Γa w), Γb. reflexivity.
  - destruct IHaworklist_subst as [Γa [Γb ->]]. exists (aworklist_cons_var Γa Y abind_etvar_empty), Γb. reflexivity.
  - exists (aworklist_cons_var Γ2 Y abind_etvar_empty), Γ1. reflexivity.
Qed.

(* ---------- functionality ---------- *)

Lemma sb_uniq_move : forall Γ2 Γ1 X Y,
  uniq (awl_to_aenv (aworklist_cons_var (awl_app Γ2 (aworklist_cons_var Γ1 X abind_etvar_empty)) Y abind_etvar_empty)) ->
  uniq (awl_to_aenv (awl_app Γ2 (aworklist_cons_var (aworklist_cons_var Γ1 Y abind_etvar_empty) X abind_etvar_empty))).
Proof.
  intros Γ2 Γ1 X Y H.
  simpl in H. rewrite sb_env_app in H. rewrite sb_env_app. simpl in *.
  pose proof (uniq_reorder_2 _ (Y ~ abind_etvar_empty) (awl_to_aenv Γ2 ++ X ~ abind_etvar_empty) (awl_to_aenv Γ1)) as H1.
  repeat rewrite app_assoc in H1.
  exact (H1 H).
Qed.

Lemma sb_uniq_tl_var : forall Γ Y b, uniq (awl_to_aenv (aworklist_cons_var Γ Y b)) -> uniq (awl_to_aenv Γ).
Proof. intros Γ Y b H. simpl in H. eapply uniq_cons_1; eauto. Qed.

Lemma sb_uniq_tl_work : forall Γ w, uniq (awl_to_aenv (aworklist_cons_work Γ w)) -> uniq (awl_to_aenv Γ).
Proof. intros Γ w H. exact H. Qed.

Ltac sb_fun_tac :=
  try match goal with H : ?a <> ?a |- _ => exfalso; apply H; reflexivity end;
  try match goal with H1 : ?y `notin` ?s, H2 : ?y `in` ?s |- _ => exfalso; exact (H1 H2) end;
  try match goal with
  | IH : forall _ _, uniq _ -> aworklist_subst _ _ _ _ _ -> _, Hu : uniq (awl_to_aenv (aworklist_cons_var _ _ _)), H : aworklist_subst _ _ _ _ _ |- _ =>
      destruct (IH _ _ (sb_uniq_tl_var _ _ _ Hu) H) as [-> ->]; auto
  | IH : forall _ _, uniq _ -> aworklist_subst _ _ _ _ _ -> _, Hu : uniq (awl_to_aenv (aworklist_cons_work _ _)), H : aworklist_subst _ _ _ _ _ |- _ =>
      destruct (IH _ _ (sb_uniq_tl_work _ _ Hu) H) as [-> ->]; auto
  end.

Lemma awl_subst_fun : forall Γ X A Γ1 Γ2 Γ1' Γ2',
  uniq (awl_to_aenv Γ) ->
  aworklist_subst Γ X A Γ1 Γ2 ->
  aworklist_subst Γ X A Γ1' Γ2' ->
  Γ1 = Γ1' /\ Γ2 = Γ2'.
Proof.
  intros Γ X A Γ1 Γ2 Γ1' Γ2' Hu H. revert Γ1' Γ2' Hu.
  induction H; intros Γ1' Γ2' Hu H'; inversion H'; subst; clear H'.
  all: sb_fun_tac.
  all: try (split; reflexivity).
  pose proof (sb_uniq_tl_var _ _ _ Hu) as Hu'.
  destruct (sb_app_inj _ _ _ _ _ _ Hu' (eq_sym H2)) as [-> ->].
  apply IHaworklist_subst; auto.
  apply sb_uniq_move. exact Hu.
Qed.

(* ---------- uniqueness of the result ---------- *)

Ltac sb_stay_tac IH Hu :=
  simpl in *; apply uniq_cons_iff in Hu; destruct Hu as [Hu Hn];
  let K1 := fresh "K1" in let K2 := fresh "K2" in let K3 := fresh "K3" in
  destruct (IH Hu) as [K1 [K2 K3]];
  split; [apply uniq_cons_iff; split; [exact K1 | fsetdec]
         | split; [fsetdec | fsetdec]].

Lemma sb_subst_inv : forall Γ X A Γ1 Γ2,
  aworklist_subst Γ X A Γ1 Γ2 ->
  uniq (awl_to_aenv Γ) ->
  uniq (awl_to_aenv (awl_app Γ2 Γ1)) /\
  X `notin` dom (awl_to_aenv (awl_app Γ2 Γ1)) /\
  dom (awl_to_aenv Γ) [=] add X (dom (awl_to_aenv (awl_app Γ2 Γ1))).
Proof.
  intros Γ X A Γ1 Γ2 H. induction H; intros Hu.
  - simpl in *. apply uniq_cons_iff in Hu. destruct Hu as [Hu Hn].
    split; [exact Hu | split; fsetdec].
  - sb_stay_tac IHaworklist_subst Hu.
  - sb_stay_tac IHaworklist_subst Hu.
  - sb_stay_tac IHaworklist_subst Hu.
  - simpl in *. apply IHaworklist_subst; auto.
  - sb_stay_tac IHaworklist_subst Hu.
  - destruct (IHaworklist_subst (sb_uniq_move _ _ _ _ Hu)) as [K1 [K2 K3]].
    split; [exact K1|split; [exact K2|]].
    rewrite (sb_env_app Γ2 (aworklist_cons_var (aworklist_cons_var Γ1 Y abind_etvar_empty) X abind_etvar_empty)) in K3.
    simpl in K3. rewrite dom_app in K3. simpl in K3.
    simpl. rewrite (sb_env_app Γ2 (aworklist_cons_var Γ1 X abind_etvar_empty)). simpl. rewrite dom_app. simpl. clear - K3. fsetdec.
Qed.

Lemma sb_env_subst : forall A X Γ,
  awl_to_aenv (subst_typ_in_aworklist A X Γ) = map (subst_typ_in_abind A X) (awl_to_aenv Γ).
Proof.
  induction Γ; simpl; auto.
  rewrite IHΓ. reflexivity.
Qed.

Lemma awl_subst_uniq : forall Γ X A Γ1 Γ2,
  uniq (awl_to_aenv Γ) ->
  aworklist_subst Γ X A Γ1 Γ2 ->
  uniq (awl_to_aenv (awl_app (subst_typ_in_aworklist A X Γ2) Γ1)).
Proof.
  intros Γ X A Γ1 Γ2 Hu H.
  destruct (sb_subst_inv _ _ _ _ _ H Hu) as [K1 _].
  rewrite sb_env_app in *. rewrite sb_env_subst.
  apply uniq_map_app_l. exact K1.
Qed.

Lemma sb_locate : forall X Γ,
  uniq (awl_to_aenv Γ) ->
  (exists Γa Γb, Γ = awl_app Γa (aworklist_cons_var Γb X abind_etvar_empty)) \/
  ~ (exists Γa Γb, Γ = awl_app Γa (aworklist_cons_var Γb X abind_etvar_empty)).
Proof.
  intros X Γ. induction Γ as [|Γ IH Y b|Γ IH w]; intros Hu.
  - right. intros [Γa [Γb H]]. destruct Γa; simpl in H; discriminate.
  - destruct (Y == X) as [-> | Hne].
    + assert (Hbad : forall b', b' <> abind_etvar_empty ->
          ~ (exists Γa Γb, aworklist_cons_var Γ X b' = awl_app Γa (aworklist_cons_var Γb X abind_etvar_empty))).
      { intros b' Hb' [Γa [Γb H]]. destruct Γa; simpl in H; try discriminate;
          injection H; intros; subst.
        - apply Hb'; reflexivity.
        - apply uniq_cons_2 in Hu. eapply sb_in_dom_neg; eauto. }
      destruct b.
      * right. apply Hbad. discriminate.
      * right. apply Hbad. discriminate.
      * left. exists aworklist_empty, Γ. reflexivity.
      * right. apply Hbad. discriminate.
    + apply sb_uniq_tl_var in Hu. destruct (IH Hu) as [[Γa [Γb ->]] | Hn].
      * left. exists (aworklist_cons_var Γa Y b), Γb. reflexivity.
      * right. intros [Γa [Γb H]]. destruct Γa; simpl in H; try discriminate.
        -- injection H; intros; subst. apply Hne. reflexivity.
        -- injection H; intros; subst. apply Hn. eauto.
  - apply sb_uniq_tl_work in Hu. destruct (IH Hu) as [[Γa [Γb ->]] | Hn].
    + left. exists (aworklist_cons_work Γa w), Γb. reflexivity.
    + right. intros [Γa [Γb H]]. destruct Γa; simpl in H; try discriminate.
      injection H; intros; subst. apply Hn. eauto.
Qed.

Lemma sb_Y_neq : forall Γ2 Γ1 X Y b,
  uniq (awl_to_aenv (aworklist_cons_var (awl_app Γ2 (aworklist_cons_var Γ1 X abind_etvar_empty)) Y b)) ->
  Y <> X.
Proof.
  intros Γ2 Γ1 X Y b Hu Heq. subst. apply uniq_cons_2 in Hu.
  exact (sb_in_dom_neg _ _ _ _ Hu).
Qed.

Lemma sb_dec_found : forall X A Γ2 Γ1,
  uniq (awl_to_aenv (awl_app Γ2 (aworklist_cons_var Γ1 X abind_etvar_empty))) ->
  (exists G1 G2, aworklist_subst (awl_app Γ2 (aworklist_cons_var Γ1 X abind_etvar_empty)) X A G1 G2) \/
  ~ (exists G1 G2, aworklist_subst (awl_app Γ2 (aworklist_cons_var Γ1 X abind_etvar_empty)) X A G1 G2).
Proof.
  intros X A. induction Γ2 as [|Γ2 IH Y b|Γ2 IH w]; intros Γ1 Hu.
  - left. exists Γ1, aworklist_empty. simpl. apply a_ws__stop.
  - pose proof (sb_Y_neq _ _ _ _ _ Hu) as Hne.
    pose proof (sb_uniq_tl_var _ _ _ Hu) as Hu'.
    destruct b as [| | |B]; simpl in *.
    + destruct (sb_in_dec Y (ftvar_in_typ A)) as [Hin | Hnin].
      * right. intros [G1 [G2 H]]. inversion H; subst; contradiction.
      * destruct (IH _ Hu') as [[G1 [G2 H]] | Hn].
        -- left. exists G1, (aworklist_cons_var G2 Y abind_tvar_empty). apply a_ws__tvar_stay; auto.
        -- right. intros [G1 [G2 H]]. inversion H; subst. apply Hn. eauto.
    + destruct (sb_in_dec Y (ftvar_in_typ A)) as [Hin | Hnin].
      * right. intros [G1 [G2 H]]. inversion H; subst; contradiction.
      * destruct (IH _ Hu') as [[G1 [G2 H]] | Hn].
        -- left. exists G1, (aworklist_cons_var G2 Y abind_stvar_empty). apply a_ws__stvar_stay; auto.
        -- right. intros [G1 [G2 H]]. inversion H; subst. apply Hn. eauto.
    + destruct (sb_in_dec Y (ftvar_in_typ A)) as [Hin | Hnin].
      * assert (Hu2 : uniq (awl_to_aenv (awl_app Γ2 (aworklist_cons_var (aworklist_cons_var Γ1 Y abind_etvar_empty) X abind_etvar_empty)))) by (apply sb_uniq_move; exact Hu).
        destruct (IH _ Hu2) as [[G1 [G2 H]] | Hn].
        -- left. exists G1, G2. apply a_ws__etvar_move; auto.
        -- right. intros [G1 [G2 H]]. inversion H; subst; try contradiction.
           destruct (sb_app_inj _ _ _ _ _ _ Hu' (eq_sym H0)) as [-> ->]. apply Hn. eauto.
      * destruct (IH _ Hu') as [[G1 [G2 H]] | Hn].
        -- left. exists G1, (aworklist_cons_var G2 Y abind_etvar_empty). apply a_ws__etvar_stay; auto.
        -- right. intros [G1 [G2 H]]. inversion H; subst; try contradiction. apply Hn. eauto.
    + destruct (IH _ Hu') as [[G1 [G2 H]] | Hn].
      * left. exists G1, (aworklist_cons_var G2 Y (abind_var_typ B)). apply a_ws__var_stay; auto.
      * right. intros [G1 [G2 H]]. inversion H; subst. apply Hn. eauto.
  - pose proof (sb_uniq_tl_work _ _ Hu) as Hu'.
    simpl in *. destruct (IH _ Hu') as [[G1 [G2 H]] | Hn].
    + left. exists G1, (aworklist_cons_work G2 w). apply a_ws__work_stay; auto.
    + right. intros [G1 [G2 H]]. inversion H; subst. apply Hn. eauto.
Qed.

Lemma awl_subst_dec : forall Γ X A,
  uniq (awl_to_aenv Γ) ->
  (exists Γ1 Γ2, aworklist_subst Γ X A Γ1 Γ2) \/ ~ (exists Γ1 Γ2, aworklist_subst Γ X A Γ1 Γ2).
Proof.
  intros Γ X A Hu. destruct (sb_locate X Γ Hu) as [[Γa [Γb Hγ]] | Hn].
  - subst Γ. apply sb_dec_found. exact Hu.
  - right. intros [G1 [G2 H]]. apply Hn. eapply sb_subst_found; eauto.
Qed.

(* ======== module Meas ======== *)

(* ================================================================== *)
(* TERMINATION MEASURE -- DEFINITIONS (frozen design, see notes)        *)
(* ================================================================== *)

(* ---- elements: 6-tuples of naturals, lexicographic order ---- *)
Definition elt : Type := (nat * nat * nat * nat * nat * nat)%type.

Definition elt_lt (x y : elt) : Prop :=
  match x, y with
  | (a1,a2,a3,a4,a5,a6), (b1,b2,b3,b4,b5,b6) =>
      a1 < b1 \/ (a1 = b1 /\ (a2 < b2 \/ (a2 = b2 /\ (a3 < b3 \/ (a3 = b3 /\
      (a4 < b4 \/ (a4 = b4 /\ (a5 < b5 \/ (a5 = b5 /\ a6 < b6)))))))))
  end.

Definition elt_le (x y : elt) : Prop := x = y \/ elt_lt x y.

Definition is_zero (x : elt) : bool :=
  match x with (0,0,0,0,0,0) => true | _ => false end.

(* ---- Dershowitz-Manna style order on lists of elements (positions irrelevant) ---- *)
(* one step: replace one element x by arbitrarily many (possibly zero) strictly smaller elements *)
Definition ms_step (l' l : list elt) : Prop :=
  exists l1 x l2 ys, l = l1 ++ x :: l2 /\ l' = l1 ++ ys ++ l2 /\ (forall y, In y ys -> elt_lt y x).
Definition ms_lt : list elt -> list elt -> Prop := clos_trans _ ms_step.

(* ---- kinds of variables : existence based, so independent of order *)
Definition is_mono_bind (b:abind) : bool :=
  match b with abind_tvar_empty => true | abind_etvar_empty => true | _ => false end.

Fixpoint monov (Σ:aenv) (X:atom) : bool :=
  match Σ with
  | nil => false
  | (Y,b) :: Σ' => if eq_var X Y then (is_mono_bind b || monov Σ' X)%bool else monov Σ' X
  end.

(* ---- non-monotype weight (used for subtyping items) ---- *)
Fixpoint nm (Σ:aenv) (A:typ) : nat :=
  match A with
  | typ_unit => 0
  | typ_top => 1
  | typ_bot => 1
  | typ_var_b _ => 1
  | typ_var_f X => if monov Σ X then 0 else 1
  | typ_arrow A1 A2 => let s := nm Σ A1 + nm Σ A2 in if Nat.eqb s 0 then 0 else s + 2
  | typ_all B => nm Σ B + 2
  | typ_union A1 A2 => nm Σ A1 + nm Σ A2 + 2
  | typ_intersection A1 A2 => nm Σ A1 + nm Σ A2 + 2
  end.

(* ---- env-independent weights ---- *)
Fixpoint pw (A:typ) : nat :=
  match A with
  | typ_unit | typ_top | typ_bot | typ_var_b _ | typ_var_f _ => 0
  | typ_arrow A1 A2 => pw A1 + pw A2
  | typ_all B => pw B + 1
  | typ_union A1 A2 => pw A1 + pw A2 + 3
  | typ_intersection A1 A2 => pw A1 + pw A2 + 3
  end.

Fixpoint bt (A:typ) : nat :=
  match A with
  | typ_bot => 1
  | typ_all B => bt B
  | typ_union A1 A2 => bt A1 + bt A2
  | typ_intersection A1 A2 => bt A1 + bt A2
  | _ => 0
  end.

Fixpoint gs (A:typ) : nat :=
  match A with
  | typ_union A1 A2 => gs A1 + gs A2 + 1
  | typ_intersection A1 A2 => gs A1 + gs A2 + 1
  | _ => 0
  end.

Fixpoint typ_size (A:typ) : nat :=
  match A with
  | typ_unit | typ_top | typ_bot | typ_var_b _ | typ_var_f _ => 1
  | typ_arrow A1 A2 | typ_union A1 A2 | typ_intersection A1 A2 => typ_size A1 + typ_size A2 + 1
  | typ_all B => typ_size B + 1
  end.

Fixpoint exp_size (e:exp) : nat :=
  match e with
  | exp_unit | exp_var_b _ | exp_var_f _ => 1
  | exp_abs e1 | exp_tabs e1 => exp_size e1 + 1
  | exp_app e1 e2 => exp_size e1 + exp_size e2 + 1
  | exp_tapp e1 _ | exp_anno e1 _ => exp_size e1 + 1
  end.

(* ---- continuation structure ---- *)
(* D: number of non-local frames (sub, infabs, inftapp, infapp);
   W: number of passive frames (unioninftapp, unioninfabs) *)
Fixpoint Dc (cs:conts) : nat :=
  match cs with
  | conts_sub _ => 1
  | conts_infabs cd => 1 + Dd cd
  | conts_inftapp _ cs1 => 1 + Dc cs1
  | conts_inftappunion _ _ cs1 => Dc cs1
  | conts_unioninftapp _ cs1 => Dc cs1
  end
with Dd (cd:contd) : nat :=
  match cd with
  | contd_infapp _ cs => 1 + Dc cs
  | contd_infabsunion _ cd1 => Dd cd1
  | contd_unioninfabs _ _ cd1 => Dd cd1
  end.

Fixpoint Wc (cs:conts) : nat :=
  match cs with
  | conts_sub _ => 0
  | conts_infabs cd => Wd cd
  | conts_inftapp _ cs1 => Wc cs1
  | conts_inftappunion _ _ cs1 => Wc cs1
  | conts_unioninftapp _ cs1 => 1 + Wc cs1
  end
with Wd (cd:contd) : nat :=
  match cd with
  | contd_infapp _ cs => Wc cs
  | contd_infabsunion _ cd1 => Wd cd1
  | contd_unioninfabs _ _ cd1 => 1 + Wd cd1
  end.

(* pending frames that carry unprocessed material are separate elements *)
Fixpoint frc (cs:conts) : list elt :=
  match cs with
  | conts_sub _ => nil
  | conts_infabs cd => frd cd
  | conts_inftapp _ cs1 => frc cs1
  | conts_inftappunion A2 _ cs1 => (0, Dc cs1, 2, 0, pw A2 + 2, 0) :: frc cs1
  | conts_unioninftapp _ cs1 => frc cs1
  end
with frd (cd:contd) : list elt :=
  match cd with
  | contd_infapp e cs => (4 * exp_size e + 3, 0, 0, 0, 0, 0) :: frc cs
  | contd_infabsunion A2 cd1 => (0, Dd cd1, 2, bt A2, pw A2 + 2, 0) :: frd cd1
  | contd_unioninfabs _ _ cd1 => frd cd1
  end.

(* ---- elements of a work item, relative to the environment of the items below it ---- *)
Definition welems (Σ:aenv) (w:work) : list elt :=
  match w with
  | work_infer e cs => (4 * exp_size e, 0, 0, 0, 0, 0) :: frc cs
  | work_check e A => (4 * exp_size e + 1, 0, 0, gs A, 0, 0) :: nil
  | work_infabs A cd => (0, Dd cd, 2, bt A, pw A, 0) :: frd cd
  | work_infabsunion _ _ A2 cd => (0, Dd cd, 2, bt A2, pw A2 + 1, 0) :: frd cd
  | work_infapp _ _ e cs => (4 * exp_size e + 2, 0, 0, 0, 0, 0) :: frc cs
  | work_inftapp A1 _ cs => (0, Dc cs, 2, 0, pw A1, 0) :: frc cs
  | work_sub A1 A2 => (0, 0, 0, nm Σ A1 + nm Σ A2, 0, 0) :: nil
  | work_inftappunion _ A2 _ cs => (0, Dc cs, 2, 0, pw A2 + 1, 0) :: frc cs
  | work_unioninftapp _ _ cs => (0, Dc cs, 1, Wc cs + 1, 0, 0) :: frc cs
  | work_unioninfabs _ _ _ _ cd => (0, Dd cd, 1, Wd cd + 1, 0, 0) :: frd cd
  | work_applys cs _ => (0, Dc cs, 1, Wc cs, 1, 0) :: frc cs
  | work_applyd cd _ _ => (0, Dd cd, 1, Wd cd, 1, 0) :: frd cd
  end.

Fixpoint elems (Γ:aworklist) : list elt :=
  match Γ with
  | aworklist_empty => nil
  | aworklist_cons_var Γ' _ _ => elems Γ'
  | aworklist_cons_work Γ' w => welems (awl_to_aenv Γ') w ++ elems Γ'
  end.

(* ---- secondary components ---- *)
Definition is_nm_arrow (Σ:aenv) (A:typ) : bool :=
  match A with typ_arrow _ _ => negb (Nat.eqb (nm Σ A) 0) | _ => false end.
Definition is_var_f (A:typ) : bool := match A with typ_var_f _ => true | _ => false end.

(* bonus: a variable compared against a non-monotype arrow *)
Definition wbonus (Σ:aenv) (w:work) : nat :=
  match w with
  | work_sub A B => if ((is_var_f A && is_nm_arrow Σ B) || (is_nm_arrow Σ A && is_var_f B))%bool then 1 else 0
  | _ => 0
  end.
(* infabs whose head is a bare variable *)
Definition wvar (w:work) : nat :=
  match w with work_infabs (typ_var_f _) _ => 1 | _ => 0 end.

Fixpoint c_bonus (Γ:aworklist) : nat :=
  match Γ with
  | aworklist_empty => 0
  | aworklist_cons_var Γ' _ _ => c_bonus Γ'
  | aworklist_cons_work Γ' w => wbonus (awl_to_aenv Γ') w + c_bonus Γ'
  end.
Fixpoint c_var (Γ:aworklist) : nat :=
  match Γ with
  | aworklist_empty => 0
  | aworklist_cons_var Γ' _ _ => c_var Γ'
  | aworklist_cons_work Γ' w => wvar w + c_var Γ'
  end.
(* number of existential variables *)
Fixpoint c_etvar (Γ:aworklist) : nat :=
  match Γ with
  | aworklist_empty => 0
  | aworklist_cons_var Γ' _ abind_etvar_empty => 1 + c_etvar Γ'
  | aworklist_cons_var Γ' _ _ => c_etvar Γ'
  | aworklist_cons_work Γ' _ => c_etvar Γ'
  end.
(* plain size of the subtyping problems and of the bindings *)
Fixpoint c_size (Γ:aworklist) : nat :=
  match Γ with
  | aworklist_empty => 0
  | aworklist_cons_var Γ' _ _ => 1 + c_size Γ'
  | aworklist_cons_work Γ' (work_sub A B) => typ_size A + typ_size B + 1 + c_size Γ'
  | aworklist_cons_work Γ' _ => 1 + c_size Γ'
  end.

Definition meas (Γ:aworklist) : (list elt * nat * nat * nat * nat)%type :=
  (filter (fun x => negb (is_zero x)) (elems Γ), c_bonus Γ, c_var Γ, c_etvar Γ, c_size Γ).

Definition lt_meas (m' m : (list elt * nat * nat * nat * nat)%type) : Prop :=
  match m', m with
  | (a',b',c',d',e'), (a,b,c,d,e) =>
      ms_lt a' a \/ (a' = a /\ (b' < b \/ (b' = b /\ (c' < c \/ (c' = c /\ (d' < d \/ (d' = d /\ e' < e)))))))
  end.

Definition lt_wl_def (Γ' Γ : aworklist) : Prop := lt_meas (meas Γ') (meas Γ).

Definition nzb (x:elt) : bool := negb (is_zero x).

Definition lt_wl (Γ' Γ : aworklist) : Prop := lt_wl_def Γ' Γ.

(* ======== module MeasCore ======== *)

(* ================================================================== *)
(* M-core : well-foundedness and the generic combinators               *)
(* ================================================================== *)

(* ---- generic lexicographic product ---- *)
Definition mc_lex {A B : Type} (R1 : A -> A -> Prop) (R2 : B -> B -> Prop) (p' p : A * B) : Prop :=
  R1 (fst p') (fst p) \/ (fst p' = fst p /\ R2 (snd p') (snd p)).

Lemma mc_wf_lex : forall (A B : Type) (R1 : A -> A -> Prop) (R2 : B -> B -> Prop),
  well_founded R1 -> well_founded R2 -> well_founded (mc_lex R1 R2).
Proof.
  intros A B R1 R2 W1 W2 [a b].
  revert b. induction (W1 a) as [a _ IHa]. intros b.
  induction (W2 b) as [b _ IHb].
  constructor. intros [a' b'] [H|[Heq H]]; simpl in *.
  - apply IHa; auto.
  - subst a'. apply IHb; auto.
Qed.

(* ---- elt_lt is well-founded ---- *)
Definition mc_elt_key (x : elt) : nat * (nat * (nat * (nat * (nat * nat)))) :=
  match x with (a1,a2,a3,a4,a5,a6) => (a1,(a2,(a3,(a4,(a5,a6))))) end.

Definition mc_lex6 : relation (nat * (nat * (nat * (nat * (nat * nat))))) :=
  mc_lex lt (mc_lex lt (mc_lex lt (mc_lex lt (mc_lex lt lt)))).

Lemma mc_wf_lex6 : well_founded mc_lex6.
Proof.
  unfold mc_lex6.
  repeat apply mc_wf_lex; apply Nat.lt_wf_0 || apply lt_wf.
Qed.

Lemma mc_wf_elt_lt : well_founded elt_lt.
Proof.
  assert (H : well_founded (fun x y : elt => mc_lex6 (mc_elt_key x) (mc_elt_key y)))
    by (apply wf_inverse_image; apply mc_wf_lex6).
  intro x. specialize (H x). induction H as [x _ IH].
  constructor. intros y Hy. apply IH.
  destruct x as [[[[[a1 a2] a3] a4] a5] a6]. destruct y as [[[[[b1 b2] b3] b4] b5] b6].
  unfold elt_lt in Hy. unfold mc_lex6, mc_lex, mc_elt_key. simpl. tauto.
Qed.

(* ---- ms_step is well-founded ---- *)
Lemma mc_acc_app : forall x,
  forall ys, (forall y, In y ys -> elt_lt y x) ->
  (forall y, elt_lt y x -> forall l, Acc ms_step l -> Acc ms_step (y :: l)) ->
  forall l, Acc ms_step l -> Acc ms_step (ys ++ l).
Proof.
  intros x ys. induction ys as [|y ys IHys]; intros Hall Hy l Hl; simpl.
  - exact Hl.
  - apply Hy; [apply Hall; left; reflexivity|].
    apply IHys; auto. intros; apply Hall; right; auto.
Qed.

Lemma mc_acc_cons : forall x, Acc elt_lt x -> forall l, Acc ms_step l -> Acc ms_step (x :: l).
Proof.
  intros x Hx. induction Hx as [x Hx IHx]. intros l Hl0.
  induction Hl0 as [l Hacc IHl].
  assert (Hl : Acc ms_step l) by (apply Acc_intro; exact Hacc).
  constructor. intros m (l1 & z & l2 & ys & Hl0 & Hm & Hys).
  destruct l1 as [|u l1'].
  - simpl in Hl0. injection Hl0 as -> Hl2. subst l2. simpl in Hm. subst m.
    eapply mc_acc_app; eauto.
  - simpl in Hl0. injection Hl0 as -> Hl2. simpl in Hm. subst m.
    apply IHl.
    exists l1', z, l2, ys. auto.
Qed.

Lemma mc_acc_list : forall l, (forall x, In x l -> Acc elt_lt x) -> Acc ms_step l.
Proof.
  induction l as [|x l IH]; intros H.
  - constructor. intros m (l1 & z & l2 & ys & Hl0 & _). destruct l1; discriminate.
  - apply mc_acc_cons; [apply H; left; reflexivity|].
    apply IH. intros; apply H; right; auto.
Qed.

Lemma mc_wf_ms_step : well_founded ms_step.
Proof. intro l. apply mc_acc_list. intros; apply mc_wf_elt_lt. Qed.

Lemma mc_wf_ms_lt : well_founded ms_lt.
Proof. unfold ms_lt. apply wf_clos_trans. apply mc_wf_ms_step. Qed.

(* ---- lt_meas is well-founded ---- *)
Definition mc_meas_key (m : list elt * nat * nat * nat * nat) : list elt * (nat * (nat * (nat * nat))) :=
  match m with (a,b,c,d,e) => (a,(b,(c,(d,e)))) end.

Definition mc_lex_meas : relation (list elt * (nat * (nat * (nat * nat)))) :=
  mc_lex ms_lt (mc_lex lt (mc_lex lt (mc_lex lt lt))).

Lemma mc_wf_lex_meas : well_founded mc_lex_meas.
Proof.
  unfold mc_lex_meas. apply mc_wf_lex; [apply mc_wf_ms_lt|].
  repeat apply mc_wf_lex; apply lt_wf.
Qed.

Lemma mc_wf_lt_meas : well_founded lt_meas.
Proof.
  assert (H : well_founded (fun x y : list elt * nat * nat * nat * nat => mc_lex_meas (mc_meas_key x) (mc_meas_key y)))
    by (apply wf_inverse_image; apply mc_wf_lex_meas).
  intro x. specialize (H x). induction H as [x _ IH].
  constructor. intros y Hy. apply IH.
  destruct x as [[[[a1 a2] a3] a4] a5]. destruct y as [[[[b1 b2] b3] b4] b5].
  unfold lt_meas in Hy. unfold mc_lex_meas, mc_lex, mc_meas_key. simpl. tauto.
Qed.

Lemma wf_lt_wl : well_founded lt_wl.
Proof.
  exact (wf_inverse_image _ _ lt_meas meas mc_wf_lt_meas).
Qed.

(* ================================================================== *)
(* (b) combinators                                                      *)
(* ================================================================== *)

Lemma elt_lt_zero : forall x, is_zero x = false -> elt_lt (0,0,0,0,0,0) x.
Proof.
  intros [[[[[a1 a2] a3] a4] a5] a6] H. unfold elt_lt.
  destruct a1; [|left; lia]. right. split; [reflexivity|].
  destruct a2; [|left; lia]. right. split; [reflexivity|].
  destruct a3; [|left; lia]. right. split; [reflexivity|].
  destruct a4; [|left; lia]. right. split; [reflexivity|].
  destruct a5; [|left; lia]. right. split; [reflexivity|].
  destruct a6; [simpl in H; discriminate | lia].
Qed.

Lemma mc_elt_lt_trans : forall x y z, elt_lt x y -> elt_lt y z -> elt_lt x z.
Proof.
  intros [[[[[a1 a2] a3] a4] a5] a6] [[[[[b1 b2] b3] b4] b5] b6] [[[[[c1 c2] c3] c4] c5] c6];
  unfold elt_lt; intros; lia.
Qed.

Lemma mc_elt_lt_zero_r : forall y, ~ elt_lt y (0,0,0,0,0,0).
Proof. intros [[[[[a1 a2] a3] a4] a5] a6]; unfold elt_lt; lia. Qed.

Lemma mc_elt_total : forall x y, elt_lt x y \/ x = y \/ elt_lt y x.
Proof.
  intros [[[[[a1 a2] a3] a4] a5] a6] [[[[[b1 b2] b3] b4] b5] b6]; unfold elt_lt.
  destruct (Nat.lt_trichotomy a1 b1) as [H1|[H1|H1]]; [left; lia | | right; right; lia]; subst b1.
  destruct (Nat.lt_trichotomy a2 b2) as [H2|[H2|H2]]; [left; lia | | right; right; lia]; subst b2.
  destruct (Nat.lt_trichotomy a3 b3) as [H3|[H3|H3]]; [left; lia | | right; right; lia]; subst b3.
  destruct (Nat.lt_trichotomy a4 b4) as [H4|[H4|H4]]; [left; lia | | right; right; lia]; subst b4.
  destruct (Nat.lt_trichotomy a5 b5) as [H5|[H5|H5]]; [left; lia | | right; right; lia]; subst b5.
  destruct (Nat.lt_trichotomy a6 b6) as [H6|[H6|H6]]; [left; lia | | right; right; lia]; subst b6.
  right; left; reflexivity.
Qed.

Lemma mc_elt_le_refl : forall x, elt_le x x.
Proof. intro x; left; reflexivity. Qed.

Lemma mc_elt_le_trans : forall x y z, elt_le x y -> elt_le y z -> elt_le x z.
Proof.
  intros x y z [->|H1] [->|H2]; try (left; reflexivity); try (right; assumption).
  right; eapply mc_elt_lt_trans; eauto.
Qed.

Lemma mc_elt_lt_le_trans : forall x y z, elt_lt x y -> elt_le y z -> elt_lt x z.
Proof. intros x y z H [->|H2]; [assumption | eapply mc_elt_lt_trans; eauto]. Qed.

Lemma mc_Forall2_refl : forall l, Forall2 elt_le l l.
Proof. induction l; constructor; [apply mc_elt_le_refl | assumption]. Qed.

(* ---- ms_lt calculus ---- *)
Lemma mc_ms_step_app_l : forall c a b, ms_step a b -> ms_step (c ++ a) (c ++ b).
Proof.
  intros c a b (l1 & x & l2 & ys & Hb & Ha & Hys). subst.
  exists (c ++ l1), x, l2, ys. repeat split.
  - rewrite <- app_assoc. reflexivity.
  - repeat rewrite <- List.app_assoc; try reflexivity.
  - assumption.
Qed.

Lemma mc_ms_step_app_r : forall c a b, ms_step a b -> ms_step (a ++ c) (b ++ c).
Proof.
  intros c a b (l1 & x & l2 & ys & Hb & Ha & Hys). subst.
  exists l1, x, (l2 ++ c), ys. repeat split.
  - repeat rewrite <- List.app_assoc; try reflexivity.
  - repeat rewrite <- List.app_assoc; try reflexivity.
  - assumption.
Qed.

Lemma mc_ms_lt_app_l : forall c a b, ms_lt a b -> ms_lt (c ++ a) (c ++ b).
Proof.
  intros c a b H. induction H.
  - apply t_step. apply mc_ms_step_app_l; auto.
  - eapply t_trans; eauto.
Qed.

Lemma mc_ms_lt_app_r : forall c a b, ms_lt a b -> ms_lt (a ++ c) (b ++ c).
Proof.
  intros c a b H. induction H.
  - apply t_step. apply mc_ms_step_app_r; auto.
  - eapply t_trans; eauto.
Qed.

Lemma mc_ms_lt_trans : forall a b c, ms_lt a b -> ms_lt b c -> ms_lt a c.
Proof. intros; eapply t_trans; eauto. Qed.

Lemma mc_rt_lt : forall z y x, clos_refl_trans _ ms_step z y -> ms_lt y x -> ms_lt z x.
Proof.
  intros z y x H. induction H; intros Hl.
  - eapply t_trans; [apply t_step; eassumption | assumption].
  - assumption.
  - auto.
Qed.

(* deleting elements *)
Lemma mc_delete : forall L P X, clos_refl_trans _ ms_step (P ++ X) (P ++ L ++ X).
Proof.
  induction L as [|a L IH]; intros P X; simpl.
  - apply rt_refl.
  - eapply rt_trans; [apply IH|].
    apply rt_step. exists P, a, (L ++ X), nil. repeat split.
    intros y [].
Qed.

(* maximum element of a nonempty list *)
Lemma mc_max : forall l, l <> nil -> exists A m B, l = A ++ m :: B /\ forall x, In x l -> elt_le x m.
Proof.
  induction l as [|a l IH]; intros Hne; [congruence|].
  destruct l as [|b l'].
  - exists nil, a, nil. split; [reflexivity|]. intros x [<-|[]]. left; reflexivity.
  - destruct IH as (A & m & B & Hl & Hmax); [discriminate|].
    destruct (mc_elt_total a m) as [H|[H|H]].
    + exists (a :: A), m, B. split; [simpl; f_equal; assumption|].
      intros x [<-|Hx]; [right; assumption | apply Hmax; assumption].
    + exists (a :: A), m, B. split; [simpl; f_equal; assumption|].
      intros x [<-|Hx]; [left; assumption | apply Hmax; assumption].
    + exists nil, a, (A ++ m :: B). split; [simpl; f_equal; assumption|].
      intros x [<-|Hx]; [left; reflexivity|].
      eapply mc_elt_le_trans; [apply Hmax; assumption | right; assumption].
Qed.

(* the key block lemma *)
Lemma mc_block : forall E' E T,
  (exists x, In x E /\ nzb x = true) ->
  (forall y, In y E' -> exists x, In x E /\ elt_lt y x) ->
  ms_lt (filter nzb E' ++ T) (filter nzb E ++ T).
Proof.
  intros E' E T (x0 & Hx0 & Hnz) Hlt.
  destruct (mc_max (filter nzb E)) as (A & m & B & HE & Hmax).
  { intro Hnil. assert (In x0 (filter nzb E)) by (apply filter_In; auto). rewrite Hnil in H. contradiction. }
  rewrite HE.
  assert (Hm : forall y, In y (filter nzb E') -> elt_lt y m).
  { intros y Hy. apply filter_In in Hy as [Hy _].
    destruct (Hlt y Hy) as (x & Hx & Hxy).
    assert (Hxnz : nzb x = true).
    { unfold nzb. destruct (is_zero x) eqn:Hz; [|reflexivity]. exfalso.
      destruct x as [[[[[b1 b2] b3] b4] b5] b6]. simpl in Hz.
      destruct b1,b2,b3,b4,b5,b6; try discriminate. eapply mc_elt_lt_zero_r; eauto. }
    assert (In x (filter nzb E)) by (apply filter_In; auto).
    eapply mc_elt_lt_le_trans; [exact Hxy|]. apply Hmax. assumption. }
  set (F' := filter nzb E') in *.
  assert (R1 : clos_refl_trans _ ms_step (F' ++ T) (A ++ F' ++ T)) by (apply (mc_delete A nil)).
  assert (R2 : clos_refl_trans _ ms_step ((A ++ F') ++ T) ((A ++ F') ++ B ++ T)) by (apply (mc_delete B (A ++ F'))).
  rewrite <- !List.app_assoc in R2.
  assert (St : ms_lt (A ++ F' ++ B ++ T) (A ++ m :: B ++ T)).
  { apply t_step. exists A, m, (B ++ T), F'. repeat split; auto. }
  assert (St' : ms_lt (A ++ F' ++ B ++ T) ((A ++ m :: B) ++ T)).
  { rewrite <- List.app_assoc. exact St. }
  eapply mc_rt_lt; [|exact St'].
  eapply rt_trans; [exact R1|]. exact R2.
Qed.

Lemma mc_nzb_of_lt : forall y x, elt_lt y x -> nzb x = true.
Proof.
  intros y x H. unfold nzb. destruct (is_zero x) eqn:Hz; [|reflexivity]. exfalso.
  destruct x as [[[[[b1 b2] b3] b4] b5] b6]. simpl in Hz.
  destruct b1,b2,b3,b4,b5,b6; try discriminate. eapply mc_elt_lt_zero_r; eauto.
Qed.

Lemma mc_f2 : forall l' l, Forall2 elt_le l' l ->
  filter nzb l' = filter nzb l \/ ms_lt (filter nzb l') (filter nzb l).
Proof.
  intros l' l H. induction H as [|x' x l' l Hx Hr IH].
  - left; reflexivity.
  - destruct Hx as [->|Hx].
    + simpl. destruct (nzb x).
      * destruct IH as [IH|IH]; [left; f_equal; assumption | right; apply (mc_ms_lt_app_l (x :: nil)); assumption].
      * exact IH.
    + right. pose proof (mc_nzb_of_lt _ _ Hx) as Hnz.
      simpl filter at 2. rewrite Hnz.
      assert (St : ms_lt (filter nzb (x' :: l')) (x :: filter nzb l')).
      { apply t_step. exists nil, x, (filter nzb l'),
          (if nzb x' then x' :: nil else nil). simpl. repeat split.
        - simpl. destruct (nzb x'); reflexivity.
        - intros y Hy. destruct (nzb x'); simpl in Hy; [destruct Hy as [<-|[]]; assumption | contradiction]. }
      destruct IH as [IH|IH].
      * rewrite <- IH. exact St.
      * eapply mc_ms_lt_trans; [exact St|]. apply (mc_ms_lt_app_l (x :: nil)). exact IH.
Qed.

Lemma lt_wl_forall2 : forall Γ' Γ,
  Forall2 elt_le (elems Γ') (elems Γ) ->
  (c_bonus Γ' < c_bonus Γ \/
   (c_bonus Γ' = c_bonus Γ /\ (c_var Γ' < c_var Γ \/
    (c_var Γ' = c_var Γ /\ (c_etvar Γ' < c_etvar Γ \/
     (c_etvar Γ' = c_etvar Γ /\ c_size Γ' < c_size Γ)))))) ->
  lt_wl_def Γ' Γ.
Proof.
  intros Γ' Γ H Hc. unfold lt_wl_def, lt_meas, meas.
  change (fun x => negb (is_zero x)) with nzb.
  destruct (mc_f2 _ _ H) as [E|L].
  - right. split; [exact E|]. exact Hc.
  - left. exact L.
Qed.

Lemma lt_wl_strict_forall2 : forall Γ' Γ R' R E E',
  elems Γ' = E' ++ R' -> elems Γ = E ++ R -> Forall2 elt_le R' R ->
  (exists x, In x E /\ is_zero x = false) ->
  (forall y, In y E' -> exists x, In x E /\ elt_lt y x) ->
  lt_wl_def Γ' Γ.
Proof.
  intros Γ' Γ R' R E E' H1 H2 HR Hnz Hlt.
  unfold lt_wl_def, lt_meas, meas.
  change (fun x => negb (is_zero x)) with nzb.
  rewrite H1, H2, !filter_app. left.
  assert (Hnz' : exists x, In x E /\ nzb x = true).
  { destruct Hnz as (x & Hx & Hz). exists x. split; [exact Hx|]. unfold nzb; rewrite Hz; reflexivity. }
  pose proof (mc_block E' E (filter nzb R') Hnz' Hlt) as B1.
  destruct (mc_f2 _ _ HR) as [E0|L0].
  - rewrite E0 in B1. rewrite E0. exact B1.
  - eapply mc_ms_lt_trans; [exact B1|]. apply mc_ms_lt_app_l. exact L0.
Qed.

(* ================================================================== *)
(* (d) nm / monov facts                                                 *)
(* ================================================================== *)

Lemma mc_binds_cons : forall (Y:atom) (b a:abind) X Σ,
  binds X a ((Y,b) :: Σ) <-> (X = Y /\ a = b) \/ binds X a Σ.
Proof.
  intros. unfold binds. simpl. split.
  - intros [H|H]; [left; injection H as -> ->; auto | right; auto].
  - intros [[-> ->]|H]; [left; reflexivity | right; auto].
Qed.

Lemma monov_iff : forall Σ X, monov Σ X = true <-> (binds X abind_tvar_empty Σ \/ binds X abind_etvar_empty Σ).
Proof.
  induction Σ as [|[Y b] Σ IH]; intros X.
  - simpl. unfold binds; simpl. split; [discriminate | intros [[]|[]]].
  - simpl. rewrite !mc_binds_cons. destruct (eq_var X Y) as [->|Hne].
    + rewrite orb_true_iff, IH. destruct b; simpl; split; intro H; intuition (try congruence).
    + rewrite IH. split; intro H; intuition (try congruence).
Qed.

Lemma mc_monov_cons_nomono : forall Y b Σ Z, is_mono_bind b = false -> monov ((Y,b)::Σ) Z = monov Σ Z.
Proof. intros. simpl. destruct (eq_var Z Y); [rewrite H; reflexivity | reflexivity]. Qed.

Lemma mc_monov_cons_mono : forall Y b Σ, is_mono_bind b = true -> monov ((Y,b)::Σ) Y = true.
Proof. intros. simpl. destruct (eq_var Y Y) as [_|N]; [rewrite H; reflexivity | contradiction N; reflexivity]. Qed.

Lemma mc_monov_cons_neq : forall Y b Σ Z, Z <> Y -> monov ((Y,b)::Σ) Z = monov Σ Z.
Proof. intros. simpl. destruct (eq_var Z Y); [contradiction | reflexivity]. Qed.

Lemma mc_monov_cons_mono_imp : forall Y b Σ Z, monov Σ Z = true -> monov ((Y,b)::Σ) Z = true.
Proof. intros. simpl. destruct (eq_var Z Y); [rewrite H, orb_true_r; reflexivity | exact H]. Qed.

Lemma mc_monov_app : forall Σ1 Σ2 Z, monov (Σ1 ++ Σ2) Z = (monov Σ1 Z || monov Σ2 Z)%bool.
Proof.
  induction Σ1 as [|[Y b] Σ1 IH]; intros Σ2 Z; [reflexivity|].
  simpl. destruct (eq_var Z Y).
  - rewrite IH. destruct (is_mono_bind b), (monov Σ1 Z), (monov Σ2 Z); reflexivity.
  - apply IH.
Qed.

Lemma nm_mono_iff : forall Σ A, nm Σ A = 0 <-> a_mono_typ Σ A.
Proof.
  intros Σ A. split.
  - induction A; simpl; intros H; try (exfalso; lia).
    + constructor.
    + destruct (monov Σ X) eqn:Hm; [|discriminate].
      apply monov_iff in Hm as [Hm|Hm]; [apply a_mono_typ__tvar | apply a_mono_typ__etvar]; assumption.
    + destruct (Nat.eqb (nm Σ A1 + nm Σ A2) 0) eqn:E.
      * apply Nat.eqb_eq in E. constructor; [apply IHA1 | apply IHA2]; lia.
      * exfalso. lia.
  - intro H. induction H; simpl.
    + reflexivity.
    + assert (monov Σ X = true) by (apply monov_iff; left; assumption). rewrite H0. reflexivity.
    + assert (monov Σ X = true) by (apply monov_iff; right; assumption). rewrite H0. reflexivity.
    + rewrite IHa_mono_typ1, IHa_mono_typ2. reflexivity.
Qed.

Lemma mc_arrow_le : forall s' s : nat, s' <= s ->
  (if Nat.eqb s' 0 then 0 else s' + 2) <= (if Nat.eqb s 0 then 0 else s + 2).
Proof.
  intros s' s H. destruct s' as [|s'], s as [|s]; simpl; lia.
Qed.

Lemma nm_monov : forall Σ Σ' A,
  (forall Z, monov Σ Z = true -> monov Σ' Z = true) -> nm Σ' A <= nm Σ A.
Proof.
  intros Σ Σ' A H. induction A; simpl; try lia.
  - destruct (monov Σ X) eqn:E1, (monov Σ' X) eqn:E2; try lia.
    apply H in E1. congruence.
  - apply mc_arrow_le. lia.
Qed.

Lemma mc_nm_mono_le1 : forall Σ A, nm Σ A <= 1 \/ nm Σ A >= 2.
Proof. intros; lia. Qed.

Lemma nm_subst_le : forall Σ Σ' X M A,
  (forall Z, Z <> X -> monov Σ Z = true -> monov Σ' Z = true) -> a_mono_typ Σ' M ->
  nm Σ' (subst_typ_in_typ M X A) <= nm Σ A.
Proof.
  intros Σ Σ' X M A H HM. apply nm_mono_iff in HM.
  induction A; simpl; try lia.
  - destruct (eq_var X0 X) as [->|Hne]; simpl.
    + rewrite HM. lia.
    + destruct (monov Σ X0) eqn:E1, (monov Σ' X0) eqn:E2; try lia.
      apply H in E1; [congruence | assumption].
  - apply mc_arrow_le. lia.
Qed.

Lemma mc_nm_open_rec_le : forall Σ Σ' X B k,
  (forall Z, monov Σ Z = true -> monov Σ' Z = true) ->
  nm Σ' (open_typ_wrt_typ_rec k (typ_var_f X) B) <= nm Σ B.
Proof.
  intros Σ Σ' X B. induction B; intros k H; simpl; try lia.
  - destruct (lt_eq_lt_dec n k) as [[Hl|He]|Hg]; simpl; try lia.
    destruct (monov Σ' X); lia.
  - destruct (monov Σ X0) eqn:E1, (monov Σ' X0) eqn:E2; try lia.
    apply H in E1. congruence.
  - apply mc_arrow_le. specialize (IHB1 k H). specialize (IHB2 k H). lia.
  - specialize (IHB (S k) H). lia.
  - specialize (IHB1 k H). specialize (IHB2 k H). lia.
  - specialize (IHB1 k H). specialize (IHB2 k H). lia.
Qed.

Lemma nm_open_var_le : forall Σ Σ' X B,
  (forall Z, monov Σ Z = true -> monov Σ' Z = true) ->
  nm Σ' (open_typ_wrt_typ B (typ_var_f X)) <= nm Σ B.
Proof. intros. unfold open_typ_wrt_typ. apply mc_nm_open_rec_le; auto. Qed.

(* ================================================================== *)
(* (e) invariance under substitution                                    *)
(* ================================================================== *)

Lemma exp_size_subst : forall A X e, exp_size (subst_typ_in_exp A X e) = exp_size e.
Proof. intros A X e. induction e; simpl; lia. Qed.

Lemma mc_mono_zero : forall Σ M, a_mono_typ Σ M -> pw M = 0 /\ bt M = 0 /\ gs M = 0.
Proof. intros Σ M H. induction H; simpl; intuition lia. Qed.

Lemma pw_subst : forall Σ M X A, a_mono_typ Σ M -> pw (subst_typ_in_typ M X A) = pw A.
Proof.
  intros Σ M X A H. destruct (mc_mono_zero _ _ H) as (H1 & _ & _).
  induction A; simpl; try lia.
  destruct (eq_var X0 X); simpl; lia.
Qed.

Lemma bt_subst : forall Σ M X A, a_mono_typ Σ M -> bt (subst_typ_in_typ M X A) = bt A.
Proof.
  intros Σ M X A H. destruct (mc_mono_zero _ _ H) as (_ & H1 & _).
  induction A; simpl; try lia.
  destruct (eq_var X0 X); simpl; lia.
Qed.

Lemma gs_subst : forall Σ M X A, a_mono_typ Σ M -> gs (subst_typ_in_typ M X A) = gs A.
Proof.
  intros Σ M X A H. destruct (mc_mono_zero _ _ H) as (_ & _ & H1).
  induction A; simpl; try lia.
  destruct (eq_var X0 X); simpl; lia.
Qed.

Scheme mc_conts_ind' := Induction for conts Sort Prop
  with mc_contd_ind' := Induction for contd Sort Prop.
Combined Scheme mc_conts_mutind from mc_conts_ind', mc_contd_ind'.

Lemma mc_DW_subst : forall A X,
  (forall cs, Dc (subst_typ_in_conts A X cs) = Dc cs /\ Wc (subst_typ_in_conts A X cs) = Wc cs) /\
  (forall cd, Dd (subst_typ_in_contd A X cd) = Dd cd /\ Wd (subst_typ_in_contd A X cd) = Wd cd).
Proof.
  intros A X. apply mc_conts_mutind; simpl; intros; try lia;
  repeat match goal with H : _ /\ _ |- _ => destruct H end; split; lia.
Qed.

Lemma Dc_subst : forall A X cs, Dc (subst_typ_in_conts A X cs) = Dc cs.
Proof. intros. apply (proj1 (proj1 (mc_DW_subst A X) cs)). Qed.
Lemma Dd_subst : forall A X cd, Dd (subst_typ_in_contd A X cd) = Dd cd.
Proof. intros. apply (proj1 (proj2 (mc_DW_subst A X) cd)). Qed.
Lemma Wc_subst : forall A X cs, Wc (subst_typ_in_conts A X cs) = Wc cs.
Proof. intros. apply (proj2 (proj1 (mc_DW_subst A X) cs)). Qed.
Lemma Wd_subst : forall A X cd, Wd (subst_typ_in_contd A X cd) = Wd cd.
Proof. intros. apply (proj2 (proj2 (mc_DW_subst A X) cd)). Qed.

Lemma mc_fr_subst : forall Σ M X, a_mono_typ Σ M ->
  (forall cs, frc (subst_typ_in_conts M X cs) = frc cs) /\
  (forall cd, frd (subst_typ_in_contd M X cd) = frd cd).
Proof.
  intros Σ M X H. apply mc_conts_mutind; simpl; intros;
  try (rewrite ?Dc_subst, ?Dd_subst, ?(pw_subst Σ M X _ H), ?(bt_subst Σ M X _ H), ?exp_size_subst, ?H0; reflexivity).
Qed.

Lemma frc_subst : forall Σ M X cs, a_mono_typ Σ M -> frc (subst_typ_in_conts M X cs) = frc cs.
Proof. intros. apply (proj1 (mc_fr_subst Σ M X H)). Qed.
Lemma frd_subst : forall Σ M X cd, a_mono_typ Σ M -> frd (subst_typ_in_contd M X cd) = frd cd.
Proof. intros. apply (proj2 (mc_fr_subst Σ M X H)). Qed.

(* ================================================================== *)
(* (c) meas_subst                                                       *)
(* ================================================================== *)

Lemma mc_nm_ext : forall A Σ Σ',
  (forall Z, Z `in` ftvar_in_typ A -> monov Σ Z = monov Σ' Z) -> nm Σ A = nm Σ' A.
Proof.
  induction A; intros Σ Σ' H; simpl; try reflexivity.
  - rewrite (H X) by (simpl; fsetdec). reflexivity.
  - rewrite (IHA1 Σ Σ'), (IHA2 Σ Σ'); try reflexivity; intros; apply H; simpl; fsetdec.
  - rewrite (IHA Σ Σ'); try reflexivity; intros; apply H; simpl; fsetdec.
  - rewrite (IHA1 Σ Σ'), (IHA2 Σ Σ'); try reflexivity; intros; apply H; simpl; fsetdec.
  - rewrite (IHA1 Σ Σ'), (IHA2 Σ Σ'); try reflexivity; intros; apply H; simpl; fsetdec.
Qed.

Lemma mc_nm_cons_nomono : forall Y b Σ A, is_mono_bind b = false -> nm ((Y,b)::Σ) A = nm Σ A.
Proof. intros. apply mc_nm_ext. intros. apply mc_monov_cons_nomono. assumption. Qed.

Lemma mc_nm_cons_notin : forall Y b Σ A, Y `notin` ftvar_in_typ A -> nm ((Y,b)::Σ) A = nm Σ A.
Proof.
  intros. apply mc_nm_ext. intros Z HZ. apply mc_monov_cons_neq.
  intro; subst. contradiction.
Qed.

Lemma mc_env_app : forall a b, awl_to_aenv (awl_app a b) = awl_to_aenv a ++ awl_to_aenv b.
Proof.
  induction a; simpl; intros; [reflexivity | | apply IHa].
  rewrite IHa. reflexivity.
Qed.

Lemma mc_c_etvar_app : forall a b, c_etvar (awl_app a b) = c_etvar a + c_etvar b.
Proof.
  induction a as [|a IH Y bd|a IH w]; simpl; intros; [reflexivity | | apply IH].
  destruct bd; simpl; rewrite IH; lia.
Qed.

Lemma mc_Forall2_trans : forall a b c, Forall2 elt_le a b -> Forall2 elt_le b c -> Forall2 elt_le a c.
Proof.
  intros a b c H. revert c. induction H; intros c H2; inversion H2; subst; constructor;
    [eapply mc_elt_le_trans; eauto | eauto].
Qed.

(* ---- monotonicity in the environment ---- *)
Lemma mc_elt_le_4 : forall a' a, a' <= a -> elt_le (0,0,0,a',0,0) (0,0,0,a,0,0).
Proof.
  intros a' a H. destruct (Nat.eq_dec a' a) as [->|Hne].
  - left; reflexivity.
  - right. unfold elt_lt. lia.
Qed.

Lemma mc_welems_mono : forall Σ Σ' w,
  (forall Z, monov Σ Z = true -> monov Σ' Z = true) ->
  Forall2 elt_le (welems Σ' w) (welems Σ w).
Proof.
  intros Σ Σ' w H. destruct w; simpl;
    try (constructor; [apply mc_elt_le_refl | apply mc_Forall2_refl]).
  constructor; [|constructor].
  apply mc_elt_le_4.
  pose proof (nm_monov Σ Σ' A1 H). pose proof (nm_monov Σ Σ' A2 H). lia.
Qed.

Lemma mc_implb_refl : forall b, implb b b = true.
Proof. destruct b; reflexivity. Qed.

Lemma mc_bonus_bool : forall a' a b' b c' c d' d : bool,
  implb a' a = true -> implb b' b = true -> implb c' c = true -> implb d' d = true ->
  (if ((a' && b') || (c' && d'))%bool then 1 else 0) <= (if ((a && b) || (c && d))%bool then 1 else 0).
Proof.
  intros a' a b' b c' c d' d. destruct a', a, b', b, c', c, d', d; simpl; intros; try discriminate; lia.
Qed.

Lemma mc_nma_mono : forall Σ Σ' A,
  (forall Z, monov Σ Z = true -> monov Σ' Z = true) ->
  implb (is_nm_arrow Σ' A) (is_nm_arrow Σ A) = true.
Proof.
  intros Σ Σ' A H. pose proof (nm_monov Σ Σ' A H) as L.
  destruct A; try reflexivity.
  unfold is_nm_arrow.
  destruct (Nat.eqb (nm Σ' (typ_arrow A1 A2)) 0) eqn:E1, (Nat.eqb (nm Σ (typ_arrow A1 A2)) 0) eqn:E2;
    simpl; try reflexivity.
  apply Nat.eqb_eq in E2. apply Nat.eqb_neq in E1. lia.
Qed.

Lemma mc_wbonus_mono : forall Σ Σ' w,
  (forall Z, monov Σ Z = true -> monov Σ' Z = true) ->
  wbonus Σ' w <= wbonus Σ w.
Proof.
  intros Σ Σ' w H. destruct w; simpl; try lia.
  apply mc_bonus_bool; try apply mc_implb_refl; apply mc_nma_mono; assumption.
Qed.

Lemma mc_app_mono : forall a b b',
  (forall Z, monov (awl_to_aenv b) Z = true -> monov (awl_to_aenv b') Z = true) ->
  elems b' = elems b -> c_bonus b' = c_bonus b -> c_var b' = c_var b ->
  Forall2 elt_le (elems (awl_app a b')) (elems (awl_app a b)) /\
  c_bonus (awl_app a b') <= c_bonus (awl_app a b) /\
  c_var (awl_app a b') = c_var (awl_app a b).
Proof.
  intros a b b' Hm He Hb Hv.
  induction a as [|a IH Y bd|a IH w]; simpl.
  - rewrite He, Hb, Hv. repeat split; try lia; apply mc_Forall2_refl.
  - exact IH.
  - destruct IH as (I1 & I2 & I3).
    assert (Hmono : forall Z, monov (awl_to_aenv (awl_app a b)) Z = true ->
                              monov (awl_to_aenv (awl_app a b')) Z = true).
    { intro Z. rewrite !mc_env_app, !mc_monov_app.
      destruct (monov (awl_to_aenv a) Z); simpl; auto. }
    repeat split.
    + apply Forall2_app; [apply mc_welems_mono; exact Hmono | exact I1].
    + pose proof (mc_wbonus_mono _ _ w Hmono). lia.
    + lia.
Qed.

(* ---- effect of the substitution on a single work item ---- *)
Lemma mc_welems_subst : forall Σ Σ' X M w,
  (forall Z, Z <> X -> monov Σ Z = true -> monov Σ' Z = true) -> a_mono_typ Σ' M ->
  Forall2 elt_le (welems Σ' (subst_typ_in_work M X w)) (welems Σ w).
Proof.
  intros Σ Σ' X M w H HM. destruct w; simpl;
    rewrite ?exp_size_subst, ?Dc_subst, ?Dd_subst, ?Wc_subst, ?Wd_subst,
      ?(frc_subst Σ' M X _ HM), ?(frd_subst Σ' M X _ HM),
      ?(pw_subst Σ' M X _ HM), ?(bt_subst Σ' M X _ HM), ?(gs_subst Σ' M X _ HM);
    try (constructor; [apply mc_elt_le_refl | apply mc_Forall2_refl]).
  constructor; [|constructor].
  apply mc_elt_le_4.
  pose proof (nm_subst_le Σ Σ' X M A1 H HM). pose proof (nm_subst_le Σ Σ' X M A2 H HM). lia.
Qed.

Lemma mc_isvar_subst : forall M X A, is_var_f (subst_typ_in_typ M X A) = true -> is_var_f A = true.
Proof. intros M X A. destruct A; simpl; try discriminate; reflexivity. Qed.

Lemma mc_nma_subst : forall Σ Σ' X M B,
  (forall Z, Z <> X -> monov Σ Z = true -> monov Σ' Z = true) -> a_mono_typ Σ' M ->
  is_nm_arrow Σ' (subst_typ_in_typ M X B) = true -> is_nm_arrow Σ B = true.
Proof.
  intros Σ Σ' X M B H HM Hb. pose proof (nm_subst_le Σ Σ' X M B H HM) as L.
  pose proof (proj2 (nm_mono_iff _ _) HM) as HM0.
  destruct B; cbn [subst_typ_in_typ] in Hb; try (cbn in Hb; discriminate).
  - destruct (eq_var X0 X); [|cbn in Hb; discriminate].
    destruct M; try (cbn in Hb; discriminate).
    cbn [is_nm_arrow] in Hb. rewrite HM0 in Hb. discriminate.
  - cbn [subst_typ_in_typ] in L. cbn [is_nm_arrow] in *.
    apply Bool.negb_true_iff in Hb. apply Bool.negb_true_iff.
    apply Nat.eqb_neq in Hb. apply Nat.eqb_neq. lia.
Qed.

Lemma mc_wbonus_subst : forall Σ Σ' X M w,
  (forall Z, Z <> X -> monov Σ Z = true -> monov Σ' Z = true) -> a_mono_typ Σ' M ->
  wbonus Σ' (subst_typ_in_work M X w) <= wbonus Σ w.
Proof.
  intros Σ Σ' X M w H HM. destruct w; simpl; try lia.
  apply mc_bonus_bool.
  - destruct (is_var_f (subst_typ_in_typ M X A1)) eqn:E; [|reflexivity].
    apply mc_isvar_subst in E. rewrite E. reflexivity.
  - destruct (is_nm_arrow Σ' (subst_typ_in_typ M X A2)) eqn:E; [|reflexivity].
    apply (mc_nma_subst Σ Σ' X M A2 H HM) in E. rewrite E. reflexivity.
  - destruct (is_nm_arrow Σ' (subst_typ_in_typ M X A1)) eqn:E; [|reflexivity].
    apply (mc_nma_subst Σ Σ' X M A1 H HM) in E. rewrite E. reflexivity.
  - destruct (is_var_f (subst_typ_in_typ M X A2)) eqn:E; [|reflexivity].
    apply mc_isvar_subst in E. rewrite E. reflexivity.
Qed.

Lemma mc_wvar_subst : forall M X w, wvar (subst_typ_in_work M X w) <= wvar w.
Proof.
  intros M X w. destruct w; simpl; try lia.
  destruct A; simpl; try lia.
  destruct (eq_var X0 X); [destruct M|]; simpl; lia.
Qed.

Lemma mc_monov_move : forall Γ1 Γ2 X Y Z,
  monov (awl_to_aenv (aworklist_cons_var (awl_app Γ2 (aworklist_cons_var Γ1 X abind_etvar_empty)) Y abind_etvar_empty)) Z = true ->
  monov (awl_to_aenv (awl_app Γ2 (aworklist_cons_var (aworklist_cons_var Γ1 Y abind_etvar_empty) X abind_etvar_empty))) Z = true.
Proof.
  intros. simpl in H. rewrite mc_env_app in H. rewrite mc_env_app. simpl in H |- *. rewrite mc_monov_app in H |- *. simpl in H |- *.
  destruct (eq_var Z Y), (eq_var Z X), (monov (awl_to_aenv Γ2) Z), (monov (awl_to_aenv Γ1) Z);
    simpl in *; try discriminate; auto.
Qed.

Section mc_sec.
Arguments monov : simpl never.

Lemma mc_subst_main : forall Γ X M Γ1 Γ2, aworklist_subst Γ X M Γ1 Γ2 ->
  X `notin` ftvar_in_typ M -> nm (awl_to_aenv Γ) M = 0 ->
  Forall2 elt_le (elems (awl_app (subst_typ_in_aworklist M X Γ2) Γ1)) (elems Γ) /\
  c_bonus (awl_app (subst_typ_in_aworklist M X Γ2) Γ1) <= c_bonus Γ /\
  c_var (awl_app (subst_typ_in_aworklist M X Γ2) Γ1) <= c_var Γ /\
  c_etvar (awl_app (subst_typ_in_aworklist M X Γ2) Γ1) + 1 = c_etvar Γ /\
  (forall Z, Z <> X -> monov (awl_to_aenv Γ) Z = true ->
             monov (awl_to_aenv (awl_app (subst_typ_in_aworklist M X Γ2) Γ1)) Z = true) /\
  nm (awl_to_aenv (awl_app (subst_typ_in_aworklist M X Γ2) Γ1)) M = 0.
Proof.
  intros Γ X M Γ1 Γ2 H. induction H; intros HX Hm.
  - (* stop *)
    simpl in *. rewrite mc_nm_cons_notin in Hm by assumption.
    repeat split.
    + apply mc_Forall2_refl.
    + lia.
    + lia.
    + lia.
    + intros Z Hne Hz. rewrite mc_monov_cons_neq in Hz by assumption. exact Hz.
    + exact Hm.
  - (* var_stay *)
    simpl in Hm. rewrite mc_nm_cons_nomono in Hm by reflexivity.
    destruct (IHaworklist_subst HX Hm) as (P1 & P2 & P3 & P4 & P5 & P6).
    simpl. repeat split; auto.
    + intros Z Hne Hz. rewrite mc_monov_cons_nomono in * by reflexivity. auto.
    + rewrite mc_nm_cons_nomono by reflexivity. exact P6.
  - (* tvar_stay *)
    simpl in Hm. rewrite mc_nm_cons_notin in Hm by assumption.
    destruct (IHaworklist_subst HX Hm) as (P1 & P2 & P3 & P4 & P5 & P6).
    simpl. repeat split; auto.
    + intros Z Hne Hz. destruct (eq_var Z Y) as [->|Hn].
      * apply mc_monov_cons_mono; reflexivity.
      * rewrite mc_monov_cons_neq in * by assumption. auto.
    + rewrite mc_nm_cons_notin by assumption. exact P6.
  - (* stvar_stay *)
    simpl in Hm. rewrite mc_nm_cons_notin in Hm by assumption.
    destruct (IHaworklist_subst HX Hm) as (P1 & P2 & P3 & P4 & P5 & P6).
    simpl. repeat split; auto.
    + intros Z Hne Hz. rewrite mc_monov_cons_nomono in * by reflexivity. auto.
    + rewrite mc_nm_cons_notin by assumption. exact P6.
  - (* work_stay *)
    simpl in Hm.
    destruct (IHaworklist_subst HX Hm) as (P1 & P2 & P3 & P4 & P5 & P6).
    simpl. repeat split; auto.
    + apply Forall2_app; [|exact P1].
      apply mc_welems_subst; [exact P5 | apply nm_mono_iff; exact P6].
    + pose proof (mc_wbonus_subst (awl_to_aenv Γ) (awl_to_aenv (awl_app (subst_typ_in_aworklist A X Γ2) Γ1)) X A w P5 (proj1 (nm_mono_iff _ _) P6)). lia.
    + pose proof (mc_wvar_subst A X w). lia.
  - (* etvar_stay *)
    simpl in Hm. rewrite mc_nm_cons_notin in Hm by assumption.
    destruct (IHaworklist_subst HX Hm) as (P1 & P2 & P3 & P4 & P5 & P6).
    simpl. repeat split; auto.
    + intros Z Hne Hz. destruct (eq_var Z Y) as [->|Hn].
      * apply mc_monov_cons_mono; reflexivity.
      * rewrite mc_monov_cons_neq in * by assumption. auto.
    + rewrite mc_nm_cons_notin by assumption. exact P6.
  - (* etvar_move *)
    set (G := aworklist_cons_var (awl_app Γ2 (aworklist_cons_var Γ1 X abind_etvar_empty)) Y abind_etvar_empty) in *.
    set (G' := awl_app Γ2 (aworklist_cons_var (aworklist_cons_var Γ1 Y abind_etvar_empty) X abind_etvar_empty)).
    assert (Hmv : forall Z, monov (awl_to_aenv G) Z = true -> monov (awl_to_aenv G') Z = true)
      by (intro Z; apply mc_monov_move).
    assert (Hm' : nm (awl_to_aenv G') A = 0).
    { pose proof (nm_monov _ _ A Hmv). lia. }
    destruct (IHaworklist_subst HX Hm') as (P1 & P2 & P3 & P4 & P5 & P6).
    destruct (mc_app_mono Γ2 (aworklist_cons_var Γ1 X abind_etvar_empty)
                (aworklist_cons_var (aworklist_cons_var Γ1 Y abind_etvar_empty) X abind_etvar_empty))
      as (K1 & K2 & K3).
    { simpl. intros Z Hz. destruct (eq_var Z X) as [->|Hne]; [apply mc_monov_cons_mono; reflexivity | rewrite mc_monov_cons_neq in * by assumption; apply mc_monov_cons_mono_imp; assumption]. }
    { reflexivity. } { reflexivity. } { reflexivity. }
    assert (Hc : c_etvar G' = c_etvar G).
    { subst G G'. simpl. rewrite !mc_c_etvar_app. simpl. lia. }
    repeat split.
    + eapply mc_Forall2_trans; [exact P1|]. simpl. exact K1.
    + simpl in K2. simpl. lia.
    + simpl in K3. simpl. lia.
    + unfold G' in Hc. lia.
    + intros Z Hne Hz. apply P5; [exact Hne | apply Hmv; exact Hz].
    + exact P6.
Qed.
End mc_sec.

Lemma meas_subst : forall Γ X M Γ1 Γ2,
  aworklist_subst Γ X M Γ1 Γ2 ->
  a_mono_typ (awl_to_aenv Γ) M ->
  X \notin ftvar_in_typ M ->
  Forall2 elt_le (elems (awl_app (subst_typ_in_aworklist M X Γ2) Γ1)) (elems Γ) /\
  c_bonus (awl_app (subst_typ_in_aworklist M X Γ2) Γ1) <= c_bonus Γ /\
  c_var (awl_app (subst_typ_in_aworklist M X Γ2) Γ1) <= c_var Γ /\
  c_etvar (awl_app (subst_typ_in_aworklist M X Γ2) Γ1) + 1 = c_etvar Γ /\
  (forall Z, Z <> X -> monov (awl_to_aenv Γ) Z = true ->
             monov (awl_to_aenv (awl_app (subst_typ_in_aworklist M X Γ2) Γ1)) Z = true) /\
  a_mono_typ (awl_to_aenv (awl_app (subst_typ_in_aworklist M X Γ2) Γ1)) M.
Proof.
  intros Γ X M Γ1 Γ2 H Hm HX.
  destruct (mc_subst_main Γ X M Γ1 Γ2 H HX (proj2 (nm_mono_iff _ _) Hm)) as (H1 & H2 & H3 & H4 & H5 & H6).
  repeat split; auto. apply nm_mono_iff. exact H6.
Qed.


(* ======== module MeasSub ======== *)

(* ===== M-sub : measure decrease for subtyping rules ===== *)

Lemma msub_forall2_refl : forall l, Forall2 elt_le l l.
Proof. induction l; constructor; [left; reflexivity | assumption]. Qed.

Lemma msub_le_sub : forall a b, a <= b -> elt_le (0,0,0,a,0,0) (0,0,0,b,0,0).
Proof.
  intros a b H. destruct (Nat.eq_dec a b) as [->|Hne]; [left; reflexivity|].
  right. unfold elt_lt. lia.
Qed.

Lemma msub_monov_cons : forall Σ X b Z,
  monov Σ Z = true -> monov (X ~ b ++ Σ) Z = true.
Proof.
  intros Σ X b Z H. simpl. destruct (eq_var Z X); [rewrite H; apply Bool.orb_true_r | exact H].
Qed.

Lemma msub_nm_arrow : forall Σ A B,
  (nm Σ (typ_arrow A B) = 0 /\ nm Σ A + nm Σ B = 0) \/
  (nm Σ (typ_arrow A B) = nm Σ A + nm Σ B + 2 /\ nm Σ A + nm Σ B <> 0).
Proof.
  intros Σ A B. simpl. destruct (Nat.eqb_spec (nm Σ A + nm Σ B) 0); [left | right]; lia.
Qed.

Lemma msub_nmarr0 : forall Σ A, nm Σ A = 0 -> is_nm_arrow Σ A = false.
Proof. intros Σ A H. destruct A; try reflexivity. unfold is_nm_arrow. rewrite H. reflexivity. Qed.

Lemma msub_nmarr1 : forall Σ A1 A2, nm Σ (typ_arrow A1 A2) <> 0 -> is_nm_arrow Σ (typ_arrow A1 A2) = true.
Proof.
  intros Σ A1 A2 H. unfold is_nm_arrow. destruct (Nat.eqb_spec (nm Σ (typ_arrow A1 A2)) 0); [contradiction | reflexivity].
Qed.

Lemma msub_wbonus0 : forall Σ A B, nm Σ A + nm Σ B = 0 -> wbonus Σ (work_sub A B) = 0.
Proof.
  intros Σ A B H. simpl.
  rewrite (msub_nmarr0 Σ A) by lia. rewrite (msub_nmarr0 Σ B) by lia.
  destruct (is_var_f A), (is_var_f B); reflexivity.
Qed.

Lemma msub_subst_self : forall M X, subst_typ_in_typ M X (typ_var_f X) = M.
Proof. intros. simpl. destruct (X == X); [reflexivity | congruence]. Qed.

Lemma msub_lt_filter : forall Γ' Γ,
  filter (fun x => negb (is_zero x)) (elems Γ') = filter (fun x => negb (is_zero x)) (elems Γ) ->
  (c_bonus Γ' < c_bonus Γ \/
   (c_bonus Γ' = c_bonus Γ /\ (c_var Γ' < c_var Γ \/
    (c_var Γ' = c_var Γ /\ (c_etvar Γ' < c_etvar Γ \/
     (c_etvar Γ' = c_etvar Γ /\ c_size Γ' < c_size Γ)))))) ->
  lt_wl_def Γ' Γ.
Proof.
  intros Γ' Γ H C. unfold lt_wl_def, lt_meas, meas. rewrite H. simpl. right. split; [reflexivity | exact C].
Qed.

Lemma msub_zero_cons : forall Γ' Γ,
  lt_wl_def (cwk Γ' (work_sub typ_unit typ_unit)) Γ -> lt_wl_def Γ' Γ.
Proof.
  intros Γ' Γ H. unfold lt_wl_def, lt_meas in *.
  destruct (meas Γ) as [[[[a b] c] d] e].
  unfold meas in *. simpl in H |- *.
  destruct H as [H|[H1 H2]]; [left; exact H | right; split; [exact H1 | lia]].
Qed.

Lemma msub_strict_sub : forall Γ' Γ0 A B E',
  elems Γ' = E' ++ elems Γ0 ->
  0 < nm (awl_to_aenv Γ0) A + nm (awl_to_aenv Γ0) B ->
  (forall y, In y E' -> elt_lt y (0,0,0,nm (awl_to_aenv Γ0) A + nm (awl_to_aenv Γ0) B,0,0)) ->
  lt_wl_def Γ' (cwk Γ0 (work_sub A B)).
Proof.
  intros Γ' Γ0 A B E' H1 H2 H3.
  eapply (lt_wl_strict_forall2 Γ' (cwk Γ0 (work_sub A B)) (elems Γ0) (elems Γ0)
            [(0,0,0,nm (awl_to_aenv Γ0) A + nm (awl_to_aenv Γ0) B,0,0)] E').
  - exact H1.
  - reflexivity.
  - apply msub_forall2_refl.
  - exists (0,0,0,nm (awl_to_aenv Γ0) A + nm (awl_to_aenv Γ0) B,0,0). split; [left; reflexivity|].
    destruct (nm (awl_to_aenv Γ0) A + nm (awl_to_aenv Γ0) B); [lia | reflexivity].
  - intros y Hy. exists (0,0,0,nm (awl_to_aenv Γ0) A + nm (awl_to_aenv Γ0) B,0,0).
    split; [left; reflexivity | apply H3, Hy].
Qed.

Lemma msub_inv_stay : forall Γ0 w X M Γ1 Γ2,
  aworklist_subst (cwk Γ0 w) X M Γ1 Γ2 ->
  exists Γ2', Γ2 = cwk Γ2' w /\ aworklist_subst Γ0 X M Γ1 Γ2'.
Proof. intros. inversion H; subst. eauto. Qed.

(* ------------------------------------------------------------------ *)

Lemma lt_gc_var : forall Γ X b, lt_wl Γ (cvr Γ X b).
Proof.
  intros. unfold lt_wl. apply msub_lt_filter; [reflexivity|].
  destruct b; simpl; lia.
Qed.

Lemma lt_sub_top : forall Γ B1, lt_wl Γ (cwk Γ (work_sub B1 typ_top)).
Proof.
  intros. unfold lt_wl.
  apply (msub_strict_sub Γ Γ B1 typ_top nil); [reflexivity | simpl; lia | simpl; intros y []].
Qed.

Lemma lt_sub_bot : forall Γ A, lt_wl Γ (cwk Γ (work_sub typ_bot A)).
Proof.
  intros. unfold lt_wl.
  apply (msub_strict_sub Γ Γ typ_bot A nil); [reflexivity | simpl; lia | simpl; intros y []].
Qed.

Lemma lt_sub_unit : forall Γ, lt_wl Γ (cwk Γ (work_sub typ_unit typ_unit)).
Proof.
  intros. unfold lt_wl. apply msub_lt_filter; simpl; [reflexivity | lia].
Qed.

Lemma lt_sub_tvar : forall Γ X, lt_wl Γ (cwk Γ (work_sub (typ_var_f X) (typ_var_f X))).
Proof.
  intros. unfold lt_wl.
  destruct (monov (awl_to_aenv Γ) X) eqn:Hm.
  - apply msub_lt_filter; simpl; [rewrite Hm; simpl; reflexivity | lia].
  - apply (msub_strict_sub Γ Γ (typ_var_f X) (typ_var_f X) nil);
      [reflexivity | simpl; rewrite Hm; lia | simpl; intros y []].
Qed.

Lemma lt_subarrow : forall Γ B1 B2 A1 A2,
  lt_wl (cwk (cwk Γ (work_sub A1 B1)) (work_sub B2 A2)) (cwk Γ (work_sub (typ_arrow B1 B2) (typ_arrow A1 A2))).
Proof.
  intros. unfold lt_wl.
  pose proof (msub_nm_arrow (awl_to_aenv Γ) B1 B2) as H1.
  pose proof (msub_nm_arrow (awl_to_aenv Γ) A1 A2) as H2.
  destruct (Nat.eq_dec (nm (awl_to_aenv Γ) B1 + nm (awl_to_aenv Γ) B2 + nm (awl_to_aenv Γ) A1 + nm (awl_to_aenv Γ) A2) 0) as [Hz|Hnz].
  - assert (e1 : nm (awl_to_aenv Γ) B1 = 0) by lia.
    assert (e2 : nm (awl_to_aenv Γ) B2 = 0) by lia.
    assert (e3 : nm (awl_to_aenv Γ) A1 = 0) by lia.
    assert (e4 : nm (awl_to_aenv Γ) A2 = 0) by lia.
    assert (e5 : nm (awl_to_aenv Γ) (typ_arrow B1 B2) = 0) by lia.
    assert (e6 : nm (awl_to_aenv Γ) (typ_arrow A1 A2) = 0) by lia.
    pose proof (msub_wbonus0 (awl_to_aenv Γ) A1 B1 ltac:(lia)) as w1.
    pose proof (msub_wbonus0 (awl_to_aenv Γ) B2 A2 ltac:(lia)) as w2.
    apply msub_lt_filter.
    + cbn [elems welems awl_to_aenv]. rewrite e1, e2, e3, e4, e5, e6. simpl. reflexivity.
    + cbn [c_bonus c_var c_etvar c_size awl_to_aenv wvar typ_size]. 
      rewrite w1, w2. generalize (wbonus (awl_to_aenv Γ) (work_sub (typ_arrow B1 B2) (typ_arrow A1 A2))).
      intro. lia.
  - apply (msub_strict_sub _ Γ (typ_arrow B1 B2) (typ_arrow A1 A2)
      ((0,0,0,nm (awl_to_aenv Γ) B2 + nm (awl_to_aenv Γ) A2,0,0) :: (0,0,0,nm (awl_to_aenv Γ) A1 + nm (awl_to_aenv Γ) B1,0,0) :: nil)).
    + reflexivity.
    + lia.
    + intros y Hy. simpl in Hy. destruct Hy as [<-|[<-|[]]]; unfold elt_lt; lia.
Qed.

Lemma lt_sub_alll : forall Γ X B1 A1,
  lt_wl (cwk (cvr Γ X abind_etvar_empty) (work_sub (open_typ_wrt_typ B1 (typ_var_f X)) A1)) (cwk Γ (work_sub (typ_all B1) A1)).
Proof.
  intros. unfold lt_wl.
  pose proof (nm_open_var_le (awl_to_aenv Γ) (X ~ abind_etvar_empty ++ awl_to_aenv Γ) X B1
                (fun Z => msub_monov_cons _ X _ Z)) as H1.
  pose proof (nm_monov (awl_to_aenv Γ) (X ~ abind_etvar_empty ++ awl_to_aenv Γ) A1
                (fun Z => msub_monov_cons _ X _ Z)) as H2.
  apply (msub_strict_sub _ Γ (typ_all B1) A1
    [(0,0,0,nm (X ~ abind_etvar_empty ++ awl_to_aenv Γ) (open_typ_wrt_typ B1 (typ_var_f X)) + nm (X ~ abind_etvar_empty ++ awl_to_aenv Γ) A1,0,0)]).
  - reflexivity.
  - simpl. lia.
  - intros y Hy. simpl in Hy. destruct Hy as [<-|[]]. simpl nm. simpl in H1, H2. unfold elt_lt. lia.
Qed.

Lemma lt_sub_all : forall Γ X B1 A1,
  lt_wl (cwk (cvr Γ X abind_stvar_empty) (work_sub (open_typ_wrt_typ B1 (typ_var_f X)) (open_typ_wrt_typ A1 (typ_var_f X))))
        (cwk Γ (work_sub (typ_all B1) (typ_all A1))).
Proof.
  intros. unfold lt_wl.
  pose proof (nm_open_var_le (awl_to_aenv Γ) (X ~ abind_stvar_empty ++ awl_to_aenv Γ) X B1
                (fun Z => msub_monov_cons _ X _ Z)) as H1.
  pose proof (nm_open_var_le (awl_to_aenv Γ) (X ~ abind_stvar_empty ++ awl_to_aenv Γ) X A1
                (fun Z => msub_monov_cons _ X _ Z)) as H2.
  apply (msub_strict_sub _ Γ (typ_all B1) (typ_all A1)
    [(0,0,0,nm (X ~ abind_stvar_empty ++ awl_to_aenv Γ) (open_typ_wrt_typ B1 (typ_var_f X)) + nm (X ~ abind_stvar_empty ++ awl_to_aenv Γ) (open_typ_wrt_typ A1 (typ_var_f X)),0,0)]).
  - reflexivity.
  - simpl. lia.
  - intros y Hy. simpl in Hy. destruct Hy as [<-|[]]. simpl nm. simpl in H1, H2. unfold elt_lt. lia.
Qed.

Lemma lt_sub_intersection1 : forall Γ A1 B1 B2,
  lt_wl (cwk (cwk Γ (work_sub A1 B1)) (work_sub A1 B2)) (cwk Γ (work_sub A1 (typ_intersection B1 B2))).
Proof.
  intros. unfold lt_wl.
  apply (msub_strict_sub _ Γ A1 (typ_intersection B1 B2)
    ((0,0,0,nm (awl_to_aenv Γ) A1 + nm (awl_to_aenv Γ) B2,0,0) :: (0,0,0,nm (awl_to_aenv Γ) A1 + nm (awl_to_aenv Γ) B1,0,0) :: nil)).
  - reflexivity.
  - simpl. lia.
  - intros y Hy. simpl in Hy. destruct Hy as [<-|[<-|[]]]; simpl nm; unfold elt_lt; lia.
Qed.

Lemma lt_sub_intersection2 : forall Γ B1 B2 A1,
  lt_wl (cwk Γ (work_sub B1 A1)) (cwk Γ (work_sub (typ_intersection B1 B2) A1)).
Proof.
  intros. unfold lt_wl.
  apply (msub_strict_sub _ Γ (typ_intersection B1 B2) A1
    [(0,0,0,nm (awl_to_aenv Γ) B1 + nm (awl_to_aenv Γ) A1,0,0)]).
  - reflexivity.
  - simpl. lia.
  - intros y Hy. simpl in Hy. destruct Hy as [<-|[]]; simpl nm; unfold elt_lt; lia.
Qed.

Lemma lt_sub_intersection3 : forall Γ B1 B2 A1,
  lt_wl (cwk Γ (work_sub B2 A1)) (cwk Γ (work_sub (typ_intersection B1 B2) A1)).
Proof.
  intros. unfold lt_wl.
  apply (msub_strict_sub _ Γ (typ_intersection B1 B2) A1
    [(0,0,0,nm (awl_to_aenv Γ) B2 + nm (awl_to_aenv Γ) A1,0,0)]).
  - reflexivity.
  - simpl. lia.
  - intros y Hy. simpl in Hy. destruct Hy as [<-|[]]; simpl nm; unfold elt_lt; lia.
Qed.

Lemma lt_sub_union1 : forall Γ B1 A1 A2,
  lt_wl (cwk Γ (work_sub B1 A1)) (cwk Γ (work_sub B1 (typ_union A1 A2))).
Proof.
  intros. unfold lt_wl.
  apply (msub_strict_sub _ Γ B1 (typ_union A1 A2)
    [(0,0,0,nm (awl_to_aenv Γ) B1 + nm (awl_to_aenv Γ) A1,0,0)]).
  - reflexivity.
  - simpl. lia.
  - intros y Hy. simpl in Hy. destruct Hy as [<-|[]]; simpl nm; unfold elt_lt; lia.
Qed.

Lemma lt_sub_union2 : forall Γ B1 A1 A2,
  lt_wl (cwk Γ (work_sub B1 A2)) (cwk Γ (work_sub B1 (typ_union A1 A2))).
Proof.
  intros. unfold lt_wl.
  apply (msub_strict_sub _ Γ B1 (typ_union A1 A2)
    [(0,0,0,nm (awl_to_aenv Γ) B1 + nm (awl_to_aenv Γ) A2,0,0)]).
  - reflexivity.
  - simpl. lia.
  - intros y Hy. simpl in Hy. destruct Hy as [<-|[]]; simpl nm; unfold elt_lt; lia.
Qed.

Lemma lt_sub_union3 : forall Γ B1 B2 A1,
  lt_wl (cwk (cwk Γ (work_sub B1 A1)) (work_sub B2 A1)) (cwk Γ (work_sub (typ_union B1 B2) A1)).
Proof.
  intros. unfold lt_wl.
  apply (msub_strict_sub _ Γ (typ_union B1 B2) A1
    ((0,0,0,nm (awl_to_aenv Γ) B2 + nm (awl_to_aenv Γ) A1,0,0) :: (0,0,0,nm (awl_to_aenv Γ) B1 + nm (awl_to_aenv Γ) A1,0,0) :: nil)).
  - reflexivity.
  - simpl. lia.
  - intros y Hy. simpl in Hy. destruct Hy as [<-|[<-|[]]]; simpl nm; unfold elt_lt; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* rules involving aworklist_subst *)

Lemma msub_arrow_fresh : forall Γ X X1 X2,
  binds X abind_etvar_empty (awl_to_aenv Γ) ->
  X1 \notin dom (awl_to_aenv Γ) -> X2 \notin dom (awl_to_aenv Γ) ->
  X \notin ftvar_in_typ (typ_arrow (typ_var_f X1) (typ_var_f X2)).
Proof.
  intros Γ X X1 X2 Hb H1 H2. apply binds_In in Hb. simpl. fsetdec.
Qed.

Lemma msub_arrow_mono : forall Γ X1 X2,
  X1 <> X2 ->
  a_mono_typ (awl_to_aenv (cvr (cvr Γ X1 abind_etvar_empty) X2 abind_etvar_empty))
             (typ_arrow (typ_var_f X1) (typ_var_f X2)).
Proof.
  intros. constructor; apply a_mono_typ__etvar; unfold binds; simpl; tauto.
Qed.

Lemma msub_monov_cons2 : forall Γ X1 X2 b1 b2 Z,
  monov (awl_to_aenv Γ) Z = true ->
  monov (awl_to_aenv (cvr (cvr Γ X1 b1) X2 b2)) Z = true.
Proof. intros. change (monov (X2 ~ b2 ++ (X1 ~ b1 ++ awl_to_aenv Γ)) Z = true). apply msub_monov_cons. apply msub_monov_cons. exact H. Qed.

Lemma lt_sub_arrow1 : forall Γ X X1 X2 A1 A2 Γ1 Γ2,
  binds X abind_etvar_empty (awl_to_aenv Γ) ->
  (a_mono_typ (awl_to_aenv Γ) (typ_arrow A1 A2) -> False) ->
  X1 <> X2 -> X1 \notin dom (awl_to_aenv Γ) -> X2 \notin dom (awl_to_aenv Γ) ->
  aworklist_subst (cwk (cvr (cvr Γ X1 abind_etvar_empty) X2 abind_etvar_empty) (work_sub (typ_var_f X) (typ_arrow A1 A2))) X (typ_arrow (typ_var_f X1) (typ_var_f X2)) Γ1 Γ2 ->
  lt_wl (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X Γ2) Γ1) (cwk Γ (work_sub (typ_var_f X) (typ_arrow A1 A2))).
Proof.
  intros Γ X X1 X2 A1 A2 Γ1 Γ2 Hb Hnm Hne H1 H2 Hs. unfold lt_wl.
  apply msub_inv_stay in Hs as [Γ2' [-> Hs]].
  pose proof (meas_subst _ _ _ _ _ Hs (msub_arrow_mono Γ X1 X2 Hne) (msub_arrow_fresh Γ X X1 X2 Hb H1 H2))
    as (F & B & V & Et & Mv & Mo).
  assert (Hnz : nm (awl_to_aenv Γ) (typ_arrow A1 A2) <> 0).
  { intro H. apply Hnm. apply nm_mono_iff. exact H. }
  assert (Hmv : monov (awl_to_aenv Γ) X = true) by (apply monov_iff; right; exact Hb).
  assert (Hle := nm_subst_le (awl_to_aenv Γ) _ X (typ_arrow (typ_var_f X1) (typ_var_f X2)) (typ_arrow A1 A2)
                   (fun Z _ HZ => Mv Z ltac:(auto) (msub_monov_cons2 Γ X1 X2 _ _ Z HZ)) Mo).
  assert (Hle2 := nm_subst_le (awl_to_aenv Γ) _ X (typ_arrow (typ_var_f X1) (typ_var_f X2)) (typ_var_f X)
                   (fun Z _ HZ => Mv Z ltac:(auto) (msub_monov_cons2 Γ X1 X2 _ _ Z HZ)) Mo).
  assert (Hwb : wbonus (awl_to_aenv Γ) (work_sub (typ_var_f X) (typ_arrow A1 A2)) = 1).
  { unfold wbonus. rewrite (msub_nmarr1 _ _ _ Hnz). reflexivity. }
  cbn [awl_app subst_typ_in_aworklist subst_typ_in_work].
  rewrite msub_subst_self.
  rewrite msub_subst_self in Hle2.
  assert (Hwb2 : wbonus (awl_to_aenv (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X Γ2') Γ1)) (work_sub (typ_arrow (typ_var_f X1) (typ_var_f X2)) (subst_typ_in_typ (typ_arrow (typ_var_f X1) (typ_var_f X2)) X (typ_arrow A1 A2))) = 0).
  { simpl. rewrite ?Bool.andb_false_r. reflexivity. }
  apply lt_wl_forall2.
  - cbn [elems welems app]. constructor.
    + apply msub_le_sub. lia.
    + exact F.
  - cbn [c_bonus c_var c_etvar c_size]. cbn in B. rewrite Hwb, Hwb2. lia.
Qed.

Lemma lt_sub_arrow2 : forall Γ X X1 X2 A1 A2 Γ1 Γ2,
  binds X abind_etvar_empty (awl_to_aenv Γ) ->
  (a_mono_typ (awl_to_aenv Γ) (typ_arrow A1 A2) -> False) ->
  X1 <> X2 -> X1 \notin dom (awl_to_aenv Γ) -> X2 \notin dom (awl_to_aenv Γ) ->
  aworklist_subst (cwk (cvr (cvr Γ X1 abind_etvar_empty) X2 abind_etvar_empty) (work_sub (typ_arrow A1 A2) (typ_var_f X))) X (typ_arrow (typ_var_f X1) (typ_var_f X2)) Γ1 Γ2 ->
  lt_wl (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X Γ2) Γ1) (cwk Γ (work_sub (typ_arrow A1 A2) (typ_var_f X))).
Proof.
  intros Γ X X1 X2 A1 A2 Γ1 Γ2 Hb Hnm Hne H1 H2 Hs. unfold lt_wl.
  apply msub_inv_stay in Hs as [Γ2' [-> Hs]].
  pose proof (meas_subst _ _ _ _ _ Hs (msub_arrow_mono Γ X1 X2 Hne) (msub_arrow_fresh Γ X X1 X2 Hb H1 H2))
    as (F & B & V & Et & Mv & Mo).
  assert (Hnz : nm (awl_to_aenv Γ) (typ_arrow A1 A2) <> 0).
  { intro H. apply Hnm. apply nm_mono_iff. exact H. }
  assert (Hle := nm_subst_le (awl_to_aenv Γ) _ X (typ_arrow (typ_var_f X1) (typ_var_f X2)) (typ_arrow A1 A2)
                   (fun Z _ HZ => Mv Z ltac:(auto) (msub_monov_cons2 Γ X1 X2 _ _ Z HZ)) Mo).
  assert (Hle2 := nm_subst_le (awl_to_aenv Γ) _ X (typ_arrow (typ_var_f X1) (typ_var_f X2)) (typ_var_f X)
                   (fun Z _ HZ => Mv Z ltac:(auto) (msub_monov_cons2 Γ X1 X2 _ _ Z HZ)) Mo).
  assert (Hwb : wbonus (awl_to_aenv Γ) (work_sub (typ_arrow A1 A2) (typ_var_f X)) = 1).
  { unfold wbonus. rewrite (msub_nmarr1 _ _ _ Hnz). reflexivity. }
  cbn [awl_app subst_typ_in_aworklist subst_typ_in_work].
  rewrite msub_subst_self.
  rewrite msub_subst_self in Hle2.
  assert (Hwb2 : wbonus (awl_to_aenv (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X Γ2') Γ1)) (work_sub (subst_typ_in_typ (typ_arrow (typ_var_f X1) (typ_var_f X2)) X (typ_arrow A1 A2)) (typ_arrow (typ_var_f X1) (typ_var_f X2))) = 0).
  { simpl. rewrite ?Bool.andb_false_r. reflexivity. }
  apply lt_wl_forall2.
  - cbn [elems welems app]. constructor.
    + apply msub_le_sub. lia.
    + exact F.
  - cbn [c_bonus c_var c_etvar c_size]. cbn in B. rewrite Hwb, Hwb2. lia.
Qed.

Lemma lt_sub_etvarmono1 : forall Γ Γ1 Γ2 X A,
  binds X abind_etvar_empty (awl_to_aenv Γ) ->
  a_mono_typ (awl_to_aenv Γ) A ->
  X \notin ftvar_in_typ A ->
  aworklist_subst Γ X A Γ1 Γ2 ->
  lt_wl (awl_app (subst_typ_in_aworklist A X Γ2) Γ1) (cwk Γ (work_sub A (typ_var_f X))).
Proof.
  intros Γ Γ1 Γ2 X A Hb Hm Hf Hs. unfold lt_wl.
  pose proof (meas_subst _ _ _ _ _ Hs Hm Hf) as (F & B & V & Et & Mv & Mo).
  assert (e1 : nm (awl_to_aenv Γ) A = 0) by (apply nm_mono_iff; exact Hm).
  assert (e2 : nm (awl_to_aenv Γ) (typ_var_f X) = 0).
  { simpl. rewrite (proj2 (monov_iff _ _) (or_intror Hb)). reflexivity. }
  apply msub_zero_cons. apply lt_wl_forall2.
  - cbn [elems welems app]. constructor.
    + left. rewrite e1, e2. simpl. reflexivity.
    + exact F.
  - cbn [c_bonus c_var c_etvar c_size wvar]. simpl wbonus. generalize (wbonus (awl_to_aenv Γ) (work_sub A (typ_var_f X))). intro. lia.
Qed.

Lemma lt_sub_etvarmono2 : forall Γ Γ1 Γ2 X B,
  binds X abind_etvar_empty (awl_to_aenv Γ) ->
  a_mono_typ (awl_to_aenv Γ) B ->
  X \notin ftvar_in_typ B ->
  aworklist_subst Γ X B Γ1 Γ2 ->
  lt_wl (awl_app (subst_typ_in_aworklist B X Γ2) Γ1) (cwk Γ (work_sub (typ_var_f X) B)).
Proof.
  intros Γ Γ1 Γ2 X B Hb Hm Hf Hs. unfold lt_wl.
  pose proof (meas_subst _ _ _ _ _ Hs Hm Hf) as (F & B' & V & Et & Mv & Mo).
  assert (e1 : nm (awl_to_aenv Γ) B = 0) by (apply nm_mono_iff; exact Hm).
  assert (e2 : nm (awl_to_aenv Γ) (typ_var_f X) = 0).
  { simpl. rewrite (proj2 (monov_iff _ _) (or_intror Hb)). reflexivity. }
  apply msub_zero_cons. apply lt_wl_forall2.
  - cbn [elems welems app]. constructor.
    + left. rewrite e1, e2. simpl. reflexivity.
    + exact F.
  - cbn [c_bonus c_var c_etvar c_size wvar]. simpl wbonus. generalize (wbonus (awl_to_aenv Γ) (work_sub (typ_var_f X) B)). intro. lia.
Qed.


(* ======== module MeasPipe ======== *)

(* ================================================================== *)
(* M-pipe : measure decrease for the pipeline (non-subtyping) rules     *)
(* ================================================================== *)

(* ---------- small lemmas ---------- *)

Lemma mp_size_open_exp_rec : forall e k x,
  exp_size (open_exp_wrt_exp_rec k (exp_var_f x) e) = exp_size e.
Proof.
  induction e; intros k y; simpl;
    first [ reflexivity
          | rewrite IHe1, IHe2; reflexivity
          | rewrite IHe; reflexivity
          | destruct (lt_eq_lt_dec n k) as [[|]|]; reflexivity ].
Qed.

Lemma mp_size_open_exp : forall e x,
  exp_size (open_exp_wrt_exp e (exp_var_f x)) = exp_size e.
Proof. intros; apply mp_size_open_exp_rec. Qed.

Lemma mp_size_open_typ_rec : forall e k A,
  exp_size (open_exp_wrt_typ_rec k A e) = exp_size e.
Proof.
  induction e; intros k B0; simpl;
    first [ reflexivity
          | rewrite IHe1, IHe2; reflexivity
          | rewrite IHe; reflexivity ].
Qed.

Lemma mp_size_open_typ : forall e X,
  exp_size (open_exp_wrt_typ e (typ_var_f X)) = exp_size e.
Proof. intros; apply mp_size_open_typ_rec. Qed.

Lemma mp_pw_open_rec : forall A k X,
  pw (open_typ_wrt_typ_rec k (typ_var_f X) A) = pw A.
Proof.
  induction A; intros k Y; simpl;
    first [ reflexivity
          | rewrite IHA1, IHA2; reflexivity
          | rewrite IHA; reflexivity
          | destruct (lt_eq_lt_dec n k) as [[|]|]; reflexivity ].
Qed.

Lemma mp_bt_open_rec : forall A k X,
  bt (open_typ_wrt_typ_rec k (typ_var_f X) A) = bt A.
Proof.
  induction A; intros k Y; simpl;
    first [ reflexivity
          | rewrite IHA1, IHA2; reflexivity
          | rewrite IHA; reflexivity
          | destruct (lt_eq_lt_dec n k) as [[|]|]; reflexivity ].
Qed.

Lemma mp_pw_open : forall A X, pw (open_typ_wrt_typ A (typ_var_f X)) = pw A.
Proof. intros; apply mp_pw_open_rec. Qed.

Lemma mp_bt_open : forall A X, bt (open_typ_wrt_typ A (typ_var_f X)) = bt A.
Proof. intros; apply mp_bt_open_rec. Qed.

Lemma mp_elt_le_refl : forall x, elt_le x x.
Proof. intros; left; reflexivity. Qed.

Lemma mp_f2_refl : forall l, Forall2 elt_le l l.
Proof. induction l; constructor; [apply mp_elt_le_refl | assumption]. Qed.

Lemma mp_isz_false : forall a b c d e f,
  (a <> 0 \/ b <> 0 \/ c <> 0 \/ d <> 0 \/ e <> 0 \/ f <> 0) ->
  is_zero (a,b,c,d,e,f) = false.
Proof.
  intros a b c d e f H.
  destruct a, b, c, d, e, f; simpl; try reflexivity; exfalso; destruct H as [H|[H|[H|[H|[H|H]]]]]; congruence.
Qed.

Lemma mp_nz_tl : forall (l:list elt) a (P:elt -> Prop),
  (exists x, In x l /\ P x) -> exists x, In x (a::l) /\ P x.
Proof. intros l a P [x [H1 H2]]; exists x; split; [right; assumption | assumption]. Qed.

(* ---------- tactics ---------- *)

Ltac mp_isnz := apply mp_isz_false; lia.

Ltac mp_nz :=
  match goal with
  | |- exists x, In x (?a :: ?l) /\ _ =>
      first [ (exists a; split; [ left; reflexivity | mp_isnz ])
            | (apply mp_nz_tl; mp_nz) ]
  end.

Ltac mp_pick :=
  match goal with
  | |- exists x, In x (?a :: ?l) /\ _ =>
      first [ (exists a; split; [ left; reflexivity | cbv [elt_lt]; lia ])
            | (apply mp_nz_tl; mp_pick) ]
  end.

Ltac mp_mem :=
  let y := fresh "y" in let Hy := fresh "Hy" in
  intros y Hy; cbn [In] in Hy;
  repeat (destruct Hy as [<-|Hy]);
  try contradiction; mp_pick.

(* E : removed block, E' : added block, R' / R : the (equal) suffixes *)
Ltac mp_strict E E' R' R :=
  unfold lt_wl;
  refine (lt_wl_strict_forall2 _ _ R' R E E' _ _ _ _ _);
  [ reflexivity | reflexivity | apply mp_f2_refl | mp_nz | mp_mem ].


(* same, with a given Forall2 hypothesis between the suffixes *)
Ltac mp_strict_f E E' R' R Hf :=
  unfold lt_wl;
  refine (lt_wl_strict_forall2 _ _ R' R E E' _ _ Hf _ _);
  [ reflexivity | reflexivity | mp_nz | mp_mem ].
(* ---------- checking ---------- *)

Lemma lt_chk_sub : forall Γ e A1,
  lt_wl (cwk Γ (work_infer e (conts_sub A1))) (cwk Γ (work_check e A1)).
Proof.
  intros.
  mp_strict ((4 * exp_size e + 1, 0, 0, gs A1, 0, 0) :: nil)
            ((4 * exp_size e, 0, 0, 0, 0, 0) :: nil)
            (elems Γ) (elems Γ).
Qed.

Lemma lt_chk_absarrow : forall Γ x e A1 A2,
  lt_wl (cwk (cvr Γ x (abind_var_typ A1)) (work_check (open_exp_wrt_exp e (exp_var_f x)) A2)) (cwk Γ (work_check (exp_abs e) (typ_arrow A1 A2))).
Proof.
  intros. pose proof (mp_size_open_exp e x).
  mp_strict ((4 * (exp_size e + 1) + 1, 0, 0, 0, 0, 0) :: nil)
            ((4 * exp_size (open_exp_wrt_exp e (exp_var_f x)) + 1, 0, 0, gs A2, 0, 0) :: nil)
            (elems Γ) (elems Γ).
Qed.

Lemma lt_chk_abstop : forall Γ x e,
  lt_wl (cwk (cvr Γ x (abind_var_typ typ_bot)) (work_check (open_exp_wrt_exp e (exp_var_f x)) typ_top)) (cwk Γ (work_check (exp_abs e) typ_top)).
Proof.
  intros. pose proof (mp_size_open_exp e x).
  mp_strict ((4 * (exp_size e + 1) + 1, 0, 0, 0, 0, 0) :: nil)
            ((4 * exp_size (open_exp_wrt_exp e (exp_var_f x)) + 1, 0, 0, 0, 0, 0) :: nil)
            (elems Γ) (elems Γ).
Qed.

Lemma lt_chk_inter : forall Γ e A1 A2,
  lt_wl (cwk (cwk Γ (work_check e A1)) (work_check e A2)) (cwk Γ (work_check e (typ_intersection A1 A2))).
Proof.
  intros.
  mp_strict ((4 * exp_size e + 1, 0, 0, gs A1 + gs A2 + 1, 0, 0) :: nil)
            ((4 * exp_size e + 1, 0, 0, gs A2, 0, 0) :: (4 * exp_size e + 1, 0, 0, gs A1, 0, 0) :: nil)
            (elems Γ) (elems Γ).
Qed.

Lemma lt_chk_union1 : forall Γ e A1 A2,
  lt_wl (cwk Γ (work_check e A1)) (cwk Γ (work_check e (typ_union A1 A2))).
Proof.
  intros.
  mp_strict ((4 * exp_size e + 1, 0, 0, gs A1 + gs A2 + 1, 0, 0) :: nil)
            ((4 * exp_size e + 1, 0, 0, gs A1, 0, 0) :: nil)
            (elems Γ) (elems Γ).
Qed.

Lemma lt_chk_union2 : forall Γ e A1 A2,
  lt_wl (cwk Γ (work_check e A2)) (cwk Γ (work_check e (typ_union A1 A2))).
Proof.
  intros.
  mp_strict ((4 * exp_size e + 1, 0, 0, gs A1 + gs A2 + 1, 0, 0) :: nil)
            ((4 * exp_size e + 1, 0, 0, gs A2, 0, 0) :: nil)
            (elems Γ) (elems Γ).
Qed.

(* ---------- inference ---------- *)

Lemma lt_inf_var : forall Γ x cs A,
  lt_wl (cwk Γ (work_applys cs A)) (cwk Γ (work_infer (exp_var_f x) cs)).
Proof.
  intros.
  mp_strict ((4 * 1, 0, 0, 0, 0, 0) :: nil)
            ((0, Dc cs, 1, Wc cs, 1, 0) :: nil)
            (frc cs ++ elems Γ) (frc cs ++ elems Γ).
Qed.

Lemma lt_inf_anno : forall Γ e A cs,
  lt_wl (cwk (cwk Γ (work_applys cs A)) (work_check e A)) (cwk Γ (work_infer (exp_anno e A) cs)).
Proof.
  intros.
  mp_strict ((4 * (exp_size e + 1), 0, 0, 0, 0, 0) :: nil)
            ((4 * exp_size e + 1, 0, 0, gs A, 0, 0) :: (0, Dc cs, 1, Wc cs, 1, 0) :: nil)
            (frc cs ++ elems Γ) (frc cs ++ elems Γ).
Qed.

Lemma lt_inf_tabs : forall Γ X e A cs,
  lt_wl (cwk (cvr (cwk Γ (work_applys cs (typ_all A))) X abind_tvar_empty) (work_check (open_exp_wrt_typ e (typ_var_f X)) (open_typ_wrt_typ A (typ_var_f X))))
        (cwk Γ (work_infer (exp_tabs (exp_anno e A)) cs)).
Proof.
  intros. pose proof (mp_size_open_typ e X).
  mp_strict ((4 * (exp_size e + 1 + 1), 0, 0, 0, 0, 0) :: nil)
            ((4 * exp_size (open_exp_wrt_typ e (typ_var_f X)) + 1, 0, 0, gs (open_typ_wrt_typ A (typ_var_f X)), 0, 0)
               :: (0, Dc cs, 1, Wc cs, 1, 0) :: nil)
            (frc cs ++ elems Γ) (frc cs ++ elems Γ).
Qed.

Lemma lt_inf_abs_mono : forall Γ x X1 X2 e cs,
  lt_wl (cwk (cvr (cwk (cvr (cvr Γ X1 abind_etvar_empty) X2 abind_etvar_empty) (work_applys cs (typ_arrow (typ_var_f X1) (typ_var_f X2)))) x (abind_var_typ (typ_var_f X1))) (work_check (open_exp_wrt_exp e (exp_var_f x)) (typ_var_f X2)))
        (cwk Γ (work_infer (exp_abs e) cs)).
Proof.
  intros. pose proof (mp_size_open_exp e x).
  mp_strict ((4 * (exp_size e + 1), 0, 0, 0, 0, 0) :: nil)
            ((4 * exp_size (open_exp_wrt_exp e (exp_var_f x)) + 1, 0, 0, 0, 0, 0)
               :: (0, Dc cs, 1, Wc cs, 1, 0) :: nil)
            (frc cs ++ elems Γ) (frc cs ++ elems Γ).
Qed.

Lemma lt_inf_unit : forall Γ cs,
  lt_wl (cwk Γ (work_applys cs typ_unit)) (cwk Γ (work_infer exp_unit cs)).
Proof.
  intros.
  mp_strict ((4 * 1, 0, 0, 0, 0, 0) :: nil)
            ((0, Dc cs, 1, Wc cs, 1, 0) :: nil)
            (frc cs ++ elems Γ) (frc cs ++ elems Γ).
Qed.

Lemma lt_inf_app : forall Γ e1 e2 cs,
  lt_wl (cwk Γ (work_infer e1 (conts_infabs (contd_infapp e2 cs)))) (cwk Γ (work_infer (exp_app e1 e2) cs)).
Proof.
  intros.
  mp_strict ((4 * (exp_size e1 + exp_size e2 + 1), 0, 0, 0, 0, 0) :: nil)
            ((4 * exp_size e1, 0, 0, 0, 0, 0) :: (4 * exp_size e2 + 3, 0, 0, 0, 0, 0) :: nil)
            (frc cs ++ elems Γ) (frc cs ++ elems Γ).
Qed.

Lemma lt_infapp : forall Γ A B e cs,
  lt_wl (cwk (cwk Γ (work_applys cs B)) (work_check e A)) (cwk Γ (work_infapp A B e cs)).
Proof.
  intros.
  mp_strict ((4 * exp_size e + 2, 0, 0, 0, 0, 0) :: nil)
            ((4 * exp_size e + 1, 0, 0, gs A, 0, 0) :: (0, Dc cs, 1, Wc cs, 1, 0) :: nil)
            (frc cs ++ elems Γ) (frc cs ++ elems Γ).
Qed.

(* ---------- infabs ---------- *)

Lemma lt_infabs_arr : forall Γ A B cd,
  lt_wl (cwk Γ (work_applyd cd A B)) (cwk Γ (work_infabs (typ_arrow A B) cd)).
Proof.
  intros.
  mp_strict ((0, Dd cd, 2, 0, pw A + pw B, 0) :: nil)
            ((0, Dd cd, 1, Wd cd, 1, 0) :: nil)
            (frd cd ++ elems Γ) (frd cd ++ elems Γ).
Qed.

Lemma lt_infabs_bot : forall Γ cd,
  lt_wl (cwk Γ (work_infabs (typ_arrow typ_top typ_bot) cd)) (cwk Γ (work_infabs typ_bot cd)).
Proof.
  intros.
  mp_strict ((0, Dd cd, 2, 1, 0, 0) :: nil)
            ((0, Dd cd, 2, 0, 0, 0) :: nil)
            (frd cd ++ elems Γ) (frd cd ++ elems Γ).
Qed.

Lemma lt_infabs_all : forall Γ X A cd,
  lt_wl (cwk (cvr Γ X abind_etvar_empty) (work_infabs (open_typ_wrt_typ A (typ_var_f X)) cd)) (cwk Γ (work_infabs (typ_all A) cd)).
Proof.
  intros. pose proof (mp_pw_open A X). pose proof (mp_bt_open A X).
  mp_strict ((0, Dd cd, 2, bt A, pw A + 1, 0) :: nil)
            ((0, Dd cd, 2, bt (open_typ_wrt_typ A (typ_var_f X)), pw (open_typ_wrt_typ A (typ_var_f X)), 0) :: nil)
            (frd cd ++ elems Γ) (frd cd ++ elems Γ).
Qed.

Lemma lt_infabs_inter1 : forall Γ A1 A2 cd,
  lt_wl (cwk Γ (work_infabs A1 cd)) (cwk Γ (work_infabs (typ_intersection A1 A2) cd)).
Proof.
  intros.
  mp_strict ((0, Dd cd, 2, bt A1 + bt A2, pw A1 + pw A2 + 3, 0) :: nil)
            ((0, Dd cd, 2, bt A1, pw A1, 0) :: nil)
            (frd cd ++ elems Γ) (frd cd ++ elems Γ).
Qed.

Lemma lt_infabs_inter2 : forall Γ A1 A2 cd,
  lt_wl (cwk Γ (work_infabs A2 cd)) (cwk Γ (work_infabs (typ_intersection A1 A2) cd)).
Proof.
  intros.
  mp_strict ((0, Dd cd, 2, bt A1 + bt A2, pw A1 + pw A2 + 3, 0) :: nil)
            ((0, Dd cd, 2, bt A2, pw A2, 0) :: nil)
            (frd cd ++ elems Γ) (frd cd ++ elems Γ).
Qed.

Lemma lt_infabs_union : forall Γ A1 A2 cd,
  lt_wl (cwk Γ (work_infabs A1 (contd_infabsunion A2 cd))) (cwk Γ (work_infabs (typ_union A1 A2) cd)).
Proof.
  intros.
  mp_strict ((0, Dd cd, 2, bt A1 + bt A2, pw A1 + pw A2 + 3, 0) :: nil)
            ((0, Dd cd, 2, bt A1, pw A1, 0) :: (0, Dd cd, 2, bt A2, pw A2 + 2, 0) :: nil)
            (frd cd ++ elems Γ) (frd cd ++ elems Γ).
Qed.

Lemma lt_infabsunion : forall Γ B1 C1 A2 cd,
  lt_wl (cwk Γ (work_infabs A2 (contd_unioninfabs B1 C1 cd))) (cwk Γ (work_infabsunion B1 C1 A2 cd)).
Proof.
  intros.
  mp_strict ((0, Dd cd, 2, bt A2, pw A2 + 1, 0) :: nil)
            ((0, Dd cd, 2, bt A2, pw A2, 0) :: nil)
            (frd cd ++ elems Γ) (frd cd ++ elems Γ).
Qed.

Lemma lt_unioninfabs : forall Γ B2 C2 B1 C1 cd,
  lt_wl (cwk Γ (work_applyd cd (typ_intersection B1 B2) (typ_union C1 C2))) (cwk Γ (work_unioninfabs B1 C1 B2 C2 cd)).
Proof.
  intros.
  mp_strict ((0, Dd cd, 1, Wd cd + 1, 0, 0) :: nil)
            ((0, Dd cd, 1, Wd cd, 1, 0) :: nil)
            (frd cd ++ elems Γ) (frd cd ++ elems Γ).
Qed.

(* ---------- type application ---------- *)

Lemma lt_inf_tapp : forall Γ e B cs,
  lt_wl (cwk Γ (work_infer e (conts_inftapp B cs))) (cwk Γ (work_infer (exp_tapp e B) cs)).
Proof.
  intros.
  mp_strict ((4 * (exp_size e + 1), 0, 0, 0, 0, 0) :: nil)
            ((4 * exp_size e, 0, 0, 0, 0, 0) :: nil)
            (frc cs ++ elems Γ) (frc cs ++ elems Γ).
Qed.

Lemma lt_inftapp_all : forall Γ A B cs,
  lt_wl (cwk Γ (work_applys cs (open_typ_wrt_typ A B))) (cwk Γ (work_inftapp (typ_all A) B cs)).
Proof.
  intros.
  mp_strict ((0, Dc cs, 2, 0, pw A + 1, 0) :: nil)
            ((0, Dc cs, 1, Wc cs, 1, 0) :: nil)
            (frc cs ++ elems Γ) (frc cs ++ elems Γ).
Qed.

Lemma lt_inftapp_bot : forall Γ B cs,
  lt_wl (cwk Γ (work_applys cs typ_bot)) (cwk Γ (work_inftapp typ_bot B cs)).
Proof.
  intros.
  mp_strict ((0, Dc cs, 2, 0, 0, 0) :: nil)
            ((0, Dc cs, 1, Wc cs, 1, 0) :: nil)
            (frc cs ++ elems Γ) (frc cs ++ elems Γ).
Qed.

Lemma lt_inftapp_inter1 : forall Γ A1 A2 B cs,
  lt_wl (cwk Γ (work_inftapp A1 B cs)) (cwk Γ (work_inftapp (typ_intersection A1 A2) B cs)).
Proof.
  intros.
  mp_strict ((0, Dc cs, 2, 0, pw A1 + pw A2 + 3, 0) :: nil)
            ((0, Dc cs, 2, 0, pw A1, 0) :: nil)
            (frc cs ++ elems Γ) (frc cs ++ elems Γ).
Qed.

Lemma lt_inftapp_inter2 : forall Γ A1 A2 B cs,
  lt_wl (cwk Γ (work_inftapp A2 B cs)) (cwk Γ (work_inftapp (typ_intersection A1 A2) B cs)).
Proof.
  intros.
  mp_strict ((0, Dc cs, 2, 0, pw A1 + pw A2 + 3, 0) :: nil)
            ((0, Dc cs, 2, 0, pw A2, 0) :: nil)
            (frc cs ++ elems Γ) (frc cs ++ elems Γ).
Qed.

Lemma lt_inftapp_union : forall Γ A1 A2 B cs,
  lt_wl (cwk Γ (work_inftapp A1 B (conts_inftappunion A2 B cs))) (cwk Γ (work_inftapp (typ_union A1 A2) B cs)).
Proof.
  intros.
  mp_strict ((0, Dc cs, 2, 0, pw A1 + pw A2 + 3, 0) :: nil)
            ((0, Dc cs, 2, 0, pw A1, 0) :: (0, Dc cs, 2, 0, pw A2 + 2, 0) :: nil)
            (frc cs ++ elems Γ) (frc cs ++ elems Γ).
Qed.

Lemma lt_inftappunion : forall Γ C1 A2 B cs,
  lt_wl (cwk Γ (work_inftapp A2 B (conts_unioninftapp C1 cs))) (cwk Γ (work_inftappunion C1 A2 B cs)).
Proof.
  intros.
  mp_strict ((0, Dc cs, 2, 0, pw A2 + 1, 0) :: nil)
            ((0, Dc cs, 2, 0, pw A2, 0) :: nil)
            (frc cs ++ elems Γ) (frc cs ++ elems Γ).
Qed.

Lemma lt_unioninftapp : forall Γ C2 C1 cs,
  lt_wl (cwk Γ (work_applys cs (typ_union C1 C2))) (cwk Γ (work_unioninftapp C1 C2 cs)).
Proof.
  intros.
  mp_strict ((0, Dc cs, 1, Wc cs + 1, 0, 0) :: nil)
            ((0, Dc cs, 1, Wc cs, 1, 0) :: nil)
            (frc cs ++ elems Γ) (frc cs ++ elems Γ).
Qed.

(* ---------- apply ---------- *)

Lemma lt_applys : forall Γ w A cs,
  apply_conts cs A w -> lt_wl (cwk Γ w) (cwk Γ (work_applys cs A)).
Proof.
  intros Γ w A cs H. inversion H; subst.
  - mp_strict ((0, 1 + Dd cs0, 1, Wd cs0, 1, 0) :: nil)
              ((0, Dd cs0, 2, bt A, pw A, 0) :: nil)
              (frd cs0 ++ elems Γ) (frd cs0 ++ elems Γ).
  - mp_strict ((0, 1 + Dc cs0, 1, Wc cs0, 1, 0) :: nil)
              ((0, Dc cs0, 2, 0, pw A, 0) :: nil)
              (frc cs0 ++ elems Γ) (frc cs0 ++ elems Γ).
  - mp_strict ((0, Dc cs0, 1, Wc cs0, 1, 0) :: (0, Dc cs0, 2, 0, pw A2 + 2, 0) :: nil)
              ((0, Dc cs0, 2, 0, pw A2 + 1, 0) :: nil)
              (frc cs0 ++ elems Γ) (frc cs0 ++ elems Γ).
  - mp_strict ((0, Dc cs0, 1, 1 + Wc cs0, 1, 0) :: nil)
              ((0, Dc cs0, 1, Wc cs0 + 1, 0, 0) :: nil)
              (frc cs0 ++ elems Γ) (frc cs0 ++ elems Γ).
  - mp_strict ((0, 1, 1, 0, 1, 0) :: nil)
              ((0, 0, 0, nm (awl_to_aenv Γ) A + nm (awl_to_aenv Γ) B, 0, 0) :: nil)
              (elems Γ) (elems Γ).
Qed.

Lemma lt_applyd : forall Γ w A B cd,
  apply_contd cd A B w -> lt_wl (cwk Γ w) (cwk Γ (work_applyd cd A B)).
Proof.
  intros Γ w A B cd H. inversion H; subst.
  - mp_strict ((0, 1 + Dc c, 1, Wc c, 1, 0) :: (4 * exp_size e + 3, 0, 0, 0, 0, 0) :: nil)
              ((4 * exp_size e + 2, 0, 0, 0, 0, 0) :: nil)
              (frc c ++ elems Γ) (frc c ++ elems Γ).
  - mp_strict ((0, Dd c, 1, Wd c, 1, 0) :: (0, Dd c, 2, bt A2, pw A2 + 2, 0) :: nil)
              ((0, Dd c, 2, bt A2, pw A2 + 1, 0) :: nil)
              (frd c ++ elems Γ) (frd c ++ elems Γ).
  - mp_strict ((0, Dd c, 1, 1 + Wd c, 1, 0) :: nil)
              ((0, Dd c, 1, Wd c + 1, 0, 0) :: nil)
              (frd c ++ elems Γ) (frd c ++ elems Γ).
Qed.

(* ---------- substitution rules ---------- *)

Lemma mp_binds_dom : forall X (Σ:aenv), binds X abind_etvar_empty Σ -> X \in dom Σ.
Proof.
  intros X Σ H. eapply binds_In. exact H.
Qed.

Lemma lt_chk_absetvar : forall Γ X x X1 X2 e Γ1 Γ2,
  binds X abind_etvar_empty (awl_to_aenv Γ) ->
  X1 <> X2 -> X1 \notin dom (awl_to_aenv Γ) -> X2 \notin dom (awl_to_aenv Γ) ->
  aworklist_subst (cwk (cvr (cvr (cvr Γ X1 abind_etvar_empty) X2 abind_etvar_empty) x (abind_var_typ (typ_var_f X1))) (work_check (open_exp_wrt_exp e (exp_var_f x)) (typ_var_f X2))) X (typ_arrow (typ_var_f X1) (typ_var_f X2)) Γ1 Γ2 ->
  lt_wl (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X Γ2) Γ1) (cwk Γ (work_check (exp_abs e) (typ_var_f X))).
Proof.
  intros Γ X x X1 X2 e Γ1 Γ2 Hb Hne H1 H2 Hs.
  inversion Hs; subst.
  match goal with H : aworklist_subst _ _ _ _ _ |- _ => rename H into Hs' end.
  assert (HXd : X \in dom (awl_to_aenv Γ)) by (apply mp_binds_dom; exact Hb).
  assert (HX1 : X <> X1) by (intro; subst; contradiction).
  assert (HX2 : X <> X2) by (intro; subst; contradiction).
  destruct (meas_subst _ _ _ _ _ Hs') as (Hf & _).
  - simpl. apply a_mono_typ__arrow; apply a_mono_typ__etvar; unfold binds; simpl; auto.
  - simpl. intro Hin. apply union_iff in Hin.
    destruct Hin as [Hin|Hin]; apply singleton_iff in Hin; auto.
  - simpl in Hf. 
    pose proof (exp_size_subst (typ_arrow (typ_var_f X1) (typ_var_f X2)) X (open_exp_wrt_exp e (exp_var_f x))) as Hsz.
    pose proof (mp_size_open_exp e x).
    simpl.
    mp_strict_f ((4 * (exp_size e + 1) + 1, 0, 0, 0, 0, 0) :: nil)
              ((4 * exp_size (subst_typ_in_exp (typ_arrow (typ_var_f X1) (typ_var_f X2)) X (open_exp_wrt_exp e (exp_var_f x))) + 1, 0, 0,
                 gs (subst_typ_in_typ (typ_arrow (typ_var_f X1) (typ_var_f X2)) X (typ_var_f X2)), 0, 0) :: nil)
              (elems (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X Γ4) Γ1)) (elems Γ) Hf.
Qed.

Lemma mp_subst_arr : forall X X1 X2,
  X <> X1 -> X <> X2 ->
  subst_typ_in_typ (typ_arrow (typ_var_f X1) (typ_var_f X2)) X (typ_arrow (typ_var_f X1) (typ_var_f X2))
  = typ_arrow (typ_var_f X1) (typ_var_f X2).
Proof.
  intros X X1 X2 H1 H2. simpl.
  destruct (eq_var X1 X); [congruence|].
  destruct (eq_var X2 X); [congruence|].
  reflexivity.
Qed.

Lemma mp_subst_work_arr : forall X X1 X2 cd,
  X <> X1 -> X <> X2 ->
  subst_typ_in_work (typ_arrow (typ_var_f X1) (typ_var_f X2)) X (work_infabs (typ_arrow (typ_var_f X1) (typ_var_f X2)) cd)
  = work_infabs (typ_arrow (typ_var_f X1) (typ_var_f X2)) (subst_typ_in_contd (typ_arrow (typ_var_f X1) (typ_var_f X2)) X cd).
Proof.
  intros. unfold subst_typ_in_work. rewrite mp_subst_arr by assumption. reflexivity.
Qed.

Lemma lt_infabs_etvar : forall Γ X X1 X2 cd Γ1 Γ2,
  binds X abind_etvar_empty (awl_to_aenv Γ) ->
  X1 <> X2 -> X1 \notin dom (awl_to_aenv Γ) -> X2 \notin dom (awl_to_aenv Γ) ->
  aworklist_subst (cwk (cvr (cvr Γ X1 abind_etvar_empty) X2 abind_etvar_empty) (work_infabs (typ_arrow (typ_var_f X1) (typ_var_f X2)) cd)) X (typ_arrow (typ_var_f X1) (typ_var_f X2)) Γ1 Γ2 ->
  lt_wl (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X Γ2) Γ1) (cwk Γ (work_infabs (typ_var_f X) cd)).
Proof.
  intros Γ X X1 X2 cd Γ1 Γ2 Hb Hne H1 H2 Hs.
  inversion Hs; subst.
  match goal with H : aworklist_subst _ _ _ _ _ |- _ => rename H into Hs' end.
  assert (HXd : X \in dom (awl_to_aenv Γ)) by (apply mp_binds_dom; exact Hb).
  assert (HX1 : X <> X1) by (intro; subst; contradiction).
  assert (HX2 : X <> X2) by (intro; subst; contradiction).
  assert (Hmono : a_mono_typ (awl_to_aenv (cvr (cvr Γ X1 abind_etvar_empty) X2 abind_etvar_empty)) (typ_arrow (typ_var_f X1) (typ_var_f X2))).
  { simpl. apply a_mono_typ__arrow; apply a_mono_typ__etvar; unfold binds; simpl; auto. }
  assert (Hnot : X \notin ftvar_in_typ (typ_arrow (typ_var_f X1) (typ_var_f X2))).
  { simpl. intro Hin. apply union_iff in Hin.
    destruct Hin as [Hin|Hin]; apply singleton_iff in Hin; auto. }
  destruct (meas_subst _ _ _ _ _ Hs' Hmono Hnot) as (Hf & Hb' & Hv & _).
  simpl in Hf, Hb', Hv.
  unfold lt_wl. cbn [subst_typ_in_aworklist awl_app]. rewrite (mp_subst_work_arr X X1 X2 cd) by assumption.
  apply lt_wl_forall2.
  - simpl. rewrite Dd_subst, (frd_subst _ _ _ _ Hmono).
    constructor; [exact (mp_elt_le_refl _) |].
    apply Forall2_app; [apply mp_f2_refl | exact Hf].
  - simpl. lia.
Qed.


Definition dec_red (Γ:aworklist) : Prop := a_wl_red Γ \/ ~ a_wl_red Γ.
Definition IHfor (Γc:aworklist) : Prop :=
  forall Γ', lt_wl Γ' Γc -> uniq (awl_to_aenv Γ') -> dec_red Γ'.
(* ======== module DecGen ======== *)

(* ================================================================== *)
(* D-gen : generic decision lemmas (prefix dg_)                          *)
(* ================================================================== *)

(* ---------- decidable equalities ---------- *)

Lemma dg_typ_eq_dec : forall A B : typ, sumbool (A = B) (~ A = B).
Proof.
  decide equality; try apply eq_var; try apply Nat.eq_dec.
Defined.

Lemma dg_abind_eq_dec : forall a b : abind, sumbool (a = b) (~ a = b).
Proof.
  decide equality; apply dg_typ_eq_dec.
Defined.

Lemma dg_pair_eq_dec : forall p q : atom * abind, sumbool (p = q) (~ p = q).
Proof.
  decide equality; try apply dg_abind_eq_dec; try apply eq_var.
Defined.

Lemma dg_binds_dec : forall (x : atom) (b : abind) (E : aenv),
  binds x b E \/ ~ binds x b E.
Proof.
  intros x b E. unfold binds.
  destruct (in_dec dg_pair_eq_dec (x, b) E); auto.
Qed.

(* ---------- local closure ---------- *)

Fixpoint dg_lcb (k : nat) (A : typ) : bool :=
  match A with
  | typ_unit | typ_top | typ_bot => true
  | typ_var_b n => Nat.ltb n k
  | typ_var_f _ => true
  | typ_arrow A1 A2 => dg_lcb k A1 && dg_lcb k A2
  | typ_all A1 => dg_lcb (S k) A1
  | typ_union A1 A2 => dg_lcb k A1 && dg_lcb k A2
  | typ_intersection A1 A2 => dg_lcb k A1 && dg_lcb k A2
  end.

Fixpoint dg_size (A : typ) : nat :=
  match A with
  | typ_arrow A1 A2 | typ_union A1 A2 | typ_intersection A1 A2 => S (dg_size A1 + dg_size A2)
  | typ_all A1 => S (dg_size A1)
  | _ => 1
  end.

Lemma dg_size_open : forall A k Z, dg_size (open_typ_wrt_typ_rec k (typ_var_f Z) A) = dg_size A.
Proof.
  induction A; intros k Z; simpl; auto;
    try (destruct (lt_eq_lt_dec n k) as [[?|?]|?]; reflexivity);
    try (rewrite ?IHA1, ?IHA2, ?IHA; auto).
Qed.

Lemma dg_lcb_open : forall A k Z,
  dg_lcb k (open_typ_wrt_typ_rec k (typ_var_f Z) A) = dg_lcb (S k) A.
Proof.
  induction A; intros k Z; simpl; auto;
    try (rewrite ?IHA1, ?IHA2, ?IHA; auto; fail).
  destruct (lt_eq_lt_dec n k) as [[Hlt|Heq]|Hgt]; simpl.
  - rewrite (proj2 (Nat.ltb_lt _ _) Hlt). symmetry. apply Nat.ltb_lt. lia.
  - subst. symmetry. apply Nat.ltb_lt. lia.
  - destruct (Nat.ltb (n-1) k) eqn:E1; destruct (Nat.ltb n (S k)) eqn:E2; auto;
      first [apply Nat.ltb_lt in E1 | apply Nat.ltb_ge in E1];
      first [apply Nat.ltb_lt in E2 | apply Nat.ltb_ge in E2]; exfalso; lia.
Qed.

Lemma dg_lc_to_lcb : forall A, lc_typ A -> dg_lcb 0 A = true.
Proof.
  intros A H. induction H; simpl; auto.
  - rewrite IHlc_typ1, IHlc_typ2; auto.
  - destruct (atom_fresh empty) as [X _].
    specialize (H0 X). unfold open_typ_wrt_typ in H0.
    rewrite dg_lcb_open in H0. exact H0.
  - rewrite IHlc_typ1, IHlc_typ2; auto.
  - rewrite IHlc_typ1, IHlc_typ2; auto.
Qed.

Lemma dg_lcb_to_lc_n : forall n A, dg_size A <= n -> dg_lcb 0 A = true -> lc_typ A.
Proof.
  induction n; intros A Hs H.
  - destruct A; simpl in Hs; lia.
  - destruct A; simpl in H, Hs.
    + constructor.
    + constructor.
    + constructor.
    + discriminate.
    + constructor.
    + apply andb_true_iff in H as [H1 H2]. constructor; eapply IHn; eauto; lia.
    + constructor. intro X. unfold open_typ_wrt_typ.
      apply IHn.
      * rewrite dg_size_open. lia.
      * rewrite dg_lcb_open. exact H.
    + apply andb_true_iff in H as [H1 H2]. constructor; eapply IHn; eauto; lia.
    + apply andb_true_iff in H as [H1 H2]. constructor; eapply IHn; eauto; lia.
Qed.

Lemma dg_dec_lc : forall A, lc_typ A \/ ~ lc_typ A.
Proof.
  intro A. destruct (dg_lcb 0 A) eqn:E.
  - left. eapply dg_lcb_to_lc_n; eauto.
  - right. intro H. apply dg_lc_to_lcb in H. congruence.
Qed.

(* ---------- the decision lemmas ---------- *)

Lemma dec_mono : forall Σ A, a_mono_typ Σ A \/ ~ a_mono_typ Σ A.
Proof.
  intros Σ A. induction A.
  - left. constructor.
  - right. intro Hc. inversion Hc.
  - right. intro Hc. inversion Hc.
  - right. intro Hc. inversion Hc.
  - destruct (dg_binds_dec X abind_tvar_empty Σ).
    + left. constructor; auto.
    + destruct (dg_binds_dec X abind_etvar_empty Σ).
      * left. apply a_mono_typ__etvar; auto.
      * right. intro Hc. inversion Hc; auto.
  - destruct IHA1, IHA2.
    + left. constructor; auto.
    + right. intro Hc. inversion Hc; auto.
    + right. intro Hc. inversion Hc; auto.
    + right. intro Hc. inversion Hc; auto.
  - right. intro Hc. inversion Hc.
  - right. intro Hc. inversion Hc.
  - right. intro Hc. inversion Hc.
Qed.

Lemma dec_wneq_all : forall Σ A, a_wneq_all Σ A \/ ~ a_wneq_all Σ A.
Proof.
  intros Σ A. induction A.
  - left. constructor.
  - left. constructor.
  - right. intro Hc. inversion Hc.
  - right. intro Hc. inversion Hc.
  - destruct (dg_binds_dec X abind_tvar_empty Σ).
    + left. constructor; auto.
    + destruct (dg_binds_dec X abind_etvar_empty Σ).
      * left. apply a_wneq_all__etvar; auto.
      * right. intro Hc. inversion Hc; auto.
  - destruct (dg_dec_lc A1), (dg_dec_lc A2).
    + left. constructor; auto.
    + right. intro Hc. inversion Hc; auto.
    + right. intro Hc. inversion Hc; auto.
    + right. intro Hc. inversion Hc; auto.
  - right. intro Hc. inversion Hc.
  - destruct (dg_dec_lc A1), (dg_dec_lc A2).
    + destruct IHA1.
      * left. apply a_wneq_all__union1; auto.
      * destruct IHA2.
        -- left. apply a_wneq_all__union2; auto.
        -- right. intro Hc. inversion Hc; auto.
    + destruct IHA2.
      * left. apply a_wneq_all__union2; auto.
      * right. intro Hc. inversion Hc; auto.
    + destruct IHA1.
      * left. apply a_wneq_all__union1; auto.
      * right. intro Hc. inversion Hc; auto.
    + right. intro Hc. inversion Hc; auto.
  - destruct IHA1, IHA2.
    + left. apply a_wneq_all__intersection2; auto.
    + right. intro Hc. inversion Hc; auto.
    + right. intro Hc. inversion Hc; auto.
    + right. intro Hc. inversion Hc; auto.
Qed.

Lemma dec_binds_etvar : forall Σ X, binds X abind_etvar_empty Σ \/ ~ binds X abind_etvar_empty Σ.
Proof. intros. apply dg_binds_dec. Qed.

Lemma dec_notin_ftv : forall X A, X \notin ftvar_in_typ A \/ ~ X \notin ftvar_in_typ A.
Proof.
  intros X A. destruct (AtomSetImpl.mem X (ftvar_in_typ A)) eqn:E.
  - right. intro H. apply H. apply AtomSetImpl.mem_2. exact E.
  - left. intro H. apply AtomSetImpl.mem_1 in H. congruence.
Qed.

Lemma dec_binds_var_typ : forall Σ x,
  (exists A, binds x (abind_var_typ A) Σ) \/ ~ (exists A, binds x (abind_var_typ A) Σ).
Proof.
  induction Σ as [|[y b] Σ IH]; intro x.
  - right. intros [A Hb]. inversion Hb.
  - destruct (IH x) as [[A HA]|Hn].
    + left. exists A. right. exact HA.
    + destruct b as [| | | B]; destruct (eq_var y x) as [->|Hne];
        try (right; intros [A [Hh|Hh]]; [inversion Hh; congruence | apply Hn; exists A; exact Hh]).
      left. exists B. left. reflexivity.
Qed.

Lemma fresh_atom : forall S : atoms, exists X : atom, X \notin S.
Proof. intro S. destruct (atom_fresh S) as [X H]. exists X. exact H. Qed.

Lemma uniq_cvr : forall Γ X b,
  uniq (awl_to_aenv Γ) -> X \notin dom (awl_to_aenv Γ) -> uniq (awl_to_aenv (aworklist_cons_var Γ X b)).
Proof. intros. simpl. constructor; auto. Qed.

Lemma uniq_cwk : forall Γ w, uniq (awl_to_aenv Γ) -> uniq (awl_to_aenv (aworklist_cons_work Γ w)).
Proof. intros. simpl. auto. Qed.

Lemma uniq_of_cvr : forall Γ X b, uniq (awl_to_aenv (aworklist_cons_var Γ X b)) -> uniq (awl_to_aenv Γ).
Proof. intros Γ X b H. simpl in H. inversion H; subst. auto. Qed.

Lemma atoms_awl_dom : forall Γ X, X \in dom (awl_to_aenv Γ) -> X \in atoms_awl Γ.
Proof.
  intros Γ X. induction Γ as [|Γ IH Y b|Γ IH w]; intro H; simpl in *.
  - fsetdec.
  - assert (X = Y \/ X \in dom (awl_to_aenv Γ)) by fsetdec.
    destruct H0 as [->|H0]; [fsetdec|].
    apply IH in H0. fsetdec.
  - apply IH in H. fsetdec.
Qed.

(* ---------- cofinite decision ---------- *)

Lemma dg_nu : forall x (s s' : atoms), x \notin s \u s' -> x \notin s /\ x \notin s'.
Proof. intros. split; fsetdec. Qed.

Lemma dg_ns : forall x y, x \notin {{y}} -> x <> y.
Proof. intros. fsetdec. Qed.

Ltac dg_decomp :=
  repeat match goal with
  | H : _ \notin _ \u _ |- _ => apply dg_nu in H; destruct H
  | H : _ \notin {{ _ }} |- _ => apply dg_ns in H
  end.

Ltac dg_close :=
  first [ assumption | (apply not_eq_sym; assumption) ].

Lemma dg_rename2 : forall (P : atom -> atom -> Prop) (S : atoms),
  (forall X1 X2 Y1 Y2, X1 \notin S -> X2 \notin S -> Y1 \notin S -> Y2 \notin S ->
     X1 <> X2 -> Y1 <> Y2 -> X1 <> Y1 -> X1 <> Y2 -> X2 <> Y1 -> X2 <> Y2 -> P X1 X2 -> P Y1 Y2) ->
  forall a b c d, a \notin S -> b \notin S -> c \notin S -> d \notin S -> a <> b -> c <> d ->
    P a b -> P c d.
Proof.
  intros P S H a b c d Ha Hb Hc Hd Hab Hcd Hp.
  destruct (atom_fresh (S \u {{a}} \u {{b}} \u {{c}} \u {{d}})) as [z1 Hz1].
  destruct (atom_fresh (S \u {{a}} \u {{b}} \u {{c}} \u {{d}} \u {{z1}})) as [z2 Hz2].
  dg_decomp.
  apply (H z1 z2 c d); try dg_close.
  apply (H a b z1 z2); try dg_close.
Qed.

Lemma dg_rename3 : forall (P : atom -> atom -> atom -> Prop) (S : atoms),
  (forall x X1 X2 y Y1 Y2,
     x \notin S -> X1 \notin S -> X2 \notin S -> y \notin S -> Y1 \notin S -> Y2 \notin S ->
     x <> X1 -> x <> X2 -> X1 <> X2 -> y <> Y1 -> y <> Y2 -> Y1 <> Y2 ->
     x <> y -> x <> Y1 -> x <> Y2 -> X1 <> y -> X1 <> Y1 -> X1 <> Y2 -> X2 <> y -> X2 <> Y1 -> X2 <> Y2 ->
     P x X1 X2 -> P y Y1 Y2) ->
  forall a b c d e f, a \notin S -> b \notin S -> c \notin S -> d \notin S -> e \notin S -> f \notin S ->
    a <> b -> a <> c -> b <> c -> d <> e -> d <> f -> e <> f ->
    P a b c -> P d e f.
Proof.
  intros P S H a b c d e f Ha Hb Hc Hd He Hf Hab Hac Hbc Hde Hdf Hef Hp.
  destruct (atom_fresh (S \u {{a}} \u {{b}} \u {{c}} \u {{d}} \u {{e}} \u {{f}})) as [z1 Hz1].
  destruct (atom_fresh (S \u {{a}} \u {{b}} \u {{c}} \u {{d}} \u {{e}} \u {{f}} \u {{z1}})) as [z2 Hz2].
  destruct (atom_fresh (S \u {{a}} \u {{b}} \u {{c}} \u {{d}} \u {{e}} \u {{f}} \u {{z1}} \u {{z2}})) as [z3 Hz3].
  dg_decomp.
  apply (H z1 z2 z3 d e f); try dg_close.
  apply (H a b c z1 z2 z3); try dg_close.
Qed.

Lemma cof_dec1 : forall (P : atom -> Prop) (S : atoms),
  (forall X Y, X \notin S -> Y \notin S -> P X -> P Y) ->
  (forall X, X \notin S -> P X \/ ~ P X) ->
  (exists L, forall X, X \notin L -> P X) \/ ~ (exists L, forall X, X \notin L -> P X).
Proof.
  intros P S Hren Hdec.
  destruct (atom_fresh S) as [X0 H0].
  destruct (Hdec X0 H0) as [Hp|Hn].
  - left. exists S. intros X HX. eapply Hren; eauto.
  - right. intros [L HL].
    destruct (atom_fresh (L \u S)) as [Y HY].
    dg_decomp.
    apply Hn. apply (Hren Y X0); try assumption. apply HL. assumption.
Qed.

Lemma cof_dec2 : forall (P : atom -> atom -> Prop) (S : atoms),
  (forall X1 X2 Y1 Y2, X1 \notin S -> X2 \notin S -> Y1 \notin S -> Y2 \notin S ->
     X1 <> X2 -> Y1 <> Y2 -> X1 <> Y1 -> X1 <> Y2 -> X2 <> Y1 -> X2 <> Y2 -> P X1 X2 -> P Y1 Y2) ->
  (forall X1 X2, X1 \notin S -> X2 \notin S -> X1 <> X2 -> P X1 X2 \/ ~ P X1 X2) ->
  (exists L, forall X1, X1 \notin L -> forall X2, X2 \notin (L \u {{X1}}) -> P X1 X2) \/
  ~ (exists L, forall X1, X1 \notin L -> forall X2, X2 \notin (L \u {{X1}}) -> P X1 X2).
Proof.
  intros P S Hren Hdec.
  destruct (atom_fresh S) as [a Ha].
  destruct (atom_fresh (S \u {{a}})) as [b Hb].
  destruct (Hdec a b Ha ltac:(fsetdec) ltac:(fsetdec)) as [Hp|Hn].
  - left. exists S. intros X1 H1 X2 H2.
    dg_decomp.
    apply (dg_rename2 P S Hren a b X1 X2); try dg_close.
  - right. intros [L HL].
    destruct (atom_fresh (L \u S)) as [Y1 HY1].
    destruct (atom_fresh (L \u S \u {{Y1}})) as [Y2 HY2].
    assert (HL' : Y2 \notin (L \u {{Y1}})) by fsetdec.
    specialize (HL Y1 ltac:(fsetdec) Y2 HL').
    dg_decomp.
    apply Hn. apply (dg_rename2 P S Hren Y1 Y2 a b); try dg_close.
Qed.

Lemma cof_dec3 : forall (P : atom -> atom -> atom -> Prop) (S : atoms),
  (forall x X1 X2 y Y1 Y2,
     x \notin S -> X1 \notin S -> X2 \notin S -> y \notin S -> Y1 \notin S -> Y2 \notin S ->
     x <> X1 -> x <> X2 -> X1 <> X2 -> y <> Y1 -> y <> Y2 -> Y1 <> Y2 ->
     x <> y -> x <> Y1 -> x <> Y2 -> X1 <> y -> X1 <> Y1 -> X1 <> Y2 -> X2 <> y -> X2 <> Y1 -> X2 <> Y2 ->
     P x X1 X2 -> P y Y1 Y2) ->
  (forall x X1 X2, x \notin S -> X1 \notin S -> X2 \notin S -> x <> X1 -> x <> X2 -> X1 <> X2 ->
     P x X1 X2 \/ ~ P x X1 X2) ->
  (exists L, forall x, x \notin L -> forall X1, X1 \notin (L \u {{x}}) -> forall X2, X2 \notin (L \u {{x}} \u {{X1}}) -> P x X1 X2) \/
  ~ (exists L, forall x, x \notin L -> forall X1, X1 \notin (L \u {{x}}) -> forall X2, X2 \notin (L \u {{x}} \u {{X1}}) -> P x X1 X2).
Proof.
  intros P S Hren Hdec.
  destruct (atom_fresh S) as [a Ha].
  destruct (atom_fresh (S \u {{a}})) as [b Hb].
  destruct (atom_fresh (S \u {{a}} \u {{b}})) as [c Hc].
  destruct (Hdec a b c Ha ltac:(fsetdec) ltac:(fsetdec) ltac:(fsetdec) ltac:(fsetdec) ltac:(fsetdec)) as [Hp|Hn].
  - left. exists S. intros x H1 X1 H2 X2 H3.
    dg_decomp.
    apply (dg_rename3 P S Hren a b c x X1 X2); try dg_close.
  - right. intros [L HL].
    destruct (atom_fresh (L \u S)) as [y HY].
    destruct (atom_fresh (L \u S \u {{y}})) as [Y1 HY1].
    destruct (atom_fresh (L \u S \u {{y}} \u {{Y1}})) as [Y2 HY2].
    dg_decomp.
    assert (HL1 : Y1 \notin (L \u {{y}})) by (apply notin_union; [assumption | apply notin_singleton; dg_close]).
    assert (HL2 : Y2 \notin (L \u {{y}} \u {{Y1}})) by ((repeat apply notin_union); first [assumption | (apply notin_singleton; dg_close)]).
    specialize (HL y ltac:(assumption) Y1 HL1 Y2 HL2).
    dg_decomp.
    apply Hn. apply (dg_rename3 P S Hren y Y1 Y2 a b c); try dg_close.
Qed.


(* ======== module DecSub ======== *)

(* ================================================================== *)
(* Module D-sub (prefix dsub_): decidability of worklists headed by a  *)
(* subtyping item.                                                     *)
(* ================================================================== *)

(* ---------- one closed proposition per rule with a work_sub conclusion ---------- *)

Definition dsub_R_top (Γ:aworklist) (A B:typ) : Prop :=
  match B with typ_top => a_wl_red Γ | _ => False end.

Definition dsub_R_bot (Γ:aworklist) (A B:typ) : Prop :=
  match A with typ_bot => a_wl_red Γ | _ => False end.

Definition dsub_R_unit (Γ:aworklist) (A B:typ) : Prop :=
  match A, B with typ_unit, typ_unit => a_wl_red Γ | _, _ => False end.

Definition dsub_R_tvar (Γ:aworklist) (A B:typ) : Prop :=
  match A, B with typ_var_f X, typ_var_f Y => X = Y /\ a_wl_red Γ | _, _ => False end.

Definition dsub_R_subarrow (Γ:aworklist) (A B:typ) : Prop :=
  match A, B with
  | typ_arrow B1 B2, typ_arrow A1 A2 =>
      a_wl_red (cwk (cwk Γ (work_sub A1 B1)) (work_sub B2 A2))
  | _, _ => False end.

Definition dsub_R_alll (Γ:aworklist) (A B:typ) : Prop :=
  match A with
  | typ_all B1 =>
      a_wneq_all (awl_to_aenv Γ) B /\
      exists L, forall X, X \notin L ->
        a_wl_red (cwk (cvr Γ X abind_etvar_empty) (work_sub (open_typ_wrt_typ B1 (typ_var_f X)) B))
  | _ => False end.

Definition dsub_R_all (Γ:aworklist) (A B:typ) : Prop :=
  match A, B with
  | typ_all B1, typ_all A1 =>
      exists L, forall X, X \notin L ->
        a_wl_red (cwk (cvr Γ X abind_stvar_empty) (work_sub (open_typ_wrt_typ B1 (typ_var_f X)) (open_typ_wrt_typ A1 (typ_var_f X))))
  | _, _ => False end.

Definition dsub_R_arrow1 (Γ:aworklist) (A B:typ) : Prop :=
  match A, B with
  | typ_var_f X, typ_arrow A1 A2 =>
      binds X abind_etvar_empty (awl_to_aenv Γ) /\
      (a_mono_typ (awl_to_aenv Γ) (typ_arrow A1 A2) -> False) /\
      exists L, forall X1, X1 \notin L -> forall X2, X2 \notin (L \u {{X1}}) ->
        prem_sub_arrow1 Γ X A1 A2 X1 X2
  | _, _ => False end.

Definition dsub_R_arrow2 (Γ:aworklist) (A B:typ) : Prop :=
  match A, B with
  | typ_arrow A1 A2, typ_var_f X =>
      binds X abind_etvar_empty (awl_to_aenv Γ) /\
      (a_mono_typ (awl_to_aenv Γ) (typ_arrow A1 A2) -> False) /\
      exists L, forall X1, X1 \notin L -> forall X2, X2 \notin (L \u {{X1}}) ->
        prem_sub_arrow2 Γ X A1 A2 X1 X2
  | _, _ => False end.

Definition dsub_R_mono1 (Γ:aworklist) (A B:typ) : Prop :=
  match B with
  | typ_var_f X =>
      binds X abind_etvar_empty (awl_to_aenv Γ) /\
      a_mono_typ (awl_to_aenv Γ) A /\
      X \notin ftvar_in_typ A /\
      exists Γ1 Γ2, aworklist_subst Γ X A Γ1 Γ2 /\
        a_wl_red (awl_app (subst_typ_in_aworklist A X Γ2) Γ1)
  | _ => False end.

Definition dsub_R_mono2 (Γ:aworklist) (A B:typ) : Prop :=
  match A with
  | typ_var_f X =>
      binds X abind_etvar_empty (awl_to_aenv Γ) /\
      a_mono_typ (awl_to_aenv Γ) B /\
      X \notin ftvar_in_typ B /\
      exists Γ1 Γ2, aworklist_subst Γ X B Γ1 Γ2 /\
        a_wl_red (awl_app (subst_typ_in_aworklist B X Γ2) Γ1)
  | _ => False end.

Definition dsub_R_inter1 (Γ:aworklist) (A B:typ) : Prop :=
  match B with
  | typ_intersection B1 B2 => a_wl_red (cwk (cwk Γ (work_sub A B1)) (work_sub A B2))
  | _ => False end.

Definition dsub_R_inter2 (Γ:aworklist) (A B:typ) : Prop :=
  match A with
  | typ_intersection B1 B2 => a_wl_red (cwk Γ (work_sub B1 B))
  | _ => False end.

Definition dsub_R_inter3 (Γ:aworklist) (A B:typ) : Prop :=
  match A with
  | typ_intersection B1 B2 => a_wl_red (cwk Γ (work_sub B2 B))
  | _ => False end.

Definition dsub_R_union1 (Γ:aworklist) (A B:typ) : Prop :=
  match B with
  | typ_union A1 A2 => a_wl_red (cwk Γ (work_sub A A1))
  | _ => False end.

Definition dsub_R_union2 (Γ:aworklist) (A B:typ) : Prop :=
  match B with
  | typ_union A1 A2 => a_wl_red (cwk Γ (work_sub A A2))
  | _ => False end.

Definition dsub_R_union3 (Γ:aworklist) (A B:typ) : Prop :=
  match A with
  | typ_union B1 B2 => a_wl_red (cwk (cwk Γ (work_sub B1 B)) (work_sub B2 B))
  | _ => False end.

Ltac dsub_unf :=
  cbv beta iota delta [dsub_R_top dsub_R_bot dsub_R_unit dsub_R_tvar dsub_R_subarrow
    dsub_R_alll dsub_R_all dsub_R_arrow1 dsub_R_arrow2 dsub_R_mono1 dsub_R_mono2
    dsub_R_inter1 dsub_R_inter2 dsub_R_inter3 dsub_R_union1 dsub_R_union2 dsub_R_union3].

Ltac dsub_unf_in :=
  cbv beta iota delta [dsub_R_top dsub_R_bot dsub_R_unit dsub_R_tvar dsub_R_subarrow
    dsub_R_alll dsub_R_all dsub_R_arrow1 dsub_R_arrow2 dsub_R_mono1 dsub_R_mono2
    dsub_R_inter1 dsub_R_inter2 dsub_R_inter3 dsub_R_union1 dsub_R_union2 dsub_R_union3] in *.

Definition dsub_R (Γ:aworklist) (A B:typ) : Prop :=
  dsub_R_top Γ A B \/ dsub_R_bot Γ A B \/ dsub_R_unit Γ A B \/ dsub_R_tvar Γ A B \/
  dsub_R_subarrow Γ A B \/ dsub_R_alll Γ A B \/ dsub_R_all Γ A B \/
  dsub_R_arrow1 Γ A B \/ dsub_R_arrow2 Γ A B \/ dsub_R_mono1 Γ A B \/ dsub_R_mono2 Γ A B \/
  dsub_R_inter1 Γ A B \/ dsub_R_inter2 Γ A B \/ dsub_R_inter3 Γ A B \/
  dsub_R_union1 Γ A B \/ dsub_R_union2 Γ A B \/ dsub_R_union3 Γ A B.

(* ---------- (1) the characterisation ---------- *)

Ltac dsub_fin :=
  dsub_unf; repeat first [ eassumption | split | eexists ].

Ltac dsub_pick :=
  first [ (left; solve [dsub_fin]) | (right; dsub_pick) | solve [dsub_fin] ].

Lemma dsub_fwd : forall Γ A B, a_wl_red (cwk Γ (work_sub A B)) -> dsub_R Γ A B.
Proof.
  intros Γ A B H. unfold dsub_R.
  inversion H; subst; dsub_pick.
Qed.

Ltac dsub_dest :=
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : exists _, _ |- _ => destruct H
  end.

Ltac dsub_con :=
  first [ solve [eapply a_wl_red__sub_top; eauto]
        | solve [eapply a_wl_red__sub_bot; eauto]
        | solve [eapply a_wl_red__sub_unit; eauto]
        | solve [eapply a_wl_red__sub_tvar; eauto]
        | solve [eapply a_wl_red__subarrow; eauto]
        | solve [eapply a_wl_red__sub_alll; eauto]
        | solve [eapply a_wl_red__sub_all; eauto]
        | solve [eapply a_wl_red__sub_arrow1; eauto]
        | solve [eapply a_wl_red__sub_arrow2; eauto]
        | solve [eapply a_wl_red__sub_etvarmono1; eauto]
        | solve [eapply a_wl_red__sub_etvarmono2; eauto]
        | solve [eapply a_wl_red__sub_intersection1; eauto]
        | solve [eapply a_wl_red__sub_intersection2; eauto]
        | solve [eapply a_wl_red__sub_intersection3; eauto]
        | solve [eapply a_wl_red__sub_union1; eauto]
        | solve [eapply a_wl_red__sub_union2; eauto]
        | solve [eapply a_wl_red__sub_union3; eauto] ].

Ltac dsub_bwd1 :=
  intros Γ A B H; destruct A, B; dsub_unf_in; try contradiction;
  dsub_dest; subst; dsub_con.

Lemma dsub_bwd_top : forall Γ A B, dsub_R_top Γ A B -> a_wl_red (cwk Γ (work_sub A B)). Proof. dsub_bwd1. Qed.
Lemma dsub_bwd_bot : forall Γ A B, dsub_R_bot Γ A B -> a_wl_red (cwk Γ (work_sub A B)). Proof. dsub_bwd1. Qed.
Lemma dsub_bwd_unit : forall Γ A B, dsub_R_unit Γ A B -> a_wl_red (cwk Γ (work_sub A B)). Proof. dsub_bwd1. Qed.
Lemma dsub_bwd_tvar : forall Γ A B, dsub_R_tvar Γ A B -> a_wl_red (cwk Γ (work_sub A B)). Proof. dsub_bwd1. Qed.
Lemma dsub_bwd_subarrow : forall Γ A B, dsub_R_subarrow Γ A B -> a_wl_red (cwk Γ (work_sub A B)). Proof. dsub_bwd1. Qed.
Lemma dsub_bwd_alll : forall Γ A B, dsub_R_alll Γ A B -> a_wl_red (cwk Γ (work_sub A B)). Proof. dsub_bwd1. Qed.
Lemma dsub_bwd_all : forall Γ A B, dsub_R_all Γ A B -> a_wl_red (cwk Γ (work_sub A B)). Proof. dsub_bwd1. Qed.
Lemma dsub_bwd_arrow1 : forall Γ A B, dsub_R_arrow1 Γ A B -> a_wl_red (cwk Γ (work_sub A B)). Proof. dsub_bwd1. Qed.
Lemma dsub_bwd_arrow2 : forall Γ A B, dsub_R_arrow2 Γ A B -> a_wl_red (cwk Γ (work_sub A B)). Proof. dsub_bwd1. Qed.
Lemma dsub_bwd_mono1 : forall Γ A B, dsub_R_mono1 Γ A B -> a_wl_red (cwk Γ (work_sub A B)). Proof. dsub_bwd1. Qed.
Lemma dsub_bwd_mono2 : forall Γ A B, dsub_R_mono2 Γ A B -> a_wl_red (cwk Γ (work_sub A B)). Proof. dsub_bwd1. Qed.
Lemma dsub_bwd_inter1 : forall Γ A B, dsub_R_inter1 Γ A B -> a_wl_red (cwk Γ (work_sub A B)). Proof. dsub_bwd1. Qed.
Lemma dsub_bwd_inter2 : forall Γ A B, dsub_R_inter2 Γ A B -> a_wl_red (cwk Γ (work_sub A B)). Proof. dsub_bwd1. Qed.
Lemma dsub_bwd_inter3 : forall Γ A B, dsub_R_inter3 Γ A B -> a_wl_red (cwk Γ (work_sub A B)). Proof. dsub_bwd1. Qed.
Lemma dsub_bwd_union1 : forall Γ A B, dsub_R_union1 Γ A B -> a_wl_red (cwk Γ (work_sub A B)). Proof. dsub_bwd1. Qed.
Lemma dsub_bwd_union2 : forall Γ A B, dsub_R_union2 Γ A B -> a_wl_red (cwk Γ (work_sub A B)). Proof. dsub_bwd1. Qed.
Lemma dsub_bwd_union3 : forall Γ A B, dsub_R_union3 Γ A B -> a_wl_red (cwk Γ (work_sub A B)). Proof. dsub_bwd1. Qed.

Lemma dsub_bwd : forall Γ A B, dsub_R Γ A B -> a_wl_red (cwk Γ (work_sub A B)).
Proof.
  intros Γ A B H. unfold dsub_R in H.
  repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] end;
  eauto using dsub_bwd_top, dsub_bwd_bot, dsub_bwd_unit, dsub_bwd_tvar, dsub_bwd_subarrow, dsub_bwd_alll, dsub_bwd_all, dsub_bwd_arrow1, dsub_bwd_arrow2, dsub_bwd_mono1, dsub_bwd_mono2, dsub_bwd_inter1, dsub_bwd_inter2, dsub_bwd_inter3, dsub_bwd_union1, dsub_bwd_union2, dsub_bwd_union3.
Qed.

(* ---------- (2) decidability of each rule ---------- *)

Definition dsub_dec (P:Prop) : Prop := P \/ ~ P.

Lemma dsub_ih : forall Γc Γ', IHfor Γc -> lt_wl Γ' Γc -> uniq (awl_to_aenv Γ') -> dec_red Γ'.
Proof. intros Γc Γ' IH Hlt Hu. exact (IH Γ' Hlt Hu). Qed.

Lemma dsub_notin_dom : forall Γ X, X \notin atoms_awl Γ -> X \notin dom (awl_to_aenv Γ).
Proof. intros Γ X H Hd. apply H. apply atoms_awl_dom. exact Hd. Qed.

Lemma dsub_uniq_cvr2 : forall Γ X1 X2 b1 b2,
  uniq (awl_to_aenv Γ) -> X1 \notin dom (awl_to_aenv Γ) -> X2 \notin dom (awl_to_aenv Γ) -> X1 <> X2 ->
  uniq (awl_to_aenv (cvr (cvr Γ X1 b1) X2 b2)).
Proof.
  intros Γ X1 X2 b1 b2 Hu H1 H2 Hn.
  apply uniq_cvr; [ apply uniq_cvr; assumption | ].
  simpl. fsetdec.
Qed.

Ltac dsub_shape :=
  intros Γ A B Hu IH; destruct A, B; dsub_unf; try (right; exact (fun x => x)).
Lemma dsub_dec_top : forall Γ A B, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_sub A B)) -> dsub_dec (dsub_R_top Γ A B).
Proof.
  unfold dsub_dec. dsub_shape.
  all: destruct (dsub_ih _ _ IH (lt_sub_top _ _) Hu) as [Hr|Hr]; [left|right]; exact Hr.
Qed.

Lemma dsub_dec_bot : forall Γ A B, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_sub A B)) -> dsub_dec (dsub_R_bot Γ A B).
Proof.
  unfold dsub_dec. dsub_shape.
  all: destruct (dsub_ih _ _ IH (lt_sub_bot _ _) Hu) as [Hr|Hr]; [left|right]; exact Hr.
Qed.

Lemma dsub_dec_unit : forall Γ A B, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_sub A B)) -> dsub_dec (dsub_R_unit Γ A B).
Proof.
  unfold dsub_dec. dsub_shape.
  all: destruct (dsub_ih _ _ IH (lt_sub_unit _) Hu) as [Hr|Hr]; [left|right]; exact Hr.
Qed.

Lemma dsub_dec_tvar : forall Γ A B, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_sub A B)) -> dsub_dec (dsub_R_tvar Γ A B).
Proof.
  unfold dsub_dec. dsub_shape.
  destruct (X == X0) as [He|Hne].
  - subst. destruct (dsub_ih _ _ IH (lt_sub_tvar _ _) Hu) as [Hr|Hr].
    + left. split; [reflexivity | exact Hr].
    + right. intros [_ H]. exact (Hr H).
  - right. intros [H _]. exact (Hne H).
Qed.

Lemma dsub_dec_subarrow : forall Γ A B, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_sub A B)) -> dsub_dec (dsub_R_subarrow Γ A B).
Proof.
  unfold dsub_dec. dsub_shape.
  all: destruct (dsub_ih _ _ IH (lt_subarrow _ _ _ _ _) (uniq_cwk _ _ (uniq_cwk _ _ Hu))) as [Hr|Hr]; [left|right]; exact Hr.
Qed.

Lemma dsub_dec_inter1 : forall Γ A B, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_sub A B)) -> dsub_dec (dsub_R_inter1 Γ A B).
Proof.
  unfold dsub_dec. dsub_shape.
  all: destruct (dsub_ih _ _ IH (lt_sub_intersection1 _ _ _ _) (uniq_cwk _ _ (uniq_cwk _ _ Hu))) as [Hr|Hr]; [left|right]; exact Hr.
Qed.

Lemma dsub_dec_inter2 : forall Γ A B, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_sub A B)) -> dsub_dec (dsub_R_inter2 Γ A B).
Proof.
  unfold dsub_dec. dsub_shape.
  all: destruct (dsub_ih _ _ IH (lt_sub_intersection2 _ _ _ _) (uniq_cwk _ _ Hu)) as [Hr|Hr]; [left|right]; exact Hr.
Qed.

Lemma dsub_dec_inter3 : forall Γ A B, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_sub A B)) -> dsub_dec (dsub_R_inter3 Γ A B).
Proof.
  unfold dsub_dec. dsub_shape.
  all: destruct (dsub_ih _ _ IH (lt_sub_intersection3 _ _ _ _) (uniq_cwk _ _ Hu)) as [Hr|Hr]; [left|right]; exact Hr.
Qed.

Lemma dsub_dec_union1 : forall Γ A B, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_sub A B)) -> dsub_dec (dsub_R_union1 Γ A B).
Proof.
  unfold dsub_dec. dsub_shape.
  all: destruct (dsub_ih _ _ IH (lt_sub_union1 _ _ _ _) (uniq_cwk _ _ Hu)) as [Hr|Hr]; [left|right]; exact Hr.
Qed.

Lemma dsub_dec_union2 : forall Γ A B, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_sub A B)) -> dsub_dec (dsub_R_union2 Γ A B).
Proof.
  unfold dsub_dec. dsub_shape.
  all: destruct (dsub_ih _ _ IH (lt_sub_union2 _ _ _ _) (uniq_cwk _ _ Hu)) as [Hr|Hr]; [left|right]; exact Hr.
Qed.

Lemma dsub_dec_union3 : forall Γ A B, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_sub A B)) -> dsub_dec (dsub_R_union3 Γ A B).
Proof.
  unfold dsub_dec. dsub_shape.
  all: destruct (dsub_ih _ _ IH (lt_sub_union3 _ _ _ _) (uniq_cwk _ _ (uniq_cwk _ _ Hu))) as [Hr|Hr]; [left|right]; exact Hr.
Qed.

Lemma dsub_dec_alll : forall Γ A B, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_sub A B)) -> dsub_dec (dsub_R_alll Γ A B).
Proof.
  intros Γ A B Hu IH. unfold dsub_dec. destruct A; dsub_unf; try (right; exact (fun x => x)).
  destruct (dec_wneq_all (awl_to_aenv Γ) B) as [Hw|Hw]; [|right; intros [h _]; exact (Hw h)].
  destruct (cof_dec1 (fun X => a_wl_red (cwk (cvr Γ X abind_etvar_empty) (work_sub (open_typ_wrt_typ A (typ_var_f X)) B)))
              (atoms_awl Γ \u ftvar_in_typ A \u ftvar_in_typ B)) as [H|H].
  - intros X Y HX HY P. exact (rn_sub_alll Γ A B X Y HX HY P).
  - intros X HX. cbv beta.
    assert (Hx : X \notin atoms_awl Γ) by fsetdec.
    exact (dsub_ih _ _ IH (lt_sub_alll _ _ _ _) (uniq_cwk _ _ (uniq_cvr _ _ _ Hu (dsub_notin_dom _ _ Hx)))).
  - left. exact (conj Hw H).
  - right. intros [_ h]. exact (H h).
Qed.

Lemma dsub_dec_all : forall Γ A B, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_sub A B)) -> dsub_dec (dsub_R_all Γ A B).
Proof.
  intros Γ A B Hu IH. unfold dsub_dec. destruct A, B; dsub_unf; try (right; exact (fun x => x)).
  rename A into A0, B into B0.
  destruct (cof_dec1 (fun X => a_wl_red (cwk (cvr Γ X abind_stvar_empty) (work_sub (open_typ_wrt_typ A0 (typ_var_f X)) (open_typ_wrt_typ B0 (typ_var_f X)))))
              (atoms_awl Γ \u ftvar_in_typ A0 \u ftvar_in_typ B0)) as [H|H].
  - intros X Y HX HY P. exact (rn_sub_all Γ A0 B0 X Y HX HY P).
  - intros X HX. cbv beta.
    assert (Hx : X \notin atoms_awl Γ) by fsetdec.
    exact (dsub_ih _ _ IH (lt_sub_all _ _ _ _) (uniq_cwk _ _ (uniq_cvr _ _ _ Hu (dsub_notin_dom _ _ Hx)))).
  - left. exact H.
  - right. intros h. exact (H h).
Qed.

Lemma dsub_dec_arrow1_core : forall Γ X A1 A2, uniq (awl_to_aenv Γ) ->
  IHfor (cwk Γ (work_sub (typ_var_f X) (typ_arrow A1 A2))) ->
  dsub_dec (dsub_R_arrow1 Γ (typ_var_f X) (typ_arrow A1 A2)).
Proof.
  intros Γ X A1 A2 Hu IH. unfold dsub_dec. dsub_unf.
  destruct (dec_binds_etvar (awl_to_aenv Γ) X) as [Hb|Hb]; [|right; intros [h _]; exact (Hb h)].
  destruct (dec_mono (awl_to_aenv Γ) (typ_arrow A1 A2)) as [Hm|Hm]; [right; intros [_ [h _]]; exact (h Hm) | ].
  destruct (cof_dec2 (fun X1 X2 => prem_sub_arrow1 Γ X A1 A2 X1 X2)
              (atoms_awl Γ \u {{X}} \u ftvar_in_typ A1 \u ftvar_in_typ A2)) as [H|H].
  - intros X1 X2 Y1 Y2 h1 h2 h3 h4 n1 n2 n3 n4 n5 n6 p.
    exact (rn_sub_arrow1 Γ X A1 A2 X1 X2 Y1 Y2 h1 h2 h3 h4 n1 n2 n3 n4 n5 n6 p).
  - intros X1 X2 h1 h2 hne. cbv beta.
    assert (d1 : X1 \notin dom (awl_to_aenv Γ)) by (apply dsub_notin_dom; fsetdec).
    assert (d2 : X2 \notin dom (awl_to_aenv Γ)) by (apply dsub_notin_dom; fsetdec).
    pose proof (uniq_cwk _ (work_sub (typ_var_f X) (typ_arrow A1 A2)) (dsub_uniq_cvr2 Γ X1 X2 abind_etvar_empty abind_etvar_empty Hu d1 d2 hne)) as uW.
    destruct (awl_subst_dec _ X (typ_arrow (typ_var_f X1) (typ_var_f X2)) uW) as [[G1 [G2 s]]|n].
    + destruct (dsub_ih _ _ IH (lt_sub_arrow1 Γ X X1 X2 A1 A2 G1 G2 Hb Hm hne d1 d2 s) (awl_subst_uniq _ _ _ _ _ uW s)) as [Hr|Hr].
      * left. intros G1' G2' s'.
        destruct (awl_subst_fun _ _ _ _ _ _ _ uW s s') as [e1 e2]. subst. exact Hr.
      * right. intro h. exact (Hr (h _ _ s)).
    + left. intros G1 G2 s. exfalso. apply n. exists G1, G2. exact s.
  - left. exact (conj Hb (conj Hm H)).
  - right. intros [_ [_ h]]. exact (H h).
Qed.

Lemma dsub_dec_arrow2_core : forall Γ X A1 A2, uniq (awl_to_aenv Γ) ->
  IHfor (cwk Γ (work_sub (typ_arrow A1 A2) (typ_var_f X))) ->
  dsub_dec (dsub_R_arrow2 Γ (typ_arrow A1 A2) (typ_var_f X)).
Proof.
  intros Γ X A1 A2 Hu IH. unfold dsub_dec. dsub_unf.
  destruct (dec_binds_etvar (awl_to_aenv Γ) X) as [Hb|Hb]; [|right; intros [h _]; exact (Hb h)].
  destruct (dec_mono (awl_to_aenv Γ) (typ_arrow A1 A2)) as [Hm|Hm]; [right; intros [_ [h _]]; exact (h Hm) | ].
  destruct (cof_dec2 (fun X1 X2 => prem_sub_arrow2 Γ X A1 A2 X1 X2)
              (atoms_awl Γ \u {{X}} \u ftvar_in_typ A1 \u ftvar_in_typ A2)) as [H|H].
  - intros X1 X2 Y1 Y2 h1 h2 h3 h4 n1 n2 n3 n4 n5 n6 p.
    exact (rn_sub_arrow2 Γ X A1 A2 X1 X2 Y1 Y2 h1 h2 h3 h4 n1 n2 n3 n4 n5 n6 p).
  - intros X1 X2 h1 h2 hne. cbv beta.
    assert (d1 : X1 \notin dom (awl_to_aenv Γ)) by (apply dsub_notin_dom; fsetdec).
    assert (d2 : X2 \notin dom (awl_to_aenv Γ)) by (apply dsub_notin_dom; fsetdec).
    pose proof (uniq_cwk _ (work_sub (typ_arrow A1 A2) (typ_var_f X)) (dsub_uniq_cvr2 Γ X1 X2 abind_etvar_empty abind_etvar_empty Hu d1 d2 hne)) as uW.
    destruct (awl_subst_dec _ X (typ_arrow (typ_var_f X1) (typ_var_f X2)) uW) as [[G1 [G2 s]]|n].
    + destruct (dsub_ih _ _ IH (lt_sub_arrow2 Γ X X1 X2 A1 A2 G1 G2 Hb Hm hne d1 d2 s) (awl_subst_uniq _ _ _ _ _ uW s)) as [Hr|Hr].
      * left. intros G1' G2' s'.
        destruct (awl_subst_fun _ _ _ _ _ _ _ uW s s') as [e1 e2]. subst. exact Hr.
      * right. intro h. exact (Hr (h _ _ s)).
    + left. intros G1 G2 s. exfalso. apply n. exists G1, G2. exact s.
  - left. exact (conj Hb (conj Hm H)).
  - right. intros [_ [_ h]]. exact (H h).
Qed.

Lemma dsub_dec_arrow1 : forall Γ A B, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_sub A B)) -> dsub_dec (dsub_R_arrow1 Γ A B).
Proof.
  dsub_shape. exact (dsub_dec_arrow1_core _ _ _ _ Hu IH).
Qed.

Lemma dsub_dec_arrow2 : forall Γ A B, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_sub A B)) -> dsub_dec (dsub_R_arrow2 Γ A B).
Proof.
  dsub_shape. exact (dsub_dec_arrow2_core _ _ _ _ Hu IH).
Qed.

Lemma dsub_dec_mono1_core : forall Γ A X, uniq (awl_to_aenv Γ) ->
  IHfor (cwk Γ (work_sub A (typ_var_f X))) ->
  dsub_dec (dsub_R_mono1 Γ A (typ_var_f X)).
Proof.
  intros Γ A X Hu IH. unfold dsub_dec. dsub_unf.
  destruct (dec_binds_etvar (awl_to_aenv Γ) X) as [Hb|Hb]; [|right; intros [h _]; exact (Hb h)].
  destruct (dec_mono (awl_to_aenv Γ) A) as [Hm|Hm]; [|right; intros [_ [h _]]; exact (Hm h)].
  destruct (dec_notin_ftv X A) as [Hn|Hn]; [|right; intros [_ [_ [h _]]]; exact (Hn h)].
  destruct (awl_subst_dec Γ X A Hu) as [[G1 [G2 s]]|n].
  - destruct (dsub_ih _ _ IH (lt_sub_etvarmono1 Γ G1 G2 X A Hb Hm Hn s) (awl_subst_uniq _ _ _ _ _ Hu s)) as [Hr|Hr].
    + left. refine (conj Hb (conj Hm (conj Hn _))). exists G1, G2. exact (conj s Hr).
    + right. intros [_ [_ [_ [g1 [g2 [s' h]]]]]].
      destruct (awl_subst_fun _ _ _ _ _ _ _ Hu s s') as [e1 e2]. subst. exact (Hr h).
  - right. intros [_ [_ [_ [g1 [g2 [s' _]]]]]]. apply n. exists g1, g2. exact s'.
Qed.

Lemma dsub_dec_mono2_core : forall Γ X B, uniq (awl_to_aenv Γ) ->
  IHfor (cwk Γ (work_sub (typ_var_f X) B)) ->
  dsub_dec (dsub_R_mono2 Γ (typ_var_f X) B).
Proof.
  intros Γ X B Hu IH. unfold dsub_dec. dsub_unf.
  destruct (dec_binds_etvar (awl_to_aenv Γ) X) as [Hb|Hb]; [|right; intros [h _]; exact (Hb h)].
  destruct (dec_mono (awl_to_aenv Γ) B) as [Hm|Hm]; [|right; intros [_ [h _]]; exact (Hm h)].
  destruct (dec_notin_ftv X B) as [Hn|Hn]; [|right; intros [_ [_ [h _]]]; exact (Hn h)].
  destruct (awl_subst_dec Γ X B Hu) as [[G1 [G2 s]]|n].
  - destruct (dsub_ih _ _ IH (lt_sub_etvarmono2 Γ G1 G2 X B Hb Hm Hn s) (awl_subst_uniq _ _ _ _ _ Hu s)) as [Hr|Hr].
    + left. refine (conj Hb (conj Hm (conj Hn _))). exists G1, G2. exact (conj s Hr).
    + right. intros [_ [_ [_ [g1 [g2 [s' h]]]]]].
      destruct (awl_subst_fun _ _ _ _ _ _ _ Hu s s') as [e1 e2]. subst. exact (Hr h).
  - right. intros [_ [_ [_ [g1 [g2 [s' _]]]]]]. apply n. exists g1, g2. exact s'.
Qed.

Lemma dsub_dec_mono1 : forall Γ A B, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_sub A B)) -> dsub_dec (dsub_R_mono1 Γ A B).
Proof.
  dsub_shape. all: exact (dsub_dec_mono1_core _ _ _ Hu IH).
Qed.

Lemma dsub_dec_mono2 : forall Γ A B, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_sub A B)) -> dsub_dec (dsub_R_mono2 Γ A B).
Proof.
  dsub_shape. all: exact (dsub_dec_mono2_core _ _ _ Hu IH).
Qed.

(* ---------- (3) the deliverable ---------- *)

Lemma dsub_dec_or : forall P Q : Prop, dsub_dec P -> dsub_dec Q -> dsub_dec (P \/ Q).
Proof. unfold dsub_dec. tauto. Qed.

Lemma dec_sub : forall Γ A B, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_sub A B)) -> dec_red (cwk Γ (work_sub A B)).
Proof.
  intros Γ A B Hu IH.
  assert (Hd : dsub_dec (dsub_R Γ A B)).
  { unfold dsub_R.
    repeat apply dsub_dec_or;
    first [ exact (dsub_dec_top _ _ _ Hu IH) | exact (dsub_dec_bot _ _ _ Hu IH) | exact (dsub_dec_unit _ _ _ Hu IH) | exact (dsub_dec_tvar _ _ _ Hu IH)
          | exact (dsub_dec_subarrow _ _ _ Hu IH) | exact (dsub_dec_alll _ _ _ Hu IH) | exact (dsub_dec_all _ _ _ Hu IH)
          | exact (dsub_dec_arrow1 _ _ _ Hu IH) | exact (dsub_dec_arrow2 _ _ _ Hu IH) | exact (dsub_dec_mono1 _ _ _ Hu IH) | exact (dsub_dec_mono2 _ _ _ Hu IH)
          | exact (dsub_dec_inter1 _ _ _ Hu IH) | exact (dsub_dec_inter2 _ _ _ Hu IH) | exact (dsub_dec_inter3 _ _ _ Hu IH)
          | exact (dsub_dec_union1 _ _ _ Hu IH) | exact (dsub_dec_union2 _ _ _ Hu IH) | exact (dsub_dec_union3 _ _ _ Hu IH) ]. }
  destruct Hd as [H|H].
  - left. exact (dsub_bwd _ _ _ H).
  - right. intro h. exact (H (dsub_fwd _ _ _ h)).
Qed.


(* ======== module DecCE ======== *)

(* ===================================================================== *)
(* Module D-ce (prefix dce_): decidability of check / infer / infapp     *)
(* ===================================================================== *)

Lemma dce_nd : forall Γ X, X \notin atoms_awl Γ -> X \notin dom (awl_to_aenv Γ).
Proof. intros Γ X H Hin. apply H. apply atoms_awl_dom. exact Hin. Qed.

Lemma dce_nd_cvr : forall Γ X b Y,
  Y \notin dom (awl_to_aenv Γ) -> Y <> X -> Y \notin dom (awl_to_aenv (cvr Γ X b)).
Proof.
  intros Γ X b Y H1 H2. simpl. fsetdec.
Qed.

Lemma dce_nd_cwk : forall Γ w Y,
  Y \notin dom (awl_to_aenv Γ) -> Y \notin dom (awl_to_aenv (cwk Γ w)).
Proof. intros Γ w Y H. exact H. Qed.

Lemma dce_uniq_cvr : forall Γ X b,
  uniq (awl_to_aenv Γ) -> X \notin atoms_awl Γ -> uniq (awl_to_aenv (cvr Γ X b)).
Proof. intros. apply uniq_cvr; auto using dce_nd. Qed.

(* ===================================================================== *)
(* CHECK                                                                 *)
(* ===================================================================== *)

Definition dce_chk_absarrow (Γ:aworklist) (e:exp) (A:typ) : Prop :=
  match e, A with
  | exp_abs e1, typ_arrow A1 A2 =>
      exists L, forall x, x \notin L ->
        a_wl_red (cwk (cvr Γ x (abind_var_typ A1)) (work_check (open_exp_wrt_exp e1 (exp_var_f x)) A2))
  | _, _ => False
  end.

Definition dce_chk_absetvar (Γ:aworklist) (e:exp) (A:typ) : Prop :=
  match e, A with
  | exp_abs e1, typ_var_f X =>
      binds X abind_etvar_empty (awl_to_aenv Γ) /\
      exists L, forall x, x \notin L -> forall X1, X1 \notin (L \u {{x}}) ->
        forall X2, X2 \notin (L \u {{x}} \u {{X1}}) -> prem_chk_absetvar Γ X e1 x X1 X2
  | _, _ => False
  end.

Definition dce_chk_abstop (Γ:aworklist) (e:exp) (A:typ) : Prop :=
  match e, A with
  | exp_abs e1, typ_top =>
      exists L, forall x, x \notin L ->
        a_wl_red (cwk (cvr Γ x (abind_var_typ typ_bot)) (work_check (open_exp_wrt_exp e1 (exp_var_f x)) typ_top))
  | _, _ => False
  end.

Definition dce_chk_inter (Γ:aworklist) (e:exp) (A:typ) : Prop :=
  match A with
  | typ_intersection A1 A2 => a_wl_red (cwk (cwk Γ (work_check e A1)) (work_check e A2))
  | _ => False
  end.

Definition dce_chk_union1 (Γ:aworklist) (e:exp) (A:typ) : Prop :=
  match A with
  | typ_union A1 A2 => a_wl_red (cwk Γ (work_check e A1))
  | _ => False
  end.

Definition dce_chk_union2 (Γ:aworklist) (e:exp) (A:typ) : Prop :=
  match A with
  | typ_union A1 A2 => a_wl_red (cwk Γ (work_check e A2))
  | _ => False
  end.

Lemma dce_chk_iff : forall Γ e A,
  a_wl_red (cwk Γ (work_check e A)) <->
  (a_wl_red (cwk Γ (work_infer e (conts_sub A))) \/ dce_chk_absarrow Γ e A \/ dce_chk_absetvar Γ e A \/
   dce_chk_abstop Γ e A \/ dce_chk_inter Γ e A \/ dce_chk_union1 Γ e A \/ dce_chk_union2 Γ e A).
Proof.
  intros Γ e A. split.
  - intro H. inversion H; subst.
    + left. assumption.
    + right; left. simpl. eexists; eassumption.
    + right; right; left. simpl. split; [assumption | eexists; eassumption].
    + right; right; right; left. simpl. eexists; eassumption.
    + right; right; right; right; left. simpl. assumption.
    + right; right; right; right; right; left. simpl. assumption.
    + right; right; right; right; right; right. simpl. assumption.
  - intros [H|[H|[H|[H|[H|[H|H]]]]]].
    + apply a_wl_red__chk_sub. assumption.
    + destruct e; simpl in H; try contradiction. destruct A; simpl in H; try contradiction.
      destruct H as [L H]. eapply a_wl_red__chk_absarrow; eassumption.
    + destruct e; simpl in H; try contradiction. destruct A; simpl in H; try contradiction.
      destruct H as [Hb [L H]]. eapply a_wl_red__chk_absetvar; eassumption.
    + destruct e; simpl in H; try contradiction. destruct A; simpl in H; try contradiction.
      destruct H as [L H]. eapply a_wl_red__chk_abstop; eassumption.
    + destruct A; simpl in H; try contradiction. apply a_wl_red__chk_inter. assumption.
    + destruct A; simpl in H; try contradiction. apply a_wl_red__chk_union1. assumption.
    + destruct A; simpl in H; try contradiction. apply a_wl_red__chk_union2. assumption.
Qed.

Ltac dce_nomatch := right; let dce_H := fresh in intro dce_H; simpl in dce_H; contradiction.

Lemma dce_dec_chk_absarrow : forall Γ e A, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_check e A)) ->
  dce_chk_absarrow Γ e A \/ ~ dce_chk_absarrow Γ e A.
Proof.
  intros Γ e A Hu IH.
  destruct e; try dce_nomatch. destruct A; try dce_nomatch. simpl.
  apply cof_dec1 with (S := atoms_awl Γ \u atoms_exp e \u ftvar_in_typ A1 \u ftvar_in_typ A2).
  - intros x y Hx Hy H. exact (rn_chk_absarrow _ _ _ _ _ _ Hx Hy H).
  - intros x Hx. apply IH.
    + apply lt_chk_absarrow.
    + apply uniq_cwk, dce_uniq_cvr; [exact Hu | fsetdec].
Qed.

Lemma dce_dec_chk_abstop : forall Γ e A, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_check e A)) ->
  dce_chk_abstop Γ e A \/ ~ dce_chk_abstop Γ e A.
Proof.
  intros Γ e A Hu IH.
  destruct e; try dce_nomatch. destruct A; try dce_nomatch. simpl.
  apply cof_dec1 with (S := atoms_awl Γ \u atoms_exp e).
  - intros x y Hx Hy H. exact (rn_chk_abstop _ _ _ _ Hx Hy H).
  - intros x Hx. apply IH.
    + apply lt_chk_abstop.
    + apply uniq_cwk, dce_uniq_cvr; [exact Hu | fsetdec].
Qed.

Lemma dce_dec_prem_absetvar : forall Γ X e x X1 X2,
  uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_check (exp_abs e) (typ_var_f X))) ->
  binds X abind_etvar_empty (awl_to_aenv Γ) ->
  X1 \notin atoms_awl Γ -> X2 \notin atoms_awl Γ -> x \notin atoms_awl Γ ->
  x <> X1 -> x <> X2 -> X1 <> X2 ->
  prem_chk_absetvar Γ X e x X1 X2 \/ ~ prem_chk_absetvar Γ X e x X1 X2.
Proof.
  intros Γ X e x X1 X2 Hu IH Hb H1 H2 H3 Hx1 Hx2 H12.
  assert (HuW : uniq (awl_to_aenv (cwk (cvr (cvr (cvr Γ X1 abind_etvar_empty) X2 abind_etvar_empty) x (abind_var_typ (typ_var_f X1))) (work_check (open_exp_wrt_exp e (exp_var_f x)) (typ_var_f X2))))).
  { apply uniq_cwk. apply uniq_cvr.
    - apply uniq_cvr.
      + apply uniq_cvr; auto using dce_nd.
      + apply dce_nd_cvr; auto using dce_nd.
    - apply dce_nd_cvr; [apply dce_nd_cvr|]; auto using dce_nd. }
  destruct (awl_subst_dec _ X (typ_arrow (typ_var_f X1) (typ_var_f X2)) HuW) as [[G1 [G2 Hs]] | Hn].
  - destruct (IH (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X G2) G1)
      (lt_chk_absetvar _ _ _ _ _ _ _ _ Hb H12 (dce_nd _ _ H1) (dce_nd _ _ H2) Hs)
      (awl_subst_uniq _ _ _ _ _ HuW Hs)) as [Hr|Hr].
    + left. intros G1' G2' Hs'.
      destruct (awl_subst_fun _ _ _ _ _ _ _ HuW Hs Hs') as [E1 E2]. subst. exact Hr.
    + right. intro Hp. apply Hr. apply Hp. exact Hs.
  - left. intros G1 G2 Hs. exfalso. apply Hn. eauto.
Qed.

Lemma dce_dec_chk_absetvar : forall Γ e A, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_check e A)) ->
  dce_chk_absetvar Γ e A \/ ~ dce_chk_absetvar Γ e A.
Proof.
  intros Γ e A Hu IH.
  destruct e; try dce_nomatch. destruct A; try dce_nomatch. simpl.
  destruct (dec_binds_etvar (awl_to_aenv Γ) X) as [Hb|Hb]; [|right; intros [? _]; contradiction].
  destruct (cof_dec3 (fun x X1 X2 => prem_chk_absetvar Γ X e x X1 X2)
              (atoms_awl Γ \u {{X}} \u atoms_exp e)) as [H|H].
  - intros x X1 X2 y Y1 Y2; intros.
    eapply rn_chk_absetvar with (x:=x) (X1:=X1) (X2:=X2); eauto.
  - intros. apply dce_dec_prem_absetvar; auto; fsetdec.
  - left. split; assumption.
  - right. intros [_ H']. apply H. exact H'.
Qed.

Lemma dce_dec_chk_inter : forall Γ e A, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_check e A)) ->
  dce_chk_inter Γ e A \/ ~ dce_chk_inter Γ e A.
Proof.
  intros Γ e A Hu IH.
  destruct A; try dce_nomatch. simpl.
  apply IH.
  - apply lt_chk_inter.
  - repeat apply uniq_cwk. assumption.
Qed.

Lemma dce_dec_chk_union1 : forall Γ e A, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_check e A)) ->
  dce_chk_union1 Γ e A \/ ~ dce_chk_union1 Γ e A.
Proof.
  intros Γ e A Hu IH.
  destruct A; try dce_nomatch. simpl.
  apply IH.
  - apply lt_chk_union1.
  - repeat apply uniq_cwk. assumption.
Qed.

Lemma dce_dec_chk_union2 : forall Γ e A, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_check e A)) ->
  dce_chk_union2 Γ e A \/ ~ dce_chk_union2 Γ e A.
Proof.
  intros Γ e A Hu IH.
  destruct A; try dce_nomatch. simpl.
  apply IH.
  - apply lt_chk_union2.
  - repeat apply uniq_cwk. assumption.
Qed.

Lemma dec_check : forall Γ e A, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_check e A)) -> dec_red (cwk Γ (work_check e A)).
Proof.
  intros Γ e A Hu IH. unfold dec_red. rewrite dce_chk_iff.
  pose proof (dce_dec_chk_absarrow _ _ _ Hu IH) as D2.
  pose proof (dce_dec_chk_absetvar _ _ _ Hu IH) as D3.
  pose proof (dce_dec_chk_abstop _ _ _ Hu IH) as D4.
  pose proof (dce_dec_chk_inter _ _ _ Hu IH) as D5.
  pose proof (dce_dec_chk_union1 _ _ _ Hu IH) as D6.
  pose proof (dce_dec_chk_union2 _ _ _ Hu IH) as D7.
  assert (D1 : a_wl_red (cwk Γ (work_infer e (conts_sub A))) \/ ~ a_wl_red (cwk Γ (work_infer e (conts_sub A)))).
  { apply IH; [apply lt_chk_sub | apply uniq_cwk; assumption]. }
  tauto.
Qed.

(* ===================================================================== *)
(* INFER                                                                 *)
(* ===================================================================== *)

Definition dce_inf_var (Γ:aworklist) (e:exp) (cs:conts) : Prop :=
  match e with
  | exp_var_f x => exists A, binds x (abind_var_typ A) (awl_to_aenv Γ) /\ a_wl_red (cwk Γ (work_applys cs A))
  | _ => False
  end.

Definition dce_inf_anno (Γ:aworklist) (e:exp) (cs:conts) : Prop :=
  match e with
  | exp_anno e1 A => a_wl_red (cwk (cwk Γ (work_applys cs A)) (work_check e1 A))
  | _ => False
  end.

Definition dce_inf_tabs (Γ:aworklist) (e:exp) (cs:conts) : Prop :=
  match e with
  | exp_tabs (exp_anno e1 A) =>
      exists L, forall X, X \notin L ->
        a_wl_red (cwk (cvr (cwk Γ (work_applys cs (typ_all A))) X abind_tvar_empty)
                      (work_check (open_exp_wrt_typ e1 (typ_var_f X)) (open_typ_wrt_typ A (typ_var_f X))))
  | _ => False
  end.

Definition dce_inf_abs_mono (Γ:aworklist) (e:exp) (cs:conts) : Prop :=
  match e with
  | exp_abs e1 =>
      exists L, forall x, x \notin L -> forall X1, X1 \notin (L \u {{x}}) -> forall X2, X2 \notin (L \u {{x}} \u {{X1}}) ->
        a_wl_red (cwk (cvr (cwk (cvr (cvr Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
                                (work_applys cs (typ_arrow (typ_var_f X1) (typ_var_f X2)))) x (abind_var_typ (typ_var_f X1)))
                      (work_check (open_exp_wrt_exp e1 (exp_var_f x)) (typ_var_f X2)))
  | _ => False
  end.

Definition dce_inf_unit (Γ:aworklist) (e:exp) (cs:conts) : Prop :=
  match e with
  | exp_unit => a_wl_red (cwk Γ (work_applys cs typ_unit))
  | _ => False
  end.

Definition dce_inf_app (Γ:aworklist) (e:exp) (cs:conts) : Prop :=
  match e with
  | exp_app e1 e2 => a_wl_red (cwk Γ (work_infer e1 (conts_infabs (contd_infapp e2 cs))))
  | _ => False
  end.

Definition dce_inf_tapp (Γ:aworklist) (e:exp) (cs:conts) : Prop :=
  match e with
  | exp_tapp e1 B => a_wl_red (cwk Γ (work_infer e1 (conts_inftapp B cs)))
  | _ => False
  end.

Lemma dce_inf_iff : forall Γ e cs,
  a_wl_red (cwk Γ (work_infer e cs)) <->
  (dce_inf_var Γ e cs \/ dce_inf_anno Γ e cs \/ dce_inf_tabs Γ e cs \/ dce_inf_abs_mono Γ e cs \/
   dce_inf_unit Γ e cs \/ dce_inf_app Γ e cs \/ dce_inf_tapp Γ e cs).
Proof.
  intros Γ e cs. split.
  - intro H. inversion H; subst.
    + left. simpl. eexists; split; eassumption.
    + right; left. simpl. assumption.
    + right; right; left. simpl. eexists; eassumption.
    + right; right; right; left. simpl. eexists; eassumption.
    + right; right; right; right; left. simpl. assumption.
    + right; right; right; right; right; left. simpl. assumption.
    + right; right; right; right; right; right. simpl. assumption.
  - intros [H|[H|[H|[H|[H|[H|H]]]]]].
    + destruct e; simpl in H; try contradiction.
      destruct H as [A [Hb H]]. eapply a_wl_red__inf_var; eassumption.
    + destruct e; simpl in H; try contradiction. apply a_wl_red__inf_anno. assumption.
    + destruct e; simpl in H; try contradiction. destruct e; simpl in H; try contradiction.
      destruct H as [L H]. eapply a_wl_red__inf_tabs; eassumption.
    + destruct e; simpl in H; try contradiction.
      destruct H as [L H]. eapply a_wl_red__inf_abs_mono; eassumption.
    + destruct e; simpl in H; try contradiction. apply a_wl_red__inf_unit. assumption.
    + destruct e; simpl in H; try contradiction. apply a_wl_red__inf_app. assumption.
    + destruct e; simpl in H; try contradiction. apply a_wl_red__inf_tapp. assumption.
Qed.

Lemma dce_dec_inf_var : forall Γ e cs, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_infer e cs)) ->
  dce_inf_var Γ e cs \/ ~ dce_inf_var Γ e cs.
Proof.
  intros Γ e cs Hu IH.
  destruct e; try dce_nomatch. simpl.
  destruct (dec_binds_var_typ (awl_to_aenv Γ) x) as [[A HA]|Hn].
  - destruct (IH (cwk Γ (work_applys cs A)) (lt_inf_var _ _ _ _) (uniq_cwk _ _ Hu)) as [Hr|Hr].
    + left. eauto.
    + right. intros [A' [HA' Hr']].
      assert (E : abind_var_typ A = abind_var_typ A') by (eapply binds_unique; eauto).
      injection E as E. subst. contradiction.
  - right. intros [A' [HA' _]]. apply Hn. eauto.
Qed.

Lemma dce_dec_inf_anno : forall Γ e cs, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_infer e cs)) ->
  dce_inf_anno Γ e cs \/ ~ dce_inf_anno Γ e cs.
Proof.
  intros Γ e cs Hu IH.
  destruct e; try dce_nomatch. simpl.
  apply IH.
  - apply lt_inf_anno.
  - repeat apply uniq_cwk. assumption.
Qed.

Lemma dce_dec_inf_tabs : forall Γ e cs, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_infer e cs)) ->
  dce_inf_tabs Γ e cs \/ ~ dce_inf_tabs Γ e cs.
Proof.
  intros Γ e cs Hu IH.
  destruct e; try dce_nomatch. destruct e; try dce_nomatch. simpl.
  apply cof_dec1 with (S := atoms_awl Γ \u atoms_exp e \u ftvar_in_typ A \u atoms_conts cs).
  - intros x y Hx Hy H. exact (rn_inf_tabs _ _ _ _ _ _ Hx Hy H).
  - intros X HX. apply IH.
    + apply lt_inf_tabs.
    + apply dce_uniq_cvr.
      * apply uniq_cwk. assumption.
      * simpl. fsetdec.
Qed.

Lemma dce_dec_inf_abs_mono : forall Γ e cs, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_infer e cs)) ->
  dce_inf_abs_mono Γ e cs \/ ~ dce_inf_abs_mono Γ e cs.
Proof.
  intros Γ e cs Hu IH.
  destruct e; try dce_nomatch. simpl.
  apply cof_dec3 with (P := fun x X1 X2 =>
    a_wl_red (cwk (cvr (cwk (cvr (cvr Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
                            (work_applys cs (typ_arrow (typ_var_f X1) (typ_var_f X2)))) x (abind_var_typ (typ_var_f X1)))
                  (work_check (open_exp_wrt_exp e (exp_var_f x)) (typ_var_f X2))))
    (S := atoms_awl Γ \u atoms_exp e \u atoms_conts cs).
  - intros x X1 X2 y Y1 Y2; intros.
    eapply rn_inf_abs_mono with (x:=x) (X1:=X1) (X2:=X2); eauto.
  - intros x X1 X2 Hx H1 H2 Hx1 Hx2 H12. apply IH.
    + apply lt_inf_abs_mono.
    + apply uniq_cwk. apply uniq_cvr.
      * apply uniq_cwk. apply uniq_cvr.
        -- apply dce_uniq_cvr; [exact Hu | fsetdec].
        -- apply dce_nd_cvr; [apply dce_nd; fsetdec | auto using not_eq_sym].
      * apply dce_nd_cwk. apply dce_nd_cvr; [apply dce_nd_cvr; [apply dce_nd; fsetdec | auto using not_eq_sym] | auto using not_eq_sym].
Qed.

Lemma dce_dec_inf_unit : forall Γ e cs, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_infer e cs)) ->
  dce_inf_unit Γ e cs \/ ~ dce_inf_unit Γ e cs.
Proof.
  intros Γ e cs Hu IH.
  destruct e; try dce_nomatch. simpl.
  apply IH.
  - apply lt_inf_unit.
  - apply uniq_cwk. assumption.
Qed.

Lemma dce_dec_inf_app : forall Γ e cs, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_infer e cs)) ->
  dce_inf_app Γ e cs \/ ~ dce_inf_app Γ e cs.
Proof.
  intros Γ e cs Hu IH.
  destruct e; try dce_nomatch. simpl.
  apply IH.
  - apply lt_inf_app.
  - apply uniq_cwk. assumption.
Qed.

Lemma dce_dec_inf_tapp : forall Γ e cs, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_infer e cs)) ->
  dce_inf_tapp Γ e cs \/ ~ dce_inf_tapp Γ e cs.
Proof.
  intros Γ e cs Hu IH.
  destruct e; try dce_nomatch. simpl.
  apply IH.
  - apply lt_inf_tapp.
  - apply uniq_cwk. assumption.
Qed.

Lemma dec_infer : forall Γ e cs, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_infer e cs)) -> dec_red (cwk Γ (work_infer e cs)).
Proof.
  intros Γ e cs Hu IH. unfold dec_red. rewrite dce_inf_iff.
  pose proof (dce_dec_inf_var _ _ _ Hu IH) as D1.
  pose proof (dce_dec_inf_anno _ _ _ Hu IH) as D2.
  pose proof (dce_dec_inf_tabs _ _ _ Hu IH) as D3.
  pose proof (dce_dec_inf_abs_mono _ _ _ Hu IH) as D4.
  pose proof (dce_dec_inf_unit _ _ _ Hu IH) as D5.
  pose proof (dce_dec_inf_app _ _ _ Hu IH) as D6.
  pose proof (dce_dec_inf_tapp _ _ _ Hu IH) as D7.
  tauto.
Qed.

(* ===================================================================== *)
(* INFAPP                                                                *)
(* ===================================================================== *)

Lemma dec_infapp : forall Γ A B e cs, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_infapp A B e cs)) -> dec_red (cwk Γ (work_infapp A B e cs)).
Proof.
  intros Γ A B e cs Hu IH.
  assert (D : a_wl_red (cwk (cwk Γ (work_applys cs B)) (work_check e A)) \/
              ~ a_wl_red (cwk (cwk Γ (work_applys cs B)) (work_check e A))).
  { apply IH; [apply lt_infapp | repeat apply uniq_cwk; assumption]. }
  unfold dec_red. destruct D as [D|D].
  - left. apply a_wl_red__infapp. assumption.
  - right. intro H. apply D. inversion H; subst. assumption.
Qed.


(* ======== module DecPipe ======== *)

(* ===== D-pipe (prefix dpp_) : decidability of the pipeline work items ===== *)

Lemma dpp_iff : forall (Γ0:aworklist) (P:Prop),
  (P -> a_wl_red Γ0) -> (a_wl_red Γ0 -> P) -> (P \/ ~ P) -> dec_red Γ0.
Proof.
  intros Γ0 P h1 h2 h3. unfold dec_red.
  destruct h3 as [h|h]; [left; auto | right; intro H; auto].
Qed.

Lemma dpp_notin_dom : forall Γ X, X \notin atoms_awl Γ -> X \notin dom (awl_to_aenv Γ).
Proof.
  intros Γ X H H1. apply H. apply atoms_awl_dom. exact H1.
Qed.

Lemma dpp_dec_or : forall P Q : Prop, (P \/ ~ P) -> (Q \/ ~ Q) -> (P \/ Q) \/ ~ (P \/ Q).
Proof. intros P Q [h|h] [h'|h']; tauto. Qed.

Ltac dpp_none := right; intro dpp_H; inversion dpp_H.

(* decision of a plain premise *)
Ltac dpp_prem IH U l :=
  let h := fresh "dpp_h" in
  destruct (IH _ l (uniq_cwk _ _ U)) as [h|h]; [left; exact h | right; exact h].

(* ------------------------------------------------------------------ *)
(* infabs                                                              *)
(* ------------------------------------------------------------------ *)

Lemma dpp_infabs_etvar_dec : forall Γ X cd X1 X2,
  uniq (awl_to_aenv Γ) ->
  IHfor (cwk Γ (work_infabs (typ_var_f X) cd)) ->
  binds X abind_etvar_empty (awl_to_aenv Γ) ->
  X1 \notin atoms_awl Γ -> X2 \notin atoms_awl Γ -> X1 <> X2 ->
  prem_infabs_etvar Γ X cd X1 X2 \/ ~ prem_infabs_etvar Γ X cd X1 X2.
Proof.
  intros Γ X cd X1 X2 U IH hb h1 h2 hne.
  assert (n1 : X1 \notin dom (awl_to_aenv Γ)) by (apply dpp_notin_dom; auto).
  assert (n2 : X2 \notin dom (awl_to_aenv Γ)) by (apply dpp_notin_dom; auto).
  assert (U1 : uniq (awl_to_aenv (cvr (cvr Γ X1 abind_etvar_empty) X2 abind_etvar_empty))).
  { apply uniq_cvr; [apply uniq_cvr; auto|].
    simpl. fsetdec. }
  assert (U2 := uniq_cwk _ (work_infabs (typ_arrow (typ_var_f X1) (typ_var_f X2)) cd) U1).
  destruct (awl_subst_dec _ X (typ_arrow (typ_var_f X1) (typ_var_f X2)) U2) as [[Γ1 [Γ2 hs]]|hn].
  - destruct (IH (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X Γ2) Γ1)
                (lt_infabs_etvar _ _ _ _ _ _ _ hb hne n1 n2 hs)
                (awl_subst_uniq _ _ _ _ _ U2 hs)) as [h|h].
    + left. intros Γ1' Γ2' hs'.
      destruct (awl_subst_fun _ _ _ _ _ _ _ U2 hs hs') as [e1 e2]. subst. exact h.
    + right. intro p. apply h. exact (p _ _ hs).
  - left. intros Γ1 Γ2 hs. exfalso. apply hn. exists Γ1, Γ2. exact hs.
Qed.

Lemma dec_infabs : forall Γ A cd, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_infabs A cd)) -> dec_red (cwk Γ (work_infabs A cd)).
Proof.
  intros Γ A cd U IH.
  destruct A as [| | | | X | A1 A2 | A1 | A1 A2 | A1 A2].
  - dpp_none.
  - dpp_none.
  - (* bot *)
    apply (dpp_iff _ (a_wl_red (cwk Γ (work_infabs (typ_arrow typ_top typ_bot) cd)))).
    + intro h. apply a_wl_red__infabs_bot. exact h.
    + intro H. inversion H; subst. assumption.
    + dpp_prem IH U (lt_infabs_bot Γ cd).
  - dpp_none.
  - (* var_f *)
    apply (dpp_iff _ (binds X abind_etvar_empty (awl_to_aenv Γ) /\
      exists L, forall X1, X1 \notin L -> forall X2, X2 \notin (L \u {{X1}}) -> prem_infabs_etvar Γ X cd X1 X2)).
    + intros [hb [L h]]. apply (a_wl_red__infabs_etvar L); [exact hb|].
      intros X1 h1 X2 h2 Γ1 Γ2 hs. exact (h X1 h1 X2 h2 Γ1 Γ2 hs).
    + intro H. inversion H; subst. split; [assumption|]. eexists. eassumption.
    + destruct (dec_binds_etvar (awl_to_aenv Γ) X) as [hb|hb].
      * destruct (cof_dec2 (fun X1 X2 => prem_infabs_etvar Γ X cd X1 X2)
                   (atoms_awl Γ \u {{X}} \u atoms_contd cd)) as [h|h].
        -- intros X1 X2 Y1 Y2 a1 a2 a3 a4 b1 b2 b3 b4 b5 b6 p.
           exact (rn_infabs_etvar _ _ _ _ _ _ _ a1 a2 a3 a4 b1 b2 b3 b4 b5 b6 p).
        -- intros X1 X2 a1 a2 b1.
           apply (dpp_infabs_etvar_dec Γ X cd X1 X2 U IH hb); auto.
        -- left. split; assumption.
        -- right. intros [_ h']. exact (h h').
      * right. intros [hb' _]. exact (hb hb').
  - (* arrow *)
    apply (dpp_iff _ (a_wl_red (cwk Γ (work_applyd cd A1 A2)))).
    + intro h. apply a_wl_red__infabs_arr. exact h.
    + intro H. inversion H; subst. assumption.
    + dpp_prem IH U (lt_infabs_arr Γ A1 A2 cd).
  - (* all *)
    apply (dpp_iff _ (exists L, forall X, X \notin L -> a_wl_red (cwk (cvr Γ X abind_etvar_empty) (work_infabs (open_typ_wrt_typ A1 (typ_var_f X)) cd)))).
    + intros [L h]. exact (a_wl_red__infabs_all L _ _ _ h).
    + intro H. inversion H; subst. eexists. eassumption.
    + apply (cof_dec1 (fun X => a_wl_red (cwk (cvr Γ X abind_etvar_empty) (work_infabs (open_typ_wrt_typ A1 (typ_var_f X)) cd)))
                      (atoms_awl Γ \u ftvar_in_typ A1 \u atoms_contd cd)).
      * intros X Y hX hY h. exact (rn_infabs_all _ _ _ _ _ hX hY h).
      * intros X hX.
        assert (X \notin atoms_awl Γ) by fsetdec.
        pose proof (uniq_cwk _ (work_infabs (open_typ_wrt_typ A1 (typ_var_f X)) cd)
                      (uniq_cvr _ X abind_etvar_empty U (dpp_notin_dom _ _ H))) as U'.
        exact (IH _ (lt_infabs_all Γ X A1 cd) U').
  - (* union *)
    apply (dpp_iff _ (a_wl_red (cwk Γ (work_infabs A1 (contd_infabsunion A2 cd))))).
    + intro h. apply a_wl_red__infabs_union. exact h.
    + intro H. inversion H; subst. assumption.
    + dpp_prem IH U (lt_infabs_union Γ A1 A2 cd).
  - (* intersection *)
    apply (dpp_iff _ (a_wl_red (cwk Γ (work_infabs A1 cd)) \/ a_wl_red (cwk Γ (work_infabs A2 cd)))).
    + intros [h|h]; [apply a_wl_red__infabs_inter1 | apply a_wl_red__infabs_inter2]; exact h.
    + intro H. inversion H; subst; [left|right]; assumption.
    + apply dpp_dec_or;
      [ exact (IH _ (lt_infabs_inter1 Γ A1 A2 cd) (uniq_cwk _ _ U))
      | exact (IH _ (lt_infabs_inter2 Γ A1 A2 cd) (uniq_cwk _ _ U)) ].
Qed.

Lemma dec_infabsunion : forall Γ A1 B1 A2 cd, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_infabsunion A1 B1 A2 cd)) -> dec_red (cwk Γ (work_infabsunion A1 B1 A2 cd)).
Proof.
  intros Γ A1 B1 A2 cd U IH.
  apply (dpp_iff _ (a_wl_red (cwk Γ (work_infabs A2 (contd_unioninfabs A1 B1 cd))))).
  - intro h. apply a_wl_red__infabsunion. exact h.
  - intro H. inversion H; subst. assumption.
  - dpp_prem IH U (lt_infabsunion Γ A1 B1 A2 cd).
Qed.

Lemma dec_unioninfabs : forall Γ A1 B1 A2 B2 cd, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_unioninfabs A1 B1 A2 B2 cd)) -> dec_red (cwk Γ (work_unioninfabs A1 B1 A2 B2 cd)).
Proof.
  intros Γ A1 B1 A2 B2 cd U IH.
  apply (dpp_iff _ (a_wl_red (cwk Γ (work_applyd cd (typ_intersection A1 A2) (typ_union B1 B2))))).
  - intro h. apply a_wl_red__unioninfabs. exact h.
  - intro H. inversion H; subst. assumption.
  - dpp_prem IH U (lt_unioninfabs Γ A2 B2 A1 B1 cd).
Qed.

(* ------------------------------------------------------------------ *)
(* inftapp                                                             *)
(* ------------------------------------------------------------------ *)

Lemma dec_inftapp : forall Γ A1 A2 cs, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_inftapp A1 A2 cs)) -> dec_red (cwk Γ (work_inftapp A1 A2 cs)).
Proof.
  intros Γ A1 A2 cs U IH.
  destruct A1 as [| | | | X | B1 B2 | B1 | B1 B2 | B1 B2].
  - dpp_none.
  - dpp_none.
  - apply (dpp_iff _ (a_wl_red (cwk Γ (work_applys cs typ_bot)))).
    + intro h. apply a_wl_red__inftapp_bot. exact h.
    + intro H. inversion H; subst. assumption.
    + dpp_prem IH U (lt_inftapp_bot Γ A2 cs).
  - dpp_none.
  - dpp_none.
  - dpp_none.
  - apply (dpp_iff _ (a_wl_red (cwk Γ (work_applys cs (open_typ_wrt_typ B1 A2))))).
    + intro h. apply a_wl_red__inftapp_all. exact h.
    + intro H. inversion H; subst. assumption.
    + dpp_prem IH U (lt_inftapp_all Γ B1 A2 cs).
  - apply (dpp_iff _ (a_wl_red (cwk Γ (work_inftapp B1 A2 (conts_inftappunion B2 A2 cs))))).
    + intro h. apply a_wl_red__inftapp_union. exact h.
    + intro H. inversion H; subst. assumption.
    + dpp_prem IH U (lt_inftapp_union Γ B1 B2 A2 cs).
  - apply (dpp_iff _ (a_wl_red (cwk Γ (work_inftapp B1 A2 cs)) \/ a_wl_red (cwk Γ (work_inftapp B2 A2 cs)))).
    + intros [h|h]; [apply a_wl_red__inftapp_inter1 | apply a_wl_red__inftapp_inter2]; exact h.
    + intro H. inversion H; subst; [left|right]; assumption.
    + apply dpp_dec_or;
      [ exact (IH _ (lt_inftapp_inter1 Γ B1 B2 A2 cs) (uniq_cwk _ _ U))
      | exact (IH _ (lt_inftapp_inter2 Γ B1 B2 A2 cs) (uniq_cwk _ _ U)) ].
Qed.

Lemma dec_inftappunion : forall Γ A1 A2 B cs, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_inftappunion A1 A2 B cs)) -> dec_red (cwk Γ (work_inftappunion A1 A2 B cs)).
Proof.
  intros Γ A1 A2 B cs U IH.
  apply (dpp_iff _ (a_wl_red (cwk Γ (work_inftapp A2 B (conts_unioninftapp A1 cs))))).
  - intro h. apply a_wl_red__inftappunion. exact h.
  - intro H. inversion H; subst. assumption.
  - dpp_prem IH U (lt_inftappunion Γ A1 A2 B cs).
Qed.

Lemma dec_unioninftapp : forall Γ A1 A2 cs, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_unioninftapp A1 A2 cs)) -> dec_red (cwk Γ (work_unioninftapp A1 A2 cs)).
Proof.
  intros Γ A1 A2 cs U IH.
  apply (dpp_iff _ (a_wl_red (cwk Γ (work_applys cs (typ_union A1 A2))))).
  - intro h. apply a_wl_red__unioninftapp. exact h.
  - intro H. inversion H; subst. assumption.
  - dpp_prem IH U (lt_unioninftapp Γ A2 A1 cs).
Qed.

(* ------------------------------------------------------------------ *)
(* applys / applyd                                                     *)
(* ------------------------------------------------------------------ *)

Ltac dpp_apply_inv :=
  lazymatch goal with
  | h : apply_conts _ _ _ |- _ => inversion h; subst
  | h : apply_contd _ _ _ _ |- _ => inversion h; subst
  end.

Lemma dec_applys : forall Γ cs A, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_applys cs A)) -> dec_red (cwk Γ (work_applys cs A)).
Proof.
  intros Γ cs A U IH.
  destruct cs as [cd | B cs | A1 A2 cs | A2 cs | B].
  - apply (dpp_iff _ (a_wl_red (cwk Γ (work_infabs A cd)))).
    + intro h. exact (a_wl_red__applys _ _ _ _ (apply_conts__infabs _ _) h).
    + intro H. inversion H; subst. dpp_apply_inv. assumption.
    + dpp_prem IH U (lt_applys Γ _ _ _ (apply_conts__infabs A cd)).
  - apply (dpp_iff _ (a_wl_red (cwk Γ (work_inftapp A B cs)))).
    + intro h. exact (a_wl_red__applys _ _ _ _ (apply_conts__inftapp _ _ _) h).
    + intro H. inversion H; subst. dpp_apply_inv. assumption.
    + dpp_prem IH U (lt_applys Γ _ _ _ (apply_conts__inftapp A B cs)).
  - apply (dpp_iff _ (a_wl_red (cwk Γ (work_inftappunion A A1 A2 cs)))).
    + intro h. exact (a_wl_red__applys _ _ _ _ (apply_conts__inftappunion _ _ _ _) h).
    + intro H. inversion H; subst. dpp_apply_inv. assumption.
    + dpp_prem IH U (lt_applys Γ _ _ _ (apply_conts__inftappunion A1 A2 A cs)).
  - apply (dpp_iff _ (a_wl_red (cwk Γ (work_unioninftapp A2 A cs)))).
    + intro h. exact (a_wl_red__applys _ _ _ _ (apply_conts__unioninftapp _ _ _) h).
    + intro H. inversion H; subst. dpp_apply_inv. assumption.
    + dpp_prem IH U (lt_applys Γ _ _ _ (apply_conts__unioninftapp A2 A cs)).
  - apply (dpp_iff _ (a_wl_red (cwk Γ (work_sub A B)))).
    + intro h. exact (a_wl_red__applys _ _ _ _ (apply_conts__sub _ _) h).
    + intro H. inversion H; subst. dpp_apply_inv. assumption.
    + dpp_prem IH U (lt_applys Γ _ _ _ (apply_conts__sub A B)).
Qed.

Lemma dec_applyd : forall Γ cd A B, uniq (awl_to_aenv Γ) -> IHfor (cwk Γ (work_applyd cd A B)) -> dec_red (cwk Γ (work_applyd cd A B)).
Proof.
  intros Γ cd A B U IH.
  destruct cd as [A2 c | e c | A1 C c].
  - apply (dpp_iff _ (a_wl_red (cwk Γ (work_infabsunion A B A2 c)))).
    + intro h. exact (a_wl_red__applyd _ _ _ _ _ (apply_contd__infabsunion _ _ _ _) h).
    + intro H. inversion H; subst. dpp_apply_inv. assumption.
    + dpp_prem IH U (lt_applyd Γ _ _ _ _ (apply_contd__infabsunion A2 A B c)).
  - apply (dpp_iff _ (a_wl_red (cwk Γ (work_infapp A B e c)))).
    + intro h. exact (a_wl_red__applyd _ _ _ _ _ (apply_contd__infapp _ _ _ _) h).
    + intro H. inversion H; subst. dpp_apply_inv. assumption.
    + dpp_prem IH U (lt_applyd Γ _ _ _ _ (apply_contd__infapp A B e c)).
  - apply (dpp_iff _ (a_wl_red (cwk Γ (work_unioninfabs A1 C A B c)))).
    + intro h. exact (a_wl_red__applyd _ _ _ _ _ (apply_contd__unioninfabs _ _ _ _ _) h).
    + intro H. inversion H; subst. dpp_apply_inv. assumption.
    + dpp_prem IH U (lt_applyd Γ _ _ _ _ (apply_contd__unioninfabs A1 A C B c)).
Qed.


(* ======== module DecMain ======== *)

(* ================================================================== *)
(* Main decidability theorem (D-gen, second file; prefix dg_)           *)
(* ================================================================== *)

Theorem dec_main : forall Γ, uniq (awl_to_aenv Γ) -> dec_red Γ.
Proof.
  refine (well_founded_induction wf_lt_wl (fun Γ => uniq (awl_to_aenv Γ) -> dec_red Γ) _).
  intros Γ IH Hu.
  destruct Γ as [|Γ X b|Γ w].
  - left. constructor.
  - destruct (IH Γ (lt_gc_var Γ X b) (uniq_of_cvr _ _ _ Hu)) as [H|H].
    + left. constructor. exact H.
    + right. intro Hc. inversion Hc; subst. apply H. assumption.
  - assert (Hih : IHfor (cwk Γ w)) by (intros Γ' Hlt Hu'; exact (IH Γ' Hlt Hu')).
    assert (Hu0 : uniq (awl_to_aenv Γ)) by exact Hu.
    destruct w.
    + apply dec_infer; assumption.
    + apply dec_check; assumption.
    + apply dec_infabs; assumption.
    + apply dec_infabsunion; assumption.
    + apply dec_infapp; assumption.
    + apply dec_inftapp; assumption.
    + apply dec_sub; assumption.
    + apply dec_inftappunion; assumption.
    + apply dec_unioninftapp; assumption.
    + apply dec_unioninfabs; assumption.
    + apply dec_applys; assumption.
    + apply dec_applyd; assumption.
Qed.

Lemma dg_uniq_of_twl : forall Γ, a_wf_twl Γ -> uniq (awl_to_aenv Γ).
Proof.
  intros Γ H. induction H; simpl; auto; constructor; auto.
Qed.

Lemma dg_uniq_of_wf : forall Γ, a_wf_wl Γ -> uniq (awl_to_aenv Γ).
Proof.
  intros Γ H. induction H; simpl; auto using dg_uniq_of_twl; constructor; auto.
Qed.

Theorem a_wf_wl_red_decidable_thm : forall Γ,
  ⊢ᵃʷₛ Γ ->
  Γ ⟶ᵃʷ⁎⋅ \/ ~ Γ ⟶ᵃʷ⁎⋅.
Proof.
  intros Γ H. exact (dec_main Γ (dg_uniq_of_wf Γ H)).
Qed.


