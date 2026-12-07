Require Import Coq.Program.Equality.

Require Import Program.Tactics.

Require Import Metalib.Metatheory.

Require Import List.

Require Import uni.notations.

Require Import uni.algo_worklist.def_extra.
Require Import Lia.

(* ===== P1 ===== *)

(* ===================== basic schemes and functions ===================== *)

Scheme conts_ind' := Induction for conts Sort Prop
  with contd_ind' := Induction for contd Sort Prop.
Combined Scheme conts_contd_mutind from conts_ind', contd_ind'.

Fixpoint ftv_exp (e:exp) : vars :=
  match e with
  | exp_unit => {}
  | exp_var_b _ => {}
  | exp_var_f _ => {}
  | exp_abs e => ftv_exp e
  | exp_app e1 e2 => ftv_exp e1 \u ftv_exp e2
  | exp_tabs e => ftv_exp e
  | exp_tapp e A => ftv_exp e \u ftvar_in_typ A
  | exp_anno e A => ftv_exp e \u ftvar_in_typ A
  end.

Fixpoint ftv_conts (cs:conts) : vars :=
  match cs with
  | conts_infabs cd => ftv_contd cd
  | conts_inftapp A cs => ftvar_in_typ A \u ftv_conts cs
  | conts_inftappunion A1 A2 cs => ftvar_in_typ A1 \u ftvar_in_typ A2 \u ftv_conts cs
  | conts_unioninftapp A cs => ftvar_in_typ A \u ftv_conts cs
  | conts_sub A => ftvar_in_typ A
  end
with ftv_contd (cd:contd) : vars :=
  match cd with
  | contd_infabsunion A cd => ftvar_in_typ A \u ftv_contd cd
  | contd_infapp e cs => ftv_exp e \u ftv_conts cs
  | contd_unioninfabs A B cd => ftvar_in_typ A \u ftvar_in_typ B \u ftv_contd cd
  end.

Definition ftv_work (w:work) : vars :=
  match w with
  | work_infer e cs => ftv_exp e \u ftv_conts cs
  | work_check e A => ftv_exp e \u ftvar_in_typ A
  | work_infabs A cd => ftvar_in_typ A \u ftv_contd cd
  | work_infabsunion A1 B1 A2 cd => ftvar_in_typ A1 \u ftvar_in_typ B1 \u ftvar_in_typ A2 \u ftv_contd cd
  | work_infapp A B e cs => ftvar_in_typ A \u ftvar_in_typ B \u ftv_exp e \u ftv_conts cs
  | work_inftapp A1 A2 cs => ftvar_in_typ A1 \u ftvar_in_typ A2 \u ftv_conts cs
  | work_sub A1 A2 => ftvar_in_typ A1 \u ftvar_in_typ A2
  | work_inftappunion A1 A2 B cs => ftvar_in_typ A1 \u ftvar_in_typ A2 \u ftvar_in_typ B \u ftv_conts cs
  | work_unioninftapp A1 A2 cs => ftvar_in_typ A1 \u ftvar_in_typ A2 \u ftv_conts cs
  | work_unioninfabs A1 B1 A2 B2 cd => ftvar_in_typ A1 \u ftvar_in_typ B1 \u ftvar_in_typ A2 \u ftvar_in_typ B2 \u ftv_contd cd
  | work_applys cs A => ftv_conts cs \u ftvar_in_typ A
  | work_applyd cd A B => ftv_contd cd \u ftvar_in_typ A \u ftvar_in_typ B
  end.

Definition ftv_abind (b:abind) : vars :=
  match b with
  | abind_var_typ A => ftvar_in_typ A
  | _ => {}
  end.

(* all names *)
Fixpoint fv_exp (e:exp) : vars :=
  match e with
  | exp_unit => {}
  | exp_var_b _ => {}
  | exp_var_f x => {{x}}
  | exp_abs e => fv_exp e
  | exp_app e1 e2 => fv_exp e1 \u fv_exp e2
  | exp_tabs e => fv_exp e
  | exp_tapp e A => fv_exp e \u ftvar_in_typ A
  | exp_anno e A => fv_exp e \u ftvar_in_typ A
  end.

Fixpoint nm_conts (cs:conts) : vars :=
  match cs with
  | conts_infabs cd => nm_contd cd
  | conts_inftapp A cs => ftvar_in_typ A \u nm_conts cs
  | conts_inftappunion A1 A2 cs => ftvar_in_typ A1 \u ftvar_in_typ A2 \u nm_conts cs
  | conts_unioninftapp A cs => ftvar_in_typ A \u nm_conts cs
  | conts_sub A => ftvar_in_typ A
  end
with nm_contd (cd:contd) : vars :=
  match cd with
  | contd_infabsunion A cd => ftvar_in_typ A \u nm_contd cd
  | contd_infapp e cs => fv_exp e \u nm_conts cs
  | contd_unioninfabs A B cd => ftvar_in_typ A \u ftvar_in_typ B \u nm_contd cd
  end.

Definition nm_work (w:work) : vars :=
  match w with
  | work_infer e cs => fv_exp e \u nm_conts cs
  | work_check e A => fv_exp e \u ftvar_in_typ A
  | work_infabs A cd => ftvar_in_typ A \u nm_contd cd
  | work_infabsunion A1 B1 A2 cd => ftvar_in_typ A1 \u ftvar_in_typ B1 \u ftvar_in_typ A2 \u nm_contd cd
  | work_infapp A B e cs => ftvar_in_typ A \u ftvar_in_typ B \u fv_exp e \u nm_conts cs
  | work_inftapp A1 A2 cs => ftvar_in_typ A1 \u ftvar_in_typ A2 \u nm_conts cs
  | work_sub A1 A2 => ftvar_in_typ A1 \u ftvar_in_typ A2
  | work_inftappunion A1 A2 B cs => ftvar_in_typ A1 \u ftvar_in_typ A2 \u ftvar_in_typ B \u nm_conts cs
  | work_unioninftapp A1 A2 cs => ftvar_in_typ A1 \u ftvar_in_typ A2 \u nm_conts cs
  | work_unioninfabs A1 B1 A2 B2 cd => ftvar_in_typ A1 \u ftvar_in_typ B1 \u ftvar_in_typ A2 \u ftvar_in_typ B2 \u nm_contd cd
  | work_applys cs A => nm_conts cs \u ftvar_in_typ A
  | work_applyd cd A B => nm_contd cd \u ftvar_in_typ A \u ftvar_in_typ B
  end.

Fixpoint nm_wl (Γ:aworklist) : vars :=
  match Γ with
  | aworklist_empty => {}
  | aworklist_cons_var Γ X b => {{X}} \u ftv_abind b \u nm_wl Γ
  | aworklist_cons_work Γ w => nm_work w \u nm_wl Γ
  end.

Lemma awl_to_aenv_app : forall Γ1 Γ2,
  awl_to_aenv (awl_app Γ1 Γ2) = awl_to_aenv Γ1 ++ awl_to_aenv Γ2.
Proof.
  induction Γ1; intros; simpl; auto. rewrite IHΓ1. auto.
Qed.

Lemma awl_app_assoc : forall Γ1 Γ2 Γ3,
  awl_app (awl_app Γ1 Γ2) Γ3 = awl_app Γ1 (awl_app Γ2 Γ3).
Proof. induction Γ1; intros; simpl; f_equal; auto. Qed.

(* ===================== swapping ===================== *)

Definition swa (X Y Z : atom) : atom :=
  if Z == X then Y else if Z == Y then X else Z.

Lemma swa_inv : forall X Y Z, swa X Y (swa X Y Z) = Z.
Proof.
  intros. unfold swa.
  destruct (Z == X); destruct (Z == Y); subst;
  repeat (match goal with |- context [?a == ?b] => destruct (a == b) end; subst; try congruence).
Qed.

Lemma swa_l : forall X Y, swa X Y X = Y.
Proof. intros. unfold swa. destruct (X == X); congruence. Qed.

Lemma swa_r : forall X Y, swa X Y Y = X.
Proof. intros. unfold swa. destruct (Y == X); destruct (Y == Y); congruence. Qed.

Lemma swa_other : forall X Y Z, Z <> X -> Z <> Y -> swa X Y Z = Z.
Proof. intros. unfold swa. destruct (Z == X); destruct (Z == Y); congruence. Qed.

Lemma swa_inj : forall X Y Z1 Z2, swa X Y Z1 = swa X Y Z2 -> Z1 = Z2.
Proof.
  intros. rewrite <- (swa_inv X Y Z1). rewrite <- (swa_inv X Y Z2). congruence.
Qed.

Fixpoint sw_typ (X Y : atom) (A:typ) : typ :=
  match A with
  | typ_var_f Z => typ_var_f (swa X Y Z)
  | typ_arrow A1 A2 => typ_arrow (sw_typ X Y A1) (sw_typ X Y A2)
  | typ_all A => typ_all (sw_typ X Y A)
  | typ_union A1 A2 => typ_union (sw_typ X Y A1) (sw_typ X Y A2)
  | typ_intersection A1 A2 => typ_intersection (sw_typ X Y A1) (sw_typ X Y A2)
  | A => A
  end.

Fixpoint sw_exp (X Y : atom) (e:exp) : exp :=
  match e with
  | exp_unit => exp_unit
  | exp_var_b n => exp_var_b n
  | exp_var_f x => exp_var_f (swa X Y x)
  | exp_abs e => exp_abs (sw_exp X Y e)
  | exp_app e1 e2 => exp_app (sw_exp X Y e1) (sw_exp X Y e2)
  | exp_tabs e => exp_tabs (sw_exp X Y e)
  | exp_tapp e A => exp_tapp (sw_exp X Y e) (sw_typ X Y A)
  | exp_anno e A => exp_anno (sw_exp X Y e) (sw_typ X Y A)
  end.

Fixpoint sw_conts (X Y : atom) (cs:conts) : conts :=
  match cs with
  | conts_infabs cd => conts_infabs (sw_contd X Y cd)
  | conts_inftapp A cs => conts_inftapp (sw_typ X Y A) (sw_conts X Y cs)
  | conts_inftappunion A1 A2 cs => conts_inftappunion (sw_typ X Y A1) (sw_typ X Y A2) (sw_conts X Y cs)
  | conts_unioninftapp A cs => conts_unioninftapp (sw_typ X Y A) (sw_conts X Y cs)
  | conts_sub A => conts_sub (sw_typ X Y A)
  end
with sw_contd (X Y : atom) (cd:contd) : contd :=
  match cd with
  | contd_infabsunion A cd => contd_infabsunion (sw_typ X Y A) (sw_contd X Y cd)
  | contd_infapp e cs => contd_infapp (sw_exp X Y e) (sw_conts X Y cs)
  | contd_unioninfabs A B cd => contd_unioninfabs (sw_typ X Y A) (sw_typ X Y B) (sw_contd X Y cd)
  end.

Definition sw_work (X Y : atom) (w:work) : work :=
  match w with
  | work_infer e cs => work_infer (sw_exp X Y e) (sw_conts X Y cs)
  | work_check e A => work_check (sw_exp X Y e) (sw_typ X Y A)
  | work_infabs A cd => work_infabs (sw_typ X Y A) (sw_contd X Y cd)
  | work_infabsunion A1 B1 A2 cd => work_infabsunion (sw_typ X Y A1) (sw_typ X Y B1) (sw_typ X Y A2) (sw_contd X Y cd)
  | work_infapp A B e cs => work_infapp (sw_typ X Y A) (sw_typ X Y B) (sw_exp X Y e) (sw_conts X Y cs)
  | work_inftapp A1 A2 cs => work_inftapp (sw_typ X Y A1) (sw_typ X Y A2) (sw_conts X Y cs)
  | work_sub A1 A2 => work_sub (sw_typ X Y A1) (sw_typ X Y A2)
  | work_inftappunion A1 A2 B cs => work_inftappunion (sw_typ X Y A1) (sw_typ X Y A2) (sw_typ X Y B) (sw_conts X Y cs)
  | work_unioninftapp A1 A2 cs => work_unioninftapp (sw_typ X Y A1) (sw_typ X Y A2) (sw_conts X Y cs)
  | work_unioninfabs A1 B1 A2 B2 cd => work_unioninfabs (sw_typ X Y A1) (sw_typ X Y B1) (sw_typ X Y A2) (sw_typ X Y B2) (sw_contd X Y cd)
  | work_applys cs A => work_applys (sw_conts X Y cs) (sw_typ X Y A)
  | work_applyd cd A B => work_applyd (sw_contd X Y cd) (sw_typ X Y A) (sw_typ X Y B)
  end.

Definition sw_abind (X Y : atom) (b:abind) : abind :=
  match b with
  | abind_var_typ A => abind_var_typ (sw_typ X Y A)
  | b => b
  end.

Fixpoint sw_wl (X Y : atom) (Γ:aworklist) : aworklist :=
  match Γ with
  | aworklist_empty => aworklist_empty
  | aworklist_cons_var Γ Z b => aworklist_cons_var (sw_wl X Y Γ) (swa X Y Z) (sw_abind X Y b)
  | aworklist_cons_work Γ w => aworklist_cons_work (sw_wl X Y Γ) (sw_work X Y w)
  end.

Fixpoint sw_env (X Y : atom) (Σ:aenv) : aenv :=
  match Σ with
  | nil => nil
  | (Z, b) :: Σ => (swa X Y Z, sw_abind X Y b) :: sw_env X Y Σ
  end.

(* involution *)
Lemma sw_typ_inv : forall X Y A, sw_typ X Y (sw_typ X Y A) = A.
Proof. induction A; simpl; f_equal; auto using swa_inv. Qed.

Lemma sw_exp_inv : forall X Y e, sw_exp X Y (sw_exp X Y e) = e.
Proof. induction e; simpl; f_equal; auto using swa_inv, sw_typ_inv. Qed.

Lemma sw_conts_contd_inv : forall X Y,
  (forall cs, sw_conts X Y (sw_conts X Y cs) = cs) /\
  (forall cd, sw_contd X Y (sw_contd X Y cd) = cd).
Proof.
  intros X Y. apply conts_contd_mutind; intros; simpl; f_equal; auto using sw_typ_inv, sw_exp_inv.
Qed.

Lemma sw_conts_inv : forall X Y cs, sw_conts X Y (sw_conts X Y cs) = cs.
Proof. intros. apply sw_conts_contd_inv. Qed.
Lemma sw_contd_inv : forall X Y cd, sw_contd X Y (sw_contd X Y cd) = cd.
Proof. intros. apply sw_conts_contd_inv. Qed.

Lemma sw_work_inv : forall X Y w, sw_work X Y (sw_work X Y w) = w.
Proof. destruct w; simpl; f_equal; auto using sw_typ_inv, sw_exp_inv, sw_conts_inv, sw_contd_inv. Qed.

Lemma sw_abind_inv : forall X Y b, sw_abind X Y (sw_abind X Y b) = b.
Proof. destruct b; simpl; f_equal; auto using sw_typ_inv. Qed.

Lemma sw_wl_inv : forall X Y Γ, sw_wl X Y (sw_wl X Y Γ) = Γ.
Proof. induction Γ; simpl; f_equal; auto using swa_inv, sw_abind_inv, sw_work_inv. Qed.

(* freshness *)
Lemma sw_typ_fresh : forall X Y A, X `notin` ftvar_in_typ A -> Y `notin` ftvar_in_typ A -> sw_typ X Y A = A.
Proof.
  induction A; simpl; intros; f_equal; auto.
  apply swa_other; fsetdec.
Qed.

Lemma sw_exp_fresh : forall X Y e, X `notin` fv_exp e -> Y `notin` fv_exp e -> sw_exp X Y e = e.
Proof.
  induction e; simpl; intros; f_equal; auto using sw_typ_fresh.
  apply swa_other; fsetdec.
Qed.

Lemma sw_conts_contd_fresh : forall X Y,
  (forall cs, X `notin` nm_conts cs -> Y `notin` nm_conts cs -> sw_conts X Y cs = cs) /\
  (forall cd, X `notin` nm_contd cd -> Y `notin` nm_contd cd -> sw_contd X Y cd = cd).
Proof.
  intros X Y. apply conts_contd_mutind; intros; simpl in *; f_equal; auto using sw_typ_fresh, sw_exp_fresh.
Qed.

Lemma sw_conts_fresh : forall X Y cs, X `notin` nm_conts cs -> Y `notin` nm_conts cs -> sw_conts X Y cs = cs.
Proof. intros. apply sw_conts_contd_fresh; auto. Qed.
Lemma sw_contd_fresh : forall X Y cd, X `notin` nm_contd cd -> Y `notin` nm_contd cd -> sw_contd X Y cd = cd.
Proof. intros. apply sw_conts_contd_fresh; auto. Qed.

Lemma sw_work_fresh : forall X Y w, X `notin` nm_work w -> Y `notin` nm_work w -> sw_work X Y w = w.
Proof. destruct w; simpl; intros; f_equal; auto using sw_typ_fresh, sw_exp_fresh, sw_conts_fresh, sw_contd_fresh. Qed.

Lemma sw_abind_fresh : forall X Y b, X `notin` ftv_abind b -> Y `notin` ftv_abind b -> sw_abind X Y b = b.
Proof. destruct b; simpl; intros; f_equal; auto using sw_typ_fresh. Qed.

Lemma sw_wl_fresh : forall X Y Γ, X `notin` nm_wl Γ -> Y `notin` nm_wl Γ -> sw_wl X Y Γ = Γ.
Proof.
  induction Γ; simpl; intros; f_equal; auto using sw_abind_fresh, sw_work_fresh.
  apply swa_other; fsetdec.
Qed.

(* commuting with operations *)
Lemma sw_typ_open_rec : forall X Y A B k,
  sw_typ X Y (open_typ_wrt_typ_rec k B A) = open_typ_wrt_typ_rec k (sw_typ X Y B) (sw_typ X Y A).
Proof.
  induction A; simpl; intros; f_equal; auto.
  destruct (lt_eq_lt_dec n k) as [[]|]; simpl; auto.
Qed.

Lemma sw_typ_open : forall X Y A B,
  sw_typ X Y (open_typ_wrt_typ A B) = open_typ_wrt_typ (sw_typ X Y A) (sw_typ X Y B).
Proof. intros. apply sw_typ_open_rec. Qed.

Lemma sw_exp_open_exp_rec : forall X Y e e' k,
  sw_exp X Y (open_exp_wrt_exp_rec k e' e) = open_exp_wrt_exp_rec k (sw_exp X Y e') (sw_exp X Y e).
Proof.
  induction e; simpl; intros; f_equal; auto.
  destruct (lt_eq_lt_dec n k) as [[]|]; simpl; auto.
Qed.

Lemma sw_exp_open_exp : forall X Y e e',
  sw_exp X Y (open_exp_wrt_exp e e') = open_exp_wrt_exp (sw_exp X Y e) (sw_exp X Y e').
Proof. intros. apply sw_exp_open_exp_rec. Qed.

Lemma sw_exp_open_typ_rec : forall X Y e B k,
  sw_exp X Y (open_exp_wrt_typ_rec k B e) = open_exp_wrt_typ_rec k (sw_typ X Y B) (sw_exp X Y e).
Proof.
  induction e; simpl; intros; f_equal; auto using sw_typ_open_rec.
Qed.

Lemma sw_exp_open_typ : forall X Y e B,
  sw_exp X Y (open_exp_wrt_typ e B) = open_exp_wrt_typ (sw_exp X Y e) (sw_typ X Y B).
Proof. intros. apply sw_exp_open_typ_rec. Qed.

Lemma sw_typ_subst : forall X Y M Z A,
  sw_typ X Y (subst_typ_in_typ M Z A) = subst_typ_in_typ (sw_typ X Y M) (swa X Y Z) (sw_typ X Y A).
Proof.
  induction A; simpl; intros; f_equal; auto.
  destruct (X0 == Z); subst; simpl.
  - match goal with |- context [if ?c then _ else _] => destruct c end; congruence.
  - match goal with |- context [if ?c then _ else _] => destruct c end; auto.
    apply swa_inj in e. congruence.
Qed.

Lemma sw_exp_subst : forall X Y M Z e,
  sw_exp X Y (subst_typ_in_exp M Z e) = subst_typ_in_exp (sw_typ X Y M) (swa X Y Z) (sw_exp X Y e).
Proof. induction e; simpl; intros; f_equal; auto using sw_typ_subst. Qed.

Lemma sw_conts_contd_subst : forall X Y M Z,
  (forall cs, sw_conts X Y (subst_typ_in_conts M Z cs) = subst_typ_in_conts (sw_typ X Y M) (swa X Y Z) (sw_conts X Y cs)) /\
  (forall cd, sw_contd X Y (subst_typ_in_contd M Z cd) = subst_typ_in_contd (sw_typ X Y M) (swa X Y Z) (sw_contd X Y cd)).
Proof.
  intros. apply conts_contd_mutind; intros; simpl; f_equal; auto using sw_typ_subst, sw_exp_subst.
Qed.

Lemma sw_work_subst : forall X Y M Z w,
  sw_work X Y (subst_typ_in_work M Z w) = subst_typ_in_work (sw_typ X Y M) (swa X Y Z) (sw_work X Y w).
Proof.
  destruct w; simpl; f_equal; auto using sw_typ_subst, sw_exp_subst; apply sw_conts_contd_subst.
Qed.

Lemma sw_abind_subst : forall X Y M Z b,
  sw_abind X Y (subst_typ_in_abind M Z b) = subst_typ_in_abind (sw_typ X Y M) (swa X Y Z) (sw_abind X Y b).
Proof. destruct b; simpl; f_equal; auto using sw_typ_subst. Qed.

Lemma sw_wl_subst : forall X Y M Z Γ,
  sw_wl X Y (subst_typ_in_aworklist M Z Γ) = subst_typ_in_aworklist (sw_typ X Y M) (swa X Y Z) (sw_wl X Y Γ).
Proof. induction Γ; simpl; f_equal; auto using sw_abind_subst, sw_work_subst. Qed.

Lemma sw_wl_app : forall X Y Γ1 Γ2, sw_wl X Y (awl_app Γ1 Γ2) = awl_app (sw_wl X Y Γ1) (sw_wl X Y Γ2).
Proof. induction Γ1; simpl; intros; f_equal; auto. Qed.

Lemma sw_wl_env : forall X Y Γ, awl_to_aenv (sw_wl X Y Γ) = sw_env X Y (awl_to_aenv Γ).
Proof. induction Γ; simpl; auto. rewrite IHΓ. auto. Qed.

Lemma sw_env_app : forall X Y Σ1 Σ2, sw_env X Y (Σ1 ++ Σ2) = sw_env X Y Σ1 ++ sw_env X Y Σ2.
Proof. induction Σ1 as [|[]]; simpl; intros; f_equal; auto. Qed.

(* relations *)
Lemma sw_binds : forall X Y Z b Σ, binds Z b Σ -> binds (swa X Y Z) (sw_abind X Y b) (sw_env X Y Σ).
Proof.
  induction Σ as [|[]]; simpl; intros; auto.
  destruct H. inversion H; subst; auto. auto.
Qed.

Lemma sw_ftv : forall X Y Z A, Z `in` ftvar_in_typ A -> swa X Y Z `in` ftvar_in_typ (sw_typ X Y A).
Proof.
  induction A; simpl; intros;
  try (apply AtomSetImpl.union_1 in H; destruct H; [apply AtomSetImpl.union_2|apply AtomSetImpl.union_3]; auto; fail);
  auto; try fsetdec.
  assert (Z = X0) by fsetdec. subst. fsetdec.
Qed.

Lemma sw_ftv_notin : forall X Y Z A, Z `notin` ftvar_in_typ A -> swa X Y Z `notin` ftvar_in_typ (sw_typ X Y A).
Proof.
  intros. intro. apply (sw_ftv X Y) in H0. rewrite swa_inv, sw_typ_inv in H0. auto.
Qed.

Lemma sw_lc : forall X Y A, lc_typ A -> lc_typ (sw_typ X Y A).
Proof.
  intros. induction H; simpl; try (constructor; auto; fail).
  constructor. intros Z. specialize (H0 (swa X Y Z)).
  unfold open_typ_wrt_typ in *. rewrite sw_typ_open_rec in H0. simpl in H0. rewrite swa_inv in H0. auto.
Qed.

Lemma sw_mono : forall X Y Σ A, a_mono_typ Σ A -> a_mono_typ (sw_env X Y Σ) (sw_typ X Y A).
Proof.
  intros. induction H; simpl.
  - constructor.
  - apply a_mono_typ__tvar. apply (sw_binds X Y) in H; auto.
  - apply a_mono_typ__etvar. apply (sw_binds X Y) in H; auto.
  - constructor; auto.
Qed.

Lemma sw_mono_rev : forall X Y Σ A, a_mono_typ (sw_env X Y Σ) (sw_typ X Y A) -> a_mono_typ Σ A.
Proof.
  intros. apply (sw_mono X Y) in H. rewrite sw_typ_inv in H.
  assert (sw_env X Y (sw_env X Y Σ) = Σ).
  { clear. induction Σ as [|[]]; simpl; f_equal; auto. rewrite swa_inv, sw_abind_inv; auto. }
  rewrite H0 in H. auto.
Qed.

Lemma sw_wneq : forall X Y Σ A, a_wneq_all Σ A -> a_wneq_all (sw_env X Y Σ) (sw_typ X Y A).
Proof.
  intros. induction H; simpl.
  - constructor.
  - constructor.
  - apply a_wneq_all__tvar. apply (sw_binds X Y) in H; auto.
  - apply a_wneq_all__etvar. apply (sw_binds X Y) in H; auto.
  - constructor; auto using sw_lc.
  - apply a_wneq_all__union1; auto using sw_lc.
  - apply a_wneq_all__union2; auto using sw_lc.
  - apply a_wneq_all__intersection2; auto.
Qed.

Lemma sw_apply_conts : forall X Y cs A w, apply_conts cs A w ->
  apply_conts (sw_conts X Y cs) (sw_typ X Y A) (sw_work X Y w).
Proof. intros. destruct H; simpl; constructor. Qed.

Lemma sw_apply_contd : forall X Y cd A B w, apply_contd cd A B w ->
  apply_contd (sw_contd X Y cd) (sw_typ X Y A) (sw_typ X Y B) (sw_work X Y w).
Proof. intros. destruct H; simpl; constructor. Qed.

Lemma sw_aws : forall X Y Γ Z A Γ1 Γ2, aworklist_subst Γ Z A Γ1 Γ2 ->
  aworklist_subst (sw_wl X Y Γ) (swa X Y Z) (sw_typ X Y A) (sw_wl X Y Γ1) (sw_wl X Y Γ2).
Proof.
  intros. induction H; simpl in *.
  - constructor.
  - constructor; auto.
  - constructor; auto; [intro Heq; apply swa_inj in Heq; auto | apply sw_ftv_notin; auto].
  - constructor; auto; [intro Heq; apply swa_inj in Heq; auto | apply sw_ftv_notin; auto].
  - constructor; auto.
  - constructor; auto; [intro Heq; apply swa_inj in Heq; auto | apply sw_ftv_notin; auto].
  - rewrite sw_wl_app. simpl. eapply a_ws__etvar_move.
    + rewrite sw_wl_app in IHaworklist_subst. simpl in IHaworklist_subst. eauto.
    + intro Heq. apply swa_inj in Heq. auto.
    + apply sw_ftv; auto.
Qed.
(* ===== P2 ===== *)

Ltac swsimp :=
  simpl in *;
  repeat (rewrite ?sw_typ_open, ?sw_exp_open_exp, ?sw_exp_open_typ, ?sw_wl_app, ?sw_wl_subst, ?sw_wl_env,
          ?swa_inv, ?sw_wl_inv, ?sw_typ_inv, ?sw_exp_inv, ?sw_conts_inv, ?sw_contd_inv in *; simpl in *).

Ltac swother a b :=
  repeat match goal with
  | H : context [swa a b ?Z] |- _ => rewrite (swa_other a b Z) in H by (simpl; fsetdec)
  | |- context [swa a b ?Z] => rewrite (swa_other a b Z) by (simpl; fsetdec)
  end.

Lemma sw_env_inv : forall X Y Σ, sw_env X Y (sw_env X Y Σ) = Σ.
Proof. induction Σ as [|[]]; simpl; f_equal; auto. rewrite swa_inv, sw_abind_inv; auto. Qed.

Lemma sw_red : forall a b Γ, a_wl_red Γ -> a_wl_red (sw_wl a b Γ).
Proof.
  intros a b Γ H. induction H; simpl in *.
  - apply a_wl_red__empty.
  - apply a_wl_red__gc_var; auto.
  - apply a_wl_red__sub_top; auto.
  - apply a_wl_red__sub_bot; auto.
  - apply a_wl_red__sub_unit; auto.
  - apply a_wl_red__sub_tvar; auto.
  - apply a_wl_red__subarrow; auto.
  - apply a_wl_red__sub_alll with (L := L \u {{a}} \u {{b}}).
    + rewrite sw_wl_env. apply sw_wneq; auto.
    + intros Z HZ. specialize (H1 Z ltac:(fsetdec)). swsimp. swother a b. auto.
  - apply a_wl_red__sub_all with (L := L \u {{a}} \u {{b}}).
    intros Z HZ. specialize (H0 Z ltac:(fsetdec)). swsimp. swother a b. auto.
  - apply a_wl_red__sub_arrow1 with (L := L \u {{a}} \u {{b}}).
    + rewrite sw_wl_env. apply (sw_binds a b) in H. auto.
    + intro Hm. apply H0. rewrite sw_wl_env in Hm.
      apply (sw_mono_rev a b). auto.
    + intros X1 HX1 X2 HX2 G1 G2 Hs.
      apply (sw_aws a b) in Hs. swsimp. swother a b.
      specialize (H2 X1 ltac:(fsetdec) X2 ltac:(fsetdec) _ _ Hs). swsimp. swother a b. auto.
  - apply a_wl_red__sub_arrow2 with (L := L \u {{a}} \u {{b}}).
    + rewrite sw_wl_env. apply (sw_binds a b) in H. auto.
    + intro Hm. apply H0. rewrite sw_wl_env in Hm.
      apply (sw_mono_rev a b). auto.
    + intros X1 HX1 X2 HX2 G1 G2 Hs.
      apply (sw_aws a b) in Hs. swsimp. swother a b.
      specialize (H2 X1 ltac:(fsetdec) X2 ltac:(fsetdec) _ _ Hs). swsimp. swother a b. auto.
  - apply a_wl_red__sub_etvarmono1 with (Γ1 := sw_wl a b Γ1) (Γ2 := sw_wl a b Γ2).
    + rewrite sw_wl_env. apply (sw_binds a b) in H. auto.
    + rewrite sw_wl_env. apply sw_mono; auto.
    + apply sw_ftv_notin; auto.
    + apply sw_aws; auto.
    + swsimp. auto.
  - apply a_wl_red__sub_etvarmono2 with (Γ1 := sw_wl a b Γ1) (Γ2 := sw_wl a b Γ2).
    + rewrite sw_wl_env. apply (sw_binds a b) in H. auto.
    + rewrite sw_wl_env. apply sw_mono; auto.
    + apply sw_ftv_notin; auto.
    + apply sw_aws; auto.
    + swsimp. auto.
  - apply a_wl_red__sub_intersection1; auto.
  - apply a_wl_red__sub_intersection2; auto.
  - apply a_wl_red__sub_intersection3; auto.
  - apply a_wl_red__sub_union1; auto.
  - apply a_wl_red__sub_union2; auto.
  - apply a_wl_red__sub_union3; auto.
  - apply a_wl_red__chk_sub; auto.
  - apply a_wl_red__chk_absarrow with (L := L \u {{a}} \u {{b}}).
    intros Z HZ. specialize (H0 Z ltac:(fsetdec)). swsimp. swother a b. auto.
  - apply a_wl_red__chk_absetvar with (L := L \u {{a}} \u {{b}}).
    + rewrite sw_wl_env. apply (sw_binds a b) in H. auto.
    + intros x Hx X1 HX1 X2 HX2 G1 G2 Hs.
      apply (sw_aws a b) in Hs. swsimp. swother a b.
      specialize (H1 x ltac:(fsetdec) X1 ltac:(fsetdec) X2 ltac:(fsetdec) _ _ Hs). swsimp. swother a b. auto.
  - apply a_wl_red__chk_abstop with (L := L \u {{a}} \u {{b}}).
    intros Z HZ. specialize (H0 Z ltac:(fsetdec)). swsimp. swother a b. auto.
  - apply a_wl_red__chk_inter; auto.
  - apply a_wl_red__chk_union1; auto.
  - apply a_wl_red__chk_union2; auto.
  - apply a_wl_red__inf_var with (A := sw_typ a b A); auto.
    rewrite sw_wl_env. apply (sw_binds a b) in H. auto.
  - apply a_wl_red__inf_anno; auto.
  - apply a_wl_red__inf_tabs with (L := L \u {{a}} \u {{b}}).
    intros Z HZ. specialize (H0 Z ltac:(fsetdec)). swsimp. swother a b. auto.
  - apply a_wl_red__inf_abs_mono with (L := L \u {{a}} \u {{b}}).
    intros x Hx X1 HX1 X2 HX2.
    specialize (H0 x ltac:(fsetdec) X1 ltac:(fsetdec) X2 ltac:(fsetdec)). swsimp. swother a b. auto.
  - apply a_wl_red__inf_unit; auto.
  - apply a_wl_red__inf_app; auto.
  - apply a_wl_red__infapp; auto.
  - apply a_wl_red__infabs_arr; auto.
  - apply a_wl_red__infabs_bot; auto.
  - apply a_wl_red__infabs_all with (L := L \u {{a}} \u {{b}}).
    intros Z HZ. specialize (H0 Z ltac:(fsetdec)). swsimp. swother a b. auto.
  - apply a_wl_red__infabs_inter1; auto.
  - apply a_wl_red__infabs_inter2; auto.
  - apply a_wl_red__infabs_union; auto.
  - apply a_wl_red__infabsunion; auto.
  - apply a_wl_red__unioninfabs; auto.
  - apply a_wl_red__infabs_etvar with (L := L \u {{a}} \u {{b}}).
    + rewrite sw_wl_env. apply (sw_binds a b) in H. auto.
    + intros X1 HX1 X2 HX2 G1 G2 Hs.
      apply (sw_aws a b) in Hs. swsimp. swother a b.
      specialize (H1 X1 ltac:(fsetdec) X2 ltac:(fsetdec) _ _ Hs). swsimp. swother a b. auto.
  - apply a_wl_red__inf_tapp; auto.
  - apply a_wl_red__inftapp_all; auto. swsimp. auto.
  - apply a_wl_red__inftapp_bot; auto.
  - apply a_wl_red__inftapp_inter1; auto.
  - apply a_wl_red__inftapp_inter2; auto.
  - apply a_wl_red__inftapp_union; auto.
  - apply a_wl_red__inftappunion; auto.
  - apply a_wl_red__unioninftapp; auto.
  - apply a_wl_red__applys with (w := sw_work a b w); auto.
    apply (sw_apply_conts a b) in H. auto.
  - apply a_wl_red__applyd with (w := sw_work a b w); auto.
    apply (sw_apply_contd a b) in H. auto.
Qed.
(* ===== P3 ===== *)

Fixpoint tdom (Σ:aenv) : vars :=
  match Σ with
  | nil => {}
  | (X, abind_var_typ _) :: Σ => tdom Σ
  | (X, _) :: Σ => {{X}} \u tdom Σ
  end.

Fixpoint stv (Σ:aenv) : vars :=
  match Σ with
  | nil => {}
  | (X, abind_stvar_empty) :: Σ => {{X}} \u stv Σ
  | (X, _) :: Σ => stv Σ
  end.

Fixpoint Scoped (Γ:aworklist) : Prop :=
  match Γ with
  | aworklist_empty => True
  | aworklist_cons_var Γ X b => ftv_abind b [<=] tdom (awl_to_aenv Γ) /\ Scoped Γ
  | aworklist_cons_work Γ w => ftv_work w [<=] tdom (awl_to_aenv Γ) /\ Scoped Γ
  end.

Definition Inv (Γ:aworklist) : Prop := uniq (awl_to_aenv Γ) /\ Scoped Γ.

Lemma tdom_app : forall Σ1 Σ2, tdom (Σ1 ++ Σ2) [=] tdom Σ1 \u tdom Σ2.
Proof. induction Σ1 as [|[? []]]; simpl; intros; try rewrite IHΣ1; fsetdec. Qed.

Lemma stv_app : forall Σ1 Σ2, stv (Σ1 ++ Σ2) [=] stv Σ1 \u stv Σ2.
Proof. induction Σ1 as [|[? []]]; simpl; intros; try rewrite IHΣ1; fsetdec. Qed.

Lemma tdom_dom : forall Σ, tdom Σ [<=] dom Σ.
Proof. induction Σ as [|[? []]]; simpl; fsetdec. Qed.

Lemma stv_tdom : forall Σ, stv Σ [<=] tdom Σ.
Proof. induction Σ as [|[? []]]; simpl; fsetdec. Qed.

Lemma binds_tdom : forall X b Σ, binds X b Σ -> (forall A, b <> abind_var_typ A) -> X `in` tdom Σ.
Proof.
  induction Σ as [|[Y c]]; simpl; intros; auto.
  - inversion H.
  - destruct H.
    + inversion H; subst. destruct b; try fsetdec. exfalso. eapply H0; eauto.
    + destruct c; try (apply IHΣ in H; auto; fsetdec).
Qed.

Lemma tdom_binds : forall X Σ, X `in` tdom Σ ->
  binds X abind_tvar_empty Σ \/ binds X abind_stvar_empty Σ \/ binds X abind_etvar_empty Σ.
Proof.
  induction Σ as [|[Y c]]; simpl; intros.
  - fsetdec.
  - destruct c.
    + destruct (X == Y); subst; auto. destruct IHΣ as [|[]]; auto; fsetdec.
    + destruct (X == Y); subst; auto. destruct IHΣ as [|[]]; auto; fsetdec.
    + destruct (X == Y); subst; auto. destruct IHΣ as [|[]]; auto; fsetdec.
    + destruct IHΣ as [|[]]; auto.
Qed.

Lemma binds_stv : forall X Σ, binds X abind_stvar_empty Σ -> X `in` stv Σ.
Proof.
  induction Σ as [|[Y c]]; simpl; intros; auto.
  - inversion H.
  - destruct H. inversion H; subst. fsetdec. destruct c; try (apply IHΣ in H; auto; fsetdec).
Qed.

Lemma stv_binds : forall X Σ, X `in` stv Σ -> binds X abind_stvar_empty Σ.
Proof.
  induction Σ as [|[Y c]]; simpl; intros.
  - fsetdec.
  - destruct c; auto. destruct (X == Y); subst; auto. right. apply IHΣ. fsetdec.
Qed.

(* ftv lemmas *)
Ltac ihs k := repeat match goal with
  | IH : forall (k':nat), _ |- _ => pose proof (IH k); pose proof (IH (S k)); clear IH
  end.

Lemma ftv_open_rec_upper : forall A B k, ftvar_in_typ (open_typ_wrt_typ_rec k B A) [<=] ftvar_in_typ A \u ftvar_in_typ B.
Proof.
  intros A B. induction A; simpl; intros; ihs k; try fsetdec.
  destruct (lt_eq_lt_dec n k) as [[]|]; simpl; fsetdec.
Qed.

Lemma ftv_open_rec_lower : forall A B k, ftvar_in_typ A [<=] ftvar_in_typ (open_typ_wrt_typ_rec k B A).
Proof.
  intros A B. induction A; simpl; intros; ihs k; try fsetdec.
Qed.

Lemma ftv_open_upper : forall A B, ftvar_in_typ (open_typ_wrt_typ A B) [<=] ftvar_in_typ A \u ftvar_in_typ B.
Proof. intros. apply ftv_open_rec_upper. Qed.
Lemma ftv_open_lower : forall A B, ftvar_in_typ A [<=] ftvar_in_typ (open_typ_wrt_typ A B).
Proof. intros. apply ftv_open_rec_lower. Qed.

Lemma ftv_exp_open_exp_rec_upper : forall e e' k, ftv_exp (open_exp_wrt_exp_rec k e' e) [<=] ftv_exp e \u ftv_exp e'.
Proof.
  intros e e'. induction e; simpl; intros; ihs k; try fsetdec.
  destruct (lt_eq_lt_dec n k) as [[]|]; simpl; fsetdec.
Qed.

Lemma ftv_exp_open_exp_rec_lower : forall e e' k, ftv_exp e [<=] ftv_exp (open_exp_wrt_exp_rec k e' e).
Proof.
  intros e e'. induction e; simpl; intros; ihs k; try fsetdec.
Qed.

Lemma ftv_exp_open_typ_rec_upper : forall e B k, ftv_exp (open_exp_wrt_typ_rec k B e) [<=] ftv_exp e \u ftvar_in_typ B.
Proof.
  intros e B. induction e; simpl; intros; ihs k; try fsetdec.
  - pose proof (ftv_open_rec_upper A B k). fsetdec.
  - pose proof (ftv_open_rec_upper A B k). fsetdec.
Qed.

Lemma ftv_exp_open_typ_rec_lower : forall e B k, ftv_exp e [<=] ftv_exp (open_exp_wrt_typ_rec k B e).
Proof.
  intros e B. induction e; simpl; intros; ihs k; try fsetdec.
  - pose proof (ftv_open_rec_lower A B k). fsetdec.
  - pose proof (ftv_open_rec_lower A B k). fsetdec.
Qed.

Lemma ftv_subst_upper : forall M X A, ftvar_in_typ (subst_typ_in_typ M X A) [<=] remove X (ftvar_in_typ A) \u ftvar_in_typ M.
Proof.
  induction A; simpl; intros; try fsetdec.
  destruct (X0 == X); subst; simpl; fsetdec.
Qed.

Lemma ftv_exp_subst_upper : forall M X e, ftv_exp (subst_typ_in_exp M X e) [<=] remove X (ftv_exp e) \u ftvar_in_typ M.
Proof.
  induction e; simpl; intros; try fsetdec.
  - pose proof (ftv_subst_upper M X A). fsetdec.
  - pose proof (ftv_subst_upper M X A). fsetdec.
Qed.

Lemma ftv_conts_contd_subst_upper : forall M X,
  (forall cs, ftv_conts (subst_typ_in_conts M X cs) [<=] remove X (ftv_conts cs) \u ftvar_in_typ M) /\
  (forall cd, ftv_contd (subst_typ_in_contd M X cd) [<=] remove X (ftv_contd cd) \u ftvar_in_typ M).
Proof.
  intros. apply conts_contd_mutind; intros; simpl;
  repeat match goal with |- context [ftvar_in_typ (subst_typ_in_typ M X ?A)] =>
    let H := fresh in pose proof (ftv_subst_upper M X A) as H;
    revert H; generalize (ftvar_in_typ (subst_typ_in_typ M X A)); intros ? ? end;
  try (pose proof (ftv_exp_subst_upper M X e)); fsetdec.
Qed.

Lemma ftv_work_subst_upper : forall M X w, ftv_work (subst_typ_in_work M X w) [<=] remove X (ftv_work w) \u ftvar_in_typ M.
Proof.
  intros M X w. destruct w; simpl;
  repeat match goal with |- context [ftvar_in_typ (subst_typ_in_typ M X ?A)] =>
    let H := fresh in pose proof (ftv_subst_upper M X A) as H;
    revert H; generalize (ftvar_in_typ (subst_typ_in_typ M X A)); intros ? ? end;
  try (pose proof (ftv_exp_subst_upper M X e));
  try (pose proof (proj1 (ftv_conts_contd_subst_upper M X) cs));
  try (pose proof (proj2 (ftv_conts_contd_subst_upper M X) cd)); fsetdec.
Qed.

Lemma ftv_abind_subst_upper : forall M X b, ftv_abind (subst_typ_in_abind M X b) [<=] remove X (ftv_abind b) \u ftvar_in_typ M.
Proof. destruct b; simpl; try apply ftv_subst_upper; fsetdec. Qed.
Lemma subst_awl_env : forall M X Γ, awl_to_aenv (subst_typ_in_aworklist M X Γ) =
  map (subst_typ_in_abind M X) (awl_to_aenv Γ).
Proof. induction Γ; simpl; auto. rewrite IHΓ. auto. Qed.

Lemma tdom_map_subst : forall M X Σ, tdom (map (subst_typ_in_abind M X) Σ) = tdom Σ.
Proof. induction Σ as [|[? []]]; simpl; intros; try rewrite IHΣ; auto. Qed.

Lemma stv_map_subst : forall M X Σ, stv (map (subst_typ_in_abind M X) Σ) = stv Σ.
Proof. induction Σ as [|[? []]]; simpl; intros; try rewrite IHΣ; auto. Qed.

Lemma dom_map_subst : forall M X Σ, dom (map (subst_typ_in_abind M X) Σ) = dom Σ.
Proof. induction Σ as [|[? []]]; simpl; intros; try rewrite IHΣ; auto. Qed.

(* ===== from well-formedness ===== *)

Lemma wf_typ_ftv : forall Σ A, a_wf_typ Σ A -> ftvar_in_typ A [<=] tdom Σ.
Proof.
  intros. induction H; simpl; try fsetdec.
  - apply binds_tdom in H; [fsetdec | congruence].
  - apply binds_tdom in H; [fsetdec | congruence].
  - apply binds_tdom in H; [fsetdec | congruence].
  - pick fresh X for (L \u ftvar_in_typ A). specialize (H1 X ltac:(fsetdec)). simpl in H1.
    pose proof (ftv_open_lower A (typ_var_f X)). fsetdec.
Qed.

Lemma wf_exp_ftv : forall Σ e, a_wf_exp Σ e -> ftv_exp e [<=] tdom Σ.
Proof.
  intros. induction H; simpl; try fsetdec.
  - pick fresh x for (L \u ftv_exp e). specialize (H1 x ltac:(fsetdec)). simpl in H1.
    pose proof (ftv_exp_open_exp_rec_lower e (exp_var_f x) 0). unfold open_exp_wrt_exp in H1. fsetdec.
  - pick fresh X for (L \u ftv_exp e \u ftvar_in_typ A). specialize (H1 X ltac:(fsetdec)). simpl in H1.
    pose proof (ftv_exp_open_typ_rec_lower e (typ_var_f X) 0).
    pose proof (ftv_open_lower A (typ_var_f X)).
    unfold open_exp_wrt_typ in H1. fsetdec.
  - apply wf_typ_ftv in H. fsetdec.
  - apply wf_typ_ftv in H. fsetdec.
Qed.

Scheme a_wf_conts_mut := Induction for a_wf_conts Sort Prop
  with a_wf_contd_mut := Induction for a_wf_contd Sort Prop.
Combined Scheme a_wf_conts_contd_mut from a_wf_conts_mut, a_wf_contd_mut.

Lemma wf_conts_contd_ftv :
  (forall Σ cs, a_wf_conts Σ cs -> ftv_conts cs [<=] tdom Σ) /\
  (forall Σ cd, a_wf_contd Σ cd -> ftv_contd cd [<=] tdom Σ).
Proof.
  apply a_wf_conts_contd_mut; intros; simpl;
  repeat match goal with H : a_wf_typ _ _ |- _ => apply wf_typ_ftv in H end;
  repeat match goal with H : a_wf_exp _ _ |- _ => apply wf_exp_ftv in H end; simpl in *; fsetdec.
Qed.

Lemma wf_work_ftv : forall Σ w, a_wf_work Σ w -> ftv_work w [<=] tdom Σ.
Proof.
  intros. destruct H; simpl;
  repeat match goal with
  | H : a_wf_typ _ _ |- _ => apply wf_typ_ftv in H
  | H : a_wf_exp _ _ |- _ => apply wf_exp_ftv in H
  | H : a_wf_conts _ _ |- _ => apply (proj1 wf_conts_contd_ftv) in H
  | H : a_wf_contd _ _ |- _ => apply (proj2 wf_conts_contd_ftv) in H
  end; simpl in *; fsetdec.
Qed.
Lemma wf_twl_inv : forall Γ, a_wf_twl Γ -> Inv Γ.
Proof.
  intros. induction H; unfold Inv in *; simpl in *.
  - split; auto.
  - destruct IHa_wf_twl. split. apply uniq_push; auto. split; auto. apply wf_typ_ftv; auto.
  - destruct IHa_wf_twl. split. apply uniq_push; auto. split; auto. fsetdec.
  - destruct IHa_wf_twl. split. apply uniq_push; auto. split; auto. fsetdec.
  - destruct IHa_wf_twl. split; auto. split; auto. apply wf_work_ftv; auto.
Qed.

Lemma wf_wl_inv : forall Γ, a_wf_wl Γ -> Inv Γ.
Proof.
  intros. induction H.
  - apply wf_twl_inv; auto.
  - unfold Inv in *; simpl in *. destruct IHa_wf_wl. split. apply uniq_push; auto. split; auto. fsetdec.
  - unfold Inv in *; simpl in *. destruct IHa_wf_wl. split. apply uniq_push; auto. split; auto. fsetdec.
  - unfold Inv in *; simpl in *. destruct IHa_wf_wl. split; auto. split; auto.
    apply wf_typ_ftv in H. apply wf_typ_ftv in H0. fsetdec.
Qed.
(* ===== P4 ===== *)

Ltac dif := match goal with |- context [if ?c then _ else _] => destruct c end.
Ltac difH H := match type of H with context [if ?c then _ else _] => destruct c end.

Fixpoint split_at (X:atom) (Γ:aworklist) : option (aworklist * aworklist) :=
  match Γ with
  | aworklist_empty => None
  | aworklist_cons_var Γ' Y b =>
      if Y == X then
        match b with
        | abind_etvar_empty => Some (aworklist_empty, Γ')
        | _ => None
        end
      else option_map (fun p => (aworklist_cons_var (fst p) Y b, snd p)) (split_at X Γ')
  | aworklist_cons_work Γ' w =>
      option_map (fun p => (aworklist_cons_work (fst p) w, snd p)) (split_at X Γ')
  end.

Lemma split_at_sound : forall X Γ G2 G1, split_at X Γ = Some (G2, G1) ->
  Γ = awl_app G2 (aworklist_cons_var G1 X abind_etvar_empty).
Proof.
  induction Γ; simpl; intros.
  - discriminate.
  - difH H.
    + subst. destruct ab; inversion H; subst; auto.
    + destruct (split_at X Γ) as [[]|] eqn:E; simpl in H; inversion H; subst.
      simpl. f_equal. eauto.
  - destruct (split_at X Γ) as [[]|] eqn:E; simpl in H; inversion H; subst.
    simpl. f_equal. eauto.
Qed.

Lemma split_at_complete : forall X G2 G1,
  X `notin` dom (awl_to_aenv G2) ->
  split_at X (awl_app G2 (aworklist_cons_var G1 X abind_etvar_empty)) = Some (G2, G1).
Proof.
  induction G2; simpl; intros.
  - dif; congruence.
  - dif. subst. fsetdec.
    rewrite IHG2 by fsetdec. auto.
  - rewrite IHG2 by fsetdec. auto.
Qed.

Fixpoint asub (n:nat) (Γ:aworklist) (X:atom) (A:typ) : option (aworklist * aworklist) :=
  match n with
  | O => None
  | S n =>
    match Γ with
    | aworklist_empty => None
    | aworklist_cons_work Γ' w =>
        option_map (fun p => (fst p, aworklist_cons_work (snd p) w)) (asub n Γ' X A)
    | aworklist_cons_var Γ' Y b =>
        match b with
        | abind_var_typ _ =>
            option_map (fun p => (fst p, aworklist_cons_var (snd p) Y b)) (asub n Γ' X A)
        | abind_etvar_empty =>
            if Y == X then Some (Γ', aworklist_empty)
            else if AtomSetProperties.In_dec Y (ftvar_in_typ A) then
              match split_at X Γ' with
              | Some (G2, G1) =>
                  asub n (awl_app G2 (aworklist_cons_var (aworklist_cons_var G1 Y abind_etvar_empty) X abind_etvar_empty)) X A
              | None => None
              end
            else option_map (fun p => (fst p, aworklist_cons_var (snd p) Y b)) (asub n Γ' X A)
        | _ =>
            if Y == X then None
            else if AtomSetProperties.In_dec Y (ftvar_in_typ A) then None
            else option_map (fun p => (fst p, aworklist_cons_var (snd p) Y b)) (asub n Γ' X A)
        end
    end
  end.

Lemma asub_sound : forall n Γ X A Γ1 Γ2, asub n Γ X A = Some (Γ1, Γ2) -> aworklist_subst Γ X A Γ1 Γ2.
Proof.
  induction n; simpl; intros. discriminate.
  destruct Γ.
  - discriminate.
  - destruct ab.
    + difH H. discriminate.
      difH H. discriminate.
      destruct (asub n Γ X A) as [[]|] eqn:E; simpl in H; inversion H; subst.
      constructor; eauto.
    + difH H. discriminate.
      difH H. discriminate.
      destruct (asub n Γ X A) as [[]|] eqn:E; simpl in H; inversion H; subst.
      constructor; eauto.
    + difH H. subst. inversion H; subst. constructor.
      difH H.
      * destruct (split_at X Γ) as [[G2 G1]|] eqn:E; try discriminate.
        apply split_at_sound in E. subst.
        apply a_ws__etvar_move; eauto.
      * destruct (asub n Γ X A) as [[]|] eqn:E; simpl in H; inversion H; subst.
        constructor; eauto.
    + destruct (asub n Γ X A) as [[]|] eqn:E; simpl in H; inversion H; subst.
      constructor; eauto.
  - destruct (asub n Γ X A) as [[]|] eqn:E; simpl in H; inversion H; subst.
    constructor; eauto.
Qed.

Fixpoint above (X:atom) (Γ:aworklist) : nat :=
  match Γ with
  | aworklist_empty => 0
  | aworklist_cons_var Γ' Y abind_etvar_empty => if Y == X then 0 else S (above X Γ')
  | aworklist_cons_var Γ' Y _ => S (above X Γ')
  | aworklist_cons_work Γ' _ => S (above X Γ')
  end.

Fixpoint awl_len (Γ:aworklist) : nat :=
  match Γ with
  | aworklist_empty => 0
  | aworklist_cons_var Γ' _ _ => S (awl_len Γ')
  | aworklist_cons_work Γ' _ => S (awl_len Γ')
  end.

Lemma above_app : forall X G2 G, X `notin` dom (awl_to_aenv G2) ->
  above X (awl_app G2 G) = awl_len G2 + above X G.
Proof.
  induction G2; simpl; intros; auto.
  destruct ab; auto. dif. subst. fsetdec. rewrite IHG2 by fsetdec. auto.
Qed.

Lemma uniq_move : forall Y G2 X G1,
  uniq (awl_to_aenv (aworklist_cons_var (awl_app G2 (aworklist_cons_var G1 X abind_etvar_empty)) Y abind_etvar_empty)) ->
  uniq (awl_to_aenv (awl_app G2 (aworklist_cons_var (aworklist_cons_var G1 Y abind_etvar_empty) X abind_etvar_empty))).
Proof.
  intros. simpl in *. rewrite awl_to_aenv_app in *. simpl in *. solve_uniq.
Qed.

Lemma asub_complete : forall Γ X A Γ1 Γ2, aworklist_subst Γ X A Γ1 Γ2 ->
  uniq (awl_to_aenv Γ) -> forall n, n > above X Γ -> asub n Γ X A = Some (Γ1, Γ2).
Proof.
  intros Γ X A Γ1 Γ2 H. induction H; intros Hu n Hn; destruct n; try lia; simpl in *.
  - dif; congruence.
  - rewrite IHaworklist_subst; auto. inversion Hu; auto. lia.
  - dif; try congruence.
    dif; try contradiction.
    rewrite IHaworklist_subst; auto. inversion Hu; auto. lia.
  - dif; try congruence.
    dif; try contradiction.
    rewrite IHaworklist_subst; auto. inversion Hu; auto. lia.
  - rewrite IHaworklist_subst; auto. lia.
  - dif; try congruence.
    dif; try contradiction.
    rewrite IHaworklist_subst; auto. inversion Hu; auto. lia.
  - dif; try congruence.
    dif; try contradiction.
    assert (HX : X `notin` dom (awl_to_aenv Γ2)).
    { rewrite awl_to_aenv_app in Hu. simpl in Hu. solve_uniq. }
    rewrite split_at_complete by auto.
    apply IHaworklist_subst.
    + apply uniq_move; auto.
    + rewrite above_app in * by auto. simpl in *.
      repeat (difH Hn; try congruence). lia.
Qed.

Lemma aws_det : forall Γ X A Γ1 Γ2 Γ1' Γ2',
  aworklist_subst Γ X A Γ1 Γ2 -> aworklist_subst Γ X A Γ1' Γ2' ->
  uniq (awl_to_aenv Γ) -> Γ1 = Γ1' /\ Γ2 = Γ2'.
Proof.
  intros. apply asub_complete with (n := S (above X Γ)) in H; auto.
  apply asub_complete with (n := S (above X Γ)) in H0; auto.
  rewrite H in H0. inversion H0; auto.
Qed.

Lemma aws_dec : forall Γ X A, uniq (awl_to_aenv Γ) ->
  sumor (sig (fun p => aworklist_subst Γ X A (fst p) (snd p))) (forall Γ1 Γ2, ~ aworklist_subst Γ X A Γ1 Γ2).
Proof.
  intros. destruct (asub (S (above X Γ)) Γ X A) as [[G1 G2]|] eqn:E.
  - left. exists (G1, G2). simpl. eapply asub_sound; eauto.
  - right. intros G1 G2 Hs. apply asub_complete with (n := S (above X Γ)) in Hs; auto. congruence.
Qed.

(* ======= sums over worklists ======= *)

Fixpoint wl_sum (fv : atom -> abind -> nat) (fw : work -> nat) (Γ:aworklist) : nat :=
  match Γ with
  | aworklist_empty => 0
  | aworklist_cons_var Γ' X b => fv X b + wl_sum fv fw Γ'
  | aworklist_cons_work Γ' w => fw w + wl_sum fv fw Γ'
  end.

Lemma wl_sum_app : forall fv fw Γ1 Γ2, wl_sum fv fw (awl_app Γ1 Γ2) = wl_sum fv fw Γ1 + wl_sum fv fw Γ2.
Proof. induction Γ1; simpl; intros; auto; rewrite IHΓ1; lia. Qed.

Lemma aws_sum : forall fv fw Γ X A Γ1 Γ2, aworklist_subst Γ X A Γ1 Γ2 ->
  wl_sum fv fw Γ = wl_sum fv fw Γ1 + wl_sum fv fw Γ2 + fv X abind_etvar_empty.
Proof.
  intros. induction H; simpl; try lia.
  rewrite wl_sum_app in *. simpl in *. lia.
Qed.

(* ======= domains ======= *)

Lemma uniq_cons_inv : forall (x:atom) (a:abind) E, uniq (x ~ a ++ E) -> uniq E /\ x `notin` dom E.
Proof. intros. inversion H; subst; auto. Qed.

Lemma aws_dom : forall Γ X A Γ1 Γ2, aworklist_subst Γ X A Γ1 Γ2 ->
  add X (dom (awl_to_aenv Γ2) \u dom (awl_to_aenv Γ1)) [=] dom (awl_to_aenv Γ).
Proof.
  intros. induction H; simpl in *.
  - fsetdec.
  - clear - IHaworklist_subst; fsetdec.
  - clear - IHaworklist_subst; fsetdec.
  - clear - IHaworklist_subst; fsetdec.
  - auto.
  - clear - IHaworklist_subst; fsetdec.
  - rewrite awl_to_aenv_app in *. simpl in *. rewrite !dom_app in *. simpl in *.
    etransitivity; [apply IHaworklist_subst|]. clear. fsetdec.
Qed.

Lemma aws_tdom : forall Γ X A Γ1 Γ2, aworklist_subst Γ X A Γ1 Γ2 ->
  add X (tdom (awl_to_aenv Γ2) \u tdom (awl_to_aenv Γ1)) [=] tdom (awl_to_aenv Γ).
Proof.
  intros. induction H; simpl in *.
  - fsetdec.
  - auto.
  - clear - IHaworklist_subst; fsetdec.
  - clear - IHaworklist_subst; fsetdec.
  - auto.
  - clear - IHaworklist_subst; fsetdec.
  - rewrite awl_to_aenv_app in *. simpl in *. rewrite !tdom_app in *. simpl in *.
    etransitivity; [apply IHaworklist_subst|]. clear. fsetdec.
Qed.

Lemma aws_stv : forall Γ X A Γ1 Γ2, aworklist_subst Γ X A Γ1 Γ2 ->
  stv (awl_to_aenv Γ2) \u stv (awl_to_aenv Γ1) [=] stv (awl_to_aenv Γ).
Proof.
  intros. induction H; simpl in *.
  - fsetdec.
  - auto.
  - auto.
  - clear - IHaworklist_subst; fsetdec.
  - auto.
  - auto.
  - rewrite awl_to_aenv_app in *. simpl in *. rewrite !stv_app in *. simpl in *.
    etransitivity; [apply IHaworklist_subst|]. clear. fsetdec.
Qed.

Lemma aws_uniq : forall Γ X A Γ1 Γ2, aworklist_subst Γ X A Γ1 Γ2 -> uniq (awl_to_aenv Γ) ->
  uniq (awl_to_aenv Γ2 ++ awl_to_aenv Γ1) /\ X `notin` dom (awl_to_aenv Γ2) \u dom (awl_to_aenv Γ1).
Proof.
  intros. induction H; simpl in *.
  - apply uniq_cons_inv in H0. destruct H0. split; auto.
  - apply uniq_cons_inv in H0. destruct H0 as [Hu Hn].
    pose proof (aws_dom _ _ _ _ _ H) as Hd. destruct IHaworklist_subst as [Hu' Hx]; auto.
    split. apply uniq_push; auto. rewrite dom_app. clear - Hd Hn. fsetdec. clear - Hx Hd Hn. simpl. fsetdec.
  - apply uniq_cons_inv in H0. destruct H0 as [Hu Hn].
    pose proof (aws_dom _ _ _ _ _ H) as Hd. destruct IHaworklist_subst as [Hu' Hx]; auto.
    split. apply uniq_push; auto. rewrite dom_app. clear - Hd Hn. fsetdec. clear - Hx Hd Hn. simpl. fsetdec.
  - apply uniq_cons_inv in H0. destruct H0 as [Hu Hn].
    pose proof (aws_dom _ _ _ _ _ H) as Hd. destruct IHaworklist_subst as [Hu' Hx]; auto.
    split. apply uniq_push; auto. rewrite dom_app. clear - Hd Hn. fsetdec. clear - Hx Hd Hn. simpl. fsetdec.
  - auto.
  - apply uniq_cons_inv in H0. destruct H0 as [Hu Hn].
    pose proof (aws_dom _ _ _ _ _ H) as Hd. destruct IHaworklist_subst as [Hu' Hx]; auto.
    split. apply uniq_push; auto. rewrite dom_app. clear - Hd Hn. fsetdec. clear - Hx Hd Hn. simpl. fsetdec.
  - apply IHaworklist_subst. apply uniq_move in H0. simpl in H0. auto.
Qed.
Lemma Scoped_weaken : forall G2 G G',
  Scoped (awl_app G2 G) -> Scoped G' -> tdom (awl_to_aenv G) [<=] tdom (awl_to_aenv G') ->
  Scoped (awl_app G2 G').
Proof.
  induction G2; simpl; intros; auto; destruct H; split; eauto;
  rewrite awl_to_aenv_app, tdom_app in *; fsetdec.
Qed.

Lemma Scoped_app_r : forall G2 G, Scoped (awl_app G2 G) -> Scoped G.
Proof. induction G2; simpl; intros; auto; destruct H; auto. Qed.

Lemma aws_inv : forall Γ X M Γ1 Γ2, aworklist_subst Γ X M Γ1 Γ2 ->
  uniq (awl_to_aenv Γ) -> Scoped Γ -> ftvar_in_typ M [<=] tdom (awl_to_aenv Γ) -> X `notin` ftvar_in_typ M ->
  Inv (awl_app (subst_typ_in_aworklist M X Γ2) Γ1).
Proof.
  intros Γ X M Γ1 Γ2 H. induction H; intros Hu Hs Hm Hx; unfold Inv in *; simpl in *.
  - destruct Hs. split; auto. apply uniq_cons_inv in Hu. tauto.
  - destruct Hs as [Hb Hs]. apply uniq_cons_inv in Hu. destruct Hu as [Hu Hn].
    pose proof (aws_dom _ _ _ _ _ H) as Hd. pose proof (aws_tdom _ _ _ _ _ H) as Ht.
    destruct (aws_uniq _ _ _ _ _ H Hu) as [Hu2 Hx2].
    destruct IHaworklist_subst as [IH1 IH2]; auto.
    rewrite awl_to_aenv_app, subst_awl_env in *.
    split.
    + apply uniq_push; auto. rewrite dom_app, dom_map_subst. clear - Hd Hn. fsetdec.
    + split; auto. rewrite tdom_app, tdom_map_subst.
      pose proof (ftv_subst_upper A X B) as Hf. clear - Hf Ht Hb Hm Hx. fsetdec.
  - destruct Hs as [Hb Hs]. apply uniq_cons_inv in Hu. destruct Hu as [Hu Hn].
    pose proof (aws_dom _ _ _ _ _ H) as Hd.
    destruct (aws_uniq _ _ _ _ _ H Hu) as [Hu2 Hx2].
    destruct IHaworklist_subst as [IH1 IH2]; auto. clear - Hm H1. fsetdec.
    rewrite awl_to_aenv_app, subst_awl_env in *.
    split.
    + apply uniq_push; auto. rewrite dom_app, dom_map_subst. clear - Hd Hn. fsetdec.
    + split; auto. fsetdec.
  - destruct Hs as [Hb Hs]. apply uniq_cons_inv in Hu. destruct Hu as [Hu Hn].
    pose proof (aws_dom _ _ _ _ _ H) as Hd.
    destruct (aws_uniq _ _ _ _ _ H Hu) as [Hu2 Hx2].
    destruct IHaworklist_subst as [IH1 IH2]; auto. clear - Hm H1. fsetdec.
    rewrite awl_to_aenv_app, subst_awl_env in *.
    split.
    + apply uniq_push; auto. rewrite dom_app, dom_map_subst. clear - Hd Hn. fsetdec.
    + split; auto. fsetdec.
  - destruct Hs as [Hb Hs].
    pose proof (aws_tdom _ _ _ _ _ H) as Ht.
    destruct IHaworklist_subst as [IH1 IH2]; auto.
    rewrite awl_to_aenv_app, subst_awl_env in *.
    split; auto. split; auto. rewrite tdom_app, tdom_map_subst.
    pose proof (ftv_work_subst_upper A X w) as Hf. clear - Hf Ht Hb Hm Hx. fsetdec.
  - destruct Hs as [Hb Hs]. apply uniq_cons_inv in Hu. destruct Hu as [Hu Hn].
    pose proof (aws_dom _ _ _ _ _ H) as Hd.
    destruct (aws_uniq _ _ _ _ _ H Hu) as [Hu2 Hx2].
    destruct IHaworklist_subst as [IH1 IH2]; auto. clear - Hm H1. fsetdec.
    rewrite awl_to_aenv_app, subst_awl_env in *.
    split.
    + apply uniq_push; auto. rewrite dom_app, dom_map_subst. clear - Hd Hn. fsetdec.
    + split; auto. fsetdec.
  - destruct Hs as [Hb Hs].
    apply IHaworklist_subst.
    + apply uniq_move in Hu. simpl in Hu. auto.
    + eapply Scoped_weaken; eauto.
      * apply Scoped_app_r in Hs. simpl in *. destruct Hs. repeat split; auto; clear; fsetdec.
      * simpl. clear. fsetdec.
    + rewrite awl_to_aenv_app in *. simpl in *. rewrite tdom_app in *. simpl in *. clear - Hm. fsetdec.
    + auto.
Qed.
(* ===== P5 ===== *)

(* ======== well-founded order ======== *)

Definition ltU (f g : nat -> nat) : Prop :=
  exists n, f n < g n /\ forall m, n < m -> f m = g m.

Definition ltF (K:nat) (f g : nat -> nat) : Prop :=
  exists n, n < K /\ f n < g n /\ forall m, n < m < K -> f m = g m.

Lemma ltF_wf : forall K, well_founded (ltF K).
Proof.
  induction K.
  - intros f. constructor. intros g [n [Hn _]]. lia.
  - assert (forall a f, f K = a -> Acc (ltF (S K)) f) as H.
    { intros a. induction a as [a IHa] using (well_founded_induction lt_wf).
      intros f Hf. pose proof (IHK f) as Hacc. revert Hf.
      induction Hacc as [f _ IHf]. intros Hf.
      constructor. intros g [n [Hn [Hlt Heq]]].
      destruct (Nat.eq_dec n K).
      + subst. apply (IHa (g K)); auto.
      + assert (g K = f K) by (apply Heq; lia).
        apply IHf; try congruence.
        exists n. repeat split; try lia. intros. apply Heq. lia. }
    intros f. apply (H (f K)). auto.
Qed.

Lemma ltU_ltF : forall K f g, ltU f g -> (forall m, K <= m -> g m = 0) ->
  ltF K f g /\ (forall m, K <= m -> f m = 0).
Proof.
  intros K f g [n [Hlt Heq]] Hg.
  assert (n < K).
  { destruct (Nat.lt_ge_cases n K); auto. rewrite Hg in Hlt; lia. }
  split.
  - exists n. repeat split; auto. intros. apply Heq. lia.
  - intros. rewrite Heq by lia. auto.
Qed.

(* ======== expression measure ======== *)

Fixpoint esz (e:exp) : nat :=
  match e with
  | exp_unit => 1
  | exp_var_b _ => 1
  | exp_var_f _ => 1
  | exp_abs e => S (esz e)
  | exp_app e1 e2 => S (esz e1 + esz e2)
  | exp_tabs e => S (esz e)
  | exp_tapp e _ => S (esz e)
  | exp_anno e _ => S (esz e)
  end.

Lemma esz_pos : forall e, esz e >= 1.
Proof. destruct e; simpl; lia. Qed.

Lemma esz_open_exp : forall e x k, esz (open_exp_wrt_exp_rec k (exp_var_f x) e) = esz e.
Proof.
  induction e; simpl; intros; auto.
  destruct (lt_eq_lt_dec n k) as [[]|]; simpl; auto.
Qed.

Lemma esz_open_typ : forall e B k, esz (open_exp_wrt_typ_rec k B e) = esz e.
Proof. induction e; simpl; intros; auto. Qed.

Lemma esz_subst : forall M X e, esz (subst_typ_in_exp M X e) = esz e.
Proof. induction e; simpl; intros; auto. Qed.

Fixpoint cw (A:typ) : nat :=
  match A with
  | typ_intersection A1 A2 => S (cw A1 + cw A2)
  | typ_union A1 A2 => cw A1 + cw A2
  | _ => 2
  end.

Lemma cw_ge2 : forall A, cw A >= 2.
Proof. induction A; simpl; lia. Qed.

Lemma cw_subst : forall M X A, cw M = 2 -> cw (subst_typ_in_typ M X A) = cw A.
Proof.
  induction A; simpl; intros; auto.
  destruct (eq_var X0 X); auto.
Qed.

Definition ind (k n v : nat) : nat := if Nat.eq_dec n k then v else 0.

Fixpoint Econts (cs:conts) (n:nat) : nat :=
  match cs with
  | conts_infabs cd => Econtd cd n
  | conts_inftapp _ cs => Econts cs n
  | conts_inftappunion _ _ cs => Econts cs n
  | conts_unioninftapp _ cs => Econts cs n
  | conts_sub _ => 0
  end
with Econtd (cd:contd) (n:nat) : nat :=
  match cd with
  | contd_infabsunion _ cd => Econtd cd n
  | contd_infapp e cs => ind (S (esz e)) n 1 + Econts cs n
  | contd_unioninfabs _ _ cd => Econtd cd n
  end.

Definition Ework (n:nat) (w:work) : nat :=
  match w with
  | work_infer e cs => ind (esz e) n 1 + Econts cs n
  | work_check e A => ind (esz e) n (cw A)
  | work_infabs _ cd => Econtd cd n
  | work_infabsunion _ _ _ cd => Econtd cd n
  | work_infapp _ _ e cs => ind (S (esz e)) n 1 + Econts cs n
  | work_inftapp _ _ cs => Econts cs n
  | work_sub _ _ => 0
  | work_inftappunion _ _ _ cs => Econts cs n
  | work_unioninftapp _ _ cs => Econts cs n
  | work_unioninfabs _ _ _ _ cd => Econtd cd n
  | work_applys cs _ => Econts cs n
  | work_applyd cd _ _ => Econtd cd n
  end.

Definition Em (Γ:aworklist) (n:nat) : nat := wl_sum (fun _ _ => 0) (Ework n) Γ.

Lemma Econts_contd_subst : forall M X n,
  (forall cs, Econts (subst_typ_in_conts M X cs) n = Econts cs n) /\
  (forall cd, Econtd (subst_typ_in_contd M X cd) n = Econtd cd n).
Proof.
  intros. apply conts_contd_mutind; intros; simpl; auto.
  rewrite esz_subst. auto.
Qed.

Lemma Ework_subst : forall M X n w, cw M = 2 -> Ework n (subst_typ_in_work M X w) = Ework n w.
Proof.
  intros. destruct w; simpl; repeat rewrite (proj1 (Econts_contd_subst M X n));
  repeat rewrite (proj2 (Econts_contd_subst M X n)); repeat rewrite esz_subst; auto.
  rewrite cw_subst; auto.
Qed.

Lemma Em_subst : forall M X Γ n, cw M = 2 -> Em (subst_typ_in_aworklist M X Γ) n = Em Γ n.
Proof.
  unfold Em. induction Γ; simpl; intros; auto. rewrite Ework_subst, IHΓ; auto.
Qed.

(* support bound *)
Fixpoint ebc (cs:conts) : nat :=
  match cs with
  | conts_infabs cd => ebd cd
  | conts_inftapp _ cs => ebc cs
  | conts_inftappunion _ _ cs => ebc cs
  | conts_unioninftapp _ cs => ebc cs
  | conts_sub _ => 0
  end
with ebd (cd:contd) : nat :=
  match cd with
  | contd_infabsunion _ cd => ebd cd
  | contd_infapp e cs => S (esz e) + ebc cs
  | contd_unioninfabs _ _ cd => ebd cd
  end.

Definition ebw (w:work) : nat :=
  match w with
  | work_infer e cs => esz e + ebc cs
  | work_check e A => esz e
  | work_infabs _ cd => ebd cd
  | work_infabsunion _ _ _ cd => ebd cd
  | work_infapp _ _ e cs => S (esz e) + ebc cs
  | work_inftapp _ _ cs => ebc cs
  | work_sub _ _ => 0
  | work_inftappunion _ _ _ cs => ebc cs
  | work_unioninftapp _ _ cs => ebc cs
  | work_unioninfabs _ _ _ _ cd => ebd cd
  | work_applys cs _ => ebc cs
  | work_applyd cd _ _ => ebd cd
  end.

Lemma ind_zero : forall k n v, k < n -> ind k n v = 0.
Proof. intros. unfold ind. destruct (Nat.eq_dec n k); lia. Qed.

Lemma ebc_d_zero : forall n,
  (forall cs, ebc cs < n -> Econts cs n = 0) /\ (forall cd, ebd cd < n -> Econtd cd n = 0).
Proof.
  intros. apply conts_contd_mutind; intros; simpl in *; auto.
  rewrite ind_zero by lia. rewrite H by lia. auto.
Qed.

Lemma ebw_zero : forall n w, ebw w < n -> Ework n w = 0.
Proof.
  intros. destruct w; simpl in *;
  repeat rewrite (proj1 (ebc_d_zero n)) by lia; repeat rewrite (proj2 (ebc_d_zero n)) by lia;
  repeat rewrite ind_zero by lia; auto.
Qed.

Definition ebwl (Γ:aworklist) : nat := wl_sum (fun _ _ => 0) ebw Γ.

Lemma Em_zero : forall Γ n, ebwl Γ < n -> Em Γ n = 0.
Proof.
  unfold Em, ebwl. induction Γ; simpl; intros; auto.
  rewrite ebw_zero by lia. rewrite IHΓ by lia. auto.
Qed.

(* ======== inference/application measure ======== *)

Fixpoint sg (A:typ) : nat :=
  match A with
  | typ_arrow _ _ => 1
  | typ_all A => S (sg A)
  | typ_intersection A1 A2 => S (sg A1 + sg A2)
  | typ_union A1 A2 => 5 + sg A1 + sg A2
  | _ => 2
  end.

Lemma sg_pos : forall A, sg A >= 1.
Proof. destruct A; simpl; lia. Qed.

Lemma sg_open_var : forall A X k, sg (open_typ_wrt_typ_rec k (typ_var_f X) A) = sg A.
Proof.
  induction A; simpl; intros; try rewrite IHA; try rewrite IHA1; try rewrite IHA2; auto.
  destruct (lt_eq_lt_dec n k) as [[]|]; simpl; auto.
Qed.

Lemma sg_open_le : forall A B k, sg (open_typ_wrt_typ_rec k B A) <= sg A * (1 + sg B).
Proof.
  induction A; simpl; intros; try nia.
  - destruct (lt_eq_lt_dec n k) as [[]|]; simpl; nia.
  - specialize (IHA B (S k)). nia.
  - specialize (IHA1 B k). specialize (IHA2 B k). nia.
  - specialize (IHA1 B k). specialize (IHA2 B k). nia.
Qed.

Lemma sg_subst_le : forall M X A, sg M <= 2 -> sg (subst_typ_in_typ M X A) <= sg A.
Proof.
  induction A; simpl; intros; try lia;
  try (destruct (eq_var X0 X); simpl; lia);
  try (specialize (IHA H); lia);
  try (specialize (IHA1 H); specialize (IHA2 H); lia).
Qed.

Fixpoint hd (cd:contd) : nat :=
  match cd with
  | contd_infapp _ _ => 1
  | contd_infabsunion A2 cd => 4 + sg A2 + hd cd
  | contd_unioninfabs _ _ cd => 2 + hd cd
  end.

Fixpoint Kc (cs:conts) (n:nat) : nat :=
  match cs with
  | conts_sub _ => 1
  | conts_infabs cd => 1 + n + hd cd
  | conts_inftapp B cs => 1 + n + Kc cs (n * (1 + sg B))
  | conts_inftappunion A2 B cs => 4 + sg A2 + Kc cs (5 + n + sg A2 * (1 + sg B))
  | conts_unioninftapp C1 cs => 2 + Kc cs (5 + sg C1 + n)
  end.

Definition Jwork (w:work) : nat :=
  match w with
  | work_applys cs A => Kc cs (sg A)
  | work_inftapp A B cs => sg A + Kc cs (sg A * (1 + sg B))
  | work_inftappunion C1 A2 B cs => 3 + sg A2 + Kc cs (5 + sg C1 + sg A2 * (1 + sg B))
  | work_unioninftapp C1 C2 cs => 1 + Kc cs (5 + sg C1 + sg C2)
  | work_infabs A cd => sg A + hd cd
  | work_applyd cd _ _ => hd cd
  | work_infabsunion _ _ A2 cd => 3 + sg A2 + hd cd
  | work_unioninfabs _ _ _ _ cd => 1 + hd cd
  | _ => 0
  end.

Definition Jm (Γ:aworklist) : nat := wl_sum (fun _ _ => 0) Jwork Γ.

Lemma Kc_mono : forall cs n m, n <= m -> Kc cs n <= Kc cs m.
Proof.
  induction cs; intros n m Hnm; cbn [Kc].
  - lia.
  - pose proof (IHcs (n * (1 + sg A)) (m * (1 + sg A)) ltac:(nia)). lia.
  - pose proof (IHcs (5 + n + sg A1 * (1 + sg A2)) (5 + m + sg A1 * (1 + sg A2)) ltac:(lia)). lia.
  - pose proof (IHcs (5 + sg A2 + n) (5 + sg A2 + m) ltac:(lia)). lia.
  - lia.
Qed.

Lemma hd_subst : forall M X cd, sg M <= 2 -> hd (subst_typ_in_contd M X cd) <= hd cd.
Proof.
  induction cd; cbn [hd subst_typ_in_contd]; intros; try lia.
  pose proof (sg_subst_le M X A H). specialize (IHcd H). lia.
Qed.

Lemma Kc_subst : forall M X cs n m, sg M <= 2 -> n <= m -> Kc (subst_typ_in_conts M X cs) n <= Kc cs m.
Proof.
  induction cs; cbn [Kc subst_typ_in_conts]; intros.
  - pose proof (hd_subst M X cd H). lia.
  - pose proof (sg_subst_le M X A H).
    pose proof (IHcs (n * (1 + sg (subst_typ_in_typ M X A))) (m * (1 + sg A)) H ltac:(nia)). lia.
  - pose proof (sg_subst_le M X A1 H). pose proof (sg_subst_le M X A2 H).
    pose proof (IHcs (5 + n + sg (subst_typ_in_typ M X A1) * (1 + sg (subst_typ_in_typ M X A2)))
                     (5 + m + sg A1 * (1 + sg A2)) H ltac:(nia)). lia.
  - pose proof (sg_subst_le M X A2 H).
    pose proof (IHcs (5 + sg (subst_typ_in_typ M X A2) + n) (5 + sg A2 + m) H ltac:(lia)). lia.
  - lia.
Qed.

Lemma Jwork_subst : forall M X w, sg M <= 2 -> Jwork (subst_typ_in_work M X w) <= Jwork w.
Proof.
  intros. destruct w; cbn [Jwork subst_typ_in_work]; auto.
  - pose proof (sg_subst_le M X A H). pose proof (hd_subst M X cd H). lia.
  - pose proof (sg_subst_le M X A2 H). pose proof (hd_subst M X cd H). lia.
  - pose proof (sg_subst_le M X A1 H). pose proof (sg_subst_le M X A2 H).
    pose proof (Kc_subst M X cs (sg (subst_typ_in_typ M X A1) * (1 + sg (subst_typ_in_typ M X A2))) (sg A1 * (1 + sg A2)) H ltac:(nia)). lia.
  - pose proof (sg_subst_le M X A1 H). pose proof (sg_subst_le M X A2 H). pose proof (sg_subst_le M X B H).
    pose proof (Kc_subst M X cs (5 + sg (subst_typ_in_typ M X A1) + sg (subst_typ_in_typ M X A2) * (1 + sg (subst_typ_in_typ M X B)))
       (5 + sg A1 + sg A2 * (1 + sg B)) H ltac:(nia)). lia.
  - pose proof (sg_subst_le M X A1 H). pose proof (sg_subst_le M X A2 H).
    pose proof (Kc_subst M X cs (5 + sg (subst_typ_in_typ M X A1) + sg (subst_typ_in_typ M X A2)) (5 + sg A1 + sg A2) H ltac:(nia)). lia.
  - pose proof (hd_subst M X cd H). lia.
  - pose proof (sg_subst_le M X A H).
    pose proof (Kc_subst M X cs (sg (subst_typ_in_typ M X A)) (sg A) H ltac:(nia)). lia.
  - pose proof (hd_subst M X cd H). lia.
Qed.
Lemma Jm_subst : forall M X Γ, sg M <= 2 -> Jm (subst_typ_in_aworklist M X Γ) <= Jm Γ.
Proof.
  unfold Jm. induction Γ; simpl; intros; auto. pose proof (Jwork_subst M X w H). specialize (IHΓ H). lia.
Qed.

(* ======== subtyping measure ======== *)

Fixpoint rr (St:vars) (A:typ) : nat :=
  match A with
  | typ_unit => 0
  | typ_top => 1
  | typ_bot => 1
  | typ_var_b _ => 1
  | typ_var_f X => if AtomSetProperties.In_dec X St then 1 else 0
  | typ_arrow A1 A2 => match rr St A1 + rr St A2 with 0 => 0 | t => S t end
  | typ_all A => S (rr St A)
  | typ_union A1 A2 => S (rr St A1 + rr St A2)
  | typ_intersection A1 A2 => S (rr St A1 + rr St A2)
  end.

Definition isv (St:vars) (A:typ) : nat :=
  match A with
  | typ_var_f X => if AtomSetProperties.In_dec X St then 0 else 1
  | _ => 0
  end.

Definition harr (St:vars) (A:typ) : nat :=
  match A with
  | typ_arrow _ _ => match rr St A with 0 => 0 | _ => 1 end
  | _ => 0
  end.

Definition bet (St:vars) (A B:typ) : nat := isv St A * harr St B + isv St B * harr St A.

Definition Wwork (St:vars) (w:work) : nat :=
  match w with
  | work_sub A B => 3 * (rr St A * rr St B + rr St A + rr St B) + bet St A B
  | _ => 0
  end.

Definition Wl (St:vars) (Γ:aworklist) : nat := wl_sum (fun _ _ => 0) (Wwork St) Γ.
Definition Wm (Γ:aworklist) : nat := Wl (stv (awl_to_aenv Γ)) Γ.

Lemma isv_le1 : forall St A, isv St A <= 1.
Proof. destruct A; simpl; try lia. destruct (AtomSetProperties.In_dec X St); lia. Qed.
Lemma harr_le1 : forall St A, harr St A <= 1.
Proof. destruct A; simpl; try lia. destruct (rr St A1 + rr St A2); lia. Qed.

Lemma rr_ext : forall St St' A, St [=] St' -> rr St A = rr St' A.
Proof.
  induction A; simpl; intros; auto;
  try (destruct (AtomSetProperties.In_dec X St); destruct (AtomSetProperties.In_dec X St'); auto; fsetdec);
  try (rewrite IHA1, IHA2; auto); try (rewrite IHA; auto).
Qed.

Lemma Wl_ext : forall St St' Γ, St [=] St' -> Wl St Γ = Wl St' Γ.
Proof.
  unfold Wl. induction Γ; simpl; intros; auto. rewrite IHΓ; auto. f_equal.
  destruct w; simpl; auto. unfold bet, isv, harr. simpl.
  rewrite !(rr_ext St St') by auto.
  destruct A1; destruct A2; simpl; auto;
  repeat match goal with |- context [AtomSetProperties.In_dec ?X ?S] =>
    destruct (AtomSetProperties.In_dec X S) end; auto; fsetdec.
Qed.

Lemma rr_fresh : forall St X A, X `notin` ftvar_in_typ A -> rr (add X St) A = rr St A.
Proof.
  induction A; simpl; intros; auto;
  try (destruct (AtomSetProperties.In_dec X0 (add X St)); destruct (AtomSetProperties.In_dec X0 St); auto; fsetdec);
  try (rewrite IHA1, IHA2 by fsetdec; auto); try (rewrite IHA by fsetdec; auto).
Qed.

Lemma Wwork_fresh : forall St X w, X `notin` ftv_work w -> Wwork (add X St) w = Wwork St w.
Proof.
  intros. destruct w; simpl in *; auto. unfold bet, isv, harr.
  rewrite !rr_fresh by fsetdec.
  destruct A1; destruct A2; simpl in *; rewrite ?rr_fresh by fsetdec; auto;
  repeat match goal with |- context [AtomSetProperties.In_dec ?X ?S] =>
    destruct (AtomSetProperties.In_dec X S) end; auto; fsetdec.
Qed.

Fixpoint ftv_wl (Γ:aworklist) : vars :=
  match Γ with
  | aworklist_empty => {}
  | aworklist_cons_var Γ _ b => ftv_abind b \u ftv_wl Γ
  | aworklist_cons_work Γ w => ftv_work w \u ftv_wl Γ
  end.

Lemma Wl_fresh : forall St X Γ, X `notin` ftv_wl Γ -> Wl (add X St) Γ = Wl St Γ.
Proof.
  unfold Wl. induction Γ; simpl; intros; auto. rewrite Wwork_fresh, IHΓ; auto.
Qed.

Lemma Scoped_ftv_wl : forall Γ, Scoped Γ -> ftv_wl Γ [<=] tdom (awl_to_aenv Γ).
Proof.
  induction Γ; simpl; intros; try fsetdec.
  - destruct H. specialize (IHΓ H0). destruct ab; simpl in *; fsetdec.
  - destruct H. specialize (IHΓ H0). fsetdec.
Qed.

Lemma rr_subst : forall St M X A, rr St M = 0 -> X `notin` St ->
  rr St (subst_typ_in_typ M X A) = rr St A.
Proof.
  induction A; simpl; intros; auto;
  try (rewrite IHA1, IHA2; auto); try (rewrite IHA; auto).
  destruct (eq_var X0 X); subst; simpl; auto.
  destruct (AtomSetProperties.In_dec X St); try fsetdec. auto.
Qed.

Lemma harr_subst : forall St M X A, rr St M = 0 -> X `notin` St ->
  harr St (subst_typ_in_typ M X A) = harr St A.
Proof.
  intros. destruct A; simpl; auto.
  - destruct (eq_var X0 X); simpl; auto. destruct M; simpl in *; auto. rewrite H. auto.
  - rewrite !rr_subst; auto.
Qed.

Lemma isv_subst : forall St M X A, X `notin` St ->
  isv St (subst_typ_in_typ M X A) <= isv St A.
Proof.
  intros. destruct A; simpl; auto.
  destruct (eq_var X0 X); subst; simpl.
  - pose proof (isv_le1 St M). destruct (AtomSetProperties.In_dec X St); try fsetdec. lia.
  - lia.
Qed.

Lemma Wwork_subst : forall St M X w, rr St M = 0 -> X `notin` St ->
  Wwork St (subst_typ_in_work M X w) <= Wwork St w.
Proof.
  intros. destruct w; simpl; auto. unfold bet.
  rewrite !rr_subst, !harr_subst; auto.
  pose proof (isv_subst St M X A1 H0). pose proof (isv_subst St M X A2 H0). nia.
Qed.

Lemma Wl_subst : forall St M X Γ, rr St M = 0 -> X `notin` St ->
  Wl St (subst_typ_in_aworklist M X Γ) <= Wl St Γ.
Proof.
  unfold Wl. induction Γ; simpl; intros; auto.
  pose proof (Wwork_subst St M X w H H0). specialize (IHΓ H H0). lia.
Qed.

Lemma rr_open_etvar : forall St X A k, X `notin` St ->
  rr St (open_typ_wrt_typ_rec k (typ_var_f X) A) <= rr St A.
Proof.
  induction A; simpl; intros; auto.
  - destruct (lt_eq_lt_dec n k) as [[]|]; simpl; auto;
    destruct (AtomSetProperties.In_dec X St); try fsetdec; lia.
  - specialize (IHA1 k H). specialize (IHA2 k H).
    destruct (rr St (open_typ_wrt_typ_rec k ` X A1) + rr St (open_typ_wrt_typ_rec k ` X A2)) eqn:E1;
    destruct (rr St A1 + rr St A2) eqn:E2; lia.
  - specialize (IHA (S k) H). lia.
  - specialize (IHA1 k H). specialize (IHA2 k H). lia.
  - specialize (IHA1 k H). specialize (IHA2 k H). lia.
Qed.

Lemma rr_open_stvar : forall St X A k, X `notin` ftvar_in_typ A ->
  rr (add X St) (open_typ_wrt_typ_rec k (typ_var_f X) A) = rr St A.
Proof.
  induction A; simpl; intros; auto;
  try (rewrite IHA1, IHA2 by fsetdec; auto); try (rewrite IHA by fsetdec; auto).
  - destruct (lt_eq_lt_dec n k) as [[]|]; simpl; auto;
    destruct (AtomSetProperties.In_dec X (add X St)); try fsetdec; auto.
  - destruct (AtomSetProperties.In_dec X0 (add X St)); destruct (AtomSetProperties.In_dec X0 St); auto; fsetdec.
Qed.

(* ======== etvar count and size ======== *)

Definition ETm (Γ:aworklist) : nat :=
  wl_sum (fun _ b => match b with abind_etvar_empty => 1 | _ => 0 end) (fun _ => 0) Γ.

Fixpoint tsz (A:typ) : nat :=
  match A with
  | typ_arrow A1 A2 => S (tsz A1 + tsz A2)
  | typ_all A => S (tsz A)
  | typ_union A1 A2 => S (tsz A1 + tsz A2)
  | typ_intersection A1 A2 => S (tsz A1 + tsz A2)
  | _ => 1
  end.

Definition Szw (w:work) : nat :=
  match w with
  | work_sub A B => S (tsz A + tsz B)
  | _ => 1
  end.

Definition Szm (Γ:aworklist) : nat := wl_sum (fun _ _ => 1) Szw Γ.

Lemma ETm_subst : forall M X Γ, ETm (subst_typ_in_aworklist M X Γ) = ETm Γ.
Proof. unfold ETm. induction Γ; simpl; intros; auto. destruct ab; simpl; auto. Qed.

(* ======== combined ======== *)

Definition Fm (Γ:aworklist) (n:nat) : nat :=
  match n with
  | 0 => Szm Γ
  | 1 => ETm Γ
  | 2 => Wm Γ
  | 3 => Jm Γ
  | S (S (S (S k))) => Em Γ k
  end.

Definition Eeq (Γ' Γ:aworklist) : Prop := forall k, Em Γ' k = Em Γ k.

Lemma dec_E : forall Γ' Γ k, Em Γ' k < Em Γ k -> (forall m, k < m -> Em Γ' m = Em Γ m) ->
  ltU (Fm Γ') (Fm Γ).
Proof.
  intros. exists (S (S (S (S k)))). simpl. split; auto.
  intros. destruct m as [|[|[|[|m]]]]; try lia. simpl. apply H0. lia.
Qed.

Lemma dec_J : forall Γ' Γ, Eeq Γ' Γ -> Jm Γ' < Jm Γ -> ltU (Fm Γ') (Fm Γ).
Proof.
  intros. exists 3. simpl. split; auto.
  intros. destruct m as [|[|[|[|m]]]]; try lia. simpl. apply H.
Qed.

Lemma dec_W : forall Γ' Γ, Eeq Γ' Γ -> Jm Γ' <= Jm Γ -> Wm Γ' < Wm Γ -> ltU (Fm Γ') (Fm Γ).
Proof.
  intros. destruct (Nat.eq_dec (Jm Γ') (Jm Γ)).
  - exists 2. simpl. split; auto.
    intros. destruct m as [|[|[|[|m]]]]; try lia; simpl; auto.
  - apply dec_J; auto. lia.
Qed.

Lemma dec_ET : forall Γ' Γ, Eeq Γ' Γ -> Jm Γ' <= Jm Γ -> Wm Γ' <= Wm Γ -> ETm Γ' < ETm Γ -> ltU (Fm Γ') (Fm Γ).
Proof.
  intros. destruct (Nat.eq_dec (Wm Γ') (Wm Γ)).
  - destruct (Nat.eq_dec (Jm Γ') (Jm Γ)).
    + exists 1. simpl. split; auto.
      intros. destruct m as [|[|[|[|m]]]]; try lia; simpl; auto.
    + apply dec_J; auto. lia.
  - apply dec_W; auto. lia.
Qed.

Lemma dec_Sz : forall Γ' Γ, Eeq Γ' Γ -> Jm Γ' <= Jm Γ -> Wm Γ' <= Wm Γ -> ETm Γ' <= ETm Γ ->
  Szm Γ' < Szm Γ -> ltU (Fm Γ') (Fm Γ).
Proof.
  intros. destruct (Nat.eq_dec (ETm Γ') (ETm Γ)).
  - destruct (Nat.eq_dec (Wm Γ') (Wm Γ)).
    + destruct (Nat.eq_dec (Jm Γ') (Jm Γ)).
      * exists 0. simpl. split; auto.
        intros. destruct m as [|[|[|[|m]]]]; try lia; simpl; auto.
      * apply dec_J; auto. lia.
    + apply dec_W; auto. lia.
  - apply dec_ET; auto. lia.
Qed.

Lemma Fm_support : forall Γ, exists K, forall m, K <= m -> Fm Γ m = 0.
Proof.
  intros. exists (5 + ebwl Γ). intros. destruct m as [|[|[|[|m]]]]; try lia. simpl.
  apply Em_zero. lia.
Qed.
(* ===== P6 ===== *)

(* ===== decidability of side conditions ===== *)

Fixpoint lcb (k:nat) (A:typ) : bool :=
  match A with
  | typ_var_b n => Nat.ltb n k
  | typ_arrow A1 A2 => lcb k A1 && lcb k A2
  | typ_all A => lcb (S k) A
  | typ_union A1 A2 => lcb k A1 && lcb k A2
  | typ_intersection A1 A2 => lcb k A1 && lcb k A2
  | _ => true
  end.

Lemma lcb_open : forall A k X, lcb k (open_typ_wrt_typ_rec k (typ_var_f X) A) = lcb (S k) A.
Proof.
  induction A; simpl; intros; try rewrite IHA; try rewrite IHA1; try rewrite IHA2; auto.
  destruct (lt_eq_lt_dec n k) as [[]|]; simpl;
  repeat match goal with |- context [?a <? ?b] => destruct (Nat.ltb_spec a b) end; auto; lia.
Qed.

Lemma tsz_open_var : forall A k X, tsz (open_typ_wrt_typ_rec k (typ_var_f X) A) = tsz A.
Proof.
  induction A; simpl; intros; try rewrite IHA; try rewrite IHA1; try rewrite IHA2; auto.
  destruct (lt_eq_lt_dec n k) as [[]|]; simpl; auto.
Qed.

Definition some_atom : atom := proj1_sig (atom_fresh empty).

Lemma lc_lcb : forall A, lc_typ A -> lcb 0 A = true.
Proof.
  intros. induction H; simpl; auto; try (rewrite IHlc_typ1, IHlc_typ2; auto).
  specialize (H0 some_atom). unfold open_typ_wrt_typ in H0. rewrite lcb_open in H0. auto.
Qed.

Lemma lcb_lc : forall A, lcb 0 A = true -> lc_typ A.
Proof.
  intros A. remember (tsz A) as n. assert (tsz A <= n) by lia. clear Heqn. revert A H.
  induction n; intros A Hs Hl.
  - destruct A; simpl in Hs; lia.
  - destruct A; simpl in *; try (constructor; fail).
    + discriminate.
    + apply andb_prop in Hl. destruct Hl. constructor; apply IHn; auto; lia.
    + constructor. intros X. apply IHn.
      unfold open_typ_wrt_typ. rewrite tsz_open_var. lia.
      unfold open_typ_wrt_typ. rewrite lcb_open. auto.
    + apply andb_prop in Hl. destruct Hl. constructor; apply IHn; auto; lia.
    + apply andb_prop in Hl. destruct Hl. constructor; apply IHn; auto; lia.
Qed.

Lemma lc_dec : forall A, lc_typ A \/ ~ lc_typ A.
Proof.
  intros. destruct (lcb 0 A) eqn:E.
  - left. apply lcb_lc; auto.
  - right. intro. apply lc_lcb in H. congruence.
Qed.

Lemma typ_eq_dec : forall (A B : typ), sumbool (A = B) (A <> B).
Proof. decide equality; try apply eq_dec; decide equality. Qed.

Lemma abind_eq_dec : forall (a b : abind), sumbool (a = b) (a <> b).
Proof. decide equality. apply typ_eq_dec. Qed.

Lemma binds_dec : forall X (b:abind) Σ, binds X b Σ \/ ~ binds X b Σ.
Proof.
  intros. unfold binds.
  assert (Hd : forall p q : atom * abind, sumbool (p = q) (p <> q)).
  { decide equality; try apply abind_eq_dec; try apply eq_dec. }
  destruct (In_dec Hd (X, b) Σ); auto.
Qed.

Lemma mono_dec : forall Σ A, a_mono_typ Σ A \/ ~ a_mono_typ Σ A.
Proof.
  induction A.
  - left. constructor.
  - right. intro H. inversion H.
  - right. intro H. inversion H.
  - right. intro H. inversion H.
  - destruct (binds_dec X abind_tvar_empty Σ). left. apply a_mono_typ__tvar; auto.
    destruct (binds_dec X abind_etvar_empty Σ). left. apply a_mono_typ__etvar; auto.
    right. intro Hm. inversion Hm; auto.
  - destruct IHA1; [destruct IHA2|].
    + left. constructor; auto.
    + right. intro Hm. inversion Hm; auto.
    + right. intro Hm. inversion Hm; auto.
  - right. intro H. inversion H.
  - right. intro H. inversion H.
  - right. intro H. inversion H.
Qed.

Lemma wneq_dec : forall Σ A, a_wneq_all Σ A \/ ~ a_wneq_all Σ A.
Proof.
  induction A.
  - left. constructor.
  - left. constructor.
  - right. intro H. inversion H.
  - right. intro H. inversion H.
  - destruct (binds_dec X abind_tvar_empty Σ). left. apply a_wneq_all__tvar; auto.
    destruct (binds_dec X abind_etvar_empty Σ). left. apply a_wneq_all__etvar; auto.
    right. intro Hm. inversion Hm; auto.
  - destruct (lc_dec A1); [destruct (lc_dec A2)|].
    + left. constructor; auto.
    + right. intro Hm. inversion Hm; auto.
    + right. intro Hm. inversion Hm; auto.
  - right. intro H. inversion H.
  - destruct (lc_dec A2); [destruct IHA1|].
    + left. apply a_wneq_all__union1; auto.
    + destruct (lc_dec A1); [destruct IHA2|].
      * left. apply a_wneq_all__union2; auto.
      * right. intro Hm. inversion Hm; auto.
      * right. intro Hm. inversion Hm; auto.
    + destruct (lc_dec A1); [destruct IHA2|].
      * left. apply a_wneq_all__union2; auto.
      * right. intro Hm. inversion Hm; auto.
      * right. intro Hm. inversion Hm; auto.
  - destruct IHA1; [destruct IHA2|].
    + left. apply a_wneq_all__intersection2; auto.
    + right. intro Hm. inversion Hm; auto.
    + right. intro Hm. inversion Hm; auto.
Qed.

Lemma binds_var_dec : forall x Σ,
  sumor (sig (fun A => binds x (abind_var_typ A) Σ)) (forall A, ~ binds x (abind_var_typ A) Σ).
Proof.
  induction Σ as [|[y b] Σ].
  - right. intros A H. inversion H.
  - destruct (x == y).
    + subst. destruct b.
      * destruct IHΣ as [[A HA]|HA].
        left. exists A. right. auto.
        right. intros A H. destruct H. inversion H. apply (HA A). auto.
      * destruct IHΣ as [[A HA]|HA].
        left. exists A. right. auto.
        right. intros A H. destruct H. inversion H. apply (HA A). auto.
      * destruct IHΣ as [[A HA]|HA].
        left. exists A. right. auto.
        right. intros A H. destruct H. inversion H. apply (HA A). auto.
      * left. exists A. left. auto.
    + destruct IHΣ as [[A HA]|HA].
      * left. exists A. right. auto.
      * right. intros A H. destruct H. inversion H; subst. congruence. apply (HA A). auto.
Qed.

(* ===== cofinite decisions ===== *)

Lemma cof1_dec : forall (P : atom -> Prop) (N : atoms),
  (forall X Y, X `notin` N -> Y `notin` N -> P X -> P Y) ->
  forall X, X `notin` N -> (P X \/ ~ P X) ->
  (exists L, forall Y, Y `notin` L -> P Y) \/ ~ (exists L, forall Y, Y `notin` L -> P Y).
Proof.
  intros P N Hren X HX [HP|HP].
  - left. exists N. intros Y HY. apply (Hren X Y); auto.
  - right. intros [L HL]. pick fresh Y for (L \u N). apply HP. apply (Hren Y X); auto.
Qed.

Lemma cof2_dec : forall (P : atom -> atom -> Prop) (N : atoms),
  (forall a b c, a `notin` N -> b `notin` N -> c `notin` N -> c <> a -> c <> b -> P a c -> P b c) ->
  (forall a b c, a `notin` N -> b `notin` N -> c `notin` N -> c <> a -> c <> b -> P c a -> P c b) ->
  forall X1 X2, X1 `notin` N -> X2 `notin` N -> X1 <> X2 -> (P X1 X2 \/ ~ P X1 X2) ->
  (exists L, forall Y1, Y1 `notin` L -> forall Y2, Y2 `notin` L `union` singleton Y1 -> P Y1 Y2) \/
  ~ (exists L, forall Y1, Y1 `notin` L -> forall Y2, Y2 `notin` L `union` singleton Y1 -> P Y1 Y2).
Proof.
  intros P N H1 H2 X1 X2 HX1 HX2 Hne [HP|HP].
  - left. exists (N \u {{X1}} \u {{X2}}). intros Y1 HY1 Y2 HY2.
    assert (Y1 `notin` N /\ Y2 `notin` N /\ Y1 <> X2 /\ Y1 <> Y2 /\ X2 <> X1)
      as [? [? [? [? ?]]]] by (clear - HY1 HY2 Hne; repeat split; fsetdec).
    apply (H2 X2 Y2 Y1); auto. apply (H1 X1 Y1 X2); auto.
  - right. intros [L HL].
    pick fresh Y1 for (L \u N \u {{X1}} \u {{X2}}).
    pick fresh Y2 for (L \u N \u {{X1}} \u {{X2}} \u {{Y1}}).
    assert (Y1 `notin` N /\ Y2 `notin` N /\ Y2 <> Y1 /\ Y2 <> X1 /\ X1 <> Y2 /\ X1 <> X2 /\
            Y1 `notin` L /\ Y2 `notin` L `union` singleton Y1)
      as [? [? [? [? [? [? [? ?]]]]]]] by (clear - Fr Fr0 Hne; repeat split; fsetdec).
    apply HP. apply (H2 Y2 X2 X1); auto. apply (H1 Y1 X1 Y2); auto.
Qed.

Lemma cof3_dec : forall (P : atom -> atom -> atom -> Prop) (N : atoms),
  (forall a b c d, a `notin` N -> b `notin` N -> c `notin` N -> d `notin` N ->
     c <> a -> c <> b -> d <> a -> d <> b -> c <> d -> P a c d -> P b c d) ->
  (forall a b c d, a `notin` N -> b `notin` N -> c `notin` N -> d `notin` N ->
     c <> a -> c <> b -> d <> a -> d <> b -> c <> d -> P c a d -> P c b d) ->
  (forall a b c d, a `notin` N -> b `notin` N -> c `notin` N -> d `notin` N ->
     c <> a -> c <> b -> d <> a -> d <> b -> c <> d -> P c d a -> P c d b) ->
  forall x X1 X2, x `notin` N -> X1 `notin` N -> X2 `notin` N -> x <> X1 -> x <> X2 -> X1 <> X2 ->
  (P x X1 X2 \/ ~ P x X1 X2) ->
  (exists L, forall y, y `notin` L -> forall Y1, Y1 `notin` L `union` singleton y ->
     forall Y2, Y2 `notin` L `union` singleton y `union` singleton Y1 -> P y Y1 Y2) \/
  ~ (exists L, forall y, y `notin` L -> forall Y1, Y1 `notin` L `union` singleton y ->
     forall Y2, Y2 `notin` L `union` singleton y `union` singleton Y1 -> P y Y1 Y2).
Proof.
  intros P N H1 H2 H3 x X1 X2 Hx HX1 HX2 Hn1 Hn2 Hn3 [HP|HP].
  - left. exists (N \u {{x}} \u {{X1}} \u {{X2}}). intros y Hy Y1 HY1 Y2 HY2.
    assert (y `notin` N /\ Y1 `notin` N /\ Y2 `notin` N /\ y <> x /\ y <> X1 /\ y <> X2 /\
            Y1 <> x /\ Y1 <> X1 /\ Y1 <> X2 /\ Y2 <> x /\ Y2 <> X1 /\ Y2 <> X2 /\
            y <> Y1 /\ y <> Y2 /\ Y1 <> Y2)
      as [? [? [? [? [? [? [? [? [? [? [? [? [? [? ?]]]]]]]]]]]]]]
      by (repeat split; first [clear - Hy; fsetdec | clear - HY1; fsetdec | clear - HY2; fsetdec]).
    apply (H3 X2 Y2 y Y1); auto.
    apply (H2 X1 Y1 y X2); auto.
    apply (H1 x y X1 X2); auto.
  - right. intros [L HL].
    pick fresh y for (L \u N \u {{x}} \u {{X1}} \u {{X2}}).
    pick fresh Y1 for (L \u N \u {{x}} \u {{X1}} \u {{X2}} \u {{y}}).
    pick fresh Y2 for (L \u N \u {{x}} \u {{X1}} \u {{X2}} \u {{y}} \u {{Y1}}).
    assert (y `notin` N /\ Y1 `notin` N /\ Y2 `notin` N /\ y <> x /\ y <> X1 /\ y <> X2 /\
            Y1 <> x /\ Y1 <> X1 /\ Y1 <> X2 /\ Y2 <> x /\ Y2 <> X1 /\ Y2 <> X2 /\
            y <> Y1 /\ y <> Y2 /\ Y1 <> Y2 /\
            y `notin` L /\ Y1 `notin` L `union` singleton y /\ Y2 `notin` L `union` singleton y `union` singleton Y1)
      as [? [? [? [? [? [? [? [? [? [? [? [? [? [? [? [? [? ?]]]]]]]]]]]]]]]]]
      by (repeat split; first [clear - Fr; fsetdec | clear - Fr0; fsetdec | clear - Fr1; fsetdec]).
    apply HP.
    apply (H3 Y2 X2 x X1); auto.
    apply (H2 Y1 X1 x Y2); auto.
    apply (H1 y x Y1 Y2); auto.
Qed.

Lemma red_rename : forall a b Γ Γ', sw_wl a b Γ = Γ' -> a_wl_red Γ -> a_wl_red Γ'.
Proof. intros. subst. apply sw_red; auto. Qed.

Lemma aws_P_rename : forall a b I I' X M M',
  sw_wl a b I = I' -> swa a b X = X -> sw_typ a b M = M' ->
  (forall G1 G2, aworklist_subst I X M G1 G2 -> a_wl_red (awl_app (subst_typ_in_aworklist M X G2) G1)) ->
  (forall G1 G2, aworklist_subst I' X M' G1 G2 -> a_wl_red (awl_app (subst_typ_in_aworklist M' X G2) G1)).
Proof.
  intros. apply (sw_aws a b) in H3. subst.
  rewrite sw_wl_inv, sw_typ_inv, H0 in H3.
  apply H2 in H3. apply (sw_red a b) in H3.
  rewrite sw_wl_app, sw_wl_subst, !sw_wl_inv, H0 in H3. auto.
Qed.

Ltac leaf_solve :=
  first [ assumption | apply not_eq_sym; assumption
        | match goal with H : _ `notin` _ |- _ => clear - H; fsetdec end
        | fsetdec ].

Ltac sw_tmpl :=
  unfold open_typ_wrt_typ, open_exp_wrt_exp, open_exp_wrt_typ; simpl;
  rewrite ?sw_typ_open_rec, ?sw_exp_open_exp_rec, ?sw_exp_open_typ_rec; simpl;
  (repeat f_equal);
  try solve [apply swa_l | apply swa_r | apply swa_other; leaf_solve | apply sw_wl_fresh; leaf_solve
            | apply sw_typ_fresh; leaf_solve | apply sw_exp_fresh; leaf_solve
            | apply sw_conts_fresh; leaf_solve | apply sw_contd_fresh; leaf_solve
            | apply sw_work_fresh; leaf_solve | apply sw_abind_fresh; leaf_solve].

(* names *)
Lemma ftv_exp_fv : forall e, ftv_exp e [<=] fv_exp e.
Proof. induction e; simpl; fsetdec. Qed.

Lemma ftv_nm_conts_contd :
  (forall cs, ftv_conts cs [<=] nm_conts cs) /\ (forall cd, ftv_contd cd [<=] nm_contd cd).
Proof.
  apply conts_contd_mutind; intros; simpl; try pose proof (ftv_exp_fv e); fsetdec.
Qed.

Lemma ftv_nm_work : forall w, ftv_work w [<=] nm_work w.
Proof.
  destruct w; simpl;
  try pose proof (ftv_exp_fv e);
  try pose proof (proj1 ftv_nm_conts_contd cs);
  try pose proof (proj2 ftv_nm_conts_contd cd); fsetdec.
Qed.

Lemma dom_nm : forall Γ, dom (awl_to_aenv Γ) [<=] nm_wl Γ.
Proof. induction Γ; simpl; fsetdec. Qed.

Lemma ftv_wl_nm : forall Γ, ftv_wl Γ [<=] nm_wl Γ.
Proof. induction Γ; simpl; try pose proof (ftv_nm_work w); fsetdec. Qed.
(* ===== P7 ===== *)

Ltac msimp := unfold Eeq, Em, Jm, Wm, Wl, ETm, Szm in *; simpl in *.
Ltac solve_ind := unfold ind; repeat (destruct (Nat.eq_dec _ _)); try lia.

Lemma harr_le_rr : forall St A, harr St A <= rr St A.
Proof. destruct A; simpl; try lia. destruct (rr St A1 + rr St A2); lia. Qed.

(* ===== generic facts ===== *)

Lemma mono_facts : forall Σ A, a_mono_typ Σ A -> uniq Σ ->
  rr (stv Σ) A = 0 /\ cw A = 2 /\ sg A <= 2 /\ ftvar_in_typ A [<=] tdom Σ.
Proof.
  intros. induction H; simpl.
  - repeat split; auto; fsetdec.
  - destruct (AtomSetProperties.In_dec X (stv Σ)).
    + apply stv_binds in i. pose proof (binds_unique _ _ _ _ _ H i H0). discriminate.
    + repeat split; auto. apply binds_tdom in H; [fsetdec|congruence].
  - destruct (AtomSetProperties.In_dec X (stv Σ)).
    + apply stv_binds in i. pose proof (binds_unique _ _ _ _ _ H i H0). discriminate.
    + repeat split; auto. apply binds_tdom in H; [fsetdec|congruence].
  - destruct IHa_mono_typ1 as [? [? [? ?]]]; auto. destruct IHa_mono_typ2 as [? [? [? ?]]]; auto.
    rewrite H2, H6. simpl. repeat split; auto. fsetdec.
Qed.

Lemma nonmono_heavy : forall Σ A, ~ a_mono_typ Σ A -> ftvar_in_typ A [<=] tdom Σ -> rr (stv Σ) A > 0.
Proof.
  intros Σ A. induction A; simpl; intros Hn Hs; try lia.
  - exfalso. apply Hn. constructor.
  - destruct (AtomSetProperties.In_dec X (stv Σ)); auto.
    exfalso. apply Hn. assert (X `in` tdom Σ) by fsetdec.
    apply tdom_binds in H. destruct H as [|[|]].
    + apply a_mono_typ__tvar; auto.
    + apply binds_stv in H. contradiction.
    + apply a_mono_typ__etvar; auto.
  - destruct (rr (stv Σ) A1 + rr (stv Σ) A2) eqn:E; try lia.
    exfalso. apply Hn.
    destruct (mono_dec Σ A1); destruct (mono_dec Σ A2).
    + constructor; auto.
    + specialize (IHA2 H0 ltac:(fsetdec)). lia.
    + specialize (IHA1 H ltac:(fsetdec)). lia.
    + specialize (IHA1 H ltac:(fsetdec)). lia.
Qed.

Lemma aws_cons_work : forall Γ w X A G1 G2, aworklist_subst (aworklist_cons_work Γ w) X A G1 G2 ->
  exists G2', G2 = aworklist_cons_work G2' w /\ aworklist_subst Γ X A G1 G2'.
Proof. intros. inversion H; subst. eauto. Qed.

Lemma subst_var_self : forall M X, subst_typ_in_typ M X (typ_var_f X) = M.
Proof. intros. simpl. destruct (eq_var X X); congruence. Qed.

Lemma stv_new : forall I X M G1 G2, aworklist_subst I X M G1 G2 ->
  stv (awl_to_aenv (awl_app (subst_typ_in_aworklist M X G2) G1)) [=] stv (awl_to_aenv I).
Proof.
  intros. rewrite awl_to_aenv_app, subst_awl_env, stv_app, stv_map_subst.
  pose proof (aws_stv _ _ _ _ _ H). fsetdec.
Qed.

Lemma subst_meas : forall I X M G1 G2, aworklist_subst I X M G1 G2 -> cw M = 2 -> sg M <= 2 ->
  Eeq (awl_app (subst_typ_in_aworklist M X G2) G1) I /\
  Jm (awl_app (subst_typ_in_aworklist M X G2) G1) <= Jm I /\
  S (ETm (awl_app (subst_typ_in_aworklist M X G2) G1)) = ETm I.
Proof.
  intros. split; [|split].
  - intros k. pose proof (Em_subst M X G2 k H0). unfold Em in *. rewrite wl_sum_app.
    rewrite (aws_sum (fun _ _ => 0) (Ework k) _ _ _ _ _ H). lia.
  - pose proof (Jm_subst M X G2 H1). unfold Jm in *. rewrite wl_sum_app.
    rewrite (aws_sum (fun _ _ => 0) Jwork _ _ _ _ _ H). lia.
  - pose proof (ETm_subst M X G2). unfold ETm in *. rewrite wl_sum_app.
    rewrite (aws_sum _ (fun _ => 0) _ _ _ _ _ H). simpl. lia.
Qed.

Lemma subst_W : forall I X M G1 G2, aworklist_subst I X M G1 G2 ->
  Wm (awl_app (subst_typ_in_aworklist M X G2) G1) =
  Wl (stv (awl_to_aenv I)) (subst_typ_in_aworklist M X G2) + Wl (stv (awl_to_aenv I)) G1.
Proof.
  intros. unfold Wm. rewrite (Wl_ext _ (stv (awl_to_aenv I))) by (apply stv_new; auto).
  unfold Wl. rewrite wl_sum_app. auto.
Qed.

Lemma subst_W_le : forall I X M G1 G2, aworklist_subst I X M G1 G2 ->
  rr (stv (awl_to_aenv I)) M = 0 -> X `notin` stv (awl_to_aenv I) ->
  Wm (awl_app (subst_typ_in_aworklist M X G2) G1) <= Wm I.
Proof.
  intros. rewrite (subst_W I X M G1 G2 H). pose proof (Wl_subst (stv (awl_to_aenv I)) M X G2 H0 H1).
  unfold Wm, Wl in *. rewrite (aws_sum (fun _ _ => 0) (Wwork (stv (awl_to_aenv I))) _ _ _ _ _ H). lia.
Qed.

Lemma Wm_cw : forall Γ w, Wm (aworklist_cons_work Γ w) = Wwork (stv (awl_to_aenv Γ)) w + Wl (stv (awl_to_aenv Γ)) Γ.
Proof. reflexivity. Qed.
Lemma Wl_cw : forall St Γ w, Wl St (aworklist_cons_work Γ w) = Wwork St w + Wl St Γ.
Proof. reflexivity. Qed.
Lemma Wl_cv : forall St Γ X b, Wl St (aworklist_cons_var Γ X b) = Wl St Γ.
Proof. reflexivity. Qed.
Lemma Wwork_ext : forall St St' w, St [=] St' -> Wwork St w = Wwork St' w.
Proof.
  intros. pose proof (Wl_ext St St' (aworklist_cons_work aworklist_empty w) H).
  rewrite !Wl_cw in H0. unfold Wl in H0. cbn [wl_sum] in H0. lia.
Qed.
Lemma Wm_cv : forall Γ X b, Wm (aworklist_cons_var Γ X b) = Wl (stv (awl_to_aenv (aworklist_cons_var Γ X b))) Γ.
Proof. reflexivity. Qed.

(* ===== subtyping rules ===== *)

Lemma m_sub_rm : forall Γ A B, ltU (Fm Γ) (Fm (aworklist_cons_work Γ (work_sub A B))).
Proof.
  intros. apply dec_Sz; try (rewrite Wm_cw; unfold Wm; lia); msimp; intros; try lia.
Qed.

Lemma W_arrow : forall St A1 A2 B1 B2,
  Wwork St (work_sub B2 A2) + Wwork St (work_sub A1 B1) <= Wwork St (work_sub (typ_arrow B1 B2) (typ_arrow A1 A2)).
Proof.
  intros. unfold Wwork, bet. simpl.
  pose proof (harr_le_rr St A1). pose proof (harr_le_rr St A2).
  pose proof (harr_le_rr St B1). pose proof (harr_le_rr St B2).
  pose proof (harr_le1 St A1). pose proof (harr_le1 St A2).
  pose proof (harr_le1 St B1). pose proof (harr_le1 St B2).
  pose proof (isv_le1 St A1). pose proof (isv_le1 St A2).
  pose proof (isv_le1 St B1). pose proof (isv_le1 St B2).
  destruct (rr St B1 + rr St B2) eqn:E1; destruct (rr St A1 + rr St A2) eqn:E2; nia.
Qed.

Lemma m_subarrow : forall Γ A1 A2 B1 B2,
  ltU (Fm (aworklist_cons_work (aworklist_cons_work Γ (work_sub A1 B1)) (work_sub B2 A2)))
      (Fm (aworklist_cons_work Γ (work_sub (typ_arrow B1 B2) (typ_arrow A1 A2)))).
Proof.
  intros. apply dec_Sz; try (msimp; intros; lia).
  rewrite !Wm_cw. cbn [awl_to_aenv]. rewrite Wl_cw.
  pose proof (W_arrow (stv (awl_to_aenv Γ)) A1 A2 B1 B2). lia.
Qed.

Lemma m_alll : forall Γ A B X, X `notin` stv (awl_to_aenv Γ) ->
  ltU (Fm (aworklist_cons_work (aworklist_cons_var Γ X abind_etvar_empty) (work_sub (open_typ_wrt_typ B (typ_var_f X)) A)))
      (Fm (aworklist_cons_work Γ (work_sub (typ_all B) A))).
Proof.
  intros. apply dec_W; try (msimp; intros; lia).
  - rewrite !Wm_cw. cbn [awl_to_aenv stv one app]. rewrite Wl_cv.
    cut (Wwork (stv (awl_to_aenv Γ)) (work_sub (open_typ_wrt_typ B (typ_var_f X)) A) <
         Wwork (stv (awl_to_aenv Γ)) (work_sub (typ_all B) A)). lia.
    set (St := stv (awl_to_aenv Γ)).
    pose proof (rr_open_etvar St X B 0 H). unfold open_typ_wrt_typ.
    unfold Wwork, bet. cbn [rr isv harr].
    pose proof (harr_le1 St A). pose proof (isv_le1 St A).
    pose proof (harr_le1 St (open_typ_wrt_typ_rec 0 ` X B)).
    pose proof (isv_le1 St (open_typ_wrt_typ_rec 0 ` X B)).
    nia.
Qed.

Lemma m_all : forall Γ A B X, X `notin` ftv_wl Γ \u ftvar_in_typ A \u ftvar_in_typ B ->
  ltU (Fm (aworklist_cons_work (aworklist_cons_var Γ X abind_stvar_empty)
             (work_sub (open_typ_wrt_typ B (typ_var_f X)) (open_typ_wrt_typ A (typ_var_f X)))))
      (Fm (aworklist_cons_work Γ (work_sub (typ_all B) (typ_all A)))).
Proof.
  intros. apply dec_W; try (msimp; intros; lia).
  - rewrite !Wm_cw. cbn [awl_to_aenv stv one app]. rewrite Wl_cv.
    set (St := stv (awl_to_aenv Γ)).
    assert (Hs : singleton X `union` St [=] add X St) by fsetdec.
    rewrite (Wl_ext _ _ Γ Hs). rewrite Wl_fresh by fsetdec.
    rewrite (Wwork_ext _ _ _ Hs).
    cut (Wwork (add X St) (work_sub (open_typ_wrt_typ B (typ_var_f X)) (open_typ_wrt_typ A (typ_var_f X))) <
         Wwork St (work_sub (typ_all B) (typ_all A))). lia.
    unfold Wwork, bet, open_typ_wrt_typ.
    rewrite !rr_open_stvar by fsetdec. cbn [rr isv harr].
    pose proof (harr_le1 (add X St) (open_typ_wrt_typ_rec 0 ` X A)). pose proof (isv_le1 (add X St) (open_typ_wrt_typ_rec 0 ` X A)).
    pose proof (harr_le1 (add X St) (open_typ_wrt_typ_rec 0 ` X B)).
    pose proof (isv_le1 (add X St) (open_typ_wrt_typ_rec 0 ` X B)).
    nia.
Qed.

Lemma bet_le1 : forall St A B, bet St A B <= 1.
Proof.
  intros. unfold bet. destruct A; destruct B; simpl; try lia;
  repeat match goal with |- context [AtomSetProperties.In_dec ?X ?S] => destruct (AtomSetProperties.In_dec X S) end;
  try lia;
  repeat match goal with |- context [match ?t with 0 => _ | S _ => _ end] => destruct t end; lia.
Qed.

Lemma m_inter1 : forall Γ A B1 B2,
  ltU (Fm (aworklist_cons_work (aworklist_cons_work Γ (work_sub A B1)) (work_sub A B2)))
      (Fm (aworklist_cons_work Γ (work_sub A (typ_intersection B1 B2)))).
Proof.
  intros. apply dec_W; try (msimp; intros; lia).
  rewrite !Wm_cw. cbn [awl_to_aenv]. rewrite Wl_cw.
  set (St := stv (awl_to_aenv Γ)).
  pose proof (bet_le1 St A B1). pose proof (bet_le1 St A B2).
  unfold Wwork. cbn [rr]. unfold bet at 3. cbn [isv harr]. nia.
Qed.

Lemma m_union3 : forall Γ A B1 B2,
  ltU (Fm (aworklist_cons_work (aworklist_cons_work Γ (work_sub B1 A)) (work_sub B2 A)))
      (Fm (aworklist_cons_work Γ (work_sub (typ_union B1 B2) A))).
Proof.
  intros. apply dec_W; try (msimp; intros; lia).
  rewrite !Wm_cw. cbn [awl_to_aenv]. rewrite Wl_cw.
  set (St := stv (awl_to_aenv Γ)).
  pose proof (bet_le1 St B1 A). pose proof (bet_le1 St B2 A).
  unfold Wwork. cbn [rr]. unfold bet at 3. cbn [isv harr]. nia.
Qed.

Lemma m_choose_l : forall Γ A B C, rr (stv (awl_to_aenv Γ)) C > rr (stv (awl_to_aenv Γ)) B ->
  bet (stv (awl_to_aenv Γ)) C A = 0 ->
  ltU (Fm (aworklist_cons_work Γ (work_sub B A))) (Fm (aworklist_cons_work Γ (work_sub C A))).
Proof.
  intros. apply dec_W; try (msimp; intros; lia).
  rewrite !Wm_cw.
  set (St := stv (awl_to_aenv Γ)) in *.
  pose proof (bet_le1 St B A).
  unfold Wwork. nia.
Qed.

Lemma m_choose_r : forall Γ A B C, rr (stv (awl_to_aenv Γ)) C > rr (stv (awl_to_aenv Γ)) B ->
  bet (stv (awl_to_aenv Γ)) A C = 0 ->
  ltU (Fm (aworklist_cons_work Γ (work_sub A B))) (Fm (aworklist_cons_work Γ (work_sub A C))).
Proof.
  intros. apply dec_W; try (msimp; intros; lia).
  rewrite !Wm_cw.
  set (St := stv (awl_to_aenv Γ)) in *.
  pose proof (bet_le1 St A B).
  unfold Wwork. nia.
Qed.

Lemma m_inter2 : forall Γ A B1 B2,
  ltU (Fm (aworklist_cons_work Γ (work_sub B1 A))) (Fm (aworklist_cons_work Γ (work_sub (typ_intersection B1 B2) A))).
Proof. intros. apply m_choose_l; simpl; auto. lia. unfold bet. simpl. lia. Qed.
Lemma m_inter3 : forall Γ A B1 B2,
  ltU (Fm (aworklist_cons_work Γ (work_sub B2 A))) (Fm (aworklist_cons_work Γ (work_sub (typ_intersection B1 B2) A))).
Proof. intros. apply m_choose_l; simpl; auto. lia. unfold bet. simpl. lia. Qed.
Lemma m_union1 : forall Γ B A1 A2,
  ltU (Fm (aworklist_cons_work Γ (work_sub B A1))) (Fm (aworklist_cons_work Γ (work_sub B (typ_union A1 A2)))).
Proof. intros. apply m_choose_r; simpl; auto. lia. unfold bet. simpl. lia. Qed.
Lemma m_union2 : forall Γ B A1 A2,
  ltU (Fm (aworklist_cons_work Γ (work_sub B A2))) (Fm (aworklist_cons_work Γ (work_sub B (typ_union A1 A2)))).
Proof. intros. apply m_choose_r; simpl; auto. lia. unfold bet. simpl. lia. Qed.

Lemma rr_vars0 : forall St X1 X2, X1 `notin` St -> X2 `notin` St -> rr St (typ_arrow (typ_var_f X1) (typ_var_f X2)) = 0.
Proof.
  intros. simpl. destruct (AtomSetProperties.In_dec X1 St); destruct (AtomSetProperties.In_dec X2 St); auto; fsetdec.
Qed.

Lemma m_split_sub : forall Γ X A1 A2 X1 X2 G1 G2 w,
  (w = work_sub (typ_var_f X) (typ_arrow A1 A2) \/ w = work_sub (typ_arrow A1 A2) (typ_var_f X)) ->
  X `notin` stv (awl_to_aenv Γ) -> X1 `notin` stv (awl_to_aenv Γ) -> X2 `notin` stv (awl_to_aenv Γ) ->
  rr (stv (awl_to_aenv Γ)) (typ_arrow A1 A2) > 0 ->
  aworklist_subst (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty) w)
    X (typ_arrow (typ_var_f X1) (typ_var_f X2)) G1 G2 ->
  ltU (Fm (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X G2) G1))
      (Fm (aworklist_cons_work Γ w)).
Proof.
  intros Γ X A1 A2 X1 X2 G1 G2 w Hw HX HX1 HX2 Hr Hs.
  set (M := typ_arrow (typ_var_f X1) (typ_var_f X2)) in *.
  set (I := aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty) w) in *.
  destruct (subst_meas _ _ _ _ _ Hs) as [HE [HJ HET]]; auto.
  apply dec_W.
  - intros k. rewrite HE. unfold I. msimp. auto.
  - rewrite HJ. unfold I. msimp. lia.
  - assert (HSt : stv (awl_to_aenv I) = stv (awl_to_aenv Γ)) by reflexivity.
    rewrite (subst_W _ _ _ _ _ Hs). rewrite HSt.
    set (St := stv (awl_to_aenv Γ)) in *.
    destruct (aws_cons_work _ _ _ _ _ _ Hs) as [G2' [? Hs']]. subst G2.
    assert (HM : rr St M = 0) by (apply rr_vars0; auto).
    pose proof (Wl_subst St M X G2' HM HX).
    pose proof (aws_sum (fun _ _ => 0) (Wwork St) _ _ _ _ _ Hs'). fold (Wl St G2') (Wl St G1) in H0.
    cbn [wl_sum] in H0. fold (Wl St Γ) in H0.
    cbn [subst_typ_in_aworklist]. rewrite Wl_cw. rewrite Wm_cw. fold St.
    assert (Wwork St (subst_typ_in_work M X w) < Wwork St w).
    { destruct Hw; subst w; cbn [subst_typ_in_work]; rewrite subst_var_self;
      unfold Wwork, bet; rewrite rr_subst by auto;
      assert (harr St M = 0) by (unfold M; unfold harr; rewrite rr_vars0; auto);
      assert (isv St M = 0) by reflexivity;
      assert (harr St (typ_arrow A1 A2) = 1) by (unfold harr; destruct (rr St (typ_arrow A1 A2)); lia);
      assert (isv St (typ_var_f X) = 1) by (simpl; destruct (AtomSetProperties.In_dec X St); auto; fsetdec);
      assert (isv St (typ_arrow A1 A2) = 0) by reflexivity;
      assert (harr St (typ_var_f X) = 0) by reflexivity;
      rewrite ?H1, ?H2, ?H3, ?H4, ?H5, ?H6, HM; nia. }
    lia.
Qed.

Lemma m_etvarmono : forall Γ X A G1 G2 w,
  (forall k, Ework k w = 0) -> Jwork w = 0 ->
  a_mono_typ (awl_to_aenv Γ) A -> uniq (awl_to_aenv Γ) -> X `notin` stv (awl_to_aenv Γ) ->
  aworklist_subst Γ X A G1 G2 ->
  ltU (Fm (awl_app (subst_typ_in_aworklist A X G2) G1)) (Fm (aworklist_cons_work Γ w)).
Proof.
  intros. destruct (mono_facts _ _ H1 H2) as [Hr [Hc [Hg _]]].
  destruct (subst_meas _ _ _ _ _ H4) as [HE [HJ HET]]; auto.
  apply dec_ET.
  - intros k. rewrite HE. msimp. rewrite H. auto.
  - rewrite HJ. msimp. lia.
  - pose proof (subst_W_le _ _ _ _ _ H4 Hr H3). rewrite Wm_cw. assert (Wm Γ = Wl (stv (awl_to_aenv Γ)) Γ) by reflexivity. lia.
  - msimp. unfold ETm in HET. lia.
Qed.

(* ===== checking rules ===== *)

Ltac solve_E lvl := apply dec_E with (k := lvl); msimp;
  unfold open_exp_wrt_exp, open_exp_wrt_typ in *; rewrite ?esz_open_exp, ?esz_open_typ;
  [solve_ind | intros; solve_ind].

Lemma m_chk_sub : forall Γ e A,
  ltU (Fm (aworklist_cons_work Γ (work_infer e (conts_sub A)))) (Fm (aworklist_cons_work Γ (work_check e A))).
Proof. intros. pose proof (cw_ge2 A). solve_E (esz e). Qed.

Lemma m_chk_absarrow : forall Γ e A1 A2 x,
  ltU (Fm (aworklist_cons_work (aworklist_cons_var Γ x (abind_var_typ A1)) (work_check (open_exp_wrt_exp e (exp_var_f x)) A2)))
      (Fm (aworklist_cons_work Γ (work_check (exp_abs e) (typ_arrow A1 A2)))).
Proof. intros. pose proof (cw_ge2 A2). solve_E (S (esz e)). Qed.

Lemma m_chk_abstop : forall Γ e x,
  ltU (Fm (aworklist_cons_work (aworklist_cons_var Γ x (abind_var_typ typ_bot)) (work_check (open_exp_wrt_exp e (exp_var_f x)) typ_top)))
      (Fm (aworklist_cons_work Γ (work_check (exp_abs e) typ_top))).
Proof. intros. solve_E (S (esz e)). Qed.

Lemma m_chk_inter : forall Γ e A1 A2,
  ltU (Fm (aworklist_cons_work (aworklist_cons_work Γ (work_check e A1)) (work_check e A2)))
      (Fm (aworklist_cons_work Γ (work_check e (typ_intersection A1 A2)))).
Proof. intros. solve_E (esz e). Qed.

Lemma m_chk_union1 : forall Γ e A1 A2,
  ltU (Fm (aworklist_cons_work Γ (work_check e A1))) (Fm (aworklist_cons_work Γ (work_check e (typ_union A1 A2)))).
Proof. intros. pose proof (cw_ge2 A2). solve_E (esz e). Qed.

Lemma m_chk_union2 : forall Γ e A1 A2,
  ltU (Fm (aworklist_cons_work Γ (work_check e A2))) (Fm (aworklist_cons_work Γ (work_check e (typ_union A1 A2)))).
Proof. intros. pose proof (cw_ge2 A1). solve_E (esz e). Qed.

Lemma m_chk_absetvar : forall Γ e X x X1 X2 G1 G2,
  aworklist_subst (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty) x (abind_var_typ (typ_var_f X1)))
     (work_check (open_exp_wrt_exp e (exp_var_f x)) (typ_var_f X2))) X (typ_arrow (typ_var_f X1) (typ_var_f X2)) G1 G2 ->
  ltU (Fm (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X G2) G1))
      (Fm (aworklist_cons_work Γ (work_check (exp_abs e) (typ_var_f X)))).
Proof.
  intros. destruct (subst_meas _ _ _ _ _ H) as [HE _]; auto.
  apply dec_E with (k := S (esz e)); intros; rewrite HE; msimp;
  unfold open_exp_wrt_exp; rewrite esz_open_exp; solve_ind.
Qed.

(* ===== inference rules ===== *)

Lemma m_inf_var : forall Γ x cs A,
  ltU (Fm (aworklist_cons_work Γ (work_applys cs A))) (Fm (aworklist_cons_work Γ (work_infer (exp_var_f x) cs))).
Proof. intros. solve_E 1. Qed.

Lemma m_inf_unit : forall Γ cs,
  ltU (Fm (aworklist_cons_work Γ (work_applys cs typ_unit))) (Fm (aworklist_cons_work Γ (work_infer exp_unit cs))).
Proof. intros. solve_E 1. Qed.

Lemma m_inf_anno : forall Γ e A cs,
  ltU (Fm (aworklist_cons_work (aworklist_cons_work Γ (work_applys cs A)) (work_check e A)))
      (Fm (aworklist_cons_work Γ (work_infer (exp_anno e A) cs))).
Proof. intros. solve_E (S (esz e)). Qed.

Lemma m_inf_tabs : forall Γ e A cs X,
  ltU (Fm (aworklist_cons_work (aworklist_cons_var (aworklist_cons_work Γ (work_applys cs (typ_all A))) X abind_tvar_empty)
            (work_check (open_exp_wrt_typ e (typ_var_f X)) (open_typ_wrt_typ A (typ_var_f X)))))
      (Fm (aworklist_cons_work Γ (work_infer (exp_tabs (exp_anno e A)) cs))).
Proof. intros. solve_E (S (S (esz e))). Qed.

Lemma m_inf_abs_mono : forall Γ e cs x X1 X2,
  ltU (Fm (aworklist_cons_work (aworklist_cons_var (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
              (work_applys cs (typ_arrow (typ_var_f X1) (typ_var_f X2)))) x (abind_var_typ (typ_var_f X1)))
            (work_check (open_exp_wrt_exp e (exp_var_f x)) (typ_var_f X2))))
      (Fm (aworklist_cons_work Γ (work_infer (exp_abs e) cs))).
Proof. intros. solve_E (S (esz e)). Qed.

Lemma m_inf_app : forall Γ e1 e2 cs,
  ltU (Fm (aworklist_cons_work Γ (work_infer e1 (conts_infabs (contd_infapp e2 cs)))))
      (Fm (aworklist_cons_work Γ (work_infer (exp_app e1 e2) cs))).
Proof. intros. pose proof (esz_pos e1). pose proof (esz_pos e2). solve_E (S (esz e1 + esz e2)). Qed.

Lemma m_inf_tapp : forall Γ e B cs,
  ltU (Fm (aworklist_cons_work Γ (work_infer e (conts_inftapp B cs))))
      (Fm (aworklist_cons_work Γ (work_infer (exp_tapp e B) cs))).
Proof. intros. solve_E (S (esz e)). Qed.

Lemma m_infapp : forall Γ A B e cs,
  ltU (Fm (aworklist_cons_work (aworklist_cons_work Γ (work_applys cs B)) (work_check e A)))
      (Fm (aworklist_cons_work Γ (work_infapp A B e cs))).
Proof. intros. solve_E (S (esz e)). Qed.

(* ===== J rules ===== *)

Lemma Jm_cw : forall Γ w, Jm (aworklist_cons_work Γ w) = Jwork w + Jm Γ.
Proof. reflexivity. Qed.
Lemma Jm_cv : forall Γ X b, Jm (aworklist_cons_var Γ X b) = Jm Γ.
Proof. reflexivity. Qed.
Lemma Em_cw : forall Γ w k, Em (aworklist_cons_work Γ w) k = Ework k w + Em Γ k.
Proof. reflexivity. Qed.
Lemma Em_cv : forall Γ X b k, Em (aworklist_cons_var Γ X b) k = Em Γ k.
Proof. reflexivity. Qed.

Lemma dec_J1 : forall Γ w w', (forall k, Ework k w' = Ework k w) -> Jwork w' < Jwork w ->
  ltU (Fm (aworklist_cons_work Γ w')) (Fm (aworklist_cons_work Γ w)).
Proof.
  intros. apply dec_J. intros k. rewrite !Em_cw. rewrite H. auto. rewrite !Jm_cw. lia.
Qed.

Lemma m_infabs_arr : forall Γ A B cd,
  ltU (Fm (aworklist_cons_work Γ (work_applyd cd A B))) (Fm (aworklist_cons_work Γ (work_infabs (typ_arrow A B) cd))).
Proof. intros. apply dec_J1; simpl; auto. Qed.

Lemma m_infabs_bot : forall Γ cd,
  ltU (Fm (aworklist_cons_work Γ (work_infabs (typ_arrow typ_top typ_bot) cd))) (Fm (aworklist_cons_work Γ (work_infabs typ_bot cd))).
Proof. intros. apply dec_J1; simpl; auto. Qed.

Lemma m_infabs_all : forall Γ A cd X,
  ltU (Fm (aworklist_cons_work (aworklist_cons_var Γ X abind_etvar_empty) (work_infabs (open_typ_wrt_typ A (typ_var_f X)) cd)))
      (Fm (aworklist_cons_work Γ (work_infabs (typ_all A) cd))).
Proof.
  intros. apply dec_J.
  - intros k. rewrite !Em_cw, Em_cv. auto.
  - rewrite !Jm_cw, Jm_cv. cbn [Jwork sg]. unfold open_typ_wrt_typ. rewrite sg_open_var. lia.
Qed.

Lemma m_infabs_inter1 : forall Γ A1 A2 cd,
  ltU (Fm (aworklist_cons_work Γ (work_infabs A1 cd))) (Fm (aworklist_cons_work Γ (work_infabs (typ_intersection A1 A2) cd))).
Proof. intros. apply dec_J1; simpl; auto. lia. Qed.
Lemma m_infabs_inter2 : forall Γ A1 A2 cd,
  ltU (Fm (aworklist_cons_work Γ (work_infabs A2 cd))) (Fm (aworklist_cons_work Γ (work_infabs (typ_intersection A1 A2) cd))).
Proof. intros. apply dec_J1; simpl; auto. lia. Qed.
Lemma m_infabs_union : forall Γ A1 A2 cd,
  ltU (Fm (aworklist_cons_work Γ (work_infabs A1 (contd_infabsunion A2 cd)))) (Fm (aworklist_cons_work Γ (work_infabs (typ_union A1 A2) cd))).
Proof. intros. apply dec_J1; simpl; auto. lia. Qed.
Lemma m_infabsunion : forall Γ B1 C1 A2 cd,
  ltU (Fm (aworklist_cons_work Γ (work_infabs A2 (contd_unioninfabs B1 C1 cd)))) (Fm (aworklist_cons_work Γ (work_infabsunion B1 C1 A2 cd))).
Proof. intros. apply dec_J1; simpl; auto. lia. Qed.
Lemma m_unioninfabs : forall Γ B1 C1 B2 C2 cd,
  ltU (Fm (aworklist_cons_work Γ (work_applyd cd (typ_intersection B1 B2) (typ_union C1 C2)))) (Fm (aworklist_cons_work Γ (work_unioninfabs B1 C1 B2 C2 cd))).
Proof. intros. apply dec_J1; simpl; auto. Qed.

Lemma m_infabs_etvar : forall Γ X cd X1 X2 G1 G2,
  aworklist_subst (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
     (work_infabs (typ_arrow (typ_var_f X1) (typ_var_f X2)) cd)) X (typ_arrow (typ_var_f X1) (typ_var_f X2)) G1 G2 ->
  ltU (Fm (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X G2) G1))
      (Fm (aworklist_cons_work Γ (work_infabs (typ_var_f X) cd))).
Proof.
  intros. destruct (subst_meas _ _ _ _ _ H) as [HE [HJ _]]; auto.
  apply dec_J.
  - intros k. rewrite HE. rewrite !Em_cw, !Em_cv. auto.
  - rewrite !Jm_cw, !Jm_cv in HJ. rewrite Jm_cw. cbn [Jwork sg] in *. lia.
Qed.

Lemma m_inftapp_all : forall Γ A B cs,
  ltU (Fm (aworklist_cons_work Γ (work_applys cs (open_typ_wrt_typ A B)))) (Fm (aworklist_cons_work Γ (work_inftapp (typ_all A) B cs))).
Proof.
  intros. apply dec_J1. reflexivity.
  cbn [Jwork sg]. pose proof (sg_open_le A B 0). unfold open_typ_wrt_typ.
  pose proof (Kc_mono cs (sg (open_typ_wrt_typ_rec 0 B A)) (S (sg A) * (1 + sg B)) ltac:(nia)). lia.
Qed.

Lemma m_inftapp_bot : forall Γ B cs,
  ltU (Fm (aworklist_cons_work Γ (work_applys cs typ_bot))) (Fm (aworklist_cons_work Γ (work_inftapp typ_bot B cs))).
Proof.
  intros. apply dec_J1. reflexivity.
  cbn [Jwork sg]. pose proof (Kc_mono cs 2 (2 * (1 + sg B)) ltac:(nia)). lia.
Qed.

Lemma m_inftapp_inter1 : forall Γ A1 A2 B cs,
  ltU (Fm (aworklist_cons_work Γ (work_inftapp A1 B cs))) (Fm (aworklist_cons_work Γ (work_inftapp (typ_intersection A1 A2) B cs))).
Proof.
  intros. apply dec_J1. reflexivity.
  cbn [Jwork sg]. pose proof (Kc_mono cs (sg A1 * (1 + sg B)) (S (sg A1 + sg A2) * (1 + sg B)) ltac:(nia)). lia.
Qed.

Lemma m_inftapp_inter2 : forall Γ A1 A2 B cs,
  ltU (Fm (aworklist_cons_work Γ (work_inftapp A2 B cs))) (Fm (aworklist_cons_work Γ (work_inftapp (typ_intersection A1 A2) B cs))).
Proof.
  intros. apply dec_J1. reflexivity.
  cbn [Jwork sg]. pose proof (Kc_mono cs (sg A2 * (1 + sg B)) (S (sg A1 + sg A2) * (1 + sg B)) ltac:(nia)). lia.
Qed.

Lemma m_inftapp_union : forall Γ A1 A2 B cs,
  ltU (Fm (aworklist_cons_work Γ (work_inftapp A1 B (conts_inftappunion A2 B cs))))
      (Fm (aworklist_cons_work Γ (work_inftapp (typ_union A1 A2) B cs))).
Proof.
  intros. apply dec_J1. reflexivity.
  cbn [Jwork sg Kc].
  pose proof (Kc_mono cs (5 + sg A1 * (1 + sg B) + sg A2 * (1 + sg B)) ((5 + sg A1 + sg A2) * (1 + sg B)) ltac:(nia)). lia.
Qed.

Lemma m_inftappunion : forall Γ C1 A2 B cs,
  ltU (Fm (aworklist_cons_work Γ (work_inftapp A2 B (conts_unioninftapp C1 cs))))
      (Fm (aworklist_cons_work Γ (work_inftappunion C1 A2 B cs))).
Proof.
  intros. apply dec_J1. reflexivity.
  cbn [Jwork sg Kc]. lia.
Qed.

Lemma m_unioninftapp : forall Γ C1 C2 cs,
  ltU (Fm (aworklist_cons_work Γ (work_applys cs (typ_union C1 C2))))
      (Fm (aworklist_cons_work Γ (work_unioninftapp C1 C2 cs))).
Proof.
  intros. apply dec_J1. reflexivity.
  cbn [Jwork sg Kc]. lia.
Qed.

Lemma m_applys : forall Γ cs A w, apply_conts cs A w ->
  ltU (Fm (aworklist_cons_work Γ w)) (Fm (aworklist_cons_work Γ (work_applys cs A))).
Proof.
  intros. apply dec_J1; destruct H; intros; cbn [Jwork Kc Ework]; auto; lia.
Qed.

Lemma m_applyd : forall Γ cd A B w, apply_contd cd A B w ->
  ltU (Fm (aworklist_cons_work Γ w)) (Fm (aworklist_cons_work Γ (work_applyd cd A B))).
Proof.
  intros. apply dec_J1; destruct H; intros; cbn [Jwork hd Ework Econtd]; auto; lia.
Qed.

Lemma m_gc : forall Γ X b, Inv (aworklist_cons_var Γ X b) ->
  ltU (Fm Γ) (Fm (aworklist_cons_var Γ X b)).
Proof.
  intros Γ X b [Hu Hs]. simpl in Hs. destruct Hs as [_ Hs].
  apply uniq_cons_inv in Hu. destruct Hu as [Hu Hn].
  apply dec_Sz.
  - intros k. rewrite Em_cv. auto.
  - rewrite Jm_cv. auto.
  - rewrite Wm_cv. unfold Wm. destruct b; cbn [awl_to_aenv stv one app]; auto.
    pose proof (Scoped_ftv_wl Γ Hs). pose proof (tdom_dom (awl_to_aenv Γ)).
    assert (Hs' : singleton X `union` stv (awl_to_aenv Γ) [=] add X (stv (awl_to_aenv Γ))) by fsetdec.
    rewrite (Wl_ext _ _ Γ Hs'). rewrite Wl_fresh; auto; try fsetdec.
  - unfold ETm. cbn [wl_sum]. lia.
  - unfold Szm. cbn [wl_sum]. lia.
Qed.
(* ===== P8 ===== *)

Lemma inv_hd1 : forall Γ w w', Inv (aworklist_cons_work Γ w) -> ftv_work w' [<=] ftv_work w ->
  Inv (aworklist_cons_work Γ w').
Proof. unfold Inv; simpl; intros. destruct H as [? [? ?]]. repeat split; auto. fsetdec. Qed.

Lemma inv_hd1' : forall Γ w w', Inv (aworklist_cons_work Γ w) -> ftv_work w' [<=] tdom (awl_to_aenv Γ) ->
  Inv (aworklist_cons_work Γ w').
Proof. unfold Inv; simpl; intros. destruct H as [? [? ?]]. repeat split; auto. Qed.

Lemma inv_hd2 : forall Γ w w1 w2, Inv (aworklist_cons_work Γ w) ->
  ftv_work w1 [<=] ftv_work w -> ftv_work w2 [<=] ftv_work w ->
  Inv (aworklist_cons_work (aworklist_cons_work Γ w1) w2).
Proof. unfold Inv; simpl; intros. destruct H as [? [? ?]]. repeat split; auto; fsetdec. Qed.

Lemma Inv_tail : forall Γ w, Inv (aworklist_cons_work Γ w) -> Inv Γ.
Proof. unfold Inv; simpl; intros. destruct H as [? [? ?]]. split; auto. Qed.

Lemma Inv_gc : forall Γ X b, Inv (aworklist_cons_var Γ X b) -> Inv Γ.
Proof. unfold Inv; simpl; intros. destruct H as [? [? ?]]. split; auto. apply uniq_cons_inv in H. tauto. Qed.

Lemma Inv_ftv : forall Γ w, Inv (aworklist_cons_work Γ w) -> ftv_work w [<=] tdom (awl_to_aenv Γ).
Proof. unfold Inv; simpl; intros. tauto. Qed.

Lemma Inv_uniq : forall Γ, Inv Γ -> uniq (awl_to_aenv Γ).
Proof. unfold Inv; intros; tauto. Qed.

Lemma binds_var_scoped : forall Γ x A, Scoped Γ -> binds x (abind_var_typ A) (awl_to_aenv Γ) ->
  ftvar_in_typ A [<=] tdom (awl_to_aenv Γ).
Proof.
  induction Γ; simpl; intros.
  - inversion H0.
  - destruct H. destruct ab; simpl in *; destruct H0 as [H0|H0];
    try (inversion H0; fail);
    try (inversion H0; subst; fsetdec);
    specialize (IHΓ _ _ H1 H0); fsetdec.
  - destruct H. eauto.
Qed.

Lemma ftv_apply_conts : forall cs A w, apply_conts cs A w -> ftv_work w [<=] ftv_work (work_applys cs A).
Proof. intros. destruct H; simpl; fsetdec. Qed.

Lemma ftv_apply_contd : forall cd A B w, apply_contd cd A B w -> ftv_work w [<=] ftv_work (work_applyd cd A B).
Proof. intros. destruct H; simpl; fsetdec. Qed.

(* binder-introducing rules *)

Ltac inv_pre := unfold Inv in *; simpl in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end.

Ltac inv_goal := match goal with
  | |- uniq ((_, _) :: _) => apply uniq_push; inv_goal
  | |- uniq (_ ~ _ ++ _) => apply uniq_push; inv_goal
  | |- uniq _ => auto
  | |- _ `notin` _ => simpl; fsetdec
  | |- _ [<=] _ => simpl; fsetdec
  | |- Scoped _ => auto
  | |- _ => idtac
  end.
Ltac inv_fin := repeat split; inv_goal.

Lemma inv_alll : forall Γ A B X, Inv (aworklist_cons_work Γ (work_sub (typ_all B) A)) ->
  X `notin` dom (awl_to_aenv Γ) ->
  Inv (aworklist_cons_work (aworklist_cons_var Γ X abind_etvar_empty) (work_sub (open_typ_wrt_typ B (typ_var_f X)) A)).
Proof.
  intros. inv_pre. pose proof (ftv_open_upper B (typ_var_f X)). simpl in *.
  inv_fin.
Qed.

Lemma inv_all : forall Γ A B X, Inv (aworklist_cons_work Γ (work_sub (typ_all B) (typ_all A))) ->
  X `notin` dom (awl_to_aenv Γ) ->
  Inv (aworklist_cons_work (aworklist_cons_var Γ X abind_stvar_empty)
        (work_sub (open_typ_wrt_typ B (typ_var_f X)) (open_typ_wrt_typ A (typ_var_f X)))).
Proof.
  intros. inv_pre. pose proof (ftv_open_upper B (typ_var_f X)). pose proof (ftv_open_upper A (typ_var_f X)). simpl in *.
  inv_fin.
Qed.

Lemma inv_split_input : forall Γ w X1 X2, Inv (aworklist_cons_work Γ w) ->
  X1 `notin` dom (awl_to_aenv Γ) -> X2 `notin` dom (awl_to_aenv Γ) -> X1 <> X2 ->
  Inv (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty) w).
Proof.
  intros. inv_pre. inv_fin.
Qed.

Lemma inv_chk_absarrow : forall Γ e A1 A2 x, Inv (aworklist_cons_work Γ (work_check (exp_abs e) (typ_arrow A1 A2))) ->
  x `notin` dom (awl_to_aenv Γ) ->
  Inv (aworklist_cons_work (aworklist_cons_var Γ x (abind_var_typ A1)) (work_check (open_exp_wrt_exp e (exp_var_f x)) A2)).
Proof.
  intros. inv_pre. pose proof (ftv_exp_open_exp_rec_upper e (exp_var_f x) 0). unfold open_exp_wrt_exp. simpl in *.
  inv_fin.
Qed.

Lemma inv_chk_abstop : forall Γ e x, Inv (aworklist_cons_work Γ (work_check (exp_abs e) typ_top)) ->
  x `notin` dom (awl_to_aenv Γ) ->
  Inv (aworklist_cons_work (aworklist_cons_var Γ x (abind_var_typ typ_bot)) (work_check (open_exp_wrt_exp e (exp_var_f x)) typ_top)).
Proof.
  intros. inv_pre. pose proof (ftv_exp_open_exp_rec_upper e (exp_var_f x) 0). unfold open_exp_wrt_exp. simpl in *.
  inv_fin.
Qed.

Lemma inv_chk_absetvar_input : forall Γ e X x X1 X2,
  Inv (aworklist_cons_work Γ (work_check (exp_abs e) (typ_var_f X))) ->
  x `notin` dom (awl_to_aenv Γ) -> X1 `notin` dom (awl_to_aenv Γ) -> X2 `notin` dom (awl_to_aenv Γ) ->
  x <> X1 -> x <> X2 -> X1 <> X2 ->
  Inv (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty) x (abind_var_typ (typ_var_f X1)))
     (work_check (open_exp_wrt_exp e (exp_var_f x)) (typ_var_f X2))).
Proof.
  intros. inv_pre. pose proof (ftv_exp_open_exp_rec_upper e (exp_var_f x) 0). unfold open_exp_wrt_exp. simpl in *.
  inv_fin.
Qed.

Lemma inv_inf_tabs : forall Γ e A cs X, Inv (aworklist_cons_work Γ (work_infer (exp_tabs (exp_anno e A)) cs)) ->
  X `notin` dom (awl_to_aenv Γ) ->
  Inv (aworklist_cons_work (aworklist_cons_var (aworklist_cons_work Γ (work_applys cs (typ_all A))) X abind_tvar_empty)
        (work_check (open_exp_wrt_typ e (typ_var_f X)) (open_typ_wrt_typ A (typ_var_f X)))).
Proof.
  intros. inv_pre. pose proof (ftv_exp_open_typ_rec_upper e (typ_var_f X) 0). pose proof (ftv_open_upper A (typ_var_f X)).
  unfold open_exp_wrt_typ. simpl in *.
  inv_fin.
Qed.

Lemma inv_inf_abs_mono : forall Γ e cs x X1 X2, Inv (aworklist_cons_work Γ (work_infer (exp_abs e) cs)) ->
  x `notin` dom (awl_to_aenv Γ) -> X1 `notin` dom (awl_to_aenv Γ) -> X2 `notin` dom (awl_to_aenv Γ) ->
  x <> X1 -> x <> X2 -> X1 <> X2 ->
  Inv (aworklist_cons_work (aworklist_cons_var (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
              (work_applys cs (typ_arrow (typ_var_f X1) (typ_var_f X2)))) x (abind_var_typ (typ_var_f X1)))
            (work_check (open_exp_wrt_exp e (exp_var_f x)) (typ_var_f X2))).
Proof.
  intros. inv_pre. pose proof (ftv_exp_open_exp_rec_upper e (exp_var_f x) 0). unfold open_exp_wrt_exp. simpl in *.
  inv_fin.
Qed.

Lemma inv_infabs_all : forall Γ A cd X, Inv (aworklist_cons_work Γ (work_infabs (typ_all A) cd)) ->
  X `notin` dom (awl_to_aenv Γ) ->
  Inv (aworklist_cons_work (aworklist_cons_var Γ X abind_etvar_empty) (work_infabs (open_typ_wrt_typ A (typ_var_f X)) cd)).
Proof.
  intros. inv_pre. pose proof (ftv_open_upper A (typ_var_f X)). simpl in *.
  inv_fin.
Qed.
(* ===== P9 ===== *)

Definition DIH (Γ0 : aworklist) : Prop :=
  forall Γ', Inv Γ' -> ltU (Fm Γ') (Fm Γ0) -> a_wl_red Γ' \/ ~ a_wl_red Γ'.

Lemma dec_or : forall P Q : Prop, P \/ ~ P -> Q \/ ~ Q -> (P \/ Q) \/ ~ (P \/ Q).
Proof. tauto. Qed.

Lemma dec_iff : forall P Q : Prop, (P <-> Q) -> Q \/ ~ Q -> P \/ ~ P.
Proof. tauto. Qed.

Lemma stv_notin_dom : forall X Σ, X `notin` dom Σ -> X `notin` stv Σ.
Proof. intros. pose proof (stv_tdom Σ). pose proof (tdom_dom Σ). fsetdec. Qed.

Lemma etvar_not_stv : forall X Σ, binds X abind_etvar_empty Σ -> uniq Σ -> X `notin` stv Σ.
Proof.
  intros. intro. apply stv_binds in H1. pose proof (binds_unique _ _ _ _ _ H H1 H0). discriminate.
Qed.

Ltac fresh_facts N :=
  repeat match goal with
  | H : ?X `notin` N |- _ => fail
  end.

(* ====================== subtyping ====================== *)

Section Sub.
Variable Γ : aworklist.
Variable A B : typ.

Definition D_top := match B with typ_top => a_wl_red Γ | _ => False end.
Definition D_bot := match A with typ_bot => a_wl_red Γ | _ => False end.
Definition D_unit := match A, B with typ_unit, typ_unit => a_wl_red Γ | _, _ => False end.
Definition D_var := exists X, A = typ_var_f X /\ B = typ_var_f X /\ a_wl_red Γ.
Definition D_arrow := match A, B with
  | typ_arrow B1 B2, typ_arrow A1 A2 =>
      a_wl_red (aworklist_cons_work (aworklist_cons_work Γ (work_sub A1 B1)) (work_sub B2 A2))
  | _, _ => False end.
Definition D_alll := match A with
  | typ_all B1 => a_wneq_all (awl_to_aenv Γ) B /\
      exists L, forall X, X `notin` L ->
        a_wl_red (aworklist_cons_work (aworklist_cons_var Γ X abind_etvar_empty) (work_sub (open_typ_wrt_typ B1 (typ_var_f X)) B))
  | _ => False end.
Definition D_all := match A, B with
  | typ_all B1, typ_all A1 =>
      exists L, forall X, X `notin` L ->
        a_wl_red (aworklist_cons_work (aworklist_cons_var Γ X abind_stvar_empty)
                  (work_sub (open_typ_wrt_typ B1 (typ_var_f X)) (open_typ_wrt_typ A1 (typ_var_f X))))
  | _, _ => False end.

Definition Psplit (w:work) (X:typvar) (X1 X2:atom) : Prop :=
  forall G1 G2, aworklist_subst (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty) w)
                  X (typ_arrow (typ_var_f X1) (typ_var_f X2)) G1 G2 ->
     a_wl_red (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X G2) G1).

Definition D_arrow1 := match A, B with
  | typ_var_f X, typ_arrow A1 A2 =>
      binds X abind_etvar_empty (awl_to_aenv Γ) /\ ~ a_mono_typ (awl_to_aenv Γ) (typ_arrow A1 A2) /\
      exists L, forall X1, X1 `notin` L -> forall X2, X2 `notin` L `union` singleton X1 ->
        Psplit (work_sub (typ_var_f X) (typ_arrow A1 A2)) X X1 X2
  | _, _ => False end.
Definition D_arrow2 := match A, B with
  | typ_arrow A1 A2, typ_var_f X =>
      binds X abind_etvar_empty (awl_to_aenv Γ) /\ ~ a_mono_typ (awl_to_aenv Γ) (typ_arrow A1 A2) /\
      exists L, forall X1, X1 `notin` L -> forall X2, X2 `notin` L `union` singleton X1 ->
        Psplit (work_sub (typ_arrow A1 A2) (typ_var_f X)) X X1 X2
  | _, _ => False end.
Definition D_em1 := match B with
  | typ_var_f X => binds X abind_etvar_empty (awl_to_aenv Γ) /\ a_mono_typ (awl_to_aenv Γ) A /\
      X `notin` ftvar_in_typ A /\ exists G1 G2, aworklist_subst Γ X A G1 G2 /\
      a_wl_red (awl_app (subst_typ_in_aworklist A X G2) G1)
  | _ => False end.
Definition D_em2 := match A with
  | typ_var_f X => binds X abind_etvar_empty (awl_to_aenv Γ) /\ a_mono_typ (awl_to_aenv Γ) B /\
      X `notin` ftvar_in_typ B /\ exists G1 G2, aworklist_subst Γ X B G1 G2 /\
      a_wl_red (awl_app (subst_typ_in_aworklist B X G2) G1)
  | _ => False end.
Definition D_inter1 := match B with
  | typ_intersection B1 B2 => a_wl_red (aworklist_cons_work (aworklist_cons_work Γ (work_sub A B1)) (work_sub A B2))
  | _ => False end.
Definition D_inter2 := match A with
  | typ_intersection B1 B2 => a_wl_red (aworklist_cons_work Γ (work_sub B1 B))
  | _ => False end.
Definition D_inter3 := match A with
  | typ_intersection B1 B2 => a_wl_red (aworklist_cons_work Γ (work_sub B2 B))
  | _ => False end.
Definition D_union1 := match B with
  | typ_union A1 A2 => a_wl_red (aworklist_cons_work Γ (work_sub A A1))
  | _ => False end.
Definition D_union2 := match B with
  | typ_union A1 A2 => a_wl_red (aworklist_cons_work Γ (work_sub A A2))
  | _ => False end.
Definition D_union3 := match A with
  | typ_union B1 B2 => a_wl_red (aworklist_cons_work (aworklist_cons_work Γ (work_sub B1 B)) (work_sub B2 B))
  | _ => False end.

Definition D_sub := D_top \/ D_bot \/ D_unit \/ D_var \/ D_arrow \/ D_alll \/ D_all \/ D_arrow1 \/ D_arrow2 \/
  D_em1 \/ D_em2 \/ D_inter1 \/ D_inter2 \/ D_inter3 \/ D_union1 \/ D_union2 \/ D_union3.

End Sub.

Ltac solve_disj :=
  first [ left; solve [simpl; eauto 7]
        | right; solve_disj
        | solve [simpl; eauto 7] ].

Lemma inv_sub : forall Γ A B, a_wl_red (aworklist_cons_work Γ (work_sub A B)) -> D_sub Γ A B.
Proof.
  intros. unfold D_sub. inversion H; subst.
  - left. destruct A; simpl; auto.
  - right; left. simpl. auto.
  - do 2 right; left. simpl. auto.
  - do 3 right; left. unfold D_var. eauto.
  - do 4 right; left. simpl. auto.
  - do 5 right; left. simpl. eauto.
  - do 6 right; left. simpl. eauto.
  - do 7 right; left. simpl. unfold Psplit. eauto 7.
  - do 8 right; left. simpl. unfold Psplit. eauto 7.
  - do 9 right; left. simpl. eauto 10.
  - do 10 right; left. simpl. eauto 10.
  - do 11 right; left. simpl. auto.
  - do 12 right; left. simpl. auto.
  - do 13 right; left. simpl. auto.
  - do 14 right; left. simpl. auto.
  - do 15 right; left. simpl. auto.
  - do 16 right. simpl. auto.
Qed.

Lemma intro_sub : forall Γ A B, D_sub Γ A B -> a_wl_red (aworklist_cons_work Γ (work_sub A B)).
Proof.
  intros Γ A B H. unfold D_sub in H.
  destruct H as [H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]]]]]]].
  - unfold D_top in H. destruct B; try contradiction. apply a_wl_red__sub_top; auto.
  - unfold D_bot in H. destruct A; try contradiction. apply a_wl_red__sub_bot; auto.
  - unfold D_unit in H. destruct A; destruct B; try contradiction. apply a_wl_red__sub_unit; auto.
  - destruct H as [X [? [? ?]]]. subst. apply a_wl_red__sub_tvar; auto.
  - unfold D_arrow in H. destruct A; destruct B; try contradiction. apply a_wl_red__subarrow; auto.
  - unfold D_alll in H. destruct A; try contradiction. destruct H as [? [L ?]].
    apply a_wl_red__sub_alll with (L := L); auto.
  - unfold D_all in H. destruct A; destruct B; try contradiction. destruct H as [L ?].
    apply a_wl_red__sub_all with (L := L); auto.
  - unfold D_arrow1 in H. destruct A; destruct B; try contradiction. destruct H as [? [? [L ?]]].
    apply a_wl_red__sub_arrow1 with (L := L); auto.
  - unfold D_arrow2 in H. destruct A; destruct B; try contradiction. destruct H as [? [? [L ?]]].
    apply a_wl_red__sub_arrow2 with (L := L); auto.
  - unfold D_em1 in H. destruct B; try contradiction. destruct H as [? [? [? [G1 [G2 [? ?]]]]]].
    eapply a_wl_red__sub_etvarmono1; eauto.
  - unfold D_em2 in H. destruct A; try contradiction. destruct H as [? [? [? [G1 [G2 [? ?]]]]]].
    eapply a_wl_red__sub_etvarmono2; eauto.
  - unfold D_inter1 in H. destruct B; try contradiction. apply a_wl_red__sub_intersection1; auto.
  - unfold D_inter2 in H. destruct A; try contradiction. apply a_wl_red__sub_intersection2; auto.
  - unfold D_inter3 in H. destruct A; try contradiction. apply a_wl_red__sub_intersection3; auto.
  - unfold D_union1 in H. destruct B; try contradiction. apply a_wl_red__sub_union1; auto.
  - unfold D_union2 in H. destruct B; try contradiction. apply a_wl_red__sub_union2; auto.
  - unfold D_union3 in H. destruct A; try contradiction. apply a_wl_red__sub_union3; auto.
Qed.
(* ===== P10 ===== *)

Ltac ih_on IH G :=
  let Hr := fresh "Hr" in
  destruct (IH G) as [Hr|Hr].

Lemma notin_nm_dom : forall X Γ, X `notin` nm_wl Γ -> X `notin` dom (awl_to_aenv Γ).
Proof. intros. pose proof (dom_nm Γ). fsetdec. Qed.


Lemma IHtail : forall Γ A B, Inv (aworklist_cons_work Γ (work_sub A B)) -> DIH (aworklist_cons_work Γ (work_sub A B)) ->
  a_wl_red Γ \/ ~ a_wl_red Γ.
Proof. intros Γ A B HI IH. apply IH. eapply Inv_tail; eauto. apply m_sub_rm. Qed.

Lemma dec_D_top : forall Γ A B, Inv (aworklist_cons_work Γ (work_sub A B)) -> DIH (aworklist_cons_work Γ (work_sub A B)) ->
  D_top Γ B \/ ~ D_top Γ B.
Proof. intros Γ A B HI IH. pose proof (IHtail Γ A B HI IH) as Ht. unfold D_top. destruct B; try tauto. Qed.

Lemma dec_D_bot : forall Γ A B, Inv (aworklist_cons_work Γ (work_sub A B)) -> DIH (aworklist_cons_work Γ (work_sub A B)) ->
  D_bot Γ A \/ ~ D_bot Γ A.
Proof. intros Γ A B HI IH. pose proof (IHtail Γ A B HI IH) as Ht. unfold D_bot. destruct A; try tauto. Qed.

Lemma dec_D_unit : forall Γ A B, Inv (aworklist_cons_work Γ (work_sub A B)) -> DIH (aworklist_cons_work Γ (work_sub A B)) ->
  D_unit Γ A B \/ ~ D_unit Γ A B.
Proof. intros Γ A B HI IH. pose proof (IHtail Γ A B HI IH) as Ht. unfold D_unit. destruct A; destruct B; try tauto. Qed.

Lemma dec_D_var : forall Γ A B, Inv (aworklist_cons_work Γ (work_sub A B)) -> DIH (aworklist_cons_work Γ (work_sub A B)) ->
  D_var Γ A B \/ ~ D_var Γ A B.
Proof. intros Γ A B HI IH. pose proof (IHtail Γ A B HI IH) as Ht.
  unfold D_var. destruct A; try (right; intros [? [? _]]; discriminate).
  destruct B; try (right; intros [? [_ [? _]]]; discriminate).
  destruct (X == X0).
  - subst. destruct Ht; [left; eauto | right; intros [? [? [? ?]]]; auto].
  - right. intros [? [? [? ?]]]. inversion H; inversion H0; subst. auto.
Qed.

Lemma dec_D_arrow : forall Γ A B, Inv (aworklist_cons_work Γ (work_sub A B)) -> DIH (aworklist_cons_work Γ (work_sub A B)) ->
  D_arrow Γ A B \/ ~ D_arrow Γ A B.
Proof. intros Γ A B HI IH.
  unfold D_arrow. destruct A; destruct B; try tauto.
  apply IH. apply inv_hd2 with (w := work_sub (typ_arrow A1 A2) (typ_arrow B1 B2)); auto; simpl; fsetdec.
  apply m_subarrow.
Qed.

Lemma dec_D_inter1 : forall Γ A B, Inv (aworklist_cons_work Γ (work_sub A B)) -> DIH (aworklist_cons_work Γ (work_sub A B)) ->
  D_inter1 Γ A B \/ ~ D_inter1 Γ A B.
Proof. intros Γ A B HI IH.
  unfold D_inter1. destruct B; try tauto.
  apply IH. eapply inv_hd2; eauto; simpl; fsetdec. apply m_inter1.
Qed.

Lemma dec_D_inter2 : forall Γ A B, Inv (aworklist_cons_work Γ (work_sub A B)) -> DIH (aworklist_cons_work Γ (work_sub A B)) ->
  D_inter2 Γ A B \/ ~ D_inter2 Γ A B.
Proof. intros Γ A B HI IH.
  unfold D_inter2. destruct A; try tauto.
  apply IH. eapply inv_hd1; eauto; simpl; fsetdec. apply m_inter2.
Qed.

Lemma dec_D_inter3 : forall Γ A B, Inv (aworklist_cons_work Γ (work_sub A B)) -> DIH (aworklist_cons_work Γ (work_sub A B)) ->
  D_inter3 Γ A B \/ ~ D_inter3 Γ A B.
Proof. intros Γ A B HI IH.
  unfold D_inter3. destruct A; try tauto.
  apply IH. eapply inv_hd1; eauto; simpl; fsetdec. apply m_inter3.
Qed.

Lemma dec_D_union1 : forall Γ A B, Inv (aworklist_cons_work Γ (work_sub A B)) -> DIH (aworklist_cons_work Γ (work_sub A B)) ->
  D_union1 Γ A B \/ ~ D_union1 Γ A B.
Proof. intros Γ A B HI IH.
  unfold D_union1. destruct B; try tauto.
  apply IH. eapply inv_hd1; eauto; simpl; fsetdec. apply m_union1.
Qed.

Lemma dec_D_union2 : forall Γ A B, Inv (aworklist_cons_work Γ (work_sub A B)) -> DIH (aworklist_cons_work Γ (work_sub A B)) ->
  D_union2 Γ A B \/ ~ D_union2 Γ A B.
Proof. intros Γ A B HI IH.
  unfold D_union2. destruct B; try tauto.
  apply IH. eapply inv_hd1; eauto; simpl; fsetdec. apply m_union2.
Qed.

Lemma dec_D_union3 : forall Γ A B, Inv (aworklist_cons_work Γ (work_sub A B)) -> DIH (aworklist_cons_work Γ (work_sub A B)) ->
  D_union3 Γ A B \/ ~ D_union3 Γ A B.
Proof. intros Γ A B HI IH.
  unfold D_union3. destruct A; try tauto.
  apply IH. eapply inv_hd2; eauto; simpl; fsetdec. apply m_union3.
Qed.

Lemma dec_D_alll : forall Γ A B, Inv (aworklist_cons_work Γ (work_sub A B)) -> DIH (aworklist_cons_work Γ (work_sub A B)) ->
  D_alll Γ A B \/ ~ D_alll Γ A B.
Proof. intros Γ A B HI IH.
  unfold D_alll. destruct A as [| | | | | | A0 | |]; try tauto.
  destruct (wneq_dec (awl_to_aenv Γ) B); [|tauto].
  set (P := fun X => a_wl_red (aworklist_cons_work (aworklist_cons_var Γ X abind_etvar_empty)
                     (work_sub (open_typ_wrt_typ A0 (typ_var_f X)) B))).
  set (N := nm_wl (aworklist_cons_work Γ (work_sub (typ_all A0) B))).
  assert (Hren : forall X Y, X `notin` N -> Y `notin` N -> P X -> P Y).
  { intros X Y HX HY HP. eapply (red_rename X Y); [|exact HP]. unfold N in *. simpl in *. sw_tmpl. }
  pick fresh X for N.
  assert (HX : P X \/ ~ P X).
  { apply IH. apply inv_alll; auto. apply notin_nm_dom. unfold N in Fr. simpl in Fr. fsetdec.
    apply m_alll. apply stv_notin_dom. apply notin_nm_dom. unfold N in Fr. simpl in Fr. fsetdec. }
  destruct (cof1_dec P N Hren X Fr HX) as [Hc|Hc].
  - left. split; auto.
  - right. intros [_ Hc']. auto.
Qed.

Lemma dec_D_all : forall Γ A B, Inv (aworklist_cons_work Γ (work_sub A B)) -> DIH (aworklist_cons_work Γ (work_sub A B)) ->
  D_all Γ A B \/ ~ D_all Γ A B.
Proof. intros Γ A B HI IH.
  unfold D_all. destruct A as [| | | | | | A0 | |]; destruct B as [| | | | | | B0 | |]; try tauto.
  set (P := fun X => a_wl_red (aworklist_cons_work (aworklist_cons_var Γ X abind_stvar_empty)
                     (work_sub (open_typ_wrt_typ A0 (typ_var_f X)) (open_typ_wrt_typ B0 (typ_var_f X))))).
  set (N := nm_wl (aworklist_cons_work Γ (work_sub (typ_all A0) (typ_all B0)))).
  assert (Hren : forall X Y, X `notin` N -> Y `notin` N -> P X -> P Y).
  { intros X Y HX HY HP. eapply (red_rename X Y); [|exact HP]. unfold N in *. simpl in *. sw_tmpl. }
  pick fresh X for N.
  assert (HX : P X \/ ~ P X).
  { apply IH. apply inv_all; auto. apply notin_nm_dom. unfold N in Fr. simpl in Fr. fsetdec.
    apply m_all. pose proof (ftv_wl_nm Γ). unfold N in Fr. simpl in Fr. fsetdec. }
  destruct (cof1_dec P N Hren X Fr HX) as [Hc|Hc]; auto.
Qed.

Definition PS (I : atom -> atom -> aworklist) (X X1 X2 : atom) : Prop :=
  forall G1 G2, aworklist_subst (I X1 X2) X (typ_arrow (typ_var_f X1) (typ_var_f X2)) G1 G2 ->
     a_wl_red (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X G2) G1).

Lemma PS_dec_one : forall Γ0 I X X1 X2,
  Inv (I X1 X2) -> X1 `in` tdom (awl_to_aenv (I X1 X2)) -> X2 `in` tdom (awl_to_aenv (I X1 X2)) ->
  X <> X1 -> X <> X2 ->
  (forall G1 G2, aworklist_subst (I X1 X2) X (typ_arrow (typ_var_f X1) (typ_var_f X2)) G1 G2 ->
     ltU (Fm (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X G2) G1)) (Fm Γ0)) ->
  DIH Γ0 -> PS I X X1 X2 \/ ~ PS I X X1 X2.
Proof.
  intros Γ0 I X X1 X2 HI H1 H2 Hn1 Hn2 Hm IH. unfold PS.
  destruct HI as [Hu Hs].
  destruct (aws_dec (I X1 X2) X (typ_arrow (typ_var_f X1) (typ_var_f X2)) Hu) as [[[G1 G2] Hw]|Hn].
  - simpl in Hw.
    assert (Hinv : Inv (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X G2) G1)).
    { eapply aws_inv; eauto; simpl; fsetdec. }
    destruct (IH _ Hinv (Hm _ _ Hw)) as [Hr|Hr].
    + left. intros G1' G2' Hw'. destruct (aws_det _ _ _ _ _ _ _ Hw Hw' Hu). subst. auto.
    + right. intros HP. apply Hr. apply HP. auto.
  - left. intros G1 G2 Hw. exfalso. apply (Hn G1 G2 Hw).
Qed.

Lemma PS_rename : forall I I' X N a b c d e f,
  X `in` N -> a `notin` N -> b `notin` N ->
  sw_wl a b (I c d) = I' e f -> sw_typ a b (typ_arrow (typ_var_f c) (typ_var_f d)) = typ_arrow (typ_var_f e) (typ_var_f f) ->
  PS I X c d -> PS I' X e f.
Proof.
  intros. unfold PS in *. apply (aws_P_rename a b (I c d) (I' e f) X (typ_arrow (typ_var_f c) (typ_var_f d))); auto.
  apply swa_other; intro; subst; contradiction.
Qed.

Lemma split2_dec : forall Γ0 (I : atom -> atom -> aworklist) X N,
  X `in` N ->
  (forall a b c, a `notin` N -> b `notin` N -> c `notin` N -> c <> a -> c <> b -> sw_wl a b (I a c) = I b c) ->
  (forall a b c, a `notin` N -> b `notin` N -> c `notin` N -> c <> a -> c <> b -> sw_wl a b (I c a) = I c b) ->
  (forall X1 X2, X1 `notin` N -> X2 `notin` N -> X1 <> X2 ->
     Inv (I X1 X2) /\ X1 `in` tdom (awl_to_aenv (I X1 X2)) /\ X2 `in` tdom (awl_to_aenv (I X1 X2))) ->
  (forall X1 X2 G1 G2, X1 `notin` N -> X2 `notin` N -> X1 <> X2 ->
     aworklist_subst (I X1 X2) X (typ_arrow (typ_var_f X1) (typ_var_f X2)) G1 G2 ->
     ltU (Fm (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X G2) G1)) (Fm Γ0)) ->
  DIH Γ0 ->
  (exists L, forall X1, X1 `notin` L -> forall X2, X2 `notin` L `union` singleton X1 -> PS I X X1 X2) \/
  ~ (exists L, forall X1, X1 `notin` L -> forall X2, X2 `notin` L `union` singleton X1 -> PS I X X1 X2).
Proof.
  intros Γ0 I X N HX Hs1 Hs2 Hinv Hm IH.
  pick fresh X1 for N. pick fresh X2 for (N \u {{X1}}).
  apply cof2_dec with (N := N) (X1 := X1) (X2 := X2); try fsetdec.
  - intros a b c Ha Hb Hc Hca Hcb HP. apply (PS_rename I I X N a b a c b c); auto;
    try (simpl; rewrite swa_l, swa_other; auto).
  - intros a b c Ha Hb Hc Hca Hcb HP. apply (PS_rename I I X N a b c a c b); auto;
    try (simpl; rewrite swa_l, swa_other; auto).
  - destruct (Hinv X1 X2) as [? [? ?]]; try fsetdec.
    eapply PS_dec_one; eauto; try fsetdec;
    try (intros; apply Hm; auto; fsetdec).
Qed.

Lemma split3_dec : forall Γ0 (I : atom -> atom -> atom -> aworklist) X N,
  X `in` N ->
  (forall a b c d, a `notin` N -> b `notin` N -> c `notin` N -> d `notin` N ->
     c <> a -> c <> b -> d <> a -> d <> b -> c <> d -> sw_wl a b (I a c d) = I b c d) ->
  (forall a b c d, a `notin` N -> b `notin` N -> c `notin` N -> d `notin` N ->
     c <> a -> c <> b -> d <> a -> d <> b -> c <> d -> sw_wl a b (I c a d) = I c b d) ->
  (forall a b c d, a `notin` N -> b `notin` N -> c `notin` N -> d `notin` N ->
     c <> a -> c <> b -> d <> a -> d <> b -> c <> d -> sw_wl a b (I c d a) = I c d b) ->
  (forall x X1 X2, x `notin` N -> X1 `notin` N -> X2 `notin` N -> x <> X1 -> x <> X2 -> X1 <> X2 ->
     Inv (I x X1 X2) /\ X1 `in` tdom (awl_to_aenv (I x X1 X2)) /\ X2 `in` tdom (awl_to_aenv (I x X1 X2))) ->
  (forall x X1 X2 G1 G2, x `notin` N -> X1 `notin` N -> X2 `notin` N -> x <> X1 -> x <> X2 -> X1 <> X2 ->
     aworklist_subst (I x X1 X2) X (typ_arrow (typ_var_f X1) (typ_var_f X2)) G1 G2 ->
     ltU (Fm (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X G2) G1)) (Fm Γ0)) ->
  DIH Γ0 ->
  (exists L, forall x, x `notin` L -> forall X1, X1 `notin` L `union` singleton x ->
     forall X2, X2 `notin` L `union` singleton x `union` singleton X1 -> PS (I x) X X1 X2) \/
  ~ (exists L, forall x, x `notin` L -> forall X1, X1 `notin` L `union` singleton x ->
     forall X2, X2 `notin` L `union` singleton x `union` singleton X1 -> PS (I x) X X1 X2).
Proof.
  intros Γ0 I X N HX Hs1 Hs2 Hs3 Hinv Hm IH.
  pick fresh x for N. pick fresh X1 for (N \u {{x}}). pick fresh X2 for (N \u {{x}} \u {{X1}}).
  apply cof3_dec with (P := fun x X1 X2 => PS (I x) X X1 X2) (N := N) (x := x) (X1 := X1) (X2 := X2);
    try (clear - Fr Fr0 Fr1; fsetdec).
  - intros a b c d Ha Hb Hc Hd ? ? ? ? ? HP.
    apply (PS_rename (I a) (I b) X N a b c d c d); auto.
    simpl. rewrite (swa_other a b c), (swa_other a b d) by auto. auto.
  - intros a b c d Ha Hb Hc Hd ? ? ? ? ? HP.
    apply (PS_rename (I c) (I c) X N a b a d b d); auto.
    simpl. rewrite swa_l, (swa_other a b d) by auto. auto.
  - intros a b c d Ha Hb Hc Hd ? ? ? ? ? HP.
    apply (PS_rename (I c) (I c) X N a b d a d b); auto.
    simpl. rewrite swa_l, (swa_other a b d) by auto. auto.
  - assert (x <> X1 /\ x <> X2 /\ X1 <> X2 /\ X1 `notin` N /\ X2 `notin` N) as [? [? [? [? ?]]]]
      by (clear - Fr Fr0 Fr1; repeat split; fsetdec).
    destruct (Hinv x X1 X2) as [? [? ?]]; auto.
    eapply PS_dec_one; eauto; try (intro; subst; contradiction).
Qed.

Lemma dec_D_split_sub : forall Γ X A1 A2 w,
  (w = work_sub (typ_var_f X) (typ_arrow A1 A2) \/ w = work_sub (typ_arrow A1 A2) (typ_var_f X)) ->
  Inv (aworklist_cons_work Γ w) -> DIH (aworklist_cons_work Γ w) ->
  binds X abind_etvar_empty (awl_to_aenv Γ) -> ~ a_mono_typ (awl_to_aenv Γ) (typ_arrow A1 A2) ->
  (exists L, forall X1, X1 `notin` L -> forall X2, X2 `notin` L `union` singleton X1 -> Psplit Γ w X X1 X2) \/
  ~ (exists L, forall X1, X1 `notin` L -> forall X2, X2 `notin` L `union` singleton X1 -> Psplit Γ w X X1 X2).
Proof.
  intros Γ X A1 A2 w Hw HI IH Hb Hm.
  set (I := fun X1 X2 => aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty) w).
  set (N := nm_wl (aworklist_cons_work Γ w)).
  assert (HX : X `in` N) by (unfold N; destruct Hw; subst; simpl; fsetdec).
  assert (Hu : uniq (awl_to_aenv Γ)) by (apply Inv_uniq; eapply Inv_tail; eauto).
  assert (Hs1 : forall a b c, a `notin` N -> b `notin` N -> c `notin` N -> c <> a -> c <> b -> sw_wl a b (I a c) = I b c).
  { intros. unfold I, N in *. simpl in *. sw_tmpl. }
  assert (Hs2 : forall a b c, a `notin` N -> b `notin` N -> c `notin` N -> c <> a -> c <> b -> sw_wl a b (I c a) = I c b).
  { intros. unfold I, N in *. simpl in *. sw_tmpl. }
  assert (Hinv : forall X1 X2, X1 `notin` N -> X2 `notin` N -> X1 <> X2 ->
     Inv (I X1 X2) /\ X1 `in` tdom (awl_to_aenv (I X1 X2)) /\ X2 `in` tdom (awl_to_aenv (I X1 X2))).
  { intros. unfold I, N in *. split. apply inv_split_input; auto; apply notin_nm_dom; simpl in *; fsetdec.
    simpl. split; fsetdec. }
  assert (Hms : forall X1 X2 G1 G2, X1 `notin` N -> X2 `notin` N -> X1 <> X2 ->
     aworklist_subst (I X1 X2) X (typ_arrow (typ_var_f X1) (typ_var_f X2)) G1 G2 ->
     ltU (Fm (awl_app (subst_typ_in_aworklist (typ_arrow (typ_var_f X1) (typ_var_f X2)) X G2) G1)) (Fm (aworklist_cons_work Γ w))).
  { intros. unfold I, N in *. apply m_split_sub with (A1 := A1) (A2 := A2); auto.
    - apply etvar_not_stv; auto.
    - apply stv_notin_dom. apply notin_nm_dom. simpl in *. fsetdec.
    - apply stv_notin_dom. apply notin_nm_dom. simpl in *. fsetdec.
    - apply nonmono_heavy; auto. pose proof (Inv_ftv _ _ HI). destruct Hw; subst; simpl in *; fsetdec. }
  destruct (split2_dec _ I X N HX Hs1 Hs2 Hinv Hms IH) as [Hc|Hc]; [left|right]; auto.
Qed.

Lemma dec_D_arrow1 : forall Γ A B, Inv (aworklist_cons_work Γ (work_sub A B)) -> DIH (aworklist_cons_work Γ (work_sub A B)) ->
  D_arrow1 Γ A B \/ ~ D_arrow1 Γ A B.
Proof.
  intros Γ A B HI IH. unfold D_arrow1.
  destruct A as [| | | | X | | | |]; try tauto. destruct B as [| | | | | A1 A2 | | |]; try tauto.
  destruct (binds_dec X abind_etvar_empty (awl_to_aenv Γ)) as [Hb|Hb]; [|tauto].
  destruct (mono_dec (awl_to_aenv Γ) (typ_arrow A1 A2)) as [Hm|Hm]; [tauto|].
  destruct (dec_D_split_sub Γ X A1 A2 (work_sub (typ_var_f X) (typ_arrow A1 A2))) as [Hc|Hc]; auto; tauto.
Qed.

Lemma dec_D_arrow2 : forall Γ A B, Inv (aworklist_cons_work Γ (work_sub A B)) -> DIH (aworklist_cons_work Γ (work_sub A B)) ->
  D_arrow2 Γ A B \/ ~ D_arrow2 Γ A B.
Proof.
  intros Γ A B HI IH. unfold D_arrow2.
  destruct A as [| | | | | A1 A2 | | |]; try tauto. destruct B as [| | | | X | | | |]; try tauto.
  destruct (binds_dec X abind_etvar_empty (awl_to_aenv Γ)) as [Hb|Hb]; [|tauto].
  destruct (mono_dec (awl_to_aenv Γ) (typ_arrow A1 A2)) as [Hm|Hm]; [tauto|].
  destruct (dec_D_split_sub Γ X A1 A2 (work_sub (typ_arrow A1 A2) (typ_var_f X))) as [Hc|Hc]; auto; tauto.
Qed.

Lemma dec_em : forall Γ X A w,
  (forall k, Ework k w = 0) -> Jwork w = 0 ->
  Inv (aworklist_cons_work Γ w) -> DIH (aworklist_cons_work Γ w) ->
  binds X abind_etvar_empty (awl_to_aenv Γ) -> a_mono_typ (awl_to_aenv Γ) A -> X `notin` ftvar_in_typ A ->
  (exists G1 G2, aworklist_subst Γ X A G1 G2 /\ a_wl_red (awl_app (subst_typ_in_aworklist A X G2) G1)) \/
  ~ (exists G1 G2, aworklist_subst Γ X A G1 G2 /\ a_wl_red (awl_app (subst_typ_in_aworklist A X G2) G1)).
Proof.
  intros Γ X A w HE HJ HI IH Hb Hm Hx.
  assert (HIt : Inv Γ) by (eapply Inv_tail; eauto).
  assert (Hu : uniq (awl_to_aenv Γ)) by (apply Inv_uniq; auto).
  destruct (aws_dec Γ X A Hu) as [[[G1 G2] Hw]|Hn].
  - simpl in Hw. destruct (IH (awl_app (subst_typ_in_aworklist A X G2) G1)) as [Hr|Hr].
    + destruct (mono_facts _ _ Hm Hu) as [_ [_ [_ ?]]]. destruct HIt.
      eapply aws_inv; eauto.
    + apply m_etvarmono; auto. apply etvar_not_stv; auto.
    + left. eauto.
    + right. intros [G1' [G2' [Hw' Hr']]]. destruct (aws_det _ _ _ _ _ _ _ Hw Hw' Hu). subst. auto.
  - right. intros [G1' [G2' [Hw' _]]]. apply (Hn _ _ Hw').
Qed.

Lemma dec_D_em1 : forall Γ A B, Inv (aworklist_cons_work Γ (work_sub A B)) -> DIH (aworklist_cons_work Γ (work_sub A B)) ->
  D_em1 Γ A B \/ ~ D_em1 Γ A B.
Proof.
  intros Γ A B HI IH. unfold D_em1.
  destruct B as [| | | | X | | | |]; try tauto.
  destruct (binds_dec X abind_etvar_empty (awl_to_aenv Γ)) as [Hb|Hb]; [|tauto].
  destruct (mono_dec (awl_to_aenv Γ) A) as [Hm|Hm]; [|tauto].
  destruct (AtomSetProperties.In_dec X (ftvar_in_typ A)) as [Hx|Hx]; [tauto|].
  destruct (dec_em Γ X A (work_sub A (typ_var_f X))); auto; tauto.
Qed.

Lemma dec_D_em2 : forall Γ A B, Inv (aworklist_cons_work Γ (work_sub A B)) -> DIH (aworklist_cons_work Γ (work_sub A B)) ->
  D_em2 Γ A B \/ ~ D_em2 Γ A B.
Proof.
  intros Γ A B HI IH. unfold D_em2.
  destruct A as [| | | | X | | | |]; try tauto.
  destruct (binds_dec X abind_etvar_empty (awl_to_aenv Γ)) as [Hb|Hb]; [|tauto].
  destruct (mono_dec (awl_to_aenv Γ) B) as [Hm|Hm]; [|tauto].
  destruct (AtomSetProperties.In_dec X (ftvar_in_typ B)) as [Hx|Hx]; [tauto|].
  destruct (dec_em Γ X B (work_sub (typ_var_f X) B)); auto; tauto.
Qed.

Lemma dec_sub : forall Γ A B, Inv (aworklist_cons_work Γ (work_sub A B)) -> DIH (aworklist_cons_work Γ (work_sub A B)) ->
  a_wl_red (aworklist_cons_work Γ (work_sub A B)) \/ ~ a_wl_red (aworklist_cons_work Γ (work_sub A B)).
Proof.
  intros Γ A B HI IH. apply (dec_iff _ (D_sub Γ A B)).
  - split. apply inv_sub. apply intro_sub.
  - unfold D_sub.
    apply dec_or. apply (dec_D_top Γ A B); auto.
    apply dec_or. apply (dec_D_bot Γ A B); auto.
    apply dec_or. apply (dec_D_unit Γ A B); auto.
    apply dec_or. apply (dec_D_var Γ A B); auto.
    apply dec_or. apply (dec_D_arrow Γ A B); auto.
    apply dec_or. apply (dec_D_alll Γ A B); auto.
    apply dec_or. apply (dec_D_all Γ A B); auto.
    apply dec_or. apply (dec_D_arrow1 Γ A B); auto.
    apply dec_or. apply (dec_D_arrow2 Γ A B); auto.
    apply dec_or. apply (dec_D_em1 Γ A B); auto.
    apply dec_or. apply (dec_D_em2 Γ A B); auto.
    apply dec_or. apply (dec_D_inter1 Γ A B); auto.
    apply dec_or. apply (dec_D_inter2 Γ A B); auto.
    apply dec_or. apply (dec_D_inter3 Γ A B); auto.
    apply dec_or. apply (dec_D_union1 Γ A B); auto.
    apply dec_or. apply (dec_D_union2 Γ A B); auto.
    apply (dec_D_union3 Γ A B); auto.
Qed.
(* ===== P11 ===== *)

(* ====================== checking ====================== *)

Definition Ic (Γ:aworklist) (e:exp) (x X1 X2:atom) : aworklist :=
  aworklist_cons_work (aworklist_cons_var (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty) x (abind_var_typ (typ_var_f X1)))
     (work_check (open_exp_wrt_exp e (exp_var_f x)) (typ_var_f X2)).

Definition Dc_sub Γ e A := a_wl_red (aworklist_cons_work Γ (work_infer e (conts_sub A))).
Definition Dc_absarrow Γ e A := match e, A with
  | exp_abs e', typ_arrow A1 A2 => exists L, forall x, x `notin` L ->
      a_wl_red (aworklist_cons_work (aworklist_cons_var Γ x (abind_var_typ A1)) (work_check (open_exp_wrt_exp e' (exp_var_f x)) A2))
  | _, _ => False end.
Definition Dc_absetvar Γ e A := match e, A with
  | exp_abs e', typ_var_f X => binds X abind_etvar_empty (awl_to_aenv Γ) /\
      exists L, forall x, x `notin` L -> forall X1, X1 `notin` L `union` singleton x ->
        forall X2, X2 `notin` L `union` singleton x `union` singleton X1 -> PS (Ic Γ e' x) X X1 X2
  | _, _ => False end.
Definition Dc_abstop Γ e A := match e, A with
  | exp_abs e', typ_top => exists L, forall x, x `notin` L ->
      a_wl_red (aworklist_cons_work (aworklist_cons_var Γ x (abind_var_typ typ_bot)) (work_check (open_exp_wrt_exp e' (exp_var_f x)) typ_top))
  | _, _ => False end.
Definition Dc_inter Γ e A := match A with
  | typ_intersection A1 A2 => a_wl_red (aworklist_cons_work (aworklist_cons_work Γ (work_check e A1)) (work_check e A2))
  | _ => False end.
Definition Dc_union1 Γ e A := match A with
  | typ_union A1 A2 => a_wl_red (aworklist_cons_work Γ (work_check e A1))
  | _ => False end.
Definition Dc_union2 Γ e A := match A with
  | typ_union A1 A2 => a_wl_red (aworklist_cons_work Γ (work_check e A2))
  | _ => False end.

Definition Dc Γ e A := Dc_sub Γ e A \/ Dc_absarrow Γ e A \/ Dc_absetvar Γ e A \/ Dc_abstop Γ e A \/
  Dc_inter Γ e A \/ Dc_union1 Γ e A \/ Dc_union2 Γ e A.

Lemma inv_check : forall Γ e A, a_wl_red (aworklist_cons_work Γ (work_check e A)) -> Dc Γ e A.
Proof.
  intros. unfold Dc. inversion H; subst.
  - left. auto.
  - right; left. simpl. eauto.
  - do 2 right; left. simpl. unfold PS, Ic. eauto 7.
  - do 3 right; left. simpl. eauto.
  - do 4 right; left. simpl. auto.
  - do 5 right; left. simpl. auto.
  - do 6 right. simpl. auto.
Qed.

Lemma intro_check : forall Γ e A, Dc Γ e A -> a_wl_red (aworklist_cons_work Γ (work_check e A)).
Proof.
  intros Γ e A H. unfold Dc in H. destruct H as [H|[H|[H|[H|[H|[H|H]]]]]].
  - apply a_wl_red__chk_sub; auto.
  - unfold Dc_absarrow in H. destruct e; destruct A; try contradiction. destruct H as [L ?].
    apply a_wl_red__chk_absarrow with (L := L); auto.
  - unfold Dc_absetvar in H. destruct e; destruct A; try contradiction. destruct H as [? [L ?]].
    apply a_wl_red__chk_absetvar with (L := L); auto.
  - unfold Dc_abstop in H. destruct e; destruct A; try contradiction. destruct H as [L ?].
    apply a_wl_red__chk_abstop with (L := L); auto.
  - unfold Dc_inter in H. destruct A; try contradiction. apply a_wl_red__chk_inter; auto.
  - unfold Dc_union1 in H. destruct A; try contradiction. apply a_wl_red__chk_union1; auto.
  - unfold Dc_union2 in H. destruct A; try contradiction. apply a_wl_red__chk_union2; auto.
Qed.

Lemma dec_check : forall Γ e A, Inv (aworklist_cons_work Γ (work_check e A)) -> DIH (aworklist_cons_work Γ (work_check e A)) ->
  a_wl_red (aworklist_cons_work Γ (work_check e A)) \/ ~ a_wl_red (aworklist_cons_work Γ (work_check e A)).
Proof.
  intros Γ e A HI IH. apply (dec_iff _ (Dc Γ e A)).
  - split. apply inv_check. apply intro_check.
  - unfold Dc. apply dec_or; [|apply dec_or; [|apply dec_or; [|apply dec_or; [|apply dec_or; [|apply dec_or]]]]].
    + (* sub *)
      apply IH. eapply inv_hd1; eauto. simpl; fsetdec. apply m_chk_sub.
    + (* absarrow *)
      unfold Dc_absarrow. destruct e as [| n | x | e | e1 e2 | e | e B | e B]; try tauto.
      destruct A as [| | | n | X | A1 A2 | A | A1 A2 | A1 A2]; try tauto.
      set (P := fun x => a_wl_red (aworklist_cons_work (aworklist_cons_var Γ x (abind_var_typ A1)) (work_check (open_exp_wrt_exp e (exp_var_f x)) A2))).
      set (N := nm_wl (aworklist_cons_work Γ (work_check (exp_abs e) (typ_arrow A1 A2)))).
      assert (Hren : forall X Y, X `notin` N -> Y `notin` N -> P X -> P Y).
      { intros X Y HX HY HP. eapply (red_rename X Y); [|exact HP]. unfold N in *. simpl in *. sw_tmpl. }
      pick fresh x for N.
      assert (HX : P x \/ ~ P x).
      { apply IH. apply inv_chk_absarrow; auto. apply notin_nm_dom. unfold N in Fr. simpl in Fr. fsetdec.
        apply m_chk_absarrow. }
      apply (cof1_dec P N Hren x Fr HX).
    + (* absetvar *)
      unfold Dc_absetvar. destruct e as [| n | x | e | e1 e2 | e | e B | e B]; try tauto.
      destruct A as [| | | n | X | A1 A2 | A | A1 A2 | A1 A2]; try tauto.
      destruct (binds_dec X abind_etvar_empty (awl_to_aenv Γ)) as [Hb|Hb]; [|tauto].
      set (N := nm_wl (aworklist_cons_work Γ (work_check (exp_abs e) (typ_var_f X)))).
      assert (HX : X `in` N) by (unfold N; simpl; fsetdec).
      destruct (split3_dec (aworklist_cons_work Γ (work_check (exp_abs e) (typ_var_f X))) (Ic Γ e) X N HX) as [Hc|Hc]; auto.
      * intros. unfold Ic, N in *. simpl in *. sw_tmpl.
      * intros. unfold Ic, N in *. simpl in *. sw_tmpl.
      * intros. unfold Ic, N in *. simpl in *. sw_tmpl.
      * intros. unfold N in *. split. apply inv_chk_absetvar_input with (X := X); auto; apply notin_nm_dom; simpl in *; fsetdec.
        unfold Ic. simpl. split; fsetdec.
      * intros. eapply m_chk_absetvar. unfold Ic in *. eassumption.
      * tauto.
    + (* abstop *)
      unfold Dc_abstop. destruct e as [| n | x | e | e1 e2 | e | e B | e B]; try tauto.
      destruct A as [| | | n | X | A1 A2 | A | A1 A2 | A1 A2]; try tauto.
      set (P := fun x => a_wl_red (aworklist_cons_work (aworklist_cons_var Γ x (abind_var_typ typ_bot)) (work_check (open_exp_wrt_exp e (exp_var_f x)) typ_top))).
      set (N := nm_wl (aworklist_cons_work Γ (work_check (exp_abs e) typ_top))).
      assert (Hren : forall X Y, X `notin` N -> Y `notin` N -> P X -> P Y).
      { intros X Y HX HY HP. eapply (red_rename X Y); [|exact HP]. unfold N in *. simpl in *. sw_tmpl. }
      pick fresh x for N.
      assert (HX : P x \/ ~ P x).
      { apply IH. apply inv_chk_abstop; auto. apply notin_nm_dom. unfold N in Fr. simpl in Fr. fsetdec.
        apply m_chk_abstop. }
      apply (cof1_dec P N Hren x Fr HX).
    + (* inter *)
      unfold Dc_inter. destruct A; try tauto.
      apply IH. eapply inv_hd2; eauto; simpl; fsetdec. apply m_chk_inter.
    + unfold Dc_union1. destruct A; try tauto.
      apply IH. eapply inv_hd1; eauto; simpl; fsetdec. apply m_chk_union1.
    + unfold Dc_union2. destruct A; try tauto.
      apply IH. eapply inv_hd1; eauto; simpl; fsetdec. apply m_chk_union2.
Qed.
(* ===== P12 ===== *)

Ltac single_rule IH HI mlem :=
  apply IH; [eapply inv_hd1; eauto; simpl; fsetdec | apply mlem].

(* ====================== inference ====================== *)

Lemma dec_infer : forall Γ e cs, Inv (aworklist_cons_work Γ (work_infer e cs)) -> DIH (aworklist_cons_work Γ (work_infer e cs)) ->
  a_wl_red (aworklist_cons_work Γ (work_infer e cs)) \/ ~ a_wl_red (aworklist_cons_work Γ (work_infer e cs)).
Proof.
  intros Γ e cs HI IH. destruct e as [| n | x | e | e1 e2 | e | e B | e B].
  - (* unit *)
    apply (dec_iff _ (a_wl_red (aworklist_cons_work Γ (work_applys cs typ_unit)))).
    + split; intros H. inversion H; subst; auto. apply a_wl_red__inf_unit; auto.
    + apply IH. eapply inv_hd1; eauto; simpl; fsetdec. apply m_inf_unit.
  - right. intros H. inversion H.
  - (* var *)
    destruct (binds_var_dec x (awl_to_aenv Γ)) as [[A HA]|HA].
    + destruct (IH (aworklist_cons_work Γ (work_applys cs A))) as [Hr|Hr].
      * eapply inv_hd1'; eauto. simpl. pose proof (Inv_ftv _ _ HI). simpl in H.
        destruct HI as [_ [_ Hs]]. pose proof (binds_var_scoped _ _ _ Hs HA). fsetdec.
      * apply m_inf_var.
      * left. eapply a_wl_red__inf_var; eauto.
      * right. intros H. inversion H; subst.
        match goal with Hb : binds x (abind_var_typ ?A0) _ |- _ =>
        assert (A0 = A) by (pose proof (binds_unique _ _ _ _ _ Hb HA (Inv_uniq _ (Inv_tail _ _ HI))); congruence); subst; auto end.
    + right. intros H. inversion H; subst. apply (HA A). auto.
  - (* abs *)
    set (P := fun x X1 X2 => a_wl_red (aworklist_cons_work (aworklist_cons_var (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
              (work_applys cs (typ_arrow (typ_var_f X1) (typ_var_f X2)))) x (abind_var_typ (typ_var_f X1)))
            (work_check (open_exp_wrt_exp e (exp_var_f x)) (typ_var_f X2)))).
    set (N := nm_wl (aworklist_cons_work Γ (work_infer (exp_abs e) cs))).
    pick fresh x for N. pick fresh X1 for (N \u {{x}}). pick fresh X2 for (N \u {{x}} \u {{X1}}).
    assert (Hd : x <> X1 /\ x <> X2 /\ X1 <> X2 /\ X1 `notin` N /\ X2 `notin` N)
      by (clear - Fr Fr0 Fr1; repeat split; fsetdec).
    destruct Hd as [? [? [? [? ?]]]].
    assert (Hs1 : forall a b c d, a `notin` N -> b `notin` N -> c `notin` N -> d `notin` N ->
      c <> a -> c <> b -> d <> a -> d <> b -> c <> d -> P a c d -> P b c d).
    { intros a b c d ? ? ? ? ? ? ? ? ? HP. eapply (red_rename a b); [|exact HP]. unfold N in *. simpl in *. sw_tmpl. }
    assert (Hs2 : forall a b c d, a `notin` N -> b `notin` N -> c `notin` N -> d `notin` N ->
      c <> a -> c <> b -> d <> a -> d <> b -> c <> d -> P c a d -> P c b d).
    { intros a b c d ? ? ? ? ? ? ? ? ? HP. eapply (red_rename a b); [|exact HP]. unfold N in *. simpl in *. sw_tmpl. }
    assert (Hs3 : forall a b c d, a `notin` N -> b `notin` N -> c `notin` N -> d `notin` N ->
      c <> a -> c <> b -> d <> a -> d <> b -> c <> d -> P c d a -> P c d b).
    { intros a b c d ? ? ? ? ? ? ? ? ? HP. eapply (red_rename a b); [|exact HP]. unfold N in *. simpl in *. sw_tmpl. }
    assert (Hs4 : P x X1 X2 \/ ~ P x X1 X2).
    { apply IH. apply inv_inf_abs_mono; auto; apply notin_nm_dom; unfold N in *; simpl in *; fsetdec.
      apply m_inf_abs_mono. }
    destruct (cof3_dec P N Hs1 Hs2 Hs3 x X1 X2) as [Hc|Hc]; auto.
    + left. destruct Hc as [L Hc]. apply a_wl_red__inf_abs_mono with (L := L). auto.
    + right. intros Hred. inversion Hred; subst. apply Hc. exists L. auto.
  - (* app *)
    apply (dec_iff _ (a_wl_red (aworklist_cons_work Γ (work_infer e1 (conts_infabs (contd_infapp e2 cs)))))).
    + split; intros H. inversion H; subst; auto. apply a_wl_red__inf_app; auto.
    + single_rule IH HI m_inf_app.
  - (* tabs *)
    destruct e as [| | | | | | | e A]; try (right; intros H; inversion H; fail).
    set (P := fun X => a_wl_red (aworklist_cons_work (aworklist_cons_var (aworklist_cons_work Γ (work_applys cs (typ_all A))) X abind_tvar_empty)
            (work_check (open_exp_wrt_typ e (typ_var_f X)) (open_typ_wrt_typ A (typ_var_f X))))).
    set (N := nm_wl (aworklist_cons_work Γ (work_infer (exp_tabs (exp_anno e A)) cs))).
    assert (Hren : forall X Y, X `notin` N -> Y `notin` N -> P X -> P Y).
    { intros X Y HX HY HP. eapply (red_rename X Y); [|exact HP]. unfold N in *. simpl in *. sw_tmpl. }
    pick fresh X for N.
    assert (HX : P X \/ ~ P X).
    { apply IH. apply inv_inf_tabs; auto. apply notin_nm_dom. unfold N in Fr. simpl in Fr. fsetdec.
      apply m_inf_tabs. }
    destruct (cof1_dec P N Hren X Fr HX) as [Hc|Hc].
    + left. destruct Hc as [L Hc]. apply a_wl_red__inf_tabs with (L := L). auto.
    + right. intros H. inversion H; subst. apply Hc. exists L. auto.
  - (* tapp *)
    apply (dec_iff _ (a_wl_red (aworklist_cons_work Γ (work_infer e (conts_inftapp B cs))))).
    + split; intros H. inversion H; subst; auto. apply a_wl_red__inf_tapp; auto.
    + single_rule IH HI m_inf_tapp.
  - (* anno *)
    apply (dec_iff _ (a_wl_red (aworklist_cons_work (aworklist_cons_work Γ (work_applys cs B)) (work_check e B)))).
    + split; intros H. inversion H; subst; auto. apply a_wl_red__inf_anno; auto.
    + apply IH. eapply inv_hd2; eauto; simpl; fsetdec. apply m_inf_anno.
Qed.

(* ====================== infabs ====================== *)

Lemma inv_infabs_split : forall Γ X cd X1 X2, Inv (aworklist_cons_work Γ (work_infabs (typ_var_f X) cd)) ->
  X1 `notin` dom (awl_to_aenv Γ) -> X2 `notin` dom (awl_to_aenv Γ) -> X1 <> X2 ->
  Inv (aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
        (work_infabs (typ_arrow (typ_var_f X1) (typ_var_f X2)) cd)).
Proof. intros. inv_pre. inv_fin. Qed.

Lemma dec_infabs : forall Γ A cd, Inv (aworklist_cons_work Γ (work_infabs A cd)) -> DIH (aworklist_cons_work Γ (work_infabs A cd)) ->
  a_wl_red (aworklist_cons_work Γ (work_infabs A cd)) \/ ~ a_wl_red (aworklist_cons_work Γ (work_infabs A cd)).
Proof.
  intros Γ A cd HI IH. destruct A as [| | | n | X | A1 A2 | A | A1 A2 | A1 A2].
  - right. intros H. inversion H.
  - right. intros H. inversion H.
  - apply (dec_iff _ (a_wl_red (aworklist_cons_work Γ (work_infabs (typ_arrow typ_top typ_bot) cd)))).
    + split; intros H. inversion H; subst; auto. apply a_wl_red__infabs_bot; auto.
    + single_rule IH HI m_infabs_bot.
  - right. intros H. inversion H.
  - destruct (binds_dec X abind_etvar_empty (awl_to_aenv Γ)) as [Hb|Hb].
    + set (I := fun X1 X2 => aworklist_cons_work (aworklist_cons_var (aworklist_cons_var Γ X1 abind_etvar_empty) X2 abind_etvar_empty)
                   (work_infabs (typ_arrow (typ_var_f X1) (typ_var_f X2)) cd)).
      set (N := nm_wl (aworklist_cons_work Γ (work_infabs (typ_var_f X) cd))).
      assert (HX : X `in` N) by (unfold N; simpl; fsetdec).
      destruct (split2_dec (aworklist_cons_work Γ (work_infabs (typ_var_f X) cd)) I X N HX) as [Hc|Hc]; auto.
      * intros. unfold I, N in *. simpl in *. sw_tmpl.
      * intros. unfold I, N in *. simpl in *. sw_tmpl.
      * intros. unfold I, N in *. split. apply inv_infabs_split with (X := X); auto; apply notin_nm_dom; simpl in *; fsetdec.
        simpl. split; fsetdec.
      * intros. eapply m_infabs_etvar; eauto.
      * left. destruct Hc as [L Hc]. apply a_wl_red__infabs_etvar with (L := L); auto.
      * right. intros H. inversion H; subst. apply Hc. exists L. auto.
    + right. intros H. inversion H; subst. auto.
  - apply (dec_iff _ (a_wl_red (aworklist_cons_work Γ (work_applyd cd A1 A2)))).
    + split; intros H. inversion H; subst; auto. apply a_wl_red__infabs_arr; auto.
    + single_rule IH HI m_infabs_arr.
  - set (P := fun X => a_wl_red (aworklist_cons_work (aworklist_cons_var Γ X abind_etvar_empty) (work_infabs (open_typ_wrt_typ A (typ_var_f X)) cd))).
    set (N := nm_wl (aworklist_cons_work Γ (work_infabs (typ_all A) cd))).
    assert (Hren : forall X Y, X `notin` N -> Y `notin` N -> P X -> P Y).
    { intros X Y HX HY HP. eapply (red_rename X Y); [|exact HP]. unfold N in *. simpl in *. sw_tmpl. }
    pick fresh X for N.
    assert (HX : P X \/ ~ P X).
    { apply IH. apply inv_infabs_all; auto. apply notin_nm_dom. unfold N in Fr. simpl in Fr. fsetdec.
      apply m_infabs_all. }
    destruct (cof1_dec P N Hren X Fr HX) as [Hc|Hc].
    + left. destruct Hc as [L Hc]. apply a_wl_red__infabs_all with (L := L). auto.
    + right. intros H. inversion H; subst. apply Hc. exists L. auto.
  - apply (dec_iff _ (a_wl_red (aworklist_cons_work Γ (work_infabs A1 (contd_infabsunion A2 cd))))).
    + split; intros H. inversion H; subst; auto. apply a_wl_red__infabs_union; auto.
    + single_rule IH HI m_infabs_union.
  - apply (dec_iff _ (a_wl_red (aworklist_cons_work Γ (work_infabs A1 cd)) \/ a_wl_red (aworklist_cons_work Γ (work_infabs A2 cd)))).
    + split; intros H. inversion H; subst; auto.
      destruct H. apply a_wl_red__infabs_inter1; auto. apply a_wl_red__infabs_inter2; auto.
    + apply dec_or. single_rule IH HI m_infabs_inter1. single_rule IH HI m_infabs_inter2.
Qed.

(* ====================== inftapp ====================== *)

Lemma dec_inftapp : forall Γ A B cs, Inv (aworklist_cons_work Γ (work_inftapp A B cs)) -> DIH (aworklist_cons_work Γ (work_inftapp A B cs)) ->
  a_wl_red (aworklist_cons_work Γ (work_inftapp A B cs)) \/ ~ a_wl_red (aworklist_cons_work Γ (work_inftapp A B cs)).
Proof.
  intros Γ A B cs HI IH. destruct A as [| | | n | X | A1 A2 | A | A1 A2 | A1 A2];
    try (right; intros H; inversion H; fail).
  - apply (dec_iff _ (a_wl_red (aworklist_cons_work Γ (work_applys cs typ_bot)))).
    + split; intros H. inversion H; subst; auto. apply a_wl_red__inftapp_bot; auto.
    + single_rule IH HI m_inftapp_bot.
  - apply (dec_iff _ (a_wl_red (aworklist_cons_work Γ (work_applys cs (open_typ_wrt_typ A B))))).
    + split; intros H. inversion H; subst; auto. apply a_wl_red__inftapp_all; auto.
    + apply IH; [|apply m_inftapp_all]. eapply inv_hd1; eauto. simpl.
      pose proof (ftv_open_upper A B). fsetdec.
  - apply (dec_iff _ (a_wl_red (aworklist_cons_work Γ (work_inftapp A1 B (conts_inftappunion A2 B cs))))).
    + split; intros H. inversion H; subst; auto. apply a_wl_red__inftapp_union; auto.
    + single_rule IH HI m_inftapp_union.
  - apply (dec_iff _ (a_wl_red (aworklist_cons_work Γ (work_inftapp A1 B cs)) \/ a_wl_red (aworklist_cons_work Γ (work_inftapp A2 B cs)))).
    + split; intros H. inversion H; subst; auto.
      destruct H. apply a_wl_red__inftapp_inter1; auto. apply a_wl_red__inftapp_inter2; auto.
    + apply dec_or. single_rule IH HI m_inftapp_inter1. single_rule IH HI m_inftapp_inter2.
Qed.

(* ====================== apply ====================== *)

Definition apc (cs:conts) (A:typ) : work :=
  match cs with
  | conts_infabs cd => work_infabs A cd
  | conts_inftapp B cs => work_inftapp A B cs
  | conts_inftappunion A2 B cs => work_inftappunion A A2 B cs
  | conts_unioninftapp A1 cs => work_unioninftapp A1 A cs
  | conts_sub B => work_sub A B
  end.

Lemma apc_spec : forall cs A w, apply_conts cs A w <-> w = apc cs A.
Proof.
  split; intros. destruct H; auto. subst. destruct cs; simpl; constructor.
Qed.

Definition apd (cd:contd) (A B:typ) : work :=
  match cd with
  | contd_infapp e cs => work_infapp A B e cs
  | contd_infabsunion A2 cd => work_infabsunion A B A2 cd
  | contd_unioninfabs B1 C1 cd => work_unioninfabs B1 C1 A B cd
  end.

Lemma apd_spec : forall cd A B w, apply_contd cd A B w <-> w = apd cd A B.
Proof.
  split; intros. destruct H; auto. subst. destruct cd; simpl; constructor.
Qed.

Lemma dec_applys : forall Γ cs A, Inv (aworklist_cons_work Γ (work_applys cs A)) -> DIH (aworklist_cons_work Γ (work_applys cs A)) ->
  a_wl_red (aworklist_cons_work Γ (work_applys cs A)) \/ ~ a_wl_red (aworklist_cons_work Γ (work_applys cs A)).
Proof.
  intros Γ cs A HI IH.
  apply (dec_iff _ (a_wl_red (aworklist_cons_work Γ (apc cs A)))).
  - split; intros H.
    + inversion H; subst. match goal with Ha : apply_conts _ _ _ |- _ => apply apc_spec in Ha; subst; auto end.
    + eapply a_wl_red__applys; eauto. apply apc_spec. auto.
  - assert (Hap : apply_conts cs A (apc cs A)) by (apply apc_spec; auto).
    apply IH. eapply inv_hd1; eauto. apply ftv_apply_conts; auto. apply m_applys; auto.
Qed.

Lemma dec_applyd : forall Γ cd A B, Inv (aworklist_cons_work Γ (work_applyd cd A B)) -> DIH (aworklist_cons_work Γ (work_applyd cd A B)) ->
  a_wl_red (aworklist_cons_work Γ (work_applyd cd A B)) \/ ~ a_wl_red (aworklist_cons_work Γ (work_applyd cd A B)).
Proof.
  intros Γ cd A B HI IH.
  apply (dec_iff _ (a_wl_red (aworklist_cons_work Γ (apd cd A B)))).
  - split; intros H.
    + inversion H; subst. match goal with Ha : apply_contd _ _ _ _ |- _ => apply apd_spec in Ha; subst; auto end.
    + eapply a_wl_red__applyd; eauto. apply apd_spec. auto.
  - assert (Hap : apply_contd cd A B (apd cd A B)) by (apply apd_spec; auto).
    apply IH. eapply inv_hd1; eauto. apply ftv_apply_contd; auto. apply m_applyd; auto.
Qed.

(* ====================== single-rule works ====================== *)

Lemma dec_infabsunion : forall Γ B1 C1 A2 cd, Inv (aworklist_cons_work Γ (work_infabsunion B1 C1 A2 cd)) ->
  DIH (aworklist_cons_work Γ (work_infabsunion B1 C1 A2 cd)) ->
  a_wl_red (aworklist_cons_work Γ (work_infabsunion B1 C1 A2 cd)) \/ ~ a_wl_red (aworklist_cons_work Γ (work_infabsunion B1 C1 A2 cd)).
Proof.
  intros. apply (dec_iff _ (a_wl_red (aworklist_cons_work Γ (work_infabs A2 (contd_unioninfabs B1 C1 cd))))).
  + split; intros H'. inversion H'; subst; auto. apply a_wl_red__infabsunion; auto.
  + single_rule H0 H m_infabsunion.
Qed.

Lemma dec_unioninfabs : forall Γ B1 C1 B2 C2 cd, Inv (aworklist_cons_work Γ (work_unioninfabs B1 C1 B2 C2 cd)) ->
  DIH (aworklist_cons_work Γ (work_unioninfabs B1 C1 B2 C2 cd)) ->
  a_wl_red (aworklist_cons_work Γ (work_unioninfabs B1 C1 B2 C2 cd)) \/ ~ a_wl_red (aworklist_cons_work Γ (work_unioninfabs B1 C1 B2 C2 cd)).
Proof.
  intros. apply (dec_iff _ (a_wl_red (aworklist_cons_work Γ (work_applyd cd (typ_intersection B1 B2) (typ_union C1 C2))))).
  + split; intros H'. inversion H'; subst; auto. apply a_wl_red__unioninfabs; auto.
  + single_rule H0 H m_unioninfabs.
Qed.

Lemma dec_infapp : forall Γ A B e cs, Inv (aworklist_cons_work Γ (work_infapp A B e cs)) ->
  DIH (aworklist_cons_work Γ (work_infapp A B e cs)) ->
  a_wl_red (aworklist_cons_work Γ (work_infapp A B e cs)) \/ ~ a_wl_red (aworklist_cons_work Γ (work_infapp A B e cs)).
Proof.
  intros. apply (dec_iff _ (a_wl_red (aworklist_cons_work (aworklist_cons_work Γ (work_applys cs B)) (work_check e A)))).
  + split; intros H'. inversion H'; subst; auto. apply a_wl_red__infapp; auto.
  + apply H0. eapply inv_hd2; eauto; simpl; fsetdec. apply m_infapp.
Qed.

Lemma dec_inftappunion : forall Γ C1 A2 B cs, Inv (aworklist_cons_work Γ (work_inftappunion C1 A2 B cs)) ->
  DIH (aworklist_cons_work Γ (work_inftappunion C1 A2 B cs)) ->
  a_wl_red (aworklist_cons_work Γ (work_inftappunion C1 A2 B cs)) \/ ~ a_wl_red (aworklist_cons_work Γ (work_inftappunion C1 A2 B cs)).
Proof.
  intros. apply (dec_iff _ (a_wl_red (aworklist_cons_work Γ (work_inftapp A2 B (conts_unioninftapp C1 cs))))).
  + split; intros H'. inversion H'; subst; auto. apply a_wl_red__inftappunion; auto.
  + single_rule H0 H m_inftappunion.
Qed.

Lemma dec_unioninftapp : forall Γ C1 C2 cs, Inv (aworklist_cons_work Γ (work_unioninftapp C1 C2 cs)) ->
  DIH (aworklist_cons_work Γ (work_unioninftapp C1 C2 cs)) ->
  a_wl_red (aworklist_cons_work Γ (work_unioninftapp C1 C2 cs)) \/ ~ a_wl_red (aworklist_cons_work Γ (work_unioninftapp C1 C2 cs)).
Proof.
  intros. apply (dec_iff _ (a_wl_red (aworklist_cons_work Γ (work_applys cs (typ_union C1 C2))))).
  + split; intros H'. inversion H'; subst; auto. apply a_wl_red__unioninftapp; auto.
  + single_rule H0 H m_unioninftapp.
Qed.
(* ===== P13 ===== *)

Lemma acc_Fm : forall K f, Acc (ltF K) f -> forall Γ, f = Fm Γ ->
  Acc (fun G1 G2 => ltF K (Fm G1) (Fm G2)) Γ.
Proof.
  intros K f H. induction H as [f _ IH]. intros Γ Hf. subst.
  constructor. intros G HG. apply (IH (Fm G)); auto.
Qed.

Lemma dec_main : forall K Γ, Inv Γ -> (forall m, K <= m -> Fm Γ m = 0) -> a_wl_red Γ \/ ~ a_wl_red Γ.
Proof.
  intros K Γ.
  pose proof (acc_Fm K (Fm Γ) (ltF_wf K (Fm Γ)) Γ eq_refl) as Hacc.
  induction Hacc as [Γ _ IH].
  intros HI HK.
  assert (DI : DIH Γ).
  { intros Γ' HI' Hlt. destruct (ltU_ltF K _ _ Hlt HK) as [Hlt' HK']. apply IH; auto. }
  destruct Γ as [| Γ X b | Γ w].
  - left. constructor.
  - apply (dec_iff _ (a_wl_red Γ)).
    + split; intros H. inversion H; auto. constructor; auto.
    + apply DI. eapply Inv_gc; eauto. apply m_gc; auto.
  - destruct w.
    + apply dec_infer; auto.
    + apply dec_check; auto.
    + apply dec_infabs; auto.
    + apply dec_infabsunion; auto.
    + apply dec_infapp; auto.
    + apply dec_inftapp; auto.
    + apply dec_sub; auto.
    + apply dec_inftappunion; auto.
    + apply dec_unioninftapp; auto.
    + apply dec_unioninfabs; auto.
    + apply dec_applys; auto.
    + apply dec_applyd; auto.
Qed.



Open Scope aworklist_scope.

Open Scope dworklist_scope.

Theorem a_wf_wl_red_decidable_thm : forall Γ,
  ⊢ᵃʷₛ Γ ->
  Γ ⟶ᵃʷ⁎⋅ \/ ~ Γ ⟶ᵃʷ⁎⋅.
Proof.
  intros. destruct (Fm_support Γ) as [K HK]. apply (dec_main K); auto. apply wf_wl_inv; auto.
Qed.
