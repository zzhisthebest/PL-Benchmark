From CBPV Require Import StrongReduction AbstractReductionSystems.
From Stdlib Require Import FunctionalExtensionality.


Scheme value_ind2 := Induction for value Sort Prop
  with comp_ind2 := Induction for comp Sort Prop.
Combined Scheme syntax_ind from value_ind2, comp_ind2.

Arguments up_ren : simpl never.
Arguments up_value_value : simpl never.
Arguments upRen_value_value : simpl never.

Ltac rw_ihs := repeat match goal with H : forall _, _ |- _ => rewrite H | H : _ = _ |- _ => rewrite H end.

Lemma up_ren_ren {k l m} (xi : fin k -> fin l) (zeta : fin l -> fin m) :
  funcomp (upRen_value_value zeta) (upRen_value_value xi) = upRen_value_value (funcomp zeta xi).
Proof. apply functional_extensionality; intros [x|]; reflexivity. Qed.

Lemma ren_ren k :
  (forall (s : value k) l m (xi : fin k -> fin l) (zeta : fin l -> fin m),
     ren_value zeta (ren_value xi s) = ren_value (funcomp zeta xi) s) /\
  (forall (s : comp k) l m (xi : fin k -> fin l) (zeta : fin l -> fin m),
     ren_comp zeta (ren_comp xi s) = ren_comp (funcomp zeta xi) s).
Proof.
  revert k; apply syntax_ind; intros; cbn; rw_ihs; rewrite ?up_ren_ren; reflexivity.
Qed.

Lemma up_ren_subst {k l m} (xi : fin k -> fin l) (tau : fin l -> value m) :
  funcomp (up_value_value tau) (upRen_value_value xi) = up_value_value (funcomp tau xi).
Proof. apply functional_extensionality; intros [x|]; reflexivity. Qed.

Lemma ren_subst k :
  (forall (s : value k) l m (xi : fin k -> fin l) (tau : fin l -> value m),
     subst_value tau (ren_value xi s) = subst_value (funcomp tau xi) s) /\
  (forall (s : comp k) l m (xi : fin k -> fin l) (tau : fin l -> value m),
     subst_comp tau (ren_comp xi s) = subst_comp (funcomp tau xi) s).
Proof.
  revert k; apply syntax_ind; intros; cbn; rw_ihs; rewrite ?up_ren_subst; reflexivity.
Qed.

Lemma up_subst_ren {k l m} (sigma : fin k -> value l) (xi : fin l -> fin m) :
  funcomp (ren_value (upRen_value_value xi)) (up_value_value sigma)
  = up_value_value (funcomp (ren_value xi) sigma).
Proof.
  apply functional_extensionality; intros [x|]; [|reflexivity].
  cbn. unfold up_value_value, funcomp; cbn.
  rewrite !(proj1 (ren_ren _)). reflexivity.
Qed.

Lemma subst_ren k :
  (forall (s : value k) l m (sigma : fin k -> value l) (xi : fin l -> fin m),
     ren_value xi (subst_value sigma s) = subst_value (funcomp (ren_value xi) sigma) s) /\
  (forall (s : comp k) l m (sigma : fin k -> value l) (xi : fin l -> fin m),
     ren_comp xi (subst_comp sigma s) = subst_comp (funcomp (ren_value xi) sigma) s).
Proof.
  revert k; apply syntax_ind; intros; cbn; rw_ihs; rewrite ?up_subst_ren; reflexivity.
Qed.

Lemma up_subst_subst {k l m} (sigma : fin k -> value l) (tau : fin l -> value m) :
  funcomp (subst_value (up_value_value tau)) (up_value_value sigma)
  = up_value_value (funcomp (subst_value tau) sigma).
Proof.
  apply functional_extensionality; intros [x|]; [|reflexivity].
  unfold up_value_value at 2 3, funcomp; cbn.
  rewrite (proj1 (ren_subst _)), (proj1 (subst_ren _)). reflexivity.
Qed.

Lemma subst_subst k :
  (forall (s : value k) l m (sigma : fin k -> value l) (tau : fin l -> value m),
     subst_value tau (subst_value sigma s) = subst_value (funcomp (subst_value tau) sigma) s) /\
  (forall (s : comp k) l m (sigma : fin k -> value l) (tau : fin l -> value m),
     subst_comp tau (subst_comp sigma s) = subst_comp (funcomp (subst_value tau) sigma) s).
Proof.
  revert k; apply syntax_ind; intros; cbn; rw_ihs; rewrite ?up_subst_subst; reflexivity.
Qed.

Lemma up_id {k} : up_value_value (@var_value k) = @var_value (S k).
Proof. apply functional_extensionality; intros [x|]; reflexivity. Qed.

Lemma subst_id k :
  (forall (s : value k), subst_value var_value s = s) /\
  (forall (s : comp k), subst_comp var_value s = s).
Proof.
  revert k; apply syntax_ind; intros; cbn; rewrite ?up_id; rw_ihs; reflexivity.
Qed.

Lemma up_ren_var {k l} (xi : fin k -> fin l) :
  up_value_value (funcomp var_value xi) = funcomp var_value (upRen_value_value xi).
Proof. apply functional_extensionality; intros [x|]; reflexivity. Qed.

Lemma ren_as_subst k :
  (forall (s : value k) l (xi : fin k -> fin l), ren_value xi s = subst_value (funcomp var_value xi) s) /\
  (forall (s : comp k) l (xi : fin k -> fin l), ren_comp xi s = subst_comp (funcomp var_value xi) s).
Proof.
  revert k; apply syntax_ind; intros; cbn; rewrite ?up_ren_var; rw_ihs; reflexivity.
Qed.

Lemma subst_beta {k l} (c : comp (S k)) (v : value k) (sigma : fin k -> value l) :
  subst_comp sigma (subst_comp (scons v var_value) c)
  = subst_comp (scons (subst_value sigma v) var_value) (subst_comp (up_value_value sigma) c).
Proof.
  rewrite !(proj2 (subst_subst _)). f_equal.
  apply functional_extensionality; intros [x|]; [|reflexivity].
  unfold up_value_value, funcomp; cbn.
  rewrite (proj1 (ren_subst _)). symmetry. apply (proj1 (subst_id _)).
Qed.

Lemma subst_beta2 {k l} (c : comp (S (S k))) (v1 v2 : value k) (sigma : fin k -> value l) :
  subst_comp sigma (subst_comp (scons v2 (scons v1 var_value)) c)
  = subst_comp (scons (subst_value sigma v2) (scons (subst_value sigma v1) var_value))
      (subst_comp (up_value_value (up_value_value sigma)) c).
Proof.
  rewrite !(proj2 (subst_subst _)). f_equal.
  apply functional_extensionality; intros [ [x|] |]; try reflexivity.
  unfold up_value_value, funcomp; cbn.
  rewrite !(proj1 (ren_subst _)). symmetry. apply (proj1 (subst_id _)).
Qed.

Lemma ren_beta {k l} (c : comp (S k)) (v : value k) (xi : fin k -> fin l) :
  ren_comp xi (subst_comp (scons v var_value) c)
  = subst_comp (scons (ren_value xi v) var_value) (ren_comp (upRen_value_value xi) c).
Proof.
  rewrite !(proj2 (ren_as_subst _)), !(proj1 (ren_as_subst _)), <- up_ren_var.
  apply subst_beta.
Qed.

Lemma ren_beta2 {k l} (c : comp (S (S k))) (v1 v2 : value k) (xi : fin k -> fin l) :
  ren_comp xi (subst_comp (scons v2 (scons v1 var_value)) c)
  = subst_comp (scons (ren_value xi v2) (scons (ren_value xi v1) var_value))
      (ren_comp (upRen_value_value (upRen_value_value xi)) c).
Proof.
  rewrite !(proj2 (ren_as_subst _)), !(proj1 (ren_as_subst _)), <- !up_ren_var.
  apply subst_beta2.
Qed.

(* Parallel reduction *)

Inductive par {n : nat} : comp n -> comp n -> Prop :=
| parCu : par cu cu
| parForce v v' : @parv n v v' -> par (force v) (force v')
| parLambda c c' : @par (S n) c c' -> par (lambda c) (lambda c')
| parApp c c' v v' : @par n c c' -> @parv n v v' -> par (app c v) (app c' v')
| parTuple c1 c1' c2 c2' : @par n c1 c1' -> @par n c2 c2' -> par (tuple c1 c2) (tuple c1' c2')
| parRet v v' : @parv n v v' -> par (ret v) (ret v')
| parLetin c1 c1' c2 c2' : @par n c1 c1' -> @par (S n) c2 c2' -> par (letin c1 c2) (letin c1' c2')
| parProj b c c' : @par n c c' -> par (proj b c) (proj b c')
| parCaseZ v v' : @parv n v v' -> par (caseZ v) (caseZ v')
| parCaseS v v' c1 c1' c2 c2' : @parv n v v' -> @par (S n) c1 c1' -> @par (S n) c2 c2' ->
    par (caseS v c1 c2) (caseS v' c1' c2')
| parCaseP v v' c c' : @parv n v v' -> @par (S (S n)) c c' -> par (caseP v c) (caseP v' c')
| parForceBeta c c' : @par n c c' -> par (force (thunk c)) c'
| parAppBeta c c' v v' : @par (S n) c c' -> @parv n v v' ->
    par (app (lambda c) v) (subst_comp (scons v' var_value) c')
| parProjBeta b c1 c1' c2 c2' : @par n c1 c1' -> @par n c2 c2' ->
    par (proj b (tuple c1 c2)) (if b then c1' else c2')
| parLetinBeta v v' c c' : @parv n v v' -> @par (S n) c c' ->
    par (letin (ret v) c) (subst_comp (scons v' var_value) c')
| parCaseSBeta b v v' c1 c1' c2 c2' : @parv n v v' -> @par (S n) c1 c1' -> @par (S n) c2 c2' ->
    par (caseS (inj b v) c1 c2) (subst_comp (scons v' var_value) (if b then c1' else c2'))
| parCasePBeta v1 v1' v2 v2' c c' : @parv n v1 v1' -> @parv n v2 v2' -> @par (S (S n)) c c' ->
    par (caseP (pair v1 v2) c) (subst_comp (scons v2' (scons v1' var_value)) c')
with parv {n : nat} : value n -> value n -> Prop :=
| parVar x : parv (var_value x) (var_value x)
| parU : parv u u
| parPair v1 v1' v2 v2' : @parv n v1 v1' -> @parv n v2 v2' -> parv (pair v1 v2) (pair v1' v2')
| parInj b v v' : @parv n v v' -> parv (inj b v) (inj b v')
| parThunk c c' : @par n c c' -> parv (thunk c) (thunk c').

Scheme par_ind2 := Minimality for par Sort Prop
  with parv_ind2 := Minimality for parv Sort Prop.
Combined Scheme par_mut from par_ind2, parv_ind2.


Lemma par_refl k : (forall v : value k, parv v v) /\ (forall c : comp k, par c c).
Proof. revert k; apply syntax_ind; intros; constructor; assumption. Qed.

Lemma par_ren n :
  (forall s t, @par n s t -> forall m (xi : fin n -> fin m), par (ren_comp xi s) (ren_comp xi t)) /\
  (forall s t, @parv n s t -> forall m (xi : fin n -> fin m), parv (ren_value xi s) (ren_value xi t)).
Proof.
  revert n; apply par_mut; intros; cbn; rewrite ?ren_beta, ?ren_beta2.
  all: try (constructor; auto; fail).
  all: destruct b; first [eapply (parProjBeta true) | eapply (parProjBeta false)
                   | eapply (parCaseSBeta true) | eapply (parCaseSBeta false)]; eauto.
Qed.

Lemma par_up {k l} (sigma tau : fin k -> value l) :
  (forall x, parv (sigma x) (tau x)) ->
  forall x, parv (up_value_value sigma x) (up_value_value tau x).
Proof.
  intros H [x|]; unfold up_value_value; cbn; [apply (proj2 (par_ren _)); auto | constructor].
Qed.

Lemma par_subst n :
  (forall s t, @par n s t -> forall m (sigma tau : fin n -> value m),
      (forall x, parv (sigma x) (tau x)) -> par (subst_comp sigma s) (subst_comp tau t)) /\
  (forall s t, @parv n s t -> forall m (sigma tau : fin n -> value m),
      (forall x, parv (sigma x) (tau x)) -> parv (subst_value sigma s) (subst_value tau t)).
Proof.
  revert n; apply par_mut; intros; cbn; rewrite ?subst_beta, ?subst_beta2.
  all: try solve [auto | constructor; auto using par_up].
  all: destruct b; first [eapply (parProjBeta true) | eapply (parProjBeta false)
                   | eapply (parCaseSBeta true) | eapply (parCaseSBeta false)]; eauto using par_up.
Qed.

Lemma par_beta {k} (c c' : comp (S k)) (v v' : value k) :
  par c c' -> parv v v' ->
  par (subst_comp (scons v var_value) c) (subst_comp (scons v' var_value) c').
Proof.
  intros Hc Hv. apply (proj1 (par_subst _)); auto.
  intros [x|]; cbn; [constructor | auto].
Qed.

Lemma par_beta2 {k} (c c' : comp (S (S k))) (v1 v1' v2 v2' : value k) :
  par c c' -> parv v1 v1' -> parv v2 v2' ->
  par (subst_comp (scons v2 (scons v1 var_value)) c) (subst_comp (scons v2' (scons v1' var_value)) c').
Proof.
  intros Hc Hv1 Hv2. apply (proj1 (par_subst _)); auto.
  intros [ [x|] |]; cbn; [constructor | auto | auto].
Qed.

(* Complete development *)

Fixpoint rho_v {n} (v : value n) : value n :=
  match v with
  | var_value x => var_value x
  | u => u
  | pair v1 v2 => pair (rho_v v1) (rho_v v2)
  | inj b v => inj b (rho_v v)
  | thunk c => thunk (rho_c c)
  end
with rho_c {n} (c : comp n) : comp n :=
  match c with
  | cu => cu
  | force v => match v with thunk c' => rho_c c' | _ => force (rho_v v) end
  | lambda c => lambda (rho_c c)
  | app c v => match c with
               | lambda c' => subst_comp (scons (rho_v v) var_value) (rho_c c')
               | _ => app (rho_c c) (rho_v v) end
  | tuple c1 c2 => tuple (rho_c c1) (rho_c c2)
  | ret v => ret (rho_v v)
  | letin c1 c2 => match c1 with
                   | ret v => subst_comp (scons (rho_v v) var_value) (rho_c c2)
                   | _ => letin (rho_c c1) (rho_c c2) end
  | proj b c => match c with
                | tuple c1 c2 => if b then rho_c c1 else rho_c c2
                | _ => proj b (rho_c c) end
  | caseZ v => caseZ (rho_v v)
  | caseS v c1 c2 => match v with
                     | inj b v' => subst_comp (scons (rho_v v') var_value) (if b then rho_c c1 else rho_c c2)
                     | _ => caseS (rho_v v) (rho_c c1) (rho_c c2) end
  | caseP v c => match v with
                 | pair v1 v2 => subst_comp (scons (rho_v v2) (scons (rho_v v1) var_value)) (rho_c c)
                 | _ => caseP (rho_v v) (rho_c c) end
  end.

Lemma triangle n :
  (forall s t, @par n s t -> par t (rho_c s)) /\
  (forall s t, @parv n s t -> parv t (rho_v s)).
Proof.
  revert n; apply par_mut; intros; cbn; try (constructor; assumption).
  - (* force *)
    destruct v; simpl in *; try (constructor; assumption).
    inversion H; subst. inversion H0; subst. constructor; assumption.
  - (* app *)
    destruct c; simpl in *; try (constructor; assumption).
    inversion H; subst. inversion H0; subst. constructor; assumption.
  - (* letin *)
    destruct c1; simpl in *; try (constructor; assumption).
    inversion H; subst. inversion H0; subst. constructor; assumption.
  - (* proj *)
    destruct c; simpl in *; try (constructor; assumption).
    inversion H; subst. inversion H0; subst. constructor; assumption.
  - (* caseS *)
    destruct v; simpl in *; try (constructor; assumption).
    inversion H; subst. inversion H0; subst. constructor; assumption.
  - (* caseP *)
    destruct v; simpl in *; try (constructor; assumption).
    inversion H; subst. inversion H0; subst. constructor; assumption.
  - (* force beta *) assumption.
  - apply par_beta; assumption.
  - destruct b; assumption.
  - apply par_beta; assumption.
  - apply par_beta; destruct b; assumption.
  - apply par_beta2; assumption.
Qed.

(* Abstract reduction systems *)

Lemma star_trans {X} (R : X -> X -> Prop) x y z : star R x y -> star R y z -> star R x z.
Proof. induction 1; intros; [assumption | econstructor; eauto]. Qed.

Lemma star1 {X} (R : X -> X -> Prop) x y : R x y -> star R x y.
Proof. intros; econstructor; [eassumption | constructor]. Qed.

Lemma star_map {X Y} (R : X -> X -> Prop) (S : Y -> Y -> Prop) (f : X -> Y) :
  (forall x y, R x y -> S (f x) (f y)) -> forall x y, star R x y -> star S (f x) (f y).
Proof. intros H x y Hs; induction Hs; [constructor | econstructor; eauto]. Qed.

Lemma strip {X} {R : X -> X -> Prop} :
  diamond R -> forall x y z, R x y -> star R x z -> exists2 w, star R y w & R z w.
Proof.
  intros D x y z H1 H2; revert y H1; induction H2 as [x|x x' z H H2 IH]; intros y H1.
  - exists y; [constructor | assumption].
  - destruct (D _ _ _ H1 H) as [w Hyw Hx'w].
    destruct (IH _ Hx'w) as [w' Hw Hzw'].
    exists w'; [econstructor; eauto | assumption].
Qed.

Lemma diamond_star {X} {R : X -> X -> Prop} : diamond R -> diamond (star R).
Proof.
  intros D x y z H1; revert z; induction H1 as [x|x x' y H H1 IH]; intros z H2.
  - exists z; [assumption | constructor].
  - destruct (strip D _ _ _ H H2) as [w Hx'w Hzw].
    destruct (IH _ Hx'w) as [v Hyv Hwv].
    exists v; [assumption | econstructor; eauto].
Qed.

Lemma confluent_via {X} (R S : X -> X -> Prop) :
  (forall x y, R x y -> S x y) -> (forall x y, S x y -> star R x y) -> diamond S -> confluent R.
Proof.
  intros H1 H2 D x y z Hy Hz.
  assert (E1 : forall a b, star R a b -> star S a b)
    by (induction 1; econstructor; eauto).
  assert (E2 : forall a b, star S a b -> star R a b)
    by (induction 1; [constructor | eapply star_trans; eauto]).
  destruct (diamond_star D _ _ _ (E1 _ _ Hy) (E1 _ _ Hz)) as [w Hw1 Hw2].
  exists w; auto.
Qed.

(* Single steps are parallel steps *)

Scheme sstep_ind2 := Minimality for sstep Sort Prop
  with sstep_value_ind2 := Minimality for sstep_value Sort Prop.
Combined Scheme sstep_mut from sstep_ind2, sstep_value_ind2.

Lemma parv_refl {k} (v : value k) : parv v v.
Proof. apply par_refl. Qed.

Lemma par_refl' {k} (c : comp k) : par c c.
Proof. apply par_refl. Qed.

Lemma sstep_par n :
  (forall s t, @sstep n s t -> par s t) /\ (forall s t, @sstep_value n s t -> parv s t).
Proof.
  revert n; apply sstep_mut; intros; try solve [constructor; auto using parv_refl, par_refl'].
  destruct H; subst; cbv [subst1 Subst_comp ids VarInstance_value].
  - constructor; apply par_refl'.
  - constructor; auto using parv_refl, par_refl'.
  - constructor; auto using parv_refl, par_refl'.
  - constructor; auto using parv_refl, par_refl'.
  - constructor; auto using parv_refl, par_refl'.
  - constructor; auto using parv_refl, par_refl'.
Qed.

(* Parallel steps are sequences of single steps *)

Section StarCongruence.
Variable n : nat.
Implicit Types (c : comp n) (v : value n).

Lemma star_force v v' : v ↪ᵥ* v' -> force v ↪* force v'.
Proof. apply (star_map sstep_value sstep (fun v => force v)); eauto using sstep. Qed.

Lemma star_app c c' v v' : c ↪* c' -> v ↪ᵥ* v' -> app c v ↪* app c' v'.
Proof.
  intros; eapply star_trans with (y := app c' v);
    [apply (star_map sstep sstep (fun c => app c v)) | apply (star_map sstep_value sstep (fun v => app c' v))]; eauto using sstep.
Qed.

Lemma star_tuple c1 c1' c2 c2' : c1 ↪* c1' -> c2 ↪* c2' -> tuple c1 c2 ↪* tuple c1' c2'.
Proof.
  intros; eapply star_trans with (y := tuple c1' c2);
    [apply (star_map sstep sstep (fun c => tuple c c2)) | apply (star_map sstep sstep (fun c => tuple c1' c))]; eauto using sstep.
Qed.

Lemma star_ret v v' : v ↪ᵥ* v' -> ret v ↪* ret v'.
Proof. apply (star_map sstep_value sstep (fun v => ret v)); eauto using sstep. Qed.

Lemma star_letin c1 c1' (c2 c2' : comp (S n)) : c1 ↪* c1' -> c2 ↪* c2' -> letin c1 c2 ↪* letin c1' c2'.
Proof.
  intros; eapply star_trans with (y := letin c1' c2);
    [apply (star_map sstep sstep (fun c => letin c c2)) | apply (star_map sstep sstep (fun (d : comp (S n)) => letin c1' d))]; eauto using sstep.
Qed.

Lemma star_proj b c c' : c ↪* c' -> proj b c ↪* proj b c'.
Proof. apply (star_map sstep sstep (fun c => proj b c)); eauto using sstep. Qed.

Lemma star_caseZ v v' : v ↪ᵥ* v' -> caseZ v ↪* caseZ v'.
Proof. apply (star_map sstep_value sstep (fun v => caseZ v)); eauto using sstep. Qed.

Lemma star_caseS v v' (c1 c1' c2 c2' : comp (S n)) :
  v ↪ᵥ* v' -> c1 ↪* c1' -> c2 ↪* c2' -> caseS v c1 c2 ↪* caseS v' c1' c2'.
Proof.
  intros; eapply star_trans with (y := caseS v' c1 c2); [apply (star_map sstep_value sstep (fun v => caseS v c1 c2)); eauto using sstep|].
  eapply star_trans with (y := caseS v' c1' c2); [apply (star_map sstep sstep (fun (d : comp (S n)) => caseS v' d c2)) | apply (star_map sstep sstep (fun (d : comp (S n)) => caseS v' c1' d))];
    eauto using sstep.
Qed.

Lemma star_caseP v v' (c c' : comp (S (S n))) : v ↪ᵥ* v' -> c ↪* c' -> caseP v c ↪* caseP v' c'.
Proof.
  intros; eapply star_trans with (y := caseP v' c);
    [apply (star_map sstep_value sstep (fun v => caseP v c)) | apply (star_map sstep sstep (fun (d : comp (S (S n))) => caseP v' d))]; eauto using sstep.
Qed.

Lemma star_pair v1 v1' v2 v2' : v1 ↪ᵥ* v1' -> v2 ↪ᵥ* v2' -> pair v1 v2 ↪ᵥ* pair v1' v2'.
Proof.
  intros; eapply star_trans with (y := pair v1' v2);
    [apply (star_map sstep_value sstep_value (fun v => pair v v2)) | apply (star_map sstep_value sstep_value (fun v => pair v1' v))]; eauto using sstep_value.
Qed.

Lemma star_inj b v v' : v ↪ᵥ* v' -> inj b v ↪ᵥ* inj b v'.
Proof. apply (star_map sstep_value sstep_value (fun v => inj b v)); eauto using sstep_value. Qed.

Lemma star_thunk c c' : c ↪* c' -> thunk c ↪ᵥ* thunk c'.
Proof. apply (star_map sstep sstep_value (fun c => thunk c)); eauto using sstep_value. Qed.

End StarCongruence.

Lemma star_lambda n (c c' : comp (S n)) : c ↪* c' -> lambda c ↪* lambda c'.
Proof. apply (star_map sstep sstep (fun c => lambda c)); eauto using sstep. Qed.

Lemma par_star n :
  (forall s t, @par n s t -> s ↪* t) /\ (forall s t, @parv n s t -> s ↪ᵥ* t).
Proof.
  revert n; apply par_mut; intros;
    eauto using star_force, star_lambda, star_app, star_tuple, star_ret, star_letin, star_proj,
      star_caseZ, star_caseS, star_caseP, star_pair, star_inj, star_thunk, starRefl.
  - eapply star_trans; [apply star_force, star_thunk; eassumption|].
    apply star1, sstepPrimitive; constructor.
  - eapply star_trans; [apply star_app; [apply star_lambda|]; eassumption|].
    apply star1, sstepPrimitive; constructor; reflexivity.
  - eapply star_trans; [apply star_proj, star_tuple; eassumption|].
    apply star1, sstepPrimitive; constructor; reflexivity.
  - eapply star_trans; [apply star_letin; [apply star_ret|]; eassumption|].
    apply star1, sstepPrimitive; constructor; reflexivity.
  - eapply star_trans; [apply star_caseS; [apply star_inj| |]; eassumption|].
    apply star1, sstepPrimitive; constructor; reflexivity.
  - eapply star_trans; [apply star_caseP; [apply star_pair|]; eassumption|].
    apply star1, sstepPrimitive; constructor; reflexivity.
Qed.

Theorem confluence n:
   confluent (@sstep n) /\ confluent (@sstep_value n).
Proof.
  split; eapply confluent_via.
  - apply sstep_par.
  - apply par_star.
  - intros x y z H1 H2; exists (rho_c x); apply triangle; assumption.
  - apply sstep_par.
  - apply par_star.
  - intros x y z H1 H2; exists (rho_v x); apply triangle; assumption.
Qed.

