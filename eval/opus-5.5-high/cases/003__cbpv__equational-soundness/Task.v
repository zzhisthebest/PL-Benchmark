Set Implicit Arguments.
From CBPV Require Import ObservationalEquivalence StrongReduction AbstractReductionSystems.
From Stdlib Require Import FunctionalExtensionality.

Scheme value_ind' := Induction for value Sort Prop
  with comp_ind' := Induction for comp Sort Prop.
Combined Scheme syn_ind from value_ind', comp_ind'.

(** * Substitution lemmas *)

Lemma up_ren_ren k l n (xi: fin k -> fin l) (zeta: fin l -> fin n):
  funcomp (up_ren zeta) (up_ren xi) = up_ren (funcomp zeta xi).
Proof. apply functional_extensionality; intros [x|]; reflexivity. Qed.

Ltac syn_solve L :=
  intros; cbn; f_equal;
  repeat (first [progress (unfold upRen_value_value; rewrite ?L) | match goal with H : _ |- _ => progress (rewrite H) end]);
  unfold upRen_value_value; rewrite ?L; reflexivity.

Lemma ren_ren n:
  (forall (s: value n) k l (xi: fin n -> fin k) (zeta: fin k -> fin l),
      ren_value zeta (ren_value xi s) = ren_value (funcomp zeta xi) s) /\
  (forall (s: comp n) k l (xi: fin n -> fin k) (zeta: fin k -> fin l),
      ren_comp zeta (ren_comp xi s) = ren_comp (funcomp zeta xi) s).
Proof. revert n; apply syn_ind; syn_solve up_ren_ren. Qed.

Lemma up_ren_subst k l n (xi: fin k -> fin l) (tau: fin l -> value n):
  funcomp (up_value_value tau) (up_ren xi) = up_value_value (funcomp tau xi).
Proof. apply functional_extensionality; intros [x|]; reflexivity. Qed.

Lemma ren_subst n:
  (forall (s: value n) k l (xi: fin n -> fin k) (tau: fin k -> value l),
      subst_value tau (ren_value xi s) = subst_value (funcomp tau xi) s) /\
  (forall (s: comp n) k l (xi: fin n -> fin k) (tau: fin k -> value l),
      subst_comp tau (ren_comp xi s) = subst_comp (funcomp tau xi) s).
Proof. revert n; apply syn_ind; syn_solve up_ren_subst. Qed.

Lemma up_subst_ren k l n (sigma: fin k -> value l) (xi: fin l -> fin n):
  funcomp (ren_value (up_ren xi)) (up_value_value sigma) = up_value_value (funcomp (ren_value xi) sigma).
Proof.
  apply functional_extensionality; intros [x|]; [|reflexivity].
  cbn. unfold funcomp. rewrite !(proj1 (ren_ren _)). reflexivity.
Qed.

Lemma subst_ren n:
  (forall (s: value n) k l (sigma: fin n -> value k) (xi: fin k -> fin l),
      ren_value xi (subst_value sigma s) = subst_value (funcomp (ren_value xi) sigma) s) /\
  (forall (s: comp n) k l (sigma: fin n -> value k) (xi: fin k -> fin l),
      ren_comp xi (subst_comp sigma s) = subst_comp (funcomp (ren_value xi) sigma) s).
Proof. revert n; apply syn_ind; syn_solve up_subst_ren. Qed.

Lemma up_subst_subst k l n (sigma: fin k -> value l) (tau: fin l -> value n):
  funcomp (subst_value (up_value_value tau)) (up_value_value sigma) = up_value_value (funcomp (subst_value tau) sigma).
Proof.
  apply functional_extensionality; intros [x|]; [|reflexivity].
  cbn. unfold funcomp. rewrite (proj1 (ren_subst _)), (proj1 (subst_ren _)). reflexivity.
Qed.

Lemma subst_subst n:
  (forall (s: value n) k l (sigma: fin n -> value k) (tau: fin k -> value l),
      subst_value tau (subst_value sigma s) = subst_value (funcomp (subst_value tau) sigma) s) /\
  (forall (s: comp n) k l (sigma: fin n -> value k) (tau: fin k -> value l),
      subst_comp tau (subst_comp sigma s) = subst_comp (funcomp (subst_value tau) sigma) s).
Proof. revert n; apply syn_ind; syn_solve up_subst_subst. Qed.

Lemma up_id n: @up_value_value n n var_value = var_value.
Proof. apply functional_extensionality; intros [x|]; reflexivity. Qed.

Lemma subst_id n:
  (forall (s: value n), subst_value var_value s = s) /\
  (forall (s: comp n), subst_comp var_value s = s).
Proof. revert n; apply syn_ind; syn_solve up_id. Qed.

Lemma up_ren_as_subst k l (xi: fin k -> fin l):
  funcomp var_value (up_ren xi) = up_value_value (funcomp var_value xi).
Proof. apply functional_extensionality; intros [x|]; reflexivity. Qed.

Lemma ren_as_subst n:
  (forall (s: value n) k (xi: fin n -> fin k), ren_value xi s = subst_value (funcomp var_value xi) s) /\
  (forall (s: comp n) k (xi: fin n -> fin k), ren_comp xi s = subst_comp (funcomp var_value xi) s).
Proof. revert n; apply syn_ind; syn_solve up_ren_as_subst. Qed.

(** single substitution lemmas *)
Lemma up_scons k l n (sigma: fin k -> value l) (w: value n) (tau: fin l -> value n):
  funcomp (subst_value (scons w tau)) (up_value_value sigma) = scons w (funcomp (subst_value tau) sigma).
Proof.
  apply functional_extensionality; intros [x|]; [|reflexivity].
  cbn. unfold funcomp. rewrite (proj1 (ren_subst _)). reflexivity.
Qed.

Lemma scons_subst k l (w: value k) (tau: fin k -> value l):
  funcomp (subst_value tau) (scons w var_value) = scons (subst_value tau w) tau.
Proof. apply functional_extensionality; intros [x|]; reflexivity. Qed.

Lemma subst_beta1 k l (c: comp (S k)) (sigma: fin k -> value l) w:
  subst_comp (scons w var_value) (subst_comp (up_value_value sigma) c) = subst_comp (scons w sigma) c.
Proof.
  rewrite (proj2 (subst_subst _)), up_scons. f_equal. f_equal.
  apply functional_extensionality; intros x. apply (proj1 (subst_id _)).
Qed.

Lemma subst_beta2 k l (c: comp (S k)) (tau: fin k -> value l) w:
  subst_comp tau (subst_comp (scons w var_value) c) = subst_comp (scons (subst_value tau w) tau) c.
Proof. rewrite (proj2 (subst_subst _)), scons_subst. reflexivity. Qed.

Lemma subst_beta1' k l (c: comp (S (S k))) (sigma: fin k -> value l) w1 w2:
  subst_comp (scons w2 (scons w1 var_value)) (subst_comp (up_value_value (up_value_value sigma)) c)
  = subst_comp (scons w2 (scons w1 sigma)) c.
Proof.
  rewrite (proj2 (subst_subst _)), up_scons, up_scons. f_equal. f_equal. f_equal.
  apply functional_extensionality; intros x. apply (proj1 (subst_id _)).
Qed.

Lemma subst_beta2' k l (c: comp (S (S k))) (tau: fin k -> value l) w1 w2:
  subst_comp tau (subst_comp (scons w2 (scons w1 var_value)) c)
  = subst_comp (scons (subst_value tau w2) (scons (subst_value tau w1) tau)) c.
Proof.
  rewrite (proj2 (subst_subst _)). f_equal.
  apply functional_extensionality; intros [ [x| ]| ]; reflexivity.
Qed.

(** * Parallel reduction *)

Inductive pval {n: nat} : value n -> value n -> Prop :=
| pvVar i : pval (var_value i) (var_value i)
| pvU : pval u u
| pvPair v1 v1' v2 v2' : pval v1 v1' -> pval v2 v2' -> pval (pair v1 v2) (pair v1' v2')
| pvInj b v v' : pval v v' -> pval (inj b v) (inj b v')
| pvThunk c c' : pcomp c c' -> pval (thunk c) (thunk c')
with pcomp {n: nat} : comp n -> comp n -> Prop :=
| pcCu : pcomp cu cu
| pcForce v v' : pval v v' -> pcomp (force v) (force v')
| pcLambda (c c': comp (S n)) : pcomp c c' -> pcomp (lambda c) (lambda c')
| pcApp c c' v v' : pcomp c c' -> pval v v' -> pcomp (app c v) (app c' v')
| pcTuple c1 c1' c2 c2' : pcomp c1 c1' -> pcomp c2 c2' -> pcomp (tuple c1 c2) (tuple c1' c2')
| pcRet v v' : pval v v' -> pcomp (ret v) (ret v')
| pcLetin c1 c1' (c2 c2': comp (S n)) : pcomp c1 c1' -> pcomp c2 c2' -> pcomp (letin c1 c2) (letin c1' c2')
| pcProj b c c' : pcomp c c' -> pcomp (proj b c) (proj b c')
| pcCaseZ v v' : pval v v' -> pcomp (caseZ v) (caseZ v')
| pcCaseS v v' (c1 c1' c2 c2': comp (S n)) : pval v v' -> pcomp c1 c1' -> pcomp c2 c2' ->
    pcomp (caseS v c1 c2) (caseS v' c1' c2')
| pcCaseP v v' (c c': comp (S (S n))) : pval v v' -> pcomp c c' -> pcomp (caseP v c) (caseP v' c')
| pcForceBeta c c' : pcomp c c' -> pcomp (force (thunk c)) c'
| pcAppBeta (c c': comp (S n)) v v' : pcomp c c' -> pval v v' ->
    pcomp (app (lambda c) v) (subst_comp (scons v' var_value) c')
| pcProjBeta (b: bool) c1 c1' c2 c2' : pcomp c1 c1' -> pcomp c2 c2' ->
    pcomp (proj b (tuple c1 c2)) (if b then c1' else c2')
| pcLetinBeta v v' (c c': comp (S n)) : pval v v' -> pcomp c c' ->
    pcomp (letin (ret v) c) (subst_comp (scons v' var_value) c')
| pcCaseSBeta (b: bool) v v' (c1 c1' c2 c2': comp (S n)) : pval v v' -> pcomp c1 c1' -> pcomp c2 c2' ->
    pcomp (caseS (inj b v) c1 c2) (subst_comp (scons v' var_value) (if b then c1' else c2'))
| pcCasePBeta v1 v1' v2 v2' (c c': comp (S (S n))) : pval v1 v1' -> pval v2 v2' -> pcomp c c' ->
    pcomp (caseP (pair v1 v2) c) (subst_comp (scons v2' (scons v1' var_value)) c').

Scheme pval_ind' := Minimality for pval Sort Prop
  with pcomp_ind' := Minimality for pcomp Sort Prop.
Combined Scheme par_ind from pval_ind', pcomp_ind'.

Global Hint Constructors pval pcomp : par.

Lemma par_refl n: (forall v: value n, pval v v) /\ (forall c: comp n, pcomp c c).
Proof. revert n; apply syn_ind; intros; eauto with par. Qed.

Lemma pval_refl n (v: value n) : pval v v. Proof. apply par_refl. Qed.
Lemma pcomp_refl n (c: comp n) : pcomp c c. Proof. apply par_refl. Qed.
Global Hint Resolve pval_refl pcomp_refl : par.

Lemma ren_beta1 k l (c: comp (S k)) (xi: fin k -> fin l) w:
  ren_comp xi (subst_comp (scons w var_value) c) =
  subst_comp (scons (ren_value xi w) var_value) (ren_comp (up_ren xi) c).
Proof.
  rewrite (proj2 (subst_ren _)), (proj2 (ren_subst _)). f_equal.
  apply functional_extensionality; intros [x| ]; reflexivity.
Qed.

Lemma ren_beta2 k l (c: comp (S (S k))) (xi: fin k -> fin l) w1 w2:
  ren_comp xi (subst_comp (scons w2 (scons w1 var_value)) c) =
  subst_comp (scons (ren_value xi w2) (scons (ren_value xi w1) var_value)) (ren_comp (up_ren (up_ren xi)) c).
Proof.
  rewrite (proj2 (subst_ren _)), (proj2 (ren_subst _)). f_equal.
  apply functional_extensionality; intros [ [x| ]| ]; reflexivity.
Qed.

Lemma par_ren n:
  (forall (v v': value n), pval v v' -> forall k (xi: fin n -> fin k), pval (ren_value xi v) (ren_value xi v')) /\
  (forall (c c': comp n), pcomp c c' -> forall k (xi: fin n -> fin k), pcomp (ren_comp xi c) (ren_comp xi c')).
Proof.
  revert n; apply par_ind; intros; cbn; rewrite ?ren_beta1, ?ren_beta2; eauto with par.
  - destruct b; [eapply (pcProjBeta true) | eapply (pcProjBeta false)]; eauto.
  - destruct b; [eapply (pcCaseSBeta true) | eapply (pcCaseSBeta false)]; eauto.
Qed.

Lemma par_up n k (sigma tau: fin n -> value k):
  (forall i, pval (sigma i) (tau i)) -> forall i, pval (up_value_value sigma i) (up_value_value tau i).
Proof. intros H [i| ]; cbn; [apply par_ren, H | constructor]. Qed.

Lemma par_subst n:
  (forall (v v': value n), pval v v' -> forall k (sigma tau: fin n -> value k),
      (forall i, pval (sigma i) (tau i)) -> pval (subst_value sigma v) (subst_value tau v')) /\
  (forall (c c': comp n), pcomp c c' -> forall k (sigma tau: fin n -> value k),
      (forall i, pval (sigma i) (tau i)) -> pcomp (subst_comp sigma c) (subst_comp tau c')).
Proof.
  revert n; apply par_ind; intros; cbn; try solve [auto | constructor; eauto using par_up].
  all: try (rewrite subst_beta2, <- subst_beta1); try (rewrite subst_beta2', <- subst_beta1').
  all: try (destruct b; [eapply (pcProjBeta true) | eapply (pcProjBeta false)]; now eauto).
  all: try (destruct b; [eapply (pcCaseSBeta true) | eapply (pcCaseSBeta false)]; now eauto using par_up).
  all: try (constructor; now eauto using par_up).
  all: eapply pcForceBeta; eauto.
Qed.

Lemma par_beta n (c c': comp (S n)) v v':
  pcomp c c' -> pval v v' -> pcomp (subst_comp (scons v var_value) c) (subst_comp (scons v' var_value) c').
Proof. intros; apply par_subst; auto. intros [i| ]; cbn; auto with par. Qed.

Lemma par_beta2 n (c c': comp (S (S n))) v1 v1' v2 v2':
  pcomp c c' -> pval v1 v1' -> pval v2 v2' ->
  pcomp (subst_comp (scons v2 (scons v1 var_value)) c) (subst_comp (scons v2' (scons v1' var_value)) c').
Proof. intros; apply par_subst; auto. intros [ [i| ]| ]; cbn; auto with par. Qed.

(** * Reduction sequences *)

Lemma star_trans X (R: X -> X -> Prop) x y z: star R x y -> star R y z -> star R x z.
Proof. induction 1; eauto using star. Qed.

Lemma star_map X Y (R: X -> X -> Prop) (S: Y -> Y -> Prop) (f: X -> Y):
  (forall x y, R x y -> S (f x) (f y)) -> forall x y, star R x y -> star S (f x) (f y).
Proof. intros H x y; induction 1; eauto using star. Qed.

Lemma step_star n (c c': comp n): step c c' -> star step c c'.
Proof. eauto using star. Qed.

(** strong steps are parallel steps *)
Scheme sstep_ind'' := Minimality for sstep Sort Prop
  with sstep_value_ind'' := Minimality for sstep_value Sort Prop.
Combined Scheme sstep_mut_ind from sstep_ind'', sstep_value_ind''.

Lemma pstep_par n (c c': comp n): pstep c c' -> pcomp c c'.
Proof.
  destruct 1; subst; eauto with par.
Qed.

Lemma sstep_par n:
  (forall (c c': comp n), sstep c c' -> pcomp c c') /\
  (forall (v v': value n), sstep_value v v' -> pval v v').
Proof. revert n; apply sstep_mut_ind; intros; eauto using pstep_par with par. Qed.

(** * Internal parallel reduction *)

Inductive ipar {n: nat} : comp n -> comp n -> Prop :=
| ipCu : ipar cu cu
| ipForce v v' : pval v v' -> ipar (force v) (force v')
| ipLambda (c c': comp (S n)) : pcomp c c' -> ipar (lambda c) (lambda c')
| ipApp c c' v v' : ipar c c' -> pval v v' -> ipar (app c v) (app c' v')
| ipTuple c1 c1' c2 c2' : pcomp c1 c1' -> pcomp c2 c2' -> ipar (tuple c1 c2) (tuple c1' c2')
| ipRet v v' : pval v v' -> ipar (ret v) (ret v')
| ipLetin c1 c1' (c2 c2': comp (S n)) : ipar c1 c1' -> pcomp c2 c2' -> ipar (letin c1 c2) (letin c1' c2')
| ipProj b c c' : ipar c c' -> ipar (proj b c) (proj b c')
| ipCaseZ v v' : pval v v' -> ipar (caseZ v) (caseZ v')
| ipCaseS v v' (c1 c1' c2 c2': comp (S n)) : pval v v' -> pcomp c1 c1' -> pcomp c2 c2' ->
    ipar (caseS v c1 c2) (caseS v' c1' c2')
| ipCaseP v v' (c c': comp (S (S n))) : pval v v' -> pcomp c c' -> ipar (caseP v c) (caseP v' c').

Global Hint Constructors ipar : par.

Lemma ipar_par n (c c': comp n): ipar c c' -> pcomp c c'.
Proof. induction 1; eauto with par. Qed.

Lemma subst_par n k (sigma tau: fin n -> value k) :
  (forall i, pval (sigma i) (tau i)) -> forall c c', pcomp c c' -> pcomp (subst_comp sigma c) (subst_comp tau c').
Proof. intros; apply par_subst; auto. Qed.

Lemma subst_parv n k (sigma tau: fin n -> value k) :
  (forall i, pval (sigma i) (tau i)) -> forall v v', pval v v' -> pval (subst_value sigma v) (subst_value tau v').
Proof. intros; apply par_subst; auto. Qed.

Lemma par_scons n k (sigma tau: fin n -> value k) w w' :
  (forall i, pval (sigma i) (tau i)) -> pval w w' -> forall i, pval (scons w sigma i) (scons w' tau i).
Proof. intros H H' [i| ]; cbn; auto. Qed.

Local Hint Resolve subst_par subst_parv par_up par_scons : par.

Lemma factorization n:
  (forall (v v': value n), pval v v' -> True) /\
  (forall (c d: comp n), pcomp c d -> forall k (sigma tau: fin n -> value k),
      (forall i, pval (sigma i) (tau i)) ->
      exists e, star step (subst_comp sigma c) e /\ ipar e (subst_comp tau d)).
Proof.
  revert n; apply par_ind; intros; cbn; auto.
  all: try solve [eexists; split; [constructor | eauto 7 with par] ].
  - (* app *)
    destruct (H0 _ _ _ H3) as (e & H4 & H5).
    exists (app e (subst_value sigma v)). split.
    + eapply star_map with (f := fun c => app c _); eauto using stepApp.
    + eauto with par.
  - (* letin *)
    destruct (H0 _ _ _ H3) as (e & H4 & H5).
    exists (letin e (subst_comp (up_value_value sigma) c2)). split.
    + eapply star_map with (f := fun c => letin c _); eauto using stepLetin.
    + eauto with par.
  - (* proj *)
    destruct (H0 _ _ _ H1) as (e & H4 & H5).
    exists (proj b e). split.
    + eapply star_map with (f := fun c => proj b c); eauto using stepProj.
    + eauto with par.
  - (* force beta *)
    destruct (H0 _ _ _ H1) as (e & H4 & H5).
    exists e. split; auto. econstructor; [|eassumption].
    constructor. constructor.
  - (* app beta *)
    destruct (H0 _ (scons (subst_value sigma v) sigma) (scons (subst_value tau v') tau)) as (e & H4 & H5);
      eauto with par.
    exists e. split.
    + econstructor; [|eassumption]. constructor. constructor. apply subst_beta1.
    + rewrite subst_beta2. auto.
  - (* proj beta *)
    destruct b; [destruct (H0 _ _ _ H3) as (e & H4 & H5) | destruct (H2 _ _ _ H3) as (e & H4 & H5)];
      exists e; (split; [|auto]); (econstructor; [|eassumption]); constructor; econstructor; reflexivity.
  - (* letin beta *)
    destruct (H2 _ (scons (subst_value sigma v) sigma) (scons (subst_value tau v') tau)) as (e & H4 & H5);
      eauto with par.
    exists e. split.
    + econstructor; [|eassumption]. constructor. constructor. apply subst_beta1.
    + rewrite subst_beta2. auto.
  - (* caseS beta *)
    destruct b; cbn.
    + destruct (H2 _ (scons (subst_value sigma v) sigma) (scons (subst_value tau v') tau)) as (e & H6 & H7);
        eauto with par.
      exists e. split.
      * econstructor; [|eassumption]. constructor. constructor. apply subst_beta1.
      * rewrite subst_beta2. auto.
    + destruct (H4 _ (scons (subst_value sigma v) sigma) (scons (subst_value tau v') tau)) as (e & H6 & H7);
        eauto with par.
      exists e. split.
      * econstructor; [|eassumption]. constructor. constructor. apply subst_beta1.
      * rewrite subst_beta2. auto.
  - (* caseP beta *)
    destruct (H4 _ (scons (subst_value sigma v2) (scons (subst_value sigma v1) sigma))
                   (scons (subst_value tau v2') (scons (subst_value tau v1') tau))) as (e & H6 & H7);
      eauto with par.
    exists e. split.
    + econstructor; [|eassumption]. constructor. constructor. apply subst_beta1'.
    + rewrite subst_beta2'. auto.
Qed.

Lemma factor n (c d: comp n): pcomp c d -> exists e, star step c e /\ ipar e d.
Proof.
  intros H. destruct (proj2 (factorization n) _ _ H _ var_value var_value (fun i => pvVar i)) as (e & H1 & H2).
  rewrite !(proj2 (subst_id _)) in *. eauto.
Qed.

Ltac inv H := inversion H; subst; clear H.

Ltac inv_shapes :=
  repeat match goal with
  | H : ipar _ (lambda _) |- _ => inv H
  | H : ipar _ (tuple _ _) |- _ => inv H
  | H : ipar _ (ret _) |- _ => inv H
  | H : ipar _ (app _ _) |- _ => inv H
  | H : ipar _ (proj _ _) |- _ => inv H
  | H : ipar _ (letin _ _) |- _ => inv H
  | H : ipar _ (force _) |- _ => inv H
  | H : ipar _ (caseS _ _ _) |- _ => inv H
  | H : ipar _ (caseP _ _) |- _ => inv H
  | H : pval _ (thunk _) |- _ => inv H
  | H : pval _ (inj _ _) |- _ => inv H
  | H : pval _ (pair _ _) |- _ => inv H
  | H : pval (thunk _) _ |- _ => inv H
  | H : pval (inj _ _) _ |- _ => inv H
  | H : pval (pair _ _) _ |- _ => inv H
  | H : pcomp (lambda _) _ |- _ => inv H
  | H : pcomp (tuple _ _) _ |- _ => inv H
  | H : pcomp (ret _) _ |- _ => inv H
  end.

Lemma swap n (c1 c1': comp n): step c1 c1' -> forall e, ipar e c1 -> exists e', step e e' /\ pcomp e' c1'.
Proof.
  induction 1; intros e He.
  - destruct H; subst; inv_shapes.
    + eexists; split; [apply stepPrimitive; econstructor | eauto].
    + eexists; split; [apply stepPrimitive; econstructor; reflexivity | apply par_beta; auto].
    + eexists; split; [apply stepPrimitive; econstructor; reflexivity | destruct b; auto].
    + eexists; split; [apply stepPrimitive; econstructor; reflexivity | apply par_beta; auto].
    + eexists; split; [apply stepPrimitive; econstructor; reflexivity | destruct b; apply par_beta; auto].
    + eexists; split; [apply stepPrimitive; econstructor; reflexivity | apply par_beta2; auto].
  - inv_shapes. match goal with H : ipar _ _ |- _ => destruct (IHstep _ H) as (e' & ? & ?) end.
    eexists; split; [apply stepApp; eauto | eauto with par].
  - inv_shapes. match goal with H : ipar _ _ |- _ => destruct (IHstep _ H) as (e' & ? & ?) end.
    eexists; split; [apply stepProj; eauto | eauto with par].
  - inv_shapes. match goal with H : ipar _ _ |- _ => destruct (IHstep _ H) as (e' & ? & ?) end.
    eexists; split; [apply stepLetin; eauto | eauto with par].
Qed.

Lemma standardization n (c1: comp n) v: star step c1 (ret v) ->
  forall c, pcomp c c1 -> exists w, star step c (ret w) /\ pval w v.
Proof.
  intros H; remember (ret v) as r; induction H; intros c Hc; subst.
  - destruct (factor Hc) as (e & H1 & H2). inv_shapes. eauto.
  - destruct (factor Hc) as (e & H1 & H2).
    destruct (swap H H2) as (e' & H3 & H4).
    destruct (IHstar eq_refl _ H4) as (w & H5 & H6).
    exists w; split; auto. eapply star_trans; eauto using star.
Qed.

Lemma step_lambda n (c: comp (S n)) c': step (lambda c) c' -> False.
Proof. intros H; inv H; inv H0. Qed.
Lemma step_tuple n (c1 c2: comp n) c': step (tuple c1 c2) c' -> False.
Proof. intros H; inv H; inv H0. Qed.
Lemma step_ret n (v: value n) c': step (ret v) c' -> False.
Proof. intros H; inv H; inv H0. Qed.

Lemma forward_step n (X X1: comp n): step X X1 -> forall Y, pcomp X Y ->
  exists d, (Y = d \/ step Y d) /\ pcomp X1 d.
Proof.
  induction 1; intros Y HY.
  - destruct H; subst; inv HY; inv_shapes.
    all: try solve [eexists; split; [left; reflexivity | auto using par_beta, par_beta2 with par] ].
    all: try solve [eexists; split; [right; apply stepPrimitive; econstructor; reflexivity | auto using par_beta, par_beta2 with par] ].
    all: try solve [destruct b; eexists; (split; [left; reflexivity | auto using par_beta, par_beta2 with par])].
    all: try solve [destruct b; eexists; (split; [right; apply stepPrimitive; econstructor; reflexivity | auto using par_beta, par_beta2 with par])].
    all: try solve [eexists; split; [right; apply stepPrimitive; econstructor | auto] ].
  - inv HY; [|exfalso; eauto using step_lambda].
    match goal with H : pcomp _ _ |- _ => destruct (IHstep _ H) as (d & [-> | ?] & ?) end.
    + eexists; split; [left; reflexivity | eauto with par].
    + eexists; split; [right; apply stepApp; eauto | eauto with par].
  - inv HY; [|exfalso; eauto using step_tuple].
    match goal with H : pcomp _ _ |- _ => destruct (IHstep _ H) as (d & [-> | ?] & ?) end.
    + eexists; split; [left; reflexivity | eauto with par].
    + eexists; split; [right; apply stepProj; eauto | eauto with par].
  - inv HY; [|exfalso; eauto using step_ret].
    match goal with H : pcomp _ _ |- _ => destruct (IHstep _ H) as (d & [-> | ?] & ?) end.
    + eexists; split; [left; reflexivity | eauto with par].
    + eexists; split; [right; apply stepLetin; eauto | eauto with par].
Qed.

Lemma forward n (X: comp n) v: star step X (ret v) ->
  forall Y, pcomp X Y -> exists v', star step Y (ret v') /\ pval v v'.
Proof.
  intros H; remember (ret v) as r; induction H; intros Y HY; subst.
  - inv_shapes. eauto using star.
  - destruct (forward_step H HY) as (d & [-> | H1] & H2).
    + eauto.
    + destruct (IHstar eq_refl _ H2) as (v' & H3 & H4). eauto using star.
Qed.

(** * Thunk-free values *)

Fixpoint tf {n} (v: value n) : Prop :=
  match v with
  | var_value _ => True
  | u => True
  | pair v1 v2 => tf v1 /\ tf v2
  | inj _ v => tf v
  | thunk _ => False
  end.

Lemma tf_par_l n (w v: value n): pval w v -> tf v -> w = v.
Proof. induction 1; cbn; intros; f_equal; intuition. Qed.

Lemma tf_par_r n (w v: value n): pval v w -> tf v -> w = v.
Proof. induction 1; cbn; intros; f_equal; intuition. Qed.

(** * Contexts preserve strong steps *)

Scheme vctx_ind' := Induction for vctx Sort Prop
  with cctx_ind' := Induction for cctx Sort Prop.

Lemma fill_sstep m n (C: cctx false m n): forall (X Y: comp n), sstep X Y -> sstep (fillc C X) (fillc C Y).
Proof.
  revert m n C.
  apply (cctx_ind' (fun m n (C: vctx false m n) => forall X Y : comp n, sstep X Y -> sstep_value (fillv C X) (fillv C Y))
                   (fun m n C => forall X Y: comp n, sstep X Y -> sstep (fillc C X) (fillc C Y)));
    intros; cbn in *; try contradiction; try assumption; constructor; eauto.
Qed.

(** * Typing *)

Scheme vctxTyping_rect' := Induction for vctxTyping Sort Type
  with cctxTyping_rect' := Induction for cctxTyping Sort Type.

Scheme vt_rect := Induction for value_typing Sort Type
  with ct_rect := Induction for computation_typing Sort Type.

Lemma ctx_up_ren m k (Gamma: ctx m) (Delta: ctx k) (xi: fin m -> fin k) A:
  (forall i, Delta (xi i) = Gamma i) -> forall i, (A .: Delta) (up_ren xi i) = (A .: Gamma) i.
Proof. intros H [i| ]; cbn; auto. Qed.

Local Hint Resolve ctx_up_ren : core.

Ltac typing_ren_tac :=
  intros; cbn;
  try (match goal with |- _ ⊩ var_value (?xi ?j) : _ =>
         match goal with H : _ |- _ => rewrite <- (H j); constructor end end);
  econstructor; eauto.

Lemma typing_ren_value m (Gamma: ctx m) (v: value m) A (H: Gamma ⊩ v : A):
  forall k (Delta: ctx k) (xi: fin m -> fin k), (forall i, Delta (xi i) = Gamma i) -> Delta ⊩ ren_value xi v : A.
Proof.
  revert m Gamma v A H.
  apply (vt_rect (fun m Gamma v A _ => forall k (Delta: ctx k) (xi: fin m -> fin k), (forall i, Delta (xi i) = Gamma i) -> Delta ⊩ ren_value xi v : A)
                 (fun m Gamma c B _ => forall k (Delta: ctx k) (xi: fin m -> fin k), (forall i, Delta (xi i) = Gamma i) -> Delta ⊢ ren_comp xi c : B));
  typing_ren_tac.
Qed.

Lemma typing_ren_comp m (Gamma: ctx m) (c: comp m) B (H: Gamma ⊢ c : B):
  forall k (Delta: ctx k) (xi: fin m -> fin k), (forall i, Delta (xi i) = Gamma i) -> Delta ⊢ ren_comp xi c : B.
Proof.
  revert m Gamma c B H.
  apply (ct_rect (fun m Gamma v A _ => forall k (Delta: ctx k) (xi: fin m -> fin k), (forall i, Delta (xi i) = Gamma i) -> Delta ⊩ ren_value xi v : A)
                 (fun m Gamma c B _ => forall k (Delta: ctx k) (xi: fin m -> fin k), (forall i, Delta (xi i) = Gamma i) -> Delta ⊢ ren_comp xi c : B));
  typing_ren_tac.
Qed.

Lemma ctx_up_subst m k (Gamma: ctx m) (Delta: ctx k) (sigma: fin m -> value k) A:
  (forall i, Delta ⊩ sigma i : Gamma i) -> forall i, (A .: Delta) ⊩ up_value_value sigma i : (A .: Gamma) i.
Proof.
  intros H [i| ]; cbn.
  - eapply typing_ren_value; eauto.
  - econstructor.
Qed.

Local Hint Resolve ctx_up_subst : core.

Lemma typing_subst_comp m (Gamma: ctx m) (c: comp m) B (H: Gamma ⊢ c : B):
  forall k (Delta: ctx k) (sigma: fin m -> value k), (forall i, Delta ⊩ sigma i : Gamma i) -> Delta ⊢ subst_comp sigma c : B.
Proof.
  revert m Gamma c B H.
  apply (ct_rect (fun m Gamma v A _ => forall k (Delta: ctx k) (sigma: fin m -> value k), (forall i, Delta ⊩ sigma i : Gamma i) -> Delta ⊩ subst_value sigma v : A)
                 (fun m Gamma c B _ => forall k (Delta: ctx k) (sigma: fin m -> value k), (forall i, Delta ⊩ sigma i : Gamma i) -> Delta ⊢ subst_comp sigma c : B));
  intros; cbn; [ auto | .. ]; econstructor; eauto.
Qed.

Lemma typing_beta m (Gamma: ctx m) A (c: comp (S m)) B v:
  (A .: Gamma) ⊢ c : B -> Gamma ⊩ v : A -> Gamma ⊢ subst_comp (scons v var_value) c : B.
Proof. intros H1 H2. eapply typing_subst_comp; eauto. intros [i| ]; cbn; [econstructor | auto]. Qed.

Lemma typing_beta2 m (Gamma: ctx m) A1 A2 (c: comp (S (S m))) B v1 v2:
  (A2 .: (A1 .: Gamma)) ⊢ c : B -> Gamma ⊩ v1 : A1 -> Gamma ⊩ v2 : A2 ->
  Gamma ⊢ subst_comp (scons v2 (scons v1 var_value)) c : B.
Proof. intros H1 H2 H3. eapply typing_subst_comp; eauto. intros [ [i| ]| ]; cbn; [econstructor | auto | auto]. Qed.

Lemma subject_reduction m (c c': comp m): step c c' -> forall (Gamma: ctx m) B, Gamma ⊢ c : B -> inhabited (Gamma ⊢ c' : B).
Proof.
  induction 1; intros Gamma T HT.
  - destruct H; subst; inversion HT; subst.
    + inversion X; subst. constructor; auto.
    + inversion X; subst. constructor. eapply typing_beta; eauto.
    + inversion X; subst. destruct b; constructor; auto.
    + inversion X; subst. constructor. eapply typing_beta; eauto.
    + inversion X; subst. destruct b; constructor; eapply typing_beta; eauto.
    + inversion X; subst. constructor. eapply typing_beta2; eauto.
  - inversion HT; subst. destruct (IHstep _ _ X) as [X1]. constructor. econstructor; eauto.
  - inversion HT; subst. destruct (IHstep _ _ X) as [X1]. constructor. econstructor; eauto.
  - inversion HT; subst. destruct (IHstep _ _ X) as [X1]. constructor. econstructor; eauto.
Qed.

Lemma subject_reduction_star m (c c': comp m): star step c c' -> forall (Gamma: ctx m) B, Gamma ⊢ c : B -> inhabited (Gamma ⊢ c' : B).
Proof.
  induction 1; intros Gamma T HT; [constructor; auto|].
  destruct (subject_reduction H HT) as [H1]. eauto.
Qed.

Lemma ground_tf m (Gamma: ctx m) (v: value m): forall (G: groundtype), Gamma ⊩ v : G -> tf v.
Proof.
  induction v; intros G H; cbn; auto; destruct G; cbn in H; inversion H; subst; eauto.
  destruct b; eauto.
Qed.

Definition typ_any (t: bool) (n: nat) (Delta: ctx n) : (if t then value n else comp n) -> (if t then valtype else comptype) -> Type :=
  match t return (if t then value n else comp n) -> (if t then valtype else comptype) -> Type with
  | true => fun v A => Delta ⊩ v : A
  | false => fun c B => Delta ⊢ c : B
  end.

Lemma fill_typing_gen m t (Gamma: ctx m) n (Delta: ctx n) (C: cctx t m n) B T:
  Gamma [[Delta]] ⊢ C : B; T -> forall M, typ_any t Delta M T -> Gamma ⊢ fillc C M : B.
Proof.
  intros H. revert m t Gamma n Delta C B T H.
  apply (cctxTyping_rect' (fun m t Gamma n Delta C A T _ => forall M, typ_any t Delta M T -> Gamma ⊩ fillv C M : A)
                          (fun m t Gamma n Delta C B T _ => forall M, typ_any t Delta M T -> Gamma ⊢ fillc C M : B));
  intros; cbn; try (econstructor; eauto).
  - destruct t; [exact X | contradiction].
  - destruct t; [contradiction | exact X].
Qed.

Lemma fill_typing m (Gamma: ctx m) n (Delta: ctx n) (C: cctx false m n) B T:
  Gamma [[Delta]] ⊢ C : B; T -> forall M, Delta ⊢ M : T -> Gamma ⊢ fillc C M : B.
Proof. intros H M HM. exact (fill_typing_gen H M HM). Qed.

(** * Main argument *)

Lemma one_step m n (X Y: comp n) (C: cctx false m n) v:
  sstep X Y -> tf v -> (star step (fillc C X) (ret v) <-> star step (fillc C Y) (ret v)).
Proof.
  intros H Hv. assert (Hp: pcomp (fillc C X) (fillc C Y)) by (apply sstep_par, fill_sstep, H).
  split; intros H1.
  - destruct (forward H1 Hp) as (v' & H2 & H3). rewrite (tf_par_r H3 Hv) in H2. exact H2.
  - destruct (standardization H1 Hp) as (w & H2 & H3). rewrite (tf_par_l H3 Hv) in H2. exact H2.
Qed.

Lemma chain m n (X Y: comp n) (C: cctx false m n) v:
  star (sym sstep) X Y -> tf v -> (star step (fillc C X) (ret v) <-> star step (fillc C Y) (ret v)).
Proof.
  intros H Hv. induction H; [tauto|].
  destruct H as [a b Hab | a b Hba].
  - rewrite (one_step C v Hab Hv). auto.
  - rewrite <- (one_step C v Hba Hv). auto.
Qed.

Definition Equiv {n: nat} := equiv (@sstep n).

Theorem equiv_soundness_CBPV n (Gamma: ctx n) A (M N: CBPVc Gamma A):
  Equiv M N -> M ≃ N.
Proof.
  intros HE G C HC v.
  pose proof (fill_typing HC (CBPVc_H M)) as HM.
  pose proof (fill_typing HC (CBPVc_H N)) as HN.
  assert (Htf: forall c, null ⊢ c : F G -> star step c (ret v) -> tf v).
  { intros c Hc Hs. destruct (subject_reduction_star Hs Hc) as [H].
    inversion H; subst. eapply ground_tf; eauto. }
  split; intros H.
  - apply (chain C v HE (Htf _ HM H)); exact H.
  - apply (chain C v HE (Htf _ HN H)); exact H.
Qed.

