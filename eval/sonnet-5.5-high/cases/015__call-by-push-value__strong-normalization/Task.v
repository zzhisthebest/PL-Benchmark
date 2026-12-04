Require Import CBPV.SyntacticTyping CBPV.AbstractReductionSystems CBPV.StrongReduction.

Set Implicit Arguments.

Require Import Logic List.

Require Import Classes.Morphisms.

Require Import Coq.Logic.FunctionalExtensionality.

Import List Notations.

Import CommaNotation.

(* ---------- Scheme principles ---------- *)

Scheme value_ind' := Induction for value Sort Prop
  with comp_ind' := Induction for comp Sort Prop.
Combined Scheme value_comp_ind from value_ind', comp_ind'.

Scheme sstep_ind' := Induction for sstep Sort Prop
  with sstep_value_ind' := Induction for sstep_value Sort Prop.
Combined Scheme sstep_mut_ind from sstep_ind', sstep_value_ind'.

(* ---------- Substitution lemmas ---------- *)

Ltac fin_tac L := intros; simpl; unfold upRen_value_value; f_equal;
  repeat rewrite L;
  repeat match goal with H : forall _, _ |- _ => progress rewrite H end;
  repeat match goal with H : _ = _ |- _ => progress rewrite H end;
  repeat rewrite L; try reflexivity.

Lemma up_ren_ren {m n o} (xi: fin m -> fin n) (rho: fin n -> fin o) :
  up_ren xi >> up_ren rho = up_ren (xi >> rho).
Proof. extensionality x; destruct x as [i|]; reflexivity. Qed.

Definition ren_ren_V n (v: value n) := forall m o (xi: fin n -> fin m) (rho: fin m -> fin o),
  ren_value rho (ren_value xi v) = ren_value (xi >> rho) v.
Definition ren_ren_C n (c: comp n) := forall m o (xi: fin n -> fin m) (rho: fin m -> fin o),
  ren_comp rho (ren_comp xi c) = ren_comp (xi >> rho) c.

Lemma ren_ren_mut : forall n,
  (forall (v: value n), ren_ren_V v) /\ (forall (c: comp n), ren_ren_C c).
Proof.
  apply (value_comp_ind ren_ren_V ren_ren_C);
    unfold ren_ren_V, ren_ren_C;
    fin_tac (@up_ren_ren).
Qed.

Lemma ren_ren_value n (v: value n) m o (xi: fin n -> fin m) (rho: fin m -> fin o) :
  ren_value rho (ren_value xi v) = ren_value (xi >> rho) v.
Proof. exact (proj1 (ren_ren_mut n) v m o xi rho). Qed.

Lemma ren_ren_comp n (c: comp n) m o (xi: fin n -> fin m) (rho: fin m -> fin o) :
  ren_comp rho (ren_comp xi c) = ren_comp (xi >> rho) c.
Proof. exact (proj2 (ren_ren_mut n) c m o xi rho). Qed.

(* subst after ren *)

Lemma up_subst_ren {m n o} (rho: fin m -> fin n) (tau: fin n -> value o) :
  up_ren rho >> up_value_value tau = up_value_value (rho >> tau).
Proof. extensionality x; destruct x as [i|]; reflexivity. Qed.

Definition subst_ren_V n (v: value n) := forall m o (rho: fin n -> fin m) (tau: fin m -> value o),
  subst_value tau (ren_value rho v) = subst_value (rho >> tau) v.
Definition subst_ren_C n (c: comp n) := forall m o (rho: fin n -> fin m) (tau: fin m -> value o),
  subst_comp tau (ren_comp rho c) = subst_comp (rho >> tau) c.

Lemma subst_ren_mut : forall n,
  (forall (v: value n), subst_ren_V v) /\ (forall (c: comp n), subst_ren_C c).
Proof.
  apply (value_comp_ind subst_ren_V subst_ren_C);
    unfold subst_ren_V, subst_ren_C;
    fin_tac (@up_subst_ren).
Qed.

Lemma subst_ren_value n (v: value n) m o (rho: fin n -> fin m) (tau: fin m -> value o) :
  subst_value tau (ren_value rho v) = subst_value (rho >> tau) v.
Proof. exact (proj1 (subst_ren_mut n) v m o rho tau). Qed.

Lemma subst_ren_comp n (c: comp n) m o (rho: fin n -> fin m) (tau: fin m -> value o) :
  subst_comp tau (ren_comp rho c) = subst_comp (rho >> tau) c.
Proof. exact (proj2 (subst_ren_mut n) c m o rho tau). Qed.

(* ren after subst *)

Lemma up_ren_subst {m n o} (sigma: fin m -> value n) (rho: fin n -> fin o) :
  up_value_value sigma >> ren_value (up_ren rho) = up_value_value (sigma >> ren_value rho).
Proof.
  extensionality x; destruct x as [i|]; [|reflexivity].
  unfold funcomp; simpl; unfold funcomp.
  rewrite !ren_ren_value. reflexivity.
Qed.

Definition ren_subst_V n (v: value n) := forall m o (sigma: fin n -> value m) (rho: fin m -> fin o),
  ren_value rho (subst_value sigma v) = subst_value (sigma >> ren_value rho) v.
Definition ren_subst_C n (c: comp n) := forall m o (sigma: fin n -> value m) (rho: fin m -> fin o),
  ren_comp rho (subst_comp sigma c) = subst_comp (sigma >> ren_value rho) c.

Lemma ren_subst_mut : forall n,
  (forall (v: value n), ren_subst_V v) /\ (forall (c: comp n), ren_subst_C c).
Proof.
  apply (value_comp_ind ren_subst_V ren_subst_C);
    unfold ren_subst_V, ren_subst_C;
    fin_tac (@up_ren_subst).
Qed.

Lemma ren_subst_value n (v: value n) m o (sigma: fin n -> value m) (rho: fin m -> fin o) :
  ren_value rho (subst_value sigma v) = subst_value (sigma >> ren_value rho) v.
Proof. exact (proj1 (ren_subst_mut n) v m o sigma rho). Qed.

Lemma ren_subst_comp n (c: comp n) m o (sigma: fin n -> value m) (rho: fin m -> fin o) :
  ren_comp rho (subst_comp sigma c) = subst_comp (sigma >> ren_value rho) c.
Proof. exact (proj2 (ren_subst_mut n) c m o sigma rho). Qed.

(* subst after subst *)

Lemma up_subst_subst {m n o} (sigma: fin m -> value n) (tau: fin n -> value o) :
  up_value_value sigma >> subst_value (up_value_value tau)
  = up_value_value (sigma >> subst_value tau).
Proof.
  extensionality x; destruct x as [i|]; [|reflexivity].
  unfold funcomp; simpl; unfold funcomp.
  rewrite subst_ren_value, ren_subst_value. reflexivity.
Qed.

Definition subst_subst_V n (v: value n) := forall m o (sigma: fin n -> value m) (tau: fin m -> value o),
  subst_value tau (subst_value sigma v) = subst_value (sigma >> subst_value tau) v.
Definition subst_subst_C n (c: comp n) := forall m o (sigma: fin n -> value m) (tau: fin m -> value o),
  subst_comp tau (subst_comp sigma c) = subst_comp (sigma >> subst_value tau) c.

Lemma subst_subst_mut : forall n,
  (forall (v: value n), subst_subst_V v) /\ (forall (c: comp n), subst_subst_C c).
Proof.
  apply (value_comp_ind subst_subst_V subst_subst_C);
    unfold subst_subst_V, subst_subst_C;
    fin_tac (@up_subst_subst).
Qed.

Lemma subst_subst_value n (v: value n) m o (sigma: fin n -> value m) (tau: fin m -> value o) :
  subst_value tau (subst_value sigma v) = subst_value (sigma >> subst_value tau) v.
Proof. exact (proj1 (subst_subst_mut n) v m o sigma tau). Qed.

Lemma subst_subst_comp n (c: comp n) m o (sigma: fin n -> value m) (tau: fin m -> value o) :
  subst_comp tau (subst_comp sigma c) = subst_comp (sigma >> subst_value tau) c.
Proof. exact (proj2 (subst_subst_mut n) c m o sigma tau). Qed.

(* identity *)

Lemma up_id n : up_value_value (fun i: fin n => var_value i) = (fun i : fin (S n) => var_value i).
Proof. extensionality x; destruct x as [i|]; reflexivity. Qed.

Definition subst_id_V n (v: value n) := subst_value (fun i => var_value i) v = v.
Definition subst_id_C n (c: comp n) := subst_comp (fun i => var_value i) c = c.

Lemma subst_id_mut : forall n,
  (forall (v: value n), subst_id_V v) /\ (forall (c: comp n), subst_id_C c).
Proof.
  apply (value_comp_ind subst_id_V subst_id_C);
    unfold subst_id_V, subst_id_C;
    fin_tac (@up_id).
Qed.

Lemma subst_id_value n (v: value n) : subst_value (fun i => var_value i) v = v.
Proof. exact (proj1 (subst_id_mut n) v). Qed.

Lemma subst_id_comp n (c: comp n) : subst_comp (fun i => var_value i) c = c.
Proof. exact (proj2 (subst_id_mut n) c). Qed.

(* renamings as substitutions *)

Lemma up_ren_as_subst {m n} (rho: fin m -> fin n) :
  up_value_value (rho >> var_value) = up_ren rho >> var_value.
Proof. extensionality x; destruct x as [i|]; reflexivity. Qed.

Definition ren_as_V n (v: value n) := forall m (rho: fin n -> fin m),
  ren_value rho v = subst_value (rho >> var_value) v.
Definition ren_as_C n (c: comp n) := forall m (rho: fin n -> fin m),
  ren_comp rho c = subst_comp (rho >> var_value) c.

Lemma ren_as_mut : forall n,
  (forall (v: value n), ren_as_V v) /\ (forall (c: comp n), ren_as_C c).
Proof.
  apply (value_comp_ind ren_as_V ren_as_C);
    unfold ren_as_V, ren_as_C;
    fin_tac (@up_ren_as_subst).
Qed.

Lemma ren_as_value n (v: value n) m (rho: fin n -> fin m) :
  ren_value rho v = subst_value (rho >> var_value) v.
Proof. exact (proj1 (ren_as_mut n) v m rho). Qed.

Lemma ren_as_comp n (c: comp n) m (rho: fin n -> fin m) :
  ren_comp rho c = subst_comp (rho >> var_value) c.
Proof. exact (proj2 (ren_as_mut n) c m rho). Qed.

Lemma ren_id_value n (v: value n) : ren_value (fun i => i) v = v.
Proof. rewrite ren_as_value. exact (subst_id_value v). Qed.

Lemma ren_id_comp n (c: comp n) : ren_comp (fun i => i) c = c.
Proof. rewrite ren_as_comp. exact (subst_id_comp c). Qed.

(* single substitutions *)

Lemma sub1_up_comp n m (c: comp (S n)) (sigma: fin n -> value m) (v: value m) :
  subst_comp (v .: var_value) (subst_comp (up_value_value sigma) c)
  = subst_comp (v .: sigma) c.
Proof.
  rewrite subst_subst_comp. f_equal. extensionality x; destruct x as [i|]; [|reflexivity].
  unfold funcomp; simpl; unfold funcomp.
  rewrite subst_ren_value. simpl. exact (subst_id_value (sigma i)).
Qed.

Lemma sub1_comm_comp n m (c: comp (S n)) (sigma: fin n -> value m) (v: value n) :
  subst_comp sigma (subst_comp (v .: var_value) c)
  = subst_comp (subst_value sigma v .: sigma) c.
Proof.
  rewrite subst_subst_comp. f_equal. extensionality x; destruct x as [i|]; reflexivity.
Qed.

Lemma sub2_up_comp n m (c: comp (S (S n))) (sigma: fin n -> value m) (v1 v2: value m) :
  subst_comp (scons v2 (scons v1 var_value))
    (subst_comp (up_value_value (up_value_value sigma)) c)
  = subst_comp (scons v2 (scons v1 sigma)) c.
Proof.
  rewrite subst_subst_comp. f_equal. extensionality x; destruct x as [ [i|] | ]; try reflexivity.
  unfold funcomp; simpl; unfold funcomp.
  change (up_value_value sigma (Some i)) with (ren_value shift (sigma i)).
  rewrite subst_ren_value, subst_ren_value.
  exact (subst_id_value (sigma i)).
Qed.
Lemma sub2_comm_comp n m (c: comp (S (S n))) (sigma: fin n -> value m) (v1 v2: value n) :
  subst_comp sigma (subst_comp (scons v2 (scons v1 var_value)) c)
  = subst_comp (scons (subst_value sigma v2) (scons (subst_value sigma v1) sigma)) c.
Proof.
  rewrite subst_subst_comp. f_equal. extensionality x; destruct x as [ [i|] | ]; reflexivity.
Qed.


(* ---------- reduction: basic definitions ---------- *)

Inductive star {X: Type} (R: X -> X -> Prop) : X -> X -> Prop :=
| star_refl x : star R x x
| star_step x y z : R x y -> star R y z -> star R x z.

Lemma star_trans {X} (R: X -> X -> Prop) x y z : star R x y -> star R y z -> star R x z.
Proof. intros H; induction H; eauto using star_step. Qed.

Lemma star_one {X} (R: X -> X -> Prop) x y : R x y -> star R x y.
Proof. eauto using star_step, star_refl. Qed.

Lemma star_map {X Y} (R: X -> X -> Prop) (S: Y -> Y -> Prop) (f: X -> Y) x y :
  (forall a b, R a b -> S (f a) (f b)) -> star R x y -> star S (f x) (f y).
Proof. intros H1 H2; induction H2; eauto using star_step, star_refl. Qed.

(* ---------- single substitutions in the form used by [pstep] ---------- *)

Lemma sub1_unfold n (c: comp (S n)) (v: value n) :
  c[v..] = subst_comp (scons v var_value) c.
Proof. reflexivity. Qed.

Lemma sub2_unfold n (c: comp (S (S n))) (v1 v2: value n) :
  c[v2,v1..] = subst_comp (scons v2 (scons v1 var_value)) c.
Proof. reflexivity. Qed.

(* ---------- stability of reduction under substitution ---------- *)

Lemma pstep_subst n (c c': comp n) : c ≽ c' ->
  forall m (sigma: fin n -> value m), subst_comp sigma c ≽ subst_comp sigma c'.
Proof.
  intros p m sigma. destruct p.
  - simpl. apply pstepForce.
  - subst. simpl. apply pstepApp. rewrite !sub1_unfold.
    rewrite sub1_up_comp, sub1_comm_comp. reflexivity.
  - subst. simpl. apply pstepProj with (b := b). destruct b; reflexivity.
  - subst. simpl. apply pstepLetin. rewrite !sub1_unfold.
    rewrite sub1_up_comp, sub1_comm_comp. reflexivity.
  - subst. simpl. apply pstepCaseS. rewrite !sub1_unfold.
    destruct b; simpl; rewrite sub1_up_comp, sub1_comm_comp; reflexivity.
  - subst. simpl. apply pstepCaseP. rewrite !sub2_unfold.
    rewrite sub2_up_comp, sub2_comm_comp. reflexivity.
Qed.

Definition stab_C n (c c': comp n) (_: c ↪ c') :=
  forall m (sigma: fin n -> value m), subst_comp sigma c ↪ subst_comp sigma c'.
Definition stab_V n (v v': value n) (_: v ↪ᵥ v') :=
  forall m (sigma: fin n -> value m), subst_value sigma v ↪ᵥ subst_value sigma v'.

Lemma sstep_subst_mut : forall n,
  (forall (c c': comp n) (s: c ↪ c'), stab_C s) /\ (forall (v v': value n) (s: v ↪ᵥ v'), stab_V s).
Proof.
  apply (sstep_mut_ind stab_C stab_V); unfold stab_C, stab_V; intros; simpl;
    try (constructor; eauto; fail).
  apply sstepPrimitive. apply pstep_subst; assumption.
Qed.

Lemma sstep_subst n (c c': comp n) m (sigma: fin n -> value m) :
  c ↪ c' -> subst_comp sigma c ↪ subst_comp sigma c'.
Proof. intros s. exact (proj1 (sstep_subst_mut n) c c' s m sigma). Qed.

Lemma sstep_value_subst n (v v': value n) m (sigma: fin n -> value m) :
  v ↪ᵥ v' -> subst_value sigma v ↪ᵥ subst_value sigma v'.
Proof. intros s. exact (proj2 (sstep_subst_mut n) v v' s m sigma). Qed.

Lemma sstep_ren n (c c': comp n) m (rho: fin n -> fin m) :
  c ↪ c' -> ren_comp rho c ↪ ren_comp rho c'.
Proof. intros s. rewrite !ren_as_comp. apply sstep_subst; assumption. Qed.

Lemma sstep_value_ren n (v v': value n) m (rho: fin n -> fin m) :
  v ↪ᵥ v' -> ren_value rho v ↪ᵥ ren_value rho v'.
Proof. intros s. rewrite !ren_as_value. apply sstep_value_subst; assumption. Qed.

Arguments sstep_subst {n c c' m} sigma _.
Arguments sstep_value_subst {n v v' m} sigma _.
Arguments sstep_ren {n c c' m} rho _.
Arguments sstep_value_ren {n v v' m} rho _.

(* ---------- inversion of reduction under renaming ---------- *)

Lemma ren_sub1 n m (rho: fin n -> fin m) (d: comp (S n)) (v: value n) :
  subst_comp (scons (ren_value rho v) var_value) (ren_comp (up_ren rho) d)
  = ren_comp rho (subst_comp (scons v var_value) d).
Proof.
  rewrite subst_ren_comp, ren_subst_comp. f_equal.
  extensionality x; destruct x as [i|]; reflexivity.
Qed.

Lemma ren_sub2 n m (rho: fin n -> fin m) (d: comp (S (S n))) (v1 v2: value n) :
  subst_comp (scons (ren_value rho v2) (scons (ren_value rho v1) var_value))
    (ren_comp (up_ren (up_ren rho)) d)
  = ren_comp rho (subst_comp (scons v2 (scons v1 var_value)) d).
Proof.
  rewrite subst_ren_comp, ren_subst_comp. f_equal.
  extensionality x; destruct x as [ [i|] | ]; reflexivity.
Qed.

Definition rinv_C m (c0 w: comp m) (_: c0 ↪ w) :=
  forall n (rho: fin n -> fin m) (c: comp n), ren_comp rho c = c0 ->
  exists c', c ↪ c' /\ w = ren_comp rho c'.
Definition rinv_V m (v0 w: value m) (_: v0 ↪ᵥ w) :=
  forall n (rho: fin n -> fin m) (v: value n), ren_value rho v = v0 ->
  exists v', v ↪ᵥ v' /\ w = ren_value rho v'.

Ltac rinv_case IH ctor :=
  edestruct (IH _ _ _ eq_refl) as [ x0 [ x1 x2 ] ];
  eexists; split; [ apply ctor; eassumption | subst; simpl; reflexivity ].

Lemma pstep_ren_inv m (c0 w: comp m) : c0 ≽ w ->
  forall n (rho: fin n -> fin m) (c: comp n), ren_comp rho c = c0 ->
  exists c', c ↪ c' /\ w = ren_comp rho c'.
Proof.
  intros p n rho c H.
  destruct p as [ d | d d' v Hd | b d d1 d2 Hd | d d' v Hd | v b d d1 d2 Hd | v1 v2 d d' Hd ].
  - destruct c as [ | w | | | | | | | | | ]; try discriminate H. simpl in H. injection H as H1.
    destruct w as [ | | | | t ]; try discriminate H1. simpl in H1. injection H1 as H2. subst d.
    eexists. split; [apply sstepPrimitive, pstepForce | reflexivity].
  - destruct c as [ | | | c1 w | | | | | | | ]; try discriminate H. simpl in H. injection H as H1 H2.
    destruct c1 as [ | | e | | | | | | | | ]; try discriminate H1. simpl in H1. injection H1 as H3.
    subst. eexists. split; [apply sstepPrimitive, pstepApp; reflexivity |].
    rewrite sub1_unfold. apply ren_sub1.
  - destruct c as [ | | | | | | | b' c1 | | | ]; try discriminate H. simpl in H. injection H as H1 H2.
    subst b'.
    destruct c1 as [ | | | | e1 e2 | | | | | | ]; try discriminate H2. simpl in H2. injection H2 as H3 H4.
    subst d1 d2. eexists. split; [apply sstepPrimitive, pstepProj; reflexivity |].
    rewrite Hd. destruct b; reflexivity.
  - destruct c as [ | | | | | | c1 c2 | | | | ]; try discriminate H. simpl in H. injection H as H1 H2.
    destruct c1 as [ | | | | | w | | | | | ]; try discriminate H1. simpl in H1. injection H1 as H3.
    subst. eexists. split; [apply sstepPrimitive, pstepLetin; reflexivity |].
    rewrite sub1_unfold. apply ren_sub1.
  - destruct c as [ | | | | | | | | | w e1 e2 | ]; try discriminate H. simpl in H. injection H as H1 H2 H3.
    destruct w as [ | | | b' w1 | ]; try discriminate H1. simpl in H1. injection H1 as H4 H5.
    subst b'. subst d1 d2 v. eexists. split; [apply sstepPrimitive, pstepCaseS; reflexivity |].
    rewrite <- Hd. destruct b; rewrite sub1_unfold; apply ren_sub1.
  - destruct c as [ | | | | | | | | | | w e ]; try discriminate H. simpl in H. injection H as H1 H2.
    destruct w as [ | | w1 w2 | | ]; try discriminate H1. simpl in H1. injection H1 as H3 H4.
    subst. eexists. split; [apply sstepPrimitive, pstepCaseP; reflexivity |].
    rewrite sub2_unfold. apply ren_sub2.
Qed.

Lemma sstep_ren_inv_mut : forall m,
  (forall (c0 w: comp m) (s: c0 ↪ w), rinv_C s) /\
  (forall (v0 w: value m) (s: v0 ↪ᵥ w), rinv_V s).
Proof.
  apply (sstep_mut_ind rinv_C rinv_V); unfold rinv_C, rinv_V.
  - (* Force *)
    intros n v v' s IH n0 rho c H.
    destruct c as [ | w | | | | | | | | | ]; try discriminate H. simpl in H. injection H as H1. subst.
    rinv_case IH (@sstepForce).
  - (* Lambda *)
    intros n c c' s IH n0 rho cc H.
    destruct cc as [ | | e | | | | | | | | ]; try discriminate H. simpl in H. injection H as H1. subst.
    rinv_case IH (@sstepLambda).
  - (* AppL *)
    intros n c c' v s IH n0 rho cc H.
    destruct cc as [ | | | e w | | | | | | | ]; try discriminate H. simpl in H. injection H as H1 H2. subst.
    rinv_case IH (@sstepAppL).
  - (* AppR *)
    intros n c v v' s IH n0 rho cc H.
    destruct cc as [ | | | e w | | | | | | | ]; try discriminate H. simpl in H. injection H as H1 H2. subst.
    rinv_case IH (@sstepAppR).
  - (* TupleL *)
    intros n c1 c1' c2 s IH n0 rho cc H.
    destruct cc as [ | | | | e1 e2 | | | | | | ]; try discriminate H. simpl in H. injection H as H1 H2. subst.
    rinv_case IH (@sstepTupleL).
  - (* TupleR *)
    intros n c1 c2 c2' s IH n0 rho cc H.
    destruct cc as [ | | | | e1 e2 | | | | | | ]; try discriminate H. simpl in H. injection H as H1 H2. subst.
    rinv_case IH (@sstepTupleR).
  - (* Ret *)
    intros n v v' s IH n0 rho cc H.
    destruct cc as [ | | | | | w | | | | | ]; try discriminate H. simpl in H. injection H as H1. subst.
    rinv_case IH (@sstepRet).
  - (* LetinL *)
    intros n c1 c1' c2 s IH n0 rho cc H.
    destruct cc as [ | | | | | | e1 e2 | | | | ]; try discriminate H. simpl in H. injection H as H1 H2. subst.
    rinv_case IH (@sstepLetinL).
  - (* LetinR *)
    intros n c1 c2 c2' s IH n0 rho cc H.
    destruct cc as [ | | | | | | e1 e2 | | | | ]; try discriminate H. simpl in H. injection H as H1 H2. subst.
    rinv_case IH (@sstepLetinR).
  - (* Proj *)
    intros n c c' b s IH n0 rho cc H.
    destruct cc as [ | | | | | | | b' e | | | ]; try discriminate H. simpl in H. injection H as H1 H2. subst.
    rinv_case IH (@sstepProj).
  - (* CaseZ *)
    intros n v v' s IH n0 rho cc H.
    destruct cc as [ | | | | | | | | w | | ]; try discriminate H. simpl in H. injection H as H1. subst.
    rinv_case IH (@sstepCaseZ).
  - (* CaseSV *)
    intros n v v' c1 c2 s IH n0 rho cc H.
    destruct cc as [ | | | | | | | | | w e1 e2 | ]; try discriminate H. simpl in H. injection H as H1 H2 H3. subst.
    rinv_case IH (@sstepCaseSV).
  - (* CaseSL *)
    intros n v c1 c1' c2 s IH n0 rho cc H.
    destruct cc as [ | | | | | | | | | w e1 e2 | ]; try discriminate H. simpl in H. injection H as H1 H2 H3. subst.
    rinv_case IH (@sstepCaseSL).
  - (* CaseSR *)
    intros n v c1 c2 c2' s IH n0 rho cc H.
    destruct cc as [ | | | | | | | | | w e1 e2 | ]; try discriminate H. simpl in H. injection H as H1 H2 H3. subst.
    rinv_case IH (@sstepCaseSR).
  - (* CasePV *)
    intros n v v' c s IH n0 rho cc H.
    destruct cc as [ | | | | | | | | | | w e ]; try discriminate H. simpl in H. injection H as H1 H2. subst.
    rinv_case IH (@sstepCasePV).
  - (* CasePC *)
    intros n v c c' s IH n0 rho cc H.
    destruct cc as [ | | | | | | | | | | w e ]; try discriminate H. simpl in H. injection H as H1 H2. subst.
    rinv_case IH (@sstepCasePC).
  - (* Primitive *)
    intros n c c' p n0 rho cc H.
    exact (pstep_ren_inv p _ _ H).
  - (* PairL *)
    intros n v1 v1' v2 s IH n0 rho vv H.
    destruct vv as [ | | w1 w2 | | ]; try discriminate H. simpl in H. injection H as H1 H2. subst.
    rinv_case IH (@sstepValuePairL).
  - (* PairR *)
    intros n v1 v2 v2' s IH n0 rho vv H.
    destruct vv as [ | | w1 w2 | | ]; try discriminate H. simpl in H. injection H as H1 H2. subst.
    rinv_case IH (@sstepValuePairR).
  - (* Inj *)
    intros n b v v' s IH n0 rho vv H.
    destruct vv as [ | | | b' w | ]; try discriminate H. simpl in H. injection H as H1 H2. subst.
    rinv_case IH (@sstepValueInj).
  - (* Thunk *)
    intros n c c' s IH n0 rho vv H.
    destruct vv as [ | | | | t ]; try discriminate H. simpl in H. injection H as H1. subst.
    rinv_case IH (@sstepValueThunk).
Qed.

Lemma sstep_ren_inv n m (rho: fin n -> fin m) (c: comp n) w :
  ren_comp rho c ↪ w -> exists c', c ↪ c' /\ w = ren_comp rho c'.
Proof. intros s. exact (proj1 (sstep_ren_inv_mut m) _ _ s n rho c eq_refl). Qed.

Lemma sstep_value_ren_inv n m (rho: fin n -> fin m) (v: value n) w :
  ren_value rho v ↪ᵥ w -> exists v', v ↪ᵥ v' /\ w = ren_value rho v'.
Proof. intros s. exact (proj2 (sstep_ren_inv_mut m) _ _ s n rho v eq_refl). Qed.

Arguments sstep_ren_inv {n m rho c w} _.
Arguments sstep_value_ren_inv {n m rho v w} _.

(* ---------- strong normalisation: basic facts ---------- *)

Lemma sn_map {X Y} (R: X -> X -> Prop) (S: Y -> Y -> Prop) (f: X -> Y) y :
  (forall a b, R a b -> S (f a) (f b)) -> SN S (f y) -> SN R y.
Proof.
  intros H H1. remember (f y) as z eqn:E. revert y E.
  induction H1 as [z _ IH]; intros y E; subst.
  constructor; intros y' Hy. eapply IH; [apply H; exact Hy | reflexivity].
Qed.

Lemma sn_ren_reflect n m (rho: fin n -> fin m) (c: comp n) :
  SN sstep (ren_comp rho c) -> SN sstep c.
Proof. apply sn_map. intros; apply sstep_ren; assumption. Qed.

Lemma sn_value_ren_reflect n m (rho: fin n -> fin m) (v: value n) :
  SN sstep_value (ren_value rho v) -> SN sstep_value v.
Proof. apply sn_map. intros; apply sstep_value_ren; assumption. Qed.

Lemma sn_ren n m (rho: fin n -> fin m) (c: comp n) :
  SN sstep c -> SN sstep (ren_comp rho c).
Proof.
  intros H. induction H as [c _ IH]. constructor. intros w Hw.
  destruct (sstep_ren_inv Hw) as [ c' [ H1 H2 ] ]. subst. apply IH; assumption.
Qed.

Lemma sn_value_ren n m (rho: fin n -> fin m) (v: value n) :
  SN sstep_value v -> SN sstep_value (ren_value rho v).
Proof.
  intros H. induction H as [v _ IH]. constructor. intros w Hw.
  destruct (sstep_value_ren_inv Hw) as [ v' [ H1 H2 ] ]. subst. apply IH; assumption.
Qed.

Lemma star_ren_inv n m (rho: fin n -> fin m) (c: comp n) z :
  star sstep (ren_comp rho c) z -> exists c', star sstep c c' /\ z = ren_comp rho c'.
Proof.
  remember (ren_comp rho c) as x eqn:E. intros H. revert c E.
  induction H as [x | x y z Hxy Hs IH]; intros c E; subst.
  - exists c; split; [apply star_refl | reflexivity].
  - destruct (sstep_ren_inv Hxy) as [ c1 [ H1 H2 ] ]. subst.
    destruct (IH c1 eq_refl) as [ c' [ H3 H4 ] ]. exists c'; split; [eapply star_step; eauto | assumption].
Qed.

Lemma star_value_ren_inv n m (rho: fin n -> fin m) (v: value n) z :
  star sstep_value (ren_value rho v) z -> exists v', star sstep_value v v' /\ z = ren_value rho v'.
Proof.
  remember (ren_value rho v) as x eqn:E. intros H. revert v E.
  induction H as [x | x y z Hxy Hs IH]; intros v E; subst.
  - exists v; split; [apply star_refl | reflexivity].
  - destruct (sstep_value_ren_inv Hxy) as [ v1 [ H1 H2 ] ]. subst.
    destruct (IH v1 eq_refl) as [ v' [ H3 H4 ] ]. exists v'; split; [eapply star_step; eauto | assumption].
Qed.

Lemma star_ren n m (rho: fin n -> fin m) (c c': comp n) :
  star sstep c c' -> star sstep (ren_comp rho c) (ren_comp rho c').
Proof. apply star_map. intros; apply sstep_ren; assumption. Qed.

Lemma star_value_ren n m (rho: fin n -> fin m) (v v': value n) :
  star sstep_value v v' -> star sstep_value (ren_value rho v) (ren_value rho v').
Proof. apply star_map. intros; apply sstep_value_ren; assumption. Qed.

(* eliminators reflect SN *)

Lemma sn_force_inv n (v: value n) : SN sstep (force v) -> SN sstep_value v.
Proof. intros H. refine (@sn_map _ _ _ _ (fun c => force c) v (fun a b s => sstepForce s) H). Qed.

Lemma sn_proj_inv n b (c: comp n) : SN sstep (proj b c) -> SN sstep c.
Proof. intros H. refine (@sn_map _ _ _ _ (fun c => proj b c) c (fun a b0 s => sstepProj b s) H). Qed.

Lemma sn_app_inv n (c: comp n) v : SN sstep (c v) -> SN sstep c.
Proof. intros H. refine (@sn_map _ _ _ _ (fun c0 : comp n => c0 v) c (fun a b0 s => sstepAppL v s) H). Qed.

(* constructors preserve SN *)

Lemma sn_u n : SN sstep_value (u (nvalue := n)).
Proof. constructor; intros y H; inversion H. Qed.

Lemma sn_var n (i: fin n) : SN sstep_value (var_value i).
Proof. constructor; intros y H; inversion H. Qed.

Lemma sn_pair n (v1 v2: value n) :
  SN sstep_value v1 -> SN sstep_value v2 -> SN sstep_value (pair v1 v2).
Proof.
  intros H1 H2. revert v2 H2. induction H1 as [v1 _ IH1]; intros v2 H2.
  induction H2 as [v2 Hv2 IH2]. constructor. intros y Hy. inversion Hy; subst.
  - exact (IH1 _ H2 _ (SNC v2 Hv2)).
  - apply IH2; assumption.
Qed.

Lemma sn_inj n b (v: value n) : SN sstep_value v -> SN sstep_value (inj b v).
Proof.
  intros H. induction H as [v _ IH]. constructor. intros y Hy. inversion Hy; subst.
  apply IH; assumption.
Qed.

Lemma sn_ret n (v: value n) : SN sstep_value v -> SN sstep (ret v).
Proof.
  intros H. induction H as [v _ IH]. constructor. intros y Hy. inversion Hy; subst.
  - apply IH; assumption.
  - inversion H.
Qed.

(* multi-step inversions for values *)

Lemma star_pair_inv n (v1 v2: value n) z :
  star sstep_value (pair v1 v2) z ->
  exists w1 w2, z = pair w1 w2 /\ star sstep_value v1 w1 /\ star sstep_value v2 w2.
Proof.
  remember (pair v1 v2) as x eqn:E. intros H. revert v1 v2 E.
  induction H as [x | x y z Hxy Hs IH]; intros v1 v2 E; subst.
  - exists v1, v2; repeat split; apply star_refl.
  - inversion Hxy; subst.
    + destruct (IH _ _ eq_refl) as [ w1 [ w2 [ e0 [ h1 h2 ] ] ] ]. exists w1, w2; repeat split; try assumption.
      eapply star_step; eassumption.
    + destruct (IH _ _ eq_refl) as [ w1 [ w2 [ e0 [ h1 h2 ] ] ] ]. exists w1, w2; repeat split; try assumption.
      eapply star_step; eassumption.
Qed.

Lemma star_inj_inv n b (v: value n) z :
  star sstep_value (inj b v) z ->
  exists w, z = inj b w /\ star sstep_value v w.
Proof.
  remember (inj b v) as x eqn:E. intros H. revert v E.
  induction H as [x | x y z Hxy Hs IH]; intros v E; subst.
  - exists v; split; [reflexivity | apply star_refl].
  - inversion Hxy; subst.
    destruct (IH _ eq_refl) as [ w [ e0 h1 ] ]. exists w; split; try assumption.
    eapply star_step; eassumption.
Qed.

Lemma star_ret_inv n (v: value n) z :
  star sstep (ret v) z -> exists w, z = ret w /\ star sstep_value v w.
Proof.
  remember (ret v) as x eqn:E. intros H. revert v E.
  induction H as [x | x y z Hxy Hs IH]; intros v E; subst.
  - exists v; split; [reflexivity | apply star_refl].
  - inversion Hxy; subst.
    + destruct (IH _ eq_refl) as [ w [ e0 h1 ] ]. exists w; split; try assumption.
      eapply star_step; eassumption.
    + inversion H.
Qed.

(* ---------- the logical relation ---------- *)

Definition neutral {n} (c: comp n) : Prop :=
  match c with
  | lambda _ => False
  | tuple _ _ => False
  | ret _ => False
  | _ => True
  end.

Fixpoint VT (A: valtype) {m: nat} (v: value m) {struct A} : Prop :=
  match A with
  | zero => SN sstep_value v
  | one => SN sstep_value v
  | U B => CT B (force v)
  | Sigma A1 A2 =>
      SN sstep_value v /\
      (forall w, star sstep_value v (inj true w) -> VT A1 w) /\
      (forall w, star sstep_value v (inj false w) -> VT A2 w)
  | cross A1 A2 =>
      SN sstep_value v /\
      (forall w1 w2, star sstep_value v (pair w1 w2) -> VT A1 w1 /\ VT A2 w2)
  end
with CT (B: comptype) {m: nat} (c: comp m) {struct B} : Prop :=
  match B with
  | cone => SN sstep c
  | F A => SN sstep c /\ (forall w, star sstep c (ret w) -> VT A w)
  | Pi B1 B2 => CT B1 (proj true c) /\ CT B2 (proj false c)
  | arrow A B =>
      forall m' (rho: fin m -> fin m') (w: value m'), VT A w -> CT B ((ren_comp rho c) w)
  end.

Lemma sn_step {X} {R: X -> X -> Prop} x y : SN R x -> R x y -> SN R y.
Proof. intros H s. destruct H as [x0 Hx]. exact (Hx _ s). Qed.

Lemma star_var_inv n (i: fin n) z : star sstep_value (var_value i) z -> z = var_value i.
Proof. intros H. inversion H; subst; [reflexivity | inversion H0]. Qed.

Lemma proj_reduct n b (c: comp n) z :
  neutral c -> proj b c ↪ z -> exists c', c ↪ c' /\ z = proj b c'.
Proof.
  intros Hn s. inversion s; subst.
  - eexists; split; eauto.
  - inversion H; subst. simpl in Hn. contradiction.
Qed.

Lemma ren_lambda_neutral n m (rho: fin n -> fin m) (c: comp n) d :
  ren_comp rho c = lambda d -> neutral c -> False.
Proof. destruct c; simpl; intros H Hn; try discriminate H; contradiction. Qed.

Lemma app_reduct n m (rho: fin n -> fin m) (c: comp n) (w: value m) z :
  neutral c -> (ren_comp rho c) w ↪ z ->
  (exists c', c ↪ c' /\ z = (ren_comp rho c') w) \/
  (exists w', w ↪ᵥ w' /\ z = (ren_comp rho c) w').
Proof.
  intros Hn s. inversion s; subst.
  - left. destruct (sstep_ren_inv ltac:(eassumption)) as [ c1 [ e0 e1 ] ]. subst. eexists; split; eauto.
  - right. eexists; split; eauto.
  - match goal with Hp : pstep _ _ |- _ => inversion Hp; subst end. exfalso. eapply ren_lambda_neutral; eauto.
Qed.

Arguments proj_reduct {n b c z} _ _.
Arguments app_reduct {n m rho c w z} _ _.
Arguments ren_lambda_neutral {n m rho c d} _ _.

Scheme valtype_ind' := Induction for valtype Sort Prop
  with comptype_ind' := Induction for comptype Sort Prop.
Combined Scheme type_ind from valtype_ind', comptype_ind'.

Ltac sp3 := split; [|split].

Definition CRv (A: valtype) : Prop :=
  (forall m (v: value m), VT A v -> SN sstep_value v) /\
  (forall m (v v': value m), v ↪ᵥ v' -> VT A v -> VT A v') /\
  (forall m (i: fin m), VT A (var_value i)).

Definition CRc (B: comptype) : Prop :=
  (forall m (c: comp m), CT B c -> SN sstep c) /\
  (forall m (c c': comp m), c ↪ c' -> CT B c -> CT B c') /\
  (forall m (c: comp m), neutral c -> (forall c', c ↪ c' -> CT B c') -> CT B c).

Lemma cr_all : (forall A, CRv A) /\ (forall B, CRc B).
Proof.
  apply (type_ind CRv CRc); unfold CRv, CRc.
  - (* zero *)
    sp3; simpl; intros.
    + assumption.
    + eapply sn_step; eassumption.
    + apply sn_var.
  - (* one *)
    sp3; simpl; intros.
    + assumption.
    + eapply sn_step; eassumption.
    + apply sn_var.
  - (* U *)
    intros B [ IH1 [ IH2 IH3 ] ]. sp3.
    + intros m v H. apply sn_force_inv. eapply IH1; exact H.
    + intros m v v' s H. eapply IH2; [apply sstepForce; exact s | exact H].
    + intros m i. simpl. apply IH3; [exact I|]. intros z s. inversion s; subst.
      * inversion H0.
      * inversion H.
  - (* Sigma *)
    intros A1 [ IH1 [ IH2 IH3 ] ] A2 [ JH1 [ JH2 JH3 ] ]. sp3.
    + intros m v H. exact (proj1 H).
    + intros m v v' s H. sp3.
      * eapply sn_step; [exact (proj1 H) | exact s].
      * intros w Hs. apply (proj1 (proj2 H)). eapply star_step; eassumption.
      * intros w Hs. apply (proj2 (proj2 H)). eapply star_step; eassumption.
    + intros m i. sp3.
      * apply sn_var.
      * intros w Hs. apply star_var_inv in Hs. discriminate Hs.
      * intros w Hs. apply star_var_inv in Hs. discriminate Hs.
  - (* cross *)
    intros A1 [ IH1 [ IH2 IH3 ] ] A2 [ JH1 [ JH2 JH3 ] ]. sp3.
    + intros m v H. exact (proj1 H).
    + intros m v v' s H. split.
      * eapply sn_step; [exact (proj1 H) | exact s].
      * intros w1 w2 Hs. apply (proj2 H). eapply star_step; eassumption.
    + intros m i. split.
      * apply sn_var.
      * intros w1 w2 Hs. apply star_var_inv in Hs. discriminate Hs.
  - (* cone *)
    sp3; simpl; intros.
    + assumption.
    + eapply sn_step; eassumption.
    + constructor. intros y s. apply H0; exact s.
  - (* F *)
    intros A [ IH1 [ IH2 IH3 ] ]. sp3.
    + intros m c H. exact (proj1 H).
    + intros m c c' s H. split.
      * eapply sn_step; [exact (proj1 H) | exact s].
      * intros w Hs. apply (proj2 H). eapply star_step; eassumption.
    + intros m c Hn Hr. split.
      * constructor. intros y s. exact (proj1 (Hr y s)).
      * intros w Hs. inversion Hs; subst.
        -- simpl in Hn. contradiction.
        -- exact (proj2 (Hr _ H) w H0).
  - (* Pi *)
    intros B1 [ IH1 [ IH2 IH3 ] ] B2 [ JH1 [ JH2 JH3 ] ]. sp3.
    + intros m c H. eapply sn_proj_inv. eapply IH1. exact (proj1 H).
    + intros m c c' s H. split.
      * exact (IH2 _ _ _ (sstepProj true s) (proj1 H)).
      * exact (JH2 _ _ _ (sstepProj false s) (proj2 H)).
    + intros m c Hn Hr. split.
      * apply IH3; [exact I|]. intros z s. destruct (proj_reduct Hn s) as [ c' [ e0 e1 ] ]. subst.
        exact (proj1 (Hr c' e0)).
      * apply JH3; [exact I|]. intros z s. destruct (proj_reduct Hn s) as [ c' [ e0 e1 ] ]. subst.
        exact (proj2 (Hr c' e0)).
  - (* arrow *)
    intros A [ IH1 [ IH2 IH3 ] ] B [ JH1 [ JH2 JH3 ] ]. sp3.
    + intros m c H.
      pose proof (H (S m) (fun i => Some i) (var_value (@var_zero m)) (IH3 (S m) (@var_zero m))) as H1.
      eapply sn_ren_reflect. eapply sn_app_inv. eapply JH1. exact H1.
    + intros m c c' s H m' rho w Hw.
      exact (JH2 _ _ _ (sstepAppL w (sstep_ren rho s)) (H m' rho w Hw)).
    + intros m c Hn Hr m' rho w Hw.
      pose proof (IH1 _ w Hw) as Hs. revert Hw.
      induction Hs as [w Hs IHw]; intros Hw.
      apply JH3; [exact I|]. intros z s.
      destruct (app_reduct Hn s) as [ [ c' [ s1 e1 ] ] | [ w' [ s2 e1 ] ] ]; subst.
      * exact (Hr c' s1 m' rho w Hw).
      * exact (IHw w' s2 (IH2 _ _ _ s2 Hw)).
Qed.

Lemma vt_sn A m (v: value m) : VT A v -> SN sstep_value v.
Proof. exact (proj1 ((proj1 cr_all) A) m v). Qed.
Lemma vt_step A m (v v': value m) : v ↪ᵥ v' -> VT A v -> VT A v'.
Proof. exact (proj1 (proj2 ((proj1 cr_all) A)) m v v'). Qed.
Lemma vt_var A m (i: fin m) : VT A (var_value i).
Proof. exact (proj2 (proj2 ((proj1 cr_all) A)) m i). Qed.
Lemma ct_sn B m (c: comp m) : CT B c -> SN sstep c.
Proof. exact (proj1 ((proj2 cr_all) B) m c). Qed.
Lemma ct_step B m (c c': comp m) : c ↪ c' -> CT B c -> CT B c'.
Proof. exact (proj1 (proj2 ((proj2 cr_all) B)) m c c'). Qed.
Lemma ct_neutral B m (c: comp m) :
  neutral c -> (forall c', c ↪ c' -> CT B c') -> CT B c.
Proof. exact (proj2 (proj2 ((proj2 cr_all) B)) m c). Qed.

Lemma vt_star A m (v v': value m) : star sstep_value v v' -> VT A v -> VT A v'.
Proof. intros H; induction H; eauto using vt_step. Qed.
Lemma ct_star B m (c c': comp m) : star sstep c c' -> CT B c -> CT B c'.
Proof. intros H; induction H; eauto using ct_step. Qed.

Arguments vt_sn {A m v} _.
Arguments vt_step {A m v v'} _ _.
Arguments vt_var A {m} i.
Arguments ct_sn {B m c} _.
Arguments ct_step {B m c c'} _ _.
Arguments ct_neutral {B m c} _ _.
Arguments vt_star {A m v v'} _ _.
Arguments ct_star {B m c c'} _ _.

(* ---------- weakening ---------- *)

Arguments sn_ren {n m} rho {c} _.
Arguments sn_value_ren {n m} rho {v} _.
Arguments star_ren_inv {n m} rho {c z} _.
Arguments star_value_ren_inv {n m} rho {v z} _.
Arguments star_pair_inv {n v1 v2 z} _.
Arguments star_inj_inv {n b v z} _.
Arguments star_ret_inv {n v z} _.

Definition Wv (A: valtype) : Prop :=
  forall m n (rho: fin m -> fin n) (v: value m), VT A v -> VT A (ren_value rho v).
Definition Wc (B: comptype) : Prop :=
  forall m n (rho: fin m -> fin n) (c: comp m), CT B c -> CT B (ren_comp rho c).

Lemma weak_all : (forall A, Wv A) /\ (forall B, Wc B).
Proof.
  apply (type_ind Wv Wc); unfold Wv, Wc.
  - intros m n rho v H. exact (sn_value_ren rho H).
  - intros m n rho v H. exact (sn_value_ren rho H).
  - intros B IH m n rho v H. exact (IH m n rho (force v) H).
  - intros A1 IH1 A2 IH2 m n rho v [ Hs [ H1 H2 ] ].
    split; [ exact (sn_value_ren rho Hs) | split ].
    + intros w Hw. destruct (star_value_ren_inv rho Hw) as [ v' [ Hst Eq ] ].
      destruct v' as [ | | | b' w' | ]; simpl in Eq; try discriminate Eq.
      injection Eq as E1 E2. subst. exact (IH1 _ _ rho w' (H1 w' Hst)).
    + intros w Hw. destruct (star_value_ren_inv rho Hw) as [ v' [ Hst Eq ] ].
      destruct v' as [ | | | b' w' | ]; simpl in Eq; try discriminate Eq.
      injection Eq as E1 E2. subst. exact (IH2 _ _ rho w' (H2 w' Hst)).
  - intros A1 IH1 A2 IH2 m n rho v [ Hs H1 ].
    split; [ exact (sn_value_ren rho Hs) |].
    intros w1 w2 Hw. destruct (star_value_ren_inv rho Hw) as [ v' [ Hst Eq ] ].
    destruct v' as [ | | a b | | ]; simpl in Eq; try discriminate Eq.
    injection Eq as E1 E2. subst. destruct (H1 a b Hst) as [ K1 K2 ].
    split; [ exact (IH1 _ _ rho a K1) | exact (IH2 _ _ rho b K2) ].
  - intros m n rho c H. exact (sn_ren rho H).
  - intros A IH m n rho c [ Hs H1 ].
    split; [ exact (sn_ren rho Hs) |].
    intros w Hw. destruct (star_ren_inv rho Hw) as [ c' [ Hst Eq ] ].
    destruct c' as [ | | | | | w' | | | | | ]; simpl in Eq; try discriminate Eq.
    injection Eq as E1. subst. exact (IH _ _ rho w' (H1 w' Hst)).
  - intros B1 IH1 B2 IH2 m n rho c [ H1 H2 ].
    split; [ exact (IH1 _ _ rho (proj true c) H1) | exact (IH2 _ _ rho (proj false c) H2) ].
  - intros A IHA B IHB m n rho c H m' rho' w Hw.
    rewrite ren_ren_comp. exact (H m' (rho >> rho') w Hw).
Qed.

Lemma weak_v A m n (rho: fin m -> fin n) (v: value m) : VT A v -> VT A (ren_value rho v).
Proof. exact (proj1 weak_all A m n rho v). Qed.
Lemma weak_c B m n (rho: fin m -> fin n) (c: comp m) : CT B c -> CT B (ren_comp rho c).
Proof. exact (proj2 weak_all B m n rho c). Qed.

(* ---------- introduction and elimination lemmas ---------- *)

Lemma app_ok A B m (c: comp m) (v: value m) : CT (arrow A B) c -> VT A v -> CT B (c v).
Proof.
  intros H Hv. pose proof (H m (fun i => i) v Hv) as H1. rewrite ren_id_comp in H1. exact H1.
Qed.

Lemma force_thunk B m (c: comp m) : CT B c -> CT B (force (thunk c)).
Proof.
  intros H. pose proof (ct_sn H) as Hs. revert H. induction Hs as [c _ IH]; intros H.
  apply ct_neutral; [exact I|]. intros z s. inversion s; subst.
  - match goal with Hv : sstep_value (thunk _) _ |- _ => inversion Hv; subst end.
    apply IH; [assumption | eapply ct_step; eassumption].
  - match goal with Hp : pstep _ _ |- _ => inversion Hp; subst end. exact H.
Qed.

Lemma ret_ok A m (v: value m) : VT A v -> CT (F A) (ret v).
Proof.
  intros H. split.
  - apply sn_ret. eapply vt_sn; eauto.
  - intros w Hs. destruct (star_ret_inv Hs) as [ w' [ E Hst ] ].
    injection E as E. subst. eapply vt_star; eauto.
Qed.

Lemma pair_ok A1 A2 m (v1 v2: value m) :
  VT A1 v1 -> VT A2 v2 -> VT (cross A1 A2) (pair v1 v2).
Proof.
  intros H1 H2. split.
  - apply sn_pair; eapply vt_sn; eauto.
  - intros w1 w2 Hs. destruct (star_pair_inv Hs) as [ a [ b [ E [ K1 K2 ] ] ] ].
    injection E as E1 E2. subst. split; eapply vt_star; eauto.
Qed.

Lemma inj_ok A1 A2 (b: bool) m (v: value m) :
  VT (if b then A1 else A2) v -> VT (Sigma A1 A2) (inj b v).
Proof.
  intros H. split; [ apply sn_inj; eapply vt_sn; eauto | split ];
    intros w Hs; destruct (star_inj_inv Hs) as [ w' [ E Hst ] ]; destruct b; try discriminate E;
    injection E as E; subst; eapply vt_star; eauto.
Qed.

Lemma tuple_proj B1 B2 (b: bool) m (c1 c2: comp m) :
  CT B1 c1 -> CT B2 c2 -> CT (if b then B1 else B2) (proj b (tuple c1 c2)).
Proof.
  intros H1 H2. revert c2 H2. pose proof (ct_sn H1) as S1. revert H1.
  induction S1 as [c1 _ IH1]; intros H1 c2 H2.
  pose proof (ct_sn H2) as S2. revert H2.
  induction S2 as [c2 _ IH2]; intros H2.
  apply ct_neutral; [exact I|]. intros z s. inversion s; subst.
  - match goal with Ht : sstep (tuple _ _) _ |- _ => inversion Ht; subst end.
    + eapply IH1; [eassumption | eapply ct_step; eassumption | exact H2].
    + eapply IH2; [eassumption | eapply ct_step; eassumption].
    + match goal with Hp : pstep (tuple _ _) _ |- _ => inversion Hp end.
  - match goal with Hp : pstep _ _ |- _ => inversion Hp; subst end.
    destruct b; assumption.
Qed.

Lemma lam_ok A B m (d: comp (S m)) :
  SN sstep d -> (forall v, VT A v -> CT B (subst_comp (scons v var_value) d)) ->
  forall v, VT A v -> CT B ((lambda d) v).
Proof.
  intros S1. induction S1 as [d _ IHd]; intros hd v Hv.
  pose proof (vt_sn Hv) as Sv. revert Hv.
  induction Sv as [v _ IHv]; intros Hv.
  apply ct_neutral; [exact I|]. intros z s. inversion s; subst.
  - match goal with Hl : sstep (lambda _) _ |- _ => inversion Hl; subst end.
    + apply IHd; [assumption | | exact Hv].
      intros v0 Hv0. eapply ct_step; [ eapply (sstep_subst (scons v0 var_value)); eassumption | exact (hd v0 Hv0) ].
    + match goal with Hp : pstep (lambda _) _ |- _ => inversion Hp end.
  - eapply IHv; [eassumption | eapply vt_step; eassumption].
  - match goal with Hp : pstep _ _ |- _ => inversion Hp; subst end.
    exact (hd v Hv).
Qed.

Lemma letin_ok A B m (c1: comp m) (c2: comp (S m)) :
  CT (F A) c1 -> SN sstep c2 ->
  (forall v, VT A v -> CT B (subst_comp (scons v var_value) c2)) ->
  CT B (letin c1 c2).
Proof.
  intros H1 S2 hd. pose proof (proj1 H1) as S1. revert c2 S2 hd H1.
  induction S1 as [c1 _ IH1]; intros c2 S2.
  induction S2 as [c2 Hc2 IH2]; intros hd H1.
  apply ct_neutral; [exact I|]. intros z s. inversion s; subst.
  - eapply IH1; [eassumption | exact (SNC c2 Hc2) | exact hd | eapply ct_step; eassumption].
  - eapply IH2; [eassumption | | exact H1].
    intros v Hv. eapply ct_step; [ eapply (sstep_subst (scons v var_value)); eassumption | exact (hd v Hv) ].
  - match goal with Hp : pstep _ _ |- _ => inversion Hp; subst end.
    exact (hd _ (proj2 H1 _ (@star_refl _ _ _))).
Qed.

Lemma zero_ok B m (v: value m) : VT zero v -> CT B (caseZ v).
Proof.
  intros H. pose proof (vt_sn H) as S. revert H. induction S as [v _ IH]; intros H.
  apply ct_neutral; [exact I|]. intros z s. inversion s; subst.
  - eapply IH; [eassumption | eapply vt_step; eassumption].
  - match goal with Hp : pstep _ _ |- _ => inversion Hp end.
Qed.

Lemma caseS_ok A1 A2 C m (v: value m) (c1 c2: comp (S m)) :
  VT (Sigma A1 A2) v -> SN sstep c1 -> SN sstep c2 ->
  (forall w, VT A1 w -> CT C (subst_comp (scons w var_value) c1)) ->
  (forall w, VT A2 w -> CT C (subst_comp (scons w var_value) c2)) ->
  CT C (caseS v c1 c2).
Proof.
  intros Hv S1 S2 h1 h2. pose proof (vt_sn Hv) as Sv. revert c1 S1 c2 S2 h1 h2 Hv.
  induction Sv as [v _ IHv]; intros c1 S1.
  induction S1 as [c1 Hc1 IH1]; intros c2 S2.
  induction S2 as [c2 Hc2 IH2]; intros h1 h2 Hv.
  apply ct_neutral; [exact I|]. intros z s. inversion s; subst.
  - eapply IHv; [eassumption | exact (SNC c1 Hc1) | exact (SNC c2 Hc2) | exact h1 | exact h2 | eapply vt_step; eassumption].
  - eapply IH1; [eassumption | exact (SNC c2 Hc2) | | exact h2 | exact Hv].
    intros w Hw. eapply ct_step; [ eapply (sstep_subst (scons w var_value)); eassumption | exact (h1 w Hw) ].
  - eapply IH2; [eassumption | exact h1 | | exact Hv].
    intros w Hw. eapply ct_step; [ eapply (sstep_subst (scons w var_value)); eassumption | exact (h2 w Hw) ].
  - match goal with Hp : pstep _ _ |- _ => inversion Hp; subst end.
    destruct b;
      [ exact (h1 _ (proj1 (proj2 Hv) _ (@star_refl _ _ _)))
      | exact (h2 _ (proj2 (proj2 Hv) _ (@star_refl _ _ _))) ].
Qed.

Lemma caseP_ok A1 A2 C m (v: value m) (c: comp (S (S m))) :
  VT (cross A1 A2) v -> SN sstep c ->
  (forall w1 w2, VT A1 w1 -> VT A2 w2 -> CT C (subst_comp (scons w2 (scons w1 var_value)) c)) ->
  CT C (caseP v c).
Proof.
  intros Hv S1 h. pose proof (vt_sn Hv) as Sv. revert c S1 h Hv.
  induction Sv as [v _ IHv]; intros c S1.
  induction S1 as [c Hc IH1]; intros h Hv.
  apply ct_neutral; [exact I|]. intros z s. inversion s; subst.
  - eapply IHv; [eassumption | exact (SNC c Hc) | exact h | eapply vt_step; eassumption].
  - eapply IH1; [eassumption | | exact Hv].
    intros w1 w2 Hw1 Hw2. eapply ct_step;
      [ eapply (sstep_subst (scons w2 (scons w1 var_value))); eassumption | exact (h w1 w2 Hw1 Hw2) ].
  - match goal with Hp : pstep _ _ |- _ => inversion Hp; subst end.
    destruct (proj2 Hv _ _ (@star_refl _ _ _)) as [ K1 K2 ].
    exact (h _ _ K1 K2).
Qed.

Arguments app_ok {A B m c v} _ _.
Arguments force_thunk {B m c} _.
Arguments ret_ok {A m v} _.
Arguments pair_ok {A1 A2 m v1 v2} _ _.
Arguments inj_ok {A1 A2} b {m v} _.
Arguments tuple_proj {B1 B2} b {m c1 c2} _ _.

Arguments weak_v {A m n} rho {v} _.
Arguments weak_c {B m n} rho {c} _.

(* ---------- the fundamental lemma ---------- *)

Scheme value_typing_ind' := Induction for value_typing Sort Prop
  with computation_typing_ind' := Induction for computation_typing Sort Prop.
Combined Scheme typing_ind from value_typing_ind', computation_typing_ind'.

Definition sub_ok {n m} (Gamma: ctx n) (sigma: fin n -> value m) : Prop :=
  forall i, VT (Gamma i) (sigma i).

Lemma sub_ext {n m} (Gamma: ctx n) (sigma: fin n -> value m) A v :
  sub_ok Gamma sigma -> VT A v -> sub_ok (A .: Gamma) (scons v sigma).
Proof. intros H Hv i. destruct i as [i|]; [ exact (H i) | exact Hv ]. Qed.

Lemma sub_up {n m} (Gamma: ctx n) (sigma: fin n -> value m) A :
  sub_ok Gamma sigma -> sub_ok (A .: Gamma) (up_value_value sigma).
Proof.
  intros H i. destruct i as [i|].
  - exact (weak_v shift (H i)).
  - exact (vt_var A (@var_zero m)).
Qed.

Arguments sub_ext {n m Gamma sigma A v} _ _.
Arguments sub_up {n m Gamma sigma} A _.

Definition Fv {m} (Gamma: ctx m) (v: value m) (A: valtype) (_: Gamma ⊩ v : A) : Prop :=
  forall k (sigma: fin m -> value k), sub_ok Gamma sigma -> VT A (subst_value sigma v).
Definition Fc {m} (Gamma: ctx m) (c: comp m) (B: comptype) (_: Gamma ⊢ c : B) : Prop :=
  forall k (sigma: fin m -> value k), sub_ok Gamma sigma -> CT B (subst_comp sigma c).

Lemma fundamental :
  forall m (Gamma: ctx m), (forall v A (h: Gamma ⊩ v : A), Fv h) /\
  (forall c B (h: Gamma ⊢ c : B), Fc h).
Proof.
  apply (typing_ind (@Fv) (@Fc)); unfold Fv, Fc.
  - (* var *) intros m Gamma i k sigma H. exact (H i).
  - (* unit *) intros m Gamma k sigma H. exact (sn_u k).
  - (* pair *)
    intros m Gamma v1 v2 A1 A2 h1 IH1 h2 IH2 k sigma H.
    exact (pair_ok (IH1 k sigma H) (IH2 k sigma H)).
  - (* inj *)
    intros m Gamma A1 A2 b v h IH k sigma H.
    exact (inj_ok b (IH k sigma H)).
  - (* thunk *)
    intros m Gamma c A h IH k sigma H.
    exact (force_thunk (IH k sigma H)).
  - (* cu *) intros m Gamma k sigma H. simpl. constructor. intros y Hy. inversion Hy. match goal with Hp : pstep _ _ |- _ => inversion Hp end.
  - (* lambda *)
    intros m Gamma c A B h IH k sigma H m' rho w Hw.
    simpl. unfold upRen_value_value. rewrite ren_subst_comp, up_ren_subst.
    assert (Hs: sub_ok Gamma (sigma >> ren_value rho)).
    { intros i. exact (weak_v rho (H i)). }
    apply (@lam_ok A B).
    + exact (ct_sn (IH _ _ (sub_up A Hs))).
    + intros v Hv. rewrite sub1_up_comp. exact (IH _ _ (sub_ext Hs Hv)).
    + exact Hw.
  - (* letin *)
    intros m Gamma c1 c2 A B h1 IH1 h2 IH2 k sigma H. simpl.
    apply (@letin_ok A B).
    + exact (IH1 k sigma H).
    + exact (ct_sn (IH2 _ _ (sub_up A H))).
    + intros v Hv. rewrite sub1_up_comp. exact (IH2 _ _ (sub_ext H Hv)).
  - (* ret *)
    intros m Gamma v A h IH k sigma H. exact (ret_ok (IH k sigma H)).
  - (* app *)
    intros m Gamma c v A B h1 IH1 h2 IH2 k sigma H. simpl.
    exact (app_ok (IH1 k sigma H) (IH2 k sigma H)).
  - (* tuple *)
    intros m Gamma c1 c2 B1 B2 h1 IH1 h2 IH2 k sigma H. simpl. split.
    + exact (tuple_proj true (IH1 k sigma H) (IH2 k sigma H)).
    + exact (tuple_proj false (IH1 k sigma H) (IH2 k sigma H)).
  - (* proj *)
    intros m Gamma b c B1 B2 h IH k sigma H. simpl.
    destruct b; [ exact (proj1 (IH k sigma H)) | exact (proj2 (IH k sigma H)) ].
  - (* force *)
    intros m Gamma v A h IH k sigma H. exact (IH k sigma H).
  - (* caseZ *)
    intros m Gamma v A h IH k sigma H. exact (zero_ok _ (IH k sigma H)).
  - (* caseS *)
    intros m Gamma v c1 c2 A1 A2 C h IH h1 IH1 h2 IH2 k sigma H. simpl.
    apply (@caseS_ok A1 A2 C).
    + exact (IH k sigma H).
    + exact (ct_sn (IH1 _ _ (sub_up A1 H))).
    + exact (ct_sn (IH2 _ _ (sub_up A2 H))).
    + intros w Hw. rewrite sub1_up_comp. exact (IH1 _ _ (sub_ext H Hw)).
    + intros w Hw. rewrite sub1_up_comp. exact (IH2 _ _ (sub_ext H Hw)).
  - (* caseP *)
    intros m Gamma v c A B C h IH h1 IH1 k sigma H. simpl.
    apply (@caseP_ok A B C).
    + exact (IH k sigma H).
    + exact (ct_sn (IH1 _ _ (sub_up B (sub_up A H)))).
    + intros w1 w2 Hw1 Hw2. rewrite sub2_up_comp.
      exact (IH1 _ _ (sub_ext (sub_ext H Hw1) Hw2)).
Qed.

Theorem strong_normalisation_cbpv n (Gamma: ctx n) P B:
  Gamma ⊢ P : B -> SN sstep P.
Proof.
  intros h.
  pose proof (proj2 (fundamental Gamma) P B h n (fun i => var_value i)
    (fun i => vt_var (Gamma i) i)) as H.
  rewrite subst_id_comp in H. exact (ct_sn H).
Qed.

