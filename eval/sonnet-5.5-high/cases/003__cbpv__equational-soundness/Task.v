Set Implicit Arguments.
From CBPV Require Import ObservationalEquivalence StrongReduction AbstractReductionSystems.


Definition Equiv {n: nat} := equiv (@sstep n).

Local Notation upr := upRen_value_value.
Local Notation upv := up_value_value.


Scheme value_ind' := Induction for value Sort Prop
  with comp_ind' := Induction for comp Sort Prop.
Combined Scheme value_comp_ind from value_ind', comp_ind'.


Lemma up_ren_ren k l m (xi: fin k -> fin l) (zeta: fin l -> fin m) (rho: fin k -> fin m)
  (E: forall x, (xi >> zeta) x = rho x) : forall x, (upr xi >> upr zeta) x = upr rho x.
Proof. intros [x|]; [ exact (f_equal Some (E x)) | reflexivity ]. Qed.

Lemma ren_ren_mut : forall k,
  (forall (s: value k) l m (xi: fin k -> fin l) (zeta: fin l -> fin m) (rho: fin k -> fin m),
    (forall x, (xi >> zeta) x = rho x) -> ren_value zeta (ren_value xi s) = ren_value rho s) /\
  (forall (s: comp k) l m (xi: fin k -> fin l) (zeta: fin l -> fin m) (rho: fin k -> fin m),
    (forall x, (xi >> zeta) x = rho x) -> ren_comp zeta (ren_comp xi s) = ren_comp rho s).
Proof.
  apply value_comp_ind; intros; simpl; f_equal; eauto using up_ren_ren.
  all: try (eapply H; apply up_ren_ren; eassumption).
Qed.

Definition ren_ren_value k s := proj1 (ren_ren_mut k) s.
Definition ren_ren_comp k s := proj2 (ren_ren_mut k) s.

Lemma up_ren_subst k l m (xi: fin k -> fin l) (tau: fin l -> value m) (theta: fin k -> value m)
  (E: forall x, (xi >> tau) x = theta x) : forall x, (upr xi >> upv tau) x = upv theta x.
Proof. intros [x|]; [ exact (f_equal (ren_value shift) (E x)) | reflexivity ]. Qed.

Lemma ren_subst_mut : forall k,
  (forall (s: value k) l m (xi: fin k -> fin l) (tau: fin l -> value m) (theta: fin k -> value m),
    (forall x, (xi >> tau) x = theta x) -> subst_value tau (ren_value xi s) = subst_value theta s) /\
  (forall (s: comp k) l m (xi: fin k -> fin l) (tau: fin l -> value m) (theta: fin k -> value m),
    (forall x, (xi >> tau) x = theta x) -> subst_comp tau (ren_comp xi s) = subst_comp theta s).
Proof.
  apply value_comp_ind; intros; simpl; try f_equal; eauto using up_ren_subst.
  all: try (eapply H; apply up_ren_subst; eassumption).
Qed.

Definition ren_subst_value k s := proj1 (ren_subst_mut k) s.
Definition ren_subst_comp k s := proj2 (ren_subst_mut k) s.

Lemma up_subst_ren k l m (sigma: fin k -> value l) (zeta: fin l -> fin m) (tau: fin k -> value m)
  (E: forall x, (sigma >> ren_value zeta) x = tau x) : forall x, (upv sigma >> ren_value (upr zeta)) x = upv tau x.
Proof.
  intros [x|]; [ | reflexivity ].
  simpl. unfold funcomp. simpl. rewrite <- (E x). unfold funcomp.
  transitivity (ren_value (fun i : fin l => shift (zeta i)) (sigma x)).
  - apply ren_ren_value. intros; reflexivity.
  - symmetry. apply ren_ren_value. intros; reflexivity.
Qed.

Lemma subst_ren_mut : forall k,
  (forall (s: value k) l m (sigma: fin k -> value l) (zeta: fin l -> fin m) (tau: fin k -> value m),
    (forall x, (sigma >> ren_value zeta) x = tau x) -> ren_value zeta (subst_value sigma s) = subst_value tau s) /\
  (forall (s: comp k) l m (sigma: fin k -> value l) (zeta: fin l -> fin m) (tau: fin k -> value m),
    (forall x, (sigma >> ren_value zeta) x = tau x) -> ren_comp zeta (subst_comp sigma s) = subst_comp tau s).
Proof.
  apply value_comp_ind; intros; simpl; try f_equal; eauto using up_subst_ren.
  all: try (eapply H; apply up_subst_ren; eassumption).
Qed.

Definition subst_ren_value k s := proj1 (subst_ren_mut k) s.
Definition subst_ren_comp k s := proj2 (subst_ren_mut k) s.

Lemma up_subst_subst k l m (sigma: fin k -> value l) (tau: fin l -> value m) (theta: fin k -> value m)
  (E: forall x, (sigma >> subst_value tau) x = theta x) : forall x, (upv sigma >> subst_value (upv tau)) x = upv theta x.
Proof.
  intros [x|]; [ | reflexivity ].
  simpl. unfold funcomp. simpl. rewrite <- (E x). unfold funcomp.
  transitivity (subst_value (fun i => ren_value shift (tau i)) (sigma x)).
  - apply ren_subst_value. intros; reflexivity.
  - symmetry. apply subst_ren_value. intros; reflexivity.
Qed.

Lemma subst_subst_mut : forall k,
  (forall (s: value k) l m (sigma: fin k -> value l) (tau: fin l -> value m) (theta: fin k -> value m),
    (forall x, (sigma >> subst_value tau) x = theta x) -> subst_value tau (subst_value sigma s) = subst_value theta s) /\
  (forall (s: comp k) l m (sigma: fin k -> value l) (tau: fin l -> value m) (theta: fin k -> value m),
    (forall x, (sigma >> subst_value tau) x = theta x) -> subst_comp tau (subst_comp sigma s) = subst_comp theta s).
Proof.
  apply value_comp_ind; intros; simpl; try f_equal; eauto using up_subst_subst.
  all: try (eapply H; apply up_subst_subst; eassumption).
Qed.

Definition subst_subst_value k s := proj1 (subst_subst_mut k) s.
Definition subst_subst_comp k s := proj2 (subst_subst_mut k) s.

Lemma up_ext k l (sigma tau: fin k -> value l) (E: forall x, sigma x = tau x) :
  forall x, upv sigma x = upv tau x.
Proof. intros [x|]; [ exact (f_equal (ren_value shift) (E x)) | reflexivity ]. Qed.

Lemma subst_ext_mut : forall k,
  (forall (s: value k) l (sigma tau: fin k -> value l),
    (forall x, sigma x = tau x) -> subst_value sigma s = subst_value tau s) /\
  (forall (s: comp k) l (sigma tau: fin k -> value l),
    (forall x, sigma x = tau x) -> subst_comp sigma s = subst_comp tau s).
Proof.
  apply value_comp_ind; intros; simpl; try f_equal; eauto using up_ext.
  all: try (eapply H; apply up_ext; eassumption).
Qed.

Definition subst_ext_value k s := proj1 (subst_ext_mut k) s.
Definition subst_ext_comp k s := proj2 (subst_ext_mut k) s.

Lemma up_id k (sigma: fin k -> value k) (E: forall x, sigma x = var_value x) :
  forall x, upv sigma x = var_value x.
Proof. intros [x|]; [ simpl; unfold funcomp; rewrite E; reflexivity | reflexivity ]. Qed.

Lemma subst_id_mut : forall k,
  (forall (s: value k) (sigma: fin k -> value k),
    (forall x, sigma x = var_value x) -> subst_value sigma s = s) /\
  (forall (s: comp k) (sigma: fin k -> value k),
    (forall x, sigma x = var_value x) -> subst_comp sigma s = s).
Proof.
  apply value_comp_ind; intros; simpl; try f_equal; eauto using up_id.
  all: try (eapply H; apply up_id; eassumption).
Qed.

Definition subst_id_value k s := proj1 (subst_id_mut k) s.
Definition subst_id_comp k s := proj2 (subst_id_mut k) s.


Definition up_ren_ty {m n} {Gamma: ctx m} {Delta: ctx n} {xi: fin m -> fin n} (A: valtype)
  (H: forall i, Delta (xi i) = Gamma i) :
  forall i : fin (S m), (A .: Delta) (upr xi i) = (A .: Gamma) i :=
  fun i => match i as i0 return (A .: Delta) (upr xi i0) = (A .: Gamma) i0 with
           | None => eq_refl | Some j => H j end.

Fixpoint ren_ty_v {m} {Gamma: ctx m} {v A} (d: Gamma ⊩ v : A) {struct d} :
  forall n (Delta: ctx n) (xi: fin m -> fin n), (forall i, Delta (xi i) = Gamma i) -> Delta ⊩ ren_value xi v : A :=
  match d in value_typing _ v0 A0 return forall n (Delta: ctx n) (xi: fin m -> fin n), (forall i, Delta (xi i) = Gamma i) -> Delta ⊩ ren_value xi v0 : A0 with
  | typeVar _ i => fun n Delta xi H => eq_rect _ (fun T => Delta ⊩ var_value (xi i) : T) (typeVar Delta (xi i)) _ (H i)
  | typeUnit _ => fun n Delta xi H => typeUnit Delta
  | typePair d1 d2 => fun n Delta xi H => typePair (ren_ty_v d1 Delta xi H) (ren_ty_v d2 Delta xi H)
  | typeSum A1 A2 b d => fun n Delta xi H => typeSum A1 A2 b (ren_ty_v d Delta xi H)
  | typeThunk d => fun n Delta xi H => typeThunk (ren_ty_c d Delta xi H)
  end
with ren_ty_c {m} {Gamma: ctx m} {c B} (d: Gamma ⊢ c : B) {struct d} :
  forall n (Delta: ctx n) (xi: fin m -> fin n), (forall i, Delta (xi i) = Gamma i) -> Delta ⊢ ren_comp xi c : B :=
  match d in computation_typing _ c0 B0 return forall n (Delta: ctx n) (xi: fin m -> fin n), (forall i, Delta (xi i) = Gamma i) -> Delta ⊢ ren_comp xi c0 : B0 with
  | typeCone _ => fun n Delta xi H => typeCone Delta
  | @typeLambda _ _ c A B d => fun n Delta xi H => typeLambda (ren_ty_c d (A .: Delta) (upr xi) (up_ren_ty A H))
  | @typeLetin _ _ c1 c2 A B d1 d2 => fun n Delta xi H => typeLetin (ren_ty_c d1 Delta xi H) (ren_ty_c d2 (A .: Delta) (upr xi) (up_ren_ty A H))
  | @typeRet _ _ v A d => fun n Delta xi H => typeRet (ren_ty_v d Delta xi H)
  | @typeApp _ _ c v A B d1 d2 => fun n Delta xi H => typeApp (ren_ty_c d1 Delta xi H) (ren_ty_v d2 Delta xi H)
  | @typeTuple _ _ c1 c2 B1 B2 d1 d2 => fun n Delta xi H => typeTuple (ren_ty_c d1 Delta xi H) (ren_ty_c d2 Delta xi H)
  | @typeProj _ _ b c B1 B2 d => fun n Delta xi H => typeProj b (ren_ty_c d Delta xi H)
  | @typeForce _ _ v A d => fun n Delta xi H => typeForce (ren_ty_v d Delta xi H)
  | @typeCaseZ _ _ v A d => fun n Delta xi H => typeCaseZ A (ren_ty_v d Delta xi H)
  | @typeCaseS _ _ v c1 c2 A1 A2 C d d1 d2 => fun n Delta xi H =>
      typeCaseS (ren_ty_v d Delta xi H) (ren_ty_c d1 (A1 .: Delta) (upr xi) (up_ren_ty A1 H)) (ren_ty_c d2 (A2 .: Delta) (upr xi) (up_ren_ty A2 H))
  | @typeCaseP _ _ v c A B C d d1 => fun n Delta xi H =>
      typeCaseP (ren_ty_v d Delta xi H) (ren_ty_c d1 (B .: (A .: Delta)) (upr (upr xi)) (up_ren_ty B (up_ren_ty A H)))
  end.

Definition up_ty {m n} {Gamma: ctx m} {Delta: ctx n} {sigma: fin m -> value n} (A: valtype)
  (H: forall i, Delta ⊩ sigma i : Gamma i) :
  forall i : fin (S m), (A .: Delta) ⊩ upv sigma i : (A .: Gamma) i :=
  fun i => match i as i0 return (A .: Delta) ⊩ upv sigma i0 : (A .: Gamma) i0 with
           | None => typeVar (A .: Delta) None
           | Some j => ren_ty_v (H j) (A .: Delta) shift (fun _ => eq_refl) end.

Fixpoint subst_ty_v {m} {Gamma: ctx m} {v A} (d: Gamma ⊩ v : A) {struct d} :
  forall n (Delta: ctx n) (sigma: fin m -> value n), (forall i, Delta ⊩ sigma i : Gamma i) -> Delta ⊩ subst_value sigma v : A :=
  match d in value_typing _ v0 A0 return forall n (Delta: ctx n) (sigma: fin m -> value n), (forall i, Delta ⊩ sigma i : Gamma i) -> Delta ⊩ subst_value sigma v0 : A0 with
  | typeVar _ i => fun n Delta sigma H => H i
  | typeUnit _ => fun n Delta sigma H => typeUnit Delta
  | typePair d1 d2 => fun n Delta sigma H => typePair (subst_ty_v d1 sigma H) (subst_ty_v d2 sigma H)
  | typeSum A1 A2 b d => fun n Delta sigma H => typeSum A1 A2 b (subst_ty_v d sigma H)
  | typeThunk d => fun n Delta sigma H => typeThunk (subst_ty_c d sigma H)
  end
with subst_ty_c {m} {Gamma: ctx m} {c B} (d: Gamma ⊢ c : B) {struct d} :
  forall n (Delta: ctx n) (sigma: fin m -> value n), (forall i, Delta ⊩ sigma i : Gamma i) -> Delta ⊢ subst_comp sigma c : B :=
  match d in computation_typing _ c0 B0 return forall n (Delta: ctx n) (sigma: fin m -> value n), (forall i, Delta ⊩ sigma i : Gamma i) -> Delta ⊢ subst_comp sigma c0 : B0 with
  | typeCone _ => fun n Delta sigma H => typeCone Delta
  | @typeLambda _ _ c A B d => fun n Delta sigma H => typeLambda (subst_ty_c d (upv sigma) (up_ty A H))
  | @typeLetin _ _ c1 c2 A B d1 d2 => fun n Delta sigma H => typeLetin (subst_ty_c d1 sigma H) (subst_ty_c d2 (upv sigma) (up_ty A H))
  | @typeRet _ _ v A d => fun n Delta sigma H => typeRet (subst_ty_v d sigma H)
  | @typeApp _ _ c v A B d1 d2 => fun n Delta sigma H => typeApp (subst_ty_c d1 sigma H) (subst_ty_v d2 sigma H)
  | @typeTuple _ _ c1 c2 B1 B2 d1 d2 => fun n Delta sigma H => typeTuple (subst_ty_c d1 sigma H) (subst_ty_c d2 sigma H)
  | @typeProj _ _ b c B1 B2 d => fun n Delta sigma H => typeProj b (subst_ty_c d sigma H)
  | @typeForce _ _ v A d => fun n Delta sigma H => typeForce (subst_ty_v d sigma H)
  | @typeCaseZ _ _ v A d => fun n Delta sigma H => typeCaseZ A (subst_ty_v d sigma H)
  | @typeCaseS _ _ v c1 c2 A1 A2 C d d1 d2 => fun n Delta sigma H =>
      typeCaseS (subst_ty_v d sigma H) (subst_ty_c d1 (upv sigma) (up_ty A1 H)) (subst_ty_c d2 (upv sigma) (up_ty A2 H))
  | @typeCaseP _ _ v c A B C d d1 => fun n Delta sigma H =>
      typeCaseP (subst_ty_v d sigma H) (subst_ty_c d1 (upv (upv sigma)) (up_ty B (up_ty A H)))
  end.


Fixpoint fill_ty_v {m n} {Gamma: ctx m} {Delta: ctx n} {C: vctx false m n} {A T}
  (d: vctxTyping Gamma Delta C A T) {struct d} :
  forall M: comp n, Delta ⊢ M : T -> Gamma ⊩ fillv C M : A :=
  match d in @vctxTyping _ _ _ n0 Delta0 C0 A0 T0 return forall M: comp n0, Delta0 ⊢ M : T0 -> Gamma ⊩ fillv C0 M : A0 with
  | @vctxTypingHole _ _ _ A H => fun M h => False_rect _ H
  | @vctxTypingPairL _ _ _ n Delta C A A1 A2 v d1 d2 => fun M h => typePair (fill_ty_v d1 h) d2
  | @vctxTypingPairR _ _ _ n Delta C A A1 A2 v d1 d2 => fun M h => typePair d1 (fill_ty_v d2 h)
  | @vctxTypingInj _ _ _ n Delta C A A1 A2 b d1 => fun M h => typeSum A1 A2 b (fill_ty_v d1 h)
  | @vctxTypingThunk _ _ _ n Delta C B A d1 => fun M h => typeThunk (fill_ty_c d1 h)
  end
with fill_ty_c {m n} {Gamma: ctx m} {Delta: ctx n} {C: cctx false m n} {B T}
  (d: cctxTyping Gamma Delta C B T) {struct d} :
  forall M: comp n, Delta ⊢ M : T -> Gamma ⊢ fillc C M : B :=
  match d in @cctxTyping _ _ _ n0 Delta0 C0 B0 T0 return forall M: comp n0, Delta0 ⊢ M : T0 -> Gamma ⊢ fillc C0 M : B0 with
  | @cctxTypingHole _ _ _ A H => fun M h => h
  | @cctxTypingLambda _ _ _ n Delta C A A' B d1 => fun M h => typeLambda (fill_ty_c d1 h)
  | @cctxTypingForce _ _ _ n Delta C B A' d1 => fun M h => typeForce (fill_ty_v d1 h)
  | @cctxTypingAppL _ _ _ n Delta C A A' B v d1 d2 => fun M h => typeApp (fill_ty_c d1 h) d2
  | @cctxTypingAppR _ _ _ n Delta c C A A' B d1 d2 => fun M h => typeApp d1 (fill_ty_v d2 h)
  | @cctxTypingTupleL _ _ _ n Delta C B1 B2 A c d1 d2 => fun M h => typeTuple (fill_ty_c d1 h) d2
  | @cctxTypingTupleR _ _ _ n Delta C B1 B2 A c d1 d2 => fun M h => typeTuple d1 (fill_ty_c d2 h)
  | @cctxTypingRet _ _ _ n Delta C A A' d1 => fun M h => typeRet (fill_ty_v d1 h)
  | @cctxTypingLetinL _ _ _ n Delta C A A' B c d1 d2 => fun M h => typeLetin (fill_ty_c d1 h) d2
  | @cctxTypingLetinR _ _ _ n Delta C A A' B c d1 d2 => fun M h => typeLetin d1 (fill_ty_c d2 h)
  | @cctxTypingProj _ _ _ n Delta C A B1 B2 b d1 => fun M h => typeProj b (fill_ty_c d1 h)
  | @cctxTypingCaseZ _ _ _ n Delta C A A' d1 => fun M h => typeCaseZ A (fill_ty_v d1 h)
  | @cctxTypingCaseSV _ _ _ n Delta C A1 A2 A' B c1 c2 d1 d2 d3 => fun M h => typeCaseS (fill_ty_v d1 h) d2 d3
  | @cctxTypingCaseSL _ _ _ n Delta C A1 A2 A' B v c2 d1 d2 d3 => fun M h => typeCaseS d1 (fill_ty_c d2 h) d3
  | @cctxTypingCaseSR _ _ _ n Delta C A1 A2 A' B v c1 d1 d2 d3 => fun M h => typeCaseS d1 d2 (fill_ty_c d3 h)
  | @cctxTypingCasePV _ _ _ n Delta C A1 A2 A' B c d1 d2 => fun M h => typeCaseP (fill_ty_v d1 h) d2
  | @cctxTypingCasePC _ _ _ n Delta C A1 A2 A' B v d1 d2 => fun M h => typeCaseP d1 (fill_ty_c d2 h)
  end.

Open Scope subst_scope.
Import CommaNotation.


Lemma subst1_ty m (Gamma: ctx m) A (c: comp (S m)) B v :
  (A .: Gamma) ⊢ c : B -> Gamma ⊩ v : A -> Gamma ⊢ c[v..] : B.
Proof.
  intros D Dv. eapply subst_ty_c; [exact D | ].
  intros [i|]; [ exact (typeVar Gamma i) | exact Dv ].
Qed.

Lemma subst2_ty m (Gamma: ctx m) A B (c: comp (S (S m))) C v1 v2 :
  (B .: (A .: Gamma)) ⊢ c : C -> Gamma ⊩ v1 : A -> Gamma ⊩ v2 : B -> Gamma ⊢ c[v2,v1..] : C.
Proof.
  intros D D1 D2. eapply subst_ty_c; [exact D | ].
  intros [ [i|] | ]; [ exact (typeVar Gamma i) | exact D1 | exact D2 ].
Qed.

Lemma step_pres n (c c': comp n) : c > c' ->
  forall (Gamma: ctx n) B, inhabited (Gamma ⊢ c : B) -> inhabited (Gamma ⊢ c' : B).
Proof.
  intros H; induction H; intros Gamma B [D].
  - inversion H; subst.
    + inversion D; subst. inversion X; subst. exact (inhabits X0).
    + inversion D; subst. inversion X; subst. exact (inhabits (subst1_ty X1 X0)).
    + inversion D; subst. destruct b; inversion X; subst; apply inhabits; assumption.
    + inversion D; subst. inversion X; subst. exact (inhabits (subst1_ty X0 X1)).
    + inversion D; subst. inversion X; subst. destruct b; [ exact (inhabits (subst1_ty X0 X2)) | exact (inhabits (subst1_ty X1 X2)) ].
    + inversion D; subst. inversion X; subst. exact (inhabits (subst2_ty X0 X1 X2)).
  - inversion D; subst. destruct (IHstep _ _ (inhabits X)) as [Y]. exact (inhabits (typeApp Y X0)).
  - inversion D; subst. destruct (IHstep _ _ (inhabits X)) as [Y]. exact (inhabits (typeProj b Y)).
  - inversion D; subst. destruct (IHstep _ _ (inhabits X)) as [Y]. exact (inhabits (typeLetin Y X0)).
Qed.

Inductive ground {n: nat} : value n -> Prop :=
| groundU : ground u
| groundPair v1 v2 : ground v1 -> ground v2 -> ground (pair v1 v2)
| groundInj b v : ground v -> ground (inj b v).

Lemma ground_typed (G: groundtype) : forall (v: value 0),
  inhabited (null ⊩ v : to_valtype G) -> ground v.
Proof.
  induction G; intros v [D]; simpl in D; inversion D; subst.
  - destruct i.
  - constructor.
  - destruct i.
  - destruct b; apply groundInj; [ apply IHG1 | apply IHG2 ]; apply inhabits; match goal with H: _ ⊩ _ : _ |- _ => exact H end.
  - destruct i.
  - constructor; [ apply IHG1 | apply IHG2 ]; apply inhabits; match goal with H: _ ⊩ _ : _ |- _ => exact H end.
Qed.

Lemma steps_pres n (c c': comp n) : c >* c' ->
  forall (Gamma: ctx n) B, inhabited (Gamma ⊢ c : B) -> inhabited (Gamma ⊢ c' : B).
Proof.
  intros H; induction H; intros Gamma B D; [ exact D | ].
  apply IHstar. eapply step_pres; eassumption.
Qed.

Lemma ret_ground (G: groundtype) (c: comp 0) v :
  inhabited (null ⊢ c : F (to_valtype G)) -> c >* ret v -> ground v.
Proof.
  intros D H. destruct (steps_pres H D) as [D']. inversion D'; subst.
  apply (ground_typed G). apply inhabits. assumption.
Qed.



Lemma subst_shift n m (a: value m) (rho: fin n -> value m) (s: value n) :
  subst_value (scons a rho) (ren_value shift s) = subst_value rho s.
Proof. apply ren_subst_value. intros; reflexivity. Qed.

(* substitution equations *)
Lemma subst_cons_a n m (sigma: fin n -> value m) (c: comp (S n)) (v: value n) :
  subst_comp sigma (c[v..]) = subst_comp (scons (subst_value sigma v) sigma) c.
Proof. apply subst_subst_comp. intros [x|]; reflexivity. Qed.

Lemma subst_cons_b n m (sigma: fin n -> value m) (c: comp (S n)) (v: value m) :
  (subst_comp (upv sigma) c)[v..] = subst_comp (scons v sigma) c.
Proof.
  apply subst_subst_comp. intros [x|]; [ | reflexivity ].
  change (subst_value (scons v (@ids value _ m)) (ren_value shift (sigma x)) = sigma x).
  rewrite subst_shift. apply subst_id_value. intros; reflexivity.
Qed.

Lemma subst_cons_c n m (sigma: fin n -> value m) (c: comp (S (S n))) (v1 v2: value n) :
  subst_comp sigma (c[v2,v1..]) = subst_comp (scons (subst_value sigma v2) (scons (subst_value sigma v1) sigma)) c.
Proof. apply subst_subst_comp. intros [ [x|] | ]; reflexivity. Qed.

Lemma subst_cons_d n m (sigma: fin n -> value m) (c: comp (S (S n))) (v1 v2: value m) :
  (subst_comp (upv (upv sigma)) c)[v2,v1..] = subst_comp (scons v2 (scons v1 sigma)) c.
Proof.
  apply subst_subst_comp. intros [ [x|] | ]; try reflexivity.
  change (subst_value (scons v2 (scons v1 (@ids value _ m))) (ren_value shift (ren_value shift (sigma x))) = sigma x).
  rewrite subst_shift, subst_shift. apply subst_id_value. intros; reflexivity.
Qed.

Lemma ren_cons_a n m (xi: fin n -> fin m) (c: comp (S n)) (v: value n) :
  ren_comp xi (c[v..]) = (ren_comp (upr xi) c)[(ren_value xi v)..].
Proof.
  transitivity (subst_comp (scons (ren_value xi v) (fun i => var_value (xi i))) c).
  - apply subst_ren_comp. intros [x|]; reflexivity.
  - symmetry. apply ren_subst_comp. intros [x|]; reflexivity.
Qed.

Lemma ren_cons_c n m (xi: fin n -> fin m) (c: comp (S (S n))) (v1 v2: value n) :
  ren_comp xi (c[v2,v1..]) = (ren_comp (upr (upr xi)) c)[(ren_value xi v2),(ren_value xi v1)..].
Proof.
  transitivity (subst_comp (scons (ren_value xi v2) (scons (ren_value xi v1) (fun i => var_value (xi i)))) c).
  - apply subst_ren_comp. intros [ [x|] | ]; reflexivity.
  - symmetry. apply ren_subst_comp. intros [ [x|] | ]; reflexivity.
Qed.



Inductive par : forall n, comp n -> comp n -> Prop :=
| pCu n : par (@cu n) (@cu n)
| pForce n (v v': value n) : parv v v' -> par (force v) (force v')
| pForceThunk n (c c': comp n) : par c c' -> par (force (thunk c)) c'
| pLambda n (c c': comp (S n)) : par c c' -> par (lambda c) (lambda c')
| pApp n (c c': comp n) v v' : par c c' -> parv v v' -> par (app c v) (app c' v')
| pBeta n (c c': comp (S n)) (v v': value n) : par c c' -> parv v v' -> par (app (lambda c) v) (c'[v'..])
| pTuple n (c1 c1' c2 c2': comp n) : par c1 c1' -> par c2 c2' -> par (tuple c1 c2) (tuple c1' c2')
| pRet n (v v': value n) : parv v v' -> par (ret v) (ret v')
| pLetin n (c1 c1': comp n) (c2 c2': comp (S n)) : par c1 c1' -> par c2 c2' -> par (letin c1 c2) (letin c1' c2')
| pLetinRet n (c c': comp (S n)) (v v': value n) : par c c' -> parv v v' -> par (letin (ret v) c) (c'[v'..])
| pProj n b (c c': comp n) : par c c' -> par (proj b c) (proj b c')
| pProjTuple n b (c1 c1' c2 c2': comp n) : par c1 c1' -> par c2 c2' ->
    par (proj b (tuple c1 c2)) (if b then c1' else c2')
| pCaseZ n (v v': value n) : parv v v' -> par (caseZ v) (caseZ v')
| pCaseS n (v v': value n) (c1 c1' c2 c2': comp (S n)) : parv v v' -> par c1 c1' -> par c2 c2' ->
    par (caseS v c1 c2) (caseS v' c1' c2')
| pCaseSInj n b (v v': value n) (c1 c1' c2 c2': comp (S n)) : parv v v' -> par c1 c1' -> par c2 c2' ->
    par (caseS (inj b v) c1 c2) ((if b then c1' else c2')[v'..])
| pCaseP n (v v': value n) (c c': comp (S (S n))) : parv v v' -> par c c' -> par (caseP v c) (caseP v' c')
| pCasePPair n (v1 v1' v2 v2': value n) (c c': comp (S (S n))) : parv v1 v1' -> parv v2 v2' -> par c c' ->
    par (caseP (pair v1 v2) c) (c'[v2',v1'..])
with parv : forall n, value n -> value n -> Prop :=
| pvVar n (x: fin n) : parv (var_value x) (var_value x)
| pvU n : parv (@u n) (@u n)
| pvPair n (v1 v1' v2 v2': value n) : parv v1 v1' -> parv v2 v2' -> parv (pair v1 v2) (pair v1' v2')
| pvInj n b (v v': value n) : parv v v' -> parv (inj b v) (inj b v')
| pvThunk n (c c': comp n) : par c c' -> parv (thunk c) (thunk c').

Arguments par {n} _ _.
Arguments parv {n} _ _.

Scheme par_ind' := Induction for par Sort Prop
  with parv_ind' := Induction for parv Sort Prop.
Combined Scheme par_mutind from par_ind', parv_ind'.

Lemma par_refl_mut : forall n,
  (forall (v: value n), parv v v) /\ (forall (c: comp n), par c c).
Proof.
  apply value_comp_ind; intros; try (destruct b); constructor; auto.
Qed.
Lemma par_refl n (c: comp n) : par c c. Proof. apply par_refl_mut. Qed.
Lemma parv_refl n (v: value n) : parv v v. Proof. apply par_refl_mut. Qed.

(* renaming *)
Lemma par_ren_mut :
  (forall n (c c': comp n), par c c' -> forall m (xi: fin n -> fin m), par (ren_comp xi c) (ren_comp xi c')) /\
  (forall n (v v': value n), parv v v' -> forall m (xi: fin n -> fin m), parv (ren_value xi v) (ren_value xi v')).
Proof.
  apply par_mutind; intros; simpl; try (constructor; auto; fail).
  - rewrite ren_cons_a. constructor; auto.
  - rewrite ren_cons_a. constructor; auto.
  - destruct b; [ exact (pProjTuple true (H _ xi) (H0 _ xi)) | exact (pProjTuple false (H _ xi) (H0 _ xi)) ].
  - rewrite ren_cons_a. destruct b; [ exact (pCaseSInj true (H _ xi) (H0 _ (upr xi)) (H1 _ (upr xi))) | exact (pCaseSInj false (H _ xi) (H0 _ (upr xi)) (H1 _ (upr xi))) ].
  - rewrite ren_cons_c. constructor; auto.
Qed.
Lemma par_ren n (c c': comp n) m (xi: fin n -> fin m) : par c c' -> par (ren_comp xi c) (ren_comp xi c').
Proof. intros H. exact (proj1 par_ren_mut _ _ _ H _ xi). Qed.
Lemma parv_ren n (v v': value n) m (xi: fin n -> fin m) : parv v v' -> parv (ren_value xi v) (ren_value xi v').
Proof. intros H. exact (proj2 par_ren_mut _ _ _ H _ xi). Qed.

Definition psubst {n m} (sigma sigma': fin n -> value m) := forall i, parv (sigma i) (sigma' i).

Lemma psubst_up n m (sigma sigma': fin n -> value m) : psubst sigma sigma' -> psubst (upv sigma) (upv sigma').
Proof.
  intros H [i|]; [ | constructor ].
  apply parv_ren, H.
Qed.

Lemma psubst_cons n m (sigma sigma': fin n -> value m) v v' : psubst sigma sigma' -> parv v v' ->
  psubst (scons v sigma) (scons v' sigma').
Proof. intros H Hv [i|]; [ apply H | exact Hv ]. Qed.

Lemma par_subst_mut :
  (forall n (c c': comp n), par c c' -> forall m (sigma sigma': fin n -> value m), psubst sigma sigma' ->
     par (subst_comp sigma c) (subst_comp sigma' c')) /\
  (forall n (v v': value n), parv v v' -> forall m (sigma sigma': fin n -> value m), psubst sigma sigma' ->
     parv (subst_value sigma v) (subst_value sigma' v')).
Proof.
  apply par_mutind; intros; simpl; try (constructor; auto using psubst_up; fail).
  - rewrite subst_cons_a, <- subst_cons_b. apply pBeta; [ apply H; apply psubst_up; auto | apply H0; auto ].
  - rewrite subst_cons_a, <- subst_cons_b. apply pLetinRet; [ apply H; apply psubst_up; auto | apply H0; auto ].
  - destruct b; [ exact (pProjTuple true (H _ _ _ H1) (H0 _ _ _ H1)) | exact (pProjTuple false (H _ _ _ H1) (H0 _ _ _ H1)) ].
  - rewrite subst_cons_a. destruct b; rewrite <- subst_cons_b.
    + exact (pCaseSInj true (H _ _ _ H2) (H0 _ _ _ (psubst_up H2)) (H1 _ _ _ (psubst_up H2))).
    + exact (pCaseSInj false (H _ _ _ H2) (H0 _ _ _ (psubst_up H2)) (H1 _ _ _ (psubst_up H2))).
  - rewrite subst_cons_c, <- subst_cons_d. apply pCasePPair; [ auto | auto | apply H1; apply psubst_up, psubst_up; auto ].
  - match goal with H: psubst _ _ |- _ => apply H end.
Qed.

Lemma par_subst n (c c': comp n) m (sigma sigma': fin n -> value m) :
  par c c' -> psubst sigma sigma' -> par (subst_comp sigma c) (subst_comp sigma' c').
Proof. intros H H1. exact (proj1 par_subst_mut _ _ _ H _ _ _ H1). Qed.
Lemma parv_subst n (v v': value n) m (sigma sigma': fin n -> value m) :
  parv v v' -> psubst sigma sigma' -> parv (subst_value sigma v) (subst_value sigma' v').
Proof. intros H H1. exact (proj2 par_subst_mut _ _ _ H _ _ _ H1). Qed.



Lemma star_trans X (R: X -> X -> Prop) (a b c: X) : star R a b -> star R b c -> star R a c.
Proof. induction 1; [ auto | intros; eapply starStep; eauto ]. Qed.

Lemma star_one X (R: X -> X -> Prop) (a b: X) : R a b -> star R a b.
Proof. intros; eapply starStep; [ eassumption | constructor ]. Qed.

Lemma star_app n (c c': comp n) v : star step c c' -> star step (app c v) (app c' v).
Proof. induction 1; [ constructor | eapply starStep; [ apply stepApp; eassumption | assumption ] ]. Qed.
Lemma star_proj n b (c c': comp n) : star step c c' -> star step (proj b c) (proj b c').
Proof. induction 1; [ constructor | eapply starStep; [ apply stepProj; eassumption | assumption ] ]. Qed.
Lemma star_letin n (c c': comp n) (d: comp (S n)) : star step c c' -> star step (letin c d) (letin c' d).
Proof. induction 1; [ constructor | eapply starStep; [ apply stepLetin; eassumption | assumption ] ]. Qed.

(* pstep and sstep are included in par *)
Lemma pstep_par n (c c': comp n) : pstep c c' -> par c c'.
Proof.
  intros H. inversion H; subst.
  - apply pForceThunk, par_refl.
  - apply pBeta; [ apply par_refl | apply parv_refl ].
  - apply pProjTuple; apply par_refl.
  - apply pLetinRet; [ apply par_refl | apply parv_refl ].
  - apply pCaseSInj; [ apply parv_refl | apply par_refl | apply par_refl ].
  - apply pCasePPair; [ apply parv_refl | apply parv_refl | apply par_refl ].
Qed.

Scheme sstep_ind' := Induction for sstep Sort Prop
  with sstep_value_ind' := Induction for sstep_value Sort Prop.
Combined Scheme sstep_mutind from sstep_ind', sstep_value_ind'.

Lemma sstep_par_mut : forall n,
  (forall (c c': comp n), sstep c c' -> par c c') /\
  (forall (v v': value n), sstep_value v v' -> parv v v').
Proof.
  apply sstep_mutind; intros; try (constructor; auto using par_refl, parv_refl; fail).
  apply pstep_par; assumption.
Qed.

(* sstep is a congruence for contexts *)
Fixpoint fill_sstep_v {m n} (C: vctx false m n) {struct C} :
  forall (M M': comp n), sstep M M' -> sstep_value (fillv C M) (fillv C M') :=
  match C in vctx _ _ n0 return forall (M M': comp n0), sstep M M' -> sstep_value (fillv C M) (fillv C M') with
  | @vctxHole _ _ H => fun M M' h => False_rect _ H
  | @vctxPairL _ _ n C v => fun M M' h => sstepValuePairL v (fill_sstep_v C h)
  | @vctxPairR _ _ n v C => fun M M' h => sstepValuePairR v (fill_sstep_v C h)
  | @vctxInj _ _ n b C => fun M M' h => sstepValueInj b (fill_sstep_v C h)
  | @vctxThunk _ _ n C => fun M M' h => sstepValueThunk (fill_sstep_c C h)
  end
with fill_sstep_c {m n} (C: cctx false m n) {struct C} :
  forall (M M': comp n), sstep M M' -> sstep (fillc C M) (fillc C M') :=
  match C in cctx _ _ n0 return forall (M M': comp n0), sstep M M' -> sstep (fillc C M) (fillc C M') with
  | @cctxHole _ _ H => fun M M' h => h
  | @cctxForce _ _ n C => fun M M' h => sstepForce (fill_sstep_v C h)
  | @cctxLambda _ _ n C => fun M M' h => sstepLambda (fill_sstep_c C h)
  | @cctxAppL _ _ n C v => fun M M' h => sstepAppL v (fill_sstep_c C h)
  | @cctxAppR _ _ n c C => fun M M' h => sstepAppR c (fill_sstep_v C h)
  | @cctxTupleL _ _ n C c => fun M M' h => sstepTupleL c (fill_sstep_c C h)
  | @cctxTupleR _ _ n c C => fun M M' h => sstepTupleR c (fill_sstep_c C h)
  | @cctxRet _ _ n C => fun M M' h => sstepRet (fill_sstep_v C h)
  | @cctxLetinL _ _ n C c => fun M M' h => sstepLetinL c (fill_sstep_c C h)
  | @cctxLetinR _ _ n c C => fun M M' h => sstepLetinR c (fill_sstep_c C h)
  | @cctxProj _ _ n b C => fun M M' h => sstepProj b (fill_sstep_c C h)
  | @cctxCaseZ _ _ n C => fun M M' h => sstepCaseZ (fill_sstep_v C h)
  | @cctxCaseSV _ _ n C c1 c2 => fun M M' h => sstepCaseSV c1 c2 (fill_sstep_v C h)
  | @cctxCaseSL _ _ n v C c2 => fun M M' h => sstepCaseSL v c2 (fill_sstep_c C h)
  | @cctxCaseSR _ _ n v c1 C => fun M M' h => sstepCaseSR v c1 (fill_sstep_c C h)
  | @cctxCasePV _ _ n C c => fun M M' h => sstepCasePV c (fill_sstep_v C h)
  | @cctxCasePC _ _ n v C => fun M M' h => sstepCasePC v (fill_sstep_c C h)
  end.


From Stdlib Require Import Eqdep_dec PeanoNat.
Ltac clean_sigma := repeat match goal with
  | H: existT _ ?n ?a = existT _ ?n ?b |- _ =>
      apply (Eqdep_dec.inj_pair2_eq_dec _ Nat.eq_dec) in H; subst
  end.
Ltac inv H := inversion H; subst; clean_sigma; subst.


Lemma inv_force n (v: value n) s : step (force v) s -> exists c, v = thunk c /\ s = c.
Proof. intros H. inv H. inversion H0; subst. eauto. Qed.

Lemma inv_app n (c: comp n) v s : step (app c v) s ->
  (exists c'', step c c'' /\ s = app c'' v) \/ (exists d, c = lambda d /\ s = d[v..]).
Proof.
  intros H. inv H.
  - inversion H0; subst. right. eauto.
  - left. eauto.
Qed.

Lemma inv_proj n b (c: comp n) s : step (proj b c) s ->
  (exists c'', step c c'' /\ s = proj b c'') \/ (exists c1 c2, c = tuple c1 c2 /\ s = if b then c1 else c2).
Proof.
  intros H. inv H.
  - inversion H0; subst. right. eauto.
  - left. eauto.
Qed.

Lemma inv_letin n (c: comp n) (d: comp (S n)) s : step (letin c d) s ->
  (exists c'', step c c'' /\ s = letin c'' d) \/ (exists v, c = ret v /\ s = d[v..]).
Proof.
  intros H. inv H.
  - inversion H0; subst. right. eauto.
  - left. eauto.
Qed.

Lemma inv_caseS n (v: value n) (c1 c2: comp (S n)) s : step (caseS v c1 c2) s ->
  exists b w, v = inj b w /\ s = (if b then c1 else c2)[w..].
Proof. intros H. inv H. inversion H0; subst. eauto. Qed.

Lemma inv_caseP n (v: value n) (c: comp (S (S n))) s : step (caseP v c) s ->
  exists w1 w2, v = pair w1 w2 /\ s = c[w2,w1..].
Proof. intros H. inv H. inversion H0; subst. eauto. Qed.

Lemma inv_cu n (s: comp n) : step cu s -> False.
Proof. intros H. inv H. inversion H0. Qed.
Lemma inv_lambda n (d: comp (S n)) s : step (lambda d) s -> False.
Proof. intros H. inv H. inversion H0. Qed.
Lemma inv_tuple n (c1 c2: comp n) s : step (tuple c1 c2) s -> False.
Proof. intros H. inv H. inversion H0. Qed.
Lemma inv_ret n (v: value n) s : step (ret v) s -> False.
Proof. intros H. inv H. inversion H0. Qed.
Lemma inv_caseZ n (v: value n) s : step (caseZ v) s -> False.
Proof. intros H. inv H. inversion H0. Qed.

Lemma psubst_id n : @psubst n n (@ids value _ n) (@ids value _ n).
Proof. intros i. apply parv_refl. Qed.

Lemma psubst_single n (v v': value n) : parv v v' -> psubst (v..) (v'..).
Proof. intros H. apply psubst_cons; [ apply psubst_id | exact H ]. Qed.

Lemma psubst_double n (v1 v1' v2 v2': value n) : parv v1 v1' -> parv v2 v2' -> psubst (v2,v1..) (v2',v1'..).
Proof. intros H1 H2. apply psubst_cons; [ apply psubst_cons; [ apply psubst_id | exact H1 ] | exact H2 ]. Qed.

Lemma par_subst1 n (c c': comp (S n)) (v v': value n) : par c c' -> parv v v' -> par (c[v..]) (c'[v'..]).
Proof. intros H Hv. apply par_subst; [ exact H | apply psubst_single, Hv ]. Qed.

Lemma par_subst2 n (c c': comp (S (S n))) (v1 v1' v2 v2': value n) :
  par c c' -> parv v1 v1' -> parv v2 v2' -> par (c[v2,v1..]) (c'[v2',v1'..]).
Proof. intros H H1 H2. apply par_subst; [ exact H | apply psubst_double; assumption ]. Qed.

Lemma parv_inv_thunk n (c: comp n) v' : parv (thunk c) v' -> exists c', v' = thunk c' /\ par c c'.
Proof. intros H. inv H. eauto. Qed.
Lemma parv_inv_inj n b (w: value n) v' : parv (inj b w) v' -> exists w', v' = inj b w' /\ parv w w'.
Proof. intros H. inv H. eauto. Qed.
Lemma parv_inv_pair n (w1 w2: value n) v' : parv (pair w1 w2) v' -> exists w1' w2', v' = pair w1' w2' /\ parv w1 w1' /\ parv w2 w2'.
Proof. intros H. inv H. eauto 6. Qed.
Lemma par_inv_lambda n (d: comp (S n)) c' : par (lambda d) c' -> exists d', c' = lambda d' /\ par d d'.
Proof. intros H. inv H. eauto. Qed.
Lemma par_inv_ret n (v: value n) c' : par (ret v) c' -> exists v', c' = ret v' /\ parv v v'.
Proof. intros H. inv H. eauto. Qed.
Lemma par_inv_tuple n (c1 c2: comp n) c' : par (tuple c1 c2) c' -> exists c1' c2', c' = tuple c1' c2' /\ par c1 c1' /\ par c2 c2'.
Proof. intros H. inv H. eauto 6. Qed.

Lemma par_fwd n (t s: comp n) : par t s -> forall t1, step t t1 ->
  exists s1, star step s s1 /\ par t1 s1.
Proof.
  induction 1; intros t1 Hs.
  - destruct (inv_cu Hs).
  - destruct (inv_force Hs) as [c [ -> -> ] ]. destruct (parv_inv_thunk H) as [c' [ -> Hc ] ].
    exists c'. split; [ apply star_one, stepPrimitive, pstepForce | assumption ].
  - destruct (inv_force Hs) as [c0 [E ->] ]. injection E as ->. exists c'. split; [ constructor | assumption ].
  - destruct (inv_lambda Hs).
  - destruct (inv_app Hs) as [ [ c'' [ H1 -> ] ] | [d [ -> -> ] ] ].
    + destruct (IHpar _ H1) as [s1 [S1 P1] ]. exists (app s1 v'). split.
      * apply star_app; assumption.
      * apply pApp; assumption.
    + destruct (par_inv_lambda H) as [d' [ -> Hd ] ]. exists (d'[v'..]). split.
      * apply star_one, stepPrimitive. apply (pstepApp d' v'). reflexivity.
      * apply par_subst1; assumption.
  - destruct (inv_app Hs) as [ [ c'' [ H1 -> ] ] | [d [E ->] ] ].
    + destruct (inv_lambda H1).
    + injection E as ->. exists (c'[v'..]). split; [ constructor | apply par_subst1; assumption ].
  - destruct (inv_tuple Hs).
  - destruct (inv_ret Hs).
  - destruct (inv_letin Hs) as [ [ c'' [ H1 -> ] ] | [v [ -> -> ] ] ].
    + destruct (IHpar1 _ H1) as [s1 [S1 P1] ]. exists (letin s1 c2'). split.
      * apply star_letin; assumption.
      * apply pLetin; assumption.
    + destruct (par_inv_ret H) as [v' [ -> Hv ] ]. exists (c2'[v'..]). split.
      * apply star_one, stepPrimitive. apply (pstepLetin c2' v'). reflexivity.
      * apply par_subst1; assumption.
  - destruct (inv_letin Hs) as [ [ c'' [ H1 -> ] ] | [v0 [E ->] ] ].
    + destruct (inv_ret H1).
    + injection E as ->. exists (c'[v'..]). split; [ constructor | apply par_subst1; assumption ].
  - destruct (inv_proj Hs) as [ [ c'' [ H1 -> ] ] | [c1 [c2 [ -> -> ] ] ] ].
    + destruct (IHpar _ H1) as [s1 [S1 P1] ]. exists (proj b s1). split.
      * apply star_proj; assumption.
      * apply pProj; assumption.
    + destruct (par_inv_tuple H) as [c1' [c2' [ -> [ Hc1 Hc2 ] ] ] ]. exists (if b then c1' else c2'). split.
      * apply star_one, stepPrimitive. apply (pstepProj b c1' c2'). reflexivity.
      * destruct b; assumption.
  - destruct (inv_proj Hs) as [ [ c'' [ H1 -> ] ] | [d1 [d2 [E ->] ] ] ].
    + destruct (inv_tuple H1).
    + injection E as -> ->. exists (if b then c1' else c2'). split; [ constructor | destruct b; assumption ].
  - destruct (inv_caseZ Hs).
  - destruct (inv_caseS Hs) as [b [w [ -> -> ] ] ]. destruct (parv_inv_inj H) as [w' [ -> Hw ] ].
    exists ((if b then c1' else c2')[w'..]). split.
    + apply star_one, stepPrimitive. apply (pstepCaseS w' b c1' c2'). reflexivity.
    + destruct b; apply par_subst1; assumption.
  - destruct (inv_caseS Hs) as [b0 [w [E ->] ] ]. injection E as E1 E2; subst b0; subst w.
    exists ((if b then c1' else c2')[v'..]). split; [ constructor | destruct b; apply par_subst1; assumption ].
  - destruct (inv_caseP Hs) as [w1 [w2 [ -> -> ] ] ]. destruct (parv_inv_pair H) as [w1' [w2' [ -> [ Hw1 Hw2 ] ] ] ].
    exists (c'[w2',w1'..]). split.
    + apply star_one, stepPrimitive. apply (pstepCaseP w1' w2' c'). reflexivity.
    + apply par_subst2; assumption.
  - destruct (inv_caseP Hs) as [w1 [w2 [E ->] ] ]. injection E as -> ->.
    exists (c'[v2',v1'..]). split; [ constructor | apply par_subst2; assumption ].
Qed.

Lemma par_fwd_star n (t s: comp n) : par t s -> forall t1, star step t t1 ->
  exists s1, star step s s1 /\ par t1 s1.
Proof.
  intros Hpar t1 Hs. revert s Hpar. induction Hs as [ | x x' y Hx Hxy IH ]; intros s Hpar.
  - exists s. split; [ constructor | assumption ].
  - destruct (par_fwd Hpar Hx) as [s1 [Hs1 Hp] ]. destruct (IH _ Hp) as [s2 [Hs2 Hp2] ].
    exists s2. split; [ eapply star_trans; eassumption | assumption ].
Qed.

Lemma parv_inv_u_r n (v: value n) : parv v u -> v = u.
Proof. intros H. inv H. reflexivity. Qed.
Lemma parv_inv_inj_r n b (v w: value n) : parv v (inj b w) -> exists w0, v = inj b w0 /\ parv w0 w.
Proof. intros H. inv H. eauto. Qed.
Lemma parv_inv_pair_r n (v w1 w2: value n) : parv v (pair w1 w2) -> exists w1' w2', v = pair w1' w2' /\ parv w1' w1 /\ parv w2' w2.
Proof. intros H. inv H. eauto 6. Qed.
Lemma parv_inv_u n (v': value n) : parv u v' -> v' = u.
Proof. intros H. inv H. reflexivity. Qed.

Lemma ground_parv n (v v': value n) : ground v -> parv v v' -> v' = v.
Proof.
  intros H. revert v'. induction H; intros v' Hp.
  - apply parv_inv_u, Hp.
  - destruct (parv_inv_pair Hp) as [w1 [w2 [ -> [ h1 h2 ] ] ] ].
    rewrite (IHground1 _ h1), (IHground2 _ h2). reflexivity.
  - destruct (parv_inv_inj Hp) as [w [ -> h ] ]. rewrite (IHground _ h). reflexivity.
Qed.

Lemma ground_parv_rev n (v v': value n) : ground v' -> parv v v' -> v = v'.
Proof.
  intros H. revert v. induction H; intros v0 Hp.
  - apply parv_inv_u_r, Hp.
  - destruct (parv_inv_pair_r Hp) as [w1 [w2 [ -> [ h1 h2 ] ] ] ].
    rewrite (IHground1 _ h1), (IHground2 _ h2). reflexivity.
  - destruct (parv_inv_inj_r Hp) as [w [ -> h ] ]. rewrite (IHground _ h). reflexivity.
Qed.

Lemma par_fwd_ret n (t s: comp n) v : par t s -> star step t (ret v) -> ground v -> star step s (ret v).
Proof.
  intros H Ht Hg. destruct (par_fwd_star H Ht) as [s1 [Hs1 Hp] ].
  destruct (par_inv_ret Hp) as [v' [ -> Hv ] ]. rewrite (ground_parv Hg Hv) in Hs1. exact Hs1.
Qed.



Definition whnf {n} (X: comp n) : Prop :=
  match X with lambda _ => True | ret _ => True | tuple _ _ => True | _ => False end.

Definition whr {n} (Y X: comp n) : Prop :=
  match Y with
  | lambda e => match X with lambda d => par e d | _ => False end
  | ret y => match X with ret x => parv y x | _ => False end
  | tuple a b => match X with tuple a' b' => par a a' /\ par b b' | _ => False end
  | _ => False
  end.

Lemma step_beta n m (sigma: fin n -> value m) (c: comp (S n)) w :
  step (app (lambda (subst_comp (upv sigma) c)) w) (subst_comp (scons w sigma) c).
Proof. apply stepPrimitive, pstepApp. apply subst_cons_b. Qed.

Lemma step_letin_ret n m (sigma: fin n -> value m) (c: comp (S n)) w :
  step (letin (ret w) (subst_comp (upv sigma) c)) (subst_comp (scons w sigma) c).
Proof. apply stepPrimitive, pstepLetin. apply subst_cons_b. Qed.

Lemma step_caseS n m (sigma: fin n -> value m) b (c1 c2: comp (S n)) w :
  step (caseS (inj b w) (subst_comp (upv sigma) c1) (subst_comp (upv sigma) c2))
       (subst_comp (scons w sigma) (if b then c1 else c2)).
Proof.
  apply stepPrimitive. destruct b; apply pstepCaseS; apply subst_cons_b.
Qed.

Lemma step_caseP n m (sigma: fin n -> value m) (c: comp (S (S n))) w1 w2 :
  step (caseP (pair w1 w2) (subst_comp (upv (upv sigma)) c))
       (subst_comp (scons w2 (scons w1 sigma)) c).
Proof. apply stepPrimitive, pstepCaseP. apply subst_cons_d. Qed.

Lemma parv_inv_thunk_r n (v: value n) c : parv v (thunk c) -> exists c0, v = thunk c0 /\ par c0 c.
Proof. intros H. inv H. eauto. Qed.

Lemma psubst_cons1 n m (sigma sigma': fin n -> value m) v v' : psubst sigma sigma' -> parv v v' ->
  psubst (scons v sigma) (scons v' sigma').
Proof. apply psubst_cons. Qed.

Ltac hnf_destr Y W :=
  destruct Y; simpl in W; try contradiction.

Lemma par_hnf n (c c': comp n) : par c c' -> forall m (sigma sigma': fin n -> value m), psubst sigma sigma' ->
  whnf (subst_comp sigma' c') -> exists Y, star step (subst_comp sigma c) Y /\ whr Y (subst_comp sigma' c').
Proof.
  induction 1; intros m sigma sigma' Hs Hw; simpl in Hw; try contradiction.
  - destruct (IHpar _ _ _ Hs Hw) as [Y [S1 W1] ]. exists Y. split; [ | exact W1 ].
    simpl. eapply starStep; [ apply stepPrimitive, pstepForce | exact S1 ].
  - exists (lambda (subst_comp (upv sigma) c)). split; [ constructor | ].
    simpl. apply par_subst; [ assumption | apply psubst_up; assumption ].
  - rewrite subst_cons_a in Hw.
    destruct (IHpar _ _ _ (psubst_cons Hs (parv_subst H0 Hs)) Hw) as [Y [S1 W1] ].
    exists Y. split; [ | rewrite subst_cons_a; exact W1 ].
    simpl. eapply starStep; [ apply step_beta | exact S1 ].
  - exists (tuple (subst_comp sigma c1) (subst_comp sigma c2)). split; [ constructor | ].
    simpl. split; apply par_subst; assumption.
  - exists (ret (subst_value sigma v)). split; [ constructor | ].
    simpl. apply parv_subst; assumption.
  - rewrite subst_cons_a in Hw.
    destruct (IHpar _ _ _ (psubst_cons Hs (parv_subst H0 Hs)) Hw) as [Y [S1 W1] ].
    exists Y. split; [ | rewrite subst_cons_a; exact W1 ].
    simpl. eapply starStep; [ apply step_letin_ret | exact S1 ].
  - destruct b; simpl in Hw.
    + destruct (IHpar1 _ _ _ Hs Hw) as [Y [S1 W1] ]. exists Y. split; [ | exact W1 ].
      simpl. eapply starStep; [ apply stepPrimitive, (pstepProj true); reflexivity | exact S1 ].
    + destruct (IHpar2 _ _ _ Hs Hw) as [Y [S1 W1] ]. exists Y. split; [ | exact W1 ].
      simpl. eapply starStep; [ apply stepPrimitive, (pstepProj false); reflexivity | exact S1 ].
  - rewrite subst_cons_a in Hw. destruct b; simpl in Hw.
    + destruct (IHpar1 _ _ _ (psubst_cons Hs (parv_subst H Hs)) Hw) as [Y [S1 W1] ].
      exists Y. split; [ | rewrite subst_cons_a; exact W1 ].
      simpl. eapply starStep; [ apply (step_caseS sigma true) | exact S1 ].
    + destruct (IHpar2 _ _ _ (psubst_cons Hs (parv_subst H Hs)) Hw) as [Y [S1 W1] ].
      exists Y. split; [ | rewrite subst_cons_a; exact W1 ].
      simpl. eapply starStep; [ apply (step_caseS sigma false) | exact S1 ].
  - rewrite subst_cons_c in Hw.
    destruct (IHpar _ _ _ (psubst_cons (psubst_cons Hs (parv_subst H Hs)) (parv_subst H0 Hs)) Hw) as [Y [S1 W1] ].
    exists Y. split; [ | rewrite subst_cons_c; exact W1 ].
    simpl. eapply starStep; [ apply step_caseP | exact S1 ].
Qed.

Lemma whr_lambda n (Y: comp n) d : whr Y (lambda d) -> exists e, Y = lambda e /\ par e d.
Proof. destruct Y; simpl; try contradiction; intros H; eauto. Qed.
Lemma whr_ret n (Y: comp n) x : whr Y (ret x) -> exists y, Y = ret y /\ parv y x.
Proof. destruct Y; simpl; try contradiction; intros H; eauto. Qed.
Lemma whr_tuple n (Y: comp n) d1 d2 : whr Y (tuple d1 d2) -> exists e1 e2, Y = tuple e1 e2 /\ par e1 d1 /\ par e2 d2.
Proof. destruct Y; simpl; try contradiction; intros [H1 H2]; eauto 6. Qed.

Lemma par_bs n (c c': comp n) : par c c' -> forall m (sigma sigma': fin n -> value m), psubst sigma sigma' ->
  forall s2, step (subst_comp sigma' c') s2 -> exists t3, star step (subst_comp sigma c) t3 /\ par t3 s2.
Proof.
  induction 1; intros m sigma sigma' Hs s2 Hst; simpl in Hst.
  - destruct (inv_cu Hst).
  - destruct (inv_force Hst) as [c0 [E ->] ].
    assert (HV: parv (subst_value sigma v) (thunk c0)) by (rewrite <- E; apply parv_subst; assumption).
    destruct (parv_inv_thunk_r HV) as [c1 [E1 P1] ].
    exists c1. split; [ | exact P1 ].
    simpl. rewrite E1. apply star_one, stepPrimitive, pstepForce.
  - destruct (IHpar _ _ _ Hs _ Hst) as [t3 [S1 P1] ]. exists t3. split; [ | exact P1 ].
    simpl. eapply starStep; [ apply stepPrimitive, pstepForce | exact S1 ].
  - destruct (inv_lambda Hst).
  - destruct (inv_app Hst) as [ [ c'' [ H1 -> ] ] | [d [E ->] ] ].
    + destruct (IHpar _ _ _ Hs _ H1) as [t3 [S1 P1] ]. exists (app t3 (subst_value sigma v)). split.
      * simpl. apply star_app; assumption.
      * apply pApp; [ assumption | apply parv_subst; assumption ].
    + destruct (par_hnf H Hs) as [Y [S1 W1] ]; [ rewrite E; exact I | ].
      rewrite E in W1. destruct (@whr_lambda _ Y _ W1) as [e [-> P1] ].
      exists (e[(subst_value sigma v)..]). split.
      * simpl. eapply star_trans; [ apply star_app; exact S1 | ].
        apply star_one, stepPrimitive, (pstepApp e). reflexivity.
      * apply par_subst1; [ assumption | apply parv_subst; assumption ].
  - rewrite subst_cons_a in Hst.
    destruct (IHpar _ _ _ (psubst_cons Hs (parv_subst H0 Hs)) _ Hst) as [t3 [S1 P1] ].
    exists t3. split; [ | exact P1 ].
    simpl. eapply starStep; [ apply step_beta | exact S1 ].
  - destruct (inv_tuple Hst).
  - destruct (inv_ret Hst).
  - destruct (inv_letin Hst) as [ [ c'' [ H1 -> ] ] | [w [E ->] ] ].
    + destruct (IHpar1 _ _ _ Hs _ H1) as [t3 [S1 P1] ]. exists (letin t3 (subst_comp (upv sigma) c2)). split.
      * simpl. apply star_letin; assumption.
      * apply pLetin; [ assumption | apply par_subst; [ assumption | apply psubst_up; assumption ] ].
    + destruct (par_hnf H Hs) as [Y [S1 W1] ]; [ rewrite E; exact I | ].
      rewrite E in W1. destruct (@whr_ret _ Y _ W1) as [y [-> P1] ].
      exists ((subst_comp (upv sigma) c2)[y..]). split.
      * simpl. eapply star_trans; [ apply star_letin; exact S1 | ].
        apply star_one, stepPrimitive, (pstepLetin (subst_comp (upv sigma) c2)). reflexivity.
      * apply par_subst1; [ apply par_subst; [ assumption | apply psubst_up; assumption ] | assumption ].
  - rewrite subst_cons_a in Hst.
    destruct (IHpar _ _ _ (psubst_cons Hs (parv_subst H0 Hs)) _ Hst) as [t3 [S1 P1] ].
    exists t3. split; [ | exact P1 ].
    simpl. eapply starStep; [ apply step_letin_ret | exact S1 ].
  - destruct (inv_proj Hst) as [ [ c'' [ H1 -> ] ] | [d1 [d2 [E ->] ] ] ].
    + destruct (IHpar _ _ _ Hs _ H1) as [t3 [S1 P1] ]. exists (proj b t3). split.
      * simpl. apply star_proj; assumption.
      * apply pProj; assumption.
    + destruct (par_hnf H Hs) as [Y [S1 W1] ]; [ rewrite E; exact I | ].
      rewrite E in W1. destruct (@whr_tuple _ Y _ _ W1) as [e1 [e2 [-> [P1 P2] ] ] ].
      exists (if b then e1 else e2). split.
      * simpl. eapply star_trans; [ apply star_proj; exact S1 | ].
        apply star_one, stepPrimitive, (pstepProj b e1 e2). reflexivity.
      * destruct b; assumption.
  - destruct b; simpl in Hst.
    + destruct (IHpar1 _ _ _ Hs _ Hst) as [t3 [S1 P1] ]. exists t3. split; [ | exact P1 ].
      simpl. eapply starStep; [ apply stepPrimitive, (pstepProj true); reflexivity | exact S1 ].
    + destruct (IHpar2 _ _ _ Hs _ Hst) as [t3 [S1 P1] ]. exists t3. split; [ | exact P1 ].
      simpl. eapply starStep; [ apply stepPrimitive, (pstepProj false); reflexivity | exact S1 ].
  - destruct (inv_caseZ Hst).
  - destruct (inv_caseS Hst) as [b [w [E ->] ] ].
    assert (HV: parv (subst_value sigma v) (inj b w)) by (rewrite <- E; apply parv_subst; assumption).
    destruct (parv_inv_inj_r HV) as [w0 [E1 P1] ].
    exists ((if b then subst_comp (upv sigma) c1 else subst_comp (upv sigma) c2)[w0..]). split.
    + simpl. rewrite E1. apply star_one, stepPrimitive, (pstepCaseS w0 b). reflexivity.
    + destruct b; apply par_subst1; try assumption; apply par_subst; try assumption; apply psubst_up; assumption.
  - rewrite subst_cons_a in Hst. destruct b; simpl in Hst.
    + destruct (IHpar1 _ _ _ (psubst_cons Hs (parv_subst H Hs)) _ Hst) as [t3 [S1 P1] ].
      exists t3. split; [ | exact P1 ].
      simpl. eapply starStep; [ apply (step_caseS sigma true) | exact S1 ].
    + destruct (IHpar2 _ _ _ (psubst_cons Hs (parv_subst H Hs)) _ Hst) as [t3 [S1 P1] ].
      exists t3. split; [ | exact P1 ].
      simpl. eapply starStep; [ apply (step_caseS sigma false) | exact S1 ].
  - destruct (inv_caseP Hst) as [w1 [w2 [E ->] ] ].
    assert (HV: parv (subst_value sigma v) (pair w1 w2)) by (rewrite <- E; apply parv_subst; assumption).
    destruct (parv_inv_pair_r HV) as [w1' [w2' [E1 [P1 P2] ] ] ].
    exists ((subst_comp (upv (upv sigma)) c)[w2',w1'..]). split.
    + simpl. rewrite E1. apply star_one, stepPrimitive, (pstepCaseP w1' w2'). reflexivity.
    + apply par_subst2; try assumption. apply par_subst; try assumption. apply psubst_up, psubst_up; assumption.
  - rewrite subst_cons_c in Hst.
    destruct (IHpar _ _ _ (psubst_cons (psubst_cons Hs (parv_subst H Hs)) (parv_subst H0 Hs)) _ Hst) as [t3 [S1 P1] ].
    exists t3. split; [ | exact P1 ].
    simpl. eapply starStep; [ apply step_caseP | exact S1 ].
Qed.


Lemma subst_ids_comp n (c: comp n) : subst_comp (@ids value _ n) c = c.
Proof. apply subst_id_comp. intros; reflexivity. Qed.

Lemma par_bs0 n (c c': comp n) : par c c' -> forall s2, step c' s2 -> exists t3, star step c t3 /\ par t3 s2.
Proof.
  intros H s2 Hs. pose proof (par_bs H (psubst_id n)) as G.
  rewrite !subst_ids_comp in G. exact (G s2 Hs).
Qed.

Lemma par_bwd_ret n (t s: comp n) v : par t s -> star step s (ret v) -> ground v -> star step t (ret v).
Proof.
  intros Hp Hs Hg. remember (ret v : comp n) as r eqn:Er. revert t Hp Er.
  induction Hs as [ x | x x' y Hx Hxy IH ]; intros t Hp Er.
  - subst x. destruct (par_hnf Hp (psubst_id n)) as [Y [S1 W1] ]; [ simpl; exact I | ].
    rewrite !subst_ids_comp in S1, W1.
    destruct (@whr_ret _ Y _ W1) as [y [-> P1] ]. rewrite (ground_parv_rev Hg P1) in S1. exact S1.
  - destruct (par_bs0 Hp Hx) as [t3 [S1 P1] ]. eapply star_trans; [ exact S1 | apply IH; assumption ].
Qed.

Definition obs_eq {n} (M N: comp n) := forall (C: cctx false 0 n) v, ground v ->
  (star step (fillc C M) (ret v) <-> star step (fillc C N) (ret v)).

Lemma sstep_obs n (M M': comp n) : sstep M M' -> obs_eq M M'.
Proof.
  intros H C v Hg.
  pose proof (proj1 (sstep_par_mut 0) _ _ (fill_sstep_c C H)) as H1.
  split; intros H2.
  - eapply par_fwd_ret; eassumption.
  - eapply par_bwd_ret; eassumption.
Qed.

Lemma obs_refl n (M: comp n) : obs_eq M M.
Proof. intros C v Hg. tauto. Qed.
Lemma obs_sym n (M N: comp n) : obs_eq M N -> obs_eq N M.
Proof. intros H C v Hg. symmetry. apply H, Hg. Qed.
Lemma obs_trans n (M N P: comp n) : obs_eq M N -> obs_eq N P -> obs_eq M P.
Proof. intros H1 H2 C v Hg. rewrite (H1 C v Hg). apply H2, Hg. Qed.

Lemma equiv_obs n (M N: comp n) : equiv (@sstep n) M N -> obs_eq M N.
Proof.
  unfold equiv. intros H. induction H as [ | x x' y Hx Hxy IH ].
  - apply obs_refl.
  - eapply obs_trans; [ | exact IH ]. destruct Hx.
    + apply sstep_obs; assumption.
    + apply obs_sym, sstep_obs; assumption.
Qed.


Theorem equiv_soundness_CBPV n (Gamma: ctx n) A (M N: CBPVc Gamma A):
  Equiv M N -> M ≃ N.
Proof.
  intros H G C HC v. pose proof (equiv_obs H) as Ho.
  assert (HM: inhabited (null ⊢ fillc C M : F (to_valtype G))) by (apply inhabits; exact (fill_ty_c HC (CBPVc_H M))).
  assert (HN: inhabited (null ⊢ fillc C N : F (to_valtype G))) by (apply inhabits; exact (fill_ty_c HC (CBPVc_H N))).
  split; intros H1.
  - assert (Hg: ground v). { eapply ret_ground; [ exact HM | exact H1 ]. }
    exact (proj1 (Ho C v Hg) H1).
  - assert (Hg: ground v). { eapply ret_ground; [ exact HN | exact H1 ]. }
    exact (proj2 (Ho C v Hg) H1).
Qed.
