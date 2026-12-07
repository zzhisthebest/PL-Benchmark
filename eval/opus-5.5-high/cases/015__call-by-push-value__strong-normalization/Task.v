Require Import CBPV.SyntacticTyping CBPV.AbstractReductionSystems CBPV.StrongReduction.

Set Implicit Arguments.

Require Import Logic List.

Require Import Classes.Morphisms.

Import List Notations.

Require Import Coq.Logic.FunctionalExtensionality.

Import CommaNotation.

(** * Substitution infrastructure *)

Scheme value_ind_mut := Induction for value Sort Prop
  with comp_ind_mut := Induction for comp Sort Prop.
Combined Scheme value_comp_ind from value_ind_mut, comp_ind_mut.

Ltac fext := apply functional_extensionality_dep.

Lemma up_ren_comp m n k (xi: ren m n) (zeta: ren n k) :
  funcomp (upRen_value_value zeta) (upRen_value_value xi) = upRen_value_value (funcomp zeta xi).
Proof. fext. intros [i|]; reflexivity. Qed.

Ltac solve_mut L :=
  apply value_comp_ind; intros; simpl; f_equal;
  try reflexivity;
  match goal with H: forall _, _ |- _ => rewrite H; rewrite ?L, ?L; reflexivity end.

Lemma compRenRen : forall m,
  (forall (s: value m) n k (xi: ren m n) (zeta: ren n k),
      ren_value zeta (ren_value xi s) = ren_value (funcomp zeta xi) s) /\
  (forall (s: comp m) n k (xi: ren m n) (zeta: ren n k),
      ren_comp zeta (ren_comp xi s) = ren_comp (funcomp zeta xi) s).
Proof. solve_mut up_ren_comp. Qed.

Lemma up_ren_subst m n k (xi: ren m n) (tau: fin n -> value k) :
  funcomp (up_value_value tau) (upRen_value_value xi) = up_value_value (funcomp tau xi).
Proof. fext. intros [i|]; reflexivity. Qed.

Lemma compRenSubst : forall m,
  (forall (s: value m) n k (xi: ren m n) (tau: fin n -> value k),
      subst_value tau (ren_value xi s) = subst_value (funcomp tau xi) s) /\
  (forall (s: comp m) n k (xi: ren m n) (tau: fin n -> value k),
      subst_comp tau (ren_comp xi s) = subst_comp (funcomp tau xi) s).
Proof. solve_mut up_ren_subst. Qed.

Lemma up_subst_ren m n k (sigma: fin m -> value n) (zeta: ren n k) :
  funcomp (ren_value (upRen_value_value zeta)) (up_value_value sigma)
  = up_value_value (funcomp (ren_value zeta) sigma).
Proof.
  fext. intros [i|]; [|reflexivity]. cbn.
  unfold funcomp. rewrite !(proj1 (compRenRen _)). reflexivity.
Qed.

Lemma compSubstRen : forall m,
  (forall (s: value m) n k (sigma: fin m -> value n) (zeta: ren n k),
      ren_value zeta (subst_value sigma s) = subst_value (funcomp (ren_value zeta) sigma) s) /\
  (forall (s: comp m) n k (sigma: fin m -> value n) (zeta: ren n k),
      ren_comp zeta (subst_comp sigma s) = subst_comp (funcomp (ren_value zeta) sigma) s).
Proof. solve_mut up_subst_ren. Qed.

Lemma up_subst_subst m n k (sigma: fin m -> value n) (tau: fin n -> value k) :
  funcomp (subst_value (up_value_value tau)) (up_value_value sigma)
  = up_value_value (funcomp (subst_value tau) sigma).
Proof.
  fext. intros [i|]; [|reflexivity]. cbn.
  unfold funcomp. rewrite (proj1 (compRenSubst _)), (proj1 (compSubstRen _)). reflexivity.
Qed.

Lemma compSubstSubst : forall m,
  (forall (s: value m) n k (sigma: fin m -> value n) (tau: fin n -> value k),
      subst_value tau (subst_value sigma s) = subst_value (funcomp (subst_value tau) sigma) s) /\
  (forall (s: comp m) n k (sigma: fin m -> value n) (tau: fin n -> value k),
      subst_comp tau (subst_comp sigma s) = subst_comp (funcomp (subst_value tau) sigma) s).
Proof. solve_mut up_subst_subst. Qed.

Lemma up_id m : up_value_value (@var_value m) = @var_value (S m).
Proof. fext. intros [i|]; reflexivity. Qed.

Lemma substId : forall m,
  (forall (s: value m), subst_value (@var_value m) s = s) /\
  (forall (s: comp m), subst_comp (@var_value m) s = s).
Proof.
  apply value_comp_ind; intros; simpl; rewrite ?up_id, ?up_id; f_equal; auto.
Qed.

Lemma subst_comp_comp m n k (sigma: fin m -> value n) (tau: fin n -> value k) s :
  subst_comp tau (subst_comp sigma s) = subst_comp (funcomp (subst_value tau) sigma) s.
Proof. apply (proj2 (compSubstSubst _)). Qed.

Lemma up_scons m n k (sigma: fin m -> value n) (w: value k) (tau: fin n -> value k) :
  funcomp (subst_value (scons w tau)) (up_value_value sigma) = scons w (funcomp (subst_value tau) sigma).
Proof.
  fext. intros [i|]; [|reflexivity]. cbn. unfold funcomp.
  rewrite (proj1 (compRenSubst _)). reflexivity.
Qed.

Lemma scons_subst m n (w: value m) (tau: fin m -> value n) :
  funcomp (subst_value tau) (scons w (@var_value m)) = scons (subst_value tau w) tau.
Proof. fext. intros [i|]; reflexivity. Qed.

Lemma subst_id_r m n (sigma: fin m -> value n) :
  funcomp (subst_value (@var_value n)) sigma = sigma.
Proof. fext. intros i. unfold funcomp. apply (proj1 (substId _)). Qed.

(* c[up sigma][w..] = c[w .: sigma] *)
Lemma subst_up_beta m n (sigma: fin m -> value n) (c: comp (S m)) w :
  subst_comp (scons w (@var_value n)) (subst_comp (up_value_value sigma) c)
  = subst_comp (scons w sigma) c.
Proof. rewrite subst_comp_comp, up_scons, subst_id_r. reflexivity. Qed.

Lemma subst_up_up_beta m n (sigma: fin m -> value n) (c: comp (S (S m))) w1 w2 :
  subst_comp (scons w2 (scons w1 (@var_value n))) (subst_comp (up_value_value (up_value_value sigma)) c)
  = subst_comp (scons w2 (scons w1 sigma)) c.
Proof. rewrite subst_comp_comp, up_scons, up_scons, subst_id_r. reflexivity. Qed.

(* c[v..][sigma] = c[up sigma][v[sigma]..] *)
Lemma subst_beta_comm m n (sigma: fin m -> value n) (c: comp (S m)) v :
  subst_comp sigma (subst_comp (scons v (@var_value m)) c)
  = subst_comp (scons (subst_value sigma v) (@var_value n)) (subst_comp (up_value_value sigma) c).
Proof.
  rewrite subst_up_beta, subst_comp_comp, scons_subst. reflexivity.
Qed.

Lemma subst_beta2_comm m n (sigma: fin m -> value n) (c: comp (S (S m))) v1 v2 :
  subst_comp sigma (subst_comp (scons v2 (scons v1 (@var_value m))) c)
  = subst_comp (scons (subst_value sigma v2) (scons (subst_value sigma v1) (@var_value n)))
      (subst_comp (up_value_value (up_value_value sigma)) c).
Proof.
  rewrite subst_up_up_beta, subst_comp_comp. f_equal.
  fext. intros [ [i|] |]; reflexivity.
Qed.

(** * Reduction lemmas *)

Ltac unfold_subst := unfold subst1, Subst_comp, ids, VarInstance_value in *.

Lemma pstep_subst m n (sigma: fin m -> value n) (c c': comp m) :
  c ≽ c' -> subst_comp sigma c ≽ subst_comp sigma c'.
Proof.
  intros H. inversion H; subst; unfold_subst; simpl.
  - constructor.
  - constructor. unfold_subst. symmetry. apply subst_beta_comm.
  - constructor. destruct b; reflexivity.
  - constructor. unfold_subst. symmetry. apply subst_beta_comm.
  - constructor. unfold_subst. destruct b; symmetry; apply subst_beta_comm.
  - constructor. unfold_subst. symmetry. apply subst_beta2_comm.
Qed.

Scheme sstep_mut := Minimality for sstep Sort Prop
  with sstep_value_mut := Minimality for sstep_value Sort Prop.
Combined Scheme sstep_both from sstep_mut, sstep_value_mut.

Lemma sstep_subst_both : forall m,
  (forall (c c': comp m), c ↪ c' -> forall n (sigma: fin m -> value n), subst_comp sigma c ↪ subst_comp sigma c') /\
  (forall (v v': value m), v ↪ᵥ v' -> forall n (sigma: fin m -> value n), subst_value sigma v ↪ᵥ subst_value sigma v').
Proof.
  apply sstep_both; intros; simpl; try (constructor; auto; fail).
  apply sstepPrimitive. apply pstep_subst. assumption.
Qed.

Lemma sstep_subst m n (sigma: fin m -> value n) (c c': comp m) :
  c ↪ c' -> subst_comp sigma c ↪ subst_comp sigma c'.
Proof. intros H. apply (proj1 (sstep_subst_both _) _ _ H). Qed.

Inductive star {X} (R: X -> X -> Prop) : X -> X -> Prop :=
| starR x : star R x x
| starS x y z : R x y -> star R y z -> star R x z.

Lemma star_trans X (R: X -> X -> Prop) x y z : star R x y -> star R y z -> star R x z.
Proof. induction 1; eauto using star. Qed.

Lemma star_map X Y (R: X -> X -> Prop) (S: Y -> Y -> Prop) (f: X -> Y) :
  (forall x y, R x y -> S (f x) (f y)) -> forall x y, star R x y -> star S (f x) (f y).
Proof. intros Hf x y H. induction H; eauto using star. Qed.

Lemma sstar_subst m n (sigma: fin m -> value n) (c c': comp m) :
  star sstep c c' -> star sstep (subst_comp sigma c) (subst_comp sigma c').
Proof. apply star_map. intros. apply sstep_subst; auto. Qed.

Lemma SN_step X (R: X -> X -> Prop) x y : SN R x -> R x y -> SN R y.
Proof. intros [x' H] Hr. auto. Qed.

Lemma SN_star X (R: X -> X -> Prop) x y : SN R x -> star R x y -> SN R y.
Proof. intros H Hs. induction Hs; eauto using SN_step. Qed.

Lemma SN_back X Y (R: X -> X -> Prop) (S: Y -> Y -> Prop) (f: X -> Y) :
  (forall x y, R x y -> S (f x) (f y)) -> forall x, SN S (f x) -> SN R x.
Proof.
  intros Hf x H. remember (f x) as y eqn:Hy. revert x Hy.
  induction H as [y _ IH]. intros x ->. constructor. intros x' Hx. eapply IH; eauto.
Qed.

Lemma SN_map X Y (R: X -> X -> Prop) (S: Y -> Y -> Prop) (f: X -> Y) :
  (forall x y, S (f x) y -> exists x', y = f x' /\ R x x') -> forall x, SN R x -> SN S (f x).
Proof.
  intros Hf x H. induction H as [x _ IH]. constructor. intros y Hy.
  destruct (Hf _ _ Hy) as (x' & -> & Hx'). auto.
Qed.

Lemma star_inv_map X Y (R: X -> X -> Prop) (S: Y -> Y -> Prop) (f: X -> Y) :
  (forall x y, S (f x) y -> exists x', y = f x' /\ R x x') ->
  forall x y, star S (f x) y -> exists x', y = f x' /\ star R x x'.
Proof.
  intros Hf x y H. remember (f x) as z eqn:Hz. revert x Hz.
  induction H as [z|z1 z2 z3 H12 H23 IH]; intros x ->.
  - eauto using star.
  - destruct (Hf _ _ H12) as (x' & -> & Hx').
    destruct (IH x' eq_refl) as (x'' & -> & Hx''). eauto using star.
Qed.

Lemma star_normal X (R: X -> X -> Prop) x y : (forall z, ~ R x z) -> star R x y -> x = y.
Proof. intros Hn H. destruct H; [reflexivity| exfalso; eapply Hn; eauto]. Qed.

(** * Inversion of steps *)

Lemma pstep_lambda n (c: comp (S n)) d : ~ (lambda c ≽ d).
Proof. intros H. inversion H. Qed.

Lemma sstep_lambda_inv n (c: comp (S n)) d :
  lambda c ↪ d -> exists c', d = lambda c' /\ c ↪ c'.
Proof. intros H. inversion H; subst; eauto. inversion H0. Qed.

Lemma sstep_tuple_inv n (c1 c2: comp n) d :
  tuple c1 c2 ↪ d -> (exists c1', d = tuple c1' c2 /\ c1 ↪ c1') \/ (exists c2', d = tuple c1 c2' /\ c2 ↪ c2').
Proof. intros H. inversion H; subst; eauto. inversion H0. Qed.

Lemma sstep_ret_inv n (v: value n) d :
  ret v ↪ d -> exists v', d = ret v' /\ v ↪ᵥ v'.
Proof. intros H. inversion H; subst; eauto. inversion H0. Qed.

Lemma sstep_cu_inv n (d: comp n) : ~ (cu ↪ d).
Proof. intros H. inversion H; subst. inversion H0. Qed.

Lemma sstep_thunk_inv n (c: comp n) w :
  thunk c ↪ᵥ w -> exists c', w = thunk c' /\ c ↪ c'.
Proof. intros H. inversion H; subst; eauto. Qed.

Lemma sstep_inj_inv n b (v: value n) w :
  inj b v ↪ᵥ w -> exists v', w = inj b v' /\ v ↪ᵥ v'.
Proof. intros H. inversion H; subst; eauto. Qed.

Lemma sstep_pair_inv n (v1 v2: value n) w :
  pair v1 v2 ↪ᵥ w -> (exists v1', w = pair v1' v2 /\ v1 ↪ᵥ v1') \/ (exists v2', w = pair v1 v2' /\ v2 ↪ᵥ v2').
Proof. intros H. inversion H; subst; eauto. Qed.

Lemma sstep_u_inv n (w: value n) : ~ (u ↪ᵥ w).
Proof. intros H. inversion H. Qed.

Lemma sstep_var_inv n (i: fin n) (w: value n) : ~ (var_value i ↪ᵥ w).
Proof. intros H. inversion H. Qed.

Lemma star_lambda_inv n (c: comp (S n)) d :
  star sstep (lambda c) d -> exists c', d = lambda c' /\ star sstep c c'.
Proof. apply star_inv_map. apply sstep_lambda_inv. Qed.

Lemma star_ret_inv n (v: value n) d :
  star sstep (ret v) d -> exists v', d = ret v' /\ star sstep_value v v'.
Proof. apply star_inv_map. apply sstep_ret_inv. Qed.

Lemma star_thunk_inv n (c: comp n) w :
  star sstep_value (thunk c) w -> exists c', w = thunk c' /\ star sstep c c'.
Proof. apply star_inv_map. apply sstep_thunk_inv. Qed.

Lemma star_inj_inv n b (v: value n) w :
  star sstep_value (inj b v) w -> exists v', w = inj b v' /\ star sstep_value v v'.
Proof. apply star_inv_map. apply sstep_inj_inv. Qed.

Lemma star_tuple_inv n (c1 c2: comp n) d :
  star sstep (tuple c1 c2) d -> exists c1' c2', d = tuple c1' c2' /\ star sstep c1 c1' /\ star sstep c2 c2'.
Proof.
  intros H. remember (tuple c1 c2) as x eqn:Hx. revert c1 c2 Hx.
  induction H as [x|x y z Hxy Hyz IH]; intros c1 c2 ->.
  - eauto 10 using star.
  - destruct (sstep_tuple_inv Hxy) as [(c1' & -> & H1)|(c2' & -> & H2)].
    + destruct (IH _ _ eq_refl) as (d1 & d2 & -> & ? & ?). eauto 10 using star.
    + destruct (IH _ _ eq_refl) as (d1 & d2 & -> & ? & ?). eauto 10 using star.
Qed.

Lemma star_pair_inv n (v1 v2: value n) w :
  star sstep_value (pair v1 v2) w -> exists w1 w2, w = pair w1 w2 /\ star sstep_value v1 w1 /\ star sstep_value v2 w2.
Proof.
  intros H. remember (pair v1 v2) as x eqn:Hx. revert v1 v2 Hx.
  induction H as [x|x y z Hxy Hyz IH]; intros v1 v2 ->.
  - eauto 10 using star.
  - destruct (sstep_pair_inv Hxy) as [(c1' & -> & H1)|(c2' & -> & H2)].
    + destruct (IH _ _ eq_refl) as (d1 & d2 & -> & ? & ?). eauto 10 using star.
    + destruct (IH _ _ eq_refl) as (d1 & d2 & -> & ? & ?). eauto 10 using star.
Qed.

(** * SN of introduction forms *)

Lemma SN_lambda n (c: comp (S n)) : SN sstep c -> SN sstep (lambda c).
Proof. apply SN_map. apply sstep_lambda_inv. Qed.

Lemma SN_ret n (v: value n) : SN sstep_value v -> SN sstep (ret v).
Proof. apply SN_map. apply sstep_ret_inv. Qed.

Lemma SN_thunk n (c: comp n) : SN sstep c -> SN sstep_value (thunk c).
Proof. apply SN_map. apply sstep_thunk_inv. Qed.

Lemma SN_inj n b (v: value n) : SN sstep_value v -> SN sstep_value (inj b v).
Proof. apply SN_map. apply sstep_inj_inv. Qed.

Lemma SN_tuple n (c1 c2: comp n) : SN sstep c1 -> SN sstep c2 -> SN sstep (tuple c1 c2).
Proof.
  intros H1. revert c2. induction H1 as [c1 _ IH1]. intros c2 H2.
  induction H2 as [c2 H2 IH2]. constructor. intros d Hd.
  destruct (sstep_tuple_inv Hd) as [(c1' & -> & H)|(c2' & -> & H)]; auto.
  apply IH1; auto. constructor; auto.
Qed.

Lemma SN_pair n (v1 v2: value n) : SN sstep_value v1 -> SN sstep_value v2 -> SN sstep_value (pair v1 v2).
Proof.
  intros H1. revert v2. induction H1 as [v1 _ IH1]. intros v2 H2.
  induction H2 as [v2 H2 IH2]. constructor. intros d Hd.
  destruct (sstep_pair_inv Hd) as [(c1' & -> & H)|(c2' & -> & H)]; auto.
  apply IH1; auto. constructor; auto.
Qed.

Lemma SN_subst m n (sigma: fin m -> value n) (c: comp m) :
  SN sstep (subst_comp sigma c) -> SN sstep c.
Proof. apply SN_back. intros. apply sstep_subst. auto. Qed.

(** * Logical relation *)

Fixpoint V (A: valtype) {n} (v: value n) {struct A} : Prop :=
  match A with
  | zero => SN sstep_value v
  | one => SN sstep_value v
  | U B => SN sstep_value v /\ forall c, star sstep_value v (thunk c) -> C B c
  | Sigma A1 A2 => SN sstep_value v /\
      forall b w, star sstep_value v (inj b w) -> if b then V A1 w else V A2 w
  | cross A1 A2 => SN sstep_value v /\
      forall w1 w2, star sstep_value v (pair w1 w2) -> V A1 w1 /\ V A2 w2
  end
with C (B: comptype) {n} (c: comp n) {struct B} : Prop :=
  match B with
  | cone => SN sstep c
  | F A => SN sstep c /\ forall v, star sstep c (ret v) -> V A v
  | Pi B1 B2 => SN sstep c /\ forall c1 c2, star sstep c (tuple c1 c2) -> C B1 c1 /\ C B2 c2
  | arrow A B => SN sstep c /\
      forall c', star sstep c (lambda c') -> forall w, V A w -> C B (subst_comp (scons w (@var_value n)) c')
  end.

Lemma V_SN A n (v: value n) : V A v -> SN sstep_value v.
Proof. destruct A; simpl; tauto. Qed.

Lemma C_SN B n (c: comp n) : C B c -> SN sstep c.
Proof. destruct B; simpl; tauto. Qed.

Lemma V_star A n (v v': value n) : V A v -> star sstep_value v v' -> V A v'.
Proof.
  intros H Hs. destruct A; simpl in *;
    repeat match goal with H: _ /\ _ |- _ => destruct H end;
    try refine (conj _ _); eauto using SN_star, star_trans.
  intros b w Hw. apply H0. eapply star_trans; eauto.
Qed.

Lemma C_star B n (c c': comp n) : C B c -> star sstep c c' -> C B c'.
Proof.
  intros H Hs. destruct B; simpl in *;
    repeat match goal with H: _ /\ _ |- _ => destruct H end;
    try refine (conj _ _); eauto using SN_star, star_trans.
Qed.

Lemma C_step B n (c c': comp n) : C B c -> c ↪ c' -> C B c'.
Proof. intros. eapply C_star; eauto using star. Qed.

Lemma V_step A n (v v': value n) : V A v -> v ↪ᵥ v' -> V A v'.
Proof. intros. eapply V_star; eauto using star. Qed.

Definition neutral {n} (c: comp n) : Prop :=
  match c with lambda _ | tuple _ _ | ret _ => False | _ => True end.

Lemma C_neutral B n (c: comp n) :
  neutral c -> (forall c', c ↪ c' -> C B c') -> C B c.
Proof.
  intros Hn H.
  assert (Hsn: SN sstep c) by (constructor; intros; eapply C_SN; eauto).
  destruct B; simpl; try refine (conj _ _); auto; intros;
    match goal with Hs: star _ _ _ |- _ => inversion Hs; subst end;
    try contradiction;
    match goal with Hs: _ ↪ ?y |- _ => specialize (H _ Hs); simpl in H; destruct H; eauto end.
Qed.

Lemma V_normal A n (v: value n) :
  (forall w, ~ v ↪ᵥ w) -> match v with thunk _ | inj _ _ | pair _ _ => False | _ => True end -> V A v.
Proof.
  intros Hn Hv.
  assert (Hsn: SN sstep_value v) by (constructor; intros w Hw; exfalso; eapply Hn; eauto).
  destruct A; simpl; try refine (conj _ _); auto; intros;
    match goal with Hs: star _ _ _ |- _ => apply star_normal in Hs; auto; subst end; contradiction.
Qed.

Lemma V_u A n : V A (@u n).
Proof. apply V_normal; [apply sstep_u_inv | exact I]. Qed.

Lemma V_var A n (i: fin n) : V A (var_value i).
Proof. apply V_normal; [apply sstep_var_inv | exact I]. Qed.

(** * Compatibility lemmas *)

Lemma C_subst_step B m n (sigma: fin m -> value n) (c c': comp m) :
  C B (subst_comp sigma c) -> c ↪ c' -> C B (subst_comp sigma c').
Proof. intros H Hs. eapply C_step; eauto. apply sstep_subst. auto. Qed.

Lemma C_lambda A B n (c: comp (S n)) :
  (forall w, V A w -> C B (subst_comp (scons w (@var_value n)) c)) -> C (arrow A B) (lambda c).
Proof.
  intros H. simpl. split.
  - apply SN_lambda. eapply SN_subst. eapply C_SN. apply (H u). apply V_u.
  - intros c' Hs w Hw. apply star_lambda_inv in Hs as (c'' & Heq & Hs).
    injection Heq as ->. eapply C_star; [apply H; eauto|]. apply sstar_subst. auto.
Qed.

Lemma C_tuple B1 B2 n (c1 c2: comp n) : C B1 c1 -> C B2 c2 -> C (Pi B1 B2) (tuple c1 c2).
Proof.
  intros H1 H2. simpl. split.
  - apply SN_tuple; eapply C_SN; eauto.
  - intros d1 d2 Hs. apply star_tuple_inv in Hs as (e1 & e2 & Heq & Hs1 & Hs2).
    injection Heq as -> ->. split; eapply C_star; eauto.
Qed.

Lemma C_ret A n (v: value n) : V A v -> C (F A) (ret v).
Proof.
  intros H. simpl. split.
  - apply SN_ret. eapply V_SN; eauto.
  - intros w Hs. apply star_ret_inv in Hs as (w' & Heq & Hs). injection Heq as ->.
    eapply V_star; eauto.
Qed.

Lemma C_cu n : C cone (@cu n).
Proof. simpl. constructor. intros d Hd. exfalso. eapply sstep_cu_inv; eauto. Qed.

Lemma V_thunk B n (c: comp n) : C B c -> V (U B) (thunk c).
Proof.
  intros H. simpl. split.
  - apply SN_thunk. eapply C_SN; eauto.
  - intros c' Hs. apply star_thunk_inv in Hs as (c'' & Heq & Hs). injection Heq as ->.
    eapply C_star; eauto.
Qed.

Lemma V_inj A1 A2 (b: bool) n (v: value n) : V (if b then A1 else A2) v -> V (Sigma A1 A2) (inj b v).
Proof.
  intros H. simpl. split.
  - apply SN_inj. eapply V_SN; eauto.
  - intros b' w Hs. apply star_inj_inv in Hs as (w' & Heq & Hs). injection Heq; intros; subst.
    destruct b; eapply V_star; eauto.
Qed.

Lemma V_pair A1 A2 n (v1 v2: value n) : V A1 v1 -> V A2 v2 -> V (cross A1 A2) (pair v1 v2).
Proof.
  intros H1 H2. simpl. split.
  - apply SN_pair; eapply V_SN; eauto.
  - intros w1 w2 Hs. apply star_pair_inv in Hs as (e1 & e2 & Heq & Hs1 & Hs2).
    injection Heq as -> ->. split; eapply V_star; eauto.
Qed.

Lemma C_app A B n (c: comp n) (v: value n) : C (arrow A B) c -> V A v -> C B (Syntax.app c v).
Proof.
  intros Hc Hv. assert (Hsc := @C_SN _ _ _ Hc). assert (Hsv := @V_SN _ _ _ Hv).
  revert v Hc Hv Hsv. induction Hsc as [c _ IHc]. intros v Hc Hv Hsv.
  induction Hsv as [v _ IHv].
  apply C_neutral; [exact I|]. intros d Hd. inversion Hd; subst.
  - apply IHc; eauto using C_step, V_SN.
  - apply IHv; eauto using V_step.
  - match goal with H: pstep _ _ |- _ => inversion H; subst end.
    destruct Hc as [_ Hc]. unfold_subst. apply Hc; [apply starR | auto].
Qed.

Lemma C_force B n (v: value n) : V (U B) v -> C B (force v).
Proof.
  intros Hv. assert (Hsv := @V_SN _ _ _ Hv). induction Hsv as [v _ IHv].
  apply C_neutral; [exact I|]. intros d Hd. inversion Hd; subst.
  - apply IHv; eauto using V_step.
  - match goal with H: pstep _ _ |- _ => inversion H; subst end.
    destruct Hv as [_ Hv]. apply Hv. apply starR.
Qed.

Lemma C_letin A B n (c1: comp n) (c2: comp (S n)) :
  C (F A) c1 -> (forall w, V A w -> C B (subst_comp (scons w (@var_value n)) c2)) -> C B (letin c1 c2).
Proof.
  intros H1 H2. assert (Hs1 := @C_SN _ _ _ H1).
  assert (Hs2: SN sstep c2) by (eapply SN_subst, C_SN, (H2 u), V_u).
  revert c2 H1 H2 Hs2. induction Hs1 as [c1 _ IH1]. intros c2 H1 H2 Hs2.
  induction Hs2 as [c2 Hs2 IH2].
  apply C_neutral; [exact I|]. intros d Hd. inversion Hd; subst.
  - apply IH1; eauto using C_step. constructor; auto.
  - apply IH2; auto. intros w Hw. apply C_subst_step with (c := c2); auto.
  - match goal with H: pstep _ _ |- _ => inversion H; subst end.
    destruct H1 as [_ H1]. unfold_subst. apply H2. apply H1. apply starR.
Qed.

Lemma C_proj B1 B2 (b: bool) n (c: comp n) : C (Pi B1 B2) c -> C (if b then B1 else B2) (proj b c).
Proof.
  intros Hc. assert (Hsc := @C_SN _ _ _ Hc). induction Hsc as [c _ IHc].
  apply C_neutral; [exact I|]. intros d Hd. inversion Hd; subst.
  - apply IHc; eauto using C_step.
  - match goal with H: pstep _ _ |- _ => inversion H; subst end.
    destruct Hc as [_ Hc]. destruct (Hc _ _ (starR _ _)). destruct b; auto.
Qed.

Lemma C_caseZ B n (v: value n) : V zero v -> C B (caseZ v).
Proof.
  intros Hv. assert (Hsv := @V_SN _ _ _ Hv). induction Hsv as [v _ IHv].
  apply C_neutral; [exact I|]. intros d Hd. inversion Hd; subst.
  - apply IHv; eauto using V_step.
  - match goal with H: pstep _ _ |- _ => inversion H; subst end.
Qed.

Lemma C_caseS A1 A2 B n (v: value n) (c1 c2: comp (S n)) :
  V (Sigma A1 A2) v ->
  (forall w, V A1 w -> C B (subst_comp (scons w (@var_value n)) c1)) ->
  (forall w, V A2 w -> C B (subst_comp (scons w (@var_value n)) c2)) ->
  C B (caseS v c1 c2).
Proof.
  intros Hv H1 H2. assert (Hsv := @V_SN _ _ _ Hv).
  assert (Hs1: SN sstep c1) by (eapply SN_subst, C_SN, (H1 u), V_u).
  assert (Hs2: SN sstep c2) by (eapply SN_subst, C_SN, (H2 u), V_u).
  revert c1 c2 Hv H1 H2 Hs1 Hs2. induction Hsv as [v Hsv IHv]. intros c1 c2 Hv H1 H2 Hs1 Hs2.
  revert c2 H2 Hs2. induction Hs1 as [c1 Hs1 IH1]. intros c2 H2 Hs2.
  induction Hs2 as [c2 Hs2 IH2].
  apply C_neutral; [exact I|]. intros d Hd. inversion Hd; subst.
  - apply IHv; eauto using V_step. constructor; auto. constructor; auto.
  - apply IH1; auto. intros w Hw. apply C_subst_step with (c := c1); auto.
    constructor; auto.
  - apply IH2; auto. intros w Hw. apply C_subst_step with (c := c2); auto.
  - match goal with H: pstep _ _ |- _ => inversion H; subst end.
    destruct Hv as [_ Hv]. specialize (Hv _ _ (starR _ _)). unfold_subst.
    destruct b; auto.
Qed.

Lemma C_caseP A1 A2 B n (v: value n) (c: comp (S (S n))) :
  V (cross A1 A2) v ->
  (forall w1 w2, V A1 w1 -> V A2 w2 -> C B (subst_comp (scons w2 (scons w1 (@var_value n))) c)) ->
  C B (caseP v c).
Proof.
  intros Hv H. assert (Hsv := @V_SN _ _ _ Hv).
  assert (Hs: SN sstep c) by (eapply SN_subst, C_SN, (H u u); apply V_u).
  revert c Hv H Hs. induction Hsv as [v Hsv IHv]. intros c Hv H Hs.
  induction Hs as [c Hs IH].
  apply C_neutral; [exact I|]. intros d Hd. inversion Hd; subst.
  - apply IHv; eauto using V_step. constructor; auto.
  - apply IH; auto. intros w1 w2 Hw1 Hw2. apply C_subst_step with (c := c); auto.
  - match goal with H: pstep _ _ |- _ => inversion H; subst end.
    destruct Hv as [_ Hv]. destruct (Hv _ _ (starR _ _)). unfold_subst. auto.
Qed.

(** * Fundamental lemma *)

Scheme value_typing_mut := Induction for value_typing Sort Prop
  with computation_typing_mut := Induction for computation_typing Sort Prop.

Definition env_ok {m n} (Gamma: ctx m) (sigma: fin m -> value n) := forall i, V (Gamma i) (sigma i).

Lemma env_ok_scons m n (Gamma: ctx m) (sigma: fin m -> value n) A w :
  env_ok Gamma sigma -> V A w -> env_ok (scons A Gamma) (scons w sigma).
Proof. intros H Hw [i|]; simpl; auto. Qed.

Lemma fundamental_comp m (Gamma: ctx m) c B :
  Gamma ⊢ c : B -> forall n (sigma: fin m -> value n), env_ok Gamma sigma -> C B (subst_comp sigma c).
Proof.
  intros Ht.
  induction Ht using computation_typing_mut with
    (P := fun m Gamma v A _ => forall n (sigma: fin m -> value n), env_ok Gamma sigma -> V A (subst_value sigma v));
    intros n' sigma Hs; cbn [subst_value subst_comp].
  - apply Hs.
  - apply V_u.
  - apply V_pair; auto.
  - apply V_inj; auto.
  - apply V_thunk; auto.
  - apply C_cu.
  - apply C_lambda. intros w Hw. rewrite subst_up_beta. eauto using env_ok_scons.
  - eapply C_letin; eauto. intros w Hw. rewrite subst_up_beta. eauto using env_ok_scons.
  - apply C_ret; auto.
  - eapply C_app; eauto.
  - apply C_tuple; auto.
  - apply C_proj; auto.
  - apply C_force; auto.
  - apply C_caseZ; auto.
  - eapply C_caseS; eauto; intros w Hw; rewrite subst_up_beta;
      eauto using env_ok_scons.
  - eapply C_caseP; eauto. intros w1 w2 Hw1 Hw2. rewrite subst_up_up_beta.
    eauto 7 using env_ok_scons.
Qed.

Theorem strong_normalisation_cbpv n (Gamma: ctx n) P B:
  Gamma ⊢ P : B -> SN sstep P.
Proof.
  intros Ht. rewrite <- (proj2 (substId n) P).
  eapply C_SN. apply (fundamental_comp Ht). intros i. apply V_var.
Qed.

