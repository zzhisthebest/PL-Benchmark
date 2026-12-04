From CBPV Require Import StrongReduction AbstractReductionSystems.
From Stdlib Require Import FunctionalExtensionality.

Set Implicit Arguments.
Import CommaNotation.

(** * Substitution algebra *)

Scheme value_ind' := Induction for value Sort Prop
  with comp_ind' := Induction for comp Sort Prop.
Combined Scheme vc_ind from value_ind', comp_ind'.

Ltac simp := cbn [ren_value ren_comp subst_value subst_comp upRen_value_value].

Lemma up_ren_ren m n k (xi: fin m -> fin n) (zeta: fin n -> fin k) :
  funcomp (up_ren zeta) (up_ren xi) = up_ren (funcomp zeta xi).
Proof. extensionality x. destruct x as [x|]; reflexivity. Qed.

Lemma ren_ren_all : forall m,
  (forall (s: value m) n k (xi: fin m -> fin n) (zeta: fin n -> fin k),
    ren_value zeta (ren_value xi s) = ren_value (funcomp zeta xi) s) /\
  (forall (s: comp m) n k (xi: fin m -> fin n) (zeta: fin n -> fin k),
    ren_comp zeta (ren_comp xi s) = ren_comp (funcomp zeta xi) s).
Proof.
  apply vc_ind; intros; simp; f_equal;
    repeat first [rewrite up_ren_ren | rewrite H | rewrite H0 | rewrite H1]; auto.
Qed.

Lemma ren_ren_value m n k (xi: fin m -> fin n) (zeta: fin n -> fin k) s :
  ren_value zeta (ren_value xi s) = ren_value (funcomp zeta xi) s.
Proof. apply (proj1 (ren_ren_all m)). Qed.

Lemma up_ren_subst m n k (xi: fin m -> fin n) (tau: fin n -> value k) :
  funcomp (up_value_value tau) (up_ren xi) = up_value_value (funcomp tau xi).
Proof. extensionality x. destruct x as [x|]; reflexivity. Qed.

Lemma ren_subst_all : forall m,
  (forall (s: value m) n k (xi: fin m -> fin n) (tau: fin n -> value k),
    subst_value tau (ren_value xi s) = subst_value (funcomp tau xi) s) /\
  (forall (s: comp m) n k (xi: fin m -> fin n) (tau: fin n -> value k),
    subst_comp tau (ren_comp xi s) = subst_comp (funcomp tau xi) s).
Proof.
  apply vc_ind; intros; simp; f_equal;
    repeat first [rewrite up_ren_subst | rewrite H | rewrite H0 | rewrite H1]; auto.
Qed.

Lemma ren_subst_value m n k (xi: fin m -> fin n) (tau: fin n -> value k) s :
  subst_value tau (ren_value xi s) = subst_value (funcomp tau xi) s.
Proof. apply (proj1 (ren_subst_all m)). Qed.

Lemma ren_subst_comp m n k (xi: fin m -> fin n) (tau: fin n -> value k) s :
  subst_comp tau (ren_comp xi s) = subst_comp (funcomp tau xi) s.
Proof. apply (proj2 (ren_subst_all m)). Qed.

Lemma up_subst_ren m n k (sigma: fin m -> value n) (zeta: fin n -> fin k) :
  funcomp (ren_value (up_ren zeta)) (up_value_value sigma)
  = up_value_value (funcomp (ren_value zeta) sigma).
Proof.
  extensionality x. destruct x as [x|]; [|reflexivity].
  unfold funcomp, up_value_value, scons.
  change (ren_value (up_ren zeta) (ren_value shift (sigma x)) = ren_value shift (ren_value zeta (sigma x))).
  rewrite !ren_ren_value. reflexivity.
Qed.

Lemma subst_ren_all : forall m,
  (forall (s: value m) n k (sigma: fin m -> value n) (zeta: fin n -> fin k),
    ren_value zeta (subst_value sigma s) = subst_value (funcomp (ren_value zeta) sigma) s) /\
  (forall (s: comp m) n k (sigma: fin m -> value n) (zeta: fin n -> fin k),
    ren_comp zeta (subst_comp sigma s) = subst_comp (funcomp (ren_value zeta) sigma) s).
Proof.
  apply vc_ind; intros; simp; f_equal;
    repeat first [rewrite up_subst_ren | rewrite H | rewrite H0 | rewrite H1]; auto.
Qed.

Lemma subst_ren_value m n k (sigma: fin m -> value n) (zeta: fin n -> fin k) s :
  ren_value zeta (subst_value sigma s) = subst_value (funcomp (ren_value zeta) sigma) s.
Proof. apply (proj1 (subst_ren_all m)). Qed.

Lemma subst_ren_comp m n k (sigma: fin m -> value n) (zeta: fin n -> fin k) s :
  ren_comp zeta (subst_comp sigma s) = subst_comp (funcomp (ren_value zeta) sigma) s.
Proof. apply (proj2 (subst_ren_all m)). Qed.

Lemma up_subst_subst m n k (sigma: fin m -> value n) (tau: fin n -> value k) :
  funcomp (subst_value (up_value_value tau)) (up_value_value sigma)
  = up_value_value (funcomp (subst_value tau) sigma).
Proof.
  extensionality x. destruct x as [x|]; [|reflexivity].
  change (subst_value (up_value_value tau) (ren_value shift (sigma x))
    = ren_value shift (subst_value tau (sigma x))).
  rewrite subst_ren_value, ren_subst_value. reflexivity.
Qed.

Lemma subst_subst_all : forall m,
  (forall (s: value m) n k (sigma: fin m -> value n) (tau: fin n -> value k),
    subst_value tau (subst_value sigma s) = subst_value (funcomp (subst_value tau) sigma) s) /\
  (forall (s: comp m) n k (sigma: fin m -> value n) (tau: fin n -> value k),
    subst_comp tau (subst_comp sigma s) = subst_comp (funcomp (subst_value tau) sigma) s).
Proof.
  apply vc_ind; intros; simp; f_equal;
    repeat first [rewrite up_subst_subst | rewrite H | rewrite H0 | rewrite H1]; auto.
Qed.

Lemma subst_subst_comp m n k (sigma: fin m -> value n) (tau: fin n -> value k) s :
  subst_comp tau (subst_comp sigma s) = subst_comp (funcomp (subst_value tau) sigma) s.
Proof. apply (proj2 (subst_subst_all m)). Qed.

Lemma up_ids m : up_value_value (fun x : fin m => var_value x) = (fun x => var_value x).
Proof. extensionality x. destruct x as [x|]; reflexivity. Qed.

Lemma subst_id_all : forall m,
  (forall (s: value m), subst_value (fun x => var_value x) s = s) /\
  (forall (s: comp m), subst_comp (fun x => var_value x) s = s).
Proof.
  apply vc_ind; intros; simp; f_equal;
    repeat first [rewrite up_ids | rewrite H | rewrite H0 | rewrite H1]; auto.
Qed.

Lemma subst_id_value m (s: value m) : subst_value (fun x => var_value x) s = s.
Proof. apply (proj1 (subst_id_all m)). Qed.

Lemma subst_id_comp m (s: comp m) : subst_comp (fun x => var_value x) s = s.
Proof. apply (proj2 (subst_id_all m)). Qed.

(** Commutation of single / double substitutions with ren and subst. *)

Lemma subst1_comm m n (tau: fin m -> value n) (a: value m) (c: comp (S m)) :
  subst_comp tau (subst_comp (a..) c)
  = subst_comp ((subst_value tau a)..) (subst_comp (up_value_value tau) c).
Proof.
  rewrite !subst_subst_comp. f_equal. extensionality x.
  destruct x as [x|]; [|reflexivity].
  change (tau x = subst_value (scons (subst_value tau a) ids) (ren_value shift (tau x))).
  rewrite ren_subst_value. symmetry. exact (subst_id_value (tau x)).
Qed.

Lemma subst2_comm m n (tau: fin m -> value n) (a b: value m) (c: comp (S (S m))) :
  subst_comp tau (subst_comp (b, a..) c)
  = subst_comp ((subst_value tau b), (subst_value tau a)..)
      (subst_comp (up_value_value (up_value_value tau)) c).
Proof.
  rewrite !subst_subst_comp. f_equal. extensionality x.
  destruct x as [y|]; [|reflexivity]. destruct y as [x|]; [|reflexivity].
  change (tau x = subst_value (scons (subst_value tau b) (scons (subst_value tau a) ids))
    (ren_value shift (ren_value shift (tau x)))).
  rewrite !ren_ren_value, ren_subst_value. symmetry. exact (subst_id_value (tau x)).
Qed.

Lemma ren1_comm m n (xi: fin m -> fin n) (a: value m) (c: comp (S m)) :
  ren_comp xi (subst_comp (a..) c)
  = subst_comp ((ren_value xi a)..) (ren_comp (up_ren xi) c).
Proof.
  rewrite subst_ren_comp, ren_subst_comp. f_equal. extensionality x.
  destruct x as [x|]; reflexivity.
Qed.

Lemma ren2_comm m n (xi: fin m -> fin n) (a b: value m) (c: comp (S (S m))) :
  ren_comp xi (subst_comp (b, a..) c)
  = subst_comp ((ren_value xi b), (ren_value xi a)..) (ren_comp (up_ren (up_ren xi)) c).
Proof.
  rewrite subst_ren_comp, ren_subst_comp. f_equal. extensionality x.
  destruct x as [y|]; [destruct y as [x|]|]; reflexivity.
Qed.

(** * Parallel reduction *)

Inductive pv : forall n, value n -> value n -> Prop :=
| pvVar n (x: fin n) : pv (var_value x) (var_value x)
| pvU n : pv (@u n) (@u n)
| pvPair n (a a' b b': value n) : pv a a' -> pv b b' -> pv (pair a b) (pair a' b')
| pvInj n bb (a a': value n) : pv a a' -> pv (inj bb a) (inj bb a')
| pvThunk n (c c': comp n) : pc c c' -> pv (thunk c) (thunk c')
with pc : forall n, comp n -> comp n -> Prop :=
| pcCu n : pc (@cu n) (@cu n)
| pcForce n (v v': value n) : pv v v' -> pc (force v) (force v')
| pcForceThunk n (c c': comp n) : pc c c' -> pc (force (thunk c)) c'
| pcLambda n (c c': comp (S n)) : pc c c' -> pc (lambda c) (lambda c')
| pcApp n (c c': comp n) (v v': value n) : pc c c' -> pv v v' -> pc (app c v) (app c' v')
| pcBeta n (c c': comp (S n)) (v v': value n) :
    pc c c' -> pv v v' -> pc (app (lambda c) v) (subst_comp (v'..) c')
| pcTuple n (c1 c1' c2 c2': comp n) : pc c1 c1' -> pc c2 c2' -> pc (tuple c1 c2) (tuple c1' c2')
| pcRet n (v v': value n) : pv v v' -> pc (ret v) (ret v')
| pcLetin n (c c': comp n) (d d': comp (S n)) : pc c c' -> pc d d' -> pc (letin c d) (letin c' d')
| pcLetRet n (v v': value n) (d d': comp (S n)) :
    pv v v' -> pc d d' -> pc (letin (ret v) d) (subst_comp (v'..) d')
| pcProj n bb (c c': comp n) : pc c c' -> pc (proj bb c) (proj bb c')
| pcProjTuple n bb (c1 c1' c2 c2': comp n) :
    pc c1 c1' -> pc c2 c2' -> pc (proj bb (tuple c1 c2)) (if bb then c1' else c2')
| pcCaseZ n (v v': value n) : pv v v' -> pc (caseZ v) (caseZ v')
| pcCaseS n (v v': value n) (c1 c1' c2 c2': comp (S n)) :
    pv v v' -> pc c1 c1' -> pc c2 c2' -> pc (caseS v c1 c2) (caseS v' c1' c2')
| pcCaseSInj n bb (v v': value n) (c1 c1' c2 c2': comp (S n)) :
    pv v v' -> pc c1 c1' -> pc c2 c2' ->
    pc (caseS (inj bb v) c1 c2) (subst_comp (v'..) (if bb then c1' else c2'))
| pcCaseP n (v v': value n) (c c': comp (S (S n))) :
    pv v v' -> pc c c' -> pc (caseP v c) (caseP v' c')
| pcCasePPair n (v1 v1' v2 v2': value n) (c c': comp (S (S n))) :
    pv v1 v1' -> pv v2 v2' -> pc c c' ->
    pc (caseP (pair v1 v2) c) (subst_comp (v2', v1'..) c').

Arguments pv {n}. Arguments pc {n}.

Scheme pv_ind' := Induction for pv Sort Prop
  with pc_ind' := Induction for pc Sort Prop.
Combined Scheme pvc_ind from pv_ind', pc_ind'.

Lemma pvc_ren :
  (forall n (a b: value n), pv a b -> forall m (xi: fin n -> fin m), pv (ren_value xi a) (ren_value xi b)) /\
  (forall n (a b: comp n), pc a b -> forall m (xi: fin n -> fin m), pc (ren_comp xi a) (ren_comp xi b)).
Proof.
  apply pvc_ind; intros; simp.
  all: try (econstructor; eauto; fail).
  all: try (rewrite ren1_comm).
  all: try (rewrite ren2_comm).
  all: try (destruct bb; simp).
  all: try (rewrite ren1_comm).
  all: try (eapply pcBeta; eauto; fail).
  all: unfold upRen_value_value.
  all: first [ eapply pcLetRet | eapply (pcProjTuple true) | eapply (pcProjTuple false)
             | eapply (pcCaseSInj true) | eapply (pcCaseSInj false) | eapply pcCasePPair ]; eauto.
Qed.

Lemma pv_up n m (s t: fin n -> value m) :
  (forall x, pv (s x) (t x)) -> forall x, pv (up_value_value s x) (up_value_value t x).
Proof.
  intros H [x|]; [|constructor].
  change (pv (ren_value shift (s x)) (ren_value shift (t x))).
  apply (proj1 pvc_ren); auto.
Qed.

Lemma pvc_subst :
  (forall n (a b: value n), pv a b -> forall m (s t: fin n -> value m),
    (forall x, pv (s x) (t x)) -> pv (subst_value s a) (subst_value t b)) /\
  (forall n (a b: comp n), pc a b -> forall m (s t: fin n -> value m),
    (forall x, pv (s x) (t x)) -> pc (subst_comp s a) (subst_comp t b)).
Proof.
  apply pvc_ind; intros; simp.
  all: try (econstructor; eauto using pv_up; fail).
  all: try (rewrite subst1_comm).
  all: try (rewrite subst2_comm).
  all: try (destruct bb; simp).
  all: try (rewrite subst1_comm).
  all: try (solve [eauto]).
  all: first [ eapply pcBeta | eapply pcLetRet | eapply (pcProjTuple true) | eapply (pcProjTuple false)
             | eapply (pcCaseSInj true) | eapply (pcCaseSInj false) | eapply pcCasePPair ];
    eauto using pv_up.
Qed.

Lemma pvc_refl : forall n,
  (forall (a: value n), pv a a) /\ (forall (c: comp n), pc c c).
Proof.
  apply vc_ind; intros; econstructor; eauto.
Qed.

Lemma pv_refl n (a: value n) : pv a a. Proof. apply (proj1 (pvc_refl n)). Qed.
Lemma pc_refl n (a: comp n) : pc a a. Proof. apply (proj2 (pvc_refl n)). Qed.

Lemma pv_scons n m (a a': value m) (s t: fin n -> value m) :
  pv a a' -> (forall x, pv (s x) (t x)) -> forall x, pv ((a .: s) x) ((a' .: t) x).
Proof. intros ha H [x|]; [apply H | exact ha]. Qed.

Lemma pv_ids n : forall (x : fin n), pv (@var_value n x) (@var_value n x).
Proof. intros x. apply pvVar. Qed.

Lemma pc_subst1 n (c c': comp (S n)) (v v': value n) :
  pc c c' -> pv v v' -> pc (subst_comp (v..) c) (subst_comp (v'..) c').
Proof.
  intros h hv. apply (proj2 pvc_subst _ _ _ h).
  apply pv_scons; [exact hv | apply pv_ids].
Qed.

Lemma pc_subst2 n (c c': comp (S (S n))) (v1 v1' v2 v2': value n) :
  pc c c' -> pv v1 v1' -> pv v2 v2' ->
  pc (subst_comp (v2, v1..) c) (subst_comp (v2', v1'..) c').
Proof.
  intros h hv1 hv2. apply (proj2 pvc_subst _ _ _ h).
  apply pv_scons; [exact hv2 | apply pv_scons; [exact hv1 | apply pv_ids] ].
Qed.

(** * Development *)

Fixpoint dv {n} (v: value n) : value n :=
  match v with
  | var_value x => var_value x
  | u => u
  | pair a b => pair (dv a) (dv b)
  | inj bb a => inj bb (dv a)
  | thunk c => thunk (dc c)
  end
with dc {n} (c: comp n) : comp n :=
  match c with
  | cu => cu
  | force v => match v with
               | thunk c0 => dc c0
               | _ => force (dv v)
               end
  | lambda c0 => lambda (dc c0)
  | app c0 v => match c0 with
                | lambda c1 => subst_comp ((dv v)..) (dc c1)
                | _ => app (dc c0) (dv v)
                end
  | tuple c1 c2 => tuple (dc c1) (dc c2)
  | ret v => ret (dv v)
  | letin c0 d => match c0 with
                  | ret v => subst_comp ((dv v)..) (dc d)
                  | _ => letin (dc c0) (dc d)
                  end
  | proj bb c0 => match c0 with
                  | tuple c1 c2 => if bb then dc c1 else dc c2
                  | _ => proj bb (dc c0)
                  end
  | caseZ v => caseZ (dv v)
  | caseS v c1 c2 => match v with
                     | inj bb w => subst_comp ((dv w)..) (if bb then dc c1 else dc c2)
                     | _ => caseS (dv v) (dc c1) (dc c2)
                     end
  | caseP v c0 => match v with
                  | pair v1 v2 => subst_comp ((dv v2), (dv v1)..) (dc c0)
                  | _ => caseP (dv v) (dc c0)
                  end
  end.

(** * Inversion lemmas *)

Lemma pv_case n (a b: value n) (h: pv a b) :
  match a with
  | thunk c => exists c', b = thunk c' /\ pc c c'
  | pair x y => exists x' y', b = pair x' y' /\ pv x x' /\ pv y y'
  | inj bb x => exists x', b = inj bb x' /\ pv x x'
  | _ => True
  end.
Proof. destruct h; simpl; eauto 8. Qed.

Lemma pc_case n (a b: comp n) (h: pc a b) :
  match a with
  | lambda c => exists d, b = lambda d /\ pc c d
  | ret v => exists w, b = ret w /\ pv v w
  | tuple x y => exists x' y', b = tuple x' y' /\ pc x x' /\ pc y y'
  | _ => True
  end.
Proof. destruct h; simpl; eauto 8. Qed.

Lemma inv_thunk n (c: comp n) v' : pv (thunk c) v' -> exists c', v' = thunk c' /\ pc c c'.
Proof. intros h. exact (pv_case h). Qed.

Lemma inv_thunk2 n (c d: comp n) : pv (thunk c) (thunk d) -> pc c d.
Proof. intros h. destruct (inv_thunk h) as [c' [E h'] ]. injection E as <-. exact h'. Qed.

Lemma inv_pair n (a b: value n) v' : pv (pair a b) v' -> exists a' b', v' = pair a' b' /\ pv a a' /\ pv b b'.
Proof. intros h. exact (pv_case h). Qed.

Lemma inv_pair2 n (a b a' b': value n) : pv (pair a b) (pair a' b') -> pv a a' /\ pv b b'.
Proof. intros h. destruct (inv_pair h) as [x [y [E [h1 h2] ] ] ]. injection E as <- <-. auto. Qed.

Lemma inv_inj n bb (a: value n) v' : pv (inj bb a) v' -> exists a', v' = inj bb a' /\ pv a a'.
Proof. intros h. exact (pv_case h). Qed.

Lemma inv_inj2 n bb (a a': value n) : pv (inj bb a) (inj bb a') -> pv a a'.
Proof. intros h. destruct (inv_inj h) as [x [E h1] ]. injection E as <-. auto. Qed.

Lemma inv_lambda n (c: comp (S n)) c' : pc (lambda c) c' -> exists d, c' = lambda d /\ pc c d.
Proof. intros h. exact (pc_case h). Qed.

Lemma inv_lambda2 n (c d: comp (S n)) : pc (lambda c) (lambda d) -> pc c d.
Proof. intros h. destruct (inv_lambda h) as [x [E h1] ]. injection E as <-. auto. Qed.

Lemma inv_ret n (v: value n) c' : pc (ret v) c' -> exists w, c' = ret w /\ pv v w.
Proof. intros h. exact (pc_case h). Qed.

Lemma inv_ret2 n (v w: value n) : pc (ret v) (ret w) -> pv v w.
Proof. intros h. destruct (inv_ret h) as [x [E h1] ]. injection E as <-. auto. Qed.

Lemma inv_tuple n (a b: comp n) c' : pc (tuple a b) c' -> exists a' b', c' = tuple a' b' /\ pc a a' /\ pc b b'.
Proof. intros h. exact (pc_case h). Qed.

Lemma inv_tuple2 n (a b a' b': comp n) : pc (tuple a b) (tuple a' b') -> pc a a' /\ pc b b'.
Proof. intros h. destruct (inv_tuple h) as [x [y [E [h1 h2] ] ] ]. injection E as <- <-. auto. Qed.


(** * Triangle property *)

Lemma triangle :
  (forall n (a b: value n), pv a b -> pv b (dv a)) /\
  (forall n (a b: comp n), pc a b -> pc b (dc a)).
Proof.
  apply pvc_ind; intros.
  - constructor.
  - constructor.
  - cbn [dv]. constructor; auto.
  - cbn [dv]. constructor; auto.
  - cbn [dv]. constructor; auto.
  - cbn [dc]. constructor.
  - (* force *)
    destruct v as [x| | | |c0]; cbn [dc]; try (constructor; assumption; fail).
    destruct (inv_thunk p) as [c0' [E h0] ]. subst.
    cbn [dv] in H. apply pcForceThunk. exact (inv_thunk2 H).
  - cbn [dc]. assumption.
  - cbn [dc]. constructor; auto.
  - (* app *)
    destruct c; cbn [dc]; try (constructor; assumption; fail).
    destruct (inv_lambda p) as [d [E h0] ]. subst.
    cbn [dc] in H. apply pcBeta; auto using inv_lambda2.
  - cbn [dc]. apply pc_subst1; auto.
  - cbn [dc]. constructor; auto.
  - cbn [dc]. constructor; auto.
  - (* letin *)
    destruct c; cbn [dc]; try (constructor; assumption; fail).
    destruct (inv_ret p) as [w [E h0] ]. subst.
    cbn [dc] in H. cbn [dv] in H. apply pcLetRet; auto using inv_ret2.
  - cbn [dc]. apply pc_subst1; auto.
  - (* proj *)
    destruct c; cbn [dc]; try (constructor; assumption; fail).
    destruct (inv_tuple p) as [x [y [E [h1 h2] ] ] ]. subst.
    cbn [dc] in H. destruct (inv_tuple2 H). apply pcProjTuple; auto.
  - cbn [dc]. destruct bb; auto.
  - cbn [dc]. constructor; auto.
  - (* caseS *)
    destruct v as [x| | |bb w|c0]; cbn [dc]; try (constructor; assumption; fail).
    destruct (inv_inj p) as [w' [E h0] ]. subst.
    cbn [dv] in H. apply pcCaseSInj; [exact (inv_inj2 H) | exact H0 | exact H1].
  - cbn [dc]. apply pc_subst1; auto. destruct bb; auto.
  - (* caseP *)
    destruct v as [x| |v1 v2| |c0]; cbn [dc]; try (constructor; assumption; fail).
    destruct (inv_pair p) as [x [y [E [h1 h2] ] ] ]. subst.
    cbn [dv] in H. destruct (inv_pair2 H). apply pcCasePPair; auto.
  - cbn [dc]. apply pc_subst2; auto.
Qed.

(** * Abstract lemmas on reduction *)

Section Abstract.
Variable X : Type.
Variable R : X -> X -> Prop.

Lemma star_one x y : R x y -> star R x y.
Proof. intros h. eapply starStep; [exact h | apply starRefl]. Qed.

Lemma star_trans x y z : star R x y -> star R y z -> star R x z.
Proof. intros h. induction h; intros; [assumption | eapply starStep; eauto]. Qed.

Lemma star_snoc x y z : star R x y -> R y z -> star R x z.
Proof. intros h1 h2. eapply star_trans; [exact h1 | apply star_one; exact h2]. Qed.

Lemma strip_star : diamond R -> forall x y z, R x y -> star R x z -> exists w, star R y w /\ R z w.
Proof.
  intros hd x y z hxy hxz. revert y hxy. induction hxz as [x | x x' z hx hx' IH]; intros y hxy.
  - exists y. split; [apply starRefl | exact hxy].
  - destruct (hd _ _ _ hxy hx) as [u hyu hx'u].
    destruct (IH u hx'u) as [w [h1 h2] ].
    exists w. split; [eapply starStep; eauto | exact h2].
Qed.

Lemma diamond_star : diamond R -> diamond (star R).
Proof.
  intros hd x y z hxy. revert z. induction hxy as [x | x x' y hx hx' IH]; intros z hxz.
  - exists z; [exact hxz | apply starRefl].
  - destruct (strip_star hd hx hxz) as [u [h1 h2] ].
    destruct (IH u h1) as [w hyw huw].
    exists w; [exact hyw | eapply starStep; [exact h2 | exact huw] ].
Qed.

End Abstract.

Lemma star_bind X (R S: X -> X -> Prop) :
  (forall x y, R x y -> star S x y) -> forall x y, star R x y -> star S x y.
Proof.
  intros h x y hxy. induction hxy as [x | x x' y hx hx' IH]; [apply starRefl|].
  eapply star_trans; [apply h; exact hx | exact IH].
Qed.

Lemma star_map X Y (R: X -> X -> Prop) (S: Y -> Y -> Prop) (f: X -> Y) :
  (forall x y, R x y -> S (f x) (f y)) -> forall x y, star R x y -> star S (f x) (f y).
Proof.
  intros h x y hxy. induction hxy as [x | x x' y hx hx' IH]; [apply starRefl|].
  eapply starStep; [apply h; exact hx | exact IH].
Qed.

(** * Strong reduction is contained in parallel reduction, and conversely in its star *)

Scheme sstep_ind2 := Induction for sstep Sort Prop
  with sstepv_ind2 := Induction for sstep_value Sort Prop.
Combined Scheme sstep_mind from sstep_ind2, sstepv_ind2.

Lemma pstep_pc n (c c': comp n) : c ≽ c' -> pc c c'.
Proof.
  intros h. destruct h.
  - apply pcForceThunk. apply pc_refl.
  - subst. apply pcBeta; apply pc_refl || apply pv_refl.
  - subst. destruct b; [eapply (pcProjTuple true) | eapply (pcProjTuple false)]; apply pc_refl.
  - subst. apply pcLetRet; [apply pv_refl | apply pc_refl].
  - subst. destruct b; [eapply (pcCaseSInj true) | eapply (pcCaseSInj false)];
      first [apply pv_refl | apply pc_refl].
  - subst. apply pcCasePPair; first [apply pv_refl | apply pc_refl].
Qed.

Lemma sstep_pvc : forall n,
  (forall (a b: comp n), @sstep n a b -> pc a b) /\
  (forall (a b: value n), @sstep_value n a b -> pv a b).
Proof.
  apply sstep_mind; intros;
    first [ apply pstep_pc; assumption
          | econstructor; first [apply pv_refl | apply pc_refl | eassumption] ].
Qed.

(** Congruence of the reflexive-transitive closure *)

Section StarCong.
Context {n: nat}.

Lemma sv_pair (a a' b b': value n) :
  star sstep_value a a' -> star sstep_value b b' -> star sstep_value (pair a b) (pair a' b').
Proof.
  intros h1 h2. eapply star_trans.
  - eapply (star_map _ (fun x => pair x b)); [intros x y h; apply sstepValuePairL; exact h | exact h1].
  - eapply (star_map _ (fun x => pair a' x)); [intros x y h; apply sstepValuePairR; exact h | exact h2].
Qed.

Lemma sv_inj bb (a a': value n) : star sstep_value a a' -> star sstep_value (inj bb a) (inj bb a').
Proof.
  intros h. eapply (star_map _ (fun x => inj bb x)); [intros x y h'; apply sstepValueInj; exact h' | exact h].
Qed.

Lemma sv_thunk (c c': comp n) : star sstep c c' -> star sstep_value (thunk c) (thunk c').
Proof.
  intros h. eapply (star_map _ (fun x => thunk x)); [intros x y h'; apply sstepValueThunk; exact h' | exact h].
Qed.

Lemma sc_force (v v': value n) : star sstep_value v v' -> star sstep (force v) (force v').
Proof.
  intros h. eapply (star_map _ (fun x => force x)); [intros x y h'; apply sstepForce; exact h' | exact h].
Qed.

Lemma sc_lambda (c c': comp (S n)) : star sstep c c' -> star sstep (lambda c) (lambda c').
Proof.
  intros h. eapply (star_map _ (fun x => lambda x)); [intros x y h'; apply sstepLambda; exact h' | exact h].
Qed.

Lemma sc_app (c c': comp n) (v v': value n) :
  star sstep c c' -> star sstep_value v v' -> star sstep (app c v) (app c' v').
Proof.
  intros h1 h2. eapply star_trans.
  - eapply (star_map _ (fun x => app x v)); [intros x y h; apply sstepAppL; exact h | exact h1].
  - eapply (star_map _ (fun x => app c' x)); [intros x y h; apply sstepAppR; exact h | exact h2].
Qed.

Lemma sc_tuple (c1 c1' c2 c2': comp n) :
  star sstep c1 c1' -> star sstep c2 c2' -> star sstep (tuple c1 c2) (tuple c1' c2').
Proof.
  intros h1 h2. eapply star_trans.
  - eapply (star_map _ (fun x => tuple x c2)); [intros x y h; apply sstepTupleL; exact h | exact h1].
  - eapply (star_map _ (fun x => tuple c1' x)); [intros x y h; apply sstepTupleR; exact h | exact h2].
Qed.

Lemma sc_ret (v v': value n) : star sstep_value v v' -> star sstep (ret v) (ret v').
Proof.
  intros h. eapply (star_map _ (fun x => ret x)); [intros x y h'; apply sstepRet; exact h' | exact h].
Qed.

Lemma sc_letin (c c': comp n) (d d': comp (S n)) :
  star sstep c c' -> star sstep d d' -> star sstep (letin c d) (letin c' d').
Proof.
  intros h1 h2. eapply star_trans.
  - eapply (star_map _ (fun x => letin x d)); [intros x y h; apply sstepLetinL; exact h | exact h1].
  - eapply (star_map _ (fun x => letin c' x)); [intros x y h; apply sstepLetinR; exact h | exact h2].
Qed.

Lemma sc_proj bb (c c': comp n) : star sstep c c' -> star sstep (proj bb c) (proj bb c').
Proof.
  intros h. eapply (star_map _ (fun x => proj bb x)); [intros x y h'; apply sstepProj; exact h' | exact h].
Qed.

Lemma sc_caseZ (v v': value n) : star sstep_value v v' -> star sstep (caseZ v) (caseZ v').
Proof.
  intros h. eapply (star_map _ (fun x => caseZ x)); [intros x y h'; apply sstepCaseZ; exact h' | exact h].
Qed.

Lemma sc_caseS (v v': value n) (c1 c1' c2 c2': comp (S n)) :
  star sstep_value v v' -> star sstep c1 c1' -> star sstep c2 c2' ->
  star sstep (caseS v c1 c2) (caseS v' c1' c2').
Proof.
  intros h0 h1 h2. eapply star_trans.
  - eapply (star_map _ (fun x => caseS x c1 c2)); [intros x y h; apply sstepCaseSV; exact h | exact h0].
  - eapply star_trans.
    + eapply (star_map _ (fun x => caseS v' x c2)); [intros x y h; apply sstepCaseSL; exact h | exact h1].
    + eapply (star_map _ (fun x => caseS v' c1' x)); [intros x y h; apply sstepCaseSR; exact h | exact h2].
Qed.

Lemma sc_caseP (v v': value n) (c c': comp (S (S n))) :
  star sstep_value v v' -> star sstep c c' -> star sstep (caseP v c) (caseP v' c').
Proof.
  intros h1 h2. eapply star_trans.
  - eapply (star_map _ (fun x => caseP x c)); [intros x y h; apply sstepCasePV; exact h | exact h1].
  - eapply (star_map _ (fun x => caseP v' x)); [intros x y h; apply sstepCasePC; exact h | exact h2].
Qed.

End StarCong.

Lemma pvc_star :
  (forall n (a b: value n), pv a b -> star sstep_value a b) /\
  (forall n (a b: comp n), pc a b -> star sstep a b).
Proof.
  apply pvc_ind; intros.
  - apply starRefl.
  - apply starRefl.
  - apply sv_pair; assumption.
  - apply sv_inj; assumption.
  - apply sv_thunk; assumption.
  - apply starRefl.
  - apply sc_force; assumption.
  - eapply starStep; [apply sstepPrimitive; apply pstepForce |].
    exact H.
  - apply sc_lambda; assumption.
  - apply sc_app; assumption.
  - eapply star_snoc; [apply sc_app; [apply sc_lambda; exact H | exact H0] |].
    apply sstepPrimitive. apply pstepApp. reflexivity.
  - apply sc_tuple; assumption.
  - apply sc_ret; assumption.
  - apply sc_letin; assumption.
  - eapply star_snoc; [apply sc_letin; [apply sc_ret; exact H | exact H0] |].
    apply sstepPrimitive. apply pstepLetin. reflexivity.
  - apply sc_proj; assumption.
  - eapply star_snoc; [apply sc_proj; apply sc_tuple; [exact H | exact H0] |].
    apply sstepPrimitive. apply pstepProj. reflexivity.
  - apply sc_caseZ; assumption.
  - apply sc_caseS; assumption.
  - eapply star_snoc; [apply sc_caseS; [apply sv_inj; exact H | exact H0 | exact H1] |].
    apply sstepPrimitive. apply pstepCaseS. reflexivity.
  - apply sc_caseP; assumption.
  - eapply star_snoc; [apply sc_caseP; [apply sv_pair; [exact H | exact H0] | exact H1] |].
    apply sstepPrimitive. apply pstepCaseP. reflexivity.
Qed.

(** * Confluence *)

Lemma diamond_pc n : diamond (@pc n).
Proof.
  intros x y z h1 h2. exists (dc x); apply (proj2 triangle); assumption.
Qed.

Lemma diamond_pv n : diamond (@pv n).
Proof.
  intros x y z h1 h2. exists (dv x); apply (proj1 triangle); assumption.
Qed.

Theorem confluence n:
   confluent (@sstep n) /\ confluent (@sstep_value n).
Proof.
  split.
  - intros x y z h1 h2.
    assert (e: forall a b, star (@sstep n) a b -> star (@pc n) a b).
    { intros a b h. eapply (star_map _ (fun x => x)); [|exact h]. apply (proj1 (sstep_pvc n)). }
    destruct (diamond_star (@diamond_pc n) (e _ _ h1) (e _ _ h2)) as [w hw1 hw2].
    exists w; apply (star_bind (proj2 pvc_star n)); assumption.
  - intros x y z h1 h2.
    assert (e: forall a b, star (@sstep_value n) a b -> star (@pv n) a b).
    { intros a b h. eapply (star_map _ (fun x => x)); [|exact h]. apply (proj2 (sstep_pvc n)). }
    destruct (diamond_star (@diamond_pv n) (e _ _ h1) (e _ _ h2)) as [w hw1 hw2].
    exists w; apply (star_bind (proj1 pvc_star n)); assumption.
Qed.

