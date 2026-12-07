From cgraphs.multiparty Require Import definitions.
From cgraphs.multiparty Require Import langdef.
(* ===================================================================== *)
(* REGION R0: definitions (shared, never edited by workers)               *)
(* ===================================================================== *)

Definition ctxE := gmap endpoint session_type.

Definition chans_of (Δ : ctxE) : gset object :=
  set_map (λ e : endpoint, Chan (fst e)) (dom Δ).

Definition dunion n (Δ : ctxE) (fΔ : fin n -> ctxE) : Prop :=
  (∀ p q, p ≠ q -> fΔ p ##ₘ fΔ q) ∧
  (∀ e σ, Δ !! e = Some σ <-> ∃ p, fΔ p !! e = Some σ).

(* Runtime typing.  Δ records the endpoints owned (with their current
   session-type state); Γ is the ordinary variable context. *)
Inductive vtyped : ctxE -> val -> type -> Prop :=
  | VUnit : vtyped ∅ UnitV UnitT
  | VNat n : vtyped ∅ (NatV n) NatT
  | VPair Δ1 Δ2 v1 v2 t1 t2 :
      Δ1 ##ₘ Δ2 -> vtyped Δ1 v1 t1 -> vtyped Δ2 v2 t2 ->
      vtyped (Δ1 ∪ Δ2) (PairV v1 v2) (PairT t1 t2)
  | VInjN Δ n (f : fin n -> type) (i : fin n) v :
      vtyped Δ v (f i) -> vtyped Δ (InjNV (fin_to_nat i) v) (SumNT n f)
  | VFun Δ x e t1 t2 :
      rtyped Δ {[ x := t1 ]} e t2 -> vtyped Δ (FunV x e) (FunT t1 t2)
  | VUFun x e t1 t2 :
      rtyped ∅ {[ x := t1 ]} e t2 -> vtyped ∅ (UFunV x e) (UFunT t1 t2)
  | VChan c q π σ τ :
      relabelT π τ ≡ σ -> vtyped {[ (c,q) := σ ]} (ChanV (c,q) π) (ChanT τ)
  | VIso Δ v t t' : t ≡ t' -> vtyped Δ v t -> vtyped Δ v t'

with rtyped : ctxE -> envT -> expr -> type -> Prop :=
  | RVal Δ Γ v t :
      Γunrestricted Γ -> vtyped Δ v t -> rtyped Δ Γ (Val v) t
  | RVar Γ x t t' :
      Γ !! x = None -> Γunrestricted Γ -> t ≡ t' ->
      rtyped ∅ (Γ ∪ {[ x := t ]}) (Var x) t'
  | RPair Δ1 Δ2 Γ1 Γ2 e1 e2 t1 t2 :
      Δ1 ##ₘ Δ2 -> disj Γ1 Γ2 ->
      rtyped Δ1 Γ1 e1 t1 -> rtyped Δ2 Γ2 e2 t2 ->
      rtyped (Δ1 ∪ Δ2) (Γ1 ∪ Γ2) (Pair e1 e2) (PairT t1 t2)
  | RApp Δ1 Δ2 Γ1 Γ2 e1 e2 t1 t2 :
      Δ1 ##ₘ Δ2 -> disj Γ1 Γ2 ->
      rtyped Δ1 Γ1 e1 (FunT t1 t2) -> rtyped Δ2 Γ2 e2 t1 ->
      rtyped (Δ1 ∪ Δ2) (Γ1 ∪ Γ2) (App e1 e2) t2
  | RUApp Δ1 Δ2 Γ1 Γ2 e1 e2 t1 t2 :
      Δ1 ##ₘ Δ2 -> disj Γ1 Γ2 ->
      rtyped Δ1 Γ1 e1 (UFunT t1 t2) -> rtyped Δ2 Γ2 e2 t1 ->
      rtyped (Δ1 ∪ Δ2) (Γ1 ∪ Γ2) (UApp e1 e2) t2
  | RLam Δ Γ x e t1 t2 :
      Γ !! x = None ->
      rtyped Δ (Γ ∪ {[ x := t1 ]}) e t2 ->
      rtyped Δ Γ (Lam x e) (FunT t1 t2)
  | RULam Γ x e t1 t2 :
      Γ !! x = None -> Γunrestricted Γ ->
      rtyped ∅ (Γ ∪ {[ x := t1 ]}) e t2 ->
      rtyped ∅ Γ (ULam x e) (UFunT t1 t2)
  | RSend Δ1 Δ2 Γ1 Γ2 e1 e2 n t r p i :
      Δ1 ##ₘ Δ2 -> disj Γ1 Γ2 ->
      rtyped Δ1 Γ1 e1 (ChanT (SendT n p t r)) -> rtyped Δ2 Γ2 e2 (t i) ->
      rtyped (Δ1 ∪ Δ2) (Γ1 ∪ Γ2) (Send p e1 (fin_to_nat i) e2) (ChanT (r i))
  | RRecv Δ Γ e n t r p :
      rtyped Δ Γ e (ChanT (RecvT n p t r)) ->
      rtyped Δ Γ (Recv p e) (SumNT n (λ i, PairT (ChanT (r i)) (t i)))
  | RLet Δ1 Δ2 Γ1 Γ2 e1 e2 t1 t2 x :
      Δ1 ##ₘ Δ2 -> disj Γ1 Γ2 -> Γ2 !! x = None ->
      rtyped Δ1 Γ1 e1 t1 -> rtyped Δ2 (Γ2 ∪ {[ x := t1 ]}) e2 t2 ->
      rtyped (Δ1 ∪ Δ2) (Γ1 ∪ Γ2) (Let x e1 e2) t2
  | RLetUnit Δ1 Δ2 Γ1 Γ2 e1 e2 t :
      Δ1 ##ₘ Δ2 -> disj Γ1 Γ2 ->
      rtyped Δ1 Γ1 e1 UnitT -> rtyped Δ2 Γ2 e2 t ->
      rtyped (Δ1 ∪ Δ2) (Γ1 ∪ Γ2) (LetUnit e1 e2) t
  | RLetProd Δ1 Δ2 Γ1 Γ2 e1 e2 t11 t12 t2 x1 x2 :
      Δ1 ##ₘ Δ2 -> disj Γ1 Γ2 -> x1 ≠ x2 ->
      Γ2 !! x1 = None -> Γ2 !! x2 = None ->
      rtyped Δ1 Γ1 e1 (PairT t11 t12) ->
      rtyped Δ2 (Γ2 ∪ {[ x1 := t11 ]} ∪ {[ x2 := t12 ]}) e2 t2 ->
      rtyped (Δ1 ∪ Δ2) (Γ1 ∪ Γ2) (LetProd x1 x2 e1 e2) t2
  | RMatchVoid Δ Γ e t :
      rtyped Δ Γ e VoidT -> rtyped Δ Γ (MatchVoid e) t
  | RMatchSum Δ1 Δ2 Γ1 Γ2 e1 eL eR tL tR t x :
      Δ1 ##ₘ Δ2 -> disj Γ1 Γ2 -> Γ2 !! x = None ->
      rtyped Δ1 Γ1 e1 (SumT tL tR) ->
      rtyped Δ2 (Γ2 ∪ {[ x := tL ]}) eL t ->
      rtyped Δ2 (Γ2 ∪ {[ x := tR ]}) eR t ->
      rtyped (Δ1 ∪ Δ2) (Γ1 ∪ Γ2) (MatchSum e1 x eL eR) t
  | RInjN Δ Γ n f i e :
      rtyped Δ Γ e (f i) ->
      rtyped Δ Γ (InjN (fin_to_nat i) e) (SumNT n f)
  | RMatchSumN n Δ1 Δ2 Γ1 Γ2 t (f : fin n -> type) fc e :
      Δ1 ##ₘ Δ2 -> disj Γ1 Γ2 ->
      (n = 0 -> Γ2 = ∅) -> (n = 0 -> Δ2 = ∅) ->
      rtyped Δ1 Γ1 e (SumNT n f) ->
      (∀ i, rtyped Δ2 Γ2 (fc i) (FunT (f i) t)) ->
      rtyped (Δ1 ∪ Δ2) (Γ1 ∪ Γ2) (MatchSumN n e fc) t
  | RIf Δ1 Δ2 Γ1 Γ2 e1 e2 e3 t :
      Δ1 ##ₘ Δ2 -> disj Γ1 Γ2 ->
      rtyped Δ1 Γ1 e1 NatT -> rtyped Δ2 Γ2 e2 t -> rtyped Δ2 Γ2 e3 t ->
      rtyped (Δ1 ∪ Δ2) (Γ1 ∪ Γ2) (If e1 e2 e3) t
  | RSpawn n Δ Γ (fΔ : fin n -> ctxE) (fΓ : fin n -> envT) (f : fin n -> expr)
      (σs : fin (S n) -> session_type) :
      consistent (S n) σs -> disj_union n Γ fΓ -> dunion n Δ fΔ ->
      (∀ p, rtyped (fΔ p) (fΓ p) (f p) (FunT (ChanT (σs (FS p))) UnitT)) ->
      rtyped Δ Γ (Spawn n f) (ChanT (σs 0%fin))
  | RClose Δ Γ e :
      rtyped Δ Γ e (ChanT EndT) -> rtyped Δ Γ (Close e) UnitT
  | RRelabel Δ Γ π e σ :
      rtyped Δ Γ e (ChanT (relabelT π σ)) ->
      rtyped Δ Γ (Relabel π e) (ChanT σ)
  | RIso Δ Γ t t' e :
      t ≡ t' -> rtyped Δ Γ e t -> rtyped Δ Γ e t'.

(* ---- buffers ---- *)
Inductive buf_typed : ctxE -> list entryT -> list sentryT -> Prop :=
  | bt_nil : buf_typed ∅ [] []
  | bt_cons Δ1 Δ2 i v t buf tb :
      Δ1 ##ₘ Δ2 -> vtyped Δ1 v t -> buf_typed Δ2 buf tb ->
      buf_typed (Δ1 ∪ Δ2) ((i,v) :: buf) ((i,t) :: tb).

Definition hbuf (h : heap) (c : session) (q p : participant) : option (list entryT) :=
  match h !! (c,q) with Some m => m !! p | None => None end.

Definition tbuf (bufs : bufsT participant participant sentryT) (q p : participant)
    : option (list sentryT) :=
  match bufs !! q with Some m => m !! p | None => None end.

(* progress of one participant of a session *)
Definition prog (bufs : bufsT participant participant sentryT)
    (σs : gmap participant session_type) (q : participant) : Prop :=
  ∃ σ, σs !! q = Some σ ∧
    match σ with
    | RecvT n p _ _ => ∃ y bufs', pop p q bufs = Some (y, bufs')
    | _ => True
    end.

Definition live (h : heap) (e : endpoint) : Prop := is_Some (h !! e).

(* ---- ownership slots ---- *)
Inductive slot := STh (i : nat) | SBuf (c : session) (q p : participant).

#[export] Instance slot_eq_dec : EqDecision slot.
Proof. solve_decision. Defined.

Definition slot_obj (s : slot) : object :=
  match s with STh i => Thread i | SBuf c _ _ => Chan c end.

Definition fupd {A B} `{EqDecision A} (f : A -> B) (a : A) (b : B) : A -> B :=
  λ x, if decide (x = a) then b else f x.

(* ---- ownership graph ---- *)
Section graph_defs.
Variable (lv : endpoint -> Prop) (own : endpoint -> object) (ori : endpoint -> bool).

(* y is the parent of x *)
Definition parent_of (x y : object) : Prop :=
  ∃ e, lv e ∧
    ((own e = x ∧ ori e = true ∧ y = Chan (fst e)) ∨
     (Chan (fst e) = x ∧ ori e = false ∧ y = own e)).

(* e is the unique edge from x towards its parent *)
Definition up_edge (x : object) (e : endpoint) : Prop :=
  lv e ∧ ((own e = x ∧ ori e = true) ∨ (Chan (fst e) = x ∧ ori e = false)).

Definition graph_ok : Prop :=
  (∀ x, Acc (λ y x', parent_of x' y) x) ∧
  (∀ x e1 e2, up_edge x e1 -> up_edge x e2 -> e1 = e2).
End graph_defs.

(* ---- the global invariant ---- *)
Record Inv (es : list expr) (h : heap)
    (Δ : slot -> ctxE)
    (σsF : session -> gmap participant session_type)
    (bufsF : session -> bufsT participant participant sentryT)
    (own : endpoint -> object) (ori : endpoint -> bool) : Prop := {
  inv_thr : ∀ i e, es !! i = Some e -> rtyped (Δ (STh i)) ∅ e UnitT;
  inv_thr_none : ∀ i, es !! i = None -> Δ (STh i) = ∅;
  inv_sess : ∀ c, sbufs_typed (bufsF c) (σsF c);
  inv_live : ∀ c q, is_Some (h !! (c,q)) <-> is_Some (bufsF c !! q);
  inv_buf : ∀ c q p,
    (hbuf h c q p = None ∧ tbuf (bufsF c) q p = None ∧ Δ (SBuf c q p) = ∅) ∨
    (∃ buf tb, hbuf h c q p = Some buf ∧ tbuf (bufsF c) q p = Some tb ∧
               buf_typed (Δ (SBuf c q p)) buf tb);
  inv_own1 : ∀ s e σ, Δ s !! e = Some σ ->
    live h e ∧ σsF (fst e) !! snd e = Some σ ∧ own e = slot_obj s;
  inv_own2 : ∀ e, live h e -> ∃ s σ, Δ s !! e = Some σ;
  inv_disj : ∀ s1 s2, s1 ≠ s2 -> Δ s1 ##ₘ Δ s2;
  inv_graph : graph_ok (live h) own ori
}.

Definition inv (es : list expr) (h : heap) : Prop :=
  ∃ Δ σsF bufsF own ori, Inv es h Δ σsF bufsF own ori.

Definition head_redex (e0 : expr) : Prop :=
  (∃ e0', pure_step e0 e0') ∨
  (∃ q c p π i y, e0 = Send q (Val (ChanV (c,p) π)) i (Val y)) ∨
  (∃ q c p π, e0 = Recv q (Val (ChanV (c,p) π))) ∨
  (∃ c p π, e0 = Close (Val (ChanV (c,p) π))) ∨
  (∃ n (f : fin n -> expr) (fv : fin n -> val),
      e0 = Spawn n f ∧ ∀ p, f p = Val (fv p)).
(* BEGIN RA *)
From Stdlib Require Eqdep_dec.

Ltac RA_inj :=
  repeat match goal with
  | H : existT ?n _ = existT ?n _ |- _ =>
      apply (Eqdep_dec.inj_pair2_eq_dec nat PeanoNat.Nat.eq_dec) in H; subst
  end.
Ltac RA_inv H := inversion H; subst; RA_inj.

(* unfolding lemmas for the cofixpoint relabelT *)
Definition RA_frob (σ : session_type) : session_type :=
  match σ with
  | SendT n p ts ss => SendT n p ts ss
  | RecvT n p ts ss => RecvT n p ts ss
  | EndT => EndT
  end.
Lemma RA_frob_eq (σ : session_type) : σ = RA_frob σ.
Proof. destruct σ; reflexivity. Qed.
Lemma RA_relabel_Send π n p ts (ss : fin n -> session_type) :
  relabelT π (SendT n p ts ss) = SendT n (π p) ts (relabelT π ∘ ss).
Proof. rewrite (RA_frob_eq (relabelT π (SendT n p ts ss))). reflexivity. Qed.
Lemma RA_relabel_Recv π n p ts (ss : fin n -> session_type) :
  relabelT π (RecvT n p ts ss) = RecvT n (π p) ts (relabelT π ∘ ss).
Proof. rewrite (RA_frob_eq (relabelT π (RecvT n p ts ss))). reflexivity. Qed.
Lemma RA_relabel_End π : relabelT π EndT = EndT.
Proof. rewrite (RA_frob_eq (relabelT π EndT)). reflexivity. Qed.

(* equivalence on types: reflexivity, symmetry, transitivity.  The session level
   is proved through an inner cofix so that guardedness is accepted. *)
Lemma RA_type_refl (t : type) : t ≡ t.
Proof.
  revert t. cofix CH. intros t. destruct t.
  - constructor.
  - constructor.
  - constructor.
  - constructor; apply CH.
  - constructor; apply CH.
  - constructor. intros i. apply CH.
  - constructor; apply CH.
  - constructor; apply CH.
  - constructor. revert s. cofix S. intros s. destruct s.
    + constructor.
      * intros i. apply CH.
      * intros i. apply S.
    + constructor.
      * intros i. apply CH.
      * intros i. apply S.
    + constructor.
Qed.

Lemma RA_type_sym (t1 t2 : type) : t1 ≡ t2 -> t2 ≡ t1.
Proof.
  revert t1 t2. cofix CH. intros t1 t2 H. destruct H.
  - constructor.
  - constructor.
  - constructor.
  - constructor; apply CH; assumption.
  - constructor; apply CH; assumption.
  - constructor. intros i. apply CH. apply H.
  - constructor; apply CH; assumption.
  - constructor; apply CH; assumption.
  - constructor. revert s1 s2 H. cofix S. intros s1' s2' e. destruct e.
    + constructor.
    + constructor.
      * intros i. apply CH. apply H.
      * intros i. apply S. apply H0.
    + constructor.
      * intros i. apply CH. apply H.
      * intros i. apply S. apply H0.
Qed.

Lemma RA_type_trans (t1 t2 t3 : type) : t1 ≡ t2 -> t2 ≡ t3 -> t1 ≡ t3.
Proof.
  revert t1 t2 t3. cofix CH. intros t1 t2 t3 H1 H2.
  destruct H1; RA_inv H2.
  - constructor.
  - constructor.
  - constructor.
  - constructor; eauto.
  - constructor; eauto.
  - constructor. intros i. eapply CH; eauto.
  - constructor; eauto.
  - constructor; eauto.
  - constructor.
    clear H2. revert s1 s2 s3 H H1. cofix S. intros s1' s2' s3' e1 e2.
    destruct e1; RA_inv e2.
    + constructor.
    + constructor.
      * intros i. eapply CH; eauto.
      * intros i. eapply S; eauto.
    + constructor.
      * intros i. eapply CH; eauto.
      * intros i. eapply S; eauto.
Qed.

Lemma session_equiv_refl (σ : session_type) : σ ≡ σ.
Proof.
  pose proof (RA_type_refl (ChanT σ)) as H. inversion H. assumption.
Qed.
Lemma type_equiv_refl (t : type) : t ≡ t.
Proof. apply RA_type_refl. Qed.
Lemma session_equiv_sym (σ1 σ2 : session_type) : σ1 ≡ σ2 -> σ2 ≡ σ1.
Proof.
  intros H. pose proof (RA_type_sym (ChanT σ1) (ChanT σ2) (teq_ChanT _ _ H)) as H'.
  inversion H'. assumption.
Qed.
Lemma type_equiv_sym (t1 t2 : type) : t1 ≡ t2 -> t2 ≡ t1.
Proof. apply RA_type_sym. Qed.
Lemma session_equiv_trans (σ1 σ2 σ3 : session_type) : σ1 ≡ σ2 -> σ2 ≡ σ3 -> σ1 ≡ σ3.
Proof.
  intros H1 H2.
  pose proof (RA_type_trans (ChanT σ1) (ChanT σ2) (ChanT σ3) (teq_ChanT _ _ H1) (teq_ChanT _ _ H2)) as H'.
  inversion H'. assumption.
Qed.
Lemma type_equiv_trans (t1 t2 t3 : type) : t1 ≡ t2 -> t2 ≡ t3 -> t1 ≡ t3.
Proof. apply RA_type_trans. Qed.

Lemma RA_relabelT_proper_aux π (σ1 σ2 τ1 τ2 : session_type) :
  σ1 ≡ σ2 -> τ1 = relabelT π σ1 -> τ2 = relabelT π σ2 -> τ1 ≡ τ2.
Proof.
  revert σ1 σ2 τ1 τ2. cofix CH. intros σ1 σ2 τ1 τ2 H E1 E2.
  destruct H.
  - rewrite RA_relabel_End in E1, E2. subst. constructor.
  - rewrite RA_relabel_Send in E1, E2. subst. constructor.
    + assumption.
    + intros i. eapply CH; [apply H0|reflexivity|reflexivity].
  - rewrite RA_relabel_Recv in E1, E2. subst. constructor.
    + assumption.
    + intros i. eapply CH; [apply H0|reflexivity|reflexivity].
Qed.

Lemma relabelT_proper π (σ1 σ2 : session_type) : σ1 ≡ σ2 -> relabelT π σ1 ≡ relabelT π σ2.
Proof. intros H. eapply RA_relabelT_proper_aux; [exact H|reflexivity|reflexivity]. Qed.

Lemma RA_relabelT_comp_aux π1 π2 (σ : session_type) (τ1 τ2 : session_type) :
  τ1 = relabelT π1 (relabelT π2 σ) -> τ2 = relabelT (π1 ∘ π2) σ -> τ1 ≡ τ2.
Proof.
  revert σ τ1 τ2. cofix CH. intros σ τ1 τ2 E1 E2.
  destruct σ.
  - rewrite RA_relabel_Send, RA_relabel_Send in E1. rewrite RA_relabel_Send in E2. subst.
    constructor.
    + intros i. apply type_equiv_refl.
    + intros i. eapply CH; reflexivity.
  - rewrite RA_relabel_Recv, RA_relabel_Recv in E1. rewrite RA_relabel_Recv in E2. subst.
    constructor.
    + intros i. apply type_equiv_refl.
    + intros i. eapply CH; reflexivity.
  - rewrite RA_relabel_End, RA_relabel_End in E1. rewrite RA_relabel_End in E2. subst.
    constructor.
Qed.

Lemma relabelT_comp π1 π2 (σ : session_type) :
  relabelT π1 (relabelT π2 σ) ≡ relabelT (π1 ∘ π2) σ.
Proof. eapply RA_relabelT_comp_aux; reflexivity. Qed.

Lemma RA_relabelT_id_aux (σ : session_type) (τ : session_type) :
  τ = relabelT id σ -> τ ≡ σ.
Proof.
  revert σ τ. cofix CH. intros σ τ E.
  destruct σ.
  - rewrite RA_relabel_Send in E. subst. constructor.
    + intros i. apply type_equiv_refl.
    + intros i. eapply CH; reflexivity.
  - rewrite RA_relabel_Recv in E. subst. constructor.
    + intros i. apply type_equiv_refl.
    + intros i. eapply CH; reflexivity.
  - rewrite RA_relabel_End in E. subst. constructor.
Qed.

Lemma relabelT_id (σ : session_type) : relabelT id σ ≡ σ.
Proof. eapply RA_relabelT_id_aux; reflexivity. Qed.

Lemma unrestricted_proper (t t' : type) : unrestricted t -> t ≡ t' -> unrestricted t'.
Proof.
  revert t t'. cofix CH. intros t t' Hu He.
  destruct He.
  - constructor.
  - constructor.
  - constructor.
  - RA_inv Hu. apply Pair_unrestricted; [eapply CH; [apply H3|apply H]|eapply CH; [apply H4|apply H0]].
  - RA_inv Hu. apply Sum_unrestricted; [eapply CH; [apply H3|apply H]|eapply CH; [apply H4|apply H0]].
  - RA_inv Hu. apply SumN_unrestricted. intros i. eapply CH; [apply H1|apply H].
  - inversion Hu.
  - constructor.
  - inversion Hu.
Qed.

Lemma RA_send_bwd (a b : session_type) : a ≡ b -> ∀ n p (t : fin n -> type) (r : fin n -> session_type),
  b = SendT n p t r -> ∃ (t1 : fin n -> type) (f1 : fin n -> session_type), a = SendT n p t1 f1 ∧ t1 ≡ t ∧ f1 ≡ r.
Proof.
  intros H n p t r E. destruct H; RA_inv E.
  eexists _, _. split; [reflexivity|]. split; assumption.
Qed.
Lemma RA_send_fwd (a b : session_type) : a ≡ b -> ∀ n p (t : fin n -> type) (r : fin n -> session_type),
  a = SendT n p t r -> ∃ (t1 : fin n -> type) (f1 : fin n -> session_type), b = SendT n p t1 f1 ∧ t ≡ t1 ∧ r ≡ f1.
Proof.
  intros H n p t r E. destruct H; RA_inv E.
  eexists _, _. split; [reflexivity|]. split; assumption.
Qed.
Lemma RA_recv_bwd (a b : session_type) : a ≡ b -> ∀ n p (t : fin n -> type) (r : fin n -> session_type),
  b = RecvT n p t r -> ∃ (t1 : fin n -> type) (f1 : fin n -> session_type), a = RecvT n p t1 f1 ∧ t1 ≡ t ∧ f1 ≡ r.
Proof.
  intros H n p t r E. destruct H; RA_inv E.
  eexists _, _. split; [reflexivity|]. split; assumption.
Qed.
Lemma RA_recv_fwd (a b : session_type) : a ≡ b -> ∀ n p (t : fin n -> type) (r : fin n -> session_type),
  a = RecvT n p t r -> ∃ (t1 : fin n -> type) (f1 : fin n -> session_type), b = RecvT n p t1 f1 ∧ t ≡ t1 ∧ r ≡ f1.
Proof.
  intros H n p t r E. destruct H; RA_inv E.
  eexists _, _. split; [reflexivity|]. split; assumption.
Qed.

Lemma chan_send_inv π (τ σ : session_type) n p (t : fin n -> type) (r : fin n -> session_type) :
  relabelT π τ ≡ σ -> τ ≡ SendT n p t r ->
  ∃ (ts : fin n -> type) (ss : fin n -> session_type),
    σ = SendT n (π p) ts ss ∧ (∀ i, ts i ≡ t i) ∧ (∀ i, relabelT π (r i) ≡ ss i).
Proof.
  intros H1 H2.
  destruct (RA_send_bwd _ _ H2 n p t r eq_refl) as (t1 & f1 & -> & Ht & Hf).
  rewrite RA_relabel_Send in H1.
  destruct (RA_send_fwd _ _ H1 n (π p) t1 (relabelT π ∘ f1) eq_refl) as (t2 & f2 & -> & Ht2 & Hf2).
  exists t2, f2. split; [reflexivity|]. split.
  - intros i. eapply type_equiv_trans; [apply type_equiv_sym, Ht2|]. apply Ht.
  - intros i. eapply session_equiv_trans; [|apply Hf2].
    apply relabelT_proper. apply session_equiv_sym. apply Hf.
Qed.

Lemma chan_recv_inv π (τ σ : session_type) n p (t : fin n -> type) (r : fin n -> session_type) :
  relabelT π τ ≡ σ -> τ ≡ RecvT n p t r ->
  ∃ (ts : fin n -> type) (ss : fin n -> session_type),
    σ = RecvT n (π p) ts ss ∧ (∀ i, ts i ≡ t i) ∧ (∀ i, relabelT π (r i) ≡ ss i).
Proof.
  intros H1 H2.
  destruct (RA_recv_bwd _ _ H2 n p t r eq_refl) as (t1 & f1 & -> & Ht & Hf).
  rewrite RA_relabel_Recv in H1.
  destruct (RA_recv_fwd _ _ H1 n (π p) t1 (relabelT π ∘ f1) eq_refl) as (t2 & f2 & -> & Ht2 & Hf2).
  exists t2, f2. split; [reflexivity|]. split.
  - intros i. eapply type_equiv_trans; [apply type_equiv_sym, Ht2|]. apply Ht.
  - intros i. eapply session_equiv_trans; [|apply Hf2].
    apply relabelT_proper. apply session_equiv_sym. apply Hf.
Qed.

Lemma chan_end_inv π (τ σ : session_type) :
  relabelT π τ ≡ σ -> τ ≡ EndT -> σ = EndT.
Proof.
  intros H1 H2. inversion H2; subst. rewrite RA_relabel_End in H1. inversion H1. reflexivity.
Qed.
(* END RA *)
(* BEGIN RBI *)
Ltac RBI_destr :=
  repeat match goal with
  | H : ∃ _, _ |- _ => destruct H
  | H : _ ∧ _ |- _ => destruct H
  end.

Ltac RBI_fin :=
  repeat (match goal with |- _ ∧ _ => split end);
  first [ reflexivity | eassumption | apply type_equiv_refl
        | (eapply type_equiv_trans; eassumption) ].


Lemma rtyped_inv_Val Δ Γ v t : rtyped Δ Γ (Val v) t -> Γunrestricted Γ ∧ vtyped Δ v t.
Proof.
  intros H. remember (Val v) as e0 eqn:He. induction H; try discriminate He.
  - inversion He; subst. split; done.
  - subst. destruct (IHrtyped eq_refl) as [? ?]. split; [done|]. eapply VIso; eassumption.
Qed.

Lemma rtyped_inv_Var Δ Γ x t : rtyped Δ Γ (Var x) t ->
  ∃ Γ0 t0, Δ = ∅ ∧ Γ = Γ0 ∪ {[ x := t0 ]} ∧ Γ0 !! x = None ∧ Γunrestricted Γ0 ∧ t0 ≡ t.
Proof.
  intros H. remember (Var x) as e0 eqn:He. induction H; try discriminate He.
  - inversion He; subst. eexists _, _. RBI_fin.
  - subst. pose proof (IHrtyped eq_refl) as IH; RBI_destr.
    eexists _, _. RBI_fin.
Qed.

Lemma rtyped_inv_Inj Δ Γ b e t : rtyped Δ Γ (Inj b e) t -> False.
Proof.
  intros H. remember (Inj b e) as e0 eqn:He. induction H; try discriminate He.
  subst. by apply IHrtyped.
Qed.

Lemma rtyped_inv_Pair Δ Γ e1 e2 t : rtyped Δ Γ (Pair e1 e2) t ->
  ∃ Δ1 Δ2 Γ1 Γ2 t1 t2, Δ = Δ1 ∪ Δ2 ∧ Γ = Γ1 ∪ Γ2 ∧ Δ1 ##ₘ Δ2 ∧ disj Γ1 Γ2 ∧
    rtyped Δ1 Γ1 e1 t1 ∧ rtyped Δ2 Γ2 e2 t2 ∧ PairT t1 t2 ≡ t.
Proof.
  intros H. remember (Pair e1 e2) as e0 eqn:He. induction H; try discriminate He.
  - inversion He; subst. eexists _, _, _, _, _, _. RBI_fin.
  - subst. pose proof (IHrtyped eq_refl) as IH; RBI_destr.
    eexists _, _, _, _, _, _. RBI_fin.
Qed.

Lemma rtyped_inv_App Δ Γ e1 e2 t : rtyped Δ Γ (App e1 e2) t ->
  ∃ Δ1 Δ2 Γ1 Γ2 t1 t2, Δ = Δ1 ∪ Δ2 ∧ Γ = Γ1 ∪ Γ2 ∧ Δ1 ##ₘ Δ2 ∧ disj Γ1 Γ2 ∧
    rtyped Δ1 Γ1 e1 (FunT t1 t2) ∧ rtyped Δ2 Γ2 e2 t1 ∧ t2 ≡ t.
Proof.
  intros H. remember (App e1 e2) as e0 eqn:He. induction H; try discriminate He.
  - inversion He; subst. eexists _, _, _, _, _, _. RBI_fin.
  - subst. pose proof (IHrtyped eq_refl) as IH; RBI_destr.
    eexists _, _, _, _, _, _. RBI_fin.
Qed.

Lemma rtyped_inv_UApp Δ Γ e1 e2 t : rtyped Δ Γ (UApp e1 e2) t ->
  ∃ Δ1 Δ2 Γ1 Γ2 t1 t2, Δ = Δ1 ∪ Δ2 ∧ Γ = Γ1 ∪ Γ2 ∧ Δ1 ##ₘ Δ2 ∧ disj Γ1 Γ2 ∧
    rtyped Δ1 Γ1 e1 (UFunT t1 t2) ∧ rtyped Δ2 Γ2 e2 t1 ∧ t2 ≡ t.
Proof.
  intros H. remember (UApp e1 e2) as e0 eqn:He. induction H; try discriminate He.
  - inversion He; subst. eexists _, _, _, _, _, _. RBI_fin.
  - subst. pose proof (IHrtyped eq_refl) as IH; RBI_destr.
    eexists _, _, _, _, _, _. RBI_fin.
Qed.

Lemma rtyped_inv_Lam Δ Γ x e t : rtyped Δ Γ (Lam x e) t ->
  ∃ t1 t2, Γ !! x = None ∧ rtyped Δ (Γ ∪ {[ x := t1 ]}) e t2 ∧ FunT t1 t2 ≡ t.
Proof.
  intros H. remember (Lam x e) as e0 eqn:He. induction H; try discriminate He.
  - inversion He; subst. eexists _, _. RBI_fin.
  - subst. pose proof (IHrtyped eq_refl) as IH; RBI_destr.
    eexists _, _. RBI_fin.
Qed.

Lemma rtyped_inv_ULam Δ Γ x e t : rtyped Δ Γ (ULam x e) t ->
  ∃ t1 t2, Δ = ∅ ∧ Γ !! x = None ∧ Γunrestricted Γ ∧
    rtyped ∅ (Γ ∪ {[ x := t1 ]}) e t2 ∧ UFunT t1 t2 ≡ t.
Proof.
  intros H. remember (ULam x e) as e0 eqn:He. induction H; try discriminate He.
  - inversion He; subst. eexists _, _. RBI_fin.
  - subst. pose proof (IHrtyped eq_refl) as IH; RBI_destr.
    eexists _, _. RBI_fin.
Qed.

Lemma rtyped_inv_Send Δ Γ p e1 i e2 t : rtyped Δ Γ (Send p e1 i e2) t ->
  ∃ Δ1 Δ2 Γ1 Γ2 n (ts : fin n -> type) (r : fin n -> session_type) (j : fin n),
    Δ = Δ1 ∪ Δ2 ∧ Γ = Γ1 ∪ Γ2 ∧ Δ1 ##ₘ Δ2 ∧ disj Γ1 Γ2 ∧ i = fin_to_nat j ∧
    rtyped Δ1 Γ1 e1 (ChanT (SendT n p ts r)) ∧ rtyped Δ2 Γ2 e2 (ts j) ∧
    ChanT (r j) ≡ t.
Proof.
  intros H. remember (Send p e1 i e2) as e0 eqn:He. induction H; try discriminate He.
  - inversion He; subst. eexists _, _, _, _, _, _, _, _. RBI_fin.
  - subst. pose proof (IHrtyped eq_refl) as IH; RBI_destr.
    eexists _, _, _, _, _, _, _, _. RBI_fin.
Qed.

Lemma rtyped_inv_Recv Δ Γ p e t : rtyped Δ Γ (Recv p e) t ->
  ∃ n (ts : fin n -> type) (r : fin n -> session_type),
    rtyped Δ Γ e (ChanT (RecvT n p ts r)) ∧
    SumNT n (λ i, PairT (ChanT (r i)) (ts i)) ≡ t.
Proof.
  intros H. remember (Recv p e) as e0 eqn:He. induction H; try discriminate He.
  - inversion He; subst. eexists _, _, _. RBI_fin.
  - subst. pose proof (IHrtyped eq_refl) as IH; RBI_destr.
    eexists _, _, _. RBI_fin.
Qed.

Lemma rtyped_inv_Let Δ Γ x e1 e2 t : rtyped Δ Γ (Let x e1 e2) t ->
  ∃ Δ1 Δ2 Γ1 Γ2 t1 t2, Δ = Δ1 ∪ Δ2 ∧ Γ = Γ1 ∪ Γ2 ∧ Δ1 ##ₘ Δ2 ∧ disj Γ1 Γ2 ∧
    Γ2 !! x = None ∧ rtyped Δ1 Γ1 e1 t1 ∧ rtyped Δ2 (Γ2 ∪ {[ x := t1 ]}) e2 t2 ∧ t2 ≡ t.
Proof.
  intros H. remember (Let x e1 e2) as e0 eqn:He. induction H; try discriminate He.
  - inversion He; subst. eexists _, _, _, _, _, _. RBI_fin.
  - subst. pose proof (IHrtyped eq_refl) as IH; RBI_destr.
    eexists _, _, _, _, _, _. RBI_fin.
Qed.

Lemma rtyped_inv_LetUnit Δ Γ e1 e2 t : rtyped Δ Γ (LetUnit e1 e2) t ->
  ∃ Δ1 Δ2 Γ1 Γ2 t', Δ = Δ1 ∪ Δ2 ∧ Γ = Γ1 ∪ Γ2 ∧ Δ1 ##ₘ Δ2 ∧ disj Γ1 Γ2 ∧
    rtyped Δ1 Γ1 e1 UnitT ∧ rtyped Δ2 Γ2 e2 t' ∧ t' ≡ t.
Proof.
  intros H. remember (LetUnit e1 e2) as e0 eqn:He. induction H; try discriminate He.
  - inversion He; subst. eexists _, _, _, _, _. RBI_fin.
  - subst. pose proof (IHrtyped eq_refl) as IH; RBI_destr.
    eexists _, _, _, _, _. RBI_fin.
Qed.

Lemma rtyped_inv_LetProd Δ Γ x1 x2 e1 e2 t : rtyped Δ Γ (LetProd x1 x2 e1 e2) t ->
  ∃ Δ1 Δ2 Γ1 Γ2 t11 t12 t2, Δ = Δ1 ∪ Δ2 ∧ Γ = Γ1 ∪ Γ2 ∧ Δ1 ##ₘ Δ2 ∧ disj Γ1 Γ2 ∧
    x1 ≠ x2 ∧ Γ2 !! x1 = None ∧ Γ2 !! x2 = None ∧
    rtyped Δ1 Γ1 e1 (PairT t11 t12) ∧
    rtyped Δ2 (Γ2 ∪ {[ x1 := t11 ]} ∪ {[ x2 := t12 ]}) e2 t2 ∧ t2 ≡ t.
Proof.
  intros H. remember (LetProd x1 x2 e1 e2) as e0 eqn:He. induction H; try discriminate He.
  - inversion He; subst. eexists _, _, _, _, _, _, _. RBI_fin.
  - subst. pose proof (IHrtyped eq_refl) as IH; RBI_destr.
    eexists _, _, _, _, _, _, _. RBI_fin.
Qed.

Lemma rtyped_inv_MatchVoid Δ Γ e t : rtyped Δ Γ (MatchVoid e) t -> rtyped Δ Γ e VoidT.
Proof.
  intros H. remember (MatchVoid e) as e0 eqn:He. induction H; try discriminate He.
  - inversion He; subst. done.
  - subst. by apply IHrtyped.
Qed.

Lemma rtyped_inv_MatchSum Δ Γ e1 x eL eR t : rtyped Δ Γ (MatchSum e1 x eL eR) t ->
  ∃ Δ1 Δ2 Γ1 Γ2 tL tR t', Δ = Δ1 ∪ Δ2 ∧ Γ = Γ1 ∪ Γ2 ∧ Δ1 ##ₘ Δ2 ∧ disj Γ1 Γ2 ∧
    Γ2 !! x = None ∧ rtyped Δ1 Γ1 e1 (SumT tL tR) ∧
    rtyped Δ2 (Γ2 ∪ {[ x := tL ]}) eL t' ∧ rtyped Δ2 (Γ2 ∪ {[ x := tR ]}) eR t' ∧ t' ≡ t.
Proof.
  intros H. remember (MatchSum e1 x eL eR) as e0 eqn:He. induction H; try discriminate He.
  - inversion He; subst. eexists _, _, _, _, _, _, _. RBI_fin.
  - subst. pose proof (IHrtyped eq_refl) as IH; RBI_destr.
    eexists _, _, _, _, _, _, _. RBI_fin.
Qed.

Lemma rtyped_inv_InjN Δ Γ i e t : rtyped Δ Γ (InjN i e) t ->
  ∃ n (f : fin n -> type) (j : fin n), i = fin_to_nat j ∧ rtyped Δ Γ e (f j) ∧ SumNT n f ≡ t.
Proof.
  intros H. remember (InjN i e) as e0 eqn:He. induction H; try discriminate He.
  - inversion He; subst. eexists _, _, _. RBI_fin.
  - subst. pose proof (IHrtyped eq_refl) as IH; RBI_destr.
    eexists _, _, _. RBI_fin.
Qed.

Lemma rtyped_inv_MatchSumN Δ Γ n e fc t : rtyped Δ Γ (MatchSumN n e fc) t ->
  ∃ Δ1 Δ2 Γ1 Γ2 t' (f : fin n -> type), Δ = Δ1 ∪ Δ2 ∧ Γ = Γ1 ∪ Γ2 ∧ Δ1 ##ₘ Δ2 ∧
    disj Γ1 Γ2 ∧ (n = 0 -> Γ2 = ∅) ∧ (n = 0 -> Δ2 = ∅) ∧
    rtyped Δ1 Γ1 e (SumNT n f) ∧ (∀ i, rtyped Δ2 Γ2 (fc i) (FunT (f i) t')) ∧ t' ≡ t.
Proof.
  intros H. remember (MatchSumN n e fc) as e0 eqn:He. induction H; try discriminate He.
  - inversion He; subst. eexists _, _, _, _, _, _. RBI_fin.
  - subst. pose proof (IHrtyped eq_refl) as IH; RBI_destr.
    eexists _, _, _, _, _, _. RBI_fin.
Qed.

Lemma rtyped_inv_If Δ Γ e1 e2 e3 t : rtyped Δ Γ (If e1 e2 e3) t ->
  ∃ Δ1 Δ2 Γ1 Γ2 t', Δ = Δ1 ∪ Δ2 ∧ Γ = Γ1 ∪ Γ2 ∧ Δ1 ##ₘ Δ2 ∧ disj Γ1 Γ2 ∧
    rtyped Δ1 Γ1 e1 NatT ∧ rtyped Δ2 Γ2 e2 t' ∧ rtyped Δ2 Γ2 e3 t' ∧ t' ≡ t.
Proof.
  intros H. remember (If e1 e2 e3) as e0 eqn:He. induction H; try discriminate He.
  - inversion He; subst. eexists _, _, _, _, _. RBI_fin.
  - subst. pose proof (IHrtyped eq_refl) as IH; RBI_destr.
    eexists _, _, _, _, _. RBI_fin.
Qed.

Lemma rtyped_inv_Spawn Δ Γ n (f : fin n -> expr) t : rtyped Δ Γ (Spawn n f) t ->
  ∃ (σs : fin (S n) -> session_type) (fΔ : fin n -> ctxE) (fΓ : fin n -> envT),
    consistent (S n) σs ∧ disj_union n Γ fΓ ∧ dunion n Δ fΔ ∧
    (∀ p, rtyped (fΔ p) (fΓ p) (f p) (FunT (ChanT (σs (FS p))) UnitT)) ∧
    ChanT (σs 0%fin) ≡ t.
Proof.
  intros H. remember (Spawn n f) as e0 eqn:He. induction H; try discriminate He.
  - inversion He; subst. eexists _, _, _. RBI_fin.
  - subst. pose proof (IHrtyped eq_refl) as IH; RBI_destr.
    eexists _, _, _. RBI_fin.
Qed.

Lemma rtyped_inv_Close Δ Γ e t : rtyped Δ Γ (Close e) t ->
  rtyped Δ Γ e (ChanT EndT) ∧ UnitT ≡ t.
Proof.
  intros H. remember (Close e) as e0 eqn:He. induction H; try discriminate He.
  - inversion He; subst. split; [done|apply type_equiv_refl].
  - subst. destruct (IHrtyped eq_refl) as [? ?]. split; [done|]. eapply type_equiv_trans; eassumption.
Qed.

Lemma rtyped_inv_Relabel Δ Γ π e t : rtyped Δ Γ (Relabel π e) t ->
  ∃ σ, rtyped Δ Γ e (ChanT (relabelT π σ)) ∧ ChanT σ ≡ t.
Proof.
  intros H. remember (Relabel π e) as e0 eqn:He. induction H; try discriminate He.
  - inversion He; subst. eexists _. RBI_fin.
  - subst. pose proof (IHrtyped eq_refl) as IH; RBI_destr.
    eexists _. RBI_fin.
Qed.
(* END RBI *)
(* BEGIN RB0 *)
Ltac RB0_ex :=
  repeat match goal with
  | H3 : existT _ _ = existT _ _ |- _ =>
      apply (Eqdep_dec.inj_pair2_eq_dec _ Nat.eq_dec) in H3; subst
  end.


Lemma RB0_teq_inv_Unit t : t ≡ UnitT -> t = UnitT.
Proof. intros H. inversion H; subst; reflexivity. Qed.
Lemma RB0_teq_inv_Nat t : t ≡ NatT -> t = NatT.
Proof. intros H. inversion H; subst; reflexivity. Qed.
Lemma RB0_teq_inv_Void t : t ≡ VoidT -> t = VoidT.
Proof. intros H. inversion H; subst; reflexivity. Qed.
Lemma RB0_teq_inv_Pair t a b : t ≡ PairT a b -> ∃ a' b', t = PairT a' b' ∧ a' ≡ a ∧ b' ≡ b.
Proof. intros H. inversion H; subst. eauto. Qed.
Lemma RB0_teq_inv_Sum t a b : t ≡ SumT a b -> ∃ a' b', t = SumT a' b' ∧ a' ≡ a ∧ b' ≡ b.
Proof. intros H. inversion H; subst. eauto. Qed.
Lemma RB0_teq_inv_Fun t a b : t ≡ FunT a b -> ∃ a' b', t = FunT a' b' ∧ a' ≡ a ∧ b' ≡ b.
Proof. intros H. inversion H; subst. eauto. Qed.
Lemma RB0_teq_inv_UFun t a b : t ≡ UFunT a b -> ∃ a' b', t = UFunT a' b' ∧ a' ≡ a ∧ b' ≡ b.
Proof. intros H. inversion H; subst. eauto. Qed.
Lemma RB0_teq_inv_SumN t n (f : fin n -> type) : t ≡ SumNT n f -> ∃ f', t = SumNT n f' ∧ f' ≡ f.
Proof.
  intros H. inversion H; subst.
  RB0_ex.
  eauto.
Qed.
Lemma RB0_teq_inv_Chan t s : t ≡ ChanT s -> ∃ s', t = ChanT s' ∧ s' ≡ s.
Proof. intros H. inversion H; subst. eauto. Qed.

Lemma vtyped_unrestricted_empty Δ v t : vtyped Δ v t -> unrestricted t -> Δ = ∅.
Proof.
  induction 1; intros Hu; try reflexivity.
  - inversion Hu; subst. erewrite IHvtyped1, IHvtyped2 by assumption. apply left_id_L; apply _.
  - inversion Hu; subst. RB0_ex. apply IHvtyped. done.
  - inversion Hu.
  - inversion Hu.
  - apply IHvtyped. eapply unrestricted_proper; [exact Hu|]. by apply type_equiv_sym.
Qed.

Lemma unit_val_inv Δ v : vtyped Δ v UnitT -> v = UnitV ∧ Δ = ∅.
Proof.
  intros H. remember UnitT as t0 eqn:Ht. revert Ht. induction H; intros Ht; try discriminate Ht.
  - done.
  - subst. apply RB0_teq_inv_Unit in H as ->. by apply IHvtyped.
Qed.

Lemma rtyped_unit_val Δ v t : rtyped Δ ∅ (Val v) t -> t ≡ UnitT -> v = UnitV.
Proof.
  intros H Ht. apply rtyped_inv_Val in H as [_ H].
  eapply unit_val_inv. eapply VIso; eassumption.
Qed.

Lemma vtyped_nat_inv Δ v : vtyped Δ v NatT -> ∃ n, v = NatV n ∧ Δ = ∅.
Proof.
  intros H. remember NatT as t0 eqn:Ht. revert Ht. induction H; intros Ht; try discriminate Ht.
  - eauto.
  - subst. apply RB0_teq_inv_Nat in H as ->. by apply IHvtyped.
Qed.

Lemma vtyped_pair_inv Δ v t1 t2 : vtyped Δ v (PairT t1 t2) ->
  ∃ v1 v2 Δ1 Δ2, v = PairV v1 v2 ∧ Δ = Δ1 ∪ Δ2 ∧ Δ1 ##ₘ Δ2 ∧
    vtyped Δ1 v1 t1 ∧ vtyped Δ2 v2 t2.
Proof.
  intros H. remember (PairT t1 t2) as t0 eqn:Ht. revert t1 t2 Ht.
  induction H; intros t1' t2' Ht; try discriminate Ht.
  - injection Ht as <- <-. eauto 10.
  - subst. apply RB0_teq_inv_Pair in H as (a & b & -> & Ha & Hb).
    destruct (IHvtyped a b eq_refl) as (v1 & v2 & Δ1 & Δ2 & -> & -> & Hd & H1 & H2).
    exists v1, v2, Δ1, Δ2. do 3 (split; [done|]). split.
    + eapply VIso; eassumption.
    + eapply VIso; eassumption.
Qed.

Lemma vtyped_fun_inv Δ v t1 t2 : vtyped Δ v (FunT t1 t2) ->
  ∃ x e t1' t2', v = FunV x e ∧ t1 ≡ t1' ∧ t2' ≡ t2 ∧ rtyped Δ {[ x := t1' ]} e t2'.
Proof.
  intros H. remember (FunT t1 t2) as t0 eqn:Ht. revert t1 t2 Ht.
  induction H; intros t1' t2' Ht; try discriminate Ht.
  - injection Ht as <- <-. eexists _, _, _, _. repeat split; try apply type_equiv_refl; done.
  - subst. apply RB0_teq_inv_Fun in H as (a & b & -> & Ha & Hb).
    destruct (IHvtyped a b eq_refl) as (x & e & a' & b' & -> & Ha' & Hb' & Hr).
    exists x, e, a', b'. repeat split; try done.
    + eapply type_equiv_trans; [by apply type_equiv_sym|done].
    + eapply type_equiv_trans; done.
Qed.

Lemma vtyped_ufun_inv Δ v t1 t2 : vtyped Δ v (UFunT t1 t2) ->
  ∃ x e t1' t2', v = UFunV x e ∧ Δ = ∅ ∧ t1 ≡ t1' ∧ t2' ≡ t2 ∧
    rtyped ∅ {[ x := t1' ]} e t2'.
Proof.
  intros H. remember (UFunT t1 t2) as t0 eqn:Ht. revert t1 t2 Ht.
  induction H; intros t1' t2' Ht; try discriminate Ht.
  - injection Ht as <- <-. eexists _, _, _, _. repeat split; try apply type_equiv_refl; done.
  - subst. apply RB0_teq_inv_UFun in H as (a & b & -> & Ha & Hb).
    destruct (IHvtyped a b eq_refl) as (x & e & a' & b' & -> & -> & Ha' & Hb' & Hr).
    exists x, e, a', b'. repeat split; try done.
    + eapply type_equiv_trans; [by apply type_equiv_sym|done].
    + eapply type_equiv_trans; done.
Qed.

Lemma vtyped_sumN_inv Δ v n (f : fin n -> type) : vtyped Δ v (SumNT n f) ->
  ∃ (i : fin n) v', v = InjNV (fin_to_nat i) v' ∧ vtyped Δ v' (f i).
Proof.
  intros H. remember (SumNT n f) as t0 eqn:Ht. revert n f Ht.
  induction H; intros n0 f0 Ht; try discriminate Ht.
  - inversion Ht; subst. RB0_ex. eauto.
  - subst. apply RB0_teq_inv_SumN in H as (f' & -> & Hf).
    destruct (IHvtyped n0 f' eq_refl) as (i & v' & -> & Hv).
    exists i, v'. split; [done|]. eapply VIso; [apply Hf|done].
Qed.

Lemma vtyped_chan_inv Δ v τ' : vtyped Δ v (ChanT τ') ->
  ∃ c q π σ τ, v = ChanV (c,q) π ∧ Δ = {[ (c,q) := σ ]} ∧ relabelT π τ ≡ σ ∧ τ ≡ τ'.
Proof.
  intros H. remember (ChanT τ') as t0 eqn:Ht. revert τ' Ht.
  induction H; intros τ'' Ht; try discriminate Ht.
  - injection Ht as <-. eexists _, _, _, _, _. repeat split; try done. apply session_equiv_refl.
  - subst. apply RB0_teq_inv_Chan in H as (s' & -> & Hs).
    destruct (IHvtyped s' eq_refl) as (c & q & π & σ & τ & -> & -> & H1 & H2).
    exists c, q, π, σ, τ. repeat split; try done. eapply session_equiv_trans; done.
Qed.

Lemma vtyped_void_inv Δ v : vtyped Δ v VoidT -> False.
Proof.
  intros H. remember VoidT as t0 eqn:Ht. revert Ht. induction H; intros Ht; try discriminate Ht.
  subst. apply RB0_teq_inv_Void in H as ->. by apply IHvtyped.
Qed.

Lemma vtyped_sum_inv Δ v t1 t2 : vtyped Δ v (SumT t1 t2) -> False.
Proof.
  intros H. remember (SumT t1 t2) as t0 eqn:Ht. revert t1 t2 Ht.
  induction H; intros t1' t2' Ht; try discriminate Ht.
  subst. apply RB0_teq_inv_Sum in H as (a & b & -> & _ & _).
  by apply (IHvtyped a b).
Qed.
(* END RB0 *)
(* BEGIN RB1 *)
(* ---- small environment / map helpers ---- *)
Lemma RB1_unr_env_empty : Γunrestricted (∅ : envT).
Proof. intros y t Hy. by rewrite lookup_empty in Hy. Qed.

Lemma RB1_disj_empty : disj (∅ : envT) ∅.
Proof. intros i t1 t2 H1. by rewrite lookup_empty in H1. Qed.

Lemma RB1_unr_delete (Γ : envT) y : Γunrestricted Γ -> Γunrestricted (delete y Γ).
Proof. intros HG z t Hz. apply lookup_delete_Some in Hz as [_ Hz]. by eapply HG. Qed.

Lemma RB1_disj_delete (Γ1 Γ2 : envT) y : disj Γ1 Γ2 -> disj (delete y Γ1) (delete y Γ2).
Proof.
  intros HD i t1 t2 H1 H2.
  apply lookup_delete_Some in H1 as [_ H1]. apply lookup_delete_Some in H2 as [_ H2].
  by eapply HD.
Qed.

Lemma RB1_env_union_empty (Γ1 Γ2 : envT) : (∅ : envT) = Γ1 ∪ Γ2 -> Γ1 = ∅ ∧ Γ2 = ∅.
Proof.
  intros H. symmetry in H. pose proof (map_positive_l _ _ H) as ->.
  split; [done|]. by rewrite (left_id ∅ (∪)) in H.
Qed.

Lemma RB1_delete_ins (Γ : envT) y x t : y ≠ x ->
  delete y (Γ ∪ {[ x := t ]}) = delete y Γ ∪ {[ x := t ]}.
Proof. intros Hne. by rewrite delete_union, delete_singleton_ne. Qed.

Lemma RB1_ins_lookup_ne (Γ : envT) y x t : y ≠ x -> (Γ ∪ {[ x := t ]}) !! y = Γ !! y.
Proof. intros Hne. rewrite lookup_union_l; [done|]. by apply lookup_singleton_ne. Qed.

Lemma RB1_du_none n Γ (fΓ : fin n -> envT) y p :
  disj_union n Γ fΓ -> Γ !! y = None -> fΓ p !! y = None.
Proof.
  intros Hdu Hy. destruct (fΓ p !! y) as [t|] eqn:E; [|done].
  assert (fΓ p !! y ≡ Some t) as H by (rewrite E; constructor; apply type_equiv_refl).
  apply (du_left _ _ _ Hdu) in H. rewrite Hy in H. inversion H.
Qed.

Lemma RB1_du_delete n Γ (fΓ : fin n -> envT) y :
  disj_union n Γ fΓ -> disj_union n (delete y Γ) (λ p, delete y (fΓ p)).
Proof.
  intros Hdu. split.
  - intros p q Hpq. apply RB1_disj_delete. by apply (du_disj _ _ _ Hdu).
  - intros p z t. rewrite !lookup_delete. case_decide as Hc; [intros Hf; inversion Hf|].
    apply (du_left _ _ _ Hdu).
  - intros z t. rewrite lookup_delete. case_decide as Hc; [intros Hf; inversion Hf|].
    intros H. destruct (du_right _ _ _ Hdu z t H) as [p Hp]. exists p.
    by rewrite lookup_delete, decide_False.
Qed.

(* ---- substitution of a variable not in the context ---- *)
Lemma RB1_subst_notin Δ Γ e t x a :
  rtyped Δ Γ e t -> Γ !! x = None -> rtyped Δ Γ (subst x a e) t.
Proof.
  intros Ht. revert x. induction Ht; intros y Hy; simpl.
  - by constructor.
  - apply lookup_union_None in Hy as [_ Hy]. apply lookup_singleton_None in Hy.
    rewrite decide_False by congruence. by constructor.
  - apply lookup_union_None in Hy as [? ?]. econstructor; eauto.
  - apply lookup_union_None in Hy as [? ?]. econstructor; eauto.
  - apply lookup_union_None in Hy as [? ?]. econstructor; eauto.
  - case_decide; [by constructor|]. constructor; [done|]. apply IHHt.
    by rewrite RB1_ins_lookup_ne.
  - case_decide; [by constructor|]. constructor; [done..|]. apply IHHt.
    by rewrite RB1_ins_lookup_ne.
  - apply lookup_union_None in Hy as [? ?]. econstructor; eauto.
  - constructor. eauto.
  - apply lookup_union_None in Hy as [? ?]. econstructor; eauto.
    case_decide; [done|]. apply IHHt2. by rewrite RB1_ins_lookup_ne.
  - apply lookup_union_None in Hy as [? ?]. econstructor; eauto.
  - apply lookup_union_None in Hy as [? ?]. econstructor; eauto.
    case_decide as Hd; [done|]. apply IHHt2.
    rewrite !RB1_ins_lookup_ne; naive_solver.
  - constructor. eauto.
  - apply lookup_union_None in Hy as [? ?]. econstructor; eauto;
      (case_decide; [done|]); [apply IHHt2|apply IHHt3]; by rewrite RB1_ins_lookup_ne.
  - econstructor. eauto.
  - apply lookup_union_None in Hy as [? ?]. econstructor; eauto. all: intros i; by apply H4.
  - apply lookup_union_None in Hy as [? ?]. econstructor; eauto.
  - eapply RSpawn; [done..|]. intros p. apply H3. by eapply RB1_du_none.
  - constructor. eauto.
  - constructor. eauto.
  - econstructor; [done|]. eauto.
Qed.

(* ---- the general substitution statement ---- *)
Definition RB1_P (Δ : ctxE) (Γ : envT) (e : expr) (t : type) : Prop :=
  ∀ x t0 Δa a, Γ !! x = Some t0 -> vtyped Δa a t0 -> Δ ##ₘ Δa ->
    rtyped (Δ ∪ Δa) (delete x Γ) (subst x a e) t.

(* what happens to one side of a binary rule *)
Definition RB1_side (x : String.string) (a : val) (Δ : ctxE) (Γ : envT) (Δ' : ctxE) : Prop :=
  (Γ !! x = None ∧ Δ' = Δ) ∨
  (∃ ti Δai, Γ !! x = Some ti ∧ vtyped Δai a ti ∧ Δ ##ₘ Δai ∧ Δ' = Δ ∪ Δai).

Lemma RB1_side_apply x a Δ Γ Δ' e t :
  RB1_side x a Δ Γ Δ' -> rtyped Δ Γ e t -> RB1_P Δ Γ e t ->
  rtyped Δ' (delete x Γ) (subst x a e) t.
Proof.
  intros [[Hx ->]|(ti & Δai & Hx & Ha & Hd & ->)] Ht IH.
  - rewrite delete_id by done. by apply RB1_subst_notin.
  - by eapply IH.
Qed.

Lemma RB1_side_ext x a Δ Γ Δ' x' t1 :
  RB1_side x a Δ Γ Δ' -> x ≠ x' -> RB1_side x a Δ (Γ ∪ {[ x' := t1 ]}) Δ'.
Proof.
  intros [[Hx ->]|(ti & Δai & Hx & Ha & Hd & ->)] Hne; [left|right].
  - by rewrite RB1_ins_lookup_ne.
  - exists ti, Δai. by rewrite RB1_ins_lookup_ne.
Qed.

Lemma RB1_side_none x a Δ Γ Δ' : RB1_side x a Δ Γ Δ' -> Γ !! x = None -> Δ' = Δ.
Proof. intros [[_ ->]|(ti & Δai & Hx & _)] Hn; [done|congruence]. Qed.

Lemma RB1_side_bind x a Δ Γ Δ' x' t1 e t :
  RB1_side x a Δ Γ Δ' -> Γ !! x' = None ->
  rtyped Δ (Γ ∪ {[ x' := t1 ]}) e t -> RB1_P Δ (Γ ∪ {[ x' := t1 ]}) e t ->
  rtyped Δ' (delete x Γ ∪ {[ x' := t1 ]}) (if decide (x = x') then e else subst x a e) t.
Proof.
  intros Hs Hx' Ht IH. case_decide as Hxx.
  - subst x'. rewrite (RB1_side_none _ _ _ _ _ Hs Hx'). by rewrite delete_id.
  - rewrite <-RB1_delete_ins by done.
    eapply RB1_side_apply; [|done|done]. by apply RB1_side_ext.
Qed.

Lemma RB1_side_bind2 x a Δ Γ Δ' x1 x2 t1 t2 e t :
  RB1_side x a Δ Γ Δ' -> Γ !! x1 = None -> Γ !! x2 = None ->
  rtyped Δ (Γ ∪ {[ x1 := t1 ]} ∪ {[ x2 := t2 ]}) e t ->
  RB1_P Δ (Γ ∪ {[ x1 := t1 ]} ∪ {[ x2 := t2 ]}) e t ->
  rtyped Δ' (delete x Γ ∪ {[ x1 := t1 ]} ∪ {[ x2 := t2 ]})
    (if decide (x = x1 ∨ x = x2) then e else subst x a e) t.
Proof.
  intros Hs Hx1 Hx2 Ht IH. case_decide as Hxx.
  - assert (Γ !! x = None) as Hn by (destruct Hxx; by subst).
    rewrite (RB1_side_none _ _ _ _ _ Hs Hn). by rewrite delete_id.
  - rewrite <-!RB1_delete_ins by naive_solver.
    eapply RB1_side_apply; [|done|done]. apply RB1_side_ext; [|naive_solver].
    apply RB1_side_ext; naive_solver.
Qed.

Lemma RB1_split x a t0 Δa (Δ1 Δ2 : ctxE) (Γ1 Γ2 : envT) :
  Δ1 ##ₘ Δ2 -> (Δ1 ∪ Δ2) ##ₘ Δa -> disj Γ1 Γ2 -> (Γ1 ∪ Γ2) !! x = Some t0 ->
  vtyped Δa a t0 ->
  ∃ Δ1' Δ2', (Δ1 ∪ Δ2) ∪ Δa = Δ1' ∪ Δ2' ∧ Δ1' ##ₘ Δ2' ∧
    RB1_side x a Δ1 Γ1 Δ1' ∧ RB1_side x a Δ2 Γ2 Δ2'.
Proof.
  intros HΔ HΔa HΓ Hx Ha. apply map_disjoint_union_l in HΔa as [H1a H2a].
  apply lookup_union_Some_raw in Hx as [Hx|[Hx1 Hx2]].
  - destruct (Γ2 !! x) as [t2|] eqn:E2.
    + destruct (HΓ x t0 t2 Hx E2) as [Heq Hu].
      assert (Δa = ∅) as -> by (by eapply vtyped_unrestricted_empty).
      exists Δ1, Δ2. rewrite (right_id ∅ (∪)). split_and!; [done|done|right..].
      * exists t0, ∅. rewrite (right_id ∅ (∪)). split_and!; [done..|apply map_disjoint_empty_r|done].
      * exists t2, ∅. rewrite (right_id ∅ (∪)).
        split_and!; [done|by eapply VIso|apply map_disjoint_empty_r|done].
    + exists (Δ1 ∪ Δa), Δ2. split_and!.
      * rewrite <-(assoc_L (∪)), (map_union_comm Δ2 Δa) by done.
        by rewrite (assoc_L (∪)).
      * apply map_disjoint_union_l. split; [done|]. by symmetry.
      * right. by exists t0, Δa.
      * by left.
  - exists Δ1, (Δ2 ∪ Δa). split_and!.
    + by rewrite (assoc_L (∪)).
    + by apply map_disjoint_union_r.
    + by left.
    + right. by exists t0, Δa.
Qed.

Lemma RB1_subset_dunion n Δ (fΔ : fin n -> ctxE) p : dunion n Δ fΔ -> fΔ p ⊆ Δ.
Proof.
  intros [_ Hiff]. apply map_subseteq_spec. intros e σ He. apply Hiff. by exists p.
Qed.

Lemma RB1_dunion_add n Δ Δa (fΔ : fin n -> ctxE) p0 :
  dunion n Δ fΔ -> Δ ##ₘ Δa ->
  dunion n (Δ ∪ Δa) (λ p, if decide (p = p0) then fΔ p ∪ Δa else fΔ p).
Proof.
  intros Hdu Hd. pose proof Hdu as [Hdisj Hiff].
  assert (∀ p, fΔ p ##ₘ Δa) as Hpa.
  { intros p. eapply map_disjoint_weaken_l; [done|]. by eapply RB1_subset_dunion. }
  split.
  - intros p q Hpq.
    destruct (decide (p = p0)) as [->|Hp]; destruct (decide (q = p0)) as [->|Hq];
      try congruence.
    + apply map_disjoint_union_l. split; [by apply Hdisj|]. symmetry. apply Hpa.
    + apply map_disjoint_union_r. split; [by apply Hdisj|]. apply Hpa.
    + by apply Hdisj.
  - intros e σ. split.
    + intros He. apply (lookup_union_Some _ _ _ _ Hd) in He as [He|He].
      * apply Hiff in He as [p Hp]. exists p.
        case_decide; [|done]. by apply lookup_union_Some_l.
      * exists p0. rewrite decide_True by done.
        apply (lookup_union_Some _ _ _ _ (Hpa p0)). by right.
    + intros [p Hp]. case_decide.
      * apply (lookup_union_Some _ _ _ _ (Hpa p)) in Hp as [Hp|Hp].
        -- apply lookup_union_Some_l. apply Hiff. by exists p.
        -- apply (lookup_union_Some _ _ _ _ Hd). by right.
      * apply lookup_union_Some_l. apply Hiff. by exists p.
Qed.

Lemma RB1_split' x a t0 Δa (Δ1 Δ2 : ctxE) (Γ1 Γ2 : envT) :
  Δ1 ##ₘ Δ2 -> (Δ1 ∪ Δ2) ##ₘ Δa -> disj Γ1 Γ2 -> (Γ1 ∪ Γ2) !! x = Some t0 ->
  vtyped Δa a t0 ->
  ∃ Δ1' Δ2', (∀ G e t, rtyped (Δ1' ∪ Δ2') G e t -> rtyped ((Δ1 ∪ Δ2) ∪ Δa) G e t) ∧
    Δ1' ##ₘ Δ2' ∧ RB1_side x a Δ1 Γ1 Δ1' ∧ RB1_side x a Δ2 Γ2 Δ2'.
Proof.
  intros HΔ HΔa HΓ Hx Ha.
  destruct (RB1_split x a t0 Δa Δ1 Δ2 Γ1 Γ2) as (Δ1' & Δ2' & E & ?); [done..|].
  exists Δ1', Δ2'. split; [|done]. intros G e t. by rewrite E.
Qed.

(* the first two premises of every binary rule are named H (Δ's) and H0 (Γ's) *)
Ltac RB1_bin HΔ HΓ Hy Ha Hd :=
  let D1 := fresh "D1" in let D2 := fresh "D2" in let Hc := fresh "Hconv" in
  let HD := fresh "HD" in let S1 := fresh "S1" in let S2 := fresh "S2" in
  destruct (RB1_split' _ _ _ _ _ _ _ _ HΔ Hd HΓ Hy Ha) as (D1 & D2 & Hc & HD & S1 & S2);
  apply Hc; rewrite delete_union.

Lemma RB1_subst_gen Δ Γ e t : rtyped Δ Γ e t -> RB1_P Δ Γ e t.
Proof.
  induction 1; intros y ty Δa a Hy Ha Hd; unfold RB1_P in *; simpl.
  - (* RVal *)
    assert (Δa = ∅) as -> by (eapply vtyped_unrestricted_empty; [done|]; by eapply H).
    rewrite (right_id ∅ (∪)). constructor; [by apply RB1_unr_delete|done].
  - (* RVar *)
    case_decide as Hxy.
    + subst y. rewrite lookup_union_r, lookup_singleton_eq in Hy by done.
      injection Hy as <-.
      rewrite delete_union, delete_singleton_eq, (right_id ∅ (∪)), delete_id by done.
      rewrite (left_id ∅ (∪)). constructor; [done|]. by eapply VIso.
    + rewrite RB1_ins_lookup_ne in Hy by done.
      assert (Δa = ∅) as -> by (eapply vtyped_unrestricted_empty; [done|]; by eapply H0).
      rewrite (left_id ∅ (∪)), RB1_delete_ins by done. constructor; [|by apply RB1_unr_delete|done].
      apply lookup_delete_None. by right.
  - (* RPair *) RB1_bin H H0 Hy Ha Hd. econstructor; [done|by apply RB1_disj_delete|..];
      by eapply RB1_side_apply.
  - (* RApp *) RB1_bin H H0 Hy Ha Hd. econstructor; [done|by apply RB1_disj_delete|..];
      by eapply RB1_side_apply.
  - (* RUApp *) RB1_bin H H0 Hy Ha Hd. econstructor; [done|by apply RB1_disj_delete|..];
      by eapply RB1_side_apply.
  - (* RLam *)
    rewrite decide_False by congruence. constructor.
    + apply lookup_delete_None. by right.
    + rewrite <-RB1_delete_ins by congruence. apply (IHrtyped y ty); [|done..].
      rewrite RB1_ins_lookup_ne by congruence. done.
  - (* RULam *)
    rewrite decide_False by congruence.
    assert (Δa = ∅) as -> by (eapply vtyped_unrestricted_empty; [done|]; by eapply H0).
    rewrite (left_id ∅ (∪)). constructor.
    + apply lookup_delete_None. by right.
    + by apply RB1_unr_delete.
    + rewrite <-RB1_delete_ins by congruence.
      rewrite <-(left_id ∅ (∪) (∅ : ctxE)). apply (IHrtyped y ty); [|done|].
      * rewrite RB1_ins_lookup_ne by congruence. done.
      * apply map_disjoint_empty_l.
  - (* RSend *) RB1_bin H H0 Hy Ha Hd. econstructor; [done|by apply RB1_disj_delete|..];
      by eapply RB1_side_apply.
  - (* RRecv *) constructor. by eapply IHrtyped.
  - (* RLet *) RB1_bin H H0 Hy Ha Hd. econstructor; [done|by apply RB1_disj_delete| | |].
    + apply lookup_delete_None. by right.
    + by eapply RB1_side_apply.
    + by eapply RB1_side_bind.
  - (* RLetUnit *) RB1_bin H H0 Hy Ha Hd. econstructor; [done|by apply RB1_disj_delete|..];
      by eapply RB1_side_apply.
  - (* RLetProd *) RB1_bin H H0 Hy Ha Hd. econstructor; [done|by apply RB1_disj_delete|done| | | |].
    + apply lookup_delete_None. by right.
    + apply lookup_delete_None. by right.
    + by eapply RB1_side_apply.
    + by eapply RB1_side_bind2.
  - (* RMatchVoid *) constructor. by eapply IHrtyped.
  - (* RMatchSum *) RB1_bin H H0 Hy Ha Hd. econstructor; [done|by apply RB1_disj_delete| | | |].
    + apply lookup_delete_None. by right.
    + by eapply RB1_side_apply.
    + by eapply RB1_side_bind.
    + by eapply RB1_side_bind.
  - (* RInjN *) econstructor. by eapply IHrtyped.
  - (* RMatchSumN *) RB1_bin H H0 Hy Ha Hd. econstructor; [done|by apply RB1_disj_delete| | | |].
    + intros Hn. rewrite (H1 Hn). apply delete_empty.
    + intros Hn. rewrite (RB1_side_none _ _ _ _ _ S2); [by apply H2|].
      rewrite (H1 Hn). apply lookup_empty.
    + by eapply RB1_side_apply.
    + intros i. simpl. eapply RB1_side_apply; [done|apply H4|exact (H5 i)].
  - (* RIf *) RB1_bin H H0 Hy Ha Hd. econstructor; [done|by apply RB1_disj_delete|..];
      by eapply RB1_side_apply.
  - (* RSpawn *)
    assert (Γ !! y ≡ Some ty) as Hy' by (rewrite Hy; constructor; apply type_equiv_refl).
    destruct (du_right _ _ _ H0 y ty Hy') as [p0 Hp0].
    destruct (fΓ p0 !! y) as [t'|] eqn:E0; inversion Hp0 as [? ? Heq0|]; subst.
    assert (∀ p, fΔ p ##ₘ Δa) as Hpa.
    { intros p. eapply map_disjoint_weaken_l; [done|]. by eapply RB1_subset_dunion. }
    eapply (RSpawn n _ _ (λ p, if decide (p = p0) then fΔ p ∪ Δa else fΔ p)
                        (λ p, delete y (fΓ p))); [done|by apply RB1_du_delete|by apply RB1_dunion_add|].
    intros p. simpl. destruct (decide (p = p0)) as [->|Hne].
    + apply (H3 p0 y t'); [done| |apply Hpa]. eapply VIso; [|done]. by apply type_equiv_sym.
    + destruct (fΓ p !! y) as [t''|] eqn:Ep.
      * destruct (du_disj _ _ _ H0 p0 p (not_eq_sym Hne) y t' t'' E0 Ep) as [Heq Hu].
        assert (Δa = ∅) as ->.
        { eapply vtyped_unrestricted_empty; [done|]. by apply (unrestricted_proper t'). }
        rewrite <-(right_id ∅ (∪) (fΔ p)). apply (H3 p y t''); [done| |apply map_disjoint_empty_r].
        eapply VIso; [|done]. eapply type_equiv_trans; [|done]. by apply type_equiv_sym.
      * rewrite delete_id by done. by apply RB1_subst_notin.
  - (* RClose *) constructor. by eapply IHrtyped.
  - (* RRelabel *) constructor. by eapply IHrtyped.
  - (* RIso *) econstructor; [done|]. by eapply IHrtyped.
Qed.

Lemma RB1_ctxE_lookup_empty (e : endpoint) : (∅ : ctxE) !! e = None.
Proof. apply lookup_empty. Qed.

Lemma typed_rtyped Γ e t : typed Γ e t -> rtyped ∅ Γ e t.
Proof.
  assert ((∅ : ctxE) = ∅ ∪ ∅) as E by (by rewrite (left_id ∅ (∪))).
  assert ((∅ : ctxE) ##ₘ ∅) as Hd by apply map_disjoint_empty_l.
  induction 1.
  - constructor; [done|constructor].
  - constructor; [done|constructor].
  - by constructor.
  - rewrite E. by constructor.
  - rewrite E. by econstructor.
  - rewrite E. by econstructor.
  - by constructor.
  - by constructor.
  - rewrite E. by econstructor.
  - by constructor.
  - rewrite E. by econstructor.
  - rewrite E. by econstructor.
  - rewrite E. by econstructor.
  - by constructor.
  - rewrite E. by econstructor.
  - by econstructor.
  - rewrite E. econstructor; eauto.
  - rewrite E. by econstructor.
  - eapply (RSpawn n ∅ Γ (λ _, ∅)); [done|done| |done]. split.
    + intros. apply map_disjoint_empty_l.
    + intros e' σ. split; [intros Hl; by rewrite RB1_ctxE_lookup_empty in Hl|].
      intros [p Hp]. by rewrite RB1_ctxE_lookup_empty in Hp.
  - by constructor.
  - by constructor.
  - by econstructor.
Qed.

Lemma rtyped_subst Δ Γ x t0 e t Δa a :
  rtyped Δ (Γ ∪ {[ x := t0 ]}) e t -> Γ !! x = None ->
  vtyped Δa a t0 -> Δ ##ₘ Δa ->
  rtyped (Δ ∪ Δa) Γ (subst x a e) t.
Proof.
  intros Ht Hx Ha Hd. pose proof (RB1_subst_gen _ _ _ _ Ht x t0 Δa a) as H.
  rewrite delete_union, delete_singleton_eq, (right_id ∅ (∪)), delete_id in H by done.
  apply H; [|done|done]. by rewrite lookup_union_r, lookup_singleton_eq.
Qed.

Lemma RB1_comm (Δ1 Δ2 : ctxE) Γ e t :
  Δ1 ##ₘ Δ2 -> rtyped (Δ2 ∪ Δ1) Γ e t -> rtyped (Δ1 ∪ Δ2) Γ e t.
Proof.
  intros Hd H. assert (Δ2 ∪ Δ1 = Δ1 ∪ Δ2) as E by (symmetry; by apply map_union_comm).
  by rewrite <-E.
Qed.

Lemma pure_preservation Δ e e' t : pure_step e e' -> rtyped Δ ∅ e t -> rtyped Δ ∅ e' t.
Proof.
  intros Hs Ht. destruct Hs.
  - (* Pair *)
    apply rtyped_inv_Pair in Ht as (Δ1&Δ2&Γ1&Γ2&t1&t2&->&HΓ&HΔ&_&H1&H2&Heq).
    apply rtyped_inv_Val in H1 as [_ H1]. apply rtyped_inv_Val in H2 as [_ H2].
    constructor; [apply RB1_unr_env_empty|]. eapply VIso; [done|]. by constructor.
  - (* Inj *) by apply rtyped_inv_Inj in Ht.
  - (* App *)
    apply rtyped_inv_App in Ht as (Δ1&Δ2&Γ1&Γ2&t1&t2&->&HΓ&HΔ&_&H1&H2&Heq).
    apply RB1_env_union_empty in HΓ as [-> ->].
    apply rtyped_inv_Val in H1 as [_ H1]. apply rtyped_inv_Val in H2 as [_ H2].
    apply vtyped_fun_inv in H1 as (x'&e'&t1'&t2'&Hv&Ht1&Ht2&He).
    injection Hv as <- <-.
    apply (RIso _ _ t2'); [by apply (type_equiv_trans _ t2)|].
    eapply rtyped_subst; [by rewrite (left_id ∅ (∪))|apply lookup_empty|by eapply VIso|done].
  - (* UApp *)
    apply rtyped_inv_UApp in Ht as (Δ1&Δ2&Γ1&Γ2&t1&t2&->&HΓ&HΔ&_&H1&H2&Heq).
    apply RB1_env_union_empty in HΓ as [-> ->].
    apply rtyped_inv_Val in H1 as [_ H1]. apply rtyped_inv_Val in H2 as [_ H2].
    apply vtyped_ufun_inv in H1 as (x'&e'&t1'&t2'&Hv&->&Ht1&Ht2&He).
    injection Hv as <- <-.
    apply (RIso _ _ t2'); [by apply (type_equiv_trans _ t2)|].
    eapply rtyped_subst; [by rewrite (left_id ∅ (∪))|apply lookup_empty|by eapply VIso|done].
  - (* Lam *)
    apply rtyped_inv_Lam in Ht as (t1&t2&_&He&Heq).
    constructor; [apply RB1_unr_env_empty|]. eapply VIso; [done|].
    constructor. by rewrite (left_id ∅ (∪)) in He.
  - (* ULam *)
    apply rtyped_inv_ULam in Ht as (t1&t2&->&_&_&He&Heq).
    constructor; [apply RB1_unr_env_empty|]. eapply VIso; [done|].
    constructor. by rewrite (left_id ∅ (∪)) in He.
  - (* If_step1 *)
    apply rtyped_inv_If in Ht as (Δ1&Δ2&Γ1&Γ2&t'&->&HΓ&HΔ&_&H1&H2&H3&Heq).
    apply RB1_env_union_empty in HΓ as [-> ->].
    apply rtyped_inv_Val in H1 as [_ H1]. apply vtyped_nat_inv in H1 as (m&_&->).
    rewrite (left_id ∅ (∪)). by eapply RIso.
  - (* If_step2 *)
    apply rtyped_inv_If in Ht as (Δ1&Δ2&Γ1&Γ2&t'&->&HΓ&HΔ&_&H1&H2&H3&Heq).
    apply RB1_env_union_empty in HΓ as [-> ->].
    apply rtyped_inv_Val in H1 as [_ H1]. apply vtyped_nat_inv in H1 as (m&_&->).
    rewrite (left_id ∅ (∪)). by eapply RIso.
  - (* MatchSum *)
    apply rtyped_inv_MatchSum in Ht as (Δ1&Δ2&Γ1&Γ2&tL&tR&t'&_&_&_&_&_&H1&_).
    apply rtyped_inv_Val in H1 as [_ H1]. by apply vtyped_sum_inv in H1.
  - (* InjN *)
    apply rtyped_inv_InjN in Ht as (m&f&j&->&He&Heq).
    apply rtyped_inv_Val in He as [_ He].
    constructor; [apply RB1_unr_env_empty|]. eapply VIso; [done|]. by constructor.
  - (* MatchSumN *)
    apply rtyped_inv_MatchSumN in Ht as (Δ1&Δ2&Γ1&Γ2&t'&g&->&HΓ&HΔ&_&_&_&H1&H2&Heq).
    apply RB1_env_union_empty in HΓ as [-> ->].
    apply rtyped_inv_Val in H1 as [_ H1].
    apply vtyped_sumN_inv in H1 as (j&v'&Hv&Hv').
    injection Hv as Hij <-. apply fin_to_nat_inj in Hij as ->.
    apply RB1_comm; [done|].
    eapply RIso; [done|]. rewrite <-(left_id ∅ (∪) (∅ : envT)).
    eapply RApp; [by symmetry|apply RB1_disj_empty|apply H2|].
    constructor; [apply RB1_unr_env_empty|done].
  - (* Let *)
    apply rtyped_inv_Let in Ht as (Δ1&Δ2&Γ1&Γ2&t1&t2&->&HΓ&HΔ&_&_&H1&H2&Heq).
    apply RB1_env_union_empty in HΓ as [-> ->].
    apply rtyped_inv_Val in H1 as [_ H1].
    apply RB1_comm; [done|]. eapply RIso; [done|].
    eapply rtyped_subst; [done|apply lookup_empty|done|by symmetry].
  - (* LetUnit *)
    apply rtyped_inv_LetUnit in Ht as (Δ1&Δ2&Γ1&Γ2&t'&->&HΓ&HΔ&_&H1&H2&Heq).
    apply RB1_env_union_empty in HΓ as [-> ->].
    apply rtyped_inv_Val in H1 as [_ H1]. apply unit_val_inv in H1 as [_ ->].
    rewrite (left_id ∅ (∪)). by eapply RIso.
  - (* LetProd *)
    apply rtyped_inv_LetProd in Ht
      as (Δ1&Δ2&Γ1&Γ2&t11&t12&t2&->&HΓ&HΔ&_&Hx12&_&_&H1&H2&Heq).
    apply RB1_env_union_empty in HΓ as [-> ->].
    apply rtyped_inv_Val in H1 as [_ H1].
    apply vtyped_pair_inv in H1 as (w1&w2&Da&Db&Hv&->&Hab&Ha&Hb).
    injection Hv as <- <-.
    apply map_disjoint_union_l in HΔ as [Ha2 Hb2].
    assert ((Da ∪ Db) ∪ Δ2 = (Δ2 ∪ Db) ∪ Da) as ->.
    { rewrite (map_union_comm (Δ2 ∪ Db) Da)
        by (apply map_disjoint_union_l; split; by symmetry).
      rewrite (map_union_comm Δ2 Db) by (by symmetry).
      by rewrite (assoc_L (∪)). }
    eapply RIso; [done|].
    eapply rtyped_subst; [|apply lookup_empty|done|].
    + eapply rtyped_subst; [done| |done|by symmetry].
      by rewrite RB1_ins_lookup_ne by congruence.
    + apply map_disjoint_union_l. split; by symmetry.
  - (* Relabel *)
    apply rtyped_inv_Relabel in Ht as (σ&He&Heq).
    apply rtyped_inv_Val in He as [_ He].
    apply vtyped_chan_inv in He as (c'&q&π&σ'&τ&Hv&->&Hrel&Hτ).
    injection Hv as <- <- <-.
    constructor; [apply RB1_unr_env_empty|]. eapply VIso; [done|]. constructor.
    eapply session_equiv_trans; [apply session_equiv_sym, relabelT_comp|].
    eapply session_equiv_trans; [|done].
    apply relabelT_proper. by apply session_equiv_sym.
Qed.
(* END RB1 *)
(* BEGIN RB2a *)
Lemma RB2a_union_empty (m1 m2 : envT) : m1 ∪ m2 = ∅ -> m1 = ∅ ∧ m2 = ∅.
Proof.
  intros H. split.
  - eapply map_positive_l; eauto.
  - rewrite map_union_comm in H.
    + eapply map_positive_l; eauto.
    + apply map_disjoint_spec. intros i x y H1 H2.
      apply (f_equal (lookup i)) in H. rewrite lookup_union_l' in H by (rewrite H1; eauto).
      rewrite lookup_empty in H. rewrite H1 in H. done.
Qed.

Lemma RB2a_E Δ e t : rtyped Δ (∅ ∪ ∅) e t -> rtyped Δ ∅ e t.
Proof. rewrite (left_id_L ∅ union). done. Qed.

Ltac RB2a_split H := symmetry in H; apply RB2a_union_empty in H; destruct H as [-> ->].

Definition RB2a_dec (k : expr -> expr) (e0 : expr) (Δ : ctxE) (t : type) : Prop :=
  ∃ Δ0 Δf t0, Δ = Δ0 ∪ Δf ∧ Δ0 ##ₘ Δf ∧ rtyped Δ0 ∅ e0 t0 ∧
    ∀ Δ0' e0', Δ0' ##ₘ Δf -> rtyped Δ0' ∅ e0' t0 -> rtyped (Δ0' ∪ Δf) ∅ (k e0') t.

Lemma RB2a_bin_l k e0 Δ1 Δ2 t t0 :
  Δ1 ##ₘ Δ2 -> rtyped Δ1 ∅ e0 t0 ->
  (∀ Δ0' e0', Δ0' ##ₘ Δ2 -> rtyped Δ0' ∅ e0' t0 -> rtyped (Δ0' ∪ Δ2) ∅ (k e0') t) ->
  RB2a_dec k e0 (Δ1 ∪ Δ2) t.
Proof. intros. exists Δ1, Δ2, t0. done. Qed.

Lemma RB2a_bin_r k e0 Δ1 Δ2 t t0 :
  Δ1 ##ₘ Δ2 -> rtyped Δ2 ∅ e0 t0 ->
  (∀ Δ0' e0', Δ1 ##ₘ Δ0' -> rtyped Δ0' ∅ e0' t0 -> rtyped (Δ1 ∪ Δ0') ∅ (k e0') t) ->
  RB2a_dec k e0 (Δ1 ∪ Δ2) t.
Proof.
  intros Hd H1 H2. exists Δ2, Δ1, t0. rewrite (map_union_comm Δ2 Δ1) by (symmetry; done).
  split; [done|]. split; [symmetry; done|]. split; [done|].
  intros Δ0' e0' Hd' Hty. rewrite (map_union_comm Δ0' Δ1) by done.
  apply H2; [symmetry; done | done].
Qed.

Lemma RB2a_una k e0 Δ t t0 :
  rtyped Δ ∅ e0 t0 -> (∀ Δ' e0', rtyped Δ' ∅ e0' t0 -> rtyped Δ' ∅ (k e0') t) ->
  RB2a_dec k e0 Δ t.
Proof.
  intros H1 H2. exists Δ, ∅, t0. rewrite (right_id_L ∅ union).
  split; [done|]. split; [apply map_disjoint_empty_r|]. split; [done|].
  intros Δ0' e0' _ Hty. rewrite (right_id_L ∅ union). by apply H2.
Qed.

Ltac RB2a_plug Ht :=
  apply RB2a_E; eapply RIso; [exact Ht|]; eauto using RPair, RApp, RUApp, RSend, RLet, RLetUnit, RLetProd, RMatchSum, RMatchSumN, RIf.

Lemma RB2a_du_empty n (fΓ : fin n -> envT) : disj_union n ∅ fΓ -> ∀ p, fΓ p = ∅.
Proof.
  intros Hd p. apply map_eq. intros x. rewrite lookup_empty.
  destruct (fΓ p !! x) as [t|] eqn:E; [|done].
  exfalso. pose proof (du_left _ _ _ Hd p x t) as H.
  rewrite E in H. specialize (H (proj2 (Some_equiv_eq _ _) (ex_intro _ t (conj eq_refl (type_equiv_refl t))))).
  rewrite lookup_empty in H. apply Some_equiv_eq in H as (? & ? & _). done.
Qed.

Lemma RB2a_lu_l' (m1 m2 : ctxE) i : is_Some (m1 !! i) → (m1 ∪ m2) !! i = m1 !! i.
Proof. apply lookup_union_l'. Qed.
Lemma RB2a_lu_r (m1 m2 : ctxE) i : m1 !! i = None → (m1 ∪ m2) !! i = m2 !! i.
Proof. apply lookup_union_r. Qed.
Lemma RB2a_lu_Some (m1 m2 : ctxE) i x : m1 ##ₘ m2 → (m1 ∪ m2) !! i = Some x ↔ m1 !! i = Some x ∨ m2 !! i = Some x.
Proof. apply lookup_union_Some. Qed.

Lemma RB2a_ite_eq (P : Prop) `{Decision P} {A} (x y : A) : P -> (if decide P then x else y) = x.
Proof. intros. by destruct decide. Qed.
Lemma RB2a_ite_ne (P : Prop) `{Decision P} {A} (x y : A) : ¬P -> (if decide P then x else y) = y.
Proof. intros. by destruct decide. Qed.

Lemma RB2a_spawn n (f : fin n -> expr) (p : fin n) e0 Δ t :
  rtyped Δ ∅ (Spawn n (λ q, if decide (p = q) then e0 else f q)) t ->
  RB2a_dec (λ x, Spawn n (λ q, if decide (p = q) then x else f q)) e0 Δ t.
Proof.
  intros H.
  destruct (rtyped_inv_Spawn _ _ _ _ _ H) as (σs & fΔ & fΓ & Hcons & Hdu & Hdun & Hf & Ht).
  pose proof (RB2a_du_empty _ _ Hdu) as HfΓ.
  destruct Hdun as [Hdis Hmem].
  set (Δf := filter (λ ex : endpoint * session_type, ¬ is_Some (fΔ p !! ex.1)) Δ).
  assert (HΔf : ∀ e σ, Δf !! e = Some σ <-> Δ !! e = Some σ ∧ fΔ p !! e = None).
  { intros e σ. unfold Δf. etransitivity; [apply map_lookup_filter_Some|]. simpl.
    rewrite eq_None_not_Some. done. }
  assert (Hsub : ∀ q, p ≠ q -> ∀ e σ, fΔ q !! e = Some σ -> Δf !! e = Some σ).
  { intros q Hq e σ Hσ. apply HΔf. split.
    - apply Hmem. eauto.
    - destruct (fΔ p !! e) as [y|] eqn:E; [|done].
      exfalso. exact (proj1 (map_disjoint_spec _ _) (Hdis p q Hq) e y σ E Hσ). }
  assert (Hdisj : fΔ p ##ₘ Δf).
  { apply map_disjoint_spec. intros e x y Hx Hy. apply HΔf in Hy as [_ Hy].
    exact (Some_ne_None _ (eq_trans (eq_sym Hx) Hy)). }
  exists (fΔ p), Δf, (FunT (ChanT (σs (FS p))) UnitT).
  split; [|split; [exact Hdisj|split]].
  - apply map_eq. intros e. destruct (fΔ p !! e) as [y|] eqn:Ep.
    + rewrite RB2a_lu_l' by (rewrite Ep; eauto). rewrite Ep.
      apply Hmem. eauto.
    + rewrite RB2a_lu_r by done.
      assert (G : Δ !! e = Δf !! e); [|exact G].
      destruct (Δ !! e) as [σ|] eqn:E.
      * symmetry. apply HΔf. done.
      * destruct (Δf !! e) as [σ|] eqn:E2; [|done].
        apply HΔf in E2 as [E2 _]. rewrite E in E2. done.
  - specialize (Hf p). cbn beta in Hf.
    rewrite (RB2a_ite_eq _ _ _ eq_refl) in Hf. rewrite HfΓ in Hf. exact Hf.
  - intros Δ0' e0' Hd' H'.
    eapply RIso; [exact Ht|]. cbn beta.
    refine (RSpawn n (Δ0' ∪ Δf) ∅ (λ q, if decide (p = q) then Δ0' else fΔ q) fΓ
      (λ q, if decide (p = q) then e0' else f q) σs Hcons Hdu _ _).
    + split.
      * intros q1 q2 Hne.
        destruct (decide (p = q1)) as [<-|n1], (decide (p = q2)) as [<-|n2].
        -- done.
        -- apply map_disjoint_spec. intros e x y Hx Hy.
           pose proof (Hsub q2 n2 e y Hy) as Hy'.
           exact (proj1 (map_disjoint_spec _ _) Hd' e x _ Hx Hy').
        -- apply map_disjoint_spec. intros e x y Hx Hy.
           pose proof (Hsub q1 n1 e x Hx) as Hx'.
           exact (proj1 (map_disjoint_spec _ _) Hd' e y _ Hy Hx').
        -- apply Hdis. done.
      * intros e σ. rewrite RB2a_lu_Some by done. split.
        -- intros [H0|H0].
           ++ exists p. cbn beta. rewrite (RB2a_ite_eq _ _ _ eq_refl). done.
           ++ apply HΔf in H0 as [H1 H2]. apply Hmem in H1 as [q Hq].
              exists q. cbn beta. destruct (decide (p = q)) as [<-|n1].
              ** rewrite H2 in Hq. done.
              ** done.
        -- intros [q Hq]. cbn beta in Hq. destruct (decide (p = q)) as [<-|n1].
           ++ cbn in Hq. by left.
           ++ cbn in Hq. right. eapply Hsub; eauto.
    + intros q. destruct (decide (p = q)) as [<-|n1].
      * rewrite (HfΓ p). exact H'.
      * pose proof (Hf q) as Hq. cbn beta in Hq. rewrite (RB2a_ite_ne _ _ _ n1) in Hq. exact Hq.
Qed.
Lemma RB2a_ctx1 k e0 Δ t : ctx1 k -> rtyped Δ ∅ (k e0) t -> RB2a_dec k e0 Δ t.
Proof.
  intros Hk H. destruct Hk; cbn beta in H.
  - (* App_l *)
    destruct (rtyped_inv_App _ _ _ _ _ H) as (Δ1 & Δ2 & Γ1 & Γ2 & t1 & t2 & -> & HΓ & Hd & Hdj & H1 & H2 & Ht).
    RB2a_split HΓ. eapply RB2a_bin_l; [done|exact H1|].
    intros Δ0' e0' Hd' H'. RB2a_plug Ht.
  - (* App_r *)
    destruct (rtyped_inv_App _ _ _ _ _ H) as (Δ1 & Δ2 & Γ1 & Γ2 & t1 & t2 & -> & HΓ & Hd & Hdj & H1 & H2 & Ht).
    RB2a_split HΓ. eapply RB2a_bin_r; [done|exact H2|].
    intros Δ0' e0' Hd' H'. RB2a_plug Ht.
  - (* Pair_l *)
    destruct (rtyped_inv_Pair _ _ _ _ _ H) as (Δ1 & Δ2 & Γ1 & Γ2 & t1 & t2 & -> & HΓ & Hd & Hdj & H1 & H2 & Ht).
    RB2a_split HΓ. eapply RB2a_bin_l; [done|exact H1|].
    intros Δ0' e0' Hd' H'. RB2a_plug Ht.
  - (* Pair_r *)
    destruct (rtyped_inv_Pair _ _ _ _ _ H) as (Δ1 & Δ2 & Γ1 & Γ2 & t1 & t2 & -> & HΓ & Hd & Hdj & H1 & H2 & Ht).
    RB2a_split HΓ. eapply RB2a_bin_r; [done|exact H2|].
    intros Δ0' e0' Hd' H'. RB2a_plug Ht.
  - (* Inj *)
    exfalso. eapply rtyped_inv_Inj; eauto.
  - (* UApp_l *)
    destruct (rtyped_inv_UApp _ _ _ _ _ H) as (Δ1 & Δ2 & Γ1 & Γ2 & t1 & t2 & -> & HΓ & Hd & Hdj & H1 & H2 & Ht).
    RB2a_split HΓ. eapply RB2a_bin_l; [done|exact H1|].
    intros Δ0' e0' Hd' H'. RB2a_plug Ht.
  - (* UApp_r *)
    destruct (rtyped_inv_UApp _ _ _ _ _ H) as (Δ1 & Δ2 & Γ1 & Γ2 & t1 & t2 & -> & HΓ & Hd & Hdj & H1 & H2 & Ht).
    RB2a_split HΓ. eapply RB2a_bin_r; [done|exact H2|].
    intros Δ0' e0' Hd' H'. RB2a_plug Ht.
  - (* Send_l *)
    destruct (rtyped_inv_Send _ _ _ _ _ _ _ H) as (Δ1 & Δ2 & Γ1 & Γ2 & n & ts & r & j & -> & HΓ & Hd & Hdj & -> & H1 & H2 & Ht).
    RB2a_split HΓ. eapply RB2a_bin_l; [done|exact H1|].
    intros Δ0' e0' Hd' H'. RB2a_plug Ht.
  - (* Send_r *)
    destruct (rtyped_inv_Send _ _ _ _ _ _ _ H) as (Δ1 & Δ2 & Γ1 & Γ2 & n & ts & r & j & -> & HΓ & Hd & Hdj & -> & H1 & H2 & Ht).
    RB2a_split HΓ. eapply RB2a_bin_r; [done|exact H2|].
    intros Δ0' e0' Hd' H'. RB2a_plug Ht.
  - (* Recv *)
    destruct (rtyped_inv_Recv _ _ _ _ _ H) as (n & ts & r & H1 & Ht).
    eapply RB2a_una; [exact H1|].
    intros Δ' e0' H'. eapply RIso; [exact Ht|]. by apply RRecv.
  - (* Let *)
    destruct (rtyped_inv_Let _ _ _ _ _ _ H) as (Δ1 & Δ2 & Γ1 & Γ2 & t1 & t2 & -> & HΓ & Hd & Hdj & Hx & H1 & H2 & Ht).
    RB2a_split HΓ. eapply RB2a_bin_l; [done|exact H1|].
    intros Δ0' e0' Hd' H'. RB2a_plug Ht.
  - (* LetUnit *)
    destruct (rtyped_inv_LetUnit _ _ _ _ _ H) as (Δ1 & Δ2 & Γ1 & Γ2 & t' & -> & HΓ & Hd & Hdj & H1 & H2 & Ht).
    RB2a_split HΓ. eapply RB2a_bin_l; [done|exact H1|].
    intros Δ0' e0' Hd' H'. RB2a_plug Ht.
  - (* LetProd *)
    destruct (rtyped_inv_LetProd _ _ _ _ _ _ _ H) as (Δ1 & Δ2 & Γ1 & Γ2 & t11 & t12 & t2 & -> & HΓ & Hd & Hdj & Hne & Hx1 & Hx2 & H1 & H2 & Ht).
    RB2a_split HΓ. eapply RB2a_bin_l; [done|exact H1|].
    intros Δ0' e0' Hd' H'. RB2a_plug Ht.
  - (* MatchVoid *)
    pose proof (rtyped_inv_MatchVoid _ _ _ _ H) as H1.
    eapply RB2a_una; [exact H1|].
    intros Δ' e0' H'. by apply RMatchVoid.
  - (* MatchSum *)
    destruct (rtyped_inv_MatchSum _ _ _ _ _ _ _ H) as (Δ1 & Δ2 & Γ1 & Γ2 & tL & tR & t' & -> & HΓ & Hd & Hdj & Hx & H1 & H2 & H3 & Ht).
    RB2a_split HΓ. eapply RB2a_bin_l; [done|exact H1|].
    intros Δ0' e0' Hd' H'. RB2a_plug Ht.
  - (* InjN *)
    destruct (rtyped_inv_InjN _ _ _ _ _ H) as (n & f & j & -> & H1 & Ht).
    eapply RB2a_una; [exact H1|].
    intros Δ' e0' H'. eapply RIso; [exact Ht|]. by apply RInjN.
  - (* MatchSumN *)
    destruct (rtyped_inv_MatchSumN _ _ _ _ _ _ H) as (Δ1 & Δ2 & Γ1 & Γ2 & t' & ff & -> & HΓ & Hd & Hdj & Hn1 & Hn2 & H1 & H2 & Ht).
    RB2a_split HΓ. eapply RB2a_bin_l; [done|exact H1|].
    intros Δ0' e0' Hd' H'. RB2a_plug Ht.
  - (* If *)
    destruct (rtyped_inv_If _ _ _ _ _ _ H) as (Δ1 & Δ2 & Γ1 & Γ2 & t' & -> & HΓ & Hd & Hdj & H1 & H2 & H3 & Ht).
    RB2a_split HΓ. eapply RB2a_bin_l; [done|exact H1|].
    intros Δ0' e0' Hd' H'. RB2a_plug Ht.
  - (* Spawn *)
    by apply RB2a_spawn.
  - (* Close *)
    destruct (rtyped_inv_Close _ _ _ _ H) as [H1 Ht].
    eapply RB2a_una; [exact H1|].
    intros Δ' e0' H'. eapply RIso; [exact Ht|]. by apply RClose.
  - (* Relabel *)
    destruct (rtyped_inv_Relabel _ _ _ _ _ H) as (σ & H1 & Ht).
    eapply RB2a_una; [exact H1|].
    intros Δ' e0' H'. eapply RIso; [exact Ht|]. by apply RRelabel.
Qed.
Lemma RB2a_ctx k e0 Δ t : ctx k -> rtyped Δ ∅ (k e0) t -> RB2a_dec k e0 Δ t.
Proof.
  intros Hk. revert e0 Δ t. induction Hk as [|k1 k2 Hk1 Hk2 IH]; intros e0 Δ t H.
  - eapply RB2a_una; [exact H|]. done.
  - cbn beta in H.
    destruct (RB2a_ctx1 _ _ _ _ Hk1 H) as (Δ1 & Δf1 & t1 & -> & Hd1 & Hty1 & Hpl1).
    destruct (IH _ _ _ Hty1) as (Δ0 & Δf2 & t0 & -> & Hd2 & Hty0 & Hpl2).
    exists Δ0, (Δf2 ∪ Δf1), t0.
    apply map_disjoint_union_l in Hd1 as [Hd10 Hd12].
    split; [symmetry; apply (assoc_L (∪))|].
    split; [by apply map_disjoint_union_r_2|]. split; [done|].
    intros Δ0' e0' Hd' Hty'.
    apply map_disjoint_union_r in Hd' as [Hd'1 Hd'2].
    pose proof (Hpl2 _ _ Hd'1 Hty') as H2.
    pose proof (Hpl1 _ _ (map_disjoint_union_l_2 _ _ _ Hd'2 Hd12) H2) as H3.
    cbn beta. rewrite (assoc_L (∪)). exact H3.
Qed.

Require Stdlib.Logic.FunctionalExtensionality.
Require Stdlib.Logic.Classical_Prop.
Require Stdlib.Logic.Classical_Pred_Type.

Definition RB2a_prog (e : expr) : Prop :=
  (∃ v, e = Val v) ∨ ∃ k e0, ctx k ∧ e = k e0 ∧ head_redex e0.

Lemma RB2a_redex e0 : head_redex e0 -> RB2a_prog e0.
Proof. intros H. right. exists (λ x, x), e0. split; [constructor|]. done. Qed.

Lemma RB2a_pure e0 e0' : pure_step e0 e0' -> RB2a_prog e0.
Proof. intros H. apply RB2a_redex. left. eauto. Qed.

Lemma RB2a_ext k1 e : ctx1 k1 -> RB2a_prog e ->
  (∀ v, e = Val v -> RB2a_prog (k1 (Val v))) -> RB2a_prog (k1 e).
Proof.
  intros Hk1 [[v ->]|(k & e0 & Hk & -> & Hr)] H.
  - by apply H.
  - right. exists (λ x, k1 (k x)), e0. split; [|done].
    eapply Ctx_cons; eauto.
Qed.

Ltac RB2a_split0 H := apply RB2a_union_empty in H; destruct H as [-> ->].

Lemma RB2a_val_fun Δ v t1 t2 : rtyped Δ ∅ (Val v) (FunT t1 t2) -> ∃ x e, v = FunV x e.
Proof.
  intros H. apply rtyped_inv_Val in H as [_ Hv].
  destruct (vtyped_fun_inv _ _ _ _ Hv) as (x & e & _ & _ & -> & _). eauto.
Qed.

Lemma RB2a_val_ufun Δ v t1 t2 : rtyped Δ ∅ (Val v) (UFunT t1 t2) -> ∃ x e, v = UFunV x e.
Proof.
  intros H. apply rtyped_inv_Val in H as [_ Hv].
  destruct (vtyped_ufun_inv _ _ _ _ Hv) as (x & e & _ & _ & -> & _). eauto.
Qed.

Lemma RB2a_val_chan Δ v τ : rtyped Δ ∅ (Val v) (ChanT τ) -> ∃ c q π, v = ChanV (c,q) π.
Proof.
  intros H. apply rtyped_inv_Val in H as [_ Hv].
  destruct (vtyped_chan_inv _ _ _ Hv) as (c & q & π & _ & _ & -> & _). eauto.
Qed.

Lemma RB2a_spawn_ctx n (f : fin n -> expr) (p : fin n) k e0 :
  ctx k -> f p = k e0 -> head_redex e0 ->
  ∃ k' e0', ctx k' ∧ Spawn n f = k' e0' ∧ head_redex e0'.
Proof.
  intros Hk Hf Hr.
  exists (λ x, Spawn n (λ q, if decide (p = q) then k x else f q)), e0.
  split; [|split; [|done]].
  - eapply (Ctx_cons (λ x, Spawn n (λ q, if decide (p = q) then x else f q)) k); [|done].
    apply Ctx_Spawn.
  - f_equal. apply Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep. intros q.
    destruct (decide (p = q)) as [<-|n1]; [done|done].
Qed.

Lemma ctx_rtyped k e0 Δ t : ctx k -> rtyped Δ ∅ (k e0) t ->
  ∃ Δ0 Δf t0, Δ = Δ0 ∪ Δf ∧ Δ0 ##ₘ Δf ∧ rtyped Δ0 ∅ e0 t0 ∧
    ∀ Δ0' e0', Δ0' ##ₘ Δf -> rtyped Δ0' ∅ e0' t0 -> rtyped (Δ0' ∪ Δf) ∅ (k e0') t.
Proof. exact (RB2a_ctx k e0 Δ t). Qed.

Lemma rtyped_progress Δ e t : rtyped Δ ∅ e t ->
  (∃ v, e = Val v) ∨ ∃ k e0, ctx k ∧ e = k e0 ∧ head_redex e0.
Proof.
  intros H. change (RB2a_prog e). remember (∅ : envT) as Γ eqn:HΓ.
  revert HΓ.
  induction H as
    [Δ Γ v t HΓu Hv
    |Γ x t t' Hn Hu Ht
    |Δ1 Δ2 Γ1 Γ2 e1 e2 t1 t2 Hd Hdj H1 IH1 H2 IH2
    |Δ1 Δ2 Γ1 Γ2 e1 e2 t1 t2 Hd Hdj H1 IH1 H2 IH2
    |Δ1 Δ2 Γ1 Γ2 e1 e2 t1 t2 Hd Hdj H1 IH1 H2 IH2
    |Δ Γ x e t1 t2 Hx H IH
    |Γ x e t1 t2 Hx Hu H IH
    |Δ1 Δ2 Γ1 Γ2 e1 e2 n t r p i Hd Hdj H1 IH1 H2 IH2
    |Δ Γ e n t r p H IH
    |Δ1 Δ2 Γ1 Γ2 e1 e2 t1 t2 x Hd Hdj Hx H1 IH1 H2 IH2
    |Δ1 Δ2 Γ1 Γ2 e1 e2 t Hd Hdj H1 IH1 H2 IH2
    |Δ1 Δ2 Γ1 Γ2 e1 e2 t11 t12 t2 x1 x2 Hd Hdj Hne Hx1 Hx2 H1 IH1 H2 IH2
    |Δ Γ e t H IH
    |Δ1 Δ2 Γ1 Γ2 e1 eL eR tL tR t x Hd Hdj Hx H1 IH1 H2 IH2 H3 IH3
    |Δ Γ n f i e H IH
    |n Δ1 Δ2 Γ1 Γ2 t f fc e Hd Hdj Hn1 Hn2 H1 IH1 H2 IH2
    |Δ1 Δ2 Γ1 Γ2 e1 e2 e3 t Hd Hdj H1 IH1 H2 IH2 H3 IH3
    |n Δ Γ fΔ fΓ f σs Hc Hdu Hdun Hf IHf
    |Δ Γ e H IH
    |Δ Γ π e σ H IH
    |Δ Γ t t' e Ht H IH]; intros HΓ.
  - (* Val *) left. eauto.
  - (* Var *)
    exfalso. apply (f_equal (lookup x)) in HΓ.
    rewrite lookup_union_r in HΓ by done. rewrite lookup_singleton in HΓ.
    rewrite lookup_empty in HΓ. rewrite (RB2a_ite_eq _ _ _ eq_refl) in HΓ. done.
  - (* Pair *)
    RB2a_split0 HΓ. specialize (IH1 eq_refl). specialize (IH2 eq_refl).
    refine (RB2a_ext (λ z, Pair z e2) e1 (Ctx_Pair_l e2) IH1 _). intros v1 ->.
    refine (RB2a_ext (λ z, Pair (Val v1) z) e2 (Ctx_Pair_r v1) IH2 _). intros v2 ->.
    eapply RB2a_pure. constructor.
  - (* App *)
    RB2a_split0 HΓ. specialize (IH1 eq_refl). specialize (IH2 eq_refl).
    refine (RB2a_ext (λ z, App z e2) e1 (Ctx_App_l e2) IH1 _). intros v1 ->.
    refine (RB2a_ext (λ z, App (Val v1) z) e2 (Ctx_App_r v1) IH2 _). intros v2 ->.
    destruct (RB2a_val_fun _ _ _ _ H1) as (x & e & ->).
    eapply RB2a_pure. constructor.
  - (* UApp *)
    RB2a_split0 HΓ. specialize (IH1 eq_refl). specialize (IH2 eq_refl).
    refine (RB2a_ext (λ z, UApp z e2) e1 (Ctx_UApp_l e2) IH1 _). intros v1 ->.
    refine (RB2a_ext (λ z, UApp (Val v1) z) e2 (Ctx_UApp_r v1) IH2 _). intros v2 ->.
    destruct (RB2a_val_ufun _ _ _ _ H1) as (x & e & ->).
    eapply RB2a_pure. constructor.
  - (* Lam *) eapply RB2a_pure. constructor.
  - (* ULam *) eapply RB2a_pure. constructor.
  - (* Send *)
    RB2a_split0 HΓ. specialize (IH1 eq_refl). specialize (IH2 eq_refl).
    refine (RB2a_ext (λ z, Send p z (fin_to_nat i) e2) e1 (Ctx_Send_l p e2 _) IH1 _). intros v1 ->.
    refine (RB2a_ext (λ z, Send p (Val v1) (fin_to_nat i) z) e2 (Ctx_Send_r p v1 _) IH2 _). intros v2 ->.
    destruct (RB2a_val_chan _ _ _ H1) as (c & q & π & ->).
    apply RB2a_redex. right. left. eauto 10.
  - (* Recv *)
    specialize (IH HΓ). subst Γ.
    refine (RB2a_ext (λ z, Recv p z) e (Ctx_Recv p) IH _). intros v ->.
    destruct (RB2a_val_chan _ _ _ H) as (c & q & π & ->).
    apply RB2a_redex. right. right. left. eauto.
  - (* Let *)
    RB2a_split0 HΓ. specialize (IH1 eq_refl).
    refine (RB2a_ext (λ z, Let x z e2) e1 (Ctx_Let x e2) IH1 _). intros v1 ->.
    eapply RB2a_pure. constructor.
  - (* LetUnit *)
    RB2a_split0 HΓ. specialize (IH1 eq_refl).
    refine (RB2a_ext (λ z, LetUnit z e2) e1 (Ctx_LetUnit e2) IH1 _). intros v1 ->.
    pose proof (rtyped_unit_val _ _ _ H1 (type_equiv_refl _)) as ->.
    eapply RB2a_pure. constructor.
  - (* LetProd *)
    RB2a_split0 HΓ. specialize (IH1 eq_refl).
    refine (RB2a_ext (λ z, LetProd x1 x2 z e2) e1 (Ctx_LetProd x1 x2 e2) IH1 _). intros v1 ->.
    apply rtyped_inv_Val in H1 as [_ Hv].
    destruct (vtyped_pair_inv _ _ _ _ Hv) as (va & vb & Δa & Δb & -> & _).
    eapply RB2a_pure. constructor.
  - (* MatchVoid *)
    specialize (IH HΓ). subst Γ.
    refine (RB2a_ext (λ z, MatchVoid z) e Ctx_MatchVoid IH _). intros v ->.
    exfalso. apply rtyped_inv_Val in H as [_ Hv]. eapply vtyped_void_inv; eauto.
  - (* MatchSum *)
    RB2a_split0 HΓ. specialize (IH1 eq_refl).
    refine (RB2a_ext (λ z, MatchSum z x eL eR) e1 (Ctx_MatchSum x eL eR) IH1 _). intros v1 ->.
    exfalso. apply rtyped_inv_Val in H1 as [_ Hv]. eapply vtyped_sum_inv; eauto.
  - (* InjN *)
    specialize (IH HΓ). subst Γ.
    refine (RB2a_ext (λ z, InjN (fin_to_nat i) z) e (Ctx_InjN (fin_to_nat i)) IH _). intros v ->.
    eapply RB2a_pure. constructor.
  - (* MatchSumN *)
    RB2a_split0 HΓ. specialize (IH1 eq_refl).
    refine (RB2a_ext (λ z, MatchSumN n z fc) e (Ctx_MatchSumN n fc) IH1 _). intros v1 ->.
    apply rtyped_inv_Val in H1 as [_ Hv].
    destruct (vtyped_sumN_inv _ _ _ _ Hv) as (i & v' & -> & _).
    eapply RB2a_pure. constructor.
  - (* If *)
    RB2a_split0 HΓ. specialize (IH1 eq_refl).
    refine (RB2a_ext (λ z, If z e2 e3) e1 (Ctx_If e2 e3) IH1 _). intros v1 ->.
    apply rtyped_inv_Val in H1 as [_ Hv].
    destruct (vtyped_nat_inv _ _ Hv) as (m & -> & _).
    destruct m as [|m].
    + eapply RB2a_pure. apply If_step2.
    + eapply RB2a_pure. apply If_step1. done.
  - (* Spawn *)
    subst Γ. pose proof (RB2a_du_empty _ _ Hdu) as HfΓ.
    destruct (Stdlib.Logic.Classical_Prop.classic (∀ p, ∃ v, f p = Val v)) as [Hall|Hnot].
    + apply RB2a_redex. right. right. right. right.
      exists n, f, (λ p, match f p with Val v => v | _ => UnitV end).
      split; [done|]. intros p. destruct (Hall p) as [v Hv]. by rewrite Hv.
    + apply Stdlib.Logic.Classical_Pred_Type.not_all_ex_not in Hnot as [p Hp].
      specialize (IHf p (HfΓ p)) as [[v Hv]|(k & e0 & Hk & Hfp & Hr)].
      * exfalso. apply Hp. eauto.
      * right. eapply RB2a_spawn_ctx; eauto.
  - (* Close *)
    specialize (IH HΓ). subst Γ.
    refine (RB2a_ext (λ z, Close z) e Ctx_Close IH _). intros v ->.
    destruct (RB2a_val_chan _ _ _ H) as (c & q & π & ->).
    apply RB2a_redex. right. right. right. left. eauto.
  - (* Relabel *)
    specialize (IH HΓ). subst Γ.
    refine (RB2a_ext (λ z, Relabel π z) e (Ctx_Relabel π) IH _). intros v ->.
    destruct (RB2a_val_chan _ _ _ H) as (c & q & π' & ->).
    eapply RB2a_pure. constructor.
  - (* Iso *) exact (IH HΓ).
Qed.
(* END RB2a *)
(* BEGIN RB2b *)
Lemma RB2b_env_empty : Γunrestricted (∅ : envT).
Proof. intros x t H. rewrite lookup_empty in H. discriminate. Qed.

Lemma RB2b_chan_val Δ Γ c p π τ σ :
  Γunrestricted Γ -> relabelT π τ ≡ σ ->
  Δ = {[ (c,p) := σ ]} -> rtyped Δ Γ (Val (ChanV (c,p) π)) (ChanT τ).
Proof. intros HΓ H ->. apply RVal; [done|]. by apply VChan. Qed.

Lemma send_inv Δ t q c p π i y :
  rtyped Δ ∅ (Send q (Val (ChanV (c,p) π)) i (Val y)) t ->
  ∃ n (ts : fin n -> type) (ss : fin n -> session_type) (j : fin n) Δy,
    i = fin_to_nat j ∧
    Δ = {[ (c,p) := SendT n (π q) ts ss ]} ∪ Δy ∧
    {[ (c,p) := SendT n (π q) ts ss ]} ##ₘ Δy ∧
    vtyped Δy y (ts j) ∧
    rtyped {[ (c,p) := ss j ]} ∅ (Val (ChanV (c,p) π)) t.
Proof.
  intros H.
  destruct (rtyped_inv_Send _ _ _ _ _ _ _ H)
    as (Δ1 & Δ2 & Γ1 & Γ2 & n & ts & r & j & -> & HΓ & Hd & Hdisj & -> & H1 & H2 & Ht).
  apply rtyped_inv_Val in H1 as [_ H1].
  apply rtyped_inv_Val in H2 as [_ H2].
  destruct (vtyped_chan_inv _ _ _ H1) as (c' & q' & π' & σ & τ & Hv & -> & Hσ & Hτ).
  injection Hv as -> -> ->.
  destruct (chan_send_inv _ _ _ _ _ _ _ Hσ Hτ) as (ts' & ss & -> & Hts & Hss).
  exists n, ts', ss, j, Δ2. split; [done|]. split; [done|]. split; [done|]. split.
  - eapply VIso; [|exact H2]. apply type_equiv_sym, Hts.
  - eapply RIso; [exact Ht|].
    apply RB2b_chan_val with (σ := ss j); [exact RB2b_env_empty|apply Hss|done].
Qed.

Lemma recv_inv Δ t q c p π :
  rtyped Δ ∅ (Recv q (Val (ChanV (c,p) π))) t ->
  ∃ n (ts : fin n -> type) (ss : fin n -> session_type),
    Δ = {[ (c,p) := RecvT n (π q) ts ss ]} ∧
    ∀ (j : fin n) Δy y, vtyped Δy y (ts j) -> {[ (c,p) := ss j ]} ##ₘ Δy ->
      rtyped ({[ (c,p) := ss j ]} ∪ Δy) ∅
        (Val (InjNV (fin_to_nat j) (PairV (ChanV (c,p) π) y))) t.
Proof.
  intros H.
  destruct (rtyped_inv_Recv _ _ _ _ _ H) as (n & ts & r & H1 & Ht).
  apply rtyped_inv_Val in H1 as [_ H1].
  destruct (vtyped_chan_inv _ _ _ H1) as (c' & q' & π' & σ & τ & Hv & -> & Hσ & Hτ).
  injection Hv as -> -> ->.
  destruct (chan_recv_inv _ _ _ _ _ _ _ Hσ Hτ) as (ts' & ss & -> & Hts & Hss).
  exists n, ts', ss. split; [done|].
  intros j Δy y Hy Hd.
  eapply RIso; [exact Ht|].
  apply RVal; [exact RB2b_env_empty|].
  apply (VInjN _ n (λ i, PairT (ChanT (r i)) (ts i)) j).
  simpl. apply VPair; [done| |].
  - apply VChan, Hss.
  - eapply VIso; [|exact Hy]. apply Hts.
Qed.

Lemma close_inv Δ t c p π :
  rtyped Δ ∅ (Close (Val (ChanV (c,p) π))) t ->
  Δ = {[ (c,p) := EndT ]} ∧ rtyped ∅ ∅ (Val UnitV) t.
Proof.
  intros H. apply rtyped_inv_Close in H as [H Ht].
  apply rtyped_inv_Val in H as [_ H].
  destruct (vtyped_chan_inv _ _ _ H) as (c' & q' & π' & σ & τ & Hv & -> & Hσ & Hτ).
  injection Hv as -> -> ->.
  rewrite (chan_end_inv _ _ _ Hσ Hτ). split; [done|].
  eapply RIso; [exact Ht|]. apply RVal; [exact RB2b_env_empty|apply VUnit].
Qed.

Lemma RB2b_du_empty n (fΓ : fin n -> envT) :
  disj_union n ∅ fΓ -> ∀ p, fΓ p = ∅.
Proof.
  intros Hd p. apply map_eq. intros x. rewrite lookup_empty.
  destruct (fΓ p !! x) as [t|] eqn:E; [|done].
  exfalso. assert (Hx := du_left _ _ _ Hd p x t).
  assert (Hx2 : fΓ p !! x ≡ Some t) by (rewrite E; constructor; apply type_equiv_refl).
  specialize (Hx Hx2). rewrite lookup_empty in Hx. inversion Hx.
Qed.

Lemma spawn_inv Δ t n (f : fin n -> expr) :
  rtyped Δ ∅ (Spawn n f) t ->
  ∃ (σs : fin (S n) -> session_type) (fΔ : fin n -> ctxE),
    consistent (S n) σs ∧ dunion n Δ fΔ ∧
    (∀ p, rtyped (fΔ p) ∅ (f p) (FunT (ChanT (σs (FS p))) UnitT)) ∧
    (∀ c, rtyped {[ (c,0) := σs 0%fin ]} ∅ (Val (ChanV (c,0) id)) t).
Proof.
  intros H.
  destruct (rtyped_inv_Spawn _ _ _ _ _ H) as (σs & fΔ & fΓ & Hc & Hdu & Hdn & Hf & Ht).
  pose proof (RB2b_du_empty _ _ Hdu) as He.
  exists σs, fΔ. split; [exact Hc|]. split; [exact Hdn|]. split.
  - intros p. specialize (Hf p). rewrite He in Hf. exact Hf.
  - intros c. eapply RIso; [exact Ht|].
    apply RB2b_chan_val with (σ := σs 0%fin); [exact RB2b_env_empty|apply relabelT_id|done].
Qed.

Lemma app_chan_typed Δp v (e : endpoint) (σ : session_type) :
  rtyped Δp ∅ (Val v) (FunT (ChanT σ) UnitT) -> Δp ##ₘ {[ e := σ ]} ->
  rtyped (Δp ∪ {[ e := σ ]}) ∅ (App (Val v) (Val (ChanV e id))) UnitT.
Proof.
  intros H Hd. destruct e as [c q].
  assert (Hdisj : disj (∅ : envT) ∅).
  { intros i t1 t2 H1. rewrite lookup_empty in H1. discriminate. }
  assert (H2 : rtyped {[ (c,q) := σ ]} (∅ : envT) (Val (ChanV (c,q) id)) (ChanT σ)).
  { apply RB2b_chan_val with (σ := σ); [exact RB2b_env_empty|apply relabelT_id|done]. }
  pose proof (RApp _ _ _ _ _ _ _ _ Hd Hdisj H H2) as R.
  rewrite (left_id_L (∅ : envT) union) in R. exact R.
Qed.

(* ---- membership in fin_union ---- *)
Lemma RB2b_elem_of_big_union_list (x : object) (l : list (gset object)) :
  x ∈ foldr (∪) ∅ l ↔ ∃ s, s ∈ l ∧ x ∈ s.
Proof.
  induction l as [|a l IH]; simpl.
  - set_solver.
  - rewrite elem_of_union, IH. split.
    + intros [?|(s&?&?)]; [exists a|exists s]; set_solver.
    + intros (s&Hs&?). apply elem_of_cons in Hs as [->|?]; [left|right]; eauto.
Qed.

Lemma RB2b_elem_of_fin_union n (f : fin n -> gset object) x :
  x ∈ fin_union n f ↔ ∃ i, x ∈ f i.
Proof.
  unfold fin_union, big_union, fin_gset, set_fold; simpl.
  rewrite RB2b_elem_of_big_union_list. split.
  - intros (s & Hs & Hx). apply elem_of_elements, elem_of_list_to_set in Hs.
    unfold fin_list in Hs. apply elem_of_vlookup in Hs as (i & Hi).
    rewrite lookup_fun_to_vec in Hi. exists i. by rewrite Hi.
  - intros (i & Hx). exists (f i). split; [|done].
    apply elem_of_elements, elem_of_list_to_set. unfold fin_list.
    apply elem_of_vlookup. exists i. apply lookup_fun_to_vec.
Qed.

Lemma RB2b_elem_chans_of x Δ : x ∈ chans_of Δ ↔ ∃ e σ, x = Chan (fst e) ∧ Δ !! e = Some σ.
Proof.
  unfold chans_of. rewrite elem_of_map. split.
  - intros (e & -> & He). apply elem_of_dom in He as [σ Hσ]. eauto.
  - intros (e & σ & -> & H). exists e. split; [done|]. apply elem_of_dom. eauto.
Qed.

Lemma RB2b_chans_of_empty : chans_of ∅ = ∅.
Proof.
  apply set_eq. intros x. rewrite RB2b_elem_chans_of. split; [|set_solver].
  intros (e & σ & _ & H).
  assert (H' : (∅ : gmap endpoint session_type) !! e = Some σ) by exact H.
  rewrite lookup_empty in H'. discriminate.
Qed.

Lemma RB2b_chans_of_singleton c q σ : chans_of {[ (c,q) := σ ]} = {[ Chan c ]}.
Proof.
  apply set_eq. intros x. rewrite RB2b_elem_chans_of, elem_of_singleton. split.
  - intros (e & σ' & -> & H). apply lookup_singleton_Some in H as [<- _]. done.
  - intros ->. exists (c,q), σ. split; [done|]. apply lookup_singleton_eq.
Qed.

Lemma RB2b_chans_of_union Δ1 Δ2 : chans_of (Δ1 ∪ Δ2) = chans_of Δ1 ∪ chans_of Δ2.
Proof.
  apply set_eq. intros x. rewrite elem_of_union, !RB2b_elem_chans_of. split.
  - intros (e & σ & -> & H). apply lookup_union_Some_raw in H as [H|[_ H]]; [left|right]; eauto.
  - intros [(e & σ & -> & H)|(e & σ & -> & H)].
    + exists e, σ. split; [done|]. apply lookup_union_Some_raw. by left.
    + destruct (Δ1 !! e) as [σ'|] eqn:E.
      * exists e, σ'. split; [done|]. apply lookup_union_Some_raw. by left.
      * exists e, σ. split; [done|]. apply lookup_union_Some_raw. by right.
Qed.

Scheme RB2b_vtyped_mut := Induction for vtyped Sort Prop
with RB2b_rtyped_mut := Induction for rtyped Sort Prop.
Combined Scheme RB2b_mut from RB2b_vtyped_mut, RB2b_rtyped_mut.

Lemma RB2b_fin_union_eq n (f : fin n -> gset object) (D : gset object) :
  (n = 0 -> D = ∅) -> (∀ i, f i = D) -> fin_union n f = D.
Proof.
  intros H0 Hf. apply set_eq. intros x. rewrite RB2b_elem_of_fin_union. split.
  - intros [i Hi]. by rewrite Hf in Hi.
  - intros Hx. destruct n as [|n].
    + rewrite (H0 eq_refl) in Hx. set_solver.
    + exists 0%fin. by rewrite Hf.
Qed.

Lemma RB2b_refs :
  (∀ Δ v t, vtyped Δ v t -> val_refs v = chans_of Δ) ∧
  (∀ Δ Γ e t, rtyped Δ Γ e t -> expr_refs e = chans_of Δ).
Proof.
  apply RB2b_mut; intros; simpl;
    rewrite ?RB2b_chans_of_union, ?RB2b_chans_of_empty, ?RB2b_chans_of_singleton.
  all: try (repeat match goal with
    | H : _ = chans_of _ |- _ => rewrite H end; done).
  - (* MatchSum *)
    rewrite H, H0, H1. set_solver.
  - (* MatchSumN *)
    rewrite H. f_equal.
    apply RB2b_fin_union_eq; [intros ->; rewrite (e1 eq_refl); apply RB2b_chans_of_empty|]. intros i. unfold compose. apply H0.
  - (* Spawn *)
    apply set_eq. intros x. rewrite RB2b_elem_of_fin_union.
    rewrite RB2b_elem_chans_of. destruct d0 as [_ Hd]. split.
    + intros [i Hi]. unfold compose in Hi. rewrite H in Hi.
      apply RB2b_elem_chans_of in Hi as (e & σ & -> & He).
      exists e, σ. split; [done|]. apply Hd. eauto.
    + intros (e & σ & -> & He). apply Hd in He as [i Hi].
      exists i. unfold compose. rewrite H. apply RB2b_elem_chans_of. eauto.
Qed.

Lemma rtyped_refs Δ Γ e t : rtyped Δ Γ e t -> expr_refs e = chans_of Δ.
Proof. exact (proj2 RB2b_refs Δ Γ e t). Qed.

Lemma vtyped_refs Δ v t : vtyped Δ v t -> val_refs v = chans_of Δ.
Proof. exact (proj1 RB2b_refs Δ v t). Qed.
(* END RB2b *)
(* BEGIN RC *)
Lemma buf_typed_nil_inv Δ tb : buf_typed Δ [] tb -> Δ = ∅ ∧ tb = [].
Proof. intros H. inversion H; subst; done. Qed.

Lemma buf_typed_cons_inv Δ i y buf tb' : buf_typed Δ ((i,y) :: buf) tb' ->
  ∃ t tb Δ1 Δ2, tb' = (i,t) :: tb ∧ Δ = Δ1 ∪ Δ2 ∧ Δ1 ##ₘ Δ2 ∧
    vtyped Δ1 y t ∧ buf_typed Δ2 buf tb.
Proof.
  intros H. inversion H; subst.
  eexists _, _, _, _. repeat split; eauto.
Qed.

Lemma buf_typed_snoc Δ buf tb Δy i y t :
  buf_typed Δ buf tb -> vtyped Δy y t -> Δ ##ₘ Δy ->
  buf_typed (Δ ∪ Δy) (buf ++ [(i,y)]) (tb ++ [(i,t)]).
Proof.
  intros Hb. induction Hb; intros Hy Hd.
  - simpl. rewrite (map_union_comm ∅ Δy (map_disjoint_empty_l _)).
    constructor; [apply map_disjoint_empty_r|done|constructor].
  - simpl. rewrite <-(assoc_L (∪)).
    apply map_disjoint_union_l in Hd as [Hd1 Hd2].
    constructor.
    + apply map_disjoint_union_r_2; done.
    + done.
    + apply IHHb; done.
Qed.

Lemma RC_chans_of_union (Δ1 Δ2 : gmap endpoint session_type) : chans_of (Δ1 ∪ Δ2) = chans_of Δ1 ∪ chans_of Δ2.
Proof. unfold chans_of. by rewrite (dom_union_L Δ1 Δ2), set_map_union_L. Qed.

Lemma RC_chans_of_empty : chans_of ∅ = ∅.
Proof. unfold chans_of.
  assert (dom (∅ : ctxE) = (∅ : gset endpoint)) as ->.
  { apply dom_empty_L. }
  apply set_map_empty.
Qed.

(* the owned endpoints of a typed buffer are referenced by the buffer *)
Lemma buf_typed_refs Δ buf tb : buf_typed Δ buf tb -> chans_of Δ ⊆ buf_refs buf.
Proof.
  intros Hb. induction Hb.
  - rewrite RC_chans_of_empty. set_solver.
  - rewrite RC_chans_of_union. erewrite <-vtyped_refs by done.
    simpl. set_solver.
Qed.

Lemma gmap_slice_lookup (h : heap) c q : gmap_slice h c !! q = h !! (c,q).
Proof.
  unfold gmap_slice.
  pose proof (lookup_map_curry (M1:=gmap session) (M2:=gmap participant) h c q) as Hc.
  assert (Hm : default ∅ (map_curry (M1:=gmap session) (M2:=gmap participant) h !! c) !! q = h !! (c,q)).
  { destruct (map_curry (M1:=gmap session) (M2:=gmap participant) h !! c) as [g|]; simpl in *; [done|].
    by rewrite lookup_empty. }
  exact Hm.
Qed.

Lemma RC_map_union_elem `{Countable K, Countable A} {V} (f : V -> gset A) (m : gmap K V) x :
  x ∈ map_union f m <-> ∃ k v, m !! k = Some v ∧ x ∈ f v.
Proof.
  induction m as [|i y m Hi IH] using map_ind.
  - unfold map_union. rewrite map_fold_empty. split.
    + set_solver.
    + intros (k & v & Hk & _). rewrite lookup_empty in Hk. done.
  - unfold map_union. rewrite map_fold_insert_L.
    + fold (map_union f m). rewrite elem_of_union, IH. split.
      * intros [Hx|(k & v & Hk & Hx)].
        -- exists i, y. rewrite lookup_insert_eq. done.
        -- exists k, v. split; [|done].
           rewrite lookup_insert_ne; [done|]. intros ->. congruence.
      * intros (k & v & Hk & Hx).
        destruct (decide (i = k)) as [->|Hne].
        -- rewrite lookup_insert_eq in Hk. injection Hk as <-. by left.
        -- rewrite lookup_insert_ne in Hk by done. right. eauto.
    + intros. apply set_eq. intros z. set_solver.
    + done.
Qed.

Lemma bufs_refs_sub (h : heap) c q p m buf :
  h !! (c,q) = Some m -> m !! p = Some buf ->
  buf_refs buf ⊆ bufs_refs (gmap_slice h c).
Proof.
  intros Hm Hb x Hx. unfold bufs_refs. apply RC_map_union_elem.
  exists q, m. rewrite gmap_slice_lookup. split; [done|].
  apply RC_map_union_elem. eauto.
Qed.

Lemma RC_push_lookup `{Countable A, Countable B} {V} (p : A) (q : B) (x : V)
    (bufss : bufsT A B V) q' :
  push p q x bufss !! q' =
  if decide (q' = q) then (alter (λ buf, buf ++ [x]) p) <$> (bufss !! q) else bufss !! q'.
Proof.
  unfold push. destruct (decide (q' = q)) as [->|Hne].
  - by rewrite lookup_alter_eq.
  - by rewrite lookup_alter_ne by done.
Qed.

Definition RC_get `{Countable A, Countable B} {V} (bufss : bufsT A B V) (q : B) (p : A) : option (list V) :=
  match bufss !! q with Some m => m !! p | None => None end.

Lemma RC_push_buf `{Countable A, Countable B} {V} (p : A) (q : B) (x : V)
    (bufss : bufsT A B V) q' p' :
  RC_get (push p q x bufss) q' p' =
  if decide (q' = q ∧ p' = p) then
    (match RC_get bufss q' p' with Some b => Some (b ++ [x]) | None => None end)
  else RC_get bufss q' p'.
Proof.
  unfold RC_get. rewrite RC_push_lookup. destruct (decide (q' = q)) as [->|Hne].
  - destruct (bufss !! q) as [m|]; simpl.
    + destruct (decide (p' = p)) as [->|Hp].
      * rewrite lookup_alter_eq. rewrite decide_True by done.
        destruct (m !! p); simpl; done.
      * rewrite lookup_alter_ne by done. rewrite decide_False by naive_solver. done.
    + destruct (decide (q = q ∧ p' = p)); done.
  - rewrite decide_False by naive_solver. done.
Qed.

Lemma RC_pop_inv `{Countable A, Countable B} {V} (p : A) (q : B) (bufss : bufsT A B V) v bufss' :
  pop p q bufss = Some (v, bufss') ->
  ∃ bufs buf, bufss !! q = Some bufs ∧ bufs !! p = Some (v :: buf) ∧
    bufss' = <[ q := <[ p := buf ]> bufs ]> bufss.
Proof.
  unfold pop. destruct (bufss !! q) as [bufs|] eqn:Hq; [|done].
  destruct (bufs !! p) as [[|v0 buf]|] eqn:Hp; try done.
  intros Hh. injection Hh as <- <-. eauto.
Qed.

Lemma RC_pop_intro `{Countable A, Countable B} {V} (p : A) (q : B) (bufss : bufsT A B V) bufs v buf :
  bufss !! q = Some bufs -> bufs !! p = Some (v :: buf) ->
  pop p q bufss = Some (v, <[ q := <[ p := buf ]> bufs ]> bufss).
Proof. intros Hq Hp. unfold pop. by rewrite Hq, Hp. Qed.

Lemma RC_pop_none `{Countable A, Countable B} {V} (p : A) (q : B) (bufss : bufsT A B V) :
  pop p q bufss = None ->
  (∀ bufs, bufss !! q = Some bufs -> bufs !! p = None ∨ bufs !! p = Some []).
Proof.
  unfold pop. intros Hpop bufs Hq. rewrite Hq in Hpop.
  destruct (bufs !! p) as [[|v0 buf]|]; auto; done.
Qed.

Lemma RC_pop_get `{Countable A, Countable B} {V} (p : A) (q : B) (bufss : bufsT A B V) v bufss' :
  pop p q bufss = Some (v, bufss') ->
  ∃ buf, RC_get bufss q p = Some (v :: buf) ∧
    (∀ q' p', RC_get bufss' q' p' =
      if decide (q' = q ∧ p' = p) then Some buf else RC_get bufss q' p') ∧
    (∀ q', is_Some (bufss' !! q') <-> is_Some (bufss !! q')).
Proof.
  intros Hp. apply RC_pop_inv in Hp as (bufs & buf & Hq & Hp & ->).
  exists buf. split; [|split].
  - unfold RC_get. by rewrite Hq, Hp.
  - intros q' p'. unfold RC_get.
    destruct (decide (q' = q)) as [->|Hne].
    + rewrite lookup_insert_eq, Hq. destruct (decide (p' = p)) as [->|Hp'].
      * rewrite lookup_insert_eq. by rewrite decide_True.
      * rewrite lookup_insert_ne by done. rewrite decide_False by naive_solver. done.
    + rewrite lookup_insert_ne by done. rewrite decide_False by naive_solver. done.
  - intros q'. rewrite lookup_insert_is_Some'.
    split.
    + intros [->|Hq']; [|done]. rewrite Hq. eauto.
    + intros Hq'. by right.
Qed.

Lemma RC_get_pop `{Countable A, Countable B} {V} (p : A) (q : B) (bufss : bufsT A B V) v buf :
  RC_get bufss q p = Some (v :: buf) ->
  ∃ bufss', pop p q bufss = Some (v, bufss').
Proof.
  unfold RC_get. destruct (bufss !! q) as [bufs|] eqn:Hq; [|done].
  intros Hp. eexists. by apply (RC_pop_intro p q bufss bufs v buf).
Qed.

Lemma RC_pop_none_get `{Countable A, Countable B} {V} (p : A) (q : B) (bufss : bufsT A B V) :
  pop p q bufss = None -> RC_get bufss q p = None ∨ RC_get bufss q p = Some [].
Proof.
  intros Hp. unfold RC_get.
  destruct (bufss !! q) as [m|] eqn:Hq; [|by left].
  apply (RC_pop_none _ _ _ Hp m Hq).
Qed.

(* push / pop on the real heap, seen through hbuf *)
Lemma hbuf_push (h : heap) c p q' j y c' x p' :
  hbuf (push p (c,q') (j,y) h) c' x p' =
  if decide (c' = c ∧ x = q' ∧ p' = p) then
    (match hbuf h c' x p' with Some b => Some (b ++ [(j,y)]) | None => None end)
  else hbuf h c' x p'.
Proof.
  match goal with |- ?l = ?r => change (RC_get (push p (c,q') (j,y) h) (c',x) p' = r) end.
  rewrite (RC_push_buf p (c,q') (j,y) h (c',x) p').
  unfold RC_get, hbuf.
  destruct (decide ((c',x) = (c,q') ∧ p' = p)) as [[Heq ->]|Hn].
  - injection Heq as -> ->. rewrite decide_True by done.
    done.
  - rewrite decide_False; [done|].
    intros (-> & -> & ->). apply Hn. done.
Qed.

Lemma live_push (h : heap) p e (x : entryT) e' : live (push p e x h) e' <-> live h e'.
Proof.
  unfold live, push. apply lookup_alter_is_Some.
Qed.

Lemma pop_hbuf (h h' : heap) c q p x :
  pop p (c,q) h = Some (x, h') ->
  ∃ buf, hbuf h c q p = Some (x :: buf) ∧
    (∀ c' q' p', hbuf h' c' q' p' =
      if decide (c' = c ∧ q' = q ∧ p' = p) then Some buf else hbuf h c' q' p') ∧
    (∀ e, live h' e <-> live h e).
Proof.
  intros Hp. destruct (RC_pop_get _ _ _ _ _ Hp) as (buf & H1 & H2 & H3).
  exists buf. split; [exact H1|split].
  - intros c' q' p'. refine (eq_trans (H2 (c',q') p') _).
    destruct (decide (c' = c ∧ q' = q ∧ p' = p)) as [(->&->&->)|Hn].
    + rewrite !decide_True by done. done.
    + assert (Hn2 : ¬ ((c',q') = (c,q) ∧ p' = p)).
      { intros [Hh ->]. injection Hh as -> ->. apply Hn. done. }
      destruct (decide (c' = c ∧ q' = q ∧ p' = p)); [contradiction|].
      destruct (decide ((c',q') = (c,q) ∧ p' = p)); [contradiction|]. done.
  - intros e. exact (H3 e).
Qed.

Lemma pop_tbuf (bufs : bufsT participant participant sentryT) p q (x : sentryT) buf :
  tbuf bufs q p = Some (x :: buf) ->
  ∃ bufs', pop p q bufs = Some (x, bufs') ∧
    (∀ q' p', tbuf bufs' q' p' =
      if decide (q' = q ∧ p' = p) then Some buf else tbuf bufs q' p') ∧
    (∀ q', is_Some (bufs' !! q') <-> is_Some (bufs !! q')).
Proof.
  intros H1. destruct (RC_get_pop _ _ _ _ _ H1) as [bufs' Hp].
  exists bufs'. split; [done|].
  destruct (RC_pop_get _ _ _ _ _ Hp) as (buf' & H2 & H3 & H4).
  assert (H1' : RC_get bufs q p = Some (x :: buf)) by exact H1.
  rewrite H1' in H2. injection H2 as <-.
  split; [|done]. intros q' p'. exact (H3 q' p').
Qed.

Lemma pop_tbuf_inv (bufs : bufsT participant participant sentryT) p q x bufs' :
  pop p q bufs = Some (x, bufs') ->
  ∃ buf, tbuf bufs q p = Some (x :: buf) ∧
    (∀ q' p', tbuf bufs' q' p' =
      if decide (q' = q ∧ p' = p) then Some buf else tbuf bufs q' p') ∧
    (∀ q', is_Some (bufs' !! q') <-> is_Some (bufs !! q')).
Proof.
  intros Hp. destruct (RC_pop_get _ _ _ _ _ Hp) as (buf & H1 & H2 & H3).
  exists buf. split; [exact H1|split]; [|done].
  intros q' p'. exact (H2 q' p').
Qed.

Lemma pop_none_hbuf (h : heap) c q p :
  is_Some (h !! (c,q)) -> pop p (c,q) h = None ->
  hbuf h c q p = None ∨ hbuf h c q p = Some [].
Proof.
  intros _ Hp. exact (RC_pop_none_get _ _ _ Hp).
Qed.

Lemma pop_none_tbuf (bufs : bufsT participant participant sentryT) q p :
  pop p q bufs = None -> tbuf bufs q p = None ∨ tbuf bufs q p = Some [].
Proof.
  intros Hp. exact (RC_pop_none_get _ _ _ Hp).
Qed.

Lemma push_tbuf (bufs : bufsT participant participant sentryT) p q (x : sentryT) q' p' :
  tbuf (push p q x bufs) q' p' =
  if decide (q' = q ∧ p' = p) then
    (match tbuf bufs q' p' with Some b => Some (b ++ [x]) | None => None end)
  else tbuf bufs q' p'.
Proof.
  unfold tbuf. apply RC_push_buf.
Qed.

Lemma push_dom (bufs : bufsT participant participant sentryT) p q (x : sentryT) q' :
  is_Some (push p q x bufs !! q') <-> is_Some (bufs !! q').
Proof.
  unfold push. apply lookup_alter_is_Some.
Qed.

Lemma RC_delete_get `{Countable A, Countable B} {V} (q : B) (bufss : bufsT A B V) q' p' :
  RC_get (delete q bufss) q' p' = if decide (q' = q) then None else RC_get bufss q' p'.
Proof.
  unfold RC_get. destruct (decide (q' = q)) as [->|Hn].
  - by rewrite lookup_delete_eq.
  - by rewrite lookup_delete_ne by done.
Qed.

Lemma delete_hbuf (h : heap) c p c' q' p' :
  hbuf (delete (c,p) h) c' q' p' =
  if decide (c' = c ∧ q' = p) then None else hbuf h c' q' p'.
Proof.
  refine (eq_trans (RC_delete_get (c,p) h (c',q') p') _).
  destruct (decide (c' = c ∧ q' = p)) as [[-> ->]|Hn].
  - destruct (decide ((c,p) = (c,p))); done.
  - destruct (decide ((c',q') = (c,p))) as [Heq|]; [|done].
    exfalso. apply Hn. by injection Heq as -> ->.
Qed.

Lemma delete_tbuf (bufs : bufsT participant participant sentryT) p q' p' :
  tbuf (delete p bufs) q' p' = if decide (q' = p) then None else tbuf bufs q' p'.
Proof. exact (RC_delete_get p bufs q' p'). Qed.

Lemma RC_list_to_mapi'_lookup {A} (xs : list A) k j :
  list_to_mapi' xs k !! j = if decide (k ≤ j) then xs !! (j - k) else None.
Proof.
  revert k. induction xs as [|x xs IH]; intros k; simpl.
  - rewrite lookup_empty. destruct (decide (k ≤ j)); done.
  - destruct (decide (k = j)) as [->|Hne].
    + rewrite lookup_insert_eq. rewrite decide_True by lia. by rewrite Nat.sub_diag.
    + rewrite lookup_insert_ne by done. rewrite IH.
      destruct (decide (S k ≤ j)) as [H1|H1], (decide (k ≤ j)) as [H2|H2].
      * replace (j - k) with (S (j - S k)) by lia. done.
      * exfalso. lia.
      * exfalso. lia.
      * done.
Qed.

Lemma RC_fin_list_length {A} n (f : fin n -> A) : length (fin_list n f) = n.
Proof. unfold fin_list. apply length_vec_to_list. Qed.

Lemma RC_fin_list_lookup {A} n (f : fin n -> A) (i : fin n) :
  fin_list n f !! fin_to_nat i = Some (f i).
Proof.
  unfold fin_list. apply vlookup_lookup. apply lookup_fun_to_vec.
Qed.

Lemma RC_fin_gmap_get {A} n (f : fin n -> A) j : fin_gmap n f !! j = fin_list n f !! j.
Proof.
  unfold fin_gmap, list_to_mapi, compose. rewrite RC_list_to_mapi'_lookup.
  rewrite decide_True by lia. by rewrite Nat.sub_0_r.
Qed.

Lemma RC_fin_gmap_lookup {A} n (f : fin n -> A) (i : fin n) :
  fin_gmap n f !! fin_to_nat i = Some (f i).
Proof. rewrite RC_fin_gmap_get. apply RC_fin_list_lookup. Qed.

Lemma RC_fin_gmap_ge {A} n (f : fin n -> A) j : n ≤ j -> fin_gmap n f !! j = None.
Proof.
  intros Hj. rewrite RC_fin_gmap_get. apply lookup_ge_None_2.
  rewrite RC_fin_list_length. done.
Qed.

Lemma RC_fin_gmap_lt {A} n (f : fin n -> A) j (Hj : j < n) :
  fin_gmap n f !! j = Some (f (nat_to_fin Hj)).
Proof.
  pose proof (RC_fin_gmap_lookup n f (nat_to_fin Hj)) as H.
  rewrite fin_to_nat_to_fin in H. done.
Qed.

Lemma RC_init_chans_get (A : Type) n q p :
  RC_get (init_chans n : bufsT participant participant A) q p =
  if decide (q < n ∧ p < n) then Some [] else None.
Proof.
  unfold RC_get, init_chans.
  destruct (decide (q < n)) as [Hq|Hq].
  - rewrite (RC_fin_gmap_lt n _ q Hq).
    destruct (decide (p < n)) as [Hp|Hp].
    + rewrite (RC_fin_gmap_lt n _ p Hp). rewrite decide_True by done. done.
    + rewrite RC_fin_gmap_ge by lia. rewrite decide_False by naive_solver. done.
  - rewrite RC_fin_gmap_ge by lia. rewrite decide_False by naive_solver. done.
Qed.

Lemma RC_fst_prod_map {A B C} (f : A -> C) (l : list (A * B)) :
  (prod_map f id <$> l).*1 = f <$> l.*1.
Proof. induction l as [|[a b] l IH]; simpl; [done|]. f_equal. exact IH. Qed.

Lemma RC_unslice_Some `{Countable K1, Countable K2} {A} (m : gmap K2 A) (c : K1) k v :
  gmap_unslice m c !! k = Some v <-> ∃ q, k = (c,q) ∧ m !! q = Some v.
Proof.
  unfold gmap_unslice, map_kmap.
  assert (Hinj : base.Inj eq eq (λ y : K2, (c,y))).
  { intros y1 y2 Hy. by injection Hy. }
  rewrite <-elem_of_list_to_map.
  - rewrite list_elem_of_fmap. split.
    + intros ([q v'] & Hy & Hin). simpl in Hy. injection Hy as -> ->.
      exists q. split; [done|]. by apply elem_of_map_to_list.
    + intros (q & -> & Hm). exists (q,v). split; [done|]. by apply elem_of_map_to_list.
  - rewrite RC_fst_prod_map. apply (NoDup_fmap_2 (λ y : K2, (c,y))).
    all: first [exact Hinj | apply NoDup_fst_map_to_list].
Qed.

Lemma RC_unslice_lookup `{Countable K1, Countable K2} {A} (m : gmap K2 A) (c c' : K1) (q : K2) :
  gmap_unslice m c !! (c',q) = if decide (c' = c) then m !! q else None.
Proof.
  destruct (gmap_unslice m c !! (c',q)) as [v|] eqn:E.
  - apply RC_unslice_Some in E as (q0 & Hk & Hm). injection Hk as -> ->.
    rewrite decide_True by done. done.
  - destruct (decide (c' = c)) as [->|Hne]; [|done].
    destruct (m !! q) as [v|] eqn:Hm; [|done].
    exfalso. assert (Hs : gmap_unslice m c !! (c,q) = Some v) by (apply RC_unslice_Some; eauto).
    congruence.
Qed.

(* the effect of a spawn on the heap *)
Lemma RC_unslice_eq `{Countable K1, Countable K2} {A} (m : gmap K2 A) (c : K1) (q : K2) :
  gmap_unslice m c !! (c,q) = m !! q.
Proof. rewrite RC_unslice_lookup. by rewrite decide_True. Qed.

Lemma RC_unslice_ne `{Countable K1, Countable K2} {A} (m : gmap K2 A) (c c' : K1) (q : K2) :
  c' ≠ c -> gmap_unslice m c !! (c',q) = None.
Proof. intros Hne. rewrite RC_unslice_lookup. by rewrite decide_False. Qed.

Lemma RC_init_chans_dom (A : Type) n q :
  is_Some ((init_chans (S n) : bufsT participant participant A) !! q) <-> q < S n.
Proof.
  unfold init_chans. rewrite RC_fin_gmap_get, lookup_lt_is_Some, RC_fin_list_length. done.
Qed.

Lemma RC_eq_iff {P Q : Prop} : P = Q -> (P <-> Q).
Proof. intros ->. apply iff_refl. Qed.

Lemma spawn_heap_live n c (h : heap) c' q : (∀ p, h !! (c,p) = None) ->
  live (gmap_unslice (init_chans (S n)) c ∪ h) (c',q) <->
  (if decide (c' = c) then q < S n else live h (c',q)).
Proof.
  intros Hf. unfold live. destruct (decide (c' = c)) as [->|Hne].
  - assert (E : (gmap_unslice (init_chans (S n)) c ∪ h) !! (c,q) = (init_chans (S n) : bufsT participant participant entryT) !! q)
      by exact (eq_trans (lookup_union_l _ _ _ (Hf q)) (RC_unslice_eq _ _ _)).
    refine (iff_trans (RC_eq_iff (f_equal is_Some E)) _).
    apply RC_init_chans_dom.
  - assert (E : (gmap_unslice (init_chans (S n)) c ∪ h) !! (c',q) = h !! (c',q))
      by exact (lookup_union_r _ _ _ (RC_unslice_ne _ _ _ _ Hne)).
    refine (iff_trans (RC_eq_iff (f_equal is_Some E)) _).
    done.
Qed.

Lemma spawn_hbuf n c (h : heap) c' q p : (∀ p, h !! (c,p) = None) ->
  hbuf (gmap_unslice (init_chans (S n)) c ∪ h) c' q p =
  if decide (c' = c) then (if decide (q < S n ∧ p < S n) then Some [] else None)
  else hbuf h c' q p.
Proof.
  intros Hf. unfold hbuf. destruct (decide (c' = c)) as [->|Hne].
  - assert (E : (gmap_unslice (init_chans (S n)) c ∪ h) !! (c,q) = (init_chans (S n) : bufsT participant participant entryT) !! q)
      by exact (eq_trans (lookup_union_l _ _ _ (Hf q)) (RC_unslice_eq _ _ _)).
    refine (eq_trans (f_equal (λ z : option (gmap participant (list entryT)),
      match z with Some m => m !! p | None => None end) E) _).
    exact (RC_init_chans_get entryT (S n) q p).
  - assert (E : (gmap_unslice (init_chans (S n)) c ∪ h) !! (c',q) = h !! (c',q))
      by exact (lookup_union_r _ _ _ (RC_unslice_ne _ _ _ _ Hne)).
    refine (eq_trans (f_equal (λ z : option (gmap participant (list entryT)),
      match z with Some m => m !! p | None => None end) E) _).
    done.
Qed.

Lemma init_chans_tbuf n q p :
  tbuf (init_chans (S n) : bufsT participant participant sentryT) q p =
  if decide (q < S n ∧ p < S n) then Some [] else None.
Proof.
  exact (RC_init_chans_get sentryT (S n) q p).
Qed.

Lemma init_chans_dom n (A : Type) q :
  is_Some ((init_chans (S n) : bufsT participant participant A) !! q) <-> q < S n.
Proof. apply RC_init_chans_dom. Qed.

Lemma fin_gmap_lookup n (σs : fin n -> session_type) (i : fin n) :
  fin_gmap n σs !! fin_to_nat i = Some (σs i).
Proof. apply RC_fin_gmap_lookup. Qed.

Lemma fin_gmap_lookup_ge n (σs : fin n -> session_type) j :
  n ≤ j -> fin_gmap n σs !! j = None.
Proof. apply RC_fin_gmap_ge. Qed.

Lemma init_threads_length c n (fv : fin n -> val) : length (init_threads c n fv) = n.
Proof. unfold init_threads. apply RC_fin_list_length. Qed.

Lemma init_threads_lookup c n (fv : fin n -> val) (i : fin n) :
  init_threads c n fv !! fin_to_nat i =
  Some (App (Val (fv i)) (Val (ChanV (c, S (fin_to_nat i)) id))).
Proof.
  unfold init_threads.
  exact (RC_fin_list_lookup n (λ i, App (Val (fv i)) (Val (ChanV (c, S (fin_to_nat i)) id))) i).
Qed.

(* a fresh session exists *)
Lemma fresh_session (h : heap) : ∃ c, ∀ p, h !! (c,p) = None.
Proof.
  exists (fresh (set_map fst (dom h) : gset nat)). intros p.
  destruct (h !! (fresh (set_map fst (dom h) : gset nat), p)) as [x|] eqn:E; [|done].
  exfalso. apply (is_fresh (set_map fst (dom h) : gset nat)).
  apply elem_of_map. exists (fresh (set_map fst (dom h) : gset nat), p). split; [done|].
  apply elem_of_dom. eauto.
Qed.

(* END RC *)
(* BEGIN RD *)
From Stdlib Require Classical_Prop.
Definition RD1_child (own : endpoint -> object) (ori : endpoint -> bool) (e : endpoint) : object :=
  if ori e then own e else Chan (fst e).
Definition RD1_par (own : endpoint -> object) (ori : endpoint -> bool) (e : endpoint) : object :=
  if ori e then Chan (fst e) else own e.

Inductive RD1_tc {A} (R : A -> A -> Prop) : A -> A -> Prop :=
  | RD1_tc_once x y : R x y -> RD1_tc R x y
  | RD1_tc_r x y z : RD1_tc R x y -> R y z -> RD1_tc R x z.

Lemma RD1_tc_l {A} (R : A -> A -> Prop) x y z : R x y -> RD1_tc R y z -> RD1_tc R x z.
Proof. intros H1 H2. induction H2; eauto using RD1_tc. Qed.

Lemma RD1_acc_tc {A} (R : A -> A -> Prop) x : Acc R x -> Acc (RD1_tc R) x.
Proof.
  induction 1 as [x _ IH]. constructor. intros y Hy.
  inversion Hy as [? ? Hr|? w ? Hw Hr]; subst.
  - by apply IH.
  - destruct (IH w Hr) as [IHw]. by apply IHw.
Qed.

Lemma RD1_acc_irrefl {A} (R : A -> A -> Prop) x : Acc R x -> ¬ R x x.
Proof. induction 1 as [x _ IH]. intros Hx. exact (IH x Hx Hx). Qed.

Lemma RD1_parent_iff lv own ori x y :
  parent_of lv own ori x y <-> ∃ e, lv e ∧ RD1_child own ori e = x ∧ RD1_par own ori e = y.
Proof.
  unfold parent_of, RD1_child, RD1_par. split.
  - intros (e & Hl & [(Ho&Hr&?)|(Ho&Hr&?)]); exists e; rewrite Hr; naive_solver.
  - intros (e & Hl & Hc & Hp). exists e. split; [done|]. destruct (ori e); naive_solver.
Qed.

Lemma RD1_up_iff lv own ori x e :
  up_edge lv own ori x e <-> lv e ∧ RD1_child own ori e = x.
Proof. unfold up_edge, RD1_child. destruct (ori e); naive_solver. Qed.

Lemma RD1_old_step lv own ori e : lv e ->
  parent_of lv own ori (RD1_child own ori e) (RD1_par own ori e).
Proof. intros. apply RD1_parent_iff. eauto. Qed.

Lemma RD1_old_inj lv own ori e1 e2 : graph_ok lv own ori -> lv e1 -> lv e2 ->
  RD1_child own ori e1 = RD1_child own ori e2 -> e1 = e2.
Proof.
  intros [_ Hup] H1 H2 Heq. apply (Hup (RD1_child own ori e1)); apply RD1_up_iff; auto.
Qed.

Lemma RD1_two_cycle lv own ori x y : graph_ok lv own ori ->
  parent_of lv own ori x y -> parent_of lv own ori y x -> False.
Proof.
  intros [Hacc _] H1 H2.
  apply (RD1_acc_irrefl _ x (RD1_acc_tc _ x (Hacc x))).
  eapply RD1_tc_r; [apply RD1_tc_once|]; eauto.
Qed.

Lemma RD1_graph_ok_intro (P : object -> object -> Prop) lv own ori
    (φ : object -> object) (k : object -> nat) :
  (∀ x, Acc P x) ->
  (∀ e, lv e -> RD1_tc P (φ (RD1_par own ori e)) (φ (RD1_child own ori e)) ∨
     (φ (RD1_par own ori e) = φ (RD1_child own ori e) ∧
      k (RD1_par own ori e) < k (RD1_child own ori e))) ->
  (∀ e1 e2, lv e1 -> lv e2 -> RD1_child own ori e1 = RD1_child own ori e2 -> e1 = e2) ->
  graph_ok lv own ori.
Proof.
  intros HP Hstep Hinj. split.
  - assert (∀ z, Acc (RD1_tc P) z -> ∀ n x, φ x = z -> k x < n ->
              Acc (λ y x', parent_of lv own ori x' y) x) as Hmain.
    { induction 1 as [z _ IHz]. induction n as [|n IHn]; intros x Hx Hk; [lia|].
      constructor. intros y Hy. apply RD1_parent_iff in Hy as (e & Hl & Hc & Hp).
      subst x y z. destruct (Hstep e Hl) as [Ht|[Heq Hlt]].
      - eapply (IHz _ Ht (S (k (RD1_par own ori e)))); [done|lia].
      - apply IHn; [congruence|lia]. }
    intros x. eapply (Hmain (φ x)); [by apply RD1_acc_tc|done|]. instantiate (1 := S (k x)). lia.
  - intros x e1 e2 H1%RD1_up_iff H2%RD1_up_iff. apply Hinj; naive_solver.
Qed.

Lemma RD1_ends own ori ed a b :
  ((own ed = a ∧ Chan (fst ed) = b) ∨ (own ed = b ∧ Chan (fst ed) = a)) ->
  (RD1_child own ori ed = a ∧ RD1_par own ori ed = b) ∨
  (RD1_child own ori ed = b ∧ RD1_par own ori ed = a).
Proof. unfold RD1_child, RD1_par. destruct (ori ed); naive_solver. Qed.

Lemma graph_ok_empty (own : endpoint -> object) (ori : endpoint -> bool) : graph_ok (λ _, False) own ori.
Proof.
  split.
  - intros x. constructor. intros y (e & [] & _).
  - intros x e1 e2 [[] _].
Qed.

Lemma graph_ok_mono (lv lv' : endpoint -> Prop) (own : endpoint -> object) (ori : endpoint -> bool) :
  graph_ok lv own ori -> (∀ e, lv' e -> lv e) -> graph_ok lv' own ori.
Proof.
  intros [Hacc Hup] Hsub. split.
  - intros x. induction (Hacc x) as [x _ IH]. constructor.
    intros y (e & Hl & H). apply IH. exists e. auto.
  - intros x e1 e2 [H1 H1'] [H2 H2']. apply (Hup x); split; auto.
Qed.

Lemma graph_ok_no_loop (lv : endpoint -> Prop) (own : endpoint -> object) (ori : endpoint -> bool) (e : endpoint) :
  graph_ok lv own ori -> lv e -> own e ≠ Chan (fst e).
Proof.
  intros [Hacc _] Hl Heq.
  apply (RD1_acc_irrefl _ (own e) (Hacc (own e))).
  exists e. split; [done|]. destruct (ori e) eqn:?; [left|right]; naive_solver.
Qed.

Lemma RD1_comp own ori e :
  RD1_child own ori e = (if ori e then own e else Chan (fst e)) ∧
  RD1_par own ori e = (if ori e then Chan (fst e) else own e).
Proof. done. Qed.

Definition RD1_swap (a b x : object) : object :=
  if decide (x = a) then b else if decide (x = b) then a else x.

Lemma RD1_swap_inj a b x y : a ≠ b -> RD1_swap a b x = RD1_swap a b y -> x = y.
Proof. unfold RD1_swap. intros. repeat case_decide; congruence. Qed.

(* Moving the set S of edges from object a to the adjacent object b
   (adjacent through the live edge ed).  Edges of S are owned by a. *)
Lemma graph_ok_slide (lv : endpoint -> Prop) (own : endpoint -> object) (ori : endpoint -> bool) (a b : object) (ed : endpoint) (S : gset endpoint) :
  graph_ok lv own ori -> lv ed ->
  ((own ed = a ∧ Chan (fst ed) = b) ∨ (own ed = b ∧ Chan (fst ed) = a)) ->
  (∀ e, e ∈ S -> lv e ∧ own e = a ∧ e ≠ ed) ->
  ∃ ori', graph_ok lv (λ e, if decide (e ∈ S) then b else own e) ori'.
Proof.
  intros Hok Hled Hends HS.
  set (P := λ y x', parent_of lv own ori x' y).
  assert (HPacc : ∀ x, Acc P x) by apply Hok.
  assert (Hst : ∀ e, lv e -> P (RD1_par own ori e) (RD1_child own ori e))
    by (intros; by apply RD1_old_step).
  assert (Hinj : ∀ e1 e2, lv e1 -> lv e2 ->
            RD1_child own ori e1 = RD1_child own ori e2 -> e1 = e2)
    by (intros; by eapply RD1_old_inj).
  assert (Hab : a ≠ b).
  { intros <-. destruct Hends as [[H1 H2]|[H1 H2]];
      apply (graph_ok_no_loop lv own ori ed Hok Hled); congruence. }
  assert (HSe : ∀ e, e ∈ S ->
    (RD1_child own ori e = a ∧ RD1_par own ori e = Chan (fst e) ∧ ori e = true) ∨
    (RD1_child own ori e = Chan (fst e) ∧ RD1_par own ori e = a ∧ ori e = false)).
  { intros e He. destruct (HS e He) as (_&Ho&_). unfold RD1_child, RD1_par.
    destruct (ori e); naive_solver. }
  assert (HX : ∀ e, e ∈ S -> Chan (fst e) ≠ a ∧ Chan (fst e) ≠ b).
  { intros e He. destruct (HS e He) as (Hl&Ho&Hne). split.
    - intros Heq. apply (graph_ok_no_loop lv own ori e Hok Hl). congruence.
    - intros Heq.
      destruct (RD1_ends own ori e a b (or_introl (conj Ho Heq))) as [[C1 P1]|[C1 P1]];
      destruct (RD1_ends own ori ed a b Hends) as [[C2 P2]|[C2 P2]].
      + apply Hne, Hinj; auto; congruence.
      + apply (RD1_two_cycle lv own ori a b Hok).
        * rewrite <-C1, <-P1. by apply RD1_old_step.
        * rewrite <-C2, <-P2. by apply RD1_old_step.
      + apply (RD1_two_cycle lv own ori a b Hok).
        * rewrite <-C2, <-P2. by apply RD1_old_step.
        * rewrite <-C1, <-P1. by apply RD1_old_step.
      + apply Hne, Hinj; auto; congruence. }
  assert (HedS : ed ∉ S) by (intros H; by destruct (HS ed H) as (_&_&?)).
  set (own' := λ e, if decide (e ∈ S) then b else own e).
  assert (HoS : ∀ e, e ∈ S -> own' e = b) by (intros; unfold own'; by rewrite decide_True).
  assert (HonS : ∀ e, e ∉ S -> own' e = own e) by (intros; unfold own'; by rewrite decide_False).
  destruct (RD1_ends own ori ed a b Hends) as [[Cd Pd]|[Cd Pd]].
  - (* Case I: ed is the up-edge of a *)
    assert (HSf : ∀ e, e ∈ S -> ori e = false).
    { intros e He. destruct (HSe e He) as [(C&_&_)|(_&_&?)]; [|done].
      exfalso. destruct (HS e He) as (?&_&Hne). apply Hne, Hinj; auto; congruence. }
    assert (Hc : ∀ e, RD1_child own' ori e = RD1_child own ori e).
    { intros e. unfold RD1_child. destruct (decide (e ∈ S)) as [He|He].
      - by rewrite HSf. - by rewrite HonS. }
    exists ori. apply (RD1_graph_ok_intro P _ _ _ id (λ _, 0) HPacc).
    + intros e He. left. rewrite Hc. unfold id. destruct (decide (e ∈ S)) as [HeS|HeS].
      * assert (Hp : RD1_par own' ori e = b) by (unfold RD1_par; by rewrite HSf, HoS).
        rewrite Hp. destruct (HSe e HeS) as [(_&_&Ho)|(C&Pp&_)]; [by rewrite HSf in Ho|].
        apply (RD1_tc_l _ _ a); [rewrite <-Pd, <-Cd; by apply Hst|].
        apply RD1_tc_once. rewrite <-Pp. by apply Hst.
      * assert (Hp : RD1_par own' ori e = RD1_par own ori e)
          by (unfold RD1_par; by rewrite HonS).
        rewrite Hp. by apply RD1_tc_once, Hst.
    + intros e1 e2 H1 H2. rewrite !Hc. by apply Hinj.
  - (* Case II: ed is the up-edge of b *)
    destruct (Classical_Prop.classic (∃ e1, e1 ∈ S ∧ ori e1 = true)) as [(e1&He1&Ho1)|Hn].
    + (* IIb: flip ed *)
      set (X1 := Chan (fst e1)).
      destruct (HX e1 He1) as [HX1a HX1b].
      destruct (HS e1 He1) as (Hl1&Hown1&Hne1d).
      assert (C1 : RD1_child own ori e1 = a) by (unfold RD1_child; by rewrite Ho1).
      assert (P1 : RD1_par own ori e1 = X1) by (unfold RD1_par; by rewrite Ho1).
      assert (HSf : ∀ e, e ∈ S -> e ≠ e1 -> ori e = false).
      { intros e He Hne. destruct (HSe e He) as [(C&_&_)|(_&_&?)]; [|done].
        exfalso. destruct (HS e He) as (?&_&_). apply Hne, Hinj; auto; congruence. }
      set (ori' := λ e, if decide (e = ed) then negb (ori ed) else ori e).
      assert (Hcomp : ∀ e, lv e ->
        (e = ed ∧ RD1_child own' ori' e = a ∧ RD1_par own' ori' e = b) ∨
        (e = e1 ∧ RD1_child own' ori' e = b ∧ RD1_par own' ori' e = X1) ∨
        (e ∈ S ∧ RD1_child own' ori' e = Chan (fst e) ∧ RD1_par own' ori' e = b ∧
           RD1_child own ori e = Chan (fst e) ∧ RD1_par own ori e = a) ∨
        (RD1_child own' ori' e = RD1_child own ori e ∧ RD1_par own' ori' e = RD1_par own ori e ∧
           RD1_child own ori e ≠ a ∧ RD1_child own ori e ≠ b)).
      { intros e He. destruct (decide (e = ed)) as [->|Hned].
        - left. split; [done|]. revert Cd Pd. unfold RD1_child, RD1_par, ori'.
          rewrite decide_True, HonS by done. destruct (ori ed); simpl; auto.
        - assert (Hori : ori' e = ori e) by (unfold ori'; by rewrite decide_False).
          destruct (decide (e = e1)) as [->|Hne1].
          + right; left. unfold RD1_child, RD1_par. rewrite Hori, Ho1, HoS by done. done.
          + destruct (decide (e ∈ S)) as [HeS|HeS].
            * right; right; left. pose proof (HSf e HeS Hne1) as Hf.
              unfold RD1_child, RD1_par. rewrite Hori, Hf, HoS by done.
              destruct (HS e HeS) as (_&->&_). done.
            * right; right; right. split_and!.
              -- unfold RD1_child. by rewrite Hori, HonS.
              -- unfold RD1_par. by rewrite Hori, HonS.
              -- intros Hca. apply Hne1, Hinj; auto; congruence.
              -- intros Hcb. apply Hned, Hinj; auto; congruence. }
      exists ori'.
      apply (RD1_graph_ok_intro P _ _ _ (λ x, if decide (x = a ∨ x = b) then X1 else x)
               (λ x, if decide (x = a) then 2 else if decide (x = b) then 1 else 0) HPacc).
      * intros e He.
        destruct (Hcomp e He) as [(->&->&->)|[(->&->&->)|[(HeS&->&->&C&Pp)|(->&->&Ha&Hb)]]].
        -- right. repeat case_decide; naive_solver lia.
        -- right. repeat case_decide; naive_solver lia.
        -- left. destruct (HX e HeS).
           rewrite (decide_True (P:=b = a ∨ b = b)) by (by right). rewrite decide_False by naive_solver.
           apply (RD1_tc_l _ _ a); [rewrite <-C1, <-P1; by apply Hst|].
           apply RD1_tc_once. rewrite <-C, <-Pp. by apply Hst.
        -- left. rewrite (decide_False (P:=RD1_child own ori e = a ∨ RD1_child own ori e = b)) by naive_solver.
           destruct (decide (RD1_par own ori e = a)) as [Hpa|Hpa].
           ++ rewrite decide_True by auto.
              apply (RD1_tc_l _ _ a); [rewrite <-C1, <-P1; by apply Hst|].
              apply RD1_tc_once. rewrite <-Hpa. by apply Hst.
           ++ destruct (decide (RD1_par own ori e = b)) as [Hpb|Hpb].
              ** rewrite decide_True by auto.
                 apply (RD1_tc_l _ _ a); [rewrite <-C1, <-P1; by apply Hst|].
                 apply (RD1_tc_l _ _ b); [rewrite <-Cd, <-Pd; by apply Hst|].
                 apply RD1_tc_once. rewrite <-Hpb. by apply Hst.
              ** rewrite decide_False by naive_solver. by apply RD1_tc_once, Hst.
      * assert (Hsw : ∀ e, lv e -> RD1_child own' ori' e = RD1_swap a b (RD1_child own ori e)).
        { intros e He. unfold RD1_swap.
          destruct (Hcomp e He) as [(->&->&_)|[(->&->&_)|[(HeS&->&_&->&_)|(->&_&Ha&Hb)]]].
          - rewrite Cd. repeat case_decide; congruence.
          - rewrite C1. repeat case_decide; congruence.
          - destruct (HX e HeS). repeat case_decide; congruence.
          - repeat case_decide; congruence. }
        intros e e' H H' Heq. rewrite !Hsw in Heq by done.
        apply Hinj; [done|done|]. apply (RD1_swap_inj a b); [exact Hab|exact Heq].
    + (* IIa *)
      assert (HSf : ∀ e, e ∈ S -> ori e = false).
      { intros e He. destruct (ori e) eqn:Ho; [|done]. exfalso. eauto. }
      assert (Hc : ∀ e, RD1_child own' ori e = RD1_child own ori e).
      { intros e. unfold RD1_child. destruct (decide (e ∈ S)) as [He|He].
        - by rewrite HSf. - by rewrite HonS. }
      exists ori.
      apply (RD1_graph_ok_intro P _ _ _ (λ x, if decide (x = b) then a else x)
               (λ x, if decide (x = b) then 1 else 0) HPacc).
      * intros e He. rewrite Hc. destruct (decide (e ∈ S)) as [HeS|HeS].
        -- assert (Hp : RD1_par own' ori e = b) by (unfold RD1_par; by rewrite HSf, HoS).
           rewrite Hp. destruct (HX e HeS).
           destruct (HSe e HeS) as [(_&_&Ho)|(C&Pp&_)]; [by rewrite HSf in Ho|].
           left. rewrite decide_True, C, decide_False by done.
           apply RD1_tc_once. rewrite <-C, <-Pp. apply Hst. by apply HS.
        -- assert (Hp : RD1_par own' ori e = RD1_par own ori e)
             by (unfold RD1_par; by rewrite HonS).
           rewrite Hp. destruct (decide (RD1_child own ori e = b)) as [Hcb|Hcb].
           ++ assert (e = ed) as -> by (apply Hinj; congruence).
              right. rewrite ?Cd, ?Pd. simpl. repeat case_decide; try congruence. split; [done|lia].
           ++ left.
              destruct (decide (RD1_par own ori e = b)) as [Hpb|Hpb].
              ** idtac.
                 apply (RD1_tc_l _ _ b); [rewrite <-Cd, <-Pd; by apply Hst|].
                 apply RD1_tc_once. rewrite <-Hpb. by apply Hst.
              ** by apply RD1_tc_once, Hst.
      * intros e1 e2 H1 H2. rewrite !Hc. by apply Hinj.
Qed.

Lemma RD1_spawn_aux lv own ori t n c tid (part : endpoint -> option nat) mH :
  graph_ok lv own ori ->
  (∀ q, ¬ lv (c,q)) ->
  tid 0 = t ->
  (∀ m m', 1 ≤ m ≤ n -> 1 ≤ m' ≤ n -> tid m = tid m' -> m = m') ->
  (∀ m, 1 ≤ m ≤ n -> tid m ≠ t ∧ ∀ e, lv e -> own e ≠ Thread (tid m)) ->
  (∀ e m, part e = Some m -> 1 ≤ m ≤ n ∧ lv e ∧ own e = Thread t) ->
  (∀ e, lv e -> own e ≠ Chan c) ->
  mH ≤ n ->
  (∀ u, lv u -> own u = Thread t -> ori u = true ->
     match part u with Some m => m | None => 0 end = mH) ->
  graph_ok
    (λ e, lv e ∨ (fst e = c ∧ snd e ≤ n))
    (λ e, if decide (fst e = c) then Thread (tid (snd e))
          else match part e with Some m => Thread (tid m) | None => own e end)
    (λ e, if decide (fst e = c) then negb (bool_decide (snd e = mH)) else ori e).
Proof.
  intros Hok Hfresh Ht0 Htinj Htnew Hpart HcOwn HmH HmHspec.
  match goal with |- graph_ok ?a ?b ?d => set (lv' := a); set (own' := b); set (ori' := d) end.
  set (P := λ y x', parent_of lv own ori x' y).
  assert (HPacc : ∀ x, Acc P x) by apply Hok.
  assert (Hst : ∀ e, lv e -> P (RD1_par own ori e) (RD1_child own ori e))
    by (intros; by apply RD1_old_step).
  assert (Hinj : ∀ e1 e2, lv e1 -> lv e2 ->
            RD1_child own ori e1 = RD1_child own ori e2 -> e1 = e2)
    by (intros; by eapply RD1_old_inj).
  assert (Hfst : ∀ e, lv e -> fst e ≠ c).
  { intros [d q] Hl Hd. simpl in Hd. subst d. by apply (Hfresh q). }
  assert (Htinj0 : ∀ m m', m ≤ n -> m' ≤ n -> tid m = tid m' -> m = m').
  { intros m m' Hm Hm' Heq. destruct m as [|m], m' as [|m']; [done| | |].
    - destruct (Htnew (S m')) as [Hne _]; [lia|]. congruence.
    - destruct (Htnew (S m)) as [Hne _]; [lia|]. congruence.
    - apply Htinj; [lia|lia|done]. }
  assert (Hgood : ∀ e, lv e -> ∀ x, x = own e ∨ x = Chan (fst e) ->
            x ≠ Chan c ∧ ∀ m, 1 ≤ m ≤ n -> x ≠ Thread (tid m)).
  { intros e Hl x [->| ->].
    - split; [by apply HcOwn|]. intros m Hm. by apply Htnew.
    - split; [|done]. intros [=]. by apply (Hfst e). }
  assert (Hgc : ∀ e, lv e -> RD1_child own ori e ≠ Chan c ∧
            ∀ m, 1 ≤ m ≤ n -> RD1_child own ori e ≠ Thread (tid m)).
  { intros e Hl. apply (Hgood e Hl). unfold RD1_child. destruct (ori e); auto. }
  assert (Hgp : ∀ e, lv e -> RD1_par own ori e ≠ Chan c ∧
            ∀ m, 1 ≤ m ≤ n -> RD1_par own ori e ≠ Thread (tid m)).
  { intros e Hl. apply (Hgood e Hl). unfold RD1_par. destruct (ori e); auto. }
  assert (Hcomp : ∀ e, lv' e ->
    (e = (c, mH) ∧ RD1_child own' ori' e = Chan c ∧ RD1_par own' ori' e = Thread (tid mH)) ∨
    (∃ m, m ≤ n ∧ m ≠ mH ∧ e = (c, m) ∧ RD1_child own' ori' e = Thread (tid m) ∧
       RD1_par own' ori' e = Chan c) ∨
    (lv e ∧ RD1_child own' ori' e = RD1_child own ori e ∧
       RD1_par own' ori' e = RD1_par own ori e ∧ (RD1_child own ori e = Thread t -> mH = 0)) ∨
    (lv e ∧ RD1_child own' ori' e = Thread (tid mH) ∧
       RD1_par own' ori' e = RD1_par own ori e ∧ RD1_child own ori e = Thread t) ∨
    (lv e ∧ RD1_child own' ori' e = RD1_child own ori e ∧ RD1_child own ori e = Chan (fst e) ∧
       (∃ m, m ≤ n ∧ RD1_par own' ori' e = Thread (tid m)) ∧ RD1_par own ori e = Thread t)).
  { intros [d q] He. unfold lv' in He; simpl in He.
    destruct (decide (d = c)) as [->|Hd].
    - destruct He as [Hl|[_ Hq]]; [by destruct (Hfresh q Hl)|].
      destruct (decide (q = mH)) as [->|Hq'].
      + left. unfold RD1_child, RD1_par, own', ori'; simpl.
        rewrite !decide_True by done. rewrite bool_decide_eq_true_2 by done. done.
      + right; left. exists q. split_and!; try done.
        * unfold RD1_child, own', ori'; simpl.
          rewrite !decide_True by done. rewrite bool_decide_eq_false_2 by done. done.
        * unfold RD1_par, own', ori'; simpl.
          rewrite !decide_True by done. rewrite bool_decide_eq_false_2 by done. done.
    - destruct He as [Hl|[? _]]; [|done].
      assert (Hori : ori' (d,q) = ori (d,q)) by (unfold ori'; simpl; by rewrite decide_False).
      assert (Hown : own' (d,q) = match part (d,q) with Some m => Thread (tid m)
                                  | None => own (d,q) end)
        by (unfold own'; simpl; by rewrite decide_False).
      destruct (part (d,q)) as [m|] eqn:Hp.
      + destruct (Hpart _ _ Hp) as (Hm & _ & Ho).
        destruct (ori (d,q)) eqn:Hor.
        * right; right; right; left. pose proof (HmHspec _ Hl Ho Hor) as HmH'.
          rewrite Hp in HmH'. subst m.
          unfold RD1_child, RD1_par. rewrite Hori, Hown, Hor. done.
        * right; right; right; right. unfold RD1_child, RD1_par. rewrite Hori, Hown, Hor.
          split_and!; try done. exists m. split; [lia|done].
      + right; right; left. unfold RD1_child, RD1_par. rewrite Hori, Hown.
        split_and!; try done. destruct (ori (d,q)) eqn:Hor; [|done].
        intros Ho. pose proof (HmHspec _ Hl Ho Hor) as HmH'. by rewrite Hp in HmH'. }
  set (φ := λ x, match x with
                 | Chan d => if decide (d = c) then Thread t else x
                 | Thread j => if decide (j ∈ tid <$> seq 0 (S n)) then Thread t else x end).
  set (k := λ x, if decide (x = Chan c) then 1 else if decide (x = Thread (tid mH)) then 0 else 2).
  assert (Hφc : φ (Chan c) = Thread t) by (unfold φ; by rewrite decide_True).
  assert (Hφt : ∀ m, m ≤ n -> φ (Thread (tid m)) = Thread t).
  { intros m Hm. unfold φ. rewrite decide_True; [done|].
    apply list_elem_of_fmap. exists m. split; [done|]. apply elem_of_seq. lia. }
  assert (Hφg : ∀ x, x ≠ Chan c -> (∀ m, 1 ≤ m ≤ n -> x ≠ Thread (tid m)) -> φ x = x).
  { intros [j|d] H1 H2; unfold φ; case_decide as Hj; try done.
    - apply list_elem_of_fmap in Hj as (m & -> & Hm%elem_of_seq).
      destruct m as [|m]; [by rewrite Ht0|]. exfalso. apply (H2 (S m)); [lia|done].
    - subst. done. }
  apply (RD1_graph_ok_intro P lv' own' ori' φ k HPacc).
  - intros e He.
    destruct (Hcomp e He) as [(_&->&->)|[(m&Hm&HmmH&_&->&->)|[(Hl&->&->&_)|
                             [(Hl&->&->&Hct)|(Hl&->&Hcc&(m&Hm&->)&Hpt)]]]].
    + right. rewrite Hφc, Hφt by done. split; [done|]. unfold k.
      repeat case_decide; try congruence; lia.
    + right. rewrite Hφc, Hφt by done. split; [done|]. unfold k.
      repeat case_decide; try congruence; try lia.
      exfalso. apply HmmH, Htinj0; [done|done|congruence].
    + left. destruct (Hgc e Hl), (Hgp e Hl). rewrite !Hφg by done.
      by apply RD1_tc_once, Hst.
    + left. destruct (Hgp e Hl). rewrite Hφg, Hφt by done.
      apply RD1_tc_once. rewrite <-Hct. by apply Hst.
    + left. destruct (Hgc e Hl). rewrite Hφt, Hφg by done.
      apply RD1_tc_once. rewrite <-Hpt. by apply Hst.
  - intros e1 e2 H1 H2 Heq.
    destruct (Hcomp e1 H1) as [(E1&C1&_)|[(m1&Hm1&Hmm1&E1&C1&_)|[(Hl1&C1&_&Ht1)|
                             [(Hl1&C1&_&Ht1)|(Hl1&C1&Hcc1&_&_)]]]];
    destruct (Hcomp e2 H2) as [(E2&C2&_)|[(m2&Hm2&Hmm2&E2&C2&_)|[(Hl2&C2&_&Ht2)|
                             [(Hl2&C2&_&Ht2)|(Hl2&C2&Hcc2&_&_)]]]];
    rewrite ?C1, ?C2 in Heq; try congruence.
    + (* new, old *) destruct (Hgc e2 Hl2) as [? _]. congruence.
    + destruct (Hgc e2 Hl2) as [? _]. congruence.
    + subst. f_equal. apply Htinj0; [done|done|congruence].
    + destruct (decide (m1 = 0)) as [->|Hm0].
      * rewrite Ht0 in Heq. symmetry in Heq. by destruct Hmm1; rewrite Ht2.
      * destruct (Hgc e2 Hl2) as [_ Hg]. destruct (Hg m1); [lia|congruence].
    + destruct Hmm1. apply Htinj0; [done|done|congruence].
    + destruct (Hgc e1 Hl1) as [? _]. congruence.
    + destruct (decide (m2 = 0)) as [->|Hm0].
      * rewrite Ht0 in Heq. by destruct Hmm2; rewrite Ht1.
      * destruct (Hgc e1 Hl1) as [_ Hg]. destruct (Hg m2); [lia|congruence].
    + by apply Hinj.
    + destruct (decide (mH = 0)) as [->|Hm0].
      * apply Hinj; [done|done|congruence].
      * destruct (Hgc e1 Hl1) as [_ Hg]. destruct (Hg mH); [lia|congruence].
    + by apply Hinj.
    + destruct Hmm2. apply Htinj0; [done|done|congruence].
    + destruct (decide (mH = 0)) as [->|Hm0].
      * apply Hinj; [done|done|congruence].
      * destruct (Hgc e2 Hl2) as [_ Hg]. destruct (Hg mH); [lia|congruence].
    + apply Hinj; [done|done|congruence].
    + destruct (Hgc e1 Hl1) as [? _]. congruence.
    + by apply Hinj.
    + by apply Hinj.
Qed.

(* [graph_ok_spawn] with the additional (necessary) hypothesis that no live
   edge is owned by the fresh channel [Chan c]. *)
Lemma RD1_graph_ok_spawn_fixed (lv : endpoint -> Prop) (own : endpoint -> object) (ori : endpoint -> bool) (t : nat) (n : nat) (c : session)
    (tid : nat -> nat) (part : endpoint -> option nat) :
  graph_ok lv own ori ->
  (∀ q, ¬ lv (c,q)) ->
  (∀ e, lv e -> own e ≠ Chan c) ->
  tid 0 = t ->
  (∀ m m', 1 ≤ m ≤ n -> 1 ≤ m' ≤ n -> tid m = tid m' -> m = m') ->
  (∀ m, 1 ≤ m ≤ n -> tid m ≠ t ∧ ∀ e, lv e -> own e ≠ Thread (tid m)) ->
  (∀ e m, part e = Some m -> 1 ≤ m ≤ n ∧ lv e ∧ own e = Thread t) ->
  ∃ ori', graph_ok
    (λ e, lv e ∨ (fst e = c ∧ snd e ≤ n))
    (λ e, if decide (fst e = c) then Thread (tid (snd e))
          else match part e with Some m => Thread (tid m) | None => own e end)
    ori'.
Proof.
  intros Hok Hfresh HcOwn Ht0 Htinj Htnew Hpart.
  destruct (Classical_Prop.classic (∃ u, lv u ∧ own u = Thread t ∧ ori u = true))
    as [(u&Hlu&Hou&Horu)|Hn].
  - set (mH := match part u with Some m => m | None => 0 end).
    exists (λ e, if decide (fst e = c) then negb (bool_decide (snd e = mH)) else ori e).
    apply (RD1_spawn_aux lv own ori t n c tid part mH); try done.
    + unfold mH. destruct (part u) as [m|] eqn:Hp; [|lia].
      destruct (Hpart _ _ Hp); lia.
    + intros u' Hl' Ho' Hor'.
      assert (u' = u) as ->; [|done].
      eapply RD1_old_inj; [done|done|done|]. unfold RD1_child. by rewrite Hor', Horu, Ho', Hou.
  - exists (λ e, if decide (fst e = c) then negb (bool_decide (snd e = 0)) else ori e).
    apply (RD1_spawn_aux lv own ori t n c tid part 0); try done; [lia|].
    intros u Hl Ho Hor. exfalso. eauto.
Qed.

Lemma RD1_three_cycle lv own ori x y z : graph_ok lv own ori ->
  parent_of lv own ori x y -> parent_of lv own ori y z -> parent_of lv own ori z x -> False.
Proof.
  intros [Hacc _] H1 H2 H3.
  apply (RD1_acc_irrefl _ x (RD1_acc_tc _ x (Hacc x))).
  eapply RD1_tc_r; [eapply RD1_tc_r; [apply RD1_tc_once|]|]; eauto.
Qed.

(* [graph_ok_spawn] as stated is refutable: a live edge owned by the fresh
   channel [Chan c] (not excluded by the hypotheses) closes a cycle. *)
Lemma RD1_graph_ok_spawn_cex :
  (∀ (lv : endpoint -> Prop) (own : endpoint -> object) (ori : endpoint -> bool) (t : nat) (n : nat) (c : session)
    (tid : nat -> nat) (part : endpoint -> option nat),
  graph_ok lv own ori ->
  (∀ q, ¬ lv (c,q)) ->
  tid 0 = t ->
  (∀ m m', 1 ≤ m ≤ n -> 1 ≤ m' ≤ n -> tid m = tid m' -> m = m') ->
  (∀ m, 1 ≤ m ≤ n -> tid m ≠ t ∧ ∀ e, lv e -> own e ≠ Thread (tid m)) ->
  (∀ e m, part e = Some m -> 1 ≤ m ≤ n ∧ lv e ∧ own e = Thread t) ->
  ∃ ori', graph_ok
    (λ e, lv e ∨ (fst e = c ∧ snd e ≤ n))
    (λ e, if decide (fst e = c) then Thread (tid (snd e))
          else match part e with Some m => Thread (tid m) | None => own e end)
    ori') -> False.
Proof.
  intros H.
  destruct (H (λ e, e = (0,0) ∨ e = (0,1)) (λ e, if decide (e = (0,0)) then Chan 1 else Thread 0)
              (λ _, true) 0 0 1 id (λ _, None)) as [ori' Hok'].
  - apply (RD1_graph_ok_intro (λ _ _, False) _ _ _ (λ _, Chan 0)
             (λ x, if decide (x = Chan 0) then 0 else 1)).
    + intros x. constructor. intros ? [].
    + intros e [-> | ->]; right; unfold RD1_par, RD1_child; simpl; split; [done| |done|];
        repeat case_decide; try congruence; lia.
    + intros e1 e2 [-> | ->] [-> | ->]; unfold RD1_child; simpl; repeat case_decide; congruence.
  - intros q [Hq|Hq]; congruence.
  - done.
  - intros; lia.
  - intros; lia.
  - done.
  - match type of Hok' with graph_ok ?a ?b _ => set (lv' := a) in Hok'; set (own' := b) in Hok' end.
    assert (L1 : lv' (0,0)) by (left; by left).
    assert (L2 : lv' (0,1)) by (left; by right).
    assert (L3 : lv' (1,0)) by (right; simpl; split; [done|lia]).
    assert (C1 : RD1_child own' ori' (0,0) = (if ori' (0,0) then Chan 1 else Chan 0) ∧
                 RD1_par own' ori' (0,0) = if ori' (0,0) then Chan 0 else Chan 1)
      by (unfold RD1_child, RD1_par, own'; simpl; done).
    assert (C2 : RD1_child own' ori' (0,1) = (if ori' (0,1) then Thread 0 else Chan 0) ∧
                 RD1_par own' ori' (0,1) = if ori' (0,1) then Chan 0 else Thread 0)
      by (unfold RD1_child, RD1_par, own'; simpl; done).
    assert (C3 : RD1_child own' ori' (1,0) = (if ori' (1,0) then Thread 0 else Chan 1) ∧
                 RD1_par own' ori' (1,0) = if ori' (1,0) then Chan 1 else Thread 0)
      by (unfold RD1_child, RD1_par, own'; simpl; done).
    pose proof (RD1_old_step lv' own' ori' _ L1) as P1.
    pose proof (RD1_old_step lv' own' ori' _ L2) as P2.
    pose proof (RD1_old_step lv' own' ori' _ L3) as P3.
    pose proof (RD1_old_inj lv' own' ori' _ _ Hok' L1 L2) as I12.
    pose proof (RD1_old_inj lv' own' ori' _ _ Hok' L1 L3) as I13.
    pose proof (RD1_old_inj lv' own' ori' _ _ Hok' L2 L3) as I23.
    destruct C1 as [E1 F1], C2 as [E2 F2], C3 as [E3 F3].
    rewrite E1, F1 in P1. rewrite E2, F2 in P2. rewrite E3, F3 in P3.
    rewrite E1, E2 in I12. rewrite E1, E3 in I13. rewrite E2, E3 in I23.
    destruct (ori' (0,0)), (ori' (0,1)), (ori' (1,0));
      first [ by discriminate I12 | by discriminate I13 | by discriminate I23
            | by eapply (RD1_three_cycle lv' own' ori'); [exact Hok'|exact P1|exact P2|exact P3]
            | by eapply (RD1_three_cycle lv' own' ori'); [exact Hok'|exact P1|exact P3|exact P2] ].
Qed.

(* Spawn: the thread Thread t is replaced by a fresh star around the fresh session c.
   Participant m of c (0 ≤ m ≤ n) is owned by thread  tid m  (tid 0 = t).
   Old edges owned by Thread t may be handed to the new threads tid m (1 ≤ m ≤ n)
   as prescribed by [part]. *)
Lemma graph_ok_spawn (lv : endpoint -> Prop) (own : endpoint -> object) (ori : endpoint -> bool) (t : nat) (n : nat) (c : session)
    (tid : nat -> nat) (part : endpoint -> option nat) :
  graph_ok lv own ori ->
  (∀ q, ¬ lv (c,q)) ->
  (∀ e, lv e -> own e ≠ Chan c) ->
  tid 0 = t ->
  (∀ m m', 1 ≤ m ≤ n -> 1 ≤ m' ≤ n -> tid m = tid m' -> m = m') ->
  (∀ m, 1 ≤ m ≤ n -> tid m ≠ t ∧ ∀ e, lv e -> own e ≠ Thread (tid m)) ->
  (∀ e m, part e = Some m -> 1 ≤ m ≤ n ∧ lv e ∧ own e = Thread t) ->
  ∃ ori', graph_ok
    (λ e, lv e ∨ (fst e = c ∧ snd e ≤ n))
    (λ e, if decide (fst e = c) then Thread (tid (snd e))
          else match part e with Some m => Thread (tid m) | None => own e end)
    ori'.
Proof.
  intros Hok Hf Hc. exact (RD1_graph_ok_spawn_fixed lv own ori t n c tid part Hok Hf Hc).
Qed.

Require Stdlib.Logic.Classical_Prop.
Lemma RD2_dec (A : Prop) : A ∨ ¬ A.
Proof. exact (Stdlib.Logic.Classical_Prop.classic A). Qed.

Lemma RD2_acc_irrefl (lv : endpoint -> Prop) (own : endpoint -> object) (ori : endpoint -> bool) (x : object) :
  Acc (λ y x', parent_of lv own ori x' y) x -> ¬ parent_of lv own ori x x.
Proof.
  intros H; induction H as [x _ IH]; intros Hp. exact (IH x Hp Hp).
Qed.

Lemma RD2_gset (V : gset object) (Q : object -> Prop) :
  ∃ D : gset object, ∀ x, x ∈ D ↔ x ∈ V ∧ Q x.
Proof.
  induction V as [|a X Ha IH] using set_ind_L.
  - exists ∅. intros x. set_solver.
  - destruct IH as [D HD].
    destruct (RD2_dec (Q a)) as [Hq|Hq].
    + exists (D ∪ {[a]}). intros x. split.
      * intros Hx. apply elem_of_union in Hx as [Hx|Hx].
        -- apply HD in Hx as [? ?]. split; [set_solver|done].
        -- apply elem_of_singleton in Hx. subst. split; [set_solver|done].
      * intros [Hx Hq']. apply elem_of_union in Hx as [Hx|Hx].
        -- apply elem_of_singleton in Hx. subst. set_solver.
        -- apply elem_of_union_l. apply HD. done.
    + exists D. intros x. split.
      * intros Hx. apply HD in Hx as [? ?]. split; [set_solver|done].
      * intros [Hx Hq']. apply elem_of_union in Hx as [Hx|Hx].
        -- apply elem_of_singleton in Hx. subst. tauto.
        -- apply HD. done.
Qed.

Lemma RD2_top (lv : endpoint -> Prop) (own : endpoint -> object) (ori : endpoint -> bool) (D : gset object) :
  ∀ z, Acc (λ y x', parent_of lv own ori x' y) z -> z ∈ D ->
  ∃ x, x ∈ D ∧ ∀ w, w ∈ D -> ¬ parent_of lv own ori x w.
Proof.
  intros z H; induction H as [z _ IH]; intros Hz.
  destruct (RD2_dec (∃ w, w ∈ D ∧ parent_of lv own ori z w)) as [(w & Hw & Hp)|Hn].
  - exact (IH w Hp Hw).
  - exists z; split; [done|]. intros w Hw Hp. apply Hn. eauto.
Qed.

Lemma RD2_F1 (lv : endpoint -> Prop) (own : endpoint -> object) (ori : endpoint -> bool) :
  graph_ok lv own ori ->
  ∀ n (D : gset object), size D = n -> D ≠ ∅ ->
  (∀ x, x ∈ D -> ∃ y, y ∈ D ∧ parent_of lv own ori y x) -> False.
Proof.
  intros [Hacc _] n. induction n as [n IH] using lt_wf_ind.
  intros D Hsz Hne Hcl.
  apply set_choose_L in Hne as [z Hz].
  destruct (RD2_top lv own ori D z (Hacc z) Hz) as (x & Hx & Htop).
  destruct (RD2_dec (D ∖ {[x]} = ∅)) as [He|Hne'].
  - destruct (Hcl x Hx) as (y & Hy & Hp).
    assert (y = x) as ->.
    { destruct (RD2_dec (y = x)) as [|Hn]; [done|exfalso].
      assert (y ∈ D ∖ {[x]}) by set_solver. rewrite He in H. set_solver. }
    exact (RD2_acc_irrefl lv own ori x (Hacc x) Hp).
  - assert (size (D ∖ {[x]}) < n) as Hlt.
    { rewrite <- Hsz. apply subset_size. set_solver. }
    refine (IH _ Hlt (D ∖ {[x]}) eq_refl Hne' _).
    intros u Hu. apply elem_of_difference in Hu as [Hu Hux].
    destruct (Hcl u Hu) as (y & Hy & Hp).
    exists y; split; [|done].
    apply elem_of_difference; split; [done|].
    intros ->%elem_of_singleton. exact (Htop u Hu Hp).
Qed.

(* There is no infinite non-backtracking walk of "waiting" steps. *)
Lemma graph_no_chain (lv : endpoint -> Prop) (own : endpoint -> object) (ori : endpoint -> bool) (V : gset object) (P : object -> Prop)
    (R : object -> object -> endpoint -> Prop) :
  graph_ok lv own ori ->
  (∀ x, P x -> x ∈ V) -> (∃ x, P x) ->
  (∀ x y e, R x y e -> lv e ∧
      ((own e = x ∧ y = Chan (fst e)) ∨ (Chan (fst e) = x ∧ y = own e))) ->
  (∀ x, P x -> ∃ y e, R x y e ∧ P y) ->
  (∀ x y z e e', P x -> R x y e -> R y z e' -> e ≠ e') -> False.
Proof.
  intros Hg HV [x0 Hx0] HR Hsucc Hnb.
  pose proof Hg as [Hacc Huniq].
  set (Q := λ x, P x ∧ ∃ y e, R x y e ∧ up_edge lv own ori y e ∧ P y).
  assert (HA : ∀ x y e, R x y e -> up_edge lv own ori y e -> parent_of lv own ori y x).
  { intros x y e Hr [Hl Hu]. destruct (HR _ _ _ Hr) as [_ [[Ho ->]|[Ho ->]]].
    - destruct Hu as [[Ho2 Hb]|[Ho2 Hb]].
      + exists e; split; [done|]. left. repeat split; auto. congruence.
      + exists e; split; [done|]. right. repeat split; auto.
    - destruct Hu as [[Ho2 Hb]|[Ho2 Hb]].
      + exists e; split; [done|]. left. repeat split; auto.
      + exists e; split; [done|]. right. repeat split; auto. congruence. }
  assert (HB : ∀ x y e, P x -> R x y e -> up_edge lv own ori y e -> P y -> Q y).
  { intros x y e Hpx Hr Hu Hpy. split; [done|].
    destruct (Hsucc y Hpy) as (z & e' & Hr' & Hpz).
    exists z, e'. split; [done|]. split; [|done].
    pose proof (Hnb x y z e e' Hpx Hr Hr') as Hne.
    destruct (HR _ _ _ Hr') as [Hl [[Ho ->]|[Ho ->]]].
    - destruct (ori e') eqn:Hori.
      + exfalso. apply Hne. apply (Huniq y); [done|]. split; [done|]. left. split; auto.
      + split; [done|]. right. split; auto.
    - destruct (ori e') eqn:Hori.
      + split; [done|]. left. split; auto.
      + exfalso. apply Hne. apply (Huniq y); [done|]. split; [done|]. right. split; auto. }
  destruct (RD2_gset V Q) as [D HD].
  assert (HDe : D = ∅).
  { destruct (RD2_dec (D = ∅)) as [|Hne]; [done|exfalso].
    refine (RD2_F1 lv own ori Hg _ D eq_refl Hne _).
    intros x Hx. apply HD in Hx as [HxV [Hpx (y & e & Hr & Hu & Hpy)]].
    exists y. split.
    - apply HD. split; [apply HV; done|]. exact (HB x y e Hpx Hr Hu Hpy).
    - eapply HA; eauto. }
  assert (HC : ∀ x, P x -> ∃ y, P y ∧ parent_of lv own ori x y).
  { intros x Hpx. destruct (Hsucc x Hpx) as (y & e & Hr & Hpy).
    exists y. split; [done|].
    destruct (RD2_dec (up_edge lv own ori y e)) as [Hu|Hnu].
    - exfalso. assert (x ∈ D) as Hin by (apply HD; split; [apply HV; done|]; split; [done|]; eauto).
      rewrite HDe in Hin. set_solver.
    - destruct (HR _ _ _ Hr) as [Hl [[Ho ->]|[Ho ->]]].
      + destruct (ori e) eqn:Hori.
        * exists e. split; [done|]. left. repeat split; auto.
        * exfalso. apply Hnu. split; [done|]. right. split; auto.
      + destruct (ori e) eqn:Hori.
        * exfalso. apply Hnu. split; [done|]. left. split; auto.
        * exists e. split; [done|]. right. repeat split; auto. }
  clear - Hacc HC Hx0.
  revert Hx0. induction (Hacc x0) as [x _ IH]. intros Hpx.
  destruct (HC x Hpx) as (y & Hpy & Hp). exact (IH y Hp Hpy).
Qed.
(* END RD *)
(* BEGIN RE1 *)
From Stdlib Require Import Classical_Prop.
Lemma RE1_sbufs_empty : sbufs_typed (∅ : bufsT participant participant sentryT) (∅ : gmap participant session_type).
Proof.
  constructor.
  - intros n p q ts ss i H. rewrite lookup_empty in H. discriminate.
  - intros bufs' n p q t i ts ss H. rewrite lookup_empty in H; discriminate.
  - intros p H; rewrite lookup_empty in H; discriminate.
  - left; reflexivity.
  - reflexivity.
Qed.

Lemma inv_init e : typed ∅ e UnitT -> inv [e] ∅.
Proof.
  intros Hty.
  exists (λ _, ∅), (λ _, ∅), (λ _, ∅), (λ _, Thread 0), (λ _, true).
  constructor.
  - intros i e' H. destruct i as [|i]; simpl in H; [|rewrite lookup_nil in H; discriminate].
    simpl in H. injection H as <-. by apply typed_rtyped.
  - intros i _. reflexivity.
  - intros c. exact RE1_sbufs_empty.
  - intros c q. cbn. rewrite !lookup_empty. split; intros [x Hx]; discriminate.
  - intros c q p. left. unfold hbuf, tbuf. cbn. rewrite !lookup_empty. done.
  - intros s e' σ H. cbn in H. by simplify_map_eq.
  - intros e' [x Hx]. by simplify_map_eq.
  - intros s1 s2 _. apply map_disjoint_empty_l.
  - eapply graph_ok_mono; [apply graph_ok_empty|].
    intros e' [x Hx]. by simplify_map_eq.
Qed.

Lemma RE1_hbuf_some (h : heap) c q p buf : hbuf h c q p = Some buf ->
  ∃ m, h !! (c,q) = Some m ∧ m !! p = Some buf.
Proof.
  unfold hbuf. destruct (h !! (c,q)) as [m|]; [|discriminate].
  intros H. by exists m.
Qed.

Lemma RE1_owner_refs es h Δ σsF bufsF own ori :
  Inv es h Δ σsF bufsF own ori ->
  ∀ s e σ, Δ s !! e = Some σ ->
    Chan (fst e) ∈ obj_refs es h (slot_obj s) ∧ active es h (slot_obj s).
Proof.
  intros HI s e σ Hs.
  assert (Hin : Chan (fst e) ∈ chans_of (Δ s)).
  { unfold chans_of. apply elem_of_map. exists e. split; [done|].
    apply elem_of_dom. by exists σ. }
  destruct s as [i|c q p]; simpl.
  - destruct (es !! i) as [e0|] eqn:Hi.
    + pose proof (inv_thr _ _ _ _ _ _ _ HI _ _ Hi) as Hr.
      pose proof (rtyped_refs _ _ _ _ Hr) as Hrefs.
      simpl. split.
      * by rewrite Hrefs.
      * exists e0. split; [done|]. intros ->. simpl in Hrefs.
        rewrite <- Hrefs in Hin. simpl in Hin. set_solver.
    + rewrite (inv_thr_none _ _ _ _ _ _ _ HI _ Hi) in Hs. by simplify_map_eq.
  - destruct (inv_buf _ _ _ _ _ _ _ HI c q p) as [(H1&H2&H3)|(buf&tb&H1&H2&H3)].
    + rewrite H3 in Hs. by simplify_map_eq.
    + pose proof (buf_typed_refs _ _ _ H3) as Hsub.
      destruct (RE1_hbuf_some _ _ _ _ _ H1) as (m&Hm&Hmp).
      split.
      * simpl. eapply bufs_refs_sub; [exact Hm|exact Hmp|]. by apply Hsub.
      * simpl. exists q. by rewrite Hm.
Qed.

Lemma inv_refs es h Δ σsF bufsF own ori :
  Inv es h Δ σsF bufsF own ori ->
  ∀ e, live h e -> Chan (fst e) ∈ obj_refs es h (own e).
Proof.
  intros HI e Hl.
  destruct (inv_own2 _ _ _ _ _ _ _ HI _ Hl) as (s&σ&Hs).
  destruct (inv_own1 _ _ _ _ _ _ _ HI _ _ _ Hs) as (_&_&Ho).
  rewrite Ho. by apply (RE1_owner_refs _ _ _ _ _ _ _ HI s e σ).
Qed.

Lemma inv_owner_active es h Δ σsF bufsF own ori :
  Inv es h Δ σsF bufsF own ori ->
  ∀ e, live h e -> active es h (own e).
Proof.
  intros HI e Hl.
  destruct (inv_own2 _ _ _ _ _ _ _ HI _ Hl) as (s&σ&Hs).
  destruct (inv_own1 _ _ _ _ _ _ _ HI _ _ _ Hs) as (_&_&Ho).
  rewrite Ho. by apply (RE1_owner_refs _ _ _ _ _ _ _ HI s e σ).
Qed.

Lemma RE1_can_step i es h k e0 e0' h' ts :
  es !! i = Some (k e0) -> ctx k -> head_step e0 h e0' h' ts -> can_stepi i es h.
Proof.
  intros Hi Hk Hh. exists (<[i := k e0']> es ++ ts), h'.
  apply Head_step with (e := k e0); [|done].
  by apply Ctx_step.
Qed.

Lemma RE1_pop_prog es h Δ σsF bufsF own ori c p q' :
  Inv es h Δ σsF bufsF own ori ->
  is_Some (h !! (c,p)) -> pop q' (c,p) h = None ->
  ∀ y bufs', pop q' p (bufsF c) = Some (y, bufs') -> False.
Proof.
  intros HI Hl Hp y bufs' Hb.
  destruct (pop_tbuf_inv _ _ _ _ _ Hb) as (buf&Ht&_).
  destruct (inv_buf _ _ _ _ _ _ _ HI c p q') as [(H1&H2&H3)|(buf'&tb&H1&H2&H3)].
  - rewrite H2 in Ht. discriminate.
  - rewrite H2 in Ht. injection Ht as ->.
    inversion H3; subst.
    destruct (pop_none_hbuf _ _ _ q' Hl Hp) as [Hn|Hn]; rewrite Hn in H1; discriminate.
Qed.

Lemma inv_progress es h Δ σsF bufsF own ori i e :
  Inv es h Δ σsF bufsF own ori -> es !! i = Some e -> e ≠ Val UnitV ->
  can_stepi i es h ∨
  ∃ c q p π k, ctx k ∧ es !! i = Some (k (Recv p (Val (ChanV (c,q) π)))) ∧
    is_Some (h !! (c,q)) ∧ pop (π p) (c,q) h = None ∧
    own (c,q) = Thread i ∧ ¬ prog (bufsF c) (σsF c) q.
Proof.
  intros HI Hi Hne.
  pose proof (inv_thr _ _ _ _ _ _ _ HI _ _ Hi) as Hty.
  destruct (rtyped_progress _ _ _ Hty) as [(v&->)|(k&e0&Hk&->&Hred)].
  - exfalso. apply Hne. f_equal. eapply rtyped_unit_val; [exact Hty|apply type_equiv_refl].
  - destruct Hred as [(e0'&Hp)|[(q&c&p&π&j&y&->)|[(q&c&p&π&->)|[(c&p&π&->)|(n&f&fv&->&Hf)]]]].
    + left. eapply RE1_can_step; [exact Hi|exact Hk|]. by apply Pure_step.
    + left. eapply RE1_can_step; [exact Hi|exact Hk|]. apply Send_step.
    + destruct (pop (π q) (c,p) h) as [[[j y] h']|] eqn:Hpop.
      * left. eapply RE1_can_step; [exact Hi|exact Hk|]. by apply Recv_step.
      * right.
        destruct (ctx_rtyped _ _ _ _ Hk Hty) as (Δ0&Δf&t0&HeqD&Hd&Hty0&_).
        destruct (recv_inv _ _ _ _ _ _ Hty0) as (n&ts&ss&HΔ0&_).
        assert (HΔ : Δ (STh i) !! (c,p) = Some (RecvT n (π q) ts ss)).
        { rewrite HeqD, HΔ0. apply lookup_union_Some_l. apply lookup_singleton_eq. }
        destruct (inv_own1 _ _ _ _ _ _ _ HI _ _ _ HΔ) as (Hl&Hσ&Ho).
        simpl in Hl, Hσ, Ho.
        exists c, p, q, π, k. repeat split; try done.
        intros (σ&Hσ'&Hm). rewrite Hσ in Hσ'. injection Hσ' as <-.
        destruct Hm as (y&bufs'&Hb).
        eapply RE1_pop_prog; [exact HI|exact Hl|exact Hpop|exact Hb].
    + left. eapply RE1_can_step; [exact Hi|exact Hk|]. apply Close_step.
    + left. destruct (fresh_session h) as (c&Hc).
      eapply RE1_can_step; [exact Hi|exact Hk|]. by apply Spawn_step.
Qed.

Lemma inv_session_progress es h Δ σsF bufsF own ori c p :
  Inv es h Δ σsF bufsF own ori -> live h (c,p) ->
  ∃ q, live h (c,q) ∧ prog (bufsF c) (σsF c) q.
Proof.
  intros HI Hl.
  pose proof (inv_sess _ _ _ _ _ _ _ HI c) as Hs.
  destruct (sbufs_typed_progress _ _ Hs) as [Hemp|(q&σ&Hq&Hm)].
  - exfalso. apply (inv_live _ _ _ _ _ _ _ HI c p) in Hl.
    rewrite Hemp in Hl. by simplify_map_eq.
  - exists q. split.
    + apply (inv_live _ _ _ _ _ _ _ HI c q).
      apply elem_of_dom. rewrite (sbufs_typed_dom _ _ Hs). apply elem_of_dom. by exists σ.
    + by exists σ.
Qed.

Definition RE1_R (es : list expr) (h : heap)
    (σsF : session -> gmap participant session_type)
    (bufsF : session -> bufsT participant participant sentryT)
    (own : endpoint -> object) (x y : object) (e : endpoint) : Prop :=
  (∃ c, x = Chan c ∧ fst e = c ∧ live h e ∧ prog (bufsF c) (σsF c) (snd e) ∧ y = own e) ∨
  (∃ i p π k, x = Thread i ∧ ctx k ∧ es !! i = Some (k (Recv p (Val (ChanV e π)))) ∧
     pop (π p) e h = None ∧ live h e ∧ own e = Thread i ∧
     ¬ prog (bufsF (fst e)) (σsF (fst e)) (snd e) ∧ y = Chan (fst e)).

Definition RE1_V (es : list expr) (h : heap) : gset object :=
  list_to_set (Thread <$> seq 0 (length es)) ∪ set_map (λ e : endpoint, Chan (fst e)) (dom h).

Lemma RE1_V_active es h x : active es h x -> x ∈ RE1_V es h.
Proof.
  intros Hx. unfold RE1_V. apply elem_of_union.
  destruct x as [i|c]; simpl in Hx.
  - left. destruct Hx as (e&Hi&_).
    apply elem_of_list_to_set. apply list_elem_of_fmap.
    exists i. split; [done|]. apply elem_of_seq. split; [lia|].
    apply lookup_lt_is_Some_1. by exists e.
  - right. destruct Hx as (p&Hp). apply elem_of_map.
    exists (c,p). split; [done|]. by apply elem_of_dom.
Qed.

Lemma inv_fully_reachable es h : inv es h -> fully_reachable es h.
Proof.
  intros (Δ&σsF&bufsF&own&ori&HI) x Hact.
  destruct (Classical_Prop.classic (reachable es h x)) as [|Hnr]; [done|].
  exfalso.
  apply (graph_no_chain (live h) own ori (RE1_V es h)
    (λ x, active es h x ∧ ¬ reachable es h x) (RE1_R es h σsF bufsF own)).
  - exact (inv_graph _ _ _ _ _ _ _ HI).
  - intros y [Hy _]. by apply RE1_V_active.
  - by exists x.
  - intros a b e [(c&->&Hc&Hl&Hp&->)|(i&p&π&k&->&Hk&Hi&Hpop&Hl&Ho&Hnp&->)].
    + split; [done|]. right. subst. split; done.
    + split; [done|]. left. split; done.
  - intros a [Hact' Hnr'].
    destruct a as [i|c].
    + destruct Hact' as (e0&Hi&Hne).
      destruct (inv_progress _ _ _ _ _ _ _ _ _ HI Hi Hne) as [Hcs|(c&q&p&π&k&Hk&Hi'&Hl&Hpop&Ho&Hnp)].
      * exfalso. apply Hnr'. by apply Thread_step_reachable.
      * exists (Chan c), (c,q). split.
        { right. exists i, p, π, k. simpl. repeat split; try done. }
        split.
        { simpl. destruct Hl as [m Hm]. by exists q; rewrite Hm. }
        intros Hr. apply Hnr'. eapply Thread_blocked_reachable; [exact Hr|].
        exists p, q, k, π. repeat split; done.
    + destruct Hact' as (p&Hp).
      destruct (inv_session_progress _ _ _ _ _ _ _ _ _ HI Hp) as (q&Hl&Hq).
      exists (own (c,q)), (c,q). split.
      { left. exists c. simpl. repeat split; done. }
      split.
      * by apply (inv_owner_active _ _ _ _ _ _ _ HI).
      * intros Hr. apply Hnr'. eapply Chan_ref_reachable; [|exact Hr].
        by apply (inv_refs _ _ _ _ _ _ _ HI (c,q)).
  - intros a b z e e' _ Hab Hbz Heq. subst e'.
    destruct Hab as [(c&->&Hc&Hl&Hp&->)|(i&p&π&k&->&Hk&Hi&Hpop&Hl&Ho&Hnp&->)].
    + destruct Hbz as [(c'&Hb&Hc'&Hl'&Hp'&->)|(i'&p'&π'&k'&Hb&Hk'&Hi'&Hpop'&Hl'&Ho'&Hnp'&->)].
      * apply (graph_ok_no_loop _ _ _ e (inv_graph _ _ _ _ _ _ _ HI) Hl).
        rewrite Hb, Hc'. done.
      * apply Hnp'. by rewrite Hc.
    + destruct Hbz as [(c'&Hb&Hc'&Hl'&Hp'&->)|(i'&p'&π'&k'&Hb&_)].
      * injection Hb as Hb. apply Hnp. by rewrite <- Hb in Hp'.
      * discriminate.
Qed.
(* END RE1 *)
(* BEGIN RE2 *)
Lemma RE2_fupd_same {A B} `{EqDecision A} (f : A -> B) a b : fupd f a b a = b.
Proof. unfold fupd. by rewrite decide_True. Qed.

Lemma RE2_fupd_ne {A B} `{EqDecision A} (f : A -> B) a b x : x ≠ a -> fupd f a b x = f x.
Proof. intros ?. unfold fupd. by rewrite decide_False. Qed.

Lemma RE2_tbuf_fupd (bufsF : session -> bufsT participant participant sentryT) c p c' q' p' :
  tbuf (fupd bufsF c (delete p (bufsF c)) c') q' p' =
  if decide (c' = c ∧ q' = p) then None else tbuf (bufsF c') q' p'.
Proof.
  destruct (decide (c' = c)) as [->|Hne].
  - rewrite RE2_fupd_same, delete_tbuf.
    repeat case_decide; naive_solver.
  - rewrite RE2_fupd_ne; [|done]. repeat case_decide; naive_solver.
Qed.

Lemma RE2_buf_typed_nil Δ buf : buf_typed Δ buf [] -> Δ = ∅ ∧ buf = [].
Proof. intros H. inversion H; subst; done. Qed.

Lemma inv_step_pure es h Δ σsF bufsF own ori i k e0 e0' :
  Inv es h Δ σsF bufsF own ori -> es !! i = Some (k e0) -> ctx k -> pure_step e0 e0' ->
  inv (<[i := k e0']> es) h.
Proof.
  intros HI Hi Hk Hp.
  exists Δ, σsF, bufsF, own, ori.
  pose proof (inv_thr _ _ _ _ _ _ _ HI i _ Hi) as Ht.
  destruct (ctx_rtyped _ _ _ _ Hk Ht) as (Δ0 & Δf & t0 & HΔ & Hd & H0 & Hplug).
  assert (Hnew : rtyped (Δ (STh i)) ∅ (k e0') UnitT).
  { rewrite HΔ. apply Hplug; [done|]. eapply pure_preservation; eauto. }
  destruct HI as [Hthr Hthrn Hsess Hlive Hbuf Hown1 Hown2 Hdisj Hgraph].
  constructor; try assumption.
  - intros j e Hj.
    apply list_lookup_insert_Some in Hj.
    destruct Hj as [(<- & <- & _)|(Hne & Hj)]; [done|]. by eapply Hthr.
  - intros j Hj.
    apply Hthrn. by apply list_lookup_insert_None in Hj.
Qed.

Lemma inv_step_close es h Δ σsF bufsF own ori i k c p π :
  Inv es h Δ σsF bufsF own ori ->
  es !! i = Some (k (Close (Val (ChanV (c,p) π)))) -> ctx k ->
  inv (<[i := k (Val UnitV)]> es) (delete (c,p) h).
Proof.
  intros HI Hi Hk.
  pose proof (inv_thr _ _ _ _ _ _ _ HI i _ Hi) as Ht.
  destruct (ctx_rtyped _ _ _ _ Hk Ht) as (Δ0 & Δf & t0 & HΔ & Hd & H0 & Hplug).
  destruct (close_inv _ _ _ _ _ H0) as [HΔ0 Hunit].
  subst Δ0.
  assert (HE : Δ (STh i) !! (c,p) = Some EndT).
  { rewrite HΔ. apply lookup_union_Some_l. apply lookup_singleton_eq. }
  assert (Hfn : Δf !! (c,p) = None).
  { destruct (Δf !! (c,p)) as [x|] eqn:Hx; [|done]. exfalso.
    refine (proj1 (map_disjoint_spec _ _) Hd (c,p) EndT x _ Hx).
    apply lookup_singleton_eq. }
  destruct (inv_own1 _ _ _ _ _ _ _ HI _ _ _ HE) as (Hlive & Hσ & Hown). simpl in Hσ.
  assert (Hsub_i : Δf ⊆ Δ (STh i)).
  { rewrite HΔ. apply map_union_subseteq_r. exact Hd. }
  pose proof (sbufs_typed_end _ _ (inv_sess _ _ _ _ _ _ _ HI c) p Hσ) as [Hempty Hsess_c].
  set (Δ' := fupd Δ (STh i) Δf).
  assert (F1 : ∀ s, Δ' s ⊆ Δ s).
  { intros s. unfold Δ'. destruct (decide (s = STh i)) as [->|Hs].
    - by rewrite RE2_fupd_same.
    - by rewrite RE2_fupd_ne. }
  assert (F2 : ∀ s e σ, Δ' s !! e = Some σ -> Δ s !! e = Some σ ∧ e ≠ (c,p)).
  { intros s e σ Hs. split.
    - eapply lookup_weaken; [exact Hs|apply F1].
    - intros ->. unfold Δ' in Hs. destruct (decide (s = STh i)) as [->|Hne].
      + rewrite RE2_fupd_same in Hs. congruence.
      + rewrite RE2_fupd_ne in Hs by done.
        pose proof (inv_disj _ _ _ _ _ _ _ HI s (STh i) Hne) as Hdd.
        exact (proj1 (map_disjoint_spec _ _) Hdd (c,p) _ _ Hs HE). }
  exists Δ', (fupd σsF c (delete p (σsF c))), (fupd bufsF c (delete p (bufsF c))), own, ori.
  assert (HIc := HI).
  destruct HI as [Hthr Hthrn Hsess Hlv Hbuf Hown1 Hown2 Hdisj Hgraph].
  constructor.
  - intros j e Hj.
    apply list_lookup_insert_Some in Hj.
    destruct Hj as [(<- & <- & _)|(Hne & Hj)].
    + unfold Δ'. rewrite RE2_fupd_same.
      pose proof (Hplug ∅ (Val UnitV) (map_disjoint_empty_l _) Hunit) as Hpl.
      rewrite (left_id_L ∅ (∪)) in Hpl. exact Hpl.
    + unfold Δ'. rewrite RE2_fupd_ne; [|congruence]. by eapply Hthr.
  - intros j Hj. apply list_lookup_insert_None in Hj.
    unfold Δ'. rewrite RE2_fupd_ne.
    + by apply Hthrn.
    + intros Heq. injection Heq as <-. congruence.
  - intros c'. destruct (decide (c' = c)) as [->|Hne].
    + rewrite RE2_fupd_same. rewrite RE2_fupd_same. exact Hsess_c.
    + rewrite !RE2_fupd_ne by done. apply Hsess.
  - intros c' q. destruct (decide (c' = c)) as [->|Hne].
    + rewrite RE2_fupd_same.
      destruct (decide (q = p)) as [->|Hq].
      * rewrite (lookup_delete_eq h (c,p)), (lookup_delete_eq (bufsF c) p). split; intros [x Hx]; done.
      * rewrite (lookup_delete_ne h (c,p) (c,q)), (lookup_delete_ne (bufsF c) p q) by congruence. apply Hlv.
    + rewrite RE2_fupd_ne; [|done]. rewrite (lookup_delete_ne h (c,p) (c',q)); [|congruence]. apply Hlv.
  - intros c' q' p'.
    pose proof (Hbuf c' q' p') as Hb.
    rewrite delete_hbuf, RE2_tbuf_fupd.
    unfold Δ'. rewrite RE2_fupd_ne; [|congruence].
    destruct (decide (c' = c ∧ q' = p)) as [[-> ->]|Hn].
    + left. split; [done|split; [done|]].
      destruct Hb as [(_ & _ & HD)|(buf & tb & _ & Htb & Hbt)]; [exact HD|].
      unfold tbuf in Htb.
      destruct (bufsF c !! p) as [m|] eqn:Hm; [|done].
      assert (tb = []) by (eapply Hempty; eauto). subst.
      by destruct (RE2_buf_typed_nil _ _ Hbt) as [-> _].
    + exact Hb.
  - intros s e σ Hs. destruct (F2 _ _ _ Hs) as [Hs1 Hne].
    destruct (Hown1 _ _ _ Hs1) as (Hl & Hσe & Ho).
    repeat split; [| |exact Ho].
    + unfold live in *. rewrite (lookup_delete_ne h (c,p) e) by congruence. exact Hl.
    + destruct e as [c' q']. simpl in *. destruct (decide (c' = c)) as [->|Hc].
      * rewrite RE2_fupd_same, (lookup_delete_ne (σsF c) p q'); [exact Hσe|].
        intros ->. apply Hne. done.
      * rewrite RE2_fupd_ne by done. exact Hσe.
  - intros e Hl.
    assert (Hne : e ≠ (c,p)).
    { intros ->. unfold live in Hl. rewrite (lookup_delete_eq h (c,p)) in Hl. by destruct Hl. }
    assert (Hl' : live h e).
    { unfold live in *. rewrite (lookup_delete_ne h (c,p) e) in Hl by congruence. exact Hl. }
    destruct (Hown2 _ Hl') as (s & σ & Hs).
    destruct (decide (s = STh i)) as [->|Hsi].
    + rewrite HΔ in Hs. apply lookup_union_Some in Hs; [|exact Hd].
      destruct Hs as [Hs|Hs].
      * apply lookup_singleton_Some in Hs. naive_solver.
      * exists (STh i), σ. unfold Δ'. by rewrite RE2_fupd_same.
    + exists s, σ. unfold Δ'. by rewrite RE2_fupd_ne.
  - intros s1 s2 Hne.
    eapply map_disjoint_weaken; [apply Hdisj, Hne|apply F1|apply F1].
  - eapply graph_ok_mono; [exact Hgraph|].
    intros e Hl. unfold live in *. destruct Hl as [x Hx].
    destruct (decide (e = (c,p))) as [->|Hne].
    + rewrite (lookup_delete_eq h (c,p)) in Hx. done.
    + rewrite (lookup_delete_ne h (c,p) e) in Hx by congruence. by exists x.
Qed.
(* END RE2 *)
(* BEGIN RE3 *)
Ltac RE3_cong := unfold ctxE, endpoint, session, participant in *; congruence.

Lemma RE3_uniq es h Δ σsF bufsF own ori s1 s2 e σ1 σ2 :
  Inv es h Δ σsF bufsF own ori -> Δ s1 !! e = Some σ1 -> Δ s2 !! e = Some σ2 -> s1 = s2.
Proof.
  intros HI H1 H2. destruct (decide (s1 = s2)) as [|Hne]; [done|].
  exfalso. eapply map_disjoint_spec; [apply (inv_disj _ _ _ _ _ _ _ HI _ _ Hne)|exact H1|exact H2].
Qed.

Lemma RE3_thr_lookup (es : list expr) i e0 e' i' e :
  es !! i = Some e0 -> <[i := e']> es !! i' = Some e ->
  (i' = i ∧ e = e') ∨ (i' ≠ i ∧ es !! i' = Some e).
Proof.
  intros Hi Hi'. destruct (decide (i' = i)) as [->|Hne].
  - left. rewrite list_lookup_insert_eq in Hi' by (by eapply lookup_lt_Some). split; congruence.
  - right. rewrite list_lookup_insert_ne in Hi' by congruence. done.
Qed.

Lemma RE3_thr_none (es : list expr) i e0 e' i' :
  es !! i = Some e0 -> <[i := e']> es !! i' = None -> i' ≠ i ∧ es !! i' = None.
Proof.
  intros Hi Hi'. destruct (decide (i' = i)) as [->|Hne].
  - rewrite list_lookup_insert_eq in Hi' by (by eapply lookup_lt_Some). done.
  - rewrite list_lookup_insert_ne in Hi' by congruence. done.
Qed.

Lemma RE3_sigma_upd (σsF : session -> gmap participant session_type) c p X (e : endpoint) :
  e ≠ (c,p) -> fupd σsF c (<[p:=X]> (σsF c)) (fst e) !! snd e = σsF (fst e) !! snd e.
Proof.
  destruct e as [c' p']; simpl; intros Hne. unfold fupd.
  case_decide; [subst|done]. rewrite lookup_insert_ne; [done|]. intros ->. done.
Qed.

Lemma RE3_fupd_eq {A B} `{EqDecision A} (f : A -> B) a b : fupd f a b a = b.
Proof. unfold fupd. by rewrite decide_True. Qed.

Lemma RE3_fupd_ne {A B} `{EqDecision A} (f : A -> B) a b x : x ≠ a -> fupd f a b x = f x.
Proof. intros Hne. unfold fupd. by rewrite decide_False. Qed.

Lemma inv_step_send es h Δ σsF bufsF own ori i k q c p π j y :
  Inv es h Δ σsF bufsF own ori ->
  es !! i = Some (k (Send q (Val (ChanV (c,p) π)) j (Val y))) -> ctx k ->
  inv (<[i := k (Val (ChanV (c,p) π))]> es) (push p (c, π q) (j,y) h).
Proof.
  intros HI Hes Hk.
  pose proof (inv_thr _ _ _ _ _ _ _ HI _ _ Hes) as Ht.
  destruct (ctx_rtyped _ _ _ _ Hk Ht) as (Δ0 & Δf & t0 & HΔi & H0f & Ht0 & Hplug).
  destruct (send_inv _ _ _ _ _ _ _ _ Ht0)
    as (n & ts & ss & jf & Δy & -> & HΔ0 & Hsy & Hy & Hres).
  assert (Hcp : Δ (STh i) !! (c,p) = Some (SendT n (π q) ts ss)).
  { rewrite HΔi, HΔ0. apply lookup_union_Some_l, lookup_union_Some_l, lookup_singleton_eq. }
  destruct (inv_own1 _ _ _ _ _ _ _ HI _ _ _ Hcp) as (Hlcp & Hσcp & Howncp). simpl in Hσcp.
  pose proof (inv_sess _ _ _ _ _ _ _ HI c) as Hsess.
  destruct (sbufs_typed_send _ _ Hsess n p (π q) ts ss jf Hσcp) as [Hpres Hsess'].
  assert (∃ tb, tbuf (bufsF c) (π q) p = Some tb) as [tb Htb].
  { unfold is_present, tbuf in *. destruct (bufsF c !! π q) as [m|]; [|done].
    destruct (m !! p); [eauto|done]. }
  destruct (inv_buf _ _ _ _ _ _ _ HI c (π q) p)
    as [(_ & Hn & _)|(buf & tb' & Hhb & Htb' & Hbt)]; [congruence|].
  rewrite Htb in Htb'. injection Htb' as <-.
  (* facts about the split *)
  assert (HyTh : ∀ e σ, Δy !! e = Some σ -> Δ (STh i) !! e = Some σ).
  { intros e σ He. rewrite HΔi, HΔ0. apply lookup_union_Some_l. by apply lookup_union_Some_r. }
  assert (HfTh : ∀ e σ, Δf !! e = Some σ -> Δ (STh i) !! e = Some σ).
  { intros e σ He. rewrite HΔi. by apply lookup_union_Some_r. }
  assert (Hycp : Δy !! (c,p) = None).
  { pose proof Hsy as Hsy'. by apply map_disjoint_singleton_l in Hsy'. }
  assert (Hfcp : Δf !! (c,p) = None).
  { eapply map_disjoint_Some_l; [exact H0f|]. rewrite HΔ0.
    apply lookup_union_Some_l, lookup_singleton_eq. }
  assert (Hyf : Δy ##ₘ Δf).
  { rewrite HΔ0 in H0f. by apply map_disjoint_union_l in H0f as [_ ?]. }
  assert (HbY : Δ (SBuf c (π q) p) ##ₘ Δy).
  { apply map_disjoint_spec. intros e σ1 σ2 H1 H2.
    pose proof (RE3_uniq _ _ _ _ _ _ _ _ _ _ _ _ HI H1 (HyTh _ _ H2)). done. }
  pose (Δ' := fupd (fupd Δ (STh i) ({[ (c,p) := ss jf ]} ∪ Δf))
                   (SBuf c (π q) p) (Δ (SBuf c (π q) p) ∪ Δy)).
  assert (HΔ'th : Δ' (STh i) = {[ (c,p) := ss jf ]} ∪ Δf).
  { unfold Δ'. rewrite RE3_fupd_ne by done. apply RE3_fupd_eq. }
  assert (HΔ'sb : Δ' (SBuf c (π q) p) = Δ (SBuf c (π q) p) ∪ Δy).
  { unfold Δ'. apply RE3_fupd_eq. }
  assert (HΔ'o : ∀ s, s ≠ STh i -> s ≠ SBuf c (π q) p -> Δ' s = Δ s).
  { intros s H1 H2. unfold Δ'. by rewrite !RE3_fupd_ne. }
  assert (Hchar : ∀ s e σ, Δ' s !! e = Some σ ->
    (Δ s !! e = Some σ ∧ Δy !! e = None ∧ e ≠ (c,p)) ∨
    (s = STh i ∧ e = (c,p) ∧ σ = ss jf) ∨
    (s = SBuf c (π q) p ∧ Δy !! e = Some σ)).
  { intros s e σ Hs.
    destruct (decide (s = STh i)) as [->|Hs1];
      [|destruct (decide (s = SBuf c (π q) p)) as [->|Hs2]].
    - rewrite HΔ'th in Hs. apply lookup_union_Some_raw in Hs as [Hs|[Hs Hs']].
      + apply lookup_singleton_Some in Hs as [<- <-]. by right; left.
      + left. split_and!.
        * by apply HfTh.
        * by eapply map_disjoint_Some_r.
        * intros ->. by apply lookup_singleton_None in Hs.
    - rewrite HΔ'sb in Hs. apply lookup_union_Some_raw in Hs as [Hs|[Hs Hs']].
      + left. split_and!; [done| |].
        * by eapply map_disjoint_Some_l.
        * intros ->. by pose proof (RE3_uniq _ _ _ _ _ _ _ _ _ _ _ _ HI Hs Hcp).
      + by right; right.
    - rewrite HΔ'o in Hs by done. left. split_and!; [done| |].
      + destruct (Δy !! e) eqn:E; [|done]. exfalso. apply Hs1.
        eapply RE3_uniq; [exact HI|exact Hs|apply HyTh; exact E].
      + intros ->. apply Hs1. eapply RE3_uniq; [exact HI|exact Hs|exact Hcp]. }
  assert (Hrev : ∀ s e σ, Δ s !! e = Some σ -> ∃ s' σ', Δ' s' !! e = Some σ').
  { intros s e σ Hs.
    destruct (decide (e = (c,p))) as [->|Hne].
    { exists (STh i), (ss jf). rewrite HΔ'th. apply lookup_union_Some_l, lookup_singleton_eq. }
    destruct (Δy !! e) as [σy|] eqn:Ey.
    { exists (SBuf c (π q) p), σy. rewrite HΔ'sb. by apply lookup_union_Some_r. }
    destruct (decide (s = STh i)) as [->|Hs1];
      [|destruct (decide (s = SBuf c (π q) p)) as [->|Hs2]].
    - exists (STh i), σ. rewrite HΔ'th. rewrite HΔi, HΔ0 in Hs.
      apply lookup_union_Some_raw in Hs as [Hs|[_ Hs]].
      + apply lookup_union_Some_raw in Hs as [Hs|[_ Hs]]; [|RE3_cong].
        apply lookup_singleton_Some in Hs as [Heq _]. congruence.
      + apply lookup_union_Some_raw. right. split; [by apply lookup_singleton_ne|done].
    - exists (SBuf c (π q) p), σ. rewrite HΔ'sb. by apply lookup_union_Some_l.
    - exists s, σ. by rewrite HΔ'o. }
  destruct (graph_ok_slide (live h) own ori (Thread i) (Chan c) (c,p) (dom Δy)
              (inv_graph _ _ _ _ _ _ _ HI) Hlcp) as [ori' Hg].
  { by left. }
  { intros e He. apply elem_of_dom in He as [σ He].
    destruct (inv_own1 _ _ _ _ _ _ _ HI _ _ _ (HyTh _ _ He)) as (? & _ & ?).
    split_and!; [done|done|]. intros ->. RE3_cong. }
  exists Δ', (fupd σsF c (<[p := ss jf]> (σsF c))),
    (fupd bufsF c (push p (π q) (fin_to_nat jf, ts jf) (bufsF c))),
    (λ e, if decide (e ∈ dom Δy) then Chan c else own e), ori'.
  constructor.
  - intros i' e Hi'. destruct (RE3_thr_lookup _ _ _ _ _ _ Hes Hi') as [[-> ->]|[Hne Hi'']].
    + rewrite HΔ'th. apply Hplug; [|done]. by apply map_disjoint_singleton_l_2.
    + rewrite HΔ'o by congruence. by eapply inv_thr.
  - intros i' Hi'. destruct (RE3_thr_none _ _ _ _ _ Hes Hi') as [Hne Hi''].
    rewrite HΔ'o by congruence. by eapply inv_thr_none.
  - intros c'. unfold fupd. case_decide; [by subst|]. by eapply inv_sess.
  - intros c' q'. pose proof (live_push h p (c, π q) (fin_to_nat jf, y) (c',q')) as Hl.
    unfold live in Hl. rewrite Hl. unfold fupd. case_decide; [subst; rewrite push_dom|];
      by eapply inv_live.
  - intros c' q' p'. rewrite hbuf_push. case_decide as Hd.
    + destruct Hd as (-> & -> & ->). right. rewrite Hhb.
      exists (buf ++ [(fin_to_nat jf, y)]), (tb ++ [(fin_to_nat jf, ts jf)]).
      split_and!; [done| |].
      * rewrite RE3_fupd_eq, push_tbuf, decide_True by done. by rewrite Htb.
      * rewrite HΔ'sb. by apply buf_typed_snoc.
    + rewrite HΔ'o by (done || (intros Heq; injection Heq as -> -> ->; by apply Hd)).
      assert (tbuf (fupd bufsF c (push p (π q) (fin_to_nat jf, ts jf) (bufsF c)) c') q' p'
              = tbuf (bufsF c') q' p') as ->.
      { unfold fupd. case_decide; [subst|done]. rewrite push_tbuf, decide_False; [done|].
        intros [-> ->]. by apply Hd. }
      by eapply inv_buf.
  - intros s e σ Hs.
    destruct (Hchar _ _ _ Hs) as [(Hs' & Hy' & Hne)|[(-> & -> & ->)|(-> & Hy')]].
    + destruct (inv_own1 _ _ _ _ _ _ _ HI _ _ _ Hs') as (Hl & Hσ & Ho). split_and!.
      * by apply live_push.
      * by rewrite RE3_sigma_upd.
      * simpl. rewrite decide_False; [done|]. by apply not_elem_of_dom.
    + split_and!; [by apply live_push| |].
      * simpl. rewrite RE3_fupd_eq. apply lookup_insert_eq.
      * simpl. rewrite decide_False; [done|]. by apply not_elem_of_dom.
    + destruct (inv_own1 _ _ _ _ _ _ _ HI _ _ _ (HyTh _ _ Hy')) as (Hl & Hσ & Ho).
      assert (e ≠ (c,p)) by (intros ->; RE3_cong).
      split_and!; [by apply live_push|by rewrite RE3_sigma_upd|].
      simpl. rewrite decide_True; [done|]. apply elem_of_dom. eauto.
  - intros e Hl. apply live_push in Hl.
    destruct (inv_own2 _ _ _ _ _ _ _ HI e Hl) as (s & σ & Hs). by eapply Hrev.
  - intros s1 s2 Hne. apply map_disjoint_spec. intros e σ1 σ2 H1 H2.
    destruct (Hchar _ _ _ H1) as [(H1' & Hy1 & Hn1)|[(Hs1 & He1 & _)|(Hs1 & Hy1)]];
    destruct (Hchar _ _ _ H2) as [(H2' & Hy2 & Hn2)|[(Hs2 & He2 & _)|(Hs2 & Hy2)]];
      try RE3_cong.
    eapply map_disjoint_spec; [apply (inv_disj _ _ _ _ _ _ _ HI _ _ Hne)|exact H1'|exact H2'].
  - eapply graph_ok_mono; [exact Hg|]. intros e. apply live_push.
Qed.

Lemma inv_step_recv es h Δ σsF bufsF own ori i k q c p π j y h' :
  Inv es h Δ σsF bufsF own ori ->
  es !! i = Some (k (Recv q (Val (ChanV (c,p) π)))) -> ctx k ->
  pop (π q) (c,p) h = Some ((j,y), h') ->
  inv (<[i := k (Val (InjNV j (PairV (ChanV (c,p) π) y)))]> es) h'.
Proof.
  intros HI Hes Hk Hpop.
  pose proof (inv_thr _ _ _ _ _ _ _ HI _ _ Hes) as Ht.
  destruct (ctx_rtyped _ _ _ _ Hk Ht) as (Δ0 & Δf & t0 & HΔi & H0f & Ht0 & Hplug).
  destruct (recv_inv _ _ _ _ _ _ Ht0) as (n & ts & ss & HΔ0 & Hres).
  assert (Hcp : Δ (STh i) !! (c,p) = Some (RecvT n (π q) ts ss)).
  { rewrite HΔi, HΔ0. apply lookup_union_Some_l, lookup_singleton_eq. }
  destruct (inv_own1 _ _ _ _ _ _ _ HI _ _ _ Hcp) as (Hlcp & Hσcp & Howncp). simpl in Hσcp.
  destruct (pop_hbuf _ _ _ _ _ _ Hpop) as (buf & Hhb & Hhb' & Hlive').
  destruct (inv_buf _ _ _ _ _ _ _ HI c p (π q))
    as [(Hn & _ & _)|(buf0 & tb & Hhb0 & Htb & Hbt)]; [congruence|].
  rewrite Hhb in Hhb0. injection Hhb0 as <-.
  destruct (buf_typed_cons_inv _ _ _ _ _ Hbt) as (t & tb' & Δ1 & Δ2 & -> & HΔb & H12 & Hy & Hbt').
  destruct (pop_tbuf _ _ _ _ _ Htb) as (bufs' & Hpop' & Htb' & Hdom').
  destruct (sbufs_typed_recv _ _ (inv_sess _ _ _ _ _ _ _ HI c) bufs' n (π q) p t j ts ss
              Hσcp Hpop') as (jf & -> & -> & Hsess').
  (* facts about the split *)
  assert (H1b : ∀ e σ, Δ1 !! e = Some σ -> Δ (SBuf c p (π q)) !! e = Some σ).
  { intros e σ He. rewrite HΔb. by apply lookup_union_Some_l. }
  assert (H2b : ∀ e σ, Δ2 !! e = Some σ -> Δ (SBuf c p (π q)) !! e = Some σ).
  { intros e σ He. rewrite HΔb. by apply lookup_union_Some_r. }
  assert (HfTh : ∀ e σ, Δf !! e = Some σ -> Δ (STh i) !! e = Some σ).
  { intros e σ He. rewrite HΔi. by apply lookup_union_Some_r. }
  assert (Hfcp : Δf !! (c,p) = None).
  { eapply map_disjoint_Some_l; [exact H0f|]. rewrite HΔ0. apply lookup_singleton_eq. }
  assert (H1cp : Δ1 !! (c,p) = None).
  { destruct (Δ1 !! (c,p)) eqn:E; [|done]. exfalso.
    by pose proof (RE3_uniq _ _ _ _ _ _ _ _ _ _ _ _ HI (H1b _ _ E) Hcp). }
  assert (H1f : Δ1 ##ₘ Δf).
  { apply map_disjoint_spec. intros e σ1 σ2 E1 E2.
    by pose proof (RE3_uniq _ _ _ _ _ _ _ _ _ _ _ _ HI (H1b _ _ E1) (HfTh _ _ E2)). }
  assert (Hs1 : {[ (c,p) := ss jf ]} ##ₘ Δ1) by (by apply map_disjoint_singleton_l_2).
  assert (Hs1f : {[ (c,p) := ss jf ]} ∪ Δ1 ##ₘ Δf).
  { apply map_disjoint_union_l. split; [by apply map_disjoint_singleton_l_2|done]. }
  pose (Δ' := fupd (fupd Δ (STh i) ({[ (c,p) := ss jf ]} ∪ Δ1 ∪ Δf))
                   (SBuf c p (π q)) Δ2).
  assert (HΔ'th : Δ' (STh i) = {[ (c,p) := ss jf ]} ∪ Δ1 ∪ Δf).
  { unfold Δ'. rewrite RE3_fupd_ne by done. apply RE3_fupd_eq. }
  assert (HΔ'sb : Δ' (SBuf c p (π q)) = Δ2).
  { unfold Δ'. apply RE3_fupd_eq. }
  assert (HΔ'o : ∀ s, s ≠ STh i -> s ≠ SBuf c p (π q) -> Δ' s = Δ s).
  { intros s E1 E2. unfold Δ'. by rewrite !RE3_fupd_ne. }
  assert (Hchar : ∀ s e σ, Δ' s !! e = Some σ ->
    (Δ s !! e = Some σ ∧ Δ1 !! e = None ∧ e ≠ (c,p)) ∨
    (s = STh i ∧ e = (c,p) ∧ σ = ss jf) ∨
    (s = STh i ∧ Δ1 !! e = Some σ)).
  { intros s e σ Hs.
    destruct (decide (s = STh i)) as [->|Hn1];
      [|destruct (decide (s = SBuf c p (π q))) as [->|Hn2]].
    - rewrite HΔ'th in Hs. apply lookup_union_Some_raw in Hs as [Hs|[Hs Hs']].
      + apply lookup_union_Some_raw in Hs as [Hs|[Hs Hs']].
        * apply lookup_singleton_Some in Hs as [<- <-]. by right; left.
        * by right; right.
      + apply lookup_union_None in Hs as [Hs Hs''].
        left. split_and!; [by apply HfTh|done|].
        intros ->. by apply lookup_singleton_None in Hs.
    - rewrite HΔ'sb in Hs. left. split_and!.
      + by apply H2b.
      + eapply map_disjoint_Some_r; [exact H12|exact Hs].
      + intros ->. by pose proof (RE3_uniq _ _ _ _ _ _ _ _ _ _ _ _ HI (H2b _ _ Hs) Hcp).
    - rewrite HΔ'o in Hs by done. left. split_and!; [done| |].
      + destruct (Δ1 !! e) eqn:E; [|done]. exfalso. apply Hn2.
        eapply RE3_uniq; [exact HI|exact Hs|apply H1b; exact E].
      + intros ->. apply Hn1. eapply RE3_uniq; [exact HI|exact Hs|exact Hcp]. }
  assert (Hrev : ∀ s e σ, Δ s !! e = Some σ -> ∃ s' σ', Δ' s' !! e = Some σ').
  { intros s e σ Hs.
    destruct (decide (e = (c,p))) as [->|Hne].
    { exists (STh i), (ss jf). rewrite HΔ'th.
      apply lookup_union_Some_l, lookup_union_Some_l, lookup_singleton_eq. }
    destruct (Δ1 !! e) as [σ1|] eqn:E1.
    { exists (STh i), σ1. rewrite HΔ'th. apply lookup_union_Some_l.
      by apply lookup_union_Some_r. }
    destruct (decide (s = STh i)) as [->|Hn1];
      [|destruct (decide (s = SBuf c p (π q))) as [->|Hn2]].
    - exists (STh i), σ. rewrite HΔ'th. rewrite HΔi, HΔ0 in Hs.
      apply lookup_union_Some_raw in Hs as [Hs|[_ Hs]].
      + apply lookup_singleton_Some in Hs as [Heq _]. RE3_cong.
      + by apply lookup_union_Some_r.
    - exists (SBuf c p (π q)), σ. rewrite HΔ'sb. rewrite HΔb in Hs.
      apply lookup_union_Some_raw in Hs as [Hs|[_ Hs]]; [RE3_cong|done].
    - exists s, σ. by rewrite HΔ'o. }
  destruct (graph_ok_slide (live h) own ori (Chan c) (Thread i) (c,p) (dom Δ1)
              (inv_graph _ _ _ _ _ _ _ HI) Hlcp) as [ori' Hg].
  { by right. }
  { intros e He. apply elem_of_dom in He as [σ He].
    destruct (inv_own1 _ _ _ _ _ _ _ HI _ _ _ (H1b _ _ He)) as (? & _ & ?).
    split_and!; [done|done|]. intros ->. RE3_cong. }
  exists Δ', (fupd σsF c (<[p := ss jf]> (σsF c))), (fupd bufsF c bufs'),
    (λ e, if decide (e ∈ dom Δ1) then Thread i else own e), ori'.
  constructor.
  - intros i' e Hi'. destruct (RE3_thr_lookup _ _ _ _ _ _ Hes Hi') as [[-> ->]|[Hne Hi'']].
    + rewrite HΔ'th. apply Hplug; [done|]. by apply Hres.
    + rewrite HΔ'o by congruence. by eapply inv_thr.
  - intros i' Hi'. destruct (RE3_thr_none _ _ _ _ _ Hes Hi') as [Hne Hi''].
    rewrite HΔ'o by congruence. by eapply inv_thr_none.
  - intros c'. unfold fupd. case_decide; [by subst c'|]. by eapply inv_sess.
  - intros c' q'. pose proof (Hlive' (c',q')) as Hl.
    unfold live in Hl. rewrite Hl. unfold fupd. case_decide; [subst c'; rewrite Hdom'|];
      by eapply inv_live.
  - intros c' q' p'. rewrite Hhb'. case_decide as Hd.
    + destruct Hd as (-> & -> & ->). right.
      exists buf, tb'. split_and!; [done| |].
      * rewrite RE3_fupd_eq, Htb', decide_True by done. done.
      * by rewrite HΔ'sb.
    + rewrite HΔ'o by (done || (intros Heq; injection Heq as -> -> ->; by apply Hd)).
      assert (tbuf (fupd bufsF c bufs' c') q' p' = tbuf (bufsF c') q' p') as ->.
      { unfold fupd. case_decide; [subst c'|done]. rewrite Htb', decide_False; [done|].
        intros [-> ->]. by apply Hd. }
      by eapply inv_buf.
  - intros s e σ Hs.
    destruct (Hchar _ _ _ Hs) as [(Hs' & Hy' & Hne)|[(-> & -> & ->)|(-> & Hy')]].
    + destruct (inv_own1 _ _ _ _ _ _ _ HI _ _ _ Hs') as (Hl & Hσ & Ho). split_and!.
      * by apply Hlive'.
      * by rewrite RE3_sigma_upd.
      * simpl. rewrite decide_False; [done|]. by apply not_elem_of_dom.
    + split_and!; [by apply Hlive'| |].
      * simpl. rewrite RE3_fupd_eq. apply lookup_insert_eq.
      * simpl. rewrite decide_False; [done|]. by apply not_elem_of_dom.
    + destruct (inv_own1 _ _ _ _ _ _ _ HI _ _ _ (H1b _ _ Hy')) as (Hl & Hσ & Ho).
      assert (e ≠ (c,p)) by (intros ->; RE3_cong).
      split_and!; [by apply Hlive'|by rewrite RE3_sigma_upd|].
      simpl. rewrite decide_True; [done|]. apply elem_of_dom. eauto.
  - intros e Hl. apply Hlive' in Hl.
    destruct (inv_own2 _ _ _ _ _ _ _ HI e Hl) as (s & σ & Hs). by eapply Hrev.
  - intros s1 s2 Hne. apply map_disjoint_spec. intros e σ1 σ2 E1 E2.
    destruct (Hchar _ _ _ E1) as [(E1' & Hy1 & Hn1)|[(Hs1' & He1 & _)|(Hs1' & Hy1)]];
    destruct (Hchar _ _ _ E2) as [(E2' & Hy2 & Hn2)|[(Hs2' & He2 & _)|(Hs2' & Hy2)]];
      try RE3_cong.
    eapply map_disjoint_spec; [apply (inv_disj _ _ _ _ _ _ _ HI _ _ Hne)|exact E1'|exact E2'].
  - eapply graph_ok_mono; [exact Hg|]. intros e. apply Hlive'.
Qed.
(* END RE3 *)
(* BEGIN RE4 *)
Definition RE4_fget {A} n (g : fin n -> A) (d : A) (m : nat) : A :=
  match decide (m < n) with left H => g (nat_to_fin H) | right _ => d end.

Lemma RE4_fget_fin {A} n (g : fin n -> A) d (p : fin n) : RE4_fget n g d (fin_to_nat p) = g p.
Proof.
  unfold RE4_fget. destruct (decide _) as [H|H].
  - f_equal. apply nat_to_fin_to_nat.
  - exfalso. apply H, fin_to_nat_lt.
Qed.

Lemma RE4_fget_other {A} n (g : fin n -> A) d m :
  (∀ p : fin n, m ≠ fin_to_nat p) -> RE4_fget n g d m = d.
Proof.
  intros Hm. unfold RE4_fget. destruct (decide _) as [H|H]; [|done].
  exfalso. apply (Hm (nat_to_fin H)). by rewrite fin_to_nat_to_fin.
Qed.

Lemma RE4_nat_fin n m : m < n -> ∃ p : fin n, fin_to_nat p = m.
Proof. intros H. exists (nat_to_fin H). apply fin_to_nat_to_fin. Qed.

Lemma RE4_disj_contra (m1 m2 : ctxE) e x y :
  m1 ##ₘ m2 -> m1 !! e = Some x -> m2 !! e = Some y -> False.
Proof. intros Hd H1 H2. exact (proj1 (map_disjoint_spec m1 m2) Hd e x y H1 H2). Qed.

Section RE4_spawn_sec.
Context (es : list expr) (h : heap) (Δ : slot -> ctxE)
  (σsF : session -> gmap participant session_type)
  (bufsF : session -> bufsT participant participant sentryT)
  (own : endpoint -> object) (ori : endpoint -> bool)
  (i : nat) (k : expr -> expr) (n : nat) (c : session) (Δ0 Δf : ctxE)
  (σs : fin (S n) -> session_type) (fΔ : fin n -> ctxE) (fv : fin n -> val) (t0 : type).

Hypothesis (HI : Inv es h Δ σsF bufsF own ori).
Hypothesis (Hi : i < length es).
Hypothesis (Hfresh : ∀ p, h !! (c,p) = None).
Hypothesis (HΔi : Δ (STh i) = Δ0 ∪ Δf).
Hypothesis (H0f : Δ0 ##ₘ Δf).
Hypothesis (Hdu : dunion n Δ0 fΔ).
Hypothesis (Hcons : consistent (S n) σs).
Hypothesis (Hplug : ∀ Δ0' e0', Δ0' ##ₘ Δf -> rtyped Δ0' ∅ e0' t0 ->
  rtyped (Δ0' ∪ Δf) ∅ (k e0') UnitT).
Hypothesis (Hc0 : rtyped {[ (c,0) := σs 0%fin ]} ∅ (Val (ChanV (c,0) id)) t0).
Hypothesis (Hfv : ∀ p, rtyped (fΔ p) ∅ (Val (fv p)) (FunT (ChanT (σs (FS p))) UnitT)).

Local Notation h' := (gmap_unslice (init_chans (S n)) c ∪ h).

Lemma RE4_old_not_c s e σ : Δ s !! e = Some σ -> fst e ≠ c.
Proof.
  intros Hs. destruct (inv_own1 _ _ _ _ _ _ _ HI _ _ _ Hs) as [Hl _].
  destruct e as [c' q]; simpl; intros ->. unfold live in Hl. rewrite Hfresh in Hl.
  by destruct Hl.
Qed.

Lemma RE4_fΔ_Δ0 p e σ : fΔ p !! e = Some σ -> Δ0 !! e = Some σ.
Proof. intros H. apply (proj2 Hdu). eauto. Qed.

Lemma RE4_fΔ_Δi p e σ : fΔ p !! e = Some σ -> Δ (STh i) !! e = Some σ.
Proof.
  intros H. rewrite HΔi. apply lookup_union_Some_raw. left. by eapply RE4_fΔ_Δ0.
Qed.

Lemma RE4_Δf_Δi e σ : Δf !! e = Some σ -> Δ (STh i) !! e = Some σ.
Proof.
  intros H. rewrite HΔi. apply lookup_union_Some_raw. right. split; [|done].
  eapply map_disjoint_Some_r; eauto.
Qed.

Lemma RE4_new_empty j : length es ≤ j -> Δ (STh j) = ∅.
Proof. intros. apply (inv_thr_none _ _ _ _ _ _ _ HI). by apply lookup_ge_None. Qed.

Definition RE4_newΔ (p : fin n) : ctxE := fΔ p ∪ {[ (c, S (fin_to_nat p)) := σs (FS p) ]}.

Definition RE4_Δ' (s : slot) : ctxE :=
  match s with
  | STh j => if decide (j = i) then {[ (c,0) := σs 0%fin ]} ∪ Δf
             else if decide (length es ≤ j) then RE4_fget n RE4_newΔ (Δ s) (j - length es)
             else Δ s
  | SBuf _ _ _ => Δ s
  end.

Lemma RE4_Δ'_i : RE4_Δ' (STh i) = {[ (c,0) := σs 0%fin ]} ∪ Δf.
Proof. unfold RE4_Δ'. by rewrite decide_True. Qed.

Lemma RE4_Δ'_new (p : fin n) : RE4_Δ' (STh (length es + fin_to_nat p)) = RE4_newΔ p.
Proof.
  unfold RE4_Δ'. rewrite decide_False by lia. rewrite decide_True by lia.
  replace (length es + fin_to_nat p - length es) with (fin_to_nat p) by lia.
  apply RE4_fget_fin.
Qed.

Lemma RE4_Δ'_other s : s ≠ STh i -> (∀ p : fin n, s ≠ STh (length es + fin_to_nat p)) ->
  RE4_Δ' s = Δ s.
Proof.
  intros H1 H2. destruct s as [j|]; [|done]. unfold RE4_Δ'.
  rewrite decide_False by congruence.
  destruct (decide (length es ≤ j)); [|done].
  apply RE4_fget_other. intros p Hp. apply (H2 p). f_equal. lia.
Qed.

Lemma RE4_slot_cases s :
  s = STh i ∨ (∃ p : fin n, s = STh (length es + fin_to_nat p)) ∨
  (s ≠ STh i ∧ (∀ p : fin n, s ≠ STh (length es + fin_to_nat p))).
Proof.
  destruct (decide (s = STh i)) as [|Hne]; [by left|right].
  destruct s as [j|c' q pp].
  - destruct (decide (length es ≤ j ∧ j < length es + n)) as [Hj|Hj].
    + left. destruct (RE4_nat_fin n (j - length es)) as [p Hp]; [lia|].
      exists p. f_equal. lia.
    + right. split; [done|]. intros p [= ->]. pose proof (fin_to_nat_lt p). lia.
  - right. split; [done|]. by intros p.
Qed.

Definition RE4_tid (m : nat) : nat := match m with 0 => i | S m' => length es + m' end.

Definition RE4_part (e : endpoint) : option nat :=
  (λ x : nat * fin n, S (fin_to_nat x.2)) <$>
    list_find (λ p, is_Some (fΔ p !! e)) (enum (fin n)).

Definition RE4_own' (e : endpoint) : object :=
  if decide (fst e = c) then Thread (RE4_tid (snd e))
  else match RE4_part e with Some m => Thread (RE4_tid m) | None => own e end.

Lemma RE4_part_Some p e σ : fΔ p !! e = Some σ -> RE4_part e = Some (S (fin_to_nat p)).
Proof.
  intros Hp. unfold RE4_part.
  destruct (list_find _ _) as [[j p']|] eqn:E; simpl.
  - apply list_find_Some in E as (_ & [σ' Hp'] & _).
    destruct (decide (p = p')) as [->|Hne]; [done|].
    exfalso. eapply RE4_disj_contra; [apply (proj1 Hdu p p' Hne)|done|done].
  - apply list_find_None in E. rewrite Forall_forall in E.
    exfalso. apply (E p); [apply elem_of_enum|eauto].
Qed.

Lemma RE4_part_None e : (∀ p, fΔ p !! e = None) -> RE4_part e = None.
Proof.
  intros H. unfold RE4_part. destruct (list_find _ _) as [[j p']|] eqn:E; [|done].
  apply list_find_Some in E as (_ & [σ' Hp'] & _). by rewrite H in Hp'.
Qed.

Lemma RE4_part_inv e m : RE4_part e = Some m -> ∃ p σ, m = S (fin_to_nat p) ∧ fΔ p !! e = Some σ.
Proof.
  unfold RE4_part. destruct (list_find _ _) as [[j p']|] eqn:E; simpl; [|done].
  intros [= <-]. apply list_find_Some in E as (_ & [σ' Hp'] & _). eauto.
Qed.

Lemma RE4_live' e : live h' e <-> live h e ∨ (fst e = c ∧ snd e ≤ n).
Proof.
  destruct e as [c' q]. rewrite spawn_heap_live by done. simpl.
  destruct (decide (c' = c)) as [->|Hne].
  - unfold live. rewrite Hfresh. split.
    + intros. right. lia.
    + intros [[? Hx]|[_ ?]]; [done|lia].
  - split; [by left|]. by intros [?|[? _]].
Qed.

Lemma RE4_own1 s e σ : RE4_Δ' s !! e = Some σ ->
  live h' e ∧ fupd σsF c (fin_gmap (S n) σs) (fst e) !! snd e = Some σ ∧
  RE4_own' e = slot_obj s.
Proof.
  intros Hs.
  destruct (RE4_slot_cases s) as [->|[[p ->]|[Hn1 Hn2]]].
  - rewrite RE4_Δ'_i in Hs. apply lookup_union_Some_raw in Hs as [Hs|[_ Hs]].
    + apply lookup_singleton_Some in Hs as [<- <-]. split_and!.
      * apply RE4_live'. right. simpl. split; [done|lia].
      * unfold fupd. simpl. rewrite decide_True by done. exact (fin_gmap_lookup (S n) σs 0%fin).
      * unfold RE4_own'. simpl. by rewrite decide_True.
    + apply RE4_Δf_Δi in Hs as Hs'.
      pose proof (RE4_old_not_c _ _ _ Hs') as Hc.
      destruct (inv_own1 _ _ _ _ _ _ _ HI _ _ _ Hs') as (Hl & Hσ & Ho).
      split_and!.
      * apply RE4_live'. by left.
      * unfold fupd. by rewrite decide_False.
      * unfold RE4_own'. rewrite decide_False by done. rewrite RE4_part_None; [done|].
        intros p. destruct (fΔ p !! e) eqn:E; [|done]. exfalso.
        apply RE4_fΔ_Δ0 in E. eapply RE4_disj_contra; eauto.
  - rewrite RE4_Δ'_new in Hs. unfold RE4_newΔ in Hs.
    apply lookup_union_Some_raw in Hs as [Hs|[_ Hs]].
    + apply RE4_fΔ_Δi in Hs as Hs'.
      pose proof (RE4_old_not_c _ _ _ Hs') as Hc.
      destruct (inv_own1 _ _ _ _ _ _ _ HI _ _ _ Hs') as (Hl & Hσ & Ho).
      split_and!.
      * apply RE4_live'. by left.
      * unfold fupd. by rewrite decide_False.
      * unfold RE4_own'. rewrite decide_False by done. by rewrite (RE4_part_Some _ _ _ Hs).
    + apply lookup_singleton_Some in Hs as [<- <-]. pose proof (fin_to_nat_lt p).
      split_and!.
      * apply RE4_live'. right. simpl. split; [done|lia].
      * unfold fupd. simpl. rewrite decide_True by done. exact (fin_gmap_lookup (S n) σs (FS p)).
      * unfold RE4_own'. simpl. by rewrite decide_True.
  - rewrite RE4_Δ'_other in Hs by done.
    pose proof (RE4_old_not_c _ _ _ Hs) as Hc.
    destruct (inv_own1 _ _ _ _ _ _ _ HI _ _ _ Hs) as (Hl & Hσ & Ho).
    split_and!.
    + apply RE4_live'. by left.
    + unfold fupd. by rewrite decide_False.
    + unfold RE4_own'. rewrite decide_False by done. rewrite RE4_part_None; [done|].
      intros p. destruct (fΔ p !! e) eqn:E; [|done]. exfalso.
      apply RE4_fΔ_Δi in E. eapply RE4_disj_contra; [|exact E|exact Hs].
      apply (inv_disj _ _ _ _ _ _ _ HI). done.
Qed.

Lemma RE4_own2 e : live h' e -> ∃ s σ, RE4_Δ' s !! e = Some σ.
Proof.
  intros Hl. apply RE4_live' in Hl as [Hl|[Hc Hq]].
  - destruct (inv_own2 _ _ _ _ _ _ _ HI _ Hl) as (s & σ & Hs).
    pose proof (RE4_old_not_c _ _ _ Hs) as Hc.
    destruct (RE4_slot_cases s) as [->|[[p ->]|[Hn1 Hn2]]].
    + rewrite HΔi in Hs. apply lookup_union_Some_raw in Hs as [Hs|[_ Hs]].
      * apply (proj2 Hdu) in Hs as [p Hp]. exists (STh (length es + fin_to_nat p)), σ.
        rewrite RE4_Δ'_new. unfold RE4_newΔ. apply lookup_union_Some_raw. by left.
      * exists (STh i), σ. rewrite RE4_Δ'_i. apply lookup_union_Some_raw. right.
        split; [|done]. apply lookup_singleton_None. intros Heq. apply Hc. by rewrite <- Heq.
    + rewrite RE4_new_empty in Hs by lia. simplify_map_eq.
    + exists s, σ. by rewrite RE4_Δ'_other.
  - destruct e as [c' q]. simpl in *. subst c'. destruct q as [|m].
    + exists (STh i), (σs 0%fin). rewrite RE4_Δ'_i. apply lookup_union_Some_raw. left.
      by apply lookup_singleton_Some.
    + destruct (RE4_nat_fin n m) as [p <-]; [lia|].
      exists (STh (length es + fin_to_nat p)), (σs (FS p)). rewrite RE4_Δ'_new.
      unfold RE4_newΔ. apply lookup_union_Some_raw. right.
      split; [|by apply lookup_singleton_Some].
      destruct (fΔ p !! (c, S (fin_to_nat p))) eqn:E; [|done]. exfalso.
      apply RE4_fΔ_Δi, RE4_old_not_c in E. done.
Qed.

Lemma RE4_disj s1 s2 : s1 ≠ s2 -> RE4_Δ' s1 ##ₘ RE4_Δ' s2.
Proof.
  intros Hne. apply map_disjoint_spec. intros e σ1 σ2 H1 H2.
  destruct (RE4_own1 _ _ _ H1) as (_ & _ & O1).
  destruct (RE4_own1 _ _ _ H2) as (_ & _ & O2).
  destruct s1 as [j1|c1 q1 p1], s2 as [j2|c2 q2 p2]; simpl in O1, O2;
    rewrite O1 in O2; try congruence.
  simpl in H1, H2. eapply RE4_disj_contra; [|exact H1|exact H2].
  by apply (inv_disj _ _ _ _ _ _ _ HI).
Qed.

Lemma RE4_thr j e :
  (<[i := k (Val (ChanV (c,0) id))]> es ++ init_threads c n fv) !! j = Some e ->
  rtyped (RE4_Δ' (STh j)) ∅ e UnitT.
Proof.
  intros Hj. rewrite lookup_app in Hj.
  destruct (<[i:=_]> es !! j) as [e'|] eqn:E.
  - injection Hj as <-. rewrite list_lookup_insert in E.
    destruct (decide (i = j ∧ i < length es)) as [[<- _]|Hn].
    + injection E as <-. rewrite RE4_Δ'_i. apply Hplug; [|done].
      apply map_disjoint_singleton_l. destruct (Δf !! (c,0)) eqn:E; [|done].
      apply RE4_Δf_Δi, RE4_old_not_c in E. done.
    + assert (j ≠ i) by (intros ->; tauto).
      pose proof (lookup_lt_Some _ _ _ E).
      rewrite RE4_Δ'_other.
      * by eapply (inv_thr _ _ _ _ _ _ _ HI).
      * congruence.
      * intros p [=]. lia.
  - apply lookup_ge_None in E. rewrite length_insert in E, Hj.
    pose proof (lookup_lt_Some _ _ _ Hj) as Hlt. rewrite init_threads_length in Hlt.
    destruct (RE4_nat_fin n (j - length es)) as [p Hp]; [lia|].
    rewrite <- Hp in Hj. rewrite init_threads_lookup in Hj. injection Hj as <-.
    replace j with (length es + fin_to_nat p) by lia. rewrite RE4_Δ'_new. unfold RE4_newΔ.
    apply app_chan_typed; [apply Hfv|].
    apply map_disjoint_singleton_r. destruct (fΔ p !! (c, S (fin_to_nat p))) eqn:E'; [|done].
    apply RE4_fΔ_Δi, RE4_old_not_c in E'. done.
Qed.

Lemma RE4_thr_none j :
  (<[i := k (Val (ChanV (c,0) id))]> es ++ init_threads c n fv) !! j = None ->
  RE4_Δ' (STh j) = ∅.
Proof.
  intros Hj. apply lookup_ge_None in Hj.
  rewrite length_app, length_insert, init_threads_length in Hj.
  rewrite RE4_Δ'_other.
  - apply RE4_new_empty. lia.
  - intros [=]. lia.
  - intros p [=]. pose proof (fin_to_nat_lt p). lia.
Qed.

Lemma RE4_graph : ∃ ori', graph_ok (live h') RE4_own' ori'.
Proof.
  destruct (graph_ok_spawn (live h) own ori i n c RE4_tid RE4_part) as [ori' Hg].
  - apply (inv_graph _ _ _ _ _ _ _ HI).
  - intros q Hl. unfold live in Hl. rewrite Hfresh in Hl. by destruct Hl.
  - intros e Hl Ho. destruct (inv_own2 _ _ _ _ _ _ _ HI _ Hl) as (s & σ & Hs).
    destruct (inv_own1 _ _ _ _ _ _ _ HI _ _ _ Hs) as (_ & _ & Ho').
    rewrite Ho in Ho'. destruct s as [j|c' q p]; simpl in Ho'; [done|].
    injection Ho' as <-.
    destruct (inv_buf _ _ _ _ _ _ _ HI c q p) as [(_ & _ & HE)|(buf & tb & Hb & _)].
    + rewrite HE in Hs. simplify_map_eq.
    + unfold hbuf in Hb. by rewrite Hfresh in Hb.
  - done.
  - intros [|m] [|m'] ? ? Heq; simpl in Heq; lia.
  - intros [|m] ?; [lia|]. simpl. split; [lia|].
    intros e Hl Ho. destruct (inv_own2 _ _ _ _ _ _ _ HI _ Hl) as (s & σ & Hs).
    destruct (inv_own1 _ _ _ _ _ _ _ HI _ _ _ Hs) as (_ & _ & Ho').
    rewrite Ho in Ho'. destruct s as [j|]; simpl in Ho'; [|done]. injection Ho' as <-.
    rewrite RE4_new_empty in Hs by lia. simplify_map_eq.
  - intros e m Hp. apply RE4_part_inv in Hp as (p & σ & -> & Hp).
    pose proof (fin_to_nat_lt p). apply RE4_fΔ_Δi in Hp.
    destruct (inv_own1 _ _ _ _ _ _ _ HI _ _ _ Hp) as (Hl & _ & Ho).
    split; [lia|]. by split.
  - exists ori'. eapply graph_ok_mono; [exact Hg|]. intros e He. by apply RE4_live' in He.
Qed.

Lemma RE4_main : inv (<[i := k (Val (ChanV (c,0) id))]> es ++ init_threads c n fv) h'.
Proof.
  destruct RE4_graph as [ori' Hg].
  exists RE4_Δ', (fupd σsF c (fin_gmap (S n) σs)), (fupd bufsF c (init_chans (S n))), RE4_own', ori'.
  split.
  - apply RE4_thr.
  - apply RE4_thr_none.
  - intros c'. unfold fupd. destruct (decide (c' = c)); [exact Hcons|].
    apply (inv_sess _ _ _ _ _ _ _ HI).
  - intros c' q. change (live h' (c',q) <-> is_Some (fupd bufsF c (init_chans (S n)) c' !! q)).
    rewrite spawn_heap_live by done. unfold fupd. destruct (decide (c' = c)) as [->|Hne].
    + by rewrite init_chans_dom.
    + apply (inv_live _ _ _ _ _ _ _ HI).
  - intros c' q p. rewrite spawn_hbuf by done. simpl. unfold fupd.
    destruct (decide (c' = c)) as [->|Hne].
    + rewrite init_chans_tbuf.
      assert (Δ (SBuf c q p) = ∅) as HE.
      { destruct (inv_buf _ _ _ _ _ _ _ HI c q p) as [(_ & _ & ?)|(buf & tb & Hb & _)]; [done|].
        unfold hbuf in Hb. by rewrite Hfresh in Hb. }
      rewrite HE. destruct (decide (q < S n ∧ p < S n)).
      * right. exists [], []. split_and!; [done|done|constructor].
      * by left.
    + apply (inv_buf _ _ _ _ _ _ _ HI).
  - apply RE4_own1.
  - apply RE4_own2.
  - apply RE4_disj.
  - exact Hg.
Qed.
End RE4_spawn_sec.

Lemma inv_step_spawn es h Δ σsF bufsF own ori i k n (f : fin n -> expr) (fv : fin n -> val) c :
  Inv es h Δ σsF bufsF own ori ->
  es !! i = Some (k (Spawn n f)) -> ctx k ->
  (∀ p, h !! (c,p) = None) -> (∀ p, f p = Val (fv p)) ->
  inv (<[i := k (Val (ChanV (c,0) id))]> es ++ init_threads c n fv)
      (gmap_unslice (init_chans (S n)) c ∪ h).
Proof.
  intros HI Hes Hk Hfresh Hf.
  pose proof (inv_thr _ _ _ _ _ _ _ HI _ _ Hes) as Ht.
  destruct (ctx_rtyped _ _ _ _ Hk Ht) as (Δ0 & Δf & t0 & HΔi & H0f & Ht0 & Hplug).
  destruct (spawn_inv _ _ _ _ Ht0) as (σs & fΔ & Hcons & Hdu & Hfp & Hc0).
  assert (i < length es) as Hi by (eapply lookup_lt_Some; eauto).
  specialize (Hc0 c).
  assert (∀ p, rtyped (fΔ p) ∅ (Val (fv p)) (FunT (ChanT (σs (FS p))) UnitT)) as Hfv.
  { intros p. rewrite <- Hf. apply Hfp. }
  exact (RE4_main es h Δ σsF bufsF own ori i k n c Δ0 Δf σs fΔ fv t0
    HI Hi Hfresh HΔi H0f Hdu Hcons Hplug Hc0 Hfv).
Qed.

Lemma inv_step es h es' h' : inv es h -> step es h es' h' -> inv es' h'.
Proof.
  intros (Δ & σsF & bufsF & own & ori & HI) [i Hst].
  inversion Hst as [e e' h0 h0' i0 ts es0 Hctx Hlook]; subst.
  inversion Hctx as [k e0 h1 e0' h1' ts1 Hk Hhead]; subst.
  inversion Hhead; subst.
  - rewrite app_nil_r. eapply inv_step_pure; eauto.
  - rewrite app_nil_r. eapply inv_step_send; eauto.
  - rewrite app_nil_r. eapply inv_step_recv; eauto.
  - rewrite app_nil_r. eapply inv_step_close; eauto.
  - eapply inv_step_spawn; eauto.
Qed.
(* END RE4 *)
(* ===================================================================== *)
(* REGION RF: the main theorem                                            *)
(* ===================================================================== *)
(* BEGIN RF *)
Lemma RF_reach_not_in es h s (D : deadlock es h s) y :
  reachable es h y -> y ∈ s -> False.
Proof.
  induction 1 as [i Hc | i c Hr IH Hb | c x Hrefs Hr IH]; intros Hin.
  - exact (dl_threadb _ _ _ D i Hin Hc).
  - apply IH. exact (dl_threadw _ _ _ D i c Hin Hb).
  - apply IH. exact (dl_chan _ _ _ D c x Hin Hrefs).
Qed.

Lemma fully_reachable_deadlock_free es h : fully_reachable es h -> deadlock_free es h.
Proof.
  intros Hfr s D.
  destruct (set_choose_L s (dl_nonempty _ _ _ D)) as [x Hx].
  exact (RF_reach_not_in es h s D x (Hfr x (dl_active _ _ _ D x Hx)) Hx).
Qed.

Lemma inv_steps es h es' h' : inv es h -> steps es h es' h' -> inv es' h'.
Proof.
  intros Hi Hs. induction Hs as [e1 e2 e3 s1 s2 s3 Hst Hs IH | e1 s1]; [|done].
  apply IH. exact (inv_step _ _ _ _ Hi Hst).
Qed.

Theorem deadlock_freedom_and_full_reachability e es h :
  typed ∅ e UnitT -> steps [e] ∅ es h ->
  deadlock_free es h ∧ fully_reachable es h.
Proof.
  intros Ht Hs.
  pose proof (inv_steps _ _ _ _ (inv_init e Ht) Hs) as Hi.
  pose proof (inv_fully_reachable _ _ Hi) as Hfr.
  exact (conj (fully_reachable_deadlock_free _ _ Hfr) Hfr).
Qed.
(* END RF *)

