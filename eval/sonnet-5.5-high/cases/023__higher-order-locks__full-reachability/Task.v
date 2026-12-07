From cgraphs.locks.lambdalock Require Import definitions.
From stdpp Require Import gmap.

(* ======== Defs ======== *)


Ltac ss := (repeat match goal with H : _ ≠ ∅ |- _ => clear H | H : _ = ∅ |- _ => clear H end); set_solver.

Definition cnt (S : gset nat) (E : list (nat*nat)) : nat :=
  length (filter (λ e, e.1 ∈ S ∧ e.2 ∈ S) E).

Definition sparse (E : list (nat*nat)) : Prop :=
  ∀ S : gset nat, S ≠ ∅ → cnt S E < size S.

Lemma cnt_app S E1 E2 : cnt S (E1 ++ E2) = cnt S E1 + cnt S E2.
Proof. unfold cnt. rewrite filter_app, length_app. done. Qed.

Lemma cnt_perm S E1 E2 : E1 ≡ₚ E2 → cnt S E1 = cnt S E2.
Proof. intros H. unfold cnt. by rewrite H. Qed.

Lemma cnt_cons S e E : cnt S (e :: E) = (if decide (e.1 ∈ S ∧ e.2 ∈ S) then 1 else 0) + cnt S E.
Proof.
  unfold cnt. rewrite filter_cons. case_decide; simpl; lia.
Qed.

Lemma cnt_submseteq S E1 E2 : E1 ⊆+ E2 → cnt S E1 ≤ cnt S E2.
Proof.
  intros [k Hk]%submseteq_Permutation. rewrite (cnt_perm _ _ _ Hk), cnt_app. lia.
Qed.

Lemma cnt_mono S S' E : S ⊆ S' → cnt S E ≤ cnt S' E.
Proof.
  intros H. induction E as [|e E IH]; [done|].
  rewrite !(cnt_cons _ e). repeat case_decide; simpl; try lia; ss.
Qed.

Lemma sparse_perm E1 E2 : E1 ≡ₚ E2 → sparse E1 → sparse E2.
Proof. intros H Hs S HS. rewrite <-(cnt_perm _ _ _ H). by apply Hs. Qed.

Lemma sparse_submseteq E1 E2 : E1 ⊆+ E2 → sparse E2 → sparse E1.
Proof.
  intros H Hs S HS. pose proof (cnt_submseteq S _ _ H). pose proof (Hs S HS). lia.
Qed.

Lemma cnt_nin S q E :
  (∀ e, e ∈ E → e.1 ≠ q ∧ e.2 ≠ q) → cnt (S ∖ {[q]}) E = cnt S E.
Proof.
  intros H. induction E as [|e E IH]; [done|].
  rewrite !(cnt_cons _ e). 
  assert (Hq : e.1 ≠ q ∧ e.2 ≠ q) by (apply H; left).
  rewrite IH; [|intros; apply H; by right].
  repeat case_decide; simpl; try lia; ss.
Qed.

Lemma cnt_empty E : cnt ∅ E = 0.
Proof. induction E as [|e E IH]; [done|]. rewrite cnt_cons, IH. case_decide; ss. Qed.

Lemma set_diff_single_empty (S : gset nat) q : q ∈ S → S ∖ {[q]} = ∅ → S = {[q]}.
Proof.
  intros Hq H1. rewrite elem_of_equiv_empty_L in H1.
  apply set_eq. intros x. rewrite elem_of_singleton. split.
  - intros Hx. destruct (decide (x = q)) as [->|Hne]; [done|]. exfalso. apply (H1 x). ss.
  - intros ->. done.
Qed.

Lemma cnt_strict S S2 e R :
  S ⊆ S2 → e ∈ R → (e.1 ∈ S2 ∧ e.2 ∈ S2) → ¬ (e.1 ∈ S ∧ e.2 ∈ S) → cnt S R < cnt S2 R.
Proof.
  intros Hsub. induction R as [|e' R IH]; [intros Hn; inversion Hn|].
  intros Hin H2 H1. rewrite !(cnt_cons _ e').
  apply elem_of_cons in Hin as [->|Hin].
  - repeat case_decide; simpl; try lia; try tauto.
    pose proof (cnt_mono S S2 R Hsub). lia.
  - pose proof (IH Hin H2 H1). repeat case_decide; simpl; try lia; ss.
Qed.
Lemma sparse_leaf E p q :
  sparse E → p ≠ q → (∀ e, e ∈ E → e.1 ≠ q ∧ e.2 ≠ q) → sparse ((p,q) :: E).
Proof.
  intros Hs Hpq Hq S HS. rewrite cnt_cons. simpl.
  destruct (decide (q ∈ S)) as [Hin|Hnin].
  - destruct (decide (S ∖ {[q]} = ∅)) as [He|Hne].
    + rewrite <-(cnt_nin S q E Hq), He, cnt_empty.
      rewrite (set_diff_single_empty S q Hin He).
      rewrite size_singleton. case_decide; [ss|]. lia.
    + pose proof (Hs _ Hne) as H1. rewrite cnt_nin in H1; [|done].
      assert (size (S ∖ {[q]}) < size S).
      { apply subset_size. ss. }
      case_decide; lia.
  - case_decide; [ss|]. simpl. by apply Hs.
Qed.

Lemma sparse_leaf' E p q :
  sparse E → p ≠ q → (∀ e, e ∈ E → e.1 ≠ q ∧ e.2 ≠ q) → sparse ((q,p) :: E).
Proof.
  intros Hs Hpq Hq S HS. rewrite cnt_cons. simpl.
  destruct (decide (q ∈ S)) as [Hin|Hnin].
  - destruct (decide (S ∖ {[q]} = ∅)) as [He|Hne].
    + rewrite <-(cnt_nin S q E Hq), He, cnt_empty.
      rewrite (set_diff_single_empty S q Hin He).
      rewrite size_singleton. case_decide; [ss|]. lia.
    + pose proof (Hs _ Hne) as H1. rewrite cnt_nin in H1; [|done].
      assert (size (S ∖ {[q]}) < size S).
      { apply subset_size. ss. }
      case_decide; lia.
  - case_decide; [ss|]. simpl. by apply Hs.
Qed.

Definition bundle (p : nat) (A : list nat) : list (nat*nat) := (pair p) <$> A.

Lemma cnt_bundle S p A :
  cnt S (bundle p A) = if decide (p ∈ S) then length (filter (λ a, a ∈ S) A) else 0.
Proof.
  unfold bundle. induction A as [|a A IH].
  - rewrite fmap_nil. unfold cnt. simpl. case_decide; done.
  - rewrite fmap_cons, cnt_cons, IH, filter_cons. simpl.
    repeat (case_decide; simpl); try lia; ss.
Qed.

Lemma bundle_mono (S S' : gset nat) (A : list nat) : S ⊆ S' →
  length (filter (λ a, a ∈ S) A) ≤ length (filter (λ a, a ∈ S') A).
Proof.
  intros H. induction A as [|a A IH]; [done|].
  rewrite !filter_cons. repeat case_decide; simpl; try lia; ss.
Qed.

Lemma sparse_move p q A R :
  sparse (bundle p A ++ R) → ((p,q) ∈ R ∨ (q,p) ∈ R) → sparse (bundle q A ++ R).
Proof.
  intros Hs Hadj S HS. rewrite cnt_app, cnt_bundle.
  destruct (decide (q ∈ S)) as [Hq|Hq].
  - destruct (decide (p ∈ S)) as [Hp|Hp].
    + pose proof (Hs S HS) as H. rewrite cnt_app, cnt_bundle in H.
      rewrite decide_True in H by done. lia.
    + remember (S ∪ {[p]}) as S2 eqn:HS2e.
      assert (HS2 : S2 ≠ ∅) by ss.
      pose proof (Hs S2 HS2) as H. rewrite cnt_app, cnt_bundle in H.
      assert (Hsz : size S2 = size S + 1).
      { rewrite HS2e, size_union_alt.
        assert ({[p]} ∖ S = ({[p]} : gset nat)) as -> by ss.
        rewrite size_singleton. lia. }
      rewrite decide_True in H by ss.
      pose proof (bundle_mono S S2 A ltac:(ss)) as H3.
      assert (cnt S R < cnt S2 R) as H4.
      { destruct Hadj as [Hadj|Hadj].
        - apply (cnt_strict S S2 (p,q) R); [ss|done|ss|ss].
        - apply (cnt_strict S S2 (q,p) R); [ss|done|ss|ss]. }
      lia.
  - pose proof (Hs S HS) as H. rewrite cnt_app in H. lia.
Qed.

(** ---------------------------------------------------------------- *)
(** Decidability of ownership/state *)
Global Instance lockownership_eq_dec : EqDecision lockownership.
Proof. solve_decision. Defined.
Global Instance lockstate_eq_dec : EqDecision lockstate.
Proof. solve_decision. Defined.

(** Types of references held by objects *)
Inductive rty := RBar (t1 t2 : type) | RLock (c : lockcap) (t : type).
Definition rctx := list (nat * rty).

(** Runtime typing: like [typed] but with values (that may contain references)
    and an additional context [Δ] listing the (linear) references that occur. *)
Inductive rtyped : rctx -> env -> expr -> type -> Prop :=
  | RVal Δ Γ v t :
    env_unr Γ -> vtyped Δ v t -> rtyped Δ Γ (Val v) t
  | RVar Γ x t :
    env_var Γ x t -> rtyped [] Γ (Var x) t
  | RFun Δ Γ Γ' x e t1 t2 l :
    env_bind Γ' x t1 Γ ->
    (l = Unr -> env_unr Γ ∧ Δ = []) ->
    rtyped Δ Γ' e t2 ->
    rtyped Δ Γ (Fun x e) (FunT l t1 t2)
  | RApp Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t1 t2 l :
    Δ ≡ₚ Δ1 ++ Δ2 ->
    env_split Γ Γ1 Γ2 ->
    rtyped Δ1 Γ1 e1 (FunT l t1 t2) ->
    rtyped Δ2 Γ2 e2 t1 ->
    rtyped Δ Γ (App e1 e2) t2
  | RUnit Γ :
    env_unr Γ -> rtyped [] Γ Unit UnitT
  | RPair Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t1 t2 :
    Δ ≡ₚ Δ1 ++ Δ2 ->
    env_split Γ Γ1 Γ2 ->
    rtyped Δ1 Γ1 e1 t1 ->
    rtyped Δ2 Γ2 e2 t2 ->
    rtyped Δ Γ (Pair e1 e2) (PairT t1 t2)
  | RLetPair Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t1 t2 t :
    Δ ≡ₚ Δ1 ++ Δ2 ->
    env_split Γ Γ1 Γ2 ->
    rtyped Δ1 Γ1 e1 (PairT t1 t2) ->
    rtyped Δ2 Γ2 e2 (FunT Lin t1 (FunT Lin t2 t)) ->
    rtyped Δ Γ (LetPair e1 e2) t
  | RSum Δ Γ n (ts : fin n -> type) i e :
    rtyped Δ Γ e (ts i) ->
    rtyped Δ Γ (Sum i e) (SumT n ts)
  | RMatchSum Δ Δ1 Δ2 Γ Γ1 Γ2 n t (ts : fin n -> type) es e :
    Δ ≡ₚ Δ1 ++ Δ2 ->
    env_split Γ Γ1 Γ2 ->
    (n = 0 -> env_unr Γ2 ∧ Δ2 = []) ->
    rtyped Δ1 Γ1 e (SumT n ts) ->
    (∀ i, rtyped Δ2 Γ2 (es i) (FunT Lin (ts i) t)) ->
    rtyped Δ Γ (MatchSum n e es) t
  | RFork Δ Γ e t1 t2 :
    rtyped Δ Γ e (FunT Lin (FunT Lin t2 t1) UnitT) ->
    rtyped Δ Γ (ForkBarrier e) (FunT Lin t1 t2)
  | RNewLock Δ Γ e t :
    rtyped Δ Γ e t ->
    rtyped Δ Γ (NewLock e) (LockT (Owner,Closed) t)
  | RForkLock Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t l1 l2 l3 :
    Δ ≡ₚ Δ1 ++ Δ2 ->
    env_split Γ Γ1 Γ2 ->
    lockcap_split l1 l2 l3 ->
    rtyped Δ1 Γ1 e1 (LockT l1 t) ->
    rtyped Δ2 Γ2 e2 (FunT Lin (LockT l2 t) UnitT) ->
    rtyped Δ Γ (ForkLock e1 e2) (LockT l3 t)
  | RAcquire Δ Γ e t lo :
    rtyped Δ Γ e (LockT (lo,Closed) t) ->
    rtyped Δ Γ (Acquire e) (PairT (LockT (lo,Opened) t) t)
  | RRelease Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t lo :
    Δ ≡ₚ Δ1 ++ Δ2 ->
    env_split Γ Γ1 Γ2 ->
    rtyped Δ1 Γ1 e1 (LockT (lo,Opened) t) ->
    rtyped Δ2 Γ2 e2 t ->
    rtyped Δ Γ (Release e1 e2) (LockT (lo,Closed) t)
  | RWait Δ Γ e t :
    rtyped Δ Γ e (LockT (Owner,Closed) t) ->
    rtyped Δ Γ (Wait e) t
  | RDrop Δ Γ e t :
    rtyped Δ Γ e (LockT (Client,Closed) t) ->
    rtyped Δ Γ (Drop e) UnitT

with vtyped : rctx -> val -> type -> Prop :=
  | VUnit : vtyped [] UnitV UnitT
  | VPair Δ Δ1 Δ2 v1 v2 t1 t2 :
    Δ ≡ₚ Δ1 ++ Δ2 ->
    vtyped Δ1 v1 t1 -> vtyped Δ2 v2 t2 ->
    vtyped Δ (PairV v1 v2) (PairT t1 t2)
  | VSum Δ n (ts : fin n -> type) (i : fin n) v :
    vtyped Δ v (ts i) ->
    vtyped Δ (SumV i v) (SumT n ts)
  | VFun Δ x e l t1 t2 :
    rtyped Δ {[ x := t1 ]} e t2 ->
    (l = Unr -> Δ = []) ->
    vtyped Δ (FunV x e) (FunT l t1 t2)
  | VBar n t1 t2 :
    vtyped [(n, RBar t1 t2)] (BarrierV n) (FunT Lin t1 t2)
  | VLock n c t :
    vtyped [(n, RLock c t)] (LockV n) (LockT c t).

(** ---------------------------------------------------------------- *)
(** Global reference accounting *)

(** An instance [(h, (n, r))]: object [h] holds a reference to [n] of type [r]. *)
Definition inst := (nat * (nat * rty))%type.

Definition insts (h : nat) (Δ : rctx) : list inst := (pair h) <$> Δ.

Definition all_insts (D : gmap nat rctx) : list inst :=
  concat ((λ p : nat * rctx, insts p.1 p.2) <$> map_to_list D).

Definition all_ctx (D : gmap nat rctx) : rctx := snd <$> all_insts D.

Definition edges (D : gmap nat rctx) : list (nat * nat) :=
  (λ x : inst, (x.1, x.2.1)) <$> all_insts D.

(** all references to [n] occurring in the multiset [M] *)
Definition refs_in (n : nat) (M : rctx) : list rty :=
  snd <$> filter (λ p : nat * rty, p.1 = n) M.

Definition lock_ok (rc : nat) (o : option val) (Δ : rctx) (rs : list rty) : Prop :=
  ∃ (t : type) (cs : list lockcap),
    rs ≡ₚ (λ c, RLock c t) <$> cs ∧
    length (filter (λ c : lockcap, c.1 = Owner) cs) = 1 ∧
    length (filter (λ c : lockcap, c.1 = Client) cs) = rc ∧
    length (filter (λ c : lockcap, c.2 = Opened) cs) =
      (match o with None => 1 | Some _ => 0 end) ∧
    match o with None => Δ = [] | Some v => vtyped Δ v t end.

Definition obj_ok (o : obj) (Δ : rctx) (rs : list rty) : Prop :=
  match o with
  | Thread e => rtyped Δ ∅ e UnitT ∧ rs = []
  | Barrier => Δ = [] ∧ ∃ t1 t2, rs ≡ₚ [RBar t1 t2; RBar t2 t1]
  | Lock rc o => lock_ok rc o Δ rs
  end.

Definition Inv (ρ : cfg) (D : gmap nat rctx) : Prop :=
  (∀ h, is_Some (ρ !! h) ↔ is_Some (D !! h)) ∧
  (∀ h o Δ, ρ !! h = Some o → D !! h = Some Δ →
     obj_ok o Δ (refs_in h (all_ctx D))) ∧
  (∀ h, ρ !! h = None → refs_in h (all_ctx D) = []) ∧
  sparse (edges D).

Scheme rtyped_ind2 := Induction for rtyped Sort Prop
  with vtyped_ind2 := Induction for vtyped Sort Prop.
Combined Scheme rtyped_mutind from rtyped_ind2, vtyped_ind2.

(* ======== A1 ======== *)

(** ---- A1: basic facts about runtime typing ---- *)

Lemma env_split_empty : env_split ∅ ∅ ∅.
Proof.
  split.
  - symmetry. apply (left_id_L ∅ (∪)).
  - intros i t1 t2 H. exfalso. assert (E : (∅ : gmap String.string type) !! i = None) by apply lookup_empty. unfold env in H. congruence.
Qed.

(** helper: membership in big_union / fin_union *)
Lemma a1_big_union_elem (X : gset (gset nat)) (x : nat) :
  x ∈ big_union X ↔ ∃ Y, Y ∈ X ∧ x ∈ Y.
Proof.
  unfold big_union.
  revert x.
  apply (set_fold_ind_L (fun (r : gset nat) (X : gset (gset nat)) =>
    ∀ x, x ∈ r ↔ ∃ Y, Y ∈ X ∧ x ∈ Y) (∪) ∅).
  - intros x. split.
    + intros H. ss.
    + intros [Y [HY _]]. ss.
  - intros Y X' r Hn IH x.
    rewrite elem_of_union, IH. split.
    + intros [H|[Y' [H1 H2]]].
      * exists Y. split; ss.
      * exists Y'. split; ss.
    + intros [Y' [H1 H2]]. apply elem_of_union in H1 as [H1|H1].
      * left. apply elem_of_singleton in H1. by subst.
      * right. by exists Y'.
Qed.

Lemma a1_fin_union_elem m (f : fin m → gset nat) (x : nat) :
  x ∈ fin_union m f ↔ ∃ i : fin m, x ∈ f i.
Proof.
  unfold fin_union, fin_gset. rewrite a1_big_union_elem. split.
  - intros [Y [HY Hx]]. apply elem_of_list_to_set in HY.
    unfold fin_list in HY. apply elem_of_vlookup in HY as [i Hi].
    rewrite lookup_fun_to_vec in Hi. subst. by exists i.
  - intros [i Hi]. exists (f i). split; [|done].
    apply elem_of_list_to_set. unfold fin_list. apply elem_of_vlookup.
    exists i. by rewrite lookup_fun_to_vec.
Qed.

Lemma a1_perm_in (Δ Δ1 Δ2 : rctx) n :
  Δ ≡ₚ Δ1 ++ Δ2 → n ∈ (fst <$> Δ) ↔ n ∈ (fst <$> Δ1) ∨ n ∈ (fst <$> Δ2).
Proof.
  intros H. rewrite H, fmap_app, elem_of_app. done.
Qed.

Lemma a1_perm_nil (Δ : rctx) : Δ ≡ₚ [] → Δ = [].
Proof. intros H. by apply Permutation_nil_r in H. Qed.

Lemma a1_perm_nil_app (Δ Δ1 Δ2 : rctx) :
  Δ ≡ₚ Δ1 ++ Δ2 → Δ1 = [] → Δ2 = [] → Δ = [].
Proof. intros H -> ->. by apply a1_perm_nil. Qed.

Lemma a1_rtyped_vtyped_perm :
  (∀ Δ Γ e t, rtyped Δ Γ e t → ∀ Δ', Δ ≡ₚ Δ' → rtyped Δ' Γ e t) ∧
  (∀ Δ v t, vtyped Δ v t → ∀ Δ', Δ ≡ₚ Δ' → vtyped Δ' v t).
Proof.
  apply rtyped_mutind.
  - intros Δ Γ v t Hu Hv IH Δ' Hp. eapply RVal; eauto.
  - intros Γ x t Hv Δ' Hp. assert (Δ' = []) as -> by (symmetry in Hp; by apply a1_perm_nil in Hp). apply RVar; done.
  - intros Δ Γ Γ' x e t1 t2 l Hb Hl r IH Δ' Hp. eapply RFun; eauto.
    intros ->. destruct (Hl Logic.eq_refl) as [H1 H2]. split; [done|].
    subst. symmetry in Hp. by apply a1_perm_nil in Hp.
  - intros Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t1 t2 l Hp Hs r1 IH1 r2 IH2 Δ' Hp'. eapply RApp; [|eauto|eauto|eauto]. by rewrite <-Hp'.
  - intros Γ Hu Δ' Hp. assert (Δ' = []) as -> by (symmetry in Hp; by apply a1_perm_nil in Hp). apply RUnit; done.
  - intros Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t1 t2 Hp Hs r1 IH1 r2 IH2 Δ' Hp'. eapply RPair; [|eauto|eauto|eauto]. by rewrite <-Hp'.
  - intros Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t1 t2 t Hp Hs r1 IH1 r2 IH2 Δ' Hp'. eapply RLetPair; [|eauto|eauto|eauto]. by rewrite <-Hp'.
  - intros Δ Γ n ts i e r IH Δ' Hp. eapply RSum; eauto.
  - intros Δ Δ1 Δ2 Γ Γ1 Γ2 n t ts es e Hp Hs Hn r IH r2 IH2 Δ' Hp'.
    eapply RMatchSum with (Δ1 := Δ1) (Δ2 := Δ2); [| exact Hs | exact Hn | eapply IH; done | intros i; eapply IH2; done].
    by rewrite <-Hp'.
  - intros Δ Γ e t1 t2 r IH Δ' Hp. eapply RFork; eauto.
  - intros Δ Γ e t r IH Δ' Hp. eapply RNewLock; eauto.
  - intros Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t l1 l2 l3 Hp Hs Hl r1 IH1 r2 IH2 Δ' Hp'. eapply RForkLock; [|eauto|eauto|eauto|eauto]. by rewrite <-Hp'.
  - intros Δ Γ e t lo r IH Δ' Hp. eapply RAcquire; eauto.
  - intros Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t lo Hp Hs r1 IH1 r2 IH2 Δ' Hp'. eapply RRelease; [|eauto|eauto|eauto]. by rewrite <-Hp'.
  - intros Δ Γ e t r IH Δ' Hp. eapply RWait; eauto.
  - intros Δ Γ e t r IH Δ' Hp. eapply RDrop; eauto.
  - intros Δ' Hp. assert (Δ' = []) as -> by (symmetry in Hp; by apply a1_perm_nil in Hp). apply VUnit.
  - intros Δ Δ1 Δ2 v1 v2 t1 t2 Hp v1' IH1 v2' IH2 Δ' Hp'. eapply VPair; [|eauto|eauto]. by rewrite <-Hp'.
  - intros Δ n ts i v r IH Δ' Hp. eapply VSum; eauto.
  - intros Δ x e l t1 t2 r IH Hl Δ' Hp. eapply VFun; eauto. intros Hl'. pose proof (Hl Hl') as ->. symmetry in Hp. by apply a1_perm_nil in Hp.
  - intros n t1 t2 Δ' Hp. apply Permutation_length_1_inv in Hp as ->. apply VBar.
  - intros n c t Δ' Hp. apply Permutation_length_1_inv in Hp as ->. apply VLock.
Qed.

Lemma rtyped_perm Δ Δ' Γ e t : rtyped Δ Γ e t → Δ ≡ₚ Δ' → rtyped Δ' Γ e t.
Proof. intros H1 H2. exact (proj1 a1_rtyped_vtyped_perm _ _ _ _ H1 _ H2). Qed.

Lemma vtyped_perm Δ Δ' v t : vtyped Δ v t → Δ ≡ₚ Δ' → vtyped Δ' v t.
Proof. intros H1 H2. exact (proj2 a1_rtyped_vtyped_perm _ _ _ H1 _ H2). Qed.

Lemma typed_rtyped Γ e t : typed Γ e t → rtyped [] Γ e t.
Proof.
  intros H. induction H.
  - by apply RVar.
  - eapply RFun; [done| |done]. intros ->. split; auto.
  - eapply RApp; [|eauto|eauto|eauto]. done.
  - by apply RUnit.
  - eapply RPair; [|eauto|eauto|eauto]. done.
  - eapply RLetPair; [|eauto|eauto|eauto]. done.
  - by apply RSum.
  - eapply RMatchSum; [|eauto| |eauto|eauto]; [done|]. intros Hn. split; auto.
  - by apply RFork.
  - by apply RNewLock.
  - eapply RForkLock; [|eauto|eauto|eauto|eauto]. done.
  - by apply RAcquire.
  - eapply RRelease; [|eauto|eauto|eauto]. done.
  - by apply RWait.
  - eapply RDrop; eauto.
Qed.

Lemma unr_vtyped_nil Δ v t : unr t → vtyped Δ v t → Δ = [].
Proof.
  intros Hu Hv. revert Hu. induction Hv; intros Hu.
  - done.
  - inversion Hu; subst.
    apply (a1_perm_nil_app Δ Δ1 Δ2); auto.
  - inversion Hu; subst.
    apply Eqdep_dec.inj_pair2_eq_dec in H1; [|apply Nat.eq_dec]. subst. apply IHHv. apply H0.
  - inversion Hu; subst. by apply H0.
  - inversion Hu.
  - inversion Hu.
Qed.

(** references occurring in an expression are exactly the targets in [Δ] *)
Lemma a1_refs_mut :
  (∀ Δ Γ e t, rtyped Δ Γ e t → ∀ n, n ∈ expr_refs e ↔ n ∈ (fst <$> Δ)) ∧
  (∀ Δ v t, vtyped Δ v t → ∀ n, n ∈ val_refs v ↔ n ∈ (fst <$> Δ)).
Proof.
  apply rtyped_mutind.
  - intros Δ Γ v t Hu Hv IH n. simpl. apply IH.
  - intros Γ x t Hv n. simpl. set_solver.
  - intros Δ Γ Γ' x e t1 t2 l Hb Hl r IH n. simpl. apply IH.
  - intros Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t1 t2 l Hp Hs r1 IH1 r2 IH2 n. simpl.
    rewrite (a1_perm_in _ _ _ _ Hp), elem_of_union, IH1, IH2. done.
  - intros Γ Hu n. simpl. set_solver.
  - intros Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t1 t2 Hp Hs r1 IH1 r2 IH2 n. simpl.
    rewrite (a1_perm_in _ _ _ _ Hp), elem_of_union, IH1, IH2. done.
  - intros Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t1 t2 t Hp Hs r1 IH1 r2 IH2 n. simpl.
    rewrite (a1_perm_in _ _ _ _ Hp), elem_of_union, IH1, IH2. done.
  - intros Δ Γ n ts i e r IH n'. simpl. apply IH.
  - intros Δ Δ1 Δ2 Γ Γ1 Γ2 n t ts es e Hp Hs Hn r IH r2 IH2 n'. simpl.
    rewrite (a1_perm_in _ _ _ _ Hp), elem_of_union, IH.
    apply or_iff_compat_l.
    rewrite a1_fin_union_elem. split.
    + intros [i Hi]. unfold compose in Hi. by apply (IH2 i n').
    + intros H2. destruct n.
      * destruct (Hn Logic.eq_refl) as [_ ->]. simpl in H2. set_solver.
      * exists 0%fin. unfold compose. by apply (IH2 0%fin n').
  - intros Δ Γ e t1 t2 r IH n. simpl. apply IH.
  - intros Δ Γ e t r IH n. simpl. apply IH.
  - intros Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t l1 l2 l3 Hp Hs Hl r1 IH1 r2 IH2 n. simpl.
    rewrite (a1_perm_in _ _ _ _ Hp), elem_of_union, IH1, IH2. done.
  - intros Δ Γ e t lo r IH n. simpl. apply IH.
  - intros Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t lo Hp Hs r1 IH1 r2 IH2 n. simpl.
    rewrite (a1_perm_in _ _ _ _ Hp), elem_of_union, IH1, IH2. done.
  - intros Δ Γ e t r IH n. simpl. apply IH.
  - intros Δ Γ e t r IH n. simpl. apply IH.
  - intros n. simpl. set_solver.
  - intros Δ Δ1 Δ2 v1 v2 t1 t2 Hp v1' IH1 v2' IH2 n. simpl.
    rewrite (a1_perm_in _ _ _ _ Hp), elem_of_union, IH1, IH2. done.
  - intros Δ n ts i v r IH n'. simpl. apply IH.
  - intros Δ x e l t1 t2 r IH Hl n. simpl. apply IH.
  - intros n t1 t2 n'. simpl. set_solver.
  - intros n c t n'. simpl. set_solver.
Qed.

Lemma rtyped_refs Δ Γ e t : rtyped Δ Γ e t → ∀ n, n ∈ expr_refs e ↔ n ∈ (fst <$> Δ).
Proof. intros H. exact (proj1 a1_refs_mut _ _ _ _ H). Qed.

Lemma vtyped_refs Δ v t : vtyped Δ v t → ∀ n, n ∈ val_refs v ↔ n ∈ (fst <$> Δ).
Proof. intros H. exact (proj2 a1_refs_mut _ _ _ H). Qed.

(** inversion for values *)
Lemma rtyped_val_inv Δ Γ v t : rtyped Δ Γ (Val v) t → env_unr Γ ∧ vtyped Δ v t.
Proof. intros H. inversion H; subst. done. Qed.

Lemma vtyped_unit_inv Δ t : vtyped Δ UnitV t → Δ = [] ∧ t = UnitT.
Proof. intros H. inversion H; subst. done. Qed.

Module A2mod.
From Stdlib Require Import Strings.String.

Lemma a2_delete_split (Γ Γ1 Γ2 : env) x :
  env_split Γ Γ1 Γ2 → env_split (delete x Γ) (delete x Γ1) (delete x Γ2).
Proof.
  intros [-> Hd]. split.
  - apply delete_union.
  - intros i t1 t2 H1 H2.
    apply lookup_delete_Some in H1 as [? H1].
    apply lookup_delete_Some in H2 as [? H2]. eauto.
Qed.

Lemma a2_split_lookup (Γ Γ1 Γ2 : env) x s :
  env_split Γ Γ1 Γ2 → Γ !! x = Some s →
  (Γ1 !! x = Some s ∧ Γ2 !! x = None) ∨ (Γ1 !! x = None ∧ Γ2 !! x = Some s)
  ∨ (Γ1 !! x = Some s ∧ Γ2 !! x = Some s ∧ unr s).
Proof.
  intros [-> Hd] H. apply lookup_union_Some_raw in H as [H|[H1 H2]].
  - destruct (Γ2 !! x) as [s2|] eqn:E.
    + destruct (Hd _ _ _ H E) as [-> ?]. right; right. done.
    + left. done.
  - right; left. done.
Qed.

Lemma a2_split_none (Γ Γ1 Γ2 : env) x :
  env_split Γ Γ1 Γ2 → Γ !! x = None → Γ1 !! x = None ∧ Γ2 !! x = None.
Proof.
  intros [-> Hd] H. by apply lookup_union_None in H.
Qed.

Lemma a2_unr_nil Δa a s : vtyped Δa a s → unr s → Δa = [].
Proof. intros H1 H2. by eapply unr_vtyped_nil. Qed.

Lemma a2_bin Γ Γ1 Γ2 Δ Δ1 Δ2 Δa a x s (P1 P2 : rctx -> env -> Prop) :
  vtyped Δa a s → env_split Γ Γ1 Γ2 → Δ ≡ₚ Δ1 ++ Δ2 → Γ !! x = Some s →
  (Γ1 !! x = Some s → P1 (Δ1 ++ Δa) (delete x Γ1)) → (Γ1 !! x = None → P1 Δ1 Γ1) →
  (Γ2 !! x = Some s → P2 (Δ2 ++ Δa) (delete x Γ2)) → (Γ2 !! x = None → P2 Δ2 Γ2) →
  ∃ Δ1' Δ2', Δ ++ Δa ≡ₚ Δ1' ++ Δ2' ∧
    env_split (delete x Γ) (delete x Γ1) (delete x Γ2) ∧
    P1 Δ1' (delete x Γ1) ∧ P2 Δ2' (delete x Γ2) ∧
    (env_unr Γ2 → Δ2 = [] → Δ2' = []).
Proof.
  intros Hv Hsp HΔ Hx H1A H1B H2A H2B.
  pose proof (a2_delete_split _ _ _ x Hsp) as Hsp'.
  destruct (a2_split_lookup _ _ _ _ _ Hsp Hx) as [[E1 E2]|[[E1 E2]|(E1 & E2 & Hu)]].
  - exists (Δ1 ++ Δa), Δ2. assert (delete x Γ2 = Γ2) as E by (apply delete_id; done). rewrite E in Hsp' |- *.
    refine (conj _ (conj Hsp' (conj _ (conj _ _)))).
    + rewrite HΔ, <-!app_assoc. apply Permutation_app_head. apply Permutation_app_comm.
    + by apply H1A.
    + by apply H2B.
    + done.
  - exists Δ1, (Δ2 ++ Δa). assert (delete x Γ1 = Γ1) as E by (apply delete_id; done). rewrite E in Hsp' |- *.
    refine (conj _ (conj Hsp' (conj _ (conj _ _)))).
    + rewrite HΔ, <-app_assoc. done.
    + by apply H1B.
    + by apply H2A.
    + intros Hu H0. subst. simpl.
      eapply a2_unr_nil; [exact Hv|]. eapply Hu. exact E2.
  - pose proof (a2_unr_nil _ _ _ Hv Hu) as ->.
    exists (Δ1 ++ []), (Δ2 ++ []).
    refine (conj _ (conj Hsp' (conj _ (conj _ _)))).
    + rewrite HΔ, !app_nil_r. done.
    + by apply H1A.
    + by apply H2A.
    + intros _ ->. done.
Qed.



Lemma a2_delete_insert_eq (Γ : env) x t : delete x (<[x:=t]> Γ) = delete x Γ.
Proof. apply delete_insert_eq. Qed.
Lemma a2_delete_insert_ne (Γ : env) x y t : x ≠ y → delete x (<[y:=t]> Γ) = <[y:=t]> (delete x Γ).
Proof. apply delete_insert_ne. Qed.
Lemma a2_insert_delete_eq (Γ : env) x t : <[x:=t]> (delete x Γ) = <[x:=t]> Γ.
Proof. apply insert_delete_eq. Qed.
Lemma a2_lookup_insert_eq (Γ : env) x t : (<[x:=t]> Γ) !! x = Some t.
Proof. apply lookup_insert_eq. Qed.
Lemma a2_lookup_insert_ne (Γ : env) x y t : x ≠ y → (<[y:=t]> Γ) !! x = Γ !! x.
Proof. intros. apply lookup_insert_ne. congruence. Qed.
Lemma a2_lookup_delete_eq (Γ : env) x : (delete x Γ) !! x = None.
Proof. apply lookup_delete_eq. Qed.
Lemma a2_env_unr_delete (Γ : env) x : env_unr Γ → env_unr (delete x Γ).
Proof.
  intros Hu y t' Hy. apply lookup_delete_Some in Hy as [? Hy]. eauto.
Qed.

Lemma a2_subst_gen Δ Γ e t : rtyped Δ Γ e t →
  ∀ z a s Δa, vtyped Δa a s →
    (Γ !! z = Some s → rtyped (Δ ++ Δa) (delete z Γ) (subst z a e) t) ∧
    (Γ !! z = None → rtyped Δ Γ (subst z a e) t).
Proof.
  induction 1 as [Δ Γ v t Hu Hv0 | Γ y t Hvar | Δ Γ Γ' y e t1 t2 l Hb Hl Hty IH
    | Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t1 t2 l HΔ Hsp H1 IH1 H2 IH2
    | Γ Hu
    | Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t1 t2 HΔ Hsp H1 IH1 H2 IH2
    | Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t1 t2 t HΔ Hsp H1 IH1 H2 IH2
    | Δ Γ n ts i e H IH
    | Δ Δ1 Δ2 Γ Γ1 Γ2 n t ts es e HΔ Hsp Hn H1 IH1 H2 IH2
    | Δ Γ e t1 t2 H IH
    | Δ Γ e t H IH
    | Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t l1 l2 l3 HΔ Hsp Hl H1 IH1 H2 IH2
    | Δ Γ e t lo H IH
    | Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t lo HΔ Hsp H1 IH1 H2 IH2
    | Δ Γ e t H IH
    | Δ Γ e t H IH]; intros z a s Δa Hv.
  - (* RVal *)
    simpl. split.
    + intros Hx. assert (Δa = []) as -> by (eapply a2_unr_nil; [exact Hv|]; eauto).
      rewrite app_nil_r. constructor; [|done]. by apply a2_env_unr_delete.
    + intros _. by constructor.
  - (* RVar *)
    destruct Hvar as (Γ' & -> & Hu). simpl. case_decide as Hzy.
    + subst y. split.
      * intros Hz. rewrite a2_lookup_insert_eq in Hz. injection Hz as <-.
        rewrite a2_delete_insert_eq. simpl. constructor; [by apply a2_env_unr_delete|done].
      * intros Hz. rewrite a2_lookup_insert_eq in Hz. done.
    + split.
      * intros Hz. rewrite a2_lookup_insert_ne in Hz by done.
        assert (Δa = []) as -> by (eapply a2_unr_nil; [exact Hv|]; eauto).
        simpl. rewrite a2_delete_insert_ne by done. constructor.
        exists (delete z Γ'). split; [done|by apply a2_env_unr_delete].
      * intros Hz. constructor. exists Γ'. done.
  - (* RFun *)
    destruct Hb as [-> Hb']. simpl. case_decide as Hzy.
    + subst z. split.
      * intros Hz. assert (Δa = []) as -> by (eapply a2_unr_nil; [exact Hv|]; eapply Hb'; exact Hz).
        rewrite app_nil_r.
        refine (RFun Δ (delete y Γ) (<[y:=t1]> Γ) y e t1 t2 l _ _ Hty).
        -- split.
           ++ by rewrite a2_insert_delete_eq.
           ++ intros t' Ht. rewrite a2_lookup_delete_eq in Ht. done.
        -- intros Hl'. destruct (Hl Hl') as [Hu0 ->]. split; [|done]. by apply a2_env_unr_delete.
      * intros Hz. exact (RFun Δ Γ _ y e t1 t2 l (conj eq_refl Hb') Hl Hty).
    + split.
      * intros Hz. assert (Hz' : (<[y:=t1]> Γ) !! z = Some s) by (rewrite a2_lookup_insert_ne by done; exact Hz).
        pose proof ((proj1 (IH z a s Δa Hv)) Hz') as Hr. rewrite a2_delete_insert_ne in Hr by done.
        refine (RFun (Δ ++ Δa) (delete z Γ) _ y _ t1 t2 l _ _ Hr).
        -- split; [done|]. intros t' Ht. apply lookup_delete_Some in Ht as [? Ht]. eauto.
        -- intros Hl'. destruct (Hl Hl') as [Hu0 ->]. split; [by apply a2_env_unr_delete|].
           simpl. eapply a2_unr_nil; [exact Hv|]. eapply Hu0. exact Hz.
      * intros Hz. assert (Hz' : (<[y:=t1]> Γ) !! z = None) by (rewrite a2_lookup_insert_ne by done; exact Hz).
        pose proof ((proj2 (IH z a s Δa Hv)) Hz') as Hr.
        exact (RFun Δ Γ _ y _ t1 t2 l (conj eq_refl Hb') Hl Hr).
  - (* RApp *)
    destruct (IH1 z a s Δa Hv) as [A1 B1]. destruct (IH2 z a s Δa Hv) as [A2 B2]. simpl. split.
    + intros Hz.
      destruct (a2_bin Γ Γ1 Γ2 Δ Δ1 Δ2 Δa a z s (λ D G, rtyped D G (subst z a e1) (FunT l t1 t2))
        (λ D G, rtyped D G (subst z a e2) t1) Hv Hsp HΔ Hz A1 B1 A2 B2) as (D1 & D2 & Hp & Hsp' & P1 & P2 & _).
      exact (RApp _ _ _ _ _ _ _ _ _ _ _ Hp Hsp' P1 P2).
    + intros Hz. destruct (a2_split_none _ _ _ _ Hsp Hz) as [N1 N2].
      exact (RApp _ _ _ _ _ _ _ _ _ _ _ HΔ Hsp (B1 N1) (B2 N2)).
  - (* RUnit *)
    simpl. split.
    + intros Hz. assert (Δa = []) as -> by (eapply a2_unr_nil; [exact Hv|]; eauto).
      simpl. constructor. by apply a2_env_unr_delete.
    + intros _. by constructor.
  - (* RPair *)
    destruct (IH1 z a s Δa Hv) as [A1 B1]. destruct (IH2 z a s Δa Hv) as [A2 B2]. simpl. split.
    + intros Hz.
      destruct (a2_bin Γ Γ1 Γ2 Δ Δ1 Δ2 Δa a z s (λ D G, rtyped D G (subst z a e1) t1)
        (λ D G, rtyped D G (subst z a e2) t2) Hv Hsp HΔ Hz A1 B1 A2 B2) as (D1 & D2 & Hp & Hsp' & P1 & P2 & _).
      exact (RPair _ _ _ _ _ _ _ _ _ _ Hp Hsp' P1 P2).
    + intros Hz. destruct (a2_split_none _ _ _ _ Hsp Hz) as [N1 N2].
      exact (RPair _ _ _ _ _ _ _ _ _ _ HΔ Hsp (B1 N1) (B2 N2)).
  - (* RLetPair *)
    destruct (IH1 z a s Δa Hv) as [A1 B1]. destruct (IH2 z a s Δa Hv) as [A2 B2]. simpl. split.
    + intros Hz.
      destruct (a2_bin Γ Γ1 Γ2 Δ Δ1 Δ2 Δa a z s (λ D G, rtyped D G (subst z a e1) (PairT t1 t2))
        (λ D G, rtyped D G (subst z a e2) (FunT Lin t1 (FunT Lin t2 t))) Hv Hsp HΔ Hz A1 B1 A2 B2)
        as (D1 & D2 & Hp & Hsp' & P1 & P2 & _).
      exact (RLetPair _ _ _ _ _ _ _ _ _ _ _ Hp Hsp' P1 P2).
    + intros Hz. destruct (a2_split_none _ _ _ _ Hsp Hz) as [N1 N2].
      exact (RLetPair _ _ _ _ _ _ _ _ _ _ _ HΔ Hsp (B1 N1) (B2 N2)).
  - (* RSum *)
    destruct (IH z a s Δa Hv) as [A B]. simpl. split.
    + intros Hz. exact (RSum _ _ _ ts i _ (A Hz)).
    + intros Hz. exact (RSum _ _ _ ts i _ (B Hz)).
  - (* RMatchSum *)
    destruct (IH1 z a s Δa Hv) as [A1 B1]. simpl. split.
    + intros Hz.
      destruct (a2_bin Γ Γ1 Γ2 Δ Δ1 Δ2 Δa a z s (λ D G, rtyped D G (subst z a e) (SumT n ts))
        (λ D G, ∀ i, rtyped D G (subst z a (es i)) (FunT Lin (ts i) t)) Hv Hsp HΔ Hz A1 B1
        (λ Hz2 i, (proj1 (IH2 i z a s Δa Hv)) Hz2) (λ Hz2 i, (proj2 (IH2 i z a s Δa Hv)) Hz2))
        as (D1 & D2 & Hp & Hsp' & P1 & P2 & Hq).
      refine (RMatchSum _ _ _ _ _ _ _ _ _ _ _ Hp Hsp' _ P1 P2).
      intros n0. destruct (Hn n0) as [Hu2 H20]. split.
      * by apply a2_env_unr_delete.
      * by apply Hq.
    + intros Hz. destruct (a2_split_none _ _ _ _ Hsp Hz) as [N1 N2].
      refine (RMatchSum _ _ _ _ _ _ _ _ _ _ _ HΔ Hsp Hn (B1 N1) _).
      intros i. exact ((proj2 (IH2 i z a s Δa Hv)) N2).
  - (* RFork *)
    destruct (IH z a s Δa Hv) as [A B]. simpl. split.
    + intros Hz. exact (RFork _ _ _ _ _ (A Hz)).
    + intros Hz. exact (RFork _ _ _ _ _ (B Hz)).
  - (* RNewLock *)
    destruct (IH z a s Δa Hv) as [A B]. simpl. split.
    + intros Hz. exact (RNewLock _ _ _ _ (A Hz)).
    + intros Hz. exact (RNewLock _ _ _ _ (B Hz)).
  - (* RForkLock *)
    destruct (IH1 z a s Δa Hv) as [A1 B1]. destruct (IH2 z a s Δa Hv) as [A2 B2]. simpl. split.
    + intros Hz.
      destruct (a2_bin Γ Γ1 Γ2 Δ Δ1 Δ2 Δa a z s (λ D G, rtyped D G (subst z a e1) (LockT l1 t))
        (λ D G, rtyped D G (subst z a e2) (FunT Lin (LockT l2 t) UnitT)) Hv Hsp HΔ Hz A1 B1 A2 B2)
        as (D1 & D2 & Hp & Hsp' & P1 & P2 & _).
      exact (RForkLock _ _ _ _ _ _ _ _ _ _ _ _ Hp Hsp' Hl P1 P2).
    + intros Hz. destruct (a2_split_none _ _ _ _ Hsp Hz) as [N1 N2].
      exact (RForkLock _ _ _ _ _ _ _ _ _ _ _ _ HΔ Hsp Hl (B1 N1) (B2 N2)).
  - (* RAcquire *)
    destruct (IH z a s Δa Hv) as [A B]. simpl. split.
    + intros Hz. exact (RAcquire _ _ _ _ _ (A Hz)).
    + intros Hz. exact (RAcquire _ _ _ _ _ (B Hz)).
  - (* RRelease *)
    destruct (IH1 z a s Δa Hv) as [A1 B1]. destruct (IH2 z a s Δa Hv) as [A2 B2]. simpl. split.
    + intros Hz.
      destruct (a2_bin Γ Γ1 Γ2 Δ Δ1 Δ2 Δa a z s (λ D G, rtyped D G (subst z a e1) (LockT (lo,Opened) t))
        (λ D G, rtyped D G (subst z a e2) t) Hv Hsp HΔ Hz A1 B1 A2 B2)
        as (D1 & D2 & Hp & Hsp' & P1 & P2 & _).
      exact (RRelease _ _ _ _ _ _ _ _ _ _ Hp Hsp' P1 P2).
    + intros Hz. destruct (a2_split_none _ _ _ _ Hsp Hz) as [N1 N2].
      exact (RRelease _ _ _ _ _ _ _ _ _ _ HΔ Hsp (B1 N1) (B2 N2)).
  - (* RWait *)
    destruct (IH z a s Δa Hv) as [A B]. simpl. split.
    + intros Hz. exact (RWait _ _ _ _ (A Hz)).
    + intros Hz. exact (RWait _ _ _ _ (B Hz)).
  - (* RDrop *)
    destruct (IH z a s Δa Hv) as [A B]. simpl. split.
    + intros Hz. exact (RDrop _ _ _ _ (A Hz)).
    + intros Hz. exact (RDrop _ _ _ _ (B Hz)).
Qed.

(** ---- inversion helpers ---- *)

Lemma a2_inv_match Δ Γ n e es t : rtyped Δ Γ (MatchSum n e es) t →
  ∃ Δ1 Δ2 Γ1 Γ2 (ts : fin n → type), Δ ≡ₚ Δ1 ++ Δ2 ∧ env_split Γ Γ1 Γ2 ∧
   rtyped Δ1 Γ1 e (SumT n ts) ∧ (∀ i, rtyped Δ2 Γ2 (es i) (FunT Lin (ts i) t)).
Proof.
  intros H. inversion H; subst.
  apply Eqdep_dec.inj_pair2_eq_dec in H2; [|apply Nat.eq_dec]. subst.
  do 5 eexists. do 3 (split; [eassumption|]). eassumption.
Qed.

Lemma a2_inv_sumv Δ k v n (ts : fin n → type) :
  vtyped Δ (SumV k v) (SumT n ts) → ∃ i : fin n, k = fin_to_nat i ∧ vtyped Δ v (ts i).
Proof.
  intros H. inversion H; subst.
  apply Eqdep_dec.inj_pair2_eq_dec in H5; [|apply Nat.eq_dec]. subst.
  eexists. split; [done|eassumption].
Qed.

Lemma a2_split_empty (Γ1 Γ2 : env) : env_split ∅ Γ1 Γ2 → Γ1 = ∅ ∧ Γ2 = ∅.
Proof.
  intros [H _]. 
  assert (∀ i, Γ1 !! i = None ∧ Γ2 !! i = None) as Hi.
  { intros i. pose proof (f_equal (λ m : env, m !! i) H) as Hx. simpl in Hx. assert (E : (∅ : env) !! i = None) by apply lookup_empty. pose proof (eq_trans (eq_sym Hx) E) as Hx2. by apply lookup_union_None in Hx2. }
  split; apply map_eq; intros i; [refine (eq_trans (proj1 (Hi i)) _) | refine (eq_trans (proj2 (Hi i)) _)]; symmetry; apply lookup_empty.
Qed.

Lemma a2_unr_empty : env_unr (∅ : env).
Proof. intros x t H. assert (E : (∅ : env) !! x = None) by apply lookup_empty. congruence. Qed.

Lemma a2_rval Δ v t : vtyped Δ v t → rtyped Δ ∅ (Val v) t.
Proof. intros H. by constructor; [apply a2_unr_empty|]. Qed.

Lemma a2_ins_empty (x : string) (t : type) : (<[x:=t]> (∅ : env)) = {[x:=t]}.
Proof. apply insert_empty. Qed.
Lemma a2_lookup_singleton (x : string) (t : type) : ({[x:=t]} : env) !! x = Some t.
Proof. apply lookup_singleton_eq. Qed.
Lemma a2_delete_singleton (x : string) (t : type) : delete x ({[x:=t]} : env) = ∅.
Proof. etrans; [apply delete_singleton|]. by rewrite decide_True. Qed.

Lemma pure_step_rtyped e e' Δ t : pure_step e e' → rtyped Δ ∅ e t → rtyped Δ ∅ e' t.
Proof.
  intros Hs. destruct Hs as [x e | x e a | | v1 v2 | v1 v2 e | n v | n i v es]; intros Hty.
  - (* Fun_step *)
    inversion Hty; subst. destruct H1 as [-> Hb].
    apply a2_rval. constructor.
    + exact (eq_rect _ (λ G, rtyped Δ G e t2) H6 _ (a2_ins_empty x t1)).
    + intros ->. by destruct (H4 eq_refl) as [_ ->].
  - (* App_step *)
    inversion Hty; subst.
    destruct (a2_split_empty _ _ H2) as [-> ->].
    apply rtyped_val_inv in H5 as [_ H5]. apply rtyped_val_inv in H7 as [_ H7].
    inversion H5 as [| | | Δ' x' e' l' t1' t2' Hb Hl' | |]; subst.
    pose proof (proj1 (a2_subst_gen _ _ _ _ Hb x a t1 Δ2 H7) (a2_lookup_singleton _ _)) as Hr.
    rewrite a2_delete_singleton in Hr.
    eapply rtyped_perm; [exact Hr|]. rewrite H1. done.
  - (* Unit_step *)
    inversion Hty; subst. apply a2_rval. constructor.
  - (* Pair_step *)
    inversion Hty; subst.
    destruct (a2_split_empty _ _ H2) as [-> ->].
    apply rtyped_val_inv in H5 as [_ H5]. apply rtyped_val_inv in H7 as [_ H7].
    apply a2_rval. econstructor; eassumption.
  - (* LetPair_step *)
    inversion Hty; subst.
    destruct (a2_split_empty _ _ H2) as [-> ->].
    apply rtyped_val_inv in H5 as [_ H5].
    inversion H5 as [| Δ' Δa Δb w1 w2 u1 u2 Hp Hv1 Hv2 | | | |]; subst.
    refine (RApp Δ (Δ2 ++ Δa) Δb ∅ ∅ ∅ _ _ _ _ _ _ env_split_empty _ (a2_rval _ _ _ Hv2)).
    + rewrite H1, Hp, (Permutation_app_comm (Δa ++ Δb) Δ2), <-!app_assoc. done.
    + refine (RApp _ Δ2 Δa ∅ ∅ ∅ _ _ _ _ _ _ env_split_empty H7 (a2_rval _ _ _ Hv1)).
      done.
  - (* Sum_step *)
    inversion Hty; subst.
    apply rtyped_val_inv in H4 as [_ H4].
    apply a2_rval. by constructor.
  - (* MatchSum_step *)
    apply a2_inv_match in Hty as (Δ1 & Δ2 & Γ1 & Γ2 & ts & HΔ & Hsp & H1 & H2).
    destruct (a2_split_empty _ _ Hsp) as [-> ->].
    apply rtyped_val_inv in H1 as [_ H1].
    apply a2_inv_sumv in H1 as (i' & Hi & H1).
    apply fin_to_nat_inj in Hi. subst i'.
    refine (RApp Δ Δ2 Δ1 ∅ ∅ ∅ _ _ _ _ _ _ env_split_empty (H2 i) (a2_rval _ _ _ H1)).
    rewrite HΔ. apply Permutation_app_comm.
Qed.
End A2mod.
Import A2mod.
(* ======== A3 ======== *)

Lemma a3_env_split_empty (G1 G2 : env) : env_split ∅ G1 G2 → G1 = ∅ ∧ G2 = ∅.
Proof.
  intros [H _]. symmetry in H.
  assert (G1 = ∅) by (eapply map_positive_l; exact H).
  subst. rewrite (left_id_L ∅ (∪) G2) in H. split; done.
Qed.

Ltac a3_sp :=
  match goal with
  | H : env_split ∅ ?a ?b |- _ =>
    destruct (a3_env_split_empty _ _ H) as [E1 E2]; subst; clear H
  end.

Ltac a3_val := repeat match goal with H : rtyped _ _ (Val _) _ |- _ => apply rtyped_val_inv in H as [_ H] end.

Ltac a3_vinv := match goal with H : vtyped _ (BarrierV _) _ |- _ => inversion H; subst | H : vtyped _ (LockV _) _ |- _ => inversion H; subst end.

Lemma a3_ctx1_inv k x Δ t :
  ctx1 k → rtyped Δ ∅ (k x) t →
  ∃ Δ0 Δk t0, Δ ≡ₚ Δ0 ++ Δk ∧ rtyped Δ0 ∅ x t0 ∧
    ∀ Δ0' e', rtyped Δ0' ∅ e' t0 → rtyped (Δ0' ++ Δk) ∅ (k e') t.
Proof.
  intros Hk H. inversion Hk; subst; cbn beta in H; inversion H; subst.
  - (* App_l *)
    a3_sp. exists Δ1, Δ2, (FunT l t1 t). split; [done|]. split; [done|].
    intros Δ0' e' He. eapply RApp; [reflexivity|apply env_split_empty|exact He|done].
  - (* App_r *)
    a3_sp. exists Δ2, Δ1, t1. split; [by etrans; [eassumption|apply Permutation_app_comm]|]. split; [done|].
    intros Δ0' e' He. eapply RApp; [apply Permutation_app_comm|apply env_split_empty|done|exact He].
  - a3_sp. exists Δ1, Δ2, t1. split; [done|]. split; [done|].
    intros Δ0' e' He. eapply RPair; [reflexivity|apply env_split_empty|exact He|done].
  - a3_sp. exists Δ2, Δ1, t2. split; [by etrans; [eassumption|apply Permutation_app_comm]|]. split; [done|].
    intros Δ0' e' He. eapply RPair; [apply Permutation_app_comm|apply env_split_empty|done|exact He].
  - a3_sp. exists Δ1, Δ2, (PairT t1 t2). split; [done|]. split; [done|].
    intros Δ0' e' He. eapply RLetPair; [reflexivity|apply env_split_empty|exact He|done].
  - eexists Δ, [], _. split; [by rewrite app_nil_r|]. split; [eassumption|].
    intros Δ0' e' He. rewrite app_nil_r. eapply RSum; exact He.
  - a3_sp. match goal with H : existT _ _ = existT _ _ |- _ => apply Eqdep_dec.inj_pair2_eq_dec in H; [subst|apply Nat.eq_dec] end. eexists Δ1, Δ2, (SumT _ _). split; [done|]. split; [done|].
    intros Δ0' e' He. eapply RMatchSum; [reflexivity|apply env_split_empty|done|exact He|done].
  - eexists Δ, [], _. split; [by rewrite app_nil_r|]. split; [eassumption|].
    intros Δ0' e' He. rewrite app_nil_r. eapply RFork; exact He.
  - exists Δ, [], t0. split; [by rewrite app_nil_r|]. split; [done|].
    intros Δ0' e' He. rewrite app_nil_r. eapply RNewLock; exact He.
  - a3_sp. exists Δ1, Δ2, (LockT l1 t0). split; [done|]. split; [done|].
    intros Δ0' e' He. eapply RForkLock; [reflexivity|apply env_split_empty|done|exact He|done].
  - a3_sp. exists Δ2, Δ1, (FunT Lin (LockT l2 t0) UnitT). split; [by etrans; [eassumption|apply Permutation_app_comm]|]. split; [done|].
    intros Δ0' e' He. eapply RForkLock; [apply Permutation_app_comm|apply env_split_empty|done|done|exact He].
  - eexists Δ, [], _. split; [by rewrite app_nil_r|]. split; [eassumption|].
    intros Δ0' e' He. rewrite app_nil_r. eapply RAcquire; exact He.
  - a3_sp. exists Δ1, Δ2, (LockT (lo,Opened) t0). split; [done|]. split; [done|].
    intros Δ0' e' He. eapply RRelease; [reflexivity|apply env_split_empty|exact He|done].
  - a3_sp. exists Δ2, Δ1, t0. split; [by etrans; [eassumption|apply Permutation_app_comm]|]. split; [done|].
    intros Δ0' e' He. eapply RRelease; [apply Permutation_app_comm|apply env_split_empty|done|exact He].
  - eexists Δ, [], _. split; [by rewrite app_nil_r|]. split; [eassumption|].
    intros Δ0' e' He. rewrite app_nil_r. eapply RWait; exact He.
  - eexists Δ, [], _. split; [by rewrite app_nil_r|]. split; [eassumption|].
    intros Δ0' e' He. rewrite app_nil_r. eapply RDrop; exact He.
Qed.

Lemma ctx_rtyped_inv k e Δ t :
  ctx k → rtyped Δ ∅ (k e) t →
  ∃ Δ0 Δk t0, Δ ≡ₚ Δ0 ++ Δk ∧ rtyped Δ0 ∅ e t0 ∧
    ∀ Δ0' e', rtyped Δ0' ∅ e' t0 → rtyped (Δ0' ++ Δk) ∅ (k e') t.
Proof.
  intros Hk. revert Δ t. induction Hk as [|k1 k2 Hk1 Hk2 IH]; intros Δ t H.
  - exists Δ, [], t. split; [by rewrite app_nil_r|]. split; [done|].
    intros Δ0' e' He. rewrite app_nil_r. exact He.
  - unfold compose in H.
    destruct (a3_ctx1_inv k1 _ Δ t Hk1 H) as (Δ0 & Δk & t0 & E1 & H0 & P1).
    destruct (IH Δ0 t0 H0) as (Δ00 & Δk2 & t00 & E2 & H00 & P2).
    exists Δ00, (Δk2 ++ Δk), t00. split.
    { rewrite E1, E2. by rewrite <-app_assoc. }
    split; [done|].
    intros Δ0' e' He. unfold compose.
    eapply rtyped_perm; [apply P1, P2, He|]. by rewrite <-app_assoc.
Qed.

Lemma inv_fork Δ v t :
  rtyped Δ ∅ (ForkBarrier (Val v)) t →
  ∃ t1 t2, t = FunT Lin t1 t2 ∧ vtyped Δ v (FunT Lin (FunT Lin t2 t1) UnitT).
Proof.
  intros H. inversion H; subst.
  a3_val. eauto.
Qed.

Lemma inv_bar_app Δ n v t :
  rtyped Δ ∅ (App (Val (BarrierV n)) (Val v)) t →
  ∃ Δv t1 t2, Δ ≡ₚ (n, RBar t1 t2) :: Δv ∧ vtyped Δv v t1 ∧ t = t2.
Proof.
  intros H. inversion H; subst. a3_sp.
  a3_val. a3_val.
  a3_vinv. eexists _, _, _. split; [|done]. simpl. eassumption.
Qed.

Lemma inv_newlock Δ v t :
  rtyped Δ ∅ (NewLock (Val v)) t →
  ∃ t', t = LockT (Owner,Closed) t' ∧ vtyped Δ v t'.
Proof.
  intros H. inversion H; subst. a3_val. eauto.
Qed.

Lemma inv_forklock Δ n v t :
  rtyped Δ ∅ (ForkLock (Val (LockV n)) (Val v)) t →
  ∃ Δv t' l1 l2 l3, Δ ≡ₚ (n, RLock l1 t') :: Δv ∧ lockcap_split l1 l2 l3 ∧
    t = LockT l3 t' ∧ vtyped Δv v (FunT Lin (LockT l2 t') UnitT).
Proof.
  intros H. inversion H; subst. a3_sp.
  a3_val. a3_val.
  a3_vinv. eexists _, _, _, _, _. split; [eassumption|]. eauto.
Qed.

Lemma inv_acquire Δ n t :
  rtyped Δ ∅ (Acquire (Val (LockV n))) t →
  ∃ lo t', Δ ≡ₚ [(n, RLock (lo,Closed) t')] ∧ t = PairT (LockT (lo,Opened) t') t'.
Proof.
  intros H. inversion H; subst.
  a3_val. a3_vinv. eauto.
Qed.

Lemma inv_release Δ n v t :
  rtyped Δ ∅ (Release (Val (LockV n)) (Val v)) t →
  ∃ Δv lo t', Δ ≡ₚ (n, RLock (lo,Opened) t') :: Δv ∧ vtyped Δv v t' ∧
    t = LockT (lo,Closed) t'.
Proof.
  intros H. inversion H; subst. a3_sp.
  a3_val. a3_val.
  a3_vinv. eexists _, _, _. split; [eassumption|]. eauto.
Qed.

Lemma inv_wait Δ n t :
  rtyped Δ ∅ (Wait (Val (LockV n))) t →
  Δ ≡ₚ [(n, RLock (Owner,Closed) t)].
Proof.
  intros H. inversion H; subst.
  a3_val. a3_vinv. done.
Qed.

Lemma inv_drop Δ n t :
  rtyped Δ ∅ (Drop (Val (LockV n))) t →
  ∃ t', Δ ≡ₚ [(n, RLock (Client,Closed) t')] ∧ t = UnitT.
Proof.
  intros H. inversion H; subst.
  a3_val. a3_vinv. eauto.
Qed.

(* ======== A4 ======== *)

(** ---- A4: progress for threads ---- *)

Definition a4_red (e0 : expr) : Prop :=
  (∃ e0', pure_step e0 e0') ∨ (∃ v, e0 = ForkBarrier (Val v)) ∨
  (∃ v, e0 = NewLock (Val v)) ∨ (∃ j, expr_head_waiting e0 j).

Definition a4_nv (e : expr) : Prop :=
  ∃ k e0, ctx k ∧ e = k e0 ∧ a4_red e0.

Definition a4_prog (e : expr) : Prop := (∃ v, e = Val v) ∨ a4_nv e.

Lemma a4_here e : a4_red e → a4_nv e.
Proof. intros H. exists id, e. split; [constructor|]. done. Qed.

Lemma a4_lift k1 e : ctx1 k1 → a4_nv e → a4_nv (k1 e).
Proof.
  intros H1 (k & e0 & Hk & -> & Hr). exists (k1 ∘ k), e0.
  split; [by apply Ctx_comp|]. done.
Qed.

Lemma a4_split_empty Γ1 Γ2 : env_split ∅ Γ1 Γ2 → Γ1 = ∅ ∧ Γ2 = ∅.
Proof.
  intros [H _]. symmetry in H.
  assert (H1 : Γ1 = ∅) by (eapply map_positive_l; exact H).
  subst. rewrite (left_id_L ∅ union) in H. done.
Qed.

Lemma a4_shape Δ v t : vtyped Δ v t →
  match t with
  | FunT _ _ _ => (∃ x e, v = FunV x e) ∨ (∃ j, v = BarrierV j)
  | UnitT => v = UnitV
  | PairT _ _ => ∃ v1 v2, v = PairV v1 v2
  | SumT n ts => ∃ (i : fin n) v', v = SumV i v'
  | LockT _ _ => ∃ j, v = LockV j
  end.
Proof.
  intros H. destruct H; simpl; eauto.
Qed.

Lemma a4_gen Δ Γ e t : rtyped Δ Γ e t → Γ = ∅ → a4_prog e.
Proof.
  induction 1 as [Δ Γ v t Hu Hv | Γ x t Hv | Δ Γ Γ' x e t1 t2 l Hb Hl Hr IH
    | Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t1 t2 l Hp Hs H1 IH1 H2 IH2
    | Γ Hu
    | Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t1 t2 Hp Hs H1 IH1 H2 IH2
    | Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t1 t2 t Hp Hs H1 IH1 H2 IH2
    | Δ Γ n ts i e H IH
    | Δ Δ1 Δ2 Γ Γ1 Γ2 n t ts es e Hp Hs Hn H1 IH1 H2
    | Δ Γ e t1 t2 H IH
    | Δ Γ e t H IH
    | Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t l1 l2 l3 Hp Hs Hl H1 IH1 H2 IH2
    | Δ Γ e t lo H IH
    | Δ Δ1 Δ2 Γ Γ1 Γ2 e1 e2 t lo Hp Hs H1 IH1 H2 IH2
    | Δ Γ e t H IH
    | Δ Γ e t H IH ]; intros ->.
  - left. eauto.
  - exfalso. destruct Hv as (Γ' & Heq & _).
    apply (f_equal (lookup x)) in Heq.
    rewrite (lookup_insert_eq Γ' x t) in Heq. done.
  - right. apply a4_here. left. eexists. constructor.
  - destruct (a4_split_empty _ _ Hs) as [-> ->].
    destruct (IH1 eq_refl) as [[v1 ->]|Hp1]; [|right; exact (a4_lift _ _ (Ctx_App_l e2) Hp1)].
    destruct (IH2 eq_refl) as [[v2 ->]|Hp2]; [|right; exact (a4_lift _ _ (Ctx_App_r (Val v1)) Hp2)].
    right. apply rtyped_val_inv in H1 as [_ Hv1].
    apply a4_shape in Hv1 as [(x & e & ->)|(j & ->)]; apply a4_here.
    + left. eexists. constructor.
    + right; right; right. eexists. constructor.
  - right. apply a4_here. left. eexists. constructor.
  - destruct (a4_split_empty _ _ Hs) as [-> ->].
    destruct (IH1 eq_refl) as [[v1 ->]|Hp1]; [|right; exact (a4_lift _ _ (Ctx_Pair_l e2) Hp1)].
    destruct (IH2 eq_refl) as [[v2 ->]|Hp2]; [|right; exact (a4_lift _ _ (Ctx_Pair_r (Val v1)) Hp2)].
    right. apply a4_here. left. eexists. constructor.
  - destruct (a4_split_empty _ _ Hs) as [-> ->].
    destruct (IH1 eq_refl) as [[v1 ->]|Hp1]; [|right; exact (a4_lift _ _ (Ctx_LetPair e2) Hp1)].
    right. apply rtyped_val_inv in H1 as [_ Hv1].
    apply a4_shape in Hv1 as (va & vb & ->). apply a4_here. left. eexists. constructor.
  - destruct (IH eq_refl) as [[v ->]|Hp]; [|right; exact (a4_lift _ _ (Ctx_Sum _) Hp)].
    right. apply a4_here. left. eexists. constructor.
  - destruct (a4_split_empty _ _ Hs) as [-> ->].
    destruct (IH1 eq_refl) as [[v1 ->]|Hp1]; [|right; exact (a4_lift _ _ (Ctx_MatchSum n es) Hp1)].
    right. apply rtyped_val_inv in H1 as [_ Hv1].
    apply a4_shape in Hv1 as (i & va & ->). apply a4_here. left. eexists. constructor.
  - destruct (IH eq_refl) as [[v ->]|Hp]; [|right; exact (a4_lift _ _ Ctx_ForkBarrier Hp)].
    right. apply a4_here. right; left. eauto.
  - destruct (IH eq_refl) as [[v ->]|Hp]; [|right; exact (a4_lift _ _ Ctx_NewLock Hp)].
    right. apply a4_here. right; right; left. eauto.
  - destruct (a4_split_empty _ _ Hs) as [-> ->].
    destruct (IH1 eq_refl) as [[v1 ->]|Hp1]; [|right; exact (a4_lift _ _ (Ctx_ForkLock_l e2) Hp1)].
    destruct (IH2 eq_refl) as [[v2 ->]|Hp2]; [|right; exact (a4_lift _ _ (Ctx_ForkLock_r (Val v1)) Hp2)].
    right. apply rtyped_val_inv in H1 as [_ Hv1].
    apply a4_shape in Hv1 as (j & ->). apply a4_here. right; right; right. eexists. constructor.
  - destruct (IH eq_refl) as [[v1 ->]|Hp1]; [|right; exact (a4_lift _ _ Ctx_Acquire Hp1)].
    right. apply rtyped_val_inv in H as [_ Hv1].
    apply a4_shape in Hv1 as (j & ->). apply a4_here. right; right; right. eexists. constructor.
  - destruct (a4_split_empty _ _ Hs) as [-> ->].
    destruct (IH1 eq_refl) as [[v1 ->]|Hp1]; [|right; exact (a4_lift _ _ (Ctx_Release_l e2) Hp1)].
    destruct (IH2 eq_refl) as [[v2 ->]|Hp2]; [|right; exact (a4_lift _ _ (Ctx_Release_r (Val v1)) Hp2)].
    right. apply rtyped_val_inv in H1 as [_ Hv1].
    apply a4_shape in Hv1 as (j & ->). apply a4_here. right; right; right. eexists. constructor.
  - destruct (IH eq_refl) as [[v1 ->]|Hp1]; [|right; exact (a4_lift _ _ Ctx_Wait Hp1)].
    right. apply rtyped_val_inv in H as [_ Hv1].
    apply a4_shape in Hv1 as (j & ->). apply a4_here. right; right; right. eexists. constructor.
  - destruct (IH eq_refl) as [[v1 ->]|Hp1]; [|right; exact (a4_lift _ _ Ctx_Drop Hp1)].
    right. apply rtyped_val_inv in H as [_ Hv1].
    apply a4_shape in Hv1 as (j & ->). apply a4_here. right; right; right. eexists. constructor.
Qed.

Lemma thread_progress Δ e :
  rtyped Δ ∅ e UnitT →
  e = Val UnitV ∨
  (∃ k e0 e0', ctx k ∧ e = k e0 ∧ pure_step e0 e0') ∨
  (∃ k v, ctx k ∧ e = k (ForkBarrier (Val v))) ∨
  (∃ k v, ctx k ∧ e = k (NewLock (Val v))) ∨
  (∃ n, expr_waiting e n).
Proof.
  intros H. pose proof (a4_gen _ _ _ _ H eq_refl) as [[v ->]|(k & e0 & Hk & -> & Hr)].
  - left. apply rtyped_val_inv in H as [_ Hv]. apply a4_shape in Hv. by rewrite Hv.
  - right. destruct Hr as [(e0' & Hs)|[(v & ->)|[(v & ->)|(j & Hj)]]].
    + left. eauto 6.
    + right; left. eauto.
    + right; right; left. eauto.
    + right; right; right. exists j. exists k, e0. eauto.
Qed.

Lemma a4_mem (Δ Δ0 Δk : rctx) (x : nat * rty) : Δ ≡ₚ Δ0 ++ Δk → x ∈ Δ0 → x ∈ Δ.
Proof. intros ->. intros. apply elem_of_app. by left. Qed.

Lemma waiting_inv Δ e t n :
  rtyped Δ ∅ e t → expr_waiting e n →
  (∃ k v t1 t2, ctx k ∧ e = k (App (Val (BarrierV n)) (Val v)) ∧ (n, RBar t1 t2) ∈ Δ) ∨
  (∃ k v c t', ctx k ∧ e = k (ForkLock (Val (LockV n)) (Val v)) ∧ (n, RLock c t') ∈ Δ) ∨
  (∃ k c t', ctx k ∧ e = k (Acquire (Val (LockV n))) ∧ (n, RLock (c,Closed) t') ∈ Δ) ∨
  (∃ k v c t', ctx k ∧ e = k (Release (Val (LockV n)) (Val v)) ∧ (n, RLock (c,Opened) t') ∈ Δ) ∨
  (∃ k t', ctx k ∧ e = k (Wait (Val (LockV n))) ∧ (n, RLock (Owner,Closed) t') ∈ Δ) ∨
  (∃ k t', ctx k ∧ e = k (Drop (Val (LockV n))) ∧ (n, RLock (Client,Closed) t') ∈ Δ).
Proof.
  intros Hty (k & e' & Hk & -> & Hw).
  destruct (ctx_rtyped_inv _ _ _ _ Hk Hty) as (Δ0 & Δk & t0 & Hp & H0 & _).
  inversion Hw; subst.
  - left. apply inv_bar_app in H0 as (Δv & t1 & t2 & Hq & _).
    exists k, v, t1, t2. split; [done|]. split; [done|].
    eapply a4_mem; [exact Hp|]. rewrite Hq. left.
  - right; left. apply inv_forklock in H0 as (Δv & t' & l1 & l2 & l3 & Hq & _).
    exists k, v, l1, t'. split; [done|]. split; [done|].
    eapply a4_mem; [exact Hp|]. rewrite Hq. left.
  - right; right; left. apply inv_acquire in H0 as (lo & t' & Hq & _).
    exists k, lo, t'. split; [done|]. split; [done|].
    eapply a4_mem; [exact Hp|]. rewrite Hq. left.
  - right; right; right; left. apply inv_release in H0 as (Δv & lo & t' & Hq & _).
    exists k, v, lo, t'. split; [done|]. split; [done|].
    eapply a4_mem; [exact Hp|]. rewrite Hq. left.
  - right; right; right; right; left. apply inv_wait in H0.
    exists k, t0. split; [done|]. split; [done|].
    eapply a4_mem; [exact Hp|]. rewrite H0. left.
  - right; right; right; right; right. apply inv_drop in H0 as (t' & Hq & _).
    exists k, t'. split; [done|]. split; [done|].
    eapply a4_mem; [exact Hp|]. rewrite Hq. left.
Qed.

(* ======== Infra ======== *)

Lemma elem_of_insts h h' n r Δ : (h,(n,r)) ∈ insts h' Δ ↔ h = h' ∧ (n,r) ∈ Δ.
Proof.
  unfold insts. rewrite list_elem_of_fmap. split.
  - intros [[a b] [Heq Hin]]. simpl in Heq. injection Heq as <- <- <-. done.
  - intros [<- Hin]. exists (n,r). done.
Qed.

Lemma elem_of_all_insts D h n r :
  (h,(n,r)) ∈ all_insts D ↔ ∃ Δ, D !! h = Some Δ ∧ (n,r) ∈ Δ.
Proof.
  unfold all_insts. rewrite list_elem_of_In, in_concat. split.
  - intros (l & Hl & Hin). apply (proj2 (list_elem_of_In _ _)) in Hl.
    apply list_elem_of_fmap in Hl as [[h' Δ] [-> Hl]].
    apply elem_of_map_to_list in Hl. simpl in *.
    apply list_elem_of_In in Hin. apply elem_of_insts in Hin as [-> Hin]. eauto.
  - intros (Δ & HD & Hin). exists (insts h Δ). split.
    + apply list_elem_of_In. apply list_elem_of_fmap.
      exists (h,Δ). split; [done|]. by apply elem_of_map_to_list.
    + apply list_elem_of_In. apply elem_of_insts. done.
Qed.

Lemma all_insts_empty : all_insts ∅ = [].
Proof. unfold all_insts. by rewrite map_to_list_empty. Qed.

Lemma all_insts_delete D h Δ :
  D !! h = Some Δ → all_insts D ≡ₚ insts h Δ ++ all_insts (delete h D).
Proof.
  intros H. unfold all_insts. rewrite <-(map_to_list_delete D h Δ H).
  rewrite fmap_cons. simpl. done.
Qed.

Lemma all_insts_insert D h Δ :
  D !! h = None → all_insts (<[h:=Δ]> D) ≡ₚ insts h Δ ++ all_insts D.
Proof.
  intros H. unfold all_insts. rewrite (map_to_list_insert D h Δ H).
  rewrite fmap_cons. simpl. done.
Qed.

Lemma all_ctx_perm D1 D2 : all_insts D1 ≡ₚ all_insts D2 → all_ctx D1 ≡ₚ all_ctx D2.
Proof. intros H. unfold all_ctx. by rewrite H. Qed.

Lemma all_ctx_app (L1 L2 : list inst) : ((snd <$> (L1 ++ L2)) : rctx) = (snd <$> L1) ++ (snd <$> L2).
Proof. apply fmap_app. Qed.

Lemma insts_ctx h Δ : ((snd <$> insts h Δ) : rctx) = Δ.
Proof.
  unfold insts. rewrite <-list_fmap_compose. 
  transitivity (id <$> Δ); [|by rewrite list_fmap_id].
  apply list_fmap_ext. intros. done.
Qed.

Lemma insts_app h Δ1 Δ2 : insts h (Δ1 ++ Δ2) = insts h Δ1 ++ insts h Δ2.
Proof. apply fmap_app. Qed.

Lemma insts_perm h Δ1 Δ2 : Δ1 ≡ₚ Δ2 → insts h Δ1 ≡ₚ insts h Δ2.
Proof. intros H. unfold insts. by rewrite H. Qed.

Lemma edges_perm D1 D2 : all_insts D1 ≡ₚ all_insts D2 → edges D1 ≡ₚ edges D2.
Proof. intros H. unfold edges. by rewrite H. Qed.

Lemma edges_insts h Δ :
  ((λ x : inst, (x.1, x.2.1)) <$> insts h Δ) = bundle h (fst <$> Δ).
Proof.
  unfold insts, bundle. rewrite <-!list_fmap_compose.
  apply list_fmap_ext. intros. done.
Qed.

Lemma refs_in_perm n M M' : M ≡ₚ M' → refs_in n M ≡ₚ refs_in n M'.
Proof. intros H. unfold refs_in. by rewrite H. Qed.

Lemma refs_in_app n M1 M2 : refs_in n (M1 ++ M2) = refs_in n M1 ++ refs_in n M2.
Proof. unfold refs_in, rctx. by rewrite filter_app, fmap_app. Qed.

Lemma refs_in_cons_ne n x M : x.1 ≠ n → refs_in n (x :: M) = refs_in n M.
Proof. intros H. unfold refs_in, rctx. rewrite filter_cons. rewrite decide_False by done. done. Qed.

Lemma refs_in_cons_eq n x M : x.1 = n → refs_in n (x :: M) = x.2 :: refs_in n M.
Proof. intros H. unfold refs_in, rctx. rewrite filter_cons. rewrite decide_True by done. done. Qed.

Lemma refs_in_nil n M : (∀ x, x ∈ M → x.1 ≠ n) → refs_in n M = [].
Proof.
  induction M as [|x M IH]; [done|]. intros H.
  rewrite refs_in_cons_ne; [|apply H; by left].
  apply IH. intros. apply H. by right.
Qed.

Lemma elem_of_refs_in n M r : r ∈ refs_in n M ↔ (n, r) ∈ M.
Proof.
  unfold refs_in. rewrite list_elem_of_fmap. split.
  - intros [[a b] [-> Hin]]. apply list_elem_of_filter in Hin as [Ha Hin]. simpl in Ha. by subst.
  - intros Hin. exists (n,r). split; [done|]. apply list_elem_of_filter. done.
Qed.

Lemma refs_in_nil_inv n M : refs_in n M = [] → ∀ x, x ∈ M → x.1 ≠ n.
Proof.
  intros H [a b] Hx Ha. simpl in Ha. subst a.
  assert (b ∈ refs_in n M) by (apply elem_of_refs_in; done).
  rewrite H in *. by apply not_elem_of_nil in H0.
Qed.

Lemma obj_ok_perm o Δ rs rs' : rs ≡ₚ rs' → obj_ok o Δ rs → obj_ok o Δ rs'.
Proof.
  intros H. destruct o as [e| |rc o']; simpl.
  - intros [H1 H2]. split; [done|]. subst. symmetry in H. by apply Permutation_nil_r in H.
  - intros [H1 [t1 [t2 H2]]]. split; [done|]. exists t1, t2. by rewrite <-H.
  - intros (t & cs & H1 & H2). exists t, cs. by rewrite <-H.
Qed.

Lemma Inv_update (ρ ρ' : cfg) (D D' : gmap nat rctx) (K T : list nat) (A A' B : rctx) :
  Inv ρ D →
  (∀ h, h ∉ K → ρ' !! h = ρ !! h ∧ D' !! h = D !! h) →
  (∀ h, is_Some (ρ' !! h) ↔ is_Some (D' !! h)) →
  all_ctx D ≡ₚ A ++ B → all_ctx D' ≡ₚ A' ++ B →
  (∀ x, x ∈ A ++ A' → x.1 ∈ T) →
  (∀ h, h ∈ K ++ T →
     (∀ o Δ, ρ' !! h = Some o → D' !! h = Some Δ → obj_ok o Δ (refs_in h (all_ctx D'))) ∧
     (ρ' !! h = None → refs_in h (all_ctx D') = [])) →
  sparse (edges D') →
  Inv ρ' D'.
Proof.
  intros (H1 & H2 & H3 & H4) Hunch Hdom HD HD' HT Hnew Hsp.
  assert (Hrefs : ∀ h, h ∉ K ++ T → refs_in h (all_ctx D') ≡ₚ refs_in h (all_ctx D)).
  { intros h Hh. apply not_elem_of_app in Hh as [HhK HhT].
    rewrite (refs_in_perm _ _ _ HD), (refs_in_perm _ _ _ HD').
    rewrite !refs_in_app.
    assert (refs_in h A = []) as ->.
    { apply refs_in_nil. intros x Hx Hxh. apply HhT. rewrite <-Hxh. apply HT. apply elem_of_app. by left. }
    assert (refs_in h A' = []) as ->.
    { apply refs_in_nil. intros x Hx Hxh. apply HhT. rewrite <-Hxh. apply HT. apply elem_of_app. by right. }
    done. }
  refine (conj Hdom (conj _ (conj _ Hsp))).
  - intros h o Δ Ho HΔ.
    destruct (decide (h ∈ K ++ T)) as [Hin|Hnin].
    + by apply (Hnew h Hin).
    + apply not_elem_of_app in Hnin as [HhK HhT].
      destruct (Hunch h HhK) as [E1 E2]. rewrite E1 in Ho. rewrite E2 in HΔ.
      eapply obj_ok_perm; [symmetry; apply Hrefs; rewrite elem_of_app; tauto|].
      by apply H2.
  - intros h Ho.
    destruct (decide (h ∈ K ++ T)) as [Hin|Hnin].
    + by apply (Hnew h Hin).
    + apply not_elem_of_app in Hnin as [HhK HhT].
      destruct (Hunch h HhK) as [E1 E2]. rewrite E1 in Ho.
      apply Permutation_nil_r. rewrite Hrefs by (rewrite elem_of_app; tauto).
      rewrite (H3 h Ho). done.
Qed.

(* ======== B1 ======== *)

(** ---------------- generic helpers ---------------- *)

Lemma b1_bundle_app p A B : bundle p (A ++ B) = bundle p A ++ bundle p B.
Proof. unfold bundle. by rewrite fmap_app. Qed.

Lemma b1_bundle_cons p a A : bundle p (a :: A) = (p,a) :: bundle p A.
Proof. done. Qed.

Lemma b1_bundle_nil p : bundle p [] = [].
Proof. done. Qed.

Lemma b1_bundle_perm p A B : A ≡ₚ B → bundle p A ≡ₚ bundle p B.
Proof. intros H. unfold bundle. by rewrite H. Qed.

Lemma b1_edges_del D h Δ : D !! h = Some Δ →
  edges D ≡ₚ bundle h (fst <$> Δ) ++ edges (delete h D).
Proof.
  intros H. unfold edges. rewrite (all_insts_delete D h Δ H), fmap_app, edges_insts. done.
Qed.

Lemma b1_edges_ins D h Δ : D !! h = None →
  edges (<[h:=Δ]> D) ≡ₚ bundle h (fst <$> Δ) ++ edges D.
Proof.
  intros H. unfold edges. rewrite (all_insts_insert D h Δ H), fmap_app, edges_insts. done.
Qed.

Lemma b1_ctx_del D h Δ : D !! h = Some Δ → all_ctx D ≡ₚ Δ ++ all_ctx (delete h D).
Proof.
  intros H. unfold all_ctx. rewrite (all_insts_delete D h Δ H), all_ctx_app, insts_ctx. done.
Qed.

Lemma b1_ctx_ins D h Δ : D !! h = None → all_ctx (<[h:=Δ]> D) ≡ₚ Δ ++ all_ctx D.
Proof.
  intros H. unfold all_ctx. rewrite (all_insts_insert D h Δ H), all_ctx_app, insts_ctx. done.
Qed.

Lemma b1_perm_all {A} (P : A → Prop) (l l' : list A) :
  l ≡ₚ l' → (∀ e, e ∈ l → P e) → ∀ e, e ∈ l' → P e.
Proof. intros H H1 e He. apply H1. by rewrite H. Qed.

Lemma b1_fresh_edges D q : D !! q = None → refs_in q (all_ctx D) = [] →
  ∀ e, e ∈ edges D → e.1 ≠ q ∧ e.2 ≠ q.
Proof.
  intros Hq Hr e He. unfold edges in He.
  apply list_elem_of_fmap in He as [[h [n r]] [-> Hin]]. simpl.
  pose proof Hin as Hin'.
  apply elem_of_all_insts in Hin as (Δ & HD & Hin).
  split.
  - intros ->. congruence.
  - assert ((n,r) ∈ all_ctx D) as Hc.
    { unfold all_ctx. apply list_elem_of_fmap. exists (h,(n,r)). done. }
    exact (refs_in_nil_inv _ _ Hr (n,r) Hc).
Qed.

Lemma b1_get ρ D h e : Inv ρ D → ρ !! h = Some (Thread e) →
  ∃ Δ, D !! h = Some Δ ∧ rtyped Δ ∅ e UnitT ∧ refs_in h (all_ctx D) = [].
Proof.
  intros HI Hh. destruct HI as [H1 [H2 [H3 H4]]].
  assert (is_Some (D !! h)) as [Δ HΔ] by (apply H1; rewrite Hh; eauto).
  exists Δ. split; [done|]. exact (H2 _ _ _ Hh HΔ).
Qed.

Lemma b1_none ρ D h : Inv ρ D → ρ !! h = None →
  D !! h = None ∧ refs_in h (all_ctx D) = [].
Proof.
  intros HI Hh. destruct HI as [H1 [H2 [H3 H4]]]. split; [|by apply H3].
  destruct (D !! h) eqn:E; [|done]. exfalso.
  assert (is_Some (ρ !! h)) as [? ?] by (apply H1; rewrite E; eauto). congruence.
Qed.

Lemma b1_env_unr_empty : env_unr ∅.
Proof.
  intros x t H. assert (E : (∅ : gmap String.string type) !! x = None) by apply lookup_empty.
  unfold env in H. congruence.
Qed.

Lemma b1_disj_none (m ρf : cfg) h x : m ##ₘ ρf → m !! h = Some x → ρf !! h = None.
Proof.
  intros Hd Hm. destruct (ρf !! h) eqn:E; [|done]. exfalso.
  eapply map_disjoint_spec; eauto.
Qed.

Lemma b1_union_none (m ρf : cfg) h : m !! h = None → (m ∪ ρf) !! h = ρf !! h.
Proof. apply lookup_union_r. Qed.

Lemma b1_union_some (m ρf : cfg) h x : m !! h = Some x → (m ∪ ρf) !! h = Some x.
Proof. apply lookup_union_Some_l. Qed.

(** ---------------- pure ---------------- *)

Lemma inv_local_pure i k e e' ρf D :
  ctx k → pure_step e e' →
  {[ i := Thread (k e) ]} ##ₘ ρf → {[ i := Thread (k e') ]} ##ₘ ρf →
  Inv ({[ i := Thread (k e) ]} ∪ ρf) D →
  ∃ D', Inv ({[ i := Thread (k e') ]} ∪ ρf) D'.
Proof.
  intros Hk Hp Hd Hd' HI.
  destruct (b1_get _ D i (k e) HI) as (Δi & HDi & Hty & Hri).
  { apply b1_union_some. apply lookup_singleton_eq. }
  destruct (ctx_rtyped_inv k e Δi UnitT Hk Hty) as (Δ0 & Δk & t0 & Hperm & Hhole & Hplug).
  pose proof (Hplug Δ0 e' (pure_step_rtyped _ _ _ _ Hp Hhole)) as Hty'.
  assert (HD1i : (delete i D) !! i = None) by apply lookup_delete_eq.
  exists (<[i := Δ0 ++ Δk]> (delete i D)).
  pose proof (b1_ctx_del D i Δi HDi) as Hc1.
  pose proof (b1_ctx_ins (delete i D) i (Δ0 ++ Δk) HD1i) as Hc2.
  assert (Hc : all_ctx (<[i := Δ0 ++ Δk]> (delete i D)) ≡ₚ all_ctx D).
  { rewrite Hc1, Hc2, Hperm. done. }
  pose proof (b1_edges_del D i Δi HDi) as He1.
  pose proof (b1_edges_ins (delete i D) i (Δ0 ++ Δk) HD1i) as He2.
  destruct HI as [H1 [H2 [H3 H4]]].
  eapply (Inv_update ({[ i := Thread (k e) ]} ∪ ρf) _ D _ [i] [] [] [] (all_ctx D)).
  - exact (conj H1 (conj H2 (conj H3 H4))).
  - intros h Hh. assert (h ≠ i) by set_solver.
    rewrite !b1_union_none by (apply lookup_singleton_ne; congruence).
    split; [done|]. rewrite lookup_insert_ne by done. by rewrite lookup_delete_ne.
  - intros h. destruct (decide (h = i)) as [Hhi|Hne]; [rewrite Hhi|].
    + rewrite (b1_union_some {[ i := Thread (k e') ]} ρf i (Thread (k e')) (lookup_singleton_eq _ _)).
      rewrite lookup_insert_eq. split; eauto.
    + rewrite b1_union_none by (apply lookup_singleton_ne; congruence).
      rewrite lookup_insert_ne by done. rewrite lookup_delete_ne by done.
      rewrite <-(b1_union_none {[ i := Thread (k e) ]} ρf h) by (apply lookup_singleton_ne; congruence).
      apply H1.
  - done.
  - done.
  - intros x Hx. simpl in Hx. set_solver.
  - intros h Hh. assert (h = i) as -> by set_solver. split.
    + intros o Δ Ho HΔ. rewrite (b1_union_some {[ i := Thread (k e') ]} ρf i (Thread (k e')) (lookup_singleton_eq _ _)) in Ho.
      rewrite lookup_insert_eq in HΔ. injection Ho as <-. injection HΔ as <-.
      split; [exact Hty'|].
      apply Permutation_nil. rewrite (refs_in_perm _ _ _ Hc), Hri. done.
    + rewrite (b1_union_some {[ i := Thread (k e') ]} ρf i (Thread (k e')) (lookup_singleton_eq _ _)). discriminate.
  - apply (sparse_perm (edges D)); [|exact H4].
    rewrite He2, He1. rewrite (b1_bundle_perm i (fst <$> (Δ0 ++ Δk)) (fst <$> Δi)) by (by rewrite Hperm). done.
Qed.

(** ---------------- exit ---------------- *)

Lemma inv_local_exit i ρf D :
  {[ i := Thread (Val UnitV) ]} ##ₘ ρf → (∅ : cfg) ##ₘ ρf →
  Inv ({[ i := Thread (Val UnitV) ]} ∪ ρf) D →
  ∃ D', Inv ((∅ : cfg) ∪ ρf) D'.
Proof.
  intros Hd Hd' HI.
  destruct (b1_get _ D i (Val UnitV) HI) as (Δi & HDi & Hty & Hri).
  { apply b1_union_some. apply lookup_singleton_eq. }
  apply rtyped_val_inv in Hty as [_ Hv]. apply vtyped_unit_inv in Hv as [-> _].
  assert (Hρf : ρf !! i = None) by (eapply b1_disj_none; [exact Hd|apply lookup_singleton_eq]).
  assert (Hρe : ∀ h, ((∅ : cfg) ∪ ρf) !! h = ρf !! h) by (intros h; apply b1_union_none, lookup_empty).
  exists (delete i D).
  pose proof (b1_ctx_del D i [] HDi) as Hc.
  simpl in Hc.
  pose proof (b1_edges_del D i [] HDi) as He.
  destruct HI as [H1 [H2 [H3 H4]]].
  eapply (Inv_update ({[ i := Thread (Val UnitV) ]} ∪ ρf) _ D _ [i] [] [] [] (all_ctx D)).
  - exact (conj H1 (conj H2 (conj H3 H4))).
  - intros h Hh. assert (h ≠ i) by set_solver.
    rewrite (b1_union_none {[ i := Thread (Val UnitV) ]}) by (apply lookup_singleton_ne; congruence).
        rewrite Hρe.
    split; [done|]. by rewrite lookup_delete_ne.
  - intros h. destruct (decide (h = i)) as [Hhi|Hne]; [rewrite Hhi|].
    + rewrite Hρe. rewrite Hρf, lookup_delete_eq.
      split; intros []; discriminate.
    + rewrite Hρe. rewrite lookup_delete_ne by done.
      pose proof (H1 h) as Hh1.
      rewrite (b1_union_none {[ i := Thread (Val UnitV) ]} ρf h) in Hh1 by (apply lookup_singleton_ne; congruence).
      exact Hh1.
  - done.
  - exact (symmetry Hc).
  - intros x Hx. simpl in Hx. set_solver.
  - intros h Hh. assert (h = i) as -> by set_solver. split.
    + intros o Δ Ho HΔ. rewrite Hρe in Ho.
      rewrite Hρf in Ho. discriminate.
    + intros _. apply Permutation_nil. rewrite <-(refs_in_perm _ _ _ Hc), Hri. done.
  - exact (sparse_perm _ _ He H4).
Qed.

(** ---------------- fork ---------------- *)

Lemma b1_m1_none (i h : nat) (a : obj) : h ≠ i → ({[ i := a ]} : gmap nat obj) !! h = None.
Proof. intros H. apply lookup_singleton_ne. congruence. Qed.

Lemma b1_m3_i (i j n : nat) (a b c : obj) : ({[ i := a; j := b; n := c ]} : gmap nat obj) !! i = Some a.
Proof. apply lookup_insert_eq. Qed.

Lemma b1_m3_j (i j n : nat) (a b c : obj) : i ≠ j → ({[ i := a; j := b; n := c ]} : gmap nat obj) !! j = Some b.
Proof. intros H. rewrite lookup_insert_ne by done. apply lookup_insert_eq. Qed.

Lemma b1_m3_n (i j n : nat) (a b c : obj) : i ≠ n → j ≠ n →
  ({[ i := a; j := b; n := c ]} : gmap nat obj) !! n = Some c.
Proof.
  intros H1 H2. rewrite lookup_insert_ne by done. rewrite lookup_insert_ne by done.
  apply lookup_singleton_eq.
Qed.

Lemma b1_m3_none (i j n h : nat) (a b c : obj) : h ≠ i → h ≠ j → h ≠ n →
  ({[ i := a; j := b; n := c ]} : gmap nat obj) !! h = None.
Proof.
  intros H1 H2 H3. rewrite lookup_insert_ne by congruence. rewrite lookup_insert_ne by congruence.
  apply lookup_singleton_ne. congruence.
Qed.

Lemma b1_m2_i (i j : nat) (a b : obj) : ({[ i := a; j := b ]} : gmap nat obj) !! i = Some a.
Proof. apply lookup_insert_eq. Qed.

Lemma b1_m2_j (i j : nat) (a b : obj) : i ≠ j → ({[ i := a; j := b ]} : gmap nat obj) !! j = Some b.
Proof. intros H. rewrite lookup_insert_ne by done. apply lookup_singleton_eq. Qed.

Lemma b1_m2_none (i j h : nat) (a b : obj) : h ≠ i → h ≠ j →
  ({[ i := a; j := b ]} : gmap nat obj) !! h = None.
Proof.
  intros H1 H2. rewrite lookup_insert_ne by congruence.
  apply lookup_singleton_ne. congruence.
Qed.

Lemma b1_u3_i (i j n : nat) (a b c : obj) (ρf : cfg) :
  ({[ i := a; j := b; n := c ]} ∪ ρf : cfg) !! i = Some a.
Proof. apply b1_union_some, b1_m3_i. Qed.

Lemma b1_u3_j (i j n : nat) (a b c : obj) (ρf : cfg) : i ≠ j →
  ({[ i := a; j := b; n := c ]} ∪ ρf : cfg) !! j = Some b.
Proof. intros. apply b1_union_some, b1_m3_j; done. Qed.

Lemma b1_u3_n (i j n : nat) (a b c : obj) (ρf : cfg) : i ≠ n → j ≠ n →
  ({[ i := a; j := b; n := c ]} ∪ ρf : cfg) !! n = Some c.
Proof. intros. apply b1_union_some, b1_m3_n; done. Qed.

Lemma b1_u3_none (i j n h : nat) (a b c : obj) (ρf : cfg) : h ≠ i → h ≠ j → h ≠ n →
  ({[ i := a; j := b; n := c ]} ∪ ρf : cfg) !! h = ρf !! h.
Proof. intros. apply b1_union_none, b1_m3_none; done. Qed.

Lemma b1_u1_i (i : nat) (a : obj) (ρf : cfg) : ({[ i := a ]} ∪ ρf : cfg) !! i = Some a.
Proof. apply b1_union_some, lookup_singleton_eq. Qed.

Lemma b1_u1_none (i h : nat) (a : obj) (ρf : cfg) : h ≠ i → ({[ i := a ]} ∪ ρf : cfg) !! h = ρf !! h.
Proof. intros. apply b1_union_none, b1_m1_none; done. Qed.

Lemma b1_u2_i (i j : nat) (a b : obj) (ρf : cfg) : ({[ i := a; j := b ]} ∪ ρf : cfg) !! i = Some a.
Proof. apply b1_union_some, b1_m2_i. Qed.

Lemma b1_u2_j (i j : nat) (a b : obj) (ρf : cfg) : i ≠ j → ({[ i := a; j := b ]} ∪ ρf : cfg) !! j = Some b.
Proof. intros. apply b1_union_some, b1_m2_j; done. Qed.

Lemma b1_u2_none (i j h : nat) (a b : obj) (ρf : cfg) : h ≠ i → h ≠ j →
  ({[ i := a; j := b ]} ∪ ρf : cfg) !! h = ρf !! h.
Proof. intros. apply b1_union_none, b1_m2_none; done. Qed.

Lemma b1_fork_sparse i j n L0 Lk R : i ≠ j → i ≠ n → j ≠ n →
  (∀ e, e ∈ bundle i (L0 ++ Lk) ++ R → e.1 ≠ n ∧ e.2 ≠ n) →
  (∀ e, e ∈ bundle i (L0 ++ Lk) ++ R → e.1 ≠ j ∧ e.2 ≠ j) →
  sparse (bundle i (L0 ++ Lk) ++ R) →
  sparse (bundle i (n :: Lk) ++ bundle j (L0 ++ [n]) ++ R).
Proof.
  intros Hij Hin Hjn Hfn Hfj Hs.
  pose proof (sparse_leaf _ i n Hs Hin Hfn) as H1.
  assert (Hfj1 : ∀ e, e ∈ (i,n) :: (bundle i (L0 ++ Lk) ++ R) → e.1 ≠ j ∧ e.2 ≠ j).
  { intros e He. apply elem_of_cons in He as [->|He]; [simpl; split; congruence|]. by apply Hfj. }
  pose proof (sparse_leaf' _ n j H1 (not_eq_sym Hjn) Hfj1) as H2.
  assert (H3 : sparse (bundle i L0 ++ ((j,n) :: (i,n) :: bundle i Lk ++ R))).
  { eapply sparse_perm; [|exact H2]. rewrite b1_bundle_app. solve_Permutation. }
  assert (Hm1 : (i,n) ∈ (j,n) :: (i,n) :: bundle i Lk ++ R) by set_solver.
  assert (Hm2 : (j,n) ∈ (j,n) :: (i,n) :: bundle i Lk ++ R) by set_solver.
  pose proof (sparse_move i n L0 _ H3 (or_introl Hm1)) as H4.
  pose proof (sparse_move n j L0 _ H4 (or_intror Hm2)) as H5.
  eapply sparse_perm; [|exact H5].
  rewrite b1_bundle_cons, b1_bundle_app. simpl. solve_Permutation.
Qed.

Lemma inv_local_fork i j n k v ρf D :
  i ≠ j → i ≠ n → j ≠ n → ctx k →
  {[ i := Thread (k (ForkBarrier (Val v))) ]} ##ₘ ρf →
  {[ i := Thread (k (Val $ BarrierV n));
     j := Thread (App (Val v) (Val $ BarrierV n));
     n := Barrier ]} ##ₘ ρf →
  Inv ({[ i := Thread (k (ForkBarrier (Val v))) ]} ∪ ρf) D →
  ∃ D', Inv ({[ i := Thread (k (Val $ BarrierV n));
               j := Thread (App (Val v) (Val $ BarrierV n));
               n := Barrier ]} ∪ ρf) D'.
Proof.
  intros Hij Hin Hjn Hk Hd Hd' HI.
  destruct (b1_get _ D i (k (ForkBarrier (Val v))) HI) as (Δi & HDi & Hty & Hri).
  { apply b1_union_some. apply lookup_singleton_eq. }
  assert (Hρfj : ρf !! j = None) by (eapply b1_disj_none; [exact Hd'|apply b1_m3_j; done]).
  assert (Hρfn : ρf !! n = None) by (eapply b1_disj_none; [exact Hd'|apply b1_m3_n; done]).
  assert (Hρj : ({[ i := Thread (k (ForkBarrier (Val v))) ]} ∪ ρf : cfg) !! j = None).
  { rewrite b1_union_none by (apply b1_m1_none; congruence). done. }
  assert (Hρn : ({[ i := Thread (k (ForkBarrier (Val v))) ]} ∪ ρf : cfg) !! n = None).
  { rewrite b1_union_none by (apply b1_m1_none; congruence). done. }
  destruct (b1_none _ _ _ HI Hρj) as [HDj Hrj].
  destruct (b1_none _ _ _ HI Hρn) as [HDn Hrn].
  destruct (ctx_rtyped_inv k _ Δi UnitT Hk Hty) as (Δ0 & Δk & t0 & Hperm & Hhole & Hplug).
  destruct (inv_fork _ _ _ Hhole) as (t1 & t2 & -> & Hv).
  pose proof (Hplug [(n, RBar t1 t2)] (Val (BarrierV n))
    (RVal _ _ _ _ b1_env_unr_empty (VBar n t1 t2))) as Hty'.
  assert (Htyj : rtyped (Δ0 ++ [(n, RBar t2 t1)]) ∅ (App (Val v) (Val (BarrierV n))) UnitT).
  { eapply RApp; [reflexivity|apply env_split_empty| |].
    - apply RVal; [apply b1_env_unr_empty|exact Hv].
    - apply RVal; [apply b1_env_unr_empty|apply VBar]. }
  assert (HD1j : delete i D !! j = None) by (rewrite lookup_delete_ne by done; done).
  assert (HD1n : delete i D !! n = None) by (rewrite lookup_delete_ne by done; done).
  assert (HD2j : <[n:=[]]> (delete i D) !! j = None).
  { rewrite lookup_insert_ne by done. done. }
  assert (HD2i : <[n:=[]]> (delete i D) !! i = None).
  { rewrite lookup_insert_ne by done. apply lookup_delete_eq. }
  assert (HD3i : <[j:=Δ0 ++ [(n, RBar t2 t1)]]> (<[n:=[]]> (delete i D)) !! i = None).
  { rewrite lookup_insert_ne by done. done. }
  exists (<[i := (n, RBar t1 t2) :: Δk]> (<[j := Δ0 ++ [(n, RBar t2 t1)]]> (<[n := []]> (delete i D)))).
  pose proof (b1_ctx_del D i Δi HDi) as Hc1.
  pose proof (b1_ctx_ins _ i ((n, RBar t1 t2) :: Δk) HD3i) as Hc2.
  pose proof (b1_ctx_ins _ j (Δ0 ++ [(n, RBar t2 t1)]) HD2j) as Hc3.
  pose proof (b1_ctx_ins _ n [] HD1n) as Hc4.
  pose proof (b1_edges_del D i Δi HDi) as He1.
  pose proof (b1_edges_ins _ i ((n, RBar t1 t2) :: Δk) HD3i) as He2.
  pose proof (b1_edges_ins _ j (Δ0 ++ [(n, RBar t2 t1)]) HD2j) as He3.
  pose proof (b1_edges_ins _ n [] HD1n) as He4.
  assert (Hc : all_ctx (<[i := (n, RBar t1 t2) :: Δk]> (<[j := Δ0 ++ [(n, RBar t2 t1)]]> (<[n := []]> (delete i D))))
               ≡ₚ [(n, RBar t1 t2); (n, RBar t2 t1)] ++ all_ctx D).
  { rewrite Hc2, Hc3, Hc4, Hc1, Hperm. solve_Permutation. }
  assert (Hrne : ∀ h, h ≠ n → refs_in h (all_ctx (<[i := (n, RBar t1 t2) :: Δk]> (<[j := Δ0 ++ [(n, RBar t2 t1)]]> (<[n := []]> (delete i D))))) ≡ₚ refs_in h (all_ctx D)).
  { intros h Hh. rewrite (refs_in_perm _ _ _ Hc), refs_in_app. simpl.
    rewrite refs_in_cons_ne by (simpl; congruence). rewrite refs_in_cons_ne by (simpl; congruence). done. }
  assert (Hrnn : refs_in n (all_ctx (<[i := (n, RBar t1 t2) :: Δk]> (<[j := Δ0 ++ [(n, RBar t2 t1)]]> (<[n := []]> (delete i D))))) ≡ₚ [RBar t1 t2; RBar t2 t1]).
  { rewrite (refs_in_perm _ _ _ Hc), refs_in_app, Hrn. simpl.
    rewrite refs_in_cons_eq by done. rewrite refs_in_cons_eq by done. simpl. done. }
  assert (Hed0 : edges D ≡ₚ bundle i ((fst <$> Δ0) ++ (fst <$> Δk)) ++ edges (delete i D)).
  { rewrite He1. rewrite (b1_bundle_perm i (fst <$> Δi) ((fst <$> Δ0) ++ (fst <$> Δk))); [done|].
    by rewrite Hperm, fmap_app. }
  destruct HI as [H1 [H2 [H3 H4]]].
  pose proof (b1_fork_sparse i j n (fst <$> Δ0) (fst <$> Δk) (edges (delete i D)) Hij Hin Hjn
    (b1_perm_all _ _ _ Hed0 (b1_fresh_edges D n HDn Hrn))
    (b1_perm_all _ _ _ Hed0 (b1_fresh_edges D j HDj Hrj))
    (sparse_perm _ _ Hed0 H4)) as Hfork.
  eapply (Inv_update ({[ i := Thread (k (ForkBarrier (Val v))) ]} ∪ ρf) _ D _ [i; j; n] [n] []
            [(n, RBar t1 t2); (n, RBar t2 t1)] (all_ctx D)).
  - exact (conj H1 (conj H2 (conj H3 H4))).
  - intros h Hh. assert (h ≠ i ∧ h ≠ j ∧ h ≠ n) as (Hh1 & Hh2 & Hh3) by set_solver.
    rewrite (b1_u3_none _ _ _ _ _ _ _ _ Hh1 Hh2 Hh3).
    rewrite (b1_u1_none _ _ _ _ Hh1). split; [done|].
    rewrite !lookup_insert_ne by done. by rewrite lookup_delete_ne.
  - intros h. destruct (decide (h = i)) as [Hhi|Hh1]; [rewrite Hhi|].
    + rewrite b1_u3_i.
      rewrite lookup_insert_eq. split; eauto.
    + destruct (decide (h = j)) as [Hhj|Hh2]; [rewrite Hhj|].
      * rewrite (b1_u3_j _ _ _ _ _ _ _ Hij).
        rewrite lookup_insert_ne by done. rewrite lookup_insert_eq. split; eauto.
      * destruct (decide (h = n)) as [Hhn|Hh3]; [rewrite Hhn|].
        -- rewrite (b1_u3_n _ _ _ _ _ _ _ Hin Hjn).
           rewrite !lookup_insert_ne by done. rewrite lookup_insert_eq. split; eauto.
        -- rewrite (b1_u3_none _ _ _ _ _ _ _ _ Hh1 Hh2 Hh3).
           rewrite !lookup_insert_ne by done. rewrite lookup_delete_ne by done.
           pose proof (H1 h) as Hh. 
           rewrite (b1_u1_none _ _ _ _ Hh1) in Hh.
           exact Hh.
  - done.
  - exact Hc.
  - intros x Hx. simpl in Hx. set_solver.
  - intros h Hh.
    assert (h = i ∨ h = j ∨ h = n) as [Hq|[Hq|Hq]] by set_solver; rewrite Hq.
    + split.
      * intros o Δ Ho HΔ.
        rewrite b1_u3_i in Ho.
        rewrite lookup_insert_eq in HΔ. injection Ho as <-. injection HΔ as <-.
        split; [exact Hty'|]. apply Permutation_nil. rewrite (Hrne i Hin), Hri. done.
      * rewrite b1_u3_i. discriminate.
    + split.
      * intros o Δ Ho HΔ.
        rewrite (b1_u3_j _ _ _ _ _ _ _ Hij) in Ho.
        rewrite lookup_insert_ne in HΔ by done. rewrite lookup_insert_eq in HΔ.
        injection Ho as <-. injection HΔ as <-.
        split; [exact Htyj|]. apply Permutation_nil. rewrite (Hrne j Hjn), Hrj. done.
      * rewrite (b1_u3_j _ _ _ _ _ _ _ Hij). discriminate.
    + split.
      * intros o Δ Ho HΔ.
        rewrite (b1_u3_n _ _ _ _ _ _ _ Hin Hjn) in Ho.
        rewrite !lookup_insert_ne in HΔ by done. rewrite lookup_insert_eq in HΔ.
        injection Ho as <-. injection HΔ as <-.
        split; [done|]. exists t1, t2. exact Hrnn.
      * rewrite (b1_u3_n _ _ _ _ _ _ _ Hin Hjn). discriminate.
  - eapply sparse_perm; [|exact Hfork].
    rewrite He2, He3, He4. simpl. rewrite fmap_app. simpl. rewrite !b1_bundle_app. simpl. solve_Permutation.
Qed.

(** ---------------- sync ---------------- *)

Lemma b1_sync_sparse i j n L1 L2 X :
  sparse ((i,n) :: (j,n) :: bundle i L1 ++ bundle j L2 ++ X) →
  sparse (bundle i L2 ++ bundle j L1 ++ X).
Proof.
  intros Hs.
  assert (H1 : sparse (bundle i L1 ++ ((i,n) :: (j,n) :: bundle j L2 ++ X))).
  { eapply sparse_perm; [|exact Hs]. solve_Permutation. }
  assert (Hm1 : (i,n) ∈ (i,n) :: (j,n) :: bundle j L2 ++ X) by set_solver.
  assert (Hm2 : (j,n) ∈ (i,n) :: (j,n) :: bundle j L2 ++ X) by set_solver.
  pose proof (sparse_move i n L1 _ H1 (or_introl Hm1)) as H2.
  pose proof (sparse_move n j L1 _ H2 (or_intror Hm2)) as H3.
  assert (H4 : sparse (bundle j L2 ++ ((i,n) :: (j,n) :: bundle j L1 ++ X))).
  { eapply sparse_perm; [|exact H3]. solve_Permutation. }
  assert (Hm3 : (i,n) ∈ (i,n) :: (j,n) :: bundle j L1 ++ X) by set_solver.
  assert (Hm4 : (j,n) ∈ (i,n) :: (j,n) :: bundle j L1 ++ X) by set_solver.
  pose proof (sparse_move j n L2 _ H4 (or_introl Hm4)) as H5.
  pose proof (sparse_move n i L2 _ H5 (or_intror Hm3)) as H6.
  eapply sparse_submseteq; [|exact H6].
  assert (Hp : bundle i L2 ++ (i,n) :: (j,n) :: bundle j L1 ++ X
               ≡ₚ (i,n) :: (j,n) :: (bundle i L2 ++ bundle j L1 ++ X)) by solve_Permutation.
  rewrite Hp. 
  apply submseteq_cons, submseteq_cons. done.
Qed.

Lemma b1_sync_types t1 t2 t1' t2' a b (X : list rty) :
  RBar t1 t2 :: RBar t1' t2' :: X ≡ₚ [RBar a b; RBar b a] →
  X = [] ∧ t1' = t2 ∧ t2' = t1.
Proof.
  intros H. pose proof (Permutation_length H) as Hl. simpl in Hl.
  destruct X as [|x X]; [|simpl in Hl; lia].
  apply Permutation_length_2 in H as [[H1 H2]|[H1 H2]]; injection H1 as <- <-; injection H2 as <- <-; done.
Qed.

Lemma b1_get_bar ρ D h : Inv ρ D → ρ !! h = Some Barrier →
  D !! h = Some [] ∧ ∃ a b, refs_in h (all_ctx D) ≡ₚ [RBar a b; RBar b a].
Proof.
  intros HI Hh. destruct HI as [H1 [H2 [H3 H4]]].
  assert (is_Some (D !! h)) as [Δ HΔ] by (apply H1; rewrite Hh; eauto).
  pose proof (H2 _ _ _ Hh HΔ) as [-> Hr]. done.
Qed.

Lemma inv_local_sync i j n k1 k2 v1 v2 ρf D :
  i ≠ j → i ≠ n → j ≠ n → ctx k1 → ctx k2 →
  {[ i := Thread (k1 (App (Val $ BarrierV n) (Val v1)));
     j := Thread (k2 (App (Val $ BarrierV n) (Val v2)));
     n := Barrier ]} ##ₘ ρf →
  {[ i := Thread (k1 $ Val v2);
     j := Thread (k2 $ Val v1) ]} ##ₘ ρf →
  Inv ({[ i := Thread (k1 (App (Val $ BarrierV n) (Val v1)));
          j := Thread (k2 (App (Val $ BarrierV n) (Val v2)));
          n := Barrier ]} ∪ ρf) D →
  ∃ D', Inv ({[ i := Thread (k1 $ Val v2);
               j := Thread (k2 $ Val v1) ]} ∪ ρf) D'.
Proof.
  intros Hij Hin Hjn Hk1 Hk2 Hd Hd' HI.
  assert (Hρfn : ρf !! n = None) by (eapply b1_disj_none; [exact Hd|apply b1_m3_n; done]).
  assert (Hρn' : ({[ i := Thread (k1 $ Val v2); j := Thread (k2 $ Val v1) ]} ∪ ρf : cfg) !! n = None).
  { rewrite (b1_u2_none _ _ _ _ _ _ (not_eq_sym Hin) (not_eq_sym Hjn)). exact Hρfn. }
  destruct (b1_get _ D i _ HI (b1_u3_i _ _ _ _ _ _ _)) as (Δi & HDi & Hty1 & Hri).
  destruct (b1_get _ D j _ HI (b1_u3_j _ _ _ _ _ _ _ Hij)) as (Δj & HDj & Hty2 & Hrj).
  destruct (b1_get_bar _ D n HI (b1_u3_n _ _ _ _ _ _ _ Hin Hjn)) as (HDn & a & b & Hbar).
  destruct (ctx_rtyped_inv k1 _ Δi UnitT Hk1 Hty1) as (Δ0i & Δki & t0i & Hpi & Hholei & Hplugi).
  destruct (ctx_rtyped_inv k2 _ Δj UnitT Hk2 Hty2) as (Δ0j & Δkj & t0j & Hpj & Hholej & Hplugj).
  destruct (inv_bar_app _ _ _ _ Hholei) as (Δv1 & t1 & t2 & Hp0i & Hv1 & Ht0i).
  destruct (inv_bar_app _ _ _ _ Hholej) as (Δv2 & t1' & t2' & Hp0j & Hv2 & Ht0j).
  assert (HDj' : delete i D !! j = Some Δj) by (rewrite lookup_delete_ne by done; done).
  assert (HDn' : delete j (delete i D) !! n = Some []).
  { rewrite lookup_delete_ne by done. rewrite lookup_delete_ne by done. exact HDn. }
  assert (HD1i : delete n (delete j (delete i D)) !! i = None).
  { rewrite lookup_delete_ne by done. rewrite lookup_delete_ne by done. apply lookup_delete_eq. }
  assert (HD1j : delete n (delete j (delete i D)) !! j = None).
  { rewrite lookup_delete_ne by done. apply lookup_delete_eq. }
  assert (HD1n : delete n (delete j (delete i D)) !! n = None) by apply lookup_delete_eq.
  assert (HD2i : <[j := Δv1 ++ Δkj]> (delete n (delete j (delete i D))) !! i = None).
  { rewrite lookup_insert_ne by done. done. }
  pose proof (b1_ctx_del D i Δi HDi) as Hc1.
  pose proof (b1_ctx_del _ j Δj HDj') as Hc2.
  pose proof (b1_ctx_del _ n [] HDn') as Hc3.
  pose proof (b1_ctx_ins _ i (Δv2 ++ Δki) HD2i) as Hci1.
  pose proof (b1_ctx_ins _ j (Δv1 ++ Δkj) HD1j) as Hci2.
  pose proof (b1_edges_del D i Δi HDi) as He1.
  pose proof (b1_edges_del _ j Δj HDj') as He2.
  pose proof (b1_edges_del _ n [] HDn') as He3.
  pose proof (b1_edges_ins _ i (Δv2 ++ Δki) HD2i) as Hei1.
  pose proof (b1_edges_ins _ j (Δv1 ++ Δkj) HD1j) as Hei2.
  assert (Hpi' : Δi ≡ₚ (n, RBar t1 t2) :: (Δv1 ++ Δki)) by (rewrite Hpi, Hp0i; done).
  assert (Hpj' : Δj ≡ₚ (n, RBar t1' t2') :: (Δv2 ++ Δkj)) by (rewrite Hpj, Hp0j; done).
  set (C := all_ctx (delete n (delete j (delete i D)))) in *.
  set (B := Δv1 ++ Δki ++ Δv2 ++ Δkj ++ C).
  assert (HcD : all_ctx D ≡ₚ (n, RBar t1 t2) :: (n, RBar t1' t2') :: B).
  { rewrite Hc1, Hc2, Hc3, Hpi', Hpj'. subst B. simpl. solve_Permutation. }
  assert (HcD' : all_ctx (<[i := Δv2 ++ Δki]> (<[j := Δv1 ++ Δkj]> (delete n (delete j (delete i D))))) ≡ₚ B).
  { rewrite Hci1, Hci2. subst B. solve_Permutation. }
  assert (Hrefs : refs_in n (all_ctx D) ≡ₚ RBar t1 t2 :: RBar t1' t2' :: refs_in n B).
  { rewrite (refs_in_perm _ _ _ HcD). simpl. rewrite refs_in_cons_eq by done.
    rewrite refs_in_cons_eq by done. done. }
  destruct (b1_sync_types t1 t2 t1' t2' a b (refs_in n B)) as (HrB & -> & ->).
  { rewrite <-Hrefs. exact Hbar. }
  clear Hrefs.
  rewrite Ht0i in Hplugi. 
  assert (Hty_i : rtyped (Δv2 ++ Δki) ∅ (k1 (Val v2)) UnitT).
  { apply Hplugi. apply RVal; [apply b1_env_unr_empty|exact Hv2]. }
  rewrite Ht0j in Hplugj.
  assert (Hty_j : rtyped (Δv1 ++ Δkj) ∅ (k2 (Val v1)) UnitT).
  { apply Hplugj. apply RVal; [apply b1_env_unr_empty|exact Hv1]. }
  assert (Hrne : ∀ h, h ≠ n →
    refs_in h (all_ctx (<[i := Δv2 ++ Δki]> (<[j := Δv1 ++ Δkj]> (delete n (delete j (delete i D)))))) ≡ₚ refs_in h (all_ctx D)).
  { intros h Hh. rewrite (refs_in_perm _ _ _ HcD'), (refs_in_perm _ _ _ HcD).
    rewrite refs_in_cons_ne by (simpl; congruence). rewrite refs_in_cons_ne by (simpl; congruence). done. }
  assert (Hrnn : refs_in n (all_ctx (<[i := Δv2 ++ Δki]> (<[j := Δv1 ++ Δkj]> (delete n (delete j (delete i D)))))) = []).
  { apply Permutation_nil. rewrite (refs_in_perm _ _ _ HcD'), HrB. done. }
  exists (<[i := Δv2 ++ Δki]> (<[j := Δv1 ++ Δkj]> (delete n (delete j (delete i D))))).
  (* sparsity *)
  assert (Hsp : sparse (edges (<[i := Δv2 ++ Δki]> (<[j := Δv1 ++ Δkj]> (delete n (delete j (delete i D))))))).
  { destruct HI as [H1 [H2 [H3 H4]]].
    assert (Hed : edges D ≡ₚ (i,n) :: (j,n) :: bundle i (fst <$> Δv1) ++ bundle j (fst <$> Δv2) ++
                     (bundle i (fst <$> Δki) ++ bundle j (fst <$> Δkj) ++ edges (delete n (delete j (delete i D))))).
    { rewrite He1, He2, He3.
      rewrite (b1_bundle_perm i (fst <$> Δi) (n :: ((fst <$> Δv1) ++ (fst <$> Δki)))) by (by rewrite Hpi', fmap_cons, fmap_app).
      rewrite (b1_bundle_perm j (fst <$> Δj) (n :: ((fst <$> Δv2) ++ (fst <$> Δkj)))) by (by rewrite Hpj', fmap_cons, fmap_app).
      simpl. rewrite !b1_bundle_app. simpl. solve_Permutation. }
    pose proof (b1_sync_sparse i j n _ _ _ (sparse_perm _ _ Hed H4)) as Hs.
    eapply sparse_perm; [|exact Hs].
    rewrite Hei1, Hei2. rewrite !fmap_app. rewrite !b1_bundle_app. solve_Permutation. }
  destruct HI as [H1 [H2 [H3 H4]]].
  eapply (Inv_update ({[ i := Thread (k1 (App (Val $ BarrierV n) (Val v1)));
          j := Thread (k2 (App (Val $ BarrierV n) (Val v2)));
          n := Barrier ]} ∪ ρf) _ D _ [i; j; n] [n] [(n, RBar t1 t2); (n, RBar t2 t1)] [] B).
  - exact (conj H1 (conj H2 (conj H3 H4))).
  - intros h Hh. assert (h ≠ i ∧ h ≠ j ∧ h ≠ n) as (Hh1 & Hh2 & Hh3) by set_solver.
    rewrite (b1_u3_none _ _ _ _ _ _ _ _ Hh1 Hh2 Hh3).
    rewrite (b1_u2_none _ _ _ _ _ _ Hh1 Hh2). split; [done|].
    rewrite !lookup_insert_ne by done. rewrite !lookup_delete_ne by done. done.
  - intros h. destruct (decide (h = i)) as [Hhi|Hh1]; [rewrite Hhi|].
    + rewrite b1_u2_i. rewrite lookup_insert_eq. split; eauto.
    + destruct (decide (h = j)) as [Hhj|Hh2]; [rewrite Hhj|].
      * rewrite (b1_u2_j _ _ _ _ _ Hij). rewrite lookup_insert_ne by done. rewrite lookup_insert_eq. split; eauto.
      * destruct (decide (h = n)) as [Hhn|Hh3]; [rewrite Hhn|].
        -- rewrite Hρn'.
           rewrite !lookup_insert_ne by done. rewrite HD1n. split; intros []; discriminate.
        -- rewrite (b1_u2_none _ _ _ _ _ _ Hh1 Hh2).
           rewrite !lookup_insert_ne by done. rewrite !lookup_delete_ne by done.
           pose proof (H1 h) as Hh.
           rewrite (b1_u3_none _ _ _ _ _ _ _ _ Hh1 Hh2 Hh3) in Hh. exact Hh.
  - exact HcD.
  - exact HcD'.
  - intros x Hx. simpl in Hx. set_solver.
  - intros h Hh.
    assert (h = i ∨ h = j ∨ h = n) as [Hq|[Hq|Hq]] by set_solver; rewrite Hq.
    + split.
      * intros o Δ Ho HΔ. rewrite b1_u2_i in Ho. rewrite lookup_insert_eq in HΔ.
        injection Ho as <-. injection HΔ as <-.
        split; [exact Hty_i|]. apply Permutation_nil. rewrite (Hrne i Hin), Hri. done.
      * rewrite b1_u2_i. discriminate.
    + split.
      * intros o Δ Ho HΔ. rewrite (b1_u2_j _ _ _ _ _ Hij) in Ho.
        rewrite lookup_insert_ne in HΔ by done. rewrite lookup_insert_eq in HΔ.
        injection Ho as <-. injection HΔ as <-.
        split; [exact Hty_j|]. apply Permutation_nil. rewrite (Hrne j Hjn), Hrj. done.
      * rewrite (b1_u2_j _ _ _ _ _ Hij). discriminate.
    + split.
      * intros o Δ Ho HΔ. rewrite Hρn' in Ho. discriminate.
      * intros _. exact Hrnn.
  - exact Hsp.
Qed.

(* ======== B2 ======== *)

(** ---------------- generic extraction lemmas ---------------- *)

Lemma b2_thread_info ρ D i e :
  Inv ρ D → ρ !! i = Some (Thread e) →
  ∃ Δi, D !! i = Some Δi ∧ rtyped Δi ∅ e UnitT ∧ refs_in i (all_ctx D) = [].
Proof.
  intros (H1 & H2 & H3 & H4) Hi.
  assert (is_Some (D !! i)) as [Δi HΔ] by (apply H1; rewrite Hi; eauto).
  exists Δi. split; [done|].
  by pose proof (H2 _ _ _ Hi HΔ) as [? ?].
Qed.

Lemma b2_lock_info ρ D n rc o :
  Inv ρ D → ρ !! n = Some (Lock rc o) →
  ∃ Δn, D !! n = Some Δn ∧ lock_ok rc o Δn (refs_in n (all_ctx D)).
Proof.
  intros (H1 & H2 & H3 & H4) Hi.
  assert (is_Some (D !! n)) as [Δn HΔ] by (apply H1; rewrite Hi; eauto).
  exists Δn. split; [done|].
  by pose proof (H2 _ _ _ Hi HΔ).
Qed.

Lemma b2_absent ρ D n :
  Inv ρ D → ρ !! n = None → D !! n = None ∧ refs_in n (all_ctx D) = [].
Proof.
  intros (H1 & H2 & H3 & H4) Hn. split; [|by apply H3].
  destruct (D !! n) eqn:E; [|done].
  exfalso. assert (is_Some (ρ !! n)) as [? ?] by (apply H1; rewrite E; eauto).
  congruence.
Qed.

Lemma b2_edges_absent D n :
  D !! n = None → refs_in n (all_ctx D) = [] → ∀ e, e ∈ edges D → e.1 ≠ n ∧ e.2 ≠ n.
Proof.
  intros HD Hr e He. unfold edges in He.
  apply list_elem_of_fmap in He as ([h [m r]] & -> & Hx). simpl.
  apply elem_of_all_insts in Hx as (Δ & HΔ & Hin). split.
  - intros ->. congruence.
  - intros ->. pose proof (refs_in_nil_inv _ _ Hr (n, r)) as H. apply H; [|done].
    unfold all_ctx. apply list_elem_of_fmap.
    exists (h, (n, r)). split; [done|]. apply elem_of_all_insts. eauto.
Qed.

(** replacing the context of one object *)
Lemma b2_replace D h Δ Δ' :
  D !! h = Some Δ →
  all_insts D ≡ₚ insts h Δ ++ all_insts (delete h D) ∧
  all_insts (<[h:=Δ']> D) ≡ₚ insts h Δ' ++ all_insts (delete h D).
Proof.
  intros H. split; [by apply all_insts_delete|].
  rewrite <-insert_delete_eq. apply all_insts_insert. by rewrite lookup_delete_eq.
Qed.

Lemma b2_edges_perm_app D h Δ :
  all_insts D ≡ₚ insts h Δ ++ all_insts (delete h D) →
  edges D ≡ₚ bundle h (fst <$> Δ) ++ edges (delete h D).
Proof.
  intros H. unfold edges. rewrite H, fmap_app, edges_insts. done.
Qed.

Lemma b2_ctx_perm_app D h Δ :
  all_insts D ≡ₚ insts h Δ ++ all_insts (delete h D) →
  all_ctx D ≡ₚ Δ ++ all_ctx (delete h D).
Proof.
  intros H. unfold all_ctx. rewrite H, fmap_app. by rewrite insts_ctx.
Qed.

Lemma b2_refs_other h D D' A A' B :
  all_ctx D ≡ₚ A ++ B → all_ctx D' ≡ₚ A' ++ B →
  (∀ x, x ∈ A ++ A' → x.1 ≠ h) →
  refs_in h (all_ctx D') ≡ₚ refs_in h (all_ctx D).
Proof.
  intros H1 H2 Hn. rewrite (refs_in_perm _ _ _ H1), (refs_in_perm _ _ _ H2).
  rewrite !refs_in_app.
  rewrite (refs_in_nil h A), (refs_in_nil h A'); [done| |].
  - intros x Hx. apply Hn. apply elem_of_app. by right.
  - intros x Hx. apply Hn. apply elem_of_app. by left.
Qed.

(** ---------------- lock accounting ---------------- *)

Lemma b2_split_counts (l1 l2 l3 : lockcap) : lockcap_split l1 l2 l3 →
  length (filter (λ c : lockcap, c.1 = Owner) [l2; l3]) = length (filter (λ c : lockcap, c.1 = Owner) [l1]) ∧
  length (filter (λ c : lockcap, c.1 = Client) [l2; l3]) = S (length (filter (λ c : lockcap, c.1 = Client) [l1])) ∧
  length (filter (λ c : lockcap, c.2 = Opened) [l2; l3]) = length (filter (λ c : lockcap, c.2 = Opened) [l1]).
Proof.
  destruct l1 as [o1 s1], l2 as [o2 s2], l3 as [o3 s3].
  intros [Ho Hs]. simpl in Ho, Hs.
  inversion Ho; subst; inversion Hs; subst; simpl; repeat split; reflexivity.
Qed.

Lemma b2_lock_pick rc o Δ rs c' t' rs0 :
  lock_ok rc o Δ rs → rs ≡ₚ RLock c' t' :: rs0 →
  ∃ cs', rs0 ≡ₚ (λ c, RLock c t') <$> cs' ∧
    length (filter (λ c : lockcap, c.1 = Owner) (c' :: cs')) = 1 ∧
    length (filter (λ c : lockcap, c.1 = Client) (c' :: cs')) = rc ∧
    length (filter (λ c : lockcap, c.2 = Opened) (c' :: cs')) =
      (match o with None => 1 | Some _ => 0 end) ∧
    match o with None => Δ = [] | Some v => vtyped Δ v t' end.
Proof.
  intros (t & cs & Hrs & H1 & H2 & H3 & H4) Hr.
  assert (RLock c' t' ∈ (λ c, RLock c t) <$> cs) as Hin.
  { rewrite <-Hrs, Hr. left. }
  apply list_elem_of_fmap in Hin as (c & Hc & Hcin).
  injection Hc as -> ->.
  apply elem_of_Permutation in Hcin as (cs' & Hcs).
  exists cs'. rewrite Hcs in H1, H2, H3, Hrs. 
  repeat split; try done.
  - rewrite Hr in Hrs. simpl in Hrs. by apply Permutation_cons_inv in Hrs.
Qed.

Lemma b2_lock_fork rc o Δ rs (l1 l2 l3 : lockcap) t' rs0 :
  lock_ok rc o Δ rs → rs ≡ₚ RLock l1 t' :: rs0 → lockcap_split l1 l2 l3 →
  lock_ok (S rc) o Δ (RLock l2 t' :: RLock l3 t' :: rs0).
Proof.
  intros Hl Hr Hs. destruct (b2_lock_pick _ _ _ _ _ _ _ Hl Hr) as (cs' & H0 & H1 & H2 & H3 & H4).
  destruct (b2_split_counts _ _ _ Hs) as (S1 & S2 & S3).
  exists t', (l2 :: l3 :: cs'). repeat split.
  - simpl. by rewrite H0.
  - change (l2 :: l3 :: cs') with ([l2; l3] ++ cs'). change (l1 :: cs') with ([l1] ++ cs') in H1.
    rewrite filter_app, length_app in H1 |- *. lia.
  - change (l2 :: l3 :: cs') with ([l2; l3] ++ cs'). change (l1 :: cs') with ([l1] ++ cs') in H2.
    rewrite filter_app, length_app in H2 |- *. lia.
  - change (l2 :: l3 :: cs') with ([l2; l3] ++ cs'). change (l1 :: cs') with ([l1] ++ cs') in H3.
    rewrite filter_app, length_app in H3 |- *. lia.
  - done.
Qed.

Lemma b2_lock_acq rc v Δ rs (lo : lockownership) t' rs0 :
  lock_ok rc (Some v) Δ rs → rs ≡ₚ RLock (lo,Closed) t' :: rs0 →
  vtyped Δ v t' ∧ lock_ok rc None [] (RLock (lo,Opened) t' :: rs0).
Proof.
  intros Hl Hr. destruct (b2_lock_pick _ _ _ _ _ _ _ Hl Hr) as (cs' & H0 & H1 & H2 & H3 & H4).
  split; [done|].
  exists t', ((lo,Opened) :: cs'). repeat split.
  - simpl. by rewrite H0.
  - change ((lo,Opened) :: cs') with ([(lo,Opened)] ++ cs').
    change ((lo,Closed) :: cs') with ([(lo,Closed)] ++ cs') in H1.
    rewrite filter_app, length_app in H1 |- *. rewrite <-H1. by destruct lo.
  - change ((lo,Opened) :: cs') with ([(lo,Opened)] ++ cs').
    change ((lo,Closed) :: cs') with ([(lo,Closed)] ++ cs') in H2.
    rewrite filter_app, length_app in H2 |- *. rewrite <-H2. by destruct lo.
  - change ((lo,Opened) :: cs') with ([(lo,Opened)] ++ cs').
    change ((lo,Closed) :: cs') with ([(lo,Closed)] ++ cs') in H3.
    rewrite filter_app, length_app in H3 |- *. simpl in H3 |- *. lia.
Qed.

(** ---------------- more helpers ---------------- *)

Lemma b2_ctx_insert D h Δ : D !! h = None → all_ctx (<[h:=Δ]> D) ≡ₚ Δ ++ all_ctx D.
Proof.
  intros H. unfold all_ctx. rewrite (all_insts_insert _ _ _ H), fmap_app. by rewrite insts_ctx.
Qed.

Lemma b2_edges_insert D h Δ : D !! h = None →
  edges (<[h:=Δ]> D) ≡ₚ bundle h (fst <$> Δ) ++ edges D.
Proof.
  intros H. unfold edges. rewrite (all_insts_insert _ _ _ H), fmap_app, edges_insts. done.
Qed.

Lemma b2_disj_none (m ρf : gmap nat obj) h x : m ##ₘ ρf → m !! h = Some x → ρf !! h = None.
Proof.
  intros Hd Hm. destruct (ρf !! h) as [y|] eqn:E; [|done].
  exfalso. eapply map_disjoint_spec; eauto.
Qed.

Lemma b2_bundle_app p A B : bundle p (A ++ B) = bundle p A ++ bundle p B.
Proof. unfold bundle. by rewrite fmap_app. Qed.

Lemma b2_bundle_perm p A B : A ≡ₚ B → bundle p A ≡ₚ bundle p B.
Proof. intros H. unfold bundle. by rewrite H. Qed.

Lemma b2_bundle_cons p a A : bundle p (a :: A) = (p,a) :: bundle p A.
Proof. done. Qed.

Lemma b2_sparse_perm E1 E2 : sparse E1 → E1 ≡ₚ E2 → sparse E2.
Proof. intros H1 H2. by eapply sparse_perm. Qed.

Lemma b2_mem_perm (E1 E2 : list (nat*nat)) (P : nat*nat → Prop) :
  E1 ≡ₚ E2 → (∀ e, e ∈ E1 → P e) → ∀ e, e ∈ E2 → P e.
Proof. intros H Hp e He. apply Hp. by rewrite H. Qed.

Lemma b2_ctx_replace D h Δ Δ' : D !! h = Some Δ →
  all_ctx D ≡ₚ Δ ++ all_ctx (delete h D) ∧
  all_ctx (<[h:=Δ']> D) ≡ₚ Δ' ++ all_ctx (delete h D).
Proof.
  intros H. destruct (b2_replace D h Δ Δ' H) as [H1 H2]. split.
  - by apply b2_ctx_perm_app.
  - unfold all_ctx. rewrite H2, fmap_app. by rewrite insts_ctx.
Qed.

Lemma b2_edges_replace D h Δ Δ' : D !! h = Some Δ →
  edges D ≡ₚ bundle h (fst <$> Δ) ++ edges (delete h D) ∧
  edges (<[h:=Δ']> D) ≡ₚ bundle h (fst <$> Δ') ++ edges (delete h D).
Proof.
  intros H. destruct (b2_replace D h Δ Δ' H) as [H1 H2]. split.
  - by apply b2_edges_perm_app.
  - unfold edges. rewrite H2, fmap_app, edges_insts. done.
Qed.

Lemma b2_lock_ok_perm rc o Δ rs rs' : lock_ok rc o Δ rs → rs ≡ₚ rs' → lock_ok rc o Δ rs'.
Proof.
  intros (t & cs & H1 & H2) H. exists t, cs. split; [|done]. by rewrite <-H.
Qed.

(** ---------------- NewLock ---------------- *)

Lemma inv_local_newlock v k n i ρf D :
  i ≠ n → ctx k →
  {[ i := Thread (k (NewLock (Val v))) ]} ##ₘ ρf →
  {[ i := Thread (k (Val $ LockV n)); n := Lock 0 (Some v) ]} ##ₘ ρf →
  Inv ({[ i := Thread (k (NewLock (Val v))) ]} ∪ ρf) D →
  ∃ D', Inv ({[ i := Thread (k (Val $ LockV n)); n := Lock 0 (Some v) ]} ∪ ρf) D'.
Proof.
  intros Hin Hk Hd1 Hd2 HInv.
  assert (Hρi : ({[ i := Thread (k (NewLock (Val v))) ]} ∪ ρf : gmap nat obj) !! i = Some (Thread (k (NewLock (Val v))))).
  { apply lookup_union_Some_l. apply lookup_singleton_eq. }
  assert (Hρn : ({[ i := Thread (k (NewLock (Val v))) ]} ∪ ρf : gmap nat obj) !! n = None).
  { apply lookup_union_None. split.
    - by rewrite lookup_singleton_ne.
    - apply (b2_disj_none _ _ n (Lock 0 (Some v)) Hd2). by simplify_map_eq. }
  destruct (b2_thread_info _ _ _ _ HInv Hρi) as (Δi & HDi & Hty & Hri).
  destruct (b2_absent _ _ _ HInv Hρn) as [HDn Hrn].
  destruct (ctx_rtyped_inv _ _ _ _ Hk Hty) as (Δ0 & Δk & t0 & HΔ & Hhole & Hplug).
  destruct (inv_newlock _ _ _ Hhole) as (t' & -> & Hv).
  set (Δi' := Δk ++ [(n, RLock (Owner,Closed) t')]).

  set (D' := <[n := Δ0]> (<[i := Δi']> D)).
  assert (HDn'' : (<[i := Δi']> D) !! n = None) by (by rewrite lookup_insert_ne).
  destruct (b2_ctx_replace D i Δi Δi' HDi) as [Hc0 Hc1].
  destruct (b2_edges_replace D i Δi Δi' HDi) as [He0 He1].
  assert (Hc2 : all_ctx D' ≡ₚ Δ0 ++ all_ctx (<[i := Δi']> D)) by apply b2_ctx_insert, HDn''.
  assert (He2 : edges D' ≡ₚ bundle n (fst <$> Δ0) ++ edges (<[i := Δi']> D)) by apply b2_edges_insert, HDn''.
  set (B0 := all_ctx (delete i D)) in *.
  set (R := edges (delete i D)) in *.
  set (x := (n, RLock (Owner,Closed) t')).
  set (B := Δ0 ++ Δk ++ B0).
  assert (HcD : all_ctx D ≡ₚ [] ++ B).
  { rewrite Hc0, HΔ. subst B. simpl. solve_Permutation. }
  assert (HcD' : all_ctx D' ≡ₚ [x] ++ B).
  { rewrite Hc2, Hc1. subst Δi' B. simpl. solve_Permutation. }
  assert (Hρ'i : ({[ i := Thread (k (Val $ LockV n)); n := Lock 0 (Some v) ]} ∪ ρf : gmap nat obj) !! i
     = Some (Thread (k (Val $ LockV n)))).
  { apply lookup_union_Some_l. by simplify_map_eq. }
  assert (Hρ'n : ({[ i := Thread (k (Val $ LockV n)); n := Lock 0 (Some v) ]} ∪ ρf : gmap nat obj) !! n
     = Some (Lock 0 (Some v))).
  { apply lookup_union_Some_l. by simplify_map_eq. }
  assert (HD'i : D' !! i = Some (Δi' : rctx)).
  { subst D'. rewrite lookup_insert_ne by done. by simplify_map_eq. }
  assert (HD'n : D' !! n = Some (Δ0 : rctx)).
  { subst D'. by simplify_map_eq. }
  assert (Ha : ∀ h, h ∉ [i; n] →
    ({[ i := Thread (k (Val $ LockV n)); n := Lock 0 (Some v) ]} ∪ ρf : gmap nat obj) !! h
      = ({[ i := Thread (k (NewLock (Val v))) ]} ∪ ρf : gmap nat obj) !! h ∧ D' !! h = D !! h).
  { intros h Hh.
    assert (Hhi : h ≠ i) by (intros ->; apply Hh; set_solver).
    assert (Hhn : h ≠ n) by (intros ->; apply Hh; set_solver).
    split.
    + rewrite !lookup_union. by simplify_map_eq.
    + subst D'. by simplify_map_eq. }
  assert (HB : refs_in n B = []).
  { pose proof (refs_in_perm n _ _ HcD) as H. rewrite Hrn, app_nil_l in H.
    symmetry in H. by apply Permutation_nil_r in H. }
  pose proof HInv as (_ & _ & _ & Hsp).
  exists D'.
  apply (Inv_update ({[ i := Thread (k (NewLock (Val v))) ]} ∪ ρf) ({[ i := Thread (k (Val $ LockV n)); n := Lock 0 (Some v) ]} ∪ ρf) D D' [i; n] [n] [] [x] B); try done.
  - intros h. try unfold cfg.
    destruct (decide (h = i)) as [->|Hhi]; [rewrite Hρ'i;  rewrite HD'i; split; intros _; by eexists|].
    destruct (decide (h = n)) as [->|Hhn]; [rewrite Hρ'n, HD'n; split; intros _; by eexists|].
    destruct (Ha h ltac:(set_solver)) as [H1 H2]. rewrite H1, H2.
    destruct HInv as (HI & _). apply HI.
  - intros y Hy. rewrite app_nil_l, list_elem_of_singleton in Hy. subst y. set_solver.
  - intros h Hh. try unfold cfg.
    destruct (decide (h = i)) as [->|Hhi].
    { split.
      + intros o Δ Ho HD. rewrite Hρ'i in Ho. rewrite HD'i in HD.
        injection Ho as <-. injection HD as <-. simpl. split.
        * eapply rtyped_perm.
          { apply (Hplug [x] (Val (LockV n))). apply RVal; [intros y ty H; unfold env in H; rewrite lookup_empty in H; discriminate | apply VLock]. }
          subst Δi'. solve_Permutation.
        * pose proof (b2_refs_other i D D' [] [x] B HcD HcD') as H.
          rewrite Hri in H. apply Permutation_nil_r. apply H.
          intros y Hy. rewrite app_nil_l, list_elem_of_singleton in Hy. subst y. simpl.
          by apply not_eq_sym.
      + intros Hnone. rewrite Hρ'i in Hnone. discriminate. }
    assert (h = n) as -> by set_solver.
    split.
    + intros o Δ Ho HD. rewrite Hρ'n in Ho. rewrite HD'n in HD.
      injection Ho as <-. injection HD as <-. simpl.
      assert (Hrn' : refs_in n (all_ctx D') ≡ₚ [RLock (Owner,Closed) t']).
      { rewrite (refs_in_perm n _ _ HcD'), refs_in_app, HB.
        change [x] with (x :: []). rewrite (refs_in_cons_eq n x []) by done.
        rewrite refs_in_nil; [simpl; done|]. intros z Hz. inversion Hz. }
      apply (b2_lock_ok_perm _ _ _ [RLock (Owner,Closed) t']); [|symmetry; exact Hrn'].
      exists t', [(Owner,Closed)].
      repeat split; try reflexivity. exact Hv.
    + intros Hnone. rewrite Hρ'n in Hnone. discriminate.
  - set (A0 := fst <$> Δ0). set (Ak := fst <$> Δk).
    assert (HA : fst <$> Δi ≡ₚ A0 ++ Ak) by (rewrite HΔ, fmap_app; done).
    assert (Hperm0 : edges D ≡ₚ bundle i A0 ++ (bundle i Ak ++ R)).
    { rewrite He0, (b2_bundle_perm i _ _ HA), b2_bundle_app. solve_Permutation. }
    assert (He3 : edges D' ≡ₚ bundle n A0 ++ (((i,n) :: bundle i Ak) ++ R)).
    { subst D'. rewrite b2_edges_insert by done. rewrite He1.
      subst Δi'. rewrite fmap_app, b2_bundle_app. 
      change (fst <$> [(n, RLock (Owner,Closed) t')]) with [n].
      change (bundle i [n]) with [(i,n)]. fold Ak. solve_Permutation. }
    assert (Hfresh := b2_mem_perm _ _ _ Hperm0 (b2_edges_absent D n HDn Hrn)).
    pose proof (sparse_leaf _ i n (sparse_perm _ _ Hperm0 Hsp) Hin Hfresh) as Hs1.
    assert (Hs2 : sparse (bundle i A0 ++ (((i,n) :: bundle i Ak) ++ R))).
    { eapply sparse_perm; [|exact Hs1]. solve_Permutation. }
    assert (Hadj : (i,n) ∈ ((i,n) :: bundle i Ak) ++ R) by set_solver.
    pose proof (sparse_move i n A0 _ Hs2 (or_introl Hadj)) as Hs3.
    eapply sparse_perm; [|exact Hs3]. symmetry. exact He3.
Qed.

Lemma b2_env_unr_empty : env_unr (∅ : env).
Proof. intros y ty H. unfold env in H. rewrite lookup_empty in H. discriminate. Qed.

(** ---------------- ForkLock ---------------- *)

Lemma inv_local_forklock v o k i j n refcnt ρf D :
  i ≠ j → i ≠ n → j ≠ n → ctx k →
  {[ i := Thread (k (ForkLock (Val $ LockV n) (Val v))); n := Lock refcnt o ]} ##ₘ ρf →
  {[ i := Thread (k (Val $ LockV n));
     j := Thread (App (Val v) (Val $ LockV n));
     n := Lock (S refcnt) o ]} ##ₘ ρf →
  Inv ({[ i := Thread (k (ForkLock (Val $ LockV n) (Val v))); n := Lock refcnt o ]} ∪ ρf) D →
  ∃ D', Inv ({[ i := Thread (k (Val $ LockV n));
               j := Thread (App (Val v) (Val $ LockV n));
               n := Lock (S refcnt) o ]} ∪ ρf) D'.
Proof.
  intros Hij Hin Hjn Hk Hd1 Hd2 HInv.
  set (ρ0 := {[ i := Thread (k (ForkLock (Val $ LockV n) (Val v))); n := Lock refcnt o ]} : gmap nat obj).
  set (ρ0' := {[ i := Thread (k (Val $ LockV n));
               j := Thread (App (Val v) (Val $ LockV n));
               n := Lock (S refcnt) o ]} : gmap nat obj).
  assert (Hρi : (ρ0 ∪ ρf : gmap nat obj) !! i = Some (Thread (k (ForkLock (Val $ LockV n) (Val v))))).
  { apply lookup_union_Some_l. subst ρ0. by simplify_map_eq. }
  assert (Hρn : (ρ0 ∪ ρf : gmap nat obj) !! n = Some (Lock refcnt o)).
  { apply lookup_union_Some_l. subst ρ0. by simplify_map_eq. }
  assert (Hρj : (ρ0 ∪ ρf : gmap nat obj) !! j = None).
  { apply lookup_union_None. split.
    - subst ρ0. by simplify_map_eq.
    - apply (b2_disj_none ρ0' ρf j (Thread (App (Val v) (Val $ LockV n))) Hd2). subst ρ0'. by simplify_map_eq. }
  destruct (b2_thread_info _ _ _ _ HInv Hρi) as (Δi & HDi & Hty & Hri).
  destruct (b2_lock_info _ _ _ _ _ HInv Hρn) as (Δn & HDn & Hl).
  destruct (b2_absent _ _ _ HInv Hρj) as [HDj Hrj].
  destruct (ctx_rtyped_inv _ _ _ _ Hk Hty) as (Δ0 & Δk & t0 & HΔ & Hhole & Hplug).
  destruct (inv_forklock _ _ _ _ Hhole) as (Δv & t' & l1 & l2 & l3 & HΔ0 & Hsplit & -> & Hv).
  set (x1 := (n, RLock l1 t')).
  set (x2 := (n, RLock l2 t')).
  set (x3 := (n, RLock l3 t')).
  set (Δi' := Δk ++ [x3]).
  set (Δj := Δv ++ [x2]).
  set (D' := <[j := Δj]> (<[i := Δi']> D)).
  assert (HDj'' : (<[i := Δi']> D) !! j = None) by (by rewrite lookup_insert_ne).
  destruct (b2_ctx_replace D i Δi Δi' HDi) as [Hc0 Hc1].
  destruct (b2_edges_replace D i Δi Δi' HDi) as [He0 He1].
  assert (Hc2 : all_ctx D' ≡ₚ Δj ++ all_ctx (<[i := Δi']> D)) by apply b2_ctx_insert, HDj''.
  assert (He2 : edges D' ≡ₚ bundle j (fst <$> Δj) ++ edges (<[i := Δi']> D)) by apply b2_edges_insert, HDj''.
  set (B0 := all_ctx (delete i D)) in *.
  set (R := edges (delete i D)) in *.
  set (B := Δv ++ Δk ++ B0).
  assert (HΔi : Δi ≡ₚ x1 :: Δv ++ Δk) by (rewrite HΔ, HΔ0; done).
  assert (HcD : all_ctx D ≡ₚ x1 :: B).
  { rewrite Hc0, HΔi. subst B. simpl. solve_Permutation. }
  assert (HcD' : all_ctx D' ≡ₚ x2 :: x3 :: B).
  { rewrite Hc2, Hc1. subst Δj Δi' B. simpl. solve_Permutation. }
  assert (Hρ'i : (ρ0' ∪ ρf : gmap nat obj) !! i = Some (Thread (k (Val $ LockV n)))).
  { apply lookup_union_Some_l. subst ρ0'. by simplify_map_eq. }
  assert (Hρ'j : (ρ0' ∪ ρf : gmap nat obj) !! j = Some (Thread (App (Val v) (Val $ LockV n)))).
  { apply lookup_union_Some_l. subst ρ0'. by simplify_map_eq. }
  assert (Hρ'n : (ρ0' ∪ ρf : gmap nat obj) !! n = Some (Lock (S refcnt) o)).
  { apply lookup_union_Some_l. subst ρ0'. by simplify_map_eq. }
  assert (HD'i : D' !! i = Some (Δi' : rctx)).
  { subst D'. rewrite lookup_insert_ne by done. by simplify_map_eq. }
  assert (HD'j : D' !! j = Some (Δj : rctx)).
  { subst D'. by simplify_map_eq. }
  assert (HD'n : D' !! n = Some (Δn : rctx)).
  { subst D'. rewrite lookup_insert_ne by done. rewrite lookup_insert_ne by done. done. }
  assert (Ha : ∀ h, h ∉ [i; j; n] →
    (ρ0' ∪ ρf : gmap nat obj) !! h = (ρ0 ∪ ρf : gmap nat obj) !! h ∧ D' !! h = D !! h).
  { intros h Hh.
    assert (Hhi : h ≠ i) by (intros ->; apply Hh; set_solver).
    assert (Hhj : h ≠ j) by (intros ->; apply Hh; set_solver).
    assert (Hhn : h ≠ n) by (intros ->; apply Hh; set_solver).
    split.
    + rewrite !lookup_union. subst ρ0 ρ0'. by simplify_map_eq.
    + subst D'. by simplify_map_eq. }
  pose proof HInv as (_ & _ & _ & Hsp).
  exists D'.
  apply (Inv_update (ρ0 ∪ ρf) (ρ0' ∪ ρf) D D' [i; j; n] [n] [x1] [x2; x3] B); try done.
  - intros h. try unfold cfg.
    destruct (decide (h = i)) as [->|Hhi]; [rewrite Hρ'i; rewrite HD'i; split; intros _; by eexists|].
    destruct (decide (h = j)) as [->|Hhj]; [rewrite Hρ'j; rewrite HD'j; split; intros _; by eexists|].
    destruct (decide (h = n)) as [->|Hhn]; [rewrite Hρ'n; rewrite HD'n; split; intros _; by eexists|].
    destruct (Ha h ltac:(set_solver)) as [H1 H2]. rewrite H1, H2.
    destruct HInv as (HI & _). apply HI.
  - intros y Hy. simpl in Hy. set_solver.
  - intros h Hh. try unfold cfg.
    assert (Hrefs : ∀ h', h' ≠ n → refs_in h' (all_ctx D') ≡ₚ refs_in h' (all_ctx D)).
    { intros h' Hh'. apply (b2_refs_other h' D D' [x1] [x2; x3] B).
      - rewrite HcD. done.
      - exact HcD'.
      - intros y Hy. simpl in Hy. set_solver. }
    destruct (decide (h = i)) as [->|Hhi].
    { split.
      + intros o' Δ Ho HD. rewrite Hρ'i in Ho. rewrite HD'i in HD.
        injection Ho as <-. injection HD as <-. simpl. split.
        * eapply rtyped_perm.
          { apply (Hplug [x3] (Val (LockV n))). apply RVal; [apply b2_env_unr_empty | apply VLock]. }
          subst Δi'. solve_Permutation.
        * pose proof (Hrefs i ltac:(done)) as H. rewrite Hri in H.
          apply Permutation_nil_r. exact H.
      + intros Hnone. rewrite Hρ'i in Hnone. discriminate. }
    destruct (decide (h = j)) as [->|Hhj].
    { split.
      + intros o' Δ Ho HD. rewrite Hρ'j in Ho. rewrite HD'j in HD.
        injection Ho as <-. injection HD as <-. simpl. split.
        * eapply RApp with (Δ1 := Δv) (Δ2 := [x2]) (Γ1 := ∅) (Γ2 := ∅) (t1 := LockT l2 t') (l := Lin).
          { subst Δj. done. }
          { apply env_split_empty. }
          { apply RVal; [apply b2_env_unr_empty | exact Hv]. }
          { apply RVal; [apply b2_env_unr_empty | apply VLock]. }
        * pose proof (Hrefs j ltac:(done)) as H. rewrite Hrj in H.
          apply Permutation_nil_r. exact H.
      + intros Hnone. rewrite Hρ'j in Hnone. discriminate. }
    assert (h = n) as -> by set_solver.
    split.
    + intros o' Δ Ho HD. rewrite Hρ'n in Ho. rewrite HD'n in HD.
      injection Ho as <-. injection HD as <-. simpl.
      assert (Hr1 : refs_in n (all_ctx D) ≡ₚ RLock l1 t' :: refs_in n B).
      { rewrite (refs_in_perm n _ _ HcD), refs_in_cons_eq; done. }
      assert (Hr2 : refs_in n (all_ctx D') ≡ₚ RLock l2 t' :: RLock l3 t' :: refs_in n B).
      { rewrite (refs_in_perm n _ _ HcD'), refs_in_cons_eq, refs_in_cons_eq; done. }
      apply (b2_lock_ok_perm _ _ _ (RLock l2 t' :: RLock l3 t' :: refs_in n B)); [|symmetry; exact Hr2].
      eapply b2_lock_fork; [exact Hl|exact Hr1|exact Hsplit].
    + intros Hnone. rewrite Hρ'n in Hnone. discriminate.
  - set (Av := fst <$> Δv). set (Ak := fst <$> Δk).
    assert (HA : fst <$> Δi ≡ₚ n :: Av ++ Ak) by (rewrite HΔi, fmap_cons, fmap_app; done).
    assert (Hperm0 : edges D ≡ₚ bundle i Av ++ (((i,n) :: bundle i Ak) ++ R)).
    { rewrite He0, (b2_bundle_perm i _ _ HA), b2_bundle_cons, b2_bundle_app.
      solve_Permutation. }
    assert (He3 : edges D' ≡ₚ bundle j Av ++ ((j,n) :: (((i,n) :: bundle i Ak) ++ R))).
    { subst D'. rewrite b2_edges_insert by done. rewrite He1.
      subst Δi' Δj. rewrite !fmap_app, !b2_bundle_app.
      change (fst <$> [x3]) with [n]. change (fst <$> [x2]) with [n].
      change (bundle i [n]) with [(i,n)]. change (bundle j [n]) with [(j,n)].
      fold Ak Av. solve_Permutation. }
    assert (Hfresh := b2_mem_perm _ _ _ Hperm0 (b2_edges_absent D j HDj Hrj)).
    pose proof (sparse_leaf' _ n j (sparse_perm _ _ Hperm0 Hsp) ltac:(done) Hfresh) as Hs1.
    assert (Hs2 : sparse (bundle i Av ++ ((j,n) :: (((i,n) :: bundle i Ak) ++ R)))).
    { eapply sparse_perm; [|exact Hs1]. solve_Permutation. }
    assert (Hadj : (i,n) ∈ ((j,n) :: (((i,n) :: bundle i Ak) ++ R))) by set_solver.
    pose proof (sparse_move i n Av _ Hs2 (or_introl Hadj)) as Hs3.
    assert (Hadj2 : (j,n) ∈ ((j,n) :: (((i,n) :: bundle i Ak) ++ R))) by set_solver.
    pose proof (sparse_move n j Av _ Hs3 (or_intror Hadj2)) as Hs4.
    eapply sparse_perm; [|exact Hs4]. symmetry. exact He3.
Qed.

(** ---------------- two replaced objects ---------------- *)

Lemma b2_insts2 D i n Δi Δn Δi' Δn' :
  i ≠ n → D !! i = Some Δi → D !! n = Some Δn →
  all_insts D ≡ₚ insts i Δi ++ insts n Δn ++ all_insts (delete n (delete i D)) ∧
  all_insts (<[n:=Δn']> (<[i:=Δi']> D)) ≡ₚ
    insts n Δn' ++ insts i Δi' ++ all_insts (delete n (delete i D)).
Proof.
  intros Hin HDi HDn.
  destruct (b2_replace D i Δi Δi' HDi) as [A1 A2].
  assert (HD1n : (delete i D) !! n = Some Δn) by (by rewrite lookup_delete_ne).
  destruct (b2_replace (delete i D) n Δn Δn' HD1n) as [B1 B2].
  split.
  - rewrite A1, B1. done.
  - assert (HD2n : (<[i:=Δi']> D) !! n = Some Δn) by (by rewrite lookup_insert_ne).
    destruct (b2_replace (<[i:=Δi']> D) n Δn Δn' HD2n) as [C1 C2].
    rewrite C2. rewrite delete_insert_ne by done.
    assert (HDni : (delete n D) !! i = Some Δi) by (by rewrite lookup_delete_ne).
    destruct (b2_replace (delete n D) i Δi Δi' HDni) as [E1 E2].
    rewrite E2. rewrite delete_delete. done.
Qed.

Lemma b2_two D i n Δi Δn Δi' Δn' :
  i ≠ n → D !! i = Some Δi → D !! n = Some Δn →
  all_ctx D ≡ₚ Δi ++ Δn ++ all_ctx (delete n (delete i D)) ∧
  all_ctx (<[n:=Δn']> (<[i:=Δi']> D)) ≡ₚ Δn' ++ Δi' ++ all_ctx (delete n (delete i D)) ∧
  edges D ≡ₚ bundle i (fst <$> Δi) ++ bundle n (fst <$> Δn) ++ edges (delete n (delete i D)) ∧
  edges (<[n:=Δn']> (<[i:=Δi']> D)) ≡ₚ
    bundle n (fst <$> Δn') ++ bundle i (fst <$> Δi') ++ edges (delete n (delete i D)).
Proof.
  intros Hin HDi HDn. destruct (b2_insts2 D i n Δi Δn Δi' Δn' Hin HDi HDn) as [H1 H2].
  repeat split.
  - unfold all_ctx. rewrite H1, !fmap_app, !insts_ctx. done.
  - unfold all_ctx. rewrite H2, !fmap_app, !insts_ctx. done.
  - unfold edges. rewrite H1, !fmap_app, !edges_insts. done.
  - unfold edges. rewrite H2, !fmap_app, !edges_insts. done.
Qed.

(** ---------------- Acquire ---------------- *)

Lemma inv_local_acquire v k i n refcnt ρf D :
  i ≠ n → ctx k →
  {[ i := Thread (k (Acquire (Val $ LockV n))); n := Lock refcnt (Some v) ]} ##ₘ ρf →
  {[ i := Thread (k (Val $ PairV (LockV n) v)); n := Lock refcnt None ]} ##ₘ ρf →
  Inv ({[ i := Thread (k (Acquire (Val $ LockV n))); n := Lock refcnt (Some v) ]} ∪ ρf) D →
  ∃ D', Inv ({[ i := Thread (k (Val $ PairV (LockV n) v)); n := Lock refcnt None ]} ∪ ρf) D'.
Proof.
  intros Hin Hk Hd1 Hd2 HInv.
  set (ρ0 := {[ i := Thread (k (Acquire (Val $ LockV n))); n := Lock refcnt (Some v) ]} : gmap nat obj).
  set (ρ0' := {[ i := Thread (k (Val $ PairV (LockV n) v)); n := Lock refcnt None ]} : gmap nat obj).
  assert (Hρi : (ρ0 ∪ ρf : gmap nat obj) !! i = Some (Thread (k (Acquire (Val $ LockV n))))).
  { apply lookup_union_Some_l. subst ρ0. by simplify_map_eq. }
  assert (Hρn : (ρ0 ∪ ρf : gmap nat obj) !! n = Some (Lock refcnt (Some v))).
  { apply lookup_union_Some_l. subst ρ0. by simplify_map_eq. }
  destruct (b2_thread_info _ _ _ _ HInv Hρi) as (Δi & HDi & Hty & Hri).
  destruct (b2_lock_info _ _ _ _ _ HInv Hρn) as (Δn & HDn & Hl).
  destruct (ctx_rtyped_inv _ _ _ _ Hk Hty) as (Δ0 & Δk & t0 & HΔ & Hhole & Hplug).
  destruct (inv_acquire _ _ _ Hhole) as (lo & t' & HΔ0 & ->).
  set (x1 := (n, RLock (lo,Closed) t')).
  set (x2 := (n, RLock (lo,Opened) t')).
  set (Δi' := ([x2] ++ Δn) ++ Δk).
  set (D' := <[n := ([] : rctx)]> (<[i := Δi']> D)).
  destruct (b2_two D i n Δi Δn Δi' [] Hin HDi HDn) as (Hc0 & Hc1 & He0 & He1).
  set (C0 := all_ctx (delete n (delete i D))) in *.
  set (E0 := edges (delete n (delete i D))) in *.
  set (B := Δn ++ Δk ++ C0).
  assert (HΔi : Δi ≡ₚ x1 :: Δk) by (rewrite HΔ, HΔ0; done).
  assert (HcD : all_ctx D ≡ₚ x1 :: B).
  { rewrite Hc0, HΔi. subst B. simpl. solve_Permutation. }
  assert (HcD' : all_ctx D' ≡ₚ x2 :: B).
  { subst D'. rewrite Hc1. subst Δi' B. simpl. solve_Permutation. }
  assert (Hρ'i : (ρ0' ∪ ρf : gmap nat obj) !! i = Some (Thread (k (Val $ PairV (LockV n) v)))).
  { apply lookup_union_Some_l. subst ρ0'. by simplify_map_eq. }
  assert (Hρ'n : (ρ0' ∪ ρf : gmap nat obj) !! n = Some (Lock refcnt None)).
  { apply lookup_union_Some_l. subst ρ0'. by simplify_map_eq. }
  assert (HD'i : D' !! i = Some (Δi' : rctx)).
  { subst D'. rewrite lookup_insert_ne by done. by simplify_map_eq. }
  assert (HD'n : D' !! n = Some ([] : rctx)).
  { subst D'. by simplify_map_eq. }
  assert (Ha : ∀ h, h ∉ [i; n] →
    (ρ0' ∪ ρf : gmap nat obj) !! h = (ρ0 ∪ ρf : gmap nat obj) !! h ∧ D' !! h = D !! h).
  { intros h Hh.
    assert (Hhi : h ≠ i) by (intros ->; apply Hh; set_solver).
    assert (Hhn : h ≠ n) by (intros ->; apply Hh; set_solver).
    split.
    + rewrite !lookup_union. subst ρ0 ρ0'. by simplify_map_eq.
    + subst D'. by simplify_map_eq. }
  pose proof HInv as (_ & _ & _ & Hsp).
  exists D'.
  apply (Inv_update (ρ0 ∪ ρf) (ρ0' ∪ ρf) D D' [i; n] [n] [x1] [x2] B); try done.
  - intros h. try unfold cfg.
    destruct (decide (h = i)) as [->|Hhi]; [rewrite Hρ'i; rewrite HD'i; split; intros _; by eexists|].
    destruct (decide (h = n)) as [->|Hhn]; [rewrite Hρ'n; rewrite HD'n; split; intros _; by eexists|].
    destruct (Ha h ltac:(set_solver)) as [H1 H2]. rewrite H1, H2.
    destruct HInv as (HI & _). apply HI.
  - intros y Hy. simpl in Hy. set_solver.
  - intros h Hh. try unfold cfg.
    assert (Hr1 : refs_in n (all_ctx D) ≡ₚ RLock (lo,Closed) t' :: refs_in n B).
    { rewrite (refs_in_perm n _ _ HcD), refs_in_cons_eq; done. }
    assert (Hr2 : refs_in n (all_ctx D') ≡ₚ RLock (lo,Opened) t' :: refs_in n B).
    { rewrite (refs_in_perm n _ _ HcD'), refs_in_cons_eq; done. }
    destruct (decide (h = i)) as [->|Hhi].
    { split.
      + intros o' Δ Ho HD. rewrite Hρ'i in Ho. rewrite HD'i in HD.
        injection Ho as <-. injection HD as <-. simpl. split.
        * apply (Hplug ([x2] ++ Δn) (Val (PairV (LockV n) v))).
          destruct (b2_lock_acq _ _ _ _ _ _ _ Hl Hr1) as [Hvn _].
          apply RVal; [apply b2_env_unr_empty|].
          eapply VPair; [reflexivity| apply VLock | exact Hvn].
        * apply Permutation_nil_r.
          rewrite <-Hri. apply (b2_refs_other i D D' [x1] [x2] B).
          { rewrite HcD. done. }
          { exact HcD'. }
          { intros y Hy. simpl in Hy. set_solver. }
      + intros Hnone. rewrite Hρ'i in Hnone. discriminate. }
    assert (h = n) as -> by set_solver.
    split.
    + intros o' Δ Ho HD. rewrite Hρ'n in Ho. rewrite HD'n in HD.
      injection Ho as <-. injection HD as <-. simpl.
      destruct (b2_lock_acq _ _ _ _ _ _ _ Hl Hr1) as [_ Hl'].
      apply (b2_lock_ok_perm _ _ _ (RLock (lo,Opened) t' :: refs_in n B)); [exact Hl'|].
      symmetry. exact Hr2.
    + intros Hnone. rewrite Hρ'n in Hnone. discriminate.
  - set (An := fst <$> Δn). set (Ak := fst <$> Δk).
    assert (HA : fst <$> Δi ≡ₚ n :: Ak) by (rewrite HΔi, fmap_cons; done).
    assert (Hperm0 : edges D ≡ₚ bundle n An ++ (((i,n) :: bundle i Ak) ++ E0)).
    { rewrite He0, (b2_bundle_perm i _ _ HA), b2_bundle_cons. solve_Permutation. }
    assert (He3 : edges D' ≡ₚ bundle i An ++ (((i,n) :: bundle i Ak) ++ E0)).
    { subst D'. rewrite He1. subst Δi'. rewrite !fmap_app, !b2_bundle_app.
      change (fst <$> [x2]) with [n]. change (bundle i [n]) with [(i,n)].
      change (fst <$> ([] : rctx)) with ([] : list nat). 
      change (bundle n []) with ([] : list (nat * nat)). fold An Ak. solve_Permutation. }
    assert (Hs1 := sparse_perm _ _ Hperm0 Hsp).
    assert (Hadj : (i,n) ∈ (((i,n) :: bundle i Ak) ++ E0)) by set_solver.
    pose proof (sparse_move n i An _ Hs1 (or_intror Hadj)) as Hs2.
    eapply sparse_perm; [|exact Hs2]. symmetry. exact He3.
Qed.

(* ======== B3 ======== *)

(** ---- lookups in literal maps ---- *)
Lemma b3_l2_i (i n : nat) (a b : obj) (ρf : gmap nat obj) :
  i ≠ n → ({[ i := a; n := b ]} ∪ ρf : gmap nat obj) !! i = Some a.
Proof.
  intros H. apply lookup_union_Some_l. apply lookup_insert_eq.
Qed.

Lemma b3_l2_n (i n : nat) (a b : obj) (ρf : gmap nat obj) :
  i ≠ n → ({[ i := a; n := b ]} ∪ ρf : gmap nat obj) !! n = Some b.
Proof.
  intros H. apply lookup_union_Some_l.
  rewrite lookup_insert_ne by done. apply lookup_singleton_eq.
Qed.

Lemma b3_l2_ne (i n : nat) (a b : obj) (ρf : gmap nat obj) h :
  h ≠ i → h ≠ n → ({[ i := a; n := b ]} ∪ ρf : gmap nat obj) !! h = ρf !! h.
Proof.
  intros H1 H2. rewrite lookup_union_r; [done|].
  rewrite lookup_insert_ne by done. apply lookup_singleton_ne. done.
Qed.

Lemma b3_l1_i (i : nat) (a : obj) (ρf : gmap nat obj) :
  ({[ i := a ]} ∪ ρf : gmap nat obj) !! i = Some a.
Proof. apply lookup_union_Some_l. apply lookup_singleton_eq. Qed.

Lemma b3_l1_ne (i : nat) (a : obj) (ρf : gmap nat obj) h :
  h ≠ i → ({[ i := a ]} ∪ ρf : gmap nat obj) !! h = ρf !! h.
Proof.
  intros H1. rewrite lookup_union_r; [done|].
  apply lookup_singleton_ne. done.
Qed.

(** disjointness: [ρf] does not contain the keys of a literal map *)
Lemma b3_disj_none (ρ0 ρf : gmap nat obj) n o : ρ0 ##ₘ ρf → ρ0 !! n = Some o → ρf !! n = None.
Proof.
  intros Hd H. destruct (ρf !! n) as [o'|] eqn:E; [|done].
  exfalso. eapply map_disjoint_spec; eauto.
Qed.

Lemma b3_disj2_n (i n : nat) (a b : obj) (ρf : gmap nat obj) :
  i ≠ n → {[ i := a; n := b ]} ##ₘ ρf → ρf !! n = None.
Proof.
  intros H Hd. eapply b3_disj_none; [exact Hd|]. 
  rewrite lookup_insert_ne by done. apply lookup_singleton_eq.
Qed.

(** ---- decomposition of D ---- *)
Lemma b3_split D i n Δi Δn : i ≠ n → D !! i = Some Δi → D !! n = Some Δn →
  ∃ D1, D1 !! i = None ∧ D1 !! n = None ∧ (∀ h, h ≠ i → h ≠ n → D1 !! h = D !! h) ∧
   all_insts D ≡ₚ insts i Δi ++ insts n Δn ++ all_insts D1.
Proof.
  intros Hin Hi Hn. exists (delete n (delete i D)).
  assert (Hn' : delete i D !! n = Some Δn) by (rewrite lookup_delete_ne by done; done).
  split; [|split; [|split]].
  - rewrite lookup_delete_ne by done. apply lookup_delete_eq.
  - apply lookup_delete_eq.
  - intros h H1 H2. rewrite lookup_delete_ne by done. rewrite lookup_delete_ne by done. done.
  - rewrite (all_insts_delete D i Δi Hi). rewrite (all_insts_delete _ n Δn Hn'). done.
Qed.

Lemma b3_make D1 i n Δi Δn : i ≠ n → D1 !! i = None → D1 !! n = None →
  all_insts (<[i:=Δi]> (<[n:=Δn]> D1)) ≡ₚ insts i Δi ++ insts n Δn ++ all_insts D1.
Proof.
  intros Hin Hi Hn.
  rewrite all_insts_insert.
  - rewrite all_insts_insert by done. done.
  - rewrite lookup_insert_ne by done. done.
Qed.

Lemma b3_make1 D1 i Δi : D1 !! i = None →
  all_insts (<[i:=Δi]> D1) ≡ₚ insts i Δi ++ all_insts D1.
Proof. intros Hi. by apply all_insts_insert. Qed.

Lemma b3_D2_i (D1 : gmap nat rctx) i n Δi Δn : i ≠ n → (<[i:=Δi]> (<[n:=Δn]> D1)) !! i = Some Δi.
Proof. intros. apply lookup_insert_eq. Qed.
Lemma b3_D2_n (D1 : gmap nat rctx) i n Δi Δn : i ≠ n → (<[i:=Δi]> (<[n:=Δn]> D1)) !! n = Some Δn.
Proof. intros. rewrite lookup_insert_ne by done. apply lookup_insert_eq. Qed.
Lemma b3_D2_ne (D1 : gmap nat rctx) i n Δi Δn h : h ≠ i → h ≠ n → (<[i:=Δi]> (<[n:=Δn]> D1)) !! h = D1 !! h.
Proof. intros. rewrite !lookup_insert_ne by done. done. Qed.

Lemma b3_all_ctx_3 D L1 L2 L3 : all_insts D ≡ₚ L1 ++ L2 ++ L3 →
  all_ctx D ≡ₚ (snd <$> L1) ++ (snd <$> L2) ++ (snd <$> L3).
Proof. intros H. unfold all_ctx. rewrite H. by rewrite !fmap_app. Qed.

Lemma b3_all_ctx_2 D L1 L2 : all_insts D ≡ₚ L1 ++ L2 →
  all_ctx D ≡ₚ (snd <$> L1) ++ (snd <$> L2).
Proof. intros H. unfold all_ctx. rewrite H. by rewrite !fmap_app. Qed.

Lemma b3_ctx_3 D D1 i n Δi Δn :
  all_insts D ≡ₚ insts i Δi ++ insts n Δn ++ all_insts D1 →
  all_ctx D ≡ₚ Δi ++ Δn ++ all_ctx D1.
Proof.
  intros H. rewrite (b3_all_ctx_3 _ _ _ _ H). by rewrite !insts_ctx.
Qed.

Lemma b3_ctx_2 D D1 i Δi :
  all_insts D ≡ₚ insts i Δi ++ all_insts D1 →
  all_ctx D ≡ₚ Δi ++ all_ctx D1.
Proof.
  intros H. rewrite (b3_all_ctx_2 _ _ _ H). by rewrite !insts_ctx.
Qed.

Lemma b3_edges_3 D D1 i n Δi Δn :
  all_insts D ≡ₚ insts i Δi ++ insts n Δn ++ all_insts D1 →
  edges D ≡ₚ bundle i (fst <$> Δi) ++ bundle n (fst <$> Δn) ++ edges D1.
Proof.
  intros H. unfold edges at 1. rewrite H. rewrite !fmap_app. rewrite !edges_insts. done.
Qed.

Lemma b3_edges_2 D D1 i Δi :
  all_insts D ≡ₚ insts i Δi ++ all_insts D1 →
  edges D ≡ₚ bundle i (fst <$> Δi) ++ edges D1.
Proof.
  intros H. unfold edges at 1. rewrite H. rewrite !fmap_app. rewrite !edges_insts. done.
Qed.

(** ---- extraction of object information ---- *)
Lemma b3_obj_thread ρ D i e : Inv ρ D → ρ !! i = Some (Thread e) →
  ∃ Δi, D !! i = Some Δi ∧ rtyped Δi ∅ e UnitT ∧ refs_in i (all_ctx D) = [].
Proof.
  intros (H1 & H2 & H3 & H4) Hρ.
  destruct (proj1 (H1 i) (ex_intro _ _ Hρ)) as [Δ HD].
  exists Δ. split; [done|]. exact (H2 _ _ _ Hρ HD).
Qed.

Lemma b3_obj_lock ρ D n rc o : Inv ρ D → ρ !! n = Some (Lock rc o) →
  ∃ Δn, D !! n = Some Δn ∧ lock_ok rc o Δn (refs_in n (all_ctx D)).
Proof.
  intros (H1 & H2 & H3 & H4) Hρ.
  destruct (proj1 (H1 n) (ex_intro _ _ Hρ)) as [Δ HD].
  exists Δ. split; [done|]. exact (H2 _ _ _ Hρ HD).
Qed.

Lemma b3_some_iff (ρ ρ' : gmap nat obj) (D D' : gmap nat rctx) i n :
  (∀ h, is_Some (ρ !! h) ↔ is_Some (D !! h)) →
  (∀ h, h ≠ i → h ≠ n → ρ' !! h = ρ !! h ∧ D' !! h = D !! h) →
  (is_Some (ρ' !! i) ↔ is_Some (D' !! i)) →
  (is_Some (ρ' !! n) ↔ is_Some (D' !! n)) →
  ∀ h, is_Some (ρ' !! h) ↔ is_Some (D' !! h).
Proof.
  intros H1 H2 H3 H4 h.
  destruct (decide (h = i)) as [->|Hi]; [done|].
  destruct (decide (h = n)) as [->|Hn]; [done|].
  destruct (H2 h Hi Hn) as [-> ->]. apply H1.
Qed.

Lemma b3_refs_pick n M r B : M ≡ₚ (n,r) :: B → refs_in n M ≡ₚ r :: refs_in n B.
Proof.
  intros H. rewrite (refs_in_perm _ _ _ H). rewrite refs_in_cons_eq by done. done.
Qed.

Lemma b3_lock_pick (rs B : list rty) r t cs :
  rs ≡ₚ r :: B → rs ≡ₚ (λ c, RLock c t) <$> cs →
  ∃ c cs', r = RLock c t ∧ cs ≡ₚ c :: cs' ∧ B ≡ₚ (λ c, RLock c t) <$> cs'.
Proof.
  intros H1 H2.
  assert (Hin : r ∈ (λ c, RLock c t) <$> cs).
  { rewrite <-H2, H1. apply list_elem_of_here. }
  apply list_elem_of_fmap in Hin as (c & -> & Hc).
  apply elem_of_Permutation in Hc as (cs' & Hcs).
  exists c, cs'. split; [done|]. split; [done|].
  rewrite Hcs in H2. rewrite fmap_cons in H2.
  eapply (Permutation_cons_inv (a := RLock c t)).
  transitivity rs; [symmetry; exact H1|exact H2].
Qed.

Lemma b3_len_filter_cons {A} (P : A → Prop) `{∀ x, Decision (P x)} c l :
  length (filter P (c :: l)) = (if decide (P c) then 1 else 0) + length (filter P l).
Proof. rewrite filter_cons. case_decide; simpl; lia. Qed.

Lemma b3_len_filter_perm {A} (P : A → Prop) `{∀ x, Decision (P x)} (l l' : list A) :
  l ≡ₚ l' → length (filter P l) = length (filter P l').
Proof. intros Hp. by rewrite Hp. Qed.

Lemma b3_filter_zero {A} (P : A → Prop) `{∀ x, Decision (P x)} (l : list A) :
  length (filter P l) = 0 → ∀ x, x ∈ l → ¬ P x.
Proof.
  intros Hl x Hx HP. apply nil_length_inv in Hl.
  assert (Hx' : x ∈ filter P l) by (apply list_elem_of_filter; done).
  rewrite Hl in Hx'. inversion Hx'.
Qed.

Lemma b3_refs_same h (M M' A A' B : rctx) :
  refs_in h M = [] → M ≡ₚ A ++ B → M' ≡ₚ A' ++ B →
  (∀ x, x ∈ A ++ A' → x.1 ≠ h) → refs_in h M' = [].
Proof.
  intros H0 HM HM' Hx.
  assert (E1 := refs_in_perm h _ _ HM). rewrite refs_in_app, H0 in E1.
  rewrite (refs_in_nil h A) in E1.
  2:{ intros x Hin. apply Hx. apply elem_of_app. by left. }
  simpl in E1. apply Permutation_nil in E1.
  apply Permutation_nil. symmetry. rewrite (refs_in_perm _ _ _ HM'), refs_in_app, E1.
  rewrite (refs_in_nil h A').
  2:{ intros x Hin. apply Hx. apply elem_of_app. by right. }
  done.
Qed.

Lemma b3_unr_empty : env_unr (∅ : env).
Proof. intros x t H. unfold env in *. rewrite lookup_empty in H. done. Qed.

Lemma b3_bundle_perm p (l l' : list nat) : l ≡ₚ l' → bundle p l ≡ₚ bundle p l'.
Proof. intros H. unfold bundle. by rewrite H. Qed.

Lemma b3_bundle_app p (l l' : list nat) : bundle p (l ++ l') = bundle p l ++ bundle p l'.
Proof. unfold bundle. apply fmap_app. Qed.

Lemma b3_bundle_cons p (a : nat) (l : list nat) : bundle p (a :: l) = (p,a) :: bundle p l.
Proof. done. Qed.

(** ---- Release ---- *)
Lemma inv_local_release v k i n refcnt ρf D :
  i ≠ n → ctx k →
  {[ i := Thread (k (Release (Val $ LockV n) (Val v))); n := Lock refcnt None ]} ##ₘ ρf →
  {[ i := Thread (k (Val $ LockV n)); n := Lock refcnt (Some v) ]} ##ₘ ρf →
  Inv ({[ i := Thread (k (Release (Val $ LockV n) (Val v))); n := Lock refcnt None ]} ∪ ρf) D →
  ∃ D', Inv ({[ i := Thread (k (Val $ LockV n)); n := Lock refcnt (Some v) ]} ∪ ρf) D'.
Proof.
  intros Hin Hk Hd Hd' Hinv.
  destruct (b3_obj_thread _ _ i _ Hinv (b3_l2_i _ _ _ _ _ Hin)) as (Δi & HDi & Hty & Hri).
  destruct (b3_obj_lock _ _ n _ _ Hinv (b3_l2_n _ _ _ _ _ Hin))
    as (Δn & HDn & t & cs & Hrs & Hown & Hcli & Hop & HΔn).
  simpl in Hop, HΔn. subst Δn.
  destruct (ctx_rtyped_inv _ _ _ _ Hk Hty) as (Δ0 & Δk & t0 & HΔi & Hty0 & Hplug).
  destruct (inv_release _ _ _ _ Hty0) as (Δv & lo & t' & HΔ0 & Hv & Ht0).
  destruct (b3_split D i n Δi [] Hin HDi HDn) as (D1 & HD1i & HD1n & HD1h & Hsplit).
  set (Δi' := [(n, RLock (lo,Closed) t')] ++ Δk).
  set (D' := <[i:=Δi']> (<[n:=Δv]> D1)).
  assert (Hctx : all_ctx D ≡ₚ (n, RLock (lo,Opened) t') :: (Δv ++ Δk ++ all_ctx D1)).
  { rewrite (b3_ctx_3 _ _ _ _ _ _ Hsplit), HΔi, HΔ0. simpl. solve_Permutation. }
  assert (Hctx' : all_ctx D' ≡ₚ (n, RLock (lo,Closed) t') :: (Δv ++ Δk ++ all_ctx D1)).
  { rewrite (b3_ctx_3 D' D1 i n Δi' Δv (b3_make D1 i n Δi' Δv Hin HD1i HD1n)).
    subst Δi'. simpl. solve_Permutation. }
  destruct (b3_lock_pick _ _ _ t cs (b3_refs_pick _ _ _ _ Hctx) Hrs)
    as (c & cs' & Heq & Hcs & Hcs').
  injection Heq as Hc Ht. subst c t'.
  rewrite (b3_len_filter_perm _ _ _ Hcs), b3_len_filter_cons in Hown.
  rewrite (b3_len_filter_perm _ _ _ Hcs), b3_len_filter_cons in Hcli.
  rewrite (b3_len_filter_perm _ _ _ Hcs), b3_len_filter_cons in Hop.
  simpl in Hown, Hcli, Hop.
  exists D'.
  eapply (Inv_update _ _ D D' [i; n] [n] [(n, RLock (lo,Opened) t)] [(n, RLock (lo,Closed) t)]
    (Δv ++ Δk ++ all_ctx D1) Hinv).
  - intros h Hh.
    assert (Hhi : h ≠ i) by ss. assert (Hhn : h ≠ n) by ss.
    split.
    + rewrite !b3_l2_ne by done. done.
    + subst D'. rewrite b3_D2_ne by done. apply HD1h; done.
  - eapply b3_some_iff.
    + destruct Hinv as (H1 & _). exact H1.
    + intros h Hhi Hhn. split.
      * rewrite !b3_l2_ne by done. done.
      * subst D'. rewrite b3_D2_ne by done. apply HD1h; done.
    + subst D'. rewrite ?b3_l2_i, ?b3_l2_n, ?b3_D2_i, ?b3_D2_n by done. split; intros _; eauto.
    + subst D'. rewrite ?b3_l2_i, ?b3_l2_n, ?b3_D2_i, ?b3_D2_n by done. split; intros _; eauto.
  - exact Hctx.
  - exact Hctx'.
  - intros x Hx. simpl in Hx. apply elem_of_cons in Hx as [->|Hx].
    + ss.
    + apply elem_of_cons in Hx as [->|Hx]; [ss|]. rewrite elem_of_nil in Hx. done.
  - intros h Hh.
    assert (Hh' : h = i ∨ h = n) by ss.
    destruct Hh' as [-> | ->].
    + split.
      * intros o Δ Hρ HD. rewrite b3_l2_i in Hρ by done. injection Hρ as <-.
        subst D'. rewrite b3_D2_i in HD by done. injection HD as <-.
        simpl. split.
        -- subst Δi'. apply Hplug. rewrite Ht0. apply RVal; [apply b3_unr_empty|apply VLock].
        -- eapply (b3_refs_same i _ _ [(n, RLock (lo,Opened) t)] [(n, RLock (lo,Closed) t)] (Δv ++ Δk ++ all_ctx D1)); [exact Hri|exact Hctx|exact Hctx'|].
           intros x Hx. apply elem_of_app in Hx as [Hx|Hx];
             (apply list_elem_of_singleton in Hx; subst; simpl; congruence).
      * intros Hnone. rewrite b3_l2_i in Hnone by done. discriminate.
    + split.
      * intros o Δ Hρ HD. rewrite b3_l2_n in Hρ by done. injection Hρ as <-.
        subst D'. rewrite b3_D2_n in HD by done. injection HD as <-.
        simpl. exists t, ((lo,Closed) :: cs').
        rewrite (b3_refs_pick _ _ _ _ Hctx'), Hcs'.
        repeat split.
        -- done.
        -- rewrite b3_len_filter_cons. simpl. exact Hown.
        -- rewrite b3_len_filter_cons. simpl. exact Hcli.
        -- rewrite b3_len_filter_cons. simpl. case_decide; [congruence|]. lia.
        -- exact Hv.
      * intros Hnone. rewrite b3_l2_n in Hnone by done. discriminate.
  - destruct Hinv as (_ & _ & _ & Hsp).
    assert (Hfi : (fst <$> Δi) ≡ₚ n :: ((fst <$> Δv) ++ (fst <$> Δk))).
    { rewrite HΔi, HΔ0. simpl. rewrite fmap_app. simpl. solve_Permutation. }
    assert (E : edges D ≡ₚ bundle i (fst <$> Δv) ++
                  ((i,n) :: (bundle i (fst <$> Δk) ++ edges D1))).
    { rewrite (b3_edges_3 _ _ _ _ _ _ Hsplit), (b3_bundle_perm i _ _ Hfi),
        b3_bundle_cons, b3_bundle_app. simpl. solve_Permutation. }
    pose proof (sparse_move i n (fst <$> Δv) ((i,n) :: (bundle i (fst <$> Δk) ++ edges D1))
      (sparse_perm _ _ E Hsp) (or_introl (list_elem_of_here _ _))) as Hs2.
    refine (sparse_perm _ _ _ Hs2).
    rewrite (b3_edges_3 D' D1 i n Δi' Δv (b3_make D1 i n Δi' Δv Hin HD1i HD1n)).
    assert (Hfi' : fst <$> Δi' = n :: (fst <$> Δk)) by done.
    rewrite Hfi', b3_bundle_cons. solve_Permutation.
Qed.

(** ---- Wait ---- *)
Lemma inv_local_wait v k i n ρf D :
  i ≠ n → ctx k →
  {[ i := Thread (k (Wait (Val $ LockV n))); n := Lock 0 (Some v) ]} ##ₘ ρf →
  {[ i := Thread (k (Val v)) ]} ##ₘ ρf →
  Inv ({[ i := Thread (k (Wait (Val $ LockV n))); n := Lock 0 (Some v) ]} ∪ ρf) D →
  ∃ D', Inv ({[ i := Thread (k (Val v)) ]} ∪ ρf) D'.
Proof.
  intros Hin Hk Hd Hd' Hinv.
  destruct (b3_obj_thread _ _ i _ Hinv (b3_l2_i _ _ _ _ _ Hin)) as (Δi & HDi & Hty & Hri).
  destruct (b3_obj_lock _ _ n _ _ Hinv (b3_l2_n _ _ _ _ _ Hin))
    as (Δn & HDn & t & cs & Hrs & Hown & Hcli & Hop & HΔn).
  simpl in Hop, HΔn.
  destruct (ctx_rtyped_inv _ _ _ _ Hk Hty) as (Δ0 & Δk & t0 & HΔi & Hty0 & Hplug).
  pose proof (inv_wait _ _ _ Hty0) as HΔ0.
  destruct (b3_split D i n Δi Δn Hin HDi HDn) as (D1 & HD1i & HD1n & HD1h & Hsplit).
  assert (Hρfn : ρf !! n = None) by (eapply b3_disj2_n; eauto).
  set (Δi' := Δn ++ Δk).
  set (D' := <[i:=Δi']> D1).
  assert (Hctx : all_ctx D ≡ₚ (n, RLock (Owner,Closed) t0) :: (Δk ++ Δn ++ all_ctx D1)).
  { rewrite (b3_ctx_3 _ _ _ _ _ _ Hsplit), HΔi, HΔ0. simpl. solve_Permutation. }
  assert (Hctx' : all_ctx D' ≡ₚ Δk ++ Δn ++ all_ctx D1).
  { rewrite (b3_ctx_2 D' D1 i Δi' (b3_make1 D1 i Δi' HD1i)).
    subst Δi'. solve_Permutation. }
  destruct (b3_lock_pick _ _ _ t cs (b3_refs_pick _ _ _ _ Hctx) Hrs)
    as (c & cs' & Heq & Hcs & Hcs').
  injection Heq as Hc Ht. subst c t0.
  assert (Hcs'nil : cs' = []).
  { rewrite (b3_len_filter_perm _ _ _ Hcs), b3_len_filter_cons in Hown.
    rewrite (b3_len_filter_perm _ _ _ Hcs), b3_len_filter_cons in Hcli.
    simpl in Hown, Hcli.
    destruct cs' as [|c0 cs'']; [done|]. exfalso.
    assert (Ho0 : length (filter (λ c : lockcap, c.1 = Owner) (c0 :: cs'')) = 0) by lia.
    assert (Hc0 : length (filter (λ c : lockcap, c.1 = Client) (c0 :: cs'')) = 0) by lia.
    pose proof (b3_filter_zero _ _ Ho0 c0 (list_elem_of_here _ _)) as H1.
    pose proof (b3_filter_zero _ _ Hc0 c0 (list_elem_of_here _ _)) as H2.
    destruct c0 as [[|] ?]; simpl in *; congruence. }
  subst cs'. simpl in Hcs'. symmetry in Hcs'. apply Permutation_nil in Hcs'.
  assert (HT : ∀ x, x ∈ [(n, RLock (Owner,Closed) t)] ++ ([] : rctx) → x.1 = n).
  { intros x Hx. simpl in Hx. apply elem_of_cons in Hx as [->|Hx]; [done|].
    rewrite elem_of_nil in Hx. done. }
  exists D'.
  eapply (Inv_update _ _ D D' [i; n] [n] [(n, RLock (Owner,Closed) t)] []
    (Δk ++ Δn ++ all_ctx D1) Hinv).
  - intros h Hh.
    assert (Hhi : h ≠ i) by ss. assert (Hhn : h ≠ n) by ss.
    split.
    + rewrite b3_l1_ne, b3_l2_ne by done. done.
    + subst D'. rewrite lookup_insert_ne by done. apply HD1h; done.
  - eapply b3_some_iff.
    + destruct Hinv as (H1 & _). exact H1.
    + intros h Hhi Hhn. split.
      * rewrite b3_l1_ne, b3_l2_ne by done. done.
      * subst D'. rewrite lookup_insert_ne by done. apply HD1h; done.
    + subst D'. first [ rewrite b3_l1_i, lookup_insert_eq; split; intros _; eauto | rewrite b3_l1_ne, lookup_insert_ne, Hρfn, HD1n by done; split; intros [? ?]; done ].
    + subst D'. first [ rewrite b3_l1_i, lookup_insert_eq; split; intros _; eauto | rewrite b3_l1_ne, lookup_insert_ne, Hρfn, HD1n by done; split; intros [? ?]; done ].
  - exact Hctx.
  - exact Hctx'.
  - intros x Hx. rewrite (HT x Hx). ss.
  - intros h Hh.
    assert (Hh' : h = i ∨ h = n) by ss.
    destruct Hh' as [-> | ->].
    + split.
      * intros o Δ Hρ HD. rewrite b3_l1_i in Hρ. injection Hρ as <-.
        subst D'. rewrite lookup_insert_eq in HD. injection HD as <-.
        simpl. split.
        -- subst Δi'. apply Hplug. apply RVal; [apply b3_unr_empty|exact HΔn].
        -- eapply (b3_refs_same i _ _ [(n, RLock (Owner,Closed) t)] [] (Δk ++ Δn ++ all_ctx D1));
             [exact Hri|exact Hctx|exact Hctx'|].
           intros x Hx. rewrite (HT x Hx). congruence.
      * intros Hnone. rewrite b3_l1_i in Hnone. discriminate.
    + split.
      * intros o Δ Hρ HD. rewrite b3_l1_ne, Hρfn in Hρ by done. discriminate.
      * intros _. pose proof (refs_in_perm n _ _ Hctx') as E. rewrite Hcs' in E. symmetry in E. by apply Permutation_nil in E.
  - destruct Hinv as (_ & _ & _ & Hsp).
    assert (Hfi : (fst <$> Δi) ≡ₚ n :: (fst <$> Δk)).
    { rewrite HΔi, HΔ0. simpl. done. }
    assert (E : edges D ≡ₚ bundle n (fst <$> Δn) ++
                  ((i,n) :: (bundle i (fst <$> Δk) ++ edges D1))).
    { rewrite (b3_edges_3 _ _ _ _ _ _ Hsplit), (b3_bundle_perm i _ _ Hfi),
        b3_bundle_cons. solve_Permutation. }
    pose proof (sparse_move n i (fst <$> Δn) ((i,n) :: (bundle i (fst <$> Δk) ++ edges D1))
      (sparse_perm _ _ E Hsp) (or_intror (list_elem_of_here _ _))) as Hs2.
    refine (sparse_submseteq _ _ _ Hs2).
    rewrite (b3_edges_2 D' D1 i Δi' (b3_make1 D1 i Δi' HD1i)).
    subst Δi'. rewrite fmap_app, b3_bundle_app.
    rewrite <-app_assoc. apply submseteq_app; [reflexivity|apply submseteq_cons; reflexivity].
Qed.

(** ---- Drop ---- *)
Lemma inv_local_drop o k i n refcnt ρf D :
  i ≠ n → ctx k →
  {[ i := Thread (k (Drop (Val $ LockV n))); n := Lock (S refcnt) o ]} ##ₘ ρf →
  {[ i := Thread (k (Val $ UnitV)); n := Lock refcnt o ]} ##ₘ ρf →
  Inv ({[ i := Thread (k (Drop (Val $ LockV n))); n := Lock (S refcnt) o ]} ∪ ρf) D →
  ∃ D', Inv ({[ i := Thread (k (Val $ UnitV)); n := Lock refcnt o ]} ∪ ρf) D'.
Proof.
  intros Hin Hk Hd Hd' Hinv.
  destruct (b3_obj_thread _ _ i _ Hinv (b3_l2_i _ _ _ _ _ Hin)) as (Δi & HDi & Hty & Hri).
  destruct (b3_obj_lock _ _ n _ _ Hinv (b3_l2_n _ _ _ _ _ Hin))
    as (Δn & HDn & t & cs & Hrs & Hown & Hcli & Hop & HΔn).
  destruct (ctx_rtyped_inv _ _ _ _ Hk Hty) as (Δ0 & Δk & t0 & HΔi & Hty0 & Hplug).
  destruct (inv_drop _ _ _ Hty0) as (t' & HΔ0 & Ht0).
  destruct (b3_split D i n Δi Δn Hin HDi HDn) as (D1 & HD1i & HD1n & HD1h & Hsplit).
  set (Δi' := [] ++ Δk).
  set (D' := <[i:=Δi']> (<[n:=Δn]> D1)).
  assert (Hctx : all_ctx D ≡ₚ (n, RLock (Client,Closed) t') :: (Δk ++ Δn ++ all_ctx D1)).
  { rewrite (b3_ctx_3 _ _ _ _ _ _ Hsplit), HΔi, HΔ0. simpl. solve_Permutation. }
  assert (Hctx' : all_ctx D' ≡ₚ Δk ++ Δn ++ all_ctx D1).
  { rewrite (b3_ctx_3 D' D1 i n Δi' Δn (b3_make D1 i n Δi' Δn Hin HD1i HD1n)).
    subst Δi'. done. }
  destruct (b3_lock_pick _ _ _ t cs (b3_refs_pick _ _ _ _ Hctx) Hrs)
    as (c & cs' & Heq & Hcs & Hcs').
  injection Heq as Hc Ht. subst c t'.
  rewrite (b3_len_filter_perm _ _ _ Hcs), b3_len_filter_cons in Hown.
  rewrite (b3_len_filter_perm _ _ _ Hcs), b3_len_filter_cons in Hcli.
  rewrite (b3_len_filter_perm _ _ _ Hcs), b3_len_filter_cons in Hop.
  simpl in Hown, Hcli, Hop.
  assert (HT : ∀ x, x ∈ [(n, RLock (Client,Closed) t)] ++ ([] : rctx) → x.1 = n).
  { intros x Hx. simpl in Hx. apply elem_of_cons in Hx as [->|Hx]; [done|].
    rewrite elem_of_nil in Hx. done. }
  exists D'.
  eapply (Inv_update _ _ D D' [i; n] [n] [(n, RLock (Client,Closed) t)] []
    (Δk ++ Δn ++ all_ctx D1) Hinv).
  - intros h Hh.
    assert (Hhi : h ≠ i) by ss. assert (Hhn : h ≠ n) by ss.
    split.
    + rewrite !b3_l2_ne by done. done.
    + subst D'. rewrite b3_D2_ne by done. apply HD1h; done.
  - eapply b3_some_iff.
    + destruct Hinv as (H1 & _). exact H1.
    + intros h Hhi Hhn. split.
      * rewrite !b3_l2_ne by done. done.
      * subst D'. rewrite b3_D2_ne by done. apply HD1h; done.
    + subst D'. rewrite ?b3_l2_i, ?b3_l2_n, ?b3_D2_i, ?b3_D2_n by done. split; intros _; eauto.
    + subst D'. rewrite ?b3_l2_i, ?b3_l2_n, ?b3_D2_i, ?b3_D2_n by done. split; intros _; eauto.
  - exact Hctx.
  - exact Hctx'.
  - intros x Hx. rewrite (HT x Hx). ss.
  - intros h Hh.
    assert (Hh' : h = i ∨ h = n) by ss.
    destruct Hh' as [-> | ->].
    + split.
      * intros o' Δ Hρ HD. rewrite b3_l2_i in Hρ by done. injection Hρ as <-.
        subst D'. rewrite b3_D2_i in HD by done. injection HD as <-.
        simpl. split.
        -- subst Δi'. apply Hplug. rewrite Ht0. apply RVal; [apply b3_unr_empty|apply VUnit].
        -- eapply (b3_refs_same i _ _ [(n, RLock (Client,Closed) t)] [] (Δk ++ Δn ++ all_ctx D1));
             [exact Hri|exact Hctx|exact Hctx'|].
           intros x Hx. rewrite (HT x Hx). congruence.
      * intros Hnone. rewrite b3_l2_i in Hnone by done. discriminate.
    + split.
      * intros o' Δ Hρ HD. rewrite b3_l2_n in Hρ by done. injection Hρ as <-.
        subst D'. rewrite b3_D2_n in HD by done. injection HD as <-.
        simpl. exists t, cs'.
        rewrite (refs_in_perm _ _ _ Hctx'), Hcs'.
        repeat split.
        -- done.
        -- lia.
        -- lia.
        -- lia.
        -- exact HΔn.
      * intros Hnone. rewrite b3_l2_n in Hnone by done. discriminate.
  - destruct Hinv as (_ & _ & _ & Hsp).
    assert (Hfi : (fst <$> Δi) ≡ₚ n :: (fst <$> Δk)).
    { rewrite HΔi, HΔ0. simpl. done. }
    assert (E : edges D ≡ₚ (i,n) :: (bundle i (fst <$> Δk) ++ bundle n (fst <$> Δn) ++ edges D1)).
    { rewrite (b3_edges_3 _ _ _ _ _ _ Hsplit), (b3_bundle_perm i _ _ Hfi),
        b3_bundle_cons. done. }
    assert (E' : edges D' ≡ₚ bundle i (fst <$> Δk) ++ bundle n (fst <$> Δn) ++ edges D1).
    { rewrite (b3_edges_3 D' D1 i n Δi' Δn (b3_make D1 i n Δi' Δn Hin HD1i HD1n)). done. }
    refine (sparse_submseteq _ _ _ Hsp).
    rewrite E', E. apply submseteq_cons. reflexivity.
Qed.

(* ======== BFinal ======== *)

Lemma inv_init e :
  typed ∅ e UnitT → Inv {[ 0 := Thread e ]} {[ 0 := [] ]}.
Proof.
  intros Ht. pose proof (typed_rtyped _ _ _ Ht) as Hr.
  assert (Hai : all_insts ({[ 0 := ([] : rctx) ]} : gmap nat rctx) = []).
  { unfold all_insts. rewrite map_to_list_singleton. done. }
  assert (Hr0 : ∀ h, refs_in h (all_ctx ({[ 0 := ([] : rctx) ]} : gmap nat rctx)) = []).
  { intros h. unfold all_ctx. by rewrite Hai. }
  assert (HedS : ∀ S, cnt S (edges ({[ 0 := ([] : rctx) ]} : gmap nat rctx)) = 0).
  { intros S. unfold edges. rewrite Hai. done. }
  refine (conj _ (conj _ (conj _ _))).
  - intros h. split; intros [o Ho]; apply lookup_singleton_Some in Ho as [<- _];
      eexists; apply lookup_singleton_eq.
  - intros h o Δ Ho HΔ.
    apply lookup_singleton_Some in Ho as [<- <-].
    apply lookup_singleton_Some in HΔ as [_ <-].
    simpl. split; [done|]. exact (Hr0 _).
  - intros h Hh. exact (Hr0 h).
  - intros S HS.
    refine (Nat.le_lt_trans _ 0 _ _ _).
    + exact (Nat.eq_le_incl _ _ (HedS S)).
    + destruct (decide (size S = 0)) as [H0|H0]; [|lia].
      apply size_empty_iff in H0. exfalso. clear HedS Hr0 Hai. set_solver.
Qed.

Lemma inv_step ρ ρ' D i : Inv ρ D → step i ρ ρ' → ∃ D', Inv ρ' D'.
Proof.
  intros HI Hs. inversion Hs as [ρ1 ρ1' ρf i' Hd Hd' Hl]; subst.
  inversion Hl; subst.
  - eapply inv_local_pure; eauto.
  - eapply inv_local_exit; eauto.
  - eapply inv_local_fork; eauto.
  - eapply inv_local_sync; eauto.
  - eapply inv_local_newlock; eauto.
  - eapply inv_local_forklock; eauto.
  - eapply inv_local_acquire; eauto.
  - eapply inv_local_release; eauto.
  - eapply inv_local_wait; eauto.
  - eapply inv_local_drop; eauto.
Qed.

(* ======== C ======== *)
Require Import Stdlib.Logic.Classical_Prop.

(** ---- (d) generic stepping helper ---- *)
Lemma c_can_step (ρ ρ0 ρ0' : cfg) i :
  local_step i ρ0 ρ0' → ρ0 ⊆ ρ →
  (∀ k, is_Some (ρ0' !! k) → is_Some (ρ0 !! k) ∨ ρ !! k = None) →
  can_step ρ i.
Proof.
  intros Hl Hsub Hk.
  exists (ρ0' ∪ (ρ ∖ ρ0)).
  rewrite <-(map_difference_union ρ0 ρ Hsub) at 1.
  apply Frame_step; [|  |done].
  - apply map_disjoint_sym. by apply map_disjoint_difference_l1.
  - apply map_disjoint_spec. intros k x y H1 H2.
    apply lookup_difference_Some in H2. destruct H2 as [H2 H4].
    assert (is_Some (ρ0' !! k)) as Hs by (exists x; exact H1).
    destruct (Hk k Hs) as [H3|H3].
    + destruct H3 as [z Hz]. assert (E : ρ0 !! k = None) by exact H4.
      assert (Ez : ρ0 !! k = Some z) by exact Hz. congruence.
    + assert (E : ρ !! k = None) by exact H3.
      assert (Ez : ρ !! k = Some y) by exact H2. congruence.
Qed.

Lemma c_keys (ρ ρ0 ρ0' : cfg) (J : gset nat) :
  dom ρ0' ⊆ dom ρ0 ∪ J → J ## dom ρ →
  ∀ k, is_Some (ρ0' !! k) → is_Some (ρ0 !! k) ∨ ρ !! k = None.
Proof.
  intros H1 H2 k Hk. apply elem_of_dom in Hk.
  pose proof (H1 k Hk) as H3. apply elem_of_union in H3 as [H3|H3].
  - left. by apply elem_of_dom.
  - right. apply not_elem_of_dom. ss.
Qed.

Ltac c_sub :=
  repeat (apply insert_subseteq_l; [eassumption|]);
  first [apply map_singleton_subseteq_l; eassumption | apply map_empty_subseteq].

Ltac c_keys J :=
  apply (c_keys _ _ _ J); [rewrite ?dom_insert_L, ?dom_singleton_L, ?dom_empty_L; ss|ss].

Lemma c_step_pure ρ i k e e' :
  ρ !! i = Some (Thread (k e)) → ctx k → pure_step e e' → can_step ρ i.
Proof.
  intros Hi Hk Hp. eapply c_can_step.
  - apply Pure_step; eassumption.
  - apply map_singleton_subseteq_l. exact Hi.
  - c_keys (∅ : gset nat).
Qed.

Lemma c_step_exit ρ i : ρ !! i = Some (Thread (Val UnitV)) → can_step ρ i.
Proof.
  intros Hi. eapply c_can_step.
  - apply Exit_step.
  - apply map_singleton_subseteq_l. exact Hi.
  - c_keys (∅ : gset nat).
Qed.

Lemma c_step_fork ρ i k v :
  ρ !! i = Some (Thread (k (ForkBarrier (Val v)))) → ctx k → can_step ρ i.
Proof.
  intros Hi Hk.
  set (n := fresh (dom ρ)). set (j := fresh (dom ρ ∪ {[n]})).
  assert (Hn : n ∉ dom ρ) by apply is_fresh.
  assert (Hj : j ∉ dom ρ ∪ {[n]}) by apply is_fresh.
  assert (Hi' : i ∈ dom ρ) by (apply elem_of_dom; eauto).
  eapply c_can_step.
  - apply Fork_step with (n := n) (j := j); [ss|ss|ss|done].
  - apply map_singleton_subseteq_l. exact Hi.
  - c_keys ({[n;j]} : gset nat).
Qed.

Lemma c_step_newlock ρ i k v :
  ρ !! i = Some (Thread (k (NewLock (Val v)))) → ctx k → can_step ρ i.
Proof.
  intros Hi Hk.
  set (n := fresh (dom ρ)).
  assert (Hn : n ∉ dom ρ) by apply is_fresh.
  assert (Hi' : i ∈ dom ρ) by (apply elem_of_dom; eauto).
  eapply c_can_step.
  - apply NewLock_step with (n := n); [ss|done].
  - apply map_singleton_subseteq_l. exact Hi.
  - c_keys ({[n]} : gset nat).
Qed.
Lemma c_ne_thr (ρ : cfg) h n e (o' : obj) :
  ρ !! h = Some (Thread e) → ρ !! n = Some o' → (∀ e, o' ≠ Thread e) → h ≠ n.
Proof. intros H1 H2 H3 ->. rewrite H1 in H2. inversion H2. by apply (H3 e). Qed.

Lemma c_step_sync ρ h1 h2 n k1 k2 v1 v2 :
  ρ !! h1 = Some (Thread (k1 (App (Val (BarrierV n)) (Val v1)))) →
  ρ !! h2 = Some (Thread (k2 (App (Val (BarrierV n)) (Val v2)))) →
  ρ !! n = Some Barrier → h1 ≠ h2 → ctx k1 → ctx k2 → can_step ρ n.
Proof.
  intros H1 H2 H3 Hne Hk1 Hk2.
  assert (h1 ≠ n) by (eapply c_ne_thr; [exact H1|exact H3|done]).
  assert (h2 ≠ n) by (eapply c_ne_thr; [exact H2|exact H3|done]).
  eapply c_can_step.
  - apply Sync_step with (i := h1) (j := h2) (k1 := k1) (k2 := k2) (v1 := v1) (v2 := v2); done.
  - c_sub.
  - c_keys (∅ : gset nat).
Qed.

Lemma c_step_forklock ρ h n k v rc ov :
  ρ !! h = Some (Thread (k (ForkLock (Val (LockV n)) (Val v)))) →
  ρ !! n = Some (Lock rc ov) → ctx k → can_step ρ n.
Proof.
  intros H1 H2 Hk.
  assert (h ≠ n) by (eapply c_ne_thr; [exact H1|exact H2|done]).
  set (j := fresh (dom ρ)).
  assert (Hj : j ∉ dom ρ) by apply is_fresh.
  assert (Hi' : h ∈ dom ρ) by (apply elem_of_dom; eauto).
  assert (Hn' : n ∈ dom ρ) by (apply elem_of_dom; eauto).
  eapply c_can_step.
  - apply ForkLock_step with (i := h) (j := j); [ss|done|ss|done].
  - c_sub.
  - c_keys ({[j]} : gset nat).
Qed.

Lemma c_step_acquire ρ h n k rc v :
  ρ !! h = Some (Thread (k (Acquire (Val (LockV n))))) →
  ρ !! n = Some (Lock rc (Some v)) → ctx k → can_step ρ n.
Proof.
  intros H1 H2 Hk.
  assert (h ≠ n) by (eapply c_ne_thr; [exact H1|exact H2|done]).
  eapply c_can_step.
  - apply Acquire_step with (i := h); done.
  - c_sub.
  - c_keys (∅ : gset nat).
Qed.

Lemma c_step_release ρ h n k rc v :
  ρ !! h = Some (Thread (k (Release (Val (LockV n)) (Val v)))) →
  ρ !! n = Some (Lock rc None) → ctx k → can_step ρ n.
Proof.
  intros H1 H2 Hk.
  assert (h ≠ n) by (eapply c_ne_thr; [exact H1|exact H2|done]).
  eapply c_can_step.
  - apply Release_step with (i := h); done.
  - c_sub.
  - c_keys (∅ : gset nat).
Qed.

Lemma c_step_wait ρ h n k v :
  ρ !! h = Some (Thread (k (Wait (Val (LockV n))))) →
  ρ !! n = Some (Lock 0 (Some v)) → ctx k → can_step ρ n.
Proof.
  intros H1 H2 Hk.
  assert (h ≠ n) by (eapply c_ne_thr; [exact H1|exact H2|done]).
  eapply c_can_step.
  - apply Wait_step with (i := h); done.
  - c_sub.
  - c_keys (∅ : gset nat).
Qed.

Lemma c_step_drop ρ h n k rc o :
  ρ !! h = Some (Thread (k (Drop (Val (LockV n))))) →
  ρ !! n = Some (Lock (S rc) o) → ctx k → can_step ρ n.
Proof.
  intros H1 H2 Hk.
  assert (h ≠ n) by (eapply c_ne_thr; [exact H1|exact H2|done]).
  eapply c_can_step.
  - apply Drop_step with (i := h); done.
  - c_sub.
  - c_keys (∅ : gset nat).
Qed.

(** ---- list helpers ---- *)
Lemma c_filter_mono {A} (P : A → Prop) `{∀ x, Decision (P x)} (L1 L2 : list A) :
  L1 ⊆+ L2 → filter P L1 ⊆+ filter P L2.
Proof.
  intros Hs. induction Hs.
  - done.
  - rewrite !filter_cons. case_decide; [by apply submseteq_skip|done].
  - rewrite !filter_cons. repeat case_decide; try done.
    apply submseteq_swap.
  - rewrite filter_cons. case_decide.
    + by apply submseteq_cons.
    + done.
  - etrans; eauto.
Qed.

Lemma c_filter_all {A} (P : A → Prop) `{∀ x, Decision (P x)} (L : list A) :
  (∀ x, x ∈ L → P x) → filter P L = L.
Proof.
  induction L as [|a L IH]; intros Hs; [done|].
  rewrite filter_cons. rewrite decide_True by (apply Hs; left).
  rewrite IH; [done|]. intros x Hx. apply Hs. by right.
Qed.

Lemma c_size_len (X : gset nat) : size X = length (elements X).
Proof. reflexivity. Qed.

Section inv.
Context (ρ : cfg) (D : gmap nat rctx) (HI : Inv ρ D).

Lemma c_inst_holder h n r :
  (h,(n,r)) ∈ all_insts D → ∃ Δ y, D !! h = Some Δ ∧ ρ !! h = Some y ∧ (n,r) ∈ Δ.
Proof.
  intros H. apply elem_of_all_insts in H as (Δ & H1 & H2).
  destruct HI as (Hd & _). 
  assert (is_Some (D !! h)) as Hs by (rewrite H1; done).
  apply Hd in Hs as [y Hy]. eauto.
Qed.

Lemma c_inst_ctx h n r : (h,(n,r)) ∈ all_insts D → (n,r) ∈ all_ctx D.
Proof.
  intros H. unfold all_ctx. apply list_elem_of_fmap. exists (h,(n,r)). done.
Qed.

Lemma c_inst_target h n r :
  (h,(n,r)) ∈ all_insts D → ∃ y, ρ !! n = Some y.
Proof.
  intros H. destruct (ρ !! n) as [y|] eqn:E; [eauto|exfalso].
  destruct HI as (_ & _ & H3 & _).
  pose proof (H3 n E) as H4.
  apply c_inst_ctx in H. apply elem_of_refs_in in H. rewrite H4 in H. inversion H.
Qed.

Lemma c_obj_refs h y Δ :
  ρ !! h = Some y → D !! h = Some Δ → ∀ n, n ∈ obj_refs y ↔ n ∈ (fst <$> Δ).
Proof.
  intros Hy HD n. destruct HI as (_ & H2 & _).
  pose proof (H2 h y Δ Hy HD) as Hok.
  destruct y as [e| |rc o]; simpl in *.
  - destruct Hok as [Hr _]. by eapply rtyped_refs.
  - destruct Hok as [-> _]. simpl. split; [ss|]. intros H. inversion H.
  - destruct Hok as (t & cs & _ & _ & _ & _ & Hv).
    destruct o as [v|].
    + by eapply vtyped_refs.
    + subst. simpl. split; [ss|]. intros H. inversion H.
Qed.

Lemma c_cnt_edges S :
  cnt S (edges D) = length (filter (λ x : inst, x.1 ∈ S ∧ x.2.1 ∈ S) (all_insts D)).
Proof.
  unfold cnt, edges. generalize (all_insts D) as L. induction L as [|a L IH]; [done|].
  rewrite fmap_cons. rewrite (filter_cons (λ e : nat * nat, e.1 ∈ S ∧ e.2 ∈ S)).
  rewrite (filter_cons (λ x : inst, x.1 ∈ S ∧ x.2.1 ∈ S)).
  simpl. repeat case_decide; simpl; try tauto; lia.
Qed.

Lemma c_cnt_lower (S : gset nat) (L : list inst) :
  L ⊆+ all_insts D → (∀ x, x ∈ L → x.1 ∈ S ∧ x.2.1 ∈ S) → length L ≤ cnt S (edges D).
Proof.
  intros H1 H2. rewrite c_cnt_edges.
  pose proof (c_filter_mono (λ x : inst, x.1 ∈ S ∧ x.2.1 ∈ S) _ _ H1) as H3.
  rewrite c_filter_all in H3 by done. by apply submseteq_length.
Qed.

Lemma c_uniq_L h n (L : list inst) :
  L ⊆+ all_insts D → (∀ x, x ∈ L → x.1 = h ∧ x.2.1 = n) → length L ≤ 1.
Proof.
  intros H1 H2. destruct HI as (_ & _ & _ & Hsp).
  destruct (decide (length L ≤ 1)) as [|Hn]; [done|exfalso].
  destruct (decide (h = n)) as [<-|Hne].
  - pose proof (c_cnt_lower {[h]} L H1 ltac:(intros x Hx; apply H2 in Hx; ss)) as H3.
    pose proof (Hsp {[h]} ltac:(ss)) as H4. rewrite size_singleton in H4. lia.
  - pose proof (c_cnt_lower ({[h]} ∪ {[n]}) L H1 ltac:(intros x Hx; apply H2 in Hx; ss)) as H3.
    pose proof (Hsp ({[h]} ∪ {[n]}) ltac:(ss)) as H4.
    rewrite size_union, !size_singleton in H4 by ss. lia.
Qed.

Lemma c_uniq (x y : inst) :
  x ∈ all_insts D → y ∈ all_insts D → x.1 = y.1 → x.2.1 = y.2.1 → x = y.
Proof.
  intros Hx Hy H1 H2. destruct (classic (x = y)) as [|Hne]; [done|exfalso].
  assert (Hs : [x; y] ⊆+ all_insts D).
  { apply NoDup_submseteq.
    - constructor; [intros Hin; apply list_elem_of_singleton in Hin; done|].
      constructor; [ss|constructor].
    - intros z Hz. apply elem_of_cons in Hz as [->|Hz]; [done|].
      apply list_elem_of_singleton in Hz. by subst. }
  assert (H3 : length [x; y] ≤ 1).
  { apply (c_uniq_L x.1 x.2.1 [x; y] Hs).
    intros z Hz. apply elem_of_cons in Hz as [->|Hz]; [done|].
    apply list_elem_of_singleton in Hz. subst. split; congruence. }
  simpl in H3. lia.
Qed.

Lemma c_refs_in_insts n :
  refs_in n (all_ctx D) = (λ x : inst, x.2.2) <$> filter (λ x : inst, x.2.1 = n) (all_insts D).
Proof.
  unfold refs_in, all_ctx. generalize (all_insts D) as L. induction L as [|a L IH]; [done|].
  rewrite !fmap_cons.
  rewrite (filter_cons (λ p : nat * rty, p.1 = n)).
  rewrite (filter_cons (λ x : inst, x.2.1 = n)).
  simpl. case_decide; simpl; [|done]. f_equal. exact IH.
Qed.
End inv.

(** ---- Step 2: local progress ---- *)
Definition c_A (ρ : cfg) (D : gmap nat rctx) (i j : nat) : Prop :=
  ∃ e r, ρ !! i = Some (Thread e) ∧ expr_waiting e j ∧ (i,(j,r)) ∈ all_insts D.
Definition c_B (ρ : cfg) (D : gmap nat rctx) (i j : nat) : Prop :=
  ∃ y r, ρ !! j = Some y ∧ (∀ e, y = Thread e → ¬ expr_waiting e i) ∧ (j,(i,r)) ∈ all_insts D.
Definition c_hall (ρ : cfg) (D : gmap nat rctx) (n : nat) : Prop :=
  ∀ h r, (h,(n,r)) ∈ all_insts D → ∃ e, ρ !! h = Some (Thread e) ∧ expr_waiting e n.

Lemma c_filter_pos {A} (P : A → Prop) `{∀ x, Decision (P x)} (l : list A) :
  length (filter P l) ≠ 0 → ∃ x, x ∈ l ∧ P x.
Proof.
  intros H1. destruct (filter P l) as [|x l'] eqn:E; [done|].
  assert (Hx : x ∈ filter P l) by (rewrite E; left).
  apply list_elem_of_filter in Hx. destruct Hx; eauto.
Qed.

Lemma c_filter_ne {A} (P : A → Prop) `{∀ x, Decision (P x)} (l : list A) x :
  x ∈ l → P x → length (filter P l) ≠ 0.
Proof.
  intros H1 H2. assert (Hx : x ∈ filter P l) by (apply list_elem_of_filter; done).
  destruct (filter P l); [inversion Hx|simpl; lia].
Qed.

Lemma c_ctx_inst D n r : (n,r) ∈ all_ctx D → ∃ h, (h,(n,r)) ∈ all_insts D.
Proof.
  unfold all_ctx. intros H. apply list_elem_of_fmap in H as ([h [n' r']] & H1 & H2).
  simpl in H1. inversion H1. subst. eauto.
Qed.

Section inv2.
Context (ρ : cfg) (D : gmap nat rctx) (HI : Inv ρ D).

Lemma c_thread_rt h e Δ :
  ρ !! h = Some (Thread e) → D !! h = Some Δ → rtyped Δ ∅ e UnitT.
Proof.
  intros H1 H2. destruct HI as (_ & H & _). apply (H h (Thread e) Δ H1 H2).
Qed.

Lemma c_waiting_ref Δ e t n :
  rtyped Δ ∅ e t → expr_waiting e n → ∃ r, (n,r) ∈ Δ.
Proof.
  intros H1 H2. destruct (waiting_inv Δ e t n H1 H2) as
    [(k & v & t1 & t2 & _ & _ & H)|[(k & v & c & t' & _ & _ & H)|[(k & c & t' & _ & _ & H)|
    [(k & v & c & t' & _ & _ & H)|[(k & t' & _ & _ & H)|(k & t' & _ & _ & H)]]]]]; eauto.
Qed.

Lemma c_bar_ref n :
  ρ !! n = Some Barrier → ∀ h r, (h,(n,r)) ∈ all_insts D → ∃ t1 t2, r = RBar t1 t2.
Proof.
  intros Hn h r Hi.
  assert (Hs : is_Some (D !! n)).
  { destruct HI as (Hd & _). apply Hd. rewrite Hn. done. }
  destruct Hs as [Δ HΔ].
  destruct HI as (_ & Hok & _). pose proof (Hok n Barrier Δ Hn HΔ) as (_ & t1 & t2 & Hp).
  pose proof (c_inst_ctx D _ _ _ Hi) as H1. apply elem_of_refs_in in H1.
  rewrite Hp in H1.
  apply elem_of_cons in H1 as [->|H1]; [eauto|].
  apply elem_of_cons in H1 as [->|H1]; [eauto|].
  inversion H1.
Qed.

Lemma c_nlr n h c t Δ :
  ρ !! n = Some Barrier → D !! h = Some Δ → (n, RLock c t) ∈ Δ → False.
Proof.
  intros Hn HD Hr.
  assert (Hi2 : (h,(n,RLock c t)) ∈ all_insts D) by (apply elem_of_all_insts; eauto).
  destruct (c_bar_ref n Hn h _ Hi2) as (? & ? & ?). discriminate.
Qed.

Lemma c_wait_bar n :
  ρ !! n = Some Barrier → c_hall ρ D n → ∀ h r, (h,(n,r)) ∈ all_insts D →
  ∃ k v, ctx k ∧ ρ !! h = Some (Thread (k (App (Val (BarrierV n)) (Val v)))).
Proof.
  intros Hn Hall h r Hi.
  destruct (Hall h r Hi) as (e & He & Hw).
  destruct (c_inst_holder ρ D HI h n r Hi) as (Δ & y & HD & Hy & Hr).
  assert (Hrt : rtyped Δ ∅ e UnitT) by (eapply c_thread_rt; eauto).
  destruct (waiting_inv Δ e UnitT n Hrt Hw) as
    [(k & v & t1 & t2 & Hk & -> & _)|[(k & v & c & t' & Hk & -> & H)|[(k & c & t' & Hk & -> & H)|
    [(k & v & c & t' & Hk & -> & H)|[(k & t' & Hk & -> & H)|(k & t' & Hk & -> & H)]]]]].
  - eauto.
  - exfalso; eapply c_nlr; eauto.
  - exfalso; eapply c_nlr; eauto.
  - exfalso; eapply c_nlr; eauto.
  - exfalso; eapply c_nlr; eauto.
  - exfalso; eapply c_nlr; eauto.
Qed.

Lemma c_barrier_stuck n :
  ρ !! n = Some Barrier → c_hall ρ D n → can_step ρ n.
Proof.
  intros Hn Hall.
  assert (Hs : is_Some (D !! n)).
  { destruct HI as (Hd & _). apply Hd. rewrite Hn. done. }
  destruct Hs as [Δ HΔ].
  destruct HI as (_ & Hok & _). pose proof (Hok n Barrier Δ Hn HΔ) as (_ & t1 & t2 & Hp).
  rewrite c_refs_in_insts in Hp.
  remember (filter (λ x : inst, x.2.1 = n) (all_insts D)) as T eqn:ET.
  assert (HT : T ⊆+ all_insts D).
  { rewrite ET. by apply sublist_submseteq, sublist_filter. }
  assert (Hmem : ∀ x, x ∈ T → x ∈ all_insts D ∧ x.2.1 = n).
  { intros x Hx. rewrite ET in Hx. apply list_elem_of_filter in Hx as [? ?]. done. }
  apply Permutation_length in Hp. rewrite length_fmap in Hp.
  destruct T as [|[h1 [n1 r1]] [|[h2 [n2 r2]] [|? ?]]]; simpl in Hp; try (exfalso; lia).
  destruct (Hmem (h1,(n1,r1)) ltac:(left)) as [Hi1 E1].
  destruct (Hmem (h2,(n2,r2)) ltac:(right; left)) as [Hi2 E2].
  simpl in E1, E2. subst n1 n2.
  assert (Hne : h1 ≠ h2).
  { intros ->. 
    assert (Hl : length [(h2,(n,r1)); (h2,(n,r2))] ≤ 1).
    { apply (c_uniq_L ρ D HI h2 n); [done|].
      intros x Hx. apply elem_of_cons in Hx as [->|Hx]; [done|].
      apply list_elem_of_singleton in Hx. subst. done. }
    simpl in Hl. lia. }
  destruct (c_wait_bar n Hn Hall h1 r1 Hi1) as (k1 & v1 & Hk1 & H1).
  destruct (c_wait_bar n Hn Hall h2 r2 Hi2) as (k2 & v2 & Hk2 & H2).
  exact (c_step_sync ρ h1 h2 n k1 k2 v1 v2 H1 H2 Hn Hne Hk1 Hk2).
Qed.

Lemma c_same h n c t r' Δ :
  (h,(n,RLock c t)) ∈ all_insts D → D !! h = Some Δ → (n,r') ∈ Δ → r' = RLock c t.
Proof.
  intros Hi HD Hr.
  assert (Hi2 : (h,(n,r')) ∈ all_insts D) by (apply elem_of_all_insts; eauto).
  pose proof (c_uniq ρ D HI _ _ Hi2 Hi eq_refl eq_refl) as E. by inversion E.
Qed.

Lemma c_wait_lock n h c t :
  c_hall ρ D n → (h,(n,RLock c t)) ∈ all_insts D →
  (∃ k v, ctx k ∧ ρ !! h = Some (Thread (k (ForkLock (Val (LockV n)) (Val v))))) ∨
  (c.2 = Closed ∧ ∃ k, ctx k ∧ ρ !! h = Some (Thread (k (Acquire (Val (LockV n)))))) ∨
  (c.2 = Opened ∧ ∃ k v, ctx k ∧ ρ !! h = Some (Thread (k (Release (Val (LockV n)) (Val v))))) ∨
  (c = (Owner,Closed) ∧ ∃ k, ctx k ∧ ρ !! h = Some (Thread (k (Wait (Val (LockV n)))))) ∨
  (c = (Client,Closed) ∧ ∃ k, ctx k ∧ ρ !! h = Some (Thread (k (Drop (Val (LockV n)))))).
Proof.
  intros Hall Hi.
  destruct (Hall h _ Hi) as (e & He & Hw).
  destruct (c_inst_holder ρ D HI h n _ Hi) as (Δ & y & HD & Hy & Hr).
  assert (Hrt : rtyped Δ ∅ e UnitT) by (eapply c_thread_rt; eauto).
  destruct (waiting_inv Δ e UnitT n Hrt Hw) as
    [(k & v & t1 & t2 & Hk & -> & H)|[(k & v & c0 & t' & Hk & -> & H)|[(k & c0 & t' & Hk & -> & H)|
    [(k & v & c0 & t' & Hk & -> & H)|[(k & t' & Hk & -> & H)|(k & t' & Hk & -> & H)]]]]].
  - exfalso. pose proof (c_same h n c t _ Δ Hi HD H) as E. discriminate.
  - left. eauto.
  - pose proof (c_same h n c t _ Δ Hi HD H) as E. inversion E. subst. right; left. eauto.
  - pose proof (c_same h n c t _ Δ Hi HD H) as E. inversion E. subst. right; right; left. eauto 10.
  - pose proof (c_same h n c t _ Δ Hi HD H) as E. inversion E. subst. right; right; right; left. eauto.
  - pose proof (c_same h n c t _ Δ Hi HD H) as E. inversion E. subst. right; right; right; right. eauto.
Qed.

Lemma c_lock_stuck n rc ov :
  ρ !! n = Some (Lock rc ov) → c_hall ρ D n → can_step ρ n.
Proof.
  intros Hn Hall.
  assert (Hs : is_Some (D !! n)).
  { destruct HI as (Hd & _). apply Hd. rewrite Hn. done. }
  destruct Hs as [Δ HΔ].
  destruct HI as (_ & Hok & _). pose proof (Hok n (Lock rc ov) Δ Hn HΔ) as Hlo.
  destruct Hlo as (t & cs & Hp & Ho & Hc & Hop & Hv).
  assert (Hcs : ∀ c, c ∈ cs → ∃ h, (h,(n,RLock c t)) ∈ all_insts D).
  { intros c Hc1. apply c_ctx_inst. apply elem_of_refs_in. rewrite Hp.
    apply list_elem_of_fmap. eauto. }
  destruct ov as [v|].
  - (* state Some *)
    assert (HnoOp : ∀ c, c ∈ cs → c.2 = Opened → False).
    { intros c Hc1 Hc2. exact (c_filter_ne (λ c : lockcap, c.2 = Opened) cs c Hc1 Hc2 Hop). }
    assert (Hclient : ∀ m, rc = S m → can_step ρ n).
    { intros m Hm.
      destruct (c_filter_pos (λ c : lockcap, c.1 = Client) cs ltac:(lia)) as (c & Hc1 & Hc2).
      destruct (Hcs c Hc1) as [h Hh].
      destruct (c_wait_lock n h c t Hall Hh) as
        [(k & v' & Hk & H)|[(_ & k & Hk & H)|[(Hc3 & _)|[(Hc3 & _)|(Hc3 & k & Hk & H)]]]].
      - eapply c_step_forklock; eauto.
      - eapply c_step_acquire; eauto.
      - exfalso. eapply HnoOp; [exact Hc1|exact Hc3].
      - exfalso. subst c. simpl in Hc2. discriminate.
      - rewrite Hm in Hn. eapply c_step_drop; eauto. }
    destruct (c_filter_pos (λ c : lockcap, c.1 = Owner) cs ltac:(lia)) as (c & Hc1 & Hc2).
    destruct (Hcs c Hc1) as [h Hh].
    destruct (c_wait_lock n h c t Hall Hh) as
      [(k & v' & Hk & H)|[(_ & k & Hk & H)|[(Hc3 & _)|[(Hc3 & k & Hk & H)|(Hc3 & _)]]]].
    + eapply c_step_forklock; eauto.
    + eapply c_step_acquire; eauto.
    + exfalso. eapply HnoOp; [exact Hc1|exact Hc3].
    + destruct rc as [|m].
      * eapply c_step_wait; eauto.
      * eapply Hclient; eauto.
    + exfalso. subst c. simpl in Hc2. discriminate.
  - (* state None *)
    destruct (c_filter_pos (λ c : lockcap, c.2 = Opened) cs ltac:(lia)) as (c & Hc1 & Hc2).
    destruct (Hcs c Hc1) as [h Hh].
    destruct (c_wait_lock n h c t Hall Hh) as
      [(k & v' & Hk & H)|[(Hc3 & _)|[(Hc3 & k & v' & Hk & H)|[(Hc3 & _)|(Hc3 & _)]]]].
    + eapply c_step_forklock; eauto.
    + exfalso. simpl in Hc2. congruence.
    + eapply c_step_release; eauto.
    + exfalso. subst c. simpl in Hc2. discriminate.
    + exfalso. subst c. simpl in Hc2. discriminate.
Qed.

Lemma c_local i o :
  ρ !! i = Some o → ¬ can_step ρ i → ∃ j, c_A ρ D i j ∨ c_B ρ D i j.
Proof.
  intros Hi Hns.
  destruct (classic (∃ j, c_B ρ D i j)) as [[j Hj]|HnB]; [eauto|].
  assert (Hall : c_hall ρ D i).
  { intros h r Hr.
    destruct (c_inst_holder ρ D HI h i r Hr) as (Δ & y & HD & Hy & _).
    destruct (classic (∃ e, y = Thread e ∧ expr_waiting e i)) as [(e & -> & Hw)|Hn]; [eauto|].
    exfalso. apply HnB. exists h, y, r. repeat split; [exact Hy| |exact Hr].
    intros e He Hw. apply Hn. eauto. }
  destruct o as [e| |rc ov].
  - assert (Hs : is_Some (D !! i)).
    { destruct HI as (Hd & _). apply Hd. rewrite Hi. done. }
    destruct Hs as [Δ HΔ].
    pose proof (c_thread_rt i e Δ Hi HΔ) as Hrt.
    destruct (thread_progress Δ e Hrt) as [->|[(k & e0 & e0' & Hk & -> & Hp)|[(k & v & Hk & ->)|[(k & v & Hk & ->)|(n & Hw)]]]].
    + exfalso. apply Hns. by apply c_step_exit.
    + exfalso. apply Hns. by eapply c_step_pure.
    + exfalso. apply Hns. by eapply c_step_fork.
    + exfalso. apply Hns. by eapply c_step_newlock.
    + destruct (c_waiting_ref Δ e UnitT n Hrt Hw) as [r Hr].
      exists n. left. exists e, r. repeat split; [done|done|]. apply elem_of_all_insts. eauto.
  - exfalso. apply Hns. by apply c_barrier_stuck.
  - exfalso. apply Hns. by eapply c_lock_stuck.
Qed.

Lemma c_waiting_A i j : c_A ρ D i j → waiting ρ i j.
Proof. intros (e & r & H1 & H2 & H3). left. eauto. Qed.

Lemma c_waiting_B i j : c_B ρ D i j → waiting ρ i j.
Proof.
  intros (y & r & H1 & H2 & H3). right. exists y. repeat split; [done| |done].
  destruct (c_inst_holder ρ D HI j i r H3) as (Δ & y' & HD & Hy & Hr).
  assert (y' = y) as -> by congruence.
  apply (c_obj_refs ρ D HI j y Δ H1 HD i).
  apply list_elem_of_fmap. exists (i,r). done.
Qed.
End inv2.

(** ---- Step 3: counting ---- *)
Definition c_W (ρ : cfg) (i : nat) (e : inst) : Prop :=
  (e.1 = i ∧ ∃ ei, ρ !! i = Some (Thread ei) ∧ expr_waiting ei e.2.1) ∨
  (e.2.1 = i ∧ ∀ ee, ρ !! e.1 = Some (Thread ee) → ¬ expr_waiting ee i).

Lemma c_W_inj ρ i i' e : c_W ρ i e → c_W ρ i' e → i = i'.
Proof.
  intros [(H1 & ei & H2 & H3)|(H1 & H2)] [(H4 & ei' & H5 & H6)|(H4 & H5)].
  - congruence.
  - exfalso. rewrite H1 in H5. apply (H5 ei H2). rewrite <-H4. exact H3.
  - exfalso. rewrite H4 in H2. apply (H2 ei' H5). rewrite <-H1. exact H6.
  - congruence.
Qed.

Lemma c_inj_list {A B} (P : A → B → Prop) :
  (∀ a a' b, P a b → P a' b → a = a') →
  ∀ l : list A, NoDup l → (∀ a, a ∈ l → ∃ b, P a b) →
  ∃ bs : list B, NoDup bs ∧ length bs = length l ∧ ∀ b, b ∈ bs → ∃ a, a ∈ l ∧ P a b.
Proof.
  intros Hinj. induction l as [|a l IH]; intros Hnd Hex.
  - exists []. split; [apply NoDup_nil_2|]. split; [done|]. intros b Hb. inversion Hb.
  - apply NoDup_cons in Hnd as [Hna Hnd].
    destruct (IH Hnd ltac:(intros a' Ha'; apply Hex; by right)) as (bs & H1 & H2 & H3).
    destruct (Hex a ltac:(left)) as [b Hb].
    exists (b :: bs). repeat split.
    + constructor; [|done]. intros Hin. apply H3 in Hin as (a' & Ha' & Hp).
      assert (a' = a) as -> by (eapply Hinj; eauto). done.
    + simpl. by rewrite H2.
    + intros b' Hb'. apply elem_of_cons in Hb' as [->|Hb'].
      * exists a. split; [left|done].
      * apply H3 in Hb' as (a' & Ha' & Hp). exists a'. split; [by right|done].
Qed.

Lemma c_exU (ρ : cfg) :
  ∀ L : list nat, ∃ U : gset nat, ∀ x, x ∈ U ↔ x ∈ L ∧ ¬ reachable ρ x.
Proof.
  induction L as [|a L IH].
  - exists ∅. intros x. split; [ss|]. intros [H _]. inversion H.
  - destruct IH as [U HU].
    destruct (classic (reachable ρ a)) as [Hr|Hr].
    + exists U. intros x. rewrite HU. split.
      * intros [H1 H2]. split; [by right|done].
      * intros [H1 H2]. apply elem_of_cons in H1 as [->|H1]; [done|]. done.
    + exists ({[a]} ∪ U). intros x. rewrite elem_of_union, elem_of_singleton, HU, elem_of_cons.
      split.
      * intros [->|[H1 H2]]; [split; [by left|done]|split; [by right|done]].
      * intros [[->|H1] H2]; [by left|right; done].
Qed.

Theorem c_main ρ D : Inv ρ D → fully_reachable ρ.
Proof.
  intros HI i.
  destruct (classic (inactive ρ i ∨ reachable ρ i)) as [H|Hn]; [done|exfalso].
  apply not_or_and in Hn as [Hn1 Hn2].
  destruct (c_exU ρ (elements (dom ρ))) as [U HU].
  assert (Hiu : i ∈ U).
  { apply HU. split; [|done]. apply elem_of_elements, elem_of_dom.
    destruct (ρ !! i) eqn:E; [done|]. exfalso. apply Hn1. exact E. }
  set (P := λ (i : nat) (e : inst), e ∈ all_insts D ∧ e.1 ∈ U ∧ e.2.1 ∈ U ∧ c_W ρ i e).
  assert (Hex : ∀ i, i ∈ U → ∃ e, P i e).
  { intros k Hku. pose proof Hku as Hk. apply HU in Hk as [Hk1 Hk2].
    apply elem_of_elements, elem_of_dom in Hk1 as [o Ho].
    assert (Hns : ¬ can_step ρ k) by (intros Hc; apply Hk2; by apply Can_step_reachable).
    destruct (c_local ρ D HI k o Ho Hns) as (j & [HA|HB]).
    - pose proof (c_waiting_A ρ D k j HA) as Hw.
      destruct HA as (e & r & H1 & H2 & H3).
      destruct (c_inst_target ρ D HI k j r H3) as [y Hy].
      assert (Hj : j ∈ U).
      { apply HU. split; [apply elem_of_elements, elem_of_dom; eauto|].
        intros Hr. apply Hk2. eapply Waiting_reachable; eauto. }
      exists (k,(j,r)). repeat split; [done|exact Hku|exact Hj|]. left. simpl. eauto.
    - pose proof (c_waiting_B ρ D HI k j HB) as Hw.
      destruct HB as (y & r & H1 & H2 & H3).
      assert (Hj : j ∈ U).
      { apply HU. split; [apply elem_of_elements, elem_of_dom; eauto|].
        intros Hr. apply Hk2. eapply Waiting_reachable; eauto. }
      exists (j,(k,r)). repeat split; [done|exact Hj|exact Hku|]. right. simpl.
      split; [done|]. intros ee Hee. apply (H2 ee). congruence. }
  assert (Hinj : ∀ a a' b, P a b → P a' b → a = a').
  { intros a a' b H1 H2. eapply c_W_inj; [apply H1|apply H2]. }
  destruct (c_inj_list P Hinj (elements U) (NoDup_elements U)
    ltac:(intros a Ha; apply Hex; by apply elem_of_elements)) as (bs & Hnd & Hlen & Hall).
  assert (Hsub : bs ⊆+ all_insts D).
  { apply NoDup_submseteq; [done|]. intros b Hb. apply Hall in Hb as (a & _ & H & _). exact H. }
  pose proof (c_cnt_lower D U bs Hsub ltac:(intros b Hb; apply Hall in Hb as (a & _ & _ & H1 & H2 & _); done)) as Hc.
  destruct HI as (_ & _ & _ & Hsp).
  pose proof (Hsp U ltac:(intro Hemp; rewrite Hemp in Hiu; inversion Hiu)) as Hs.
  rewrite c_size_len in Hs. lia.
Qed.

Lemma inv_fully_reachable ρ D : Inv ρ D → fully_reachable ρ.
Proof. exact (c_main ρ D). Qed.

Theorem typed_full_reachability e ρ :
  typed ∅ e UnitT -> steps {[ 0 := Thread e ]} ρ -> fully_reachable ρ.
Proof.
  intros Ht Hs.
  apply inv_init in Ht.
  assert (∀ ρ0 ρ1, rtc step' ρ0 ρ1 → (∃ D, Inv ρ0 D) → ∃ D, Inv ρ1 D) as H.
  { intros ρ0 ρ1 Hr. induction Hr as [|x y z [i Hi] _ IH]; [done|].
    intros [D HD]. apply IH. eapply inv_step; eauto. }
  destruct (H _ _ Hs ltac:(eauto)) as [D HD]. eapply inv_fully_reachable; eauto.
Qed.
