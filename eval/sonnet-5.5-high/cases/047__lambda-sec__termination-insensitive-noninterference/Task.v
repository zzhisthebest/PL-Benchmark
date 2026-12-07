From stdpp Require Import relations gmap.
From Stdlib Require Import Arith Lia FunctionalExtensionality.
From Autosubst Require Import Autosubst.
From Stdlib Require Import FunctionalExtensionality.
From Stdlib Require Import RelationClasses Morphisms.
From logrel_ifc.lambda_sec Require Export lang.
From stdpp Require Import relations.
From logrel_ifc.lambda_sec Require Export lang typing.
From logrel_ifc.lambda_sec Require Import lattice.

(* ################ part Ops ################ *)
(* ====== BEGIN OPS ====== *)

Lemma of_val_inj v1 v2 : # v1 = # v2 → v1 = v2.
Proof.
  revert v2; induction v1; intros [] H; simpl in H; try discriminate;
    inversion H; subst; f_equal; eauto.
Qed.

(* NOTE: the statement of [subst_of_val] below is FALSE for arbitrary σ, because
   [# (LamV e) = Lam e] and [(Lam e).[σ] = Lam e.[up σ]] (e.g. e = Var 1, σ = λ _, Unit).
   It is true for the identity substitution, see [subst_of_val_ids]. *)

Lemma subst_ext_ids e (σ : var → expr) : (∀ x, σ x = Var x) → e.[σ] = e.
Proof.
  revert σ; induction e; intros σ Hσ; simpl; try reflexivity;
    repeat match goal with
    | H : ∀ σ, (∀ x, σ x = Var x) → ?e.[σ] = ?e |- context [?e.[up ?σ]] =>
        rewrite (H (up σ)); [|
          intros [|x]; [reflexivity|]; unfold up; simpl; rewrite Hσ; reflexivity]
    end;
    try rewrite IHe; try rewrite IHe1; try rewrite IHe2; try rewrite IHe3; try reflexivity;
    auto.
Qed.

Lemma subst_of_val_ids v (σ : var → expr) : (∀ x, σ x = Var x) → (# v).[σ] = # v.
Proof. intros. by apply subst_ext_ids. Qed.

Lemma to_val_of_val v : to_val (# v) = Some v.
Proof. induction v; simpl; rewrite ?IHv1, ?IHv2, ?IHv; reflexivity. Qed.

Lemma of_to_val e v : to_val e = Some v → # v = e.
Proof.
  revert v; induction e; intros v H; simpl in H; try discriminate;
    simplify_option_eq; simpl; f_equal; eauto.
Qed.

Lemma head_step_not_val e σ κ e2 σ2 efs : head_step e σ κ e2 σ2 efs → to_val e = None.
Proof. intros H; inversion H; subst; reflexivity. Qed.

Lemma fill_item_val Ki e v : to_val (fill_item Ki e) = Some v → is_Some (to_val e).
Proof.
  destruct Ki; simpl; intros H; try discriminate; try (rewrite to_val_of_val in H);
    simpl in H; destruct (to_val e) eqn:E; eauto; simpl in H; try discriminate;
    try (destruct (to_val e2); discriminate).
Qed.

Lemma fill_item_val' Ki e : to_val e = None → to_val (fill_item Ki e) = None.
Proof.
  intros H. destruct (to_val (fill_item Ki e)) eqn:E; [|done].
  apply fill_item_val in E. rewrite H in E. by inversion E.
Qed.

Lemma fill_snoc K Ki e : fill (K ++ [Ki]) e = fill_item Ki (fill K e).
Proof. unfold fill. by rewrite foldl_app. Qed.

Lemma fill_app K1 K2 e : fill (K1 ++ K2) e = fill K2 (fill K1 e).
Proof. unfold fill. by rewrite foldl_app. Qed.

Lemma fill_not_val K e : to_val e = None → to_val (fill K e) = None.
Proof.
  intros H. induction K as [|Ki K IH] using rev_ind; [done|].
  rewrite fill_snoc. by apply fill_item_val'.
Qed.

Lemma head_ctx_step_val Ki e σ κ e2 σ2 efs :
  head_step (fill_item Ki e) σ κ e2 σ2 efs → is_Some (to_val e).
Proof.
  destruct Ki; simpl; intros H; inversion H; subst; simpl; eauto;
    try (rewrite to_val_of_val; eauto); try (by exists (LamV e1));
    simplify_option_eq; eauto.
Qed.

Lemma val_not_step v σ κ e2 σ2 efs : ¬ prim_step (# v) σ κ e2 σ2 efs.
Proof.
  intros [K e1' e2' H1 H2 H3].
  apply head_step_not_val in H3. apply (fill_not_val K) in H3.
  rewrite <- H1, to_val_of_val in H3. discriminate.
Qed.

Lemma fill_item_no_val_inj Ki Kj e e' :
  to_val e = None → to_val e' = None → fill_item Ki e = fill_item Kj e' → Ki = Kj ∧ e = e'.
Proof.
  intros H1 H2 H. destruct Ki, Kj; simpl in H; try discriminate; inversion H; subst;
    try (rewrite to_val_of_val in H1; discriminate);
    try (rewrite to_val_of_val in H2; discriminate);
    repeat match goal with H : # _ = # _ |- _ => apply of_val_inj in H; subst end;
    done.
Qed.

Lemma rev_case' {A} (K : list A) : K = [] ∨ ∃ K' Ki, K = K' ++ [Ki].
Proof.
  induction K as [|a K IH] using rev_ind; [by left|].
  right. eauto.
Qed.

Lemma prim_step_head e σ κ e2 σ2 efs :
  prim_step e σ κ e2 σ2 efs →
  head_step e σ κ e2 σ2 efs ∨
  ∃ Ki e0 e0', e = fill_item Ki e0 ∧ to_val e0 = None ∧ e2 = fill_item Ki e0' ∧
               prim_step e0 σ κ e0' σ2 efs.
Proof.
  intros [K e1' e2' -> -> Hh].
  destruct (rev_case' K) as [->|(K'&Ki&->)]; [by left|right].
  exists Ki, (fill K' e1'), (fill K' e2'). rewrite !fill_snoc.
  split_and!; try done.
  - by apply fill_not_val, (head_step_not_val _ _ _ _ _ _ Hh).
  - by econstructor.
Qed.

Lemma fill_item_step Ki e σ κ e2 σ2 efs :
  to_val e = None → prim_step (fill_item Ki e) σ κ e2 σ2 efs →
  ∃ e', e2 = fill_item Ki e' ∧ prim_step e σ κ e' σ2 efs.
Proof.
  intros Hn [K e1' e2' H1 H2 Hh].
  destruct (rev_case' K) as [->|(K'&Kj&->)].
  - simpl in H1. subst. exfalso. apply head_ctx_step_val in Hh.
    rewrite Hn in Hh. by inversion Hh.
  - rewrite fill_snoc in H1, H2.
    pose proof (head_step_not_val _ _ _ _ _ _ Hh) as Hv.
    apply (fill_not_val K') in Hv.
    destruct (fill_item_no_val_inj _ _ _ _ Hn Hv H1) as [<- ->].
    exists (fill K' e2'). split; [done|]. by econstructor.
Qed.

Lemma prim_step_fill_inv K e σ κ e2 σ2 efs :
  to_val e = None → prim_step (fill K e) σ κ e2 σ2 efs →
  ∃ e', e2 = fill K e' ∧ prim_step e σ κ e' σ2 efs.
Proof.
  intros Hn. revert e2.
  induction K as [|Ki K IH] using rev_ind; intros e2 Hs.
  - eauto.
  - rewrite fill_snoc in Hs.
    destruct (fill_item_step _ _ _ _ _ _ _ (fill_not_val K _ Hn) Hs) as (e'&->&Hs').
    destruct (IH _ Hs') as (e''&->&?). exists e''. by rewrite fill_snoc.
Qed.

Lemma prim_step_fill K e σ κ e2 σ2 efs :
  prim_step e σ κ e2 σ2 efs → prim_step (fill K e) σ κ (fill K e2) σ2 efs.
Proof.
  intros [K0 e1' e2' -> -> Hh]. rewrite <-!fill_app. by econstructor.
Qed.

Lemma nsteps_val k v σ v' σ' : nsteps pstep k (# v, σ) (# v', σ') → k = 0 ∧ v' = v ∧ σ' = σ.
Proof.
  intros H. inversion H; subst.
  - repeat split; by apply of_val_inj.
  - exfalso. eapply val_not_step. eauto.
Qed.

Lemma nsteps_fill K n e σ e' σ' :
  nsteps pstep n (e, σ) (e', σ') → nsteps pstep n (fill K e, σ) (fill K e', σ').
Proof.
  revert e σ. induction n as [|n IH]; intros e σ H.
  - inversion H; subst. constructor.
  - inversion H as [|n0 x y z Hs Hr]; subst. destruct y as [e1 σ1]. simpl in Hs.
    econstructor; [|by apply IH]. simpl. by apply prim_step_fill.
Qed.

Lemma nsteps_bind K n e σ v σ' :
  nsteps pstep n (fill K e, σ) (# v, σ') →
  ∃ n1 n2 v1 σ1, n = n1 + n2 ∧ nsteps pstep n1 (e, σ) (# v1, σ1) ∧
                 nsteps pstep n2 (fill K (# v1), σ1) (# v, σ').
Proof.
  revert e σ. induction n as [n IH] using lt_wf_ind; intros e σ H.
  destruct (to_val e) as [v1|] eqn:Hv.
  - apply of_to_val in Hv. subst e. exists 0, n, v1, σ. split_and!; [done|constructor|done].
  - inversion H as [|n' x y z Hs Hr]; subst.
    + exfalso. apply (fill_not_val K) in Hv. rewrite H2, to_val_of_val in Hv. discriminate.
    + simpl in Hs. destruct y as [e2 σ2]. simpl in Hs.
      destruct (prim_step_fill_inv _ _ _ _ _ _ _ Hv Hs) as (e'&->&Hs').
      destruct (IH n' ltac:(lia) _ _ Hr) as (n1&n2&v1&σ1&->&H1&H2).
      exists (S n1), n2, v1, σ1. split_and!; [done| |done].
      econstructor; [|exact H1]. exact Hs'.
Qed.

(* a pure (state-independent, deterministic) step *)
Definition pure_step (e e' : expr) : Prop :=
  (∀ σ, prim_step e σ [] e' σ []) ∧
  (∀ σ κ e2 σ2 efs, prim_step e σ κ e2 σ2 efs → e2 = e' ∧ σ2 = σ).

Lemma pure_step_not_val e e' v : pure_step e e' → e ≠ # v.
Proof.
  intros [H _] ->. eapply val_not_step. apply (H ∅).
Qed.

Lemma nsteps_pure e e' k σ v σ' :
  pure_step e e' → nsteps pstep k (e, σ) (# v, σ') →
  ∃ k', k = S k' ∧ nsteps pstep k' (e', σ) (# v, σ').
Proof.
  intros Hp H. inversion H as [|k0 x y z Hs Hr]; subst.
  - exfalso. by eapply pure_step_not_val.
  - destruct y as [e2 σ2]. simpl in Hs.
    destruct Hp as [_ Hd].
    destruct (Hd _ _ _ _ _ Hs) as [-> ->]. eauto.
Qed.

(* if the term is not of the form fill_item Ki e0 with e0 a non-value, any step is a head step *)
Lemma prim_step_is_head e σ κ e2 σ2 efs :
  (∀ Ki X, to_val X = None → e ≠ fill_item Ki X) →
  prim_step e σ κ e2 σ2 efs → head_step e σ κ e2 σ2 efs.
Proof.
  intros Hn Hs. destruct (prim_step_head _ _ _ _ _ _ Hs) as [?|(Ki&e0&e0'&H1&H2&_)]; [done|].
  exfalso. by eapply Hn.
Qed.

Ltac noctx :=
  intros Ki X Hn Hq; destruct Ki; simpl in Hq; try discriminate; inversion Hq; subst;
  first [rewrite to_val_of_val in Hn | simpl in Hn]; discriminate.

(* a pure step: head-reducing, with no non-value subterm context *)
Lemma pure_of_head e e' :
  (∀ Ki X, to_val X = None → e ≠ fill_item Ki X) →
  (∀ σ, head_step e σ [] e' σ []) →
  (∀ σ κ e2 σ2 efs, head_step e σ κ e2 σ2 efs → e2 = e' ∧ σ2 = σ) →
  pure_step e e'.
Proof.
  intros Hn H1 H2. split.
  - intros σ. apply (Ectx_step _ _ _ _ _ _ [] e e' eq_refl eq_refl). apply H1.
  - intros σ κ e2 σ2 efs Hs. eapply H2. apply prim_step_is_head; [exact Hn|exact Hs].
Qed.

Lemma pure_beta b v : pure_step (App (Lam b) (# v)) b.[# v/].
Proof.
  apply pure_of_head; [noctx| |].
  - intros. econstructor. apply to_val_of_val.
  - intros σ κ e2 σ2 efs H. inversion H; subst. done.
Qed.
Lemma pure_tbeta e : pure_step (TApp (TLam e)) e.
Proof.
  apply pure_of_head; [noctx| |].
  - intros. constructor.
  - intros σ κ e2 σ2 efs H. inversion H; subst. done.
Qed.
Lemma pure_lbeta e : pure_step (TLApp (TLLam e)) e.
Proof.
  apply pure_of_head; [noctx| |].
  - intros. constructor.
  - intros σ κ e2 σ2 efs H. inversion H; subst. done.
Qed.
Lemma pure_letin v e : pure_step (LetIn (# v) e) e.[# v/].
Proof.
  apply pure_of_head; [noctx| |].
  - intros. econstructor. apply to_val_of_val.
  - intros σ κ e2 σ2 efs H. inversion H; subst. done.
Qed.
Lemma pure_seq v e : pure_step (Seq (# v) e) e.
Proof.
  apply pure_of_head; [noctx| |].
  - intros. econstructor. apply to_val_of_val.
  - intros σ κ e2 σ2 efs H. inversion H; subst. done.
Qed.
Lemma pure_binop op n1 n2 :
  pure_step (BinOp op (# (NatV n1)) (# (NatV n2))) (# (binop_eval op n1 n2)).
Proof.
  apply pure_of_head; [noctx| |].
  - intros. constructor.
  - intros σ κ e2 σ2 efs H. simpl in H. inversion H; subst. done.
Qed.
Lemma pure_if b e1 e2 : pure_step (If (# (BoolV b)) e1 e2) (if b then e1 else e2).
Proof.
  apply pure_of_head; [noctx| |].
  - intros. destruct b; constructor.
  - intros σ κ e2' σ2 efs H. simpl in H. inversion H; subst; done.
Qed.
Lemma pure_proj1 a b : pure_step (Proj1 (# (PairV a b))) (# a).
Proof.
  apply pure_of_head.
  - intros Ki X Hn H. destruct Ki; simpl in H; try discriminate; inversion H; subst.
    simpl in Hn. rewrite !to_val_of_val in Hn. simpl in Hn. discriminate.
  - intros. simpl. econstructor; apply to_val_of_val.
  - intros σ κ e2 σ2 efs H. simpl in H. inversion H; subst.
    rewrite !to_val_of_val in *. simplify_eq. done.
Qed.
Lemma pure_proj2 a b : pure_step (Proj2 (# (PairV a b))) (# b).
Proof.
  apply pure_of_head.
  - intros Ki X Hn H. destruct Ki; simpl in H; try discriminate; inversion H; subst.
    simpl in Hn. rewrite !to_val_of_val in Hn. simpl in Hn. discriminate.
  - intros. simpl. econstructor; apply to_val_of_val.
  - intros σ κ e2 σ2 efs H. simpl in H. inversion H; subst.
    rewrite !to_val_of_val in *. simplify_eq. done.
Qed.
Lemma pure_case_l v e1 e2 : pure_step (Case (# (InjLV v)) e1 e2) e1.[# v/].
Proof.
  apply pure_of_head.
  - intros Ki X Hn H. destruct Ki; simpl in H; try discriminate; inversion H; subst.
    simpl in Hn. rewrite !to_val_of_val in Hn. simpl in Hn. discriminate.
  - intros. simpl. econstructor; apply to_val_of_val.
  - intros σ κ e2' σ2 efs H. simpl in H. inversion H; subst. done.
Qed.
Lemma pure_case_r v e1 e2 : pure_step (Case (# (InjRV v)) e1 e2) e2.[# v/].
Proof.
  apply pure_of_head.
  - intros Ki X Hn H. destruct Ki; simpl in H; try discriminate; inversion H; subst.
    simpl in Hn. rewrite !to_val_of_val in Hn. simpl in Hn. discriminate.
  - intros. simpl. econstructor; apply to_val_of_val.
  - intros σ κ e2' σ2 efs H. simpl in H. inversion H; subst. done.
Qed.
Lemma pure_unpack v e : pure_step (Unpack (# (PackV v)) e) e.[# v/].
Proof.
  apply pure_of_head.
  - intros Ki X Hn H. destruct Ki; simpl in H; try discriminate; inversion H; subst.
    simpl in Hn. rewrite !to_val_of_val in Hn. simpl in Hn. discriminate.
  - intros. simpl. econstructor; apply to_val_of_val.
  - intros σ κ e2 σ2 efs H. simpl in H. inversion H; subst. done.
Qed.
Lemma pure_unfold v : pure_step (Unfold (# (FoldV v))) (# v).
Proof.
  apply pure_of_head.
  - intros Ki X Hn H. destruct Ki; simpl in H; try discriminate; inversion H; subst.
    simpl in Hn. rewrite !to_val_of_val in Hn. simpl in Hn. discriminate.
  - intros. simpl. econstructor; apply to_val_of_val.
  - intros σ κ e2 σ2 efs H. simpl in H. inversion H; subst. done.
Qed.

(* state-dependent redexes: full run of the redex applied to values *)
Lemma nsteps_alloc k v σ v' σ' :
  nsteps pstep k (Alloc (# v), σ) (# v', σ') →
  ∃ l, k = 1 ∧ σ !! l = None ∧ v' = LocV l ∧ σ' = <[l := v]> σ.
Proof.
  intros H. inversion H as [|k0 x y z Hs Hr]; subst.
  - destruct v'; discriminate.
  - destruct y as [e2 σ2]. simpl in Hs.
    assert (Hh : head_step (Alloc (# v)) σ [] e2 σ2 []).
    { apply prim_step_is_head; [noctx|done]. }
    inversion Hh; subst.
    rewrite to_val_of_val in H1; simplify_eq.
    change (Loc l) with (# (LocV l)) in Hr.
    apply nsteps_val in Hr as (->&->&->). exists l. done.
Qed.
Lemma nsteps_store k l v σ v' σ' :
  nsteps pstep k (Store (# (LocV l)) (# v), σ) (# v', σ') →
  k = 1 ∧ is_Some (σ !! l) ∧ v' = UnitV ∧ σ' = <[l := v]> σ.
Proof.
  intros H. inversion H as [|k0 x y z Hs Hr]; subst.
  - destruct v'; discriminate.
  - destruct y as [e2 σ2]. simpl in Hs.
    assert (Hh : head_step (Store (# (LocV l)) (# v)) σ [] e2 σ2 []).
    { apply prim_step_is_head; [noctx|done]. }
    simpl in Hh. inversion Hh; subst.
    repeat match goal with H : to_val (# _) = Some _ |- _ => rewrite to_val_of_val in H; simplify_eq end.
    change Unit with (# UnitV) in Hr.
    apply nsteps_val in Hr as (->&->&->). done.
Qed.
Lemma nsteps_load k l σ v' σ' :
  nsteps pstep k (Load (# (LocV l)), σ) (# v', σ') →
  k = 1 ∧ σ !! l = Some v' ∧ σ' = σ.
Proof.
  intros H. inversion H as [|k0 x y z Hs Hr]; subst.
  - destruct v'; discriminate.
  - destruct y as [e2 σ2]. simpl in Hs.
    assert (Hh : head_step (Load (# (LocV l))) σ [] e2 σ2 []).
    { apply prim_step_is_head; [noctx|done]. }
    simpl in Hh. inversion Hh; subst.
    apply nsteps_val in Hr as (->&->&->). done.
Qed.

(* ====== END OPS ====== *)

Instance SubstLemmas_expr_global : SubstLemmas expr.
Proof. derive_SubstLemmas. Qed.

(* ################ part Lat ################ *)
(* ====== BEGIN LAT ====== *)
Section lat.
Context `{SecurityLattice label}.
#[local] Instance lat_eqv_inst : Equivalence (≡@{label}) := lat_equiv_equiv.

Lemma ord_refl (a : label) : a ⊑ a.
Proof. unfold order. apply join_idempotent. Qed.
Lemma ord_trans (a b c : label) : a ⊑ b → b ⊑ c → a ⊑ c.
Proof.
  unfold order. intros H1 H2.
  assert (E : a ⊔ c ≡ a ⊔ (b ⊔ c)) by (apply join_proper; [reflexivity | symmetry; exact H2]).
  etransitivity; [exact E|].
  etransitivity; [apply join_associative|].
  etransitivity; [apply join_proper; [exact H1|reflexivity]|exact H2].
Qed.
Lemma ord_join_l (a b : label) : a ⊑ join a b.
Proof.
  unfold order.
  etransitivity; [apply join_associative|].
  apply join_proper; [apply join_idempotent|reflexivity].
Qed.
Lemma ord_join_r (a b : label) : b ⊑ join a b.
Proof.
  unfold order.
  etransitivity; [apply join_proper; [reflexivity|apply join_commutative]|].
  etransitivity; [apply join_associative|].
  etransitivity; [apply join_proper; [apply join_idempotent|reflexivity]|].
  apply join_commutative.
Qed.
Lemma ord_join_iff (a b c : label) : join a b ⊑ c ↔ a ⊑ c ∧ b ⊑ c.
Proof.
  split.
  - intros H1. split; [apply (ord_trans _ (join a b)); [apply ord_join_l|exact H1]|apply (ord_trans _ (join a b)); [apply ord_join_r|exact H1]].
  - intros [H1 H2]. unfold order in *.
    etransitivity; [symmetry; apply join_associative|].
    etransitivity; [apply join_proper; [reflexivity|exact H2]|exact H1].
Qed.
Lemma ord_bot (a : label) : bot ⊑ a.
Proof. unfold order. apply bot_left_id. Qed.
Lemma ord_top (a : label) : a ⊑ top.
Proof. unfold order. apply top_right_absorb. Qed.
Lemma ord_dec (a b : label) : {a ⊑ b} + {¬ a ⊑ b}.
Proof. unfold order. apply lat_equiv_dec. Defined.

(* evaluation of label terms (label variables are interpreted as bot) *)
Fixpoint lab_eval (l : label_term) : label :=
  match l with
  | LVar _ => bot
  | LJoin a b => join (lab_eval a) (lab_eval b)
  | LLabel ℓ => ℓ
  end.

(* "l is observable to the attacker" *)
Definition lowt (l : label_term) : Prop := lab_eval l ⊑ ζ.

Lemma lowt_dec l : {lowt l} + {¬ lowt l}.
Proof. unfold lowt. apply ord_dec. Defined.
Lemma lowt_bot : lowt (LLabel bot).
Proof. unfold lowt. simpl. apply ord_bot. Qed.
Lemma lowt_join a b : lowt (LJoin a b) ↔ lowt a ∧ lowt b.
Proof. unfold lowt. simpl. apply ord_join_iff. Qed.
Lemma lowt_label ℓ : lowt (LLabel ℓ) ↔ ℓ ⊑ ζ.
Proof. unfold lowt. simpl. reflexivity. Qed.

Lemma flowsto_lab l1 l2 : l1 ⊑ₛ l2 → lab_eval l1 ⊑ lab_eval l2.
Proof.
  intros H1. induction H1; simpl.
  - apply ord_refl.
  - eapply ord_trans; eauto.
  - apply ord_bot.
  - apply ord_top.
  - assumption.
  - apply ord_join_iff. auto.
Qed.
Lemma flowsto_subst l1 l2 (σ : var → label_term) : l1 ⊑ₛ l2 → l1.[σ] ⊑ₛ l2.[σ].
Proof.
  intros H1. induction H1.
  - apply FRefl.
  - eapply FTrans; eauto.
  - apply FBottom.
  - apply FTop.
  - apply FLabel; assumption.
  - apply FJoin; assumption.
Qed.
(* if l1 flows to l2 and l2 is observable, so is l1; contrapositive form too *)
Lemma flowsto_low l1 l2 (σ : var → label_term) : l1 ⊑ₛ l2 → lowt l2.[σ] → lowt l1.[σ].
Proof.
  intros H1 H2. unfold lowt in *. eapply ord_trans; [|exact H2].
  apply flowsto_lab, flowsto_subst, H1.
Qed.
Lemma flowsto_high l1 l2 (σ : var → label_term) : l1 ⊑ₛ l2 → ¬ lowt l1.[σ] → ¬ lowt l2.[σ].
Proof. intros H1 H2 H3. apply H2. eapply flowsto_low; eauto. Qed.
(* substitution commutes with join/label constructors (by computation) *)
Lemma subst_join (σ : var → label_term) a b : (LJoin a b).[σ] = LJoin a.[σ] b.[σ].
Proof. reflexivity. Qed.
Lemma subst_llabel (σ : var → label_term) ℓ : (LLabel ℓ).[σ] = LLabel ℓ.
Proof. reflexivity. Qed.

End lat.
(* ====== END LAT ====== *)

(* ################ part Syn ################ *)
(* ====== BEGIN SYN ====== *)
Section syn.
Context `{SecurityLattice label}.

Global Instance Subst_type_i : Subst type := subst_type.

(* a closing substitution: types and label terms *)
Definition clos : Type := ((var → type) * (var → label_term))%type.

(* label substitution first, then type substitution *)
Definition csub (θ : clos) (τ : sectype) : sectype :=
  hsubst θ.1 (hsubst θ.2 τ).
Definition csub_ty (θ : clos) (t : type) : type := (t.|[θ.2]).[θ.1].

(* closing substitution under a type binder / a label binder *)
Definition upt (θ : clos) : clos := (up θ.1, θ.2).
Definition upl (θ : clos) : clos := (θ.1 >>| ren (+1), up θ.2).

(* definitional unfoldings *)
Lemma csub_sec θ t ℓ : csub θ (TSec ℓ t) = TSec ℓ.[θ.2] (csub_ty θ t).
Proof. reflexivity. Qed.
Lemma csub_ty_unit θ : csub_ty θ TUnit = TUnit.
Proof. reflexivity. Qed.
Lemma csub_ty_bool θ : csub_ty θ TBool = TBool.
Proof. reflexivity. Qed.
Lemma csub_ty_nat θ : csub_ty θ TNat = TNat.
Proof. reflexivity. Qed.
Lemma csub_ty_var θ x : csub_ty θ (TVar x) = θ.1 x.
Proof. reflexivity. Qed.
Lemma csub_ty_ref θ τ : csub_ty θ (TRef τ) = TRef (csub θ τ).
Proof. reflexivity. Qed.
Lemma csub_ty_arrow θ ℓ τ1 τ2 :
  csub_ty θ (TArrow ℓ τ1 τ2) = TArrow ℓ.[θ.2] (csub θ τ1) (csub θ τ2).
Proof. reflexivity. Qed.
Lemma csub_ty_prod θ τ1 τ2 : csub_ty θ (TProd τ1 τ2) = TProd (csub θ τ1) (csub θ τ2).
Proof. reflexivity. Qed.
Lemma csub_ty_sum θ τ1 τ2 : csub_ty θ (TSum τ1 τ2) = TSum (csub θ τ1) (csub θ τ2).
Proof. reflexivity. Qed.
Lemma csub_ty_forall θ ℓ τ : csub_ty θ (TForall ℓ τ) = TForall ℓ.[θ.2] (csub (upt θ) τ).
Proof. reflexivity. Qed.
Lemma csub_ty_lforall θ ℓ τ : csub_ty θ (TLForall ℓ τ) = TLForall ℓ.[up θ.2] (csub (upl θ) τ).
Proof. reflexivity. Qed.
Lemma csub_ty_exist θ τ : csub_ty θ (TExist τ) = TExist (csub (upt θ) τ).
Proof. reflexivity. Qed.
Lemma csub_ty_rec θ τ : csub_ty θ (TRec τ) = TRec (csub (upt θ) τ).
Proof. reflexivity. Qed.

(* ---- helper lemmas ---- *)
Lemma fext {A} (f g : var → A) : (∀ x, f x = g x) → f = g.
Proof. intros. extensionality x. auto. Qed.

Scheme syn_type_mut := Induction for type Sort Prop with syn_sectype_mut := Induction for sectype Sort Prop.
Combined Scheme syn_type_mutind from syn_type_mut, syn_sectype_mut.

Ltac solve_ih := match goal with H : _ |- _ => solve [apply H] end.

(* label terms *)
Lemma l_rename (ξ : var → var) (l : label_term) : rename ξ l = l.[ren ξ].
Proof. induction l; simpl; [reflexivity|congruence|reflexivity]. Qed.
Lemma l_id (l : label_term) : l.[ids] = l.
Proof. induction l; simpl; [reflexivity|congruence|reflexivity]. Qed.
Lemma l_comp (s1 s2 : var → label_term) (l : label_term) : l.[s1].[s2] = l.[s1 >> s2].
Proof. induction l; simpl; [reflexivity|congruence|reflexivity]. Qed.
Lemma l_up_id : up (ids : var → label_term) = ids.
Proof. apply fext. intros [|x]; [reflexivity|]. unfold up. cbn. rewrite l_rename. reflexivity. Qed.
Lemma l_up_comp (s1 s2 : var → label_term) : up (s1 >> s2) = up s1 >> up s2.
Proof.
  apply fext. intros [|x]; [reflexivity|]. unfold up, scomp, funcomp. cbn.
  rewrite !l_rename, !l_comp. f_equal. apply fext. intros y.
  unfold up, scomp, funcomp. cbn. rewrite <- l_rename. reflexivity.
Qed.
Lemma l_shift_inst (l t : label_term) : (rename (+1) l).[t/] = l.
Proof.
  rewrite l_rename, l_comp. transitivity (l.[ids]); [|apply l_id]. f_equal.
Qed.
Lemma l_up_inst_fun (σ : var → label_term) (ℓ0 : label_term) : up σ >> (ℓ0 .: ids) = ℓ0 .: σ.
Proof.
  apply fext. intros [|x]; [reflexivity|].
  unfold up, scomp, funcomp. cbn. apply l_shift_inst.
Qed.

Lemma lbl_inst_comm (ℓe ℓ' : label_term) (σ : var → label_term) :
  ℓe.[ℓ'/].[σ] = ℓe.[up σ].[ℓ'.[σ]/].
Proof.
  rewrite !l_comp. f_equal. apply fext. intros [|x]; [reflexivity|].
  unfold up, scomp, funcomp. cbn. symmetry. apply l_shift_inst.
Qed.
Lemma lbl_up_inst (ℓe : label_term) (σ : var → label_term) (ℓ0 : label_term) :
  ℓe.[up σ].[ℓ0/] = ℓe.[ℓ0 .: σ].
Proof. rewrite l_comp, l_up_inst_fun. reflexivity. Qed.

(* label substitution on types: identity, composition *)
Lemma lt_id :
  (∀ t : type, hsubst (ids : var → label_term) t = t) ∧
  (∀ τ : sectype, hsubst (ids : var → label_term) τ = τ).
Proof.
  apply syn_type_mutind; intros; simpl; rewrite ?l_up_id, ?l_id; f_equal; auto.
Qed.
Lemma lt_comp :
  (∀ t : type, ∀ s1 s2 : var → label_term, hsubst s2 (hsubst s1 t) = hsubst (s1 >> s2) t) ∧
  (∀ τ : sectype, ∀ s1 s2 : var → label_term, hsubst s2 (hsubst s1 τ) = hsubst (s1 >> s2) τ).
Proof.
  apply syn_type_mutind; intros; simpl; rewrite ?l_up_comp, ?l_comp; f_equal; auto.
Qed.

(* label substitution commutes with renaming of type variables *)
Lemma lt_rename :
  (∀ t : type, ∀ (ξ : var → var) (ρ : var → label_term),
      hsubst ρ (rename_type ξ t) = rename_type ξ (hsubst ρ t)) ∧
  (∀ τ : sectype, ∀ (ξ : var → var) (ρ : var → label_term),
      hsubst ρ (rename_sectype ξ τ) = rename_sectype ξ (hsubst ρ τ)).
Proof.
  apply syn_type_mutind; intros; simpl; f_equal; solve_ih.
Qed.

(* renaming = substitution by a renaming *)
Lemma up_ren (ξ : var → var) : up (ren ξ : var → type) = ren (upren ξ).
Proof. apply fext. intros [|x]; reflexivity. Qed.
Lemma ren_lbl (ξ : var → var) (ρ : var → label_term) : (ren ξ : var → type) >>| ρ = ren ξ.
Proof. apply fext. intros x. reflexivity. Qed.
Lemma tt_rename :
  (∀ t : type, ∀ ξ : var → var, rename_type ξ t = subst_type (ren ξ) t) ∧
  (∀ τ : sectype, ∀ ξ : var → var, rename_sectype ξ τ = hsubst_sectype (ren ξ) τ).
Proof.
  apply syn_type_mutind; intros; simpl; try reflexivity;
    rewrite ?up_ren, ?ren_lbl; f_equal; try solve_ih.
Qed.

(* pointwise facts about up *)
Lemma tup_id : up (ids : var → type) = ids.
Proof. apply fext. intros [|x]; reflexivity. Qed.
Lemma ids_lbl (ρ : var → label_term) : (ids : var → type) >>| ρ = ids.
Proof. apply fext. intros x. reflexivity. Qed.
Lemma up_lbl (σ : var → type) (ρ : var → label_term) :
  up (σ >>| ρ) = up σ >>| ρ.
Proof.
  apply fext. intros [|x]; [reflexivity|]. unfold up, hcomp, funcomp. cbn.
  symmetry. apply (proj1 lt_rename).
Qed.
Lemma lbl_swap (σ : var → type) (ρ : var → label_term) :
  (σ >>| ρ) >>| ren (+1) = (σ >>| ren (+1)) >>| up ρ.
Proof.
  apply fext. intros x. unfold hcomp, funcomp. cbn.
  rewrite (proj1 lt_comp). rewrite (proj1 lt_comp). f_equal. apply fext. intros y.
  unfold scomp, funcomp, up. cbn. rewrite <- l_rename. reflexivity.
Qed.

(* label substitution commutes with type substitution *)
Lemma lt_subst :
  (∀ t : type, ∀ (ρ : var → label_term) (σ : var → type),
      hsubst ρ (subst_type σ t) = subst_type (σ >>| ρ) (hsubst ρ t)) ∧
  (∀ τ : sectype, ∀ (ρ : var → label_term) (σ : var → type),
      hsubst ρ (hsubst_sectype σ τ) = hsubst_sectype (σ >>| ρ) (hsubst ρ τ)).
Proof.
  apply syn_type_mutind; intros; simpl; try reflexivity; f_equal;
    try (rewrite ?up_lbl; solve_ih).
  - rewrite lbl_swap. solve_ih.
Qed.

(* type substitution: identity, composition *)
Lemma tt_id :
  (∀ t : type, subst_type ids t = t) ∧ (∀ τ : sectype, hsubst_sectype ids τ = τ).
Proof.
  apply syn_type_mutind; intros; simpl; try reflexivity; rewrite ?tup_id, ?ids_lbl; f_equal; try solve_ih.
Qed.

Lemma up_funcomp (ξ : var → var) (σ : var → type) : upren ξ >>> up σ = up (ξ >>> σ).
Proof. apply fext. intros [|x]; reflexivity. Qed.

Lemma tt_ren_l :
  (∀ t : type, ∀ (ξ : var → var) (σ : var → type),
      subst_type σ (subst_type (ren ξ) t) = subst_type (ξ >>> σ) t) ∧
  (∀ τ : sectype, ∀ (ξ : var → var) (σ : var → type),
      hsubst_sectype σ (hsubst_sectype (ren ξ) τ) = hsubst_sectype (ξ >>> σ) τ).
Proof.
  apply syn_type_mutind; intros; simpl; try reflexivity; rewrite ?ren_lbl; f_equal.
  all: try (rewrite ?up_ren, <- ?up_funcomp; solve_ih).
  all: try solve_ih.
Qed.

(* class-level forms of the above *)
Lemma tt_rename_t (ξ : var → var) (t : type) : rename ξ t = t.[ren ξ].
Proof. exact (proj1 tt_rename t ξ). Qed.
Lemma tt_ren_l_t (ξ : var → var) (σ : var → type) (t : type) : t.[ren ξ].[σ] = t.[ξ >>> σ].
Proof. exact (proj1 tt_ren_l t ξ σ). Qed.
Lemma lt_subst_t (ρ : var → label_term) (σ : var → type) (t : type) :
  (t.[σ]).|[ρ] = (t.|[ρ]).[σ >>| ρ].
Proof. exact (proj1 lt_subst t ρ σ). Qed.

Lemma up_comp_ren (ξ : var → var) (σ : var → type) :
  up σ >> ren (upren ξ) = up (σ >> ren ξ).
Proof.
  apply fext. intros [|x]; [reflexivity|]. unfold up, scomp, funcomp. cbn.
  rewrite tt_rename_t, tt_rename_t.
  rewrite tt_ren_l_t, tt_ren_l_t. reflexivity.
Qed.
Lemma lbl_ren_comm (ξ : var → var) (σ : var → type) (ρ : var → label_term) :
  (σ >>| ρ) >> ren ξ = (σ >> ren ξ) >>| ρ.
Proof.
  apply fext. intros x. unfold scomp, hcomp, funcomp. cbn.
  rewrite lt_subst_t, ren_lbl. reflexivity.
Qed.

Lemma tt_ren_r :
  (∀ t : type, ∀ (ξ : var → var) (σ : var → type),
      subst_type (ren ξ) (subst_type σ t) = subst_type (σ >> ren ξ) t) ∧
  (∀ τ : sectype, ∀ (ξ : var → var) (σ : var → type),
      hsubst_sectype (ren ξ) (hsubst_sectype σ τ) = hsubst_sectype (σ >> ren ξ) τ).
Proof.
  apply syn_type_mutind; intros; simpl; try reflexivity; rewrite ?ren_lbl; f_equal.
  all: try (rewrite ?up_ren, <- ?up_comp_ren; solve_ih).
  all: try (rewrite <- lbl_ren_comm; solve_ih).
  all: try solve_ih.
Qed.

Lemma tt_ren_r_t (ξ : var → var) (σ : var → type) (t : type) : t.[σ].[ren ξ] = t.[σ >> ren ξ].
Proof. exact (proj1 tt_ren_r t ξ σ). Qed.

Lemma tup_comp (σ1 σ2 : var → type) : up (σ1 >> σ2) = up σ1 >> up σ2.
Proof.
  apply fext. intros [|x]; [reflexivity|]. unfold up, scomp, funcomp. cbn.
  rewrite tt_rename_t, tt_rename_t, tt_ren_r_t, tt_ren_l_t.
  f_equal. apply fext. intros y. unfold scomp, funcomp, up. cbn.
  rewrite tt_rename_t. reflexivity.
Qed.
Lemma lbl_comp_comm (σ1 σ2 : var → type) (ρ : var → label_term) :
  (σ1 >>| ρ) >> (σ2 >>| ρ) = (σ1 >> σ2) >>| ρ.
Proof.
  apply fext. intros x. unfold scomp, hcomp, funcomp. cbn.
  rewrite lt_subst_t. reflexivity.
Qed.

Lemma tt_comp :
  (∀ t : type, ∀ σ1 σ2 : var → type, subst_type σ2 (subst_type σ1 t) = subst_type (σ1 >> σ2) t) ∧
  (∀ τ : sectype, ∀ σ1 σ2 : var → type, hsubst_sectype σ2 (hsubst_sectype σ1 τ) = hsubst_sectype (σ1 >> σ2) τ).
Proof.
  apply syn_type_mutind; intros; simpl; try reflexivity; f_equal.
  all: try (rewrite ?tup_comp; solve_ih).
  all: try (rewrite <- lbl_comp_comm; solve_ih).
  all: try solve_ih.
Qed.

(* class-level forms *)
Lemma tt_id_t (t : type) : t.[ids] = t.
Proof. exact (proj1 tt_id t). Qed.
Lemma tt_ren_l_s (ξ : var → var) (σ : var → type) (τ : sectype) : τ.|[ren ξ].|[σ] = τ.|[ξ >>> σ].
Proof. exact (proj2 tt_ren_l τ ξ σ). Qed.
Lemma tt_comp_s (σ1 σ2 : var → type) (τ : sectype) : τ.|[σ1].|[σ2] = τ.|[σ1 >> σ2].
Proof. exact (proj2 tt_comp τ σ1 σ2). Qed.
Lemma lt_comp_s (s1 s2 : var → label_term) (τ : sectype) : τ.|[s1].|[s2] = τ.|[s1 >> s2].
Proof. exact (proj2 lt_comp τ s1 s2). Qed.
Lemma lt_comp_t (s1 s2 : var → label_term) (t : type) : t.|[s1].|[s2] = t.|[s1 >> s2].
Proof. exact (proj1 lt_comp t s1 s2). Qed.
Lemma lt_id_t (t : type) : t.|[ids : var → label_term] = t.
Proof. exact (proj1 lt_id t). Qed.
Lemma lt_subst_s (ρ : var → label_term) (σ : var → type) (τ : sectype) :
  (τ.|[σ]).|[ρ] = (τ.|[ρ]).|[σ >>| ρ].
Proof. exact (proj2 lt_subst τ ρ σ). Qed.


(* instantiation lemmas *)
Lemma csub_inst_ty θ (τ : sectype) (t : type) :
  csub θ (τ.|[t/]) = csub (csub_ty θ t .: θ.1, θ.2) τ.
Proof.
  unfold csub. cbn [fst snd]. rewrite lt_subst_s, tt_comp_s. f_equal.
  apply fext. intros [|x]; reflexivity.
Qed.
Lemma csub_inst_lbl θ (τ : sectype) (ℓ' : label_term) :
  csub θ (τ.|[ℓ'/]) = csub (θ.1, ℓ'.[θ.2] .: θ.2) τ.
Proof.
  unfold csub. cbn [fst snd].
  rewrite lt_comp_s. f_equal. f_equal.
  apply fext. intros [|x]; reflexivity.
Qed.
Lemma csub_up_ty θ (τ : sectype) (t : type) :
  (csub (upt θ) τ).|[t/] = csub (t .: θ.1, θ.2) τ.
Proof.
  unfold csub, upt. cbn [fst snd]. rewrite tt_comp_s. f_equal.
  apply fext. intros [|x]; [reflexivity|]. unfold scomp, funcomp, up. cbn.
  rewrite tt_rename_t, tt_ren_l_t. 
  transitivity ((θ.1 x).[ids]); [|apply tt_id_t]. f_equal.
Qed.
Lemma csub_up_lbl θ (τ : sectype) (ℓ0 : label_term) :
  (csub (upl θ) τ).|[ℓ0/] = csub (θ.1, ℓ0 .: θ.2) τ.
Proof.
  unfold csub, upl. cbn [fst snd]. rewrite lt_subst_s, lt_comp_s, l_up_inst_fun. f_equal.
  apply fext. intros x. unfold hcomp, funcomp. cbn.
  rewrite lt_comp_t. transitivity ((θ.1 x).|[ids : var → label_term]); [|apply lt_id_t]. f_equal.
Qed.
Lemma csub_weak_ty θ (τ : sectype) (t : type) :
  csub (t .: θ.1, θ.2) (hsubst_sectype (ren (+1)) τ) = csub θ τ.
Proof.
  unfold csub. cbn [fst snd]. change (hsubst_sectype (ren (+1)) τ) with (τ.|[ren (+1) : var → type]).
  rewrite lt_subst_s, ren_lbl, tt_ren_l_s. f_equal.
Qed.
Lemma csub_weak_lbl θ (τ : sectype) (ℓ0 : label_term) :
  csub (θ.1, ℓ0 .: θ.2) (hsubst_label_sectype (ren (+1)) τ) = csub θ τ.
Proof.
  unfold csub. cbn [fst snd].
  change (hsubst_label_sectype (ren (+1)) τ) with (τ.|[ren (+1) : var → label_term]).
  rewrite lt_comp_s. f_equal.
Qed.

End syn.
(* ====== END SYN ====== *)

(* ################ part SemDefs ################ *)
(* ====== BEGIN SEMDEFS ====== *)
Section semdefs.
Context `{SecurityLattice label}.

(* sides of the two runs: true = left run, false = right run *)
Definition side : Type := bool.

(* a cell of a world: a pair of related locations, or a one-sided location,
   together with the (closed) type of its contents *)
Inductive cell :=
  | CBoth (l1 l2 : loc) (τ : sectype)
  | CL (l : loc) (τ : sectype)
  | CR (l : loc) (τ : sectype).

Definition world : Type := list cell.

Definition cty (c : cell) : sectype :=
  match c with CBoth _ _ τ | CL _ τ | CR _ τ => τ end.

Definition cloc (s : side) (c : cell) : option loc :=
  match c, s with
  | CBoth l1 _ _, true => Some l1
  | CBoth _ l2 _, false => Some l2
  | CL l _, true => Some l
  | CR l _, false => Some l
  | _, _ => None
  end.

(* well-formedness: every location of each side belongs to at most one cell *)
Definition wwf (W : world) : Prop :=
  ∀ c c' s l, c ∈ W → c' ∈ W → cloc s c = Some l → cloc s c' = Some l → c = c'.

Definition sec_label (τ : sectype) : label_term :=
  match τ with TSec ℓ _ => ℓ end.

Definition ptr_in (W : world) (s : side) (l : loc) (τ : sectype) : Prop :=
  ∃ c, c ∈ W ∧ cloc s c = Some l ∧ cty c = τ.

(* frozen: observable (low-content) cells of side s are not modified *)
Definition Frozen (s : side) (W : world) (σ σ' : state) : Prop :=
  ∀ c l, c ∈ W → lowt (sec_label (cty c)) → cloc s c = Some l → σ' !! l = σ !! l.

(* new cells created by a one-sided run of side s only mention side s *)
Definition newcells (s : side) (W W' : world) : Prop :=
  ∀ c, c ∈ W' → c ∉ W → cloc (negb s) c = None.

(* ---- semantic types: a level is a pair (binary relation, unary relation) ---- *)
Definition Rel : Type := world → sectype → val → val → Prop.
Definition URel : Type := world → side → sectype → val → Prop.
Record lvl : Type := mkLvl { lV : Rel; lU : URel }.
Definition lvl0 : lvl := mkLvl (λ _ _ _ _, False) (λ _ _ _ _, False).

(* truncation of a table of levels: only indices < n are kept *)
Definition tr (n : nat) (T : nat → lvl) : nat → lvl :=
  λ j, if lt_dec j n then T j else lvl0.

(* heap satisfaction, relative to a table of levels (level m is used for contents) *)
Definition Hsat' (T : nat → lvl) (m : nat) (W : world) (σ1 σ2 : state) : Prop :=
  wwf W ∧ ∀ c, c ∈ W →
    match c with
    | CBoth l1 l2 τ => ∃ v1 v2, σ1 !! l1 = Some v1 ∧ σ2 !! l2 = Some v2 ∧ lV (T m) W τ v1 v2
    | CL l τ => ∃ v, σ1 !! l = Some v ∧ lU (T m) W true τ v
    | CR l τ => ∃ v, σ2 !! l = Some v ∧ lU (T m) W false τ v
    end.
Definition Hsat (T : nat → lvl) (m : nat) := Hsat' (tr (S m) T) m.

Definition HsatS' (T : nat → lvl) (m : nat) (W : world) (s : side) (σ : state) : Prop :=
  wwf W ∧ ∀ c l, c ∈ W → cloc s c = Some l → ∃ v, σ !! l = Some v ∧ lU (T m) W s (cty c) v.
Definition HsatS (T : nat → lvl) (m : nat) := HsatS' (tr (S m) T) m.

(* unary expression relation (one run, side s) *)
Definition UEd' (T : nat → lvl) (m : nat) (W : world) (s : side) (τ : sectype) (e : expr) : Prop :=
  ∀ σ k v σ', HsatS T m W s σ → k < m → nsteps pstep k (e, σ) (# v, σ') →
    ∃ W', W ⊆ W' ∧ HsatS T (m - k) W' s σ' ∧ lU (T (m - k)) W' s τ v ∧
          Frozen s W σ σ' ∧ newcells s W W'.
Definition UEd (T : nat → lvl) (m : nat) := UEd' (tr (S m) T) m.

(* binary expression relation (two runs) *)
Definition Ed' (T : nat → lvl) (m : nat) (W : world) (τ : sectype) (e1 e2 : expr) : Prop :=
  ∀ σ1 σ2 k1 k2 v1 v2 σ1' σ2', Hsat T m W σ1 σ2 → k1 + k2 < m →
    nsteps pstep k1 (e1, σ1) (# v1, σ1') → nsteps pstep k2 (e2, σ2) (# v2, σ2') →
    ∃ W', W ⊆ W' ∧ Hsat T (m - k1 - k2) W' σ1' σ2' ∧ lV (T (m - k1 - k2)) W' τ v1 v2.
Definition Ed (T : nat → lvl) (m : nat) := Ed' (tr (S m) T) m.

Section level.
Variable T : nat → lvl.   (* levels below n *)
Variable n : nat.

(* unary value relation *)
Fixpoint Ut (W : world) (s : side) (t : type) (v : val) {struct t} : Prop :=
  match t with
  | TUnit => v = UnitV
  | TBool => ∃ b, v = BoolV b
  | TNat => ∃ k, v = NatV k
  | TVar _ => False
  | TRef τ => ∃ l, v = LocV l ∧ ptr_in W s l τ
  | TArrow ℓe τ1 τ2 =>
      ∃ b, v = LamV b ∧
        (¬ lowt ℓe → ∀ m, m < n → ∀ W', W ⊆ W' → ∀ a,
            lU (T m) W' s τ1 a → UEd T m W' s τ2 b.[# a/])
  | TProd τ1 τ2 => ∃ a b, v = PairV a b ∧ Us W s τ1 a ∧ Us W s τ2 b
  | TSum τ1 τ2 =>
      (∃ a, v = InjLV a ∧ Us W s τ1 a) ∨ (∃ a, v = InjRV a ∧ Us W s τ2 a)
  | TForall ℓe τ =>
      ∃ e, v = TLamV e ∧
        (¬ lowt ℓe → ∀ m, m < n → ∀ W', W ⊆ W' → ∀ t : type, UEd T m W' s τ.|[t/] e)
  | TLForall ℓe τ =>
      ∃ e, v = TLLamV e ∧
        ∀ ℓ' : label_term, ¬ lowt ℓe.[ℓ'/] → ∀ m, m < n → ∀ W', W ⊆ W' →
          UEd T m W' s τ.|[ℓ'/] e
  | TExist τ => ∃ a, v = PackV a ∧ ∃ t : type, ∀ m, m < n → lU (T m) W s τ.|[t/] a
  | TRec τ => ∃ a, v = FoldV a ∧ ∀ m, m < n → lU (T m) W s τ.|[TRec τ/] a
  end
with Us (W : world) (s : side) (τ : sectype) (v : val) {struct τ} : Prop :=
  match τ with TSec _ t => Ut W s t v end.

(* extra relational content of the binary value relation (for low-labelled data) *)
Fixpoint Bt (W : world) (t : type) (v1 v2 : val) {struct t} : Prop :=
  match t with
  | TUnit => True
  | TBool => v1 = v2
  | TNat => v1 = v2
  | TVar _ => False
  | TRef τ => lowt (sec_label τ) → ∃ l1 l2, v1 = LocV l1 ∧ v2 = LocV l2 ∧ CBoth l1 l2 τ ∈ W
  | TArrow ℓe τ1 τ2 =>
      ∃ b1 b2, v1 = LamV b1 ∧ v2 = LamV b2 ∧
        ∀ m, m < n → ∀ W', W ⊆ W' → ∀ a1 a2,
          lV (T m) W' τ1 a1 a2 → Ed T m W' τ2 b1.[# a1/] b2.[# a2/]
  | TProd τ1 τ2 =>
      ∃ a1 b1 a2 b2, v1 = PairV a1 b1 ∧ v2 = PairV a2 b2 ∧ Vs W τ1 a1 a2 ∧ Vs W τ2 b1 b2
  | TSum τ1 τ2 =>
      (∃ a1 a2, v1 = InjLV a1 ∧ v2 = InjLV a2 ∧ Vs W τ1 a1 a2) ∨
      (∃ a1 a2, v1 = InjRV a1 ∧ v2 = InjRV a2 ∧ Vs W τ2 a1 a2)
  | TForall ℓe τ =>
      ∃ e1 e2, v1 = TLamV e1 ∧ v2 = TLamV e2 ∧
        ∀ m, m < n → ∀ W', W ⊆ W' → ∀ t : type, Ed T m W' τ.|[t/] e1 e2
  | TLForall ℓe τ =>
      ∃ e1 e2, v1 = TLLamV e1 ∧ v2 = TLLamV e2 ∧
        ∀ m, m < n → ∀ W', W ⊆ W' → ∀ ℓ' : label_term, Ed T m W' τ.|[ℓ'/] e1 e2
  | TExist τ =>
      ∃ a1 a2, v1 = PackV a1 ∧ v2 = PackV a2 ∧
        ∃ t : type, ∀ m, m < n → lV (T m) W τ.|[t/] a1 a2
  | TRec τ =>
      ∃ a1 a2, v1 = FoldV a1 ∧ v2 = FoldV a2 ∧
        ∀ m, m < n → lV (T m) W τ.|[TRec τ/] a1 a2
  end
with Vs (W : world) (τ : sectype) (v1 v2 : val) {struct τ} : Prop :=
  match τ with
  | TSec ℓ t => Ut W true t v1 ∧ Ut W false t v2 ∧ (lowt ℓ → Bt W t v1 v2)
  end.
End level.

Definition build (T : nat → lvl) (n : nat) : lvl :=
  mkLvl (Vs (tr n T) n) (Us (tr n T) n).

Fixpoint tab (n : nat) : nat → lvl :=
  match n with
  | 0 => λ _, build (λ _, lvl0) 0
  | S m => λ j, if Nat.eq_dec j (S m) then build (tab m) (S m) else tab m j
  end.

(* the global table of levels *)
Definition lvlf (n : nat) : lvl := tab n n.

(* ---- public API ---- *)
Definition LV (n : nat) : Rel := lV (lvlf n).
Definition LU (n : nat) : URel := lU (lvlf n).
Definition LUt (n : nat) (W : world) (s : side) (t : type) (v : val) : Prop :=
  Ut (tr n lvlf) n W s t v.
Definition LB (n : nat) (W : world) (t : type) (v1 v2 : val) : Prop :=
  Bt (tr n lvlf) n W t v1 v2.

(* heap satisfaction, public version *)
Definition HS (n : nat) (W : world) (σ1 σ2 : state) : Prop :=
  wwf W ∧ ∀ c, c ∈ W →
    match c with
    | CBoth l1 l2 τ => ∃ v1 v2, σ1 !! l1 = Some v1 ∧ σ2 !! l2 = Some v2 ∧ LV n W τ v1 v2
    | CL l τ => ∃ v, σ1 !! l = Some v ∧ LU n W true τ v
    | CR l τ => ∃ v, σ2 !! l = Some v ∧ LU n W false τ v
    end.

Definition HSS (n : nat) (W : world) (s : side) (σ : state) : Prop :=
  wwf W ∧ ∀ c l, c ∈ W → cloc s c = Some l → ∃ v, σ !! l = Some v ∧ LU n W s (cty c) v.

(* public binary and unary expression relations *)
Definition E (n : nat) (W : world) (τ : sectype) (e1 e2 : expr) : Prop :=
  ∀ σ1 σ2 k1 k2 v1 v2 σ1' σ2', HS n W σ1 σ2 → k1 + k2 < n →
    nsteps pstep k1 (e1, σ1) (# v1, σ1') → nsteps pstep k2 (e2, σ2) (# v2, σ2') →
    ∃ W', W ⊆ W' ∧ HS (n - k1 - k2) W' σ1' σ2' ∧ LV (n - k1 - k2) W' τ v1 v2.

Definition UE (n : nat) (W : world) (s : side) (τ : sectype) (e : expr) : Prop :=
  ∀ σ k v σ', HSS n W s σ → k < n → nsteps pstep k (e, σ) (# v, σ') →
    ∃ W', W ⊆ W' ∧ HSS (n - k) W' s σ' ∧ LU (n - k) W' s τ v ∧
          Frozen s W σ σ' ∧ newcells s W W'.

End semdefs.
(* ====== END SEMDEFS ====== *)

(* ################ part SemU ################ *)
(* ====== BEGIN SEMU ====== *)
Section sec.
Context `{SecurityLattice label}.

Lemma tr_lt n (T : nat → lvl) j : j < n → tr n T j = T j.
Proof. intros Hh. unfold tr. destruct (lt_dec j n); [reflexivity|lia]. Qed.
Lemma tr_ge n (T : nat → lvl) j : ¬ j < n → tr n T j = lvl0.
Proof. intros Hh. unfold tr. destruct (lt_dec j n); [lia|reflexivity]. Qed.
Lemma tr_tr n m (T : nat → lvl) : n ≤ m → tr n (tr m T) = tr n T.
Proof.
  intros Hh. apply functional_extensionality. intros j. unfold tr.
  destruct (lt_dec j n); [|reflexivity].
  destruct (lt_dec j m); [reflexivity|lia].
Qed.
Lemma tr_ext n (T T' : nat → lvl) : (∀ j, j < n → T j = T' j) → tr n T = tr n T'.
Proof.
  intros Hh. apply functional_extensionality. intros j. unfold tr.
  destruct (lt_dec j n); [apply Hh; assumption|reflexivity].
Qed.

Lemma tab_stable n : ∀ j, j ≤ n → tab n j = tab j j.
Proof.
  induction n as [|n IH]; intros j Hj.
  - assert (j = 0) by lia. subst. reflexivity.
  - destruct (Nat.eq_dec j (S n)) as [->|Hne]; [reflexivity|].
    simpl. destruct (Nat.eq_dec j (S n)); [congruence|].
    apply IH. lia.
Qed.
Lemma tab_S m : tab (S m) (S m) = build (tab m) (S m).
Proof. cbn [tab]. destruct (Nat.eq_dec (S m) (S m)) as [_|N]; [reflexivity|congruence]. Qed.
Lemma tab_0 : tab 0 0 = build (λ _, lvl0) 0.
Proof. reflexivity. Qed.

Lemma lvl_eq n : lvlf n = build lvlf n.
Proof.
  destruct n as [|m].
  - unfold lvlf. rewrite tab_0. unfold build.
    rewrite (tr_ext 0 (λ _, lvl0) lvlf) by (intros; lia). reflexivity.
  - unfold lvlf at 1. rewrite tab_S. unfold build.
    assert (E : tr (S m) (tab m) = tr (S m) lvlf).
    { apply tr_ext. intros j Hj. unfold lvlf. apply tab_stable. lia. }
    rewrite E. reflexivity.
Qed.

Lemma LV_def n : LV n = Vs (tr n lvlf) n.
Proof. exact (f_equal lV (lvl_eq n)). Qed.
Lemma LU_def n : LU n = Us (tr n lvlf) n.
Proof. exact (f_equal lU (lvl_eq n)). Qed.

Lemma tr_lV n m : m < n → lV (tr n lvlf m) = LV m.
Proof. intros Hh. rewrite tr_lt by assumption. reflexivity. Qed.
Lemma tr_lU n m : m < n → lU (tr n lvlf m) = LU m.
Proof. intros Hh. rewrite tr_lt by assumption. reflexivity. Qed.

(* conversions: a table agreeing with lvlf up to m *)
Definition agree (T : nat → lvl) (m : nat) : Prop := ∀ j, j ≤ m → T j = lvlf j.

Lemma agree_tr n m : m < n → agree (tr n lvlf) m.
Proof. intros Hh j Hj. apply tr_lt. lia. Qed.
Lemma agree_trS T m j : agree T m → j ≤ m → agree (tr (S m) T) j.
Proof.
  intros A Hj i Hi. unfold agree in *. rewrite tr_lt by lia. apply A. lia.
Qed.

Lemma Hsat_conv T m W σ1 σ2 : agree T m → Hsat T m W σ1 σ2 ↔ HS m W σ1 σ2.
Proof.
  intros A. unfold Hsat, Hsat', HS.
  rewrite tr_lt by lia. rewrite (A m) by lia. unfold LV, LU. reflexivity.
Qed.

Lemma HsatS_conv T m W s σ : agree T m → HsatS T m W s σ ↔ HSS m W s σ.
Proof.
  intros A. unfold HsatS, HsatS', HSS.
  rewrite tr_lt by lia. rewrite (A m) by lia. unfold LU. reflexivity.
Qed.

Lemma Ed_conv T m W τ e1 e2 : agree T m → Ed T m W τ e1 e2 ↔ E m W τ e1 e2.
Proof.
  intros A. unfold Ed, Ed', E.
  assert (B : ∀ j, j ≤ m → agree (tr (S m) T) j) by (intros; apply agree_trS; auto).
  assert (C : ∀ j, j ≤ m → tr (S m) T j = lvlf j).
  { intros j Hj. rewrite tr_lt by lia. apply A. lia. }
  split; intros Hh σ1 σ2 k1 k2 v1 v2 σ1' σ2' Hs Hk H1 H2.
  - assert (Hs2 : Hsat (tr (S m) T) m W σ1 σ2)
      by (apply (Hsat_conv (tr (S m) T) m); [apply B; lia|exact Hs]).
    destruct (Hh σ1 σ2 k1 k2 v1 v2 σ1' σ2' Hs2 Hk H1 H2) as (W' & HW & Hs' & Hv).
    exists W'; split; [assumption|]; split.
    + apply (Hsat_conv (tr (S m) T) (m - k1 - k2)); [apply B; lia|exact Hs'].
    + unfold LV. rewrite <- C by lia. exact Hv.
  - assert (Hs2 : HS m W σ1 σ2)
      by (apply (Hsat_conv (tr (S m) T) m); [apply B; lia|exact Hs]).
    destruct (Hh σ1 σ2 k1 k2 v1 v2 σ1' σ2' Hs2 Hk H1 H2) as (W' & HW & Hs' & Hv).
    exists W'; split; [assumption|]; split.
    + apply (Hsat_conv (tr (S m) T) (m - k1 - k2)); [apply B; lia|exact Hs'].
    + unfold LV in Hv. rewrite C by lia. exact Hv.
Qed.

Lemma UEd_conv T m W s τ e : agree T m → UEd T m W s τ e ↔ UE m W s τ e.
Proof.
  intros A. unfold UEd, UEd', UE.
  assert (B : ∀ j, j ≤ m → agree (tr (S m) T) j) by (intros; apply agree_trS; auto).
  assert (C : ∀ j, j ≤ m → tr (S m) T j = lvlf j).
  { intros j Hj. rewrite tr_lt by lia. apply A. lia. }
  split; intros Hh σ k v σ' Hs Hk H1.
  - assert (Hs2 : HsatS (tr (S m) T) m W s σ)
      by (apply (HsatS_conv (tr (S m) T) m); [apply B; lia|exact Hs]).
    destruct (Hh σ k v σ' Hs2 Hk H1) as (W' & HW & Hs' & Hv & Hf & Hn).
    exists W'; split; [assumption|]; split; [|split; [|split; assumption]].
    + apply (HsatS_conv (tr (S m) T) (m - k)); [apply B; lia|exact Hs'].
    + unfold LU. rewrite <- C by lia. exact Hv.
  - assert (Hs2 : HSS m W s σ)
      by (apply (HsatS_conv (tr (S m) T) m); [apply B; lia|exact Hs]).
    destruct (Hh σ k v σ' Hs2 Hk H1) as (W' & HW & Hs' & Hv & Hf & Hn).
    exists W'; split; [assumption|]; split; [|split; [|split; assumption]].
    + apply (HsatS_conv (tr (S m) T) (m - k)); [apply B; lia|exact Hs'].
    + unfold LU in Hv. rewrite C by lia. exact Hv.
Qed.

Lemma Ed_trf n m W τ e1 e2 : m < n → Ed (tr n lvlf) m W τ e1 e2 → E m W τ e1 e2.
Proof. intros. apply (proj1 (Ed_conv (tr n lvlf) m W τ e1 e2 (agree_tr n m ltac:(assumption)))); assumption. Qed.
Lemma Ed_trb n m W τ e1 e2 : m < n → E m W τ e1 e2 → Ed (tr n lvlf) m W τ e1 e2.
Proof. intros. apply (proj2 (Ed_conv (tr n lvlf) m W τ e1 e2 (agree_tr n m ltac:(assumption)))); assumption. Qed.
Lemma Ed_tr n m W τ e1 e2 : m < n → Ed (tr n lvlf) m W τ e1 e2 ↔ E m W τ e1 e2.
Proof. intros. apply Ed_conv; apply agree_tr; auto. Qed.
Lemma UEd_trf n m W s τ e : m < n → UEd (tr n lvlf) m W s τ e → UE m W s τ e.
Proof. intros. apply (proj1 (UEd_conv (tr n lvlf) m W s τ e (agree_tr n m ltac:(assumption)))); assumption. Qed.
Lemma UEd_trb n m W s τ e : m < n → UE m W s τ e → UEd (tr n lvlf) m W s τ e.
Proof. intros. apply (proj2 (UEd_conv (tr n lvlf) m W s τ e (agree_tr n m ltac:(assumption)))); assumption. Qed.
Lemma UEd_tr n m W s τ e : m < n → UEd (tr n lvlf) m W s τ e ↔ UE m W s τ e.
Proof. intros. apply UEd_conv; apply agree_tr; auto. Qed.

(* ---- unfolding of the value relations ---- *)
Lemma LV_sec n W ℓ t v1 v2 :
  LV n W (TSec ℓ t) v1 v2 ↔
  LUt n W true t v1 ∧ LUt n W false t v2 ∧ (lowt ℓ → LB n W t v1 v2).
Proof. rewrite LV_def. unfold LUt, LB. reflexivity. Qed.
Lemma LU_sec n W s ℓ t v : LU n W s (TSec ℓ t) v ↔ LUt n W s t v.
Proof. rewrite LU_def. unfold LUt. reflexivity. Qed.

Lemma LUt_unit n W s v : LUt n W s TUnit v ↔ v = UnitV.
Proof. unfold LUt. cbn [Ut]. reflexivity. Qed.
Lemma LUt_bool n W s v : LUt n W s TBool v ↔ ∃ b, v = BoolV b.
Proof. unfold LUt. cbn [Ut]. reflexivity. Qed.
Lemma LUt_nat n W s v : LUt n W s TNat v ↔ ∃ k, v = NatV k.
Proof. unfold LUt. cbn [Ut]. reflexivity. Qed.
Lemma LUt_var n W s x v : LUt n W s (TVar x) v ↔ False.
Proof. unfold LUt. cbn [Ut]. reflexivity. Qed.
Lemma LUt_ref n W s τ v : LUt n W s (TRef τ) v ↔ ∃ l, v = LocV l ∧ ptr_in W s l τ.
Proof. unfold LUt. cbn [Ut]. reflexivity. Qed.
Lemma LUt_arrow n W s ℓe τ1 τ2 v :
  LUt n W s (TArrow ℓe τ1 τ2) v ↔
  ∃ b, v = LamV b ∧
    (¬ lowt ℓe → ∀ m, m < n → ∀ W', W ⊆ W' → ∀ a,
        LU m W' s τ1 a → UE m W' s τ2 b.[# a/]).
Proof.
  unfold LUt. cbn [Ut].
  split; intros (b & -> & Hh); exists b; split; [reflexivity| |reflexivity|];
    intros Hl m Hm W' Hw a Ha; specialize (Hh Hl m Hm W' Hw a).
  - apply (UEd_trf n m); [exact Hm|]. apply Hh. rewrite (tr_lU n m Hm). exact Ha.
  - apply UEd_trb; [exact Hm|]. apply Hh. rewrite (tr_lU n m Hm) in Ha. exact Ha.
Qed.
Lemma LUt_prod n W s τ1 τ2 v :
  LUt n W s (TProd τ1 τ2) v ↔ ∃ a b, v = PairV a b ∧ LU n W s τ1 a ∧ LU n W s τ2 b.
Proof. unfold LUt. cbn [Ut]. rewrite !LU_def. reflexivity. Qed.
Lemma LUt_sum n W s τ1 τ2 v :
  LUt n W s (TSum τ1 τ2) v ↔
  (∃ a, v = InjLV a ∧ LU n W s τ1 a) ∨ (∃ a, v = InjRV a ∧ LU n W s τ2 a).
Proof. unfold LUt. cbn [Ut]. rewrite !LU_def. reflexivity. Qed.
Lemma LUt_forall n W s ℓe τ v :
  LUt n W s (TForall ℓe τ) v ↔
  ∃ e, v = TLamV e ∧
    (¬ lowt ℓe → ∀ m, m < n → ∀ W', W ⊆ W' → ∀ t : type, UE m W' s τ.|[t/] e).
Proof.
  unfold LUt. cbn [Ut].
  split; intros (b & -> & Hh); exists b; split; [reflexivity| |reflexivity|];
    intros Hl m Hm W' Hw t; specialize (Hh Hl m Hm W' Hw t).
  - apply UEd_trf in Hh; [exact Hh|exact Hm].
  - apply UEd_trb; [exact Hm|exact Hh].
Qed.
Lemma LUt_lforall n W s ℓe τ v :
  LUt n W s (TLForall ℓe τ) v ↔
  ∃ e, v = TLLamV e ∧
    ∀ ℓ' : label_term, ¬ lowt ℓe.[ℓ'/] → ∀ m, m < n → ∀ W', W ⊆ W' →
      UE m W' s τ.|[ℓ'/] e.
Proof.
  unfold LUt. cbn [Ut].
  split; intros (b & -> & Hh); exists b; split; [reflexivity| |reflexivity|];
    intros l Hl m Hm W' Hw; specialize (Hh l Hl m Hm W' Hw).
  - apply UEd_trf in Hh; [exact Hh|exact Hm].
  - apply UEd_trb; [exact Hm|exact Hh].
Qed.
Lemma LUt_exist n W s τ v :
  LUt n W s (TExist τ) v ↔
  ∃ a, v = PackV a ∧ ∃ t : type, ∀ m, m < n → LU m W s τ.|[t/] a.
Proof.
  unfold LUt. cbn [Ut].
  split; intros (a & -> & t & Hh); exists a; split; [reflexivity| |reflexivity|];
    exists t; intros m Hm; specialize (Hh m Hm).
  - rewrite (tr_lU n m Hm) in Hh. exact Hh.
  - rewrite (tr_lU n m Hm). exact Hh.
Qed.
Lemma LUt_rec n W s τ v :
  LUt n W s (TRec τ) v ↔
  ∃ a, v = FoldV a ∧ ∀ m, m < n → LU m W s τ.|[TRec τ/] a.
Proof.
  unfold LUt. cbn [Ut].
  split; intros (a & -> & Hh); exists a; split; [reflexivity| |reflexivity|];
    intros m Hm; specialize (Hh m Hm).
  - rewrite (tr_lU n m Hm) in Hh. exact Hh.
  - rewrite (tr_lU n m Hm). exact Hh.
Qed.

Lemma LB_unit n W v1 v2 : LB n W TUnit v1 v2 ↔ True.
Proof. unfold LB. cbn [Bt]. reflexivity. Qed.
Lemma LB_bool n W v1 v2 : LB n W TBool v1 v2 ↔ v1 = v2.
Proof. unfold LB. cbn [Bt]. reflexivity. Qed.
Lemma LB_nat n W v1 v2 : LB n W TNat v1 v2 ↔ v1 = v2.
Proof. unfold LB. cbn [Bt]. reflexivity. Qed.
Lemma LB_var n W x v1 v2 : LB n W (TVar x) v1 v2 ↔ False.
Proof. unfold LB. cbn [Bt]. reflexivity. Qed.
Lemma LB_ref n W τ v1 v2 :
  LB n W (TRef τ) v1 v2 ↔
  (lowt (sec_label τ) → ∃ l1 l2, v1 = LocV l1 ∧ v2 = LocV l2 ∧ CBoth l1 l2 τ ∈ W).
Proof. unfold LB. cbn [Bt]. reflexivity. Qed.
Lemma LB_arrow n W ℓe τ1 τ2 v1 v2 :
  LB n W (TArrow ℓe τ1 τ2) v1 v2 ↔
  ∃ b1 b2, v1 = LamV b1 ∧ v2 = LamV b2 ∧
    ∀ m, m < n → ∀ W', W ⊆ W' → ∀ a1 a2,
      LV m W' τ1 a1 a2 → E m W' τ2 b1.[# a1/] b2.[# a2/].
Proof.
  unfold LB. cbn [Bt].
  split; intros (b1 & b2 & -> & -> & Hh); exists b1, b2; (split; [reflexivity|]; split; [reflexivity|]);
    intros m Hm W' Hw a1 a2 Ha; specialize (Hh m Hm W' Hw a1 a2).
  - apply (Ed_trf n m); [exact Hm|]. apply Hh. rewrite (tr_lV n m Hm). exact Ha.
  - apply Ed_trb; [exact Hm|]. apply Hh. rewrite (tr_lV n m Hm) in Ha. exact Ha.
Qed.
Lemma LB_prod n W τ1 τ2 v1 v2 :
  LB n W (TProd τ1 τ2) v1 v2 ↔
  ∃ a1 b1 a2 b2, v1 = PairV a1 b1 ∧ v2 = PairV a2 b2 ∧
    LV n W τ1 a1 a2 ∧ LV n W τ2 b1 b2.
Proof. unfold LB. cbn [Bt]. rewrite !LV_def. reflexivity. Qed.
Lemma LB_sum n W τ1 τ2 v1 v2 :
  LB n W (TSum τ1 τ2) v1 v2 ↔
  (∃ a1 a2, v1 = InjLV a1 ∧ v2 = InjLV a2 ∧ LV n W τ1 a1 a2) ∨
  (∃ a1 a2, v1 = InjRV a1 ∧ v2 = InjRV a2 ∧ LV n W τ2 a1 a2).
Proof. unfold LB. cbn [Bt]. rewrite !LV_def. reflexivity. Qed.
Lemma LB_forall n W ℓe τ v1 v2 :
  LB n W (TForall ℓe τ) v1 v2 ↔
  ∃ e1 e2, v1 = TLamV e1 ∧ v2 = TLamV e2 ∧
    ∀ m, m < n → ∀ W', W ⊆ W' → ∀ t : type, E m W' τ.|[t/] e1 e2.
Proof.
  unfold LB. cbn [Bt].
  split; intros (b1 & b2 & -> & -> & Hh); exists b1, b2; (split; [reflexivity|]; split; [reflexivity|]);
    intros m Hm W' Hw t; specialize (Hh m Hm W' Hw t).
  - apply Ed_trf in Hh; [exact Hh|exact Hm].
  - apply Ed_trb; [exact Hm|exact Hh].
Qed.
Lemma LB_lforall n W ℓe τ v1 v2 :
  LB n W (TLForall ℓe τ) v1 v2 ↔
  ∃ e1 e2, v1 = TLLamV e1 ∧ v2 = TLLamV e2 ∧
    ∀ m, m < n → ∀ W', W ⊆ W' → ∀ ℓ' : label_term, E m W' τ.|[ℓ'/] e1 e2.
Proof.
  unfold LB. cbn [Bt].
  split; intros (b1 & b2 & -> & -> & Hh); exists b1, b2; (split; [reflexivity|]; split; [reflexivity|]);
    intros m Hm W' Hw t; specialize (Hh m Hm W' Hw t).
  - apply Ed_trf in Hh; [exact Hh|exact Hm].
  - apply Ed_trb; [exact Hm|exact Hh].
Qed.
Lemma LB_exist n W τ v1 v2 :
  LB n W (TExist τ) v1 v2 ↔
  ∃ a1 a2, v1 = PackV a1 ∧ v2 = PackV a2 ∧
    ∃ t : type, ∀ m, m < n → LV m W τ.|[t/] a1 a2.
Proof.
  unfold LB. cbn [Bt].
  split; intros (a1 & a2 & -> & -> & t & Hh); exists a1, a2; (split; [reflexivity|]; split; [reflexivity|]);
    exists t; intros m Hm; specialize (Hh m Hm).
  - rewrite (tr_lV n m Hm) in Hh. exact Hh.
  - rewrite (tr_lV n m Hm). exact Hh.
Qed.
Lemma LB_rec n W τ v1 v2 :
  LB n W (TRec τ) v1 v2 ↔
  ∃ a1 a2, v1 = FoldV a1 ∧ v2 = FoldV a2 ∧ ∀ m, m < n → LV m W τ.|[TRec τ/] a1 a2.
Proof.
  unfold LB. cbn [Bt].
  split; intros (a1 & a2 & -> & -> & Hh); exists a1, a2; (split; [reflexivity|]; split; [reflexivity|]);
    intros m Hm; specialize (Hh m Hm).
  - rewrite (tr_lV n m Hm) in Hh. exact Hh.
  - rewrite (tr_lV n m Hm). exact Hh.
Qed.

End sec.
(* ====== END SEMU ====== *)

(* ################ part SemM ################ *)
(* ====== BEGIN SEMM ====== *)
Section sec.
Context `{SecurityLattice label}.

Scheme type_mut := Induction for type Sort Prop
  with sectype_mut := Induction for sectype Sort Prop.

Lemma sub_trans (W W' W'' : world) : W ⊆ W' → W' ⊆ W'' → W ⊆ W''.
Proof. intros H1 H2 x Hx; auto. Qed.

Lemma sub_cons (c : cell) (W : world) : W ⊆ c :: W.
Proof. intros z Hz. set_solver. Qed.

Lemma lk_ins (σ : state) (l : loc) (v : val) : (<[l := v]> σ) !! l = Some v.
Proof. apply lookup_insert_eq. Qed.
Lemma lk_ins_ne (σ : state) (l l' : loc) (v : val) : l' ≠ l → (<[l := v]> σ) !! l' = σ !! l'.
Proof. intros. apply lookup_insert_ne; auto. Qed.

(* ---- monotonicity in the step index ---- *)
Definition PIt (t : type) : Prop :=
  (∀ n m W s v, m ≤ n → LUt n W s t v → LUt m W s t v) ∧
  (∀ n m W v1 v2, m ≤ n → LB n W t v1 v2 → LB m W t v1 v2).
Definition PIs (τ : sectype) : Prop :=
  (∀ n m W s v, m ≤ n → LU n W s τ v → LU m W s τ v) ∧
  (∀ n m W v1 v2, m ≤ n → LV n W τ v1 v2 → LV m W τ v1 v2).

Lemma PIs_of_PIt ℓ t : PIt t → PIs (TSec ℓ t).
Proof.
  intros [IH1 IH2]. split; intros.
  - rewrite LU_sec in *. eauto.
  - rewrite LV_sec in *. destruct H1 as (Ha & Hb & Hc). split; [eauto|split; [eauto|intros Hl; eapply IH2; eauto]].
Qed.

Lemma mono_idx_t : ∀ t, PIt t.
Proof.
  apply (type_mut _ _ PIt PIs).
  - split; intros; [rewrite LUt_unit in *|rewrite LB_unit in *]; auto.
  - split; intros; [rewrite LUt_bool in *|rewrite LB_bool in *]; auto.
  - split; intros; [rewrite LUt_nat in *|rewrite LB_nat in *]; auto.
  - intros x. split; intros; [rewrite LUt_var in *|rewrite LB_var in *]; auto.
  - intros τ _. split; intros.
    + rewrite LUt_ref in *. auto.
    + rewrite LB_ref in *. auto.
  - intros ℓ τ1 _ τ2 _. split; intros.
    + rewrite LUt_arrow in *. destruct H1 as (b & -> & Hb). eexists; split; [reflexivity|].
      intros Hl m' Hm' W' HW a Ha. eapply Hb; eauto. lia.
    + rewrite LB_arrow in *. destruct H1 as (b1 & b2 & -> & -> & Hb). do 2 eexists; split; [reflexivity|]; split; [reflexivity|].
      intros m' Hm' W' HW a1 a2 Ha. eapply Hb; eauto. lia.
  - intros τ1 [IH1 IH2] τ2 [IH3 IH4]. split; intros.
    + rewrite LUt_prod in *. destruct H1 as (a & b & -> & Ha & Hb). do 2 eexists; split; [reflexivity|]; eauto.
    + rewrite LB_prod in *. destruct H1 as (a1 & b1 & a2 & b2 & -> & -> & Ha & Hb). do 4 eexists; split; [reflexivity|]; split; [reflexivity|]; eauto.
  - intros τ1 [IH1 IH2] τ2 [IH3 IH4]. split; intros.
    + rewrite LUt_sum in *. destruct H1 as [(a & -> & Ha)|(a & -> & Ha)]; [left|right]; (eexists; split; [reflexivity|]; eauto).
    + rewrite LB_sum in *. destruct H1 as [(a1 & a2 & -> & -> & Ha)|(a1 & a2 & -> & -> & Ha)]; [left|right]; (do 2 eexists; split; [reflexivity|]; split; [reflexivity|]; eauto).
  - intros ℓ τ _. split; intros.
    + rewrite LUt_forall in *. destruct H1 as (b & -> & Hb). eexists; split; [reflexivity|].
      intros Hl m' Hm' W' HW t. eapply Hb; eauto. lia.
    + rewrite LB_forall in *. destruct H1 as (b1 & b2 & -> & -> & Hb). do 2 eexists; split; [reflexivity|]; split; [reflexivity|].
      intros m' Hm' W' HW t. eapply Hb; eauto. lia.
  - intros ℓ τ _. split; intros.
    + rewrite LUt_lforall in *. destruct H1 as (b & -> & Hb). eexists; split; [reflexivity|].
      intros l Hl m' Hm' W' HW. eapply Hb; eauto. lia.
    + rewrite LB_lforall in *. destruct H1 as (b1 & b2 & -> & -> & Hb). do 2 eexists; split; [reflexivity|]; split; [reflexivity|].
      intros m' Hm' W' HW t. eapply Hb; eauto. lia.
  - intros τ _. split; intros.
    + rewrite LUt_exist in *. destruct H1 as (b & -> & t & Hb). eexists; split; [reflexivity|]. exists t.
      intros m' Hm'. eapply Hb; lia.
    + rewrite LB_exist in *. destruct H1 as (b1 & b2 & -> & -> & t & Hb). do 2 eexists; split; [reflexivity|]; split; [reflexivity|]. exists t.
      intros m' Hm'. eapply Hb; lia.
  - intros τ _. split; intros.
    + rewrite LUt_rec in *. destruct H1 as (b & -> & Hb). eexists; split; [reflexivity|].
      intros m' Hm'. eapply Hb; lia.
    + rewrite LB_rec in *. destruct H1 as (b1 & b2 & -> & -> & Hb). do 2 eexists; split; [reflexivity|]; split; [reflexivity|].
      intros m' Hm'. eapply Hb; lia.
  - intros ℓ t IH. apply PIs_of_PIt; exact IH.
Qed.

Lemma LUt_mono_idx n m W s t v : m ≤ n → LUt n W s t v → LUt m W s t v.
Proof. intros. eapply (proj1 (mono_idx_t t)); eauto. Qed.
Lemma LU_mono_idx n m W s τ v : m ≤ n → LU n W s τ v → LU m W s τ v.
Proof. destruct τ as [ℓ t]. intros. eapply (proj1 (PIs_of_PIt ℓ t (mono_idx_t t))); eauto. Qed.
Lemma LB_mono_idx n m W t v1 v2 : m ≤ n → LB n W t v1 v2 → LB m W t v1 v2.
Proof. intros. eapply (proj2 (mono_idx_t t)); eauto. Qed.
Lemma LV_mono_idx n m W τ v1 v2 : m ≤ n → LV n W τ v1 v2 → LV m W τ v1 v2.
Proof. destruct τ as [ℓ t]. intros. eapply (proj2 (PIs_of_PIt ℓ t (mono_idx_t t))); eauto. Qed.

(* ---- monotonicity in the world ---- *)
Definition PWt (n : nat) (t : type) : Prop :=
  (∀ W W' s v, W ⊆ W' → LUt n W s t v → LUt n W' s t v) ∧
  (∀ W W' v1 v2, W ⊆ W' → LB n W t v1 v2 → LB n W' t v1 v2).
Definition PWs (n : nat) (τ : sectype) : Prop :=
  (∀ W W' s v, W ⊆ W' → LU n W s τ v → LU n W' s τ v) ∧
  (∀ W W' v1 v2, W ⊆ W' → LV n W τ v1 v2 → LV n W' τ v1 v2).

Lemma PWs_of_PWt n ℓ t : PWt n t → PWs n (TSec ℓ t).
Proof.
  intros [IH1 IH2]. split; intros.
  - rewrite LU_sec in *. eauto.
  - rewrite LV_sec in *. destruct H1 as (Ha & Hb & Hc). split; [eauto|split; [eauto|intros Hl; eapply IH2; eauto]].
Qed.

Lemma mono_world_t n :
  (∀ m, m < n → ∀ τ, PWs m τ) → ∀ t, PWt n t.
Proof.
  intros Hlow.
  apply (type_mut _ _ (PWt n) (PWs n)).
  - split; intros; [rewrite LUt_unit in *|rewrite LB_unit in *]; auto.
  - split; intros; [rewrite LUt_bool in *|rewrite LB_bool in *]; auto.
  - split; intros; [rewrite LUt_nat in *|rewrite LB_nat in *]; auto.
  - intros x. split; intros; [rewrite LUt_var in *|rewrite LB_var in *]; auto.
  - intros τ _. split; intros.
    + rewrite LUt_ref in *. destruct H1 as (l & -> & c & Hc & Hl & Hty).
      eexists; split; [reflexivity|]. exists c. auto.
    + rewrite LB_ref in *. intros Hl. destruct (H1 Hl) as (l1 & l2 & -> & -> & Hin).
      do 2 eexists; split; [reflexivity|]; split; [reflexivity|]. auto.
  - intros ℓ τ1 _ τ2 _. split; intros.
    + rewrite LUt_arrow in *. destruct H1 as (b & -> & Hb). eexists; split; [reflexivity|].
      intros Hl m' Hm' W'' HW a Ha. eapply Hb; eauto. eapply sub_trans; eauto.
    + rewrite LB_arrow in *. destruct H1 as (b1 & b2 & -> & -> & Hb). do 2 eexists; split; [reflexivity|]; split; [reflexivity|].
      intros m' Hm' W'' HW a1 a2 Ha. eapply Hb; eauto. eapply sub_trans; eauto.
  - intros τ1 [IH1 IH2] τ2 [IH3 IH4]. split; intros.
    + rewrite LUt_prod in *. destruct H1 as (a & b & -> & Ha & Hb). do 2 eexists; split; [reflexivity|]; eauto.
    + rewrite LB_prod in *. destruct H1 as (a1 & b1 & a2 & b2 & -> & -> & Ha & Hb). do 4 eexists; split; [reflexivity|]; split; [reflexivity|]; eauto.
  - intros τ1 [IH1 IH2] τ2 [IH3 IH4]. split; intros.
    + rewrite LUt_sum in *. destruct H1 as [(a & -> & Ha)|(a & -> & Ha)]; [left|right]; (eexists; split; [reflexivity|]; eauto).
    + rewrite LB_sum in *. destruct H1 as [(a1 & a2 & -> & -> & Ha)|(a1 & a2 & -> & -> & Ha)]; [left|right]; (do 2 eexists; split; [reflexivity|]; split; [reflexivity|]; eauto).
  - intros ℓ τ _. split; intros.
    + rewrite LUt_forall in *. destruct H1 as (b & -> & Hb). eexists; split; [reflexivity|].
      intros Hl m' Hm' W'' HW t. eapply Hb; eauto. eapply sub_trans; eauto.
    + rewrite LB_forall in *. destruct H1 as (b1 & b2 & -> & -> & Hb). do 2 eexists; split; [reflexivity|]; split; [reflexivity|].
      intros m' Hm' W'' HW t. eapply Hb; eauto. eapply sub_trans; eauto.
  - intros ℓ τ _. split; intros.
    + rewrite LUt_lforall in *. destruct H1 as (b & -> & Hb). eexists; split; [reflexivity|].
      intros l Hl m' Hm' W'' HW. eapply Hb; eauto. eapply sub_trans; eauto.
    + rewrite LB_lforall in *. destruct H1 as (b1 & b2 & -> & -> & Hb). do 2 eexists; split; [reflexivity|]; split; [reflexivity|].
      intros m' Hm' W'' HW t. eapply Hb; eauto. eapply sub_trans; eauto.
  - intros τ _. split; intros.
    + rewrite LUt_exist in *. destruct H1 as (b & -> & t & Hb). eexists; split; [reflexivity|]. exists t.
      intros m' Hm'. eapply (proj1 (Hlow m' Hm' _)); eauto.
    + rewrite LB_exist in *. destruct H1 as (b1 & b2 & -> & -> & t & Hb). do 2 eexists; split; [reflexivity|]; split; [reflexivity|]. exists t.
      intros m' Hm'. eapply (proj2 (Hlow m' Hm' _)); eauto.
  - intros τ _. split; intros.
    + rewrite LUt_rec in *. destruct H1 as (b & -> & Hb). eexists; split; [reflexivity|].
      intros m' Hm'. eapply (proj1 (Hlow m' Hm' _)); eauto.
    + rewrite LB_rec in *. destruct H1 as (b1 & b2 & -> & -> & Hb). do 2 eexists; split; [reflexivity|]; split; [reflexivity|].
      intros m' Hm'. eapply (proj2 (Hlow m' Hm' _)); eauto.
  - intros ℓ t IH. apply PWs_of_PWt; exact IH.
Qed.

Lemma mono_world_s n : ∀ τ, PWs n τ.
Proof.
  induction n as [n IH] using lt_wf_ind. intros [ℓ t].
  apply PWs_of_PWt. apply mono_world_t. exact IH.
Qed.

Lemma LUt_mono_world n W W' s t v : W ⊆ W' → LUt n W s t v → LUt n W' s t v.
Proof.
  intros. eapply (proj1 (mono_world_t n (fun m _ => mono_world_s m) t)); eauto.
Qed.
Lemma LU_mono_world n W W' s τ v : W ⊆ W' → LU n W s τ v → LU n W' s τ v.
Proof. intros. eapply (proj1 (mono_world_s n τ)); eauto. Qed.
Lemma LB_mono_world n W W' t v1 v2 : W ⊆ W' → LB n W t v1 v2 → LB n W' t v1 v2.
Proof.
  intros. eapply (proj2 (mono_world_t n (fun m _ => mono_world_s m) t)); eauto.
Qed.
Lemma LV_mono_world n W W' τ v1 v2 : W ⊆ W' → LV n W τ v1 v2 → LV n W' τ v1 v2.
Proof. intros. eapply (proj2 (mono_world_s n τ)); eauto. Qed.

(* ---- binary relation implies the two unary ones; high data is only unary ---- *)
Lemma LV_LU n W τ v1 v2 : LV n W τ v1 v2 → LU n W true τ v1 ∧ LU n W false τ v2.
Proof.
  destruct τ as [ℓ t]. rewrite LV_sec, !LU_sec. tauto.
Qed.
Lemma LV_of_LU_high n W τ v1 v2 :
  ¬ lowt (sec_label τ) → LU n W true τ v1 → LU n W false τ v2 → LV n W τ v1 v2.
Proof.
  destruct τ as [ℓ t]. simpl. intros Hl H1 H2. rewrite LU_sec in H1, H2.
  rewrite LV_sec. split; [|split]; auto. intros Hl'. contradiction.
Qed.
Lemma LV_low_B n W ℓ t v1 v2 : lowt ℓ → LV n W (TSec ℓ t) v1 v2 → LB n W t v1 v2.
Proof. rewrite LV_sec. intros Hl (_ & _ & Hb). auto. Qed.
Lemma LV_of_B n W ℓ t v1 v2 :
  LUt n W true t v1 → LUt n W false t v2 → (lowt ℓ → LB n W t v1 v2) →
  LV n W (TSec ℓ t) v1 v2.
Proof. intros. rewrite LV_sec. auto. Qed.

(* ---- heap satisfaction ---- *)
Lemma HS_HSS n W σ1 σ2 : HS n W σ1 σ2 → HSS n W true σ1 ∧ HSS n W false σ2.
Proof.
  intros [wf Hc]. split; split; auto; intros c l Hin Hl; specialize (Hc c Hin);
    destruct c as [a b τ|a τ|b τ]; simpl in Hl; try discriminate; inversion Hl; subst; simpl.
  - destruct Hc as (v1 & v2 & E1 & E2 & Hv). exists v1; split; [exact E1|]. exact (proj1 (LV_LU _ _ _ _ _ Hv)).
  - destruct Hc as (v & E & Hu). exists v; split; auto.
  - destruct Hc as (v1 & v2 & E1 & E2 & Hv). exists v2; split; [exact E2|]. exact (proj2 (LV_LU _ _ _ _ _ Hv)).
  - destruct Hc as (v & E & Hu). exists v; split; auto.
Qed.

Lemma HS_mono_idx n m W σ1 σ2 : m ≤ n → HS n W σ1 σ2 → HS m W σ1 σ2.
Proof.
  intros Hmn [wf Hc]. split; auto. intros c Hin. specialize (Hc c Hin).
  destruct c as [a b τ|a τ|b τ].
  - destruct Hc as (v1 & v2 & E1 & E2 & Hv). do 2 eexists; split; [exact E1|]; split; [exact E2|].
    eapply LV_mono_idx; eauto.
  - destruct Hc as (v & E & Hu). eexists; split; [exact E|]. eapply LU_mono_idx; eauto.
  - destruct Hc as (v & E & Hu). eexists; split; [exact E|]. eapply LU_mono_idx; eauto.
Qed.

Lemma HSS_mono_idx n m W s σ : m ≤ n → HSS n W s σ → HSS m W s σ.
Proof.
  intros Hmn [wf Hc]. split; auto. intros c l Hin Hl.
  destruct (Hc c l Hin Hl) as (v & E & Hu). eexists; split; [exact E|]. eapply LU_mono_idx; eauto.
Qed.

Lemma HS_empty n : HS n [] ∅ ∅.
Proof.
  split.
  - intros c c' s l Hc. inversion Hc.
  - intros c Hc. inversion Hc.
Qed.

(* allocate a pair of fresh related locations *)
Lemma HS_alloc_both n W σ1 σ2 l1 l2 τ v1 v2 :
  HS n W σ1 σ2 → σ1 !! l1 = None → σ2 !! l2 = None → LV n W τ v1 v2 →
  HS n (CBoth l1 l2 τ :: W) (<[l1 := v1]> σ1) (<[l2 := v2]> σ2).
Proof.
  intros Hhs H1 H2 Hv. pose proof (HS_HSS _ _ _ _ Hhs) as [Ht Hf].
  destruct Hhs as [wf Hc].
  assert (F1 : ∀ c l, c ∈ W → cloc true c = Some l → l ≠ l1).
  { intros c l Hin Hl ->. destruct (proj2 Ht c l1 Hin Hl) as (v & Hv' & _). congruence. }
  assert (F2 : ∀ c l, c ∈ W → cloc false c = Some l → l ≠ l2).
  { intros c l Hin Hl ->. destruct (proj2 Hf c l2 Hin Hl) as (v & Hv' & _). congruence. }
  split.
  - intros c c' s l Hin Hin' E E'.
    apply elem_of_cons in Hin as [->|Hin]; apply elem_of_cons in Hin' as [->|Hin'].
    + reflexivity.
    + exfalso. destruct s; simpl in E; inversion E; subst.
      * eapply F1; eauto.
      * eapply F2; eauto.
    + exfalso. destruct s; simpl in E'; inversion E'; subst.
      * eapply F1; eauto.
      * eapply F2; eauto.
    + eapply wf; eauto.
  - intros c Hin. apply elem_of_cons in Hin as [->|Hin].
    + simpl. exists v1, v2. split; [apply lookup_insert_eq|]. split; [apply lookup_insert_eq|].
      eapply LV_mono_world; [apply sub_cons|auto].
    + specialize (Hc c Hin). destruct c as [a b τ'|a τ'|b τ'].
      * destruct Hc as (w1 & w2 & E1 & E2 & Hw). exists w1, w2.
        rewrite lk_ins_ne by (eapply F1; [exact Hin|reflexivity]).
        rewrite lk_ins_ne by (eapply F2; [exact Hin|reflexivity]).
        repeat split; auto. eapply LV_mono_world; [apply sub_cons|auto].
      * destruct Hc as (w & E & Hw). exists w.
        rewrite lk_ins_ne by (eapply F1; [exact Hin|reflexivity]).
        split; auto. eapply LU_mono_world; [apply sub_cons|auto].
      * destruct Hc as (w & E & Hw). exists w.
        rewrite lk_ins_ne by (eapply F2; [exact Hin|reflexivity]).
        split; auto. eapply LU_mono_world; [apply sub_cons|auto].
Qed.

(* store into one cell on each side *)
Lemma HS_store n W σ1 σ2 c1 c2 l1 l2 v1 v2 :
  HS n W σ1 σ2 → c1 ∈ W → cloc true c1 = Some l1 → c2 ∈ W → cloc false c2 = Some l2 →
  cty c1 = cty c2 →
  (c1 = c2 → LV n W (cty c1) v1 v2) →
  (c1 ≠ c2 → ¬ lowt (sec_label (cty c1))) →
  LU n W true (cty c1) v1 → LU n W false (cty c1) v2 →
  HS n W (<[l1 := v1]> σ1) (<[l2 := v2]> σ2).
Proof.
  intros Hhs Hc1 Hl1 Hc2 Hl2 Hty Hbo Hne Hu1 Hu2.
  destruct Hhs as [wf Hc]. split; [exact wf|].
  intros d Hd. specialize (Hc d Hd).
  destruct d as [a b τ'|a τ'|b τ'].
  - destruct Hc as (w1 & w2 & E1 & E2 & Hv).
    destruct (decide (a = l1)) as [Ha|Ha]; destruct (decide (b = l2)) as [Hb|Hb].
    + subst a b.
      assert (e1 : CBoth l1 l2 τ' = c1) by (eapply wf with (s:=true); [exact Hd|exact Hc1|reflexivity|exact Hl1]).
      assert (e2 : CBoth l1 l2 τ' = c2) by (eapply wf with (s:=false); [exact Hd|exact Hc2|reflexivity|exact Hl2]).
      assert (e : c1 = c2) by congruence.
      specialize (Hbo e). rewrite <- e1 in Hbo. simpl in Hbo.
      exists v1, v2. rewrite !lk_ins. auto.
    + subst a.
      assert (e1 : CBoth l1 b τ' = c1) by (eapply wf with (s:=true); [exact Hd|exact Hc1|reflexivity|exact Hl1]).
      assert (ne : c1 ≠ c2).
      { intros e. rewrite <- e, <- e1 in Hl2. simpl in Hl2. congruence. }
      pose proof (Hne ne) as Hhigh. rewrite <- e1 in Hhigh, Hu1, Hu2. simpl in Hhigh, Hu1, Hu2.
      exists v1, w2. rewrite lk_ins, lk_ins_ne by auto.
      repeat split; auto.
      apply LV_of_LU_high; auto. exact (proj2 (LV_LU _ _ _ _ _ Hv)).
    + subst b.
      assert (e2 : CBoth a l2 τ' = c2) by (eapply wf with (s:=false); [exact Hd|exact Hc2|reflexivity|exact Hl2]).
      assert (ne : c1 ≠ c2).
      { intros e. rewrite e, <- e2 in Hl1. simpl in Hl1. congruence. }
      pose proof (Hne ne) as Hhigh.
      rewrite Hty in Hhigh, Hu1, Hu2. rewrite <- e2 in Hhigh, Hu1, Hu2. simpl in Hhigh, Hu1, Hu2.
      exists w1, v2. rewrite lk_ins, lk_ins_ne by auto.
      repeat split; auto.
      apply LV_of_LU_high; auto. exact (proj1 (LV_LU _ _ _ _ _ Hv)).
    + exists w1, w2. rewrite !lk_ins_ne by auto. auto.
  - destruct Hc as (w & E & Hw).
    destruct (decide (a = l1)) as [Ha|Ha].
    + subst a.
      assert (e1 : CL l1 τ' = c1) by (eapply wf with (s:=true); [exact Hd|exact Hc1|reflexivity|exact Hl1]).
      rewrite <- e1 in Hu1. simpl in Hu1.
      exists v1. rewrite lk_ins. auto.
    + exists w. rewrite lk_ins_ne by auto. auto.
  - destruct Hc as (w & E & Hw).
    destruct (decide (b = l2)) as [Hb|Hb].
    + subst b.
      assert (e2 : CR l2 τ' = c2) by (eapply wf with (s:=false); [exact Hd|exact Hc2|reflexivity|exact Hl2]).
      rewrite Hty in Hu2. rewrite <- e2 in Hu2. simpl in Hu2.
      exists v2. rewrite lk_ins. auto.
    + exists w. rewrite lk_ins_ne by auto. auto.
Qed.

(* one-sided allocation / store *)
Definition cell_s (s : side) (l : loc) (τ : sectype) : cell := if s then CL l τ else CR l τ.

Lemma cloc_cell_s s s' l τ l' : cloc s' (cell_s s l τ) = Some l' → s' = s ∧ l' = l.
Proof. destruct s, s'; simpl; intros Hh; inversion Hh; auto. Qed.

Lemma HSS_alloc n W s σ l τ v :
  HSS n W s σ → σ !! l = None → LU n W s τ v →
  HSS n (cell_s s l τ :: W) s (<[l := v]> σ).
Proof.
  intros [wf Hc] Hnone Hv.
  assert (F : ∀ c l', c ∈ W → cloc s c = Some l' → l' ≠ l).
  { intros c l' Hin Hl ->. destruct (Hc c l Hin Hl) as (w & E & _). congruence. }
  assert (Hcs : cloc s (cell_s s l τ) = Some l) by (destruct s; reflexivity).
  split.
  - intros c c' s' l' Hin Hin' E E'.
    apply elem_of_cons in Hin as [->|Hin]; apply elem_of_cons in Hin' as [->|Hin'].
    + reflexivity.
    + exfalso. destruct (cloc_cell_s _ _ _ _ _ E) as [-> ->]. eapply F; eauto.
    + exfalso. destruct (cloc_cell_s _ _ _ _ _ E') as [-> ->]. eapply F; eauto.
    + eapply wf; eauto.
  - intros c l' Hin Hl. apply elem_of_cons in Hin as [->|Hin].
    + rewrite Hcs in Hl. inversion Hl; subst.
      exists v. rewrite lk_ins. split; auto.
      eapply LU_mono_world; [apply sub_cons|]. destruct s; exact Hv.
    + destruct (Hc c l' Hin Hl) as (w & E & Hw).
      exists w. rewrite lk_ins_ne by (eapply F; eauto).
      split; auto. eapply LU_mono_world; [apply sub_cons|auto].
Qed.

Lemma HSS_store n W s σ c l v :
  HSS n W s σ → c ∈ W → cloc s c = Some l → LU n W s (cty c) v →
  HSS n W s (<[l := v]> σ).
Proof.
  intros [wf Hc] Hin Hl Hu. split; [exact wf|].
  intros d l' Hd Hdl. destruct (decide (l' = l)) as [->|Hne].
  - assert (d = c) by (eapply wf; [exact Hd|exact Hin|exact Hdl|exact Hl]). subst d.
    exists v. rewrite lk_ins. auto.
  - rewrite lk_ins_ne by auto. exact (Hc d l' Hd Hdl).
Qed.

(* the binary expression relation and unary expression relation are trivially true at 0 *)
Lemma E_zero W τ e1 e2 : E 0 W τ e1 e2.
Proof. intros σ1 σ2 k1 k2 v1 v2 σ1' σ2' _ Hk. lia. Qed.
Lemma UE_zero W s τ e : UE 0 W s τ e.
Proof. intros σ k v σ' _ Hk _. lia. Qed.


End sec.
(* ====== END SEMM ====== *)

(* ################ part Rel ################ *)
(* ====== BEGIN REL ====== *)
Section rel.
Context `{SecurityLattice label}.

(* ---- helpers ---- *)
Lemma world_find_dec (W : world) (s : side) (l : loc) :
  (∃ c, c ∈ W ∧ cloc s c = Some l) ∨ ¬ (∃ c, c ∈ W ∧ cloc s c = Some l).
Proof.
  induction W as [|a W IH].
  - right. intros [c [Hc _]]. inversion Hc.
  - destruct (decide (cloc s a = Some l)) as [E|E].
    + left. exists a. split; [left|exact E].
    + destruct IH as [[c [Hc E']]|IH].
      * left. exists c. split; [right; exact Hc|exact E'].
      * right. intros [c [Hc E']]. apply elem_of_cons in Hc as [->|Hc].
        -- exact (E E').
        -- apply IH. exists c. split; assumption.
Qed.

Lemma newcells_old W W1 s c l :
  wwf W1 → W ⊆ W1 → newcells s W W1 → c ∈ W1 → cloc (negb s) c = Some l → c ∈ W.
Proof.
  intros Hwf Hsub Hn Hc E.
  destruct (world_find_dec W (negb s) l) as [[c' [Hc' E']]|Hno].
  - assert (c' = c) as ->. { eapply Hwf; [apply Hsub; exact Hc'|exact Hc|exact E'|exact E]. }
    exact Hc'.
  - exfalso.
    assert (Hn' : c ∉ W) by (intros HcW; apply Hno; exists c; split; assumption).
    pose proof (Hn c Hc Hn') as H0. rewrite H0 in E. discriminate.
Qed.

Lemma LU_up a m W W' s τ v : m ≤ a → W ⊆ W' → LU a W s τ v → LU m W' s τ v.
Proof. intros H1 H2 H3. apply LU_mono_world with W; [exact H2|]. eapply LU_mono_idx; eauto. Qed.

Lemma world_sub_trans (W1 W2 W3 : world) : W1 ⊆ W2 → W2 ⊆ W3 → W1 ⊆ W3.
Proof. intros H1 H2 c Hc. apply H2, H1, Hc. Qed.

(* ---- binary ---- *)
Lemma E_val n W τ v1 v2 : LV n W τ v1 v2 → E n W τ (# v1) (# v2).
Proof.
  intros Hv σ1 σ2 k1 k2 v1' v2' σ1' σ2' Hh Hk r1 r2.
  apply nsteps_val in r1 as (-> & -> & ->). apply nsteps_val in r2 as (-> & -> & ->).
  exists W. replace (n - 0 - 0) with n by lia.
  split; [intros c Hc; exact Hc|]. split; assumption.
Qed.

Lemma E_bind n W τ τ' K1 K2 e1 e2 :
  E n W τ e1 e2 →
  (∀ m W' v1 v2, m ≤ n → W ⊆ W' → LV m W' τ v1 v2 → E m W' τ' (fill K1 (# v1)) (fill K2 (# v2))) →
  E n W τ' (fill K1 e1) (fill K2 e2).
Proof.
  intros HE HK σ1 σ2 k1 k2 v1 v2 σ1' σ2' Hh Hk r1 r2.
  apply nsteps_bind in r1 as (n1 & n1' & u1 & s1 & -> & r1a & r1b).
  apply nsteps_bind in r2 as (n2 & n2' & u2 & s2 & -> & r2a & r2b).
  destruct (HE σ1 σ2 n1 n2 u1 u2 s1 s2 Hh ltac:(lia) r1a r2a) as (W' & Hw & Hh' & Hl).
  destruct (HK (n - n1 - n2) W' u1 u2 ltac:(lia) Hw Hl s1 s2 n1' n2' v1 v2 σ1' σ2' Hh'
    ltac:(lia) r1b r2b) as (W'' & Hw' & Hh'' & Hl').
  exists W''. split; [eapply world_sub_trans; eauto|].
  replace (n - (n1 + n1') - (n2 + n2')) with (n - n1 - n2 - n1' - n2') by lia.
  split; assumption.
Qed.

Lemma E_pure n W τ e1 e1' e2 e2' :
  pure_step e1 e1' → pure_step e2 e2' →
  (2 ≤ n → E (n - 2) W τ e1' e2') → E n W τ e1 e2.
Proof.
  intros P1 P2 HP σ1 σ2 k1 k2 v1 v2 σ1' σ2' Hh Hk r1 r2.
  destruct (nsteps_pure _ _ _ _ _ _ P1 r1) as (k1' & -> & r1').
  destruct (nsteps_pure _ _ _ _ _ _ P2 r2) as (k2' & -> & r2').
  destruct (HP ltac:(lia) σ1 σ2 k1' k2' v1 v2 σ1' σ2' (HS_mono_idx n (n - 2) _ _ _ ltac:(lia) Hh)
    ltac:(lia) r1' r2') as (W' & Hw & Hh' & Hl).
  exists W'. replace (n - S k1' - S k2') with (n - 2 - k1' - k2') by lia.
  split; [exact Hw|]. split; assumption.
Qed.

Lemma E_incl n W τ τ' e1 e2 :
  (∀ m W' v1 v2, m ≤ n → W ⊆ W' → LV m W' τ v1 v2 → LV m W' τ' v1 v2) →
  E n W τ e1 e2 → E n W τ' e1 e2.
Proof.
  intros Hi HE σ1 σ2 k1 k2 v1 v2 σ1' σ2' Hh Hk r1 r2.
  destruct (HE σ1 σ2 k1 k2 v1 v2 σ1' σ2' Hh Hk r1 r2) as (W' & Hw & Hh' & Hl).
  exists W'. split; [exact Hw|]. split; [exact Hh'|].
  apply Hi; [lia|exact Hw|exact Hl].
Qed.

(* ---- unary ---- *)
Lemma UE_val n W s τ v : LU n W s τ v → UE n W s τ (# v).
Proof.
  intros Hv σ k v' σ' Hh Hk r.
  apply nsteps_val in r as (-> & -> & ->).
  exists W. replace (n - 0) with n by lia.
  split; [intros c Hc; exact Hc|]. split; [exact Hh|]. split; [exact Hv|].
  split; [intros c l _ _ _; reflexivity|]. intros c Hc Hn. contradiction.
Qed.

Lemma UE_bind n W s τ τ' K e :
  UE n W s τ e →
  (∀ m W' v, m ≤ n → W ⊆ W' → LU m W' s τ v → UE m W' s τ' (fill K (# v))) →
  UE n W s τ' (fill K e).
Proof.
  intros HU HK σ k v σ' Hh Hk r.
  apply nsteps_bind in r as (n1 & n2 & u & s1 & -> & r1 & r2).
  destruct (HU σ n1 u s1 Hh ltac:(lia) r1) as (W' & Hw & Hh' & Hl & Hf & Hnc).
  destruct (HK (n - n1) W' u ltac:(lia) Hw Hl s1 n2 v σ' Hh' ltac:(lia) r2)
    as (W'' & Hw' & Hh'' & Hl' & Hf' & Hnc').
  exists W''. split; [eapply world_sub_trans; eauto|].
  replace (n - (n1 + n2)) with (n - n1 - n2) by lia.
  split; [exact Hh''|]. split; [exact Hl'|]. split.
  - intros c l Hc Hlow E. rewrite <- (Hf c l Hc Hlow E). apply (Hf' c l (Hw c Hc) Hlow E).
  - intros c Hc HcW.
    destruct (cloc (negb s) c) as [l|] eqn:E; [exfalso|reflexivity].
    assert (HcW' : c ∈ W').
    { exact (newcells_old W' W'' s c l (proj1 Hh'') Hw' Hnc' Hc E). }
    pose proof (Hnc c HcW' HcW) as H0. rewrite E in H0. discriminate.
Qed.

Lemma UE_pure n W s τ e e' :
  pure_step e e' → (1 ≤ n → UE (n - 1) W s τ e') → UE n W s τ e.
Proof.
  intros P HP σ k v σ' Hh Hk r.
  destruct (nsteps_pure _ _ _ _ _ _ P r) as (k' & -> & r').
  destruct (HP ltac:(lia) σ k' v σ' (HSS_mono_idx n (n - 1) _ _ _ ltac:(lia) Hh) ltac:(lia) r')
    as (W' & Hw & Hh' & Hl & Hf & Hnc).
  exists W'. replace (n - S k') with (n - 1 - k') by lia.
  exact (conj Hw (conj Hh' (conj Hl (conj Hf Hnc)))).
Qed.

Lemma UE_incl n W s τ τ' e :
  (∀ m W' v, m ≤ n → W ⊆ W' → LU m W' s τ v → LU m W' s τ' v) →
  UE n W s τ e → UE n W s τ' e.
Proof.
  intros Hi HU σ k v σ' Hh Hk r.
  destruct (HU σ k v σ' Hh Hk r) as (W' & Hw & Hh' & Hl & Hf & Hnc).
  exists W'. split; [exact Hw|]. split; [exact Hh'|]. split; [|split; assumption].
  apply Hi; [lia|exact Hw|exact Hl].
Qed.

(* two independent one-sided runs of a high-typed expression give a binary run *)
Lemma E_of_UE n W τ e1 e2 :
  ¬ lowt (sec_label τ) → UE n W true τ e1 → UE n W false τ e2 → E n W τ e1 e2.
Proof.
  intros Hlow U1 U2 σ1 σ2 k1 k2 v1 v2 σ1' σ2' Hhs Hk r1 r2.
  destruct (HS_HSS _ _ _ _ Hhs) as [H1 H2].
  destruct (U1 σ1 k1 v1 σ1' H1 ltac:(lia) r1) as (W1 & Hw1 & Hs1 & Hl1 & Hf1 & Hn1).
  destruct (U2 σ2 k2 v2 σ2' H2 ltac:(lia) r2) as (W2 & Hw2 & Hs2 & Hl2 & Hf2 & Hn2).
  destruct Hhs as [Hwf Hhs'].
  destruct Hs1 as [Hwf1 Hs1]. destruct Hs2 as [Hwf2 Hs2].
  assert (Hup1 : ∀ c l, c ∈ W1 → cloc false c = Some l → c ∈ W).
  { intros c l Hc E. exact (newcells_old W W1 true c l Hwf1 Hw1 Hn1 Hc E). }
  assert (Hup2 : ∀ c l, c ∈ W2 → cloc true c = Some l → c ∈ W).
  { intros c l Hc E. exact (newcells_old W W2 false c l Hwf2 Hw2 Hn2 Hc E). }
  assert (Hs1W : W1 ⊆ W1 ++ W2) by (intros c Hc; apply elem_of_app; left; exact Hc).
  assert (Hs2W : W2 ⊆ W1 ++ W2) by (intros c Hc; apply elem_of_app; right; exact Hc).
  assert (hle1 : n - k1 - k2 ≤ n - k1) by lia.
  assert (hle2 : n - k1 - k2 ≤ n - k2) by lia.
  exists (W1 ++ W2). split.
  { intros c Hc. apply Hs1W, Hw1, Hc. }
  split.
  - split.
    + intros c c' s l Hc Hc' E E'.
      apply elem_of_app in Hc as [Hc|Hc]; apply elem_of_app in Hc' as [Hc'|Hc'].
      * eapply Hwf1; eauto.
      * destruct s.
        -- assert (c' ∈ W) by (eapply Hup2; eauto).
           eapply Hwf1; [exact Hc|apply Hw1; assumption|exact E|exact E'].
        -- assert (c ∈ W) by (eapply Hup1; eauto).
           eapply Hwf2; [apply Hw2; assumption|exact Hc'|exact E|exact E'].
      * destruct s.
        -- assert (c ∈ W) by (eapply Hup2; eauto).
           eapply Hwf1; [apply Hw1; assumption|exact Hc'|exact E|exact E'].
        -- assert (c' ∈ W) by (eapply Hup1; eauto).
           eapply Hwf2; [exact Hc|apply Hw2; assumption|exact E|exact E'].
      * eapply Hwf2; eauto.
    + intros c Hc. apply elem_of_app in Hc as Hc0.
      destruct c as [l1 l2 τ0|l τ0|l τ0].
      * assert (HcW : CBoth l1 l2 τ0 ∈ W).
        { destruct Hc0 as [Hc0|Hc0].
          - eapply Hup1; [exact Hc0|reflexivity].
          - eapply Hup2; [exact Hc0|reflexivity]. }
        destruct (Hhs' _ HcW) as (a1 & a2 & Ea1 & Ea2 & Hv).
        destruct (Hs1 (CBoth l1 l2 τ0) l1 (Hw1 _ HcW) eq_refl) as (u1 & Eu1 & Lu1).
        destruct (Hs2 (CBoth l1 l2 τ0) l2 (Hw2 _ HcW) eq_refl) as (u2 & Eu2 & Lu2).
        simpl in Lu1, Lu2.
        exists u1, u2. split; [exact Eu1|]. split; [exact Eu2|].
        pose proof (LU_up _ _ _ (W1 ++ W2) _ _ _ hle1 Hs1W Lu1) as Lu1'.
        pose proof (LU_up _ _ _ (W1 ++ W2) _ _ _ hle2 Hs2W Lu2) as Lu2'.
        destruct τ0 as [ℓ t].
        destruct (lowt_dec ℓ) as [Hl|Hl].
        -- apply LV_of_B.
           ++ exact (proj1 (LU_sec _ _ _ _ _ _) Lu1').
           ++ exact (proj1 (LU_sec _ _ _ _ _ _) Lu2').
           ++ intros _.
              assert (Fz1 := Hf1 (CBoth l1 l2 (TSec ℓ t)) l1 HcW Hl eq_refl).
              assert (Fz2 := Hf2 (CBoth l1 l2 (TSec ℓ t)) l2 HcW Hl eq_refl).
              rewrite Eu1, Ea1 in Fz1. rewrite Eu2, Ea2 in Fz2.
              injection Fz1 as <-. injection Fz2 as <-.
              apply LB_mono_world with W; [intros c Hc'; apply Hs1W, Hw1, Hc'|].
              apply LB_mono_idx with n; [lia|].
              exact (LV_low_B _ _ _ _ _ _ Hl Hv).
        -- apply LV_of_LU_high; assumption.
      * assert (Hc1 : CL l τ0 ∈ W1).
        { destruct Hc0 as [Hc0|Hc0]; [exact Hc0|].
          apply Hw1. eapply Hup2; [exact Hc0|reflexivity]. }
        destruct (Hs1 (CL l τ0) l Hc1 eq_refl) as (u & Eu & Lu).
        exists u. split; [exact Eu|].
        exact (LU_up _ _ _ _ _ _ _ hle1 Hs1W Lu).
      * assert (Hc2 : CR l τ0 ∈ W2).
        { destruct Hc0 as [Hc0|Hc0]; [|exact Hc0].
          apply Hw2. eapply Hup1; [exact Hc0|reflexivity]. }
        destruct (Hs2 (CR l τ0) l Hc2 eq_refl) as (u & Eu & Lu).
        exists u. split; [exact Eu|].
        exact (LU_up _ _ _ _ _ _ _ hle2 Hs2W Lu).
  - apply LV_of_LU_high; [exact Hlow| |].
    + exact (LU_up _ _ _ _ _ _ _ hle1 Hs1W Hl1).
    + exact (LU_up _ _ _ _ _ _ _ hle2 Hs2W Hl2).
Qed.

End rel.
(* ====== END REL ====== *)

(* ################ part Rel2 ################ *)
(* ====== BEGIN REL2 ====== *)
Section sec.
Context `{SecurityLattice label}.

(* ---- stateful redexes, binary ---- *)
Lemma E_alloc n W τ v1 v2 :
  LV n W τ v1 v2 →
  E n W (TSec (LLabel bot) (TRef τ)) (Alloc (# v1)) (Alloc (# v2)).
Proof.
  intros HV σ1 σ2 k1 k2 w1 w2 σ1' σ2' HS Hk r1 r2.
  apply nsteps_alloc in r1 as (l1 & -> & Hl1 & -> & ->).
  apply nsteps_alloc in r2 as (l2 & -> & Hl2 & -> & ->).
  exists (CBoth l1 l2 τ :: W). split; [|split].
  - intros c Hc. apply elem_of_cons. by right.
  - apply HS_mono_idx with (n := n); [lia|].
    by apply HS_alloc_both.
  - apply LV_of_B.
    + apply LUt_ref. exists l1. split; [reflexivity|].
      exists (CBoth l1 l2 τ). split; [apply elem_of_cons; by left|]. split; reflexivity.
    + apply LUt_ref. exists l2. split; [reflexivity|].
      exists (CBoth l1 l2 τ). split; [apply elem_of_cons; by left|]. split; reflexivity.
    + intros _. apply LB_ref. intros _. exists l1, l2.
      repeat split. apply elem_of_cons. by left.
Qed.

Lemma E_store n W ℓ τ p1 p2 v1 v2 :
  LV n W (TSec ℓ (TRef τ)) p1 p2 → (lowt (sec_label τ) → lowt ℓ) → LV n W τ v1 v2 →
  E n W (TSec (LLabel bot) TUnit) (Store (# p1) (# v1)) (Store (# p2) (# v2)).
Proof.
  intros HP Hlow HV σ1 σ2 k1 k2 w1 w2 σ1' σ2' HS Hk r1 r2.
  apply LV_sec in HP as (HP1 & HP2 & HB).
  apply LUt_ref in HP1 as (l1 & -> & c1 & Hc1 & Hl1 & Hty1).
  apply LUt_ref in HP2 as (l2 & -> & c2 & Hc2 & Hl2 & Hty2).
  apply nsteps_store in r1 as (-> & _ & -> & ->).
  apply nsteps_store in r2 as (-> & _ & -> & ->).
  destruct (LV_LU _ _ _ _ _ HV) as [HU1 HU2].
  exists W. split; [reflexivity|]. split.
  - apply HS_mono_idx with (n := n); [lia|].
    destruct (lowt_dec (sec_label τ)) as [Hl|Hl].
    + destruct (LB_ref n W τ (LocV l1) (LocV l2)) as [Hf _].
      destruct (Hf (HB (Hlow Hl)) Hl) as (a & b & Ha & Hb & Hin).
      injection Ha as <-. injection Hb as <-.
      apply (HS_store n W σ1 σ2 (CBoth l1 l2 τ) (CBoth l1 l2 τ) l1 l2 v1 v2); try assumption; try reflexivity.
      * intros _. exact HV.
      * intros Hne. exfalso. apply Hne. reflexivity.
    + apply (HS_store n W σ1 σ2 c1 c2 l1 l2 v1 v2); try assumption.
      * congruence.
      * intros ->. rewrite Hty1. exact HV.
      * intros _. rewrite Hty1. exact Hl.
      * rewrite Hty1. exact HU1.
      * rewrite Hty1. exact HU2.
  - apply LV_of_B.
    + apply LUt_unit. reflexivity.
    + apply LUt_unit. reflexivity.
    + intros _. apply LB_unit. exact I.
Qed.

Lemma E_load n W ℓ τ τ' p1 p2 :
  LV n W (TSec ℓ (TRef τ)) p1 p2 →
  (∀ m W' v1 v2, m ≤ n → W ⊆ W' → LV m W' τ v1 v2 → LV m W' τ' v1 v2) →
  (∀ m W' s v, m ≤ n → W ⊆ W' → LU m W' s τ v → LU m W' s τ' v) →
  (¬ lowt ℓ → ¬ lowt (sec_label τ')) →
  (¬ lowt (sec_label τ) → ¬ lowt (sec_label τ')) →
  E n W τ' (Load (# p1)) (Load (# p2)).
Proof.
  intros HP Hincl HinclU H4 H5 σ1 σ2 k1 k2 w1 w2 σ1' σ2' HS Hk r1 r2.
  apply LV_sec in HP as (HP1 & HP2 & HB).
  apply LUt_ref in HP1 as (l1 & -> & c1 & Hc1 & Hl1 & Hty1).
  apply LUt_ref in HP2 as (l2 & -> & c2 & Hc2 & Hl2 & Hty2).
  apply nsteps_load in r1 as (-> & Hv1 & ->).
  apply nsteps_load in r2 as (-> & Hv2 & ->).
  exists W. split; [reflexivity|]. split.
  - apply HS_mono_idx with (n := n); [lia|]. exact HS.
  - assert (Hhigh : ¬ lowt (sec_label τ') →
      LU (n - 1 - 1) W true τ' w1 ∧ LU (n - 1 - 1) W false τ' w2 → LV (n - 1 - 1) W τ' w1 w2).
    { intros Hn [HA HB']. by apply LV_of_LU_high. }
    assert (HU : LU (n - 1 - 1) W true τ' w1 ∧ LU (n - 1 - 1) W false τ' w2).
    { destruct (HS_HSS _ _ _ _ HS) as [HS1 HS2].
      destruct HS1 as [_ HS1]. destruct HS2 as [_ HS2].
      destruct (HS1 c1 l1 Hc1 Hl1) as (u1 & Hu1 & HU1).
      destruct (HS2 c2 l2 Hc2 Hl2) as (u2 & Hu2 & HU2).
      rewrite Hv1 in Hu1. injection Hu1 as <-.
      rewrite Hv2 in Hu2. injection Hu2 as <-.
      rewrite Hty1 in HU1. rewrite Hty2 in HU2.
      split; apply HinclU; try lia; try reflexivity;
        eapply LU_mono_idx; try eassumption; lia. }
    destruct (lowt_dec ℓ) as [Hl|Hl]; destruct (lowt_dec (sec_label τ)) as [Hl'|Hl'].
    + destruct (LB_ref n W τ (LocV l1) (LocV l2)) as [Hf _].
      destruct (Hf (HB Hl) Hl') as (a & b & Ha & Hb & Hin).
      injection Ha as <-. injection Hb as <-.
      destruct HS as [_ HS].
      destruct (HS _ Hin) as (u1 & u2 & Hu1 & Hu2 & HV).
      rewrite Hv1 in Hu1. rewrite Hv2 in Hu2.
      injection Hu1 as <-. injection Hu2 as <-.
      apply Hincl; [lia|reflexivity|].
      apply LV_mono_idx with (n := n); [lia|exact HV].
    + apply Hhigh; [by apply H5|exact HU].
    + apply Hhigh; [by apply H4|exact HU].
    + apply Hhigh; [by apply H4|exact HU].
Qed.

(* ---- stateful redexes, unary ---- *)
Lemma UE_alloc n W s τ v :
  LU n W s τ v → UE n W s (TSec (LLabel bot) (TRef τ)) (Alloc (# v)).
Proof.
  intros HU σ k w σ' HS Hk r.
  apply nsteps_alloc in r as (l & -> & Hl & -> & ->).
  exists (cell_s s l τ :: W). split; [|split; [|split; [|split]]].
  - intros c Hc. apply elem_of_cons. by right.
  - apply HSS_mono_idx with (n := n); [lia|].
    by apply HSS_alloc.
  - apply LU_sec. apply LUt_ref. exists l. split; [reflexivity|].
    exists (cell_s s l τ). split; [apply elem_of_cons; by left|].
    destruct s; split; reflexivity.
  - intros c l' Hc Hlow Hcl'.
    destruct HS as [_ HS].
    destruct (HS c l' Hc Hcl') as (u & Hu & _).
    assert (l' ≠ l) by (intros ->; congruence).
    apply lookup_insert_ne; congruence.
  - intros c Hc Hn.
    apply elem_of_cons in Hc as [->|Hc]; [|contradiction].
    destruct s; reflexivity.
Qed.

Lemma UE_store n W s ℓ τ p v :
  LU n W s (TSec ℓ (TRef τ)) p → ¬ lowt (sec_label τ) → LU n W s τ v →
  UE n W s (TSec (LLabel bot) TUnit) (Store (# p) (# v)).
Proof.
  intros HP Hlow HU σ k w σ' HS Hk r.
  apply LU_sec in HP. apply LUt_ref in HP as (l & -> & c & Hc & Hl & Hty).
  apply nsteps_store in r as (-> & _ & -> & ->).
  exists W. split; [reflexivity|]. split; [|split; [|split]].
  - apply HSS_mono_idx with (n := n); [lia|].
    apply HSS_store with (c := c); try assumption.
    rewrite Hty. exact HU.
  - apply LU_sec, LUt_unit. reflexivity.
  - intros c' l' Hc' Hlow' Hcl'.
    destruct (decide (l' = l)) as [->|Hne].
    + exfalso. destruct HS as [Hwwf _].
      assert (c' = c) as -> by (eapply Hwwf; eassumption).
      rewrite Hty in Hlow'. contradiction.
    + apply lookup_insert_ne; congruence.
  - intros c' Hc' Hn. contradiction.
Qed.

Lemma UE_load n W s ℓ τ τ' p :
  LU n W s (TSec ℓ (TRef τ)) p →
  (∀ m W' v, m ≤ n → W ⊆ W' → LU m W' s τ v → LU m W' s τ' v) →
  UE n W s τ' (Load (# p)).
Proof.
  intros HP Hincl σ k w σ' HS Hk r.
  apply LU_sec in HP. apply LUt_ref in HP as (l & -> & c & Hc & Hl & Hty).
  apply nsteps_load in r as (-> & Hv & ->).
  exists W. split; [reflexivity|]. split; [|split; [|split]].
  - apply HSS_mono_idx with (n := n); [lia|]. exact HS.
  - destruct HS as [_ HS].
    destruct (HS c l Hc Hl) as (u & Hu & HU).
    rewrite Hv in Hu. injection Hu as <-.
    rewrite Hty in HU.
    apply Hincl; [lia|reflexivity|].
    apply LU_mono_idx with (n := n); [lia|exact HU].
  - intros c' l' _ _ _. reflexivity.
  - intros c' Hc' Hn. contradiction.
Qed.

End sec.
(* ====== END REL2 ====== *)

(* ################ part Sub ################ *)
(* ====== BEGIN SUB ====== *)
Section sub.
Context `{SecurityLattice label}.

Scheme subtype_ind2 := Induction for subtype Sort Prop
  with secsubtype_ind2 := Induction for secsubtype Sort Prop.
Combined Scheme subtype_mind from subtype_ind2, secsubtype_ind2.

Definition SubP (t t' : type) : Prop := ∀ θ n W,
  (∀ s v, LUt n W s (csub_ty θ t) v → LUt n W s (csub_ty θ t') v) ∧
  (∀ v1 v2, LB n W (csub_ty θ t) v1 v2 → LB n W (csub_ty θ t') v1 v2).

Definition SSubP (τ τ' : sectype) : Prop := ∀ θ n W,
  (∀ s v, LU n W s (csub θ τ) v → LU n W s (csub θ τ') v) ∧
  (∀ v1 v2, LV n W (csub θ τ) v1 v2 → LV n W (csub θ τ') v1 v2).

Lemma rec_eq θ τ :
  (csub (upt θ) τ).|[TRec (csub (upt θ) τ)/] = csub θ (τ.|[TRec τ/]).
Proof.
  rewrite csub_inst_ty, csub_ty_rec. rewrite csub_up_ty. reflexivity.
Qed.

Lemma subtype_sound_aux :
  (∀ t t', t <: t' → SubP t t') ∧ (∀ τ τ', τ <:ₛ τ' → SSubP τ τ').
Proof.
  apply subtype_mind.
  - intros t θ n W. split; auto.
  - intros t1 t2 t3 _ IH1 _ IH2 θ n W. split.
    + intros s v H1. apply (IH2 θ n W), (IH1 θ n W), H1.
    + intros v1 v2 H1. apply (IH2 θ n W), (IH1 θ n W), H1.
  - (* arrow *)
    intros τ1 τ1' τ2 τ2' ℓ1 ℓ2 _ IH1 _ IH2 Hf θ n W.
    rewrite !csub_ty_arrow. split.
    + intros s v. rewrite !LUt_arrow. intros [b [-> Hb]]. exists b. split; [reflexivity|].
      intros Hlow m Hm W' HW a Ha.
      assert (Hlow' : ¬ lowt ℓ1.[θ.2]) by exact (flowsto_high _ _ _ Hf Hlow).
      eapply UE_incl.
      * intros m' W'' v _ _ HH. exact (proj1 (IH2 θ m' W'') s v HH).
      * apply (Hb Hlow' m Hm W' HW a). exact (proj1 (IH1 θ m W') s a Ha).
    + intros v1 v2. rewrite !LB_arrow. intros [b1 [b2 [-> [-> HH]]]].
      exists b1, b2. repeat split. intros m Hm W' HW a1 a2 Ha.
      eapply E_incl.
      * intros m' W'' w1 w2 _ _ HH'. exact (proj2 (IH2 θ m' W'') w1 w2 HH').
      * apply (HH m Hm W' HW a1 a2). exact (proj2 (IH1 θ m W') a1 a2 Ha).
  - (* forall *)
    intros τ1 τ2 ℓ1 ℓ2 Hf _ IH θ n W.
    rewrite !csub_ty_forall. split.
    + intros s v. rewrite !LUt_forall. intros [e [-> He]]. exists e. split; [reflexivity|].
      intros Hlow m Hm W' HW t.
      assert (Hlow' : ¬ lowt ℓ1.[θ.2]) by exact (flowsto_high _ _ _ Hf Hlow).
      rewrite csub_up_ty.
      eapply UE_incl.
      * intros m' W'' v _ _ HH. exact (proj1 (IH (t .: θ.1, θ.2) m' W'') s v HH).
      * specialize (He Hlow' m Hm W' HW t). rewrite csub_up_ty in He. exact He.
    + intros v1 v2. rewrite !LB_forall. intros [e1 [e2 [-> [-> HH]]]].
      exists e1, e2. repeat split. intros m Hm W' HW t.
      rewrite csub_up_ty. eapply E_incl.
      * intros m' W'' w1 w2 _ _ HH'. exact (proj2 (IH (t .: θ.1, θ.2) m' W'') w1 w2 HH').
      * specialize (HH m Hm W' HW t). rewrite csub_up_ty in HH. exact HH.
  - (* label forall *)
    intros τ1 τ2 ℓ1 ℓ2 Hf _ IH θ n W.
    rewrite !csub_ty_lforall. split.
    + intros s v. rewrite !LUt_lforall. intros [e [-> He]]. exists e. split; [reflexivity|].
      intros ℓ' Hlow m Hm W' HW.
      assert (Hlow' : ¬ lowt (ℓ1.[up θ.2]).[ℓ'/]).
      { exact (flowsto_high _ _ (ℓ' .: ids) (flowsto_subst _ _ (up θ.2) Hf) Hlow). }
      rewrite csub_up_lbl.
      eapply UE_incl.
      * intros m' W'' v _ _ HH. exact (proj1 (IH (θ.1, ℓ' .: θ.2) m' W'') s v HH).
      * specialize (He ℓ' Hlow' m Hm W' HW). rewrite csub_up_lbl in He. exact He.
    + intros v1 v2. rewrite !LB_lforall. intros [e1 [e2 [-> [-> HH]]]].
      exists e1, e2. repeat split. intros m Hm W' HW ℓ'.
      rewrite csub_up_lbl. eapply E_incl.
      * intros m' W'' w1 w2 _ _ HH'. exact (proj2 (IH (θ.1, ℓ' .: θ.2) m' W'') w1 w2 HH').
      * specialize (HH m Hm W' HW ℓ'). rewrite csub_up_lbl in HH. exact HH.
  - (* prod *)
    intros τ1 τ1' τ2 τ2' _ IH1 _ IH2 θ n W.
    rewrite !csub_ty_prod. split.
    + intros s v. rewrite !LUt_prod. intros [a [b [-> [Ha Hb]]]].
      exists a, b. repeat split.
      * exact (proj1 (IH1 θ n W) s a Ha).
      * exact (proj1 (IH2 θ n W) s b Hb).
    + intros v1 v2. rewrite !LB_prod. intros [a1 [b1 [a2 [b2 [-> [-> [Ha Hb]]]]]]].
      exists a1, b1, a2, b2. repeat split.
      * exact (proj2 (IH1 θ n W) a1 a2 Ha).
      * exact (proj2 (IH2 θ n W) b1 b2 Hb).
  - (* sum *)
    intros τ1 τ1' τ2 τ2' _ IH1 _ IH2 θ n W.
    rewrite !csub_ty_sum. split.
    + intros s v. rewrite !LUt_sum. intros [[a [-> Ha]]|[a [-> Ha]]].
      * left. exists a. split; [reflexivity|]. exact (proj1 (IH1 θ n W) s a Ha).
      * right. exists a. split; [reflexivity|]. exact (proj1 (IH2 θ n W) s a Ha).
    + intros v1 v2. rewrite !LB_sum. intros [[a1 [a2 [-> [-> Ha]]]]|[a1 [a2 [-> [-> Ha]]]]].
      * left. exists a1, a2. repeat split. exact (proj2 (IH1 θ n W) a1 a2 Ha).
      * right. exists a1, a2. repeat split. exact (proj2 (IH2 θ n W) a1 a2 Ha).
  - (* rec *)
    intros τ1 τ2 _ IH θ n W.
    rewrite !csub_ty_rec. split.
    + intros s v. rewrite !LUt_rec. intros [a [-> Ha]]. exists a. split; [reflexivity|].
      intros m Hm. specialize (Ha m Hm). rewrite !rec_eq in *.
      exact (proj1 (IH θ m W) s a Ha).
    + intros v1 v2. rewrite !LB_rec. intros [a1 [a2 [-> [-> Ha]]]].
      exists a1, a2. repeat split. intros m Hm. specialize (Ha m Hm). rewrite !rec_eq in *.
      exact (proj2 (IH θ m W) a1 a2 Ha).
  - (* sec *)
    intros ℓ ℓ' t t' Hf _ IH θ n W.
    rewrite !csub_sec. split.
    + intros s v. rewrite !LU_sec. exact (proj1 (IH θ n W) s v).
    + intros v1 v2. rewrite !LV_sec. intros [H1 [H2 H3]].
      split; [exact (proj1 (IH θ n W) _ _ H1)|].
      split; [exact (proj1 (IH θ n W) _ _ H2)|].
      intros Hl. apply (proj2 (IH θ n W)), H3.
      exact (flowsto_low _ _ _ Hf Hl).
Qed.

(* Main soundness statement, by induction on the (mutual) subtyping derivation,
   for every closing substitution θ, index n and world W. *)
Lemma subtype_sound :
  (∀ t t', t <: t' → ∀ θ n W,
      (∀ s v, LUt n W s (csub_ty θ t) v → LUt n W s (csub_ty θ t') v) ∧
      (∀ v1 v2, LB n W (csub_ty θ t) v1 v2 → LB n W (csub_ty θ t') v1 v2)).
Proof. exact (proj1 subtype_sound_aux). Qed.

Lemma secsubtype_sound :
  (∀ τ τ', τ <:ₛ τ' → ∀ θ n W,
      (∀ s v, LU n W s (csub θ τ) v → LU n W s (csub θ τ') v) ∧
      (∀ v1 v2, LV n W (csub θ τ) v1 v2 → LV n W (csub θ τ') v1 v2)).
Proof. exact (proj2 subtype_sound_aux). Qed.

Corollary secsubtype_LU θ τ τ' n W s v :
  τ <:ₛ τ' → LU n W s (csub θ τ) v → LU n W s (csub θ τ') v.
Proof. intros H1 H2. exact (proj1 (secsubtype_sound _ _ H1 θ n W) s v H2). Qed.

Corollary secsubtype_LV θ τ τ' n W v1 v2 :
  τ <:ₛ τ' → LV n W (csub θ τ) v1 v2 → LV n W (csub θ τ') v1 v2.
Proof. intros H1 H2. exact (proj2 (secsubtype_sound _ _ H1 θ n W) v1 v2 H2). Qed.

(* labels of related types: subtyping preserves "highness" of the label *)
Lemma secsubtype_label τ τ' : τ <:ₛ τ' → sec_label τ ⊑ₛ sec_label τ'.
Proof. intros Hs. destruct Hs. simpl. assumption. Qed.

End sub.
(* ====== END SUB ====== *)

(* ################ part Judg ################ *)
(* ====== BEGIN JUDG ====== *)
Section judg.
Context `{SecurityLattice label}.

(* value-closing substitutions related by the binary / unary relations *)
Definition env_rel (n : nat) (W : world) (θ : clos) (Γ : list sectype)
    (γ1 γ2 : var → expr) : Prop :=
  ∀ x τ, Γ !! x = Some τ →
    ∃ v1 v2, γ1 x = # v1 ∧ γ2 x = # v2 ∧ LV n W (csub θ τ) v1 v2.

Definition env_un (n : nat) (W : world) (s : side) (θ : clos) (Γ : list sectype)
    (γ : var → expr) : Prop :=
  ∀ x τ, Γ !! x = Some τ → ∃ v, γ x = # v ∧ LU n W s (csub θ τ) v.

(* binary semantic typing: no program counter needed *)
Definition sem_bin (Γ : list sectype) (e : expr) (τ : sectype) : Prop :=
  ∀ θ n W γ1 γ2, env_rel n W θ Γ γ1 γ2 → E n W (csub θ τ) e.[γ1] e.[γ2].

(* unary semantic typing, for high program counters *)
Definition sem_un (Γ : list sectype) (pc : label_term) (e : expr) (τ : sectype) : Prop :=
  ∀ θ : clos, ¬ lowt pc.[θ.2] → ∀ s n W γ, env_un n W s θ Γ γ → UE n W s (csub θ τ) e.[γ].

Definition sem (Γ : list sectype) (pc : label_term) (e : expr) (τ : sectype) : Prop :=
  sem_bin Γ e τ ∧ sem_un Γ pc e τ.

Lemma env_rel_mono n m W W' θ Γ γ1 γ2 :
  m ≤ n → W ⊆ W' → env_rel n W θ Γ γ1 γ2 → env_rel m W' θ Γ γ1 γ2.
Proof.
  intros Hmn HW Hh x τ Hx. destruct (Hh x τ Hx) as (v1 & v2 & H1 & H2 & H3).
  exists v1, v2. repeat split; auto.
  apply LV_mono_world with (W := W); [exact HW|].
  apply LV_mono_idx with (n := n); [exact Hmn|exact H3].
Qed.
Lemma env_un_mono n m W W' s θ Γ γ :
  m ≤ n → W ⊆ W' → env_un n W s θ Γ γ → env_un m W' s θ Γ γ.
Proof.
  intros Hmn HW Hh x τ Hx. destruct (Hh x τ Hx) as (v & H1 & H2).
  exists v. split; [exact H1|].
  apply LU_mono_world with (W := W); [exact HW|].
  apply LU_mono_idx with (n := n); [exact Hmn|exact H2].
Qed.
Lemma env_rel_un n W θ Γ γ1 γ2 :
  env_rel n W θ Γ γ1 γ2 → env_un n W true θ Γ γ1 ∧ env_un n W false θ Γ γ2.
Proof.
  intros Hh. split.
  - intros x τ Hx. destruct (Hh x τ Hx) as (v1 & v2 & H1 & H2 & H3).
    exists v1. split; [exact H1|exact (proj1 (LV_LU _ _ _ _ _ H3))].
  - intros x τ Hx. destruct (Hh x τ Hx) as (v1 & v2 & H1 & H2 & H3).
    exists v2. split; [exact H2|exact (proj2 (LV_LU _ _ _ _ _ H3))].
Qed.
Lemma env_rel_cons n W θ Γ τ v1 v2 γ1 γ2 :
  LV n W (csub θ τ) v1 v2 → env_rel n W θ Γ γ1 γ2 →
  env_rel n W θ (τ :: Γ) (# v1 .: γ1) (# v2 .: γ2).
Proof.
  intros HL Hh x τ' Hx. destruct x as [|x]; simpl in Hx.
  - injection Hx as <-. exists v1, v2. repeat split; auto.
  - destruct (Hh x τ' Hx) as (w1 & w2 & H1 & H2 & H3).
    exists w1, w2. repeat split; auto.
Qed.
Lemma env_un_cons n W s θ Γ τ v γ :
  LU n W s (csub θ τ) v → env_un n W s θ Γ γ → env_un n W s θ (τ :: Γ) (# v .: γ).
Proof.
  intros HL Hh x τ' Hx. destruct x as [|x]; simpl in Hx.
  - injection Hx as <-. exists v. split; auto.
  - destruct (Hh x τ' Hx) as (w & H1 & H2).
    exists w. split; auto.
Qed.

(* shifting the context under a type binder / a label binder *)
Lemma env_rel_shift_ty n W θ Γ t γ1 γ2 :
  env_rel n W θ Γ γ1 γ2 →
  env_rel n W (t .: θ.1, θ.2) (hsubst_sectype (ren (+1)) <$> Γ) γ1 γ2.
Proof.
  intros Hh x τ Hx. apply list_lookup_fmap_Some in Hx as (τ0 & -> & E).
  rewrite csub_weak_ty. apply Hh, E.
Qed.
Lemma env_un_shift_ty n W s θ Γ t γ :
  env_un n W s θ Γ γ →
  env_un n W s (t .: θ.1, θ.2) (hsubst_sectype (ren (+1)) <$> Γ) γ.
Proof.
  intros Hh x τ Hx. apply list_lookup_fmap_Some in Hx as (τ0 & -> & E).
  rewrite csub_weak_ty. apply Hh, E.
Qed.
Lemma env_rel_shift_lbl n W θ Γ ℓ0 γ1 γ2 :
  env_rel n W θ Γ γ1 γ2 →
  env_rel n W (θ.1, ℓ0 .: θ.2) (hsubst_label_sectype (ren (+1)) <$> Γ) γ1 γ2.
Proof.
  intros Hh x τ Hx. apply list_lookup_fmap_Some in Hx as (τ0 & -> & E).
  rewrite csub_weak_lbl. apply Hh, E.
Qed.
Lemma env_un_shift_lbl n W s θ Γ ℓ0 γ :
  env_un n W s θ Γ γ →
  env_un n W s (θ.1, ℓ0 .: θ.2) (hsubst_label_sectype (ren (+1)) <$> Γ) γ.
Proof.
  intros Hh x τ Hx. apply list_lookup_fmap_Some in Hx as (τ0 & -> & E).
  rewrite csub_weak_lbl. apply Hh, E.
Qed.

(* substitution facts for expressions *)

Lemma subst_lam_inst (e : expr) (γ : var → expr) (a : val) :
  e.[up γ].[# a/] = e.[# a .: γ].
Proof.
  asimpl. reflexivity.
Qed.

End judg.
(* ====== END JUDG ====== *)

(* ################ part C1 ################ *)
(* ====== BEGIN C1 ====== *)
Section compat.
Context `{SecurityLattice label}.

(* ---- helpers ---- *)
Lemma LV_const n W t (v : val) :
  LUt n W true t v → LUt n W false t v → LB n W t v v →
  LV n W (TSec (LLabel bot) t) v v.
Proof.
  intros H1 H2 H3. apply LV_of_B; auto.
Qed.

Lemma LV_LU_side n W s τ v : LV n W τ v v → LU n W s τ v.
Proof.
  intros HH. destruct (LV_LU _ _ _ _ _ HH) as [H1 H2]. destruct s; auto.
Qed.

Lemma binop_LUt op a b n W s :
  LUt n W s (binop_type op) (binop_eval op a b).
Proof.
  destruct op; first [apply (proj2 (LUt_nat _ _ _ _)) | apply (proj2 (LUt_bool _ _ _ _))]; eexists; reflexivity.
Qed.

Lemma binop_LB op a b n W :
  LB n W (binop_type op) (binop_eval op a b) (binop_eval op a b).
Proof.
  destruct op; first [apply (proj2 (LB_nat _ _ _ _)) | apply (proj2 (LB_bool _ _ _ _))]; reflexivity.
Qed.

Lemma binop_LV op ℓ1 ℓ2 n W a1 a2 b1 b2 :
  LV n W (TSec ℓ1 TNat) (NatV a1) (NatV a2) →
  LV n W (TSec ℓ2 TNat) (NatV b1) (NatV b2) →
  LV n W (TSec (LJoin ℓ1 ℓ2) (binop_type op))
     (binop_eval op a1 b1) (binop_eval op a2 b2).
Proof.
  intros H1 H2. apply LV_of_B.
  - apply binop_LUt.
  - apply binop_LUt.
  - intros Hl. apply lowt_join in Hl as [Hl1 Hl2].
    apply LV_low_B in H1; auto. apply LV_low_B in H2; auto.
    rewrite LB_nat in H1, H2. injection H1 as ->. injection H2 as ->.
    apply binop_LB.
Qed.

Lemma binop_LV_c θ op ℓ1 ℓ2 n W a1 a2 b1 b2 :
  LV n W (csub θ (TSec ℓ1 TNat)) (NatV a1) (NatV a2) →
  LV n W (csub θ (TSec ℓ2 TNat)) (NatV b1) (NatV b2) →
  LV n W (csub θ (TSec (LJoin ℓ1 ℓ2) (binop_type op)))
     (binop_eval op a1 b1) (binop_eval op a2 b2).
Proof.
  intros H1 H2.
  assert (E : csub θ (TSec (LJoin ℓ1 ℓ2) (binop_type op))
              = TSec (LJoin ℓ1.[θ.2] ℓ2.[θ.2]) (binop_type op)).
  { destruct op; reflexivity. }
  rewrite E. apply (binop_LV op ℓ1.[θ.2] ℓ2.[θ.2]); [exact H1|exact H2].
Qed.

Lemma binop_LU_c θ op ℓ1 ℓ2 n W s a b :
  LU n W s (csub θ (TSec (LJoin ℓ1 ℓ2) (binop_type op))) (binop_eval op a b).
Proof.
  assert (E : csub θ (TSec (LJoin ℓ1 ℓ2) (binop_type op))
              = TSec (LJoin ℓ1.[θ.2] ℓ2.[θ.2]) (binop_type op)).
  { destruct op; reflexivity. }
  rewrite E. apply LU_sec. apply binop_LUt.
Qed.

Lemma LV_nat_inv n W ℓ v1 v2 :
  LV n W (TSec ℓ TNat) v1 v2 → ∃ a1 a2, v1 = NatV a1 ∧ v2 = NatV a2.
Proof.
  intros HH. apply LV_sec in HH as (H1 & H2 & _).
  rewrite LUt_nat in H1, H2. destruct H1 as [a1 ->], H2 as [a2 ->]. eauto.
Qed.

Lemma LU_nat_inv n W s ℓ v :
  LU n W s (TSec ℓ TNat) v → ∃ a, v = NatV a.
Proof.
  intros HH. apply LU_sec in HH. rewrite LUt_nat in HH. exact HH.
Qed.

Lemma compat_unit Γ pc : sem Γ pc Unit (TSec (LLabel bot) TUnit).
Proof.
  assert (HV : ∀ n W, LV n W (TSec (LLabel bot) TUnit) UnitV UnitV).
  { intros. apply LV_const; rewrite ?LUt_unit, ?LB_unit; auto. }
  split.
  - intros θ n W γ1 γ2 _. exact (E_val _ _ _ UnitV UnitV (HV n W)).
  - intros θ _ s n W γ _. exact (UE_val _ _ _ _ _ (LV_LU_side _ _ _ _ _ (HV n W))).
Qed.

Lemma compat_bool Γ pc b : sem Γ pc (Bool b) (TSec (LLabel bot) TBool).
Proof.
  assert (HV : ∀ n W, LV n W (TSec (LLabel bot) TBool) (BoolV b) (BoolV b)).
  { intros. apply LV_const; rewrite ?LUt_bool, ?LB_bool; eauto. }
  split.
  - intros θ n W γ1 γ2 _. exact (E_val _ _ _ (BoolV b) (BoolV b) (HV n W)).
  - intros θ _ s n W γ _. exact (UE_val _ _ _ _ _ (LV_LU_side _ _ _ _ _ (HV n W))).
Qed.

Lemma compat_nat Γ pc n : sem Γ pc (Nat n) (TSec (LLabel bot) TNat).
Proof.
  assert (HV : ∀ m W, LV m W (TSec (LLabel bot) TNat) (NatV n) (NatV n)).
  { intros. apply LV_const; rewrite ?LUt_nat, ?LB_nat; eauto. }
  split.
  - intros θ m W γ1 γ2 _. exact (E_val _ _ _ (NatV n) (NatV n) (HV m W)).
  - intros θ _ s m W γ _. exact (UE_val _ _ _ _ _ (LV_LU_side _ _ _ _ _ (HV m W))).
Qed.

Lemma compat_var Γ pc x τ : Γ !! x = Some τ → sem Γ pc (Var x) τ.
Proof.
  intros Hx. split.
  - intros θ n W γ1 γ2 HE. destruct (HE _ _ Hx) as (v1 & v2 & H1 & H2 & H3).
    simpl. rewrite H1, H2. apply E_val; auto.
  - intros θ _ s n W γ HE. destruct (HE _ _ Hx) as (v & H1 & H2).
    simpl. rewrite H1. apply UE_val; auto.
Qed.

Lemma compat_binop Γ pc e1 e2 op ℓ1 ℓ2 :
  sem Γ pc e1 (TSec ℓ1 TNat) → sem Γ pc e2 (TSec ℓ2 TNat) →
  sem Γ pc (BinOp op e1 e2) (TSec (LJoin ℓ1 ℓ2) (binop_type op)).
Proof.
  intros [B1 U1] [B2 U2]. split.
  - intros θ n W γ1 γ2 HE. simpl.
    change (BinOp op e1.[γ1] e2.[γ1]) with (fill [BinOpLCtx op e2.[γ1]] e1.[γ1]).
    change (BinOp op e1.[γ2] e2.[γ2]) with (fill [BinOpLCtx op e2.[γ2]] e1.[γ2]).
    eapply E_bind; [apply B1; exact HE|].
    intros m W' v1 v2 Hm HW Hv.
    cbv [fill fill_item foldl flip].
    change (BinOp op (# v1) e2.[γ1]) with (fill [BinOpRCtx op v1] e2.[γ1]).
    change (BinOp op (# v2) e2.[γ2]) with (fill [BinOpRCtx op v2] e2.[γ2]).
    eapply (E_bind _ _ _ _ _ _ _ _ (B2 θ m W' γ1 γ2 (env_rel_mono _ _ _ _ _ _ _ _ Hm HW HE))).  
    intros m' W'' w1 w2 Hm' HW' Hw.
    assert (Hv' := LV_mono_idx _ m' _ _ _ _ Hm' (LV_mono_world _ _ _ _ _ _ HW' Hv)).
    destruct (LV_nat_inv _ _ _ _ _ Hv') as (a1 & a2 & -> & ->).
    destruct (LV_nat_inv _ _ _ _ _ Hw) as (b1 & b2 & -> & ->).
    cbv [fill fill_item foldl flip].
    eapply E_pure; [apply pure_binop|apply pure_binop|].
    intros H2. apply E_val.
    apply binop_LV_c.
    + eapply LV_mono_idx; [|exact Hv']. lia.
    + eapply LV_mono_idx; [|exact Hw]. lia.
  - intros θ Hpc s n W γ HE. simpl.
    change (BinOp op e1.[γ] e2.[γ]) with (fill [BinOpLCtx op e2.[γ]] e1.[γ]).
    eapply (UE_bind _ _ _ _ _ _ _ (U1 θ Hpc s n W γ HE)).
    intros m W' v Hm HW Hv.
    cbv [fill fill_item foldl flip].
    change (BinOp op (# v) e2.[γ]) with (fill [BinOpRCtx op v] e2.[γ]).
    eapply (UE_bind _ _ _ _ _ _ _ (U2 θ Hpc s m W' γ (env_un_mono _ _ _ _ _ _ _ _ Hm HW HE))).
    intros m' W'' w Hm' HW' Hw.
    assert (Hv' := LU_mono_idx _ m' _ _ _ _ Hm' (LU_mono_world _ _ _ _ _ _ HW' Hv)).
    destruct (LU_nat_inv _ _ _ _ _ Hv') as (a & ->).
    destruct (LU_nat_inv _ _ _ _ _ Hw) as (b & ->).
    cbv [fill fill_item foldl flip].
    eapply UE_pure; [apply pure_binop|].
    intros H1. apply UE_val.
    apply binop_LU_c.
Qed.

Lemma compat_letin Γ pc e1 e2 τ1 τ2 :
  sem Γ pc e1 τ1 → sem (τ1 :: Γ) pc e2 τ2 → sem Γ pc (LetIn e1 e2) τ2.
Proof.
  intros [B1 U1] [B2 U2]. split.
  - intros θ n W γ1 γ2 HE. simpl.
    change (LetIn e1.[γ1] e2.[up γ1]) with (fill [LetInCtx e2.[up γ1]] e1.[γ1]).
    change (LetIn e1.[γ2] e2.[up γ2]) with (fill [LetInCtx e2.[up γ2]] e1.[γ2]).
    eapply E_bind; [apply B1; exact HE|].
    intros m W' v1 v2 Hm HW Hv.
    cbv [fill fill_item foldl flip].
    eapply E_pure; [apply pure_letin|apply pure_letin|].
    intros H2. rewrite !subst_lam_inst.
    apply B2. apply env_rel_cons.
    + eapply LV_mono_idx; [|exact Hv]. lia.
    + eapply env_rel_mono; [|exact HW|exact HE]. lia.
  - intros θ Hpc s n W γ HE. simpl.
    change (LetIn e1.[γ] e2.[up γ]) with (fill [LetInCtx e2.[up γ]] e1.[γ]).
    eapply (UE_bind _ _ _ _ _ _ _ (U1 θ Hpc s n W γ HE)).
    intros m W' v Hm HW Hv.
    cbv [fill fill_item foldl flip].
    eapply UE_pure; [apply pure_letin|].
    intros H1. rewrite subst_lam_inst.
    apply U2; auto. apply env_un_cons.
    + eapply LU_mono_idx; [|exact Hv]. lia.
    + eapply env_un_mono; [|exact HW|exact HE]. lia.
Qed.

Lemma compat_seq Γ pc e1 e2 τ1 τ2 :
  sem Γ pc e1 τ1 → sem Γ pc e2 τ2 → sem Γ pc (Seq e1 e2) τ2.
Proof.
  intros [B1 U1] [B2 U2]. split.
  - intros θ n W γ1 γ2 HE. simpl.
    change (Seq e1.[γ1] e2.[γ1]) with (fill [SeqCtx e2.[γ1]] e1.[γ1]).
    change (Seq e1.[γ2] e2.[γ2]) with (fill [SeqCtx e2.[γ2]] e1.[γ2]).
    eapply E_bind; [apply B1; exact HE|].
    intros m W' v1 v2 Hm HW Hv.
    cbv [fill fill_item foldl flip].
    eapply E_pure; [apply pure_seq|apply pure_seq|].
    intros H2. apply B2. eapply env_rel_mono; [|exact HW|exact HE]. lia.
  - intros θ Hpc s n W γ HE. simpl.
    change (Seq e1.[γ] e2.[γ]) with (fill [SeqCtx e2.[γ]] e1.[γ]).
    eapply (UE_bind _ _ _ _ _ _ _ (U1 θ Hpc s n W γ HE)).
    intros m W' v Hm HW Hv.
    cbv [fill fill_item foldl flip].
    eapply UE_pure; [apply pure_seq|].
    intros H1. apply U2; auto. eapply env_un_mono; [|exact HW|exact HE]. lia.
Qed.

Lemma compat_sub Γ pc pc' e τ τ' :
  sem Γ pc' e τ' → flowsto pc pc' → τ' <:ₛ τ → sem Γ pc e τ.
Proof.
  intros [B U] Hf Hs. split.
  - intros θ n W γ1 γ2 HE. eapply E_incl; [|apply B; exact HE].
    intros m W' v1 v2 _ _ Hv. eapply secsubtype_LV; eauto.
  - intros θ Hpc s n W γ HE.
    assert (Hpc' : ¬ lowt pc'.[θ.2]) by (eapply flowsto_high; eauto).
    eapply UE_incl; [|exact (U θ Hpc' s n W γ HE)].
    intros m W' v _ _ Hv. eapply secsubtype_LU; eauto.
Qed.

End compat.
(* ====== END C1 ====== *)

(* ################ part C2 ################ *)
(* ====== BEGIN C2 ====== *)
Section compat.
Context `{SecurityLattice label}.

Lemma lam_LU s n W θ Γ ℓe τ1 τ2 e γ :
  sem_un (τ1 :: Γ) ℓe e τ2 → env_un n W s θ Γ γ →
  LUt n W s (TArrow ℓe.[θ.2] (csub θ τ1) (csub θ τ2)) (LamV e.[up γ]).
Proof.
  intros Hun Hγ. apply LUt_arrow. exists e.[up γ]. split; [reflexivity|].
  intros Hn m Hm W' HW a Ha. rewrite subst_lam_inst.
  apply (Hun θ Hn s m W' (# a .: γ)).
  apply env_un_cons; [exact Ha|]. eapply env_un_mono; [|exact HW|exact Hγ]. lia.
Qed.

Lemma app_un_run s m W θ ℓ ℓe τ1 τ2 v1 w :
  ¬ lowt ℓe.[θ.2] →
  LU m W s (csub θ (TSec ℓ (TArrow ℓe τ1 τ2))) v1 → LU m W s (csub θ τ1) w →
  UE m W s (csub θ τ2) (App (# v1) (# w)).
Proof.
  intros Hℓe Hv Hw.
  rewrite csub_sec, csub_ty_arrow, LU_sec in Hv.
  apply LUt_arrow in Hv as (b & -> & Hb).
  change (UE m W s (csub θ τ2) (App (Lam b) (# w))).
  apply UE_pure with (e' := b.[# w/]); [apply pure_beta|].
  intros Hm. apply Hb; [exact Hℓe|lia|reflexivity|].
  eapply LU_mono_idx; [|exact Hw]. lia.
Qed.

Lemma high_arrow_eff pc ℓ ℓe (σ : var → label_term) :
  flowsto (LJoin pc ℓ) ℓe → (¬ lowt pc.[σ] ∨ ¬ lowt ℓ.[σ]) → ¬ lowt ℓe.[σ].
Proof.
  intros Hf Hh. apply (flowsto_high (LJoin pc ℓ) ℓe σ Hf).
  rewrite subst_join, lowt_join. tauto.
Qed.

Lemma compat_lam Γ pc e ℓe τ1 τ2 :
  sem (τ1 :: Γ) ℓe e τ2 → sem Γ pc (Lam e) (TSec (LLabel bot) (TArrow ℓe τ1 τ2)).
Proof.
  intros [Hbin Hun]. split.
  - intros θ n W γ1 γ2 Hγ.
    change (E n W (csub θ (TSec (LLabel bot) (TArrow ℓe τ1 τ2)))
      (# (LamV e.[up γ1])) (# (LamV e.[up γ2]))).
    apply E_val. rewrite csub_sec, csub_ty_arrow.
    destruct (env_rel_un _ _ _ _ _ _ Hγ) as [H1 H2].
    apply LV_of_B.
    + eapply lam_LU; eauto.
    + eapply lam_LU; eauto.
    + intros _. apply LB_arrow. exists e.[up γ1], e.[up γ2].
      split; [reflexivity|]; split; [reflexivity|].
      intros m Hm W' HW a1 a2 Ha. rewrite !subst_lam_inst.
      apply (Hbin θ m W' (# a1 .: γ1) (# a2 .: γ2)).
      apply env_rel_cons; [exact Ha|]. eapply env_rel_mono; [|exact HW|exact Hγ]. lia.
  - intros θ Hpc s n W γ Hγ.
    change (UE n W s (csub θ (TSec (LLabel bot) (TArrow ℓe τ1 τ2)))
      (# (LamV e.[up γ]))).
    apply UE_val. rewrite csub_sec, csub_ty_arrow, LU_sec.
    eapply lam_LU; eauto.
Qed.

Lemma compat_app Γ pc e1 e2 τ1 τ2 ℓ ℓe :
  sem Γ pc e1 (TSec ℓ (TArrow ℓe τ1 τ2)) → sem Γ pc e2 τ1 →
  type_flowsto τ2 ℓ → flowsto (LJoin pc ℓ) ℓe → sem Γ pc (App e1 e2) τ2.
Proof.
  intros [IB1 IU1] [IB2 IU2] Hτ Hf. split.
  - intros θ n W γ1 γ2 Hγ.
    change (E n W (csub θ τ2) (fill [AppLCtx e2.[γ1]] e1.[γ1])
                              (fill [AppLCtx e2.[γ2]] e1.[γ2])).
    apply E_bind with (τ := csub θ (TSec ℓ (TArrow ℓe τ1 τ2))); [apply IB1; exact Hγ|].
    intros m W' v1 v2 Hm HW Hv.
    change (E m W' (csub θ τ2) (fill [AppRCtx v1] e2.[γ1]) (fill [AppRCtx v2] e2.[γ2])).
    apply E_bind with (τ := csub θ τ1).
    { apply IB2. eapply env_rel_mono; [|exact HW|exact Hγ]. lia. }
    intros m2 W2 w1 w2 Hm2 HW2 Hw.
    change (E m2 W2 (csub θ τ2) (App (# v1) (# w1)) (App (# v2) (# w2))).
    assert (Hv' : LV m2 W2 (csub θ (TSec ℓ (TArrow ℓe τ1 τ2))) v1 v2).
    { apply LV_mono_world with (W := W'); [exact HW2|].
      eapply LV_mono_idx; [|exact Hv]. lia. }
    destruct (lowt_dec ℓ.[θ.2]) as [Hl|Hl].
    + rewrite csub_sec, csub_ty_arrow in Hv'. assert (HB := LV_low_B _ _ _ _ _ _ Hl Hv'). apply LB_arrow in HB as (b1 & b2 & -> & -> & HB).
      change (E m2 W2 (csub θ τ2) (App (Lam b1) (# w1)) (App (Lam b2) (# w2))).
      apply E_pure with (e1' := b1.[# w1/]) (e2' := b2.[# w2/]);
        [apply pure_beta|apply pure_beta|].
      intros H2. apply HB; [lia|reflexivity|].
      eapply LV_mono_idx; [|exact Hw]. lia.
    + destruct τ2 as [ℓ2 t2]. unfold type_flowsto in Hτ.
      assert (Hnl : ¬ lowt ℓe.[θ.2]) by (apply high_arrow_eff with (pc := pc) (ℓ := ℓ); [exact Hf|right; exact Hl]).
      destruct (LV_LU _ _ _ _ _ Hv') as [Hu1 Hu2].
      destruct (LV_LU _ _ _ _ _ Hw) as [Hw1 Hw2].
      apply E_of_UE.
      * simpl. apply (flowsto_high ℓ ℓ2 θ.2 Hτ Hl).
      * eapply app_un_run; eauto.
      * eapply app_un_run; eauto.
  - intros θ Hpc s n W γ Hγ.
    change (UE n W s (csub θ τ2) (fill [AppLCtx e2.[γ]] e1.[γ])).
    apply UE_bind with (τ := csub θ (TSec ℓ (TArrow ℓe τ1 τ2))); [apply IU1; assumption|].
    intros m W' v1 Hm HW Hv.
    change (UE m W' s (csub θ τ2) (fill [AppRCtx v1] e2.[γ])).
    apply UE_bind with (τ := csub θ τ1).
    { apply IU2; [exact Hpc|]. eapply env_un_mono; [|exact HW|exact Hγ]. lia. }
    intros m2 W2 w Hm2 HW2 Hw.
    change (UE m2 W2 s (csub θ τ2) (App (# v1) (# w))).
    apply app_un_run with (ℓ := ℓ) (ℓe := ℓe) (τ1 := τ1).
    + apply high_arrow_eff with (pc := pc) (ℓ := ℓ); [exact Hf|left; exact Hpc].
    + apply LU_mono_world with (W := W'); [exact HW2|].
      eapply LU_mono_idx; [|exact Hv]. lia.
    + exact Hw.
Qed.

End compat.
(* ====== END C2 ====== *)

(* ################ part C3 ################ *)
(* ====== BEGIN C3 ====== *)
Section compat.
Context `{SecurityLattice label}.

Lemma c3_hi_res (θ : clos) τ ℓ :
  type_flowsto τ ℓ → ¬ lowt ℓ.[θ.2] → ¬ lowt (sec_label (csub θ τ)).
Proof.
  intros Hf Hl. destruct τ as [a b]. rewrite csub_sec. simpl in *.
  eapply flowsto_high; eauto.
Qed.

Lemma c3_join_r (θ : clos) pc ℓ : ¬ lowt ℓ.[θ.2] → ¬ lowt (LJoin pc ℓ).[θ.2].
Proof. intros Hn Hn'. apply lowt_join in Hn'. tauto. Qed.

Lemma c3_join_l (θ : clos) pc ℓ : ¬ lowt pc.[θ.2] → ¬ lowt (LJoin pc ℓ).[θ.2].
Proof. intros Hn Hn'. apply lowt_join in Hn'. tauto. Qed.

Lemma c3_env_un_mono_rel n m W W' θ Γ γ1 γ2 :
  m ≤ n → W ⊆ W' → env_rel n W θ Γ γ1 γ2 →
  env_un m W' true θ Γ γ1 ∧ env_un m W' false θ Γ γ2.
Proof.
  intros Hm HW Henv. apply env_rel_un in Henv as [A B]. split.
  - eapply env_un_mono; eauto.
  - eapply env_un_mono; eauto.
Qed.

Lemma compat_cond Γ pc e e1 e2 τ ℓ :
  sem Γ pc e (TSec ℓ TBool) →
  sem Γ (LJoin pc ℓ) e1 τ → sem Γ (LJoin pc ℓ) e2 τ →
  type_flowsto τ ℓ → sem Γ pc (If e e1 e2) τ.
Proof.
  intros [He Heu] [H1 H1u] [H2 H2u] Hf. split.
  - intros θ n W γ1 γ2 Henv.
    change (E n W (csub θ τ) (fill [IfCtx e1.[γ1] e2.[γ1]] e.[γ1])
                              (fill [IfCtx e1.[γ2] e2.[γ2]] e.[γ2])).
    eapply E_bind; [apply He; exact Henv|].
    intros m W' v1 v2 Hm HW Hv. simpl.
    rewrite csub_sec, csub_ty_bool in Hv.
    apply LV_sec in Hv as (Hu1 & Hu2 & Hb).
    apply LUt_bool in Hu1 as [b1 ->]. apply LUt_bool in Hu2 as [b2 ->].
    destruct (lowt_dec ℓ.[θ.2]) as [Hl|Hl].
    + specialize (Hb Hl). apply LB_bool in Hb. injection Hb as <-.
      eapply E_pure; [apply pure_if|apply pure_if|]. intros Hm2.
      assert (Henv' : env_rel (m - 2) W' θ Γ γ1 γ2)
        by (eapply env_rel_mono; [|exact HW|exact Henv]; lia).
      destruct b1; [apply H1|apply H2]; exact Henv'.
    + apply E_of_UE; [apply (c3_hi_res θ τ ℓ); assumption| |].
      * eapply UE_pure; [apply pure_if|]. intros Hm1.
        destruct (c3_env_un_mono_rel n (m - 1) W W' θ Γ γ1 γ2) as [Henv' _];
          [lia|exact HW|exact Henv|].
        destruct b1; [eapply H1u|eapply H2u]; try exact Henv'; apply c3_join_r; exact Hl.
      * eapply UE_pure; [apply pure_if|]. intros Hm1.
        destruct (c3_env_un_mono_rel n (m - 1) W W' θ Γ γ1 γ2) as [_ Henv'];
          [lia|exact HW|exact Henv|].
        destruct b2; [eapply H1u|eapply H2u]; try exact Henv'; apply c3_join_r; exact Hl.
  - intros θ Hpc s n W γ Henv.
    change (UE n W s (csub θ τ) (fill [IfCtx e1.[γ] e2.[γ]] e.[γ])).
    eapply UE_bind; [exact (Heu θ Hpc s n W γ Henv)|].
    intros m W' v Hm HW Hv. simpl.
    rewrite csub_sec, csub_ty_bool in Hv.
    apply LU_sec in Hv. apply LUt_bool in Hv as [b ->].
    eapply UE_pure; [apply pure_if|]. intros Hm1.
    assert (Henv' : env_un (m - 1) W' s θ Γ γ)
      by (eapply env_un_mono; [|exact HW|exact Henv]; lia).
    destruct b; [eapply H1u|eapply H2u]; try exact Henv'; apply c3_join_l; exact Hpc.
Qed.

Lemma compat_case Γ pc e e1 e2 τ1 τ2 τ ℓ :
  sem Γ pc e (TSec ℓ (TSum τ1 τ2)) →
  sem (τ1 :: Γ) (LJoin pc ℓ) e1 τ → sem (τ2 :: Γ) (LJoin pc ℓ) e2 τ →
  type_flowsto τ ℓ → sem Γ pc (Case e e1 e2) τ.
Proof.
  intros [He Heu] [H1 H1u] [H2 H2u] Hf. split.
  - intros θ n W γ1 γ2 Henv.
    change (E n W (csub θ τ) (fill [CaseCtx e1.[up γ1] e2.[up γ1]] e.[γ1])
                              (fill [CaseCtx e1.[up γ2] e2.[up γ2]] e.[γ2])).
    eapply E_bind; [apply He; exact Henv|].
    intros m W' v1 v2 Hm HW Hv. simpl.
    rewrite csub_sec, csub_ty_sum in Hv.
    apply LV_sec in Hv as (Hu1 & Hu2 & Hb).
    destruct (lowt_dec ℓ.[θ.2]) as [Hl|Hl].
    + specialize (Hb Hl). apply LB_sum in Hb.
      assert (Henv' : env_rel (m - 2) W' θ Γ γ1 γ2)
        by (eapply env_rel_mono; [|exact HW|exact Henv]; lia).
      destruct Hb as [(a1 & a2 & -> & -> & Ha)|(a1 & a2 & -> & -> & Ha)].
      * eapply E_pure; [apply pure_case_l|apply pure_case_l|]. intros Hm2.
        rewrite !subst_lam_inst.
        apply H1. apply env_rel_cons; [|exact Henv'].
        eapply LV_mono_idx; [|exact Ha]. lia.
      * eapply E_pure; [apply pure_case_r|apply pure_case_r|]. intros Hm2.
        rewrite !subst_lam_inst.
        apply H2. apply env_rel_cons; [|exact Henv'].
        eapply LV_mono_idx; [|exact Ha]. lia.
    + apply E_of_UE; [apply (c3_hi_res θ τ ℓ); assumption| |].
      * apply LUt_sum in Hu1.
        destruct (c3_env_un_mono_rel n (m - 1) W W' θ Γ γ1 γ2) as [Henv' _];
          [lia|exact HW|exact Henv|].
        destruct Hu1 as [(a & -> & Ha)|(a & -> & Ha)].
        -- eapply UE_pure; [apply pure_case_l|]. intros Hm1.
           rewrite subst_lam_inst.
           eapply H1u; [apply c3_join_r; exact Hl|].
           apply env_un_cons; [|exact Henv'].
           eapply LU_mono_idx; [|exact Ha]. lia.
        -- eapply UE_pure; [apply pure_case_r|]. intros Hm1.
           rewrite subst_lam_inst.
           eapply H2u; [apply c3_join_r; exact Hl|].
           apply env_un_cons; [|exact Henv'].
           eapply LU_mono_idx; [|exact Ha]. lia.
      * apply LUt_sum in Hu2.
        destruct (c3_env_un_mono_rel n (m - 1) W W' θ Γ γ1 γ2) as [_ Henv'];
          [lia|exact HW|exact Henv|].
        destruct Hu2 as [(a & -> & Ha)|(a & -> & Ha)].
        -- eapply UE_pure; [apply pure_case_l|]. intros Hm1.
           rewrite subst_lam_inst.
           eapply H1u; [apply c3_join_r; exact Hl|].
           apply env_un_cons; [|exact Henv'].
           eapply LU_mono_idx; [|exact Ha]. lia.
        -- eapply UE_pure; [apply pure_case_r|]. intros Hm1.
           rewrite subst_lam_inst.
           eapply H2u; [apply c3_join_r; exact Hl|].
           apply env_un_cons; [|exact Henv'].
           eapply LU_mono_idx; [|exact Ha]. lia.
  - intros θ Hpc s n W γ Henv.
    change (UE n W s (csub θ τ) (fill [CaseCtx e1.[up γ] e2.[up γ]] e.[γ])).
    eapply UE_bind; [exact (Heu θ Hpc s n W γ Henv)|].
    intros m W' v Hm HW Hv. simpl.
    rewrite csub_sec, csub_ty_sum in Hv.
    apply LU_sec in Hv. apply LUt_sum in Hv.
    assert (Henv' : env_un (m - 1) W' s θ Γ γ)
      by (eapply env_un_mono; [|exact HW|exact Henv]; lia).
    destruct Hv as [(a & -> & Ha)|(a & -> & Ha)].
    + eapply UE_pure; [apply pure_case_l|]. intros Hm1.
      rewrite subst_lam_inst.
      eapply H1u; [apply c3_join_l; exact Hpc|].
      apply env_un_cons; [|exact Henv'].
      eapply LU_mono_idx; [|exact Ha]. lia.
    + eapply UE_pure; [apply pure_case_r|]. intros Hm1.
      rewrite subst_lam_inst.
      eapply H2u; [apply c3_join_l; exact Hpc|].
      apply env_un_cons; [|exact Henv'].
      eapply LU_mono_idx; [|exact Ha]. lia.
Qed.

End compat.
(* ====== END C3 ====== *)

(* ################ part C4 ################ *)
(* ====== BEGIN C4 ====== *)
Section compat.
Context `{SecurityLattice label}.

Lemma sec_label_csub θ τ : sec_label (csub θ τ) = (sec_label τ).[θ.2].
Proof. destruct τ; reflexivity. Qed.

Lemma compat_alloc Γ pc e τ :
  sem Γ pc e τ → type_flowsto τ pc → sem Γ pc (Alloc e) (TSec (LLabel bot) (TRef τ)).
Proof.
  intros [Hb Hu] _. split.
  - intros θ n W γ1 γ2 Hγ.
    change (E n W (TSec (LLabel bot) (TRef (csub θ τ)))
      (fill [AllocCtx] e.[γ1]) (fill [AllocCtx] e.[γ2])).
    eapply E_bind; [apply Hb; exact Hγ|].
    intros m W' v1 v2 Hm HW Hv. apply E_alloc. exact Hv.
  - intros θ Hpc s n W γ Hγ.
    change (UE n W s (TSec (LLabel bot) (TRef (csub θ τ))) (fill [AllocCtx] e.[γ])).
    eapply UE_bind; [apply Hu; eassumption|].
    intros m W' v Hm HW Hv. apply UE_alloc. exact Hv.
Qed.

Lemma compat_store Γ pc e1 e2 τ ℓ :
  sem Γ pc e1 (TSec ℓ (TRef τ)) → sem Γ pc e2 τ → type_flowsto τ (LJoin pc ℓ) →
  sem Γ pc (Store e1 e2) (TSec (LLabel bot) TUnit).
Proof.
  intros [Hb1 Hu1] [Hb2 Hu2] Hfl.
  assert (Hfl' : flowsto (LJoin pc ℓ) (sec_label τ)).
  { destruct τ. exact Hfl. }
  split.
  - intros θ n W γ1 γ2 Hγ.
    change (E n W (TSec (LLabel bot) TUnit)
      (fill [StoreLCtx e2.[γ1]] e1.[γ1]) (fill [StoreLCtx e2.[γ2]] e1.[γ2])).
    eapply E_bind; [apply Hb1; exact Hγ|].
    intros m W' p1 p2 Hm HW Hp.
    change (E m W' (TSec (LLabel bot) TUnit)
      (fill [StoreRCtx p1] e2.[γ1]) (fill [StoreRCtx p2] e2.[γ2])).
    eapply E_bind.
    + apply Hb2. eapply env_rel_mono; [exact Hm|exact HW|exact Hγ].
    + intros m' W'' v1 v2 Hm' HW' Hv.
      apply E_store with (ℓ := ℓ.[θ.2]) (τ := csub θ τ).
      * apply LV_mono_world with (W := W'); [exact HW'|].
        apply LV_mono_idx with (n := m); [exact Hm'|exact Hp].
      * rewrite sec_label_csub. intros Hlow.
        pose proof (flowsto_low _ _ θ.2 Hfl' Hlow) as Hj.
        apply lowt_join in Hj. tauto.
      * exact Hv.
  - intros θ Hpc s n W γ Hγ.
    change (UE n W s (TSec (LLabel bot) TUnit)
      (fill [StoreLCtx e2.[γ]] e1.[γ])).
    eapply UE_bind; [apply Hu1; eassumption|].
    intros m W' p Hm HW Hp.
    change (UE m W' s (TSec (LLabel bot) TUnit) (fill [StoreRCtx p] e2.[γ])).
    eapply UE_bind.
    + apply Hu2; [exact Hpc|]. eapply env_un_mono; [exact Hm|exact HW|exact Hγ].
    + intros m' W'' v Hm' HW' Hv.
      apply UE_store with (ℓ := ℓ.[θ.2]) (τ := csub θ τ).
      * apply LU_mono_world with (W := W'); [exact HW'|].
        apply LU_mono_idx with (n := m); [exact Hm'|exact Hp].
      * rewrite sec_label_csub.
        apply (flowsto_high _ _ θ.2 Hfl').
        rewrite subst_join. intros Hl. apply lowt_join in Hl. tauto.
      * exact Hv.
Qed.

Lemma compat_load Γ pc e τ τ' ℓ :
  sem Γ pc e (TSec ℓ (TRef τ)) → τ <:ₛ τ' → type_flowsto τ' ℓ → sem Γ pc (Load e) τ'.
Proof.
  intros [Hb Hu] Hsub Hfl.
  assert (Hfl' : flowsto ℓ (sec_label τ')).
  { destruct τ'. exact Hfl. }
  pose proof (secsubtype_label _ _ Hsub) as Hl.
  split.
  - intros θ n W γ1 γ2 Hγ.
    change (E n W (csub θ τ') (fill [LoadCtx] e.[γ1]) (fill [LoadCtx] e.[γ2])).
    eapply E_bind; [apply Hb; exact Hγ|].
    intros m W' p1 p2 Hm HW Hp.
    apply E_load with (ℓ := ℓ.[θ.2]) (τ := csub θ τ).
    + exact Hp.
    + intros k W'' v1 v2 _ _ Hh. eapply secsubtype_LV; eassumption.
    + intros k W'' s v _ _ Hh. eapply secsubtype_LU; eassumption.
    + rewrite sec_label_csub. apply (flowsto_high _ _ θ.2 Hfl').
    + rewrite !sec_label_csub. apply (flowsto_high _ _ θ.2 Hl).
  - intros θ Hpc s n W γ Hγ.
    change (UE n W s (csub θ τ') (fill [LoadCtx] e.[γ])).
    eapply UE_bind; [apply Hu; eassumption|].
    intros m W' p Hm HW Hp.
    apply UE_load with (ℓ := ℓ.[θ.2]) (τ := csub θ τ).
    + exact Hp.
    + intros k W'' v _ _ Hh. eapply secsubtype_LU; eassumption.
Qed.

End compat.
(* ====== END C4 ====== *)

(* ################ part C5 ################ *)
(* ====== BEGIN C5 ====== *)
Section compat.
Context `{SecurityLattice label}.

Lemma sec_label_csub_C5 θ τ : sec_label (csub θ τ) = (sec_label τ).[θ.2].
Proof. destruct τ; reflexivity. Qed.
Lemma sec_label_inst τ (t : type) : sec_label (τ.|[t/]) = sec_label τ.
Proof. destruct τ; reflexivity. Qed.

Lemma flowsto_sec_label τ ℓ : type_flowsto τ ℓ → ℓ ⊑ₛ sec_label τ.
Proof. destruct τ; simpl; auto. Qed.

Lemma csub_unfold_eq θ τ :
  csub θ (τ.|[TRec τ/]) = (csub (upt θ) τ).|[TRec (csub (upt θ) τ)/].
Proof.
  rewrite csub_inst_ty, csub_up_ty, csub_ty_rec. reflexivity.
Qed.

Lemma csub_exist_sec θ τ :
  csub θ (TSec (LLabel bot) (TExist τ)) = TSec (LLabel bot).[θ.2] (TExist (csub (upt θ) τ)).
Proof. rewrite csub_sec, csub_ty_exist. reflexivity. Qed.
Lemma csub_rec_sec θ τ :
  csub θ (TSec (LLabel bot) (TRec τ)) = TSec (LLabel bot).[θ.2] (TRec (csub (upt θ) τ)).
Proof. rewrite csub_sec, csub_ty_rec. reflexivity. Qed.

Lemma pack_LV m W θ τ t v1 v2 :
  LV m W (csub θ τ.|[t/]) v1 v2 →
  LV m W (csub θ (TSec (LLabel bot) (TExist τ))) (PackV v1) (PackV v2).
Proof.
  intros HH. rewrite csub_exist_sec. apply LV_of_B.
  - apply LUt_exist. exists v1. split; [reflexivity|]. exists (csub_ty θ t).
    intros m' Hm. rewrite csub_up_ty. rewrite <- csub_inst_ty.
    eapply LU_mono_idx; [|exact (proj1 (LV_LU _ _ _ _ _ HH))]. lia.
  - apply LUt_exist. exists v2. split; [reflexivity|]. exists (csub_ty θ t).
    intros m' Hm. rewrite csub_up_ty. rewrite <- csub_inst_ty.
    eapply LU_mono_idx; [|exact (proj2 (LV_LU _ _ _ _ _ HH))]. lia.
  - intros _. apply LB_exist. exists v1, v2. split; [reflexivity|]. split; [reflexivity|].
    exists (csub_ty θ t). intros m' Hm. rewrite csub_up_ty. rewrite <- csub_inst_ty.
    eapply LV_mono_idx; [|exact HH]. lia.
Qed.

Lemma pack_LU m W s θ τ t v :
  LU m W s (csub θ τ.|[t/]) v →
  LU m W s (csub θ (TSec (LLabel bot) (TExist τ))) (PackV v).
Proof.
  intros HH. rewrite csub_exist_sec. apply LU_sec.
  apply LUt_exist. exists v. split; [reflexivity|]. exists (csub_ty θ t).
  intros m' Hm. rewrite csub_up_ty. rewrite <- csub_inst_ty.
  eapply LU_mono_idx; [|exact HH]. lia.
Qed.

Lemma fold_LV m W θ τ v1 v2 :
  LV m W (csub θ τ.|[TRec τ/]) v1 v2 →
  LV m W (csub θ (TSec (LLabel bot) (TRec τ))) (FoldV v1) (FoldV v2).
Proof.
  intros HH. rewrite csub_rec_sec. rewrite csub_unfold_eq in HH. apply LV_of_B.
  - apply LUt_rec. exists v1. split; [reflexivity|].
    intros m' Hm. eapply LU_mono_idx; [|exact (proj1 (LV_LU _ _ _ _ _ HH))]. lia.
  - apply LUt_rec. exists v2. split; [reflexivity|].
    intros m' Hm. eapply LU_mono_idx; [|exact (proj2 (LV_LU _ _ _ _ _ HH))]. lia.
  - intros _. apply LB_rec. exists v1, v2. split; [reflexivity|]. split; [reflexivity|].
    intros m' Hm. eapply LV_mono_idx; [|exact HH]. lia.
Qed.

Lemma fold_LU m W s θ τ v :
  LU m W s (csub θ τ.|[TRec τ/]) v →
  LU m W s (csub θ (TSec (LLabel bot) (TRec τ))) (FoldV v).
Proof.
  intros HH. rewrite csub_rec_sec. rewrite csub_unfold_eq in HH. apply LU_sec.
  apply LUt_rec. exists v. split; [reflexivity|].
  intros m' Hm. eapply LU_mono_idx; [|exact HH]. lia.
Qed.

Lemma compat_pack Γ pc e τ (t : type) :
  sem Γ pc e τ.|[t/] → sem Γ pc (Pack e) (TSec (LLabel bot) (TExist τ)).
Proof.
  intros [Hb Hu]. split.
  - intros θ n W γ1 γ2 Henv.

    match goal with |- E n W ?T _ _ => change (E n W T (fill [PackCtx] e.[γ1]) (fill [PackCtx] e.[γ2])) end.
    eapply E_bind; [apply Hb; exact Henv|].
    intros m W' v1 v2 Hm HW HV. simpl.
    change (Pack (# v1)) with (# (PackV v1)). change (Pack (# v2)) with (# (PackV v2)).
    apply E_val. eapply pack_LV; exact HV.
  - intros θ Hpc s n W γ Henv.
    match goal with |- UE n W s ?T _ => change (UE n W s T (fill [PackCtx] e.[γ])) end.
    eapply UE_bind; [apply Hu; eauto|].
    intros m W' v Hm HW HU. simpl.
    change (Pack (# v)) with (# (PackV v)).
    apply UE_val. eapply pack_LU; exact HU.
Qed.

Lemma compat_fold Γ pc e τ :
  sem Γ pc e τ.|[TRec τ/] → sem Γ pc (Fold e) (TSec (LLabel bot) (TRec τ)).
Proof.
  intros [Hb Hu]. split.
  - intros θ n W γ1 γ2 Henv.

    match goal with |- E n W ?T _ _ => change (E n W T (fill [FoldCtx] e.[γ1]) (fill [FoldCtx] e.[γ2])) end.
    eapply E_bind; [apply Hb; exact Henv|].
    intros m W' v1 v2 Hm HW HV. simpl.
    change (Fold (# v1)) with (# (FoldV v1)). change (Fold (# v2)) with (# (FoldV v2)).
    apply E_val. apply fold_LV; exact HV.
  - intros θ Hpc s n W γ Henv.
    match goal with |- UE n W s ?T _ => change (UE n W s T (fill [FoldCtx] e.[γ])) end.
    eapply UE_bind; [apply Hu; eauto|].
    intros m W' v Hm HW HU. simpl.
    change (Fold (# v)) with (# (FoldV v)).
    apply UE_val. apply fold_LU; exact HU.
Qed.

Lemma compat_unfold Γ pc e τ ℓ :
  type_flowsto τ.|[TRec τ/] ℓ → sem Γ pc e (TSec ℓ (TRec τ)) → sem Γ pc (Unfold e) τ.|[TRec τ/].
Proof.
  intros Hfl [Hb Hu]. split.
  - intros θ n W γ1 γ2 Henv.

    match goal with |- E n W ?T _ _ => change (E n W T (fill [UnfoldCtx] e.[γ1]) (fill [UnfoldCtx] e.[γ2])) end.
    eapply E_bind; [apply Hb; exact Henv|].
    intros m W' v1 v2 Hm HW HV. simpl.
    rewrite csub_sec in HV.
    destruct (lowt_dec ℓ.[θ.2]) as [Hl|Hl].
    + apply LV_low_B in HV; [|exact Hl].
      rewrite csub_ty_rec in HV.
      apply LB_rec in HV as (a1 & a2 & -> & -> & Ha).
      eapply E_pure; [apply pure_unfold|apply pure_unfold|].
      intros H2. rewrite csub_unfold_eq. apply E_val. eapply Ha. lia.
    + pose proof (LV_LU _ _ _ _ _ HV) as [H1 H2].
      apply LU_sec in H1. apply LU_sec in H2. rewrite csub_ty_rec in H1, H2.
      apply LUt_rec in H1 as (a1 & -> & Ha1).
      apply LUt_rec in H2 as (a2 & -> & Ha2).
      eapply E_pure; [apply pure_unfold|apply pure_unfold|].
      intros H2. rewrite csub_unfold_eq. apply E_val.
      apply LV_of_LU_high.
      * rewrite <- csub_unfold_eq, sec_label_csub_C5.
        eapply flowsto_high; [apply flowsto_sec_label; exact Hfl|exact Hl].
      * apply Ha1. lia.
      * apply Ha2. lia.
  - intros θ Hpc s n W γ Henv.
    match goal with |- UE n W s ?T _ => change (UE n W s T (fill [UnfoldCtx] e.[γ])) end.
    eapply UE_bind; [apply Hu; eauto|].
    intros m W' v Hm HW HU. simpl.
    rewrite csub_sec in HU. apply LU_sec in HU. rewrite csub_ty_rec in HU.
    apply LUt_rec in HU as (a & -> & Ha).
    eapply UE_pure; [apply pure_unfold|].
    intros H1. rewrite csub_unfold_eq. apply UE_val. apply Ha. lia.
Qed.

Lemma unpack_un_step Γ pc e2 τ1 τ2 ℓ θ n m W W' s γ a :
  sem_un (τ1 :: (hsubst_sectype (ren (+1)) <$> Γ)) (LJoin pc ℓ) e2 (hsubst_sectype (ren (+1)) τ2) →
  ¬ lowt (LJoin pc ℓ).[θ.2] → env_un n W s θ Γ γ → m ≤ n → W ⊆ W' →
  (∃ t : type, ∀ m', m' < m → LU m' W' s (csub (upt θ) τ1).|[t/] a) →
  UE m W' s (csub θ τ2) (Unpack (# (PackV a)) e2.[up γ]).
Proof.
  intros Hu Hpc Henv Hm HW [t Ha].
  eapply UE_pure; [apply pure_unpack|].
  intros H1. rewrite subst_lam_inst.
  pose proof (Hu (t .: θ.1, θ.2) Hpc s (m - 1) W' (# a .: γ)) as HH.
  rewrite csub_weak_ty in HH. apply HH.
  apply env_un_cons.
  - rewrite <- csub_up_ty. apply Ha. lia.
  - apply env_un_shift_ty. eapply env_un_mono; [|exact HW|exact Henv]. lia.
Qed.

Lemma compat_unpack Γ pc e1 e2 τ1 τ2 ℓ :
  type_flowsto τ2 ℓ → sem Γ pc e1 (TSec ℓ (TExist τ1)) →
  sem (τ1 :: (hsubst_sectype (ren (+1)) <$> Γ)) (LJoin pc ℓ) e2 (hsubst_sectype (ren (+1)) τ2) →
  sem Γ pc (Unpack e1 e2) τ2.
Proof.
  intros Hfl [Hb1 Hu1] [Hb2 Hu2]. split.
  - intros θ n W γ1 γ2 Henv.

    match goal with |- E n W ?T _ _ => change (E n W T (fill [UnpackCtx e2.[up γ1]] e1.[γ1]) (fill [UnpackCtx e2.[up γ2]] e1.[γ2])) end.
    eapply E_bind; [apply Hb1; exact Henv|].
    intros m W' v1 v2 Hm HW HV. simpl.
    rewrite csub_sec in HV.
    destruct (lowt_dec ℓ.[θ.2]) as [Hl|Hl].
    + apply LV_low_B in HV; [|exact Hl].
      rewrite csub_ty_exist in HV.
      apply LB_exist in HV as (a1 & a2 & -> & -> & t & Ha).
      eapply E_pure; [apply pure_unpack|apply pure_unpack|].
      intros H2. rewrite !subst_lam_inst.
      pose proof (Hb2 (t .: θ.1, θ.2) (m - 2) W' (# a1 .: γ1) (# a2 .: γ2)) as HH.
      rewrite csub_weak_ty in HH. apply HH.
      apply env_rel_cons.
      * rewrite <- csub_up_ty. apply Ha. lia.
      * apply env_rel_shift_ty. eapply env_rel_mono; [|exact HW|exact Henv]. lia.
    + pose proof (LV_LU _ _ _ _ _ HV) as [H1 H2].
      apply LU_sec in H1. apply LU_sec in H2. rewrite csub_ty_exist in H1, H2.
      apply LUt_exist in H1 as (a1 & -> & H1).
      apply LUt_exist in H2 as (a2 & -> & H2).
      assert (Hpc : ¬ lowt (LJoin pc ℓ).[θ.2]).
      { rewrite subst_join, lowt_join. intros [_ HH]. exact (Hl HH). }
      destruct (env_rel_un _ _ _ _ _ _ Henv) as [Hen1 Hen2].
      apply E_of_UE.
      * rewrite sec_label_csub_C5. eapply flowsto_high; [apply flowsto_sec_label; exact Hfl|exact Hl].
      * eapply unpack_un_step; [exact Hu2|exact Hpc|exact Hen1|exact Hm|exact HW|eauto].
      * eapply unpack_un_step; [exact Hu2|exact Hpc|exact Hen2|exact Hm|exact HW|eauto].
  - intros θ Hpc s n W γ Henv.
    match goal with |- UE n W s ?T _ => change (UE n W s T (fill [UnpackCtx e2.[up γ]] e1.[γ])) end.
    eapply UE_bind; [apply Hu1; eauto|].
    intros m W' v Hm HW HU. simpl.
    rewrite csub_sec in HU. apply LU_sec in HU. rewrite csub_ty_exist in HU.
    apply LUt_exist in HU as (a & -> & Ha).
    assert (Hpc' : ¬ lowt (LJoin pc ℓ).[θ.2]).
    { rewrite subst_join, lowt_join. intros [HH _]. exact (Hpc HH). }
    eapply unpack_un_step; [exact Hu2|exact Hpc'|exact Henv|exact Hm|exact HW|eauto].
Qed.

End compat.
(* ====== END C5 ====== *)

(* ################ part C6 ################ *)
(* ====== BEGIN C6 ====== *)
Section compat.
Context `{SecurityLattice label}.

Lemma sec_label_csub_C6_C5 θ τ : sec_label (csub θ τ) = (sec_label τ).[θ.2].
Proof. destruct τ; reflexivity. Qed.

Lemma tf_unfold τ ℓ : type_flowsto τ ℓ → ℓ ⊑ₛ sec_label τ.
Proof. destruct τ; intros H'; exact H'. Qed.

(* high result type from a high guard label *)
Lemma high_res θ ℓ τ' :
  ℓ ⊑ₛ sec_label τ' → ¬ lowt ℓ.[θ.2] → ¬ lowt (sec_label (csub θ τ')).
Proof. intros H1 H2; rewrite sec_label_csub_C6_C5; exact (flowsto_high _ _ _ H1 H2). Qed.

Lemma join_high pc ℓ (σ : var → label_term) l :
  (LJoin pc ℓ) ⊑ₛ l → ¬ lowt ℓ.[σ] → ¬ lowt l.[σ].
Proof.
  intros Hf Hn Hl. apply Hn.
  pose proof (flowsto_low _ _ σ Hf Hl) as H1.
  change (lowt (LJoin pc.[σ] ℓ.[σ])) in H1.
  exact (proj2 (proj1 (lowt_join _ _) H1)).
Qed.

Lemma join_high_pc pc ℓ (σ : var → label_term) l :
  (LJoin pc ℓ) ⊑ₛ l → ¬ lowt pc.[σ] → ¬ lowt l.[σ].
Proof.
  intros Hf Hn. apply (flowsto_high _ _ σ Hf).
  intros H1. apply Hn.
  change (lowt (LJoin pc.[σ] ℓ.[σ])) in H1.
  exact (proj1 (proj1 (lowt_join _ _) H1)).
Qed.

Lemma compat_tlam Γ pc e τ ℓe :
  sem (hsubst_sectype (ren (+1)) <$> Γ) ℓe e τ →
  sem Γ pc (TLam e) (TSec (LLabel bot) (TForall ℓe τ)).
Proof.
  intros [Hb Hu]. split.
  - intros θ n W γ1 γ2 Henv.
    change ((TLam e).[γ1]) with (# (TLamV e.[γ1])).
    change ((TLam e).[γ2]) with (# (TLamV e.[γ2])).
    apply E_val. rewrite csub_sec, csub_ty_forall.
    apply LV_of_B.
    + apply LUt_forall. exists e.[γ1]. split; [reflexivity|].
      intros Hnl m Hm W' HW t.
      rewrite csub_up_ty.
      refine (Hu (t .: θ.1, θ.2) Hnl true m W' γ1 _).
      apply env_un_shift_ty.
      exact (env_un_mono _ _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Hm) HW (proj1 (env_rel_un _ _ _ _ _ _ Henv))).
    + apply LUt_forall. exists e.[γ2]. split; [reflexivity|].
      intros Hnl m Hm W' HW t.
      rewrite csub_up_ty.
      refine (Hu (t .: θ.1, θ.2) Hnl false m W' γ2 _).
      apply env_un_shift_ty.
      exact (env_un_mono _ _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Hm) HW (proj2 (env_rel_un _ _ _ _ _ _ Henv))).
    + intros _. apply LB_forall. exists e.[γ1], e.[γ2].
      split; [reflexivity|]. split; [reflexivity|].
      intros m Hm W' HW t.
      rewrite csub_up_ty.
      refine (Hb (t .: θ.1, θ.2) m W' γ1 γ2 _).
      apply env_rel_shift_ty.
      exact (env_rel_mono _ _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Hm) HW Henv).
  - intros θ Hpc s n W γ Henv.
    change ((TLam e).[γ]) with (# (TLamV e.[γ])).
    apply UE_val. rewrite csub_sec, csub_ty_forall.
    apply LU_sec. apply LUt_forall. exists e.[γ]. split; [reflexivity|].
    intros Hnl m Hm W' HW t.
    rewrite csub_up_ty.
    refine (Hu (t .: θ.1, θ.2) Hnl s m W' γ _).
    apply env_un_shift_ty.
    exact (env_un_mono _ _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Hm) HW Henv).
Qed.

Lemma compat_tapp Γ pc e τ (t' : type) ℓ ℓe :
  flowsto (LJoin pc ℓ) ℓe → type_flowsto τ.|[t'/] ℓ →
  sem Γ pc e (TSec ℓ (TForall ℓe τ)) → sem Γ pc (TApp e) τ.|[t'/].
Proof.
  intros Hf Ht [Hb Hu]. split.
  - intros θ n W γ1 γ2 Henv.
    change ((TApp e).[γ1]) with (fill [TAppCtx] e.[γ1]).
    change ((TApp e).[γ2]) with (fill [TAppCtx] e.[γ2]).
    eapply E_bind; [exact (Hb θ n W γ1 γ2 Henv)|].
    intros m W' v1 v2 Hmn HW HV.
    rewrite csub_sec, csub_ty_forall in HV.
    apply LV_sec in HV. destruct HV as [U1 [U2 B]].
    destruct (lowt_dec ℓ.[θ.2]) as [Hl|Hh].
    + pose proof (B Hl) as B'. apply LB_forall in B'.
      destruct B' as [e1 [e2 [-> [-> Hbody]]]].
      eapply E_pure; [exact (pure_tbeta e1)|exact (pure_tbeta e2)|].
      intros H2.
      pose proof (Hbody (m-2) ltac:(lia) W' (reflexivity _) (csub_ty θ t')) as Hbd.
      rewrite csub_up_ty in Hbd. rewrite csub_inst_ty. exact Hbd.
    + pose proof (join_high _ _ _ _ Hf Hh) as Hnl.
      apply LUt_forall in U1. destruct U1 as [e1 [-> U1]].
      apply LUt_forall in U2. destruct U2 as [e2 [-> U2]].
      apply E_of_UE.
      * exact (high_res θ ℓ _ (tf_unfold _ _ Ht) Hh).
      * apply (UE_pure _ _ _ _ (TApp (# TLamV e1)) e1 (pure_tbeta e1)).
        intros H1.
        pose proof (U1 Hnl (m-1) ltac:(lia) W' (reflexivity _) (csub_ty θ t')) as Hbd.
        rewrite csub_up_ty in Hbd. rewrite csub_inst_ty. exact Hbd.
      * apply (UE_pure _ _ _ _ (TApp (# TLamV e2)) e2 (pure_tbeta e2)).
        intros H1.
        pose proof (U2 Hnl (m-1) ltac:(lia) W' (reflexivity _) (csub_ty θ t')) as Hbd.
        rewrite csub_up_ty in Hbd. rewrite csub_inst_ty. exact Hbd.
  - intros θ Hpc s n W γ Henv.
    change ((TApp e).[γ]) with (fill [TAppCtx] e.[γ]).
    eapply UE_bind; [exact (Hu θ Hpc s n W γ Henv)|].
    intros m W' v Hmn HW HU.
    rewrite csub_sec, csub_ty_forall in HU.
    apply LU_sec in HU. apply LUt_forall in HU.
    destruct HU as [e1 [-> U1]].
    pose proof (join_high_pc _ _ _ _ Hf Hpc) as Hnl.
    apply (UE_pure _ _ _ _ (TApp (# TLamV e1)) e1 (pure_tbeta e1)).
    intros H1.
    pose proof (U1 Hnl (m-1) ltac:(lia) W' (reflexivity _) (csub_ty θ t')) as Hbd.
    rewrite csub_up_ty in Hbd. rewrite csub_inst_ty. exact Hbd.
Qed.

Lemma compat_tllam Γ pc e τ ℓe :
  sem (hsubst_label_sectype (ren (+1)) <$> Γ) ℓe e τ →
  sem Γ pc (TLLam e) (TSec (LLabel bot) (TLForall ℓe τ)).
Proof.
  intros [Hb Hu]. split.
  - intros θ n W γ1 γ2 Henv.
    change ((TLLam e).[γ1]) with (# (TLLamV e.[γ1])).
    change ((TLLam e).[γ2]) with (# (TLLamV e.[γ2])).
    apply E_val. rewrite csub_sec, csub_ty_lforall.
    apply LV_of_B.
    + apply LUt_lforall. exists e.[γ1]. split; [reflexivity|].
      intros ℓ0 Hnl m Hm W' HW.
      rewrite csub_up_lbl.
      rewrite lbl_up_inst in Hnl.
      refine (Hu (θ.1, ℓ0 .: θ.2) Hnl true m W' γ1 _).
      apply env_un_shift_lbl.
      exact (env_un_mono _ _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Hm) HW (proj1 (env_rel_un _ _ _ _ _ _ Henv))).
    + apply LUt_lforall. exists e.[γ2]. split; [reflexivity|].
      intros ℓ0 Hnl m Hm W' HW.
      rewrite csub_up_lbl.
      rewrite lbl_up_inst in Hnl.
      refine (Hu (θ.1, ℓ0 .: θ.2) Hnl false m W' γ2 _).
      apply env_un_shift_lbl.
      exact (env_un_mono _ _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Hm) HW (proj2 (env_rel_un _ _ _ _ _ _ Henv))).
    + intros _. apply LB_lforall. exists e.[γ1], e.[γ2].
      split; [reflexivity|]. split; [reflexivity|].
      intros m Hm W' HW ℓ0.
      rewrite csub_up_lbl.
      refine (Hb (θ.1, ℓ0 .: θ.2) m W' γ1 γ2 _).
      apply env_rel_shift_lbl.
      exact (env_rel_mono _ _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Hm) HW Henv).
  - intros θ Hpc s n W γ Henv.
    change ((TLLam e).[γ]) with (# (TLLamV e.[γ])).
    apply UE_val. rewrite csub_sec, csub_ty_lforall.
    apply LU_sec. apply LUt_lforall. exists e.[γ]. split; [reflexivity|].
    intros ℓ0 Hnl m Hm W' HW.
    rewrite csub_up_lbl.
    rewrite lbl_up_inst in Hnl.
    refine (Hu (θ.1, ℓ0 .: θ.2) Hnl s m W' γ _).
    apply env_un_shift_lbl.
    exact (env_un_mono _ _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Hm) HW Henv).
Qed.

Lemma compat_tlapp Γ pc e τ (ℓ ℓ' ℓe : label_term) :
  flowsto (LJoin pc ℓ) ℓe.[ℓ'/] → type_flowsto τ.|[ℓ'/] ℓ →
  sem Γ pc e (TSec ℓ (TLForall ℓe τ)) → sem Γ pc (TLApp e) τ.|[ℓ'/].
Proof.
  intros Hf Ht [Hb Hu]. split.
  - intros θ n W γ1 γ2 Henv.
    change ((TLApp e).[γ1]) with (fill [TLAppCtx] e.[γ1]).
    change ((TLApp e).[γ2]) with (fill [TLAppCtx] e.[γ2]).
    eapply E_bind; [exact (Hb θ n W γ1 γ2 Henv)|].
    intros m W' v1 v2 Hmn HW HV.
    rewrite csub_sec, csub_ty_lforall in HV.
    apply LV_sec in HV. destruct HV as [U1 [U2 B]].
    destruct (lowt_dec ℓ.[θ.2]) as [Hl|Hh].
    + pose proof (B Hl) as B'. apply LB_lforall in B'.
      destruct B' as [e1 [e2 [-> [-> Hbody]]]].
      eapply E_pure; [exact (pure_lbeta e1)|exact (pure_lbeta e2)|].
      intros H2.
      pose proof (Hbody (m-2) ltac:(lia) W' (reflexivity _) ℓ'.[θ.2]) as Hbd.
      rewrite csub_up_lbl in Hbd. rewrite csub_inst_lbl. exact Hbd.
    + pose proof (join_high _ _ _ _ Hf Hh) as Hnl0.
      rewrite lbl_inst_comm in Hnl0.
      apply LUt_lforall in U1. destruct U1 as [e1 [-> U1]].
      apply LUt_lforall in U2. destruct U2 as [e2 [-> U2]].
      apply E_of_UE.
      * exact (high_res θ ℓ _ (tf_unfold _ _ Ht) Hh).
      * apply (UE_pure _ _ _ _ (TLApp (# TLLamV e1)) e1 (pure_lbeta e1)).
        intros H1.
        pose proof (U1 ℓ'.[θ.2] Hnl0 (m-1) ltac:(lia) W' (reflexivity _)) as Hbd.
        rewrite csub_up_lbl in Hbd. rewrite csub_inst_lbl. exact Hbd.
      * apply (UE_pure _ _ _ _ (TLApp (# TLLamV e2)) e2 (pure_lbeta e2)).
        intros H1.
        pose proof (U2 ℓ'.[θ.2] Hnl0 (m-1) ltac:(lia) W' (reflexivity _)) as Hbd.
        rewrite csub_up_lbl in Hbd. rewrite csub_inst_lbl. exact Hbd.
  - intros θ Hpc s n W γ Henv.
    change ((TLApp e).[γ]) with (fill [TLAppCtx] e.[γ]).
    eapply UE_bind; [exact (Hu θ Hpc s n W γ Henv)|].
    intros m W' v Hmn HW HU.
    rewrite csub_sec, csub_ty_lforall in HU.
    apply LU_sec in HU. apply LUt_lforall in HU.
    destruct HU as [e1 [-> U1]].
    pose proof (join_high_pc _ _ _ _ Hf Hpc) as Hnl0.
    rewrite lbl_inst_comm in Hnl0.
    apply (UE_pure _ _ _ _ (TLApp (# TLLamV e1)) e1 (pure_lbeta e1)).
    intros H1.
    pose proof (U1 ℓ'.[θ.2] Hnl0 (m-1) ltac:(lia) W' (reflexivity _)) as Hbd.
    rewrite csub_up_lbl in Hbd. rewrite csub_inst_lbl. exact Hbd.
Qed.

End compat.
(* ====== END C6 ====== *)

(* ################ part C7 ################ *)
(* ====== BEGIN C7 ====== *)
Section compat.
Context `{SecurityLattice label}.

(* ---- introduction of values ---- *)
Lemma LV_pair_intro n W ℓ τ1 τ2 a1 b1 a2 b2 :
  LV n W τ1 a1 a2 → LV n W τ2 b1 b2 →
  LV n W (TSec ℓ (TProd τ1 τ2)) (PairV a1 b1) (PairV a2 b2).
Proof.
  intros H1 H2. apply LV_of_B.
  - apply LUt_prod. destruct (LV_LU _ _ _ _ _ H1) as [? _], (LV_LU _ _ _ _ _ H2) as [? _].
    eauto.
  - apply LUt_prod. destruct (LV_LU _ _ _ _ _ H1) as [_ ?], (LV_LU _ _ _ _ _ H2) as [_ ?].
    eauto.
  - intros _. apply LB_prod. eauto 10.
Qed.

Lemma LV_injl_intro n W ℓ τ1 τ2 a1 a2 :
  LV n W τ1 a1 a2 → LV n W (TSec ℓ (TSum τ1 τ2)) (InjLV a1) (InjLV a2).
Proof.
  intros H1. apply LV_of_B.
  - apply LUt_sum. left. destruct (LV_LU _ _ _ _ _ H1) as [? _]. eauto.
  - apply LUt_sum. left. destruct (LV_LU _ _ _ _ _ H1) as [_ ?]. eauto.
  - intros _. apply LB_sum. left. eauto.
Qed.

Lemma LV_injr_intro n W ℓ τ1 τ2 a1 a2 :
  LV n W τ2 a1 a2 → LV n W (TSec ℓ (TSum τ1 τ2)) (InjRV a1) (InjRV a2).
Proof.
  intros H1. apply LV_of_B.
  - apply LUt_sum. right. destruct (LV_LU _ _ _ _ _ H1) as [? _]. eauto.
  - apply LUt_sum. right. destruct (LV_LU _ _ _ _ _ H1) as [_ ?]. eauto.
  - intros _. apply LB_sum. right. eauto.
Qed.

Lemma LU_pair_intro n W s ℓ τ1 τ2 a b :
  LU n W s τ1 a → LU n W s τ2 b → LU n W s (TSec ℓ (TProd τ1 τ2)) (PairV a b).
Proof. intros. apply LU_sec, LUt_prod. eauto. Qed.
Lemma LU_injl_intro n W s ℓ τ1 τ2 a :
  LU n W s τ1 a → LU n W s (TSec ℓ (TSum τ1 τ2)) (InjLV a).
Proof. intros. apply LU_sec, LUt_sum. left. eauto. Qed.
Lemma LU_injr_intro n W s ℓ τ1 τ2 a :
  LU n W s τ2 a → LU n W s (TSec ℓ (TSum τ1 τ2)) (InjRV a).
Proof. intros. apply LU_sec, LUt_sum. right. eauto. Qed.

Lemma compat_pair Γ pc e1 e2 τ1 τ2 :
  sem Γ pc e1 τ1 → sem Γ pc e2 τ2 → sem Γ pc (Pair e1 e2) (TSec (LLabel bot) (TProd τ1 τ2)).
Proof.
  intros [B1 U1] [B2 U2]. split.
  - intros θ n W γ1 γ2 Henv.
    rewrite csub_sec, csub_ty_prod.
    eapply (E_bind n W (csub θ τ1) _ [PairLCtx e2.[γ1]] [PairLCtx e2.[γ2]] e1.[γ1] e1.[γ2]);
      [by apply B1|].
    intros m W' v1 v2 Hm HW Hv.
    eapply (E_bind m W' (csub θ τ2) _ [PairRCtx v1] [PairRCtx v2] e2.[γ1] e2.[γ2]).
    + apply B2. eapply env_rel_mono; eauto.
    + intros m' W'' w1 w2 Hm' HW' Hw.
      apply (E_val _ _ _ (PairV v1 w1) (PairV v2 w2)). apply LV_pair_intro; [|done].
      eapply LV_mono_world; [exact HW'|]. eapply LV_mono_idx; eauto.
  - intros θ Hpc s n W γ Henv.
    rewrite csub_sec, csub_ty_prod.
    eapply (UE_bind n W s (csub θ τ1) _ [PairLCtx e2.[γ]] e1.[γ]); [by apply U1|].
    intros m W' v Hm HW Hv.
    eapply (UE_bind m W' s (csub θ τ2) _ [PairRCtx v] e2.[γ]).
    + apply U2; [done|]. eapply env_un_mono; eauto.
    + intros m' W'' w Hm' HW' Hw.
      apply (UE_val _ _ _ _ (PairV v w)). apply LU_pair_intro; [|done].
      eapply LU_mono_world; [exact HW'|]. eapply LU_mono_idx; eauto.
Qed.

Lemma compat_injl Γ pc e τ1 τ2 :
  sem Γ pc e τ1 → sem Γ pc (InjL e) (TSec (LLabel bot) (TSum τ1 τ2)).
Proof.
  intros [B U]. split.
  - intros θ n W γ1 γ2 Henv.
    rewrite csub_sec, csub_ty_sum.
    eapply (E_bind n W (csub θ τ1) _ [InjLCtx] [InjLCtx] e.[γ1] e.[γ2]); [by apply B|].
    intros m W' v1 v2 Hm HW Hv.
    apply (E_val _ _ _ (InjLV v1) (InjLV v2)). by apply LV_injl_intro.
  - intros θ Hpc s n W γ Henv.
    rewrite csub_sec, csub_ty_sum.
    eapply (UE_bind n W s (csub θ τ1) _ [InjLCtx] e.[γ]); [by apply U|].
    intros m W' v Hm HW Hv.
    apply (UE_val _ _ _ _ (InjLV v)). by apply LU_injl_intro.
Qed.

Lemma compat_injr Γ pc e τ1 τ2 :
  sem Γ pc e τ2 → sem Γ pc (InjR e) (TSec (LLabel bot) (TSum τ1 τ2)).
Proof.
  intros [B U]. split.
  - intros θ n W γ1 γ2 Henv.
    rewrite csub_sec, csub_ty_sum.
    eapply (E_bind n W (csub θ τ2) _ [InjRCtx] [InjRCtx] e.[γ1] e.[γ2]); [by apply B|].
    intros m W' v1 v2 Hm HW Hv.
    apply (E_val _ _ _ (InjRV v1) (InjRV v2)). by apply LV_injr_intro.
  - intros θ Hpc s n W γ Henv.
    rewrite csub_sec, csub_ty_sum.
    eapply (UE_bind n W s (csub θ τ2) _ [InjRCtx] e.[γ]); [by apply U|].
    intros m W' v Hm HW Hv.
    apply (UE_val _ _ _ _ (InjRV v)). by apply LU_injr_intro.
Qed.

Lemma compat_proj1 Γ pc e τ1 τ2 ℓ :
  sem Γ pc e (TSec ℓ (TProd τ1 τ2)) → type_flowsto τ1 ℓ → sem Γ pc (Proj1 e) τ1.
Proof.
  intros [B U] Hfl. split.
  - intros θ n W γ1 γ2 Henv.
    eapply (E_bind n W (csub θ (TSec ℓ (TProd τ1 τ2))) _ [Proj1Ctx] [Proj1Ctx] e.[γ1] e.[γ2]);
      [by apply B|].
    intros m W' v1 v2 Hm HW Hv.
    rewrite csub_sec, csub_ty_prod in Hv.
    destruct (lowt_dec ℓ.[θ.2]) as [Hl|Hl].
    + apply LV_low_B in Hv; [|done].
      apply LB_prod in Hv as (a1 & b1 & a2 & b2 & -> & -> & Ha & Hb).
      eapply E_pure; [apply pure_proj1|apply pure_proj1|].
      intros H2. apply E_val. eapply LV_mono_idx; [|exact Ha]. lia.
    + destruct (LV_LU _ _ _ _ _ Hv) as [Hu1 Hu2].
      apply LU_sec, LUt_prod in Hu1 as (a1 & b1 & -> & Ha1 & _).
      apply LU_sec, LUt_prod in Hu2 as (a2 & b2 & -> & Ha2 & _).
      eapply E_pure; [apply pure_proj1|apply pure_proj1|].
      intros H2. apply E_val.
      apply LV_of_LU_high.
      * destruct τ1 as [ℓ1 t1]. simpl in *. eapply flowsto_high; eauto.
      * eapply LU_mono_idx; [|exact Ha1]. lia.
      * eapply LU_mono_idx; [|exact Ha2]. lia.
  - intros θ Hpc s n W γ Henv.
    eapply (UE_bind n W s (csub θ (TSec ℓ (TProd τ1 τ2))) _ [Proj1Ctx] e.[γ]); [by apply U|].
    intros m W' v Hm HW Hv.
    rewrite csub_sec, csub_ty_prod in Hv.
    apply LU_sec, LUt_prod in Hv as (a & b & -> & Ha & _).
    eapply UE_pure; [apply pure_proj1|].
    intros H1. apply UE_val. eapply LU_mono_idx; [|exact Ha]. lia.
Qed.

Lemma compat_proj2 Γ pc e τ1 τ2 ℓ :
  sem Γ pc e (TSec ℓ (TProd τ1 τ2)) → type_flowsto τ2 ℓ → sem Γ pc (Proj2 e) τ2.
Proof.
  intros [B U] Hfl. split.
  - intros θ n W γ1 γ2 Henv.
    eapply (E_bind n W (csub θ (TSec ℓ (TProd τ1 τ2))) _ [Proj2Ctx] [Proj2Ctx] e.[γ1] e.[γ2]);
      [by apply B|].
    intros m W' v1 v2 Hm HW Hv.
    rewrite csub_sec, csub_ty_prod in Hv.
    destruct (lowt_dec ℓ.[θ.2]) as [Hl|Hl].
    + apply LV_low_B in Hv; [|done].
      apply LB_prod in Hv as (a1 & b1 & a2 & b2 & -> & -> & Ha & Hb).
      eapply E_pure; [apply pure_proj2|apply pure_proj2|].
      intros H2. apply E_val. eapply LV_mono_idx; [|exact Hb]. lia.
    + destruct (LV_LU _ _ _ _ _ Hv) as [Hu1 Hu2].
      apply LU_sec, LUt_prod in Hu1 as (a1 & b1 & -> & _ & Hb1).
      apply LU_sec, LUt_prod in Hu2 as (a2 & b2 & -> & _ & Hb2).
      eapply E_pure; [apply pure_proj2|apply pure_proj2|].
      intros H2. apply E_val.
      apply LV_of_LU_high.
      * destruct τ2 as [ℓ1 t1]. simpl in *. eapply flowsto_high; eauto.
      * eapply LU_mono_idx; [|exact Hb1]. lia.
      * eapply LU_mono_idx; [|exact Hb2]. lia.
  - intros θ Hpc s n W γ Henv.
    eapply (UE_bind n W s (csub θ (TSec ℓ (TProd τ1 τ2))) _ [Proj2Ctx] e.[γ]); [by apply U|].
    intros m W' v Hm HW Hv.
    rewrite csub_sec, csub_ty_prod in Hv.
    apply LU_sec, LUt_prod in Hv as (a & b & -> & _ & Hb).
    eapply UE_pure; [apply pure_proj2|].
    intros H1. apply UE_val. eapply LU_mono_idx; [|exact Hb]. lia.
Qed.

End compat.
(* ====== END C7 ====== *)

(* ################ part Fund ################ *)
(* ====== BEGIN FUND ====== *)
Section fund.
Context `{SecurityLattice label}.

Theorem fundamental Γ pc e τ : Γ # pc ⊢ₜ e : τ → sem Γ pc e τ.
Proof.
  induction 1.
  - apply compat_unit.
  - apply compat_bool.
  - apply compat_nat.
  - eapply compat_var; eauto.
  - eapply compat_lam; eauto.
  - eapply compat_binop; eauto.
  - eapply compat_app; eauto.
  - eapply compat_letin; eauto.
  - eapply compat_seq; eauto.
  - eapply compat_tlam; eauto.
  - eapply compat_tapp; eauto.
  - eapply compat_tllam; eauto.
  - eapply compat_tlapp; eauto.
  - eapply compat_cond; eauto.
  - eapply compat_pair; eauto.
  - eapply compat_proj1; eauto.
  - eapply compat_proj2; eauto.
  - eapply compat_injl; eauto.
  - eapply compat_injr; eauto.
  - eapply compat_case; eauto.
  - eapply compat_alloc; eauto.
  - eapply compat_store; eauto.
  - eapply compat_load; eauto.
  - eapply compat_pack; eauto.
  - eapply compat_unpack; eauto.
  - eapply compat_fold; eauto.
  - eapply compat_unfold; eauto.
  - eapply compat_sub; eauto.
Qed.

End fund.
(* ====== END FUND ====== *)

(* ################ part Main ################ *)
(* ====== BEGIN MAIN ====== *)
Section soundness.

Context `{SecurityLattice label}.

Theorem soundness_tini (e : expr) v1 v2 v1' v2' ℓ ℓ' :
    ℓ' ⋢ ζ →
    ℓ  ⊑ ζ →
    [TBool @ (LLabel ℓ')] # (LLabel ℓ) ⊢ₜ e : TBool @ (LLabel ℓ) →
    [] # (LLabel ℓ) ⊢ₜ #v1 : TBool @ (LLabel ℓ') →
    [] # (LLabel ℓ) ⊢ₜ #v2 : TBool @ (LLabel ℓ') →
    ((∃ σ1, rtc pstep (e.[# v1/], ∅) (# v1', σ1)) ∧
     (∃ σ2, rtc pstep (e.[# v2/], ∅) (# v2', σ2))) →
    v1' = v2'.
Proof.
  intros Hhigh Hlow Htyp Hv1 Hv2 [[σ1 R1] [σ2 R2]].
  apply rtc_nsteps in R1 as [k1 R1].
  apply rtc_nsteps in R2 as [k2 R2].
  set (θ := ((ids, ids) : clos)).
  set (τ0 := TSec (LLabel ℓ') TBool).
  set (n := S (k1 + k2)).
  (* a closed typed value is related to itself, hence is a boolean *)
  assert (Hval : ∀ v, [] # (LLabel ℓ) ⊢ₜ # v : τ0 → ∃ b, v = BoolV b).
  { intros v Hv.
    destruct (fundamental _ _ _ _ Hv) as [Hb _].
    unfold sem_bin in Hb.
    assert (Henv : env_rel n [] θ [] (λ x, ids x) (λ x, ids x)).
    { intros x τ Hx. rewrite lookup_nil in Hx. discriminate. }
    pose proof (Hb θ n [] _ _ Henv) as HE.
    rewrite !subst_of_val_ids in HE by (intros; reflexivity).
    destruct (HE ∅ ∅ 0 0 v v ∅ ∅ (HS_empty n) (Nat.lt_0_succ _ : 0 + 0 < S (k1 + k2))
      (nsteps_O _ _ ) (nsteps_O _ _)) as (W' & Hsub & Hhs & Hrel).
    pose proof (LV_LU _ _ _ _ _ Hrel) as [Hl _].
    apply LU_sec in Hl. apply LUt_bool in Hl. exact Hl. }
  destruct (Hval v1 Hv1) as [b1 ->].
  destruct (Hval v2 Hv2) as [b2 ->].
  assert (Henv : env_rel n [] θ [τ0] (# (BoolV b1) .: ids) (# (BoolV b2) .: ids)).
  { intros x τ Hx. destruct x as [|x]; simpl in Hx; [|rewrite lookup_nil in Hx; discriminate].
    injection Hx as <-. exists (BoolV b1), (BoolV b2). split; [reflexivity|]. split; [reflexivity|].
    apply LV_of_LU_high.
    - simpl. intros Hl. apply Hhigh. apply lowt_label. exact Hl.
    - apply LU_sec, LUt_bool. eauto.
    - apply LU_sec, LUt_bool. eauto. }
  destruct (fundamental _ _ _ _ Htyp) as [Hb _].
  pose proof (Hb θ n [] _ _ Henv) as HE.
  destruct (HE ∅ ∅ k1 k2 v1' v2' σ1 σ2 (HS_empty n) (Nat.lt_succ_diag_r _) R1 R2)
    as (W' & Hsub & Hhs & Hrel).
  assert (Hrel' : LV (n - k1 - k2) W' (TSec (LLabel ℓ) TBool) v1' v2') by exact Hrel.
  pose proof (LV_low_B _ _ _ _ _ _ (proj2 (lowt_label ℓ) Hlow) Hrel') as HB.
  apply LB_bool in HB. exact HB.
Qed.

End soundness.
(* ====== END MAIN ====== *)

