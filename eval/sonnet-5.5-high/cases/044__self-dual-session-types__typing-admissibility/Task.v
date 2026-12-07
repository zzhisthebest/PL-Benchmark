Require Import Language Sessions.
Definition frob (s : session_type) := match s with
  | SendTB n ts σs => SendTB n ts σs
  | RecvTB n ts σs => RecvTB n ts σs
  | EndTB => EndTB end.
Lemma frob_eq s : s = frob s. Proof. destruct s; reflexivity. Qed.
Definition equiv_frob a b : frob a ≡ frob b -> a ≡ b :=
  match a, b with
  | SendTB _ _ _, SendTB _ _ _ => λ H, H
  | SendTB _ _ _, RecvTB _ _ _ => λ H, H
  | SendTB _ _ _, EndTB => λ H, H
  | RecvTB _ _ _, SendTB _ _ _ => λ H, H
  | RecvTB _ _ _, RecvTB _ _ _ => λ H, H
  | RecvTB _ _ _, EndTB => λ H, H
  | EndTB, SendTB _ _ _ => λ H, H
  | EndTB, RecvTB _ _ _ => λ H, H
  | EndTB, EndTB => λ H, H
  end.

Lemma dual_dual_equiv σ : dual (dual σ) ≡ σ.
Proof.
  revert σ. cofix CH. intros σ. destruct σ as [n ts σs|n ts σs|]; apply equiv_frob; simpl.
  - refine (cteq_SendT _ _ _ _ _ (fun i => eq_refl) (fun i => CH _)).
  - refine (cteq_RecvT _ _ _ _ _ (fun i => eq_refl) (fun i => CH _)).
  - apply cteq_EndT.
Defined.

Lemma dual_dual σ : dual (dual σ) = σ.
Proof. apply session_type_extensionality, dual_dual_equiv. Qed.

Definition frobT (t : type) := match t with
  | FunT l a b => FunT l a b
  | UnitT => UnitT
  | PairT a b => PairT a b
  | SumT n ts => SumT n ts end.
Lemma frobT_eq t : t = frobT t. Proof. destruct t; reflexivity. Qed.

Lemma dual_Send n ts σs : dual (SendTB n ts σs) = RecvTB n ts (λ i, dual (σs i)).
Proof. apply frob_eq. Qed.
Lemma dual_Recv n ts σs : dual (RecvTB n ts σs) = SendTB n ts (λ i, dual (σs i)).
Proof. apply frob_eq. Qed.
Lemma dual_End : dual EndTB = EndTB.
Proof. apply frob_eq. Qed.
Lemma toL_Send n ts σs :
  toL (SendTB n ts σs) = FunT Lin (SumT n (λ i, PairT (toL (dual (σs i))) (ts i))) UnitT.
Proof. apply frobT_eq. Qed.
Lemma toL_Recv n ts σs :
  toL (RecvTB n ts σs) = FunT Lin UnitT (SumT n (λ i, PairT (toL (σs i)) (ts i))).
Proof. apply frobT_eq. Qed.
Lemma toL_End : toL EndTB = FunT Lin UnitT UnitT.
Proof. apply frobT_eq. Qed.

Lemma toL_fun σ : ∃ a b, toL σ = FunT Lin a b ∧ toL (dual σ) = FunT Lin b a.
Proof.
  destruct σ as [n ts σs|n ts σs|].
  - rewrite dual_Send, toL_Send, toL_Recv. eauto.
  - rewrite dual_Recv, toL_Send, toL_Recv.
    eexists _, _. split; [reflexivity|].
    f_equal. f_equal. apply functional_extensionality_dep. intros i.
    now rewrite dual_dual.
  - rewrite dual_End, toL_End. eauto.
Qed.

Theorem ForkB_typed Γ σ e :
  typed Γ e (FunT Lin (toL (dual σ)) UnitT) ->
  typed Γ (ForkB e) (toL σ).
Proof.
  intros H. destruct (toL_fun σ) as (a & b & H1 & H2).
  rewrite H1. rewrite H2 in H. exact (Fork_typed _ _ _ _ H).
Qed.

Lemma env_unr_empty : env_unr ∅.
Proof. intros x t H. simplify_map_eq. Qed.

Lemma env_union_lookup (Γ1 Γ2 : env) k :
  (Γ1 ∪ Γ2) !! k = match (Γ1 : gmap string type) !! k with Some t => Some t | None => (Γ2 : gmap string type) !! k end.
Proof.
  unfold env in *. rewrite lookup_union. destruct (Γ1 !! k), (Γ2 !! k); reflexivity.
Qed.

Lemma SendB_abs Γ Γ1 Γ2 e1 e2 n (ts' : fin n -> type) (i : fin n) P a b :
  env_split Γ Γ1 Γ2 ->
  typed Γ1 e1 (FunT Lin (SumT n ts') UnitT) ->
  typed Γ2 e2 P ->
  ts' i = PairT (FunT Lin b a) P ->
  typed Γ (SendB e1 i e2) (FunT Lin a b).
Proof.
  intros Hs H1 H2 Hi. unfold SendB.
  eapply (LetPair_typed Γ Γ ∅ _ _ (FunT Lin (SumT n ts') UnitT) P).
  - split; [symmetry; apply map_union_empty|].
    intros k t1 t2 _ H. simplify_map_eq.
  - eapply Pair_typed; eauto.
  - eapply Fun_typed with (Γ' := <["x" := FunT Lin (SumT n ts') UnitT]> ∅).
    + split; [reflexivity|]. intros t' H. simplify_map_eq.
    + intros _. apply env_unr_empty.
    + eapply Fun_typed with (Γ' := <["y" := P]> (<["x" := FunT Lin (SumT n ts') UnitT]> ∅)).
      * split; [reflexivity|]. intros t' H. simplify_map_eq.
      * discriminate.
      * apply Fork_typed.
        eapply Fun_typed with (Γ' := <["z" := FunT Lin b a]> (<["y" := P]> (<["x" := FunT Lin (SumT n ts') UnitT]> ∅))).
        { split; [reflexivity|]. intros t' H. simplify_map_eq. }
        { discriminate. }
        eapply App_typed with
          (Γ1 := <["x" := FunT Lin (SumT n ts') UnitT]> ∅)
          (Γ2 := <["z" := FunT Lin b a]> (<["y" := P]> ∅)).
        { split.
          - apply map_eq. intros k. rewrite env_union_lookup.
            destruct (decide (k = "x")); destruct (decide (k = "y")); destruct (decide (k = "z"));
              subst; simplify_map_eq; try done.
          - intros k t1 t2 H3 H4.
            destruct (decide (k = "x")); subst; [simplify_map_eq|unfold env in H3; simplify_map_eq]. }
        { apply Var_typed. exists ∅. split; [reflexivity|apply env_unr_empty]. }
        { eapply (Sum_typed _ n ts' i).
          rewrite Hi.
          eapply Pair_typed with
            (Γ1 := <["z" := FunT Lin b a]> ∅) (Γ2 := <["y" := P]> ∅).
          - split.
            + apply map_eq. intros k. rewrite env_union_lookup.
              destruct (decide (k = "y")); destruct (decide (k = "z"));
                subst; simplify_map_eq; try done.
            + intros k t1 t2 H3 H4.
              destruct (decide (k = "z")); subst; [simplify_map_eq|unfold env in H3; simplify_map_eq].
          - apply Var_typed. exists ∅. split; [reflexivity|apply env_unr_empty].
          - apply Var_typed. exists ∅. split; [reflexivity|apply env_unr_empty]. }
Qed.

Theorem SendB_typed Γ Γ1 Γ2 e1 e2 n ts σs i :
  env_split Γ Γ1 Γ2 ->
  typed Γ1 e1 (toL (SendTB n ts σs)) ->
  typed Γ2 e2 (ts i) ->
  typed Γ (SendB e1 i e2) (toL (σs i)).
Proof.
  intros Hs H1 H2. destruct (toL_fun (σs i)) as (a & b & Ha & Hb).
  rewrite toL_Send in H1. rewrite Ha.
  eapply SendB_abs; [exact Hs|exact H1|exact H2|].
  cbv beta. now rewrite Hb.
Qed.

Theorem RecvB_typed Γ e n ts σs :
  typed Γ e (toL (RecvTB n ts σs)) ->
  typed Γ (RecvB e) (SumT n (λ i, PairT (toL (σs i)) (ts i))).
Proof.
  intros H. rewrite toL_Recv in H. eapply App_typed with (Γ1 := Γ) (Γ2 := ∅).
  - split; [symmetry; apply map_union_empty|].
    intros k t1 t2 _ H3. simplify_map_eq.
  - exact H.
  - apply Unit_typed, env_unr_empty.
Qed.

Theorem CloseB_typed Γ e :
  typed Γ e (toL EndTB) ->
  typed Γ (CloseB e) UnitT.
Proof.
  intros H. rewrite toL_End in H. eapply App_typed with (Γ1 := Γ) (Γ2 := ∅).
  - split; [symmetry; apply map_union_empty|].
    intros k t1 t2 _ H3. simplify_map_eq.
  - exact H.
  - apply Unit_typed, env_unr_empty.
Qed.
