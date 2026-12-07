Require Import Language Sessions.

Definition type_frob (t : type) : type :=
  match t with
  | FunT l t1 t2 => FunT l t1 t2
  | UnitT => UnitT
  | PairT t1 t2 => PairT t1 t2
  | SumT n ts => SumT n ts
  end.

Lemma type_frob_eq t : t = type_frob t.
Proof. destruct t; reflexivity. Qed.

Definition st_frob (σ : session_type) : session_type :=
  match σ with
  | SendTB n ts σs => SendTB n ts σs
  | RecvTB n ts σs => RecvTB n ts σs
  | EndTB => EndTB
  end.

Lemma st_frob_eq σ : σ = st_frob σ.
Proof. destruct σ; reflexivity. Qed.

Lemma toL_Send n ts σs :
  toL (SendTB n ts σs) = FunT Lin (SumT n (λ i, PairT (toL (dual (σs i))) (ts i))) UnitT.
Proof. rewrite (type_frob_eq (toL _)). reflexivity. Qed.

Lemma toL_Recv n ts σs :
  toL (RecvTB n ts σs) = FunT Lin UnitT (SumT n (λ i, PairT (toL (σs i)) (ts i))).
Proof. rewrite (type_frob_eq (toL _)). reflexivity. Qed.

Lemma toL_End : toL EndTB = FunT Lin UnitT UnitT.
Proof. rewrite (type_frob_eq (toL _)). reflexivity. Qed.

Lemma dual_Send n ts σs : dual (SendTB n ts σs) = RecvTB n ts (dual ∘ σs).
Proof. rewrite (st_frob_eq (dual _)). reflexivity. Qed.

Lemma dual_Recv n ts σs : dual (RecvTB n ts σs) = SendTB n ts (dual ∘ σs).
Proof. rewrite (st_frob_eq (dual _)). reflexivity. Qed.

Lemma dual_End : dual EndTB = EndTB.
Proof. rewrite (st_frob_eq (dual _)). reflexivity. Qed.

Lemma dual_dual_equiv σ : dual (dual σ) ≡ σ.
Proof.
  revert σ. cofix IH. intros σ. destruct σ as [n ts σs|n ts σs|].
  - rewrite dual_Send, dual_Recv. constructor.
    + intros i. reflexivity.
    + intros i. apply IH.
  - rewrite dual_Recv, dual_Send. constructor.
    + intros i. reflexivity.
    + intros i. apply IH.
  - rewrite !dual_End. constructor.
Qed.

Lemma dual_dual σ : dual (dual σ) = σ.
Proof. apply session_type_extensionality, dual_dual_equiv. Qed.

Theorem ForkB_typed Γ σ e :
  typed Γ e (FunT Lin (toL (dual σ)) UnitT) ->
  typed Γ (ForkB e) (toL σ).
Proof.
  intros H. unfold ForkB.
  destruct σ as [n ts σs|n ts σs|].
  - rewrite dual_Send, toL_Recv in H. rewrite toL_Send.
    apply Fork_typed. exact H.
  - rewrite dual_Recv, toL_Send in H. rewrite toL_Recv.
    apply Fork_typed.
    match type of H with
    | typed _ _ (FunT _ (FunT _ (SumT _ ?f) _) _) =>
        assert (Heq : f = (λ i, PairT (toL (σs i)) (ts i)))
    end.
    { apply functional_extensionality_dep. intros i.
      unfold compose. rewrite dual_dual. reflexivity. }
    rewrite Heq in H. exact H.
  - rewrite dual_End, toL_End in H. rewrite toL_End.
    apply Fork_typed. exact H.
Qed.

Lemma env_split_empty_r Γ : env_split Γ Γ ∅.
Proof.
  split.
  - apply map_eq. intros k. unfold env in *. rewrite lookup_union, lookup_empty. by destruct (Γ !! k).
  - intros i t1 t2 _ H. unfold env in *. by rewrite lookup_empty in H.
Qed.

Lemma env_unr_empty : env_unr ∅.
Proof. intros x t H. unfold env in *. by rewrite lookup_empty in H. Qed.

Lemma env_var_single x t : env_var (<[x := t]> ∅) x t.
Proof. exists ∅. split; [done|apply env_unr_empty]. Qed.

Ltac env_solve :=
  unfold disj, env in *;
  first
  [ apply map_eq; intros k; rewrite lookup_union;
    destruct (decide (k = "z")) as [->|?]; [simplify_map_eq; done|];
    destruct (decide (k = "y")) as [->|?]; [simplify_map_eq; done|];
    destruct (decide (k = "x")) as [->|?]; [simplify_map_eq; done|];
    simplify_map_eq; done
  | intros k t1 t2 Ha Hb;
    destruct (decide (k = "z")) as [->|?]; [simplify_map_eq|];
    destruct (decide (k = "y")) as [->|?]; [simplify_map_eq|];
    destruct (decide (k = "x")) as [->|?]; simplify_map_eq
  | intros t' H; simplify_map_eq ].

Theorem SendB_typed Γ Γ1 Γ2 e1 e2 n ts σs i :
  env_split Γ Γ1 Γ2 ->
  typed Γ1 e1 (toL (SendTB n ts σs)) ->
  typed Γ2 e2 (ts i) ->
  typed Γ (SendB e1 i e2) (toL (σs i)).
Proof.
  intros Hs H1 H2. unfold SendB.
  rewrite toL_Send in H1.
  set (T1 := FunT Lin (SumT n (λ j, PairT (toL (dual (σs j))) (ts j))) UnitT) in *.
  eapply (LetPair_typed Γ Γ ∅).
  - apply env_split_empty_r.
  - eapply Pair_typed; eauto.
  - eapply (Fun_typed _ (<[ "x" := T1 ]> ∅)).
    { split; [done|]. env_solve. }
    { discriminate. }
    eapply (Fun_typed _ (<[ "y" := ts i ]> (<[ "x" := T1 ]> ∅))).
    { split; [done|]. env_solve. }
    { discriminate. }
    apply ForkB_typed.
    eapply (Fun_typed _ (<[ "z" := toL (dual (σs i)) ]> (<[ "y" := ts i ]> (<[ "x" := T1 ]> ∅)))).
    { split; [done|]. env_solve. }
    { discriminate. }
    eapply (App_typed _ (<[ "x" := T1 ]> ∅)
              (<[ "z" := toL (dual (σs i)) ]> (<[ "y" := ts i ]> ∅))).
    + split; env_solve.
    + apply Var_typed. apply env_var_single.
    + apply (Sum_typed _ n (λ j, PairT (toL (dual (σs j))) (ts j)) i).
      eapply (Pair_typed _ (<[ "z" := toL (dual (σs i)) ]> ∅) (<[ "y" := ts i ]> ∅)).
      * split; env_solve.
      * apply Var_typed. apply env_var_single.
      * apply Var_typed. apply env_var_single.
Qed.

Theorem RecvB_typed Γ e n ts σs :
  typed Γ e (toL (RecvTB n ts σs)) ->
  typed Γ (RecvB e) (SumT n (λ i, PairT (toL (σs i)) (ts i))).
Proof.
  intros H. rewrite toL_Recv in H. unfold RecvB.
  eapply (App_typed _ Γ ∅).
  - apply env_split_empty_r.
  - exact H.
  - apply Unit_typed, env_unr_empty.
Qed.

Theorem CloseB_typed Γ e :
  typed Γ e (toL EndTB) ->
  typed Γ (CloseB e) UnitT.
Proof.
  intros H. rewrite toL_End in H. unfold CloseB.
  eapply (App_typed _ Γ ∅).
  - apply env_split_empty_r.
  - exact H.
  - apply Unit_typed, env_unr_empty.
Qed.

