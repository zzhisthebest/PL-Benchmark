From Stdlib Require Import List.
From Stdlib Require Sets.Ensembles.
Import ListNotations.

Require Import Syntax Notations Helpers Typing Subtyping Bigstep ViewpointAdaptation Reachability.

Definition reachable_locations_from_vals
  (h : heap) (vals : list value) : Ensembles.Ensemble Loc :=
  fun l_target =>
    exists l_root,
      List.In (Iot l_root) vals /\
      reachable h l_root l_target.

From Stdlib Require Import Lia.

(* ---------- qualifier subtyping ---------- *)

Lemma q_subtype_trans : forall a b c, q_subtype a b -> q_subtype b c -> q_subtype a c.
Proof.
  intros a b c H1 H2. inversion H1; subst; inversion H2; subst;
    try (constructor; assumption); try constructor; try congruence.
Qed.

Lemma qts_inv : forall CT T1 T2, qualified_type_subtype CT T1 T2 ->
  q_subtype (sqtype T1) (sqtype T2) /\ base_subtype CT (sctype T1) (sctype T2).
Proof.
  intros CT T1 T2 H. induction H.
  - split; assumption.
  - destruct IHqualified_type_subtype1, IHqualified_type_subtype2.
    split; [eapply q_subtype_trans; eauto | eapply base_trans; eauto].
  - split; [constructor; assumption | constructor; assumption].
Qed.

Ltac qinv := repeat match goal with
  | H : q_subtype ?a ?b |- _ =>
      (is_constructor a + is_constructor b) ; inversion H; subst; clear H
  end.

(* ---------- fields ---------- *)

Lemma CF_det : forall CT C f1, CollectFields CT C f1 ->
  forall f2, CollectFields CT C f2 -> f1 = f2.
Proof.
  intros CT C f1 H. induction H; intros f2 H2; inversion H2; subst; try reflexivity;
    try congruence;
    match goal with
    | H1 : find_class ?CT ?C = Some _, H2 : find_class ?CT ?C = Some _ |- _ =>
        rewrite H1 in H2; inversion H2; subst; try congruence
    end.
  rewrite Hsuper in Hsuper0. inversion Hsuper0; subst.
  f_equal. apply IHCollectFields. assumption.
Qed.

Lemma FL_det : forall CT C f d1 d2, FieldLookup CT C f d1 -> FieldLookup CT C f d2 -> d1 = d2.
Proof.
  intros CT C f d1 d2 H1 H2. inversion H1; inversion H2; subst.
  pose proof (CF_det _ _ _ Hcf _ Hcf0). subst. unfold gget in *. congruence.
Qed.

Lemma sf_assign_det : forall CT C f a1 a2,
  sf_assignability_rel CT C f a1 -> sf_assignability_rel CT C f a2 -> a1 = a2.
Proof.
  intros CT C f a1 a2 [d1 [H1 E1]] [d2 [H2 E2]].
  pose proof (FL_det _ _ _ _ _ H1 H2). subst. reflexivity.
Qed.

Lemma parent_lookup_inv : forall CT C D, parent_lookup CT C = Some D ->
  exists def, find_class CT C = Some def /\ super (signature def) = Some D.
Proof.
  intros CT C D H. unfold parent_lookup in H. destruct (find_class CT C) eqn:E; [|discriminate].
  eauto.
Qed.

Lemma FL_sub : forall CT C D, base_subtype CT C D ->
  forall f fd, FieldLookup CT D f fd -> FieldLookup CT C f fd.
Proof.
  intros CT C D H. induction H; intros f fd HF; auto.
  apply parent_lookup_inv in Hparent. destruct Hparent as [def [Hf Hs]].
  inversion HF; subst.
  econstructor.
  - eapply CF_Inherit; eauto.
  - unfold gget in *. rewrite nth_error_app1; auto.
    apply nth_error_Some. congruence.
Qed.

(* ---------- classes ---------- *)

Lemma find_class_dom : forall CT C def, find_class CT C = Some def -> C < dom CT.
Proof.
  intros. unfold find_class, gget in H. apply nth_error_Some. congruence.
Qed.

Lemma wf_class_of : forall CT C def, wf_class_table CT -> find_class CT C = Some def ->
  wf_class CT def /\ cname (signature def) = C.
Proof.
  intros CT C def [HF [_ [_ Hidx]]] Hf. split.
  - rewrite Forall_forall in HF. apply HF. unfold find_class, gget in Hf.
    eapply nth_error_In; eauto.
  - eapply Hidx; eauto.
Qed.

Lemma bound_inherit : forall CT C D, wf_class_table CT -> base_subtype CT C D ->
  (bound CT D = Some Mut_c -> bound CT C = Some Mut_c) /\
  (bound CT D = Some Imm_c -> bound CT C = Some Imm_c).
Proof.
  intros CT C D Hwf H. revert Hwf. induction H; intros Hwf.
  - split; intros; auto.
  - destruct (IHbase_subtype1 Hwf), (IHbase_subtype2 Hwf). split; intros; auto.
  - apply parent_lookup_inv in Hparent. destruct Hparent as [def [Hf Hs]].
    destruct (wf_class_of _ _ _ Hwf Hf) as [Hw Hn].
    inversion Hw; subst.
    + congruence.
    + rewrite Hs in Hsuper. inversion Hsuper; subst.
      destruct H as [_ [_ [_ Hb]]].
      unfold bound at 2 4. rewrite Hf.
      split; intro HB; rewrite HB in Hb; destruct Hb as [fs [_ [[Hq|Hq] _]]].
      all: subst qC; subst sig; simpl in *; congruence.
Qed.
(* ---------- methods ---------- *)

Lemma gget_method_inv : forall ms m d, gget_method ms m = Some d ->
  List.In d ms /\ mname (msignature d) = m.
Proof.
  intros ms m d H. unfold gget_method in H. apply find_some in H. destruct H as [Hin He].
  split; auto. unfold eq_method_name in He. apply PeanoNat.Nat.eqb_eq. exact He.
Qed.

Lemma find_method_det : forall CT C m d1, FindMethodWithName CT C m d1 ->
  forall d2, FindMethodWithName CT C m d2 -> d1 = d2.
Proof.
  intros CT C m d1 H. induction H; intros d2 H2; inversion H2; subst;
    match goal with
    | H1 : find_class ?CT ?C = Some _, H2 : find_class ?CT ?C = Some _ |- _ =>
        rewrite H1 in H2; inversion H2; subst
    end; try congruence.
  rewrite Hsuper in Hsuper0. inversion Hsuper0; subst. auto.
Qed.

Lemma find_method_exists_sub : forall CT C D, base_subtype CT C D ->
  forall m d, FindMethodWithName CT D m d -> exists d', FindMethodWithName CT C m d'.
Proof.
  intros CT C D H. induction H; intros m d Hd.
  - eauto.
  - destruct (IHbase_subtype2 _ _ Hd) as [d1 H1]. eauto.
  - apply parent_lookup_inv in Hparent. destruct Hparent as [def [Hf Hs]].
    destruct (gget_method (methods (body def)) m) eqn:E.
    + exists m0. eapply FOM_Here; eauto.
    + exists d. eapply FOM_Super; eauto.
Qed.

Lemma find_method_class : forall CT C m d, FindMethodWithName CT C m d -> C < dom CT.
Proof. intros. inversion H; subst; eapply find_class_dom; eauto. Qed.

Lemma find_method_in : forall CT C m d, FindMethodWithName CT C m d ->
  exists C' def, find_class CT C' = Some def /\ List.In d (methods (body def)) /\
    mname (msignature d) = m /\ base_subtype CT C C'.
Proof.
  intros CT C m d H. induction H.
  - subst. apply gget_method_inv in Hget_method. destruct Hget_method.
    exists C, def. repeat split; auto. constructor. eapply find_class_dom; eauto.
  - destruct IHFindMethodWithName as [C' [def' [H1 [H2 [H3 H4]]]]].
    exists C', def'. repeat split; auto.
    eapply base_trans; [|exact H4].
    eapply base_extends.
    + eapply find_class_dom; eauto.
    + eapply find_method_class; eauto.
    + unfold parent_lookup; rewrite Hfind; auto.
Qed.

Lemma wf_method_of : forall CT C def d, wf_class_table CT -> find_class CT C = Some def ->
  List.In d (methods (body def)) -> wf_method CT C d.
Proof.
  intros CT C def d Hwf Hf Hin.
  destruct (wf_class_of _ _ _ Hwf Hf) as [Hw Hn].
  inversion Hw; subst.
  - rewrite Hno_methods in Hin. destruct Hin.
  - destruct H as [_ [Hm _]]. rewrite Forall_forall in Hm. apply Hm. exact Hin.
Qed.

Definition nonmut (q0 : q) : Prop := is_nonmutable_qualifier q0.

Lemma wf_method_nonmut : forall CT C d, wf_method CT C d ->
  readonly_state_method_scope (mscope (msignature d)) ->
  nonmut (sqtype (mreceiver (msignature d))) /\
  Forall (fun T => nonmut (sqtype T)) (mparams (msignature d)).
Proof.
  intros CT C d Hw Hr. destruct Hw as [_ [sG [rt [_ [_ [_ [_ [_ [_ H]]]]]]]]].
  destruct (H Hr) as [H1 H2]. split; auto.
Qed.

Definition qrel (P P' : q) (bc : option q_c) : Prop :=
  P' = RO \/ P' = P \/ (P = RDM /\ P' = Imm /\ bc = Some Imm_c).

Definition retrel (R' R : q) (bc : option q_c) : Prop :=
  R' = R \/ q_subtype R' R \/
  (R = RDM /\ ((q_subtype R' Mut /\ bc = Some Mut_c) \/ (q_subtype R' Imm /\ bc = Some Imm_c))).

Definition bsub CT C D : Prop := C = D \/ base_subtype CT C D.

Definition MRel CT C (d' d : method_def) : Prop :=
  mscope (msignature d') = mscope (msignature d) /\
  qrel (sqtype (mreceiver (msignature d))) (sqtype (mreceiver (msignature d'))) (bound CT C) /\
  Forall2 (fun P P' => bsub CT (sctype P) (sctype P') /\ qrel (sqtype P) (sqtype P') (bound CT C))
    (mparams (msignature d)) (mparams (msignature d')) /\
  bsub CT (sctype (mret (msignature d'))) (sctype (mret (msignature d))) /\
  retrel (sqtype (mret (msignature d'))) (sqtype (mret (msignature d))) (bound CT C).

Lemma Forall2_refl : forall {A} (R : A -> A -> Prop) l, (forall x, R x x) -> Forall2 R l l.
Proof. intros A R l H. induction l; constructor; auto. Qed.

Lemma Forall2_compose : forall {A B C} (R1 : A -> B -> Prop) (R2 : B -> C -> Prop)
  (R : A -> C -> Prop) xs ys zs,
  Forall2 R1 xs ys -> Forall2 R2 ys zs -> (forall x y z, R1 x y -> R2 y z -> R x z) ->
  Forall2 R xs zs.
Proof.
  intros A B C R1 R2 R xs ys zs H1. revert zs. induction H1; intros zs H2 HR; inversion H2; subst;
    constructor; eauto.
Qed.

Lemma Forall2_Forall_r : forall {A B} (R : A -> B -> Prop) (P : B -> Prop) xs ys,
  Forall2 R xs ys -> Forall P ys -> Forall2 (fun x y => R x y /\ P y) xs ys.
Proof.
  intros A B R P xs ys H1 H2. induction H1; inversion H2; subst; constructor; auto.
Qed.

Lemma Forall2_impl' : forall {A B} (R R' : A -> B -> Prop) xs ys,
  Forall2 R xs ys -> (forall x y, R x y -> R' x y) -> Forall2 R' xs ys.
Proof. intros. induction H; constructor; auto. Qed.

Lemma Forall2_nth : forall {A B} (R : A -> B -> Prop) xs ys,
  Forall2 R xs ys -> forall i x y, nth_error xs i = Some x -> nth_error ys i = Some y -> R x y.
Proof.
  intros A B R xs ys H. induction H; intros i a b H1 H2.
  - destruct i; discriminate.
  - destruct i; simpl in *.
    + inversion H1; inversion H2; subst; auto.
    + eauto.
Qed.

Lemma qrel_step : forall P P' qc, nonmut P -> nonmut P' ->
  q_subtype (vpa_mutability_qq_abstract_state (qc2q qc) P) P' -> qrel P P' (Some qc).
Proof.
  intros P P' qc HP HP' Hs. unfold nonmut, is_nonmutable_qualifier, qrel in *.
  destruct HP as [-> | [-> | [-> | ->]]]; destruct qc; simpl in Hs;
    inversion Hs; subst; auto; try congruence;
    destruct HP' as [E | [E | [E | E]]]; discriminate.
Qed.

Lemma retrel_step : forall R' R qc,
  q_subtype R' (vpa_mutability_qq_abstract_state (qc2q qc) R) -> retrel R' R (Some qc).
Proof.
  intros R' R qc Hs. unfold retrel.
  destruct R; destruct qc; simpl in Hs; auto 6.
Qed.

Lemma qrel_trans : forall P PE P' bE bC,
  qrel P PE bE -> qrel PE P' bC -> (bE = Some Imm_c -> bC = Some Imm_c) -> qrel P P' bC.
Proof.
  unfold qrel. intros P PE P' bE bC H1 H2 Hb.
  destruct H2 as [H2 | [H2 | [H2a [H2b H2c]]]]; subst; auto.
  - destruct H1 as [H1 | [H1 | [H1a [H1b H1c]]]]; subst; auto 6.
  - destruct H1 as [H1 | [H1 | [H1a [H1b H1c]]]]; subst; try discriminate; auto 6.
Qed.

Lemma retrel_trans : forall R RE R' bE bC,
  retrel RE R bE -> retrel R' RE bC ->
  (bE = Some Imm_c -> bC = Some Imm_c) -> (bE = Some Mut_c -> bC = Some Mut_c) ->
  retrel R' R bC.
Proof.
  unfold retrel. intros R RE R' bE bC H1 H2 Hb1 Hb2.
  destruct H2 as [H2 | [H2 | [H2a H2b]]].
  - subst. destruct H1 as [H1 | [H1 | [H1a [[H1b H1c]|[H1b H1c]]]]]; auto 7.
  - destruct H1 as [H1 | [H1 | [H1a [[H1b H1c]|[H1b H1c]]]]].
    + subst; auto.
    + right; left. eapply q_subtype_trans; eauto.
    + right; right. split; auto. left. split; [eapply q_subtype_trans; eauto | auto].
    + right; right. split; auto. right. split; [eapply q_subtype_trans; eauto | auto].
  - subst RE. destruct H1 as [H1 | [H1 | [H1a [[H1b H1c]|[H1b H1c]]]]].
    + subst; auto.
    + inversion H1; subst.
      * auto.
      * right; left. destruct H2b as [[Hx _]|[Hx _]];
          (eapply q_subtype_trans; [exact Hx| constructor]).
    + inversion H1b.
    + inversion H1b.
Qed.

Lemma bsub_trans : forall CT A B C, bsub CT A B -> bsub CT B C -> bsub CT A C.
Proof.
  unfold bsub. intros CT A B C [H1|H1] [H2|H2]; subst; auto.
  right. eapply base_trans; eauto.
Qed.

Lemma base_bsub : forall CT A B C, base_subtype CT A B -> bsub CT B C -> base_subtype CT A C.
Proof.
  unfold bsub. intros CT A B C H1 [H2|H2]; subst; auto. eapply base_trans; eauto.
Qed.

Lemma MRel_lemma : forall CT C D, wf_class_table CT -> base_subtype CT C D ->
  forall m d d', FindMethodWithName CT D m d -> FindMethodWithName CT C m d' ->
  readonly_state_method_scope (mscope (msignature d)) -> MRel CT C d' d.
Proof.
  intros CT C D Hwf H. revert Hwf. induction H as [CT C Hdom | CT C D E0 Hsub1 IHbase_subtype1 Hsub2 IHbase_subtype2 | CT C D Hdom_C Hdom_D Hparent]; intros Hwf m d d' Hd Hd' Hro.
  - pose proof (find_method_det _ _ _ _ Hd _ Hd'). subst.
    unfold MRel, qrel, retrel, bsub. repeat split; auto.
    apply Forall2_refl. intros. split; auto.
  - destruct (find_method_exists_sub _ _ _ Hsub2 _ _ Hd) as [dD HdD].
    pose proof (IHbase_subtype2 Hwf _ _ _ Hd HdD Hro) as R2.
    assert (Hro' : readonly_state_method_scope (mscope (msignature dD))).
    { destruct R2 as [E _]. rewrite E. auto. }
    pose proof (IHbase_subtype1 Hwf _ _ _ HdD Hd' Hro') as R1.
    destruct (bound_inherit _ _ _ Hwf Hsub1) as [Bm Bi].
    destruct R1 as [A1 [B1 [C1 [D1 E1]]]]. destruct R2 as [A2 [B2 [C2 [D2 E2]]]].
    split; [congruence|]. split; [eapply qrel_trans; eauto|].
    split; [|split; [eapply bsub_trans; eauto | eapply retrel_trans; eauto]].
    eapply Forall2_compose; [exact C2 | exact C1 |].
    intros x y z [Hx1 Hx2] [Hy1 Hy2]. split; [eapply bsub_trans; eauto | eapply qrel_trans; eauto].
  - apply parent_lookup_inv in Hparent. destruct Hparent as [def [Hf Hs]].
    inversion Hd'; subst.
    + rewrite Hf in Hfind. inversion Hfind; subst. clear Hfind.
      destruct (gget_method_inv _ _ _ Hget_method) as [Hin Hname].
      pose proof (wf_method_of _ _ _ _ Hwf Hf Hin) as Hwm.
      destruct (find_method_in _ _ _ _ Hd) as [C2 [def2 [Hf2 [Hin2 [Hn2 _]]]]].
      pose proof (wf_method_of _ _ _ _ Hwf Hf2 Hin2) as Hwm2.
      pose proof Hwm as Hwm0.
      destruct Hwm0 as [_ [sG [rt [_ [_ [_ [_ [Hov _]]]]]]]].
      assert (Hb : bound CT C = Some (class_qualifier (signature def0))).
      { unfold bound. rewrite Hf. reflexivity. }
      specialize (Hov def0 D d _ Hf Hs Hb). rewrite Hname in Hov. specialize (Hov Hd).
      destruct Hov as [_ [Hsc [Hret [Hpar Hrcv]]]].
      assert (Hro' : readonly_state_method_scope (mscope (msignature d'))) by (rewrite Hsc; auto).
      destruct (wf_method_nonmut _ _ _ Hwm Hro') as [N1 N2].
      destruct (wf_method_nonmut _ _ _ Hwm2 Hro) as [N3 N4].
      unfold MRel. rewrite Hb. split; [auto|]. split.
      { apply qrel_step; auto. }
      split.
      { pose proof (Forall2_Forall_r _ _ _ _ Hpar N2) as Hp1.
        clear Hpar. revert N4 Hp1. generalize (mparams (msignature d)), (mparams (msignature d')).
        intros l1 l2 N4 Hp1. induction Hp1; inversion N4; subst; constructor; auto.
        destruct H as [Hq Hn]. apply qts_inv in Hq. destruct Hq as [Hq1 Hq2]. simpl in *.
        split; [right; auto | apply qrel_step; auto]. }
      apply qts_inv in Hret. destruct Hret as [Hr1 Hr2]. simpl in *.
      split; [right; auto | apply retrel_step; auto].
    + rewrite Hf in Hfind. inversion Hfind; subst. rewrite Hs in Hsuper. inversion Hsuper; subst.
      pose proof (find_method_det _ _ _ _ Hd _ Hparent_fmn). subst.
      unfold MRel, qrel, retrel, bsub. repeat split; auto.
      apply Forall2_refl. intros. split; auto.
Qed.
(* ---------- invariants ---------- *)

Definition QOK (α : nat -> option nat) (n : nat) (c : option nat) (v : value) (q0 : q) : Prop :=
  match v with
  | Null_a => True
  | Iot l =>
    match q0 with
    | Mut => α l = Some n
    | Imm => α l = None
    | RDM => α l = c
    | Bot => False
    | _ => True
    end
  end.

Definition ClsOK CT (h : heap) (v : value) (C : class_name) : Prop :=
  match v with
  | Null_a => True
  | Iot l => exists o, runtime_getObj h l = Some o /\ base_subtype CT (rctype (rt_type o)) C
  end.

Definition VarOK CT h α n c v T : Prop :=
  ClsOK CT h v (sctype T) /\ QOK α n c v (sqtype T).

Definition FrameOK CT h α n c (sΓ : s_env) (rΓ : r_env) : Prop :=
  length sΓ = length (vars rΓ) /\
  forall i T v, nth_error sΓ i = Some T -> nth_error (vars rΓ) i = Some v -> VarOK CT h α n c v T.

Definition FieldRuleL (α : nat -> option nat) (λ0 : option nat) (m : q_f) (v : value) : Prop :=
  match v with
  | Null_a => True
  | Iot l' =>
    match m with
    | Mut_f => λ0 = None \/ α l' = λ0
    | RDM_f => α l' = λ0
    | Imm_f => α l' = None
    | RO_f => True
    end
  end.

Definition HeapOK CT (h : heap) α : Prop :=
  forall l o, runtime_getObj h l = Some o ->
    (forall k, α l = Some k ->
       bound CT (rctype (rt_type o)) = Some Mut_c \/ bound CT (rctype (rt_type o)) = Some RDM_c) /\
    (forall f fdef v, FieldLookup CT (rctype (rt_type o)) f fdef ->
       nth_error (fields_map o) f = Some v ->
       ClsOK CT h v (f_base_type (ftype fdef)) /\ FieldRuleL α (α l) (mutability (ftype fdef)) v).

Definition Protect CT mt C f : Prop :=
  mt = TransitiveState \/ sf_assignability_rel CT C f Final \/ sf_assignability_rel CT C f RDA.

Definition HExt (h h' : heap) : Prop :=
  forall l o, runtime_getObj h l = Some o -> exists o', runtime_getObj h' l = Some o' /\ rt_type o' = rt_type o.

Definition HeapRel CT mt (α : nat -> option nat) (h h' : heap) : Prop :=
  length h <= length h' /\
  forall l o, runtime_getObj h l = Some o -> exists o', runtime_getObj h' l = Some o' /\
    rt_type o' = rt_type o /\
    (α l = None -> forall f, Protect CT mt (rctype (rt_type o)) f ->
       nth_error (fields_map o) f = nth_error (fields_map o') f).

Definition Agree (h : heap) (α α' : nat -> option nat) : Prop :=
  forall l, l < length h -> α' l = α l.

Lemma HeapRel_HExt : forall CT mt α h h', HeapRel CT mt α h h' -> HExt h h'.
Proof.
  intros CT mt α h h' [_ H] l o Ho. destruct (H _ _ Ho) as [o' [A [B _]]]. eauto.
Qed.

Lemma getObj_dom : forall h l o, runtime_getObj h l = Some o -> l < length h.
Proof. intros. unfold runtime_getObj in H. apply nth_error_Some. congruence. Qed.

Lemma ClsOK_mono : forall CT h h' v C, ClsOK CT h v C -> HExt h h' -> ClsOK CT h' v C.
Proof.
  intros CT h h' v C H He. destruct v; simpl in *; auto.
  destruct H as [o [Ho Hb]]. destruct (He _ _ Ho) as [o' [Ho' Ht]]. exists o'. rewrite Ht. auto.
Qed.

Lemma QOK_mono : forall CT h α α' n c v q0 C, QOK α n c v q0 -> ClsOK CT h v C ->
  Agree h α α' -> QOK α' n c v q0.
Proof.
  intros CT h α α' n c v q0 C H Hc Ha. destruct v; simpl in *; auto.
  destruct Hc as [o [Ho _]]. apply getObj_dom in Ho. rewrite (Ha _ Ho). auto.
Qed.

Lemma VarOK_mono : forall CT h h' α α' n c v T, VarOK CT h α n c v T -> HExt h h' ->
  Agree h α α' -> VarOK CT h' α' n c v T.
Proof.
  intros CT h h' α α' n c v T [H1 H2] He Ha. split.
  - eapply ClsOK_mono; eauto.
  - eapply QOK_mono; eauto.
Qed.

Lemma FrameOK_mono : forall CT h h' α α' n c sΓ rΓ, FrameOK CT h α n c sΓ rΓ -> HExt h h' ->
  Agree h α α' -> FrameOK CT h' α' n c sΓ rΓ.
Proof.
  intros CT h h' α α' n c sΓ rΓ [H1 H2] He Ha. split; auto.
  intros. eapply VarOK_mono; eauto.
Qed.

Lemma FieldRuleL_mono : forall CT h α α' λ0 m v C, FieldRuleL α λ0 m v -> ClsOK CT h v C ->
  Agree h α α' -> FieldRuleL α' λ0 m v.
Proof.
  intros CT h α α' λ0 m v C H Hc Ha. destruct v; simpl in *; auto.
  destruct Hc as [o [Ho _]]. apply getObj_dom in Ho. rewrite (Ha _ Ho). auto.
Qed.

Lemma QOK_sub : forall α n c v q1 q2, QOK α n c v q1 -> q_subtype q1 q2 -> QOK α n c v q2.
Proof.
  intros α n c v q1 q2 H Hs. destruct v; simpl in *; auto.
  inversion Hs; subst; auto. contradiction.
Qed.

Lemma ClsOK_sub : forall CT h v C D, ClsOK CT h v C -> base_subtype CT C D -> ClsOK CT h v D.
Proof.
  intros CT h v C D H Hs. destruct v; simpl in *; auto.
  destruct H as [o [Ho Hb]]. exists o. split; auto. eapply base_trans; eauto.
Qed.

Lemma ClsOK_bsub : forall CT h v C D, ClsOK CT h v C -> bsub CT C D -> ClsOK CT h v D.
Proof.
  intros CT h v C D H [E|Hs]; subst; auto. eapply ClsOK_sub; eauto.
Qed.

Lemma VarOK_sub : forall CT h α n c v T1 T2, VarOK CT h α n c v T1 ->
  qualified_type_subtype CT T1 T2 -> VarOK CT h α n c v T2.
Proof.
  intros CT h α n c v T1 T2 [H1 H2] Hs. apply qts_inv in Hs. destruct Hs.
  split; [eapply ClsOK_sub | eapply QOK_sub]; eauto.
Qed.

(* ---------- qualifier case analyses ---------- *)

Lemma qok_read : forall α n c lx v qx m,
  QOK α n c (Iot lx) qx -> FieldRuleL α (α lx) m v ->
  QOK α n c v (vpa_mutability_stype_fld_readonly_state qx m).
Proof.
  intros α n c lx v qx m H1 H2. destruct v; simpl in *; auto.
  destruct qx; destruct m; simpl in *; auto; try contradiction;
    try (destruct H2 as [H2|H2]); congruence.
Qed.

Lemma qok_write : forall α n c lx v qx qy m,
  QOK α n c (Iot lx) qx -> QOK α n c v qy ->
  q_subtype qy (vpa_mutability_stype_fld_readonly_state qx m) ->
  FieldRuleL α (α lx) m v.
Proof.
  intros α n c lx v qx qy m H1 H2 Hs. destruct v; simpl in *; auto.
  destruct qx; destruct m; simpl in *; try contradiction; auto;
    inversion Hs; subst; simpl in *; try contradiction; try congruence; auto;
    right; congruence.
Qed.

Definition newlabel (n : nat) (c : option nat) (qc : q_c) : option nat :=
  match qc with Mut_c => Some n | RDM_c => c | Imm_c => None end.

Lemma qok_newfield : forall α n c v qc cq qp qa m,
  (c = None \/ c = Some n) ->
  vpa_mutability_bound (qc2q qc) cq = qc2q qc ->
  q_subtype qa (vpa_mutability_qq_abstract_state (qc2q qc) qp) ->
  q_subtype (vpa_mutability_qq_abstract_state (qc2q cq) qp) (vpa_mutability_constructor_fld cq m) ->
  QOK α n c v qa ->
  FieldRuleL α (newlabel n c qc) m v.
Proof.
  intros α n c v qc cq qp qa m Hc Hb H1 H2 H3. destruct v; simpl in *; auto.
  destruct qc; destruct cq; simpl in Hb; try discriminate;
    destruct m; simpl in *; auto;
    destruct qp; simpl in *; inversion H2; subst; inversion H1; subst; simpl in *;
    try contradiction; auto; try congruence;
    destruct Hc; subst; auto.
Qed.

Lemma qok_newvar : forall α n c l qc qx,
  α l = newlabel n c qc -> q_subtype (qc2q qc) qx -> QOK α n c (Iot l) qx.
Proof.
  intros α n c l qc qx Hl Hs. simpl. destruct qc; simpl in *; inversion Hs; subst; auto.
Qed.

Lemma newlabel_bound : forall n c qc cq k,
  newlabel n c qc = Some k -> vpa_mutability_bound (qc2q qc) cq = qc2q qc ->
  cq = Mut_c \/ cq = RDM_c.
Proof.
  intros n c qc cq k H1 H2. destruct qc; destruct cq; simpl in *; try discriminate; auto.
Qed.

Lemma qok_param : forall α n c nc ly v qy qa P P' bc,
  QOK α n c (Iot ly) qy -> QOK α n c v qa ->
  q_subtype qa (vpa_mutability_qq_readonly_state qy P) ->
  qrel P P' bc -> (bc = Some Imm_c -> α ly = None) -> nonmut P' ->
  QOK α nc (α ly) v P'.
Proof.
  intros α n c nc ly v qy qa P P' bc H1 H2 Hs Hr Hb Hn.
  destruct v; simpl in *; auto.
  unfold qrel, nonmut, is_nonmutable_qualifier in *.
  destruct Hn as [-> | [-> | [-> | ->]]]; auto;
    destruct Hr as [Hr | [Hr | [Hr1 [Hr2 Hr3]]]]; try discriminate; subst; auto;
    try (pose proof (Hb eq_refl));
    destruct qy; simpl in *; try contradiction;
    inversion Hs; subst; simpl in *; try contradiction; try congruence.
Qed.

Lemma qok_rcv : forall α n c nc ly qy Pr Pr' bc,
  QOK α n c (Iot ly) qy ->
  (q_subtype qy (vpa_mutability_qq_readonly_state qy Pr) \/ (qy = RO /\ Pr = RDM)) ->
  qrel Pr Pr' bc -> (bc = Some Imm_c -> α ly = None) -> nonmut Pr' ->
  QOK α nc (α ly) (Iot ly) Pr'.
Proof.
  intros α n c nc ly qy Pr Pr' bc H1 Hs Hr Hb Hn. simpl in *.
  unfold qrel, nonmut, is_nonmutable_qualifier in *.
  destruct Hn as [-> | [-> | [-> | ->]]]; auto;
    destruct Hr as [Hr | [Hr | [Hr1 [Hr2 Hr3]]]]; try discriminate; subst; auto.
  destruct Hs as [Hs | [_ Hs]]; [|discriminate].
  destruct qy; simpl in *; try contradiction; inversion Hs; subst; auto.
Qed.

Lemma qok_ret : forall β α n c ly lv qy qr R' R qx bc,
  QOK α n c (Iot ly) qy ->
  (match qr with Mut | RDM => β lv = α ly | Imm => β lv = None | Bot => False | _ => True end) ->
  q_subtype qr R' -> retrel R' R bc -> (bc = Some Imm_c -> α ly = None) ->
  q_subtype (vpa_mutability_qq_readonly_state qy R) qx ->
  QOK β n c (Iot lv) qx.
Proof.
  intros β α n c ly lv qy qr R' R qx bc H1 Hv H2 Hr Hb Hx. simpl in *.
  destruct qy; simpl in H1; try contradiction;
  destruct R; simpl in Hx; inversion Hx; subst; auto;
  unfold retrel in Hr;
  destruct Hr as [Hr | [Hr | [Hr1 [[Hr2 Hr3] | [Hr2 Hr3]]]]]; subst; try discriminate;
  try (pose proof (Hb eq_refl));
  repeat match goal with
  | H : q_subtype ?a ?b |- _ => (is_constructor a + is_constructor b); inversion H; subst; clear H
  end; simpl in *; try contradiction; try congruence.
Qed.
(* ---------- list / heap utilities ---------- *)

Lemma update_length : forall {X} i (x : X) l, length (update i x l) = length l.
Proof. intros X i x l. revert i. induction l; intros i; destruct i; simpl; auto. Qed.

Lemma update_nth_same : forall {X} i (x : X) l, i < length l -> nth_error (update i x l) i = Some x.
Proof.
  intros X i x l. revert i. induction l; intros i H; simpl in *; [lia|].
  destruct i; simpl; auto. apply IHl. lia.
Qed.

Lemma update_nth_other : forall {X} i j (x : X) l, i <> j -> nth_error (update i x l) j = nth_error l j.
Proof.
  intros X i j x l. revert i j. induction l; intros i j H; destruct i; destruct j; simpl; auto.
  congruence.
Qed.

Lemma update_nth_inv : forall {X} i j (x y : X) l, nth_error (update i x l) j = Some y ->
  (i = j /\ y = x) \/ (i <> j /\ nth_error l j = Some y).
Proof.
  intros X i j x y l H. destruct (PeanoNat.Nat.eq_dec i j).
  - subst. left. split; auto.
    assert (j < length l).
    { rewrite <- (update_length j x l). apply nth_error_Some. congruence. }
    rewrite update_nth_same in H; auto. congruence.
  - right. split; auto. rewrite update_nth_other in H; auto.
Qed.

Lemma mapM_Forall2 : forall {A B C} (f : A -> option B) (g : A -> option C) (R : B -> C -> Prop) xs ys zs,
  mapM f xs = Some ys -> mapM g xs = Some zs ->
  (forall x y z, f x = Some y -> g x = Some z -> R y z) -> Forall2 R ys zs.
Proof.
  intros A B C f g R xs. induction xs; intros ys zs H1 H2 H; simpl in *.
  - inversion H1; inversion H2; constructor.
  - destruct (f a) eqn:E1; [|discriminate]. destruct (mapM f xs) eqn:E2; [|discriminate].
    destruct (g a) eqn:E3; [|discriminate]. destruct (mapM g xs) eqn:E4; [|discriminate].
    inversion H1; inversion H2; subst. constructor; eauto.
Qed.

Lemma Forall2_map_r : forall {A B C} (R : A -> B -> Prop) (g : C -> B) xs ys,
  Forall2 R xs (map g ys) -> Forall2 (fun x y => R x (g y)) xs ys.
Proof.
  intros A B C R g xs ys. revert xs. induction ys; intros xs H; simpl in *; inversion H; subst;
    constructor; auto.
Qed.

Lemma FrameOK_update : forall CT h α n c sΓ rΓ x Tx v,
  FrameOK CT h α n c sΓ rΓ -> nth_error sΓ x = Some Tx -> VarOK CT h α n c v Tx ->
  FrameOK CT h α n c sΓ (set_vars rΓ (update x v (vars rΓ))).
Proof.
  intros CT h α n c sΓ rΓ x Tx v [HL HF] Hx Hv. split.
  - simpl. rewrite update_length. auto.
  - intros i T w Hi Hw. simpl in Hw. apply update_nth_inv in Hw.
    destruct Hw as [[E1 E2] | [E1 E2]]; subst.
    + rewrite Hx in Hi. inversion Hi; subst. auto.
    + eapply HF; eauto.
Qed.

Lemma FrameOK_vals : forall CT h α n c sΓ rΓ zs vals argtypes,
  FrameOK CT h α n c sΓ rΓ -> runtime_lookup_list rΓ zs = Some vals ->
  static_getType_list sΓ zs = Some argtypes ->
  Forall2 (fun v A => VarOK CT h α n c v A) vals argtypes.
Proof.
  intros CT h α n c sΓ rΓ zs vals argtypes [_ HF] H1 H2.
  eapply mapM_Forall2; [exact H1 | exact H2 |]. intros. eapply HF; eauto.
Qed.

Lemma HeapRel_refl : forall CT mt α h, HeapRel CT mt α h h.
Proof. intros. split; auto. intros. exists o. auto. Qed.

Lemma Agree_refl : forall h α, Agree h α α.
Proof. unfold Agree. auto. Qed.

Lemma ro_not_abs : forall mt, readonly_state_method_scope mt -> mt <> AbstractState /\ mt <> ConcreteState.
Proof. intros mt [H|H]; subst; split; discriminate. Qed.

(* ---------- statement cases ---------- *)

Lemma case_local : forall CT h rΓ T x sΓ mt sΓ' α n c,
  stmt_typing CT sΓ mt (SLocal T x) sΓ' -> FrameOK CT h α n c sΓ rΓ ->
  FrameOK CT h α n c sΓ' (set_vars rΓ (vars rΓ ++ [Null_a])).
Proof.
  intros CT h rΓ T x sΓ mt sΓ' α n c Hty [HL HF]. inversion Hty; subst. split.
  - simpl. rewrite !length_app. simpl. lia.
  - intros i T' v Hi Hv. simpl in Hv.
    destruct (PeanoNat.Nat.lt_ge_cases i (length (vars rΓ))).
    + rewrite nth_error_app1 in Hv; auto. rewrite nth_error_app1 in Hi; [lia|eapply HF; eauto].
    + rewrite nth_error_app2 in Hv; auto. destruct (i - length (vars rΓ)) as [|k]; simpl in Hv.
      * inversion Hv; subst. split; simpl; auto.
      * destruct k; discriminate.
Qed.

Lemma case_assign : forall CT rΓ h x e v1 v2 sΓ mt sΓ' α n c,
  runtime_getVal rΓ x = Some v1 -> eval_expr CT rΓ h e v2 OK rΓ h ->
  readonly_state_method_scope mt -> stmt_typing CT sΓ mt (SVarAss x e) sΓ' ->
  HeapOK CT h α -> FrameOK CT h α n c sΓ rΓ ->
  sΓ' = sΓ /\ FrameOK CT h α n c sΓ (set_vars rΓ (update x v2 (vars rΓ))).
Proof.
  intros CT rΓ h x e v1 v2 sΓ mt sΓ' α n c Hx He Hro Hty HH HF.
  inversion Hty; subst. split; auto.
  eapply FrameOK_update; eauto. eapply VarOK_sub; [|exact Hsub].
  inversion Htype_e; subst.
  - inversion He; subst. split; simpl; auto.
  - inversion He; subst. destruct HF as [_ HF]. eapply HF; eauto.
  - destruct (ro_not_abs _ Hro). destruct Hmt; contradiction.
  - inversion He; subst. destruct HF as [_ HF].
    pose proof (HF _ _ _ Hget_x0 Hval) as [Hc Hq]. simpl in Hc.
    destruct Hc as [o' [Ho' Hb]]. rewrite Hobj in Ho'. inversion Ho'; subst o'.
    pose proof (FL_sub _ _ _ Hb _ _ Hfld_def) as HFL.
    destruct (HH _ _ Hobj) as [_ HHf]. destruct (HHf _ _ _ HFL Hfield) as [Hc2 Hr2].
    split; simpl; auto. eapply qok_read; eauto.
Qed.

Lemma vpa_assign_mut : forall q0 a0, vpa_assignability q0 a0 = Assignable -> a0 <> Assignable -> q0 = Mut.
Proof. intros q0 a0 H1 H2. destruct q0; destruct a0; simpl in *; congruence. Qed.

Lemma vpa_assign_cs_mut : forall q0 a0, vpa_assignability_cs_ts q0 a0 = Assignable -> q0 = Mut.
Proof. intros q0 a0 H1. destruct q0; destruct a0; simpl in *; congruence. Qed.

Lemma update_field_spec : forall h loc f v o, runtime_getObj h loc = Some o ->
  length (update_field h loc f v) = length h /\
  runtime_getObj (update_field h loc f v) loc = Some (set_fields_map o (update f v (fields_map o))) /\
  (forall l, l <> loc -> runtime_getObj (update_field h loc f v) l = runtime_getObj h l).
Proof.
  intros h loc f v o Ho. unfold update_field. rewrite Ho. split; [|split].
  - apply update_length.
  - unfold runtime_getObj. apply update_nth_same. eapply getObj_dom; eauto.
  - intros l Hl. unfold runtime_getObj. apply update_nth_other. auto.
Qed.

Lemma case_fldwrite : forall CT rΓ h x f y loc_x o a vf val_y sΓ mt sΓ' α n c,
  runtime_getVal rΓ x = Some (Iot loc_x) -> runtime_getObj h loc_x = Some o ->
  getVal (fields_map o) f = Some vf -> sf_assignability_rel CT (rctype (rt_type o)) f a ->
  runtime_getVal rΓ y = Some val_y ->
  runtime_vpa_assignability (rqtype (rt_type o)) a = Assignable ->
  readonly_state_method_scope mt -> stmt_typing CT sΓ mt (SFldWrite x f y) sΓ' ->
  HeapOK CT h α -> FrameOK CT h α n c sΓ rΓ ->
  HeapOK CT (update_field h loc_x f val_y) α /\
  FrameOK CT (update_field h loc_x f val_y) α n c sΓ' rΓ /\
  HeapRel CT mt α h (update_field h loc_x f val_y).
Proof.
  intros CT rΓ h x f y loc_x o a vf val_y sΓ mt sΓ' α n c Hx Ho Hf Ha Hy Hra Hro Hty HH HF.
  destruct (update_field_spec h loc_x f val_y o Ho) as [HL [Hnew Hold]].
  set (h' := update_field h loc_x f val_y) in *.
  assert (HE : HExt h h').
  { intros l o0 Ho0. destruct (PeanoNat.Nat.eq_dec l loc_x).
    - subst. rewrite Ho in Ho0. inversion Ho0; subst. eexists; split; [exact Hnew|]. reflexivity.
    - exists o0. rewrite Hold; auto. }
  (* common facts from typing *)
  assert (Hcommon : exists Tx Ty fieldT,
    static_getType sΓ x = Some Tx /\ static_getType sΓ y = Some Ty /\ sΓ' = sΓ /\
    sf_def_rel CT (sctype Tx) f fieldT /\
    qualified_type_subtype CT Ty
      (Build_qualified_type
        (vpa_mutability_stype_fld_readonly_state (sqtype Tx) (mutability (ftype fieldT)))
        (f_base_type (ftype fieldT))) /\
    (sqtype Tx = Mut \/ (mt = ReadonlyState /\ sf_assignability_rel CT (sctype Tx) f Assignable))).
  { inversion Hty; subst; try (destruct (ro_not_abs _ Hro); congruence).
    - exists Tx, Ty, fieldT. repeat split; auto.
      destruct a0.
      + right. auto.
      + left. eapply vpa_assign_mut; eauto. discriminate.
      + left. eapply vpa_assign_mut; eauto. discriminate.
    - exists Tx, Ty, fieldT. repeat split; auto. left. eapply vpa_assign_cs_mut; eauto. }
  destruct Hcommon as [Tx [Ty [fieldT [HTx [HTy [-> [Hfd [Hsub Hmode]]]]]]]].
  destruct HF as [HFL HF].
  pose proof (HF _ _ _ HTx Hx) as [Hcx Hqx]. simpl in Hcx.
  destruct Hcx as [o1 [Ho1 Hbx]]. rewrite Ho in Ho1. inversion Ho1; subst o1.
  pose proof (HF _ _ _ HTy Hy) as [Hcy Hqy].
  pose proof (FL_sub _ _ _ Hbx _ _ Hfd) as HFL'.
  apply qts_inv in Hsub. destruct Hsub as [Hsq Hsb]. simpl in Hsq, Hsb.
  split; [|split].
  - intros l o0 Ho0. destruct (PeanoNat.Nat.eq_dec l loc_x).
    + subst. rewrite Hnew in Ho0. inversion Ho0; subst o0. simpl.
      destruct (HH _ _ Ho) as [HB HHf]. split; auto.
      intros g fdef w HFg Hw. apply update_nth_inv in Hw. destruct Hw as [[E1 E2]|[E1 E2]].
      * subst g w. pose proof (FL_det _ _ _ _ _ HFg HFL'). subst fdef.
        split.
        { eapply ClsOK_mono; [|exact HE]. eapply ClsOK_sub; eauto. }
        { eapply qok_write; eauto. }
      * destruct (HHf _ _ _ HFg E2) as [Hc Hr]. split; auto. eapply ClsOK_mono; eauto.
    + rewrite Hold in Ho0; auto. destruct (HH _ _ Ho0) as [HB HHf]. split; auto.
      intros g fdef w HFg Hw. destruct (HHf _ _ _ HFg Hw) as [Hc Hr]. split; auto.
      eapply ClsOK_mono; eauto.
  - split; auto. intros. eapply VarOK_mono; [eapply HF; eauto | exact HE | apply Agree_refl].
  - split; [lia|]. intros l o0 Ho0. destruct (PeanoNat.Nat.eq_dec l loc_x).
    + subst. rewrite Ho in Ho0. inversion Ho0; subst o0.
      eexists; split; [exact Hnew|]. split; [reflexivity|].
      intros Hal g Hp. simpl. destruct (PeanoNat.Nat.eq_dec f g).
      * subst g. exfalso.
        destruct Hp as [Hp | [Hp | Hp]].
        { destruct Hmode as [Hm | [Hm _]]; [|congruence].
          rewrite Hm in Hqx. simpl in Hqx. congruence. }
        { pose proof (sf_assign_det _ _ _ _ _ Ha Hp). subst a. simpl in Hra.
          destruct (rqtype (rt_type o)); discriminate. }
        { pose proof (sf_assign_det _ _ _ _ _ Ha Hp). subst a.
          destruct Hmode as [Hm | [_ Hm]].
          - rewrite Hm in Hqx. simpl in Hqx. congruence.
          - destruct Hm as [fd [Hm1 Hm2]]. pose proof (FL_sub _ _ _ Hbx _ _ Hm1) as Hm3.
            assert (sf_assignability_rel CT (rctype (rt_type o)) f Assignable) by (exists fd; auto).
            pose proof (sf_assign_det _ _ _ _ _ Hp H). discriminate. }
      * rewrite update_nth_other; auto.
    + exists o0. rewrite Hold; auto.
Qed.
Lemma ctor_wf : forall CT C consig, wf_class_table CT -> constructor_sig_lookup CT C = Some consig ->
  bound CT C = Some (cqualifier consig) /\ exists fds, CollectFields CT C fds /\
  Forall2 (fun p fd => qualified_type_subtype CT
      (vpa_mutability_constructor_param (cqualifier consig) p)
      {| sqtype := vpa_mutability_constructor_fld (cqualifier consig) (mutability (ftype fd));
         sctype := f_base_type (ftype fd) |}) (cparams consig) fds.
Proof.
  intros CT C consig Hwf H. unfold constructor_sig_lookup, constructor_def_lookup in H.
  destruct (find_class CT C) as [def|] eqn:Hf; inversion H; subst; clear H.
  destruct (wf_class_of _ _ _ Hwf Hf) as [Hw Hn].
  inversion Hw; subst.
  - destruct Hwf_ctor as [_ [_ [Hb [Hp Hcf]]]]. simpl in *.
    split; [auto|]. exists []. split; auto. rewrite Hp. constructor.
  - destruct H as [[Hb [_ [fds [Hcf [_ HF]]]]] _]. subst sig. split; auto. eauto.
Qed.

Lemma getObj_app : forall h o l o0, runtime_getObj (h ++ [o]) l = Some o0 ->
  (l < length h /\ runtime_getObj h l = Some o0) \/ (l = length h /\ o0 = o).
Proof.
  intros h o l o0 H. unfold runtime_getObj in *.
  destruct (PeanoNat.Nat.lt_ge_cases l (length h)).
  - left. rewrite nth_error_app1 in H; auto.
  - right. rewrite nth_error_app2 in H; auto. destruct (l - length h) eqn:E; simpl in H.
    + inversion H; subst. split; auto. lia.
    + destruct n; discriminate.
Qed.

Lemma HExt_app : forall h o, HExt h (h ++ [o]).
Proof.
  intros h o l o0 H. exists o0. split; auto. unfold runtime_getObj in *.
  rewrite nth_error_app1; auto. apply nth_error_Some. congruence.
Qed.

Lemma case_new : forall CT rΓ h x qc C ys vals qr sΓ mt sΓ' α n c,
  wf_class_table CT ->
  runtime_lookup_list rΓ ys = Some vals ->
  stmt_typing CT sΓ mt (SNew x qc C ys) sΓ' ->
  HeapOK CT h α -> FrameOK CT h α n c sΓ rΓ -> (c = None \/ c = Some n) ->
  exists α', HeapOK CT (h ++ [mkObj (mkruntime_type qr C) vals]) α' /\
    FrameOK CT (h ++ [mkObj (mkruntime_type qr C) vals]) α' n c sΓ'
      (set_vars rΓ (update x (Iot (dom h)) (vars rΓ))) /\
    Agree h α α' /\ HeapRel CT mt α h (h ++ [mkObj (mkruntime_type qr C) vals]).
Proof.
  intros CT rΓ h x qc C ys vals qr sΓ mt sΓ' α n c Hwf Hargs Hty HH HF Hc.
  inversion Hty; subst.
  set (o := mkObj (mkruntime_type qr C) vals).
  set (α' := fun l => if Nat.eqb l (length h) then newlabel n c qc else α l).
  assert (HA : Agree h α α').
  { intros l Hl. unfold α'. destruct (Nat.eqb l (length h)) eqn:E; auto.
    apply PeanoNat.Nat.eqb_eq in E. lia. }
  assert (Hnewl : α' (length h) = newlabel n c qc).
  { unfold α'. rewrite PeanoNat.Nat.eqb_refl. auto. }
  pose proof (HExt_app h o) as HE.
  destruct (ctor_wf _ _ _ Hwf Hconsig) as [Hbnd [fds [Hcf Hfds]]].
  pose proof (FrameOK_vals _ _ _ _ _ _ _ _ _ _ HF Hargs Hget_args) as Hvals.
  apply Forall2_map_r in Harg_sub.
  pose proof (Forall2_compose _ _ (fun v p => exists A, VarOK CT h α n c v A /\
     qualified_type_subtype CT A (vpa_mutability_constructor_param qc p)) _ _ _
     Hvals Harg_sub (fun x y z H1 H2 => ex_intro _ y (conj H1 H2))) as H1.
  pose proof (Forall2_compose _ _ (fun v fd => exists p, (exists A, VarOK CT h α n c v A /\
     qualified_type_subtype CT A (vpa_mutability_constructor_param qc p)) /\
     qualified_type_subtype CT
      (vpa_mutability_constructor_param (cqualifier consig) p)
      {| sqtype := vpa_mutability_constructor_fld (cqualifier consig) (mutability (ftype fd));
         sctype := f_base_type (ftype fd) |}) _ _ _
     H1 Hfds (fun x y z H1 H2 => ex_intro _ y (conj H1 H2))) as H2.
  exists α'. split; [|split; [|split]].
  - intros l o0 Ho0. apply getObj_app in Ho0. destruct Ho0 as [[Hl Ho0]|[Hl Ho0]].
    + destruct (HH _ _ Ho0) as [HB HHf]. rewrite (HA _ Hl). split; auto.
      intros f fdef v HFL Hv. destruct (HHf _ _ _ HFL Hv) as [Hc1 Hr1]. split.
      * eapply ClsOK_mono; eauto.
      * eapply FieldRuleL_mono; eauto.
    + subst l o0. simpl. split.
      * intros k Hk. rewrite Hnewl in Hk. rewrite Hbnd.
        destruct (newlabel_bound _ _ _ _ _ Hk Hqc) as [E|E]; rewrite E; auto.
      * intros f fdef v HFL Hv. inversion HFL; subst.
        pose proof (CF_det _ _ _ Hcf0 _ Hcf). subst fields.
        destruct (Forall2_nth _ _ _ H2 _ _ _ Hv Hget) as [p [[A [[HcA HqA] HsA]] Hsp]].
        apply qts_inv in HsA. apply qts_inv in Hsp. simpl in HsA, Hsp.
        destruct HsA as [HsA1 HsA2]. destruct Hsp as [Hsp1 Hsp2].
        split.
        { eapply ClsOK_mono; [|exact HE]. eapply ClsOK_sub; [eapply ClsOK_sub|]; eauto. }
        { rewrite Hnewl. eapply FieldRuleL_mono; [| exact HcA | exact HA].
          eapply qok_newfield; eauto. }
  - eapply FrameOK_update.
    + eapply FrameOK_mono; eauto.
    + exact Hget_x.
    + apply qts_inv in Hresult_sub. simpl in Hresult_sub. destruct Hresult_sub as [Hr1 Hr2].
      split.
      * simpl. exists o. split; auto. unfold runtime_getObj. rewrite nth_error_app2; [lia|].
        rewrite PeanoNat.Nat.sub_diag. reflexivity.
      * eapply qok_newvar; eauto.
  - exact HA.
  - split; [rewrite length_app; simpl; lia|]. intros l o0 Ho0. exists o0.
    split; [|split; auto]. unfold runtime_getObj in *. rewrite nth_error_app1; auto.
    apply nth_error_Some. congruence.
Qed.

(* ---------- labels: freshness and relabeling ---------- *)

Lemma fresh_level : forall (α : nat -> option nat) N, exists m, forall l, l < N -> α l <> Some m.
Proof.
  intros α N.
  assert (exists B, forall l k, l < N -> α l = Some k -> k < B) as [B HB].
  { induction N.
    - exists 0. intros. lia.
    - destruct IHN as [B HB].
      exists (Nat.max B (match α N with Some k => S k | None => 0 end)).
      intros l k Hl Hk. destruct (PeanoNat.Nat.eq_dec l N).
      + subst. rewrite Hk. lia.
      + specialize (HB l k ltac:(lia) Hk). lia. }
  exists B. intros l Hl E. specialize (HB _ _ Hl E). lia.
Qed.

Definition relabel (α : nat -> option nat) (m : nat) : nat -> option nat :=
  fun l => match α l with Some k => if Nat.eqb k m then None else Some k | None => None end.

Lemma relabel_eq : forall α m l1 l2, α l1 = α l2 -> relabel α m l1 = relabel α m l2.
Proof. intros. unfold relabel. rewrite H. auto. Qed.

Lemma relabel_none : forall α m l, α l = None -> relabel α m l = None.
Proof. intros. unfold relabel. rewrite H. auto. Qed.

Lemma relabel_some : forall α m l k, relabel α m l = Some k -> α l = Some k.
Proof.
  intros. unfold relabel in H. destruct (α l); [|discriminate].
  destruct (Nat.eqb n m); congruence.
Qed.

Lemma HeapOK_relabel : forall CT h α m, HeapOK CT h α -> HeapOK CT h (relabel α m).
Proof.
  intros CT h α m HH l o Ho. destruct (HH _ _ Ho) as [HB HF]. split.
  - intros k Hk. eapply HB. eapply relabel_some; eauto.
  - intros f fdef v HFL Hv. destruct (HF _ _ _ HFL Hv) as [Hc Hr]. split; auto.
    destruct v; simpl in *; auto.
    destruct (mutability (ftype fdef)); auto.
    + destruct Hr as [Hr|Hr]; [left; apply relabel_none; auto | right; apply relabel_eq; auto].
    + apply relabel_none; auto.
    + apply relabel_eq; auto.
Qed.

(* ---------- scopes ---------- *)

Lemma scope_sub_ro : forall mt' mt, method_scope_subtype mt' mt ->
  readonly_state_method_scope mt -> readonly_state_method_scope mt'.
Proof.
  intros mt' mt H [E|E]; subst; inversion H; subst; unfold readonly_state_method_scope; auto.
Qed.

Lemma HeapRel_weaken : forall CT mt mt' α h h', method_scope_subtype mt' mt ->
  HeapRel CT mt' α h h' -> HeapRel CT mt α h h'.
Proof.
  intros CT mt mt' α h h' Hs [HL HR]. split; auto.
  intros l o Ho. destruct (HR _ _ Ho) as [o' [A [B C]]]. exists o'. split; auto. split; auto.
  intros Hl f Hp. apply C; auto.
  destruct Hp as [Hp|Hp]; [left|right; auto]. subst. inversion Hs; subst; auto.
Qed.

Lemma build_frame : forall CT h α n c v0 T0 vs Ts,
  VarOK CT h α n c v0 T0 -> Forall2 (fun v T => VarOK CT h α n c v T) vs Ts ->
  FrameOK CT h α n c (T0 :: Ts) (mkr_env (v0 :: vs)).
Proof.
  intros CT h α n c v0 T0 vs Ts H0 H. split.
  - simpl. f_equal. symmetry. eapply Forall2_length; eauto.
  - intros i T v Hi Hv. destruct i; simpl in *.
    + inversion Hi; inversion Hv; subst; auto.
    + eapply Forall2_nth; eauto.
Qed.

Lemma r_basetype_inv : forall h l cy o, r_basetype h l = Some cy -> runtime_getObj h l = Some o ->
  cy = rctype (rt_type o).
Proof. intros. unfold r_basetype in H. rewrite H0 in H. congruence. Qed.

Lemma case_call : forall CT rΓ h x y m zs vals ly cy mdef retval h' rΓ'' sΓ mt sΓ' α n c,
  runtime_getVal rΓ y = Some (Iot ly) ->
  r_basetype h ly = Some cy ->
  FindMethodWithName CT cy m mdef ->
  runtime_lookup_list rΓ zs = Some vals ->
  runtime_getVal rΓ'' (mreturn (mbody mdef)) = Some retval ->
  (forall sΓ mt sΓ' α n c, readonly_state_method_scope mt ->
     stmt_typing CT sΓ mt (mbody_stmt (mbody mdef)) sΓ' ->
     HeapOK CT h α -> FrameOK CT h α n c sΓ (mkr_env (Iot ly :: vals)) -> (c = None \/ c = Some n) ->
     exists α', HeapOK CT h' α' /\ FrameOK CT h' α' n c sΓ' rΓ'' /\ Agree h α α' /\
       HeapRel CT mt α h h') ->
  wf_class_table CT -> readonly_state_method_scope mt ->
  stmt_typing CT sΓ mt (SCall x m y zs) sΓ' ->
  HeapOK CT h α -> FrameOK CT h α n c sΓ rΓ -> (c = None \/ c = Some n) ->
  exists α', HeapOK CT h' α' /\
    FrameOK CT h' α' n c sΓ' (set_vars rΓ (update x retval (vars rΓ))) /\
    Agree h α α' /\ HeapRel CT mt α h h'.
Proof.
  intros CT rΓ h x y m zs vals ly cy mdef retval h' rΓ'' sΓ mt sΓ' α n c
    Hval_y Hbase Hfind Hargs Hretval IH Hwf Hro Hty HH HF Hc.
  inversion Hty; subst.
  { destruct (ro_not_abs _ Hro). destruct Hscope as [E|[E _]]; contradiction. }
  rename mdef0 into mdefs.
  pose proof HF as [HFL HFF].
  pose proof (HFF _ _ _ Hget_y Hval_y) as [Hcy Hqy]. simpl in Hcy.
  destruct Hcy as [oy [Hoy Hby]].
  pose proof (r_basetype_inv _ _ _ _ Hbase Hoy). subst cy.
  pose proof (scope_sub_ro _ _ Hmt_sub Hro) as Hros.
  pose proof (MRel_lemma _ _ _ Hwf Hby _ _ _ Hfind_m Hfind Hros) as [Hsc [Hqrel [Hpars [Hbret Hrr]]]].
  assert (Hrod : readonly_state_method_scope (mscope (msignature mdef))) by (rewrite Hsc; auto).
  destruct (find_method_in _ _ _ _ Hfind) as [C' [def' [Hf' [Hin' [_ Hcy']]]]].
  pose proof (wf_method_of _ _ _ _ Hwf Hf' Hin') as Hwm.
  destruct (wf_method_nonmut _ _ _ Hwm Hrod) as [Nr Np].
  destruct Hwm as [_ [sΓb [rtb [Htyb [_ [Hnth [Hrsub [_ [Hrcvc _]]]]]]]]].
  assert (Hbimm : bound CT (rctype (rt_type oy)) = Some Imm_c -> α ly = None).
  { intros Hb. destruct (α ly) eqn:E; auto. destruct (HH _ _ Hoy) as [HB _].
    destruct (HB _ E); congruence. }
  assert (Hnc : exists nc, α ly = Some nc \/ (α ly = None /\ forall l, l < length h -> α l <> Some nc)).
  { destruct (α ly) eqn:E; eauto. destruct (fresh_level α (length h)) as [m0 Hm0]. eauto. }
  destruct Hnc as [nc Hnc].
  (* callee frame *)
  assert (Hframe : FrameOK CT h α nc (α ly)
            (mreceiver (msignature mdef) :: mparams (msignature mdef)) (mkr_env (Iot ly :: vals))).
  { apply build_frame.
    - split.
      + simpl. exists oy. split; auto. rewrite Hrcvc. auto.
      + eapply qok_rcv; eauto.
        destruct Hrcv_sub as [Hr|[Hr1 [Hr2 _]]].
        * left. apply qts_inv in Hr. destruct Hr as [Hr _]. exact Hr.
        * right. auto.
    - pose proof (FrameOK_vals _ _ _ _ _ _ _ _ _ _ HF Hargs Hget_args) as Hvals.
      pose proof (Forall2_compose _ _ (fun v P => exists A, VarOK CT h α n c v A /\
        qualified_type_subtype CT A (vpa_mutability_tt_readonly_state Ty P)) _ _ _
        Hvals Harg_sub (fun x y z H1 H2 => ex_intro _ y (conj H1 H2))) as H1.
      eapply Forall2_compose; [exact H1 | exact (Forall2_Forall_r _ _ _ _ Hpars Np) |].
      intros v P P' [A [[HcA HqA] HsA]] [[Hb1 Hb2] Hn].
      apply qts_inv in HsA. simpl in HsA. destruct HsA as [HsA1 HsA2]. split.
      + eapply ClsOK_bsub; [eapply ClsOK_sub|]; eauto.
      + eapply qok_param; eauto. }
  assert (Hcc : α ly = None \/ α ly = Some nc).
  { destruct Hnc as [E|[E _]]; auto. }
  destruct (IH _ _ _ _ _ _ Hrod Htyb HH Hframe Hcc) as [αc [HHc [HFc [HAc HRc]]]].
  assert (Hpost : exists β, HeapOK CT h' β /\ Agree h α β /\
    forall lv qr, QOK αc nc (α ly) (Iot lv) qr ->
      match qr with Mut | RDM => β lv = α ly | Imm => β lv = None | Bot => False | _ => True end).
  { destruct Hnc as [E | [E Hfr]].
    - exists αc. split; auto. split; auto. intros lv qr Hq. simpl in Hq.
      destruct qr; auto; congruence.
    - exists (relabel αc nc). split; [apply HeapOK_relabel; auto|]. split.
      + intros l Hl. unfold relabel. rewrite (HAc _ Hl).
        destruct (α l) eqn:E2; auto. destruct (Nat.eqb n0 nc) eqn:E3; auto.
        apply PeanoNat.Nat.eqb_eq in E3. subst. exfalso. eapply Hfr; eauto.
      + intros lv qr Hq. simpl in Hq. rewrite -> E in Hq |- *.
        destruct qr; auto.
        * unfold relabel. rewrite Hq. rewrite PeanoNat.Nat.eqb_refl. auto.
        * apply relabel_none; auto.
        * apply relabel_none; auto. }
  destruct Hpost as [β [HHb [HAb Hv]]].
  exists β. split; [auto|]. split; [|split; auto].
  - eapply FrameOK_update.
    + eapply FrameOK_mono; [exact HF | eapply HeapRel_HExt; eauto | exact HAb].
    + exact Hget_x.
    + destruct HFc as [_ HFc]. pose proof (HFc _ _ _ Hnth Hretval) as [Hcr Hqr].
      apply qts_inv in Hrsub. destruct Hrsub as [Hrs1 Hrs2].
      apply qts_inv in Hret_sub. simpl in Hret_sub. destruct Hret_sub as [Hrt1 Hrt2].
      split.
      * eapply ClsOK_sub; [eapply ClsOK_bsub; [eapply ClsOK_sub|]|]; eauto.
      * destruct retval as [|lv]; simpl; auto.
        exact (qok_ret β α n c ly lv _ _ _ _ _ _ Hqy (Hv _ _ Hqr) Hrs1 Hrr Hbimm Hrt1).
  - eapply HeapRel_weaken; [exact Hmt_sub|]. rewrite <- Hsc. exact HRc.
Qed.

(* ---------- main preservation lemma ---------- *)

Lemma main_pres : forall CT rΓ h s r rΓ' h', eval_stmt CT rΓ h s r rΓ' h' -> r = OK ->
  wf_class_table CT ->
  forall sΓ mt sΓ' α n c, readonly_state_method_scope mt -> stmt_typing CT sΓ mt s sΓ' ->
  HeapOK CT h α -> FrameOK CT h α n c sΓ rΓ -> (c = None \/ c = Some n) ->
  exists α', HeapOK CT h' α' /\ FrameOK CT h' α' n c sΓ' rΓ' /\ Agree h α α' /\
    HeapRel CT mt α h h'.
Proof.
  intros CT rΓ h s r rΓ' h' Hev.
  induction Hev; intros Hok Hwf sΓ0 mt sΓ1 α nn cc Hro Hty HH HF Hc; try discriminate.
  - (* skip *)
    inversion Hty; subst. exists α. split; auto. split; auto.
    split; [apply Agree_refl | apply HeapRel_refl].
  - (* local *)
    exists α. split; auto. split; [eapply case_local; eauto|].
    split; [apply Agree_refl | apply HeapRel_refl].
  - (* assign *)
    destruct (case_assign _ _ _ _ _ _ _ _ _ _ _ _ _ Hval Heval Hro Hty HH HF) as [-> HF'].
    exists α. split; auto. split; auto. split; [apply Agree_refl | apply HeapRel_refl].
  - (* field write *)
    subst h'.
    destruct (case_fldwrite _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                Hval_x Hobj Hfield Hassign Hval_y Hruntime_assignable Hro Hty HH HF)
      as [A [B C]].
    exists α. split; auto. split; auto. split; [apply Agree_refl | auto].
  - (* new *)
    subst. eapply case_new; eauto.
  - (* call *)
    destruct Hfind as [Hfind Hmb]. subst.
    eapply case_call; eauto.
  - (* seq *)
    inversion Hty; subst.
    destruct (IHHev1 eq_refl Hwf _ _ _ _ _ _ Hro Htype1 HH HF Hc) as [α1 [HH1 [HF1 [HA1 HR1]]]].
    destruct (IHHev2 eq_refl Hwf _ _ _ _ _ _ Hro Htype2 HH1 HF1 Hc) as [α2 [HH2 [HF2 [HA2 HR2]]]].
    exists α2. split; auto. split; auto. split.
    + intros l Hl. destruct HR1 as [HL1 _]. rewrite (HA2 l ltac:(lia)). auto.
    + destruct HR1 as [HL1 HR1]. destruct HR2 as [HL2 HR2]. split; [lia|].
      intros l o Ho. destruct (HR1 _ _ Ho) as [o1 [Ho1 [Ht1 Hp1]]].
      destruct (HR2 _ _ Ho1) as [o2 [Ho2 [Ht2 Hp2]]].
      exists o2. split; auto. split; [congruence|].
      intros Hal f Hp. rewrite (Hp1 Hal f Hp).
      apply Hp2; [rewrite (HA1 l (getObj_dom _ _ _ Ho)); auto | rewrite Ht1; auto].
Qed.
(* ---------- initial state ---------- *)

Lemma HeapOK_init : forall CT h, wf_heap CT h -> HeapOK CT h (fun _ => None).
Proof.
  intros CT h Hh l o Ho. split; [intros; discriminate|].
  intros f fdef v HFL Hv.
  pose proof (Hh l (getObj_dom _ _ _ Ho)) as Hw. unfold wf_obj in Hw. rewrite Ho in Hw.
  destruct Hw as [_ [fds [Hcf [_ HF2]]]].
  inversion HFL; subst. pose proof (CF_det _ _ _ Hcf0 _ Hcf). subst fields.
  pose proof (Forall2_nth _ _ _ HF2 _ _ _ Hv Hget) as Hp. simpl in Hp.
  split.
  - destruct v; simpl; auto. destruct (runtime_getObj h l0) eqn:E; [|contradiction].
    destruct Hp as [rqt [Hr [Hb _]]]. unfold r_type in Hr. rewrite E in Hr. inversion Hr; subst.
    eauto.
  - destruct v; simpl; auto. destruct (mutability (ftype fdef)); auto.
Qed.

Lemma frame_cls : forall CT sΓ rΓ h, wf_r_config CT sΓ rΓ h ->
  forall i T v, nth_error sΓ i = Some T -> nth_error (vars rΓ) i = Some v -> ClsOK CT h v (sctype T).
Proof.
  intros CT sΓ rΓ h [_ [_ [[_ [[iot [Hthis Hiot]] _]] [_ [_ Htyp]]]]] i T v Hi Hv.
  destruct v; simpl; auto.
  destruct (runtime_getObj h iot) as [oi|] eqn:Hoi.
  2:{ unfold runtime_getObj in Hoi. apply nth_error_None in Hoi. lia. }
  specialize (Htyp iot (rqtype (rt_type oi)) Hthis).
  unfold r_muttype in Htyp. rewrite Hoi in Htyp.
  assert (Hi' : i < length sΓ) by (apply nth_error_Some; congruence).
  specialize (Htyp eq_refl i Hi' T Hi). unfold runtime_getVal in Htyp. rewrite Hv in Htyp.
  unfold wf_r_typable, r_type in Htyp. destruct (runtime_getObj h l) eqn:E; [|contradiction].
  destruct Htyp as [Hb _]. eauto.
Qed.

Lemma QOK_none : forall n v q0, nonmut q0 -> QOK (fun _ => None) n None v q0.
Proof.
  intros n v q0 H. destruct v; simpl; auto.
  destruct H as [-> | [-> | [-> | ->]]]; auto.
Qed.

Lemma top_lemma : forall CT sΓ mt rΓ h x y mindex zs sΓ' rΓ' h',
  wf_r_config CT sΓ rΓ h -> readonly_state_method_scope mt ->
  stmt_typing CT sΓ mt (SCall x mindex y zs) sΓ' ->
  eval_stmt CT rΓ h (SCall x mindex y zs) OK rΓ' h' ->
  exists mt', method_scope_subtype mt' mt /\ HeapRel CT mt' (fun _ => None) h h'.
Proof.
  intros CT sΓ mt rΓ h x y mindex zs sΓ' rΓ' h' Hwfc Hro Hty Hev.
  pose proof Hwfc as [Hwf [Hheap _]].
  inversion Hev; subst. destruct Hfind as [Hfind Hmb]. subst.
  inversion Hty; subst.
  { destruct (ro_not_abs _ Hro). destruct Hscope as [E|[E _]]; contradiction. }
  rename mdef0 into mdefs.
  pose proof (frame_cls _ _ _ _ Hwfc _ _ _ Hget_y Hval_y) as Hcy. simpl in Hcy.
  destruct Hcy as [oy [Hoy Hby]].
  pose proof (r_basetype_inv _ _ _ _ Hbase Hoy). subst cy.
  pose proof (scope_sub_ro _ _ Hmt_sub Hro) as Hros.
  pose proof (MRel_lemma _ _ _ Hwf Hby _ _ _ Hfind_m Hfind Hros) as [Hsc [Hqrel [Hpars [Hbret Hrr]]]].
  assert (Hrod : readonly_state_method_scope (mscope (msignature mdef))) by (rewrite Hsc; auto).
  destruct (find_method_in _ _ _ _ Hfind) as [C' [def' [Hf' [Hin' [_ Hcy']]]]].
  pose proof (wf_method_of _ _ _ _ Hwf Hf' Hin') as Hwm.
  destruct (wf_method_nonmut _ _ _ Hwm Hrod) as [Nr Np].
  destruct Hwm as [_ [sΓb [rtb [Htyb _]]]].
  assert (Hframe : FrameOK CT h (fun _ => None) 0 None
            (mreceiver (msignature mdef) :: mparams (msignature mdef)) (mkr_env (Iot ly :: vals))).
  { apply build_frame.
    - split; [|apply QOK_none; auto].
      simpl. exists oy. split; auto.
      destruct (wf_method_of _ _ _ _ Hwf Hf' Hin') as [_ [_ [_ [_ [_ [_ [_ [_ [Hrc _]]]]]]]]].
      rewrite Hrc. auto.
    - assert (Hvals : Forall2 (fun v A => ClsOK CT h v (sctype A)) vals argtypes).
      { eapply mapM_Forall2; [exact Hargs | exact Hget_args |].
        intros. eapply frame_cls; eauto. }
      pose proof (Forall2_compose _ _ (fun v P => exists A, ClsOK CT h v (sctype A) /\
        qualified_type_subtype CT A (vpa_mutability_tt_readonly_state Ty P)) _ _ _
        Hvals Harg_sub (fun x y z H1 H2 => ex_intro _ y (conj H1 H2))) as H1.
      eapply Forall2_compose; [exact H1 | exact (Forall2_Forall_r _ _ _ _ Hpars Np) |].
      intros v P P' [A [HcA HsA]] [[Hb1 Hb2] Hn].
      apply qts_inv in HsA. simpl in HsA. destruct HsA as [HsA1 HsA2]. split.
      + eapply ClsOK_bsub; [eapply ClsOK_sub|]; eauto.
      + apply QOK_none; auto. }
  destruct (main_pres _ _ _ _ _ _ _ Heval_body eq_refl Hwf _ _ _ _ _ _ Hrod Htyb
              (HeapOK_init _ _ Hheap) Hframe (or_introl eq_refl)) as [α' [_ [_ [_ HR]]]].
  exists (mscope (msignature mdef)). split; auto. rewrite Hsc. auto.
Qed.

Theorem readonly_state_preservation :
  forall CT sΓ mt rΓ h stmt rΓ' h' sΓ' x y mindex Ty mdef zs vals ly
         loc_arg C anyrq vals_arg f
    (Hstmt : stmt = (SCall x mindex y zs))
    (Hstatic_type : static_getType sΓ y = Some Ty)
    (Hmethod_lookup : FindMethodWithName CT (sctype Ty) mindex mdef)
    (Hwf : wf_r_config CT sΓ rΓ h)
    (Htyping : stmt_typing CT sΓ mt stmt sΓ')
    (Hreadonly_scope : readonly_state_method_scope mt)
    (Heval : eval_stmt CT rΓ h stmt OK rΓ' h')
    (Hget_y : runtime_getVal rΓ y = Some (Iot ly))
    (Hget_zs : runtime_lookup_list rΓ zs = Some vals)
    (HinP: Ensembles.In Loc (reachable_locations_from_vals h (Iot ly :: vals)) loc_arg)
    (Harg_obj : runtime_getObj h loc_arg = Some (mkObj (mkruntime_type anyrq C) vals_arg))
    (Hassign : sf_assignability_rel CT C f Final \/ sf_assignability_rel CT C f RDA),
    exists vals_arg',
      runtime_getObj h' loc_arg = Some (mkObj (mkruntime_type anyrq C) vals_arg') /\
      nth_error vals_arg f = nth_error vals_arg' f.
Proof.
  intros. subst stmt.
  destruct (top_lemma _ _ _ _ _ _ _ _ _ _ _ _ Hwf Hreadonly_scope Htyping Heval)
    as [mt' [Hsub [_ HR]]].
  destruct (HR _ _ Harg_obj) as [o' [Ho' [Ht Hp]]].
  destruct o' as [rt' vals']. simpl in Ht. subst rt'.
  exists vals'. split; auto.
  apply (Hp eq_refl f). unfold Protect. right. simpl. exact Hassign.
Qed.

Theorem transitive_state_preservation :
  forall CT sΓ rΓ h stmt rΓ' h' sΓ' x y mindex Ty mdef zs vals ly
         loc_arg C anyrq vals_arg f
    (Hstmt : stmt = (SCall x mindex y zs))
    (Hstatic_type : static_getType sΓ y = Some Ty)
    (Hmethod_lookup : FindMethodWithName CT (sctype Ty) mindex mdef)
    (Hwf : wf_r_config CT sΓ rΓ h)
    (Htyping : stmt_typing CT sΓ TransitiveState stmt sΓ')
    (Heval : eval_stmt CT rΓ h stmt OK rΓ' h')
    (Hget_y : runtime_getVal rΓ y = Some (Iot ly))
    (Hget_zs : runtime_lookup_list rΓ zs = Some vals)
    (HinP: Ensembles.In Loc (reachable_locations_from_vals h (Iot ly :: vals)) loc_arg)
    (Harg_obj : runtime_getObj h loc_arg = Some (mkObj (mkruntime_type anyrq C) vals_arg)),
    exists vals_arg',
      runtime_getObj h' loc_arg = Some (mkObj (mkruntime_type anyrq C) vals_arg') /\
      nth_error vals_arg f = nth_error vals_arg' f.
Proof.
  intros. subst stmt.
  assert (Hro : readonly_state_method_scope TransitiveState) by (right; reflexivity).
  destruct (top_lemma _ _ _ _ _ _ _ _ _ _ _ _ Hwf Hro Htyping Heval)
    as [mt' [Hsub [_ HR]]].
  destruct (HR _ _ Harg_obj) as [o' [Ho' [Ht Hp]]].
  destruct o' as [rt' vals']. simpl in Ht. subst rt'.
  exists vals'. split; auto.
  apply (Hp eq_refl f). unfold Protect. left. inversion Hsub; reflexivity.
Qed.
