From Stdlib Require Import List.
From Stdlib Require Sets.Ensembles.
Import ListNotations.

Require Import Syntax Notations Helpers Typing Subtyping Bigstep ViewpointAdaptation Reachability.
From Stdlib Require Import Lia.


Definition reachable_locations_from_vals
  (h : heap) (vals : list value) : Ensembles.Ensemble Loc :=
  fun l_target =>
    exists l_root,
      List.In (Iot l_root) vals /\
      reachable h l_root l_target.

(* ================= helper development ================= *)

Definition qleq (x y : q) : Prop := x = y \/ y = RO \/ x = Bot.

Lemma q_subtype_qleq : forall x y, q_subtype x y -> qleq x y.
Proof. intros x y H; inversion H; subst; unfold qleq; auto. Qed.

Lemma qleq_trans : forall x y z, qleq x y -> qleq y z -> qleq x z.
Proof. intros x y z; destruct x,y,z; unfold qleq; intros H1 H2; destruct H1 as [H1|[H1|H1]]; destruct H2 as [H2|[H2|H2]]; try discriminate; subst; firstorder congruence. Qed.

Definition bsub (CT : class_table) (c d : class_name) : Prop := c = d \/ base_subtype CT c d.

Lemma bsub_trans : forall CT c d e, bsub CT c d -> bsub CT d e -> bsub CT c e.
Proof.
  intros CT c d e [->|H1] [->|H2]; unfold bsub; auto.
  right; eapply base_trans; eauto.
Qed.

Lemma qts_facts : forall CT A B, qualified_type_subtype CT A B ->
  qleq (sqtype A) (sqtype B) /\ bsub CT (sctype A) (sctype B).
Proof.
  intros CT A B H; induction H.
  - split; [apply q_subtype_qleq; auto | right; auto].
  - destruct IHqualified_type_subtype1 as [a1 b1], IHqualified_type_subtype2 as [a2 b2].
    split; [|eapply bsub_trans; eauto].
    eapply qleq_trans; eauto.
  - split; [left; reflexivity | left; reflexivity].
Qed.

Lemma cf_det : forall CT C f1, CollectFields CT C f1 -> forall f2, CollectFields CT C f2 -> f1 = f2.
Proof.
  intros CT C f1 H1; induction H1; intros f2 H2; inversion H2; subst;
    try (match goal with H1 : find_class ?CT ?C = _, H2 : find_class ?CT ?C = _ |- _ => rewrite H1 in H2; inversion H2; subst end);
    try congruence.
  rewrite Hsuper in Hsuper0; inversion Hsuper0; subst.
  erewrite IHCollectFields by eauto. reflexivity.
Qed.

Lemma cf_prefix : forall CT C D, base_subtype CT C D ->
  forall fC, CollectFields CT C fC -> exists fD ext, CollectFields CT D fD /\ fC = fD ++ ext.
Proof.
  intros CT C D H; induction H; intros fC Hc.
  - exists fC, []; split; auto. rewrite app_nil_r; auto.
  - destruct (IHbase_subtype1 _ Hc) as (fD & e1 & H1 & E1).
    destruct (IHbase_subtype2 _ H1) as (fE & e2 & H2 & E2).
    exists fE, (e2 ++ e1); split; auto. subst. rewrite <- app_assoc. reflexivity.
  - unfold parent_lookup in Hparent.
    destruct (find_class CT C) as [def|] eqn:Hf; [|discriminate].
    inversion Hc; subst; try congruence.
    rewrite Hf in Hfind; inversion Hfind; subst.
    rewrite Hparent in Hsuper; inversion Hsuper; subst.
    eexists; eexists; split; eauto.
Qed.

Lemma cf_bsub_prefix : forall CT C D fC fD, bsub CT C D ->
  CollectFields CT C fC -> CollectFields CT D fD -> exists ext, fC = fD ++ ext.
Proof.
  intros CT C D fC fD [->|H] H1 H2.
  - exists []; rewrite app_nil_r; eapply cf_det; eauto.
  - destruct (cf_prefix _ _ _ H _ H1) as (fD' & ext & H3 & E).
    assert (fD' = fD) by (eapply cf_det; eauto). subst. eauto.
Qed.

Lemma fl_inherit : forall CT C D f fd fC,
  bsub CT C D -> CollectFields CT C fC -> FieldLookup CT D f fd -> FieldLookup CT C f fd.
Proof.
  intros CT C D f fd fC Hb Hc Hl.
  inversion Hl; subst.
  destruct (cf_bsub_prefix _ _ _ _ _ Hb Hc Hcf) as [ext ->].
  econstructor; eauto.
  unfold gget in *. rewrite nth_error_app1; auto.
  apply nth_error_Some. rewrite Hget. discriminate.
Qed.

Lemma fl_det : forall CT C f fd1 fd2, FieldLookup CT C f fd1 -> FieldLookup CT C f fd2 -> fd1 = fd2.
Proof.
  intros CT C f fd1 fd2 H1 H2; inversion H1; inversion H2; subst.
  assert (fields0 = fields) by (eapply cf_det; eauto). subst.
  unfold gget in *. rewrite Hget in Hget0; congruence.
Qed.

Lemma find_det : forall CT C m md1, FindMethodWithName CT C m md1 ->
  forall md2, FindMethodWithName CT C m md2 -> md1 = md2.
Proof.
  intros CT C m md1 H1; induction H1; intros md2 H2; inversion H2; subst;
    try (match goal with H1 : find_class ?CT ?C = _, H2 : find_class ?CT ?C = _ |- _ => rewrite H1 in H2; inversion H2; subst end);
    try congruence.
  match goal with H : super _ = Some _, H' : super _ = Some _ |- _ => rewrite H in H'; inversion H'; subst end.
  eauto.
Qed.

Lemma value_eq_dec : forall a b : value, {a = b} + {a <> b}.
Proof. decide equality. apply Nat.eq_dec. Defined.

Lemma ovalue_eq_dec : forall a b : option value, {a = b} + {a <> b}.
Proof. decide equality. apply value_eq_dec. Defined.
Lemma wf_heap_loc_lt : forall CT h l o k l',
  wf_heap CT h -> runtime_getObj h l = Some o -> getVal (fields_map o) k = Some (Iot l') ->
  l' < length h.
Proof.
  intros CT h l o k l' Hwf Ho Hk.
  assert (Hl : l < length h) by (apply nth_error_Some; unfold runtime_getObj in Ho; rewrite Ho; discriminate).
  pose proof (Hwf l Hl) as W. unfold wf_obj in W. rewrite Ho in W.
  destruct W as [_ [fds [_ [_ F2]]]].
  revert k Hk. revert fds F2. generalize (fields_map o) as fm.
  intros fm fds F2. induction F2; intros k Hk.
  - unfold getVal in Hk. destruct k; discriminate.
  - destruct k.
    + unfold getVal in Hk; simpl in Hk. inversion Hk; subst.
      simpl in H. destruct (runtime_getObj h l') eqn:E; [|contradiction].
      apply nth_error_Some. unfold runtime_getObj in E. rewrite E. discriminate.
    + eapply IHF2. exact Hk.
Qed.


(* ------------ scopes ------------ *)
Definition ro_scope (mt : method_scope) : Prop := mt = ReadonlyState \/ mt = TransitiveState.

Definition prot_field (CT : class_table) (mt : method_scope) (C : class_name) (f : nat) : Prop :=
  match mt with
  | TransitiveState => True
  | _ => sf_assignability_rel CT C f Final \/ sf_assignability_rel CT C f RDA
  end.

(* heap only grows; types of existing objects never change *)
Definition Grow (h h' : heap) : Prop :=
  length h <= length h' /\
  forall l, l < length h -> exists o o',
    runtime_getObj h l = Some o /\ runtime_getObj h' l = Some o' /\ rt_type o' = rt_type o.

(* effect on pre-existing objects (locations < n are protected) *)
Definition Pres (CT : class_table) (mt : method_scope) (n : nat) (h h' : heap) : Prop :=
  n <= length h /\ Grow h h' /\
  forall l o o', l < n -> runtime_getObj h l = Some o -> runtime_getObj h' l = Some o' ->
    forall f, prot_field CT mt (rctype (rt_type o)) f ->
      nth_error (fields_map o) f = nth_error (fields_map o') f.

(* ------------ ghost ownership labels ------------ *)
(* A label function assigns to every object a frame label (0 = unlabelled).
   A frame has an own label k >= 1; objects created by `new Mut_c` in this frame get label k,
   objects created by `new RDM_c` get the label of `this`, `new Imm_c` objects get 0.
   static Mut variable => label k;  static RDM variable => label of `this`. *)
Definition Lab := Loc -> nat.

Definition lab_ok (h : heap) (n m k : nat) (lab : Lab) : Prop :=
  1 <= k /\
  forall l, lab l <= k /\
    (lab l <> 0 -> n <= l /\ l < length h /\ r_muttype h l = Some Mut_r) /\
    (lab l = k -> m <= l).

(* m = heap size at entry of the current frame, t = this *)
Definition heap_lab (CT : class_table) (h : heap) (m k : nat) (t : Loc) (lab : Lab) : Prop :=
  forall l o kk l' fdef,
    runtime_getObj h l = Some o ->
    getVal (fields_map o) kk = Some (Iot l') ->
    FieldLookup CT (rctype (rt_type o)) kk fdef ->
    ((mutability (ftype fdef) = RDM_f -> lab l' = lab l) /\
     (mutability (ftype fdef) = Mut_f -> m <= l ->
        (lab l' = lab l \/ r_muttype h l = Some Imm_r \/ (lab l = lab t /\ lab l' = k)))).

Definition frame_lab (sΓ : s_env) (rΓ : r_env) (k : nat) (t : Loc) (lab : Lab) : Prop :=
  get_this_var_mapping rΓ.(vars) = Some t /\
  forall i T l, static_getType sΓ i = Some T -> runtime_getVal rΓ i = Some (Iot l) ->
    match sqtype T with
    | Mut => lab l = k
    | RDM => lab l = lab t
    | _ => True
    end.

Definition GInv (CT : class_table) (sΓ : s_env) (rΓ : r_env) (h : heap)
  (n m k : nat) (lab : Lab) : Prop :=
  lab_ok h n m k lab /\
  exists t, frame_lab sΓ rΓ k t lab /\ heap_lab CT h m k t lab.

(* Mut_f fields of objects older than m: unchanged or nulled *)
Definition Frz (CT : class_table) (m : nat) (h h' : heap) : Prop :=
  forall l o o' kk fdef,
    l < m -> runtime_getObj h l = Some o -> runtime_getObj h' l = Some o' ->
    FieldLookup CT (rctype (rt_type o)) kk fdef -> mutability (ftype fdef) = Mut_f ->
    nth_error (fields_map o) kk = nth_error (fields_map o') kk \/
    getVal (fields_map o') kk = Some Null_a.

(* What a frame promises after a body has run *)
Definition Concl (CT : class_table) (mt : method_scope) (n m k : nat)
  (sΓ' : s_env) (rΓ' : r_env) (h h' : heap) (lab : Lab) : Prop :=
  exists lab',
    wf_r_config CT sΓ' rΓ' h' /\ GInv CT sΓ' rΓ' h' n m k lab' /\ Pres CT mt n h h' /\
    (forall l, l < length h -> lab' l = lab l) /\ Frz CT m h h'.

Definition MainP (CT : class_table) (mt : method_scope) (s : stmt) (sΓ sΓ' : s_env)
  (rΓ : r_env) (h : heap) (rΓ' : r_env) (h' : heap) : Prop :=
  forall n m k lab,
    wf_r_config CT sΓ rΓ h -> GInv CT sΓ rΓ h n m k lab -> n <= length h -> m <= length h ->
    Concl CT mt n m k sΓ' rΓ' h h' lab.


(* ---------- Grow / Pres / Chg algebra ---------- *)
Lemma Grow_refl : forall h, Grow h h.
Proof.
  intros h. split; [lia|]. intros l Hl.
  destruct (nth_error h l) eqn:E.
  - exists o, o. repeat split; auto.
  - apply nth_error_None in E. lia.
Qed.

Lemma Grow_trans : forall h h' h'', Grow h h' -> Grow h' h'' -> Grow h h''.
Proof.
  intros h h' h'' [A1 B1] [A2 B2]. split; [lia|]. intros l Hl.
  destruct (B1 l Hl) as (o & o' & H1 & H2 & H3).
  assert (l < length h') by lia.
  destruct (B2 l H) as (p & p' & G1 & G2 & G3).
  rewrite H2 in G1; inversion G1; subst p.
  exists o, p'. repeat split; auto. rewrite G3; exact H3.
Qed.

Lemma Pres_refl : forall CT mt n h, n <= length h -> Pres CT mt n h h.
Proof.
  intros CT mt n h Hn. unfold Pres. split; [exact Hn|]. split; [apply Grow_refl|].
  intros l o o' Hl H1 H2 f Hp. rewrite H1 in H2; inversion H2; subst. reflexivity.
Qed.

Lemma Pres_trans : forall CT mt n h h' h'', Pres CT mt n h h' -> Pres CT mt n h' h'' -> Pres CT mt n h h''.
Proof.
  intros CT mt n h h' h'' [A1 [B1 C1]] [A2 [B2 C2]].
  unfold Pres. split; [exact A1|]. split; [eapply Grow_trans; eauto|].
  intros l o o'' Hl H1 H2 f Hp.
  destruct B1 as [BL1 B1]. destruct (B1 l) as (p & p' & G1 & G2 & G3); [lia|].
  rewrite H1 in G1; inversion G1; subst p.
  rewrite (C1 l o p' Hl H1 G2 f Hp).
  apply (C2 l p' o'' ); auto.
  rewrite G3; exact Hp.
Qed.

Lemma Pres_weaken : forall CT mt sc n h h', ro_scope mt -> ro_scope sc -> method_scope_subtype sc mt ->
  Pres CT sc n h h' -> Pres CT mt n h h'.
Proof.
  intros CT mt sc n h h' Hmt Hsc Hsub [A [B C]]. unfold Pres. split; [exact A|]. split; [exact B|].
  intros l o o' Hl H1 H2 f Hp. eapply C; eauto.
  destruct Hmt as [Hm|Hm]; destruct Hsc as [Hs|Hs]; subst; simpl in *; auto;
    inversion Hsub.
Qed.

Lemma Grow_muttype : forall h h' l, Grow h h' -> l < length h -> r_muttype h' l = r_muttype h l.
Proof.
  intros h h' l [_ G] Hl. destruct (G l Hl) as (o & o' & H1 & H2 & H3).
  unfold r_muttype. rewrite H1; rewrite H2. rewrite H3. reflexivity.
Qed.

Lemma Frz_refl : forall CT m h, Frz CT m h h.
Proof.
  intros CT m h l o o' kk fdef Hl H1 H2 _ _. rewrite H1 in H2; inversion H2; subst. left; reflexivity.
Qed.

Lemma Frz_mono : forall CT m m' h h', m' <= m -> Frz CT m h h' -> Frz CT m' h h'.
Proof.
  intros CT m m' h h' Hm F l o o' kk fdef Hl. eapply F; eauto. lia.
Qed.

Lemma Frz_trans : forall CT m h h1 h2, Grow h h1 -> Frz CT m h h1 -> Frz CT m h1 h2 -> Frz CT m h h2.
Proof.
  intros CT m h h1 h2 [GL G] F1 F2 l o o2 kk fdef Hl Ho Ho2 Hfl Hmut.
  assert (Hlh : l < length h) by (apply nth_error_Some; unfold runtime_getObj in Ho; rewrite Ho; discriminate).
  destruct (G l Hlh) as (p & p1 & G1 & G2 & G3).
  rewrite Ho in G1; inversion G1; subst p.
  assert (Hfl1 : FieldLookup CT (rctype (rt_type p1)) kk fdef) by (rewrite G3; exact Hfl).
  destruct (F1 l o p1 kk fdef Hl Ho G2 Hfl Hmut) as [E1|E1];
  destruct (F2 l p1 o2 kk fdef Hl G2 Ho2 Hfl1 Hmut) as [E2|E2].
  - left. rewrite E1; exact E2.
  - right; exact E2.
  - right. unfold getVal in *. rewrite <- E2. exact E1.
  - right; exact E2.
Qed.


Definition adapt_q (r : q_r) (x : q) : q := vpa_mutability_runtime r x.

Definition rq_agrees (CT : class_table) (r : q_r) (c : class_name) : Prop :=
  exists qc, bound CT c = Some qc /\ vpa_mutability_runtime_bound_agree r qc = true.

Lemma wf_ct_class : forall CT C def,
  wf_class_table CT -> find_class CT C = Some def -> wf_class CT def.
Proof.
  intros CT C def Hwf Hf.
  destruct Hwf as [Hall _].
  rewrite Forall_forall in Hall. apply Hall.
  unfold find_class, gget in Hf. eapply nth_error_In; eauto.
Qed.

Lemma st_cni : forall CT C def, wf_class_table CT -> find_class CT C = Some def ->
  cname (signature def) = C.
Proof.
  intros CT C def Hwf Hf.
  destruct Hwf as [_ [_ [_ H]]]. eauto.
Qed.

Lemma st_find_class_of_find : forall CT C m md, FindMethodWithName CT C m md ->
  exists def, find_class CT C = Some def.
Proof. intros CT C m md H; inversion H; eauto. Qed.

Lemma st_find_name : forall CT C m md, FindMethodWithName CT C m md ->
  mname (msignature md) = m.
Proof.
  intros CT C m md H; induction H; auto.
  subst. unfold gget_method in Hget_method.
  apply find_some in Hget_method as [_ Hb].
  unfold eq_method_name in Hb. apply Nat.eqb_eq in Hb. exact Hb.
Qed.

Lemma find_method_wf : forall CT c m md,
  wf_class_table CT -> FindMethodWithName CT c m md ->
  exists C', bsub CT c C' /\ wf_method CT C' md.
Proof.
  intros CT c m md Hwf H; induction H.
  - subst.
    pose proof (wf_ct_class _ _ _ Hwf Hfind) as Hc.
    pose proof (st_cni _ _ _ Hwf Hfind) as Hn.
    unfold gget_method in Hget_method.
    apply find_some in Hget_method as [Hin _].
    inversion Hc; subst.
    + rewrite Hno_methods in Hin. destruct Hin.
    + match goal with Hx : _ /\ _ |- _ => destruct Hx as [_ [Hm _]] end.
      exists (cname (signature def)). split; [left; reflexivity|].
      rewrite Forall_forall in Hm.
      exact (Hm _ Hin).
  - subst.
    destruct (st_find_class_of_find _ _ _ _ H) as [pdef Hpf].
    destruct (IHFindMethodWithName Hwf) as (C1 & Hb & Hw).
    exists C1. split; [|exact Hw].
    eapply bsub_trans; [|exact Hb].
    right. apply base_extends.
    + apply nth_error_Some. unfold find_class, gget in Hfind. rewrite Hfind. discriminate.
    + apply nth_error_Some. unfold find_class, gget in Hpf. rewrite Hpf. discriminate.
    + unfold parent_lookup. rewrite Hfind. exact Hsuper.
Qed.

Lemma obj_rq_agrees : forall CT h l o,
  wf_heap CT h -> runtime_getObj h l = Some o ->
  rq_agrees CT (rqtype (rt_type o)) (rctype (rt_type o)).
Proof.
  intros CT h l o Hwf Ho.
  assert (Hl : l < length h) by (apply nth_error_Some; unfold runtime_getObj in Ho; rewrite Ho; discriminate).
  pose proof (Hwf l Hl) as W. unfold wf_obj in W. rewrite Ho in W.
  destruct W as [W _]. unfold wf_rtypeuse in W.
  destruct (bound CT (rctype (rt_type o))) as [qc|] eqn:Hb; [|contradiction].
  exists qc. split; [exact Hb|]. destruct W as [_ W]. exact W.
Qed.

Lemma new_facts : forall CT C consig,
  wf_class_table CT -> constructor_sig_lookup CT C = Some consig ->
  exists flds,
    bound CT C = Some (cqualifier consig) /\ CollectFields CT C flds /\
    length (cparams consig) = length flds /\
    Forall2 (fun P fd =>
      qualified_type_subtype CT (vpa_mutability_constructor_param (cqualifier consig) P)
        {| sqtype := vpa_mutability_constructor_fld (cqualifier consig) (mutability (ftype fd));
           sctype := f_base_type (ftype fd) |})
      (cparams consig) flds.
Proof.
  intros CT C consig Hwf Hl.
  unfold constructor_sig_lookup, constructor_def_lookup in Hl.
  destruct (find_class CT C) as [def|] eqn:Hf; [|discriminate].
  inversion Hl; subst consig; clear Hl.
  pose proof (wf_ct_class _ _ _ Hwf Hf) as Hc.
  pose proof (st_cni _ _ _ Hwf Hf) as Hn.
  inversion Hc; subst.
  - destruct Hwf_ctor as (_ & _ & Hb & Hp & Hcf).
    exists []. rewrite Hp. simpl. split; [|split; [exact Hcf|split; [reflexivity|constructor]]].
    symmetry; exact Hb.
  - match goal with Hx : _ /\ _ |- _ => destruct Hx as [Hctor _] end.
    destruct Hctor as (Hb & _ & flds & Hcf & Hlen & HF).
    exists flds. repeat split; auto.
Qed.

(* ---------------- dispatch ---------------- *)

Lemma st_adapt_mono : forall r x y, qleq x y -> qleq (adapt_q r x) (adapt_q r y).
Proof.
  intros r x y; destruct r, x, y; unfold qleq, adapt_q; simpl; intuition congruence.
Qed.

Lemma st_adapt_idem : forall r x, adapt_q r (adapt_q r x) = adapt_q r x.
Proof. intros r x; destruct r, x; reflexivity. Qed.

(* covariant composition (return types) *)
Lemma st_comp_cov : forall r a b c,
  (qleq a b \/ qleq a (adapt_q r b)) -> (qleq b c \/ qleq b (adapt_q r c)) ->
  (qleq a c \/ qleq a (adapt_q r c)).
Proof.
  intros r a b c [H1|H1] [H2|H2].
  - left; eapply qleq_trans; eauto.
  - right; eapply qleq_trans; eauto.
  - right; eapply qleq_trans; [exact H1|]. apply st_adapt_mono; auto.
  - right; eapply qleq_trans; [exact H1|]. pose proof (st_adapt_mono r _ _ H2) as H3.
    rewrite st_adapt_idem in H3. exact H3.
Qed.

(* contravariant composition (params, receiver) *)
Lemma st_comp_contra : forall r a b c,
  (qleq a b \/ qleq (adapt_q r a) b) -> (qleq b c \/ qleq (adapt_q r b) c) ->
  (qleq a c \/ qleq (adapt_q r a) c).
Proof.
  intros r a b c [H1|H1] [H2|H2].
  - left; eapply qleq_trans; eauto.
  - right; eapply qleq_trans; [|exact H2]. apply st_adapt_mono; auto.
  - right; eapply qleq_trans; eauto.
  - right; eapply qleq_trans; [|exact H2]. pose proof (st_adapt_mono r _ _ H1) as H3.
    rewrite st_adapt_idem in H3. exact H3.
Qed.

Definition st_rel (CT : class_table) (r : q_r) (mc md : method_def) : Prop :=
  mscope (msignature mc) = mscope (msignature md) /\
  bsub CT (sctype (mret (msignature mc))) (sctype (mret (msignature md))) /\
  (qleq (sqtype (mret (msignature mc))) (sqtype (mret (msignature md))) \/
   qleq (sqtype (mret (msignature mc))) (adapt_q r (sqtype (mret (msignature md))))) /\
  Forall2 (fun ps pd => bsub CT (sctype ps) (sctype pd) /\
             (qleq (sqtype ps) (sqtype pd) \/ qleq (adapt_q r (sqtype ps)) (sqtype pd)))
          (mparams (msignature md)) (mparams (msignature mc)) /\
  (qleq (sqtype (mreceiver (msignature md))) (sqtype (mreceiver (msignature mc))) \/
   qleq (adapt_q r (sqtype (mreceiver (msignature md)))) (sqtype (mreceiver (msignature mc)))).

Lemma st_forall2_comp : forall {A B C : Type} (R : A -> B -> Prop) (S : B -> C -> Prop)
  (T : A -> C -> Prop) l1 l2 l3,
  (forall a b c, R a b -> S b c -> T a c) ->
  Forall2 R l1 l2 -> Forall2 S l2 l3 -> Forall2 T l1 l3.
Proof.
  intros A B C R S T l1 l2 l3 Hc H1; revert l3; induction H1; intros l3 H2.
  - inversion H2; constructor.
  - inversion H2; subst. constructor; eauto.
Qed.

Lemma st_forall2_refl : forall {A : Type} (R : A -> A -> Prop) l,
  (forall a, R a a) -> Forall2 R l l.
Proof. intros A R l H; induction l; constructor; auto. Qed.

Lemma st_rel_refl : forall CT r md, st_rel CT r md md.
Proof.
  intros CT r md. unfold st_rel, bsub, qleq.
  split; [reflexivity|]. split; [left; reflexivity|]. split; [left; left; reflexivity|]. split.
  - apply st_forall2_refl. intros a. split; [left; reflexivity|]. left; left; reflexivity.
  - left; left; reflexivity.
Qed.

Lemma st_rel_trans : forall CT r a b c,
  st_rel CT r a b -> st_rel CT r b c -> st_rel CT r a c.
Proof.
  intros CT r a b c (S1 & B1 & R1 & P1 & V1) (S2 & B2 & R2 & P2 & V2).
  unfold st_rel. split; [congruence|]. split; [eapply bsub_trans; eauto|].
  split; [eapply st_comp_cov; eauto|]. split.
  - eapply st_forall2_comp; [|exact P2|exact P1].
    intros x y z [Bxy Qxy] [Byz Qyz]. split; [eapply bsub_trans; eauto|].
    eapply st_comp_contra; eauto.
  - eapply st_comp_contra; eauto.
Qed.

Lemma st_override_cases : forall r qc, vpa_mutability_runtime_bound_agree r qc = true ->
  (forall x, vpa_mutability_qq_abstract_state (qc2q qc) x = x) \/
  (forall x, vpa_mutability_qq_abstract_state (qc2q qc) x = adapt_q r x).
Proof.
  intros r qc H; destruct r, qc; simpl in H; try discriminate;
    [right|left|right|left]; intros x; destruct x; reflexivity.
Qed.

Lemma st_rel_override : forall CT r qc mc md,
  vpa_mutability_runtime_bound_agree r qc = true ->
  method_override_compatible CT qc (msignature mc) (msignature md) ->
  st_rel CT r mc md.
Proof.
  intros CT r qc mc md Hag (Hn & Hs & Hret & Hpar & Hrec).
  unfold vpa_mutability_override in *.
  destruct (st_override_cases r qc Hag) as [E|E].
  - unfold st_rel. split; [exact Hs|].
    apply qts_facts in Hret as [Hq Hb]. simpl in *.
    rewrite E in Hq.
    split; [exact Hb|]. split; [left; exact Hq|]. split.
    + revert Hpar. generalize (mparams (msignature md)) (mparams (msignature mc)).
      intros l1 l2 H. induction H; constructor; [|exact IHForall2].
      apply qts_facts in H as [Hq' Hb']. simpl in *. rewrite E in Hq'.
      split; [exact Hb'|]. left; exact Hq'.
    + simpl in Hrec. apply q_subtype_qleq in Hrec. rewrite E in Hrec. left; exact Hrec.
  - unfold st_rel. split; [exact Hs|].
    apply qts_facts in Hret as [Hq Hb]. simpl in *.
    rewrite E in Hq.
    split; [exact Hb|]. split; [right; exact Hq|]. split.
    + revert Hpar. generalize (mparams (msignature md)) (mparams (msignature mc)).
      intros l1 l2 H. induction H; constructor; [|exact IHForall2].
      apply qts_facts in H as [Hq' Hb']. simpl in *. rewrite E in Hq'.
      split; [exact Hb'|]. right; exact Hq'.
    + simpl in Hrec. apply q_subtype_qleq in Hrec. rewrite E in Hrec. right; exact Hrec.
Qed.

Lemma st_bound_parent : forall CT c d qc, wf_class_table CT -> parent_lookup CT c = Some d ->
  d < dom CT -> bound CT c = Some qc ->
  exists qd, bound CT d = Some qd /\ (qc = qd \/ qd = RDM_c).
Proof.
  intros CT c d qc Hwf Hp Hd Hb.
  unfold parent_lookup in Hp.
  destruct (find_class CT c) as [def|] eqn:Hf; [|discriminate].
  unfold bound in Hb. rewrite Hf in Hb. inversion Hb; subst qc; clear Hb.
  pose proof (wf_ct_class _ _ _ Hwf Hf) as Hc.
  assert (Hbd : exists qd, bound CT d = Some qd).
  { unfold bound, find_class, gget.
    assert (Hs : nth_error CT d <> None) by (apply nth_error_Some; exact Hd).
    destruct (nth_error CT d) as [dd|]; [eexists; reflexivity | congruence]. }
  destruct Hbd as [qd Hqd].
  exists qd. split; [exact Hqd|].
  inversion Hc; subst.
  - congruence.
  - match goal with Hx : _ /\ _ |- _ => destruct Hx as (_ & _ & _ & Hm) end.
    rewrite Hp in Hsuper. inversion Hsuper; subst.
    rewrite Hqd in Hm. destruct Hm as (fs & _ & Hq & _). exact Hq.
Qed.

Lemma st_agree_parent : forall CT r c d, wf_class_table CT -> base_subtype CT c d ->
  rq_agrees CT r c -> rq_agrees CT r d.
Proof.
  intros CT r c d Hwf H; induction H; intros Ha.
  - exact Ha.
  - eauto.
  - destruct Ha as (qc & Hb & Hag).
    destruct (st_bound_parent _ _ _ _ Hwf Hparent Hdom_D Hb) as (qd & Hbd & [E|E]).
    + subst. exists qd; auto.
    + subst. exists RDM_c. split; auto. destruct r; reflexivity.
Qed.

Lemma st_find_down : forall CT c d, base_subtype CT c d -> forall m md,
  FindMethodWithName CT d m md -> exists md', FindMethodWithName CT c m md'.
Proof.
  intros CT c d H; induction H; intros m md Hf.
  - eauto.
  - destruct (IHbase_subtype2 _ _ Hf) as [md1 H1]. eauto.
  - unfold parent_lookup in Hparent.
    destruct (find_class CT C) as [def|] eqn:Hfc; [|discriminate].
    destruct (gget_method (methods (body def)) m) as [mm|] eqn:Hg.
    + eexists; eapply FOM_Here; eauto.
    + eexists; eapply FOM_Super; eauto.
Qed.

Lemma st_main : forall CT r, wf_class_table CT -> forall c d, base_subtype CT c d ->
  forall m mdd, FindMethodWithName CT d m mdd ->
  forall mdc, FindMethodWithName CT c m mdc -> rq_agrees CT r c ->
  st_rel CT r mdc mdd.
Proof.
  intros CT r Hwf c d H; induction H as [CT C Hdom0 | CT C D E Hsub1 IHbase_subtype1 Hsub2 IHbase_subtype2 | CT C D Hdom_C Hdom_D Hparent]; intros m mdd Hfd mdc Hfc Ha.
  - assert (mdc = mdd) by (eapply find_det; eauto). subst. apply st_rel_refl.
  - destruct (st_find_down _ _ _ Hsub2 _ _ Hfd) as [mdm Hfm].
    eapply st_rel_trans.
    + eapply IHbase_subtype1; eauto.
    + eapply IHbase_subtype2; eauto. eapply st_agree_parent; eauto.
  - unfold parent_lookup in Hparent.
    destruct (find_class CT C) as [def|] eqn:Hf; [|discriminate].
    inversion Hfc; subst.
    + (* defined in C *)
      rewrite Hf in Hfind; inversion Hfind; subst def0; clear Hfind.
      pose proof (wf_ct_class _ _ _ Hwf Hf) as Hc.
      pose proof (st_cni _ _ _ Hwf Hf) as Hn.
      unfold gget_method in Hget_method.
      pose proof Hget_method as Hg. apply find_some in Hg as [Hin _].
      assert (Hnm : mname (msignature mdc) = m) by (eapply st_find_name; eapply FOM_Here; eauto).
      destruct Ha as (qc & Hb & Hag).
      inversion Hc; subst.
      * rewrite Hno_methods in Hin. destruct Hin.
      * match goal with Hx : _ /\ _ |- _ => destruct Hx as [_ [Hm _]] end.
        rewrite Forall_forall in Hm.
        pose proof (Hm _ Hin) as Hw.
        destruct Hw as (_ & sΓ' & mbt & _ & _ & _ & _ & Hov & _).
        eapply st_rel_override; [exact Hag|].
        eapply Hov; [exact Hf|exact Hsuper|exact Hb|].
        rewrite Hparent in Hsuper. inversion Hsuper; subst. exact Hfd.
    + (* inherited *)
      rewrite Hf in Hfind; inversion Hfind; subst def0; clear Hfind.
      rewrite Hparent in Hsuper; inversion Hsuper; subst.
      assert (mdc = mdd) by (eapply find_det; eauto). subst. apply st_rel_refl.
Qed.

Lemma dispatch_facts : forall CT cy Cs m md_s md' r,
  wf_class_table CT -> bsub CT cy Cs ->
  FindMethodWithName CT Cs m md_s -> FindMethodWithName CT cy m md' -> rq_agrees CT r cy ->
  mscope (msignature md') = mscope (msignature md_s) /\
  bsub CT (sctype (mret (msignature md'))) (sctype (mret (msignature md_s))) /\
  (qleq (sqtype (mret (msignature md'))) (sqtype (mret (msignature md_s))) \/
   qleq (sqtype (mret (msignature md'))) (adapt_q r (sqtype (mret (msignature md_s))))) /\
  Forall2 (fun ps pd => bsub CT (sctype ps) (sctype pd) /\
             (qleq (sqtype ps) (sqtype pd) \/ qleq (adapt_q r (sqtype ps)) (sqtype pd)))
          (mparams (msignature md_s)) (mparams (msignature md')) /\
  (qleq (sqtype (mreceiver (msignature md_s))) (sqtype (mreceiver (msignature md'))) \/
   qleq (adapt_q r (sqtype (mreceiver (msignature md_s)))) (sqtype (mreceiver (msignature md'))))
  .
Proof.
  intros CT cy Cs m md_s md' r Hwf [E|Hb] Hs Hc Ha.
  - subst. assert (md' = md_s) by (eapply find_det; eauto). subst.
    apply st_rel_refl.
  - eapply st_main; eauto.
Qed.


(* ---------- list helpers ---------- *)
Lemma la_update_length : forall (X : Type) n (v : X) l, length (update n v l) = length l.
Proof.
  intros X n v l. revert n. induction l; intros n; [destruct n; reflexivity|].
  destruct n; simpl; [reflexivity|]. rewrite IHl. reflexivity.
Qed.

Lemma la_nth_update_eq : forall (X : Type) n (v : X) l, n < length l -> nth_error (update n v l) n = Some v.
Proof.
  intros X n v l. revert n. induction l; intros n H; simpl in H; [lia|].
  destruct n; simpl; [reflexivity|]. apply IHl. lia.
Qed.

Lemma la_nth_update_neq : forall (X : Type) n i (v : X) l, i <> n -> nth_error (update n v l) i = nth_error l i.
Proof.
  intros X n i v l. revert n i. induction l; intros n i H; [destruct n; destruct i; reflexivity|].
  destruct n; destruct i; simpl; try reflexivity; [congruence|].
  apply IHl. congruence.
Qed.

Lemma la_Forall_update : forall (X : Type) (P : X -> Prop) n v l, Forall P l -> P v -> Forall P (update n v l).
Proof.
  intros X P n v l H. revert n. induction H; intros n Hv; [destruct n; constructor|]; simpl.
  destruct n; constructor; auto.
Qed.

Lemma la_this_update : forall x v l, x <> 0 -> get_this_var_mapping (update x v l) = get_this_var_mapping l.
Proof.
  intros x v l H. destruct l; [destruct x; reflexivity|]. destruct x; [congruence|]. reflexivity.
Qed.

Lemma la_this_app : forall l (v : value), l <> [] -> get_this_var_mapping (l ++ [v]) = get_this_var_mapping l.
Proof. intros l v H. destruct l; [congruence|]. reflexivity. Qed.

Lemma la_forall2_nth : forall (A B : Type) (P : A -> B -> Prop) l1 l2 k x,
  Forall2 P l1 l2 -> nth_error l1 k = Some x -> exists y, nth_error l2 k = Some y /\ P x y.
Proof.
  intros A0 B P l1 l2 k x H. revert k. induction H; intros k Hk; [destruct k; discriminate|].
  destruct k; simpl in Hk.
  - inversion Hk; subst. exists y; split; auto.
  - destruct (IHForall2 k Hk) as (y' & E & Hp). exists y'; split; auto.
Qed.

(* ---------- qualifier facts ---------- *)
Lemma la_qtc_mono : forall rq qe qx qc, qleq qe qx ->
  qualifier_typable_context rq qe qc -> qualifier_typable_context rq qx qc.
Proof.
  intros rq qe qx qc H. unfold qleq in H.
  destruct H as [H|[H|H]]; subst; auto.
  - destruct rq, qc; simpl; auto.
  - destruct rq, qc; simpl; intros [].
Qed.

Lemma la_qtc_field : forall rqo rq1 q qc mf,
  qualifier_typable_context rqo q qc ->
  qualifier_typable_heap rq1 (vpa_mutability_rec_fld rqo mf) ->
  qualifier_typable_context rq1 (vpa_mutability_stype_fld_readonly_state q mf) qc.
Proof.
  intros rqo rq1 q qc mf. destruct rqo, rq1, qc, q, mf; simpl; intuition.
Qed.

Lemma la_bsub_base : forall CT c d e, base_subtype CT c d -> bsub CT d e -> base_subtype CT c e.
Proof. intros CT c d e H [->|H2]; [exact H|eapply base_trans; eauto]. Qed.

Lemma la_typable_mono : forall CT h l Te Tx qc,
  qualified_type_subtype CT Te Tx -> wf_r_typable CT h l Te qc -> wf_r_typable CT h l Tx qc.
Proof.
  intros CT h l Te Tx qc Hs Ht. destruct (qts_facts _ _ _ Hs) as [Hq Hb].
  unfold wf_r_typable in *. destruct (r_type h l) as [rqt|]; [|exact Ht].
  destruct Ht as [H1 H2]. split.
  - eapply la_bsub_base; eauto.
  - eapply la_qtc_mono; eauto.
Qed.

(* ---------- ghost predicate ---------- *)
Definition la_gq (k : nat) (lab : Lab) (t : Loc) (q0 : q) (l : Loc) : Prop :=
  match q0 with
  | Mut => lab l = k
  | RDM => lab l = lab t
  | _ => True
  end.

Lemma la_gq_mono : forall CT k lab t Te Tx l qc h,
  qualified_type_subtype CT Te Tx -> wf_r_typable CT h l Te qc -> la_gq k lab t (sqtype Te) l ->
  la_gq k lab t (sqtype Tx) l.
Proof.
  intros CT k lab t Te Tx l qc h Hs Ht Hg. destruct (qts_facts _ _ _ Hs) as [Hq _].
  unfold wf_r_typable in Ht. destruct (r_type h l) as [rqt|]; [|contradiction].
  destruct Ht as [_ Hq2].
  unfold qleq in Hq. destruct Hq as [E|[E|E]].
  - rewrite <- E; exact Hg.
  - rewrite E; exact I.
  - rewrite E in Hq2. destruct (rqtype rqt), qc; simpl in Hq2; contradiction.
Qed.

Lemma la_mutf : forall h n m k lab t l0 l1, lab_ok h n m k lab -> lab l0 = k ->
  (m <= l0 -> lab l1 = lab l0 \/ r_muttype h l0 = Some Imm_r \/ (lab l0 = lab t /\ lab l1 = k)) ->
  lab l1 = k.
Proof.
  intros h n m k lab t l0 l1 [Hk1 Hall] Hl0 H.
  destruct (Hall l0) as (_ & Hnz & Hm).
  assert (Hmm : m <= l0) by (apply Hm; exact Hl0).
  assert (Hne : lab l0 <> 0) by lia.
  destruct (Hnz Hne) as (_ & _ & Hmu).
  destruct (H Hmm) as [E|[E|[E1 E2]]].
  - lia.
  - rewrite Hmu in E. discriminate.
  - exact E2.
Qed.


(* ---------- field read soundness ---------- *)
Lemma la_obj_lt : forall h l o, runtime_getObj h l = Some o -> l < length h.
Proof. intros h l o H. apply nth_error_Some. unfold runtime_getObj in H. rewrite H. discriminate. Qed.

Lemma la_field_sound : forall CT h l0 o T f fDef qctx l1,
  wf_heap CT h -> runtime_getObj h l0 = Some o -> wf_r_typable CT h l0 T qctx ->
  FieldLookup CT (sctype T) f fDef -> getVal (fields_map o) f = Some (Iot l1) ->
  FieldLookup CT (rctype (rt_type o)) f fDef /\
  wf_r_typable CT h l1
    {| sqtype := vpa_mutability_stype_fld_readonly_state (sqtype T) (mutability (ftype fDef));
       sctype := f_base_type (ftype fDef) |} qctx.
Proof.
  intros CT h l0 o T f fDef qctx l1 Hwf Ho Ht Hfl Hget.
  pose proof (Hwf l0 (la_obj_lt _ _ _ Ho)) as W. unfold wf_obj in W. rewrite Ho in W.
  destruct W as [_ [fds [Hcf [Hlen Hf2]]]].
  unfold wf_r_typable in Ht. unfold r_type in Ht. rewrite Ho in Ht. simpl in Ht.
  destruct Ht as [Hb Hq].
  destruct (la_forall2_nth _ _ _ _ _ _ _ Hf2 Hget) as (fd & Hfd & Hp).
  assert (Hfl' : FieldLookup CT (rctype (rt_type o)) f fd).
  { econstructor; [exact Hcf|]. exact Hfd. }
  assert (Hfl2 : FieldLookup CT (rctype (rt_type o)) f fDef).
  { eapply fl_inherit; [right; exact Hb|exact Hcf|exact Hfl]. }
  assert (fd = fDef) by (eapply fl_det; eauto). subst fd.
  split; [exact Hfl2|].
  simpl in Hp. destruct (runtime_getObj h l1) as [o1|] eqn:Eo1; [|contradiction].
  destruct Hp as (rqt & Hr & Hb1 & Hq1).
  unfold wf_r_typable. rewrite Hr. simpl. split; [exact Hb1|].
  eapply la_qtc_field; eauto.
Qed.

(* ---------- expression soundness ---------- *)
Lemma la_expr_sound : forall CT sΓ rΓ h mt e Te v n m k lab t qctx,
  wf_r_config CT sΓ rΓ h -> lab_ok h n m k lab -> frame_lab sΓ rΓ k t lab -> heap_lab CT h m k t lab ->
  ro_scope mt -> expr_has_type CT sΓ mt e Te -> eval_expr CT rΓ h e v OK rΓ h ->
  r_muttype h t = Some qctx ->
  match v with
  | Null_a => True
  | Iot l => wf_r_typable CT h l Te qctx /\ la_gq k lab t (sqtype Te) l
  end.
Proof.
  intros CT sΓ rΓ h mt e Te v n m k lab t qctx Hwf Hok Hfl Hhl Hmt Hty Hev Hq.
  destruct Hfl as [Ht Hf].
  inversion Hev; subst; clear Hev.
  - exact I.
  - inversion Hty; subst.
    destruct Hwf as (_ & _ & _ & _ & Hlen & Hlast).
    pose proof (Hlast t qctx Ht Hq) as Hl.
    assert (Hi : x < length sΓ) by (apply nth_error_Some; unfold static_getType in Hget; rewrite Hget; discriminate).
    specialize (Hl x Hi _ Hget). rewrite Hval in Hl.
    destruct v as [|l]; [exact I|].
    split; [exact Hl|].
    exact (Hf x _ l Hget Hval).
  - inversion Hty; subst.
    { exfalso. destruct Hmt0 as [E|E]; subst; destruct Hmt as [E|E]; discriminate. }
    destruct Hwf as (_ & Hwh & _ & _ & Hlen & Hlast).
    pose proof (Hlast t qctx Ht Hq) as Hl.
    assert (Hi : x < length sΓ) by (apply nth_error_Some; unfold static_getType in Hget_x; rewrite Hget_x; discriminate).
    specialize (Hl x Hi _ Hget_x). rewrite Hval in Hl.
    destruct v as [|l1]; [exact I|].
    destruct (la_field_sound _ _ _ _ _ _ _ _ _ Hwh Hobj Hl Hfld_def Hfield) as [Hfl Hty1].
    split; [exact Hty1|].
    pose proof (Hf x _ v0 Hget_x Hval) as Hg.
    destruct (Hhl _ _ _ _ _ Hobj Hfield Hfl) as (h1 & h2).
    simpl. unfold la_gq. unfold la_gq in Hg.
    destruct (sqtype T), (mutability (ftype fDef)); simpl in *; try exact I.
    + (* Mut, Mut_f *) eapply la_mutf; [exact Hok|exact Hg|apply h2; reflexivity].
    + (* Mut, RDM_f *) rewrite (h1 eq_refl). exact Hg.
    + (* RDM, RDM_f *) rewrite (h1 eq_refl). exact Hg.
Qed.

(* ---------- case_local ---------- *)
Lemma case_local : forall CT rΓ h T x mt sΓ sΓ',
  ro_scope mt -> runtime_getVal rΓ x = None ->
  stmt_typing CT sΓ mt (SLocal T x) sΓ' ->
  MainP CT mt (SLocal T x) sΓ sΓ' rΓ h (set_vars rΓ (rΓ.(vars) ++ [Null_a])) h.
Proof.
  intros CT rΓ h T x mt sΓ sΓ' Hmt Hx Hty. inversion Hty; subst.
  unfold MainP, Concl; intros n m k lab Hw Hg Hn Hm.
  exists lab.
  assert (Hw' : wf_r_config CT sΓ rΓ h) by exact Hw.
  destruct Hw as (Hct & Hwh & (Hdom & (iot & Hthis & Hlt) & Hfa) & Hsenv & Hlen & Hlast).
  assert (Hne : rΓ.(vars) <> []).
  { intro E. rewrite E in Hdom. simpl in Hdom. lia. }
  assert (Hthis' : get_this_var_mapping (vars (set_vars rΓ (vars rΓ ++ [Null_a]))) = Some iot).
  { simpl. rewrite (la_this_app _ Null_a Hne). exact Hthis. }
  assert (Hsz : forall i, i < length sΓ -> runtime_getVal (set_vars rΓ (vars rΓ ++ [Null_a])) i = runtime_getVal rΓ i).
  { intros i Hi. unfold runtime_getVal. simpl. apply nth_error_app1. lia. }
  split.
  { (* wf_r_config *)
    split; [exact Hct|]. split; [exact Hwh|]. split.
    - split; [simpl; rewrite length_app; simpl; lia|]. split.
      + exists iot. split; [exact Hthis'|exact Hlt].
      + simpl. apply Forall_app. split; [exact Hfa|]. constructor; [exact I|constructor].
    - split.
      + destruct Hsenv as [Hd Hf]. split.
        * rewrite length_app; simpl; lia.
        * apply Forall_app. split; [exact Hf|]. constructor; [exact Hwf_T|constructor].
      + split.
        * simpl. rewrite !length_app; simpl; lia.
        * intros ι qc Hι Hq i Hi sqt Hsqt.
          rewrite length_app in Hi; simpl in Hi.
          destruct (Nat.lt_ge_cases i (length sΓ)) as [Hlt1|Hge].
          -- rewrite (Hsz i Hlt1).
             assert (Hι' : get_this_var_mapping (vars rΓ) = Some ι) by (simpl in Hι; rewrite (la_this_app _ Null_a Hne) in Hι; exact Hι).
             rewrite (nth_error_app1 sΓ [T] Hlt1) in Hsqt.
             exact (Hlast ι qc Hι' Hq i Hlt1 sqt Hsqt).
          -- assert (i = length sΓ) by lia. subst i.
             unfold runtime_getVal. simpl. rewrite Hlen. rewrite (nth_error_app2 (vars rΓ) [Null_a] (le_n (length (vars rΓ)))).
             rewrite Nat.sub_diag. simpl. exact I. }
  split.
  { (* GInv *)
    destruct Hg as (Hok & t1 & (Ht & Hf) & Hhl).
    split; [exact Hok|]. exists t1. split; [|exact Hhl].
    split; [simpl; rewrite (la_this_app _ Null_a Hne); exact Ht|].
    intros i T0 l Hs Hr.
    assert (Hi : i < length sΓ).
    { destruct (Nat.lt_ge_cases i (length sΓ)) as [H1|H1]; [exact H1|].
      exfalso. unfold static_getType in Hs. rewrite (nth_error_app2 sΓ [T] H1) in Hs.
      unfold runtime_getVal in Hr. simpl in Hr. rewrite (nth_error_app2 (vars rΓ) [Null_a] (ltac:(lia) : length (vars rΓ) <= i)) in Hr.
      rewrite <- Hlen in Hr.
      destruct (i - length sΓ); simpl in Hr; [discriminate|destruct n0; discriminate]. }
    apply (Hf i T0 l); [|rewrite <- (Hsz i Hi); exact Hr].
    unfold static_getType in *. rewrite (nth_error_app1 sΓ [T] Hi) in Hs. exact Hs. }
  split; [apply Pres_refl; exact Hn|].
  split; [auto|]. apply Frz_refl.
Qed.

(* ---------- case_assign ---------- *)
Lemma case_assign : forall CT rΓ h x e v1 v2 mt sΓ sΓ',
  ro_scope mt -> runtime_getVal rΓ x = Some v1 -> eval_expr CT rΓ h e v2 OK rΓ h ->
  stmt_typing CT sΓ mt (SVarAss x e) sΓ' ->
  MainP CT mt (SVarAss x e) sΓ sΓ' rΓ h (set_vars rΓ (update x v2 rΓ.(vars))) h.
Proof.
  intros CT rΓ h x e v1 v2 mt sΓ sΓ' Hmt Hx Hev Hty. inversion Hty; subst. try rename sΓ' into sΓ.
  unfold MainP, Concl; intros n m k lab Hw Hg Hn Hm.
  exists lab.
  assert (Hw' : wf_r_config CT sΓ rΓ h) by exact Hw.
  destruct Hw as (Hct & Hwh & (Hdom & (iot & Hthis0 & Hlt) & Hfa) & Hsenv & Hlen & Hlast).
  destruct Hg as (Hok & t1 & (Ht & Hf) & Hhl).
  assert (Hit : t1 = iot) by congruence. subst t1.
  assert (Hne : rΓ.(vars) <> []).
  { intro E. rewrite E in Hdom. simpl in Hdom. lia. }
  assert (Hxl : x < length (vars rΓ)).
  { apply nth_error_Some. unfold runtime_getVal in Hx. rewrite Hx. discriminate. }
  assert (Hthis' : get_this_var_mapping (vars (set_vars rΓ (update x v2 (vars rΓ)))) = Some iot).
  { simpl. rewrite la_this_update; auto. }
  destruct (runtime_getObj h iot) as [oi|] eqn:Eoi; [|exfalso; apply nth_error_None in Eoi; unfold runtime_getObj in Eoi; lia].
  assert (Hqc : r_muttype h iot = Some (rqtype (rt_type oi))) by (unfold r_muttype; rewrite Eoi; reflexivity).
  pose proof (la_expr_sound CT sΓ rΓ h mt e Te v2 n m k lab iot (rqtype (rt_type oi)) Hw' Hok
                (conj Ht Hf) Hhl Hmt Htype_e Hev Hqc) as Hs.
  assert (Hv2 : match v2 with Null_a => True | Iot l => wf_r_typable CT h l Tx (rqtype (rt_type oi)) /\ la_gq k lab iot (sqtype Tx) l end).
  { destruct v2 as [|l]; [exact I|]. destruct Hs as [H1 H2]. split.
    - eapply la_typable_mono; eauto.
    - eapply la_gq_mono; eauto. }
  assert (Hsz : forall i, i <> x -> runtime_getVal (set_vars rΓ (update x v2 (vars rΓ))) i = runtime_getVal rΓ i).
  { intros i Hi. unfold runtime_getVal. simpl. apply la_nth_update_neq. exact Hi. }
  assert (Hsx : runtime_getVal (set_vars rΓ (update x v2 (vars rΓ))) x = Some v2).
  { unfold runtime_getVal. simpl. apply la_nth_update_eq. exact Hxl. }
  split.
  { (* wf_r_config *)
    split; [exact Hct|]. split; [exact Hwh|]. split.
    - split; [simpl; rewrite la_update_length; exact Hdom|]. split.
      + exists iot. split; [exact Hthis'|exact Hlt].
      + simpl. apply la_Forall_update; [exact Hfa|].
        destruct v2 as [|l]; [exact I|]. destruct Hv2 as [Hv2 _].
        unfold wf_r_typable, r_type in Hv2. destruct (runtime_getObj h l) as [ol|]; [exact I|contradiction].
    - split; [exact Hsenv|]. split.
      + simpl. rewrite la_update_length. exact Hlen.
      + intros ι qc Hι Hq i Hi sqt Hsqt.
        assert (Hι' : get_this_var_mapping (vars rΓ) = Some ι) by (simpl in Hι; rewrite la_this_update in Hι; auto).
        assert (Hιe : ι = iot) by congruence. subst ι.
        assert (qc = rqtype (rt_type oi)) by congruence. subst qc.
        destruct (Nat.eq_dec i x) as [->|Hneq].
        * rewrite Hsx. destruct v2 as [|l]; [exact I|].
          destruct Hv2 as [Hv2 _].
          assert (sqt = Tx) by (unfold static_getType in Hget_x; congruence). subst sqt. exact Hv2.
        * rewrite (Hsz i Hneq). exact (Hlast iot _ Hι' Hq i Hi sqt Hsqt). }
  split.
  { (* GInv *)
    split; [exact Hok|]. exists iot. split; [|exact Hhl].
    split; [exact Hthis'|].
    intros i T0 l Hs0 Hr.
    destruct (Nat.eq_dec i x) as [->|Hneq].
    - rewrite Hsx in Hr. inversion Hr; subst v2.
      assert (T0 = Tx) by (unfold static_getType in *; congruence). subst T0.
      destruct Hv2 as [_ Hv2]. exact Hv2.
    - rewrite (Hsz i Hneq) in Hr. exact (Hf i T0 l Hs0 Hr). }
  split; [apply Pres_refl; exact Hn|].
  split; [auto|]. apply Frz_refl.
Qed.


(* ---------- finite qualifier facts ---------- *)
Definition fw_qle (x y : q) : Prop := x = Bot \/ y = RO \/ (x = y /\ x <> Lost).

Lemma fw_qts : forall CT A B, qualified_type_subtype CT A B ->
  fw_qle (sqtype A) (sqtype B) /\ bsub CT (sctype A) (sctype B).
Proof.
  intros CT A B H; induction H.
  - split; [|right; auto].
    inversion Hqsub; subst; unfold fw_qle; auto.
  - destruct IHqualified_type_subtype1 as [a1 b1], IHqualified_type_subtype2 as [a2 b2].
    split; [|eapply bsub_trans; eauto].
    unfold fw_qle in *.
    destruct a1 as [E|[E|[E E']]]; [left; exact E| |]; destruct a2 as [F|[F|[F F']]];
      try (right; left; exact F).
    + rewrite E in F; discriminate.
    + right; left; rewrite <- F; exact E.
    + left; rewrite E; exact F.
    + right; right; split; [rewrite E; exact F|exact E'].
  - split; [|left; reflexivity]. unfold fw_qle; right; right; split; auto.
Qed.

Lemma fw_cls : forall rq rqy qctx q1 qT mf,
  qualifier_typable_context rq q1 qctx -> qualifier_typable_context rqy qT qctx ->
  fw_qle qT (vpa_mutability_stype_fld_readonly_state q1 mf) -> (mf = Mut_f \/ mf = RDM_f) ->
  (q1 = Mut /\ qT = Mut /\ rq = Mut_r /\ rqy = Mut_r) \/
  (q1 = RDM /\ qT = RDM /\ mf = RDM_f /\ rq = qctx /\ rqy = qctx) \/
  (q1 = Imm /\ qT = Imm /\ mf = RDM_f /\ rq = Imm_r /\ rqy = Imm_r).
Proof.
  intros rq rqy qctx q1 qT mf H1 H2 H3 H4.
  unfold qualifier_typable_context, fw_qle in *.
  destruct rq, rqy, qctx, q1, qT, mf; simpl in *;
    first [ contradiction | (destruct H4 as [H4|H4]; discriminate H4) | (intuition congruence) ].
Qed.

Lemma fw_heapq : forall rq rqy qctx q1 qT mf,
  qualifier_typable_context rq q1 qctx -> qualifier_typable_context rqy qT qctx ->
  fw_qle qT (vpa_mutability_stype_fld_readonly_state q1 mf) ->
  qualifier_typable_heap rqy (vpa_mutability_rec_fld rq mf).
Proof.
  intros rq rqy qctx q1 qT mf H1 H2 H3.
  unfold qualifier_typable_context, fw_qle in *.
  destruct rq, rqy, qctx, q1, qT, mf; simpl in *;
    first [ contradiction | (intuition congruence) ].
Qed.

(* ---------- ghost table (ownership labels) ---------- *)
Definition fw_fw (lab : Lab) (k : nat) (t : Loc) (qq : q) (l : Loc) : Prop :=
  match qq with
  | Mut => lab l = k
  | RDM => lab l = lab t
  | _ => True
  end.

Lemma fw_ghost : forall (lab : Lab) k t loc_x ly q1 qT mf rq rqy qctx,
  (lab loc_x <> 0 -> rq = Mut_r) -> (lab ly <> 0 -> rqy = Mut_r) ->
  fw_fw lab k t q1 loc_x -> fw_fw lab k t qT ly ->
  qualifier_typable_context rq q1 qctx -> qualifier_typable_context rqy qT qctx ->
  fw_qle qT (vpa_mutability_stype_fld_readonly_state q1 mf) -> (mf = Mut_f \/ mf = RDM_f) ->
  lab ly = lab loc_x /\ (mf = Mut_f -> lab loc_x = k).
Proof.
  intros lab k t loc_x ly q1 qT mf rq rqy qctx Hr1 Hr2 Hq1 HqT C1 C2 Hle Hmf.
  destruct (fw_cls _ _ _ _ _ _ C1 C2 Hle Hmf) as [(E1 & E2 & E3 & E4)|[(E1 & E2 & E3 & E4 & E5)|(E1 & E2 & E3 & E4 & E5)]];
    subst; unfold fw_fw in Hq1, HqT.
  - split; [congruence|]. intros _; exact Hq1.
  - split; [congruence|]. intros H; discriminate H.
  - assert (H1 : lab loc_x = 0).
    { destruct (Nat.eq_dec (lab loc_x) 0) as [H|H]; [exact H|]. specialize (Hr1 H); discriminate. }
    assert (H2 : lab ly = 0).
    { destruct (Nat.eq_dec (lab ly) 0) as [H|H]; [exact H|]. specialize (Hr2 H); discriminate. }
    split; [congruence|]. intros H; discriminate H.
Qed.

(* ---------- update lemmas ---------- *)
Lemma fw_len_update : forall {X : Type} (l : list X) i v, length (update i v l) = length l.
Proof.
  intros X l; induction l as [|a l IH]; intros i v; destruct i; simpl; auto.
Qed.

Lemma fw_nth_update_eq : forall {X : Type} (l : list X) i v, i < length l ->
  nth_error (update i v l) i = Some v.
Proof.
  intros X l; induction l as [|a l IH]; intros i v Hi; destruct i; simpl in *; auto; try lia.
  apply IH; lia.
Qed.

Lemma fw_nth_update_neq : forall {X : Type} (l : list X) i j v, i <> j ->
  nth_error (update i v l) j = nth_error l j.
Proof.
  intros X l; induction l as [|a l IH]; intros i j v Hij; destruct i; destruct j; simpl in *; auto; try congruence.
Qed.

Lemma fw_Forall2_imp : forall {A B : Type} (P Q : A -> B -> Prop),
  (forall a b, P a b -> Q a b) -> forall l1 l2, Forall2 P l1 l2 -> Forall2 Q l1 l2.
Proof.
  intros A B P Q H l1 l2 HF; induction HF; constructor; auto.
Qed.

Lemma fw_Forall2_update : forall {A B : Type} (R : A -> B -> Prop) l1 l2, Forall2 R l1 l2 ->
  forall i v, (forall d, nth_error l2 i = Some d -> R v d) -> Forall2 R (update i v l1) l2.
Proof.
  intros A B R l1 l2 HF; induction HF; intros i v Hv; simpl.
  - destruct i; simpl; constructor.
  - destruct i.
    + constructor; [apply Hv; reflexivity|exact HF].
    + constructor; [assumption|]. apply IHHF. intros d Hd. apply Hv. simpl; exact Hd.
Qed.

Lemma fw_hp : forall h loc_x f v o, runtime_getObj h loc_x = Some o ->
  length (update_field h loc_x f v) = length h /\
  runtime_getObj (update_field h loc_x f v) loc_x = Some (set_fields_map o (update f v (fields_map o))) /\
  (forall l, l <> loc_x -> runtime_getObj (update_field h loc_x f v) l = runtime_getObj h l).
Proof.
  intros h loc_x f v o Ho.
  assert (Hl : loc_x < length h) by (apply nth_error_Some; unfold runtime_getObj in Ho; rewrite Ho; discriminate).
  unfold update_field. rewrite Ho.
  split; [apply fw_len_update|]. split.
  - unfold runtime_getObj. apply fw_nth_update_eq; exact Hl.
  - intros l Hne. unfold runtime_getObj. apply fw_nth_update_neq; congruence.
Qed.

Definition fw_valok (CT : class_table) (h : heap) (rq : q_r) (v : value) (fd : field_def) : Prop :=
  match v with
  | Null_a => True
  | Iot loc =>
    match runtime_getObj h loc with
    | Some _ =>
      exists rqt, r_type h loc = Some rqt /\
        base_subtype CT (rctype rqt) (f_base_type (ftype fd)) /\
        qualifier_typable_heap (rqtype rqt) (vpa_mutability_rec_fld rq (mutability (ftype fd)))
    | None => False
    end
  end.

Lemma fw_valok_transfer : forall CT h h' rq v d,
  (forall l, runtime_getObj h l <> None -> runtime_getObj h' l <> None) ->
  (forall l, r_type h' l = r_type h l) ->
  fw_valok CT h rq v d -> fw_valok CT h' rq v d.
Proof.
  intros CT h h' rq v d Hex Hrt H. unfold fw_valok in *. destruct v; auto.
  destruct (runtime_getObj h l) eqn:E; [|contradiction].
  destruct (runtime_getObj h' l) eqn:E'; [|exfalso; apply (Hex l); [congruence|exact E']].
  destruct H as (rqt & H1 & H2). exists rqt. rewrite Hrt. auto.
Qed.

Lemma fw_rtype : forall h loc_x f v o l,
  runtime_getObj h loc_x = Some o ->
  r_type (update_field h loc_x f v) l = r_type h l.
Proof.
  intros h loc_x f v o l Ho.
  destruct (fw_hp h loc_x f v o Ho) as (_ & C & B).
  destruct (Nat.eq_dec l loc_x) as [Heq|Hne]; [subst l|].
  - unfold r_type. rewrite C; rewrite Ho. reflexivity.
  - unfold r_type. rewrite (B l Hne). reflexivity.
Qed.

Lemma fw_rmut : forall h loc_x f v o l,
  runtime_getObj h loc_x = Some o ->
  r_muttype (update_field h loc_x f v) l = r_muttype h l.
Proof.
  intros h loc_x f v o l Ho.
  destruct (fw_hp h loc_x f v o Ho) as (_ & C & B).
  destruct (Nat.eq_dec l loc_x) as [Heq|Hne]; [subst l|].
  - unfold r_muttype. rewrite C; rewrite Ho. reflexivity.
  - unfold r_muttype. rewrite (B l Hne). reflexivity.
Qed.

Lemma fw_exist : forall h loc_x f v o l,
  runtime_getObj h loc_x = Some o ->
  runtime_getObj h l <> None -> runtime_getObj (update_field h loc_x f v) l <> None.
Proof.
  intros h loc_x f v o l Ho Hl.
  destruct (fw_hp h loc_x f v o Ho) as (_ & C & B).
  destruct (Nat.eq_dec l loc_x) as [Heq|Hne]; [subst l|].
  - rewrite C; discriminate.
  - rewrite (B l Hne); exact Hl.
Qed.

Lemma fw_wf_heap : forall CT h loc_x f v o h',
  wf_heap CT h -> runtime_getObj h loc_x = Some o -> h' = update_field h loc_x f v ->
  (forall fC, CollectFields CT (rctype (rt_type o)) fC -> forall d, gget fC f = Some d ->
     fw_valok CT h (rqtype (rt_type o)) v d) ->
  wf_heap CT h'.
Proof.
  intros CT h loc_x f v o h' Hwf Ho Hh' Hv. subst h'.
  destruct (fw_hp h loc_x f v o Ho) as (HL & C & B).
  assert (Hex : forall l, runtime_getObj h l <> None -> runtime_getObj (update_field h loc_x f v) l <> None)
    by (intros l0 H0; eapply fw_exist; eauto).
  assert (Hrt0 : forall l, r_type (update_field h loc_x f v) l = r_type h l)
    by (intros l0; eapply fw_rtype; eauto).
  intros l Hl. rewrite HL in Hl.
  pose proof (Hwf l Hl) as Hwo. unfold wf_obj in Hwo.
  destruct (Nat.eq_dec l loc_x) as [Heq|Hne]; [subst l|].
  - rewrite Ho in Hwo. destruct Hwo as (Hr & fds & Hcf & Hlen & Hf2).
    unfold wf_obj. rewrite C. simpl.
    split; [exact Hr|]. exists fds. split; [exact Hcf|]. split.
    + rewrite fw_len_update; exact Hlen.
    + change (Forall2 (fun v0 fd => fw_valok CT (update_field h loc_x f v) (rqtype (rt_type o)) v0 fd)
                (update f v (fields_map o)) fds).
      apply fw_Forall2_update.
      * eapply fw_Forall2_imp; [|exact Hf2].
        intros a b Hab. eapply fw_valok_transfer; [exact Hex|exact Hrt0|exact Hab].
      * intros d Hd. eapply fw_valok_transfer; [exact Hex|exact Hrt0|].
        eapply Hv; [exact Hcf|]. exact Hd.
  - unfold wf_obj. rewrite (B l Hne).
    destruct (runtime_getObj h l) eqn:E; [|contradiction].
    destruct Hwo as (Hr & fds & Hcf & Hlen & Hf2).
    split; [exact Hr|]. exists fds. split; [exact Hcf|]. split; [exact Hlen|].
    eapply fw_Forall2_imp; [|exact Hf2].
    intros a b Hab. eapply (fw_valok_transfer CT h _ (rqtype (rt_type o0)) a b); [exact Hex|exact Hrt0|exact Hab].
Qed.

(* ---------- small facts ---------- *)
Lemma fw_cs_ts : forall q1 a0, vpa_assignability_cs_ts q1 a0 = Assignable -> q1 = Mut.
Proof. intros q1 a0; destruct q1, a0; simpl; intro H; congruence. Qed.

Lemma fw_rs : forall q1 a0, vpa_assignability q1 a0 = Assignable -> q1 <> Mut -> a0 = Assignable.
Proof. intros q1 a0; destruct q1, a0; simpl; intros H H'; try congruence; exfalso; apply H'; reflexivity. Qed.

Lemma fw_typ_facts : forall CT h ly T qctx, wf_r_typable CT h ly T qctx ->
  exists oy, runtime_getObj h ly = Some oy /\ base_subtype CT (rctype (rt_type oy)) (sctype T) /\
    qualifier_typable_context (rqtype (rt_type oy)) (sqtype T) qctx.
Proof.
  intros CT h ly T qctx H. unfold wf_r_typable, r_type in H.
  destruct (runtime_getObj h ly) as [oy|] eqn:E; [|contradiction].
  exists oy. split; [reflexivity|exact H].
Qed.

Lemma fw_mut_of : forall h l ob, runtime_getObj h l = Some ob -> r_muttype h l = Some Mut_r ->
  rqtype (rt_type ob) = Mut_r.
Proof.
  intros h l ob H1 H2. unfold r_muttype in H2. rewrite H1 in H2. congruence.
Qed.

Lemma fw_bsub_base : forall CT c d e, base_subtype CT c d -> bsub CT d e -> base_subtype CT c e.
Proof.
  intros CT c d e H1 [H2|H2].
  - subst; exact H1.
  - eapply base_trans; eauto.
Qed.

Lemma fw_core : forall CT sΓ rΓ h x f y loc_x o vf val_y h' mt Tx Ty fieldT a_s,
  runtime_getVal rΓ x = Some (Iot loc_x) -> runtime_getObj h loc_x = Some o ->
  getVal (fields_map o) f = Some vf ->
  runtime_getVal rΓ y = Some val_y ->
  h' = update_field h loc_x f val_y ->
  static_getType sΓ x = Some Tx -> static_getType sΓ y = Some Ty ->
  sf_def_rel CT (sctype Tx) f fieldT ->
  sf_assignability_rel CT (sctype Tx) f a_s ->
  qualified_type_subtype CT Ty
    {| sqtype := vpa_mutability_stype_fld_readonly_state (sqtype Tx) (mutability (ftype fieldT));
       sctype := f_base_type (ftype fieldT) |} ->
  ((mt = ReadonlyState /\ vpa_assignability (sqtype Tx) a_s = Assignable) \/
   (mt = TransitiveState /\ vpa_assignability_cs_ts (sqtype Tx) a_s = Assignable)) ->
  MainP CT mt (SFldWrite x f y) sΓ sΓ rΓ h rΓ h'.
Proof.
  intros CT sΓ rΓ h x f y loc_x o vf val_y h' mt Tx Ty fieldT a_s Hx Hobj Hvf Hy Hh' Hgx Hgy Hfld Hasr Hsub Hass.
  unfold MainP, Concl. intros n m k lab Hwf Hg Hn Hmh.
  destruct (fw_hp h loc_x f val_y o Hobj) as (HL & HC & HB).
  rewrite <- Hh' in HL, HC, HB.
  assert (Hrt : forall l, r_type h' l = r_type h l) by (intro l; subst h'; eapply fw_rtype; eauto).
  assert (Hrm : forall l, r_muttype h' l = r_muttype h l) by (intro l; subst h'; eapply fw_rmut; eauto).
  assert (Hex : forall l, runtime_getObj h l <> None -> runtime_getObj h' l <> None)
    by (intro l; subst h'; eapply fw_exist; eauto).
  pose proof Hwf as Hwf0.
  destruct Hwf as (Hct & Hheap & Hrenv & Hsenv & Hlen & Hvar0).
  pose proof Hrenv as Hrenv0.
  destruct Hrenv as (Hd & (iot & Hthis & Hiot) & Hall).
  destruct Hg as (Hlabok & t & (Ht & Hfwall) & Hhl).
  destruct Hlabok as (Hk1 & Hlabok).
  assert (Hqc : exists qctx, r_muttype h iot = Some qctx).
  { unfold r_muttype. destruct (runtime_getObj h iot) eqn:E; [eexists; reflexivity|].
    exfalso. unfold runtime_getObj in E. apply nth_error_None in E. lia. }
  destruct Hqc as [qctx Hqctx].
  pose proof (Hvar0 iot qctx Hthis Hqctx) as Hvar.
  assert (Hxl : x < length sΓ) by (apply nth_error_Some; unfold static_getType in Hgx; rewrite Hgx; discriminate).
  assert (Hyl : y < length sΓ) by (apply nth_error_Some; unfold static_getType in Hgy; rewrite Hgy; discriminate).
  pose proof (Hvar x Hxl Tx Hgx) as Hxt. rewrite Hx in Hxt.
  destruct (fw_typ_facts _ _ _ _ _ Hxt) as (ox & Hox & Hbs & Hqx).
  rewrite Hobj in Hox; inversion Hox; subst ox. clear Hox.
  assert (Hlx : loc_x < length h) by (apply nth_error_Some; unfold runtime_getObj in Hobj; rewrite Hobj; discriminate).
  pose proof (Hheap loc_x Hlx) as Hwo. unfold wf_obj in Hwo. rewrite Hobj in Hwo.
  destruct Hwo as (Hrtu & fC & Hcf & Hlenf & Hf2).
  assert (Hflrc : FieldLookup CT (rctype (rt_type o)) f fieldT)
    by (eapply fl_inherit; [exact (or_intror Hbs)|exact Hcf|exact Hfld]).
  assert (Hassfd : assignability (ftype fieldT) = a_s).
  { destruct Hasr as (fd & Hfd & Ha).
    pose proof (fl_det _ _ _ _ _ Hfld Hfd) as E. subst fd. exact Ha. }
  assert (Hfx : fw_fw lab k t (sqtype Tx) loc_x) by exact (Hfwall x Tx loc_x Hgx Hx).
  assert (Hxnm : loc_x < n -> sqtype Tx <> Mut).
  { intros Hl Hm. unfold fw_fw in Hfx. rewrite Hm in Hfx.
    destruct (Hlabok loc_x) as (_ & H2 & _).
    destruct (H2 (ltac:(lia))) as (A1 & _). lia. }
  (* Pres *)
  assert (Hpres : Pres CT mt n h h').
  { unfold Pres. split; [exact Hn|]. split.
    - split; [rewrite HL; lia|]. intros l Hl.
      destruct (Nat.eq_dec l loc_x) as [Heq|Hne]; [subst l|].
      + exists o, (set_fields_map o (update f val_y (fields_map o))).
        split; [exact Hobj|]. split; [exact HC|]. reflexivity.
      + destruct (runtime_getObj h l) as [o0|] eqn:E.
        * exists o0, o0. split; [reflexivity|]. split; [rewrite (HB l Hne); exact E|reflexivity].
        * exfalso. unfold runtime_getObj in E. apply nth_error_None in E. lia.
    - intros l o1 o2 Hl H1 H2 f' Hp.
      destruct (Nat.eq_dec l loc_x) as [Heq|Hne].
      + subst l. rewrite Hobj in H1; inversion H1; subst o1.
        rewrite HC in H2; inversion H2; subst o2. simpl.
        destruct (Nat.eq_dec f' f) as [Hff|Hff].
        * subst f'. exfalso.
          destruct Hass as [[Hm Hv]|[Hm Hv]]; subst mt.
          -- pose proof (fw_rs _ _ Hv (Hxnm Hl)) as Ha. simpl in Hp.
             destruct Hp as [(fd & Hfd & Hfin)|(fd & Hfd & Hfin)];
               pose proof (fl_det _ _ _ _ _ Hflrc Hfd) as E; subst fd; congruence.
          -- exact (Hxnm Hl (fw_cs_ts _ _ Hv)).
        * symmetry. apply fw_nth_update_neq. congruence.
      + rewrite (HB l Hne) in H2. rewrite H1 in H2. inversion H2. reflexivity. }
  (* new value ok *)
  assert (Hv_ok : forall fC', CollectFields CT (rctype (rt_type o)) fC' -> forall d, gget fC' f = Some d ->
            fw_valok CT h (rqtype (rt_type o)) val_y d).
  { intros fC' Hcf' d Hdd.
    assert (E1 : fC' = fC) by (eapply cf_det; eauto). subst fC'.
    assert (E2 : d = fieldT) by (eapply fl_det; [econstructor; eauto|exact Hflrc]). subst d.
    destruct val_y as [|ly]; [exact I|].
    pose proof (Hvar y Hyl Ty Hgy) as Hyt. rewrite Hy in Hyt.
    destruct (fw_typ_facts _ _ _ _ _ Hyt) as (oy & Hoy & Hbsy & Hqy).
    unfold fw_valok. rewrite Hoy. exists (rt_type oy). split; [unfold r_type; rewrite Hoy; reflexivity|].
    destruct (fw_qts _ _ _ Hsub) as [Hq Hb]. simpl in Hq, Hb.
    split; [eapply fw_bsub_base; eauto|].
    eapply fw_heapq; [exact Hqx|exact Hqy|exact Hq].
  }
  (* wf_r_config for h' *)
  assert (Hwf' : wf_r_config CT sΓ rΓ h').
  { refine (conj Hct (conj _ (conj _ (conj Hsenv (conj Hlen _))))).
    - eapply fw_wf_heap; [exact Hheap|exact Hobj|exact Hh'|exact Hv_ok].
    - destruct Hrenv0 as (Hd0 & (iot0 & Hthis0 & Hiot0) & Hall0).
      refine (conj Hd0 (conj _ _)).
      + exists iot0. split; [exact Hthis0|]. rewrite HL; exact Hiot0.
      + eapply Forall_impl; [|exact Hall0].
        intros v0 Hv0. destruct v0 as [|l0]; [exact I|].
        cbv beta in Hv0.
        destruct (runtime_getObj h l0) eqn:E; [|contradiction].
        destruct (runtime_getObj h' l0) eqn:E'; [exact I|].
        exfalso. apply (Hex l0); [rewrite E; discriminate|exact E'].
    - intros ι qc Hth Hmt i Hi sqt Hn0.
      rewrite Hrm in Hmt.
      pose proof (Hvar0 ι qc Hth Hmt i Hi sqt Hn0) as H.
      revert H. destruct (runtime_getVal rΓ i) as [[|loc]|]; intro H; [exact I| |exact H].
      unfold wf_r_typable in *. rewrite Hrt. exact H. }
  (* ghost key *)
  assert (Hkey : forall ly, val_y = Iot ly ->
     (mutability (ftype fieldT) = Mut_f \/ mutability (ftype fieldT) = RDM_f) ->
     lab ly = lab loc_x /\ (mutability (ftype fieldT) = Mut_f -> lab loc_x = k)).
  { intros ly Hly Hmf. subst val_y.
    pose proof (Hvar y Hyl Ty Hgy) as Hyt. rewrite Hy in Hyt.
    destruct (fw_typ_facts _ _ _ _ _ Hyt) as (oy & Hoy & Hbsy & Hqy).
    assert (Hfy : fw_fw lab k t (sqtype Ty) ly) by exact (Hfwall y Ty ly Hgy Hy).
    eapply (fw_ghost lab k t loc_x ly (sqtype Tx) (sqtype Ty) _ (rqtype (rt_type o)) (rqtype (rt_type oy)) qctx).
    - intro H. destruct (Hlabok loc_x) as (_ & H2 & _). destruct (H2 H) as (_ & _ & H3).
      exact (fw_mut_of _ _ _ Hobj H3).
    - intro H. destruct (Hlabok ly) as (_ & H2 & _). destruct (H2 H) as (_ & _ & H3).
      exact (fw_mut_of _ _ _ Hoy H3).
    - exact Hfx.
    - exact Hfy.
    - exact Hqx.
    - exact Hqy.
    - exact (proj1 (fw_qts _ _ _ Hsub)).
    - exact Hmf. }
  assert (Hfin : f < length (fields_map o)) by (unfold getVal in Hvf; apply nth_error_Some; rewrite Hvf; discriminate).
  (* heap_lab *)
  assert (Hhl' : heap_lab CT h' m k t lab).
  { intros l o1 kk l' fdef Ho1 Hk Hfl.
    destruct (Nat.eq_dec l loc_x) as [Heq|Hne].
    - subst l. rewrite HC in Ho1. inversion Ho1; subst o1. simpl in Hk, Hfl.
      destruct (Nat.eq_dec kk f) as [Hkf|Hkf].
      + subst kk. unfold getVal in Hk.
        rewrite (fw_nth_update_eq _ _ _ Hfin) in Hk.
        inversion Hk as [Hk1'].
        assert (E : fdef = fieldT) by (eapply fl_det; [exact Hfl|exact Hflrc]). subst fdef.
        split.
        * intros Hm. exact (proj1 (Hkey l' Hk1' (or_intror Hm))).
        * intros Hm Hml. left. exact (proj1 (Hkey l' Hk1' (or_introl Hm))).
      + unfold getVal in Hk. rewrite fw_nth_update_neq in Hk; [congruence|].
        destruct (Hhl loc_x o kk l' fdef Hobj Hk Hfl) as [A1 A2]. split; [exact A1|].
        intros Hm Hml. destruct (A2 Hm Hml) as [B|[B|B]]; [left; exact B|right; left|right; right; exact B].
        rewrite Hrm; exact B.
    - rewrite (HB l Hne) in Ho1. destruct (Hhl l o1 kk l' fdef Ho1 Hk Hfl) as [A1 A2]. split; [exact A1|].
      intros Hm Hml. destruct (A2 Hm Hml) as [B|[B|B]]; [left; exact B|right; left|right; right; exact B].
      rewrite Hrm; exact B. }
  (* Frz *)
  assert (Hfrz : Frz CT m h h').
  { intros l o1 o2 kk fdef Hl H1 H2 Hfl Hm.
    destruct (Nat.eq_dec l loc_x) as [Heq|Hne].
    - subst l. rewrite Hobj in H1; inversion H1; subst o1.
      rewrite HC in H2; inversion H2; subst o2. simpl.
      destruct (Nat.eq_dec kk f) as [Hkf|Hkf].
      + subst kk. right. unfold getVal. rewrite (fw_nth_update_eq _ _ _ Hfin).
        destruct val_y as [|ly]; [reflexivity|]. exfalso.
        assert (E : fdef = fieldT) by (eapply fl_det; [exact Hfl|exact Hflrc]). subst fdef.
        pose proof (proj2 (Hkey ly eq_refl (or_introl Hm)) Hm) as Hlk.
        destruct (Hlabok loc_x) as (_ & _ & H3). specialize (H3 Hlk). lia.
      + left. symmetry. apply fw_nth_update_neq. congruence.
    - left. rewrite (HB l Hne) in H2. rewrite H1 in H2. inversion H2. reflexivity. }
  exists lab. split; [exact Hwf'|]. split; [|split; [exact Hpres|]].
  - split.
    + split; [exact Hk1|]. intro l. destruct (Hlabok l) as (A1 & A2 & A3).
      split; [exact A1|]. split; [|exact A3].
      intro H. destruct (A2 H) as (B1 & B2 & B3). rewrite HL. rewrite Hrm. auto.
    + exists t. split; [split; [exact Ht|exact Hfwall]|exact Hhl'].
  - split; [intros l _; reflexivity|exact Hfrz].
Qed.

Lemma case_fldwrite : forall CT rΓ h x f y loc_x o a vf val_y h' mt sΓ sΓ',
  ro_scope mt ->
  runtime_getVal rΓ x = Some (Iot loc_x) -> runtime_getObj h loc_x = Some o ->
  getVal o.(fields_map) f = Some vf -> sf_assignability_rel CT (rctype (rt_type o)) f a ->
  runtime_getVal rΓ y = Some val_y ->
  runtime_vpa_assignability (rqtype (rt_type o)) a = Assignable ->
  h' = update_field h loc_x f val_y ->
  stmt_typing CT sΓ mt (SFldWrite x f y) sΓ' ->
  MainP CT mt (SFldWrite x f y) sΓ sΓ' rΓ h rΓ h'.
Proof.
  intros CT rΓ h x f y loc_x o a vf val_y h' mt sΓ sΓ' Hro Hx Hobj Hvf Ha Hy Hra Hh' Hty.
  destruct Hro as [Hm|Hm]; subst mt; inversion Hty; subst.
  - eapply (fw_core CT _ rΓ h x f y loc_x o vf val_y _ ReadonlyState); eauto.
  - eapply (fw_core CT _ rΓ h x f y loc_x o vf val_y _ TransitiveState); eauto.
Qed.


Lemma nw_nth_new : forall (h : heap) (o : Obj), nth_error (h ++ [o]) (length h) = Some o.
Proof. intros h o; induction h; simpl; auto. Qed.

Lemma nw_getObj_old : forall (h : heap) o l, l < length h ->
  runtime_getObj (h ++ [o]) l = runtime_getObj h l.
Proof. intros; unfold runtime_getObj; apply nth_error_app1; auto. Qed.

Lemma nw_getObj_new : forall (h : heap) o, runtime_getObj (h ++ [o]) (length h) = Some o.
Proof. intros; unfold runtime_getObj; apply nw_nth_new. Qed.

Lemma nw_getObj_lt : forall (h : heap) l o, runtime_getObj h l = Some o -> l < length h.
Proof. intros h l o H; apply nth_error_Some; unfold runtime_getObj in H; rewrite H; discriminate. Qed.

Lemma nw_length_update : forall {X : Type} (l : list X) i v, length (update i v l) = length l.
Proof. induction l as [|a l IH]; intros i v; destruct i; simpl; auto. Qed.

Lemma nw_nth_update_eq : forall {X : Type} (l : list X) i v, i < length l -> nth_error (update i v l) i = Some v.
Proof. induction l as [|a l IH]; intros i v H; destruct i; simpl in *; try lia.
  - reflexivity.
  - apply IH; lia.
Qed.

Lemma nw_nth_update_neq : forall {X : Type} (l : list X) i j v, i <> j -> nth_error (update i v l) j = nth_error l j.
Proof.
  induction l as [|a l IH]; intros i j v Hij; destruct i, j; simpl; try reflexivity; try congruence.
  apply IH; congruence.
Qed.

Lemma nw_Forall_update : forall {X : Type} (P : X -> Prop) (l : list X) i v,
  Forall P l -> P v -> Forall P (update i v l).
Proof.
  intros X P l; induction l as [|a l IH]; intros i v H Hv; destruct i; simpl; auto; inversion H; subst; constructor; auto.
Qed.

Lemma nw_mapM_len : forall {A B : Type} (f : A -> option B) l r, mapM f l = Some r -> length r = length l.
Proof.
  intros A B f l; induction l as [|a l IH]; intros r H; simpl in H.
  - inversion H; auto.
  - destruct (f a); [|discriminate]. destruct (mapM f l) eqn:E; [|discriminate].
    inversion H; subst; simpl; f_equal; auto.
Qed.

Lemma nw_Forall2_nth : forall {A B : Type} (R : A -> B -> Prop) l1 l2, Forall2 R l1 l2 ->
  forall k a b, nth_error l1 k = Some a -> nth_error l2 k = Some b -> R a b.
Proof.
  intros A B R l1 l2 H; induction H; intros k a b H1 H2.
  - destruct k; discriminate.
  - destruct k; simpl in *.
    + inversion H1; inversion H2; subst; auto.
    + eauto.
Qed.

Definition nw_allowed (qc : q_c) (mf : q_f) (qa : q) : Prop :=
  match mf with
  | Mut_f => qa = Mut \/ qa = Bot
  | Imm_f => qa = Imm \/ qa = Bot
  | RDM_f => qa = qc2q qc \/ qa = Bot
  | RO_f => True
  end.

Lemma nw_table : forall qc qb mf qP qa,
  vpa_mutability_bound (qc2q qc) qb = qc2q qc ->
  qleq qa (vpa_mutability_qq_abstract_state (qc2q qc) qP) ->
  qleq (vpa_mutability_qq_abstract_state (qc2q qb) qP) (vpa_mutability_constructor_fld qb mf) ->
  nw_allowed qc mf qa.
Proof.
  intros qc qb mf qP qa; destruct qc, qb, mf, qP, qa; unfold qleq, nw_allowed; simpl; intros H1 H2 H3;
    try exact I; try congruence.
  all: (destruct H2 as [H2|[H2|H2]]; destruct H3 as [H3|[H3|H3]]; first [congruence | (left; congruence) | (right; congruence) | auto]).
Qed.

Lemma nw_ctx_bot : forall rq qctx, qualifier_typable_context rq Bot qctx -> False.
Proof. intros rq qctx; destruct rq, qctx; simpl; auto. Qed.

Lemma nw_ctx_imm : forall rq qctx, qualifier_typable_context rq Imm qctx -> rq = Imm_r.
Proof. intros rq qctx; destruct rq, qctx; simpl; auto; intros; contradiction. Qed.

Lemma nw_qual : forall rq qthisr qc mf qa,
  nw_allowed qc mf qa -> qualifier_typable_context rq qa qthisr ->
  qualifier_typable_heap rq (vpa_mutability_rec_fld (vpa_mutability_object_creation qthisr qc) mf).
Proof.
  intros rq qthisr qc mf qa; destruct rq, qthisr, qc, mf, qa; unfold nw_allowed; simpl; intros H1 H2;
    first [exact I | contradiction | (destruct H1 as [H1|H1]; discriminate H1) | idtac].
Qed.

Lemma nw_new_ctx : forall qthisr qc qs,
  qleq (qc2q qc) qs ->
  qualifier_typable_context (vpa_mutability_object_creation qthisr qc) qs qthisr.
Proof.
  intros qthisr qc qs; destruct qthisr, qc, qs; unfold qleq; simpl; intros H;
    first [exact I | (destruct H as [H|[H|H]]; discriminate H) | idtac].
Qed.

Lemma nw_agree : forall qthisr qc qb,
  vpa_mutability_bound (qc2q qc) qb = qc2q qc ->
  vpa_mutability_runtime_bound_agree (vpa_mutability_object_creation qthisr qc) qb = true.
Proof.
  intros qthisr qc qb; destruct qthisr, qc, qb; simpl; intros H; first [reflexivity | discriminate H].
Qed.

Lemma nw_build : forall CT sΓ rΓ qc qb ys argtypes vals cps flds,
  mapM (fun x => static_getType sΓ x) ys = Some argtypes ->
  mapM (fun x => runtime_getVal rΓ x) ys = Some vals ->
  Forall2 (fun arg T => qualified_type_subtype CT arg T) argtypes (map (vpa_mutability_constructor_param qc) cps) ->
  Forall2 (fun P fd => qualified_type_subtype CT (vpa_mutability_constructor_param qb P)
        {| sqtype := vpa_mutability_constructor_fld qb (mutability (ftype fd));
           sctype := f_base_type (ftype fd) |}) cps flds ->
  vpa_mutability_bound (qc2q qc) qb = qc2q qc ->
  Forall2 (fun v fd => exists y Ta, static_getType sΓ y = Some Ta /\ runtime_getVal rΓ y = Some v /\
      bsub CT (sctype Ta) (f_base_type (ftype fd)) /\ nw_allowed qc (mutability (ftype fd)) (sqtype Ta)) vals flds.
Proof.
  intros CT sΓ rΓ qc qb ys; induction ys as [|y ys IH]; intros argtypes vals cps flds Hs Hr Ha Hc Hq; simpl in Hs, Hr.
  - inversion Hs; inversion Hr; subst.
    destruct cps; [|simpl in Ha; inversion Ha]. inversion Hc; subst. constructor.
  - destruct (static_getType sΓ y) as [Ty|] eqn:Ey; [|discriminate].
    destruct (mapM (fun x => static_getType sΓ x) ys) as [ats|] eqn:Es; [|discriminate].
    destruct (runtime_getVal rΓ y) as [vy|] eqn:Ev; [|discriminate].
    destruct (mapM (fun x => runtime_getVal rΓ x) ys) as [vs|] eqn:Er; [|discriminate].
    inversion Hs; inversion Hr; subst.
    destruct cps as [|P cps']; [inversion Ha|]. simpl in Ha. inversion Ha as [|a0 b0 la lb Ha1 Ha2]; subst.
    inversion Hc as [|P0 fd0 cl fl Hc1 Hc2]; subst.
    constructor.
    + exists y, Ty. split; [exact Ey|]. split; [exact Ev|].
      destruct (qts_facts _ _ _ Ha1) as [Q1 B1].
      destruct (qts_facts _ _ _ Hc1) as [Q2 B2].
      simpl in *.
      split.
      * eapply bsub_trans; [exact B1|exact B2].
      * eapply nw_table; eauto.
    + eapply IH; eauto.
Qed.

Lemma nw_this : forall rΓ l1, runtime_getVal rΓ 0 = Some (Iot l1) -> get_this_var_mapping (vars rΓ) = Some l1.
Proof.
  intros [vs] l1 H; unfold runtime_getVal in H; simpl in *; destruct vs as [|v vs]; simpl in H;
    [discriminate|]. inversion H; subst; reflexivity.
Qed.

Lemma nw_rmut : forall h l rqt, r_type h l = Some rqt -> r_muttype h l = Some (rqtype rqt).
Proof.
  intros h l rqt H; unfold r_type in H; unfold r_muttype.
  destruct (runtime_getObj h l) as [o|]; [|discriminate]. inversion H; subst; reflexivity.
Qed.

Definition nw_lv (qc : q_c) (k : nat) (lab : Lab) (l1 : Loc) : nat :=
  match qc with Mut_c => k | RDM_c => lab l1 | Imm_c => 0 end.

Lemma nw_arg_facts : forall CT sΓ rΓ h n m k lab l1 qthisr qc fd y Ta l',
  wf_r_config CT sΓ rΓ h -> GInv CT sΓ rΓ h n m k lab ->
  runtime_getVal rΓ 0 = Some (Iot l1) -> r_muttype h l1 = Some qthisr ->
  static_getType sΓ y = Some Ta -> runtime_getVal rΓ y = Some (Iot l') ->
  bsub CT (sctype Ta) (f_base_type (ftype fd)) -> nw_allowed qc (mutability (ftype fd)) (sqtype Ta) ->
  l' < length h /\
  (exists rqt, r_type h l' = Some rqt /\ base_subtype CT (rctype rqt) (f_base_type (ftype fd)) /\
     qualifier_typable_heap (rqtype rqt) (vpa_mutability_rec_fld (vpa_mutability_object_creation qthisr qc) (mutability (ftype fd)))) /\
  (mutability (ftype fd) = RDM_f -> lab l' = nw_lv qc k lab l1) /\
  (mutability (ftype fd) = Mut_f -> lab l' = k).
Proof.
  intros CT sΓ rΓ h n m k lab l1 qthisr qc fd y Ta l' Hw Hg H0 Hq Hs Hr Hb Hal.
  assert (Hthis := nw_this _ _ H0).
  destruct Hw as (_ & _ & _ & _ & _ & Hcfg).
  assert (Hy : y < length sΓ) by (apply nth_error_Some; unfold static_getType in Hs; rewrite Hs; discriminate).
  pose proof (Hcfg l1 qthisr Hthis Hq y Hy Ta Hs) as Ht.
  rewrite Hr in Ht. unfold wf_r_typable in Ht.
  destruct (r_type h l') as [rqt|] eqn:Erq; [|contradiction].
  destruct Ht as [Hbs Hctx].
  assert (Hlt : l' < length h).
  { unfold r_type in Erq. destruct (runtime_getObj h l') eqn:E; [|discriminate]. eapply nw_getObj_lt; eauto. }
  assert (Hrm := nw_rmut _ _ _ Erq).
  destruct Hg as (Hlo & t & (Ht0 & Hfr) & Hhl).
  rewrite Hthis in Ht0; inversion Ht0; subst t.
  pose proof (Hfr y Ta l' Hs Hr) as Hfy.
  assert (HbT : base_subtype CT (rctype rqt) (f_base_type (ftype fd))).
  { destruct Hb as [E|Hb]; [rewrite <- E; exact Hbs | eapply base_trans; eauto]. }
  assert (Hnb : sqtype Ta <> Bot) by (intro E; rewrite E in Hctx; exact (nw_ctx_bot _ _ Hctx)).
  split; [exact Hlt|]. split.
  { exists rqt; split; [reflexivity|]; split; [exact HbT|]. eapply nw_qual; eauto. }
  split.
  - intros Hm. rewrite Hm in Hal. simpl in Hal.
    destruct Hal as [E|E]; [|exfalso; exact (Hnb E)].
    destruct qc; simpl in E; unfold nw_lv; rewrite E in Hfy; try exact Hfy.
    rewrite E in Hctx. pose proof (nw_ctx_imm _ _ Hctx) as Hi.
    rewrite Hi in Hrm.
    destruct (Nat.eq_dec (lab l') 0) as [Z|NZ]; [exact Z|].
    exfalso. destruct (proj1 (proj2 ((proj2 Hlo) l')) NZ) as (_ & _ & R). rewrite Hrm in R. discriminate.
  - intros Hm. rewrite Hm in Hal. simpl in Hal.
    destruct Hal as [E|E]; [|exfalso; exact (Hnb E)].
    rewrite E in Hfy. exact Hfy.
Qed.

Lemma nw_qc_dec : forall a b : q_c, a = b \/ a <> b.
Proof. intros a b; destruct a, b; first [left; reflexivity | right; discriminate]. Qed.

Lemma nw_rmut_old : forall (h : heap) o l, l < length h -> r_muttype (h ++ [o]) l = r_muttype h l.
Proof. intros; unfold r_muttype; rewrite nw_getObj_old; auto. Qed.

Lemma nw_rmut_new : forall (h : heap) o, r_muttype (h ++ [o]) (length h) = Some (rqtype (rt_type o)).
Proof. intros; unfold r_muttype, runtime_getObj; rewrite nw_nth_new; reflexivity. Qed.

Lemma nw_wf_obj_old : forall CT h o l, wf_obj CT h l -> wf_obj CT (h ++ [o]) l.
Proof.
  intros CT h o l H. unfold wf_obj in *.
  destruct (runtime_getObj h l) as [ol|] eqn:E; [|contradiction].
  assert (Hl := nw_getObj_lt _ _ _ E). rewrite (nw_getObj_old h o l Hl). rewrite E.
  destruct H as (H1 & fds & H2 & H3 & H4). split; [exact H1|]. exists fds. split; [exact H2|]. split; [exact H3|].
  eapply Forall2_impl; [|exact H4]. intros v fd Hv. destruct v as [|loc]; [exact I|].
  destruct (runtime_getObj h loc) as [oo|] eqn:E2; [|contradiction].
  assert (Hl2 := nw_getObj_lt _ _ _ E2). rewrite (nw_getObj_old h o loc Hl2). rewrite E2.
  destruct Hv as (rqt & Hr & Hb & Hq). exists rqt. split; [|split; auto].
  unfold r_type in *. rewrite (nw_getObj_old h o loc Hl2). exact Hr.
Qed.

Lemma nw_wf_obj_new : forall CT sΓ rΓ h n m k lab l1 qthisr qc c vals flds qb,
  wf_r_config CT sΓ rΓ h -> GInv CT sΓ rΓ h n m k lab ->
  runtime_getVal rΓ 0 = Some (Iot l1) -> r_muttype h l1 = Some qthisr ->
  bound CT c = Some qb -> vpa_mutability_bound (qc2q qc) qb = qc2q qc -> CollectFields CT c flds ->
  Forall2 (fun v fd => exists y Ta, static_getType sΓ y = Some Ta /\ runtime_getVal rΓ y = Some v /\
      bsub CT (sctype Ta) (f_base_type (ftype fd)) /\ nw_allowed qc (mutability (ftype fd)) (sqtype Ta)) vals flds ->
  wf_obj CT (h ++ [mkObj (mkruntime_type (vpa_mutability_object_creation qthisr qc) c) vals]) (length h).
Proof.
  intros CT sΓ rΓ h n m k lab l1 qthisr qc c vals flds qb Hw Hg H0 Hq Hb Hqc Hcf Hk.
  unfold wf_obj. rewrite nw_getObj_new. simpl.
  split.
  - unfold wf_rtypeuse. simpl. rewrite Hb. split.
    + unfold bound in Hb. destruct (find_class CT c) as [d|] eqn:Ef; [|discriminate].
      unfold find_class, gget in Ef. apply nth_error_Some. rewrite Ef. discriminate.
    + apply nw_agree; exact Hqc.
  - exists flds. split; [exact Hcf|]. split; [exact (Forall2_length Hk)|].
    eapply Forall2_impl; [|exact Hk].
    intros v fd (y & Ta & Hs & Hr & Hbs & Hal). destruct v as [|l']; [exact I|].
    destruct (nw_arg_facts CT sΓ rΓ h n m k lab l1 qthisr qc fd y Ta l' Hw Hg H0 Hq Hs Hr Hbs Hal)
      as (Hlt & (rqt & Hrt & Hbt & Hqt) & _).
    assert (E : runtime_getObj h l' <> None).
    { unfold r_type in Hrt. destruct (runtime_getObj h l') as [ob|]; [discriminate|discriminate]. }
    destruct (runtime_getObj h l') as [ob|] eqn:Eo; [|contradiction].
    rewrite (nw_getObj_old _ _ l' Hlt). rewrite Eo.
    exists rqt. split; [|split; [exact Hbt|exact Hqt]].
    unfold r_type in *. rewrite (nw_getObj_old _ _ l' Hlt). exact Hrt.
Qed.

Lemma nw_rtype_old : forall (h : heap) o l, l < length h -> r_type (h ++ [o]) l = r_type h l.
Proof. intros; unfold r_type; rewrite nw_getObj_old; auto. Qed.

Lemma nw_rtype_new : forall (h : heap) o, r_type (h ++ [o]) (length h) = Some (rt_type o).
Proof. intros; unfold r_type; rewrite nw_getObj_new; reflexivity. Qed.

Lemma nw_rtype_lt : forall (h : heap) l rqt, r_type h l = Some rqt -> l < length h.
Proof.
  intros h l rqt H; unfold r_type in H; destruct (runtime_getObj h l) as [ob|] eqn:E; [|discriminate].
  eapply nw_getObj_lt; eauto.
Qed.

Lemma nw_typable_old : forall CT (h : heap) o loc T qctx,
  wf_r_typable CT h loc T qctx -> wf_r_typable CT (h ++ [o]) loc T qctx.
Proof.
  intros CT h o loc T qctx H. unfold wf_r_typable in *.
  destruct (r_type h loc) as [rqt|] eqn:E; [|contradiction].
  rewrite (nw_rtype_old h o loc (nw_rtype_lt _ _ _ E)). rewrite E. exact H.
Qed.

Lemma nw_rgv_set : forall rΓ v i, runtime_getVal (set_vars rΓ v) i = nth_error v i.
Proof. reflexivity. Qed.

Lemma nw_wf_config : forall CT sΓ rΓ h n m k lab x l1 qthisr qc c vals Tx qb flds,
  wf_r_config CT sΓ rΓ h -> GInv CT sΓ rΓ h n m k lab ->
  runtime_getVal rΓ 0 = Some (Iot l1) -> r_muttype h l1 = Some qthisr ->
  x <> 0 -> static_getType sΓ x = Some Tx ->
  qualified_type_subtype CT (Build_qualified_type (qc2q qc) c) Tx ->
  bound CT c = Some qb -> vpa_mutability_bound (qc2q qc) qb = qc2q qc -> CollectFields CT c flds ->
  Forall2 (fun v fd => exists y Ta, static_getType sΓ y = Some Ta /\ runtime_getVal rΓ y = Some v /\
      bsub CT (sctype Ta) (f_base_type (ftype fd)) /\ nw_allowed qc (mutability (ftype fd)) (sqtype Ta)) vals flds ->
  wf_r_config CT sΓ (set_vars rΓ (update x (Iot (length h)) (vars rΓ)))
    (h ++ [mkObj (mkruntime_type (vpa_mutability_object_creation qthisr qc) c) vals]).
Proof.
  intros CT sΓ rΓ h n m k lab x l1 qthisr qc c vals Tx qb flds Hw Hg H0 Hq Hx0 Hgx Hres Hb Hqc Hcf Hk.
  pose proof Hw as Hw0.
  destruct Hw as (Hct & Hwh & Hre & Hse & Hlen & Hcfg).
  assert (Hthis := nw_this _ _ H0).
  assert (Hcd : c < length CT).
  { unfold bound in Hb. destruct (find_class CT c) as [d|] eqn:Ef; [|discriminate].
    unfold find_class, gget in Ef. apply nth_error_Some. rewrite Ef. discriminate. }
  assert (H0' : runtime_getVal (set_vars rΓ (update x (Iot (length h)) (vars rΓ))) 0 = Some (Iot l1)).
  { rewrite nw_rgv_set. rewrite (nw_nth_update_neq _ x 0 _ Hx0). exact H0. }
  assert (Hl1 : l1 < length h).
  { destruct Hre as (_ & (iot & Hit & Hiot) & _). rewrite Hthis in Hit. inversion Hit; subst. exact Hiot. }
  assert (Hxlt : x < length (vars rΓ)).
  { rewrite <- Hlen. apply nth_error_Some. unfold static_getType in Hgx. rewrite Hgx. discriminate. }
  refine (conj Hct (conj _ (conj _ (conj Hse (conj _ _))))).
  - intros ι Hι. rewrite length_app in Hι. simpl in Hι.
    destruct (Nat.lt_ge_cases ι (length h)) as [Hlt|Hge].
    + apply nw_wf_obj_old. apply Hwh. exact Hlt.
    + assert (E : ι = length h) by lia. subst ι.
      eapply nw_wf_obj_new; eauto.
  - destruct Hre as (Hpos & (iot & Hit & Hiot) & Hfa).
    split; [simpl; rewrite nw_length_update; exact Hpos|]. split.
    + exists l1. split; [exact (nw_this _ _ H0')|]. rewrite length_app. simpl. lia.
    + simpl. apply nw_Forall_update.
      * eapply Forall_impl; [|exact Hfa]. intros v Hv. destruct v as [|loc]; [exact I|].
        destruct (runtime_getObj h loc) as [oo|] eqn:E; [|contradiction].
        rewrite (nw_getObj_old h _ loc (nw_getObj_lt _ _ _ E)). rewrite E. exact I.
      * rewrite nw_getObj_new. exact I.
  - simpl. rewrite nw_length_update. exact Hlen.
  - intros ι qctx Hthis' Hrm i Hi sqt Hnth.
    rewrite (nw_this _ _ H0') in Hthis'. inversion Hthis'; subst ι.
    rewrite (nw_rmut_old h _ l1 Hl1) in Hrm. rewrite Hq in Hrm. inversion Hrm; subst qctx.
    destruct (Nat.eq_dec i x) as [Eix|Nix].
    + subst i. assert (Hsq : sqt = Tx) by (unfold static_getType in Hgx; rewrite Hgx in Hnth; inversion Hnth; reflexivity).
      subst sqt.
      assert (Hv : runtime_getVal (set_vars rΓ (update x (Iot (length h)) (vars rΓ))) x = Some (Iot (length h))).
      { rewrite nw_rgv_set. apply nw_nth_update_eq. exact Hxlt. }
      rewrite Hv. unfold wf_r_typable. rewrite nw_rtype_new. simpl.
      destruct (qts_facts _ _ _ Hres) as [Q B]. simpl in Q, B. split.
      * destruct B as [E|B]; [rewrite <- E in *; apply base_refl; exact Hcd|exact B].
      * apply nw_new_ctx; exact Q.
    + assert (Hv : runtime_getVal (set_vars rΓ (update x (Iot (length h)) (vars rΓ))) i = runtime_getVal rΓ i).
      { rewrite nw_rgv_set. rewrite (nw_nth_update_neq _ x i _ (fun E => Nix (eq_sym E))). reflexivity. }
      rewrite Hv. pose proof (Hcfg l1 qthisr Hthis Hq i Hi sqt Hnth) as Ht.
      destruct (runtime_getVal rΓ i) as [[|loc]|]; [exact I| |exact Ht].
      apply nw_typable_old. exact Ht.
Qed.

Lemma nw_renv_lt : forall CT rΓ h i l, wf_renv CT rΓ h -> runtime_getVal rΓ i = Some (Iot l) -> l < length h.
Proof.
  intros CT rΓ h i l (_ & _ & Hfa) Hv.
  assert (Hin : List.In (Iot l) (vars rΓ)) by (exact (nth_error_In _ _ Hv)).
  rewrite Forall_forall in Hfa. pose proof (Hfa _ Hin) as H. simpl in H.
  destruct (runtime_getObj h l) as [ob|] eqn:E; [|contradiction]. eapply nw_getObj_lt; eauto.
Qed.

Definition nw_lab (qc : q_c) (k : nat) (lab : Lab) (l1 : Loc) (h : heap) : Lab :=
  fun l => if Nat.eq_dec l (length h) then nw_lv qc k lab l1 else lab l.

Lemma nw_lab_old : forall qc k lab l1 (h : heap) l, l <> length h -> nw_lab qc k lab l1 h l = lab l.
Proof. intros; unfold nw_lab; destruct (Nat.eq_dec l (length h)); [contradiction|reflexivity]. Qed.

Lemma nw_lab_new : forall qc k lab l1 (h : heap), nw_lab qc k lab l1 h (length h) = nw_lv qc k lab l1.
Proof. intros; unfold nw_lab; destruct (Nat.eq_dec (length h) (length h)); [reflexivity|contradiction]. Qed.

Lemma nw_lab_ok : forall h n m k lab o qc l1 qthisr,
  lab_ok h n m k lab -> n <= length h -> m <= length h -> r_muttype h l1 = Some qthisr ->
  rqtype (rt_type o) = vpa_mutability_object_creation qthisr qc ->
  lab_ok (h ++ [o]) n m k (nw_lab qc k lab l1 h).
Proof.
  intros h n m k lab o qc l1 qthisr Hlo Hn Hm Hq Hr.
  destruct Hlo as (Hk1 & Hl). split; [exact Hk1|]. intro l.
  destruct (Nat.eq_dec l (length h)) as [E|NE].
  - subst l. rewrite nw_lab_new.
    refine (conj _ (conj _ _)).
    + destruct qc; simpl; [lia|lia|exact (proj1 (Hl l1))].
    + destruct qc; simpl.
      * intros _. split; [exact Hn|]. split; [rewrite length_app; simpl; lia|]. rewrite nw_rmut_new. rewrite Hr. destruct qthisr; reflexivity.
      * intro NZ; exfalso; apply NZ; reflexivity.
      * intro NZ. destruct (proj1 (proj2 (Hl l1)) NZ) as (_ & _ & R). rewrite Hq in R; inversion R; subst qthisr.
        split; [exact Hn|]. split; [rewrite length_app; simpl; lia|]. rewrite nw_rmut_new. rewrite Hr. reflexivity.
    + intro EE. exact Hm.
  - rewrite (nw_lab_old qc k lab l1 h l NE). destruct (Hl l) as (a & b & c).
    refine (conj a (conj _ c)). intro NZ. destruct (b NZ) as (b1 & b2 & b3).
    split; [exact b1|]. split; [rewrite length_app; simpl; lia|]. rewrite (nw_rmut_old h o l b2). exact b3.
Qed.

Lemma nw_frame_lab : forall CT sΓ rΓ h n m k lab x l1 qc Tx c,
  wf_r_config CT sΓ rΓ h -> GInv CT sΓ rΓ h n m k lab -> runtime_getVal rΓ 0 = Some (Iot l1) ->
  x <> 0 -> static_getType sΓ x = Some Tx ->
  qualified_type_subtype CT (Build_qualified_type (qc2q qc) c) Tx ->
  frame_lab sΓ (set_vars rΓ (update x (Iot (length h)) (vars rΓ))) k l1 (nw_lab qc k lab l1 h).
Proof.
  intros CT sΓ rΓ h n m k lab x l1 qc Tx c Hw Hg H0 Hx0 Hgx Hres.
  assert (Hthis := nw_this _ _ H0).
  destruct Hw as (Hct & Hwh & Hre & Hse & Hlen & Hcfg).
  assert (H0' : runtime_getVal (set_vars rΓ (update x (Iot (length h)) (vars rΓ))) 0 = Some (Iot l1)).
  { rewrite nw_rgv_set. rewrite (nw_nth_update_neq _ x 0 _ Hx0). exact H0. }
  assert (Hl1 : l1 < length h) by (eapply nw_renv_lt; eauto).
  assert (Hxlt : x < length (vars rΓ)).
  { rewrite <- Hlen. apply nth_error_Some. unfold static_getType in Hgx. rewrite Hgx. discriminate. }
  destruct Hg as (Hlo & t & (Ht0 & Hfr) & Hhl).
  rewrite Hthis in Ht0; inversion Ht0; subst t.
  split; [exact (nw_this _ _ H0')|].
  assert (Hl1' : nw_lab qc k lab l1 h l1 = lab l1) by (apply nw_lab_old; lia).
  intros i T l Hs Hv. destruct (Nat.eq_dec i x) as [Eix|Nix].
  - subst i. rewrite nw_rgv_set in Hv. rewrite (nw_nth_update_eq _ _ _ Hxlt) in Hv.
    inversion Hv; subst l. assert (T = Tx) by (unfold static_getType in *; rewrite Hs in Hgx; inversion Hgx; reflexivity).
    subst T.
    destruct (qts_facts _ _ _ Hres) as [Q B]. simpl in Q.
    rewrite nw_lab_new.
    destruct (sqtype Tx) eqn:ETx; try exact I.
    + destruct qc; unfold qleq in Q; simpl in Q; try (destruct Q as [Q|[Q|Q]]; discriminate Q). reflexivity.
    + destruct qc; unfold qleq in Q; simpl in Q; try (destruct Q as [Q|[Q|Q]]; discriminate Q).
      simpl. rewrite Hl1'. reflexivity.
  - rewrite nw_rgv_set in Hv. rewrite (nw_nth_update_neq _ x i _ (fun E => Nix (eq_sym E))) in Hv.
    assert (Hlt : l < length h) by (eapply nw_renv_lt; [exact Hre|]; exact Hv).
    pose proof (Hfr i T l Hs Hv) as Hf.
    destruct (sqtype T); try exact I.
    + rewrite (nw_lab_old qc k lab l1 h l (ltac:(lia))). exact Hf.
    + rewrite (nw_lab_old qc k lab l1 h l (ltac:(lia))). rewrite Hl1'. exact Hf.
Qed.

Lemma nw_heap_lab : forall CT sΓ rΓ h n m k lab l1 qthisr qc c vals flds,
  wf_r_config CT sΓ rΓ h -> GInv CT sΓ rΓ h n m k lab ->
  runtime_getVal rΓ 0 = Some (Iot l1) -> r_muttype h l1 = Some qthisr ->
  CollectFields CT c flds ->
  Forall2 (fun v fd => exists y Ta, static_getType sΓ y = Some Ta /\ runtime_getVal rΓ y = Some v /\
      bsub CT (sctype Ta) (f_base_type (ftype fd)) /\ nw_allowed qc (mutability (ftype fd)) (sqtype Ta)) vals flds ->
  heap_lab CT (h ++ [mkObj (mkruntime_type (vpa_mutability_object_creation qthisr qc) c) vals])
    m k l1 (nw_lab qc k lab l1 h).
Proof.
  intros CT sΓ rΓ h n m k lab l1 qthisr qc c vals flds Hw Hg H0 Hq Hcf Hk.
  assert (Hthis := nw_this _ _ H0).
  assert (Hg0 := Hg).
  assert (Hwh : wf_heap CT h) by (destruct Hw as (_ & Hwh & _); exact Hwh).
  assert (Hre : wf_renv CT rΓ h) by (destruct Hw as (_ & _ & Hre & _); exact Hre).
  assert (Hl1 : l1 < length h) by (eapply nw_renv_lt; eauto).
  destruct Hg as (Hlo & t & (Ht0 & Hfr) & Hhl).
  rewrite Hthis in Ht0; inversion Ht0; subst t.
  assert (Hl1' : nw_lab qc k lab l1 h l1 = lab l1) by (apply nw_lab_old; lia).
  intros l ob kk l' fdef Hob Hk' Hfl.
  destruct (Nat.lt_ge_cases l (length h)) as [Hlt|Hge].
  - rewrite (nw_getObj_old h _ l Hlt) in Hob.
    assert (Hl' : l' < length h) by (eapply wf_heap_loc_lt; eauto).
    destruct (Hhl l ob kk l' fdef Hob Hk' Hfl) as (A & B).
    rewrite (nw_lab_old qc k lab l1 h l (ltac:(lia))). rewrite (nw_lab_old qc k lab l1 h l' (ltac:(lia))).
    split.
    + exact A.
    + intros Hm Hml. rewrite (nw_rmut_old h _ l Hlt). rewrite Hl1'.
      destruct (B Hm Hml) as [E|[E|[E1 E2]]]; [left; exact E|right; left; exact E|right; right; split; assumption].
  - assert (El : l = length h).
    { assert (l < length h + 1).
      { apply nw_getObj_lt in Hob. rewrite length_app in Hob. simpl in Hob. exact Hob. }
      lia. }
    subst l. rewrite nw_getObj_new in Hob. inversion Hob; subst ob. simpl in Hk', Hfl.
    inversion Hfl; subst.
    assert (Hfe : fields = flds) by (eapply cf_det; eauto). subst fields.
    unfold getVal in Hk'. unfold gget in Hget.
    pose proof (nw_Forall2_nth _ _ _ Hk _ _ _ Hk' Hget) as (y & Ta & Hs & Hr & Hb & Hal).
    destruct (nw_arg_facts CT sΓ rΓ h n m k lab l1 qthisr qc fdef y Ta l' Hw Hg0 H0 Hq Hs Hr Hb Hal)
      as (Hlt' & _ & Gr & Gm).
    rewrite (nw_lab_old qc k lab l1 h l' (ltac:(lia))). rewrite nw_lab_new.
    split.
    + intro Hm. exact (Gr Hm).
    + intros Hm Hml. pose proof (Gm Hm) as Gl.
      destruct qc.
      * left. simpl. exact Gl.
      * right. left. rewrite nw_rmut_new. simpl. destruct qthisr; reflexivity.
      * right. right. simpl. rewrite Hl1'. split; [reflexivity|exact Gl].
Qed.
Lemma nw_Grow : forall (h : heap) o, Grow h (h ++ [o]).
Proof.
  intros h o. split.
  - rewrite length_app; simpl; lia.
  - intros l Hl. destruct (nth_error h l) as [ol|] eqn:E; [|apply nth_error_None in E; lia].
    exists ol, ol. unfold runtime_getObj. rewrite (nth_error_app1 _ _ Hl). rewrite E. repeat split; reflexivity.
Qed.

Lemma nw_Pres : forall CT mt n (h : heap) o, n <= length h -> Pres CT mt n h (h ++ [o]).
Proof.
  intros CT mt n h o Hn. unfold Pres. split; [exact Hn|]. split; [apply nw_Grow|].
  intros l ob ob' Hl H1 H2 f Hp. rewrite (nw_getObj_old h o l (Nat.lt_le_trans _ _ _ Hl Hn)) in H2.
  rewrite H1 in H2; inversion H2; subst. reflexivity.
Qed.

Lemma case_new : forall CT rΓ h x (qc : q_c) c ys l1 qthisr vals o qadapted rΓ' h' mt sΓ sΓ',
  ro_scope mt ->
  runtime_getVal rΓ 0 = Some (Iot l1) -> runtime_lookup_list rΓ ys = Some vals ->
  r_muttype h l1 = Some qthisr -> vpa_mutability_object_creation qthisr qc = qadapted ->
  o = mkObj (mkruntime_type qadapted c) vals -> h' = h ++ [o] ->
  rΓ' = set_vars rΓ (update x (Iot (dom h)) rΓ.(vars)) ->
  stmt_typing CT sΓ mt (SNew x qc c ys) sΓ' ->
  MainP CT mt (SNew x qc c ys) sΓ sΓ' rΓ h rΓ' h'.
Proof.
  intros CT rΓ h x qc c ys l1 qthisr vals o qadapted rΓ' h' mt sΓ sΓ' Hmt H0 Hvals Hq Hadapt Ho Hh' Henv Hty.
  inversion Hty as [| | | | | | | CT0 sΓ0 mt0 x0 Tx qc0 C0 args argtypes Tthis consig Hwf Hget_x Hget_args Hthis Hconsig Hnot_rcv Hqc Harg_sub Hresult_sub | | | ];
    subst.
  unfold MainP, Concl. intros n m k lab Hw Hg Hn Hm.
  rename sΓ' into sΓ.
  assert (Hct : wf_class_table CT) by (destruct Hw as (Hct & _); exact Hct).
  destruct (new_facts CT c consig Hct Hconsig) as (flds & Hbound & Hcf & Hlen & Hf2).
  assert (Hk := nw_build CT sΓ rΓ qc (cqualifier consig) ys argtypes vals (cparams consig) flds
                  Hget_args Hvals Harg_sub Hf2 Hqc).
  exists (nw_lab qc k lab l1 h).
  split; [exact (nw_wf_config CT sΓ rΓ h n m k lab x l1 qthisr qc c vals Tx (cqualifier consig) flds
                   Hw Hg H0 Hq Hnot_rcv Hget_x Hresult_sub Hbound Hqc Hcf Hk)|].
  split.
  - assert (Hg0 := Hg). destruct Hg as (Hlo & t & Hfl & Hhl).
    split.
    + exact (nw_lab_ok h n m k lab (mkObj (mkruntime_type (vpa_mutability_object_creation qthisr qc) c) vals) qc l1 qthisr Hlo Hn Hm Hq eq_refl).
    + exists l1. split.
      * exact (nw_frame_lab CT sΓ rΓ h n m k lab x l1 qc Tx c Hw Hg0 H0 Hnot_rcv Hget_x Hresult_sub).
      * exact (nw_heap_lab CT sΓ rΓ h n m k lab l1 qthisr qc c vals flds Hw Hg0 H0 Hq Hcf Hk).
  - split; [apply nw_Pres; exact Hn|].
    split.
    + intros l Hl. apply nw_lab_old. lia.
    + intros l ob ob' kk fdef Hl Hob Hob' _ _.
      rewrite (nw_getObj_old h _ l (Nat.lt_le_trans _ _ _ Hl Hm)) in Hob'.
      rewrite Hob in Hob'. inversion Hob'; subst. left. reflexivity.
Qed.

(* CallQ.v -- type-level part of method calls: proves `callQ` exactly as in S.v.
   Also provides cq_this_pres (var 0 preserved by evaluation of a well-typed body). *)


Definition cq_le (x y : q) : Prop := (x = y /\ x <> Lost) \/ y = RO \/ x = Bot.

Lemma cq_le_trans : forall x y z, cq_le x y -> cq_le y z -> cq_le x z.
Proof.
  intros x y z; destruct x,y,z; unfold cq_le; intros H1 H2; intuition (try congruence).
Qed.

Lemma cq_q_subtype : forall x y, q_subtype x y -> cq_le x y.
Proof. intros x y H; inversion H; subst; unfold cq_le; auto. Qed.

Lemma cq_le_qleq : forall x y, cq_le x y -> qleq x y.
Proof. unfold cq_le, qleq; intuition. Qed.

Lemma cq_qts : forall CT A B, qualified_type_subtype CT A B ->
  cq_le (sqtype A) (sqtype B) /\ bsub CT (sctype A) (sctype B).
Proof.
  intros CT A B H; induction H.
  - split; [apply cq_q_subtype; auto | right; auto].
  - destruct IHqualified_type_subtype1 as [a1 b1], IHqualified_type_subtype2 as [a2 b2].
    split; [|eapply bsub_trans; eauto].
    eapply cq_le_trans; eauto.
  - split; [unfold cq_le; left; split; auto | left; reflexivity].
Qed.

Definition cq_nm (x : q) : Prop := x = RO \/ x = Lost \/ x = RDM \/ x = Imm.

Ltac cq_close :=
  repeat (match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : False |- _ => destruct H
  | H : ?a = ?a -> False |- _ => exfalso; apply H; reflexivity
  | H : ?a = ?a |- _ => clear H
  | H : ?a = ?b |- _ => discriminate H
  | H : _ \/ _ |- _ => destruct H
  end);
  first [exact I | contradiction].

Ltac cq_unf := unfold cq_nm, cq_le, qleq, adapt_q, qualifier_typable_context, vpa_mutability_runtime, vpa_mutability_qq_readonly_state.
Ltac cq_prune := try solve [simpl in *; cq_close].

Lemma cq_fin_recv : forall r qctx qTy qs q',
  cq_nm qs -> cq_nm q' ->
  (cq_le qTy (vpa_mutability_qq_readonly_state qTy qs) \/ (qTy = RO /\ qs = RDM)) ->
  qualifier_typable_context r qTy qctx ->
  (qleq qs q' \/ qleq (adapt_q r qs) q') ->
  qualifier_typable_context r q' r.
Proof.
  intros r qctx qTy qs q'. cq_unf. intros.
  destruct qs; cq_prune. all: destruct q'; cq_prune. all: destruct qTy; cq_prune.
  all: destruct r; cq_prune. all: destruct qctx; cq_prune.
Qed.

Lemma cq_fin_param : forall r qctx rl qTy qA qPs qP',
  cq_nm qPs -> cq_nm qP' ->
  cq_le qA (vpa_mutability_qq_readonly_state qTy qPs) ->
  qualifier_typable_context r qTy qctx ->
  qualifier_typable_context rl qA qctx ->
  (qleq qPs qP' \/ qleq (adapt_q r qPs) qP') ->
  qualifier_typable_context rl qP' r.
Proof.
  intros r qctx rl qTy qA qPs qP'. cq_unf. intros.
  destruct qPs; cq_prune. all: destruct qP'; cq_prune. all: destruct qTy; cq_prune.
  all: destruct qA; cq_prune. all: destruct r; cq_prune. all: destruct qctx; cq_prune.
  all: destruct rl; cq_prune.
Qed.

Lemma cq_fin_ret : forall r qctx rl qTy qb qret' qret_s qTx,
  cq_le qb qret' ->
  (qleq qret' qret_s \/ qleq qret' (adapt_q r qret_s)) ->
  cq_le (vpa_mutability_qq_readonly_state qTy qret_s) qTx ->
  qualifier_typable_context r qTy qctx ->
  qualifier_typable_context rl qb r ->
  qualifier_typable_context rl qTx qctx.
Proof.
  intros r qctx rl qTy qb qret' qret_s qTx. cq_unf. intros.
  destruct qb; cq_prune. all: destruct qret'; cq_prune. all: destruct qret_s; cq_prune.
  all: destruct qTy; cq_prune. all: destruct qTx; cq_prune. all: destruct r; cq_prune.
  all: destruct qctx; cq_prune. all: destruct rl; cq_prune.
Qed.

(* ---------- generic list / env plumbing ---------- *)
Lemma cq_update_length : forall (X : Type) i (v : X) l, length (update i v l) = length l.
Proof. intros X i v l; revert i; induction l; intros [|i]; simpl; auto. Qed.

Lemma cq_update_nth_same : forall (X : Type) i (v : X) l, i < length l -> nth_error (update i v l) i = Some v.
Proof. intros X i v l; revert i; induction l; intros [|i] H; simpl in *; try lia.
  - reflexivity.
  - apply IHl; lia.
Qed.

Lemma cq_update_nth_other : forall (X : Type) i j (v : X) l, j <> i -> nth_error (update i v l) j = nth_error l j.
Proof.
  intros X i j v l; revert i j; induction l; intros [|i] [|j] H; simpl in *; auto; try congruence.
  all: try (apply IHl; congruence).
Qed.

Lemma cq_mapM_Forall2 : forall (A B : Type) (f : A -> option B) l l',
  mapM f l = Some l' -> Forall2 (fun a b => f a = Some b) l l'.
Proof.
  intros A B f l; induction l as [|a l IH]; intros l' H; simpl in H.
  - inversion H; subst; constructor.
  - destruct (f a) as [b|] eqn:E1; [|discriminate].
    destruct (mapM f l) as [l1|] eqn:E2; [|discriminate].
    inversion H; subst. constructor; [exact E1|apply IH; reflexivity].
Qed.

Lemma cq_F2_nth_l : forall (A B : Type) (R : A -> B -> Prop) l1 l2, Forall2 R l1 l2 ->
  forall k a, nth_error l1 k = Some a -> exists b, nth_error l2 k = Some b /\ R a b.
Proof.
  intros A B R l1 l2 F; induction F; intros k a0 Hk.
  - destruct k; discriminate.
  - destruct k; simpl in Hk.
    + inversion Hk; subst. exists y; split; auto.
    + apply IHF; auto.
Qed.

Lemma cq_F2_nth_r : forall (A B : Type) (R : A -> B -> Prop) l1 l2, Forall2 R l1 l2 ->
  forall k b, nth_error l2 k = Some b -> exists a, nth_error l1 k = Some a /\ R a b.
Proof.
  intros A B R l1 l2 F; induction F; intros k b0 Hk.
  - destruct k; discriminate.
  - destruct k; simpl in Hk.
    + inversion Hk; subst. exists x; split; auto.
    + apply IHF; auto.
Qed.

Definition cq_valid (h : heap) (v : value) : Prop :=
  match v with
  | Null_a => True
  | Iot loc => match runtime_getObj h loc with None => False | Some _ => True end
  end.

Lemma cq_lookup_valid : forall h rΓ zs vals,
  Forall (cq_valid h) rΓ.(vars) -> runtime_lookup_list rΓ zs = Some vals -> Forall (cq_valid h) vals.
Proof.
  intros h rΓ zs vals Hv Hl. apply cq_mapM_Forall2 in Hl.
  induction Hl; constructor; auto.
  rewrite Forall_forall in Hv. apply Hv. eapply nth_error_In. exact H.
Qed.

Lemma cq_stmt_wf_senv : forall CT sΓ mt s sΓ', stmt_typing CT sΓ mt s sΓ' -> wf_senv CT sΓ.
Proof. intros CT sΓ mt s sΓ' H; inversion H; subst; assumption. Qed.

Lemma cq_nth_Some_lt : forall (X : Type) (l : list X) i a, nth_error l i = Some a -> i < length l.
Proof. intros; apply nth_error_Some; congruence. Qed.

(* ---------- Grow ---------- *)
Lemma cq_grow_obj : forall h h' l o, Grow h h' -> runtime_getObj h l = Some o ->
  exists o', runtime_getObj h' l = Some o' /\ rt_type o' = rt_type o.
Proof.
  intros h h' l o [GL G] Ho.
  assert (Hl : l < length h) by (eapply cq_nth_Some_lt; exact Ho).
  destruct (G l Hl) as (p & p' & H1 & H2 & H3). rewrite Ho in H1; inversion H1; subst.
  exists p'; split; auto.
Qed.

Lemma cq_grow_rtype : forall h h' l rt, Grow h h' -> r_type h l = Some rt -> r_type h' l = Some rt.
Proof.
  intros h h' l rt G H. unfold r_type in *.
  destruct (runtime_getObj h l) as [o|] eqn:E; [|discriminate].
  inversion H; subst.
  destruct (cq_grow_obj _ _ _ _ G E) as (o' & E1 & E2). rewrite E1; rewrite E2. reflexivity.
Qed.

Lemma cq_grow_muttype : forall h h' l q, Grow h h' -> r_muttype h l = Some q -> r_muttype h' l = Some q.
Proof.
  intros h h' l q G H. unfold r_muttype in *.
  destruct (runtime_getObj h l) as [o|] eqn:E; [|discriminate].
  inversion H; subst.
  destruct (cq_grow_obj _ _ _ _ G E) as (o' & E1 & E2). rewrite E1; rewrite E2. reflexivity.
Qed.

Lemma cq_typable_grow : forall CT h h' l T q, Grow h h' -> wf_r_typable CT h l T q -> wf_r_typable CT h' l T q.
Proof.
  intros CT h h' l T q G H. unfold wf_r_typable in *.
  destruct (r_type h l) as [rt|] eqn:E; [|contradiction].
  erewrite cq_grow_rtype by eassumption. exact H.
Qed.

Lemma cq_grow_valid : forall h h' v, Grow h h' -> cq_valid h v -> cq_valid h' v.
Proof.
  intros h h' [|l] G H; simpl in *; auto.
  destruct (runtime_getObj h l) as [o|] eqn:E; [|contradiction].
  destruct (cq_grow_obj _ _ _ _ G E) as (o' & E1 & _). rewrite E1. auto.
Qed.

Lemma cq_base_bsub : forall CT c d e, base_subtype CT c d -> bsub CT d e -> base_subtype CT c e.
Proof. intros CT c d e H [->|H2]; [exact H|eapply base_trans; eauto]. Qed.

Lemma cq_bsub_base : forall CT c d, c < dom CT -> bsub CT c d -> base_subtype CT c d.
Proof. intros CT c d Hc [->|H]; [apply base_refl; exact Hc|exact H]. Qed.

(* ---------- return: generic wf_r_config reconstruction ---------- *)
Lemma cq_ret_config : forall CT sΓ rΓ h h' retval x Tx,
  wf_r_config CT sΓ rΓ h ->
  wf_class_table CT -> wf_heap CT h' -> Grow h h' ->
  x <> 0 -> static_getType sΓ x = Some Tx ->
  cq_valid h' retval ->
  (forall l ι qc, retval = Iot l -> get_this_var_mapping rΓ.(vars) = Some ι -> r_muttype h ι = Some qc ->
      wf_r_typable CT h' l Tx qc) ->
  wf_r_config CT sΓ (set_vars rΓ (update x retval rΓ.(vars))) h'.
Proof.
  intros CT sΓ rΓ h h' retval x Tx Hwf Hct Hheap' Hgrow Hx0 Hgx Hvr Htyp.
  destruct Hwf as (_ & Hheap & Hrenv & Hsenv & Hlen & Hty).
  destruct Hrenv as (Hpos & (iot & Hthis & Hiot) & Hall).
  assert (Hxlt : x < length sΓ) by (eapply cq_nth_Some_lt; exact Hgx).
  assert (Hthis' : get_this_var_mapping (update x retval rΓ.(vars)) = Some iot).
  { destruct (vars rΓ) as [|v0 vs] eqn:Ev; [simpl in Hpos; lia|].
    destruct x as [|x']; [congruence|]. simpl. simpl in Hthis. exact Hthis. }
  assert (Hxv : x < length (vars rΓ)) by lia.
  assert (Hlen' : length (update x retval rΓ.(vars)) = length rΓ.(vars)) by apply cq_update_length.
  assert (Hglen : length h <= length h') by (destruct Hgrow; auto).
  split; [exact Hct|]. split; [exact Hheap'|]. split.
  { unfold wf_renv; simpl. split; [simpl in *; lia|]. split; [exists iot; split; [exact Hthis'|lia]|].
    (* all values valid *)
    assert (Hv : forall k v, nth_error (update x retval rΓ.(vars)) k = Some v -> cq_valid h' v).
    { intros k v Hk. destruct (Nat.eq_dec k x) as [E0|Hne]; [subst k|].
      - rewrite (cq_update_nth_same _ x retval (vars rΓ) Hxv) in Hk. inversion Hk; subst; exact Hvr.
      - rewrite (cq_update_nth_other _ x k retval (vars rΓ) Hne) in Hk.
        eapply cq_grow_valid; [exact Hgrow|]. rewrite Forall_forall in Hall. apply Hall. eapply nth_error_In. exact Hk. }
    apply Forall_forall. intros v Hin. apply In_nth_error in Hin. destruct Hin as [k Hk]. eapply Hv. exact Hk. }
  split; [exact Hsenv|]. split; [simpl; lia|].
  intros ι qc Hth Hmt i Hi sqt Hsq.
  simpl in Hth. rewrite Hthis' in Hth. inversion Hth; subst ι.
  assert (Hmt0 : r_muttype h iot = Some qc).
  { unfold r_muttype in *.
    assert (Hio : exists o, runtime_getObj h iot = Some o).
    { destruct (runtime_getObj h iot) as [o|] eqn:E; [exists o; auto|].
      exfalso. apply nth_error_None in E. lia. }
    destruct Hio as [o Ho]. destruct (cq_grow_obj _ _ _ _ Hgrow Ho) as (o' & E1 & E2).
    rewrite E1 in Hmt. rewrite Ho. inversion Hmt; subst. rewrite E2. reflexivity. }
  unfold runtime_getVal; simpl.
  destruct (Nat.eq_dec i x) as [E0|Hne]; [subst i|].
  - rewrite (cq_update_nth_same _ x retval (vars rΓ) Hxv).
    assert (Hgx2 : nth_error sΓ x = Some Tx) by exact Hgx; rewrite Hgx2 in Hsq. inversion Hsq; subst sqt.
    destruct retval as [|l]; [exact I|]. eapply Htyp; eauto.
  - rewrite (cq_update_nth_other _ x i retval (vars rΓ) Hne).
    specialize (Hty iot qc Hthis Hmt0 i Hi sqt Hsq). unfold runtime_getVal in Hty.
    destruct (nth_error (vars rΓ) i) as [v|]; [|exact Hty].
    destruct v as [|l]; [exact I|].
    eapply cq_typable_grow; eauto.
Qed.

(* ---------- entry: callee frame configuration ---------- *)
Lemma cq_entry_config : forall CT h sΓc ly vals qr,
  wf_class_table CT -> wf_heap CT h -> wf_senv CT sΓc -> ly < length h ->
  Forall (cq_valid h) vals ->
  length sΓc = S (length vals) -> r_muttype h ly = Some qr ->
  (forall i sqt, nth_error sΓc i = Some sqt ->
     match nth_error (Iot ly :: vals) i with
     | Some (Iot loc) => wf_r_typable CT h loc sqt qr
     | Some Null_a => True
     | None => False
     end) ->
  wf_r_config CT sΓc (mkr_env (Iot ly :: vals)) h.
Proof.
  intros CT h sΓc ly vals qr Hct Hheap Hsenv Hly Hvals Hlen Hmt Hall.
  split; [exact Hct|]. split; [exact Hheap|]. split.
  { unfold wf_renv; simpl. split; [lia|]. split; [exists ly; split; [reflexivity|exact Hly]|].
    constructor; [|exact Hvals].
    unfold r_muttype in Hmt. destruct (runtime_getObj h ly) as [o|]; [exact I|discriminate]. }
  split; [exact Hsenv|]. split; [simpl; lia|].
  intros ι qc Hth Hm i Hi sqt Hsq. simpl in Hth. inversion Hth; subst ι.
  rewrite Hm in Hmt; inversion Hmt; subst qc.
  specialize (Hall i sqt Hsq). unfold runtime_getVal; simpl.
  destruct (nth_error (Iot ly :: vals) i) as [v|]; [|exact Hall].
  destruct v; auto.
Qed.

(* ---------- return value typability ---------- *)
Lemma cq_ret_typable : forall CT h' l Ty Tx Tb retS ret' r qctx,
  wf_r_typable CT h' l Tb r ->
  qualifier_typable_context r (sqtype Ty) qctx ->
  qualified_type_subtype CT Tb ret' ->
  bsub CT (sctype ret') (sctype retS) ->
  (qleq (sqtype ret') (sqtype retS) \/ qleq (sqtype ret') (adapt_q r (sqtype retS))) ->
  qualified_type_subtype CT (vpa_mutability_tt_readonly_state Ty retS) Tx ->
  wf_r_typable CT h' l Tx qctx.
Proof.
  intros CT h' l Ty Tx Tb retS ret' r qctx Ht Hy Hb Hbs Hq Hsub.
  unfold wf_r_typable in *. destruct (r_type h' l) as [rt|]; [|exact Ht].
  destruct Ht as [Hc Hqq].
  destruct (cq_qts _ _ _ Hb) as [Hq1 Hb1].
  destruct (cq_qts _ _ _ Hsub) as [Hq2 Hb2]. simpl in Hb2, Hq2.
  split.
  - eapply cq_base_bsub; [eapply cq_base_bsub; [eapply cq_base_bsub; eauto|eauto]|eauto].
  - eapply (cq_fin_ret r qctx (rqtype rt) (sqtype Ty) (sqtype Tb) (sqtype ret') (sqtype retS) (sqtype Tx)); eauto.
Qed.

Lemma cq_arg_typable : forall CT h l A Ty Ps P' r qctx,
  wf_r_typable CT h l A qctx ->
  qualifier_typable_context r (sqtype Ty) qctx ->
  qualified_type_subtype CT A (vpa_mutability_tt_readonly_state Ty Ps) ->
  cq_nm (sqtype Ps) -> cq_nm (sqtype P') ->
  bsub CT (sctype Ps) (sctype P') ->
  (qleq (sqtype Ps) (sqtype P') \/ qleq (adapt_q r (sqtype Ps)) (sqtype P')) ->
  wf_r_typable CT h l P' r.
Proof.
  intros CT h l A Ty Ps P' r qctx Ht Hy Hs Hn1 Hn2 Hb Hq.
  unfold wf_r_typable in *. destruct (r_type h l) as [rt|]; [|exact Ht].
  destruct Ht as [Hc Hqq].
  destruct (cq_qts _ _ _ Hs) as [Hq1 Hb1]. simpl in Hb1, Hq1.
  split.
  - eapply cq_base_bsub; [eapply cq_base_bsub; eauto|eauto].
  - eapply (cq_fin_param r qctx (rqtype rt) (sqtype Ty) (sqtype A) (sqtype Ps) (sqtype P')); eauto.
Qed.

Lemma cq_recv_typable : forall CT h ly cy Ty Rs R' C' r qctx rt,
  r_type h ly = Some rt -> rctype rt = cy -> rqtype rt = r -> cy < dom CT ->
  qualifier_typable_context r (sqtype Ty) qctx ->
  (qualified_type_subtype CT Ty (vpa_mutability_tt_readonly_state Ty Rs) \/
     (sqtype Ty = RO /\ sqtype Rs = RDM)) ->
  cq_nm (sqtype Rs) -> cq_nm (sqtype R') ->
  bsub CT cy C' -> sctype R' = C' ->
  (qleq (sqtype Rs) (sqtype R') \/ qleq (adapt_q r (sqtype Rs)) (sqtype R')) ->
  wf_r_typable CT h ly R' r.
Proof.
  intros CT h ly cy Ty Rs R' C' r qctx rt Hrt Hc Hr Hdom Hy Hrs Hn1 Hn2 Hb Hs Hq.
  unfold wf_r_typable. rewrite Hrt. split.
  - rewrite Hc. rewrite Hs. apply cq_bsub_base; auto.
  - subst r. refine (cq_fin_recv (rqtype rt) qctx (sqtype Ty) (sqtype Rs) (sqtype R') Hn1 Hn2 _ Hy Hq).
    destruct Hrs as [H|[H1 H2]].
    + left. destruct (cq_qts _ _ _ H) as [H1 _]. exact H1.
    + right; auto.
Qed.

Lemma cq_call_inv : forall CT sΓ mt x m y zs sΓ', ro_scope mt ->
  stmt_typing CT sΓ mt (SCall x m y zs) sΓ' ->
  exists argtypes Tx Ty mdef_s, sΓ' = sΓ /\
    static_getType sΓ x = Some Tx /\ static_getType sΓ y = Some Ty /\
    static_getType_list sΓ zs = Some argtypes /\
    FindMethodWithName CT (sctype Ty) m mdef_s /\ x <> 0 /\
    qualified_type_subtype CT (vpa_mutability_tt_readonly_state Ty (mret (msignature mdef_s))) Tx /\
    (qualified_type_subtype CT Ty (vpa_mutability_tt_readonly_state Ty (mreceiver (msignature mdef_s))) \/
     (sqtype Ty = RO /\ sqtype (mreceiver (msignature mdef_s)) = RDM)) /\
    Forall2 (fun arg T => qualified_type_subtype CT arg (vpa_mutability_tt_readonly_state Ty T))
      argtypes (mparams (msignature mdef_s)) /\
    mscope (msignature mdef_s) <> AbstractState /\ mscope (msignature mdef_s) <> ConcreteState /\
    method_scope_subtype (mscope (msignature mdef_s)) mt.
Proof.
  intros CT sΓ mt x m y zs sΓ' Hmt H. inversion H; subst.
  - exfalso. destruct Hmt as [E|E]; destruct Hscope as [E1|[E1 _]]; congruence.
  - exists argtypes, Tx, Ty, mdef. repeat split; auto.
    destruct Hrcv_sub as [H1|[H1 [H2 _]]]; [left; exact H1|right; auto].
Qed.

Lemma cq_scope_ro : forall sc mt, ro_scope mt -> method_scope_subtype sc mt ->
  sc <> AbstractState -> sc <> ConcreteState -> ro_scope sc.
Proof.
  intros sc mt Hmt Hs Ha Hc. unfold ro_scope in *.
  destruct sc; [congruence|congruence|auto|auto].
Qed.

Lemma cq_obj_dom : forall CT h l o, wf_heap CT h -> runtime_getObj h l = Some o ->
  rctype (rt_type o) < dom CT.
Proof.
  intros CT h l o Hh Ho.
  assert (Hl : l < length h) by (eapply cq_nth_Some_lt; exact Ho).
  pose proof (Hh l Hl) as W. unfold wf_obj in W. rewrite Ho in W.
  destruct W as [Wr _]. unfold wf_rtypeuse in Wr.
  destruct (bound CT (rctype (rt_type o))) as [qq|]; [|contradiction].
  exact (proj1 Wr).
Qed.

Lemma cq_nm_nth : forall (l : list qualified_type) k P,
  Forall (fun T => is_nonmutable_qualifier (sqtype T)) l -> nth_error l k = Some P -> cq_nm (sqtype P).
Proof.
  intros l k P F Hk. rewrite Forall_forall in F. apply F. eapply nth_error_In. exact Hk.
Qed.

Lemma callQ : forall CT sΓ rΓ h mt x m y zs sΓ' ly cy mdef' vals,
  ro_scope mt -> wf_r_config CT sΓ rΓ h ->
  stmt_typing CT sΓ mt (SCall x m y zs) sΓ' ->
  runtime_getVal rΓ y = Some (Iot ly) -> r_basetype h ly = Some cy ->
  FindMethodWithName CT cy m mdef' -> runtime_lookup_list rΓ zs = Some vals ->
  exists sΓc sΓc' sc,
    sΓc = mreceiver (msignature mdef') :: mparams (msignature mdef') /\
    ro_scope sc /\ method_scope_subtype sc mt /\
    stmt_typing CT sΓc sc (mbody_stmt (Syntax.mbody mdef')) sΓc' /\
    wf_r_config CT sΓc (mkr_env (Iot ly :: vals)) h /\
    (forall i T, static_getType sΓc i = Some T -> sqtype T <> Mut) /\
    (forall h' rΓ'' retval, wf_r_config CT sΓc' rΓ'' h' -> Grow h h' ->
        runtime_getVal rΓ'' 0 = Some (Iot ly) ->
        runtime_getVal rΓ'' (mreturn (Syntax.mbody mdef')) = Some retval ->
        wf_r_config CT sΓ' (set_vars rΓ (update x retval rΓ.(vars))) h').
Proof.
  intros CT sΓ rΓ h mt x m y zs sΓ' ly cy mdef' vals Hmt Hwf Hty Hy Hbase Hfind' Hzs.
  destruct (cq_call_inv _ _ _ _ _ _ _ _ Hmt Hty) as
    (argtypes & Tx & Ty & mdef_s & Es & Hgx & Hgy & Hgargs & Hfs & Hx0 & Hret & Hrcv & Harg & Hna & Hnc & Hsub).
  subst sΓ'.
  assert (Hwf0 := Hwf).
  destruct Hwf as (Hct & Hheap & Hrenv & Hsenv & Hlen & Hty0).
  destruct Hrenv as (Hpos & (iot & Hthis & Hiot) & Hall).
  assert (Hio : exists o, runtime_getObj h iot = Some o).
  { destruct (runtime_getObj h iot) as [o|] eqn:E; [exists o; auto|].
    exfalso. apply nth_error_None in E. lia. }
  destruct Hio as [oi Hoi].
  set (qctx := rqtype (rt_type oi)).
  assert (Hmtc : r_muttype h iot = Some qctx) by (unfold r_muttype; rewrite Hoi; reflexivity).
  (* y typable *)
  assert (Hylt : y < length sΓ) by (eapply cq_nth_Some_lt; exact Hgy).
  assert (Hyty := Hty0 iot qctx Hthis Hmtc y Hylt Ty Hgy).
  unfold runtime_getVal in Hyty. unfold runtime_getVal in Hy. rewrite Hy in Hyty.
  unfold wf_r_typable in Hyty.
  destruct (r_type h ly) as [rt|] eqn:Hrt; [|contradiction].
  destruct Hyty as [Hycl Hyq].
  unfold r_type in Hrt. destruct (runtime_getObj h ly) as [oy|] eqn:Hoy; [|discriminate].
  inversion Hrt; subst rt. clear Hrt.
  unfold r_basetype in Hbase. rewrite Hoy in Hbase. inversion Hbase; subst cy.
  set (r := rqtype (rt_type oy)) in *.
  assert (Hly : ly < length h) by (eapply cq_nth_Some_lt; exact Hoy).
  assert (Hdomcy : rctype (rt_type oy) < dom CT) by (eapply cq_obj_dom; eauto).
  assert (Hag := obj_rq_agrees CT h ly oy Hheap Hoy).
  destruct (dispatch_facts CT (rctype (rt_type oy)) (sctype Ty) m mdef_s mdef' r Hct (or_intror Hycl) Hfs Hfind' Hag)
    as (Hsc_eq & Hrb & Hrq & Hpar & Hrcvq).
  destruct (find_method_wf CT _ m mdef' Hct Hfind') as (C' & Hbc & Hwm).
  destruct (find_method_wf CT _ m mdef_s Hct Hfs) as (C'' & _ & Hwms).
  destruct Hwm as (Hwret & sΓc' & Tb & Hbody & Hretlt & Hnth & Hqts & Hov & Hrecv & Hnm).
  destruct Hwms as (_ & sΓs' & Ts & _ & _ & _ & _ & _ & _ & Hnms).
  assert (Hsro : ro_scope (mscope (msignature mdef_s))) by (eapply cq_scope_ro; eauto).
  assert (Hsro' : ro_scope (mscope (msignature mdef'))) by (rewrite Hsc_eq; exact Hsro).
  destruct (Hnms Hsro) as [Hnmr_s Hnmp_s].
  destruct (Hnm Hsro') as [Hnmr' Hnmp'].
  (* lengths *)
  pose proof (cq_mapM_Forall2 _ _ _ _ _ Hgargs) as Fgargs.
  pose proof (cq_mapM_Forall2 _ _ _ _ _ Hzs) as Fzs.
  assert (Hlenp : length (mparams (msignature mdef')) = length vals).
  { rewrite <- (Forall2_length Hpar). rewrite <- (Forall2_length Harg).
    rewrite <- (Forall2_length Fgargs). apply Forall2_length in Fzs. exact Fzs. }
  exists (mreceiver (msignature mdef') :: mparams (msignature mdef')), sΓc', (mscope (msignature mdef')).
  split; [reflexivity|]. split; [exact Hsro'|]. split; [rewrite Hsc_eq; exact Hsub|]. split; [exact Hbody|].
  assert (Hmtr : r_muttype h ly = Some r) by (unfold r_muttype; rewrite Hoy; reflexivity).
  split.
  { apply cq_entry_config with (qr := r); auto.
    - eapply cq_stmt_wf_senv; exact Hbody.
    - eapply cq_lookup_valid; [exact Hall|exact Hzs].
    - simpl; lia.
    - intros i sqt Hsq. destruct i as [|k].
      + simpl in Hsq. inversion Hsq; subst sqt. simpl.
        eapply (cq_recv_typable CT h ly (rctype (rt_type oy)) Ty (mreceiver (msignature mdef_s))
                  (mreceiver (msignature mdef')) C' r qctx (rt_type oy)); eauto.
        unfold r_type; rewrite Hoy; reflexivity.
      + simpl in Hsq.
        destruct (cq_F2_nth_r _ _ _ _ _ Hpar k sqt Hsq) as (Ps & HPs & Hb & Hq).
        destruct (cq_F2_nth_r _ _ _ _ _ Harg k Ps HPs) as (A & HA & HAsub).
        destruct (cq_F2_nth_r _ _ _ _ _ Fgargs k A HA) as (z & Hz & Hzst).
        destruct (cq_F2_nth_l _ _ _ _ _ Fzs k z Hz) as (v & Hv & Hzv).
        simpl. rewrite Hv.
        destruct v as [|l]; [exact I|].
        assert (Hzlt : z < length sΓ) by (eapply cq_nth_Some_lt; exact Hzst).
        assert (Ht := Hty0 iot qctx Hthis Hmtc z Hzlt A Hzst).
        unfold runtime_getVal in Ht. unfold runtime_getVal in Hzv. rewrite Hzv in Ht.
        exact (cq_arg_typable CT h l A Ty Ps sqt r qctx Ht Hyq HAsub (cq_nm_nth _ k Ps Hnmp_s HPs) (cq_nm_nth _ k sqt Hnmp' Hsq) Hb Hq). }
  split.
  { intros i T HT. destruct i as [|k]; simpl in HT.
    - inversion HT; subst T. destruct Hnmr' as [E|[E|[E|E]]]; rewrite E; discriminate.
    - pose proof (cq_nm_nth _ _ _ Hnmp' HT) as H1. destruct H1 as [E|[E|[E|E]]]; rewrite E; discriminate. }
  intros h' rΓ'' retval Hwfc' Hgrow H0 Hretv.
  destruct Hwfc' as (_ & Hheap' & Hrenv' & _ & _ & Hty').
  destruct Hrenv' as (_ & _ & Hall').
  apply (cq_ret_config CT sΓ rΓ h h' retval x Tx Hwf0 Hct Hheap' Hgrow Hx0 Hgx).
  - rewrite Forall_forall in Hall'. apply Hall'. eapply nth_error_In. exact Hretv.
  - intros l ι qc Hl Hth Hmt'. subst retval.
    rewrite Hthis in Hth. inversion Hth; subst ι. rewrite Hmtc in Hmt'. inversion Hmt'; subst qc.
    assert (Hthis'' : get_this_var_mapping (vars rΓ'') = Some ly).
    { unfold runtime_getVal in H0. destruct (vars rΓ'') as [|v0 vs]; simpl in H0; [discriminate|].
      inversion H0; subst. reflexivity. }
    pose proof (Hty' ly r Hthis'' (cq_grow_muttype _ _ _ _ Hgrow Hmtr) _ Hretlt Tb Hnth) as Hr1.
    unfold runtime_getVal in Hr1. unfold runtime_getVal in Hretv. rewrite Hretv in Hr1.
    eapply (cq_ret_typable CT h' l Ty Tx Tb (mret (msignature mdef_s)) (mret (msignature mdef')) r qctx);
      eauto.
Qed.

(* The receiver variable (index 0) of a frame is never modified by a well-typed body. *)
Theorem cq_this_pres : forall CT s rΓ h res rΓ' h',
  eval_stmt CT rΓ h s res rΓ' h' -> res = OK ->
  forall mt sΓ sΓ' v, stmt_typing CT sΓ mt s sΓ' ->
  runtime_getVal rΓ 0 = Some v -> runtime_getVal rΓ' 0 = Some v.
Proof.
  intros CT s rΓ h res rΓ' h' H; induction H; intros Hres mt sΓ sΓ' v Hty Hv;
    try discriminate Hres; auto.
  - unfold runtime_getVal in *; simpl. destruct (vars rΓ) as [|v0 vs]; simpl in Hv; [discriminate|]. exact Hv.
  - inversion Hty; subst.
    unfold runtime_getVal in *; simpl. destruct (vars rΓ) as [|v0 vs]; simpl in Hv; [discriminate|].
    destruct x as [|x']; [congruence|]. simpl. exact Hv.
  - inversion Hty; subst.
    unfold runtime_getVal in *; simpl. destruct (vars rΓ) as [|v0 vs]; simpl in Hv; [discriminate|].
    destruct x as [|x']; [congruence|]. simpl. exact Hv.
  - inversion Hty; subst.
    + unfold runtime_getVal in *; simpl. destruct (vars rΓ) as [|v0 vs]; simpl in Hv; [discriminate|].
      destruct x as [|x']; [congruence|]. simpl. exact Hv.
    + unfold runtime_getVal in *; simpl. destruct (vars rΓ) as [|v0 vs]; simpl in Hv; [discriminate|].
      destruct x as [|x']; [congruence|]. simpl. exact Hv.
  - inversion Hty; subst.
    eapply IHeval_stmt2; eauto.
Qed.



(* ---------- list update ---------- *)
Lemma cg_nth_update_same : forall (X : Type) (l : list X) x v, x < length l ->
  nth_error (update x v l) x = Some v.
Proof.
  intros X l; induction l as [|a l IH]; intros x v H; simpl in H; [lia|].
  destruct x; simpl; [reflexivity|]. apply IH. lia.
Qed.

Lemma cg_nth_update_diff : forall (X : Type) (l : list X) x i v, i <> x ->
  nth_error (update x v l) i = nth_error l i.
Proof.
  intros X l; induction l as [|a l IH]; intros x i v H; [destruct x; reflexivity|].
  destruct x, i; simpl; try reflexivity; try (exfalso; apply H; reflexivity).
  apply IH. intro E; apply H; f_equal; exact E.
Qed.

(* ---------- qualifier facts ---------- *)
Definition cg_sh (a b : q) : Prop := a = Bot \/ b = RO \/ (a = b /\ a <> Lost).

Lemma cg_sharp : forall CT A B, qualified_type_subtype CT A B -> cg_sh (sqtype A) (sqtype B).
Proof.
  intros CT A B H; induction H; unfold cg_sh in *.
  - inversion Hqsub; subst; auto.
  - destruct IHqualified_type_subtype1 as [H1|[H1|[H1 H1']]];
    destruct IHqualified_type_subtype2 as [H2|[H2|[H2 H2']]].
    + left; exact H1.
    + left; exact H1.
    + left; exact H1.
    + exfalso; rewrite H1 in H2; discriminate.
    + right; left; exact H2.
    + right; left; congruence.
    + left; congruence.
    + right; left; exact H2.
    + right; right; split; [congruence|]. intro E; apply H2'; rewrite <- H1; exact E.
  - right; right; auto.
Qed.

Lemma cg_param_q : forall qT Ps P' A r,
  P' = RDM -> (qleq Ps P' \/ qleq (adapt_q r Ps) P') ->
  cg_sh A (vpa_mutability_qq_readonly_state qT Ps) ->
  A = Bot \/ (qT = Mut /\ A = Mut) \/ (qT = RDM /\ A = RDM) \/ (qT = Imm /\ A = Imm).
Proof.
  intros qT Ps P' A r HP Hd Hs. subst P'.
  unfold cg_sh, qleq, adapt_q in *.
  destruct qT, Ps, A, r; simpl in *; intuition (try discriminate; auto).
Qed.

Ltac cg_prune H := try (exfalso; revert H; clear; intuition discriminate).
Lemma cg_ret_q : forall qT Rs R' Tb Tx r,
  qT <> Bot -> (qT = Mut -> r = Mut_r) ->
  (qleq R' Rs \/ qleq R' (adapt_q r Rs)) ->
  cg_sh Tb R' -> cg_sh (vpa_mutability_qq_readonly_state qT Rs) Tx ->
  (Tx = Mut -> Tb = Bot \/ (qT = Mut /\ (Tb = Mut \/ Tb = RDM))) /\
  (Tx = RDM -> Tb = Bot \/ (qT = RDM /\ (Tb = Mut \/ Tb = RDM \/ (Tb = Imm /\ r = Imm_r)))).
Proof.
  intros qT Rs R' Tb Tx r Hb Hm Hd H1 H2.
  unfold cg_sh, qleq, adapt_q in *.
  destruct Tx; try (split; intros; discriminate);
  destruct qT; try (exfalso; apply Hb; reflexivity);
  destruct Rs, r; simpl in H2, Hd; cg_prune H2;
  destruct R'; simpl in Hd; cg_prune Hd; destruct Tb; simpl in H1; cg_prune H1;
  simpl in *; split; intros; try discriminate; intuition (try discriminate; auto).
Qed.

(* ---------- facts from wf_r_config ---------- *)
Lemma cg_obj_lt : forall h l o, runtime_getObj h l = Some o -> l < length h.
Proof. intros h l o H; apply nth_error_Some; unfold runtime_getObj in H; rewrite H; discriminate. Qed.

Lemma cg_typ : forall CT sΓ rΓ h i T l,
  wf_r_config CT sΓ rΓ h -> static_getType sΓ i = Some T -> runtime_getVal rΓ i = Some (Iot l) ->
  exists o, runtime_getObj h l = Some o /\ base_subtype CT (rctype (rt_type o)) (sctype T) /\
    sqtype T <> Bot /\ (sqtype T = Imm -> rqtype (rt_type o) = Imm_r).
Proof.
  intros CT sΓ rΓ h i T l [Hct [Hwh [Hwr [Hws [Hlen Hall]]]]] HT Hv.
  destruct Hwr as (Hpos & (iot & Hiot & Hlt) & Hforall).
  assert (Hio : exists o0, runtime_getObj h iot = Some o0).
  { destruct (runtime_getObj h iot) eqn:E; [eauto|]. exfalso. unfold runtime_getObj in E.
    apply nth_error_None in E. lia. }
  destruct Hio as [o0 Ho0].
  assert (Hq : r_muttype h iot = Some (rqtype (rt_type o0))) by (unfold r_muttype; rewrite Ho0; reflexivity).
  assert (Hi : i < length sΓ) by (apply nth_error_Some; unfold static_getType in HT; rewrite HT; discriminate).
  pose proof (Hall iot _ Hiot Hq i Hi T HT) as H.
  rewrite Hv in H. unfold wf_r_typable in H.
  destruct (r_type h l) as [rqt|] eqn:Er; [|contradiction].
  unfold r_type in Er. destruct (runtime_getObj h l) as [o|] eqn:Eo; [|discriminate].
  inversion Er; subst rqt. destruct H as [Hb Hqt].
  exists o. split; [reflexivity|]. split; [exact Hb|].
  destruct (rqtype (rt_type o0)), (rqtype (rt_type o)), (sqtype T); simpl in Hqt;
    split; try contradiction; try (intro; discriminate); try (intro E; discriminate E); try reflexivity; try (intros; discriminate).
Qed.

Lemma cg_val_lt : forall CT sΓ rΓ h i l,
  wf_r_config CT sΓ rΓ h -> runtime_getVal rΓ i = Some (Iot l) -> l < length h.
Proof.
  intros CT sΓ rΓ h i l [Hct [Hwh [Hwr _]]] Hv.
  destruct Hwr as (_ & _ & Hforall).
  rewrite Forall_forall in Hforall.
  assert (Hin : List.In (Iot l) (vars rΓ)) by (eapply nth_error_In; exact Hv).
  pose proof (Hforall _ Hin) as H. simpl in H.
  destruct (runtime_getObj h l) eqn:E; [|contradiction]. eapply cg_obj_lt; eauto.
Qed.

Lemma cg_this_lt : forall CT sΓ rΓ h t,
  wf_r_config CT sΓ rΓ h -> get_this_var_mapping rΓ.(vars) = Some t -> t < length h.
Proof.
  intros CT sΓ rΓ h t [Hct [Hwh [Hwr _]]] Ht.
  destruct Hwr as (_ & (iot & Hiot & Hlt) & _). rewrite Hiot in Ht; inversion Ht; subst. exact Hlt.
Qed.

Lemma cg_imm_lab : forall h n m k lab l, lab_ok h n m k lab -> r_muttype h l = Some Imm_r -> lab l = 0.
Proof.
  intros h n m k lab l [_ H] Hr. destruct (H l) as (_ & H2 & _).
  destruct (Nat.eq_dec (lab l) 0) as [E|E]; [exact E|].
  destruct (H2 E) as (_ & _ & H3). rewrite Hr in H3; discriminate.
Qed.

(* ---------- typing determinism (output env does not depend on the scope) ---------- *)
Lemma cg_typing_det : forall CT sΓ mt s sΓ1, stmt_typing CT sΓ mt s sΓ1 ->
  forall mt' sΓ2, stmt_typing CT sΓ mt' s sΓ2 -> sΓ1 = sΓ2.
Proof.
  intros CT sΓ mt s sΓ1 H; induction H; intros mt' sΓ2 H2; inversion H2; subst; try reflexivity.
  - match goal with H : stmt_typing _ _ _ s1 _ |- _ => pose proof (IHstmt_typing1 _ _ H) as E; subst end.
    eapply IHstmt_typing2; eauto.
Qed.

(* ---------- argument chain: callee parameter i <- caller variable z_i ---------- *)
Lemma cg_chain : forall CT sΓ rΓ Ty r zs ps pd argtypes vals,
  static_getType_list sΓ zs = Some argtypes ->
  runtime_lookup_list rΓ zs = Some vals ->
  Forall2 (fun arg T => qualified_type_subtype CT arg (vpa_mutability_tt_readonly_state Ty T)) argtypes ps ->
  Forall2 (fun p d => bsub CT (sctype p) (sctype d) /\
             (qleq (sqtype p) (sqtype d) \/ qleq (adapt_q r (sqtype p)) (sqtype d))) ps pd ->
  forall i P' l, nth_error pd i = Some P' -> nth_error vals i = Some (Iot l) ->
    exists z A Ps, static_getType sΓ z = Some A /\ runtime_getVal rΓ z = Some (Iot l) /\
       qualified_type_subtype CT A (vpa_mutability_tt_readonly_state Ty Ps) /\
       (qleq (sqtype Ps) (sqtype P') \/ qleq (adapt_q r (sqtype Ps)) (sqtype P')).
Proof.
  intros CT sΓ rΓ Ty r zs; induction zs as [|z zs IH]; intros ps pd argtypes vals Hs Hr Hf1 Hf2 i P' l Hp Hv.
  - unfold runtime_lookup_list in Hr; simpl in Hr. inversion Hr; subst. destruct i; discriminate.
  - unfold static_getType_list in Hs; simpl in Hs.
    destruct (static_getType sΓ z) as [A0|] eqn:E1; [|discriminate].
    destruct (mapM (fun x => static_getType sΓ x) zs) as [As|] eqn:E2; [|discriminate].
    inversion Hs; subst argtypes; clear Hs.
    unfold runtime_lookup_list in Hr; simpl in Hr.
    destruct (runtime_getVal rΓ z) as [v0|] eqn:E3; [|discriminate].
    destruct (mapM (fun x => runtime_getVal rΓ x) zs) as [vs|] eqn:E4; [|discriminate].
    inversion Hr; subst vals; clear Hr.
    inversion Hf1 as [|aa pp As1 ps1 Hqa Hf1']; subst. inversion Hf2 as [|pp2 dd ps2 pd1 Hbp Hf2']; subst.
    destruct i.
    + simpl in Hp, Hv. inversion Hp; subst. inversion Hv; subst.
      exists z, A0, pp. repeat split; auto. exact (proj2 Hbp).
    + simpl in Hp, Hv.
      destruct (IH ps1 pd1 As vs E2 E4 Hf1' Hf2' i P' l Hp Hv) as (z' & A & Ps & Hq).
      exists z', A, Ps. exact Hq.
Qed.

(* ---------- relabelling ---------- *)
Definition cg_rl (kk a : nat) (lab' : Lab) : Lab :=
  fun l => if Nat.eq_dec (lab' l) kk then a else lab' l.

Lemma cg_rl_hit : forall kk a lab' l, lab' l = kk -> cg_rl kk a lab' l = a.
Proof. intros; unfold cg_rl; destruct (Nat.eq_dec (lab' l) kk); [reflexivity|contradiction]. Qed.

Lemma cg_rl_miss : forall kk a lab' l, lab' l <> kk -> cg_rl kk a lab' l = lab' l.
Proof. intros; unfold cg_rl; destruct (Nat.eq_dec (lab' l) kk); [contradiction|reflexivity]. Qed.

Lemma cg_rl_eq : forall kk a lab' l l2, lab' l = lab' l2 -> cg_rl kk a lab' l = cg_rl kk a lab' l2.
Proof. intros; unfold cg_rl; rewrite H; reflexivity. Qed.

Lemma cg_rl_old : forall kk a lab' lab l, lab' l = lab l -> lab l <> kk -> cg_rl kk a lab' l = lab l.
Proof. intros. assert (Hn : lab' l <> kk) by (rewrite H; exact H0). rewrite (cg_rl_miss kk a lab' l Hn). exact H. Qed.

Lemma cg_lab_ok_ret : forall h h' n mm k lab lab' ly,
  lab_ok h' n (length h) (S k) lab' -> lab_ok h n mm k lab -> mm <= length h -> lab ly <= k ->
  (forall l, l < length h -> lab' l = lab l) ->
  lab_ok h' n mm k (cg_rl (S k) (lab ly) lab').
Proof.
  intros h h' n mm k lab lab' ly [Hk1 H'] [Hk0 H] Hmm Hly Hold.
  split; [exact Hk0|]. intro l. destruct (H' l) as (a & b & c).
  destruct (Nat.eq_dec (lab' l) (S k)) as [E|E].
  - rewrite (cg_rl_hit _ _ _ _ E). split; [exact Hly|]. split.
    + intro Hne. apply b. rewrite E; discriminate.
    + intro E2. pose proof (c E). lia.
  - rewrite (cg_rl_miss _ _ _ _ E). split; [lia|]. split; [exact b|].
    intro E2. destruct (Nat.lt_ge_cases l (length h)) as [Hl|Hl].
    + rewrite (Hold l Hl) in E2. destruct (H l) as (_ & _ & d). exact (d E2).
    + lia.
Qed.

Lemma cg_heap_lab_ret : forall CT h h' mm k t lab lab' ly,
  wf_heap CT h -> Grow h h' -> Frz CT (length h) h h' ->
  t < length h -> ly < length h -> lab ly <= k -> (forall l, lab l <= k) ->
  (forall l, l < length h -> lab' l = lab l) ->
  heap_lab CT h mm k t lab -> heap_lab CT h' (length h) (S k) ly lab' ->
  heap_lab CT h' mm k t (cg_rl (S k) (lab ly) lab').
Proof.
  intros CT h h' mm k t lab lab' ly Hwh Hgrow Hfrz Ht Hly Hlyk Hlk Hold Hc Hc'.
  intros l o kk l' fdef Ho Hk Hfl.
  destruct (Hc' l o kk l' fdef Ho Hk Hfl) as [R M]. split.
  - intro Hm. apply cg_rl_eq. exact (R Hm).
  - intros Hmf Hml.
    destruct (Nat.lt_ge_cases l (length h)) as [Hlt|Hge].
    + destruct Hgrow as [GL G]. destruct (G l Hlt) as (o0 & o1 & H0 & H1 & Hty).
      rewrite Ho in H1. inversion H1; subst o1. clear H1.
      assert (Hfl0 : FieldLookup CT (rctype (rt_type o0)) kk fdef) by (rewrite <- Hty; exact Hfl).
      assert (Hfl1 : FieldLookup CT (rctype (rt_type o0)) kk fdef) by exact Hfl0.
      destruct (Hfrz l o0 o kk fdef Hlt H0 Ho Hfl0 Hmf) as [Hne|Hnull].
      * assert (Hk0 : getVal (fields_map o0) kk = Some (Iot l')) by (unfold getVal in *; rewrite Hne; exact Hk).
        pose proof (wf_heap_loc_lt CT h l o0 kk l' Hwh H0 Hk0) as Hl'lt.
        destruct (Hc l o0 kk l' fdef H0 Hk0 Hfl0) as [_ M0].
        assert (Hl1 : lab' l' = lab l') by (apply Hold; exact Hl'lt).
        assert (Hl2 : lab' l = lab l) by (apply Hold; exact Hlt).
        assert (Hl3 : lab' t = lab t) by (apply Hold; exact Ht).
        destruct (M0 Hmf Hml) as [E|[E|[E1 E2]]].
        -- left. rewrite (cg_rl_old (S k) (lab ly) lab' lab l' Hl1 (ltac:(pose proof (Hlk l'); lia))).
           rewrite (cg_rl_old (S k) (lab ly) lab' lab l Hl2 (ltac:(pose proof (Hlk l); lia))). exact E.
        -- right; left. rewrite (Grow_muttype h h' l (conj GL G) Hlt). exact E.
        -- right; right.
           rewrite (cg_rl_old (S k) (lab ly) lab' lab l' Hl1 (ltac:(pose proof (Hlk l'); lia))).
           rewrite (cg_rl_old (S k) (lab ly) lab' lab l Hl2 (ltac:(pose proof (Hlk l); lia))).
           rewrite (cg_rl_old (S k) (lab ly) lab' lab t Hl3 (ltac:(pose proof (Hlk t); lia))).
           split; assumption.
      * rewrite Hk in Hnull; discriminate.
    + destruct (M Hmf (ltac:(lia))) as [E|[E|[E1 E2]]].
      * left. apply cg_rl_eq. exact E.
      * right; left. exact E.
      * left. assert (Hly' : lab' ly = lab ly) by (apply Hold; exact Hly).
        rewrite (cg_rl_hit _ _ _ _ E2).
        assert (Hne : lab' l <> S k) by (rewrite E1; rewrite Hly'; pose proof (Hlk ly); lia).
        rewrite (cg_rl_miss (S k) (lab ly) lab' l Hne).
        rewrite E1. symmetry. exact Hly'.
Qed.

Lemma cg_call_inv : forall CT sΓ mt x m y zs sΓ', ro_scope mt ->
  stmt_typing CT sΓ mt (SCall x m y zs) sΓ' ->
  exists Tx Ty argtypes mds, sΓ' = sΓ /\ static_getType sΓ x = Some Tx /\ static_getType sΓ y = Some Ty /\
   static_getType_list sΓ zs = Some argtypes /\ FindMethodWithName CT (sctype Ty) m mds /\ x <> 0 /\
   qualified_type_subtype CT (vpa_mutability_tt_readonly_state Ty (mret (msignature mds))) Tx /\
   Forall2 (fun arg T => qualified_type_subtype CT arg (vpa_mutability_tt_readonly_state Ty T))
     argtypes (mparams (msignature mds)).
Proof.
  intros CT sΓ mt x m y zs sΓ' Hmt Hty. inversion Hty; subst.
  - exfalso. destruct Hscope as [H|[H _]]; destruct Hmt as [H0|H0]; rewrite H in H0; discriminate.
  - eexists _, _, _, _. repeat split; eauto.
Qed.

Lemma callG : forall CT sΓ rΓ h mt x m y zs sΓ' ly cy mdef' vals n mm k lab sΓc sΓc' sc,
  ro_scope mt -> wf_r_config CT sΓ rΓ h -> GInv CT sΓ rΓ h n mm k lab -> n <= length h -> mm <= length h ->
  stmt_typing CT sΓ mt (SCall x m y zs) sΓ' ->
  runtime_getVal rΓ y = Some (Iot ly) -> r_basetype h ly = Some cy ->
  FindMethodWithName CT cy m mdef' -> runtime_lookup_list rΓ zs = Some vals ->
  sΓc = mreceiver (msignature mdef') :: mparams (msignature mdef') ->
  ro_scope sc -> method_scope_subtype sc mt ->
  stmt_typing CT sΓc sc (mbody_stmt (Syntax.mbody mdef')) sΓc' ->
  wf_r_config CT sΓc (mkr_env (Iot ly :: vals)) h ->
  (forall i T, static_getType sΓc i = Some T -> sqtype T <> Mut) ->
  GInv CT sΓc (mkr_env (Iot ly :: vals)) h n (length h) (S k) lab /\
  (forall h' rΓ'' retval lab',
      wf_r_config CT sΓc' rΓ'' h' -> GInv CT sΓc' rΓ'' h' n (length h) (S k) lab' -> Grow h h' ->
      get_this_var_mapping rΓ''.(vars) = Some ly ->
      (forall l, l < length h -> lab' l = lab l) -> Frz CT (length h) h h' ->
      runtime_getVal rΓ'' (mreturn (Syntax.mbody mdef')) = Some retval ->
      wf_r_config CT sΓ' (set_vars rΓ (update x retval rΓ.(vars))) h' ->
      exists lab'',
        GInv CT sΓ' (set_vars rΓ (update x retval rΓ.(vars))) h' n mm k lab'' /\
        (forall l, l < length h -> lab'' l = lab l)).
Proof.
  intros CT sΓ rΓ h mt x m y zs sΓ' ly cy mdef' vals n mm k lab sΓc sΓc' sc
    Hmt Hw Hg Hn Hmm Hty Hy Hbase Hf Hzs Hsig Hsc Hsub Hbody Hwc Hnm.
  destruct (cg_call_inv CT sΓ mt x m y zs sΓ' Hmt Hty)
    as (Tx & Ty & argtypes & mds & Hs' & HgetX & HgetY & HgetA & HfindS & Hxn & Hretsub & Hargsub).
  subst sΓ'.
  destruct Hw as [Hct [Hwh [Hwr [Hws [Hlen Hall]]]]]. 
  pose proof (conj Hct (conj Hwh (conj Hwr (conj Hws (conj Hlen Hall))))) as Hw.
  destruct (cg_typ CT sΓ rΓ h y Ty ly Hw HgetY Hy) as (oy & Hoy & Hbs & HTyBot & HTyImm).
  assert (Hcy : cy = rctype (rt_type oy)).
  { unfold r_basetype in Hbase. rewrite Hoy in Hbase. inversion Hbase; reflexivity. }
  set (r := rqtype (rt_type oy)) in *.
  assert (Hrq : rq_agrees CT r cy) by (rewrite Hcy; exact (obj_rq_agrees CT h ly oy Hwh Hoy)).
  assert (Hbsub : bsub CT cy (sctype Ty)) by (rewrite Hcy; right; exact Hbs).
  destruct (dispatch_facts CT cy (sctype Ty) m mds mdef' r Hct Hbsub HfindS Hf Hrq)
    as (Hscope & Hrbs & Hrq2 & Hpar & Hrec).
  destruct (find_method_wf CT cy m mdef' Hct Hf) as (C' & _ & Hwfm).
  unfold wf_method in Hwfm. simpl in Hwfm.
  destruct Hwfm as (_ & sΓm & Tb & Hbm & Hlt & Hnth & Hsubret & _).
  subst sΓc.
  pose proof (cg_typing_det _ _ _ _ _ Hbm _ _ Hbody) as Hdet. subst sΓm.
  destruct Hg as (Hlo & t & Hfl & Hhl).
  destruct Hfl as (Hth & Hfr).
  assert (Hlylt : ly < length h) by (eapply cg_obj_lt; exact Hoy).
  assert (Hlk : forall l, lab l <= k) by (destruct Hlo as [_ H]; intro l; exact (proj1 (H l))).
  assert (Hlyk : lab ly <= k) by apply Hlk.
  assert (HlyM : sqtype Ty = Mut -> lab ly = k).
  { intro E. pose proof (Hfr y Ty ly HgetY Hy) as H. rewrite E in H. exact H. }
  assert (HlyR : sqtype Ty = RDM -> lab ly = lab t).
  { intro E. pose proof (Hfr y Ty ly HgetY Hy) as H. rewrite E in H. exact H. }
  assert (Hrmut : r_muttype h ly = Some r) by (unfold r_muttype; rewrite Hoy; reflexivity).
  assert (HlyI : r = Imm_r -> lab ly = 0) by (intro E; eapply cg_imm_lab; [exact Hlo|]; rewrite Hrmut; rewrite E; reflexivity).
  assert (HMr : sqtype Ty = Mut -> r = Mut_r).
  { intro E. pose proof (HlyM E) as H1. destruct Hlo as [Hk1 Hlo'].
    destruct (Hlo' ly) as (_ & H2 & _). assert (lab ly <> 0) by lia.
    destruct (H2 H) as (_ & _ & H3). rewrite Hrmut in H3. inversion H3. reflexivity. }
  assert (HE : GInv CT (mreceiver (msignature mdef') :: mparams (msignature mdef')) (mkr_env (Iot ly :: vals)) h n (length h) (S k) lab).
  { split.
    - destruct Hlo as [Hk1 Hlo']. split; [lia|]. intro l. destruct (Hlo' l) as (a & b & c).
      split; [lia|]. split; [exact b|]. intro E. lia.
    - exists ly. split.
      + split; [reflexivity|]. intros i T l HT Hv.
        destruct (sqtype T) eqn:EQ; try exact I.
        * exfalso. exact (Hnm i T HT EQ).
        * destruct i as [|j].
          -- unfold static_getType in HT; simpl in HT. unfold runtime_getVal in Hv; simpl in Hv.
             inversion Hv; subst. reflexivity.
          -- unfold static_getType in HT; simpl in HT. unfold runtime_getVal in Hv; simpl in Hv.
             destruct (cg_chain CT sΓ rΓ Ty r zs _ _ argtypes vals HgetA Hzs Hargsub Hpar j T l HT Hv)
               as (z & A & Ps & HzA & Hzv & HsubA & Hd).
             pose proof (cg_sharp _ _ _ HsubA) as Hsh. simpl in Hsh.
             destruct (cg_typ CT sΓ rΓ h z A l Hw HzA Hzv) as (oz & Hoz & _ & HABot & HAImm).
             destruct (cg_param_q (sqtype Ty) (sqtype Ps) (sqtype T) (sqtype A) r EQ Hd Hsh)
               as [H|[[H1 H2]|[[H1 H2]|[H1 H2]]]].
             ++ exfalso; exact (HABot H).
             ++ pose proof (Hfr z A l HzA Hzv) as H3. rewrite H2 in H3. rewrite (HlyM H1). exact H3.
             ++ pose proof (Hfr z A l HzA Hzv) as H3. rewrite H2 in H3. rewrite (HlyR H1). exact H3.
             ++ pose proof (HAImm H2) as H3. pose proof (HTyImm H1) as H4.
                assert (Hr1 : r_muttype h l = Some Imm_r) by (unfold r_muttype; rewrite Hoz; rewrite H3; reflexivity).
                rewrite (cg_imm_lab _ _ _ _ _ _ Hlo Hr1). symmetry. apply HlyI. exact H4.
      + intros l o kk l' fdef Ho Hk Hfl'.
        destruct (Hhl l o kk l' fdef Ho Hk Hfl') as [R M].
        split; [exact R|]. intros _ Hm. exfalso. pose proof (cg_obj_lt _ _ _ Ho). lia. }
  split; [exact HE|].
  intros h' rΓ'' retval lab' Hwf'' Hg'' Hgrow Hthis'' Hold Hfrz Hret Hwcall.
  exists (cg_rl (S k) (lab ly) lab').
  destruct Hg'' as (Hlo'' & t'' & Hfl'' & Hhl'').
  destruct Hfl'' as (Hth'' & Hfr'').
  rewrite Hthis'' in Hth''. inversion Hth''; subst t''. clear Hth''.
  assert (Hlylab : lab' ly = lab ly) by (apply Hold; exact Hlylt).
  assert (Htlt : t < length h) by (eapply cg_this_lt; [exact Hw|exact Hth]).
  assert (Hold2 : forall l, l < length h -> cg_rl (S k) (lab ly) lab' l = lab l).
  { intros l Hl. apply cg_rl_old; [apply Hold; exact Hl|]. pose proof (Hlk l); lia. }
  (* the returned value *)
  assert (Hretfacts : forall l, retval = Iot l ->
     (sqtype Tx = Mut -> cg_rl (S k) (lab ly) lab' l = k) /\
     (sqtype Tx = RDM -> cg_rl (S k) (lab ly) lab' l = lab t)).
  { intros l Hrl. subst retval.
    assert (HTb : static_getType sΓc' (mreturn (Syntax.mbody mdef')) = Some Tb) by (unfold static_getType; exact Hnth).
    destruct (cg_typ CT sΓc' rΓ'' h' _ Tb l Hwf'' HTb Hret) as (ob & Hob & _ & HTbBot & HTbImm).
    pose proof (Hfr'' _ Tb l HTb Hret) as Hcal.
    pose proof (cg_sharp _ _ _ Hsubret) as Hs1.
    pose proof (cg_sharp _ _ _ Hretsub) as Hs2. simpl in Hs2.
    destruct (cg_ret_q (sqtype Ty) (sqtype (mret (msignature mds))) (sqtype (mret (msignature mdef')))
                (sqtype Tb) (sqtype Tx) r HTyBot HMr Hrq2 Hs1 Hs2) as [Hm1 Hm2].
    assert (HM : forall E : sqtype Tb = Mut, lab' l = S k) by (intro E; rewrite E in Hcal; exact Hcal).
    assert (HR : forall E : sqtype Tb = RDM, lab' l = lab ly) by (intro E; rewrite E in Hcal; rewrite Hcal; exact Hlylab).
    assert (HMl : sqtype Tb = Mut -> cg_rl (S k) (lab ly) lab' l = lab ly) by (intro E; apply cg_rl_hit; apply HM; exact E).
    assert (HRl : sqtype Tb = RDM -> cg_rl (S k) (lab ly) lab' l = lab ly).
    { intro E. assert (Hne : lab' l <> S k) by (rewrite (HR E); lia).
      rewrite (cg_rl_miss (S k) (lab ly) lab' l Hne). apply HR; exact E. }
    split.
    - intro HX. destruct (Hm1 HX) as [H|[H1 [H2|H2]]]; [exfalso; exact (HTbBot H)| |].
      + rewrite (HMl H2). exact (HlyM H1).
      + rewrite (HRl H2). exact (HlyM H1).
    - intro HX. destruct (Hm2 HX) as [H|[H1 [H2|[H2|[H2 H3]]]]]; [exfalso; exact (HTbBot H)| | |].
      + rewrite (HMl H2). exact (HlyR H1).
      + rewrite (HRl H2). exact (HlyR H1).
      + pose proof (HTbImm H2) as H4.
        assert (Hr1 : r_muttype h' l = Some Imm_r) by (unfold r_muttype; rewrite Hob; rewrite H4; reflexivity).
        pose proof (cg_imm_lab _ _ _ _ _ _ Hlo'' Hr1) as H5.
        assert (Hne : lab' l <> S k) by (rewrite H5; discriminate).
        rewrite (cg_rl_miss (S k) (lab ly) lab' l Hne). rewrite H5.
        rewrite <- (HlyR H1). symmetry. apply HlyI. exact H3. }
  split.
  - split.
    + eapply cg_lab_ok_ret; eauto.
    + exists t. split.
      * split.
        -- unfold set_vars; simpl.
           destruct (vars rΓ) as [|v0 rest]; [discriminate|].
           destruct x; [exfalso; apply Hxn; reflexivity|]. simpl. exact Hth.
        -- intros i T l HT Hv. unfold runtime_getVal, set_vars in Hv; simpl in Hv.
           destruct (Nat.eq_dec i x) as [Hix|Hix].
           ++ subst i. rewrite HgetX in HT. inversion HT; subst T.
              assert (Hxl : x < length (vars rΓ)).
              { rewrite <- Hlen. apply nth_error_Some. unfold static_getType in HgetX. rewrite HgetX. discriminate. }
              rewrite (cg_nth_update_same _ _ _ _ Hxl) in Hv. inversion Hv; subst retval.
              destruct (Hretfacts l eq_refl) as [Ha Hb].
              destruct (sqtype Tx) eqn:EQ; try exact I.
              ** exact (Ha eq_refl).
              ** rewrite (Hold2 t Htlt). exact (Hb eq_refl).
           ++ rewrite (cg_nth_update_diff _ _ _ _ _ Hix) in Hv.
              pose proof (Hfr i T l HT Hv) as H.
              assert (Hllt : l < length h) by (eapply cg_val_lt; [exact Hw|exact Hv]).
              destruct (sqtype T) eqn:EQ; try exact I.
              ** rewrite (Hold2 l Hllt). exact H.
              ** rewrite (Hold2 l Hllt). rewrite (Hold2 t Htlt). exact H.
      * eapply cg_heap_lab_ret; eauto.
  - exact Hold2.
Qed.

(* ---------- the `this` variable is never overwritten by a well-typed statement ---------- *)
Lemma this_pres : forall CT s rΓ h res rΓ' h',
  eval_stmt CT rΓ h s res rΓ' h' -> res = OK ->
  forall mt sΓ sΓ', stmt_typing CT sΓ mt s sΓ' ->
  forall t, get_this_var_mapping rΓ.(vars) = Some t -> get_this_var_mapping rΓ'.(vars) = Some t.
Proof.
  intros CT s rΓ h res rΓ' h' H; induction H; intros Hres mt sΓ sΓ' Hty t Ht;
    try discriminate Hres; simpl in *; auto.
  - destruct (vars rΓ) as [|v vs]; [discriminate|]. simpl in *. exact Ht.
  - inversion Hty; subst. destruct x; [exfalso; apply Hnot_rcv; reflexivity|].
    destruct (vars rΓ) as [|v vs]; [discriminate|]. simpl in *. exact Ht.
  - inversion Hty; subst. destruct x; [exfalso; apply Hnot_rcv; reflexivity|].
    destruct (vars rΓ) as [|v vs]; [discriminate|]. simpl in *. exact Ht.
  - inversion Hty; subst.
    + destruct x; [exfalso; apply Hnot_rcv; reflexivity|].
      destruct (vars rΓ) as [|v vs]; [discriminate|]. simpl in *. exact Ht.
    + destruct x; [exfalso; apply Hnot_rcv; reflexivity|].
      destruct (vars rΓ) as [|v vs]; [discriminate|]. simpl in *. exact Ht.
  - inversion Hty; subst. eapply IHeval_stmt2; eauto.
Qed.

Lemma case_call : forall CT rΓ h x y m zs vals ly cy mdef mbody0 mstmt mret0 h' rΓ' rΓ'' rΓ''' retval mt sΓ sΓ',
  ro_scope mt ->
  runtime_getVal rΓ y = Some (Iot ly) -> r_basetype h ly = Some cy ->
  (FindMethodWithName CT cy m mdef /\ mbody0 = Syntax.mbody mdef) ->
  mstmt = mbody0.(mbody_stmt) -> mret0 = mbody0.(mreturn) ->
  runtime_lookup_list rΓ zs = Some vals -> rΓ' = mkr_env (Iot ly :: vals) ->
  eval_stmt CT rΓ' h mstmt OK rΓ'' h' ->
  (forall sΓ0 sc sΓ0', ro_scope sc -> stmt_typing CT sΓ0 sc mstmt sΓ0' ->
     MainP CT sc mstmt sΓ0 sΓ0' rΓ' h rΓ'' h') ->
  runtime_getVal rΓ'' mret0 = Some retval ->
  rΓ''' = set_vars rΓ (update x retval rΓ.(vars)) ->
  stmt_typing CT sΓ mt (SCall x m y zs) sΓ' ->
  MainP CT mt (SCall x m y zs) sΓ sΓ' rΓ h rΓ''' h'.
Proof.
  intros CT rΓ h x y m zs vals ly cy mdef mbody0 mstmt mret0 h' rΓ' rΓ'' rΓ''' retval mt sΓ sΓ'
    Hmt Hy Hbase [Hf Hb] Hst Hret Hzs Hfr Hev IH Hrv Henv Hty.
  subst mbody0 mstmt mret0 rΓ' rΓ'''.
  unfold MainP, Concl. intros n mm k lab Hw Hg Hn Hmm.
  destruct (callQ CT sΓ rΓ h mt x m y zs sΓ' ly cy mdef vals Hmt Hw Hty Hy Hbase Hf Hzs)
    as (sΓc & sΓc' & sc & Hsig & Hsc & Hsub & Hbody & Hwc & Hnm & Hretq).
  destruct (callG CT sΓ rΓ h mt x m y zs sΓ' ly cy mdef vals n mm k lab sΓc sΓc' sc Hmt Hw Hg Hn Hmm Hty Hy Hbase Hf Hzs Hsig Hsc Hsub Hbody Hwc Hnm)
    as (HgC & HR).
  pose proof (IH sΓc sc sΓc' Hsc Hbody) as M. unfold MainP, Concl in M.
  assert (Hthis : get_this_var_mapping (mkr_env (Iot ly :: vals)).(vars) = Some ly) by reflexivity.
  destruct (M n (length h) (S k) lab Hwc HgC Hn (le_n _))
    as (lab' & Hwf' & Hg' & Hp & Hlab' & Hfrz).
  pose proof (this_pres CT _ _ _ _ _ _ Hev eq_refl sc sΓc sΓc' Hbody ly Hthis) as Hthis'.
  assert (Hv0 : runtime_getVal rΓ'' 0 = Some (Iot ly)).
  { unfold runtime_getVal. destruct rΓ'' as [vs]. simpl in Hthis' |- *. destruct vs as [|v vs]; [discriminate|]. destruct v; [discriminate|]. simpl in *. inversion Hthis'; reflexivity. }
  pose proof (Hretq h' rΓ'' retval Hwf' (proj1 (proj2 Hp)) Hv0 Hrv) as Hwcall.
  destruct (HR h' rΓ'' retval lab' Hwf' Hg' (proj1 (proj2 Hp)) Hthis' Hlab' Hfrz Hrv Hwcall)
    as (lab'' & Hg'' & Hlab'').
  exists lab''. split; [exact Hwcall|]. split; [exact Hg''|]. split.
  - eapply Pres_weaken; eauto.
  - split; [exact Hlab''|]. eapply Frz_mono; [exact Hmm|exact Hfrz].
Qed.

(* ---------- skip / seq ---------- *)
Lemma case_skip : forall CT rΓ h mt sΓ sΓ',
  stmt_typing CT sΓ mt SSkip sΓ' -> MainP CT mt SSkip sΓ sΓ' rΓ h rΓ h.
Proof.
  intros CT rΓ h mt sΓ sΓ' Hty. inversion Hty; subst.
  unfold MainP, Concl; intros n m k lab Hw Hg Hn Hm. exists lab.
  split; [exact Hw|]. split; [exact Hg|]. split; [apply Pres_refl; exact Hn|].
  split; [intros; reflexivity|]. apply Frz_refl.
Qed.

Lemma case_seq : forall CT mt s1 s2 sΓ sΓ1 sΓ' rΓ h rΓ1 h1 rΓ2 h2,
  MainP CT mt s1 sΓ sΓ1 rΓ h rΓ1 h1 -> MainP CT mt s2 sΓ1 sΓ' rΓ1 h1 rΓ2 h2 ->
  MainP CT mt (SSeq s1 s2) sΓ sΓ' rΓ h rΓ2 h2.
Proof.
  unfold MainP, Concl; intros CT mt s1 s2 sΓ sΓ1 sΓ' rΓ h rΓ1 h1 rΓ2 h2 M1 M2 n m k lab Hw Hg Hn Hm.
  destruct (M1 n m k lab Hw Hg Hn Hm) as (l1 & Hw1 & Hg1 & Hp1 & Hl1 & Hf1).
  assert (Hn1 : n <= length h1) by (destruct Hp1 as [a [[b c] d]]; lia).
  assert (Hm1 : m <= length h1) by (destruct Hp1 as [a [[b c] d]]; lia).
  destruct (M2 n m k l1 Hw1 Hg1 Hn1 Hm1) as (l2 & Hw2 & Hg2 & Hp2 & Hl2 & Hf2).
  exists l2. split; [exact Hw2|]. split; [exact Hg2|]. split.
  - eapply Pres_trans; eauto.
  - split.
    + intros l Hl. destruct Hp1 as [a [[b c] d]]. transitivity (l1 l); [apply Hl2; lia|apply Hl1; exact Hl].
    + destruct Hp1 as [a [Gr d]]. eapply Frz_trans; eauto.
Qed.

Theorem main_stmt : forall CT s rΓ h res rΓ' h',
  eval_stmt CT rΓ h s res rΓ' h' -> res = OK ->
  forall mt sΓ sΓ', ro_scope mt -> stmt_typing CT sΓ mt s sΓ' ->
  MainP CT mt s sΓ sΓ' rΓ h rΓ' h'.
Proof.
  intros CT s rΓ h res rΓ' h' H; induction H; intros Hres mt sΓ sΓ' Hmt Hty;
    try discriminate Hres.
  - eapply case_skip; eauto.
  - eapply case_local; eauto.
  - eapply case_assign; eauto.
  - eapply case_fldwrite; eauto.
  - eapply case_new; eauto.
  - destruct Hfind as [Hf Hb].
    eapply case_call; eauto.
  - inversion Hty; subst.
    eapply case_seq.
    + eapply IHeval_stmt1; eauto.
    + eapply IHeval_stmt2; eauto.
Qed.

Lemma GInv_empty : forall CT sΓ rΓ h n m,
  (exists t, get_this_var_mapping rΓ.(vars) = Some t) ->
  (forall i T, static_getType sΓ i = Some T -> sqtype T <> Mut) ->
  GInv CT sΓ rΓ h n m 1 (fun _ => 0).
Proof.
  intros CT sΓ rΓ h n m [t Ht] Hnm. unfold GInv. split.
  - unfold lab_ok. split; [lia|]. intros l. split; [lia|]. split; [intros H; exfalso; apply H; reflexivity|]. intros H; discriminate.
  - exists t. split.
    + unfold frame_lab. split; [exact Ht|]. intros i T l HT Hv. destruct (sqtype T) eqn:E; try exact I.
      * exfalso. apply (Hnm i T HT). rewrite E. reflexivity.
      * reflexivity.
    + unfold heap_lab. intros l o kk l' fdef Ho Hk Hfl. split; intros; [reflexivity|]. left; reflexivity.
Qed.

Lemma top_call : forall CT sΓ rΓ h mt x m y zs sΓ' rΓ' h' ly vals,
  ro_scope mt -> wf_r_config CT sΓ rΓ h ->
  stmt_typing CT sΓ mt (SCall x m y zs) sΓ' ->
  eval_stmt CT rΓ h (SCall x m y zs) OK rΓ' h' ->
  runtime_getVal rΓ y = Some (Iot ly) -> runtime_lookup_list rΓ zs = Some vals ->
  Pres CT mt (length h) h h'.
Proof.
  intros CT sΓ rΓ h mt x m y zs sΓ' rΓ' h' ly vals Hmt Hwf Hty Hev Hy Hzs.
  inversion Hev; subst; try discriminate.
  rewrite Hy in Hval_y; inversion Hval_y; subst.
  rewrite Hzs in Hargs; inversion Hargs; subst.
  destruct Hfind as [Hf Hb]. subst.
  destruct (callQ CT sΓ rΓ h mt x m y zs sΓ' ly0 cy mdef vals0 Hmt Hwf Hty Hy Hbase Hf Hzs)
    as (sΓc & sΓc' & sc & Hsig & Hsc & Hsub & Hbody & Hwfc & Hnm & _).
  pose proof (main_stmt CT _ _ _ _ _ _ Heval_body eq_refl sc sΓc sΓc' Hsc Hbody) as M.
  unfold MainP, Concl in M.
  assert (Hthis : exists t, get_this_var_mapping (mkr_env (Iot ly0 :: vals0)).(vars) = Some t)
    by (exists ly0; reflexivity).
  destruct (M (length h) (length h) 1 (fun _ => 0) Hwfc (GInv_empty CT sΓc _ h (length h) (length h) Hthis Hnm) (le_n _) (le_n _))
    as (lab' & _ & _ & Hp & _).
  eapply Pres_weaken; eauto.
Qed.

(* ================= target theorems ================= *)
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
  pose proof (top_call CT sΓ rΓ h mt x mindex y zs sΓ' rΓ' h' ly vals Hreadonly_scope Hwf Htyping Heval Hget_y Hget_zs) as [Hn [[Hlen Hg] Hp]].
  assert (Hl : loc_arg < length h).
  { apply nth_error_Some. unfold runtime_getObj in Harg_obj. rewrite Harg_obj. discriminate. }
  destruct (Hg loc_arg Hl) as (o & o' & H1 & H2 & H3).
  rewrite Harg_obj in H1; inversion H1; subst o.
  destruct o' as [rt' fm']. simpl in H3. subst rt'.
  exists fm'. split; [exact H2|].
  apply (Hp loc_arg _ _ Hl Harg_obj H2 f). simpl.
  destruct Hreadonly_scope as [Hm|Hm]; subst; simpl; auto.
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
  pose proof (top_call CT sΓ rΓ h TransitiveState x mindex y zs sΓ' rΓ' h' ly vals (or_intror eq_refl) Hwf Htyping Heval Hget_y Hget_zs) as [Hn [[Hlen Hg] Hp]].
  assert (Hl : loc_arg < length h).
  { apply nth_error_Some. unfold runtime_getObj in Harg_obj. rewrite Harg_obj. discriminate. }
  destruct (Hg loc_arg Hl) as (o & o' & H1 & H2 & H3).
  rewrite Harg_obj in H1; inversion H1; subst o.
  destruct o' as [rt' fm']. simpl in H3. subst rt'.
  exists fm'. split; [exact H2|].
  apply (Hp loc_arg _ _ Hl Harg_obj H2 f). simpl. exact I.
Qed.
