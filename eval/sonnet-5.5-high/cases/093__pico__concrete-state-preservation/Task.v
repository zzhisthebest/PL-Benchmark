From Stdlib Require Import List Lia.

From Stdlib Require String.

Import ListNotations.

Require Import Syntax Notations Helpers Typing Subtyping Bigstep ViewpointAdaptation Reachability ConcreteState.

(* ---------- generic list helpers ---------- *)

Lemma update_length {X} (i : nat) (v : X) l : length (update i v l) = length l.
Proof. revert i; induction l; intros [|i]; simpl; auto. Qed.

Lemma update_nth_same {X} (i : nat) (v : X) l :
  i < length l -> nth_error (update i v l) i = Some v.
Proof.
  revert i; induction l; intros [|i] H; simpl in *; try lia; auto.
  apply IHl; lia.
Qed.

Lemma update_nth_other {X} (i j : nat) (v : X) l :
  i <> j -> nth_error (update i v l) j = nth_error l j.
Proof.
  revert i j; induction l; intros [|i] [|j] H; simpl; auto; try congruence.
Qed.

Lemma Forall2_nth_l {A B} (R : A -> B -> Prop) l1 l2 :
  Forall2 R l1 l2 -> forall i a, nth_error l1 i = Some a ->
  exists b, nth_error l2 i = Some b /\ R a b.
Proof.
  induction 1; intros [|i] a0 Hn0; simpl in Hn0; try discriminate.
  - inversion Hn0; subst. exists y. split; [reflexivity|assumption].
  - eauto.
Qed.

Lemma Forall2_nth_r {A B} (R : A -> B -> Prop) l1 l2 :
  Forall2 R l1 l2 -> forall i b, nth_error l2 i = Some b ->
  exists a, nth_error l1 i = Some a /\ R a b.
Proof.
  induction 1; intros [|i] a0 Hn0; simpl in Hn0; try discriminate.
  - inversion Hn0; subst. exists x. split; [reflexivity|assumption].
  - eauto.
Qed.

Lemma Forall2_from_nth {A B} (R : A -> B -> Prop) (l1 : list A) (l2 : list B) :
  length l1 = length l2 ->
  (forall i a, nth_error l1 i = Some a -> exists b, nth_error l2 i = Some b /\ R a b) ->
  Forall2 R l1 l2.
Proof.
  revert l2; induction l1; intros [|b l2] Hl H; simpl in Hl; try discriminate.
  - constructor.
  - constructor.
    + destruct (H 0 a eq_refl) as [b' [Hb HR]]. simpl in Hb. inversion Hb; subst; exact HR.
    + apply IHl1; [lia|]. intros i a' Ha'. apply (H (S i) a' Ha').
Qed.

Lemma Forall2_update_l {A B} (R : A -> B -> Prop) (l1 : list A) (l2 : list B) :
  Forall2 R l1 l2 -> forall i a b, nth_error l2 i = Some b -> R a b ->
  Forall2 R (update i a l1) l2.
Proof.
  induction 1; intros [|i] a0 b0 Hn HR; simpl in *; try discriminate.
  - inversion Hn; subst. constructor; auto.
  - constructor; eauto.
Qed.

Lemma Forall2_update_r {A B} (R : A -> B -> Prop) (l1 : list A) (l2 : list B) :
  Forall2 R l1 l2 -> forall i a b, nth_error l1 i = Some a -> R a b ->
  Forall2 R l1 (update i b l2).
Proof.
  induction 1; intros [|i] a0 b0 Hn HR; simpl in *; try discriminate.
  - inversion Hn; subst. constructor; auto.
  - constructor; eauto.
Qed.

Lemma Forall2_compose3 {A B C D} (R1 : A -> B -> Prop) (R2 : A -> C -> Prop)
  (R3 : C -> D -> Prop) (R4 : D -> B -> Prop) la lb lc ld :
  Forall2 R1 la lb -> Forall2 R2 la lc -> Forall2 R3 lc ld ->
  (forall a b c d, R1 a b -> R2 a c -> R3 c d -> R4 d b) ->
  Forall2 R4 ld lb.
Proof.
  intros H1 H2 H3 Hf. revert lc ld H2 H3.
  induction H1; intros lc ld H2 H3; inversion H2; subst; inversion H3; subst; constructor; eauto.
Qed.

Lemma Forall2_trans' {A} (R : A -> A -> Prop) (Htr : forall a b c, R a b -> R b c -> R a c) l1 l2 l3 :
  Forall2 R l1 l2 -> Forall2 R l2 l3 -> Forall2 R l1 l3.
Proof.
  intros H1; revert l3; induction H1; intros l3 H2; inversion H2; subst; constructor; eauto.
Qed.

Lemma mapM_length {A B} (f : A -> option B) l l' : mapM f l = Some l' -> length l' = length l.
Proof.
  revert l'; induction l; simpl; intros l' H.
  - inversion H; auto.
  - destruct (f a); try discriminate. destruct (mapM f l) eqn:E; try discriminate.
    inversion H; subst; simpl. f_equal. apply IHl; auto.
Qed.

Lemma mapM_Forall2 {A B} (f : A -> option B) l l' :
  mapM f l = Some l' -> Forall2 (fun x y => f x = Some y) l l'.
Proof.
  revert l'; induction l; simpl; intros l' H.
  - inversion H; constructor.
  - destruct (f a) eqn:E; try discriminate. destruct (mapM f l) eqn:E2; try discriminate.
    inversion H; subst. constructor; auto.
Qed.

Lemma getObj_lt (h : heap) l o : runtime_getObj h l = Some o -> l < dom h.
Proof. intros H. unfold runtime_getObj in H. apply nth_error_Some. congruence. Qed.

Lemma lt_getObj (h : heap) l : l < dom h -> exists o, runtime_getObj h l = Some o.
Proof.
  intros H. unfold runtime_getObj. destruct (nth_error h l) eqn:E; eauto.
  apply nth_error_None in E. lia.
Qed.

(* ---------- CollectFields ---------- *)

Lemma CollectFields_det CT C fs1 :
  CollectFields CT C fs1 -> forall fs2, CollectFields CT C fs2 -> fs1 = fs2.
Proof.
  intros H1; induction H1; intros fs2 H2; inversion H2; subst; try congruence.
  rewrite Hfind in Hfind0. inversion Hfind0; subst.
  rewrite Hsuper in Hsuper0. inversion Hsuper0; subst.
  f_equal; try (eapply IHCollectFields; eassumption); try congruence.
Qed.

Lemma CF_prefix_ex CT C D : base_subtype CT C D ->
  forall fsC, CollectFields CT C fsC ->
  exists fsD ext, CollectFields CT D fsD /\ fsC = fsD ++ ext.
Proof.
  induction 1; intros fsC HC.
  - exists fsC, []. split; auto. rewrite app_nil_r; auto.
  - destruct (IHbase_subtype1 _ HC) as (fsD & e1 & HD & ->).
    destruct (IHbase_subtype2 _ HD) as (fsE & e2 & HE & ->).
    exists fsE, (e2 ++ e1). split; auto. rewrite <- app_assoc; auto.
  - unfold parent_lookup in Hparent.
    inversion HC; subst.
    + rewrite Hnone in Hparent. discriminate.
    + rewrite Hfind in Hparent. rewrite Hsuper in Hparent. discriminate.
    + rewrite Hfind in Hparent. rewrite Hsuper in Hparent. inversion Hparent; subst.
      exists parent_fields, (Syntax.fields (body def)). split; auto.
Qed.

Lemma CF_prefix CT C D fsC fsD : base_subtype CT C D ->
  CollectFields CT C fsC -> CollectFields CT D fsD -> exists ext, fsC = fsD ++ ext.
Proof.
  intros Hs HC HD. destruct (CF_prefix_ex _ _ _ Hs _ HC) as (fs & e & H1 & ->).
  rewrite (CollectFields_det _ _ _ H1 _ HD). eauto.
Qed.

(* ---------- qualifiers ---------- *)

Definition qss (a b : q) : Prop :=
  match a, b with
  | Bot, _ => True
  | _, RO => True
  | Mut, Mut => True
  | Imm, Imm => True
  | RDM, RDM => True
  | _, _ => False
  end.

Ltac qfin :=
  repeat (match goal with H : False |- _ => destruct H end);
  simpl in *; try tauto; try contradiction; try discriminate.

Lemma q_subtype_qss a b : q_subtype a b -> qss a b.
Proof. intros H; destruct H; [destruct q1 | destruct q1 | destruct q1]; qfin. Qed.

Lemma qss_trans a b c : qss a b -> qss b c -> qss a c.
Proof. destruct a, b, c; qfin. Qed.

Lemma qsub_qss CT t1 t2 : qualified_type_subtype CT t1 t2 -> qss (sqtype t1) (sqtype t2).
Proof.
  induction 1.
  - apply q_subtype_qss; auto.
  - eapply qss_trans; eauto.
  - destruct (sqtype qt); qfin.
Qed.

Lemma qsub_base CT t1 t2 : qualified_type_subtype CT t1 t2 ->
  base_subtype CT (sctype t1) (sctype t2).
Proof.
  induction 1.
  - auto.
  - eapply base_trans; eauto.
  - apply base_refl; auto.
Qed.

Notation tc := qualifier_typable_context.

Lemma tc_qss rq a b qc : qss a b -> tc rq a qc -> tc rq b qc.
Proof. destruct rq, qc, a, b; qfin. Qed.

Definition tv (CT : class_table) (h : heap) (qc : q_r) (T : qualified_type) (v : value) : Prop :=
  match v with
  | Null_a => True
  | Iot l => wf_r_typable CT h l T qc
  end.

Lemma wf_r_typable_sub CT h l t1 t2 qc :
  wf_r_typable CT h l t1 qc -> qualified_type_subtype CT t1 t2 -> wf_r_typable CT h l t2 qc.
Proof.
  unfold wf_r_typable; intros H Hs. destruct (r_type h l) as [rt|]; [|exact H].
  destruct H as [Hb Hq]. split.
  - eapply base_trans; [exact Hb | eapply qsub_base; exact Hs].
  - eapply tc_qss; [eapply qsub_qss; exact Hs | exact Hq].
Qed.

Lemma tv_sub CT h qc t1 t2 v :
  tv CT h qc t1 v -> qualified_type_subtype CT t1 t2 -> tv CT h qc t2 v.
Proof. destruct v as [|i]; simpl; auto. intros; eapply wf_r_typable_sub; eauto. Qed.

(* ---------- heap extension / configuration lemmas ---------- *)

Lemma Forall2_mono {A B} (R R' : A -> B -> Prop) l1 l2 :
  (forall a b, R a b -> R' a b) -> Forall2 R l1 l2 -> Forall2 R' l1 l2.
Proof. intros Hf H; induction H; constructor; auto. Qed.

Definition heap_ext (h h' : heap) : Prop :=
  forall l o, runtime_getObj h l = Some o ->
    exists o', runtime_getObj h' l = Some o' /\ rt_type o' = rt_type o.

Definition imm_pres (h h' : heap) : Prop :=
  forall l C vals, runtime_getObj h l = Some (mkObj (mkruntime_type Imm_r C) vals) ->
    runtime_getObj h' l = Some (mkObj (mkruntime_type Imm_r C) vals).

Lemma heap_ext_refl h : heap_ext h h.
Proof. intros l o H; eauto. Qed.

Lemma heap_ext_trans h1 h2 h3 : heap_ext h1 h2 -> heap_ext h2 h3 -> heap_ext h1 h3.
Proof.
  intros A B l o H. destruct (A _ _ H) as (o2 & H2 & E2). destruct (B _ _ H2) as (o3 & H3 & E3).
  exists o3. split; auto. congruence.
Qed.

Lemma imm_pres_refl h : imm_pres h h.
Proof. intros l C vals H; auto. Qed.

Lemma imm_pres_trans h1 h2 h3 : imm_pres h1 h2 -> imm_pres h2 h3 -> imm_pres h1 h3.
Proof. intros A B l C vals H. apply B, A, H. Qed.

Lemma ext_r_type h h' l rt : heap_ext h h' -> r_type h l = Some rt -> r_type h' l = Some rt.
Proof.
  unfold r_type; intros He H. destruct (runtime_getObj h l) as [o|] eqn:E; try discriminate.
  destruct (He _ _ E) as (o' & E' & Ert). rewrite E'. inversion H; subst. rewrite Ert. reflexivity.
Qed.

Lemma ext_r_muttype h h' l q : heap_ext h h' -> r_muttype h l = Some q -> r_muttype h' l = Some q.
Proof.
  unfold r_muttype; intros He H. destruct (runtime_getObj h l) as [o|] eqn:E; try discriminate.
  destruct (He _ _ E) as (o' & E' & Ert). rewrite E'. inversion H; subst. rewrite Ert. reflexivity.
Qed.

Lemma ext_dom h h' l : heap_ext h h' -> l < dom h -> l < dom h'.
Proof.
  intros He H. destruct (lt_getObj _ _ H) as [o Ho]. destruct (He _ _ Ho) as (o' & E & _).
  eapply getObj_lt; eauto.
Qed.

Lemma tv_ext CT h h' qc T v : heap_ext h h' -> tv CT h qc T v -> tv CT h' qc T v.
Proof.
  unfold tv, wf_r_typable; destruct v as [|i]; auto; intros He H.
  destruct (r_type h i) eqn:E; [|contradiction].
  rewrite (ext_r_type _ _ _ _ He E). exact H.
Qed.

Definition valid_val (h : heap) (v : value) : Prop :=
  match v with
  | Null_a => True
  | Iot l => match runtime_getObj h l with Some _ => True | None => False end
  end.

Lemma valid_ext h h' v : heap_ext h h' -> valid_val h v -> valid_val h' v.
Proof.
  destruct v as [|i]; simpl; auto. intros He H. destruct (runtime_getObj h i) as [o|] eqn:E; [|contradiction].
  destruct (He _ _ E) as (o' & E' & _). rewrite E'. auto.
Qed.

Lemma tv_valid CT h qc T v : tv CT h qc T v -> valid_val h v.
Proof.
  destruct v as [|i]; simpl; auto. unfold wf_r_typable, r_type.
  destruct (runtime_getObj h i); auto.
Qed.

Lemma wf_obj_ext CT h h' l : heap_ext h h' -> runtime_getObj h' l = runtime_getObj h l ->
  wf_obj CT h l -> wf_obj CT h' l.
Proof.
  intros He Hl. unfold wf_obj. rewrite Hl. destruct (runtime_getObj h l) as [o|]; auto.
  intros (Hr & fds & Hcf & Hlen & Hf). split; [exact Hr|]. exists fds. split; [exact Hcf|]. split; [exact Hlen|].
  eapply Forall2_mono; [|exact Hf]. intros v fd. destruct v as [|i]; auto.
  destruct (runtime_getObj h i) as [o1|] eqn:E1; [|intros []].
  destruct (He _ _ E1) as (o' & E' & Ert). rewrite E'.
  intros (rqt & Hrt & Hb & Hq). exists rqt. split; [|exact (conj Hb Hq)].
  eapply ext_r_type; eauto.
Qed.

Lemma this_vars vars ι : get_this_var_mapping vars = Some ι -> exists tl, vars = Iot ι :: tl.
Proof.
  destruct vars as [|v tl]; simpl; intros H; try discriminate.
  destruct v; try discriminate. inversion H; subst. eauto.
Qed.

Lemma this_update vars x v : x <> 0 ->
  get_this_var_mapping (update x v vars) = get_this_var_mapping vars.
Proof. destruct vars, x; simpl; auto; congruence. Qed.

Lemma Forall_update {A} (P : A -> Prop) l x v : Forall P l -> P v -> Forall P (update x v l).
Proof. intros H; revert x; induction H; intros [|y] Hv; simpl; constructor; auto. Qed.

Lemma wfc_parts CT sΓ rΓ h : wf_r_config CT sΓ rΓ h ->
  wf_class_table CT /\ wf_heap CT h /\ wf_renv CT rΓ h /\ wf_senv CT sΓ /\
  length sΓ = length (vars rΓ).
Proof. intros (A & B & C & D & E & _); tauto. Qed.

Lemma wfc_this CT sΓ rΓ h : wf_r_config CT sΓ rΓ h ->
  exists ι q tl, vars rΓ = Iot ι :: tl /\ ι < dom h /\ r_muttype h ι = Some q.
Proof.
  intros Hc. destruct (wfc_parts _ _ _ _ Hc) as (_ & _ & (Hd & (ι & Hι & Hlt) & _) & _).
  destruct (this_vars _ _ Hι) as [tl Htl]. destruct (lt_getObj _ _ Hlt) as [o Ho].
  exists ι, (rqtype (rt_type o)), tl. repeat split; auto. unfold r_muttype. rewrite Ho. reflexivity.
Qed.

Lemma wfc_tv CT sΓ rΓ h ι q : wf_r_config CT sΓ rΓ h ->
  get_this_var_mapping (vars rΓ) = Some ι -> r_muttype h ι = Some q ->
  Forall2 (tv CT h q) sΓ (vars rΓ).
Proof.
  intros (Hct & Hh & Hr & Hs & Hl & Hty) Hι Hq. apply Forall2_from_nth; [exact Hl|].
  intros i T HT.
  assert (Hi : i < length sΓ) by (apply nth_error_Some; congruence).
  specialize (Hty ι q Hι Hq i Hi T HT). unfold runtime_getVal in Hty.
  destruct (nth_error (vars rΓ) i) as [v|] eqn:Ev; [|contradiction].
  exists v. split; [reflexivity|]. destruct v as [|l]; simpl in *; auto.
Qed.

Lemma wfc_intro CT sΓ rΓ h : wf_class_table CT -> wf_heap CT h -> wf_renv CT rΓ h ->
  wf_senv CT sΓ -> length sΓ = length (vars rΓ) ->
  (forall ι q, get_this_var_mapping (vars rΓ) = Some ι -> r_muttype h ι = Some q ->
     Forall2 (tv CT h q) sΓ (vars rΓ)) ->
  wf_r_config CT sΓ rΓ h.
Proof.
  intros A B C D E F. refine (conj A (conj B (conj C (conj D (conj E _))))).
  intros ι q Hι Hq i Hi T HT.
  destruct (Forall2_nth_l _ _ _ (F ι q Hι Hq) i T HT) as (v & Hv & Hv').
  unfold runtime_getVal; rewrite Hv. destruct v; simpl in *; auto.
Qed.

Lemma wf_renv_update CT rΓ h h' x v : wf_renv CT rΓ h -> heap_ext h h' -> x <> 0 -> valid_val h' v ->
  wf_renv CT (set_vars rΓ (update x v (vars rΓ))) h'.
Proof.
  intros (Hd & (ι & Hι & Hlt) & Hf) He Hx Hv. unfold wf_renv; simpl.
  rewrite update_length. split; [exact Hd|]. split.
  - exists ι. rewrite this_update; auto. split; auto. eapply ext_dom; eauto.
  - apply Forall_update; auto.
    eapply Forall_impl; [|exact Hf]. intros a Ha. apply (valid_ext h h' a He Ha).
Qed.

Lemma wf_renv_ext CT rΓ h h' : wf_renv CT rΓ h -> heap_ext h h' -> wf_renv CT rΓ h'.
Proof.
  intros (Hd & (ι & Hι & Hlt) & Hf) He. unfold wf_renv. split; [exact Hd|]. split.
  - exists ι. split; auto. eapply ext_dom; eauto.
  - eapply Forall_impl; [|exact Hf]. intros a Ha. apply (valid_ext h h' a He Ha).
Qed.

Lemma wfc_ext CT sΓ rΓ h h' : wf_r_config CT sΓ rΓ h -> heap_ext h h' -> wf_heap CT h' ->
  wf_r_config CT sΓ rΓ h'.
Proof.
  intros Hc He Hh'. destruct (wfc_parts _ _ _ _ Hc) as (Hct & Hh & Hr & Hs & Hl).
  apply wfc_intro; auto.
  - eapply wf_renv_ext; eauto.
  - intros ι q Hι Hq.
    destruct (wfc_this _ _ _ _ Hc) as (ι0 & q0 & tl & Hv & Hlt & Hq0).
    assert (Hthis : get_this_var_mapping (vars rΓ) = Some ι0) by (rewrite Hv; reflexivity).
    rewrite Hthis in Hι. inversion Hι; subst ι.
    assert (Hq' : r_muttype h' ι0 = Some q0) by (eapply ext_r_muttype; eauto).
    rewrite Hq in Hq'. inversion Hq'; subst q0.
    pose proof (wfc_tv _ _ _ _ ι0 q Hc Hthis Hq0) as Hf.
    eapply Forall2_mono; [|exact Hf].
    intros a b Hab. eapply tv_ext; eauto.
Qed.

Lemma wfc_update CT sΓ rΓ h h' x Tx v :
  wf_r_config CT sΓ rΓ h -> heap_ext h h' -> wf_heap CT h' -> x <> 0 ->
  nth_error sΓ x = Some Tx ->
  (forall ι q, get_this_var_mapping (vars rΓ) = Some ι -> r_muttype h ι = Some q ->
     tv CT h' q Tx v) ->
  wf_r_config CT sΓ (set_vars rΓ (update x v (vars rΓ))) h'.
Proof.
  intros Hc He Hh' Hx HTx Hv. destruct (wfc_parts _ _ _ _ Hc) as (Hct & Hh & Hr & Hs & Hl).
  destruct (wfc_this _ _ _ _ Hc) as (ι0 & q0 & tl & Hvars & Hlt & Hq0).
  assert (Hthis : get_this_var_mapping (vars rΓ) = Some ι0) by (rewrite Hvars; reflexivity).
  assert (Hvv : tv CT h' q0 Tx v) by (apply (Hv ι0 q0 Hthis Hq0)).
  apply wfc_intro; auto.
  - eapply wf_renv_update; eauto. eapply tv_valid; eauto.
  - simpl. rewrite update_length. exact Hl.
  - intros ι q Hι Hq. simpl in Hι. rewrite this_update in Hι; auto.
    rewrite Hthis in Hι. inversion Hι; subst ι.
    assert (Hq' : r_muttype h' ι0 = Some q0) by (eapply ext_r_muttype; eauto).
    rewrite Hq in Hq'. inversion Hq'; subst q0. simpl.
    eapply Forall2_update_r; [|exact HTx|exact Hvv].
    pose proof (wfc_tv _ _ _ _ ι0 q Hc Hthis Hq0) as Hf.
    eapply Forall2_mono; [|exact Hf].
    intros a b Hab. eapply tv_ext; eauto.
Qed.

(* ---------- finite checks on qualifiers ---------- *)

Ltac qfin2 :=
  try (simpl in * );
  repeat (match goal with H : False |- _ => destruct H end);
  first [ exact I | contradiction | discriminate | reflexivity | tauto | idtac ].

Lemma field_ctx_abs rqo rqf qty mf qc :
  tc rqo qty qc -> qualifier_typable_heap rqf (vpa_mutability_rec_fld rqo mf) ->
  tc rqf (vpa_mutability_stype_fld_abstract_state qty mf) qc.
Proof. destruct rqo, rqf, qty, mf, qc; qfin2. Qed.

Lemma field_ctx_ro rqo rqf qty mf qc :
  tc rqo qty qc -> qualifier_typable_heap rqf (vpa_mutability_rec_fld rqo mf) ->
  tc rqf (vpa_mutability_stype_fld_readonly_state qty mf) qc.
Proof. destruct rqo, rqf, qty, mf, qc; qfin2. Qed.

Lemma write_ok_abs rqy qy mf qc :
  qss qy (vpa_mutability_stype_fld_abstract_state Mut mf) -> tc rqy qy qc ->
  qualifier_typable_heap rqy (vpa_mutability_rec_fld Mut_r mf).
Proof. destruct rqy, qy, mf, qc; qfin2. Qed.

Lemma write_ok_ro rqy qy mf qc :
  qss qy (vpa_mutability_stype_fld_readonly_state Mut mf) -> tc rqy qy qc ->
  qualifier_typable_heap rqy (vpa_mutability_rec_fld Mut_r mf).
Proof. destruct rqy, qy, mf, qc; qfin2. Qed.

Lemma tc_Mut rq qc : tc rq Mut qc -> rq = Mut_r.
Proof. destruct rq, qc; qfin2. Qed.

Lemma tc_Imm rq qc : tc rq Imm qc -> rq = Imm_r.
Proof. destruct rq, qc; qfin2. Qed.

Lemma tc_RDM rq qc : tc rq RDM qc -> rq = qc.
Proof. destruct rq, qc; qfin2. Qed.

Lemma tc_Bot rq qc : tc rq Bot qc -> False.
Proof. destruct rq, qc; qfin2. Qed.

Definition vq_recv (vq : q -> q -> q) : Prop :=
  forall rq q0 Tyq Rq, tc rq Tyq q0 -> qss Tyq (vq Tyq Rq) -> tc rq Rq rq.

Definition vq_arg (vq : q -> q -> q) : Prop :=
  forall rq q0 Tyq Pq Aq rz, tc rq Tyq q0 -> qss Aq (vq Tyq Pq) -> tc rz Aq q0 -> tc rz Pq rq.

Definition vq_ret (vq : q -> q -> q) : Prop :=
  forall rq q0 Tyq Rq rz, tc rq Tyq q0 -> tc rz Rq rq -> tc rz (vq Tyq Rq) q0.

Lemma vq_abs_recv : vq_recv vpa_mutability_qq_abstract_state.
Proof. intros rq q0 Tyq Rq; destruct rq, q0, Tyq, Rq; qfin2. Qed.
Lemma vq_abs_arg : vq_arg vpa_mutability_qq_abstract_state.
Proof. intros rq q0 Tyq Pq Aq rz; destruct rq, q0, Tyq, Pq, Aq, rz; qfin2. Qed.
Lemma vq_abs_ret : vq_ret vpa_mutability_qq_abstract_state.
Proof. intros rq q0 Tyq Rq rz; destruct rq, q0, Tyq, Rq, rz; qfin2. Qed.
Lemma vq_ro_recv : vq_recv vpa_mutability_qq_readonly_state.
Proof. intros rq q0 Tyq Rq; destruct rq, q0, Tyq, Rq; qfin2. Qed.
Lemma vq_ro_arg : vq_arg vpa_mutability_qq_readonly_state.
Proof. intros rq q0 Tyq Pq Aq rz; destruct rq, q0, Tyq, Pq, Aq, rz; qfin2. Qed.
Lemma vq_ro_ret : vq_ret vpa_mutability_qq_readonly_state.
Proof. intros rq q0 Tyq Rq rz; destruct rq, q0, Tyq, Rq, rz; qfin2. Qed.

Lemma so_recv rq qc Rh Rl :
  vpa_mutability_runtime_bound_agree rq qc = true ->
  qss (vpa_mutability_qq_abstract_state (qc2q qc) Rh) Rl -> tc rq Rh rq -> tc rq Rl rq.
Proof. destruct rq, qc, Rh, Rl; qfin2. Qed.

Lemma so_par rq qc Ph Pl rz :
  vpa_mutability_runtime_bound_agree rq qc = true ->
  qss (vpa_mutability_qq_abstract_state (qc2q qc) Ph) Pl -> tc rz Ph rq -> tc rz Pl rq.
Proof. destruct rq, qc, Ph, Pl, rz; qfin2. Qed.

Lemma so_ret rq qc Rh Rl rz :
  vpa_mutability_runtime_bound_agree rq qc = true ->
  qss Rl (vpa_mutability_qq_abstract_state (qc2q qc) Rh) -> tc rz Rl rq -> tc rz Rh rq.
Proof. destruct rq, qc, Rh, Rl, rz; qfin2. Qed.

Lemma new_res_ok qthis qc Txq :
  qss (qc2q qc) Txq -> tc (vpa_mutability_object_creation qthis qc) Txq qthis.
Proof. destruct qthis, qc, Txq; qfin2. Qed.

Lemma new_agree qthis qc cq :
  vpa_mutability_bound (qc2q qc) cq = qc2q qc ->
  vpa_mutability_runtime_bound_agree (vpa_mutability_object_creation qthis qc) cq = true.
Proof. destruct qthis, qc, cq; qfin2. Qed.

Lemma bound_agree rq qb qp :
  vpa_mutability_runtime_bound_agree rq qb = true -> (qb = qp \/ qp = RDM_c) ->
  vpa_mutability_runtime_bound_agree rq qp = true.
Proof. intros H [E|E]; subst; auto. destruct rq; reflexivity. Qed.

Lemma new_fld_ok qthis qc cq mf rqv Aq Pq :
  vpa_mutability_bound (qc2q qc) cq = qc2q qc ->
  tc rqv Aq qthis -> qss Aq (vpa_mutability_qq_abstract_state (qc2q qc) Pq) ->
  qss (vpa_mutability_qq_abstract_state (qc2q cq) Pq) (vpa_mutability_constructor_fld cq mf) ->
  qualifier_typable_heap rqv (vpa_mutability_rec_fld (vpa_mutability_object_creation qthis qc) mf).
Proof. destruct qthis, qc, cq, mf, rqv, Aq, Pq; qfin2. Qed.

(* ---------- class table facts ---------- *)

Lemma find_class_lt CT C def : find_class CT C = Some def -> C < dom CT.
Proof. intros H. unfold find_class, gget in H. apply nth_error_Some. congruence. Qed.

Lemma wf_class_of CT C def : wf_class_table CT -> find_class CT C = Some def ->
  wf_class CT def /\ cname (signature def) = C.
Proof.
  intros (Hall & _ & _ & Hidx) Hf. split.
  - rewrite Forall_forall in Hall. apply Hall. unfold find_class, gget in Hf.
    eapply nth_error_In; eauto.
  - apply Hidx; auto.
Qed.

Lemma wf_class_split CT def : wf_class CT def ->
  (super (signature def) = None /\ methods (body def) = [] /\
   wf_constructor_object CT (cname (signature def)) (constructor (body def))) \/
  (exists superC, super (signature def) = Some superC /\
   wf_constructor CT (cname (signature def)) (csignature (constructor (body def))) /\
   Forall (wf_method CT (cname (signature def))) (methods (body def)) /\
   match bound CT superC with
   | Some q_super => (class_qualifier (signature def) = q_super \/ q_super = RDM_c)
   | None => True
   end).
Proof.
  intros H. inversion H; subst.
  - left. split; [exact Hno_super|split; [exact Hno_methods|exact Hwf_ctor]].
  - right. exists superC. cbv zeta in H0. destruct H0 as (A1 & B1 & C1 & D1).
    refine (conj Hsuper (conj A1 (conj B1 _))).
    destruct (bound CT superC) as [q0|]; [|exact I]. destruct D1 as (fs & _ & E & _). exact E.
Qed.

Lemma ctor_wf CT C consig : wf_class_table CT -> constructor_sig_lookup CT C = Some consig ->
  bound CT C = Some (cqualifier consig) /\
  exists fds, CollectFields CT C fds /\ length (cparams consig) = length fds /\
    Forall2 (fun P F => qualified_type_subtype CT
        (vpa_mutability_constructor_param (cqualifier consig) P)
        {| sqtype := vpa_mutability_constructor_fld (cqualifier consig) (mutability (ftype F));
           sctype := f_base_type (ftype F) |}) (cparams consig) fds.
Proof.
  intros Hwf H. unfold constructor_sig_lookup, constructor_def_lookup in H.
  destruct (find_class CT C) as [def|] eqn:Hf; [|discriminate]. inversion H; subst consig; clear H.
  destruct (wf_class_of _ _ _ Hwf Hf) as (Hc & Hn).
  destruct (wf_class_split _ _ Hc) as [(Hs & Hm & Hco) | (sc & Hs & Hco & Hmeths & Hrest)].
  - rewrite Hn in Hco. unfold wf_constructor_object in Hco. cbv zeta in Hco.
    destruct Hco as (_ & _ & Hq & Hp & Hcf). split; [symmetry; exact Hq|].
    exists []. rewrite Hp. split; [exact Hcf|]. split; [reflexivity|constructor].
  - rewrite Hn in Hco. unfold wf_constructor in Hco.
    destruct Hco as (Hb & _ & fds & Hcf & Hlen & Hf2). split; [exact Hb|].
    exists fds. auto.
Qed.

Lemma bound_parent CT C p : wf_class_table CT -> parent_lookup CT C = Some p -> p < dom CT ->
  exists qc qp, bound CT C = Some qc /\ bound CT p = Some qp /\ (qc = qp \/ qp = RDM_c).
Proof.
  intros Hwf Hp Hlt. unfold parent_lookup in Hp.
  destruct (find_class CT C) as [def|] eqn:Hf; [|discriminate].
  assert (Hfp : exists defp, find_class CT p = Some defp).
  { unfold find_class, gget. destruct (nth_error CT p) eqn:E; eauto.
    apply nth_error_None in E. lia. }
  destruct Hfp as [defp Hfp].
  destruct (wf_class_of _ _ _ Hwf Hf) as (Hc & Hn).
  destruct (wf_class_split _ _ Hc) as [(Hs & _) | (sc & Hs & _ & _ & Hrest)]; [congruence|].
  rewrite Hs in Hp. inversion Hp; subst sc.
  exists (class_qualifier (signature def)), (class_qualifier (signature defp)).
  unfold bound in Hrest. rewrite Hfp in Hrest. unfold bound. rewrite Hf. rewrite Hfp. repeat split; auto.
Qed.

Lemma wf_method_parts CT C mdef : wf_method CT C mdef ->
  (exists sΓ' Tb, stmt_typing CT (mreceiver (msignature mdef) :: mparams (msignature mdef))
       (mscope (msignature mdef)) (mbody_stmt (mbody mdef)) sΓ' /\
     mreturn (mbody mdef) < dom sΓ' /\ nth_error sΓ' (mreturn (mbody mdef)) = Some Tb /\
     qualified_type_subtype CT Tb (mret (msignature mdef))) /\
  (forall parent_def parent mp qc, find_class CT C = Some parent_def ->
     super (signature parent_def) = Some parent -> bound CT C = Some qc ->
     FindMethodWithName CT parent (mname (msignature mdef)) mp ->
     method_override_compatible CT qc (msignature mdef) (msignature mp)) /\
  sctype (mreceiver (msignature mdef)) = C.
Proof.
  unfold wf_method. cbv zeta. intros (_ & sΓ' & Tb & Hty & Hlt & Hn & Hsub & Hov & Hrc & _).
  split; [eauto 10|]. split; auto.
Qed.

Lemma Find_find_class CT C m mdef : FindMethodWithName CT C m mdef ->
  exists def, find_class CT C = Some def.
Proof. intros H; destruct H; eauto. Qed.

Lemma Find_det CT C m m1 : FindMethodWithName CT C m m1 ->
  forall m2, FindMethodWithName CT C m m2 -> m1 = m2.
Proof.
  intros H1; induction H1; intros m2 H2; inversion H2; subst.
  - rewrite Hfind in Hfind0. inversion Hfind0; subst. congruence.
  - rewrite Hfind in Hfind0. inversion Hfind0; subst. congruence.
  - rewrite Hfind in Hfind0. inversion Hfind0; subst. congruence.
  - rewrite Hfind in Hfind0. inversion Hfind0; subst.
    rewrite Hsuper in Hsuper0. inversion Hsuper0; subst. auto.
Qed.

Lemma find_wf_method CT C m mdef : wf_class_table CT -> FindMethodWithName CT C m mdef ->
  exists D, base_subtype CT C D /\ wf_method CT D mdef.
Proof.
  intros Hwf H; induction H.
  - destruct (wf_class_of _ _ _ Hwf Hfind) as (Hc & Hn).
    destruct (wf_class_split _ _ Hc) as [(Hs & Hm & _) | (sc & Hs & _ & Hmeths & _)].
    + subst own_methods. rewrite Hm in Hget_method. discriminate.
    + subst own_methods. unfold gget_method in Hget_method.
      apply find_some in Hget_method as (Hin & _).
      rewrite Forall_forall in Hmeths. rewrite Hn in Hmeths.
      exists C. split; [|apply Hmeths; exact Hin].
      apply base_refl. eapply find_class_lt; eauto.
  - destruct (IHFindMethodWithName Hwf) as (D & Hb & Hw). exists D. split; [|exact Hw].
    destruct (Find_find_class _ _ _ _ H) as [defp Hfp].
    eapply base_trans; [|exact Hb]. apply base_extends.
    + eapply find_class_lt; eauto.
    + eapply find_class_lt; eauto.
    + unfold parent_lookup. rewrite Hfind. exact Hsuper.
Qed.

Lemma Find_name CT C m mdef : FindMethodWithName CT C m mdef -> mname (msignature mdef) = m.
Proof.
  intros H; induction H; auto.
  subst own_methods. unfold gget_method in Hget_method.
  apply find_some in Hget_method as (_ & Hn). unfold eq_method_name in Hn.
  apply Nat.eqb_eq in Hn. exact Hn.
Qed.

(* ---------- ancestors, overriding, dispatch ---------- *)

Inductive anc (CT : class_table) : class_name -> class_name -> Prop :=
  | anc_refl : forall c, anc CT c c
  | anc_step : forall c p d, parent_lookup CT c = Some p -> p < dom CT -> c < dom CT ->
      anc CT p d -> anc CT c d.

Lemma anc_trans CT a b c : anc CT a b -> anc CT b c -> anc CT a c.
  intros H; induction H; intros Hx; auto.
  eapply anc_step; eauto.
Qed.

Lemma base_anc CT a b : base_subtype CT a b -> anc CT a b.
Proof.
  induction 1.
  - apply anc_refl.
  - eapply anc_trans; eauto.
  - eapply anc_step; eauto. apply anc_refl.
Qed.

Lemma anc_find CT p d m mS : anc CT p d -> FindMethodWithName CT d m mS ->
  exists mp, FindMethodWithName CT p m mp.
Proof.
  intros H; induction H; intros HS; [eauto|].
  destruct (IHanc HS) as [mp' Hmp'].
  unfold parent_lookup in H.
  destruct (find_class CT c) as [def|] eqn:Hf; [|discriminate].
  destruct (gget_method (methods (body def)) m) as [md|] eqn:Eg.
  - exists md. eapply FOM_Here; eauto.
  - exists mp'. eapply FOM_Super; eauto.
Qed.

Lemma own_method_wf CT C def m mR : wf_class_table CT -> find_class CT C = Some def ->
  gget_method (methods (body def)) m = Some mR -> wf_method CT C mR /\ mname (msignature mR) = m.
Proof.
  intros Hwf Hf Hg. split.
  - destruct (wf_class_of _ _ _ Hwf Hf) as (Hc & Hn).
    destruct (wf_class_split _ _ Hc) as [(Hs & Hm & _) | (sc & Hs & _ & Hmeths & _)].
    + rewrite Hm in Hg. discriminate.
    + unfold gget_method in Hg. apply find_some in Hg as (Hin & _).
      rewrite Forall_forall in Hmeths. rewrite Hn in Hmeths. apply Hmeths; exact Hin.
  - unfold gget_method in Hg. apply find_some in Hg as (_ & Hn). unfold eq_method_name in Hn.
    apply Nat.eqb_eq in Hn. exact Hn.
Qed.

Definition bsub (CT : class_table) (a b : class_name) : Prop := a = b \/ base_subtype CT a b.

Lemma bsub_trans CT a b c : bsub CT a b -> bsub CT b c -> bsub CT a c.
Proof.
  intros Ha Hb. destruct Ha as [E1|H1]; [subst; exact Hb|]. destruct Hb as [E2|H2]; [subst; right; exact H1|].
  right. eapply base_trans; eauto.
Qed.

Definition SO (CT : class_table) (rq : q_r) (mh ml : method_def) : Prop :=
  mscope (msignature ml) = mscope (msignature mh) /\
  (tc rq (sqtype (mreceiver (msignature mh))) rq -> tc rq (sqtype (mreceiver (msignature ml))) rq) /\
  Forall2 (fun Ph Pl => bsub CT (sctype Ph) (sctype Pl) /\
                        forall rz, tc rz (sqtype Ph) rq -> tc rz (sqtype Pl) rq)
          (mparams (msignature mh)) (mparams (msignature ml)) /\
  bsub CT (sctype (mret (msignature ml))) (sctype (mret (msignature mh))) /\
  (forall rz, tc rz (sqtype (mret (msignature ml))) rq -> tc rz (sqtype (mret (msignature mh))) rq).

Lemma SO_refl CT rq m : SO CT rq m m.
Proof.
  unfold SO. repeat split; auto; try (left; reflexivity).
  induction (mparams (msignature m)); constructor; auto. split; [left; reflexivity | auto].
Qed.

Lemma SO_trans CT rq m1 m2 m3 : SO CT rq m1 m2 -> SO CT rq m2 m3 -> SO CT rq m1 m3.
Proof.
  intros (A1 & B1 & C1 & D1 & E1) (A2 & B2 & C2 & D2 & E2). unfold SO.
  split; [congruence|]. split; [auto|]. split.
  - eapply Forall2_trans'; [|exact C1|exact C2].
    intros a b c (X1 & Y1) (X2 & Y2). split; [eapply bsub_trans; eauto | auto].
  - split; [eapply bsub_trans; eauto | auto].
Qed.

Lemma SO_step CT rq qc ml mh :
  method_override_compatible CT qc (msignature ml) (msignature mh) ->
  vpa_mutability_runtime_bound_agree rq qc = true -> SO CT rq mh ml.
Proof.
  intros (Hn & Hs & Hr & Hp & Hrc) Ha. unfold SO. split; [exact Hs|]. split.
  - intros H. apply q_subtype_qss in Hrc. simpl in Hrc. eapply so_recv; [exact Ha | exact Hrc | exact H].
  - split.
    + eapply Forall2_mono; [|exact Hp]. intros P1 P2 H. split.
      * right. apply qsub_base in H. exact H.
      * intros rz Hz. apply qsub_qss in H. simpl in H.
        eapply so_par; [exact Ha | exact H | exact Hz].
    + split.
      * right. apply qsub_base in Hr. exact Hr.
      * intros rz Hz. apply qsub_qss in Hr. simpl in Hr.
        eapply so_ret; [exact Ha | exact Hr | exact Hz].
Qed.

Lemma disp_chain CT : wf_class_table CT -> forall cy sc, anc CT cy sc ->
  forall m mR mS rq, FindMethodWithName CT cy m mR -> FindMethodWithName CT sc m mS ->
  forall qb, bound CT cy = Some qb -> vpa_mutability_runtime_bound_agree rq qb = true ->
  SO CT rq mS mR.
Proof.
  intros Hwf cy sc Hanc; induction Hanc; intros m mR mS rq HR HS qb Hb Ha.
  - rewrite (Find_det _ _ _ _ HR _ HS). apply SO_refl.
  - destruct (bound_parent CT c p Hwf H H0) as (qc & qp & Hbc & Hbp & Hrel).
    rewrite Hb in Hbc. inversion Hbc; subst qc.
    assert (Hap : vpa_mutability_runtime_bound_agree rq qp = true) by (eapply bound_agree; eauto).
    unfold parent_lookup in H.
    destruct (find_class CT c) as [def|] eqn:Hf; [|discriminate].
    inversion HR; subst.
    + rewrite Hfind in Hf. inversion Hf; subst def0.
      destruct (anc_find _ _ _ _ _ Hanc HS) as [mp Hmp].
      pose proof (IHHanc m mp mS rq Hmp HS qp Hbp Hap) as Hso1.
      destruct (own_method_wf _ _ _ _ _ Hwf Hfind Hget_method) as (Hw & Hnm).
      destruct (wf_method_parts _ _ _ Hw) as (_ & Hov & _).
      assert (Hcompat : method_override_compatible CT qb (msignature mR) (msignature mp)).
      { eapply Hov; [exact Hfind | exact H | exact Hb |]. rewrite Hnm. exact Hmp. }
      eapply SO_trans; [exact Hso1|]. eapply SO_step; eauto.
    + rewrite Hfind in Hf. inversion Hf; subst def0.
      rewrite Hsuper in H. inversion H; subst parent.
      eapply IHHanc; eauto.
Qed.

(* ---------- object well-formedness: inversion / introduction ---------- *)

Definition fld_ok (CT : class_table) (h : heap) (qo : q_r) (v : value) (fd : field_def) : Prop :=
  match v with
  | Null_a => True
  | Iot loc =>
      match runtime_getObj h loc with
      | Some _ => exists rqt, r_type h loc = Some rqt /\
          base_subtype CT (rctype rqt) (f_base_type (ftype fd)) /\
          qualifier_typable_heap (rqtype rqt) (vpa_mutability_rec_fld qo (mutability (ftype fd)))
      | None => False
      end
  end.

Lemma fld_ok_ext CT h h' qo v fd : heap_ext h h' -> fld_ok CT h qo v fd -> fld_ok CT h' qo v fd.
Proof.
  unfold fld_ok. destruct v as [|i]; auto. intros He.
  destruct (runtime_getObj h i) as [o1|] eqn:E1; [|intros []].
  destruct (He _ _ E1) as (o' & E' & Ert). rewrite E'.
  intros (rqt & Hrt & Hb & Hq). exists rqt. split; [|exact (conj Hb Hq)].
  eapply ext_r_type; eauto.
Qed.

Lemma wf_obj_inv CT h l o : wf_obj CT h l -> runtime_getObj h l = Some o ->
  wf_rtypeuse CT (rqtype (rt_type o)) (rctype (rt_type o)) /\
  exists fds, CollectFields CT (rctype (rt_type o)) fds /\
    length (fields_map o) = length fds /\
    Forall2 (fld_ok CT h (rqtype (rt_type o))) (fields_map o) fds.
Proof. unfold wf_obj. intros H Ho. rewrite Ho in H. exact H. Qed.

Lemma wf_obj_intro CT h l o : runtime_getObj h l = Some o ->
  wf_rtypeuse CT (rqtype (rt_type o)) (rctype (rt_type o)) ->
  (exists fds, CollectFields CT (rctype (rt_type o)) fds /\
    length (fields_map o) = length fds /\
    Forall2 (fld_ok CT h (rqtype (rt_type o))) (fields_map o) fds) ->
  wf_obj CT h l.
Proof. unfold wf_obj. intros Ho H1 H2. rewrite Ho. split; assumption. Qed.

Lemma r_type_of_obj h l o : runtime_getObj h l = Some o -> r_type h l = Some (rt_type o).
Proof. intros H. unfold r_type. rewrite H. reflexivity. Qed.

Lemma r_type_getObj h l rt : r_type h l = Some rt -> exists o, runtime_getObj h l = Some o /\ rt_type o = rt.
Proof.
  unfold r_type. destruct (runtime_getObj h l) as [o|]; intros H; [|discriminate].
  inversion H; eauto.
Qed.

Lemma tv_this_var CT sΓ rΓ h ι q x T v : wf_r_config CT sΓ rΓ h ->
  get_this_var_mapping (vars rΓ) = Some ι -> r_muttype h ι = Some q ->
  static_getType sΓ x = Some T -> runtime_getVal rΓ x = Some v -> tv CT h q T v.
Proof.
  intros Hc Hι Hq HT Hv. pose proof (wfc_tv _ _ _ _ _ _ Hc Hι Hq) as Hf.
  destruct (Forall2_nth_l _ _ _ Hf x T HT) as (b & Hb & Htv).
  unfold runtime_getVal in Hv. rewrite Hv in Hb. inversion Hb; subst. exact Htv.
Qed.

(* ---------- expressions ---------- *)

Lemma field_read CT h q vl o f v1 Ty fDef (adapt : Syntax.q -> q_f -> Syntax.q) :
  (forall rqo rqf qty mf qc, tc rqo qty qc ->
     qualifier_typable_heap rqf (vpa_mutability_rec_fld rqo mf) -> tc rqf (adapt qty mf) qc) ->
  wf_heap CT h -> runtime_getObj h vl = Some o -> wf_r_typable CT h vl Ty q ->
  getVal (fields_map o) f = Some v1 -> sf_def_rel CT (sctype Ty) f fDef ->
  tv CT h q (Build_qualified_type (adapt (sqtype Ty) (mutability (ftype fDef)))
                                  (f_base_type (ftype fDef))) v1.
Proof.
  intros Hadapt Hh Ho Hty Hfld Hdef.
  pose proof (getObj_lt _ _ _ Ho) as Hlt.
  destruct (wf_obj_inv _ _ _ _ (Hh _ Hlt) Ho) as (_ & fds & Hcf & Hlen & HF2).
  unfold wf_r_typable in Hty. rewrite (r_type_of_obj _ _ _ Ho) in Hty.
  destruct Hty as (Hb & Hq).
  inversion Hdef; subst.
  destruct (CF_prefix _ _ _ _ _ Hb Hcf Hcf0) as [ext Hext].
  assert (Hnth : nth_error fds f = Some fDef).
  { assert (Hf : f < length fields) by (unfold gget in Hget; apply nth_error_Some; congruence).
    rewrite Hext. rewrite (nth_error_app1 fields ext Hf). exact Hget. }
  destruct (Forall2_nth_l _ _ _ HF2 f v1 Hfld) as (fd' & Hfd' & Hok).
  rewrite Hnth in Hfd'. inversion Hfd'; subst fd'.
  destruct v1 as [|l']; simpl; auto.
  unfold fld_ok in Hok. destruct (runtime_getObj h l') as [o1|]; [|contradiction].
  destruct Hok as (rqt & Hrt & Hb' & Hq').
  unfold wf_r_typable. rewrite Hrt. split; [exact Hb'|]. simpl.
  eapply Hadapt; eauto.
Qed.

Lemma expr_sound CT sΓ rΓ h mt e Te v :
  wf_r_config CT sΓ rΓ h -> expr_has_type CT sΓ mt e Te ->
  eval_expr CT rΓ h e v OK rΓ h ->
  forall ι q, get_this_var_mapping (vars rΓ) = Some ι -> r_muttype h ι = Some q ->
  tv CT h q Te v.
Proof.
  intros Hc Hty Hev ι q Hι Hq.
  destruct (wfc_parts _ _ _ _ Hc) as (Hct & Hh & _).
  inversion Hty; subst.
  - inversion Hev; subst. exact I.
  - inversion Hev; subst. eapply tv_this_var; eauto.
  - inversion Hev; subst.
    pose proof (tv_this_var _ _ _ _ _ _ _ _ _ Hc Hι Hq Hget_x Hval) as Htv.
    simpl in Htv. unfold getVal in Hfield.
    eapply field_read; eauto. exact field_ctx_abs.
  - inversion Hev; subst.
    pose proof (tv_this_var _ _ _ _ _ _ _ _ _ Hc Hι Hq Hget_x Hval) as Htv.
    simpl in Htv. unfold getVal in Hfield.
    eapply field_read; eauto. exact field_ctx_ro.
Qed.

(* ---------- field writes ---------- *)

Lemma field_def_at CT C D fds f fd : base_subtype CT C D -> CollectFields CT C fds ->
  sf_def_rel CT D f fd -> nth_error fds f = Some fd.
Proof.
  intros Hb Hcf Hdef. inversion Hdef; subst.
  destruct (CF_prefix _ _ _ _ _ Hb Hcf Hcf0) as [ext Hext].
  assert (Hf : f < length fields) by (unfold gget in Hget; apply nth_error_Some; congruence).
  rewrite Hext. rewrite (nth_error_app1 fields ext Hf). exact Hget.
Qed.

Lemma fldwrite_core CT sΓ rΓ h x f y loc_x o val_y vf Tx Ty fieldT
  (vq : Syntax.q -> q_f -> Syntax.q) h' :
  (forall rqy qy mf qc, qss qy (vq Mut mf) -> tc rqy qy qc ->
     qualifier_typable_heap rqy (vpa_mutability_rec_fld Mut_r mf)) ->
  wf_r_config CT sΓ rΓ h ->
  static_getType sΓ x = Some Tx -> static_getType sΓ y = Some Ty ->
  sqtype Tx = Mut ->
  sf_def_rel CT (sctype Tx) f fieldT ->
  qualified_type_subtype CT Ty
    (Build_qualified_type (vq (sqtype Tx) (mutability (ftype fieldT))) (f_base_type (ftype fieldT))) ->
  runtime_getVal rΓ x = Some (Iot loc_x) -> runtime_getObj h loc_x = Some o ->
  getVal (fields_map o) f = Some vf ->
  runtime_getVal rΓ y = Some val_y ->
  h' = update_field h loc_x f val_y ->
  wf_r_config CT sΓ rΓ h' /\ heap_ext h h' /\ imm_pres h h'.
Proof.
  intros Hw Hc HTx HTy HMut Hdef Hsub Hvx Ho Hfield Hvy Hh'.
  destruct (wfc_parts _ _ _ _ Hc) as (Hct & Hh & Hr & Hs & Hl).
  destruct (wfc_this _ _ _ _ Hc) as (ι0 & q0 & tl & Hvars & Hlt0 & Hq0).
  assert (Hthis : get_this_var_mapping (vars rΓ) = Some ι0) by (rewrite Hvars; reflexivity).
  pose proof (tv_this_var _ _ _ _ _ _ _ _ _ Hc Hthis Hq0 HTx Hvx) as Htvx. simpl in Htvx.
  pose proof (tv_this_var _ _ _ _ _ _ _ _ _ Hc Hthis Hq0 HTy Hvy) as Htvy.
  unfold wf_r_typable in Htvx. rewrite (r_type_of_obj _ _ _ Ho) in Htvx.
  destruct Htvx as (Hbx & Hqx). rewrite HMut in Hqx. apply tc_Mut in Hqx.
  pose proof (getObj_lt _ _ _ Ho) as Hltx.
  set (o' := set_fields_map o (update f val_y (fields_map o))).
  assert (Hh'eq : h' = update loc_x o' h).
  { rewrite Hh'. unfold update_field. rewrite Ho. reflexivity. }
  assert (Hlen' : length h' = length h) by (rewrite Hh'eq; apply update_length).
  assert (Hget' : runtime_getObj h' loc_x = Some o').
  { rewrite Hh'eq. unfold runtime_getObj. apply update_nth_same. exact Hltx. }
  assert (Hother : forall l, l <> loc_x -> runtime_getObj h' l = runtime_getObj h l).
  { intros l Hl'. rewrite Hh'eq. unfold runtime_getObj. apply update_nth_other. auto. }
  assert (Hrt' : rt_type o' = rt_type o) by reflexivity.
  assert (He : heap_ext h h').
  { intros l o1 H1. destruct (Nat.eq_dec l loc_x) as [E|Hne].
    - subst l. rewrite Ho in H1. inversion H1; subst o1. exists o'. split; auto.
    - exists o1. split; [rewrite Hother; auto|reflexivity]. }
  assert (Hi : imm_pres h h').
  { intros l C vals H1. destruct (Nat.eq_dec l loc_x) as [E|Hne].
    - subst l. rewrite Ho in H1. inversion H1; subst o. simpl in Hqx. discriminate.
    - rewrite Hother; auto. }
  assert (Hwh : wf_heap CT h').
  { intros l Hl'. rewrite Hlen' in Hl'. destruct (Nat.eq_dec l loc_x) as [E|Hne].
    - subst l.
      destruct (wf_obj_inv _ _ _ _ (Hh _ Hl') Ho) as (Hrtu & fds & Hcf & Hlen & HF2).
      apply wf_obj_intro with (o := o'); [exact Hget'|exact Hrtu|].
      exists fds. split; [exact Hcf|]. split.
      + simpl. rewrite update_length. exact Hlen.
      + simpl.
        assert (Hnth : nth_error fds f = Some fieldT) by (eapply field_def_at; eauto).
        assert (Hmono : Forall2 (fld_ok CT h' (rqtype (rt_type o))) (fields_map o) fds).
        { eapply Forall2_mono; [|exact HF2]. intros a b Hab. eapply fld_ok_ext; eauto. }
        refine (Forall2_update_l _ _ _ Hmono f val_y fieldT Hnth _).
        destruct val_y as [|ly]; simpl; auto.
        simpl in Htvy. unfold wf_r_typable in Htvy.
        destruct (r_type h ly) as [rty|] eqn:Ery; [|contradiction].
        destruct Htvy as (Hby & Hqy).
        destruct (r_type_getObj _ _ _ Ery) as (oy & Hoy & _).
        destruct (He _ _ Hoy) as (oy' & Hoy' & _). rewrite Hoy'.
        exists rty. split; [eapply ext_r_type; eauto|]. split.
        * eapply base_trans; [exact Hby|]. apply qsub_base in Hsub. exact Hsub.
        * rewrite Hqx. apply qsub_qss in Hsub. simpl in Hsub. rewrite HMut in Hsub.
          eapply Hw; eauto.
    - eapply wf_obj_ext; [exact He | apply Hother; auto | apply Hh; exact Hl'].  }
  refine (conj _ (conj He Hi)).
  eapply wfc_ext; eauto.
Qed.

(* ---------- object creation ---------- *)

Lemma Forall2_map_r {A B C} (R : A -> B -> Prop) (f : C -> B) l1 l2 :
  Forall2 R l1 (map f l2) -> Forall2 (fun a c => R a (f c)) l1 l2.
Proof.
  revert l1; induction l2; intros l1 H; simpl in H; inversion H; subst; constructor; auto.
Qed.

Lemma Forall2_flip {A B} (R : A -> B -> Prop) l1 l2 :
  Forall2 R l1 l2 -> Forall2 (fun b a => R a b) l2 l1.
Proof. intros H; induction H; constructor; auto. Qed.

Lemma args_tv CT sΓ rΓ h q ys argtypes vals :
  Forall2 (tv CT h q) sΓ (vars rΓ) -> static_getType_list sΓ ys = Some argtypes ->
  runtime_lookup_list rΓ ys = Some vals -> Forall2 (tv CT h q) argtypes vals.
Proof.
  intros HF Hs Hr. unfold static_getType_list in Hs. unfold runtime_lookup_list in Hr.
  apply mapM_Forall2 in Hs. apply mapM_Forall2 in Hr.
  revert argtypes vals Hs Hr. induction ys as [|y ys IH]; intros argtypes vals Hs Hr.
  - inversion Hs; inversion Hr; subst; constructor.
  - inversion Hs as [|? ? ? ? HyT Hs']; subst. inversion Hr as [|? ? ? ? Hyv Hr']; subst.
    constructor.
    + destruct (Forall2_nth_l _ _ _ HF y _ HyT) as (b & Hb & Htv).
      unfold runtime_getVal in Hyv. rewrite Hyv in Hb. inversion Hb; subst. exact Htv.
    + apply IH; auto.
Qed.

Lemma bound_lt CT C qb : bound CT C = Some qb -> C < dom CT.
Proof.
  unfold bound. destruct (find_class CT C) as [d|] eqn:E; [|discriminate]. intros _.
  eapply find_class_lt; eauto.
Qed.

Lemma this_getVal rΓ l : runtime_getVal rΓ 0 = Some (Iot l) -> get_this_var_mapping (vars rΓ) = Some l.
Proof. unfold runtime_getVal. destruct (vars rΓ); simpl; intros H; try discriminate. inversion H; auto. Qed.

Lemma getObj_app_l (h : heap) o l : l < dom h -> runtime_getObj (h ++ [o]) l = runtime_getObj h l.
Proof. intros H. unfold runtime_getObj. apply nth_error_app1. exact H. Qed.

Lemma getObj_app_new (h : heap) o : runtime_getObj (h ++ [o]) (dom h) = Some o.
Proof.
  unfold runtime_getObj. rewrite (nth_error_app2 h [o] (le_n (length h))). rewrite Nat.sub_diag. reflexivity.
Qed.

Lemma new_core CT sΓ rΓ h x qc C ys vals l1 qthisr o qadapted h' Tx argtypes consig :
  wf_r_config CT sΓ rΓ h ->
  static_getType sΓ x = Some Tx ->
  static_getType_list sΓ ys = Some argtypes ->
  constructor_sig_lookup CT C = Some consig ->
  vpa_mutability_bound (qc2q qc) (cqualifier consig) = qc2q qc ->
  Forall2 (fun arg T => qualified_type_subtype CT arg T) argtypes
    (map (vpa_mutability_constructor_param qc) (cparams consig)) ->
  qualified_type_subtype CT (Build_qualified_type (qc2q qc) C) Tx ->
  runtime_getVal rΓ 0 = Some (Iot l1) ->
  runtime_lookup_list rΓ ys = Some vals ->
  r_muttype h l1 = Some qthisr ->
  vpa_mutability_object_creation qthisr qc = qadapted ->
  o = mkObj (mkruntime_type qadapted C) vals ->
  h' = h ++ [o] ->
  wf_heap CT h' /\ heap_ext h h' /\ imm_pres h h' /\ tv CT h' qthisr Tx (Iot (dom h)).
Proof.
  intros Hc HTx Hargs Hcons Hqc Hsubs Hres Hthis Hlook Hmut Hadapt Ho Hh'.
  destruct (wfc_parts _ _ _ _ Hc) as (Hct & Hh & Hr & Hs & Hl).
  pose proof (this_getVal _ _ Hthis) as Hthis'.
  pose proof (wfc_tv _ _ _ _ _ _ Hc Hthis' Hmut) as Hfa.
  pose proof (args_tv _ _ _ _ _ _ _ _ Hfa Hargs Hlook) as Hatv.
  destruct (ctor_wf _ _ _ Hct Hcons) as (Hbound & fds & Hcf & Hlenp & HC).
  apply Forall2_map_r in Hsubs.
  assert (Hlt1 : l1 < dom h).
  { destruct (wfc_this _ _ _ _ Hc) as (ι0 & q0 & tl & Hv & Hlt & _).
    rewrite Hv in Hthis'. simpl in Hthis'. inversion Hthis'; subst. exact Hlt. }
  assert (Hlen' : length h' = S (length h)) by (rewrite Hh'; rewrite length_app; simpl; lia).
  assert (He : heap_ext h h').
  { intros l o1 H1. pose proof (getObj_lt _ _ _ H1) as Hl1. exists o1. split; [|reflexivity].
    rewrite Hh'. rewrite getObj_app_l; auto. }
  assert (Hnew : runtime_getObj h' (dom h) = Some o) by (rewrite Hh'; apply getObj_app_new).
  assert (Hrtu : wf_rtypeuse CT (rqtype (rt_type o)) (rctype (rt_type o))).
  { subst o. simpl. unfold wf_rtypeuse. rewrite Hbound. split.
    - eapply bound_lt; eauto.
    - rewrite <- Hadapt. apply new_agree. exact Hqc. }
  assert (Hwo : wf_obj CT h' (dom h)).
  { apply wf_obj_intro with (o := o); [exact Hnew|exact Hrtu|].
    subst o. simpl. exists fds. split; [exact Hcf|].
    assert (Hlv : length vals = length fds).
    { pose proof (Forall2_length Hatv) as E1. pose proof (Forall2_length Hsubs) as E2.
      rewrite <- Hlenp. lia. }
    split; [exact Hlv|].
    apply Forall2_flip.
    eapply Forall2_compose3; [exact Hatv | exact Hsubs | exact HC |].
    intros a b c d Hab Hac Hcd. unfold fld_ok.
    destruct b as [|ly]; auto. simpl in Hab. unfold wf_r_typable in Hab.
    destruct (r_type h ly) as [rty|] eqn:Ery; [|contradiction]. destruct Hab as (Hb1 & Hq1).
    destruct (r_type_getObj _ _ _ Ery) as (oy & Hoy & _).
    pose proof (getObj_lt _ _ _ Hoy) as Hlty.
    rewrite Hh'. rewrite (getObj_app_l h _ ly Hlty). rewrite Hoy.
    exists rty. split.
    - eapply ext_r_type; [|exact Ery]. subst h'. exact He.
    - split.
      + eapply base_trans; [exact Hb1|]. eapply base_trans; [apply qsub_base in Hac; exact Hac|].
        apply qsub_base in Hcd. exact Hcd.
      + rewrite <- Hadapt. pose proof (qsub_qss _ _ _ Hac) as Hq2. pose proof (qsub_qss _ _ _ Hcd) as Hq3.
        simpl in Hq2, Hq3. eapply new_fld_ok; eauto. }
  assert (Hwh : wf_heap CT h').
  { intros l Hl'. rewrite Hlen' in Hl'. destruct (Nat.eq_dec l (dom h)) as [E|Hne].
    - subst l. exact Hwo.
    - eapply wf_obj_ext; [exact He | | apply Hh; lia].
      assert (Hl2 : l < dom h) by lia. rewrite Hh'. rewrite (getObj_app_l h _ l Hl2). reflexivity. }
  refine (conj Hwh (conj He (conj _ _))).
  - intros l C0 vals0 H1. pose proof (getObj_lt _ _ _ H1) as Hl1.
    rewrite Hh'. rewrite getObj_app_l; auto.
  - simpl. unfold wf_r_typable. rewrite (r_type_of_obj _ _ _ Hnew). subst o. simpl.
    split.
    + apply qsub_base in Hres. exact Hres.
    + rewrite <- Hadapt. apply qsub_qss in Hres. simpl in Hres. apply new_res_ok. exact Hres.
Qed.

(* ---------- method calls ---------- *)

Lemma tc_RDM_self rq : tc rq RDM rq.
Proof. destruct rq; exact I. Qed.

Lemma base_bsub CT a b c : base_subtype CT a b -> bsub CT b c -> base_subtype CT a c.
Proof. intros H [E|H2]; [subst; exact H | eapply base_trans; eauto]. Qed.

Lemma call_frame CT sΓ rΓ h (vq : Syntax.q -> Syntax.q -> Syntax.q) y zs m ly cy Ty argtypes vals mS mR ι0 q0 :
  vq_recv vq -> vq_arg vq ->
  wf_r_config CT sΓ rΓ h ->
  get_this_var_mapping (vars rΓ) = Some ι0 -> r_muttype h ι0 = Some q0 ->
  static_getType sΓ y = Some Ty -> runtime_getVal rΓ y = Some (Iot ly) ->
  r_basetype h ly = Some cy ->
  static_getType_list sΓ zs = Some argtypes -> runtime_lookup_list rΓ zs = Some vals ->
  FindMethodWithName CT (sctype Ty) m mS -> FindMethodWithName CT cy m mR ->
  (qualified_type_subtype CT Ty
     (Build_qualified_type (vq (sqtype Ty) (sqtype (mreceiver (msignature mS))))
                           (sctype (mreceiver (msignature mS)))) \/
   (sqtype Ty = RO /\ sqtype (mreceiver (msignature mS)) = RDM /\ base_subtype CT (sctype Ty) (sctype (mreceiver (msignature mS)))))  ->
  Forall2 (fun arg T => qualified_type_subtype CT arg
             (Build_qualified_type (vq (sqtype Ty) (sqtype T)) (sctype T)))
          argtypes (mparams (msignature mS)) ->
  exists rq, r_type h ly = Some (mkruntime_type rq cy) /\ SO CT rq mS mR /\
    base_subtype CT cy (sctype (mreceiver (msignature mR))) /\
    Forall2 (tv CT h rq) (mreceiver (msignature mR) :: mparams (msignature mR)) (Iot ly :: vals).
Proof.
  intros Hrecv Harg Hc Hthis Hq0 HTy Hvy Hbase Hargs Hlook HfS HfR Hrcv HargsSub.
  destruct (wfc_parts _ _ _ _ Hc) as (Hct & Hh & Hr & Hs & Hl).
  pose proof (tv_this_var _ _ _ _ _ _ _ _ _ Hc Hthis Hq0 HTy Hvy) as Htvy. simpl in Htvy.
  pose proof (wfc_tv _ _ _ _ _ _ Hc Hthis Hq0) as Hfa.
  pose proof (args_tv _ _ _ _ _ _ _ _ Hfa Hargs Hlook) as Hatv.
  unfold wf_r_typable in Htvy.
  destruct (r_type h ly) as [rt|] eqn:Ert; [|contradiction].
  destruct Htvy as (Hb & Hq).
  destruct (r_type_getObj _ _ _ Ert) as (oy & Hoy & Hrt).
  unfold r_basetype in Hbase. rewrite Hoy in Hbase. inversion Hbase as [Ecy].
  assert (Hcy : rctype rt = cy) by (rewrite <- Hrt; exact Ecy).
  destruct rt as [rq cy'] eqn:Ert'. simpl in Hcy. subst cy'.
  pose proof (getObj_lt _ _ _ Hoy) as Hlty.
  destruct (wf_obj_inv _ _ _ _ (Hh _ Hlty) Hoy) as (Hrtu & _).
  rewrite Hrt in Hrtu. simpl in Hrtu. unfold wf_rtypeuse in Hrtu.
  destruct (bound CT cy) as [qb|] eqn:Hbnd; [|contradiction].
  destruct Hrtu as (_ & Hagree).
  assert (Hso : SO CT rq mS mR).
  { eapply disp_chain; [exact Hct | apply base_anc; exact Hb | exact HfR | exact HfS | exact Hbnd | exact Hagree]. }
  destruct (find_wf_method _ _ _ _ Hct HfR) as (D & HbD & Hwm).
  destruct (wf_method_parts _ _ _ Hwm) as (_ & _ & HrD).
  assert (HbR : base_subtype CT cy (sctype (mreceiver (msignature mR)))) by (rewrite HrD; exact HbD).
  exists rq. split; [rewrite Ecy; reflexivity|]. split; [exact Hso|]. split; [first [exact HbR | (rewrite Ecy; exact HbR)]|].
  destruct Hso as (Hsc & Hsr & Hsp & Hsret).
  constructor.
  - simpl. unfold wf_r_typable. rewrite Ert. simpl. split; [exact HbR|].
    apply Hsr. destruct Hrcv as [Hrs | (E1 & E2 & E3)].
    + apply qsub_qss in Hrs. simpl in Hrs. eapply Hrecv; eauto.
    + rewrite E2. apply tc_RDM_self.
  - eapply Forall2_compose3; [exact Hatv | exact HargsSub | exact Hsp |].
    intros a b c d Hab Hac (Hcd1 & Hcd2).
    destruct b as [|l]; [exact I|]. simpl in Hab |- *. unfold wf_r_typable in Hab |- *.
    destruct (r_type h l) as [rtb|] eqn:Ertb; [|contradiction].
    destruct Hab as (Hb1 & Hq1). split.
    + eapply base_bsub; [|exact Hcd1]. eapply base_trans; [exact Hb1|]. apply qsub_base in Hac. exact Hac.
    + apply Hcd2. apply qsub_qss in Hac. simpl in Hac. eapply Harg; eauto.
Qed.

Lemma call_ret CT h' (vq : Syntax.q -> Syntax.q -> Syntax.q) Ty mS mR rq q0 Tb Tx retval :
  vq_ret vq -> SO CT rq mS mR -> tc rq (sqtype Ty) q0 ->
  tv CT h' rq Tb retval ->
  qualified_type_subtype CT Tb (mret (msignature mR)) ->
  qualified_type_subtype CT
    (Build_qualified_type (vq (sqtype Ty) (sqtype (mret (msignature mS)))) (sctype (mret (msignature mS)))) Tx ->
  tv CT h' q0 Tx retval.
Proof.
  intros Hret (Hsc & Hsr & Hsp & Hbs & Htc) Hq Htv Hsub1 Hsub2.
  eapply tv_sub; [|exact Hsub2].
  eapply tv_sub in Htv; [|exact Hsub1].
  destruct retval as [|l]; [exact I|]. simpl in Htv |- *. unfold wf_r_typable in Htv |- *.
  destruct (r_type h' l) as [rtl|]; [|contradiction]. destruct Htv as (Hb1 & Hq1). split.
  - simpl. eapply base_bsub; eauto.
  - simpl. eapply Hret; [exact Hq|]. apply Htc. exact Hq1.
Qed.

Definition post (CT : class_table) (sΓ' : s_env) (rΓ : r_env) (h : heap) (rΓ' : r_env) (h' : heap) : Prop :=
  wf_r_config CT sΓ' rΓ' h' /\ heap_ext h h' /\ imm_pres h h' /\
  get_this_var_mapping (vars rΓ') = get_this_var_mapping (vars rΓ).

Lemma stmt_typing_wf_senv CT sΓ mt s sΓ' : stmt_typing CT sΓ mt s sΓ' -> wf_senv CT sΓ.
Proof. intros H; destruct H; assumption. Qed.

Lemma Forall2_valid CT h q l vals : Forall2 (tv CT h q) l vals -> Forall (valid_val h) vals.
Proof. intros H; induction H; constructor; auto. eapply tv_valid; eauto. Qed.

Lemma scope_cs m : method_scope_subtype m ConcreteState -> m = ConcreteState \/ m = TransitiveState.
Proof. intros H; inversion H; auto. Qed.

Lemma scope_ts m : method_scope_subtype m TransitiveState -> m = TransitiveState.
Proof. intros H; inversion H; auto. Qed.

Lemma call_step CT sΓ rΓ h (vq : Syntax.q -> Syntax.q -> Syntax.q) x y m zs vals ly cy
  mdefS mdef mstmt rv retval h' rΓ' rΓ'' Tx Ty argtypes :
  vq_recv vq -> vq_arg vq -> vq_ret vq ->
  wf_r_config CT sΓ rΓ h -> x <> 0 ->
  static_getType sΓ x = Some Tx -> static_getType sΓ y = Some Ty ->
  static_getType_list sΓ zs = Some argtypes ->
  FindMethodWithName CT (sctype Ty) m mdefS ->
  qualified_type_subtype CT
    (Build_qualified_type (vq (sqtype Ty) (sqtype (mret (msignature mdefS)))) (sctype (mret (msignature mdefS)))) Tx ->
  (qualified_type_subtype CT Ty
     (Build_qualified_type (vq (sqtype Ty) (sqtype (mreceiver (msignature mdefS))))
                           (sctype (mreceiver (msignature mdefS)))) \/
   (sqtype Ty = RO /\ sqtype (mreceiver (msignature mdefS)) = RDM /\ base_subtype CT (sctype Ty) (sctype (mreceiver (msignature mdefS)))))  ->
  Forall2 (fun arg T => qualified_type_subtype CT arg
             (Build_qualified_type (vq (sqtype Ty) (sqtype T)) (sctype T)))
          argtypes (mparams (msignature mdefS)) ->
  (mscope (msignature mdefS) = ConcreteState \/ mscope (msignature mdefS) = TransitiveState) ->
  runtime_getVal rΓ y = Some (Iot ly) -> r_basetype h ly = Some cy ->
  FindMethodWithName CT cy m mdef ->
  mstmt = mbody_stmt (Syntax.mbody mdef) -> rv = mreturn (Syntax.mbody mdef) ->
  runtime_lookup_list rΓ zs = Some vals ->
  rΓ' = mkr_env (Iot ly :: vals) ->
  (forall sΓ0 mt0 sΓ1, (mt0 = ConcreteState \/ mt0 = TransitiveState) ->
     wf_r_config CT sΓ0 rΓ' h -> stmt_typing CT sΓ0 mt0 mstmt sΓ1 ->
     post CT sΓ1 rΓ' h rΓ'' h') ->
  runtime_getVal rΓ'' rv = Some retval ->
  post CT sΓ rΓ h (set_vars rΓ (update x retval (vars rΓ))) h'.
Proof.
  intros Hvr Hva Hvt Hc Hx HTx HTy Hargs HfS Hret_sub Hrcv Harg Hscope Hvy Hbase HfR Hstmt Hret Hlook Hframe IH Hretval.
  destruct (wfc_parts _ _ _ _ Hc) as (Hct & Hh & Hr & Hs & Hl).
  destruct (wfc_this _ _ _ _ Hc) as (ι0 & q0 & tl & Hvars & Hlt0 & Hq0).
  assert (Hthis : get_this_var_mapping (vars rΓ) = Some ι0) by (rewrite Hvars; reflexivity).
  destruct (call_frame _ _ _ _ vq y zs m ly cy Ty argtypes vals mdefS mdef ι0 q0 Hvr Hva Hc Hthis Hq0
              HTy Hvy Hbase Hargs Hlook HfS HfR Hrcv Harg) as (rq & Hrty & Hso & HbR & Hfa).
  pose proof (tv_this_var _ _ _ _ _ _ _ _ _ Hc Hthis Hq0 HTy Hvy) as Htvy. simpl in Htvy.
  unfold wf_r_typable in Htvy. rewrite Hrty in Htvy. destruct Htvy as (_ & Hqty). simpl in Hqty.
  destruct (find_wf_method _ _ _ _ Hct HfR) as (D & HbD & Hwm).
  destruct (wf_method_parts _ _ _ Hwm) as ((sΓb & Tb & Hbty & Hretlt & Hnth & HTb) & _ & _).
  assert (Hscope' : mscope (msignature mdef) = ConcreteState \/ mscope (msignature mdef) = TransitiveState).
  { destruct Hso as (Hsc & _). rewrite Hsc. exact Hscope. }
  pose proof (Forall2_length Hfa) as Hlenfa.
  pose proof (Forall2_length (args_tv _ _ _ _ _ _ _ _ (wfc_tv _ _ _ _ _ _ Hc Hthis Hq0) Hargs Hlook)) as Hlenv.
  destruct (r_type_getObj _ _ _ Hrty) as (oy & Hoy & Hrt).
  pose proof (getObj_lt _ _ _ Hoy) as Hlty.
  assert (Hmut : r_muttype h ly = Some rq).
  { unfold r_muttype. rewrite Hoy. rewrite Hrt. reflexivity. }
  assert (Hcallee : wf_r_config CT (mreceiver (msignature mdef) :: mparams (msignature mdef)) rΓ' h).
  { subst rΓ'. refine (wfc_intro _ _ _ _ Hct Hh _ (stmt_typing_wf_senv _ _ _ _ _ Hbty) _ _).
    - unfold wf_renv. simpl. split; [lia|]. split.
      + exists ly. split; [reflexivity|exact Hlty].
      + constructor.
        * simpl. rewrite Hoy. exact I.
        * eapply Forall2_valid. exact (args_tv _ _ _ _ _ _ _ _ (wfc_tv _ _ _ _ _ _ Hc Hthis Hq0) Hargs Hlook).
    - simpl. exact Hlenfa.
    - intros ι q Hι Hq. simpl in Hι. inversion Hι; subst ι.
      rewrite Hmut in Hq. inversion Hq; subst q. exact Hfa. }
  destruct (IH _ _ _ Hscope' Hcallee (ltac:(rewrite Hstmt; exact Hbty) : stmt_typing CT _ _ mstmt _))
    as (Hc'' & He & Hi & Hthis'').
  destruct (wfc_parts _ _ _ _ Hc'') as (_ & Hh'' & _).
  assert (Hthis3 : get_this_var_mapping (vars rΓ'') = Some ly).
  { rewrite Hthis''. rewrite Hframe. reflexivity. }
  assert (Hmut' : r_muttype h' ly = Some rq) by (eapply ext_r_muttype; eauto).
  assert (Hnth' : static_getType sΓb rv = Some Tb).
  { unfold static_getType. rewrite Hret. exact Hnth. }
  pose proof (tv_this_var _ _ _ _ _ _ _ _ _ Hc'' Hthis3 Hmut' Hnth' Hretval) as Htvr.
  refine (conj _ (conj He (conj Hi _))).
  - eapply wfc_update; [exact Hc | exact He | exact Hh'' | exact Hx | exact HTx |].
    intros ι q Hι Hq. rewrite Hthis in Hι. inversion Hι; subst ι.
    rewrite Hq0 in Hq. inversion Hq; subst q.
    eapply call_ret; [exact Hvt | exact Hso | exact Hqty | exact Htvr | exact HTb | exact Hret_sub].
  - simpl. apply this_update; exact Hx.
Qed.

Lemma wfc_local CT sΓ rΓ h T : wf_r_config CT sΓ rΓ h -> wf_stypeuse CT (sqtype T) (sctype T) ->
  wf_r_config CT (sΓ ++ [T]) (set_vars rΓ (vars rΓ ++ [Null_a])) h.
Proof.
  intros Hc HT. destruct (wfc_parts _ _ _ _ Hc) as (Hct & Hh & Hr & Hs & Hl).
  destruct (wfc_this _ _ _ _ Hc) as (ι0 & q0 & tl & Hvars & Hlt0 & Hq0).
  assert (Hthis : get_this_var_mapping (vars rΓ) = Some ι0) by (rewrite Hvars; reflexivity).
  assert (Hthis2 : get_this_var_mapping (vars rΓ ++ [Null_a]) = Some ι0)
    by (rewrite Hvars; reflexivity).
  refine (wfc_intro _ _ _ _ Hct Hh _ _ _ _).
  - destruct Hr as (Hd & _ & Hf). unfold wf_renv. simpl. split.
    + rewrite length_app. simpl. lia.
    + split.
      * exists ι0. split; [exact Hthis2 | exact Hlt0].
      * apply Forall_app. split; [exact Hf|]. constructor; [exact I | constructor].
  - destruct Hs as (Hd & Hf). split.
    + rewrite length_app. simpl. lia.
    + apply Forall_app. split; [exact Hf|]. constructor; [exact HT | constructor].
  - simpl. rewrite !length_app. simpl. lia.
  - intros ι q Hι Hq. simpl in Hι. rewrite Hthis2 in Hι. inversion Hι; subst ι.
    rewrite Hq0 in Hq. inversion Hq; subst q.
    simpl. apply Forall2_app; [eapply wfc_tv; eauto|]. constructor; [exact I | constructor].
Qed.

Lemma cs_ts_mut q0 a0 : vpa_assignability_cs_ts q0 a0 = Assignable -> q0 = Mut.
Proof. destruct q0, a0; simpl; intros H; try discriminate; reflexivity. Qed.

Lemma preserve : forall CT rΓ h s r rΓ' h',
  eval_stmt CT rΓ h s r rΓ' h' -> r = OK ->
  forall sΓ mt sΓ', (mt = ConcreteState \/ mt = TransitiveState) ->
  wf_r_config CT sΓ rΓ h -> stmt_typing CT sΓ mt s sΓ' -> post CT sΓ' rΓ h rΓ' h'.
Proof.
  intros CT rΓ h s r rΓ' h' Heval. induction Heval; intros Hr sΓ0 mt sΓ' Hmt Hc Hty;
    try discriminate Hr.
  - (* Skip *)
    inversion Hty; subst.
    exact (conj Hc (conj (heap_ext_refl _) (conj (imm_pres_refl _) eq_refl))).
  - (* Local *)
    inversion Hty; subst.
    refine (conj (wfc_local _ _ _ _ _ Hc Hwf_T) (conj (heap_ext_refl _) (conj (imm_pres_refl _) _))).
    destruct (wfc_this _ _ _ _ Hc) as (ι0 & q0 & tl & Hvars & _).
    simpl. rewrite Hvars. reflexivity.
  - (* Assign *)
    inversion Hty; subst.
    destruct (wfc_parts _ _ _ _ Hc) as (Hct & Hh & _).
    refine (conj _ (conj (heap_ext_refl _) (conj (imm_pres_refl _) _))).
    + eapply wfc_update; [exact Hc | apply heap_ext_refl | exact Hh | exact Hnot_rcv | exact Hget_x |].
      intros ι q Hι Hq. eapply tv_sub; [|exact Hsub]. eapply expr_sound; eauto.
    + simpl. apply this_update. exact Hnot_rcv.
  - (* FldWrite *)
    destruct Hmt as [Hmt|Hmt]; subst mt; inversion Hty; subst.
    + apply cs_ts_mut in Hassignable.
      destruct (fldwrite_core CT _ rΓ h x f y loc_x o val_y vf Tx Ty fieldT
                  vpa_mutability_stype_fld_abstract_state _ write_ok_abs
                  Hc Hget_x Hget_y Hassignable Hfld_def Hsub Hval_x Hobj Hfield Hval_y eq_refl)
        as (A & B & C).
      exact (conj A (conj B (conj C eq_refl))).
    + apply cs_ts_mut in Hassignable.
      destruct (fldwrite_core CT _ rΓ h x f y loc_x o val_y vf Tx Ty fieldT
                  vpa_mutability_stype_fld_readonly_state _ write_ok_ro
                  Hc Hget_x Hget_y Hassignable Hfld_def Hsub Hval_x Hobj Hfield Hval_y eq_refl)
        as (A & B & C).
      exact (conj A (conj B (conj C eq_refl))).
  - (* New *)
    inversion Hty; subst.
    destruct (new_core CT _ rΓ h x q_c c ys vals l1 qthisr _ _ _ Tx argtypes consig
                Hc Hget_x Hget_args Hconsig Hqc Harg_sub Hresult_sub Hthis Hargs Hmut eq_refl eq_refl eq_refl)
      as (Hwh & He & Hi & Htv).
    refine (conj _ (conj He (conj Hi _))).
    + eapply wfc_update; [exact Hc | exact He | exact Hwh | exact Hnot_rcv | exact Hget_x |].
      intros ι q Hι Hq. pose proof (this_getVal _ _ Hthis) as Ht. rewrite Hι in Ht.
      inversion Ht; subst ι. rewrite Hmut in Hq. inversion Hq; subst q. exact Htv.
    + simpl. apply this_update. exact Hnot_rcv.
  - (* Call *)
    destruct Hfind as [HfindR Hmb].
    destruct Hmt as [Hmt|Hmt]; subst mt; inversion Hty; subst.
    + (* CS, ST_Call *)
      assert (Hsc : mscope (msignature mdef0) = ConcreteState \/ mscope (msignature mdef0) = TransitiveState).
      { destruct Hscope as [E|(_ & E)]; [discriminate|]. apply scope_cs. exact E. }
      refine (call_step CT _ rΓ h vpa_mutability_qq_abstract_state x y m zs vals ly cy _ mdef
                _ _ retval _ _ _ Tx Ty argtypes
                vq_abs_recv vq_abs_arg vq_abs_ret Hc Hnot_rcv Hget_x Hget_y Hget_args Hfind_m Hret_sub
                Hrcv_sub Harg_sub Hsc Hval_y Hbase HfindR eq_refl eq_refl Hargs eq_refl _ _).
      * intros s0 m0 s1 Hm Hc0 Hty0. exact (IHHeval eq_refl s0 m0 s1 Hm Hc0 Hty0).
      * exact Hretval.
    + exfalso. apply Hmt_not_cs2. reflexivity.
    + exfalso. destruct Hscope as [E|(E & _)]; discriminate.
    + (* TS, readonly *)
      assert (Hsc : mscope (msignature mdef0) = ConcreteState \/ mscope (msignature mdef0) = TransitiveState).
      { right. apply scope_ts. exact Hmt_sub. }
      refine (call_step CT _ rΓ h vpa_mutability_qq_readonly_state x y m zs vals ly cy _ mdef
                _ _ retval _ _ _ Tx Ty argtypes
                vq_ro_recv vq_ro_arg vq_ro_ret Hc Hnot_rcv Hget_x Hget_y Hget_args Hfind_m Hret_sub
                Hrcv_sub Harg_sub Hsc Hval_y Hbase HfindR eq_refl eq_refl Hargs eq_refl _ _).
      * intros s0 m0 s1 Hm Hc0 Hty0. exact (IHHeval eq_refl s0 m0 s1 Hm Hc0 Hty0).
      * exact Hretval.
  - (* Seq *)
    inversion Hty; subst.
    destruct (IHHeval1 eq_refl _ _ _ Hmt Hc Htype1) as (C1 & E1 & I1 & T1).
    destruct (IHHeval2 eq_refl _ _ _ Hmt C1 Htype2) as (C2 & E2 & I2 & T2).
    refine (conj C2 (conj (heap_ext_trans _ _ _ E1 E2) (conj (imm_pres_trans _ _ _ I1 I2) _))).
    congruence.
Qed.

(* ---------- reachability from an immutable root ---------- *)

Lemma reach_imm CT h : wf_class_table CT -> wf_heap CT h -> forall l0 l1, reachable_abs CT h l0 l1 ->
  (exists C vals, runtime_getObj h l0 = Some (mkObj (mkruntime_type Imm_r C) vals)) ->
  exists C vals, runtime_getObj h l1 = Some (mkObj (mkruntime_type Imm_r C) vals).
Proof.
  intros Hct Hh l0 l1 Hr. induction Hr; intros Hs; [exact Hs| |].
  - destruct Hs as (C0 & vals0 & Hs). rewrite Hs in Hobj. inversion Hobj; subst.
    destruct (wf_obj_inv _ _ _ _ (Hh _ (getObj_lt _ _ _ Hs)) Hs) as (_ & fds & Hcf & Hlen & HF2).
    destruct (Forall2_nth_l _ _ _ HF2 k _ Hfield) as (fd & Hfd & Hok).
    assert (Hmf : mutability (ftype fd) = RDM_f \/ mutability (ftype fd) = Imm_f).
    { destruct Hmut_abs as [(fdef & Hfl & Hm) | (fdef & Hfl & Hm)]; inversion Hfl; subst.
      - assert (E : fields = fds) by (eapply CollectFields_det; eauto). subst fields.
        unfold gget in Hget. simpl in Hfd. rewrite Hget in Hfd. inversion Hfd; subst. left; exact Hm.
      - assert (E : fields = fds) by (eapply CollectFields_det; eauto). subst fields.
        unfold gget in Hget. simpl in Hfd. rewrite Hget in Hfd. inversion Hfd; subst. right; exact Hm. }
    unfold fld_ok in Hok. destruct (runtime_getObj h l1) as [o1|] eqn:Eo1; [|contradiction].
    destruct Hok as (rqt & Hrt & _ & Hq). simpl in Hq.
    destruct (r_type_getObj _ _ _ Hrt) as (o2 & Ho2 & Hrt2).
    assert (Eq : rqtype rqt = Imm_r).
    { destruct Hmf as [E|E]; rewrite E in Hq; simpl in Hq; destruct (rqtype rqt); auto; contradiction. }
    destruct rqt as [rq' c']. simpl in Eq. subst rq'.
    destruct o2 as [rt2 f2]. simpl in Hrt2. subst rt2. rewrite Eo1 in Ho2. inversion Ho2; subst.
    eauto.
  - apply IHHr2. apply IHHr1. exact Hs.
Qed.

Theorem concrete_state_preservation :
  forall CT sΓ rΓ h stmt rΓ' h' sΓ' root C0 vals0 l C qr vals f
    (Hroot_imm : runtime_getObj h root =
      Some (mkObj (mkruntime_type Imm_r C0) vals0))
    (Hreach : reachable_abs CT h root l)
    (Hwf : wf_r_config CT sΓ rΓ h)
    (Htyping : stmt_typing CT sΓ ConcreteState stmt sΓ')
    (Heval : eval_stmt CT rΓ h stmt OK rΓ' h')
    (Hobj_start : runtime_getObj h l =
      Some (mkObj (mkruntime_type qr C) vals)),
    exists vals',
      runtime_getObj h' l = Some (mkObj (mkruntime_type qr C) vals') /\
      nth_error vals f = nth_error vals' f.
Proof.
  intros.
  destruct (wfc_parts _ _ _ _ Hwf) as (Hct & Hh & _).
  destruct (reach_imm _ _ Hct Hh _ _ Hreach (ex_intro _ C0 (ex_intro _ vals0 Hroot_imm)))
    as (C1 & vals1 & Hl).
  rewrite Hl in Hobj_start. inversion Hobj_start; subst.
  destruct (preserve CT rΓ h stmt OK rΓ' h' Heval eq_refl sΓ ConcreteState sΓ'
              (or_introl eq_refl) Hwf Htyping) as (_ & _ & Himm & _).
  eexists. split; [exact (Himm _ _ _ Hl) | reflexivity].
Qed.
