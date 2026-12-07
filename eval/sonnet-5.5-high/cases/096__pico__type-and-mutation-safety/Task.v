Require Import Syntax Notations Helpers Typing Subtyping Bigstep ViewpointAdaptation.

From Stdlib Require Import List.

From Stdlib Require String.

Import ListNotations.

From Stdlib Require Import Lia.


(* ---------- qualifier-level facts ---------- *)

Lemma q_sub_trans : forall a b c, q_subtype a b -> q_subtype b c -> q_subtype a c.
Proof.
  intros a b c H1 H2. inversion H1; subst; inversion H2; subst;
    try constructor; auto.
Qed.

Lemma qts_inv : forall CT t1 t2, qualified_type_subtype CT t1 t2 ->
  q_subtype (sqtype t1) (sqtype t2) /\ base_subtype CT (sctype t1) (sctype t2).
Proof.
  intros CT t1 t2 H. induction H.
  - auto.
  - destruct IHqualified_type_subtype1, IHqualified_type_subtype2.
    split; [eapply q_sub_trans | eapply base_trans]; eauto.
  - split; [constructor; auto | constructor; auto].
Qed.

Lemma qtc_sub : forall rq q1 q2 ctx, q_subtype q1 q2 ->
  qualifier_typable_context rq q1 ctx -> qualifier_typable_context rq q2 ctx.
Proof.
  intros rq q1 q2 ctx H. inversion H; subst; auto.
  - destruct rq, ctx; simpl; auto.
  - destruct rq, ctx; simpl; intros; contradiction.
Qed.

Definition val_typable (CT: class_table) (h: heap) (v: value) (T: qualified_type) (qctx: q_r) : Prop :=
  match v with
  | Null_a => True
  | Iot l => wf_r_typable CT h l T qctx
  end.

Definition vars_typed (CT: class_table) (sΓ: s_env) (rΓ: r_env) (h: heap) (qctx: q_r) : Prop :=
  forall i T, nth_error sΓ i = Some T ->
    exists v, runtime_getVal rΓ i = Some v /\ val_typable CT h v T qctx.

Lemma val_typable_sub : forall CT h v T1 T2 qctx,
  qualified_type_subtype CT T1 T2 -> val_typable CT h v T1 qctx -> val_typable CT h v T2 qctx.
Proof.
  intros CT h v T1 T2 qctx Hs. destruct v; simpl; auto.
  unfold wf_r_typable. destruct (r_type h l); auto.
  intros [Hb Hq]. apply qts_inv in Hs as [Hq2 Hb2].
  split; [eapply base_trans; eauto | eapply qtc_sub; eauto].
Qed.

Definition heap_mono (h h': heap) : Prop :=
  forall ι t, r_type h ι = Some t -> r_type h' ι = Some t.

Lemma heap_mono_refl : forall h, heap_mono h h.
Proof. unfold heap_mono; auto. Qed.

Lemma heap_mono_trans : forall h1 h2 h3, heap_mono h1 h2 -> heap_mono h2 h3 -> heap_mono h1 h3.
Proof. unfold heap_mono; auto. Qed.

Lemma val_typable_mono : forall CT h h' v T qctx,
  heap_mono h h' -> val_typable CT h v T qctx -> val_typable CT h' v T qctx.
Proof.
  intros CT h h' v T qctx Hm. destruct v; simpl; auto.
  unfold wf_r_typable. destruct (r_type h l) eqn:E; [|intros []].
  rewrite (Hm _ _ E). auto.
Qed.

Lemma r_muttype_r_type : forall h ι q,
  r_muttype h ι = Some q <-> exists t, r_type h ι = Some t /\ rqtype t = q.
Proof.
  intros. unfold r_muttype, r_type. destruct (runtime_getObj h ι); split.
  - intros H. inversion H. eauto.
  - intros [t [Ht <-]]. inversion Ht. reflexivity.
  - discriminate.
  - intros [t [Ht _]]; discriminate.
Qed.

Lemma r_type_getObj : forall h ι t, r_type h ι = Some t -> exists o, runtime_getObj h ι = Some o /\ rt_type o = t.
Proof.
  unfold r_type; intros. destruct (runtime_getObj h ι); inversion H; eauto.
Qed.

Lemma getObj_r_type : forall h ι o, runtime_getObj h ι = Some o -> r_type h ι = Some (rt_type o).
Proof. unfold r_type; intros h ι o H; rewrite H; reflexivity. Qed.

Lemma r_muttype_mono : forall h h' ι q, heap_mono h h' ->
  r_muttype h ι = Some q -> r_muttype h' ι = Some q.
Proof.
  intros h h' ι q Hm H. apply r_muttype_r_type in H as [t [Ht <-]].
  apply r_muttype_r_type. exists t. split; auto.
Qed.

(* ---------- brute-force qualifier lemmas ---------- *)

Lemma qsub_cases : forall a b, q_subtype a b -> (a = b /\ a <> Lost) \/ b = RO \/ a = Bot.
Proof. intros a b H; inversion H; subst; auto. Qed.

Ltac qinv H := apply qsub_cases in H; destruct H as [[? ?]|[?|?]]; subst.

Lemma qtc_Bot : forall rq ctx, ~ qualifier_typable_context rq Bot ctx.
Proof. intros [|] [|]; simpl; auto. Qed.


Ltac qcases :=
  repeat match goal with
  | H : q_subtype _ _ |- _ => apply qsub_cases in H
  end.

Ltac qbrute := intros;
  qcases;
  repeat match goal with
  | x : q |- _ => destruct x
  | x : q_r |- _ => destruct x
  | x : q_f |- _ => destruct x
  | x : q_c |- _ => destruct x
  | x : a |- _ => destruct x
  end;
  simpl in *;
  intuition (try discriminate; auto).

(* field read, abstract/readonly *)
Lemma QF2_abs : forall ro rf qx m ctx,
  qualifier_typable_context ro qx ctx ->
  qualifier_typable_heap rf (vpa_mutability_rec_fld ro m) ->
  qualifier_typable_context rf (vpa_mutability_stype_fld_abstract_state qx m) ctx.
Proof. intros ro rf qx m ctx; qbrute. Qed.

Lemma QF2_ro : forall ro rf qx m ctx,
  qualifier_typable_context ro qx ctx ->
  qualifier_typable_heap rf (vpa_mutability_rec_fld ro m) ->
  qualifier_typable_context rf (vpa_mutability_stype_fld_readonly_state qx m) ctx.
Proof. intros ro rf qx m ctx; qbrute. Qed.

Lemma QF1_abs : forall ro ry qx qy m ctx,
  qualifier_typable_context ro qx ctx ->
  qualifier_typable_context ry qy ctx ->
  q_subtype qy (vpa_mutability_stype_fld_abstract_state qx m) ->
  qualifier_typable_heap ry (vpa_mutability_rec_fld ro m).
Proof. intros ro ry qx qy m ctx; qbrute. Qed.

Lemma QF1_ro : forall ro ry qx qy m ctx,
  qualifier_typable_context ro qx ctx ->
  qualifier_typable_context ry qy ctx ->
  q_subtype qy (vpa_mutability_stype_fld_readonly_state qx m) ->
  qualifier_typable_heap ry (vpa_mutability_rec_fld ro m).
Proof. intros ro ry qx qy m ctx; qbrute. Qed.

Lemma QA_abs : forall ro qx ctx a0,
  qualifier_typable_context ro qx ctx ->
  vpa_assignability qx a0 = Assignable ->
  runtime_vpa_assignability ro a0 = Assignable.
Proof. intros ro qx ctx a0; qbrute. Qed.

Lemma QA_cs : forall ro qx ctx a0,
  qualifier_typable_context ro qx ctx ->
  vpa_assignability_cs_ts qx a0 = Assignable ->
  runtime_vpa_assignability ro a0 = Assignable.
Proof. intros ro qx ctx a0; qbrute. Qed.

(* calls *)
Lemma QRet_abs : forall rv rq ctx qy qt,
  qualifier_typable_context rq qy ctx -> qualifier_typable_context rv qt rq ->
  qualifier_typable_context rv (vpa_mutability_qq_abstract_state qy qt) ctx.
Proof. intros rv rq ctx qy qt; qbrute. Qed.

Lemma QRet_ro : forall rv rq ctx qy qt,
  qualifier_typable_context rq qy ctx -> qualifier_typable_context rv qt rq ->
  qualifier_typable_context rv (vpa_mutability_qq_readonly_state qy qt) ctx.
Proof. intros rv rq ctx qy qt; qbrute. Qed.

Lemma QArg_abs : forall rv rq ctx qy qa qp,
  qualifier_typable_context rq qy ctx -> qualifier_typable_context rv qa ctx ->
  q_subtype qa (vpa_mutability_qq_abstract_state qy qp) ->
  qualifier_typable_context rv qp rq.
Proof. intros rv rq ctx qy qa qp; qbrute. Qed.

Lemma QArg_ro : forall rv rq ctx qy qa qp,
  qualifier_typable_context rq qy ctx -> qualifier_typable_context rv qa ctx ->
  q_subtype qa (vpa_mutability_qq_readonly_state qy qp) ->
  qualifier_typable_context rv qp rq.
Proof. intros rv rq ctx qy qa qp; qbrute. Qed.

Lemma QRecv_abs : forall rq ctx qy qr,
  qualifier_typable_context rq qy ctx ->
  (q_subtype qy (vpa_mutability_qq_abstract_state qy qr) \/ (qy = RO /\ qr = RDM)) ->
  qualifier_typable_context rq qr rq.
Proof. intros rq ctx qy qr; intros H1 [H2|H2]; [|destruct H2; subst]; qbrute. Qed.

Lemma QRecv_ro : forall rq ctx qy qr,
  qualifier_typable_context rq qy ctx ->
  (q_subtype qy (vpa_mutability_qq_readonly_state qy qr) \/ (qy = RO /\ qr = RDM)) ->
  qualifier_typable_context rq qr rq.
Proof. intros rq ctx qy qr; intros H1 [H2|H2]; [|destruct H2; subst]; qbrute. Qed.

(* override *)
Lemma KL : forall rv rq qc q,
  vpa_mutability_runtime_bound_agree rq qc = true ->
  qualifier_typable_context rv (vpa_mutability_qq_abstract_state (qc2q qc) q) rq <->
  qualifier_typable_context rv q rq.
Proof. intros rv rq qc q; qbrute. Qed.

(* new *)
Lemma QNew : forall rqa qthisr qc cq pq aq m,
  qualifier_typable_context rqa aq qthisr ->
  q_subtype aq (vpa_mutability_qq_abstract_state (qc2q qc) pq) ->
  q_subtype (vpa_mutability_qq_abstract_state (qc2q cq) pq) (vpa_mutability_constructor_fld cq m) ->
  vpa_mutability_bound (qc2q qc) cq = qc2q qc ->
  qualifier_typable_heap rqa (vpa_mutability_rec_fld (vpa_mutability_object_creation qthisr qc) m).
Proof. intros rqa qthisr qc cq pq aq m; qbrute. Qed.


Lemma find_class_lt : forall CT C d, find_class CT C = Some d -> C < dom CT.
Proof.
  unfold find_class, gget; intros. apply nth_error_Some. rewrite H. discriminate.
Qed.

Lemma bound_lt : forall CT C q, bound CT C = Some q -> C < dom CT.
Proof.
  unfold bound; intros. destruct (find_class CT C) eqn:E; [|discriminate].
  eapply find_class_lt; eauto.
Qed.

Lemma CollectFields_det : forall CT C f1, CollectFields CT C f1 ->
  forall f2, CollectFields CT C f2 -> f1 = f2.
Proof.
  intros CT C f1 H1. induction H1; intros f2 H2; inversion H2; subst;
    try congruence.
  - rewrite Hfind in Hfind0. inversion Hfind0; subst.
    rewrite Hsuper in Hsuper0. inversion Hsuper0; subst.
    f_equal. apply IHCollectFields; auto.
Qed.

Lemma CF_ext : forall CT C D, base_subtype CT C D ->
  forall fs, CollectFields CT D fs -> exists fs2, CollectFields CT C (fs ++ fs2).
Proof.
  intros CT C D H. induction H; intros fs Hcf.
  - exists []. rewrite app_nil_r. auto.
  - destruct (IHbase_subtype2 _ Hcf) as [a Ha].
    destruct (IHbase_subtype1 _ Ha) as [b Hb].
    exists (a ++ b). rewrite app_assoc. auto.
  - unfold parent_lookup in Hparent.
    destruct (find_class CT C) as [def|] eqn:E; [|discriminate].
    eexists. eapply CF_Inherit; eauto.
Qed.

Lemma fieldlookup_sub : forall CT C D f fdef fds,
  base_subtype CT C D -> FieldLookup CT D f fdef -> CollectFields CT C fds ->
  gget fds f = Some fdef.
Proof.
  intros CT C D f fdef fds Hb Hfl Hcf. destruct Hfl as [CT0 D0 fs f0 fd0 Hcf0 Hget].
  destruct (CF_ext _ _ _ Hb _ Hcf0) as [fs2 H2].
  pose proof (CollectFields_det _ _ _ H2 _ Hcf) as E. subst fds.
  unfold gget in *. assert (f0 < length fs) by (apply nth_error_Some; rewrite Hget; discriminate). rewrite nth_error_app1; auto.
Qed.

Lemma wct_class : forall CT C d, wf_class_table CT -> find_class CT C = Some d -> wf_class CT d.
Proof.
  intros CT C d [Hf _] H. unfold find_class, gget in H.
  eapply Forall_forall in Hf; eauto. eapply nth_error_In; eauto.
Qed.

Lemma wct_name : forall CT C d, wf_class_table CT -> find_class CT C = Some d -> cname (signature d) = C.
Proof.
  intros CT C d [_ [_ [_ Hn]]] H. eapply Hn; eauto.
Qed.

Lemma wf_class_other : forall CT d p, wf_class CT d -> super (signature d) = Some p ->
  wf_constructor CT (cname (signature d)) (csignature (constructor (body d))) /\
  Forall (wf_method CT (cname (signature d))) (methods (body d)) /\
  (match bound CT p with
   | Some qs => class_qualifier (signature d) = qs \/ qs = RDM_c
   | None => True end).
Proof.
  intros CT d p H Hs. inversion H; subst; try congruence.
  rewrite Hsuper in Hs. inversion Hs; subst.
  destruct H0 as [Hc [Hm [_ Hb]]].
  split; [exact Hc|]. split; [exact Hm|].
  destruct (bound CT p); auto.
  destruct Hb as [fs [_ [Hq _]]]. auto.
Qed.

Lemma wf_class_obj : forall CT d, wf_class CT d -> super (signature d) = None ->
  methods (body d) = [] /\
  wf_constructor_object CT (cname (signature d)) (constructor (body d)).
Proof.
  intros CT d H Hs. inversion H; subst; try congruence. split; auto.
Qed.

Lemma find_class_some : forall CT C, C < dom CT -> exists d, find_class CT C = Some d.
Proof.
  unfold find_class, gget; intros. apply nth_error_Some in H.
  destruct (nth_error CT C); [eauto | congruence].
Qed.

Definition agreeq (rq : q_r) (ob : option q_c) : Prop :=
  exists qc, ob = Some qc /\ vpa_mutability_runtime_bound_agree rq qc = true.

Lemma agree_up : forall CT, wf_class_table CT -> forall C D, base_subtype CT C D ->
  forall rq, agreeq rq (bound CT C) -> agreeq rq (bound CT D).
Proof.
  intros CT Hwf C D H. induction H; intros rq Ha; auto.
  unfold parent_lookup in Hparent.
  destruct (find_class CT C) as [def|] eqn:E; [|discriminate].
  pose proof (wf_class_other _ _ _ (wct_class _ _ _ Hwf E) Hparent) as [_ [_ Hb]].
  pose proof (wct_name _ _ _ Hwf E) as Hn.
  destruct (find_class_some _ _ Hdom_D) as [dD ED].
  unfold bound in Ha, Hb |- *. rewrite E in Ha. rewrite ED in Hb |- *.
  destruct Ha as [qc [Hq Hag]]. inversion Hq; subst.
  destruct Hb as [Hb|Hb]; exists (class_qualifier (signature dD)); split; auto.
  - rewrite <- Hb. auto.
  - rewrite Hb. destruct rq; reflexivity.
Qed.

Lemma FM_find : forall CT C m md, FindMethodWithName CT C m md -> exists d, find_class CT C = Some d.
Proof. intros. inversion H; eauto. Qed.

Lemma FM_exists_sub : forall CT C D, base_subtype CT C D ->
  forall m md, FindMethodWithName CT D m md -> exists md', FindMethodWithName CT C m md'.
Proof.
  intros CT C D H. induction H; intros m md Hf.
  - eauto.
  - destruct (IHbase_subtype2 _ _ Hf) as [m2 H2]. eapply IHbase_subtype1; eauto.
  - destruct (find_class_some _ _ Hdom_C) as [d Ed].
    unfold parent_lookup in Hparent. rewrite Ed in Hparent.
    destruct (gget_method (methods (body d)) m) as [md'|] eqn:Eg.
    + exists md'. eapply FOM_Here; eauto.
    + exists md. eapply FOM_Super; eauto.
Qed.

Lemma FM_det : forall CT C m md1, FindMethodWithName CT C m md1 ->
  forall md2, FindMethodWithName CT C m md2 -> md1 = md2.
Proof.
  intros CT C m md1 H1. induction H1; intros md2 H2.
  - inversion H2 as [CT0 C0 def0 own0 m0 mdef0 Hf0 Ho0 Hg0 | CT0 C0 def0 parent0 m0 mdef0 own0 Hf0 Ho0 Hn0 Hs0 Hp0]; subst.
    + rewrite Hfind in Hf0. inversion Hf0; subst. rewrite Hget_method in Hg0. congruence.
    + rewrite Hfind in Hf0. inversion Hf0; subst. rewrite Hget_method in Hn0. discriminate.
  - inversion H2 as [CT0 C0 def0 own0 m0 mdef0 Hf0 Ho0 Hg0 | CT0 C0 def0 parent0 m0 mdef0 own0 Hf0 Ho0 Hn0 Hs0 Hp0]; subst.
    + rewrite Hfind in Hf0. inversion Hf0; subst. rewrite Hg0 in Hnot_here. discriminate.
    + rewrite Hfind in Hf0. inversion Hf0; subst. rewrite Hsuper in Hs0. inversion Hs0; subst.
      apply IHFindMethodWithName; auto.
Qed.

Lemma gget_method_in : forall ms m md, gget_method ms m = Some md ->
  In md ms /\ mname (msignature md) = m.
Proof.
  unfold gget_method; intros. apply find_some in H as [H1 H2]. split; auto.
  unfold eq_method_name in H2. apply Nat.eqb_eq in H2. auto.
Qed.

Definition bs_eq (CT : class_table) (a b : class_name) : Prop := a = b \/ base_subtype CT a b.

Lemma bs_eq_trans : forall CT a b c, bs_eq CT a b -> bs_eq CT b c -> bs_eq CT a c.
Proof.
  unfold bs_eq; intros CT a b c [H1|H1] [H2|H2]; subst; auto.
  right. eapply base_trans; eauto.
Qed.

Lemma bs_eq_base_trans : forall CT a b c, bs_eq CT a b -> base_subtype CT b c -> base_subtype CT a c.
Proof.
  unfold bs_eq; intros CT a b c [H1|H1] H2; subst; auto. eapply base_trans; eauto.
Qed.

Lemma base_bs_eq_trans : forall CT a b c, base_subtype CT a b -> bs_eq CT b c -> base_subtype CT a c.
Proof.
  unfold bs_eq; intros CT a b c H1 [H2|H2]; subst; auto. eapply base_trans; eauto.
Qed.

Lemma fm_wf : forall CT, wf_class_table CT -> forall C m md,
  FindMethodWithName CT C m md -> exists C', bs_eq CT C C' /\ wf_method CT C' md.
Proof.
  intros CT Hwf C m md H. induction H.
  - apply gget_method_in in Hget_method as [Hin _].
    exists C. split; [left; auto|].
    pose proof (wct_class _ _ _ Hwf Hfind) as Hc.
    pose proof (wct_name _ _ _ Hwf Hfind) as Hn.
    destruct (super (signature def)) as [p|] eqn:Es.
    + pose proof (wf_class_other _ _ _ Hc Es) as [_ [Hm _]].
      rewrite Hn in Hm. subst. rewrite Forall_forall in Hm. apply Hm. auto.
    + destruct (wf_class_obj _ _ Hc Es) as [Hm _]. subst. rewrite Hm in Hin. destruct Hin.
  - destruct (IHFindMethodWithName Hwf) as [C' [Hb Hw]].
    exists C'. split; auto.
    right. eapply base_bs_eq_trans; [|exact Hb].
    destruct (FM_find _ _ _ _ H) as [dp Ep].
    apply base_extends.
    + eapply find_class_lt; eauto.
    + eapply find_class_lt; eauto.
    + unfold parent_lookup. rewrite Hfind. auto.
Qed.


Lemma Forall2_trans_gen : forall {A B C} (R1 : A -> B -> Prop) (R2 : B -> C -> Prop) (R3 : A -> C -> Prop)
  l1 l2 l3, Forall2 R1 l1 l2 -> Forall2 R2 l2 l3 ->
  (forall a b c, R1 a b -> R2 b c -> R3 a c) -> Forall2 R3 l1 l3.
Proof.
  intros A B C R1 R2 R3 l1 l2 l3 H1. revert l3.
  induction H1; intros l3 H2 Hr; inversion H2; subst; constructor; eauto.
Qed.

Definition Rel (CT : class_table) (rq : q_r) (md' md : method_def) : Prop :=
  (qualifier_typable_context rq (sqtype (mreceiver (msignature md))) rq ->
   qualifier_typable_context rq (sqtype (mreceiver (msignature md'))) rq) /\
  Forall2 (fun P P' => (forall rv, qualifier_typable_context rv (sqtype P) rq ->
                                   qualifier_typable_context rv (sqtype P') rq)
                       /\ bs_eq CT (sctype P) (sctype P'))
    (mparams (msignature md)) (mparams (msignature md')) /\
  (forall rv, qualifier_typable_context rv (sqtype (mret (msignature md'))) rq ->
              qualifier_typable_context rv (sqtype (mret (msignature md))) rq) /\
  bs_eq CT (sctype (mret (msignature md'))) (sctype (mret (msignature md))).

Lemma Rel_refl : forall CT rq md, Rel CT rq md md.
Proof.
  intros. unfold Rel. repeat split; auto.
  - induction (mparams (msignature md)); constructor; auto. split; auto. left; auto.
  - left; auto.
Qed.

Lemma Rel_trans : forall CT rq a b c, Rel CT rq a b -> Rel CT rq b c -> Rel CT rq a c.
Proof.
  intros CT rq a b c [R1 [P1 [T1 B1]]] [R2 [P2 [T2 B2]]].
  unfold Rel. repeat split.
  - intros; apply R1; apply R2; auto.
  - eapply Forall2_trans_gen; [exact P2 | exact P1 |].
    intros x y z [Hx1 Hx2] [Hy1 Hy2]. split; eauto using bs_eq_trans.
  - intros; apply T2; apply T1; auto.
  - eapply bs_eq_trans; eauto.
Qed.

Lemma Rel_override : forall CT rq qc md' md,
  method_override_compatible CT qc (msignature md') (msignature md) ->
  vpa_mutability_runtime_bound_agree rq qc = true ->
  Rel CT rq md' md.
Proof.
  intros CT rq qc md' md [_ [_ [Hret [Hpar Hrcv]]]] Hag.
  unfold Rel. repeat split.
  - intros H. eapply qtc_sub; [exact Hrcv|]. simpl.
    apply KL; auto.
  - eapply Forall2_impl; [|exact Hpar].
    intros P P' Hs. apply qts_inv in Hs as [Hq Hb]. simpl in *. split.
    + intros rv H. eapply qtc_sub; [exact Hq|]. apply KL; auto.
    + right. exact Hb.
  - intros rv H. apply qts_inv in Hret as [Hq Hb].
    apply (proj1 (KL rv rq qc _ Hag)). eapply qtc_sub; [exact Hq|]. exact H.
  - apply qts_inv in Hret as [Hq Hb]. right. exact Hb.
Qed.

Lemma method_chain : forall CT, wf_class_table CT -> forall C S, base_subtype CT C S ->
  forall m md md', FindMethodWithName CT S m md -> FindMethodWithName CT C m md' ->
  forall rq, agreeq rq (bound CT C) -> Rel CT rq md' md.
Proof.
  intros CT Hwf C S H. induction H as [CT C Hd0 | CT C D E Hsub1 IHbase_subtype1 Hsub2 IHbase_subtype2 | CT C D Hdom_C Hdom_D Hparent]; intros m md md' Hs Hc rq Ha.
  - rewrite (FM_det _ _ _ _ Hs _ Hc). apply Rel_refl.
  - destruct (FM_exists_sub _ _ _ Hsub2 _ _ Hs) as [mdD HD].
    eapply Rel_trans.
    + eapply IHbase_subtype1; eauto.
    + eapply IHbase_subtype2; eauto. eapply agree_up; eauto.
  - assert (Hp := Hparent). unfold parent_lookup in Hp.
    destruct (find_class CT C) as [def|] eqn:E; [|discriminate].
    inversion Hc as [CT0 C0 def0 own0 m0 mdef0 Hf0 Ho0 Hg0 | CT0 C0 def0 parent0 m0 mdef0 own0 Hf0 Ho0 Hn0 Hs0 Hp0]; subst.
    + rewrite E in Hf0. inversion Hf0; subst.
      apply gget_method_in in Hg0 as [Hin Hname].
      pose proof (wf_class_other _ _ _ (wct_class _ _ _ Hwf E) Hp) as [_ [Hm _]].
      pose proof (wct_name _ _ _ Hwf E) as Hn. rewrite Hn in Hm.
      rewrite Forall_forall in Hm. pose proof (Hm _ Hin) as Hwm.
      destruct Hwm as [_ [sΓ' [rt [_ [_ [_ [_ [Hov _]]]]]]]].
      destruct Ha as [qc [Hq Hag]].
      assert (Hbd : bound CT C = Some qc) by exact Hq.
      rewrite Hname in Hov.
      eapply Rel_override; [|exact Hag].
      eapply Hov; eauto.
    + rewrite E in Hf0. inversion Hf0; subst. rewrite Hp in Hs0. inversion Hs0; subst.
      rewrite (FM_det _ _ _ _ Hs _ Hp0). apply Rel_refl.
Qed.


Lemma length_update : forall {X} n (v : X) l, length (update n v l) = length l.
Proof.
  intros X n v l. revert n. induction l; intros [|n]; simpl; auto.
Qed.

Lemma nth_update_eq : forall {X} n (v : X) l, n < length l -> nth_error (update n v l) n = Some v.
Proof.
  intros X n v l. revert n. induction l; intros [|n] H; simpl in *; auto; try lia.
  try (apply IHl; lia).
Qed.

Lemma nth_update_neq : forall {X} n m (v : X) l, n <> m -> nth_error (update n v l) m = nth_error l m.
Proof.
  intros X n m v l. revert n m. induction l; intros [|n] [|m] H; simpl in *; auto; try congruence.
Qed.

Lemma Forall2_nth : forall {A B} (P : A -> B -> Prop) l1 l2, Forall2 P l1 l2 ->
  forall i a b, nth_error l1 i = Some a -> nth_error l2 i = Some b -> P a b.
Proof.
  intros A B P l1 l2 H. induction H; intros [|i] a b Ha Hb; simpl in *; try discriminate.
  - inversion Ha; inversion Hb; subst; auto.
  - eauto.
Qed.

Lemma Forall2_nth_ex : forall {A B} (P : A -> B -> Prop) l1 l2, Forall2 P l1 l2 ->
  forall i a, nth_error l1 i = Some a -> exists b, nth_error l2 i = Some b /\ P a b.
Proof.
  intros A B P l1 l2 H. induction H; intros [|i] a Ha; simpl in *; try discriminate.
  - inversion Ha; subst; eauto.
  - eauto.
Qed.

Lemma Forall2_update : forall {A B} (P : A -> B -> Prop) l1 l2, Forall2 P l1 l2 ->
  forall f v d, nth_error l2 f = Some d -> P v d -> Forall2 P (update f v l1) l2.
Proof.
  intros A B P l1 l2 H. induction H; intros [|f] v d Hn Hp; simpl in *; try discriminate.
  - inversion Hn; subst. constructor; auto.
  - constructor; eauto.
Qed.

Lemma mapM_Forall2 : forall {A B} (f : A -> option B) l r,
  mapM f l = Some r -> Forall2 (fun a b => f a = Some b) l r.
Proof.
  intros A B f l. induction l; intros r H; simpl in H.
  - inversion H; constructor.
  - destruct (f a) eqn:E1; [|discriminate].
    destruct (mapM f l) eqn:E2; [|discriminate].
    inversion H; subst. constructor; auto.
Qed.

Lemma get_this_update : forall x v vars, x <> 0 ->
  get_this_var_mapping (update x v vars) = get_this_var_mapping vars.
Proof. intros x v [|a vars] H; destruct x; simpl; auto; congruence. Qed.

Lemma get_this_app : forall vars w, vars <> [] ->
  get_this_var_mapping (vars ++ w) = get_this_var_mapping vars.
Proof. intros [|a vars] w H; simpl; auto; congruence. Qed.

Lemma wfc_this : forall CT sΓ rΓ h, wf_r_config CT sΓ rΓ h ->
  exists ι qctx, get_this_var_mapping (vars rΓ) = Some ι /\ ι < dom h /\
    r_muttype h ι = Some qctx /\ vars_typed CT sΓ rΓ h qctx.
Proof.
  intros CT sΓ rΓ h [Hct [Hh [[Hd [[ι [Hg Hlt]] Hfa]] [Hse [Hlen Hvar]]]]].
  assert (Hob : exists o, runtime_getObj h ι = Some o).
  { unfold runtime_getObj. destruct (nth_error h ι) eqn:E; eauto.
    apply nth_error_None in E. lia. }
  destruct Hob as [o Ho].
  exists ι, (rqtype (rt_type o)). repeat split; auto.
  - unfold r_muttype. rewrite Ho. reflexivity.
  - intros i T Hi.
    assert (Hlt2 : i < length sΓ) by (apply nth_error_Some; rewrite Hi; discriminate).
    assert (Hm : r_muttype h ι = Some (rqtype (rt_type o))) by (unfold r_muttype; rewrite Ho; reflexivity).
    pose proof (Hvar ι _ Hg Hm i Hlt2 T Hi) as Hv.
    destruct (runtime_getVal rΓ i) as [[|l]|] eqn:E; try contradiction.
    + exists Null_a. split; simpl; auto.
    + exists (Iot l). split; auto.
Qed.

Lemma wfc_parts : forall CT sΓ rΓ h, wf_r_config CT sΓ rΓ h ->
  wf_class_table CT /\ wf_heap CT h /\ wf_senv CT sΓ /\ length sΓ = length (vars rΓ).
Proof.
  intros CT sΓ rΓ h [Hct [Hh [Hr [Hse [Hlen _]]]]]. auto.
Qed.

Lemma wfc_intro : forall CT sΓ rΓ h ι,
  wf_class_table CT -> wf_heap CT h -> wf_senv CT sΓ -> length sΓ = length (vars rΓ) ->
  get_this_var_mapping (vars rΓ) = Some ι -> ι < dom h ->
  (forall qctx, r_muttype h ι = Some qctx -> vars_typed CT sΓ rΓ h qctx) ->
  wf_r_config CT sΓ rΓ h.
Proof.
  intros CT sΓ rΓ h ι Hct Hh Hse Hlen Hg Hlt Hty.
  assert (Hob : exists o, runtime_getObj h ι = Some o).
  { unfold runtime_getObj. destruct (nth_error h ι) eqn:E; eauto.
    apply nth_error_None in E. lia. }
  destruct Hob as [o Ho].
  assert (Hm : r_muttype h ι = Some (rqtype (rt_type o))) by (unfold r_muttype; rewrite Ho; reflexivity).
  pose proof (Hty _ Hm) as Hvt.
  refine (conj Hct (conj Hh (conj _ (conj Hse (conj Hlen _))))).
  - refine (conj _ (conj _ _)).
    + destruct Hse as [Hs _]. lia.
    + eauto.
    + rewrite Forall_forall. intros x Hx.
      apply In_nth_error in Hx as [i Hi].
      assert (Hlt2 : i < length sΓ) by (rewrite Hlen; apply nth_error_Some; rewrite Hi; discriminate).
      apply nth_error_Some in Hlt2. destruct (nth_error sΓ i) as [T|] eqn:ET; [|congruence].
      destruct (Hvt _ _ ET) as [v [Hv Htv]].
      unfold runtime_getVal in Hv. rewrite Hi in Hv. assert (Hxv : v = x) by congruence. subst v.
      destruct x as [|l]; auto. simpl in Htv. unfold wf_r_typable in Htv.
      destruct (r_type h l) eqn:Er; [|contradiction].
      apply r_type_getObj in Er as [o' [Eo _]]. rewrite Eo. auto.
  - intros ι' qctx Hg' Hm' i Hi sqt Hs.
    rewrite Hg in Hg'. inversion Hg'; subst ι'.
    rewrite Hm in Hm'. inversion Hm'; subst qctx.
    destruct (Hvt _ _ Hs) as [v [Hv Htv]]. rewrite Hv.
    destruct v; auto.
Qed.

Lemma args_typed : forall CT sΓ rΓ h qctx zs ats vals,
  vars_typed CT sΓ rΓ h qctx ->
  static_getType_list sΓ zs = Some ats -> runtime_lookup_list rΓ zs = Some vals ->
  Forall2 (fun v A => val_typable CT h v A qctx) vals ats.
Proof.
  intros CT sΓ rΓ h qctx zs. induction zs; intros ats vals Hv Hs Hr.
  - unfold static_getType_list, runtime_lookup_list in *; simpl in *.
    inversion Hs; inversion Hr; subst; constructor.
  - unfold static_getType_list, runtime_lookup_list in *; simpl in *.
    destruct (static_getType sΓ a) eqn:E1; [|discriminate].
    destruct (mapM (fun x => static_getType sΓ x) zs) eqn:E2; [|discriminate].
    destruct (runtime_getVal rΓ a) eqn:E3; [|discriminate].
    destruct (mapM (fun x => runtime_getVal rΓ x) zs) eqn:E4; [|discriminate].
    inversion Hs; inversion Hr; subst. constructor.
    + destruct (Hv _ _ E1) as [v' [Hv' Ht]]. rewrite E3 in Hv'. inversion Hv'; subst. auto.
    + apply IHzs; auto.
Qed.

Lemma runtime_lookup_in : forall rΓ zs vals v, runtime_lookup_list rΓ zs = Some vals -> In v vals ->
  exists z, In z zs /\ runtime_getVal rΓ z = Some v.
Proof.
  intros rΓ zs. induction zs; intros vals v H Hin; unfold runtime_lookup_list in H; simpl in H.
  - inversion H; subst; destruct Hin.
  - destruct (runtime_getVal rΓ a) eqn:E1; [|discriminate].
    destruct (mapM (fun x => runtime_getVal rΓ x) zs) eqn:E2; [|discriminate].
    inversion H; subst. destruct Hin as [<-|Hin].
    + exists a; split; [left; auto | auto].
    + destruct (IHzs l v) as [z [Hz Hz2]]; auto.
      exists z; split; [right; auto | auto].
Qed.


Definition fld_ok (CT : class_table) (h : heap) (rq : q_r) (v : value) (fdef : field_def) : Prop :=
  match v with
  | Null_a => True
  | Iot loc =>
    match runtime_getObj h loc with
    | Some _ =>
      exists rqt, r_type h loc = Some rqt /\
        base_subtype CT (rctype rqt) (f_base_type (ftype fdef)) /\
        qualifier_typable_heap (rqtype rqt) (vpa_mutability_rec_fld rq (mutability (ftype fdef)))
    | None => False
    end
  end.

Lemma wf_obj_iff : forall CT h ι,
  wf_obj CT h ι <->
  match runtime_getObj h ι with
  | None => False
  | Some o =>
    wf_rtypeuse CT (rqtype (rt_type o)) (rctype (rt_type o)) /\
    exists fds, CollectFields CT (rctype (rt_type o)) fds /\
      length (fields_map o) = length fds /\
      Forall2 (fld_ok CT h (rqtype (rt_type o))) (fields_map o) fds
  end.
Proof. intros. unfold wf_obj, fld_ok. split; intro H; exact H. Qed.

Lemma fld_ok_transfer : forall CT h h' rq v fd, heap_mono h h' ->
  fld_ok CT h rq v fd -> fld_ok CT h' rq v fd.
Proof.
  intros CT h h' rq v fd Hm. unfold fld_ok. destruct v; auto.
  destruct (runtime_getObj h l) eqn:E; [|intros []].
  intros [rqt [Hr Hr2]]. pose proof (Hm _ _ Hr) as Hr'.
  apply r_type_getObj in Hr' as [o' [Eo' _]]. rewrite Eo'.
  exists rqt. auto.
Qed.

Lemma wf_obj_same : forall CT h h' ι o o', heap_mono h h' ->
  runtime_getObj h ι = Some o -> runtime_getObj h' ι = Some o' ->
  fields_map o' = fields_map o -> rt_type o' = rt_type o ->
  wf_obj CT h ι -> wf_obj CT h' ι.
Proof.
  intros CT h h' ι o o' Hm Ho Ho' Hf Ht Hw.
  rewrite wf_obj_iff in Hw. rewrite wf_obj_iff. rewrite Ho in Hw. rewrite Ho'. rewrite Hf. rewrite Ht.
  destruct Hw as [Hr [fds [Hc [Hl H2]]]]. split; auto.
  exists fds. repeat split; auto.
  eapply Forall2_impl; [|exact H2].
  intros. eapply fld_ok_transfer; eauto.
Qed.

Lemma wf_heap_obj : forall CT h l o, wf_heap CT h -> runtime_getObj h l = Some o -> wf_obj CT h l.
Proof.
  intros CT h l o Hh Ho. apply Hh. unfold runtime_getObj in Ho.
  apply nth_error_Some. rewrite Ho. discriminate.
Qed.

Lemma getObj_lt : forall h l o, runtime_getObj h l = Some o -> l < dom h.
Proof.
  unfold runtime_getObj; intros. apply nth_error_Some. rewrite H. discriminate.
Qed.

Lemma lt_getObj : forall h l, l < dom h -> exists o, runtime_getObj h l = Some o.
Proof.
  unfold runtime_getObj; intros. destruct (nth_error h l) eqn:E; eauto.
  apply nth_error_None in E. lia.
Qed.

Lemma r_type_lt : forall h l t, r_type h l = Some t -> l < dom h.
Proof.
  intros. apply r_type_getObj in H as [o [Ho _]]. eapply getObj_lt; eauto.
Qed.

(* reading a field *)
Lemma field_read : forall CT h o l f v1 Ty fDef qctx (vf : q -> q_f -> q),
  (forall ro rf qx m ctx, qualifier_typable_context ro qx ctx ->
     qualifier_typable_heap rf (vpa_mutability_rec_fld ro m) ->
     qualifier_typable_context rf (vf qx m) ctx) ->
  wf_heap CT h -> runtime_getObj h l = Some o -> getVal (fields_map o) f = Some v1 ->
  sf_def_rel CT (sctype Ty) f fDef -> val_typable CT h (Iot l) Ty qctx ->
  val_typable CT h v1
    (Build_qualified_type (vf (sqtype Ty) (mutability (ftype fDef))) (f_base_type (ftype fDef))) qctx.
Proof.
  intros CT h o l f v1 Ty fDef qctx vf HQ Hh Ho Hv Hfd Hty.
  pose proof (wf_heap_obj _ _ _ _ Hh Ho) as Hw. rewrite wf_obj_iff in Hw. rewrite Ho in Hw.
  destruct Hw as [_ [fds [Hcf [Hlen H2]]]].
  simpl in Hty. unfold wf_r_typable in Hty. rewrite (getObj_r_type _ _ _ Ho) in Hty.
  destruct Hty as [Hb Hq]. simpl in Hb, Hq.
  pose proof (fieldlookup_sub _ _ _ _ _ _ Hb Hfd Hcf) as Hg.
  pose proof (Forall2_nth _ _ _ H2 f _ _ Hv Hg) as Hok.
  unfold fld_ok in Hok. destruct v1 as [|l2]; simpl; auto.
  destruct (runtime_getObj h l2); [|contradiction].
  destruct Hok as [rqt [Hr [Hb2 Hq2]]].
  unfold wf_r_typable. rewrite Hr. simpl. split; auto. eapply HQ; eauto.
Qed.

(* field update *)
Lemma update_field_props : forall h lx o f v, runtime_getObj h lx = Some o ->
  exists o', runtime_getObj (update_field h lx f v) lx = Some o' /\
    rt_type o' = rt_type o /\ fields_map o' = update f v (fields_map o) /\
    (forall i, i <> lx -> runtime_getObj (update_field h lx f v) i = runtime_getObj h i) /\
    length (update_field h lx f v) = length h.
Proof.
  intros h lx o f v Ho. unfold update_field. rewrite Ho.
  assert (Hlt := getObj_lt _ _ _ Ho).
  exists (set_fields_map o (update f v (fields_map o))). repeat split.
  - unfold runtime_getObj. apply nth_update_eq. auto.
  - intros i Hi. unfold runtime_getObj. apply nth_update_neq. auto.
  - apply length_update.
Qed.

Lemma update_field_mono : forall h lx o f v, runtime_getObj h lx = Some o ->
  heap_mono h (update_field h lx f v) /\ heap_mono (update_field h lx f v) h.
Proof.
  intros h lx o f v Ho.
  destruct (update_field_props h lx o f v Ho) as [o' [Ho' [Ht [Hf [Hn Hl]]]]].
  split; intros i t Hi.
  - destruct (Nat.eq_dec i lx).
    + subst. apply r_type_getObj in Hi as [o2 [Eo2 <-]]. rewrite Ho in Eo2. inversion Eo2; subst.
      rewrite (getObj_r_type _ _ _ Ho'). f_equal. auto.
    + unfold r_type in *. rewrite Hn; auto.
  - destruct (Nat.eq_dec i lx).
    + subst. rewrite (getObj_r_type _ _ _ Ho') in Hi. rewrite (getObj_r_type _ _ _ Ho).
      rewrite <- Hi. f_equal. symmetry. auto.
    + unfold r_type in *. rewrite Hn in Hi; auto.
Qed.

Lemma wf_heap_update_field : forall CT h lx o f v fieldT Tx qctx Ty,
  wf_heap CT h -> runtime_getObj h lx = Some o ->
  getVal (fields_map o) f = Some v ->
  forall val_y vf0,
  getVal (fields_map o) f = Some vf0 ->
  sf_def_rel CT (sctype Tx) f fieldT ->
  val_typable CT h (Iot lx) Tx qctx ->
  forall vf : q -> q_f -> q,
  (forall ro ry qx qy m ctx, qualifier_typable_context ro qx ctx ->
     qualifier_typable_context ry qy ctx -> q_subtype qy (vf qx m) ->
     qualifier_typable_heap ry (vpa_mutability_rec_fld ro m)) ->
  val_typable CT h val_y Ty qctx ->
  qualified_type_subtype CT Ty
    (Build_qualified_type (vf (sqtype Tx) (mutability (ftype fieldT))) (f_base_type (ftype fieldT))) ->
  wf_heap CT (update_field h lx f val_y).
Proof.
  intros CT h lx o f v fieldT Tx qctx Ty Hh Ho _ val_y vf0 Hv Hfd Htx vf HQ Hty Hsub.
  destruct (update_field_props h lx o f val_y Ho) as [o' [Ho' [Ht [Hf [Hn Hl]]]]].
  destruct (update_field_mono h lx o f val_y Ho) as [Hm1 Hm2].
  intros i Hi. rewrite Hl in Hi.
  destruct (Nat.eq_dec i lx).
  - subst i. pose proof (wf_heap_obj _ _ _ _ Hh Ho) as Hw.
    rewrite wf_obj_iff in Hw. rewrite wf_obj_iff. rewrite Ho in Hw. rewrite Ho'. rewrite Ht. rewrite Hf.
    destruct Hw as [Hr [fds [Hc [Hlen H2]]]]. split; auto.
    exists fds. split; auto. split.
    + rewrite length_update. auto.
    + simpl in Htx. unfold wf_r_typable in Htx. rewrite (getObj_r_type _ _ _ Ho) in Htx.
      destruct Htx as [Hb Hq]. simpl in Hb, Hq.
      pose proof (fieldlookup_sub _ _ _ _ _ _ Hb Hfd Hc) as Hg.
      pose proof (Forall2_nth_ex _ _ _ H2 f _ Hv) as [fd' [Hfd' _]].
      assert (fd' = fieldT) by (unfold gget in Hg; congruence). subst fd'.
      apply (Forall2_update _ _ _ (Forall2_impl _ (fun a b H => fld_ok_transfer _ _ _ _ _ _ Hm1 H) H2) f val_y _ Hfd').
      unfold fld_ok. destruct val_y as [|ly]; auto.
      simpl in Hty. unfold wf_r_typable in Hty.
      destruct (r_type h ly) as [rqy|] eqn:Ery; [|contradiction].
      destruct Hty as [Hby Hqy].
      apply qts_inv in Hsub as [Hsq Hsb]. simpl in Hsq, Hsb.
      apply r_type_getObj in Ery as [oy [Eoy Hoy]].
      assert (Ery' : r_type (update_field h lx f (Iot ly)) ly = Some rqy).
      { apply Hm1. unfold r_type. rewrite Eoy. f_equal. auto. }
      pose proof (r_type_getObj _ _ _ Ery') as [oy' [Eoy' _]].
      rewrite Eoy'. exists rqy. split; [exact Ery'|]. split.
      * eapply base_trans; eauto.
      * eapply HQ; eauto.
  - assert (Hio : exists oi, runtime_getObj h i = Some oi) by (apply lt_getObj; auto).
    destruct Hio as [oi Hoi].
    eapply wf_obj_same; [exact Hm1 | exact Hoi | | reflexivity | reflexivity |].
    + rewrite Hn; auto.
    + eapply wf_heap_obj; eauto.
Qed.


Definition post (CT : class_table) (sΓ' : s_env) (rΓ rΓ' : r_env) (h h' : heap) : Prop :=
  wf_r_config CT sΓ' rΓ' h' /\ heap_mono h h' /\
  get_this_var_mapping (vars rΓ') = get_this_var_mapping (vars rΓ).

Lemma wfc_heap_change : forall CT sΓ rΓ h h',
  wf_r_config CT sΓ rΓ h -> heap_mono h h' -> wf_heap CT h' -> wf_r_config CT sΓ rΓ h'.
Proof.
  intros CT sΓ rΓ h h' Hw Hm Hh'.
  destruct (wfc_this _ _ _ _ Hw) as [ι [qctx [Hg [Hlt [Hmu Hvt]]]]].
  destruct (wfc_parts _ _ _ _ Hw) as [Hct [_ [Hse Hlen]]].
  assert (Hlt' : ι < dom h').
  { apply r_muttype_r_type in Hmu as [t [Ht _]]. eapply r_type_lt. apply Hm. exact Ht. }
  eapply wfc_intro; eauto.
  intros qctx' Hmu'.
  assert (Hmu2 := r_muttype_mono _ _ _ _ Hm Hmu). rewrite Hmu2 in Hmu'. inversion Hmu'; subst.
  intros i T Hi. destruct (Hvt _ _ Hi) as [v [Hv Ht]]. exists v. split; auto.
  eapply val_typable_mono; eauto.
Qed.

Lemma wfc_update_var : forall CT sΓ rΓ h x Tx v,
  wf_r_config CT sΓ rΓ h -> x <> 0 -> nth_error sΓ x = Some Tx ->
  (forall ι qctx, get_this_var_mapping (vars rΓ) = Some ι -> r_muttype h ι = Some qctx ->
     val_typable CT h v Tx qctx) ->
  wf_r_config CT sΓ (set_vars rΓ (update x v (vars rΓ))) h.
Proof.
  intros CT sΓ rΓ h x Tx v Hw Hx Hs Hv.
  destruct (wfc_this _ _ _ _ Hw) as [ι [qctx [Hg [Hlt [Hmu Hvt]]]]].
  destruct (wfc_parts _ _ _ _ Hw) as [Hct [Hh [Hse Hlen]]].
  assert (Hxl : x < length sΓ) by (apply nth_error_Some; rewrite Hs; discriminate).
  eapply wfc_intro; eauto.
  - simpl. rewrite length_update. auto.
  - simpl. rewrite get_this_update; auto.
  - intros qctx' Hmu'. rewrite Hmu in Hmu'. inversion Hmu'; subst.
    intros i T Hi. unfold runtime_getVal. simpl.
    destruct (Nat.eq_dec i x).
    + subst i. rewrite Hs in Hi. inversion Hi; subst.
      exists v. split; [|eapply Hv; eauto].
      apply nth_update_eq. lia.
    + assert (Hne : x <> i) by (intro Hc; apply n; symmetry; exact Hc).
      rewrite (nth_update_neq x i v (vars rΓ) Hne). apply Hvt; auto.
Qed.

Lemma qts_dom : forall CT t1 t2, qualified_type_subtype CT t1 t2 ->
  sctype t1 < dom CT /\ sctype t2 < dom CT.
Proof.
  intros CT t1 t2 H. induction H; auto. tauto.
Qed.

Lemma wfc_get_this0 : forall CT sΓ rΓ h l1, wf_r_config CT sΓ rΓ h ->
  runtime_getVal rΓ 0 = Some (Iot l1) ->
  get_this_var_mapping (vars rΓ) = Some l1.
Proof.
  intros CT sΓ rΓ h l1 _ H. unfold runtime_getVal in H.
  destruct (vars rΓ); simpl in *; [discriminate|]. inversion H; auto.
Qed.

(* ---------- expressions ---------- *)
Lemma expr_typed : forall CT sΓ mt rΓ h e Te v,
  wf_r_config CT sΓ rΓ h -> expr_has_type CT sΓ mt e Te ->
  eval_expr CT rΓ h e v OK rΓ h ->
  forall ι qctx, get_this_var_mapping (vars rΓ) = Some ι -> r_muttype h ι = Some qctx ->
    val_typable CT h v Te qctx.
Proof.
  intros CT sΓ mt rΓ h e Te v Hw Ht He ι qctx Hg Hmu.
  destruct (wfc_this _ _ _ _ Hw) as [ι0 [qctx0 [Hg0 [Hlt [Hmu0 Hvt]]]]].
  rewrite Hg in Hg0. inversion Hg0; subst. rewrite Hmu in Hmu0. inversion Hmu0; subst.
  destruct (wfc_parts _ _ _ _ Hw) as [Hct [Hh [Hse Hlen]]].
  inversion He; subst.
  - inversion Ht; subst. simpl. auto.
  - inversion Ht; subst.
    destruct (Hvt _ _ Hget) as [v' [Hv' Htv]]. unfold static_getType in Hget.
    rewrite Hval in Hv'. inversion Hv'; subst. auto.
  - inversion Ht; subst.
    + destruct (Hvt _ _ Hget_x) as [v' [Hv' Htv]].
      rewrite Hval in Hv'. inversion Hv'; subst.
      eapply field_read; eauto. exact QF2_abs.
    + destruct (Hvt _ _ Hget_x) as [v' [Hv' Htv]].
      rewrite Hval in Hv'. inversion Hv'; subst.
      eapply field_read; eauto. exact QF2_ro.
Qed.

Lemma stmt_typing_wf : forall CT sΓ mt s sΓ', stmt_typing CT sΓ mt s sΓ' ->
  wf_senv CT sΓ /\ wf_senv CT sΓ'.
Proof.
  intros CT sΓ mt s sΓ' H. induction H; try (split; auto; fail).
  - split; auto. subst. destruct Hwf as [Hd Hf]. split.
    + rewrite length_app. lia.
    + apply Forall_app. split; auto.
  - tauto.
Qed.

(* ---------- skip / local / assign ---------- *)
Lemma post_local : forall CT sΓ rΓ h T,
  wf_r_config CT sΓ rΓ h -> wf_stypeuse CT (sqtype T) (sctype T) ->
  post CT (sΓ ++ [T]) rΓ (set_vars rΓ (vars rΓ ++ [Null_a])) h h.
Proof.
  intros CT sΓ rΓ h T Hw HT.
  destruct (wfc_this _ _ _ _ Hw) as [ι [qctx [Hg [Hlt [Hmu Hvt]]]]].
  destruct (wfc_parts _ _ _ _ Hw) as [Hct [Hh [Hse Hlen]]].
  assert (Hne : vars rΓ <> []) by (intro E; rewrite E in Hg; discriminate).
  assert (Hg2 : get_this_var_mapping (vars (set_vars rΓ (vars rΓ ++ [Null_a]))) = Some ι).
  { simpl. rewrite get_this_app; auto. }
  split; [|split; [apply heap_mono_refl|]].
  - refine (wfc_intro CT _ _ h ι Hct Hh _ _ Hg2 Hlt _).
    + destruct Hse as [Hd Hf]. split.
      * rewrite length_app. lia.
      * apply Forall_app. split; auto.
    + simpl. rewrite !length_app. simpl. lia.
    + intros qctx' Hmu'. rewrite Hmu in Hmu'. inversion Hmu'; subst.
      intros i T' Hi. unfold runtime_getVal. simpl.
      destruct (Nat.lt_ge_cases i (length sΓ)) as [Hl|Hl].
      * pose proof (nth_error_app1 sΓ [T] Hl) as E1. rewrite E1 in Hi.
        pose proof (nth_error_app1 (vars rΓ) [Null_a] (n:=i) ltac:(lia)) as E2. rewrite E2.
        apply Hvt; auto.
      * pose proof (nth_error_app2 sΓ [T] Hl) as E1. rewrite E1 in Hi.
        destruct (i - length sΓ) eqn:E; simpl in Hi; [|destruct n; discriminate].
        inversion Hi; subst.
        exists Null_a. split; simpl; auto.
        pose proof (nth_error_app2 (vars rΓ) [Null_a] (n:=i) ltac:(lia)) as E2. rewrite E2.
        replace (i - length (vars rΓ)) with 0 by lia. reflexivity.
  - simpl. rewrite get_this_app; auto.
Qed.


Lemma post_varass : forall CT sΓ mt rΓ h x e v2 Te Tx,
  wf_r_config CT sΓ rΓ h -> expr_has_type CT sΓ mt e Te -> x <> 0 ->
  static_getType sΓ x = Some Tx -> qualified_type_subtype CT Te Tx ->
  eval_expr CT rΓ h e v2 OK rΓ h ->
  post CT sΓ rΓ (set_vars rΓ (update x v2 (vars rΓ))) h h.
Proof.
  intros CT sΓ mt rΓ h x e v2 Te Tx Hw Ht Hx Hs Hsub He.
  split; [|split; [apply heap_mono_refl|]].
  - eapply wfc_update_var; eauto.
    intros ι qctx Hg Hmu. eapply val_typable_sub; eauto.
    eapply expr_typed; eauto.
  - simpl. apply get_this_update; auto.
Qed.

Lemma fldwrite_inv : forall CT sΓ mt x f y sΓ', stmt_typing CT sΓ mt (SFldWrite x f y) sΓ' ->
  sΓ' = sΓ /\ exists Tx Ty fieldT asg (vf : q -> q_f -> q) (va : q -> Syntax.a -> Syntax.a),
    static_getType sΓ x = Some Tx /\ static_getType sΓ y = Some Ty /\
    sf_def_rel CT (sctype Tx) f fieldT /\ sf_assignability_rel CT (sctype Tx) f asg /\
    qualified_type_subtype CT Ty
      (Build_qualified_type (vf (sqtype Tx) (mutability (ftype fieldT))) (f_base_type (ftype fieldT))) /\
    va (sqtype Tx) asg = Assignable /\
    (forall ro ry qx qy m ctx, qualifier_typable_context ro qx ctx ->
       qualifier_typable_context ry qy ctx -> q_subtype qy (vf qx m) ->
       qualifier_typable_heap ry (vpa_mutability_rec_fld ro m)) /\
    (forall ro qx ctx a0, qualifier_typable_context ro qx ctx -> va qx a0 = Assignable ->
       runtime_vpa_assignability ro a0 = Assignable).
Proof.
  intros CT sΓ mt x f y sΓ' H. inversion H; subst; split; auto.
  - eexists Tx, Ty, fieldT, _, vpa_mutability_stype_fld_abstract_state, vpa_assignability.
    repeat split; eauto. exact QF1_abs. exact QA_abs.
  - eexists Tx, Ty, fieldT, _, vpa_mutability_stype_fld_abstract_state, vpa_assignability_cs_ts.
    repeat split; eauto. exact QF1_abs. exact QA_cs.
  - eexists Tx, Ty, fieldT, _, vpa_mutability_stype_fld_readonly_state, vpa_assignability.
    repeat split; eauto. exact QF1_ro. exact QA_abs.
  - eexists Tx, Ty, fieldT, _, vpa_mutability_stype_fld_readonly_state, vpa_assignability_cs_ts.
    repeat split; eauto. exact QF1_ro. exact QA_cs.
Qed.

Lemma fieldlookup_agree : forall CT C D f fd fd', base_subtype CT C D ->
  FieldLookup CT D f fd -> FieldLookup CT C f fd' -> fd' = fd.
Proof.
  intros CT C D f fd fd' Hb Hf Hf'. destruct Hf' as [CT0 C0 fs f0 fd0 Hcf Hget].
  pose proof (fieldlookup_sub _ _ _ _ _ _ Hb Hf Hcf) as H. unfold gget in *. congruence.
Qed.

Lemma fldwrite_assignable : forall CT sΓ mt rΓ h x f y sΓ' lx o a',
  wf_r_config CT sΓ rΓ h -> stmt_typing CT sΓ mt (SFldWrite x f y) sΓ' ->
  runtime_getVal rΓ x = Some (Iot lx) -> runtime_getObj h lx = Some o ->
  sf_assignability_rel CT (rctype (rt_type o)) f a' ->
  runtime_vpa_assignability (rqtype (rt_type o)) a' = Assignable.
Proof.
  intros CT sΓ mt rΓ h x f y sΓ' lx o a' Hw Ht Hx Ho Ha'.
  destruct (fldwrite_inv _ _ _ _ _ _ _ Ht) as [_ [Tx [Ty [fieldT [asg [vf [va [Hgx [Hgy [Hfd [Har [Hsub [Hva [HQ HA]]]]]]]]]]]]]].
  destruct (wfc_this _ _ _ _ Hw) as [ι [qctx [Hg [Hlt [Hmu Hvt]]]]].
  destruct (Hvt _ _ Hgx) as [v [Hv Htv]]. rewrite Hx in Hv. inversion Hv; subst.
  simpl in Htv. unfold wf_r_typable in Htv. rewrite (getObj_r_type _ _ _ Ho) in Htv.
  destruct Htv as [Hb Hq]. simpl in Hb, Hq.
  destruct Har as [fd [Hfl Hasg]]. destruct Ha' as [fd' [Hfl' Hasg']].
  pose proof (fieldlookup_agree _ _ _ _ _ _ Hb Hfl Hfl') as E. subst fd'.
  rewrite <- Hasg' in *. rewrite Hasg.
  eapply HA; eauto.
Qed.

Lemma post_fldwrite : forall CT sΓ mt rΓ h x f y sΓ' lx o vf0 val_y,
  wf_r_config CT sΓ rΓ h -> stmt_typing CT sΓ mt (SFldWrite x f y) sΓ' ->
  runtime_getVal rΓ x = Some (Iot lx) -> runtime_getObj h lx = Some o ->
  getVal (fields_map o) f = Some vf0 -> runtime_getVal rΓ y = Some val_y ->
  sΓ' = sΓ /\ post CT sΓ rΓ rΓ h (update_field h lx f val_y).
Proof.
  intros CT sΓ mt rΓ h x f y sΓ' lx o vf0 val_y Hw Ht Hx Ho Hf Hy.
  destruct (fldwrite_inv _ _ _ _ _ _ _ Ht) as [Hs [Tx [Ty [fieldT [asg [vf [va [Hgx [Hgy [Hfd [Har [Hsub [Hva [HQ HA]]]]]]]]]]]]]].
  split; auto. subst sΓ'.
  destruct (wfc_this _ _ _ _ Hw) as [ι [qctx [Hg [Hlt [Hmu Hvt]]]]].
  destruct (wfc_parts _ _ _ _ Hw) as [Hct [Hh [Hse Hlen]]].
  destruct (Hvt _ _ Hgx) as [v [Hv Htv]]. rewrite Hx in Hv. inversion Hv; subst.
  destruct (Hvt _ _ Hgy) as [vy [Hvy Hty]]. rewrite Hy in Hvy. assert (Ey : vy = val_y) by congruence. subst vy.
  destruct (update_field_mono h lx o f val_y Ho) as [Hm1 Hm2].
  assert (Hh' : wf_heap CT (update_field h lx f val_y)).
  { eapply wf_heap_update_field; eauto. }
  split; [|split; auto].
  - eapply wfc_heap_change; eauto.
Qed.


Lemma QAgree : forall qthisr qc cq,
  vpa_mutability_bound (qc2q qc) cq = qc2q qc ->
  vpa_mutability_runtime_bound_agree (vpa_mutability_object_creation qthisr qc) cq = true.
Proof. intros qthisr qc cq; qbrute. Qed.

Lemma QNewRes : forall qthisr qc qx,
  q_subtype (qc2q qc) qx ->
  qualifier_typable_context (vpa_mutability_object_creation qthisr qc) qx qthisr.
Proof. intros qthisr qc qx; qbrute. Qed.

Lemma new_ctor_facts : forall CT C consig, wf_class_table CT -> C < dom CT ->
  constructor_sig_lookup CT C = Some consig ->
  bound CT C = Some (cqualifier consig) /\
  exists fds, CollectFields CT C fds /\ length (cparams consig) = length fds /\
    Forall2 (fun P fd => qualified_type_subtype CT
        (vpa_mutability_constructor_param (cqualifier consig) P)
        {| sqtype := vpa_mutability_constructor_fld (cqualifier consig) (mutability (ftype fd));
           sctype := f_base_type (ftype fd) |}) (cparams consig) fds.
Proof.
  intros CT C consig Hwf Hlt Hl.
  destruct (find_class_some _ _ Hlt) as [d Ed].
  unfold constructor_sig_lookup, constructor_def_lookup in Hl. rewrite Ed in Hl.
  inversion Hl; subst consig. clear Hl.
  pose proof (wct_class _ _ _ Hwf Ed) as Hc. pose proof (wct_name _ _ _ Hwf Ed) as Hn.
  destruct (super (signature d)) as [p|] eqn:Es.
  - pose proof (wf_class_other _ _ _ Hc Es) as [Hctor _]. rewrite Hn in Hctor.
    destruct Hctor as [Hb [_ [fds [Hcf [Hlen H2]]]]].
    split; auto. exists fds. auto.
  - pose proof (wf_class_obj _ _ Hc Es) as [_ Hco]. rewrite Hn in Hco.
    destruct Hco as [_ [_ [Hb [Hcp Hcf]]]].
    simpl in *. split; [symmetry; exact Hb|].
    exists []. split; [exact Hcf|]. rewrite Hcp. split; [reflexivity|constructor].
Qed.

Lemma Forall2_map_right' : forall {A B C} (R : A -> C -> Prop) (g : B -> C) l1 l2,
  Forall2 R l1 (map g l2) -> Forall2 (fun a b => R a (g b)) l1 l2.
Proof.
  intros A B C R g l1 l2. revert l1. induction l2; intros l1 H; simpl in H.
  - inversion H; subst; constructor.
  - inversion H; subst; constructor; auto.
Qed.

Lemma ctor_arg_ok : forall CT h h' v A P fd qthisr qc cq,
  heap_mono h h' -> val_typable CT h v A qthisr ->
  qualified_type_subtype CT A (vpa_mutability_constructor_param qc P) ->
  qualified_type_subtype CT (vpa_mutability_constructor_param cq P)
    {| sqtype := vpa_mutability_constructor_fld cq (mutability (ftype fd));
       sctype := f_base_type (ftype fd) |} ->
  vpa_mutability_bound (qc2q qc) cq = qc2q qc ->
  fld_ok CT h' (vpa_mutability_object_creation qthisr qc) v fd.
Proof.
  intros CT h h' v A P fd qthisr qc cq Hm Hv H1 H2 H3.
  destruct v as [|l]; simpl; auto.
  simpl in Hv. unfold wf_r_typable in Hv.
  destruct (r_type h l) as [rqt|] eqn:Er; [|contradiction].
  destruct Hv as [Hb Hq].
  apply qts_inv in H1 as [H1q H1b]. apply qts_inv in H2 as [H2q H2b]. simpl in *.
  pose proof (Hm _ _ Er) as Er'. apply r_type_getObj in Er' as [o' [Eo' _]].
  rewrite Eo'. exists rqt. split; [apply Hm; exact Er|]. split.
  - eapply base_trans; [exact Hb|]. eapply base_trans; eauto.
  - eapply QNew; eauto.
Qed.

Lemma heap_mono_app : forall h o, heap_mono h (h ++ [o]).
Proof.
  intros h o ι t H. unfold r_type, runtime_getObj in *.
  destruct (nth_error h ι) eqn:E; [|discriminate].
  assert (Hl : ι < length h) by (apply nth_error_Some; rewrite E; discriminate).
  rewrite (nth_error_app1 h [o] Hl). rewrite E. exact H.
Qed.

Lemma getObj_app_old : forall h o i, i < dom h -> runtime_getObj (h ++ [o]) i = runtime_getObj h i.
Proof. intros h o i H. unfold runtime_getObj. exact (nth_error_app1 h [o] H). Qed.

Lemma getObj_app_new : forall h o, runtime_getObj (h ++ [o]) (dom h) = Some o.
Proof.
  intros h o. unfold runtime_getObj.
  pose proof (nth_error_app2 h [o] (n:=length h) ltac:(lia)) as E. rewrite E.
  replace (length h - length h) with 0 by lia. reflexivity.
Qed.

Lemma post_new : forall CT sΓ mt rΓ h x qc c ys l1 qthisr vals o qadapted rΓ' h' sΓ',
  wf_r_config CT sΓ rΓ h -> stmt_typing CT sΓ mt (SNew x qc c ys) sΓ' ->
  runtime_getVal rΓ 0 = Some (Iot l1) -> runtime_lookup_list rΓ ys = Some vals ->
  r_muttype h l1 = Some qthisr -> vpa_mutability_object_creation qthisr qc = qadapted ->
  o = mkObj (mkruntime_type qadapted c) vals -> h' = h ++ [o] ->
  rΓ' = set_vars rΓ (update x (Iot (dom h)) (vars rΓ)) ->
  sΓ' = sΓ /\ post CT sΓ rΓ rΓ' h h'.
Proof.
  intros CT sΓ mt rΓ h x qc c ys l1 qthisr vals o qadapted rΓ' h' sΓ' Hw Ht Hthis Hargs Hmut Hadapt Hobj Hheap Henv.
  inversion Ht; subst. split; [reflexivity|].
  pose proof (wfc_get_this0 _ _ _ _ _ Hw Hthis) as Hg.
  destruct (wfc_this _ _ _ _ Hw) as [ι [qctx [Hg0 [Hlt [Hmu Hvt]]]]].
  rewrite Hg in Hg0. inversion Hg0; subst ι. rewrite Hmut in Hmu. inversion Hmu; subst qctx.
  destruct (wfc_parts _ _ _ _ Hw) as [Hct [Hh [Hse Hlen]]].
  pose proof (args_typed _ _ _ _ _ _ _ _ Hvt Hget_args Hargs) as Hat.
  pose proof (qts_dom _ _ _ Hresult_sub) as [HC _]. simpl in HC.
  destruct (new_ctor_facts _ _ _ Hct HC Hconsig) as [Hbd [fds [Hcf [Hlenp Hctor]]]].
  pose proof (Forall2_map_right' _ _ _ _ Harg_sub) as Harg2.
  assert (Hmono : heap_mono h (h ++ [mkObj (mkruntime_type (vpa_mutability_object_creation qthisr qc) c) vals])) by apply heap_mono_app.
  set (o := mkObj (mkruntime_type (vpa_mutability_object_creation qthisr qc) c) vals) in *.
  assert (Hlenv : length vals = length fds).
  { pose proof (Forall2_length Hat) as E1. pose proof (Forall2_length Harg2) as E2. lia. }
  assert (Hfo : Forall2 (fld_ok CT (h ++ [o]) (vpa_mutability_object_creation qthisr qc)) vals fds).
  { pose proof (Forall2_trans_gen _ _ (fun v P => exists A, val_typable CT h v A qthisr /\
        qualified_type_subtype CT A (vpa_mutability_constructor_param qc P)) _ _ _ Hat Harg2
      (fun v A P H1 H2 => ex_intro _ A (conj H1 H2))) as H12.
    pose proof (Forall2_trans_gen _ _ (fun v fd => fld_ok CT (h ++ [o]) (vpa_mutability_object_creation qthisr qc) v fd) _ _ _ H12 Hctor) as H3.
    apply H3. intros v P fd [A [HA1 HA2]] HP.
    eapply ctor_arg_ok; eauto. }
  assert (Hobj_wf : wf_obj CT (h ++ [o]) (dom h)).
  { rewrite wf_obj_iff. rewrite getObj_app_new. simpl. split.
    - unfold wf_rtypeuse. rewrite Hbd. simpl. split; [exact HC | apply QAgree; exact Hqc].
    - exists fds. split; [exact Hcf | split; [exact Hlenv | exact Hfo]]. }
  assert (Hh' : wf_heap CT (h ++ [o])).
  { intros i Hi. rewrite length_app in Hi. simpl in Hi.
    destruct (Nat.eq_dec i (dom h)) as [->|Hne]; [exact Hobj_wf|].
    assert (Hi2 : i < dom h) by lia.
    destruct (lt_getObj _ _ Hi2) as [oi Hoi].
    eapply wf_obj_same; [exact Hmono | exact Hoi | rewrite (getObj_app_old h o i Hi2); exact Hoi | reflexivity | reflexivity |].
    eapply wf_heap_obj; eauto. }
  assert (Hw' : wf_r_config CT sΓ' rΓ (h ++ [o])) by (eapply wfc_heap_change; eauto).
  split; [|split; [exact Hmono|]].
  - eapply wfc_update_var; [exact Hw' | exact Hnot_rcv | exact Hget_x |].
    intros ι' qctx' Hg' Hmu'. rewrite Hg in Hg'. inversion Hg'; subst ι'.
    pose proof (r_muttype_mono _ _ _ _ Hmono Hmut) as Hmu2. rewrite Hmu2 in Hmu'. inversion Hmu'; subst qctx'.
    apply qts_inv in Hresult_sub as [Hq Hb]. simpl in Hq, Hb.
    simpl. unfold wf_r_typable.
    rewrite (getObj_r_type _ _ _ (getObj_app_new h o)). simpl. split; [exact Hb|].
    apply QNewRes; exact Hq.
  - simpl. apply get_this_update; auto.
Qed.


Definition vq_ok (vq : q -> q -> q) : Prop :=
  (forall rv rq ctx qy qt, qualifier_typable_context rq qy ctx -> qualifier_typable_context rv qt rq ->
     qualifier_typable_context rv (vq qy qt) ctx) /\
  (forall rv rq ctx qy qa qp, qualifier_typable_context rq qy ctx -> qualifier_typable_context rv qa ctx ->
     q_subtype qa (vq qy qp) -> qualifier_typable_context rv qp rq) /\
  (forall rq ctx qy qr, qualifier_typable_context rq qy ctx ->
     (q_subtype qy (vq qy qr) \/ (qy = RO /\ qr = RDM)) -> qualifier_typable_context rq qr rq).

Definition call_static (CT : class_table) (sΓ : s_env) (x : var) (m : method_name) (y : var)
  (args : list var) (vq : q -> q -> q) (Tx Ty : qualified_type) (argtypes : list qualified_type)
  (mdef : method_def) : Prop :=
  x <> 0 /\ static_getType sΓ x = Some Tx /\ static_getType sΓ y = Some Ty /\
  static_getType_list sΓ args = Some argtypes /\
  FindMethodWithName CT (sctype Ty) m mdef /\
  qualified_type_subtype CT
    (Build_qualified_type (vq (sqtype Ty) (sqtype (mret (msignature mdef)))) (sctype (mret (msignature mdef)))) Tx /\
  (qualified_type_subtype CT Ty
     (Build_qualified_type (vq (sqtype Ty) (sqtype (mreceiver (msignature mdef)))) (sctype (mreceiver (msignature mdef))))
   \/ (sqtype Ty = RO /\ sqtype (mreceiver (msignature mdef)) = RDM /\
       base_subtype CT (sctype Ty) (sctype (mreceiver (msignature mdef))))) /\
  Forall2 (fun arg T => qualified_type_subtype CT arg
             (Build_qualified_type (vq (sqtype Ty) (sqtype T)) (sctype T)))
          argtypes (mparams (msignature mdef)).

Lemma call_inv : forall CT sΓ mt x m y args sΓ',
  stmt_typing CT sΓ mt (SCall x m y args) sΓ' ->
  sΓ' = sΓ /\ exists vq Tx Ty argtypes mdef, vq_ok vq /\ call_static CT sΓ x m y args vq Tx Ty argtypes mdef.
Proof.
  intros CT sΓ mt x m y args sΓ' H. inversion H; subst; split; auto.
  - exists vpa_mutability_qq_abstract_state, Tx, Ty, argtypes, mdef. split.
    + split; [exact QRet_abs | split; [exact QArg_abs | exact QRecv_abs]].
    + unfold call_static. repeat split; try assumption.
  - exists vpa_mutability_qq_readonly_state, Tx, Ty, argtypes, mdef. split.
    + split; [exact QRet_ro | split; [exact QArg_ro | exact QRecv_ro]].
    + unfold call_static. repeat split; try assumption.
Qed.

Lemma bs_eq_base : forall CT a b, bs_eq CT a b -> a < dom CT -> base_subtype CT a b.
Proof. unfold bs_eq; intros CT a b [->|H] Hl; auto. constructor; auto. Qed.

Lemma Forall2_nth_ex2 : forall {A B} (P : A -> B -> Prop) l1 l2, Forall2 P l1 l2 ->
  forall i b, nth_error l2 i = Some b -> exists a, nth_error l1 i = Some a /\ P a b.
Proof.
  intros A B P l1 l2 H. induction H; intros [|i] b Hb; simpl in *; try discriminate.
  - inversion Hb; subst; eauto.
  - eauto.
Qed.

Lemma call_frame : forall CT sΓ rΓ h x m y zs vq Tx Ty argtypes mdef ly cy mdef' vals,
  wf_r_config CT sΓ rΓ h -> vq_ok vq -> call_static CT sΓ x m y zs vq Tx Ty argtypes mdef ->
  runtime_getVal rΓ y = Some (Iot ly) -> r_basetype h ly = Some cy ->
  FindMethodWithName CT cy m mdef' -> runtime_lookup_list rΓ zs = Some vals ->
  exists rq sΓm' rt,
    r_muttype h ly = Some rq /\
    wf_r_config CT (mreceiver (msignature mdef') :: mparams (msignature mdef'))
      (mkr_env (Iot ly :: vals)) h /\
    stmt_typing CT (mreceiver (msignature mdef') :: mparams (msignature mdef'))
      (mscope (msignature mdef')) (mbody_stmt (mbody mdef')) sΓm' /\
    mreturn (mbody mdef') < dom sΓm' /\ nth_error sΓm' (mreturn (mbody mdef')) = Some rt /\
    qualified_type_subtype CT rt (mret (msignature mdef')) /\
    (forall h' retval rt', heap_mono h h' -> val_typable CT h' retval rt' rq ->
       qualified_type_subtype CT rt' (mret (msignature mdef')) ->
       forall ι qctx, get_this_var_mapping (vars rΓ) = Some ι -> r_muttype h ι = Some qctx ->
         val_typable CT h' retval Tx qctx).
Proof.
  intros CT sΓ rΓ h x m y zs vq Tx Ty argtypes mdef ly cy mdef' vals Hw Hvq Hcs Hy Hbase Hfm Hlk.
  destruct Hvq as [HRet [HArg HRecv]].
  destruct Hcs as [Hx0 [Hgx [Hgy [Hgargs [Hfmst [Hretsub [Hrcvsub Hargsub]]]]]]].
  destruct (wfc_this _ _ _ _ Hw) as [ι [qctx [Hg [Hlt [Hmu Hvt]]]]].
  destruct (wfc_parts _ _ _ _ Hw) as [Hct [Hh [Hse Hlen]]].
  destruct (Hvt _ _ Hgy) as [vy [Hvy Hty]]. rewrite Hy in Hvy.
  assert (Evy : vy = Iot ly) by congruence. subst vy.
  simpl in Hty. unfold wf_r_typable in Hty.
  destruct (r_type h ly) as [rqt|] eqn:Ert; [|contradiction].
  destruct Hty as [Hbs Hqy].
  pose proof Ert as Ert0.
  apply r_type_getObj in Ert0 as [oly [Eoly Holy]].
  unfold r_basetype in Hbase. rewrite Eoly in Hbase. inversion Hbase as [Hcy]. rewrite Holy in Hcy. simpl in Hcy.
  subst cy.
  assert (Hmuly : r_muttype h ly = Some (rqtype rqt)).
  { unfold r_muttype. rewrite Eoly. rewrite Holy. reflexivity. }
  pose proof (wf_heap_obj _ _ _ _ Hh Eoly) as Hwo. rewrite wf_obj_iff in Hwo. rewrite Eoly in Hwo.
  destruct Hwo as [Hrtu _]. rewrite Holy in Hrtu. unfold wf_rtypeuse in Hrtu.
  destruct (bound CT (rctype rqt)) as [qb|] eqn:Eb; [|contradiction].
  destruct Hrtu as [Hcylt Hag].
  assert (Hagq : agreeq (rqtype rqt) (bound CT (rctype rqt))) by (rewrite Eb; exists qb; auto).
  pose proof (method_chain _ Hct _ _ Hbs _ _ _ Hfmst Hfm _ Hagq) as Hrel.
  destruct Hrel as [Rrec [Rpar [Rret Rretb]]].
  destruct (fm_wf _ Hct _ _ _ Hfm) as [C' [HbC' Hwm]].
  destruct Hwm as [_ [sΓm' [rt [Hty [Hlt2 [Hnth [Hsubrt [_ [Hrc _]]]]]]]]].
  (* receiver *)
  assert (Hrecv : qualifier_typable_context (rqtype rqt) (sqtype (mreceiver (msignature mdef'))) (rqtype rqt)).
  { apply Rrec. eapply HRecv; [exact Hqy|].
    destruct Hrcvsub as [Hs|[H1 [H2 H3]]]; [left; apply qts_inv in Hs as [Hs _]; exact Hs | right; auto]. }
  (* args *)
  pose proof (args_typed _ _ _ _ _ _ _ _ Hvt Hgargs Hlk) as Hat.
  assert (Hvp : Forall2 (fun v P' => val_typable CT h v P' (rqtype rqt)) vals (mparams (msignature mdef'))).
  { pose proof (Forall2_trans_gen _ _ (fun v P => exists A, val_typable CT h v A qctx /\
        qualified_type_subtype CT A (Build_qualified_type (vq (sqtype Ty) (sqtype P)) (sctype P))) _ _ _ Hat Hargsub
      (fun v A P H1 H2 => ex_intro _ A (conj H1 H2))) as H12.
    pose proof (Forall2_trans_gen _ _ (fun v P' => val_typable CT h v P' (rqtype rqt)) _ _ _ H12 Rpar) as H3.
    apply H3. intros v P P' [A [HA1 HA2]] [HP1 HP2].
    destruct v as [|l]; simpl; auto.
    simpl in HA1. unfold wf_r_typable in HA1 |- *.
    destruct (r_type h l) as [rqt2|] eqn:Ert2; [|contradiction].
    destruct HA1 as [HAb HAq].
    apply qts_inv in HA2 as [HA2q HA2b]. simpl in HA2q, HA2b.
    split.
    - eapply base_bs_eq_trans; [|exact HP2]. eapply base_trans; [exact HAb | exact HA2b].
    - apply HP1. eapply HArg; [exact Hqy | exact HAq | exact HA2q]. }
  pose proof (Forall2_length Hvp) as Hvl.
  assert (Hse' : wf_senv CT (mreceiver (msignature mdef') :: mparams (msignature mdef'))) by (exact (proj1 (stmt_typing_wf _ _ _ _ _ Hty))).
  assert (Hframe : wf_r_config CT (mreceiver (msignature mdef') :: mparams (msignature mdef'))
                     (mkr_env (Iot ly :: vals)) h).
  { refine (wfc_intro CT _ _ h ly Hct Hh Hse' _ _ _ _).
    - simpl. f_equal. lia.
    - reflexivity.
    - eapply r_type_lt; exact Ert.
    - intros qctx' Hmu'. rewrite Hmuly in Hmu'. inversion Hmu'; subst qctx'.
      intros i T Hi. destruct i as [|j]; simpl in Hi.
      + inversion Hi; subst T. exists (Iot ly). split; [reflexivity|].
        simpl. unfold wf_r_typable. rewrite Ert. simpl. split; [|exact Hrecv].
        rewrite Hrc. eapply bs_eq_base; eauto.
      + destruct (Forall2_nth_ex2 _ _ _ Hvp _ _ Hi) as [v [Hv Htv]].
        exists v. split; [exact Hv | exact Htv]. }
  exists (rqtype rqt), sΓm', rt.
  refine (conj Hmuly (conj Hframe (conj Hty (conj Hlt2 (conj Hnth (conj Hsubrt _)))))).
  intros h' retval rt' Hm Hrt Hsub' ι' qctx' Hg' Hmu'.
  rewrite Hg in Hg'. inversion Hg'; subst ι'. rewrite Hmu in Hmu'. inversion Hmu'; subst qctx'.
  pose proof (val_typable_sub _ _ _ _ _ _ Hsub' Hrt) as Hrt2.
  eapply val_typable_sub; [exact Hretsub|].
  destruct retval as [|l]; simpl; auto.
  simpl in Hrt2. unfold wf_r_typable in Hrt2 |- *.
  destruct (r_type h' l) as [rqt3|] eqn:Er3; [|contradiction].
  destruct Hrt2 as [Hb3 Hq3]. simpl.
  split.
  - eapply base_bs_eq_trans; [exact Hb3 | exact Rretb].
  - eapply HRet; [exact Hqy | apply Rret; exact Hq3].
Qed.


Lemma post_trans : forall CT sΓ1 sΓ2 rΓ1 rΓ2 rΓ3 h1 h2 h3,
  post CT sΓ1 rΓ1 rΓ2 h1 h2 -> post CT sΓ2 rΓ2 rΓ3 h2 h3 -> post CT sΓ2 rΓ1 rΓ3 h1 h3.
Proof.
  intros CT sΓ1 sΓ2 rΓ1 rΓ2 rΓ3 h1 h2 h3 [_ [M1 G1]] [W2 [M2 G2]].
  split; [exact W2|]. split.
  - eapply heap_mono_trans; eauto.
  - rewrite G2. exact G1.
Qed.

Lemma eval_sound : forall CT rΓ h s res rΓ' h',
  eval_stmt CT rΓ h s res rΓ' h' ->
  forall sΓ mt sΓ', wf_r_config CT sΓ rΓ h -> stmt_typing CT sΓ mt s sΓ' ->
  res <> MUTATIONEXP /\ (res = OK -> post CT sΓ' rΓ rΓ' h h').
Proof.
  intros CT rΓ h s res rΓ' h' H.
  induction H; intros sΓ0 mt sΓ'0 Hw Ht.
  - (* skip *)
    inversion Ht; subst. split; [discriminate|intros _].
    split; [exact Hw | split; [apply heap_mono_refl | reflexivity]].
  - (* local *)
    inversion Ht; subst. split; [discriminate|intros _].
    eapply post_local; eauto.
  - (* assign *)
    inversion Ht; subst. split; [discriminate|intros _].
    eapply post_varass; eauto.
  - (* assign NPE *)
    split; [discriminate | intros E; discriminate].
  - (* fldwrite *)
    split; [discriminate|intros _].
    destruct (post_fldwrite _ _ _ _ _ _ _ _ _ _ _ _ _ Hw Ht Hval_x Hobj Hfield Hval_y) as [Es Hp].
    subst sΓ'0. rewrite <- Hupdate in Hp. exact Hp.
  - (* fldwrite NPE *)
    split; [discriminate | intros E; discriminate].
  - (* fldwrite MUT *)
    exfalso. pose proof (fldwrite_assignable _ _ _ _ _ _ _ _ _ _ _ _ Hw Ht Hval_x Hobj Hassign) as E.
    rewrite E in Hfinal. discriminate.
  - (* new *)
    split; [discriminate|intros _].
    destruct (post_new _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hw Ht Hthis Hargs Hmut Hadapt Hobj Hheap Henv) as [Es Hp].
    subst sΓ'0. exact Hp.
  - (* call *)
    split; [discriminate|intros _].
    destruct (call_inv _ _ _ _ _ _ _ _ Ht) as [Es [vq [Tx [Ty [argtypes [mdefs [Hvq Hcs]]]]]]].
    subst sΓ'0.
    destruct Hfind as [Hfm Hmb]. subst mbody. subst mstmt mret.
    destruct (call_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hw Hvq Hcs Hval_y Hbase Hfm Hargs)
      as [rq [sΓm' [rt [Hmuly [Hfr [Hbody [Hretlt [Hnth [Hsubrt Hretf]]]]]]]]].
    subst rΓ'.
    destruct (IHeval_stmt _ _ _ Hfr Hbody) as [_ Hpost].
    specialize (Hpost eq_refl) as [Hw2 [Hm2 Hg2]].
    destruct Hcs as [Hx0 [Hgx _]].
    destruct (wfc_this _ _ _ _ Hw2) as [ι2 [q2 [Hgg [Hlt2 [Hmu2 Hvt2]]]]].
    simpl in Hg2. rewrite Hg2 in Hgg. inversion Hgg; subst ι2.
    pose proof (r_muttype_mono _ _ _ _ Hm2 Hmuly) as Hmu3. rewrite Hmu3 in Hmu2. inversion Hmu2; subst q2.
    destruct (Hvt2 _ _ Hnth) as [v [Hv Hvty]].
    rewrite Hretval in Hv. inversion Hv; subst v.
    pose proof (Hretf _ _ _ Hm2 Hvty Hsubrt) as Hfin.
    destruct (wfc_parts _ _ _ _ Hw2) as [_ [Hh2 _]].
    assert (Hwh : wf_r_config CT sΓ0 rΓ h') by (eapply wfc_heap_change; eauto).
    subst rΓ'''.
    split; [|split].
    + eapply wfc_update_var; [exact Hwh | exact Hx0 | exact Hgx |].
      destruct (wfc_this _ _ _ _ Hw) as [ι0 [qctx0 [Hg0 [_ [Hmu0 _]]]]].
      intros ι qctx Hg Hmu. rewrite Hg0 in Hg. inversion Hg; subst ι0.
      pose proof (r_muttype_mono _ _ _ _ Hm2 Hmu0) as E. rewrite E in Hmu. inversion Hmu; subst qctx.
      exact (Hfin ι qctx0 Hg0 Hmu0).
    + exact Hm2.
    + simpl. apply get_this_update; auto.
  - (* call NPE *)
    split; [discriminate | intros E; discriminate].
  - (* call NPE body *)
    split; [discriminate | intros E; discriminate].
  - (* call MUT body *)
    exfalso.
    destruct (call_inv _ _ _ _ _ _ _ _ Ht) as [Es [vq [Tx [Ty [argtypes [mdefs [Hvq Hcs]]]]]]].
    destruct Hfind as [Hfm Hmb]. subst mbody. subst mstmt mret.
    destruct (call_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hw Hvq Hcs Hval_y Hbase Hfm Hargs)
      as [rq [sΓm' [rt [Hmuly [Hfr [Hbody _]]]]]].
    subst rΓ'.
    destruct (IHeval_stmt _ _ _ Hfr Hbody) as [Hnm _]. apply Hnm. reflexivity.
  - (* seq *)
    inversion Ht; subst.
    destruct (IHeval_stmt1 _ _ _ Hw Htype1) as [_ P1].
    specialize (P1 eq_refl) as [W1 [M1 G1]].
    destruct (IHeval_stmt2 _ _ _ W1 Htype2) as [_ P2].
    specialize (P2 eq_refl).
    split; [discriminate|intros _].
    eapply post_trans; [split; [exact W1 | split; [exact M1 | exact G1]] | exact P2].
  - split; [discriminate | intros E; discriminate].
  - split; [discriminate | intros E; discriminate].
  - (* seq mut first *)
    inversion Ht; subst.
    destruct (IHeval_stmt _ _ _ Hw Htype1) as [Hn _]. exfalso. apply Hn. reflexivity.
  - (* seq mut second *)
    inversion Ht; subst.
    destruct (IHeval_stmt1 _ _ _ Hw Htype1) as [_ P1].
    specialize (P1 eq_refl) as [W1 [M1 G1]].
    destruct (IHeval_stmt2 _ _ _ W1 Htype2) as [Hn _]. exfalso. apply Hn. reflexivity.
Qed.

Theorem preservation_pico :
  forall CT sΓ mt rΓ h stmt rΓ' h' sΓ'
    (Hwf     : wf_r_config CT sΓ rΓ h)
    (Htyping : stmt_typing CT sΓ mt stmt sΓ')
    (Heval   : eval_stmt CT rΓ h stmt OK rΓ' h'),
    wf_r_config CT sΓ' rΓ' h'.
Proof.
  intros. destruct (eval_sound _ _ _ _ _ _ _ Heval _ _ _ Hwf Htyping) as [_ H].
  destruct (H eq_refl) as [W _]. exact W.
Qed.

Theorem well_typed_no_mutation_exp :
  forall CT sΓ mt rΓ h stmt rΓ' h' sΓ'
    (Hwf : wf_r_config CT sΓ rΓ h)
    (Htyping : stmt_typing CT sΓ mt stmt sΓ')
    (Heval : eval_stmt CT rΓ h stmt MUTATIONEXP rΓ' h'),
    False.
Proof.
  intros. destruct (eval_sound _ _ _ _ _ _ _ Heval _ _ _ Hwf Htyping) as [H _].
  apply H. reflexivity.
Qed.

