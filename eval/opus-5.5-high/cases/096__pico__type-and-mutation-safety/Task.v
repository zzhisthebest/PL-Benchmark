Require Import Syntax Notations Helpers Typing Subtyping Bigstep ViewpointAdaptation.

From Stdlib Require Import List.

From Stdlib Require String.

Import ListNotations.

From Stdlib Require Import Lia.

(* ---------- generic list lemmas ---------- *)

Lemma length_update {X} : forall (l : list X) n v, length (update n v l) = length l.
Proof. induction l; intros [|n] v; simpl; auto. Qed.

Lemma nth_update_eq {X} : forall (l : list X) n v, n < length l -> nth_error (update n v l) n = Some v.
Proof. induction l; intros [|n] v Hl; simpl in *; try lia; auto. apply IHl; lia. Qed.

Lemma nth_update_neq {X} : forall (l : list X) n m v, n <> m -> nth_error (update n v l) m = nth_error l m.
Proof. induction l; intros [|n] [|m] v Hne; simpl; auto; try congruence. Qed.

Lemma Forall_update {X} (P : X -> Prop) : forall l n v, Forall P l -> P v -> Forall P (update n v l).
Proof. induction l; intros [|n] v H1 H2; simpl; auto; inversion H1; subst; constructor; auto. Qed.

Lemma Forall2_update {X Y} (P : X -> Y -> Prop) : forall l1 l2 n v d,
  Forall2 P l1 l2 -> nth_error l2 n = Some d -> P v d -> Forall2 P (update n v l1) l2.
Proof.
  intros l1 l2 n v d H. revert n. induction H; intros [|n] Hn Hp; simpl in *; try discriminate.
  - inversion Hn; subst. constructor; auto.
  - constructor; eauto.
Qed.

Lemma Forall2_nth_r {X Y} (P : X -> Y -> Prop) : forall l1 l2 n b,
  Forall2 P l1 l2 -> nth_error l2 n = Some b -> exists a, nth_error l1 n = Some a /\ P a b.
Proof.
  intros l1 l2 n b H. revert n. induction H; intros [|n] Hn; simpl in *; try discriminate.
  - inversion Hn; subst. eauto.
  - eauto.
Qed.

Lemma Forall2_nth_l {X Y} (P : X -> Y -> Prop) : forall l1 l2 n a,
  Forall2 P l1 l2 -> nth_error l1 n = Some a -> exists b, nth_error l2 n = Some b /\ P a b.
Proof.
  intros l1 l2 n b H. revert n. induction H; intros [|n] Hn; simpl in *; try discriminate.
  - inversion Hn; subst. eauto.
  - eauto.
Qed.

Lemma Forall2_compose {X Y Z} (R1 : X -> Y -> Prop) (R2 : Y -> Z -> Prop) (R3 : X -> Z -> Prop) :
  forall l1 l2 l3, Forall2 R1 l1 l2 -> Forall2 R2 l2 l3 ->
  (forall a b c, R1 a b -> R2 b c -> R3 a c) -> Forall2 R3 l1 l3.
Proof.
  intros l1 l2 l3 H1. revert l3. induction H1; intros l3 H2 Hc; inversion H2; subst; constructor; eauto.
Qed.

Lemma Forall2_impl' {X Y} (R1 R2 : X -> Y -> Prop) : forall l1 l2,
  Forall2 R1 l1 l2 -> (forall a b, R1 a b -> R2 a b) -> Forall2 R2 l1 l2.
Proof. intros l1 l2 H Hi. induction H; constructor; auto. Qed.

Lemma Forall2_map_r {X Y Z} (R : X -> Z -> Prop) (f : Y -> Z) : forall l1 l2,
  Forall2 R l1 (map f l2) -> Forall2 (fun a b => R a (f b)) l1 l2.
Proof.
  intros l1 l2. revert l1. induction l2; intros l1 H; simpl in H; inversion H; subst; constructor; auto.
Qed.

Lemma Forall2_length' {X Y} (R : X -> Y -> Prop) : forall l1 l2, Forall2 R l1 l2 -> length l1 = length l2.
Proof. intros l1 l2 H; induction H; simpl; auto. Qed.

Lemma mapM_Forall2 {A B} (f : A -> option B) : forall l l', mapM f l = Some l' -> Forall2 (fun a b => f a = Some b) l l'.
Proof.
  induction l; intros l' H; simpl in H.
  - inversion H; subst; constructor.
  - destruct (f a) eqn:E1; [| discriminate]. destruct (mapM f l) eqn:E2; [| discriminate].
    inversion H; subst. constructor; auto.
Qed.

Lemma nth_error_lt {X} : forall (l : list X) n a, nth_error l n = Some a -> n < length l.
Proof. intros. apply nth_error_Some. congruence. Qed.

(* ---------- finite qualifier lemmas ---------- *)

Lemma qtc_qsub : forall rv q1 q2 k, q_subtype q1 q2 -> qualifier_typable_context rv q1 k -> qualifier_typable_context rv q2 k.
Proof. intros rv q1 q2 k H Hq. inversion H; subst; auto; destruct rv, k; simpl in *; try tauto; destruct q2; simpl in *; tauto. Qed.

Lemma qtc_bot : forall rv k, ~ qualifier_typable_context rv Bot k.
Proof. destruct rv, k; simpl; auto. Qed.

Lemma adapt_arg_abs : forall rv r c tq pq,
  qualifier_typable_context rv (vpa_mutability_qq_abstract_state tq pq) c ->
  vpa_mutability_qq_abstract_state tq pq <> Lost ->
  qualifier_typable_context r tq c ->
  qualifier_typable_context rv pq r.
Proof. destruct rv, r, c, tq, pq; simpl; tauto. Qed.

Lemma adapt_arg_ro : forall rv r c tq pq,
  qualifier_typable_context rv (vpa_mutability_qq_readonly_state tq pq) c ->
  vpa_mutability_qq_readonly_state tq pq <> Lost ->
  qualifier_typable_context r tq c ->
  qualifier_typable_context rv pq r.
Proof. destruct rv, r, c, tq, pq; simpl; tauto. Qed.

Lemma adapt_ret_abs : forall rv r c tq pq,
  qualifier_typable_context r tq c ->
  qualifier_typable_context rv pq r ->
  qualifier_typable_context rv (vpa_mutability_qq_abstract_state tq pq) c.
Proof. destruct rv, r, c, tq, pq; simpl; tauto. Qed.

Lemma adapt_ret_ro : forall rv r c tq pq,
  qualifier_typable_context r tq c ->
  qualifier_typable_context rv pq r ->
  qualifier_typable_context rv (vpa_mutability_qq_readonly_state tq pq) c.
Proof. destruct rv, r, c, tq, pq; simpl; tauto. Qed.

Lemma override_fwd : forall rv r qc pq,
  vpa_mutability_runtime_bound_agree r qc = true ->
  qualifier_typable_context rv pq r ->
  qualifier_typable_context rv (vpa_mutability_qq_abstract_state (qc2q qc) pq) r.
Proof. destruct rv, r, qc, pq; simpl; try discriminate; tauto. Qed.

Lemma override_bwd : forall rv r qc pq,
  vpa_mutability_runtime_bound_agree r qc = true ->
  qualifier_typable_context rv (vpa_mutability_qq_abstract_state (qc2q qc) pq) r ->
  qualifier_typable_context rv pq r.
Proof. destruct rv, r, qc, pq; simpl; try discriminate; tauto. Qed.

Lemma fld_read_abs : forall rv ro c tq fm,
  qualifier_typable_context ro tq c ->
  qualifier_typable_heap rv (vpa_mutability_rec_fld ro fm) ->
  qualifier_typable_context rv (vpa_mutability_stype_fld_abstract_state tq fm) c.
Proof. destruct rv, ro, c, tq, fm; simpl; tauto. Qed.

Lemma fld_read_ro : forall rv ro c tq fm,
  qualifier_typable_context ro tq c ->
  qualifier_typable_heap rv (vpa_mutability_rec_fld ro fm) ->
  qualifier_typable_context rv (vpa_mutability_stype_fld_readonly_state tq fm) c.
Proof. destruct rv, ro, c, tq, fm; simpl; tauto. Qed.

Lemma fld_write_abs : forall rv ro c tq fm,
  qualifier_typable_context ro tq c ->
  qualifier_typable_context rv (vpa_mutability_stype_fld_abstract_state tq fm) c ->
  vpa_mutability_stype_fld_abstract_state tq fm <> Lost ->
  qualifier_typable_heap rv (vpa_mutability_rec_fld ro fm).
Proof. destruct rv, ro, c, tq, fm; simpl; tauto. Qed.

Lemma fld_write_ro : forall rv ro c tq fm,
  qualifier_typable_context ro tq c ->
  qualifier_typable_context rv (vpa_mutability_stype_fld_readonly_state tq fm) c ->
  vpa_mutability_stype_fld_readonly_state tq fm <> Lost ->
  qualifier_typable_heap rv (vpa_mutability_rec_fld ro fm).
Proof. destruct rv, ro, c, tq, fm; simpl; tauto. Qed.

Lemma new_arg : forall rv c qc qb pq,
  qualifier_typable_context rv (vpa_mutability_qq_abstract_state (qc2q qc) pq) c ->
  vpa_mutability_qq_abstract_state (qc2q qc) pq <> Lost ->
  vpa_mutability_bound (qc2q qc) qb = qc2q qc ->
  qualifier_typable_context rv (vpa_mutability_qq_abstract_state (qc2q qb) pq)
    (vpa_mutability_object_creation c qc).
Proof. destruct rv, c, qc, qb, pq; simpl; try discriminate; tauto. Qed.

Lemma new_fld : forall rv r qb fm,
  vpa_mutability_runtime_bound_agree r qb = true ->
  qualifier_typable_context rv (vpa_mutability_constructor_fld qb fm) r ->
  qualifier_typable_heap rv (vpa_mutability_rec_fld r fm).
Proof. destruct rv, r, qb, fm; simpl; try discriminate; tauto. Qed.

Lemma new_agree : forall c qc qb,
  vpa_mutability_bound (qc2q qc) qb = qc2q qc ->
  vpa_mutability_runtime_bound_agree (vpa_mutability_object_creation c qc) qb = true.
Proof. destruct c, qc, qb; simpl; try discriminate; auto. Qed.

Lemma new_result : forall c qc,
  qualifier_typable_context (vpa_mutability_object_creation c qc) (qc2q qc) c.
Proof. destruct c, qc; simpl; auto. Qed.

Lemma rdm_self : forall r, qualifier_typable_context r RDM r.
Proof. destruct r; simpl; auto. Qed.

Lemma agree_rdm : forall r, vpa_mutability_runtime_bound_agree r RDM_c = true.
Proof. destruct r; reflexivity. Qed.

Lemma no_mut_abs : forall ro tq a c,
  qualifier_typable_context ro tq c ->
  vpa_assignability tq a = Assignable ->
  runtime_vpa_assignability ro a = Final -> False.
Proof. destruct ro, tq, a, c; simpl; try discriminate; tauto. Qed.

Lemma no_mut_cs : forall ro tq a c,
  qualifier_typable_context ro tq c ->
  vpa_assignability_cs_ts tq a = Assignable ->
  runtime_vpa_assignability ro a = Final -> False.
Proof. destruct ro, tq, a, c; simpl; try discriminate; tauto. Qed.

Lemma find_class_lt : forall CT C d, find_class CT C = Some d -> C < dom CT.
Proof. intros CT C d H. unfold find_class, gget in H. eapply nth_error_lt; eauto. Qed.

Lemma lt_find_class : forall CT C, C < dom CT -> exists d, find_class CT C = Some d.
Proof.
  intros CT C H. unfold find_class, gget. destruct (nth_error CT C) eqn:E; eauto.
  apply nth_error_None in E. lia.
Qed.

Lemma wf_class_at : forall CT C def, wf_class_table CT -> find_class CT C = Some def ->
  wf_class CT def /\ cname (signature def) = C.
Proof.
  intros CT C def [Hall [_ [_ Hidx]]] Hf. split; auto.
  rewrite Forall_forall in Hall. apply Hall. unfold find_class, gget in Hf. eapply nth_error_In; eauto.
Qed.

Lemma wf_other_inv : forall CT def superC,
  wf_class CT def -> super (signature def) = Some superC ->
  wf_constructor CT (cname (signature def)) (csignature (constructor (body def))) /\
  Forall (wf_method CT (cname (signature def))) (methods (body def)) /\
  match bound CT superC with
  | Some q_super =>
      exists fs, CollectFields CT (cname (signature def)) fs /\
      (class_qualifier (signature def) = q_super \/ q_super = RDM_c)
  | None => CollectFields CT (cname (signature def)) []
  end.
Proof.
  intros CT def superC H Hs. inversion H; subst.
  - congruence.
  - rewrite Hs in Hsuper. inversion Hsuper; subst.
    unfold C, qC, sig, bod in H0. destruct H0 as [H1 [H2 [_ H4]]].
    split; [exact H1|]. split; [exact H2|].
    destruct (bound CT superC0); auto. destruct H4 as [fs [? [? ?]]]; eauto.
Qed.

Lemma base_dom : forall CT C D, base_subtype CT C D -> C < dom CT /\ D < dom CT.
Proof. intros CT C D H; induction H; intuition. Qed.

Lemma bound_some : forall CT C, C < dom CT -> exists qb, bound CT C = Some qb.
Proof.
  intros CT C H. destruct (lt_find_class CT C H) as [d Hd]. unfold bound. rewrite Hd. eauto.
Qed.

Definition agree_cls CT r C := forall qb, bound CT C = Some qb -> vpa_mutability_runtime_bound_agree r qb = true.

Lemma agree_cls_sub : forall CT C D r, wf_class_table CT -> base_subtype CT C D -> agree_cls CT r C -> agree_cls CT r D.
Proof.
  intros CT C D r Hwf H. induction H; intros Ha; auto.
  intros qD HqD. unfold parent_lookup in Hparent.
  destruct (find_class CT C) as [def|] eqn:Hf; [|discriminate].
  destruct (wf_class_at _ _ _ Hwf Hf) as [Hwc Hcn].
  destruct (wf_other_inv _ _ _ Hwc Hparent) as [_ [_ Hm]].
  rewrite HqD in Hm. destruct Hm as [fs [_ [Heq|Heq]]].
  - subst. apply Ha. unfold bound. rewrite Hf. reflexivity.
  - subst. apply agree_rdm.
Qed.

(* ----- method lookup ----- *)

Lemma find_method_det : forall CT C m md1, FindMethodWithName CT C m md1 ->
  forall md2, FindMethodWithName CT C m md2 -> md1 = md2.
Proof.
  intros CT C m md1 H. induction H; intros md2 H2; inversion H2; subst;
    rewrite Hfind in Hfind0; inversion Hfind0; subst; try congruence.
  rewrite Hsuper in Hsuper0. inversion Hsuper0; subst. auto.
Qed.

Lemma find_method_down : forall CT C D, base_subtype CT C D ->
  forall m md, FindMethodWithName CT D m md -> exists md', FindMethodWithName CT C m md'.
Proof.
  intros CT C D H. induction H; intros m md Hf; eauto.
  - destruct (IHbase_subtype2 _ _ Hf) as [md1 H1]. eauto.
  - unfold parent_lookup in Hparent. destruct (find_class CT C) as [def|] eqn:Hfc; [|discriminate].
    destruct (gget_method (methods (body def)) m) as [mdh|] eqn:Hg.
    + exists mdh. eapply FOM_Here; eauto.
    + exists md. eapply FOM_Super; eauto.
Qed.

Lemma find_method_name : forall CT C m md, FindMethodWithName CT C m md -> mname (msignature md) = m.
Proof.
  intros CT C m md H. induction H; auto.
  unfold gget_method in Hget_method. apply find_some in Hget_method. destruct Hget_method as [_ He].
  unfold eq_method_name in He. apply PeanoNat.Nat.eqb_eq. exact He.
Qed.

Lemma find_here_wf : forall CT C def m md, wf_class_table CT -> find_class CT C = Some def ->
  gget_method (methods (body def)) m = Some md -> wf_method CT C md.
Proof.
  intros CT C def m md Hwf Hf Hg.
  destruct (wf_class_at _ _ _ Hwf Hf) as [Hwc Hcn].
  unfold gget_method in Hg. apply find_some in Hg. destruct Hg as [Hin _].
  inversion Hwc; subst.
  - rewrite Hno_methods in Hin. destruct Hin.
  - destruct (wf_other_inv _ _ _ Hwc Hsuper) as [_ [Hm _]].
    rewrite Forall_forall in Hm. apply Hm. exact Hin.
Qed.

Lemma find_wf : forall CT C m md, wf_class_table CT -> FindMethodWithName CT C m md ->
  exists D, base_subtype CT C D /\ wf_method CT D md.
Proof.
  intros CT C m md Hwf H. induction H.
  - exists C. split.
    + apply base_refl. eapply find_class_lt; eauto.
    + subst. eapply find_here_wf; eauto.
  - destruct (IHFindMethodWithName Hwf) as [D0 [Hb Hw]]. exists D0. split; auto.
    eapply base_trans; [| exact Hb]. apply base_extends.
    + eapply find_class_lt; eauto.
    + apply base_dom in Hb. tauto.
    + unfold parent_lookup. rewrite Hfind. exact Hsuper.
Qed.

(* ----- fields ----- *)

Lemma collect_det : forall CT C fs1, CollectFields CT C fs1 -> forall fs2, CollectFields CT C fs2 -> fs1 = fs2.
Proof.
  intros CT C fs1 H. induction H; intros fs2 H2; inversion H2; subst; try congruence.
  rewrite Hfind in Hfind0. inversion Hfind0; subst. rewrite Hsuper in Hsuper0. inversion Hsuper0; subst.
  f_equal. auto.
Qed.

Lemma collect_prefix : forall CT C D, base_subtype CT C D -> forall fsC, CollectFields CT C fsC ->
  exists fsD rest, CollectFields CT D fsD /\ fsC = fsD ++ rest.
Proof.
  intros CT C D H. induction H; intros fsC Hc.
  - exists fsC, []. rewrite app_nil_r. auto.
  - destruct (IHbase_subtype1 _ Hc) as [fsD [r1 [HD E1]]].
    destruct (IHbase_subtype2 _ HD) as [fsE [r2 [HE E2]]].
    exists fsE, (r2 ++ r1). split; auto. subst. rewrite app_assoc. reflexivity.
  - unfold parent_lookup in Hparent. destruct (find_class CT C) as [def|] eqn:Hfc; [|discriminate].
    inversion Hc; subst; try congruence.
    rewrite Hfc in Hfind. inversion Hfind; subst. rewrite Hparent in Hsuper. inversion Hsuper; subst.
    eauto.
Qed.

Lemma field_sub : forall CT C D f fd fsC, base_subtype CT C D -> CollectFields CT C fsC ->
  FieldLookup CT D f fd -> nth_error fsC f = Some fd.
Proof.
  intros CT C D f fd fsC Hb Hc Hl. inversion Hl; subst.
  destruct (collect_prefix _ _ _ Hb _ Hc) as [fsD [rest [HD E]]].
  rewrite (collect_det _ _ _ HD _ Hcf) in E. subst.
  unfold gget in Hget. rewrite nth_error_app1; auto. eapply nth_error_lt; eauto.
Qed.

(* ----- constructors ----- *)

Lemma ctor_info : forall CT C consig, wf_class_table CT -> constructor_sig_lookup CT C = Some consig ->
  C < dom CT /\ bound CT C = Some (cqualifier consig) /\
  exists fds, CollectFields CT C fds /\
  Forall2 (fun P fd => qualified_type_subtype CT
      (vpa_mutability_constructor_param (cqualifier consig) P)
      {| sqtype := vpa_mutability_constructor_fld (cqualifier consig) (mutability (ftype fd));
         sctype := f_base_type (ftype fd) |}) (cparams consig) fds.
Proof.
  intros CT C consig Hwf Hc. unfold constructor_sig_lookup, constructor_def_lookup in Hc.
  destruct (find_class CT C) as [def|] eqn:Hf; [|discriminate]. inversion Hc; subst; clear Hc.
  split; [eapply find_class_lt; eauto|].
  destruct (wf_class_at _ _ _ Hwf Hf) as [Hwc Hcn]. subst C.
  inversion Hwc; subst.
  - destruct Hwf_ctor as [_ [Hcl [Hb [Hp Hcf]]]].
    unfold constructor_def_lookup in Hcl. rewrite Hf in Hcl. inversion Hcl; subst.
    split; [congruence|]. exists []. split; auto. rewrite Hp. constructor.
  - destruct (wf_other_inv _ _ _ Hwc Hsuper) as [Hc _].
    destruct Hc as [Hb [_ [fds [Hcf [_ Hf2]]]]].
    split; auto. eauto.
Qed.

Definition vtyp CT h k v T : Prop :=
  match v with Null_a => True | Iot loc => wf_r_typable CT h loc T k end.

Definition vok (h : heap) v : Prop :=
  match v with
  | Null_a => True
  | Iot loc => match runtime_getObj h loc with None => False | Some _ => True end
  end.

Definition heap_ext (h h' : heap) : Prop :=
  forall l o, runtime_getObj h l = Some o -> exists o', runtime_getObj h' l = Some o' /\ rt_type o' = rt_type o.

Lemma heap_ext_refl : forall h, heap_ext h h.
Proof. intros h l o H. eauto. Qed.

Lemma heap_ext_trans : forall h1 h2 h3, heap_ext h1 h2 -> heap_ext h2 h3 -> heap_ext h1 h3.
Proof.
  intros h1 h2 h3 H1 H2 l o H. destruct (H1 _ _ H) as [o2 [E2 T2]]. destruct (H2 _ _ E2) as [o3 [E3 T3]].
  exists o3. split; congruence.
Qed.

Lemma sub_lost_bot : forall CT A B, qualified_type_subtype CT A B ->
  (sqtype B = Lost -> sqtype A = Bot) /\ (sqtype B = Bot -> sqtype A = Bot).
Proof.
  intros CT A B H. induction H.
  - inversion Hqsub; split; intros E; congruence.
  - intuition.
  - split; intros E; congruence.
Qed.

Lemma typable_sub : forall CT h l k A B, qualified_type_subtype CT A B ->
  wf_r_typable CT h l A k -> wf_r_typable CT h l B k.
Proof.
  intros CT h l k A B H. induction H; auto.
  unfold wf_r_typable. destruct (r_type h l) as [rqt|]; auto. intros [Hb Hq]. split.
  - eapply base_trans; eauto.
  - eapply qtc_qsub; eauto.
Qed.

Lemma typable_not_bot : forall CT h l A k, wf_r_typable CT h l A k -> sqtype A <> Bot.
Proof.
  intros CT h l A k. unfold wf_r_typable. destruct (r_type h l); [|tauto].
  intros [_ Hq] E. rewrite E in Hq. eapply qtc_bot; eauto.
Qed.

Lemma vtyp_sub : forall CT h k v A B, qualified_type_subtype CT A B -> vtyp CT h k v A -> vtyp CT h k v B.
Proof. intros CT h k [|l] A B Hs H; simpl in *; auto. eapply typable_sub; eauto. Qed.

(* subtyping into a non-Lost target *)
Lemma typable_sub_nl : forall CT h l k A B, qualified_type_subtype CT A B ->
  wf_r_typable CT h l A k -> wf_r_typable CT h l B k /\ sqtype B <> Lost.
Proof.
  intros CT h l k A B Hs H. split; [eapply typable_sub; eauto|].
  intros E. apply (typable_not_bot _ _ _ _ _ H). exact (proj1 (sub_lost_bot _ _ _ Hs) E).
Qed.

Lemma r_type_ext : forall h h' l t, heap_ext h h' -> r_type h l = Some t -> r_type h' l = Some t.
Proof.
  intros h h' l t He H. unfold r_type in *. destruct (runtime_getObj h l) as [o|] eqn:E; [|discriminate].
  destruct (He _ _ E) as [o' [E' T']]. rewrite E'. congruence.
Qed.

Lemma muttype_ext : forall h h' l r, heap_ext h h' -> r_muttype h l = Some r -> r_muttype h' l = Some r.
Proof.
  intros h h' l t He H. unfold r_muttype in *. destruct (runtime_getObj h l) as [o|] eqn:E; [|discriminate].
  destruct (He _ _ E) as [o' [E' T']]. rewrite E'. congruence.
Qed.

Lemma typable_ext : forall CT h h' l T k, heap_ext h h' -> wf_r_typable CT h l T k -> wf_r_typable CT h' l T k.
Proof.
  intros CT h h' l T k He. unfold wf_r_typable. destruct (r_type h l) as [t|] eqn:E; [|tauto].
  rewrite (r_type_ext _ _ _ _ He E). auto.
Qed.

Lemma vtyp_ext : forall CT h h' k v T, heap_ext h h' -> vtyp CT h k v T -> vtyp CT h' k v T.
Proof. intros CT h h' k [|l] T He H; simpl in *; auto. eapply typable_ext; eauto. Qed.

Lemma vok_ext : forall h h' v, heap_ext h h' -> vok h v -> vok h' v.
Proof.
  intros h h' [|l] He H; simpl in *; auto. destruct (runtime_getObj h l) as [o|] eqn:E; [|tauto].
  destruct (He _ _ E) as [o' [E' _]]. rewrite E'. auto.
Qed.

Lemma getObj_lt : forall h l, l < length h -> exists o, runtime_getObj h l = Some o.
Proof.
  intros h l H. unfold runtime_getObj. destruct (nth_error h l) eqn:E; eauto.
  apply nth_error_None in E. lia.
Qed.

Lemma getObj_lt' : forall h l o, runtime_getObj h l = Some o -> l < length h.
Proof. intros h l o H. eapply nth_error_lt; eauto. Qed.

Lemma typable_vok : forall CT h l T k, wf_r_typable CT h l T k -> exists o, runtime_getObj h l = Some o /\ rt_type o = match r_type h l with Some t => t | None => rt_type o end.
Proof.
  intros CT h l T k. unfold wf_r_typable, r_type. destruct (runtime_getObj h l); [eauto|tauto].
Qed.

(* ----- objects ----- *)

Definition fld_ok CT h (rq : q_r) v fdef : Prop :=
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

Lemma wf_obj_iff : forall CT h l o, runtime_getObj h l = Some o ->
  (wf_obj CT h l <->
   (wf_rtypeuse CT (rqtype (rt_type o)) (rctype (rt_type o)) /\
    exists fds, CollectFields CT (rctype (rt_type o)) fds /\
      length (fields_map o) = length fds /\
      Forall2 (fld_ok CT h (rqtype (rt_type o))) (fields_map o) fds)).
Proof. intros CT h l o H. unfold wf_obj. rewrite H. reflexivity. Qed.

Lemma fld_ok_ext : forall CT h h' rq v fd, heap_ext h h' -> fld_ok CT h rq v fd -> fld_ok CT h' rq v fd.
Proof.
  intros CT h h' rq [|l] fd He H; simpl in *; auto.
  destruct (runtime_getObj h l) as [o|] eqn:E; [|tauto].
  destruct (He _ _ E) as [o' [E' _]]. rewrite E'. destruct H as [rqt [Hr Hrest]].
  exists rqt. split; auto. eapply r_type_ext; eauto.
Qed.

Lemma wf_obj_ext : forall CT h h' l o o', heap_ext h h' -> runtime_getObj h l = Some o ->
  runtime_getObj h' l = Some o' -> rt_type o' = rt_type o -> fields_map o' = fields_map o ->
  wf_obj CT h l -> wf_obj CT h' l.
Proof.
  intros CT h h' l o o' He E E' Ht Hf Hw.
  rewrite (wf_obj_iff _ _ _ _ E) in Hw. rewrite (wf_obj_iff _ _ _ _ E'). rewrite Ht Hf.
  destruct Hw as [Hu [fds [Hc [Hl Hf2]]]]. split; auto. exists fds. split; auto. split; auto.
  eapply Forall2_impl'; eauto. intros. eapply fld_ok_ext; eauto.
Qed.

(* ----- configurations ----- *)

Lemma cfg_ctx : forall CT sΓ rΓ h, wf_r_config CT sΓ rΓ h ->
  exists ι c, get_this_var_mapping (vars rΓ) = Some ι /\ r_muttype h ι = Some c.
Proof.
  intros CT sΓ rΓ h [_ [_ [[_ [[ι [Hi Hl]] _]] _]]]. destruct (getObj_lt _ _ Hl) as [o Ho].
  exists ι, (rqtype (rt_type o)). split; auto. unfold r_muttype. rewrite Ho. auto.
Qed.

Lemma cfg_var : forall CT sΓ rΓ h ι c x T v, wf_r_config CT sΓ rΓ h ->
  get_this_var_mapping (vars rΓ) = Some ι -> r_muttype h ι = Some c ->
  static_getType sΓ x = Some T -> runtime_getVal rΓ x = Some v -> vtyp CT h c v T.
Proof.
  intros CT sΓ rΓ h ι c x T v [_ [_ [_ [_ [_ Ht]]]]] Hi Hc HT Hv.
  specialize (Ht ι c Hi Hc x (nth_error_lt _ _ _ HT) T HT). rewrite Hv in Ht. exact Ht.
Qed.

Lemma cfg_var_exists : forall CT sΓ rΓ h x T, wf_r_config CT sΓ rΓ h ->
  static_getType sΓ x = Some T -> exists v, runtime_getVal rΓ x = Some v.
Proof.
  intros CT sΓ rΓ h x T [_ [_ [_ [_ [Hl _]]]]] HT. unfold runtime_getVal.
  destruct (nth_error (vars rΓ) x) eqn:E; eauto. apply nth_error_None in E.
  apply nth_error_lt in HT. lia.
Qed.

Lemma cfg_vok : forall CT sΓ rΓ h x v, wf_r_config CT sΓ rΓ h -> runtime_getVal rΓ x = Some v -> vok h v.
Proof.
  intros CT sΓ rΓ h x v [_ [_ [[_ [_ Hf]] _]]] Hv. rewrite Forall_forall in Hf. apply Hf.
  eapply nth_error_In; eauto.
Qed.

Lemma cfg_heap : forall CT sΓ rΓ h h', wf_r_config CT sΓ rΓ h -> heap_ext h h' -> wf_heap CT h' ->
  wf_r_config CT sΓ rΓ h'.
Proof.
  intros CT sΓ rΓ h h' Hc He Hh'. pose proof Hc as Hc0.
  destruct Hc as [Hct [Hh [[Hd [[ι [Hi Hl]] Hf]] [Hs [Hlen Ht]]]]].
  split; auto. split; auto. split; [split; [auto|split]|].
  - exists ι. split; auto. destruct (getObj_lt _ _ Hl) as [o Ho]. destruct (He _ _ Ho) as [o' [E' _]].
    eapply getObj_lt'; eauto.
  - eapply Forall_impl; [|exact Hf]. intros v. apply (vok_ext h h' v He).
  - split; auto. split; auto. intros ι' c Hi' Hc' i Hi'' sqt Hn.
    rewrite Hi in Hi'. inversion Hi'; subst ι'.
    destruct (getObj_lt _ _ Hl) as [o Ho].
    assert (Hm : r_muttype h ι = Some (rqtype (rt_type o))) by (unfold r_muttype; rewrite Ho; auto).
    rewrite (muttype_ext _ _ _ _ He Hm) in Hc'. inversion Hc'; subst c.
    specialize (Ht ι _ Hi Hm i Hi'' sqt Hn).
    destruct (runtime_getVal rΓ i) as [[|l]|]; auto. eapply typable_ext; eauto.
Qed.

Lemma cfg_update : forall CT sΓ rΓ h x Tx v, wf_r_config CT sΓ rΓ h ->
  static_getType sΓ x = Some Tx -> x <> 0 ->
  (forall ι c, get_this_var_mapping (vars rΓ) = Some ι -> r_muttype h ι = Some c -> vtyp CT h c v Tx) ->
  vok h v ->
  wf_r_config CT sΓ (set_vars rΓ (update x v (vars rΓ))) h.
Proof.
  intros CT sΓ rΓ h x Tx v Hc HT Hx Hv Hok.
  destruct Hc as [Hct [Hh [[Hd [[ι [Hi Hl]] Hf]] [Hs [Hlen Ht]]]]].
  assert (Hthis : get_this_var_mapping (update x v (vars rΓ)) = get_this_var_mapping (vars rΓ)).
  { destruct (vars rΓ); destruct x; simpl; congruence. }
  unfold set_vars; simpl.
  split; auto. split; auto. split; [split; [rewrite length_update; auto|split]|].
  - exists ι. rewrite Hthis. auto.
  - apply Forall_update; auto.
  - split; auto. split; [rewrite length_update; auto|].
    intros ι' c Hi' Hc' i Hi'' sqt Hn. rewrite Hthis in Hi'.
    unfold runtime_getVal; simpl.
    destruct (PeanoNat.Nat.eq_dec x i).
    + subst i. rewrite nth_update_eq; [lia|]. unfold static_getType in HT. rewrite HT in Hn. inversion Hn; subst sqt.
      apply (Hv ι' c Hi' Hc').
    + rewrite nth_update_neq; auto. apply (Ht ι' c Hi' Hc' i Hi'' sqt Hn).
Qed.

Lemma cfg_local : forall CT sΓ rΓ h T, wf_r_config CT sΓ rΓ h ->
  wf_stypeuse CT (sqtype T) (sctype T) ->
  wf_r_config CT (sΓ ++ [T]) (set_vars rΓ (vars rΓ ++ [Null_a])) h.
Proof.
  intros CT sΓ rΓ h T Hc HwT.
  destruct Hc as [Hct [Hh [[Hd [[ι [Hi Hl]] Hf]] [[Hs1 Hs2] [Hlen Ht]]]]].
  assert (Hthis : get_this_var_mapping (vars rΓ ++ [Null_a]) = get_this_var_mapping (vars rΓ)).
  { destruct (vars rΓ); simpl in *; [lia|auto]. }
  unfold set_vars; simpl.
  split; auto. split; auto. split; [split; [rewrite length_app; simpl; lia|split]|].
  - exists ι. rewrite Hthis. auto.
  - apply Forall_app; split; auto.
  - split; [split; [rewrite length_app; simpl; lia| apply Forall_app; split; auto]|].
    split; [rewrite !length_app; simpl; lia|].
    intros ι' c Hi' Hc' i Hi'' sqt Hn. rewrite Hthis in Hi'.
    rewrite length_app in Hi''; simpl in Hi''.
    unfold runtime_getVal; simpl.
    destruct (PeanoNat.Nat.lt_ge_cases i (length sΓ)).
    + rewrite nth_error_app1 in Hn; auto. rewrite nth_error_app1; [lia|].
      apply (Ht ι' c Hi' Hc' i H sqt Hn).
    + assert (i = length sΓ) by lia. subst i. rewrite nth_error_app2; [lia|].
      rewrite Hlen. rewrite PeanoNat.Nat.sub_diag. simpl. auto.
Qed.

Lemma args_typ : forall CT sΓ rΓ h ι c zs vals argtypes, wf_r_config CT sΓ rΓ h ->
  get_this_var_mapping (vars rΓ) = Some ι -> r_muttype h ι = Some c ->
  runtime_lookup_list rΓ zs = Some vals -> static_getType_list sΓ zs = Some argtypes ->
  Forall2 (vtyp CT h c) vals argtypes /\ Forall (vok h) vals.
Proof.
  intros CT sΓ rΓ h ι c zs vals argtypes Hc Hi Hm Hr Hs.
  apply mapM_Forall2 in Hr. apply mapM_Forall2 in Hs. revert argtypes Hs.
  induction Hr; intros argtypes Hs; inversion Hs; subst.
  - split; constructor.
  - destruct (IHHr _ H4) as [Hf1 Hf2]. split; constructor; auto.
    + eapply cfg_var; eauto.
    + eapply cfg_vok; eauto.
Qed.

Lemma wf_method_inv : forall CT C md, wf_method CT C md ->
  exists sΓ' rt,
    stmt_typing CT (mreceiver (msignature md) :: mparams (msignature md)) (mscope (msignature md))
      (mbody_stmt (mbody md)) sΓ' /\
    mreturn (mbody md) < length sΓ' /\
    nth_error sΓ' (mreturn (mbody md)) = Some rt /\
    qualified_type_subtype CT rt (mret (msignature md)) /\
    (forall parent_def parent mdef_parent qc,
      find_class CT C = Some parent_def ->
      super (signature parent_def) = Some parent ->
      bound CT C = Some qc ->
      FindMethodWithName CT parent (mname (msignature md)) mdef_parent ->
      method_override_compatible CT qc (msignature md) (msignature mdef_parent)) /\
    sctype (mreceiver (msignature md)) = C.
Proof.
  intros CT C md H. unfold wf_method in H. destruct H as [_ [sΓ' [rt [H1 [H2 [H3 [H4 [H5 [H6 _]]]]]]]]].
  exists sΓ', rt. auto 10.
Qed.

Lemma vtyp_override_fwd : forall CT h r qc v P, vpa_mutability_runtime_bound_agree r qc = true ->
  vtyp CT h r v P -> vtyp CT h r v (vpa_mutability_override qc P).
Proof.
  intros CT h r qc [|l] P Ha H; simpl in *; auto. unfold wf_r_typable in *.
  destruct (r_type h l); auto. destruct H; split; auto. simpl. apply override_fwd; auto.
Qed.

Lemma vtyp_override_bwd : forall CT h r qc v P, vpa_mutability_runtime_bound_agree r qc = true ->
  vtyp CT h r v (vpa_mutability_override qc P) -> vtyp CT h r v P.
Proof.
  intros CT h r qc [|l] P Ha H; simpl in *; auto. unfold wf_r_typable in *.
  destruct (r_type h l); auto. destruct H; split; auto. simpl in *. eapply override_bwd; eauto.
Qed.

Definition refines CT r (sC sD : method_sig) : Prop :=
  (forall rv, qualifier_typable_context rv (sqtype (mreceiver sD)) r ->
              qualifier_typable_context rv (sqtype (mreceiver sC)) r) /\
  (forall h vals, Forall2 (vtyp CT h r) vals (mparams sD) -> Forall2 (vtyp CT h r) vals (mparams sC)) /\
  (forall h v, vtyp CT h r v (mret sC) -> vtyp CT h r v (mret sD)).

Lemma refines_refl : forall CT r s, refines CT r s s.
Proof. intros. repeat split; auto. Qed.

Lemma refines_trans : forall CT r s1 s2 s3, refines CT r s1 s2 -> refines CT r s2 s3 -> refines CT r s1 s3.
Proof. intros CT r s1 s2 s3 [A1 [B1 C1]] [A2 [B2 C2]]. repeat split; auto. Qed.

Lemma compat_refines : forall CT r qc sC sD, vpa_mutability_runtime_bound_agree r qc = true ->
  method_override_compatible CT qc sC sD -> refines CT r sC sD.
Proof.
  intros CT r qc sC sD Ha [_ [_ [Hret [Hpar Hrcv]]]]. repeat split.
  - intros rv H. eapply qtc_qsub; [exact Hrcv|]. simpl. apply override_fwd; auto.
  - intros h vals H. eapply Forall2_compose; [exact H|exact Hpar|].
    intros v P1 P2 H1 H2. eapply vtyp_sub; [exact H2|]. apply vtyp_override_fwd; auto.
  - intros h v H. eapply vtyp_override_bwd; [exact Ha|]. eapply vtyp_sub; eauto.
Qed.

Lemma override_chain : forall CT C D, base_subtype CT C D -> wf_class_table CT ->
  forall m mC mD r, FindMethodWithName CT C m mC -> FindMethodWithName CT D m mD ->
  agree_cls CT r C -> refines CT r (msignature mC) (msignature mD).
Proof.
  intros CT C D H. induction H; intros Hwf m mC mD r HfC HfD Ha.
  - rewrite (find_method_det _ _ _ _ HfC _ HfD). apply refines_refl.
  - destruct (find_method_down _ _ _ H0 _ _ HfD) as [mD' HfD'].
    eapply refines_trans.
    + eapply IHbase_subtype1; eauto.
    + eapply IHbase_subtype2; eauto. eapply agree_cls_sub; eauto.
  - unfold parent_lookup in Hparent. destruct (find_class CT C) as [def|] eqn:Hfc; [|discriminate].
    inversion HfC; subst.
    + rewrite Hfc in Hfind. inversion Hfind; subst def0.
      pose proof (find_here_wf _ _ _ _ _ Hwf Hfc Hget_method) as Hw.
      destruct (wf_method_inv _ _ _ Hw) as [_ [_ [_ [_ [_ [_ [Hov _]]]]]]].
      assert (Hb : bound CT C = Some (class_qualifier (signature def))) by (unfold bound; rewrite Hfc; auto).
      eapply compat_refines.
      * apply Ha. exact Hb.
      * eapply Hov; eauto. rewrite (find_method_name _ _ _ _ HfC). exact HfD.
    + rewrite Hfc in Hfind. inversion Hfind; subst def0. rewrite Hparent in Hsuper. inversion Hsuper; subst.
      rewrite (find_method_det _ _ _ _ Hparent_fmn _ HfD). apply refines_refl.
Qed.

Lemma typing_wf_senv : forall CT sΓ mt s sΓ', stmt_typing CT sΓ mt s sΓ' -> wf_senv CT sΓ.
Proof. intros CT sΓ mt s sΓ' H. inversion H; auto. Qed.

Lemma vtyp_adapt_arg_abs : forall CT h ly Ty c t k v A P,
  wf_r_typable CT h ly Ty c -> r_type h ly = Some t -> k = rqtype t ->
  vtyp CT h c v A -> qualified_type_subtype CT A (vpa_mutability_tt_abstract_state Ty P) ->
  vtyp CT h k v P.
Proof.
  intros CT h ly Ty c t k [|l] A P Hy Ht Hk Hv Hs; simpl in *; auto. subst k.
  destruct (typable_sub_nl _ _ _ _ _ _ Hs Hv) as [Hv' Hnl].
  unfold wf_r_typable in *. rewrite Ht in Hy. destruct (r_type h l); [|tauto].
  destruct Hv' as [Hb Hq]. destruct Hy as [_ Hqy]. simpl in *. split; auto.
  eapply adapt_arg_abs; eauto.
Qed.

Lemma vtyp_adapt_arg_ro : forall CT h ly Ty c t k v A P,
  wf_r_typable CT h ly Ty c -> r_type h ly = Some t -> k = rqtype t ->
  vtyp CT h c v A -> qualified_type_subtype CT A (vpa_mutability_tt_readonly_state Ty P) ->
  vtyp CT h k v P.
Proof.
  intros CT h ly Ty c t k [|l] A P Hy Ht Hk Hv Hs; simpl in *; auto. subst k.
  destruct (typable_sub_nl _ _ _ _ _ _ Hs Hv) as [Hv' Hnl].
  unfold wf_r_typable in *. rewrite Ht in Hy. destruct (r_type h l); [|tauto].
  destruct Hv' as [Hb Hq]. destruct Hy as [_ Hqy]. simpl in *. split; auto.
  eapply adapt_arg_ro; eauto.
Qed.

Lemma vtyp_adapt_ret_abs : forall CT h ly Ty c t k v P,
  wf_r_typable CT h ly Ty c -> r_type h ly = Some t -> k = rqtype t ->
  vtyp CT h k v P -> vtyp CT h c v (vpa_mutability_tt_abstract_state Ty P).
Proof.
  intros CT h ly Ty c t k [|l] P Hy Ht Hk Hv; simpl in *; auto. subst k.
  unfold wf_r_typable in *. rewrite Ht in Hy. destruct (r_type h l); [|tauto].
  destruct Hv as [Hb Hq]. destruct Hy as [_ Hqy]. simpl in *. split; auto.
  eapply adapt_ret_abs; eauto.
Qed.

Lemma vtyp_adapt_ret_ro : forall CT h ly Ty c t k v P,
  wf_r_typable CT h ly Ty c -> r_type h ly = Some t -> k = rqtype t ->
  vtyp CT h k v P -> vtyp CT h c v (vpa_mutability_tt_readonly_state Ty P).
Proof.
  intros CT h ly Ty c t k [|l] P Hy Ht Hk Hv; simpl in *; auto. subst k.
  unfold wf_r_typable in *. rewrite Ht in Hy. destruct (r_type h l); [|tauto].
  destruct Hv as [Hb Hq]. destruct Hy as [_ Hqy]. simpl in *. split; auto.
  eapply adapt_ret_ro; eauto.
Qed.

Lemma call_static : forall CT sΓ rΓ h mt x m y zs sΓ' ι c ly o vals,
  wf_r_config CT sΓ rΓ h -> stmt_typing CT sΓ mt (SCall x m y zs) sΓ' ->
  get_this_var_mapping (vars rΓ) = Some ι -> r_muttype h ι = Some c ->
  runtime_getVal rΓ y = Some (Iot ly) -> runtime_getObj h ly = Some o ->
  runtime_lookup_list rΓ zs = Some vals ->
  sΓ' = sΓ /\ x <> 0 /\
  exists Ty Tx mdef_s, static_getType sΓ x = Some Tx /\
    FindMethodWithName CT (sctype Ty) m mdef_s /\ wf_r_typable CT h ly Ty c /\
    qualifier_typable_context (rqtype (rt_type o)) (sqtype (mreceiver (msignature mdef_s))) (rqtype (rt_type o)) /\
    Forall2 (vtyp CT h (rqtype (rt_type o))) vals (mparams (msignature mdef_s)) /\
    Forall (vok h) vals /\
    (forall h' v, heap_ext h h' -> vtyp CT h' (rqtype (rt_type o)) v (mret (msignature mdef_s)) -> vtyp CT h' c v Tx).
Proof.
  intros CT sΓ rΓ h mt x m y zs sΓ' ι c ly o vals Hc Ht Hi Hm Hy Ho Hz.
  assert (Hrt : r_type h ly = Some (rt_type o)) by (unfold r_type; rewrite Ho; auto).
  inversion Ht; subst.
  - destruct (args_typ _ _ _ _ _ _ _ _ _ Hc Hi Hm Hz Hget_args) as [Hargs Hok].
    pose proof (cfg_var _ _ _ _ _ _ _ _ _ Hc Hi Hm Hget_y Hy) as Hly. simpl in Hly.
    split; auto. split; auto. exists Ty, Tx, mdef. split; auto. split; auto. split; auto. split; [|split; [|split; auto]].
    + destruct Hrcv_sub as [Hs | [Hro [Hrdm _]]].
      * pose proof (vtyp_adapt_arg_abs CT h ly Ty c _ _ (Iot ly) Ty _ Hly Hrt eq_refl Hly Hs) as Hr.
        simpl in Hr. unfold wf_r_typable in Hr. rewrite Hrt in Hr. tauto.
      * rewrite Hrdm. apply rdm_self.
    + eapply Forall2_compose; [exact Hargs|exact Harg_sub|].
      intros v A P Hv Hs. eapply vtyp_adapt_arg_abs; eauto.
    + intros h' v He Hv. eapply vtyp_sub; [exact Hret_sub|].
      eapply vtyp_adapt_ret_abs; [eapply typable_ext; eauto| eapply r_type_ext; eauto| reflexivity| exact Hv].
  - destruct (args_typ _ _ _ _ _ _ _ _ _ Hc Hi Hm Hz Hget_args) as [Hargs Hok].
    pose proof (cfg_var _ _ _ _ _ _ _ _ _ Hc Hi Hm Hget_y Hy) as Hly. simpl in Hly.
    split; auto. split; auto. exists Ty, Tx, mdef. split; auto. split; auto. split; auto. split; [|split; [|split; auto]].
    + destruct Hrcv_sub as [Hs | [Hro [Hrdm _]]].
      * pose proof (vtyp_adapt_arg_ro CT h ly Ty c _ _ (Iot ly) Ty _ Hly Hrt eq_refl Hly Hs) as Hr.
        simpl in Hr. unfold wf_r_typable in Hr. rewrite Hrt in Hr. tauto.
      * rewrite Hrdm. apply rdm_self.
    + eapply Forall2_compose; [exact Hargs|exact Harg_sub|].
      intros v A P Hv Hs. eapply vtyp_adapt_arg_ro; eauto.
    + intros h' v He Hv. eapply vtyp_sub; [exact Hret_sub|].
      eapply vtyp_adapt_ret_ro; [eapply typable_ext; eauto| eapply r_type_ext; eauto| reflexivity| exact Hv].
Qed.

Lemma call_setup : forall CT sΓ rΓ h mt x m y zs sΓ' ι c ly cy vals mdef,
  wf_r_config CT sΓ rΓ h -> stmt_typing CT sΓ mt (SCall x m y zs) sΓ' ->
  get_this_var_mapping (vars rΓ) = Some ι -> r_muttype h ι = Some c ->
  runtime_getVal rΓ y = Some (Iot ly) -> r_basetype h ly = Some cy ->
  FindMethodWithName CT cy m mdef ->
  runtime_lookup_list rΓ zs = Some vals ->
  exists r, r_muttype h ly = Some r /\
  sΓ' = sΓ /\ x <> 0 /\
  exists Tx sΓb rt, static_getType sΓ x = Some Tx /\
    stmt_typing CT (mreceiver (msignature mdef) :: mparams (msignature mdef)) (mscope (msignature mdef))
      (mbody_stmt (mbody mdef)) sΓb /\
    mreturn (mbody mdef) < length sΓb /\
    nth_error sΓb (mreturn (mbody mdef)) = Some rt /\
    qualified_type_subtype CT rt (mret (msignature mdef)) /\
    wf_r_config CT (mreceiver (msignature mdef) :: mparams (msignature mdef)) (mkr_env (Iot ly :: vals)) h /\
    (forall h' v, heap_ext h h' -> vtyp CT h' r v (mret (msignature mdef)) -> vtyp CT h' c v Tx).
Proof.
  intros CT sΓ rΓ h mt x m y zs sΓ' ι c ly cy vals mdef Hc Ht Hi Hm Hy Hb Hf Hz.
  unfold r_basetype in Hb. destruct (runtime_getObj h ly) as [o|] eqn:Ho; [|discriminate].
  inversion Hb; subst cy; clear Hb.
  set (r := rqtype (rt_type o)).
  exists r. split; [unfold r_muttype; rewrite Ho; auto|].
  destruct (call_static _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Ht Hi Hm Hy Ho Hz)
    as [HsΓ [Hx [Ty [Tx [mdef_s [HTx [Hfs [Hly [Hrcv [Hargs [Hok Hret]]]]]]]]]]].
  split; auto. split; auto.
  pose proof Hc as Hc0. destruct Hc0 as [Hct [Hh _]].
  destruct (find_wf _ _ _ _ Hct Hf) as [Dc [HbD HwD]].
  destruct (wf_method_inv _ _ _ HwD) as [sΓb [rt [Htb [Hlt [Hnth [Hrt [_ HrcvC]]]]]]].
  assert (Hrt0 : r_type h ly = Some (rt_type o)) by (unfold r_type; rewrite Ho; auto).
  assert (Hbase : base_subtype CT (rctype (rt_type o)) (sctype Ty)).
  { unfold wf_r_typable in Hly. rewrite Hrt0 in Hly. tauto. }
  assert (Hag : agree_cls CT r (rctype (rt_type o))).
  { intros qb Hqb. pose proof (Hh ly (getObj_lt' _ _ _ Ho)) as Hwo.
    rewrite (wf_obj_iff _ _ _ _ Ho) in Hwo. destruct Hwo as [Hu _]. unfold wf_rtypeuse in Hu.
    rewrite Hqb in Hu. tauto. }
  destruct (override_chain _ _ _ Hbase Hct _ _ _ _ Hf Hfs Hag) as [Rrcv [Rpar Rret]].
  exists Tx, sΓb, rt. split; auto. split; auto. split; auto. split; auto. split; auto. split.
  - pose proof (Rpar h vals Hargs) as Hpar.
    destruct Hc as [_ [_ [[_ [[ι0 [Hi0 Hl0]] _]] _]]].
    split; auto. split; auto. split; [split; [simpl; lia|split]|].
    + exists ly. simpl. split; auto. eapply getObj_lt'; eauto.
    + simpl. constructor; auto. simpl. rewrite Ho. auto.
    + split; [eapply typing_wf_senv; eauto|]. split; [simpl; f_equal; symmetry; eapply Forall2_length'; eauto|].
      simpl. intros ι' qctx Hi' Hq' i Hi'' sqt Hn. inversion Hi'; subst ι'.
      unfold r_muttype in Hq'. rewrite Ho in Hq'. inversion Hq'; subst qctx.
      unfold runtime_getVal; simpl. destruct i as [|j].
      * simpl in Hn. inversion Hn; subst sqt. simpl. unfold wf_r_typable. rewrite Hrt0. split.
        -- rewrite HrcvC. exact HbD.
        -- apply Rrcv. exact Hrcv.
      * simpl in Hn. destruct (Forall2_nth_r _ _ _ _ _ Hpar Hn) as [v [Hv Hvt]]. simpl. rewrite Hv. exact Hvt.
  - intros h' v He Hv. apply Hret; auto.
Qed.

Lemma obj_field_typ : forall CT h l o f v1 Ty c,
  wf_heap CT h -> runtime_getObj h l = Some o -> wf_r_typable CT h l Ty c ->
  getVal (fields_map o) f = Some v1 ->
  exists fd, (forall fDef, FieldLookup CT (sctype Ty) f fDef -> fDef = fd) /\
             fld_ok CT h (rqtype (rt_type o)) v1 fd.
Proof.
  intros CT h l o f v1 Ty c Hh Ho Hty Hg.
  pose proof (Hh l (getObj_lt' _ _ _ Ho)) as Hw. rewrite (wf_obj_iff _ _ _ _ Ho) in Hw.
  destruct Hw as [_ [fds [Hcf [_ Hf2]]]].
  destruct (Forall2_nth_l _ _ _ _ _ Hf2 Hg) as [fd [Hfd Hok]].
  exists fd. split; auto. intros fDef Hl.
  assert (Hb : base_subtype CT (rctype (rt_type o)) (sctype Ty)).
  { unfold wf_r_typable, r_type in Hty. rewrite Ho in Hty. tauto. }
  pose proof (field_sub _ _ _ _ _ _ Hb Hcf Hl). congruence.
Qed.

Lemma expr_pres : forall CT sΓ rΓ h ι c mt e Te v, wf_r_config CT sΓ rΓ h ->
  get_this_var_mapping (vars rΓ) = Some ι -> r_muttype h ι = Some c ->
  expr_has_type CT sΓ mt e Te -> eval_expr CT rΓ h e v OK rΓ h -> vtyp CT h c v Te /\ vok h v.
Proof.
  intros CT sΓ rΓ h ι c mt e Te v Hc Hi Hm Ht He.
  inversion Ht; subst; inversion He; subst.
  - simpl; auto.
  - split; [eapply cfg_var; eauto| eapply cfg_vok; eauto].
  - pose proof (cfg_var _ _ _ _ _ _ _ _ _ Hc Hi Hm Hget_x Hval) as Hx. simpl in Hx.
    destruct Hc as [_ [Hh _]].
    destruct (obj_field_typ _ _ _ _ _ _ _ _ Hh Hobj Hx Hfield) as [fd [Heq Hok]].
    rewrite <- (Heq _ Hfld_def) in Hok.
    destruct v as [|l]; simpl; auto. simpl in Hok.
    destruct (runtime_getObj h l) eqn:El; [|tauto]. split; auto.
    destruct Hok as [rqt [Hr [Hb Hq]]]. unfold wf_r_typable. rewrite Hr. simpl. split; auto.
    unfold wf_r_typable, r_type in Hx. rewrite Hobj in Hx. destruct Hx as [_ Hqx].
    eapply fld_read_abs; eauto.
  - pose proof (cfg_var _ _ _ _ _ _ _ _ _ Hc Hi Hm Hget_x Hval) as Hx. simpl in Hx.
    destruct Hc as [_ [Hh _]].
    destruct (obj_field_typ _ _ _ _ _ _ _ _ Hh Hobj Hx Hfield) as [fd [Heq Hok]].
    rewrite <- (Heq _ Hfld_def) in Hok.
    destruct v as [|l]; simpl; auto. simpl in Hok.
    destruct (runtime_getObj h l) eqn:El; [|tauto]. split; auto.
    destruct Hok as [rqt [Hr [Hb Hq]]]. unfold wf_r_typable. rewrite Hr. simpl. split; auto.
    unfold wf_r_typable, r_type in Hx. rewrite Hobj in Hx. destruct Hx as [_ Hqx].
    eapply fld_read_ro; eauto.
Qed.

Lemma getObj_update_field : forall h l o f v l',
  runtime_getObj h l = Some o ->
  runtime_getObj (update_field h l f v) l' =
  if PeanoNat.Nat.eq_dec l l' then Some (set_fields_map o (update f v (fields_map o)))
  else runtime_getObj h l'.
Proof.
  intros h l o f v l' Ho. unfold update_field. rewrite Ho. unfold runtime_getObj in *.
  destruct (PeanoNat.Nat.eq_dec l l').
  - subst. apply nth_update_eq. eapply nth_error_lt; eauto.
  - apply nth_update_neq; auto.
Qed.

Lemma length_update_field : forall h l f v, length (update_field h l f v) = length h.
Proof. intros. unfold update_field. destruct (runtime_getObj h l); auto. apply length_update. Qed.

Lemma heap_fldwrite : forall CT h l o f vf v,
  wf_heap CT h -> runtime_getObj h l = Some o -> nth_error (fields_map o) f = Some vf ->
  (forall fds, CollectFields CT (rctype (rt_type o)) fds ->
     exists fd, nth_error fds f = Some fd /\ fld_ok CT h (rqtype (rt_type o)) v fd) ->
  wf_heap CT (update_field h l f v) /\ heap_ext h (update_field h l f v).
Proof.
  intros CT h l o f vf v Hh Ho Hf Hv.
  assert (He : heap_ext h (update_field h l f v)).
  { intros l' o' Ho'. rewrite (getObj_update_field _ _ _ _ _ l' Ho).
    destruct (PeanoNat.Nat.eq_dec l l'); simpl.
    - subst. rewrite Ho in Ho'. inversion Ho'; subst. eexists; split; reflexivity.
    - eauto. }
  split; auto. intros l' Hl'. rewrite length_update_field in Hl'.
  pose proof (Hh l' Hl') as Hw.
  destruct (getObj_lt _ _ Hl') as [o' Ho'].
  pose proof (getObj_update_field h l o f v l' Ho) as E.
  destruct (PeanoNat.Nat.eq_dec l l').
  - subst l'. rewrite Ho in Ho'. inversion Ho'; subst o'.
    rewrite (wf_obj_iff _ _ _ _ Ho) in Hw. rewrite (wf_obj_iff _ _ _ _ E). simpl.
    destruct Hw as [Hu [fds [Hcf [Hlen Hf2]]]]. split; auto. exists fds. split; auto.
    split; [rewrite length_update; auto|].
    destruct (Hv _ Hcf) as [fd [Hfd Hok]].
    eapply Forall2_update; [| exact Hfd| eapply fld_ok_ext; eauto].
    eapply Forall2_impl'; [exact Hf2|]. intros. eapply fld_ok_ext; eauto.
  - simpl in E. rewrite Ho' in E. eapply wf_obj_ext; [exact He| exact Ho'| exact E| reflexivity| reflexivity| exact Hw].
Qed.

Lemma heap_new : forall CT h o,
  wf_heap CT h ->
  wf_rtypeuse CT (rqtype (rt_type o)) (rctype (rt_type o)) ->
  (exists fds, CollectFields CT (rctype (rt_type o)) fds /\ length (fields_map o) = length fds /\
     Forall2 (fld_ok CT (h ++ [o]) (rqtype (rt_type o))) (fields_map o) fds) ->
  wf_heap CT (h ++ [o]) /\ heap_ext h (h ++ [o]).
Proof.
  intros CT h o Hh Hu Hf.
  assert (He : heap_ext h (h ++ [o])).
  { intros l o' Ho'. exists o'. split; auto. unfold runtime_getObj in *.
    rewrite nth_error_app1; auto. eapply nth_error_lt; eauto. }
  split; auto. intros l Hl. rewrite length_app in Hl. simpl in Hl.
  destruct (PeanoNat.Nat.lt_ge_cases l (length h)).
  - destruct (getObj_lt _ _ H) as [o' Ho'].
    assert (E : runtime_getObj (h ++ [o]) l = Some o').
    { unfold runtime_getObj in *. rewrite nth_error_app1; auto. }
    eapply wf_obj_ext; [exact He| exact Ho'| exact E| reflexivity| reflexivity| apply Hh; auto].
  - assert (l = length h) by lia. subst l.
    assert (E : runtime_getObj (h ++ [o]) (length h) = Some o).
    { unfold runtime_getObj. rewrite nth_error_app2; [lia|]. rewrite PeanoNat.Nat.sub_diag. reflexivity. }
    rewrite (wf_obj_iff _ _ _ _ E). split; auto.
Qed.

Lemma this_of_nth0 : forall rΓ l, runtime_getVal rΓ 0 = Some (Iot l) -> get_this_var_mapping (vars rΓ) = Some l.
Proof. intros rΓ l H. unfold runtime_getVal in H. destruct (vars rΓ); simpl in *; inversion H; auto. Qed.

Lemma fld_ok_write : forall CT h c Tx Ty l o v fieldT B,
  wf_r_typable CT h l Tx c -> runtime_getObj h l = Some o -> vtyp CT h c v Ty -> vok h v ->
  qualified_type_subtype CT Ty B -> sctype B = f_base_type (ftype fieldT) ->
  (forall rv, qualifier_typable_context rv (sqtype B) c -> sqtype B <> Lost ->
     qualifier_typable_heap rv (vpa_mutability_rec_fld (rqtype (rt_type o)) (mutability (ftype fieldT)))) ->
  fld_ok CT h (rqtype (rt_type o)) v fieldT.
Proof.
  intros CT h c Tx Ty l o [|ly] fieldT B Hx Ho Hv Hok Hs HB Hq; simpl in *; auto.
  destruct (runtime_getObj h ly) as [oy|] eqn:Ey; [|tauto].
  destruct (typable_sub_nl _ _ _ _ _ _ Hs Hv) as [Hv' Hnl].
  unfold wf_r_typable in Hv'. unfold r_type in *. rewrite Ey in Hv' |- *.
  eexists; split; [reflexivity|]. destruct Hv' as [Hb Hq']. rewrite HB in Hb. split; auto.
Qed.

Lemma fldwrite_ok : forall CT sΓ rΓ h mt x f y sΓ' loc_x o vf val_y,
  wf_r_config CT sΓ rΓ h -> stmt_typing CT sΓ mt (SFldWrite x f y) sΓ' ->
  runtime_getVal rΓ x = Some (Iot loc_x) -> runtime_getObj h loc_x = Some o ->
  getVal (fields_map o) f = Some vf -> runtime_getVal rΓ y = Some val_y ->
  sΓ' = sΓ /\ wf_heap CT (update_field h loc_x f val_y) /\ heap_ext h (update_field h loc_x f val_y).
Proof.
  intros CT sΓ rΓ h mt x f y sΓ' loc_x o vf val_y Hc Ht Hx Ho Hf Hy.
  destruct (cfg_ctx _ _ _ _ Hc) as [ι [c [Hi Hm]]].
  pose proof Hc as Hc0. destruct Hc0 as [_ [Hh _]].
  assert (Hrt : r_type h loc_x = Some (rt_type o)) by (unfold r_type; rewrite Ho; auto).
  inversion Ht; subst; split; auto;
  (pose proof (cfg_var _ _ _ _ _ _ _ _ _ Hc Hi Hm Hget_x Hx) as Htx; simpl in Htx;
   pose proof (cfg_var _ _ _ _ _ _ _ _ _ Hc Hi Hm Hget_y Hy) as Hty;
   pose proof (cfg_vok _ _ _ _ _ _ Hc Hy) as Hoky;
   assert (Hb : base_subtype CT (rctype (rt_type o)) (sctype Tx))
     by (unfold wf_r_typable in Htx; rewrite Hrt in Htx; tauto);
   assert (Hqx : qualifier_typable_context (rqtype (rt_type o)) (sqtype Tx) c)
     by (unfold wf_r_typable in Htx; rewrite Hrt in Htx; tauto);
   eapply heap_fldwrite; [exact Hh| exact Ho| exact Hf|];
   intros fds Hcf; exists fieldT; split; [eapply field_sub; eauto|];
   eapply fld_ok_write; [exact Htx| exact Ho| exact Hty| exact Hoky| exact Hsub| reflexivity|];
   simpl; intros rv Hq Hnl).
  - eapply fld_write_abs; eauto.
  - eapply fld_write_abs; eauto.
  - eapply fld_write_ro; eauto.
  - eapply fld_write_ro; eauto.
Qed.

Lemma new_ok : forall CT sΓ rΓ h mt x qc C ys sΓ' l1 qthisr vals,
  wf_r_config CT sΓ rΓ h -> stmt_typing CT sΓ mt (SNew x qc C ys) sΓ' ->
  runtime_getVal rΓ 0 = Some (Iot l1) -> runtime_lookup_list rΓ ys = Some vals ->
  r_muttype h l1 = Some qthisr ->
  let o := mkObj (mkruntime_type (vpa_mutability_object_creation qthisr qc) C) vals in
  wf_r_config CT sΓ' (set_vars rΓ (update x (Iot (dom h)) (vars rΓ))) (h ++ [o]) /\
  heap_ext h (h ++ [o]) /\ x <> 0.
Proof.
  intros CT sΓ rΓ h mt x qc C ys sΓ' l1 qthisr vals Hc Ht H0 Hys Hm o.
  pose proof (this_of_nth0 _ _ H0) as Hi.
  pose proof Hc as Hc0. destruct Hc0 as [Hct [Hh _]].
  inversion Ht; subst.
  destruct (ctor_info _ _ _ Hct Hconsig) as [HC [Hbound [fds [Hcf Hf2]]]].
  destruct (args_typ _ _ _ _ _ _ _ _ _ Hc Hi Hm Hys Hget_args) as [Hargs Hoks].
  set (qa := vpa_mutability_object_creation qthisr qc) in *.
  assert (Hag : vpa_mutability_runtime_bound_agree qa (cqualifier consig) = true) by (apply new_agree; auto).
  assert (Hv1 : Forall2 (fun v P => vtyp CT h qa v (vpa_mutability_constructor_param (cqualifier consig) P))
                  vals (cparams consig)).
  { eapply Forall2_compose; [exact Hargs| exact (Forall2_map_r _ _ _ _ Harg_sub)|].
    intros [|l] A P Hv Hs; simpl in *; auto.
    destruct (typable_sub_nl _ _ _ _ _ _ Hs Hv) as [Hv' Hnl].
    unfold wf_r_typable in *. destruct (r_type h l); [|tauto]. destruct Hv' as [Hb Hq]. simpl in *.
    split; auto. apply new_arg; auto. }
  assert (Hv2 : Forall2 (fld_ok CT h qa) vals fds).
  { eapply Forall2_compose; [exact Hv1| exact Hf2|].
    intros [|l] P fd Hv Hs; simpl in *; auto.
    pose proof (typable_sub _ _ _ _ _ _ Hs Hv) as Hv'.
    unfold wf_r_typable in Hv'. unfold r_type in *.
    destruct (runtime_getObj h l) as [ol|] eqn:El; [|tauto].
    eexists; split; [reflexivity|]. simpl in Hv'. destruct Hv' as [Hb Hq]. split; auto.
    eapply new_fld; eauto. }
  assert (He0 : heap_ext h (h ++ [o])).
  { intros l o' Ho'. exists o'. split; auto. unfold runtime_getObj in *.
    rewrite nth_error_app1; auto. eapply nth_error_lt; eauto. }
  destruct (heap_new CT h o Hh) as [Hh' He].
  - unfold wf_rtypeuse. simpl. rewrite Hbound. auto.
  - exists fds. simpl. split; auto. split; [eapply Forall2_length'; eauto|].
    eapply Forall2_impl'; [exact Hv2|]. intros. eapply fld_ok_ext; eauto.
  - split; [|split; auto].
    assert (Hc' : wf_r_config CT sΓ' rΓ (h ++ [o])) by (eapply cfg_heap; eauto).
    eapply cfg_update; eauto.
    + intros ι c' Hi' Hc''. rewrite Hi in Hi'. inversion Hi'; subst ι.
      rewrite (muttype_ext _ _ _ _ He Hm) in Hc''. inversion Hc''; subst c'.
      simpl. eapply typable_sub; [exact Hresult_sub|].
      unfold wf_r_typable, r_type, runtime_getObj. rewrite nth_error_app2; [lia|].
      rewrite PeanoNat.Nat.sub_diag. simpl. split.
      * apply base_refl. auto.
      * apply new_result.
    + simpl. unfold runtime_getObj. rewrite nth_error_app2; [lia|].
      rewrite PeanoNat.Nat.sub_diag. simpl. auto.
Qed.

Lemma nth0_set : forall rΓ x v, x <> 0 ->
  nth_error (vars (set_vars rΓ (update x v (vars rΓ)))) 0 = nth_error (vars rΓ) 0.
Proof. intros rΓ x v Hx. exact (nth_update_neq _ _ _ _ Hx). Qed.

Lemma pres_gen : forall CT rΓ h s res rΓ' h', eval_stmt CT rΓ h s res rΓ' h' -> res = OK ->
  forall sΓ mt sΓ', wf_r_config CT sΓ rΓ h -> stmt_typing CT sΓ mt s sΓ' ->
  wf_r_config CT sΓ' rΓ' h' /\ heap_ext h h' /\ nth_error (vars rΓ') 0 = nth_error (vars rΓ) 0.
Proof.
  intros CT rΓ h s res rΓ' h' Hev. induction Hev; intros Hres sΓ0 mt0 sΓ1 Hc Ht; try discriminate.
  - (* skip *)
    inversion Ht; subst. split; auto. split; auto. apply heap_ext_refl.
  - (* local *)
    inversion Ht; subst. split; [apply cfg_local; auto|]. split; [apply heap_ext_refl|].
    simpl. destruct Hc as [_ [_ [[Hd _] _]]]. destruct (vars rΓ); simpl in *; [lia|auto].
  - (* assign *)
    inversion Ht; subst. destruct (cfg_ctx _ _ _ _ Hc) as [ι [c [Hi Hm]]].
    destruct (expr_pres _ _ _ _ _ _ _ _ _ _ Hc Hi Hm Htype_e Heval) as [Hv Hok].
    split; [|split; [apply heap_ext_refl| apply nth0_set; auto]].
    eapply cfg_update; eauto. intros ι' c' Hi' Hm'. rewrite Hi in Hi'. inversion Hi'; subst ι'.
    rewrite Hm in Hm'. inversion Hm'; subst c'. eapply vtyp_sub; eauto.
  - (* field write *)
    unfold getVal in Hfield.
    destruct (fldwrite_ok _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Ht Hval_x Hobj Hfield Hval_y) as [-> [Hh' He]].
    subst h'. split; [eapply cfg_heap; eauto|]. split; auto.
  - (* new *)
    subst. destruct (new_ok _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Ht Hthis Hargs Hmut) as [Hc' [He Hx]].
    split; auto. split; auto. apply nth0_set; auto.
  - (* call *)
    destruct Hfind as [Hf Hmb]. subst.
    destruct (cfg_ctx _ _ _ _ Hc) as [ι [c [Hi Hm]]].
    destruct (call_setup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Ht Hi Hm Hval_y Hbase Hf Hargs)
      as [r [Hr [-> [Hx [Tx [sΓb [rt [HTx [Htb [Hlt [Hnth [Hsub [Hcb Hret]]]]]]]]]]]]].
    destruct (IHHev eq_refl _ _ _ Hcb Htb) as [Hcb' [He H0]].
    simpl in H0.
    assert (Hi'' : get_this_var_mapping (vars rΓ'') = Some ly).
    { destruct (vars rΓ''); simpl in *; inversion H0; auto. }
    assert (Hv : vtyp CT h' c retval Tx).
    { apply Hret; auto. eapply vtyp_sub; [exact Hsub|].
      eapply cfg_var; [exact Hcb'| exact Hi''| eapply muttype_ext; eauto| exact Hnth| exact Hretval]. }
    pose proof (cfg_vok _ _ _ _ _ _ Hcb' Hretval) as Hok.
    destruct Hcb' as [_ [Hh' _]].
    split; [|split; [auto| apply nth0_set; auto]].
    eapply cfg_update; [eapply cfg_heap; eauto| eauto| auto| |auto].
    intros ι' c' Hi' Hm'. rewrite Hi in Hi'. inversion Hi'; subst ι'.
    rewrite (muttype_ext _ _ _ _ He Hm) in Hm'. inversion Hm'; subst c'. exact Hv.
  - (* seq *)
    inversion Ht; subst.
    destruct (IHHev1 eq_refl _ _ _ Hc Htype1) as [Hc1 [He1 E1]].
    destruct (IHHev2 eq_refl _ _ _ Hc1 Htype2) as [Hc2 [He2 E2]].
    split; auto. split; [eapply heap_ext_trans; eauto| congruence].
Qed.
Theorem preservation_pico :
  forall CT sΓ mt rΓ h stmt rΓ' h' sΓ'
    (Hwf     : wf_r_config CT sΓ rΓ h)
    (Htyping : stmt_typing CT sΓ mt stmt sΓ')
    (Heval   : eval_stmt CT rΓ h stmt OK rΓ' h'),
    wf_r_config CT sΓ' rΓ' h'.
Proof.
  intros. exact (proj1 (pres_gen _ _ _ _ _ _ _ Heval eq_refl _ _ _ Hwf Htyping)).
Qed.

Lemma nomut_gen : forall CT rΓ h s res rΓ' h', eval_stmt CT rΓ h s res rΓ' h' -> res = MUTATIONEXP ->
  forall sΓ mt sΓ', wf_r_config CT sΓ rΓ h -> stmt_typing CT sΓ mt s sΓ' -> False.
Proof.
  intros CT rΓ h s res rΓ' h' Hev. induction Hev; intros Hres sΓ0 mt0 sΓ1 Hc Ht; try discriminate.
  - (* field write *)
    destruct (cfg_ctx _ _ _ _ Hc) as [ι [c [Hi Hm]]].
    assert (Hrt : r_type h loc_x = Some (rt_type o)) by (unfold r_type; rewrite Hobj; auto).
    destruct Hassign as [fd' [Hl' Ha']].
    inversion Ht; subst;
    (pose proof (cfg_var _ _ _ _ _ _ _ _ _ Hc Hi Hm Hget_x Hval_x) as Htx; simpl in Htx;
     unfold wf_r_typable in Htx; rewrite Hrt in Htx; destruct Htx as [Hb Hq];
     destruct Hassign_rel as [fd [Hl Ha]];
     inversion Hl' as [? ? fs' ? ? Hcf' Hg']; subst;
     pose proof (field_sub _ _ _ _ _ _ Hb Hcf' Hl) as Hn; unfold gget in Hg'; rewrite Hn in Hg';
     inversion Hg'; subst).
    + eapply no_mut_abs; eauto.
    + eapply no_mut_cs; eauto.
    + eapply no_mut_abs; eauto.
    + eapply no_mut_cs; eauto.
  - (* call body *)
    destruct Hfind as [Hf Hmb]. subst.
    destruct (cfg_ctx _ _ _ _ Hc) as [ι [c [Hi Hm]]].
    destruct (call_setup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Ht Hi Hm Hval_y Hbase Hf Hargs)
      as [r [Hr [_ [Hx [Tx [sΓb [rt [HTx [Htb [Hlt [Hnth [Hsub [Hcb Hret]]]]]]]]]]]]].
    eapply IHHev; eauto.
  - inversion Ht; subst. eapply IHHev; eauto.
  - inversion Ht; subst.
    destruct (pres_gen _ _ _ _ _ _ _ Hev1 eq_refl _ _ _ Hc Htype1) as [Hc1 _].
    eapply IHHev2; eauto.
Qed.

Theorem well_typed_no_mutation_exp :
  forall CT sΓ mt rΓ h stmt rΓ' h' sΓ'
    (Hwf : wf_r_config CT sΓ rΓ h)
    (Htyping : stmt_typing CT sΓ mt stmt sΓ')
    (Heval : eval_stmt CT rΓ h stmt MUTATIONEXP rΓ' h'),
    False.
Proof.
  intros. exact (nomut_gen _ _ _ _ _ _ _ Heval eq_refl _ _ _ Hwf Htyping).
Qed.
