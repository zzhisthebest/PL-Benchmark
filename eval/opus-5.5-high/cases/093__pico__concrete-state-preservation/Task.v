From Stdlib Require Import List.

From Stdlib Require String.

Import ListNotations.

Require Import Syntax Notations Helpers Typing Subtyping Bigstep ViewpointAdaptation Reachability ConcreteState.

From Stdlib Require Import Lia.

(* ---------- generic list lemmas ---------- *)

Lemma Forall2_nth_iff {A B} (P : A -> B -> Prop) (l1 : list A) (l2 : list B) :
  Forall2 P l1 l2 <->
  length l1 = length l2 /\
  (forall n a b, nth_error l1 n = Some a -> nth_error l2 n = Some b -> P a b).
Proof.
  revert l2; induction l1 as [|x l1 IH]; intros [|y l2]; simpl; split.
  - intros _; split; auto; intros [|n]; simpl; discriminate.
  - intros _; constructor.
  - intros H; inversion H.
  - intros [H _]; discriminate.
  - intros H; inversion H.
  - intros [H _]; discriminate.
  - intros H; inversion H; subst. apply IH in H5 as [Hl Hn]. split; [lia|].
    intros [|n] a b Ha Hb; simpl in *.
    + injection Ha; injection Hb; intros; subst; auto.
    + eauto.
  - intros [Hl Hn]. constructor.
    + apply (Hn 0); reflexivity.
    + apply IH. split; [lia|]. intros n a b Ha Hb. apply (Hn (S n)); auto.
Qed.

Lemma nth_error_some_lt {A} (l : list A) n x : nth_error l n = Some x -> n < length l.
Proof. intros H. apply nth_error_Some. rewrite H. discriminate. Qed.

Lemma lt_nth_error_some {A} (l : list A) n : n < length l -> exists x, nth_error l n = Some x.
Proof.
  intros H. destruct (nth_error l n) eqn:E; eauto.
  apply nth_error_None in E. lia.
Qed.

Lemma update_length {X} n (v : X) l : length (update n v l) = length l.
Proof.
  revert n; induction l as [|x l IH]; intros [|n]; simpl; auto.
Qed.

Lemma update_nth_same {X} n (v : X) l : n < length l -> nth_error (update n v l) n = Some v.
Proof.
  revert n; induction l as [|x l IH]; intros [|n] H; simpl in *; try lia; auto.
  apply IH. lia.
Qed.

Lemma update_nth_other {X} n m (v : X) l : m <> n -> nth_error (update n v l) m = nth_error l m.
Proof.
  revert n m; induction l as [|x l IH]; intros [|n] [|m] H; simpl; auto; try lia.
Qed.

Lemma mapM_Forall2 {A B} (f : A -> option B) l l' :
  mapM f l = Some l' -> Forall2 (fun x y => f x = Some y) l l'.
Proof.
  revert l'; induction l as [|x l IH]; intros l' H; simpl in H.
  - injection H; intros; subst; constructor.
  - destruct (f x) eqn:Ef; [|discriminate].
    destruct (mapM f l) eqn:Em; [|discriminate].
    injection H; intros; subst. constructor; auto.
Qed.

Lemma get_this_update : forall x v vs, x <> 0 ->
  get_this_var_mapping (update x v vs) = get_this_var_mapping vs.
Proof.
  intros [|x] v [|a vs] H; simpl; auto. lia.
Qed.

(* ---------- qualifier lemmas ---------- *)

Definition qsubb (a b : q) : bool :=
  match b with
  | RO => true
  | _ =>
    match a, b with
    | Bot, _ => true
    | Mut, Mut | Imm, Imm | RDM, RDM => true
    | _, _ => false
    end
  end.

Lemma qsub_b : forall a b, q_subtype a b -> qsubb a b = true.
Proof.
  intros a b H; destruct H as [x Hx | x | x]; destruct x; simpl; auto; exfalso; auto.
Qed.

Lemma qsub_b' : forall a b, qsubb a b = true -> q_subtype a b.
Proof.
  intros [] [] H; simpl in H; try discriminate;
  first [apply q_rd | apply q_bot | apply q_refl; discriminate].
Qed.

Definition agree := vpa_mutability_runtime_bound_agree.

Ltac qbrute :=
  repeat match goal with
         | H : q_subtype _ _ |- _ => apply qsub_b in H
         | |- q_subtype _ _ => apply qsub_b'
         end;
  repeat match goal with
         | x : q |- _ => destruct x
         | x : q_r |- _ => destruct x
         | x : q_c |- _ => destruct x
         | x : q_f |- _ => destruct x
         end;
  simpl in *; try discriminate; try tauto; try reflexivity.

Lemma Q1 : forall rv a b ctx, qualifier_typable_context rv a ctx -> q_subtype a b ->
  qualifier_typable_context rv b ctx.
Proof. intros; qbrute. Qed.

Lemma Q2 : forall ry qy ctx rv mf, qualifier_typable_context ry qy ctx ->
  qualifier_typable_heap rv (vpa_mutability_rec_fld ry mf) ->
  qualifier_typable_context rv (vpa_mutability_stype_fld_abstract_state qy mf) ctx.
Proof. intros; qbrute. Qed.

Lemma Q2' : forall ry qy ctx rv mf, qualifier_typable_context ry qy ctx ->
  qualifier_typable_heap rv (vpa_mutability_rec_fld ry mf) ->
  qualifier_typable_context rv (vpa_mutability_stype_fld_readonly_state qy mf) ctx.
Proof. intros; qbrute. Qed.

Lemma Q3 : forall rx qx ry qy ctx mf, qualifier_typable_context rx qx ctx ->
  qualifier_typable_context ry qy ctx ->
  q_subtype qy (vpa_mutability_stype_fld_abstract_state qx mf) ->
  qualifier_typable_heap ry (vpa_mutability_rec_fld rx mf).
Proof. intros; qbrute. Qed.

Lemma Q3' : forall rx qx ry qy ctx mf, qualifier_typable_context rx qx ctx ->
  qualifier_typable_context ry qy ctx ->
  q_subtype qy (vpa_mutability_stype_fld_readonly_state qx mf) ->
  qualifier_typable_heap ry (vpa_mutability_rec_fld rx mf).
Proof. intros; qbrute. Qed.

Lemma Q4 : forall ctx qc,
  qualifier_typable_context (vpa_mutability_object_creation ctx qc) (qc2q qc) ctx.
Proof. intros; qbrute. Qed.

Lemma Q5 : forall qc cq qP mf ctx rv qa,
  vpa_mutability_bound (qc2q qc) cq = qc2q qc ->
  q_subtype qa (vpa_mutability_qq_abstract_state (qc2q qc) qP) ->
  q_subtype (vpa_mutability_qq_abstract_state (qc2q cq) qP) (vpa_mutability_constructor_fld cq mf) ->
  qualifier_typable_context rv qa ctx ->
  qualifier_typable_heap rv (vpa_mutability_rec_fld (vpa_mutability_object_creation ctx qc) mf).
Proof. intros; qbrute. Qed.

Lemma Q6 : forall ry qy ctx qR, qualifier_typable_context ry qy ctx ->
  q_subtype qy (vpa_mutability_qq_abstract_state qy qR) ->
  qualifier_typable_context ry qR ry.
Proof. intros; qbrute. Qed.

Lemma Q6' : forall ry qy ctx qR, qualifier_typable_context ry qy ctx ->
  q_subtype qy (vpa_mutability_qq_readonly_state qy qR) ->
  qualifier_typable_context ry qR ry.
Proof. intros; qbrute. Qed.

Lemma Q6r : forall ry, qualifier_typable_context ry RDM ry.
Proof. intros; qbrute. Qed.

Lemma Q7 : forall rv qA qy qP ry ctx, qualifier_typable_context rv qA ctx ->
  q_subtype qA (vpa_mutability_qq_abstract_state qy qP) ->
  qualifier_typable_context ry qy ctx ->
  qualifier_typable_context rv qP ry.
Proof. intros; qbrute. Qed.

Lemma Q7' : forall rv qA qy qP ry ctx, qualifier_typable_context rv qA ctx ->
  q_subtype qA (vpa_mutability_qq_readonly_state qy qP) ->
  qualifier_typable_context ry qy ctx ->
  qualifier_typable_context rv qP ry.
Proof. intros; qbrute. Qed.

Lemma Q8 : forall rv qR ry qy ctx, qualifier_typable_context rv qR ry ->
  qualifier_typable_context ry qy ctx ->
  qualifier_typable_context rv (vpa_mutability_qq_abstract_state qy qR) ctx.
Proof. intros; qbrute. Qed.

Lemma Q8' : forall rv qR ry qy ctx, qualifier_typable_context rv qR ry ->
  qualifier_typable_context ry qy ctx ->
  qualifier_typable_context rv (vpa_mutability_qq_readonly_state qy qR) ctx.
Proof. intros; qbrute. Qed.

Lemma Q9a : forall rq qc rv q0, agree rq qc = true ->
  qualifier_typable_context rv q0 rq ->
  qualifier_typable_context rv (vpa_mutability_qq_abstract_state (qc2q qc) q0) rq.
Proof. unfold agree; intros; qbrute. Qed.

Lemma Q9b : forall rq qc rv q0, agree rq qc = true ->
  qualifier_typable_context rv (vpa_mutability_qq_abstract_state (qc2q qc) q0) rq ->
  qualifier_typable_context rv q0 rq.
Proof. unfold agree; intros; qbrute. Qed.

Lemma Q10 : forall r mf, qualifier_typable_heap r (vpa_mutability_rec_fld Imm_r mf) ->
  mf = RDM_f \/ mf = Imm_f -> r = Imm_r.
Proof. intros r mf H [-> | ->]; qbrute. Qed.

Lemma Q11 : forall r ctx, qualifier_typable_context r Mut ctx -> r = Mut_r.
Proof. intros; qbrute. Qed.

Lemma Q12 : forall rq qC qS, agree rq qC = true -> (qC = qS \/ qS = RDM_c) -> agree rq qS = true.
Proof. unfold agree; intros rq qC qS H [<- | ->]; qbrute. Qed.

Lemma Q13 : forall qc cq ctx, vpa_mutability_bound (qc2q qc) cq = qc2q qc ->
  agree (vpa_mutability_object_creation ctx qc) cq = true.
Proof. unfold agree; intros; qbrute. Qed.

Lemma Q14 : forall q0 a0, vpa_assignability_cs_ts q0 a0 = Assignable -> q0 = Mut.
Proof. intros [] []; simpl; congruence. Qed.

(* ---------- class table lemmas ---------- *)

Lemma q_subtype_trans : forall a b c, q_subtype a b -> q_subtype b c -> q_subtype a c.
Proof. intros; qbrute. Qed.

Lemma qts_parts : forall CT A B, qualified_type_subtype CT A B ->
  q_subtype (sqtype A) (sqtype B) /\ base_subtype CT (sctype A) (sctype B).
Proof.
  intros CT A B H; induction H.
  - auto.
  - destruct IHqualified_type_subtype1, IHqualified_type_subtype2; split;
      [eapply q_subtype_trans; eauto | eapply base_trans; eauto].
  - split; [apply q_refl; auto | apply base_refl; auto].
Qed.

Lemma find_class_lt : forall CT C def, find_class CT C = Some def -> C < dom CT.
Proof. intros CT C def H. eapply nth_error_some_lt; exact H. Qed.

Lemma lt_find_class : forall CT C, C < dom CT -> exists def, find_class CT C = Some def.
Proof. intros. apply lt_nth_error_some; auto. Qed.

Lemma CF_det : forall CT C fs1, CollectFields CT C fs1 -> forall fs2, CollectFields CT C fs2 -> fs1 = fs2.
Proof.
  intros CT C fs1 H; induction H; intros fs2 H2; inversion H2; subst; auto; try congruence.
  rewrite Hfind in Hfind0; injection Hfind0; intros; subst.
  rewrite Hsuper in Hsuper0; injection Hsuper0; intros; subst.
  f_equal. auto.
Qed.

Lemma CF_prefix : forall CT C D, base_subtype CT C D -> forall fsC, CollectFields CT C fsC ->
  exists fsD suf, CollectFields CT D fsD /\ fsC = fsD ++ suf.
Proof.
  intros CT C D H; induction H; intros fsC HC.
  - exists fsC, []. rewrite app_nil_r. auto.
  - destruct (IHbase_subtype1 _ HC) as [fsD [suf1 [HD ->]]].
    destruct (IHbase_subtype2 _ HD) as [fsE [suf2 [HE ->]]].
    exists fsE, (suf2 ++ suf1). rewrite app_assoc. auto.
  - unfold parent_lookup in Hparent.
    destruct (find_class CT C) as [def|] eqn:Ef; [|discriminate].
    inversion HC; subst; try congruence.
    rewrite Hfind in Ef; injection Ef; intros; subst.
    rewrite Hsuper in Hparent; injection Hparent; intros; subst.
    eauto.
Qed.

Lemma field_runtime : forall CT rc C f fdef fsR,
  base_subtype CT rc C -> CollectFields CT rc fsR -> FieldLookup CT C f fdef ->
  nth_error fsR f = Some fdef.
Proof.
  intros CT rc C f fdef fsR Hb Hcf Hfl. inversion Hfl; subst.
  destruct (CF_prefix _ _ _ Hb _ Hcf) as [fsD [suf [HD ->]]].
  pose proof (CF_det _ _ _ HD _ Hcf0); subst.
  unfold gget in Hget. rewrite nth_error_app1; auto. eapply nth_error_some_lt; eauto.
Qed.

Lemma wfct_class : forall CT C def, wf_class_table CT -> find_class CT C = Some def ->
  wf_class CT def /\ cname (signature def) = C.
Proof.
  intros CT C def Hwf Hf. destruct Hwf as [Hall [_ [_ Hname]]]. split; auto.
  rewrite Forall_forall in Hall. apply Hall. eapply nth_error_In. exact Hf.
Qed.

Lemma gget_method_spec : forall ms m mdef, gget_method ms m = Some mdef ->
  List.In mdef ms /\ mname (msignature mdef) = m.
Proof.
  intros ms m mdef H. unfold gget_method in H. apply find_some in H as [Hin Heq].
  split; auto. unfold eq_method_name in Heq. apply PeanoNat.Nat.eqb_eq. auto.
Qed.

Lemma method_def_wf : forall CT C def m mdef, wf_class_table CT -> find_class CT C = Some def ->
  gget_method (methods (body def)) m = Some mdef -> wf_method CT C mdef.
Proof.
  intros CT C def m mdef Hwf Hf Hg.
  destruct (wfct_class _ _ _ Hwf Hf) as [Hc Hn].
  apply gget_method_spec in Hg as [Hin _].
  inversion Hc; subst.
  - rewrite Hno_methods in Hin. destruct Hin.
  - destruct H as [_ [Hm _]]. rewrite Forall_forall in Hm. apply Hm. auto.
Qed.

Lemma FMN_det : forall CT C m m1, FindMethodWithName CT C m m1 ->
  forall m2, FindMethodWithName CT C m m2 -> m1 = m2.
Proof.
  intros CT C m m1 H; induction H; intros m2 H2; inversion H2; subst;
    rewrite Hfind in Hfind0; injection Hfind0; intros; subst; try congruence.
  rewrite Hsuper in Hsuper0; injection Hsuper0; intros; subst. auto.
Qed.

Lemma FMN_find : forall CT C m mdef, FindMethodWithName CT C m mdef ->
  exists def, find_class CT C = Some def.
Proof. intros CT C m mdef H; inversion H; eauto. Qed.

Lemma FMN_sub_exists : forall CT E D, base_subtype CT E D -> forall m mD,
  FindMethodWithName CT D m mD -> exists mE, FindMethodWithName CT E m mE.
Proof.
  intros CT E D H; induction H; intros m mD HD.
  - eauto.
  - destruct (IHbase_subtype2 _ _ HD) as [mE HE]. eauto.
  - destruct (lt_find_class _ _ Hdom_C) as [def Hf].
    unfold parent_lookup in Hparent. rewrite Hf in Hparent.
    destruct (gget_method (methods (body def)) m) as [mm|] eqn:Eg.
    + exists mm. eapply FOM_Here; eauto.
    + exists mD. eapply FOM_Super; eauto.
Qed.

Lemma FMN_def : forall CT C m mdef, wf_class_table CT -> FindMethodWithName CT C m mdef ->
  exists D, base_subtype CT C D /\ wf_method CT D mdef.
Proof.
  intros CT C m mdef Hwf H; induction H; subst.
  - exists C. split.
    + apply base_refl. eapply find_class_lt; eauto.
    + eapply method_def_wf; eauto.
  - destruct IHFindMethodWithName as [D [Hb Hm]]; auto.
    exists D. split; auto. eapply base_trans; [|exact Hb].
    destruct (FMN_find _ _ _ _ H) as [pd Hpd].
    apply base_extends; [eapply find_class_lt; eauto | eapply find_class_lt; eauto |].
    unfold parent_lookup. rewrite Hfind. auto.
Qed.

Definition Agree CT rq C := exists qc, bound CT C = Some qc /\ agree rq qc = true.

Lemma Agree_mono : forall CT C D, wf_class_table CT -> base_subtype CT C D ->
  forall rq, Agree CT rq C -> Agree CT rq D.
Proof.
  intros CT C D Hwf H; induction H; intros rq HA; auto.
  destruct (lt_find_class _ _ Hdom_C) as [def Hf].
  destruct (lt_find_class _ _ Hdom_D) as [defD HfD].
  unfold parent_lookup in Hparent. rewrite Hf in Hparent.
  destruct HA as [qc [Hb Ha]]. unfold bound in Hb. rewrite Hf in Hb. injection Hb; intros; subst.
  destruct (wfct_class _ _ _ Hwf Hf) as [Hc Hn].
  inversion Hc; subst.
  - congruence.
  - rewrite Hsuper in Hparent; injection Hparent; intros; subst.
    destruct H as [_ [_ [_ Hm]]].
    unfold Agree, bound in Hm |- *. rewrite HfD in Hm |- *.
    destruct Hm as [fs [_ [Hq _]]].
    eexists; split; [reflexivity|]. eapply Q12; eauto.
Qed.

(* ---------- value typing ---------- *)

Definition val_ok CT h ctx v T : Prop :=
  match v with
  | Null_a => True
  | Iot loc => wf_r_typable CT h loc T ctx
  end.

Lemma val_ok_sub : forall CT h ctx v A B, val_ok CT h ctx v A ->
  qualified_type_subtype CT A B -> val_ok CT h ctx v B.
Proof.
  intros CT h ctx [|loc] A B H Hs; simpl in *; auto.
  apply qts_parts in Hs as [Hq Hb].
  unfold wf_r_typable in *. destruct (r_type h loc); [|contradiction].
  destruct H; split; [eapply base_trans; eauto | eapply Q1; eauto].
Qed.

Lemma val_ok_ovr_a : forall CT h rq qc v T, agree rq qc = true ->
  val_ok CT h rq v T -> val_ok CT h rq v (vpa_mutability_override qc T).
Proof.
  intros CT h rq qc [|loc] T Ha H; simpl in *; auto.
  unfold wf_r_typable in *. destruct (r_type h loc); [|contradiction].
  destruct H; split; simpl; auto. eapply Q9a; eauto.
Qed.

Lemma val_ok_ovr_b : forall CT h rq qc v T, agree rq qc = true ->
  val_ok CT h rq v (vpa_mutability_override qc T) -> val_ok CT h rq v T.
Proof.
  intros CT h rq qc [|loc] T Ha H; simpl in *; auto.
  unfold wf_r_typable in *. destruct (r_type h loc); [|contradiction].
  destruct H; split; simpl in *; auto. eapply Q9b; eauto.
Qed.

Definition Transfer CT rq (mC mD : method_def) : Prop :=
  mscope (msignature mC) = mscope (msignature mD) /\
  (forall rv, qualifier_typable_context rv (sqtype (mreceiver (msignature mD))) rq ->
              qualifier_typable_context rv (sqtype (mreceiver (msignature mC))) rq) /\
  (forall h vs, Forall2 (fun v T => val_ok CT h rq v T) vs (mparams (msignature mD)) ->
                Forall2 (fun v T => val_ok CT h rq v T) vs (mparams (msignature mC))) /\
  (forall h v, val_ok CT h rq v (mret (msignature mC)) -> val_ok CT h rq v (mret (msignature mD))).

Lemma Transfer_refl : forall CT rq m, Transfer CT rq m m.
Proof. intros; repeat split; auto. Qed.

Lemma Transfer_trans : forall CT rq m1 m2 m3, Transfer CT rq m1 m2 -> Transfer CT rq m2 m3 ->
  Transfer CT rq m1 m3.
Proof.
  intros CT rq m1 m2 m3 [A1 [B1 [C1 D1]]] [A2 [B2 [C2 D2]]].
  repeat split; auto; congruence.
Qed.

Lemma Transfer_override : forall CT rq qc mC mD, agree rq qc = true ->
  method_override_compatible CT qc (msignature mC) (msignature mD) -> Transfer CT rq mC mD.
Proof.
  intros CT rq qc mC mD Ha [_ [Hsc [Hret [Hpar Hrcv]]]].
  repeat split; auto.
  - intros rv H. eapply Q1; [|exact Hrcv]. simpl. eapply Q9a; eauto.
  - intros h vs H.
    apply Forall2_nth_iff in H as [Hl Hn]. apply Forall2_nth_iff in Hpar as [Hl2 Hn2].
    apply Forall2_nth_iff. split; [congruence|].
    intros n v T Hv HT.
    destruct (lt_nth_error_some (mparams (msignature mD)) n) as [Td HTd].
    { rewrite Hl2. eapply nth_error_some_lt; eauto. }
    eapply val_ok_sub; [|eapply Hn2; eauto].
    eapply val_ok_ovr_a; eauto.
  - intros h v H. eapply val_ok_ovr_b; eauto. eapply val_ok_sub; eauto.
Qed.

Lemma chain : forall CT, wf_class_table CT -> forall C D, base_subtype CT C D ->
  forall m mC mD rq, FindMethodWithName CT C m mC -> FindMethodWithName CT D m mD ->
  Agree CT rq C -> Transfer CT rq mC mD.
Proof.
  intros CT Hwf C D H; induction H; intros m mC mD rq HC HD HA.
  - rewrite (FMN_det _ _ _ _ HC _ HD). apply Transfer_refl.
  - destruct (FMN_sub_exists _ _ _ H0 _ _ HD) as [mE HE].
    eapply Transfer_trans; [eapply IHbase_subtype1; eauto|].
    eapply IHbase_subtype2; eauto. eapply Agree_mono; eauto.
  - destruct HA as [qc [Hb Ha]].
    unfold parent_lookup in Hparent.
    inversion HC; subst.
    + rewrite Hfind in Hparent.
      pose proof (method_def_wf _ _ _ _ _ Hwf Hfind Hget_method) as Hm.
      apply gget_method_spec in Hget_method as [_ Hname].
      unfold wf_method in Hm. cbv zeta in Hm.
      destruct Hm as [_ [sG' [rt [_ [_ [_ [_ [Hov _]]]]]]]].
      eapply Transfer_override; eauto.
      eapply Hov; eauto. rewrite Hname. auto.
    + rewrite Hfind in Hparent. rewrite Hsuper in Hparent. injection Hparent; intros; subst.
      rewrite (FMN_det _ _ _ _ Hparent_fmn _ HD). apply Transfer_refl.
Qed.

(* ---------- heap lemmas ---------- *)

Definition heap_ext (h h' : heap) : Prop :=
  forall ι o, runtime_getObj h ι = Some o ->
    exists fs, runtime_getObj h' ι = Some (mkObj (rt_type o) fs).

Definition imm_pres (h h' : heap) : Prop :=
  forall ι o, runtime_getObj h ι = Some o -> rqtype (rt_type o) = Imm_r ->
    runtime_getObj h' ι = Some o.

Lemma heap_ext_refl : forall h, heap_ext h h.
Proof. intros h ι [rt fs] H. eauto. Qed.

Lemma heap_ext_trans : forall h1 h2 h3, heap_ext h1 h2 -> heap_ext h2 h3 -> heap_ext h1 h3.
Proof.
  intros h1 h2 h3 H12 H23 ι o H. destruct (H12 _ _ H) as [fs Hfs].
  destruct (H23 _ _ Hfs) as [fs' Hfs']. eauto.
Qed.

Lemma imm_pres_refl : forall h, imm_pres h h.
Proof. intros h ι o H _. auto. Qed.

Lemma imm_pres_trans : forall h1 h2 h3, imm_pres h1 h2 -> imm_pres h2 h3 -> imm_pres h1 h3.
Proof. intros h1 h2 h3 H12 H23 ι o H Hi. eauto. Qed.

Lemma heap_ext_lt : forall h h' ι, heap_ext h h' -> ι < dom h -> ι < dom h'.
Proof.
  intros h h' ι He Hl. destruct (lt_nth_error_some h ι Hl) as [o Ho].
  destruct (He _ _ Ho) as [fs Hfs]. eapply nth_error_some_lt; eauto.
Qed.

Lemma r_type_ext : forall h h' ι rt, heap_ext h h' -> r_type h ι = Some rt -> r_type h' ι = Some rt.
Proof.
  intros h h' ι rt He H. unfold r_type in *. destruct (runtime_getObj h ι) as [o|] eqn:E; [|discriminate].
  destruct (He _ _ E) as [fs Hfs]. rewrite Hfs. auto.
Qed.

Lemma r_muttype_ext : forall h h' ι rq, heap_ext h h' -> r_muttype h ι = Some rq -> r_muttype h' ι = Some rq.
Proof.
  intros h h' ι rq He H. unfold r_muttype in *. destruct (runtime_getObj h ι) as [o|] eqn:E; [|discriminate].
  destruct (He _ _ E) as [fs Hfs]. rewrite Hfs. auto.
Qed.

Lemma val_ok_ext : forall CT h h' ctx v T, heap_ext h h' -> val_ok CT h ctx v T -> val_ok CT h' ctx v T.
Proof.
  intros CT h h' ctx [|loc] T He H; simpl in *; auto.
  unfold wf_r_typable in *. destruct (r_type h loc) eqn:E; [|contradiction].
  rewrite (r_type_ext _ _ _ _ He E). auto.
Qed.

Definition val_exists (h : heap) (v : value) : Prop :=
  match v with
  | Null_a => True
  | Iot loc => match runtime_getObj h loc with None => False | Some _ => True end
  end.

Lemma val_exists_ext : forall h h' v, heap_ext h h' -> val_exists h v -> val_exists h' v.
Proof.
  intros h h' [|loc] He H; simpl in *; auto.
  destruct (runtime_getObj h loc) eqn:E; [|contradiction].
  destruct (He _ _ E) as [fs Hfs]. rewrite Hfs. auto.
Qed.

Lemma val_ok_exists : forall CT h ctx v T, val_ok CT h ctx v T -> val_exists h v.
Proof.
  intros CT h ctx [|loc] T H; simpl in *; auto.
  unfold wf_r_typable, r_type in H. destruct (runtime_getObj h loc); auto.
Qed.

Lemma wf_renv_iff : forall CT rΓ h, wf_renv CT rΓ h <->
  dom (vars rΓ) > 0 /\ (exists iot, get_this_var_mapping (vars rΓ) = Some iot /\ iot < dom h) /\
  Forall (val_exists h) (vars rΓ).
Proof. intros. unfold wf_renv. reflexivity. Qed.

Lemma wf_renv_ext : forall CT rΓ h h', heap_ext h h' -> wf_renv CT rΓ h -> wf_renv CT rΓ h'.
Proof.
  intros CT rΓ h h' He H. apply (proj1 (wf_renv_iff _ _ _)) in H; apply (proj2 (wf_renv_iff _ _ _)). destruct H as [H1 [[iot [H2 H3]] H4]].
  split; auto. split.
  - exists iot. split; auto. eapply heap_ext_lt; eauto.
  - eapply Forall_impl; [|exact H4]. intros. eapply val_exists_ext; eauto.
Qed.

Definition fld_ok CT (h : heap) (o : Obj) (v : value) (fdef : field_def) : Prop :=
  match v with
  | Null_a => True
  | Iot loc =>
    match runtime_getObj h loc with
    | Some _ =>
      exists rqt, r_type h loc = Some rqt /\
      base_subtype CT (rctype rqt) (f_base_type (ftype fdef)) /\
      qualifier_typable_heap (rqtype rqt) (vpa_mutability_rec_fld (rqtype (rt_type o)) (mutability (ftype fdef)))
    | None => False
    end
  end.

Lemma wf_obj_iff : forall CT h ι, wf_obj CT h ι <->
  exists o, runtime_getObj h ι = Some o /\
    wf_rtypeuse CT (rqtype (rt_type o)) (rctype (rt_type o)) /\
    exists fds, CollectFields CT (rctype (rt_type o)) fds /\
      length (fields_map o) = length fds /\ Forall2 (fld_ok CT h o) (fields_map o) fds.
Proof.
  intros. unfold wf_obj. destruct (runtime_getObj h ι) as [o|]; split.
  - intros H. exists o. split; auto.
  - intros [o' [E H]]. injection E; intros; subst. exact H.
  - intros [].
  - intros [o [E _]]; discriminate.
Qed.

Lemma fld_ok_ext : forall CT h h' o o' v fd, heap_ext h h' -> rt_type o' = rt_type o ->
  fld_ok CT h o v fd -> fld_ok CT h' o' v fd.
Proof.
  intros CT h h' o o' [|loc] fd He Ho H; simpl in *; auto.
  destruct (runtime_getObj h loc) as [ol|] eqn:E; [|contradiction].
  destruct (He _ _ E) as [fs Hfs]. rewrite Hfs. rewrite Ho.
  destruct H as [rqt [Hr Hrest]]. exists rqt. split; auto.
  unfold r_type in *. rewrite E in Hr. rewrite Hfs. auto.
Qed.

Lemma wf_obj_ext : forall CT h h' ι, heap_ext h h' -> runtime_getObj h' ι = runtime_getObj h ι ->
  wf_obj CT h ι -> wf_obj CT h' ι.
Proof.
  intros CT h h' ι He Hs H. apply (proj1 (wf_obj_iff _ _ _)) in H; apply (proj2 (wf_obj_iff _ _ _)).
  destruct H as [o [Ho [Hrt [fds [Hcf [Hl Hf]]]]]].
  exists o. split; [congruence|]. split; auto. exists fds. split; auto. split; auto.
  eapply Forall2_impl; [|exact Hf]. intros. eapply fld_ok_ext; eauto.
Qed.

Lemma update_nth_cases {X} : forall n (v : X) l m a, nth_error (update n v l) m = Some a ->
  (m = n /\ a = v) \/ (m <> n /\ nth_error l m = Some a).
Proof.
  intros n v l m a H. destruct (PeanoNat.Nat.eq_dec m n) as [->|Hne].
  - left. split; auto.
    assert (Hl : n < length l) by (rewrite <- (update_length n v l); eapply nth_error_some_lt; eauto).
    rewrite (update_nth_same n v l Hl) in H. congruence.
  - right. split; auto. rewrite update_nth_other in H; auto.
Qed.

Lemma getObj_update_field_same : forall h lx f v o, runtime_getObj h lx = Some o ->
  runtime_getObj (update_field h lx f v) lx = Some (mkObj (rt_type o) (update f v (fields_map o))).
Proof.
  intros h lx f v o H. unfold update_field. rewrite H.
  unfold runtime_getObj in *. rewrite update_nth_same; auto. eapply nth_error_some_lt; eauto.
Qed.

Lemma getObj_update_field_other : forall h lx f v ι, ι <> lx ->
  runtime_getObj (update_field h lx f v) ι = runtime_getObj h ι.
Proof.
  intros h lx f v ι Hne. unfold update_field.
  destruct (runtime_getObj h lx); auto. unfold runtime_getObj. apply update_nth_other; auto.
Qed.

Lemma heap_ext_update_field : forall h lx f v, heap_ext h (update_field h lx f v).
Proof.
  intros h lx f v ι o H. destruct (PeanoNat.Nat.eq_dec ι lx) as [->|Hne].
  - erewrite getObj_update_field_same; eauto.
  - rewrite getObj_update_field_other; auto. destruct o; eauto.
Qed.

Lemma length_update_field : forall h lx f v, length (update_field h lx f v) = length h.
Proof. intros. unfold update_field. destruct (runtime_getObj h lx); auto. apply update_length. Qed.

Lemma wf_heap_update_field : forall CT h lx f v o, wf_heap CT h -> runtime_getObj h lx = Some o ->
  (forall fds fd, CollectFields CT (rctype (rt_type o)) fds -> nth_error fds f = Some fd -> fld_ok CT h o v fd) ->
  wf_heap CT (update_field h lx f v).
Proof.
  intros CT h lx f v o Hwf Ho Hv ι Hι. rewrite length_update_field in Hι.
  pose proof (heap_ext_update_field h lx f v) as He.
  destruct (PeanoNat.Nat.eq_dec ι lx) as [->|Hne].
  - pose proof (Hwf lx Hι) as Hw. apply (proj1 (wf_obj_iff _ _ _)) in Hw; apply (proj2 (wf_obj_iff _ _ _)).
    destruct Hw as [o' [Ho' [Hrt [fds [Hcf [Hl Hf]]]]]]. rewrite Ho in Ho'. injection Ho'; intros; subst o'.
    eexists. split; [eapply getObj_update_field_same; eauto|]. simpl. split; auto.
    exists fds. split; auto. split; [rewrite update_length; auto|].
    apply Forall2_nth_iff in Hf as [Hl' Hn]. apply Forall2_nth_iff. split; [rewrite update_length; auto|].
    intros n a b Ha Hb. apply update_nth_cases in Ha as [[-> ->]|[_ Ha]].
    + eapply fld_ok_ext; [exact He| |eapply Hv; eauto]. reflexivity.
    + eapply fld_ok_ext; [exact He| |eapply Hn; eauto]. reflexivity.
  - eapply wf_obj_ext; eauto. apply getObj_update_field_other; auto.
Qed.

Lemma imm_pres_update_field : forall h lx f v o, runtime_getObj h lx = Some o ->
  rqtype (rt_type o) = Mut_r -> imm_pres h (update_field h lx f v).
Proof.
  intros h lx f v o Ho Hm ι o' H Hi. destruct (PeanoNat.Nat.eq_dec ι lx) as [->|Hne].
  - rewrite Ho in H. injection H; intros; subst. congruence.
  - rewrite getObj_update_field_other; auto.
Qed.

Lemma getObj_app_old : forall (h : heap) o ι, ι < dom h -> runtime_getObj (h ++ [o]) ι = runtime_getObj h ι.
Proof. intros. unfold runtime_getObj. apply nth_error_app1. auto. Qed.

Lemma getObj_app_new : forall (h : heap) o, runtime_getObj (h ++ [o]) (dom h) = Some o.
Proof.
  intros. unfold runtime_getObj. rewrite nth_error_app2; auto. rewrite PeanoNat.Nat.sub_diag. reflexivity.
Qed.

Lemma heap_ext_app : forall h o, heap_ext h (h ++ [o]).
Proof.
  intros h o ι o0 H. rewrite (getObj_app_old h o ι ltac:(eapply nth_error_some_lt; eauto)). destruct o0; eauto.
Qed.

Lemma imm_pres_app : forall h o, imm_pres h (h ++ [o]).
Proof. intros h o ι o' H _. rewrite getObj_app_old; auto. eapply nth_error_some_lt; eauto. Qed.

Lemma wf_heap_app : forall CT h o, wf_heap CT h -> wf_obj CT (h ++ [o]) (dom h) -> wf_heap CT (h ++ [o]).
Proof.
  intros CT h o Hwf Hn ι Hι. rewrite length_app in Hι. simpl in Hι.
  destruct (PeanoNat.Nat.eq_dec ι (dom h)) as [->|Hne]; auto.
  eapply wf_obj_ext; [apply heap_ext_app| |apply Hwf; lia]. apply getObj_app_old. lia.
Qed.

(* ---------- configuration lemmas ---------- *)

Definition env_typed CT (sΓ : s_env) (rΓ : r_env) h ctx : Prop :=
  forall i T, nth_error sΓ i = Some T -> exists v, nth_error (vars rΓ) i = Some v /\ val_ok CT h ctx v T.

Lemma config_intro : forall CT sΓ rΓ h, wf_class_table CT -> wf_heap CT h -> wf_renv CT rΓ h ->
  wf_senv CT sΓ -> length sΓ = length (vars rΓ) ->
  (forall ι ctx, get_this_var_mapping (vars rΓ) = Some ι -> r_muttype h ι = Some ctx ->
     env_typed CT sΓ rΓ h ctx) ->
  wf_r_config CT sΓ rΓ h.
Proof.
  intros CT sΓ rΓ h H1 H2 H3 H4 H5 H6. unfold wf_r_config. repeat (split; auto).
  intros ι ctx Ht Hm i Hi sqt Hn. destruct (H6 _ _ Ht Hm _ _ Hn) as [v [Hv Hok]].
  unfold runtime_getVal. rewrite Hv. destruct v; simpl in Hok; auto.
Qed.

Lemma config_elim : forall CT sΓ rΓ h ι ctx, wf_r_config CT sΓ rΓ h ->
  get_this_var_mapping (vars rΓ) = Some ι -> r_muttype h ι = Some ctx -> env_typed CT sΓ rΓ h ctx.
Proof.
  intros CT sΓ rΓ h ι ctx [_ [_ [_ [_ [Hlen Hty]]]]] Ht Hm i T Hn.
  pose proof (nth_error_some_lt _ _ _ Hn) as Hi.
  specialize (Hty _ _ Ht Hm _ Hi _ Hn). unfold runtime_getVal in Hty.
  destruct (nth_error (vars rΓ) i) as [[|loc]|]; [| |contradiction]; eexists; split; eauto; simpl; auto.
Qed.

Lemma config_ctx : forall CT sΓ rΓ h, wf_r_config CT sΓ rΓ h ->
  exists ι ctx, get_this_var_mapping (vars rΓ) = Some ι /\ r_muttype h ι = Some ctx.
Proof.
  intros CT sΓ rΓ h [_ [_ [Hr _]]]. destruct Hr as [_ [[iot [Ht Hl]] _]].
  destruct (lt_nth_error_some h iot Hl) as [o Ho].
  exists iot, (rqtype (rt_type o)). split; auto. unfold r_muttype, runtime_getObj. rewrite Ho. auto.
Qed.

Lemma stmt_typing_wf : forall CT sΓ mt s sΓ', stmt_typing CT sΓ mt s sΓ' -> wf_senv CT sΓ.
Proof. intros CT sΓ mt s sΓ' H; inversion H; auto. Qed.

(* ---------- configuration manipulation ---------- *)

Lemma Forall_update {X} (P : X -> Prop) : forall n v l, Forall P l -> P v -> Forall P (update n v l).
Proof.
  intros n v l; revert n; induction l as [|a l IH]; intros [|n] H Hv; simpl; auto;
    inversion H; subst; constructor; auto.
Qed.

Lemma config_heap_ext : forall CT sΓ rΓ h h', wf_r_config CT sΓ rΓ h -> heap_ext h h' ->
  wf_heap CT h' -> wf_r_config CT sΓ rΓ h'.
Proof.
  intros CT sΓ rΓ h h' Hc He Hh.
  destruct (config_ctx _ _ _ _ Hc) as [ι0 [ctx0 [Ht0 Hm0]]].
  pose proof Hc as [Hct [_ [Hr [Hs [Hl _]]]]].
  apply config_intro; auto.
  - eapply wf_renv_ext; eauto.
  - intros ι ctx Ht Hm. rewrite Ht0 in Ht. injection Ht; intros; subst.
    rewrite (r_muttype_ext _ _ _ _ He Hm0) in Hm. injection Hm; intros; subst.
    intros i T Hn. destruct (config_elim _ _ _ _ _ _ Hc Ht0 Hm0 _ _ Hn) as [v [Hv Hok]].
    exists v. split; auto. eapply val_ok_ext; eauto.
Qed.

Lemma config_update : forall CT sΓ rΓ h x v Tx, wf_r_config CT sΓ rΓ h -> x <> 0 ->
  static_getType sΓ x = Some Tx ->
  (forall ι ctx, get_this_var_mapping (vars rΓ) = Some ι -> r_muttype h ι = Some ctx ->
     val_ok CT h ctx v Tx) ->
  wf_r_config CT sΓ (set_vars rΓ (update x v (vars rΓ))) h.
Proof.
  intros CT sΓ rΓ h x v Tx Hc Hx HTx Hv. unfold static_getType in HTx.
  destruct (config_ctx _ _ _ _ Hc) as [ι0 [ctx0 [Ht0 Hm0]]].
  pose proof Hc as [Hct [Hh [Hr [Hs [Hl _]]]]].
  apply config_intro; simpl; auto.
  - apply (proj1 (wf_renv_iff _ _ _)) in Hr; apply (proj2 (wf_renv_iff _ _ _)). simpl.
    destruct Hr as [H1 [H2 H3]]. rewrite update_length (get_this_update _ _ _ Hx). split; auto. split; auto.
    apply Forall_update; auto. eapply val_ok_exists. eapply Hv; eauto.
  - rewrite update_length. auto.
  - intros ι ctx Ht Hm. rewrite (get_this_update _ _ _ Hx) in Ht.
    rewrite Ht0 in Ht. injection Ht; intros; subst. rewrite Hm0 in Hm. injection Hm; intros; subst.
    intros i T Hn. destruct (PeanoNat.Nat.eq_dec i x) as [->|Hne].
    + exists v. rewrite HTx in Hn. injection Hn; intros; subst. split; eauto.
      apply update_nth_same. rewrite <- Hl. eapply nth_error_some_lt; eauto.
    + rewrite update_nth_other; auto. eapply config_elim; eauto.
Qed.

Lemma getVal_config : forall CT sΓ rΓ h ι ctx z v T, wf_r_config CT sΓ rΓ h ->
  get_this_var_mapping (vars rΓ) = Some ι -> r_muttype h ι = Some ctx ->
  runtime_getVal rΓ z = Some v -> static_getType sΓ z = Some T -> val_ok CT h ctx v T.
Proof.
  intros CT sΓ rΓ h ι ctx z v T Hc Ht Hm Hv HT.
  destruct (config_elim _ _ _ _ _ _ Hc Ht Hm _ _ HT) as [v' [Hv' Hok]].
  unfold runtime_getVal in Hv. congruence.
Qed.

(* ---------- expressions ---------- *)

Lemma field_read : forall CT h ctx loc T f fDef o v1 vq,
  (forall ry qy ctx rv mf, qualifier_typable_context ry qy ctx ->
     qualifier_typable_heap rv (vpa_mutability_rec_fld ry mf) ->
     qualifier_typable_context rv (vq qy mf) ctx) ->
  wf_heap CT h -> val_ok CT h ctx (Iot loc) T -> sf_def_rel CT (sctype T) f fDef ->
  runtime_getObj h loc = Some o -> getVal (fields_map o) f = Some v1 ->
  val_ok CT h ctx v1 (Build_qualified_type (vq (sqtype T) (mutability (ftype fDef))) (f_base_type (ftype fDef))).
Proof.
  intros CT h ctx loc T f fDef o v1 vq Hvq Hh Hok Hfd Ho Hv1.
  simpl in Hok. unfold wf_r_typable, r_type in Hok. rewrite Ho in Hok. destruct Hok as [Hb Hq].
  assert (Hlt : loc < dom h) by (eapply nth_error_some_lt; eauto).
  pose proof (Hh loc Hlt) as Hw. apply (proj1 (wf_obj_iff _ _ _)) in Hw.
  destruct Hw as [o' [Ho' [_ [fds [Hcf [_ Hf]]]]]]. rewrite Ho in Ho'. injection Ho'; intros; subst o'.
  pose proof (field_runtime _ _ _ _ _ _ Hb Hcf Hfd) as Hnth.
  apply Forall2_nth_iff in Hf as [_ Hn]. specialize (Hn _ _ _ Hv1 Hnth).
  destruct v1 as [|l1]; simpl; auto. simpl in Hn.
  destruct (runtime_getObj h l1) eqn:E1; [|contradiction].
  destruct Hn as [rqt [Hr [Hb1 Hq1]]]. unfold wf_r_typable. rewrite Hr. simpl. split; auto.
  eapply Hvq; eauto.
Qed.

Lemma expr_ok : forall CT sΓ rΓ h ι ctx mt e T v, wf_r_config CT sΓ rΓ h ->
  get_this_var_mapping (vars rΓ) = Some ι -> r_muttype h ι = Some ctx ->
  expr_has_type CT sΓ mt e T -> eval_expr CT rΓ h e v OK rΓ h -> val_ok CT h ctx v T.
Proof.
  intros CT sΓ rΓ h ι ctx mt e T v Hc Ht Hm Hty Hev.
  pose proof Hc as [_ [Hh _]].
  inversion Hty; subst; inversion Hev; subst.
  - simpl; auto.
  - eapply getVal_config; eauto.
  - eapply field_read; eauto; [exact Q2|]. eapply getVal_config; eauto.
  - eapply field_read; eauto; [exact Q2'|]. eapply getVal_config; eauto.
Qed.

(* ---------- field write ---------- *)

Lemma fldwrite_case : forall CT sΓ rΓ h x f y loc_x o val_y Tx Ty fieldT vq,
  (forall rx qx ry qy ctx mf, qualifier_typable_context rx qx ctx ->
     qualifier_typable_context ry qy ctx -> q_subtype qy (vq qx mf) ->
     qualifier_typable_heap ry (vpa_mutability_rec_fld rx mf)) ->
  wf_r_config CT sΓ rΓ h ->
  runtime_getVal rΓ x = Some (Iot loc_x) -> runtime_getObj h loc_x = Some o ->
  runtime_getVal rΓ y = Some val_y ->
  static_getType sΓ x = Some Tx -> static_getType sΓ y = Some Ty ->
  sf_def_rel CT (sctype Tx) f fieldT ->
  qualified_type_subtype CT Ty
    (Build_qualified_type (vq (sqtype Tx) (mutability (ftype fieldT))) (f_base_type (ftype fieldT))) ->
  wf_r_config CT sΓ rΓ (update_field h loc_x f val_y) /\ heap_ext h (update_field h loc_x f val_y) /\
  (sqtype Tx = Mut -> imm_pres h (update_field h loc_x f val_y)).
Proof.
  intros CT sΓ rΓ h x f y loc_x o val_y Tx Ty fieldT vq Hvq Hc Hx Ho Hy HTx HTy Hfd Hsub.
  destruct (config_ctx _ _ _ _ Hc) as [ι [ctx [Ht Hm]]].
  pose proof Hc as [_ [Hh _]].
  pose proof (getVal_config _ _ _ _ _ _ _ _ _ Hc Ht Hm Hx HTx) as Hokx.
  pose proof (getVal_config _ _ _ _ _ _ _ _ _ Hc Ht Hm Hy HTy) as Hoky.
  simpl in Hokx. unfold wf_r_typable, r_type in Hokx. rewrite Ho in Hokx. destruct Hokx as [Hbx Hqx].
  apply qts_parts in Hsub as [Hqs Hbs]. simpl in Hqs, Hbs.
  pose proof (heap_ext_update_field h loc_x f val_y) as He.
  split; [|split; auto].
  - eapply config_heap_ext; eauto.
    eapply wf_heap_update_field; eauto.
    intros fds fd Hcf Hnth.
    rewrite (field_runtime _ _ _ _ _ _ Hbx Hcf Hfd) in Hnth. injection Hnth; intros; subst fd.
    destruct val_y as [|ly]; unfold fld_ok; auto. simpl in Hoky. unfold wf_r_typable in Hoky.
    destruct (r_type h ly) as [rty|] eqn:Er; [|contradiction].
    unfold r_type in Er. destruct (runtime_getObj h ly) eqn:Eo; [|discriminate].
    exists rty. split; auto. destruct Hoky as [Hby Hqy].
    split; [eapply base_trans; eauto|]. eapply Hvq; eauto.
  - intros HM. rewrite HM in Hqx. apply Q11 in Hqx.
    eapply imm_pres_update_field; eauto.
Qed.

(* ---------- object creation ---------- *)

Lemma fld_ok_intro : forall CT h o l rt fd, r_type h l = Some rt ->
  base_subtype CT (rctype rt) (f_base_type (ftype fd)) ->
  qualifier_typable_heap (rqtype rt) (vpa_mutability_rec_fld (rqtype (rt_type o)) (mutability (ftype fd))) ->
  fld_ok CT h o (Iot l) fd.
Proof.
  intros CT h o l rt fd Hr Hb Hq. unfold fld_ok. unfold r_type in Hr.
  destruct (runtime_getObj h l) eqn:E; [|discriminate]. exists rt. unfold r_type. rewrite E. auto.
Qed.

Lemma ctor_info : forall CT c consig, wf_class_table CT -> constructor_sig_lookup CT c = Some consig ->
  bound CT c = Some (cqualifier consig) /\ c < dom CT /\
  exists fds, CollectFields CT c fds /\
    Forall2 (fun P fd => qualified_type_subtype CT
       (vpa_mutability_constructor_param (cqualifier consig) P)
       (Build_qualified_type (vpa_mutability_constructor_fld (cqualifier consig) (mutability (ftype fd)))
          (f_base_type (ftype fd)))) (cparams consig) fds.
Proof.
  intros CT c consig Hwf Hl. unfold constructor_sig_lookup, constructor_def_lookup in Hl.
  destruct (find_class CT c) as [def|] eqn:Ef; [|discriminate]. injection Hl; intros; subst.
  pose proof (find_class_lt _ _ _ Ef) as Hlt.
  destruct (wfct_class _ _ _ Hwf Ef) as [Hc Hn].
  inversion Hc; subst.
  - destruct Hwf_ctor as [_ [_ [Hb [Hp Hcf]]]]. split; auto. split; auto.
    exists []. split; auto. rewrite Hp. constructor.
  - destruct H as [[Hb [_ [fds [Hcf [_ Hf2]]]]] _]. split; auto. split; auto. eauto.
Qed.

Lemma new_case : forall CT sΓ rΓ h x qc c ys l1 qthisr vals Tx argtypes consig,
  wf_r_config CT sΓ rΓ h ->
  runtime_getVal rΓ 0 = Some (Iot l1) -> runtime_lookup_list rΓ ys = Some vals ->
  r_muttype h l1 = Some qthisr ->
  static_getType sΓ x = Some Tx -> static_getType_list sΓ ys = Some argtypes ->
  constructor_sig_lookup CT c = Some consig -> x <> 0 ->
  vpa_mutability_bound (qc2q qc) (cqualifier consig) = qc2q qc ->
  Forall2 (fun arg T => qualified_type_subtype CT arg T) argtypes
    (map (vpa_mutability_constructor_param qc) (cparams consig)) ->
  qualified_type_subtype CT (Build_qualified_type (qc2q qc) c) Tx ->
  let h' := h ++ [mkObj (mkruntime_type (vpa_mutability_object_creation qthisr qc) c) vals] in
  wf_r_config CT sΓ (set_vars rΓ (update x (Iot (dom h)) (vars rΓ))) h' /\ heap_ext h h'.
Proof.
  intros CT sΓ rΓ h x qc c ys l1 qthisr vals Tx argtypes consig Hc H0 Hargs Hmut HTx Hargt Hcs Hx Hqc Hsub Hres h'.
  pose proof Hc as [Hwf [Hh _]].
  assert (Ht : get_this_var_mapping (vars rΓ) = Some l1).
  { unfold runtime_getVal in H0. destruct (vars rΓ); simpl in *; [discriminate|]. injection H0; intros; subst; auto. }
  destruct (ctor_info _ _ _ Hwf Hcs) as [Hb [Hlt [fds [Hcf Hf2]]]].
  set (o := mkObj (mkruntime_type (vpa_mutability_object_creation qthisr qc) c) vals).
  assert (He : heap_ext h h') by apply heap_ext_app.
  apply mapM_Forall2 in Hargs. apply mapM_Forall2 in Hargt.
  apply Forall2_nth_iff in Hargs as [La Na]. apply Forall2_nth_iff in Hargt as [Lt Nt].
  apply Forall2_nth_iff in Hsub as [Ls Ns]. apply Forall2_nth_iff in Hf2 as [Lf Nf].
  rewrite length_map in Ls.
  assert (Hwo : wf_obj CT h' (dom h)).
  { apply (proj2 (wf_obj_iff _ _ _)). exists o. split; [apply getObj_app_new|].
    simpl. split.
    - unfold wf_rtypeuse. rewrite Hb. split; auto. apply Q13; auto.
    - exists fds. split; auto. split; [lia|].
      apply Forall2_nth_iff. split; [lia|].
      intros n v fd Hv Hfd.
      destruct (lt_nth_error_some ys n) as [z Hz]; [rewrite La; eapply nth_error_some_lt; eauto|].
      destruct (lt_nth_error_some argtypes n) as [A HA]; [rewrite <- Lt; eapply nth_error_some_lt; eauto|].
      destruct (lt_nth_error_some (cparams consig) n) as [P HP]; [rewrite Lf; eapply nth_error_some_lt; eauto|].
      specialize (Na _ _ _ Hz Hv). specialize (Nt _ _ _ Hz HA).
      specialize (Nf _ _ _ HP Hfd).
      assert (HmP : nth_error (map (vpa_mutability_constructor_param qc) (cparams consig)) n =
                    Some (vpa_mutability_constructor_param qc P)) by (rewrite nth_error_map HP; auto).
      specialize (Ns _ _ _ HA HmP).
      pose proof (getVal_config _ _ _ _ _ _ _ _ _ Hc Ht Hmut Na Nt) as Hok.
      apply qts_parts in Ns as [Nsq Nsb]. apply qts_parts in Nf as [Nfq Nfb].
      simpl in Nsq, Nsb, Nfq, Nfb.
      destruct v as [|lv]; unfold fld_ok; auto. simpl in Hok. unfold wf_r_typable in Hok.
      destruct (r_type h lv) as [rt|] eqn:Er; [|contradiction].
      pose proof (r_type_ext _ _ _ _ He Er) as Er'.
      destruct Hok as [Hb1 Hq1]. eapply fld_ok_intro; [exact Er'| |].
      + eapply base_trans; [eauto|]. eapply base_trans; eauto.
      + simpl. eapply Q5; eauto. }
  split; auto.
  eapply config_update; [eapply config_heap_ext; eauto; apply wf_heap_app; auto | auto | eauto |].
  intros ι ctx Ht' Hm'. rewrite Ht in Ht'. injection Ht'; intros; subst.
  rewrite (r_muttype_ext _ _ _ _ He Hmut) in Hm'. injection Hm'; intros; subst.
  apply qts_parts in Hres as [Hrq Hrb]. simpl in Hrq, Hrb.
  simpl. unfold wf_r_typable, r_type. unfold h'. rewrite getObj_app_new. simpl. split; auto.
  eapply Q1; [apply Q4|]. auto.
Qed.

(* ---------- method call ---------- *)

Definition vtt (vq : q -> q -> q) (Ty T : qualified_type) : qualified_type :=
  Build_qualified_type (vq (sqtype Ty) (sqtype T)) (sctype T).

Lemma Forall2_Forall_l {A B} (P : A -> B -> Prop) (Q : A -> Prop) l1 l2 :
  Forall2 P l1 l2 -> (forall a b, P a b -> Q a) -> Forall Q l1.
Proof. intros H Hi; induction H; constructor; eauto. Qed.

Lemma call_case : forall CT sΓ rΓ h x y m zs vals ly cy mdef h' rΓ'' retval Tx Ty argtypes mdefS vq,
  (forall ry qy ctx qR, qualifier_typable_context ry qy ctx -> q_subtype qy (vq qy qR) ->
     qualifier_typable_context ry qR ry) ->
  (forall rv qA qy qP ry ctx, qualifier_typable_context rv qA ctx -> q_subtype qA (vq qy qP) ->
     qualifier_typable_context ry qy ctx -> qualifier_typable_context rv qP ry) ->
  (forall rv qR ry qy ctx, qualifier_typable_context rv qR ry -> qualifier_typable_context ry qy ctx ->
     qualifier_typable_context rv (vq qy qR) ctx) ->
  wf_r_config CT sΓ rΓ h ->
  runtime_getVal rΓ y = Some (Iot ly) ->
  r_basetype h ly = Some cy ->
  FindMethodWithName CT cy m mdef ->
  runtime_lookup_list rΓ zs = Some vals ->
  (forall sΓb mt sΓb', wf_r_config CT sΓb (mkr_env (Iot ly :: vals)) h ->
     stmt_typing CT sΓb mt (mbody_stmt (Syntax.mbody mdef)) sΓb' ->
     wf_r_config CT sΓb' rΓ'' h' /\ heap_ext h h' /\
     get_this_var_mapping (vars rΓ'') = get_this_var_mapping (Iot ly :: vals) /\
     ((mt = ConcreteState \/ mt = TransitiveState) -> imm_pres h h')) ->
  runtime_getVal rΓ'' (mreturn (Syntax.mbody mdef)) = Some retval ->
  static_getType sΓ x = Some Tx -> static_getType sΓ y = Some Ty ->
  static_getType_list sΓ zs = Some argtypes ->
  FindMethodWithName CT (sctype Ty) m mdefS -> x <> 0 ->
  qualified_type_subtype CT (vtt vq Ty (mret (msignature mdefS))) Tx ->
  (qualified_type_subtype CT Ty (vtt vq Ty (mreceiver (msignature mdefS))) \/
   sqtype (mreceiver (msignature mdefS)) = RDM) ->
  Forall2 (fun arg T => qualified_type_subtype CT arg (vtt vq Ty T)) argtypes (mparams (msignature mdefS)) ->
  wf_r_config CT sΓ (set_vars rΓ (update x retval (vars rΓ))) h' /\ heap_ext h h' /\
  ((mscope (msignature mdefS) = ConcreteState \/ mscope (msignature mdefS) = TransitiveState) ->
     imm_pres h h').
Proof.
  intros CT sΓ rΓ h x y m zs vals ly cy mdef h' rΓ'' retval Tx Ty argtypes mdefS vq
    HQ6 HQ7 HQ8 Hc Hy Hcy Hfind Hargs IH Hret HTx HTy Hargt HfindS Hx Hretsub Hrcv Hpar.
  destruct (config_ctx _ _ _ _ Hc) as [ι [ctx [Ht Hm]]].
  pose proof Hc as [Hwf [Hh _]].
  pose proof (getVal_config _ _ _ _ _ _ _ _ _ Hc Ht Hm Hy HTy) as Hoky.
  simpl in Hoky. unfold wf_r_typable in Hoky.
  destruct (r_type h ly) as [rty|] eqn:Er; [|contradiction]. destruct Hoky as [Hby Hqy].
  assert (Hlt : ly < dom h).
  { unfold r_type in Er. destruct (runtime_getObj h ly) eqn:Eo; [|discriminate].
    eapply nth_error_some_lt; eauto. }
  assert (Hcy' : cy = rctype rty).
  { unfold r_basetype in Hcy; unfold r_type in Er. destruct (runtime_getObj h ly); [|discriminate].
    injection Hcy; injection Er; intros; subst; auto. }
  subst cy.
  assert (HA : Agree CT (rqtype rty) (rctype rty)).
  { pose proof (Hh ly Hlt) as Hw. apply (proj1 (wf_obj_iff _ _ _)) in Hw.
    destruct Hw as [o' [Ho' [Hrt _]]]. unfold r_type in Er. rewrite Ho' in Er.
    injection Er; intros; subst rty. unfold wf_rtypeuse in Hrt.
    destruct (bound CT (rctype (rt_type o'))) as [qb|] eqn:Eb; [|contradiction].
    destruct Hrt as [_ Hag]. exists qb. auto. }
  assert (Hmy : r_muttype h ly = Some (rqtype rty)).
  { unfold r_muttype. unfold r_type in Er. destruct (runtime_getObj h ly); [|discriminate].
    injection Er; intros; subst; auto. }
  pose proof (chain CT Hwf _ _ Hby _ _ _ _ Hfind HfindS HA) as [Tsc [Trcv [Tpar Tret]]].
  destruct (FMN_def _ _ _ _ Hwf Hfind) as [D0 [HbD0 Hwm]].
  unfold wf_method in Hwm. cbv zeta in Hwm.
  destruct Hwm as [_ [sΓb' [rt [Hbody [_ [Hnth [Hrtsub [_ [HrcvD0 _]]]]]]]]].
  set (ry := rqtype rty) in *.
  assert (HparS : Forall2 (fun v T => val_ok CT h ry v T) vals (mparams (msignature mdefS))).
  { apply mapM_Forall2 in Hargs. apply mapM_Forall2 in Hargt.
    apply Forall2_nth_iff in Hargs as [La Na]. apply Forall2_nth_iff in Hargt as [Lt Nt].
    apply Forall2_nth_iff in Hpar as [Lp Np].
    apply Forall2_nth_iff. split; [lia|].
    intros n v P Hv HP.
    destruct (lt_nth_error_some zs n) as [z Hz]; [rewrite La; eapply nth_error_some_lt; eauto|].
    destruct (lt_nth_error_some argtypes n) as [A HA']; [rewrite <- Lt; eapply nth_error_some_lt; eauto|].
    specialize (Na _ _ _ Hz Hv). specialize (Nt _ _ _ Hz HA'). specialize (Np _ _ _ HA' HP).
    pose proof (getVal_config _ _ _ _ _ _ _ _ _ Hc Ht Hm Na Nt) as Hok.
    apply qts_parts in Np as [Npq Npb]. simpl in Npq, Npb.
    destruct v as [|lv]; simpl; auto. simpl in Hok. unfold wf_r_typable in *.
    destruct (r_type h lv); [|contradiction]. destruct Hok as [Hb1 Hq1].
    split; [eapply base_trans; eauto|]. eapply HQ7; eauto. }
  pose proof (Tpar h vals HparS) as HparD.
  assert (Hcc : wf_r_config CT (mreceiver (msignature mdef) :: mparams (msignature mdef))
                  (mkr_env (Iot ly :: vals)) h).
  { apply config_intro; auto.
    - apply (proj2 (wf_renv_iff _ _ _)). simpl. split; [lia|]. split; [exists ly; auto|].
      constructor.
      + clear -Er. unfold val_exists, r_type, runtime_getObj in *. destruct (nth_error h ly); [exact I|discriminate].
      + eapply Forall2_Forall_l; [exact HparD|]. intros. eapply val_ok_exists; eauto.
    - eapply stmt_typing_wf; eauto.
    - simpl. f_equal. symmetry. eapply Forall2_length; eauto.
    - intros ι' ctx' Ht' Hm'. simpl in Ht'. injection Ht'; intros; subst ι'.
      rewrite Hmy in Hm'. injection Hm'; intros; subst ctx'.
      intros [|i] T Hn; simpl in Hn.
      + injection Hn; intros; subst T. exists (Iot ly). split; auto.
        simpl. unfold wf_r_typable. rewrite Er. split.
        * rewrite HrcvD0. auto.
        * apply Trcv. destruct Hrcv as [Hrcv|Hrcv].
          -- apply qts_parts in Hrcv as [Hq _]. simpl in Hq. eapply HQ6; eauto.
          -- rewrite Hrcv. apply Q6r.
      + apply Forall2_nth_iff in HparD as [Ld Nd].
        destruct (lt_nth_error_some vals i) as [v Hv]; [rewrite Ld; eapply nth_error_some_lt; eauto|].
        exists v. simpl. split; auto. eapply Nd; eauto. }
  destruct (IH _ _ _ Hcc Hbody) as [Hcfg' [He [Hthis' Himm]]].
  pose proof (r_muttype_ext _ _ _ _ He Hmy) as Hmy'.
  simpl in Hthis'.
  pose proof (getVal_config _ _ _ _ _ _ _ _ _ Hcfg' Hthis' Hmy' Hret Hnth) as Hokr.
  apply (val_ok_sub _ _ _ _ _ _ Hokr) in Hrtsub. apply Tret in Hrtsub.
  assert (Hokc : val_ok CT h' ctx retval (vtt vq Ty (mret (msignature mdefS)))).
  { destruct retval as [|lr]; simpl; auto. simpl in Hrtsub. unfold wf_r_typable in *.
    destruct (r_type h' lr); [|contradiction]. destruct Hrtsub as [Hb1 Hq1]. simpl. split; auto.
    eapply HQ8; eauto. }
  apply (val_ok_sub _ _ _ _ _ _ Hokc) in Hretsub.
  pose proof Hcfg' as [_ [Hh' _]].
  split; [|split; auto].
  - eapply config_update; [eapply config_heap_ext; eauto | auto | eauto |].
    intros ι' ctx' Ht' Hm'. rewrite Ht in Ht'. injection Ht'; intros; subst ι'.
    rewrite (r_muttype_ext _ _ _ _ He Hm) in Hm'. injection Hm'; intros; subst ctx'. auto.
  - intros Hs. apply Himm. rewrite Tsc. auto.
Qed.

(* ---------- local declaration ---------- *)

Lemma get_this_app : forall vs v, dom vs > 0 -> get_this_var_mapping (vs ++ [v]) = get_this_var_mapping vs.
Proof. intros [|a vs] v H; simpl in *; auto. lia. Qed.

Lemma local_case : forall CT sΓ rΓ h T, wf_r_config CT sΓ rΓ h -> wf_stypeuse CT (sqtype T) (sctype T) ->
  wf_r_config CT (sΓ ++ [T]) (set_vars rΓ (vars rΓ ++ [Null_a])) h /\
  get_this_var_mapping (vars rΓ ++ [Null_a]) = get_this_var_mapping (vars rΓ).
Proof.
  intros CT sΓ rΓ h T Hc HT.
  destruct (config_ctx _ _ _ _ Hc) as [ι [ctx [Ht Hm]]].
  pose proof Hc as [Hwf [Hh [Hr [Hs [Hl _]]]]].
  pose proof Hr as Hr'. apply (proj1 (wf_renv_iff _ _ _)) in Hr'. destruct Hr' as [Hd [Hio Hall]].
  split; [|apply get_this_app; auto].
  apply config_intro; simpl; auto.
  - apply (proj2 (wf_renv_iff _ _ _)). simpl. rewrite (get_this_app _ _ Hd).
    rewrite length_app. split; [simpl; lia|]. split; auto.
    apply Forall_app. split; auto. constructor; simpl; auto.
  - destruct Hs as [Hsd Hsf]. split; [rewrite length_app; simpl; lia|]. apply Forall_app. split; auto.
  - rewrite !length_app. simpl. lia.
  - intros ι' ctx' Ht' Hm'. rewrite (get_this_app _ _ Hd) in Ht'. rewrite Ht in Ht'.
    injection Ht'; intros; subst ι'. rewrite Hm in Hm'. injection Hm'; intros; subst ctx'.
    intros i T' Hn. destruct (Compare_dec.lt_dec i (length sΓ)) as [Hlt|Hge].
    + rewrite nth_error_app1 in Hn; auto.
      destruct (config_elim _ _ _ _ _ _ Hc Ht Hm _ _ Hn) as [v [Hv Hok]].
      exists v. rewrite nth_error_app1; [lia|]. auto.
    + rewrite nth_error_app2 in Hn; [lia|].
      assert (Hi : i - length sΓ = 0).
      { destruct (i - length sΓ) eqn:E; auto. simpl in Hn. destruct n; discriminate. }
      exists Null_a. split; simpl; auto. rewrite nth_error_app2; [lia|].
      rewrite <- Hl, Hi. reflexivity.
Qed.

(* ---------- main preservation ---------- *)

Lemma preservation : forall CT rΓ h s r rΓ' h', eval_stmt CT rΓ h s r rΓ' h' -> r = OK ->
  forall sΓ mt sΓ', wf_r_config CT sΓ rΓ h -> stmt_typing CT sΓ mt s sΓ' ->
  wf_r_config CT sΓ' rΓ' h' /\ heap_ext h h' /\
  get_this_var_mapping (vars rΓ') = get_this_var_mapping (vars rΓ) /\
  ((mt = ConcreteState \/ mt = TransitiveState) -> imm_pres h h').
Proof.
  intros CT rΓ h s r rΓ' h' H; induction H; intros Hr sΓ0 mt sΓ1 Hc Hty; try discriminate.
  - (* skip *)
    inversion Hty; subst. split; auto. split; [apply heap_ext_refl|]. split; auto.
    intros _; apply imm_pres_refl.
  - (* local *)
    inversion Hty; subst. destruct (local_case _ _ _ _ _ Hc Hwf_T) as [H1 H2].
    split; auto. split; [apply heap_ext_refl|]. split; auto. intros _; apply imm_pres_refl.
  - (* assign *)
    inversion Hty; subst.
    split; [|split; [apply heap_ext_refl|split; [simpl; apply get_this_update; auto|intros _; apply imm_pres_refl]]].
    eapply config_update; eauto.
    intros ι ctx Ht Hm. eapply val_ok_sub; [|exact Hsub]. eapply expr_ok; eauto.
  - (* field write *)
    inversion Hty; subst.
    + destruct (fldwrite_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q3 Hc Hval_x Hobj Hval_y Hget_x Hget_y Hfld_def Hsub)
        as [H1 [H2 H3]].
      split; auto. split; auto. split; auto. intros [Hx|Hx]; discriminate.
    + destruct (fldwrite_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q3 Hc Hval_x Hobj Hval_y Hget_x Hget_y Hfld_def Hsub)
        as [H1 [H2 H3]].
      split; auto. split; auto. split; auto. intros _. apply H3. eapply Q14; eauto.
    + destruct (fldwrite_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q3' Hc Hval_x Hobj Hval_y Hget_x Hget_y Hfld_def Hsub)
        as [H1 [H2 H3]].
      split; auto. split; auto. split; auto. intros [Hx|Hx]; discriminate.
    + destruct (fldwrite_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q3' Hc Hval_x Hobj Hval_y Hget_x Hget_y Hfld_def Hsub)
        as [H1 [H2 H3]].
      split; auto. split; auto. split; auto. intros _. apply H3. eapply Q14; eauto.
  - (* new *)
    inversion Hty; subst.
    destruct (new_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hthis Hargs Hmut Hget_x Hget_args Hconsig Hnot_rcv
                Hqc Harg_sub Hresult_sub) as [H1 H2].
    split; auto. split; auto. split; [simpl; apply get_this_update; auto|].
    intros _. apply imm_pres_app.
  - (* call *)
    destruct Hfind as [Hfind Hmb]. subst.
    inversion Hty; subst.
    + destruct (call_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q6 Q7 Q8 Hc Hval_y Hbase Hfind Hargs
                  (IHeval_stmt eq_refl) Hretval Hget_x Hget_y Hget_args Hfind_m Hnot_rcv Hret_sub
                  ltac:(destruct Hrcv_sub as [H1|[_ [H1 _]]]; [left; exact H1 | right; exact H1])
                  Harg_sub) as [H1 [H2 H3]].
      split; auto. split; auto. split; [simpl; apply get_this_update; auto|].
      intros Hmt. apply H3. destruct Hscope as [Hs|[_ Hs]]; [destruct Hmt; congruence|].
      inversion Hs; subst; auto.
    + destruct (call_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q6' Q7' Q8' Hc Hval_y Hbase Hfind Hargs
                  (IHeval_stmt eq_refl) Hretval Hget_x Hget_y Hget_args Hfind_m Hnot_rcv Hret_sub
                  ltac:(destruct Hrcv_sub as [H1|[_ [H1 _]]]; [left; exact H1 | right; exact H1])
                  Harg_sub) as [H1 [H2 H3]].
      split; auto. split; auto. split; [simpl; apply get_this_update; auto|].
      intros Hmt. apply H3. destruct Hmt as [Hmt|Hmt]; [congruence|]. subst mt.
      inversion Hmt_sub; subst; auto.
  - (* seq *)
    inversion Hty; subst.
    destruct (IHeval_stmt1 eq_refl _ _ _ Hc Htype1) as [A1 [B1 [C1 D1]]].
    destruct (IHeval_stmt2 eq_refl _ _ _ A1 Htype2) as [A2 [B2 [C2 D2]]].
    split; auto. split; [eapply heap_ext_trans; eauto|]. split; [congruence|].
    intros Hmt. eapply imm_pres_trans; eauto.
Qed.

(* ---------- reachability ---------- *)

Lemma reach_imm : forall CT h l0 l1, wf_heap CT h -> reachable_abs CT h l0 l1 ->
  forall o0, runtime_getObj h l0 = Some o0 -> rqtype (rt_type o0) = Imm_r ->
  exists o1, runtime_getObj h l1 = Some o1 /\ rqtype (rt_type o1) = Imm_r.
Proof.
  intros CT h l0 l1 Hh H; induction H; intros o0 Ho0 Hi.
  - eauto.
  - rewrite Hobj in Ho0. injection Ho0; intros; subst o0. simpl in Hi. subst any.
    assert (Hlt : l0 < dom h) by (eapply nth_error_some_lt; eauto).
    pose proof (Hh l0 Hlt) as Hw. apply (proj1 (wf_obj_iff _ _ _)) in Hw.
    destruct Hw as [o' [Ho' [_ [fds [Hcf [_ Hf]]]]]]. rewrite Hobj in Ho'. injection Ho'; intros; subst o'.
    simpl in Hcf, Hf.
    assert (Hfd : exists fdef, nth_error fds k = Some fdef /\
                   (mutability (ftype fdef) = RDM_f \/ mutability (ftype fdef) = Imm_f)).
    { destruct Hmut_abs as [[fdef [Hfl Hmu]]|[fdef [Hfl Hmu]]]; exists fdef;
        (split; [|auto]); inversion Hfl; subst;
        rewrite (CF_det _ _ _ Hcf _ Hcf0); auto. }
    destruct Hfd as [fdef [Hnth Hmu]].
    apply Forall2_nth_iff in Hf as [_ Hn]. specialize (Hn _ _ _ Hfield Hnth).
    unfold fld_ok in Hn. destruct (runtime_getObj h l1) as [o1|] eqn:E1; [|contradiction].
    destruct Hn as [rqt [Hr [_ Hq]]]. simpl in Hq. apply Q10 in Hq; auto.
    exists o1. split; auto. unfold r_type in Hr. rewrite E1 in Hr. injection Hr; intros; subst. auto.
  - destruct (IHreachable_abs1 _ Ho0 Hi) as [o1 [Ho1 Hi1]]. eauto.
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
  destruct (preservation _ _ _ _ _ _ _ Heval eq_refl _ _ _ Hwf Htyping) as [_ [_ [_ Himm]]].
  pose proof Hwf as [_ [Hh _]].
  destruct (reach_imm _ _ _ _ Hh Hreach _ Hroot_imm eq_refl) as [o1 [Ho1 Hi1]].
  rewrite Hobj_start in Ho1. injection Ho1; intros; subst o1.
  exists vals. split; auto.
  apply (Himm (or_introl eq_refl)); auto.
Qed.
