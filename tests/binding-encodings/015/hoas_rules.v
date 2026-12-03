From CBPV Require Import StrongReduction SyntacticTyping.
From CBPV Require OrigStrong OrigTyping OrigPrim.

Lemma primitive_to_source : forall n (c d:comp n), pstep c d -> OrigPrim.pstep c d.
Proof. intros n c d H; destruct H; econstructor; eassumption. Qed.
Lemma primitive_from_source : forall n (c d:comp n), OrigPrim.pstep c d -> pstep c d.
Proof. intros n c d H; destruct H; econstructor; eassumption. Qed.
Scheme c_from_source := Induction for OrigStrong.sstep Sort Prop with v_from_source := Induction for OrigStrong.sstep_value Sort Prop.
Combined Scheme step_from_source from c_from_source,v_from_source.
Lemma strong_from_source : forall n,
 (forall (c d:comp n), OrigStrong.sstep c d -> sstep c d) /\
 (forall (v w:value n), OrigStrong.sstep_value v w -> sstep_value v w).
Proof. apply (step_from_source
 (fun n c d (_:OrigStrong.sstep c d)=>sstep c d)
 (fun n v w (_:OrigStrong.sstep_value v w)=>sstep_value v w));
 intros; repeat rewrite generic1 in *; repeat rewrite generic2 in *;
 econstructor; rewrite ?generic1,?generic2; eauto using primitive_from_source.
Qed.
Scheme c_to_source := Induction for sstep Sort Prop with v_to_source := Induction for sstep_value Sort Prop.
Combined Scheme step_to_source from c_to_source,v_to_source.
Lemma strong_to_source : forall n,
 (forall (c d:comp n), sstep c d -> OrigStrong.sstep c d) /\
 (forall (v w:value n), sstep_value v w -> OrigStrong.sstep_value v w).
Proof. apply (step_to_source
 (fun n c d (_:sstep c d)=>OrigStrong.sstep c d)
 (fun n v w (_:sstep_value v w)=>OrigStrong.sstep_value v w));
 intros; repeat rewrite generic1 in *; repeat rewrite generic2 in *;
 econstructor; rewrite ?generic1,?generic2; eauto using primitive_to_source.
Qed.
Scheme vt_from_source := Induction for OrigTyping.value_typing Sort Type with ct_from_source := Induction for OrigTyping.computation_typing Sort Type.
Combined Scheme typing_from_source from vt_from_source,ct_from_source.
Lemma typed_from_source : forall n (g:ctx n),
 ((forall v t, OrigTyping.value_typing g v t -> value_typing g v t) *
 (forall c t, OrigTyping.computation_typing g c t -> computation_typing g c t))%type.
Proof. apply (typing_from_source
 (fun n g v t (_:OrigTyping.value_typing g v t)=>value_typing g v t)
 (fun n g c t (_:OrigTyping.computation_typing g c t)=>computation_typing g c t));
 intros; repeat rewrite generic1 in *; repeat rewrite generic2 in *;
 econstructor; rewrite ?generic1,?generic2; eassumption.
Qed.
Scheme vt_to_source := Induction for value_typing Sort Type with ct_to_source := Induction for computation_typing Sort Type.
Combined Scheme typing_to_source from vt_to_source,ct_to_source.
Lemma typed_to_source : forall n (g:ctx n),
 ((forall v t, value_typing g v t -> OrigTyping.value_typing g v t) *
 (forall c t, computation_typing g c t -> OrigTyping.computation_typing g c t))%type.
Proof. apply (typing_to_source
 (fun n g v t (_:value_typing g v t)=>OrigTyping.value_typing g v t)
 (fun n g c t (_:computation_typing g c t)=>OrigTyping.computation_typing g c t));
 intros; repeat rewrite generic1 in *; repeat rewrite generic2 in *;
 econstructor; rewrite ?generic1,?generic2; eassumption.
Qed.
Example every_original_unary_body n (c:R.comp (S n)) : fresh1 (bind1 (@run1 n c)) = c.
Proof. rewrite bind_run1; apply generic1. Qed.
Example every_original_pair_body n (c:R.comp (S(S n))) : fresh2 (bind2 (@run2 n c)) = c.
Proof. rewrite bind_run2; apply generic2. Qed.
Print Assumptions strong_to_source.
Print Assumptions strong_from_source.
Print Assumptions typed_to_source.
Print Assumptions typed_from_source.
