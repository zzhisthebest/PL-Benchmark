From Fsub Require Import Fm_Definitions.

Example no_capture x y (D:x<>y) : exists z, z<>y /\
 open_ee x (exp_abs y typ_top (exp_record (rec_exp x (exp_fvar x) rec_empty))) (exp_fvar y)
 = exp_abs z typ_top (exp_record (rec_exp x (exp_fvar y) rec_empty)).
Proof.
 unfold open_ee; cbn [depth record_depth inst inst_record].
 destruct (x == y); [congruence|].
 assert (M:AtomSetImpl.mem y (term_names (exp_fvar y))=true).
 { apply AtomSetImpl.mem_1; simpl; fsetdec. }
 rewrite M. destruct (atom_fresh _) as [z Hz]. simpl in Hz |- *.
 assert (Z:z<>y) by (intro; subst; fsetdec).
 assert (ZX:z<>x) by (intro; subst; fsetdec).
 unfold swap,exchange; simpl. destruct (x == y),(x == z),(x == x); try congruence.
 exists z; auto.
Qed.

Example beta_open_value (s:store) (x y:atom) (v:exp) :
 x<>y -> well_formed_store s -> value v ->
 red (exp_app (exp_abs y typ_top (exp_fvar x)) v) s (exp_fvar x) s.
Proof. intros D W V. apply red_abs; auto.
 - apply expr_abs with (L:={}); [constructor|intros]. unfold open_ee; simpl. destruct (y == x); congruence || constructor.
 - unfold open_ee; simpl. destruct (y == x); congruence || constructor.
Qed.

Example seal_in_body (l:label) x y :
 sealcomp (exp_abs x typ_top (exp_app (exp_ref l) (exp_fvar x)))
          (exp_abs y typ_top (exp_app (exp_ref l) (exp_seal (exp_fvar y)))).
Proof. apply sealcomp_abs with (L:={}); intros z Hz.
 unfold open_ee; simpl. destruct (x == x), (y == y); try congruence.
 apply sealcomp_app; [apply sealcomp_ref|apply sealcomp_multiple_seal,sealcomp_fvar].
Qed.

Example reading_through_a_seal_preserves_the_open_value (s:store) (l:label) (binder x:atom)
    (W : well_formed_store s) :
  let old := exp_abs binder typ_top (exp_fvar x) in
  LabelMapImpl.MapsTo l old s ->
  red (exp_unbox (exp_seal (exp_ref l))) s (exp_seal old) s.
Proof. cbv zeta. intro H. apply red_unbox_sealed_ref; [exact W|eapply W; exact H|exact H]. Qed.
Print Assumptions reading_through_a_seal_preserves_the_open_value.
