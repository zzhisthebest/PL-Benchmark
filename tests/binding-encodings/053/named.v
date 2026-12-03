From Fsub Require Import Fm_Definitions.

Example no_capture x y (D:x<>y) : exists z, z<>y /\
 open_ee x (exp_abs y typ_top (exp_record (rec_exp x (exp_fvar x) rec_empty))) (exp_fvar y)
 = exp_abs z typ_top (exp_record (rec_exp x (exp_fvar y) rec_empty)).
Proof.
 unfold open_ee,rewrite_vars; cbn [walk walk_record enter fst snd resolve].
 unfold enter; simpl. destruct (atom_fresh _) as [z Hz]; simpl.
 destruct (x == y), (x == x); try congruence. exists z; split; [intro; subst; fsetdec|reflexivity].
Qed.

Example beta_open_value (s:store) (x y:atom) (v:exp) :
 x<>y -> well_formed_store s -> value v ->
 red (exp_app (exp_abs y typ_top (exp_fvar x)) v) s (exp_fvar x) s.
Proof. intros D W V. apply red_abs; auto.
 - apply expr_abs with (L:={}); [constructor|intros]. unfold open_ee,rewrite_vars; simpl.
   destruct (y == x); try congruence; constructor.
 - unfold open_ee,rewrite_vars,alpha; simpl. destruct (y == x); congruence.
Qed.

(* Allocating a lambda must preserve its open body in the store and must
   choose the same fresh label as an allocation in the original language. *)
Example allocate_open_closure (s:store) (x y:atom) (D:x<>y) :
  let v := exp_abs y typ_top (exp_fvar x) in
  let l := fresh_label_for_store s in
  well_formed_store s ->
  red (exp_box v) s (exp_ref l) (LabelMapImpl.add l v s).
Proof.
  cbv zeta; intro W.
  apply red_box_ref; [exact W | | reflexivity].
  apply value_abs. apply expr_abs with (L:={}); [constructor|intros].
  unfold open_ee, rewrite_vars; simpl.
  destruct (y == x); congruence || constructor.
Qed.
Print Assumptions allocate_open_closure.

Example updating_a_cell_returns_its_old_open_closure (s:store) (l:label) (binder x:atom)
    (W : well_formed_store s) :
  let old := exp_abs binder typ_top (exp_fvar x) in
  LabelMapImpl.MapsTo l old s ->
  red (exp_set_box (exp_ref l) (exp_ref l)) s old
    (LabelMapImpl.add l (exp_ref l) s).
Proof. cbv zeta. intro H. apply red_set_box_ref; [exact W|eapply W; exact H|constructor|exact H]. Qed.
Print Assumptions updating_a_cell_returns_its_old_open_closure.
