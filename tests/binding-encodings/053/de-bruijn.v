From Fsub Require Import Fm_Definitions.
From Stdlib Require Import Lia.

Example field_under_lambda (field : atom) :
 open_ee (exp_abs typ_top (exp_record (rec_exp field (exp_var 1) rec_empty))) (exp_var 0) =
 exp_abs typ_top (exp_record (rec_exp field (exp_var 1) rec_empty)).
Proof. reflexivity. Qed.

Example let_has_two_scopes :
 open_ee (exp_let (exp_var 1) (exp_var 0)) (exp_var 2) =
 exp_let (exp_var 0) (exp_var 0).
Proof. reflexivity. Qed.

Example beta_outer (s : store) (v : exp) :
 well_formed_store 1 s -> value 1 v ->
 red 1 (exp_app (exp_abs typ_top (exp_var 1)) v) s (exp_var 0) s.
Proof.
 intros W V. change (red 1 (exp_app (exp_abs typ_top (exp_var 1)) v) s (open_ee (exp_var 1) v) s).
 apply red_abs; auto. apply expr_abs; [constructor | apply expr_var; constructor].
Qed.

Example dangling_not_scoped : ~ expr 0 (exp_var 0).
Proof. intro H. inversion H; subst. lia. Qed.
Print Assumptions beta_outer.

Example term_lookup_ignores_type_slots (x X:atom) (T U : typ) R :
 let E := ((X,bind_sub U) :: (x,bind_typ T) :: nil) in
 wf_env E -> wf_sig E R -> typing E R (exp_var 0) T.
Proof. simpl. intros. apply typing_var; auto. Qed.
Print Assumptions term_lookup_ignores_type_slots.

(* Allocating a lambda must preserve its open body in the store and must
   choose the same fresh label as an allocation in the original language. *)
Example allocate_open_closure (s:store) (x y:atom) (D:x<>y) :
  let v := exp_abs typ_top (exp_var 1) in
  let l := fresh_label_for_store s in
  well_formed_store 1 s ->
  red 1 (exp_box v) s (exp_ref l) (LabelMapImpl.add l v s).
Proof.
  cbv zeta; intro W.
  apply red_box_ref; [exact W | | reflexivity].
  apply value_abs. apply expr_abs; [constructor | apply expr_var; constructor].
Qed.
Print Assumptions allocate_open_closure.

Example updating_a_cell_returns_its_old_open_closure (s:store) (l:label) 
    (W : well_formed_store 1 s) :
  let old := exp_abs typ_top (exp_var 1) in
  LabelMapImpl.MapsTo l old s ->
  red 1 (exp_set_box (exp_ref l) (exp_ref l)) s old
    (LabelMapImpl.add l (exp_ref l) s).
Proof. cbv zeta. intro H. apply red_set_box_ref; [exact W|eapply W; exact H|constructor|exact H]. Qed.
Print Assumptions updating_a_cell_returns_its_old_open_closure.
