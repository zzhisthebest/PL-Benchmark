From Fsub Require Import Fm_Definitions.

(* Index 1 refers past the inner lambda to the slot being opened.
   The record-field name x is a label, not a substitutable occurrence. *)
Example open_field x u :
 open_ee (exp_abs typ_top (exp_record (rec_exp x (exp_bvar 1) rec_empty))) u =
 exp_abs typ_top (exp_record (rec_exp x u rec_empty)).
Proof. reflexivity. Qed.

Example beta_open_value (s:store) (x:atom) (v:exp) :
 well_formed_store s -> value v ->
 red (exp_app (exp_abs typ_top (exp_fvar x)) v) s (exp_fvar x) s.
Proof. intros W V. change (red (exp_app (exp_abs typ_top (exp_fvar x)) v) s
                             (open_ee (exp_fvar x) v) s).
 apply red_abs; auto. apply expr_abs with (L:={}); [constructor|intros; constructor]. Qed.

(* Allocating a lambda must preserve its open body in the store and must
   choose the same fresh label as an allocation in the original language. *)
Example allocate_open_closure (s:store) (x y:atom) (D:x<>y) :
  let v := exp_abs typ_top (exp_fvar x) in
  let l := fresh_label_for_store s in
  well_formed_store s ->
  red (exp_box v) s (exp_ref l) (LabelMapImpl.add l v s).
Proof.
  cbv zeta; intro W.
  apply red_box_ref; [exact W | | reflexivity].
  apply value_abs. apply expr_abs with (L:={}); [constructor|intros; constructor].
Qed.
Print Assumptions allocate_open_closure.

Example updating_a_cell_returns_its_old_open_closure (s:store) (l:label) (x:atom)
    (W : well_formed_store s) :
  let old := exp_abs typ_top (exp_fvar x) in
  LabelMapImpl.MapsTo l old s ->
  red (exp_set_box (exp_ref l) (exp_ref l)) s old
    (LabelMapImpl.add l (exp_ref l) s).
Proof. cbv zeta. intro H. apply red_set_box_ref; [exact W|eapply W; exact H|constructor|exact H]. Qed.
Print Assumptions updating_a_cell_returns_its_old_open_closure.
