(* External audit only: the test runner opens the implementation in a scratch
   copy so that both erasures can be compared on the same arbitrary input. *)
From Stdlib Require Import Lia PeanoNat.
Require Import Main_ott Task.

Fixpoint baseline (e:raw) : raw := match e with
 | r_trm_star | r_trm_top | r_trm_dangling _ | r_trm_var_f _ => e
 | r_trm_app a b => r_trm_app (baseline a) (baseline b)
 | r_trm_abs a A b => r_trm_abs (baseline a) (baseline A) (baseline b)
 | r_trm_prod a A b => r_trm_prod (baseline a) (baseline A) (baseline b)
 | r_trm_castup a b => r_trm_castup (baseline a) (baseline b)
 | r_trm_castdn a => r_trm_castdn (baseline a)
 | r_trm_anno a _ => baseline a end.

Lemma erase_names : forall e, names_bound (baseline e) <= names_bound e.
Proof. induction e; cbn in *; lia. Qed.
Lemma erase_open_name : forall e k x,
 baseline (at_depth k (r_trm_var_f x) e) = at_depth k (r_trm_var_f x) (baseline e).
Proof. induction e; intros; cbn; try destruct (k =? i); try reflexivity;
 repeat match goal with IH : forall k x:nat, _ = _ |- _ => progress rewrite IH end; reflexivity. Qed.

Lemma reconstruct_body w :
 let x:=S (names_bound (inst w trm_star)) in
 quote (from_atom x (baseline (inst w (trm_var_f x))))=baseline w.
Proof. intro x. change (quote (inst (close 0 x (baseline (inst w (trm_var_f x))))) = baseline w).
 rewrite quote_inst. unfold x,inst,trm_var_f,trm_star.
 rewrite probe,erase_open_name,cancel; [reflexivity|pose proof (erase_names w); lia]. Qed.

Lemma erase_agrees_at : forall n e,height e <= n -> erase_at n e=baseline e.
Proof.
 induction n as [|n IH]; intros e H.
 - pose proof (height_pos e); lia.
 - destruct e; cbn [erase_at view baseline]; cbn [height] in H; try reflexivity;
   unfold trm_app,trm_abs,trm_prod,trm_castup,trm_castdn;
   repeat match goal with |- context[erase_at n ?v] =>
     rewrite (IH v) by (unfold inst,trm_var_f; try rewrite open_size; lia) end;
   try rewrite reconstruct_body; reflexivity.
Qed.
Example erase_agrees_on_every_input : forall e, remove_anno e=baseline e.
Proof. intro; apply erase_agrees_at; lia. Qed.
Print Assumptions erase_agrees_on_every_input.

Example erasure_preserves_cast_redex x :
  reduct 
    (remove_anno (trm_castdn (trm_castup (trm_anno trm_star trm_top)
        (trm_anno (trm_var_f x) trm_star))))
    (trm_var_f x).
Proof.
 rewrite erase_agrees_on_every_input.
 apply reduct_castelim; repeat constructor.
Qed.
