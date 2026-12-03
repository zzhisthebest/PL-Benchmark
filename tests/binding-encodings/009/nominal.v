Require Import Metalib.Metatheory Rules.

Example type_application_updates_annotation b :
 step (exp_tapp (exp_tabs b typ_top (exp_abs (typ_fvar b) exp_nat)) typ_nat)
      (exp_abs typ_nat exp_nat).
Proof.
 assert (E : expr (exp_tabs b typ_top (exp_abs (typ_fvar b) exp_nat))).
 { apply expr_tabs with (L:={}); [constructor|].
   intros X _. unfold open_te; simpl. destruct (Atom.eq_dec b b); [|congruence].
   apply expr_abs with (L:={}); [constructor|intros; constructor]. }
 pose proof (step_tabs b typ_top (exp_abs (typ_fvar b) exp_nat) typ_nat E type_nat) as H.
 unfold open_te in H; simpl in H. destruct (Atom.eq_dec b b); congruence.
Qed.

Example capture_and_label x y (D:x<>y) :
 exists z, z <> y /\ open_tt x
    (typ_mu y (typ_label y (typ_arrow (typ_fvar x) (typ_fvar y)))) (typ_fvar y) =
    typ_mu z (typ_label y (typ_arrow (typ_fvar y) (typ_fvar z))).
Proof.
 unfold open_tt. cbn [walkT namesT].
 destruct (atom_fresh _) as [z Hz]. simpl proj1_sig.
 exists z. assert (Dy:z<>y) by (intro; subst; fsetdec).
 assert (Dx:z<>x) by (intro; subst; fsetdec).
 split; [assumption|]. unfold swap_atom.
 cbn beta iota zeta. destruct (Atom.eq_dec x y), (Atom.eq_dec x z),
   (Atom.eq_dec y y), (Atom.eq_dec z z), (Atom.eq_dec x x); try congruence.
 all: repeat match goal with |- context [Atom.eq_dec ?a ?b] => destruct (Atom.eq_dec a b); try congruence end.
Qed.

Example distinct_labels_not_alpha x y (D:x<>y) :
 ~ alphaT (typ_label x typ_nat) (typ_label y typ_nat).
Proof. unfold alphaT. simpl. congruence. Qed.
Print Assumptions type_application_updates_annotation.
Print Assumptions capture_and_label.

(* The younger variable's bound points to the older variable, not to itself. *)
Example bound_chain (X Y:atom) (D:Y<>X) :
  sub ((Y, bind_sub (typ_fvar X)) :: (X, bind_sub typ_nat) :: nil)
    (typ_fvar Y) typ_nat.
Proof.
  apply sa_trans_tvar with (U:=typ_fvar X); [unfold binds; simpl; auto|].
  apply sa_trans_tvar with (U:=typ_nat); [unfold binds; simpl; auto|].
  apply sa_nat, wf_env_sub.
  - apply wf_env_sub; [constructor|constructor|fsetdec].
  - apply WF_var with (U:=typ_nat). unfold binds; simpl; auto.
  - simpl_env; fsetdec.
Qed.
Print Assumptions bound_chain.
