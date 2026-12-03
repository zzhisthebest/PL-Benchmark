Require Import Infrastructure.
Require Import Metalib.Metatheory.

Example run_identity (x:atom) :
 let id := e_abs x t_top (e_var_f x) in
 step (e_app (e_anno id (t_arrow t_top t_top)) (e_lit 7)) (e_anno e_top t_top).
Proof.
 cbn zeta. assert (H : lc_exp (e_abs x t_top (e_var_f x))).
 { apply lc_e_abs; [constructor|]. intro y. unfold open_exp_wrt_exp; simpl.
   destruct (Atom.eq_dec x x); [constructor|congruence]. }
 apply Step_papp.
 - apply V_abs; [constructor|exact H|constructor; constructor].
 - replace e_top with (open_exp_wrt_exp x (e_var_f x) e_top) at 1 by
     (unfold open_exp_wrt_exp; simpl; destruct (Atom.eq_dec x x); congruence).
   eapply PApp_abs; [exact H|apply AD_refl; constructor; constructor|apply EW_top; constructor].
Qed.

Example recursive_scope x y (D:x<>y) :
 exists z, z <> y /\ open_exp_wrt_exp x (e_fixpoint y t_int
    (e_merge (e_var_f y) (e_tabs (e_var_f x)))) (e_var_f y) =
    e_fixpoint z t_int (e_merge (e_var_f z) (e_tabs (e_var_f y))).
Proof.
 unfold open_exp_wrt_exp. cbn [walk names].
 destruct (atom_fresh _) as [z Hz]. simpl proj1_sig. exists z.
 assert (Dy:z<>y) by (intro; subst; fsetdec).
 assert (Dx:z<>x) by (intro; subst; fsetdec).
 split; [assumption|]. unfold exchange. cbn beta iota zeta.
 destruct (Atom.eq_dec x y), (Atom.eq_dec x z), (Atom.eq_dec y y),
   (Atom.eq_dec z z), (Atom.eq_dec x x); try congruence.
 all: repeat match goal with |- context [Atom.eq_dec ?a ?b] => destruct (Atom.eq_dec a b); try congruence end.
Qed.
Print Assumptions run_identity.
Print Assumptions recursive_scope.
Example merge_consistency_ignores_binder_spelling x y :
 consistent (e_anno (e_abs x t_top (e_var_f x)) t_int)
            (e_anno (e_abs y t_top (e_var_f y)) t_top).
Proof.
 apply C_anno.
 - constructor.
 - apply lc_e_abs; [constructor|]. intro z. unfold open_exp_wrt_exp; simpl.
   destruct (Atom.eq_dec x x); [constructor|congruence].
 - constructor.
 - unfold alpha; cbn [walk names]. match goal with |- context [proj1_sig (atom_fresh ?S)] => destruct (atom_fresh S) as [z Hz] end; simpl proj1_sig.
   unfold exchange. destruct (Atom.eq_dec x x), (Atom.eq_dec y y), (Atom.eq_dec z z); congruence.
Qed.
