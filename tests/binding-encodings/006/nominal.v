Require Import Metalib.Metatheory Rules.

Example identity_mu (a:atom) : type (typ_mu a (typ_fvar a)).
Proof.
 eapply type_mu with (L:={}); intros y Hy.
 unfold open_body; simpl; unfold exchange; destruct (Atom.eq_dec a a); [constructor|congruence].
Qed.

Example loose_rejected (a:atom) : ~type (typ_mu a (typ_loose 0)).
Proof. intro H; inversion H; subst.
 match goal with H : forall y:atom, y \notin ?L -> type _ |- _ =>
 destruct (atom_fresh L) as [y Hy]; specialize (H y Hy); cbn in H; inversion H end.
Qed.

Example quick_mu_identity (a b:atom) : Sub Pos Eq emp nil
 (typ_mu a (typ_fvar a)) (typ_mu b (typ_fvar b)).
Proof. eapply Sa_rec_eq_notin with (L:={}); intros y Hy.
 unfold open_body; simpl; unfold exchange; destruct (Atom.eq_dec a a), (Atom.eq_dec b b); try congruence.
 apply Sa_fvar_pos; [constructor; [constructor|fsetdec]|auto].
Qed.

Example open_negative x a (D:a<>x) : Sub Pos Eq (singleton x) ((x,bind_sub Neg)::nil)
 (typ_mu a (typ_fvar x)) (typ_mu a (typ_fvar x)).
Proof. eapply Sa_rec_eq_notin with (L:={{x}}); intros y Hy.
 unfold open_body; simpl; unfold exchange; destruct (Atom.eq_dec a x), (Atom.eq_dec y x); try congruence; try (subst; fsetdec).
 apply Sa_fvar_neg; [constructor; [constructor; [constructor|fsetdec]|simpl_env; fsetdec]|auto].
Qed.

(* The recursive variable occurs negatively. Its temporary label must vanish
   from the final evidence; the free outer variable must remain. *)
Example recursive_evidence_keeps_only_the_outer_label (y binder:atom) (D:binder<>y) :
  Sub Pos Eq (singleton y) ((y,bind_sub Pos)::nil)
    (typ_mu binder (typ_arrow (typ_fvar binder) (typ_fvar y))) (typ_mu binder (typ_arrow (typ_fvar binder) (typ_fvar y))).
Proof.
  eapply Sa_evs_proper.
  - eapply Sa_rec_eq_in with (L:={{y}}) (evs:={}).
    
    intros x Hx. unfold open_body; cbn [swap]; unfold exchange.
  destruct (Atom.eq_dec binder binder); try congruence.
  destruct (Atom.eq_dec binder y); try congruence.
  destruct (Atom.eq_dec x y) as [E|]; [subst; fsetdec|].
    assert (Env : wf_env ((x,bind_sub Pos)::(y,bind_sub Pos)::nil)).
    { constructor; [constructor; [constructor|fsetdec]|simpl_env; fsetdec]. }
    eapply Sa_evs_proper.
    + eapply Sa_arrow with (cm1:=Eq) (cm2:=Eq).
      * apply Sa_fvar_neg; [exact Env|auto].
      * apply Sa_fvar_pos; [exact Env|auto].
      * reflexivity.
    + unfold emp. fsetdec.
  - cbn [fv_tt].
    fsetdec.
Qed.
Print Assumptions recursive_evidence_keeps_only_the_outer_label.

Require Import PosVar.

Example amber_tracks_both_polarities (x b:atom) (D:b<>x) :
  let t := typ_mu b (typ_arrow (typ_fvar x) (typ_fvar b)) in
  posvar Neg x t t.
Proof.
  cbv zeta. apply pos_rec with (L:={}); intros y Hy;
  unfold open_body; cbn [swap]; unfold exchange;
  destruct (Atom.eq_dec b x), (Atom.eq_dec b b); try congruence;
  destruct (Atom.eq_dec y x) as [E|]; [subst; fsetdec| |subst; fsetdec|].
  - apply pos_arrow; [apply pos_fvar_x|apply pos_fvar_y; fsetdec].
  - apply pos_arrow; [apply pos_fvar_y; fsetdec|apply pos_fvar_x].
Qed.
Print Assumptions amber_tracks_both_polarities.
