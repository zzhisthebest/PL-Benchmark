Require Import Metalib.Metatheory Rules.
From Stdlib Require Import Lia.

Example identity_mu : type 0 (typ_mu (typ_var 0)).
Proof. constructor; constructor; lia. Qed.
Example loose_rejected : ~ type 0 (typ_mu (typ_var 1)).
Proof. intro H; inversion H; subst; match goal with H:type _ (typ_var _) |- _ => inversion H; lia end. Qed.

Example quick_mu_identity : Sub Pos Eq emp nil (typ_mu (typ_var 0)) (typ_mu (typ_var 0)).
Proof. eapply Sa_rec_eq_notin with (L:={}); intros x H.
 eapply Sa_fvar_pos; [constructor; [constructor|fsetdec]|reflexivity]. Qed.

(* Under mu, index 1 still denotes the free variable in the outer context.
   The negative variable rule records its original label, not the binder. *)
Example open_negative x : Sub Pos Eq (singleton x) ((x,bind_sub Neg)::nil)
  (typ_mu (typ_var 1)) (typ_mu (typ_var 1)).
Proof. eapply Sa_rec_eq_notin with (L:={{x}}); intros y Hy.
 eapply Sa_fvar_neg; [constructor; [constructor; [constructor|fsetdec]|simpl_env; fsetdec]|reflexivity]. Qed.
Example external_support x : fv_at (x::nil) 0 (typ_mu (typ_var 1)) = singleton x.
Proof. reflexivity. Qed.

(* The recursive variable occurs negatively. Its temporary label must vanish
   from the final evidence; the free outer variable must remain. *)
Example recursive_evidence_keeps_only_the_outer_label (y binder:atom) (D:binder<>y) :
  Sub Pos Eq (singleton y) ((y,bind_sub Pos)::nil)
    (typ_mu (typ_arrow (typ_var 0) (typ_var 1))) (typ_mu (typ_arrow (typ_var 0) (typ_var 1))).
Proof.
  eapply Sa_evs_proper.
  - eapply Sa_rec_eq_in with (L:={{y}}) (evs:={}).
    
    intros x Hx. 
    assert (Env : wf_env ((x,bind_sub Pos)::(y,bind_sub Pos)::nil)).
    { constructor; [constructor; [constructor|fsetdec]|simpl_env; fsetdec]. }
    eapply Sa_evs_proper.
    + eapply Sa_arrow with (cm1:=Eq) (cm2:=Eq).
      * eapply Sa_fvar_neg; [exact Env|reflexivity].
      * eapply Sa_fvar_pos; [exact Env|reflexivity].
      * reflexivity.
    + unfold emp. fsetdec.
  - unfold labels_of. cbn [map fst fv_at Nat.ltb Nat.leb List.nth_error Nat.sub].
    change ({} `union` ({} `union` {{y}}) [=] {{y}}). fsetdec.
Qed.
Print Assumptions recursive_evidence_keeps_only_the_outer_label.

Require Import PosVar.

Example amber_tracks_both_polarities (x:atom) :
  let t := typ_mu (typ_arrow (typ_var 1) (typ_var 0)) in
  posvar (x::nil) Neg x t t.
Proof.
  cbv zeta. apply pos_rec with (L:={}); intros y Hy.
  - apply pos_arrow; [apply pos_fvar_x; reflexivity|].
    eapply pos_fvar_y; [reflexivity|fsetdec].
  - apply pos_arrow; [|apply pos_fvar_x; reflexivity].
    eapply pos_fvar_y; [reflexivity|fsetdec].
Qed.
Print Assumptions amber_tracks_both_polarities.
