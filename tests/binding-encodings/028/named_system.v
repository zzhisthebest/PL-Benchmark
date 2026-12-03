Require Import NamedSystem.
From Stdlib Require Import List.
Import ListNotations.

Example constant_beta :
  wf_exp_eq [] (inst nat_type 4 zero)
    (NamedSurface.app (fn nat_type 4 zero) zero) (inst zero 4 zero).
Proof.
  assert (C : wf_ctx [(4,nat_type)]).
  { eapply wc_cons; [unfold new, names; simpl; tauto|apply wc_nil|apply wt_nat, wc_nil]. }
  eapply we_beta; [unfold new, names; simpl; tauto|apply wt_nat, wc_nil|apply wt_nat; exact C|
                   apply wt_zero; exact C|apply wt_zero, wc_nil].
Qed.

Example weakening_discards_bound_image :
  wf_sub_eq [] [] (compose weaken (extend identity 4 zero)) identity.
Proof.
  eapply wse_drop with (A:=nat_type); [unfold new, names; simpl; tauto|apply ws_id,wc_nil|
    apply wt_nat,wc_nil|].
  eapply wt_subtyp with (A:=nat_type) (i:=0); [apply wt_zero,wc_nil| |].
  - eapply wt_subtyp with (A:=explicit (typ 0) identity) (i:=1);
      [apply wt_sub with (D:=[]); [apply ws_id,wc_nil|apply wt_nat,wc_nil] |
       apply wt_univ,wc_nil | ].
    eapply wst_eq; [apply wt_univ,wc_nil|apply we_typ_sub with (D:=[]),ws_id,wc_nil].
  - eapply wst_eq with (i:=0).
    + eapply wt_subtyp with (A:=explicit (typ 0) identity) (i:=1);
        [apply wt_sub with (D:=[]); [apply ws_id,wc_nil|apply wt_nat,wc_nil] |
         apply wt_univ,wc_nil | ].
      eapply wst_eq; [apply wt_univ,wc_nil|apply we_typ_sub with (D:=[]),ws_id,wc_nil].
    + apply we_sym, we_nat_sub with (D:=[]), ws_id, wc_nil.
Qed.
