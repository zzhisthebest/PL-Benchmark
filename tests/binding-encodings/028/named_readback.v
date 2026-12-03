Require Import NamedReadback.
From Stdlib Require Import List PeanoNat.
Import ListNotations.

Definition identity_nf := nf_fn nf_nat 1 (nf_neut (ne_var 1)).

Example renamed_identity x :
  nbe [] (fn nat_type x (var x)) (pi nat_type 9 nat_type) identity_nf.
Proof.
  eapply nbe_run; [apply ie_nil | apply ee_pi, ee_nat | apply ee_fn | ].
  unfold identity_nf. eapply rn_fn; [apply rt_nat | | apply ee_nat | ].
  - apply ea_fn, ee_var. simpl. now rewrite Nat.eqb_refl.
  - apply rn_nat_neut. exact (re_var (under []) 0).
Qed.

Example free_name_not_rebound :
  nbe [(1,nat_type)] (fn nat_type 9 (var 1)) (pi nat_type 4 nat_type)
     (nf_fn nf_nat 2 (nf_neut (ne_var 1))).
Proof.
  eapply nbe_run; [apply ie_cons; [simpl; tauto | apply ie_nil | apply ee_nat] |
    apply ee_pi, ee_nat | apply ee_fn | ].
  eapply rn_fn; [apply rt_nat | apply ea_fn, ee_var; reflexivity | apply ee_nat | ].
  apply rn_nat_neut. exact (re_var (under [1]) 0).
Qed.
