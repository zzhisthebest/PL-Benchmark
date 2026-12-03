Require Import NamedContext.
From Stdlib Require Import List Lia.
Import ListNotations.

Example outer_dependent_type :
  ctx_lookup 3 (explicit (explicit (var 8) weaken) weaken)
    [(5,nat_type);(3,var 8);(8,typ 0)].
Proof. apply lookup_there; [lia|apply lookup_here]. Qed.
Example nearest_shadow :
  ctx_lookup 3 (explicit nat_type weaken) [(3,nat_type);(3,typ 0)].
Proof. apply lookup_here. Qed.
Example cannot_look_through_shadow :
  ~ ctx_lookup 3 (explicit (explicit (typ 0) weaken) weaken) [(3,nat_type);(3,typ 0)].
Proof. intro deriv; inversion deriv; congruence. Qed.
