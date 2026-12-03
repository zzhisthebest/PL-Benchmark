Require Import LNContext.
From Stdlib Require Import List.
Import ListNotations.

Example through_named_and_bound :
  ctx_lookup (free 47) (explicit (explicit (explicit nat_type weaken) weaken) weaken)
    (local (root [(8,zero);(47,nat_type)]) (var (free 47))).
Proof.
  apply (there_local _ _ _ (free 47)). apply there_root; [discriminate | constructor].
Qed.

Example through_two_lexical_binders :
  ctx_lookup (bound 1) (explicit (explicit (var (free 47)) weaken) weaken)
    (local (local (root [(47,nat_type)]) (var (free 47))) zero).
Proof. apply (there_local _ _ _ (bound 0)). constructor. Qed.

Example lexical_zero_is_not_a_root_name : forall A,
  ~ ctx_lookup (bound 0) A (root [(0,nat_type)]).
Proof. intros A H. inversion H. Qed.
Print Assumptions through_named_and_bound.
