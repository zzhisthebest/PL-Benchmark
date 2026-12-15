Require Export DBTyping.

Parameter Beta : tm -> tm -> Prop.

(* A typing context gives names to only its own slots; conversion cannot
   silently introduce an extra ambient variable into either endpoint. *)
Definition conversion (w : nat) (a b : tm) := lc_at w a /\ lc_at w b /\ Beta a b.
Definition Typing := typing conversion.
