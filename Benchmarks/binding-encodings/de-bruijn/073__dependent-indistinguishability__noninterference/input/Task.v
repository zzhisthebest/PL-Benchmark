From Qual Require Import Qualitative_ott.

Set Implicit Arguments.

Unset Strict Implicit.

Unset Printing Implicit Defensive.

Local Open Scope order_scope.

Theorem non_interference
    external ψ a0 b0 v0 v1
    (h0 : GDefEq external nil ψ a0 b0)
    (h1 : Typing external nil ψ a0 a_Bool)
    (h2 : Typing external nil ψ b0 a_Bool)
    (h3 : Reds external a0 v0)
    (h4 : Reds external b0 v1)
    (hv0 : Value v0)
    (hv1 : Value v1) :
    v0 = v1.
