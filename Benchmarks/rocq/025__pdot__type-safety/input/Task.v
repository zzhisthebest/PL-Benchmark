Set Implicit Arguments.

Require Import Coq.Program.Equality List String.

Require Import Sequences.

Require Import Definitions Lookup Reduction PreciseTyping TightTyping.

Close Scope string_scope.

Section Safety.

Reserved Notation "x '==>' T '=' bs '=>' U" (at level 40, T at level 20).

Definition diverges := infseq red.

Theorem safety t T :
  empty ⊢ t : T ->
  diverges (empty, t) \/
  (exists γ u G, (empty, t) ⟼* (γ, u) /\
            norm_form u /\
            G ⊢ u : T /\
            γ ⫶ G /\
            wf G /\
            inert G).

End Safety.
