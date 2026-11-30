Require Import Fsub.EffectExclusion.Tactics.

Require Import Coq.Program.Equality.

Require Export Fsub.EffectExclusion.Fsub_LetSum_Lemmas.

Theorem preservation : forall E s s' U,
  typing_state E s U ->
  s --> s' ->
  typing_state E s' U.

Theorem progress : forall s U,
  typing_state empty s U ->
  done_state s \/ exists s', s --> s'.
