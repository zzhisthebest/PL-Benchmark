From Fsub Require Import Fm_Definitions.

Theorem safety_value_multistep : forall e s e' s' f ns R T,
  sealcomp_store s ns ->
  sealcomp e f ->
  redm 0 e s e' s' ->
  value 0 e' ->
  typing_store 0 empty R ns ->
  typing empty R f T ->
  exists f' ns', sealcomp e' f' /\ sealcomp_store s' ns' /\ value 0 f' /\ redm 0 f ns f' ns'.

Theorem safety_value_multistep' : forall width e s f ns f' ns',
  expr width f ->
  expr width e ->
  well_formed_store width s ->
  sealcomp_store s ns ->
  sealcomp e f ->
  redm width f ns f' ns' ->
  value width f' ->
  (exists e' s', redm width e s e' s' /\ sealcomp_store s' ns' /\ sealcomp e' f' /\ value width e').
