From Fsub Require Import Fm_Definitions.

Theorem preservation : forall E R e s e' s' T,
  typing E R e T ->
  typing_store (List.length (term_types E)) E R s ->
  red (List.length (term_types E)) e s e' s' ->
  exists R', wf_sig E (R' ++ R) /\
    typing E (R' ++ R) e' T /\
    typing_store (List.length (term_types E)) E (R' ++ R) s'
with preservation_record : forall E R r s r' s' T,
  typing_record_comp E R r T ->
  typing_store (List.length (term_types E)) E R s ->
  red_record_comp (List.length (term_types E)) r s r' s' ->
  exists R', wf_sig E (R' ++ R) /\
    typing_record_comp E (R' ++ R) r' T /\
    typing_store (List.length (term_types E)) E (R' ++ R) s'.

Theorem progress : forall e s R T,
  typing empty R e T ->
  typing_store 0 empty R s ->
  value 0 e \/ exists e' s', red 0 e s e' s'
with progress_record_comp : forall r s R T,
  typing_record_comp empty R r T ->
  typing_store 0 empty R s ->
  value_record_comp 0 r \/ exists r' s', red_record_comp 0 r s r' s'.
