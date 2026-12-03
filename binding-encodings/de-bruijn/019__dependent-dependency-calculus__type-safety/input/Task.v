Require Import Qual.DBTyping.
From Stdlib Require Import List.

(* External slots stand for names not assigned a type by W. They do not
   extend W: lookup cannot find them, but local closure allows them. *)
Theorem Typing_preservation :
  forall external W psi a A, Typing external W psi a A -> Ctx external W ->
  forall b, Step (length W + external) a b -> Typing external W psi b A.

Theorem Typing_progress :
  forall external psi a A, Typing external nil psi a A ->
  (exists a', Step external a a') \/ Value external a.
