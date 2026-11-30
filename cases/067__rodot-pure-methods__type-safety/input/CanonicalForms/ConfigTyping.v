Set Implicit Arguments.

Require Import LibExtra.

Require Import Coq.Program.Equality.

Require Import AbstractSyntax TypingMode GeneralTyping.

Section WithTypingMode.

Context (typing_mode: Mode).

Inductive config_initial: trm -> config -> Prop :=
  config_initial_mk t Lv: config_initial t (t; stack_nil; empty; empty; Lv).

End WithTypingMode.
