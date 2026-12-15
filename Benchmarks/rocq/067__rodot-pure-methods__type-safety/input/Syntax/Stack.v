Set Implicit Arguments.

Require Import LibExtra Vars Terms Heap Env SyntaxClasses Bool.

Inductive frame : Set :=
  | frame_let : trm -> frame.

Inductive stack: Set :=
  | stack_nil: stack
  | stack_cons (f: frame) (fs: stack): stack
.

Definition frame_fv fr := match fr with frame_let c => fv c end.

Instance FrameFreeVar : FreeVar frame := frame_fv.

Fixpoint stack_fv s: vars :=
  match s with
  | stack_nil => \{}
  | stack_cons f fs => (fv f) \u (@fv stack stack_fv fs)
  end.

Instance StackFreeVar : FreeVar stack := stack_fv.
