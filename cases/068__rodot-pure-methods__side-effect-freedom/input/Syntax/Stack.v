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

Definition frame_open n x fr :=
  match fr with frame_let c => frame_let (open_rec n x c) end.

Instance FrameOpenable: Openable frame := frame_open.

Fixpoint stack_open n x st :=
  match st with
    | stack_nil => stack_nil
    | stack_cons f fs => stack_cons (open_rec (S n) x f) (@open_rec stack stack_open n x fs)
  end.

Instance StackOpenable:  Openable stack := stack_open.

Fixpoint stack_append (fs1 fs2: stack) :=
  match fs1 with
  | stack_nil => fs2
  | stack_cons f fs => stack_cons f (stack_append fs fs2)
  end.

Definition stack_suffix fs1 fs2 := exists fs3, fs2 = stack_append fs3 fs1.
