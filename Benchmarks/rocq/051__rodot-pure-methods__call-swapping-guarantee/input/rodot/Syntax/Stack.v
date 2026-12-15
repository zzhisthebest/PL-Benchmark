Set Implicit Arguments.

Require Import LibExtra Vars Terms Heap Env SyntaxClasses TransformCollect Bool.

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

Definition frame_subst_var x y fr :=
  match fr with frame_let c => frame_let (subst_var x y c) end.

Instance FrameSubstVar: SubstVar frame := frame_subst_var.

Fixpoint stack_subst_var x y st :=
  match st with
    | stack_nil => stack_nil
    | stack_cons f fs => stack_cons (subst_var x y f) (@subst_var stack stack_subst_var x y fs)
  end.

Instance StackSubstVar: SubstVar stack := stack_subst_var.

Definition frame_open n x fr :=
  match fr with frame_let c => frame_let (open_rec n x c) end.

Instance FrameOpenable: Openable frame := frame_open.

Fixpoint stack_open n x st :=
  match st with
    | stack_nil => stack_nil
    | stack_cons f fs => stack_cons (open_rec (S n) x f) (@open_rec stack stack_open n x fs)
  end.

Instance StackOpenable:  Openable stack := stack_open.
