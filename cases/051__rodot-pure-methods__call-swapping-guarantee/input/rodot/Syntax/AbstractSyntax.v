Set Implicit Arguments.

Require Import LibExtra.

Require Export SyntaxClasses TransformCollect.

Require Export Vars Context Labels Types Terms Stack Objctx Heap Env AbstractMachine.

Fixpoint get_def(l: label)(ds: defs): option def :=
match ds with
| defs_nil => None
| defs_cons ds' d => If label_of d = l then Some d else get_def l ds'
end.

Definition defs_has(ds: defs)(d: def) := get_def (label_of d) ds = Some d.

Definition defs_hasnt(ds: defs)(l: label) := get_def l ds = None.
