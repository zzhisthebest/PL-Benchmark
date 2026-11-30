Set Implicit Arguments.

Require Import Coq.Bool.Bool.

Require Import LibExtra.

Require Import SyntaxClasses.

Generalizable Variables A B.

Class Transform `(AS : AbstractSyntax B) `(AS': AbstractSyntax A) :=
  transform : (B -> nat -> B) -> A -> nat -> A.

Arguments transform _ _ _ _ _ _ _ _ _ _ _ _ !_ /.

Section AboutTransformSyntax.

Context `{OA: Openable A} {FA: FreeVar A} {SA: SubstVar A}.

Context `{OB: Openable B} {FB: FreeVar B} {SB: SubstVar B}.

Context {ASB: AbstractSyntax OB FB SB} {ASA: AbstractSyntax OA FA SA}.

Context {T: Transform ASB ASA}.

Section DecideFvClosing.

Section Closing.

Context {Cl: Closing ASB}.

Instance TransformClosing : Closing ASA :=
        (fun n x a => transform (close_depth_rec n x) a 0).

End Closing.

End DecideFvClosing.

End AboutTransformSyntax.

#[export] Existing Instance TransformClosing.
