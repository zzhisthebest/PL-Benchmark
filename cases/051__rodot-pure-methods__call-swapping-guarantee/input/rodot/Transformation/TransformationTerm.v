Set Implicit Arguments.

Require Import LibExtra DotTactics AbstractSyntax.

Require Import Context Equivalence Indep GeneralTyping.

Require Import Transformation.

Inductive TrfContextTy :=
  trfctx_ty (G: ctx)(e: renv): TrfContextTy.

Inductive TrfContextObjTy :=
  trfctx_objty (G: ctx)(Go: objctx)(e: renv): TrfContextObjTy.

Notation "'〈' G '⁏' e '⊢' a '∶' T '〉'" :=
  (typed_elem (trfctx_ty G e) T a) (at level 41, G at level 32, e at level 32).

Notation "'〈' G '§§' Go '⁏' e '⊢' a '∶' T '〉'" :=
  (typed_elem (trfctx_objty G Go e) T a) (at level 41, G at level 32, Go at level 32, e at level 32).

Definition TermTransform := Transform TrfContextTy typ trm.

Definition LitTransform := Transform TrfContextTy typ lit.

Definition DefTransform := Transform TrfContextObjTy dec def.

Definition DefsTransform := Transform TrfContextObjTy typ defs.
