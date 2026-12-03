From Mctt.Core.Syntactic Require Import Syntax.
Require Import LNSurface SurfaceAudit.

(* 028 embeds the retrieved normal form back into the language. Checking every
   constructor here prevents changing its conclusion by changing that embedding. *)
Fixpoint embed_nf_agrees (n : Syntax.nf) G {struct n} :
  LNSurface.nf_to_exp (show_nf G n) = show_exp G (Syntax.nf_to_exp n)
with embed_ne_agrees (n : Syntax.ne) G {struct n} :
  LNSurface.ne_to_exp (show_ne G n) = show_exp G (Syntax.ne_to_exp n).
Proof.
  - destruct n; cbn; try reflexivity; try apply embed_ne_agrees;
      f_equal; apply embed_nf_agrees.
  - destruct n; cbn; try reflexivity; f_equal;
      first [apply embed_nf_agrees | apply embed_ne_agrees].
Qed.
Print Assumptions embed_nf_agrees.
