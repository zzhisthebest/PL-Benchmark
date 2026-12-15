Set Implicit Arguments.

Require Import Coq.Init.Datatypes.

Require Import LibExtra DotTactics.

Require Import Coq.Program.Equality.

Require Import AbstractSyntax.

Notation simlist := (list var) (only parsing).

Class Similar (A: Type) := similar: simlist -> simlist -> A -> A -> Prop.

Class SimilarWith (A: Type) := similar_with: simlist -> simlist -> simlist -> simlist -> A -> A -> Prop.

Definition similar_by_subst{A: Set}{AS: SubstVar A}{AF: FreeVar A} (xs1 xs2: simlist) (a1 a2: A) :=
  exists a3 xs3,
    (length xs1) = (length xs3) /\
    (length xs2) = (length xs3) /\
    (fresh ((fv a1) \u (fv a2) \u (from_list xs1) \u (from_list xs2)) (length xs3) xs3) /\
    (fv a3) \c (from_list xs3) /\
    a3 /[xs3 --> xs1] = a1 /\
    a3 /[xs3 --> xs2] = a2.

Inductive similar_env_with{A: Set}(AS: Similar A): SimilarWith (env A)  :=
| similar_env_empty ys1 ys2 S1 S2:
    length ys1 = length ys2 ->
    similar_with ys1 ys2 nil nil S1 S2
| similar_env_dom ys1 ys2 S1 S2 xs1 xs2 x1 x2 it1 it2:
    @similar_with (env A) (@similar_env_with A AS) ys1 ys2 xs1 xs2 S1 S2 ->
    (binds x1 it1 S1) ->
    (binds x2 it2 S2) ->
    similar ys1 ys2 it1 it2 ->
    similar_with ys1 ys2 (x1::xs1) (x2::xs2) S1 S2
| similar_env_notin ys1 ys2 S1 S2 xs1 xs2 x1 x2:
    @similar_with (env A) (@similar_env_with A AS) ys1 ys2 xs1 xs2 S1 S2 ->
    (x1 # S1) ->
    (x2 # S2) ->
    similar_with ys1 ys2 (x1::xs1) (x2::xs2) S1 S2.

Section SimilarEnvWith.

Context {A: Set}{AS: Similar A}.

Let SW: SimilarWith (env A) := similar_env_with AS.

#[local] Existing Instance SW.

Definition similar_env x1 x2 a1 a2 := similar_with x1 x2 x1 x2 a1 a2.

End SimilarEnvWith.
