From CBPV Require Export Terms Semantics.
From Stdlib Require Import List.
Import ListNotations.
Definition environment := list (atom * valtype).
Record ctx := Context { entries : environment; unique_names : NoDup (map fst entries) }.
Fixpoint lookup (Gamma:environment) x : option valtype := match Gamma with
 | nil => None | (y,T)::tl=>if Nat.eqb x y then Some T else lookup tl x end.
Reserved Notation "Gamma ⊢ c : A" (at level 80, c at level 99).
Reserved Notation "Gamma ⊩ v : A" (at level 80, v at level 99).
Inductive value_typing (Gamma:environment) : value -> valtype -> Type :=
| typeVar x A : lookup Gamma x = Some A -> Gamma ⊩ var_value x : A
| typeUnit: Gamma ⊩ u : one
| typePair a b A B: Gamma ⊩ a : A -> Gamma ⊩ b : B -> Gamma ⊩ pair a b : cross A B
| typeSum A B (tag:bool) v : Gamma ⊩ v : (if tag then A else B) -> Gamma ⊩ inj tag v : Sigma A B
| typeThunk c A : Gamma ⊢ c : A -> Gamma ⊩ thunk c : U A
where "Gamma ⊩ v : A" := (value_typing Gamma v A)
with computation_typing (Gamma:environment) : comp -> comptype -> Type :=
| typeCone : Gamma ⊢ cu : cone
| typeLambda x c A B : (x,A)::Gamma ⊢ c : B -> Gamma ⊢ lambda x c : arrow A B
| typeLetin c1 x c2 A B : Gamma ⊢ c1 : F A -> (x,A)::Gamma ⊢ c2 : B -> Gamma ⊢ letin c1 x c2 : B
| typeRet v A : Gamma ⊩ v : A -> Gamma ⊢ ret v : F A
| typeApp c v A B : Gamma ⊢ c : arrow A B -> Gamma ⊩ v : A -> Gamma ⊢ Syntax.app c v : B
| typeTuple c1 c2 B1 B2 : Gamma ⊢ c1 : B1 -> Gamma ⊢ c2 : B2 -> Gamma ⊢ tuple c1 c2 : Pi B1 B2
| typeProj (tag:bool) c B1 B2 : Gamma ⊢ c : Pi B1 B2 -> Gamma ⊢ proj tag c : (if tag then B1 else B2)
| typeForce v A : Gamma ⊩ v : U A -> Gamma ⊢ force v : A
| typeCaseZ v A : Gamma ⊩ v : zero -> Gamma ⊢ caseZ v : A
| typeCaseS v x a y b A1 A2 C : Gamma ⊩ v : Sigma A1 A2 ->
    (x,A1)::Gamma ⊢ a : C -> (y,A2)::Gamma ⊢ b : C -> Gamma ⊢ caseS v x a y b : C
| typeCaseP v x y c A B C : Gamma ⊩ v : cross A B -> (y,B)::(x,A)::Gamma ⊢ c : C ->
    Gamma ⊢ caseP v x y c : C
where "Gamma ⊢ c : A" := (computation_typing Gamma c A).
