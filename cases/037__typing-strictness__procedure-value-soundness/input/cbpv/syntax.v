Require Export strictness.common.attributes.

Require Export strictness.autosubst2.fintype.

Require Import Psatz.

From Coq Require Export PeanoNat.

From Coq Require Export Bool.

From Coq Require Import FunctionalExtensionality.

Require Import Coq.Program.Equality.

Inductive Kind := ValFlag : Kind | CompFlag : Kind.

Inductive Ty (n : nat) : Kind -> Type :=
  | VUnit : Ty n ValFlag
  | VThunk (γ : attrs n) (B : Ty n CompFlag) : Ty n ValFlag
  | VProd (A1 : Ty n ValFlag) (A2 : Ty n ValFlag) : Ty n ValFlag
  | VSum (A1 : Ty n ValFlag ) (A2 : Ty n ValFlag) : Ty n ValFlag
  | CAbs (q : attr) (A : Ty n ValFlag) (B : Ty n CompFlag) : Ty n CompFlag
  | CF (A : Ty n ValFlag) : Ty n CompFlag
.

Definition ValTy n := Ty n ValFlag.

Definition CompTy n := Ty n CompFlag.

Arguments VUnit {n}.

Arguments VThunk {n}.

Arguments VProd {n}.

Arguments VSum {n}.

Arguments CF {n}.

Arguments CAbs {n}.

Fixpoint map_Ty {n m k} (ξ : attrs n -> attrs m) (T : Ty n k) : Ty m k :=
  match T with
  | VUnit => VUnit
  | VThunk γ B => VThunk (ξ γ) (map_Ty ξ B)
  | VProd A1 A2 => VProd (map_Ty ξ A1) (map_Ty ξ A2)
  | VSum A1 A2 => VSum (map_Ty ξ A1) (map_Ty ξ A2)
  | CF A => CF (map_Ty ξ A)
  | CAbs q' A B => CAbs q' (map_Ty ξ A) (map_Ty ξ B)
  end
.

Definition up_Ty {n k} q (T : Ty n k) : Ty (S n) k := map_Ty (fun γ => q .: γ) T.

Definition up_valTy {n} := @up_Ty n ValFlag.

Infix "A↑" := (up_valTy) (at level 85).

Fixpoint down_ty_until {n k} (A : Ty n k) m (H : m <= n) : Ty m k :=
  match A with
  | VUnit => VUnit
  | VProd A1 A2 => VProd (down_ty_until A1 m H) (down_ty_until A2 m H)
  | VSum A1 A2 => VSum (down_ty_until A1 m H) (down_ty_until A2 m H)
  | VThunk γ B => VThunk (down_env_until γ m H) (down_ty_until B m H)
  | CF A => CF (down_ty_until A m H)
  | CAbs q A B =>
    CAbs q (down_ty_until A m H) (down_ty_until B m H)
  end
.

Definition down_compTy_until {n} := @down_ty_until n CompFlag.

Inductive Val (n : nat) : Type :=
  | vVar (x : fin n) : Val n


  | vUnit : Val n


  | vThunk (M : Comp n) : Val n


  | vPair (V1 :Val n) (V2: Val n) : Val n


  | vInl (V : Val n) : Val n
  | vInr (V : Val n) : Val n

 with Comp (n : nat) : Type :=

  | cRet (V : Val n) : Comp n

  | cLet (M : Comp n) (M' : Comp (S n)) : Comp n


  | cForce (V : Val n) : Comp n


  | cSeq (V : Val n) (M : Comp n) : Comp n


  | cAbs (M : Comp (S n)) : Comp n

  | cApp (M : Comp n) (V : Val n) : Comp n


  | cSplit (V : Val n) (M : Comp (S (S (n)))) : Comp n


  | cCase (V : Val n) (M1 : Comp (S n)) (M2 : Comp (S n)) : Comp n


  | cSub (V : Comp n) : Comp n
.

Arguments vVar {n}.

Arguments vUnit {n}.

Arguments vThunk {n}.

Arguments vPair {n}.

Arguments vInl {n}.

Arguments vInr {n}.

Arguments cRet {n}.

Arguments cLet {n}.

Arguments cForce {n}.

Arguments cSeq {n}.

Arguments cAbs {n}.

Arguments cApp {n}.

Arguments cSplit {n}.

Arguments cCase {n}.

Arguments cSub {n}.
