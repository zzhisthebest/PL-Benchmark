Require Export cbpv.common.effects cbpv.common.coeffects cbpv.autosubst2.fintype.

Section ValTyCompTy.

Inductive ValTy  : Type :=
  | VUnit : ValTy
  | VThunk : E   -> CompTy   -> ValTy
  | VPair : ValTy   -> ValTy   -> ValTy
  | VSum : ValTy   -> ValTy   -> ValTy
 with CompTy  : Type :=
  | CAbs : Q   -> ValTy   -> CompTy   -> CompTy
  | CF : Q   -> ValTy   -> CompTy
  | CPair : CompTy   -> CompTy   -> CompTy .

End ValTyCompTy.

Section ValComp.

Inductive Val (nVal : nat) : Type :=
  | var_Val : (fin) (nVal) -> Val (nVal)
  | vUnit : Val (nVal)
  | vThunk : Comp  (nVal) -> Val (nVal)
  | vPair : Val  (nVal) -> Val  (nVal) -> Val (nVal)
  | vInl : Val  (nVal) -> Val (nVal)
  | vInr : Val  (nVal) -> Val (nVal)
 with Comp (nVal : nat) : Type :=
  | cAbs : Q   -> Comp  ((S) nVal) -> Comp (nVal)
  | cApp : Comp  (nVal) -> Val  (nVal) -> Comp (nVal)
  | cForce : Val  (nVal) -> Comp (nVal)
  | cSplit : Q   -> Val  (nVal) -> Comp  ((S) ((S) nVal)) -> Comp (nVal)
  | cRet : Q   -> Val  (nVal) -> Comp (nVal)
  | cLet : Q   -> Comp  (nVal) -> Comp  ((S) nVal) -> Comp (nVal)
  | cPair : Comp  (nVal) -> Comp  (nVal) -> Comp (nVal)
  | cFst : Comp  (nVal) -> Comp (nVal)
  | cSnd : Comp  (nVal) -> Comp (nVal)
  | cSeq : Val  (nVal) -> Comp  (nVal) -> Comp (nVal)
  | cCase : Q   -> Val  (nVal) -> Comp  ((S) nVal) -> Comp  ((S) nVal) -> Comp (nVal)
  | cTick : Comp (nVal)
  | cLet0 : Comp  (nVal) -> Comp  ((S) nVal) -> Comp (nVal).

End ValComp.

Arguments var_Val {nVal}.

Arguments vUnit {nVal}.

Arguments vThunk {nVal}.

Arguments vPair {nVal}.

Arguments vInl {nVal}.

Arguments vInr {nVal}.

Arguments cAbs {nVal}.

Arguments cApp {nVal}.

Arguments cForce {nVal}.

Arguments cSplit {nVal}.

Arguments cRet {nVal}.

Arguments cLet {nVal}.

Arguments cPair {nVal}.

Arguments cFst {nVal}.

Arguments cSnd {nVal}.

Arguments cSeq {nVal}.

Arguments cCase {nVal}.

Arguments cTick {nVal}.

Arguments cLet0 {nVal}.

Notation "x '__Val'" := (var_Val x) (at level 5, format "x __Val") : subst_scope.

Notation "'var'" := (var_Val) (only printing, at level 1) : subst_scope.
