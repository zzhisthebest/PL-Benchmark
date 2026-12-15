Require Export cbpv.common.effects cbpv.common.coeffects cbpv.autosubst2.fintype.

Section Tm.

Inductive Tm (nTm : nat) : Type :=
  | var_Tm : (fin) (nTm) -> Tm (nTm)
  | abs : Q   -> Tm  ((S) nTm) -> Tm (nTm)
  | app : Tm  (nTm) -> Tm  (nTm) -> Tm (nTm)
  | unit : Tm (nTm)
  | seq : Tm  (nTm) -> Tm  (nTm) -> Tm (nTm)
  | inl : Tm  (nTm) -> Tm (nTm)
  | inr : Tm  (nTm) -> Tm (nTm)
  | prod : Tm  (nTm) -> Tm  (nTm) -> Tm (nTm)
  | fst : Tm  (nTm) -> Tm (nTm)
  | snd : Tm  (nTm) -> Tm (nTm)
  | case : Q   -> Tm  (nTm) -> Tm  ((S) nTm) -> Tm  ((S) nTm) -> Tm (nTm)
  | box : Q   -> Tm  (nTm) -> Tm (nTm)
  | unbox : Q   -> Tm  (nTm) -> Tm  ((S) nTm) -> Tm (nTm)
  | ret : Tm  (nTm) -> Tm (nTm)
  | bind : Q   -> Tm  (nTm) -> Tm  ((S) nTm) -> Tm (nTm)
  | coerce : Tm  (nTm) -> Tm (nTm)
  | tickT : Tm (nTm).

End Tm.

Section Ty.

Inductive Ty  : Type :=
  | Unit : Ty
  | Sum : Ty   -> Ty   -> Ty
  | With : Ty   -> Ty   -> Ty
  | Abs : Q   -> Ty   -> Ty   -> Ty
  | Box : Q   -> Ty   -> Ty
  | Mon : E   -> Ty   -> Ty .

End Ty.

Arguments var_Tm {nTm}.

Arguments abs {nTm}.

Arguments app {nTm}.

Arguments unit {nTm}.

Arguments seq {nTm}.

Arguments inl {nTm}.

Arguments inr {nTm}.

Arguments prod {nTm}.

Arguments fst {nTm}.

Arguments snd {nTm}.

Arguments case {nTm}.

Arguments box {nTm}.

Arguments unbox {nTm}.

Arguments ret {nTm}.

Arguments bind {nTm}.

Arguments coerce {nTm}.

Arguments tickT {nTm}.

Notation "x '__Tm'" := (var_Tm x) (at level 5, format "x __Tm") : subst_scope.

Notation "'var'" := (var_Tm) (only printing, at level 1) : subst_scope.
