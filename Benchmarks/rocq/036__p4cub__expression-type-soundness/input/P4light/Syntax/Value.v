From Coq Require Import ZArith.BinInt Lists.List Strings.String.

Import ListNotations.

From Poulet4 Require Import Utils.AList P4light.Syntax.Syntax Utils.ForallMap.

From Poulet4.P4light.Syntax Require P4String P4Int Typed.

Section Value.

Inductive ValueBase {bit : Type} :=
  | ValBaseNull
  | ValBaseBool (_: bit)
  | ValBaseInteger (_: Z)
  | ValBaseBit (value: list bit)
  | ValBaseInt (value: list bit)
  | ValBaseVarbit (max: N) (value: list bit)
  | ValBaseString (_: string)
  | ValBaseTuple (_: list (@ValueBase bit))
  | ValBaseError (_: string)
  | ValBaseMatchKind (_: string)
  | ValBaseStruct (fields: StringAList (@ValueBase bit))
  | ValBaseHeader (fields: StringAList (@ValueBase bit)) (is_valid: bit)
  | ValBaseUnion (fields: StringAList (@ValueBase bit))
  | ValBaseStack (headers: list (@ValueBase bit)) (next: N)
  | ValBaseEnumField (typ_name: string) (enum_name: string)
  | ValBaseSenumField (typ_name: string) (value: (@ValueBase bit)).

Inductive ValueSet:=
  | ValSetSingleton (value: (@ValueBase bool))
  | ValSetUniversal
  | ValSetMask (value: (@ValueBase bool)) (mask: (@ValueBase bool))
  | ValSetRange (lo: (@ValueBase bool)) (hi: (@ValueBase bool))
  | ValSetProd (_: list ValueSet)
  | ValSetLpm (nbits: N) (value: (@ValueBase bool))
  | ValSetValueSet (size: N) (members: list (list ValueSet)) (sets: list ValueSet).

Context {tags_t : Type}.

Section ValBaseInd.

Variable bit : Type.

Notation V := (@ValueBase bit).

Variable P : V -> Prop.

Hypothesis HNull : P ValBaseNull.
Hypothesis HBool : forall b, P (ValBaseBool b).
Hypothesis HInteger : forall z, P (ValBaseInteger z).
Hypothesis HBit : forall n, P (ValBaseBit n).
Hypothesis HInt : forall z, P (ValBaseInt z).
Hypothesis HVarbit : forall w n, P (ValBaseVarbit w n).
Hypothesis HString : forall s, P (ValBaseString s).
Hypothesis HTuple : forall vs,
    Forall P vs -> P (ValBaseTuple vs).
Hypothesis HError : forall err, P (ValBaseError err).
Hypothesis HMatchKind : forall mk, P (ValBaseMatchKind mk).
Hypothesis HStruct : forall vs,
    Forall (fun '(_,v) => P v) vs -> P (ValBaseStruct vs).
Hypothesis HHeader : forall vs b,
    Forall (fun '(_,v) => P v) vs -> P (ValBaseHeader vs b).
Hypothesis HUnion : forall vs,
    Forall (fun '(_,v) => P v) vs -> P (ValBaseUnion vs).
Hypothesis HStack : forall vs i,
    Forall P vs -> P (ValBaseStack vs i).
Hypothesis HEnumField : forall t x, P (ValBaseEnumField t x).
Hypothesis HSenumField : forall t v,
    P v -> P (ValBaseSenumField t v).

End ValBaseInd.

Section ValueSetInd.

Variable P : ValueSet -> Prop.

Hypothesis HSingleton : forall value, P (ValSetSingleton value).
Hypothesis HUniversal : P ValSetUniversal.
Hypothesis HMask : forall value mask, P (ValSetMask value mask).
Hypothesis HRange : forall lo hi, P (ValSetRange lo hi).
Hypothesis HProd : forall l, Forall P l -> P (ValSetProd l).
Hypothesis HLpm : forall nbits value, P (ValSetLpm nbits value).
Hypothesis HValueSet :
  forall size members sets,
    Forall (Forall P) members -> Forall P sets -> P (ValSetValueSet size members sets).

End ValueSetInd.

End Value.
