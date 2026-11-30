Require Import Coq.Lists.List.

Require Import Coq.Program.Program.

Require Import Coq.Strings.String.

Require Import Coq.PArith.BinPosDef.

Require Import Coq.NArith.BinNatDef.

Require Import Poulet4.P4light.Syntax.Typed.

Require Import Poulet4.P4light.Syntax.Syntax.

Require Export Poulet4.Utils.Maps VST.zlist.Zlist.

Require Import Poulet4.P4light.Syntax.P4Notations.

Require Import String.

Import ListNotations.

Section SyntaxUtil.

Context {tags_t: Type} {inhabitant_tags_t : Inhabitant tags_t}.

Variable default_tag: tags_t.

Notation P4Int := (P4Int.t tags_t).

Notation P4String := (P4String.t tags_t).

Definition pos_of_N (n : N) : positive :=
  match n with
  | N0 => 1
  | Npos p => p
  end.

End SyntaxUtil.

Section ExprInd.

Context {tags_t: Type}.

Notation P4String := (P4String.t tags_t).

Notation P4Int := (P4Int.t tags_t).

Notation Expression := (@Expression tags_t).

Variable P: Expression -> Prop.

End ExprInd.
