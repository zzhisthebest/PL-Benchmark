Require Import Coq.Strings.String.

Require Import Coq.Classes.EquivDec.

Require Import Coq.Bool.Bool.

Require Import Coq.Lists.List.

Require Poulet4.Utils.AList Poulet4.Utils.AListUtil.

Import ListNotations.

Record t (tags_t: Type) :=
  { tags: tags_t;
    str: string }.

Arguments tags {tags_t}.

Arguments str {tags_t}.

Definition equiv [tags_t: Type] (s1 s2: t tags_t) : Prop :=
  s1.(str) = s2.(str).

#[global] Instance EquivEquivalence (tags_t : Type) : Equivalence (@equiv tags_t) :=
  ltac:(constructor;
    [ constructor
    | intros [] [] H; unfold equiv in *; simpl in *; subst; auto
    | intros [] [] [] H1 H2; unfold equiv in *; simpl in *; subst; auto ]).

Section AList.

Variables tags_t V : Type.

Definition AList := AList.AList (t tags_t) V (@equiv tags_t).

End AList.
