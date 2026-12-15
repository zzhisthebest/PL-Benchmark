Require Import Utf8.

Require Import Binding.Core.

Require Import Binding.Inc.

Require Import Morphisms.

Class SetPureCore (F : Set → Type) : Type :=
  set_pure : ∀ A : Set, A → F A.

Arguments set_pure {F _ A}.

Record Arr (A B : Set) : Type :=
  { apply_arr : A → B
  }.

Notation " A '[→]' B " := (Arr A B) (at level 100, no associativity) : type_scope.

Arguments apply_arr {A B}.

Coercion apply_arr : Arr >-> Funclass.

Record Sub {F : Set → Type} {FP : SetPureCore F} (A B : Set) : Type :=
  { apply_sub : A → F B
  }.

Notation " A '[⇒]' B " := (Sub A B) (at level 100, no associativity) : type_scope.

Arguments apply_sub {F FP A B}.

Coercion apply_sub : Sub >-> Funclass.

Section SetInstances.

Context {F : Set → Type} {FP : SetPureCore F}.

Context {MapF : FunctorCore (Arr := Arr) F}.

Context {BndF : BindCore (Sub := Sub) F}.

Definition incFun (A B : Set) (f : Arr A B) : inc A → inc B := inc_map f.

Global Instance IncMap : FunctorCore inc := incFun.

Global Instance ALiftableCore_inc : LiftableCore Arr inc :=
    { lift A B f := {| apply_arr := fmap f |} }.

Global Instance ShiftableCore_inc : ShiftableCore Arr inc :=
    λ A, {| apply_arr := VS |}.

Global Instance SLiftableCore_inc : LiftableCore Sub inc :=
    { lift A B f :=
        {| apply_sub := λ x,
                        match x with
                        | VZ   => set_pure VZ
                        | VS y => shift (f y)
                        end
        |}
    }.

Global Instance SubstitutableCore_inc : SubstitutableCore Sub F inc :=
    λ A v,
    {| apply_sub := λ x,
                    match x with
                    | VZ => v
                    | VS y => set_pure y
                    end
    |}.

End SetInstances.

Arguments set_pure {F _ A} /.
