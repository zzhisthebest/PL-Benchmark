Require Import Utf8.

Require Import RelationClasses Morphisms.

Require Vector.

Declare Scope bind_scope.

Delimit Scope bind_scope with bind.

Local Open Scope bind_scope.

Section EqualityIndexedTypes.

Context {Obj : Type}.

Class EqIndCore (T : Obj → Obj → Type) :=
    equal A B : T A B → T A B → Prop.

End EqualityIndexedTypes.

Notation " f ≡ g " := (equal _ _ f%bind g%bind) (at level 70, no associativity) : bind_scope.

Section Arrows.

Context {Obj : Type}.

Class ArrowCore (Arr : Obj → Obj → Type) : Type :=
    { arrow_id A : Arr A A;
      arrow_comp {A B C} : Arr B C → Arr A B → Arr A C
    }.

Notation " 'ı' " := (arrow_id _) : bind_scope.

Notation " f ∘ g " := (arrow_comp f%bind g%bind) (at level 40, left associativity) : bind_scope.

Context {Arr : Obj → Obj → Type} {ArrEq : EqIndCore Arr} {AC : ArrowCore Arr}.

Class FunctorCore (F : Obj → Type) :=
    fmap : ∀ {A B}, (Arr A B) → F A → F B.

End Arrows.

Module ArrowNotations.

End ArrowNotations.

Notation " 'ı' " := (arrow_id _) : bind_scope.

Notation " f ∘ g " := (arrow_comp f%bind g%bind) (at level 40, left associativity) : bind_scope.

Section Substitutions.

Context {Obj : Type}.

Context {Arr : Obj → Obj → Type} {EqArr : EqIndCore Arr} {AC : ArrowCore Arr}.

Context {Sub : Obj → Obj → Type} {EqSub : EqIndCore Sub} {SC : ArrowCore Sub}.

Class BindCore (F : Obj → Type) :=
      bind : ∀ {A B}, (Sub A B) → F A → F B.

End Substitutions.

Module SubNotations.

End SubNotations.

Section Lifting.

Context {Obj : Type}.

Class LiftableCore (Arr : Obj → Obj → Type) (G : Obj → Obj) :=
    lift : ∀ {A B}, Arr A B → Arr (G A) (G B).

Notation " f ↑ " := (lift f%bind) (at level 30) : bind_scope.

End Lifting.

Notation " f ↑ " := (lift f%bind) (at level 30) : bind_scope.

Section Shifting.

Context {Obj : Type}.

Class ShiftableCore (Arr : Obj → Obj → Type) (Inc : Obj → Obj) : Type :=
    mk_shift : ∀ A : Obj, Arr A (Inc A).

Global Arguments mk_shift {Arr Inc _ A}.

Definition shift
             {Arr : Obj → Obj → Type}
             {F   : Obj → Type} {MapF : FunctorCore F}
             {Inc : Obj → Obj} {Sh : ShiftableCore Arr Inc}
             {A : Obj}
             (a : F A) : F (Inc A) := fmap mk_shift a.

Context (Arr : Obj → Obj → Type) {EqArr : EqIndCore Arr} {AC : ArrowCore Arr}.

Context (Sub : Obj → Obj → Type) {EqSub : EqIndCore Sub} {SC : ArrowCore Sub}.

Context (Inc : Obj → Obj) {Sh : ShiftableCore Arr Inc}.

End Shifting.

Section Substituting.

Context {Obj : Type}.

Class SubstitutableCore
        (Sub : Obj → Obj → Type) (F : Obj → Type) (Inc : Obj → Obj) : Type :=
    mk_subst : ∀ {A : Obj} (x : F A), Sub (Inc A) A.

Definition subst
             {Sub : Obj → Obj → Type}
             {G   : Obj → Type} {BindG : BindCore G}
             {F   : Obj → Type} {Inc : Obj → Obj} {Sb : SubstitutableCore Sub F Inc}
             {A : Obj}
             (a : G (Inc A)) (v : F A) : G A := bind (mk_subst v) a.

Context (Arr : Obj → Obj → Type) {EqArr : EqIndCore Arr} {AC : ArrowCore Arr}.

Context (Sub : Obj → Obj → Type) {EqSub : EqIndCore Sub} {SC : ArrowCore Sub}.

Context (F : Obj → Type) (Inc : Obj → Obj) {Sb : SubstitutableCore Sub F Inc}.

End Substituting.
