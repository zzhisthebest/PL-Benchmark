Set Implicit Arguments.

Require Import Coq.Bool.Bool.

Require Import Stdlib.Init.Sumbool.

Require Import LibExtra.

Generalizable Variables A B.

Declare Scope syntax_scope.

Delimit Scope syntax_scope with S.

Open Scope syntax_scope.

Class Openable (A : Type) := open_rec : nat -> var -> A -> A.

Class FreeVar (A : Type) := fv : A -> vars.

Class SubstVar (A : Type) := subst_var : var -> var -> A -> A.

Bind Scope syntax_scope with Openable FreeVar SubstVar.

Arguments open_rec _ _ _ _ !_ /.

Arguments fv _ _ !_ /.

Arguments subst_var _ _ _ _ !_ /.

Notation "z '/[' x '->' y ']'"
  := (subst_var x y z) (x at level 69, at level 70) : syntax_scope.

Notation open := (open_rec 0).

Fixpoint open_rec_vars `{AS : Openable A} (k: nat) (ys: list var) (X: A): A :=
  match ys with
  | nil => X
  | cons y ys => open_rec_vars (S k) ys (open_rec k y X)
  end.

Notation open_vars := (open_rec_vars 0).

Arguments open_rec_vars _ _ _ !_ _ /.

Parameter typ_label: Set.

Parameter trm_label: Set.

Inductive label: Set :=
| label_typ: typ_label -> label
| label_trm: trm_label -> label.

Class LabelOf (A : Type) := label_of : A -> label.

Arguments label_of _ _ !_ /.

Class GetLabeled (B A : Type) `(LabelOf B) :=
  get_labeld : label -> A -> option B.

Arguments get_labeld _ _ _ _ _ !_ /.

Definition labels_has `{GetLabeled B A} (ds: A) (d: B) :=
  get_labeld (label_of d) ds = Some d.

Definition labels_hasnt `{GetLabeled B A} (ds: A) (l: label) :=
  get_labeld l ds = None.

Class ToList (B A : Type) :=
  to_list : A -> list B.

Arguments to_list _ _ _ !_ /.

Class OfList (B A : Type) :=
  of_list : list B -> A.

Arguments of_list _ _ _ !_ /.

Class ListLike {B A : Type} `(ToList B A) `(OfList B A) :=
  { to_list_of_list : forall x, (of_list (to_list x)) = x;
    of_list_to_list : forall l, (to_list (of_list l)) = l;
  }.

Bind Scope syntax_scope with ToList OfList.

Section About_ListLike.

Context `{ListLike B A}.

Definition length_s xs := length (to_list xs).

End About_ListLike.

Arguments length_s _ _ _ !_ /.

Section ListOfSyntax.

Context {A: Type}.

Section GetLabeled.

Context {L: LabelOf A}.

Fixpoint get_labeld_list (l: label) (ds: list A): option A :=
      match ds with
      | nil => None
      | cons d ds =>
        If label_of d = l then Some d else get_labeld_list l ds
    end.

Instance ListGetLabeled : GetLabeled (list A) L :=
      get_labeld_list.

End GetLabeled.

Context {O: Openable A}.

Context {F: FreeVar A}.

Context {S: SubstVar A}.

Definition open_rec_list : Openable (list A) :=
    (fun n x => List.map (open_rec n x)).

Definition fv_list : FreeVar (list A) :=
    (List.fold_right (fun a acc => union (fv a) acc) \{}).

Arguments open_rec_list /.

Arguments fv_list /.

Instance ListOpenable : Openable (list A) := open_rec_list.

Instance ListFreeVar : FreeVar (list A) := fv_list.

End ListOfSyntax.

Arguments ListOpenable _ _ _ /.

Arguments ListFreeVar _ _ _ /.

Existing Instance ListGetLabeled | 1.

Existing Instance ListOpenable | 1.

Existing Instance ListFreeVar | 1.
