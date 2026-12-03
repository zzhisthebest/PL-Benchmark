Require Import String Arith Lia Bool List Nat Datatypes.

Require Import terms.

Open Scope string_scope.

Open Scope nat_scope.

Open Scope tree_scope.

Set Default Proof Using "Type".

(* Under a binder, None is the nearest bound variable and Some moves
   outward one binder. At the root, variables are free atoms, never offsets. *)
Inductive syn (A:Type) : Type :=
| V (x:A) | Q (body:syn (option A)) | Arr (l r:syn A) | Lf
| St (a:syn A) | Fk (a b:syn A) | Af (a:syn A).
Arguments V {A}. Arguments Q {A}. Arguments Arr {A}. Arguments Lf {A}.
Arguments St {A}. Arguments Fk {A}. Arguments Af {A}.
Fixpoint ren {A B} (f:A->B) (t:syn A) : syn B :=
  match t with
  | V x => V (f x) | Q b => Q (ren (option_map f) b)
  | Arr a b => Arr (ren f a) (ren f b) | Lf => Lf | St a => St (ren f a)
  | Fk a b => Fk (ren f a) (ren f b) | Af a => Af (ren f a) end.
Fixpoint bind {A B} (f:A->syn B) (t:syn A) : syn B :=
  match t with
  | V x => f x | Q b => Q (bind (fun x => match x with None => V None
                              | Some y => ren (@Some B) (f y) end) b)
  | Arr a b => Arr (bind f a) (bind f b) | Lf => Lf | St a => St (bind f a)
  | Fk a b => Fk (bind f a) (bind f b) | Af a => Af (bind f a) end.
Fixpoint maxatom {A} (key:A->nat) (t:syn A) : nat :=
  match t with V x => key x | Q b => maxatom (fun x => match x with None => 0
                                     | Some y => key y end) b
  | Arr a b | Fk a b => Nat.max (maxatom key a) (maxatom key b)
  | Lf => 0 | St a | Af a => maxatom key a end.
Fixpoint polarity {A} (hit:A->bool) (p:bool) (t:syn A) : bool :=
  match t with V y => if hit y then p else true | Lf => true
  | Q b => polarity (fun y => match y with None => false | Some z => hit z end) p b
  | Arr a b => polarity hit (negb p) a && polarity hit p b
  | Fk a b => polarity hit p a && polarity hit p b
  | St a | Af a => polarity hit p a end.
Definition dtype := syn nat.
Definition Var := @V nat. Definition Funty := @Arr nat. Definition Leaf := @Lf nat.
Definition Stem := @St nat. Definition Fork := @Fk nat. Definition Asf := @Af nat.
Definition abstract_atom x (t:dtype) := Q (ren (fun y => if Nat.eqb x y then None else Some y) t).
Definition replace x (u t:dtype) := bind (fun y => if Nat.eqb x y then u else V y) t.
Definition free x (t:dtype) := Nat.ltb 0 (maxatom (fun y => if Nat.eqb x y then 1 else 0) t).
Definition positive p x (t:dtype) := polarity (Nat.eqb x) p t.

Definition All := abstract_atom.

Fixpoint bind_many (xs:list nat) (t:dtype) := match xs with nil => t | x::r => All x (bind_many r t) end.

Fixpoint  program_type p :=
  match p with
  | Node => Leaf
  | p1 @ p2 =>
    match program_type p1 with
      Lf => Stem (program_type p2)
    | St ty1 => Fork ty1 (program_type p2)
    | _ => Funty Leaf Leaf
    end
  | _ => Funty Leaf Leaf
  end.

Fixpoint get x (gamma: list (string * dtype)) :=
  match gamma with
  | (s,ty)::gamma1 => if (s =? x)%string then Some ty else get x gamma1
  | _ => None
  end.
