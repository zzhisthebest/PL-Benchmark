Require Import String Arith Lia Bool List Nat Datatypes.

Require Import terms.

Open Scope string_scope.

Open Scope nat_scope.

Open Scope tree_scope.

Set Default Proof Using "Type".

Inductive dtype : Set :=
| Var (x:nat) | All (x:nat) (body:dtype)
| Funty (a b:dtype) | Leaf | Stem (a:dtype) | Fork (a b:dtype) | Asf (a:dtype).

Fixpoint height (t:dtype) : nat :=
  match t with
  | Var _ | Leaf => 1 | All _ a | Stem a | Asf a => S (height a)
  | Funty a b | Fork a b => S (Nat.max (height a) (height b)) end.

Fixpoint ceiling (t:dtype) : nat :=
  match t with
  | Var x => S x | Leaf => 0 | All x a => Nat.max (S x) (ceiling a)
  | Stem a | Asf a => ceiling a
  | Funty a b | Fork a b => Nat.max (ceiling a) (ceiling b) end.

Fixpoint free (x:nat) (t:dtype) : bool :=
  match t with
  | Var y => Nat.eqb x y | Leaf => false
  | All y a => negb (Nat.eqb x y) && free x a
  | Stem a | Asf a => free x a
  | Funty a b | Fork a b => free x a || free x b end.

Fixpoint positive (p:bool) (x:nat) (t:dtype) : bool :=
  match t with
  | Var y => if Nat.eqb x y then p else true | Leaf => true
  | All y a => Nat.eqb x y || positive p x a
  | Funty a b => positive (negb p) x a && positive p x b
  | Fork a b => positive p x a && positive p x b
  | Stem a | Asf a => positive p x a end.

Definition exchange (x y a:nat) :=
  if Nat.eqb x a then y else if Nat.eqb y a then x else a.
Fixpoint swap x y t :=
  match t with
  | Var a => Var (exchange x y a)
  | All a q => All (exchange x y a) (swap x y q)
  | Leaf => Leaf | Stem q => Stem (swap x y q) | Asf q => Asf (swap x y q)
  | Fork a b => Fork (swap x y a) (swap x y b)
  | Funty a b => Funty (swap x y a) (swap x y b) end.
(* Abstractions agree if swapping both binders to a common fresh atom
   makes their bodies agree. No conversion to indices is used. *)
Inductive alpha : dtype -> dtype -> Prop :=
| ae_var : forall x, alpha (Var x) (Var x)
| ae_leaf : alpha Leaf Leaf
| ae_stem : forall a b, alpha a b -> alpha (Stem a) (Stem b)
| ae_asf : forall a b, alpha a b -> alpha (Asf a) (Asf b)
| ae_fork : forall a b c d, alpha a c -> alpha b d -> alpha (Fork a b) (Fork c d)
| ae_fun : forall a b c d, alpha a c -> alpha b d -> alpha (Funty a b) (Funty c d)
| ae_all : forall x a y b z, z <> x -> z <> y -> free z a = false -> free z b = false ->
           alpha (swap x z a) (swap y z b) -> alpha (All x a) (All y b).

Fixpoint replace_fuel fuel x u t :=
  match fuel with 0 => t | S k =>
  match t with
  | Var y => if Nat.eqb x y then u else Var y
  | All y a => if Nat.eqb x y then t else
               if free y u then
                 let z := Nat.max (S x) (Nat.max (ceiling t) (ceiling u)) in
                 All z (replace_fuel k x u (swap y z a))
               else All y (replace_fuel k x u a)
  | Leaf => Leaf | Stem a => Stem (replace_fuel k x u a)
  | Asf a => Asf (replace_fuel k x u a)
  | Fork a b => Fork (replace_fuel k x u a) (replace_fuel k x u b)
  | Funty a b => Funty (replace_fuel k x u a) (replace_fuel k x u b) end end.
Definition replace x u t := replace_fuel (height t) x u t.

Fixpoint bind_many (xs:list nat) (t:dtype) := match xs with nil => t | x::r => All x (bind_many r t) end.

Fixpoint  program_type p :=
  match p with
  | Node => Leaf
  | p1 @ p2 =>
    match program_type p1 with
      Leaf => Stem (program_type p2)
    | Stem ty1 => Fork ty1 (program_type p2)
    | _ => Funty Leaf Leaf
    end
  | _ => Funty Leaf Leaf
  end.

Fixpoint get x (gamma: list (string * dtype)) :=
  match gamma with
  | (s,ty)::gamma1 => if (s =? x)%string then Some ty else get x gamma1
  | _ => None
  end.
