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

(* Compare variable occurrences in the two stacks of enclosing binders. *)
Fixpoint same_var (env:list (nat*nat)) (x y:nat) : bool :=
  match env with
  | nil => Nat.eqb x y
  | (a,b)::tl => if Nat.eqb x a then Nat.eqb y b
                   else if Nat.eqb y b then false else same_var tl x y end.
Fixpoint alpha_at env (s t:dtype) : bool :=
  match s,t with
  | Var x,Var y => same_var env x y | Leaf,Leaf => true
  | All x a,All y b => alpha_at ((x,y)::env) a b
  | Stem a,Stem b | Asf a,Asf b => alpha_at env a b
  | Funty a b,Funty c d | Fork a b,Fork c d => alpha_at env a c && alpha_at env b d
  | _,_ => false end.
Definition alpha s t := alpha_at nil s t = true.

Fixpoint resolve (x:nat) (env:list (nat*nat)) : option nat :=
  match env with nil => None | (a,b)::tl => if Nat.eqb x a then Some b else resolve x tl end.
(* Rename enclosing binders explicitly, choosing names above the input and replacement. *)
Fixpoint replace_at (env:list (nat*nat)) (next x:nat) (u t:dtype) : dtype :=
  match t with
  | Var y => match resolve y env with Some z => Var z
             | None => if Nat.eqb y x then u else Var y end
  | All y a => All next (replace_at ((y,next)::env) (S next) x u a)
  | Leaf => Leaf | Stem a => Stem (replace_at env next x u a)
  | Asf a => Asf (replace_at env next x u a)
  | Fork a b => Fork (replace_at env next x u a) (replace_at env next x u b)
  | Funty a b => Funty (replace_at env next x u a) (replace_at env next x u b) end.
Definition replace x u t := replace_at nil (Nat.max (ceiling u) (ceiling t)) x u t.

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
