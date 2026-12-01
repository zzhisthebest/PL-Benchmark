namespace TreeCalculus

abbrev NameBytes := List UInt8

inductive Tree where
  | Ref (x : NameBytes) | Node | App (f a : Tree)
open Tree
local infixl:65 " ⋅ " => Tree.App

def K := Node ⋅ Node
def S1 (x : Tree) := Node ⋅ (Node ⋅ x)
def I := S1 K ⋅ K

inductive Step : Tree → Tree → Prop where
  | k : Step (Node ⋅ Node ⋅ y ⋅ z) y
  | s : Step (Node ⋅ (Node ⋅ x) ⋅ y ⋅ z) (x ⋅ z ⋅ (y ⋅ z))
  | leaf : Step (Node ⋅ (Node ⋅ w ⋅ x) ⋅ y ⋅ Node) w
  | stem : Step (Node ⋅ (Node ⋅ w ⋅ x) ⋅ y ⋅ (Node ⋅ z)) (x ⋅ z)
  | fork : Step (Node ⋅ (Node ⋅ w ⋅ x) ⋅ y ⋅ (Node ⋅ z₁ ⋅ z₂)) (y ⋅ z₁ ⋅ z₂)
  | appL : Step m m' → Step (m ⋅ n) (m' ⋅ n)
  | appR : Step n n' → Step (m ⋅ n) (m ⋅ n')

def occurs (x : NameBytes) : Tree → Bool
  | Ref y => x == y
  | Node => false
  | App m n => occurs x m || occurs x n

def star (x : NameBytes) : Tree → Tree
  | Ref y => if x == y then I else K ⋅ Ref y
  | Node => K ⋅ Node
  | App m n => if occurs x (m ⋅ n) then S1 (star x m) ⋅ star x n else K ⋅ (m ⋅ n)

def wait2 (m n x : Tree) := S1 (S1 (S1 (K ⋅ m) ⋅ (K ⋅ n)) ⋅ (K ⋅ x)) ⋅ I
def omega21 := K ⋅ (Node ⋅ (Node ⋅ I))
def omega22 := star [119] (star [102] (wait2 (Ref [119]) (Ref [119]) (Ref [102])))

inductive Dtype where
  | Var (i : Nat) | Quant (t : Dtype) | Funty (a b : Dtype)
  | Leaf | Stem (a : Dtype) | Fork (a b : Dtype) | Asf (a : Dtype)
open Dtype

def program_type : Tree → Dtype
  | Node => Leaf
  | App p q => match program_type p with
    | Leaf => Stem (program_type q)
    | Stem a => Fork a (program_type q)
    | Var _ | Quant _ | Funty _ _ | Fork _ _ | Asf _ => Funty Leaf Leaf
  | Ref _ => Funty Leaf Leaf

def relocate (i k n : Nat) := if k ≤ i then n+i else i

def lift_rec : Dtype → Nat → Nat → Dtype
  | Var i,k,n => Var (relocate i k n)
  | Leaf,_,_ => Leaf
  | Stem a,k,n => Stem (lift_rec a k n)
  | Fork a b,k,n => Fork (lift_rec a k n) (lift_rec b k n)
  | Funty a b,k,n => Funty (lift_rec a k n) (lift_rec b k n)
  | Quant a,k,n => Quant (lift_rec a (k+1) n)
  | Asf a,k,n => Asf (lift_rec a k n)

def lift (n : Nat) (a : Dtype) := lift_rec a 0 n
def insert_Var (a : Dtype) (i k : Nat) :=
  if k < i then Var (i-1) else if k = i then lift k a else Var i

def subst_rec : Dtype → Dtype → Nat → Dtype
  | Var i,b,k => insert_Var b i k
  | Leaf,_,_ => Leaf
  | Stem a,b,k => Stem (subst_rec a b k)
  | Fork a c,b,k => Fork (subst_rec a b k) (subst_rec c b k)
  | Funty a c,b,k => Funty (subst_rec a b k) (subst_rec c b k)
  | Quant a,b,k => Quant (subst_rec a b (k+1))
  | Asf a,b,k => Asf (subst_rec a b k)
def subst (a b : Dtype) := subst_rec a b 0

def get (x : NameBytes) : List (NameBytes × Dtype) → Option Dtype
  | [] => none
  | (s,t) :: rest => if s == x then some t else get x rest
def quant : Nat → Dtype → Dtype
  | 0,t => t
  | n+1,t => quant n (Quant t)
def variant (pos : Bool) (k : Nat) : Dtype → Bool
  | Var n => if k == n then pos else true
  | Quant t => variant pos (k+1) t
  | Funty a b => variant (!pos) k a && variant pos k b
  | Leaf => true
  | Stem a | Asf a => variant pos k a
  | Fork a b => variant pos k a && variant pos k b
def covariant (t : Dtype) := variant true 0 t = true

def omega21_ty := program_type omega21
def omega22_ty := program_type omega22
def omega2_ty := Fork (Stem omega21_ty) omega22_ty
def eval_ty := quant 1 (Funty (Var 0) (Asf (Var 0)))
def eager_ty := quant 2 (Funty (Funty (Var 0) (Var 1)) (Funty (Var 0) (Var 1)))
def bfff_aug (u : Dtype) := Fork (Stem (Fork Leaf eval_ty)) (Asf u)
def bffs_aug (u : Dtype) := Fork (Stem (Fork Leaf eager_ty)) (bfff_aug u)

inductive subtype : Dtype → Dtype → Prop where

  | sub_zero : subtype ty ty
  | sub_trans : subtype ty1 ty2 → subtype ty2 ty3 → subtype ty1 ty3

  | sub_stem : subtype uty1 uty2 → subtype (Stem uty1) (Stem uty2)
  | sub_fork : subtype uty1 uty2 → subtype vty1 vty2 →
                                         subtype (Fork uty1 vty1) (Fork uty2 vty2)
  | sub_asf : subtype uty1 uty2 → subtype (Asf uty1) (Asf uty2)
  | sub_funty : subtype uty2 uty1 → subtype vty1 vty2 →
                                          subtype (Funty uty1 vty1) (Funty uty2 vty2)
  | sub_quant : subtype vty1 vty2 → subtype (Quant vty1) (Quant vty2)

  | sub_quant_stem: subtype (Quant (Stem uty)) (Stem (Quant uty))
  | sub_quant_fork: subtype (Quant (Fork uty vty)) (Fork (Quant uty) (Quant vty))
  | sub_quant_asf: subtype (Quant (Asf uty)) (Asf (Quant uty))
  | sub_dist: subtype (Quant (Funty uty vty)) (Funty (Quant uty) (Quant vty))

  | sub_inst : subtype (Quant ty) (subst ty u)
  | sub_lift: subtype ty (Quant (lift 1 ty))

  | sub_leaf_fun: subtype Leaf (Funty uty (Stem uty))
  | sub_stem_fun: subtype (Stem uty) (Funty vty (Fork uty vty))

  | sub_fork_leaf: subtype (Fork Leaf uty) (Funty vty uty)
  | sub_fork_stem: 
    subtype (Fork (Stem (Funty uty (Funty vty wty))) (Funty uty vty)) (Funty uty wty)
  | sub_fork_fork_leaf: 
    subtype (Fork (Fork uty vty) wty) (Funty Leaf uty)
  | sub_fork_fork_stem: 
      subtype (Fork (Fork uty (Funty vty1 vty2)) wty) (Funty (Stem vty1) vty2)
  | sub_fork_fork_fork: 
      subtype (Fork (Fork uty vty) (Funty wty1 (Funty wty2 wty3))) (Funty (Fork wty1 wty2) wty3)

  | sub_recursion: 
      subtype omega2_ty
              (Funty
                 omega2_ty
                 (Funty
                    (Funty (quant k (Funty uty vty)) (quant k (Funty uty vty)))
                    (quant k (Funty uty vty))))
  | sub_tree: 
    covariant ty →
    subtype (Fork
               (Fork
                  (subst ty Leaf)
                  (quant 1 (Funty (Var 0) (subst (lift_rec ty 1 1) (Stem (Var 0))))))
               (quant
                  2
                  (Funty
                     (Var 1)
                     (Funty (Var 0) (subst (lift_rec ty 1 2) (Fork (Var 1) (Var 0)))))
            ))
            (Funty uty (subst ty uty))
  | sub_to_asf: subtype ty (Asf ty)
  | sub_from_asf: subtype (Asf (Funty uty vty)) (Funty uty vty)
  | sub_bffs: subtype (Fork (Stem (bffs_aug uty)) (Asf vty)) (Asf (Fork (Stem uty) vty))
  | sub_bfff : subtype (Fork (Fork uty (Asf vty)) (bfff_aug wty))
                                         (Asf (Fork (Fork uty vty) wty))

inductive derive : List (NameBytes × Dtype) → Tree → Dtype → Prop where
  | ref : get x g = some u → subtype u t → derive g (Ref x) t
  | node : subtype Leaf u → derive g Node u
  | app : derive g m (Funty u t) → derive g n u → derive g (m ⋅ n) t

theorem reduction_preserves_typing : ∀ g m ty, derive g m ty → ∀ n, Step m n → derive g n ty := by
  sorry

end TreeCalculus
