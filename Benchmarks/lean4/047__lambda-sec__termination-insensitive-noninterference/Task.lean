namespace LambdaSec

axiom functionalExtensionality {α : Sort u} {β : α → Sort v} (f g : (x : α) → β x) :
    (∀ x, f x = g x) → f = g

structure Security where
  Label : Type
  equiv : Label → Label → Prop
  eqv : Equivalence equiv
  decEqv : ∀ x y, Decidable (equiv x y)
  join : Label → Label → Label
  congr : ∀ a b c d, equiv a b → equiv c d → equiv (join a c) (join b d)
  comm : ∀ a b, equiv (join a b) (join b a)
  assoc : ∀ a b c, equiv (join a (join b c)) (join (join a b) c)
  idem : ∀ a, equiv (join a a) a
  bot : Label
  top : Label
  botL : ∀ a, equiv (join bot a) a
  botR : ∀ a, equiv (join a bot) a
  topL : ∀ a, equiv (join top a) top
  topR : ∀ a, equiv (join a top) top
  observer : Label
def order (s : Security) (a b : s.Label) := s.equiv (s.join a b) b

inductive Op where | add | sub | mul | eq | le | lt
inductive Expr where
  | Var : Nat → Expr
  | Lam : Expr → Expr
  | App : Expr → Expr → Expr
  | LetIn : Expr → Expr → Expr
  | Seq : Expr → Expr → Expr
  | UnitE : Expr
  | BoolE : Bool → Expr
  | NatE : Nat → Expr
  | BinOp : Op → Expr → Expr → Expr
  | IfE : Expr → Expr → Expr → Expr
  | Pair : Expr → Expr → Expr
  | Proj1 : Expr → Expr
  | Proj2 : Expr → Expr
  | InjL : Expr → Expr
  | InjR : Expr → Expr
  | Case : Expr → Expr → Expr → Expr
  | Loc : Int → Expr
  | Alloc : Expr → Expr
  | Store : Expr → Expr → Expr
  | Load : Expr → Expr
  | TLam : Expr → Expr
  | TApp : Expr → Expr
  | TLLam : Expr → Expr
  | TLApp : Expr → Expr
  | Pack : Expr → Expr
  | Unpack : Expr → Expr → Expr
  | Fold : Expr → Expr
  | Unfold : Expr → Expr
open Expr
def ext (x : α) (f : Nat → α) : Nat → α
  | 0 => x
  | i+1 => f i
def liftRen (f : Nat → Nat) := ext 0 (fun i => (f i)+1)

def ren (f : Nat → Nat) : Expr → Expr
  | Var a0 => Var (f a0)
  | Lam a0 => Lam (ren (liftRen f) a0)
  | App a0 a1 => App (ren f a0) (ren f a1)
  | LetIn a0 a1 => LetIn (ren f a0) (ren (liftRen f) a1)
  | Expr.Seq a0 a1 => Seq (ren f a0) (ren f a1)
  | UnitE => UnitE
  | BoolE a0 => BoolE a0
  | NatE a0 => NatE a0
  | BinOp a0 a1 a2 => BinOp a0 (ren f a1) (ren f a2)
  | IfE a0 a1 a2 => IfE (ren f a0) (ren f a1) (ren f a2)
  | Pair a0 a1 => Pair (ren f a0) (ren f a1)
  | Proj1 a0 => Proj1 (ren f a0)
  | Proj2 a0 => Proj2 (ren f a0)
  | InjL a0 => InjL (ren f a0)
  | InjR a0 => InjR (ren f a0)
  | Case a0 a1 a2 => Case (ren f a0) (ren (liftRen f) a1) (ren (liftRen f) a2)
  | Loc a0 => Loc a0
  | Alloc a0 => Alloc (ren f a0)
  | Store a0 a1 => Store (ren f a0) (ren f a1)
  | Load a0 => Load (ren f a0)
  | TLam a0 => TLam (ren f a0)
  | TApp a0 => TApp (ren f a0)
  | TLLam a0 => TLLam (ren f a0)
  | TLApp a0 => TLApp (ren f a0)
  | Pack a0 => Pack (ren f a0)
  | Unpack a0 a1 => Unpack (ren f a0) (ren (liftRen f) a1)
  | Fold a0 => Fold (ren f a0)
  | Unfold a0 => Unfold (ren f a0)
def liftSub (f : Nat → Expr) := ext (Var 0) (fun i => ren Nat.succ (f i))

def sub (f : Nat → Expr) : Expr → Expr
  | Var a0 => f a0
  | Lam a0 => Lam (sub (liftSub f) a0)
  | App a0 a1 => App (sub f a0) (sub f a1)
  | LetIn a0 a1 => LetIn (sub f a0) (sub (liftSub f) a1)
  | Expr.Seq a0 a1 => Seq (sub f a0) (sub f a1)
  | UnitE => UnitE
  | BoolE a0 => BoolE a0
  | NatE a0 => NatE a0
  | BinOp a0 a1 a2 => BinOp a0 (sub f a1) (sub f a2)
  | IfE a0 a1 a2 => IfE (sub f a0) (sub f a1) (sub f a2)
  | Pair a0 a1 => Pair (sub f a0) (sub f a1)
  | Proj1 a0 => Proj1 (sub f a0)
  | Proj2 a0 => Proj2 (sub f a0)
  | InjL a0 => InjL (sub f a0)
  | InjR a0 => InjR (sub f a0)
  | Case a0 a1 a2 => Case (sub f a0) (sub (liftSub f) a1) (sub (liftSub f) a2)
  | Loc a0 => Loc a0
  | Alloc a0 => Alloc (sub f a0)
  | Store a0 a1 => Store (sub f a0) (sub f a1)
  | Load a0 => Load (sub f a0)
  | TLam a0 => TLam (sub f a0)
  | TApp a0 => TApp (sub f a0)
  | TLLam a0 => TLLam (sub f a0)
  | TLApp a0 => TLApp (sub f a0)
  | Pack a0 => Pack (sub f a0)
  | Unpack a0 a1 => Unpack (sub f a0) (sub (liftSub f) a1)
  | Fold a0 => Fold (sub f a0)
  | Unfold a0 => Unfold (sub f a0)
def inst (e v : Expr) := sub (ext v Var) e

inductive Val where
  | UnitV | BoolV (b : Bool) | NatV (n : Nat) | LamV (body : Expr)
  | TLamV (body : Expr) | TLLamV (body : Expr) | PairV (v w : Val)
  | InjLV (v : Val) | InjRV (v : Val) | LocV (l : Int) | FoldV (v : Val) | PackV (v : Val)
open Val
def ofVal : Val → Expr
  | UnitV => UnitE
  | BoolV b => BoolE b
  | NatV n => NatE n
  | LamV e => Lam e
  | TLamV e => TLam e
  | TLLamV e => TLLam e
  | PairV v w => Pair (ofVal v) (ofVal w)
  | InjLV v => InjL (ofVal v)
  | InjRV v => InjR (ofVal v)
  | LocV l => Loc l
  | FoldV v => Fold (ofVal v)
  | PackV v => Pack (ofVal v)
def opEval : Op → Nat → Nat → Val
  | .add,a,b => NatV (a+b)
  | .sub,a,b => NatV (a-b)
  | .mul,a,b => NatV (a*b)
  | .eq,a,b => BoolV (a == b)
  | .le,a,b => BoolV (decide (a ≤ b))
  | .lt,a,b => BoolV (decide (a < b))

structure Heap where
  lookup : Int → Option Val
  finite : ∃ ks : List Int, ∀ k, lookup k ≠ none → k ∈ ks
def emptyHeap : Heap := ⟨fun _ => none, ⟨[], fun _ h => (h rfl).elim⟩⟩
def put (h : Heap) (k : Int) (v : Val) : Heap where
  lookup j := if j = k then some v else h.lookup j
  finite := by
    obtain ⟨ks,hk⟩ := h.finite
    refine ⟨k::ks, ?_⟩
    intro i hi
    by_cases he : i = k
    · subst i; exact List.Mem.head _
    · exact List.Mem.tail _ (hk i (by rwa [if_neg he] at hi))

inductive Head : Expr → Heap → Expr → Heap → Prop where
  | beta : Head (App (Lam e) (ofVal v)) h (inst e (ofVal v)) h
  | tbeta : Head (TApp (TLam e)) h e h
  | letB : Head (LetIn (ofVal v) e) h (inst e (ofVal v)) h
  | seqB : Head (Seq (ofVal v) e) h e h
  | lbeta : Head (TLApp (TLLam e)) h e h
  | op : Head (BinOp op (NatE a) (NatE b)) h (ofVal (opEval op a b)) h
  | ifF : Head (IfE (BoolE false) e f) h f h
  | ifT : Head (IfE (BoolE true) e f) h e h
  | projL : Head (Proj1 (Pair (ofVal v) (ofVal w))) h (ofVal v) h
  | projR : Head (Proj2 (Pair (ofVal v) (ofVal w))) h (ofVal w) h
  | caseL : Head (Case (InjL (ofVal v)) e f) h (inst e (ofVal v)) h
  | caseR : Head (Case (InjR (ofVal v)) e f) h (inst f (ofVal v)) h
  | alloc {h : Heap} : h.lookup l = none → Head (Alloc (ofVal v)) h (Loc l) (put h l v)
  | store {h : Heap} : h.lookup l = some old → Head (Store (Loc l) (ofVal v)) h UnitE (put h l v)
  | load {h : Heap} : h.lookup l = some v → Head (Load (Loc l)) h (ofVal v) h
  | unpack : Head (Unpack (Pack (ofVal v)) e) h (inst e (ofVal v)) h
  | unfold : Head (Unfold (Fold (ofVal v))) h (ofVal v) h

inductive Item : (Expr → Expr) → Prop where
  | k1 : Item (fun e => App e f)
  | k2 : Item (fun e => App (ofVal v) e)
  | k3 : Item (fun e => LetIn e f)
  | k4 : Item (fun e => Seq e f)
  | k5 : Item (fun e => TApp e)
  | k6 : Item (fun e => TLApp e)
  | k7 : Item (fun e => BinOp op e f)
  | k8 : Item (fun e => BinOp op (ofVal v) e)
  | k9 : Item (fun e => IfE e a b)
  | k10 : Item (fun e => Pair e f)
  | k11 : Item (fun e => Pair (ofVal v) e)
  | k12 : Item (fun e => InjL e)
  | k13 : Item (fun e => InjR e)
  | k14 : Item (fun e => Proj1 e)
  | k15 : Item (fun e => Proj2 e)
  | k16 : Item (fun e => Case e a b)
  | k17 : Item (fun e => Alloc e)
  | k18 : Item (fun e => Load e)
  | k19 : Item (fun e => Store e f)
  | k20 : Item (fun e => Store (ofVal v) e)
  | k21 : Item (fun e => Fold e)
  | k22 : Item (fun e => Unfold e)
  | k23 : Item (fun e => Pack e)
  | k24 : Item (fun e => Unpack e f)
inductive PStep : Expr → Heap → Expr → Heap → Prop where
  | head : Head a h b h' → PStep a h b h'
  | ctx : Item k → PStep a h b h' → PStep (k a) h (k b) h'
inductive Steps : Expr → Heap → Expr → Heap → Prop where
  | refl : Steps e h e h
  | step : PStep a h b j → Steps b j c k → Steps a h c k

inductive Label (s : Security) where
  | LVar (x : Nat)
  | LJoin (a b : Label s)
  | LLabel (l : s.Label)
open Label
variable {s : Security}
def subLabel (f : Nat → Label s) : Label s → Label s
  | LVar x => f x
  | LJoin a b => LJoin (subLabel f a) (subLabel f b)
  | LLabel a => LLabel a
def upLabel (f : Nat → Label s) := ext (LVar 0) (fun i => subLabel (fun j => LVar (j+1)) (f i))
inductive Flow {s : Security} : Label s → Label s → Prop where
  | refl : Flow a a
  | trans : Flow a b → Flow b c → Flow a c
  | bot : Flow (LLabel s.bot) a
  | top : Flow a (LLabel s.top)
  | concrete : order s a b → Flow (LLabel a) (LLabel b)
  | join : Flow a c → Flow b c → Flow (LJoin a b) c

mutual
inductive Ty (s : Security) where
  | TUnit | TBool | TNat | TVar (x : Nat)
  | TRef (t : Sec s)
  | TArrow (l : Label s) (a b : Sec s)
  | TProd (a b : Sec s) | TSum (a b : Sec s)
  | TForall (l : Label s) (t : Sec s) | TLForall (l : Label s) (t : Sec s)
  | TExist (t : Sec s) | TRec (t : Sec s)
inductive Sec (s : Security) where
  | TSec (l : Label s) (t : Ty s)
end
open Ty Sec

mutual
def hLabel (f : Nat → Label s) : Ty s → Ty s
  | TUnit => TUnit
  | TNat => TNat
  | TBool => TBool
  | TVar i => TVar i
  | TRef a => TRef (hLabelS f a)
  | TArrow l a b => TArrow (subLabel f l) (hLabelS f a) (hLabelS f b)
  | TProd a b => TProd (hLabelS f a) (hLabelS f b)
  | TSum a b => TSum (hLabelS f a) (hLabelS f b)
  | TForall l a => TForall (subLabel f l) (hLabelS f a)
  | TLForall l a => TLForall (subLabel (upLabel f) l) (hLabelS (upLabel f) a)
  | TExist a => TExist (hLabelS f a)
  | TRec a => TRec (hLabelS f a)
def hLabelS (f : Nat → Label s) : Sec s → Sec s
  | TSec l t => TSec (subLabel f l) (hLabel f t)
end

mutual
def renTy (f : Nat → Nat) : Ty s → Ty s
  | TUnit => TUnit
  | TNat => TNat
  | TBool => TBool
  | TVar i => TVar (f i)
  | TRef a => TRef (renTyS f a)
  | TArrow l a b => TArrow l (renTyS f a) (renTyS f b)
  | TProd a b => TProd (renTyS f a) (renTyS f b)
  | TSum a b => TSum (renTyS f a) (renTyS f b)
  | TForall l a => TForall l (renTyS (liftRen f) a)
  | TLForall l a => TLForall l (renTyS f a)
  | TExist a => TExist (renTyS (liftRen f) a)
  | TRec a => TRec (renTyS (liftRen f) a)
def renTyS (f : Nat → Nat) : Sec s → Sec s
  | TSec l t => TSec l (renTy f t)
end

mutual
def subTy (f : Nat → Ty s) : Ty s → Ty s
  | TUnit => TUnit
  | TNat => TNat
  | TBool => TBool
  | TVar i => f i
  | TRef a => TRef (subTyS f a)
  | TArrow l a b => TArrow l (subTyS f a) (subTyS f b)
  | TProd a b => TProd (subTyS f a) (subTyS f b)
  | TSum a b => TSum (subTyS f a) (subTyS f b)
  | TForall l a => TForall l (subTyS (ext (TVar 0) (fun i => renTy Nat.succ (f i))) a)
  | TLForall l a => TLForall l (subTyS (fun i => hLabel (fun j => LVar (j+1)) (f i)) a)
  | TExist a => TExist (subTyS (ext (TVar 0) (fun i => renTy Nat.succ (f i))) a)
  | TRec a => TRec (subTyS (ext (TVar 0) (fun i => renTy Nat.succ (f i))) a)
def subTyS (f : Nat → Ty s) : Sec s → Sec s
  | TSec l t => TSec l (subTy f t)
end

def oneTy (a : Sec s) (b : Ty s) := subTyS (ext b TVar) a
def oneLab (a : Sec s) (b : Label s) := hLabelS (ext b LVar) a
mutual
inductive Sub : Ty s → Ty s → Prop where
  | refl : Sub a a
  | trans : Sub a b → Sub b c → Sub a c
  | arrow : SubS a' a → SubS b b' → Flow l' l → Sub (TArrow l a b) (TArrow l' a' b')
  | poly : Flow l' l → SubS a b → Sub (TForall l a) (TForall l' b)
  | lpoly : Flow l' l → SubS a b → Sub (TLForall l a) (TLForall l' b)
  | prod : SubS a a' → SubS b b' → Sub (TProd a b) (TProd a' b')
  | sum : SubS a a' → SubS b b' → Sub (TSum a b) (TSum a' b')
  | recT : SubS (oneTy a (TRec a)) (oneTy b (TRec b)) → Sub (TRec a) (TRec b)
inductive SubS : Sec s → Sec s → Prop where
  | sec : Flow l l' → Sub a b → SubS (TSec l a) (TSec l' b)
end
def typeFlows : Sec s → Label s → Prop
  | TSec l' _, l => Flow l l'
def opTy : Op → Ty s
  | .add | .sub | .mul => TNat
  | .eq | .le | .lt => TBool
def nth {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x::_, 0 => some x
  | _::xs, i+1 => nth xs i

inductive Typed {s : Security} : List (Sec s) → Label s → Expr → Sec s → Prop where
  | Unit_typed : Typed Γ pc UnitE (TSec (LLabel s.bot) TUnit)
  | Bool_typed : Typed Γ pc (BoolE b) (TSec (LLabel s.bot) TBool)
  | Nat_typed : Typed Γ pc (NatE n) (TSec (LLabel s.bot) TNat)
  | Var_typed : nth Γ x = some τ →
      Typed Γ pc (Var x) τ
  | Lam_typed : Typed (τ1 :: Γ) ℓₑ e τ2 →
      Typed Γ pc (Lam e) (TSec (LLabel s.bot) (TArrow ℓₑ τ1 τ2))
  | BinOp_typed : Typed Γ pc e1 (TSec ℓ1 TNat) →
      Typed Γ pc e2 (TSec ℓ2 TNat) →
      Typed Γ pc (BinOp op e1 e2) (TSec (LJoin ℓ1 ℓ2) (opTy op))
  | App_typed : Typed Γ pc e1 (TSec ℓ (TArrow ℓₑ τ1 τ2)) →
      Typed Γ pc e2 τ1 →
      typeFlows τ2 ℓ →
      Flow (LJoin pc ℓ) ℓₑ →
      Typed Γ pc (App e1 e2) τ2
  | LetIn_typed : Typed Γ pc e1 τ1 →
      Typed (τ1 :: Γ) pc e2 τ2 →
      Typed Γ pc (LetIn e1 e2) τ2
  | Seq_typed : Typed Γ pc e1 τ1 →
      Typed Γ pc e2 τ2 →
      Typed Γ pc (Seq e1 e2) τ2
  | TLam_typed : Typed (List.map (subTyS (fun i => TVar (i+1))) Γ) ℓₑ e τ →
      Typed Γ pc (TLam e) (TSec (LLabel s.bot) (TForall ℓₑ τ))
  | TApp_typed : Flow (LJoin pc ℓ) ℓₑ →
      typeFlows (oneTy τ t') ℓ →
      Typed Γ pc e (TSec ℓ (TForall ℓₑ τ)) →
      Typed Γ pc (TApp e) (oneTy τ t')
  | TLLam_typed : Typed (List.map (hLabelS (fun i => LVar (i+1))) Γ) ℓₑ e τ →
      Typed Γ pc (TLLam e) (TSec (LLabel s.bot) (TLForall ℓₑ τ))
  | TLApp_typed : Flow (LJoin pc ℓ) (subLabel (ext ℓ' LVar) ℓₑ) →
      typeFlows (oneLab τ ℓ') ℓ →
      Typed Γ pc e (TSec ℓ (TLForall ℓₑ τ)) →
      Typed Γ pc (TLApp e) (oneLab τ ℓ')
  | Cond_typed : Typed Γ pc e (TSec ℓ TBool) →
      Typed Γ (LJoin pc ℓ) e1 τ →
      Typed Γ (LJoin pc ℓ) e2 τ →
      typeFlows τ ℓ →
      Typed Γ pc (IfE e e1 e2) τ
  | Pair_typed : Typed Γ pc e1 τ1 →
      Typed Γ pc e2 τ2 →
      Typed Γ pc (Pair e1 e2) (TSec (LLabel s.bot) (TProd τ1 τ2))
  | Proj1_typed : Typed Γ pc e (TSec ℓ (TProd τ1 τ2)) →
      typeFlows τ1 ℓ →
      Typed Γ pc (Proj1 e) τ1
  | Proj2_typed : Typed Γ pc e (TSec ℓ (TProd τ1 τ2)) →
      typeFlows τ2 ℓ →
      Typed Γ pc (Proj2 e) τ2
  | InjL_typed : Typed Γ pc e τ1 →
      Typed Γ pc (InjL e) (TSec (LLabel s.bot) (TSum τ1 τ2))
  | InjR_typed : Typed Γ pc e τ2 →
      Typed Γ pc (InjR e) (TSec (LLabel s.bot) (TSum τ1 τ2))
  | Case_typed : Typed Γ pc e (TSec ℓ (TSum τ1 τ2)) →
      Typed (τ1 :: Γ) (LJoin pc ℓ) e1 τ →
      Typed (τ2 :: Γ) (LJoin pc ℓ) e2 τ →
      typeFlows τ ℓ →
      Typed Γ pc (Case e e1 e2) τ
  | Alloc_typed : Typed Γ pc e τ →
      typeFlows τ pc →
      Typed Γ pc (Alloc e) (TSec (LLabel s.bot) (TRef τ))
  | Store_typed : Typed Γ pc e1 (TSec ℓ (TRef τ)) →
      Typed Γ pc e2 τ →
      typeFlows τ (LJoin pc ℓ) →
      Typed Γ pc (Store e1 e2) (TSec (LLabel s.bot) TUnit)
  | Load_typed : Typed Γ pc e (TSec ℓ (TRef τ)) →
      SubS τ τ' →
      typeFlows τ' ℓ →
      Typed Γ pc (Load e) τ'
  | TPack : Typed Γ pc e (oneTy τ t) →
      Typed Γ pc (Pack e) (TSec (LLabel s.bot) (TExist τ))
  | TUnpack : typeFlows τ2 ℓ →
      Typed Γ pc e1 (TSec ℓ (TExist τ1)) →
      Typed (τ1 :: (List.map (subTyS (fun i => TVar (i+1))) Γ)) (LJoin pc ℓ) e2 (subTyS (fun i => TVar (i+1)) τ2) →
      Typed Γ pc (Unpack e1 e2) τ2
  | TFold : Typed Γ pc e (oneTy τ (TRec τ)) →
      Typed Γ pc (Fold e) (TSec (LLabel s.bot) (TRec τ))
  | TUnfold : typeFlows (oneTy τ (TRec τ)) ℓ →
      Typed Γ pc e (TSec ℓ (TRec τ)) →
      Typed Γ pc (Unfold e) (oneTy τ (TRec τ))
  | Sub_typed : Typed Γ pc' e τ' →
      Flow pc pc' →
      SubS τ' τ →
      Typed Γ pc e τ

theorem soundness_tini (s : Security) (e : Expr) (v₁ v₂ w₁ w₂ : Val) (l high : s.Label) :
    ¬ order s high s.observer →
    order s l s.observer →
    Typed [TSec (LLabel high) TBool] (LLabel l) e (TSec (LLabel l) TBool) →
    Typed [] (LLabel l) (ofVal v₁) (TSec (LLabel high) TBool) →
    Typed [] (LLabel l) (ofVal v₂) (TSec (LLabel high) TBool) →
    ((∃ h, Steps (inst e (ofVal v₁)) emptyHeap (ofVal w₁) h) ∧
     (∃ h, Steps (inst e (ofVal v₂)) emptyHeap (ofVal w₂) h)) → w₁ = w₂ := by
  sorry

end LambdaSec
