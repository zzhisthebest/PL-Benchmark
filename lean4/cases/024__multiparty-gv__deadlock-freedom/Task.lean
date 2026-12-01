import Protocols
import Reachability

namespace GV
open SortK val expr

inductive typed : envT → expr → type → Prop where
  | Unit_typed Γ :
    Γunrestricted Γ →
    typed Γ (Val UnitV) UnitT
  | Nat_typed : ∀ Γ n,
    Γunrestricted Γ →
    typed Γ (Val (NatV n)) NatT
  | Var_typed : ∀ Γ x t t',
    Γ.get x = none →
    Γunrestricted Γ →
    treeEquiv ty t t' →
    typed (Γ.union (Map.empty.put x t)) (Var x) t'
  | Pair_typed : ∀ Γ1 Γ2 e1 e2 t1 t2,
    disj Γ1 Γ2 →
    typed Γ1 e1 t1 →
    typed Γ2 e2 t2 →
    typed (Γ1.union Γ2) (Pair e1 e2) (PairT t1 t2)
  | App_typed : ∀ Γ1 Γ2 e1 e2 t1 t2,
    disj Γ1 Γ2 →
    typed Γ1 e1 (FunT t1 t2) →
    typed Γ2 e2 t1 →
    typed (Γ1.union Γ2) (App e1 e2) t2
  | UApp_typed : ∀ Γ1 Γ2 e1 e2 t1 t2,
    disj Γ1 Γ2 →
    typed Γ1 e1 (UFunT t1 t2) →
    typed Γ2 e2 t1 →
    typed (Γ1.union Γ2) (UApp e1 e2) t2
  | Lam_typed : ∀ Γ x e t1 t2,
    Γ.get x = none →
    typed (Γ.union (Map.empty.put x t1)) e t2 →
    typed Γ (Lam x e) (FunT t1 t2)
  | ULam_typed : ∀ Γ x e t1 t2,
    Γ.get x = none →
    Γunrestricted Γ →
    typed (Γ.union (Map.empty.put x t1)) e t2 →
    typed Γ (ULam x e) (UFunT t1 t2)
  | Send_typed : ∀ Γ1 Γ2 e1 e2 n t r p i,
    disj Γ1 Γ2 →
    typed Γ1 e1 (ChanT (SendT n p t r)) →
    typed Γ2 e2 (t i) →
    typed (Γ1.union Γ2) (Send p e1 (Fin.val i) e2) (ChanT (r i))
  | Recv_typed : ∀ Γ e n t r p,
    typed Γ e (ChanT (RecvT n p t r)) →
    typed Γ (Recv p e) (SumNT n (fun i => PairT (ChanT (r i)) (t i)))
  | Let_typed : ∀ Γ1 Γ2 e1 e2 t1 t2 x,
    disj Γ1 Γ2 →
    Γ2.get x = none →
    typed Γ1 e1 t1 →
    typed (Γ2.union (Map.empty.put x t1)) e2 t2 →
    typed (Γ1.union Γ2) (Let x e1 e2) t2
  | LetUnit_typed : ∀ Γ1 Γ2 e1 e2 t,
    disj Γ1 Γ2 →
    typed Γ1 e1 UnitT →
    typed Γ2 e2 t →
    typed (Γ1.union Γ2) (LetUnit e1 e2) t
  | LetProd_typed : ∀ Γ1 Γ2 e1 e2 t11 t12 t2 x1 x2,
    disj Γ1 Γ2 →
    x1 ≠ x2 →
    Γ2.get x1 = none →
    Γ2.get x2 = none →
    typed Γ1 e1 (PairT t11 t12) →
    typed ((Γ2.union (Map.empty.put x1 t11)).union (Map.empty.put x2 t12)) e2 t2 →
    typed (Γ1.union Γ2) (LetProd x1 x2 e1 e2) t2
  | MatchVoid_typed : ∀ Γ e t,
    typed Γ e VoidT →
    typed Γ (MatchVoid e) t
  | MatchSum_typed : ∀ Γ1 Γ2 e1 eL eR tL tR t x,
    disj Γ1 Γ2 →
    Γ2.get x = none →
    typed Γ1 e1 (SumT tL tR) →
    typed (Γ2.union (Map.empty.put x tL)) eL t →
    typed (Γ2.union (Map.empty.put x tR)) eR t →
    typed (Γ1.union Γ2) (MatchSum e1 x eL eR) t
  | InjN_typed : ∀ Γ n f i e,
    typed Γ e (f i) →
    typed Γ (InjN (Fin.val i) e) (SumNT n f)
  | MatchSumN_typed : ∀ n Γ1 Γ2 t (f : Fin n → type) fc e,
    disj Γ1 Γ2 →
    (n = 0 → Γ2 = Map.empty) →
    typed Γ1 e (SumNT n f) →
    (∀ i, typed Γ2 (fc i) (FunT (f i) t)) →
    typed (Γ1.union Γ2) (MatchSumN n e fc) t
  | If_typed : ∀ Γ1 Γ2 e1 e2 e3 t,
    disj Γ1 Γ2 →
    typed Γ1 e1 NatT →
    typed Γ2 e2 t →
    typed Γ2 e3 t →
    typed (Γ1.union Γ2) (If e1 e2 e3) t
  | Spawn_typed : ∀ n Γ (fΓ : Fin n → envT) (f : Fin n → expr) (σs : Fin (n+1) → session_type),
    consistent (n+1) σs →
    disj_union n Γ fΓ →
    (∀ p, typed (fΓ p) (f p) (FunT (ChanT (σs (Fin.succ p))) UnitT)) →
    typed Γ (Spawn n f) (ChanT (σs ⟨0, Nat.zero_lt_succ n⟩))
  | Close_typed : ∀ Γ e,
    typed Γ e (ChanT EndT) →
    typed Γ (Close e) UnitT
  | Relabel_typed : ∀ Γ π e σ,
    typed Γ e (ChanT (relabelT π σ)) →
    typed Γ (Relabel π e) (ChanT σ)
  | Iso_typed : ∀ Γ t t' e,
    treeEquiv ty t t' →
    typed Γ e t →
    typed Γ e t'

theorem deadlock_freedom_and_full_reachability (e : expr) (es : List expr) (h : heap) :
    typed Map.empty e UnitT → steps [e] Map.empty es h → deadlock_free es h ∧ fully_reachable es h := by sorry

end GV
