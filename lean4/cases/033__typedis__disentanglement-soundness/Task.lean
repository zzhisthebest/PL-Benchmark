import Typing
namespace TypeDis

theorem soundness (δ : Name) (e : Expr) (ρ : Typ) :
    locsExpr e = [] →
    typed δ (constraints []) (nameMap []) (nameMap []) e ρ →
    alwaysSafeAndDisentangled true e := by
  sorry

end TypeDis
