import Types
namespace TypeDis

mutual
  inductive beta_typ : Typ → Typ → Prop
    | EBVar : beta_typ (.TVar x) (.TVar x)
    | EBBase : beta_typ (.TBase τ) (.TBase τ)
    | EBTypat : beta_typat σ σ' → beta_typ (.TTypat σ δ) (.TTypat σ' δ)
    | EBLam : beta_typ ρ ρ' → beta_typ (.TLam x ρ) (.TLam x ρ')
    | EBApp1 : beta_typ ρ ρ' → beta_typ (.TApp ρ x) (.TApp ρ' x)
    | EBApp2 : δ ∉ bvTyp ρ' → beta_typ ρ (.TLam (some δ') ρ') → beta_typ (.TApp ρ δ) (tsubstTyp (nameMap [(δ',δ)]) ρ')
    | EBTForall : beta_typ ρ ρ' → beta_typ (.TForall x k ρ) (.TForall x k ρ')
    | EBTRec : beta_typat σ σ' → beta_typ (.TRec x σ δ) (.TRec x σ' δ)
  inductive beta_typat : Typat → Typat → Prop
    | EBArray : beta_typ ρ ρ' → beta_typat (.TArray ρ) (.TArray ρ')
    | EBProd : beta_typ ρ1 ρ1' → beta_typ ρ2 ρ2' → beta_typat (.TProd ρ1 ρ2) (.TProd ρ1' ρ2')
    | EBSum : beta_typ ρ1 ρ1' → beta_typ ρ2 ρ2' → beta_typat (.TSum ρ1 ρ2) (.TSum ρ1' ρ2')
    | EBArrow : beta_list ρs ρs' → beta_typ ρ ρ' → beta_typat (.TArrow xs Δ δ ρs ρ) (.TArrow xs Δ δ ρs' ρ')
  inductive beta_list : List Typ → List Typ → Prop
    | EBCons : beta_typ ρ ρ' → beta_list ρs ρs' → beta_list (ρ::ρs) (ρ::ρs')
    | EBNil : beta_list [] []
end

mutual
  inductive alpha_typ : Typ → Typ → Prop
    | AVar : alpha_typ (.TVar x) (.TVar x)
    | ABase : alpha_typ (.TBase τ) (.TBase τ)
    | ATypat : alpha_typat σ σ' → alpha_typ (.TTypat σ δ) (.TTypat σ' δ)
    | ALam : alpha_typ ρ ρ' → alpha_typ (.TLam x ρ) (.TLam x ρ')
    | AApp : alpha_typ ρ ρ' → alpha_typ (.TApp ρ x) (.TApp ρ' x)
    | ATForall1 : alpha_typ ρ ρ' → alpha_typ (.TForall x k ρ) (.TForall x k ρ')
    | ATForall2 : alpha_typ ρ ρ' → y ∉ (bvvTyp ρ' ++ fvvTyp ρ') → alpha_typ (.TForall (some x) k ρ) (.TForall (some y) k (vsubstTyp x (.TVar y) ρ'))
    | ATRec : alpha_typat σ σ' → alpha_typ (.TRec x σ δ) (.TRec x σ' δ)
    | ATRec2 : alpha_typat σ σ' → y ∉ (bvvTypat σ' ++ fvvTypat σ') → alpha_typ (.TRec x σ δ) (.TRec y (vsubstTypat x (.TVar y) σ') δ)
  inductive alpha_typat : Typat → Typat → Prop
    | AArray : alpha_typ ρ ρ' → alpha_typat (.TArray ρ) (.TArray ρ')
    | AProd : alpha_typ ρ1 ρ1' → alpha_typ ρ2 ρ2' → alpha_typat (.TProd ρ1 ρ2) (.TProd ρ1' ρ2')
    | ASum : alpha_typ ρ1 ρ1' → alpha_typ ρ2 ρ2' → alpha_typat (.TSum ρ1 ρ2) (.TSum ρ1' ρ2')
    | AArrow : alpha_list ρs ρs' → alpha_typ ρ ρ' → alpha_typat (.TArrow xs Δ δ ρs ρ) (.TArrow xs Δ δ ρs' ρ')
  inductive alpha_list : List Typ → List Typ → Prop
    | ACons : alpha_typ ρ ρ' → alpha_list ρs ρs' → alpha_list (ρ::ρs) (ρ::ρs')
    | ANil : alpha_list [] []
end

mutual
  inductive alphat_typ : Typ → Typ → Prop
    | ATVar : alphat_typ (.TVar x) (.TVar x)
    | ATBase : alphat_typ (.TBase τ) (.TBase τ)
    | ATTypat : alphat_typat σ σ' → alphat_typ (.TTypat σ δ) (.TTypat σ' δ)
    | ATLam : alphat_typ ρ ρ' → alphat_typ (.TLam x ρ) (.TLam x ρ')
    | ATLam2 : alphat_typ ρ ρ' → y ∉ bvTyp ρ' ++ fvTyp ρ' → alphat_typ (.TLam (some x) ρ) (.TLam (some y) (tsubstTyp (nameMap [(x,y)]) ρ'))
    | ATApp : alphat_typ ρ ρ' → alphat_typ (.TApp ρ x) (.TApp ρ' x)
    | ATTForall : alphat_typ ρ ρ' → alphat_typ (.TForall x k ρ) (.TForall x k ρ')
    | ATTRec : alphat_typat σ σ' → alphat_typ (.TRec x σ δ) (.TRec x σ' δ)
  inductive alphat_typat : Typat → Typat → Prop
    | ATArray : alphat_typ ρ ρ' → alphat_typat (.TArray ρ) (.TArray ρ')
    | ATProd : alphat_typ ρ1 ρ1' → alphat_typ ρ2 ρ2' → alphat_typat (.TProd ρ1 ρ2) (.TProd ρ1' ρ2')
    | ATSum : alphat_typ ρ1 ρ1' → alphat_typ ρ2 ρ2' → alphat_typat (.TSum ρ1 ρ2) (.TSum ρ1' ρ2')
    | ATArrow : alphat_list ρs ρs' → alphat_typ ρ ρ' → alphat_typat (.TArrow xs Δ δ ρs ρ) (.TArrow xs Δ δ ρs' ρ')
    | ATArrow2 : alphat_list ρs ρs' → alphat_typ ρ ρ' → y ∉ fvTypat (.TArrow [some x] Δ δ ρs' ρ') → y ∉ (bvList ρs') ++ bvTyp ρ' → m = (nameMap [(x,y)]) → alphat_typat (.TArrow [some x] Δ δ ρs ρ) (.TArrow [some y] (tsubstConstraints m Δ) (findOpt m δ) (tsubstList m ρs') (tsubstTyp m ρ'))
  inductive alphat_list : List Typ → List Typ → Prop
    | ATCons : alphat_typ ρ ρ' → alphat_list ρs ρs' → alphat_list (ρ::ρs) (ρ::ρs')
    | ATNil : alphat_list [] []
end

end TypeDis
