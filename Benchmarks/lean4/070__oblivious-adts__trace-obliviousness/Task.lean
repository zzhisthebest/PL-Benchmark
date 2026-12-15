namespace OADT
abbrev Atom := List UInt8
-- Bijective base 256: [] is 0; a nonempty byte string has digits 1..256.
private def atomKey : Atom → Nat
  | [] => 0
  | b :: bs => 1 + b.toNat + 256 * atomKey bs

-- Store ascending keys as gaps. A zero gap means the first available key.
-- Every list represents exactly one finite map; there are no shadow entries.
abbrev FMap (α : Type) := List (Nat × α)
private def lookupKey {α} (k : Nat) : FMap α → Option α
  | [] => none
  | (g,v) :: rest =>
    if k = g then some v else if k < g then none else lookupKey (k-g-1) rest
private def insertKey {α} (k : Nat) (v : α) : FMap α → FMap α
  | [] => [(k,v)]
  | (g,w) :: rest =>
    if k = g then (g,v) :: rest
    else if k < g then (k,v) :: (g-k-1,w) :: rest
    else (g,w) :: insertKey (k-g-1) v rest
def lookup {α} (x : Atom) (m : FMap α) := lookupKey (atomKey x) m
def insert {α} (x : Atom) (v : α) (m : FMap α) := insertKey (atomKey x) v m
def singletonM {α} (x : Atom) (v : α) : FMap α := insert x v []
def mem (x : Atom) (xs : List Atom) := x ∈ xs
inductive expr : Type where
  | EBVar : ∀ (_ : Nat), expr
  | EFVar : ∀ (_ : Atom), expr
  | EGVar : ∀ (_ : Atom), expr
  | EUnitT : expr
  | EBool : ∀ (_ : Bool), expr
  | EProd : ∀ (_ : expr) (_ : expr), expr
  | ESum : ∀ (_ : Bool) (_ : expr) (_ : expr), expr
  | EPi : ∀ (_ : Bool) (_ : expr) (_ : expr), expr
  | EUnitV : expr
  | ELit : ∀ (_ : Bool), expr
  | EAbs : ∀ (_ : Bool) (_ : expr) (_ : expr), expr
  | EApp : ∀ (_ : expr) (_ : expr), expr
  | ELet : ∀ (_ : expr) (_ : expr), expr
  | EIte : ∀ (_ : Bool) (_ : expr) (_ : expr) (_ : expr), expr
  | EPair : ∀ (_ : expr) (_ : expr), expr
  | EProj : ∀ (_ : Bool) (_ : expr), expr
  | EInj : ∀ (_ : Bool) (_ : Bool) (_ : expr) (_ : expr), expr
  | ECase : ∀ (_ : Bool) (_ : expr) (_ : expr) (_ : expr), expr
  | EFold : ∀ (_ : Atom) (_ : expr), expr
  | EUnfold : ∀ (_ : Atom) (_ : expr), expr
  | ESec : ∀ (_ : expr), expr
  | ETape : ∀ (_ : expr), expr
  | EMux : ∀ (_ : expr) (_ : expr) (_ : expr), expr
  | EBoxedLit : ∀ (_ : Bool), expr
  | EBoxedInj : ∀ (_ : Bool) (_ : expr) (_ : expr), expr
open expr
abbrev lexpr := Bool × expr
inductive gdef : Type where
  | DADT : ∀ (_ : expr), gdef
  | DFun : ∀ (_ : lexpr) (_ : expr), gdef
  | DOADT : ∀ (_ : expr) (_ : expr), gdef
open gdef
def open_ (k : Nat) (s e : expr) : expr := match e with
  | EBVar n => if k = n then s else e
  | EProd τ1 τ2 => EProd (open_ k s τ1) (open_ k s τ2)
  | ESum l τ1 τ2 => ESum l (open_ k s τ1) (open_ k s τ2)
  | EPi l τ1 τ2 => EPi l (open_ k s τ1) (open_ (Nat.succ k) s τ2)
  | EAbs l τ e0 => EAbs l (open_ k s τ) (open_ (Nat.succ k) s e0)
  | EApp e1 e2 => EApp (open_ k s e1) (open_ k s e2)
  | ELet e1 e2 => ELet (open_ k s e1) (open_ (Nat.succ k) s e2)
  | EIte l e0 e1 e2 => EIte l (open_ k s e0) (open_ k s e1) (open_ k s e2)
  | EPair e1 e2 => EPair (open_ k s e1) (open_ k s e2)
  | EProj b e0 => EProj b (open_ k s e0)
  | EInj l b τ e0 => EInj l b (open_ k s τ) (open_ k s e0)
  | ECase l e0 e1 e2 => ECase l (open_ k s e0) (open_ (Nat.succ k) s e1) (open_ (Nat.succ k) s e2)
  | EFold X e0 => EFold X (open_ k s e0)
  | EUnfold X e0 => EUnfold X (open_ k s e0)
  | ESec e0 => ESec (open_ k s e0)
  | ETape e0 => ETape (open_ k s e0)
  | EMux e0 e1 e2 => EMux (open_ k s e0) (open_ k s e1) (open_ k s e2)
  | EFVar _ | EGVar _ | EUnitT | EBool _ | EUnitV | ELit _ | EBoxedLit _ | EBoxedInj _ _ _ => e
def openE := open_ 0

inductive otval : ∀ (_ : expr), Prop where
  | OVUnitT : otval EUnitT
  | OVOBool : otval (EBool true)
  | OVProd : ∀ (ω1 ω2 : expr) (_ : otval ω1) (_ : otval ω2), otval (EProd ω1 ω2)
  | OVOSum : ∀ (ω1 ω2 : expr) (_ : otval ω1) (_ : otval ω2), otval (ESum true ω1 ω2)

inductive oval : ∀ (_ : expr), Prop where
  | OVUnitV : oval EUnitV
  | OVBoxedLit : ∀ (b : Bool), oval (EBoxedLit b)
  | OVPair : ∀ (v1 v2 : expr) (_ : oval v1) (_ : oval v2), oval (EPair v1 v2)
  | OVBoxedInj : ∀ (b : Bool) (ω v : expr) (_ : otval ω) (_ : oval v), oval (EBoxedInj b ω v)

inductive indistinguishable : ∀ (_ : expr) (_ : expr), Prop where
  | IBVar : ∀ (k : Nat), indistinguishable (EBVar k) (EBVar k)
  | IFVar : ∀ (x : Atom), indistinguishable (EFVar x) (EFVar x)
  | IGVar : ∀ (x : Atom), indistinguishable (EGVar x) (EGVar x)
  | IPi : ∀ (l : Bool) (τ1 τ1' τ2 τ2' : expr) (_ : indistinguishable τ1 τ1') (_ : indistinguishable τ2 τ2'), indistinguishable (EPi l τ1 τ2) (EPi l τ1' τ2')
  | IAbs : ∀ (l : Bool) (τ τ' e e' : expr) (_ : indistinguishable τ τ') (_ : indistinguishable e e'), indistinguishable (EAbs l τ e) (EAbs l τ' e')
  | IApp : ∀ (e1 e1' e2 e2' : expr) (_ : indistinguishable e1 e1') (_ : indistinguishable e2 e2'), indistinguishable (EApp e1 e2) (EApp e1' e2')
  | ILet : ∀ (e1 e1' e2 e2' : expr) (_ : indistinguishable e1 e1') (_ : indistinguishable e2 e2'), indistinguishable (ELet e1 e2) (ELet e1' e2')
  | IUnitT : indistinguishable EUnitT EUnitT
  | IUnitV : indistinguishable EUnitV EUnitV
  | IBool : ∀ (l : Bool), indistinguishable (EBool l) (EBool l)
  | ILit : ∀ (b : Bool), indistinguishable (ELit b) (ELit b)
  | ISec : ∀ (e e' : expr) (_ : indistinguishable e e'), indistinguishable (ESec e) (ESec e')
  | IIte : ∀ (l : Bool) (e0 e0' e1 e1' e2 e2' : expr) (_ : indistinguishable e0 e0') (_ : indistinguishable e1 e1') (_ : indistinguishable e2 e2'), indistinguishable (EIte l e0 e1 e2) (EIte l e0' e1' e2')
  | IProd : ∀ (τ1 τ1' τ2 τ2' : expr) (_ : indistinguishable τ1 τ1') (_ : indistinguishable τ2 τ2'), indistinguishable (EProd τ1 τ2) (EProd τ1' τ2')
  | IPair : ∀ (e1 e1' e2 e2' : expr) (_ : indistinguishable e1 e1') (_ : indistinguishable e2 e2'), indistinguishable (EPair e1 e2) (EPair e1' e2')
  | IProj : ∀ (b : Bool) (e e' : expr) (_ : indistinguishable e e'), indistinguishable (EProj b e) (EProj b e')
  | ISum : ∀ (l : Bool) (τ1 τ1' τ2 τ2' : expr) (_ : indistinguishable τ1 τ1') (_ : indistinguishable τ2 τ2'), indistinguishable (ESum l τ1 τ2) (ESum l τ1' τ2')
  | IInj : ∀ (l b : Bool) (τ τ' e e' : expr) (_ : indistinguishable τ τ') (_ : indistinguishable e e'), indistinguishable (EInj l b τ e) (EInj l b τ' e')
  | ICase : ∀ (l : Bool) (e0 e0' e1 e1' e2 e2' : expr) (_ : indistinguishable e0 e0') (_ : indistinguishable e1 e1') (_ : indistinguishable e2 e2'), indistinguishable (ECase l e0 e1 e2) (ECase l e0' e1' e2')
  | IFold : ∀ (X : Atom) (e e' : expr) (_ : indistinguishable e e'), indistinguishable (EFold X e) (EFold X e')
  | IUnfold : ∀ (X : Atom) (e e' : expr) (_ : indistinguishable e e'), indistinguishable (EUnfold X e) (EUnfold X e')
  | ITape : ∀ (e e' : expr) (_ : indistinguishable e e'), indistinguishable (ETape e) (ETape e')
  | IMux : ∀ (e0 e0' e1 e1' e2 e2' : expr) (_ : indistinguishable e0 e0') (_ : indistinguishable e1 e1') (_ : indistinguishable e2 e2'), indistinguishable (EMux e0 e1 e2) (EMux e0' e1' e2')
  | IBoxedLit : ∀ b b' : Bool, indistinguishable (EBoxedLit b) (EBoxedLit b')
  | IBoxedInj : ∀ (b b' : Bool) (τ e e' : expr), indistinguishable (EBoxedInj b τ e) (EBoxedInj b' τ e')

inductive lc : ∀ (_ : expr), Prop where
  | LCFVar : ∀ (x : Atom), lc (EFVar x)
  | LCGVar : ∀ (x : Atom), lc (EGVar x)
  | LCPi : ∀ (l : Bool) (τ1 τ2 : expr) (L : (List Atom)) (_ : ∀ (x : Atom) (_ : Not (mem x L)), lc (openE (EFVar x) τ2)) (_ : lc τ1), lc (EPi l τ1 τ2)
  | LCAbs : ∀ (l : Bool) (τ e : expr) (L : (List Atom)) (_ : ∀ (x : Atom) (_ : Not (mem x L)), lc (openE (EFVar x) e)) (_ : lc τ), lc (EAbs l τ e)
  | LCLet : ∀ (e1 e2 : expr) (L : (List Atom)) (_ : ∀ (x : Atom) (_ : Not (mem x L)), lc (openE (EFVar x) e2)) (_ : lc e1), lc (ELet e1 e2)
  | LCCase : ∀ (l : Bool) (e0 e1 e2 : expr) (L1 L2 : (List Atom)) (_ : ∀ (x : Atom) (_ : Not (mem x L1)), lc (openE (EFVar x) e1)) (_ : ∀ (x : Atom) (_ : Not (mem x L2)), lc (openE (EFVar x) e2)) (_ : lc e0), lc (ECase l e0 e1 e2)
  | LCUnitT : lc EUnitT
  | LCUnitV : lc EUnitV
  | LCBool : ∀ (l : Bool), lc (EBool l)
  | LCApp : ∀ (e1 e2 : expr) (_ : lc e1) (_ : lc e2), lc (EApp e1 e2)
  | LCLit : ∀ (b : Bool), lc (ELit b)
  | LCSec : ∀ (e : expr) (_ : lc e), lc (ESec e)
  | LCIte : ∀ (l : Bool) (e0 e1 e2 : expr) (_ : lc e0) (_ : lc e1) (_ : lc e2), lc (EIte l e0 e1 e2)
  | LCProd : ∀ (τ1 τ2 : expr) (_ : lc τ1) (_ : lc τ2), lc (EProd τ1 τ2)
  | LCPair : ∀ (e1 e2 : expr) (_ : lc e1) (_ : lc e2), lc (EPair e1 e2)
  | LCProj : ∀ (b : Bool) (e : expr) (_ : lc e), lc (EProj b e)
  | LCSum : ∀ (l : Bool) (τ1 τ2 : expr) (_ : lc τ1) (_ : lc τ2), lc (ESum l τ1 τ2)
  | LCInj : ∀ (l b : Bool) (τ e : expr) (_ : lc τ) (_ : lc e), lc (EInj l b τ e)
  | LCFold : ∀ (X : Atom) (e : expr) (_ : lc e), lc (EFold X e)
  | LCUnfold : ∀ (X : Atom) (e : expr) (_ : lc e), lc (EUnfold X e)
  | LCTape : ∀ (e : expr) (_ : lc e), lc (ETape e)
  | LCMux : ∀ (e0 e1 e2 : expr) (_ : lc e0) (_ : lc e1) (_ : lc e2), lc (EMux e0 e1 e2)
  | LCBoxedLit : ∀ (b : Bool), lc (EBoxedLit b)
  | LCBoxedInj : ∀ (b : Bool) (ω v : expr) (_ : otval ω) (_ : oval v), lc (EBoxedInj b ω v)

inductive wval : ∀ (_ : expr), Prop where
  | WUnitV : wval EUnitV
  | WLit : ∀ (b : Bool), wval (ELit b)
  | WPair : ∀ (v1 v2 : expr) (_ : wval v1) (_ : wval v2), wval (EPair v1 v2)
  | WAbs : ∀ (l : Bool) (τ e : expr), wval (EAbs l τ e)
  | WInj : ∀ (b : Bool) (τ v : expr) (_ : wval v), wval (EInj false b τ v)
  | WFold : ∀ (X : Atom) (v : expr) (_ : wval v), wval (EFold X v)
  | WBoxedLit : ∀ (b : Bool), wval (EBoxedLit b)
  | WBoxedInj : ∀ (b : Bool) (ω v : expr) (_ : otval ω) (_ : oval v), wval (EBoxedInj b ω v)
  | WIf : ∀ (b : Bool) (v1 v2 : expr) (_ : wval v1) (_ : wval v2), wval (EIte true (EBoxedLit b) v1 v2)

inductive woval : ∀ (_ : expr), Prop where
  | OWUnitV : woval EUnitV
  | OWBoxedLit : ∀ (b : Bool), woval (EBoxedLit b)
  | OWPair : ∀ (v1 v2 : expr) (_ : woval v1) (_ : woval v2), woval (EPair v1 v2)
  | OWBoxedInj : ∀ (b : Bool) (ω v : expr) (_ : otval ω) (_ : oval v), woval (EBoxedInj b ω v)
  | OWIf : ∀ (b : Bool) (v1 v2 : expr) (_ : woval v1) (_ : woval v2), woval (EIte true (EBoxedLit b) v1 v2)

inductive ovalty : ∀ (_ : expr) (_ : expr), Prop where
  | OTUnit : ovalty EUnitV EUnitT
  | OTOBool : ∀ (b : Bool), ovalty (EBoxedLit b) (EBool true)
  | OTProd : ∀ (v1 v2 ω1 ω2 : expr) (_ : ovalty v1 ω1) (_ : ovalty v2 ω2), ovalty (EPair v1 v2) (EProd ω1 ω2)
  | OTOSum : ∀ (b : Bool) (v ω1 ω2 : expr) (_ : ovalty v (if b then ω1 else ω2)) (_ : otval (if b then ω2 else ω1)), ovalty (EBoxedInj b (ESum true ω1 ω2) v) (ESum true ω1 ω2)

inductive ectx : ∀ (_ : expr → expr), Prop where
  | CtxProd1 : ∀ (τ2 : expr), ectx (fun (τ1 : expr) => EProd τ1 τ2)
  | CtxProd2 : ∀ (ω1 : expr) (_ : otval ω1), ectx (fun (τ2 : expr) => EProd ω1 τ2)
  | CtxOSum1 : ∀ (τ2 : expr), ectx (fun (τ1 : expr) => ESum true τ1 τ2)
  | CtxOSum2 : ∀ (ω1 : expr) (_ : otval ω1), ectx (fun (τ2 : expr) => ESum true ω1 τ2)
  | CtxApp1 : ∀ (v2 : expr) (_ : wval v2), ectx (fun (e1 : expr) => EApp e1 v2)
  | CtxApp2 : ∀ (e1 : expr), ectx (fun (e2 : expr) => EApp e1 e2)
  | CtxLet : ∀ (e2 : expr), ectx (fun (e1 : expr) => ELet e1 e2)
  | CtxSec : ectx (fun (e : expr) => ESec e)
  | CtxIf : ∀ e1 e2 : expr, ectx (fun (e0 : expr) => EIte false e0 e1 e2)
  | CtxOIf1 : ∀ e1 e2 : expr, ectx (fun (e0 : expr) => EIte true e0 e1 e2)
  | CtxOIf2 : ∀ (v0 e2 : expr) (_ : wval v0), ectx (fun (e1 : expr) => EIte true v0 e1 e2)
  | CtxOIf3 : ∀ (v0 v1 : expr) (_ : wval v0) (_ : wval v1), ectx (fun (e2 : expr) => EIte true v0 v1 e2)
  | CtxPair1 : ∀ (e2 : expr), ectx (fun (e1 : expr) => EPair e1 e2)
  | CtxPair2 : ∀ (v1 : expr) (_ : wval v1), ectx (fun (e2 : expr) => EPair v1 e2)
  | CtxProj : ∀ (b : Bool), ectx (fun (e : expr) => EProj b e)
  | CtxInj : ∀ (b : Bool) (τ : expr), ectx (fun (e : expr) => EInj false b τ e)
  | CtxOInj1 : ∀ (b : Bool) (e : expr), ectx (fun (τ : expr) => EInj true b τ e)
  | CtxOInj2 : ∀ (b : Bool) (ω : expr) (_ : otval ω), ectx (fun (e : expr) => EInj true b ω e)
  | CtxCase : ∀ e1 e2 : expr, ectx (fun (e0 : expr) => ECase false e0 e1 e2)
  | CtxOCase : ∀ e1 e2 : expr, ectx (fun (e0 : expr) => ECase true e0 e1 e2)
  | CtxFold : ∀ (X : Atom), ectx (fun (e : expr) => EFold X e)
  | CtxUnfold : ∀ (X : Atom), ectx (fun (e : expr) => EUnfold X e)
  | CtxTape : ectx (fun (e : expr) => ETape e)
  | CtxMux1 : ∀ e1 e2 : expr, ectx (fun (e0 : expr) => EMux e0 e1 e2)
  | CtxMux2 : ∀ (v0 e2 : expr) (_ : wval v0), ectx (fun (e1 : expr) => EMux v0 e1 e2)
  | CtxMux3 : ∀ (v0 v1 : expr) (_ : wval v0) (_ : wval v1), ectx (fun (e2 : expr) => EMux v0 v1 e2)

inductive lectx : ∀ (_ : expr → expr), Prop where
  | LCtxApp : ∀ (v2 : expr) (_ : wval v2), lectx (fun (e1 : expr) => EApp e1 v2)
  | LCtxSec : lectx (fun (e : expr) => ESec e)
  | LCtxIf : ∀ e1 e2 : expr, lectx (fun (e0 : expr) => EIte false e0 e1 e2)
  | LCtxProj : ∀ (b : Bool), lectx (fun (e : expr) => EProj b e)
  | LCtxCase : ∀ e1 e2 : expr, lectx (fun (e0 : expr) => ECase false e0 e1 e2)
  | LCtxUnfold : ∀ (X : Atom), lectx (fun (e : expr) => EUnfold X e)

inductive step (G : FMap gdef) : ∀ (_ : expr) (_ : expr), Prop where
  | SApp : ∀ (l : Bool) (τ e v : expr) (_ : wval v), step G (EApp (EAbs l τ e) v) (openE v e)
  | SLet : ∀ (v e : expr) (_ : wval v), step G (ELet v e) (openE v e)
  | SIf : ∀ (b : Bool) (e1 e2 : expr), step G (EIte false (ELit b) e1 e2) (if b then e1 else e2)
  | SCase : ∀ (b : Bool) (τ v e1 e2 : expr) (_ : wval v), step G (ECase false (EInj false b τ v) e1 e2) (if b then openE v e1 else openE v e2)
  | SProj : ∀ (b : Bool) (v1 v2 : expr) (_ : wval v1) (_ : wval v2), step G (EProj b (EPair v1 v2)) (if b then v1 else v2)
  | SUnfold : ∀ (X X' : Atom) (v : expr) (_ : wval v), step G (EUnfold X (EFold X' v)) v
  | SFun : ∀ (x : Atom) (T : lexpr) (e : expr) (_ : Eq (lookup x G) (some (DFun T e))), step G (EGVar x) e
  | SOADT : ∀ (X : Atom) (τ' τ v : expr) (_ : wval v) (_ : Eq (lookup X G) (some (DOADT τ' τ))), step G (EApp (EGVar X) v) (openE v τ)
  | SSec : ∀ (b : Bool), step G (ESec (ELit b)) (EBoxedLit b)
  | SOInj : ∀ (b : Bool) (ω v : expr) (_ : otval ω) (_ : oval v), step G (EInj true b ω v) (EBoxedInj b ω v)
  | SMux : ∀ (b : Bool) (v1 v2 : expr) (_ : wval v1) (_ : wval v2), step G (EMux (EBoxedLit b) v1 v2) (if b then v1 else v2)
  | SOCase : ∀ (b : Bool) (ω1 ω2 v e1 e2 v1 v2 : expr) (_ : oval v) (_ : ovalty v1 ω1) (_ : ovalty v2 ω2), step G (ECase true (EBoxedInj b (ESum true ω1 ω2) v) e1 e2) (EIte true (EBoxedLit b) (if b then openE v e1 else openE v1 e1) (if b then openE v2 e2 else openE v e2))
  | STapeOIf : ∀ (b : Bool) (v1 v2 : expr) (_ : woval v1) (_ : woval v2), step G (ETape (EIte true (EBoxedLit b) v1 v2)) (EMux (EBoxedLit b) (ETape v1) (ETape v2))
  | STapePair : ∀ (v1 v2 : expr) (_ : woval v1) (_ : woval v2), step G (ETape (EPair v1 v2)) (EPair (ETape v1) (ETape v2))
  | STapeUnitV : step G (ETape EUnitV) EUnitV
  | STapeBoxedLit : ∀ (b : Bool), step G (ETape (EBoxedLit b)) (EBoxedLit b)
  | STapeBoxedInj : ∀ (b : Bool) (ω v : expr) (_ : otval ω) (_ : oval v), step G (ETape (EBoxedInj b ω v)) (EBoxedInj b ω v)
  | SOIf : ∀ (b : Bool) (v1 v2 : expr) (ec : ∀ (_ : expr), expr) (_ : lectx ec) (_ : wval v1) (_ : wval v2), step G (ec (EIte true (EBoxedLit b) v1 v2)) (EIte true (EBoxedLit b) (ec v1) (ec v2))
  | SCtx : ∀ (ec : ∀ (_ : expr), expr) (e e' : expr) (_ : ectx ec) (_ : step G e e'), step G (ec e) (ec e')

inductive kind : Type where
  | KAny : kind
  | KPublic : kind
  | KObliv : kind
  | KMixed : kind
open kind
def kjoin : kind → kind → kind
  | KAny, b => b
  | KPublic, KAny | KPublic, KPublic => KPublic
  | KObliv, KAny | KObliv, KObliv => KObliv
  | KPublic, KObliv | KObliv, KPublic | KPublic, KMixed | KObliv, KMixed | KMixed, _ => KMixed
def kle (a b : kind) := b = kjoin a b
def ble (a b : Bool) : Prop := (!a || b) = true

inductive pared (G : FMap gdef) : ∀ (_ : expr) (_ : expr), Prop where
  | RApp : ∀ (l : Bool) (τ e1 e2 e1' e2' : expr) (L : (List Atom)) (_ : pared G e1 e1') (_ : ∀ (x : Atom) (_ : Not (mem x L)), pared G (openE (EFVar x) e2) (openE (EFVar x) e2')) (_ : lc τ), pared G (EApp (EAbs l τ e2) e1) (openE e1' e2')
  | RFun : ∀ (x : Atom) (T : lexpr) (e : expr) (_ : Eq (lookup x G) (some (DFun T e))), pared G (EGVar x) e
  | ROADT : ∀ (X : Atom) (τ' τ e e' : expr) (_ : Eq (lookup X G) (some (DOADT τ' τ))) (_ : pared G e e'), pared G (EApp (EGVar X) e) (openE e' τ)
  | RLet : ∀ (e1 e2 e1' e2' : expr) (L : (List Atom)) (_ : pared G e1 e1') (_ : ∀ (x : Atom) (_ : Not (mem x L)), pared G (openE (EFVar x) e2) (openE (EFVar x) e2')), pared G (ELet e1 e2) (openE e1' e2')
  | RProj : ∀ (b : Bool) (e1 e2 e1' e2' : expr) (_ : pared G e1 e1') (_ : pared G e2 e2'), pared G (EProj b (EPair e1 e2)) (if b then e1' else e2')
  | RFold : ∀ (X X' : Atom) (e e' : expr) (_ : pared G e e'), pared G (EUnfold X (EFold X' e)) e'
  | RIf : ∀ (b : Bool) (e1 e2 e1' e2' : expr) (_ : pared G e1 e1') (_ : pared G e2 e2'), pared G (EIte false (ELit b) e1 e2) (if b then e1' else e2')
  | RCase : ∀ (b : Bool) (τ e0 e1 e2 e0' e1' e2' : expr) (L1 L2 : (List Atom)) (_ : pared G e0 e0') (_ : ∀ (x : Atom) (_ : Not (mem x L1)), pared G (openE (EFVar x) e1) (openE (EFVar x) e1')) (_ : ∀ (x : Atom) (_ : Not (mem x L2)), pared G (openE (EFVar x) e2) (openE (EFVar x) e2')) (_ : lc τ), pared G (ECase false (EInj false b τ e0) e1 e2) (if b then openE e0' e1' else openE e0' e2')
  | RMux : ∀ (b : Bool) (e1 e2 e1' e2' : expr) (_ : pared G e1 e1') (_ : pared G e2 e2'), pared G (EMux (EBoxedLit b) e1 e2) (if b then e1' else e2')
  | RSec : ∀ (b : Bool), pared G (ESec (ELit b)) (EBoxedLit b)
  | ROInj : ∀ (b : Bool) (ω v : expr) (_ : otval ω) (_ : oval v), pared G (EInj true b ω v) (EBoxedInj b ω v)
  | ROIf : ∀ (b : Bool) (e1 e2 e1' e2' : expr) (_ : pared G e1 e1') (_ : pared G e2 e2'), pared G (EIte true (EBoxedLit b) e1 e2) (if b then e1' else e2')
  | ROCase : ∀ (b : Bool) (ω1 ω2 v v1 v2 e1 e2 e1' e2' : expr) (L1 L2 : (List Atom)) (_ : oval v) (_ : ovalty v1 ω1) (_ : ovalty v2 ω2) (_ : ∀ (x : Atom) (_ : Not (mem x L1)), pared G (openE (EFVar x) e1) (openE (EFVar x) e1')) (_ : ∀ (x : Atom) (_ : Not (mem x L2)), pared G (openE (EFVar x) e2) (openE (EFVar x) e2')), pared G (ECase true (EBoxedInj b (ESum true ω1 ω2) v) e1 e2) (EIte true (EBoxedLit b) (if b then openE v e1' else openE v1 e1') (if b then openE v2 e2' else openE v e2'))
  | ROIfApp : ∀ (b : Bool) (e1 e2 e e1' e2' e' : expr) (_ : pared G e1 e1') (_ : pared G e2 e2') (_ : pared G e e'), pared G (EApp (EIte true (EBoxedLit b) e1 e2) e) (EIte true (EBoxedLit b) (EApp e1' e') (EApp e2' e'))
  | ROIfSec : ∀ (b : Bool) (e1 e2 e1' e2' : expr) (_ : pared G e1 e1') (_ : pared G e2 e2'), pared G (ESec (EIte true (EBoxedLit b) e1 e2)) (EIte true (EBoxedLit b) (ESec e1') (ESec e2'))
  | ROIfIf : ∀ (b : Bool) (e1 e2 e3 e4 e1' e2' e3' e4' : expr) (_ : pared G e1 e1') (_ : pared G e2 e2') (_ : pared G e3 e3') (_ : pared G e4 e4'), pared G (EIte false (EIte true (EBoxedLit b) e1 e2) e3 e4) (EIte true (EBoxedLit b) (EIte false e1' e3' e4') (EIte false e2' e3' e4'))
  | ROIfProj : ∀ (b b' : Bool) (e1 e2 e1' e2' : expr) (_ : pared G e1 e1') (_ : pared G e2 e2'), pared G (EProj b' (EIte true (EBoxedLit b) e1 e2)) (EIte true (EBoxedLit b) (EProj b' e1') (EProj b' e2'))
  | ROIfCase : ∀ (b : Bool) (e1 e2 e3 e4 e1' e2' e3' e4' : expr) (L1 L2 : (List Atom)) (_ : pared G e1 e1') (_ : pared G e2 e2') (_ : ∀ (x : Atom) (_ : Not (mem x L1)), pared G (openE (EFVar x) e3) (openE (EFVar x) e3')) (_ : ∀ (x : Atom) (_ : Not (mem x L2)), pared G (openE (EFVar x) e4) (openE (EFVar x) e4')), pared G (ECase false (EIte true (EBoxedLit b) e1 e2) e3 e4) (EIte true (EBoxedLit b) (ECase false e1' e3' e4') (ECase false e2' e3' e4'))
  | ROIfUnfold : ∀ (X : Atom) (b : Bool) (e1 e2 e1' e2' : expr) (_ : pared G e1 e1') (_ : pared G e2 e2'), pared G (EUnfold X (EIte true (EBoxedLit b) e1 e2)) (EIte true (EBoxedLit b) (EUnfold X e1') (EUnfold X e2'))
  | RTapeOIf : ∀ (b : Bool) (e1 e2 e1' e2' : expr) (_ : pared G e1 e1') (_ : pared G e2 e2'), pared G (ETape (EIte true (EBoxedLit b) e1 e2)) (EMux (EBoxedLit b) (ETape e1') (ETape e2'))
  | RTapePair : ∀ (e1 e2 e1' e2' : expr) (_ : pared G e1 e1') (_ : pared G e2 e2') (_ : woval e1) (_ : woval e2), pared G (ETape (EPair e1 e2)) (EPair (ETape e1') (ETape e2'))
  | RTapeUnitV : pared G (ETape EUnitV) EUnitV
  | RTapeBoxedLit : ∀ (b : Bool), pared G (ETape (EBoxedLit b)) (EBoxedLit b)
  | RTapeBoxedInj : ∀ (b : Bool) (ω v : expr) (_ : otval ω) (_ : oval v), pared G (ETape (EBoxedInj b ω v)) (EBoxedInj b ω v)
  | RCgrPi : ∀ (l : Bool) (τ1 τ2 τ1' τ2' : expr) (L : (List Atom)) (_ : pared G τ1 τ1') (_ : ∀ (x : Atom) (_ : Not (mem x L)), pared G (openE (EFVar x) τ2) (openE (EFVar x) τ2')), pared G (EPi l τ1 τ2) (EPi l τ1' τ2')
  | RCgrAbs : ∀ (l : Bool) (τ e τ' e' : expr) (L : (List Atom)) (_ : pared G τ τ') (_ : ∀ (x : Atom) (_ : Not (mem x L)), pared G (openE (EFVar x) e) (openE (EFVar x) e')), pared G (EAbs l τ e) (EAbs l τ' e')
  | RCgrApp : ∀ (e1 e2 e1' e2' : expr) (_ : pared G e1 e1') (_ : pared G e2 e2'), pared G (EApp e1 e2) (EApp e1' e2')
  | RCgrLet : ∀ (e1 e2 e1' e2' : expr) (L : (List Atom)) (_ : pared G e1 e1') (_ : ∀ (x : Atom) (_ : Not (mem x L)), pared G (openE (EFVar x) e2) (openE (EFVar x) e2')), pared G (ELet e1 e2) (ELet e1' e2')
  | RCgrSec : ∀ (e e' : expr) (_ : pared G e e'), pared G (ESec e) (ESec e')
  | RCgrIf : ∀ (l : Bool) (e0 e1 e2 e0' e1' e2' : expr) (_ : pared G e0 e0') (_ : pared G e1 e1') (_ : pared G e2 e2'), pared G (EIte l e0 e1 e2) (EIte l e0' e1' e2')
  | RCgrProd : ∀ (τ1 τ2 τ1' τ2' : expr) (_ : pared G τ1 τ1') (_ : pared G τ2 τ2'), pared G (EProd τ1 τ2) (EProd τ1' τ2')
  | RCgrPair : ∀ (e1 e2 e1' e2' : expr) (_ : pared G e1 e1') (_ : pared G e2 e2'), pared G (EPair e1 e2) (EPair e1' e2')
  | RCgrProj : ∀ (b : Bool) (e e' : expr) (_ : pared G e e'), pared G (EProj b e) (EProj b e')
  | RCgrSum : ∀ (l : Bool) (τ1 τ2 τ1' τ2' : expr) (_ : pared G τ1 τ1') (_ : pared G τ2 τ2'), pared G (ESum l τ1 τ2) (ESum l τ1' τ2')
  | RCgrInj : ∀ (l b : Bool) (τ e τ' e' : expr) (_ : pared G e e') (_ : pared G τ τ'), pared G (EInj l b τ e) (EInj l b τ' e')
  | RCgrCase : ∀ (l : Bool) (e0 e1 e2 e0' e1' e2' : expr) (L1 L2 : (List Atom)) (_ : pared G e0 e0') (_ : ∀ (x : Atom) (_ : Not (mem x L1)), pared G (openE (EFVar x) e1) (openE (EFVar x) e1')) (_ : ∀ (x : Atom) (_ : Not (mem x L2)), pared G (openE (EFVar x) e2) (openE (EFVar x) e2')), pared G (ECase l e0 e1 e2) (ECase l e0' e1' e2')
  | RCgrFold : ∀ (X : Atom) (e e' : expr) (_ : pared G e e'), pared G (EFold X e) (EFold X e')
  | RCgrUnfold : ∀ (X : Atom) (e e' : expr) (_ : pared G e e'), pared G (EUnfold X e) (EUnfold X e')
  | RCgrMux : ∀ (e0 e1 e2 e0' e1' e2' : expr) (_ : pared G e0 e0') (_ : pared G e1 e1') (_ : pared G e2 e2'), pared G (EMux e0 e1 e2) (EMux e0' e1' e2')
  | RCgrTape : ∀ (e e' : expr) (_ : pared G e e'), pared G (ETape e) (ETape e')
  | RRefl : ∀ (e : expr) (_ : lc e), pared G e e

inductive pared_equiv (G : FMap gdef) : ∀ (_ : expr) (_ : expr), Prop where
  | QRRefl : ∀ (e : expr), pared_equiv G e e
  | QRRedL : ∀ (e1 e1' e2 : expr) (_ : pared G e1 e1') (_ : pared_equiv G e1' e2), pared_equiv G e1 e2
  | QRRedR : ∀ (e1 e2 e2' : expr) (_ : pared G e2 e2') (_ : pared_equiv G e1 e2'), pared_equiv G e1 e2

mutual
inductive typing (G : FMap gdef) : ∀ (_ : FMap lexpr) (_ : expr) (_ : Bool) (_ : expr), Prop where
  | TFVar : ∀ (Γ : FMap lexpr) (x : Atom) (l : Bool) (τ : expr) (κ : kind) (_ : Eq (lookup x Γ) (some (Prod.mk l τ))) (_ : kinding G Γ τ κ), typing G Γ (EFVar x) l τ
  | TUnit : ∀ (Γ : FMap lexpr), typing G Γ EUnitV false EUnitT
  | TLit : ∀ (Γ : FMap lexpr) (b : Bool), typing G Γ (ELit b) false (EBool false)
  | TFun : ∀ (Γ : FMap lexpr) (x : Atom) (l : Bool) (τ e : expr) (_ : Eq (lookup x G) (some (DFun (Prod.mk l τ) e))), typing G Γ (EGVar x) l τ
  | TAbs : ∀ (Γ : FMap lexpr) (l1 l2 : Bool) (e τ1 τ2 : expr) (κ : kind) (L : (List Atom)) (_ : ∀ (x : Atom) (_ : Not (mem x L)), typing G (insert x (Prod.mk l2 τ2) Γ) (openE (EFVar x) e) l1 (openE (EFVar x) τ1)) (_ : kinding G Γ τ2 κ), typing G Γ (EAbs l2 τ2 e) l1 (EPi l2 τ2 τ1)
  | TLet : ∀ (Γ : FMap lexpr) (l1 l2 l : Bool) (e1 e2 τ1 τ2 : expr) (L : (List Atom)) (_ : typing G Γ e1 l1 τ1) (_ : ∀ (x : Atom) (_ : Not (mem x L)), typing G (insert x (Prod.mk l1 τ1) Γ) (openE (EFVar x) e2) l2 (openE (EFVar x) τ2)) (_ : Eq l (Bool.or l1 l2)), typing G Γ (ELet e1 e2) l (openE e1 τ2)
  | TApp : ∀ (Γ : FMap lexpr) (l1 l2 : Bool) (e1 e2 τ1 τ2 : expr) (_ : typing G Γ e1 l1 (EPi l2 τ2 τ1)) (_ : typing G Γ e2 l2 τ2), typing G Γ (EApp e1 e2) l1 (openE e2 τ1)
  | TPair : ∀ (Γ : FMap lexpr) (l1 l2 l : Bool) (e1 e2 τ1 τ2 : expr) (_ : typing G Γ e1 l1 τ1) (_ : typing G Γ e2 l2 τ2) (_ : Eq l (Bool.or l1 l2)), typing G Γ (EPair e1 e2) l (EProd τ1 τ2)
  | TProj : ∀ (Γ : FMap lexpr) (l b : Bool) (e τ1 τ2 : expr) (_ : typing G Γ e l (EProd τ1 τ2)), typing G Γ (EProj b e) l (if b then τ1 else τ2)
  | TInj : ∀ (Γ : FMap lexpr) (l b : Bool) (e τ1 τ2 : expr) (κ : kind) (_ : typing G Γ e l (if b then τ1 else τ2)) (_ : kinding G Γ (ESum false τ1 τ2) κ), typing G Γ (EInj false b (ESum false τ1 τ2) e) l (ESum false τ1 τ2)
  | TIf : ∀ (Γ : FMap lexpr) (l1 l2 l : Bool) (e0 e1 e2 τ : expr) (κ : kind) (_ : typing G Γ e0 false (EBool false)) (_ : typing G Γ e1 l1 (openE (ELit true) τ)) (_ : typing G Γ e2 l2 (openE (ELit false) τ)) (_ : kinding G Γ (openE e0 τ) κ) (_ : Eq l (Bool.or l1 l2)), typing G Γ (EIte false e0 e1 e2) l (openE e0 τ)
  | TIfNoDep : ∀ (Γ : FMap lexpr) (l0 l1 l2 l : Bool) (e0 e1 e2 τ : expr) (_ : typing G Γ e0 l0 (EBool false)) (_ : typing G Γ e1 l1 τ) (_ : typing G Γ e2 l2 τ) (_ : Eq l (Bool.or (Bool.or l0 l1) l2)), typing G Γ (EIte false e0 e1 e2) l τ
  | TCase : ∀ (Γ : FMap lexpr) (l1 l2 l : Bool) (e0 e1 e2 τ1 τ2 τ : expr) (κ : kind) (L1 L2 : (List Atom)) (_ : typing G Γ e0 false (ESum false τ1 τ2)) (_ : ∀ (x : Atom) (_ : Not (mem x L1)), typing G (insert x (Prod.mk false τ1) Γ) (openE (EFVar x) e1) l1 (openE (EInj false true (ESum false τ1 τ2) (EFVar x)) τ)) (_ : ∀ (x : Atom) (_ : Not (mem x L2)), typing G (insert x (Prod.mk false τ2) Γ) (openE (EFVar x) e2) l2 (openE (EInj false false (ESum false τ1 τ2) (EFVar x)) τ)) (_ : kinding G Γ (openE e0 τ) κ) (_ : Eq l (Bool.or l1 l2)), typing G Γ (ECase false e0 e1 e2) l (openE e0 τ)
  | TCaseNoDep : ∀ (Γ : FMap lexpr) (l0 l1 l2 l : Bool) (e0 e1 e2 τ1 τ2 τ : expr) (κ : kind) (L1 L2 : (List Atom)) (_ : typing G Γ e0 l0 (ESum false τ1 τ2)) (_ : ∀ (x : Atom) (_ : Not (mem x L1)), typing G (insert x (Prod.mk l0 τ1) Γ) (openE (EFVar x) e1) l1 τ) (_ : ∀ (x : Atom) (_ : Not (mem x L2)), typing G (insert x (Prod.mk l0 τ2) Γ) (openE (EFVar x) e2) l2 τ) (_ : kinding G Γ τ κ) (_ : Eq l (Bool.or (Bool.or l0 l1) l2)), typing G Γ (ECase false e0 e1 e2) l τ
  | TFold : ∀ (Γ : FMap lexpr) (l : Bool) (X : Atom) (e τ : expr) (_ : Eq (lookup X G) (some (DADT τ))) (_ : typing G Γ e l τ), typing G Γ (EFold X e) l (EGVar X)
  | TUnfold : ∀ (Γ : FMap lexpr) (l : Bool) (X : Atom) (e τ : expr) (_ : Eq (lookup X G) (some (DADT τ))) (_ : typing G Γ e l (EGVar X)), typing G Γ (EUnfold X e) l τ
  | TSec : ∀ (Γ : FMap lexpr) (l : Bool) (e : expr) (_ : typing G Γ e l (EBool false)), typing G Γ (ESec e) l (EBool true)
  | TMux : ∀ (Γ : FMap lexpr) (e0 e1 e2 τ : expr) (_ : typing G Γ e0 false (EBool true)) (_ : typing G Γ e1 false τ) (_ : typing G Γ e2 false τ) (_ : kinding G Γ τ KObliv), typing G Γ (EMux e0 e1 e2) false τ
  | TOInj : ∀ (Γ : FMap lexpr) (b : Bool) (e τ1 τ2 : expr) (_ : typing G Γ e false (if b then τ1 else τ2)) (_ : kinding G Γ (ESum true τ1 τ2) KObliv), typing G Γ (EInj true b (ESum true τ1 τ2) e) false (ESum true τ1 τ2)
  | TOIf : ∀ (Γ : FMap lexpr) (l1 l2 : Bool) (e0 e1 e2 τ : expr) (κ : kind) (_ : typing G Γ e0 false (EBool true)) (_ : typing G Γ e1 l1 τ) (_ : typing G Γ e2 l2 τ) (_ : kinding G Γ τ κ), typing G Γ (EIte true e0 e1 e2) true τ
  | TOCase : ∀ (Γ : FMap lexpr) (l1 l2 : Bool) (e0 e1 e2 τ1 τ2 τ : expr) (κ : kind) (L1 L2 : (List Atom)) (_ : typing G Γ e0 false (ESum true τ1 τ2)) (_ : ∀ (x : Atom) (_ : Not (mem x L1)), typing G (insert x (Prod.mk false τ1) Γ) (openE (EFVar x) e1) l1 τ) (_ : ∀ (x : Atom) (_ : Not (mem x L2)), typing G (insert x (Prod.mk false τ2) Γ) (openE (EFVar x) e2) l2 τ) (_ : kinding G Γ τ κ), typing G Γ (ECase true e0 e1 e2) true τ
  | TTape : ∀ (Γ : FMap lexpr) (l : Bool) (e τ : expr) (_ : typing G Γ e l τ) (_ : kinding G Γ τ KObliv), typing G Γ (ETape e) false τ
  | TBoxedLit : ∀ (Γ : FMap lexpr) (b : Bool), typing G Γ (EBoxedLit b) false (EBool true)
  | TBoxedInj : ∀ (Γ : FMap lexpr) (b : Bool) (v ω : expr) (_ : ovalty (EBoxedInj b ω v) ω), typing G Γ (EBoxedInj b ω v) false ω
  | TConv : ∀ (Γ : FMap lexpr) (l l' : Bool) (e τ τ' : expr) (κ : kind) (_ : typing G Γ e l' τ') (_ : pared_equiv G τ' τ) (_ : kinding G Γ τ κ) (_ : ble l' l), typing G Γ e l τ
inductive kinding (G : FMap gdef) : ∀ (_ : FMap lexpr) (_ : expr) (_ : kind), Prop where
  | KADT : ∀ (Γ : FMap lexpr) (X : Atom) (τ : expr) (_ : Eq (lookup X G) (some (DADT τ))), kinding G Γ (EGVar X) KPublic
  | KUnit : ∀ (Γ : FMap lexpr), kinding G Γ EUnitT KAny
  | KBool : ∀ (Γ : FMap lexpr) (l : Bool), kinding G Γ (EBool l) (if l then KObliv else KPublic)
  | KPi : ∀ (Γ : FMap lexpr) (l : Bool) (τ1 τ2 : expr) (κ1 κ2 : kind) (L : (List Atom)) (_ : ∀ (x : Atom) (_ : Not (mem x L)), kinding G (insert x (Prod.mk l τ1) Γ) (openE (EFVar x) τ2) κ2) (_ : kinding G Γ τ1 κ1), kinding G Γ (EPi l τ1 τ2) KMixed
  | KProd : ∀ (Γ : FMap lexpr) (τ1 τ2 : expr) (κ : kind) (_ : kinding G Γ τ1 κ) (_ : kinding G Γ τ2 κ), kinding G Γ (EProd τ1 τ2) κ
  | KSum : ∀ (Γ : FMap lexpr) (τ1 τ2 : expr) (κ : kind) (_ : kinding G Γ τ1 κ) (_ : kinding G Γ τ2 κ), kinding G Γ (ESum false τ1 τ2) (kjoin κ KPublic)
  | KOSum : ∀ (Γ : FMap lexpr) (τ1 τ2 : expr) (_ : kinding G Γ τ1 KObliv) (_ : kinding G Γ τ2 KObliv), kinding G Γ (ESum true τ1 τ2) KObliv
  | KOADT : ∀ (Γ : FMap lexpr) (e' e τ : expr) (X : Atom) (_ : Eq (lookup X G) (some (DOADT τ e'))) (_ : typing G Γ e false τ), kinding G Γ (EApp (EGVar X) e) KObliv
  | KIf : ∀ (Γ : FMap lexpr) (e0 τ1 τ2 : expr) (_ : typing G Γ e0 false (EBool false)) (_ : kinding G Γ τ1 KObliv) (_ : kinding G Γ τ2 KObliv), kinding G Γ (EIte false e0 τ1 τ2) KObliv
  | KCase : ∀ (Γ : FMap lexpr) (e0 τ1 τ2 τ1' τ2' : expr) (L1 L2 : (List Atom)) (_ : typing G Γ e0 false (ESum false τ1' τ2')) (_ : ∀ (x : Atom) (_ : Not (mem x L1)), kinding G (insert x (Prod.mk false τ1') Γ) (openE (EFVar x) τ1) KObliv) (_ : ∀ (x : Atom) (_ : Not (mem x L2)), kinding G (insert x (Prod.mk false τ2') Γ) (openE (EFVar x) τ2) KObliv), kinding G Γ (ECase false e0 τ1 τ2) KObliv
  | KLet : ∀ (Γ : FMap lexpr) (e τ τ' : expr) (L : (List Atom)) (_ : typing G Γ e false τ') (_ : ∀ (x : Atom) (_ : Not (mem x L)), kinding G (insert x (Prod.mk false τ') Γ) (openE (EFVar x) τ) KObliv), kinding G Γ (ELet e τ) KObliv
  | KSub : ∀ (Γ : FMap lexpr) (τ : expr) (κ κ' : kind) (_ : kinding G Γ τ κ') (_ : kle κ' κ), kinding G Γ τ κ
end

inductive gdef_typing : ∀ (_ : FMap gdef) (_ : gdef), Prop where
  | DTADT : ∀ (G : FMap gdef) (τ : expr) (_ : kinding G [] τ KPublic), gdef_typing G (DADT τ)
  | DTOADT : ∀ (G : FMap gdef) (τ e : expr) (L : (List Atom)) (_ : kinding G [] τ KPublic) (_ : ∀ (x : Atom) (_ : Not (mem x L)), kinding G (singletonM x (Prod.mk false τ)) (openE (EFVar x) e) KObliv), gdef_typing G (DOADT τ e)
  | DTFun : ∀ (G : FMap gdef) (l : Bool) (τ e : expr) (κ : kind) (_ : kinding G [] τ κ) (_ : typing G [] e l τ), gdef_typing G (DFun (Prod.mk l τ) e)

def gctx_typing (G : FMap gdef) := ∀ x D, lookup x G = some D → gdef_typing G D
def program_typing (G : FMap gdef) (e τ : expr) := gctx_typing G ∧ typing G [] e false τ

inductive Steps (G : FMap gdef) : Nat → expr → expr → Prop where
  | zero : Steps G 0 e e
  | succ : step G e e' → Steps G n e' e'' → Steps G (n+1) e e''
def trace_indistinguishable (G : FMap gdef) (e1 e2 : expr) := ∀ n e1', Steps G n e1 e1' → (∃ e2', Steps G n e2 e2') ∧ (∀ e2', Steps G n e2 e2' → indistinguishable e1' e2')
theorem obliviousness (G : FMap gdef) (e1 e2 τ1 τ2 : expr) : program_typing G e1 τ1 → program_typing G e2 τ2 → indistinguishable e1 e2 → trace_indistinguishable G e1 e2 := by sorry

end OADT
