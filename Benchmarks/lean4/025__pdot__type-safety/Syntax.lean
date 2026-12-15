namespace PDOT

structure Signature where
  Var : Type
  TypLabel : Type
  TrmLabel : Type
  fresh : (xs : List Var) → {x : Var // x ∉ xs}

inductive Avar (S : Signature)
  | b : Nat → Avar S
  | f : S.Var → Avar S

inductive Label (S : Signature)
  | typ : S.TypLabel → Label S
  | trm : S.TrmLabel → Label S

structure Path (S : Signature) where
  root : Avar S
  fields : List S.TrmLabel

mutual
  inductive Typ (S : Signature)
    | top | bot
    | rcd : Dec S → Typ S
    | and : Typ S → Typ S → Typ S
    | path : Path S → S.TypLabel → Typ S
    | bnd : Typ S → Typ S
    | all : Typ S → Typ S → Typ S
    | sngl : Path S → Typ S
  inductive Dec (S : Signature)
    | typ : S.TypLabel → Typ S → Typ S → Dec S
    | trm : S.TrmLabel → Typ S → Dec S
end

mutual
  inductive Trm (S : Signature)
    | val : Val S → Trm S
    | app : Path S → Path S → Trm S
    | letE : Trm S → Trm S → Trm S
    | path : Path S → Trm S
  inductive Val (S : Signature)
    | new : Typ S → Defs S → Val S
    | lam : Typ S → Trm S → Val S
  inductive MemberDef (S : Signature)
    | typ : S.TypLabel → Typ S → MemberDef S
    | trm : S.TrmLabel → Rhs S → MemberDef S
  inductive Defs (S : Signature)
    | nil
    | cons : Defs S → MemberDef S → Defs S
  inductive Rhs (S : Signature)
    | path : Path S → Rhs S
    | val : Val S → Rhs S
end

def selField (p : Path S) (b : S.TrmLabel) : Path S := ⟨p.root, b :: p.fields⟩
def selFields (p : Path S) (bs : List S.TrmLabel) : Path S := ⟨p.root, bs ++ p.fields⟩

variable {S : Signature}

def labelOfDef : MemberDef S → Label S
  | .typ a _ => .typ a
  | .trm a _ => .trm a

def labelOfDec : Dec S → Label S
  | .typ a _ _ => .typ a
  | .trm a _ => .trm a

noncomputable def getDef (l : Label S) : Defs S → Option (MemberDef S)
  | .nil => none
  | .cons ds d => by classical exact if labelOfDef d = l then some d else getDef l ds

def defsHas (ds : Defs S) (d : MemberDef S) := getDef (labelOfDef d) ds = some d
def defsHasnt (ds : Defs S) (l : Label S) := getDef l ds = none

def open_rec_avar (k : Nat) (u : S.Var) : Avar S → Avar S
  | .b i => if k = i then .f u else .b i
  | .f x => .f x

def open_rec_path (k : Nat) (u : S.Var) (p : Path S) : Path S :=
  ⟨open_rec_avar k u p.root, p.fields⟩

def open_rec_path_p (k : Nat) (u p : Path S) : Path S :=
  match p.root with
  | .b i => if k = i then ⟨u.root, p.fields ++ u.fields⟩ else p
  | .f _ => p

mutual
  def open_rec_typ (k : Nat) (u : S.Var) : Typ S → Typ S
    | .top => .top
    | .bot => .bot
    | .rcd d => .rcd (open_rec_dec k u d)
    | .and a b => .and (open_rec_typ k u a) (open_rec_typ k u b)
    | .path p l => .path (open_rec_path k u p) l
    | .bnd t => .bnd (open_rec_typ (k+1) u t)
    | .all a b => .all (open_rec_typ k u a) (open_rec_typ (k+1) u b)
    | .sngl p => .sngl (open_rec_path k u p)
  def open_rec_dec (k : Nat) (u : S.Var) : Dec S → Dec S
    | .typ l a b => .typ l (open_rec_typ k u a) (open_rec_typ k u b)
    | .trm l t => .trm l (open_rec_typ k u t)
end

mutual
  def open_rec_trm (k : Nat) (u : S.Var) : Trm S → Trm S
    | .val v => .val (open_rec_val k u v)
    | .path p => .path (open_rec_path k u p)
    | .app p q => .app (open_rec_path k u p) (open_rec_path k u q)
    | .letE t e => .letE (open_rec_trm k u t) (open_rec_trm (k+1) u e)
  def open_rec_val (k : Nat) (u : S.Var) : Val S → Val S
    | .new t ds => .new (open_rec_typ (k+1) u t) (open_rec_defs (k+1) u ds)
    | .lam t e => .lam (open_rec_typ k u t) (open_rec_trm (k+1) u e)
  def open_rec_def (k : Nat) (u : S.Var) : MemberDef S → MemberDef S
    | .typ l t => .typ l (open_rec_typ k u t)
    | .trm l r => .trm l (open_rec_defrhs k u r)
  def open_rec_defs (k : Nat) (u : S.Var) : Defs S → Defs S
    | .nil => .nil
    | .cons ds d => .cons (open_rec_defs k u ds) (open_rec_def k u d)
  def open_rec_defrhs (k : Nat) (u : S.Var) : Rhs S → Rhs S
    | .path p => .path (open_rec_path k u p)
    | .val v => .val (open_rec_val k u v)
end

def open_typ (u : S.Var) (t : Typ S) := open_rec_typ 0 u t

def open_trm (u : S.Var) (t : Trm S) := open_rec_trm 0 u t

def open_defs (u : S.Var) (t : Defs S) := open_rec_defs 0 u t

mutual
  def open_rec_typ_p (k : Nat) (u : Path S) : Typ S → Typ S
    | .top => .top
    | .bot => .bot
    | .rcd d => .rcd (open_rec_dec_p k u d)
    | .and a b => .and (open_rec_typ_p k u a) (open_rec_typ_p k u b)
    | .path p l => .path (open_rec_path_p k u p) l
    | .bnd t => .bnd (open_rec_typ_p (k+1) u t)
    | .all a b => .all (open_rec_typ_p k u a) (open_rec_typ_p (k+1) u b)
    | .sngl p => .sngl (open_rec_path_p k u p)
  def open_rec_dec_p (k : Nat) (u : Path S) : Dec S → Dec S
    | .typ l a b => .typ l (open_rec_typ_p k u a) (open_rec_typ_p k u b)
    | .trm l t => .trm l (open_rec_typ_p k u t)
end

mutual
  def open_rec_trm_p (k : Nat) (u : Path S) : Trm S → Trm S
    | .val v => .val (open_rec_val_p k u v)
    | .path p => .path (open_rec_path_p k u p)
    | .app p q => .app (open_rec_path_p k u p) (open_rec_path_p k u q)
    | .letE t e => .letE (open_rec_trm_p k u t) (open_rec_trm_p (k+1) u e)
  def open_rec_val_p (k : Nat) (u : Path S) : Val S → Val S
    | .new t ds => .new (open_rec_typ_p (k+1) u t) (open_rec_defs_p (k+1) u ds)
    | .lam t e => .lam (open_rec_typ_p k u t) (open_rec_trm_p (k+1) u e)
  def open_rec_def_p (k : Nat) (u : Path S) : MemberDef S → MemberDef S
    | .typ l t => .typ l (open_rec_typ_p k u t)
    | .trm l r => .trm l (open_rec_defrhs_p k u r)
  def open_rec_defs_p (k : Nat) (u : Path S) : Defs S → Defs S
    | .nil => .nil
    | .cons ds d => .cons (open_rec_defs_p k u ds) (open_rec_def_p k u d)
  def open_rec_defrhs_p (k : Nat) (u : Path S) : Rhs S → Rhs S
    | .path p => .path (open_rec_path_p k u p)
    | .val v => .val (open_rec_val_p k u v)
end

def open_typ_p (u : Path S) (t : Typ S) := open_rec_typ_p 0 u t

def open_trm_p (u : Path S) (t : Trm S) := open_rec_trm_p 0 u t

def open_defs_p (u : Path S) (t : Defs S) := open_rec_defs_p 0 u t

def open_defrhs_p (u : Path S) (t : Rhs S) := open_rec_defrhs_p 0 u t

mutual
  inductive ReplTyp (p q : Path S) : Typ S → Typ S → Prop
    | rrcd : ReplDec p q d e → ReplTyp p q (.rcd d) (.rcd e)
    | rand1 : ReplTyp p q t v → ReplTyp p q (.and t u) (.and v u)
    | rand2 : ReplTyp p q t v → ReplTyp p q (.and u t) (.and u v)
    | rpath : ReplTyp p q (.path (selFields p bs) a) (.path (selFields q bs) a)
    | rbnd : ReplTyp p q t v → ReplTyp p q (.bnd t) (.bnd v)
    | rall1 : ReplTyp p q t v → ReplTyp p q (.all t u) (.all v u)
    | rall2 : ReplTyp p q t v → ReplTyp p q (.all u t) (.all u v)
    | rsngl : ReplTyp p q (.sngl (selFields p bs)) (.sngl (selFields q bs))
  inductive ReplDec (p q : Path S) : Dec S → Dec S → Prop
    | rdtyp1 : ReplTyp p q t v → ReplDec p q (.typ a t u) (.typ a v u)
    | rdtyp2 : ReplTyp p q t v → ReplDec p q (.typ a u t) (.typ a u v)
    | rdtrm : ReplTyp p q t v → ReplDec p q (.trm a t) (.trm a v)
end

mutual
  def tightBounds : Typ S → Prop
    | .rcd d => tightBoundsDec d
    | .and u v => tightBounds u ∧ tightBounds v
    | .bnd u => tightBounds u
    | _ => True
  def tightBoundsDec : Dec S → Prop
    | .typ _ t u => t = u
    | .trm _ t => tightBounds t
end

end PDOT
