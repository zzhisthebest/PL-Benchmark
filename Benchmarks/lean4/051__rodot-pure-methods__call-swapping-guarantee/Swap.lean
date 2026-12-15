import ConfigTyping

namespace RoDOT
open trm typ dec typ_label typ_refcap_label label defs memberDef lit avar item stack frame ctx objctx varkind

mutual
def transform_typ (f : Nat → avar → avar) (k : Nat) (T: typ) : typ :=
  match T with
  | typ_top => typ_top
  | typ_bot => typ_bot
  | typ_rcd D => typ_rcd (transform_dec f k D)
  | typ_and T1 T2 => typ_and (transform_typ f k T1) (transform_typ f k T2)
  | typ_or T1 T2 => typ_or (transform_typ f k T1) (transform_typ f k T2)
  | typ_sel x L y => typ_sel (f k x) L (f k y)
  | typ_bnd T => typ_bnd (transform_typ f (Nat.succ k) T)
  | typ_fun T1 T2 => typ_fun (transform_typ f k T1) (transform_typ f (Nat.succ k) T2)
  | typ_nocap => typ_nocap
def transform_dec (f : Nat → avar → avar) (k : Nat) (D: dec): dec :=
  match D with
  | dec_typ L T U => dec_typ L (transform_typ f (Nat.succ k) T) (transform_typ f (Nat.succ k) U)
  | dec_fld m T U => dec_fld m (transform_typ f k T) (transform_typ f k U)
  | dec_met m TC TZ TR => dec_met m (transform_typ f (Nat.succ k) TC) (transform_typ f k TZ) (transform_typ f (Nat.succ (Nat.succ k)) TR)
end

mutual
def transform_trm (f : Nat → avar → avar) (k : Nat) (t: trm): trm :=
  match t with
  | trm_var a => trm_var (f k a)
  | trm_read v m => trm_read (f k v) m
  | trm_apply fn a => trm_apply (f k fn) (f k a)
  | trm_let t1 t2 => trm_let (transform_trm f k t1) (transform_trm f (Nat.succ k) t2)
  | trm_lit l t => trm_lit (transform_lit f k l) (transform_trm f (Nat.succ k) t)
  | trm_write v m v2 => trm_write (f k v) m (f k v2)
  | trm_call v m v2 => trm_call (f k v) m (f k v2)
def transform_lit (f : Nat → avar → avar) (k : Nat) (l: lit): lit :=
  match l with
  | lit_fun T t => lit_fun (transform_typ f k T) (transform_trm f (Nat.succ k) t)
  | lit_obj T ds => lit_obj (transform_typ f (Nat.succ k) T) (transform_defs f (Nat.succ k) ds)
def transform_def (f : Nat → avar → avar) (k : Nat) (d: memberDef): memberDef :=
  match d with
  | def_typ L T => def_typ L (transform_typ f (Nat.succ k) T)
  | def_fld m v => def_fld m (f k v)
  | def_met m e => def_met m (transform_trm f (Nat.succ (Nat.succ k)) e)
def transform_defs (f : Nat → avar → avar) (k : Nat) (ds: defs): defs :=
  match ds with
  | defs_nil => defs_nil
  | defs_cons tl d => defs_cons (transform_defs f k tl) (transform_def f k d)
end

def closeTrm (x : Var) := transform_trm (fun n v => match v with
  | avar_b i => avar_b i
  | avar_f y => if y = x then avar_b n else avar_f y) 0
def substName (x y z : Var) := if z = x then y else z
def substAvar (x y : Var) (_ : Nat) : avar → avar
  | avar_b i => avar_b i
  | avar_f z => avar_f (substName x y z)
def substTrm (x y : Var) := transform_trm (substAvar x y) 0
def substItem (x y : Var) : item → item
  | item_fun t => item_fun (substTrm x y t)
  | item_obj ds => item_obj (transform_defs (substAvar x y) 0 ds)
def substStack (x y : Var) : stack → stack
  | stack_nil => stack_nil
  | stack_cons (frame_let t) s => stack_cons (frame_let (substTrm x y t)) (substStack x y s)

def zipSub (f : Var → Var → α → α) : List Var → List Var → α → α
  | x::xs, y::ys, a => f x y (zipSub f xs ys a)
  | _, _, a => a
def similarBy (fv : α → List Var) (sub : Var → Var → α → α)
    (xs ys : List Var) (a b : α) :=
  ∃ c zs, xs.length = zs.length ∧ ys.length = zs.length ∧
    zs.Nodup ∧ (∀ z ∈ zs, z ∉ fv a ++ fv b ++ xs ++ ys) ∧
    (∀ z ∈ fv c, z ∈ zs) ∧ zipSub sub zs xs c = a ∧ zipSub sub zs ys c = b

inductive similarEnvWith (sim : List Var → List Var → α → α → Prop)
    (ys zs : List Var) (a b : List (Var × α)) : List Var → List Var → Prop where
  | empty : ys.length = zs.length → similarEnvWith sim ys zs a b [] []
  | dom : similarEnvWith sim ys zs a b xs ws → binds x i a → binds w j b → sim ys zs i j →
      similarEnvWith sim ys zs a b (x::xs) (w::ws)
  | absent : similarEnvWith sim ys zs a b xs ws → x ∉ a.map Prod.fst → w ∉ b.map Prod.fst →
      similarEnvWith sim ys zs a b (x::xs) (w::ws)
def similar_conf_1to1 (a b : config) :=
  ∃ xs ys : List Var, (xs.Nodup ∧ ∀ x ∈ xs, (fv_config a).mem x) ∧
    (ys.Nodup ∧ ∀ y ∈ ys, (fv_config b).mem y) ∧ xs.length = ys.length ∧
    similarBy fv_trm substTrm xs ys a.term b.term ∧
    similarBy fv_stack substStack xs ys a.frames b.frames ∧
    similarEnvWith (similarBy fv_item substItem) xs ys a.store b.store xs ys ∧
    similarEnvWith (similarBy (fun x => [x]) substName) xs ys a.refs b.refs xs ys

abbrev Call (x : Var) (m : met_label) (p : Var) := trm_call (avar_f x) m (avar_f p)
abbrev LetVar (y : Var) (a b : trm) := trm_let a (closeTrm y b)
structure Typed (C T A : Type) where
  context : C
  type : T
  elem : A
abbrev Trf (C T A : Type) := Typed C T A → Typed C T A → Prop
abbrev TermTrf := Trf (ctx × renv) typ trm
inductive swapLocal (md : mode) : TermTrf where
  | swap : ctx_ok g → (e.map Prod.fst).Nodup → Closed open_rec_trm t →
      (let forbidden := ctx_dom g ++ ctx_fv g ++ e.map Prod.fst ++ e.map Prod.snd ++ fv_typ u ++ fv_typ a ++ fv_typ b
       [y₁,y₂].Nodup ∧ ∀ v ∈ [y₁,y₂], v ∉ forbidden) →
      ty_var md g objctx_empty e x₁ (typ_rcd (dec_met m₁ typ_nocap z₁ typ_top)) →
      ty_var md g objctx_empty e x₂ (typ_rcd (dec_met m₂ typ_nocap z₂ typ_top)) →
      subtyp md g objctx_empty e typ_nocap z₁ → subtyp md g objctx_empty e typ_nocap z₂ →
      ty_trm md g objctx_empty e (Call x₁ m₁ p₁) a → ty_trm md g objctx_empty e (Call x₂ m₂ p₂) b →
      ty_var md g objctx_empty e p₁ z₁ → ty_var md g objctx_empty e p₂ z₂ →
      ty_trm md (ctx_push (ctx_push g y₂ v_let b) y₁ v_let a) objctx_empty e t u →
      swapLocal md ⟨(g,e),u,LetVar y₁ (Call x₁ m₁ p₁) (LetVar y₂ (Call x₂ m₂ p₂) t)⟩
                   ⟨(g,e),u,LetVar y₂ (Call x₂ m₂ p₂) (LetVar y₁ (Call x₁ m₁ p₁) t)⟩
end RoDOT
