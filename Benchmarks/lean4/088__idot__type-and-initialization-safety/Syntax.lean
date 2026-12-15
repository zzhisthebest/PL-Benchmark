namespace IDOT
structure Labels where
  ty : Type
  tm : Type
abbrev Var := Nat
abbrev Label (M : Labels) := Sum M.ty M.tm
structure FSet (α : Type) where
  holds : α → Prop
  finite : ∃ xs : List α, ∀ x, holds x ↔ x ∈ xs
def mem (x : α) (s : FSet α) := s.holds x
def notin (x : α) (s : FSet α) := ¬mem x s
def from_list (xs : List α) : FSet α := ⟨fun x => x ∈ xs, xs, fun _ => Iff.rfl⟩
def singleSet (x : α) := from_list [x]
def union (s t : FSet α) : FSet α := ⟨fun x => s.holds x ∨ t.holds x, by
  obtain ⟨xs,h⟩ := s.finite
  obtain ⟨ys,j⟩ := t.finite
  exact ⟨xs++ys, fun x => (or_congr (h x) (j x)).trans List.mem_append.symm⟩⟩
def subset (s t : FSet α) := ∀ x, mem x s → mem x t
abbrev Env (α : Type) := List (Var × α)
def concat (e f : Env α) := f ++ e
def single (x : Var) (v : α) : Env α := [(x,v)]
def dom (e : Env α) := from_list (e.map Prod.fst)
def binds (x : Var) (v : α) (e : Env α) :=
  (e.lookup x) = some v
def fresh : FSet Var → Nat → List Var → Prop
  | _,0,[] => True
  | L,n+1,x::xs => notin x L ∧ fresh (union L (singleSet x)) n xs
  | _,_,_ => False
inductive avar where | avar_b (n : Nat) | avar_f (x : Var)
open avar
inductive vars_of_avars : List Var → List avar → Prop where
  | nil : vars_of_avars [] []
  | cons : vars_of_avars vs avs → vars_of_avars (x::vs) (avar_f x::avs)
inductive init_typ where | committed | free | unspecified
mutual
inductive typ (M : Labels) where
  | typ_top | typ_bot
  | typ_rcd (d : dec M)
  | typ_and (a b : typ M)
  | typ_sel (a : avar) (l : M.ty)
  | typ_bnd (a : typ M)
  | typ_all (s t : typ M)
  | typ_con (ts : typs M) (is' : List init_typ) (t : typ M)
inductive typs (M : Labels) where
  | typs_nil
  | typs_cons (t : typ M) (ts : typs M)
inductive dec (M : Labels) where
  | dec_typ (l : M.ty) (s t : typ M)
  | dec_trm (l : M.tm) (s t : typ M)
end
inductive Defn (M : Labels) where
  | def_typ (l : M.ty) (t : typ M)
  | def_trm (l : M.tm)
mutual
inductive trm (M : Labels) where
  | trm_var (a : avar)
  | trm_sel (a : avar) (l : M.tm)
  | trm_app (f a : avar)
  | trm_let (t : typ M) (a b : trm M)
  | trm_lit (t : typ M) (l : lit M) (b : trm M)
  | trm_asn (a : avar) (l : M.tm) (b : avar)
  | trm_new (a : avar) (xs : List avar)
inductive lit (M : Labels) where
  | lit_fun (t : typ M) (e : trm M)
  | lit_con (ts : typs M) (is' : List init_typ) (t : typ M) (ds : List (Defn M)) (b : trm M)
end
inductive heap_def (M : Labels) where
  | heap_def_typ (l : M.ty) (t : typ M)
  | heap_def_trm (l : M.tm) (x : Option Var)
inductive item (M : Labels) where
  | item_obj (t : typ M) (ds : List (heap_def M))
  | item_lit (l : lit M)
inductive frame (M : Labels) where
  | frame_let (t : trm M)
  | frame_ret (x : Var)
abbrev Config (M : Labels) := (trm M × List (frame M)) × Env (item M)
def typs_to_list : typs M → List (typ M)
  | .typs_nil => []
  | .typs_cons a as => a :: typs_to_list as
def openA (k : Nat) (x : Var) : avar → avar
  | .avar_b i => if k = i then .avar_f x else .avar_b i
  | .avar_f y => .avar_f y
mutual
def openT (k : Nat) (x : Var) : typ M → typ M
  | .typ_top => .typ_top
  | .typ_bot => .typ_bot
  | .typ_rcd d => .typ_rcd (openD k x d)
  | .typ_and a b => .typ_and (openT k x a) (openT k x b)
  | .typ_sel a l => .typ_sel (openA k x a) l
  | .typ_bnd t => .typ_bnd (openT (k+1) x t)
  | .typ_all a b => .typ_all (openT k x a) (openT (k+1) x b)
  | .typ_con ts is' t => .typ_con (openTs k x ts) is' (openT ((typs_to_list ts).length+1+k) x t)
def openD (k : Nat) (x : Var) : dec M → dec M
  | .dec_typ l a b => .dec_typ l (openT k x a) (openT k x b)
  | .dec_trm l a b => .dec_trm l (openT k x a) (openT k x b)
def openTs (k : Nat) (x : Var) : typs M → typs M
  | .typs_nil => .typs_nil
  | .typs_cons a b => .typs_cons (openT k x a) (openTs k x b)
end
def openDef (k : Nat) (x : Var) : Defn M → Defn M
  | .def_typ l t => .def_typ l (openT k x t)
  | .def_trm l => .def_trm l
mutual
def openTr (k : Nat) (x : Var) : trm M → trm M
  | .trm_var a => .trm_var (openA k x a)
  | .trm_sel a l => .trm_sel (openA k x a) l
  | .trm_app f a => .trm_app (openA k x f) (openA k x a)
  | .trm_let t a b => .trm_let (openT k x t) (openTr k x a) (openTr (k+1) x b)
  | .trm_lit t l a => .trm_lit (openT k x t) (openLit k x l) (openTr (k+1) x a)
  | .trm_asn a l b => .trm_asn (openA k x a) l (openA k x b)
  | .trm_new a xs => .trm_new (openA k x a) (xs.map (openA k x))
def openLit (k : Nat) (x : Var) : lit M → lit M
  | .lit_fun t a => .lit_fun (openT k x t) (openTr (k+1) x a)
  | .lit_con ts is' t ds a =>
    let k' := (typs_to_list ts).length+1+k
    .lit_con (openTs k x ts) is' (openT k' x t) (ds.map (openDef k' x)) (openTr k' x a)
end
class Opening (α : Type) where op : Nat → Var → α → α
instance : Opening (typ M) := ⟨openT⟩
instance : Opening (typs M) := ⟨openTs⟩
instance : Opening (trm M) := ⟨openTr⟩
instance : Opening (Defn M) := ⟨openDef⟩
instance : Opening avar := ⟨openA⟩
instance [Opening α] : Opening (List α) := ⟨fun k x => List.map (Opening.op k x)⟩
def openMany [Opening α] : Nat → List Var → α → α
  | _,[],v => v
  | k,x::xs,v => openMany (k+1) xs (Opening.op k x v)
def heap_def_of_def : Defn M → heap_def M
  | .def_typ l t => .heap_def_typ l t
  | .def_trm l => .heap_def_trm l none
def heap_defs_of_defs (ds : List (Defn M)) := ds.map heap_def_of_def
end IDOT
