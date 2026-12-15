import Syntax
namespace IDOT
open avar init_typ typ typs dec Defn trm lit heap_def item frame
instance : Opening (heap_def M) := ⟨fun k x d => match d with
  | .heap_def_typ l t => .heap_def_typ l (openT k x t)
  | .heap_def_trm l v => .heap_def_trm l v⟩
def decLabel : dec M → Label M
  | .dec_typ l _ _ => .inl l
  | .dec_trm l _ _ => .inr l
def defLabel : Defn M → Label M
  | .def_typ l _ => .inl l
  | .def_trm l => .inr l
def heapLabel : heap_def M → Label M
  | .heap_def_typ l _ => .inl l
  | .heap_def_trm l _ => .inr l
noncomputable def getLabel (lab : α → Label M) (l : Label M) : List α → Option α := by
  classical
  exact List.find? (fun d => decide (lab d = l))
def labels_has (ds : List (heap_def M)) (d : heap_def M) := getLabel heapLabel (heapLabel d) ds = some d
def fvA : avar → FSet Var
  | .avar_b _ => from_list []
  | .avar_f x => singleSet x
mutual
def fvT : typ M → FSet Var
  | .typ_top | .typ_bot => from_list []
  | .typ_rcd d => fvD d
  | .typ_and a b | .typ_all a b => union (fvT a) (fvT b)
  | .typ_sel x _ => fvA x
  | .typ_bnd t => fvT t
  | .typ_con ts _ t => union (fvTs ts) (fvT t)
def fvD : dec M → FSet Var
  | .dec_typ _ a b | .dec_trm _ a b => union (fvT a) (fvT b)
def fvTs : typs M → FSet Var
  | .typs_nil => from_list []
  | .typs_cons a as => union (fvT a) (fvTs as)
end
def fvDef : Defn M → FSet Var
  | .def_typ _ t => fvT t
  | .def_trm _ => from_list []
def fvDefs (ds : List (Defn M)) := ds.foldr (fun d s => union (fvDef d) s) (from_list [])
abbrev Effs (M : Labels) := List (Var × M.tm)
def def_eff (x : Var) : List (Defn M) → Effs M
  | [] => []
  | .def_typ _ _ :: ds => def_eff x ds
  | .def_trm l :: ds => (x,l) :: def_eff x ds
def heap_defs_effs (x : Var) : List (heap_def M) → Effs M
  | [] => []
  | .heap_def_typ _ _ :: ds | .heap_def_trm _ (some _) :: ds => heap_defs_effs x ds
  | .heap_def_trm l none :: ds => (x,l) :: heap_defs_effs x ds
def heap_defs_points_to : List (heap_def M) → FSet Var
  | [] => from_list []
  | .heap_def_typ _ _ :: ds | .heap_def_trm _ none :: ds => heap_defs_points_to ds
  | .heap_def_trm _ (some x) :: ds => union (singleSet x) (heap_defs_points_to ds)
def all_notin (s t : FSet α) := ∀ x, mem x s → notin x t
def list_dom_union : List (Env α) → FSet Var
  | [] => from_list []
  | e::es => union (dom e) (list_dom_union es)
inductive ty_defs {M : Labels} {α : Type} (lab : α → Label M) (judge : Env (typ M) → α → dec M → Prop) : Env (typ M) → List α → typ M → Prop where
  | one : judge g d D → ty_defs lab judge g [d] (typ_rcd D)
  | cons : ty_defs lab judge g ds T → judge g d D → getLabel lab (lab d) ds = none → ty_defs lab judge g (d::ds) (typ_and T (typ_rcd D))
end IDOT
