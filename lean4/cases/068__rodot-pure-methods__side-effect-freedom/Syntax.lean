namespace RoDOT

abbrev Var := Nat
abbrev fld_label := List UInt8
abbrev met_label := List UInt8
abbrev typ_normal_label := List UInt8
inductive typ_refcap_label where
  | typ_refcap_mutability
  deriving DecidableEq
inductive typ_label where
  | typ_label_normal : typ_normal_label → typ_label
  | typ_label_refcap : typ_refcap_label → typ_label
  deriving DecidableEq
inductive label where
  | label_typ : typ_label → label
  | label_fld : fld_label → label
  | label_met : met_label → label
  deriving DecidableEq
inductive avar where
  | avar_b : Nat → avar
  | avar_f : Var → avar
inductive varkind where
  | v_loc | v_ref | v_par | v_self | v_let | v_recv
  deriving DecidableEq
open avar typ_label typ_refcap_label label varkind

def open_rec_avar (k : Nat) (u : Var) : avar → avar
  | avar_b i => if k = i then avar_f u else avar_b i
  | avar_f x => avar_f x
def seal_rec_avar (k : Nat) (u : Var) : avar → avar
  | avar_b i => if k ≤ i then avar_f u else avar_b i
  | avar_f x => avar_f x
def fv_avar : avar → List Var
  | avar_b _ => []
  | avar_f x => [x]

mutual
inductive typ where
  | typ_top  : typ
  | typ_bot  : typ
  | typ_rcd  : dec → typ
  | typ_and  : typ → typ → typ
  | typ_or   : typ → typ → typ
  | typ_sel  : avar → typ_label → avar → typ
  | typ_bnd  : typ → typ
  | typ_fun  : typ → typ → typ
  | typ_nocap: typ

inductive dec where
  | dec_typ: typ_label → typ → typ → dec
  | dec_fld: fld_label → typ → typ → dec
  | dec_met: met_label →  typ → typ → typ → dec

end
open typ dec

mutual
def open_rec_typ (k: Nat) (u: Var) (T: typ) : typ :=
  match T with
  | typ_top => typ_top
  | typ_bot => typ_bot
  | typ_rcd D => typ_rcd (open_rec_dec k u D)
  | typ_and T1 T2 => typ_and (open_rec_typ k u T1) (open_rec_typ k u T2)
  | typ_or T1 T2 => typ_or (open_rec_typ k u T1) (open_rec_typ k u T2)
  | typ_sel x L y => typ_sel (open_rec_avar k u x) L (open_rec_avar k u y)
  | typ_bnd T => typ_bnd (open_rec_typ (Nat.succ k) u T)
  | typ_fun T1 T2 => typ_fun (open_rec_typ k u T1) (open_rec_typ (Nat.succ k) u T2)
  | typ_nocap => typ_nocap
def open_rec_dec (k: Nat) (u: Var) (D: dec): dec :=
  match D with
  | dec_typ L T U => dec_typ L (open_rec_typ (Nat.succ k) u T) (open_rec_typ (Nat.succ k) u U)
  | dec_fld m T U => dec_fld m (open_rec_typ k u T) (open_rec_typ k u U)
  | dec_met m TC TZ TR => dec_met m (open_rec_typ (Nat.succ k) u TC) (open_rec_typ k u TZ) (open_rec_typ (Nat.succ (Nat.succ k)) u TR)
end

mutual
def fv_typ (T: typ) : List Var :=
  match T with
  | typ_top => []
  | typ_bot => []
  | typ_rcd D => (fv_dec D)
  | typ_and T U => (fv_typ T) ++ (fv_typ U)
  | typ_or T U => (fv_typ T) ++ (fv_typ U)
  | typ_sel x L y => (fv_avar x) ++ (fv_avar y)
  | typ_bnd T => (fv_typ T)
  | typ_fun T1 T2 => (fv_typ T1) ++ (fv_typ T2)
  | typ_nocap => []
def fv_dec (D: dec) : List Var :=
  match D with
  | dec_typ L T U => (fv_typ T) ++ (fv_typ U)
  | dec_fld m T U => (fv_typ T) ++ (fv_typ U)
  | dec_met m TC TZ TR => (fv_typ TC) ++ (fv_typ TZ) ++ (fv_typ TR)
end

mutual
def seal_rec_typ (k: Nat) (u: Var) (T: typ) : typ :=
  match T with
  | typ_top => typ_top
  | typ_bot => typ_bot
  | typ_rcd D => typ_rcd (seal_rec_dec k u D)
  | typ_and T1 T2 => typ_and (seal_rec_typ k u T1) (seal_rec_typ k u T2)
  | typ_or T1 T2 => typ_or (seal_rec_typ k u T1) (seal_rec_typ k u T2)
  | typ_sel x L y => typ_sel (seal_rec_avar k u x) L (seal_rec_avar k u y)
  | typ_bnd T => typ_bnd (seal_rec_typ (Nat.succ k) u T)
  | typ_fun T1 T2 => typ_fun (seal_rec_typ k u T1) (seal_rec_typ (Nat.succ k) u T2)
  | typ_nocap => typ_nocap
def seal_rec_dec (k: Nat) (u: Var) (D: dec): dec :=
  match D with
  | dec_typ L T U => dec_typ L (seal_rec_typ (Nat.succ k) u T) (seal_rec_typ (Nat.succ k) u U)
  | dec_fld m T U => dec_fld m (seal_rec_typ k u T) (seal_rec_typ k u U)
  | dec_met m TC TZ TR => dec_met m (seal_rec_typ (Nat.succ k) u TC) (seal_rec_typ k u TZ) (seal_rec_typ (Nat.succ (Nat.succ k)) u TR)
end

mutual
inductive trm where
  | trm_var  : avar → trm
  | trm_read  : avar → fld_label → trm
  | trm_apply  : avar → avar → trm
  | trm_let  : trm → trm → trm
  | trm_lit  : lit → trm → trm
  | trm_write  : avar → fld_label → avar → trm
  | trm_call: avar → met_label → avar → trm

inductive lit where
  | lit_fun : typ → trm → lit
  | lit_obj  : typ → defs → lit

inductive memberDef where
  | def_typ  : typ_label → typ → memberDef
  | def_fld  : fld_label → avar → memberDef
  | def_met  : met_label → trm → memberDef

inductive defs where
  | defs_nil : defs
  | defs_cons : defs → memberDef → defs
end
open trm lit memberDef defs

mutual
def open_rec_trm (k: Nat) (u: Var) (t: trm): trm :=
  match t with
  | trm_var a => trm_var (open_rec_avar k u a)
  | trm_read v m => trm_read (open_rec_avar k u v) m
  | trm_apply f a => trm_apply (open_rec_avar k u f) (open_rec_avar k u a)
  | trm_let t1 t2 => trm_let (open_rec_trm k u t1) (open_rec_trm (Nat.succ k) u t2)
  | trm_lit l t => trm_lit (open_rec_lit k u l) (open_rec_trm (Nat.succ k) u t)
  | trm_write v m v2 => trm_write (open_rec_avar k u v) m (open_rec_avar k u v2)
  | trm_call v m v2 => trm_call (open_rec_avar k u v) m (open_rec_avar k u v2)
def open_rec_lit (k: Nat) (u: Var) (l: lit): lit :=
  match l with
  | lit_fun T t => lit_fun (open_rec_typ k u T) (open_rec_trm (Nat.succ k) u t)
  | lit_obj T ds => lit_obj (open_rec_typ (Nat.succ k) u T) (open_rec_defs (Nat.succ k) u ds)
def open_rec_def (k: Nat) (u: Var) (d: memberDef): memberDef :=
  match d with
  | def_typ L T => def_typ L (open_rec_typ (Nat.succ k) u T)
  | def_fld m v => def_fld m (open_rec_avar k u v)
  | def_met m e => def_met m (open_rec_trm (Nat.succ (Nat.succ k)) u e)
def open_rec_defs (k: Nat) (u: Var) (ds: defs): defs :=
  match ds with
  | defs_nil => defs_nil
  | defs_cons tl d => defs_cons (open_rec_defs k u tl) (open_rec_def k u d)
end

mutual
def fv_trm (t: trm) : List Var :=
  match t with
  | trm_var a => (fv_avar a)
  | trm_read x m => (fv_avar x)
  | trm_apply f a => (fv_avar f) ++ (fv_avar a)
  | trm_let t1 t2 => (fv_trm t1) ++ (fv_trm t2)
  | trm_lit l t => (fv_lit l) ++ (fv_trm t)
  | trm_write x m y => (fv_avar x) ++ (fv_avar y)
  | trm_call x m y => (fv_avar x) ++ (fv_avar y)
def fv_lit (l: lit) : List Var :=
  match l with
  | lit_fun T e => (fv_typ T) ++ (fv_trm e)
  | lit_obj T ds => (fv_typ T) ++ (fv_defs ds)
def fv_def (d: memberDef) : List Var :=
  match d with
  | def_typ _ T => (fv_typ T)
  | def_fld _ v => (fv_avar v)
  | def_met _ t => (fv_trm t)
def fv_defs (ds: defs) : List Var :=
  match ds with
  | defs_nil => []
  | defs_cons tl d => (fv_defs tl) ++ (fv_def d)
end


inductive mode where
  | basic | basic_no_fun | basic_incap | basic_sef_typing | rodot | rodot_top_nm | rodot_nm_compl | rodot_nm_muttop | rodot_nm_compl_muttop | rodot_sef
open mode

def mode_has_fun' (m : mode) : Bool :=
  match m with
  | basic | basic_sef_typing => true
  | _ => false

def mode_has_fun (m : mode) := mode_has_fun' m = true

def mode_has_mutability' (m : mode) : Bool :=
  match m with
  | rodot | rodot_top_nm | rodot_nm_compl | rodot_nm_muttop | rodot_nm_compl_muttop | rodot_sef => true
  | _ => false

def mode_has_mutability (m : mode) := mode_has_mutability' m = true

inductive mode_visibility where
  | mode_visibility_all | mode_visibility_hide_method
open mode_visibility

def mode_visibility' (m : mode) : mode_visibility :=
  match m with
  | rodot | rodot_top_nm | rodot_nm_compl | rodot_nm_muttop | rodot_nm_compl_muttop | rodot_sef => mode_visibility_hide_method
  | _ => mode_visibility_all

def mode_has_visibility (m : mode) := mode_visibility' m = mode_visibility_hide_method

inductive mode_refcaps where
  | mode_refcaps_none | mode_refcaps_mutability
open mode_refcaps

def mode_refcaps' (m : mode) : mode_refcaps :=
  match m with
  | rodot | rodot_top_nm | rodot_nm_compl | rodot_nm_muttop | rodot_nm_compl_muttop | rodot_sef => mode_refcaps_mutability
  | _ => mode_refcaps_none

inductive mode_refcap_corr where
  | mode_refcap_corr_same | mode_refcap_corr_ref_mutability
open mode_refcap_corr

def mode_refcap_corr' (m : mode) : mode_refcap_corr :=
  match m with
  | rodot | rodot_top_nm | rodot_nm_compl | rodot_nm_muttop | rodot_nm_compl_muttop  | rodot_sef => mode_refcap_corr_ref_mutability
  | _ => mode_refcap_corr_same

inductive mode_viewpoint_adaptation where
  | mode_viewpoint_adaptation_same | mode_viewpoint_adapt_mutability
open mode_viewpoint_adaptation

def mode_viewpoint_adaptation' (m : mode) : mode_viewpoint_adaptation :=
  match m with
  | rodot | rodot_top_nm | rodot_nm_compl | rodot_nm_muttop | rodot_nm_compl_muttop | rodot_sef => mode_viewpoint_adapt_mutability
  | _ => mode_viewpoint_adaptation_same

inductive mode_objlit_refcaps where
  | mode_objlit_refcaps_none | mode_objlit_refcaps_mutable
open mode_objlit_refcaps

def mode_objlit_refcaps' (m : mode) : mode_objlit_refcaps :=
  match m with
  | rodot | rodot_top_nm | rodot_nm_compl | rodot_nm_muttop | rodot_nm_compl_muttop | rodot_sef => mode_objlit_refcaps_mutable
  | _ => mode_objlit_refcaps_none

inductive mode_top_nm where
  | mode_top_nm_none | mode_top_nm_subtype | mode_top_nm_complement
open mode_top_nm

def mode_top_nm' (m : mode) : mode_top_nm :=
  match m with
  | rodot_top_nm | rodot_nm_muttop | rodot_sef => mode_top_nm_subtype
  | rodot_nm_compl | rodot_nm_compl_muttop  => mode_top_nm_complement
  | _ => mode_top_nm_none

def mode_has_top_nm_complement (m : mode) := mode_top_nm' m = mode_top_nm_complement

def mode_has_top_nm_subtype_boundless (m : mode) := mode_top_nm' m = mode_top_nm_subtype

inductive mode_mut_top where
  | mode_mut_top_none | mode_mut_top_subtype
open mode_mut_top

def mode_mut_top' (m : mode) : mode_mut_top :=
  match m with
  | rodot_nm_muttop | rodot_nm_compl_muttop => mode_mut_top_subtype
  | _ => mode_mut_top_none

def mode_has_mut_top (m : mode) := mode_mut_top' m = mode_mut_top_subtype

inductive mode_incap where
  | mode_incap_none | mode_incap_structural | mode_incap_nocap
open mode_incap

def mode_incap' (m : mode) : mode_incap :=
  match m with
  | basic_incap | rodot_top_nm | rodot_nm_muttop | rodot_nm_compl | rodot_nm_compl_muttop | rodot_sef => mode_incap_nocap
  | rodot => mode_incap_structural
  | _ => mode_incap_none

def mode_has_incap' (m : mode) : Bool :=
  match mode_incap' m with
  | mode_incap_none => false
  | _ => true

def mode_has_incap (m : mode) := mode_has_incap' m = true

inductive mode_sef where
  | mode_sef_none | mode_sef_guarantee
open mode_sef

def mode_sef' (m : mode) : mode_sef :=
  match m with
  | rodot_sef |  rodot_nm_muttop | rodot_nm_compl | rodot_nm_compl_muttop  | basic_sef_typing => mode_sef_guarantee
  | _ => mode_sef_none

def mode_has_sef (m : mode) := mode_sef' m = mode_sef_guarantee

inductive ctx where
  | ctx_empty
  | ctx_push : ctx → Var → varkind → typ → ctx
  | ctx_stop : ctx → ctx
  | ctx_hide : ctx → ctx
open ctx

def ctx_dom : ctx → List Var
  | ctx_empty => []
  | ctx_push g v _ _ => v :: ctx_dom g
  | ctx_stop g | ctx_hide g => ctx_dom g

def ctx_fv : ctx → List Var
  | ctx_empty => []
  | ctx_push g _ _ t => fv_typ t ++ ctx_fv g
  | ctx_stop g | ctx_hide g => ctx_fv g

inductive ctx_ok : ctx → Prop where
  | empty : ctx_ok ctx_empty
  | push : ctx_ok g → v ∉ ctx_dom g → ctx_ok (ctx_push g v vk t)
  | stop : ctx_ok g → ctx_ok (ctx_stop g)
  | hide : ctx_ok g → ctx_ok (ctx_hide g)

inductive ctx_weakens : ctx → Prop where
  | empty : ctx_weakens ctx_empty
  | push : ctx_weakens g → ctx_weakens (ctx_push g v vk t)

inductive ctx_binds : Var → typ → ctx → Prop where
  | here : ctx_binds v t (ctx_push g v vk t)
  | there : v ≠ w → ctx_binds v t g → ctx_binds v t (ctx_push g w vk u)
  | hide : ctx_binds v t g → ctx_binds v t (ctx_hide g)

inductive ctx_binds_k_after : Var → varkind → typ → ctx → ctx → Prop where
  | here : ctx_binds_k_after v vk t (ctx_push g v vk t) g
  | there : v ≠ w → ctx_binds_k_after v vk t g h →
      ctx_binds_k_after v vk t (ctx_push g w wk u) h

def ctx_k (g : ctx) (v : Var) (k : varkind) := ∃ t h, ctx_binds_k_after v k t g h

def ctx_seal_rec (n : Nat) (x : Var) : ctx → ctx
  | ctx_empty => ctx_empty
  | ctx_stop g => ctx_stop (ctx_seal_rec n x g)
  | ctx_hide g => ctx_hide (ctx_seal_rec n x g)
  | ctx_push g y vk t => ctx_push (ctx_seal_rec n x g) y vk (seal_rec_typ n x t)

inductive ctx_vis : ctx → Var → Prop where
  | here : ctx_vis (ctx_push g v vk t) v
  | there : v ≠ w → ctx_vis g v → ctx_vis (ctx_push g w vk t) v

inductive objctx where
  | objctx_empty
  | objctx_lit : Var → typ → objctx
  | objctx_heap : Var → typ → objctx
def ctx_obj (g : ctx) : objctx → ctx
  | .objctx_empty => g
  | .objctx_lit x t => ctx_push g x v_self (open_rec_typ 0 x t)
  | .objctx_heap _ _ => g

inductive item where
  | item_obj : defs → item
  | item_fun : trm → item
inductive frame where
  | frame_let : trm → frame
inductive stack where
  | stack_nil
  | stack_cons : frame → stack → stack
open item frame stack
abbrev heap := List (Var × item)
abbrev renv := List (Var × Var)

structure VarSet where
  mem : Var → Prop
  finite : ∃ xs : List Var, ∀ x, mem x ↔ x ∈ xs

def listed (xs : List Var) : VarSet := ⟨fun x => x ∈ xs, xs, fun _ => Iff.rfl⟩
def withVars (s : VarSet) (xs : List Var) : VarSet :=
  ⟨fun x => x ∈ xs ∨ s.mem x, by
    obtain ⟨l,h⟩ := s.finite
    exact ⟨xs ++ l, fun x => (or_congr Iff.rfl (h x)).trans List.mem_append.symm⟩⟩

structure config where
  term : trm
  frames : stack
  store : heap
  refs : renv
  live : VarSet

def fv_stack : stack → List Var
  | stack_nil => []
  | stack_cons (frame_let t) s => fv_trm t ++ fv_stack s
def fv_item : item → List Var
  | item_obj ds => fv_defs ds
  | item_fun t => fv_trm t
def fv_config (c : config) : VarSet :=
  withVars c.live (fv_trm c.term ++ fv_stack c.frames ++ c.store.map Prod.fst ++
    c.store.flatMap (fun p => fv_item p.2) ++ c.refs.map Prod.fst ++ c.refs.map Prod.snd)
def freshIn (xs : List Var) (c : config) : Prop :=
  xs.Nodup ∧ ∀ x ∈ xs, ¬ (fv_config c).mem x

def getVar (x : Var) : List (Var × α) → Option α
  | [] => none
  | (y,v)::e => if x = y then some v else getVar x e
def binds (x : Var) (v : α) (e : List (Var × α)) := getVar x e = some v
def memberLabel : memberDef → label
  | def_typ l _ => label_typ l
  | def_fld l _ => label_fld l
  | def_met l _ => label_met l
def get_def (l : label) : defs → Option memberDef
  | defs_nil => none
  | defs_cons ds d => if memberLabel d = l then some d else get_def l ds
def defs_has (ds : defs) (d : memberDef) := get_def (memberLabel d) ds = some d
def defs_hasnt (ds : defs) (l : label) := get_def l ds = none
def deref_avar : renv → avar → avar
  | [], a => a
  | (x,y)::e, avar_f z => deref_avar e (avar_f (if z = x then y else z))
  | _::e, avar_b i => deref_avar e (avar_b i)
def deref_def (e : renv) : memberDef → memberDef
  | def_fld l x => def_fld l (deref_avar e x)
  | def_met l t => def_met l t
  | def_typ l t => def_typ l t
def deref_defs (e : renv) : defs → defs
  | defs_nil => defs_nil
  | defs_cons ds d => defs_cons (deref_defs e ds) (deref_def e d)
inductive defs_update : defs → fld_label → Var → defs → Prop where
  | update : defs_update (defs_cons ds (def_fld a t)) a x (defs_cons ds (def_fld a (avar_f x)))
  | push : defs_update ds a x ds' → memberLabel d ≠ label_fld a →
      defs_update (defs_cons ds d) a x (defs_cons ds' d)
def heap_update (s : heap) (x : Var) (a : fld_label) (y : Var) (s' : heap) :=
  (s.map Prod.fst).Nodup ∧ (s'.map Prod.fst).Nodup ∧
  (∀ z, z ∈ s.map Prod.fst ↔ z ∈ s'.map Prod.fst) ∧
  (∀ z v, z ≠ x → binds z v s → binds z v s') ∧
  ∃ ds ds', binds x (item_obj ds) s ∧ defs_update ds a y ds' ∧ binds x (item_obj ds') s'

inductive red : config → config → Prop where
  | red_read : freshIn [wVal] ⟨trm_read (avar_f wObj) m, fs, store0, e, Lv⟩ →
      binds wObj yObj e →
      binds yObj (item_obj ds) store0 →
      defs_has ds (def_fld m (avar_f yVal)) →
      red ⟨trm_read (avar_f wObj) m, fs, store0, e, Lv⟩ ⟨trm_var (avar_f wVal), fs, store0, ((wVal, yVal)::e), fv_config ⟨trm_read (avar_f wObj) m, fs, store0, e, Lv⟩⟩
  | red_write : heap_update store0 yObj m yArg store0' →
      binds wObj yObj e →
      binds wArg yArg e →
      red ⟨trm_write (avar_f wObj) m (avar_f wArg), fs, store0, e, Lv⟩ ⟨trm_var (avar_f wArg), fs, store0', e, fv_config ⟨trm_write (avar_f wObj) m (avar_f wArg), fs, store0, e, Lv⟩⟩
  | red_call : binds yObj (item_obj ds) store0 →
      defs_has ds (def_met m t) →
      binds wObj yObj e →
      red ⟨trm_call (avar_f wObj) m (avar_f wArg), fs, store0, e, Lv⟩ ⟨(open_rec_trm 0 wArg (open_rec_trm 1 wObj t)), fs, store0, e, fv_config ⟨trm_call (avar_f wObj) m (avar_f wArg), fs, store0, e, Lv⟩⟩
  | red_apply : binds yFun (item_fun t) store0 →
      binds wFun yFun e →
      red ⟨trm_apply (avar_f wFun) (avar_f wArg), fs, store0, e, Lv⟩ ⟨open_rec_trm 0 wArg t, fs, store0, e, fv_config ⟨trm_apply (avar_f wFun) (avar_f wArg), fs, store0, e, Lv⟩⟩
  | red_let_fun : freshIn [y, w] ⟨trm_lit (lit_fun T t1) t2, fs, store0, e, Lv⟩ →
      y ≠ w →
      red ⟨trm_lit (lit_fun T t1) t2, fs, store0, e, Lv⟩ ⟨open_rec_trm 0 w t2, fs, ((y, (item_fun t1))::store0), ((w, y)::e), fv_config ⟨trm_lit (lit_fun T t1) t2, fs, store0, e, Lv⟩⟩
  | red_let_obj : freshIn [y, w] ⟨trm_lit (lit_obj T ds) t, fs, store0, e, Lv⟩ →
      w ≠ y →
      red ⟨trm_lit (lit_obj T ds) t, fs, store0, e, Lv⟩ ⟨open_rec_trm 0 w t, fs, ((y, (item_obj (deref_defs (((w, y)::e)) (open_rec_defs 0 w ds))))::store0), ((w, y)::e), fv_config ⟨trm_lit (lit_obj T ds) t, fs, store0, e, Lv⟩⟩
  | red_let_var : red ⟨trm_var (avar_f x), (stack_cons (frame_let t) fs), store0, e, Lv⟩ ⟨open_rec_trm 0 x t, fs, store0, e, fv_config ⟨trm_var (avar_f x), (stack_cons (frame_let t) fs), store0, e, Lv⟩⟩
  | red_let_push : red ⟨trm_let s t, fs, store0, e, Lv⟩ ⟨s, (stack_cons (frame_let t) fs), store0, e, fv_config ⟨trm_let s t, fs, store0, e, Lv⟩⟩

inductive red_closure : config → Nat → config → Prop where
  | refl : red_closure c 0 c
  | trans : red_closure a n b → red b c → red_closure a (n+1) c
end RoDOT
