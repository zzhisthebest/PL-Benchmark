import Typing

namespace RoDOT
open ctx objctx typ dec avar varkind typ_label typ_refcap_label label memberDef defs
open trm lit stack frame item mode_refcap_corr mode_refcaps

mutual
inductive tfree_trm : Var → trm → Prop where
  | tfree_trm_var : tfree_trm v (trm_var (avar_f v))
  | tfree_trm_read : tfree_trm v1 (trm_read (avar_f v1) l)
  | tfree_trm_apply_l : tfree_trm v1 (trm_apply (avar_f v1) a2)
  | tfree_trm_apply_r : tfree_trm v2 (trm_apply a1 (avar_f v2))
  | tfree_trm_let_l : tfree_trm v t1 → tfree_trm v (trm_let t1 t2)
  | tfree_trm_let_r : tfree_trm v t2 → tfree_trm v (trm_let t1 t2)
  | tfree_trm_lit_l : tfree_lit v t1 → tfree_trm v (trm_lit t1 t2)
  | tfree_trm_lit_r : tfree_trm v t2 → tfree_trm v (trm_lit t1 t2)
  | tfree_trm_write_l : tfree_trm v1 (trm_write (avar_f v1) l a2)
  | tfree_trm_write_r : tfree_trm v2 (trm_write a1 l (avar_f v2))
  | tfree_trm_call_l : tfree_trm v1 (trm_call (avar_f v1) l a2)
  | tfree_trm_call_r : tfree_trm v2 (trm_call a1 l (avar_f v2))
inductive tfree_lit : Var → lit → Prop where
  | tfree_lit_fun : tfree_trm v t → tfree_lit v (lit_fun T t)
  | tfree_lit_obj : tfree_defs v t → tfree_lit v (lit_obj T t)
inductive tfree_def : Var → memberDef → Prop where
  | tfree_def_trm : tfree_def v (def_fld l (avar_f v))
  | tfree_def_met : tfree_trm v t → tfree_def v (def_met l t)
inductive tfree_defs : Var → defs → Prop where
  | tfree_defs_cons_l : tfree_defs v ds → tfree_defs v (defs_cons ds d)
  | tfree_defs_cons_r : tfree_def v d → tfree_defs v (defs_cons ds d)
end
inductive tfree_stack : Var → stack → Prop where
  | tfree_stack_cons_l : tfree_trm v t → tfree_stack v (stack_cons (frame_let t) st)
  | tfree_stack_cons_r : tfree_stack v st → tfree_stack v (stack_cons f st)

def all_tfree_k (g : ctx) (t : trm) (k : varkind) := ∀ v, tfree_trm v t → ctx_k g v k
def stack_k (g : ctx) (s : stack) (k : varkind) := ∀ v, tfree_stack v s → ctx_k g v k

inductive record_dec : dec → Prop where
  | typ_eq : record_dec (dec_typ (typ_label_normal a) t t)
  | typ_bot_bound : record_dec (dec_typ (typ_label_normal a) typ_bot t)
  | fld : record_dec (dec_fld a t t)
  | met : record_dec (dec_met m tc tz tr)
def decLabel : dec → label
  | dec_typ l _ _ => label_typ l
  | dec_fld l _ _ => label_fld l
  | dec_met l _ _ _ => label_met l
inductive record_typ : typ → (label → Prop) → Prop where
  | one : record_dec d → l = decLabel d → record_typ (typ_rcd d) (fun a => a = l)
  | cons : record_typ t ls → record_dec d → l = decLabel d → ¬ls l →
      record_typ (typ_and t (typ_rcd d)) (fun a => ls a ∨ a = l)
inductive refcap_dec : dec → Prop where
  | mk : refcap_dec (dec_typ (typ_label_refcap l) typ_bot u)
inductive refcap_typ : typ → (label → Prop) → Prop where
  | top : refcap_typ typ_top (fun _ => False)
  | one : refcap_dec d → l = decLabel d → refcap_typ (typ_rcd d) (fun a => a = l)
  | cons : refcap_typ t ls → refcap_dec d → l = decLabel d → ¬ls l →
      refcap_typ (typ_and t (typ_rcd d)) (fun a => ls a ∨ a = l)
inductive refcap_inert_mutability : typ → varkind → Prop where
  | loc : refcap_inert_mutability (typ_mut_marker typ_bot) v_loc
  | ref : refcap_inert_mutability (typ_mut_marker u) v_ref
def refcap_inert_type (md : mode) (t : typ) (k : varkind) :=
  match mode_refcaps' md with
  | mode_refcaps_none => refcap_typ t (fun _ => False)
  | mode_refcaps_mutability => refcap_inert_mutability t k
inductive inert_vk : varkind → Prop where
  | loc : inert_vk v_loc
  | ref : inert_vk v_ref
inductive inert_typ (md : mode) : typ → varkind → Prop where
  | fn : mode_has_fun md → inert_typ md (typ_fun s t) k
  | obj : (∃ ls, record_typ t ls) → refcap_inert_type md s k → typ_indep_b 0 t →
      inert_typ md (typ_and (typ_bnd t) s) k
inductive inert (md : mode) : ctx → Prop where
  | empty : inert md ctx_empty
  | push : inert md g → inert_vk k → inert_typ md t k →
      x ∉ ctx_dom g → x ∉ ctx_fv g → x ∉ fv_typ t → inert md (ctx_push g x k t)
def typ_refcap_corr (md : mode) (tw ty : typ) :=
  match mode_refcap_corr' md with
  | mode_refcap_corr_same => ty = tw
  | mode_refcap_corr_ref_mutability => ∃ b, tw = typ_mut_marker b ∧ ty = typ_mut_marker typ_bot
inductive typ_corr (md : mode) : typ → typ → Prop where
  | obj : typ_refcap_corr md s u → typ_corr md (typ_and (typ_bnd t) s) (typ_and (typ_bnd t) u)
  | fn : mode_has_fun md → typ_corr md (typ_fun a b) (typ_fun a b)
inductive renv_corr (md : mode) : ctx → renv → Prop where
  | empty : renv_corr md g []
  | ref : ctx_binds_k_after w v_ref tw g1 g2 → ctx_binds_k_after y v_loc ty g2 g3 →
      typ_corr md tw ty → renv_corr md g1 e → renv_corr md g1 ((w,y)::e)
inductive def_varkinds : ctx → memberDef → Prop where
  | fld : ctx_k g x v_loc → def_varkinds g (def_fld l (avar_f x))
  | typ : def_varkinds g (def_typ l t)
  | met : all_tfree_k g t v_ref → def_varkinds g (def_met l t)
inductive defs_varkinds : ctx → defs → Prop where
  | nil : defs_varkinds g defs_nil
  | cons : defs_varkinds g ds → def_varkinds g d → defs_varkinds g (defs_cons ds d)
inductive ty_item_s (md : mode) : ctx → renv → heap → Var → Prop where
  | fn : mode_has_fun md → ctx_binds x (typ_fun a b) g → binds x (item_fun t) s →
      (∀ z, z ∉ (L : List Var) → ty_trm md (ctx_push g z v_par a) objctx_empty e (openTrm z t) (openTyp z b)) →
      all_tfree_k g t v_ref → ty_item_s md g e s x
  | obj : ctx_binds x t g → binds x (item_obj ds) s → t = typ_and (typ_bnd u) a →
      ty_defs md g (objctx_heap x u) e ds (openTyp x u) → defs_varkinds g ds → ty_item_s md g e s x
def ctx_kdom (k : varkind) : ctx → List Var
  | ctx_empty => []
  | ctx_push g x j _ => if k = j then x :: ctx_kdom k g else ctx_kdom k g
  | ctx_hide g | ctx_stop g => ctx_kdom k g
def heap_correspond (md : mode) (g : ctx) (e : renv) (s : heap) :=
  ctx_ok g ∧ ctx_weakens g ∧ (s.map Prod.fst).Nodup ∧ (e.map Prod.fst).Nodup ∧
  (∀ x, x ∈ ctx_kdom v_loc g ↔ x ∈ s.map Prod.fst) ∧
  (∀ x, x ∈ ctx_kdom v_ref g ↔ x ∈ e.map Prod.fst) ∧ renv_corr md g e ∧
  ∀ x ∈ s.map Prod.fst, ty_item_s md g e s x

inductive ty_stack (md : mode) : ctx → renv → typ → stack → typ → Prop where
  | nil : subtyp md g objctx_empty e t u → ty_stack md g e t stack_nil u
  | cons : ty_stack md g e t s u →
      (∀ x, x ∉ (L : List Var) → ty_trm md (ctx_push g x v_let a) objctx_empty e (openTrm x body) t) →
      ty_stack md g e a (stack_cons (frame_let body) s) u

def openStack (n : Nat) (x : Var) : stack → stack
  | stack_nil => stack_nil
  | stack_cons (frame_let t) s => stack_cons (frame_let (open_rec_trm (n+1) x t)) (openStack n x s)
def openItem (n : Nat) (x : Var) : item → item
  | item_obj ds => item_obj (open_rec_defs n x ds)
  | item_fun t => item_fun (open_rec_trm (n+1) x t)
def Closed (op : Nat → Var → α → α) (t : α) := ∀ n x, op n x t = t
inductive heap_closed : heap → Prop where
  | empty : heap_closed []
  | cons : heap_closed s → Closed openItem i → heap_closed ((x,i)::s)
inductive config_closed : config → Prop where
  | mk : Closed open_rec_trm t → Closed openStack s → heap_closed h → config_closed ⟨t,s,h,e,lv⟩
inductive ty_config (md : mode) : ctx → config → typ → Prop where
  | mk : inert md g → heap_correspond md g e h → ty_stack md g e t s u →
      stack_k g s v_ref → ty_trm md g objctx_empty e body t → all_tfree_k g body v_ref →
      (((∀ x ∈ ctx_dom g, (fv_config ⟨body,s,h,e,lv⟩).mem x) ∧
        (∀ x ∈ ctx_fv g, (fv_config ⟨body,s,h,e,lv⟩).mem x)) ∧
        (∀ x ∈ fv_typ u, (fv_config ⟨body,s,h,e,lv⟩).mem x)) →
      (∃ x, lv.mem x) → (∀ x, ctx_seal_rec 0 x g = g) →
      config_closed ⟨body,s,h,e,lv⟩ → Closed open_rec_typ u → ty_config md g ⟨body,s,h,e,lv⟩ u

end RoDOT
