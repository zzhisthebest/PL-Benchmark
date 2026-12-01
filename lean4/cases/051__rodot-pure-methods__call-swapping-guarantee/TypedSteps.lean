import ConfigTyping

namespace RoDOT
open ctx objctx typ trm lit avar item frame stack dec defs memberDef varkind typ_refcap_label typ_label
abbrev objRef (r s : typ) := typ_and (typ_bnd r) s
abbrev adaptCap (w : Var) (t : typ) :=
  typ_mut_marker (typ_or t (typ_sel (avar_f w) (typ_label_refcap typ_refcap_mutability) (avar_b 0)))
def readRef (md : mode) (g : ctx) (e : renv) (fs : stack) (t₀ t₂ r₁ r₂ : typ) (w : Var) (t₃ : typ) :=
  match mode_viewpoint_adaptation' md with
  | .mode_viewpoint_adaptation_same => t₂ = objRef r₁ r₂
  | .mode_viewpoint_adapt_mutability => ∃ strip cap,
      ty_incap md g objctx_empty e t₃ strip ∧ ty_capbnd md typ_refcap_mutability g objctx_empty e t₃ cap ∧
      ty_stack md g e (typ_and strip (adaptCap w cap)) fs t₀ ∧ t₂ = objRef r₁ (typ_and strip (adaptCap w cap))
def locObj (md : mode) (r : typ) :=
  match mode_refcaps' md with
  | .mode_refcaps_none => objRef r typ_top
  | .mode_refcaps_mutability => objRef r (typ_mut_marker typ_bot)
abbrev bindItem (g : ctx) (w y : Var) (t : typ) := ctx_push (ctx_push g y v_loc t) w v_ref t
abbrev contained (t : typ) (c : config) := ∀ v ∈ fv_typ t, (fv_config c).mem v

inductive typed_red (md : mode) : ctx → config → typ → ctx → config → Prop where
  | readObj : inert md g → freshIn [w₂] ⟨t,fs,h,e,lv⟩ →
      (w₂ ∉ ctx_fv g ∧ w₂ ∉ fv_typ t₂) → t = trm_read (avar_f w₁) a →
      ty_config md g ⟨t,fs,h,e,lv⟩ u → ty_var md g objctx_empty e w₁ (typ_rcd (dec_fld a t₄ t₃)) →
      binds w₁ y₁ e → ctx_binds_k_after y₂ v_loc (objRef r₁ r₂) g g' →
      binds y₁ (item_obj ds) h → defs_has ds (def_fld a (avar_f y₂)) →
      readRef md g e fs u t₂ r₁ r₂ w₁ t₃ → contained t₂ ⟨t,fs,h,e,lv⟩ → Closed open_rec_typ t₂ →
      typed_red md g ⟨t,fs,h,e,lv⟩ u (ctx_push g w₂ v_ref t₂)
        ⟨trm_var (avar_f w₂),fs,h,(w₂,y₂)::e,fv_config ⟨t,fs,h,e,lv⟩⟩
  | readFn : mode_has_fun md → inert md g → freshIn [w₂] ⟨t,fs,h,e,lv⟩ →
      t = trm_read (avar_f w₁) a → ty_config md g ⟨t,fs,h,e,lv⟩ u →
      ty_var md g objctx_empty e w₁ (typ_rcd (dec_fld a t₄ t₃)) →
      binds w₁ y₁ e → ctx_binds_k_after y₂ v_loc (typ_fun b c) g g' →
      binds y₁ (item_obj ds) h → defs_has ds (def_fld a (avar_f y₂)) →
      typed_red md g ⟨t,fs,h,e,lv⟩ u (ctx_push g w₂ v_ref (typ_fun b c))
        ⟨trm_var (avar_f w₂),fs,h,(w₂,y₂)::e,fv_config ⟨t,fs,h,e,lv⟩⟩
  | write : inert md g → t = trm_write (avar_f w) a (avar_f v) →
      ty_config md g ⟨t,fs,h,e,lv⟩ u → binds w y e → binds v z e → heap_update h y a z h' →
      typed_red md g ⟨t,fs,h,e,lv⟩ u g ⟨trm_var (avar_f v),fs,h',e,fv_config ⟨t,fs,h,e,lv⟩⟩
  | call (_r _z : Var) : inert md g → t = trm_call (avar_f w) m (avar_f v) →
      ty_config md g ⟨t,fs,h,e,lv⟩ u → binds w y e → binds y (item_obj ds) h → defs_has ds (def_met m body) →
      typed_red md g ⟨t,fs,h,e,lv⟩ u g ⟨openMetTrm v w body,fs,h,e,fv_config ⟨t,fs,h,e,lv⟩⟩
  | applyFn : mode_has_fun md → inert md g → t = trm_apply (avar_f x) (avar_f z) →
      ty_config md g ⟨t,fs,h,e,lv⟩ u → binds x y e → binds y (item_fun body) h →
      typed_red md g ⟨t,fs,h,e,lv⟩ u g ⟨openTrm z body,fs,h,e,fv_config ⟨t,fs,h,e,lv⟩⟩
  | letObj : inert md g → freshIn [y,w] ⟨t,fs,h,e,lv⟩ →
      y ∉ ctx_fv g ++ fv_typ r → w ∉ ctx_fv g ++ fv_typ r → t = trm_lit (lit_obj r ds) body →
      ty_config md g ⟨t,fs,h,e,lv⟩ u →
      typed_red md g ⟨t,fs,h,e,lv⟩ u (bindItem g w y (locObj md r))
        ⟨openTrm w body,fs,(y,item_obj (deref_defs ((w,y)::e) (openDefs w ds)))::h,(w,y)::e,fv_config ⟨t,fs,h,e,lv⟩⟩
  | letFn : mode_has_fun md → inert md g → freshIn [y,w] ⟨t,fs,h,e,lv⟩ → y ≠ w →
      y ∉ ctx_fv g ++ fv_typ a₁ → w ∉ ctx_fv g ++ fv_typ a₁ → t = trm_lit (lit_fun b fn) body →
      ty_lit md g objctx_empty e (lit_fun b fn) a₁ →
      (∀ x, x ∉ (L : List Var) → ty_trm md (ctx_push g x v_let a₁) objctx_empty e (openTrm x body) a) →
      heap_correspond md g e h → ty_stack md g e a fs u → stack_k g fs v_ref → all_tfree_k g t v_ref →
      ty_config md g ⟨t,fs,h,e,lv⟩ u → contained a₁ ⟨t,fs,h,e,lv⟩ → Closed open_rec_typ a₁ →
      typed_red md g ⟨t,fs,h,e,lv⟩ u (bindItem g w y a₁)
        ⟨openTrm w body,fs,(y,item_fun fn)::h,(w,y)::e,fv_config ⟨t,fs,h,e,lv⟩⟩
  | letPush : inert md g → t = trm_let t₁ t₂ → ty_config md g ⟨t,fs,h,e,lv⟩ u →
      typed_red md g ⟨t,fs,h,e,lv⟩ u g ⟨t₁,stack_cons (frame_let t₂) fs,h,e,fv_config ⟨t,fs,h,e,lv⟩⟩
  | letVar : inert md g → ty_config md g ⟨trm_var (avar_f w),fs,h,e,lv⟩ u →
      fs = stack_cons (frame_let body) fs' →
      typed_red md g ⟨trm_var (avar_f w),fs,h,e,lv⟩ u g
        ⟨openTrm w body,fs',h,e,fv_config ⟨trm_var (avar_f w),fs,h,e,lv⟩⟩

inductive typed_red_closure (md : mode) : ctx → config → typ → Nat → ctx → config → Prop where
  | refl : typed_red_closure md g c t 0 g c
  | step : typed_red_closure md g a t n g' b → typed_red md g' b t g'' c →
      typed_red_closure md g a t (n+1) g'' c
end RoDOT
