import Swap

namespace RoDOT
open ctx objctx varkind typ trm dec lit memberDef defs avar frame stack item
abbrev LitTrf := Trf (ctx × renv) typ lit
abbrev DefTrf := Trf (ctx × objctx × renv) dec memberDef
abbrev DefsTrf := Trf (ctx × objctx × renv) typ defs
abbrev ConfigTrf := Trf ctx typ config

def ty_config_accessories (md : mode) (g : ctx) (e : renv) (fs : stack) (s : heap) (t : trm) (u : typ) (lv : VarSet) :=
  let c : config := ⟨t,fs,s,e,lv⟩
  inert md g ∧ stack_k g fs v_ref ∧ all_tfree_k g t v_ref ∧
  (((∀ x ∈ ctx_dom g, (fv_config c).mem x) ∧ (∀ x ∈ ctx_fv g, (fv_config c).mem x)) ∧
    ∀ x ∈ fv_typ u, (fv_config c).mem x) ∧
  (∃ x, lv.mem x) ∧ (∀ x, ctx_seal_rec 0 x g = g) ∧ config_closed c ∧ Closed open_rec_typ u

def heap_correspond_accessories (md : mode) (g : ctx) (e : renv) (s : heap) :=
  ctx_ok g ∧ ctx_weakens g ∧ (s.map Prod.fst).Nodup ∧ (e.map Prod.fst).Nodup ∧
  (∀ x, x ∈ ctx_kdom v_loc g ↔ x ∈ s.map Prod.fst) ∧
  (∀ x, x ∈ ctx_kdom v_ref g ↔ x ∈ e.map Prod.fst) ∧ renv_corr md g e

mutual

inductive LiftTrm (md : mode) (TL : TermTrf) : TermTrf where
  | trf_local_idtyp_trm_local : TL ⟨(G,e), T, ta⟩ ⟨(G,e), T, tb⟩ →
      subtyp md (G) (objctx_empty) e (T) (S) →
      LiftTrm md TL ⟨(G,e), S, ta⟩ ⟨(G,e), S, tb⟩
  | trf_local_idtyp_trm_letl : LiftTrm md TL ⟨(G,e), Tl, tla⟩ ⟨(G,e), Tl, tlb⟩ →
      (∀ x, x ∉ (L : List Var) →
      ty_trm md ((ctx_push G x v_let Tl)) (objctx_empty) e ((openTrm x tr)) (T)) →
      subtyp md (G) (objctx_empty) e (T) (S) →
      LiftTrm md TL ⟨(G,e), S, (trm_let tla tr)⟩ ⟨(G,e), S, (trm_let tlb tr)⟩
  | trf_local_idtyp_trm_letr : (∀ x, x ∉ (L : List Var) →
      LiftTrm md TL ⟨(ctx_push G x v_let Tl,e), T, (openTrm x tra)⟩ ⟨(ctx_push G x v_let Tl,e), T, (openTrm x trb)⟩) →
      ty_trm md (G) (objctx_empty) e (tl) (Tl) →
      subtyp md (G) (objctx_empty) e (T) (S) →
      LiftTrm md TL ⟨(G,e), S, (trm_let tl tra)⟩ ⟨(G,e), S, (trm_let tl trb)⟩
  | trf_local_idtyp_trm_litl : LiftLit md TL ⟨(G,e), Tl, tla⟩ ⟨(G,e), Tl, tlb⟩ →
      (∀ x, x ∉ (L : List Var) →
      ty_trm md ((ctx_push G x v_let Tl)) (objctx_empty) e ((openTrm x tr)) (T)) →
      subtyp md (G) (objctx_empty) e (T) (S) →
      LiftTrm md TL ⟨(G,e), S, (trm_lit tla tr)⟩ ⟨(G,e), S, (trm_lit tlb tr)⟩
  | trf_local_idtyp_trm_litr : (∀ x, x ∉ (L : List Var) →
      LiftTrm md TL ⟨(ctx_push G x v_let Tl,e), T, (openTrm x tra)⟩ ⟨(ctx_push G x v_let Tl,e), T, (openTrm x trb)⟩) →
      ty_lit md (G) (objctx_empty) e (tl) (Tl) →
      subtyp md (G) (objctx_empty) e (T) (S) →
      LiftTrm md TL ⟨(G,e), S, (trm_lit tl tra)⟩ ⟨(G,e), S, (trm_lit tl trb)⟩

inductive LiftLit (md : mode) (TL : TermTrf) : LitTrf where
  | trf_local_idtyp_lit_fun : mode_has_fun md →
      (∀ x, x ∉ (L : List Var) →
      LiftTrm md TL ⟨(ctx_push G x v_par T,e), (openTyp x U), (openTrm x ta)⟩ ⟨(ctx_push G x v_par T,e), (openTyp x U), (openTrm x tb)⟩) →
      LiftLit md TL ⟨(G,e), (typ_fun T U), (lit_fun T ta)⟩ ⟨(G,e), (typ_fun T U), (lit_fun T tb)⟩
  | trf_local_idtyp_lit_obj : (∀ x, x ∉ (L : List Var) →
      LiftDefs md TL ⟨(G,(objctx_lit x T),e), (openTyp x T), (openDefs x dsa)⟩ ⟨(G,(objctx_lit x T),e), (openTyp x T), (openDefs x dsb)⟩) →
      typ_indep_b 0 T →
      LiftLit md TL ⟨(G,e), (typ_objlit md T), (lit_obj T dsa)⟩ ⟨(G,e), (typ_objlit md T), (lit_obj T dsb)⟩

inductive LiftDef (md : mode) (TL : TermTrf) : DefTrf where
  | trf_local_idtyp_def_met : (∀ xz, xz ∉ (L : List Var) →
      ∀ xc, xc ≠ xz →
      xc ∉ (L : List Var) →
      LiftTrm md TL ⟨((ctx_obj_met md G Go xz TZ xc TC),e), (openMetTyp xz xc T), (openMetTrm xz xc ta)⟩ ⟨((ctx_obj_met md G Go xz TZ xc TC),e), (openMetTyp xz xc T), (openMetTrm xz xc tb)⟩) →
      LiftDef md TL ⟨(G , Go,e), (dec_met m TC TZ T), (def_met m ta)⟩ ⟨(G , Go,e), (dec_met m TC TZ T), (def_met m tb)⟩

inductive LiftDefs (md : mode) (TL : TermTrf) : DefsTrf where
  | trf_local_idtyp_defs_one : LiftDef md TL ⟨(G , Go,e), D, dsla⟩ ⟨(G , Go,e), D, dslb⟩ →
      LiftDefs md TL ⟨(G , Go,e), typ_rcd D, (defs_cons defs_nil dsla)⟩ ⟨(G , Go,e), typ_rcd D, (defs_cons defs_nil dslb)⟩
  | trf_local_idtyp_defs_consl : LiftDefs md TL ⟨(G , Go,e), T, dsla⟩ ⟨(G , Go,e), T, dslb⟩ →
      ty_def md (G) (Go) e (dsr) (D) →
      defs_hasnt dsla (memberLabel dsr) →
      defs_hasnt dslb (memberLabel dsr) →
      LiftDefs md TL ⟨(G , Go,e), (typ_and T (typ_rcd D)), (defs_cons dsla dsr)⟩ ⟨(G , Go,e), (typ_and T (typ_rcd D)), (defs_cons dslb dsr)⟩
  | trf_local_idtyp_defs_consr : LiftDef md TL ⟨(G,Go,e), D, dsra⟩ ⟨(G,Go,e), D, dsrb⟩ →
      ty_defs md (G) (Go) e (dsl) (T) →
      defs_hasnt dsl (memberLabel dsra) →
      defs_hasnt dsl (memberLabel dsrb) →
      LiftDefs md TL ⟨(G , Go,e), (typ_and T (typ_rcd D)), (defs_cons dsl dsra)⟩ ⟨(G , Go,e), (typ_and T (typ_rcd D)), (defs_cons dsl dsrb)⟩
end

inductive Focus (md : mode) (TL : TermTrf) : ConfigTrf where
  | trf_focus_idtyp_conf_focus : ty_config_accessories md G e fs S ta T Lva →
      ty_config_accessories md G e fs S tb T Lvb →
      heap_correspond md G e S →
      ty_stack md G e Ts fs T →
      TL ⟨(G,e), Tt, ta⟩ ⟨(G,e), Tt, tb⟩ →
      subtyp md (G) (objctx_empty) e (Tt) (Ts) →
      Focus md TL ⟨G, T, ⟨ta, fs, S, e, Lva⟩⟩ ⟨G, T, ⟨tb, fs, S, e, Lvb⟩⟩

inductive LiftStack (md : mode) (TL : TermTrf) : Trf (ctx × renv) (typ × typ) stack where
  | trf_lift_idtyp_stack_e : (∀ x, x ∉ (L : List Var) →
      LiftTrm md TL ⟨(ctx_push Ga x v_let T1a,ea), T2a, (openTrm x ta)⟩ ⟨(ctx_push Ga x v_let T1a,ea), T2a, (openTrm x tb)⟩) →
      ty_stack md Ga ea T2a fs T3a →
      LiftStack md TL ⟨(Ga,ea), (T1a, T3a), (stack_cons (frame_let ta) fs)⟩ ⟨(Ga,ea), (T1a, T3a), (stack_cons (frame_let tb) fs)⟩
  | trf_lift_idtyp_stack_n : LiftStack md TL ⟨(Ga,ea), (T2a,T3a), fsa⟩ ⟨(Ga,ea), (T2a,T3a), fsb⟩ →
      (∀ x, x ∉ (L : List Var) →
      ty_trm md (ctx_push Ga x v_let T1a) (objctx_empty) ea (openTrm x t) (T2a)) →
      LiftStack md TL ⟨(Ga,ea), (T1a,T3a), (stack_cons (frame_let t) fsa)⟩ ⟨(Ga,ea), (T1a,T3a), (stack_cons (frame_let t) fsb)⟩

inductive LiftItem (md : mode) (TL : TermTrf) : Trf (ctx × renv) Var item where
  | trf_lift_idtyp_item_fun : mode_has_fun' md = true →
      ctx_binds y (typ_fun S T) G →
      (∀ x, x ∉ (L : List Var) →
      LiftTrm md TL ⟨((ctx_push G x v_par S),e), (openTyp x T), (openTrm x ta)⟩ ⟨((ctx_push G x v_par S),e), (openTyp x T), (openTrm x tb)⟩) →
      all_tfree_k G ta v_ref →
      all_tfree_k G tb v_ref →
      LiftItem md TL ⟨(G,e), y, (item_fun ta)⟩ ⟨(G,e), y, (item_fun tb)⟩
  | trf_lift_idtyp_item_obj : ctx_binds y (typ_and (typ_bnd U) S) G →
      LiftDefs md TL ⟨(G,(objctx_heap y U),e), (openTyp y U), dsa⟩ ⟨(G,(objctx_heap y U),e), (openTyp y U), dsb⟩ →
      defs_varkinds G dsa →
      defs_varkinds G dsb →
      LiftItem md TL ⟨(G,e), y, (item_obj dsa)⟩ ⟨(G,e), y, (item_obj dsb)⟩

inductive LiftHeap (md : mode) (TL : TermTrf) : Trf renv ctx heap where
  | trf_lift_idtyp_heap_e : (∀ y, y ∈ (S : heap).map Prod.fst →
      ty_item_s md G e S y) →
      LiftItem md TL ⟨(G,e), x, ita⟩ ⟨(G,e), x, itb⟩ →
      LiftHeap md TL ⟨e, G, ((x,ita)::S)⟩ ⟨e, G, ((x,itb)::S)⟩
  | trf_lift_idtyp_heap_n : LiftHeap md TL ⟨e, G, Sa⟩ ⟨e, G, Sb⟩ →
      ty_item_s md G e [(x,it)] x →
      LiftHeap md TL ⟨e, G, ((x,it)::Sa)⟩ ⟨e, G, ((x,it)::Sb)⟩

inductive LiftConfig (md : mode) (TL : TermTrf) : ConfigTrf where
  | trf_lift_idtyp_conf_focus : Focus md (LiftTrm md TL) ⟨G, T, Ca⟩ ⟨G, T, Cb⟩ →
      LiftConfig md TL ⟨G, T, Ca⟩ ⟨G, T, Cb⟩
  | trf_lift_idtyp_conf_heap : ty_config_accessories md G e fs Sa t T Lva →
      ty_config_accessories md G e fs Sb t T Lvb →
      heap_correspond_accessories md G e Sa →
      heap_correspond_accessories md G e Sb →
      LiftHeap md TL ⟨e, G, Sa⟩ ⟨e, G, Sb⟩ →
      ty_stack md G e Tt fs T →
      ty_trm md (G) (objctx_empty) e (t) (Tt) →
      LiftConfig md TL ⟨G, T, ⟨t, fs, Sa, e, Lva⟩⟩ ⟨G, T, ⟨t, fs, Sb, e, Lvb⟩⟩
  | trf_lift_idtyp_conf_stack : ty_config_accessories md G e fsa S t T Lva →
      ty_config_accessories md G e fsb S t T Lvb →
      heap_correspond md G e S →
      LiftStack md TL ⟨(G,e), (Tt,T), fsa⟩ ⟨(G,e), (Tt,T), fsb⟩ →
      ty_trm md (G) (objctx_empty) e (t) (Tt) →
      LiftConfig md TL ⟨G, T, ⟨t, fsa, S, e, Lva⟩⟩ ⟨G, T, ⟨t, fsb, S, e, Lvb⟩⟩

end RoDOT
