import Syntax

namespace RoDOT
open typ dec typ_label typ_refcap_label label trm lit memberDef defs avar varkind
open mode_incap mode_viewpoint_adaptation mode_objlit_refcaps mode_visibility ctx objctx

abbrev openTyp := open_rec_typ 0
abbrev openTrm := open_rec_trm 0
abbrev openDefs := open_rec_defs 0
def openMetTyp (z c : Var) (t : typ) := openTyp z (open_rec_typ 1 c t)
def openMetTrm (z c : Var) (t : trm) := openTrm z (open_rec_trm 1 c t)
def typ_cap_marker (c : typ_refcap_label) (t : typ) := typ_rcd (dec_typ (typ_label_refcap c) typ_bot t)
abbrev typ_mut_marker := typ_cap_marker typ_refcap_mutability
def ctx_met (g : ctx) (z : Var) (tz : typ) (c : Var) (tc : typ) :=
  ctx_push (ctx_push g z v_par tz) c v_recv (openTyp z tc)
def ctx_obj_met (md : mode) (g : ctx) (o : objctx) (z : Var) (tz : typ) (c : Var) (tc : typ) :=
  let hide := fun g => match mode_visibility' md with
    | mode_visibility_all => g
    | mode_visibility_hide_method => ctx_hide g
  let refined := fun g x t =>
    ctx_push (ctx_push (hide g) z v_par tz) c v_recv
      (typ_and (openTyp z tc) (typ_and (openTyp x t) (openTyp c t)))
  match o with
  | objctx_empty => ctx_met (hide g) z tz c tc
  | objctx_lit x t => refined (ctx_push g x v_self (openTyp x t)) x t
  | objctx_heap x t => refined g x t

inductive typ_nulary : typ → Prop where
  | top : typ_nulary typ_top
  | bot : typ_nulary typ_bot
  | nocap : typ_nulary typ_nocap
inductive typ_andor : (typ → typ → typ) → Prop where
  | and : typ_andor typ_and
  | or : typ_andor typ_or

inductive tyq_var : renv → Var → Var → Prop where
  | tyq_var_refl : tyq_var e v v
  | tyq_var_binds : binds v1 v2 e  →  tyq_var e v1 v2
  | tyq_var_sym : tyq_var e v1 v2  →  tyq_var e v2 v1
  | tyq_var_trans : tyq_var e v1 v2  →  tyq_var e v2 v3  →  tyq_var e v1 v3

inductive tyq_typ : renv → typ → typ → Prop where
  | tyq_typ_nulary : typ_nulary T  →  tyq_typ e T T
  | tyq_typ_andor : typ_andor T  →  tyq_typ e t11 t21  →  tyq_typ e t12 t22  →  tyq_typ e (T t11 t12) (T t21 t22)
  | tyq_typ_fun : tyq_typ e t11 t21  →  (∀ x, tyq_typ e (openTyp x t12) (openTyp x t22))  →  tyq_typ e (typ_fun t11 t12) (typ_fun t21 t22)
  | tyq_typ_fld : tyq_typ e t11 t21  →  tyq_typ e t12 t22  →  tyq_typ e (typ_rcd (dec_fld a t11 t12)) (typ_rcd (dec_fld a t21 t22))
  | tyq_typ_typ : (∀ x, tyq_typ e (openTyp x t11) (openTyp x t21))  →  (∀ x, tyq_typ e (openTyp x t12) (openTyp x t22))  →  tyq_typ e (typ_rcd (dec_typ B t11 t12)) (typ_rcd (dec_typ B t21 t22))
  | tyq_typ_sel_normal : tyq_var e v1 v2  →  tyq_typ e (typ_sel (avar_f v1) (typ_label_normal l) v3) (typ_sel (avar_f v2) (typ_label_normal l) v3)
  | tyq_typ_sel : tyq_typ e (typ_sel v1 l v2) (typ_sel v1 l v2)
  | tyq_typ_bnd : (∀ x, tyq_typ e (openTyp x t1) (openTyp x t2))  →  tyq_typ e (typ_bnd t1) (typ_bnd t2)
  | tyq_typ_met : (∀ x, tyq_typ e (openTyp x t11) (openTyp x t21))  →  tyq_typ e t12 t22  →  (∀ x y, tyq_typ e (openMetTyp x y t13) (openMetTyp x y t23))  →  tyq_typ e (typ_rcd (dec_met m t11 t12 t13)) (typ_rcd (dec_met m t21 t22 t23))

inductive typ_indep : avar → typ → Prop where
  | typ_indep_nulary : typ_nulary T  →  typ_indep v T
  | typ_indep_and : typ_indep v t1 →  typ_indep v t2 →  typ_indep v (typ_and t1 t2)
  | typ_indep_or : typ_indep v t1 →  typ_indep v t2 →  typ_indep v (typ_or t1 t2)
  | typ_indep_fld : typ_indep v t1 →  typ_indep v t2 →  typ_indep v (typ_rcd (dec_fld a t1 t2))
  | typ_indep_typ_f : typ_indep (avar_f v) t1 →  typ_indep (avar_f v) t2 →  typ_indep (avar_f v) (typ_rcd (dec_typ a t1 t2))
  | typ_indep_typ_b : typ_indep (avar_b (Nat.succ n)) t1 →  typ_indep (avar_b (Nat.succ n)) t2 →  typ_indep (avar_b n) (typ_rcd (dec_typ a t1 t2))
  | typ_indep_fun_f : typ_indep (avar_f v) t1  →  typ_indep (avar_f v) t2  →  typ_indep (avar_f v) (typ_fun t1 t2)
  | typ_indep_fun_b : typ_indep (avar_b n) t1  →  typ_indep (avar_b (Nat.succ n)) t2  →  typ_indep (avar_b n) (typ_fun t1 t2)
  | typ_indep_sel : v ≠ v1  →  v ≠ v2  →  typ_indep v (typ_sel v1 l v2)
  | typ_indep_sel_normal : v ≠ v2  →  typ_indep v (typ_sel v1 (typ_label_normal l) v2)
  | typ_indep_bnd_f : typ_indep (avar_f v) t  →  typ_indep (avar_f v) (typ_bnd t)
  | typ_indep_bnd_b : typ_indep (avar_b (Nat.succ n)) t  →  typ_indep (avar_b n) (typ_bnd t)
  | typ_indep_met_f : typ_indep (avar_f v) t1  →  typ_indep (avar_f v) t2  →  typ_indep (avar_f v) t3  →  typ_indep (avar_f v) (typ_rcd (dec_met l t1 t2 t3))
  | typ_indep_met_b : typ_indep (avar_b (Nat.succ n)) t1  →  typ_indep (avar_b n) t2  →  typ_indep (avar_b (Nat.succ (Nat.succ n))) t3  →  typ_indep (avar_b n) (typ_rcd (dec_met l t1 t2 t3))

abbrev typ_indep_b (n : Nat) := typ_indep (avar_b n)

mutual
inductive ty_var (md : mode) : ctx → objctx → renv → Var → typ → Prop where
  | ty_var_var : ctx_binds x T G → ty_var md (G) (objctx_empty) e (x) (T)
  | ty_rec_intro : ty_var md (G) (objctx_empty) e (x) (openTyp x T) → typ_indep_b 0 T → ((mode_has_incap md) → (ty_incap md (G) (objctx_empty) e ((openTyp x T)) ((openTyp x T)))) → ty_var md (G) (objctx_empty) e (x) (typ_bnd T)
  | ty_rec_elim : ty_var md (G) (objctx_empty) e (x) (typ_bnd T) → typ_indep_b 0 T → ty_var md (G) (objctx_empty) e (x) (openTyp x T)
  | ty_var_and : ty_var md (G) (objctx_empty) e (x) (T) → ty_var md (G) (objctx_empty) e (x) (U) → ty_var md (G) (objctx_empty) e (x) (typ_and T U)
  | ty_var_sub : ty_var md (G) (objctx_empty) e (x) (T) → subtyp md (G) (objctx_empty) e (T) (U) → ty_var md (G) (objctx_empty) e (x) (U)
  | ty_var_mut_top : mode_has_mutability md → ty_var md (G) (objctx_empty) e (x) (T) → ty_var md (G) (objctx_empty) e (x) ((typ_mut_marker typ_top))

inductive subtyp (md : mode) : ctx → objctx → renv → typ → typ → Prop where
  | subtyp_top : subtyp md (G) (objctx_empty) e (T) (typ_top)
  | subtyp_bot : subtyp md (G) (objctx_empty) e (typ_bot) (T)
  | subtyp_refl : subtyp md (G) (objctx_empty) e (T) (T)
  | subtyp_trans : subtyp md (G) (objctx_empty) e (S) (T) → subtyp md (G) (objctx_empty) e (T) (U) → subtyp md (G) (objctx_empty) e (S) (U)
  | subtyp_and11 : subtyp md (G) (objctx_empty) e (typ_and T U) (T)
  | subtyp_and12 : subtyp md (G) (objctx_empty) e (typ_and T U) (U)
  | subtyp_and2 : subtyp md (G) (objctx_empty) e (S) (T) → subtyp md (G) (objctx_empty) e (S) (U) → subtyp md (G) (objctx_empty) e (S) (typ_and T U)
  | subtyp_or11 : subtyp md (G) (objctx_empty) e (T) (typ_or T U)
  | subtyp_or12 : subtyp md (G) (objctx_empty) e (U) (typ_or T U)
  | subtyp_or2 : subtyp md (G) (objctx_empty) e (S) (T) → subtyp md (G) (objctx_empty) e (U) (T) → subtyp md (G) (objctx_empty) e (typ_or S U) (T)
  | subtyp_fld : subtyp md (G) (objctx_empty) e (T1) (T2) → subtyp md (G) (objctx_empty) e (U1) (U2) → subtyp md (G) (objctx_empty) e (typ_rcd (dec_fld a T2 U1)) (typ_rcd (dec_fld a T1 U2))
  | subtyp_typ : (∀ x, subtyp md (G) (objctx_empty) e ((openTyp x S2)) ((openTyp x S1))) → (∀ x, subtyp md (G) (objctx_empty) e ((openTyp x T1)) ((openTyp x T2))) → subtyp md (G) (objctx_empty) e (typ_rcd (dec_typ A S1 T1)) (typ_rcd (dec_typ A S2 T2))
  | subtyp_sel2 : ty_var md (G) (objctx_empty) e (x) (typ_rcd (dec_typ A S T)) → subtyp md (G) (objctx_empty) e ((openTyp y S)) (typ_sel (avar_f x) A (avar_f y))
  | subtyp_sel1 : ty_var md (G) (objctx_empty) e (x) (typ_rcd (dec_typ A S T)) → subtyp md (G) (objctx_empty) e (typ_sel (avar_f x) A (avar_f y)) ((openTyp y T))
  | subtyp_fun : mode_has_fun md → subtyp md (G) (objctx_empty) e (S2) (S1) → (∀ x, x ∉ (L : List Var) → subtyp md (ctx_push G x v_par S2) (objctx_empty) e (openTyp x T1) (openTyp x T2)) → subtyp md (G) (objctx_empty) e (typ_fun S1 T1) (typ_fun S2 T2)
  | subtyp_met : subtyp md (G) (objctx_empty) e (TZ2) (TZ1) → (∀ x, x ∉ (L : List Var) → subtyp md (ctx_push G x v_par TZ2) (objctx_empty) e (openTyp x TC2) (openTyp x TC1)) → (mode_has_sef md → typ_indep_b 0 TC2 → typ_indep_b 0 TC1) → (∀ x, x ∉ (L : List Var) → ∀ y, y ≠ x → y ∉ (L : List Var) → subtyp md ((ctx_met G x TZ2 y TC2)) (objctx_empty) e (openMetTyp x y TR1) (openMetTyp x y TR2)) → subtyp md (G) (objctx_empty) e (typ_rcd (dec_met m TC1 TZ1 TR1)) (typ_rcd (dec_met m TC2 TZ2 TR2))
  | subtyp_tyq : tyq_typ e (T1) (T2) → subtyp md (G) (objctx_empty) e (T1) (T2)
  | subtyp_typ_and : subtyp md (G) (objctx_empty) e (typ_and (typ_rcd (dec_typ A S1 T1)) (typ_rcd (dec_typ A S2 T2))) (typ_rcd (dec_typ A (typ_or S1 S2) (typ_and T1 T2)))
  | subtyp_dist : subtyp md (G) (objctx_empty) e (typ_and T1 (typ_or T2 T3)) (typ_or (typ_and T1 T2) (typ_and T1 T3))
  | subtyp_nocap_bnd : subtyp md (G) (objctx_empty) e (typ_nocap) (typ_bnd T)
  | subtyp_nocap_typ : subtyp md (G) (objctx_empty) e (typ_nocap) (typ_rcd (dec_typ (typ_label_normal A) T1 T2))
  | subtyp_nocap_fld : subtyp md (G) (objctx_empty) e (typ_nocap) (typ_rcd (dec_fld a T1 T2))
  | subtyp_nocap_met : subtyp md (G) (objctx_empty) e (typ_nocap) (typ_rcd (dec_met a TC TZ TR))
  | subtyp_nocap_fun : mode_has_fun md → subtyp md (G) (objctx_empty) e (typ_nocap) (typ_fun TZ TR)
  | subtyp_nocap_mut_top_boundless : mode_has_top_nm_subtype_boundless md → subtyp md (G) (objctx_empty) e (typ_top) ((typ_or typ_nocap (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) T1 T2))))
  | subtyp_nocap_mut_top_complement : mode_has_top_nm_complement md → subtyp md (G) (objctx_empty) e (typ_top) ((typ_or typ_nocap (typ_mut_marker typ_bot) ))
  | subtyp_nocap_mut_bot : mode_has_top_nm_complement md → subtyp md (G) (objctx_empty) e ((typ_and typ_nocap (typ_mut_marker typ_bot))) (typ_bot)
  | subtyp_mut_top : mode_has_mut_top md → subtyp md (G) (objctx_empty) e (typ_top) ((typ_mut_marker typ_top))

inductive ty_incap (md : mode) : ctx → objctx → renv → typ → typ → Prop where
  | ty_incap_top : ty_incap md (G) (objctx_empty) e (typ_top) (typ_top)
  | ty_incap_bot : ty_incap md (G) (objctx_empty) e (typ_bot) (typ_nocap)
  | ty_incap_typ : ty_incap md (G) (objctx_empty) e (typ_rcd (dec_typ (typ_label_normal A) S T)) (typ_rcd (dec_typ (typ_label_normal A) S T))
  | ty_incap_cap : ty_incap md (G) (objctx_empty) e (typ_rcd (dec_typ (typ_label_refcap M) S T)) (typ_top)
  | ty_incap_met : ty_incap md (G) (objctx_empty) e (typ_rcd (dec_met m TC TZ TR)) (typ_rcd (dec_met m TC TZ TR))
  | ty_incap_fld : ty_incap md (G) (objctx_empty) e (typ_rcd (dec_fld a T1 T2)) (typ_rcd (dec_fld a T1 T2))
  | ty_incap_sel : ty_var md (G) (objctx_empty) e (x) (typ_rcd (dec_typ B S T)) → ty_incap md (G) (objctx_empty) e ((openTyp y T)) (T') → ty_incap md (G) (objctx_empty) e (typ_sel (avar_f x) B (avar_f y)) (T')
  | ty_incap_rec : ty_incap md (G) (objctx_empty) e (typ_bnd T) (typ_bnd T)
  | ty_incap_and : ty_incap md (G) (objctx_empty) e (S1) (S2) → ty_incap md (G) (objctx_empty) e (T1) (T2) → ty_incap md (G) (objctx_empty) e (typ_and S1 T1) (typ_and S2 T2)
  | ty_incap_or : ty_incap md (G) (objctx_empty) e (S1) (S2) → ty_incap md (G) (objctx_empty) e (T1) (T2) → ty_incap md (G) (objctx_empty) e (typ_or S1 T1) (typ_or S2 T2)
  | ty_incap_fun : mode_has_fun md → ty_incap md (G) (objctx_empty) e (typ_fun S T) (typ_fun S T)
  | ty_incap_nocap : mode_incap' md = mode_incap_nocap → subtyp md (G) (objctx_empty) e (typ_nocap) (T) → ty_incap md (G) (objctx_empty) e (T) (T)
end

inductive ty_capbnd (md : mode) (C : typ_refcap_label) : ctx → objctx → renv → typ → typ → Prop where
  | ty_capbnd_top : ty_capbnd md C (G) (objctx_empty) e (typ_top) (typ_top)
  | ty_capbnd_bot : ty_capbnd md C (G) (objctx_empty) e (typ_bot) (typ_bot)
  | ty_capbnd_typ : ty_capbnd md C (G) (objctx_empty) e (typ_rcd (dec_typ (typ_label_normal A) S T)) (typ_top)
  | ty_capbnd_cap_sel : ty_capbnd md C (G) (objctx_empty) e (typ_rcd (dec_typ (typ_label_refcap C) S T)) (T)
  | ty_capbnd_cap_ignore : C' ≠ C → ty_capbnd md C (G) (objctx_empty) e (typ_rcd (dec_typ (typ_label_refcap C') S T)) (typ_top)
  | ty_capbnd_met : ty_capbnd md C (G) (objctx_empty) e (typ_rcd (dec_met m TC TZ TR)) (typ_top)
  | ty_capbnd_fld : ty_capbnd md C (G) (objctx_empty) e (typ_rcd (dec_fld a T1 T2)) (typ_top)
  | ty_capbnd_sel : ty_var md (G) (objctx_empty) e (x) (typ_rcd (dec_typ B S T)) → ty_capbnd md C (G) (objctx_empty) e ((openTyp y T)) (T') → ty_capbnd md C (G) (objctx_empty) e (typ_sel (avar_f x) B (avar_f y)) (T')
  | ty_capbnd_rec : ty_capbnd md C (G) (objctx_empty) e (typ_bnd T) (typ_top)
  | ty_capbnd_and : ty_capbnd md C (G) (objctx_empty) e (S1) (S2) → ty_capbnd md C (G) (objctx_empty) e (T1) (T2) → ty_capbnd md C (G) (objctx_empty) e (typ_and S1 T1) (typ_and S2 T2)
  | ty_capbnd_or : ty_capbnd md C (G) (objctx_empty) e (S1) (S2) → ty_capbnd md C (G) (objctx_empty) e (T1) (T2) → ty_capbnd md C (G) (objctx_empty) e (typ_or S1 T1) (typ_or S2 T2)
  | ty_capbnd_all : ty_capbnd md C (G) (objctx_empty) e (typ_fun S T) (typ_top)


def viewpoint (md : mode) (x : Var) (G : ctx) (Go : objctx) (e : renv) (Tf Tr : typ) :=
  match mode_viewpoint_adaptation' md with
  | mode_viewpoint_adaptation_same => Tf = Tr
  | mode_viewpoint_adapt_mutability =>
    ∃ Tstrip Tcap, ty_incap md G Go e Tf Tstrip ∧
      ty_capbnd md typ_refcap_mutability G Go e Tf Tcap ∧
      Tr = typ_and Tstrip (typ_mut_marker (typ_or Tcap (typ_sel (avar_f x) (typ_label_refcap typ_refcap_mutability) (avar_b 0))))
def typ_objlit (md : mode) (T : typ) :=
  match mode_objlit_refcaps' md with
  | mode_objlit_refcaps_none => typ_and (typ_bnd T) typ_top
  | mode_objlit_refcaps_mutable => typ_and (typ_bnd T) (typ_mut_marker typ_bot)
def vis_var (md : mode) (g : ctx) (x : Var) := mode_has_visibility md → ctx_vis g x
def mut_var_writeable (md : mode) (g : ctx) (e : renv) (x : Var) :=
  mode_has_mutability md → ty_var md g objctx_empty e x (typ_mut_marker typ_bot)

mutual
inductive ty_trm (md : mode) : ctx → objctx → renv → trm → typ → Prop where
  | ty_trm_var : vis_var md G x → ty_var md (G) (objctx_empty) e (x) (T) → ty_trm md (G) (objctx_empty) e (trm_var (avar_f x)) (T)
  | ty_trm_apply : mode_has_fun md → vis_var md G x → vis_var md G z → ty_var md (G) (objctx_empty) e (x) (typ_fun S T) → ty_var md (G) (objctx_empty) e (z) (S) → ty_trm md (G) (objctx_empty) e (trm_apply (avar_f x) (avar_f z)) (openTyp z T)
  | ty_trm_read : vis_var md G x → ty_var md (G) (objctx_empty) e (x) (typ_rcd (dec_fld a S T)) → viewpoint md (x) (G) (objctx_empty) e (T) (U) → ty_trm md (G) (objctx_empty) e (trm_read (avar_f x) a) (U)
  | ty_trm_write : vis_var md G x → vis_var md G y → mut_var_writeable md G e x → ty_var md (G) (objctx_empty) e (x) (typ_rcd (dec_fld a S T)) → ty_var md (G) (objctx_empty) e (y) (S) → ty_trm md (G) (objctx_empty) e (trm_write (avar_f x) a (avar_f y)) (T)
  | ty_trm_call : vis_var md G x → vis_var md G y → ty_var md (G) (objctx_empty) e (x) (typ_rcd (dec_met m TC TZ TR)) → ty_var md (G) (objctx_empty) e (y) (TZ) → (mode_has_sef md → typ_indep_b 0 TC) → ty_var md (G) (objctx_empty) e (x) ((openTyp y TC)) → ty_trm md (G) (objctx_empty) e (trm_call (avar_f x) m (avar_f y)) (openMetTyp y x TR)
  | ty_trm_let : ty_trm md (G) (objctx_empty) e (t) (T) → (∀ x, x ∉ (L : List Var) → ty_trm md (ctx_push G x v_let T) (objctx_empty) e (openTrm x u) (U)) → ty_trm md (G) (objctx_empty) e (trm_let t u) (U)
  | ty_trm_lit : ty_lit md (G) (objctx_empty) e (l) (T) → (∀ x, x ∉ (L : List Var) → ty_trm md (ctx_push G x v_let T) (objctx_empty) e (openTrm x u) (U)) → ty_trm md (G) (objctx_empty) e (trm_lit l u) (U)
  | ty_trm_sub : ty_trm md (G) (objctx_empty) e (t) (T) → subtyp md (G) (objctx_empty) e (T) (U) → ty_trm md (G) (objctx_empty) e (t) (U)

inductive ty_lit (md : mode) : ctx → objctx → renv → lit → typ → Prop where
  | ty_lit_fun : mode_has_fun md → (∀ x, x ∉ (L : List Var) → ty_trm md (ctx_push G x v_par T) (objctx_empty) e (openTrm x t) (openTyp x U)) → ty_lit md (G) (objctx_empty) e (lit_fun T t) (typ_fun T U)
  | ty_lit_obj : (∀ x, x ∉ (L : List Var) → ty_defs md (G) ((objctx_lit x T)) e ((openDefs x ds)) ((openTyp x T))) → typ_indep_b 0 T → ty_lit md (G) (objctx_empty) e (lit_obj T ds) (typ_objlit md T)

inductive ty_def (md : mode) : ctx → objctx → renv → memberDef → dec → Prop where
  | ty_def_typ : (∀ x, x ∉ (L : List Var) → tyq_typ e ((openTyp x T)) ((openTyp x U))) → ty_def md (G) (Go) e (def_typ (typ_label_normal A) T) (dec_typ (typ_label_normal A) U U)
  | ty_def_fld : vis_var md (ctx_obj G Go) t → ty_var md (ctx_obj G Go) (objctx_empty) e (t) (T) → ty_def md (G) (Go) e (def_fld a (avar_f t)) (dec_fld a T T)
  | ty_def_met : (∀ xz, xz ∉ (L : List Var) → ∀ xc, xc ≠ xz → xc ∉ (L : List Var) → ty_trm md (ctx_obj_met md G Go xz TZ xc TC) (objctx_empty) e (openMetTrm xz xc t) (openMetTyp xz xc TR)) → ty_def md (G) (Go) e (def_met m t) (dec_met m TC TZ TR)

inductive ty_defs (md : mode) : ctx → objctx → renv → defs → typ → Prop where
  | ty_defs_one : ty_def md (G) (Go) e (d) (D) → ty_defs md (G) (Go) e (defs_cons defs_nil d) (typ_rcd D)
  | ty_defs_cons : ty_defs md (G) (Go) e (ds) (T) → ty_def md (G) (Go) e (d) (D) → defs_hasnt ds (memberLabel d) → ty_defs md (G) (Go) e (defs_cons ds d) (typ_and T (typ_rcd D))
end

end RoDOT
