import Support
namespace IDOT
open avar init_typ typ typs dec Defn trm lit heap_def item frame

def typsLength (ts : typs M) := (typs_to_list ts).length

inductive ty_def {M : Labels} : Env (typ M) → Defn M → dec M → Prop where
  | ty_def_typ : ∀ (G : Env (typ M)) (A : M.ty) (T : (typ M)), ty_def G (def_typ A T) (dec_typ A T T)
  | ty_def_trm : ∀ (G : Env (typ M)) (a : M.tm) (_ : (trm M)) (T : (typ M)), ty_def G (def_trm a) (dec_trm a T T)

mutual
inductive ty_trm {M : Labels} : Env (typ M) → trm M → typ M → Prop where
  | ty_var : ∀ (G : Env (typ M)) (x : Var) (T : (typ M)) (_ : binds x T G), ty_trm G (trm_var (avar_f x)) T
  | ty_all_elim : ∀ (G : Env (typ M)) (x z : Var) (S T : (typ M)) (_ : ty_trm G (trm_var (avar_f x)) (typ_all S T)) (_ : ty_trm G (trm_var (avar_f z)) S), ty_trm G (trm_app (avar_f x) (avar_f z)) (Opening.op 0 z T)
  | ty_new : ∀ (G : Env (typ M)) (x : Var) (avs : List avar) (xs : List Var) (Ts : (typs M)) (is' : List init_typ) (T : (typ M)) (_ : ty_trm G (trm_var (avar_f x)) (typ_con Ts is' T)) (_ : ty_avars G avs Ts) (_ : vars_of_avars xs avs), ty_trm G (trm_new (avar_f x) avs) (typ_bnd (openMany 1 xs T))
  | ty_rcd_elim : ∀ (G : Env (typ M)) (x : Var) (a : M.tm) (S T : (typ M)) (_ : ty_trm G (trm_var (avar_f x)) (typ_rcd (dec_trm a S T))), ty_trm G (trm_sel (avar_f x) a) T
  | ty_fld_asn : ∀ (G : Env (typ M)) (x y : Var) (a : M.tm) (S T : (typ M)) (_ : ty_trm G (trm_var (avar_f x)) (typ_rcd (dec_trm a S T))) (_ : ty_trm G (trm_var (avar_f y)) S), ty_trm G (trm_asn (avar_f x) a (avar_f y)) T
  | ty_let : ∀ (L : FSet Var) (G : Env (typ M)) (t u : (trm M)) (T U : (typ M)) (_ : ty_trm G t T) (_ : ∀ (x : Var) (_ : notin x L), ty_trm (concat G (single x T)) (Opening.op 0 x u) U), ty_trm G (trm_let T t u) U
  | ty_llit : ∀ (L : FSet Var) (G : Env (typ M)) (l : (lit M)) (u : (trm M)) (T U : (typ M)) (_ : ty_lit G l T) (_ : ∀ (x : Var) (_ : notin x L), ty_trm (concat G (single x T)) (Opening.op 0 x u) U), ty_trm G (trm_lit T l u) U
  | ty_rec_intro : ∀ (G : Env (typ M)) (x : Var) (T : (typ M)) (_ : ty_trm G (trm_var (avar_f x)) (Opening.op 0 x T)), ty_trm G (trm_var (avar_f x)) (typ_bnd T)
  | ty_rec_elim : ∀ (G : Env (typ M)) (x : Var) (T : (typ M)) (_ : ty_trm G (trm_var (avar_f x)) (typ_bnd T)), ty_trm G (trm_var (avar_f x)) (Opening.op 0 x T)
  | ty_and_intro : ∀ (G : Env (typ M)) (x : Var) (T U : (typ M)) (_ : ty_trm G (trm_var (avar_f x)) T) (_ : ty_trm G (trm_var (avar_f x)) U), ty_trm G (trm_var (avar_f x)) (typ_and T U)
  | ty_sub : ∀ (G : Env (typ M)) (t : (trm M)) (T U : (typ M)) (_ : ty_trm G t T) (_ : subtyp G T U), ty_trm G t U
inductive ty_lit {M : Labels} : Env (typ M) → lit M → typ M → Prop where
  | ty_all_intro : ∀ (L : FSet Var) (G : Env (typ M)) (T : (typ M)) (t : (trm M)) (U : (typ M)) (_ : ∀ (x : Var) (_ : notin x L), ty_trm (concat G (single x T)) (Opening.op 0 x t) (Opening.op 0 x U)), ty_lit G (lit_fun T t) (typ_all T U)
  | ty_con_intro : ∀ (L : (FSet Var)) (G : Env (typ M)) (Ts : (typs M)) (is' : List init_typ) (T : (typ M)) (ds : List (Defn M)) (t : (trm M)) (T' : (typ M)) (_ : ∀ (x : Var) (ys : List Var) (_ : Eq (List.length ys) (typsLength Ts)) (_ : fresh L (Nat.succ (List.length ys)) (List.cons x ys)), (ty_defs defLabel ty_def) (concat (concat G (List.zip (List.reverse ys) (List.reverse (typs_to_list Ts)))) (single x (openMany 0 (List.cons x ys) T))) (openMany 0 (List.cons x ys) ds) (openMany 0 (List.cons x ys) T)) (_ : ∀ (x : Var) (ys : List Var) (_ : Eq (List.length ys) (typsLength Ts)) (_ : fresh L (Nat.succ (List.length ys)) (List.cons x ys)), ty_trm (concat (concat G (List.zip (List.reverse ys) (List.reverse (typs_to_list Ts)))) (single x (openMany 0 (List.cons x ys) T))) (openMany 0 (List.cons x ys) t) (openMany 0 (List.cons x ys) T')), ty_lit G (lit_con Ts is' T ds t) (typ_con Ts is' T)
inductive subtyp {M : Labels} : Env (typ M) → typ M → typ M → Prop where
  | subtyp_top : ∀ (G : Env (typ M)) (T : (typ M)), subtyp G T typ_top
  | subtyp_bot : ∀ (G : Env (typ M)) (T : (typ M)), subtyp G typ_bot T
  | subtyp_refl : ∀ (G : Env (typ M)) (T : (typ M)), subtyp G T T
  | subtyp_trans : ∀ (G : Env (typ M)) (S T U : (typ M)) (_ : subtyp G S T) (_ : subtyp G T U), subtyp G S U
  | subtyp_and11 : ∀ (G : Env (typ M)) (T U : (typ M)), subtyp G (typ_and T U) T
  | subtyp_and12 : ∀ (G : Env (typ M)) (T U : (typ M)), subtyp G (typ_and T U) U
  | subtyp_and2 : ∀ (G : Env (typ M)) (S T U : (typ M)) (_ : subtyp G S T) (_ : subtyp G S U), subtyp G S (typ_and T U)
  | subtyp_fld : ∀ (G : Env (typ M)) (a : M.tm) (T1 T2 U1 U2 : (typ M)) (_ : subtyp G T1 T2) (_ : subtyp G U1 U2), subtyp G (typ_rcd (dec_trm a T2 U1)) (typ_rcd (dec_trm a T1 U2))
  | subtyp_typ : ∀ (G : Env (typ M)) (A : M.ty) (S1 T1 S2 T2 : (typ M)) (_ : subtyp G S2 S1) (_ : subtyp G T1 T2), subtyp G (typ_rcd (dec_typ A S1 T1)) (typ_rcd (dec_typ A S2 T2))
  | subtyp_sel2 : ∀ (G : Env (typ M)) (x : Var) (A : M.ty) (S T : (typ M)) (_ : ty_trm G (trm_var (avar_f x)) (typ_rcd (dec_typ A S T))), subtyp G S (typ_sel (avar_f x) A)
  | subtyp_sel1 : ∀ (G : Env (typ M)) (x : Var) (A : M.ty) (S T : (typ M)) (_ : ty_trm G (trm_var (avar_f x)) (typ_rcd (dec_typ A S T))), subtyp G (typ_sel (avar_f x) A) T
  | subtyp_all : ∀ (L : FSet Var) (G : Env (typ M)) (S1 T1 S2 T2 : (typ M)) (_ : subtyp G S2 S1) (_ : ∀ (x : Var) (_ : notin x L), subtyp (concat G (single x S2)) (Opening.op 0 x T1) (Opening.op 0 x T2)), subtyp G (typ_all S1 T1) (typ_all S2 T2)
inductive ty_avars {M : Labels} : Env (typ M) → List avar → typs M → Prop where
  | typ_avars_nil : ∀ (G : Env (typ M)), ty_avars G ([]) typs_nil
  | typ_avars_cons : ∀ (G : Env (typ M)) (x : Var) (T : (typ M)) (avs : List avar) (Ts : (typs M)) (_ : ty_trm G (trm_var (avar_f x)) T) (_ : ty_avars G avs Ts), ty_avars G (List.cons (avar_f x) avs) (typs_cons T Ts)
end

inductive record_dec {M : Labels} : ∀ (_ : (dec M)), Prop where
  | rd_typ : ∀ (A : M.ty) (T : (typ M)), record_dec (dec_typ A T T)
  | rd_trm : ∀ (a : M.tm) (T : (typ M)), record_dec (dec_trm a T T)

inductive record_typ {M : Labels} : ∀ (_ : (typ M)) (_ : FSet (Label M)), Prop where
  | rt_one : ∀ (D : (dec M)) (l : (Label M)) (_ : record_dec D) (_ : Eq l ( decLabel D)), record_typ (typ_rcd D) (singleSet l)
  | rt_cons : ∀ (T : (typ M)) (ls : FSet (Label M)) (D : (dec M)) (l : (Label M)) (_ : record_typ T ls) (_ : record_dec D) (_ : Eq l ( decLabel D)) (_ : notin l ls), record_typ (typ_and T (typ_rcd D)) (union ls (singleSet l))

def record_type (t : typ M) := ∃ ls, record_typ t ls

inductive inert_typ {M : Labels} : ∀ (_ : (typ M)), Prop where
  | inert_typ_all : ∀ (S T : (typ M)), inert_typ (typ_all S T)
  | inert_typ_con : ∀ (Ts : (typs M)) (is' : List init_typ) (T : (typ M)) (_ : record_type T), inert_typ (typ_con Ts is' T)
  | inert_typ_bnd : ∀ (T : (typ M)) (_ : record_type T), inert_typ (typ_bnd T)

inductive inert {M : Labels} : ∀ (_ : Env (typ M)), Prop where
  | inert_empty : inert ([])
  | inert_all : ∀ (G : Env (typ M)) (x : Var) (T : (typ M)) (_ : inert G) (_ : inert_typ T) (_ : notin x (dom G)), inert (concat G (single x T))

inductive defs_update {M : Labels} : ∀ (_ : List (heap_def M)) (_ : M.tm) (_ : Var) (_ : List (heap_def M)), Prop where
  | defs_update_var : ∀ (hds : List (heap_def M)) (a : M.tm) (o : Option Var) (x : Var), defs_update (List.cons (heap_def_trm a o) hds) a x (List.cons (heap_def_trm a (some x)) hds)
  | defs_update_push : ∀ (hds : List (heap_def M)) (d : (heap_def M)) (a : M.tm) (x : Var) (hds' : List (heap_def M)) (_ : defs_update hds a x hds'), defs_update (List.cons d hds) a x (List.cons d hds')

def heap_update (h : Env (item M)) (x : Var) (a : M.tm) (y : Var) (h' : Env (item M)) := ∃ T ds ds' h1 h2, h = concat (concat h1 (single x (item_obj T ds))) h2 ∧ notin x (dom h2) ∧ defs_update ds a y ds' ∧ h' = concat (concat h1 (single x (item_obj T ds'))) h2

inductive red {M : Labels} : ∀ (_ : Prod (Prod (trm M) (List (frame M))) (Env (item M))) (_ : Prod (Prod (trm M) (List (frame M))) (Env (item M))), Prop where
  | red_sel : ∀ (x : Var) (a : M.tm) (heap : Env (item M)) (y : Var) (T : (typ M)) (hds : List (heap_def M)) (fs : List (frame M)) (_ : binds x (item_obj T hds) heap) (_ : labels_has hds (heap_def_trm a (some y))), red (Prod.mk (Prod.mk (trm_sel (avar_f x) a) fs) heap) (Prod.mk (Prod.mk (trm_var (avar_f y)) fs) heap)
  | red_asn : ∀ (x : Var) (a : M.tm) (heap : Env (item M)) (y : Var) (heap' : Env (item M)) (fs : List (frame M)) (_ : heap_update heap x a y heap'), red (Prod.mk (Prod.mk (trm_asn (avar_f x) a (avar_f y)) fs) heap) (Prod.mk (Prod.mk (trm_var (avar_f y)) fs) heap')
  | red_app : ∀ (f a : Var) (heap : Env (item M)) (T : (typ M)) (t : (trm M)) (fs : List (frame M)) (_ : binds f (item_lit (lit_fun T t)) heap), red (Prod.mk (Prod.mk (trm_app (avar_f f) (avar_f a)) fs) heap) (Prod.mk (Prod.mk (Opening.op 0 a t) fs) heap)
  | red_let_lit : ∀ (T : (typ M)) (l : (lit M)) (t : (trm M)) (heap : Env (item M)) (x : Var) (fs : List (frame M)) (_ : notin x (dom heap)), red (Prod.mk (Prod.mk (trm_lit T l t) fs) heap) (Prod.mk (Prod.mk (Opening.op 0 x t) fs) (concat heap (single x (item_lit l))))
  | red_new : ∀ (Ts : (typs M)) (is' : List init_typ) (T : (typ M)) (ds : List (Defn M)) (t : (trm M)) (heap : Env (item M)) (x c : Var) (ys : List Var) (avs : List avar) (fs : List (frame M)) (_ : notin x (dom heap)) (_ : notin x (fvDefs (openMany 1 ys ds))) (_ : binds c (item_lit (lit_con Ts is' T ds t)) heap) (_ : Eq (List.length ys) (typsLength Ts)) (_ : vars_of_avars ys avs), red (Prod.mk (Prod.mk (trm_new (avar_f c) avs) fs) heap) (Prod.mk (Prod.mk (openMany 0 (List.cons x ys) t) (List.cons (frame_ret x) fs)) (concat heap (single x (item_obj (openMany 1 ys T) (openMany 0 (List.cons x ys) (heap_defs_of_defs ds))))))
  | red_return : ∀ (heap : Env (item M)) (x y : Var) (fs : List (frame M)), red (Prod.mk (Prod.mk (trm_var (avar_f y)) (List.cons (frame_ret x) fs)) heap) (Prod.mk (Prod.mk (trm_var (avar_f x)) fs) heap)
  | red_let_var : ∀ (t : (trm M)) (heap : Env (item M)) (x : Var) (fs : List (frame M)), red (Prod.mk (Prod.mk (trm_var (avar_f x)) (List.cons (frame_let t) fs)) heap) (Prod.mk (Prod.mk (Opening.op 0 x t) fs) heap)
  | red_let_sta : ∀ (T : (typ M)) (s t : (trm M)) (fs : List (frame M)) (heap : Env (item M)), red (Prod.mk (Prod.mk (trm_let T s t) fs) heap) (Prod.mk (Prod.mk s (List.cons (frame_let t) fs)) heap)

inductive answer {M : Labels} : ∀ (_ : Prod (Prod (trm M) (List (frame M))) (Env (item M))), Prop where
  | nf_loc : ∀ (x : Var) (heap : Env (item M)), answer (Prod.mk (Prod.mk (trm_var (avar_f x)) ([])) heap)

inductive eff_trm {M : Labels} : ∀ (_ : (trm M)) (_ : List (Prod Var M.tm)), Prop where
  | eff_ignore : ∀ (t : (trm M)), eff_trm t ([])
  | eff_fld_asn : ∀ (x : Var) (a : M.tm) (y : Var), eff_trm (trm_asn (avar_f x) a (avar_f y)) (List.cons (Prod.mk x a) ([]))
  | eff_let : ∀ (L : FSet Var) (T : (typ M)) (t u : (trm M)) (eff1 eff2 : List (Prod Var M.tm)) (_ : eff_trm t eff1) (_ : ∀ (x : Var) (_ : notin x L), eff_trm (Opening.op 0 x u) eff2), eff_trm (trm_let T t u) (List.append eff1 eff2)
  | eff_llit : ∀ (L : FSet Var) (T : (typ M)) (l : (lit M)) (u : (trm M)) (eff : List (Prod Var M.tm)) (_ : ∀ (x : Var) (_ : notin x L), eff_trm (Opening.op 0 x u) eff), eff_trm (trm_lit T l u) eff

def has_effs (t : trm M) (s : Effs M) := ∃ s', eff_trm t s' ∧ from_list s = from_list s'

inductive init_sub : ∀ (_ : init_typ) (_ : init_typ), Prop where
  | init_sub_refl : ∀ (i : init_typ), init_sub i i
  | init_sub_comm_unspec : init_sub committed unspecified
  | init_sub_free_unspec : init_sub free unspecified

inductive init_var : ∀ (_ : Env init_typ) (_ : (FSet Var)) (_ : Var) (_ : init_typ), Prop where
  | init_var_commit : ∀ (Delta : Env init_typ) (vs : (FSet Var)) (x : Var) (_ : binds x committed Delta), init_var Delta vs x committed
  | init_var_free : ∀ (Delta : Env init_typ) (vs : FSet Var) (x : Var) (_ : mem x vs) (_ : binds x free Delta), init_var Delta vs x free
  | init_var_unspec : ∀ (Delta : Env init_typ) (vs : FSet Var) (x : Var) (_ : mem x vs) (_ : binds x unspecified Delta), init_var Delta vs x unspecified
  | init_var_sub : ∀ (Delta : Env init_typ) (vs : (FSet Var)) (x : Var) (i i' : init_typ) (_ : init_var Delta vs x i') (_ : init_sub i' i), init_var Delta vs x i

inductive all_comm_unspec : ∀ (_ : List init_typ), Prop where
  | all_comm_unspec_nil : all_comm_unspec ([])
  | all_comm_unspec_cons : ∀ (i : init_typ) (is' : List init_typ) (_ : Or (Eq i committed) (Eq i unspecified)) (_ : all_comm_unspec is'), all_comm_unspec (List.cons i is')

mutual
inductive well_committed {M : Labels} : Env (typ M) → Env init_typ → trm M → Prop where
  | commit_var : ∀ (Gamma : Env (typ M)) (Delta : Env init_typ) (x : Var) (_ : binds x committed Delta), well_committed Gamma Delta (trm_var (avar_f x))
  | commit_all_elim : ∀ (Gamma : Env (typ M)) (Delta : Env init_typ) (x z : Var) (_ : well_committed Gamma Delta (trm_var (avar_f x))) (_ : well_committed Gamma Delta (trm_var (avar_f z))), well_committed Gamma Delta (trm_app (avar_f x) (avar_f z))
  | commit_new : ∀ (Gamma : Env (typ M)) (Delta : Env init_typ) (x : Var) (avs : List avar) (Ts : (typs M)) (is' : List init_typ) (T : (typ M)) (_ : well_committed Gamma Delta (trm_var (avar_f x))) (_ : ty_trm Gamma (trm_var (avar_f x)) (typ_con Ts is' T)) (_ : all_comm_unspec is') (_ : well_committed_avars Gamma Delta avs), well_committed Gamma Delta (trm_new (avar_f x) avs)
  | commit_rcd_elim : ∀ (Gamma : Env (typ M)) (Delta : Env init_typ) (x : Var) (a : M.tm) (_ : well_committed Gamma Delta (trm_var (avar_f x))), well_committed Gamma Delta (trm_sel (avar_f x) a)
  | commit_fld_asn : ∀ (Gamma : Env (typ M)) (Delta : Env init_typ) (x : Var) (_ : init_typ) (y : Var) (a : M.tm) (_ : well_committed Gamma Delta (trm_var (avar_f x))) (_ : well_committed Gamma Delta (trm_var (avar_f y))), well_committed Gamma Delta (trm_asn (avar_f x) a (avar_f y))
  | commit_let : ∀ (L : FSet Var) (Gamma : Env (typ M)) (Delta : Env init_typ) (t u : (trm M)) (T : (typ M)) (_ : well_committed Gamma Delta t) (_ : ∀ (x : Var) (_ : notin x L), well_committed (concat Gamma (single x T)) (concat Delta (single x committed)) (Opening.op 0 x u)), well_committed Gamma Delta (trm_let T t u)
  | commit_llit : ∀ (L : FSet Var) (Gamma : Env (typ M)) (Delta : Env init_typ) (l : (lit M)) (u : (trm M)) (T : (typ M)) (_ : well_committed_lit Gamma Delta l) (_ : ∀ (x : Var) (_ : notin x L), well_committed (concat Gamma (single x T)) (concat Delta (single x committed)) (Opening.op 0 x u)), well_committed Gamma Delta (trm_lit T l u)
inductive well_committed_avars {M : Labels} : Env (typ M) → Env init_typ → List avar → Prop where
  | committed_nil : ∀ (Gamma : Env (typ M)) (Delta : Env init_typ), well_committed_avars Gamma Delta ([])
  | committed_cons : ∀ (Gamma : Env (typ M)) (Delta : Env init_typ) (x : Var) (avs : List avar) (_ : well_committed Gamma Delta (trm_var (avar_f x))) (_ : well_committed_avars Gamma Delta avs), well_committed_avars Gamma Delta (List.cons (avar_f x) avs)
inductive well_committed_lit {M : Labels} : Env (typ M) → Env init_typ → lit M → Prop where
  | commit_all_intro : ∀ (L : FSet Var) (Gamma : Env (typ M)) (Delta : Env init_typ) (T : (typ M)) (t : (trm M)) (_ : ∀ (x : Var) (_ : notin x L), well_committed (concat Gamma (single x T)) (concat Delta (single x committed)) (Opening.op 0 x t)), well_committed_lit Gamma Delta (lit_fun T t)
  | commit_con_intro : ∀ (L : (FSet Var)) (Gamma : Env (typ M)) (Delta : Env init_typ) (Ts : (typs M)) (is' : List init_typ) (T : (typ M)) (i : init_typ) (ds : List (Defn M)) (t : (trm M)) (_ : Eq (List.length is') (typsLength Ts)) (_ : ∀ (x : Var) (ys : List Var) (_ : Eq (List.length ys) (typsLength Ts)) (_ : fresh L (Nat.succ (List.length ys)) (List.cons x ys)), has_effs (openMany 0 (List.cons x ys) t) (def_eff x ds)) (_ : ∀ (x : Var) (ys : List Var) (_ : Eq (List.length ys) (typsLength Ts)) (_ : fresh L (Nat.succ (List.length ys)) (List.cons x ys)), well_init (concat (concat Gamma (List.zip (List.reverse ys) (List.reverse (typs_to_list Ts)))) (single x (openMany 0 (List.cons x ys) T))) (concat (concat Delta (List.zip (List.reverse ys) (List.reverse is'))) (single x free)) (union (from_list ys) (singleSet x)) (openMany 0 (List.cons x ys) t) i), well_committed_lit Gamma Delta (lit_con Ts is' T ds t)
inductive well_init {M : Labels} : Env (typ M) → Env init_typ → FSet Var → trm M → init_typ → Prop where
  | init_var_binds : ∀ (Gamma : Env (typ M)) (Delta : Env init_typ) (vs : (FSet Var)) (x : Var) (i : init_typ) (_ : init_var Delta vs x i), well_init Gamma Delta vs (trm_var (avar_f x)) i
  | init_commit : ∀ (Gamma : Env (typ M)) (Delta : Env init_typ) (t : (trm M)) (vs : (FSet Var)) (_ : well_committed Gamma Delta t), well_init Gamma Delta vs t committed
  | init_new_free : ∀ (Gamma : Env (typ M)) (Delta : Env init_typ) (vs : (FSet Var)) (x : Var) (avs : List avar) (Ts : (typs M)) (is' : List init_typ) (T : (typ M)) (_ : well_committed Gamma Delta (trm_var (avar_f x))) (_ : ty_trm Gamma (trm_var (avar_f x)) (typ_con Ts is' T)) (_ : well_inits Gamma Delta vs avs is'), well_init Gamma Delta vs (trm_new (avar_f x) avs) free
  | init_fld_asn_ac : ∀ (Gamma : Env (typ M)) (Delta : Env init_typ) (vs : (FSet Var)) (x : Var) (i : init_typ) (y : Var) (a : M.tm) (_ : well_init Gamma Delta vs (trm_var (avar_f x)) i) (_ : well_init Gamma Delta vs (trm_var (avar_f y)) committed), well_init Gamma Delta vs (trm_asn (avar_f x) a (avar_f y)) committed
  | init_fld_asn_ff : ∀ (Gamma : Env (typ M)) (Delta : Env init_typ) (vs : (FSet Var)) (x y : Var) (a : M.tm) (_ : well_init Gamma Delta vs (trm_var (avar_f x)) free) (_ : well_init Gamma Delta vs (trm_var (avar_f y)) free), well_init Gamma Delta vs (trm_asn (avar_f x) a (avar_f y)) free
  | init_let : ∀ (L : FSet Var) (Gamma : Env (typ M)) (Delta : Env init_typ) (vs : (FSet Var)) (t u : (trm M)) (T : (typ M)) (i i' : init_typ) (_ : well_init Gamma Delta vs t i) (_ : ∀ (x : Var) (_ : notin x L), well_init (concat Gamma (single x T)) (concat Delta (single x i)) (union vs (singleSet x)) (Opening.op 0 x u) i'), well_init Gamma Delta vs (trm_let T t u) i'
  | init_llit : ∀ (L : FSet Var) (Gamma : Env (typ M)) (Delta : Env init_typ) (vs : (FSet Var)) (l : (lit M)) (u : (trm M)) (T : (typ M)) (i : init_typ) (_ : well_committed_lit Gamma Delta l) (_ : ∀ (x : Var) (_ : notin x L), well_init (concat Gamma (single x T)) (concat Delta (single x committed)) vs (Opening.op 0 x u) i), well_init Gamma Delta vs (trm_lit T l u) i
inductive well_inits {M : Labels} : Env (typ M) → Env init_typ → FSet Var → List avar → List init_typ → Prop where
  | well_inits_nil : ∀ (Gamma : Env (typ M)) (Delta : Env init_typ) (vs : (FSet Var)), well_inits Gamma Delta vs ([]) ([])
  | well_inits_cons : ∀ (Gamma : Env (typ M)) (Delta : Env init_typ) (vs : (FSet Var)) (x : Var) (i : init_typ) (avs : List avar) (is' : List init_typ) (_ : well_init Gamma Delta vs (trm_var (avar_f x)) i) (_ : well_inits Gamma Delta vs avs is'), well_inits Gamma Delta vs (List.cons (avar_f x) avs) (List.cons i is')
end

inductive ty_heap_def {M : Labels} : Env (typ M) → heap_def M → dec M → Prop where
  | ty_heap_def_typ : ∀ (Gamma : Env (typ M)) (A : M.ty) (T : (typ M)), ty_heap_def Gamma (heap_def_typ A T) (dec_typ A T T)
  | ty_heap_def_trm_none : ∀ (Gamma : Env (typ M)) (a : M.tm) (T : (typ M)), ty_heap_def Gamma (heap_def_trm a (none)) (dec_trm a T T)
  | ty_heap_def_trm_some : ∀ (Gamma : Env (typ M)) (a : M.tm) (x : Var) (T : (typ M)) (_ : ty_trm Gamma (trm_var (avar_f x)) T), ty_heap_def Gamma (heap_def_trm a (some x)) (dec_trm a T T)

inductive ty_item_s {M : Labels} : ∀ (_ : Env (typ M)) (_ : Env (item M)) (_ : Var), Prop where
  | ty_item_lit_s : ∀ (Gamma : Env (typ M)) (heap : Env (item M)) (x : Var) (l : (lit M)) (T : (typ M)) (_ : binds x T Gamma) (_ : binds x (item_lit l) heap) (_ : ty_lit Gamma l T), ty_item_s Gamma heap x
  | ty_item_obj_s : ∀ (Gamma : Env (typ M)) (heap : Env (item M)) (x : Var) (U : (typ M)) (hds : List (heap_def M)) (_ : binds x (typ_bnd U) Gamma) (_ : binds x (item_obj U hds) heap) (_ : (ty_defs heapLabel ty_heap_def) Gamma hds (Opening.op 0 x U)), ty_item_s Gamma heap x

def heap_correspond (g : Env (typ M)) (h : Env (item M)) := dom g = dom h ∧ ∀ x, mem x (dom g) → ty_item_s g h x

inductive committed_heap_def {M : Labels} : ∀ (_ : Env init_typ) (_ : (heap_def M)), Prop where
  | committed_heap_def_typ : ∀ (Delta : Env init_typ) (A : M.ty) (T : (typ M)), committed_heap_def Delta (heap_def_typ A T)
  | committed_heap_def_trm : ∀ (Delta : Env init_typ) (a : M.tm) (x : Var) (_ : binds x committed Delta), committed_heap_def Delta (heap_def_trm a (some x))

inductive committed_heap_defs {M : Labels} : ∀ (_ : Env init_typ) (_ : List (heap_def M)), Prop where
  | committed_heap_defs_nil : ∀ (Delta : Env init_typ), committed_heap_defs Delta ([])
  | committed_heap_defs_cons : ∀ (Delta : Env init_typ) (hd : (heap_def M)) (hds : List (heap_def M)) (_ : committed_heap_defs Delta hds) (_ : committed_heap_def Delta hd), committed_heap_defs Delta (List.cons hd hds)

inductive committed_heap_item {M : Labels} : ∀ (_ : Env (typ M)) (_ : Env init_typ) (_ : (item M)), Prop where
  | committed_heap_lit : ∀ (Gamma : Env (typ M)) (Delta : Env init_typ) (l : (lit M)) (_ : well_committed_lit Gamma Delta l), committed_heap_item Gamma Delta (item_lit l)
  | committed_heap_obj : ∀ (Gamma : Env (typ M)) (Delta : Env init_typ) (T : (typ M)) (hds : List (heap_def M)) (_ : committed_heap_defs Delta hds), committed_heap_item Gamma Delta (item_obj T hds)

def well_committed_heap (g : Env (typ M)) (d : Env init_typ) (h : Env (item M)) := dom g = dom d ∧ dom d = dom h ∧ ∀ x i, binds x committed d → binds x i h → committed_heap_item g d i
def free_heap_defs (d : Env init_typ) (E : Env (Effs M)) (y : Var) (ds : List (heap_def M)) := binds y free d ∧ binds y (heap_defs_effs y ds) E ∧ ∀ x, mem x (heap_defs_points_to ds) → binds x committed d ∨ (mem x (dom E) ∧ binds x free d)

inductive free_heap_item {M : Labels} : ∀ (_ : Env init_typ) (_ : Env (List (Prod Var M.tm))) (_ : Var) (_ : (item M)), Prop where
  | free_heap_obj : ∀ (Delta : Env init_typ) (effEnv : Env (List (Prod Var M.tm))) (y : Var) (T : (typ M)) (hds : List (heap_def M)) (_ : free_heap_defs Delta effEnv y hds), free_heap_item Delta effEnv y (item_obj T hds)

def free_sub_heap (E : Env (Effs M)) (h : Env (item M)) (d : Env init_typ) := ∀ x effs, binds x effs E → (∀ y a, mem (y,a) (from_list effs) → y=x) ∧ ∃ i, binds x i h ∧ free_heap_item d E x i
def eff_ctx_corr_one {M : Labels} (E : Env (Effs M)) (effs : Effs M) := ∀ x es, binds x es E → ∀ e, mem e (from_list es) → mem e (from_list effs)

inductive eff_ctx_corr {M : Labels} : ∀ (_ : List (Env (List (Prod Var M.tm)))) (_ : List (List (Prod Var M.tm))), Prop where
  | eff_ctx_corr_nil : eff_ctx_corr ([]) ([])
  | eff_ctx_corr_cons : ∀ (effEnv : Env (List (Prod Var M.tm))) (effEnvs : List (Env (List (Prod Var M.tm)))) (effs : List (Prod Var M.tm)) (effss : List (List (Prod Var M.tm))) (_ : eff_ctx_corr effEnvs effss) (_ : eff_ctx_corr_one effEnv effs), eff_ctx_corr (List.cons effEnv effEnvs) (List.cons effs effss)

inductive free_sub_heaps {M : Labels} : ∀ (_ : Env (typ M)) (_ : Env init_typ) (_ : Env (item M)) (_ : List (Env (List (Prod Var M.tm)))), Prop where
  | free_sub_heaps_nil : ∀ (Gamma : Env (typ M)) (Delta : Env init_typ) (heap : Env (item M)) (_ : well_committed_heap Gamma Delta heap), free_sub_heaps Gamma Delta heap ([])
  | free_sub_heaps_cons : ∀ (Gamma : Env (typ M)) (Delta : Env init_typ) (heap : Env (item M)) (effEnv : Env (List (Prod Var M.tm))) (effEnvs : List (Env (List (Prod Var M.tm)))) (_ : all_notin (dom effEnv) (list_dom_union effEnvs)) (_ : free_sub_heap effEnv heap Delta) (_ : free_sub_heaps Gamma Delta heap effEnvs), free_sub_heaps Gamma Delta heap (List.cons effEnv effEnvs)

inductive ty_stack {M : Labels} : ∀ (_ : Env (typ M)) (_ : Env init_typ) (_ : List (Env (List (Prod Var M.tm)))) (_ : List (frame M)) (_ : (typ M)) (_ : init_typ) (_ : List (List (Prod Var M.tm))) (_ : (typ M)), Prop where
  | ty_stack_nil : ∀ (Gamma : Env (typ M)) (Delta : Env init_typ) (T U : (typ M)) (effEnv : Env (List (Prod Var M.tm))) (i : init_typ) (_ : subtyp Gamma T U), ty_stack Gamma Delta (List.cons effEnv ([])) ([]) T i (List.cons ([]) ([])) U
  | ty_stack_let : ∀ (L : FSet Var) (Gamma : Env (typ M)) (Delta : Env init_typ) (effEnv : Env (List (Prod Var M.tm))) (effEnvs : List (Env (List (Prod Var M.tm)))) (Fs : List (frame M)) (t : (trm M)) (S : (typ M)) (i i' : init_typ) (T : (typ M)) (effs : List (Prod Var M.tm)) (effss : List (List (Prod Var M.tm))) (effs' : List (Prod Var M.tm)) (U : (typ M)) (_ : ty_stack Gamma Delta (List.cons effEnv effEnvs) Fs T i' (List.cons effs effss) U) (_ : ∀ (x : Var) (_ : notin x L), ty_trm (concat Gamma (single x S)) (Opening.op 0 x t) T) (_ : ∀ (x : Var) (_ : notin x L), well_init (concat Gamma (single x S)) (concat Delta (single x i)) (union (dom effEnv) (singleSet x)) (Opening.op 0 x t) i') (_ : ∀ (x : Var) (_ : notin x L), eff_trm (Opening.op 0 x t) effs'), ty_stack Gamma Delta (List.cons effEnv effEnvs) (List.cons (frame_let t) Fs) S i (List.cons (List.append effs' effs) effss) U
  | ty_stack_ret_free : ∀ (Gamma : Env (typ M)) (Delta : Env init_typ) (effEnv : Env (List (Prod Var M.tm))) (effEnvs : List (Env (List (Prod Var M.tm)))) (Fs : List (frame M)) (x : Var) (S : (typ M)) (i : init_typ) (effs : List (Prod Var M.tm)) (effss : List (List (Prod Var M.tm))) (T U : (typ M)) (_ : ty_stack Gamma Delta (List.cons effEnv effEnvs) Fs T free (List.cons effs effss) U) (_ : ty_trm Gamma (trm_var (avar_f x)) T) (_ : well_init Gamma Delta (dom effEnv) (trm_var (avar_f x)) free), ty_stack Gamma Delta (List.cons effEnv effEnvs) (List.cons (frame_ret x) Fs) S i (List.cons effs effss) U
  | ty_stack_ret_committed : ∀ (Gamma : Env (typ M)) (Delta : Env init_typ) (effEnv : Env (List (Prod Var M.tm))) (effEnvs : List (Env (List (Prod Var M.tm)))) (Fs : List (frame M)) (x : Var) (S : (typ M)) (i : init_typ) (effss : List (List (Prod Var M.tm))) (T U : (typ M)) (_ : ty_stack Gamma Delta effEnvs Fs T committed effss U) (_ : ty_trm Gamma (trm_var (avar_f x)) T) (_ : well_init Gamma Delta (dom effEnv) (trm_var (avar_f x)) free), ty_stack Gamma Delta (List.cons effEnv effEnvs) (List.cons (frame_ret x) Fs) S i (List.cons ([]) effss) U

def inert_inits (d : Env init_typ) := ∀ x i, binds x i d → i=free ∨ i=committed

inductive ty_config {M : Labels} : ∀ (_ : Env (typ M)) (_ : Env init_typ) (_ : List (Env (List (Prod Var M.tm)))) (_ : List (List (Prod Var M.tm))) (_ : Prod (Prod (trm M) (List (frame M))) (Env (item M))) (_ : (typ M)), Prop where
  | ty_config_c : ∀ (Gamma : Env (typ M)) (Delta : Env init_typ) (heap : Env (item M)) (effEnv : Env (List (Prod Var M.tm))) (effEnvs : List (Env (List (Prod Var M.tm)))) (Fs : List (frame M)) (t : (trm M)) (T : (typ M)) (i : init_typ) (U : (typ M)) (effs' effs : List (Prod Var M.tm)) (effss : List (List (Prod Var M.tm))) (_ : inert Gamma) (_ : inert_inits Delta) (_ : heap_correspond Gamma heap) (_ : free_sub_heaps Gamma Delta heap (List.cons effEnv effEnvs)) (_ : ty_stack Gamma Delta (List.cons effEnv effEnvs) Fs T i (List.cons effs effss) U) (_ : ty_trm Gamma t T) (_ : eff_trm t effs') (_ : well_init Gamma Delta (dom effEnv) t i) (_ : eff_ctx_corr (List.cons effEnv effEnvs) (List.cons (List.append effs' effs) effss)), ty_config Gamma Delta (List.cons effEnv effEnvs) (List.cons (List.append effs' effs) effss) (Prod.mk (Prod.mk t Fs) heap) U
theorem preservation {M : Labels} (Gamma Delta Es effss) (c c' : Config M) (U) :
  ty_config Gamma Delta Es effss c U → red c c' →
  ∃ Gamma' Delta' Es' effss', ty_config (concat Gamma Gamma') Delta' Es' effss' c' U := by sorry
theorem progress {M : Labels} (Gamma Delta Es E) (t : trm M) (s heap T) :
  ty_config Gamma Delta Es E ((t,s),heap) T →
  answer ((t,s),heap) ∨ ∃ s' heap' t', red ((t,s),heap) ((t',s'),heap') := by sorry

end IDOT
