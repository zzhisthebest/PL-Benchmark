
theory Task
  imports Main "HOL-Library.FSet"
begin

typedecl typ_label
typedecl trm_label
type_synonym fields = "trm_label list"

datatype avar =
  avar_b nat
| avar_f nat

datatype label =
  label_typ typ_label
| label_trm trm_label

datatype path =
  p_sel avar fields

datatype pd_type =
  typ_top
| typ_bot
| typ_rcd dec
| typ_and pd_type pd_type
| typ_path path typ_label
| typ_bnd pd_type
| typ_all pd_type pd_type
| typ_sngl path

and dec =
  dec_typ typ_label pd_type pd_type
| dec_trm trm_label pd_type

datatype trm =
  trm_val val
| trm_app path path
| trm_let trm trm
| trm_path path

and val =
  val_new pd_type defs
| val_lambda pd_type trm

and pd_def =
  def_typ typ_label pd_type
| def_trm trm_label def_rhs

and defs =
  defs_nil
| defs_cons defs pd_def

and def_rhs =
  defp path
| defv val


type_synonym ctx = "(nat \<times> pd_type) list"
type_synonym sta = "(nat \<times> val) list"

abbreviation binds where "binds x v g \<equiv> map_of g x = Some v"
abbreviation ctx_dom where "ctx_dom g \<equiv> fset_of_list (map fst g)"

inductive ok :: "(nat \<times> 'a) list \<Rightarrow> bool" where
  ok_empty: "ok []"
| ok_push: "ok g \<Longrightarrow> x |\<notin>| ctx_dom g \<Longrightarrow> ok ((x,v) # g)"

inductive star :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool" for r where
  star_refl: "star r a a"
| star_step: "r a b \<Longrightarrow> star r b c \<Longrightarrow> star r a c"

coinductive infseq :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> bool" for r where
  infseq_step: "r a b \<Longrightarrow> infseq r b \<Longrightarrow> infseq r a"

fun sel_field where "sel_field (p_sel x bs) b = p_sel x (b # bs)"
fun sel_fields where "sel_fields (p_sel x cs) bs = p_sel x (bs @ cs)"
fun label_of_def where
  "label_of_def (def_typ a t) = label_typ a"
| "label_of_def (def_trm a t) = label_trm a"
fun label_of_dec where
  "label_of_dec (dec_typ a t u) = label_typ a"
| "label_of_dec (dec_trm a t) = label_trm a"

fun get_def where
  "get_def l defs_nil = None"
| "get_def l (defs_cons ds d) = (if label_of_def d = l then Some d else get_def l ds)"
definition defs_has where "defs_has ds d \<longleftrightarrow> get_def (label_of_def d) ds = Some d"
definition defs_hasnt where "defs_hasnt ds l \<longleftrightarrow> get_def l ds = None"

fun open_rec_avar where
  "open_rec_avar k u (avar_b i) = (if k = i then avar_f u else avar_b i)"
| "open_rec_avar k u (avar_f x) = avar_f x"
fun open_rec_path where "open_rec_path k u (p_sel x bs) = p_sel (open_rec_avar k u x) bs"
fun open_rec_path_p where
  "open_rec_path_p k (p_sel y cs) (p_sel (avar_b i) bs) = (if k = i then p_sel y (bs @ cs) else p_sel (avar_b i) bs)"
| "open_rec_path_p k u (p_sel (avar_f x) bs) = p_sel (avar_f x) bs"

fun open_rec_typ :: "nat \<Rightarrow> nat \<Rightarrow> pd_type \<Rightarrow> pd_type" and open_rec_dec :: "nat \<Rightarrow> nat \<Rightarrow> dec \<Rightarrow> dec" where
  "open_rec_typ k u (typ_top) = typ_top"
| "open_rec_typ k u (typ_bot) = typ_bot"
| "open_rec_typ k u (typ_rcd D) = (typ_rcd (open_rec_dec k u D))"
| "open_rec_typ k u (typ_and T1 T2) = (typ_and (open_rec_typ k u T1) (open_rec_typ k u T2))"
| "open_rec_typ k u (typ_path p L) = (typ_path (open_rec_path k u p) L)"
| "open_rec_typ k u (typ_bnd T0) = (typ_bnd (open_rec_typ (Suc k) u T0))"
| "open_rec_typ k u (typ_all T1 T2) = (typ_all (open_rec_typ k u T1) (open_rec_typ (Suc k) u T2))"
| "open_rec_typ k u (typ_sngl p) = (typ_sngl (open_rec_path k u p))"
| "open_rec_dec k u (dec_typ A T U) = (dec_typ A (open_rec_typ k u T) (open_rec_typ k u U))"
| "open_rec_dec k u (dec_trm a T) = (dec_trm a (open_rec_typ k u T))"

fun open_rec_trm :: "nat \<Rightarrow> nat \<Rightarrow> trm \<Rightarrow> trm" and open_rec_val :: "nat \<Rightarrow> nat \<Rightarrow> val \<Rightarrow> val" and open_rec_def :: "nat \<Rightarrow> nat \<Rightarrow> pd_def \<Rightarrow> pd_def" and open_rec_defs :: "nat \<Rightarrow> nat \<Rightarrow> defs \<Rightarrow> defs" and open_rec_defrhs :: "nat \<Rightarrow> nat \<Rightarrow> def_rhs \<Rightarrow> def_rhs" where
  "open_rec_trm k u (trm_val v) = (trm_val (open_rec_val k u v))"
| "open_rec_trm k u (trm_app p q) = (trm_app (open_rec_path k u p) (open_rec_path k u q))"
| "open_rec_trm k u (trm_let t1 t2) = (trm_let (open_rec_trm k u t1) (open_rec_trm (Suc k) u t2))"
| "open_rec_trm k u (trm_path p) = (trm_path (open_rec_path k u p))"
| "open_rec_val k u (val_new T ds) = (val_new (open_rec_typ (Suc k) u T) (open_rec_defs (Suc k) u ds))"
| "open_rec_val k u (val_lambda T e) = (val_lambda (open_rec_typ k u T) (open_rec_trm (Suc k) u e))"
| "open_rec_def k u (def_typ A T) = (def_typ A (open_rec_typ k u T))"
| "open_rec_def k u (def_trm a t) = (def_trm a (open_rec_defrhs k u t))"
| "open_rec_defs k u (defs_nil) = defs_nil"
| "open_rec_defs k u (defs_cons ds0 d) = (defs_cons (open_rec_defs k u ds0) (open_rec_def k u d))"
| "open_rec_defrhs k u (defp p) = (defp (open_rec_path k u p))"
| "open_rec_defrhs k u (defv v) = (defv (open_rec_val k u v))"

fun open_rec_typ_p :: "nat \<Rightarrow> path \<Rightarrow> pd_type \<Rightarrow> pd_type" and open_rec_dec_p :: "nat \<Rightarrow> path \<Rightarrow> dec \<Rightarrow> dec" where
  "open_rec_typ_p k u (typ_top) = typ_top"
| "open_rec_typ_p k u (typ_bot) = typ_bot"
| "open_rec_typ_p k u (typ_rcd D) = (typ_rcd (open_rec_dec_p k u D))"
| "open_rec_typ_p k u (typ_and T1 T2) = (typ_and (open_rec_typ_p k u T1) (open_rec_typ_p k u T2))"
| "open_rec_typ_p k u (typ_path p L) = (typ_path (open_rec_path_p k u p) L)"
| "open_rec_typ_p k u (typ_bnd T0) = (typ_bnd (open_rec_typ_p (Suc k) u T0))"
| "open_rec_typ_p k u (typ_all T1 T2) = (typ_all (open_rec_typ_p k u T1) (open_rec_typ_p (Suc k) u T2))"
| "open_rec_typ_p k u (typ_sngl p) = (typ_sngl (open_rec_path_p k u p))"
| "open_rec_dec_p k u (dec_typ A T U) = (dec_typ A (open_rec_typ_p k u T) (open_rec_typ_p k u U))"
| "open_rec_dec_p k u (dec_trm a T) = (dec_trm a (open_rec_typ_p k u T))"

fun open_rec_trm_p :: "nat \<Rightarrow> path \<Rightarrow> trm \<Rightarrow> trm" and open_rec_val_p :: "nat \<Rightarrow> path \<Rightarrow> val \<Rightarrow> val" and open_rec_def_p :: "nat \<Rightarrow> path \<Rightarrow> pd_def \<Rightarrow> pd_def" and open_rec_defs_p :: "nat \<Rightarrow> path \<Rightarrow> defs \<Rightarrow> defs" and open_rec_defrhs_p :: "nat \<Rightarrow> path \<Rightarrow> def_rhs \<Rightarrow> def_rhs" where
  "open_rec_trm_p k u (trm_val v) = (trm_val (open_rec_val_p k u v))"
| "open_rec_trm_p k u (trm_app p q) = (trm_app (open_rec_path_p k u p) (open_rec_path_p k u q))"
| "open_rec_trm_p k u (trm_let t1 t2) = (trm_let (open_rec_trm_p k u t1) (open_rec_trm_p (Suc k) u t2))"
| "open_rec_trm_p k u (trm_path p) = (trm_path (open_rec_path_p k u p))"
| "open_rec_val_p k u (val_new T ds) = (val_new (open_rec_typ_p (Suc k) u T) (open_rec_defs_p (Suc k) u ds))"
| "open_rec_val_p k u (val_lambda T e) = (val_lambda (open_rec_typ_p k u T) (open_rec_trm_p (Suc k) u e))"
| "open_rec_def_p k u (def_typ L T) = (def_typ L (open_rec_typ_p k u T))"
| "open_rec_def_p k u (def_trm a t) = (def_trm a (open_rec_defrhs_p k u t))"
| "open_rec_defs_p k u (defs_nil) = defs_nil"
| "open_rec_defs_p k u (defs_cons ds0 d) = (defs_cons (open_rec_defs_p k u ds0) (open_rec_def_p k u d))"
| "open_rec_defrhs_p k u (defp p) = (defp (open_rec_path_p k u p))"
| "open_rec_defrhs_p k u (defv v) = (defv (open_rec_val_p k u v))"

fun tight_bounds :: "pd_type \<Rightarrow> bool" and tight_bounds_dec :: "dec \<Rightarrow> bool" where
  "tight_bounds (typ_rcd D) = (tight_bounds_dec D)"
| "tight_bounds (typ_and U V) = ((tight_bounds U) \<and> (tight_bounds V))"
| "tight_bounds (typ_bnd U) = (tight_bounds U)"
| "tight_bounds (_) = True"
| "tight_bounds_dec (dec_typ _ T U) = (T = U)"
| "tight_bounds_dec (dec_trm _ T) = (tight_bounds T)"
abbreviation open_typ where "open_typ u t \<equiv> open_rec_typ 0 u t"
abbreviation open_trm where "open_trm u e \<equiv> open_rec_trm 0 u e"
abbreviation open_defs where "open_defs u l \<equiv> open_rec_defs 0 u l"
abbreviation open_typ_p where "open_typ_p u t \<equiv> open_rec_typ_p 0 u t"
abbreviation open_trm_p where "open_trm_p u t \<equiv> open_rec_trm_p 0 u t"
abbreviation open_defs_p where "open_defs_p u l \<equiv> open_rec_defs_p 0 u l"
abbreviation open_defrhs_p where "open_defrhs_p u t \<equiv> open_rec_defrhs_p 0 u t"

inductive repl_typ :: "path \<Rightarrow> path \<Rightarrow> pd_type \<Rightarrow> pd_type \<Rightarrow> bool" and repl_dec :: "path \<Rightarrow> path \<Rightarrow> dec \<Rightarrow> dec \<Rightarrow> bool" where
  rrcd: "(repl_dec p q D1 D2) \<Longrightarrow> repl_typ p q (typ_rcd D1) (typ_rcd D2)"
| rand1: "(repl_typ p q T1 T2) \<Longrightarrow> repl_typ p q (typ_and T1 U) (typ_and T2 U)"
| rand2: "(repl_typ p q T1 T2) \<Longrightarrow> repl_typ p q (typ_and U T1) (typ_and U T2)"
| rpath: "repl_typ p q (typ_path (sel_fields p bs) A) (typ_path (sel_fields q bs) A)"
| rbnd: "(repl_typ p q T1 T2) \<Longrightarrow> repl_typ p q (typ_bnd T1) (typ_bnd T2)"
| rall1: "(repl_typ p q T1 T2) \<Longrightarrow> repl_typ p q (typ_all T1 U) (typ_all T2 U)"
| rall2: "(repl_typ p q T1 T2) \<Longrightarrow> repl_typ p q (typ_all U T1) (typ_all U T2)"
| rsngl: "repl_typ p q (typ_sngl (sel_fields p bs)) (typ_sngl (sel_fields q bs))"
| rdtyp1: "(repl_typ p q T1 T2) \<Longrightarrow> repl_dec p q (dec_typ A T1 U) (dec_typ A T2 U)"
| rdtyp2: "(repl_typ p q T1 T2) \<Longrightarrow> repl_dec p q (dec_typ A U T1) (dec_typ A U T2)"
| rdtrm: "(repl_typ p q T1 T2) \<Longrightarrow> repl_dec p q (dec_trm a T1) (dec_trm a T2)"


inductive record_dec :: "dec \<Rightarrow> bool" and record_typ :: "pd_type \<Rightarrow> label fset \<Rightarrow> bool" and inert_typ :: "pd_type \<Rightarrow> bool" where
  rd_typ: "record_dec (dec_typ A T T)"
| rd_trm: "(inert_typ T) \<Longrightarrow> record_dec (dec_trm a T)"
| rd_trm_sngl: "record_dec (dec_trm a (typ_sngl p))"
| rt_one: "(record_dec D) \<Longrightarrow> (l = (label_of_dec D)) \<Longrightarrow> record_typ (typ_rcd D) {|l|}"
| rt_cons: "(record_typ T ls) \<Longrightarrow> (record_dec D) \<Longrightarrow> (l = (label_of_dec D)) \<Longrightarrow> (l |\<notin>| ls) \<Longrightarrow> record_typ (typ_and T (typ_rcd D)) (ls |\<union>| {|l|})"
| inert_typ_all: "inert_typ (typ_all S T)"
| inert_typ_bnd: "(record_typ T ls) \<Longrightarrow> inert_typ (typ_bnd T)"


inductive inert :: "ctx \<Rightarrow> bool" where
  inert_empty: "inert []"
| inert_push: "(inert G) \<Longrightarrow> (inert_typ T) \<Longrightarrow> (x |\<notin>| (ctx_dom G)) \<Longrightarrow> inert ([(x, T)] @ G)"


inductive ty_trm :: "ctx \<Rightarrow> trm \<Rightarrow> pd_type \<Rightarrow> bool" and ty_def :: "nat \<Rightarrow> fields \<Rightarrow> ctx \<Rightarrow> pd_def \<Rightarrow> dec \<Rightarrow> bool" and ty_defs :: "nat \<Rightarrow> fields \<Rightarrow> ctx \<Rightarrow> defs \<Rightarrow> pd_type \<Rightarrow> bool" and subtyp :: "ctx \<Rightarrow> pd_type \<Rightarrow> pd_type \<Rightarrow> bool" where
  ty_var: "(binds x T G) \<Longrightarrow> ty_trm G (trm_path (p_sel (avar_f x) [])) T"
| ty_all_intro: "(\<forall>z. (z |\<notin>| L) \<longrightarrow> (ty_trm ([(z, T)] @ G) (open_trm z t) (open_typ z U))) \<Longrightarrow> ty_trm G (trm_val (val_lambda T t)) (typ_all T U)"
| ty_all_elim: "(ty_trm G (trm_path p) (typ_all S T)) \<Longrightarrow> (ty_trm G (trm_path q) S) \<Longrightarrow> ty_trm G (trm_app p q) (open_typ_p q T)"
| ty_new_intro: "(\<forall>z. (z |\<notin>| L) \<longrightarrow> (ty_defs z [] ([(z, (open_typ z T))] @ G) (open_defs z ds) (open_typ z T))) \<Longrightarrow> ty_trm G (trm_val (val_new T ds)) (typ_bnd T)"
| ty_new_elim: "(ty_trm G (trm_path p) (typ_rcd (dec_trm a T))) \<Longrightarrow> ty_trm G (trm_path (sel_field p a)) T"
| ty_rcd_intro: "(ty_trm G (trm_path (sel_field p a)) T) \<Longrightarrow> ty_trm G (trm_path p) (typ_rcd (dec_trm a T))"
| ty_let: "(ty_trm G t T) \<Longrightarrow> (\<forall>x. (x |\<notin>| L) \<longrightarrow> (ty_trm ([(x, T)] @ G) (open_trm x u) U)) \<Longrightarrow> ty_trm G (trm_let t u) U"
| ty_sngl: "(ty_trm G (trm_path p) (typ_sngl q)) \<Longrightarrow> (ty_trm G (trm_path q) T) \<Longrightarrow> ty_trm G (trm_path p) T"
| ty_path_elim: "(ty_trm G (trm_path p) (typ_sngl q)) \<Longrightarrow> (ty_trm G (trm_path (sel_field q a)) T) \<Longrightarrow> ty_trm G (trm_path (sel_field p a)) (typ_sngl (sel_field q a))"
| ty_rec_intro: "(ty_trm G (trm_path p) (open_typ_p p T)) \<Longrightarrow> ty_trm G (trm_path p) (typ_bnd T)"
| ty_rec_elim: "(ty_trm G (trm_path p) (typ_bnd T)) \<Longrightarrow> ty_trm G (trm_path p) (open_typ_p p T)"
| ty_and_intro: "(ty_trm G (trm_path p) T) \<Longrightarrow> (ty_trm G (trm_path p) U) \<Longrightarrow> ty_trm G (trm_path p) (typ_and T U)"
| ty_sub: "(ty_trm G t T) \<Longrightarrow> (subtyp G T U) \<Longrightarrow> ty_trm G t U"
| ty_def_typ: "ty_def x bs G (def_typ A T) (dec_typ A T T)"
| ty_def_all: "(ty_trm G (trm_val (val_lambda T t)) (typ_all U V)) \<Longrightarrow> ty_def x bs G (def_trm b (defv (val_lambda T t))) (dec_trm b (typ_all U V))"
| ty_def_new: "(p = (p_sel (avar_f x) bs)) \<Longrightarrow> (tight_bounds (typ_bnd T)) \<Longrightarrow> (ty_defs x (b # bs) G (open_defs_p (sel_field p b) ds) (open_typ_p (sel_field p b) T)) \<Longrightarrow> ty_def x bs G (def_trm b (defv (val_new T ds))) (dec_trm b (typ_bnd T))"
| ty_def_path: "(ty_trm G (trm_path q) T) \<Longrightarrow> ty_def x bs G (def_trm b (defp q)) (dec_trm b (typ_sngl q))"
| ty_defs_one: "(ty_def x bs G d D) \<Longrightarrow> ty_defs x bs G (defs_cons defs_nil d) (typ_rcd D)"
| ty_defs_cons: "(ty_defs x bs G ds T) \<Longrightarrow> (ty_def x bs G d D) \<Longrightarrow> (defs_hasnt ds (label_of_def d)) \<Longrightarrow> ty_defs x bs G (defs_cons ds d) (typ_and T (typ_rcd D))"
| subtyp_top: "subtyp G T typ_top"
| subtyp_bot: "subtyp G typ_bot T"
| subtyp_refl: "subtyp G T T"
| subtyp_trans: "(subtyp G S T) \<Longrightarrow> (subtyp G T U) \<Longrightarrow> subtyp G S U"
| subtyp_and11: "subtyp G (typ_and T U) T"
| subtyp_and12: "subtyp G (typ_and T U) U"
| subtyp_and2: "(subtyp G S T) \<Longrightarrow> (subtyp G S U) \<Longrightarrow> subtyp G S (typ_and T U)"
| subtyp_fld: "(subtyp G T U) \<Longrightarrow> subtyp G (typ_rcd (dec_trm a T)) (typ_rcd (dec_trm a U))"
| subtyp_typ: "(subtyp G S2 S1) \<Longrightarrow> (subtyp G T1 T2) \<Longrightarrow> subtyp G (typ_rcd (dec_typ A S1 T1)) (typ_rcd (dec_typ A S2 T2))"
| subtyp_sngl_pq: "(ty_trm G (trm_path p) (typ_sngl q)) \<Longrightarrow> (ty_trm G (trm_path q) U) \<Longrightarrow> (repl_typ p q T T') \<Longrightarrow> subtyp G T T'"
| subtyp_sngl_qp: "(ty_trm G (trm_path p) (typ_sngl q)) \<Longrightarrow> (ty_trm G (trm_path q) U) \<Longrightarrow> (repl_typ q p T T') \<Longrightarrow> subtyp G T T'"
| subtyp_sel2: "(ty_trm G (trm_path p) (typ_rcd (dec_typ A S T))) \<Longrightarrow> subtyp G S (typ_path p A)"
| subtyp_sel1: "(ty_trm G (trm_path p) (typ_rcd (dec_typ A S T))) \<Longrightarrow> subtyp G (typ_path p A) T"
| subtyp_all: "(subtyp G S2 S1) \<Longrightarrow> (\<forall>x. (x |\<notin>| L) \<longrightarrow> (subtyp ([(x, S2)] @ G) (open_typ x T1) (open_typ x T2))) \<Longrightarrow> subtyp G (typ_all S1 T1) (typ_all S2 T2)"


inductive well_typed :: "ctx \<Rightarrow> sta \<Rightarrow> bool" where
  well_typed_empty: "well_typed [] []"
| well_typed_push: "(well_typed G store) \<Longrightarrow> (x |\<notin>| (ctx_dom G)) \<Longrightarrow> (x |\<notin>| (ctx_dom store)) \<Longrightarrow> (ty_trm G (trm_val v) T) \<Longrightarrow> well_typed ([(x, T)] @ G) ([(x, v)] @ store)"


inductive lookup_step :: "sta \<Rightarrow> def_rhs \<Rightarrow> def_rhs \<Rightarrow> bool" where
  lookup_var: "(binds x v store) \<Longrightarrow> lookup_step store (defp (p_sel (avar_f x) [])) (defv v)"
| lookup_sel_p: "(lookup_step store (defp p) (defp q)) \<Longrightarrow> lookup_step store (defp (sel_field p a)) (defp (sel_field q a))"
| lookup_sel_v: "(lookup_step store (defp p) (defv (val_new T ds))) \<Longrightarrow> (defs_has ds (def_trm a t)) \<Longrightarrow> lookup_step store (defp (sel_field p a)) (open_defrhs_p p t)"


inductive red :: "(sta \<times> trm) \<Rightarrow> (sta \<times> trm) \<Rightarrow> bool" where
  red_app: "(star (lookup_step store) (defp q) (defv (val_lambda T t))) \<Longrightarrow> red (store, (trm_app q p)) (store, (open_trm_p p t))"
| red_let_val: "(x |\<notin>| (ctx_dom store)) \<Longrightarrow> red (store, (trm_let (trm_val v) t)) (([(x, v)] @ store), (open_trm x t))"
| red_let_path: "red (store, (trm_let (trm_path p) t)) (store, (open_trm_p p t))"
| red_let_tgt: "(red (store, t0) (st', t0')) \<Longrightarrow> red (store, (trm_let t0 t)) (st', (trm_let t0' t))"


inductive norm_form :: "trm \<Rightarrow> bool" where
  nf_path: "norm_form (trm_path p)"
| nf_val: "norm_form (trm_val v)"


inductive precise_flow :: "ctx \<Rightarrow> path \<Rightarrow> pd_type \<Rightarrow> pd_type \<Rightarrow> bool" where
  pf_bind: "(ok G) \<Longrightarrow> (binds x T G) \<Longrightarrow> precise_flow G (p_sel (avar_f x) []) T T"
| pf_fld: "(precise_flow G p T (typ_rcd (dec_trm a U))) \<Longrightarrow> precise_flow G (sel_field p a) U U"
| pf_open: "(precise_flow G p T (typ_bnd U)) \<Longrightarrow> precise_flow G p T (open_typ_p p U)"
| pf_and1: "(precise_flow G p T (typ_and U1 U2)) \<Longrightarrow> precise_flow G p T U1"
| pf_and2: "(precise_flow G p T (typ_and U1 U2)) \<Longrightarrow> precise_flow G p T U2"


inductive precise_typing2 :: "ctx \<Rightarrow> path \<Rightarrow> pd_type \<Rightarrow> bool" where
  pt2: "(precise_flow G p T U) \<Longrightarrow> precise_typing2 G p U"
| pt2_sngl_trans: "(precise_typing2 G p (typ_sngl q)) \<Longrightarrow> (precise_typing2 G (sel_field q a) U) \<Longrightarrow> precise_typing2 G (sel_field p a) (typ_sngl (sel_field q a))"


inductive wf :: "ctx \<Rightarrow> bool" where
  wfe_empty: "wf []"
| wfe_push: "(wf G) \<Longrightarrow> (x |\<notin>| (ctx_dom G)) \<Longrightarrow> (\<forall>bs q. (precise_flow ([(x, T)] @ G) (p_sel (avar_f x) bs) (typ_sngl q) (typ_sngl q)) \<longrightarrow> (Ex (\<lambda>U. (precise_typing2 ([(x, T)] @ G) q U)))) \<Longrightarrow> wf ([(x, T)] @ G)"


abbreviation diverges where "diverges c \<equiv> infseq red c"

theorem safety:
 "ty_trm [] t T \<Longrightarrow>
  diverges ([],t) \<or> (\<exists>s u g. star red ([],t) (s,u) \<and> norm_form u \<and>
    ty_trm g u T \<and> well_typed g s \<and> wf g \<and> inert g)"
 sorry
end
