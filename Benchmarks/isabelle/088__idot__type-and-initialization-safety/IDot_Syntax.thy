theory IDot_Syntax
  imports Main "HOL-Library.FSet"
begin

typedecl typ_label
typedecl trm_label

datatype avar = avar_b nat | avar_f nat
datatype label = label_typ typ_label | label_trm trm_label
datatype init_typ = committed | free | unspecified
type_synonym inits = "init_typ list"

datatype itype =
  typ_top | typ_bot | typ_rcd dec | typ_and itype itype
| typ_sel avar typ_label | typ_bnd itype | typ_all itype itype
| typ_con typs inits itype
and typs = typs_nil | typs_cons itype typs
and dec = dec_typ typ_label itype itype | dec_trm trm_label itype itype

datatype idef = def_typ typ_label itype | def_trm trm_label
type_synonym defs = "idef list"
datatype trm =
  trm_var avar | trm_sel avar trm_label | trm_app avar avar
| trm_let itype trm trm | trm_lit itype lit trm
| trm_asn avar trm_label avar | trm_new avar "avar list"
and lit = lit_fun itype trm | lit_con typs inits itype defs trm

datatype heap_def = heap_def_typ typ_label itype | heap_def_trm trm_label "nat option"
type_synonym heap_defs = "heap_def list"
datatype item = item_obj itype heap_defs | item_lit lit
datatype frame = frame_let trm | frame_ret nat

type_synonym 'a env = "(nat \<times> 'a) list"
type_synonym ctx = "itype env"
type_synonym init_ctx = "init_typ env"
type_synonym heap = "item env"
type_synonym stack = "frame list"
type_synonym config = "(trm \<times> stack) \<times> heap"

abbreviation binds where "binds x a g \<equiv> map_of g x = Some a"
abbreviation env_dom where "env_dom g \<equiv> fset_of_list (map fst g)"
abbreviation cfg where "cfg t s h \<equiv> ((t,s),h)"

fun open_avar where
  "open_avar k u (avar_b i) = (if k = i then avar_f u else avar_b i)"
| "open_avar k u (avar_f x) = avar_f x"

fun fv_avar where
  "fv_avar (avar_b i) = {||}"
| "fv_avar (avar_f x) = {|x|}"

inductive vars_of_avars :: "nat list \<Rightarrow> avar list \<Rightarrow> bool" where
  vars_of_avars_nil: "vars_of_avars [] []"
| vars_of_avars_cons: "vars_of_avars vs avs \<Longrightarrow> vars_of_avars (x # vs) (avar_f x # avs)"

fun typs_to_list where "typs_to_list typs_nil = []" | "typs_to_list (typs_cons t ts) = t # typs_to_list ts"

fun open_rec_typ and open_rec_typs and open_rec_dec where
  "open_rec_typ k u typ_top = typ_top"
| "open_rec_typ k u typ_bot = typ_bot"
| "open_rec_typ k u (typ_rcd d) = typ_rcd (open_rec_dec k u d)"
| "open_rec_typ k u (typ_and a b) = typ_and (open_rec_typ k u a) (open_rec_typ k u b)"
| "open_rec_typ k u (typ_sel a l) = typ_sel (open_avar k u a) l"
| "open_rec_typ k u (typ_bnd t) = typ_bnd (open_rec_typ (Suc k) u t)"
| "open_rec_typ k u (typ_all a b) = typ_all (open_rec_typ k u a) (open_rec_typ (Suc k) u b)"
| "open_rec_typ k u (typ_con ts is t) = typ_con (open_rec_typs k u ts) is (open_rec_typ (Suc (length (typs_to_list ts)) + k) u t)"
| "open_rec_typs k u typs_nil = typs_nil"
| "open_rec_typs k u (typs_cons t ts) = typs_cons (open_rec_typ k u t) (open_rec_typs k u ts)"
| "open_rec_dec k u (dec_typ l a b) = dec_typ l (open_rec_typ k u a) (open_rec_typ k u b)"
| "open_rec_dec k u (dec_trm l a b) = dec_trm l (open_rec_typ k u a) (open_rec_typ k u b)"

fun fv_typ and fv_typs and fv_dec where
  "fv_typ typ_top = {||}"
| "fv_typ typ_bot = {||}"
| "fv_typ (typ_rcd d) = fv_dec d"
| "fv_typ (typ_and a b) = fv_typ a |\<union>| fv_typ b"
| "fv_typ (typ_sel a l) = fv_avar a"
| "fv_typ (typ_bnd t) = fv_typ t"
| "fv_typ (typ_all a b) = fv_typ a |\<union>| fv_typ b"
| "fv_typ (typ_con ts is t) = fv_typs ts |\<union>| fv_typ t"
| "fv_typs typs_nil = {||}"
| "fv_typs (typs_cons t ts) = fv_typ t |\<union>| fv_typs ts"
| "fv_dec (dec_typ l a b) = fv_typ a |\<union>| fv_typ b"
| "fv_dec (dec_trm l a b) = fv_typ a |\<union>| fv_typ b"

fun open_rec_def where
  "open_rec_def k u (def_typ l t) = def_typ l (open_rec_typ k u t)"
| "open_rec_def k u (def_trm l) = def_trm l"

fun open_rec_trm and open_rec_lit where
  "open_rec_trm k u (trm_var a) = trm_var (open_avar k u a)"
| "open_rec_trm k u (trm_sel a l) = trm_sel (open_avar k u a) l"
| "open_rec_trm k u (trm_app a b) = trm_app (open_avar k u a) (open_avar k u b)"
| "open_rec_trm k u (trm_let t a b) = trm_let (open_rec_typ k u t) (open_rec_trm k u a) (open_rec_trm (Suc k) u b)"
| "open_rec_trm k u (trm_lit t l a) = trm_lit (open_rec_typ k u t) (open_rec_lit k u l) (open_rec_trm (Suc k) u a)"
| "open_rec_trm k u (trm_asn a l b) = trm_asn (open_avar k u a) l (open_avar k u b)"
| "open_rec_trm k u (trm_new a avs) = trm_new (open_avar k u a) (map (open_avar k u) avs)"
| "open_rec_lit k u (lit_fun t a) = lit_fun (open_rec_typ k u t) (open_rec_trm (Suc k) u a)"
| "open_rec_lit k u (lit_con ts is t ds a) =
    (let j = Suc (length (typs_to_list ts)) + k in
       lit_con (open_rec_typs k u ts) is (open_rec_typ j u t) (map (open_rec_def j u) ds) (open_rec_trm j u a))"

fun open_rec_vars where
  "open_rec_vars opn k [] x = x"
| "open_rec_vars opn k (y # ys) x = open_rec_vars opn (Suc k) ys (opn k y x)"

fun fv_def where "fv_def (def_typ l t) = fv_typ t" | "fv_def (def_trm l) = {||}"
fun dec_label where "dec_label (dec_typ l a b) = label_typ l" | "dec_label (dec_trm l a b) = label_trm l"
fun def_label where "def_label (def_typ l t) = label_typ l" | "def_label (def_trm l) = label_trm l"
fun heap_def_label where "heap_def_label (heap_def_typ l t) = label_typ l" | "heap_def_label (heap_def_trm l x) = label_trm l"

fun get_labeld_list where
  "get_labeld_list lab l [] = None"
| "get_labeld_list lab l (d # ds) = (if lab d = l then Some d else get_labeld_list lab l ds)"

abbreviation labels_has where "labels_has lab ds d \<equiv> get_labeld_list lab (lab d) ds = Some d"
abbreviation labels_hasnt where "labels_hasnt lab ds l \<equiv> get_labeld_list lab l ds = None"

fun heap_def_of_def where
  "heap_def_of_def (def_typ l t) = heap_def_typ l t"
| "heap_def_of_def (def_trm l) = heap_def_trm l None"
definition heap_defs_of_defs where "heap_defs_of_defs ds = map heap_def_of_def ds"

fun open_rec_heap_def where
  "open_rec_heap_def k u (heap_def_typ l t) = heap_def_typ l (open_rec_typ k u t)"
| "open_rec_heap_def k u (heap_def_trm l x) = heap_def_trm l x"

end
