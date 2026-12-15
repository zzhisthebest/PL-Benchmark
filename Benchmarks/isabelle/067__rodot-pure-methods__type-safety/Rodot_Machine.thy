theory Rodot_Machine
  imports Rodot_Syntax
begin
datatype item = item_obj defs | item_fun trm
datatype frame = frame_let trm
datatype stack = stack_nil | stack_cons frame stack
type_synonym 'a env = "(var \<times> 'a) list"
type_synonym heap = "item env"
type_synonym renv = "var env"
datatype config = config_mk trm stack heap renv "var fset"
definition binds where "binds x v e = (map_of e x = Some v)"
definition dom_env where "dom_env e = fset_of_list (map fst e)"
fun fv_values where "fv_values f [] = {||}" | "fv_values f ((x,v)#xs) = f v |\<union>| fv_values f xs"
fun fv_item where "fv_item (item_obj ds) = fv_defs ds" | "fv_item (item_fun t) = fv_trm t"
fun frame_fv where "frame_fv (frame_let t) = fv_trm t"
fun stack_fv where "stack_fv stack_nil = {||}" | "stack_fv (stack_cons fr fs) = frame_fv fr |\<union>| stack_fv fs"
fun fv_config where "fv_config (config_mk t fs h e lv) = fv_trm t |\<union>| stack_fv fs |\<union>| dom_env h |\<union>| fv_values fv_item h |\<union>| dom_env e |\<union>| fv_values (\<lambda>x. {|x|}) e |\<union>| lv"
definition fresh_in_config where "fresh_in_config xs c = (distinct xs \<and> set xs \<inter> fset (fv_config c) = {})"
fun get_def where "get_def l defs_nil = None" | "get_def l (defs_cons ds d) = (if def_label d=l then Some d else get_def l ds)"
definition defs_has where "defs_has ds d = (get_def (def_label d) ds = Some d)"
definition defs_hasnt where "defs_hasnt ds l = (get_def l ds = None)"
fun deref_avar where "deref_avar [] a = a" | "deref_avar ((w,y)#e) a = deref_avar e (subst_avar w y a)"
fun deref_def where "deref_def e (def_fld l x) = def_fld l (deref_avar e x)" | "deref_def e (def_met l t) = def_met l t" | "deref_def e (def_typ l t) = def_typ l t"
fun deref_defs where "deref_defs e defs_nil = defs_nil" | "deref_defs e (defs_cons ds d) = defs_cons (deref_defs e ds) (deref_def e d)"
inductive defs_update where
  "defs_update (defs_cons ds (def_fld a t)) a x (defs_cons ds (def_fld a (avar_f x)))"
| "defs_update ds a x ds' \<Longrightarrow> def_label d \<noteq> label_fld a \<Longrightarrow> defs_update (defs_cons ds d) a x (defs_cons ds' d)"
definition heap_update where "heap_update h x a y h' = (distinct (map fst h) \<and> distinct (map fst h') \<and> dom_env h = dom_env h' \<and>
  (\<forall>z v. z \<noteq> x \<longrightarrow> binds z v h \<longrightarrow> binds z v h') \<and> (\<exists>ds ds'. binds x (item_obj ds) h \<and> defs_update ds a y ds' \<and> binds x (item_obj ds') h'))"
inductive red where
red_read: "fresh_in_config [v] (config_mk (trm_read (avar_f w) m) (fs) (h) (e) (lv)) \<Longrightarrow> binds w y e \<Longrightarrow> binds y (item_obj ds) h \<Longrightarrow> defs_has ds (def_fld m (avar_f a)) \<Longrightarrow> red (config_mk (trm_read (avar_f w) m) (fs) (h) (e) (lv)) (config_mk (trm_var (avar_f v)) (fs) (h) ((v,a)#e) (fv_config (config_mk (trm_read (avar_f w) m) (fs) (h) (e) (lv))))"
| red_write: "heap_update h y m a h' \<Longrightarrow> binds w y e \<Longrightarrow> binds v a e \<Longrightarrow> red (config_mk (trm_write (avar_f w) m (avar_f v)) (fs) (h) (e) (lv)) (config_mk (trm_var (avar_f v)) (fs) (h') (e) (fv_config (config_mk (trm_write (avar_f w) m (avar_f v)) (fs) (h) (e) (lv))))"
| red_call: "binds y (item_obj ds) h \<Longrightarrow> defs_has ds (def_met m t) \<Longrightarrow> binds w y e \<Longrightarrow> red (config_mk (trm_call (avar_f w) m (avar_f v)) (fs) (h) (e) (lv)) (config_mk (open_rec_trm 0 v (open_rec_trm 1 w t)) (fs) (h) (e) (fv_config (config_mk (trm_call (avar_f w) m (avar_f v)) (fs) (h) (e) (lv))))"
| red_apply: "binds y (item_fun t) h \<Longrightarrow> binds w y e \<Longrightarrow> red (config_mk (trm_apply (avar_f w) (avar_f v)) (fs) (h) (e) (lv)) (config_mk (open_rec_trm 0 v t) (fs) (h) (e) (fv_config (config_mk (trm_apply (avar_f w) (avar_f v)) (fs) (h) (e) (lv))))"
| red_let_fun: "fresh_in_config [y,w] (config_mk (trm_lit (lit_fun a t) b) (fs) (h) (e) (lv)) \<Longrightarrow> y \<noteq> w \<Longrightarrow> red (config_mk (trm_lit (lit_fun a t) b) (fs) (h) (e) (lv)) (config_mk (open_rec_trm 0 w b) (fs) ((y,item_fun t)#h) ((w,y)#e) (fv_config (config_mk (trm_lit (lit_fun a t) b) (fs) (h) (e) (lv))))"
| red_let_obj: "fresh_in_config [y,w] (config_mk (trm_lit (lit_obj a ds) t) (fs) (h) (e) (lv)) \<Longrightarrow> w \<noteq> y \<Longrightarrow> red (config_mk (trm_lit (lit_obj a ds) t) (fs) (h) (e) (lv)) (config_mk (open_rec_trm 0 w t) (fs) ((y,item_obj (deref_defs ((w,y)#e) (open_rec_defs 0 w ds)))#h) ((w,y)#e) (fv_config (config_mk (trm_lit (lit_obj a ds) t) (fs) (h) (e) (lv))))"
| red_let_var: "red (config_mk (trm_var (avar_f x)) (stack_cons (frame_let t) fs) (h) (e) (lv)) (config_mk (open_rec_trm 0 x t) (fs) (h) (e) (fv_config (config_mk (trm_var (avar_f x)) (stack_cons (frame_let t) fs) (h) (e) (lv))))"
| red_let_push: "red (config_mk (trm_let t b) (fs) (h) (e) (lv)) (config_mk (t) (stack_cons (frame_let b) fs) (h) (e) (fv_config (config_mk (trm_let t b) (fs) (h) (e) (lv))))"
inductive answer where "answer (config_mk (trm_var (avar_f x)) stack_nil h e lv)"
inductive red_closure :: "config \<Rightarrow> nat \<Rightarrow> config \<Rightarrow> bool" where
  "red_closure c 0 c" | "red_closure c n d \<Longrightarrow> red d f \<Longrightarrow> red_closure c (Suc n) f"
end
