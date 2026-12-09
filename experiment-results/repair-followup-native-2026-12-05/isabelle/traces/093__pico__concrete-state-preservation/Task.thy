theory Task
  imports Pico_Bigstep
begin
inductive reachable_abs where
  "l < length h \<Longrightarrow> reachable_abs ct h l l"
| "l1 < length h \<Longrightarrow> runtime_getObj h l0 = Some (mkObj (mkruntime_type qr c) vs) \<Longrightarrow> gget vs k = Some (Iot l1) \<Longrightarrow>
   sf_mutability_rel ct c k RDM_f \<or> sf_mutability_rel ct c k Imm_f \<Longrightarrow> sf_assignability_rel ct c k RDA \<or> sf_assignability_rel ct c k Final \<Longrightarrow> reachable_abs ct h l0 l1"
| "reachable_abs ct h l0 l1 \<Longrightarrow> reachable_abs ct h l1 l2 \<Longrightarrow> reachable_abs ct h l0 l2"

section \<open>List lookup and inherited fields\<close>

lemma get_some_index:
  "gget xs i = Some x \<longleftrightarrow> i < length xs \<and> xs ! i = x"
  by (auto simp: gget_def split: if_splits)

lemma get_append_old:
  "i < length xs \<Longrightarrow> gget (xs @ ys) i = gget xs i"
  by (simp add: gget_def nth_append)

lemma get_update:
  "gget (update i x xs) j = (if i = j \<and> j < length xs then Some x else gget xs j)"
  by (auto simp: gget_def update_def nth_list_update)

lemma get_list_all2:
  assumes "list_all2 P xs ys" "gget xs i = Some x"
  obtains y where "gget ys i = Some y" "P x y"
  using assms by (auto simp: get_some_index list_all2_conv_all_nth)

lemma get_list_all2D:
  assumes "list_all2 P xs ys" "gget xs i = Some x" "gget ys i = Some y"
  shows "P x y"
  using get_list_all2[OF assms(1,2)] assms(3) by auto

lemma list_all2_getI:
  assumes "length xs = length ys"
    "\<And>i x y. gget xs i = Some x \<Longrightarrow> gget ys i = Some y \<Longrightarrow> P x y"
  shows "list_all2 P xs ys"
  using assms by (fastforce simp: get_some_index list_all2_conv_all_nth)

lemma collect_fields_unique:
  assumes "CollectFields ct c ds" "CollectFields ct c es"
  shows "ds = es"
  using assms
proof (induction arbitrary: es rule: CollectFields.induct)
  case (CF_NotFound ct c)
  from CF_NotFound.prems show ?case
    by (cases rule: CollectFields.cases) (use CF_NotFound.hyps in simp_all)
next
  case (CF_Object ct c d)
  from CF_Object.prems show ?case
    by (cases rule: CollectFields.cases) (use CF_Object.hyps in simp_all)
next
  case (CF_Inherit ct c d p ps own)
  note first = CF_Inherit.hyps
  note IH = CF_Inherit.IH
  from CF_Inherit.prems show ?case
  proof (cases rule: CollectFields.cases)
    case CF_NotFound
    with first show ?thesis by simp
  next
    case CF_Object
    with first show ?thesis by auto
  next
    case (CF_Inherit d' p' ps' own')
    from first CF_Inherit have "ps = ps'"
      by (metis IH option.inject)
    with first CF_Inherit show ?thesis by simp
  qed
qed

lemma collect_fields_parent:
  assumes "parent_lookup ct c = Some d" "CollectFields ct c cs"
  obtains ds where "CollectFields ct d ds" "\<exists>xs. cs = ds @ xs"
  using assms(2,1) by (cases rule: CollectFields.cases)
    (auto simp: parent_lookup_def split: option.splits)

lemma collect_fields_super:
  "base_subtype ct c d \<Longrightarrow> CollectFields ct c cs \<Longrightarrow> \<exists>ds. CollectFields ct d ds"
  by (induction arbitrary: cs rule: base_subtype.induct)
     (meson collect_fields_parent)+

lemma fields_inherited:
  "base_subtype ct c d \<Longrightarrow> CollectFields ct c cs \<Longrightarrow>
   CollectFields ct d ds \<Longrightarrow> \<exists>xs. cs = ds @ xs"
proof (induction arbitrary: cs ds rule: base_subtype.induct)
  case (1 c ct)
  then show ?case using collect_fields_unique by fastforce
next
  case (2 ct c d e)
  then obtain ms where "CollectFields ct d ms" by (meson collect_fields_super)
  then obtain xs ys where "cs = ms @ xs" "ms = ds @ ys" using "2.IH" "2.prems" by blast
  then show ?case by simp
next
  case (3 c ct d)
  obtain ds' where "CollectFields ct d ds'" "\<exists>xs. cs = ds' @ xs"
    using collect_fields_parent[OF "3.hyps"(3) "3.prems"(1)] by blast
  then show ?case using collect_fields_unique[OF "3.prems"(2)] by blast
qed

lemma field_lookup_in_fields:
  assumes "FieldLookup ct d f fd" "base_subtype ct c d" "CollectFields ct c ds"
  shows "gget ds f = Some fd"
proof -
  from assms(1) obtain fs where fields: "CollectFields ct d fs" "gget fs f = Some fd"
    by (cases rule: FieldLookup.cases) auto
  obtain xs where "ds = fs @ xs" using fields_inherited[OF assms(2,3) fields(1)] ..
  moreover have "f < length fs" using fields(2) by (simp add: get_some_index)
  ultimately show ?thesis using fields(2) by (simp add: get_append_old)
qed

section \<open>Runtime types and heap well-formedness\<close>

lemma q_subtype_iff:
  "q_subtype p q \<longleftrightarrow> (p = q \<and> p \<noteq> Lost) \<or> q = RO \<or> p = Bot"
  by (auto elim: q_subtype.cases intro: q_subtype.intros)

lemma qualified_subtype_parts:
  "qualified_type_subtype ct a b \<Longrightarrow>
   base_subtype ct (sctype a) (sctype b) \<and> q_subtype (sqtype a) (sqtype b)"
  by (induction rule: qualified_type_subtype.induct)
     (auto simp: q_subtype_iff intro: base_subtype.intros)

lemma qualifier_context_iff:
  "qualifier_typable_context r q ctx \<longleftrightarrow>
   q = RO \<or> q = Lost \<or> (q = RDM \<and> r = ctx) \<or>
   (q = Mut \<and> r = Mut_r) \<or> (q = Imm \<and> r = Imm_r)"
  by (cases r; cases q; cases ctx)
     (simp_all add: qualifier_typable_context_def vpa_mutability_runtime_def)

lemma context_subtype:
  "q_subtype p q \<Longrightarrow> qualifier_typable_context r p ctx \<Longrightarrow>
   qualifier_typable_context r q ctx"
  by (auto simp: q_subtype_iff qualifier_context_iff)

lemma base_subtype_refl_left:
  "base_subtype ct c d \<Longrightarrow> base_subtype ct c c"
  by (induction rule: base_subtype.induct) (auto intro: base_subtype.intros)

definition value_typed where
  "value_typed ct h ctx v t =
   (case v of Null_a \<Rightarrow> True | Iot k \<Rightarrow> wf_r_typable ct h k t ctx)"

lemma value_typed_null [simp]: "value_typed ct h ctx Null_a t"
  by (simp add: value_typed_def)

lemma value_typed_ref:
  "value_typed ct h ctx (Iot k) t \<longleftrightarrow>
   (\<exists>r vs. gget h k = Some (mkObj r vs) \<and> base_subtype ct (rctype r) (sctype t) \<and>
      qualifier_typable_context (rqtype r) (sqtype t) ctx)"
proof (cases "gget h k")
  case None
  then show ?thesis by (simp add: value_typed_def wf_r_typable_def r_type_def)
next
  case (Some obj)
  then show ?thesis by (cases obj) (simp add: value_typed_def wf_r_typable_def r_type_def)
qed

lemma value_subtype:
  "qualified_type_subtype ct t u \<Longrightarrow> value_typed ct h ctx v t \<Longrightarrow>
   value_typed ct h ctx v u"
  by (cases v) (auto simp: value_typed_ref
      dest: qualified_subtype_parts intro: context_subtype base_subtype.intros)

definition field_value_typed where
  "field_value_typed ct h r v d = value_typed ct h r v
    (Build_qualified_type (vpa_mutability_rec_fld r (mutability (ftype d)))
      (f_base_type (ftype d)))"

lemma wf_obj_fields:
  assumes "gget h k = Some (mkObj r vs)"
  shows "wf_obj ct h k \<longleftrightarrow>
    wf_rtypeuse ct (rqtype r) (rctype r) \<and>
    (\<exists>ds. CollectFields ct (rctype r) ds \<and> list_all2 (field_value_typed ct h (rqtype r)) vs ds)"
proof -
  have qual: "\<And>rr r f. qualifier_typable_heap rr (vpa_mutability_rec_fld r f) =
      qualifier_typable_context rr (vpa_mutability_rec_fld r f) r"
    by (case_tac rr; case_tac r; case_tac f)
       (simp_all add: qualifier_typable_heap_def qualifier_context_iff vpa_mutability_rec_fld_def)
  have field: "\<And>v d. (case v of Null_a \<Rightarrow> True | Iot l \<Rightarrow>
      (case gget h l of None \<Rightarrow> False | Some _ \<Rightarrow>
        (\<exists>r'. r_type h l = Some r' \<and> base_subtype ct (rctype r') (f_base_type (ftype d)) \<and>
          qualifier_typable_heap (rqtype r') (vpa_mutability_rec_fld (rqtype r) (mutability (ftype d)))))) =
      field_value_typed ct h (rqtype r) v d"
    by (case_tac v)
      (auto simp: field_value_typed_def value_typed_def r_type_def wf_r_typable_def qual
        split: option.splits)
  show ?thesis unfolding wf_obj_def assms option.case Obj.sel
    by (auto simp only: field dest: list_all2_lengthD)
qed

lemma wf_heap_obj:
  assumes "wf_heap ct h" "gget h k = Some (mkObj r vs)"
  obtains ds where "wf_rtypeuse ct (rqtype r) (rctype r)" "CollectFields ct (rctype r) ds"
    "list_all2 (field_value_typed ct h (rqtype r)) vs ds"
  using assms unfolding wf_heap_def by (meson get_some_index wf_obj_fields)

lemma wf_heapI:
  assumes "\<And>k r vs. gget h k = Some (mkObj r vs) \<Longrightarrow>
       wf_rtypeuse ct (rqtype r) (rctype r) \<and>
       (\<exists>ds. CollectFields ct (rctype r) ds \<and> list_all2 (field_value_typed ct h (rqtype r)) vs ds)"
  shows "wf_heap ct h"
  unfolding wf_heap_def
proof (intro allI impI)
  fix k assume "k < length h"
  then have "gget h k = Some (mkObj (rt_type (h ! k)) (fields_map (h ! k)))"
    by (simp add: gget_def)
  then show "wf_obj ct h k" using wf_obj_fields assms by blast
qed

section \<open>Heap and environment invariants\<close>

definition heap_preserved where
  "heap_preserved h h' \<longleftrightarrow>
   (\<forall>k r vs. gget h k = Some (mkObj r vs) \<longrightarrow>
     (\<exists>ws. gget h' k = Some (mkObj r ws) \<and> (rqtype r = Imm_r \<longrightarrow> ws = vs)))"

lemma heap_preserved_refl [simp]: "heap_preserved h h"
  by (auto simp: heap_preserved_def)

lemma heap_preserved_trans:
  "heap_preserved h h' \<Longrightarrow> heap_preserved h' h'' \<Longrightarrow> heap_preserved h h''"
  unfolding heap_preserved_def by metis

lemma heap_preserved_append [simp]: "heap_preserved h (h @ xs)"
  unfolding heap_preserved_def
proof (intro allI impI)
  fix k r vs assume obj: "gget h k = Some (mkObj r vs)"
  then have "k < length h" by (simp add: get_some_index)
  then show "\<exists>ws. gget (h @ xs) k = Some (mkObj r ws) \<and> (rqtype r = Imm_r \<longrightarrow> ws = vs)"
    by (intro exI[of _ vs]) (simp add: get_append_old obj)
qed

lemma heap_preserved_type:
  assumes "heap_preserved h h'" "r_type h k = Some r"
  shows "r_type h' k = Some r"
proof -
  obtain vs where "gget h k = Some (mkObj r vs)"
    using assms(2) by (auto simp: r_type_def split: option.splits; metis Obj.collapse)
  then obtain ws where "gget h' k = Some (mkObj r ws)"
    using assms(1) unfolding heap_preserved_def by blast
  then show ?thesis by (simp add: r_type_def)
qed

lemma heap_preserved_muttype:
  assumes "heap_preserved h h'" "r_muttype h k = Some ctx"
  shows "r_muttype h' k = Some ctx"
proof -
  have project: "\<And>h. r_muttype h k = map_option rqtype (r_type h k)"
    by (simp add: r_muttype_def r_type_def map_option.compositionality)
  obtain r where "r_type h k = Some r" "rqtype r = ctx"
    using assms(2) by (auto simp: project)
  then show ?thesis by (simp add: project heap_preserved_type[OF assms(1)])
qed

lemma heap_preserved_values:
  "heap_preserved h h' \<Longrightarrow> value_typed ct h ctx v t \<Longrightarrow> value_typed ct h' ctx v t"
  by (cases v) (auto simp: value_typed_def wf_r_typable_def split: option.splits
      dest: heap_preserved_type)

lemma heap_preserved_fields:
  assumes "heap_preserved h h'" "list_all2 (field_value_typed ct h r) vs ds"
  shows "list_all2 (field_value_typed ct h' r) vs ds"
  by (rule list_all2_mono[OF assms(2)])
     (auto simp: field_value_typed_def intro: heap_preserved_values[OF assms(1)])

lemma wf_heap_append:
  assumes "wf_heap ct h" "wf_rtypeuse ct (rqtype r) (rctype r)"
    "CollectFields ct (rctype r) ds" "list_all2 (field_value_typed ct h (rqtype r)) vs ds"
  shows "wf_heap ct (h @ [mkObj r vs])"
proof (rule wf_heapI)
  fix k rk ws
  assume obj: "gget (h @ [mkObj r vs]) k = Some (mkObj rk ws)"
  consider (old) "k < length h" | (new) "k = length h" using obj
    by (auto simp: get_some_index elim: less_SucE)
  then show "wf_rtypeuse ct (rqtype rk) (rctype rk) \<and>
       (\<exists>ds. CollectFields ct (rctype rk) ds \<and>
          list_all2 (field_value_typed ct (h @ [mkObj r vs]) (rqtype rk)) ws ds)"
  proof cases
    case old
    then have "gget h k = Some (mkObj rk ws)" using obj get_append_old by metis
    then show ?thesis using assms(1) by (meson wf_heap_obj heap_preserved_append heap_preserved_fields)
  next
    case new
    then have "rk = r" "ws = vs" using obj by (simp_all add: get_some_index)
    then show ?thesis using assms by (meson heap_preserved_append heap_preserved_fields)
  qed
qed

lemma wf_heap_write:
  assumes heap: "wf_heap ct h"
    and obj: "gget h k = Some (mkObj (mkruntime_type Mut_r c) vs)"
    and field: "FieldLookup ct c f fd" and typed: "field_value_typed ct h Mut_r v fd"
  shows "wf_heap ct (update_field h k f v) \<and> heap_preserved h (update_field h k f v)"
proof -
  let ?r = "mkruntime_type Mut_r c"
  let ?ws = "update f v vs"
  let ?h' = "update_field h k f v"
  have replaced: "?h' = update k (mkObj ?r ?ws) h"
    by (simp add: update_field_def obj set_fields_map_def)
  have len: "k < length h" using obj by (simp add: get_some_index)
  have get: "\<And>j. gget ?h' j = (if k = j then Some (mkObj ?r ?ws) else gget h j)"
    using len by (auto simp: replaced get_update)
  have preserve: "heap_preserved h ?h'"
    unfolding heap_preserved_def
  proof (intro allI impI)
    fix j r xs assume old: "gget h j = Some (mkObj r xs)"
    show "\<exists>ys. gget ?h' j = Some (mkObj r ys) \<and> (rqtype r = Imm_r \<longrightarrow> ys = xs)"
    proof (cases "k = j")
      case True
      then have "r = ?r" using old obj by auto
      then show ?thesis using get[of j] True by (intro exI[of _ ?ws]) simp
    next
      case False
      then show ?thesis using get[of j] old by (intro exI[of _ xs]) simp
    qed
  qed
  obtain ds where rt: "wf_rtypeuse ct Mut_r c" and cf: "CollectFields ct c ds"
    and fields: "list_all2 (field_value_typed ct h Mut_r) vs ds"
    using wf_heap_obj[OF heap obj] by auto
  from field cf have fd: "gget ds f = Some fd"
    by (cases rule: FieldLookup.cases) (auto dest: collect_fields_unique)
  have upd: "list_all2 (field_value_typed ct h Mut_r) ?ws ds"
  proof (rule list_all2_getI)
    show "length ?ws = length ds" using fields by (simp add: update_def list_all2_lengthD)
    fix i x y assume at_i: "gget ?ws i = Some x" "gget ds i = Some y"
    show "field_value_typed ct h Mut_r x y"
    proof (cases "i = f")
      case True
      then have "i < length vs" using at_i(1) by (simp add: update_def get_some_index)
      with True have "x = v" "y = fd" using at_i fd by (simp_all add: get_update)
      then show ?thesis using typed by simp
    next
      case False
      then have "gget vs i = Some x" using at_i(1) by (simp add: get_update)
      then show ?thesis by (rule get_list_all2D[OF fields _ at_i(2)])
    qed
  qed
  have "wf_heap ct ?h'"
  proof (rule wf_heapI)
    fix j r xs assume at_j: "gget ?h' j = Some (mkObj r xs)"
    show "wf_rtypeuse ct (rqtype r) (rctype r) \<and>
       (\<exists>ds. CollectFields ct (rctype r) ds \<and> list_all2 (field_value_typed ct ?h' (rqtype r)) xs ds)"
    proof (cases "k = j")
      case True
      have updated: "gget ?h' j = Some (mkObj ?r ?ws)" using get[of j] True by simp
      have "r = ?r" "xs = ?ws" using at_j updated by auto
      then show ?thesis using rt cf heap_preserved_fields[OF preserve upd] by auto
    next
      case False
      have old: "gget h j = Some (mkObj r xs)" using get[of j] at_j False by simp
      obtain fs where "wf_rtypeuse ct (rqtype r) (rctype r)" "CollectFields ct (rctype r) fs"
        "list_all2 (field_value_typed ct h (rqtype r)) xs fs" using wf_heap_obj[OF heap old] .
      then show ?thesis using heap_preserved_fields[OF preserve] by blast
    qed
  qed
  with preserve show ?thesis by blast
qed

definition env_typed where
  "env_typed ct h ctx rg sg \<longleftrightarrow>
   (\<exists>k. runtime_getVal rg 0 = Some (Iot k) \<and> r_muttype h k = Some ctx) \<and>
   list_all2 (value_typed ct h ctx) (vars rg) sg"

lemma wf_config_env:
  assumes "wf_r_config ct sg rg h"
  obtains ctx where "wf_class_table ct" "wf_heap ct h" "env_typed ct h ctx rg sg"
proof -
  from assms obtain k where w: "wf_class_table ct" "wf_heap ct h"
    and this_var: "get_this_var_mapping (vars rg) = Some k" "k < length h"
    and len: "length sg = length (vars rg)"
    unfolding wf_r_config_def wf_renv_def by blast
  obtain ctx where ctx: "r_muttype h k = Some ctx"
    using this_var by (simp add: r_muttype_def gget_def)
  have zero: "runtime_getVal rg 0 = Some (Iot k)"
    using this_var(1) by (cases "vars rg") (auto simp: get_this_var_mapping_def runtime_getVal_def gget_def
      split: value.splits)
  have "list_all2 (value_typed ct h ctx) (vars rg) sg"
  proof (rule list_all2_getI)
    show "length (vars rg) = length sg" using len by simp
    fix i v t assume v: "gget (vars rg) i = Some v" and t: "gget sg i = Some t"
    have "i < length sg" using t by (simp add: get_some_index)
    then have "case runtime_getVal rg i of Some (Iot l) \<Rightarrow> wf_r_typable ct h l t ctx
      | Some Null_a \<Rightarrow> True | None \<Rightarrow> False"
      using assms this_var(1) ctx t unfolding wf_r_config_def by blast
    then show "value_typed ct h ctx v t" using v
      by (cases v) (simp_all add: runtime_getVal_def value_typed_def)
  qed
  then show thesis using that[OF w] zero ctx by (auto simp: env_typed_def)
qed

lemma env_typed_value:
  assumes "env_typed ct h ctx rg sg" "runtime_getVal rg x = Some v" "gget sg x = Some t"
  shows "value_typed ct h ctx v t"
proof -
  have "list_all2 (value_typed ct h ctx) (vars rg) sg" using assms(1) by (simp add: env_typed_def)
  then show ?thesis by (rule get_list_all2D[OF _ assms(2)[unfolded runtime_getVal_def] assms(3)])
qed

lemma env_typed_heap:
  assumes "env_typed ct h ctx rg sg" "heap_preserved h h'"
  shows "env_typed ct h' ctx rg sg"
proof -
  obtain k where k: "runtime_getVal rg 0 = Some (Iot k)" "r_muttype h k = Some ctx"
    and old: "list_all2 (value_typed ct h ctx) (vars rg) sg"
    using assms(1) unfolding env_typed_def by blast
  have "list_all2 (value_typed ct h' ctx) (vars rg) sg"
    by (rule list_all2_mono[OF old]) (rule heap_preserved_values[OF assms(2)])
  then show ?thesis using k(1) heap_preserved_muttype[OF assms(2) k(2)] unfolding env_typed_def by blast
qed

lemma env_typed_update:
  assumes "env_typed ct h ctx rg sg" "gget sg x = Some t" "x \<noteq> 0" "value_typed ct h ctx v t"
  shows "env_typed ct h ctx (set_vars rg (update x v (vars rg))) sg"
  using assms unfolding env_typed_def runtime_getVal_def
  by (auto simp: set_vars_def get_update update_def get_some_index list_all2_conv_all_nth nth_list_update)

lemma env_typed_local:
  assumes "env_typed ct h ctx rg sg"
  shows "env_typed ct h ctx (set_vars rg (vars rg @ [Null_a])) (sg @ [t])"
proof -
  from assms obtain k where "gget (vars rg) 0 = Some (Iot k)" "r_muttype h k = Some ctx"
    and typed: "list_all2 (value_typed ct h ctx) (vars rg) sg"
    by (auto simp: env_typed_def runtime_getVal_def)
  then have "0 < length (vars rg)" by (auto simp: get_some_index)
  then have "gget (vars rg @ [Null_a]) 0 = Some (Iot k)"
    by (simp add: get_append_old \<open>gget (vars rg) 0 = Some (Iot k)\<close>)
  moreover have "list_all2 (value_typed ct h ctx) (vars rg @ [Null_a]) (sg @ [t])"
    using typed by (intro list_all2_appendI) simp_all
  ultimately show ?thesis using \<open>r_muttype h k = Some ctx\<close>
    by (auto simp: env_typed_def runtime_getVal_def set_vars_def)
qed

lemma env_typed_args:
  assumes "env_typed ct h ctx rg sg" "static_getType_list sg args = Some ts"
    "runtime_lookup_list rg args = Some vs"
  shows "list_all2 (value_typed ct h ctx) vs ts"
  using assms unfolding static_getType_list_def runtime_lookup_list_def
  by (induction args arbitrary: ts vs)
     (auto split: option.splits intro: env_typed_value)

section \<open>Viewpoint adaptation and expression typing\<close>

definition state_scope where "state_scope mt \<longleftrightarrow> mt = ConcreteState \<or> mt = TransitiveState"

definition adapt_q where
  "adapt_q mt recv q = (if mt = TransitiveState then vpa_mutability_qq_readonly_state recv q
                       else vpa_mutability_qq_abstract_state recv q)"

definition adapt_type where
  "adapt_type mt recv t = Build_qualified_type (adapt_q mt recv (sqtype t)) (sctype t)"

definition adapt_field where
  "adapt_field mt recv q = (if mt = TransitiveState then vpa_mutability_stype_fld_readonly_state recv q
                           else vpa_mutability_stype_fld_abstract_state recv q)"

lemma parameter_qualifier:
  assumes "qualifier_typable_context rr recv ctx" "qualifier_typable_context r p ctx"
    "q_subtype p (adapt_q mt recv q)"
  shows "qualifier_typable_context r q rr"
  using assms
  by (cases recv; cases q)
     (auto simp: qualifier_context_iff q_subtype_iff adapt_q_def
       vpa_mutability_qq_readonly_state_def vpa_mutability_qq_abstract_state_def split: if_splits)

lemma return_qualifier:
  assumes "qualifier_typable_context rr recv ctx" "qualifier_typable_context r q rr"
  shows "qualifier_typable_context r (adapt_q mt recv q) ctx"
  using assms
  by (cases recv; cases q)
     (auto simp: qualifier_context_iff adapt_q_def
       vpa_mutability_qq_readonly_state_def vpa_mutability_qq_abstract_state_def split: if_splits)

lemma parameter_value:
  "qualifier_typable_context rr recv ctx \<Longrightarrow> value_typed ct h ctx v t \<Longrightarrow>
   qualified_type_subtype ct t (adapt_type mt recv u) \<Longrightarrow> value_typed ct h rr v u"
  by (cases v) (auto simp: value_typed_ref adapt_type_def
      dest!: qualified_subtype_parts intro: parameter_qualifier base_subtype.intros)

lemma return_value:
  "qualifier_typable_context rr recv ctx \<Longrightarrow> value_typed ct h rr v t \<Longrightarrow>
   value_typed ct h ctx v (adapt_type mt recv t)"
  by (cases v) (auto simp: value_typed_ref adapt_type_def intro: return_qualifier)

lemma receiver_qualifier:
  assumes "qualifier_typable_context rr recv ctx"
    "q_subtype recv (adapt_q mt recv q) \<or> (recv = RO \<and> q = RDM)"
  shows "qualifier_typable_context rr q rr"
  using assms(2) parameter_qualifier[OF assms(1,1), of mt q]
  by (auto simp: qualifier_context_iff)

lemma field_read_qualifier:
  "qualifier_typable_context rr recv ctx \<Longrightarrow>
   qualifier_typable_context r (vpa_mutability_rec_fld rr q) rr \<Longrightarrow>
   qualifier_typable_context r (adapt_field mt recv q) ctx"
  by (cases rr; cases recv; cases q)
     (auto simp: qualifier_context_iff adapt_field_def vpa_mutability_rec_fld_def
       vpa_mutability_stype_fld_readonly_state_def vpa_mutability_stype_fld_abstract_state_def
       split: if_splits)

lemma field_read_value:
  "qualifier_typable_context rr recv ctx \<Longrightarrow> field_value_typed ct h rr v fd \<Longrightarrow>
   value_typed ct h ctx v
     (Build_qualified_type (adapt_field mt recv (mutability (ftype fd))) (f_base_type (ftype fd)))"
  unfolding field_value_typed_def by (cases v)
    (auto simp: value_typed_ref intro: field_read_qualifier)

lemma field_write_qualifier:
  "adapt_field mt Mut q = vpa_mutability_rec_fld Mut_r q"
  by (cases q)
     (simp_all add: adapt_field_def vpa_mutability_rec_fld_def
       vpa_mutability_stype_fld_readonly_state_def vpa_mutability_stype_fld_abstract_state_def)

lemma concrete_write_mut:
  "vpa_assignability_cs_ts q a = Assignable \<Longrightarrow> q = Mut"
  by (cases q; cases a) (simp_all add: vpa_assignability_cs_ts_def)

lemma write_value:
  assumes "value_typed ct h ctx v t"
    "qualified_type_subtype ct t
       (Build_qualified_type (adapt_field mt Mut (mutability (ftype fd))) (f_base_type (ftype fd)))"
  shows "field_value_typed ct h Mut_r v fd"
proof -
  have qual: "\<And>rr f. qualifier_typable_context rr (vpa_mutability_rec_fld Mut_r f) ctx =
      qualifier_typable_context rr (vpa_mutability_rec_fld Mut_r f) Mut_r"
    by (case_tac f) (simp_all add: qualifier_context_iff vpa_mutability_rec_fld_def)
  show ?thesis using value_subtype[OF assms(2,1)] unfolding field_value_typed_def
    by (cases v) (simp_all add: value_typed_ref field_write_qualifier qual)
qed

lemma eval_expr_typed:
  assumes "eval_expr ct rg h e v OK rg h" "expr_has_type ct sg mt e t"
    "state_scope mt" "env_typed ct h ctx rg sg" "wf_heap ct h"
  shows "value_typed ct h ctx v t"
proof -
  have read: "\<And>x k obj f fd t. runtime_getVal rg x = Some (Iot k) \<Longrightarrow>
       gget h k = Some obj \<Longrightarrow> gget (fields_map obj) f = Some v \<Longrightarrow>
       gget sg x = Some t \<Longrightarrow> sf_def_rel ct (sctype t) f fd \<Longrightarrow>
       value_typed ct h ctx v (Build_qualified_type (adapt_field mt (sqtype t) (mutability (ftype fd)))
                                 (f_base_type (ftype fd)))"
  proof -
    fix x k obj f fd t
    assume a: "runtime_getVal rg x = Some (Iot k)" "gget h k = Some obj"
      "gget (fields_map obj) f = Some v" "gget sg x = Some t" "sf_def_rel ct (sctype t) f fd"
    obtain r vs where obj: "obj = mkObj r vs" by (cases obj) auto
    have get: "gget h k = Some (mkObj r vs)" using a obj by simp
    have "base_subtype ct (rctype r) (sctype t)" "qualifier_typable_context (rqtype r) (sqtype t) ctx"
      using env_typed_value[OF assms(4) a(1,4)] get by (auto simp: value_typed_ref)
    obtain ds where "CollectFields ct (rctype r) ds" "list_all2 (field_value_typed ct h (rqtype r)) vs ds"
      using wf_heap_obj[OF assms(5) get] by blast
    then have def_at: "gget ds f = Some fd" using a(5) \<open>base_subtype ct (rctype r) (sctype t)\<close>
      unfolding sf_def_rel_def by (meson field_lookup_in_fields)
    have val_at: "gget vs f = Some v" using a(3) obj by simp
    have "field_value_typed ct h (rqtype r) v fd"
      by (rule get_list_all2D[OF \<open>list_all2 (field_value_typed ct h (rqtype r)) vs ds\<close> val_at def_at])
    then show "value_typed ct h ctx v (Build_qualified_type (adapt_field mt (sqtype t) (mutability (ftype fd)))
                                 (f_base_type (ftype fd)))"
      using field_read_value[OF \<open>qualifier_typable_context (rqtype r) (sqtype t) ctx\<close>] by simp
  qed
  from assms(1) show ?thesis
  proof (cases rule: eval_expr.cases)
    case EBS_Null
    then show ?thesis by (simp add: value_typed_def)
  next
    case EBS_Val
    with assms(2) show ?thesis by (auto elim!: expr_has_type.cases intro: env_typed_value[OF assms(4)])
  next
    case EBS_Field
    then obtain x k obj f where e: "e = EField x f"
      and ev: "runtime_getVal rg x = Some (Iot k)" "gget h k = Some obj" "gget (fields_map obj) f = Some v"
      by blast
    obtain tx fd where st: "gget sg x = Some tx" "sf_def_rel ct (sctype tx) f fd"
      and t: "t = Build_qualified_type (adapt_field mt (sqtype tx) (mutability (ftype fd))) (f_base_type (ftype fd))"
      using assms(2,3) unfolding e
      by (cases rule: expr_has_type.cases) (auto simp: state_scope_def adapt_field_def)
    from read[OF ev st] show ?thesis by (simp only: t)
  qed
qed

section \<open>Method dispatch\<close>

lemma wf_lookup_class:
  "wf_class_table ct \<Longrightarrow> find_class ct c = Some d \<Longrightarrow>
   wf_class ct d \<and> cname (signature d) = c"
  by (auto simp: wf_class_table_def list_all_iff get_some_index intro: nth_mem)

lemma wf_class_method:
  assumes "wf_class_table ct" "find_class ct c = Some d" "md \<in> set (methods (body d))"
  shows "wf_method ct c md"
  using wf_lookup_class[OF assms(1,2)] assms(3)
  by (auto elim!: wf_class.cases simp: list_all_iff)

lemma runtime_bound_parent:
  assumes "wf_class_table ct" "parent_lookup ct c = Some d" "d < length ct"
    "wf_rtypeuse ct r c"
  shows "wf_rtypeuse ct r d"
proof -
  obtain cd dd where cd: "find_class ct c = Some cd" "super (signature cd) = Some d"
    and dd: "find_class ct d = Some dd"
    using assms(2,3) by (auto simp: parent_lookup_def gget_def split: option.splits if_splits)
  have agree: "class_qualifier (signature cd) = class_qualifier (signature dd) \<or>
    class_qualifier (signature dd) = RDM_c"
    using wf_lookup_class[OF assms(1) cd(1)] cd dd
    by (auto elim!: wf_class.cases simp: bound_def)
  show ?thesis using assms(3,4) agree cd dd
    by (auto simp: wf_rtypeuse_def bound_def vpa_mutability_runtime_bound_agree_def
        split: q_r.splits q_c.splits)
qed

lemma runtime_bound_super:
  "base_subtype ct c d \<Longrightarrow> wf_class_table ct \<Longrightarrow> wf_rtypeuse ct r c \<Longrightarrow>
   wf_rtypeuse ct r d"
  by (induction rule: base_subtype.induct) (auto intro: runtime_bound_parent)

lemma method_found_name:
  "FindMethodWithName ct c name md \<Longrightarrow> mname (msignature md) = name"
  by (induction rule: FindMethodWithName.induct)
     (auto simp: gget_method_def eq_method_name_def dest: find_Some_iff[THEN iffD1])

lemma method_lookup_unique:
  assumes "FindMethodWithName ct c name md" "FindMethodWithName ct c name md'"
  shows "md' = md"
  using assms
proof (induction arbitrary: md' rule: FindMethodWithName.induct)
  case FOM_Here
  from FOM_Here.prems show ?case
    by (cases rule: FindMethodWithName.cases) (use FOM_Here.hyps in simp_all)
next
  case FOM_Super
  note inherited = FOM_Super.hyps
  note IH = FOM_Super.IH
  from FOM_Super.prems show ?case
  proof (cases rule: FindMethodWithName.cases)
    case FOM_Here
    with inherited show ?thesis by (metis option.distinct(1) option.inject)
  next
    case FOM_Super
    with inherited show ?thesis by (metis IH option.inject)
  qed
qed

lemma method_found_wf:
  assumes "FindMethodWithName ct c name md" "wf_class_table ct"
  shows "\<exists>d. wf_method ct d md \<and> base_subtype ct c d \<and> sctype (mreceiver (msignature md)) = d"
  using assms
proof (induction rule: FindMethodWithName.induct)
  case (FOM_Here ct c cd ms name md)
  have "md \<in> set (methods (body cd))"
    using FOM_Here.hyps by (auto simp: gget_method_def dest: find_Some_iff[THEN iffD1])
  then have "wf_method ct c md" using wf_class_method[OF FOM_Here.prems FOM_Here.hyps(1)] by blast
  moreover have "base_subtype ct c c" using FOM_Here.hyps(1)
    by (auto simp: get_some_index intro: base_subtype.intros)
  ultimately show ?case by (auto simp: wf_method_def Let_def)
next
  case (FOM_Super ct c cd ms name p md)
  have has_class: "p < length ct"
    using FOM_Super.hyps(5) by (cases rule: FindMethodWithName.cases) (auto simp: get_some_index)
  have "base_subtype ct c p"
    using FOM_Super.hyps has_class by (auto simp: parent_lookup_def gget_def split: if_splits intro!: base_subtype.intros(3))
  then show ?case using FOM_Super.IH[OF FOM_Super.prems] by (meson base_subtype.intros(2))
qed

lemma override_viewpoint:
  "vpa_mutability_runtime_bound_agree r qc \<Longrightarrow>
   qualifier_typable_context rr (vpa_mutability_qq_abstract_state (qc2q qc) q) r =
   qualifier_typable_context rr q r"
  by (cases r; cases qc; cases q)
     (simp_all add: vpa_mutability_runtime_bound_agree_def qualifier_context_iff
       vpa_mutability_qq_abstract_state_def)

lemma override_value:
  "vpa_mutability_runtime_bound_agree r qc \<Longrightarrow>
   value_typed ct h r v (vpa_mutability_override qc t) = value_typed ct h r v t"
  by (cases v) (simp_all add: value_typed_ref vpa_mutability_override_def override_viewpoint)

definition method_refines where
  "method_refines ct r ms ns \<longleftrightarrow>
    mscope ms = mscope ns \<and>
    (qualifier_typable_context r (sqtype (mreceiver ms)) r \<longrightarrow>
     qualifier_typable_context r (sqtype (mreceiver ns)) r) \<and>
    (\<forall>h v. value_typed ct h r v (mret ns) \<longrightarrow> value_typed ct h r v (mret ms)) \<and>
    list_all2 (\<lambda>t u. \<forall>h v. value_typed ct h r v t \<longrightarrow> value_typed ct h r v u)
      (mparams ms) (mparams ns)"

lemma method_refines_refl [simp]: "method_refines ct r ms ms"
  by (simp add: method_refines_def list_all2_same)

lemma method_refines_trans:
  assumes "method_refines ct r ms ns" "method_refines ct r ns ps"
  shows "method_refines ct r ms ps"
proof -
  let ?P = "\<lambda>t u. \<forall>h v. value_typed ct h r v t \<longrightarrow> value_typed ct h r v u"
  have params: "list_all2 ?P (mparams ms) (mparams ns)" "list_all2 ?P (mparams ns) (mparams ps)"
    using assms by (simp_all add: method_refines_def)
  have "list_all2 ?P (mparams ms) (mparams ps)"
    by (rule list_all2_trans[OF _ params]) blast
  then show ?thesis using assms by (auto simp: method_refines_def)
qed

lemma method_refines_override:
  assumes "method_override_compatible ct qc ns ms" "vpa_mutability_runtime_bound_agree r qc"
  shows "method_refines ct r ms ns"
proof -
  from assms(1) have ret: "qualified_type_subtype ct (mret ns) (vpa_mutability_override qc (mret ms))"
    and recv: "q_subtype (sqtype (vpa_mutability_override qc (mreceiver ms))) (sqtype (mreceiver ns))"
    and params: "list_all2 (\<lambda>t u. qualified_type_subtype ct (vpa_mutability_override qc t) u)
                  (mparams ms) (mparams ns)"
    and scope: "mscope ms = mscope ns" unfolding method_override_compatible_def by auto
  have "list_all2 (\<lambda>t u. \<forall>h v. value_typed ct h r v t \<longrightarrow> value_typed ct h r v u)
      (mparams ms) (mparams ns)"
    using params by (rule list_all2_mono) (meson override_value[OF assms(2)] value_subtype)
  moreover have "\<And>h v. value_typed ct h r v (mret ns) \<Longrightarrow> value_typed ct h r v (mret ms)"
  proof -
    fix h v assume "value_typed ct h r v (mret ns)"
    from value_subtype[OF ret this] show "value_typed ct h r v (mret ms)"
      by (simp add: override_value[OF assms(2)])
  qed
  moreover have "qualifier_typable_context r (sqtype (mreceiver ms)) r \<Longrightarrow>
      qualifier_typable_context r (sqtype (mreceiver ns)) r"
    using context_subtype[OF recv] by (simp add: vpa_mutability_override_def override_viewpoint[OF assms(2)])
  ultimately show ?thesis using scope by (auto simp: method_refines_def)
qed

lemma method_dispatch:
  assumes "base_subtype ct c d" "wf_class_table ct" "wf_rtypeuse ct r c" "FindMethodWithName ct d name md"
  shows "\<exists>md'. FindMethodWithName ct c name md' \<and> method_refines ct r (msignature md) (msignature md')"
  using assms
proof (induction arbitrary: md rule: base_subtype.induct)
  case (1 c ct)
  then show ?case by auto
next
  case (2 ct c d e)
  then have "wf_rtypeuse ct r d" by (meson runtime_bound_super)
  obtain mid where "FindMethodWithName ct d name mid" "method_refines ct r (msignature md) (msignature mid)"
    using "2.IH"(2)[OF "2.prems"(1) \<open>wf_rtypeuse ct r d\<close> "2.prems"(3)] by blast
  then show ?case using "2.IH"(1)[OF "2.prems"(1,2)] by (meson method_refines_trans)
next
  case (3 c ct d)
  then obtain cd where cd: "find_class ct c = Some cd" "super (signature cd) = Some d"
    by (auto simp: parent_lookup_def bind_eq_Some_conv)
  show ?case
  proof (cases "gget_method (methods (body cd)) name")
    case None
    then show ?thesis using cd "3.prems"(3) by (meson FindMethodWithName.FOM_Super method_refines_refl)
  next
    case (Some md')
    then have found: "FindMethodWithName ct c name md'" using cd by (meson FindMethodWithName.FOM_Here)
    have "md' \<in> set (methods (body cd))"
      using Some by (auto simp: gget_method_def dest: find_Some_iff[THEN iffD1])
    then have "wf_method ct c md'" using wf_class_method[OF "3.prems"(1) cd(1)] by blast
    obtain qc where qc: "bound ct c = Some qc" "vpa_mutability_runtime_bound_agree r qc"
      using "3.prems"(2) by (auto simp: wf_rtypeuse_def split: option.splits)
    have "method_override_compatible ct qc (msignature md') (msignature md)"
      using \<open>wf_method ct c md'\<close> cd qc(1) "3.prems"(3) method_found_name[OF found]
      by (auto simp: wf_method_def Let_def)
    then show ?thesis using found method_refines_override[OF _ qc(2)] by blast
  qed
qed

lemma state_scope_callee:
  "state_scope mt \<Longrightarrow> method_scope_subtype scope mt \<Longrightarrow> state_scope scope"
  by (auto simp: state_scope_def elim: method_scope_subtype.cases)

section \<open>Allocation, writes, and calls\<close>

lemma constructor_lookup_wf:
  assumes "wf_class_table ct" "constructor_sig_lookup ct c = Some cs"
  shows "wf_constructor ct c cs"
proof -
  obtain cd where cd: "find_class ct c = Some cd" "cs = csignature (constructor (body cd))"
    using assms(2) by (auto simp: constructor_sig_lookup_def constructor_def_lookup_def split: option.splits)
  show ?thesis using wf_lookup_class[OF assms(1) cd(1)] cd
    by (auto elim!: wf_class.cases intro: CollectFields.CF_Object
      simp: wf_constructor_object_def wf_constructor_def)
qed

lemma constructor_qualifier:
  assumes "vpa_mutability_bound (qc2q qc) b = qc2q qc"
    "r = vpa_mutability_object_creation ctx qc"
  shows "vpa_mutability_runtime_bound_agree r b" "qualifier_typable_context r (qc2q qc) ctx"
proof -
  have "vpa_mutability_runtime_bound_agree r b \<and> qualifier_typable_context r (qc2q qc) ctx"
    using assms by (cases qc; cases b; cases ctx)
      (simp_all add: vpa_mutability_bound_def vpa_mutability_object_creation_def
        qualifier_context_iff vpa_mutability_runtime_bound_agree_def)
  then show "vpa_mutability_runtime_bound_agree r b" "qualifier_typable_context r (qc2q qc) ctx" by simp_all
qed

lemma constructor_field:
  "vpa_mutability_runtime_bound_agree r b \<Longrightarrow>
   qualifier_typable_context rr (vpa_mutability_constructor_fld b f) r =
   qualifier_typable_context rr (vpa_mutability_rec_fld r f) r"
  by (cases r; cases b; cases f)
     (simp_all add: vpa_mutability_runtime_bound_agree_def qualifier_context_iff
       vpa_mutability_constructor_fld_def vpa_mutability_rec_fld_def)

lemma constructor_field_values:
  assumes "wf_constructor ct c cs" "ctx' = vpa_mutability_object_creation ctx qc"
    "vpa_mutability_bound (qc2q qc) (cqualifier cs) = qc2q qc"
    "list_all2 (value_typed ct h ctx) vs ts"
    "list_all2 (\<lambda>t u. qualified_type_subtype ct t (vpa_mutability_constructor_param qc u)) ts (cparams cs)"
  obtains ds where "wf_rtypeuse ct ctx' c" "CollectFields ct c ds"
    "list_all2 (field_value_typed ct h ctx') vs ds"
proof -
  let ?b = "cqualifier cs"
  obtain ds where b: "bound ct c = Some ?b" and ds: "CollectFields ct c ds"
    and fields: "list_all2 (\<lambda>t d. qualified_type_subtype ct (vpa_mutability_constructor_param ?b t)
      (Build_qualified_type (vpa_mutability_constructor_fld ?b (mutability (ftype d))) (f_base_type (ftype d))))
      (cparams cs) ds"
    using assms(1) unfolding wf_constructor_def by blast
  have q: "vpa_mutability_runtime_bound_agree ctx' ?b" "qualifier_typable_context ctx' (qc2q qc) ctx"
    using constructor_qualifier[OF assms(3,2)] by auto
  have r: "wf_rtypeuse ct ctx' c" using b q(1)
    by (auto simp: wf_rtypeuse_def bound_def get_some_index split: option.splits)
  have adapt: "\<And>t. vpa_mutability_constructor_param qc t = adapt_type ConcreteState (qc2q qc) t"
    by (simp add: vpa_mutability_constructor_param_def adapt_type_def adapt_q_def)
  have params_typed: "list_all2 (value_typed ct h ctx') vs (cparams cs)"
    by (rule list_all2_trans[OF _ assms(4) assms(5)[unfolded adapt]])
       (rule parameter_value[OF q(2)])
  have "list_all2 (field_value_typed ct h ctx') vs ds"
  proof (rule list_all2_trans[OF _ params_typed fields])
    fix v t d
    assume "value_typed ct h ctx' v t"
      and sub: "qualified_type_subtype ct (vpa_mutability_constructor_param ?b t)
      (Build_qualified_type (vpa_mutability_constructor_fld ?b (mutability (ftype d))) (f_base_type (ftype d)))"
    then have "value_typed ct h ctx' v (vpa_mutability_constructor_param ?b t)"
      using override_value[OF q(1)]
      by (simp add: vpa_mutability_constructor_param_def vpa_mutability_override_def)
    from value_subtype[OF sub this] show "field_value_typed ct h ctx' v d"
      by (cases v) (simp_all add: field_value_typed_def value_typed_ref constructor_field[OF q(1)])
  qed
  then show thesis using that r ds by blast
qed

lemma eval_new_preservation:
  fixes r' :: q_r and h' :: heap
  assumes wct: "wf_class_table ct" and heap: "wf_heap ct h" and env: "env_typed ct h ctx rg sg"
    and this_var: "runtime_getVal rg 0 = Some (Iot k)" "r_muttype h k = Some qthis"
    and vals: "runtime_lookup_list rg args = Some vs"
    and ty: "stmt_typing ct sg mt (SNew x qc c args) sg'"
  defines "r' \<equiv> vpa_mutability_object_creation qthis qc"
    and "h' \<equiv> h @ [mkObj (mkruntime_type r' c) vs]"
  shows "wf_heap ct h' \<and> env_typed ct h' ctx (set_vars rg (update x (Iot (length h)) (vars rg))) sg'
    \<and> heap_preserved h h'"
proof -
  obtain t ts cs where st: "gget sg x = Some t" "static_getType_list sg args = Some ts"
    "constructor_sig_lookup ct c = Some cs" "x \<noteq> 0"
    "vpa_mutability_bound (qc2q qc) (cqualifier cs) = qc2q qc"
    "list_all2 (\<lambda>t u. qualified_type_subtype ct t (vpa_mutability_constructor_param qc u)) ts (cparams cs)"
    "qualified_type_subtype ct (Build_qualified_type (qc2q qc) c) t" "sg' = sg"
    using ty by (cases rule: stmt_typing.cases) (auto simp: list_all2_map2)
  have ctxt: "qthis = ctx" using env this_var unfolding env_typed_def by auto
  have r': "r' = vpa_mutability_object_creation ctx qc" by (simp add: r'_def ctxt)
  have args_typed: "list_all2 (value_typed ct h ctx) vs ts" using env_typed_args[OF env st(2) vals] .
  obtain ds where ds: "wf_rtypeuse ct r' c" "CollectFields ct c ds" "list_all2 (field_value_typed ct h r') vs ds"
    using constructor_field_values[OF constructor_lookup_wf[OF wct st(3)] r' st(5) args_typed st(6)] by blast
  have h': "wf_heap ct h'" "heap_preserved h h'" using wf_heap_append[OF heap] ds
    by (simp_all add: h'_def)
  have new: "gget h' (length h) = Some (mkObj (mkruntime_type r' c) vs)"
    by (simp add: h'_def get_some_index)
  have "base_subtype ct c c" using qualified_subtype_parts[OF st(7)] by (auto intro: base_subtype_refl_left)
  then have "value_typed ct h' ctx (Iot (length h)) (Build_qualified_type (qc2q qc) c)"
    using new constructor_qualifier(2)[OF st(5) r'] by (auto simp: value_typed_ref)
  then show ?thesis using h' st(8) env_typed_update[OF env_typed_heap[OF env h'(2)] st(1,4)]
    by (meson value_subtype[OF st(7)])
qed

lemma state_write_typing:
  assumes "stmt_typing ct sg mt (SFldWrite x f y) sg'" "state_scope mt"
  obtains tx ty fd where "sg' = sg" "gget sg x = Some tx" "gget sg y = Some ty" "sqtype tx = Mut"
    "FieldLookup ct (sctype tx) f fd"
    "qualified_type_subtype ct ty
      (Build_qualified_type (adapt_field mt (sqtype tx) (mutability (ftype fd))) (f_base_type (ftype fd)))"
  using assms by (cases rule: stmt_typing.cases)
    (auto simp: state_scope_def sf_def_rel_def adapt_field_def dest: concrete_write_mut)

lemma eval_write_preservation:
  assumes heap: "wf_heap ct h" and env: "env_typed ct h ctx rg sg"
    and ty: "stmt_typing ct sg mt (SFldWrite x f y) sg'" "state_scope mt"
    and ev: "runtime_getVal rg x = Some (Iot k)" "runtime_getVal rg y = Some v"
  shows "wf_heap ct (update_field h k f v) \<and> env_typed ct (update_field h k f v) ctx rg sg'
    \<and> heap_preserved h (update_field h k f v)"
proof -
  obtain tx ty fd where st: "sg' = sg" "gget sg x = Some tx" "gget sg y = Some ty" "sqtype tx = Mut"
    "FieldLookup ct (sctype tx) f fd"
    "qualified_type_subtype ct ty
      (Build_qualified_type (adapt_field mt (sqtype tx) (mutability (ftype fd))) (f_base_type (ftype fd)))"
    using state_write_typing[OF ty] by blast
  obtain r vs where r: "gget h k = Some (mkObj r vs)"
    "base_subtype ct (rctype r) (sctype tx)" "rqtype r = Mut_r"
    using env_typed_value[OF env ev(1) st(2)] st(4) by (auto simp: value_typed_ref qualifier_context_iff)
  then have obj: "gget h k = Some (mkObj (mkruntime_type Mut_r (rctype r)) vs)"
    by (cases r) simp
  let ?c = "rctype r"
  obtain ds where "CollectFields ct ?c ds" using wf_heap_obj[OF heap obj] by auto
  then have "FieldLookup ct ?c f fd"
    using field_lookup_in_fields[OF st(5) r(2)] by (blast intro: FieldLookup.intros)
  moreover have "field_value_typed ct h Mut_r v fd"
    using write_value[OF env_typed_value[OF env ev(2) st(3)]] st(4,6) by auto
  ultimately show ?thesis using wf_heap_write[OF heap obj] st(1) env_typed_heap[OF env] by blast
qed

lemma state_call_typing:
  assumes "stmt_typing ct sg mt (SCall x name y args) sg'" "state_scope mt"
  obtains tx ty ts md where "sg' = sg" "gget sg x = Some tx" "gget sg y = Some ty"
    "static_getType_list sg args = Some ts" "x \<noteq> 0"
    "FindMethodWithName ct (sctype ty) name md" "method_scope_subtype (mscope (msignature md)) mt"
    "qualified_type_subtype ct (adapt_type mt (sqtype ty) (mret (msignature md))) tx"
    "q_subtype (sqtype ty) (adapt_q mt (sqtype ty) (sqtype (mreceiver (msignature md)))) \<or>
      (sqtype ty = RO \<and> sqtype (mreceiver (msignature md)) = RDM)"
    "list_all2 (\<lambda>t u. qualified_type_subtype ct t (adapt_type mt (sqtype ty) u)) ts (mparams (msignature md))"
  using assms
proof (cases rule: stmt_typing.cases)
  case ST_Call
  then show thesis using assms(2)
    by (auto simp: state_scope_def adapt_type_def adapt_q_def vpa_mutability_tt_abstract_state_def
        dest: qualified_subtype_parts intro!: that)
next
  case ST_Call_readonly_state
  then show thesis using assms(2)
    by (auto simp: state_scope_def adapt_type_def adapt_q_def vpa_mutability_tt_readonly_state_def
        dest: qualified_subtype_parts intro!: that)
qed

lemma eval_call_preservation:
  assumes wct: "wf_class_table ct" and heap: "wf_heap ct h" and env: "env_typed ct h ctx rg sg"
    and ty: "stmt_typing ct sg mt (SCall x name y args) sg'" "state_scope mt"
    and call: "runtime_getVal rg y = Some (Iot k)" "r_basetype h k = Some c"
      "FindMethodWithName ct c name md'" "runtime_lookup_list rg args = Some vs"
      "runtime_getVal rg'' (mreturn (mbody md')) = Some v"
    and body: "\<And>mt0 sg0 sg1 ctx0. stmt_typing ct sg0 mt0 (mbody_stmt (mbody md')) sg1 \<Longrightarrow>
          state_scope mt0 \<Longrightarrow> env_typed ct h ctx0 (mkr_env (Iot k # vs)) sg0 \<Longrightarrow>
          wf_heap ct h' \<and> env_typed ct h' ctx0 rg'' sg1 \<and> heap_preserved h h'"
  shows "wf_heap ct h' \<and> env_typed ct h' ctx (set_vars rg (update x v (vars rg))) sg'
    \<and> heap_preserved h h'"
proof -
  obtain tx ty ts md where st: "sg' = sg" "gget sg x = Some tx" "gget sg y = Some ty"
    "static_getType_list sg args = Some ts" "x \<noteq> 0"
    "FindMethodWithName ct (sctype ty) name md" "method_scope_subtype (mscope (msignature md)) mt"
    "qualified_type_subtype ct (adapt_type mt (sqtype ty) (mret (msignature md))) tx"
    "q_subtype (sqtype ty) (adapt_q mt (sqtype ty) (sqtype (mreceiver (msignature md)))) \<or>
      (sqtype ty = RO \<and> sqtype (mreceiver (msignature md)) = RDM)"
    "list_all2 (\<lambda>t u. qualified_type_subtype ct t (adapt_type mt (sqtype ty) u)) ts (mparams (msignature md))"
    using state_call_typing[OF ty] by blast
  let ?ms = "msignature md"
  let ?ns = "msignature md'"
  let ?mb = "mbody md'"
  obtain rt xs where rt: "gget h k = Some (mkObj rt xs)"
    "rctype rt = c" "base_subtype ct c (sctype ty)"
    "qualifier_typable_context (rqtype rt) (sqtype ty) ctx"
    using env_typed_value[OF env call(1) st(3)] call(2)
    by (auto simp: value_typed_ref r_basetype_def)
  let ?r = "rqtype rt"
  have obj: "gget h k = Some (mkObj (mkruntime_type ?r c) xs)"
    using rt by (cases rt) simp
  note base = rt(3)
  note qual = rt(4)
  have "wf_rtypeuse ct ?r c" using wf_heap_obj[OF heap obj] by auto
  then have ref: "method_refines ct ?r ?ms ?ns"
    using method_dispatch[OF base wct _ st(6)] method_lookup_unique[OF call(3)] by blast
  then have scope: "state_scope (mscope ?ns)" using state_scope_callee[OF ty(2) st(7)]
    by (simp add: method_refines_def)
  obtain d where wf: "wf_method ct d md'" and recv_base: "base_subtype ct c (sctype (mreceiver ?ns))"
    using method_found_wf[OF call(3) wct] by blast
  obtain sg1 tr where typed: "stmt_typing ct (mreceiver ?ns # mparams ?ns) (mscope ?ns) (mbody_stmt ?mb) sg1"
    and ret: "gget sg1 (mreturn ?mb) = Some tr" "qualified_type_subtype ct tr (mret ?ns)"
    using wf by (auto simp: wf_method_def Let_def)
  have "qualifier_typable_context ?r (sqtype (mreceiver ?ns)) ?r"
    using receiver_qualifier[OF qual st(9)] ref by (auto simp: method_refines_def)
  then have recv: "value_typed ct h ?r (Iot k) (mreceiver ?ns)"
    using obj recv_base by (auto simp: value_typed_ref)
  have args_typed: "list_all2 (value_typed ct h ctx) vs ts" using env_typed_args[OF env st(4) call(4)] .
  have args_base: "list_all2 (value_typed ct h ?r) vs (mparams ?ms)"
    by (rule list_all2_trans[OF _ args_typed st(10)]) (rule parameter_value[OF qual])
  have params: "list_all2 (\<lambda>t u. \<forall>h v. value_typed ct h ?r v t \<longrightarrow> value_typed ct h ?r v u)
      (mparams ?ms) (mparams ?ns)"
    using ref unfolding method_refines_def by blast
  have "list_all2 (value_typed ct h ?r) vs (mparams ?ns)"
    by (rule list_all2_trans[OF _ args_base params]) blast
  then have "env_typed ct h ?r (mkr_env (Iot k # vs)) (mreceiver ?ns # mparams ?ns)"
    using recv obj by (auto simp: env_typed_def runtime_getVal_def gget_def r_muttype_def)
  with body[OF typed scope] have h': "wf_heap ct h'" "env_typed ct h' ?r rg'' sg1" "heap_preserved h h'" by auto
  have "value_typed ct h' ?r v (mret ?ns)"
    using value_subtype[OF ret(2) env_typed_value[OF h'(2) call(5) ret(1)]] .
  then have "value_typed ct h' ?r v (mret ?ms)" using ref by (auto simp: method_refines_def)
  then have "value_typed ct h' ctx v tx" using value_subtype[OF st(8) return_value[OF qual]] by blast
  then show ?thesis using h' st(1) env_typed_update[OF env_typed_heap[OF env h'(3)] st(2,5)] by blast
qed

section \<open>Preservation under evaluation\<close>

lemma successful_state_eval:
  assumes "eval_stmt ct rg h s OK rg' h'" "stmt_typing ct sg mt s sg'"
    "state_scope mt" "wf_class_table ct" "wf_heap ct h" "env_typed ct h ctx rg sg"
  shows "wf_heap ct h' \<and> env_typed ct h' ctx rg' sg' \<and> heap_preserved h h'"
  using assms
proof (induction "ct" rg h s "OK" rg' h' arbitrary: sg mt sg' ctx rule: eval_stmt.induct)
  case SBS_Skip
  then show ?case by (auto elim: stmt_typing.cases)
next
  case SBS_Local
  then show ?case by (auto elim: stmt_typing.cases intro: env_typed_local)
next
  case SBS_Assign
  then show ?case
    by (auto elim!: stmt_typing.cases intro: env_typed_update value_subtype eval_expr_typed)
next
  case SBS_FldWrite
  then show ?case by (meson eval_write_preservation)
next
  case SBS_New
  then show ?case using eval_new_preservation by fastforce
next
  case SBS_Call
  note ev = SBS_Call.hyps
  note pre = SBS_Call.prems
  note bindings = ev(3)[THEN conjunct2] ev(4,5,7,11)
  note body = ev(9)[OF _ _ pre(3,4), unfolded bindings]
  from eval_call_preservation[OF pre(3,4,5,1,2) ev(1,2) ev(3)[THEN conjunct1] ev(6)
      ev(10)[unfolded bindings] body]
  show ?case unfolding bindings .
next
  case (SBS_Seq ct rg h s1 rg0 h0 s2 rg' h')
  obtain sg0 where t1: "stmt_typing ct sg mt s1 sg0" and t2: "stmt_typing ct sg0 mt s2 sg'"
    using SBS_Seq.prems(1) by (cases rule: stmt_typing.cases) auto
  have mid: "wf_heap ct h0" "env_typed ct h0 ctx rg0 sg0" "heap_preserved h h0"
    using SBS_Seq.hyps(2)[OF t1 SBS_Seq.prems(2-5)] by auto
  have out: "wf_heap ct h'" "env_typed ct h' ctx rg' sg'" "heap_preserved h0 h'"
    using SBS_Seq.hyps(4)[OF t2 SBS_Seq.prems(2,3) mid(1,2)] by auto
  then show ?case using heap_preserved_trans[OF mid(3) out(3)] by blast
qed

lemma immutable_reachability:
  assumes "reachable_abs ct h k l" "wf_heap ct h"
    "gget h k = Some (mkObj (mkruntime_type Imm_r c) vs)"
  shows "\<exists>d ws. gget h l = Some (mkObj (mkruntime_type Imm_r d) ws)"
  using assms
proof (induction arbitrary: c vs rule: reachable_abs.induct)
  case (1 l ct)
  then show ?case by blast
next
  case (2 l1 h l0 qr c_edge vs_edge f ct)
  then have qr: "qr = Imm_r" by simp
  obtain ds where cf: "CollectFields ct c_edge ds"
    and fields: "list_all2 (field_value_typed ct h Imm_r) vs_edge ds"
    using wf_heap_obj[OF "2.prems"(1) "2.hyps"(2)] qr by auto
  obtain fd where fd: "FieldLookup ct c_edge f fd"
    "mutability (ftype fd) = RDM_f \<or> mutability (ftype fd) = Imm_f"
    using "2.hyps"(4) unfolding sf_mutability_rel_def by blast
  have "gget ds f = Some fd" using cf fd by (auto elim: FieldLookup.cases dest: collect_fields_unique)
  then have "field_value_typed ct h Imm_r (Iot l1) fd"
    by (rule get_list_all2D[OF fields "2.hyps"(3)])
  then obtain r ws where "gget h l1 = Some (mkObj r ws)" "rqtype r = Imm_r"
    using fd(2) by (auto simp: field_value_typed_def value_typed_ref qualifier_context_iff vpa_mutability_rec_fld_def)
  then show ?case by (cases r) auto
next
  case (3 ct h l0 l1 l2)
  then show ?case by blast
qed


theorem concrete_state_preservation:
  "runtime_getObj h root = Some (mkObj (mkruntime_type Imm_r C0) vals0) \<Longrightarrow>
   reachable_abs CT h root l \<Longrightarrow>
   wf_r_config CT sG rG h \<Longrightarrow>
   stmt_typing CT sG ConcreteState stmt sG' \<Longrightarrow>
   eval_stmt CT rG h stmt OK rG' h' \<Longrightarrow>
   runtime_getObj h l = Some (mkObj (mkruntime_type qr C) vals) \<Longrightarrow>
   \<exists>vals'. runtime_getObj h' l = Some (mkObj (mkruntime_type qr C) vals') \<and> gget vals f = gget vals' f"
proof -
  assume root: "runtime_getObj h root = Some (mkObj (mkruntime_type Imm_r C0) vals0)"
    and path: "reachable_abs CT h root l" and config: "wf_r_config CT sG rG h"
    and typing: "stmt_typing CT sG ConcreteState stmt sG'"
    and eval: "eval_stmt CT rG h stmt OK rG' h'"
    and obj: "runtime_getObj h l = Some (mkObj (mkruntime_type qr C) vals)"
  obtain ctx where w: "wf_class_table CT" "wf_heap CT h" "env_typed CT h ctx rG sG"
    using wf_config_env[OF config] .
  have "qr = Imm_r" using immutable_reachability[OF path w(2) root] obj by auto
  moreover have "heap_preserved h h'"
    using successful_state_eval[OF eval typing _ w] by (simp add: state_scope_def)
  ultimately show ?thesis using obj unfolding heap_preserved_def by force
qed
end
