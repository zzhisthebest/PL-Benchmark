theory Task
  imports Rodot_Config
begin
fun config_stack where "config_stack (config_mk t s h e l) = s"
fun config_trm where "config_trm (config_mk t s h e l) = t"
fun config_heap where "config_heap (config_mk t s h e l) = h"
fun config_env where "config_env (config_mk t s h e l) = e"
fun stack_append where "stack_append stack_nil s = s" | "stack_append (stack_cons f p) s = stack_cons f (stack_append p s)"
definition frame_within where "frame_within c m = (\<forall>k d. k \<le> m \<longrightarrow> red_closure c k d \<longrightarrow> (\<exists>s. config_stack d = stack_append s (config_stack c)))"
definition frame_end_in where "frame_end_in c m d = (red_closure c m d \<and> frame_within c m \<and> config_stack d=config_stack c \<and> (\<exists>w. config_trm d=trm_var (avar_f w)))"

lemma red_stack_suffix:
  assumes "red b d" and "config_stack b = stack_append s base"
  shows "(\<exists>p. config_stack d = stack_append p base) \<or>
    (config_stack b = base \<and> (\<exists>w. config_trm b = trm_var (avar_f w)))"
  using assms
proof (cases rule: red.cases)
  case (red_let_push t body fs h e lv)
  with assms(2) show ?thesis
    by (auto intro!: exI[where x="stack_cons (frame_let body) s"])
next
  case red_let_var
  with assms(2) show ?thesis by (cases s) auto
qed (use assms(2) in auto)

lemma frame_within_before_end:
  assumes "\<not> (\<exists>j b. frame_end_in c j b \<and> j < k)"
  shows "frame_within c k"
  using assms
proof (induction k)
  case 0
  then show ?case
    unfolding frame_within_def by (auto elim: red_closure.cases intro!: exI[where x=stack_nil])
next
  case (Suc k)
  have within: "frame_within c k" using Suc by (meson less_SucI)
  show ?case
    unfolding frame_within_def
  proof (intro allI impI)
    fix n d
    assume "n \<le> Suc k" and steps: "red_closure c n d"
    show "\<exists>s. config_stack d = stack_append s (config_stack c)"
    proof (cases "n \<le> k")
      case True
      with within steps show ?thesis unfolding frame_within_def by blast
    next
      case False
      with \<open>n \<le> Suc k\<close> have "n = Suc k" by simp
      with steps obtain b where cb: "red_closure c k b" and bd: "red b d"
        by (auto elim: red_closure.cases)
      from within cb obtain p where "config_stack b = stack_append p (config_stack c)"
        unfolding frame_within_def by blast
      from red_stack_suffix[OF bd this] within cb Suc.prems show ?thesis
        unfolding frame_end_in_def by blast
    qed
  qed
qed

lemma red_changes_binding_only_by_write:
  assumes step: "red b d"
    and before: "binds y i (config_heap b)"
    and after: "\<not> binds y i (config_heap d)"
  shows "\<exists>w f v. config_trm b = trm_write (avar_f w) f (avar_f v) \<and>
    binds w y (config_env b)"
  using step
proof (cases rule: red.cases)
  case red_write
  with before after show ?thesis
    unfolding heap_update_def by auto
qed (use before after in
  \<open>auto simp: binds_def fresh_in_config_def dom_env_def fset_of_list.rep_eq
    map_of_eq_None_iff[symmetric] split: if_splits\<close>)

lemma red_closure_changes_binding_only_by_write:
  assumes "red_closure c k d"
    and "binds y i (config_heap c)" and "\<not> binds y i (config_heap d)"
  shows "\<exists>j b w f v. j < k \<and> red_closure c j b \<and>
    config_trm b = trm_write (avar_f w) f (avar_f v) \<and>
    binds w y (config_env b)"
  using assms
proof (induction rule: red_closure.induct)
  case 1
  then show ?case by contradiction
next
  case (2 c n b d)
  then show ?case
    by (meson lessI less_SucI red_changes_binding_only_by_write)
qed

lemma sef_top_split:
  assumes "mode_sef' md = mode_sef_guarantee" and "mode_has_mutability' md"
  shows "subtyp md g objctx_empty e typ_top (typ_or typ_nocap (mut_marker b))"
proof -
  from assms have "mode_top_nm' md = mode_top_nm_subtype \<or>
    mode_top_nm' md = mode_top_nm_complement"
    by (cases md) (simp_all add: mode_sef'_def mode_has_mutability'_def mode_top_nm'_def)
  then show ?thesis
  proof
    assume "mode_top_nm' md = mode_top_nm_subtype"
    then show ?thesis by (rule subtyp_nocap_mut_top_boundless)
  next
    assume "mode_top_nm' md = mode_top_nm_complement"
    then have split: "subtyp md g objctx_empty e typ_top
        (typ_or typ_nocap (mut_marker typ_bot))"
      by (rule subtyp_nocap_mut_top_complement)
    have marker: "subtyp md g objctx_empty e (mut_marker typ_bot) (mut_marker b)"
      by (rule subtyp_typ) (simp_all add: subtyp_bot)
    have "subtyp md g objctx_empty e (typ_or typ_nocap (mut_marker typ_bot))
        (typ_or typ_nocap (mut_marker b))"
      by (intro subtyp_or2 subtyp_or11 subtyp_trans[OF marker] subtyp_or12)
    from split this show ?thesis by (rule subtyp_trans)
  qed
qed

lemma sef_erase_marker_subtyp:
  assumes mode: "mode_sef' md = mode_sef_guarantee" "mode_has_mutability' md"
    and pure: "subtyp md g objctx_empty e typ_nocap T"
    and with_marker: "subtyp md g objctx_empty e (typ_and R (mut_marker b)) T"
  shows "subtyp md g objctx_empty e R T"
proof -
  have split: "subtyp md g objctx_empty e R
      (typ_and R (typ_or typ_nocap (mut_marker b)))"
    by (intro subtyp_and2 subtyp_refl subtyp_trans[OF subtyp_top sef_top_split[OF mode]])
  have branches: "subtyp md g objctx_empty e
      (typ_or (typ_and R typ_nocap) (typ_and R (mut_marker b))) T"
    by (intro subtyp_or2 subtyp_trans[OF subtyp_and12 pure] with_marker)
  from split have "subtyp md g objctx_empty e R
      (typ_or (typ_and R typ_nocap) (typ_and R (mut_marker b)))"
    by (rule subtyp_trans[OF _ subtyp_dist])
  from this branches show ?thesis by (rule subtyp_trans)
qed

lemma
  "ty_var md g go e x T \<Longrightarrow> True"
  and "subtyp md g go e S T \<Longrightarrow> True"
  and incap_result_accepts_nocap:
    "ty_incap md g go e S T \<Longrightarrow> subtyp md g go e typ_nocap T"
  by (induct rule: ty_var_subtyp_ty_incap.inducts)
    (auto intro: subtyp_top subtyp_refl subtyp_nocap_typ subtyp_nocap_met
      subtyp_nocap_fld subtyp_nocap_bnd subtyp_and2 subtyp_nocap_fun
      subtyp_trans[OF _ subtyp_or11])

inductive_cases typed_method_cases: "ty_def md g go e (def_met m t) D"

abbreviation var_type_with_marker where
  "var_type_with_marker md g e y B T \<equiv>
    \<exists>R. ty_var md g objctx_empty e y R \<and>
      subtyp md g objctx_empty e (typ_and R (mut_marker B)) T"

lemma sef_mutability_incap_mode:
  "mode_sef' md = mode_sef_guarantee \<Longrightarrow> mode_has_mutability' md
    \<Longrightarrow> mode_incap' md = mode_incap_nocap"
  by (cases md) (simp_all add: mode_sef'_def mode_has_mutability'_def mode_incap'_def)

lemma sef_open_type_transfer:
  assumes mode: "mode_sef' md = mode_sef_guarantee" "mode_has_mutability' md"
    and pure: "subtyp md g objctx_empty e typ_nocap T"
    and witness: "var_type_with_marker md g e y B T"
  shows "ty_var md g objctx_empty e y T"
proof -
  from witness obtain R where "ty_var md g objctx_empty e y R"
    "subtyp md g objctx_empty e (typ_and R (mut_marker B)) T" by blast
  then show ?thesis by (rule ty_var_sub[OF _ sef_erase_marker_subtyp[OF mode pure]])
qed

lemma
  var_type_marker_transfer:
    "ty_var md g go e x T \<Longrightarrow>
      mode_sef' md = mode_sef_guarantee \<Longrightarrow> mode_has_mutability' md \<Longrightarrow>
      (\<And>U. ctx_binds x U g \<Longrightarrow> var_type_with_marker md g e y B U) \<Longrightarrow>
      (\<And>U. typ_indep (avar_b 0) U \<Longrightarrow>
        tyq_typ e (open_rec_typ 0 x U) (open_rec_typ 0 y U)) \<Longrightarrow>
      (\<And>U. typ_indep (avar_b 0) U \<Longrightarrow>
        tyq_typ e (open_rec_typ 0 y U) (open_rec_typ 0 x U)) \<Longrightarrow>
      var_type_with_marker md g e y B T"
  and "subtyp md g go e S T \<Longrightarrow> True"
  and "ty_incap md g go e S T \<Longrightarrow> True"
proof (induct rule: ty_var_subtyp_ty_incap.inducts)
  case ty_var_var
  then show ?case by blast
next
  case (ty_rec_intro md g e x T)
  have tm: "var_type_with_marker md g e y B (open_rec_typ 0 x T)"
    using ty_rec_intro by blast
  have mode: "mode_incap' md = mode_incap_nocap"
    by (rule sef_mutability_incap_mode[OF ty_rec_intro.prems(1,2)])
  have "ty_incap md g objctx_empty e (open_rec_typ 0 x T) (open_rec_typ 0 x T)"
    using ty_rec_intro mode by (simp add: mode_has_incap'_def)
  then have pure_x: "subtyp md g objctx_empty e typ_nocap (open_rec_typ 0 x T)"
    by (rule incap_result_accepts_nocap)
  have coerce: "subtyp md g objctx_empty e (open_rec_typ 0 x T) (open_rec_typ 0 y T)"
    by (rule subtyp_tyq[OF ty_rec_intro.prems(4)[OF ty_rec_intro.hyps(3)]])
  have opened: "ty_var md g objctx_empty e y (open_rec_typ 0 y T)"
    by (rule ty_var_sub[OF sef_open_type_transfer[OF ty_rec_intro.prems(1,2) pure_x tm] coerce])
  have strip: "ty_incap md g objctx_empty e (open_rec_typ 0 y T) (open_rec_typ 0 y T)"
    by (rule ty_incap_nocap[OF mode subtyp_trans[OF pure_x coerce]])
  have "ty_var md g objctx_empty e y (typ_bnd T)"
    using strip by (intro ty_var_subtyp_ty_incap.intros(2)[OF opened ty_rec_intro.hyps(3)]) blast
  then show ?case using subtyp_and11 by blast
next
  case (ty_rec_elim md g e x T)
  have tm: "var_type_with_marker md g e y B (typ_bnd T)" using ty_rec_elim by blast
  have "ty_var md g objctx_empty e y (typ_bnd T)"
    by (rule sef_open_type_transfer[OF ty_rec_elim.prems(1,2) subtyp_nocap_bnd tm])
  then have opened: "ty_var md g objctx_empty e y (open_rec_typ 0 y T)"
    by (rule ty_var_subtyp_ty_incap.intros(3)[OF _ ty_rec_elim.hyps(3)])
  have coerce: "subtyp md g objctx_empty e (open_rec_typ 0 y T) (open_rec_typ 0 x T)"
    by (rule subtyp_tyq[OF ty_rec_elim.prems(5)[OF ty_rec_elim.hyps(3)]])
  have "ty_var md g objctx_empty e y (open_rec_typ 0 x T)"
    by (rule ty_var_sub[OF opened coerce])
  then show ?case using subtyp_and11 by blast
next
  case (ty_var_and md g e x S T)
  from ty_var_and obtain U V where
    types: "ty_var md g objctx_empty e y U" "ty_var md g objctx_empty e y V"
    and below: "subtyp md g objctx_empty e (typ_and U (mut_marker B)) S"
      "subtyp md g objctx_empty e (typ_and V (mut_marker B)) T"
    by blast
  from types have "ty_var md g objctx_empty e y (typ_and U V)"
    by (rule ty_var_subtyp_ty_incap.intros(4))
  moreover have "subtyp md g objctx_empty e
      (typ_and (typ_and U V) (mut_marker B)) (typ_and S T)"
  proof (rule subtyp_and2)
    have "subtyp md g objctx_empty e (typ_and (typ_and U V) (mut_marker B)) (typ_and U (mut_marker B))"
      by (rule subtyp_and2[OF subtyp_trans[OF subtyp_and11 subtyp_and11] subtyp_and12])
    then show "subtyp md g objctx_empty e (typ_and (typ_and U V) (mut_marker B)) S"
      by (rule subtyp_trans[OF _ below(1)])
  next
    have "subtyp md g objctx_empty e (typ_and (typ_and U V) (mut_marker B)) (typ_and V (mut_marker B))"
      by (rule subtyp_and2[OF subtyp_trans[OF subtyp_and11 subtyp_and12] subtyp_and12])
    then show "subtyp md g objctx_empty e (typ_and (typ_and U V) (mut_marker B)) T"
      by (rule subtyp_trans[OF _ below(2)])
  qed
  ultimately show ?case by blast
next
  case (ty_var_sub md g e x S T)
  have "var_type_with_marker md g e y B S" using ty_var_sub by blast
  then show ?case using ty_var_sub.hyps(3) subtyp_trans by blast
next
  case (ty_var_mut_top md g e x T)
  from ty_var_mut_top obtain R where "ty_var md g objctx_empty e y R" by blast
  moreover have "subtyp md g objctx_empty e (mut_marker B) (mut_marker typ_top)"
    by (intro subtyp_typ allI) (simp_all add: subtyp_refl subtyp_top)
  ultimately show ?case using subtyp_trans[OF subtyp_and12] by blast
qed simp_all

fun map_type_avars :: "(nat \<Rightarrow> avar \<Rightarrow> avar) \<Rightarrow> typ \<Rightarrow> typ"
    and map_dec_avars :: "(nat \<Rightarrow> avar \<Rightarrow> avar) \<Rightarrow> dec \<Rightarrow> dec" where
  "map_type_avars f typ_top = typ_top"
| "map_type_avars f typ_bot = typ_bot"
| "map_type_avars f typ_nocap = typ_nocap"
| "map_type_avars f (typ_rcd D) = typ_rcd (map_dec_avars f D)"
| "map_type_avars f (typ_and S T) = typ_and (map_type_avars f S) (map_type_avars f T)"
| "map_type_avars f (typ_or S T) = typ_or (map_type_avars f S) (map_type_avars f T)"
| "map_type_avars f (typ_sel a A b) = typ_sel (f 0 a) A (f 0 b)"
| "map_type_avars f (typ_bnd T) = typ_bnd (map_type_avars (f \<circ> Suc) T)"
| "map_type_avars f (typ_fun S T) = typ_fun (map_type_avars f S) (map_type_avars (f \<circ> Suc) T)"
| "map_dec_avars f (dec_typ A S T) = dec_typ A (map_type_avars (f \<circ> Suc) S) (map_type_avars (f \<circ> Suc) T)"
| "map_dec_avars f (dec_fld a S T) = dec_fld a (map_type_avars f S) (map_type_avars f T)"
| "map_dec_avars f (dec_met m C Z R) =
    dec_met m (map_type_avars (f \<circ> Suc) C) (map_type_avars f Z) (map_type_avars (f \<circ> Suc \<circ> Suc) R)"

lemma open_type_by_mapping:
  "open_rec_typ n x T = map_type_avars (\<lambda>k. open_rec_avar (n + k) x) T"
  and open_dec_by_mapping:
  "open_rec_dec n x D = map_dec_avars (\<lambda>k. open_rec_avar (n + k) x) D"
  by (induct T and D arbitrary: n and n rule: typ.induct dec.induct)
    (simp_all add: comp_def)

lemma open_mapped_type:
  "open_rec_typ n x (map_type_avars f T) =
    map_type_avars (\<lambda>k a. open_rec_avar (n + k) x (f k a)) T"
  and open_mapped_dec:
  "open_rec_dec n x (map_dec_avars f D) =
    map_dec_avars (\<lambda>k a. open_rec_avar (n + k) x (f k a)) D"
  by (induct T and D arbitrary: n f and n f rule: typ.induct dec.induct)
    (simp_all add: comp_def)

definition equivalent_type_openings where
  "equivalent_type_openings e n f g \<longleftrightarrow>
    (\<forall>k a. a \<noteq> avar_b (n + k) \<longrightarrow> f k a = g k a) \<and>
    (\<forall>k a. f k a = g k a \<or>
      (\<exists>x y. f k a = avar_f x \<and> g k a = avar_f y \<and> tyq_var e x y))"

lemma equivalent_type_openings_shift:
  "equivalent_type_openings e n f g \<Longrightarrow>
    equivalent_type_openings e (Suc n) (f \<circ> Suc) (g \<circ> Suc)"
  by (auto simp: equivalent_type_openings_def)

lemma equivalent_type_openings_open:
  assumes related: "equivalent_type_openings e n f g"
  shows "equivalent_type_openings e n
    (\<lambda>k a. open_rec_avar (m + k) x (f k a))
    (\<lambda>k a. open_rec_avar (m + k) x (g k a))"
  unfolding equivalent_type_openings_def
proof (intro conjI allI impI)
  fix k a
  assume other: "a \<noteq> avar_b (n + k)"
  from related other have "f k a = g k a"
    by (auto simp: equivalent_type_openings_def)
  then show "open_rec_avar (m + k) x (f k a) = open_rec_avar (m + k) x (g k a)"
    by simp
next
  fix k a
  from related have "f k a = g k a \<or>
    (\<exists>u v. f k a = avar_f u \<and> g k a = avar_f v \<and> tyq_var e u v)"
    unfolding equivalent_type_openings_def by blast
  then show "open_rec_avar (m + k) x (f k a) = open_rec_avar (m + k) x (g k a) \<or>
    (\<exists>u v. open_rec_avar (m + k) x (f k a) = avar_f u \<and>
      open_rec_avar (m + k) x (g k a) = avar_f v \<and> tyq_var e u v)"
    by auto
qed

lemma equivalent_openings_normal_selection:
  assumes "equivalent_type_openings e n f g" "b \<noteq> avar_b n"
  shows "tyq_typ e (typ_sel (f 0 a) (typ_label_normal A) (f 0 b))
                  (typ_sel (g 0 a) (typ_label_normal A) (g 0 b))"
proof -
  from assms have "f 0 b = g 0 b"
    by (auto simp: equivalent_type_openings_def)
  moreover from assms have "f 0 a = g 0 a \<or>
    (\<exists>x y. f 0 a = avar_f x \<and> g 0 a = avar_f y \<and> tyq_var e x y)"
    by (auto simp: equivalent_type_openings_def)
  ultimately show ?thesis by (auto intro: tyq_typ_sel tyq_typ_sel_normal)
qed

lemma tyq_mapped_binder:
  assumes "equivalent_type_openings e n f g"
    and inner: "\<And>F G. equivalent_type_openings e (Suc n) F G \<Longrightarrow>
      tyq_typ e (map_type_avars F T) (map_type_avars G T)"
  shows "\<forall>x. tyq_typ e (open_rec_typ 0 x (map_type_avars (f \<circ> Suc) T))
    (open_rec_typ 0 x (map_type_avars (g \<circ> Suc) T))"
proof
  fix x
  have "equivalent_type_openings e (Suc n) (f \<circ> Suc) (g \<circ> Suc)"
    using assms(1) by (rule equivalent_type_openings_shift)
  then have "equivalent_type_openings e (Suc n)
      (\<lambda>k a. open_rec_avar (0 + k) x ((f \<circ> Suc) k a))
      (\<lambda>k a. open_rec_avar (0 + k) x ((g \<circ> Suc) k a))"
    by (rule equivalent_type_openings_open)
  from inner[OF this] show "tyq_typ e (open_rec_typ 0 x (map_type_avars (f \<circ> Suc) T))
    (open_rec_typ 0 x (map_type_avars (g \<circ> Suc) T))"
    by (simp only: open_mapped_type)
qed

lemma tyq_mapped_method_result:
  assumes "equivalent_type_openings e n f g"
    and inner: "\<And>F G. equivalent_type_openings e (Suc (Suc n)) F G \<Longrightarrow>
      tyq_typ e (map_type_avars F T) (map_type_avars G T)"
  shows "\<forall>x y. tyq_typ e
      (open_rec_typ 0 x (open_rec_typ 1 y (map_type_avars (f \<circ> Suc \<circ> Suc) T)))
      (open_rec_typ 0 x (open_rec_typ 1 y (map_type_avars (g \<circ> Suc \<circ> Suc) T)))"
proof (intro allI)
  fix x y
  have "equivalent_type_openings e (Suc (Suc n)) (f \<circ> Suc \<circ> Suc) (g \<circ> Suc \<circ> Suc)"
    using equivalent_type_openings_shift[OF equivalent_type_openings_shift[OF assms(1)]]
    by (simp only: comp_assoc)
  then have "equivalent_type_openings e (Suc (Suc n))
      (\<lambda>k a. open_rec_avar (1 + k) y ((f \<circ> Suc \<circ> Suc) k a))
      (\<lambda>k a. open_rec_avar (1 + k) y ((g \<circ> Suc \<circ> Suc) k a))"
    by (rule equivalent_type_openings_open)
  then have "equivalent_type_openings e (Suc (Suc n))
      (\<lambda>k a. open_rec_avar (0 + k) x (open_rec_avar (1 + k) y ((f \<circ> Suc \<circ> Suc) k a)))
      (\<lambda>k a. open_rec_avar (0 + k) x (open_rec_avar (1 + k) y ((g \<circ> Suc \<circ> Suc) k a)))"
    by (rule equivalent_type_openings_open)
  from inner[OF this] show "tyq_typ e
      (open_rec_typ 0 x (open_rec_typ 1 y (map_type_avars (f \<circ> Suc \<circ> Suc) T)))
      (open_rec_typ 0 x (open_rec_typ 1 y (map_type_avars (g \<circ> Suc \<circ> Suc) T)))"
    by (simp only: open_mapped_type)
qed

lemma tyq_independent_openings:
  assumes "typ_indep v T" "v = avar_b n" "equivalent_type_openings e n f g"
  shows "tyq_typ e (map_type_avars f T) (map_type_avars g T)"
  using assms
proof (induction arbitrary: n f g rule: typ_indep.induct)
  case (typ_indep_nulary T v)
  from typ_indep_nulary.hyps show ?case
    by (cases rule: typ_nulary.cases) (auto intro: tyq_typ_nulary typ_nulary.intros)
next
  case typ_indep_sel
  then show ?case
    by (auto simp: equivalent_type_openings_def intro: tyq_typ_sel)
next
  case (typ_indep_typ_b i S T A)
  have same: "i = n" using typ_indep_typ_b.prems(1) by simp
  have lower: "\<And>F G. equivalent_type_openings e (Suc n) F G \<Longrightarrow>
      tyq_typ e (map_type_avars F S) (map_type_avars G S)"
    using typ_indep_typ_b.IH(1) same by simp
  have upper: "\<And>F G. equivalent_type_openings e (Suc n) F G \<Longrightarrow>
      tyq_typ e (map_type_avars F T) (map_type_avars G T)"
    using typ_indep_typ_b.IH(2) same by simp
  show ?case unfolding map_type_avars.simps map_dec_avars.simps
    by (rule tyq_typ_typ[OF tyq_mapped_binder[OF typ_indep_typ_b.prems(2) lower]
      tyq_mapped_binder[OF typ_indep_typ_b.prems(2) upper]])
next
  case (typ_indep_fun_b i S T)
  have same: "i = n" using typ_indep_fun_b.prems(1) by simp
  have result: "\<And>F G. equivalent_type_openings e (Suc n) F G \<Longrightarrow>
      tyq_typ e (map_type_avars F T) (map_type_avars G T)"
    using typ_indep_fun_b.IH(2) same by simp
  have arg: "tyq_typ e (map_type_avars f S) (map_type_avars g S)"
    using typ_indep_fun_b.IH(1) same typ_indep_fun_b.prems(2) by blast
  show ?case unfolding map_type_avars.simps
    by (rule tyq_typ_fun[OF arg tyq_mapped_binder[OF typ_indep_fun_b.prems(2) result]])
next
  case (typ_indep_bnd_b i T)
  have same: "i = n" using typ_indep_bnd_b.prems(1) by simp
  have inner: "\<And>F G. equivalent_type_openings e (Suc n) F G \<Longrightarrow>
      tyq_typ e (map_type_avars F T) (map_type_avars G T)"
    using typ_indep_bnd_b.IH same by simp
  show ?case unfolding map_type_avars.simps
    by (rule tyq_typ_bnd[OF tyq_mapped_binder[OF typ_indep_bnd_b.prems(2) inner]])
next
  case (typ_indep_met_b i C Z R m)
  have same: "i = n" using typ_indep_met_b.prems(1) by simp
  have recv: "\<And>F G. equivalent_type_openings e (Suc n) F G \<Longrightarrow>
      tyq_typ e (map_type_avars F C) (map_type_avars G C)"
    using typ_indep_met_b.IH(1) same by simp
  have arg: "tyq_typ e (map_type_avars f Z) (map_type_avars g Z)"
    using typ_indep_met_b.IH(2) same typ_indep_met_b.prems(2) by blast
  have result: "\<And>F G. equivalent_type_openings e (Suc (Suc n)) F G \<Longrightarrow>
      tyq_typ e (map_type_avars F R) (map_type_avars G R)"
    using typ_indep_met_b.IH(3) same by simp
  show ?case unfolding map_type_avars.simps map_dec_avars.simps
    by (rule tyq_typ_met[OF tyq_mapped_binder[OF typ_indep_met_b.prems(2) recv]
      arg tyq_mapped_method_result[OF typ_indep_met_b.prems(2) result]])
qed (auto intro:
    tyq_typ_andor[OF typ_andor.intros(1)] tyq_typ_andor[OF typ_andor.intros(2)]
    tyq_typ_fld tyq_typ_typ tyq_typ_fun tyq_typ_bnd tyq_typ_met
    equivalent_type_openings_shift equivalent_type_openings_open equivalent_openings_normal_selection)

lemma tyq_open_independent:
  assumes related: "tyq_var e x y" and independent: "typ_indep (avar_b n) T"
  shows "tyq_typ e (open_rec_typ n x T) (open_rec_typ n y T)"
  unfolding open_type_by_mapping
proof (rule tyq_independent_openings[OF independent refl])
  show "equivalent_type_openings e n (\<lambda>k. open_rec_avar (n + k) x)
      (\<lambda>k. open_rec_avar (n + k) y)"
    unfolding equivalent_type_openings_def
  proof (intro conjI allI impI)
    fix k a
    assume "a \<noteq> avar_b (n + k)"
    then show "open_rec_avar (n + k) x a = open_rec_avar (n + k) y a"
      by (cases a) auto
  next
    fix k a
    show "open_rec_avar (n + k) x a = open_rec_avar (n + k) y a \<or>
      (\<exists>u v. open_rec_avar (n + k) x a = avar_f u \<and>
        open_rec_avar (n + k) y a = avar_f v \<and> tyq_var e u v)"
      using related by (cases a) auto
  qed
qed

inductive_simps ctx_binding_simps:
  "ctx_binds x T ctx_empty"
  "ctx_binds x T (ctx_push g y k U)"
  "ctx_binds x T (ctx_stop g)"
  "ctx_binds x T (ctx_hide g)"

lemma ctx_binding_unique:
  assumes "ctx_binds x S g" "ctx_binds x T g"
  shows "S = T"
  using assms by (induction g) (auto simp: ctx_binding_simps)

lemma sef_type_transfer_to_alias:
  assumes mode: "mode_sef' md = mode_sef_guarantee" "mode_has_mutability' md"
    and orig: "ty_var md g objctx_empty e x T"
    and pure: "subtyp md g objctx_empty e typ_nocap T"
    and related: "tyq_var e x y"
    and binding: "ctx_binds x (typ_and R (mut_marker B)) g"
    and alias_type: "ty_var md g objctx_empty e y R"
  shows "ty_var md g objctx_empty e y T"
proof -
  have "var_type_with_marker md g e y B T"
  proof (rule var_type_marker_transfer[OF orig mode])
    fix U
    assume u: "ctx_binds x U g"
    have "U = typ_and R (mut_marker B)" by (rule ctx_binding_unique[OF u binding])
    with alias_type show "var_type_with_marker md g e y B U" using subtyp_refl by blast
  next
    fix U
    assume "typ_indep (avar_b 0) U"
    from related this show "tyq_typ e (open_rec_typ 0 x U) (open_rec_typ 0 y U)"
      by (rule tyq_open_independent)
  next
    fix U
    assume "typ_indep (avar_b 0) U"
    from tyq_var_sym[OF related] this show "tyq_typ e (open_rec_typ 0 y U) (open_rec_typ 0 x U)"
      by (rule tyq_open_independent)
  qed
  with mode pure show ?thesis by (meson sef_open_type_transfer)
qed

lemma ctx_binds_dom:
  "ctx_binds x T g \<Longrightarrow> x |\<in>| ctx_dom g"
  by (induction rule: ctx_binds.induct) auto

lemma ctx_binding_after:
  "ctx_binds_k_after x k T g h \<Longrightarrow> ctx_binds x T g"
  by (induction rule: ctx_binds_k_after.induct) (auto intro: ctx_binds.intros)

inductive_simps ctx_ok_push_iff: "ctx_ok (ctx_push g x k T)"

lemma ctx_ok_push_preserves_binding:
  assumes "ctx_ok (ctx_push g x k T)" "ctx_binds y U g"
  shows "ctx_binds y U (ctx_push g x k T)"
  using assms ctx_binds_dom[OF assms(2)]
  by (auto simp: ctx_ok_push_iff ctx_binding_simps)

lemma ctx_binding_after_earlier:
  "ctx_binds_k_after x k T g h \<Longrightarrow> ctx_ok g \<Longrightarrow>
    ctx_binds y U h \<Longrightarrow> ctx_binds y U g"
  by (induction rule: ctx_binds_k_after.induct)
    (meson ctx_ok_push_iff ctx_ok_push_preserves_binding)+

lemma renv_corr_binding_types:
  assumes "renv_corr md g e" "ctx_ok g" "binds x p e"
  obtains S T where "ctx_binds x S g" "ctx_binds p T g" "typ_corr md S T"
proof -
  have "\<exists>S T. ctx_binds x S g \<and> ctx_binds p T g \<and> typ_corr md S T"
    using assms
  proof (induction rule: renv_corr.induct)
    case 1
    then show ?case by (simp add: binds_def)
  next
    case (2 w tw g h y ty j md e)
    show ?case
    proof (cases "x = w")
      case True
      with "2.prems" have "p = y" by (simp add: binds_def)
      from "2.hyps"(2) have "ctx_binds y ty h" by (rule ctx_binding_after)
      from "2.hyps"(1) "2.prems"(1) this have "ctx_binds y ty g"
        by (rule ctx_binding_after_earlier)
      moreover from "2.hyps"(1) have "ctx_binds w tw g" by (rule ctx_binding_after)
      ultimately show ?thesis using True \<open>p = y\<close> "2.hyps"(3) by blast
    next
      case False
      with "2.prems" have "binds x p e" by (simp add: binds_def)
      with "2.IH" "2.prems"(1) show ?thesis by blast
    qed
  qed
  with that show thesis by blast
qed

lemma sef_transfer_reference_to_location:
  assumes mode: "mode_sef' md = mode_sef_guarantee" "mode_has_mutability' md"
    and corr: "renv_corr md g e" "ctx_ok g" "binds x p e"
    and typing: "ty_var md g objctx_empty e x T"
    and pure: "subtyp md g objctx_empty e typ_nocap T"
  shows "ty_var md g objctx_empty e p T"
proof -
  from renv_corr_binding_types[OF corr] obtain S U where
    bx: "ctx_binds x S g" and bp: "ctx_binds p U g" and types: "typ_corr md S U" .
  have corr_mode: "mode_refcap_corr' md = mode_refcap_corr_ref_mutability"
    using mode by (cases md) (simp_all add: mode_sef'_def mode_has_mutability'_def mode_refcap_corr'_def)
  have no_fun: "\<not> mode_has_fun' md"
    using mode by (cases md) (simp_all add: mode_sef'_def mode_has_mutability'_def mode_has_fun'_def)
  from types corr_mode no_fun obtain R B where
    shapes: "S = typ_and (typ_bnd R) (mut_marker B)"
      "U = typ_and (typ_bnd R) (mut_marker typ_bot)"
    by (cases rule: typ_corr.cases) auto
  with bp have "ty_var md g objctx_empty e p (typ_bnd R)"
    by (meson ty_var_var ty_var_sub subtyp_and11)
  from sef_type_transfer_to_alias[OF mode typing pure tyq_var_binds[OF corr(3)] _ this]
    bx shapes show ?thesis by simp
qed

lemma sef_transfer_config_reference:
  assumes mode: "mode_sef' md = mode_sef_guarantee" "mode_has_mutability' md"
    and config: "ty_config md g c U"
    and ref: "binds x y (config_env c)"
      "ty_var md g objctx_empty (config_env c) x T"
      "subtyp md g objctx_empty (config_env c) typ_nocap T"
  shows "ty_var md g objctx_empty (config_env c) y T"
proof -
  from config have "renv_corr md g (config_env c) \<and> ctx_ok g"
    by (cases rule: ty_config.cases) (auto simp: heap_correspond_def)
  with ref show ?thesis using sef_transfer_reference_to_location[OF mode] by blast
qed

lemma typed_defs_lookup:
  assumes "defs_has ds d" "ty_defs md g go e ds T"
  obtains D where "ty_def md g go e d D"
proof -
  from assms have "\<exists>D. ty_def md g go e d D"
  proof (induction "size ds" arbitrary: ds T rule: less_induct)
    case less
    show ?case
    proof (cases ds)
      case defs_nil
      with less.prems(1) show ?thesis by (simp add: defs_has_def)
    next
      case (defs_cons rest a)
      from less.prems(2) defs_cons have typed: "ty_defs md g go e (defs_cons rest a) T"
        by simp
      show ?thesis
      proof (cases "def_label a = def_label d")
        case True
        with less.prems(1) defs_cons have "a = d" by (simp add: defs_has_def)
        from typed this show ?thesis by (cases rule: ty_defs.cases) auto
      next
        case False
        with less.prems(1) defs_cons have lookup: "defs_has rest d"
          by (simp add: defs_has_def)
        have smaller: "size rest < size ds" using defs_cons by simp
        from typed show ?thesis
        proof (cases rule: ty_defs.cases)
          case ty_defs_one
          with lookup show ?thesis by (simp add: defs_has_def)
        next
          case ty_defs_cons
          with less.hyps[OF smaller] lookup show ?thesis by blast
        qed
      qed
    qed
  qed
  then show thesis using that by blast
qed

lemma heap_object_typing:
  assumes heap: "heap_correspond md g e h" and binding: "binds y (item_obj ds) h"
  obtains R S where "ctx_binds y (typ_and (typ_bnd R) S) g"
    "ty_defs md g (objctx_heap y R) e ds (open_rec_typ 0 y R)"
proof -
  from binding have "(y, item_obj ds) \<in> set h" unfolding binds_def by (rule map_of_SomeD)
  then have "y \<in> set (map fst h)" by force
  then have "y |\<in>| dom_env h" by (simp add: dom_env_def fset_of_list.rep_eq)
  with heap have item: "ty_item_s md g e h y" unfolding heap_correspond_def by blast
  from item binding show thesis
    by (cases rule: ty_item_s.cases) (auto simp: binds_def intro: that)
qed

lemma first_call_method_typing:
  assumes mode: "mode_sef' md = mode_sef_guarantee" "mode_has_mutability' md"
    and well_typed: "ty_config md g c U"
    and call: "config_trm c = trm_call (avar_f w) m (avar_f v)"
    and pure: "ty_var md g objctx_empty (config_env c) w
      (typ_rcd (dec_met m typ_nocap Z typ_top))"
    and step: "red c b"
  obtains y ds t R C P Q where
    "binds w y (config_env c)" "binds y (item_obj ds) (config_heap c)"
    "defs_has ds (def_met m t)"
    "config_trm b = open_rec_trm 0 v (open_rec_trm 1 w t)"
    "config_stack b = config_stack c" "config_heap b = config_heap c"
    "ty_def md g (objctx_heap y R) (config_env c) (def_met m t) (dec_met m C P Q)"
    "ty_var md g objctx_empty (config_env c) y (typ_rcd (dec_met m typ_nocap Z typ_top))"
proof -
  from step call obtain y ds t where
    action: "binds w y (config_env c)" "binds y (item_obj ds) (config_heap c)"
      "defs_has ds (def_met m t)"
      "config_trm b = open_rec_trm 0 v (open_rec_trm 1 w t)"
      "config_stack b = config_stack c" "config_heap b = config_heap c"
    by (cases rule: red.cases) auto
  from well_typed have heap: "heap_correspond md g (config_env c) (config_heap c)"
    by (cases rule: ty_config.cases) simp
  from heap_object_typing[OF heap action(2)] obtain R where
    raw_defs: "ty_defs md g (objctx_heap y R) (config_env c) ds (open_rec_typ 0 y R)"
    by blast
  from typed_defs_lookup[OF action(3) raw_defs] obtain D where
    "ty_def md g (objctx_heap y R) (config_env c) (def_met m t) D" .
  then obtain C P Q where
    decl: "ty_def md g (objctx_heap y R) (config_env c) (def_met m t) (dec_met m C P Q)"
    by (cases rule: typed_method_cases) (auto intro: ty_def_met)
  have "ty_var md g objctx_empty (config_env c) y (typ_rcd (dec_met m typ_nocap Z typ_top))"
    by (rule sef_transfer_config_reference[OF mode well_typed action(1) pure subtyp_nocap_met])
  from that[OF action decl this] show thesis .
qed

definition ctx_binding_extension where
  "ctx_binding_extension g g' \<longleftrightarrow> (\<forall>x T. ctx_binds x T g \<longrightarrow> ctx_binds x T g')"

definition renv_binding_extension where
  "renv_binding_extension e e' \<longleftrightarrow> (\<forall>x y. binds x y e \<longrightarrow> binds x y e')"

lemma ctx_binding_extension_push:
  "ctx_binding_extension g g' \<Longrightarrow>
    ctx_binding_extension (ctx_push g x k T) (ctx_push g' x k T)"
  by (auto simp: ctx_binding_extension_def ctx_binding_simps)

lemma tyq_var_weaken_bindings:
  "tyq_var e x y \<Longrightarrow> renv_binding_extension e e' \<Longrightarrow> tyq_var e' x y"
proof (induction rule: tyq_var.induct)
  case tyq_var_binds
  then show ?case by (auto simp: renv_binding_extension_def intro: tyq_var.intros(2))
next
  case tyq_var_sym
  then show ?case by (blast intro: tyq_var.intros(3))
next
  case tyq_var_trans
  then show ?case by (blast intro: tyq_var.intros(4))
qed (rule tyq_var.intros(1))

lemma tyq_typ_weaken_bindings:
  "tyq_typ e S T \<Longrightarrow> renv_binding_extension e e' \<Longrightarrow> tyq_typ e' S T"
proof (induction rule: tyq_typ.induct)
  case tyq_typ_nulary
  then show ?case by (blast intro: tyq_typ.intros(1))
next
  case tyq_typ_andor
  then show ?case by (blast intro: tyq_typ.intros(2))
next
  case tyq_typ_fun
  then show ?case by (meson tyq_typ.intros(3))
next
  case tyq_typ_fld
  then show ?case by (blast intro: tyq_typ.intros(4))
next
  case tyq_typ_typ
  then show ?case by (meson tyq_typ.intros(5))
next
  case tyq_typ_sel_normal
  then show ?case by (meson tyq_typ.intros(6) tyq_var_weaken_bindings)
next
  case tyq_typ_sel
  show ?case by (rule tyq_typ.intros(7))
next
  case tyq_typ_bnd
  then show ?case by (meson tyq_typ.intros(8))
next
  case tyq_typ_met
  then show ?case by (meson tyq_typ.intros(9))
qed

lemmas binding_weakening_rules =
  ty_var_var subtyp_sel2 subtyp_sel1 subtyp_fun subtyp_met subtyp_tyq ty_incap_sel

lemma var_weaken_bindings:
  "ty_var md g go e x T \<Longrightarrow> ctx_binding_extension g g' \<Longrightarrow>
    renv_binding_extension e e' \<Longrightarrow> ty_var md g' go e' x T"
  and subtyp_weaken_bindings:
  "subtyp md g go e S T \<Longrightarrow> ctx_binding_extension g g' \<Longrightarrow>
    renv_binding_extension e e' \<Longrightarrow> subtyp md g' go e' S T"
  and incap_weaken_bindings:
  "ty_incap md g go e S T \<Longrightarrow> ctx_binding_extension g g' \<Longrightarrow>
    renv_binding_extension e e' \<Longrightarrow> ty_incap md g' go e' S T"
proof (induct arbitrary: g' e' and g' e' and g' e' rule: ty_var_subtyp_ty_incap.inducts)
  case ty_var_var
  then show ?case by (auto simp: ctx_binding_extension_def intro: binding_weakening_rules(1))
next
  case ty_rec_intro
  then show ?case by (meson ty_var_subtyp_ty_incap.intros(2))
next
  case ty_rec_elim
  then show ?case by (meson ty_var_subtyp_ty_incap.intros(3))
next
  case ty_var_sub
  then show ?case by (meson ty_var_subtyp_ty_incap.intros(5))
next
  case subtyp_trans
  then show ?case by (meson ty_var_subtyp_ty_incap.intros(10))
next
  case subtyp_sel2
  then show ?case by (meson binding_weakening_rules(2))
next
  case subtyp_sel1
  then show ?case by (meson binding_weakening_rules(3))
next
  case subtyp_fun
  then show ?case by (meson ctx_binding_extension_push binding_weakening_rules(4))
next
  case subtyp_met
  then show ?case by (meson ctx_binding_extension_push binding_weakening_rules(5))
next
  case subtyp_tyq
  then show ?case by (meson tyq_typ_weaken_bindings binding_weakening_rules(6))
next
  case ty_incap_sel
  then show ?case by (meson binding_weakening_rules(7))
qed (auto intro: ty_var_and ty_var_mut_top subtyp_top subtyp_bot subtyp_refl
    subtyp_and11 subtyp_and12 subtyp_and2 subtyp_or11 subtyp_or12 subtyp_or2
    subtyp_fld subtyp_typ subtyp_typ_and subtyp_dist subtyp_nocap_bnd subtyp_nocap_typ
    subtyp_nocap_fld subtyp_nocap_met subtyp_nocap_fun subtyp_nocap_mut_top_boundless
    subtyp_nocap_mut_top_complement subtyp_nocap_mut_bot subtyp_mut_top ty_incap_top
    ty_incap_bot ty_incap_typ ty_incap_cap ty_incap_met ty_incap_fld ty_incap_rec
    ty_incap_and ty_incap_or ty_incap_fun ty_incap_nocap)

lemma ctx_binding_extension_fresh:
  "x |\<notin>| ctx_dom g \<Longrightarrow> ctx_binding_extension g (ctx_push g x k T)"
  unfolding ctx_binding_extension_def
  by (metis ctx_binds_dom ctx_binds.intros(2))

lemma renv_binding_extension_fresh:
  assumes "x |\<notin>| dom_env e"
  shows "renv_binding_extension e ((x,y)#e)"
proof -
  from assms have "map_of e x = None"
    by (simp add: dom_env_def fset_of_list.rep_eq map_of_eq_None_iff)
  then show ?thesis by (auto simp: renv_binding_extension_def binds_def)
qed

lemma ctx_ok_push_preserves_binding_after:
  assumes "ctx_ok (ctx_push g x k T)" "ctx_binds_k_after y j U g h"
  shows "ctx_binds_k_after y j U (ctx_push g x k T) h"
proof -
  from ctx_binding_after[OF assms(2)] have "y |\<in>| ctx_dom g" by (rule ctx_binds_dom)
  with assms(1) have "y \<noteq> x" by (auto simp: ctx_ok_push_iff)
  from this assms(2) show ?thesis by (rule ctx_binds_k_after.intros(2))
qed

lemma ctx_binding_after_composes:
  "ctx_binds_k_after x k S g h \<Longrightarrow> ctx_ok g \<Longrightarrow>
    ctx_binds_k_after y j U h f \<Longrightarrow> ctx_binds_k_after y j U g f"
  by (induction rule: ctx_binds_k_after.induct)
    (meson ctx_ok_push_iff ctx_ok_push_preserves_binding_after)+

lemma renv_corr_binding_location:
  "renv_corr md g e \<Longrightarrow> ctx_ok g \<Longrightarrow> binds w y e \<Longrightarrow>
    (\<exists>T h. ctx_binds_k_after y v_loc T g h)"
proof (induction rule: renv_corr.induct)
  case 1
  then show ?case by (simp add: binds_def)
next
  case (2 x tx g h p tp j md e)
  show ?case
  proof (cases "w = x")
    case True
    with "2.prems" have "y = p" by (simp add: binds_def)
    from ctx_binding_after_composes[OF "2.hyps"(1) "2.prems"(1) "2.hyps"(2)] this
    show ?thesis by blast
  next
    case False
    with "2.prems" have "binds w y e" by (simp add: binds_def)
    with "2.IH" "2.prems"(1) show ?thesis by blast
  qed
qed

lemma renv_corr_extend_context:
  "renv_corr md g e \<Longrightarrow> ctx_ok (ctx_push g x k T) \<Longrightarrow>
    renv_corr md (ctx_push g x k T) e"
  by (induction rule: renv_corr.induct)
    (auto intro: renv_corr.intros ctx_ok_push_preserves_binding_after)

lemma sef_fresh_readonly_alias:
  assumes mode: "mode_sef' md = mode_sef_guarantee" "mode_has_mutability' md"
    and corr: "renv_corr md g e" "ctx_ok g" "binds w y e"
    and typing: "ty_var md g objctx_empty e w T"
    and pure: "subtyp md g objctx_empty e typ_nocap T"
    and fresh: "x |\<notin>| ctx_dom g" "x |\<notin>| dom_env e"
  obtains R where
    "renv_corr md (ctx_push g x v_ref (typ_and (typ_bnd R) (mut_marker typ_top))) ((x,y)#e)"
    "ty_var md (ctx_push g x v_ref (typ_and (typ_bnd R) (mut_marker typ_top)))
      objctx_empty ((x,y)#e) x T"
proof -
  have corr_mode: "mode_refcap_corr' md = mode_refcap_corr_ref_mutability"
    using mode by (cases md) (simp_all add: mode_sef'_def mode_has_mutability'_def mode_refcap_corr'_def)
  have no_fun: "\<not> mode_has_fun' md"
    using mode by (cases md) (simp_all add: mode_sef'_def mode_has_mutability'_def mode_has_fun'_def)
  from renv_corr_binding_types[OF corr] obtain W Y where
    bw: "ctx_binds w W g" and by_: "ctx_binds y Y g" and types: "typ_corr md W Y" .
  from types corr_mode no_fun obtain R B where
    shapes: "W = typ_and (typ_bnd R) (mut_marker B)"
      "Y = typ_and (typ_bnd R) (mut_marker typ_bot)"
    by (cases rule: typ_corr.cases) auto
  let ?X = "typ_and (typ_bnd R) (mut_marker typ_top)"
  let ?g = "ctx_push g x v_ref ?X"
  let ?e = "(x,y)#e"
  have cg: "ctx_binding_extension g ?g" by (rule ctx_binding_extension_fresh[OF fresh(1)])
  have ce: "renv_binding_extension e ?e" by (rule renv_binding_extension_fresh[OF fresh(2)])
  have ok: "ctx_ok ?g" using corr(2) fresh(1) by (auto intro: ctx_ok.intros)
  have old: "renv_corr md ?g e" by (rule renv_corr_extend_context[OF corr(1) ok])
  from renv_corr_binding_location[OF corr] obtain V h where loc: "ctx_binds_k_after y v_loc V g h"
    by blast
  have "V = Y" using ctx_binding_after[OF loc] by_ by (rule ctx_binding_unique)
  with loc shapes have raw: "ctx_binds_k_after y v_loc (typ_and (typ_bnd R) (mut_marker typ_bot)) g h"
    by simp
  have "typ_corr md ?X (typ_and (typ_bnd R) (mut_marker typ_bot))"
    using corr_mode by (auto intro: typ_corr.intros)
  with old raw have e': "renv_corr md ?g ?e"
    by (meson renv_corr.intros ctx_binds_k_after.intros(1))
  have orig: "ty_var md ?g objctx_empty ?e w T" by (rule var_weaken_bindings[OF typing cg ce])
  have pure': "subtyp md ?g objctx_empty ?e typ_nocap T" by (rule subtyp_weaken_bindings[OF pure cg ce])
  have w_y: "tyq_var ?e w y" using ce corr(3)
    by (auto simp: renv_binding_extension_def intro: tyq_var_binds)
  have paired: "binds x y ?e" by (simp add: binds_def)
  have y_x: "tyq_var ?e y x" by (rule tyq_var_sym[OF tyq_var_binds[OF paired]])
  have related: "tyq_var ?e w x" by (rule tyq_var_trans[OF w_y y_x])
  have bw': "ctx_binds w (typ_and (typ_bnd R) (mut_marker B)) ?g"
    using bw shapes cg by (auto simp: ctx_binding_extension_def)
  have rx: "ty_var md ?g objctx_empty ?e x (typ_bnd R)"
    by (meson ctx_binds.intros(1) ty_var_var ty_var_sub subtyp_and11)
  have "ty_var md ?g objctx_empty ?e x T"
    by (rule sef_type_transfer_to_alias[OF mode orig pure' related bw' rx])
  from e' this show thesis by (rule that)
qed

theorem SefG_I:
  "mode_sef' md = mode_sef_guarantee \<Longrightarrow> mode_has_mutability' md \<Longrightarrow> config_trm c = trm_call (avar_f w1) m (avar_f w2) \<Longrightarrow> ty_var md g objctx_empty (config_env c) w1 (typ_rcd (dec_met m typ_nocap z typ_top)) \<and> ty_var md g objctx_empty (config_env c) w2 z \<and> subtyp md g objctx_empty (config_env c) typ_nocap z \<Longrightarrow> (\<exists>t. ty_config md g c t) \<Longrightarrow> red_closure c k d \<Longrightarrow> (\<exists>j b. frame_end_in c j b \<and> j < k) \<or> (\<forall>y i. binds y i (config_heap c) \<longrightarrow> binds y i (config_heap d))"
  sorry
end
