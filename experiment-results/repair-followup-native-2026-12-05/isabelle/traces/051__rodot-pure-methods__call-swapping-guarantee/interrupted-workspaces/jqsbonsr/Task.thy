theory Task
  imports Rodot_Typed_Steps Rodot_Simulation
begin

inductive config_initial where "config_initial t (config_mk t stack_nil [] [] lv)"

lemma typed_step_is_step:
  assumes "typed_red md g c t g' c'"
  shows "red c c'"
proof -
  have fresh_distinct: "\<And>x y c. fresh_in_config [x, y] c \<Longrightarrow> y \<noteq> x"
    by (simp add: fresh_in_config_def)
  from assms show ?thesis
  proof (cases rule: typed_red.cases)
    case tred_call
    then show ?thesis by (metis red.red_call)
  next
    case tred_let_obj
    then show ?thesis by (metis red.red_let_obj fresh_distinct)
  qed (auto intro: red.intros simp del: fv_config.simps)
qed

lemma typed_run_is_run:
  assumes "typed_red_closure md g c t n g' c'"
  shows "red_closure c n c'"
  using assms
  by (induction rule: typed_red_closure.induct)
     (auto intro: red_closure.intros typed_step_is_step)

lemma typed_run_append:
  assumes "typed_red_closure md g a t m h b"
      and "typed_red_closure md h b t n j c"
  shows "typed_red_closure md g a t (m + n) j c"
  using assms(2,1)
  by (induction rule: typed_red_closure.induct) (auto intro: typed_red_closure.intros)

lemma run_append:
  assumes "red_closure a m b" "red_closure b n c"
  shows "red_closure a (m + n) c"
  using assms(2,1) by (induction rule: red_closure.induct) (auto intro: red_closure.intros)

lemma run_prefix:
  assumes "red_closure a n b" "m \<le> n"
  shows "\<exists>c. red_closure a m c"
  using assms
proof (induction arbitrary: m rule: red_closure.induct)
  case (1 c)
  then show ?case by (auto intro: red_closure.intros)
next
  case (2 c n d f)
  then show ?case by (metis le_SucE red_closure.intros(2))
qed

lemma runs_extend_prefixes:
  assumes "red_closure a m b" "\<forall>n. \<exists>c. red_closure b n c"
  shows "\<forall>n. \<exists>c. red_closure a n c"
proof
  fix n
  from assms(2) obtain c where "red_closure b n c" by blast
  with assms(1) have "red_closure a (m+n) c" by (meson run_append)
  then show "\<exists>c. red_closure a n c" by (meson le_add2 run_prefix)
qed

lemma execution_dichotomy:
  fixes R :: "ctx \<Rightarrow> config \<Rightarrow> ctx \<Rightarrow> config \<Rightarrow> bool"
  assumes initial: "R ga a gb b"
    and progress: "\<And>g c h d. R g c h d \<Longrightarrow>
      (answer c \<and> answer d) \<or>
      ((\<forall>n. \<exists>e. red_closure c n e) \<and>
       (\<forall>n. \<exists>f. red_closure d n f)) \<or>
      (\<exists>m n g' c' h' d'. 0 < n \<and> n \<le> m \<and>
        typed_red_closure md g c ta m g' c' \<and>
        typed_red_closure md h d tb n h' d' \<and> R g' c' h' d')"
  shows "(\<exists>m n g c h d. n \<le> m \<and>
          typed_red_closure md ga a ta m g c \<and>
          typed_red_closure md gb b tb n h d \<and> answer c \<and> answer d \<and> R g c h d)
         \<or> (\<forall>n. \<exists>e f. red_closure a n e \<and> red_closure b n f)"
proof (rule ccontr)
  assume failure: "\<not> ?thesis"
  have long: "\<And>k. \<exists>m n g c h d. k \<le> n \<and> n \<le> m \<and>
        typed_red_closure md ga a ta m g c \<and>
        typed_red_closure md gb b tb n h d \<and> R g c h d"
  proof -
    fix k
    show "\<exists>m n g c h d. k \<le> n \<and> n \<le> m \<and>
        typed_red_closure md ga a ta m g c \<and>
        typed_red_closure md gb b tb n h d \<and> R g c h d"
    proof (induction k)
      case 0
      show ?case using initial by (blast intro: typed_red_closure.intros(1) order_refl)
    next
      case (Suc k)
      then obtain m n g c h d where
        lengths: "k \<le> n" "n \<le> m" and
        L: "typed_red_closure md ga a ta m g c" and
        R: "typed_red_closure md gb b tb n h d" and
        related: "R g c h d" by blast
      have no_answers: "\<not> (answer c \<and> answer d)"
        using failure lengths(2) L R related by blast
      have no_divergence: "\<not> ((\<forall>i. \<exists>e. red_closure c i e) \<and>
                               (\<forall>j. \<exists>f. red_closure d j f))"
        using failure runs_extend_prefixes[OF typed_run_is_run[OF L]]
          runs_extend_prefixes[OF typed_run_is_run[OF R]] by blast
      obtain i j g' c' h' d' where
        advance: "0 < j" "j \<le> i" and
        L': "typed_red_closure md g c ta i g' c'" and
        R': "typed_red_closure md h d tb j h' d'" and
        related': "R g' c' h' d'"
        using progress[OF related] no_answers no_divergence by blast
      have "Suc k \<le> n + j" "n + j \<le> m + i" using lengths advance by linarith+
      moreover note typed_run_append[OF L L'] typed_run_append[OF R R']
      ultimately show ?case using related' by blast
    qed
  qed
  have "\<forall>k. \<exists>c d. red_closure a k c \<and> red_closure b k d"
  proof
    fix k
    obtain m n g c h d where "k \<le> n" "n \<le> m"
      "typed_red_closure md ga a ta m g c" "typed_red_closure md gb b tb n h d"
      using long[of k] by blast
    then show "\<exists>c d. red_closure a k c \<and> red_closure b k d"
      by (meson order_trans run_prefix typed_run_is_run)
  qed
  then show False using failure by blast
qed

lemma swap_lift_is_not_variable:
  assumes "trf_local_idtyp_trm md (trf_swap_calls_local md) (term_at g e t a) (term_at h f u b)"
  shows "a \<noteq> trm_var v \<and> b \<noteq> trm_var v"
  using assms
proof (cases rule: trf_local_idtyp_trm.cases)
  case 1
  then show ?thesis by (auto elim!: trf_swap_calls_local.cases)
qed simp_all

lemma swap_lift_conf_answers:
  assumes "trf_lift_conf md (trf_swap_calls_local md) (typed_elem g t a) (typed_elem h u b)"
  shows "answer a \<longleftrightarrow> answer b"
  using assms
proof (cases rule: trf_lift_conf.cases)
  case 1
  then show ?thesis by (auto elim!: answer.cases dest: swap_lift_is_not_variable)
next
  case 2
  then show ?thesis by (auto elim!: answer.cases intro: answer.intros)
next
  case 3
  then show ?thesis by (auto elim!: answer.cases trf_lift_stack.cases)
qed

lemma zip_subst_preserves_predicate:
  assumes "\<And>x y z. P (f x y z) = P z"
  shows "P (vars_zip_map f xs ys z) = P z"
proof -
  have "P (foldr (case_prod f) zs z) = P z" for zs
    by (induction zs) (auto simp: assms split: prod.splits)
  then show ?thesis unfolding vars_zip_map_def by simp
qed

lemma zip_subst_preserves_var:
  "(\<exists>x. vars_zip_map subst_trm xs ys t = trm_var (avar_f x)) \<longleftrightarrow>
   (\<exists>x. t = trm_var (avar_f x))"
proof (rule zip_subst_preserves_predicate[of "\<lambda>t. \<exists>x. t = trm_var (avar_f x)"])
  fix y z s
  show "(\<exists>x. subst_trm y z s = trm_var (avar_f x)) \<longleftrightarrow>
        (\<exists>x. s = trm_var (avar_f x))"
  proof (cases s)
    case (trm_var av)
    then show ?thesis by (cases av) auto
  qed simp_all
qed

lemma zip_subst_preserves_empty_stack:
  "vars_zip_map subst_stack xs ys s = stack_nil \<longleftrightarrow> s = stack_nil"
proof (rule zip_subst_preserves_predicate[of "\<lambda>s. s = stack_nil"])
  fix x y fs
  show "subst_stack x y fs = stack_nil \<longleftrightarrow> fs = stack_nil"
  proof (cases fs)
    case (stack_cons fr st)
    then show ?thesis by (cases fr) simp_all
  qed simp
qed

lemma similar_configs_answers:
  assumes "similar_conf xs ys a b"
  shows "answer a \<longleftrightarrow> answer b"
proof -
  have answer_iff: "answer (config_mk t s h e l) \<longleftrightarrow>
      ((\<exists>x. t = trm_var (avar_f x)) \<and> s = stack_nil)" for t s h e l
    by (auto elim: answer.cases intro: answer.intros)
  have vars: "similar_by_subst fv_trm subst_trm xs ys t u \<Longrightarrow>
             ((\<exists>x. t = trm_var (avar_f x)) \<longleftrightarrow> (\<exists>x. u = trm_var (avar_f x)))" for t u
    unfolding similar_by_subst_def by (metis zip_subst_preserves_var)
  have stacks: "similar_by_subst stack_fv subst_stack xs ys s r \<Longrightarrow>
               (s = stack_nil \<longleftrightarrow> r = stack_nil)" for s r
    unfolding similar_by_subst_def by (metis zip_subst_preserves_empty_stack)
  from assms show ?thesis
    by (cases a; cases b) (auto simp: answer_iff dest: vars stacks)
qed

lemma similar_configs_1to1_answers:
  assumes "similar_conf_1to1 a b"
  shows "answer a \<longleftrightarrow> answer b"
proof -
  obtain xs ys where "similar_conf xs ys a b"
    using assms unfolding similar_conf_1to1_def by blast
  then show ?thesis by (rule similar_configs_answers)
qed

lemma trf_lift_sim_conf_answers:
  assumes "trf_lift_sim_conf md (trf_swap_calls_local md) (typed_elem g t a) (typed_elem h u b)"
  shows "answer a \<longleftrightarrow> answer b"
proof -
  let ?ans = "\<lambda>A. case A of typed_elem _ _ a \<Rightarrow> answer a"
  have edges: "trf_similarity md A B \<or> trf_lift_conf md (trf_swap_calls_local md) A B
    \<Longrightarrow> ?ans A = ?ans B" for A B
  proof (elim disjE)
    assume "trf_similarity md A B"
    then show "?ans A = ?ans B" by cases (simp add: similar_configs_1to1_answers)
  next
    assume "trf_lift_conf md (trf_swap_calls_local md) A B"
    then show "?ans A = ?ans B" by (cases A; cases B) (simp add: swap_lift_conf_answers)
  qed
  have "?ans A = ?ans B" if "trf_lift_sim_conf md (trf_swap_calls_local md) A B" for A B
    using that[unfolded trf_lift_sim_conf_def]
  proof (induction rule: trf_iterate.induct)
    case (1 a)
    then show ?case by simp
  next
    case (2 a b c)
    from 2 have "?ans b = ?ans c" by (intro edges) assumption
    moreover from 2 have "?ans a = ?ans b" by blast
    ultimately show ?case by simp
  qed
  from this[OF assms] show ?thesis by simp
qed

lemma nocap_or_mutable:
  assumes "mode_sef' md = mode_sef_guarantee" "mode_has_mutability' md"
  shows "subtyp md g objctx_empty e typ_top (typ_or typ_nocap (mut_marker typ_bot))"
  using assms
  by (cases md)
     (auto simp: mode_sef'_def mode_has_mutability'_def mode_top_nm'_def
       intro: subtyp_nocap_mut_top_boundless[unfolded mode_top_nm'_def]
         subtyp_nocap_mut_top_complement[unfolded mode_top_nm'_def])

lemma remove_mutability_premise:
  assumes mode: "mode_sef' md = mode_sef_guarantee" "mode_has_mutability' md"
    and without_cap: "subtyp md g objctx_empty e typ_nocap u"
    and with_cap: "subtyp md g objctx_empty e (typ_and t (mut_marker typ_bot)) u"
  shows "subtyp md g objctx_empty e t u"
proof -
  let ?m = "mut_marker typ_bot"
  have union: "subtyp md g objctx_empty e t (typ_or typ_nocap ?m)"
    by (rule subtyp_trans[OF subtyp_top nocap_or_mutable[OF mode]])
  have split: "subtyp md g objctx_empty e t
                     (typ_or (typ_and t typ_nocap) (typ_and t ?m))"
    by (rule subtyp_trans[OF subtyp_and2[OF subtyp_refl union] subtyp_dist])
  have left: "subtyp md g objctx_empty e (typ_and t typ_nocap) u"
    by (rule subtyp_trans[OF subtyp_and12 without_cap])
  have "subtyp md g objctx_empty e
                       (typ_or (typ_and t typ_nocap) (typ_and t ?m)) u"
    by (rule subtyp_or2[OF left with_cap])
  then show ?thesis by (rule subtyp_trans[OF split])
qed

lemma incap_result_admits_nocap:
  "ty_var md g go e x t \<Longrightarrow> True"
  "subtyp md g go e s t \<Longrightarrow> True"
  "ty_incap md g go e s t \<Longrightarrow> subtyp md g objctx_empty e typ_nocap t"
proof (induction rule: ty_var_subtyp_ty_incap.inducts)
  case ty_incap_or
  then show ?case by (meson subtyp_or11 subtyp_trans)
qed (auto intro: subtyp_top subtyp_refl subtyp_nocap_typ subtyp_nocap_met subtyp_nocap_fld
         subtyp_nocap_bnd subtyp_nocap_fun subtyp_and2)

lemma open_avar_size [simp]: "size (open_rec_avar k x a) = size a"
  by (cases a) simp_all

lemma open_type_size [simp]:
  "size (open_rec_typ k x t) = size t"
  "size (open_rec_dec k x d) = size d"
  by (induction t and d arbitrary: k and k) simp_all

lemma open_type_commute:
  "i \<noteq> j \<Longrightarrow> open_rec_typ i x (open_rec_typ j y t) = open_rec_typ j y (open_rec_typ i x t)"
  "i \<noteq> j \<Longrightarrow> open_rec_dec i x (open_rec_dec j y d) = open_rec_dec j y (open_rec_dec i x d)"
proof (induction t and d arbitrary: i j and i j)
  case (typ_sel av l av')
  then show ?case by (cases av; cases av') auto
qed auto

lemma open_avar_no_new_occurrence:
  "a \<noteq> b \<Longrightarrow> a \<noteq> avar_f x \<Longrightarrow> a \<noteq> open_rec_avar k x b"
  by (cases b) auto

lemma independent_type_open:
  assumes "typ_indep a t" "a \<noteq> avar_f x"
  shows "typ_indep a (open_rec_typ k x t)"
  using assms
proof (induction arbitrary: k rule: typ_indep.induct)
  case typ_indep_nulary
  then show ?case
    by (cases rule: typ_nulary.cases) (auto intro: Rodot_Typing.typ_indep_nulary typ_nulary.intros)
next
  case typ_indep_sel
  then show ?case by (auto intro!: Rodot_Typing.typ_indep_sel open_avar_no_new_occurrence)
next
  case typ_indep_sel_normal
  then show ?case by (auto intro!: Rodot_Typing.typ_indep_sel_normal open_avar_no_new_occurrence)
qed (auto intro: typ_indep.intros)

lemma open_avar_avoids: "a \<noteq> avar_b k \<Longrightarrow> open_rec_avar k x a = a"
  by (cases a) simp_all

lemma open_avar_pair:
  "open_rec_avar k x a = open_rec_avar k y a \<or>
   (open_rec_avar k x a = avar_f x \<and> open_rec_avar k y a = avar_f y)"
  by (cases a) auto

lemma independent_openings_equivalent:
  assumes "typ_indep (avar_b k) t" "tyq_var e x y"
  shows "tyq_typ e (open_rec_typ k x t) (open_rec_typ k y t)"
  using assms(1)
proof (induction t arbitrary: k rule: measure_induct_rule[where f=size])
  case (less t)
  from less.prems show ?case
  proof cases
    case typ_indep_nulary
    then show ?thesis
      by (cases rule: typ_nulary.cases) (simp_all add: tyq_typ_nulary typ_nulary.intros)
  next
    case (typ_indep_and t1 t2)
    with less.IH show ?thesis by (auto intro!: tyq_typ_andor typ_andor.intros)
  next
    case (typ_indep_or t1 t2)
    with less.IH show ?thesis by (auto intro!: tyq_typ_andor typ_andor.intros)
  next
    case typ_indep_fld
    with less.IH show ?thesis by (auto intro!: tyq_typ_fld)
  next
    case typ_indep_typ_b
    with less.IH show ?thesis
      by (auto intro!: tyq_typ_typ simp: open_type_commute(1)[of "Suc k" 0] intro: independent_type_open)
  next
    case typ_indep_fun_b
    with less.IH show ?thesis
      by (auto intro!: tyq_typ_fun simp: open_type_commute(1)[of "Suc k" 0] intro: independent_type_open)
  next
    case typ_indep_sel
    then show ?thesis by (auto simp: open_avar_avoids intro: tyq_typ_sel)
  next
    case typ_indep_sel_normal
    with assms(2) show ?thesis
      by (auto simp: open_avar_avoids; metis open_avar_pair tyq_typ_sel tyq_typ_sel_normal)
  next
    case typ_indep_bnd_b
    with less.IH show ?thesis
      by (auto intro!: tyq_typ_bnd simp: open_type_commute(1)[of "Suc k" 0] intro: independent_type_open)
  next
    case typ_indep_met_b
    with less.IH show ?thesis
      by (auto intro!: tyq_typ_met simp: open_type_commute(1)[of "Suc k" 0]
        open_type_commute(1)[of "Suc (Suc k)" 0] open_type_commute(1)[of "Suc (Suc k)" 1]
        intro: independent_type_open)
  qed auto
qed

lemma subtype_union_right:
  assumes "subtyp md g objctx_empty e t u"
  shows "subtyp md g objctx_empty e (typ_or v t) (typ_or v u)"
  by (rule subtyp_or2[OF subtyp_or11 subtyp_trans[OF assms subtyp_or12]])

lemma nocap_union_intersection:
  "subtyp md g objctx_empty e
    (typ_and (typ_or typ_nocap s) (typ_or typ_nocap t))
    (typ_or typ_nocap (typ_and s t))"
proof -
  let ?n = typ_nocap
  let ?u = "typ_or ?n (typ_and s t)"
  have left: "subtyp md g objctx_empty e (typ_and (typ_or ?n s) ?n) ?u"
    by (rule subtyp_trans[OF subtyp_and12 subtyp_or11])
  have right1: "subtyp md g objctx_empty e (typ_and t ?n) ?u"
    by (rule subtyp_trans[OF subtyp_and12 subtyp_or11])
  have right2: "subtyp md g objctx_empty e (typ_and t s) ?u"
    by (rule subtyp_trans[OF subtyp_and2[OF subtyp_and12 subtyp_and11] subtyp_or12])
  have commute: "subtyp md g objctx_empty e (typ_and (typ_or ?n s) t) (typ_and t (typ_or ?n s))"
    by (rule subtyp_and2[OF subtyp_and12 subtyp_and11])
  have right: "subtyp md g objctx_empty e (typ_and (typ_or ?n s) t) ?u"
    by (rule subtyp_trans[OF subtyp_trans[OF commute subtyp_dist] subtyp_or2[OF right1 right2]])
  show ?thesis by (rule subtyp_trans[OF subtyp_dist subtyp_or2[OF left right]])
qed

lemma var_nocap_union:
  "ty_var md g objctx_empty e x t \<Longrightarrow>
   ty_var md g objctx_empty e x (typ_or typ_nocap t)"
  by (rule ty_var_sub[OF _ subtyp_or12])

lemma var_from_nocap_union:
  "ty_var md g objctx_empty e x (typ_or typ_nocap t) \<Longrightarrow>
   subtyp md g objctx_empty e typ_nocap t \<Longrightarrow> ty_var md g objctx_empty e x t"
  by (rule ty_var_sub[OF _ subtyp_or2[OF _ subtyp_refl]])

lemma alias_typing_with_nocap:
  "ty_var md g go e x t \<Longrightarrow>
     mode_incap' md = mode_incap_nocap \<longrightarrow>
     (\<forall>y. tyq_var e x y \<longrightarrow>
       (\<forall>s. ctx_binds x s g \<longrightarrow> ty_var md g objctx_empty e y (typ_or typ_nocap s)) \<longrightarrow>
       ty_var md g objctx_empty e y (typ_or typ_nocap t))"
  "subtyp md g go e s t \<Longrightarrow> True"
  "ty_incap md g go e s t \<Longrightarrow> True"
proof (induction rule: ty_var_subtyp_ty_incap.inducts)
  case (ty_var_and md g e x s t)
  show ?case
  proof (intro impI allI)
    fix y
    assume "mode_incap' md = mode_incap_nocap" "tyq_var e x y"
      "\<forall>r. ctx_binds x r g \<longrightarrow> ty_var md g objctx_empty e y (typ_or typ_nocap r)"
    then have "ty_var md g objctx_empty e y (typ_or typ_nocap s)"
      "ty_var md g objctx_empty e y (typ_or typ_nocap t)" using ty_var_and.IH by blast+
    then show "ty_var md g objctx_empty e y (typ_or typ_nocap (typ_and s t))"
      by (rule ty_var_sub[OF Rodot_Typing.ty_var_and nocap_union_intersection])
  qed
next
  case (ty_var_sub md g e x s t)
  show ?case
  proof (intro impI allI)
    fix y
    assume "mode_incap' md = mode_incap_nocap" "tyq_var e x y"
      "\<forall>r. ctx_binds x r g \<longrightarrow> ty_var md g objctx_empty e y (typ_or typ_nocap r)"
    then have "ty_var md g objctx_empty e y (typ_or typ_nocap s)" using ty_var_sub.IH by blast
    then show "ty_var md g objctx_empty e y (typ_or typ_nocap t)"
      by (rule Rodot_Typing.ty_var_sub[OF _ subtype_union_right[OF ty_var_sub.hyps(2)]])
  qed
next
  case ty_var_mut_top
  then show ?case by (blast intro: var_nocap_union Rodot_Typing.ty_var_mut_top)
next
  case (ty_rec_intro md g e x t)
  show ?case
  proof (intro impI allI)
    fix y
    assume mode: "mode_incap' md = mode_incap_nocap" and aliases: "tyq_var e x y" and
      bindings: "\<forall>r. ctx_binds x r g \<longrightarrow> ty_var md g objctx_empty e y (typ_or typ_nocap r)"
    from mode aliases bindings ty_rec_intro.IH
    have var_union: "ty_var md g objctx_empty e y (typ_or typ_nocap (open_rec_typ 0 x t))" by blast
    have "ty_incap md g objctx_empty e (open_rec_typ 0 x t) (open_rec_typ 0 x t)"
      using mode ty_rec_intro by (auto simp: mode_has_incap'_def)
    then have nocap_x: "subtyp md g objctx_empty e typ_nocap (open_rec_typ 0 x t)"
      by (rule incap_result_admits_nocap(3))
    have opened: "subtyp md g objctx_empty e (open_rec_typ 0 x t) (open_rec_typ 0 y t)"
      using aliases ty_rec_intro.hyps by (auto intro: subtyp_tyq independent_openings_equivalent)
    have nocap_y: "subtyp md g objctx_empty e typ_nocap (open_rec_typ 0 y t)"
      by (rule subtyp_trans[OF nocap_x opened])
    have var_y: "ty_var md g objctx_empty e y (open_rec_typ 0 y t)"
      by (rule ty_var_sub[OF var_from_nocap_union[OF var_union nocap_x] opened])
    have "ty_incap md g objctx_empty e (open_rec_typ 0 y t) (open_rec_typ 0 y t)"
      by (rule ty_incap_nocap[OF mode nocap_y])
    then have "ty_var md g objctx_empty e y (typ_bnd t)"
      using var_y ty_rec_intro.hyps by (auto intro: Rodot_Typing.ty_rec_intro)
    then show "ty_var md g objctx_empty e y (typ_or typ_nocap (typ_bnd t))"
      by (rule var_nocap_union)
  qed
next
  case (ty_rec_elim md g e x t)
  show ?case
  proof (intro impI allI)
    fix y
    assume "mode_incap' md = mode_incap_nocap" and aliases: "tyq_var e x y" and
      "\<forall>r. ctx_binds x r g \<longrightarrow> ty_var md g objctx_empty e y (typ_or typ_nocap r)"
    then have var_union: "ty_var md g objctx_empty e y (typ_or typ_nocap (typ_bnd t))"
      using ty_rec_elim.IH by blast
    have indep: "typ_indep (avar_b 0) t" using ty_rec_elim.hyps by blast
    have opened: "subtyp md g objctx_empty e (open_rec_typ 0 y t) (open_rec_typ 0 x t)"
      by (rule subtyp_tyq[OF independent_openings_equivalent[OF indep tyq_var_sym[OF aliases]]])
    have "ty_var md g objctx_empty e y (open_rec_typ 0 y t)"
      by (rule Rodot_Typing.ty_rec_elim[OF var_from_nocap_union[OF var_union subtyp_nocap_bnd] indep])
    then show "ty_var md g objctx_empty e y (typ_or typ_nocap (open_rec_typ 0 x t))"
      by (rule var_nocap_union[OF ty_var_sub[OF _ opened]])
  qed
qed auto

lemma ctx_binding_unique:
  assumes "ctx_binds x s g" "ctx_binds x t g"
  shows "s = t"
  using assms by (induction rule: ctx_binds.induct) (auto elim: ctx_binds.cases)

lemma nocap_admitted_type_for_alias:
  assumes mode: "mode_sef' md = mode_sef_guarantee" "mode_has_mutability' md"
    and bound: "ctx_binds x (typ_and (typ_bnd r) (mut_marker cap)) g"
    and aliases: "tyq_var e x y"
    and structural: "ty_var md g objctx_empty e y (typ_bnd r)"
    and original: "ty_var md g objctx_empty e x t"
    and without_cap: "subtyp md g objctx_empty e typ_nocap t"
  shows "ty_var md g objctx_empty e y t"
proof -
  let ?b = "typ_bnd r"
  let ?original = "typ_and ?b (mut_marker cap)"
  have incap: "mode_incap' md = mode_incap_nocap" using mode
    by (cases md) (auto simp: mode_sef'_def mode_has_mutability'_def mode_incap'_def)
  have marker: "subtyp md g objctx_empty e (mut_marker typ_bot) (mut_marker cap)"
    by (rule subtyp_typ) (simp_all add: subtyp_bot)
  have "subtyp md g objctx_empty e (typ_and ?b (mut_marker typ_bot)) ?original"
    by (rule subtyp_and2[OF subtyp_and11 subtyp_trans[OF subtyp_and12 marker]])
  then have cap: "subtyp md g objctx_empty e
      (typ_and ?b (mut_marker typ_bot)) (typ_or typ_nocap ?original)"
    by (rule subtyp_trans[OF _ subtyp_or12])
  have "subtyp md g objctx_empty e ?b (typ_or typ_nocap ?original)"
    by (rule remove_mutability_premise[OF mode subtyp_or11 cap])
  then have "ty_var md g objctx_empty e y (typ_or typ_nocap ?original)"
    by (rule ty_var_sub[OF structural])
  then have typing: "\<forall>s. ctx_binds x s g \<longrightarrow> ty_var md g objctx_empty e y (typ_or typ_nocap s)"
    using ctx_binding_unique[OF bound] by auto
  have "ty_var md g objctx_empty e y (typ_or typ_nocap t)"
    using alias_typing_with_nocap(1)[OF original] incap aliases typing by blast
  then show ?thesis by (rule ty_var_sub[OF _ subtyp_or2[OF without_cap subtyp_refl]])
qed

lemma type_call_through_aliases:
  assumes mode: "mode_sef' md = mode_sef_guarantee" "mode_has_mutability' md"
    and receiver: "ctx_binds x (typ_and (typ_bnd rx) (mut_marker cx)) g"
    and argument: "ctx_binds p (typ_and (typ_bnd rp) (mut_marker cp)) g"
    and receiver_alias: "tyq_var e x x'" "ty_var md g objctx_empty e x' (typ_bnd rx)" "ctx_vis g x'"
    and argument_alias: "tyq_var e p p'" "ty_var md g objctx_empty e p' (typ_bnd rp)" "ctx_vis g p'"
    and signature: "ty_var md g objctx_empty e x (typ_rcd (dec_met m tc tz tr))"
    and arg_type: "ty_var md g objctx_empty e p tz"
    and receiver_cap: "ty_var md g objctx_empty e x (open_rec_typ 0 p tc)"
    and independence: "typ_indep (avar_b 0) tc"
    and nocap: "subtyp md g objctx_empty e typ_nocap tz"
      "subtyp md g objctx_empty e typ_nocap (open_rec_typ 0 p tc)"
  shows "ty_trm md g objctx_empty e (rd_call x' m p') (open_rec_typ 0 p' (open_rec_typ 1 x' tr))"
proof -
  have sig': "ty_var md g objctx_empty e x' (typ_rcd (dec_met m tc tz tr))"
    by (rule nocap_admitted_type_for_alias[OF mode receiver receiver_alias(1,2)
          signature subtyp_nocap_met])
  have arg': "ty_var md g objctx_empty e p' tz"
    by (rule nocap_admitted_type_for_alias[OF mode argument argument_alias(1,2) arg_type nocap(1)])
  have cap: "ty_var md g objctx_empty e x' (open_rec_typ 0 p tc)"
    by (rule nocap_admitted_type_for_alias[OF mode receiver receiver_alias(1,2) receiver_cap nocap(2)])
  have eq: "tyq_typ e (open_rec_typ 0 p tc) (open_rec_typ 0 p' tc)"
    by (rule independent_openings_equivalent[OF independence argument_alias(1)])
  have cap': "ty_var md g objctx_empty e x' (open_rec_typ 0 p' tc)"
    by (rule ty_var_sub[OF cap subtyp_tyq[OF eq]])
  show ?thesis by (rule ty_trm_call[OF _ _ sig' arg' _ cap'])
    (use receiver_alias(3) argument_alias(3) independence in auto)
qed

theorem swap_calls_transformation_guarantee:
  "mode_sef' md = mode_sef_guarantee \<Longrightarrow> mode_has_mutability' md \<Longrightarrow>
   trf_local_idtyp_trm md (trf_swap_calls_local md) (term_at ctx_empty [] ua a) (term_at ctx_empty [] ub b) \<Longrightarrow>
   rd_closed open_rec_trm a \<Longrightarrow> rd_closed open_rec_trm b \<Longrightarrow> rd_closed open_rec_typ ua \<Longrightarrow> rd_closed open_rec_typ ub \<Longrightarrow>
   \<exists>ca cb. config_initial a ca \<and> config_initial b cb \<and>
   ((\<exists>na nb ga gb da db. nb \<le> na \<and> typed_red_closure md ctx_empty ca ua na ga da \<and> typed_red_closure md ctx_empty cb ub nb gb db \<and> answer da \<and> answer db \<and> trf_lift_sim_conf md (trf_swap_calls_local md) (typed_elem ga ua da) (typed_elem gb ub db))
   \<or> (\<forall>n. \<exists>da db. red_closure ca n da \<and> red_closure cb n db))"
  sorry
end
