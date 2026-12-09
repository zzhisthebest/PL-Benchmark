theory Task
  imports Rodot_Config
begin
inductive mut_reach where
  "inert md f \<Longrightarrow> mut_reach md f (config_mk t fs h e lv) y \<Longrightarrow> binds y (item_obj ds) h \<Longrightarrow> defs_has ds (def_fld a (avar_f z)) \<Longrightarrow> ty_trm md f objctx_empty e (trm_var (avar_f y)) (typ_rcd (dec_fld a typ_bot (mut_marker typ_bot))) \<Longrightarrow> mut_reach md f (config_mk t fs h e lv) z"
| "inert md f \<Longrightarrow> tfree_trm w t \<or> tfree_stack w fs \<Longrightarrow> binds w y e \<Longrightarrow> ty_trm md f objctx_empty e (trm_var (avar_f w)) (mut_marker typ_bot) \<Longrightarrow> mut_reach md f (config_mk t fs h e lv) y"

lemma binds_in_dom_env:
  "binds x v e \<Longrightarrow> x |\<in>| dom_env e"
  unfolding binds_def dom_env_def
  by (induction e) (auto split: prod.splits if_splits)

lemma fresh_heap_key:
  "fresh_in_config xs (config_mk t fs h e lv) \<Longrightarrow>
   x \<in> set xs \<Longrightarrow> binds x v h \<Longrightarrow> False"
  by (auto simp: fresh_in_config_def dest: binds_in_dom_env)

lemma fresh_cons_preserves_binding:
  assumes "fresh_in_config [x,w] (config_mk t fs h e lv)" and "binds y i h"
  shows "binds y i ((x,j) # h)"
proof -
  have "x \<noteq> y"
    using fresh_heap_key[OF assms(1), of x i] assms(2) by auto
  then show ?thesis using assms(2) by (simp add: binds_def)
qed

lemma update_preserves_other_bindings:
  "heap_update h x a z h' \<Longrightarrow> binds y i h \<Longrightarrow>
   y \<noteq> x \<Longrightarrow> binds y i h'"
  by (auto simp: heap_update_def)

lemma red_preserves_other_bindings:
  assumes "red (config_mk t fs h e lv) (config_mk t' fs' h' e' lv')"
    and "binds y i h"
  shows "binds y i h' \<or>
         (\<exists>w a v z. t = trm_write (avar_f w) a (avar_f v) \<and>
             binds w y e \<and> binds v z e \<and> heap_update h y a z h')"
  using assms
  by (cases rule: red.cases)
     (auto intro: fresh_cons_preserves_binding update_preserves_other_bindings)

lemma red_closure_binding_loss:
  assumes "red_closure c n d"
    and "case c of config_mk _ _ h _ _ \<Rightarrow> binds y i h"
    and "\<not> (case d of config_mk _ _ h _ _ \<Rightarrow> binds y i h)"
  shows "\<exists>k w a v h0 fs0 e0 lv0.
          red_closure c k (config_mk (trm_write (avar_f w) a (avar_f v)) fs0 h0 e0 lv0) \<and>
          k < n \<and> binds y i h0 \<and> binds w y e0"
  using assms
proof (induction rule: red_closure.induct)
  case 1
  then show ?case by contradiction
next
  case (2 c n d f)
  obtain t0 fs0 h0 e0 lv0 where d_cfg: "d = config_mk t0 fs0 h0 e0 lv0"
    by (cases d)
  obtain t' fs' h' e' lv' where f_cfg: "f = config_mk t' fs' h' e' lv'"
    by (cases f)
  have step: "red (config_mk t0 fs0 h0 e0 lv0) (config_mk t' fs' h' e' lv')"
    using "2.hyps"(2) by (simp only: d_cfg f_cfg)
  show ?case
  proof (cases "binds y i h0")
    case True
    have "\<not> binds y i h'" using "2.prems"(2) by (simp add: f_cfg)
    from red_preserves_other_bindings[OF step True] this
    obtain w a v where write_head: "t0 = trm_write (avar_f w) a (avar_f v)" "binds w y e0"
      by blast
    have "red_closure c n (config_mk (trm_write (avar_f w) a (avar_f v)) fs0 h0 e0 lv0) \<and>
          n < Suc n \<and> binds y i h0 \<and> binds w y e0"
      using "2.hyps"(1) True write_head by (simp add: d_cfg)
    then show ?thesis by blast
  next
    case False
    have lost: "\<not> (case d of config_mk _ _ h _ _ \<Rightarrow> binds y i h)"
      using False by (simp add: d_cfg)
    from "2.IH"[OF "2.prems"(1) lost] show ?thesis by (blast intro: less_SucI)
  qed
qed

lemma write_receiver_ty:
  assumes "ty_trm md f go e t T"
    and "mode_has_mutability' md"
    and "t = trm_write (avar_f w) a (avar_f v)"
  shows "ty_trm md f objctx_empty e (trm_var (avar_f w)) (mut_marker typ_bot)"
  using assms
  by (induction arbitrary: w a v rule: ty_trm_ty_lit_ty_def_ty_defs.inducts(1))
     (auto intro: ty_trm_var)

lemma well_typed_write_is_mutably_reachable:
  assumes "mode_has_mutability' md"
    and "ty_config md f (config_mk (trm_write (avar_f w) a (avar_f v)) fs h e lv) u"
    and "binds w y e"
  shows "mut_reach md f (config_mk (trm_write (avar_f w) a (avar_f v)) fs h e lv) y"
  using assms(2,1,3)
  by (cases rule: ty_config.cases)
     (auto intro!: mut_reach.intros(2) intro: tfree_trm_write_l write_receiver_ty)

lemma immutability_single_step:
  assumes "mode_has_mutability' md"
    and "binds y (item_obj ds) h"
    and "ty_config md f (config_mk t fs h e lv) u"
    and "red (config_mk t fs h e lv) (config_mk t' fs' h' e' lv')"
  shows "binds y (item_obj ds) h' \<or> mut_reach md f (config_mk t fs h e lv) y"
  using red_preserves_other_bindings[OF assms(4,2)] assms(1,3)
  by (auto intro: well_typed_write_is_mutably_reachable)


lemma subtyp_and_mono:
  assumes "subtyp md g objctx_empty e A A'" "subtyp md g objctx_empty e B B'"
  shows "subtyp md g objctx_empty e (typ_and A B) (typ_and A' B')"
  using assms by (meson subtyp_and11 subtyp_and12 subtyp_and2 subtyp_trans)

lemma subtyp_or_mono:
  assumes "subtyp md g objctx_empty e A A'" "subtyp md g objctx_empty e B B'"
  shows "subtyp md g objctx_empty e (typ_or A B) (typ_or A' B')"
  using assms by (meson subtyp_or11 subtyp_or12 subtyp_or2 subtyp_trans)

lemma ty_incap_is_supertype:
  assumes "ty_incap md g go e T U"
  shows "subtyp md g objctx_empty e T U"
  using assms
proof (induction rule: ty_var_subtyp_ty_incap.inducts(3)
        [where ?P1.0="\<lambda>_ _ _ _ _ _. True" and ?P2.0="\<lambda>_ _ _ _ _ _. True"])
  case (ty_incap_sel md g e x A S T y U)
  have "subtyp md g objctx_empty e (typ_sel (avar_f x) A (avar_f y)) (open_rec_typ 0 y T)"
    using ty_incap_sel.hyps(1) by (rule subtyp_sel1)
  then show ?case using ty_incap_sel.IH by (rule subtyp_trans)
qed (auto intro: subtyp_refl subtyp_top subtyp_bot subtyp_and_mono subtyp_or_mono)

lemma subtyp_mut_marker_mono:
  assumes "\<And>x. subtyp md g objctx_empty e (open_rec_typ 0 x A) (open_rec_typ 0 x B)"
  shows "subtyp md g objctx_empty e (mut_marker A) (mut_marker B)"
  using assms by (intro subtyp_typ allI subtyp_refl) simp_all

lemma subtyp_mut_marker_and:
  assumes "subtyp md g objctx_empty e S (mut_marker A)"
      and "subtyp md g objctx_empty e S (mut_marker B)"
  shows "subtyp md g objctx_empty e S (mut_marker (typ_and A B))"
proof -
  have "subtyp md g objctx_empty e
      (typ_and (mut_marker A) (mut_marker B))
      (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability)
                        (typ_or typ_bot typ_bot) (typ_and A B)))"
    by (rule subtyp_typ_and)
  moreover have "subtyp md g objctx_empty e
      (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability)
                        (typ_or typ_bot typ_bot) (typ_and A B)))
      (mut_marker (typ_and A B))"
    by (intro subtyp_typ allI) (simp_all add: subtyp_bot subtyp_refl)
  ultimately show ?thesis using subtyp_and2[OF assms] by (meson subtyp_trans)
qed

lemma capbnd_subtyping:
  assumes "ty_capbnd md c g go e T B"
  shows "(\<forall>x. subtyp md g objctx_empty e typ_top (open_rec_typ 0 x B)) \<or>
         subtyp md g objctx_empty e T (mut_marker B)"
  using assms
proof (induction rule: ty_capbnd.induct)
  case (ty_capbnd_cap_sel md c g e S T)
  have "c = typ_refcap_mutability" by (cases c) simp
  moreover have "subtyp md g objctx_empty e
        (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) S T)) (mut_marker T)"
    by (intro subtyp_typ allI) (simp_all add: subtyp_refl subtyp_bot)
  ultimately show ?case by simp
next
  case ty_capbnd_sel
  then show ?case by (meson subtyp_sel1 subtyp_trans)
next
  case (ty_capbnd_and md c g e A A' B B')
  from ty_capbnd_and.IH show ?case
  proof (elim disjE)
    assume A: "\<forall>x. subtyp md g objctx_empty e typ_top (open_rec_typ 0 x A')"
    assume B: "\<forall>x. subtyp md g objctx_empty e typ_top (open_rec_typ 0 x B')"
    show ?case using A B by (auto intro: subtyp_and2)
  next
    assume A: "\<forall>x. subtyp md g objctx_empty e typ_top (open_rec_typ 0 x A')"
    assume B: "subtyp md g objctx_empty e B (mut_marker B')"
    have "subtyp md g objctx_empty e (mut_marker B') (mut_marker (typ_and A' B'))"
      using A
      by (intro subtyp_mut_marker_mono)
         (auto intro: subtyp_and2 subtyp_refl subtyp_trans[OF subtyp_top])
    then show ?case using B by (meson subtyp_and12 subtyp_trans)
  next
    assume A: "subtyp md g objctx_empty e A (mut_marker A')"
    assume B: "\<forall>x. subtyp md g objctx_empty e typ_top (open_rec_typ 0 x B')"
    have "subtyp md g objctx_empty e (mut_marker A') (mut_marker (typ_and A' B'))"
      using B
      by (intro subtyp_mut_marker_mono)
         (auto intro: subtyp_and2 subtyp_refl subtyp_trans[OF subtyp_top])
    then show ?case using A by (meson subtyp_and11 subtyp_trans)
  next
    assume A: "subtyp md g objctx_empty e A (mut_marker A')"
    assume B: "subtyp md g objctx_empty e B (mut_marker B')"
    have "subtyp md g objctx_empty e (typ_and A B) (mut_marker A')"
      using A by (meson subtyp_and11 subtyp_trans)
    moreover have "subtyp md g objctx_empty e (typ_and A B) (mut_marker B')"
      using B by (meson subtyp_and12 subtyp_trans)
    ultimately show ?case using subtyp_mut_marker_and by blast
  qed
next
  case (ty_capbnd_or md c g e A A' B B')
  from ty_capbnd_or.IH show ?case
  proof (elim disjE)
    assume "\<forall>x. subtyp md g objctx_empty e typ_top (open_rec_typ 0 x A')"
    then show ?case by (auto intro: subtyp_trans[OF _ subtyp_or11])
  next
    assume "\<forall>x. subtyp md g objctx_empty e typ_top (open_rec_typ 0 x A')"
    then show ?case by (auto intro: subtyp_trans[OF _ subtyp_or11])
  next
    assume "\<forall>x. subtyp md g objctx_empty e typ_top (open_rec_typ 0 x B')"
    then show ?case by (auto intro: subtyp_trans[OF _ subtyp_or12])
  next
    assume A: "subtyp md g objctx_empty e A (mut_marker A')"
    assume B: "subtyp md g objctx_empty e B (mut_marker B')"
    have "subtyp md g objctx_empty e (mut_marker A') (mut_marker (typ_or A' B'))"
      by (rule subtyp_mut_marker_mono) (simp add: subtyp_or11)
    then have a: "subtyp md g objctx_empty e A (mut_marker (typ_or A' B'))"
      using A by (rule subtyp_trans[rotated])
    have "subtyp md g objctx_empty e (mut_marker B') (mut_marker (typ_or A' B'))"
      by (rule subtyp_mut_marker_mono) (simp add: subtyp_or12)
    then have b: "subtyp md g objctx_empty e B (mut_marker (typ_or A' B'))"
      using B by (rule subtyp_trans[rotated])
    from subtyp_or2[OF a b] show ?case by blast
  qed
qed (auto intro: subtyp_refl subtyp_bot)

lemma capbnd_bottom_subtyping:
  assumes "ty_capbnd md c g go e T B"
      and "\<And>x. subtyp md g objctx_empty e (open_rec_typ 0 x B) typ_bot"
  shows "subtyp md g objctx_empty e T (mut_marker typ_bot)"
  using capbnd_subtyping[OF assms(1)]
proof (elim disjE)
  assume "\<forall>x. subtyp md g objctx_empty e typ_top (open_rec_typ 0 x B)"
  then have "subtyp md g objctx_empty e typ_top typ_bot"
    using assms(2)[of 0] by (meson subtyp_trans)
  then show ?thesis by (meson subtyp_top subtyp_bot subtyp_trans)
next
  assume "subtyp md g objctx_empty e T (mut_marker B)"
  moreover have "subtyp md g objctx_empty e (mut_marker B) (mut_marker typ_bot)"
    by (intro subtyp_mut_marker_mono) (simp add: assms(2))
  ultimately show ?thesis by (rule subtyp_trans)
qed


lemma open_preserves_tfree:
  "tfree_trm x t \<Longrightarrow> (\<And>k. tfree_trm x (open_rec_trm k y t))"
  "tfree_lit x l \<Longrightarrow> (\<And>k. tfree_lit x (open_rec_lit k y l))"
  "tfree_def x d \<Longrightarrow> (\<And>k. tfree_def x (open_rec_def k y d))"
  "tfree_defs x ds \<Longrightarrow> (\<And>k. tfree_defs x (open_rec_defs k y ds))"
  by (induction rule: tfree_trm_tfree_lit_tfree_def_tfree_defs.inducts)
     (auto intro: tfree_trm_tfree_lit_tfree_def_tfree_defs.intros)

lemma open_avar_tfree:
  "open_rec_avar k y a = avar_f x \<Longrightarrow> a = avar_f x \<or> x = y"
  by (cases a) (auto split: if_splits)

inductive_simps tfree_syntax:
  "tfree_trm x (trm_var a)"
  "tfree_trm x (trm_read a m)"
  "tfree_trm x (trm_apply a b)"
  "tfree_trm x (trm_let t b)"
  "tfree_trm x (trm_lit l t)"
  "tfree_trm x (trm_write a m b)"
  "tfree_trm x (trm_call a m b)"
  "tfree_lit x (lit_fun T t)"
  "tfree_lit x (lit_obj T ds)"
  "tfree_def x (def_typ A T)"
  "tfree_def x (def_fld a b)"
  "tfree_def x (def_met m t)"
  "tfree_defs x defs_nil"
  "tfree_defs x (defs_cons ds d)"

lemma open_tfree_cases_all:
  "(\<forall>k y x. tfree_trm x (open_rec_trm k y t) \<longrightarrow> tfree_trm x t \<or> x = y) \<and>
   (\<forall>k y x. tfree_lit x (open_rec_lit k y l) \<longrightarrow> tfree_lit x l \<or> x = y) \<and>
   (\<forall>k y x. tfree_def x (open_rec_def k y d) \<longrightarrow> tfree_def x d \<or> x = y) \<and>
   (\<forall>k y x. tfree_defs x (open_rec_defs k y ds) \<longrightarrow> tfree_defs x ds \<or> x = y)"
  by (rule trm_lit_decl_defs.induct)
     (auto simp: tfree_syntax dest: open_avar_tfree)

lemmas open_tfree_trm_cases = open_tfree_cases_all[THEN conjunct1, rule_format]

lemma mut_reach_term_stack:
  assumes "mut_reach md f (config_mk t' fs' h e lv') y"
      and "\<And>w. tfree_trm w t' \<or> tfree_stack w fs' \<Longrightarrow>
                    tfree_trm w t \<or> tfree_stack w fs"
  shows "mut_reach md f (config_mk t fs h e lv) y"
proof -
  have transfer: "case c of config_mk t0 fs0 h0 e0 _ \<Rightarrow>
        (\<forall>w. tfree_trm w t0 \<or> tfree_stack w fs0 \<longrightarrow>
             tfree_trm w t \<or> tfree_stack w fs) \<longrightarrow>
        mut_reach md f (config_mk t fs h0 e0 lv) z"
    if "mut_reach md f c z" for md f c z
    using that
  proof (induction rule: mut_reach.induct)
    case 1
    then show ?case by (simp; blast intro: mut_reach.intros(1))
  next
    case 2
    then show ?case
      by (simp only: config.simps) (meson mut_reach.intros(2))
  qed
  from transfer[OF assms(1)] assms(2) show ?thesis
    by (simp only: config.simps) blast
qed

lemma mut_reach_let_push:
  assumes "mut_reach md f (config_mk t (stack_cons (frame_let b) fs) h e lv') y"
  shows "mut_reach md f (config_mk (trm_let t b) fs h e lv) y"
  using assms
  by (rule mut_reach_term_stack)
     (auto elim!: tfree_stack.cases intro: tfree_trm_let_l tfree_trm_let_r)

lemma mut_reach_let_var:
  assumes "mut_reach md f (config_mk (open_rec_trm 0 x b) fs h e lv') y"
  shows "mut_reach md f (config_mk (trm_var (avar_f x)) (stack_cons (frame_let b) fs) h e lv) y"
  using assms
  by (rule mut_reach_term_stack)
     (auto dest: open_tfree_trm_cases intro: tfree_trm_var tfree_stack.intros)


lemma fresh_variable_fset:
  fixes L :: "var fset"
  shows "\<exists>x. x |\<notin>| L"
proof (rule ccontr)
  assume "\<not> (\<exists>x. x |\<notin>| L)"
  then have "fset L = UNIV" by auto
  then have "finite (UNIV :: var set)" using finite_fset[of L] by simp
  then show False by simp
qed

inductive_simps ctx_vis_push_iff: "ctx_vis (ctx_push g w k T) x"
inductive_simps ctx_vis_hide_iff: "ctx_vis (ctx_hide g) x"

lemma cofinite_visible_trm:
  assumes "\<forall>w. w |\<notin>| L \<longrightarrow> (\<forall>x.
        tfree_trm x (open_rec_trm 0 w t) \<longrightarrow> ctx_vis (ctx_push g w k T) x)"
      and "tfree_trm x t"
  shows "ctx_vis g x"
proof -
  obtain w where "w |\<notin>| L" and "w \<noteq> x"
    using fresh_variable_fset[of "finsert x L"] by auto
  moreover have "tfree_trm x (open_rec_trm 0 w t)"
    using assms(2) by (rule open_preserves_tfree(1))
  ultimately show ?thesis using assms(1) by (auto simp: ctx_vis_push_iff)
qed

lemma cofinite_visible_defs:
  assumes "\<forall>w. w |\<notin>| L \<longrightarrow> (\<forall>x.
        tfree_defs x (open_rec_defs 0 w ds) \<longrightarrow> ctx_vis (ctx_push g w k (open_rec_typ 0 w T)) x)"
      and "tfree_defs x ds"
  shows "ctx_vis g x"
proof -
  obtain w where "w |\<notin>| L" and "w \<noteq> x"
    using fresh_variable_fset[of "finsert x L"] by auto
  moreover have "tfree_defs x (open_rec_defs 0 w ds)"
    using assms(2) by (rule open_preserves_tfree(4))
  ultimately show ?thesis using assms(1) by (auto simp: ctx_vis_push_iff)
qed

lemma ctx_obj_met_visible_args:
  assumes "mode_visibility' md = mode_visibility_hide_method"
      and "ctx_vis (ctx_obj_met md g go a A b B) x"
  shows "x = a \<or> x = b"
  using assms
  by (cases go) (auto simp: ctx_obj_met_def Let_def ctx_vis_push_iff ctx_vis_hide_iff)

lemma cofinite_hidden_method:
  assumes "mode_visibility' md = mode_visibility_hide_method"
      and "\<forall>a. a |\<notin>| L \<longrightarrow> (\<forall>b. b \<noteq> a \<longrightarrow> b |\<notin>| L \<longrightarrow>
            (\<forall>x. tfree_trm x (open_rec_trm 0 a (open_rec_trm 1 b t)) \<longrightarrow>
                 ctx_vis (ctx_obj_met md g go a A b B) x))"
  shows "\<not> tfree_trm x t"
proof
  assume "tfree_trm x t"
  then have free: "tfree_trm x (open_rec_trm 0 a (open_rec_trm 1 b t))" for a b
    by (intro open_preserves_tfree(1))
  obtain a where a: "a |\<notin>| L" "a \<noteq> x"
    using fresh_variable_fset[of "finsert x L"] by auto
  obtain b where b: "b |\<notin>| L" "b \<noteq> x" "b \<noteq> a"
    using fresh_variable_fset[of "finsert a (finsert x L)"] by auto
  have "ctx_vis (ctx_obj_met md g go a A b B) x"
    using free[of a b] a b assms(2) by blast
  then show False using ctx_obj_met_visible_args[OF assms(1)] a b by blast
qed

lemma typed_visible_trm:
  "ty_trm md g go e t T \<Longrightarrow> mode_visibility' md = mode_visibility_hide_method
        \<Longrightarrow> \<forall>x. tfree_trm x t \<longrightarrow> ctx_vis g x"
and typed_visible_lit:
  "ty_lit md g go e l T \<Longrightarrow> mode_visibility' md = mode_visibility_hide_method
        \<Longrightarrow> \<forall>x. tfree_lit x l \<longrightarrow> ctx_vis g x"
and typed_visible_def:
  "ty_def md g go e d D \<Longrightarrow> mode_visibility' md = mode_visibility_hide_method
        \<Longrightarrow> \<forall>x. tfree_def x d \<longrightarrow> ctx_vis (ctx_obj g go) x"
and typed_visible_defs:
  "ty_defs md g go e ds T \<Longrightarrow> mode_visibility' md = mode_visibility_hide_method
        \<Longrightarrow> \<forall>x. tfree_defs x ds \<longrightarrow> ctx_vis (ctx_obj g go) x"
proof (induction rule: ty_trm_ty_lit_ty_def_ty_defs.inducts)
  case (ty_trm_let md g e t T L b U)
  have body: "\<forall>w. w |\<notin>| L \<longrightarrow> (\<forall>x.
      tfree_trm x (open_rec_trm 0 w b) \<longrightarrow> ctx_vis (ctx_push g w v_let T) x)"
    using ty_trm_let.IH(2) ty_trm_let.prems by blast
  show ?case
    using ty_trm_let.IH(1) ty_trm_let.prems cofinite_visible_trm[OF body]
    by (auto simp: tfree_syntax)
next
  case (ty_trm_lit md g e l T L b U)
  have body: "\<forall>w. w |\<notin>| L \<longrightarrow> (\<forall>x.
      tfree_trm x (open_rec_trm 0 w b) \<longrightarrow> ctx_vis (ctx_push g w v_let T) x)"
    using ty_trm_lit.IH(2) ty_trm_lit.prems by blast
  show ?case
    using ty_trm_lit.IH(1) ty_trm_lit.prems cofinite_visible_trm[OF body]
    by (auto simp: tfree_syntax)
next
  case (ty_lit_fun md L g T e t U)
  have body: "\<forall>w. w |\<notin>| L \<longrightarrow> (\<forall>x.
      tfree_trm x (open_rec_trm 0 w t) \<longrightarrow> ctx_vis (ctx_push g w v_par T) x)"
    using ty_lit_fun.IH ty_lit_fun.prems by blast
  show ?case using cofinite_visible_trm[OF body] by (auto simp: tfree_syntax)
next
  case (ty_lit_obj L md g T e ds)
  have body: "\<forall>w. w |\<notin>| L \<longrightarrow> (\<forall>x.
      tfree_defs x (open_rec_defs 0 w ds) \<longrightarrow>
      ctx_vis (ctx_push g w v_self (open_rec_typ 0 w T)) x)"
    using ty_lit_obj.IH ty_lit_obj.prems by simp
  show ?case using cofinite_visible_defs[OF body] by (auto simp: tfree_syntax)
next
  case (ty_def_met L md g go A B e t U m)
  have body: "\<forall>a. a |\<notin>| L \<longrightarrow> (\<forall>b. b \<noteq> a \<longrightarrow> b |\<notin>| L \<longrightarrow>
        (\<forall>x. tfree_trm x (open_rec_trm 0 a (open_rec_trm 1 b t)) \<longrightarrow>
             ctx_vis (ctx_obj_met md g go a A b B) x))"
    using ty_def_met.IH ty_def_met.prems by blast
  show ?case using cofinite_hidden_method[OF ty_def_met.prems body]
    by (simp add: tfree_syntax)
qed (auto simp: tfree_syntax)

lemma typed_method_no_tfree:
  assumes "ty_def md g go e (def_met m t) D"
      and "mode_visibility' md = mode_visibility_hide_method"
  shows "\<not> tfree_trm x t"
proof -
  from assms(1) obtain L A B R where body:
    "\<forall>a. a |\<notin>| L \<longrightarrow> (\<forall>b. b \<noteq> a \<longrightarrow> b |\<notin>| L \<longrightarrow>
       ty_trm md (ctx_obj_met md g go a A b B) objctx_empty e
          (open_rec_trm 0 a (open_rec_trm 1 b t))
          (open_rec_typ 0 a (open_rec_typ 1 b R)))"
    by (cases rule: ty_def.cases) auto
  have "\<forall>a. a |\<notin>| L \<longrightarrow> (\<forall>b. b \<noteq> a \<longrightarrow> b |\<notin>| L \<longrightarrow>
          (\<forall>x. tfree_trm x (open_rec_trm 0 a (open_rec_trm 1 b t)) \<longrightarrow>
               ctx_vis (ctx_obj_met md g go a A b B) x))"
  proof (intro allI impI)
    fix a b x
    assume fresh: "a |\<notin>| L" "b \<noteq> a" "b |\<notin>| L"
    assume free: "tfree_trm x (open_rec_trm 0 a (open_rec_trm 1 b t))"
    have "ty_trm md (ctx_obj_met md g go a A b B) objctx_empty e
            (open_rec_trm 0 a (open_rec_trm 1 b t))
            (open_rec_typ 0 a (open_rec_typ 1 b R))"
      using body fresh by blast
    from typed_visible_trm[OF this assms(2)] free
    show "ctx_vis (ctx_obj_met md g go a A b B) x" by blast
  qed
  from cofinite_hidden_method[OF assms(2) this] show ?thesis .
qed

lemma typed_defs_lookup:
  assumes "ty_defs md g go e ds T" "defs_has ds d"
  shows "\<exists>D. ty_def md g go e d D"
  using assms
  by (induction rule: ty_trm_ty_lit_ty_def_ty_defs.inducts(4)
        [where ?P1.0="\<lambda>_ _ _ _ _ _. True" and ?P2.0="\<lambda>_ _ _ _ _ _. True"
           and ?P3.0="\<lambda>_ _ _ _ _ _. True"])
     (auto simp: defs_has_def split: if_splits)

lemma typed_heap_method_no_tfree:
  assumes "mode_has_mutability' md"
      and "ty_config md g (config_mk t fs h e lv) U"
      and "binds y (item_obj ds) h" "defs_has ds (def_met m body)"
  shows "\<not> tfree_trm x body"
proof -
  from assms(2) have "heap_correspond md g e h" by (cases rule: ty_config.cases) auto
  then have "ty_item_s md g e h y"
    using binds_in_dom_env[OF assms(3)] unfolding heap_correspond_def by blast
  then obtain T where "ty_defs md g (objctx_heap y T) e ds (open_rec_typ 0 y T)"
    using assms(3) by (cases rule: ty_item_s.cases) (auto simp: binds_def)
  then obtain D where "ty_def md g (objctx_heap y T) e (def_met m body) D"
    using typed_defs_lookup[OF _ assms(4)] by blast
  moreover have "mode_visibility' md = mode_visibility_hide_method"
    using assms(1) by (cases md) (simp_all add: mode_has_mutability'_def mode_visibility'_def)
  ultimately show ?thesis by (rule typed_method_no_tfree)
qed

lemma mut_reach_call:
  assumes "mode_has_mutability' md"
      and "ty_config md f (config_mk (trm_call (avar_f w) m (avar_f v)) fs h e lv) U"
      and "binds y (item_obj ds) h" "defs_has ds (def_met m body)"
      and "mut_reach md f (config_mk (open_rec_trm 0 v (open_rec_trm 1 w body)) fs h e lv') z"
  shows "mut_reach md f (config_mk (trm_call (avar_f w) m (avar_f v)) fs h e lv) z"
proof (rule mut_reach_term_stack[OF assms(5)])
  fix x
  assume active: "tfree_trm x (open_rec_trm 0 v (open_rec_trm 1 w body)) \<or> tfree_stack x fs"
  have "\<not> tfree_trm x body" by (rule typed_heap_method_no_tfree[OF assms(1-4)])
  with active show "tfree_trm x (trm_call (avar_f w) m (avar_f v)) \<or> tfree_stack x fs"
    by (auto simp: tfree_syntax dest!: open_tfree_trm_cases)
qed


lemma ty_incap_admits_nocap:
  assumes "ty_incap md g go e T U"
  shows "subtyp md g objctx_empty e typ_nocap U"
  using assms
  by (induction rule: ty_var_subtyp_ty_incap.inducts(3)
        [where ?P1.0="\<lambda>_ _ _ _ _ _. True" and ?P2.0="\<lambda>_ _ _ _ _ _. True"])
     (auto intro: subtyp_top subtyp_refl subtyp_nocap_typ subtyp_nocap_bnd
          subtyp_nocap_fld subtyp_nocap_met subtyp_nocap_fun subtyp_and2
          subtyp_trans[OF _ subtyp_or11])

lemma dom_env_has_binding:
  "x |\<in>| dom_env e \<Longrightarrow> \<exists>v. binds x v e"
  unfolding dom_env_def binds_def
  by (induction e) (auto split: prod.splits if_splits)

lemma defs_update_field_origin:
  assumes "defs_update ds a z ds'" "defs_has ds' (def_fld b (avar_f q))"
  shows "defs_has ds (def_fld b (avar_f q)) \<or> (b = a \<and> q = z)"
  using assms
  by (induction rule: defs_update.induct)
     (auto simp: defs_has_def split: if_splits)

lemma heap_update_field_origin:
  assumes "heap_update h r a z h'" "binds y (item_obj ds') h'"
      and "defs_has ds' (def_fld b (avar_f q))"
  shows "(\<exists>ds. binds y (item_obj ds) h \<and> defs_has ds (def_fld b (avar_f q))) \<or>
         (y = r \<and> b = a \<and> q = z)"
proof (cases "y = r")
  case True
  from assms(1)[unfolded heap_update_def, THEN conjunct2, THEN conjunct2,
      THEN conjunct2, THEN conjunct2]
  obtain ds ds_next where
    old: "binds r (item_obj ds) h" and
    change: "defs_update ds a z ds_next" and
    new: "binds r (item_obj ds_next) h'"
    by (elim exE conjE)
  have "ds_next = ds'" using assms(2) new True by (simp add: binds_def)
  then have "defs_update ds a z ds'" using change by simp
  from defs_update_field_origin[OF this assms(3)] show ?thesis
  proof (elim disjE)
    assume "defs_has ds (def_fld b (avar_f q))"
    with old True show ?thesis by (intro disjI1 exI[of _ ds]) simp
  next
    assume "b = a \<and> q = z"
    with True show ?thesis by (intro disjI2) simp
  qed
next
  case False
  have dom: "dom_env h = dom_env h'"
    using assms(1)[unfolded heap_update_def, THEN conjunct2, THEN conjunct2, THEN conjunct1] .
  have "y |\<in>| dom_env h" using binds_in_dom_env[OF assms(2)] by (simp only: dom)
  from dom_env_has_binding[OF this] obtain i where old: "binds y i h" by (elim exE)
  have "binds y i h'" by (rule update_preserves_other_bindings[OF assms(1) old False])
  then have "i = item_obj ds'" using assms(2) by (simp add: binds_def)
  with old assms(3) show ?thesis by (intro disjI1 exI[of _ ds']) simp
qed

lemma mut_reach_write:
  assumes update: "heap_update h r a z h'"
      and reach: "mut_reach md f (config_mk (trm_var (avar_f v)) fs h' e lv') y"
      and stored_reachable: "ty_trm md f objctx_empty e (trm_var (avar_f r))
                   (typ_rcd (dec_fld a typ_bot (mut_marker typ_bot))) \<Longrightarrow>
                  mut_reach md f (config_mk (trm_write (avar_f w) a (avar_f v)) fs h e lv) z"
  shows "mut_reach md f (config_mk (trm_write (avar_f w) a (avar_f v)) fs h e lv) y"
proof -
  define initial where "initial = config_mk (trm_write (avar_f w) a (avar_f v)) fs h e lv"
  define final where "final = config_mk (trm_var (avar_f v)) fs h' e lv'"
  have transfer: "mut_reach md' f' c y' \<Longrightarrow>
      md' = md \<Longrightarrow> f' = f \<Longrightarrow> c = final \<Longrightarrow>
      mut_reach md f initial y'" for md' f' c y'
  proof (induction rule: mut_reach.induct)
    case (1 md' f' t0 fs0 h0 e0 lv0 p ds b q)
    have env: "e0 = e" and heap: "h0 = h'"
      using "1.prems"(3) unfolding final_def by (simp_all)
    have inert: "inert md f" using "1.hyps"(1) "1.prems" by simp
    have parent: "mut_reach md f initial p" using "1.IH" "1.prems" by simp
    have type: "ty_trm md f objctx_empty e (trm_var (avar_f p))
              (typ_rcd (dec_fld b typ_bot (mut_marker typ_bot)))"
      using "1.hyps"(5) "1.prems" env by simp
    have "binds p (item_obj ds) h'" using "1.hyps"(3) heap by simp
    from heap_update_field_origin[OF update this "1.hyps"(4)] show ?case
    proof (elim disjE)
      assume "\<exists>ds. binds p (item_obj ds) h \<and> defs_has ds (def_fld b (avar_f q))"
      then obtain ds_old where "binds p (item_obj ds_old) h" "defs_has ds_old (def_fld b (avar_f q))"
        by blast
      with inert parent type show ?thesis unfolding initial_def
        by (blast intro: mut_reach.intros(1))
    next
      assume "p = r \<and> b = a \<and> q = z"
      with type stored_reachable show ?thesis unfolding initial_def by simp
    qed
  next
    case 2
    then show ?case
      unfolding final_def initial_def
      by (simp add: tfree_syntax) (meson mut_reach.intros(2) tfree_trm_write_r)
  qed
  from transfer[OF reach refl refl] show ?thesis unfolding final_def initial_def by simp
qed


inductive_simps
  ctx_binds_push_cases: "ctx_binds x T (ctx_push g y k U)" and
  ctx_binds_hide_cases: "ctx_binds x T (ctx_hide g)" and
  ctx_ok_push_cases: "ctx_ok (ctx_push g y k U)"

lemma ctx_binds_after_binds:
  "ctx_binds_k_after x k T g p \<Longrightarrow> ctx_binds x T g"
  by (induction rule: ctx_binds_k_after.induct) (auto simp: ctx_binds_push_cases)

lemma ctx_binds_in_domain:
  "ctx_binds x T g \<Longrightarrow> x |\<in>| ctx_dom g"
  by (induction rule: ctx_binds.induct) auto

lemma ctx_binds_after_prefix:
  "ctx_binds_k_after y k U g p \<Longrightarrow> ctx_ok g \<Longrightarrow>
   ctx_binds x T p \<Longrightarrow> ctx_binds x T g"
  by (induction rule: ctx_binds_k_after.induct)
     (auto simp: ctx_ok_push_cases ctx_binds_push_cases dest: ctx_binds_in_domain)

lemma ctx_binds_unique_type:
  "ctx_binds x T g \<Longrightarrow> ctx_binds x U g \<Longrightarrow> T = U"
  by (induction rule: ctx_binds.induct) (auto simp: ctx_binds_push_cases ctx_binds_hide_cases)

lemma ctx_binds_visible:
  "ctx_weakens g \<Longrightarrow> ctx_binds x T g \<Longrightarrow> ctx_vis g x"
  by (induction rule: ctx_weakens.induct)
     (auto simp: ctx_binds_push_cases ctx_vis_push_iff elim: ctx_binds.cases)

lemma renv_corr_bound_types:
  assumes "renv_corr md g e" "ctx_ok g" "binds x y e" "ctx_binds x T g"
  shows "\<exists>U. ctx_binds y U g \<and> typ_corr md T U"
  using assms
proof (induction rule: renv_corr.induct)
  case 1
  then show ?case by (simp add: binds_def)
next
  case (2 w Tw g p z Tz r md e)
  show ?case
  proof (cases "x = w")
    case True
    with "2.prems"(2) have "y = z" by (simp add: binds_def)
    moreover have "T = Tw"
      using "2.prems"(3) True ctx_binds_after_binds[OF "2.hyps"(1)]
      by (meson ctx_binds_unique_type)
    moreover have "ctx_binds z Tz g"
      by (rule ctx_binds_after_prefix[OF "2.hyps"(1) "2.prems"(1)
                ctx_binds_after_binds[OF "2.hyps"(2)]])
    ultimately show ?thesis using "2.hyps"(3) by blast
  next
    case False
    with "2.prems"(2) have "binds x y e" by (simp add: binds_def)
    then show ?thesis using "2.IH" "2.prems"(1,3) by blast
  qed
qed

lemma typ_corr_subtype:
  assumes "typ_corr md T U"
  shows "subtyp md g objctx_empty e U T"
  using assms
proof (cases rule: typ_corr.cases)
  case 1
  then show ?thesis
    by (cases "mode_refcap_corr' md")
       (auto intro!: subtyp_and_mono subtyp_mut_marker_mono subtyp_refl
             intro: subtyp_bot)
next
  case 2
  then show ?thesis by (simp add: subtyp_refl)
qed

lemma open_rec_avar_commutes:
  "i \<noteq> j \<Longrightarrow>
   open_rec_avar i x (open_rec_avar j y a) = open_rec_avar j y (open_rec_avar i x a)"
  by (cases a) auto

lemma open_rec_types_commute_all:
  "(\<forall>i j. i \<noteq> j \<longrightarrow>
      open_rec_typ i x (open_rec_typ j y T) = open_rec_typ j y (open_rec_typ i x T)) \<and>
   (\<forall>i j. i \<noteq> j \<longrightarrow>
      open_rec_dec i x (open_rec_dec j y D) = open_rec_dec j y (open_rec_dec i x D))"
  by (rule typ_dec.induct) (auto simp: open_rec_avar_commutes)

lemmas open_rec_types_commute = open_rec_types_commute_all[THEN conjunct1, rule_format]
lemmas tyq_primitiveI = tyq_typ_nulary[OF typ_nulary.intros(1)]
                      tyq_typ_nulary[OF typ_nulary.intros(2)]
                      tyq_typ_nulary[OF typ_nulary.intros(3)]
lemmas tyq_and_orI = tyq_typ_andor[OF typ_andor.intros(1)]
                    tyq_typ_andor[OF typ_andor.intros(2)]

lemma tyq_open_rec:
  assumes "tyq_typ e T U"
  shows "tyq_typ e (open_rec_typ i x T) (open_rec_typ i x U)"
  using assms
  by (induction arbitrary: i rule: tyq_typ.induct)
     (auto simp: open_rec_types_commute[of 0 "Suc k" for k]
                 open_rec_types_commute[of "Suc 0" "Suc (Suc k)" for k]
           intro: tyq_typ.intros tyq_primitiveI tyq_and_orI
           elim!: typ_nulary.cases typ_andor.cases; rule tyq_and_orI; assumption)

lemma typ_indep_alias_open:
  assumes "typ_indep a T" "a = avar_b i" "tyq_var e x y"
  shows "tyq_typ e (open_rec_typ i x T) (open_rec_typ i y T)"
  using assms
proof (induction arbitrary: i rule: typ_indep.induct)
  case (typ_indep_sel v a b)
  then show ?case by (cases a; cases b) (auto intro: tyq_typ_sel)
next
  case (typ_indep_sel_normal v b a A)
  then show ?case by (cases a; cases b) (auto intro: tyq_typ_sel_normal tyq_typ_sel)
qed (auto intro: tyq_typ.intros tyq_open_rec tyq_and_orI tyq_primitiveI
           elim!: typ_nulary.cases)


lemmas ty_incap_induct = ty_var_subtyp_ty_incap.inducts(3)
  [where ?P1.0="\<lambda>_ _ _ _ _ _. True" and ?P2.0="\<lambda>_ _ _ _ _ _. True"]
lemmas ty_var_induct = ty_var_subtyp_ty_incap.inducts(1)
  [where ?P2.0="\<lambda>_ _ _ _ _ _. True" and ?P3.0="\<lambda>_ _ _ _ _ _. True"]

lemma structural_incap_no_selection:
  "ty_incap md g go e T U \<Longrightarrow> mode_incap' md \<noteq> mode_incap_nocap \<Longrightarrow>
   U = typ_sel a A b \<Longrightarrow> False"
  by (induction rule: ty_incap_induct) auto

inductive_cases
  tyq_topE: "tyq_typ e typ_top T" and
  tyq_typE: "tyq_typ e (typ_rcd (dec_typ A S U)) T" and
  tyq_metE: "tyq_typ e (typ_rcd (dec_met a C S U)) T" and
  tyq_fldE: "tyq_typ e (typ_rcd (dec_fld a S U)) T" and
  tyq_bndE: "tyq_typ e (typ_bnd A) T" and
  tyq_funE: "tyq_typ e (typ_fun A B) T" and
  tyq_andE: "tyq_typ e (typ_and A B) T" and
  tyq_orE: "tyq_typ e (typ_or A B) T"

lemma structural_incap_fixed_tyq:
  assumes "ty_incap md g go e T U" "T = U" "tyq_typ e T V"
      and "mode_incap' md \<noteq> mode_incap_nocap"
  shows "ty_incap md g objctx_empty e V V"
  using assms
proof (induction arbitrary: V rule: ty_incap_induct)
  case ty_incap_sel
  then show ?case by (meson structural_incap_no_selection)
qed (auto elim!: tyq_topE tyq_typE tyq_metE tyq_fldE tyq_bndE tyq_funE tyq_andE tyq_orE
                 typ_nulary.cases typ_andor.cases
          intro: ty_var_subtyp_ty_incap.intros)

lemma incap_fixed_tyq:
  assumes "ty_incap md g go e T T" "tyq_typ e T V"
  shows "ty_incap md g objctx_empty e V V"
proof (cases "mode_incap' md = mode_incap_nocap")
  case True
  from ty_incap_admits_nocap[OF assms(1)] subtyp_tyq[OF assms(2), of md g]
  have "subtyp md g objctx_empty e typ_nocap V" by (rule subtyp_trans)
  with True show ?thesis by (rule ty_incap_nocap[rotated])
next
  case False
  from structural_incap_fixed_tyq[OF assms(1) refl assms(2) False] show ?thesis .
qed

lemma ref_type_to_location:
  assumes "ty_var md g go e x T" "ctx_ok g" "renv_corr md g e" "binds x y e"
  shows "ty_var md g objctx_empty e y T"
  using assms
proof (induction arbitrary: y rule: ty_var_induct)
  case (ty_var_var x T g md e)
  obtain U where "ctx_binds y U g" "typ_corr md T U"
    using renv_corr_bound_types[OF ty_var_var.prems(2,1,3) ty_var_var.hyps] by blast
  from ty_var_var[OF this(1), of md e] typ_corr_subtype[OF this(2), of g e]
  show ?case by (rule ty_var_sub)
next
  case (ty_rec_intro md g e x T)
  have q: "tyq_typ e (open_rec_typ 0 x T) (open_rec_typ 0 y T)"
    using typ_indep_alias_open[OF ty_rec_intro.hyps(2) refl
              tyq_var_binds[OF ty_rec_intro.prems(3)]] .
  have "ty_var md g objctx_empty e y (open_rec_typ 0 x T)"
    using ty_rec_intro.IH(1) ty_rec_intro.prems by blast
  from ty_var_sub[OF this subtyp_tyq[OF q]]
  have "ty_var md g objctx_empty e y (open_rec_typ 0 y T)" .
  moreover have "mode_has_incap' md \<Longrightarrow>
      ty_incap md g objctx_empty e (open_rec_typ 0 y T) (open_rec_typ 0 y T)"
    using q ty_rec_intro.hyps(3) by (meson incap_fixed_tyq)
  ultimately show ?case using ty_rec_intro.hyps(2)
    by (blast intro: ty_rec_intro)
next
  case (ty_rec_elim md g e x T)
  have q: "tyq_typ e (open_rec_typ 0 y T) (open_rec_typ 0 x T)"
    using typ_indep_alias_open[OF ty_rec_elim.hyps(2) refl
              tyq_var_sym[OF tyq_var_binds[OF ty_rec_elim.prems(3)]]] .
  have "ty_var md g objctx_empty e y (typ_bnd T)"
    using ty_rec_elim.IH ty_rec_elim.prems by blast
  from ty_rec_elim[OF this ty_rec_elim.hyps(2)] subtyp_tyq[OF q]
  show ?case by (rule ty_var_sub)
qed (auto intro: ty_var_and ty_var_sub ty_var_mut_top)

theorem immutability_guarantee:
  "mode_has_mutability' md \<Longrightarrow> binds y (item_obj ds) h1 \<Longrightarrow> ty_config md f (config_mk t1 fs1 h1 e1 l1) u \<Longrightarrow> red_closure (config_mk t1 fs1 h1 e1 l1) n (config_mk t2 fs2 h2 e2 l2) \<Longrightarrow> binds y (item_obj ds) h2 \<or> mut_reach md f (config_mk t1 fs1 h1 e1 l1) y"
  sorry
end
