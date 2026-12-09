theory Task
  imports Rodot_Config
begin
inductive mut_reach where
  "inert md f \<Longrightarrow> mut_reach md f (config_mk t fs h e lv) y \<Longrightarrow> binds y (item_obj ds) h \<Longrightarrow> defs_has ds (def_fld a (avar_f z)) \<Longrightarrow> ty_trm md f objctx_empty e (trm_var (avar_f y)) (typ_rcd (dec_fld a typ_bot (mut_marker typ_bot))) \<Longrightarrow> mut_reach md f (config_mk t fs h e lv) z"
| "inert md f \<Longrightarrow> tfree_trm w t \<or> tfree_stack w fs \<Longrightarrow> binds w y e \<Longrightarrow> ty_trm md f objctx_empty e (trm_var (avar_f w)) (mut_marker typ_bot) \<Longrightarrow> mut_reach md f (config_mk t fs h e lv) y"

lemma write_receiver_mutable:
  assumes "mode_has_mutability' md"
    and "ty_trm md g objctx_empty e (trm_write (avar_f w) a v) T"
  shows "ty_trm md g objctx_empty e (trm_var (avar_f w)) (mut_marker typ_bot)"
  using assms(2,1)
  by (induction "trm_write (avar_f w) a v" T rule: ty_trm_ty_lit_ty_def_ty_defs.inducts(1))
     (auto intro: ty_trm_var)

lemma binds_in_dom_env:
  "binds x v h \<Longrightarrow> x |\<in>| dom_env h"
  unfolding binds_def dom_env_def
  by (induction h) (auto split: prod.splits if_splits)

lemma fresh_heap_extension:
  assumes "binds x v h" "fresh_in_config [y,w] (config_mk t fs h e lv)"
  shows "binds x v ((y,u)#h)"
proof -
  have "x |\<in>| dom_env h" using assms(1) by (rule binds_in_dom_env)
  with assms(2) have "x \<noteq> y"
    by (auto simp: fresh_in_config_def)
  with assms(1) show ?thesis by (simp add: binds_def)
qed

lemma heap_binding_step:
  assumes "red (config_mk t fs h e lv) (config_mk t' fs' h' e' lv')"
    and "binds y i h"
  shows "binds y i h' \<or> (\<exists>w a v. t = trm_write (avar_f w) a v \<and> binds w y e)"
  using assms
proof (cases rule: red.cases)
  case (red_write z a q w v)
  with assms(2) show ?thesis
    by (cases "y = z") (auto simp: heap_update_def)
qed (auto intro: fresh_heap_extension)

lemma immutability_step:
  assumes "mode_has_mutability' md"
    and "binds y (item_obj ds) h"
    and "ty_config md f (config_mk t fs h e lv) u"
    and "red (config_mk t fs h e lv) (config_mk t' fs' h' e' lv')"
  shows "binds y (item_obj ds) h' \<or> mut_reach md f (config_mk t fs h e lv) y"
proof -
  from assms(3) obtain T where "inert md f"
    and typing: "ty_trm md f objctx_empty e t T"
    by (cases rule: ty_config.cases) auto
  from heap_binding_step[OF assms(4,2)] show ?thesis
  proof
    assume "binds y (item_obj ds) h'"
    then show ?thesis by (rule disjI1)
  next
    assume "\<exists>w a v. t = trm_write (avar_f w) a v \<and> binds w y e"
    then obtain w a v where "t = trm_write (avar_f w) a v" and "binds w y e"
      by blast
    with typing assms(1) have
      "ty_trm md f objctx_empty e (trm_var (avar_f w)) (mut_marker typ_bot)"
      by (auto intro: write_receiver_mutable)
    with \<open>inert md f\<close> \<open>t = trm_write (avar_f w) a v\<close> \<open>binds w y e\<close>
    show ?thesis by (auto intro: mut_reach.intros(2) tfree_trm_write_l)
  qed
qed

lemma first_write_to_object:
  assumes "red_closure c n d"
    and "binds y i (case c of config_mk _ _ h _ _ \<Rightarrow> h)"
    and "\<not> binds y i (case d of config_mk _ _ h _ _ \<Rightarrow> h)"
  shows "\<exists>k w a v stk heap env live.
    red_closure c k (config_mk (trm_write (avar_f w) a v) stk heap env live) \<and>
    k < n \<and> binds y i heap \<and> binds w y env"
  using assms
proof (induction rule: red_closure.induct)
  case 1
  then show ?case by simp
next
  case (2 c n mid dest)
  obtain mt ms mh me ml where middle: "mid = config_mk mt ms mh me ml"
    by (cases mid) blast
  obtain dt ds dh de dl where dest: "dest = config_mk dt ds dh de dl"
    by (cases dest) blast
  from "2.hyps"(2) middle dest have step:
    "red (config_mk mt ms mh me ml) (config_mk dt ds dh de dl)"
    by simp
  from "2.prems"(2) dest have absent: "\<not> binds y i dh"
    by simp
  from "2.hyps"(1) middle have prefix: "red_closure c n (config_mk mt ms mh me ml)"
    by simp
  show ?case
  proof (cases "binds y i mh")
    case True
    from heap_binding_step[OF step True] absent obtain w a v
      where "mt = trm_write (avar_f w) a v" and "binds w y me"
      by blast
    with True prefix show ?thesis by force
  next
    case False
    with middle "2.IH"[OF "2.prems"(1)] obtain k w a v stk heap env live where
      "red_closure c k (config_mk (trm_write (avar_f w) a v) stk heap env live)"
      "k < n" "binds y i heap" "binds w y env"
      by auto
    moreover from \<open>k < n\<close> have "k < Suc n" by simp
    ultimately show ?thesis by blast
  qed
qed

lemma subtyp_mut_marker:
  assumes "\<And>x. subtyp md g objctx_empty e (open_rec_typ 0 x S) (open_rec_typ 0 x T)"
  shows "subtyp md g objctx_empty e (mut_marker S) (mut_marker T)"
  by (intro subtyp_typ allI subtyp_refl assms)

lemma subtyp_mut_marker_meet:
  assumes "subtyp md g objctx_empty e U (mut_marker S)"
    and "subtyp md g objctx_empty e U (mut_marker T)"
  shows "subtyp md g objctx_empty e U (mut_marker (typ_and S T))"
proof -
  have "subtyp md g objctx_empty e (typ_and (mut_marker S) (mut_marker T))
    (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability)
      (typ_or typ_bot typ_bot) (typ_and S T)))"
    by (rule subtyp_typ_and)
  moreover have "subtyp md g objctx_empty e
    (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability)
      (typ_or typ_bot typ_bot) (typ_and S T))) (mut_marker (typ_and S T))"
    by (intro subtyp_typ allI) (simp_all add: subtyp_bot subtyp_refl)
  ultimately show ?thesis
    using subtyp_and2[OF assms] by (meson subtyp_trans)
qed

lemma capbnd_mut_marker:
  assumes "ty_capbnd md typ_refcap_mutability g objctx_empty e T C"
  shows "(\<forall>x. subtyp md g objctx_empty e typ_top (open_rec_typ 0 x C))
    \<or> subtyp md g objctx_empty e T (mut_marker C)"
  using assms
proof (induction rule: ty_capbnd.induct)
  case ty_capbnd_cap_sel
  show ?case
    by (rule disjI2, intro subtyp_typ allI) (simp_all add: subtyp_bot subtyp_refl)
next
  case (ty_capbnd_and md c g e S A T B)
  have c: "c = typ_refcap_mutability" by (cases c) simp
  have ml: "subtyp md g objctx_empty e (mut_marker A) (mut_marker (typ_and A B))"
    if "\<forall>x. subtyp md g objctx_empty e typ_top (open_rec_typ 0 x B)"
    using that by (intro subtyp_mut_marker)
      (simp add: subtyp_and2 subtyp_refl subtyp_trans[OF subtyp_top])
  have mr: "subtyp md g objctx_empty e (mut_marker B) (mut_marker (typ_and A B))"
    if "\<forall>x. subtyp md g objctx_empty e typ_top (open_rec_typ 0 x A)"
    using that by (intro subtyp_mut_marker)
      (simp add: subtyp_and2 subtyp_refl subtyp_trans[OF subtyp_top])
  from ty_capbnd_and.IH show ?case
    unfolding c
    by (auto simp: subtyp_and2 intro: subtyp_mut_marker_meet
        subtyp_trans[OF subtyp_and11] subtyp_trans[OF subtyp_and12] ml mr subtyp_trans)
next
  case (ty_capbnd_or md c g e S A T B)
  have c: "c = typ_refcap_mutability" by (cases c) simp
  have a: "subtyp md g objctx_empty e (mut_marker A) (mut_marker (typ_or A B))"
    by (intro subtyp_mut_marker) (simp add: subtyp_or11)
  have b: "subtyp md g objctx_empty e (mut_marker B) (mut_marker (typ_or A B))"
    by (intro subtyp_mut_marker) (simp add: subtyp_or12)
  show ?case using ty_capbnd_or.IH a b unfolding c
    by (auto intro: subtyp_or2 subtyp_trans[OF _ subtyp_or11]
        subtyp_trans[OF _ subtyp_or12] subtyp_trans)
qed (auto intro: subtyp_bot subtyp_refl subtyp_typ subtyp_trans[OF subtyp_sel1])

lemma capbnd_bottom_mutable:
  assumes "ty_capbnd md typ_refcap_mutability g objctx_empty e T C"
    and "\<And>x. subtyp md g objctx_empty e (open_rec_typ 0 x C) typ_bot"
  shows "subtyp md g objctx_empty e T (mut_marker typ_bot)"
proof -
  from capbnd_mut_marker[OF assms(1)] show ?thesis
  proof
    assume "\<forall>x. subtyp md g objctx_empty e typ_top (open_rec_typ 0 x C)"
    then have "subtyp md g objctx_empty e typ_top (open_rec_typ 0 0 C)"
      by blast
    then have "subtyp md g objctx_empty e typ_top typ_bot"
      using assms(2)[of 0] by (rule subtyp_trans)
    then show ?thesis by (meson subtyp_bot subtyp_top subtyp_trans)
  next
    assume "subtyp md g objctx_empty e T (mut_marker C)"
    moreover have "subtyp md g objctx_empty e (mut_marker C) (mut_marker typ_bot)"
      by (intro subtyp_mut_marker) (simp add: assms(2))
    ultimately show ?thesis by (rule subtyp_trans)
  qed
qed

lemma mut_reach_field_from_capbnd:
  assumes "inert md g" and "mut_reach md g (config_mk t fs h e lv) x"
    and "binds x (item_obj ds) h" and "defs_has ds (def_fld a (avar_f z))"
    and "ty_trm md g objctx_empty e (trm_var (avar_f x)) (typ_rcd (dec_fld a S T))"
    and "ty_capbnd md typ_refcap_mutability g objctx_empty e T C"
    and "\<And>v. subtyp md g objctx_empty e (open_rec_typ 0 v C) typ_bot"
  shows "mut_reach md g (config_mk t fs h e lv) z"
proof -
  from assms(6,7) have "subtyp md g objctx_empty e T (mut_marker typ_bot)"
    by (rule capbnd_bottom_mutable)
  then have "subtyp md g objctx_empty e (typ_rcd (dec_fld a S T))
    (typ_rcd (dec_fld a typ_bot (mut_marker typ_bot)))"
    by (intro subtyp_fld subtyp_bot)
  with assms(5) have
    "ty_trm md g objctx_empty e (trm_var (avar_f x))
      (typ_rcd (dec_fld a typ_bot (mut_marker typ_bot)))"
    by (auto intro: ty_trm_sub)
  with assms(1-4) show ?thesis by (rule mut_reach.intros(1))
qed

lemma open_free_avar_cases:
  "open_rec_avar n x a = avar_f w \<Longrightarrow> a = avar_f w \<or> w = x"
  by (cases a) (auto split: if_splits)

inductive_cases tfree_trm_shape:
  "tfree_trm w (trm_var a)" "tfree_trm w (trm_read a l)"
  "tfree_trm w (trm_apply a b)" "tfree_trm w (trm_let a b)"
  "tfree_trm w (trm_lit l b)" "tfree_trm w (trm_write a l b)"
  "tfree_trm w (trm_call a l b)"
inductive_cases tfree_lit_shape: "tfree_lit w (lit_fun T t)" "tfree_lit w (lit_obj T ds)"
inductive_cases tfree_def_shape:
  "tfree_def w (def_fld l a)" "tfree_def w (def_met l t)" "tfree_def w (def_typ l T)"
inductive_cases tfree_defs_shape: "tfree_defs w defs_nil" "tfree_defs w (defs_cons ds d)"

lemma tfree_open_cases_aux:
  "(\<forall>n x w. tfree_trm w (open_rec_trm n x t) \<longrightarrow> tfree_trm w t \<or> w = x) \<and>
   (\<forall>n x w. tfree_lit w (open_rec_lit n x lt) \<longrightarrow> tfree_lit w lt \<or> w = x) \<and>
   (\<forall>n x w. tfree_def w (open_rec_def n x d) \<longrightarrow> tfree_def w d \<or> w = x) \<and>
   (\<forall>n x w. tfree_defs w (open_rec_defs n x ds) \<longrightarrow> tfree_defs w ds \<or> w = x)"
  apply (rule trm_lit_decl_defs.induct)
  apply (auto dest!: open_free_avar_cases
      elim!: tfree_trm_shape tfree_lit_shape tfree_def_shape tfree_defs_shape
      intro: tfree_trm_tfree_lit_tfree_def_tfree_defs.intros)
  by (meson tfree_trm_let_r tfree_trm_lit_r tfree_defs_cons_r)+

lemmas tfree_open_cases = tfree_open_cases_aux[THEN conjunct1, rule_format]

lemma mut_reach_free_mono:
  assumes "mut_reach md f (config_mk t' fs' h e lv') y"
    and "\<And>w. tfree_trm w t' \<or> tfree_stack w fs' \<Longrightarrow> tfree_trm w t \<or> tfree_stack w fs"
  shows "mut_reach md f (config_mk t fs h e lv) y"
  using assms(1)
  by (induction md f "config_mk t' fs' h e lv'" y rule: mut_reach.induct)
     (auto dest!: assms(2) intro: mut_reach.intros)

lemma mut_reach_return_to_let:
  assumes "mut_reach md f (config_mk (open_rec_trm 0 x b) fs h e lv') y"
  shows "mut_reach md f (config_mk (trm_var (avar_f x)) (stack_cons (frame_let b) fs) h e lv) y"
  using assms
  by (rule mut_reach_free_mono)
     (auto dest: tfree_open_cases
       intro: tfree_trm_var tfree_stack.intros)

lemma mut_reach_push_let:
  assumes "mut_reach md f (config_mk t (stack_cons (frame_let b) fs) h e lv') y"
  shows "mut_reach md f (config_mk (trm_let t b) fs h e lv) y"
  using assms
  by (rule mut_reach_free_mono)
     (auto elim: tfree_stack.cases intro: tfree_trm_let_l tfree_trm_let_r)

lemma tfree_open_aux:
  "(tfree_trm w t \<longrightarrow> (\<forall>n x. tfree_trm w (open_rec_trm n x t))) \<and>
   (tfree_lit w' l \<longrightarrow> (\<forall>n x. tfree_lit w' (open_rec_lit n x l))) \<and>
   (tfree_def w'' d \<longrightarrow> (\<forall>n x. tfree_def w'' (open_rec_def n x d))) \<and>
   (tfree_defs w''' ds \<longrightarrow> (\<forall>n x. tfree_defs w''' (open_rec_defs n x ds)))"
  by (rule tfree_trm_tfree_lit_tfree_def_tfree_defs.induct)
     (auto intro: tfree_trm_tfree_lit_tfree_def_tfree_defs.intros)

lemmas tfree_open_trm = tfree_open_aux[THEN conjunct1, rule_format]
lemmas tfree_open_defs =
  tfree_open_aux[THEN conjunct2, THEN conjunct2, THEN conjunct2, rule_format]

lemma choose_fresh_var:
  fixes L :: "var fset"
  obtains x where "x |\<notin>| L"
  using ex_new_if_finite[of "fset L"] by auto

inductive_cases ctx_vis_push_cases: "ctx_vis (ctx_push g x k T) w"
inductive_cases ctx_vis_hide_cases: "ctx_vis (ctx_hide g) w"

lemma visible_before_open_trm:
  assumes "\<forall>x. x |\<notin>| L \<longrightarrow>
    (\<forall>w. tfree_trm w (open_rec_trm 0 x b) \<longrightarrow> ctx_vis (ctx_push g x k T) w)"
  shows "\<forall>w. tfree_trm w b \<longrightarrow> ctx_vis g w"
proof (intro allI impI)
  fix w
  assume "tfree_trm w b"
  obtain x where "x |\<notin>| finsert w L" by (rule choose_fresh_var)
  then have "x |\<notin>| L" "x \<noteq> w" by auto
  then have "ctx_vis (ctx_push g x k T) w" using assms
    tfree_open_trm[OF \<open>tfree_trm w b\<close>, of 0 x] by blast
  then show "ctx_vis g w" using \<open>x \<noteq> w\<close> by (auto elim: ctx_vis_push_cases)
qed

lemma visible_before_open_defs:
  assumes "\<forall>x. x |\<notin>| L \<longrightarrow>
    (\<forall>w. tfree_defs w (open_rec_defs 0 x ds) \<longrightarrow>
      ctx_vis (ctx_obj g (objctx_lit x T)) w)"
  shows "\<forall>w. tfree_defs w ds \<longrightarrow> ctx_vis g w"
proof (intro allI impI)
  fix w
  assume "tfree_defs w ds"
  obtain x where "x |\<notin>| finsert w L" by (rule choose_fresh_var)
  then have "x |\<notin>| L" "x \<noteq> w" by auto
  then have "ctx_vis (ctx_obj g (objctx_lit x T)) w" using assms
    tfree_open_defs[OF \<open>tfree_defs w ds\<close>, of 0 x] by blast
  then show "ctx_vis g w" using \<open>x \<noteq> w\<close> by (auto elim: ctx_vis_push_cases)
qed

lemma method_visibility:
  assumes "mode_visibility' md = mode_visibility_hide_method"
    and "\<forall>arg. arg |\<notin>| L \<longrightarrow> (\<forall>recv. recv \<noteq> arg \<longrightarrow>
      recv |\<notin>| L \<longrightarrow> (\<forall>w.
        tfree_trm w (open_rec_trm 0 arg (open_rec_trm 1 recv t)) \<longrightarrow>
        ctx_vis (ctx_obj_met md g go arg S recv T) w))"
  shows "\<not> tfree_trm w t"
proof
  assume free: "tfree_trm w t"
  obtain arg where arg: "arg |\<notin>| finsert w L" by (rule choose_fresh_var)
  obtain recv where recv: "recv |\<notin>| finsert arg (finsert w L)"
    by (rule choose_fresh_var)
  have "tfree_trm w (open_rec_trm 0 arg (open_rec_trm 1 recv t))"
    by (intro tfree_open_trm free)
  then have "ctx_vis (ctx_obj_met md g go arg S recv T) w"
    using assms(2) arg recv by auto
  then show False
    using assms(1) arg recv
    by (cases go) (auto simp: ctx_obj_met_def elim!: ctx_vis_push_cases ctx_vis_hide_cases)
qed

lemma typing_free_visible:
  "(ty_trm md g go e t A \<longrightarrow> mode_visibility' md = mode_visibility_hide_method
    \<longrightarrow> (\<forall>w. tfree_trm w t \<longrightarrow> ctx_vis g w)) \<and>
   (ty_lit md' g' go' e' l B \<longrightarrow> mode_visibility' md' = mode_visibility_hide_method
    \<longrightarrow> (\<forall>w. tfree_lit w l \<longrightarrow> ctx_vis g' w)) \<and>
   (ty_def md'' g'' go'' e'' d D \<longrightarrow> mode_visibility' md'' = mode_visibility_hide_method
    \<longrightarrow> (\<forall>w. tfree_def w d \<longrightarrow> ctx_vis (ctx_obj g'' go'') w)) \<and>
   (ty_defs md''' g''' go''' e''' ds E \<longrightarrow>
    mode_visibility' md''' = mode_visibility_hide_method
    \<longrightarrow> (\<forall>w. tfree_defs w ds \<longrightarrow> ctx_vis (ctx_obj g''' go''') w))"
  apply (rule ty_trm_ty_lit_ty_def_ty_defs.induct)
  apply (auto elim!: tfree_trm_shape tfree_lit_shape tfree_def_shape tfree_defs_shape)
  subgoal premises p for md g e t T L b U w
    by (rule visible_before_open_trm[where L=L and k=v_let and T=T and b=b,
          rule_format]) (use p in blast)+
  subgoal premises p for md g e l T L b U w
    by (rule visible_before_open_trm[where L=L and k=v_let and T=T and b=b,
          rule_format]) (use p in blast)+
  subgoal premises p for md L g T e b U w
    by (rule visible_before_open_trm[where L=L and k=v_par and T=T and b=b,
          rule_format]) (use p in blast)+
  subgoal premises p for L md g T e ds w
    by (rule visible_before_open_defs[where L=L and T=T and ds=ds,
          rule_format]) (use p in auto)
  subgoal premises p for L md g go S T e t U w
  proof -
    have "\<not> tfree_trm w t"
      by (rule method_visibility[OF p(2), where L=L and g=g and go=go and S=S and T=T])
         (use p(1) in auto)
    then show ?thesis using p(3) by contradiction
  qed
  done

lemmas typed_trm_free_visible = typing_free_visible[THEN conjunct1, rule_format]

lemma typed_method_no_free:
  assumes "ty_def md g go e (def_met m t) D"
    and "mode_visibility' md = mode_visibility_hide_method"
  shows "\<not> tfree_trm w t"
proof -
  from assms(1) obtain L S T U where body:
    "\<forall>arg. arg |\<notin>| L \<longrightarrow> (\<forall>recv. recv \<noteq> arg \<longrightarrow>
      recv |\<notin>| L \<longrightarrow>
        ty_trm md (ctx_obj_met md g go arg S recv T) objctx_empty e
          (open_rec_trm 0 arg (open_rec_trm 1 recv t))
          (open_rec_typ 0 arg (open_rec_typ 1 recv U)))"
    by (cases rule: ty_def.cases) auto
  show ?thesis
    by (rule method_visibility[OF assms(2), where L=L and g=g and go=go and S=S and T=T])
       (use body assms(2) in \<open>auto intro: typed_trm_free_visible\<close>)
qed

lemma typed_defs_member:
  assumes "ty_defs md g go e ds T" and "defs_has ds d"
  obtains D where "ty_def md g go e d D"
proof -
  have "\<exists>D. ty_def md g go e d D"
    using assms
  proof (induction ds arbitrary: T rule: measure_induct_rule[where f=size])
    case (less ds)
    show ?case
    proof (cases ds)
      case defs_nil
      with less.prems(2) show ?thesis by (simp add: defs_has_def)
    next
      case (defs_cons tail last)
      from less.prems(1) defs_cons have typed: "ty_defs md g go e (defs_cons tail last) T"
        by simp
      from less.prems(2) defs_cons have found: "defs_has (defs_cons tail last) d"
        by simp
      show ?thesis
      proof (cases "def_label last = def_label d")
        case True
        have "last = d" using True found by (simp add: defs_has_def)
        moreover from typed obtain D where "ty_def md g go e last D"
          by (cases rule: ty_defs.cases) auto
        ultimately show ?thesis by blast
      next
        case False
        with found have found_tail: "defs_has tail d" by (simp add: defs_has_def)
        from typed obtain T' where "ty_defs md g go e tail T'"
          using found_tail by (cases rule: ty_defs.cases) (auto simp: defs_has_def)
        moreover have "size tail < size ds" using defs_cons by simp
        ultimately show ?thesis using found_tail by (meson less.IH)
      qed
    qed
  qed
  then show thesis using that by blast
qed

lemma typed_heap_method_no_free:
  assumes "mode_has_mutability' md" and "heap_correspond md g e h"
    and "binds x (item_obj ds) h" and "defs_has ds (def_met m t)"
  shows "\<not> tfree_trm w t"
proof -
  have vis: "mode_visibility' md = mode_visibility_hide_method"
    using assms(1) by (cases md) (simp_all add: mode_has_mutability'_def mode_visibility'_def)
  have "ty_item_s md g e h x"
    using assms(2) binds_in_dom_env[OF assms(3)] unfolding heap_correspond_def by blast
  then obtain U where "ty_defs md g (objctx_heap x U) e ds (open_rec_typ 0 x U)"
    using assms(3) by (cases rule: ty_item_s.cases) (auto simp: binds_def)
  then obtain D where "ty_def md g (objctx_heap x U) e (def_met m t) D"
    using assms(4) by (rule typed_defs_member)
  then show ?thesis by (rule typed_method_no_free[OF _ vis])
qed

lemma mut_reach_before_call:
  assumes "mode_has_mutability' md" and "heap_correspond md g e h"
    and "binds x (item_obj ds) h" and "defs_has ds (def_met m t)"
    and "mut_reach md g (config_mk (open_rec_trm 0 v (open_rec_trm 1 w t)) fs h e lv') y"
  shows "mut_reach md g (config_mk (trm_call (avar_f w) m (avar_f v)) fs h e lv) y"
proof (rule mut_reach_free_mono[OF assms(5)])
  fix z
  assume "tfree_trm z (open_rec_trm 0 v (open_rec_trm 1 w t)) \<or> tfree_stack z fs"
  then have "tfree_trm z t \<or> z = w \<or> z = v \<or> tfree_stack z fs"
    by (auto dest!: tfree_open_cases)
  moreover have "\<not> tfree_trm z t" by (rule typed_heap_method_no_free[OF assms(1-4)])
  ultimately show "tfree_trm z (trm_call (avar_f w) m (avar_f v)) \<or> tfree_stack z fs"
    by (auto intro: tfree_trm_call_l tfree_trm_call_r)
qed

lemma dom_env_has_binding:
  "x |\<in>| dom_env h \<Longrightarrow> \<exists>v. binds x v h"
  by (metis binds_def dom_env_def fset_of_list.rep_eq map_of_eq_None_iff not_Some_eq set_map)

lemma heap_update_other_binding:
  assumes "heap_update h x l z h'" "b \<noteq> x" "binds b p h'"
  shows "binds b p h"
proof -
  have "b |\<in>| dom_env h" using binds_in_dom_env[OF assms(3)] assms(1)
    unfolding heap_update_def by blast
  then obtain q where "binds b q h" by (meson dom_env_has_binding)
  moreover then have "binds b q h'" using assms(1,2) unfolding heap_update_def by blast
  ultimately show ?thesis using assms(3) unfolding binds_def by simp
qed

lemma write_typing_field:
  assumes "ty_trm md g objctx_empty e (trm_write (avar_f w) l (avar_f v)) T"
  shows "\<exists>S U.
    ty_trm md g objctx_empty e (trm_var (avar_f w)) (typ_rcd (dec_fld l S U)) \<and>
    ty_trm md g objctx_empty e (trm_var (avar_f v)) S \<and>
    subtyp md g objctx_empty e U T"
  using assms
  apply (induction "trm_write (avar_f w) l (avar_f v)" T
      rule: ty_trm_ty_lit_ty_def_ty_defs.inducts(1))
  apply (auto intro: ty_trm_var subtyp_refl)
  by (meson subtyp_trans)

lemma get_def_after_update:
  assumes "defs_update ds l z ds'"
  shows "get_def a ds' =
    (if a = label_fld l then Some (def_fld l (avar_f z)) else get_def a ds)"
  using assms by (induction rule: defs_update.induct) auto

lemma mut_reach_before_write:
  assumes update: "heap_update h x l z h'"
    and value_binding: "binds v z e"
    and typed_value:
      "ty_trm md g objctx_empty e (trm_var (avar_f x))
        (typ_rcd (dec_fld l typ_bot (mut_marker typ_bot))) \<Longrightarrow>
       ty_trm md g objctx_empty e (trm_var (avar_f v)) (mut_marker typ_bot)"
    and reach: "mut_reach md g (config_mk (trm_var (avar_f v)) fs h' e lv') y"
  shows "mut_reach md g (config_mk (trm_write (avar_f w) l (avar_f v)) fs h e lv) y"
proof -
  from update obtain before after where old: "binds x (item_obj before) h"
    and change: "defs_update before l z after" and new: "binds x (item_obj after) h'"
    unfolding heap_update_def by blast
  let ?c = "config_mk (trm_write (avar_f w) l (avar_f v)) fs h e lv"
  from reach typed_value show ?thesis
  proof (induction md g "config_mk (trm_var (avar_f v)) fs h' e lv'" y rule: mut_reach.induct)
    case (1 md g b ds a q)
    then have i: "inert md g" and r: "mut_reach md g ?c b"
      and b: "binds b (item_obj ds) h'" and d: "defs_has ds (def_fld a (avar_f q))"
      and ty: "ty_trm md g objctx_empty e (trm_var (avar_f b))
        (typ_rcd (dec_fld a typ_bot (mut_marker typ_bot)))"
      by blast+
    show ?case
    proof (cases "b = x")
      case False
      from heap_update_other_binding[OF update False b] show ?thesis
        using i r d ty by (meson mut_reach.intros(1))
    next
      case True
      with b new have ds: "ds = after" by (simp add: binds_def)
      show ?thesis
      proof (cases "a = l")
        case False
        then have "defs_has before (def_fld a (avar_f q))"
          using d ds get_def_after_update[OF change, of "label_fld a"]
          by (simp add: defs_has_def)
        with True old i r ty show ?thesis by (meson mut_reach.intros(1))
      next
        case True
        then have "q = z" using d ds get_def_after_update[OF change, of "label_fld l"]
          by (simp add: defs_has_def)
        moreover have "ty_trm md g objctx_empty e (trm_var (avar_f v)) (mut_marker typ_bot)"
          using ty \<open>b = x\<close> True "1.prems" by simp
        ultimately show ?thesis using i value_binding tfree_trm_write_r
          by (meson mut_reach.intros(2))
      qed
    qed
  next
    case 2
    then show ?case
      by (auto elim!: tfree_trm_shape intro: mut_reach.intros(2) tfree_trm_write_r)
  qed
qed

lemma incap_supertype:
  assumes "ty_incap md g objctx_empty e T S"
  shows "subtyp md g objctx_empty e T S"
proof -
  have "(ty_var md g go e x A \<longrightarrow> True) \<and> (subtyp md g go e B C \<longrightarrow> True) \<and>
    (ty_incap md g objctx_empty e T S \<longrightarrow> subtyp md g objctx_empty e T S)"
    for go x A B C
    apply (rule ty_var_subtyp_ty_incap.induct)
    apply (auto intro: subtyp_refl subtyp_top subtyp_bot subtyp_trans[OF subtyp_sel1])
    apply (meson subtyp_and11 subtyp_and12 subtyp_and2 subtyp_trans)
    by (meson subtyp_or11 subtyp_or12 subtyp_or2 subtyp_trans)
  with assms show ?thesis by blast
qed

lemma read_typing_field:
  assumes "ty_trm md g objctx_empty e (trm_read (avar_f w) l) T"
  shows "\<exists>S U R.
    ty_trm md g objctx_empty e (trm_var (avar_f w)) (typ_rcd (dec_fld l S U)) \<and>
    viewpoint_adapt md w g objctx_empty e U R \<and> subtyp md g objctx_empty e R T"
  using assms
  apply (induction "trm_read (avar_f w) l" T rule: ty_trm_ty_lit_ty_def_ty_defs.inducts(1))
  apply (auto intro: ty_trm_var subtyp_refl)
  by (meson subtyp_trans)

lemma mut_reach_fold:
  assumes "mut_reach md g (config_mk t fs h e lv) y"
    and roots: "\<And>w x. inert md g \<Longrightarrow> tfree_trm w t \<or> tfree_stack w fs \<Longrightarrow>
      binds w x e \<Longrightarrow>
      ty_trm md g objctx_empty e (trm_var (avar_f w)) (mut_marker typ_bot) \<Longrightarrow> P x"
    and edges: "\<And>b ds a x. inert md g \<Longrightarrow> P b \<Longrightarrow> binds b (item_obj ds) h \<Longrightarrow>
      defs_has ds (def_fld a (avar_f x)) \<Longrightarrow>
      ty_trm md g objctx_empty e (trm_var (avar_f b))
        (typ_rcd (dec_fld a typ_bot (mut_marker typ_bot))) \<Longrightarrow> P x"
  shows "P y"
  using assms
  by (induction md g "config_mk t fs h e lv" y rule: mut_reach.induct)
     blast+

lemma mut_reach_before_read:
  assumes inert: "inert md g"
    and receiver: "binds w x e" and object: "binds x (item_obj ds) h"
    and field: "defs_has ds (def_fld a (avar_f z))"
    and new_ref: "ty_trm md g' objctx_empty ((v,z)#e) (trm_var (avar_f v))
      (mut_marker typ_bot) \<Longrightarrow>
      ty_trm md g objctx_empty e (trm_var (avar_f w)) (mut_marker typ_bot) \<and>
      ty_trm md g objctx_empty e (trm_var (avar_f x))
        (typ_rcd (dec_fld a typ_bot (mut_marker typ_bot)))"
    and old_refs: "\<And>b. b \<noteq> v \<Longrightarrow>
      ty_trm md g' objctx_empty ((v,z)#e) (trm_var (avar_f b)) (mut_marker typ_bot) \<Longrightarrow>
      ty_trm md g objctx_empty e (trm_var (avar_f b)) (mut_marker typ_bot)"
    and old_fields: "\<And>b ds l. binds b (item_obj ds) h \<Longrightarrow>
      ty_trm md g' objctx_empty ((v,z)#e) (trm_var (avar_f b))
        (typ_rcd (dec_fld l typ_bot (mut_marker typ_bot))) \<Longrightarrow>
      ty_trm md g objctx_empty e (trm_var (avar_f b))
        (typ_rcd (dec_fld l typ_bot (mut_marker typ_bot)))"
    and reach: "mut_reach md g' (config_mk (trm_var (avar_f v)) fs h ((v,z)#e) lv') y"
  shows "mut_reach md g (config_mk (trm_read (avar_f w) a) fs h e lv) y"
proof (rule mut_reach_fold[OF reach])
  let ?c = "config_mk (trm_read (avar_f w) a) fs h e lv"
  fix b u
  assume b: "tfree_trm b (trm_var (avar_f v)) \<or> tfree_stack b fs"
    "binds b u ((v,z)#e)"
    "ty_trm md g' objctx_empty ((v,z)#e) (trm_var (avar_f b)) (mut_marker typ_bot)"
  show "mut_reach md g ?c u"
  proof (cases "b = v")
    case True
    with b have "u = z" by (simp add: binds_def)
    from new_ref True b(3) have
      recv_type: "ty_trm md g objctx_empty e (trm_var (avar_f w)) (mut_marker typ_bot)"
      and field_type: "ty_trm md g objctx_empty e (trm_var (avar_f x))
        (typ_rcd (dec_fld a typ_bot (mut_marker typ_bot)))"
      by simp_all
    have "mut_reach md g ?c x" using inert receiver recv_type tfree_trm_read
      by (meson mut_reach.intros(2))
    then show ?thesis using inert object field field_type \<open>u = z\<close>
      by (meson mut_reach.intros(1))
  next
    case False
    with b(1) have "tfree_stack b fs" by (auto elim: tfree_trm_shape)
    moreover have "binds b u e" using False b(2) by (simp add: binds_def)
    ultimately show ?thesis using inert old_refs[OF False b(3)]
      by (meson mut_reach.intros(2))
  qed
next
  fix b ds l u
  assume "mut_reach md g (config_mk (trm_read (avar_f w) a) fs h e lv) b"
    and "binds b (item_obj ds) h" and "defs_has ds (def_fld l (avar_f u))"
    and "ty_trm md g' objctx_empty ((v,z)#e) (trm_var (avar_f b))
      (typ_rcd (dec_fld l typ_bot (mut_marker typ_bot)))"
  then show "mut_reach md g (config_mk (trm_read (avar_f w) a) fs h e lv) u"
    using inert old_fields by (meson mut_reach.intros(1))
qed

lemma ctx_binds_after_lookup:
  "ctx_binds_k_after w k T g tail \<Longrightarrow> ctx_binds w T g"
  by (induction rule: ctx_binds_k_after.induct) (auto intro: ctx_binds.intros)

lemma ctx_binds_dom:
  "ctx_binds w T g \<Longrightarrow> w |\<in>| ctx_dom g"
  by (induction rule: ctx_binds.induct) auto

lemma ctx_after_dom_mono:
  "ctx_binds_k_after w k T g tail \<Longrightarrow> x |\<in>| ctx_dom tail \<Longrightarrow> x |\<in>| ctx_dom g"
  by (induction rule: ctx_binds_k_after.induct) auto

inductive_cases ctx_ok_push: "ctx_ok (ctx_push g w k T)"

lemma ctx_ok_push_lift:
  assumes "ctx_ok (ctx_push g w k T)" and "ctx_binds x U g"
  shows "ctx_binds x U (ctx_push g w k T)"
proof -
  have "x \<noteq> w" using ctx_binds_dom[OF assms(2)] assms(1) by (auto elim: ctx_ok_push)
  then show ?thesis using assms(2) by (rule ctx_binds.intros(2))
qed

lemma ctx_after_lift_lookup:
  assumes "ctx_binds_k_after w k T g tail" and "ctx_ok g" and "ctx_binds x U tail"
  shows "ctx_binds x U g"
  using assms
  by (induction rule: ctx_binds_k_after.induct)
     (auto intro: ctx_ok_push_lift elim: ctx_ok_push)

lemma renv_corr_binding:
  assumes "renv_corr md g e" and "binds w x e"
  shows "\<exists>tw tx middle tail.
    ctx_binds_k_after w v_ref tw g middle \<and>
    ctx_binds_k_after x v_loc tx middle tail \<and>
    typ_corr md tw tx"
  using assms by (induction rule: renv_corr.induct) (auto simp: binds_def split: if_splits)

lemma heap_correspond_alias_record:
  assumes "mode_has_mutability' md" and "heap_correspond md g e h" and "binds w x e"
  obtains R C where
    "ctx_binds w (typ_and (typ_bnd R) (mut_marker C)) g"
    "ctx_binds x (typ_and (typ_bnd R) (mut_marker typ_bot)) g"
proof -
  have corr: "renv_corr md g e" and ok: "ctx_ok g"
    using assms(2) by (simp_all add: heap_correspond_def)
  from renv_corr_binding[OF corr assms(3)] obtain tw tx middle tail where
    ref: "ctx_binds_k_after w v_ref tw g middle" and
    loc: "ctx_binds_k_after x v_loc tx middle tail" and precise: "typ_corr md tw tx" by blast
  have mode: "mode_refcap_corr' md = mode_refcap_corr_ref_mutability"
    and no_fun: "\<not> mode_has_fun' md"
    using assms(1) by (cases md, simp_all add: mode_has_mutability'_def
        mode_refcap_corr'_def mode_has_fun'_def)+
  from precise obtain R C where
    "tw = typ_and (typ_bnd R) (mut_marker C)"
    "tx = typ_and (typ_bnd R) (mut_marker typ_bot)"
    using mode no_fun by (cases rule: typ_corr.cases) auto
  then show thesis
    using that ctx_binds_after_lookup[OF ref]
      ctx_after_lift_lookup[OF ref ok ctx_binds_after_lookup[OF loc]]
    by blast
qed

definition ctx_extends where
  "ctx_extends g g' \<longleftrightarrow>
    (\<forall>x T. ctx_binds x T g \<longrightarrow> ctx_binds x T g') \<and>
    (\<forall>x. ctx_vis g x \<longrightarrow> ctx_vis g' x)"

definition renv_extends where
  "renv_extends e e' \<longleftrightarrow> (\<forall>x y. binds x y e \<longrightarrow> binds x y e')"

inductive_cases ctx_binds_push_cases: "ctx_binds x U (ctx_push g y k T)"
inductive_cases ctx_binds_hide_cases: "ctx_binds x U (ctx_hide g)"

lemma ctx_extends_refl: "ctx_extends g g"
  by (simp add: ctx_extends_def)

lemma renv_extends_refl: "renv_extends e e"
  by (simp add: renv_extends_def)

lemma ctx_extends_push:
  "ctx_extends g g' \<Longrightarrow> ctx_extends (ctx_push g x k T) (ctx_push g' x k T)"
  unfolding ctx_extends_def
  by (auto elim!: ctx_binds_push_cases ctx_vis_push_cases intro: ctx_binds.intros ctx_vis.intros)

lemma ctx_extends_hide:
  "ctx_extends g g' \<Longrightarrow> ctx_extends (ctx_hide g) (ctx_hide g')"
  unfolding ctx_extends_def
  by (auto elim!: ctx_binds_hide_cases ctx_vis_hide_cases intro: ctx_binds.intros)

lemma ctx_vis_dom:
  "ctx_vis g w \<Longrightarrow> w |\<in>| ctx_dom g"
  by (induction rule: ctx_vis.induct) auto

lemma ctx_extends_fresh:
  "x |\<notin>| ctx_dom g \<Longrightarrow> ctx_extends g (ctx_push g x k T)"
  unfolding ctx_extends_def
  by (auto dest: ctx_binds_dom ctx_vis_dom intro: ctx_binds.intros(2) ctx_vis.intros(2))

lemma ctx_extends_binds:
  "ctx_extends g g' \<Longrightarrow> ctx_binds x T g \<Longrightarrow> ctx_binds x T g'"
  unfolding ctx_extends_def by blast

lemma ctx_extends_vis:
  "ctx_extends g g' \<Longrightarrow> ctx_vis g x \<Longrightarrow> ctx_vis g' x"
  unfolding ctx_extends_def by blast

lemma tyq_var_extend:
  assumes "tyq_var e x y" and "renv_extends e e'"
  shows "tyq_var e' x y"
  using assms(1) assms(2) by (induction rule: tyq_var.induct)
    (auto simp: renv_extends_def intro: tyq_var.intros)

lemma tyq_typ_extend:
  assumes "tyq_typ e T U" and "renv_extends e e'"
  shows "tyq_typ e' T U"
  using assms
  apply (induction rule: tyq_typ.induct)
  apply (auto intro: tyq_typ.intros)
  by (meson tyq_typ_sel_normal tyq_var_extend)

lemma extend_type_typing:
  "(ty_var md g go e x T \<longrightarrow> (\<forall>g' e'. ctx_extends g g' \<longrightarrow>
    renv_extends e e' \<longrightarrow> ty_var md g' go e' x T)) \<and>
   (subtyp m h ho r A B \<longrightarrow> (\<forall>h' r'. ctx_extends h h' \<longrightarrow>
    renv_extends r r' \<longrightarrow> subtyp m h' ho r' A B)) \<and>
   (ty_incap n j jo s S U \<longrightarrow> (\<forall>j' s'. ctx_extends j j' \<longrightarrow>
    renv_extends s s' \<longrightarrow> ty_incap n j' jo s' S U))"
  apply (rule ty_var_subtyp_ty_incap.induct)
  apply (auto intro: ty_var_subtyp_ty_incap.intros
      ctx_extends_binds ctx_extends_push tyq_typ_extend)
  apply (meson ty_var_sub)
  apply (meson subtyp_trans)
  subgoal premises p for md g e S2 S1 L T1 T2 g' e'
    by (rule subtyp_fun[where vL=L]) (use p ctx_extends_push[OF p(5)] in meson)+
  subgoal premises p for md g e Z2 Z1 L C2 C1 R1 R2 m g' e'
    by (rule subtyp_met[simplified One_nat_def, where vL=L])
       (use p ctx_extends_push[OF p(5)] ctx_extends_push[OF ctx_extends_push[OF p(5)]] in meson)+
  subgoal premises p for md g e Z2 Z1 L C2 C1 R1 R2 m g' e'
    by (rule subtyp_met[simplified One_nat_def, where vL=L])
       (use p ctx_extends_push[OF p(5)] ctx_extends_push[OF ctx_extends_push[OF p(5)]] in meson)+
  subgoal premises p for md g e Z2 Z1 L C2 C1 R1 R2 m g' e'
    by (rule subtyp_met[simplified One_nat_def, where vL=L])
       (use p ctx_extends_push[OF p(5)] ctx_extends_push[OF ctx_extends_push[OF p(5)]] in meson)+
  by (meson ty_incap_sel)

lemmas ty_var_extend = extend_type_typing[THEN conjunct1, rule_format]
lemmas subtyp_extend = extend_type_typing[THEN conjunct2, THEN conjunct1, rule_format]
lemmas ty_incap_extend = extend_type_typing[THEN conjunct2, THEN conjunct2, rule_format]

lemma ctx_obj_extend:
  "ctx_extends g g' \<Longrightarrow> ctx_extends (ctx_obj g go) (ctx_obj g' go)"
  by (cases go) (auto intro: ctx_extends_push)

lemma ctx_obj_met_extend:
  "ctx_extends g g' \<Longrightarrow>
    ctx_extends (ctx_obj_met md g go x S y T) (ctx_obj_met md g' go x S y T)"
  by (cases go) (auto simp: ctx_obj_met_def split: if_splits
      intro: ctx_extends_hide ctx_extends_push)

lemma ty_capbnd_extend:
  assumes "ty_capbnd md c g go e T S" "ctx_extends g g'" "renv_extends e e'"
  shows "ty_capbnd md c g' go e' T S"
  using assms
  apply (induction rule: ty_capbnd.induct)
  apply (auto intro: ty_capbnd.intros)
  by (meson ty_capbnd_sel ty_var_extend)

lemma viewpoint_adapt_extend:
  assumes "viewpoint_adapt md x g go e T S" "ctx_extends g g'" "renv_extends e e'"
  shows "viewpoint_adapt md x g' go e' T S"
  using assms
  unfolding viewpoint_adapt_def
  apply (cases "mode_viewpoint_adaptation' md")
  apply simp
  apply simp
  by (erule viewpoint_adapt_cap.cases)
     (auto intro: viewpoint_adapt_cap_strip_combine ty_incap_extend ty_capbnd_extend)

lemma extend_term_typing:
  "(ty_trm md g go e t T \<longrightarrow> (\<forall>g' e'. ctx_extends g g' \<longrightarrow>
    renv_extends e e' \<longrightarrow> ty_trm md g' go e' t T)) \<and>
   (ty_lit m h ho r a A \<longrightarrow> (\<forall>h' r'. ctx_extends h h' \<longrightarrow>
    renv_extends r r' \<longrightarrow> ty_lit m h' ho r' a A)) \<and>
   (ty_def n j jo s d D \<longrightarrow> (\<forall>j' s'. ctx_extends j j' \<longrightarrow>
    renv_extends s s' \<longrightarrow> ty_def n j' jo s' d D)) \<and>
   (ty_defs p k ko q ds B \<longrightarrow> (\<forall>k' q'. ctx_extends k k' \<longrightarrow>
    renv_extends q q' \<longrightarrow> ty_defs p k' ko q' ds B))"
  apply (rule ty_trm_ty_lit_ty_def_ty_defs.induct)
  apply (auto intro: ty_trm_call[unfolded One_nat_def] ty_trm_ty_lit_ty_def_ty_defs.intros
      ty_var_extend subtyp_extend
      tyq_typ_extend viewpoint_adapt_extend ctx_extends_vis ctx_extends_push
      ctx_obj_extend ctx_obj_met_extend)
  subgoal premises p for md g e t T L b U g' e'
    by (rule ty_trm_let[where vL=L and vT=T])
       (use p ctx_extends_push[OF p(4)] in meson)+
  subgoal premises p for md g e l T L b U g' e'
    by (rule ty_trm_lit[where vL=L and vT=T])
       (use p ctx_extends_push[OF p(4)] in meson)+
  subgoal premises p for md L g T e t U g' e'
    by (rule ty_lit_fun[where vL=L])
       (use p ctx_extends_push[OF p(3)] in meson)+
  subgoal premises p for L md g go S T e t U m g' e'
    by (rule ty_def_met[unfolded One_nat_def, where vL=L])
       (use p ctx_obj_met_extend[OF p(2)] in meson)+
  done

lemmas ty_trm_extend = extend_term_typing[THEN conjunct1, rule_format]

lemma ty_stack_extend:
  assumes "ty_stack md g e S fs T" "ctx_extends g g'" "renv_extends e e'"
  shows "ty_stack md g' e' S fs T"
  using assms
proof (induction rule: ty_stack.induct)
  case 1
  then show ?case by (meson subtyp_extend ty_stack.intros(1))
next
  case (2 md g e S fs T L A b)
  show ?case
    by (rule ty_stack.intros(2)[where l=L and t=S])
       (use 2 ctx_extends_push[OF "2.prems"(1)] in \<open>meson ty_trm_extend\<close>)+
qed

lemma let_typing_cases:
  assumes "ty_trm md g objctx_empty e (trm_let t b) T"
  shows "\<exists>S U L. ty_trm md g objctx_empty e t S \<and>
     (\<forall>x. x |\<notin>| L \<longrightarrow> ty_trm md (ctx_push g x v_let S) objctx_empty e
       (open_rec_trm 0 x b) U) \<and> subtyp md g objctx_empty e U T"
  using assms
  apply (induction "trm_let t b" T rule: ty_trm_ty_lit_ty_def_ty_defs.inducts(1))
  apply (auto intro: subtyp_refl)
  by (meson subtyp_trans)+

inductive_cases tfree_stack_cons_cases: "tfree_stack w (stack_cons (frame_let b) fs)"

lemma ty_config_push_let:
  assumes "ty_config md g (config_mk (trm_let t b) fs h e lv) T"
  shows "ty_config md g (config_mk t (stack_cons (frame_let b) fs) h e
    (fv_config (config_mk (trm_let t b) fs h e lv))) T"
proof -
  let ?old = "config_mk (trm_let t b) fs h e lv"
  let ?new = "config_mk t (stack_cons (frame_let b) fs) h e (fv_config ?old)"
  from assms obtain U where inv: "inert md g" "heap_correspond md g e h"
    and stack: "ty_stack md g e U fs T"
    and vars: "all_tfree_k tfree_stack g fs v_ref" "all_tfree_k tfree_trm g (trm_let t b) v_ref"
    and typing: "ty_trm md g objctx_empty e (trm_let t b) U"
    and dom: "ctx_dom g |\<subseteq>| fv_config ?old"
    and tys: "ctx_collect_values fv_typ g |\<subseteq>| fv_config ?old"
    and ret: "fv_typ T |\<subseteq>| fv_config ?old"
    and live: "\<exists>x. x |\<in>| lv" and seal: "\<forall>x. ctx_seal_rec 0 x g = g"
    and closed: "config_closed ?old" "rd_closed open_rec_typ T"
    by (cases rule: ty_config.cases) auto
  from let_typing_cases[OF typing] obtain S B L where first: "ty_trm md g objctx_empty e t S"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow> ty_trm md (ctx_push g x v_let S) objctx_empty e
      (open_rec_trm 0 x b) B"
    and result: "subtyp md g objctx_empty e B U"
    by blast
  have "\<forall>x. x |\<notin>| L |\<union>| ctx_dom g \<longrightarrow>
    ty_trm md (ctx_push g x v_let S) objctx_empty e (open_rec_trm 0 x b) U"
  proof (intro allI impI)
    fix x
    assume "x |\<notin>| L |\<union>| ctx_dom g"
    then have fresh: "x |\<notin>| L" "x |\<notin>| ctx_dom g" by auto
    from fresh(1) body have "ty_trm md (ctx_push g x v_let S) objctx_empty e (open_rec_trm 0 x b) B"
      by blast
    moreover have "subtyp md (ctx_push g x v_let S) objctx_empty e B U"
      by (rule subtyp_extend[OF result ctx_extends_fresh[OF fresh(2)] renv_extends_refl])
    ultimately show "ty_trm md (ctx_push g x v_let S) objctx_empty e (open_rec_trm 0 x b) U"
      by (rule ty_trm_sub)
  qed
  from stack this have stack': "ty_stack md g e S (stack_cons (frame_let b) fs) T"
    by (rule ty_stack.intros(2))
  have vars': "all_tfree_k tfree_stack g (stack_cons (frame_let b) fs) v_ref"
    "all_tfree_k tfree_trm g t v_ref"
    using vars by (auto simp: all_tfree_k_def elim!: tfree_stack_cons_cases
        intro: tfree_trm_let_l tfree_trm_let_r)
  from closed(1) have lc: "rd_closed open_rec_trm (trm_let t b)"
    "rd_closed stack_open fs" "heap_closed h" by (auto simp: config_closed.simps)
  then have closed': "config_closed ?new"
    by (intro config_closed.intros) (auto simp: rd_closed_def)
  have fv: "fv_config ?old |\<subseteq>| fv_config ?new" by auto
  have live': "\<exists>x. x |\<in>| fv_config ?old" using live by auto
  show ?thesis
    by (rule ty_config.intros[OF inv stack' vars'(1) first vars'(2) refl
      order_trans[OF dom fv] order_trans[OF tys fv] order_trans[OF ret fv]
      live' seal closed' closed(2)])
qed

lemma open_avar_commute:
  "i \<noteq> j \<Longrightarrow>
    open_rec_avar i x (open_rec_avar j y a) = open_rec_avar j y (open_rec_avar i x a)"
  by (cases a) auto

lemma open_type_commute_aux:
  "(\<forall>i j x y. i \<noteq> j \<longrightarrow>
    open_rec_typ i x (open_rec_typ j y T) = open_rec_typ j y (open_rec_typ i x T)) \<and>
   (\<forall>i j x y. i \<noteq> j \<longrightarrow>
    open_rec_dec i x (open_rec_dec j y D) = open_rec_dec j y (open_rec_dec i x D))"
  by (rule typ_dec.induct) (auto simp: open_avar_commute)

lemmas open_type_commute = open_type_commute_aux[THEN conjunct1, rule_format]

lemma size_open_type_aux:
  "(\<forall>i x. size (open_rec_typ i x T) = size T) \<and>
   (\<forall>i x. size (open_rec_dec i x D) = size D)"
  by (rule typ_dec.induct) auto

lemmas size_open_type [simp] = size_open_type_aux[THEN conjunct1, rule_format]

lemma open_avar_preserves_other_index:
  "avar_b i \<noteq> a \<Longrightarrow> avar_b i \<noteq> open_rec_avar j x a"
  by (cases a) auto

lemma open_avar_unchanged:
  "avar_b i \<noteq> a \<Longrightarrow> open_rec_avar i x a = a"
  by (cases a) auto

lemma tyq_open_normal_selector:
  assumes "avar_b i \<noteq> b" and "tyq_var e x y"
  shows "tyq_typ e (typ_sel (open_rec_avar i x a) (typ_label_normal l) (open_rec_avar i x b))
    (typ_sel (open_rec_avar i y a) (typ_label_normal l) (open_rec_avar i y b))"
  using assms by (cases a) (auto simp: open_avar_unchanged
      split: if_splits intro: tyq_typ_sel tyq_typ_sel_normal)

lemma typ_indep_open:
  assumes "typ_indep (avar_b i) T"
  shows "typ_indep (avar_b i) (open_rec_typ j x T)"
  using assms
  apply (induction "avar_b i" T arbitrary: i j rule: typ_indep.induct)
  apply (auto elim!: typ_nulary.cases intro: typ_indep.intros)
  by (meson typ_indep_nulary typ_nulary.intros typ_indep_sel typ_indep_sel_normal
      open_avar_preserves_other_index)+

lemma tyq_open_indep:
  assumes "typ_indep (avar_b i) T" and "tyq_var e x y"
  shows "tyq_typ e (open_rec_typ i x T) (open_rec_typ i y T)"
  using assms(1)
proof (induction T arbitrary: i rule: measure_induct_rule[where f=size])
  case (less T)
  have under_one: "tyq_typ e (open_rec_typ 0 v (open_rec_typ k x R))
    (open_rec_typ 0 v (open_rec_typ k y R))"
    if small: "size R < size T" and k: "k \<noteq> 0" and ind: "typ_indep (avar_b k) R" for R k v
  proof -
    have "size (open_rec_typ 0 v R) < size T" using small by simp
    from less.IH[OF this typ_indep_open[OF ind, of 0 v]] show ?thesis
      using open_type_commute[OF k, of x v R] open_type_commute[OF k, of y v R] by simp
  qed
  have under_two: "tyq_typ e (open_rec_typ 0 v (open_rec_typ 1 w (open_rec_typ k x R)))
    (open_rec_typ 0 v (open_rec_typ 1 w (open_rec_typ k y R)))"
    if small: "size R < size T" and k: "k \<noteq> 0" "k \<noteq> 1"
      and ind: "typ_indep (avar_b k) R" for R k v w
  proof -
    have "size (open_rec_typ 1 w R) < size T" using small by simp
    from under_one[OF this k(1) typ_indep_open[OF ind, of 1 w], of v] show ?thesis
      using open_type_commute[OF k(2), of x w R] open_type_commute[OF k(2), of y w R] by simp
  qed
  from less.prems show ?case
  proof (cases "avar_b i" T rule: typ_indep.cases)
    case typ_indep_nulary
    then show ?thesis
      apply (auto elim!: typ_nulary.cases)
      by (meson tyq_typ_nulary typ_nulary.intros)+
  next
    case typ_indep_and
    then obtain A B where shape: "T = typ_and A B"
      and ind: "typ_indep (avar_b i) A" "typ_indep (avar_b i) B" by blast
    have small: "size A < size T" "size B < size T" by (simp_all add: shape)
    show ?thesis unfolding shape open_rec_typ.simps
      by (rule tyq_typ_andor[OF typ_andor.intros(1) less.IH[OF small(1) ind(1)]
          less.IH[OF small(2) ind(2)]])
  next
    case typ_indep_or
    then obtain A B where shape: "T = typ_or A B"
      and ind: "typ_indep (avar_b i) A" "typ_indep (avar_b i) B" by blast
    have small: "size A < size T" "size B < size T" by (simp_all add: shape)
    show ?thesis unfolding shape open_rec_typ.simps
      by (rule tyq_typ_andor[OF typ_andor.intros(2) less.IH[OF small(1) ind(1)]
          less.IH[OF small(2) ind(2)]])
  next
    case typ_indep_fld
    then obtain l A B where shape: "T = typ_rcd (dec_fld l A B)"
      and ind: "typ_indep (avar_b i) A" "typ_indep (avar_b i) B" by blast
    have small: "size A < size T" "size B < size T" by (simp_all add: shape)
    show ?thesis unfolding shape open_rec_typ.simps open_rec_dec.simps
      by (rule tyq_typ_fld[OF less.IH[OF small(1) ind(1)] less.IH[OF small(2) ind(2)]])
  next
    case typ_indep_typ_b
    then obtain l A B where shape: "T = typ_rcd (dec_typ l A B)"
      and ind: "typ_indep (avar_b (Suc i)) A" "typ_indep (avar_b (Suc i)) B" by blast
    have small: "size A < size T" "size B < size T" by (simp_all add: shape)
    show ?thesis unfolding shape open_rec_typ.simps open_rec_dec.simps
      by (intro tyq_typ_typ allI under_one[OF small(1) _ ind(1)]
          under_one[OF small(2) _ ind(2)]) simp_all
  next
    case typ_indep_fun_b
    then obtain A B where shape: "T = typ_fun A B"
      and ind: "typ_indep (avar_b i) A" "typ_indep (avar_b (Suc i)) B" by blast
    have small: "size A < size T" "size B < size T" by (simp_all add: shape)
    show ?thesis unfolding shape open_rec_typ.simps
      by (intro tyq_typ_fun allI less.IH[OF small(1) ind(1)] under_one[OF small(2) _ ind(2)]) simp_all
  next
    case typ_indep_sel
    then show ?thesis by (auto simp: open_avar_unchanged intro: tyq_typ_sel)
  next
    case typ_indep_sel_normal
    then show ?thesis by (auto intro: tyq_open_normal_selector[OF _ assms(2)])
  next
    case typ_indep_bnd_b
    then obtain A where shape: "T = typ_bnd A" and ind: "typ_indep (avar_b (Suc i)) A" by blast
    have small: "size A < size T" by (simp add: shape)
    show ?thesis unfolding shape open_rec_typ.simps
      by (intro tyq_typ_bnd allI under_one[OF small _ ind]) simp_all
  next
    case typ_indep_met_b
    then obtain l A B C where shape: "T = typ_rcd (dec_met l A B C)"
      and ind: "typ_indep (avar_b (Suc i)) A" "typ_indep (avar_b i) B"
        "typ_indep (avar_b (Suc (Suc i))) C" by blast
    have small: "size A < size T" "size B < size T" "size C < size T"
      by (simp_all add: shape)
    show ?thesis unfolding shape open_rec_typ.simps open_rec_dec.simps
      by (intro tyq_typ_met allI under_one[OF small(1) _ ind(1)]
          less.IH[OF small(2) ind(2)] under_two[OF small(3) _ _ ind(3)]) simp_all
  qed
qed

lemma tyq_and_cases:
  assumes "tyq_typ e (typ_and A B) T"
  obtains A' B' where "T = typ_and A' B'" "tyq_typ e A A'" "tyq_typ e B B'"
  using assms by (cases rule: tyq_typ.cases) (auto elim!: typ_nulary.cases typ_andor.cases)

lemma tyq_or_cases:
  assumes "tyq_typ e (typ_or A B) T"
  obtains A' B' where "T = typ_or A' B'" "tyq_typ e A A'" "tyq_typ e B B'"
  using assms by (cases rule: tyq_typ.cases) (auto elim!: typ_nulary.cases typ_andor.cases)

lemma incap_selector_output:
  assumes "ty_incap md g go e T S" and "S = typ_sel a l b"
  shows "mode_incap' md = mode_incap_nocap \<and> subtyp md g go e typ_nocap S"
proof -
  have "(ty_var md g go e w X \<longrightarrow> True) \<and> (subtyp md g go e A B \<longrightarrow> True) \<and>
    (ty_incap md g go e T S \<longrightarrow> S = typ_sel a l b \<longrightarrow>
      mode_incap' md = mode_incap_nocap \<and> subtyp md g go e typ_nocap S)"
    for w X A B
    by (rule ty_var_subtyp_ty_incap.induct) auto
  with assms show ?thesis by blast
qed

lemmas incap_identity_rules = ty_incap_top ty_incap_typ ty_incap_met ty_incap_fld
  ty_incap_rec ty_incap_and ty_incap_or ty_incap_fun ty_incap_nocap

lemma tyq_incap_atom:
  assumes q: "tyq_typ e T U"
    and atom: "T = typ_top \<or> (\<exists>R. T = typ_bnd R) \<or>
      (\<exists>a S R. T = typ_rcd (dec_fld a S R)) \<or>
      (\<exists>A S R. T = typ_rcd (dec_typ (typ_label_normal A) S R)) \<or>
      (\<exists>m C Z R. T = typ_rcd (dec_met m C Z R)) \<or>
      (mode_has_fun' md \<and> (\<exists>S R. T = typ_fun S R))"
  shows "ty_incap md g objctx_empty e U U"
  using q atom by (cases rule: tyq_typ.cases)
    (auto elim!: typ_nulary.cases typ_andor.cases intro!: ty_incap_top ty_incap_rec
        ty_incap_fld ty_incap_typ ty_incap_met ty_incap_fun)

lemma incap_nocap_transport:
  assumes "mode_incap' md = mode_incap_nocap" "subtyp md g objctx_empty e typ_nocap T"
    "tyq_typ e T U"
  shows "ty_incap md g objctx_empty e U U"
  by (rule ty_incap_nocap[OF assms(1) subtyp_trans[OF assms(2) subtyp_tyq[OF assms(3)]]])

lemma incap_identical_congruent:
  assumes "ty_incap md g go e T T" and "tyq_typ e T U"
  shows "ty_incap md g go e U U"
proof -
  have "(ty_var md g go e w X \<longrightarrow> True) \<and> (subtyp md g go e A B \<longrightarrow> True) \<and>
    (ty_incap md g go e T S \<longrightarrow> T = S \<longrightarrow>
      (\<forall>U. tyq_typ e S U \<longrightarrow> ty_incap md g go e U U))"
    for w X A B S
    apply (rule ty_var_subtyp_ty_incap.induct)
    apply (auto intro: incap_identity_rules elim!: tyq_and_cases tyq_or_cases)
    apply (meson tyq_incap_atom)+
    by (meson incap_selector_output incap_nocap_transport tyq_incap_atom)+
  with assms show ?thesis by blast
qed

lemma ty_var_open_retarget:
  assumes "tyq_var e x y" "typ_indep (avar_b 0) R"
    "ty_var md g objctx_empty e y (open_rec_typ 0 x R)"
  shows "ty_var md g objctx_empty e y (open_rec_typ 0 y R)"
  by (rule ty_var_sub[OF assms(3) subtyp_tyq[OF tyq_open_indep[OF assms(2,1)]]])

lemma ty_rec_intro_retarget:
  assumes "tyq_var e x y" "typ_indep (avar_b 0) R"
    "ty_var md g objctx_empty e y (open_rec_typ 0 x R)"
    "mode_has_incap' md \<longrightarrow>
     ty_incap md g objctx_empty e (open_rec_typ 0 x R) (open_rec_typ 0 x R)"
  shows "ty_var md g objctx_empty e y (typ_bnd R)"
proof (rule ty_rec_intro[OF ty_var_open_retarget[OF assms(1-3)] assms(2)])
  show "mode_has_incap' md = True \<longrightarrow>
    ty_incap md g objctx_empty e (open_rec_typ 0 y R) (open_rec_typ 0 y R)"
  proof
    assume "mode_has_incap' md = True"
    with assms(4) have "ty_incap md g objctx_empty e (open_rec_typ 0 x R) (open_rec_typ 0 x R)"
      by simp
    then show "ty_incap md g objctx_empty e (open_rec_typ 0 y R) (open_rec_typ 0 y R)"
      by (rule incap_identical_congruent[OF _ tyq_open_indep[OF assms(2,1)]])
  qed
qed

lemma ty_rec_elim_retarget:
  assumes "tyq_var e x y" "typ_indep (avar_b 0) R"
    "ty_var md g objctx_empty e y (typ_bnd R)"
  shows "ty_var md g objctx_empty e y (open_rec_typ 0 x R)"
proof -
  have convert: "subtyp md g objctx_empty e (open_rec_typ 0 y R) (open_rec_typ 0 x R)"
    by (rule subtyp_tyq[OF tyq_open_indep[OF assms(2) tyq_var_sym[OF assms(1)]]])
  show ?thesis by (rule ty_var_sub[OF ty_rec_elim[OF assms(3,2)] convert])
qed

lemma ty_var_retarget:
  assumes "ty_var md g go e x T" "tyq_var e x y"
    "\<And>A. ctx_binds x A g \<Longrightarrow> ty_var md g go e y A"
  shows "ty_var md g go e y T"
proof -
  have "(ty_var md g go e x T \<longrightarrow>
    (\<forall>y. tyq_var e x y \<longrightarrow> (\<forall>A. ctx_binds x A g \<longrightarrow> ty_var md g go e y A)
      \<longrightarrow> ty_var md g go e y T)) \<and>
    (subtyp md g go e S U \<longrightarrow> True) \<and> (ty_incap md g go e P Q \<longrightarrow> True)"
    for S U P Q
    apply (rule ty_var_subtyp_ty_incap.induct)
    apply (auto intro: ty_var_and ty_var_mut_top)
    apply (meson ty_rec_intro_retarget)+
    apply (meson ty_rec_elim_retarget)+
    by (meson ty_var_sub)+
  with assms show ?thesis by blast
qed

fun lookup_ctx_type where
  "lookup_ctx_type x ctx_empty = None"
| "lookup_ctx_type x (ctx_push g y k T) = (if x = y then Some T else lookup_ctx_type x g)"
| "lookup_ctx_type x (ctx_stop g) = None"
| "lookup_ctx_type x (ctx_hide g) = lookup_ctx_type x g"

lemma ctx_binds_lookup_type:
  "ctx_binds x T g \<Longrightarrow> lookup_ctx_type x g = Some T"
  by (induction rule: ctx_binds.induct) auto

lemma ctx_binds_unique:
  assumes "ctx_binds x T g" "ctx_binds x U g"
  shows "T = U"
  using ctx_binds_lookup_type[OF assms(1)] ctx_binds_lookup_type[OF assms(2)] by simp

lemma heap_alias_ty_var:
  assumes "mode_has_mutability' md" "heap_correspond md g e h"
    and binds: "binds w x e" and typed: "ty_var md g objctx_empty e w T"
  shows "ty_var md g objctx_empty e x T"
proof (rule ty_var_retarget[OF typed tyq_var_binds[OF binds]])
  fix A
  assume "ctx_binds w A g"
  from heap_correspond_alias_record[OF assms(1,2) binds] obtain R C where
    ref: "ctx_binds w (typ_and (typ_bnd R) (mut_marker C)) g" and
    loc: "ctx_binds x (typ_and (typ_bnd R) (mut_marker typ_bot)) g" .
  have bound: "subtyp md g objctx_empty e (mut_marker typ_bot) (mut_marker C)"
    by (rule subtyp_mut_marker) (simp add: subtyp_bot)
  have "subtyp md g objctx_empty e (typ_and (typ_bnd R) (mut_marker typ_bot))
    (typ_and (typ_bnd R) (mut_marker C))"
    by (rule subtyp_and2[OF subtyp_and11 subtyp_trans[OF subtyp_and12 bound]])
  from ty_var_sub[OF ty_var_var[OF loc] this] ctx_binds_unique[OF ref \<open>ctx_binds w A g\<close>]
  show "ty_var md g objctx_empty e x A" by simp
qed

lemma variable_term_ty_var:
  assumes "ty_trm md g objctx_empty e (trm_var (avar_f x)) T"
  shows "ty_var md g objctx_empty e x T"
  using assms
  by (induction "trm_var (avar_f x)" T rule: ty_trm_ty_lit_ty_def_ty_defs.inducts(1))
     (auto intro: ty_var_sub)

inductive_cases ctx_weakens_shape: "ctx_weakens (ctx_push g x k T)" "ctx_weakens (ctx_hide g)"

lemma ctx_binds_visible:
  assumes "ctx_binds w T g" "ctx_weakens g"
  shows "ctx_vis g w"
  using assms by (induction rule: ctx_binds.induct)
    (auto elim!: ctx_weakens_shape intro: ctx_vis.intros)

lemma heap_alias_ty_trm:
  assumes mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and renv_binding: "binds w x e" and typed: "ty_trm md g objctx_empty e (trm_var (avar_f w)) T"
  shows "ty_trm md g objctx_empty e (trm_var (avar_f x)) T"
proof -
  from heap_correspond_alias_record[OF mode heap renv_binding]
  obtain R C where loc: "ctx_binds x (typ_and (typ_bnd R) (mut_marker typ_bot)) g" by blast
  from heap have "ctx_weakens g" by (simp add: heap_correspond_def)
  then have "ctx_vis g x" using ctx_binds_visible[OF loc] by blast
  moreover have "ty_var md g objctx_empty e x T"
    by (rule heap_alias_ty_var[OF mode heap renv_binding variable_term_ty_var[OF typed]])
  ultimately show ?thesis by (auto intro: ty_trm_var)
qed

fun record_lookup where
  "record_lookup a (typ_rcd D) = (if dec_label D = a then Some D else None)"
| "record_lookup a (typ_and T U) =
    (case record_lookup a U of None \<Rightarrow> record_lookup a T | Some D \<Rightarrow> Some D)"
| "record_lookup _ _ = None"

lemma dec_label_open [simp]: "dec_label (open_rec_dec i x D) = dec_label D"
  by (cases D) simp_all

lemma record_lookup_open:
  "record_lookup a (open_rec_typ i x T) = map_option (open_rec_dec i x) (record_lookup a T)"
  by (induction T) (auto split: option.splits)

lemma typed_def_label:
  "ty_def md g go e d D \<Longrightarrow> dec_label D = def_label d"
  by (cases rule: ty_def.cases) auto

lemma typed_defs_lookup:
  assumes "ty_defs md g go e ds T"
  shows "(case get_def a ds of None \<Rightarrow> record_lookup a T = None
    | Some d \<Rightarrow> (\<exists>D. record_lookup a T = Some D \<and> ty_def md g go e d D))"
proof -
  have "(ty_trm m f fo r t S \<longrightarrow> True) \<and>
    (ty_lit n h ho s l V \<longrightarrow> True) \<and>
    (ty_def k j jo q d D \<longrightarrow> True) \<and>
    (ty_defs md g go e ds T \<longrightarrow> (\<forall>a.
      case get_def a ds of None \<Rightarrow> record_lookup a T = None
        | Some d \<Rightarrow> (\<exists>D. record_lookup a T = Some D \<and> ty_def md g go e d D)))"
    for m f fo r t S n h ho s l V k j jo q d D
    apply (rule ty_trm_ty_lit_ty_def_ty_defs.induct)
    apply (auto simp: typed_def_label split: option.splits)
    subgoal premises p for md g go e ds T d D a
      using p(1)[THEN spec, of a] p(5) by simp
    done
  with assms show ?thesis by blast
qed

lemma typed_defs_field_lookup:
  assumes "ty_defs md g go e ds R" "defs_has ds (def_fld a (avar_f z))"
  obtains T where "record_lookup (label_fld a) R = Some (dec_fld a T T)"
    "ty_var md (ctx_obj g go) objctx_empty e z T"
proof -
  obtain D where entry: "record_lookup (label_fld a) R = Some D"
    and typed: "ty_def md g go e (def_fld a (avar_f z)) D"
    using typed_defs_lookup[OF assms(1), of "label_fld a"] assms(2)
    by (auto simp: defs_has_def)
  from typed entry show thesis by (cases rule: ty_def.cases) (auto intro: that)
qed

lemma heap_correspond_location_field:
  assumes mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and obj: "binds x (item_obj ds) h" and fld: "defs_has ds (def_fld a (avar_f z))"
  obtains R C T where "ctx_binds x (typ_and (typ_bnd R) C) g"
    "record_lookup (label_fld a) (open_rec_typ 0 x R) = Some (dec_fld a T T)"
    "ty_var md g objctx_empty e z T"
proof -
  have no_fun: "\<not> mode_has_fun' md"
    using mode by (cases md) (simp_all add: mode_has_mutability'_def mode_has_fun'_def)
  from heap binds_in_dom_env[OF obj] have "ty_item_s md g e h x"
    unfolding heap_correspond_def by blast
  then obtain R C where bound: "ctx_binds x (typ_and (typ_bnd R) C) g"
    and fields: "ty_defs md g (objctx_heap x R) e ds (open_rec_typ 0 x R)"
    using no_fun obj by (cases rule: ty_item_s.cases) (auto simp: binds_def)
  from typed_defs_field_lookup[OF fields fld] obtain T where
    "record_lookup (label_fld a) (open_rec_typ 0 x R) = Some (dec_fld a T T)"
    "ty_var md (ctx_obj g (objctx_heap x R)) objctx_empty e z T" .
  with bound show thesis by (auto intro: that)
qed

inductive type_observation for
  atom :: "var \<Rightarrow> bool \<Rightarrow> dec \<Rightarrow> bool" and
  no_cap :: "var \<Rightarrow> bool \<Rightarrow> bool" and
  projection :: "avar \<Rightarrow> typ_label \<Rightarrow> avar \<Rightarrow> typ option"
where
  obs_top: "type_observation atom no_cap projection x k typ_top"
| obs_record: "atom x k D \<Longrightarrow> type_observation atom no_cap projection x k (typ_rcd D)"
| obs_and: "type_observation atom no_cap projection x k T \<Longrightarrow>
    type_observation atom no_cap projection x k U \<Longrightarrow>
    type_observation atom no_cap projection x k (typ_and T U)"
| obs_or_left: "type_observation atom no_cap projection x k T \<Longrightarrow>
    type_observation atom no_cap projection x k (typ_or T U)"
| obs_or_right: "type_observation atom no_cap projection x k U \<Longrightarrow>
    type_observation atom no_cap projection x k (typ_or T U)"
| obs_sel: "projection a l b = Some T \<Longrightarrow> type_observation atom no_cap projection x k T \<Longrightarrow>
    type_observation atom no_cap projection x k (typ_sel a l b)"
| obs_bnd_record: "type_observation atom no_cap projection x False (open_rec_typ 0 x T) \<Longrightarrow>
    type_observation atom no_cap projection x True (open_rec_typ 0 x T) \<Longrightarrow>
    type_observation atom no_cap projection x False (typ_bnd T)"
| obs_bnd_cap: "type_observation atom no_cap projection x True (typ_bnd T)"
| obs_nocap: "no_cap x k \<Longrightarrow> type_observation atom no_cap projection x k typ_nocap"

inductive_cases observation_cases:
  "type_observation A N P x k (typ_rcd D)"
  "type_observation A N P x k (typ_and T U)"
  "type_observation A N P x k (typ_or T U)"
  "type_observation A N P x k (typ_sel a l b)"
  "type_observation A N P x False (typ_bnd T)"
  "type_observation A N P x k typ_nocap"
  "type_observation A N P x k typ_bot"
  "type_observation A N P x k (typ_fun T U)"

lemma observation_constructors:
  "type_observation A N P x k (typ_rcd D) \<longleftrightarrow> A x k D"
  "type_observation A N P x k (typ_and T U) \<longleftrightarrow>
    type_observation A N P x k T \<and> type_observation A N P x k U"
  "type_observation A N P x k (typ_or T U) \<longleftrightarrow>
    type_observation A N P x k T \<or> type_observation A N P x k U"
  "type_observation A N P x k (typ_sel a l b) \<longleftrightarrow>
    (\<exists>T. P a l b = Some T \<and> type_observation A N P x k T)"
  "type_observation A N P x False (typ_bnd T) \<longleftrightarrow>
    type_observation A N P x False (open_rec_typ 0 x T) \<and>
    type_observation A N P x True (open_rec_typ 0 x T)"
  "type_observation A N P x k typ_nocap \<longleftrightarrow> N x k"
  "\<not> type_observation A N P x k typ_bot"
  "type_observation A N P x k typ_top"
  "\<not> type_observation A N P x k (typ_fun T U)"
  "type_observation A N P x True (typ_bnd T)"
  by (auto elim!: observation_cases intro: obs_top obs_record obs_and obs_or_left obs_or_right
      obs_sel obs_bnd_record obs_bnd_cap obs_nocap)

definition renv_representative where
  "renv_representative e x = (case map_of e x of None \<Rightarrow> x | Some y \<Rightarrow> y)"

fun model_record where
  "model_record x (Some (typ_and (typ_bnd R) C)) = open_rec_typ 0 x R"
| "model_record _ _ = typ_top"

fun model_cap where
  "model_cap (Some (typ_and R (typ_rcd (dec_typ (typ_label_refcap c) S T)))) = T"
| "model_cap _ = typ_top"

definition model_normal_decl where
  "model_normal_decl g e x l =
     (let y = renv_representative e x
      in record_lookup (label_typ (typ_label_normal l)) (model_record y (lookup_ctx_type y g)))"

fun model_projection where
  "model_projection g e (avar_f x) (typ_label_normal l) (avar_f y) =
    (case model_normal_decl g e x l of Some (dec_typ A S T) \<Rightarrow> Some (open_rec_typ 0 y T)
      | _ \<Rightarrow> None)"
| "model_projection g e (avar_f x) (typ_label_refcap l) (avar_f y) =
    Some (open_rec_typ 0 y (model_cap (lookup_ctx_type x g)))"
| "model_projection _ _ _ _ _ = None"

fun model_interval :: "(var \<Rightarrow> bool \<Rightarrow> typ \<Rightarrow> bool) option \<Rightarrow>
    typ \<Rightarrow> (var \<Rightarrow> typ) \<Rightarrow> typ \<Rightarrow> bool" where
  "model_interval None S V T = True"
| "model_interval (Some H) S V T =
    (\<forall>x b y. (H x b (open_rec_typ 0 y S) \<longrightarrow> H x b (V y)) \<and>
      (H x b (V y) \<longrightarrow> H x b (open_rec_typ 0 y T)))"

definition model_cap_interval where
  "model_cap_interval md g e H x S T =
    ((\<forall>y. subtyp md g objctx_empty e (open_rec_typ 0 y S) typ_bot \<and>
      subtyp md g objctx_empty e (open_rec_typ 0 y (model_cap (lookup_ctx_type x g))) (open_rec_typ 0 y T))
      \<and> model_interval H S (\<lambda>y. open_rec_typ 0 y (model_cap (lookup_ctx_type x g))) T)"

definition model_nocap where
  "model_nocap md g e H x k \<longleftrightarrow>
    k \<and> (mode_top_nm' md \<noteq> mode_top_nm_complement \<or>
      \<not> model_cap_interval md g e H x typ_bot typ_bot)"

fun rename_avar where
  "rename_avar f (avar_b i) = avar_b i"
| "rename_avar f (avar_f x) = avar_f (f x)"

fun rename_typ and rename_dec where
  "rename_typ f typ_top = typ_top"
| "rename_typ f typ_bot = typ_bot"
| "rename_typ f typ_nocap = typ_nocap"
| "rename_typ f (typ_rcd D) = typ_rcd (rename_dec f D)"
| "rename_typ f (typ_and S T) = typ_and (rename_typ f S) (rename_typ f T)"
| "rename_typ f (typ_or S T) = typ_or (rename_typ f S) (rename_typ f T)"
| "rename_typ f (typ_sel x l y) = typ_sel (rename_avar f x) l (rename_avar f y)"
| "rename_typ f (typ_bnd T) = typ_bnd (rename_typ f T)"
| "rename_typ f (typ_fun S T) = typ_fun (rename_typ f S) (rename_typ f T)"
| "rename_dec f (dec_typ l S T) = dec_typ l (rename_typ f S) (rename_typ f T)"
| "rename_dec f (dec_fld l S T) = dec_fld l (rename_typ f S) (rename_typ f T)"
| "rename_dec f (dec_met l C S T) = dec_met l (rename_typ f C) (rename_typ f S) (rename_typ f T)"

lemma rename_avar_open [simp]:
  "rename_avar f (open_rec_avar i x a) = open_rec_avar i (f x) (rename_avar f a)"
  by (cases a) simp_all

lemma rename_type_open_all:
  "(\<forall>i x. rename_typ f (open_rec_typ i x T) = open_rec_typ i (f x) (rename_typ f T)) \<and>
   (\<forall>i x. rename_dec f (open_rec_dec i x D) = open_rec_dec i (f x) (rename_dec f D))"
  by (rule typ_dec.induct) simp_all

lemmas rename_type_open [simp] =
  rename_type_open_all[THEN conjunct1, rule_format] rename_type_open_all[THEN conjunct2, rule_format]

lemma rename_avar_cong:
  "(\<And>x. x |\<in>| fv_avar a \<Longrightarrow> f x = g x) \<Longrightarrow> rename_avar f a = rename_avar g a"
  by (cases a) simp_all

lemma rename_type_cong_aux:
  "((\<forall>x. x |\<in>| fv_typ T \<longrightarrow> f x = g x) \<longrightarrow> rename_typ f T = rename_typ g T) \<and>
   ((\<forall>x. x |\<in>| fv_dec D \<longrightarrow> f x = g x) \<longrightarrow> rename_dec f D = rename_dec g D)"
  apply (rule typ_dec.induct[of
    "\<lambda>T. (\<forall>x. x |\<in>| fv_typ T \<longrightarrow> f x = g x) \<longrightarrow> rename_typ f T = rename_typ g T"
    "\<lambda>D. (\<forall>x. x |\<in>| fv_dec D \<longrightarrow> f x = g x) \<longrightarrow> rename_dec f D = rename_dec g D"])
  by (auto intro: rename_avar_cong)

lemmas rename_type_cong = rename_type_cong_aux[THEN conjunct1, rule_format]
  rename_type_cong_aux[THEN conjunct2, rule_format]

lemma rename_avar_id [simp]: "rename_avar id a = a"
  by (cases a) simp_all

lemma rename_type_id_aux: "rename_typ id T = T \<and> rename_dec id D = D"
  by (rule typ_dec.induct[of "\<lambda>T. rename_typ id T = T" "\<lambda>D. rename_dec id D = D"]) simp_all

lemmas rename_typ_id [simp] = rename_type_id_aux[THEN conjunct1]
lemmas rename_dec_id [simp] = rename_type_id_aux[THEN conjunct2]

lemma rename_type_upd:
  "x |\<notin>| fv_typ T \<Longrightarrow> rename_typ (f(x := y)) T = rename_typ f T"
  by (intro rename_type_cong) auto

lemma rename_avar_bound [simp]:
  "avar_b i = rename_avar f a \<longleftrightarrow> avar_b i = a"
  by (cases a) simp_all

lemma rename_typ_indep:
  "typ_indep (avar_b i) T \<Longrightarrow> typ_indep (avar_b i) (rename_typ f T)"
  apply (induction "avar_b i" T arbitrary: i rule: typ_indep.induct)
  apply (auto elim!: typ_nulary.cases intro: typ_indep.intros typ_nulary.intros)
  subgoal by (intro typ_indep_nulary typ_nulary.intros)
  subgoal by (intro typ_indep_nulary typ_nulary.intros)
  subgoal by (intro typ_indep_nulary typ_nulary.intros)
  subgoal by (rule typ_indep_sel) simp_all
  subgoal by (rule typ_indep_sel_normal) simp
  done

definition renv_renames :: "(var \<Rightarrow> var) \<Rightarrow> renv \<Rightarrow> renv \<Rightarrow> bool" where
  "renv_renames f e e' \<longleftrightarrow>
    (\<forall>x y. binds x y e \<longrightarrow> tyq_var e' (f x) (f y))"

lemma tyq_var_rename:
  "tyq_var e x y \<Longrightarrow> renv_renames f e e' \<Longrightarrow> tyq_var e' (f x) (f y)"
  by (induction rule: tyq_var.induct) (auto simp: renv_renames_def intro: tyq_var.intros)

lemma renv_names_bound:
  "binds x y e \<Longrightarrow> x |\<in>| dom_env e \<and> y |\<in>| fv_values (\<lambda>z. {|z|}) e"
  by (induction e) (auto simp: binds_def dom_env_def split: prod.splits if_splits)

lemma renv_renames_upd:
  "renv_renames f e e' \<Longrightarrow> x |\<notin>| dom_env e \<Longrightarrow>
    x |\<notin>| fv_values (\<lambda>z. {|z|}) e \<Longrightarrow> renv_renames (f(x := y)) e e'"
  by (auto simp: renv_renames_def dest: renv_names_bound)

lemma rename_fresh_open:
  assumes "renv_renames f e e'"
  obtains x where "renv_renames (f(x := y)) e e'" "x |\<notin>| L" "(f(x := y)) x = y"
proof -
  obtain x where x: "x |\<notin>| L |\<union>| dom_env e |\<union>| fv_values (\<lambda>z. {|z|}) e"
    by (rule choose_fresh_var[of "L |\<union>| dom_env e |\<union>| fv_values (\<lambda>z. {|z|}) e"])
  from assms x have "renv_renames (f(x := y)) e e'" by (auto intro: renv_renames_upd)
  with x show thesis by (auto intro: that)
qed

lemma rename_open_renv_all:
  assumes IH: "\<And>x f. renv_renames f e e' \<Longrightarrow>
    P (rename_typ f (open_rec_typ i x T)) (rename_typ f (open_rec_typ i x U))"
    and f: "renv_renames f e e'"
  shows "\<forall>y. P (open_rec_typ i y (rename_typ f T)) (open_rec_typ i y (rename_typ f U))"
proof
  fix y
  from rename_fresh_open[OF f, of y "fv_typ T |\<union>| fv_typ U"] obtain x where
    map: "renv_renames (f(x := y)) e e'" and fresh: "x |\<notin>| fv_typ T |\<union>| fv_typ U" by blast
  from IH[OF map, of x] fresh show "P (open_rec_typ i y (rename_typ f T)) (open_rec_typ i y (rename_typ f U))"
    by (simp add: rename_type_upd)
qed

lemma rename_open_renv_all_two:
  assumes IH: "\<And>x y f. renv_renames f e e' \<Longrightarrow>
    P (rename_typ f (open_rec_typ i x (open_rec_typ j y T)))
      (rename_typ f (open_rec_typ i x (open_rec_typ j y U)))"
    and f: "renv_renames f e e'"
  shows "\<forall>x y. P (open_rec_typ i x (open_rec_typ j y (rename_typ f T)))
    (open_rec_typ i x (open_rec_typ j y (rename_typ f U)))"
proof -
  have second: "\<forall>y. P (open_rec_typ i x (open_rec_typ j y (rename_typ F T)))
    (open_rec_typ i x (open_rec_typ j y (rename_typ F U)))"
    if "renv_renames F e e'" for x F
  proof
    fix y
    from rename_fresh_open[OF that, of y "fv_typ T |\<union>| fv_typ U"] obtain v where
      map: "renv_renames (F(v := y)) e e'" and fresh: "v |\<notin>| fv_typ T |\<union>| fv_typ U" by blast
    from rename_fresh_open[OF map, of x "finsert v (fv_typ T |\<union>| fv_typ U)"] obtain w where
      map': "renv_renames ((F(v := y))(w := x)) e e'" and fresh': "w |\<notin>| finsert v (fv_typ T |\<union>| fv_typ U)"
      by blast
    from IH[OF map', of w v] fresh fresh' show
      "P (open_rec_typ i x (open_rec_typ j y (rename_typ F T)))
        (open_rec_typ i x (open_rec_typ j y (rename_typ F U)))"
      by (simp add: rename_type_upd)
  qed
  show ?thesis using second[OF f] by blast
qed

lemma tyq_typ_rename:
  "tyq_typ e T U \<Longrightarrow> renv_renames f e e' \<Longrightarrow> tyq_typ e' (rename_typ f T) (rename_typ f U)"
proof (induction arbitrary: f rule: tyq_typ.induct)
  case (tyq_typ_nulary T e)
  then show ?case by (cases rule: typ_nulary.cases) (auto intro: tyq_typ.intros(1) typ_nulary.intros)
next
  case (tyq_typ_andor C e)
  from tyq_typ_andor.hyps(1) show ?case
  proof (cases rule: typ_andor.cases)
    case 1
    with tyq_typ_andor show ?thesis by (simp add: tyq_typ.intros(2) typ_andor.intros(1))
  next
    case 2
    with tyq_typ_andor show ?thesis by (simp add: tyq_typ.intros(2) typ_andor.intros(2))
  qed
next
  case (tyq_typ_fun e A B S T)
  have all: "\<forall>x. tyq_typ e' (open_rec_typ 0 x (rename_typ f S)) (open_rec_typ 0 x (rename_typ f T))"
    by (rule rename_open_renv_all[OF _ tyq_typ_fun.prems])
       (use tyq_typ_fun.IH in blast)
  from tyq_typ_fun.IH(1)[OF tyq_typ_fun.prems] all show ?case by (simp add: tyq_typ.intros(3))
next
  case tyq_typ_fld
  then show ?case by (simp add: tyq_typ.intros(4))
next
  case (tyq_typ_typ e A B S T l)
  have lower: "\<forall>x. tyq_typ e' (open_rec_typ 0 x (rename_typ f A)) (open_rec_typ 0 x (rename_typ f B))"
    by (rule rename_open_renv_all[OF _ tyq_typ_typ.prems])
       (use tyq_typ_typ.IH in blast)
  have upper: "\<forall>x. tyq_typ e' (open_rec_typ 0 x (rename_typ f S)) (open_rec_typ 0 x (rename_typ f T))"
    by (rule rename_open_renv_all[OF _ tyq_typ_typ.prems])
       (use tyq_typ_typ.IH in blast)
  from lower upper show ?case by (simp add: tyq_typ.intros(5))
next
  case (tyq_typ_sel_normal e x y l a)
  from tyq_var_rename[OF tyq_typ_sel_normal.hyps tyq_typ_sel_normal.prems]
  show ?case by (simp add: tyq_typ.intros(6))
next
  case tyq_typ_sel
  then show ?case by (simp add: tyq_typ.intros(7))
next
  case (tyq_typ_bnd e S T)
  have all: "\<forall>x. tyq_typ e' (open_rec_typ 0 x (rename_typ f S)) (open_rec_typ 0 x (rename_typ f T))"
    by (rule rename_open_renv_all[OF _ tyq_typ_bnd.prems])
       (use tyq_typ_bnd.IH in blast)
  from all show ?case by (simp add: tyq_typ.intros(8))
next
  case (tyq_typ_met e C D A B S T m)
  have recv: "\<forall>x. tyq_typ e' (open_rec_typ 0 x (rename_typ f C)) (open_rec_typ 0 x (rename_typ f D))"
    by (rule rename_open_renv_all[OF _ tyq_typ_met.prems])
       (use tyq_typ_met.IH in blast)
  have args: "tyq_typ e' (rename_typ f A) (rename_typ f B)"
    by (rule tyq_typ_met.IH(2)[OF tyq_typ_met.prems])
  have result: "\<forall>x y. tyq_typ e' (open_rec_typ 0 x (open_rec_typ 1 y (rename_typ f S)))
      (open_rec_typ 0 x (open_rec_typ 1 y (rename_typ f T)))"
    by (rule rename_open_renv_all_two[OF _ tyq_typ_met.prems])
       (use tyq_typ_met.IH in blast)
  from recv args result show ?case by (simp add: tyq_typ.intros(9))
qed


definition type_renaming where
  "type_renaming md f g e g' e' \<longleftrightarrow>
    (\<exists>L. \<forall>x. x |\<notin>| L \<longrightarrow> f x = x) \<and> renv_renames f e e' \<and>
    (\<forall>x T. ctx_binds x T g \<longrightarrow> ty_var md g' objctx_empty e' (f x) (rename_typ f T))"

lemma ctx_binds_type_names:
  "ctx_binds w T g \<Longrightarrow> fv_typ T |\<subseteq>| ctx_collect_values fv_typ g"
  by (induction rule: ctx_binds.induct) auto

lemma type_renaming_upd:
  assumes map: "type_renaming md f g e g' e'" and fresh: "x |\<notin>| ctx_dom g"
    "x |\<notin>| ctx_collect_values fv_typ g" "x |\<notin>| dom_env e"
    "x |\<notin>| fv_values (\<lambda>z. {|z|}) e"
  shows "type_renaming md (f(x := y)) g e g' e'"
proof -
  from map obtain L where support: "\<forall>x. x |\<notin>| L \<longrightarrow> f x = x"
    unfolding type_renaming_def by blast
  then have "\<forall>z. z |\<notin>| finsert x L \<longrightarrow> (f(x := y)) z = z" by auto
  moreover from map fresh have "renv_renames (f(x := y)) e e'"
    unfolding type_renaming_def by (auto intro: renv_renames_upd)
  moreover have "\<forall>w T. ctx_binds w T g \<longrightarrow>
    ty_var md g' objctx_empty e' ((f(x := y)) w) (rename_typ (f(x := y)) T)"
  proof (intro allI impI)
    fix w T
    assume w: "ctx_binds w T g"
    then have "w \<noteq> x" using ctx_binds_dom fresh(1) by blast
    moreover from ctx_binds_type_names[OF w] have "x |\<notin>| fv_typ T" using fresh(2) by auto
    moreover from map w have "ty_var md g' objctx_empty e' (f w) (rename_typ f T)"
      unfolding type_renaming_def by blast
    ultimately show "ty_var md g' objctx_empty e' ((f(x := y)) w) (rename_typ (f(x := y)) T)"
      by (simp add: rename_type_upd)
  qed
  ultimately show ?thesis unfolding type_renaming_def by blast
qed

lemma type_renaming_push:
  assumes map: "type_renaming md f g e g' e'" and fresh: "f x |\<notin>| ctx_dom g'"
  shows "type_renaming md f (ctx_push g x k T) e (ctx_push g' (f x) k (rename_typ f T)) e'"
proof -
  let ?G = "ctx_push g' (f x) k (rename_typ f T)"
  have head: "ty_var md ?G objctx_empty e' (f x) (rename_typ f T)"
    by (intro ty_var_var ctx_binds.intros(1))
  have tail: "ty_var md ?G objctx_empty e' (f w) (rename_typ f U)"
    if "ctx_binds w U g" for w U
  proof -
    from that map have "ty_var md g' objctx_empty e' (f w) (rename_typ f U)"
      unfolding type_renaming_def by blast
    then show ?thesis by (rule ty_var_extend[OF _ ctx_extends_fresh[OF fresh] renv_extends_refl])
  qed
  have "ty_var md ?G objctx_empty e' (f w) (rename_typ f U)"
    if "ctx_binds w U (ctx_push g x k T)" for w U
    using that by (cases rule: ctx_binds_push_cases) (insert head, auto intro: tail)
  with map show ?thesis unfolding type_renaming_def by blast
qed

lemma rename_open_typing_all:
  assumes IH: "\<And>x f. type_renaming md f g e g' e' \<Longrightarrow>
    P (rename_typ f (open_rec_typ i x T)) (rename_typ f (open_rec_typ i x U))"
    and f: "type_renaming md f g e g' e'"
  shows "\<forall>y. P (open_rec_typ i y (rename_typ f T)) (open_rec_typ i y (rename_typ f U))"
proof
  fix y
  let ?L = "fv_typ T |\<union>| fv_typ U |\<union>| ctx_dom g |\<union>| ctx_collect_values fv_typ g
    |\<union>| dom_env e |\<union>| fv_values (\<lambda>z. {|z|}) e"
  obtain x where x: "x |\<notin>| ?L" by (rule choose_fresh_var[of ?L])
  with f have "type_renaming md (f(x := y)) g e g' e'" by (auto intro: type_renaming_upd)
  from IH[OF this, of x] x show "P (open_rec_typ i y (rename_typ f T)) (open_rec_typ i y (rename_typ f U))"
    by (simp add: rename_type_upd)
qed


inductive_cases typ_indep_bound_cases:
  "typ_indep (avar_b i) (typ_rcd (dec_typ l A B))"
  "typ_indep (avar_b i) (typ_rcd (dec_fld l A B))"
  "typ_indep (avar_b i) (typ_rcd (dec_met l C A B))"
  "typ_indep (avar_b i) (typ_and A B)"
  "typ_indep (avar_b i) (typ_or A B)"
  "typ_indep (avar_b i) (typ_sel x l y)"
  "typ_indep (avar_b i) (typ_bnd A)"
  "typ_indep (avar_b i) (typ_fun A B)"

lemma rename_typ_indep_back_aux:
  "(\<forall>i. typ_indep (avar_b i) (rename_typ f T) \<longrightarrow> typ_indep (avar_b i) T) \<and>
   (\<forall>i. typ_indep (avar_b i) (typ_rcd (rename_dec f D)) \<longrightarrow> typ_indep (avar_b i) (typ_rcd D))"
  apply (rule typ_dec.induct[of
    "\<lambda>T. \<forall>i. typ_indep (avar_b i) (rename_typ f T) \<longrightarrow> typ_indep (avar_b i) T"
    "\<lambda>D. \<forall>i. typ_indep (avar_b i) (typ_rcd (rename_dec f D)) \<longrightarrow> typ_indep (avar_b i) (typ_rcd D)"])
  by (auto elim!: typ_indep_bound_cases typ_nulary.cases intro: typ_indep.intros)

lemmas rename_typ_indep_back = rename_typ_indep_back_aux[THEN conjunct1, rule_format]

lemma rename_typ_indep_iff [simp]:
  "typ_indep (avar_b i) (rename_typ f T) \<longleftrightarrow> typ_indep (avar_b i) T"
  by (rule iffI) (erule rename_typ_indep_back, erule rename_typ_indep)


lemma type_renaming_lookup:
  "type_renaming md f g e g' e' \<Longrightarrow> ctx_binds x T g \<Longrightarrow>
    ty_var md g' objctx_empty e' (f x) (rename_typ f T)"
  unfolding type_renaming_def by blast

lemma type_renaming_tyq:
  "type_renaming md f g e g' e' \<Longrightarrow> tyq_typ e S T \<Longrightarrow>
    tyq_typ e' (rename_typ f S) (rename_typ f T)"
  unfolding type_renaming_def by (blast intro: tyq_typ_rename)

lemma type_renaming_fresh:
  assumes "type_renaming md f g e g' e'"
  obtains L where "\<And>x. x |\<notin>| L \<Longrightarrow> f x = x"
    "\<And>x. x |\<notin>| L \<Longrightarrow> x |\<notin>| ctx_dom g'"
proof -
  from assms obtain L where "\<forall>x. x |\<notin>| L \<longrightarrow> f x = x"
    unfolding type_renaming_def by blast
  then show thesis by (intro that[of "L |\<union>| ctx_dom g'"]) auto
qed


lemma rename_method_subtyping:
  assumes map: "type_renaming md f g e g' e'"
    and arg: "subtyp md g' objctx_empty e' (rename_typ f Z2) (rename_typ f Z1)"
    and recv: "\<And>x h. x |\<notin>| L \<Longrightarrow> type_renaming md f (ctx_push g x v_par Z2) e h e' \<Longrightarrow>
      subtyp md h objctx_empty e' (open_rec_typ 0 (f x) (rename_typ f C2))
        (open_rec_typ 0 (f x) (rename_typ f C1))"
    and body: "\<And>x y h. x |\<notin>| L \<Longrightarrow> y |\<notin>| L \<Longrightarrow> y \<noteq> x \<Longrightarrow>
      type_renaming md f (ctx_push (ctx_push g x v_par Z2) y v_recv (open_rec_typ 0 x C2)) e h e' \<Longrightarrow>
      subtyp md h objctx_empty e' (open_rec_typ 0 (f x) (open_rec_typ 1 (f y) (rename_typ f R1)))
        (open_rec_typ 0 (f x) (open_rec_typ 1 (f y) (rename_typ f R2)))"
    and sef: "mode_sef' md = mode_sef_guarantee \<Longrightarrow> typ_indep (avar_b 0) C2 \<Longrightarrow> typ_indep (avar_b 0) C1"
  shows "subtyp md g' objctx_empty e'
    (typ_rcd (dec_met l (rename_typ f C1) (rename_typ f Z1) (rename_typ f R1)))
    (typ_rcd (dec_met l (rename_typ f C2) (rename_typ f Z2) (rename_typ f R2)))"
proof -
  obtain K where names: "\<And>x. x |\<notin>| K \<Longrightarrow> f x = x"
    and fresh: "\<And>x. x |\<notin>| K \<Longrightarrow> x |\<notin>| ctx_dom g'"
    using type_renaming_fresh[OF map] by blast
  let ?L = "L |\<union>| K"
  let ?par = "\<lambda>x. ctx_push g' x v_par (rename_typ f Z2)"
  have identity: "f x = x" if "x |\<notin>| ?L" for x using names that by simp
  have push: "type_renaming md f (ctx_push g x v_par Z2) e (?par x) e'"
    if "x |\<notin>| ?L" for x
    using type_renaming_push[OF map, of x v_par Z2] identity[OF that] fresh that by simp
  have double: "type_renaming md f (ctx_push (ctx_push g x v_par Z2) y v_recv (open_rec_typ 0 x C2))
    e (ctx_push (?par x) y v_recv (open_rec_typ 0 x (rename_typ f C2))) e'"
    if "x |\<notin>| ?L" "y |\<notin>| ?L" "y \<noteq> x" for x y
  proof -
    have "f y |\<notin>| ctx_dom (?par x)" using fresh that identity[OF that(2)] by auto
    from type_renaming_push[OF push[OF that(1)] this, of v_recv "open_rec_typ 0 x C2"]
    show ?thesis using identity[OF that(1)] identity[OF that(2)] by simp
  qed
  show ?thesis
  proof (rule subtyp_met[where vL="?L"])
    show "subtyp md g' objctx_empty e' (rename_typ f Z2) (rename_typ f Z1)" by (rule arg)
    show "\<forall>x. x |\<notin>| ?L \<longrightarrow>
      subtyp md (?par x) objctx_empty e' (open_rec_typ 0 x (rename_typ f C2)) (open_rec_typ 0 x (rename_typ f C1))"
      using recv[OF _ push] identity by simp
    show "mode_sef' md = mode_sef_guarantee \<longrightarrow> typ_indep (avar_b 0) (rename_typ f C2)
      \<longrightarrow> typ_indep (avar_b 0) (rename_typ f C1)"
      using sef by simp
    show "\<forall>x. x |\<notin>| ?L \<longrightarrow> (\<forall>y. y \<noteq> x \<longrightarrow> y |\<notin>| ?L \<longrightarrow>
      subtyp md (ctx_push (?par x) y v_recv (open_rec_typ 0 x (rename_typ f C2))) objctx_empty e'
        (open_rec_typ 0 x (open_rec_typ 1 y (rename_typ f R1)))
        (open_rec_typ 0 x (open_rec_typ 1 y (rename_typ f R2))))"
    proof (intro allI impI)
      fix x y
      assume xy: "x |\<notin>| ?L" "y |\<notin>| ?L" "y \<noteq> x"
      then have "x |\<notin>| L" "y |\<notin>| L" by simp_all
      from body[OF this xy(3) double[OF xy]] identity[OF xy(1)] identity[OF xy(2)]
      show "subtyp md (ctx_push (?par x) y v_recv (open_rec_typ 0 x (rename_typ f C2))) objctx_empty e'
        (open_rec_typ 0 x (open_rec_typ 1 y (rename_typ f R1)))
        (open_rec_typ 0 x (open_rec_typ 1 y (rename_typ f R2)))" by simp
    qed
  qed
qed

lemma rename_type_derivations:
  "(ty_var md g go e x T \<longrightarrow> (\<forall>f g' e'. type_renaming md f g e g' e' \<longrightarrow>
    ty_var md g' go e' (f x) (rename_typ f T))) \<and>
   (subtyp m h ho r A B \<longrightarrow> (\<forall>f h' r'. type_renaming m f h r h' r' \<longrightarrow>
    subtyp m h' ho r' (rename_typ f A) (rename_typ f B))) \<and>
   (ty_incap n j jo s S U \<longrightarrow> (\<forall>f j' s'. type_renaming n f j s j' s' \<longrightarrow>
    ty_incap n j' jo s' (rename_typ f S) (rename_typ f U)))"
  apply (rule ty_var_subtyp_ty_incap.induct)
  apply (auto intro: ty_var_subtyp_ty_incap.intros type_renaming_lookup type_renaming_tyq)
  subgoal by (meson ty_var_sub)
  subgoal by (meson subtyp_trans)
  subgoal premises p for md g e S2 S1 T1 T2 l f g' e'
  proof (rule subtyp_typ)
    show "\<forall>x. subtyp md g' objctx_empty e' (open_rec_typ 0 x (rename_typ f S2))
        (open_rec_typ 0 x (rename_typ f S1))"
      by (rule rename_open_typing_all[OF _ p(3)]) (use p(1) in auto)
    show "\<forall>x. subtyp md g' objctx_empty e' (open_rec_typ 0 x (rename_typ f T1))
        (open_rec_typ 0 x (rename_typ f T2))"
      by (rule rename_open_typing_all[OF _ p(3)]) (use p(2) in auto)
  qed
  subgoal by (meson subtyp_sel2)
  subgoal by (meson subtyp_sel1)
  subgoal premises p for md g e S2 S1 L T1 T2 f g' e'
  proof -
    obtain K where
      names: "\<And>x. x |\<notin>| K \<Longrightarrow> f x = x"
      and fresh: "\<And>x. x |\<notin>| K \<Longrightarrow> x |\<notin>| ctx_dom g'"
      using type_renaming_fresh[OF p(5)] by blast
    show ?thesis
    proof (rule subtyp_fun[where vL="L |\<union>| K"])
      show "mode_has_fun' md = True" using p(1) by simp
      show "subtyp md g' objctx_empty e' (rename_typ f S2) (rename_typ f S1)"
        using p(3,5) by blast
      show "\<forall>x. x |\<notin>| L |\<union>| K \<longrightarrow>
        subtyp md (ctx_push g' x v_par (rename_typ f S2)) objctx_empty e'
          (open_rec_typ 0 x (rename_typ f T1)) (open_rec_typ 0 x (rename_typ f T2))"
      proof (intro allI impI)
        fix x
        assume x: "x |\<notin>| L |\<union>| K"
        then have nK: "x |\<notin>| K" and nL: "x |\<notin>| L" by simp_all
        have map: "type_renaming md f (ctx_push g x v_par S2) e
          (ctx_push g' x v_par (rename_typ f S2)) e'"
          using type_renaming_push[OF p(5), of x v_par S2] names[OF nK] fresh[OF nK] by simp
        from p(4) nL map have
          "subtyp md (ctx_push g' x v_par (rename_typ f S2)) objctx_empty e'
            (open_rec_typ 0 (f x) (rename_typ f T1)) (open_rec_typ 0 (f x) (rename_typ f T2))" by blast
        then show "subtyp md (ctx_push g' x v_par (rename_typ f S2)) objctx_empty e'
            (open_rec_typ 0 x (rename_typ f T1)) (open_rec_typ 0 x (rename_typ f T2))"
          using names[OF nK] by simp
      qed
    qed
  qed
  subgoal premises p for md g e Z2 Z1 L C2 C1 R1 R2 l f g' e'
    by (rule rename_method_subtyping[where L=L, simplified One_nat_def]) (use p in blast)+
  subgoal premises p for md g e Z2 Z1 L C2 C1 R1 R2 l f g' e'
    by (rule rename_method_subtyping[where L=L, simplified One_nat_def]) (use p in blast)+
  subgoal premises p for md g e Z2 Z1 L C2 C1 R1 R2 l f g' e'
    by (rule rename_method_subtyping[where L=L, simplified One_nat_def]) (use p in blast)+
  by (meson ty_incap_sel)

lemmas ty_var_rename = rename_type_derivations[THEN conjunct1, rule_format]
lemmas subtyp_rename = rename_type_derivations[THEN conjunct2, THEN conjunct1, rule_format]
lemmas ty_incap_rename = rename_type_derivations[THEN conjunct2, THEN conjunct2, rule_format]


lemma type_renaming_id:
  "type_renaming md id g e g e"
  unfolding type_renaming_def renv_renames_def
  by (intro conjI exI[of _ "{||}"]) (auto intro: ty_var_var tyq_var_binds)

lemma type_renaming_bind:
  assumes map: "type_renaming md f g e g' e'"
    and var: "ty_var md g' objctx_empty e' (f x) (rename_typ f T)"
  shows "type_renaming md f (ctx_push g x k T) e g' e'"
proof -
  have "ty_var md g' objctx_empty e' (f y) (rename_typ f U)"
    if "ctx_binds y U (ctx_push g x k T)" for y U
    using that by (cases rule: ctx_binds_push_cases)
      (insert var, auto intro: type_renaming_lookup[OF map])
  with map show ?thesis unfolding type_renaming_def by blast
qed

definition typing_names where
  "typing_names g e = ctx_dom g |\<union>| ctx_collect_values fv_typ g
    |\<union>| dom_env e |\<union>| fv_values (\<lambda>x. {|x|}) e"

lemma type_renaming_fresh_updates:
  assumes "a |\<notin>| typing_names g e" "b |\<notin>| typing_names g e"
  shows "type_renaming md (id(a := z, b := x)) g e g e"
proof -
  have a: "a |\<notin>| ctx_dom g" "a |\<notin>| ctx_collect_values fv_typ g"
    "a |\<notin>| dom_env e" "a |\<notin>| fv_values (\<lambda>x. {|x|}) e"
    using assms(1) by (simp_all add: typing_names_def)
  have b: "b |\<notin>| ctx_dom g" "b |\<notin>| ctx_collect_values fv_typ g"
    "b |\<notin>| dom_env e" "b |\<notin>| fv_values (\<lambda>x. {|x|}) e"
    using assms(2) by (simp_all add: typing_names_def)
  show ?thesis by (rule type_renaming_upd[OF type_renaming_upd[OF type_renaming_id a] b])
qed

lemma rename_typ_fresh_updates:
  "a |\<notin>| fv_typ T \<Longrightarrow> b |\<notin>| fv_typ T \<Longrightarrow>
    rename_typ (id(a := z, b := x)) T = T"
  by (simp add: rename_type_upd)

definition method_contract where
  "method_contract md g e C1 Z1 R1 C2 Z2 R2 \<longleftrightarrow>
    subtyp md g objctx_empty e Z2 Z1 \<and>
    (\<forall>z. ty_var md g objctx_empty e z Z2 \<longrightarrow>
       subtyp md g objctx_empty e (open_rec_typ 0 z C2) (open_rec_typ 0 z C1)) \<and>
    (\<forall>z x. ty_var md g objctx_empty e z Z2 \<longrightarrow>
       ty_var md g objctx_empty e x (open_rec_typ 0 z C2) \<longrightarrow>
       subtyp md g objctx_empty e (open_rec_typ 0 z (open_rec_typ 1 x R1))
         (open_rec_typ 0 z (open_rec_typ 1 x R2)))"

lemma method_contract_refl:
  "method_contract md g e C Z R C Z R"
  unfolding method_contract_def by (auto intro: subtyp_refl)

lemma method_contract_trans:
  assumes lower: "method_contract md g e C1 Z1 R1 C2 Z2 R2"
    and upper: "method_contract md g e C2 Z2 R2 C3 Z3 R3"
  shows "method_contract md g e C1 Z1 R1 C3 Z3 R3"
proof -
  from lower upper have inputs: "subtyp md g objctx_empty e Z3 Z2" "subtyp md g objctx_empty e Z2 Z1"
    unfolding method_contract_def by blast+
  have recv: "subtyp md g objctx_empty e (open_rec_typ 0 z C3) (open_rec_typ 0 z C1)"
    if "ty_var md g objctx_empty e z Z3" for z
  proof -
    from ty_var_sub[OF that inputs(1)] lower have "subtyp md g objctx_empty e (open_rec_typ 0 z C2) (open_rec_typ 0 z C1)"
      unfolding method_contract_def by blast
    moreover from that upper have "subtyp md g objctx_empty e (open_rec_typ 0 z C3) (open_rec_typ 0 z C2)"
      unfolding method_contract_def by blast
    ultimately show ?thesis by (meson subtyp_trans)
  qed
  have result: "subtyp md g objctx_empty e (open_rec_typ 0 z (open_rec_typ 1 x R1))
      (open_rec_typ 0 z (open_rec_typ 1 x R3))"
    if z: "ty_var md g objctx_empty e z Z3" and x: "ty_var md g objctx_empty e x (open_rec_typ 0 z C3)" for z x
  proof -
    from z upper have "subtyp md g objctx_empty e (open_rec_typ 0 z C3) (open_rec_typ 0 z C2)"
      unfolding method_contract_def by blast
    from ty_var_sub[OF x this] ty_var_sub[OF z inputs(1)] lower
    have "subtyp md g objctx_empty e (open_rec_typ 0 z (open_rec_typ 1 x R1)) (open_rec_typ 0 z (open_rec_typ 1 x R2))"
      unfolding method_contract_def by blast
    moreover from z x upper have
      "subtyp md g objctx_empty e (open_rec_typ 0 z (open_rec_typ 1 x R2)) (open_rec_typ 0 z (open_rec_typ 1 x R3))"
      unfolding method_contract_def by blast
    ultimately show ?thesis by (rule subtyp_trans)
  qed
  from subtyp_trans[OF inputs] recv result show ?thesis unfolding method_contract_def by blast
qed

lemma method_contract_intro:
  assumes arg: "subtyp md g objctx_empty e Z2 Z1"
    and recv: "\<forall>a. a |\<notin>| L \<longrightarrow> subtyp md (ctx_push g a v_par Z2) objctx_empty e
      (open_rec_typ 0 a C2) (open_rec_typ 0 a C1)"
    and body: "\<forall>a. a |\<notin>| L \<longrightarrow> (\<forall>b. b \<noteq> a \<longrightarrow> b |\<notin>| L \<longrightarrow>
      subtyp md (ctx_push (ctx_push g a v_par Z2) b v_recv (open_rec_typ 0 a C2)) objctx_empty e
        (open_rec_typ 0 a (open_rec_typ 1 b R1)) (open_rec_typ 0 a (open_rec_typ 1 b R2)))"
  shows "method_contract md g e C1 Z1 R1 C2 Z2 R2"
proof -
  let ?N = "typing_names g e |\<union>| L |\<union>| fv_typ Z2 |\<union>| fv_typ C1 |\<union>| fv_typ C2
    |\<union>| fv_typ R1 |\<union>| fv_typ R2"
  obtain a where a: "a |\<notin>| ?N" by (rule choose_fresh_var[of ?N])
  obtain b where b: "b |\<notin>| finsert a ?N" by (rule choose_fresh_var[of "finsert a ?N"])
  have choose:
    "subtyp md g objctx_empty e (open_rec_typ 0 z C2) (open_rec_typ 0 z C1)"
    "ty_var md g objctx_empty e x (open_rec_typ 0 z C2) \<Longrightarrow>
      subtyp md g objctx_empty e (open_rec_typ 0 z (open_rec_typ 1 x R1))
        (open_rec_typ 0 z (open_rec_typ 1 x R2))"
    if "ty_var md g objctx_empty e z Z2" for z x
  proof -
    let ?f = "id(a := z, b := x)"
    let ?arg = "ctx_push g a v_par Z2"
    let ?rec = "ctx_push ?arg b v_recv (open_rec_typ 0 a C2)"
    from a b have names: "a |\<notin>| typing_names g e" "b |\<notin>| typing_names g e"
      and L: "a |\<notin>| L" "b |\<notin>| L" and distinct: "b \<noteq> a" by simp_all
    have sub: "type_renaming md ?f g e g e" by (rule type_renaming_fresh_updates[OF names])
    from a b have fixed: "rename_typ ?f Z2 = Z2" "rename_typ ?f C1 = C1" "rename_typ ?f C2 = C2"
      "rename_typ ?f R1 = R1" "rename_typ ?f R2 = R2" by (simp_all add: rename_typ_fresh_updates)
    have img: "?f a = z" "?f b = x" using distinct by simp_all
    from that fixed img have argument: "ty_var md g objctx_empty e (?f a) (rename_typ ?f Z2)" by simp
    from type_renaming_bind[OF sub argument] have map: "type_renaming md ?f ?arg e g e" .
    from recv L(1) have in_context: "subtyp md ?arg objctx_empty e (open_rec_typ 0 a C2) (open_rec_typ 0 a C1)" by blast
    from subtyp_rename[OF in_context map] show "subtyp md g objctx_empty e (open_rec_typ 0 z C2) (open_rec_typ 0 z C1)"
      by (simp only: rename_type_open fixed img)
    assume "ty_var md g objctx_empty e x (open_rec_typ 0 z C2)"
    then have receiver: "ty_var md g objctx_empty e (?f b) (rename_typ ?f (open_rec_typ 0 a C2))"
      by (simp only: rename_type_open fixed img)
    from body L distinct have in_context:
      "subtyp md ?rec objctx_empty e (open_rec_typ 0 a (open_rec_typ 1 b R1)) (open_rec_typ 0 a (open_rec_typ 1 b R2))"
      by blast
    from subtyp_rename[OF in_context type_renaming_bind[OF map receiver]]
    show "subtyp md g objctx_empty e (open_rec_typ 0 z (open_rec_typ 1 x R1)) (open_rec_typ 0 z (open_rec_typ 1 x R2))"
      by (simp only: rename_type_open fixed img)
  qed
  from arg choose show ?thesis unfolding method_contract_def by blast
qed

lemma tyq_typ_symmetric:
  "tyq_typ e T U \<Longrightarrow> tyq_typ e U T"
  by (induction rule: tyq_typ.induct) (auto intro: tyq_typ.intros tyq_var_sym)

lemma method_contract_tyq:
  assumes "tyq_typ e (typ_rcd (dec_met m C Z R)) (typ_rcd (dec_met m C' Z' R'))"
  shows "method_contract md g e C Z R C' Z' R'"
proof -
  from assms have arg: "tyq_typ e Z Z'"
    and recv: "\<forall>z. tyq_typ e (open_rec_typ 0 z C) (open_rec_typ 0 z C')"
    and res: "\<forall>z x. tyq_typ e (open_rec_typ 0 z (open_rec_typ 1 x R)) (open_rec_typ 0 z (open_rec_typ 1 x R'))"
    by (cases rule: tyq_typ.cases; auto elim!: typ_nulary.cases typ_andor.cases)+
  show ?thesis unfolding method_contract_def
    using subtyp_tyq[OF tyq_typ_symmetric[OF arg]]
      subtyp_tyq[OF tyq_typ_symmetric[OF recv[rule_format]]] subtyp_tyq[OF res[rule_format]]
    by blast
qed

fun model_atom where
  "model_atom md g e H x k (dec_typ (typ_label_normal l) S T) =
    (k \<or> (case model_normal_decl g e x l of Some (dec_typ A L V) \<Rightarrow>
      model_interval H S (\<lambda>y. open_rec_typ 0 y V) T | _ \<Rightarrow> False))"
| "model_atom md g e H x k (dec_typ (typ_label_refcap l) S T) =
    (\<not> k \<or> model_cap_interval md g e H x S T)"
| "model_atom md g e H x k (dec_fld a S T) =
    (k \<or> (\<exists>A B. record_lookup (label_fld a) (model_record x (lookup_ctx_type x g)) =
      Some (dec_fld a A B) \<and>
      subtyp md g objctx_empty e S A \<and> subtyp md g objctx_empty e B T))"
| "model_atom md g e H x k (dec_met m C Z R) =
    (k \<or> (\<exists>C0 Z0 R0. record_lookup (label_met m) (model_record x (lookup_ctx_type x g)) =
      Some (dec_met m C0 Z0 R0) \<and>
      subtyp md g objctx_empty e (typ_rcd (dec_met m C0 Z0 R0)) (typ_rcd (dec_met m C Z R)) \<and>
      method_contract md g e C0 Z0 R0 C Z R))"

primrec observes :: "mode \<Rightarrow> ctx \<Rightarrow> renv \<Rightarrow> nat \<Rightarrow> var \<Rightarrow> bool \<Rightarrow> typ \<Rightarrow> bool" where
  "observes md g e 0 x k T =
    type_observation (model_atom md g e None) (model_nocap md g e None) (model_projection g e) x k T"
| "observes md g e (Suc n) x k T =
    type_observation (model_atom md g e (Some (observes md g e n)))
      (model_nocap md g e (Some (observes md g e n))) (model_projection g e) x k T"

definition previous_observation where
  "previous_observation md g e n =
    (case n of 0 \<Rightarrow> None | Suc k \<Rightarrow> Some (observes md g e k))"

lemma observes_unfold:
  "observes md g e n =
    type_observation (model_atom md g e (previous_observation md g e n))
      (model_nocap md g e (previous_observation md g e n)) (model_projection g e)"
  by (rule ext)+ (cases n, simp_all add: previous_observation_def)

lemma ctx_kdom_subset_dom:
  "x |\<in>| ctx_kdom k g \<Longrightarrow> x |\<in>| ctx_dom g"
  by (induction g) (auto split: if_splits)

lemma ctx_ok_kind_unique:
  "ctx_ok g \<Longrightarrow> x |\<in>| ctx_kdom k g \<Longrightarrow> x |\<in>| ctx_kdom j g \<Longrightarrow> k = j"
  by (induction rule: ctx_ok.induct) (auto dest: ctx_kdom_subset_dom split: if_splits)

lemma ctx_after_kdom:
  "ctx_binds_k_after x k T g tail \<Longrightarrow> x |\<in>| ctx_kdom k g"
  by (induction rule: ctx_binds_k_after.induct) auto

lemma ctx_after_kdom_mono:
  "ctx_binds_k_after x k T g tail \<Longrightarrow>
    y |\<in>| ctx_kdom j tail \<Longrightarrow> y |\<in>| ctx_kdom j g"
  by (induction rule: ctx_binds_k_after.induct) (auto split: if_splits)

lemma renv_representative_binding:
  assumes heap: "heap_correspond md g e h" and binding: "binds x y e"
  shows "renv_representative e x = renv_representative e y"
proof -
  from heap have corr: "renv_corr md g e" and ok: "ctx_ok g"
    and refs: "ctx_kdom v_ref g = dom_env e" by (simp_all add: heap_correspond_def)
  obtain tx ty rest tail where ref: "ctx_binds_k_after x v_ref tx g rest"
    and loc: "ctx_binds_k_after y v_loc ty rest tail"
    using renv_corr_binding[OF corr binding] by blast
  have "y |\<in>| ctx_kdom v_loc g" by (rule ctx_after_kdom_mono[OF ref ctx_after_kdom[OF loc]])
  then have "y |\<notin>| dom_env e" using refs ok ctx_ok_kind_unique by fastforce
  then have "map_of e y = None"
    by (simp add: dom_env_def map_of_eq_None_iff set_map fset_of_list.rep_eq)
  with binding show ?thesis by (simp add: renv_representative_def binds_def)
qed

lemma tyq_renv_representative:
  assumes "tyq_var e x y" "heap_correspond md g e h"
  shows "renv_representative e x = renv_representative e y"
  using assms by (induction rule: tyq_var.induct)
    (auto intro: renv_representative_binding)

lemma subtyp_replace_source:
  assumes "tyq_typ e A B" "subtyp md g objctx_empty e A C"
  shows "subtyp md g objctx_empty e B C"
  by (rule subtyp_trans[OF subtyp_tyq[OF tyq_typ_symmetric[OF assms(1)]] assms(2)])

lemma subtyp_replace_target:
  assumes "tyq_typ e B C" "subtyp md g objctx_empty e A B"
  shows "subtyp md g objctx_empty e A C"
  by (rule subtyp_trans[OF assms(2) subtyp_tyq[OF assms(1)]])

lemma model_interval_tyq:
  assumes congr: "\<And>F S T. H = Some F \<Longrightarrow> tyq_typ e S T \<Longrightarrow> \<forall>x k. F x k S = F x k T"
    and bounds: "\<forall>y. tyq_typ e (open_rec_typ 0 y A) (open_rec_typ 0 y A')"
      "\<forall>y. tyq_typ e (open_rec_typ 0 y B) (open_rec_typ 0 y B')"
  shows "model_interval H A V B = model_interval H A' V B'"
proof (cases H)
  case None
  then show ?thesis by simp
next
  case (Some F)
  have low: "F x k (open_rec_typ 0 y A) = F x k (open_rec_typ 0 y A')" for x k y
    using congr[OF Some bounds(1)[rule_format, of y]] by blast
  have high: "F x k (open_rec_typ 0 y B) = F x k (open_rec_typ 0 y B')" for x k y
    using congr[OF Some bounds(2)[rule_format, of y]] by blast
  show ?thesis by (simp only: Some model_interval.simps low high)
qed

lemma model_cap_interval_tyq:
  assumes congr: "\<And>F S T. H = Some F \<Longrightarrow> tyq_typ e S T \<Longrightarrow> \<forall>x k. F x k S = F x k T"
    and low: "\<forall>y. tyq_typ e (open_rec_typ 0 y A) (open_rec_typ 0 y A')"
    and high: "\<forall>y. tyq_typ e (open_rec_typ 0 y B) (open_rec_typ 0 y B')"
  shows "model_cap_interval md g e H x A B = model_cap_interval md g e H x A' B'"
proof -
  have intervals: "model_interval H A V B = model_interval H A' V B'" for V
    by (rule model_interval_tyq[OF congr low high])
  show ?thesis using low high intervals
    unfolding model_cap_interval_def
    by (meson subtyp_replace_source subtyp_replace_target tyq_typ_symmetric)
qed

lemma model_atom_tyq:
  assumes q: "tyq_typ e (typ_rcd D) (typ_rcd D')"
    and congr: "\<And>F S T. H = Some F \<Longrightarrow> tyq_typ e S T \<Longrightarrow> \<forall>x k. F x k S = F x k T"
  shows "model_atom md g e H x k D = model_atom md g e H x k D'"
  using q
proof (cases rule: tyq_typ.cases)
  case tyq_typ_fld
  then show ?thesis
    by (auto intro: subtyp_replace_source subtyp_replace_target tyq_typ_symmetric)
next
  case tyq_typ_typ
  then obtain l A B A' B' where shape: "D = dec_typ l A B" "D' = dec_typ l A' B'"
    and low: "\<forall>y. tyq_typ e (open_rec_typ 0 y A) (open_rec_typ 0 y A')"
    and high: "\<forall>y. tyq_typ e (open_rec_typ 0 y B) (open_rec_typ 0 y B')" by blast
  show ?thesis unfolding shape
    by (cases l) (simp_all add: model_interval_tyq[OF congr low high]
        model_cap_interval_tyq[OF congr low high] split: option.splits dec.splits)
next
  case tyq_typ_met
  then obtain m C Z R C' Z' R' where shape: "D = dec_met m C Z R" "D' = dec_met m C' Z' R'" by blast
  have pair: "method_contract md g e C Z R C' Z' R'" "method_contract md g e C' Z' R' C Z R"
    by (rule method_contract_tyq[OF q[unfolded shape]],
        rule method_contract_tyq[OF tyq_typ_symmetric[OF q[unfolded shape]]])
  have contract: "method_contract md g e A B U C Z R \<longleftrightarrow> method_contract md g e A B U C' Z' R'"
    for A B U using pair by (blast intro: method_contract_trans)
  have subtype: "subtyp md g objctx_empty e A (typ_rcd D) \<longleftrightarrow> subtyp md g objctx_empty e A (typ_rcd D')"
    for A using subtyp_replace_target[OF q] subtyp_replace_target[OF tyq_typ_symmetric[OF q]] by blast
  show ?thesis unfolding shape using subtype[unfolded shape] contract by simp
qed (auto elim!: typ_nulary.cases typ_andor.cases)

lemma observation_bnd:
  "type_observation A N P x k (typ_bnd T) \<longleftrightarrow> k \<or>
    type_observation A N P x False (open_rec_typ 0 x T) \<and>
    type_observation A N P x True (open_rec_typ 0 x T)"
  by (cases k) (simp_all add: observation_constructors)

lemma type_observation_tyq:
  assumes q: "tyq_typ e T U"
    and atoms: "\<And>D E x k. tyq_typ e (typ_rcd D) (typ_rcd E) \<Longrightarrow> A x k D = A x k E"
    and project: "\<And>x y a b. tyq_var e x y \<Longrightarrow>
      P (avar_f x) (typ_label_normal a) b = P (avar_f y) (typ_label_normal a) b"
  shows "\<forall>x k. type_observation A N P x k T = type_observation A N P x k U"
proof -
  have "\<forall>x k. type_observation A N P x k T = type_observation A N P x k U"
    if "tyq_typ r T U" "r = e" for r T U
    using that
    apply (induction rule: tyq_typ.induct)
    apply (auto simp: observation_constructors observation_bnd project elim!: typ_andor.cases)
    by (meson atoms tyq_typ_fld tyq_typ_typ tyq_typ_met[unfolded One_nat_def])+
  then show ?thesis using q by blast
qed

lemma observes_tyq:
  assumes heap: "heap_correspond md g e h" and q: "tyq_typ e T U"
  shows "\<forall>x k. observes md g e n x k T = observes md g e n x k U"
  using q
proof (induction n arbitrary: T U)
  case (0 T U)
  have atoms: "model_atom md g e None x k D = model_atom md g e None x k E"
    if "tyq_typ e (typ_rcd D) (typ_rcd E)" for x k D E
    by (rule model_atom_tyq[OF that]) simp
  have proj: "model_projection g e (avar_f x) (typ_label_normal a) b =
      model_projection g e (avar_f y) (typ_label_normal a) b"
    if "tyq_var e x y" for x y a b
    using tyq_renv_representative[OF that heap]
    by (cases b) (simp_all add: model_normal_decl_def)
  show ?case unfolding observes_unfold
    by (rule type_observation_tyq[OF "0.prems"])
       (simp_all add: previous_observation_def atoms proj)
next
  case (Suc n T U)
  have atoms: "model_atom md g e (Some (observes md g e n)) x k D =
      model_atom md g e (Some (observes md g e n)) x k E"
    if "tyq_typ e (typ_rcd D) (typ_rcd E)" for x k D E
    by (rule model_atom_tyq[OF that]) (use Suc.IH in auto)
  have proj: "model_projection g e (avar_f x) (typ_label_normal a) b =
      model_projection g e (avar_f y) (typ_label_normal a) b"
    if "tyq_var e x y" for x y a b
    using tyq_renv_representative[OF that heap]
    by (cases b) (simp_all add: model_normal_decl_def)
  show ?case unfolding observes_unfold
    by (rule type_observation_tyq[OF Suc.prems])
       (simp_all add: previous_observation_def atoms proj)
qed

lemma observes_top_bottom:
  "observes md g e n x k typ_top"
  "\<not> observes md g e n x k typ_bot"
  by (simp_all add: observes_unfold observation_constructors)

lemma observes_selector_bounds:
  assumes bound: "\<forall>n k. observes md g e n w k (typ_rcd (dec_typ l S T))"
  shows
    "observes md g e n x k (open_rec_typ 0 y S) \<Longrightarrow>
        observes md g e n x k (typ_sel (avar_f w) l (avar_f y))"
    "observes md g e n x k (typ_sel (avar_f w) l (avar_f y)) \<Longrightarrow>
        observes md g e n x k (open_rec_typ 0 y T)"
proof -
  have bounds: "\<exists>U. model_projection g e (avar_f w) l (avar_f y) = Some U \<and>
    (observes md g e n x k (open_rec_typ 0 y S) \<longrightarrow> observes md g e n x k U) \<and>
    (observes md g e n x k U \<longrightarrow> observes md g e n x k (open_rec_typ 0 y T))"
  proof (cases l)
    case (typ_label_normal a)
    from bound have "observes md g e (Suc n) w False (typ_rcd (dec_typ l S T))"
      by blast
    with typ_label_normal show ?thesis
      by (auto simp: observation_constructors split: option.splits dec.splits)
  next
    case (typ_label_refcap a)
    from bound have "observes md g e (Suc n) w True (typ_rcd (dec_typ l S T))"
      by blast
    with typ_label_refcap show ?thesis
      by (auto simp: observation_constructors model_cap_interval_def)
  qed
  then show "observes md g e n x k (open_rec_typ 0 y S) \<Longrightarrow>
    observes md g e n x k (typ_sel (avar_f w) l (avar_f y))"
    by (simp only: observes_unfold[of md g e n] observation_constructors; blast)
  assume "observes md g e n x k (typ_sel (avar_f w) l (avar_f y))"
  then obtain U where proj: "model_projection g e (avar_f w) l (avar_f y) = Some U"
    and ok: "observes md g e n x k U"
    by (simp only: observes_unfold[of md g e n] observation_constructors) blast
  from bounds obtain V where "model_projection g e (avar_f w) l (avar_f y) = Some V"
    and "observes md g e n x k V \<longrightarrow> observes md g e n x k (open_rec_typ 0 y T)"
    by blast
  with proj ok show "observes md g e n x k (open_rec_typ 0 y T)" by simp
qed

lemma model_interval_weaken:
  assumes "model_interval H S V T"
    and lower: "\<And>F p k y. H = Some F \<Longrightarrow> F p k (open_rec_typ 0 y S') \<Longrightarrow> F p k (open_rec_typ 0 y S)"
    and upper: "\<And>F p k y. H = Some F \<Longrightarrow> F p k (open_rec_typ 0 y T) \<Longrightarrow> F p k (open_rec_typ 0 y T')"
  shows "model_interval H S' V T'"
proof (cases H)
  case None
  then show ?thesis by simp
next
  case (Some F)
  have old: "\<forall>x b y. (F x b (open_rec_typ 0 y S) \<longrightarrow> F x b (V y)) \<and>
    (F x b (V y) \<longrightarrow> F x b (open_rec_typ 0 y T))" using assms(1) Some by simp
  show ?thesis unfolding Some model_interval.simps
  proof (intro allI conjI impI)
    fix x b y
    assume "F x b (open_rec_typ 0 y S')"
    then have "F x b (open_rec_typ 0 y S)" by (rule lower[OF Some])
    with old show "F x b (V y)" by blast
  next
    fix x b y
    assume "F x b (V y)"
    with old have "F x b (open_rec_typ 0 y T)" by blast
    then show "F x b (open_rec_typ 0 y T')" by (rule upper[OF Some])
  qed
qed

lemma model_atom_typ_weaken:
  assumes atom: "model_atom md g e H x k (dec_typ l S T)"
    and raw: "\<forall>y. subtyp md g objctx_empty e (open_rec_typ 0 y S') (open_rec_typ 0 y S)"
      "\<forall>y. subtyp md g objctx_empty e (open_rec_typ 0 y T) (open_rec_typ 0 y T')"
    and lower: "\<And>F p k y. H = Some F \<Longrightarrow> F p k (open_rec_typ 0 y S') \<Longrightarrow> F p k (open_rec_typ 0 y S)"
    and upper: "\<And>F p k y. H = Some F \<Longrightarrow> F p k (open_rec_typ 0 y T) \<Longrightarrow> F p k (open_rec_typ 0 y T')"
  shows "model_atom md g e H x k (dec_typ l S' T')"
proof -
  have weak: "model_interval H S V T \<Longrightarrow> model_interval H S' V T'" for V
  proof -
    assume "model_interval H S V T"
    then show "model_interval H S' V T'"
    proof (rule model_interval_weaken)
      fix F p k y
      assume "H = Some F" and "F p k (open_rec_typ 0 y S')"
      then show "F p k (open_rec_typ 0 y S)" by (rule lower)
    next
      fix F p k y
      assume "H = Some F" and "F p k (open_rec_typ 0 y T)"
      then show "F p k (open_rec_typ 0 y T')" by (rule upper)
    qed
  qed
  have cap_weak: "model_cap_interval md g e H x S T \<Longrightarrow>
    model_cap_interval md g e H x S' T'"
  proof -
    assume cap: "model_cap_interval md g e H x S T"
    let ?C = "model_cap (lookup_ctx_type x g)"
    have lows: "subtyp md g objctx_empty e (open_rec_typ 0 y S) typ_bot" and
      ups: "subtyp md g objctx_empty e (open_rec_typ 0 y ?C) (open_rec_typ 0 y T)" for y
      using cap unfolding model_cap_interval_def by blast+
    have "subtyp md g objctx_empty e (open_rec_typ 0 y S') typ_bot"
      and "subtyp md g objctx_empty e (open_rec_typ 0 y ?C) (open_rec_typ 0 y T')" for y
      by (rule subtyp_trans[OF raw(1)[rule_format] lows],
          rule subtyp_trans[OF ups raw(2)[rule_format]])
    moreover have "model_interval H S' (\<lambda>y. open_rec_typ 0 y ?C) T'"
      using cap unfolding model_cap_interval_def by (blast intro: weak)
    ultimately show ?thesis unfolding model_cap_interval_def by blast
  qed
  from atom show ?thesis
  proof (cases l)
    case (typ_label_normal a)
    with atom weak show ?thesis by (auto split: option.splits dec.splits)
  next
    case (typ_label_refcap a)
    with atom cap_weak show ?thesis by auto
  qed
qed

lemma model_interval_merge:
  assumes one: "model_interval H A V B" and two: "model_interval H C V D"
    and disj: "\<And>F p k y. H = Some F \<Longrightarrow>
      F p k (typ_or (open_rec_typ 0 y A) (open_rec_typ 0 y C)) =
        (F p k (open_rec_typ 0 y A) \<or> F p k (open_rec_typ 0 y C))"
    and conj: "\<And>F p k y. H = Some F \<Longrightarrow>
      F p k (typ_and (open_rec_typ 0 y B) (open_rec_typ 0 y D)) =
        (F p k (open_rec_typ 0 y B) \<and> F p k (open_rec_typ 0 y D))"
  shows "model_interval H (typ_or A C) V (typ_and B D)"
proof (cases H)
  case None
  then show ?thesis by simp
next
  case (Some F)
  from one two show ?thesis
    by (simp only: Some model_interval.simps open_rec_typ.simps disj[OF Some] conj[OF Some]; blast)
qed

lemma model_atom_typ_merge:
  assumes "model_atom md g e H x k (dec_typ l A B)"
    "model_atom md g e H x k (dec_typ l C D)"
    and disj: "\<And>F p k y. H = Some F \<Longrightarrow>
      F p k (typ_or (open_rec_typ 0 y A) (open_rec_typ 0 y C)) =
        (F p k (open_rec_typ 0 y A) \<or> F p k (open_rec_typ 0 y C))"
    and conj: "\<And>F p k y. H = Some F \<Longrightarrow>
      F p k (typ_and (open_rec_typ 0 y B) (open_rec_typ 0 y D)) =
        (F p k (open_rec_typ 0 y B) \<and> F p k (open_rec_typ 0 y D))"
  shows "model_atom md g e H x k (dec_typ l (typ_or A C) (typ_and B D))"
proof -
  have merge: "model_interval H A V B \<Longrightarrow> model_interval H C V D \<Longrightarrow>
    model_interval H (typ_or A C) V (typ_and B D)" for V
  proof -
    assume "model_interval H A V B" and "model_interval H C V D"
    then show "model_interval H (typ_or A C) V (typ_and B D)"
      by (rule model_interval_merge) (rule disj, assumption, rule conj, assumption)
  qed
  show ?thesis
    using assms(1,2) merge by (cases l)
      (auto simp: model_cap_interval_def split: option.splits dec.splits intro: subtyp_or2 subtyp_and2)
qed

lemma observes_typ_weaken:
  assumes source: "observes md g e n x k (typ_rcd (dec_typ l S T))"
    and raw: "\<forall>y. subtyp md g objctx_empty e (open_rec_typ 0 y S') (open_rec_typ 0 y S)"
      "\<forall>y. subtyp md g objctx_empty e (open_rec_typ 0 y T) (open_rec_typ 0 y T')"
    and sem: "\<forall>y n x k. observes md g e n x k (open_rec_typ 0 y S') \<longrightarrow>
      observes md g e n x k (open_rec_typ 0 y S)"
      "\<forall>y n x k. observes md g e n x k (open_rec_typ 0 y T) \<longrightarrow>
      observes md g e n x k (open_rec_typ 0 y T')"
  shows "observes md g e n x k (typ_rcd (dec_typ l S' T'))"
  unfolding observes_unfold[of md g e n] observation_constructors
proof (rule model_atom_typ_weaken[OF _ raw])
  show "model_atom md g e (previous_observation md g e n) x k (dec_typ l S T)"
    using source by (simp only: observes_unfold[of md g e n] observation_constructors)
  show "\<And>F p b y. previous_observation md g e n = Some F \<Longrightarrow>
    F p b (open_rec_typ 0 y S') \<Longrightarrow> F p b (open_rec_typ 0 y S)"
    using sem(1) by (cases n) (auto simp: previous_observation_def)
  show "\<And>F p b y. previous_observation md g e n = Some F \<Longrightarrow>
    F p b (open_rec_typ 0 y T) \<Longrightarrow> F p b (open_rec_typ 0 y T')"
    using sem(2) by (cases n) (auto simp: previous_observation_def)
qed

lemma observes_lattice:
  "observes md g e n x k typ_top"
  "\<not> observes md g e n x k typ_bot"
  "observes md g e n x k (typ_and A B) \<longleftrightarrow>
    observes md g e n x k A \<and> observes md g e n x k B"
  "observes md g e n x k (typ_or A B) \<longleftrightarrow>
    observes md g e n x k A \<or> observes md g e n x k B"
  "observes md g e n x k (typ_bnd T) \<longleftrightarrow> k \<or>
    observes md g e n x False (open_rec_typ 0 x T) \<and>
    observes md g e n x True (open_rec_typ 0 x T)"
  by (simp_all add: observes_unfold observation_constructors observation_bnd)

lemma observes_typ_merge:
  assumes "observes md g e n x k (typ_rcd (dec_typ l A B))"
    and "observes md g e n x k (typ_rcd (dec_typ l C D))"
  shows "observes md g e n x k (typ_rcd (dec_typ l (typ_or A C) (typ_and B D)))"
  using assms
  unfolding observes_unfold[of md g e n] observation_constructors
  apply (rule model_atom_typ_merge)
  subgoal premises p for F z b y
  proof (cases n)
    case 0
    with p show ?thesis by (simp add: previous_observation_def)
  next
    case (Suc m)
    with p have "F = observes md g e m" by (simp add: previous_observation_def)
    then show ?thesis by (simp add: observes_lattice)
  qed
  subgoal premises p for F z b y
  proof (cases n)
    case 0
    with p show ?thesis by (simp add: previous_observation_def)
  next
    case (Suc m)
    with p have "F = observes md g e m" by (simp add: previous_observation_def)
    then show ?thesis by (simp add: observes_lattice)
  qed
  done

lemma observes_field_weaken:
  assumes "observes md g e n x k (typ_rcd (dec_fld a S T))"
    "subtyp md g objctx_empty e S' S" "subtyp md g objctx_empty e T T'"
  shows "observes md g e n x k (typ_rcd (dec_fld a S' T'))"
  using assms unfolding observes_unfold[of md g e n] observation_constructors
  by (auto intro: subtyp_trans)

lemma observes_method_weaken:
  assumes "observes md g e n x k (typ_rcd (dec_met m C Z R))"
    "subtyp md g objctx_empty e (typ_rcd (dec_met m C Z R)) (typ_rcd (dec_met m C' Z' R'))"
    "method_contract md g e C Z R C' Z' R'"
  shows "observes md g e n x k (typ_rcd (dec_met m C' Z' R'))"
  using assms unfolding observes_unfold[of md g e n] observation_constructors
  by (auto intro: subtyp_trans method_contract_trans)

lemma observes_model_top_marker:
  "observes md g e n x k (mut_marker typ_top)"
  unfolding observes_unfold[of md g e n] observation_constructors
  by (cases n) (auto simp: previous_observation_def model_cap_interval_def
      observes_top_bottom intro: subtyp_bot subtyp_top)

lemma observes_nocap_structure:
  "observes md g e n x k typ_nocap \<Longrightarrow> observes md g e n x k (typ_bnd T)"
  "observes md g e n x k typ_nocap \<Longrightarrow>
    observes md g e n x k (typ_rcd (dec_typ (typ_label_normal a) S T))"
  "observes md g e n x k typ_nocap \<Longrightarrow> observes md g e n x k (typ_rcd (dec_fld a S T))"
  "observes md g e n x k typ_nocap \<Longrightarrow> observes md g e n x k (typ_rcd (dec_met a C Z R))"
  by (simp_all add: observes_unfold observation_constructors model_nocap_def)

lemma observes_nocap_boundless:
  "mode_top_nm' md = mode_top_nm_subtype \<Longrightarrow>
    observes md g e n x k typ_nocap \<or>
    observes md g e n x k (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) S T))"
  by (auto simp: observes_unfold observation_constructors model_nocap_def)

lemma observes_nocap_complement:
  "mode_top_nm' md = mode_top_nm_complement \<Longrightarrow>
    observes md g e n x k typ_nocap \<or> observes md g e n x k (mut_marker typ_bot)"
  by (auto simp: observes_unfold observation_constructors model_nocap_def)

lemma observes_nocap_not_mut:
  "mode_top_nm' md = mode_top_nm_complement \<Longrightarrow> observes md g e n x k typ_nocap \<Longrightarrow>
    \<not> observes md g e n x k (mut_marker typ_bot)"
  by (auto simp: observes_unfold observation_constructors model_nocap_def)

lemma observes_induction:
  assumes mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and base: "\<And>x T n k. ctx_binds x T g \<Longrightarrow> observes md g e n x k T"
  shows "(ty_var m f fo r v T \<longrightarrow> m = md \<longrightarrow> f = g \<longrightarrow> r = e \<longrightarrow>
     (\<forall>n k. observes md g e n v k T)) \<and>
   (subtyp m' f' fo' r' A B \<longrightarrow> m' = md \<longrightarrow> f' = g \<longrightarrow> r' = e \<longrightarrow>
     (\<forall>n x k. observes md g e n x k A \<longrightarrow> observes md g e n x k B)) \<and>
   (ty_incap m'' f'' fo'' r'' S U \<longrightarrow> True)"
proof -
  from mode have no_fun: "\<not> mode_has_fun' md"
    by (cases md) (simp_all add: mode_has_mutability'_def mode_has_fun'_def)
  show ?thesis
    apply (rule ty_var_subtyp_ty_incap.induct)
    apply (auto simp: observes_lattice no_fun
        intro: base observes_field_weaken observes_method_weaken observes_typ_weaken
          observes_typ_merge observes_model_top_marker
          observes_nocap_structure observes_nocap_boundless observes_nocap_complement
          observes_nocap_not_mut)
    apply (metis bool.exhaust)
    apply (meson observes_selector_bounds)
    apply (meson observes_selector_bounds)
    subgoal premises p for Z2 Z1 L C2 C1 R1 R2 m n x k
      apply (rule observes_method_weaken[OF p(5)])
       apply (rule subtyp_met[unfolded One_nat_def, where vL=L]; use p in auto)
      by (rule method_contract_intro[unfolded One_nat_def, where L=L]) (use p in auto)
    subgoal premises p for Z2 Z1 L C2 C1 R1 R2 m n x k
      apply (rule observes_method_weaken[OF p(5)])
       apply (rule subtyp_met[unfolded One_nat_def, where vL=L]; use p in auto)
      by (rule method_contract_intro[unfolded One_nat_def, where L=L]) (use p in auto)
    subgoal premises p for Z2 Z1 L C2 C1 R1 R2 m n x k
      apply (rule observes_method_weaken[OF p(5)])
       apply (rule subtyp_met[unfolded One_nat_def, where vL=L]; use p in auto)
      by (rule method_contract_intro[unfolded One_nat_def, where L=L]) (use p in auto)
    apply (meson observes_tyq[OF heap])
    apply (simp add: observes_unfold model_nocap_def observation_constructors)
    apply (simp add: observes_unfold model_nocap_def observation_constructors)
    by (meson observes_nocap_boundless observes_nocap_complement observes_nocap_not_mut)+
qed

lemma record_dec_open:
  "record_dec D \<Longrightarrow> record_dec (open_rec_dec n x D)"
  by (cases rule: record_dec.cases) (auto intro: record_dec.intros)

lemma record_typ_open:
  "record_typ R labels \<Longrightarrow> record_typ (open_rec_typ n x R) labels"
  apply (induction rule: record_typ.induct)
  apply simp_all
  apply (metis dec_label_open record_typ.intros(1) record_dec_open)
  by (metis dec_label_open record_typ.intros(2) record_dec_open)

lemma record_lookup_labels:
  "record_typ R labels \<Longrightarrow> (record_lookup a R \<noteq> None) = (a |\<in>| labels)"
  by (induction rule: record_typ.induct) (auto split: option.splits)

lemma record_lookup_record_dec:
  "record_typ R labels \<Longrightarrow> record_lookup a R = Some D \<Longrightarrow> record_dec D"
  by (induction rule: record_typ.induct) (auto split: if_splits option.splits)

lemma record_lookup_dec_label:
  "record_lookup a R = Some D \<Longrightarrow> dec_label D = a"
  by (induction R) (auto split: option.splits if_splits)

lemma record_observation_intro:
  assumes "record_typ R labels"
    and "\<And>a D. record_lookup a R = Some D \<Longrightarrow> A x k D"
  shows "type_observation A N P x k R"
  using assms
proof (induction rule: record_typ.induct)
  case 1
  then show ?case by (auto simp: observation_constructors)
next
  case (2 R labels D)
  have first: "type_observation A N P x k R"
  proof (rule "2.IH")
    fix a E
    assume lookup: "record_lookup a R = Some E"
    with record_lookup_labels[OF "2.hyps"(1), of a] "2.hyps"(3)
    have "a \<noteq> dec_label D" by auto
    then show "A x k E" using "2.prems"[of a E] lookup by simp
  qed
  from "2.prems"[of "dec_label D" D] first show ?case
    by (simp add: observation_constructors)
qed

lemma tyq_record_lookup:
  assumes "tyq_typ e T U"
  shows "rel_option (\<lambda>D E. tyq_typ e (typ_rcd D) (typ_rcd E)) (record_lookup a T) (record_lookup a U)"
  using assms
  by (induction rule: tyq_typ.induct)
    (auto split: option.splits if_splits elim!: typ_andor.cases typ_nulary.cases
      intro: tyq_typ_fld tyq_typ_typ tyq_typ_met[unfolded One_nat_def])

lemma inert_lookup_typ:
  assumes "inert md g" "ctx_binds x T g"
  shows "\<exists>k. inert_typ md T k"
  using assms by (induction rule: inert.induct)
    (auto elim!: ctx_binds_push_cases elim: ctx_binds.cases)

lemma inert_mutability_binds:
  assumes "mode_has_mutability' md" "inert md g" "ctx_binds x T g"
  obtains R C labels where "T = typ_and (typ_bnd R) (mut_marker C)"
    "record_typ R labels" "typ_indep (avar_b 0) R"
proof -
  have no_fun: "\<not> mode_has_fun' md" and mode: "mode_refcap_corr' md = mode_refcap_corr_ref_mutability"
    and cap: "mode_refcaps' md = mode_refcaps_mutability"
    using assms(1) by (cases md; simp_all add: mode_has_mutability'_def
        mode_has_fun'_def mode_refcaps'_def mode_refcap_corr'_def)+
  from inert_lookup_typ[OF assms(2,3)] obtain k where "inert_typ md T k" by blast
  then show thesis using no_fun cap that by (cases rule: inert_typ.cases)
      (auto simp: refcap_inert_type_def elim: refcap_inert_mutability.cases)
qed

lemma record_alias_open:
  assumes mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and original: "ctx_binds x (typ_and (typ_bnd R) (mut_marker C)) g"
    and independent: "typ_indep (avar_b 0) R"
  shows "tyq_typ e (open_rec_typ 0 x R)
    (model_record (renv_representative e x) (lookup_ctx_type (renv_representative e x) g))"
proof (cases "map_of e x")
  case None
  have "tyq_var e x x" by (rule tyq_var_refl)
  from tyq_open_indep[OF independent this] None ctx_binds_lookup_type[OF original]
  show ?thesis by (simp add: renv_representative_def)
next
  case (Some y)
  then have ref: "binds x y e" unfolding binds_def .
  from heap_correspond_alias_record[OF mode heap ref] obtain R' C' where
    ref_type: "ctx_binds x (typ_and (typ_bnd R') (mut_marker C')) g" and
    loc: "ctx_binds y (typ_and (typ_bnd R') (mut_marker typ_bot)) g" .
  from ctx_binds_unique[OF original ref_type] have "R' = R" by simp
  with tyq_open_indep[OF independent tyq_var_binds[OF ref]] Some ctx_binds_lookup_type[OF loc]
  show ?thesis by (simp add: renv_representative_def)
qed

lemma normal_member_observation:
  assumes mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and original: "ctx_binds x (typ_and (typ_bnd R) (mut_marker C)) g"
    and indep: "typ_indep (avar_b 0) R"
    and lookup: "record_lookup (label_typ (typ_label_normal a)) (open_rec_typ 0 x R) =
       Some (dec_typ (typ_label_normal a) S T)"
    and low: "S = typ_bot \<or> S = T"
  shows "model_atom md g e (previous_observation md g e n) x k (dec_typ (typ_label_normal a) S T)"
proof -
  from tyq_record_lookup[OF record_alias_open[OF mode heap original indep],
      of "label_typ (typ_label_normal a)"] lookup
  have "rel_option (\<lambda>D E. tyq_typ e (typ_rcd D) (typ_rcd E))
    (Some (dec_typ (typ_label_normal a) S T)) (model_normal_decl g e x a)"
    by (simp add: model_normal_decl_def Let_def)
  then obtain D where looked: "model_normal_decl g e x a = Some D"
    and q: "tyq_typ e (typ_rcd (dec_typ (typ_label_normal a) S T)) (typ_rcd D)"
    by (cases "model_normal_decl g e x a") auto
  from q obtain B U where shape: "D = dec_typ (typ_label_normal a) B U"
    and high: "\<forall>y. tyq_typ e (open_rec_typ 0 y T) (open_rec_typ 0 y U)"
    by (cases rule: tyq_typ.cases) (auto elim!: typ_nulary.cases typ_andor.cases)
  have interval: "model_interval (previous_observation md g e n) S (\<lambda>y. open_rec_typ 0 y U) T"
  proof (cases n)
    case 0
    then show ?thesis by (simp add: previous_observation_def)
  next
    case (Suc j)
    have equiv: "observes md g e j p b (open_rec_typ 0 y T) =
      observes md g e j p b (open_rec_typ 0 y U)" for p b y
      using observes_tyq[OF heap high[rule_format, of y], of j] by blast
    show ?thesis using Suc low
      by (auto simp: previous_observation_def equiv observes_top_bottom)
  qed
  show ?thesis using looked shape interval by simp
qed

lemma record_member_observation:
  assumes mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and original: "ctx_binds x (typ_and (typ_bnd R) (mut_marker C)) g"
    and indep: "typ_indep (avar_b 0) R"
    and entry: "record_lookup (dec_label D) (open_rec_typ 0 x R) = Some D"
    and member: "record_dec D"
  shows "model_atom md g e (previous_observation md g e n) x k D"
  using member entry
  apply (cases rule: record_dec.cases)
  apply (auto simp: ctx_binds_lookup_type[OF original] intro: subtyp_refl method_contract_refl)
  subgoal premises p for a t
    using normal_member_observation[OF mode heap original indep p(1) disjI2[OF refl],
        where n=n and k=k] p(3) by simp
  subgoal premises p for a t
    using normal_member_observation[OF mode heap original indep p(1) disjI1[OF refl],
        where n=n and k=k] p(3) by simp
  done

lemma observes_bound_variable:
  assumes mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and inert: "inert md g" and binding: "ctx_binds x T g"
  shows "observes md g e n x k T"
proof -
  obtain R C ls where T: "T = typ_and (typ_bnd R) (mut_marker C)"
    and row: "record_typ R ls" and indep: "typ_indep (avar_b 0) R"
    by (rule inert_mutability_binds[OF mode inert binding])
  from T binding have binds: "ctx_binds x (typ_and (typ_bnd R) (mut_marker C)) g" by simp
  have opened: "observes md g e n x q (open_rec_typ 0 x R)" for q
    unfolding observes_unfold[of md g e n]
  proof (rule record_observation_intro[OF record_typ_open[OF row]])
    fix a D
    assume entry: "record_lookup a (open_rec_typ 0 x R) = Some D"
    from record_typ_open[OF row] entry have dec: "record_dec D" by (rule record_lookup_record_dec)
    have label: "dec_label D = a" by (rule record_lookup_dec_label[OF entry])
    show "model_atom md g e (previous_observation md g e n) x q D"
      by (rule record_member_observation[OF mode heap binds indep _ dec]) (simp add: label entry)
  qed
  have cap: "observes md g e n x k (mut_marker C)"
    unfolding observes_unfold[of md g e n] observation_constructors
    by (cases n) (auto simp: previous_observation_def ctx_binds_lookup_type[OF binds]
        model_cap_interval_def observes_top_bottom intro: subtyp_refl subtyp_bot)
  from opened cap show ?thesis by (simp add: T observes_lattice)
qed

lemma inert_field_bounds:
  assumes mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h" and inert: "inert md g"
    and binding: "ctx_binds x (typ_and (typ_bnd R) (mut_marker C)) g"
    and view: "ty_var md g objctx_empty e x (typ_rcd (dec_fld a S U))"
  shows "\<exists>A B. record_lookup (label_fld a) (open_rec_typ 0 x R) = Some (dec_fld a A B)
    \<and> subtyp md g objctx_empty e S A \<and> subtyp md g objctx_empty e B U"
proof -
  have sound: "ty_var md g objctx_empty e x (typ_rcd (dec_fld a S U)) \<longrightarrow>
    md = md \<longrightarrow> g = g \<longrightarrow> e = e \<longrightarrow>
    (\<forall>n k. observes md g e n x k (typ_rcd (dec_fld a S U)))"
    by (rule observes_induction[OF mode heap, THEN conjunct1])
       (rule observes_bound_variable[OF mode heap inert])
  with view have "observes md g e 0 x False (typ_rcd (dec_fld a S U))" by blast
  then show ?thesis by (simp add: observation_constructors ctx_binds_lookup_type[OF binding])
qed

lemma inert_same_field:
  assumes mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h" and inert: "inert md g"
    and binding: "ctx_binds x (typ_and (typ_bnd R) (mut_marker C)) g"
    and write_view: "ty_var md g objctx_empty e x (typ_rcd (dec_fld a S U))"
    and read_view: "ty_var md g objctx_empty e x (typ_rcd (dec_fld a S' U'))"
  shows "subtyp md g objctx_empty e S U'"
proof -
  obtain A B where field: "record_lookup (label_fld a) (open_rec_typ 0 x R) = Some (dec_fld a A B)"
    and input: "subtyp md g objctx_empty e S A"
    using inert_field_bounds[OF mode heap inert binding write_view] by blast
  have target_upper: "subtyp md g objctx_empty e B U'"
    using inert_field_bounds[OF mode heap inert binding read_view] field by auto
  from inert_mutability_binds[OF mode inert binding] obtain ls where "record_typ R ls" by auto
  from record_lookup_record_dec[OF record_typ_open[OF this] field] have "A = B"
    by (cases rule: record_dec.cases) auto
  with input target_upper show ?thesis by (meson subtyp_trans)
qed

lemma inert_mut_marker_bounds:
  assumes mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h" and inert: "inert md g"
    and binding: "ctx_binds x (typ_and (typ_bnd R) (mut_marker C)) g"
    and marker: "ty_var md g objctx_empty e x (mut_marker U)"
  shows "\<forall>y. subtyp md g objctx_empty e (open_rec_typ 0 y C) (open_rec_typ 0 y U)"
proof -
  have sound: "ty_var md g objctx_empty e x (mut_marker U) \<longrightarrow>
    md = md \<longrightarrow> g = g \<longrightarrow> e = e \<longrightarrow>
    (\<forall>n k. observes md g e n x k (mut_marker U))"
    by (rule observes_induction[OF mode heap, THEN conjunct1])
       (rule observes_bound_variable[OF mode heap inert])
  with marker have "observes md g e 0 x True (mut_marker U)" by blast
  then show ?thesis
    by (simp add: observation_constructors model_cap_interval_def ctx_binds_lookup_type[OF binding])
qed

lemma typed_mut_reach_before_write:
  assumes mode: "mode_has_mutability' md"
    and inert: "inert md g" and heap: "heap_correspond md g e h"
    and wt: "ty_trm md g objctx_empty e (trm_write (avar_f w) l (avar_f v)) T"
    and recv: "binds w x e" and value_binding: "binds v z e"
    and update: "heap_update h x l z h'"
    and reach: "mut_reach md g (config_mk (trm_var (avar_f v)) fs h' e lv') y"
  shows "mut_reach md g (config_mk (trm_write (avar_f w) l (avar_f v)) fs h e lv) y"
proof (rule mut_reach_before_write[OF update value_binding _ reach])
  assume want: "ty_trm md g objctx_empty e (trm_var (avar_f x))
    (typ_rcd (dec_fld l typ_bot (mut_marker typ_bot)))"
  from write_typing_field[OF wt] obtain A B where old:
    "ty_trm md g objctx_empty e (trm_var (avar_f w)) (typ_rcd (dec_fld l A B))"
    and value_type: "ty_trm md g objctx_empty e (trm_var (avar_f v)) A" by blast
  have loc_type: "ty_var md g objctx_empty e x (typ_rcd (dec_fld l A B))"
    by (rule heap_alias_ty_var[OF mode heap recv variable_term_ty_var[OF old]])
  from heap_correspond_alias_record[OF mode heap recv] obtain R C where
    loc: "ctx_binds x (typ_and (typ_bnd R) (mut_marker typ_bot)) g" by blast
  have widen: "subtyp md g objctx_empty e A (mut_marker typ_bot)"
    by (rule inert_same_field[OF mode heap inert loc loc_type variable_term_ty_var[OF want]])
  show "ty_trm md g objctx_empty e (trm_var (avar_f v)) (mut_marker typ_bot)"
    by (rule ty_trm_sub[OF value_type widen])
qed

lemma defs_update_typing:
  assumes "defs_update ds a z ds'"
    and "ty_defs md g go e ds T"
    and "\<And>D. record_lookup (label_fld a) T = Some D \<Longrightarrow>
      ty_def md g go e (def_fld a (avar_f z)) D"
  shows "ty_defs md g go e ds' T"
  using assms
proof (induction arbitrary: T rule: defs_update.induct)
  case (1 ds a t z)
  from "1.prems"(1) show ?case
    using "1.prems"(2) by (cases rule: ty_defs.cases)
      (auto simp: typed_def_label intro: ty_defs_one ty_defs_cons)
next
  case (2 ds a z ds' d)
  from "2.hyps"(1) have nonempty: "ds \<noteq> defs_nil"
    by (cases rule: defs_update.cases) auto
  from "2.prems"(1) obtain V D where T: "T = typ_and V (typ_rcd D)" and
    rest: "ty_defs md g go e ds V" and one: "ty_def md g go e d D" and
    missing: "defs_hasnt ds (def_label d)"
    using nonempty by (cases rule: ty_defs.cases) auto
  have rest': "ty_defs md g go e ds' V"
  proof (rule "2.IH"[OF rest])
    fix E
    assume "record_lookup (label_fld a) V = Some E"
    with T "2.hyps"(2) typed_def_label[OF one] have "record_lookup (label_fld a) T = Some E"
      by simp
    then show "ty_def md g go e (def_fld a (avar_f z)) E" by (rule "2.prems"(2))
  qed
  have missing': "defs_hasnt ds' (def_label d)"
    using get_def_after_update[OF "2.hyps"(1), of "def_label d"] missing "2.hyps"(2)
    by (simp add: defs_hasnt_def)
  show ?case unfolding T by (rule ty_defs_cons[OF rest' one missing'])
qed

inductive_cases defs_varkinds_cons_cases: "defs_varkinds g (defs_cons ds d)"

lemma defs_update_varkinds:
  "defs_update ds a z ds' \<Longrightarrow> defs_varkinds g ds \<Longrightarrow>
    ctx_k g z v_loc \<Longrightarrow> defs_varkinds g ds'"
  by (induction rule: defs_update.induct)
    (auto elim!: defs_varkinds_cons_cases intro: defs_varkinds.intros def_varkinds.intros)

lemma heap_closed_members:
  "heap_closed h \<longleftrightarrow> (\<forall>x i. (x,i) \<in> set h \<longrightarrow> rd_closed item_open i)"
proof (induction h)
  case Nil
  then show ?case by (simp add: heap_closed.intros)
next
  case (Cons p h)
  obtain x i where p: "p = (x,i)" by (cases p)
  show ?case unfolding p
  proof
    assume "heap_closed ((x,i)#h)"
    then show "\<forall>y j. (y,j) \<in> set ((x,i)#h) \<longrightarrow> rd_closed item_open j"
      using Cons.IH by (cases rule: heap_closed.cases) auto
  next
    assume "\<forall>y j. (y,j) \<in> set ((x,i)#h) \<longrightarrow> rd_closed item_open j"
    then show "heap_closed ((x,i)#h)" using Cons.IH by (auto intro: heap_closed.intros)
  qed
qed

lemma defs_update_closed:
  "defs_update ds a z ds' \<Longrightarrow> rd_closed open_rec_defs ds \<Longrightarrow> rd_closed open_rec_defs ds'"
  by (induction rule: defs_update.induct) (auto simp: rd_closed_def)

lemma heap_update_closed:
  assumes update: "heap_update h x a z h'" and closed: "heap_closed h"
  shows "heap_closed h'"
proof -
  from update obtain ds ds' where old: "binds x (item_obj ds) h" and
    change: "defs_update ds a z ds'" and new: "binds x (item_obj ds') h'"
    and distinct: "distinct (map fst h')" unfolding heap_update_def by blast
  have old_closed: "binds p i h \<Longrightarrow> rd_closed item_open i" for p i
    using closed by (auto simp: heap_closed_members binds_def dest: map_of_SomeD)
  from old_closed[OF old] have "rd_closed open_rec_defs ds" by (simp add: rd_closed_def)
  then have updated_closed: "rd_closed item_open (item_obj ds')"
    using defs_update_closed[OF change] by (auto simp: rd_closed_def)
  show ?thesis unfolding heap_closed_members
  proof (intro allI impI)
    fix p i
    assume "(p,i) \<in> set h'"
    then have binds': "binds p i h'" using distinct by (simp add: binds_def)
    show "rd_closed item_open i"
    proof (cases "p = x")
      case True
      with binds' new have "i = item_obj ds'" by (simp add: binds_def)
      with updated_closed show ?thesis by simp
    next
      case False
      from heap_update_other_binding[OF update False binds'] show ?thesis by (rule old_closed)
    qed
  qed
qed

lemma heap_correspond_update:
  assumes old: "heap_correspond md g e h" and update: "heap_update h x a z h'"
     and new_item: "ty_item_s md g e h' x"
  shows "heap_correspond md g e h'"
proof -
  have same: "dom_env h' = dom_env h" and distinct: "distinct (map fst h')"
    and keep: "\<And>p i. p \<noteq> x \<Longrightarrow> binds p i h \<Longrightarrow> binds p i h'"
    using update unfolding heap_update_def by auto
  have items: "ty_item_s md g e h' p" if "p |\<in>| dom_env h'" for p
  proof (cases "p = x")
    case True
    with new_item show ?thesis by simp
  next
    case False
    have "ty_item_s md g e h p" using old same that unfolding heap_correspond_def by blast
    then show ?thesis by (cases rule: ty_item_s.cases)
      (auto intro: ty_item_s.intros keep[OF False])
  qed
  show ?thesis using old same distinct items unfolding heap_correspond_def by simp
qed


lemma ctx_kdom_kind:
  assumes "ctx_weakens g" "ctx_ok g" "x |\<in>| ctx_kdom k g"
  shows "ctx_k g x k"
  using assms
proof (induction rule: ctx_weakens.induct)
  case 1
  then show ?case by simp
next
  case (2 g y j T)
  then have old: "ctx_ok g" and fresh: "y |\<notin>| ctx_dom g" by (auto elim: ctx_ok_push)
  show ?case
  proof (cases "x = y")
    case True
    then have "k = j" using "2.prems"(2) fresh ctx_kdom_subset_dom by (auto split: if_splits)
    with True show ?thesis by (auto simp: ctx_k_def intro: ctx_binds_k_after.intros(1))
  next
    case False
    then have "x |\<in>| ctx_kdom k g" using "2.prems"(2) by (auto split: if_splits)
    from "2.IH"[OF old] this obtain U tail where "ctx_binds_k_after x k U g tail"
      unfolding ctx_k_def by blast
    from ctx_binds_k_after.intros(2)[OF False this] show ?thesis unfolding ctx_k_def by blast
  qed
qed

lemma heap_correspond_alias_kind:
  assumes "heap_correspond md g e h" "binds v z e"
  shows "ctx_k g z v_loc"
proof -
  from assms(1) have corr: "renv_corr md g e" and g: "ctx_weakens g" "ctx_ok g"
    by (simp_all add: heap_correspond_def)
  from renv_corr_binding[OF corr assms(2)] obtain Tv Tz m t where
    ref: "ctx_binds_k_after v v_ref Tv g m" and loc: "ctx_binds_k_after z v_loc Tz m t"
    by blast
  show ?thesis by (rule ctx_kdom_kind[OF g ctx_after_kdom_mono[OF ref ctx_after_kdom[OF loc]]])
qed

lemma write_typing_preserved:
  assumes mode: "mode_has_mutability' md"
    and inv: "inert md g" and heap: "heap_correspond md g e h"
    and typing: "ty_trm md g objctx_empty e (trm_write (avar_f w) a (avar_f v)) U"
    and recv: "binds w x e" and assigned: "binds v z e"
    and update: "heap_update h x a z h'"
  shows "ty_trm md g objctx_empty e (trm_var (avar_f v)) U" "heap_correspond md g e h'"
proof -
  from write_typing_field[OF typing] obtain S B where
    w: "ty_trm md g objctx_empty e (trm_var (avar_f w)) (typ_rcd (dec_fld a S B))"
    and v: "ty_trm md g objctx_empty e (trm_var (avar_f v)) S"
    and result: "subtyp md g objctx_empty e B U" by blast
  have x: "ty_var md g objctx_empty e x (typ_rcd (dec_fld a S B))"
    by (rule heap_alias_ty_var[OF mode heap recv variable_term_ty_var[OF w]])
  from heap_correspond_alias_record[OF mode heap recv] obtain R C where bind:
    "ctx_binds x (typ_and (typ_bnd R) (mut_marker typ_bot)) g" by blast
  have "subtyp md g objctx_empty e S B" by (rule inert_same_field[OF mode heap inv bind x x])
  then have trm': "ty_trm md g objctx_empty e (trm_var (avar_f v)) U"
    using result v by (meson subtyp_trans ty_trm_sub)

  from update obtain ds ds' where old: "binds x (item_obj ds) h" and
    change: "defs_update ds a z ds'" and new: "binds x (item_obj ds') h'"
    unfolding heap_update_def by blast
  have item: "ty_item_s md g e h x" using heap binds_in_dom_env[OF old]
    by (auto simp: heap_correspond_def)
  from item obtain R' C' where bind': "ctx_binds x (typ_and (typ_bnd R') C') g"
    and ds: "ty_defs md g (objctx_heap x R') e ds (open_rec_typ 0 x R')"
    and kinds: "defs_varkinds g ds"
    using old by (cases rule: ty_item_s.cases) (auto simp: binds_def)
  from ctx_binds_unique[OF bind bind'] have eq: "R' = R" by simp
  from inert_field_bounds[OF mode heap inv bind x] obtain A D where field:
    "record_lookup (label_fld a) (open_rec_typ 0 x R) = Some (dec_fld a A D)"
    and input: "subtyp md g objctx_empty e S A" by blast
  from inert_mutability_binds[OF mode inv bind] obtain ls where "record_typ R ls" by blast
  from record_lookup_record_dec[OF record_typ_open[OF this] field] have "D = A"
    by (cases rule: record_dec.cases) auto
  with field have lookup: "record_lookup (label_fld a) (open_rec_typ 0 x R) = Some (dec_fld a A A)"
    by simp
  have z: "ty_var md g objctx_empty e z A"
    by (rule heap_alias_ty_var[OF mode heap assigned ty_var_sub[OF variable_term_ty_var[OF v] input]])
  have "ctx_weakens g" using heap by (simp add: heap_correspond_def)
  moreover from heap_correspond_alias_record[OF mode heap assigned] obtain P K where
    "ctx_binds z (typ_and (typ_bnd P) (mut_marker typ_bot)) g" by blast
  ultimately have vis: "ctx_vis g z" by (rule ctx_binds_visible[rotated])
  have ds': "ty_defs md g (objctx_heap x R) e ds' (open_rec_typ 0 x R)"
  proof (rule defs_update_typing[OF change])
    show "ty_defs md g (objctx_heap x R) e ds (open_rec_typ 0 x R)" using ds eq by simp
    fix F
    assume "record_lookup (label_fld a) (open_rec_typ 0 x R) = Some F"
    with lookup have "F = dec_fld a A A" by simp
    with vis z show "ty_def md g (objctx_heap x R) e (def_fld a (avar_f z)) F"
      by (auto intro: ty_def_fld)
  qed
  have kinds': "defs_varkinds g ds'"
    by (rule defs_update_varkinds[OF change kinds heap_correspond_alias_kind[OF heap assigned]])
  have heap': "heap_correspond md g e h'"
    by (rule heap_correspond_update[OF heap update ty_item_s.intros(2)[OF bind new ds' kinds']])

  from trm' show "ty_trm md g objctx_empty e (trm_var (avar_f v)) U" .
  from heap' show "heap_correspond md g e h'" .
qed

lemma ty_config_write:
  assumes mode: "mode_has_mutability' md"
    and typed: "ty_config md g (config_mk (trm_write (avar_f w) a (avar_f v)) fs h e lv) T"
    and recv: "binds w x e" and assigned: "binds v z e"
    and update: "heap_update h x a z h'"
  shows "ty_config md g (config_mk (trm_var (avar_f v)) fs h' e
    (fv_config (config_mk (trm_write (avar_f w) a (avar_f v)) fs h e lv))) T"
proof -
  let ?old = "config_mk (trm_write (avar_f w) a (avar_f v)) fs h e lv"
  let ?new = "config_mk (trm_var (avar_f v)) fs h' e (fv_config ?old)"
  from typed obtain U where inv: "inert md g" and heap: "heap_correspond md g e h"
    and stack: "ty_stack md g e U fs T"
    and stack_k: "all_tfree_k tfree_stack g fs v_ref"
    and trm_k: "all_tfree_k tfree_trm g (trm_write (avar_f w) a (avar_f v)) v_ref"
    and typing: "ty_trm md g objctx_empty e (trm_write (avar_f w) a (avar_f v)) U"
    and dom: "ctx_dom g |\<subseteq>| fv_config ?old"
    and tys: "ctx_collect_values fv_typ g |\<subseteq>| fv_config ?old"
    and ret: "fv_typ T |\<subseteq>| fv_config ?old"
    and live: "\<exists>x. x |\<in>| lv" and seal: "\<forall>x. ctx_seal_rec 0 x g = g"
    and closed: "config_closed ?old" "rd_closed open_rec_typ T"
    by (cases rule: ty_config.cases) auto
  from write_typing_preserved[OF mode inv heap typing recv assigned update]
  have trm': "ty_trm md g objctx_empty e (trm_var (avar_f v)) U"
    and heap': "heap_correspond md g e h'" by simp_all

  have trm_k': "all_tfree_k tfree_trm g (trm_var (avar_f v)) v_ref"
    using trm_k by (auto simp: all_tfree_k_def elim!: tfree_trm_shape intro: tfree_trm_write_r)
  from closed(1) have "rd_closed stack_open fs" "heap_closed h"
    by (auto elim: config_closed.cases)
  then have closed': "config_closed ?new"
    by (intro config_closed.intros) (auto simp: rd_closed_def intro: heap_update_closed[OF update])
  have fv: "fv_config ?old |\<subseteq>| fv_config ?new" by auto
  have live': "\<exists>x. x |\<in>| fv_config ?old" using live by auto
  show ?thesis
    by (rule ty_config.intros[OF inv heap' stack stack_k trm' trm_k' refl
      order_trans[OF dom fv] order_trans[OF tys fv] order_trans[OF ret fv]
      live' seal closed' closed(2)])
qed


lemma read_type_renaming:
  assumes fresh: "v |\<notin>| ctx_dom g" "v |\<notin>| ctx_collect_values fv_typ g"
    "v |\<notin>| dom_env e" "v |\<notin>| fv_values (\<lambda>x. {|x|}) e"
    and loc: "ctx_binds z (typ_and (typ_bnd R) (mut_marker typ_bot)) g"
    and record_fresh: "v |\<notin>| fv_typ R"
  shows "type_renaming md (id(v := z)) (ctx_push g v v_ref (typ_and (typ_bnd R) (mut_marker C)))
    ((v,z)#e) g e"
proof -
  let ?f = "id(v := z)"
  let ?S = "typ_and (typ_bnd R) (mut_marker C)"
  have support: "\<forall>x. x |\<notin>| {|v|} \<longrightarrow> ?f x = x" by simp
  from loc fresh ctx_binds_dom have "v \<noteq> z" by blast
  then have eqenv: "renv_renames ?f ((v,z)#e) e"
    using fresh(3,4) by (auto simp: renv_renames_def binds_def split: if_splits
      intro: tyq_var_refl tyq_var_binds dest: renv_names_bound[unfolded binds_def])
  have subcap: "subtyp md g objctx_empty e (mut_marker typ_bot) (mut_marker (rename_typ ?f C))"
    by (intro subtyp_mut_marker) (simp add: subtyp_bot)
  have widen: "subtyp md g objctx_empty e (typ_and (typ_bnd R) (mut_marker typ_bot))
    (typ_and (typ_bnd R) (mut_marker (rename_typ ?f C)))"
    by (rule subtyp_and2[OF subtyp_and11 subtyp_trans[OF subtyp_and12 subcap]])
  have new: "ty_var md g objctx_empty e (?f v) (rename_typ ?f ?S)"
    using ty_var_sub[OF ty_var_var[OF loc] widen] record_fresh by (simp add: rename_type_upd)
  have old: "ty_var md g objctx_empty e (?f w) (rename_typ ?f T)"
    if "ctx_binds w T g" for w T
  proof -
    from ctx_binds_dom[OF that] fresh(1) have "w \<noteq> v" by blast
    moreover from ctx_binds_type_names[OF that] fresh(2) have "v |\<notin>| fv_typ T" by auto
    ultimately show ?thesis using ty_var_var[OF that] by (simp add: rename_type_upd)
  qed
  have "ty_var md g objctx_empty e (?f w) (rename_typ ?f T)"
    if "ctx_binds w T (ctx_push g v v_ref ?S)" for w T
    using that by (cases rule: ctx_binds_push_cases) (insert new old[of w T], auto)
  with support eqenv show ?thesis unfolding type_renaming_def by blast
qed


lemma ty_var_has_binding:
  "ty_var md g go e x T \<Longrightarrow> \<exists>S. ctx_binds x S g"
  by (induction rule: ty_var_subtyp_ty_incap.inducts(1)) auto

lemma renamed_variable_term:
  assumes "type_renaming md f g e g' e'" "ctx_weakens g'"
    and "ty_trm md g objctx_empty e (trm_var (avar_f w)) T"
  shows "ty_trm md g' objctx_empty e' (trm_var (avar_f (f w))) (rename_typ f T)"
proof -
  from ty_var_rename[OF assms(3)[THEN variable_term_ty_var] assms(1)]
  have type: "ty_var md g' objctx_empty e' (f w) (rename_typ f T)" .
  then obtain U where "ctx_binds (f w) U g'" using ty_var_has_binding by blast
  from ctx_binds_visible[OF this assms(2)] type show ?thesis by (auto intro: ty_trm_var)
qed

lemma mut_reach_before_extended_read:
  assumes heap: "heap_correspond md g e h" and inert: "inert md g"
    and dom: "ctx_dom g |\<subseteq>| fv_config (config_mk (trm_read (avar_f w) a) fs h e lv)"
    and types: "ctx_collect_values fv_typ g |\<subseteq>| fv_config (config_mk (trm_read (avar_f w) a) fs h e lv)"
    and fresh: "fresh_in_config [v] (config_mk (trm_read (avar_f w) a) fs h e lv)"
    and receiver: "binds w x e" and object: "binds x (item_obj ds) h"
    and field: "defs_has ds (def_fld a (avar_f z))"
    and loc: "ctx_binds z (typ_and (typ_bnd R) (mut_marker typ_bot)) g"
    and extension: "g' = ctx_push g v v_ref (typ_and (typ_bnd R) (mut_marker C))"
    and new_ref: "ty_trm md g' objctx_empty ((v,z)#e) (trm_var (avar_f v))
      (mut_marker typ_bot) \<Longrightarrow>
      ty_trm md g objctx_empty e (trm_var (avar_f w)) (mut_marker typ_bot) \<and>
      ty_trm md g objctx_empty e (trm_var (avar_f x))
        (typ_rcd (dec_fld a typ_bot (mut_marker typ_bot)))"
    and reach: "mut_reach md g' (config_mk (trm_var (avar_f v)) fs h ((v,z)#e) lv') y"
  shows "mut_reach md g (config_mk (trm_read (avar_f w) a) fs h e lv) y"
proof -
  let ?c = "config_mk (trm_read (avar_f w) a) fs h e lv"
  have weakens: "ctx_weakens g" using heap by (simp add: heap_correspond_def)
  have v: "v |\<notin>| fv_config ?c" using fresh by (simp add: fresh_in_config_def)
  with dom types have vf: "v |\<notin>| ctx_dom g" "v |\<notin>| ctx_collect_values fv_typ g"
    "v |\<notin>| dom_env e" "v |\<notin>| fv_values (\<lambda>x. {|x|}) e" by auto
  from ctx_binds_type_names[OF loc] vf have "v |\<notin>| fv_typ R" by auto
  from read_type_renaming[OF vf loc this] extension have map:
    "type_renaming md (id(v := z)) g' ((v,z)#e) g e" by simp
  show ?thesis
  proof (rule mut_reach_before_read[OF inert receiver object field new_ref _ _ reach])
    fix b
    assume neq: "b \<noteq> v"
      and b: "ty_trm md g' objctx_empty ((v,z)#e) (trm_var (avar_f b)) (mut_marker typ_bot)"
    from renamed_variable_term[OF map weakens b] neq show
      "ty_trm md g objctx_empty e (trm_var (avar_f b)) (mut_marker typ_bot)" by simp
  next
    fix b bs l
    assume b: "binds b (item_obj bs) h"
      and bf: "ty_trm md g' objctx_empty ((v,z)#e) (trm_var (avar_f b))
        (typ_rcd (dec_fld l typ_bot (mut_marker typ_bot)))"
    from binds_in_dom_env[OF b] v have "b \<noteq> v" by auto
    from renamed_variable_term[OF map weakens bf] this show
      "ty_trm md g objctx_empty e (trm_var (avar_f b)) (typ_rcd (dec_fld l typ_bot (mut_marker typ_bot)))"
      by simp
  qed
qed


lemma lookup_ctx_type_binds:
  "lookup_ctx_type x g = Some T \<Longrightarrow> ctx_binds x T g"
  by (induction g) (auto intro: ctx_binds.intros split: if_splits)

lemma record_lookup_subtyp:
  "record_lookup a T = Some D \<Longrightarrow> subtyp md g objctx_empty e T (typ_rcd D)"
  by (induction T) (auto split: if_splits option.splits
      intro: subtyp_refl subtyp_trans[OF subtyp_and11] subtyp_trans[OF subtyp_and12])

lemma model_cap_select_upper:
  assumes inert: "inert md g" and mode: "mode_has_mutability' md"
  shows "subtyp md g objctx_empty e (typ_sel (avar_f x) (typ_label_refcap a) (avar_f y))
    (open_rec_typ 0 y (model_cap (lookup_ctx_type x g)))"
proof (cases "lookup_ctx_type x g")
  case None
  then show ?thesis by (simp add: subtyp_top)
next
  case (Some T)
  from lookup_ctx_type_binds[OF Some] have x: "ctx_binds x T g" .
  from inert_mutability_binds[OF mode inert x] obtain R C where T: "T = typ_and (typ_bnd R) (mut_marker C)" by blast
  from ty_var_sub[OF ty_var_var[OF x], unfolded T, OF subtyp_and12]
  have "ty_var md g objctx_empty e x (mut_marker C)" .
  moreover have "a = typ_refcap_mutability" by (cases a) simp
  ultimately show ?thesis using Some T by (simp add: subtyp_sel1)
qed

lemma model_normal_select_upper:
  assumes inert: "inert md g" and mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and decl: "model_normal_decl g e x a = Some (dec_typ (typ_label_normal a) S T)"
  shows "subtyp md g objctx_empty e (typ_sel (avar_f x) (typ_label_normal a) (avar_f y)) (open_rec_typ 0 y T)"
proof -
  let ?p = "renv_representative e x"
  let ?Q = "typ_sel (avar_f x) (typ_label_normal a) (avar_f y)"
  from decl obtain V where bound: "lookup_ctx_type ?p g = Some V"
    by (cases "lookup_ctx_type ?p g") (auto simp: model_normal_decl_def)
  from lookup_ctx_type_binds[OF bound] have p: "ctx_binds ?p V g" .
  from inert_mutability_binds[OF mode inert p] obtain R C where V: "V = typ_and (typ_bnd R) (mut_marker C)"
    and indep: "typ_indep (avar_b 0) R" by blast
  from decl bound V have looked: "record_lookup (label_typ (typ_label_normal a)) (open_rec_typ 0 ?p R)
     = Some (dec_typ (typ_label_normal a) S T)"
    by (simp add: model_normal_decl_def)
  have ty: "ty_var md g objctx_empty e ?p (typ_rcd (dec_typ (typ_label_normal a) S T))"
  proof -
    from ty_var_sub[OF ty_var_var[OF p], unfolded V, OF subtyp_and11] indep
    have "ty_var md g objctx_empty e ?p (open_rec_typ 0 ?p R)" by (rule ty_rec_elim)
    then show ?thesis by (rule ty_var_sub[OF _ record_lookup_subtyp[OF looked]])
  qed
  have eq: "tyq_var e x ?p"
    unfolding renv_representative_def by (cases "map_of e x") (auto intro: tyq_var_refl tyq_var_binds simp: binds_def)
  have initial: "subtyp md g objctx_empty e ?Q (typ_sel (avar_f ?p) (typ_label_normal a) (avar_f y))"
    by (rule subtyp_tyq[OF tyq_typ_sel_normal[OF eq]])
  show ?thesis by (rule subtyp_trans[OF initial subtyp_sel1[OF ty]])
qed

lemma model_select_upper:
  assumes inert: "inert md g" and mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and p: "model_projection g e x a y = Some T"
  shows "subtyp md g objctx_empty e (typ_sel x a y) T"
  using p
proof (cases x; cases y)
  fix u v
  assume X: "x = avar_f u" and Y: "y = avar_f v"
  show ?thesis
  proof (cases a)
    case (typ_label_refcap b)
    have "subtyp md g objctx_empty e (typ_sel (avar_f u) (typ_label_refcap b) (avar_f v))
      (open_rec_typ 0 v (model_cap (lookup_ctx_type u g)))" by (rule model_cap_select_upper[OF inert mode])
    with p X Y typ_label_refcap show ?thesis by simp
  next
    case (typ_label_normal b)
    with p X Y obtain l S U where decl: "model_normal_decl g e u b = Some (dec_typ l S U)"
      and T: "T = open_rec_typ 0 v U"
      by (auto split: option.splits dec.splits)
    from record_lookup_dec_label[OF decl[unfolded model_normal_decl_def Let_def]]
    have "dec_label (dec_typ l S U) = label_typ (typ_label_normal b)" .
    with decl have "model_normal_decl g e u b = Some (dec_typ (typ_label_normal b) S U)" by simp
    from model_normal_select_upper[OF inert mode heap this, where y=v]
    show ?thesis using X Y T typ_label_normal by simp
  qed
qed auto

fun subtype_leaf where
  "subtype_leaf (typ_and _ _) = False"
| "subtype_leaf (typ_or _ _) = False"
| "subtype_leaf (typ_sel _ _ _) = False"
| "subtype_leaf typ_bot = False"
| "subtype_leaf _ = True"

definition proper_subtype_filter where
  "proper_subtype_filter md g e F \<longleftrightarrow>
    typ_top \<in> F \<and> typ_bot \<notin> F \<and>
    (\<forall>A B. A \<in> F \<longrightarrow> B \<in> F \<longrightarrow> typ_and A B \<in> F) \<and>
    (\<forall>A B. subtyp md g objctx_empty e A B \<longrightarrow> A \<in> F \<longrightarrow> B \<in> F)"

definition prime_subtype_filter where
  "prime_subtype_filter md g e F \<longleftrightarrow>
    proper_subtype_filter md g e F \<and> (\<forall>A B. typ_or A B \<in> F \<longrightarrow> A \<in> F \<or> B \<in> F)"

lemma prime_subtype_filter_rules:
  assumes "prime_subtype_filter md g e F"
  shows "typ_top \<in> F" "typ_bot \<notin> F"
    "typ_and A B \<in> F \<longleftrightarrow> A \<in> F \<and> B \<in> F"
    "typ_or A B \<in> F \<longleftrightarrow> A \<in> F \<or> B \<in> F"
    "subtyp md g objctx_empty e A B \<Longrightarrow> A \<in> F \<Longrightarrow> B \<in> F"
proof -
  from assms have proper: "proper_subtype_filter md g e F"
    and sum: "\<And>A B. typ_or A B \<in> F \<Longrightarrow> A \<in> F \<or> B \<in> F"
    unfolding prime_subtype_filter_def by blast+
  from proper show "typ_top \<in> F" "typ_bot \<notin> F"
    "subtyp md g objctx_empty e A B \<Longrightarrow> A \<in> F \<Longrightarrow> B \<in> F"
    unfolding proper_subtype_filter_def by blast+
  have up: "A \<in> F \<Longrightarrow> B \<in> F" if "subtyp md g objctx_empty e A B" for A B
    using proper that unfolding proper_subtype_filter_def by blast
  show "typ_and A B \<in> F \<longleftrightarrow> A \<in> F \<and> B \<in> F"
  proof
    assume "typ_and A B \<in> F"
    from up[OF subtyp_and11 this] up[OF subtyp_and12 this] show "A \<in> F \<and> B \<in> F" by simp
  next
    from proper show "A \<in> F \<and> B \<in> F \<Longrightarrow> typ_and A B \<in> F"
      unfolding proper_subtype_filter_def by blast
  qed
  show "typ_or A B \<in> F \<longleftrightarrow> A \<in> F \<or> B \<in> F"
  proof (rule iffI, rule sum)
    assume "A \<in> F \<or> B \<in> F"
    then show "typ_or A B \<in> F" using up[OF subtyp_or11, of A B] up[OF subtyp_or12, of B A] by blast
  qed
qed

lemma subtype_filter_extension:
  assumes proper: "proper_subtype_filter md g e F"
    and exclude: "\<And>S. S \<in> F \<Longrightarrow> \<not> subtyp md g objctx_empty e (typ_and S A) typ_bot"
  defines "G \<equiv> {T. \<exists>S\<in>F. subtyp md g objctx_empty e (typ_and S A) T}"
  shows "proper_subtype_filter md g e G" "F \<subseteq> G" "A \<in> G"
proof -
  have top: "typ_top \<in> F" and closed: "\<And>S T. S \<in> F \<Longrightarrow> T \<in> F \<Longrightarrow> typ_and S T \<in> F"
    using proper unfolding proper_subtype_filter_def by blast+
  show incl: "F \<subseteq> G" unfolding G_def by (auto intro: subtyp_and11)
  have "subtyp md g objctx_empty e (typ_and typ_top A) A" by (rule subtyp_and12)
  with top show "A \<in> G" unfolding G_def by blast
  have closed_G: "typ_and U V \<in> G" if "U \<in> G" "V \<in> G" for U V
  proof -
    from that obtain S T where ST: "S \<in> F" "T \<in> F" and
      U: "subtyp md g objctx_empty e (typ_and S A) U" and
      V: "subtyp md g objctx_empty e (typ_and T A) V" unfolding G_def by blast
    have fro: "subtyp md g objctx_empty e (typ_and (typ_and S T) A) (typ_and U V)"
    proof (rule subtyp_and2)
      have "subtyp md g objctx_empty e (typ_and (typ_and S T) A) (typ_and S A)"
        by (intro subtyp_and2 subtyp_and12 subtyp_trans[OF subtyp_and11 subtyp_and11])
      then show "subtyp md g objctx_empty e (typ_and (typ_and S T) A) U" by (rule subtyp_trans[OF _ U])
    next
      have "subtyp md g objctx_empty e (typ_and (typ_and S T) A) (typ_and T A)"
        by (intro subtyp_and2 subtyp_and12 subtyp_trans[OF subtyp_and11 subtyp_and12])
      then show "subtyp md g objctx_empty e (typ_and (typ_and S T) A) V" by (rule subtyp_trans[OF _ V])
    qed
    from closed[OF ST] fro show ?thesis unfolding G_def by blast
  qed
  have "typ_top \<in> G" using incl top by blast
  moreover have "typ_bot \<notin> G" unfolding G_def using exclude by blast
  moreover have "V \<in> G" if "U \<in> G" "subtyp md g objctx_empty e U V" for U V
  proof -
    from that(1) obtain S where "S \<in> F" and "subtyp md g objctx_empty e (typ_and S A) U"
      unfolding G_def by blast
    from \<open>S \<in> F\<close> subtyp_trans[OF this(2) that(2)] show ?thesis unfolding G_def by blast
  qed
  ultimately show "proper_subtype_filter md g e G"
    unfolding proper_subtype_filter_def using closed_G by blast
qed

lemma prime_subtype_filter_separates:
  assumes nonempty: "\<not> subtyp md g objctx_empty e T W"
  obtains F where "prime_subtype_filter md g e F" "T \<in> F" "W \<notin> F"
proof -
  let ?P = "{F. proper_subtype_filter md g e F \<and> T \<in> F \<and> W \<notin> F}"
  let ?B = "{U. subtyp md g objctx_empty e T U}"
  have bot: "\<not> subtyp md g objctx_empty e T typ_bot" using nonempty by (meson subtyp_bot subtyp_trans)
  have base: "?B \<in> ?P"
    using nonempty bot by (auto simp: proper_subtype_filter_def intro: subtyp_top subtyp_refl subtyp_trans subtyp_and2)
  have maximal: "\<exists>F\<in>?P. \<forall>G\<in>?P. F \<subseteq> G \<longrightarrow> G = F"
  proof (rule subset_Zorn)
    fix C
    assume chain: "subset.chain ?P C"
    show "\<exists>U\<in>?P. \<forall>X\<in>C. X \<subseteq> U"
    proof (cases "C = {}")
      case True
      with base show ?thesis by blast
    next
      case False
      from chain have proper: "proper_subtype_filter md g e F" and contain: "T \<in> F"
        and omit: "W \<notin> F" if "F \<in> C" for F
        using that by (auto simp: subset_chain_def)
      have and_closed: "typ_and S U \<in> \<Union>C" if "S \<in> \<Union>C" "U \<in> \<Union>C" for S U
      proof -
        from that obtain F G where fg: "F \<in> C" "G \<in> C" "S \<in> F" "U \<in> G" by blast
        from chain fg have "F \<subseteq> G \<or> G \<subseteq> F" by (auto simp: subset_chain_def)
        with fg proper[OF fg(1)] proper[OF fg(2)] show ?thesis
          unfolding proper_subtype_filter_def by blast
      qed
      have "proper_subtype_filter md g e (\<Union>C)"
        using False proper and_closed unfolding proper_subtype_filter_def by blast
      moreover have "T \<in> \<Union>C" using contain False by blast
      moreover have "W \<notin> \<Union>C" using omit by blast
      ultimately show ?thesis by blast
    qed
  qed
  then obtain F where F: "proper_subtype_filter md g e F" and T: "T \<in> F" and W: "W \<notin> F"
    and max: "\<And>G. proper_subtype_filter md g e G \<Longrightarrow> T \<in> G \<Longrightarrow> W \<notin> G \<Longrightarrow> F \<subseteq> G \<Longrightarrow> G = F" by blast
  have exclude: "\<exists>S\<in>F. subtyp md g objctx_empty e (typ_and S A) W" if "A \<notin> F" for A
  proof (rule ccontr)
    let ?G = "{U. \<exists>S\<in>F. subtyp md g objctx_empty e (typ_and S A) U}"
    assume "\<not> ?thesis"
    then have bad: "\<And>S. S \<in> F \<Longrightarrow> \<not> subtyp md g objctx_empty e (typ_and S A) W" by blast
    have bot: "\<And>S. S \<in> F \<Longrightarrow> \<not> subtyp md g objctx_empty e (typ_and S A) typ_bot"
      using bad by (meson subtyp_bot subtyp_trans)
    from subtype_filter_extension[OF F bot] have
      "proper_subtype_filter md g e ?G" "F \<subseteq> ?G" "A \<in> ?G" by auto
    moreover have "T \<in> ?G" using T calculation(2) by blast
    moreover have "W \<notin> ?G" using bad by blast
    ultimately have "?G = F" using max by blast
    with that \<open>A \<in> ?G\<close> show False by simp
  qed
  have "A \<in> F \<or> B \<in> F" if join: "typ_or A B \<in> F" for A B
  proof (rule ccontr)
    assume "\<not> ?thesis"
    then obtain S U where su: "S \<in> F" "U \<in> F" and low:
      "subtyp md g objctx_empty e (typ_and S A) W"
      "subtyp md g objctx_empty e (typ_and U B) W" using exclude by blast
    have a: "subtyp md g objctx_empty e (typ_and (typ_and S U) A) W"
      by (rule subtyp_trans[OF _ low(1)])
        (intro subtyp_and2 subtyp_and12 subtyp_trans[OF subtyp_and11 subtyp_and11])
    have b: "subtyp md g objctx_empty e (typ_and (typ_and S U) B) W"
      by (rule subtyp_trans[OF _ low(2)])
        (intro subtyp_and2 subtyp_and12 subtyp_trans[OF subtyp_and11 subtyp_and12])
    have "subtyp md g objctx_empty e (typ_and (typ_and S U) (typ_or A B)) W"
      by (rule subtyp_trans[OF subtyp_dist subtyp_or2[OF a b]])
    with F su join W show False unfolding proper_subtype_filter_def by blast
  qed
  with F have "prime_subtype_filter md g e F" unfolding prime_subtype_filter_def by blast
  then show thesis by (rule that[OF _ T W])
qed

lemma prime_subtype_filter_exists:
  assumes "\<not> subtyp md g objctx_empty e T typ_bot"
  obtains F where "prime_subtype_filter md g e F" "T \<in> F"
  by (rule prime_subtype_filter_separates[OF assms]) (blast intro: that)

inductive empty_in_type for g e F where
  empty_bot: "empty_in_type g e F typ_bot"
| empty_leaf: "subtype_leaf T \<Longrightarrow> T \<notin> F \<Longrightarrow> empty_in_type g e F T"
| empty_and_left: "empty_in_type g e F S \<Longrightarrow> empty_in_type g e F (typ_and S T)"
| empty_and_right: "empty_in_type g e F T \<Longrightarrow> empty_in_type g e F (typ_and S T)"
| empty_or: "empty_in_type g e F S \<Longrightarrow> empty_in_type g e F T \<Longrightarrow> empty_in_type g e F (typ_or S T)"
| empty_sel: "model_projection g e x a y = Some T \<Longrightarrow> empty_in_type g e F T \<Longrightarrow>
    empty_in_type g e F (typ_sel x a y)"

inductive_cases empty_in_type_cases:
  "empty_in_type g e F (typ_and S T)"
  "empty_in_type g e F (typ_or S T)"
  "empty_in_type g e F (typ_sel x a y)"

lemma empty_in_type_leaf:
  "subtype_leaf T \<Longrightarrow> empty_in_type g e F T \<longleftrightarrow> T \<notin> F"
  by (cases T) (auto elim: empty_in_type.cases intro: empty_leaf)

lemma empty_in_type_lattice:
  "empty_in_type g e F (typ_and S T) \<longleftrightarrow> empty_in_type g e F S \<or> empty_in_type g e F T"
  "empty_in_type g e F (typ_or S T) \<longleftrightarrow> empty_in_type g e F S \<and> empty_in_type g e F T"
  "empty_in_type g e F (typ_sel x a y) \<longleftrightarrow> (\<exists>T. model_projection g e x a y = Some T \<and> empty_in_type g e F T)"
  by (auto elim!: empty_in_type_cases intro: empty_in_type.intros)
  
lemma empty_in_type_sound:
  assumes "empty_in_type g e F T" and inert: "inert md g" and mode: "mode_has_mutability' md"
    and heap: "heap_correspond md g e h" and filter: "prime_subtype_filter md g e F"
  shows "T \<notin> F"
  using assms(1) by (induction rule: empty_in_type.induct)
    (auto simp: prime_subtype_filter_rules[OF filter]
      intro: prime_subtype_filter_rules(5)[OF filter model_select_upper[OF inert mode heap]])

abbreviation has_nonempty_part where
  "has_nonempty_part g e F T \<equiv> \<not> empty_in_type g e F T"

lemma has_nonempty_part_atomic:
  assumes filter: "prime_subtype_filter md g e F" and "subtype_leaf S" "subtype_leaf T"
    "subtyp md g objctx_empty e S T" "has_nonempty_part g e F S"
  shows "has_nonempty_part g e F T"
  using assms by (auto simp: empty_in_type_leaf intro: prime_subtype_filter_rules(5)[OF filter])

lemma has_nonempty_part_top:
  "prime_subtype_filter md g e F \<Longrightarrow> has_nonempty_part g e F typ_top"
  by (simp add: prime_subtype_filter_rules empty_in_type_leaf)

lemma has_nonempty_part_top_union:
  assumes one: "subtype_leaf S" and two: "subtype_leaf T"
    and join: "subtyp md g objctx_empty e typ_top (typ_or S T)"
    and filter: "prime_subtype_filter md g e F"
  shows "has_nonempty_part g e F S \<or> has_nonempty_part g e F T"
proof -
  have "typ_or S T \<in> F"
    by (rule prime_subtype_filter_rules(5)[OF filter join prime_subtype_filter_rules(1)[OF filter]])
  then show ?thesis by (simp add: empty_in_type_leaf one two prime_subtype_filter_rules[OF filter])
qed

lemma has_nonempty_part_complement:
  assumes mode: "mode_top_nm' md = mode_top_nm_complement"
    and filter: "prime_subtype_filter md g e F"
  shows "\<not> (has_nonempty_part g e F typ_nocap \<and> has_nonempty_part g e F (mut_marker typ_bot))"
proof -
  have "subtyp md g objctx_empty e (typ_and typ_nocap (mut_marker typ_bot)) typ_bot"
    by (rule subtyp_nocap_mut_bot) (simp add: mode)
  from prime_subtype_filter_rules(5)[OF filter this] prime_subtype_filter_rules(2-3)[OF filter]
  show ?thesis by (auto simp: empty_in_type_leaf)
qed

lemma has_nonempty_part_tyq_leaf:
  assumes filter: "prime_subtype_filter md g e F" and "subtype_leaf S" "subtype_leaf T" "tyq_typ e S T"
  shows "has_nonempty_part g e F S = has_nonempty_part g e F T"
  using has_nonempty_part_atomic[OF filter assms(2,3) subtyp_tyq[OF assms(4)]]
    has_nonempty_part_atomic[OF filter assms(3,2) subtyp_tyq[OF tyq_typ_symmetric[OF assms(4)]]] by blast

lemma projection_alias:
  assumes "heap_correspond md g e h" "tyq_var e x y"
  shows "model_projection g e (avar_f x) (typ_label_normal a) b =
    model_projection g e (avar_f y) (typ_label_normal a) b"
  using tyq_renv_representative[OF assms(2,1)]
  by (cases b) (simp_all add: model_normal_decl_def)

lemma has_nonempty_part_tyq:
  assumes heap: "heap_correspond md g e h" and filter: "prime_subtype_filter md g e F" and q: "tyq_typ e S T"
  shows "has_nonempty_part g e F S = has_nonempty_part g e F T"
  using q heap filter
proof (induction rule: tyq_typ.induct)
  case tyq_typ_nulary
  show ?case by simp
next
  case tyq_typ_andor
  then show ?case by (auto simp: empty_in_type_lattice elim!: typ_andor.cases)
next
  case tyq_typ_fun
  show ?case by (rule has_nonempty_part_tyq_leaf[OF tyq_typ_fun.prems(2)])
    (use tyq_typ_fun in \<open>auto intro: tyq_typ.intros(3)\<close>)
next
  case tyq_typ_fld
  show ?case by (rule has_nonempty_part_tyq_leaf[OF tyq_typ_fld.prems(2)])
    (use tyq_typ_fld in \<open>auto intro: tyq_typ.intros(4)\<close>)
next
  case tyq_typ_typ
  show ?case by (rule has_nonempty_part_tyq_leaf[OF tyq_typ_typ.prems(2)])
    (use tyq_typ_typ in \<open>auto intro: tyq_typ.intros(5)\<close>)
next
  case tyq_typ_sel_normal
  then show ?case by (simp add: empty_in_type_lattice projection_alias[OF tyq_typ_sel_normal.prems(1)])
next
  case tyq_typ_sel
  show ?case by simp
next
  case tyq_typ_bnd
  show ?case by (rule has_nonempty_part_tyq_leaf[OF tyq_typ_bnd.prems(2)])
    (use tyq_typ_bnd in \<open>auto intro: tyq_typ.intros(8)\<close>)
next
  case tyq_typ_met
  show ?case by (rule has_nonempty_part_tyq_leaf[OF tyq_typ_met.prems(2)])
    (use tyq_typ_met in \<open>auto intro: tyq_typ.intros(9)\<close>)
qed

primrec observes_region ::
  "mode \<Rightarrow> ctx \<Rightarrow> renv \<Rightarrow> typ set \<Rightarrow> nat \<Rightarrow> var \<Rightarrow> bool \<Rightarrow> typ \<Rightarrow> bool" where
  "observes_region md g e L 0 =
    type_observation (model_atom md g e (Some (\<lambda>x k T. has_nonempty_part g e L T)))
      (model_nocap md g e (Some (\<lambda>x k T. has_nonempty_part g e L T))) (model_projection g e)"
| "observes_region md g e L (Suc n) =
    type_observation (model_atom md g e (Some (observes_region md g e L n)))
      (model_nocap md g e (Some (observes_region md g e L n))) (model_projection g e)"

definition region_test where
  "region_test md g e L n = (case n of 0 \<Rightarrow> Some (\<lambda>x k T. has_nonempty_part g e L T)
    | Suc j \<Rightarrow> Some (observes_region md g e L j))"

lemma observes_region_unfold:
  "observes_region md g e L n = type_observation (model_atom md g e (region_test md g e L n))
    (model_nocap md g e (region_test md g e L n)) (model_projection g e)"
  by (cases n) (simp_all add: region_test_def)

lemma observes_region_lattice:
  "observes_region md g e R n x k typ_top"
  "\<not> observes_region md g e R n x k typ_bot"
  "\<not> observes_region md g e R n x k (typ_fun S T)"
  "observes_region md g e R n x k (typ_and S T) \<longleftrightarrow>
    observes_region md g e R n x k S \<and> observes_region md g e R n x k T"
  "observes_region md g e R n x k (typ_or S T) \<longleftrightarrow>
    observes_region md g e R n x k S \<or> observes_region md g e R n x k T"
  "observes_region md g e R n x k (typ_bnd T) \<longleftrightarrow> k \<or>
    observes_region md g e R n x False (open_rec_typ 0 x T) \<and>
    observes_region md g e R n x True (open_rec_typ 0 x T)"
  "observes_region md g e R n x k (typ_sel a l b) \<longleftrightarrow>
    (\<exists>T. model_projection g e a l b = Some T \<and> observes_region md g e R n x k T)"
  by (simp_all add: observes_region_unfold observation_constructors observation_bnd)

lemma observes_region_tyq:
  assumes heap: "heap_correspond md g e h" and filter: "prime_subtype_filter md g e R" and equiv: "tyq_typ e S T"
  shows "\<forall>x k. observes_region md g e R n x k S = observes_region md g e R n x k T"
  using equiv
proof (induction n arbitrary: S T)
  case (0 S T)
  show ?case
    unfolding observes_region_unfold[of md g e R 0]
  proof (rule type_observation_tyq[OF "0.prems"])
    fix D E x k
    assume "tyq_typ e (typ_rcd D) (typ_rcd E)"
    then show "model_atom md g e (region_test md g e R 0) x k D = model_atom md g e (region_test md g e R 0) x k E"
    proof (rule model_atom_tyq)
      fix F A B
      assume eq: "region_test md g e R 0 = Some F" and q: "tyq_typ e A B"
      from eq have "F = (\<lambda>x k. has_nonempty_part g e R)" by (simp add: region_test_def)
      then show "\<forall>x k. F x k A = F x k B"
        using has_nonempty_part_tyq[OF heap filter q] by simp
    qed
  qed (rule projection_alias[OF heap])
next
  case (Suc n S T)
  show ?case
    unfolding observes_region_unfold[of md g e R "Suc n"]
  proof (rule type_observation_tyq[OF Suc.prems])
    fix D E x k
    assume "tyq_typ e (typ_rcd D) (typ_rcd E)"
    then show "model_atom md g e (region_test md g e R (Suc n)) x k D = model_atom md g e (region_test md g e R (Suc n)) x k E"
      by (rule model_atom_tyq) (use Suc.IH in \<open>auto simp: region_test_def\<close>)
  qed (rule projection_alias[OF heap])
qed

lemma observes_region_bounds:
  assumes bounds: "\<forall>k. observes_region md g e R n x k (typ_rcd (dec_typ a S T))"
  obtains U where "model_projection g e (avar_f x) a (avar_f y) = Some U"
    "model_interval (region_test md g e R n) S (\<lambda>y. the (model_projection g e (avar_f x) a (avar_f y))) T"
proof (cases a)
  case (typ_label_normal b)
  from bounds have "observes_region md g e R n x False (typ_rcd (dec_typ a S T))" by blast
  with typ_label_normal show thesis
    by (auto simp: observes_region_unfold[of md g e R n] observation_constructors split: option.splits dec.splits intro: that)
next
  case (typ_label_refcap b)
  from bounds have "observes_region md g e R n x True (typ_rcd (dec_typ a S T))" by blast
  with typ_label_refcap show thesis
    by (auto simp: observes_region_unfold[of md g e R n] observation_constructors model_cap_interval_def intro: that)
qed

lemma has_nonempty_part_selector_bounds:
  assumes "\<forall>k. observes_region md g e R 0 x k (typ_rcd (dec_typ a S T))"
  shows "has_nonempty_part g e R (open_rec_typ 0 y S) \<Longrightarrow>
      has_nonempty_part g e R (typ_sel (avar_f x) a (avar_f y))"
    "has_nonempty_part g e R (typ_sel (avar_f x) a (avar_f y)) \<Longrightarrow>
      has_nonempty_part g e R (open_rec_typ 0 y T)"
proof -
  obtain U where proj: "model_projection g e (avar_f x) a (avar_f y) = Some U"
    and interval: "model_interval (region_test md g e R 0) S
      (\<lambda>y. the (model_projection g e (avar_f x) a (avar_f y))) T"
    by (rule observes_region_bounds[OF assms, of y])
  from interval[unfolded region_test_def, simplified, rule_format, of y] proj
  have lower: "has_nonempty_part g e R (open_rec_typ 0 y S) \<Longrightarrow> has_nonempty_part g e R U"
    and upper: "has_nonempty_part g e R U \<Longrightarrow> has_nonempty_part g e R (open_rec_typ 0 y T)"
    by simp_all
  show "has_nonempty_part g e R (open_rec_typ 0 y S) \<Longrightarrow>
      has_nonempty_part g e R (typ_sel (avar_f x) a (avar_f y))"
    and "has_nonempty_part g e R (typ_sel (avar_f x) a (avar_f y)) \<Longrightarrow>
      has_nonempty_part g e R (open_rec_typ 0 y T)"
    using lower upper by (simp_all add: empty_in_type_lattice proj)
qed

lemma observes_region_selector_bounds:
  assumes "\<forall>k. observes_region md g e R (Suc n) x k (typ_rcd (dec_typ a S T))"
  shows "observes_region md g e R n b k (open_rec_typ 0 y S) \<Longrightarrow>
      observes_region md g e R n b k (typ_sel (avar_f x) a (avar_f y))"
    "observes_region md g e R n b k (typ_sel (avar_f x) a (avar_f y)) \<Longrightarrow>
      observes_region md g e R n b k (open_rec_typ 0 y T)"
proof -
  obtain U where proj: "model_projection g e (avar_f x) a (avar_f y) = Some U"
    and interval: "model_interval (region_test md g e R (Suc n)) S
      (\<lambda>y. the (model_projection g e (avar_f x) a (avar_f y))) T"
    by (rule observes_region_bounds[OF assms, of y])
  from interval[unfolded region_test_def, simplified, rule_format, of b k y] proj
  have lower: "observes_region md g e R n b k (open_rec_typ 0 y S) \<Longrightarrow> observes_region md g e R n b k U"
    and upper: "observes_region md g e R n b k U \<Longrightarrow> observes_region md g e R n b k (open_rec_typ 0 y T)"
    by simp_all
  show "observes_region md g e R n b k (open_rec_typ 0 y S) \<Longrightarrow>
      observes_region md g e R n b k (typ_sel (avar_f x) a (avar_f y))"
    and "observes_region md g e R n b k (typ_sel (avar_f x) a (avar_f y)) \<Longrightarrow>
      observes_region md g e R n b k (open_rec_typ 0 y T)"
    using lower upper by (simp_all add: observes_region_lattice proj)
qed

lemma normal_member_region:
  assumes mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and original: "ctx_binds x (typ_and (typ_bnd R) (mut_marker C)) g"
    and indep: "typ_indep (avar_b 0) R"
    and lookup: "record_lookup (label_typ (typ_label_normal a)) (open_rec_typ 0 x R) =
       Some (dec_typ (typ_label_normal a) S T)"
    and low: "S = typ_bot \<or> S = T" and filter: "prime_subtype_filter md g e L"
  shows "model_atom md g e (region_test md g e L n) x k (dec_typ (typ_label_normal a) S T)"
proof -
  from tyq_record_lookup[OF record_alias_open[OF mode heap original indep],
      of "label_typ (typ_label_normal a)"] lookup
  have "rel_option (\<lambda>D E. tyq_typ e (typ_rcd D) (typ_rcd E))
    (Some (dec_typ (typ_label_normal a) S T)) (model_normal_decl g e x a)"
    by (simp add: model_normal_decl_def Let_def)
  then obtain D where looked: "model_normal_decl g e x a = Some D"
    and q: "tyq_typ e (typ_rcd (dec_typ (typ_label_normal a) S T)) (typ_rcd D)"
    by (cases "model_normal_decl g e x a") auto
  from q obtain B U where shape: "D = dec_typ (typ_label_normal a) B U"
    and high: "\<forall>y. tyq_typ e (open_rec_typ 0 y T) (open_rec_typ 0 y U)"
    by (cases rule: tyq_typ.cases) (auto elim!: typ_nulary.cases typ_andor.cases)
  have equiv: "has_nonempty_part g e L (open_rec_typ 0 y T) =
    has_nonempty_part g e L (open_rec_typ 0 y U)" for y
    by (rule has_nonempty_part_tyq[OF heap filter high[rule_format]])
  show ?thesis
  proof (cases n)
    case 0
    with looked shape low equiv show ?thesis by (auto simp: region_test_def empty_bot)
  next
    case (Suc j)
    have equiv': "observes_region md g e L j u b (open_rec_typ 0 y T) =
      observes_region md g e L j u b (open_rec_typ 0 y U)" for u b y
      using observes_region_tyq[OF heap filter high[rule_format, of y], of j] by blast
    from Suc looked shape low show ?thesis by (auto simp: region_test_def empty_bot equiv' observes_region_lattice)
  qed
qed

lemma region_bound_variable:
  assumes mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and inert: "inert md g" and filter: "prime_subtype_filter md g e L" and binding: "ctx_binds x T g"
  shows "observes_region md g e L n x k T"
proof -
  obtain R C ls where T: "T = typ_and (typ_bnd R) (mut_marker C)"
    and row: "record_typ R ls" and indep: "typ_indep (avar_b 0) R"
    by (rule inert_mutability_binds[OF mode inert binding])
  from T binding have bind: "ctx_binds x (typ_and (typ_bnd R) (mut_marker C)) g" by simp
  have opened: "observes_region md g e L n x q (open_rec_typ 0 x R)" for q
    unfolding observes_region_unfold[of md g e L n]
  proof (rule record_observation_intro[OF record_typ_open[OF row]])
    fix a D
    assume entry: "record_lookup a (open_rec_typ 0 x R) = Some D"
    from record_typ_open[OF row] entry have dec: "record_dec D" by (rule record_lookup_record_dec)
    from record_lookup_dec_label[OF entry] have label: "a = dec_label D" by simp
    show "model_atom md g e (region_test md g e L n) x q D"
      using dec entry[unfolded label]
      apply (cases rule: record_dec.cases)
      apply (auto simp: ctx_binds_lookup_type[OF bind] intro: subtyp_refl method_contract_refl)
      subgoal premises p for a t
        using normal_member_region[OF mode heap bind indep p(1) disjI2[OF refl] filter, where n=n and k=q] p(3) by simp
      subgoal premises p for a t
        using normal_member_region[OF mode heap bind indep p(1) disjI1[OF refl] filter, where n=n and k=q] p(3) by simp
      done
  qed
  have cap: "observes_region md g e L n x k (mut_marker C)"
    by (cases n) (simp_all add: observes_region_unfold[of md g e L] observation_constructors ctx_binds_lookup_type[OF bind]
        model_cap_interval_def region_test_def observes_region_lattice empty_bot subtyp_refl subtyp_bot)
  from opened cap show ?thesis by (simp add: T observes_region_lattice)
qed

lemma observes_region_typ_weaken:
  assumes source: "observes_region md g e R n x k (typ_rcd (dec_typ l S T))"
    and raw: "\<forall>y. subtyp md g objctx_empty e (open_rec_typ 0 y S') (open_rec_typ 0 y S)"
      "\<forall>y. subtyp md g objctx_empty e (open_rec_typ 0 y T) (open_rec_typ 0 y T')"
    and sem: "\<forall>y. has_nonempty_part g e R (open_rec_typ 0 y S') \<longrightarrow>
      has_nonempty_part g e R (open_rec_typ 0 y S)"
      "\<forall>y. has_nonempty_part g e R (open_rec_typ 0 y T) \<longrightarrow>
      has_nonempty_part g e R (open_rec_typ 0 y T')"
    and observed: "\<forall>j x k y. observes_region md g e R j x k (open_rec_typ 0 y S') \<longrightarrow>
      observes_region md g e R j x k (open_rec_typ 0 y S)"
      "\<forall>j x k y. observes_region md g e R j x k (open_rec_typ 0 y T) \<longrightarrow>
      observes_region md g e R j x k (open_rec_typ 0 y T')"
  shows "observes_region md g e R n x k (typ_rcd (dec_typ l S' T'))"
  using source sem observed
  unfolding observes_region_unfold[of md g e R n] observation_constructors
  by (intro model_atom_typ_weaken[OF _ raw]) (cases n; auto simp: region_test_def)+

lemma observes_region_typ_merge:
  assumes "observes_region md g e R n x k (typ_rcd (dec_typ l A B))"
    "observes_region md g e R n x k (typ_rcd (dec_typ l C D))"
  shows "observes_region md g e R n x k (typ_rcd (dec_typ l (typ_or A C) (typ_and B D)))"
  using assms unfolding observes_region_unfold[of md g e R n] observation_constructors
  by (intro model_atom_typ_merge) (cases n; auto simp: region_test_def empty_in_type_lattice observes_region_lattice)+

lemma observes_region_subtyp_structure:
  "observes_region md g e R n x k (typ_rcd (dec_fld a S T)) \<Longrightarrow>
    subtyp md g objctx_empty e S' S \<Longrightarrow> subtyp md g objctx_empty e T T' \<Longrightarrow>
    observes_region md g e R n x k (typ_rcd (dec_fld a S' T'))"
  "observes_region md g e R n x k (typ_rcd (dec_met a C S T)) \<Longrightarrow>
    subtyp md g objctx_empty e (typ_rcd (dec_met a C S T)) (typ_rcd (dec_met a C' S' T')) \<Longrightarrow>
    method_contract md g e C S T C' S' T' \<Longrightarrow>
    observes_region md g e R n x k (typ_rcd (dec_met a C' S' T'))"
  "observes_region md g e R n x k typ_nocap \<Longrightarrow> observes_region md g e R n x k (typ_bnd T)"
  "observes_region md g e R n x k typ_nocap \<Longrightarrow>
    observes_region md g e R n x k (typ_rcd (dec_typ (typ_label_normal a) S T))"
  "observes_region md g e R n x k typ_nocap \<Longrightarrow>
    observes_region md g e R n x k (typ_rcd (dec_fld a S T))"
  "observes_region md g e R n x k typ_nocap \<Longrightarrow>
    observes_region md g e R n x k (typ_rcd (dec_met a C S T))"
  "mode_top_nm' md = mode_top_nm_subtype \<Longrightarrow>
    observes_region md g e R n x k typ_nocap \<or>
      observes_region md g e R n x k (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) S T))"
  "mode_top_nm' md = mode_top_nm_complement \<Longrightarrow>
    observes_region md g e R n x k typ_nocap \<or> observes_region md g e R n x k (mut_marker typ_bot)"
  "mode_top_nm' md = mode_top_nm_complement \<Longrightarrow> observes_region md g e R n x k typ_nocap \<Longrightarrow>
    \<not> observes_region md g e R n x k (mut_marker typ_bot)"
  by (auto simp: observes_region_unfold[of md g e R n] observation_constructors observation_bnd model_nocap_def
      model_cap_interval_def empty_bot intro: subtyp_trans subtyp_top subtyp_bot method_contract_trans)

lemma observes_region_top_marker:
  assumes "prime_subtype_filter md g e R"
  shows "observes_region md g e R n x k (mut_marker typ_top)"
  unfolding observes_region_unfold[of md g e R n] observation_constructors
  using has_nonempty_part_top[OF assms]
  by (cases n) (auto simp: region_test_def model_cap_interval_def empty_bot observes_region_lattice
      intro: subtyp_bot subtyp_top)

lemma has_nonempty_part_leaf_mono:
  assumes filter: "prime_subtype_filter md g e R"
  shows "subtyp md g objctx_empty e (typ_rcd D) (typ_rcd E) \<Longrightarrow>
    has_nonempty_part g e R (typ_rcd D) \<Longrightarrow> has_nonempty_part g e R (typ_rcd E)"
    "subtyp md g objctx_empty e typ_nocap (typ_rcd D) \<Longrightarrow>
    has_nonempty_part g e R typ_nocap \<Longrightarrow> has_nonempty_part g e R (typ_rcd D)"
    "subtyp md g objctx_empty e typ_nocap (typ_bnd T) \<Longrightarrow>
    has_nonempty_part g e R typ_nocap \<Longrightarrow> has_nonempty_part g e R (typ_bnd T)"
    "subtyp md g objctx_empty e typ_top (typ_rcd D) \<Longrightarrow>
    has_nonempty_part g e R typ_top \<Longrightarrow> has_nonempty_part g e R (typ_rcd D)"
  by (rule has_nonempty_part_atomic[OF filter]; simp)+


definition respects_region where
  "respects_region g e R S T \<longleftrightarrow>
    (has_nonempty_part g e R S \<longrightarrow> has_nonempty_part g e R T)"

lemma respects_region_lattice:
  "respects_region g e R T T"
  "respects_region g e R typ_bot T"
  "prime_subtype_filter md g e R \<Longrightarrow> respects_region g e R T typ_top"
  "respects_region g e R A B \<Longrightarrow> respects_region g e R B C \<Longrightarrow> respects_region g e R A C"
  "respects_region g e R (typ_and A B) A"
  "respects_region g e R (typ_and A B) B"
  "respects_region g e R A B \<Longrightarrow> respects_region g e R A C \<Longrightarrow> respects_region g e R A (typ_and B C)"
  "respects_region g e R A (typ_or A B)"
  "respects_region g e R B (typ_or A B)"
  "respects_region g e R A C \<Longrightarrow> respects_region g e R B C \<Longrightarrow> respects_region g e R (typ_or A B) C"
  "respects_region g e R (typ_and A (typ_or B C)) (typ_or (typ_and A B) (typ_and A C))"
  unfolding respects_region_def by (auto simp: empty_in_type_lattice empty_bot empty_in_type_leaf prime_subtype_filter_rules(1))

lemma respects_region_leaf:
  assumes filter: "prime_subtype_filter md g e R"
  shows "subtyp md g objctx_empty e (typ_rcd D) (typ_rcd E) \<Longrightarrow>
    respects_region g e R (typ_rcd D) (typ_rcd E)"
  "subtyp md g objctx_empty e typ_nocap (typ_rcd D) \<Longrightarrow>
    respects_region g e R typ_nocap (typ_rcd D)"
  "subtyp md g objctx_empty e typ_nocap (typ_bnd T) \<Longrightarrow>
    respects_region g e R typ_nocap (typ_bnd T)"
  "subtyp md g objctx_empty e typ_top (typ_rcd D) \<Longrightarrow>
    respects_region g e R typ_top (typ_rcd D)"
  unfolding respects_region_def by (meson has_nonempty_part_leaf_mono[OF filter])+


lemma respects_region_merge:
  assumes filter: "prime_subtype_filter md g e R"
  shows "respects_region g e R (typ_and (typ_rcd (dec_typ l S T)) (typ_rcd (dec_typ l A B)))
    (typ_rcd (dec_typ l (typ_or S A) (typ_and T B)))"
  unfolding respects_region_def
proof -
  have raw: "subtyp md g objctx_empty e (typ_and (typ_rcd (dec_typ l S T)) (typ_rcd (dec_typ l A B)))
    (typ_rcd (dec_typ l (typ_or S A) (typ_and T B)))" by (rule subtyp_typ_and)
  from prime_subtype_filter_rules(5)[OF filter raw]
  show "has_nonempty_part g e R (typ_and (typ_rcd (dec_typ l S T)) (typ_rcd (dec_typ l A B))) \<longrightarrow>
    has_nonempty_part g e R (typ_rcd (dec_typ l (typ_or S A) (typ_and T B)))"
    by (simp add: empty_in_type_lattice empty_in_type_leaf prime_subtype_filter_rules[OF filter])
qed

lemma observes_region_typ_weaken_with_inclusion:
  assumes source: "observes_region md g e R n x k (typ_rcd (dec_typ l S T))"
    and raw: "\<forall>y. subtyp md g objctx_empty e (open_rec_typ 0 y S') (open_rec_typ 0 y S)"
      "\<forall>y. subtyp md g objctx_empty e (open_rec_typ 0 y T) (open_rec_typ 0 y T')"
    and sem: "\<forall>y. respects_region g e R (open_rec_typ 0 y S') (open_rec_typ 0 y S)"
      "\<forall>y. respects_region g e R (open_rec_typ 0 y T) (open_rec_typ 0 y T')"
    and observed: "\<forall>j x k y. observes_region md g e R j x k (open_rec_typ 0 y S') \<longrightarrow>
      observes_region md g e R j x k (open_rec_typ 0 y S)"
      "\<forall>j x k y. observes_region md g e R j x k (open_rec_typ 0 y T) \<longrightarrow>
      observes_region md g e R j x k (open_rec_typ 0 y T')"
  shows "observes_region md g e R n x k (typ_rcd (dec_typ l S' T'))"
  by (rule observes_region_typ_weaken[OF source raw sem[unfolded respects_region_def] observed])

lemma region_typing_sound:
  assumes mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and inert: "inert md g" and filter: "prime_subtype_filter md g e R"
  shows "(ty_var m f fo s v T \<longrightarrow> m = md \<longrightarrow> f = g \<longrightarrow> s = e \<longrightarrow>
     (\<forall>n k. observes_region md g e R n v k T)) \<and>
   (subtyp m' f' fo' s' A B \<longrightarrow> m' = md \<longrightarrow> f' = g \<longrightarrow> s' = e \<longrightarrow>
     (\<forall>n x k. observes_region md g e R n x k A \<longrightarrow> observes_region md g e R n x k B) \<and>
     respects_region g e R A B) \<and>
   (ty_incap m'' f'' fo'' s'' S U \<longrightarrow> True)"
proof -
  from mode have no_fun: "\<not> mode_has_fun' md"
    by (cases md) (simp_all add: mode_has_mutability'_def mode_has_fun'_def)
  show ?thesis
    apply (rule ty_var_subtyp_ty_incap.induct)
    apply (auto simp: observes_region_lattice(1-6) no_fun
        intro: region_bound_variable[OF mode heap inert filter] observes_region_subtyp_structure observes_region_top_marker[OF filter]
          observes_region_typ_weaken_with_inclusion observes_region_typ_merge respects_region_merge[OF filter]
          respects_region_lattice respects_region_lattice(3)[OF filter] respects_region_leaf[OF filter] subtyp_fld subtyp_typ subtyp_typ_and subtyp_mut_top
          subtyp_nocap_bnd subtyp_nocap_typ subtyp_nocap_fld subtyp_nocap_met)
    subgoal by (metis bool.exhaust)
    subgoal by (rule respects_region_leaf[OF filter], rule subtyp_typ) blast+
    subgoal by (meson observes_region_selector_bounds(1))
    subgoal unfolding respects_region_def by (meson has_nonempty_part_selector_bounds(1))
    subgoal by (meson observes_region_selector_bounds(2))
    subgoal unfolding respects_region_def by (meson has_nonempty_part_selector_bounds(2))
    subgoal premises p for Z2 Z1 L C2 C1 R1 R2 m n x k
      apply (rule observes_region_subtyp_structure(2)[OF p(7)])
       apply (rule subtyp_met[unfolded One_nat_def, where vL=L]; use p in auto)
      by (rule method_contract_intro[unfolded One_nat_def, where L=L]) (use p in auto)
    subgoal premises p for Z2 Z1 L C2 C1 R1 R2 m
      apply (rule respects_region_leaf(1)[OF filter])
      by (rule subtyp_met[unfolded One_nat_def, where vL=L]) (use p in auto)
    subgoal premises p for Z2 Z1 L C2 C1 R1 R2 m n x k
      apply (rule observes_region_subtyp_structure(2)[OF p(7)])
       apply (rule subtyp_met[unfolded One_nat_def, where vL=L]; use p in auto)
      by (rule method_contract_intro[unfolded One_nat_def, where L=L]) (use p in auto)
    subgoal premises p for Z2 Z1 L C2 C1 R1 R2 m
      apply (rule respects_region_leaf(1)[OF filter])
      by (rule subtyp_met[unfolded One_nat_def, where vL=L]) (use p in auto)
    subgoal premises p for Z2 Z1 L C2 C1 R1 R2 m n x k
      apply (rule observes_region_subtyp_structure(2)[OF p(7)])
       apply (rule subtyp_met[unfolded One_nat_def, where vL=L]; use p in auto)
      by (rule method_contract_intro[unfolded One_nat_def, where L=L]) (use p in auto)
    subgoal premises p for Z2 Z1 L C2 C1 R1 R2 m
      apply (rule respects_region_leaf(1)[OF filter])
      by (rule subtyp_met[unfolded One_nat_def, where vL=L]) (use p in auto)
    subgoal by (meson observes_region_tyq[OF heap filter])
    subgoal unfolding respects_region_def by (meson has_nonempty_part_tyq[OF heap filter])
    subgoal by (simp add: observes_region_unfold observation_constructors model_nocap_def)
    subgoal by (simp add: observes_region_unfold observation_constructors model_nocap_def)
    subgoal by (meson observes_region_subtyp_structure(7))
    subgoal unfolding respects_region_def empty_in_type_lattice
      using has_nonempty_part_top_union[OF _ _ subtyp_nocap_mut_top_boundless filter]
      by simp
    subgoal by (meson observes_region_subtyp_structure(8))
    subgoal unfolding respects_region_def empty_in_type_lattice
      using has_nonempty_part_top_union[OF _ _ subtyp_nocap_mut_top_complement filter]
      by simp
    subgoal by (meson observes_region_subtyp_structure(9))
    subgoal unfolding respects_region_def empty_in_type_lattice
      using has_nonempty_part_complement[OF _ filter] by (auto intro: empty_bot)
    done
qed


lemma subtyp_respects_region:
  assumes mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and inert: "inert md g" and filter: "prime_subtype_filter md g e F"
    and sub: "subtyp md g objctx_empty e S T"
  shows "respects_region g e F S T"
proof -
  have sound: "subtyp md g objctx_empty e S T \<longrightarrow> md = md \<longrightarrow> g = g \<longrightarrow> e = e \<longrightarrow>
    (\<forall>n x k. observes_region md g e F n x k S \<longrightarrow> observes_region md g e F n x k T) \<and>
    respects_region g e F S T"
    by (rule region_typing_sound[OF mode heap inert filter, THEN conjunct2, THEN conjunct1])
  with sub show ?thesis by blast
qed

lemma subtyp_projected_bound_bot:
  assumes mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and inert: "inert md g"
    and projection: "model_projection g e x a y = Some T"
    and sub: "subtyp md g objctx_empty e (typ_sel x a y) typ_bot"
  shows "subtyp md g objctx_empty e T typ_bot"
proof (rule ccontr)
  assume "\<not> ?thesis"
  then obtain F where F: "prime_subtype_filter md g e F" and member: "T \<in> F"
    by (rule prime_subtype_filter_exists)
  from subtyp_respects_region[OF mode heap inert F sub]
  have "empty_in_type g e F (typ_sel x a y)" by (simp add: respects_region_def empty_bot)
  then have "empty_in_type g e F T" using projection by (simp add: empty_in_type_lattice)
  from empty_in_type_sound[OF this inert mode heap F] member show False by contradiction
qed

lemma ty_capbnd_rename:
  assumes bnd: "ty_capbnd md M g objctx_empty e T C"
    and map: "type_renaming md f g e g' e'"
  shows "ty_capbnd md M g' objctx_empty e' (rename_typ f T) (rename_typ f C)"
  using bnd map
  apply (induction rule: ty_capbnd.induct)
  apply (auto intro: ty_capbnd.intros)
  subgoal premises p for md g e x l S T M y B
  proof -
    have "ty_var md g' objctx_empty e' (f x) (typ_rcd (dec_typ l (rename_typ f S) (rename_typ f T)))"
      using ty_var_rename[OF p(1) p(4)] by simp
    from ty_capbnd_sel[OF this p(3)] show ?thesis .
  qed
  done

lemma read_type_renaming_fresh:
  assumes dom: "ctx_dom g |\<subseteq>| fv_config (config_mk (trm_read (avar_f w) a) fs h e lv)"
    and types: "ctx_collect_values fv_typ g |\<subseteq>| fv_config (config_mk (trm_read (avar_f w) a) fs h e lv)"
    and fresh: "fresh_in_config [v] (config_mk (trm_read (avar_f w) a) fs h e lv)"
    and loc: "ctx_binds z (typ_and (typ_bnd R) (mut_marker typ_bot)) g"
  shows "type_renaming md (id(v := z)) (ctx_push g v v_ref (typ_and (typ_bnd R) (mut_marker C)))
    ((v,z)#e) g e"
    "type_renaming md (id(v := z)) g e g e" "v \<noteq> w"
proof -
  let ?c = "config_mk (trm_read (avar_f w) a) fs h e lv"
  have v: "v |\<notin>| fv_config ?c" using fresh by (simp add: fresh_in_config_def)
  with dom types have vf: "v |\<notin>| ctx_dom g" "v |\<notin>| ctx_collect_values fv_typ g"
    "v |\<notin>| dom_env e" "v |\<notin>| fv_values (\<lambda>x. {|x|}) e" by auto
  from ctx_binds_type_names[OF loc] vf have "v |\<notin>| fv_typ R" by auto
  from read_type_renaming[OF vf loc this]
  show "type_renaming md (id(v := z)) (ctx_push g v v_ref (typ_and (typ_bnd R) (mut_marker C))) ((v,z)#e) g e" .
  from type_renaming_upd[OF type_renaming_id vf] show "type_renaming md (id(v := z)) g e g e" .
  from v show "v \<noteq> w" by auto
qed

lemma typed_read_mutable_receiver_and_field:
  assumes mode: "mode_has_mutability' md"
    and heap: "heap_correspond md g e h" and inert: "inert md g"
    and dom: "ctx_dom g |\<subseteq>| fv_config (config_mk (trm_read (avar_f w) a) fs h e lv)"
    and types: "ctx_collect_values fv_typ g |\<subseteq>| fv_config (config_mk (trm_read (avar_f w) a) fs h e lv)"
    and fresh: "fresh_in_config [v] (config_mk (trm_read (avar_f w) a) fs h e lv)"
    and recv: "binds w x e"
    and loc: "ctx_binds z (typ_and (typ_bnd R) (mut_marker typ_bot)) g"
    and view: "ty_var md g objctx_empty e w (typ_rcd (dec_fld a S B))"
    and cap: "ty_capbnd md typ_refcap_mutability g objctx_empty e B C"
    and adapted: "D = typ_or C (typ_sel (avar_f w) (typ_label_refcap typ_refcap_mutability) (avar_b 0))"
    and extend: "g' = ctx_push g v v_ref (typ_and (typ_bnd R) (mut_marker D))"
    and new_heap: "heap_correspond md g' ((v,z)#e) h" and new_inert: "inert md g'"
    and new_mut: "ty_trm md g' objctx_empty ((v,z)#e) (trm_var (avar_f v)) (mut_marker typ_bot)"
  shows "ty_trm md g objctx_empty e (trm_var (avar_f w)) (mut_marker typ_bot) \<and>
    ty_trm md g objctx_empty e (trm_var (avar_f x)) (typ_rcd (dec_fld a typ_bot (mut_marker typ_bot)))"
proof -
  let ?f = "id(v := z)"
  from read_type_renaming_fresh[OF dom types fresh loc] extend
  have maps: "type_renaming md ?f g' ((v,z)#e) g e" "type_renaming md ?f g e g e" and neq: "v \<noteq> w"
    by simp_all
  have v: "ctx_binds v (typ_and (typ_bnd R) (mut_marker D)) g'"
    unfolding extend by (rule ctx_binds.intros(1))
  from inert_mut_marker_bounds[OF mode new_heap new_inert v variable_term_ty_var[OF new_mut]]
  have bound: "\<forall>y. subtyp md g' objctx_empty ((v,z)#e) (open_rec_typ 0 y D) typ_bot" by simp
  have closed: "\<forall>y. subtyp md g objctx_empty e (open_rec_typ 0 y (rename_typ ?f D))
    (open_rec_typ 0 y (rename_typ ?f typ_bot))"
  proof (rule rename_open_typing_all[OF _ maps(1)])
    fix y f
    assume "type_renaming md f g' ((v,z)#e) g e"
    from subtyp_rename[OF bound[rule_format, of y] this] show
      "subtyp md g objctx_empty e (rename_typ f (open_rec_typ 0 y D))
        (rename_typ f (open_rec_typ 0 y typ_bot))" by simp
  qed
  have cap_empty: "subtyp md g objctx_empty e (open_rec_typ 0 y (rename_typ ?f C)) typ_bot"
    and receiver_empty: "subtyp md g objctx_empty e
      (typ_sel (avar_f w) (typ_label_refcap typ_refcap_mutability) (avar_f y)) typ_bot" for y
    using closed[rule_format, of y] by (auto simp: adapted neq[symmetric] intro: subtyp_trans[OF subtyp_or11] subtyp_trans[OF subtyp_or12])
  from heap_correspond_alias_record[OF mode heap recv] obtain Rw Cw where
    w: "ctx_binds w (typ_and (typ_bnd Rw) (mut_marker Cw)) g"
    and x: "ctx_binds x (typ_and (typ_bnd Rw) (mut_marker typ_bot)) g" .
  have proj: "model_projection g e (avar_f w) (typ_label_refcap typ_refcap_mutability) (avar_f y) =
    Some (open_rec_typ 0 y Cw)" for y by (simp add: ctx_binds_lookup_type[OF w])
  have marker: "subtyp md g objctx_empty e (mut_marker Cw) (mut_marker typ_bot)"
    by (rule subtyp_mut_marker) (simp add: subtyp_projected_bound_bot[OF mode heap inert proj receiver_empty])
  have weak: "ctx_weakens g" using heap by (simp add: heap_correspond_def)
  have recv_mut: "ty_trm md g objctx_empty e (trm_var (avar_f w)) (mut_marker typ_bot)"
  proof -
    have "ty_var md g objctx_empty e w (mut_marker typ_bot)"
      by (rule ty_var_sub[OF ty_var_var[OF w] subtyp_trans[OF subtyp_and12 marker]])
    with ctx_binds_visible[OF w weak] show ?thesis by (auto intro: ty_trm_var)
  qed
  have w_view: "ty_var md g objctx_empty e w (typ_rcd (dec_fld a (rename_typ ?f S) (rename_typ ?f B)))"
    using ty_var_rename[OF view maps(2)] neq by simp
  have x_view: "ty_var md g objctx_empty e x (typ_rcd (dec_fld a (rename_typ ?f S) (rename_typ ?f B)))"
    by (rule heap_alias_ty_var[OF mode heap recv w_view])
  from capbnd_bottom_mutable[OF ty_capbnd_rename[OF cap maps(2)] cap_empty]
  have new_view: "ty_var md g objctx_empty e x (typ_rcd (dec_fld a typ_bot (mut_marker typ_bot)))"
    by (intro ty_var_sub[OF x_view] subtyp_fld subtyp_bot)
  from recv_mut new_view ctx_binds_visible[OF x weak] show ?thesis by (auto intro: ty_trm_var)
qed

lemma typed_mut_reach_before_read:
  assumes mode: "mode_has_mutability' md"
    and heap: "heap_correspond md g e h" and inert: "inert md g"
    and dom: "ctx_dom g |\<subseteq>| fv_config (config_mk (trm_read (avar_f w) a) fs h e lv)"
    and types: "ctx_collect_values fv_typ g |\<subseteq>| fv_config (config_mk (trm_read (avar_f w) a) fs h e lv)"
    and fresh: "fresh_in_config [v] (config_mk (trm_read (avar_f w) a) fs h e lv)"
    and recv: "binds w x e" and object: "binds x (item_obj ds) h"
    and field: "defs_has ds (def_fld a (avar_f z))"
    and loc: "ctx_binds z (typ_and (typ_bnd R) (mut_marker typ_bot)) g"
    and view: "ty_var md g objctx_empty e w (typ_rcd (dec_fld a S B))"
    and cap: "ty_capbnd md typ_refcap_mutability g objctx_empty e B C"
    and adapted: "D = typ_or C (typ_sel (avar_f w) (typ_label_refcap typ_refcap_mutability) (avar_b 0))"
    and extend: "g' = ctx_push g v v_ref (typ_and (typ_bnd R) (mut_marker D))"
    and new_heap: "heap_correspond md g' ((v,z)#e) h" and new_inert: "inert md g'"
    and reach: "mut_reach md g' (config_mk (trm_var (avar_f v)) fs h ((v,z)#e) lv') y"
  shows "mut_reach md g (config_mk (trm_read (avar_f w) a) fs h e lv) y"
  by (rule mut_reach_before_extended_read[OF heap inert dom types fresh recv object field loc extend _
    reach]) (rule typed_read_mutable_receiver_and_field[OF mode heap inert dom types fresh recv loc view cap adapted extend new_heap new_inert])

lemma renv_corr_push:
  assumes "renv_corr md g e" "v |\<notin>| ctx_dom g"
  shows "renv_corr md (ctx_push g v k T) e"
  using assms
  by (induction rule: renv_corr.induct)
    (auto dest: ctx_binds_dom[OF ctx_binds_after_lookup] intro: renv_corr.intros ctx_binds_k_after.intros(2))

lemma ctx_kind_push:
  "ctx_k g w k \<Longrightarrow> v |\<notin>| ctx_dom g \<Longrightarrow> ctx_k (ctx_push g v j T) w k"
  by (auto simp: ctx_k_def dest: ctx_binds_dom[OF ctx_binds_after_lookup] intro: ctx_binds_k_after.intros(2))

lemma defs_varkinds_push:
  "defs_varkinds g ds \<Longrightarrow> v |\<notin>| ctx_dom g \<Longrightarrow> defs_varkinds (ctx_push g v k T) ds"
  apply (induction rule: defs_varkinds.induct)
  apply (auto intro: defs_varkinds.intros)
  apply (erule def_varkinds.cases)
  apply (auto intro: defs_varkinds.intros def_varkinds.intros ctx_kind_push)
  subgoal premises p for ds g t l
    apply (rule defs_varkinds.intros(2)[OF p(2)], rule def_varkinds.intros(3))
    using p(3,4) unfolding all_tfree_k_def by (meson ctx_kind_push)
  done

lemma heap_correspond_read:
  assumes mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and fresh: "v |\<notin>| ctx_dom g" "v |\<notin>| dom_env e"
    and loc: "ctx_binds z (typ_and (typ_bnd R) (mut_marker typ_bot)) g" "ctx_k g z v_loc"
  shows "heap_correspond md (ctx_push g v v_ref (typ_and (typ_bnd R) (mut_marker D))) ((v,z)#e) h"
proof -
  let ?V = "typ_and (typ_bnd R) (mut_marker D)"
  let ?Z = "typ_and (typ_bnd R) (mut_marker typ_bot)"
  let ?g = "ctx_push g v v_ref ?V"
  let ?e = "(v,z)#e"
  from heap have ok: "ctx_ok g" and weak: "ctx_weakens g" and corr: "renv_corr md g e"
    and dom: "ctx_kdom v_ref g = dom_env e" "ctx_kdom v_loc g = dom_env h"
    and distinct: "distinct (map fst e)" "distinct (map fst h)"
    by (simp_all add: heap_correspond_def)
  have G: "ctx_extends g ?g" by (rule ctx_extends_fresh[OF fresh(1)])
  have E: "renv_extends e ?e"
    using fresh(2) by (auto simp: renv_extends_def binds_def dest: binds_in_dom_env[unfolded binds_def])
  from loc(2) obtain Z tail where z: "ctx_binds_k_after z v_loc Z g tail"
    unfolding ctx_k_def by blast
  have z': "ctx_binds_k_after z v_loc ?Z g tail"
    using z ctx_binds_unique[OF loc(1) ctx_binds_after_lookup[OF z]] by simp
  have match: "typ_corr md ?V ?Z"
    by (rule typ_corr.intros(1)) (use mode in \<open>cases md; simp_all add: mode_refcap_corr'_def mode_has_mutability'_def\<close>)
  have new_corr: "renv_corr md ?g ?e"
    by (rule renv_corr.intros(2)[OF ctx_binds_k_after.intros(1) z' match renv_corr_push[OF corr fresh(1)]])
  have no_fun: "\<not> mode_has_fun' md"
    using mode by (cases md) (simp_all add: mode_has_mutability'_def mode_has_fun'_def)
  have items: "ty_item_s md ?g ?e h y" if "y |\<in>| dom_env h" for y
  proof -
    from heap that have "ty_item_s md g e h y" unfolding heap_correspond_def by blast
    then obtain U S ds where
      bind: "ctx_binds y (typ_and (typ_bnd U) S) g" and obj: "binds y (item_obj ds) h"
      and def: "ty_defs md g (objctx_heap y U) e ds (open_rec_typ 0 y U)"
      and kinds: "defs_varkinds g ds" using no_fun by (cases rule: ty_item_s.cases) auto
    have defs': "ty_defs md ?g (objctx_heap y U) ?e ds (open_rec_typ 0 y U)"
      by (rule extend_term_typing[THEN conjunct2, THEN conjunct2, THEN conjunct2, rule_format, OF def G E])
    show ?thesis
      by (rule ty_item_s.intros(2)[OF ctx_extends_binds[OF G bind] obj defs' defs_varkinds_push[OF kinds fresh(1)]])
  qed
  have distinct': "distinct (map fst ?e)"
    using distinct(1) fresh(2) by (simp only: dom_env_def list.map fst_conv distinct.simps fset_of_list_elem) simp
  have refdom: "ctx_kdom v_ref ?g = dom_env ?e"
    unfolding dom_env_def by (simp add: dom(1)[unfolded dom_env_def])
  show ?thesis
    using ok weak dom(2) distinct(2) fresh(1) items new_corr distinct' refdom
    by (auto simp: heap_correspond_def intro: ctx_ok.intros ctx_weakens.intros)
qed


inductive_cases def_varkinds_field: "def_varkinds g (def_fld a (avar_f z))"

lemma defs_field_is_location:
  "\<lbrakk>defs_varkinds g ds; defs_has ds (def_fld a (avar_f z))\<rbrakk> \<Longrightarrow> ctx_k g z v_loc"
  by (induction rule: defs_varkinds.induct)
    (auto simp: defs_has_def split: if_splits elim: def_varkinds_field)

inductive_cases ctx_binds_after_push_cases: "ctx_binds_k_after x k T (ctx_push g w j U) tail"

lemma inert_ctx_binding_kind:
  "inert md g \<Longrightarrow> ctx_binds_k_after x k T g tail \<Longrightarrow> inert_typ md T k"
  by (induction rule: inert.induct)
    (auto elim!: ctx_binds_after_push_cases elim: ctx_binds_k_after.cases)

lemma inert_location_exact:
  assumes mode: "mode_has_mutability' md" and inert: "inert md g" and kind: "ctx_k g z v_loc"
  obtains R ls where "ctx_binds z (typ_and (typ_bnd R) (mut_marker typ_bot)) g"
    "record_typ R ls" "typ_indep (avar_b 0) R"
proof -
  from kind obtain T tail where bind: "ctx_binds_k_after z v_loc T g tail" unfolding ctx_k_def by blast
  have cap: "mode_refcaps' md = mode_refcaps_mutability" and no_fun: "\<not> mode_has_fun' md"
    using mode by (cases md; simp_all add: mode_has_mutability'_def mode_has_fun'_def mode_refcaps'_def)+
  from inert_ctx_binding_kind[OF inert bind] cap no_fun ctx_binds_after_lookup[OF bind]
  show thesis by (cases rule: inert_typ.cases) (auto simp: refcap_inert_type_def
      elim!: refcap_inert_mutability.cases intro: that)
qed

lemma heap_field_location_kind:
  assumes mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and bind: "binds x (item_obj ds) h" and field: "defs_has ds (def_fld a (avar_f z))"
  shows "ctx_k g z v_loc"
proof -
  from heap binds_in_dom_env[OF bind] have "ty_item_s md g e h x" unfolding heap_correspond_def by blast
  then have "defs_varkinds g ds" using bind
    by (cases rule: ty_item_s.cases) (auto simp: binds_def)
  then show ?thesis by (rule defs_field_is_location[OF _ field])
qed

lemma inert_read_extension:
  assumes mode: "mode_has_mutability' md" and inert: "inert md g"
    and row: "record_typ R ls" "typ_indep (avar_b 0) R"
    and fresh: "v |\<notin>| ctx_dom g" "v |\<notin>| ctx_collect_values fv_typ g"
      "v |\<notin>| fv_typ R" "v |\<notin>| fv_typ D"
  shows "inert md (ctx_push g v v_ref (typ_and (typ_bnd R) (mut_marker D)))"
proof -
  have cap: "mode_refcaps' md = mode_refcaps_mutability"
    using mode by (cases md) (simp_all add: mode_has_mutability'_def mode_refcaps'_def)
  have "refcap_inert_type md (mut_marker D) v_ref"
    by (simp add: refcap_inert_type_def cap refcap_inert_mutability.intros)
  then have "inert_typ md (typ_and (typ_bnd R) (mut_marker D)) v_ref"
    by (rule inert_typ.intros(2)[OF row(1) _ row(2)])
  with inert fresh show ?thesis by (auto intro: inert.intros)
qed


fun rename_trm and rename_lit and rename_def and rename_defs where
  "rename_trm f (trm_var a) = trm_var (rename_avar f a)"
| "rename_trm f (trm_read a l) = trm_read (rename_avar f a) l"
| "rename_trm f (trm_apply a b) = trm_apply (rename_avar f a) (rename_avar f b)"
| "rename_trm f (trm_let t u) = trm_let (rename_trm f t) (rename_trm f u)"
| "rename_trm f (trm_lit l u) = trm_lit (rename_lit f l) (rename_trm f u)"
| "rename_trm f (trm_write a l b) = trm_write (rename_avar f a) l (rename_avar f b)"
| "rename_trm f (trm_call a l b) = trm_call (rename_avar f a) l (rename_avar f b)"
| "rename_lit f (lit_fun T t) = lit_fun (rename_typ f T) (rename_trm f t)"
| "rename_lit f (lit_obj T ds) = lit_obj (rename_typ f T) (rename_defs f ds)"
| "rename_def f (def_typ l T) = def_typ l (rename_typ f T)"
| "rename_def f (def_fld l a) = def_fld l (rename_avar f a)"
| "rename_def f (def_met l t) = def_met l (rename_trm f t)"
| "rename_defs f defs_nil = defs_nil"
| "rename_defs f (defs_cons ds d) = defs_cons (rename_defs f ds) (rename_def f d)"

lemma rename_term_open_aux:
  "(\<forall>i x. rename_trm f (open_rec_trm i x t) = open_rec_trm i (f x) (rename_trm f t)) \<and>
   (\<forall>i x. rename_lit f (open_rec_lit i x l) = open_rec_lit i (f x) (rename_lit f l)) \<and>
   (\<forall>i x. rename_def f (open_rec_def i x d) = open_rec_def i (f x) (rename_def f d)) \<and>
   (\<forall>i x. rename_defs f (open_rec_defs i x ds) = open_rec_defs i (f x) (rename_defs f ds))"
  by (rule trm_lit_decl_defs.induct) simp_all

lemmas rename_term_open [simp] = rename_term_open_aux[THEN conjunct1, rule_format]
  rename_term_open_aux[THEN conjunct2, THEN conjunct1, rule_format]
  rename_term_open_aux[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  rename_term_open_aux[THEN conjunct2, THEN conjunct2, THEN conjunct2, rule_format]

lemma rename_term_cong_aux:
  "((\<forall>x. x |\<in>| fv_trm t \<longrightarrow> f x = g x) \<longrightarrow> rename_trm f t = rename_trm g t) \<and>
   ((\<forall>x. x |\<in>| fv_lit l \<longrightarrow> f x = g x) \<longrightarrow> rename_lit f l = rename_lit g l) \<and>
   ((\<forall>x. x |\<in>| fv_def d \<longrightarrow> f x = g x) \<longrightarrow> rename_def f d = rename_def g d) \<and>
   ((\<forall>x. x |\<in>| fv_defs ds \<longrightarrow> f x = g x) \<longrightarrow> rename_defs f ds = rename_defs g ds)"
  apply (rule trm_lit_decl_defs.induct[of
    "\<lambda>t. (\<forall>x. x |\<in>| fv_trm t \<longrightarrow> f x = g x) \<longrightarrow> rename_trm f t = rename_trm g t"
    "\<lambda>l. (\<forall>x. x |\<in>| fv_lit l \<longrightarrow> f x = g x) \<longrightarrow> rename_lit f l = rename_lit g l"
    "\<lambda>ds. (\<forall>x. x |\<in>| fv_defs ds \<longrightarrow> f x = g x) \<longrightarrow> rename_defs f ds = rename_defs g ds"
    "\<lambda>d. (\<forall>x. x |\<in>| fv_def d \<longrightarrow> f x = g x) \<longrightarrow> rename_def f d = rename_def g d"])
  by (auto intro: rename_avar_cong rename_type_cong)

lemmas rename_term_cong = rename_term_cong_aux[THEN conjunct1, rule_format]
  rename_term_cong_aux[THEN conjunct2, THEN conjunct1, rule_format]
  rename_term_cong_aux[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  rename_term_cong_aux[THEN conjunct2, THEN conjunct2, THEN conjunct2, rule_format]

lemma rename_term_id_aux:
  "rename_trm id t = t \<and> rename_lit id l = l \<and> rename_def id d = d \<and> rename_defs id ds = ds"
  by (rule trm_lit_decl_defs.induct[of "\<lambda>t. rename_trm id t = t" "\<lambda>l. rename_lit id l = l"
      "\<lambda>ds. rename_defs id ds = ds" "\<lambda>d. rename_def id d = d"]) simp_all

lemmas rename_trm_id [simp] = rename_term_id_aux[THEN conjunct1]
lemmas rename_lit_id [simp] = rename_term_id_aux[THEN conjunct2, THEN conjunct1]
lemmas rename_def_id [simp] = rename_term_id_aux[THEN conjunct2, THEN conjunct2, THEN conjunct1]
lemmas rename_defs_id [simp] = rename_term_id_aux[THEN conjunct2, THEN conjunct2, THEN conjunct2]

lemma def_label_rename [simp]: "def_label (rename_def f d) = def_label d"
  by (cases d) simp_all

lemma get_def_rename:
  "get_def a (rename_defs f ds) = map_option (rename_def f) (get_def a ds)"
  by (induction a ds rule: get_def.induct) simp_all

lemma defs_hasnt_rename:
  "defs_hasnt (rename_defs f ds) a \<longleftrightarrow> defs_hasnt ds a"
  by (simp add: defs_hasnt_def get_def_rename)

fun rename_objctx where
  "rename_objctx f objctx_empty = objctx_empty"
| "rename_objctx f (objctx_lit x T) = objctx_lit (f x) (rename_typ f T)"
| "rename_objctx f (objctx_heap x T) = objctx_heap (f x) (rename_typ f T)"

definition term_renaming where
  "term_renaming md f g e g' e' \<longleftrightarrow>
    type_renaming md f g e g' e' \<and> (\<forall>x. ctx_vis g x \<longrightarrow> ctx_vis g' (f x))"

lemma term_renaming_type:
  "term_renaming md f g e g' e' \<Longrightarrow> type_renaming md f g e g' e'"
  unfolding term_renaming_def by blast

lemma term_renaming_vis:
  "term_renaming md f g e g' e' \<Longrightarrow> ctx_vis g x \<Longrightarrow> ctx_vis g' (f x)"
  unfolding term_renaming_def by blast

lemma term_renaming_push:
  assumes map: "term_renaming md f g e g' e'" and fresh: "f x |\<notin>| ctx_dom g'"
  shows "term_renaming md f (ctx_push g x k T) e (ctx_push g' (f x) k (rename_typ f T)) e'"
proof -
  have type: "type_renaming md f (ctx_push g x k T) e (ctx_push g' (f x) k (rename_typ f T)) e'"
    by (rule type_renaming_push[OF term_renaming_type[OF map] fresh])
  have lift: "ctx_vis (ctx_push g' (f x) k (rename_typ f T)) (f z)" if "ctx_vis g z" for z
    using term_renaming_vis[OF map that] by (cases "f z = f x") (auto intro: ctx_vis.intros)
  show ?thesis unfolding term_renaming_def
    using type by (auto elim!: ctx_vis_push_cases intro: ctx_vis.intros lift)
qed

lemma ty_var_hide:
  assumes "ty_var md g objctx_empty e x T"
  shows "ty_var md (ctx_hide g) objctx_empty e x T"
proof -
  have r: "type_renaming md id g e (ctx_hide g) e"
    unfolding type_renaming_def renv_renames_def
    by (intro conjI exI[of _ "{||}"]) (auto intro: ty_var_var ctx_binds.intros(3) tyq_var_binds)
  from ty_var_rename[OF assms r] show ?thesis by simp
qed

lemma term_renaming_hide:
  "term_renaming md f g e g' e' \<Longrightarrow> term_renaming md f (ctx_hide g) e (ctx_hide g') e'"
  unfolding term_renaming_def type_renaming_def
  by (auto elim!: ctx_vis_hide_cases ctx_binds_hide_cases intro: ty_var_hide)

lemma viewpoint_adapt_rename:
  assumes "viewpoint_adapt md x g objctx_empty e T U" "type_renaming md f g e g' e'"
  shows "viewpoint_adapt md (f x) g' objctx_empty e' (rename_typ f T) (rename_typ f U)"
  using assms unfolding viewpoint_adapt_def
  apply (cases "mode_viewpoint_adaptation' md")
  apply (auto elim!: viewpoint_adapt_cap.cases)
  subgoal premises p for A C
    by (rule viewpoint_adapt_cap_strip_combine[OF ty_incap_rename[OF p(4) p(1)] ty_capbnd_rename[OF p(5) p(1)]])
  done

fun objctx_lit_name_fresh where
  "objctx_lit_name_fresh f g' (objctx_lit x T) = (f x |\<notin>| ctx_dom g')"
| "objctx_lit_name_fresh f g' objctx_empty = True"
| "objctx_lit_name_fresh f g' (objctx_heap x T) = True"

lemma term_renaming_obj:
  "term_renaming md f g e g' e' \<Longrightarrow> objctx_lit_name_fresh f g' go \<Longrightarrow>
    term_renaming md f (ctx_obj g go) e (ctx_obj g' (rename_objctx f go)) e'"
  apply (cases go)
  apply simp_all
  subgoal premises p for x T
    using term_renaming_push[OF p(1,2), of v_self "open_rec_typ 0 x T"] by simp
  done

lemma rename_objlit_type:
  "rename_typ f (objlit_type md T) = objlit_type md (rename_typ f T)"
  by (cases "mode_objlit_refcaps' md") simp_all


lemma term_renaming_method:
  assumes map: "term_renaming md f g e g' e'" and self: "objctx_lit_name_fresh f g' go"
    and arg: "f z |\<notin>| ctx_dom (ctx_obj g' (rename_objctx f go))"
    and recv: "f x |\<notin>| ctx_dom (ctx_obj g' (rename_objctx f go))"
    and different: "f x \<noteq> f z"
  shows "term_renaming md f (ctx_obj_met md g go z S x T) e
    (ctx_obj_met md g' (rename_objctx f go) (f z) (rename_typ f S) (f x) (rename_typ f T)) e'"
proof -
  let ?vis = "\<lambda>g. if mode_visibility' md = mode_visibility_hide_method then ctx_hide g else g"
  have base: "term_renaming md f (?vis (ctx_obj g go)) e (?vis (ctx_obj g' (rename_objctx f go))) e'"
    using term_renaming_obj[OF map self] by (auto intro: term_renaming_hide)
  have arg': "f z |\<notin>| ctx_dom (?vis (ctx_obj g' (rename_objctx f go)))" using arg by simp
  have with_arg: "term_renaming md f (ctx_push (?vis (ctx_obj g go)) z v_par S) e
    (ctx_push (?vis (ctx_obj g' (rename_objctx f go))) (f z) v_par (rename_typ f S)) e'"
    by (rule term_renaming_push[OF base arg'])
  have recv': "f x |\<notin>| ctx_dom (ctx_push (?vis (ctx_obj g' (rename_objctx f go))) (f z) v_par (rename_typ f S))"
    using recv different by simp
  note push = term_renaming_push[OF with_arg recv', of v_recv]
  show ?thesis
  proof (cases go)
    case objctx_empty
    with push[of "open_rec_typ 0 z T"] show ?thesis by (cases "mode_visibility' md = mode_visibility_hide_method") (simp_all add: ctx_obj_met_def)
  next
    case (objctx_lit y V)
    with push[of "typ_and (open_rec_typ 0 z T) (typ_and (open_rec_typ 0 y V) (open_rec_typ 0 x V))"]
    show ?thesis by (cases "mode_visibility' md = mode_visibility_hide_method") (simp_all add: ctx_obj_met_def)
  next
    case (objctx_heap y V)
    with push[of "typ_and (open_rec_typ 0 z T) (typ_and (open_rec_typ 0 y V) (open_rec_typ 0 x V))"]
    show ?thesis by (cases "mode_visibility' md = mode_visibility_hide_method") (simp_all add: ctx_obj_met_def)
  qed
qed

lemma term_renaming_fresh:
  assumes "term_renaming md f g e g' e'"
  obtains L where "\<And>x. x |\<notin>| L \<Longrightarrow> f x = x"
    "\<And>x. x |\<notin>| L \<Longrightarrow> x |\<notin>| ctx_dom g'"
  using type_renaming_fresh[OF term_renaming_type[OF assms]] by blast

lemma rename_typing_under_binder:
  assumes map: "term_renaming md f g e g' e'"
    and IH: "\<And>x. x |\<notin>| L \<Longrightarrow>
      term_renaming md f (ctx_push g x k A) e (ctx_push g' (f x) k (rename_typ f A)) e' \<Longrightarrow>
      P (f x) (rename_trm f (open_rec_trm i x b))"
  obtains K where "\<forall>x. x |\<notin>| K \<longrightarrow> P x
    (open_rec_trm i x (rename_trm f b))"
proof -
  obtain K where eq: "\<And>x. x |\<notin>| K \<Longrightarrow> f x = x"
    and fresh: "\<And>x. x |\<notin>| K \<Longrightarrow> x |\<notin>| ctx_dom g'"
    using term_renaming_fresh[OF map] by blast
  show thesis
  proof (rule that[of "L |\<union>| K"], intro allI impI)
    fix x
    assume "x |\<notin>| L |\<union>| K"
    then have x: "x |\<notin>| L" "x |\<notin>| K" by simp_all
    from eq[OF x(2)] fresh[OF x(2)] have "f x |\<notin>| ctx_dom g'" by simp
    from IH[OF x(1) term_renaming_push[OF map this]] eq[OF x(2)]
    show "P x (open_rec_trm i x (rename_trm f b))" by simp
  qed
qed


lemma ty_var_rename_shapes:
  assumes r: "type_renaming md f g e g' e'"
  shows "ty_var md g objctx_empty e x (typ_fun S U) \<Longrightarrow>
      ty_var md g' objctx_empty e' (f x) (typ_fun (rename_typ f S) (rename_typ f U))"
    "ty_var md g objctx_empty e x (typ_rcd (dec_fld a S U)) \<Longrightarrow>
      ty_var md g' objctx_empty e' (f x) (typ_rcd (dec_fld a (rename_typ f S) (rename_typ f U)))"
    "ty_var md g objctx_empty e x (mut_marker typ_bot) \<Longrightarrow>
      ty_var md g' objctx_empty e' (f x) (mut_marker typ_bot)"
    "ty_var md g objctx_empty e x (typ_rcd (dec_met m C S U)) \<Longrightarrow>
      ty_var md g' objctx_empty e' (f x) (typ_rcd (dec_met m (rename_typ f C) (rename_typ f S) (rename_typ f U)))"
    "ty_var md g objctx_empty e x (open_rec_typ 0 y C) \<Longrightarrow>
      ty_var md g' objctx_empty e' (f x) (open_rec_typ 0 (f y) (rename_typ f C))"
  by (drule ty_var_rename[OF _ r], simp)+

lemma rename_term_derivations:
  "(ty_trm md g go e t T \<longrightarrow> (\<forall>f g' e'. term_renaming md f g e g' e' \<longrightarrow>
    ty_trm md g' (rename_objctx f go) e' (rename_trm f t) (rename_typ f T))) \<and>
   (ty_lit m h ho r l U \<longrightarrow> (\<forall>f h' r'. term_renaming m f h r h' r' \<longrightarrow>
    ty_lit m h' (rename_objctx f ho) r' (rename_lit f l) (rename_typ f U))) \<and>
   (ty_def n j jo s d D \<longrightarrow> (\<forall>f j' s'. term_renaming n f j s j' s' \<longrightarrow>
    objctx_lit_name_fresh f j' jo \<longrightarrow>
    ty_def n j' (rename_objctx f jo) s' (rename_def f d) (rename_dec f D))) \<and>
   (ty_defs p k ko q ds V \<longrightarrow> (\<forall>f k' q'. term_renaming p f k q k' q' \<longrightarrow>
    objctx_lit_name_fresh f k' ko \<longrightarrow>
    ty_defs p k' (rename_objctx f ko) q' (rename_defs f ds) (rename_typ f V)))"
  apply (rule ty_trm_ty_lit_ty_def_ty_defs.induct)
  apply (auto simp: rename_objlit_type defs_hasnt_rename
    intro: ty_trm_ty_lit_ty_def_ty_defs.intros ty_trm_call[unfolded One_nat_def]
      term_renaming_vis ty_var_rename ty_var_rename_shapes subtyp_rename viewpoint_adapt_rename
      term_renaming_obj term_renaming_type
    dest: term_renaming_type)
  apply ((rule ty_trm_call[unfolded One_nat_def]), (auto intro: term_renaming_vis ty_var_rename_shapes ty_var_rename term_renaming_type))+
  subgoal premises p for md g e t S L b T f g' e'
  proof -
    obtain K where body: "\<forall>x. x |\<notin>| K \<longrightarrow>
        ty_trm md (ctx_push g' x v_let (rename_typ f S)) objctx_empty e'
          (open_rec_trm 0 x (rename_trm f b)) (rename_typ f T)"
      by (rule rename_typing_under_binder[OF p(4), where L=L and A=S and k=v_let and i=0 and b=b
          and P="\<lambda>x u. ty_trm md (ctx_push g' x v_let (rename_typ f S)) objctx_empty e' u (rename_typ f T)"])
        (use p(3) in \<open>simp; blast\<close>)
    from p(2,4) have input: "ty_trm md g' objctx_empty e' (rename_trm f t) (rename_typ f S)" by blast
    show ?thesis by (rule ty_trm_let[OF input body])
  qed
  subgoal premises p for md g e l S L b T f g' e'
  proof -
    obtain K where body: "\<forall>x. x |\<notin>| K \<longrightarrow>
        ty_trm md (ctx_push g' x v_let (rename_typ f S)) objctx_empty e'
          (open_rec_trm 0 x (rename_trm f b)) (rename_typ f T)"
      by (rule rename_typing_under_binder[OF p(4), where L=L and A=S and k=v_let and i=0 and b=b
          and P="\<lambda>x u. ty_trm md (ctx_push g' x v_let (rename_typ f S)) objctx_empty e' u (rename_typ f T)"])
        (use p(3) in \<open>simp; blast\<close>)
    from p(2,4) have input: "ty_lit md g' objctx_empty e' (rename_lit f l) (rename_typ f S)" by blast
    show ?thesis by (rule ty_trm_lit[OF input body])
  qed
  subgoal premises p for md L g S e t T f g' e'
  proof -
    obtain K where body: "\<forall>x. x |\<notin>| K \<longrightarrow>
        ty_trm md (ctx_push g' x v_par (rename_typ f S)) objctx_empty e'
          (open_rec_trm 0 x (rename_trm f t)) (open_rec_typ 0 x (rename_typ f T))"
      by (rule rename_typing_under_binder[OF p(3), where L=L and A=S and k=v_par and i=0 and b=t
          and P="\<lambda>x u. ty_trm md (ctx_push g' x v_par (rename_typ f S)) objctx_empty e' u (open_rec_typ 0 x (rename_typ f T))"])
        (use p(2) in \<open>simp; blast\<close>)
    show ?thesis by (rule ty_lit_fun[OF _ body]) (simp add: p(1))
  qed
  subgoal premises p for L md g R e ds f g' e'
  proof -
    obtain K where eq: "\<And>x. x |\<notin>| K \<Longrightarrow> f x = x"
      and fresh: "\<And>x. x |\<notin>| K \<Longrightarrow> x |\<notin>| ctx_dom g'"
      using term_renaming_fresh[OF p(3)] by blast
    show ?thesis
    proof (rule ty_lit_obj[where vL="L |\<union>| K"])
      show "typ_indep (avar_b 0) (rename_typ f R)" using p(2) by simp
      show "\<forall>x. x |\<notin>| L |\<union>| K \<longrightarrow>
        ty_defs md g' (objctx_lit x (rename_typ f R)) e'
          (open_rec_defs 0 x (rename_defs f ds)) (open_rec_typ 0 x (rename_typ f R))"
      proof (intro allI impI)
        fix x
        assume "x |\<notin>| L |\<union>| K"
        then have x: "x |\<notin>| L" "x |\<notin>| K" by simp_all
        from eq[OF x(2)] fresh[OF x(2)] have "f x |\<notin>| ctx_dom g'" by simp
        with x(1) p(1,3) have "ty_defs md g' (objctx_lit (f x) (rename_typ f R)) e'
          (open_rec_defs 0 (f x) (rename_defs f ds)) (open_rec_typ 0 (f x) (rename_typ f R))"
          by blast
        with eq[OF x(2)] show "ty_defs md g' (objctx_lit x (rename_typ f R)) e'
          (open_rec_defs 0 x (rename_defs f ds)) (open_rec_typ 0 x (rename_typ f R))" by simp
      qed
    qed
  qed
  subgoal premises p for L e S T md g go a f g' e'
  proof -
    obtain K where eq: "\<And>x. x |\<notin>| K \<Longrightarrow> f x = x"
      using term_renaming_fresh[OF p(2)] by blast
    show ?thesis
    proof (rule ty_def_typ[where vL="L |\<union>| K"], intro allI impI)
      fix x
      assume "x |\<notin>| L |\<union>| K"
      then have x: "x |\<notin>| L" "x |\<notin>| K" by simp_all
      from p(1) x(1) have "tyq_typ e (open_rec_typ 0 x S) (open_rec_typ 0 x T)" by blast
      from type_renaming_tyq[OF term_renaming_type[OF p(2)] this] eq[OF x(2)]
      show "tyq_typ e' (open_rec_typ 0 x (rename_typ f S)) (open_rec_typ 0 x (rename_typ f T))" by simp
    qed
  qed
  subgoal premises p for L md g go Z C e b T m f g' e'
  proof -
    obtain K where eq: "\<And>x. x |\<notin>| K \<Longrightarrow> f x = x"
      using term_renaming_fresh[OF p(2)] by blast
    let ?N = "L |\<union>| K |\<union>| ctx_dom (ctx_obj g' (rename_objctx f go))"
    show ?thesis
    proof (rule ty_def_met[unfolded One_nat_def, where vL="?N"], intro allI impI)
      fix z x
      assume fresh: "z |\<notin>| ?N" "x \<noteq> z" "x |\<notin>| ?N"
      then have names: "f x = x" "f z = z" by (auto intro: eq)
      from term_renaming_method[OF p(2,3), of z x Z C] fresh names have map:
        "term_renaming md f (ctx_obj_met md g go z Z x C) e
          (ctx_obj_met md g' (rename_objctx f go) z (rename_typ f Z) x (rename_typ f C)) e'"
        by simp
      from fresh have "z |\<notin>| L" "x |\<notin>| L" by simp_all
      with p(1) fresh(2) map have
        "ty_trm md (ctx_obj_met md g' (rename_objctx f go) z (rename_typ f Z) x (rename_typ f C))
          objctx_empty e' (open_rec_trm 0 (f z) (open_rec_trm (Suc 0) (f x) (rename_trm f b)))
          (open_rec_typ 0 (f z) (open_rec_typ (Suc 0) (f x) (rename_typ f T)))" by blast
      then show "ty_trm md (ctx_obj_met md g' (rename_objctx f go) z (rename_typ f Z) x (rename_typ f C))
          objctx_empty e' (open_rec_trm 0 z (open_rec_trm (Suc 0) x (rename_trm f b)))
          (open_rec_typ 0 z (open_rec_typ (Suc 0) x (rename_typ f T)))"
        using names by simp
    qed
  qed
  done

lemmas ty_trm_rename = rename_term_derivations[THEN conjunct1, rule_format]
lemmas ty_lit_rename = rename_term_derivations[THEN conjunct2, THEN conjunct1, rule_format]
lemmas ty_def_rename = rename_term_derivations[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
lemmas ty_defs_rename = rename_term_derivations[THEN conjunct2, THEN conjunct2, THEN conjunct2, rule_format]


lemma term_renaming_bind:
  assumes base: "term_renaming md f g e g' e'"
    and var: "ty_var md g' objctx_empty e' (f x) (rename_typ f T)"
    and vis: "ctx_vis g' (f x)"
  shows "term_renaming md f (ctx_push g x k T) e g' e'"
proof -
  have lookup: "ty_var md g' objctx_empty e' (f y) (rename_typ f U)"
    if h: "ctx_binds y U (ctx_push g x k T)" for y U
    using h by (cases rule: ctx_binds_push_cases)
      (insert var, auto intro: type_renaming_lookup[OF term_renaming_type[OF base]])
  have visible: "ctx_vis g' (f y)" if h: "ctx_vis (ctx_push g x k T) y" for y
    using h vis by (auto elim!: ctx_vis_push_cases intro: term_renaming_vis[OF base])
  from base lookup visible show ?thesis unfolding term_renaming_def type_renaming_def by blast
qed

lemma term_renaming_replace_free:
  assumes dom: "z |\<notin>| ctx_dom g" and vals: "z |\<notin>| ctx_collect_values fv_typ g"
    and renv: "z |\<notin>| dom_env e" "z |\<notin>| fv_values (\<lambda>x. {|x|}) e"
  shows "term_renaming md (id(z := w)) g e g e"
proof -
  have "type_renaming md id g e g e"
    unfolding type_renaming_def renv_renames_def
    by (intro conjI exI[of _ "{||}"]) (auto intro: ty_var_var tyq_var_binds)
  then have type: "type_renaming md (id(z := w)) g e g e"
    by (rule type_renaming_upd[OF _ dom vals renv])
  have "ctx_vis g ((id(z := w)) x)" if "ctx_vis g x" for x
    using that ctx_vis_dom[OF that] dom by auto
  with type show ?thesis unfolding term_renaming_def by blast
qed

lemma instantiate_let_body:
  assumes body: "\<forall>x. x |\<notin>| L \<longrightarrow>
    ty_trm md (ctx_push g x v_let S) objctx_empty e (open_rec_trm 0 x t) T"
    and w: "ty_trm md g objctx_empty e (trm_var (avar_f w)) S" and weak: "ctx_weakens g"
  shows "ty_trm md g objctx_empty e (open_rec_trm 0 w t) T"
proof -
  let ?N = "L |\<union>| fv_trm t |\<union>| fv_typ S |\<union>| fv_typ T |\<union>| ctx_dom g
    |\<union>| ctx_collect_values fv_typ g |\<union>| dom_env e |\<union>| fv_values (\<lambda>x. {|x|}) e"
  obtain x where fresh: "x |\<notin>| ?N" by (rule choose_fresh_var[of ?N])
  let ?f = "id(x := w)"
  from fresh have dom: "x |\<notin>| ctx_dom g" "x |\<notin>| ctx_collect_values fv_typ g"
    "x |\<notin>| dom_env e" "x |\<notin>| fv_values (\<lambda>x. {|x|}) e" by simp_all
  from fresh have fv: "x |\<notin>| fv_trm t" "x |\<notin>| fv_typ S" "x |\<notin>| fv_typ T"
    and x: "x |\<notin>| L" by simp_all
  from body x have opened: "ty_trm md (ctx_push g x v_let S) objctx_empty e (open_rec_trm 0 x t) T" by blast
  have w': "ty_var md g objctx_empty e (?f x) (rename_typ ?f S)"
    using variable_term_ty_var[OF w] fv(2) by (simp add: rename_type_upd)
  from ty_var_has_binding[OF variable_term_ty_var[OF w]] obtain U where "ctx_binds w U g" by blast
  from ctx_binds_visible[OF this weak] have vis: "ctx_vis g (?f x)" by simp
  have trm_same: "rename_trm ?f t = rename_trm id t"
    by (rule rename_term_cong(1)) (use fv(1) in auto)
  have typ_same: "rename_typ ?f T = rename_typ id T" by (rule rename_type_upd[OF fv(3)])
  from ty_trm_rename[OF opened term_renaming_bind[OF term_renaming_replace_free[OF dom] w' vis]]
  show ?thesis by (simp only: rename_term_open rename_objctx.simps trm_same typ_same
      rename_trm_id rename_typ_id fun_upd_same)
qed

lemma open_avar_twice:
  "open_rec_avar i x (open_rec_avar i y a) = open_rec_avar i y a"
  by (cases a) auto

lemma open_type_twice_aux:
  "(\<forall>i x y. open_rec_typ i x (open_rec_typ i y T) = open_rec_typ i y T) \<and>
   (\<forall>i x y. open_rec_dec i x (open_rec_dec i y D) = open_rec_dec i y D)"
  by (rule typ_dec.induct) (auto simp: open_avar_twice)

lemmas open_type_twice = open_type_twice_aux[THEN conjunct1, rule_format]

lemma open_term_twice_aux:
  "(\<forall>i x y. open_rec_trm i x (open_rec_trm i y t) = open_rec_trm i y t) \<and>
   (\<forall>i x y. open_rec_lit i x (open_rec_lit i y l) = open_rec_lit i y l) \<and>
   (\<forall>i x y. open_rec_def i x (open_rec_def i y d) = open_rec_def i y d) \<and>
   (\<forall>i x y. open_rec_defs i x (open_rec_defs i y ds) = open_rec_defs i y ds)"
  by (rule trm_lit_decl_defs.induct) (auto simp: open_avar_twice open_type_twice)

lemmas open_trm_twice = open_term_twice_aux[THEN conjunct1, rule_format]

lemma open_term_commute_aux:
  "(\<forall>i j x y. i \<noteq> j \<longrightarrow>
     open_rec_trm i x (open_rec_trm j y t) = open_rec_trm j y (open_rec_trm i x t)) \<and>
   (\<forall>i j x y. i \<noteq> j \<longrightarrow>
     open_rec_lit i x (open_rec_lit j y l) = open_rec_lit j y (open_rec_lit i x l)) \<and>
   (\<forall>i j x y. i \<noteq> j \<longrightarrow>
     open_rec_def i x (open_rec_def j y d) = open_rec_def j y (open_rec_def i x d)) \<and>
   (\<forall>i j x y. i \<noteq> j \<longrightarrow>
     open_rec_defs i x (open_rec_defs j y ds) = open_rec_defs j y (open_rec_defs i x ds))"
  by (rule trm_lit_decl_defs.induct) (auto simp: open_avar_commute open_type_commute)

lemmas open_trm_commute = open_term_commute_aux[THEN conjunct1, rule_format]

lemma ty_config_pop_let:
  assumes typed: "ty_config md g (config_mk (trm_var (avar_f w)) (stack_cons (frame_let b) fs) h e lv) T"
  shows "ty_config md g (config_mk (open_rec_trm 0 w b) fs h e
    (fv_config (config_mk (trm_var (avar_f w)) (stack_cons (frame_let b) fs) h e lv))) T"
proof -
  let ?old = "config_mk (trm_var (avar_f w)) (stack_cons (frame_let b) fs) h e lv"
  let ?new = "config_mk (open_rec_trm 0 w b) fs h e (fv_config ?old)"
  from typed obtain S where inert: "inert md g" and heap: "heap_correspond md g e h"
    and stack: "ty_stack md g e S (stack_cons (frame_let b) fs) T"
    and vars: "all_tfree_k tfree_stack g (stack_cons (frame_let b) fs) v_ref"
      "all_tfree_k tfree_trm g (trm_var (avar_f w)) v_ref"
    and w: "ty_trm md g objctx_empty e (trm_var (avar_f w)) S"
    and dom: "ctx_dom g |\<subseteq>| fv_config ?old"
    and tys: "ctx_collect_values fv_typ g |\<subseteq>| fv_config ?old"
    and ret: "fv_typ T |\<subseteq>| fv_config ?old"
    and live: "\<exists>x. x |\<in>| lv" and seal: "\<forall>x. ctx_seal_rec 0 x g = g"
    and closed: "config_closed ?old" "rd_closed open_rec_typ T"
    by (cases rule: ty_config.cases) auto
  from stack obtain U L where rest: "ty_stack md g e U fs T"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow>
      ty_trm md (ctx_push g x v_let S) objctx_empty e (open_rec_trm 0 x b) U"
    by (cases rule: ty_stack.cases) auto
  from heap have weak: "ctx_weakens g" by (simp add: heap_correspond_def)
  have b: "ty_trm md g objctx_empty e (open_rec_trm 0 w b) U"
    by (rule instantiate_let_body[OF body w weak])
  have kinds: "all_tfree_k tfree_stack g fs v_ref" "all_tfree_k tfree_trm g (open_rec_trm 0 w b) v_ref"
    using vars by (auto simp: all_tfree_k_def dest!: tfree_open_cases
        intro: tfree_trm_tfree_lit_tfree_def_tfree_defs.intros tfree_stack.intros)
  from closed(1) have s: "rd_closed stack_open (stack_cons (frame_let b) fs)" and h: "heap_closed h"
    by (auto elim: config_closed.cases)
  from s have tail: "rd_closed stack_open fs" and body_closed: "open_rec_trm (Suc i) x b = b" for i x
    by (auto simp: rd_closed_def)
  have "rd_closed open_rec_trm (open_rec_trm 0 w b)"
  unfolding rd_closed_def
  proof (intro allI)
    fix n x
    show "open_rec_trm n x (open_rec_trm 0 w b) = open_rec_trm 0 w b"
    proof (cases n)
      case 0
      then show ?thesis by (simp add: open_trm_twice)
    next
      case (Suc j)
      from open_trm_commute[OF Suc_not_Zero, of j x w b] body_closed[of j x] Suc
      show ?thesis by simp
    qed
  qed
  from config_closed.intros[OF this tail h] have closed': "config_closed ?new" .
  have fv: "fv_config ?old |\<subseteq>| fv_config ?new" by auto
  have live': "\<exists>x. x |\<in>| fv_config ?old" using live by auto
  show ?thesis
    by (rule ty_config.intros[OF inert heap rest kinds(1) b kinds(2) refl
      order_trans[OF dom fv] order_trans[OF tys fv] order_trans[OF ret fv]
      live' seal closed' closed(2)])
qed

lemma incap_nocap_subtyp:
  assumes "ty_incap md g objctx_empty e T U"
  shows "subtyp md g objctx_empty e typ_nocap U"
proof -
  have "(ty_var m f fo r x V \<longrightarrow> True) \<and> (subtyp m f fo r A B \<longrightarrow> True) \<and>
    (ty_incap md g objctx_empty e T U \<longrightarrow> subtyp md g objctx_empty e typ_nocap U)"
    for m f fo r x V A B
    apply (rule ty_var_subtyp_ty_incap.induct)
    by (auto intro: subtyp_refl subtyp_top subtyp_nocap_bnd subtyp_nocap_typ subtyp_nocap_fld
        subtyp_nocap_met subtyp_nocap_fun subtyp_and2 subtyp_trans[OF _ subtyp_or11])
  with assms show ?thesis by blast
qed

lemma subtyp_join_nocap_meet:
  "subtyp md g objctx_empty e (typ_and (typ_or S typ_nocap) (typ_or T typ_nocap))
    (typ_or (typ_and S T) typ_nocap)"
proof (rule subtyp_trans[OF subtyp_dist], rule subtyp_or2)
  have swap: "subtyp md g objctx_empty e (typ_and (typ_or S typ_nocap) T) (typ_and T (typ_or S typ_nocap))"
    by (intro subtyp_and2 subtyp_and11 subtyp_and12)
  have left: "subtyp md g objctx_empty e (typ_and T S) (typ_or (typ_and S T) typ_nocap)"
    by (rule subtyp_trans[OF subtyp_and2[OF subtyp_and12 subtyp_and11] subtyp_or11])
  have cap: "subtyp md g objctx_empty e (typ_and T typ_nocap) (typ_or (typ_and S T) typ_nocap)"
    by (rule subtyp_trans[OF subtyp_and12 subtyp_or12])
  show "subtyp md g objctx_empty e (typ_and (typ_or S typ_nocap) T) (typ_or (typ_and S T) typ_nocap)"
    by (rule subtyp_trans[OF swap subtyp_trans[OF subtyp_dist subtyp_or2[OF left cap]]])
  show "subtyp md g objctx_empty e (typ_and (typ_or S typ_nocap) typ_nocap) (typ_or (typ_and S T) typ_nocap)"
    by (rule subtyp_trans[OF subtyp_and12 subtyp_or12])
qed

lemma ty_var_collapse_nocap:
  assumes "ty_var md g objctx_empty e x (typ_or T typ_nocap)"
    and "subtyp md g objctx_empty e typ_nocap T"
  shows "ty_var md g objctx_empty e x T"
  by (rule ty_var_sub[OF assms(1) subtyp_or2[OF subtyp_refl assms(2)]])

lemma ty_var_retarget_nocap:
  assumes var: "ty_var md g objctx_empty e x T" and eq: "tyq_var e x y"
    and incap: "mode_has_incap' md"
    and base: "\<And>A. ctx_binds x A g \<Longrightarrow> ty_var md g objctx_empty e y (typ_or A typ_nocap)"
  shows "ty_var md g objctx_empty e y (typ_or T typ_nocap)"
proof -
  have "(ty_var m f fo r x T \<longrightarrow>
    (\<forall>y. tyq_var r x y \<longrightarrow> mode_has_incap' m \<longrightarrow>
      (\<forall>A. ctx_binds x A f \<longrightarrow> ty_var m f fo r y (typ_or A typ_nocap))
      \<longrightarrow> ty_var m f fo r y (typ_or T typ_nocap))) \<and>
    (subtyp n h ho s A B \<longrightarrow> True) \<and> (ty_incap p k ko q U V \<longrightarrow> True)"
    for m f fo r x T n h ho s A B p k ko q U V
    apply (rule ty_var_subtyp_ty_incap.induct)
    apply auto
    subgoal premises p for m f r x R y
    proof -
      from p have "ty_incap m f objctx_empty r (open_rec_typ 0 x R) (open_rec_typ 0 x R)" by blast
      then have n: "subtyp m f objctx_empty r typ_nocap (open_rec_typ 0 x R)"
        by (rule incap_nocap_subtyp)
      have "ty_var m f objctx_empty r y (typ_or (open_rec_typ 0 x R) typ_nocap)"
        using p by blast
      then have "ty_var m f objctx_empty r y (open_rec_typ 0 x R)"
        by (rule ty_var_collapse_nocap[OF _ n])
      with p have "ty_var m f objctx_empty r y (typ_bnd R)" by (meson ty_rec_intro_retarget)
      then show ?thesis by (rule ty_var_sub[OF _ subtyp_or11])
    qed
    subgoal by (meson ty_var_collapse_nocap subtyp_nocap_bnd ty_rec_elim_retarget ty_var_sub subtyp_or11)
    subgoal by (meson ty_var_and ty_var_sub subtyp_join_nocap_meet)
    subgoal by (meson ty_var_sub subtyp_or2 subtyp_or12 subtyp_or11 subtyp_trans)
    subgoal by (meson ty_var_mut_top ty_var_sub subtyp_or11)
    done
  with var eq incap base show ?thesis by blast
qed

lemma heap_reference_incap_transfer:
  assumes mode: "mode_has_mutability' md"
    and partition: "mode_top_nm' md \<noteq> mode_top_nm_none"
    and heap: "heap_correspond md g e h" and bind: "binds v z e"
    and typed: "ty_var md g objctx_empty e z U" and strip: "ty_incap md g objctx_empty e U V"
  shows "ty_var md g objctx_empty e v V"
proof -
  from heap_correspond_alias_record[OF mode heap bind] obtain R C where
    ref: "ctx_binds v (typ_and (typ_bnd R) (mut_marker C)) g" and
    loc: "ctx_binds z (typ_and (typ_bnd R) (mut_marker typ_bot)) g" .
  have split: "subtyp md g objctx_empty e typ_top (typ_or (mut_marker typ_bot) typ_nocap)"
  proof -
    have "subtyp md g objctx_empty e typ_top (typ_or typ_nocap (mut_marker typ_bot))"
      using partition by (cases "mode_top_nm' md") (auto intro: subtyp_nocap_mut_top_boundless subtyp_nocap_mut_top_complement)
    then show ?thesis by (rule subtyp_trans[OF _ subtyp_or2[OF subtyp_or12 subtyp_or11]])
  qed
  have initial: "ty_var md g objctx_empty e v (typ_or (typ_and (typ_bnd R) (mut_marker typ_bot)) typ_nocap)"
  proof -
    have "subtyp md g objctx_empty e (typ_and (typ_bnd R) (mut_marker C))
      (typ_and (typ_bnd R) (typ_or (mut_marker typ_bot) typ_nocap))"
      by (rule subtyp_and2[OF subtyp_and11 subtyp_trans[OF subtyp_top split]])
    then have "ty_var md g objctx_empty e v (typ_and (typ_bnd R) (typ_or (mut_marker typ_bot) typ_nocap))"
      by (rule ty_var_sub[OF ty_var_var[OF ref]])
    moreover have "subtyp md g objctx_empty e (typ_and (typ_bnd R) (typ_or (mut_marker typ_bot) typ_nocap))
      (typ_or (typ_and (typ_bnd R) (mut_marker typ_bot)) typ_nocap)"
      by (rule subtyp_trans[OF subtyp_dist subtyp_or2[OF subtyp_or11 subtyp_trans[OF subtyp_and12 subtyp_or12]]])
    ultimately show ?thesis by (rule ty_var_sub)
  qed
  have no_cap: "subtyp md g objctx_empty e typ_nocap V" by (rule incap_nocap_subtyp[OF strip])
  have "ty_var md g objctx_empty e z V" by (rule ty_var_sub[OF typed incap_supertype[OF strip]])
  moreover have "tyq_var e z v" by (rule tyq_var_sym[OF tyq_var_binds[OF bind]])
  moreover have "mode_has_incap' md"
    using mode by (cases md) (simp_all add: mode_has_mutability'_def mode_has_incap'_def mode_incap'_def)
  moreover have "ty_var md g objctx_empty e v (typ_or A typ_nocap)" if "ctx_binds z A g" for A
    using ctx_binds_unique[OF that loc] initial by simp
  ultimately have "ty_var md g objctx_empty e v (typ_or V typ_nocap)" by (rule ty_var_retarget_nocap)
  then show ?thesis by (rule ty_var_collapse_nocap[OF _ no_cap])
qed


lemma typed_field_value_upper:
  assumes mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and inert: "inert md g" and recv: "binds w x e"
    and obj: "binds x (item_obj ds) h" and def: "defs_has ds (def_fld a (avar_f z))"
    and view: "ty_var md g objctx_empty e w (typ_rcd (dec_fld a S U))"
  shows "ty_var md g objctx_empty e z U"
proof -
  from heap_correspond_alias_record[OF mode heap recv] obtain R C where
    bind: "ctx_binds x (typ_and (typ_bnd R) (mut_marker typ_bot)) g" by blast
  have view': "ty_var md g objctx_empty e x (typ_rcd (dec_fld a S U))"
    by (rule heap_alias_ty_var[OF mode heap recv view])
  from inert_field_bounds[OF mode heap inert bind view'] obtain A B where entry:
    "record_lookup (label_fld a) (open_rec_typ 0 x R) = Some (dec_fld a A B)"
    and widen: "subtyp md g objctx_empty e B U" by blast
  from heap_correspond_location_field[OF mode heap obj def] obtain R' C' V where
    binding: "ctx_binds x (typ_and (typ_bnd R') C') g"
    and exact: "record_lookup (label_fld a) (open_rec_typ 0 x R') = Some (dec_fld a V V)"
    and value_type: "ty_var md g objctx_empty e z V" .
  from ctx_binds_unique[OF bind binding] have "R' = R" by simp
  with entry exact have "V = B" by simp
  with ty_var_sub[OF value_type] widen show ?thesis by simp
qed

lemma inert_method_bounds:
  assumes mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h" and inert: "inert md g"
    and binding: "ctx_binds x (typ_and (typ_bnd R) (mut_marker C0)) g"
    and view: "ty_var md g objctx_empty e x (typ_rcd (dec_met m C Z U))"
  obtains A B V where "record_lookup (label_met m) (open_rec_typ 0 x R) = Some (dec_met m A B V)"
    "method_contract md g e A B V C Z U"
proof -
  have sound: "ty_var md g objctx_empty e x (typ_rcd (dec_met m C Z U)) \<longrightarrow>
    md = md \<longrightarrow> g = g \<longrightarrow> e = e \<longrightarrow>
    (\<forall>n k. observes md g e n x k (typ_rcd (dec_met m C Z U)))"
    by (rule observes_induction[OF mode heap, THEN conjunct1])
       (rule observes_bound_variable[OF mode heap inert])
  with view have "observes md g e 0 x False (typ_rcd (dec_met m C Z U))" by blast
  then show thesis using that by (auto simp: observation_constructors ctx_binds_lookup_type[OF binding])
qed

lemma method_definition_at_location:
  assumes heap: "heap_correspond md g e h" and loc: "binds x (item_obj ds) h"
    and binding: "ctx_binds x (typ_and (typ_bnd R) (mut_marker C)) g"
    and def: "defs_has ds (def_met m t)"
    and entry: "record_lookup (label_met m) (open_rec_typ 0 x R) = Some D"
  shows "ty_def md g (objctx_heap x R) e (def_met m t) D"
proof -
  from heap binds_in_dom_env[OF loc] have item: "ty_item_s md g e h x" unfolding heap_correspond_def by blast
  from item obtain S E where bind: "ctx_binds x (typ_and (typ_bnd S) E) g" and
    typed: "ty_defs md g (objctx_heap x S) e ds (open_rec_typ 0 x S)"
    using loc by (cases rule: ty_item_s.cases) (auto simp: binds_def)
  have "S = R" using ctx_binds_unique[OF bind binding] by simp
  with typed have "ty_defs md g (objctx_heap x R) e ds (open_rec_typ 0 x R)" by simp
  from typed_defs_lookup[OF this, of "label_met m"] def entry show ?thesis by (simp add: defs_has_def)
qed

lemma term_renaming_from_hidden:
  "type_renaming md f g e g' e' \<Longrightarrow> term_renaming md f (ctx_hide g) e g' e'"
  unfolding term_renaming_def type_renaming_def
  by (auto elim!: ctx_binds_hide_cases ctx_vis_hide_cases)

lemma instantiate_heap_method:
  assumes hidden: "mode_visibility' md = mode_visibility_hide_method"
    and weak: "ctx_weakens g"
    and method: "ty_def md g (objctx_heap p R) e (def_met m t) (dec_met m C Z U)"
    and arg: "ty_var md g objctx_empty e v Z"
    and recv: "ty_var md g objctx_empty e w
      (typ_and (open_rec_typ 0 v C) (typ_and (open_rec_typ 0 p R) (open_rec_typ 0 w R)))"
  shows "ty_trm md g objctx_empty e (open_rec_trm 0 v (open_rec_trm 1 w t))
    (open_rec_typ 0 v (open_rec_typ 1 w U))"
proof -
  from method obtain L where body:
    "\<forall>a. a |\<notin>| L \<longrightarrow> (\<forall>b. b \<noteq> a \<longrightarrow> b |\<notin>| L \<longrightarrow>
      ty_trm md (ctx_obj_met md g (objctx_heap p R) a Z b C) objctx_empty e
        (open_rec_trm 0 a (open_rec_trm 1 b t)) (open_rec_typ 0 a (open_rec_typ 1 b U)))"
    by (cases rule: ty_def.cases) auto
  let ?N = "finsert p (typing_names g e |\<union>| L |\<union>| fv_typ C |\<union>| fv_typ Z |\<union>| fv_typ R
    |\<union>| fv_typ U |\<union>| fv_trm t)"
  obtain a where a: "a |\<notin>| ?N" by (rule choose_fresh_var[of ?N])
  obtain b where b: "b |\<notin>| finsert a ?N" by (rule choose_fresh_var[of "finsert a ?N"])
  let ?f = "id(a := v, b := w)"
  let ?A = "ctx_push (ctx_hide g) a v_par Z"
  let ?C = "typ_and (open_rec_typ 0 a C) (typ_and (open_rec_typ 0 p R) (open_rec_typ 0 b R))"
  from a b have names: "a |\<notin>| typing_names g e" "b |\<notin>| typing_names g e"
    and L: "a |\<notin>| L" "b |\<notin>| L" and distinct: "b \<noteq> a" by simp_all
  have map: "term_renaming md ?f (ctx_hide g) e g e"
    by (rule term_renaming_from_hidden[OF type_renaming_fresh_updates[OF names]])
  have img: "?f a = v" "?f b = w" "?f p = p" using a b by simp_all
  from a b have fixed: "rename_typ ?f C = C" "rename_typ ?f Z = Z" "rename_typ ?f R = R" "rename_typ ?f U = U"
    by (simp_all add: rename_typ_fresh_updates)
  have fixed_t: "rename_trm ?f t = t"
  proof -
    have "rename_trm ?f t = rename_trm id t"
      by (rule rename_term_cong(1)) (use a b in auto)
    then show ?thesis by simp
  qed
  have vis_v: "ctx_vis g v" and vis_w: "ctx_vis g w"
    using ty_var_has_binding[OF arg] ty_var_has_binding[OF recv] weak by (blast intro: ctx_binds_visible)+
  from arg vis_v have v: "ty_var md g objctx_empty e (?f a) (rename_typ ?f Z)" "ctx_vis g (?f a)"
    by (simp_all only: img fixed)
  have first: "term_renaming md ?f ?A e g e" by (rule term_renaming_bind[OF map v])
  from recv vis_w have w: "ty_var md g objctx_empty e (?f b) (rename_typ ?f ?C)" "ctx_vis g (?f b)"
    by (simp_all only: rename_typ.simps rename_type_open img fixed)
  have method_ctx: "ctx_obj_met md g (objctx_heap p R) a Z b C = ctx_push ?A b v_recv ?C"
    by (simp add: ctx_obj_met_def hidden)
  have second: "term_renaming md ?f (ctx_obj_met md g (objctx_heap p R) a Z b C) e g e"
    unfolding method_ctx by (rule term_renaming_bind[OF first w])
  from body L distinct have typed: "ty_trm md (ctx_obj_met md g (objctx_heap p R) a Z b C) objctx_empty e
    (open_rec_trm 0 a (open_rec_trm 1 b t)) (open_rec_typ 0 a (open_rec_typ 1 b U))" by blast
  from ty_trm_rename[OF typed second] show ?thesis
    by (simp only: rename_objctx.simps rename_term_open rename_type_open img fixed fixed_t)
qed

lemma call_typing_view:
  assumes "ty_trm md g objctx_empty e (trm_call (avar_f w) m (avar_f v)) T"
  obtains C Z U where
    "ty_var md g objctx_empty e w (typ_rcd (dec_met m C Z U))"
    "ty_var md g objctx_empty e v Z"
    "ty_var md g objctx_empty e w (open_rec_typ 0 v C)"
    "subtyp md g objctx_empty e (open_rec_typ 0 v (open_rec_typ 1 w U)) T"
proof -
  from assms have "\<exists>C Z U. ty_var md g objctx_empty e w (typ_rcd (dec_met m C Z U))
    \<and> ty_var md g objctx_empty e v Z \<and> ty_var md g objctx_empty e w (open_rec_typ 0 v C)
    \<and> subtyp md g objctx_empty e (open_rec_typ 0 v (open_rec_typ 1 w U)) T"
    apply (induction "trm_call (avar_f w) m (avar_f v)" T rule: ty_trm_ty_lit_ty_def_ty_defs.inducts(1))
    apply (auto intro: subtyp_refl)
    by (meson subtyp_trans)+
  then show thesis using that by blast
qed

lemma call_result_typing:
  assumes mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h" and inert: "inert md g"
    and recv: "binds w x e" and obj: "binds x (item_obj ds) h" and method: "defs_has ds (def_met m t)"
    and typed: "ty_trm md g objctx_empty e (trm_call (avar_f w) m (avar_f v)) T"
  shows "ty_trm md g objctx_empty e (open_rec_trm 0 v (open_rec_trm 1 w t)) T"
proof -
  from call_typing_view[OF typed] obtain C Z U where signature:
    "ty_var md g objctx_empty e w (typ_rcd (dec_met m C Z U))" and arg: "ty_var md g objctx_empty e v Z"
    and recv_type: "ty_var md g objctx_empty e w (open_rec_typ 0 v C)"
    and result: "subtyp md g objctx_empty e (open_rec_typ 0 v (open_rec_typ 1 w U)) T" .
  from heap_correspond_alias_record[OF mode heap recv] obtain R D where
    ref: "ctx_binds w (typ_and (typ_bnd R) (mut_marker D)) g"
    and loc: "ctx_binds x (typ_and (typ_bnd R) (mut_marker typ_bot)) g" .
  have signature_loc: "ty_var md g objctx_empty e x (typ_rcd (dec_met m C Z U))"
    by (rule heap_alias_ty_var[OF mode heap recv signature])
  from inert_method_bounds[OF mode heap inert loc signature_loc] obtain C0 Z0 U0 where entry:
    "record_lookup (label_met m) (open_rec_typ 0 x R) = Some (dec_met m C0 Z0 U0)"
    and contract: "method_contract md g e C0 Z0 U0 C Z U" .
  have def: "ty_def md g (objctx_heap x R) e (def_met m t) (dec_met m C0 Z0 U0)"
    by (rule method_definition_at_location[OF heap obj loc method entry])
  from contract arg recv_type have bounds:
    "subtyp md g objctx_empty e Z Z0"
    "subtyp md g objctx_empty e (open_rec_typ 0 v C) (open_rec_typ 0 v C0)"
    "subtyp md g objctx_empty e (open_rec_typ 0 v (open_rec_typ 1 w U0)) (open_rec_typ 0 v (open_rec_typ 1 w U))"
    unfolding method_contract_def by blast+
  from inert_mutability_binds[OF mode inert loc] have indep: "typ_indep (avar_b 0) R" by blast
  have self: "ty_var md g objctx_empty e w (open_rec_typ 0 w R)"
    by (rule ty_rec_elim[OF ty_var_sub[OF ty_var_var[OF ref] subtyp_and11] indep])
  have self_loc: "ty_var md g objctx_empty e w (open_rec_typ 0 x R)"
    by (rule ty_var_sub[OF self subtyp_tyq[OF tyq_open_indep[OF indep tyq_var_binds[OF recv]]]])
  have receiver:
    "ty_var md g objctx_empty e w (typ_and (open_rec_typ 0 v C0)
      (typ_and (open_rec_typ 0 x R) (open_rec_typ 0 w R)))"
    by (rule ty_var_and[OF ty_var_sub[OF recv_type bounds(2)] ty_var_and[OF self_loc self]])
  have hidden: "mode_visibility' md = mode_visibility_hide_method"
    using mode by (cases md) (simp_all add: mode_has_mutability'_def mode_visibility'_def)
  from heap have weak: "ctx_weakens g" by (simp add: heap_correspond_def)
  have "ty_trm md g objctx_empty e (open_rec_trm 0 v (open_rec_trm 1 w t))
    (open_rec_typ 0 v (open_rec_typ 1 w U0))"
    by (rule instantiate_heap_method[OF hidden weak def ty_var_sub[OF arg bounds(1)] receiver])
  from ty_trm_sub[OF this subtyp_trans[OF bounds(3) result]] show ?thesis .
qed


lemma def_label_open [simp]: "def_label (open_rec_def i x d) = def_label d"
  by (cases d) simp_all

lemma get_def_open:
  "get_def a (open_rec_defs i x ds) = map_option (open_rec_def i x) (get_def a ds)"
  by (induction a ds rule: get_def.induct) simp_all

lemma heap_method_closed:
  assumes closed: "heap_closed h" and obj: "binds y (item_obj ds) h"
    and def: "defs_has ds (def_met m t)"
  shows "open_rec_trm (Suc (Suc i)) x t = t"
proof -
  from obj have "(y,item_obj ds) \<in> set h" unfolding binds_def by (rule map_of_SomeD)
  with closed have "rd_closed item_open (item_obj ds)" unfolding heap_closed_members by blast
  then have "open_rec_defs i x ds = ds" by (simp add: rd_closed_def)
  with get_def_open[of "label_met m" i x ds] def show ?thesis by (simp add: defs_has_def)
qed

lemma opened_heap_method_closed:
  assumes "heap_closed h" "binds y (item_obj ds) h" "defs_has ds (def_met m t)"
  shows "rd_closed open_rec_trm (open_rec_trm 0 v (open_rec_trm 1 w t))"
proof (unfold rd_closed_def, intro allI)
  fix n x
  let ?t = "open_rec_trm 1 w t"
  show "open_rec_trm n x (open_rec_trm 0 v ?t) = open_rec_trm 0 v ?t"
  proof (cases n)
    case 0
    then show ?thesis by (simp add: open_trm_twice)
  next
    case (Suc k)
    have "open_rec_trm n x (open_rec_trm 0 v ?t) = open_rec_trm 0 v (open_rec_trm n x ?t)"
      by (rule open_trm_commute) (simp add: Suc)
    also have "open_rec_trm n x ?t = ?t"
    proof (cases k)
      case 0
      with Suc show ?thesis by (simp add: open_trm_twice)
    next
      case (Suc j)
      with \<open>n = Suc k\<close> have n: "n = Suc (Suc j)" by simp
      have "open_rec_trm n x ?t = open_rec_trm 1 w (open_rec_trm n x t)"
        by (rule open_trm_commute) (simp add: n)
      then show ?thesis using heap_method_closed[OF assms, of j x] n by simp
    qed
    finally show ?thesis .
  qed
qed

lemma ty_config_call:
  assumes mode: "mode_has_mutability' md"
    and typed: "ty_config md g (config_mk (trm_call (avar_f w) m (avar_f v)) fs h e lv) T"
    and recv: "binds w x e" and obj: "binds x (item_obj ds) h" and method: "defs_has ds (def_met m t)"
  shows "ty_config md g (config_mk (open_rec_trm 0 v (open_rec_trm 1 w t)) fs h e
    (fv_config (config_mk (trm_call (avar_f w) m (avar_f v)) fs h e lv))) T"
proof -
  let ?old = "config_mk (trm_call (avar_f w) m (avar_f v)) fs h e lv"
  let ?new = "config_mk (open_rec_trm 0 v (open_rec_trm 1 w t)) fs h e (fv_config ?old)"
  from typed obtain U where inert: "inert md g" and heap: "heap_correspond md g e h"
    and stack: "ty_stack md g e U fs T"
    and vars: "all_tfree_k tfree_stack g fs v_ref"
      "all_tfree_k tfree_trm g (trm_call (avar_f w) m (avar_f v)) v_ref"
    and call: "ty_trm md g objctx_empty e (trm_call (avar_f w) m (avar_f v)) U"
    and dom: "ctx_dom g |\<subseteq>| fv_config ?old"
    and tys: "ctx_collect_values fv_typ g |\<subseteq>| fv_config ?old"
    and ret: "fv_typ T |\<subseteq>| fv_config ?old"
    and live: "\<exists>x. x |\<in>| lv" and seal: "\<forall>x. ctx_seal_rec 0 x g = g"
    and closed: "config_closed ?old" "rd_closed open_rec_typ T"
    by (cases rule: ty_config.cases) auto
  have body: "ty_trm md g objctx_empty e (open_rec_trm 0 v (open_rec_trm 1 w t)) U"
    by (rule call_result_typing[OF mode heap inert recv obj method call])
  have kinds: "all_tfree_k tfree_trm g (open_rec_trm 0 v (open_rec_trm 1 w t)) v_ref"
  proof (unfold all_tfree_k_def, intro allI impI)
    fix z
    assume "tfree_trm z (open_rec_trm 0 v (open_rec_trm 1 w t))"
    then have "tfree_trm z t \<or> z = v \<or> z = w" by (auto dest!: tfree_open_cases)
    moreover have "\<not> tfree_trm z t" by (rule typed_heap_method_no_free[OF mode heap obj method])
    ultimately show "ctx_k g z v_ref" using vars(2)
      by (auto simp: all_tfree_k_def intro: tfree_trm_call_l tfree_trm_call_r)
  qed
  from closed(1) have h: "heap_closed h" and fs: "rd_closed stack_open fs" by (auto elim: config_closed.cases)
  from config_closed.intros[OF opened_heap_method_closed[OF h obj method] fs h]
  have closed': "config_closed ?new" .
  have fv: "fv_config ?old |\<subseteq>| fv_config ?new" by auto
  have live': "\<exists>x. x |\<in>| fv_config ?old" using live by auto
  show ?thesis
    by (rule ty_config.intros[OF inert heap stack vars(1) body kinds refl
      order_trans[OF dom fv] order_trans[OF tys fv] order_trans[OF ret fv]
      live' seal closed' closed(2)])
qed


definition same_heap_record where
  "same_heap_record g e x y \<longleftrightarrow>
    (\<exists>R A B. ctx_binds x (typ_and (typ_bnd R) (mut_marker A)) g \<and>
      ctx_binds y (typ_and (typ_bnd R) (mut_marker B)) g \<and> tyq_var e x y)"

definition shared_record_typing where
  "shared_record_typing g e x T \<longleftrightarrow>
    (\<forall>y. same_heap_record g e x y \<longrightarrow> ty_var rodot g objctx_empty e y T)"

lemma shared_record_typing_top:
  "shared_record_typing g e x typ_top"
  unfolding shared_record_typing_def same_heap_record_def
  by (meson subtyp_top ty_var_sub ty_var_var)

lemma shared_record_typing_widen:
  "shared_record_typing g e x S \<Longrightarrow> subtyp rodot g objctx_empty e S T \<Longrightarrow>
    shared_record_typing g e x T"
  unfolding shared_record_typing_def by (meson ty_var_sub)

lemma shared_record_typing_and:
  "shared_record_typing g e x S \<Longrightarrow> shared_record_typing g e x T \<Longrightarrow>
    shared_record_typing g e x (typ_and S T)"
  unfolding shared_record_typing_def by (meson ty_var_and)

lemma shared_record_typing_or:
  "shared_record_typing g e x S \<Longrightarrow> shared_record_typing g e x (typ_or S T)"
  "shared_record_typing g e x T \<Longrightarrow> shared_record_typing g e x (typ_or S T)"
  by (meson shared_record_typing_widen subtyp_or11 subtyp_or12)+

lemma shared_record_typing_tyq:
  "tyq_typ e S T \<Longrightarrow> shared_record_typing g e x S = shared_record_typing g e x T"
  by (meson shared_record_typing_widen subtyp_tyq tyq_typ_symmetric)

lemma shared_record_exact_bnd:
  assumes bind: "ctx_binds x (typ_and (typ_bnd R) (mut_marker C)) g"
  shows "shared_record_typing g e x (typ_bnd R)"
proof (unfold shared_record_typing_def, intro allI impI)
  fix y
  assume "same_heap_record g e x y"
  then obtain U A B where x: "ctx_binds x (typ_and (typ_bnd U) (mut_marker A)) g"
    and y: "ctx_binds y (typ_and (typ_bnd U) (mut_marker B)) g"
    unfolding same_heap_record_def by blast
  from ctx_binds_unique[OF x bind] have "U = R" by simp
  with ty_var_sub[OF ty_var_var[OF y] subtyp_and11] show "ty_var rodot g objctx_empty e y (typ_bnd R)" by simp
qed

lemma shared_record_exact_open:
  assumes bind: "ctx_binds x (typ_and (typ_bnd R) (mut_marker C)) g"
    and indep: "typ_indep (avar_b 0) R"
  shows "shared_record_typing g e x (open_rec_typ 0 x R)"
proof (unfold shared_record_typing_def, intro allI impI)
  fix y
  assume same: "same_heap_record g e x y"
  then have eq: "tyq_var e x y" unfolding same_heap_record_def by blast
  from same shared_record_exact_bnd[OF bind] have "ty_var rodot g objctx_empty e y (typ_bnd R)"
    unfolding shared_record_typing_def by blast
  from ty_rec_elim_retarget[OF eq indep this] show "ty_var rodot g objctx_empty e y (open_rec_typ 0 x R)" .
qed

inductive structural_observation for
  atom :: "var \<Rightarrow> bool \<Rightarrow> dec \<Rightarrow> bool" and
  no_cap :: "var \<Rightarrow> bool \<Rightarrow> bool" and
  projection :: "avar \<Rightarrow> typ_label \<Rightarrow> avar \<Rightarrow> typ option" and
  bound :: "var \<Rightarrow> typ \<Rightarrow> bool"
where
  structural_obs_top: "structural_observation atom no_cap projection bound x k typ_top"
| structural_obs_record: "atom x k D \<Longrightarrow> structural_observation atom no_cap projection bound x k (typ_rcd D)"
| structural_obs_and: "structural_observation atom no_cap projection bound x k T \<Longrightarrow>
    structural_observation atom no_cap projection bound x k U \<Longrightarrow>
    structural_observation atom no_cap projection bound x k (typ_and T U)"
| structural_obs_or_left: "structural_observation atom no_cap projection bound x k T \<Longrightarrow>
    structural_observation atom no_cap projection bound x k (typ_or T U)"
| structural_obs_or_right: "structural_observation atom no_cap projection bound x k U \<Longrightarrow>
    structural_observation atom no_cap projection bound x k (typ_or T U)"
| structural_obs_sel: "projection a l b = Some T \<Longrightarrow> structural_observation atom no_cap projection bound x k T \<Longrightarrow>
    structural_observation atom no_cap projection bound x k (typ_sel a l b)"
| structural_obs_bnd_record: "bound x T \<Longrightarrow> structural_observation atom no_cap projection bound x False (open_rec_typ 0 x T) \<Longrightarrow>
    structural_observation atom no_cap projection bound x True (open_rec_typ 0 x T) \<Longrightarrow>
    structural_observation atom no_cap projection bound x False (typ_bnd T)"
| structural_obs_bnd_cap: "structural_observation atom no_cap projection bound x True (typ_bnd T)"
| structural_obs_nocap: "no_cap x k \<Longrightarrow> structural_observation atom no_cap projection bound x k typ_nocap"

inductive_cases structural_observation_cases:
  "structural_observation A N P B x k (typ_rcd D)"
  "structural_observation A N P B x k (typ_and T U)"
  "structural_observation A N P B x k (typ_or T U)"
  "structural_observation A N P B x k (typ_sel a l b)"
  "structural_observation A N P B x False (typ_bnd T)"
  "structural_observation A N P B x k typ_nocap"
  "structural_observation A N P B x k typ_bot"
  "structural_observation A N P B x k (typ_fun T U)"

lemma structural_observation_constructors:
  "structural_observation A N P B x k (typ_rcd D) \<longleftrightarrow> A x k D"
  "structural_observation A N P B x k (typ_and T U) \<longleftrightarrow>
    structural_observation A N P B x k T \<and> structural_observation A N P B x k U"
  "structural_observation A N P B x k (typ_or T U) \<longleftrightarrow>
    structural_observation A N P B x k T \<or> structural_observation A N P B x k U"
  "structural_observation A N P B x k (typ_sel a l b) \<longleftrightarrow>
    (\<exists>T. P a l b = Some T \<and> structural_observation A N P B x k T)"
  "structural_observation A N P B x False (typ_bnd T) \<longleftrightarrow>
    B x T \<and> structural_observation A N P B x False (open_rec_typ 0 x T) \<and>
    structural_observation A N P B x True (open_rec_typ 0 x T)"
  "structural_observation A N P B x k typ_nocap \<longleftrightarrow> N x k"
  "\<not> structural_observation A N P B x k typ_bot"
  "structural_observation A N P B x k typ_top"
  "\<not> structural_observation A N P B x k (typ_fun T U)"
  "structural_observation A N P B x True (typ_bnd T)"
  by (auto elim!: structural_observation_cases intro: structural_obs_top structural_obs_record structural_obs_and structural_obs_or_left structural_obs_or_right
      structural_obs_sel structural_obs_bnd_record structural_obs_bnd_cap structural_obs_nocap)


lemma structural_observation_bnd:
  "structural_observation A N P B x k (typ_bnd T) \<longleftrightarrow>
    k \<or> (B x T \<and> structural_observation A N P B x False (open_rec_typ 0 x T) \<and>
                  structural_observation A N P B x True (open_rec_typ 0 x T))"
  by (cases k) (simp_all add: structural_observation_constructors)

lemma structural_observation_tyq:
  assumes q: "tyq_typ e T U"
    and atoms: "\<And>D E x k. tyq_typ e (typ_rcd D) (typ_rcd E) \<Longrightarrow> A x k D = A x k E"
    and project: "\<And>x y a b. tyq_var e x y \<Longrightarrow>
      P (avar_f x) (typ_label_normal a) b = P (avar_f y) (typ_label_normal a) b"
    and bnd: "\<And>T U x. tyq_typ e (typ_bnd T) (typ_bnd U) \<Longrightarrow> B x T = B x U"
  shows "\<forall>x k. structural_observation A N P B x k T = structural_observation A N P B x k U"
proof -
  have "\<forall>x k. structural_observation A N P B x k T = structural_observation A N P B x k U"
    if "tyq_typ r T U" "r = e" for r T U
    using that
    apply (induction rule: tyq_typ.induct)
    apply (auto simp: structural_observation_constructors structural_observation_bnd project elim!: typ_andor.cases)
    by (meson atoms bnd tyq_typ_fld tyq_typ_typ tyq_typ_bnd tyq_typ_met[unfolded One_nat_def])+
  then show ?thesis using q by blast
qed

fun refcap_declaration where
  "refcap_declaration (dec_typ (typ_label_refcap l) S T) = True"
| "refcap_declaration _ = False"

definition structural_atom where
  "structural_atom g e H x k D \<longleftrightarrow> model_atom rodot g e H x k D \<and>
    (k \<or> refcap_declaration D \<or> shared_record_typing g e x (typ_rcd D))"

primrec observes_structure ::
  "ctx \<Rightarrow> renv \<Rightarrow> nat \<Rightarrow> var \<Rightarrow> bool \<Rightarrow> typ \<Rightarrow> bool" where
  "observes_structure g e 0 = structural_observation (structural_atom g e None) (\<lambda>x k. k)
    (model_projection g e) (\<lambda>x T. shared_record_typing g e x (typ_bnd T))"
| "observes_structure g e (Suc n) = structural_observation (structural_atom g e (Some (observes_structure g e n))) (\<lambda>x k. k)
    (model_projection g e) (\<lambda>x T. shared_record_typing g e x (typ_bnd T))"

definition previous_structure where
  "previous_structure g e n = (case n of 0 \<Rightarrow> None | Suc j \<Rightarrow> Some (observes_structure g e j))"

lemma observes_structure_unfold:
  "observes_structure g e n = structural_observation (structural_atom g e (previous_structure g e n)) (\<lambda>x k. k)
    (model_projection g e) (\<lambda>x T. shared_record_typing g e x (typ_bnd T))"
  by (cases n) (simp_all add: previous_structure_def)

lemma observes_structure_lattice:
  "observes_structure g e n x k typ_top"
  "\<not> observes_structure g e n x k typ_bot"
  "observes_structure g e n x k (typ_and S T) \<longleftrightarrow> observes_structure g e n x k S \<and> observes_structure g e n x k T"
  "observes_structure g e n x k (typ_or S T) \<longleftrightarrow> observes_structure g e n x k S \<or> observes_structure g e n x k T"
  "observes_structure g e n x k (typ_bnd T) \<longleftrightarrow> k \<or> (shared_record_typing g e x (typ_bnd T)
    \<and> observes_structure g e n x False (open_rec_typ 0 x T) \<and> observes_structure g e n x True (open_rec_typ 0 x T))"
  "observes_structure g e n x k typ_nocap \<longleftrightarrow> k"
  by (simp_all add: observes_structure_unfold structural_observation_constructors structural_observation_bnd)

lemma refcap_declaration_label:
  "refcap_declaration (dec_typ l S T) \<longleftrightarrow> (\<exists>a. l = typ_label_refcap a)"
  by (cases l) auto

lemma structural_atom_tyq:
  assumes q: "tyq_typ e (typ_rcd D) (typ_rcd E)"
    and cong: "\<And>F S T. H = Some F \<Longrightarrow> tyq_typ e S T \<Longrightarrow> \<forall>x k. F x k S = F x k T"
  shows "structural_atom g e H x k D = structural_atom g e H x k E"
proof -
  have "refcap_declaration D = refcap_declaration E"
    using q by (cases rule: tyq_typ.cases)
      (auto simp: refcap_declaration_label elim!: typ_nulary.cases typ_andor.cases)
  then show ?thesis
    by (simp add: structural_atom_def model_atom_tyq[OF q cong] shared_record_typing_tyq[OF q])
qed

lemma observes_structure_tyq:
  assumes heap: "heap_correspond rodot g e h" and equiv: "tyq_typ e S T"
  shows "\<forall>x k. observes_structure g e n x k S = observes_structure g e n x k T"
  using equiv
proof (induction n arbitrary: S T)
  case (0 S T)
  show ?case unfolding observes_structure_unfold[of g e 0]
  proof (rule structural_observation_tyq[OF "0.prems"])
    fix D E x k
    assume "tyq_typ e (typ_rcd D) (typ_rcd E)"
    then show "structural_atom g e (previous_structure g e 0) x k D =
      structural_atom g e (previous_structure g e 0) x k E"
      by (rule structural_atom_tyq) (simp add: previous_structure_def)
  qed (erule projection_alias[OF heap], erule shared_record_typing_tyq)
next
  case (Suc n S T)
  show ?case unfolding observes_structure_unfold[of g e "Suc n"]
  proof (rule structural_observation_tyq[OF Suc.prems])
    fix D E x k
    assume "tyq_typ e (typ_rcd D) (typ_rcd E)"
    then show "structural_atom g e (previous_structure g e (Suc n)) x k D =
      structural_atom g e (previous_structure g e (Suc n)) x k E"
      by (rule structural_atom_tyq) (use Suc.IH in \<open>auto simp: previous_structure_def\<close>)
  qed (erule projection_alias[OF heap], erule shared_record_typing_tyq)
qed


lemma observes_structure_selector:
  assumes bound: "\<forall>n k. observes_structure g e n w k (typ_rcd (dec_typ l S T))"
  shows "observes_structure g e n x k (open_rec_typ 0 y S) \<Longrightarrow>
      observes_structure g e n x k (typ_sel (avar_f w) l (avar_f y))"
    "observes_structure g e n x k (typ_sel (avar_f w) l (avar_f y)) \<Longrightarrow>
      observes_structure g e n x k (open_rec_typ 0 y T)"
proof -
  have bounds: "\<exists>U. model_projection g e (avar_f w) l (avar_f y) = Some U \<and>
    (observes_structure g e n x k (open_rec_typ 0 y S) \<longrightarrow> observes_structure g e n x k U) \<and>
    (observes_structure g e n x k U \<longrightarrow> observes_structure g e n x k (open_rec_typ 0 y T))"
  proof (cases l)
    case (typ_label_normal a)
    from bound have "observes_structure g e (Suc n) w False (typ_rcd (dec_typ l S T))" by blast
    with typ_label_normal show ?thesis
      by (auto simp: structural_observation_constructors structural_atom_def split: option.splits dec.splits)
  next
    case (typ_label_refcap a)
    from bound have "observes_structure g e (Suc n) w True (typ_rcd (dec_typ l S T))" by blast
    with typ_label_refcap show ?thesis
      by (auto simp: structural_observation_constructors structural_atom_def model_cap_interval_def)
  qed
  then show "observes_structure g e n x k (open_rec_typ 0 y S) \<Longrightarrow>
      observes_structure g e n x k (typ_sel (avar_f w) l (avar_f y))"
    by (simp only: observes_structure_unfold[of g e n] structural_observation_constructors; blast)
  assume "observes_structure g e n x k (typ_sel (avar_f w) l (avar_f y))"
  then obtain U where proj: "model_projection g e (avar_f w) l (avar_f y) = Some U"
    and u: "observes_structure g e n x k U"
    by (simp only: observes_structure_unfold[of g e n] structural_observation_constructors) blast
  from bounds obtain V where "model_projection g e (avar_f w) l (avar_f y) = Some V"
    and "observes_structure g e n x k V \<longrightarrow> observes_structure g e n x k (open_rec_typ 0 y T)"
    by blast
  with proj u show "observes_structure g e n x k (open_rec_typ 0 y T)" by simp
qed

lemma observes_structure_typ_weaken:
  assumes source: "observes_structure g e n x k (typ_rcd (dec_typ l S T))"
    and raw: "\<forall>y. subtyp rodot g objctx_empty e (open_rec_typ 0 y S') (open_rec_typ 0 y S)"
      "\<forall>y. subtyp rodot g objctx_empty e (open_rec_typ 0 y T) (open_rec_typ 0 y T')"
    and sem: "\<forall>y n x k. observes_structure g e n x k (open_rec_typ 0 y S') \<longrightarrow>
      observes_structure g e n x k (open_rec_typ 0 y S)"
      "\<forall>y n x k. observes_structure g e n x k (open_rec_typ 0 y T) \<longrightarrow>
      observes_structure g e n x k (open_rec_typ 0 y T')"
  shows "observes_structure g e n x k (typ_rcd (dec_typ l S' T'))"
proof -
  let ?H = "previous_structure g e n"
  from source have base: "model_atom rodot g e ?H x k (dec_typ l S T)"
    and ordinary: "k \<or> refcap_declaration (dec_typ l S T) \<or>
      shared_record_typing g e x (typ_rcd (dec_typ l S T))"
    by (simp_all add: observes_structure_unfold structural_observation_constructors structural_atom_def)
  have atom: "model_atom rodot g e ?H x k (dec_typ l S' T')"
    by (rule model_atom_typ_weaken[OF base raw]) (use sem in \<open>cases n; auto simp: previous_structure_def\<close>)+
  from subtyp_typ[OF raw] ordinary atom show ?thesis
    by (auto simp: observes_structure_unfold structural_observation_constructors structural_atom_def
        refcap_declaration_label intro: shared_record_typing_widen)
qed

lemma observes_structure_typ_merge:
  assumes A: "observes_structure g e n x k (typ_rcd (dec_typ l S T))"
    and B: "observes_structure g e n x k (typ_rcd (dec_typ l U V))"
  shows "observes_structure g e n x k (typ_rcd (dec_typ l (typ_or S U) (typ_and T V)))"
proof -
  let ?H = "previous_structure g e n"
  have base: "model_atom rodot g e ?H x k (dec_typ l S T)" "model_atom rodot g e ?H x k (dec_typ l U V)"
    using A B by (simp_all add: observes_structure_unfold structural_observation_constructors structural_atom_def)
  have atom: "model_atom rodot g e ?H x k (dec_typ l (typ_or S U) (typ_and T V))"
  proof (rule model_atom_typ_merge[OF base])
    fix F p b y
    assume eq: "?H = Some F"
    show "F p b (typ_or (open_rec_typ 0 y S) (open_rec_typ 0 y U)) =
      (F p b (open_rec_typ 0 y S) \<or> F p b (open_rec_typ 0 y U))"
    proof (cases n)
      case 0
      with eq show ?thesis by (simp add: previous_structure_def)
    next
      case (Suc j)
      with eq have "F = observes_structure g e j" by (simp add: previous_structure_def)
      then show ?thesis by (simp add: observes_structure_lattice)
    qed
  next
    fix F p b y
    assume eq: "?H = Some F"
    show "F p b (typ_and (open_rec_typ 0 y T) (open_rec_typ 0 y V)) =
      (F p b (open_rec_typ 0 y T) \<and> F p b (open_rec_typ 0 y V))"
    proof (cases n)
      case 0
      with eq show ?thesis by (simp add: previous_structure_def)
    next
      case (Suc j)
      with eq have "F = observes_structure g e j" by (simp add: previous_structure_def)
      then show ?thesis by (simp add: observes_structure_lattice)
    qed
  qed
  have "shared_record_typing g e x (typ_rcd (dec_typ l (typ_or S U) (typ_and T V)))"
    if "shared_record_typing g e x (typ_rcd (dec_typ l S T))"
      "shared_record_typing g e x (typ_rcd (dec_typ l U V))"
    by (rule shared_record_typing_widen[OF shared_record_typing_and[OF that] subtyp_typ_and])
  with A B atom show ?thesis
    by (auto simp: observes_structure_unfold structural_observation_constructors structural_atom_def refcap_declaration_label)
qed

lemma observes_structure_field_weaken:
  assumes "observes_structure g e n x k (typ_rcd (dec_fld a S T))"
    "subtyp rodot g objctx_empty e S' S" "subtyp rodot g objctx_empty e T T'"
  shows "observes_structure g e n x k (typ_rcd (dec_fld a S' T'))"
  using assms shared_record_typing_widen[OF _ subtyp_fld[OF assms(2-3)]]
  by (auto simp: observes_structure_unfold structural_observation_constructors structural_atom_def intro: subtyp_trans)

lemma observes_structure_method_weaken:
  assumes "observes_structure g e n x k (typ_rcd (dec_met m C Z R))"
    "subtyp rodot g objctx_empty e (typ_rcd (dec_met m C Z R)) (typ_rcd (dec_met m C' Z' R'))"
    "method_contract rodot g e C Z R C' Z' R'"
  shows "observes_structure g e n x k (typ_rcd (dec_met m C' Z' R'))"
  using assms shared_record_typing_widen[OF _ assms(2)]
  by (auto simp: observes_structure_unfold structural_observation_constructors structural_atom_def
      intro: subtyp_trans method_contract_trans)

lemma observes_structure_top_marker:
  "observes_structure g e n x k (mut_marker typ_top)"
  unfolding observes_structure_unfold[of g e n] structural_observation_constructors
  by (cases n) (auto simp: structural_atom_def previous_structure_def model_cap_interval_def
      observes_structure_lattice intro: subtyp_bot subtyp_top)

lemma observes_structure_nocap:
  "observes_structure g e n x k typ_nocap \<Longrightarrow> observes_structure g e n x k (typ_bnd T)"
  "observes_structure g e n x k typ_nocap \<Longrightarrow>
    observes_structure g e n x k (typ_rcd (dec_typ (typ_label_normal a) S T))"
  "observes_structure g e n x k typ_nocap \<Longrightarrow>
    observes_structure g e n x k (typ_rcd (dec_fld a S T))"
  "observes_structure g e n x k typ_nocap \<Longrightarrow>
    observes_structure g e n x k (typ_rcd (dec_met a C S T))"
  by (simp_all add: observes_structure_unfold structural_observation_constructors structural_atom_def)

lemma structural_record_intro:
  assumes "record_typ R labels"
    and "\<And>a D. record_lookup a R = Some D \<Longrightarrow> A x k D"
  shows "structural_observation A N P B x k R"
  using assms
proof (induction rule: record_typ.induct)
  case 1
  then show ?case by (auto simp: structural_observation_constructors)
next
  case (2 R labels D)
  have first: "structural_observation A N P B x k R"
  proof (rule "2.IH")
    fix a E
    assume lookup: "record_lookup a R = Some E"
    with record_lookup_labels[OF "2.hyps"(1), of a] "2.hyps"(3)
    have "a \<noteq> dec_label D" by auto
    then show "A x k E" using "2.prems"[of a E] lookup by simp
  qed
  from "2.prems"[of "dec_label D" D] first show ?case
    by (simp add: structural_observation_constructors)
qed

lemma structural_normal_member:
  assumes heap: "heap_correspond rodot g e h"
    and original: "ctx_binds x (typ_and (typ_bnd R) (mut_marker C)) g"
    and indep: "typ_indep (avar_b 0) R"
    and lookup: "record_lookup (label_typ (typ_label_normal a)) (open_rec_typ 0 x R) =
       Some (dec_typ (typ_label_normal a) S T)"
    and low: "S = typ_bot \<or> S = T"
  shows "model_atom rodot g e (previous_structure g e n) x k (dec_typ (typ_label_normal a) S T)"
proof -
  have mode: "mode_has_mutability' rodot" by (simp add: mode_has_mutability'_def)
  from tyq_record_lookup[OF record_alias_open[OF mode heap original indep],
      of "label_typ (typ_label_normal a)"] lookup
  have "rel_option (\<lambda>D E. tyq_typ e (typ_rcd D) (typ_rcd E))
    (Some (dec_typ (typ_label_normal a) S T)) (model_normal_decl g e x a)"
    by (simp add: model_normal_decl_def Let_def)
  then obtain D where looked: "model_normal_decl g e x a = Some D"
    and q: "tyq_typ e (typ_rcd (dec_typ (typ_label_normal a) S T)) (typ_rcd D)"
    by (cases "model_normal_decl g e x a") auto
  from q obtain B U where shape: "D = dec_typ (typ_label_normal a) B U"
    and high: "\<forall>y. tyq_typ e (open_rec_typ 0 y T) (open_rec_typ 0 y U)"
    by (cases rule: tyq_typ.cases) (auto elim!: typ_nulary.cases typ_andor.cases)
  have interval: "model_interval (previous_structure g e n) S (\<lambda>y. open_rec_typ 0 y U) T"
  proof (cases n)
    case 0
    then show ?thesis by (simp add: previous_structure_def)
  next
    case (Suc j)
    have equiv: "observes_structure g e j p b (open_rec_typ 0 y T) =
      observes_structure g e j p b (open_rec_typ 0 y U)" for p b y
      using observes_structure_tyq[OF heap high[rule_format, of y], of j] by blast
    show ?thesis using Suc low
      by (auto simp: previous_structure_def equiv observes_structure_lattice)
  qed
  show ?thesis using looked shape interval by simp
qed


lemma structural_model_record_member:
  assumes heap: "heap_correspond rodot g e h"
    and original: "ctx_binds x (typ_and (typ_bnd R) (mut_marker C)) g"
    and indep: "typ_indep (avar_b 0) R"
    and entry: "record_lookup (dec_label D) (open_rec_typ 0 x R) = Some D"
    and member: "record_dec D"
  shows "model_atom rodot g e (previous_structure g e n) x k D"
  using member entry
  apply (cases rule: record_dec.cases)
  apply (auto simp: ctx_binds_lookup_type[OF original] intro: subtyp_refl method_contract_refl)
  subgoal premises p for a t
    using structural_normal_member[OF heap original indep p(1) disjI2[OF refl], where n=n and k=k] p(3) by simp
  subgoal premises p for a t
    using structural_normal_member[OF heap original indep p(1) disjI1[OF refl], where n=n and k=k] p(3) by simp
  done

lemma structural_observes_bound_variable:
  assumes heap: "heap_correspond rodot g e h" and inert: "inert rodot g" and binding: "ctx_binds x T g"
  shows "observes_structure g e n x k T"
proof -
  have mode: "mode_has_mutability' rodot" by (simp add: mode_has_mutability'_def)
  from inert_mutability_binds[OF mode inert binding] obtain R C ls where
    T: "T = typ_and (typ_bnd R) (mut_marker C)" and row: "record_typ R ls" and indep: "typ_indep (avar_b 0) R" .
  from T binding have binds: "ctx_binds x (typ_and (typ_bnd R) (mut_marker C)) g" by simp
  have opened: "observes_structure g e n x q (open_rec_typ 0 x R)" for q
    unfolding observes_structure_unfold[of g e n]
  proof (rule structural_record_intro[OF record_typ_open[OF row]])
    fix a D
    assume entry: "record_lookup a (open_rec_typ 0 x R) = Some D"
    from record_typ_open[OF row] entry have dec: "record_dec D" by (rule record_lookup_record_dec)
    from record_lookup_dec_label[OF entry] have label: "dec_label D = a" .
    have atom: "model_atom rodot g e (previous_structure g e n) x q D"
      by (rule structural_model_record_member[OF heap binds indep _ dec]) (simp add: label entry)
    have "shared_record_typing g e x (typ_rcd D)"
      by (rule shared_record_typing_widen[OF shared_record_exact_open[OF binds indep] record_lookup_subtyp[OF entry]])
    with atom show "structural_atom g e (previous_structure g e n) x q D" by (simp add: structural_atom_def)
  qed
  have cap: "observes_structure g e n x k (mut_marker C)"
    unfolding observes_structure_unfold[of g e n] structural_observation_constructors
    by (cases n) (auto simp: previous_structure_def structural_atom_def ctx_binds_lookup_type[OF binds]
        model_cap_interval_def observes_structure_lattice intro: subtyp_refl subtyp_bot)
  from opened cap shared_record_exact_bnd[OF binds] show ?thesis by (simp add: T observes_structure_lattice)
qed

lemma structural_incap_output:
  assumes "ty_incap rodot g objctx_empty e T U" "observes_structure g e n x False U"
  shows "shared_record_typing g e x U"
proof -
  have "(ty_var m f fo r y A \<longrightarrow> True) \<and> (subtyp m' f' fo' r' B C \<longrightarrow> True) \<and>
    (ty_incap md j jo s T U \<longrightarrow> md = rodot \<longrightarrow> j = g \<longrightarrow> s = e \<longrightarrow>
      observes_structure g e n x False U \<longrightarrow> shared_record_typing g e x U)"
    for m f fo r y A m' f' fo' r' B C md j jo s
    apply (rule ty_var_subtyp_ty_incap.induct)
    by (auto simp: mode_incap'_def mode_has_fun'_def observes_structure_lattice
        observes_structure_unfold structural_observation_constructors structural_atom_def
        intro: shared_record_typing_top shared_record_typing_and shared_record_typing_or)
  with assms show ?thesis by blast
qed


lemma shared_record_rec_intro:
  assumes "shared_record_typing g e x (open_rec_typ 0 x R)" "typ_indep (avar_b 0) R"
    "ty_incap rodot g objctx_empty e (open_rec_typ 0 x R) (open_rec_typ 0 x R)"
  shows "shared_record_typing g e x (typ_bnd R)"
proof (unfold shared_record_typing_def, intro allI impI)
  fix y
  assume same: "same_heap_record g e x y"
  then have eq: "tyq_var e x y" unfolding same_heap_record_def by blast
  from same assms(1) have "ty_var rodot g objctx_empty e y (open_rec_typ 0 x R)"
    unfolding shared_record_typing_def by blast
  from ty_rec_intro_retarget[OF eq assms(2) this] assms(3)
  show "ty_var rodot g objctx_empty e y (typ_bnd R)" by simp
qed

lemma observes_structure_induction:
  assumes heap: "heap_correspond rodot g e h" and inert: "inert rodot g"
  shows "(ty_var m f fo r x T \<longrightarrow> m = rodot \<longrightarrow> f = g \<longrightarrow> r = e \<longrightarrow>
     (\<forall>n k. observes_structure g e n x k T)) \<and>
    (subtyp m' f' fo' r' A B \<longrightarrow> m' = rodot \<longrightarrow> f' = g \<longrightarrow> r' = e \<longrightarrow>
     (\<forall>n x k. observes_structure g e n x k A \<longrightarrow> observes_structure g e n x k B)) \<and>
    (ty_incap m'' f'' fo'' r'' S U \<longrightarrow> True)"
  apply (rule ty_var_subtyp_ty_incap.induct)
  apply (auto simp: observes_structure_lattice mode_has_fun'_def mode_has_incap'_def mode_incap'_def
    mode_top_nm'_def mode_mut_top'_def mode_sef'_def
    intro: structural_observes_bound_variable[OF heap inert]
      observes_structure_typ_weaken observes_structure_typ_merge observes_structure_top_marker
      observes_structure_field_weaken observes_structure_method_weaken observes_structure_nocap)
  subgoal premises p for x R k
  proof -
    have "observes_structure g e 0 x False (open_rec_typ 0 x R)" using p(3) by blast
    from structural_incap_output[OF p(5) this] have "shared_record_typing g e x (open_rec_typ 0 x R)" .
    from shared_record_rec_intro[OF this p(2,5)] p(4) show ?thesis by contradiction
  qed
  subgoal by (metis bool.exhaust)
  subgoal by (meson observes_structure_selector(1))
  subgoal by (meson observes_structure_selector(2))
  subgoal premises p for Z2 Z1 L C2 C1 R1 R2 m n x k
    apply (rule observes_structure_method_weaken[OF p(5)])
     apply (rule subtyp_met[unfolded One_nat_def, where vL=L]; use p in \<open>auto simp: mode_sef'_def\<close>)
    by (rule method_contract_intro[unfolded One_nat_def, where L=L]) (use p in auto)
  subgoal premises p for Z2 Z1 L C2 C1 R1 R2 m n x k
    apply (rule observes_structure_method_weaken[OF p(5)])
     apply (rule subtyp_met[unfolded One_nat_def, where vL=L]; use p in \<open>auto simp: mode_sef'_def\<close>)
    by (rule method_contract_intro[unfolded One_nat_def, where L=L]) (use p in auto)
  subgoal premises p for Z2 Z1 L C2 C1 R1 R2 m n x k
    apply (rule observes_structure_method_weaken[OF p(5)])
     apply (rule subtyp_met[unfolded One_nat_def, where vL=L]; use p in \<open>auto simp: mode_sef'_def\<close>)
    by (rule method_contract_intro[unfolded One_nat_def, where L=L]) (use p in auto)
  by (meson observes_structure_tyq[OF heap])

lemma structural_heap_reference_incap_transfer:
  assumes heap: "heap_correspond rodot g e h" and inert: "inert rodot g" and binding: "binds v z e"
    and typed: "ty_var rodot g objctx_empty e z U" and strip: "ty_incap rodot g objctx_empty e U V"
  shows "ty_var rodot g objctx_empty e v V"
proof -
  have value_type: "ty_var rodot g objctx_empty e z V" by (rule ty_var_sub[OF typed incap_supertype[OF strip]])
  have sound: "ty_var rodot g objctx_empty e z V \<longrightarrow> rodot = rodot \<longrightarrow>
    g = g \<longrightarrow> e = e \<longrightarrow> (\<forall>n k. observes_structure g e n z k V)"
    by (rule observes_structure_induction[OF heap inert, THEN conjunct1])
  from value_type sound have "observes_structure g e 0 z False V" by blast
  from structural_incap_output[OF strip this] have shared: "shared_record_typing g e z V" .
  have mode: "mode_has_mutability' rodot" by (simp add: mode_has_mutability'_def)
  from heap_correspond_alias_record[OF mode heap binding] obtain R C where
    v: "ctx_binds v (typ_and (typ_bnd R) (mut_marker C)) g"
    and z: "ctx_binds z (typ_and (typ_bnd R) (mut_marker typ_bot)) g" .
  from v z tyq_var_sym[OF tyq_var_binds[OF binding]] have "same_heap_record g e z v"
    unfolding same_heap_record_def by blast
  with shared show ?thesis unfolding shared_record_typing_def by blast
qed

lemma heap_reference_incap_transfer_all_modes:
  assumes mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h" and inert: "inert md g"
    and binding: "binds v z e" and typed: "ty_var md g objctx_empty e z U"
    and strip: "ty_incap md g objctx_empty e U V"
  shows "ty_var md g objctx_empty e v V"
proof (cases "mode_top_nm' md = mode_top_nm_none")
  case True
  with mode have "md = rodot" by (cases md) (simp_all add: mode_has_mutability'_def mode_top_nm'_def)
  with assms(2-6) show ?thesis by (metis structural_heap_reference_incap_transfer)
next
  case False
  show ?thesis by (rule heap_reference_incap_transfer[OF mode False heap binding typed strip])
qed

lemma read_return_typing:
  assumes mode: "mode_has_mutability' md"
    and heap: "heap_correspond md g e h" and inert: "inert md g"
    and recv: "binds w x e" and obj: "binds x (item_obj ds) h" and def: "defs_has ds (def_fld a (avar_f z))"
    and view: "ty_var md g objctx_empty e w (typ_rcd (dec_fld a S U))"
    and strip: "ty_incap md g objctx_empty e U V"
    and result: "subtyp md g objctx_empty e
      (typ_and V (mut_marker (typ_or C (typ_sel (avar_f w) (typ_label_refcap typ_refcap_mutability) (avar_b 0))))) T"
    and fresh: "v |\<notin>| ctx_dom g" "v |\<notin>| dom_env e"
      "v |\<notin>| ctx_collect_values fv_typ g" "v |\<notin>| fv_typ C" "v \<noteq> w"
  obtains g' where "heap_correspond md g' ((v,z)#e) h" "inert md g'"
    "ctx_extends g g'" "renv_extends e ((v,z)#e)"
    "ty_trm md g' objctx_empty ((v,z)#e) (trm_var (avar_f v)) T"
    "\<exists>R. ctx_binds z (typ_and (typ_bnd R) (mut_marker typ_bot)) g \<and>
      g' = ctx_push g v v_ref (typ_and (typ_bnd R)
         (mut_marker (typ_or C (typ_sel (avar_f w) (typ_label_refcap typ_refcap_mutability) (avar_b 0)))))"
proof -
  let ?D = "typ_or C (typ_sel (avar_f w) (typ_label_refcap typ_refcap_mutability) (avar_b 0))"
  let ?e = "(v,z)#e"
  have loc: "ctx_k g z v_loc" by (rule heap_field_location_kind[OF mode heap obj def])
  from inert_location_exact[OF mode inert loc] obtain R labels where
    bind: "ctx_binds z (typ_and (typ_bnd R) (mut_marker typ_bot)) g"
    and row: "record_typ R labels" "typ_indep (avar_b 0) R" .
  let ?L = "typ_and (typ_bnd R) (mut_marker ?D)"
  let ?g = "ctx_push g v v_ref ?L"
  from fresh(1) have G: "ctx_extends g ?g" by (rule ctx_extends_fresh)
  have E: "renv_extends e ?e"
    using fresh(2) by (auto simp: renv_extends_def binds_def dest: binds_in_dom_env[unfolded binds_def])
  have heap': "heap_correspond md ?g ?e h" by (rule heap_correspond_read[OF mode heap fresh(1,2) bind loc])
  from ctx_binds_type_names[OF bind] fresh(3) have R: "v |\<notin>| fv_typ R" by auto
  from fresh(4,5) have D: "v |\<notin>| fv_typ ?D" by auto
  have inert': "inert md ?g" by (rule inert_read_extension[OF mode inert row fresh(1,3) R D])
  have value_type: "ty_var md ?g objctx_empty ?e z U"
    by (rule ty_var_extend[OF typed_field_value_upper[OF mode heap inert recv obj def view] G E])
  have strip': "ty_incap md ?g objctx_empty ?e U V" by (rule ty_incap_extend[OF strip G E])
  have alias_binding: "binds v z ?e" by (simp add: binds_def)
  have ref: "ty_var md ?g objctx_empty ?e v V"
    by (rule heap_reference_incap_transfer_all_modes[OF mode heap' inert' alias_binding value_type strip'])
  have marker: "ty_var md ?g objctx_empty ?e v (mut_marker ?D)"
    by (rule ty_var_sub[OF ty_var_var[OF ctx_binds.intros(1)] subtyp_and12])
  have ty: "ty_var md ?g objctx_empty ?e v T"
    by (rule ty_var_sub[OF ty_var_and[OF ref marker] subtyp_extend[OF result G E]])
  have vis: "ctx_vis ?g v" by (rule ctx_vis.intros(1))
  have t: "ty_trm md ?g objctx_empty ?e (trm_var (avar_f v)) T"
    using ty vis by (auto intro: ty_trm_var)
  show thesis by (rule that[OF heap' inert' G E t]) (use bind in blast)
qed



inductive runtime_typing where
  "inert md g \<Longrightarrow> heap_correspond md g e h \<Longrightarrow>
    ty_stack md g e S fs T \<Longrightarrow> all_tfree_k tfree_stack g fs v_ref \<Longrightarrow>
    ty_trm md g objctx_empty e t S \<Longrightarrow> all_tfree_k tfree_trm g t v_ref \<Longrightarrow>
    c = config_mk t fs h e lv \<Longrightarrow> ctx_dom g |\<subseteq>| fv_config c \<Longrightarrow>
    ctx_collect_values fv_typ g |\<subseteq>| fv_config c \<Longrightarrow> fv_typ T |\<subseteq>| fv_config c \<Longrightarrow>
    runtime_typing md g c T"

lemma config_runtime_typing:
  "ty_config md g c T \<Longrightarrow> runtime_typing md g c T"
  by (cases rule: ty_config.cases) (auto intro: runtime_typing.intros)

fun rename_stack where
  "rename_stack f stack_nil = stack_nil"
| "rename_stack f (stack_cons (frame_let t) fs) = stack_cons (frame_let (rename_trm f t)) (rename_stack f fs)"

lemma rename_stack_cong:
  "(\<And>x. x |\<in>| stack_fv fs \<Longrightarrow> f x = g x) \<Longrightarrow> rename_stack f fs = rename_stack g fs"
proof (induction fs)
  case stack_nil
  show ?case by simp
next
  case (stack_cons fr st)
  then show ?case by (cases fr) (auto intro: rename_term_cong(1))
qed

lemma rename_stack_id [simp]:
  "rename_stack id fs = fs"
proof (induction fs)
  case stack_nil
  show ?case by simp
next
  case (stack_cons fr rest)
  obtain t where "fr = frame_let t" by (cases fr) blast
  from this stack_cons.IH show ?case by (simp only: rename_stack.simps rename_trm_id)
qed

lemma ty_stack_rename:
  assumes "ty_stack md g e S fs T" and map: "term_renaming md f g e g' e'"
  shows "ty_stack md g' e' (rename_typ f S) (rename_stack f fs) (rename_typ f T)"
  using assms
proof (induction rule: ty_stack.induct)
  case (1 md g e S T)
  then show ?case by (auto intro: ty_stack.intros(1) subtyp_rename term_renaming_type)
next
  case (2 md g e T fs U L S b)
  obtain K where body: "\<forall>x. x |\<notin>| K \<longrightarrow>
    ty_trm md (ctx_push g' x v_let (rename_typ f S)) objctx_empty e'
      (open_rec_trm 0 x (rename_trm f b)) (rename_typ f T)"
  proof (rule rename_typing_under_binder[OF "2.prems", where L=L and A=S and k=v_let and i=0 and b=b
      and P="\<lambda>x u. ty_trm md (ctx_push g' x v_let (rename_typ f S)) objctx_empty e' u (rename_typ f T)"])
    fix x
    assume x: "x |\<notin>| L" and map: "term_renaming md f (ctx_push g x v_let S) e
      (ctx_push g' (f x) v_let (rename_typ f S)) e'"
    from "2.hyps"(2) x have "ty_trm md (ctx_push g x v_let S) objctx_empty e (open_rec_trm 0 x b) T" by blast
    from ty_trm_rename[OF this map] show "ty_trm md (ctx_push g' (f x) v_let (rename_typ f S)) objctx_empty e'
      (rename_trm f (open_rec_trm 0 x b)) (rename_typ f T)" by simp
  qed
  from ty_stack.intros(2)[OF "2.IH"[OF "2.prems"] body] show ?case by simp
qed

lemma fv_rename_avar:
  "fv_avar (rename_avar f a) = fimage f (fv_avar a)"
  by (cases a) simp_all

lemma fv_rename_type_aux:
  "fv_typ (rename_typ f T) = fimage f (fv_typ T) \<and> fv_dec (rename_dec f D) = fimage f (fv_dec D)"
  by (rule typ_dec.induct[of "\<lambda>T. fv_typ (rename_typ f T) = fimage f (fv_typ T)"
      "\<lambda>D. fv_dec (rename_dec f D) = fimage f (fv_dec D)"])
    (simp_all add: fv_rename_avar fimage_funion)

lemmas fv_rename_typ = fv_rename_type_aux[THEN conjunct1]

lemma term_renaming_outside_typing_names:
  assumes fixed: "\<And>x. x |\<in>| typing_names g e \<Longrightarrow> f x = x"
    and support: "\<And>x. x |\<notin>| L \<Longrightarrow> f x = x"
  shows "term_renaming md f g e g e"
proof -
  have env: "renv_renames f e e"
  proof (unfold renv_renames_def, intro allI impI)
    fix x y
    assume b: "binds x y e"
    from renv_names_bound[OF b] have "x |\<in>| typing_names g e" "y |\<in>| typing_names g e"
      by (simp_all add: typing_names_def)
    from fixed[OF this(1)] fixed[OF this(2)] tyq_var_binds[OF b] show "tyq_var e (f x) (f y)" by simp
  qed
  have vars: "\<forall>x T. ctx_binds x T g \<longrightarrow> ty_var md g objctx_empty e (f x) (rename_typ f T)"
  proof (intro allI impI)
    fix x T
    assume x: "ctx_binds x T g"
    from ctx_binds_dom[OF x] fixed have name: "f x = x" by (simp add: typing_names_def)
    have "rename_typ f T = rename_typ id T"
      by (rule rename_type_cong(1))
        (use ctx_binds_type_names[OF x] fixed in \<open>auto simp: typing_names_def\<close>)
    from this name ty_var_var[OF x] show "ty_var md g objctx_empty e (f x) (rename_typ f T)" by simp
  qed
  have visible: "ctx_vis g x \<Longrightarrow> ctx_vis g (f x)" for x
    using fixed ctx_vis_dom by (simp add: typing_names_def)
  from support env vars visible show ?thesis unfolding term_renaming_def type_renaming_def by blast
qed

lemma runtime_typing_read:
  assumes mode: "mode_has_mutability' md"
    and typed: "runtime_typing md g (config_mk (trm_read (avar_f w) a) fs h e lv) T"
    and fresh: "fresh_in_config [v] (config_mk (trm_read (avar_f w) a) fs h e lv)"
    and recv: "binds w x e" and obj: "binds x (item_obj ds) h" and field: "defs_has ds (def_fld a (avar_f z))"
  obtains g' where
    "runtime_typing md g' (config_mk (trm_var (avar_f v)) fs h ((v,z)#e)
      (fv_config (config_mk (trm_read (avar_f w) a) fs h e lv))) T"
    "\<And>y. mut_reach md g' (config_mk (trm_var (avar_f v)) fs h ((v,z)#e)
      (fv_config (config_mk (trm_read (avar_f w) a) fs h e lv))) y \<Longrightarrow>
      mut_reach md g (config_mk (trm_read (avar_f w) a) fs h e lv) y"
proof -
  let ?old = "config_mk (trm_read (avar_f w) a) fs h e lv"
  let ?new = "config_mk (trm_var (avar_f v)) fs h ((v,z)#e) (fv_config ?old)"
  let ?F = "fv_config ?old"
  from typed obtain U where inert: "inert md g" and heap: "heap_correspond md g e h"
    and stack: "ty_stack md g e U fs T" and stack_k: "all_tfree_k tfree_stack g fs v_ref"
    and trm: "ty_trm md g objctx_empty e (trm_read (avar_f w) a) U"
    and dom: "ctx_dom g |\<subseteq>| ?F" and types: "ctx_collect_values fv_typ g |\<subseteq>| ?F"
    and ret: "fv_typ T |\<subseteq>| ?F"
    by (cases rule: runtime_typing.cases) auto
  from fresh have new: "v |\<notin>| ?F" by (simp add: fresh_in_config_def)
  have w: "w |\<in>| ?F" by simp
  from new dom types have vf: "v |\<notin>| ctx_dom g" "v |\<notin>| dom_env e"
    "v |\<notin>| ctx_collect_values fv_typ g" "v \<noteq> w" by auto
  from read_typing_field[OF trm] obtain A B Q where field_view:
    "ty_trm md g objctx_empty e (trm_var (avar_f w)) (typ_rcd (dec_fld a A B))"
    and adaptation: "viewpoint_adapt md w g objctx_empty e B Q"
    and ret_sub: "subtyp md g objctx_empty e Q U" by blast
  have adapts: "mode_viewpoint_adaptation' md = mode_viewpoint_adapt_mutability"
    using mode by (cases md) (simp_all add: mode_has_mutability'_def mode_viewpoint_adaptation'_def)
  from adaptation adapts have "viewpoint_adapt_cap md typ_refcap_mutability w g objctx_empty e B Q"
    by (simp add: viewpoint_adapt_def)
  then obtain V C where strip: "ty_incap md g objctx_empty e B V"
    and cap: "ty_capbnd md typ_refcap_mutability g objctx_empty e B C"
    and Q: "Q = typ_and V (mut_marker (typ_or C (typ_sel (avar_f w)
      (typ_label_refcap typ_refcap_mutability) (avar_b 0))))"
    by (cases rule: viewpoint_adapt_cap.cases) auto

  let ?L = "fv_typ C |-| ?F"
  let ?f = "\<lambda>u. if u |\<in>| ?L then w else u"
  have names: "typing_names g e |\<subseteq>| ?F" using dom types by (auto simp: typing_names_def)
  have in_cfg: "?f u = u" if "u |\<in>| ?F" for u using that by simp
  have bind: "term_renaming md ?f g e g e"
    by (rule term_renaming_outside_typing_names[where L="?L"]) (use names in auto)
  have type: "type_renaming md ?f g e g e" by (rule term_renaming_type[OF bind])
  have C_names: "fv_typ (rename_typ ?f C) |\<subseteq>| ?F"
    unfolding fv_rename_typ using w by auto
  have fixed_stack: "rename_stack ?f fs = fs"
  proof -
    have "rename_stack ?f fs = rename_stack id fs"
      by (rule rename_stack_cong) (auto intro: in_cfg)
    then show ?thesis by simp
  qed
  have fixed_result: "rename_typ ?f T = T"
  proof -
    have "rename_typ ?f T = rename_typ id T"
      by (rule rename_type_cong(1)) (use ret in \<open>auto intro: in_cfg\<close>)
    then show ?thesis by simp
  qed

  let ?C = "rename_typ ?f C"
  let ?D = "typ_or ?C (typ_sel (avar_f w) (typ_label_refcap typ_refcap_mutability) (avar_b 0))"
  let ?S = "rename_typ ?f U"
  have field': "ty_var md g objctx_empty e w (typ_rcd (dec_fld a (rename_typ ?f A) (rename_typ ?f B)))"
    using ty_var_rename[OF variable_term_ty_var[OF field_view] type] w by simp
  have strip': "ty_incap md g objctx_empty e (rename_typ ?f B) (rename_typ ?f V)"
    by (rule ty_incap_rename[OF strip type])
  have cap': "ty_capbnd md typ_refcap_mutability g objctx_empty e (rename_typ ?f B) ?C"
    by (rule ty_capbnd_rename[OF cap type])
  have res': "subtyp md g objctx_empty e (typ_and (rename_typ ?f V) (mut_marker ?D)) ?S"
    using subtyp_rename[OF ret_sub type] Q w by simp
  from C_names new have vc: "v |\<notin>| fv_typ ?C" by auto
  from read_return_typing[OF mode heap inert recv obj field field' strip' res' vf(1-3) vc vf(4)]
  obtain g' where heap': "heap_correspond md g' ((v,z)#e) h" and inert': "inert md g'"
    and G: "ctx_extends g g'" and E: "renv_extends e ((v,z)#e)"
    and result: "ty_trm md g' objctx_empty ((v,z)#e) (trm_var (avar_f v)) ?S"
    and shape: "\<exists>R. ctx_binds z (typ_and (typ_bnd R) (mut_marker typ_bot)) g \<and>
      g' = ctx_push g v v_ref (typ_and (typ_bnd R) (mut_marker ?D))" .
  from shape obtain R where loc: "ctx_binds z (typ_and (typ_bnd R) (mut_marker typ_bot)) g"
    and extend: "g' = ctx_push g v v_ref (typ_and (typ_bnd R) (mut_marker ?D))" by blast
  from ty_stack_rename[OF stack bind] fixed_stack fixed_result
  have stack': "ty_stack md g e ?S fs T" by simp
  have restore: "ty_stack md g' ((v,z)#e) ?S fs T" by (rule ty_stack_extend[OF stack' G E])
  have v_kind: "ctx_k g' v v_ref"
    unfolding extend ctx_k_def by (blast intro: ctx_binds_k_after.intros(1))
  have free': "all_tfree_k tfree_trm g' (trm_var (avar_f v)) v_ref"
    using v_kind by (auto simp: all_tfree_k_def elim!: tfree_trm_shape)
  have stack_k': "all_tfree_k tfree_stack g' fs v_ref"
    using stack_k vf(1) unfolding extend all_tfree_k_def by (meson ctx_kind_push)
  have fv: "?F |\<subseteq>| fv_config ?new" by auto
  have new_dom: "ctx_dom g' |\<subseteq>| fv_config ?new" using dom fv unfolding extend by auto
  have R_names: "fv_typ R |\<subseteq>| ?F" using ctx_binds_type_names[OF loc] types by auto
  have D_names: "fv_typ ?D |\<subseteq>| ?F" using C_names w by auto
  have new_types: "ctx_collect_values fv_typ g' |\<subseteq>| fv_config ?new"
    using types R_names D_names fv unfolding extend by auto
  have typed_next: "runtime_typing md g' ?new T"
    by (rule runtime_typing.intros[OF inert' heap' restore stack_k' result free' refl
      new_dom new_types order_trans[OF ret fv]])
  show thesis
    by (rule that[OF typed_next])
       (rule typed_mut_reach_before_read[OF mode heap inert dom types fresh recv obj field loc field' cap'
         refl extend heap' inert'])
qed



lemma runtime_typing_push_let:
  assumes "runtime_typing md g (config_mk (trm_let t b) fs h e lv) T"
  shows "runtime_typing md g (config_mk t (stack_cons (frame_let b) fs) h e
    (fv_config (config_mk (trm_let t b) fs h e lv))) T"
proof -
  let ?old = "config_mk (trm_let t b) fs h e lv"
  let ?new = "config_mk t (stack_cons (frame_let b) fs) h e (fv_config ?old)"
  from assms obtain U where inv: "inert md g" "heap_correspond md g e h"
    and stack: "ty_stack md g e U fs T"
    and vars: "all_tfree_k tfree_stack g fs v_ref" "all_tfree_k tfree_trm g (trm_let t b) v_ref"
    and typing: "ty_trm md g objctx_empty e (trm_let t b) U"
    and dom: "ctx_dom g |\<subseteq>| fv_config ?old"
    and tys: "ctx_collect_values fv_typ g |\<subseteq>| fv_config ?old"
    and ret: "fv_typ T |\<subseteq>| fv_config ?old"
    by (cases rule: runtime_typing.cases) auto
  from let_typing_cases[OF typing] obtain S B L where first: "ty_trm md g objctx_empty e t S"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow> ty_trm md (ctx_push g x v_let S) objctx_empty e
      (open_rec_trm 0 x b) B"
    and result: "subtyp md g objctx_empty e B U"
    by blast
  have "\<forall>x. x |\<notin>| L |\<union>| ctx_dom g \<longrightarrow>
    ty_trm md (ctx_push g x v_let S) objctx_empty e (open_rec_trm 0 x b) U"
  proof (intro allI impI)
    fix x
    assume "x |\<notin>| L |\<union>| ctx_dom g"
    then have fresh: "x |\<notin>| L" "x |\<notin>| ctx_dom g" by auto
    from fresh(1) body have "ty_trm md (ctx_push g x v_let S) objctx_empty e (open_rec_trm 0 x b) B"
      by blast
    moreover have "subtyp md (ctx_push g x v_let S) objctx_empty e B U"
      by (rule subtyp_extend[OF result ctx_extends_fresh[OF fresh(2)] renv_extends_refl])
    ultimately show "ty_trm md (ctx_push g x v_let S) objctx_empty e (open_rec_trm 0 x b) U"
      by (rule ty_trm_sub)
  qed
  from stack this have stack': "ty_stack md g e S (stack_cons (frame_let b) fs) T"
    by (rule ty_stack.intros(2))
  have vars': "all_tfree_k tfree_stack g (stack_cons (frame_let b) fs) v_ref"
    "all_tfree_k tfree_trm g t v_ref"
    using vars by (auto simp: all_tfree_k_def elim!: tfree_stack_cons_cases
        intro: tfree_trm_let_l tfree_trm_let_r)
  have fv: "fv_config ?old |\<subseteq>| fv_config ?new" by auto
  show ?thesis
    by (rule runtime_typing.intros[OF inv stack' vars'(1) first vars'(2) refl
      order_trans[OF dom fv] order_trans[OF tys fv] order_trans[OF ret fv]])
qed

lemma runtime_typing_pop_let:
  assumes typed: "runtime_typing md g (config_mk (trm_var (avar_f w)) (stack_cons (frame_let b) fs) h e lv) T"
  shows "runtime_typing md g (config_mk (open_rec_trm 0 w b) fs h e
    (fv_config (config_mk (trm_var (avar_f w)) (stack_cons (frame_let b) fs) h e lv))) T"
proof -
  let ?old = "config_mk (trm_var (avar_f w)) (stack_cons (frame_let b) fs) h e lv"
  let ?new = "config_mk (open_rec_trm 0 w b) fs h e (fv_config ?old)"
  from typed obtain S where inert: "inert md g" and heap: "heap_correspond md g e h"
    and stack: "ty_stack md g e S (stack_cons (frame_let b) fs) T"
    and vars: "all_tfree_k tfree_stack g (stack_cons (frame_let b) fs) v_ref"
      "all_tfree_k tfree_trm g (trm_var (avar_f w)) v_ref"
    and w: "ty_trm md g objctx_empty e (trm_var (avar_f w)) S"
    and dom: "ctx_dom g |\<subseteq>| fv_config ?old"
    and tys: "ctx_collect_values fv_typ g |\<subseteq>| fv_config ?old"
    and ret: "fv_typ T |\<subseteq>| fv_config ?old"
    by (cases rule: runtime_typing.cases) auto
  from stack obtain U L where rest: "ty_stack md g e U fs T"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow>
      ty_trm md (ctx_push g x v_let S) objctx_empty e (open_rec_trm 0 x b) U"
    by (cases rule: ty_stack.cases) auto
  from heap have weak: "ctx_weakens g" by (simp add: heap_correspond_def)
  have b: "ty_trm md g objctx_empty e (open_rec_trm 0 w b) U"
    by (rule instantiate_let_body[OF body w weak])
  have kinds: "all_tfree_k tfree_stack g fs v_ref" "all_tfree_k tfree_trm g (open_rec_trm 0 w b) v_ref"
    using vars by (auto simp: all_tfree_k_def dest!: tfree_open_cases
        intro: tfree_trm_tfree_lit_tfree_def_tfree_defs.intros tfree_stack.intros)
  have fv: "fv_config ?old |\<subseteq>| fv_config ?new" by auto
  show ?thesis
    by (rule runtime_typing.intros[OF inert heap rest kinds(1) b kinds(2) refl
      order_trans[OF dom fv] order_trans[OF tys fv] order_trans[OF ret fv]])
qed

lemma runtime_typing_write:
  assumes mode: "mode_has_mutability' md"
    and typed: "runtime_typing md g (config_mk (trm_write (avar_f w) a (avar_f v)) fs h e lv) T"
    and recv: "binds w x e" and assigned: "binds v z e"
    and update: "heap_update h x a z h'"
  shows "runtime_typing md g (config_mk (trm_var (avar_f v)) fs h' e
    (fv_config (config_mk (trm_write (avar_f w) a (avar_f v)) fs h e lv))) T"
proof -
  let ?old = "config_mk (trm_write (avar_f w) a (avar_f v)) fs h e lv"
  let ?new = "config_mk (trm_var (avar_f v)) fs h' e (fv_config ?old)"
  from typed obtain U where inv: "inert md g" and heap: "heap_correspond md g e h"
    and stack: "ty_stack md g e U fs T"
    and stack_k: "all_tfree_k tfree_stack g fs v_ref"
    and trm_k: "all_tfree_k tfree_trm g (trm_write (avar_f w) a (avar_f v)) v_ref"
    and typing: "ty_trm md g objctx_empty e (trm_write (avar_f w) a (avar_f v)) U"
    and dom: "ctx_dom g |\<subseteq>| fv_config ?old"
    and tys: "ctx_collect_values fv_typ g |\<subseteq>| fv_config ?old"
    and ret: "fv_typ T |\<subseteq>| fv_config ?old"
    by (cases rule: runtime_typing.cases) auto
  from write_typing_preserved[OF mode inv heap typing recv assigned update]
  have trm': "ty_trm md g objctx_empty e (trm_var (avar_f v)) U"
    and heap': "heap_correspond md g e h'" by simp_all

  have trm_k': "all_tfree_k tfree_trm g (trm_var (avar_f v)) v_ref"
    using trm_k by (auto simp: all_tfree_k_def elim!: tfree_trm_shape intro: tfree_trm_write_r)
  have fv: "fv_config ?old |\<subseteq>| fv_config ?new" by auto
  show ?thesis
    by (rule runtime_typing.intros[OF inv heap' stack stack_k trm' trm_k' refl
      order_trans[OF dom fv] order_trans[OF tys fv] order_trans[OF ret fv]])
qed

lemma runtime_typing_call:
  assumes mode: "mode_has_mutability' md"
    and typed: "runtime_typing md g (config_mk (trm_call (avar_f w) m (avar_f v)) fs h e lv) T"
    and recv: "binds w x e" and obj: "binds x (item_obj ds) h" and method: "defs_has ds (def_met m t)"
  shows "runtime_typing md g (config_mk (open_rec_trm 0 v (open_rec_trm 1 w t)) fs h e
    (fv_config (config_mk (trm_call (avar_f w) m (avar_f v)) fs h e lv))) T"
proof -
  let ?old = "config_mk (trm_call (avar_f w) m (avar_f v)) fs h e lv"
  let ?new = "config_mk (open_rec_trm 0 v (open_rec_trm 1 w t)) fs h e (fv_config ?old)"
  from typed obtain U where inert: "inert md g" and heap: "heap_correspond md g e h"
    and stack: "ty_stack md g e U fs T"
    and vars: "all_tfree_k tfree_stack g fs v_ref"
      "all_tfree_k tfree_trm g (trm_call (avar_f w) m (avar_f v)) v_ref"
    and call: "ty_trm md g objctx_empty e (trm_call (avar_f w) m (avar_f v)) U"
    and dom: "ctx_dom g |\<subseteq>| fv_config ?old"
    and tys: "ctx_collect_values fv_typ g |\<subseteq>| fv_config ?old"
    and ret: "fv_typ T |\<subseteq>| fv_config ?old"
    by (cases rule: runtime_typing.cases) auto
  have body: "ty_trm md g objctx_empty e (open_rec_trm 0 v (open_rec_trm 1 w t)) U"
    by (rule call_result_typing[OF mode heap inert recv obj method call])
  have kinds: "all_tfree_k tfree_trm g (open_rec_trm 0 v (open_rec_trm 1 w t)) v_ref"
  proof (unfold all_tfree_k_def, intro allI impI)
    fix z
    assume "tfree_trm z (open_rec_trm 0 v (open_rec_trm 1 w t))"
    then have "tfree_trm z t \<or> z = v \<or> z = w" by (auto dest!: tfree_open_cases)
    moreover have "\<not> tfree_trm z t" by (rule typed_heap_method_no_free[OF mode heap obj method])
    ultimately show "ctx_k g z v_ref" using vars(2)
      by (auto simp: all_tfree_k_def intro: tfree_trm_call_l tfree_trm_call_r)
  qed
  have fv: "fv_config ?old |\<subseteq>| fv_config ?new" by auto
  show ?thesis
    by (rule runtime_typing.intros[OF inert heap stack vars(1) body kinds refl
      order_trans[OF dom fv] order_trans[OF tys fv] order_trans[OF ret fv]])
qed

fun config_heap_domain where
  "config_heap_domain (config_mk t fs h e lv) = dom_env h"

lemma red_heap_domain_mono:
  "red c d \<Longrightarrow> config_heap_domain c |\<subseteq>| config_heap_domain d"
  by (erule red.cases) (auto simp: heap_update_def dom_env_def)

lemma red_closure_heap_domain_mono:
  "red_closure c n d \<Longrightarrow> config_heap_domain c |\<subseteq>| config_heap_domain d"
proof (induction rule: red_closure.induct)
  case 1
  show ?case by simp
next
  case 2
  show ?case by (rule order_trans[OF "2.IH" red_heap_domain_mono[OF "2.hyps"(2)]])
qed

text \<open>Reachability is transported for locations in the source heap.
This restriction allows an allocation to make its new location reachable.\<close>

definition runtime_step where
  "runtime_step md g T c d \<longleftrightarrow>
    (\<exists>g'. runtime_typing md g' d T \<and> (\<forall>y. y |\<in>| config_heap_domain c \<longrightarrow>
      mut_reach md g' d y \<longrightarrow> mut_reach md g c y))"

lemma runtime_step_intro:
  assumes "runtime_typing md g' d T"
    and "\<And>y. y |\<in>| config_heap_domain c \<Longrightarrow> mut_reach md g' d y \<Longrightarrow> mut_reach md g c y"
  shows "runtime_step md g T c d"
  unfolding runtime_step_def by (intro exI[of _ g'] conjI assms allI impI)

lemma runtime_step_from_typing:
  assumes "runtime_typing md g' d T" "\<And>y. mut_reach md g' d y \<Longrightarrow> mut_reach md g c y"
  shows "runtime_step md g T c d"
  by (rule runtime_step_intro[OF assms(1)]) (erule assms(2))

lemma runtime_typing_inv:
  assumes "runtime_typing md g (config_mk t fs h e lv) T"
  obtains U where "inert md g" "heap_correspond md g e h" "ty_trm md g objctx_empty e t U"
  using assms by (cases rule: runtime_typing.cases) auto

lemma runtime_read_step:
  assumes "mode_has_mutability' md" "runtime_typing md g (config_mk (trm_read (avar_f w) a) fs h e lv) T"
    "fresh_in_config [v] (config_mk (trm_read (avar_f w) a) fs h e lv)"
    "binds w x e" "binds x (item_obj ds) h" "defs_has ds (def_fld a (avar_f z))"
  shows "runtime_step md g T (config_mk (trm_read (avar_f w) a) fs h e lv)
    (config_mk (trm_var (avar_f v)) fs h ((v,z)#e) (fv_config (config_mk (trm_read (avar_f w) a) fs h e lv)))"
proof (rule runtime_typing_read[OF assms])
  let ?c = "config_mk (trm_read (avar_f w) a) fs h e lv"
  let ?d = "config_mk (trm_var (avar_f v)) fs h ((v,z)#e) (fv_config ?c)"
  fix g'
  assume "runtime_typing md g' ?d T"
    "\<And>y. mut_reach md g' ?d y \<Longrightarrow> mut_reach md g ?c y"
  then show ?thesis by (rule runtime_step_from_typing)
qed

lemma runtime_write_step:
  assumes m: "mode_has_mutability' md" and typed: "runtime_typing md g (config_mk (trm_write (avar_f w) a (avar_f v)) fs h e lv) T"
    and recv: "binds w x e" and value_bind: "binds v z e" and update: "heap_update h x a z h'"
  shows "runtime_step md g T (config_mk (trm_write (avar_f w) a (avar_f v)) fs h e lv)
    (config_mk (trm_var (avar_f v)) fs h' e (fv_config (config_mk (trm_write (avar_f w) a (avar_f v)) fs h e lv)))"
proof -
  from runtime_typing_inv[OF typed] obtain U where inert: "inert md g" and heap: "heap_correspond md g e h"
    and trm: "ty_trm md g objctx_empty e (trm_write (avar_f w) a (avar_f v)) U" .
  show ?thesis by (rule runtime_step_from_typing[OF runtime_typing_write[OF m typed recv value_bind update]
    typed_mut_reach_before_write[OF m inert heap trm recv value_bind update]])
qed

lemma runtime_call_step:
  assumes m: "mode_has_mutability' md" and typed: "runtime_typing md g (config_mk (trm_call (avar_f w) a (avar_f v)) fs h e lv) T"
    and recv: "binds w x e" and obj: "binds x (item_obj ds) h" and method: "defs_has ds (def_met a t)"
  shows "runtime_step md g T (config_mk (trm_call (avar_f w) a (avar_f v)) fs h e lv)
    (config_mk (open_rec_trm 0 v (open_rec_trm 1 w t)) fs h e
      (fv_config (config_mk (trm_call (avar_f w) a (avar_f v)) fs h e lv)))"
proof -
  from runtime_typing_inv[OF typed] have heap: "heap_correspond md g e h" by blast
  show ?thesis by (rule runtime_step_from_typing[OF runtime_typing_call[OF m typed recv obj method]
    mut_reach_before_call[OF m heap obj method]])
qed

lemma runtime_pop_step:
  assumes "runtime_typing md g (config_mk (trm_var (avar_f w)) (stack_cons (frame_let b) fs) h e lv) T"
  shows "runtime_step md g T (config_mk (trm_var (avar_f w)) (stack_cons (frame_let b) fs) h e lv)
    (config_mk (open_rec_trm 0 w b) fs h e
      (fv_config (config_mk (trm_var (avar_f w)) (stack_cons (frame_let b) fs) h e lv)))"
  by (rule runtime_step_from_typing[OF runtime_typing_pop_let[OF assms] mut_reach_return_to_let])

lemma runtime_push_step:
  assumes "runtime_typing md g (config_mk (trm_let t b) fs h e lv) T"
  shows "runtime_step md g T (config_mk (trm_let t b) fs h e lv)
    (config_mk t (stack_cons (frame_let b) fs) h e (fv_config (config_mk (trm_let t b) fs h e lv)))"
  by (rule runtime_step_from_typing[OF runtime_typing_push_let[OF assms] mut_reach_push_let])

lemma typed_apply_has_fun:
  "ty_trm md g objctx_empty e (trm_apply (avar_f w) (avar_f v)) T \<Longrightarrow> mode_has_fun' md"
  by (induction "trm_apply (avar_f w) (avar_f v)" T rule: ty_trm_ty_lit_ty_def_ty_defs.inducts(1)) auto

lemma typed_let_fun_has_fun:
  "ty_trm md g objctx_empty e (trm_lit (lit_fun A t) b) T \<Longrightarrow> mode_has_fun' md"
  by (induction "trm_lit (lit_fun A t) b" T rule: ty_trm_ty_lit_ty_def_ty_defs.inducts(1))
    (auto elim: ty_lit.cases)

lemma deref_unbound_name:
  "x |\<notin>| dom_env e \<Longrightarrow> deref_avar e (avar_f x) = avar_f x"
  by (induction e) (auto simp: dom_env_def split: prod.splits)

lemma deref_bound_index [simp]:
  "deref_avar e (avar_b i) = avar_b i"
  by (induction e) (auto split: prod.splits)

lemma deref_bound_name:
  assumes bind: "binds x y e" and targets: "\<forall>p q. (p,q) \<in> set e \<longrightarrow> q |\<notin>| dom_env e"
  shows "deref_avar e (avar_f x) = avar_f y"
  using assms
proof (induction e)
  case Nil
  then show ?case by (simp add: binds_def)
next
  case (Cons p e)
  obtain u z where p: "p = (u,z)" by (cases p)
  from Cons.prems(2) p have tail: "\<forall>p q. (p,q) \<in> set e \<longrightarrow> q |\<notin>| dom_env e"
    and z: "z |\<notin>| dom_env e" by (auto simp: dom_env_def)
  show ?case
  proof (cases "x = u")
    case True
    with Cons.prems(1) p have "y = z" by (simp add: binds_def)
    with True p deref_unbound_name[OF z] show ?thesis by simp
  next
    case False
    with Cons.prems(1) p have "binds x y e" by (simp add: binds_def)
    from Cons.IH[OF this tail] False p show ?thesis by simp
  qed
qed

lemma heap_renv_targets_are_fresh:
  assumes heap: "heap_correspond md g e h" and mem: "(x,y) \<in> set e"
  shows "y |\<notin>| dom_env e"
proof
  assume y: "y |\<in>| dom_env e"
  from heap have distinct: "distinct (map fst e)" and ok: "ctx_ok g" and eq: "ctx_kdom v_ref g = dom_env e"
    by (simp_all add: heap_correspond_def)
  from mem distinct have "binds x y e" by (simp add: binds_def)
  from heap_correspond_alias_kind[OF heap this]
  obtain V tail where "ctx_binds_k_after y v_loc V g tail" unfolding ctx_k_def by blast
  from ctx_after_kdom[OF this] y eq have "v_loc = v_ref" by (metis ctx_ok_kind_unique[OF ok])
  then show False by simp
qed

lemma deref_new_ref_env:
  assumes heap: "heap_correspond md g e h"
    and y: "y |\<notin>| dom_env e" and neq: "w \<noteq> y"
    and fresh: "w |\<notin>| fv_values (\<lambda>x. {|x|}) e"
  shows "\<forall>p q. (p,q) \<in> set ((w,y)#e) \<longrightarrow> q |\<notin>| dom_env ((w,y)#e)"
proof (intro allI impI)
  fix p q
  assume in_env: "(p,q) \<in> set ((w,y)#e)"
  show "q |\<notin>| dom_env ((w,y)#e)"
  proof (cases "(p,q) = (w,y)")
    case True
    with y neq show ?thesis by (simp add: dom_env_def)
  next
    case False
    with in_env have entry: "(p,q) \<in> set e" by auto
    then have "q \<noteq> w" using fresh by (induction e) (auto split: prod.splits)
    with heap_renv_targets_are_fresh[OF heap entry] show ?thesis by (simp add: dom_env_def)
  qed
qed

lemma def_label_deref [simp]:
  "def_label (deref_def e d) = def_label d"
  by (cases d) simp_all

lemma get_def_deref:
  "get_def a (deref_defs e ds) = map_option (deref_def e) (get_def a ds)"
  by (induction a ds rule: get_def.induct) simp_all

lemma tfree_selected_field:
  "defs_has ds (def_fld a (avar_f w)) \<Longrightarrow> tfree_defs w ds"
  by (induction "label_fld a" ds rule: get_def.induct)
    (auto simp: defs_has_def split: if_splits intro: tfree_defs_cons_l tfree_defs_cons_r tfree_def_trm)

lemma allocation_field_origin:
  assumes typed: "runtime_typing md g (config_mk (trm_lit (lit_obj R ds) b) fs h e lv) T"
    and fresh: "fresh_in_config [y,w] (config_mk (trm_lit (lit_obj R ds) b) fs h e lv)"
    and field: "defs_has (deref_defs ((w,y)#e) (open_rec_defs 0 w ds)) (def_fld a (avar_f z))"
  shows "z = y \<or> (\<exists>u. defs_has ds (def_fld a (avar_f u)) \<and> binds u z e)"
proof -
  let ?c = "config_mk (trm_lit (lit_obj R ds) b) fs h e lv"
  let ?e = "(w,y)#e"
  from typed have heap: "heap_correspond md g e h"
    and kinds: "all_tfree_k tfree_trm g (trm_lit (lit_obj R ds) b) v_ref"
    by (auto elim: runtime_typing.cases)
  from fresh have w: "w |\<notin>| fv_config ?c" and y: "y |\<notin>| fv_config ?c"
    and wy: "w \<noteq> y" by (auto simp: fresh_in_config_def)
  from y have y_names: "y |\<notin>| dom_env e" by auto
  from w have w_names: "w |\<notin>| fv_values (\<lambda>x. {|x|}) e" by auto
  have targets: "\<forall>p q. (p,q) \<in> set ?e \<longrightarrow> q |\<notin>| dom_env ?e"
    by (rule deref_new_ref_env[OF heap y_names wy w_names])
  from field obtain d where orig: "get_def (label_fld a) ds = Some d"
    and value_def: "deref_def ?e (open_rec_def 0 w d) = def_fld a (avar_f z)"
    by (auto simp: defs_has_def get_def_open get_def_deref split: option.splits)
  from value_def obtain u where d: "d = def_fld a u" and eq: "deref_avar ?e (open_rec_avar 0 w u) = avar_f z"
    by (cases d) auto
  show ?thesis
  proof (cases u)
    case (avar_b j)
    with eq have j: "j = 0" by (auto split: if_splits)
    have "binds w y ?e" by (simp add: binds_def)
    from deref_bound_name[OF this targets] eq avar_b j show ?thesis by simp
  next
    case (avar_f u)
    with orig d have source: "defs_has ds (def_fld a (avar_f u))" by (simp add: defs_has_def)
    from tfree_selected_field[OF source] have "tfree_trm u (trm_lit (lit_obj R ds) b)"
      by (intro tfree_trm_lit_l tfree_lit_obj)
    with kinds obtain U tail where "ctx_binds_k_after u v_ref U g tail"
      by (auto simp: all_tfree_k_def ctx_k_def)
    from ctx_after_kdom[OF this] heap have inde: "u |\<in>| dom_env e" by (simp add: heap_correspond_def)
    from dom_env_has_binding[OF inde] obtain q where bind: "binds u q e" by blast
    from w inde have "u \<noteq> w" by auto
    with bind have "binds u q ?e" by (simp add: binds_def)
    from deref_bound_name[OF this targets] eq avar_f have "q = z" by simp
    with source bind show ?thesis by blast
  qed
qed


lemma runtime_typing_trace:
  assumes trace: "red_closure c n d" and initial: "runtime_typing md g c T"
    and steps: "\<And>c d g. red c d \<Longrightarrow> runtime_typing md g c T \<Longrightarrow> runtime_step md g T c d"
  shows "runtime_step md g T c d"
  using trace initial
proof (induction rule: red_closure.induct)
  case 1
  then show ?case unfolding runtime_step_def by blast
next
  case (2 c n d f)
  from "2.IH"[OF "2.prems"] obtain g' where typed: "runtime_typing md g' d T" and
    reach: "\<And>y. y |\<in>| config_heap_domain c \<Longrightarrow>
      mut_reach md g' d y \<Longrightarrow> mut_reach md g c y" unfolding runtime_step_def by blast
  from steps[OF "2.hyps"(2) typed] obtain g'' where "runtime_typing md g'' f T"
    and "\<And>y. y |\<in>| config_heap_domain d \<Longrightarrow>
      mut_reach md g'' f y \<Longrightarrow> mut_reach md g' d y" unfolding runtime_step_def by blast
  moreover have "config_heap_domain c |\<subseteq>| config_heap_domain d"
    by (rule red_closure_heap_domain_mono[OF "2.hyps"(1)])
  ultimately show ?case using reach unfolding runtime_step_def by blast
qed

lemma runtime_trace_heap_binding:
  assumes mode: "mode_has_mutability' md" and init: "runtime_typing md g c T" and trace: "red_closure c n d"
    and binding: "binds y (item_obj ds) (case c of config_mk _ _ h _ _ \<Rightarrow> h)"
    and steps: "\<And>c d g. red c d \<Longrightarrow> runtime_typing md g c T \<Longrightarrow> runtime_step md g T c d"
  shows "binds y (item_obj ds) (case d of config_mk _ _ h _ _ \<Rightarrow> h) \<or> mut_reach md g c y"
proof (cases "binds y (item_obj ds) (case d of config_mk _ _ h _ _ \<Rightarrow> h)")
  case True
  then show ?thesis by (rule disjI1)
next
  case False
  note lost = False
  from first_write_to_object[OF trace binding lost] obtain k w a v fs h e lv where
    prefix: "red_closure c k (config_mk (trm_write (avar_f w) a v) fs h e lv)"
    and ref: "binds w y e" by blast
  let ?d = "config_mk (trm_write (avar_f w) a v) fs h e lv"
  from runtime_typing_trace[OF prefix init steps] obtain g' where typed: "runtime_typing md g' ?d T"
    and reach: "\<And>x. x |\<in>| config_heap_domain c \<Longrightarrow>
      mut_reach md g' ?d x \<Longrightarrow> mut_reach md g c x"
    unfolding runtime_step_def by blast
  have original: "y |\<in>| config_heap_domain c"
    using binding by (cases c) (auto intro: binds_in_dom_env)
  from runtime_typing_inv[OF typed] obtain U where inert: "inert md g'" and
    wt: "ty_trm md g' objctx_empty e (trm_write (avar_f w) a v) U" by blast
  from write_receiver_mutable[OF mode wt] inert ref
  have "mut_reach md g' ?d y" by (meson mut_reach.intros(2) tfree_trm_write_l)
  from reach[OF original this] show ?thesis by (rule disjI2)
qed


lemma typed_definition_record_dec:
  "ty_def md g go e d D \<Longrightarrow> record_dec D"
  by (cases rule: ty_def.cases) (auto intro: record_dec.intros)

lemma typed_definitions_record:
  "ty_defs md g go e ds R \<Longrightarrow> \<exists>labels. record_typ R labels"
proof (induction ds arbitrary: R rule: measure_induct_rule[where f=size])
  case (less ds)
  from less.prems show ?case
  proof (cases rule: ty_defs.cases)
    case (ty_defs_one d D)
    from ty_defs_one show ?thesis
      by (auto intro: record_typ.intros(1) typed_definition_record_dec)
  next
    case (ty_defs_cons tail A d D)
    from ty_defs_cons have below: "size tail < size ds" and tail: "ty_defs md g go e tail A"
      and member: "ty_def md g go e d D" and fresh: "defs_hasnt tail (def_label d)" by auto
    from less.IH[OF below tail] obtain labels where row: "record_typ A labels" by blast
    from typed_defs_lookup[OF tail, of "def_label d"] fresh
    have "record_lookup (def_label d) A = None" by (simp add: defs_hasnt_def)
    with record_lookup_labels[OF row, of "def_label d"] typed_def_label[OF member]
    have "dec_label D |\<notin>| labels" by simp
    from record_typ.intros(2)[OF row typed_definition_record_dec[OF member] this] ty_defs_cons
    show ?thesis by blast
  qed
qed

fun close_rec_avar where
  "close_rec_avar k x (avar_f y) = (if x = y then avar_b k else avar_f y)"
| "close_rec_avar k x (avar_b j) = avar_b j"

fun close_rec_typ :: "nat \<Rightarrow> var \<Rightarrow> typ \<Rightarrow> typ"
and close_rec_dec :: "nat \<Rightarrow> var \<Rightarrow> dec \<Rightarrow> dec" where
"close_rec_typ k u (typ_top) = typ_top"
| "close_rec_typ k u (typ_bot) = typ_bot"
| "close_rec_typ k u (typ_rcd a0) = typ_rcd (close_rec_dec k u a0)"
| "close_rec_typ k u (typ_and a0 a1) = typ_and (close_rec_typ k u a0) (close_rec_typ k u a1)"
| "close_rec_typ k u (typ_or a0 a1) = typ_or (close_rec_typ k u a0) (close_rec_typ k u a1)"
| "close_rec_typ k u (typ_sel a0 a1 a2) = typ_sel (close_rec_avar k u a0) a1 (close_rec_avar k u a2)"
| "close_rec_typ k u (typ_bnd a0) = typ_bnd (close_rec_typ (Suc k) u a0)"
| "close_rec_typ k u (typ_fun a0 a1) = typ_fun (close_rec_typ k u a0) (close_rec_typ (Suc k) u a1)"
| "close_rec_typ k u (typ_nocap) = typ_nocap"
| "close_rec_dec k u (dec_typ a0 a1 a2) = dec_typ a0 (close_rec_typ (Suc k) u a1) (close_rec_typ (Suc k) u a2)"
| "close_rec_dec k u (dec_fld a0 a1 a2) = dec_fld a0 (close_rec_typ k u a1) (close_rec_typ k u a2)"
| "close_rec_dec k u (dec_met a0 a1 a2 a3) = dec_met a0 (close_rec_typ (Suc k) u a1) (close_rec_typ k u a2) (close_rec_typ (Suc (Suc k)) u a3)"

lemma close_open_avar:
  "x |\<notin>| fv_avar a \<Longrightarrow> close_rec_avar k x (open_rec_avar k x a) = a"
  by (cases a) simp_all

lemma close_open_type_aux:
  "(\<forall>k x. x |\<notin>| fv_typ T \<longrightarrow> close_rec_typ k x (open_rec_typ k x T) = T) \<and>
   (\<forall>k x. x |\<notin>| fv_dec D \<longrightarrow> close_rec_dec k x (open_rec_dec k x D) = D)"
  by (rule typ_dec.induct[of
    "\<lambda>T. \<forall>k x. x |\<notin>| fv_typ T \<longrightarrow> close_rec_typ k x (open_rec_typ k x T) = T"
    "\<lambda>D. \<forall>k x. x |\<notin>| fv_dec D \<longrightarrow> close_rec_dec k x (open_rec_dec k x D) = D"])
    (auto simp: close_open_avar)

lemmas close_open_type = close_open_type_aux[THEN conjunct1, rule_format]

lemma dec_label_close [simp]: "dec_label (close_rec_dec k x D) = dec_label D"
  by (cases D) simp_all

lemma record_dec_close:
  "record_dec D \<Longrightarrow> record_dec (close_rec_dec k x D)"
  by (cases rule: record_dec.cases) (auto intro: record_dec.intros)

lemma record_typ_close:
  "record_typ T labels \<Longrightarrow> record_typ (close_rec_typ k x T) labels"
  apply (induction rule: record_typ.induct)
  apply simp_all
  apply (metis dec_label_close record_typ.intros(1) record_dec_close)
  by (metis dec_label_close record_typ.intros(2) record_dec_close)

lemma literal_record_shape:
  assumes "ty_lit md g objctx_empty e (lit_obj R ds) A"
  obtains labels where "record_typ R labels" "typ_indep (avar_b 0) R" "A = objlit_type md R"
proof -
  from assms obtain L where defs: "\<forall>x. x |\<notin>| L \<longrightarrow>
    ty_defs md g (objctx_lit x R) e (open_rec_defs 0 x ds) (open_rec_typ 0 x R)"
    and indep: "typ_indep (avar_b 0) R" and A: "A = objlit_type md R"
    by (cases rule: ty_lit.cases) auto
  obtain x where x: "x |\<notin>| L |\<union>| fv_typ R" by (rule choose_fresh_var[of "L |\<union>| fv_typ R"])
  with defs have "ty_defs md g (objctx_lit x R) e (open_rec_defs 0 x ds) (open_rec_typ 0 x R)" by auto
  from typed_definitions_record[OF this] obtain labels where "record_typ (open_rec_typ 0 x R) labels" by blast
  from record_typ_close[OF this, of 0 x] x have "record_typ R labels" by (simp add: close_open_type)
  from that[OF this indep A] show thesis .
qed

lemma object_literal_typing:
  assumes "ty_trm md g objctx_empty e (trm_lit (lit_obj R ds) b) T"
  obtains S A L where
    "ty_lit md g objctx_empty e (lit_obj R ds) S"
    "\<forall>x. x |\<notin>| L \<longrightarrow> ty_trm md (ctx_push g x v_let S) objctx_empty e (open_rec_trm 0 x b) A"
    "subtyp md g objctx_empty e A T"
proof -
  from assms have "\<exists>S A L. ty_lit md g objctx_empty e (lit_obj R ds) S \<and>
    (\<forall>x. x |\<notin>| L \<longrightarrow> ty_trm md (ctx_push g x v_let S) objctx_empty e (open_rec_trm 0 x b) A)
    \<and> subtyp md g objctx_empty e A T"
    apply (induction "trm_lit (lit_obj R ds) b" T rule: ty_trm_ty_lit_ty_def_ty_defs.inducts(1))
    apply (auto intro: subtyp_refl)
    by (meson subtyp_trans)+
  then show thesis using that by blast
qed

lemma object_literal_body_typing:
  assumes m: "mode_has_mutability' md"
    and source: "ty_trm md g objctx_empty e (trm_lit (lit_obj R ds) b) T"
    and target: "ctx_extends g g'" "renv_extends e e'" "ctx_weakens g'"
    and ref: "ctx_binds w (typ_and (typ_bnd R) (mut_marker typ_bot)) g'"
  shows "ty_trm md g' objctx_empty e' (open_rec_trm 0 w b) T"
proof -
  from object_literal_typing[OF source] obtain S U L where lit: "ty_lit md g objctx_empty e (lit_obj R ds) S"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow> ty_trm md (ctx_push g x v_let S) objctx_empty e (open_rec_trm 0 x b) U"
    and res: "subtyp md g objctx_empty e U T" .
  from literal_record_shape[OF lit] obtain labels where S: "S = objlit_type md R" by blast
  have caps: "mode_objlit_refcaps' md = mode_objlit_refcaps_mutable"
    using m by (cases md) (simp_all add: mode_has_mutability'_def mode_objlit_refcaps'_def)
  from ty_var_var[OF ref, of md e'] ctx_binds_visible[OF ref target(3)] S caps
  have value_type: "ty_trm md g' objctx_empty e' (trm_var (avar_f w)) S" by (auto intro: ty_trm_var)
  have weakened: "\<forall>x. x |\<notin>| L \<longrightarrow>
    ty_trm md (ctx_push g' x v_let S) objctx_empty e' (open_rec_trm 0 x b) U"
    using body by (meson ty_trm_extend[OF _ ctx_extends_push[OF target(1)] target(2)])
  from instantiate_let_body[OF weakened value_type target(3)] subtyp_extend[OF res target(1,2)]
  show ?thesis by (rule ty_trm_sub)
qed


lemma ctx_extends_trans:
  "ctx_extends g p \<Longrightarrow> ctx_extends p q \<Longrightarrow> ctx_extends g q"
  unfolding ctx_extends_def by blast

lemma allocation_inert_context:
  assumes mode: "mode_has_mutability' md" and inert: "inert md g"
    and row: "record_typ R labels" "typ_indep (avar_b 0) R"
    and scope: "y |\<notin>| ctx_dom g" "w |\<notin>| ctx_dom g"
      "y |\<notin>| ctx_collect_values fv_typ g" "w |\<notin>| ctx_collect_values fv_typ g"
      "y |\<notin>| fv_typ R" "w |\<notin>| fv_typ R" "w \<noteq> y"
  shows "inert md (ctx_push (ctx_push g y v_loc (typ_and (typ_bnd R) (mut_marker typ_bot)))
    w v_ref (typ_and (typ_bnd R) (mut_marker typ_bot)))"
proof -
  let ?Ty = "typ_and (typ_bnd R) (mut_marker typ_bot)"
  let ?p = "ctx_push g y v_loc ?Ty"
  have m: "mode_refcaps' md = mode_refcaps_mutability"
    using mode by (cases md) (simp_all add: mode_has_mutability'_def mode_refcaps'_def)
  have cap: "refcap_inert_type md (mut_marker typ_bot) v_loc"
    by (simp add: refcap_inert_type_def m refcap_inert_mutability.intros)
  have loc: "inert_typ md ?Ty v_loc" by (rule inert_typ.intros(2)[OF row(1) cap row(2)])
  from inert loc scope have "inert md ?p" by (auto intro!: inert.intros)
  with mode row scope show ?thesis by (auto intro!: inert_read_extension)
qed

lemma heap_correspond_allocate:
  fixes g' e' h'
  assumes mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and fresh: "y |\<notin>| ctx_dom g" "w |\<notin>| ctx_dom g" "w \<noteq> y"
      "y |\<notin>| dom_env h" "w |\<notin>| dom_env e"
    and ctx: "g' = ctx_push (ctx_push g y v_loc (typ_and (typ_bnd R) (mut_marker typ_bot)))
      w v_ref (typ_and (typ_bnd R) (mut_marker typ_bot))"
    and env: "e' = (w,y)#e" and hp: "h' = (y,item_obj ds)#h"
    and defs: "ty_defs md g' (objctx_heap y R) e' ds (open_rec_typ 0 y R)"
    and kinds: "defs_varkinds g' ds"
  shows "heap_correspond md g' e' h'" "ctx_extends g g'" "renv_extends e e'"
proof -
  let ?Ty = "typ_and (typ_bnd R) (mut_marker typ_bot)"
  let ?p = "ctx_push g y v_loc ?Ty"
  from fresh have wf: "w |\<notin>| ctx_dom ?p" by simp
  show G: "ctx_extends g g'"
    unfolding ctx by (rule ctx_extends_trans[OF ctx_extends_fresh[OF fresh(1)] ctx_extends_fresh[OF wf]])
  show E: "renv_extends e e'"
    unfolding env using fresh(5)
    by (auto simp: renv_extends_def binds_def dest: binds_in_dom_env[unfolded binds_def])
  from heap have ok: "ctx_ok g" and weak: "ctx_weakens g" and corr: "renv_corr md g e"
    and dom: "ctx_kdom v_ref g = dom_env e" "ctx_kdom v_loc g = dom_env h"
    and distinct: "distinct (map fst e)" "distinct (map fst h)" by (simp_all add: heap_correspond_def)
  have no_fun: "\<not> mode_has_fun' md"
    using mode by (cases md) (simp_all add: mode_has_mutability'_def mode_has_fun'_def)
  have same: "typ_corr md ?Ty ?Ty"
    by (rule typ_corr.intros(1)) (use mode in \<open>cases md; simp_all add: mode_has_mutability'_def mode_refcap_corr'_def\<close>)
  have corr': "renv_corr md g' e'"
    unfolding ctx env
    by (rule renv_corr.intros(2)[OF ctx_binds_k_after.intros(1) ctx_binds_k_after.intros(1) same
      renv_corr_push[OF renv_corr_push[OF corr fresh(1)] wf]])
  have items: "ty_item_s md g' e' h' x" if "x |\<in>| dom_env h'" for x
  proof (cases "x = y")
    case True
    have loc: "ctx_binds y ?Ty g'" unfolding ctx
      by (rule ctx_binds.intros(2)[OF fresh(3)[symmetric] ctx_binds.intros(1)])
    have obj: "binds y (item_obj ds) h'" by (simp add: hp binds_def)
    from ty_item_s.intros(2)[OF loc obj defs kinds] True show ?thesis by simp
  next
    case False
    with that heap have "ty_item_s md g e h x"
      by (auto simp: hp dom_env_def heap_correspond_def)
    then obtain S A ds0 where binding: "ctx_binds x (typ_and (typ_bnd S) A) g"
      and obj: "binds x (item_obj ds0) h" and def: "ty_defs md g (objctx_heap x S) e ds0 (open_rec_typ 0 x S)"
      and kr: "defs_varkinds g ds0" using no_fun by (cases rule: ty_item_s.cases) auto
    from obj False have obj': "binds x (item_obj ds0) h'" by (simp add: hp binds_def)
    have def': "ty_defs md g' (objctx_heap x S) e' ds0 (open_rec_typ 0 x S)"
      by (rule extend_term_typing[THEN conjunct2, THEN conjunct2, THEN conjunct2, rule_format, OF def G E])
    have kr': "defs_varkinds g' ds0"
      unfolding ctx by (rule defs_varkinds_push[OF defs_varkinds_push[OF kr fresh(1)] wf])
    show ?thesis by (rule ty_item_s.intros(2)[OF ctx_extends_binds[OF G binding] obj' def' kr'])
  qed
  have no_e: "w \<notin> set (map fst e)" and no_h: "y \<notin> set (map fst h)"
    using fresh(5,4) by (simp_all only: dom_env_def fset_of_list_elem) simp_all
  have distinct': "distinct (map fst e')" "distinct (map fst h')" using distinct no_e no_h by (simp_all add: env hp)
  have dom': "ctx_kdom v_ref g' = dom_env e'" "ctx_kdom v_loc g' = dom_env h'"
    unfolding ctx env hp by (simp_all add: dom_env_def dom[unfolded dom_env_def])
  show "heap_correspond md g' e' h'"
    using ok weak fresh(1) wf distinct' dom' corr' items
    by (auto simp: heap_correspond_def ctx intro: ctx_ok.intros ctx_weakens.intros)
qed


lemma definition_varkinds_from_fields:
  assumes typed: "ty_def md g go e d D" and hidden: "mode_visibility' md = mode_visibility_hide_method"
    and field: "\<And>a z. d = def_fld a (avar_f z) \<Longrightarrow> ctx_k g z v_loc"
  shows "def_varkinds g d"
  using typed
proof (cases rule: ty_def.cases)
  case ty_def_typ
  then show ?thesis by (auto intro: def_varkinds.intros)
next
  case ty_def_fld
  then show ?thesis using field by (auto intro: def_varkinds.intros)
next
  case ty_def_met
  then obtain m t where d: "d = def_met m t" by blast
  from typed d have meth: "ty_def md g go e (def_met m t) D" by simp
  have "all_tfree_k tfree_trm g t v_ref"
    unfolding all_tfree_k_def using typed_method_no_free[OF meth hidden] by blast
  with d show ?thesis by (auto intro: def_varkinds.intros)
qed

lemma definitions_varkinds_from_fields:
  assumes typed: "ty_defs md g go e ds D"
    and field: "\<And>a z. defs_has ds (def_fld a (avar_f z)) \<Longrightarrow> ctx_k g z v_loc"
    and hidden: "mode_visibility' md = mode_visibility_hide_method"
  shows "defs_varkinds g ds"
  using typed field
proof (induction ds arbitrary: D rule: measure_induct_rule[where f=size])
  case (less ds)
  from less.prems(1) show ?case
  proof (cases rule: ty_defs.cases)
    case (ty_defs_one d E)
    then have st: "ds = defs_cons defs_nil d" and elem: "ty_def md g go e d E" by auto
    have "def_varkinds g d"
    proof (rule definition_varkinds_from_fields[OF elem hidden])
      fix a z
      assume "d = def_fld a (avar_f z)"
      then have "defs_has ds (def_fld a (avar_f z))" by (simp add: st defs_has_def)
      then show "ctx_k g z v_loc" by (rule less.prems(2))
    qed
    with st show ?thesis by (auto intro: defs_varkinds.intros)
  next
    case (ty_defs_cons rest A d E)
    then have st: "ds = defs_cons rest d" and elem: "ty_def md g go e d E"
      and tail: "ty_defs md g go e rest A" and absent: "defs_hasnt rest (def_label d)"
      by auto
    have smaller: "size rest < size ds" by (simp add: st)
    have rest: "defs_varkinds g rest"
    proof (rule less.IH[OF smaller tail])
      fix a z
      assume "defs_has rest (def_fld a (avar_f z))"
      with absent have "defs_has ds (def_fld a (avar_f z))"
        by (auto simp: st defs_has_def defs_hasnt_def)
      then show "ctx_k g z v_loc" by (rule less.prems(2))
    qed
    have "def_varkinds g d"
    proof (rule definition_varkinds_from_fields[OF elem hidden])
      fix a z
      assume "d = def_fld a (avar_f z)"
      then have "defs_has ds (def_fld a (avar_f z))" by (simp add: st defs_has_def)
      then show "ctx_k g z v_loc" by (rule less.prems(2))
    qed
    with rest st show ?thesis by (auto intro: defs_varkinds.intros)
  qed
qed

lemma runtime_typing_allocated_body:
  assumes mode: "mode_has_mutability' md"
    and typed: "runtime_typing md g (config_mk (trm_lit (lit_obj R ds) b) fs h e lv) T"
    and fresh: "fresh_in_config [y,w] (config_mk (trm_lit (lit_obj R ds) b) fs h e lv)"
    and ctx: "g' = ctx_push (ctx_push g y v_loc (typ_and (typ_bnd R) (mut_marker typ_bot)))
      w v_ref (typ_and (typ_bnd R) (mut_marker typ_bot))"
    and ds: "ds' = deref_defs ((w,y)#e) (open_rec_defs 0 w ds)"
    and defs: "ty_defs md g' (objctx_heap y R) ((w,y)#e) ds' (open_rec_typ 0 y R)"
  shows "runtime_typing md g'
    (config_mk (open_rec_trm 0 w b) fs ((y,item_obj ds')#h) ((w,y)#e)
      (fv_config (config_mk (trm_lit (lit_obj R ds) b) fs h e lv))) T"
proof -
  let ?old = "config_mk (trm_lit (lit_obj R ds) b) fs h e lv"
  let ?Ty = "typ_and (typ_bnd R) (mut_marker typ_bot)"
  let ?p = "ctx_push g y v_loc ?Ty"
  let ?e = "(w,y)#e"
  let ?h = "(y,item_obj ds')#h"
  let ?new = "config_mk (open_rec_trm 0 w b) fs ?h ?e (fv_config ?old)"
  from typed obtain U where inert: "inert md g" and heap: "heap_correspond md g e h"
    and stack: "ty_stack md g e U fs T" and stack_k: "all_tfree_k tfree_stack g fs v_ref"
    and lit: "ty_trm md g objctx_empty e (trm_lit (lit_obj R ds) b) U"
    and free: "all_tfree_k tfree_trm g (trm_lit (lit_obj R ds) b) v_ref"
    and dom: "ctx_dom g |\<subseteq>| fv_config ?old"
    and types: "ctx_collect_values fv_typ g |\<subseteq>| fv_config ?old"
    and ret: "fv_typ T |\<subseteq>| fv_config ?old"
    by (cases rule: runtime_typing.cases) auto
  from fresh dom types have scope: "y |\<notin>| ctx_dom g" "w |\<notin>| ctx_dom g"
    "y |\<notin>| ctx_collect_values fv_typ g" "w |\<notin>| ctx_collect_values fv_typ g"
    "y |\<notin>| fv_typ R" "w |\<notin>| fv_typ R" "w \<noteq> y"
    "y |\<notin>| dom_env h" "w |\<notin>| dom_env e"
    by (auto simp: fresh_in_config_def)
  have wf: "w |\<notin>| ctx_dom ?p" using scope by simp
  have y_kind: "ctx_k g' y v_loc"
    unfolding ctx ctx_k_def
    by (blast intro: ctx_binds_k_after.intros(1) ctx_binds_k_after.intros(2)[OF scope(7)[symmetric]])
  have w_kind: "ctx_k g' w v_ref"
    unfolding ctx ctx_k_def by (blast intro: ctx_binds_k_after.intros(1))
  have old_alias_kind: "ctx_k g z v_loc" if "binds u z e" for u z
    by (rule heap_correspond_alias_kind[OF heap that])
  have hidden: "mode_visibility' md = mode_visibility_hide_method"
    using mode by (cases md) (simp_all add: mode_has_mutability'_def mode_visibility'_def)
  have kinds: "defs_varkinds g' ds'"
  proof (rule definitions_varkinds_from_fields[OF defs _ hidden])
    fix a z
    assume field: "defs_has ds' (def_fld a (avar_f z))"
    from allocation_field_origin[OF typed fresh field[unfolded ds]] have
      "z = y \<or> (\<exists>u. defs_has ds (def_fld a (avar_f u)) \<and> binds u z e)" .
    with y_kind show "ctx_k g' z v_loc" unfolding ctx
      by (meson ctx_kind_push[OF _ wf] ctx_kind_push[OF _ scope(1)] old_alias_kind)
  qed
  from heap_correspond_allocate[OF mode heap scope(1,2,7,8,9) ctx refl refl defs kinds]
  have heap': "heap_correspond md g' ?e ?h" and G: "ctx_extends g g'" and E: "renv_extends e ?e" by simp_all
  have ref: "ctx_binds w ?Ty g'" unfolding ctx by (rule ctx_binds.intros(1))
  from heap' have weak: "ctx_weakens g'" by (simp add: heap_correspond_def)
  have body: "ty_trm md g' objctx_empty ?e (open_rec_trm 0 w b) U"
    by (rule object_literal_body_typing[OF mode lit G E weak ref])
  from object_literal_typing[OF lit] obtain S where "ty_lit md g objctx_empty e (lit_obj R ds) S" by blast
  from literal_record_shape[OF this] obtain ls where row: "record_typ R ls" "typ_indep (avar_b 0) R" by blast
  have inert': "inert md g'" unfolding ctx by (rule allocation_inert_context[OF mode inert row scope(1-7)])
  have stack': "ty_stack md g' ?e U fs T" by (rule ty_stack_extend[OF stack G E])
  have lifted: "ctx_k g z k \<Longrightarrow> ctx_k g' z k" for z k
    unfolding ctx by (rule ctx_kind_push[OF ctx_kind_push[OF _ scope(1)] wf])
  have stack_k': "all_tfree_k tfree_stack g' fs v_ref" using stack_k lifted unfolding all_tfree_k_def by blast
  have free': "all_tfree_k tfree_trm g' (open_rec_trm 0 w b) v_ref"
    using free w_kind by (auto simp: all_tfree_k_def dest: tfree_open_cases intro: lifted tfree_trm_lit_r)
  have fv: "fv_config ?old |\<subseteq>| fv_config ?new" by auto
  have dom': "ctx_dom g' |\<subseteq>| fv_config ?new" using dom fv unfolding ctx by (auto simp: dom_env_def)
  have types': "ctx_collect_values fv_typ g' |\<subseteq>| fv_config ?new"
    using types fv unfolding ctx by auto
  show ?thesis
    by (rule runtime_typing.intros[OF inert' heap' stack' stack_k' body free' refl dom' types' order_trans[OF ret fv]])
qed

lemma tyq_record_destination:
  "tyq_typ e (typ_rcd D) V \<Longrightarrow> \<exists>E. V = typ_rcd E \<and> tyq_typ e (typ_rcd D) (typ_rcd E)"
  by (erule tyq_typ.cases) (auto elim!: typ_andor.cases typ_nulary.cases intro: tyq_typ.intros)

lemma tyq_intersection_destination:
  "tyq_typ e (typ_and A B) V \<Longrightarrow>
    \<exists>C D. V = typ_and C D \<and> tyq_typ e A C \<and> tyq_typ e B D"
  by (erule tyq_typ.cases) (auto elim!: typ_andor.cases typ_nulary.cases)

lemma tyq_union_destination:
  "tyq_typ e (typ_or A B) V \<Longrightarrow>
    \<exists>C D. V = typ_or C D \<and> tyq_typ e A C \<and> tyq_typ e B D"
  by (erule tyq_typ.cases) (auto elim!: typ_andor.cases typ_nulary.cases)

lemma tyq_transitive:
  "tyq_typ e A B \<Longrightarrow> tyq_typ e B C \<Longrightarrow> tyq_typ e A C"
  apply (induction arbitrary: C rule: tyq_typ.induct)
  subgoal by blast
  subgoal premises p for f e A B D E C
  proof -
    from p(1) show ?thesis
    proof (cases rule: typ_andor.cases)
      assume f: "f = typ_and"
      from tyq_intersection_destination[OF p(6)[unfolded f]] obtain B' E'
        where C: "C = typ_and B' E'" and q: "tyq_typ e B B'" "tyq_typ e E E'" by blast
      show ?thesis unfolding f C
        by (rule tyq_typ_andor[OF typ_andor.intros(1) p(3)[OF q(1)] p(5)[OF q(2)]])
    next
      assume f: "f = typ_or"
      from tyq_union_destination[OF p(6)[unfolded f]] obtain B' E'
        where C: "C = typ_or B' E'" and q: "tyq_typ e B B'" "tyq_typ e E E'" by blast
      show ?thesis unfolding f C
        by (rule tyq_typ_andor[OF typ_andor.intros(2) p(3)[OF q(1)] p(5)[OF q(2)]])
    qed
  qed
  subgoal premises p for e A B D E C
  proof -
    from p(4) obtain F G where C: "C = typ_fun F G"
      and q: "tyq_typ e B F" "\<forall>x. tyq_typ e (open_rec_typ 0 x E) (open_rec_typ 0 x G)"
      by (cases rule: tyq_typ.cases) (auto elim!: typ_andor.cases typ_nulary.cases)
    show ?thesis unfolding C by (rule tyq_typ_fun[OF p(2)[OF q(1)]]) (use p(3) q(2) in fast)
  qed
  subgoal premises p for e A B D E a C
  proof -
    from p(5) obtain F G where C: "C = typ_rcd (dec_fld a F G)"
      and q: "tyq_typ e B F" "tyq_typ e E G"
      by (cases rule: tyq_typ.cases) (auto elim!: typ_andor.cases typ_nulary.cases)
    show ?thesis unfolding C by (rule tyq_typ_fld[OF p(2)[OF q(1)] p(4)[OF q(2)]])
  qed
  subgoal premises p for e A B D E a C
  proof -
    from p(3) obtain F G where C: "C = typ_rcd (dec_typ a F G)"
      and q: "\<forall>x. tyq_typ e (open_rec_typ 0 x B) (open_rec_typ 0 x F)"
        "\<forall>x. tyq_typ e (open_rec_typ 0 x E) (open_rec_typ 0 x G)"
      by (cases rule: tyq_typ.cases) (auto elim!: typ_andor.cases typ_nulary.cases)
    show ?thesis unfolding C by (rule tyq_typ_typ) (use p(1,2) q in fast)+
  qed
  subgoal premises p using p(2) p(1)
    by (cases rule: tyq_typ.cases) (auto elim!: typ_andor.cases typ_nulary.cases intro: tyq_typ_sel_normal tyq_var_trans)
  subgoal by blast
  subgoal premises p for e A B C
  proof -
    from p(2) obtain D where C: "C = typ_bnd D"
      and q: "\<forall>x. tyq_typ e (open_rec_typ 0 x B) (open_rec_typ 0 x D)"
      by (cases rule: tyq_typ.cases) (auto elim!: typ_andor.cases typ_nulary.cases)
    show ?thesis unfolding C by (rule tyq_typ_bnd) (use p(1) q in fast)
  qed
  subgoal premises p for e A B D E U V m C
  proof -
    from p(5) obtain F G W where C: "C = typ_rcd (dec_met m F G W)"
      and q: "\<forall>x. tyq_typ e (open_rec_typ 0 x B) (open_rec_typ 0 x F)"
        "tyq_typ e E G"
        "\<forall>x y. tyq_typ e (open_rec_typ 0 x (open_rec_typ 1 y V))
          (open_rec_typ 0 x (open_rec_typ 1 y W))"
      by (cases rule: tyq_typ.cases) (auto elim!: typ_andor.cases typ_nulary.cases)
    show ?thesis unfolding C
      by (rule tyq_typ_met[OF _ p(3)[OF q(2)]]) (use p(1,4) q(1,3) in fast)+
  qed
  done

lemma literal_definitions_at_fresh:
  assumes lit: "ty_lit md g objctx_empty e (lit_obj R ds) T"
    and fresh: "w |\<notin>| ctx_dom g"
  shows "ty_defs md g (objctx_lit w R) e (open_rec_defs 0 w ds) (open_rec_typ 0 w R)"
proof -
  from lit obtain L where src: "\<forall>s. s |\<notin>| L \<longrightarrow>
    ty_defs md g (objctx_lit s R) e (open_rec_defs 0 s ds) (open_rec_typ 0 s R)"
    by (cases rule: ty_lit.cases) auto
  obtain s where s: "s |\<notin>| L |\<union>| typing_names g e |\<union>| fv_typ R |\<union>| fv_defs ds"
    by (rule choose_fresh_var)
  let ?f = "id(s := w)"
  have empty: "s |\<notin>| ctx_dom g" "s |\<notin>| ctx_collect_values fv_typ g"
    "s |\<notin>| dom_env e" "s |\<notin>| fv_values (\<lambda>x. {|x|}) e"
    using s by (simp_all add: typing_names_def)
  have map: "term_renaming md ?f g e g e"
    by (rule term_renaming_replace_free[OF empty])
  have defs: "ty_defs md g (objctx_lit s R) e (open_rec_defs 0 s ds) (open_rec_typ 0 s R)"
    using src s by auto
  have R: "rename_typ ?f R = R"
  proof -
    have "rename_typ ?f R = rename_typ id R"
      by (rule rename_type_cong(1)) (use s in auto)
    then show ?thesis by simp
  qed
  have ds: "rename_defs ?f ds = ds"
  proof -
    have "rename_defs ?f ds = rename_defs id ds"
      by (rule rename_term_cong(4)) (use s in auto)
    then show ?thesis by simp
  qed
  from ty_defs_rename[OF defs map] fresh show ?thesis
    by (simp add: R ds)
qed

lemma tyq_typ_refl:
  "tyq_typ e T T"
proof (induction T rule: measure_induct_rule[where f=size])
  case (less T)
  show ?case
  proof (cases T)
    case (typ_rcd D)
    show ?thesis
    proof (cases D)
      case (dec_typ a A B)
      show ?thesis unfolding typ_rcd dec_typ
      proof (intro tyq_typ_typ allI)
        fix x show "tyq_typ e (open_rec_typ 0 x A) (open_rec_typ 0 x A)"
          by (rule less.IH) (simp add: typ_rcd dec_typ)
      next
        fix x show "tyq_typ e (open_rec_typ 0 x B) (open_rec_typ 0 x B)"
          by (rule less.IH) (simp add: typ_rcd dec_typ)
      qed
    next
      case (dec_fld a A B)
      show ?thesis unfolding typ_rcd dec_fld
        by (rule tyq_typ_fld; rule less.IH; simp add: typ_rcd dec_fld)
    next
      case (dec_met m C Z U)
      show ?thesis unfolding typ_rcd dec_met
        by (rule tyq_typ_met; (intro allI)?; rule less.IH; simp add: typ_rcd dec_met)
    qed
  next
    case (typ_and A B)
    show ?thesis unfolding typ_and
      by (rule tyq_typ_andor[OF typ_andor.intros(1)]; rule less.IH; simp add: typ_and)
  next
    case (typ_or A B)
    show ?thesis unfolding typ_or
      by (rule tyq_typ_andor[OF typ_andor.intros(2)]; rule less.IH; simp add: typ_or)
  next
    case (typ_bnd A)
    show ?thesis unfolding typ_bnd
      by (rule tyq_typ_bnd; intro allI; rule less.IH; simp add: typ_bnd)
  next
    case (typ_fun A B)
    show ?thesis unfolding typ_fun
      by (rule tyq_typ_fun; (intro allI)?; rule less.IH; simp add: typ_fun)
  qed (auto intro: tyq_typ_nulary typ_nulary.intros tyq_typ_sel)
qed

lemma term_renaming_extensions:
  assumes "ctx_extends g g'" "renv_extends e e'"
  shows "term_renaming md id g e g' e'"
  using assms unfolding term_renaming_def type_renaming_def ctx_extends_def renv_extends_def renv_renames_def
  by (intro conjI exI[of _ "{||}"]) (auto intro: ty_var_var tyq_var_binds)

lemma term_renaming_target_extensions:
  assumes "term_renaming md f g e g' e'" "ctx_extends g' g''"
  shows "term_renaming md f g e g'' e'"
  using assms unfolding term_renaming_def type_renaming_def ctx_extends_def
  by (meson ty_var_extend ctx_extends_def renv_extends_refl)

lemma renv_alias_record:
  assumes "mode_has_mutability' md" "ctx_ok g" "renv_corr md g e" "binds w x e"
  obtains R C where
    "ctx_binds w (typ_and (typ_bnd R) (mut_marker C)) g"
    "ctx_binds x (typ_and (typ_bnd R) (mut_marker typ_bot)) g"
proof -
  from renv_corr_binding[OF assms(3,4)] obtain tw tx mid tail where
    ref: "ctx_binds_k_after w v_ref tw g mid" and
    loc: "ctx_binds_k_after x v_loc tx mid tail" and precise: "typ_corr md tw tx" by blast
  have mode: "mode_refcap_corr' md = mode_refcap_corr_ref_mutability"
    and no_fun: "\<not> mode_has_fun' md"
    using assms(1) by (cases md, simp_all add: mode_has_mutability'_def
        mode_refcap_corr'_def mode_has_fun'_def)+
  from precise obtain R C where
    "tw = typ_and (typ_bnd R) (mut_marker C)"
    "tx = typ_and (typ_bnd R) (mut_marker typ_bot)"
    using mode no_fun by (cases rule: typ_corr.cases) auto
  then show thesis
    using that ctx_binds_after_lookup[OF ref]
      ctx_after_lift_lookup[OF ref assms(2) ctx_binds_after_lookup[OF loc]]
    by blast
qed

lemma renv_alias_ty_var:
  assumes mode: "mode_has_mutability' md" and ok: "ctx_ok g" and corr: "renv_corr md g e"
    and binds: "binds w x e" and typed: "ty_var md g objctx_empty e w T"
  shows "ty_var md g objctx_empty e x T"
proof (rule ty_var_retarget[OF typed tyq_var_binds[OF binds]])
  fix A
  assume old: "ctx_binds w A g"
  from renv_alias_record[OF mode ok corr binds] obtain R C where
    ref: "ctx_binds w (typ_and (typ_bnd R) (mut_marker C)) g" and
    loc: "ctx_binds x (typ_and (typ_bnd R) (mut_marker typ_bot)) g" .
  have bound: "subtyp md g objctx_empty e (mut_marker typ_bot) (mut_marker C)"
    by (rule subtyp_mut_marker) (simp add: subtyp_bot)
  have "subtyp md g objctx_empty e (typ_and (typ_bnd R) (mut_marker typ_bot))
    (typ_and (typ_bnd R) (mut_marker C))"
    by (rule subtyp_and2[OF subtyp_and11 subtyp_trans[OF subtyp_and12 bound]])
  from ty_var_sub[OF ty_var_var[OF loc] this] ctx_binds_unique[OF ref old]
  show "ty_var md g objctx_empty e x A" by simp
qed

lemma allocation_method_relay:
  assumes hidden: "mode_visibility' md = mode_visibility_hide_method"
    and map: "term_renaming md id (ctx_obj g (objctx_lit w R)) e g' e'"
    and self: "tyq_typ e' (open_rec_typ 0 y R) (open_rec_typ 0 w R)"
    and C: "\<forall>a. tyq_typ e' (open_rec_typ 0 a C) (open_rec_typ 0 a C')"
    and Z: "tyq_typ e' Z Z'"
    and U: "\<forall>a b. tyq_typ e' (open_rec_typ 0 a (open_rec_typ 1 b U))
      (open_rec_typ 0 a (open_rec_typ 1 b U'))"
    and method: "ty_def md g (objctx_lit w R) e (def_met m t) (dec_met m C Z U)"
  shows "ty_def md g' (objctx_heap y R) e' (def_met m t) (dec_met m C' Z' U')"
proof -
  let ?G = "ctx_hide (ctx_obj g (objctx_lit w R))"
  let ?G' = "ctx_hide g'"
  from method obtain L where body: "\<forall>a. a |\<notin>| L \<longrightarrow> (\<forall>b. b \<noteq> a \<longrightarrow> b |\<notin>| L
    \<longrightarrow> ty_trm md (ctx_obj_met md g (objctx_lit w R) a Z b C) objctx_empty e
        (open_rec_trm 0 a (open_rec_trm 1 b t)) (open_rec_typ 0 a (open_rec_typ 1 b U)))"
    by (cases rule: ty_def.cases) auto
  have base: "term_renaming md id ?G e ?G' e'" by (rule term_renaming_hide[OF map])
  show ?thesis
  proof (rule ty_def_met[where vL="L |\<union>| ctx_dom g'"], intro allI impI)
    fix a b
    assume a: "a |\<notin>| L |\<union>| ctx_dom g'" and b: "b |\<notin>| L |\<union>| ctx_dom g'"
      and neq: "b \<noteq> a"
    let ?A = "ctx_push ?G' a v_par Z'"
    let ?recv = "typ_and (open_rec_typ 0 a C) (typ_and (open_rec_typ 0 w R) (open_rec_typ 0 b R))"
    let ?recv' = "typ_and (open_rec_typ 0 a C') (typ_and (open_rec_typ 0 y R) (open_rec_typ 0 b R))"
    let ?B = "ctx_push ?A b v_recv ?recv'"
    have ext: "ctx_extends ?G' ?A" "ctx_extends ?A ?B"
      using a b neq by (auto intro!: ctx_extends_fresh)
    have ext': "ctx_extends ?G' ?B" by (rule ctx_extends_trans[OF ext])
    have map': "term_renaming md id ?G e ?B e'"
      by (rule term_renaming_target_extensions[OF base ext'])
    have a_raw: "ctx_binds a Z' ?B"
      by (rule ctx_binds.intros(2)[OF neq[symmetric] ctx_binds.intros(1)])
    have a_type: "ty_var md ?B objctx_empty e' (id a) (rename_typ id Z)"
      using ty_var_sub[OF ty_var_var[OF a_raw] subtyp_tyq[OF tyq_typ_symmetric[OF Z]]] by simp
    have a_vis: "ctx_vis ?B (id a)" using neq by (auto intro: ctx_vis.intros)
    have map_a: "term_renaming md id (ctx_push ?G a v_par Z) e ?B e'"
      by (rule term_renaming_bind[OF map' a_type a_vis])
    have raw_pair: "tyq_typ e'
        (typ_and (open_rec_typ 0 y R) (open_rec_typ 0 b R))
        (typ_and (open_rec_typ 0 w R) (open_rec_typ 0 b R))"
      by (rule tyq_typ_andor[OF typ_andor.intros(1) self tyq_typ_refl])
    have conv: "tyq_typ e' ?recv' ?recv"
      by (rule tyq_typ_andor[OF typ_andor.intros(1) tyq_typ_symmetric[OF C[rule_format]] raw_pair])
    have b_type: "ty_var md ?B objctx_empty e' (id b) (rename_typ id ?recv)"
      using ty_var_sub[OF ty_var_var[OF ctx_binds.intros(1)] subtyp_tyq[OF conv], of md] by simp
    have b_vis: "ctx_vis ?B (id b)" by (auto intro: ctx_vis.intros)
    have map_b: "term_renaming md id (ctx_push (ctx_push ?G a v_par Z) b v_recv ?recv) e ?B e'"
      by (rule term_renaming_bind[OF map_a b_type b_vis])
    from body a b neq have old: "ty_trm md (ctx_push (ctx_push ?G a v_par Z) b v_recv ?recv)
      objctx_empty e (open_rec_trm 0 a (open_rec_trm 1 b t)) (open_rec_typ 0 a (open_rec_typ 1 b U))"
      by (auto simp: hidden ctx_obj_met_def)
    from ty_trm_sub[OF ty_trm_rename[OF old map_b, simplified] subtyp_tyq[OF U[rule_format, of a b], simplified]]
    show "ty_trm md (ctx_obj_met md g' (objctx_heap y R) a Z' b C') objctx_empty e'
      (open_rec_trm 0 a (open_rec_trm 1 b t)) (open_rec_typ 0 a (open_rec_typ 1 b U'))"
      by (simp add: hidden ctx_obj_met_def)
  qed
qed


lemma tyq_bot_destination:
  "tyq_typ e T typ_bot \<Longrightarrow> T = typ_bot"
  by (erule tyq_typ.cases) (auto elim!: typ_andor.cases)

lemma allocation_definition_relay:
  assumes mode: "mode_has_mutability' md"
    and heap: "ctx_ok g'" "ctx_weakens g'" "renv_corr md g' e'"
    and map: "term_renaming md id (ctx_obj g (objctx_lit w R)) e g' e'"
    and targets: "\<forall>p q. (p,q) \<in> set e' \<longrightarrow> q |\<notin>| dom_env e'"
    and self: "tyq_typ e' (open_rec_typ 0 y R) (open_rec_typ 0 w R)"
    and ty: "ty_def md g (objctx_lit w R) e d D"
    and q: "tyq_typ e' (typ_rcd D) (typ_rcd E)" and row: "record_dec E"
    and field: "\<And>a u. d = def_fld a (avar_f u) \<Longrightarrow> u |\<in>| dom_env e'"
  shows "ty_def md g' (objctx_heap y R) e' (deref_def e' d) E \<and>
    (\<forall>a u S. d = def_fld a (avar_f u) \<and> E = dec_fld a S S \<longrightarrow>
      ty_var md g' objctx_empty e' u S)"
  using ty
proof (cases rule: ty_def.cases)
  case (ty_def_typ L T V a)
  then have d: "d = def_typ (typ_label_normal a) T"
    and D: "D = dec_typ (typ_label_normal a) V V"
    and orig: "\<forall>x. x |\<notin>| L \<longrightarrow> tyq_typ e (open_rec_typ 0 x T) (open_rec_typ 0 x V)" by auto
  from q[unfolded D] obtain S U where E: "E = dec_typ (typ_label_normal a) S U"
    and eq: "\<forall>x. tyq_typ e' (open_rec_typ 0 x V) (open_rec_typ 0 x S)"
      "\<forall>x. tyq_typ e' (open_rec_typ 0 x V) (open_rec_typ 0 x U)"
    by (cases rule: tyq_typ.cases) (auto elim!: typ_andor.cases typ_nulary.cases)
  from row[unfolded E] have exact: "S = U \<or> S = typ_bot" by (cases rule: record_dec.cases) auto
  have exact_upper: "S = U"
  proof (rule disjE[OF exact], assumption)
    assume S: "S = typ_bot"
    have "open_rec_typ 0 0 V = typ_bot"
      by (rule tyq_bot_destination[OF eq(1)[rule_format, of 0, unfolded S, simplified]])
    then have V: "V = typ_bot" by (cases V) auto
    have "open_rec_typ 0 0 U = typ_bot"
      by (rule tyq_bot_destination[OF tyq_typ_symmetric[OF eq(2)[rule_format, of 0, unfolded V, simplified]]])
    then show "S = U" unfolding S by (cases U) auto
  qed
  have "tyq_typ e' (open_rec_typ 0 x T) (open_rec_typ 0 x U)" if "x |\<notin>| L" for x
  proof -
    from orig that have "tyq_typ e (open_rec_typ 0 x T) (open_rec_typ 0 x V)" by auto
    from type_renaming_tyq[OF term_renaming_type[OF map] this]
    have "tyq_typ e' (open_rec_typ 0 x T) (open_rec_typ 0 x V)" by simp
    then show ?thesis by (rule tyq_transitive[OF _ eq(2)[rule_format]])
  qed
  then show ?thesis unfolding d E exact_upper
    by (auto intro: Rodot_Typing.ty_def_typ[where vL=L])
next
  case (ty_def_fld u V a)
  then have d: "d = def_fld a (avar_f u)" and D: "D = dec_fld a V V"
    and raw: "ty_var md (ctx_obj g (objctx_lit w R)) objctx_empty e u V" by auto
  from q[unfolded D] obtain S U where E: "E = dec_fld a S U" and eq: "tyq_typ e' V U"
    by (cases rule: tyq_typ.cases) (auto elim!: typ_andor.cases typ_nulary.cases)
  from row[unfolded E] have S: "S = U" by (cases rule: record_dec.cases) auto
  from ty_var_rename[OF raw term_renaming_type[OF map]] have old: "ty_var md g' objctx_empty e' u V" by simp
  from ty_var_sub[OF old subtyp_tyq[OF eq]] have u: "ty_var md g' objctx_empty e' u U" .
  from field[OF d] obtain z where bind: "binds u z e'" by (meson dom_env_has_binding)
  from renv_alias_ty_var[OF mode heap(1,3) bind u]
  have loc: "ty_var md g' objctx_empty e' z U" .
  from renv_alias_record[OF mode heap(1,3) bind] ctx_binds_visible[OF _ heap(2)]
  have vis: "ctx_vis g' z" by blast
  have "ty_def md g' (objctx_heap y R) e' (def_fld a (avar_f z)) (dec_fld a U U)"
    by (rule Rodot_Typing.ty_def_fld) (simp_all add: vis loc)
  with u show ?thesis unfolding d E S by (simp add: deref_bound_name[OF bind targets])
next
  case (ty_def_met L Z C t U m)
  then have d: "d = def_met m t" and D: "D = dec_met m C Z U" by auto
  have hidden: "mode_visibility' md = mode_visibility_hide_method"
    using mode by (cases md) (simp_all add: mode_has_mutability'_def mode_visibility'_def)
  from q[unfolded D] obtain C' Z' U' where E: "E = dec_met m C' Z' U'"
    and C: "\<forall>a. tyq_typ e' (open_rec_typ 0 a C) (open_rec_typ 0 a C')"
    and Z: "tyq_typ e' Z Z'"
    and U: "\<forall>a b. tyq_typ e' (open_rec_typ 0 a (open_rec_typ 1 b U))
      (open_rec_typ 0 a (open_rec_typ 1 b U'))"
    by (cases rule: tyq_typ.cases) (auto elim!: typ_andor.cases typ_nulary.cases)
  from allocation_method_relay[OF hidden map self C Z U ty[unfolded d D]]
  show ?thesis by (simp add: d E)
qed


lemma allocation_definitions_relay:
  assumes mode: "mode_has_mutability' md"
    and heap: "ctx_ok g'" "ctx_weakens g'" "renv_corr md g' e'"
    and map: "term_renaming md id (ctx_obj g (objctx_lit w R)) e g' e'"
    and targets: "\<forall>p q. (p,q) \<in> set e' \<longrightarrow> q |\<notin>| dom_env e'"
    and self: "tyq_typ e' (open_rec_typ 0 y R) (open_rec_typ 0 w R)"
    and ty: "ty_defs md g (objctx_lit w R) e ds A"
    and eq: "tyq_typ e' A B" and row: "record_typ B ls"
    and field: "\<And>u. tfree_defs u ds \<Longrightarrow> u |\<in>| dom_env e'"
  shows "ty_defs md g' (objctx_heap y R) e' (deref_defs e' ds) B \<and>
    (\<forall>a u S. defs_has ds (def_fld a (avar_f u)) \<and>
      record_lookup (label_fld a) B = Some (dec_fld a S S) \<longrightarrow> ty_var md g' objctx_empty e' u S)"
  using ty eq row field
proof (induction ds arbitrary: A B ls rule: measure_induct_rule[where f=size])
  case (less ds)
  from less.prems(1) show ?case
  proof (cases rule: ty_defs.cases)
    case (ty_defs_one d D)
    then have ds: "ds = defs_cons defs_nil d" and A: "A = typ_rcd D"
      and src: "ty_def md g (objctx_lit w R) e d D" by auto
    from tyq_record_destination[OF less.prems(2)[unfolded A]] obtain E where
      B: "B = typ_rcd E" and e: "tyq_typ e' (typ_rcd D) (typ_rcd E)" by blast
    from less.prems(3)[unfolded B] have row: "record_dec E" by (cases rule: record_typ.cases) auto
    have "u |\<in>| dom_env e'" if "d = def_fld a (avar_f u)" for a u
      by (rule less.prems(4)) (auto simp: ds that intro: tfree_defs_cons_r tfree_def_trm)
    from allocation_definition_relay[OF mode heap map targets self src e row this]
    show ?thesis unfolding ds B by (auto simp: defs_has_def intro: Rodot_Typing.ty_defs_one)
  next
    case (ty_defs_cons tail A0 d D)
    then have ds: "ds = defs_cons tail d" and A: "A = typ_and A0 (typ_rcd D)"
      and tail: "ty_defs md g (objctx_lit w R) e tail A0"
      and src: "ty_def md g (objctx_lit w R) e d D" and n: "defs_hasnt tail (def_label d)"
      by auto
    from tyq_intersection_destination[OF less.prems(2)[unfolded A]] obtain B0 V where
      B: "B = typ_and B0 V" and q: "tyq_typ e' A0 B0" "tyq_typ e' (typ_rcd D) V" by blast
    from tyq_record_destination[OF q(2)] obtain E where V: "V = typ_rcd E"
      and eq: "tyq_typ e' (typ_rcd D) (typ_rcd E)" by blast
    from less.prems(3)[unfolded B V] obtain ls0 where
      row: "record_typ B0 ls0" "record_dec E" "dec_label E |\<notin>| ls0"
      by (cases rule: record_typ.cases) auto
    have "u |\<in>| dom_env e'" if "d = def_fld a (avar_f u)" for a u
      by (rule less.prems(4)) (auto simp: ds that intro: tfree_defs_cons_r tfree_def_trm)
    note head = allocation_definition_relay[OF mode heap map targets self src eq row(2) this]
    note hd = head[THEN conjunct1]
    note hd_field = head[THEN conjunct2]
    have smaller: "size tail < size ds" by (simp add: ds)
    have fk: "tfree_defs u tail \<Longrightarrow> u |\<in>| dom_env e'" for u
      by (rule less.prems(4)) (auto simp: ds intro: tfree_defs_cons_l)
    note rest = less.IH[OF smaller tail q(1) row(1) fk]
    note tl = rest[THEN conjunct1]
    note tl_field = rest[THEN conjunct2]
    have absent: "defs_hasnt (deref_defs e' tail) (def_label (deref_def e' d))"
      using n by (simp add: defs_hasnt_def get_def_deref)
    have label: "dec_label E = def_label d"
      using typed_def_label[OF hd] by simp
    from Rodot_Typing.ty_defs_cons[OF tl hd absent] hd_field tl_field label
    show ?thesis unfolding ds B V by (auto simp: defs_has_def split: if_splits)
  qed
qed


lemma runtime_allocation_typing:
  assumes mode: "mode_has_mutability' md"
    and typed: "runtime_typing md g (config_mk (trm_lit (lit_obj R ds) b) fs h e lv) T"
    and fresh: "fresh_in_config [y,w] (config_mk (trm_lit (lit_obj R ds) b) fs h e lv)"
    and ctx: "g' = ctx_push (ctx_push g y v_loc (typ_and (typ_bnd R) (mut_marker typ_bot)))
      w v_ref (typ_and (typ_bnd R) (mut_marker typ_bot))"
    and ds: "ds' = deref_defs ((w,y)#e) (open_rec_defs 0 w ds)"
  shows "runtime_typing md g'
    (config_mk (open_rec_trm 0 w b) fs ((y,item_obj ds')#h) ((w,y)#e)
      (fv_config (config_mk (trm_lit (lit_obj R ds) b) fs h e lv))) T"
    and "\<And>a u S. defs_has (open_rec_defs 0 w ds) (def_fld a (avar_f u)) \<Longrightarrow>
      record_lookup (label_fld a) (open_rec_typ 0 y R) = Some (dec_fld a S S) \<Longrightarrow>
      ty_var md g' objctx_empty ((w,y)#e) u S"
proof -
  let ?old = "config_mk (trm_lit (lit_obj R ds) b) fs h e lv"
  let ?Ty = "typ_and (typ_bnd R) (mut_marker typ_bot)"
  let ?p = "ctx_push g y v_loc ?Ty"
  let ?e = "(w,y)#e"
  from typed obtain U where hp: "heap_correspond md g e h"
    and trm: "ty_trm md g objctx_empty e (trm_lit (lit_obj R ds) b) U"
    and free: "all_tfree_k tfree_trm g (trm_lit (lit_obj R ds) b) v_ref"
    and dom: "ctx_dom g |\<subseteq>| fv_config ?old"
    by (cases rule: runtime_typing.cases) auto
  from fresh dom have freed: "y |\<notin>| ctx_dom g" "w |\<notin>| ctx_dom g" "w \<noteq> y"
    and e_fresh: "y |\<notin>| dom_env e" "w |\<notin>| dom_env e"
      "w |\<notin>| fv_values (\<lambda>x. {|x|}) e"
    by (auto simp: fresh_in_config_def)
  have w_fresh: "w |\<notin>| ctx_dom ?p" using freed by simp
  from hp have ok: "ctx_ok g" and weak: "ctx_weakens g" and corr: "renv_corr md g e"
    and ref_dom: "ctx_kdom v_ref g = dom_env e" by (simp_all add: heap_correspond_def)
  have ok': "ctx_ok g'" and weak': "ctx_weakens g'"
    unfolding ctx using ok weak freed(1) w_fresh by (auto intro: ctx_ok.intros ctx_weakens.intros)
  have typ_corr: "typ_corr md ?Ty ?Ty"
    by (rule typ_corr.intros(1)) (use mode in \<open>cases md; simp_all add: mode_has_mutability'_def mode_refcap_corr'_def\<close>)
  have corr': "renv_corr md g' ?e"
    unfolding ctx
    by (rule renv_corr.intros(2)[OF ctx_binds_k_after.intros(1) ctx_binds_k_after.intros(1) typ_corr
      renv_corr_push[OF renv_corr_push[OF corr freed(1)] w_fresh]])
  have G: "ctx_extends g g'"
    unfolding ctx by (rule ctx_extends_trans[OF ctx_extends_fresh[OF freed(1)] ctx_extends_fresh[OF w_fresh]])
  have E: "renv_extends e ?e"
    using e_fresh(2) by (auto simp: renv_extends_def binds_def dest: binds_in_dom_env[unfolded binds_def])
  from object_literal_typing[OF trm] obtain A where lit: "ty_lit md g objctx_empty e (lit_obj R ds) A" by blast
  from literal_record_shape[OF lit] obtain ls where row: "record_typ R ls" "typ_indep (avar_b 0) R" by blast
  from literal_definitions_at_fresh[OF lit freed(2)] have source:
    "ty_defs md g (objctx_lit w R) e (open_rec_defs 0 w ds) (open_rec_typ 0 w R)" .
  have bind: "binds w y ?e" by (simp add: binds_def)
  have q: "tyq_typ ?e (open_rec_typ 0 w R) (open_rec_typ 0 y R)"
    by (rule tyq_open_indep[OF row(2) tyq_var_binds[OF bind]])
  have w_raw: "ctx_binds w ?Ty g'" unfolding ctx by (rule ctx_binds.intros(1))
  have w_type: "ty_var md g' objctx_empty ?e (id w) (rename_typ id (open_rec_typ 0 w R))"
    using ty_rec_elim[OF ty_var_sub[OF ty_var_var[OF w_raw] subtyp_and11] row(2)] by simp
  have w_vis: "ctx_vis g' (id w)" using ctx_binds_visible[OF w_raw weak'] by simp
  from term_renaming_bind[OF term_renaming_extensions[OF G E] w_type w_vis, where k=v_self]
  have map: "term_renaming md id (ctx_obj g (objctx_lit w R)) e g' ?e" by (simp add: id_def)
  have fields: "u |\<in>| dom_env ?e" if "tfree_defs u (open_rec_defs 0 w ds)" for u
  proof -
    from tfree_open_cases_aux[THEN conjunct2, THEN conjunct2, THEN conjunct2, rule_format, OF that] show ?thesis
    proof
      assume "tfree_defs u ds"
      then have "tfree_trm u (trm_lit (lit_obj R ds) b)" by (intro tfree_trm_lit_l tfree_lit_obj)
      with free have "ctx_k g u v_ref" unfolding all_tfree_k_def by blast
      then have "u |\<in>| dom_env e" unfolding ctx_k_def using ctx_after_kdom ref_dom by blast
      then show ?thesis by (simp add: dom_env_def)
    next
      assume "u = w"
      then show ?thesis using binds_in_dom_env[OF bind] by simp
    qed
  qed
  from allocation_definitions_relay[OF mode ok' weak' corr' map
      deref_new_ref_env[OF hp e_fresh(1) freed(3) e_fresh(3)]
      tyq_typ_symmetric[OF q] source q record_typ_open[OF row(1)] fields]
  have defs: "ty_defs md g' (objctx_heap y R) ?e ds' (open_rec_typ 0 y R)"
    and witness: "\<forall>a u S. defs_has (open_rec_defs 0 w ds) (def_fld a (avar_f u)) \<and>
      record_lookup (label_fld a) (open_rec_typ 0 y R) = Some (dec_fld a S S) \<longrightarrow>
      ty_var md g' objctx_empty ?e u S"
    unfolding ds by blast+
  show "runtime_typing md g'
    (config_mk (open_rec_trm 0 w b) fs ((y,item_obj ds')#h) ?e (fv_config ?old)) T"
    by (rule runtime_typing_allocated_body[OF mode typed fresh ctx ds defs])
  fix a u S
  assume "defs_has (open_rec_defs 0 w ds) (def_fld a (avar_f u))"
    "record_lookup (label_fld a) (open_rec_typ 0 y R) = Some (dec_fld a S S)"
  with witness show "ty_var md g' objctx_empty ?e u S" by blast
qed


lemma allocation_backward_reach:
  assumes typed: "runtime_typing md g (config_mk (trm_lit (lit_obj R ds) b) fs h e lv) T"
    and fresh: "fresh_in_config [y,w] (config_mk (trm_lit (lit_obj R ds) b) fs h e lv)"
    and d: "ds' = deref_defs ((w,y)#e) (open_rec_defs 0 w ds)"
    and root: "\<And>u z. binds u z e \<Longrightarrow>
      ty_trm md g' objctx_empty ((w,y)#e) (trm_var (avar_f u)) (mut_marker typ_bot) \<Longrightarrow>
      ty_trm md g objctx_empty e (trm_var (avar_f u)) (mut_marker typ_bot)"
    and field: "\<And>x a d0. binds x (item_obj d0) h \<Longrightarrow>
      ty_trm md g' objctx_empty ((w,y)#e) (trm_var (avar_f x))
        (typ_rcd (dec_fld a typ_bot (mut_marker typ_bot))) \<Longrightarrow>
      ty_trm md g objctx_empty e (trm_var (avar_f x))
        (typ_rcd (dec_fld a typ_bot (mut_marker typ_bot)))"
    and new_field: "\<And>a u z. defs_has ds (def_fld a (avar_f u)) \<Longrightarrow> binds u z e \<Longrightarrow>
      ty_trm md g' objctx_empty ((w,y)#e) (trm_var (avar_f y))
        (typ_rcd (dec_fld a typ_bot (mut_marker typ_bot))) \<Longrightarrow>
      ty_trm md g objctx_empty e (trm_var (avar_f u)) (mut_marker typ_bot)"
    and reach: "mut_reach md g' (config_mk (open_rec_trm 0 w b) fs ((y,item_obj ds')#h) ((w,y)#e) lv') x"
  shows "x = y \<or> mut_reach md g (config_mk (trm_lit (lit_obj R ds) b) fs h e lv) x"
proof (rule mut_reach_fold[OF reach])
  let ?old = "config_mk (trm_lit (lit_obj R ds) b) fs h e lv"
  have inert: "inert md g" using typed by (auto elim: runtime_typing.cases)
  fix u z
  assume free: "tfree_trm u (open_rec_trm 0 w b) \<or> tfree_stack u fs"
    and en: "binds u z ((w,y)#e)"
    and mut: "ty_trm md g' objctx_empty ((w,y)#e) (trm_var (avar_f u)) (mut_marker typ_bot)"
  show "z = y \<or> mut_reach md g ?old z"
  proof (cases "u = w")
    case True
    with en show ?thesis by (simp add: binds_def)
  next
    case False
    with en have old: "binds u z e" by (simp add: binds_def)
    from free False have "tfree_trm u (trm_lit (lit_obj R ds) b) \<or> tfree_stack u fs"
      by (auto dest: tfree_open_cases intro: tfree_trm_lit_r)
    from mut_reach.intros(2)[OF inert this old root[OF old mut]] show ?thesis by simp
  qed
next
  let ?old = "config_mk (trm_lit (lit_obj R ds) b) fs h e lv"
  have inert: "inert md g" using typed by (auto elim: runtime_typing.cases)
  fix q d0 a z
  assume q: "q = y \<or> mut_reach md g ?old q"
    and hb: "binds q (item_obj d0) ((y,item_obj ds')#h)"
    and sel: "defs_has d0 (def_fld a (avar_f z))"
    and view: "ty_trm md g' objctx_empty ((w,y)#e) (trm_var (avar_f q))
      (typ_rcd (dec_fld a typ_bot (mut_marker typ_bot)))"
  show "z = y \<or> mut_reach md g ?old z"
  proof (cases "q = y")
    case True
    from hb True have eq: "d0 = ds'" by (simp add: binds_def)
    from allocation_field_origin[OF typed fresh sel[unfolded eq d]] show ?thesis
    proof
      assume "z = y"
      then show ?thesis by simp
    next
      assume "\<exists>u. defs_has ds (def_fld a (avar_f u)) \<and> binds u z e"
      then obtain u where init: "defs_has ds (def_fld a (avar_f u))" and en: "binds u z e" by blast
      from tfree_selected_field[OF init] have "tfree_trm u (trm_lit (lit_obj R ds) b) \<or> tfree_stack u fs"
        by (auto intro: tfree_trm_lit_l tfree_lit_obj)
      from mut_reach.intros(2)[OF inert this en new_field[OF init en view[unfolded True]]]
      show ?thesis by simp
    qed
  next
    case False
    from hb False have old: "binds q (item_obj d0) h" by (simp add: binds_def)
    from q False have "mut_reach md g ?old q" by simp
    from mut_reach.intros(1)[OF inert this old sel field[OF old view]]
    show ?thesis by simp
  qed
qed

lemma allocation_initializers_typed_mutable:
  assumes mode: "mode_has_mutability' md"
    and typed: "runtime_typing md g (config_mk (trm_lit (lit_obj R ds) b) fs h e lv) T"
    and fresh: "fresh_in_config [y,w] (config_mk (trm_lit (lit_obj R ds) b) fs h e lv)"
    and ctx: "g' = ctx_push (ctx_push g y v_loc (typ_and (typ_bnd R) (mut_marker typ_bot)))
      w v_ref (typ_and (typ_bnd R) (mut_marker typ_bot))"
    and d: "ds' = deref_defs ((w,y)#e) (open_rec_defs 0 w ds)"
    and init: "defs_has ds (def_fld a (avar_f u))"
    and view: "ty_trm md g' objctx_empty ((w,y)#e) (trm_var (avar_f y))
      (typ_rcd (dec_fld a typ_bot (mut_marker typ_bot)))"
  shows "ty_trm md g' objctx_empty ((w,y)#e) (trm_var (avar_f u)) (mut_marker typ_bot)"
proof -
  let ?e = "(w,y)#e"
  let ?h = "(y,item_obj ds')#h"
  let ?T = "typ_and (typ_bnd R) (mut_marker typ_bot)"
  from runtime_allocation_typing(1)[OF mode typed fresh ctx d] have heap: "heap_correspond md g' ?e ?h"
    and inert: "inert md g'" by (auto elim: runtime_typing.cases)
  from fresh have wy: "w \<noteq> y" by (auto simp: fresh_in_config_def)
  have loc: "ctx_binds y ?T g'" unfolding ctx
    by (rule ctx_binds.intros(2)[OF wy[symmetric] ctx_binds.intros(1)])
  from inert_field_bounds[OF mode heap inert loc variable_term_ty_var[OF view]] obtain A B
    where entry: "record_lookup (label_fld a) (open_rec_typ 0 y R) = Some (dec_fld a A B)"
    and mut: "subtyp md g' objctx_empty ?e B (mut_marker typ_bot)" by blast
  from inert_mutability_binds[OF mode inert loc] obtain ls where "record_typ R ls" by auto
  from record_lookup_record_dec[OF record_typ_open[OF this] entry]
  have same: "A = B" by (cases rule: record_dec.cases) auto
  from init have i: "defs_has (open_rec_defs 0 w ds) (def_fld a (avar_f u))"
    by (simp add: defs_has_def get_def_open)
  from runtime_allocation_typing(2)[OF mode typed fresh ctx d i entry[unfolded same]]
  have "ty_var md g' objctx_empty ?e u B" .
  then have var: "ty_var md g' objctx_empty ?e u (mut_marker typ_bot)"
    by (rule ty_var_sub[OF _ mut])
  from typed have kinds: "all_tfree_k tfree_trm g (trm_lit (lit_obj R ds) b) v_ref"
    by (auto elim: runtime_typing.cases)
  from tfree_selected_field[OF init] have "tfree_trm u (trm_lit (lit_obj R ds) b)"
    by (auto intro: tfree_trm_lit_l tfree_lit_obj)
  with kinds obtain V where old: "ctx_binds u V g" using ctx_binds_after_lookup
    unfolding all_tfree_k_def ctx_k_def by blast
  from typed have old_domain: "ctx_dom g |\<subseteq>| fv_config (config_mk (trm_lit (lit_obj R ds) b) fs h e lv)"
    by (cases rule: runtime_typing.cases) auto
  from fresh old_domain have fn: "y |\<notin>| ctx_dom g" "w |\<notin>| ctx_dom (ctx_push g y v_loc ?T)"
    by (auto simp: fresh_in_config_def dest: fsubsetD)
  from ctx_extends_binds[OF ctx_extends_trans[OF ctx_extends_fresh[OF fn(1)] ctx_extends_fresh[OF fn(2)]] old]
  have binding: "ctx_binds u V g'" unfolding ctx .
  from heap have "ctx_weakens g'" by (simp add: heap_correspond_def)
  from var ctx_binds_visible[OF binding this] show ?thesis by (auto intro: ty_trm_var)
qed

text \<open>The base observation can use any valuation that respects the subtype rules.
Higher observations use it to compare the bounds of selected type members.\<close>

primrec observes_valuation ::
  "mode \<Rightarrow> ctx \<Rightarrow> renv \<Rightarrow> (typ \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> var \<Rightarrow> bool \<Rightarrow> typ \<Rightarrow> bool" where
  "observes_valuation md g e L 0 =
    type_observation (model_atom md g e (Some (\<lambda>x k T. L T)))
      (model_nocap md g e (Some (\<lambda>x k T. L T))) (model_projection g e)"
| "observes_valuation md g e L (Suc n) =
    type_observation (model_atom md g e (Some (observes_valuation md g e L n)))
      (model_nocap md g e (Some (observes_valuation md g e L n))) (model_projection g e)"

definition valuation_test where
  "valuation_test md g e L n = (case n of 0 \<Rightarrow> Some (\<lambda>x k T. L T)
    | Suc j \<Rightarrow> Some (observes_valuation md g e L j))"

lemma observes_valuation_unfold:
  "observes_valuation md g e L n = type_observation (model_atom md g e (valuation_test md g e L n))
    (model_nocap md g e (valuation_test md g e L n)) (model_projection g e)"
  by (cases n) (simp_all add: valuation_test_def)

lemma observes_valuation_lattice:
  "observes_valuation md g e R n x k typ_top"
  "\<not> observes_valuation md g e R n x k typ_bot"
  "\<not> observes_valuation md g e R n x k (typ_fun S T)"
  "observes_valuation md g e R n x k (typ_and S T) \<longleftrightarrow>
    observes_valuation md g e R n x k S \<and> observes_valuation md g e R n x k T"
  "observes_valuation md g e R n x k (typ_or S T) \<longleftrightarrow>
    observes_valuation md g e R n x k S \<or> observes_valuation md g e R n x k T"
  "observes_valuation md g e R n x k (typ_bnd T) \<longleftrightarrow> k \<or>
    observes_valuation md g e R n x False (open_rec_typ 0 x T) \<and>
    observes_valuation md g e R n x True (open_rec_typ 0 x T)"
  "observes_valuation md g e R n x k (typ_sel a l b) \<longleftrightarrow>
    (\<exists>T. model_projection g e a l b = Some T \<and> observes_valuation md g e R n x k T)"
  by (simp_all add: observes_valuation_unfold observation_constructors observation_bnd)

lemma observes_valuation_tyq:
  assumes heap: "heap_correspond md g e h" and equal: "\<And>A B. tyq_typ e A B \<Longrightarrow> R A = R B" and equiv: "tyq_typ e S T"
  shows "\<forall>x k. observes_valuation md g e R n x k S = observes_valuation md g e R n x k T"
  using equiv
proof (induction n arbitrary: S T)
  case (0 S T)
  show ?case
    unfolding observes_valuation_unfold[of md g e R 0]
  proof (rule type_observation_tyq[OF "0.prems"])
    fix D E x k
    assume "tyq_typ e (typ_rcd D) (typ_rcd E)"
    then show "model_atom md g e (valuation_test md g e R 0) x k D = model_atom md g e (valuation_test md g e R 0) x k E"
    proof (rule model_atom_tyq)
      fix F A B
      assume eq: "valuation_test md g e R 0 = Some F" and q: "tyq_typ e A B"
      from eq have "F = (\<lambda>x k. R)" by (simp add: valuation_test_def)
      then show "\<forall>x k. F x k A = F x k B"
        using equal[OF q] by simp
    qed
  qed (rule projection_alias[OF heap])
next
  case (Suc n S T)
  show ?case
    unfolding observes_valuation_unfold[of md g e R "Suc n"]
  proof (rule type_observation_tyq[OF Suc.prems])
    fix D E x k
    assume "tyq_typ e (typ_rcd D) (typ_rcd E)"
    then show "model_atom md g e (valuation_test md g e R (Suc n)) x k D = model_atom md g e (valuation_test md g e R (Suc n)) x k E"
      by (rule model_atom_tyq) (use Suc.IH in \<open>auto simp: valuation_test_def\<close>)
  qed (rule projection_alias[OF heap])
qed

lemma observes_valuation_bounds:
  assumes bounds: "\<forall>k. observes_valuation md g e R n x k (typ_rcd (dec_typ a S T))"
  obtains U where "model_projection g e (avar_f x) a (avar_f y) = Some U"
    "model_interval (valuation_test md g e R n) S (\<lambda>y. the (model_projection g e (avar_f x) a (avar_f y))) T"
proof (cases a)
  case (typ_label_normal b)
  from bounds have "observes_valuation md g e R n x False (typ_rcd (dec_typ a S T))" by blast
  with typ_label_normal show thesis
    by (auto simp: observes_valuation_unfold[of md g e R n] observation_constructors split: option.splits dec.splits intro: that)
next
  case (typ_label_refcap b)
  from bounds have "observes_valuation md g e R n x True (typ_rcd (dec_typ a S T))" by blast
  with typ_label_refcap show thesis
    by (auto simp: observes_valuation_unfold[of md g e R n] observation_constructors model_cap_interval_def intro: that)
qed

lemma valuation_selector_bounds:
  assumes law: "\<And>a l b U. model_projection g e a l b = Some U \<Longrightarrow> R (typ_sel a l b) = R U"
    and "\<forall>k. observes_valuation md g e R 0 x k (typ_rcd (dec_typ a S T))"
  shows "R (open_rec_typ 0 y S) \<Longrightarrow>
      R (typ_sel (avar_f x) a (avar_f y))"
    "R (typ_sel (avar_f x) a (avar_f y)) \<Longrightarrow>
      R (open_rec_typ 0 y T)"
proof -
  obtain U where proj: "model_projection g e (avar_f x) a (avar_f y) = Some U"
    and interval: "model_interval (valuation_test md g e R 0) S
      (\<lambda>y. the (model_projection g e (avar_f x) a (avar_f y))) T"
    by (rule observes_valuation_bounds[OF assms(2), of y])
  from interval[unfolded valuation_test_def, simplified, rule_format, of y] proj
  have lower: "R (open_rec_typ 0 y S) \<Longrightarrow> R U"
    and upper: "R U \<Longrightarrow> R (open_rec_typ 0 y T)"
    by simp_all
  show "R (open_rec_typ 0 y S) \<Longrightarrow>
      R (typ_sel (avar_f x) a (avar_f y))"
    and "R (typ_sel (avar_f x) a (avar_f y)) \<Longrightarrow>
      R (open_rec_typ 0 y T)"
    using lower upper by (simp_all add: law proj)
qed

lemma observes_valuation_selector_bounds:
  assumes "\<forall>k. observes_valuation md g e R (Suc n) x k (typ_rcd (dec_typ a S T))"
  shows "observes_valuation md g e R n b k (open_rec_typ 0 y S) \<Longrightarrow>
      observes_valuation md g e R n b k (typ_sel (avar_f x) a (avar_f y))"
    "observes_valuation md g e R n b k (typ_sel (avar_f x) a (avar_f y)) \<Longrightarrow>
      observes_valuation md g e R n b k (open_rec_typ 0 y T)"
proof -
  obtain U where proj: "model_projection g e (avar_f x) a (avar_f y) = Some U"
    and interval: "model_interval (valuation_test md g e R (Suc n)) S
      (\<lambda>y. the (model_projection g e (avar_f x) a (avar_f y))) T"
    by (rule observes_valuation_bounds[OF assms, of y])
  from interval[unfolded valuation_test_def, simplified, rule_format, of b k y] proj
  have lower: "observes_valuation md g e R n b k (open_rec_typ 0 y S) \<Longrightarrow> observes_valuation md g e R n b k U"
    and upper: "observes_valuation md g e R n b k U \<Longrightarrow> observes_valuation md g e R n b k (open_rec_typ 0 y T)"
    by simp_all
  show "observes_valuation md g e R n b k (open_rec_typ 0 y S) \<Longrightarrow>
      observes_valuation md g e R n b k (typ_sel (avar_f x) a (avar_f y))"
    and "observes_valuation md g e R n b k (typ_sel (avar_f x) a (avar_f y)) \<Longrightarrow>
      observes_valuation md g e R n b k (open_rec_typ 0 y T)"
    using lower upper by (simp_all add: observes_valuation_lattice proj)
qed

lemma normal_member_valuation:
  assumes mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and original: "ctx_binds x (typ_and (typ_bnd R) (mut_marker C)) g"
    and indep: "typ_indep (avar_b 0) R"
    and lookup: "record_lookup (label_typ (typ_label_normal a)) (open_rec_typ 0 x R) =
       Some (dec_typ (typ_label_normal a) S T)"
    and low: "S = typ_bot \<or> S = T" and laws: "\<not> L typ_bot" "\<And>A B. tyq_typ e A B \<Longrightarrow> L A = L B"
  shows "model_atom md g e (valuation_test md g e L n) x k (dec_typ (typ_label_normal a) S T)"
proof -
  from tyq_record_lookup[OF record_alias_open[OF mode heap original indep],
      of "label_typ (typ_label_normal a)"] lookup
  have "rel_option (\<lambda>D E. tyq_typ e (typ_rcd D) (typ_rcd E))
    (Some (dec_typ (typ_label_normal a) S T)) (model_normal_decl g e x a)"
    by (simp add: model_normal_decl_def Let_def)
  then obtain D where looked: "model_normal_decl g e x a = Some D"
    and q: "tyq_typ e (typ_rcd (dec_typ (typ_label_normal a) S T)) (typ_rcd D)"
    by (cases "model_normal_decl g e x a") auto
  from q obtain B U where shape: "D = dec_typ (typ_label_normal a) B U"
    and high: "\<forall>y. tyq_typ e (open_rec_typ 0 y T) (open_rec_typ 0 y U)"
    by (cases rule: tyq_typ.cases) (auto elim!: typ_nulary.cases typ_andor.cases)
  have equiv: "L (open_rec_typ 0 y T) =
    L (open_rec_typ 0 y U)" for y
    by (rule laws(2)[OF high[rule_format]])
  show ?thesis
  proof (cases n)
    case 0
    from low show ?thesis using 0 looked shape
      by (elim disjE) (simp_all add: valuation_test_def laws(1) equiv)
  next
    case (Suc j)
    have equiv': "observes_valuation md g e L j u b (open_rec_typ 0 y T) =
      observes_valuation md g e L j u b (open_rec_typ 0 y U)" for u b y
      using observes_valuation_tyq[where R=L and n=j, OF heap laws(2) high[rule_format, of y]] by blast
    from low show ?thesis using Suc looked shape
      by (elim disjE) (simp_all add: valuation_test_def equiv' observes_valuation_lattice)
  qed
qed

lemma valuation_bound_variable:
  assumes mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and inert: "inert md g" and laws: "\<not> L typ_bot" "\<And>A B. tyq_typ e A B \<Longrightarrow> L A = L B" and binding: "ctx_binds x T g"
  shows "observes_valuation md g e L n x k T"
proof -
  obtain R C ls where T: "T = typ_and (typ_bnd R) (mut_marker C)"
    and row: "record_typ R ls" and indep: "typ_indep (avar_b 0) R"
    by (rule inert_mutability_binds[OF mode inert binding])
  from T binding have bind: "ctx_binds x (typ_and (typ_bnd R) (mut_marker C)) g" by simp
  have opened: "observes_valuation md g e L n x q (open_rec_typ 0 x R)" for q
    unfolding observes_valuation_unfold[of md g e L n]
  proof (rule record_observation_intro[OF record_typ_open[OF row]])
    fix a D
    assume entry: "record_lookup a (open_rec_typ 0 x R) = Some D"
    from record_typ_open[OF row] entry have dec: "record_dec D" by (rule record_lookup_record_dec)
    from record_lookup_dec_label[OF entry] have label: "a = dec_label D" by simp
    show "model_atom md g e (valuation_test md g e L n) x q D"
      using dec entry[unfolded label]
      apply (cases rule: record_dec.cases)
      apply (auto simp: ctx_binds_lookup_type[OF bind] intro: subtyp_refl method_contract_refl)
      subgoal premises p for a t
        using normal_member_valuation[where L=L, OF mode heap bind indep p(1) disjI2[OF refl] laws, where n=n and k=q] p(3) by simp
      subgoal premises p for a t
        using normal_member_valuation[where L=L, OF mode heap bind indep p(1) disjI1[OF refl] laws, where n=n and k=q] p(3) by simp
      done
  qed
  have cap: "observes_valuation md g e L n x k (mut_marker C)"
    by (cases n) (simp_all add: observes_valuation_unfold[of md g e L] observation_constructors ctx_binds_lookup_type[OF bind]
        model_cap_interval_def valuation_test_def observes_valuation_lattice laws(1) subtyp_refl subtyp_bot)
  from opened cap show ?thesis by (simp add: T observes_valuation_lattice)
qed

lemma observes_valuation_typ_weaken:
  assumes source: "observes_valuation md g e R n x k (typ_rcd (dec_typ l S T))"
    and raw: "\<forall>y. subtyp md g objctx_empty e (open_rec_typ 0 y S') (open_rec_typ 0 y S)"
      "\<forall>y. subtyp md g objctx_empty e (open_rec_typ 0 y T) (open_rec_typ 0 y T')"
    and sem: "\<forall>y. R (open_rec_typ 0 y S') \<longrightarrow>
      R (open_rec_typ 0 y S)"
      "\<forall>y. R (open_rec_typ 0 y T) \<longrightarrow>
      R (open_rec_typ 0 y T')"
    and observed: "\<forall>j x k y. observes_valuation md g e R j x k (open_rec_typ 0 y S') \<longrightarrow>
      observes_valuation md g e R j x k (open_rec_typ 0 y S)"
      "\<forall>j x k y. observes_valuation md g e R j x k (open_rec_typ 0 y T) \<longrightarrow>
      observes_valuation md g e R j x k (open_rec_typ 0 y T')"
  shows "observes_valuation md g e R n x k (typ_rcd (dec_typ l S' T'))"
  using source sem observed
  unfolding observes_valuation_unfold[of md g e R n] observation_constructors
  by (intro model_atom_typ_weaken[OF _ raw]) (cases n; auto simp: valuation_test_def)+

lemma observes_valuation_typ_merge:
  assumes lattice:
    "\<And>S T. R (typ_and S T) \<longleftrightarrow> R S \<and> R T"
    "\<And>S T. R (typ_or S T) \<longleftrightarrow> R S \<or> R T"
    and "observes_valuation md g e R n x k (typ_rcd (dec_typ l A B))"
    "observes_valuation md g e R n x k (typ_rcd (dec_typ l C D))"
  shows "observes_valuation md g e R n x k (typ_rcd (dec_typ l (typ_or A C) (typ_and B D)))"
  using assms unfolding observes_valuation_unfold[of md g e R n] observation_constructors
  by (intro model_atom_typ_merge) (cases n; auto simp: valuation_test_def lattice observes_valuation_lattice)+

lemma observes_valuation_subtyp_structure:
  "observes_valuation md g e R n x k (typ_rcd (dec_fld a S T)) \<Longrightarrow>
    subtyp md g objctx_empty e S' S \<Longrightarrow> subtyp md g objctx_empty e T T' \<Longrightarrow>
    observes_valuation md g e R n x k (typ_rcd (dec_fld a S' T'))"
  "observes_valuation md g e R n x k (typ_rcd (dec_met a C S T)) \<Longrightarrow>
    subtyp md g objctx_empty e (typ_rcd (dec_met a C S T)) (typ_rcd (dec_met a C' S' T')) \<Longrightarrow>
    method_contract md g e C S T C' S' T' \<Longrightarrow>
    observes_valuation md g e R n x k (typ_rcd (dec_met a C' S' T'))"
  "observes_valuation md g e R n x k typ_nocap \<Longrightarrow> observes_valuation md g e R n x k (typ_bnd T)"
  "observes_valuation md g e R n x k typ_nocap \<Longrightarrow>
    observes_valuation md g e R n x k (typ_rcd (dec_typ (typ_label_normal a) S T))"
  "observes_valuation md g e R n x k typ_nocap \<Longrightarrow>
    observes_valuation md g e R n x k (typ_rcd (dec_fld a S T))"
  "observes_valuation md g e R n x k typ_nocap \<Longrightarrow>
    observes_valuation md g e R n x k (typ_rcd (dec_met a C S T))"
  "mode_top_nm' md = mode_top_nm_subtype \<Longrightarrow>
    observes_valuation md g e R n x k typ_nocap \<or>
      observes_valuation md g e R n x k (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) S T))"
  "mode_top_nm' md = mode_top_nm_complement \<Longrightarrow>
    observes_valuation md g e R n x k typ_nocap \<or> observes_valuation md g e R n x k (mut_marker typ_bot)"
  "mode_top_nm' md = mode_top_nm_complement \<Longrightarrow> observes_valuation md g e R n x k typ_nocap \<Longrightarrow>
    \<not> observes_valuation md g e R n x k (mut_marker typ_bot)"
  by (auto simp: observes_valuation_unfold[of md g e R n] observation_constructors observation_bnd model_nocap_def
      model_cap_interval_def intro: subtyp_trans subtyp_top subtyp_bot method_contract_trans)

lemma observes_valuation_top_marker:
  assumes "R typ_top" "\<not> R typ_bot"
  shows "observes_valuation md g e R n x k (mut_marker typ_top)"
  unfolding observes_valuation_unfold[of md g e R n] observation_constructors
  using assms
  by (cases n) (auto simp: valuation_test_def model_cap_interval_def observes_valuation_lattice
      intro: subtyp_bot subtyp_top)


lemma valuation_typing_sound:
  assumes mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h" and inert: "inert md g"
    and simple: "\<And>F. V F typ_top" "\<And>F. \<not> V F typ_bot"
      "\<And>F A B. V F (typ_and A B) \<longleftrightarrow> V F A \<and> V F B"
      "\<And>F A B. V F (typ_or A B) \<longleftrightarrow> V F A \<or> V F B"
      "\<And>F A. V F (typ_bnd A)" "\<And>F a A B. V F (typ_rcd (dec_fld a A B))"
      "\<And>F a C Z U. V F (typ_rcd (dec_met a C Z U))"
      "\<And>F a A B. V F (typ_rcd (dec_typ (typ_label_normal a) A B))"
    and cap: "\<And>F l A B C D. (\<forall>F' x. valid F' \<longrightarrow> V F' (open_rec_typ 0 x B) \<longrightarrow> V F' (open_rec_typ 0 x D)) \<Longrightarrow>
      V F (typ_rcd (dec_typ l A B)) \<Longrightarrow> V F (typ_rcd (dec_typ l C D))"
      "\<And>F l A B C D. valid F \<Longrightarrow> V F (typ_rcd (dec_typ l A B)) \<Longrightarrow> V F (typ_rcd (dec_typ l C D)) \<Longrightarrow>
      V F (typ_rcd (dec_typ l (typ_or A C) (typ_and B D)))"
    and modes: "\<And>F S U. valid F \<Longrightarrow> mode_top_nm' md = mode_top_nm_subtype \<Longrightarrow> V F typ_nocap \<or>
       V F (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) S U))"
      "\<And>F. valid F \<Longrightarrow> mode_top_nm' md = mode_top_nm_complement \<Longrightarrow> V F typ_nocap \<or> V F (mut_marker typ_bot)"
      "\<And>F. valid F \<Longrightarrow> mode_top_nm' md = mode_top_nm_complement \<Longrightarrow>
       V F typ_nocap \<Longrightarrow> \<not> V F (mut_marker typ_bot)"
      "\<And>F. valid F \<Longrightarrow> mode_mut_top' md = mode_mut_top_subtype \<Longrightarrow> V F (mut_marker typ_top)"
    and project: "\<And>F a l b U. model_projection g e a l b = Some U \<Longrightarrow> V F (typ_sel a l b) = V F U"
    and q: "\<And>F A B. tyq_typ e A B \<Longrightarrow> V F A = V F B"
  shows "(ty_var m f fo s v T \<longrightarrow> m = md \<longrightarrow> f = g \<longrightarrow> s = e \<longrightarrow>
     (\<forall>F. valid F \<longrightarrow> (\<forall>n k. observes_valuation md g e (V F) n v k T))) \<and>
   (subtyp m' f' fo' s' A B \<longrightarrow> m' = md \<longrightarrow> f' = g \<longrightarrow> s' = e \<longrightarrow>
     (\<forall>F. valid F \<longrightarrow> (\<forall>n x k. observes_valuation md g e (V F) n x k A \<longrightarrow> observes_valuation md g e (V F) n x k B)) \<and>
      (\<forall>F. valid F \<longrightarrow> V F A \<longrightarrow> V F B)) \<and>
   (ty_incap m'' f'' fo'' s'' S U \<longrightarrow> True)"
proof -
  from mode have no_fun: "\<not> mode_has_fun' md"
    by (cases md) (simp_all add: mode_has_mutability'_def mode_has_fun'_def)
  show ?thesis
    apply (rule ty_var_subtyp_ty_incap.induct)
    apply (auto simp: observes_valuation_lattice(1-6) no_fun simple
        intro: valuation_bound_variable[where L="V F" for F, OF mode heap inert simple(2) q]
          observes_valuation_subtyp_structure observes_valuation_top_marker[where R="V F" for F, OF simple(1,2)]
          observes_valuation_typ_weaken observes_valuation_typ_merge[where R="V F" for F, OF simple(3,4)]
          modes subtyp_fld subtyp_typ subtyp_typ_and subtyp_mut_top
          subtyp_nocap_bnd subtyp_nocap_typ subtyp_nocap_fld subtyp_nocap_met)
    subgoal by (metis bool.exhaust)
    subgoal premises p by (rule cap(1)[OF _ p(4)]) (use p in blast)
    subgoal by (meson observes_valuation_selector_bounds(1))
    subgoal by (meson valuation_selector_bounds(1)[where R="V F" for F, OF project])
    subgoal by (meson observes_valuation_selector_bounds(2))
    subgoal by (meson valuation_selector_bounds(2)[where R="V F" for F, OF project])
    subgoal premises p for Z2 Z1 L C2 C1 R1 R2 m F n x k
      apply (rule observes_valuation_subtyp_structure(2)[OF p(7)])
       apply (rule subtyp_met[unfolded One_nat_def, where vL=L]; use p in auto)
      by (rule method_contract_intro[unfolded One_nat_def, where L=L]) (use p in auto)
    subgoal premises p for Z2 Z1 L C2 C1 R1 R2 m F n x k
      apply (rule observes_valuation_subtyp_structure(2)[OF p(7)])
       apply (rule subtyp_met[unfolded One_nat_def, where vL=L]; use p in auto)
      by (rule method_contract_intro[unfolded One_nat_def, where L=L]) (use p in auto)
    subgoal premises p for Z2 Z1 L C2 C1 R1 R2 m F n x k
      apply (rule observes_valuation_subtyp_structure(2)[OF p(7)])
       apply (rule subtyp_met[unfolded One_nat_def, where vL=L]; use p in auto)
      by (rule method_contract_intro[unfolded One_nat_def, where L=L]) (use p in auto)
    subgoal by (meson observes_valuation_tyq[where R="V F" for F, OF heap q])
    subgoal by (meson q)
    subgoal by (meson cap(2))
    subgoal by (simp add: observes_valuation_unfold observation_constructors model_nocap_def)
    subgoal by (simp add: observes_valuation_unfold observation_constructors model_nocap_def)
    subgoal by (meson observes_valuation_subtyp_structure(7))
    subgoal by (meson modes(1))
    subgoal by (meson observes_valuation_subtyp_structure(8))
    subgoal by (meson modes(2))
    subgoal by (meson observes_valuation_subtyp_structure(9))
    subgoal by (meson modes(3))
    done
qed


definition excludes_names where
  "excludes_names N T \<longleftrightarrow> (\<forall>p. p |\<in>| N \<longrightarrow> p |\<notin>| fv_typ T)"

lemma open_avar_names:
  "fv_avar (open_rec_avar i x a) |\<subseteq>| finsert x (fv_avar a)"
  by (cases a) auto

lemma open_type_names_aux:
  "(\<forall>i x. fv_typ (open_rec_typ i x T) |\<subseteq>| finsert x (fv_typ T)) \<and>
   (\<forall>i x. fv_dec (open_rec_dec i x D) |\<subseteq>| finsert x (fv_dec D))"
  apply (rule typ_dec.induct)
  apply (auto simp: fsubset_iff dest!: open_avar_names[THEN fsubsetD])
  by blast+

lemma open_type_excludes_names:
  "excludes_names N T \<Longrightarrow> x |\<notin>| N \<Longrightarrow> excludes_names N (open_rec_typ i x T)"
  using open_type_names_aux[THEN conjunct1, rule_format, of i x T]
  unfolding excludes_names_def by blast

lemma record_lookup_names:
  "record_lookup a T = Some D \<Longrightarrow> fv_dec D |\<subseteq>| fv_typ T"
  by (induction T) (auto split: if_splits option.splits)

lemma cofinite_upper_subtyp:
  assumes sub: "\<And>x. x |\<notin>| N \<Longrightarrow> subtyp md g objctx_empty e (open_rec_typ 0 x A) (open_rec_typ 0 x B)"
  shows "subtyp md g objctx_empty e (open_rec_typ 0 p A) (open_rec_typ 0 p B)"
proof -
  obtain x where x: "x |\<notin>| N |\<union>| typing_names g e |\<union>| fv_typ A |\<union>| fv_typ B"
    by (rule choose_fresh_var)
  let ?f = "id(x := p)"
  from x have facts: "x |\<notin>| ctx_dom g" "x |\<notin>| ctx_collect_values fv_typ g"
    "x |\<notin>| dom_env e" "x |\<notin>| fv_values (\<lambda>x. {|x|}) e"
    by (simp_all add: typing_names_def)
  have r: "type_renaming md ?f g e g e"
    by (rule term_renaming_type[OF term_renaming_replace_free[OF facts]])
  have a: "rename_typ ?f A = A"
  proof -
    have "rename_typ ?f A = rename_typ id A"
      by (rule rename_type_cong(1)) (use x in auto)
    then show ?thesis by simp
  qed
  have b: "rename_typ ?f B = B"
  proof -
    have "rename_typ ?f B = rename_typ id B"
      by (rule rename_type_cong(1)) (use x in auto)
    then show ?thesis by simp
  qed
  have "x |\<notin>| N" using x by simp
  from subtyp_rename[OF sub[OF this] r] show ?thesis by (simp add: a b)
qed

text \<open>A prime filter of the old context tests whether an old type entails a mutable
capability. The interpretation extends these tests to types containing new names.
A capability test uses an upper bound from the old context as its witness.\<close>

type_synonym projection_values = "(avar \<times> typ_label \<times> avar \<times> typ set) set"

function allocation_value ::
  "mode \<Rightarrow> ctx \<Rightarrow> renv \<Rightarrow> var fset \<Rightarrow> projection_values \<Rightarrow> typ \<Rightarrow> typ set \<Rightarrow> bool" where
  "allocation_value md g e N X typ_top F = True"
| "allocation_value md g e N X typ_bot F = False"
| "allocation_value md g e N X typ_nocap F = (typ_nocap \<in> F)"
| "allocation_value md g e N X (typ_and A B) F =
    (allocation_value md g e N X A F \<and> allocation_value md g e N X B F)"
| "allocation_value md g e N X (typ_or A B) F =
    (allocation_value md g e N X A F \<or> allocation_value md g e N X B F)"
| "allocation_value md g e N X (typ_sel a l b) F = ((a,l,b,F) \<in> X)"
| "allocation_value md g e N X (typ_bnd T) F = True"
| "allocation_value md g e N X (typ_fun A B) F = True"
| "allocation_value md g e N X (typ_rcd (dec_fld a A B)) F = True"
| "allocation_value md g e N X (typ_rcd (dec_met m C Z U)) F = True"
| "allocation_value md g e N X (typ_rcd (dec_typ (typ_label_normal a) S T)) F = True"
| "allocation_value md g e N X (typ_rcd (dec_typ (typ_label_refcap a) S T)) F =
    (\<exists>U. excludes_names N U \<and> mut_marker U \<in> F \<and>
      (\<forall>p F'. p |\<notin>| N \<longrightarrow> prime_subtype_filter md g e F' \<longrightarrow>
        open_rec_typ 0 p U \<in> F' \<longrightarrow> allocation_value md g e N X (open_rec_typ 0 p T) F'))"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(md,g,e,N,X,T,F). size T)") auto

lemma allocation_value_mono:
  "X \<subseteq> Y \<Longrightarrow> allocation_value md g e N X T F \<Longrightarrow> allocation_value md g e N Y T F"
  by (induction md g e N X T F rule: allocation_value.induct)
     (auto)

definition allocation_projection_op where
  "allocation_projection_op md g e N g' e' X =
    {(a,l,b,F). case model_projection g' e' a l b of None \<Rightarrow> True
       | Some U \<Rightarrow> allocation_value md g e N X U F}"

lemma allocation_projection_op_mono:
  "mono (allocation_projection_op md g e N g' e')"
  unfolding mono_def allocation_projection_op_def
  by (auto split: option.splits intro: allocation_value_mono)

text \<open>The greatest fixed point interprets recursive projections. Every assignment
that already respects its projection bounds is contained in this fixed point.\<close>

definition allocation_projection_values where
  "allocation_projection_values md g e N g' e' = gfp (allocation_projection_op md g e N g' e')"

lemma allocation_projection_values_unfold:
  "allocation_projection_values md g e N g' e' =
   allocation_projection_op md g e N g' e' (allocation_projection_values md g e N g' e')"
  unfolding allocation_projection_values_def by (rule gfp_unfold[OF allocation_projection_op_mono])

abbreviation allocation_interpretation where
  "allocation_interpretation md g e N g' e' T F \<equiv>
    allocation_value md g e N (allocation_projection_values md g e N g' e') T F"

lemma allocation_interpretation_selector:
  "allocation_interpretation md g e N g' e' (typ_sel a l b) F =
    (case model_projection g' e' a l b of None \<Rightarrow> True
        | Some U \<Rightarrow> allocation_interpretation md g e N g' e' U F)"
proof -
  let ?X = "allocation_projection_values md g e N g' e'"
  have "(a,l,b,F) \<in> ?X \<longleftrightarrow>
    (a,l,b,F) \<in> allocation_projection_op md g e N g' e' ?X"
    by (rule arg_cong[OF allocation_projection_values_unfold])
  then show ?thesis by (simp add: allocation_projection_op_def)
qed

lemma allocation_selector_alias:
  assumes "heap_correspond md g' e' h'" "tyq_var e' x y"
  shows "((avar_f x,typ_label_normal a,b,F) \<in> allocation_projection_values md g e N g' e') =
     ((avar_f y,typ_label_normal a,b,F) \<in> allocation_projection_values md g e N g' e')"
proof -
  have "allocation_interpretation md g e N g' e' (typ_sel (avar_f x) (typ_label_normal a) b) F =
    allocation_interpretation md g e N g' e' (typ_sel (avar_f y) (typ_label_normal a) b) F"
    by (simp only: allocation_interpretation_selector projection_alias[OF assms])
  then show ?thesis by simp
qed

lemma allocation_interpretation_tyq:
  assumes heap: "heap_correspond md g' e' h'" and eq: "tyq_typ e' S T"
  shows "allocation_interpretation md g e N g' e' S F = allocation_interpretation md g e N g' e' T F"
  using eq heap
  apply (induction arbitrary: F rule: tyq_typ.induct)
  apply (auto elim!: typ_nulary.cases typ_andor.cases
      simp: allocation_selector_alias)
  subgoal for ve A B C D l by (cases l) auto
  subgoal for ve A B C D l by (cases l) auto
  done

lemma allocation_interpretation_bot_marker:
  assumes F: "prime_subtype_filter md g e F"
  shows "allocation_value md g e N X (mut_marker typ_bot) F \<longleftrightarrow> mut_marker typ_bot \<in> F"
proof
  assume "allocation_value md g e N X (mut_marker typ_bot) F"
  then obtain U where mu: "mut_marker U \<in> F" and
    bot: "\<And>p F'. p |\<notin>| N \<Longrightarrow> prime_subtype_filter md g e F' \<Longrightarrow> open_rec_typ 0 p U \<notin> F'"
    by auto
  have lower: "subtyp md g objctx_empty e (open_rec_typ 0 p U) typ_bot" if "p |\<notin>| N" for p
    by (rule ccontr) (meson bot[OF that] prime_subtype_filter_exists)
  have "subtyp md g objctx_empty e (mut_marker U) (mut_marker typ_bot)"
  proof (rule subtyp_mut_marker)
    fix p
    show "subtyp md g objctx_empty e (open_rec_typ 0 p U) (open_rec_typ 0 p typ_bot)"
      by (rule cofinite_upper_subtyp[where N=N]) (use lower in simp)
  qed
  from prime_subtype_filter_rules(5)[OF F this mu] show "mut_marker typ_bot \<in> F" .
next
  assume "mut_marker typ_bot \<in> F"
  then show "allocation_value md g e N X (mut_marker typ_bot) F"
    by (auto intro!: exI[of _ typ_bot] simp: excludes_names_def prime_subtype_filter_rules)
qed


lemma allocation_interpretation_widen:
  assumes hi: "\<forall>F' p. prime_subtype_filter md g e F' \<longrightarrow>
    allocation_value md g e N X (open_rec_typ 0 p B) F' \<longrightarrow>
    allocation_value md g e N X (open_rec_typ 0 p D) F'"
    and src: "allocation_value md g e N X (typ_rcd (dec_typ l A B)) F"
  shows "allocation_value md g e N X (typ_rcd (dec_typ l C D)) F"
  using src hi by (cases l) auto

lemma allocation_interpretation_merge:
  assumes F: "prime_subtype_filter md g e F"
    and src: "allocation_value md g e N X (typ_rcd (dec_typ l A B)) F"
      "allocation_value md g e N X (typ_rcd (dec_typ l C D)) F"
  shows "allocation_value md g e N X (typ_rcd (dec_typ l (typ_or A C) (typ_and B D))) F"
proof (cases l)
  case typ_label_normal
  then show ?thesis by simp
next
  case typ_label_refcap
  from src[unfolded typ_label_refcap allocation_value.simps] obtain B0 D0 where scope: "excludes_names N B0" "excludes_names N D0"
    and fst: "mut_marker B0 \<in> F" and snd: "mut_marker D0 \<in> F"
    and inc: "\<And>p F'. p |\<notin>| N \<Longrightarrow> prime_subtype_filter md g e F' \<Longrightarrow> open_rec_typ 0 p B0 \<in> F' \<Longrightarrow>
      allocation_value md g e N X (open_rec_typ 0 p B) F'"
      "\<And>p F'. p |\<notin>| N \<Longrightarrow> prime_subtype_filter md g e F' \<Longrightarrow> open_rec_typ 0 p D0 \<in> F' \<Longrightarrow>
      allocation_value md g e N X (open_rec_typ 0 p D) F'"
    by blast
  have "subtyp md g objctx_empty e (typ_and (mut_marker B0) (mut_marker D0)) (mut_marker (typ_and B0 D0))"
    by (rule subtyp_mut_marker_meet[OF subtyp_and11 subtyp_and12])
  from prime_subtype_filter_rules(5)[OF F this] fst snd have m: "mut_marker (typ_and B0 D0) \<in> F"
    by (simp add: prime_subtype_filter_rules[OF F])
  from scope have "excludes_names N (typ_and B0 D0)" by (simp add: excludes_names_def)
  with m show ?thesis unfolding typ_label_refcap allocation_value.simps
    by (intro exI[of _ "typ_and B0 D0"])
       (auto simp: prime_subtype_filter_rules dest: inc)
qed

lemma allocation_interpretation_modes:
  assumes F: "prime_subtype_filter md g e F"
  shows "mode_top_nm' md = mode_top_nm_subtype \<Longrightarrow> allocation_value md g e N X typ_nocap F \<or>
       allocation_value md g e N X (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) S U)) F"
    "mode_top_nm' md = mode_top_nm_complement \<Longrightarrow> allocation_value md g e N X typ_nocap F \<or>
       allocation_value md g e N X (mut_marker typ_bot) F"
    "mode_top_nm' md = mode_top_nm_complement \<Longrightarrow> allocation_value md g e N X typ_nocap F \<Longrightarrow>
       \<not> allocation_value md g e N X (mut_marker typ_bot) F"
    "mode_mut_top' md = mode_mut_top_subtype \<Longrightarrow> allocation_value md g e N X (mut_marker typ_top) F"
proof -
  have top: "typ_top \<in> F" by (rule prime_subtype_filter_rules(1)[OF F])
  note up = prime_subtype_filter_rules(5)[OF F]
  have v: "allocation_value md g e N X (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) S U)) F"
    if "mut_marker typ_bot \<in> F" for S U
    using that by (auto simp: excludes_names_def prime_subtype_filter_rules intro!: exI[of _ typ_bot])
  show "allocation_value md g e N X typ_nocap F \<or>
    allocation_value md g e N X (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) S U)) F"
    if m: "mode_top_nm' md = mode_top_nm_subtype"
  proof -
    from up[OF subtyp_nocap_mut_top_boundless[OF m, of g e typ_bot typ_bot] top]
    show ?thesis using v by (auto simp only: allocation_value.simps(3) prime_subtype_filter_rules(4)[OF F])
  qed
  show "allocation_value md g e N X typ_nocap F \<or> allocation_value md g e N X (mut_marker typ_bot) F"
    if m: "mode_top_nm' md = mode_top_nm_complement"
    using up[OF subtyp_nocap_mut_top_complement[OF m] top]
    by (simp only: allocation_value.simps(3) allocation_interpretation_bot_marker[OF F]
        prime_subtype_filter_rules(4)[OF F])
  show "\<not> allocation_value md g e N X (mut_marker typ_bot) F"
    if m: "mode_top_nm' md = mode_top_nm_complement" and n: "allocation_value md g e N X typ_nocap F"
    using up[OF subtyp_nocap_mut_bot[OF m]] n
    by (simp only: allocation_value.simps(3) prime_subtype_filter_rules(2-3)[OF F]
        allocation_interpretation_bot_marker[OF F]) blast
  show "allocation_value md g e N X (mut_marker typ_top) F" if m: "mode_mut_top' md = mode_mut_top_subtype"
    using up[OF subtyp_mut_top[OF m] top]
    by (auto simp: excludes_names_def intro!: exI[of _ typ_top])
qed

lemma allocation_interpretation_subtyp:
  assumes "mode_has_mutability' md" "heap_correspond md g' e' h'" "inert md g'"
    and F: "prime_subtype_filter md g e F"
    and sub: "subtyp md g' objctx_empty e' A B"
    and val: "allocation_interpretation md g e N g' e' A F"
  shows "allocation_interpretation md g e N g' e' B F"
proof -
  let ?V = "\<lambda>F T. allocation_interpretation md g e N g' e' T F"
  have sound: "subtyp md g' objctx_empty e' A B \<longrightarrow> md = md \<longrightarrow> g' = g' \<longrightarrow> e' = e' \<longrightarrow>
    (\<forall>F. prime_subtype_filter md g e F \<longrightarrow> (\<forall>n x k.
      observes_valuation md g' e' (?V F) n x k A \<longrightarrow> observes_valuation md g' e' (?V F) n x k B)) \<and>
    (\<forall>F. prime_subtype_filter md g e F \<longrightarrow> ?V F A \<longrightarrow> ?V F B)"
    apply (rule valuation_typing_sound[OF assms(1-3), THEN conjunct2, THEN conjunct1])
    subgoal by simp
    subgoal by simp
    subgoal by simp
    subgoal by simp
    subgoal by simp
    subgoal by simp
    subgoal by simp
    subgoal by simp
    subgoal by (rule allocation_interpretation_widen)
    subgoal by (rule allocation_interpretation_merge)
    subgoal by (rule allocation_interpretation_modes(1))
    subgoal by (rule allocation_interpretation_modes(2))
    subgoal by (rule allocation_interpretation_modes(3))
    subgoal by (rule allocation_interpretation_modes(4))
    subgoal by (simp only: allocation_interpretation_selector option.case)
    subgoal by (rule allocation_interpretation_tyq[OF assms(2)])
    done
  from sound F sub val show ?thesis by blast
qed

lemma allocation_raw_support:
  assumes F: "prime_subtype_filter md g e F" and "T \<in> F" and scope: "excludes_names N T"
  defines "X \<equiv> {(a,l,b,F). excludes_names N (typ_sel a l b) \<and> prime_subtype_filter md g e F \<and> typ_sel a l b \<in> F}"
  shows "allocation_value md g e N X T F"
  using F assms(2) scope
proof (induction T arbitrary: F rule: measure_induct_rule[where f=size])
  case (less T)
  show ?case
  proof (cases T)
    case typ_bot
    then show ?thesis using less.prems by (simp add: prime_subtype_filter_rules)
  next
    case (typ_and A B)
    with less.prems have ab: "A \<in> F" "B \<in> F" "excludes_names N A" "excludes_names N B"
      by (auto simp: excludes_names_def prime_subtype_filter_rules)
    from less.IH[of A F] less.IH[of B F] less.prems typ_and ab show ?thesis by simp
  next
    case (typ_or A B)
    with less.prems have ab: "A \<in> F \<or> B \<in> F" "excludes_names N A" "excludes_names N B"
      by (auto simp: excludes_names_def prime_subtype_filter_rules)
    from less.IH[of A F] less.IH[of B F] less.prems typ_or ab show ?thesis by auto
  next
    case typ_sel
    then show ?thesis using less.prems by (simp add: X_def)
  next
    case (typ_rcd D)
    show ?thesis
    proof (cases D)
      case (dec_typ l L U)
      show ?thesis
      proof (cases l)
        case typ_label_normal
        then show ?thesis by (simp add: typ_rcd dec_typ)
      next
        case (typ_label_refcap a)
        have kind: "a = typ_refcap_mutability" by (cases a) simp
        from less.prems typ_rcd dec_typ typ_label_refcap kind have src:
          "typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) L U) \<in> F"
          and scope: "excludes_names N U" by (auto simp: excludes_names_def)
        have "subtyp md g objctx_empty e (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) L U)) (mut_marker U)"
          by (intro subtyp_typ allI) (simp_all add: subtyp_bot subtyp_refl)
        from prime_subtype_filter_rules(5)[OF less.prems(1) this src] have mut: "mut_marker U \<in> F" .
        have "allocation_value md g e N X (open_rec_typ 0 p U) F'"
          if "p |\<notin>| N" "prime_subtype_filter md g e F'" "open_rec_typ 0 p U \<in> F'" for p F'
          by (rule less.IH[OF _ that(2,3) open_type_excludes_names[OF scope that(1)]]) (simp add: typ_rcd dec_typ)
        with mut scope show ?thesis unfolding typ_rcd dec_typ typ_label_refcap allocation_value.simps
          by (intro exI[of _ U]) blast
      qed
    qed (simp_all add: typ_rcd)
  qed (use less.prems in simp_all)
qed

lemma allocation_projection_support:
  assumes mode: "mode_has_mutability' md" and heap: "heap_correspond md g e h" and inert: "inert md g"
    and restrict: "\<And>a l b U. excludes_names N (typ_sel a l b) \<Longrightarrow>
      model_projection g' e' a l b = Some U \<Longrightarrow>
      model_projection g e a l b = Some U \<and> excludes_names N U"
    and scope: "excludes_names N T" and F: "prime_subtype_filter md g e F" "T \<in> F"
  shows "allocation_interpretation md g e N g' e' T F"
proof -
  let ?X = "{(a,l,b,F). excludes_names N (typ_sel a l b) \<and> prime_subtype_filter md g e F \<and> typ_sel a l b \<in> F}"
  let ?P = "allocation_projection_op md g e N g' e'"
  have post: "?X \<subseteq> ?P ?X"
  proof
    fix p
    assume "p \<in> ?X"
    then obtain a l b F' where p: "p = (a,l,b,F')" and scope: "excludes_names N (typ_sel a l b)"
      and F': "prime_subtype_filter md g e F'" and v: "typ_sel a l b \<in> F'" by auto
    show "p \<in> ?P ?X"
    proof (cases "model_projection g' e' a l b")
      case None
      then show ?thesis by (simp add: p allocation_projection_op_def)
    next
      case (Some U)
      from restrict[OF scope Some] have P: "model_projection g e a l b = Some U" and U: "excludes_names N U" by blast+
      from model_select_upper[OF inert mode heap P]
      have "U \<in> F'" by (rule prime_subtype_filter_rules(5)[OF F' _ v])
      from allocation_raw_support[OF F' this U] Some
      show ?thesis by (simp add: p allocation_projection_op_def)
    qed
  qed
  have sub: "?X \<subseteq> allocation_projection_values md g e N g' e'"
    unfolding allocation_projection_values_def by (rule gfp_upperbound, rule post)
  from allocation_value_mono[OF sub allocation_raw_support[OF F scope]] show ?thesis .
qed

lemma allocation_subtyp_reflect:
  assumes mode: "mode_has_mutability' md"
    and old: "heap_correspond md g e h" "inert md g"
    and new: "heap_correspond md g' e' h'" "inert md g'"
    and restrict: "\<And>a l b U. excludes_names N (typ_sel a l b) \<Longrightarrow>
      model_projection g' e' a l b = Some U \<Longrightarrow>
      model_projection g e a l b = Some U \<and> excludes_names N U"
    and scope: "excludes_names N T"
    and dest: "U = typ_bot \<or> U = mut_marker typ_bot"
    and sub: "subtyp md g' objctx_empty e' T U"
  shows "subtyp md g objctx_empty e T U"
proof (rule ccontr)
  assume no: "\<not> subtyp md g objctx_empty e T U"
  from prime_subtype_filter_separates[OF no] obtain F where F:
    "prime_subtype_filter md g e F" "T \<in> F" "U \<notin> F" .
  from allocation_projection_support[OF mode old restrict scope F(1,2)]
  have "allocation_interpretation md g e N g' e' T F" .
  from allocation_interpretation_subtyp[OF mode new F(1) sub this]
  have val: "allocation_interpretation md g e N g' e' U F" .
  from dest show False
  proof
    assume "U = typ_bot"
    with val show False by simp
  next
    assume eq: "U = mut_marker typ_bot"
    with val have "mut_marker typ_bot \<in> F"
      by (simp only: allocation_interpretation_bot_marker[OF F(1)])
    with F(3) eq show False by simp
  qed
qed


lemma allocation_old_projection:
  assumes mode: "mode_has_mutability' md" and inv: "inert md g"
    and fresh: "w |\<notin>| typing_names g e" "y |\<notin>| typing_names g e"
    and G: "g' = ctx_push (ctx_push g y v_loc A) w v_ref A"
    and scope: "excludes_names {|w,y|} (typ_sel a l b)"
    and P: "model_projection g' ((w,y)#e) a l b = Some U"
  shows "model_projection g e a l b = Some U \<and> excludes_names {|w,y|} U"
proof -
  from P obtain x z where a: "a = avar_f x" and b: "b = avar_f z"
    by (cases a; cases b; cases l) auto
  from scope a b have xyz: "x \<noteq> w" "x \<noteq> y" "z |\<notin>| {|w,y|}"
    by (auto simp: excludes_names_def)
  let ?r = "renv_representative e x"
  have same: "renv_representative ((w,y)#e) x = ?r"
    using xyz(1) by (simp add: renv_representative_def)
  have r: "?r \<noteq> w" "?r \<noteq> y"
    using xyz(1,2) fresh renv_names_bound
    by (cases "map_of e x"; fastforce simp: renv_representative_def typing_names_def binds_def)+
  have looked: "lookup_ctx_type ?r g' = lookup_ctx_type ?r g" "lookup_ctx_type x g' = lookup_ctx_type x g"
    using r xyz unfolding G by simp_all
  have project: "model_projection g e a l b = Some U"
    using P a b by (cases l) (simp_all add: model_normal_decl_def same looked)
  have bound: "excludes_names {|w,y|} T" if "lookup_ctx_type v g = Some T" for v T
    using ctx_binds_type_names[OF lookup_ctx_type_binds[OF that]] fresh
    by (auto simp: typing_names_def excludes_names_def)
  have "excludes_names {|w,y|} U"
  proof (cases l)
    case (typ_label_refcap c)
    from project a b typ_label_refcap have U: "U = open_rec_typ 0 z (model_cap (lookup_ctx_type x g))" by simp
    show ?thesis unfolding U
    proof (rule open_type_excludes_names[OF _ xyz(3)])
      show "excludes_names {|w,y|} (model_cap (lookup_ctx_type x g))"
      proof (cases "lookup_ctx_type x g")
        case None
        then show ?thesis by (simp add: excludes_names_def)
      next
        case (Some T)
        from inert_mutability_binds[OF mode inv lookup_ctx_type_binds[OF Some]]
        obtain R C where T: "T = typ_and (typ_bnd R) (mut_marker C)" by blast
        from bound[OF Some] show ?thesis by (simp add: Some T excludes_names_def)
      qed
    qed
  next
    case (typ_label_normal c)
    from project a b typ_label_normal obtain l S T where
      rc: "record_lookup (label_typ (typ_label_normal c)) (model_record ?r (lookup_ctx_type ?r g)) =
        Some (dec_typ l S T)"
      and U: "U = open_rec_typ 0 z T"
      by (auto simp: model_normal_decl_def Let_def split: option.splits dec.splits)
    obtain V where V: "lookup_ctx_type ?r g = Some V" using rc
      by (cases "lookup_ctx_type ?r g") auto
    from inert_mutability_binds[OF mode inv lookup_ctx_type_binds[OF V]]
    obtain R C where shape: "V = typ_and (typ_bnd R) (mut_marker C)" by blast
    from bound[OF V] have sr: "excludes_names {|w,y|} R" unfolding shape
      by (simp add: excludes_names_def)
    have rs: "?r |\<notin>| {|w,y|}" using r by simp
    from open_type_excludes_names[OF sr rs] record_lookup_names[OF rc] have "excludes_names {|w,y|} T"
      by (auto simp: V shape excludes_names_def)
    from open_type_excludes_names[OF this xyz(3)] show ?thesis unfolding U .
  qed
  with project show ?thesis by blast
qed

lemma runtime_allocation_step:
  assumes mode: "mode_has_mutability' md"
    and typed: "runtime_typing md g (config_mk (trm_lit (lit_obj R ds) b) fs h e lv) T"
    and fresh: "fresh_in_config [y,w] (config_mk (trm_lit (lit_obj R ds) b) fs h e lv)"
  shows "runtime_step md g T (config_mk (trm_lit (lit_obj R ds) b) fs h e lv)
    (config_mk (open_rec_trm 0 w b) fs ((y,item_obj (deref_defs ((w,y)#e) (open_rec_defs 0 w ds)))#h) ((w,y)#e)
      (fv_config (config_mk (trm_lit (lit_obj R ds) b) fs h e lv)))"
proof -
  let ?old = "config_mk (trm_lit (lit_obj R ds) b) fs h e lv"
  let ?A = "typ_and (typ_bnd R) (mut_marker typ_bot)"
  let ?g = "ctx_push (ctx_push g y v_loc ?A) w v_ref ?A"
  let ?e = "(w,y)#e"
  let ?ds = "deref_defs ?e (open_rec_defs 0 w ds)"
  let ?h = "(y,item_obj ?ds)#h"
  let ?new = "config_mk (open_rec_trm 0 w b) fs ?h ?e (fv_config ?old)"
  let ?N = "{|w,y|}"
  from typed have old_runtime: "heap_correspond md g e h \<and> inert md g \<and>
    ctx_dom g |\<subseteq>| fv_config ?old \<and> ctx_collect_values fv_typ g |\<subseteq>| fv_config ?old"
    by (cases rule: runtime_typing.cases) auto
  from old_runtime have old: "heap_correspond md g e h" "inert md g"
    and domain: "ctx_dom g |\<subseteq>| fv_config ?old" "ctx_collect_values fv_typ g |\<subseteq>| fv_config ?old"
    by blast+
  from fresh domain have scope: "w |\<notin>| typing_names g e" "y |\<notin>| typing_names g e"
    and y: "y |\<notin>| dom_env h" and yw: "w \<noteq> y" by (auto simp: fresh_in_config_def typing_names_def)
  have ext: "ctx_extends g ?g"
    by (rule ctx_extends_trans; rule ctx_extends_fresh)
      (use scope yw in \<open>auto simp: typing_names_def\<close>)
  from runtime_allocation_typing(1)[OF mode typed fresh refl refl] have rt: "runtime_typing md ?g ?new T" .
  from runtime_typing_inv[OF rt] have new: "heap_correspond md ?g ?e ?h" "inert md ?g" by blast+
  have proj: "model_projection g e a l b = Some U \<and> excludes_names ?N U"
    if "excludes_names ?N (typ_sel a l b)" "model_projection ?g ?e a l b = Some U" for a l b U
    by (rule allocation_old_projection[OF mode old(2) scope refl that])
  have reflect: "subtyp md g objctx_empty e A B"
    if "excludes_names ?N A" "B = typ_bot \<or> B = mut_marker typ_bot" "subtyp md ?g objctx_empty ?e A B" for A B
    apply (rule allocation_subtyp_reflect[OF mode old new])
       apply (rule proj, assumption+)
      apply (rule that(1))
     apply (rule that(2))
    by (rule that(3))
  have scope_ty: "excludes_names ?N A" if "ctx_binds x A g" for x A
    using ctx_binds_type_names[OF that] scope by (auto simp: excludes_names_def typing_names_def)
  from old(1) have weak: "ctx_weakens g" by (simp add: heap_correspond_def)
  have root: "ty_trm md g objctx_empty e (trm_var (avar_f u)) (mut_marker typ_bot)"
    if b: "binds u z e" and t: "ty_trm md ?g objctx_empty ?e (trm_var (avar_f u)) (mut_marker typ_bot)" for u z
  proof -
    from heap_correspond_alias_record[OF mode old(1) b]
    obtain S C where u: "ctx_binds u (typ_and (typ_bnd S) (mut_marker C)) g" by blast
    from scope_ty[OF u] have C: "excludes_names ?N C" by (simp add: excludes_names_def)
    from inert_mut_marker_bounds[OF mode new ctx_extends_binds[OF ext u] variable_term_ty_var[OF t]]
    have raw: "\<And>p. subtyp md ?g objctx_empty ?e (open_rec_typ 0 p C) typ_bot" by simp
    have bound: "subtyp md g objctx_empty e (mut_marker C) (mut_marker typ_bot)"
    proof (rule subtyp_mut_marker, rule cofinite_upper_subtyp[where N="?N"])
      fix p
      assume "p |\<notin>| ?N"
      from reflect[OF open_type_excludes_names[OF C this] disjI1[OF refl] raw]
      show "subtyp md g objctx_empty e (open_rec_typ 0 p C) (open_rec_typ 0 p typ_bot)" by simp
    qed
    from ty_var_sub[OF ty_var_var[OF u] subtyp_trans[OF subtyp_and12 bound]]
      ctx_binds_visible[OF u weak] show ?thesis by (auto intro: ty_trm_var)
  qed
  have field: "ty_trm md g objctx_empty e (trm_var (avar_f x))
      (typ_rcd (dec_fld a typ_bot (mut_marker typ_bot)))"
    if obj: "binds x (item_obj d0) h" and view: "ty_trm md ?g objctx_empty ?e (trm_var (avar_f x))
      (typ_rcd (dec_fld a typ_bot (mut_marker typ_bot)))"
    for x d0 a
  proof -
    from obj old(1) have ty: "ty_item_s md g e h x"
      by (auto simp: heap_correspond_def intro: binds_in_dom_env)
    from mode have no_fun: "\<not> mode_has_fun' md"
      by (cases md) (simp_all add: mode_has_mutability'_def mode_has_fun'_def)
    from ty no_fun obtain R C where bind: "ctx_binds x (typ_and (typ_bnd R) C) g"
      by (cases rule: ty_item_s.cases) auto
    from inert_mutability_binds[OF mode old(2) bind] obtain S D where raw:
      "typ_and (typ_bnd R) C = typ_and (typ_bnd S) (mut_marker D)"
      and indep: "typ_indep (avar_b 0) S" by blast
    from bind raw have old_bind: "ctx_binds x (typ_and (typ_bnd S) (mut_marker D)) g" by simp
    from inert_field_bounds[OF mode new ctx_extends_binds[OF ext old_bind] variable_term_ty_var[OF view]]
    obtain L U where entry: "record_lookup (label_fld a) (open_rec_typ 0 x S) = Some (dec_fld a L U)"
      and upper: "subtyp md ?g objctx_empty ?e U (mut_marker typ_bot)" by blast
    from scope_ty[OF old_bind] have S: "excludes_names ?N S" by (simp add: excludes_names_def)
    from binds_in_dom_env[OF obj] fresh have "x |\<notin>| ?N" by (auto simp: fresh_in_config_def)
    from open_type_excludes_names[OF S this] record_lookup_names[OF entry]
    have U: "excludes_names ?N U" by (auto simp: excludes_names_def)
    from reflect[OF U disjI2[OF refl] upper] have sub: "subtyp md g objctx_empty e U (mut_marker typ_bot)" .
    have open_rec: "ty_var md g objctx_empty e x (open_rec_typ 0 x S)"
      by (rule ty_rec_elim[OF ty_var_sub[OF ty_var_var[OF old_bind] subtyp_and11] indep])
    have "ty_var md g objctx_empty e x (typ_rcd (dec_fld a typ_bot (mut_marker typ_bot)))"
      by (rule ty_var_sub[OF open_rec subtyp_trans[OF record_lookup_subtyp[OF entry] subtyp_fld[OF subtyp_bot sub]]])
    with ctx_binds_visible[OF old_bind weak] show ?thesis by (auto intro: ty_trm_var)
  qed
  have origin: "ty_trm md g objctx_empty e (trm_var (avar_f u)) (mut_marker typ_bot)"
    if d: "defs_has ds (def_fld a (avar_f u))" and e: "binds u z e"
      and f: "ty_trm md ?g objctx_empty ?e (trm_var (avar_f y)) (typ_rcd (dec_fld a typ_bot (mut_marker typ_bot)))"
    for a u z
    by (rule root[OF e allocation_initializers_typed_mutable[OF mode typed fresh refl refl d f]])
  show ?thesis unfolding runtime_step_def
  proof (intro exI[of _ "?g"] conjI rt allI impI)
    fix x
    assume dom: "x |\<in>| config_heap_domain ?old" and reach: "mut_reach md ?g ?new x"
    have "x = y \<or> mut_reach md g ?old x"
      apply (rule allocation_backward_reach[OF typed fresh refl _ _ _ reach])
        apply (rule root; assumption)
       apply (rule field; assumption)
      by (rule origin; assumption)
    with dom y show "mut_reach md g ?old x" by auto
  qed
qed

lemma runtime_reduction_step:
  assumes step: "red c d" and mode: "mode_has_mutability' md" and typed: "runtime_typing md g c T"
  shows "runtime_step md g T c d"
proof -
  have no_fun: "\<not> mode_has_fun' md" using mode
    by (cases md) (simp_all add: mode_has_mutability'_def mode_has_fun'_def)
  from step show ?thesis
  proof (cases rule: red.cases)
    case red_read
    with typed mode show ?thesis by (metis runtime_read_step)
  next
    case red_write
    with typed mode show ?thesis by (metis runtime_write_step)
  next
    case red_call
    with typed mode show ?thesis by (metis runtime_call_step)
  next
    case red_apply
    with no_fun typed show ?thesis by (metis runtime_typing_inv typed_apply_has_fun)
  next
    case red_let_fun
    with no_fun typed show ?thesis by (metis runtime_typing_inv typed_let_fun_has_fun)
  next
    case red_let_obj
    with typed mode show ?thesis by (metis runtime_allocation_step)
  next
    case red_let_var
    with typed show ?thesis by (metis runtime_pop_step)
  next
    case red_let_push
    with typed show ?thesis by (metis runtime_push_step)
  qed
qed


theorem immutability_guarantee:
  "mode_has_mutability' md \<Longrightarrow> binds y (item_obj ds) h1 \<Longrightarrow> ty_config md f (config_mk t1 fs1 h1 e1 l1) u \<Longrightarrow> red_closure (config_mk t1 fs1 h1 e1 l1) n (config_mk t2 fs2 h2 e2 l2) \<Longrightarrow> binds y (item_obj ds) h2 \<or> mut_reach md f (config_mk t1 fs1 h1 e1 l1) y"
proof -
  assume mode: "mode_has_mutability' md"
    and binding: "binds y (item_obj ds) h1"
    and typed: "ty_config md f (config_mk t1 fs1 h1 e1 l1) u"
    and trace: "red_closure (config_mk t1 fs1 h1 e1 l1) n (config_mk t2 fs2 h2 e2 l2)"
  have initial: "binds y (item_obj ds) (case config_mk t1 fs1 h1 e1 l1 of config_mk _ _ h _ _ \<Rightarrow> h)"
    using binding by simp
  from runtime_trace_heap_binding[OF mode config_runtime_typing[OF typed] trace initial runtime_reduction_step[OF _ mode]]
  show "binds y (item_obj ds) h2 \<or> mut_reach md f (config_mk t1 fs1 h1 e1 l1) y" by simp
qed

end
