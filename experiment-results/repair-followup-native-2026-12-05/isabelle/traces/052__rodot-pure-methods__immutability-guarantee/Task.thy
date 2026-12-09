theory Task
  imports Rodot_Config
begin
inductive mut_reach where
  "inert md f \<Longrightarrow> mut_reach md f (config_mk t fs h e lv) y \<Longrightarrow> binds y (item_obj ds) h \<Longrightarrow> defs_has ds (def_fld a (avar_f z)) \<Longrightarrow> ty_trm md f objctx_empty e (trm_var (avar_f y)) (typ_rcd (dec_fld a typ_bot (mut_marker typ_bot))) \<Longrightarrow> mut_reach md f (config_mk t fs h e lv) z"
| "inert md f \<Longrightarrow> tfree_trm w t \<or> tfree_stack w fs \<Longrightarrow> binds w y e \<Longrightarrow> ty_trm md f objctx_empty e (trm_var (avar_f w)) (mut_marker typ_bot) \<Longrightarrow> mut_reach md f (config_mk t fs h e lv) y"

lemma binds_in_dom_env:
  "binds x v e \<Longrightarrow> x |\<in>| dom_env e"
  by (induction e) (auto simp: binds_def dom_env_def split: prod.splits if_splits)

lemma fresh_config_keeps_binding:
  assumes "fresh_in_config xs (config_mk t fs h e lv)"
      and "a \<in> set xs" and "binds y i h"
  shows "binds y i ((a,j)#h)"
proof -
  have "y |\<in>| dom_env h"
    using assms(3) by (rule binds_in_dom_env)
  then have "a \<noteq> y"
    using assms(1,2) by (auto simp: fresh_in_config_def)
  then show ?thesis
    using assms(3) by (simp add: binds_def)
qed

lemma red_keeps_binding:
  assumes "red (config_mk t fs h e lv) (config_mk t' fs' h' e' lv')"
      and "binds y i h"
  shows "binds y i h' \<or>
    (\<exists>w a v. t = trm_write (avar_f w) a (avar_f v) \<and> binds w y e)"
  using assms
  apply (cases rule: red.cases)
  apply (auto simp: heap_update_def intro: fresh_config_keeps_binding)
  by metis

lemma write_receiver_typed_aux:
  assumes "ty_trm md g go e t T"
  shows "t = trm_write (avar_f w) a (avar_f v) \<Longrightarrow>
    mode_has_mutability' md \<Longrightarrow>
    ty_trm md g objctx_empty e (trm_var (avar_f w)) (mut_marker typ_bot)"
  using assms
  by (induction rule: ty_trm_ty_lit_ty_def_ty_defs.inducts(1))
     (auto intro: ty_trm_var)

lemma write_receiver_typed:
  assumes "ty_trm md g objctx_empty e (trm_write (avar_f w) a (avar_f v)) T"
      and "mode_has_mutability' md"
  shows "ty_trm md g objctx_empty e (trm_var (avar_f w)) (mut_marker typ_bot)"
  using assms by (rule write_receiver_typed_aux[OF _ refl])

lemma typed_step_keeps_binding:
  assumes "mode_has_mutability' md"
      and "ty_config md g (config_mk t fs h e lv) U"
      and "red (config_mk t fs h e lv) (config_mk t' fs' h' e' lv')"
      and "binds y i h"
  shows "binds y i h' \<or> mut_reach md g (config_mk t fs h e lv) y"
proof (cases "binds y i h'")
  case False
  then obtain w a v where writing: "t = trm_write (avar_f w) a (avar_f v)"
    and receiver: "binds w y e"
    using red_keeps_binding[OF assms(3,4)] by blast
  obtain T where "inert md g" and "ty_trm md g objctx_empty e t T"
    using assms(2) by (cases rule: ty_config.cases) auto
  moreover have "tfree_trm w t"
    unfolding writing by (rule tfree_trm_write_l)
  ultimately have "mut_reach md g (config_mk t fs h e lv) y"
    using receiver assms(1) unfolding writing
    by (meson mut_reach.intros(2) write_receiver_typed)
  then show ?thesis by simp
qed simp

lemma first_step_losing_property:
  assumes "red_closure c n d" "P c" "\<not> P d"
  shows "\<exists>k e f. red_closure c k e \<and> red e f \<and> P e \<and> \<not> P f"
  using assms by (induction rule: red_closure.induct) blast+

lemma binding_loss_has_write:
  assumes "binds y i h" "\<not> binds y i h'"
    "red_closure (config_mk t fs h e lv) n (config_mk t' fs' h' e' lv')"
  shows "\<exists>k w a v st heap env names. 
    red_closure (config_mk t fs h e lv) k
      (config_mk (trm_write (avar_f w) a (avar_f v)) st heap env names) \<and>
    binds y i heap \<and> binds w y env"
proof -
  let ?P = "\<lambda>c. case c of config_mk _ _ heap _ _ \<Rightarrow> binds y i heap"
  have "?P (config_mk t fs h e lv)" "\<not> ?P (config_mk t' fs' h' e' lv')"
    using assms(1,2) by simp_all
  from first_step_losing_property[OF assms(3) this] obtain k c d where
    path: "red_closure (config_mk t fs h e lv) k c" and step: "red c d"
    and before: "?P c" and after: "\<not> ?P d" by blast
  obtain a0 s0 h0 e0 l0 where c: "c = config_mk a0 s0 h0 e0 l0"
    by (cases c) blast
  obtain a1 s1 h1 e1 l1 where d: "d = config_mk a1 s1 h1 e1 l1"
    by (cases d) blast
  have b: "binds y i h0" and lost: "\<not> binds y i h1"
    using before after unfolding c d by simp_all
  obtain w a v where "a0 = trm_write (avar_f w) a (avar_f v)" "binds w y e0"
    using red_keeps_binding[OF step[unfolded c d] b] lost by blast
  then show ?thesis using b path unfolding c by blast
qed


lemma mut_reach_same_heap:
  assumes "mut_reach md g (config_mk t' fs' h e lv') z"
      and "\<And>w. tfree_trm w t' \<or> tfree_stack w fs' \<Longrightarrow>
                   tfree_trm w t \<or> tfree_stack w fs"
  shows "mut_reach md g (config_mk t fs h e lv) z"
  using assms
  by (induction "config_mk t' fs' h e lv'" z rule: mut_reach.induct)
     (blast intro: mut_reach.intros)+

lemma mut_reach_let_push:
  assumes "mut_reach md g (config_mk t (stack_cons (frame_let b) fs) h e lv') z"
  shows "mut_reach md g (config_mk (trm_let t b) fs h e lv) z"
  by (rule mut_reach_same_heap[OF assms])
     (auto elim: tfree_stack.cases intro: tfree_trm_let_l tfree_trm_let_r)

lemma mut_reach_backward:
  assumes reach: "mut_reach md g (config_mk t fs h e lv) z"
    and root: "\<And>w x. tfree_trm w t \<or> tfree_stack w fs \<Longrightarrow> binds w x e \<Longrightarrow>
      ty_trm md g objctx_empty e (trm_var (avar_f w)) (mut_marker typ_bot) \<Longrightarrow>
      mut_reach md g0 c0 x"
    and edge: "\<And>x ds a y. mut_reach md g0 c0 x \<Longrightarrow> binds x (item_obj ds) h \<Longrightarrow>
      defs_has ds (def_fld a (avar_f y)) \<Longrightarrow>
      ty_trm md g objctx_empty e (trm_var (avar_f x)) (typ_rcd (dec_fld a typ_bot (mut_marker typ_bot))) \<Longrightarrow>
      mut_reach md g0 c0 y"
  shows "mut_reach md g0 c0 z"
proof -
  have transfer: "mut_reach md' g' c p \<Longrightarrow> md' = md \<Longrightarrow> g' = g \<Longrightarrow> c = config_mk t fs h e lv
    \<Longrightarrow> mut_reach md g0 c0 p" for md' g' c p
    by (induction rule: mut_reach.induct) (auto intro: root edge)
  show ?thesis by (rule transfer[OF reach refl refl refl])
qed

inductive_simps tfree_var_iff:
  "tfree_trm w (trm_var (avar_f v))"

lemma mut_reach_read_backward:
  assumes before: "inert md g"
    and receiver: "binds w y e" "binds y (item_obj ds) h" "defs_has ds (def_fld m (avar_f a))"
    and read_cap: "ty_trm md g' objctx_empty ((v,a)#e) (trm_var (avar_f v)) (mut_marker typ_bot) \<Longrightarrow>
      ty_trm md g objctx_empty e (trm_var (avar_f w)) (mut_marker typ_bot) \<and>
      ty_trm md g objctx_empty e (trm_var (avar_f y)) (typ_rcd (dec_fld m typ_bot (mut_marker typ_bot)))"
    and old_cap: "\<And>x. x \<noteq> v \<Longrightarrow>
      ty_trm md g' objctx_empty ((v,a)#e) (trm_var (avar_f x)) (mut_marker typ_bot) \<Longrightarrow>
      ty_trm md g objctx_empty e (trm_var (avar_f x)) (mut_marker typ_bot)"
    and fields: "\<And>x l. ty_trm md g' objctx_empty ((v,a)#e) (trm_var (avar_f x))
        (typ_rcd (dec_fld l typ_bot (mut_marker typ_bot))) \<Longrightarrow>
      ty_trm md g objctx_empty e (trm_var (avar_f x)) (typ_rcd (dec_fld l typ_bot (mut_marker typ_bot)))"
    and after: "mut_reach md g' (config_mk (trm_var (avar_f v)) fs h ((v,a)#e) lv') z"
  shows "mut_reach md g (config_mk (trm_read (avar_f w) m) fs h e lv) z"
proof (rule mut_reach_backward[OF after])
  let ?c = "config_mk (trm_read (avar_f w) m) fs h e lv"
  fix x q
  assume active: "tfree_trm x (trm_var (avar_f v)) \<or> tfree_stack x fs"
    and bound_ref: "binds x q ((v,a)#e)"
    and cap: "ty_trm md g' objctx_empty ((v,a)#e) (trm_var (avar_f x)) (mut_marker typ_bot)"
  show "mut_reach md g ?c q"
  proof (cases "x = v")
    case True
    then have q: "q = a" using bound_ref by (simp add: binds_def)
    have new_cap: "ty_trm md g' objctx_empty ((v,a)#e) (trm_var (avar_f v)) (mut_marker typ_bot)"
      using True cap by simp
    have w_cap: "ty_trm md g objctx_empty e (trm_var (avar_f w)) (mut_marker typ_bot)"
      and y_field: "ty_trm md g objctx_empty e (trm_var (avar_f y))
        (typ_rcd (dec_fld m typ_bot (mut_marker typ_bot)))"
      using read_cap[OF new_cap] by blast+
    have "tfree_trm w (trm_read (avar_f w) m) \<or> tfree_stack w fs"
      by (simp add: tfree_trm_read)
    then have "mut_reach md g ?c y"
      by (rule mut_reach.intros(2)[OF before _ receiver(1) w_cap])
    then have "mut_reach md g ?c a"
      by (rule mut_reach.intros(1)[OF before _ receiver(2,3) y_field])
    then show ?thesis using q by simp
  next
    case False
    then have "tfree_trm x (trm_read (avar_f w) m) \<or> tfree_stack x fs"
      using active by (simp add: tfree_var_iff)
    moreover have "binds x q e" using False bound_ref by (simp add: binds_def)
    ultimately show ?thesis
      by (rule mut_reach.intros(2)[OF before _ _ old_cap[OF False cap]])
  qed
next
  fix x defs l q
  assume reach: "mut_reach md g (config_mk (trm_read (avar_f w) m) fs h e lv) x"
    and binding: "binds x (item_obj defs) h"
    and field: "defs_has defs (def_fld l (avar_f q))"
    and typing: "ty_trm md g' objctx_empty ((v,a)#e) (trm_var (avar_f x))
      (typ_rcd (dec_fld l typ_bot (mut_marker typ_bot)))"
  show "mut_reach md g (config_mk (trm_read (avar_f w) m) fs h e lv) q"
    by (rule mut_reach.intros(1)[OF before reach binding field fields[OF typing]])
qed


lemma defs_update_get:
  assumes "defs_update ds m a ds'"
  shows "get_def l ds' = (if l = label_fld m then Some (def_fld m (avar_f a)) else get_def l ds)"
  using assms
  by (induction rule: defs_update.induct) (auto simp: eq_commute split: if_splits)

lemma binds_of_dom_env:
  "x |\<in>| dom_env e \<Longrightarrow> \<exists>v. binds x v e"
  by (induction e) (auto simp: binds_def dom_env_def split: prod.splits)

lemma heap_update_binds_other:
  assumes upd: "heap_update h y m a h'" and diff: "x \<noteq> y" and bound: "binds x d h'"
  shows "binds x d h"
proof -
  have same: "dom_env h = dom_env h'"
    and keep: "\<And>x d. x \<noteq> y \<Longrightarrow> binds x d h \<Longrightarrow> binds x d h'"
    using upd unfolding heap_update_def by simp_all
  have present: "x |\<in>| dom_env h" using same binds_in_dom_env[OF bound] by simp
  obtain d' where b: "binds x d' h" using binds_of_dom_env[OF present] by (elim exE)
  have "binds x d' h'" by (rule keep[OF diff b])
  then have "d' = d" using bound unfolding binds_def by simp
  then show ?thesis using b by simp
qed

lemma mut_reach_write_backward:
  assumes after: "mut_reach md g (config_mk (trm_var (avar_f v)) fs h' e lv') z"
    and before: "inert md g"
    and upd: "heap_update h y m a h'" and arg: "binds v a e"
    and stored_cap: "ty_trm md g objctx_empty e (trm_var (avar_f y))
      (typ_rcd (dec_fld m typ_bot (mut_marker typ_bot))) \<Longrightarrow>
      ty_trm md g objctx_empty e (trm_var (avar_f v)) (mut_marker typ_bot)"
  shows "mut_reach md g (config_mk (trm_write (avar_f w) m (avar_f v)) fs h e lv) z"
proof (rule mut_reach_backward[OF after])
  let ?c = "config_mk (trm_write (avar_f w) m (avar_f v)) fs h e lv"
  fix x q
  assume active: "tfree_trm x (trm_var (avar_f v)) \<or> tfree_stack x fs"
    and bind: "binds x q e"
    and cap: "ty_trm md g objctx_empty e (trm_var (avar_f x)) (mut_marker typ_bot)"
  have "tfree_trm x (trm_write (avar_f w) m (avar_f v)) \<or> tfree_stack x fs"
    using active by (auto simp: tfree_var_iff intro: tfree_trm_write_r)
  then show "mut_reach md g ?c q" by (rule mut_reach.intros(2)[OF before _ bind cap])
next
  let ?c = "config_mk (trm_write (avar_f w) m (avar_f v)) fs h e lv"
  fix x ds l q
  assume reach: "mut_reach md g ?c x"
    and binding: "binds x (item_obj ds) h'"
    and field: "defs_has ds (def_fld l (avar_f q))"
    and typing: "ty_trm md g objctx_empty e (trm_var (avar_f x))
      (typ_rcd (dec_fld l typ_bot (mut_marker typ_bot)))"
  show "mut_reach md g ?c q"
  proof (cases "x = y")
    case False
    show ?thesis
      by (rule mut_reach.intros(1)[OF before reach heap_update_binds_other[OF upd False binding] field typing])
  next
    case True
    obtain old new where "binds y (item_obj old) h" and
      upd_defs: "defs_update old m a new" and bind_new: "binds y (item_obj new) h'"
      using upd unfolding heap_update_def by blast
    then have old_at: "binds x (item_obj old) h" using True by simp
    have "new = ds" using bind_new binding True unfolding binds_def by simp
    then have upd_defs': "defs_update old m a ds" using upd_defs by simp
    show ?thesis
    proof (cases "l = m")
      case True
      then have "q = a"
        using defs_update_get[OF upd_defs', of "label_fld l"] field by (simp add: defs_has_def)
      then have bind_q: "binds v q e" using arg by simp
      have "ty_trm md g objctx_empty e (trm_var (avar_f y))
        (typ_rcd (dec_fld m typ_bot (mut_marker typ_bot)))"
        using \<open>x = y\<close> True typing by simp
      then have cap: "ty_trm md g objctx_empty e (trm_var (avar_f v)) (mut_marker typ_bot)"
        by (rule stored_cap)
      have "tfree_trm v (trm_write (avar_f w) m (avar_f v)) \<or> tfree_stack v fs"
        by (simp add: tfree_trm_write_r)
      then show ?thesis by (rule mut_reach.intros(2)[OF before _ bind_q cap])
    next
      case False
      then have old_field: "defs_has old (def_fld l (avar_f q))"
        using defs_update_get[OF upd_defs', of "label_fld l"] field by (simp add: defs_has_def)
      show ?thesis by (rule mut_reach.intros(1)[OF before reach old_at old_field typing])
    qed
  qed
qed


lemma marker_covariant:
  "(\<And>x. subtyp md g objctx_empty e (open_rec_typ 0 x A) (open_rec_typ 0 x B))
    \<Longrightarrow> subtyp md g objctx_empty e (mut_marker A) (mut_marker B)"
  by (rule subtyp_typ) (auto intro: subtyp_bot)

lemma marker_intersection:
  assumes "subtyp md g objctx_empty e S (mut_marker A)"
    and "subtyp md g objctx_empty e S (mut_marker B)"
  shows "subtyp md g objctx_empty e S (mut_marker (typ_and A B))"
proof -
  let ?l = "typ_label_refcap typ_refcap_mutability"
  have "subtyp md g objctx_empty e S (typ_and (mut_marker A) (mut_marker B))"
    using assms by (rule subtyp_and2)
  moreover have "subtyp md g objctx_empty e (typ_and (mut_marker A) (mut_marker B))
      (typ_rcd (dec_typ ?l (typ_or typ_bot typ_bot) (typ_and A B)))"
    by (rule subtyp_typ_and)
  moreover have "subtyp md g objctx_empty e (typ_rcd (dec_typ ?l (typ_or typ_bot typ_bot) (typ_and A B)))
      (mut_marker (typ_and A B))"
    by (rule subtyp_typ) (auto intro: subtyp_bot subtyp_refl)
  ultimately show ?thesis by (meson subtyp_trans)
qed

definition is_cap_bound where
  "is_cap_bound md g e T U =
    (subtyp md g objctx_empty e T (mut_marker U) \<or>
       (\<forall>x. subtyp md g objctx_empty e typ_top (open_rec_typ 0 x U)))"

lemma is_cap_bound_and:
  assumes a: "is_cap_bound md g e S A" and b: "is_cap_bound md g e T B"
  shows "is_cap_bound md g e (typ_and S T) (typ_and A B)"
proof -
  have left: "(\<forall>x. subtyp md g objctx_empty e typ_top (open_rec_typ 0 x B)) \<Longrightarrow>
      subtyp md g objctx_empty e (mut_marker A) (mut_marker (typ_and A B))"
  proof (rule marker_covariant)
    fix x
    assume "\<forall>x. subtyp md g objctx_empty e typ_top (open_rec_typ 0 x B)"
    then show "subtyp md g objctx_empty e (open_rec_typ 0 x A) (open_rec_typ 0 x (typ_and A B))"
      by (simp only: open_rec_typ.simps; meson subtyp_and2 subtyp_refl subtyp_top subtyp_trans)
  qed
  have right: "(\<forall>x. subtyp md g objctx_empty e typ_top (open_rec_typ 0 x A)) \<Longrightarrow>
      subtyp md g objctx_empty e (mut_marker B) (mut_marker (typ_and A B))"
  proof (rule marker_covariant)
    fix x
    assume "\<forall>x. subtyp md g objctx_empty e typ_top (open_rec_typ 0 x A)"
    then show "subtyp md g objctx_empty e (open_rec_typ 0 x B) (open_rec_typ 0 x (typ_and A B))"
      by (simp only: open_rec_typ.simps; meson subtyp_and2 subtyp_refl subtyp_top subtyp_trans)
  qed
  have s: "subtyp md g objctx_empty e (typ_and S T) S" by (rule subtyp_and11)
  have t: "subtyp md g objctx_empty e (typ_and S T) T" by (rule subtyp_and12)
  show ?thesis using a b left right s t unfolding is_cap_bound_def
    by (auto intro: subtyp_and2) (meson marker_intersection subtyp_trans)+
qed

lemma is_cap_bound_or:
  assumes "is_cap_bound md g e S A" and "is_cap_bound md g e T B"
  shows "is_cap_bound md g e (typ_or S T) (typ_or A B)"
proof -
  have "subtyp md g objctx_empty e (mut_marker A) (mut_marker (typ_or A B))"
    by (rule marker_covariant) (simp add: subtyp_or11)
  moreover have "subtyp md g objctx_empty e (mut_marker B) (mut_marker (typ_or A B))"
    by (rule marker_covariant) (simp add: subtyp_or12)
  ultimately show ?thesis using assms unfolding is_cap_bound_def
    by (auto intro: subtyp_trans[OF _ subtyp_or11] subtyp_trans[OF _ subtyp_or12])
       (meson subtyp_or2 subtyp_trans)+
qed

lemma cap_bound_justified:
  assumes "ty_capbnd md C g go e T U"
  shows "C = typ_refcap_mutability \<Longrightarrow> is_cap_bound md g e T U"
  using assms
proof (induction rule: ty_capbnd.induct)
  case ty_capbnd_cap_sel
  then show ?case unfolding is_cap_bound_def
    by (metis open_rec_typ.simps(2) subtyp_bot subtyp_refl subtyp_typ)
next
  case ty_capbnd_and
  show ?case
    using ty_capbnd_and.IH(1)[OF ty_capbnd_and.prems]
          ty_capbnd_and.IH(2)[OF ty_capbnd_and.prems]
    by (rule is_cap_bound_and)
next
  case ty_capbnd_or
  show ?case
    using ty_capbnd_or.IH(1)[OF ty_capbnd_or.prems]
          ty_capbnd_or.IH(2)[OF ty_capbnd_or.prems]
    by (rule is_cap_bound_or)
qed (auto simp: is_cap_bound_def intro: subtyp_bot subtyp_top subtyp_refl subtyp_trans[OF subtyp_sel1])

lemma bottom_cap_bound:
  assumes cap: "ty_capbnd md typ_refcap_mutability g objctx_empty e T U"
    and bot: "\<And>x. subtyp md g objctx_empty e (open_rec_typ 0 x U) typ_bot"
  shows "subtyp md g objctx_empty e T (mut_marker typ_bot)"
proof -
  have "subtyp md g objctx_empty e (mut_marker U) (mut_marker typ_bot)"
    by (rule marker_covariant) (simp add: bot)
  then show ?thesis using cap_bound_justified[OF cap refl] bot unfolding is_cap_bound_def
    by (meson subtyp_bot subtyp_top subtyp_trans)
qed

lemma mutable_field_from_cap_bound:
  assumes "ty_trm md g objctx_empty e (trm_var (avar_f y)) (typ_rcd (dec_fld m S T))"
    "ty_capbnd md typ_refcap_mutability g objctx_empty e T U"
    "\<And>x. subtyp md g objctx_empty e (open_rec_typ 0 x U) typ_bot"
  shows "ty_trm md g objctx_empty e (trm_var (avar_f y))
    (typ_rcd (dec_fld m typ_bot (mut_marker typ_bot)))"
  by (rule ty_trm_sub[OF assms(1)])
     (rule subtyp_fld[OF subtyp_bot bottom_cap_bound[OF assms(2,3)]])

lemma mutable_mode_visibility:
  "mode_has_mutability' md \<Longrightarrow> mode_visibility' md = mode_visibility_hide_method"
  by (cases md) (simp_all add: mode_has_mutability'_def mode_visibility'_def)

lemma mutable_mode_no_functions:
  "mode_has_mutability' md \<Longrightarrow> \<not> mode_has_fun' md"
  by (cases md) (simp_all add: mode_has_mutability'_def mode_has_fun'_def)

lemma mutable_mode_corr:
  "mode_has_mutability' md \<Longrightarrow> mode_refcap_corr' md = mode_refcap_corr_ref_mutability"
  by (cases md) (simp_all add: mode_has_mutability'_def mode_refcap_corr'_def)

lemma ctx_after_bind:
  "ctx_binds_k_after x k T g h \<Longrightarrow> ctx_binds x T g"
  by (induction rule: ctx_binds_k_after.induct) (auto intro: ctx_binds.intros)

lemma ctx_after_dom:
  "ctx_binds_k_after x k T g h \<Longrightarrow> x |\<in>| ctx_dom g"
  by (induction rule: ctx_binds_k_after.induct) auto

lemma ctx_ok_push_fields:
  "ctx_ok (ctx_push g x k T) \<Longrightarrow> ctx_ok g \<and> x |\<notin>| ctx_dom g"
  by (erule ctx_ok.cases) auto

lemma ctx_after_lift_push:
  assumes well: "ctx_ok (ctx_push g x k T)"
    and after: "ctx_binds_k_after y j S g h"
  shows "ctx_binds_k_after y j S (ctx_push g x k T) h"
proof -
  have "x |\<notin>| ctx_dom g" using ctx_ok_push_fields[OF well] by simp
  moreover have "y |\<in>| ctx_dom g" by (rule ctx_after_dom[OF after])
  ultimately have "y \<noteq> x" by auto
  then show ?thesis by (rule ctx_binds_k_after.intros(2)[OF _ after])
qed

lemma ctx_after_lift:
  "ctx_binds_k_after x k T g h \<Longrightarrow> ctx_binds_k_after y j S h l \<Longrightarrow>
    ctx_ok g \<Longrightarrow> ctx_binds_k_after y j S g l"
proof (induction rule: ctx_binds_k_after.induct)
  case 1
  then show ?case by (meson ctx_after_lift_push)
next
  case 2
  then show ?case by (meson ctx_ok_push_fields ctx_after_lift_push)
qed

inductive_simps ctx_binding_simps:
  "ctx_binds x T ctx_empty"
  "ctx_binds x T (ctx_push g y k S)"
  "ctx_binds x T (ctx_hide g)"
  "ctx_binds x T (ctx_stop g)"

lemma ctx_binds_deterministic:
  "ctx_binds x T g \<Longrightarrow> ctx_binds x U g \<Longrightarrow> T = U"
  by (induction g) (auto simp: ctx_binding_simps)

lemma renv_corr_entry:
  "renv_corr md g e \<Longrightarrow> binds w y e \<Longrightarrow>
    \<exists>W Y h j. ctx_binds_k_after w v_ref W g h \<and>
      ctx_binds_k_after y v_loc Y h j \<and> typ_corr md W Y"
  by (induction rule: renv_corr.induct) (auto simp: binds_def split: if_splits)

lemma mutable_corresponding_types:
  assumes corr: "typ_corr md W Y" and mode: "mode_has_mutability' md"
  shows "\<exists>T B. W = typ_and (typ_bnd T) (mut_marker B) \<and>
      Y = typ_and (typ_bnd T) (mut_marker typ_bot)"
  using corr mutable_mode_no_functions[OF mode] mutable_mode_corr[OF mode]
  by (cases rule: typ_corr.cases) auto

lemma reference_location_types:
  assumes env: "renv_corr md g e" and bound: "binds w y e"
    and well: "ctx_ok g" and mode: "mode_has_mutability' md"
  shows "\<exists>T B. ctx_binds w (typ_and (typ_bnd T) (mut_marker B)) g \<and>
    ctx_binds y (typ_and (typ_bnd T) (mut_marker typ_bot)) g"
proof -
  obtain W Y h j where wr: "ctx_binds_k_after w v_ref W g h"
    and yl: "ctx_binds_k_after y v_loc Y h j" and corr: "typ_corr md W Y"
    using renv_corr_entry[OF env bound] by blast
  have w0: "ctx_binds w W g" by (rule ctx_after_bind[OF wr])
  have y0: "ctx_binds y Y g"
    by (rule ctx_after_bind[OF ctx_after_lift[OF wr yl well]])
  obtain T B where wt: "W = typ_and (typ_bnd T) (mut_marker B)"
    and yt: "Y = typ_and (typ_bnd T) (mut_marker typ_bot)"
    using mutable_corresponding_types[OF corr mode] by blast
  show ?thesis using w0[unfolded wt] y0[unfolded yt] by blast
qed

lemma location_has_reference_binding_type:
  assumes "renv_corr md g e" "binds w y e" "ctx_ok g" "mode_has_mutability' md"
    and binding: "ctx_binds w W g"
  shows "ty_var md g objctx_empty e y W"
proof -
  obtain T B where w: "ctx_binds w (typ_and (typ_bnd T) (mut_marker B)) g"
    and y: "ctx_binds y (typ_and (typ_bnd T) (mut_marker typ_bot)) g"
    using reference_location_types[OF assms(1-4)] by blast
  have eq: "W = typ_and (typ_bnd T) (mut_marker B)"
    by (rule ctx_binds_deterministic[OF binding w])
  have "subtyp md g objctx_empty e (mut_marker typ_bot) (mut_marker B)"
    by (rule marker_covariant) (simp add: subtyp_bot)
  then have upper: "subtyp md g objctx_empty e
      (typ_and (typ_bnd T) (mut_marker typ_bot)) (typ_and (typ_bnd T) (mut_marker B))"
    by (meson subtyp_and11 subtyp_and12 subtyp_and2 subtyp_trans)
  show ?thesis unfolding eq by (rule ty_var_sub[OF ty_var_var[OF y] upper])
qed



lemma open_avar_other:
  "avar_b k \<noteq> a \<Longrightarrow> open_rec_avar k x a = a"
  by (cases a) auto

lemma open_avar_commute:
  "j \<noteq> k \<Longrightarrow>
    open_rec_avar j x (open_rec_avar k y a) = open_rec_avar k y (open_rec_avar j x a)"
  by (cases a) auto

lemma open_typ_commute:
  "j \<noteq> k \<Longrightarrow>
    open_rec_typ j x (open_rec_typ k y T) = open_rec_typ k y (open_rec_typ j x T)"
  and open_dec_commute:
  "j \<noteq> k \<Longrightarrow>
    open_rec_dec j x (open_rec_dec k y D) = open_rec_dec k y (open_rec_dec j x D)"
  by (induction T and D arbitrary: j k and j k rule: typ.induct dec.induct)
     (auto simp: open_avar_commute)

lemma open_typ_raise:
  "j < k \<Longrightarrow> open_rec_typ j x (open_rec_typ k y T) = open_rec_typ k y (open_rec_typ j x T)"
  by (rule open_typ_commute) simp

lemmas q_nulary = tyq_typ_nulary[OF typ_nulary.intros(1)]
  tyq_typ_nulary[OF typ_nulary.intros(2)] tyq_typ_nulary[OF typ_nulary.intros(3)]
lemmas q_andor = tyq_typ_andor[OF typ_andor.intros(1)] tyq_typ_andor[OF typ_andor.intros(2)]
lemmas q_fun_rule = tyq_typ_fun
lemmas q_typ_rule = tyq_typ_typ
lemmas q_bnd_rule = tyq_typ_bnd
lemmas q_met_rule = tyq_typ_met

lemma tyq_typ_open:
  assumes "tyq_typ e S T"
  shows "tyq_typ e (open_rec_typ k x S) (open_rec_typ k x T)"
  using assms
proof (induction arbitrary: k rule: tyq_typ.induct)
  case tyq_typ_nulary
  then show ?case by (cases rule: typ_nulary.cases) (auto intro: q_nulary)
next
  case tyq_typ_andor
  then show ?case by (cases rule: typ_andor.cases) (auto intro: q_andor)
next
  case tyq_typ_fun
  then show ?case
    by (auto intro!: q_fun_rule simp: open_typ_raise[where j=0])
next
  case tyq_typ_typ
  then show ?case
    by (auto intro!: q_typ_rule simp: open_typ_raise[where j=0])
next
  case tyq_typ_bnd
  then show ?case
    by (auto intro!: q_bnd_rule simp: open_typ_raise[where j=0])
next
  case tyq_typ_met
  then show ?case
    by (auto intro!: q_met_rule simp: open_typ_raise[where j=0] open_typ_raise[where j="Suc 0"])
qed (auto intro: tyq_typ.intros)

lemma tyq_typ_normal_owner:
  "tyq_var e x y \<Longrightarrow>
   tyq_typ e (typ_sel (open_rec_avar k x a) (typ_label_normal l) u)
             (typ_sel (open_rec_avar k y a) (typ_label_normal l) u)"
  by (cases a) (auto intro: tyq_typ_sel tyq_typ_sel_normal)

lemma typ_indep_open_alias:
  assumes "typ_indep v T" and "tyq_var e x y"
  shows "v = avar_b k \<Longrightarrow> tyq_typ e (open_rec_typ k x T) (open_rec_typ k y T)"
  using assms
  by (induction arbitrary: k rule: typ_indep.induct)
     (auto intro: tyq_typ.intros q_nulary q_andor tyq_typ_open tyq_typ_normal_owner
       elim!: typ_nulary.cases simp: open_avar_other)

lemma incap_returns_selection:
  assumes "ty_incap md g go e S U"
  shows "U = typ_sel a l b \<Longrightarrow> mode_incap' md = mode_incap_nocap \<and>
    subtyp md g objctx_empty e typ_nocap U"
  using assms
  by (induction rule: ty_var_subtyp_ty_incap.inducts(3)) auto


lemma incap_via_equiv_nocap:
  "mode_incap' md = mode_incap_nocap \<Longrightarrow>
    subtyp md g objctx_empty e typ_nocap T \<Longrightarrow>
    tyq_typ e T U \<Longrightarrow> ty_incap md g objctx_empty e U U"
  by (meson subtyp_trans subtyp_tyq ty_incap_nocap)

lemma incap_and_parts:
  "ty_incap md g objctx_empty e (typ_and A B) (typ_and A B) \<Longrightarrow>
    (ty_incap md g objctx_empty e A A \<and> ty_incap md g objctx_empty e B B) \<or>
    (mode_incap' md = mode_incap_nocap \<and> subtyp md g objctx_empty e typ_nocap (typ_and A B))"
  by (erule ty_incap.cases) auto

lemma incap_or_parts:
  "ty_incap md g objctx_empty e (typ_or A B) (typ_or A B) \<Longrightarrow>
    (ty_incap md g objctx_empty e A A \<and> ty_incap md g objctx_empty e B B) \<or>
    (mode_incap' md = mode_incap_nocap \<and> subtyp md g objctx_empty e typ_nocap (typ_or A B))"
  by (erule ty_incap.cases) auto

lemma incap_fun_parts:
  "ty_incap md g objctx_empty e (typ_fun A B) (typ_fun A B) \<Longrightarrow>
    mode_has_fun' md \<or>
    (mode_incap' md = mode_incap_nocap \<and> subtyp md g objctx_empty e typ_nocap (typ_fun A B))"
  by (erule ty_incap.cases) auto

lemma incap_typ_parts:
  "ty_incap md g objctx_empty e (typ_rcd (dec_typ l A B)) (typ_rcd (dec_typ l A B)) \<Longrightarrow>
    (\<exists>a. l = typ_label_normal a) \<or>
    (mode_incap' md = mode_incap_nocap \<and> subtyp md g objctx_empty e typ_nocap (typ_rcd (dec_typ l A B)))"
  by (erule ty_incap.cases) auto

lemma incap_eq_preserved:
  "tyq_typ e T U \<Longrightarrow> ty_incap md g objctx_empty e T T \<Longrightarrow>
    ty_incap md g objctx_empty e U U"
proof (induction rule: tyq_typ.induct)
  case tyq_typ_andor
  then show ?case by (cases rule: typ_andor.cases)
    (meson q_andor incap_and_parts incap_or_parts incap_via_equiv_nocap ty_incap_and ty_incap_or)+
next
  case tyq_typ_fun
  then show ?case by (meson q_fun_rule incap_fun_parts incap_via_equiv_nocap ty_incap_fun)
next
  case (tyq_typ_typ e A A' B B' l)
  have eq: "tyq_typ e (typ_rcd (dec_typ l A B)) (typ_rcd (dec_typ l A' B'))"
    using tyq_typ_typ.IH by (intro q_typ_rule) blast+
  from tyq_typ_typ.prems have
    "(\<exists>a. l = typ_label_normal a) \<or>
     (mode_incap' md = mode_incap_nocap \<and> subtyp md g objctx_empty e typ_nocap (typ_rcd (dec_typ l A B)))"
    by (rule incap_typ_parts)
  then show ?case using eq by (auto intro: ty_incap_typ incap_via_equiv_nocap)
next
  case tyq_typ_sel_normal
  then show ?case by (meson incap_returns_selection incap_via_equiv_nocap tyq_typ.intros(6))
qed (auto intro: ty_incap_fld ty_incap_rec ty_incap_met)

lemmas var_rec_intro_rule = ty_rec_intro
lemmas var_rec_elim_rule = ty_rec_elim
lemmas var_and_rule = ty_var_and
lemmas var_sub_rule = ty_var_sub
lemmas var_mut_top_rule = ty_var_mut_top

lemma ty_var_alias:
  "ty_var md g go e x T \<Longrightarrow> tyq_var e x y \<Longrightarrow>
    (\<forall>U. ctx_binds x U g \<longrightarrow> ty_var md g objctx_empty e y U) \<Longrightarrow>
    ty_var md g objctx_empty e y T"
and "subtyp md g go e S T \<Longrightarrow> True"
and "ty_incap md g go e S T \<Longrightarrow> True"
proof (induction rule: ty_var_subtyp_ty_incap.inducts)
  case ty_var_var
  then show ?case by blast
next
  case (ty_rec_intro mode G E w U)
  have same: "tyq_typ E (open_rec_typ 0 w U) (open_rec_typ 0 y U)"
    using ty_rec_intro by (meson typ_indep_open_alias)
  have body: "ty_var mode G objctx_empty E y (open_rec_typ 0 y U)"
    using ty_rec_intro same by (meson var_sub_rule subtyp_tyq)
  show ?case using body same ty_rec_intro
    by (meson incap_eq_preserved var_rec_intro_rule)
next
  case (ty_rec_elim mode G E w U)
  have same: "tyq_typ E (open_rec_typ 0 y U) (open_rec_typ 0 w U)"
    using ty_rec_elim by (meson typ_indep_open_alias tyq_var_sym)
  show ?case using same ty_rec_elim by (meson subtyp_tyq var_rec_elim_rule var_sub_rule)
next
  case ty_var_and
  then show ?case by (meson var_and_rule)
next
  case ty_var_sub
  then show ?case by (meson var_sub_rule)
next
  case ty_var_mut_top
  then show ?case by (meson var_mut_top_rule)
qed auto

lemma location_has_reference_type:
  assumes "renv_corr md g e" "binds w y e" "ctx_ok g" "mode_has_mutability' md"
    and "ty_var md g objctx_empty e w T"
  shows "ty_var md g objctx_empty e y T"
proof (rule ty_var_alias[OF assms(5) tyq_var_binds[OF assms(2)]])
  show "\<forall>U. ctx_binds w U g \<longrightarrow> ty_var md g objctx_empty e y U"
    by (blast intro: location_has_reference_binding_type[OF assms(1-4)])
qed

lemma inert_binding_visible:
  "inert md g \<Longrightarrow> ctx_binds x T g \<Longrightarrow> ctx_vis g x"
  by (induction rule: inert.induct) (auto simp: ctx_binding_simps intro: ctx_vis.intros)

lemma term_variable_typing:
  assumes "ty_trm md g go e t T"
  shows "t = trm_var (avar_f x) \<Longrightarrow> ty_var md g objctx_empty e x T"
  using assms
  by (induction rule: ty_trm_ty_lit_ty_def_ty_defs.inducts(1)) (auto intro: ty_var_sub)

lemma reference_type_at_location:
  assumes env: "renv_corr md g e" "binds w y e" "ctx_ok g" "mode_has_mutability' md"
    and inert: "inert md g"
    and type_w: "ty_trm md g objctx_empty e (trm_var (avar_f w)) T"
  shows "ty_trm md g objctx_empty e (trm_var (avar_f y)) T"
proof -
  obtain R where y: "ctx_binds y R g"
    using reference_location_types[OF env] by blast
  have visible: "ctx_vis g y" by (rule inert_binding_visible[OF inert y])
  have v: "ty_var md g objctx_empty e y T"
    by (rule location_has_reference_type[OF env term_variable_typing[OF type_w refl]])
  show ?thesis by (rule ty_trm_var[OF _ v]) (use visible in simp)
qed

lemma read_bound_makes_field_mutable:
  assumes env: "renv_corr md g e" "binds w y e" "ctx_ok g" "mode_has_mutability' md" "inert md g"
    and field: "ty_trm md g objctx_empty e (trm_var (avar_f w)) (typ_rcd (dec_fld m S T))"
    and bound: "ty_capbnd md typ_refcap_mutability g objctx_empty e T U"
      "\<And>x. subtyp md g objctx_empty e (open_rec_typ 0 x U) typ_bot"
  shows "ty_trm md g objctx_empty e (trm_var (avar_f y))
    (typ_rcd (dec_fld m typ_bot (mut_marker typ_bot)))"
  by (rule mutable_field_from_cap_bound[OF reference_type_at_location[OF env field] bound])


fun field_decl_type where
  "field_decl_type l (dec_fld a S T) = (if l = a then Some T else None)"
| "field_decl_type l (dec_typ a S T) = None"
| "field_decl_type l (dec_met a S T U) = None"

fun field_record_type where
  "field_record_type l (typ_rcd d) = field_decl_type l d"
| "field_record_type l (typ_and t u) =
   (case field_record_type l u of None \<Rightarrow> field_record_type l t | Some T \<Rightarrow> Some T)"
| "field_record_type l t = None"

lemma field_decl_type_none:
  "dec_label D \<noteq> label_fld a \<Longrightarrow> field_decl_type a D = None"
  by (cases D) auto

lemma typed_definition_label:
  "ty_def md g go e d D \<Longrightarrow> dec_label D = def_label d"
  by (erule ty_def.cases) auto

lemma typed_field_definition:
  "ty_def md g go e (def_fld a (avar_f x)) D \<Longrightarrow>
    \<exists>T. D = dec_fld a T T \<and> ty_var md (ctx_obj g go) objctx_empty e x T"
  by (erule ty_def.cases) auto

lemma field_decl_type_unrelated:
  assumes typed: "ty_def md g go e d D" and different: "def_label d \<noteq> label_fld a"
  shows "field_decl_type a D = None"
proof (rule field_decl_type_none)
  show "dec_label D \<noteq> label_fld a" using typed_definition_label[OF typed] different by simp
qed

lemma typed_field_find_induct:
  "ty_trm md g go e t T \<Longrightarrow> True"
and "ty_lit md g go e l T \<Longrightarrow> True"
and "ty_def md g go e d D \<Longrightarrow> True"
and typed_field_find:
  "ty_defs md g go e ds T \<Longrightarrow> defs_has ds (def_fld a (avar_f x)) \<Longrightarrow>
    \<exists>S. field_record_type a T = Some S \<and> ty_var md (ctx_obj g go) objctx_empty e x S"
proof (induction rule: ty_trm_ty_lit_ty_def_ty_defs.inducts)
  case ty_defs_one
  then show ?case by (auto simp: defs_has_def split: if_splits dest: typed_field_definition)
next
  case ty_defs_cons
  then show ?case
    by (auto simp: defs_has_def split: if_splits dest: typed_field_definition
        field_decl_type_unrelated)
qed auto

lemma typed_field_shape:
  "ty_def md g go e (def_fld a v) D \<Longrightarrow> \<exists>U. D = dec_fld a U U"
  by (erule ty_def.cases) auto

lemma ty_defs_cons_inv:
  "ty_defs md g go e (defs_cons ds d) T \<Longrightarrow>
    (ds = defs_nil \<and> (\<exists>D. T = typ_rcd D \<and> ty_def md g go e d D)) \<or>
    (\<exists>S D. T = typ_and S (typ_rcd D) \<and> ty_defs md g go e ds S \<and>
       ty_def md g go e d D \<and> defs_hasnt ds (def_label d))"
  by (erule ty_defs.cases) auto

lemma defs_update_typing:
  assumes "defs_update ds a x ds'"
  shows "ty_defs md g go e ds T \<Longrightarrow> field_record_type a T = Some S \<Longrightarrow>
      ty_var md (ctx_obj g go) objctx_empty e x S \<Longrightarrow>
      (mode_visibility' md = mode_visibility_hide_method \<longrightarrow> ctx_vis (ctx_obj g go) x) \<Longrightarrow>
      ty_defs md g go e ds' T"
  using assms
proof (induction arbitrary: T rule: defs_update.induct)
  case (1 ds a v x)
  have alternatives:
    "(ds = defs_nil \<and> (\<exists>D. T = typ_rcd D \<and> ty_def md g go e (def_fld a v) D)) \<or>
     (\<exists>U D. T = typ_and U (typ_rcd D) \<and> ty_defs md g go e ds U \<and>
       ty_def md g go e (def_fld a v) D \<and> defs_hasnt ds (label_fld a))"
    using ty_defs_cons_inv[OF "1.prems"(1)] by simp
  have new: "ty_def md g go e (def_fld a (avar_f x)) (dec_fld a S S)"
    using "1.prems"(3,4) by (simp add: ty_def_fld)
  from alternatives show ?case
  proof
    assume "ds = defs_nil \<and> (\<exists>D. T = typ_rcd D \<and> ty_def md g go e (def_fld a v) D)"
    then obtain D where nil: "ds = defs_nil" and t: "T = typ_rcd D"
      and typed: "ty_def md g go e (def_fld a v) D" by blast
    obtain R where declared: "D = dec_fld a R R"
      using typed_field_shape[OF typed] by blast
    have r: "R = S" using "1.prems"(2) t declared by simp
    have "ty_defs md g go e (defs_cons defs_nil (def_fld a (avar_f x))) (typ_rcd (dec_fld a S S))"
      by (rule ty_defs_one[OF new])
    then show ?thesis using nil t declared r by simp
  next
    assume "\<exists>U D. T = typ_and U (typ_rcd D) \<and> ty_defs md g go e ds U \<and>
       ty_def md g go e (def_fld a v) D \<and> defs_hasnt ds (label_fld a)"
    then obtain U D where t: "T = typ_and U (typ_rcd D)" and inner: "ty_defs md g go e ds U"
      and typed: "ty_def md g go e (def_fld a v) D" and fresh: "defs_hasnt ds (label_fld a)" by blast
    obtain R where declared: "D = dec_fld a R R"
      using typed_field_shape[OF typed] by blast
    have r: "R = S" using "1.prems"(2) t declared by simp
    have "ty_defs md g go e (defs_cons ds (def_fld a (avar_f x))) (typ_and U (typ_rcd (dec_fld a S S)))"
      by (rule ty_defs_cons[OF inner new]) (use fresh in simp)
    then show ?thesis using t declared r by simp
  qed
next
  case (2 ds a x ds' d)
  have nonempty: "ds \<noteq> defs_nil" using "2.hyps"(1) by (auto elim: defs_update.cases)
  have alternatives:
    "(ds = defs_nil \<and> (\<exists>D. T = typ_rcd D \<and> ty_def md g go e d D)) \<or>
     (\<exists>U D. T = typ_and U (typ_rcd D) \<and> ty_defs md g go e ds U \<and>
       ty_def md g go e d D \<and> defs_hasnt ds (def_label d))"
    using "2.prems"(1) by (rule ty_defs_cons_inv)
  then obtain U D where eq: "T = typ_and U (typ_rcd D)" and old: "ty_defs md g go e ds U"
    and head: "ty_def md g go e d D" and fresh: "defs_hasnt ds (def_label d)"
    using nonempty by blast
  have neq: "dec_label D \<noteq> label_fld a"
    using "2.hyps" typed_definition_label[OF head] by simp
  then have get: "field_record_type a U = Some S"
    using "2.prems"(2) eq by (simp add: field_decl_type_none)
  have tail: "ty_defs md g go e ds' U" by (rule "2.IH"[OF old get "2.prems"(3,4)])
  have fresh': "defs_hasnt ds' (def_label d)"
    using fresh defs_update_get[OF "2.hyps"(1), of "def_label d"] "2.hyps"
    by (simp add: defs_hasnt_def)
  show ?case unfolding eq by (rule ty_defs_cons[OF tail head fresh'])
qed




type_synonym member_types = "var \<Rightarrow> typ_label \<Rightarrow> (typ \<times> typ) option"

datatype observation =
    obs_raw "typ set"
  | obs_field fld_label "typ option"
  | obs_member typ_label var "(typ \<times> typ) option" observation
  | obs_rec var observation

fun eval_step :: "member_types \<Rightarrow> (typ \<Rightarrow> bool) \<Rightarrow>
    (typ \<Rightarrow> bool) \<Rightarrow> typ \<Rightarrow> bool" where
  "eval_step B A k (typ_and T U) = (k T \<and> k U)"
| "eval_step B A k (typ_or T U) = (k T \<or> k U)"
| "eval_step B A k (typ_sel (avar_f x) l (avar_f y)) =
    (case B x l of None \<Rightarrow> A (typ_sel (avar_f x) l (avar_f y))
      | Some (S,T) \<Rightarrow> k (open_rec_typ 0 y T))"
| "eval_step B A k T = A T"

lemma eval_step_mono: "mono (eval_step B A)"
proof (rule monoI, rule le_funI)
  fix f k :: "typ \<Rightarrow> bool" and T :: "typ"
  assume "f \<le> k"
  then show "eval_step B A f T \<le> eval_step B A k T"
    by (induction B A f T rule: eval_step.induct)
      (auto simp: le_fun_def split: option.splits prod.splits)
qed

definition observe_atoms where
  "observe_atoms B A = lfp (eval_step B A)"

lemma observe_atoms_unfold:
  "observe_atoms B A T = eval_step B A (observe_atoms B A) T"
  unfolding observe_atoms_def by (rule fun_cong[OF lfp_unfold[OF eval_step_mono]])

fun field_atoms where
  "field_atoms md g e a actual (typ_rcd (dec_fld b S T)) =
    (a \<noteq> b \<or> (\<exists>U. actual = Some U \<and> subtyp md g objctx_empty e S U \<and>
         subtyp md g objctx_empty e U T))"
| "field_atoms md g e a actual typ_bot = False"
| "field_atoms md g e a actual typ_nocap = False"
| "field_atoms md g e a actual T = True"

fun member_atoms where
  "member_atoms md l v actual k (typ_rcd (dec_typ l' S T)) =
    (l \<noteq> l' \<or> (\<exists>A B. actual = Some (A,B) \<and>
       (k (open_rec_typ 0 v S) \<longrightarrow> k (open_rec_typ 0 v A)) \<and>
       (k (open_rec_typ 0 v B) \<longrightarrow> k (open_rec_typ 0 v T))))"
| "member_atoms md l v actual k typ_bot = False"
| "member_atoms md l v actual k typ_nocap =
    (case l of typ_label_normal _ \<Rightarrow> False
      | typ_label_refcap _ \<Rightarrow>
        mode_top_nm' md \<noteq> mode_top_nm_complement \<or>
        (case actual of None \<Rightarrow> True | Some (A,B) \<Rightarrow> k (open_rec_typ 0 v B)))"
| "member_atoms md l v actual k T = True"

fun rec_atoms where
  "rec_atoms x k (typ_bnd T) = k (open_rec_typ 0 x T)"
| "rec_atoms x k typ_bot = False"
| "rec_atoms x k typ_nocap = False"
| "rec_atoms x k T = True"

primrec observe where
  "observe md g e B (obs_raw F) = (\<lambda>T. T \<in> F)"
| "observe md g e B (obs_field a actual) = observe_atoms B (field_atoms md g e a actual)"
| "observe md g e B (obs_member l v actual obs) =
    observe_atoms B (member_atoms md l v actual (observe md g e B obs))"
| "observe md g e B (obs_rec x obs) =
    observe_atoms B (rec_atoms x (observe md g e B obs))"

definition raw_observation where
  "raw_observation md g e F = (typ_top \<in> F \<and> typ_bot \<notin> F \<and>
    (\<forall>S T. S \<in> F \<longrightarrow> subtyp md g objctx_empty e S T \<longrightarrow> T \<in> F) \<and>
    (\<forall>S T. typ_and S T \<in> F \<longleftrightarrow> S \<in> F \<and> T \<in> F) \<and>
    (\<forall>S T. typ_or S T \<in> F \<longleftrightarrow> S \<in> F \<or> T \<in> F))"

primrec valid_observation where
  "valid_observation md g e (obs_raw F) = raw_observation md g e F"
| "valid_observation md g e (obs_field a actual) = True"
| "valid_observation md g e (obs_member l v actual obs) = (valid_observation md g e obs \<and>
    (case l of typ_label_normal a \<Rightarrow> True | typ_label_refcap c \<Rightarrow> actual \<noteq> None))"
| "valid_observation md g e (obs_rec x obs) = valid_observation md g e obs"

lemma refcap_label_unique [simp]: "l \<noteq> typ_refcap_mutability \<longleftrightarrow> False"
  by (cases l) simp

lemma observe_top [simp]:
  "valid_observation md g e obs \<Longrightarrow> observe md g e B obs typ_top"
  by (cases obs) (auto simp: raw_observation_def observe_atoms_unfold)

lemma observe_bot [simp]:
  "valid_observation md g e obs \<Longrightarrow> \<not> observe md g e B obs typ_bot"
  by (cases obs) (auto simp: raw_observation_def observe_atoms_unfold)

lemma observe_and [simp]:
  "valid_observation md g e obs \<Longrightarrow>
    observe md g e B obs (typ_and S T) =
    (observe md g e B obs S \<and> observe md g e B obs T)"
  by (cases obs) (auto simp: raw_observation_def observe_atoms_unfold)

lemma observe_or [simp]:
  "valid_observation md g e obs \<Longrightarrow>
    observe md g e B obs (typ_or S T) =
    (observe md g e B obs S \<or> observe md g e B obs T)"
  by (cases obs) (auto simp: raw_observation_def observe_atoms_unfold)

lemma observe_fld [simp]:
  "observe md g e B obs (typ_rcd (dec_fld a S T)) =
    (case obs of obs_raw F \<Rightarrow> typ_rcd (dec_fld a S T) \<in> F
      | obs_field b actual \<Rightarrow> field_atoms md g e b actual (typ_rcd (dec_fld a S T))
      | _ \<Rightarrow> True)"
  by (cases obs) (simp_all add: observe_atoms_unfold)

lemma observe_typ [simp]:
  "observe md g e B obs (typ_rcd (dec_typ l S T)) =
    (case obs of obs_raw F \<Rightarrow> typ_rcd (dec_typ l S T) \<in> F
      | obs_member b v actual tail \<Rightarrow>
        member_atoms md b v actual (observe md g e B tail) (typ_rcd (dec_typ l S T))
      | _ \<Rightarrow> True)"
  by (cases obs) (simp_all add: observe_atoms_unfold)

lemma observe_rec [simp]:
  "observe md g e B obs (typ_bnd T) =
    (case obs of obs_raw F \<Rightarrow> typ_bnd T \<in> F
      | obs_rec x tail \<Rightarrow> observe md g e B tail (open_rec_typ 0 x T)
      | _ \<Rightarrow> True)"
  by (cases obs) (simp_all add: observe_atoms_unfold)

lemma observe_fun [simp]:
  "observe md g e B obs (typ_fun S T) =
    (case obs of obs_raw F \<Rightarrow> typ_fun S T \<in> F | _ \<Rightarrow> True)"
  by (cases obs) (simp_all add: observe_atoms_unfold)

lemma observe_met [simp]:
  "observe md g e B obs (typ_rcd (dec_met l S T U)) =
    (case obs of obs_raw F \<Rightarrow> typ_rcd (dec_met l S T U) \<in> F | _ \<Rightarrow> True)"
  by (cases obs) (simp_all add: observe_atoms_unfold)

lemma observe_nocap [simp]:
  "observe md g e B obs typ_nocap =
    (case obs of obs_raw F \<Rightarrow> typ_nocap \<in> F
      | obs_member b v actual tail \<Rightarrow> member_atoms md b v actual (observe md g e B tail) typ_nocap
      | _ \<Rightarrow> False)"
  by (cases obs) (simp_all add: observe_atoms_unfold)

lemma observe_sel:
  assumes "B x l = Some (A,C)" "\<And>F. obs \<noteq> obs_raw F"
  shows "observe md g e B obs (typ_sel (avar_f x) l (avar_f y)) =
    observe md g e B obs (open_rec_typ 0 y C)"
  using assms by (cases obs) (auto simp: observe_atoms_unfold)

lemma raw_subtyp_observed:
  "valid_observation md g e (obs_raw F) \<Longrightarrow>
    subtyp md g objctx_empty e S T \<Longrightarrow>
    observe md g e B (obs_raw F) S \<Longrightarrow> observe md g e B (obs_raw F) T"
  by (simp add: raw_observation_def)

lemma tyq_symmetry:
  "tyq_typ e S T \<Longrightarrow> tyq_typ e T S"
  by (induction rule: tyq_typ.induct) (meson tyq_typ.intros tyq_var_sym)+

lemma raw_tyq:
  assumes "valid_observation md g e (obs_raw F)" "tyq_typ e S T"
  shows "(S \<in> F) = (T \<in> F)"
  using assms unfolding valid_observation.simps(1) raw_observation_def by (meson subtyp_tyq tyq_symmetry)

definition members_agree_on_aliases where
  "members_agree_on_aliases B e =
    (\<forall>x y l. tyq_var e x y \<longrightarrow> B x (typ_label_normal l) = B y (typ_label_normal l))"

declare observe.simps(2-4)[simp del]

lemma field_atoms_tyq:
  assumes "tyq_typ e S S'" "tyq_typ e T T'"
  shows "field_atoms md g e a actual (typ_rcd (dec_fld b S T)) =
     field_atoms md g e a actual (typ_rcd (dec_fld b S' T'))"
  using assms
  by auto (meson subtyp_trans subtyp_tyq tyq_symmetry)+

type_synonym field_types = "var \<Rightarrow> fld_label \<Rightarrow> typ option"

inductive observations_for where
  "observations_for md g e F B x (obs_field l (F x l))"
| "valid_observation md g e obs \<Longrightarrow>
    observations_for md g e F B x (obs_member l v (B x l) obs)"
| "observations_for md g e F B x obs \<Longrightarrow>
    observations_for md g e F B x (obs_rec x obs)"

definition observed_type where
  "observed_type md g e F B x T =
    (\<forall>obs. observations_for md g e F B x obs \<longrightarrow> observe md g e B obs T)"

definition assignment_valid where
  "assignment_valid md g e F B =
    ((\<forall>S T obs. tyq_typ e S T \<longrightarrow> valid_observation md g e obs \<longrightarrow>
        observe md g e B obs S = observe md g e B obs T) \<and>
    (\<forall>x S T l. B x l = Some (S,T) \<longrightarrow> S = typ_bot \<or> S = T) \<and>
    (\<forall>x l. B x (typ_label_refcap l) \<noteq> None) \<and>
    (\<forall>x T. ctx_binds x T g \<longrightarrow> observed_type md g e F B x T))"

lemma obs_for_valid:
  "observations_for md g e F B x obs \<Longrightarrow> assignment_valid md g e F B \<Longrightarrow>
    valid_observation md g e obs"
  by (induction rule: observations_for.induct)
    (auto simp: assignment_valid_def split: typ_label.splits)

lemma obs_for_not_raw:
  "observations_for md g e F B x obs \<Longrightarrow> obs \<noteq> obs_raw R"
  by (erule observations_for.cases) simp_all

lemma observed_type_rec_intro:
  assumes "observed_type md g e F B x (open_rec_typ 0 x T)"
  shows "observed_type md g e F B x (typ_bnd T)"
  unfolding observed_type_def
proof (intro allI impI)
  fix obs
  assume "observations_for md g e F B x obs"
  then show "observe md g e B obs (typ_bnd T)"
    using assms unfolding observed_type_def by (cases rule: observations_for.cases) auto
qed

lemma observed_type_rec_elim:
  assumes "observed_type md g e F B x (typ_bnd T)"
  shows "observed_type md g e F B x (open_rec_typ 0 x T)"
  unfolding observed_type_def
proof (intro allI impI)
  fix obs
  assume "observations_for md g e F B x obs"
  then have "observations_for md g e F B x (obs_rec x obs)" by (rule observations_for.intros(3))
  then have "observe md g e B (obs_rec x obs) (typ_bnd T)"
    using assms unfolding observed_type_def by blast
  then show "observe md g e B obs (open_rec_typ 0 x T)" by simp
qed

lemma observed_type_member:
  assumes "observed_type md g e F B x (typ_rcd (dec_typ l S T))" "valid_observation md g e obs"
  shows "\<exists>A C. B x l = Some (A,C) \<and>
    (observe md g e B obs (open_rec_typ 0 y S) \<longrightarrow>
      observe md g e B obs (open_rec_typ 0 y A)) \<and>
    (observe md g e B obs (open_rec_typ 0 y C) \<longrightarrow>
      observe md g e B obs (open_rec_typ 0 y T))"
proof -
  have "observations_for md g e F B x (obs_member l y (B x l) obs)"
    by (rule observations_for.intros(2)[OF assms(2)])
  then have "observe md g e B (obs_member l y (B x l) obs) (typ_rcd (dec_typ l S T))"
    using assms(1) unfolding observed_type_def by blast
  then show ?thesis by simp
qed

lemma observed_type_mut_top:
  assumes model: "assignment_valid md g e F B"
  shows "observed_type md g e F B x (mut_marker typ_top)"
  unfolding observed_type_def
proof (intro allI impI)
  fix obs
  assume p: "observations_for md g e F B x obs"
  have "valid_observation md g e obs" by (rule obs_for_valid[OF p model])
  with obs_for_not_raw[OF p] show "observe md g e B obs (mut_marker typ_top)"
    by (cases obs) (auto split: option.splits prod.splits)
qed

lemma observe_selection_lower:
  assumes "assignment_valid md g e F B"
    and "observed_type md g e F B x (typ_rcd (dec_typ l S T))"
    and "valid_observation md g e obs" "\<And>R. obs \<noteq> obs_raw R"
    and "observe md g e B obs (open_rec_typ 0 y S)"
  shows "observe md g e B obs (typ_sel (avar_f x) l (avar_f y))"
proof -
  obtain A C where b: "B x l = Some (A,C)" and
    "observe md g e B obs (open_rec_typ 0 y S) \<longrightarrow> observe md g e B obs (open_rec_typ 0 y A)"
    using observed_type_member[OF assms(2,3), of y] by blast
  then have "observe md g e B obs (open_rec_typ 0 y A)" using assms(5) by blast
  moreover have "A = typ_bot \<or> A = C" using assms(1) b unfolding assignment_valid_def by blast
  ultimately have "observe md g e B obs (open_rec_typ 0 y C)"
    using assms(3) by auto
  moreover have eq: "observe md g e B obs (typ_sel (avar_f x) l (avar_f y)) =
    observe md g e B obs (open_rec_typ 0 y C)"
    by (rule observe_sel[where A=A], rule b, rule assms(4))
  ultimately show ?thesis by simp
qed

lemma observe_selection_upper:
  assumes "observed_type md g e F B x (typ_rcd (dec_typ l S T))"
    and "valid_observation md g e obs" "\<And>R. obs \<noteq> obs_raw R"
    and "observe md g e B obs (typ_sel (avar_f x) l (avar_f y))"
  shows "observe md g e B obs (open_rec_typ 0 y T)"
proof -
  obtain A C where b: "B x l = Some (A,C)" and
    high: "observe md g e B obs (open_rec_typ 0 y C) \<longrightarrow> observe md g e B obs (open_rec_typ 0 y T)"
    using observed_type_member[OF assms(1,2), of y] by blast
  have eq: "observe md g e B obs (typ_sel (avar_f x) l (avar_f y)) =
    observe md g e B obs (open_rec_typ 0 y C)"
    by (rule observe_sel[where A=A], rule b, rule assms(3))
  from high assms(4) show ?thesis by (simp add: eq)
qed

lemmas observed_rule_subtyp_fld = subtyp_fld
lemmas observed_rule_subtyp_typ = subtyp_typ
lemmas observed_rule_subtyp_sel2 = subtyp_sel2
lemmas observed_rule_subtyp_sel1 = subtyp_sel1
lemmas observed_rule_subtyp_fun = subtyp_fun
lemmas observed_rule_subtyp_met = subtyp_met
lemmas observed_rule_subtyp_tyq = subtyp_tyq
lemmas observed_rule_subtyp_typ_and = subtyp_typ_and
lemmas observed_rule_subtyp_nocap_bnd = subtyp_nocap_bnd
lemmas observed_rule_subtyp_nocap_typ = subtyp_nocap_typ
lemmas observed_rule_subtyp_nocap_fld = subtyp_nocap_fld
lemmas observed_rule_subtyp_nocap_met = subtyp_nocap_met
lemmas observed_rule_subtyp_nocap_fun = subtyp_nocap_fun
lemmas observed_rule_subtyp_nocap_mut_top_boundless = subtyp_nocap_mut_top_boundless
lemmas observed_rule_subtyp_nocap_mut_top_complement = subtyp_nocap_mut_top_complement
lemmas observed_rule_subtyp_nocap_mut_bot = subtyp_nocap_mut_bot
lemmas observed_rule_subtyp_mut_top = subtyp_mut_top


lemma observed_type_and:
  assumes m: "assignment_valid md g e F B"
    and s: "observed_type md g e F B x S"
    and t: "observed_type md g e F B x T"
  shows "observed_type md g e F B x (typ_and S T)"
  unfolding observed_type_def
proof (intro allI impI)
  fix obs
  assume of_x: "observations_for md g e F B x obs"
  have v: "valid_observation md g e obs" by (rule obs_for_valid[OF of_x m])
  have "observe md g e B obs S" "observe md g e B obs T"
    using s t of_x unfolding observed_type_def by blast+
  then show "observe md g e B obs (typ_and S T)" using v by simp
qed

lemmas raw_observed_member = raw_subtyp_observed[unfolded valid_observation.simps(1) observe.simps(1)]

lemma variable_typing_observed:
  "ty_var md g go e x T \<Longrightarrow> assignment_valid md g e F B \<Longrightarrow>
    observed_type md g e F B x T"
and subtyping_preserves_observations:
  "subtyp md g go e S T \<Longrightarrow> assignment_valid md g e F B \<Longrightarrow>
    \<forall>obs. valid_observation md g e obs \<longrightarrow>
      observe md g e B obs S \<longrightarrow> observe md g e B obs T"
and "ty_incap md g go e S T \<Longrightarrow> True"
proof (induction rule: ty_var_subtyp_ty_incap.inducts)
  case ty_var_var
  then show ?case by (simp add: assignment_valid_def)
next
  case ty_rec_intro
  then show ?case by (blast intro: observed_type_rec_intro)
next
  case ty_rec_elim
  then show ?case by (blast intro: observed_type_rec_elim)
next
  case ty_var_and
  then show ?case by (meson observed_type_and)
next
  case ty_var_sub
  then show ?case unfolding observed_type_def by (blast intro: obs_for_valid)
next
  case ty_var_mut_top
  then show ?case by (blast intro: observed_type_mut_top)
next
  case subtyp_fld
  then show ?case
    by (intro allI impI; rename_tac obs; case_tac obs;
      auto intro: observed_rule_subtyp_fld subtyp_trans; metis raw_observed_member observed_rule_subtyp_fld)
next
  case subtyp_typ
  then show ?case
    by (intro allI impI; rename_tac obs; case_tac obs;
      auto intro: observed_rule_subtyp_typ; metis raw_observed_member observed_rule_subtyp_typ)
next
  case subtyp_sel2
  then show ?case
    by (intro allI impI) (rename_tac obs, case_tac obs;
      auto simp only: observation.distinct intro: observe_selection_lower
      raw_subtyp_observed observed_rule_subtyp_sel2)
next
  case subtyp_sel1
  then show ?case
    by (intro allI impI) (rename_tac obs, case_tac obs;
      auto simp only: observation.distinct intro: observe_selection_upper
      raw_subtyp_observed observed_rule_subtyp_sel1)
next
  case subtyp_fun
  then show ?case by (intro allI impI; rename_tac obs; case_tac obs;
    auto intro: observed_rule_subtyp_fun; metis raw_observed_member observed_rule_subtyp_fun)
next
  case subtyp_met
  then show ?case
    apply (intro allI impI)
    apply (rename_tac obs, case_tac obs)
    apply (simp_all only: observe_met observation.case valid_observation.simps(1))
    apply (erule (1) raw_observed_member[rotated 2])
    apply (rule observed_rule_subtyp_met)
    by blast+
next
  case subtyp_tyq
  then show ?case by (auto simp: assignment_valid_def)
next
  case subtyp_typ_and
  then show ?case by (intro allI impI; rename_tac obs; case_tac obs;
    auto intro: observed_rule_subtyp_typ_and; metis raw_observed_member observed_rule_subtyp_typ_and)
next
  case subtyp_nocap_bnd
  then show ?case by (intro allI impI; rename_tac obs; case_tac obs;
    auto intro: observed_rule_subtyp_nocap_bnd; metis raw_observed_member observed_rule_subtyp_nocap_bnd)
next
  case subtyp_nocap_typ
  then show ?case by (intro allI impI; rename_tac obs; case_tac obs;
    auto intro: observed_rule_subtyp_nocap_typ split: typ_label.splits; metis raw_observed_member observed_rule_subtyp_nocap_typ)
next
  case subtyp_nocap_fld
  then show ?case by (intro allI impI; rename_tac obs; case_tac obs;
    auto intro: observed_rule_subtyp_nocap_fld; metis raw_observed_member observed_rule_subtyp_nocap_fld)
next
  case subtyp_nocap_met
  then show ?case by (intro allI impI; rename_tac obs; case_tac obs;
    auto intro: observed_rule_subtyp_nocap_met; metis raw_observed_member observed_rule_subtyp_nocap_met)
next
  case subtyp_nocap_fun
  then show ?case by (intro allI impI; rename_tac obs; case_tac obs;
    auto intro: observed_rule_subtyp_nocap_fun; metis raw_observed_member observed_rule_subtyp_nocap_fun)
next
  case subtyp_nocap_mut_top_boundless
  then show ?case by (intro allI impI; rename_tac obs; case_tac obs;
    auto intro: observed_rule_subtyp_nocap_mut_top_boundless split: typ_label.splits; metis raw_observed_member observed_rule_subtyp_nocap_mut_top_boundless)
next
  case subtyp_nocap_mut_top_complement
  then show ?case by (intro allI impI; rename_tac obs; case_tac obs;
    auto intro: observed_rule_subtyp_nocap_mut_top_complement
      split: typ_label.splits option.splits prod.splits; metis raw_observed_member observed_rule_subtyp_nocap_mut_top_complement)
next
  case subtyp_nocap_mut_bot
  then show ?case
    apply (intro allI impI)
    apply (rename_tac obs, case_tac obs)
    apply (simp only: observe.simps(1) valid_observation.simps(1))
    apply (erule (1) raw_observed_member[rotated 2])
    apply (rule observed_rule_subtyp_nocap_mut_bot)
    apply assumption
    by (auto split: typ_label.splits option.splits prod.splits)
next
  case subtyp_mut_top
  then show ?case by (intro allI impI; rename_tac obs; case_tac obs;
    auto intro: observed_rule_subtyp_mut_top
      split: typ_label.splits option.splits prod.splits; metis raw_observed_member observed_rule_subtyp_mut_top)
qed auto


abbreviation rd_sub where
  "rd_sub md g e S T \<equiv> subtyp md g objctx_empty e S T"

lemma rd_and_mono:
  "rd_sub md g e A C \<Longrightarrow> rd_sub md g e B D \<Longrightarrow>
    rd_sub md g e (typ_and A B) (typ_and C D)"
  by (meson subtyp_and11 subtyp_and12 subtyp_and2 subtyp_trans)

definition rd_filter where
  "rd_filter md g e F = (typ_top \<in> F \<and>
     (\<forall>S T. S \<in> F \<longrightarrow> rd_sub md g e S T \<longrightarrow> T \<in> F) \<and>
     (\<forall>S T. S \<in> F \<longrightarrow> T \<in> F \<longrightarrow> typ_and S T \<in> F))"

lemma rd_filter_top: "rd_filter md g e F \<Longrightarrow> typ_top \<in> F"
  by (simp add: rd_filter_def)

lemma rd_filter_upper:
  "rd_filter md g e F \<Longrightarrow> S \<in> F \<Longrightarrow> rd_sub md g e S T \<Longrightarrow> T \<in> F"
  by (auto simp: rd_filter_def)

lemma rd_filter_meet:
  "rd_filter md g e F \<Longrightarrow> S \<in> F \<Longrightarrow> T \<in> F \<Longrightarrow> typ_and S T \<in> F"
  by (auto simp: rd_filter_def)

definition rd_principal_extension where
  "rd_principal_extension md g e F A = {T. \<exists>S\<in>F. rd_sub md g e (typ_and S A) T}"

lemma rd_principal_extension_filter:
  assumes "rd_filter md g e F"
  shows "rd_filter md g e (rd_principal_extension md g e F A)"
proof -
  let ?P = "rd_principal_extension md g e F A"
  have top: "typ_top \<in> ?P"
    unfolding rd_principal_extension_def
    by (rule CollectI, rule bexI[of _ typ_top], rule subtyp_top, rule rd_filter_top[OF assms])
  have upper: "T \<in> ?P" if "S \<in> ?P" and st: "rd_sub md g e S T" for S T
  proof -
    have "\<exists>D\<in>F. rd_sub md g e (typ_and D A) S"
      using that(1) unfolding rd_principal_extension_def by simp
    then obtain D where d: "D \<in> F" "rd_sub md g e (typ_and D A) S" by blast
    show ?thesis unfolding rd_principal_extension_def
      by (rule CollectI, rule bexI[of _ D], rule subtyp_trans[OF d(2) st], rule d(1))
  qed
  have meet: "typ_and S T \<in> ?P" if "S \<in> ?P" "T \<in> ?P" for S T
  proof -
    have "\<exists>D\<in>F. rd_sub md g e (typ_and D A) S"
      and "\<exists>E\<in>F. rd_sub md g e (typ_and E A) T"
      using that unfolding rd_principal_extension_def by simp_all
    then obtain D E where d: "D \<in> F" "rd_sub md g e (typ_and D A) S"
      and e: "E \<in> F" "rd_sub md g e (typ_and E A) T"
      by blast
    let ?B = "typ_and D E"
    have a_first: "rd_sub md g e (typ_and ?B A) (typ_and D A)"
      by (rule rd_and_mono[OF subtyp_and11 subtyp_refl])
    have a_second: "rd_sub md g e (typ_and ?B A) (typ_and E A)"
      by (rule rd_and_mono[OF subtyp_and12 subtyp_refl])
    have "rd_sub md g e (typ_and ?B A) (typ_and S T)"
      by (rule subtyp_and2[OF subtyp_trans[OF a_first d(2)] subtyp_trans[OF a_second e(2)]])
    then show ?thesis using rd_filter_meet[OF assms d(1) e(1)]
      unfolding rd_principal_extension_def by blast
  qed
  show ?thesis using top upper meet by (auto simp: rd_filter_def)
qed

lemma rd_principal_extension_contains:
  "F \<subseteq> rd_principal_extension md g e F A"
  unfolding rd_principal_extension_def using subtyp_and11 by blast

lemma rd_principal_extension_principal:
  "rd_filter md g e F \<Longrightarrow> A \<in> rd_principal_extension md g e F A"
  unfolding rd_principal_extension_def using rd_filter_top subtyp_and12 by blast

lemma rd_prime_filter_separation:
  assumes separated: "\<not> rd_sub md g e S T"
  obtains F where "rd_filter md g e F" "S \<in> F" "T \<notin> F"
    "\<And>A B. typ_or A B \<in> F \<Longrightarrow> A \<in> F \<or> B \<in> F"
proof -
  let ?Filters = "{F. rd_filter md g e F \<and> S \<in> F \<and> T \<notin> F}"
  let ?initial = "{U. rd_sub md g e S U}"
  have "rd_filter md g e ?initial"
    unfolding rd_filter_def by (auto intro: subtyp_top subtyp_and2 subtyp_trans)
  then have initial: "?initial \<in> ?Filters" using separated subtyp_refl by blast
  have chains: "\<forall>C\<in>chains ?Filters. \<exists>U\<in>?Filters. \<forall>X\<in>C. X \<subseteq> U"
  proof
    fix C
    assume c: "C \<in> chains ?Filters"
    have cvalid: "X \<in> C \<Longrightarrow> rd_filter md g e X \<and> S \<in> X \<and> T \<notin> X" for X
      using chainsD2[OF c] by blast
    show "\<exists>U\<in>?Filters. \<forall>X\<in>C. X \<subseteq> U"
    proof (cases "C = {}")
      case True
      then show ?thesis using initial by blast
    next
      case False
      then obtain X where x: "X \<in> C" by blast
      let ?U = "\<Union>C"
      have top: "typ_top \<in> ?U" using cvalid[OF x] x rd_filter_top by blast
      have start: "S \<in> ?U" using cvalid[OF x] x by blast
      have avoid: "T \<notin> ?U" using cvalid by blast
      have upper: "A \<in> ?U \<Longrightarrow> rd_sub md g e A B \<Longrightarrow> B \<in> ?U" for A B
        using cvalid by (meson UnionE UnionI rd_filter_upper)
      have both: "typ_and A B \<in> ?U" if "A \<in> ?U" "B \<in> ?U" for A B
      proof -
        have "\<exists>X\<in>C. A \<in> X" and "\<exists>Y\<in>C. B \<in> Y" using that by auto
        then obtain X Y where xs: "X \<in> C" "A \<in> X" and ys: "Y \<in> C" "B \<in> Y" by blast
        obtain Z where "Z \<in> C" "A \<in> Z" "B \<in> Z"
          using chainsD[OF c xs(1) ys(1)] xs ys by blast
        then show ?thesis using cvalid by (meson UnionI rd_filter_meet)
      qed
      have "rd_filter md g e ?U" using top upper both unfolding rd_filter_def by blast
      then show ?thesis using start avoid by blast
    qed
  qed
  obtain F where f: "rd_filter md g e F" and start: "S \<in> F" and avoid: "T \<notin> F"
    and maximal: "\<And>X. X \<in> ?Filters \<Longrightarrow> F \<subseteq> X \<Longrightarrow> X = F"
    using Zorn_Lemma2[OF chains] by blast
  have fails: "\<exists>D\<in>F. rd_sub md g e (typ_and D A) T" if missing: "A \<notin> F" for A
  proof -
    let ?E = "rd_principal_extension md g e F A"
    have ef: "rd_filter md g e ?E" by (rule rd_principal_extension_filter[OF f])
    have inc: "F \<subseteq> ?E" by (rule rd_principal_extension_contains)
    then have "S \<in> ?E" using start by blast
    moreover have "A \<in> ?E" by (rule rd_principal_extension_principal[OF f])
    ultimately have "T \<in> ?E" using maximal inc ef missing by blast
    then show ?thesis unfolding rd_principal_extension_def by simp
  qed
  have prime: "A \<in> F \<or> B \<in> F" if branch: "typ_or A B \<in> F" for A B
  proof (rule ccontr)
    assume "\<not> (A \<in> F \<or> B \<in> F)"
    then obtain D E
      where d: "D \<in> F" "rd_sub md g e (typ_and D A) T"
        and e: "E \<in> F" "rd_sub md g e (typ_and E B) T"
      using fails by blast
    let ?I = "typ_and D E"
    let ?C = "typ_and ?I (typ_or A B)"
    have "rd_sub md g e ?C (typ_or (typ_and ?I A) (typ_and ?I B))"
      by (rule subtyp_dist)
    moreover have "rd_sub md g e (typ_and ?I A) T"
      by (rule subtyp_trans[OF rd_and_mono[OF subtyp_and11 subtyp_refl] d(2)])
    moreover have "rd_sub md g e (typ_and ?I B) T"
      by (rule subtyp_trans[OF rd_and_mono[OF subtyp_and12 subtyp_refl] e(2)])
    ultimately have "rd_sub md g e ?C T" by (meson subtyp_or2 subtyp_trans)
    moreover have "?C \<in> F" by (rule rd_filter_meet[OF f rd_filter_meet[OF f d(1) e(1)] branch])
    ultimately have "T \<in> F" using f by (meson rd_filter_upper)
    then show False using avoid by satx
  qed
  show thesis by (rule that[OF f start avoid prime])
qed
lemma raw_observation_separates:
  assumes "\<not> rd_sub md g e S T"
  obtains P where "raw_observation md g e P" "S \<in> P" "T \<notin> P"
proof -
  obtain P where fil: "rd_filter md g e P" and s: "S \<in> P" and t: "T \<notin> P"
    and prime: "\<And>A B. typ_or A B \<in> P \<Longrightarrow> A \<in> P \<or> B \<in> P"
    using assms by (rule rd_prime_filter_separation) blast
  have "typ_bot \<notin> P" using rd_filter_upper[OF fil _ subtyp_bot, of T] t by blast
  moreover have "\<And>A B. (typ_and A B \<in> P) = (A \<in> P \<and> B \<in> P)"
    using fil by (meson rd_filter_upper rd_filter_meet subtyp_and11 subtyp_and12)
  moreover have "\<And>A B. (typ_or A B \<in> P) = (A \<in> P \<or> B \<in> P)"
    using fil by (meson prime rd_filter_upper subtyp_or11 subtyp_or12)
  ultimately have "raw_observation md g e P" using fil by (auto simp: raw_observation_def rd_filter_def)
  then show thesis by (rule that[OF _ s t])
qed

lemma model_field_bounds:
  assumes m: "assignment_valid md g e F B"
    and t: "ty_var md g objctx_empty e x (typ_rcd (dec_fld a S T))"
    and f: "F x a = Some A"
  shows "rd_sub md g e S A \<and> rd_sub md g e A T"
proof -
  have "observations_for md g e F B x (obs_field a (F x a))"
    by (rule observations_for.intros(1))
  then have "observe md g e B (obs_field a (F x a)) (typ_rcd (dec_fld a S T))"
    using variable_typing_observed[OF t m] unfolding observed_type_def by blast
  then show ?thesis using f by simp
qed

lemma model_mutability_bound:
  assumes model: "assignment_valid md g e F B"
    and cap: "ty_var md g objctx_empty e x (mut_marker typ_bot)"
    and bound: "B x (typ_label_refcap typ_refcap_mutability) = Some (A,U)"
  shows "rd_sub md g e (open_rec_typ 0 y U) typ_bot"
proof (rule ccontr)
  assume "\<not> rd_sub md g e (open_rec_typ 0 y U) typ_bot"
  then obtain P where p: "raw_observation md g e P"
    "open_rec_typ 0 y U \<in> P" "typ_bot \<notin> P"
    by (rule raw_observation_separates) blast
  have v: "valid_observation md g e (obs_raw P)" using p(1) by simp
  have w: "observed_type md g e F B x (mut_marker typ_bot)"
    by (rule variable_typing_observed[OF cap model])
  obtain L R where eq: "B x (typ_label_refcap typ_refcap_mutability) = Some (L,R)"
    and implication: "observe md g e B (obs_raw P) (open_rec_typ 0 y R) \<longrightarrow>
      observe md g e B (obs_raw P) typ_bot"
    using observed_type_member[OF w v, of y] by (auto simp only: open_rec_typ.simps)
  then have "R = U" using bound by simp
  then show False using implication p(2,3) by simp
qed


lemma write_typing_arguments:
  assumes "ty_trm md g go e t U"
  shows "t = trm_write (avar_f w) m (avar_f v) \<Longrightarrow>
    \<exists>S T. ty_var md g objctx_empty e w (typ_rcd (dec_fld m S T)) \<and>
      ty_var md g objctx_empty e v S \<and>
      (mode_visibility' md = mode_visibility_hide_method \<longrightarrow> ctx_vis g v)"
  using assms
  by (induction rule: ty_trm_ty_lit_ty_def_ty_defs.inducts(1)) auto

lemma typed_write_preserves_reach_with_model:
  assumes typed: "ty_config md g (config_mk (trm_write (avar_f w) m (avar_f v)) fs h e lv) U"
    and old_model: "assignment_valid md g e F B"
    and w_field: "F w m = Some A"
    and y_field: "F y m = Some A"
    and update: "heap_update h y m a h'"
    and arg: "binds v a e"
    and reached: "mut_reach md g (config_mk (trm_var (avar_f v)) fs h' e lv') z"
  shows "mut_reach md g (config_mk (trm_write (avar_f w) m (avar_f v)) fs h e lv) z"
proof -
  obtain T0 where inert: "inert md g" and t: "ty_trm md g objctx_empty e (trm_write (avar_f w) m (avar_f v)) T0"
    using typed by (cases rule: ty_config.cases) auto
  obtain S T where w0: "ty_var md g objctx_empty e w (typ_rcd (dec_fld m S T))"
    and v0: "ty_var md g objctx_empty e v S"
    and visible: "mode_visibility' md = mode_visibility_hide_method \<longrightarrow> ctx_vis g v"
    using write_typing_arguments[OF t refl] by blast
  have lower: "rd_sub md g e S A" using model_field_bounds[OF old_model w0 w_field] by simp
  show ?thesis
  proof (rule mut_reach_write_backward[OF reached inert update arg])
    assume ft: "ty_trm md g objctx_empty e (trm_var (avar_f y))
      (typ_rcd (dec_fld m typ_bot (mut_marker typ_bot)))"
    have upper: "rd_sub md g e A (mut_marker typ_bot)"
      using model_field_bounds[OF old_model term_variable_typing[OF ft refl] y_field] by simp
    have "ty_var md g objctx_empty e v (mut_marker typ_bot)"
      by (rule ty_var_sub[OF v0 subtyp_trans[OF lower upper]])
    then show "ty_trm md g objctx_empty e (trm_var (avar_f v)) (mut_marker typ_bot)"
      using visible by (auto intro: ty_trm_var)
  qed
qed


inductive_simps defs_cons_kinds:
  "defs_varkinds g (defs_cons ds d)"

lemma defs_update_kinds:
  "defs_update ds a y ds' \<Longrightarrow> defs_varkinds g ds \<Longrightarrow>
    ctx_k g y v_loc \<Longrightarrow> defs_varkinds g ds'"
  by (induction rule: defs_update.induct)
     (auto simp: defs_cons_kinds intro: def_varkinds.intros)

lemma defs_update_closed:
  "defs_update ds a y ds' \<Longrightarrow> rd_closed open_rec_defs ds \<Longrightarrow>
    rd_closed open_rec_defs ds'"
  by (induction rule: defs_update.induct) (auto simp: rd_closed_def)

lemma closed_heap_binding:
  "heap_closed h \<Longrightarrow> binds x i h \<Longrightarrow> rd_closed item_open i"
  by (induction rule: heap_closed.induct) (auto simp: binds_def split: if_splits)

lemma heap_closed_from_bindings:
  "distinct (map fst h) \<Longrightarrow> (\<forall>x i. binds x i h \<longrightarrow> rd_closed item_open i) \<Longrightarrow> heap_closed h"
proof (induction h)
  case Nil
  show ?case by (rule heap_closed.intros(1))
next
  case (Cons binding h)
  obtain a j where b: "binding = (a,j)" by (cases binding) blast
  have no_a: "a \<notin> set (map fst h)" and d: "distinct (map fst h)" using Cons.prems(1) b by simp_all
  have bind_a: "binds a j (binding#h)" by (simp add: b binds_def)
  have prompt: "rd_closed item_open j" by (rule Cons.prems(2)[rule_format, OF bind_a])
  have tail: "heap_closed h"
  proof (rule Cons.IH[OF d], intro allI impI)
    fix x i
    assume i: "binds x i h"
    have "fset (dom_env h) = set (map fst h)"
      unfolding dom_env_def by (simp only: fset_of_list.rep_eq)
    then have "x \<noteq> a" using no_a binds_in_dom_env[OF i] by blast
    then have "binds x i (binding#h)" using i b by (simp add: binds_def)
    then show "rd_closed item_open i" using Cons.prems(2) by blast
  qed
  show ?case unfolding b by (rule heap_closed.intros(2)[OF tail prompt])
qed

lemma heap_update_closed:
  assumes old: "heap_closed h" and upd: "heap_update h y a z h'"
  shows "heap_closed h'"
proof -
  obtain ds ds' where b: "binds y (item_obj ds) h"
    and bp: "binds y (item_obj ds') h'" and u: "defs_update ds a z ds'"
    using upd unfolding heap_update_def by blast
  have unchanged: "rd_closed open_rec_defs ds"
    using closed_heap_binding[OF old b] by (simp add: rd_closed_def)
  have changed: "rd_closed item_open (item_obj ds')"
    using defs_update_closed[OF u unchanged] by (simp add: rd_closed_def)
  have distinct: "distinct (map fst h')" using upd unfolding heap_update_def by simp
  show ?thesis
  proof (rule heap_closed_from_bindings[OF distinct], intro allI impI)
    fix x i
    assume bx: "binds x i h'"
    show "rd_closed item_open i"
    proof (cases "x = y")
      case True
      then have "i = item_obj ds'" using bx bp by (simp add: binds_def)
      then show ?thesis using changed by simp
    next
      case False
      show ?thesis
        by (rule closed_heap_binding[OF old heap_update_binds_other[OF upd False bx]])
    qed
  qed
qed



lemma ty_item_other_after_update:
  assumes "heap_update h y a z h'" and "x \<noteq> y" and "ty_item_s md g e h x"
  shows "ty_item_s md g e h' x"
  using assms(3,2,1) by (cases rule: ty_item_s.cases)
    (auto simp: heap_update_def intro: ty_item_s.intros)

lemma typed_assignment_preserves_heap:
  assumes hep: "heap_correspond md g e h"
    and upd: "heap_update h y a z h'"
    and binding: "ctx_binds y (typ_and (typ_bnd R) C) g"
    and field: "field_record_type a (open_rec_typ 0 y R) = Some A"
    and val_type: "ty_var md g objctx_empty e z A"
    and val_kind: "ctx_k g z v_loc"
    and val_vis: "mode_visibility' md = mode_visibility_hide_method \<longrightarrow> ctx_vis g z"
  shows "heap_correspond md g e h'"
proof -
  obtain ds ds' where old: "binds y (item_obj ds) h" and new: "binds y (item_obj ds') h'"
    and update: "defs_update ds a z ds'" using upd unfolding heap_update_def by blast
  have "ty_item_s md g e h y"
    using hep binds_in_dom_env[OF old] unfolding heap_correspond_def by blast
  then obtain S Q where bind_y: "ctx_binds y (typ_and (typ_bnd S) Q) g"
    and old_defs: "ty_defs md g (objctx_heap y S) e ds (open_rec_typ 0 y S)"
    and old_kinds: "defs_varkinds g ds"
    using old by (cases rule: ty_item_s.cases) (auto simp: binds_def)
  have s: "S = R" using ctx_binds_deterministic[OF bind_y binding] by simp
  have new_defs: "ty_defs md g (objctx_heap y R) e ds' (open_rec_typ 0 y R)"
    by (rule defs_update_typing[OF update old_defs[unfolded s] field])
       (use val_type val_vis in simp_all)
  have "defs_varkinds g ds'" by (rule defs_update_kinds[OF update old_kinds val_kind])
  then have y_type: "ty_item_s md g e h' y" by (rule ty_item_s.intros(2)[OF binding new new_defs])
  have dom: "dom_env h' = dom_env h" using upd unfolding heap_update_def by simp
  have distinct: "distinct (map fst h')" using upd unfolding heap_update_def by simp
  have "\<forall>x. x |\<in>| dom_env h' \<longrightarrow> ty_item_s md g e h' x"
  proof (intro allI impI)
    fix x
    assume "x |\<in>| dom_env h'"
    then have "ty_item_s md g e h x" using hep unfolding heap_correspond_def dom by blast
    then show "ty_item_s md g e h' x"
      using y_type ty_item_other_after_update[OF upd, of x md g e] by blast
  qed
  then show ?thesis using hep dom distinct unfolding heap_correspond_def by blast
qed




lemmas q_member_rule = tyq_typ_typ
lemmas q_normal_rule = tyq_typ_sel_normal
lemmas q_field_rule = tyq_typ_fld
lemmas q_rec_rule = tyq_typ_bnd

lemma observe_tyq:
  assumes "tyq_typ e S T"
  shows "members_agree_on_aliases B e \<Longrightarrow> valid_observation md g e obs \<Longrightarrow>
    observe md g e B obs S = observe md g e B obs T"
  using assms
proof (induction arbitrary: obs rule: tyq_typ.induct)
  case tyq_typ_andor
  then show ?case by (cases rule: typ_andor.cases) auto
next
  case (tyq_typ_fld e S S' T T' a)
  have eq: "tyq_typ e (typ_rcd (dec_fld a S T)) (typ_rcd (dec_fld a S' T'))"
    by (rule q_field_rule[OF tyq_typ_fld.hyps(1,2)])
  show ?case using tyq_typ_fld.prems
  proof (cases obs)
    case (obs_raw P)
    then show ?thesis using raw_tyq[OF _ eq, of md g P] tyq_typ_fld.prems by simp
  next
    case (obs_field b actual)
    then show ?thesis using field_atoms_tyq[OF tyq_typ_fld.hyps(1,2), of md g b actual a] by simp
  qed simp_all
next
  case (tyq_typ_typ e S S' T T' l)
  have eq: "tyq_typ e (typ_rcd (dec_typ l S T)) (typ_rcd (dec_typ l S' T'))"
    by (intro q_member_rule) (use tyq_typ_typ.IH in blast)+
  show ?case using tyq_typ_typ
  proof (cases obs)
    case (obs_raw P)
    then show ?thesis using raw_tyq[OF _ eq, of md g P] tyq_typ_typ.prems by simp
  qed auto
next
  case (tyq_typ_sel_normal e x y l a)
  then have b: "B x (typ_label_normal l) = B y (typ_label_normal l)"
    unfolding members_agree_on_aliases_def by blast
  have eq: "tyq_typ e (typ_sel (avar_f x) (typ_label_normal l) a) (typ_sel (avar_f y) (typ_label_normal l) a)"
    by (rule q_normal_rule[OF tyq_typ_sel_normal.hyps])
  show ?case
  proof (cases obs)
    case (obs_raw P)
    then show ?thesis using raw_tyq[OF _ eq, of md g P] tyq_typ_sel_normal.prems by simp
  qed (use b in \<open>cases a; auto simp: observe_atoms_unfold observe.simps split: option.splits prod.splits\<close>)+
next
  case (tyq_typ_bnd e S T)
  have eq: "tyq_typ e (typ_bnd S) (typ_bnd T)" by (intro q_rec_rule) (use tyq_typ_bnd.IH in blast)
  show ?case using tyq_typ_bnd
  proof (cases obs)
    case (obs_raw P)
    then show ?thesis using raw_tyq[OF _ eq, of md g P] tyq_typ_bnd.prems by simp
  qed auto
next
  case (tyq_typ_fun e S S' T T')
  have eq: "tyq_typ e (typ_fun S T) (typ_fun S' T')"
    by (intro q_fun_rule) (use tyq_typ_fun.hyps tyq_typ_fun.IH in blast)+
  show ?case using tyq_typ_fun.prems
  proof (cases obs)
    case (obs_raw P)
    then show ?thesis using raw_tyq[OF _ eq, of md g P] tyq_typ_fun.prems by simp
  qed simp_all
next
  case (tyq_typ_met e A A' B B' C C' l)
  have eq: "tyq_typ e (typ_rcd (dec_met l A B C)) (typ_rcd (dec_met l A' B' C'))"
    by (intro q_met_rule) (use tyq_typ_met.hyps tyq_typ_met.IH in blast)+
  show ?case using tyq_typ_met.prems
  proof (cases obs)
    case (obs_raw P)
    then show ?thesis using raw_tyq[OF _ eq, of md g P] tyq_typ_met.prems by simp
  qed simp_all
qed auto

lemma obs_for_valid_caps:
  "observations_for md g e F B x obs \<Longrightarrow> (\<forall>x l. B x (typ_label_refcap l) \<noteq> None)
    \<Longrightarrow> valid_observation md g e obs"
  by (induction rule: observations_for.induct) (auto split: typ_label.splits)

lemma observed_type_equiv:
  assumes a: "members_agree_on_aliases B e"
    and c: "\<forall>x l. B x (typ_label_refcap l) \<noteq> None"
    and eq: "tyq_typ e S T"
    and s: "observed_type md g e F B x S"
  shows "observed_type md g e F B x T"
  unfolding observed_type_def
proof (intro allI impI)
  fix obs
  assume "observations_for md g e F B x obs"
  then have "observe md g e B obs S" and "valid_observation md g e obs"
    using s obs_for_valid_caps[OF _ c] unfolding observed_type_def by blast+
  then show "observe md g e B obs T" using observe_tyq[OF eq a] by simp
qed

fun record_members :: "typ \<Rightarrow> dec list" where
  "record_members (typ_rcd d) = [d]"
| "record_members (typ_and S T) = record_members S @ record_members T"
| "record_members T = []"

lemma record_members_valid:
  "record_typ T L \<Longrightarrow> \<forall>d \<in> set (record_members T). record_dec d"
  by (induction rule: record_typ.induct) auto

lemma observe_record:
  "record_typ T L \<Longrightarrow> valid_observation md g e obs \<Longrightarrow>
    (\<forall>d \<in> set (record_members T). observe md g e B obs (typ_rcd d)) \<Longrightarrow>
    observe md g e B obs T"
  by (induction rule: record_typ.induct) auto

lemma observed_record_from_slots:
  assumes row: "record_typ T L"
    and fc: "\<And>a S U. dec_fld a S U \<in> set (record_members T) \<Longrightarrow> F x a = Some U"
    and mc: "\<And>a S U. dec_typ (typ_label_normal a) S U \<in> set (record_members T) \<Longrightarrow>
      B x (typ_label_normal a) = Some (S,U)"
    and caps: "\<forall>x l. B x (typ_label_refcap l) \<noteq> None"
  shows "observed_type md g e F B x T"
  unfolding observed_type_def
proof (intro allI impI)
  fix obs
  assume s: "observations_for md g e F B x obs"
  have v: "valid_observation md g e obs" by (rule obs_for_valid_caps[OF s caps])
  have "observe md g e B obs (typ_rcd d)" if d: "d \<in> set (record_members T)" for d
  proof -
    have rd: "record_dec d" using record_members_valid[OF row] d by blast
    show ?thesis
    proof (cases obs)
      case obs_raw
      then show ?thesis using obs_for_not_raw[OF s] by blast
    next
      case (obs_field l A)
      have eq: "A = F x l" using s unfolding obs_field
        by (cases rule: observations_for.cases) auto
      from rd show ?thesis unfolding obs_field
        using eq d by (cases rule: record_dec.cases) (auto intro: subtyp_refl simp: fc)
    next
      case (obs_member l y A tail)
      have eq: "A = B x l" using s unfolding obs_member
        by (cases rule: observations_for.cases) auto
      from rd show ?thesis unfolding obs_member
        using eq d by (cases rule: record_dec.cases) (auto simp: mc)
    next
      case obs_rec
      with rd show ?thesis by (cases rule: record_dec.cases) auto
    qed
  qed
  then show "observe md g e B obs T" by (blast intro: observe_record[OF row v])
qed

lemma observed_type_cap_from_slot:
  assumes h: "B x (typ_label_refcap typ_refcap_mutability) = Some (typ_bot,U)"
  shows "observed_type md g e F B x (mut_marker U)"
  unfolding observed_type_def
proof (intro allI impI)
  fix obs
  assume "observations_for md g e F B x obs"
  then show "observe md g e B obs (mut_marker U)"
    using h by (cases rule: observations_for.cases) auto
qed

lemma exact_rows_validate_assignment:
  assumes q: "members_agree_on_aliases B e"
    and bounds: "\<forall>x S T l. B x l = Some (S,T) \<longrightarrow> S = typ_bot \<or> S = T"
    and caps: "\<forall>x l. B x (typ_label_refcap l) \<noteq> None"
    and entries: "\<And>x T. ctx_binds x T g \<Longrightarrow>
      \<exists>R U. T = typ_and (typ_bnd R) (mut_marker U) \<and>
        observed_type md g e F B x (open_rec_typ 0 x R) \<and>
        B x (typ_label_refcap typ_refcap_mutability) = Some (typ_bot,U)"
  shows "assignment_valid md g e F B"
proof -
  have typed: "observed_type md g e F B x T" if bind: "ctx_binds x T g" for x T
  proof -
    obtain R U where t: "T = typ_and (typ_bnd R) (mut_marker U)" and
      r: "observed_type md g e F B x (open_rec_typ 0 x R)" and
      u: "B x (typ_label_refcap typ_refcap_mutability) = Some (typ_bot,U)"
      using entries[OF bind] by blast
    have cap: "observed_type md g e F B x (mut_marker U)"
      by (rule observed_type_cap_from_slot, rule u)
    have rec: "observed_type md g e F B x (typ_bnd R)"
      by (rule observed_type_rec_intro[OF r])
    show ?thesis unfolding t observed_type_def
    proof (intro allI impI)
      fix obs
      assume of_x: "observations_for md g e F B x obs"
      have valid: "valid_observation md g e obs"
        by (rule obs_for_valid_caps[OF of_x caps])
      have "observe md g e B obs (typ_bnd R)" "observe md g e B obs (mut_marker U)"
        using cap rec of_x unfolding observed_type_def by blast+
      with valid show "observe md g e B obs (typ_and (typ_bnd R) (mut_marker U))" by simp
    qed
  qed
  show ?thesis unfolding assignment_valid_def
    using bounds caps typed observe_tyq[OF _ q] by blast
qed


definition canonical_location where
  "canonical_location e x = (case map_of e x of None \<Rightarrow> x | Some y \<Rightarrow> y)"

lemma ctx_kdom_in_dom:
  "x |\<in>| ctx_kdom k g \<Longrightarrow> x |\<in>| ctx_dom g"
  by (induction g) (auto split: if_splits)

lemma ctx_after_kind:
  "ctx_binds_k_after x k T g h \<Longrightarrow> x |\<in>| ctx_kdom k g"
  by (induction rule: ctx_binds_k_after.induct) auto

lemma ctx_kind_unique:
  "ctx_ok g \<Longrightarrow> x |\<in>| ctx_kdom k g \<Longrightarrow> x |\<in>| ctx_kdom j g \<Longrightarrow> k = j"
  by (induction rule: ctx_ok.induct) (auto split: if_splits dest: ctx_kdom_in_dom)

lemma renv_end_kinds:
  assumes "renv_corr md g e" "binds w y e" "ctx_ok g"
  shows "w |\<in>| ctx_kdom v_ref g" "y |\<in>| ctx_kdom v_loc g"
proof -
  obtain W Y h j where w: "ctx_binds_k_after w v_ref W g h"
    and y: "ctx_binds_k_after y v_loc Y h j"
    using renv_corr_entry[OF assms(1,2)] by blast
  show "w |\<in>| ctx_kdom v_ref g" by (rule ctx_after_kind[OF w])
  show "y |\<in>| ctx_kdom v_loc g" by (rule ctx_after_kind[OF ctx_after_lift[OF w y assms(3)]])
qed

lemma canonical_of_bound:
  "binds w y e \<Longrightarrow> canonical_location e w = y"
  by (simp add: binds_def canonical_location_def)

lemma canonical_of_location:
  assumes env: "renv_corr md g e" "ctx_ok g" and loc: "y |\<in>| ctx_kdom v_loc g"
  shows "canonical_location e y = y"
proof (cases "map_of e y")
  case None
  then show ?thesis by (simp add: canonical_location_def)
next
  case (Some z)
  then have "binds y z e" by (simp add: binds_def)
  then have "y |\<in>| ctx_kdom v_ref g" by (rule renv_end_kinds(1)[OF env(1) _ env(2)])
  from ctx_kind_unique[OF env(2) loc this] show ?thesis by simp
qed

lemma canonical_agrees_on_aliases:
  "tyq_var e x y \<Longrightarrow> renv_corr md g e \<Longrightarrow> ctx_ok g \<Longrightarrow>
    canonical_location e x = canonical_location e y"
proof (induction rule: tyq_var.induct)
  case (tyq_var_binds w y e)
  have loc: "y |\<in>| ctx_kdom v_loc g"
    by (rule renv_end_kinds(2)[OF tyq_var_binds.prems(1) tyq_var_binds.hyps tyq_var_binds.prems(2)])
  have "canonical_location e y = y"
    by (rule canonical_of_location[OF tyq_var_binds.prems loc])
  moreover have "canonical_location e w = y"
    by (rule canonical_of_bound[OF tyq_var_binds.hyps])
  ultimately show ?case by simp
qed auto

lemma canonical_alias:
  "tyq_var e x (canonical_location e x)"
  by (cases "map_of e x") (auto simp: binds_def canonical_location_def intro: tyq_var_binds tyq_var_refl)

lemma inert_context_typed_binding:
  "inert md g \<Longrightarrow> ctx_binds x T g \<Longrightarrow> \<exists>k. inert_typ md T k"
  by (induction rule: inert.induct) (auto simp: ctx_binding_simps)

lemma mutable_refcap_mode:
  "mode_has_mutability' md \<Longrightarrow> mode_refcaps' md = mode_refcaps_mutability"
  by (cases md) (simp_all add: mode_has_mutability'_def mode_refcaps'_def)

lemma inert_binding_shape:
  assumes "inert md g" "mode_has_mutability' md" "ctx_binds x T g"
  shows "\<exists>R U L. T = typ_and (typ_bnd R) (mut_marker U) \<and>
     record_typ R L \<and> typ_indep (avar_b 0) R"
proof -
  obtain k where "inert_typ md T k"
    using inert_context_typed_binding[OF assms(1,3)] by blast
  then obtain R S L where t: "T = typ_and (typ_bnd R) S" and row: "record_typ R L"
    and cap: "refcap_inert_type md S k" and indep: "typ_indep (avar_b 0) R"
    using mutable_mode_no_functions[OF assms(2)] by (cases rule: inert_typ.cases) auto
  have "refcap_inert_mutability S k"
    using cap mutable_refcap_mode[OF assms(2)] unfolding refcap_inert_type_def by simp
  then obtain U where "S = mut_marker U" by (cases rule: refcap_inert_mutability.cases) auto
  then show ?thesis using t row indep by blast
qed

fun lookup_ctx_type where
  "lookup_ctx_type ctx_empty x = None"
| "lookup_ctx_type (ctx_push g v k T) x = (if v = x then Some T else lookup_ctx_type g x)"
| "lookup_ctx_type (ctx_stop g) x = None"
| "lookup_ctx_type (ctx_hide g) x = lookup_ctx_type g x"

lemma ctx_binding_lookup:
  "ctx_binds x T g \<longleftrightarrow> lookup_ctx_type g x = Some T"
  by (induction g) (auto simp: ctx_binding_simps)

definition bound_type where
  "bound_type g x = (case lookup_ctx_type g x of None \<Rightarrow> typ_top | Some T \<Rightarrow> T)"

lemma bound_type_eq:
  "ctx_binds x T g \<Longrightarrow> bound_type g x = T"
  by (simp add: ctx_binding_lookup bound_type_def)

lemma bound_type_absent:
  "\<not> (\<exists>T. ctx_binds x T g) \<Longrightarrow> bound_type g x = typ_top"
  by (cases "lookup_ctx_type g x") (auto simp: ctx_binding_lookup bound_type_def)

fun object_template where
  "object_template (typ_and (typ_bnd R) U) = R"
| "object_template T = typ_top"

fun capability_upper where
  "capability_upper (typ_rcd (dec_typ l S U)) = U"
| "capability_upper T = typ_top"

fun reference_upper where
  "reference_upper (typ_and R C) = capability_upper C"
| "reference_upper T = typ_top"

lemma template_at_canonical_location:
  assumes env: "renv_corr md g e" "ctx_ok g" "mode_has_mutability' md"
    and bound: "ctx_binds x (typ_and (typ_bnd R) (mut_marker U)) g"
  shows "object_template (bound_type g (canonical_location e x)) = R"
proof (cases "map_of e x")
  case None
  then show ?thesis by (simp add: canonical_location_def bound_type_eq[OF bound])
next
  case (Some y)
  then have xy: "binds x y e" by (simp add: binds_def)
  obtain T B where x: "ctx_binds x (typ_and (typ_bnd T) (mut_marker B)) g"
    and y: "ctx_binds y (typ_and (typ_bnd T) (mut_marker typ_bot)) g"
    using reference_location_types[OF env(1) xy env(2,3)] by blast
  have "T = R" using ctx_binds_deterministic[OF x bound] by simp
  then show ?thesis by (simp add: canonical_of_bound[OF xy] bound_type_eq[OF y])
qed



lemma record_members_labels:
  "record_typ T L \<Longrightarrow> l |\<in>| L \<longleftrightarrow> (\<exists>d\<in>set (record_members T). dec_label d = l)"
  by (induction rule: record_typ.induct) auto

lemma record_member_field:
  "record_typ T L \<Longrightarrow> dec_fld a S U \<in> set (record_members T) \<Longrightarrow>
    field_record_type a T = Some U"
proof (induction rule: record_typ.induct)
  case 1
  then show ?case by auto
next
  case (2 T L D)
  have hd: "D = dec_fld a S U \<or> dec_label D \<noteq> label_fld a"
    using "2.hyps" "2.prems" record_members_labels[OF "2.hyps"(1)] by auto
  then show ?case using "2.IH" "2.prems" by (auto simp: field_decl_type_none)
qed

fun member_decl_type where
  "member_decl_type a (dec_typ l S T) = (if a = l then Some (S,T) else None)"
| "member_decl_type a (dec_fld l S T) = None"
| "member_decl_type a (dec_met l S T U) = None"

fun member_record_type where
  "member_record_type l (typ_rcd d) = member_decl_type l d"
| "member_record_type l (typ_and t u) =
   (case member_record_type l u of None \<Rightarrow> member_record_type l t | Some T \<Rightarrow> Some T)"
| "member_record_type l t = None"

lemma member_decl_type_none:
  "dec_label D \<noteq> label_typ a \<Longrightarrow> member_decl_type a D = None"
  by (cases D) auto

lemma record_member_type:
  "record_typ T L \<Longrightarrow> dec_typ a S U \<in> set (record_members T) \<Longrightarrow>
    member_record_type a T = Some (S,U)"
proof (induction rule: record_typ.induct)
  case 1
  then show ?case by auto
next
  case (2 T L D)
  have hd: "D = dec_typ a S U \<or> dec_label D \<noteq> label_typ a"
    using "2.hyps" "2.prems" record_members_labels[OF "2.hyps"(1)] by auto
  then show ?case using "2.IH" "2.prems" by (auto simp: member_decl_type_none)
qed

lemma member_decl_type_sound:
  "member_decl_type a d = Some (S,U) \<Longrightarrow> d = dec_typ a S U"
  by (cases d) (auto split: if_splits)

lemma member_record_type_sound:
  "member_record_type a T = Some (S,U) \<Longrightarrow> dec_typ a S U \<in> set (record_members T)"
  by (induction T) (auto split: option.splits dest: member_decl_type_sound)

lemma open_dec_label [simp]:
  "dec_label (open_rec_dec k x D) = dec_label D"
  by (cases D) auto

lemma open_record_dec:
  "record_dec d \<Longrightarrow> record_dec (open_rec_dec k x d)"
  by (erule record_dec.cases) (auto intro: record_dec.intros)

lemma open_record_type:
  "record_typ T L \<Longrightarrow> record_typ (open_rec_typ k x T) L"
proof (induction rule: record_typ.induct)
  case (1 d)
  have "record_typ (typ_rcd (open_rec_dec k x d)) {|dec_label (open_rec_dec k x d)|}"
    by (rule record_typ.intros(1)[OF open_record_dec[OF "1.hyps"]])
  then show ?case by simp
next
  case (2 t ls d)
  have absent: "dec_label (open_rec_dec k x d) |\<notin>| ls" using "2.hyps"(3) by simp
  have "record_typ (typ_and (open_rec_typ k x t) (typ_rcd (open_rec_dec k x d)))
      (finsert (dec_label (open_rec_dec k x d)) ls)"
    by (rule record_typ.intros(2)[OF "2.IH" open_record_dec[OF "2.hyps"(2)] absent])
  then show ?case by simp
qed

definition exact_record where
  "exact_record g e x = open_rec_typ 0 (canonical_location e x)
    (object_template (bound_type g (canonical_location e x)))"

definition exact_fields where
  "exact_fields g e x a = field_record_type a (exact_record g e x)"

fun exact_members where
  "exact_members g e x (typ_label_normal a) =
    member_record_type (typ_label_normal a) (exact_record g e x)"
| "exact_members g e x (typ_label_refcap l) = Some (typ_bot, reference_upper (bound_type g x))"

lemma model_exact_context:
  assumes mode: "mode_has_mutability' md" and inert: "inert md g"
    and env: "renv_corr md g e" "ctx_ok g"
  shows "assignment_valid md g e (exact_fields g e) (exact_members g e)"
proof -
  have aliases: "members_agree_on_aliases (exact_members g e) e"
    unfolding members_agree_on_aliases_def
  proof (intro allI impI)
    fix x y l
    assume "tyq_var e x y"
    then have "canonical_location e x = canonical_location e y"
      by (rule canonical_agrees_on_aliases[OF _ env])
    then show "exact_members g e x (typ_label_normal l) = exact_members g e y (typ_label_normal l)"
      by (simp add: exact_record_def)
  qed
  have caps: "\<forall>x l. exact_members g e x (typ_label_refcap l) \<noteq> None"
    by simp
  have bounds: "\<forall>x S T l. exact_members g e x l = Some (S,T) \<longrightarrow> S = typ_bot \<or> S = T"
  proof (intro allI impI)
    fix x S T l
    assume eq: "exact_members g e x l = Some (S,T)"
    show "S = typ_bot \<or> S = T"
    proof (cases l)
      case typ_label_refcap
      then show ?thesis using eq by simp
    next
      case (typ_label_normal a)
      let ?x = "canonical_location e x"
      have row: "\<exists>L. record_typ (exact_record g e x) L"
      proof (cases "\<exists>U. ctx_binds ?x U g")
        case False
        then have "bound_type g ?x = typ_top" by (rule bound_type_absent)
        with eq typ_label_normal show ?thesis by (simp add: exact_record_def)
      next
        case True
        then obtain U where u: "ctx_binds ?x U g" by blast
        obtain R C L where r: "U = typ_and (typ_bnd R) (mut_marker C)" and "record_typ R L"
          using inert_binding_shape[OF inert mode u] by blast
        then show ?thesis unfolding exact_record_def
          by (auto simp: bound_type_eq[OF u] intro: open_record_type)
      qed
      have "dec_typ (typ_label_normal a) S T \<in> set (record_members (exact_record g e x))"
        by (rule member_record_type_sound) (use eq typ_label_normal in simp)
      then have "record_dec (dec_typ (typ_label_normal a) S T)"
        using row record_members_valid by blast
      then show ?thesis by (cases rule: record_dec.cases) auto
    qed
  qed
  show ?thesis
  proof (rule exact_rows_validate_assignment[OF aliases bounds caps])
    fix x T
    assume t: "ctx_binds x T g"
    obtain R U L where eq: "T = typ_and (typ_bnd R) (mut_marker U)" and r: "record_typ R L"
        and indep: "typ_indep (avar_b 0) R"
      using inert_binding_shape[OF inert mode t] by blast
    let ?x = "canonical_location e x"
    have row: "exact_record g e x = open_rec_typ 0 ?x R"
      unfolding exact_record_def by (simp add: template_at_canonical_location[OF env mode t[unfolded eq]])
    have rt: "record_typ (exact_record g e x) L"
      unfolding row by (rule open_record_type[OF r])
    have obs: "observed_type md g e (exact_fields g e) (exact_members g e) x (exact_record g e x)"
    proof (rule observed_record_from_slots[OF rt _ _ caps])
      show "\<And>a S U. dec_fld a S U \<in> set (record_members (exact_record g e x)) \<Longrightarrow> exact_fields g e x a = Some U"
        unfolding exact_fields_def by (rule record_member_field[OF rt])
      show "\<And>a S U. dec_typ (typ_label_normal a) S U \<in> set (record_members (exact_record g e x)) \<Longrightarrow>
          exact_members g e x (typ_label_normal a) = Some (S,U)"
        unfolding exact_members.simps by (rule record_member_type[OF rt])
    qed
    have x_alias: "tyq_var e ?x x" by (rule tyq_var_sym[OF canonical_alias])
    have same: "tyq_typ e (exact_record g e x) (open_rec_typ 0 x R)"
      unfolding row by (rule typ_indep_open_alias[OF indep x_alias refl])
    have opened: "observed_type md g e (exact_fields g e) (exact_members g e) x (open_rec_typ 0 x R)"
      by (rule observed_type_equiv[OF aliases caps same obs])
    have upper: "exact_members g e x (typ_label_refcap typ_refcap_mutability) = Some (typ_bot,U)"
      by (simp add: bound_type_eq[OF t] eq)
    show "\<exists>R U. T = typ_and (typ_bnd R) (mut_marker U) \<and>
        observed_type md g e (exact_fields g e) (exact_members g e) x (open_rec_typ 0 x R) \<and>
        exact_members g e x (typ_label_refcap typ_refcap_mutability) = Some (typ_bot,U)"
      using eq opened upper by blast
  qed
qed

lemma model_field_exists:
  assumes m: "assignment_valid md g e F B"
    and t: "ty_var md g objctx_empty e x (typ_rcd (dec_fld a S T))"
  shows "\<exists>A. F x a = Some A"
proof -
  have "observations_for md g e F B x (obs_field a (F x a))" by (rule observations_for.intros(1))
  then have "observe md g e B (obs_field a (F x a)) (typ_rcd (dec_fld a S T))"
    using variable_typing_observed[OF t m] unfolding observed_type_def by blast
  then show ?thesis by auto
qed

lemma well_typed_write_reach_backward:
  assumes mode: "mode_has_mutability' md"
    and typed: "ty_config md g (config_mk (trm_write (avar_f w) m (avar_f v)) fs h e lv) U"
    and recv: "binds w y e"
    and upd: "heap_update h y m a h'" and arg: "binds v a e"
    and reached: "mut_reach md g (config_mk (trm_var (avar_f v)) fs h' e lv') z"
  shows "mut_reach md g (config_mk (trm_write (avar_f w) m (avar_f v)) fs h e lv) z"
proof -
  obtain T0 where inert: "inert md g" and heap: "heap_correspond md g e h" and
    trm: "ty_trm md g objctx_empty e (trm_write (avar_f w) m (avar_f v)) T0"
    using typed by (cases rule: ty_config.cases) auto
  have renv: "renv_corr md g e" and well: "ctx_ok g" using heap unfolding heap_correspond_def by blast+
  have model: "assignment_valid md g e (exact_fields g e) (exact_members g e)"
    by (rule model_exact_context[OF mode inert renv well])
  obtain S T where w: "ty_var md g objctx_empty e w (typ_rcd (dec_fld m S T))"
    using write_typing_arguments[OF trm refl] by blast
  obtain A where aw: "exact_fields g e w m = Some A"
    using model_field_exists[OF model w] by blast
  have "canonical_location e w = canonical_location e y"
    by (rule canonical_agrees_on_aliases[OF tyq_var_binds[OF recv] renv well])
  then have ay: "exact_fields g e y m = Some A"
    using aw unfolding exact_fields_def exact_record_def by simp
  show ?thesis by (rule typed_write_preserves_reach_with_model[OF typed model aw ay upd arg reached])
qed


lemma write_typing_result:
  "ty_trm md g go e t U \<Longrightarrow> t = trm_write (avar_f w) m (avar_f v) \<Longrightarrow>
    \<exists>S T. ty_var md g objctx_empty e w (typ_rcd (dec_fld m S T)) \<and>
      ty_var md g objctx_empty e v S \<and> subtyp md g objctx_empty e T U \<and>
      (mode_visibility' md = mode_visibility_hide_method \<longrightarrow> ctx_vis g v)"
and "ty_lit md g go e l U \<Longrightarrow> True"
and "ty_def md g go e d D \<Longrightarrow> True"
and "ty_defs md g go e ds U \<Longrightarrow> True"
proof (induction rule: ty_trm_ty_lit_ty_def_ty_defs.inducts)
  case ty_trm_sub
  then show ?case by (meson subtyp_trans)
qed (auto intro: subtyp_refl)

lemma renv_location_binding:
  assumes "renv_corr md g e" "binds x y e" "ctx_ok g"
  shows "ctx_k g y v_loc"
proof -
  obtain W Y h j where w: "ctx_binds_k_after x v_ref W g h"
    and y: "ctx_binds_k_after y v_loc Y h j"
    using renv_corr_entry[OF assms(1,2)] by blast
  show ?thesis unfolding ctx_k_def using ctx_after_lift[OF w y assms(3)] by blast
qed

lemma typed_write_preserves_configuration_with_model:
  assumes mode: "mode_has_mutability' md"
    and typed: "ty_config md g (config_mk (trm_write (avar_f w) m (avar_f v)) fs h e lv) U"
    and val: "binds v a e" and upd: "heap_update h y m a h'"
    and model: "assignment_valid md g e F B"
    and aw: "F w m = Some A"
    and by_y: "ctx_binds y (typ_and (typ_bnd R) C) g"
    and field: "field_record_type m (open_rec_typ 0 y R) = Some A"
  shows "ty_config md g
    (config_mk (trm_var (avar_f v)) fs h' e (fv_config (config_mk (trm_write (avar_f w) m (avar_f v)) fs h e lv))) U"
proof -
  let ?c = "config_mk (trm_write (avar_f w) m (avar_f v)) fs h e lv"
  let ?d = "config_mk (trm_var (avar_f v)) fs h' e (fv_config ?c)"
  obtain V where inert: "inert md g" and heap: "heap_correspond md g e h"
    and stack: "ty_stack md g e V fs U" and stack_variables: "all_tfree_k tfree_stack g fs v_ref"
    and trm: "ty_trm md g objctx_empty e (trm_write (avar_f w) m (avar_f v)) V"
    and trm_variables: "all_tfree_k tfree_trm g (trm_write (avar_f w) m (avar_f v)) v_ref"
    and dom: "ctx_dom g |\<subseteq>| fv_config ?c"
    and stored_types: "ctx_collect_values fv_typ g |\<subseteq>| fv_config ?c"
    and result: "fv_typ U |\<subseteq>| fv_config ?c"
    and live: "\<exists>x. x |\<in>| lv"
    and seal: "\<forall>x. ctx_seal_rec 0 x g = g"
    and closed: "config_closed ?c" and result_closed: "rd_closed open_rec_typ U"
    using typed by (cases rule: ty_config.cases) auto
  have renv: "renv_corr md g e" and well: "ctx_ok g" using heap unfolding heap_correspond_def by blast+
  obtain S T where w: "ty_var md g objctx_empty e w (typ_rcd (dec_fld m S T))"
    and v: "ty_var md g objctx_empty e v S" and upper: "subtyp md g objctx_empty e T V"
    and visible: "mode_visibility' md = mode_visibility_hide_method \<longrightarrow> ctx_vis g v"
    using write_typing_result[OF trm refl] by blast
  have a_low: "subtyp md g objctx_empty e S A" and a_high: "subtyp md g objctx_empty e A T"
    using model_field_bounds[OF model w aw] by simp_all
  have v_a: "ty_var md g objctx_empty e v A" by (rule ty_var_sub[OF v a_low])
  have new_trm: "ty_trm md g objctx_empty e (trm_var (avar_f v)) V"
    by (rule ty_trm_var[OF visible ty_var_sub[OF v_a subtyp_trans[OF a_high upper]]])
  have ty_a: "ty_var md g objctx_empty e a A" by (rule location_has_reference_type[OF renv val well mode v_a])
  have kind_a: "ctx_k g a v_loc" by (rule renv_location_binding[OF renv val well])
  then obtain B H where binding_a: "ctx_binds_k_after a v_loc B g H" unfolding ctx_k_def by blast
  have vis_a: "ctx_vis g a" by (rule inert_binding_visible[OF inert ctx_after_bind[OF binding_a]])
  have heap': "heap_correspond md g e h'"
    by (rule typed_assignment_preserves_heap[OF heap upd by_y field ty_a kind_a]) (use vis_a in simp)
  have fv: "fv_config ?c |\<subseteq>| fv_config ?d" by auto
  have "ctx_k g v v_ref"
    using trm_variables tfree_trm_write_r[of v "avar_f w" m] unfolding all_tfree_k_def by blast
  then have new_trm_variables: "all_tfree_k tfree_trm g (trm_var (avar_f v)) v_ref"
    by (simp add: all_tfree_k_def tfree_var_iff)
  have "heap_closed h \<and> rd_closed stack_open fs"
    using closed by (cases rule: config_closed.cases) auto
  then have heap_closed: "heap_closed h" and stack_closed: "rd_closed stack_open fs" by simp_all
  have closed': "config_closed ?d"
    by (rule config_closed.intros[OF _ stack_closed heap_update_closed[OF heap_closed upd]]) (simp add: rd_closed_def)
  show ?thesis
    by (rule ty_config.intros[OF inert heap' stack stack_variables new_trm new_trm_variables refl
          fsubset_trans[OF dom fv] fsubset_trans[OF stored_types fv] fsubset_trans[OF result fv]
          _ seal closed' result_closed]) (use live in auto)
qed



lemma canonical_schema_at_location:
  assumes "renv_corr md g e" "ctx_ok g" "y |\<in>| ctx_kdom v_loc g"
    and "ctx_binds y (typ_and (typ_bnd R) C) g"
  shows "exact_record g e y = open_rec_typ 0 y R"
  unfolding exact_record_def by (simp add: canonical_of_location[OF assms(1-3)] bound_type_eq[OF assms(4)])

lemma well_typed_write_preserves_configuration:
  assumes mode: "mode_has_mutability' md"
    and typed: "ty_config md g (config_mk (trm_write (avar_f w) m (avar_f v)) fs h e lv) U"
    and recv: "binds w y e" and val: "binds v a e" and upd: "heap_update h y m a h'"
  shows "ty_config md g
    (config_mk (trm_var (avar_f v)) fs h' e (fv_config (config_mk (trm_write (avar_f w) m (avar_f v)) fs h e lv))) U"
proof -
  obtain T0 where inert: "inert md g" and heap: "heap_correspond md g e h" and
    trm: "ty_trm md g objctx_empty e (trm_write (avar_f w) m (avar_f v)) T0"
    using typed by (cases rule: ty_config.cases) auto
  have renv: "renv_corr md g e" and well: "ctx_ok g" using heap unfolding heap_correspond_def by blast+
  have model: "assignment_valid md g e (exact_fields g e) (exact_members g e)"
    by (rule model_exact_context[OF mode inert renv well])
  obtain S T where w: "ty_var md g objctx_empty e w (typ_rcd (dec_fld m S T))"
    using write_typing_arguments[OF trm refl] by blast
  obtain A where aw: "exact_fields g e w m = Some A" using model_field_exists[OF model w] by blast
  obtain R C where by_y: "ctx_binds y (typ_and (typ_bnd R) C) g"
    using reference_location_types[OF renv recv well mode] by blast
  have "canonical_location e w = canonical_location e y"
    by (rule canonical_agrees_on_aliases[OF tyq_var_binds[OF recv] renv well])
  then have ay: "exact_fields g e y m = Some A" using aw unfolding exact_fields_def exact_record_def by simp
  have shape: "exact_record g e y = open_rec_typ 0 y R"
    by (rule canonical_schema_at_location[OF renv well renv_end_kinds(2)[OF renv recv well] by_y])
  have field: "field_record_type m (open_rec_typ 0 y R) = Some A"
    using ay unfolding exact_fields_def shape .
  show ?thesis by (rule typed_write_preserves_configuration_with_model[OF mode typed val upd model aw by_y field])
qed

lemma well_typed_write_step:
  assumes "mode_has_mutability' md"
     "ty_config md g (config_mk (trm_write (avar_f w) m (avar_f v)) fs h e lv) U"
     "red (config_mk (trm_write (avar_f w) m (avar_f v)) fs h e lv) d"
  shows "ty_config md g d U \<and>
     (\<forall>x. mut_reach md g d x \<longrightarrow>
        mut_reach md g (config_mk (trm_write (avar_f w) m (avar_f v)) fs h e lv) x)"
  using assms(3,1,2)
  by (cases rule: red.cases)
     (auto simp del: fv_config.simps intro: well_typed_write_preserves_configuration well_typed_write_reach_backward)




definition context_extends_binding where
  "context_extends_binding g h = (\<forall>x T. ctx_binds x T g \<longrightarrow> ctx_binds x T h)"

lemma context_extends_binding_push:
  "context_extends_binding g h \<Longrightarrow>
    context_extends_binding (ctx_push g x k T) (ctx_push h x k T)"
  unfolding context_extends_binding_def by (auto simp: ctx_binding_simps)

lemmas binding_rule_ty_var_var = ty_var_var
lemmas binding_rule_ty_rec_intro = ty_rec_intro
lemmas binding_rule_ty_rec_elim = ty_rec_elim
lemmas binding_rule_ty_var_and = ty_var_and
lemmas binding_rule_ty_var_sub = ty_var_sub
lemmas binding_rule_ty_var_mut_top = ty_var_mut_top
lemmas binding_rule_subtyp_top = subtyp_top
lemmas binding_rule_subtyp_bot = subtyp_bot
lemmas binding_rule_subtyp_refl = subtyp_refl
lemmas binding_rule_subtyp_trans = subtyp_trans
lemmas binding_rule_subtyp_and11 = subtyp_and11
lemmas binding_rule_subtyp_and12 = subtyp_and12
lemmas binding_rule_subtyp_and2 = subtyp_and2
lemmas binding_rule_subtyp_or11 = subtyp_or11
lemmas binding_rule_subtyp_or12 = subtyp_or12
lemmas binding_rule_subtyp_or2 = subtyp_or2
lemmas binding_rule_subtyp_fld = subtyp_fld
lemmas binding_rule_subtyp_typ = subtyp_typ
lemmas binding_rule_subtyp_sel2 = subtyp_sel2
lemmas binding_rule_subtyp_sel1 = subtyp_sel1
lemmas binding_rule_subtyp_fun = subtyp_fun
lemmas binding_rule_subtyp_met = subtyp_met
lemmas binding_rule_subtyp_tyq = subtyp_tyq
lemmas binding_rule_subtyp_typ_and = subtyp_typ_and
lemmas binding_rule_subtyp_dist = subtyp_dist
lemmas binding_rule_subtyp_nocap_bnd = subtyp_nocap_bnd
lemmas binding_rule_subtyp_nocap_typ = subtyp_nocap_typ
lemmas binding_rule_subtyp_nocap_fld = subtyp_nocap_fld
lemmas binding_rule_subtyp_nocap_met = subtyp_nocap_met
lemmas binding_rule_subtyp_nocap_fun = subtyp_nocap_fun
lemmas binding_rule_subtyp_nocap_mut_top_boundless = subtyp_nocap_mut_top_boundless
lemmas binding_rule_subtyp_nocap_mut_top_complement = subtyp_nocap_mut_top_complement
lemmas binding_rule_subtyp_nocap_mut_bot = subtyp_nocap_mut_bot
lemmas binding_rule_subtyp_mut_top = subtyp_mut_top
lemmas binding_rule_ty_incap_top = ty_incap_top
lemmas binding_rule_ty_incap_bot = ty_incap_bot
lemmas binding_rule_ty_incap_typ = ty_incap_typ
lemmas binding_rule_ty_incap_cap = ty_incap_cap
lemmas binding_rule_ty_incap_met = ty_incap_met
lemmas binding_rule_ty_incap_fld = ty_incap_fld
lemmas binding_rule_ty_incap_sel = ty_incap_sel
lemmas binding_rule_ty_incap_rec = ty_incap_rec
lemmas binding_rule_ty_incap_and = ty_incap_and
lemmas binding_rule_ty_incap_or = ty_incap_or
lemmas binding_rule_ty_incap_fun = ty_incap_fun
lemmas binding_rule_ty_incap_nocap = ty_incap_nocap

lemma ty_var_extends_binding:
  "ty_var md g go e x T \<Longrightarrow> context_extends_binding g h \<Longrightarrow>
    ty_var md h go e x T"
and subtyp_extends_binding:
  "subtyp md g go e S T \<Longrightarrow> context_extends_binding g h \<Longrightarrow>
    subtyp md h go e S T"
and ty_incap_extends_binding:
  "ty_incap md g go e S T \<Longrightarrow> context_extends_binding g h \<Longrightarrow>
    ty_incap md h go e S T"
proof (induction arbitrary: h and h and h rule: ty_var_subtyp_ty_incap.inducts)
  case ty_var_var
  then show ?case by (auto simp: context_extends_binding_def intro: binding_rule_ty_var_var)
next
  case ty_rec_intro
  then show ?case by (blast intro: binding_rule_ty_rec_intro)
next
  case ty_rec_elim
  then show ?case by (blast intro: binding_rule_ty_rec_elim)
next
  case ty_var_and
  then show ?case by (blast intro: binding_rule_ty_var_and)
next
  case ty_var_sub
  then show ?case by (blast intro: binding_rule_ty_var_sub)
next
  case ty_var_mut_top
  then show ?case by (blast intro: binding_rule_ty_var_mut_top)
next
  case subtyp_top
  then show ?case by (blast intro: binding_rule_subtyp_top)
next
  case subtyp_bot
  then show ?case by (blast intro: binding_rule_subtyp_bot)
next
  case subtyp_refl
  then show ?case by (blast intro: binding_rule_subtyp_refl)
next
  case subtyp_trans
  then show ?case by (blast intro: binding_rule_subtyp_trans)
next
  case subtyp_and11
  then show ?case by (blast intro: binding_rule_subtyp_and11)
next
  case subtyp_and12
  then show ?case by (blast intro: binding_rule_subtyp_and12)
next
  case subtyp_and2
  then show ?case by (blast intro: binding_rule_subtyp_and2)
next
  case subtyp_or11
  then show ?case by (blast intro: binding_rule_subtyp_or11)
next
  case subtyp_or12
  then show ?case by (blast intro: binding_rule_subtyp_or12)
next
  case subtyp_or2
  then show ?case by (blast intro: binding_rule_subtyp_or2)
next
  case subtyp_fld
  then show ?case by (blast intro: binding_rule_subtyp_fld)
next
  case subtyp_typ
  then show ?case by (blast intro: binding_rule_subtyp_typ)
next
  case subtyp_sel2
  then show ?case by (blast intro: binding_rule_subtyp_sel2)
next
  case subtyp_sel1
  then show ?case by (blast intro: binding_rule_subtyp_sel1)
next
  case subtyp_fun
  then show ?case by (blast intro: binding_rule_subtyp_fun context_extends_binding_push)
next
  case (subtyp_met M G E Z2 Z1 L C2 C1 R1 R2 a)
  have extend: "context_extends_binding G h" by fact
  show ?case
  proof (rule binding_rule_subtyp_met[where vL=L])
    show "subtyp M h objctx_empty E Z2 Z1" using subtyp_met by blast
  next
    show "\<forall>x. x |\<notin>| L \<longrightarrow> subtyp M (ctx_push h x v_par Z2) objctx_empty E
        (open_rec_typ 0 x C2) (open_rec_typ 0 x C1)"
    proof (intro allI impI)
      fix x
      assume fresh: "x |\<notin>| L"
      have "context_extends_binding (ctx_push G x v_par Z2) (ctx_push h x v_par Z2)"
        by (rule context_extends_binding_push[OF extend])
      then show "subtyp M (ctx_push h x v_par Z2) objctx_empty E
          (open_rec_typ 0 x C2) (open_rec_typ 0 x C1)"
        using subtyp_met.IH fresh by blast
    qed
  next
    show "mode_sef' M = mode_sef_guarantee \<longrightarrow>
      typ_indep (avar_b 0) C2 \<longrightarrow> typ_indep (avar_b 0) C1"
      using subtyp_met by blast
  next
    show "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>y. y \<noteq> x \<longrightarrow> y |\<notin>| L \<longrightarrow>
        subtyp M (ctx_push (ctx_push h x v_par Z2) y v_recv (open_rec_typ 0 x C2))
          objctx_empty E (open_rec_typ 0 x (open_rec_typ 1 y R1)) (open_rec_typ 0 x (open_rec_typ 1 y R2)))"
    proof (intro allI impI)
      fix x y
      assume fresh: "x |\<notin>| L" "y \<noteq> x" "y |\<notin>| L"
      have "context_extends_binding
        (ctx_push (ctx_push G x v_par Z2) y v_recv (open_rec_typ 0 x C2))
        (ctx_push (ctx_push h x v_par Z2) y v_recv (open_rec_typ 0 x C2))"
        by (rule context_extends_binding_push[OF context_extends_binding_push[OF extend]])
      then show "subtyp M (ctx_push (ctx_push h x v_par Z2) y v_recv (open_rec_typ 0 x C2))
          objctx_empty E (open_rec_typ 0 x (open_rec_typ 1 y R1)) (open_rec_typ 0 x (open_rec_typ 1 y R2))"
        using subtyp_met.IH fresh by blast
    qed
  qed
next
  case subtyp_tyq
  then show ?case by (blast intro: binding_rule_subtyp_tyq)
next
  case subtyp_typ_and
  then show ?case by (blast intro: binding_rule_subtyp_typ_and)
next
  case subtyp_dist
  then show ?case by (blast intro: binding_rule_subtyp_dist)
next
  case subtyp_nocap_bnd
  then show ?case by (blast intro: binding_rule_subtyp_nocap_bnd)
next
  case subtyp_nocap_typ
  then show ?case by (blast intro: binding_rule_subtyp_nocap_typ)
next
  case subtyp_nocap_fld
  then show ?case by (blast intro: binding_rule_subtyp_nocap_fld)
next
  case subtyp_nocap_met
  then show ?case by (blast intro: binding_rule_subtyp_nocap_met)
next
  case subtyp_nocap_fun
  then show ?case by (blast intro: binding_rule_subtyp_nocap_fun)
next
  case subtyp_nocap_mut_top_boundless
  then show ?case by (blast intro: binding_rule_subtyp_nocap_mut_top_boundless)
next
  case subtyp_nocap_mut_top_complement
  then show ?case by (blast intro: binding_rule_subtyp_nocap_mut_top_complement)
next
  case subtyp_nocap_mut_bot
  then show ?case by (blast intro: binding_rule_subtyp_nocap_mut_bot)
next
  case subtyp_mut_top
  then show ?case by (blast intro: binding_rule_subtyp_mut_top)
next
  case ty_incap_top
  then show ?case by (blast intro: binding_rule_ty_incap_top)
next
  case ty_incap_bot
  then show ?case by (blast intro: binding_rule_ty_incap_bot)
next
  case ty_incap_typ
  then show ?case by (blast intro: binding_rule_ty_incap_typ)
next
  case ty_incap_cap
  then show ?case by (blast intro: binding_rule_ty_incap_cap)
next
  case ty_incap_met
  then show ?case by (blast intro: binding_rule_ty_incap_met)
next
  case ty_incap_fld
  then show ?case by (blast intro: binding_rule_ty_incap_fld)
next
  case ty_incap_sel
  then show ?case by (blast intro: binding_rule_ty_incap_sel)
next
  case ty_incap_rec
  then show ?case by (blast intro: binding_rule_ty_incap_rec)
next
  case ty_incap_and
  then show ?case by (blast intro: binding_rule_ty_incap_and)
next
  case ty_incap_or
  then show ?case by (blast intro: binding_rule_ty_incap_or)
next
  case ty_incap_fun
  then show ?case by (blast intro: binding_rule_ty_incap_fun)
next
  case ty_incap_nocap
  then show ?case by (blast intro: binding_rule_ty_incap_nocap)
qed

lemma ctx_binding_dom:
  "ctx_binds x T g \<Longrightarrow> x |\<in>| ctx_dom g"
  by (induction rule: ctx_binds.induct) auto

lemma subtyp_fresh_ctx_push:
  assumes s: "subtyp md g objctx_empty e T U" and fresh: "x |\<notin>| ctx_dom g"
  shows "subtyp md (ctx_push g x k S) objctx_empty e T U"
  by (rule subtyp_extends_binding[OF s]) (use fresh in \<open>auto simp: context_extends_binding_def ctx_binding_simps dest: ctx_binding_dom\<close>)

lemmas let_trm_sub_rule = ty_trm_sub

lemma ty_trm_let_inv:
  assumes "ty_trm md g go e a U"
  shows "a = trm_let t b \<Longrightarrow>
    \<exists>S L. ty_trm md g objctx_empty e t S \<and>
      (\<forall>x. x |\<notin>| L \<longrightarrow>
        ty_trm md (ctx_push g x v_let S) objctx_empty e (open_rec_trm 0 x b) U)"
  using assms
proof (induction rule: ty_trm_ty_lit_ty_def_ty_defs.inducts(1))
  case (ty_trm_sub mode G E v T U)
  then obtain S L where a: "ty_trm mode G objctx_empty E t S" and
    b: "\<forall>x. x |\<notin>| L \<longrightarrow>
       ty_trm mode (ctx_push G x v_let S) objctx_empty E (open_rec_trm 0 x b) T"
    by blast
  have sub: "subtyp mode G objctx_empty E T U" using ty_trm_sub.hyps by blast
  have "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom G) \<longrightarrow>
      ty_trm mode (ctx_push G x v_let S) objctx_empty E (open_rec_trm 0 x b) U"
  proof (intro allI impI)
    fix x
    assume x: "x |\<notin>| (L |\<union>| ctx_dom G)"
    have "ty_trm mode (ctx_push G x v_let S) objctx_empty E (open_rec_trm 0 x b) T"
      using b x by simp
    moreover have "subtyp mode (ctx_push G x v_let S) objctx_empty E T U"
      by (rule subtyp_fresh_ctx_push[OF sub], use x in simp)
    ultimately show "ty_trm mode (ctx_push G x v_let S) objctx_empty E (open_rec_trm 0 x b) U"
      by (rule let_trm_sub_rule)
  qed
  with a show ?case by blast
qed auto

lemma ty_config_let_push:
  assumes typed: "ty_config md g (config_mk (trm_let t b) fs h e lv) U"
  shows "ty_config md g
    (config_mk t (stack_cons (frame_let b) fs) h e (fv_config (config_mk (trm_let t b) fs h e lv))) U"
proof -
  let ?c = "config_mk (trm_let t b) fs h e lv"
  let ?d = "config_mk t (stack_cons (frame_let b) fs) h e (fv_config ?c)"
  obtain T where
    inert: "inert md g" and heap: "heap_correspond md g e h"
    and stk: "ty_stack md g e T fs U" and stack_free: "all_tfree_k tfree_stack g fs v_ref"
    and trm: "ty_trm md g objctx_empty e (trm_let t b) T"
    and trm_free: "all_tfree_k tfree_trm g (trm_let t b) v_ref"
    and dom: "ctx_dom g |\<subseteq>| fv_config ?c"
    and stored_types: "ctx_collect_values fv_typ g |\<subseteq>| fv_config ?c"
    and result: "fv_typ U |\<subseteq>| fv_config ?c"
    and live: "\<exists>x. x |\<in>| lv" and seal: "\<forall>x. ctx_seal_rec 0 x g = g"
    and closed: "config_closed ?c" and result_closed: "rd_closed open_rec_typ U"
    using typed by (cases rule: ty_config.cases) auto
  obtain S L where head: "ty_trm md g objctx_empty e t S" and
    body: "\<forall>x. x |\<notin>| L \<longrightarrow>
       ty_trm md (ctx_push g x v_let S) objctx_empty e (open_rec_trm 0 x b) T"
    using ty_trm_let_inv[OF trm refl] by blast
  have stack: "ty_stack md g e S (stack_cons (frame_let b) fs) U"
    by (rule ty_stack.intros(2)[OF stk body])
  have head_free: "all_tfree_k tfree_trm g t v_ref"
    using trm_free unfolding all_tfree_k_def by (meson tfree_trm_let_l)
  have push_free: "all_tfree_k tfree_stack g (stack_cons (frame_let b) fs) v_ref"
    unfolding all_tfree_k_def
  proof (intro allI impI)
    fix x
    assume "tfree_stack x (stack_cons (frame_let b) fs)"
    then have "tfree_trm x b \<or> tfree_stack x fs"
      by (cases rule: tfree_stack.cases) auto
    then show "ctx_k g x v_ref"
      using stack_free trm_free unfolding all_tfree_k_def by (meson tfree_trm_let_r)
  qed
  have fv: "fv_config ?c |\<subseteq>| fv_config ?d" by simp
  have d_closed: "config_closed ?d"
    using closed by (cases rule: config_closed.cases) (auto simp: rd_closed_def intro: config_closed.intros)
  show ?thesis
    by (rule ty_config.intros[OF inert heap stack push_free head head_free refl
          fsubset_trans[OF dom fv] fsubset_trans[OF stored_types fv] fsubset_trans[OF result fv]
          _ seal d_closed result_closed]) (use live in auto)
qed



lemma well_typed_let_push_step:
  assumes "ty_config md g (config_mk (trm_let t b) fs h e lv) U"
    and "red (config_mk (trm_let t b) fs h e lv) d"
  shows "ty_config md g d U \<and>
      (\<forall>x. mut_reach md g d x \<longrightarrow> mut_reach md g (config_mk (trm_let t b) fs h e lv) x)"
  using assms(2,1)
  by (cases rule: red.cases)
     (auto simp del: fv_config.simps intro: ty_config_let_push mut_reach_let_push)


lemma record_member_subtype:
  "record_typ T L \<Longrightarrow> d \<in> set (record_members T) \<Longrightarrow>
    subtyp md g objctx_empty e T (typ_rcd d)"
proof (induction rule: record_typ.induct)
  case 1
  then show ?case by (auto intro: subtyp_refl)
next
  case (2 T L D)
  then show ?case
    by (auto intro: subtyp_and12 subtyp_trans[OF subtyp_and11])
qed

lemma exact_record_of_binding:
  assumes "mode_has_mutability' md" "inert md g" "renv_corr md g e" "ctx_ok g"
    "ctx_binds x T g"
  shows "\<exists>L. record_typ (exact_record g e x) L \<and>
    ty_var md g objctx_empty e x (exact_record g e x)"
proof -
  obtain R U L where eq: "T = typ_and (typ_bnd R) (mut_marker U)" and r: "record_typ R L"
    and indep: "typ_indep (avar_b 0) R"
    using inert_binding_shape[OF assms(2,1,5)] by blast
  have t: "ty_var md g objctx_empty e x (typ_and (typ_bnd R) (mut_marker U))"
    by (rule ty_var_var[OF assms(5)[unfolded eq]])
  have open_r: "ty_var md g objctx_empty e x (open_rec_typ 0 x R)"
    by (rule ty_rec_elim[OF ty_var_sub[OF t subtyp_and11] indep])
  let ?y = "canonical_location e x"
  have row: "exact_record g e x = open_rec_typ 0 ?y R"
    unfolding exact_record_def by (simp add: template_at_canonical_location[OF assms(3,4,1,5)[unfolded eq]])
  have same: "tyq_typ e (open_rec_typ 0 x R) (exact_record g e x)"
    unfolding row by (rule typ_indep_open_alias[OF indep canonical_alias refl])
  show ?thesis
    using open_record_type[OF r, of 0 ?y] ty_var_sub[OF open_r subtyp_tyq[OF same]]
    unfolding row by blast
qed

lemma exact_members_upper_typing:
  assumes mode: "mode_has_mutability' md" and ctx: "inert md g" "renv_corr md g e" "ctx_ok g"
    and m: "exact_members g e x l = Some (S,T)"
  shows "subtyp md g objctx_empty e (typ_sel (avar_f x) l (avar_f y)) (open_rec_typ 0 y T)"
proof (cases "\<exists>B. ctx_binds x B g")
  case False
  then have no_map: "map_of e x = None"
    using reference_location_types[OF ctx(2) _ ctx(3) mode, of x]
    by (cases "map_of e x") (auto simp: binds_def)
  have no_type: "bound_type g x = typ_top" by (rule bound_type_absent[OF False])
  have can: "canonical_location e x = x" by (simp add: canonical_location_def no_map)
  have row: "exact_record g e x = typ_top" by (simp add: exact_record_def can no_type)
  have "T = typ_top" using m by (cases l) (simp_all add: row no_type)
  then show ?thesis by (simp add: subtyp_top)
next
  case True
  then obtain B where b: "ctx_binds x B g" by blast
  show ?thesis
  proof (cases l)
    case (typ_label_normal n)
    obtain L where r: "record_typ (exact_record g e x) L"
      and t: "ty_var md g objctx_empty e x (exact_record g e x)"
      using exact_record_of_binding[OF mode ctx b] by blast
    have dec: "dec_typ l S T \<in> set (record_members (exact_record g e x))"
      using member_record_type_sound[of l "exact_record g e x" S T] m typ_label_normal by simp
    show ?thesis
      by (rule subtyp_sel1[OF ty_var_sub[OF t record_member_subtype[OF r dec]]])
  next
    case (typ_label_refcap a)
    then have l: "l = typ_label_refcap typ_refcap_mutability" by (cases a) simp
    obtain R U L where eq: "B = typ_and (typ_bnd R) (mut_marker U)"
      using inert_binding_shape[OF ctx(1) mode b] by blast
    have st: "S = typ_bot" "T = U" using m unfolding l by (simp_all add: bound_type_eq[OF b] eq)
    have "ty_var md g objctx_empty e x (typ_rcd (dec_typ l S T))"
      unfolding l st by (rule ty_var_sub[OF ty_var_var[OF b[unfolded eq]] subtyp_and12])
    then show ?thesis by (rule subtyp_sel1)
  qed
qed

inductive_simps tfree_syntax:
  "tfree_trm v (trm_var a)"
  "tfree_trm v (trm_read a l)"
  "tfree_trm v (trm_apply a b)"
  "tfree_trm v (trm_let t b)"
  "tfree_trm v (trm_lit l b)"
  "tfree_trm v (trm_write a l b)"
  "tfree_trm v (trm_call a l b)"
  "tfree_lit v (lit_fun T t)"
  "tfree_lit v (lit_obj T ds)"
  "tfree_def v (def_typ l T)"
  "tfree_def v (def_fld l a)"
  "tfree_def v (def_met l t)"
  "tfree_defs v defs_nil"
  "tfree_defs v (defs_cons ds d)"

lemma open_rec_avar_free:
  "open_rec_avar k x a = avar_f w \<Longrightarrow> a = avar_f w \<or> w = x"
  by (cases a) (auto split: if_splits)

lemma tfree_open_trm:
  "tfree_trm w (open_rec_trm k x t) \<Longrightarrow> tfree_trm w t \<or> w = x"
  and tfree_open_lit:
  "tfree_lit w (open_rec_lit k x l) \<Longrightarrow> tfree_lit w l \<or> w = x"
  and tfree_open_def:
  "tfree_def w (open_rec_def k x d) \<Longrightarrow> tfree_def w d \<or> w = x"
  and tfree_open_defs:
  "tfree_defs w (open_rec_defs k x ds) \<Longrightarrow> tfree_defs w ds \<or> w = x"
  by (induction t and l and d and ds arbitrary: k and k and k and k rule: trm.induct lit.induct decl.induct defs.induct)
     (auto simp: tfree_syntax dest: open_rec_avar_free)

lemma tfree_kept_open_trm:
  "tfree_trm w t \<Longrightarrow> tfree_trm w (open_rec_trm k x t)"
  and tfree_kept_open_lit:
  "tfree_lit w l \<Longrightarrow> tfree_lit w (open_rec_lit k x l)"
  and tfree_kept_open_def:
  "tfree_def w d \<Longrightarrow> tfree_def w (open_rec_def k x d)"
  and tfree_kept_open_defs:
  "tfree_defs w ds \<Longrightarrow> tfree_defs w (open_rec_defs k x ds)"
  by (induction t and l and d and ds arbitrary: k and k and k and k
      rule: trm.induct lit.induct decl.induct defs.induct)
     (auto simp: tfree_syntax)

lemma var_outside_fset:
  "\<exists>(x::var). x |\<notin>| L"
  by (metis finite_fset infinite_UNIV_nat UNIV_eq_I)

lemma ctx_vis_remove_binder:
  "(\<forall>x. x |\<notin>| L \<longrightarrow> ctx_vis (ctx_push g x k (A x)) w) \<Longrightarrow> ctx_vis g w"
proof -
  assume vis: "\<forall>x. x |\<notin>| L \<longrightarrow> ctx_vis (ctx_push g x k (A x)) w"
  obtain x where "x |\<notin>| L" and "x \<noteq> w"
    using var_outside_fset[of "finsert w L"] by auto
  then have "ctx_vis (ctx_push g x k (A x)) w" and "x \<noteq> w" using vis by auto
  then show ?thesis by (cases rule: ctx_vis.cases) auto
qed

lemma ctx_vis_method_only:
  assumes "mode_visibility' md = mode_visibility_hide_method"
    "ctx_vis (ctx_obj_met md g go x T z R) w"
  shows "w = x \<or> w = z"
  using assms
  by (cases go) (auto simp: ctx_obj_met_def elim!: ctx_vis.cases)

lemma method_no_free:
  assumes hides: "mode_visibility' md = mode_visibility_hide_method"
    and vis: "\<And>x z. x |\<notin>| L \<Longrightarrow> z |\<notin>| L \<Longrightarrow> z \<noteq> x \<Longrightarrow>
      tfree_trm w (open_rec_trm 0 x (open_rec_trm 1 z t)) \<Longrightarrow>
      ctx_vis (ctx_obj_met md g go x T z R) w"
  shows "\<not> tfree_trm w t"
proof
  assume root: "tfree_trm w t"
  obtain x where x: "x |\<notin>| L" "x \<noteq> w"
    using var_outside_fset[of "finsert w L"] by auto
  obtain z where z: "z |\<notin>| L" "z \<noteq> w" "z \<noteq> x"
    using var_outside_fset[of "finsert x (finsert w L)"] by auto
  have "tfree_trm w (open_rec_trm 0 x (open_rec_trm 1 z t))"
    by (rule tfree_kept_open_trm[OF tfree_kept_open_trm[OF root]])
  then have "ctx_vis (ctx_obj_met md g go x T z R) w" by (rule vis[OF x(1) z(1) z(3)])
  then have "w = x \<or> w = z" by (rule ctx_vis_method_only[OF hides])
  then show False using x z by auto
qed

lemma ctx_vis_open_let:
  assumes "\<forall>x. x |\<notin>| L \<longrightarrow> tfree_trm w (open_rec_trm 0 x b)
      \<longrightarrow> ctx_vis (ctx_push g x v_let T) w"
    and "tfree_trm w b"
  shows "ctx_vis g w"
proof (rule ctx_vis_remove_binder[where L=L and k=v_let and A="\<lambda>_. T"])
  show "\<forall>x. x |\<notin>| L \<longrightarrow> ctx_vis (ctx_push g x v_let T) w"
    using assms by (auto intro: tfree_kept_open_trm)
qed

lemma ctx_vis_open_object:
  assumes "\<forall>x. x |\<notin>| L \<longrightarrow> tfree_defs w (open_rec_defs 0 x ds)
      \<longrightarrow> ctx_vis (ctx_obj g (objctx_lit x T)) w"
    and "tfree_defs w ds"
  shows "ctx_vis g w"
proof (rule ctx_vis_remove_binder[where L=L and k=v_self and A="\<lambda>x. open_rec_typ 0 x T"])
  show "\<forall>x. x |\<notin>| L \<longrightarrow> ctx_vis (ctx_push g x v_self (open_rec_typ 0 x T)) w"
    using assms by (auto intro: tfree_kept_open_defs)
qed

lemma hidden_methods_no_functions:
  "mode_visibility' md = mode_visibility_hide_method \<Longrightarrow> \<not> mode_has_fun' md"
  by (cases md) (auto simp: mode_visibility'_def mode_has_fun'_def)

lemma typed_trm_free_visible:
  "ty_trm md g go e t T \<Longrightarrow> mode_visibility' md = mode_visibility_hide_method \<Longrightarrow>
    tfree_trm w t \<Longrightarrow> ctx_vis g w"
  and typed_lit_free_visible:
  "ty_lit md g go e l T \<Longrightarrow> mode_visibility' md = mode_visibility_hide_method \<Longrightarrow>
    tfree_lit w l \<Longrightarrow> ctx_vis g w"
  and typed_def_free_visible:
  "ty_def md g go e d D \<Longrightarrow> mode_visibility' md = mode_visibility_hide_method \<Longrightarrow>
    tfree_def w d \<Longrightarrow> ctx_vis (ctx_obj g go) w"
  and typed_defs_free_visible:
  "ty_defs md g go e ds T \<Longrightarrow> mode_visibility' md = mode_visibility_hide_method \<Longrightarrow>
    tfree_defs w ds \<Longrightarrow> ctx_vis (ctx_obj g go) w"
proof (induction rule: ty_trm_ty_lit_ty_def_ty_defs.inducts)
  case (ty_trm_let mode G E t T L b U)
  have h: "mode_visibility' mode = mode_visibility_hide_method" by (rule ty_trm_let.prems(1))
  have free: "tfree_trm w t \<or> tfree_trm w b" using ty_trm_let.prems(2) by (simp add: tfree_syntax)
  then show ?case
  proof
    assume "tfree_trm w t"
    then show ?thesis by (rule ty_trm_let.IH(1)[OF h])
  next
    assume b: "tfree_trm w b"
    show ?thesis
    proof (rule ctx_vis_open_let[OF _ b, where L=L and T=T], intro allI impI)
      fix x
      assume x: "x |\<notin>| L" and f: "tfree_trm w (open_rec_trm 0 x b)"
      have "mode_visibility' mode = mode_visibility_hide_method \<longrightarrow>
        tfree_trm w (open_rec_trm 0 x b) \<longrightarrow> ctx_vis (ctx_push G x v_let T) w"
        using ty_trm_let.IH(2)[rule_format, OF x] by blast
      then show "ctx_vis (ctx_push G x v_let T) w" using h f by blast
    qed
  qed
next
  case (ty_trm_lit mode G E l T L b U)
  have h: "mode_visibility' mode = mode_visibility_hide_method" using ty_trm_lit.prems by simp
  have free: "tfree_lit w l \<or> tfree_trm w b" using ty_trm_lit.prems by (simp add: tfree_syntax)
  then show ?case
  proof
    assume "tfree_lit w l"
    then show ?thesis by (rule ty_trm_lit.IH(1)[OF h])
  next
    assume "tfree_trm w b"
    moreover have "\<forall>x. x |\<notin>| L \<longrightarrow> tfree_trm w (open_rec_trm 0 x b)
      \<longrightarrow> ctx_vis (ctx_push G x v_let T) w"
      using ty_trm_lit.IH(2) h by blast
    ultimately show ?thesis by (rule ctx_vis_open_let[rotated])
  qed
next
  case ty_lit_fun
  then show ?case by (meson hidden_methods_no_functions)
next
  case (ty_lit_obj L mode G T E ds)
  have h: "mode_visibility' mode = mode_visibility_hide_method" by (rule ty_lit_obj.prems(1))
  have free: "tfree_defs w ds" using ty_lit_obj.prems(2) by (simp add: tfree_syntax)
  show ?case
  proof (rule ctx_vis_open_object[OF _ free, where L=L and T=T], intro allI impI)
    fix x
    assume x: "x |\<notin>| L" and f: "tfree_defs w (open_rec_defs 0 x ds)"
    have "mode_visibility' mode = mode_visibility_hide_method \<longrightarrow>
      tfree_defs w (open_rec_defs 0 x ds) \<longrightarrow> ctx_vis (ctx_obj G (objctx_lit x T)) w"
      using ty_lit_obj.IH[rule_format, OF x] by blast
    then show "ctx_vis (ctx_obj G (objctx_lit x T)) w" using h f by blast
  qed
next
  case (ty_def_met L mode G Go TZ TC E t TR m)
  have h: "mode_visibility' mode = mode_visibility_hide_method" by (rule ty_def_met.prems(1))
  have free: "tfree_trm w t" using ty_def_met.prems(2) by (simp add: tfree_syntax)
  have "\<not> tfree_trm w t"
  proof (rule method_no_free[OF h, where L=L and g=G and go=Go and T=TZ and R=TC])
    fix x z
    assume x: "x |\<notin>| L" and z: "z |\<notin>| L" and neq: "z \<noteq> x"
      and f: "tfree_trm w (open_rec_trm 0 x (open_rec_trm 1 z t))"
    have "mode_visibility' mode = mode_visibility_hide_method \<longrightarrow>
      tfree_trm w (open_rec_trm 0 x (open_rec_trm 1 z t)) \<longrightarrow>
      ctx_vis (ctx_obj_met mode G Go x TZ z TC) w"
      using ty_def_met.IH[rule_format, OF x neq z] by blast
    then show "ctx_vis (ctx_obj_met mode G Go x TZ z TC) w" using h f by blast
  qed
  with free show ?case by contradiction
qed (auto simp: tfree_syntax)

lemma typed_method_no_free:
  assumes "ty_def md g go e (def_met m t) D"
    and "mode_visibility' md = mode_visibility_hide_method"
  shows "\<not> tfree_trm w t"
proof -
  obtain T R L U where
    a: "\<And>x z. x |\<notin>| L \<Longrightarrow> z |\<notin>| L \<Longrightarrow> z \<noteq> x \<Longrightarrow>
      ty_trm md (ctx_obj_met md g go x T z R) objctx_empty e
        (open_rec_trm 0 x (open_rec_trm 1 z t)) (open_rec_typ 0 x (open_rec_typ 1 z U))"
    using assms(1) by (cases rule: ty_def.cases) blast+
  show ?thesis
  proof (rule method_no_free[OF assms(2), where g=g and go=go and T=T and R=R and L=L])
    fix x z
    assume "x |\<notin>| L" "z |\<notin>| L" "z \<noteq> x"
      and source: "tfree_trm w (open_rec_trm 0 x (open_rec_trm 1 z t))"
    then have "ty_trm md (ctx_obj_met md g go x T z R) objctx_empty e
        (open_rec_trm 0 x (open_rec_trm 1 z t)) (open_rec_typ 0 x (open_rec_typ 1 z U))" by (blast intro: a)
    then show "ctx_vis (ctx_obj_met md g go x T z R) w"
      by (rule typed_trm_free_visible[OF _ assms(2) source])
  qed
qed

lemma ty_defs_find:
  "ty_trm md g go e t T \<Longrightarrow> True"
  and "ty_lit md g go e l T \<Longrightarrow> True"
  and "ty_def md g go e d D \<Longrightarrow> True"
  and ty_defs_find_member:
  "ty_defs md g go e ds T \<Longrightarrow> defs_has ds d \<Longrightarrow> \<exists>D. ty_def md g go e d D"
  by (induction rule: ty_trm_ty_lit_ty_def_ty_defs.inducts)
     (auto simp: defs_has_def split: if_splits)

lemma config_method_no_free:
  assumes typed: "ty_config md g (config_mk t fs h e lv) U"
    and obj: "binds y (item_obj ds) h"
    and meth: "defs_has ds (def_met m b)"
    and hidden: "mode_visibility' md = mode_visibility_hide_method"
  shows "\<not> tfree_trm w b"
proof -
  have "heap_correspond md g e h" using typed by (cases rule: ty_config.cases) auto
  then have item: "ty_item_s md g e h y"
    using binds_in_dom_env[OF obj] by (simp add: heap_correspond_def)
  then obtain S T where defs: "ty_defs md g (objctx_heap y S) e ds T"
    using obj by (cases rule: ty_item_s.cases) (auto simp: binds_def)
  obtain D where "ty_def md g (objctx_heap y S) e (def_met m b) D"
    using ty_defs_find_member[OF defs meth] by blast
  then show ?thesis by (rule typed_method_no_free[OF _ hidden])
qed

lemma mut_reach_call_backward:
  assumes reached: "mut_reach md g
      (config_mk (open_rec_trm 0 v (open_rec_trm 1 w b)) fs h e lv') z"
    and "ty_config md g (config_mk (trm_call (avar_f w) m (avar_f v)) fs h e lv) U"
    and "binds y (item_obj ds) h" and "defs_has ds (def_met m b)"
    and "mode_visibility' md = mode_visibility_hide_method"
  shows "mut_reach md g (config_mk (trm_call (avar_f w) m (avar_f v)) fs h e lv) z"
proof (rule mut_reach_same_heap[OF reached])
  fix x
  assume src: "tfree_trm x (open_rec_trm 0 v (open_rec_trm 1 w b)) \<or> tfree_stack x fs"
  have "\<not> tfree_trm x b" by (rule config_method_no_free[OF assms(2-5)])
  then show "tfree_trm x (trm_call (avar_f w) m (avar_f v)) \<or> tfree_stack x fs"
    using src by (auto simp: tfree_syntax dest: tfree_open_trm)
qed

lemma mut_reach_let_var:
  assumes "mut_reach md g (config_mk (open_rec_trm 0 x b) fs h e lv') z"
  shows "mut_reach md g (config_mk (trm_var (avar_f x)) (stack_cons (frame_let b) fs) h e lv) z"
proof (rule mut_reach_same_heap[OF assms])
  fix w
  assume "tfree_trm w (open_rec_trm 0 x b) \<or> tfree_stack w fs"
  then have "tfree_trm w b \<or> w = x \<or> tfree_stack w fs"
    by (elim disjE) (rule disjE[OF tfree_open_trm], assumption, blast, blast, blast)
  then show "tfree_trm w (trm_var (avar_f x)) \<or> tfree_stack w (stack_cons (frame_let b) fs)"
    by (blast intro: tfree_stack_cons_l tfree_stack_cons_r tfree_trm_var)
qed


fun heap_of where
  "heap_of (config_mk t fs h e lv) = h"

lemma typed_step_keeps_object:
  assumes "mode_has_mutability' md" "ty_config md g c U" "red c d" "binds y i (heap_of c)"
  shows "binds y i (heap_of d) \<or> mut_reach md g c y"
proof (cases c; cases d)
  fix t fs h e lv t' fs' h' e' lv'
  assume c: "c = config_mk t fs h e lv" and d: "d = config_mk t' fs' h' e' lv'"
  have "binds y i h' \<or> mut_reach md g (config_mk t fs h e lv) y"
    by (rule typed_step_keeps_binding[OF assms(1) assms(2)[unfolded c]
       assms(3)[unfolded c d] assms(4)[unfolded c heap_of.simps]])
  then show ?thesis unfolding c d heap_of.simps by assumption
qed

lemma red_closure_protected_object:
  assumes step: "\<And>g c d. ty_config md g c U \<Longrightarrow> red c d \<Longrightarrow>
      \<exists>g'. ty_config md g' d U \<and>
        (binds y i (heap_of c) \<longrightarrow> mut_reach md g' d y \<longrightarrow> mut_reach md g c y)"
    and mode: "mode_has_mutability' md"
    and path: "red_closure a n b"
    and typed: "ty_config md f a U"
    and binding: "binds y i (heap_of a)" and protected: "\<not> mut_reach md f a y"
  shows "\<exists>g. ty_config md g b U \<and> binds y i (heap_of b) \<and> \<not> mut_reach md g b y"
  using path typed binding protected
proof (induction rule: red_closure.induct)
  case 1
  then show ?case by blast
next
  case (2 a n b c)
  obtain g where t: "ty_config md g b U" and bind: "binds y i (heap_of b)"
    and protect: "\<not> mut_reach md g b y"
    using "2.IH" "2.prems" by blast
  have "binds y i (heap_of c)"
    using typed_step_keeps_object[OF mode t "2.hyps"(2) bind] protect by blast
  moreover obtain g' where "ty_config md g' c U" "\<not> mut_reach md g' c y"
    using step[OF t "2.hyps"(2)] bind protect by blast
  ultimately show ?case by blast
qed


theorem immutability_guarantee:
  "mode_has_mutability' md \<Longrightarrow> binds y (item_obj ds) h1 \<Longrightarrow> ty_config md f (config_mk t1 fs1 h1 e1 l1) u \<Longrightarrow> red_closure (config_mk t1 fs1 h1 e1 l1) n (config_mk t2 fs2 h2 e2 l2) \<Longrightarrow> binds y (item_obj ds) h2 \<or> mut_reach md f (config_mk t1 fs1 h1 e1 l1) y"
  sorry
end
