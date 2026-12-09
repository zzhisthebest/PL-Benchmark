theory Task
  imports Rodot_Typed_Steps Rodot_Simulation
begin

inductive config_initial where "config_initial t (config_mk t stack_nil [] [] lv)"


fun runtime_binding :: "var \<Rightarrow> ctx \<Rightarrow> (varkind \<times> typ) option" where
  "runtime_binding x ctx_empty = None"
| "runtime_binding x (ctx_push g y k t) = (if x = y then Some (k,t) else runtime_binding x g)"
| "runtime_binding x (ctx_stop g) = None"
| "runtime_binding x (ctx_hide g) = runtime_binding x g"

inductive_simps shape_binding_simps:
  "ctx_binds x T ctx_empty"
  "ctx_binds x T (ctx_push g y k U)"
  "ctx_binds x T (ctx_stop g)"
  "ctx_binds x T (ctx_hide g)"

lemma runtime_binding_ctx_binds:
  "ctx_binds x T g \<longleftrightarrow> (\<exists>k. runtime_binding x g = Some (k,T))"
  by (induction g) (auto simp: shape_binding_simps)

lemma runtime_binding_in_domain:
  "runtime_binding x g = Some (k,T) \<Longrightarrow> x |\<in>| ctx_dom g"
  by (induction g) (auto split: if_splits)

lemma runtime_binding_in_kind_domain:
  assumes "ctx_ok g" "ctx_weakens g"
  shows "x |\<in>| ctx_kdom k g \<longleftrightarrow> (\<exists>T. runtime_binding x g = Some (k,T))"
  using assms
proof (induction g rule: ctx.induct)
  case ctx_empty
  then show ?case by simp
next
  case (ctx_push g y j U)
  from ctx_push.prems obtain fresh: "y |\<notin>| ctx_dom g" and aux: "ctx_ok g" "ctx_weakens g"
    by (auto elim: ctx_ok.cases ctx_weakens.cases)
  from fresh ctx_push.IH[OF aux] runtime_binding_in_domain
  show ?case by (cases "x=y") auto
next
  case (ctx_stop g)
  then show ?case by (auto elim: ctx_weakens.cases)
next
  case (ctx_hide g)
  then show ?case by (auto elim: ctx_weakens.cases)
qed

lemma binding_after_runtime_binding:
  "ctx_binds_k_after x k T g h \<Longrightarrow> runtime_binding x g = Some (k,T)"
  by (induction rule: ctx_binds_k_after.induct) auto

lemma binding_after_preserves_prefix:
  "ctx_binds_k_after w j U g h \<Longrightarrow> ctx_ok g \<Longrightarrow>
   runtime_binding x h = Some (k,T) \<Longrightarrow> runtime_binding x g = Some (k,T)"
  by (induction rule: ctx_binds_k_after.induct)
     (auto elim: ctx_ok.cases dest: runtime_binding_in_domain)

lemma binds_in_environment_domain:
  assumes "binds x y e"
  shows "x |\<in>| dom_env e"
proof -
  from assms have "(x,y) \<in> set e" unfolding binds_def by (rule map_of_SomeD)
  then show ?thesis
    by (force simp: dom_env_def fset_of_list_elem simp del: fset_of_list_map)
qed

lemma environment_domain_has_binding:
  assumes "x |\<in>| dom_env e"
  shows "(\<exists>y. binds x y e)"
proof -
  from assms have "map_of e x \<noteq> None"
    by (simp add: dom_env_def fset_of_list_elem map_of_eq_None_iff del: fset_of_list_map)
  then show ?thesis by (cases "map_of e x") (auto simp: binds_def)
qed

lemma renv_corr_runtime_bindings:
  assumes "renv_corr md g e" "ctx_ok g" "binds w y e"
  shows "\<exists>Tw Ty. runtime_binding w g = Some (v_ref,Tw) \<and>
    runtime_binding y g = Some (v_loc,Ty) \<and> typ_corr md Tw Ty"
  using assms
proof (induction rule: renv_corr.induct[case_names base entry])
  case base
  then show ?case by (simp add: binds_def)
next
  case (entry w0 Tw g gp y0 Ty j md e)
  show ?case
  proof (cases "w=w0")
    case True
    with entry have "y=y0" by (simp add: binds_def)
    from True this binding_after_runtime_binding[OF entry.hyps(1)]
      binding_after_preserves_prefix[OF entry.hyps(1) entry.prems(1) binding_after_runtime_binding[OF entry.hyps(2)]]
      entry.hyps(3) show ?thesis by blast
  next
    case False
    with entry.prems(2) have "binds w y e" by (simp add: binds_def)
    from entry.IH[OF entry.prems(1) this] show ?thesis .
  qed
qed

definition runtime_owner where
  "runtime_owner e x = (case map_of e x of Some y \<Rightarrow> y | None \<Rightarrow> x)"

lemma runtime_location_is_not_reference:
  "heap_correspond md g e h \<Longrightarrow> runtime_binding y g = Some (v_loc,T) \<Longrightarrow>
   map_of e y = None"
proof (rule ccontr)
  assume heap: "heap_correspond md g e h" and loc: "runtime_binding y g = Some (v_loc,T)"
    and "map_of e y \<noteq> None"
  then obtain z where yz: "binds y z e" by (cases "map_of e y") (auto simp: binds_def)
  from renv_corr_runtime_bindings[OF _ _ yz] heap obtain Ts where "runtime_binding y g = Some (v_ref,Ts)"
    unfolding heap_correspond_def by blast
  with loc show False by simp
qed

lemma runtime_owner_binding:
  assumes heap: "heap_correspond md g e h" and bind: "binds x y e"
  shows "runtime_owner e x = y" and "runtime_owner e y = y"
proof -
  show "runtime_owner e x = y" using bind by (simp add: runtime_owner_def binds_def)
  from renv_corr_runtime_bindings[OF _ _ bind] heap obtain T where
    "runtime_binding y g = Some (v_loc,T)" unfolding heap_correspond_def by blast
  from runtime_location_is_not_reference[OF heap this]
  show "runtime_owner e y = y" by (simp add: runtime_owner_def)
qed

lemma runtime_owner_tyq:
  assumes "tyq_var e x y" and "heap_correspond md g e h"
  shows "runtime_owner e x = runtime_owner e y"
  using assms
  by (induction rule: tyq_var.induct) (auto simp: runtime_owner_binding)

lemma runtime_capability_mode:
  "mode_has_mutability' md \<Longrightarrow> \<not> mode_has_fun' md"
  "mode_has_mutability' md \<Longrightarrow> mode_refcap_corr' md = mode_refcap_corr_ref_mutability"
  by (cases md; simp add: mode_has_mutability'_def mode_has_fun'_def mode_refcap_corr'_def)+

lemma runtime_reference_canonical_types:
  assumes mut: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and bind: "binds w y e"
  shows "\<exists>r U. runtime_binding w g = Some (v_ref,typ_and (typ_bnd r) (mut_marker U)) \<and>
       runtime_binding y g = Some (v_loc,typ_and (typ_bnd r) (mut_marker typ_bot))"
proof -
  from heap have "renv_corr md g e" "ctx_ok g" by (simp_all add: heap_correspond_def)
  from renv_corr_runtime_bindings[OF this bind] obtain Tw Ty where
    w: "runtime_binding w g = Some (v_ref,Tw)" and y: "runtime_binding y g = Some (v_loc,Ty)"
    and corr: "typ_corr md Tw Ty" by blast
  from corr runtime_capability_mode[OF mut] w y
  show ?thesis by (cases rule: typ_corr.cases) auto
qed

fun declared_type :: "label \<Rightarrow> typ \<Rightarrow> dec option" where
  "declared_type l (typ_rcd d) = (if dec_label d = l then Some d else None)"
| "declared_type l (typ_and S T) =
    (case declared_type l T of None \<Rightarrow> declared_type l S | Some d \<Rightarrow> Some d)"
| "declared_type l _ = None"

lemma typed_declaration_label:
  "ty_def md g go e d D \<Longrightarrow> def_label d = dec_label D"
  by (cases rule: ty_def.cases) auto

lemma typed_declarations_lookup:
  "ty_trm md g go e t T \<Longrightarrow> True"
  "ty_lit md g go e l T \<Longrightarrow> True"
  "ty_def md g go e d D \<Longrightarrow> True"
  "ty_defs md g go e ds T \<Longrightarrow> get_def label ds = Some decl \<Longrightarrow>
    (\<exists>D. declared_type label T = Some D \<and> ty_def md g go e decl D)"
  by (induction rule: ty_trm_ty_lit_ty_def_ty_defs.inducts)
     (auto split: if_splits dest!: typed_declaration_label)

lemma typed_declarations_lookup_reverse:
  "ty_trm md g go e t T \<Longrightarrow> True"
  "ty_lit md g go e l T \<Longrightarrow> True"
  "ty_def md g go e d D \<Longrightarrow> True"
  "ty_defs md g go e ds T \<Longrightarrow> declared_type label T = Some dec \<Longrightarrow>
    (\<exists>d. get_def label ds = Some d \<and> ty_def md g go e d dec)"
  by (induction rule: ty_trm_ty_lit_ty_def_ty_defs.inducts)
     (auto split: if_splits dest!: typed_declaration_label)

lemma runtime_object_declarations:
  assumes mut: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and bind: "binds w y e"
  shows "\<exists>r U ds.
    runtime_binding w g = Some (v_ref,typ_and (typ_bnd r) (mut_marker U)) \<and>
    runtime_binding y g = Some (v_loc,typ_and (typ_bnd r) (mut_marker typ_bot)) \<and>
    binds y (item_obj ds) h \<and>
    ty_defs md g (objctx_heap y r) e ds (open_rec_typ 0 y r)"
proof -
  from runtime_reference_canonical_types[OF mut heap bind] obtain r U where
    w: "runtime_binding w g = Some (v_ref,typ_and (typ_bnd r) (mut_marker U))"
    and y: "runtime_binding y g = Some (v_loc,typ_and (typ_bnd r) (mut_marker typ_bot))" by blast
  have "y |\<in>| ctx_kdom v_loc g"
    using runtime_binding_in_kind_domain heap y by (auto simp: heap_correspond_def)
  then have "y |\<in>| dom_env h" using heap by (simp add: heap_correspond_def)
  then have "ty_item_s md g e h y" using heap by (simp add: heap_correspond_def)
  then obtain s v ds where
    "ctx_binds y (typ_and (typ_bnd s) v) g" and
    "binds y (item_obj ds) h" and
    "ty_defs md g (objctx_heap y s) e ds (open_rec_typ 0 y s)"
    using runtime_capability_mode(1)[OF mut] by (cases rule: ty_item_s.cases) auto
  with w y show ?thesis using runtime_binding_ctx_binds by (auto simp: runtime_binding_ctx_binds)
qed

lemma runtime_method_declared_signature:
  assumes "mode_has_mutability' md" "heap_correspond md g e h" "binds w y e"
    and "binds y (item_obj ds) h" and "defs_has ds (def_met l b)"
  shows "\<exists>r U C Z R.
    runtime_binding w g = Some (v_ref,typ_and (typ_bnd r) (mut_marker U)) \<and>
    declared_type (label_met l) (open_rec_typ 0 y r) = Some (dec_met l C Z R) \<and>
    ty_def md g (objctx_heap y r) e (def_met l b) (dec_met l C Z R)"
proof -
  from runtime_object_declarations[OF assms(1-3)] obtain r U ds' where
    w: "runtime_binding w g = Some (v_ref,typ_and (typ_bnd r) (mut_marker U))"
    and obj: "binds y (item_obj ds') h"
    and defs: "ty_defs md g (objctx_heap y r) e ds' (open_rec_typ 0 y r)" by blast
  from obj assms(4) have "ds'=ds" by (simp add: binds_def)
  with assms(5) have "get_def (label_met l) ds' = Some (def_met l b)" by (simp add: defs_has_def)
  from typed_declarations_lookup(4)[OF defs this] obtain D where
    decl: "declared_type (label_met l) (open_rec_typ 0 y r) = Some D" and
    typed: "ty_def md g (objctx_heap y r) e (def_met l b) D" by blast
  from typed obtain C Z R where "D = dec_met l C Z R" by (cases rule: ty_def.cases) auto
  with w decl typed show ?thesis by blast
qed


lemma opened_declaration_label [simp]:
  "dec_label (open_rec_dec n x d) = dec_label d"
  by (cases d) simp_all

lemma sealed_declaration_label [simp]:
  "dec_label (seal_rec_dec n x d) = dec_label d"
  by (cases d) simp_all

lemma declared_type_opening:
  "declared_type l (open_rec_typ n x T) = map_option (open_rec_dec n x) (declared_type l T)"
  by (induction T rule: typ.induct) (auto split: option.splits)

lemma declared_type_sealing:
  "declared_type l (seal_rec_typ n x T) = map_option (seal_rec_dec n x) (declared_type l T)"
  by (induction T rule: typ.induct) (auto split: option.splits)

lemma sealed_runtime_binding:
  "runtime_binding x (ctx_seal_rec n z g) =
    map_option (\<lambda>(k,T). (k,seal_rec_typ n z T)) (runtime_binding x g)"
  by (induction g) (auto split: option.splits)

lemma seal_opens_at_boundary_avar:
  "seal_rec_avar n z (open_rec_avar n y a) = open_rec_avar n y (seal_rec_avar (Suc n) z a)"
  by (cases a) auto

lemma seal_opens_at_boundary:
  "seal_rec_typ n z (open_rec_typ n y T) = open_rec_typ n y (seal_rec_typ (Suc n) z T)"
  "seal_rec_dec n z (open_rec_dec n y d) = open_rec_dec n y (seal_rec_dec (Suc n) z d)"
  by (induction T and d arbitrary: n and n rule: typ.induct dec.induct)
     (simp_all add: seal_opens_at_boundary_avar)

lemma runtime_canonical_shape_sealed:
  assumes lookup: "runtime_binding y g = Some (k,typ_and (typ_bnd r) s)"
    and closed: "ctx_seal_rec 0 z g = g"
  shows "seal_rec_typ 1 z r = r"
proof -
  have "runtime_binding y (ctx_seal_rec 0 z g) =
        Some (k,typ_and (typ_bnd (seal_rec_typ 1 z r)) (seal_rec_typ 0 z s))"
    using lookup by (simp add: sealed_runtime_binding)
  with lookup closed show ?thesis by simp
qed

lemma runtime_member_payload_sealed:
  assumes binding: "runtime_binding y g = Some (k,typ_and (typ_bnd r) s)"
    and closed: "\<forall>z. ctx_seal_rec 0 z g = g"
    and member: "declared_type (label_typ (typ_label_normal l)) (open_rec_typ 0 y r) =
                 Some (dec_typ (typ_label_normal l) S T)"
  shows "seal_rec_typ 1 z S = S" "seal_rec_typ 1 z T = T"
proof -
  from member obtain d where raw: "declared_type (label_typ (typ_label_normal l)) r = Some d"
    and opened: "open_rec_dec 0 y d = dec_typ (typ_label_normal l) S T"
    by (auto simp: declared_type_opening split: option.splits)
  from runtime_canonical_shape_sealed[OF binding closed[rule_format, of z]] raw
  have sealed: "seal_rec_dec 1 z d = d" by (metis declared_type_sealing option.inject option.simps(9))
  have sealed_suc: "seal_rec_dec (Suc 0) z d = d" using sealed by (simp only: One_nat_def)
  have "seal_rec_dec 0 z (open_rec_dec 0 y d) = open_rec_dec 0 y d"
    by (simp only: seal_opens_at_boundary(2) sealed_suc)
  with opened have "seal_rec_dec 0 z (dec_typ (typ_label_normal l) S T) = dec_typ (typ_label_normal l) S T"
    by simp
  then show "seal_rec_typ 1 z S = S" "seal_rec_typ 1 z T = T" by simp_all
qed

lemma runtime_nominal_member_has_exact_payload:
  assumes mut: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and closed: "\<forall>z. ctx_seal_rec 0 z g = g" and bind: "binds w y e"
    and loc: "runtime_binding y g = Some (v_loc,typ_and (typ_bnd r) (mut_marker typ_bot))"
    and member: "declared_type (label_typ (typ_label_normal l)) (open_rec_typ 0 y r) =
                 Some (dec_typ (typ_label_normal l) S T)"
  shows "S=T" "\<forall>z. seal_rec_typ 1 z T = T"
proof -
  from runtime_object_declarations[OF mut heap bind] loc obtain ds where
    "ty_defs md g (objctx_heap y r) e ds (open_rec_typ 0 y r)" by auto
  from typed_declarations_lookup_reverse(4)[OF this member] obtain d where
    "ty_def md g (objctx_heap y r) e d (dec_typ (typ_label_normal l) S T)" by blast
  then show "S=T" by (cases rule: ty_def.cases) auto
  from runtime_member_payload_sealed(2)[OF loc closed member] show "\<forall>z. seal_rec_typ 1 z T = T" by blast
qed

lemma qualified_declarations_lookup:
  "tyq_typ e S T \<Longrightarrow> rel_option (\<lambda>d D. tyq_typ e (typ_rcd d) (typ_rcd D))
    (declared_type l S) (declared_type l T)"
proof (induction rule: tyq_typ.induct)
  case (tyq_typ_andor K e S1 T1 S2 T2)
  from tyq_typ_andor.hyps(1) tyq_typ_andor.IH show ?case
    by (cases rule: typ_andor.cases)
       (auto split: option.splits elim: option.rel_cases)
qed (auto elim: typ_nulary.cases split: if_splits intro: tyq_typ.intros)

lemma qualified_open_declarations:
  assumes aligned: "tyq_typ e (open_rec_typ 0 w r) (open_rec_typ 0 y r)"
    and method: "declared_type (label_met l) (open_rec_typ 0 y r) = Some (dec_met l C Z R)"
  shows "\<exists>C' Z' R'. declared_type (label_met l) (open_rec_typ 0 w r) = Some (dec_met l C' Z' R') \<and>
      tyq_typ e (typ_rcd (dec_met l C' Z' R')) (typ_rcd (dec_met l C Z R))"
proof -
  from qualified_declarations_lookup[OF aligned, of "label_met l"] method
  obtain D where decl: "declared_type (label_met l) (open_rec_typ 0 w r) = Some D"
      and eq: "tyq_typ e (typ_rcd D) (typ_rcd (dec_met l C Z R))"
    by (auto elim: option.rel_cases)
  from eq obtain C' Z' R' where "D = dec_met l C' Z' R'"
    by (cases rule: tyq_typ.cases) (auto elim: typ_andor.cases typ_nulary.cases)
  with decl eq show ?thesis by blast
qed


lemma different_openings_commute_avar:
  "j \<noteq> k \<Longrightarrow> open_rec_avar j z (open_rec_avar k x a) =
   open_rec_avar k x (open_rec_avar j z a)"
  by (cases a) auto

lemma different_openings_commute:
  "j \<noteq> k \<Longrightarrow> open_rec_typ j z (open_rec_typ k x T) =
   open_rec_typ k x (open_rec_typ j z T)"
  "j \<noteq> k \<Longrightarrow> open_rec_dec j z (open_rec_dec k x d) =
   open_rec_dec k x (open_rec_dec j z d)"
  by (induction T and d arbitrary: j k and j k rule: typ.induct dec.induct)
     (auto simp: different_openings_commute_avar)

lemma type_size_after_opening:
  "size (open_rec_typ n x T) = size T"
  "size (open_rec_dec n x d) = size d"
  by (induction T and d arbitrary: n and n rule: typ.induct dec.induct) auto

lemma opening_keeps_other_bound_name:
  "k \<noteq> n \<Longrightarrow> (avar_b n = open_rec_avar k x a) \<longleftrightarrow> avar_b n = a"
  by (cases a) auto

lemma opening_keeps_other_index_independent:
  assumes "typ_indep a T" "a = avar_b n" "k \<noteq> n"
  shows "typ_indep (avar_b n) (open_rec_typ k x T)"
  using assms
proof (induction arbitrary: n k rule: typ_indep.induct)
  case (typ_indep_nulary T v)
  from typ_indep_nulary.hyps show ?case
    by (cases rule: typ_nulary.cases) (auto intro: typ_indep.intros(1) typ_nulary.intros)
next
  case typ_indep_sel
  then show ?case by (auto simp: opening_keeps_other_bound_name intro!: typ_indep.intros(9))
next
  case typ_indep_sel_normal
  then show ?case by (auto simp: opening_keeps_other_bound_name intro!: typ_indep.intros(10))
qed (auto intro: typ_indep.intros)

inductive_simps independence_shapes:
  "typ_indep v (typ_sel a l b)"
  "typ_indep (avar_b n) (typ_and S T)"
  "typ_indep (avar_b n) (typ_or S T)"
  "typ_indep (avar_b n) (typ_fun S T)"
  "typ_indep (avar_b n) (typ_bnd T)"
  "typ_indep (avar_b n) (typ_rcd (dec_typ l S T))"
  "typ_indep (avar_b n) (typ_rcd (dec_fld l S T))"
  "typ_indep (avar_b n) (typ_rcd (dec_met l C S T))"

lemma independent_selection_opening_qualifies:
  assumes "typ_indep (avar_b n) (typ_sel a l b)" and "tyq_var e x y"
  shows "tyq_typ e (open_rec_typ n x (typ_sel a l b)) (open_rec_typ n y (typ_sel a l b))"
  using assms
  by (cases a; cases b; cases l)
     (auto simp: independence_shapes elim!: typ_nulary.cases intro!: tyq_typ_sel_normal tyq_typ_sel)

lemma independent_openings_qualify:
  assumes same_object: "tyq_var e x y" and indep: "typ_indep (avar_b n) T"
  shows "tyq_typ e (open_rec_typ n x T) (open_rec_typ n y T)"
  using indep
proof (induction T arbitrary: n rule: measure_induct_rule[of size])
  case (less T)
  have plain: "\<And>U k. size U < size T \<Longrightarrow> typ_indep (avar_b k) U \<Longrightarrow>
    tyq_typ e (open_rec_typ k x U) (open_rec_typ k y U)"
    using less.IH by blast
  have one: "\<And>U k j z. size U < size T \<Longrightarrow> typ_indep (avar_b k) U \<Longrightarrow> j \<noteq> k \<Longrightarrow>
    tyq_typ e (open_rec_typ j z (open_rec_typ k x U)) (open_rec_typ j z (open_rec_typ k y U))"
  proof -
    fix U k j z
    assume size: "size U < size T" and indep: "typ_indep (avar_b k) U" and distinct: "j \<noteq> k"
    have "size (open_rec_typ j z U) < size T" using size by (simp add: type_size_after_opening)
    from plain[OF this opening_keeps_other_index_independent[OF indep refl distinct]]
    show "tyq_typ e (open_rec_typ j z (open_rec_typ k x U)) (open_rec_typ j z (open_rec_typ k y U))"
      by (simp add: different_openings_commute(1)[OF distinct])
  qed
  have two: "\<And>U k j i z w. size U < size T \<Longrightarrow> typ_indep (avar_b k) U \<Longrightarrow>
    j \<noteq> k \<Longrightarrow> i \<noteq> k \<Longrightarrow>
    tyq_typ e (open_rec_typ j z (open_rec_typ i w (open_rec_typ k x U)))
              (open_rec_typ j z (open_rec_typ i w (open_rec_typ k y U)))"
  proof -
    fix U k j i z w
    assume size: "size U < size T" and indep: "typ_indep (avar_b k) U"
      and j: "j \<noteq> k" and i: "i \<noteq> k"
    have "size (open_rec_typ i w U) < size T" using size by (simp add: type_size_after_opening)
    from one[OF this opening_keeps_other_index_independent[OF indep refl i] j, of z]
    show "tyq_typ e (open_rec_typ j z (open_rec_typ i w (open_rec_typ k x U)))
                    (open_rec_typ j z (open_rec_typ i w (open_rec_typ k y U)))"
      by (simp add: different_openings_commute(1)[OF i])
  qed
  from less.prems show ?case
  proof (cases T)
    case (typ_rcd d)
    with less.prems show ?thesis
      by (cases d) (auto simp: independence_shapes elim!: typ_nulary.cases intro!: tyq_typ_typ tyq_typ_fld tyq_typ_met plain one two)
  next
    case (typ_sel a l b)
    with less.prems same_object show ?thesis using independent_selection_opening_qualifies by blast
  qed (auto simp: independence_shapes elim!: typ_nulary.cases intro!: tyq_typ_nulary typ_nulary.intros
      tyq_typ_andor[OF typ_andor.intros(1)] tyq_typ_andor[OF typ_andor.intros(2)] tyq_typ_fun tyq_typ_bnd plain one)
qed

lemma inert_runtime_binding:
  "inert md g \<Longrightarrow> runtime_binding x g = Some (k,T) \<Longrightarrow> inert_typ md T k"
  by (induction rule: inert.induct) (auto split: if_splits)

lemma declared_component_subtyping:
  "declared_type label T = Some D \<Longrightarrow> subtyp md g objctx_empty e T (typ_rcd D)"
proof (induction T rule: typ.induct)
  case (typ_and S U)
  from typ_and.prems consider "declared_type label S = Some D" | "declared_type label U = Some D"
    by (auto split: option.splits)
  then show ?case
  proof cases
    case 1
    from typ_and.IH(1)[OF 1] show ?thesis using subtyp_and11 by (meson subtyp_trans)
  next
    case 2
    from typ_and.IH(2)[OF 2] show ?thesis using subtyp_and12 by (meson subtyp_trans)
  qed
qed (auto intro: subtyp_refl split: if_splits)

lemma declared_runtime_method_type:
  assumes mut: "mode_has_mutability' md" and inert: "inert md g"
    and bind: "binds w y e"
    and canonical: "runtime_binding w g = Some (v_ref, typ_and (typ_bnd r) (mut_marker U))"
    and declared: "declared_type l (open_rec_typ 0 y r) = Some D"
  shows "ty_var md g objctx_empty e w (typ_rcd D)"
proof -
  from inert_runtime_binding[OF inert canonical] runtime_capability_mode(1)[OF mut]
  have indep: "typ_indep (avar_b 0) r" by (cases rule: inert_typ.cases) auto
  from runtime_binding_ctx_binds canonical have "ctx_binds w (typ_and (typ_bnd r) (mut_marker U)) g" by blast
  from ty_var_var[OF this] subtyp_and11
  have w: "ty_var md g objctx_empty e w (typ_bnd r)" by (rule ty_var_sub)
  from w indep have "ty_var md g objctx_empty e w (open_rec_typ 0 w r)" by (rule ty_rec_elim)
  from this subtyp_tyq[OF independent_openings_qualify[OF tyq_var_binds[OF bind] indep]]
  have "ty_var md g objctx_empty e w (open_rec_typ 0 y r)" by (rule ty_var_sub)
  from this declared_component_subtyping[OF declared] show ?thesis by (rule ty_var_sub)
qed

lemma runtime_method_body_and_type:
  assumes mut: "mode_has_mutability' md" and inert: "inert md g"
    and heap: "heap_correspond md g e h" and bind: "binds w y e"
    and object: "binds y (item_obj ds) h" and method: "defs_has ds (def_met l b)"
  shows "\<exists>r C Z R.
    declared_type (label_met l) (open_rec_typ 0 y r) = Some (dec_met l C Z R) \<and>
    ty_def md g (objctx_heap y r) e (def_met l b) (dec_met l C Z R) \<and>
    ty_var md g objctx_empty e w (typ_rcd (dec_met l C Z R))"
proof -
  from runtime_method_declared_signature[OF mut heap bind object method]
  obtain r U C Z R where canonical: "runtime_binding w g = Some (v_ref,typ_and (typ_bnd r) (mut_marker U))"
    and signature_ty: "declared_type (label_met l) (open_rec_typ 0 y r) = Some (dec_met l C Z R)"
    and body: "ty_def md g (objctx_heap y r) e (def_met l b) (dec_met l C Z R)" by blast
  from declared_runtime_method_type[OF mut inert bind canonical signature_ty] signature_ty body
  show ?thesis by blast
qed


lemma runtime_location_declarations:
  assumes mut: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and loc: "runtime_binding y g = Some (v_loc, typ_and (typ_bnd r) (mut_marker typ_bot))"
  shows "\<exists>ds. binds y (item_obj ds) h \<and> ty_defs md g (objctx_heap y r) e ds (open_rec_typ 0 y r)"
proof -
  have "y |\<in>| ctx_kdom v_loc g"
    using runtime_binding_in_kind_domain heap loc by (auto simp: heap_correspond_def)
  then have "ty_item_s md g e h y" using heap by (simp add: heap_correspond_def)
  then obtain u s ds where
    "ctx_binds y (typ_and (typ_bnd u) s) g"
    "binds y (item_obj ds) h"
    "ty_defs md g (objctx_heap y u) e ds (open_rec_typ 0 y u)"
    using runtime_capability_mode(1)[OF mut] by (cases rule: ty_item_s.cases) auto
  with loc show ?thesis by (auto simp: runtime_binding_ctx_binds)
qed

lemma runtime_capability_type:
  "mode_has_mutability' md \<Longrightarrow> mode_refcaps' md = mode_refcaps_mutability"
  by (cases md) (simp_all add: mode_has_mutability'_def mode_refcaps'_def)

lemma runtime_loc_inert_type:
  assumes mut: "mode_has_mutability' md" and inert: "inert md g"
    and loc: "runtime_binding y g = Some (v_loc,T)"
  obtains r ls where "T = typ_and (typ_bnd r) (mut_marker typ_bot)" "record_typ r ls" "typ_indep (avar_b 0) r"
proof -
  from inert_runtime_binding[OF inert loc] runtime_capability_mode(1)[OF mut] obtain r ls U where
    T: "T = typ_and (typ_bnd r) U" and is_record: "record_typ r ls"
    and cap: "refcap_inert_type md U v_loc" and independence: "typ_indep (avar_b 0) r"
    by (cases rule: inert_typ.cases) auto
  from cap runtime_capability_type[OF mut] have "refcap_inert_mutability U v_loc"
    by (simp add: refcap_inert_type_def)
  then have "U = mut_marker typ_bot" by (cases rule: refcap_inert_mutability.cases) auto
  with T is_record independence show thesis using that by blast
qed

fun runtime_record_shape where
  "runtime_record_shape (Some (k, typ_and (typ_bnd r) s)) = r"
| "runtime_record_shape _ = typ_top"

definition registry_declaration where
  "registry_declaration g x l = declared_type l (open_rec_typ 0 x (runtime_record_shape (runtime_binding x g)))"

definition registry_type_member where
  "registry_type_member g x l =
    (case registry_declaration g x (label_typ (typ_label_normal l)) of
       Some (dec_typ a S T) \<Rightarrow> Some T | _ \<Rightarrow> None)"

definition registry_method_labels where
  "registry_method_labels g x =
    {l. \<exists>C Z R. registry_declaration g x (label_met l) = Some (dec_met l C Z R)}"

definition registry_field_labels where
  "registry_field_labels g x =
    {l. \<exists>S T. registry_declaration g x (label_fld l) = Some (dec_fld l S T)}"

lemma declared_type_has_label:
  "declared_type l T = Some D \<Longrightarrow> dec_label D = l"
proof (induction T rule: typ.induct)
  case (typ_and S T)
  then show ?case by (cases "declared_type l T") auto
qed (auto split: if_splits)

ML \<open>writeln "Checking typed_location_nominal_entry"\<close>

lemma typed_location_nominal_entry:
  assumes mut: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and loc: "runtime_binding y g = Some (v_loc,typ_and (typ_bnd r) (mut_marker typ_bot))"
    and sealed: "\<forall>z. ctx_seal_rec 0 z g = g"
    and decl: "declared_type (label_typ (typ_label_normal a)) (open_rec_typ 0 y r) = Some D"
  obtains U where "D = dec_typ (typ_label_normal a) U U"
    "registry_type_member g y a = Some U" "\<forall>z. seal_rec_typ 1 z U = U"
proof -
  from declared_type_has_label[OF decl] obtain L S T where
    d: "D = dec_typ (typ_label_normal a) S T" by (cases D) auto
  from runtime_location_declarations[OF mut heap loc] obtain ds where
    "ty_defs md g (objctx_heap y r) e ds (open_rec_typ 0 y r)" by blast
  from typed_declarations_lookup_reverse(4)[OF this decl] obtain body where
    "ty_def md g (objctx_heap y r) e body D" by blast
  with d have "ty_def md g (objctx_heap y r) e body (dec_typ (typ_label_normal a) S T)" by simp
  then have "S=T" by (cases rule: ty_def.cases) auto
  with d have exact: "D = dec_typ (typ_label_normal a) T T" by simp
  from exact decl loc have member: "registry_type_member g y a = Some T"
    by (simp add: registry_type_member_def registry_declaration_def)
  have decl_exact: "declared_type (label_typ (typ_label_normal a)) (open_rec_typ 0 y r) =
                  Some (dec_typ (typ_label_normal a) T T)" using decl exact by simp
  have sealed_payload: "\<forall>z. seal_rec_typ 1 z T = T"
    by (intro allI, rule runtime_member_payload_sealed(2)[OF loc sealed decl_exact])
  show thesis by (rule that[OF exact member sealed_payload])
qed

ML \<open>writeln "Checking registry_method_exists_in_heap"\<close>

lemma registry_method_exists_in_heap:
  assumes mut: "mode_has_mutability' md" and inert: "inert md g"
    and heap: "heap_correspond md g e h" and loc: "runtime_binding y g = Some (v_loc,T)"
    and method: "l \<in> registry_method_labels g y"
  shows "\<exists>ds b. binds y (item_obj ds) h \<and> defs_has ds (def_met l b)"
proof -
  from runtime_loc_inert_type[OF mut inert loc] obtain r where
    canonical: "runtime_binding y g = Some (v_loc,typ_and (typ_bnd r) (mut_marker typ_bot))" using loc by blast
  from runtime_location_declarations[OF mut heap canonical] obtain ds where
    ds: "binds y (item_obj ds) h" and defs: "ty_defs md g (objctx_heap y r) e ds (open_rec_typ 0 y r)" by blast
  from canonical method obtain C Z R where
    "declared_type (label_met l) (open_rec_typ 0 y r) = Some (dec_met l C Z R)"
    by (auto simp: registry_method_labels_def registry_declaration_def)
  from typed_declarations_lookup_reverse(4)[OF defs this] obtain d where
    get: "get_def (label_met l) ds = Some d"
    and sig: "ty_def md g (objctx_heap y r) e d (dec_met l C Z R)" by blast
  from sig obtain b where "d = def_met l b" by (cases rule: ty_def.cases) auto
  with ds get show ?thesis by (auto simp: defs_has_def)
qed

ML \<open>writeln "Checking registry_ref_shape"\<close>

lemma registry_ref_shape:
  assumes mut: "mode_has_mutability' md" and inert: "inert md g" and heap: "heap_correspond md g e h"
    and typed: "runtime_binding x g = Some (k,T)"
  obtains r U ls where "T = typ_and (typ_bnd r) (mut_marker U)" "record_typ r ls"
    "typ_indep (avar_b 0) r" "runtime_record_shape (runtime_binding (runtime_owner e x) g) = r"
    "runtime_binding (runtime_owner e x) g = Some (v_loc,typ_and (typ_bnd r) (mut_marker typ_bot))"
proof -
  from inert typed have kind: "k=v_loc \<or> k=v_ref" by (induction rule: inert.induct) (auto split: if_splits)
  then show thesis
  proof
    assume k: "k=v_loc"
    with typed have loc: "runtime_binding x g = Some (v_loc,T)" by simp
    from runtime_location_is_not_reference[OF heap loc]
    have "runtime_owner e x = x" by (simp add: runtime_owner_def)
    with runtime_loc_inert_type[OF mut inert loc] loc
    show thesis by (auto intro: that)
  next
    assume k: "k=v_ref"
    with typed heap runtime_binding_in_kind_domain have "x |\<in>| dom_env e" by (auto simp: heap_correspond_def)
    then obtain y where bind: "binds x y e" using environment_domain_has_binding by blast
    from runtime_reference_canonical_types[OF mut heap bind] obtain r U where
      x: "runtime_binding x g = Some (v_ref,typ_and (typ_bnd r) (mut_marker U))"
      and y: "runtime_binding y g = Some (v_loc,typ_and (typ_bnd r) (mut_marker typ_bot))" by blast
    from runtime_loc_inert_type[OF mut inert y] y obtain ls where
      "record_typ r ls" "typ_indep (avar_b 0) r" by auto
    with x y typed runtime_owner_binding(1)[OF heap bind] show thesis by (auto intro: that)
  qed
qed


lemma opened_record_declaration:
  "record_dec D \<Longrightarrow> record_dec (open_rec_dec n y D)"
  by (cases rule: record_dec.cases) (auto intro: record_dec.intros)

lemma opened_record_shape:
  "record_typ r ls \<Longrightarrow> record_typ (open_rec_typ n y r) ls"
  by (induction rule: record_typ.induct) (auto intro: record_typ.intros opened_record_declaration)

ML \<open>writeln "Checking record_declaration_present"\<close>

lemma record_declaration_present:
  assumes "record_typ T ls"
  shows "(\<exists>D. declared_type a T = Some D) \<longleftrightarrow> a |\<in>| ls"
  using assms
  by (induction rule: record_typ.induct) (auto split: option.splits if_splits)

ML \<open>writeln "Checking registry_record_has_type"\<close>

lemma registry_record_has_type:
  assumes record_shape: "record_typ T ls"
    and conjunction: "\<And>S U. P S \<Longrightarrow> P U \<Longrightarrow> P (typ_and S U)"
    and component: "\<And>l D. declared_type l T = Some D \<Longrightarrow> P (typ_rcd D)"
  shows "P T"
  using assms(1,3)
proof (induction rule: record_typ.induct[case_names one more])
  case (one D)
  from one.prems[of "dec_label D" D] show ?case by simp
next
  case (more T ls D)
  have left: "P T"
  proof (rule more.IH)
    fix l U
    assume selected: "declared_type l T = Some U"
    with record_declaration_present[OF more.hyps(1), of l] more.hyps(3)
    have "l \<noteq> dec_label D" by blast
    with selected have "declared_type l (typ_and T (typ_rcd D)) = Some U" by simp
    from more.prems[OF this] show "P (typ_rcd U)" .
  qed
  from more.prems[of "dec_label D" D] have right: "P (typ_rcd D)" by simp
  from conjunction[OF left right] show ?case .
qed

lemma runtime_owner_qualification:
  "tyq_var e (runtime_owner e x) x"
proof (cases "map_of e x")
  case None
  then show ?thesis by (simp add: runtime_owner_def tyq_var_refl)
next
  case (Some y)
  then have "binds x y e" by (simp add: binds_def)
  from tyq_var_sym[OF tyq_var_binds[OF this]] Some
  show ?thesis by (simp add: runtime_owner_def)
qed


ML \<open>writeln "Checking selected_normal_type_is_normal"\<close>

lemma selected_normal_type_is_normal:
  assumes "record_typ T ls" "declared_type l T = Some (dec_typ a S U)"
  shows "\<exists>b. a = typ_label_normal b"
  using assms
proof (induction rule: record_typ.induct[case_names one more])
  case (one D)
  then have "record_dec (dec_typ a S U)" by (auto split: if_splits)
  then show ?case by (cases rule: record_dec.cases) auto
next
  case (more T ls D)
  then show ?case
    by (cases "dec_label D = l") (auto elim: record_dec.cases)
qed

ML \<open>writeln "Checking registered_runtime_context"\<close>

lemma registered_runtime_context:
  fixes accepts :: "var \<Rightarrow> typ \<Rightarrow> bool"
  assumes mut: "mode_has_mutability' md" and inert: "inert md g"
    and heap: "heap_correspond md g e h" and closed: "\<forall>z. ctx_seal_rec 0 z g = g"
    and conjunction: "\<And>x S T. accepts x S \<Longrightarrow> accepts x T \<Longrightarrow> accepts x (typ_and S T)"
    and recursion: "\<And>x r. accepts x (open_rec_typ 0 x r) \<Longrightarrow> accepts x (typ_bnd r)"
    and cap: "\<And>x U. accepts x (mut_marker U)"
    and qualifier: "\<And>x S T. accepts x S \<Longrightarrow> tyq_typ e S T \<Longrightarrow> accepts x T"
    and fld: "\<And>x l S T. registry_declaration g (runtime_owner e x) (label_fld l) = Some (dec_fld l S T)
      \<Longrightarrow> accepts x (typ_rcd (dec_fld l S T))"
    and met: "\<And>x l C Z R. registry_declaration g (runtime_owner e x) (label_met l) = Some (dec_met l C Z R)
      \<Longrightarrow> accepts x (typ_rcd (dec_met l C Z R))"
    and nominal: "\<And>x a U. registry_type_member g (runtime_owner e x) a = Some U \<Longrightarrow>
      (\<forall>z. seal_rec_typ 1 z U = U) \<Longrightarrow> accepts x (typ_rcd (dec_typ (typ_label_normal a) U U))"
  shows "\<forall>x T. ctx_binds x T g \<longrightarrow> accepts x T"
proof (intro allI impI)
  fix x T
  assume "ctx_binds x T g"
  then obtain k where rb: "runtime_binding x g = Some (k,T)"
    by (auto simp: runtime_binding_ctx_binds)
  let ?owner = "runtime_owner e x"
  from registry_ref_shape[OF mut inert heap rb]
  obtain r U ls where T: "T = typ_and (typ_bnd r) (mut_marker U)"
    and shape: "record_typ r ls" and independence: "typ_indep (avar_b 0) r"
    and registered: "runtime_record_shape (runtime_binding ?owner g) = r"
    and location: "runtime_binding ?owner g = Some (v_loc,typ_and (typ_bnd r) (mut_marker typ_bot))" .
  have opened: "accepts x (open_rec_typ 0 ?owner r)"
  proof (rule registry_record_has_type[OF opened_record_shape[OF shape] conjunction])
    fix l D
    assume selected: "declared_type l (open_rec_typ 0 ?owner r) = Some D"
    then have l: "dec_label D = l" by (rule declared_type_has_label)
    have desc: "registry_declaration g ?owner l = Some D"
      using selected registered by (simp add: registry_declaration_def)
    show "accepts x (typ_rcd D)"
    proof (cases D)
      case (dec_typ a S T)
      from selected dec_typ have "declared_type l (open_rec_typ 0 ?owner r) = Some (dec_typ a S T)" by simp
      from selected_normal_type_is_normal[OF opened_record_shape[OF shape] this]
      obtain b where normal: "a = typ_label_normal b" by blast
      with selected dec_typ l have d: "declared_type (label_typ (typ_label_normal b)) (open_rec_typ 0 ?owner r) =
        Some (dec_typ (typ_label_normal b) S T)" by simp
      from typed_location_nominal_entry[OF mut heap location closed d] obtain U where
        ex: "dec_typ (typ_label_normal b) S T = dec_typ (typ_label_normal b) U U"
        and entry: "registry_type_member g ?owner b = Some U" and seal: "\<forall>z. seal_rec_typ 1 z U = U" .
      from nominal[OF entry seal] normal dec_typ ex show ?thesis by simp
    next
      case (dec_fld a S T)
      with desc l have "registry_declaration g ?owner (label_fld a) = Some (dec_fld a S T)" by simp
      from fld[OF this] dec_fld show ?thesis by simp
    next
      case (dec_met a C Z R)
      with desc l have "registry_declaration g ?owner (label_met a) = Some (dec_met a C Z R)" by simp
      from met[OF this] dec_met show ?thesis by simp
    qed
  qed
  from opened independent_openings_qualify[OF runtime_owner_qualification independence]
  have "accepts x (open_rec_typ 0 x r)" by (rule qualifier)
  from conjunction[OF recursion[OF this] cap] T show "accepts x T" by simp
qed


datatype shape_atom = object_atom var | mut_atom | nocap_atom
type_synonym valuation = "var \<Rightarrow> typ_normal_label \<Rightarrow> var \<Rightarrow> shape_atom set"
type_synonym shape_level = "valuation \<times> ((nat \<Rightarrow> var) \<Rightarrow> typ \<Rightarrow> shape_atom set)"

abbreviation value_atoms where "value_atoms x \<equiv> {object_atom x, mut_atom}"
abbreviation abstract_atoms where "abstract_atoms \<equiv> {mut_atom, nocap_atom}"
abbreviation scope_push_name where "scope_push_name ns x \<equiv> case_nat x ns"

fun scope_name where
  "scope_name ns (avar_f x) = x"
| "scope_name ns (avar_b n) = ns n"

definition stage_member where
  "stage_member g prev ns x l S T \<longleftrightarrow> registry_type_member g x l \<noteq> None \<and>
    (case prev of None \<Rightarrow> True
     | Some (p,V) \<Rightarrow> (\<forall>y. V (scope_push_name ns y) S \<subseteq> p x l y \<and>
                                       p x l y \<subseteq> V (scope_push_name ns y) T))"

definition stage_cap_lower where
  "stage_cap_lower prev ns S \<longleftrightarrow>
    (case prev of None \<Rightarrow> True | Some (_,V) \<Rightarrow> (\<forall>y. V (scope_push_name ns y) S = {}))"

fun shape_eval :: "mode \<Rightarrow> ctx \<Rightarrow> renv \<Rightarrow> shape_level option \<Rightarrow> valuation
    \<Rightarrow> (nat \<Rightarrow> var) \<Rightarrow> typ \<Rightarrow> shape_atom set"
and shape_dec :: "mode \<Rightarrow> ctx \<Rightarrow> renv \<Rightarrow> shape_level option \<Rightarrow> valuation
    \<Rightarrow> (nat \<Rightarrow> var) \<Rightarrow> dec \<Rightarrow> shape_atom set" where
  "shape_eval md g e prev p ns typ_top = UNIV"
| "shape_eval md g e prev p ns typ_bot = {}"
| "shape_eval md g e prev p ns (typ_rcd d) = shape_dec md g e prev p ns d"
| "shape_eval md g e prev p ns (typ_and S T) = shape_eval md g e prev p ns S \<inter> shape_eval md g e prev p ns T"
| "shape_eval md g e prev p ns (typ_or S T) = shape_eval md g e prev p ns S \<union> shape_eval md g e prev p ns T"
| "shape_eval md g e prev p ns (typ_bnd T) = abstract_atoms \<union>
    {object_atom x | x. value_atoms x \<subseteq> shape_eval md g e prev p (scope_push_name ns x) T}"
| "shape_eval md g e prev p ns (typ_sel x l y) = (case l of
    typ_label_normal a \<Rightarrow> p (runtime_owner e (scope_name ns x)) a (scope_name ns y)
  | typ_label_refcap a \<Rightarrow> {})"
| "shape_eval md g e prev p ns (typ_fun S T) = UNIV"
| "shape_eval md g e prev p ns typ_nocap =
    (if mode_top_nm' md = mode_top_nm_complement then {nocap_atom} else abstract_atoms)"
| "shape_dec md g e prev p ns (dec_met l C Z R) = abstract_atoms \<union>
    {object_atom x | x. l \<in> registry_method_labels g (runtime_owner e x)}"
| "shape_dec md g e prev p ns (dec_fld l S T) = abstract_atoms \<union>
    {object_atom x | x. l \<in> registry_field_labels g (runtime_owner e x)}"
| "shape_dec md g e prev p ns (dec_typ l S T) = (case l of
      typ_label_normal a \<Rightarrow> abstract_atoms \<union>
        {object_atom x | x. stage_member g prev ns (runtime_owner e x) a S T}
    | typ_label_refcap a \<Rightarrow> range object_atom
      \<union> (if stage_cap_lower prev ns S then {mut_atom} else {})
      \<union> (if \<forall>y. nocap_atom \<in> shape_eval md g e prev p (scope_push_name ns y) T
          then {nocap_atom} else {}))"

ML \<open>writeln "Checking shapes_mono"\<close>

lemma shapes_mono:
  "p \<le> q \<Longrightarrow> shape_eval md g e prev p ns T \<subseteq> shape_eval md g e prev q ns T"
  "p \<le> q \<Longrightarrow> shape_dec md g e prev p ns d \<subseteq> shape_dec md g e prev q ns d"
proof (induction T and d arbitrary: ns and ns rule: typ.induct dec.induct)
  case (dec_typ l S T)
  have atom: "\<And>y. nocap_atom \<in> shape_eval md g e prev p (scope_push_name ns y) T \<Longrightarrow>
           nocap_atom \<in> shape_eval md g e prev q (scope_push_name ns y) T"
    by (rule subsetD[OF dec_typ.IH(2)[OF dec_typ.prems]])
  then show ?case by (cases l) auto
qed (auto simp: le_fun_def split: typ_label.splits)

definition member_equations where
  "member_equations md g e prev p x a y =
    (case registry_type_member g x a of None \<Rightarrow> {}
      | Some T \<Rightarrow> shape_eval md g e prev p (scope_push_name (\<lambda>_. 0) y) T)"

lemma member_equations_mono: "mono (member_equations md g e prev)"
proof (rule monoI)
  fix p q :: valuation
  assume "p \<le> q"
  from shapes_mono(1)[OF this]
  show "member_equations md g e prev p \<le> member_equations md g e prev q"
    by (auto simp: member_equations_def le_fun_def split: option.splits)
qed

definition shape_fixed_point where
  "shape_fixed_point md g e prev =
   (let p = lfp (member_equations md g e prev) in (p, shape_eval md g e prev p))"

primrec preceding_shape_level where
  "preceding_shape_level md g e 0 = None"
| "preceding_shape_level md g e (Suc n) = Some (shape_fixed_point md g e (preceding_shape_level md g e n))"

abbreviation eval_at where
  "eval_at md g e n \<equiv> snd (shape_fixed_point md g e (preceding_shape_level md g e n))"
abbreviation member_at where
  "member_at md g e n \<equiv> fst (shape_fixed_point md g e (preceding_shape_level md g e n))"

ML \<open>writeln "Checking member_at_exact"\<close>

lemma member_at_exact:
  assumes "registry_type_member g x a = Some T"
  shows "member_at md g e n x a y = eval_at md g e n (scope_push_name (\<lambda>_. 0) y) T"
proof -
  let ?F = "member_equations md g e (preceding_shape_level md g e n)"
  have "?F (lfp ?F) x a y = lfp ?F x a y"
    by (metis lfp_unfold[OF member_equations_mono])
  then show ?thesis using assms by (simp add: shape_fixed_point_def member_equations_def Let_def)
qed

lemma eval_at_unfold:
  "eval_at md g e i ns T =
   shape_eval md g e (preceding_shape_level md g e i) (member_at md g e i) ns T"
  by (simp add: shape_fixed_point_def Let_def)

lemma eval_at_rules:
  "eval_at md g e i ns typ_top = UNIV"
  "eval_at md g e i ns typ_bot = {}"
  "eval_at md g e i ns (typ_and S T) = eval_at md g e i ns S \<inter> eval_at md g e i ns T"
  "eval_at md g e i ns (typ_or S T) = eval_at md g e i ns S \<union> eval_at md g e i ns T"
  "eval_at md g e i ns (typ_bnd T) = abstract_atoms \<union>
    {object_atom x | x. value_atoms x \<subseteq> eval_at md g e i (scope_push_name ns x) T}"
  "eval_at md g e i ns (typ_sel x l y) = (case l of
    typ_label_normal a \<Rightarrow> member_at md g e i (runtime_owner e (scope_name ns x)) a (scope_name ns y)
  | typ_label_refcap a \<Rightarrow> {})"
  "eval_at md g e i ns (typ_fun S T) = UNIV"
  "eval_at md g e i ns typ_nocap = (if mode_top_nm' md = mode_top_nm_complement then {nocap_atom} else abstract_atoms)"
  "eval_at md g e i ns (typ_rcd (dec_met l C Z R)) = abstract_atoms \<union>
    {object_atom x | x. l \<in> registry_method_labels g (runtime_owner e x)}"
  "eval_at md g e i ns (typ_rcd (dec_fld l S T)) = abstract_atoms \<union>
    {object_atom x | x. l \<in> registry_field_labels g (runtime_owner e x)}"
  "eval_at md g e i ns (typ_rcd (dec_typ (typ_label_normal a) S T)) = abstract_atoms \<union>
    {object_atom x | x. stage_member g (preceding_shape_level md g e i) ns (runtime_owner e x) a S T}"
  "eval_at md g e i ns (typ_rcd (dec_typ (typ_label_refcap a') S T)) = range object_atom
    \<union> (if stage_cap_lower (preceding_shape_level md g e i) ns S then {mut_atom} else {})
    \<union> (if \<forall>y. nocap_atom \<in> eval_at md g e i (scope_push_name ns y) T then {nocap_atom} else {})"
  by (simp_all add: eval_at_unfold)

lemma scope_name_open [simp]:
  "scope_name ns (open_rec_avar n x a) = scope_name (ns(n:=x)) a"
  by (cases a) auto

lemma push_scope_update:
  "scope_push_name (ns(n:=x)) y = (scope_push_name ns y)(Suc n:=x)"
  by (rule ext) (rename_tac k, case_tac k, auto)

ML \<open>writeln "Checking shape_eval_open"\<close>

lemma shape_eval_open:
  assumes prior: "\<And>L ns n x T. prev = Some L \<Longrightarrow>
       snd L ns (open_rec_typ n x T) = snd L (ns(n:=x)) T"
  shows "shape_eval md g e prev p ns (open_rec_typ n x T) = shape_eval md g e prev p (ns(n:=x)) T"
    and "shape_dec md g e prev p ns (open_rec_dec n x d) = shape_dec md g e prev p (ns(n:=x)) d"
proof (induction T and d arbitrary: ns n and ns n rule: typ.induct dec.induct)
  case (dec_typ a S T)
  have cur: "\<And>y. shape_eval md g e prev p (scope_push_name ns y) (open_rec_typ (Suc n) x T) =
    shape_eval md g e prev p (scope_push_name (ns(n:=x)) y) T"
    using dec_typ.IH(2) by (simp only: push_scope_update)
  have old: "\<And>L y U. prev = Some L \<Longrightarrow> snd L (scope_push_name ns y) (open_rec_typ (Suc n) x U) =
    snd L (scope_push_name (ns(n:=x)) y) U" using prior by (simp only: push_scope_update)
  have interval: "\<And>y l. stage_member g prev ns y l (open_rec_typ (Suc n) x S) (open_rec_typ (Suc n) x T) =
    stage_member g prev (ns(n:=x)) y l S T"
    by (cases prev) (simp_all add: stage_member_def split_beta old)
  have cap: "stage_cap_lower prev ns (open_rec_typ (Suc n) x S) = stage_cap_lower prev (ns(n:=x)) S"
    by (cases prev) (simp_all add: stage_cap_lower_def split_beta old)
  show ?case by (cases a) (simp_all only: open_rec_dec.simps shape_dec.simps typ_label.case interval cap cur)
qed (simp_all add: push_scope_update split: typ_label.splits)

lemma eval_at_open:
  "eval_at md g e i ns (open_rec_typ n x T) = eval_at md g e i (ns(n:=x)) T"
proof (induction i arbitrary: ns n x T)
  case 0
  show ?case unfolding eval_at_unfold preceding_shape_level.simps by (rule shape_eval_open(1)) simp
next
  case (Suc i)
  have prior: "\<And>L ns n x T. Some (shape_fixed_point md g e (preceding_shape_level md g e i)) = Some L
    \<Longrightarrow> snd L ns (open_rec_typ n x T) = snd L (ns(n:=x)) T"
    using Suc.IH by (simp only: option.inject)
  show ?case unfolding eval_at_unfold preceding_shape_level.simps by (rule shape_eval_open(1)[OF prior])
qed

lemma eval_at_push_open [simp]:
  "eval_at md g e i (scope_push_name ns x) (open_rec_typ 0 x T) =
   eval_at md g e i (scope_push_name ns x) T"
  by (simp add: eval_at_open fun_upd_idem)

lemma push_scope_tail:
  "scope_push_name (\<lambda>n. ns (Suc n)) x = ns(0 := x)"
  by (rule ext) (rename_tac k, case_tac k, auto)


definition scopes_agree where
  "scopes_agree n ns ms \<longleftrightarrow> (\<forall>j<n. ns j = ms j)"

lemma scopes_agree_push:
  "scopes_agree n ns ms \<Longrightarrow> scopes_agree (Suc n) (scope_push_name ns x) (scope_push_name ms x)"
  unfolding scopes_agree_def by (intro allI impI) (rename_tac j, case_tac j, auto)

lemma sealed_scope_name:
  "seal_rec_avar n z a = a \<Longrightarrow> scopes_agree n ns ms \<Longrightarrow> scope_name ns a = scope_name ms a"
  by (cases a) (auto simp: scopes_agree_def split: if_splits)

lemma eval_sealed:
  assumes prior: "\<And>L ns ms n x T. prev = Some L \<Longrightarrow> seal_rec_typ n x T = T \<Longrightarrow>
    scopes_agree n ns ms \<Longrightarrow> snd L ns T = snd L ms T"
  shows "seal_rec_typ n x T = T \<Longrightarrow> scopes_agree n ns ms \<Longrightarrow>
    shape_eval md g e prev p ns T = shape_eval md g e prev p ms T"
    and "seal_rec_dec n x d = d \<Longrightarrow> scopes_agree n ns ms \<Longrightarrow>
    shape_dec md g e prev p ns d = shape_dec md g e prev p ms d"
proof (induction T and d arbitrary: ns ms n and ns ms n rule: typ.induct dec.induct)
  case (dec_typ a S T)
  from dec_typ.prems have sealed: "seal_rec_typ (Suc n) x S = S" "seal_rec_typ (Suc n) x T = T" by simp_all
  have scope: "\<And>y. scopes_agree (Suc n) (scope_push_name ns y) (scope_push_name ms y)"
    by (rule scopes_agree_push[OF dec_typ.prems(2)])
  have eq: "\<And>y. shape_eval md g e prev p (scope_push_name ns y) T =
    shape_eval md g e prev p (scope_push_name ms y) T"
    by (rule dec_typ.IH(2)[OF sealed(2) scope])
  have prev_S: "\<And>L y. prev=Some L \<Longrightarrow> snd L (scope_push_name ns y) S = snd L (scope_push_name ms y) S"
    by (rule prior[OF _ sealed(1) scope])
  have prev_T: "\<And>L y. prev=Some L \<Longrightarrow> snd L (scope_push_name ns y) T = snd L (scope_push_name ms y) T"
    by (rule prior[OF _ sealed(2) scope])
  have interval: "\<And>y l. stage_member g prev ns y l S T = stage_member g prev ms y l S T"
    by (cases prev) (simp_all add: stage_member_def split_beta prev_S prev_T)
  have cap: "stage_cap_lower prev ns S = stage_cap_lower prev ms S"
    by (cases prev) (simp_all add: stage_cap_lower_def split_beta prev_S)
  show ?case by (cases a) (simp_all only: shape_dec.simps typ_label.case interval cap eq)
next
  case (typ_bnd T)
  have closed: "seal_rec_typ (Suc n) x T = T" using typ_bnd.prems(1) by simp
  have "\<And>y. shape_eval md g e prev p (scope_push_name ns y) T =
    shape_eval md g e prev p (scope_push_name ms y) T"
    by (rule typ_bnd.IH[OF closed scopes_agree_push[OF typ_bnd.prems(2)]])
  then show ?case by simp
qed (auto simp: sealed_scope_name split: typ_label.splits)

lemma eval_at_sealed:
  "seal_rec_typ n x T = T \<Longrightarrow> scopes_agree n ns ms \<Longrightarrow>
    eval_at md g e i ns T = eval_at md g e i ms T"
proof (induction i arbitrary: ns ms n x T)
  case 0
  then show ?case unfolding eval_at_unfold preceding_shape_level.simps
    by (intro eval_sealed(1)) auto
next
  case (Suc i)
  have prior: "\<And>L ns ms n x T. Some (shape_fixed_point md g e (preceding_shape_level md g e i)) = Some L \<Longrightarrow>
    seal_rec_typ n x T = T \<Longrightarrow> scopes_agree n ns ms \<Longrightarrow> snd L ns T = snd L ms T"
    using Suc.IH by (simp only: option.inject)
  show ?case unfolding eval_at_unfold preceding_shape_level.simps
    by (rule eval_sealed(1)[OF prior Suc.prems])
qed

lemma eval_pushed_openings_equal:
  "(\<forall>x i ns. eval_at md g e i ns (open_rec_typ 0 x S) = eval_at md g e i ns (open_rec_typ 0 x T)) \<Longrightarrow>
     eval_at md g e i (scope_push_name ns x) S = eval_at md g e i (scope_push_name ns x) T"
  by (metis eval_at_push_open)

definition owner_respects_equality where
  "owner_respects_equality e \<longleftrightarrow> (\<forall>x y. tyq_var e x y \<longrightarrow> runtime_owner e x = runtime_owner e y)"

ML \<open>writeln "Checking shape_typing_qualifiers"\<close>

lemma shape_typing_qualifiers:
  "tyq_typ e S T \<Longrightarrow> owner_respects_equality e \<Longrightarrow>
   (\<forall>i ns. eval_at md g e i ns S = eval_at md g e i ns T)"
proof (induction rule: tyq_typ.induct)
  case tyq_typ_andor
  from tyq_typ_andor.hyps(1) tyq_typ_andor.IH tyq_typ_andor.prems show ?case
    by (cases rule: typ_andor.cases) (auto simp: eval_at_rules)
next
  case (tyq_typ_typ e S1 S2 T1 T2 a)
  have lo: "\<forall>x i ns. eval_at md g e i ns (open_rec_typ 0 x S1) = eval_at md g e i ns (open_rec_typ 0 x S2)"
    using tyq_typ_typ.IH(1) tyq_typ_typ.prems by blast
  have hi: "\<forall>x i ns. eval_at md g e i ns (open_rec_typ 0 x T1) = eval_at md g e i ns (open_rec_typ 0 x T2)"
    using tyq_typ_typ.IH(2) tyq_typ_typ.prems by blast
  show ?case
  proof (intro allI)
    fix i ns
    from eval_pushed_openings_equal[OF lo] eval_pushed_openings_equal[OF hi]
    show "eval_at md g e i ns (typ_rcd (dec_typ a S1 T1)) = eval_at md g e i ns (typ_rcd (dec_typ a S2 T2))"
      by (cases a; simp only: eval_at_rules; cases i)
         (simp_all add: stage_member_def stage_cap_lower_def split_beta)
  qed
next
  case (tyq_typ_bnd e S T)
  have contents: "\<forall>x i ns. eval_at md g e i ns (open_rec_typ 0 x S) = eval_at md g e i ns (open_rec_typ 0 x T)"
    using tyq_typ_bnd.IH tyq_typ_bnd.prems by blast
  from eval_pushed_openings_equal[OF contents] show ?case by (simp add: eval_at_rules)
qed (auto simp: eval_at_rules owner_respects_equality_def)

lemma exact_member_carries_value:
  assumes member: "registry_type_member g (runtime_owner e x) a = Some U"
    and closed: "seal_rec_typ 1 0 U = U"
  shows "value_atoms x \<subseteq> eval_at md g e i ns (typ_rcd (dec_typ (typ_label_normal a) U U))"
proof -
  have same: "\<And>k y. eval_at md g e k (scope_push_name ns y) U =
                           eval_at md g e k (scope_push_name (\<lambda>_. 0) y) U"
    by (rule eval_at_sealed[OF closed]) (auto simp: scopes_agree_def)
  have match: "\<And>k y. eval_at md g e k (scope_push_name ns y) U = member_at md g e k (runtime_owner e x) a y"
    by (simp only: same member_at_exact[OF member])
  show ?thesis using member match unfolding eval_at_rules
    by (cases i) (auto simp: stage_member_def split_beta)
qed

lemma capability_empty_lower [simp]: "stage_cap_lower (preceding_shape_level md g e i) ns typ_bot"
  by (cases i) (simp_all add: stage_cap_lower_def split_beta eval_at_rules)

definition context_carries_shapes where
  "context_carries_shapes md g e \<longleftrightarrow>
    (\<forall>x T i ns. ctx_binds x T g \<longrightarrow> value_atoms x \<subseteq> eval_at md g e i ns T)"

ML \<open>writeln "Checking heap_context_carries_shapes"\<close>

lemma heap_context_carries_shapes:
  assumes mut: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and inert: "inert md g" and sealed: "\<forall>z. ctx_seal_rec 0 z g = g"
  shows "context_carries_shapes md g e"
  unfolding context_carries_shapes_def
proof -
  let ?V = "\<lambda>x T. \<forall>i ns. value_atoms x \<subseteq> eval_at md g e i ns T"
  have owners: "owner_respects_equality e"
    using runtime_owner_tyq[OF _ heap] by (auto simp: owner_respects_equality_def)
  show "\<forall>x T i ns. ctx_binds x T g \<longrightarrow> value_atoms x \<subseteq> eval_at md g e i ns T"
  proof (intro allI impI)
    fix x T i ns
    assume bind: "ctx_binds x T g"
    from registered_runtime_context[where accepts="?V", OF mut inert heap sealed] bind owners
    show "value_atoms x \<subseteq> eval_at md g e i ns T"
      by (auto simp: eval_at_rules registry_method_labels_def registry_field_labels_def
            intro: exact_member_carries_value dest: shape_typing_qualifiers)
  qed
qed


lemma semantic_selector_bounds:
  assumes member: "\<forall>i ns. value_atoms x \<subseteq> eval_at md g e i ns (typ_rcd (dec_typ a S T))"
  shows "eval_at md g e i ns (open_rec_typ 0 y S) \<subseteq> eval_at md g e i ns (typ_sel (avar_f x) a (avar_f y))"
    and "eval_at md g e i ns (typ_sel (avar_f x) a (avar_f y)) \<subseteq> eval_at md g e i ns (open_rec_typ 0 y T)"
proof -
  let ?b = "scope_push_name (\<lambda>n. ns (Suc n)) y"
  have bounds: "eval_at md g e i ?b S \<subseteq> eval_at md g e i ns (typ_sel (avar_f x) a (avar_f y)) \<and>
    eval_at md g e i ns (typ_sel (avar_f x) a (avar_f y)) \<subseteq> eval_at md g e i ?b T"
  proof (cases a)
    case (typ_label_normal l)
    with member[rule_format, of "Suc i" "\<lambda>n. ns (Suc n)"] have
      "object_atom x \<in> eval_at md g e (Suc i) (\<lambda>n. ns (Suc n)) (typ_rcd (dec_typ (typ_label_normal l) S T))" by blast
    then have "\<forall>z. eval_at md g e i (scope_push_name (\<lambda>n. ns (Suc n)) z) S
         \<subseteq> member_at md g e i (runtime_owner e x) l z \<and>
      member_at md g e i (runtime_owner e x) l z \<subseteq> eval_at md g e i (scope_push_name (\<lambda>n. ns (Suc n)) z) T"
      unfolding eval_at_rules by (simp add: stage_member_def split_beta)
    then show ?thesis using typ_label_normal by (simp add: eval_at_rules)
  next
    case (typ_label_refcap l)
    with member[rule_format, of "Suc i" "\<lambda>n. ns (Suc n)"] have
      "mut_atom \<in> eval_at md g e (Suc i) (\<lambda>n. ns (Suc n)) (typ_rcd (dec_typ (typ_label_refcap l) S T))" by blast
    then have "\<forall>z. eval_at md g e i (scope_push_name (\<lambda>n. ns (Suc n)) z) S = {}"
      unfolding eval_at_rules by (simp add: stage_cap_lower_def split_beta image_iff)
    then show ?thesis using typ_label_refcap by (simp add: eval_at_rules)
  qed
  show "eval_at md g e i ns (open_rec_typ 0 y S) \<subseteq> eval_at md g e i ns (typ_sel (avar_f x) a (avar_f y))"
    and "eval_at md g e i ns (typ_sel (avar_f x) a (avar_f y)) \<subseteq> eval_at md g e i ns (open_rec_typ 0 y T)"
    using bounds by (simp_all only: eval_at_open push_scope_tail)
qed

lemma invariant_nonobject_atom:
  "z \<notin> range object_atom \<Longrightarrow> z \<noteq> mut_atom \<Longrightarrow> z = nocap_atom"
  by (cases z) auto

lemma type_bound_respects_shapes:
  assumes low: "\<And>j y. eval_at md g e j (scope_push_name ns y) S2 \<subseteq> eval_at md g e j (scope_push_name ns y) S1"
    and high: "\<And>j y. eval_at md g e j (scope_push_name ns y) T1 \<subseteq> eval_at md g e j (scope_push_name ns y) T2"
  shows "eval_at md g e i ns (typ_rcd (dec_typ l S1 T1)) \<subseteq> eval_at md g e i ns (typ_rcd (dec_typ l S2 T2))"
proof -
  have cap: "stage_cap_lower (preceding_shape_level md g e i) ns S1 \<Longrightarrow>
             stage_cap_lower (preceding_shape_level md g e i) ns S2"
  proof (cases i)
    case 0
    then show ?thesis by (simp add: stage_cap_lower_def)
  next
    case (Suc j)
    assume old: "stage_cap_lower (preceding_shape_level md g e i) ns S1"
    from old Suc have empty: "\<forall>y. eval_at md g e j (scope_push_name ns y) S1 = {}"
      by (simp add: stage_cap_lower_def split_beta)
    have "\<forall>y. eval_at md g e j (scope_push_name ns y) S2 = {}"
    proof
      fix y
      from low[of j y] empty[rule_format, of y] show "eval_at md g e j (scope_push_name ns y) S2 = {}" by simp
    qed
    with Suc show ?thesis by (simp add: stage_cap_lower_def split_beta)
  qed
  have nc: "(\<forall>y. nocap_atom \<in> eval_at md g e i (scope_push_name ns y) T1) \<Longrightarrow>
            (\<forall>y. nocap_atom \<in> eval_at md g e i (scope_push_name ns y) T2)" using high by blast
  have nom: "\<And>x a. stage_member g (preceding_shape_level md g e i) ns x a S1 T1 \<Longrightarrow>
                       stage_member g (preceding_shape_level md g e i) ns x a S2 T2"
  proof -
    fix x a
    assume old: "stage_member g (preceding_shape_level md g e i) ns x a S1 T1"
    show "stage_member g (preceding_shape_level md g e i) ns x a S2 T2"
    proof (cases i)
      case 0
      with old show ?thesis by (simp add: stage_member_def)
    next
      case (Suc j)
      with old have bound: "registry_type_member g x a \<noteq> None \<and>
        (\<forall>y. eval_at md g e j (scope_push_name ns y) S1 \<subseteq> member_at md g e j x a y \<and>
         member_at md g e j x a y \<subseteq> eval_at md g e j (scope_push_name ns y) T1)"
        by (simp add: stage_member_def split_beta)
      have "\<forall>y. eval_at md g e j (scope_push_name ns y) S2 \<subseteq> member_at md g e j x a y \<and>
         member_at md g e j x a y \<subseteq> eval_at md g e j (scope_push_name ns y) T2"
      proof (intro allI conjI)
        fix y
        from low[of j y] bound show "eval_at md g e j (scope_push_name ns y) S2 \<subseteq> member_at md g e j x a y"
          by blast
        from high[of j y] bound show "member_at md g e j x a y \<subseteq> eval_at md g e j (scope_push_name ns y) T2"
          by blast
      qed
      with bound Suc show ?thesis by (simp add: stage_member_def split_beta)
    qed
  qed
  show ?thesis using cap nc nom by (cases l) (auto simp: eval_at_rules)
qed

ML \<open>writeln "Checking shape_soundness"\<close>

lemma shape_soundness:
  "ty_var md g go e x T \<Longrightarrow> context_carries_shapes md g e \<Longrightarrow> owner_respects_equality e \<Longrightarrow>
    (\<forall>i ns. value_atoms x \<subseteq> eval_at md g e i ns T)"
  "subtyp md g go e S T \<Longrightarrow> context_carries_shapes md g e \<Longrightarrow> owner_respects_equality e \<Longrightarrow>
    (\<forall>i ns. eval_at md g e i ns S \<subseteq> eval_at md g e i ns T)"
  "ty_incap md g go e S T \<Longrightarrow> True"
proof (induction rule: ty_var_subtyp_ty_incap.inducts)
  case (ty_rec_intro md g e x T)
  note unfolded = ty_rec_intro.IH(1)[OF ty_rec_intro.prems]
  have "\<And>i ns. value_atoms x \<subseteq> eval_at md g e i (scope_push_name ns x) T"
  proof -
    fix i ns
    from unfolded[rule_format, of i "scope_push_name ns x"] show
      "value_atoms x \<subseteq> eval_at md g e i (scope_push_name ns x) T" by (simp only: eval_at_push_open)
  qed
  then show ?case by (auto simp: eval_at_rules)
next
  case (ty_rec_elim md g e x T)
  from ty_rec_elim.IH[OF ty_rec_elim.prems] have
    "\<And>i ns. value_atoms x \<subseteq> eval_at md g e i (scope_push_name ns x) T"
    by (auto simp: eval_at_rules)
  then show ?case by (simp add: eval_at_open push_scope_tail[symmetric])
next
  case subtyp_sel1
  from semantic_selector_bounds(2)[OF subtyp_sel1.IH[OF subtyp_sel1.prems]]
  show ?case by blast
next
  case subtyp_sel2
  from semantic_selector_bounds(1)[OF subtyp_sel2.IH[OF subtyp_sel2.prems]]
  show ?case by blast
next
  case (subtyp_typ md g e S2 S1 T1 T2 a)
  have lower: "\<forall>y i ns. eval_at md g e i ns (open_rec_typ 0 y S2) \<subseteq> eval_at md g e i ns (open_rec_typ 0 y S1)"
    using subtyp_typ.IH(1) subtyp_typ.prems by blast
  have upper: "\<forall>y i ns. eval_at md g e i ns (open_rec_typ 0 y T1) \<subseteq> eval_at md g e i ns (open_rec_typ 0 y T2)"
    using subtyp_typ.IH(2) subtyp_typ.prems by blast
  show ?case
  proof (intro allI)
    fix i ns
    have lo: "\<And>j y. eval_at md g e j (scope_push_name ns y) S2 \<subseteq> eval_at md g e j (scope_push_name ns y) S1"
    proof -
      fix j y
      from lower[rule_format, of j "scope_push_name ns y" y] show
        "eval_at md g e j (scope_push_name ns y) S2 \<subseteq> eval_at md g e j (scope_push_name ns y) S1" by simp
    qed
    have hi: "\<And>j y. eval_at md g e j (scope_push_name ns y) T1 \<subseteq> eval_at md g e j (scope_push_name ns y) T2"
    proof -
      fix j y
      from upper[rule_format, of j "scope_push_name ns y" y] show
        "eval_at md g e j (scope_push_name ns y) T1 \<subseteq> eval_at md g e j (scope_push_name ns y) T2" by simp
    qed
    show "eval_at md g e i ns (typ_rcd (dec_typ a S1 T1)) \<subseteq> eval_at md g e i ns (typ_rcd (dec_typ a S2 T2))"
      by (rule type_bound_respects_shapes[OF lo hi])
  qed
next
  case (subtyp_typ_and md g e a S1 T1 S2 T2)
  show ?case
  proof (intro allI)
    fix i ns
    show "eval_at md g e i ns (typ_and (typ_rcd (dec_typ a S1 T1)) (typ_rcd (dec_typ a S2 T2))) \<subseteq>
      eval_at md g e i ns (typ_rcd (dec_typ a (typ_or S1 S2) (typ_and T1 T2)))"
      by (cases a; simp only: eval_at_rules; cases i)
         (auto simp: stage_member_def stage_cap_lower_def split_beta eval_at_rules)
  qed
next
  case subtyp_nocap_mut_top_boundless
  then show ?case by (intro allI subsetI, rename_tac z, case_tac z) (auto simp: eval_at_rules)
next
  case subtyp_nocap_mut_top_complement
  then show ?case unfolding eval_at_rules
    by (intro allI, rename_tac i ns, case_tac i, intro subsetI)
       (auto simp: eval_at_rules stage_cap_lower_def split_beta intro: invariant_nonobject_atom)
next
  case subtyp_nocap_mut_bot
  then show ?case by (auto simp: eval_at_rules image_iff)
next
  case subtyp_mut_top
  then show ?case unfolding eval_at_rules
    by (intro allI subsetI)
       (auto simp: eval_at_rules intro: invariant_nonobject_atom)
next
  case (ty_var_sub md g e x S T)
  show ?case
  proof (intro allI)
    fix i ns
    from ty_var_sub.IH(1)[OF ty_var_sub.prems, rule_format, of i ns]
      ty_var_sub.IH(2)[OF ty_var_sub.prems, rule_format, of i ns]
    show "value_atoms x \<subseteq> eval_at md g e i ns T" by (rule subset_trans)
  qed
next
  case (subtyp_trans md g e S T U)
  show ?case
  proof (intro allI)
    fix i ns
    from subtyp_trans.IH(1)[OF subtyp_trans.prems, rule_format, of i ns]
      subtyp_trans.IH(2)[OF subtyp_trans.prems, rule_format, of i ns]
    show "eval_at md g e i ns S \<subseteq> eval_at md g e i ns U" by (rule subset_trans)
  qed
qed (auto simp: eval_at_rules context_carries_shapes_def dest: shape_typing_qualifiers split: typ_label.splits)

lemma variable_method_label_exists:
  assumes typed: "ty_var md g objctx_empty e x (typ_rcd (dec_met l C Z R))"
    and mut: "mode_has_mutability' md" and heap: "heap_correspond md g e h"
    and inert: "inert md g" and sealed: "\<forall>z. ctx_seal_rec 0 z g = g"
  shows "l \<in> registry_method_labels g (runtime_owner e x)"
proof -
  have owners: "owner_respects_equality e"
    using runtime_owner_tyq[OF _ heap] by (auto simp: owner_respects_equality_def)
  from shape_soundness(1)[OF typed heap_context_carries_shapes[OF mut heap inert sealed] owners]
  show ?thesis by (auto simp: eval_at_rules)
qed


lemma typing_has_method_selector:
  "ty_trm md g go e t u \<Longrightarrow> t = rd_call w l a \<Longrightarrow>
   (\<exists>C Z R. ty_var md g objctx_empty e w (typ_rcd (dec_met l C Z R)))"
  "ty_lit md g go e lit u \<Longrightarrow> True"
  "ty_def md g go e d D \<Longrightarrow> True"
  "ty_defs md g go e ds u \<Longrightarrow> True"
  by (induction rule: ty_trm_ty_lit_ty_def_ty_defs.inducts) auto

lemma binding_after_kind_domain:
  "ctx_binds_k_after x k T g h \<Longrightarrow> x |\<in>| ctx_kdom k g"
  by (induction rule: ctx_binds_k_after.induct) auto

lemma typed_call_has_runtime_step:
  assumes mut: "mode_has_mutability' md"
    and typed: "ty_config md g (config_mk (rd_call w l a) s h e hist) u"
  shows "\<exists>d. typed_red md g (config_mk (rd_call w l a) s h e hist) u g d"
proof -
  from typed obtain t where typed_call: "ty_trm md g objctx_empty e (rd_call w l a) t"
    and fv: "all_tfree_k tfree_trm g (rd_call w l a) v_ref"
    and heap: "heap_correspond md g e h" and inert: "inert md g"
    and sealed: "\<forall>z. ctx_seal_rec 0 z g = g"
    by (cases rule: ty_config.cases) auto
  have "ctx_k g w v_ref"
    using fv tfree_trm_call_l[of w l "avar_f a"] by (auto simp: all_tfree_k_def)
  then have "w |\<in>| ctx_kdom v_ref g" by (auto simp: ctx_k_def intro: binding_after_kind_domain)
  then have "w |\<in>| dom_env e" using heap by (simp add: heap_correspond_def)
  then obtain y where wy: "binds w y e" using environment_domain_has_binding by blast
  from typing_has_method_selector(1)[OF typed_call refl] obtain C Z R where
    "ty_var md g objctx_empty e w (typ_rcd (dec_met l C Z R))" by blast
  from variable_method_label_exists[OF this mut heap inert sealed] runtime_owner_binding(1)[OF heap wy]
  have appears: "l \<in> registry_method_labels g y" by simp
  from runtime_reference_canonical_types[OF mut heap wy] obtain r where
    loc: "runtime_binding y g = Some (v_loc,typ_and (typ_bnd r) (mut_marker typ_bot))" by blast
  from registry_method_exists_in_heap[OF mut inert heap loc appears]
  obtain ds b where obj: "binds y (item_obj ds) h" and met: "defs_has ds (def_met l b)" by blast
  from typed_red.tred_call[OF inert refl typed obj met wy]
  show ?thesis by blast
qed

theorem swap_calls_transformation_guarantee:
  "mode_sef' md = mode_sef_guarantee \<Longrightarrow> mode_has_mutability' md \<Longrightarrow>
   trf_local_idtyp_trm md (trf_swap_calls_local md) (term_at ctx_empty [] ua a) (term_at ctx_empty [] ub b) \<Longrightarrow>
   rd_closed open_rec_trm a \<Longrightarrow> rd_closed open_rec_trm b \<Longrightarrow> rd_closed open_rec_typ ua \<Longrightarrow> rd_closed open_rec_typ ub \<Longrightarrow>
   \<exists>ca cb. config_initial a ca \<and> config_initial b cb \<and>
   ((\<exists>na nb ga gb da db. nb \<le> na \<and> typed_red_closure md ctx_empty ca ua na ga da \<and> typed_red_closure md ctx_empty cb ub nb gb db \<and> answer da \<and> answer db \<and> trf_lift_sim_conf md (trf_swap_calls_local md) (typed_elem ga ua da) (typed_elem gb ub db))
   \<or> (\<forall>n. \<exists>da db. red_closure ca n da \<and> red_closure cb n db))"
  oops
end
