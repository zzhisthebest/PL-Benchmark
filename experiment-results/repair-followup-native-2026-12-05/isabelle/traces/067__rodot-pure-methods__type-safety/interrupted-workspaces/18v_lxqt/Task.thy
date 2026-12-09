theory Task
  imports Rodot_Typing
begin

fun rename_avar :: "(var \<Rightarrow> var) \<Rightarrow> avar \<Rightarrow> avar" where
  "rename_avar f (avar_b i) = avar_b i"
| "rename_avar f (avar_f x) = avar_f (f x)"

fun rename_typ :: "(var \<Rightarrow> var) \<Rightarrow> typ \<Rightarrow> typ"
and rename_dec :: "(var \<Rightarrow> var) \<Rightarrow> dec \<Rightarrow> dec" where
"rename_typ f (typ_top) = typ_top"
| "rename_typ f (typ_bot) = typ_bot"
| "rename_typ f (typ_rcd a0) = typ_rcd (rename_dec f a0)"
| "rename_typ f (typ_and a0 a1) = typ_and (rename_typ f a0) (rename_typ f a1)"
| "rename_typ f (typ_or a0 a1) = typ_or (rename_typ f a0) (rename_typ f a1)"
| "rename_typ f (typ_sel a0 a1 a2) = typ_sel (rename_avar f a0) a1 (rename_avar f a2)"
| "rename_typ f (typ_bnd a0) = typ_bnd (rename_typ f a0)"
| "rename_typ f (typ_fun a0 a1) = typ_fun (rename_typ f a0) (rename_typ f a1)"
| "rename_typ f (typ_nocap) = typ_nocap"
| "rename_dec f (dec_typ a0 a1 a2) = dec_typ a0 (rename_typ f a1) (rename_typ f a2)"
| "rename_dec f (dec_fld a0 a1 a2) = dec_fld a0 (rename_typ f a1) (rename_typ f a2)"
| "rename_dec f (dec_met a0 a1 a2 a3) = dec_met a0 (rename_typ f a1) (rename_typ f a2) (rename_typ f a3)"

fun rename_trm :: "(var \<Rightarrow> var) \<Rightarrow> trm \<Rightarrow> trm"
and rename_lit :: "(var \<Rightarrow> var) \<Rightarrow> lit \<Rightarrow> lit"
and rename_def :: "(var \<Rightarrow> var) \<Rightarrow> decl \<Rightarrow> decl"
and rename_defs :: "(var \<Rightarrow> var) \<Rightarrow> defs \<Rightarrow> defs" where
"rename_trm f (trm_var a0) = trm_var (rename_avar f a0)"
| "rename_trm f (trm_read a0 a1) = trm_read (rename_avar f a0) a1"
| "rename_trm f (trm_apply a0 a1) = trm_apply (rename_avar f a0) (rename_avar f a1)"
| "rename_trm f (trm_let a0 a1) = trm_let (rename_trm f a0) (rename_trm f a1)"
| "rename_trm f (trm_lit a0 a1) = trm_lit (rename_lit f a0) (rename_trm f a1)"
| "rename_trm f (trm_write a0 a1 a2) = trm_write (rename_avar f a0) a1 (rename_avar f a2)"
| "rename_trm f (trm_call a0 a1 a2) = trm_call (rename_avar f a0) a1 (rename_avar f a2)"
| "rename_lit f (lit_fun a0 a1) = lit_fun (rename_typ f a0) (rename_trm f a1)"
| "rename_lit f (lit_obj a0 a1) = lit_obj (rename_typ f a0) (rename_defs f a1)"
| "rename_def f (def_typ a0 a1) = def_typ a0 (rename_typ f a1)"
| "rename_def f (def_fld a0 a1) = def_fld a0 (rename_avar f a1)"
| "rename_def f (def_met a0 a1) = def_met a0 (rename_trm f a1)"
| "rename_defs f (defs_nil) = defs_nil"
| "rename_defs f (defs_cons a0 a1) = defs_cons (rename_defs f a0) (rename_def f a1)"

lemma rename_open_avar [simp]:
  "rename_avar f (open_rec_avar k x a) = open_rec_avar k (f x) (rename_avar f a)"
  by (cases a) auto

lemma rename_open_type [simp]:
  "rename_typ f (open_rec_typ k x T) = open_rec_typ k (f x) (rename_typ f T)"
  and rename_open_dec [simp]: "rename_dec f (open_rec_dec k x D) = open_rec_dec k (f x) (rename_dec f D)"
  by (induction T and D arbitrary: k and k rule: typ.induct dec.induct) simp_all

lemma rename_open_term [simp]:
  "rename_trm f (open_rec_trm k x t) = open_rec_trm k (f x) (rename_trm f t)"
  and rename_open_lit [simp]: "rename_lit f (open_rec_lit k x l) = open_rec_lit k (f x) (rename_lit f l)"
  and rename_open_def [simp]: "rename_def f (open_rec_def k x d) = open_rec_def k (f x) (rename_def f d)"
  and rename_open_defs [simp]: "rename_defs f (open_rec_defs k x ds) = open_rec_defs k (f x) (rename_defs f ds)"
  by (induction t and l and d and ds arbitrary: k and k and k and k rule: trm.induct lit.induct decl.induct defs.induct)
     simp_all

lemma rename_avar_cong:
  "(\<And>x. x |\<in>| fv_avar a \<Longrightarrow> f x = g x) \<Longrightarrow> rename_avar f a = rename_avar g a"
  by (cases a) simp_all

lemma rename_type_cong:
  "(\<And>x. x |\<in>| fv_typ T \<Longrightarrow> f x = g x) \<Longrightarrow> rename_typ f T = rename_typ g T"
  and "(\<And>x. x |\<in>| fv_dec D \<Longrightarrow> f x = g x) \<Longrightarrow> rename_dec f D = rename_dec g D"
  by (induction T and D rule: typ.induct dec.induct) (auto intro: rename_avar_cong)

lemma rename_term_cong:
  "(\<And>x. x |\<in>| fv_trm t \<Longrightarrow> f x = g x) \<Longrightarrow> rename_trm f t = rename_trm g t"
  and "(\<And>x. x |\<in>| fv_lit l \<Longrightarrow> f x = g x) \<Longrightarrow> rename_lit f l = rename_lit g l"
  and "(\<And>x. x |\<in>| fv_def d \<Longrightarrow> f x = g x) \<Longrightarrow> rename_def f d = rename_def g d"
  and rename_defs_cong: "(\<And>x. x |\<in>| fv_defs ds \<Longrightarrow> f x = g x) \<Longrightarrow> rename_defs f ds = rename_defs g ds"
  by (induction t and l and d and ds rule: trm.induct lit.induct decl.induct defs.induct)
     (auto intro: rename_avar_cong rename_type_cong)

lemma rename_avar_id [simp]:
  "rename_avar (\<lambda>x. x) a = a"
  by (cases a) simp_all

lemma rename_type_id [simp]:
  "rename_typ (\<lambda>x. x) T = T" and "rename_dec (\<lambda>x. x) D = D"
  by (induction T and D rule: typ.induct dec.induct) simp_all

lemma rename_term_id [simp]:
  "rename_trm (\<lambda>x. x) t = t" and "rename_lit (\<lambda>x. x) l = l" and "rename_def (\<lambda>x. x) d = d" and "rename_defs (\<lambda>x. x) ds = ds"
  by (induction t and l and d and ds rule: trm.induct lit.induct decl.induct defs.induct)
     simp_all

lemma rename_bound_comparison [simp]:
  "rename_avar f a = avar_b k \<longleftrightarrow> a = avar_b k"
  "avar_b k = rename_avar f a \<longleftrightarrow> avar_b k = a"
  by (cases a; simp)+

lemma rename_nulary [simp]:
  "typ_nulary T \<Longrightarrow> rename_typ f T = T"
  by (erule typ_nulary.cases) simp_all

lemma rename_indep:
  "typ_indep (avar_b k) T \<Longrightarrow> typ_indep (avar_b k) (rename_typ f T)"
  apply (induction "avar_b k" T arbitrary: k rule: typ_indep.induct)
  apply (auto intro: typ_indep.intros)
  subgoal by (rule typ_indep_sel; simp)
  subgoal by (rule typ_indep_sel_normal; simp)
  done

lemma choose_fresh:
  "\<exists>x :: var. x |\<notin>| L"
  by (metis finite_fset finite_nat_set_iff_bounded_le le_imp_less_Suc less_not_refl3)

lemma open_avar_injective_pair:
  "x \<noteq> y \<Longrightarrow> open_rec_avar k x a = open_rec_avar k x b \<Longrightarrow>
   open_rec_avar k y a = open_rec_avar k y b \<Longrightarrow> a = b"
  by (cases a; cases b) (auto split: if_splits)

lemma open_type_injective_pair:
  "x \<noteq> y \<Longrightarrow> open_rec_typ k x S = open_rec_typ k x T \<Longrightarrow>
   open_rec_typ k y S = open_rec_typ k y T \<Longrightarrow> S = T"
  and "x \<noteq> y \<Longrightarrow> open_rec_dec k x C = open_rec_dec k x D \<Longrightarrow>
   open_rec_dec k y C = open_rec_dec k y D \<Longrightarrow> C = D"
  by (induction S and C arbitrary: T k and D k rule: typ.induct dec.induct)
     ((case_tac T; simp; blast intro: open_avar_injective_pair) |
      (case_tac D; simp; blast intro: open_avar_injective_pair))+

lemma open_type_injective_cofinite:
  "(\<And>x. x |\<notin>| L \<Longrightarrow> open_rec_typ k x S = open_rec_typ k x T) \<Longrightarrow> S = T"
proof -
  assume same: "\<And>x. x |\<notin>| L \<Longrightarrow> open_rec_typ k x S = open_rec_typ k x T"
  obtain x where x: "x |\<notin>| L" using choose_fresh by blast
  obtain y where "y |\<notin>| L |\<union>| {|x|}" using choose_fresh by blast
  then have y: "y |\<notin>| L" and "x \<noteq> y" by auto
  from open_type_injective_pair(1)[OF this(2) same[OF x] same[OF y]] show ?thesis .
qed

lemma open_type_injective_twice:
  "(\<And>x y. open_rec_typ 0 x (open_rec_typ 1 y S) = open_rec_typ 0 x (open_rec_typ 1 y T)) \<Longrightarrow> S = T"
  by (rule open_type_injective_cofinite[where L="{||}" and k=1])
     (rule open_type_injective_cofinite[where L="{||}" and k=0], assumption)

lemma tyq_empty_var:
  "tyq_var [] x y \<Longrightarrow> x = y"
  by (induction "[] :: renv" x y rule: tyq_var.induct) (simp_all add: binds_def)

lemma tyq_empty_type:
  "tyq_typ [] S T \<Longrightarrow> S = T"
proof (induction "[] :: renv" S T rule: tyq_typ.induct)
  case tyq_typ_fun
  then show ?case
    by (metis open_type_injective_cofinite[where L="{||}"])
next
  case tyq_typ_typ
  then show ?case
    by (metis open_type_injective_cofinite[where L="{||}"])
next
  case tyq_typ_bnd
  then show ?case
    by (metis open_type_injective_cofinite[where L="{||}"])
next
  case tyq_typ_met
  then show ?case
    by (metis open_type_injective_cofinite[where L="{||}"] open_type_injective_twice)
qed (auto dest: tyq_empty_var)

lemma size_open_avar [simp]:
  "size (open_rec_avar k x a) = size a"
  by (cases a) auto

lemma size_open_type [simp]:
  "size (open_rec_typ k x T) = size T"
  and "size (open_rec_dec k x D) = size D"
  by (induction T and D arbitrary: k and k rule: typ.induct dec.induct)
     simp_all

lemma tyq_refl:
  "tyq_typ e T T"
proof (induction T rule: measure_induct_rule[where f=size])
  case (less T)
  have IH: "tyq_typ e U U" if "size U < size T" for U
    using less that by blast
  show ?case
  proof (cases T)
    case typ_top
    then show ?thesis by (simp add: tyq_typ_nulary typ_nulary.intros)
  next
    case typ_bot
    then show ?thesis by (simp add: tyq_typ_nulary typ_nulary.intros)
  next
    case (typ_rcd D)
    show ?thesis
    proof (cases D)
      case dec_typ
      show ?thesis unfolding typ_rcd dec_typ
        by (rule tyq_typ_typ; intro allI IH; simp add: typ_rcd dec_typ)
    next
      case dec_fld
      show ?thesis unfolding typ_rcd dec_fld
        by (rule tyq_typ_fld; rule IH; simp add: typ_rcd dec_fld)
    next
      case dec_met
      show ?thesis unfolding typ_rcd dec_met
        by (rule tyq_typ_met; intro allI IH; simp add: typ_rcd dec_met)
    qed
  next
    case typ_and
    show ?thesis unfolding typ_and
      by (rule tyq_typ_andor; (rule typ_andor.intros | rule IH); simp add: typ_and)
  next
    case typ_or
    show ?thesis unfolding typ_or
      by (rule tyq_typ_andor; (rule typ_andor.intros | rule IH); simp add: typ_or)
  next
    case typ_sel
    then show ?thesis by (simp add: tyq_typ_sel)
  next
    case typ_bnd
    show ?thesis unfolding typ_bnd
      by (rule tyq_typ_bnd; intro allI IH; simp add: typ_bnd)
  next
    case typ_fun
    show ?thesis unfolding typ_fun
      by (rule tyq_typ_fun; intro allI IH; simp add: typ_fun)
  next
    case typ_nocap
    then show ?thesis by (simp add: tyq_typ_nulary typ_nulary.intros)
  qed
qed

fun ctx_support :: "ctx \<Rightarrow> var fset" where
  "ctx_support ctx_empty = {||}"
| "ctx_support (ctx_push G x k T) = {|x|} |\<union>| fv_typ T |\<union>| ctx_support G"
| "ctx_support (ctx_stop G) = ctx_support G"
| "ctx_support (ctx_hide G) = ctx_support G"

inductive_simps ctx_binds_simps [simp]:
  "ctx_binds x T ctx_empty"
  "ctx_binds x T (ctx_push G y k S)"
  "ctx_binds x T (ctx_stop G)"
  "ctx_binds x T (ctx_hide G)"

inductive_simps ctx_vis_simps [simp]:
  "ctx_vis ctx_empty x"
  "ctx_vis (ctx_push G y k S) x"
  "ctx_vis (ctx_stop G) x"
  "ctx_vis (ctx_hide G) x"

lemma ctx_binds_support:
  "ctx_binds x T G \<Longrightarrow> x |\<in>| ctx_support G"
  "ctx_binds x T G \<Longrightarrow> fv_typ T |\<subseteq>| ctx_support G"
  by (induction G) auto+

lemma ctx_vis_has_binding:
  "ctx_vis G x \<Longrightarrow> \<exists>T. ctx_binds x T G"
  by (induction G) auto

definition ctx_extends where
  "ctx_extends G H \<longleftrightarrow> (\<forall>x T. ctx_binds x T G \<longrightarrow> ctx_binds x T H)"

lemma ctx_extends_push:
  "ctx_extends G H \<Longrightarrow> ctx_extends (ctx_push G x k T) (ctx_push H x k T)"
  by (auto simp: ctx_extends_def)

lemma ctx_extends_fresh:
  "x |\<notin>| ctx_support G \<Longrightarrow> ctx_extends G (ctx_push G x k T)"
  by (auto simp: ctx_extends_def dest: ctx_binds_support)

lemma ctx_extends_hide [simp]:
  "ctx_extends G (ctx_hide G)"
  "ctx_extends (ctx_hide G) G"
  by (simp_all add: ctx_extends_def)

lemma typing_ctx_extends:
  "ty_var md G go e x T \<Longrightarrow> ctx_extends G H \<Longrightarrow> ty_var md H go e x T"
  and weaken_subtype: "subtyp md G go e S T \<Longrightarrow> ctx_extends G H \<Longrightarrow> subtyp md H go e S T"
  and weaken_incap: "ty_incap md G go e S T \<Longrightarrow> ctx_extends G H \<Longrightarrow> ty_incap md H go e S T"
proof (induction arbitrary: H and H and H rule: ty_var_subtyp_ty_incap.inducts)
  case (subtyp_fun m G e S2 S1 L T1 T2 H)
  show ?case
  proof (rule Rodot_Typing.subtyp_fun[where vL=L])
    from subtyp_fun show "mode_has_fun' m = True" by blast
    from subtyp_fun show "subtyp m H objctx_empty e S2 S1" by blast
    show "\<forall>x. x |\<notin>| L \<longrightarrow>
      subtyp m (ctx_push H x v_par S2) objctx_empty e (open_rec_typ 0 x T1) (open_rec_typ 0 x T2)"
      using subtyp_fun ctx_extends_push by metis
  qed
next
  case (subtyp_met m G e S2 S1 L C2 C1 T1 T2 a H)
  show ?case
  proof (rule Rodot_Typing.subtyp_met[where vL=L])
    from subtyp_met show "subtyp m H objctx_empty e S2 S1" by blast
    show "\<forall>x. x |\<notin>| L \<longrightarrow>
      subtyp m (ctx_push H x v_par S2) objctx_empty e (open_rec_typ 0 x C2) (open_rec_typ 0 x C1)"
      using subtyp_met ctx_extends_push by metis
    from subtyp_met show "mode_sef' m = mode_sef_guarantee \<longrightarrow> typ_indep (avar_b 0) C2 \<longrightarrow>
      typ_indep (avar_b 0) C1" by blast
    show "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>y. y \<noteq> x \<longrightarrow> y |\<notin>| L \<longrightarrow>
      subtyp m (ctx_push (ctx_push H x v_par S2) y v_recv (open_rec_typ 0 x C2)) objctx_empty e
        (open_rec_typ 0 x (open_rec_typ 1 y T1)) (open_rec_typ 0 x (open_rec_typ 1 y T2)))"
      using subtyp_met ctx_extends_push by metis
  qed
next
  case ty_var_sub
  then show ?case by (metis Rodot_Typing.ty_var_sub)
qed (auto intro: ty_var_subtyp_ty_incap.intros simp: ctx_extends_def)


lemma resize_incap_aux:
  "ty_var md G go e x T \<Longrightarrow> True"
  and "subtyp md G go e S T \<Longrightarrow> True"
  and resize_incap: "ty_incap md G go e S T \<Longrightarrow> subtyp md G go e S T"
  by (induction rule: ty_var_subtyp_ty_incap.inducts)
     (blast intro: subtyp_refl subtyp_top subtyp_bot subtyp_trans subtyp_sel1
       subtyp_and11 subtyp_and12 subtyp_and2 subtyp_or11 subtyp_or12 subtyp_or2)+

lemma rename_update_type [simp]:
  "x |\<notin>| fv_typ T \<Longrightarrow> rename_typ (f(x := y)) T = rename_typ f T"
  by (intro rename_type_cong) auto

lemma rename_update_term [simp]:
  "x |\<notin>| fv_trm t \<Longrightarrow> rename_trm (f(x := y)) t = rename_trm f t"
  and rename_update_defs [simp]: "x |\<notin>| fv_defs ds \<Longrightarrow> rename_defs (f(x := y)) ds = rename_defs f ds"
  by (rule rename_term_cong(1); auto) (rule rename_defs_cong; auto)

definition ctx_transport where
  "ctx_transport md f G H \<longleftrightarrow>
    (\<forall>x T. ctx_binds x T G \<longrightarrow> ty_var md H objctx_empty [] (f x) (rename_typ f T)) \<and>
    (\<forall>x. ctx_vis G x \<longrightarrow> ctx_vis H (f x))"

lemma transported_var:
  "ctx_transport md f G H \<Longrightarrow> ctx_binds x T G \<Longrightarrow>
    ty_var md H objctx_empty [] (f x) (rename_typ f T)"
  by (simp add: ctx_transport_def)

lemma transported_vis:
  "ctx_transport md f G H \<Longrightarrow> ctx_vis G x \<Longrightarrow> ctx_vis H (f x)"
  by (simp add: ctx_transport_def)

lemma ctx_transport_id:
  "ctx_extends G H \<Longrightarrow> (\<And>x. ctx_vis G x \<Longrightarrow> ctx_vis H x) \<Longrightarrow> ctx_transport md id G H"
  by (auto simp: ctx_transport_def ctx_extends_def id_def intro: ty_var_var)

lemma ctx_transport_refl [simp]:
  "ctx_transport md id G G"
  by (rule ctx_transport_id) (simp_all add: ctx_extends_def)

lemma ctx_transport_refl_lambda [simp]:
  "ctx_transport md (\<lambda>x. x) G G"
  using ctx_transport_refl[of md G] by (simp add: id_def)

lemma ctx_transport_hide:
  "ctx_transport md f G H \<Longrightarrow> ctx_transport md f (ctx_hide G) (ctx_hide H)"
  by (auto simp: ctx_transport_def intro: typing_ctx_extends[OF _ ctx_extends_hide(1)])

lemma ctx_transport_push_general:
  assumes rel: "ctx_transport md f G H"
    and x: "x |\<notin>| ctx_support G"
    and y: "y |\<notin>| ctx_support H"
  shows "ctx_transport md (f(x := y)) (ctx_push G x k S) (ctx_push H y k (rename_typ (f(x := y)) S))"
proof (unfold ctx_transport_def, intro conjI allI impI)
  fix z T
  assume "ctx_binds z T (ctx_push G x k S)"
  then show "ty_var md (ctx_push H y k (rename_typ (f(x := y)) S)) objctx_empty [] ((f(x := y)) z)
        (rename_typ (f(x := y)) T)"
  proof (cases "z = x")
    case True
    with \<open>ctx_binds z T (ctx_push G x k S)\<close> show ?thesis
      by (auto intro: ty_var_var)
  next
    case False
    with \<open>ctx_binds z T (ctx_push G x k S)\<close> have old: "ctx_binds z T G" by simp
    with x have fresh: "x |\<notin>| fv_typ T"
      by (meson ctx_binds_support(2) fsubsetD)
    from transported_var[OF rel old] y False fresh show ?thesis
      by (simp add: typing_ctx_extends ctx_extends_fresh)
  qed
next
  fix z
  assume "ctx_vis (ctx_push G x k S) z"
  then show "ctx_vis (ctx_push H y k (rename_typ (f(x := y)) S)) ((f(x := y)) z)"
    by (auto intro: transported_vis[OF rel])
qed

lemma ctx_transport_push:
  assumes rel: "ctx_transport md f G H"
    and x: "x |\<notin>| ctx_support G"
    and y: "y |\<notin>| ctx_support H"
    and S: "x |\<notin>| fv_typ S"
  shows "ctx_transport md (f(x := y)) (ctx_push G x k S) (ctx_push H y k (rename_typ f S))"
  using ctx_transport_push_general[OF rel x y, where k=k and S=S] S by simp

lemma ctx_transport_substitute_general:
  assumes rel: "ctx_transport md f G H"
    and x: "x |\<notin>| ctx_support G"
    and y: "ty_var md H objctx_empty [] y (rename_typ (f(x := y)) S)" "ctx_vis H y"
  shows "ctx_transport md (f(x := y)) (ctx_push G x k S) H"
proof (unfold ctx_transport_def, intro conjI allI impI)
  fix z T
  assume "ctx_binds z T (ctx_push G x k S)"
  then show "ty_var md H objctx_empty [] ((f(x := y)) z) (rename_typ (f(x := y)) T)"
  proof (cases "z = x")
    case True
    with y \<open>ctx_binds z T (ctx_push G x k S)\<close> show ?thesis by simp
  next
    case False
    with \<open>ctx_binds z T (ctx_push G x k S)\<close> have old: "ctx_binds z T G" by simp
    with x have "x |\<notin>| fv_typ T" by (meson ctx_binds_support(2) fsubsetD)
    with transported_var[OF rel old] False show ?thesis by simp
  qed
next
  fix z
  assume "ctx_vis (ctx_push G x k S) z"
  with y show "ctx_vis H ((f(x := y)) z)"
    by (auto intro: transported_vis[OF rel])
qed

lemma ctx_transport_substitute:
  assumes rel: "ctx_transport md f G H"
    and x: "x |\<notin>| ctx_support G"
    and S: "x |\<notin>| fv_typ S"
    and y: "ty_var md H objctx_empty [] y (rename_typ f S)" "ctx_vis H y"
  shows "ctx_transport md (f(x := y)) (ctx_push G x k S) H"
  by (rule ctx_transport_substitute_general[OF rel x]) (simp_all add: S y)

lemma transport_binder:
  assumes rel: "ctx_transport md f G H"
    and y: "y |\<notin>| ctx_support H"
    and step: "\<And>x h K. x |\<notin>| L \<Longrightarrow>
      ctx_transport md h (ctx_push G x k S) K \<Longrightarrow> P x h K"
    and result: "\<And>x. x |\<notin>| B \<Longrightarrow>
      P x (f(x := y)) (ctx_push H y k (rename_typ f S)) \<Longrightarrow> Q"
  shows Q
proof -
  obtain x where "x |\<notin>| L |\<union>| B |\<union>| ctx_support G |\<union>| fv_typ S"
    using choose_fresh by blast
  with rel y have "x |\<notin>| B" "P x (f(x := y)) (ctx_push H y k (rename_typ f S))"
    by (auto intro: step ctx_transport_push)
  then show Q by (rule result)
qed


lemma transport_subtyping_scope:
  assumes rel: "ctx_transport md f G H"
    and step: "\<forall>x. x |\<notin>| L \<longrightarrow>
      (\<forall>g K. ctx_transport md g (ctx_push G x v_par S) K \<longrightarrow>
        subtyp md K objctx_empty [] (rename_typ g (open_rec_typ 0 x T))
          (rename_typ g (open_rec_typ 0 x U)))"
  shows "\<forall>y. y |\<notin>| ctx_support H \<longrightarrow>
      subtyp md (ctx_push H y v_par (rename_typ f S)) objctx_empty []
        (open_rec_typ 0 y (rename_typ f T)) (open_rec_typ 0 y (rename_typ f U))"
proof (intro allI impI)
  fix y
  assume y: "y |\<notin>| ctx_support H"
  show "subtyp md (ctx_push H y v_par (rename_typ f S)) objctx_empty []
      (open_rec_typ 0 y (rename_typ f T)) (open_rec_typ 0 y (rename_typ f U))"
    by (rule transport_binder[OF rel y, where L=L and B="fv_typ T |\<union>| fv_typ U"
            and P="\<lambda>x g K. subtyp md K objctx_empty [] (rename_typ g (open_rec_typ 0 x T))
              (rename_typ g (open_rec_typ 0 x U))"])
       (use step in auto)
qed

lemma transport_two_scopes:
  assumes rel: "ctx_transport md f G H"
    and u: "u |\<notin>| ctx_support H"
    and v: "v |\<notin>| ctx_support (ctx_push H u v_par (rename_typ f S))"
  obtains x y g where "x |\<notin>| L" "y |\<notin>| L" "x \<noteq> y"
    "g x = u" "g y = v"
    "\<And>z. z |\<in>| B \<Longrightarrow> g z = f z"
    "ctx_transport md g
      (ctx_push (ctx_push G x v_par S) y v_recv (open_rec_typ 0 x C))
      (ctx_push (ctx_push H u v_par (rename_typ f S)) v v_recv (open_rec_typ 0 u (rename_typ f C)))"
proof -
  obtain x where x: "x |\<notin>| L |\<union>| B |\<union>| ctx_support G |\<union>| fv_typ S |\<union>| fv_typ C"
    using choose_fresh by blast
  let ?G = "ctx_push G x v_par S"
  let ?H = "ctx_push H u v_par (rename_typ f S)"
  let ?f = "f(x := u)"
  have rel1: "ctx_transport md ?f ?G ?H"
    using x by (auto intro: ctx_transport_push[OF rel _ u])
  obtain y where y: "y |\<notin>| L |\<union>| B |\<union>| ctx_support ?G |\<union>| fv_typ (open_rec_typ 0 x C)"
    using choose_fresh by blast
  have "ctx_transport md (?f(y := v))
      (ctx_push ?G y v_recv (open_rec_typ 0 x C))
      (ctx_push ?H v v_recv (open_rec_typ 0 u (rename_typ f C)))"
    using x y ctx_transport_push[OF rel1 _ v, where k=v_recv and S="open_rec_typ 0 x C"]
    by simp
  with x y show thesis by (intro that[of x y "?f(y := v)"]) auto
qed

lemma fv_rename_avar [simp]:
  "fv_avar (rename_avar f a) = fimage f (fv_avar a)"
  by (cases a) simp_all

lemma fv_rename_type:
  "fv_typ (rename_typ f T) = fimage f (fv_typ T)"
  and "fv_dec (rename_dec f D) = fimage f (fv_dec D)"
  by (induction T and D rule: typ.induct dec.induct) (simp_all add: fimage_funion)

lemma transport_method_subtyping_scope:
  assumes rel: "ctx_transport md f G H"
    and step: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>y. y \<noteq> x \<longrightarrow> y |\<notin>| L \<longrightarrow>
      (\<forall>g K. ctx_transport md g (ctx_push (ctx_push G x v_par S) y v_recv (open_rec_typ 0 x C)) K
        \<longrightarrow> subtyp md K objctx_empty []
          (rename_typ g (open_rec_typ 0 x (open_rec_typ 1 y T)))
          (rename_typ g (open_rec_typ 0 x (open_rec_typ 1 y U)))))"
  shows "\<forall>u. u |\<notin>| ctx_support H |\<union>| fimage f (fv_typ S) \<longrightarrow>
    (\<forall>v. v \<noteq> u \<longrightarrow> v |\<notin>| ctx_support H |\<union>| fimage f (fv_typ S) \<longrightarrow>
      subtyp md (ctx_push (ctx_push H u v_par (rename_typ f S)) v v_recv (open_rec_typ 0 u (rename_typ f C)))
        objctx_empty [] (open_rec_typ 0 u (open_rec_typ 1 v (rename_typ f T)))
        (open_rec_typ 0 u (open_rec_typ 1 v (rename_typ f U))))"
proof (intro allI impI)
  fix u v
  assume u: "u |\<notin>| ctx_support H |\<union>| fimage f (fv_typ S)"
    and v: "v \<noteq> u" "v |\<notin>| ctx_support H |\<union>| fimage f (fv_typ S)"
  have "fv_typ (rename_typ f S) = fimage f (fv_typ S)"
    by (rule fv_rename_type)
  with v have fresh: "v |\<notin>| ctx_support (ctx_push H u v_par (rename_typ f S))"
    by simp
  obtain x y g where fresh_xy: "x |\<notin>| L" "y |\<notin>| L" "x \<noteq> y"
      and xy: "g x = u" "g y = v"
      and eq: "\<And>z. z |\<in>| fv_typ T |\<union>| fv_typ U \<Longrightarrow> g z = f z"
      and rel': "ctx_transport md g
        (ctx_push (ctx_push G x v_par S) y v_recv (open_rec_typ 0 x C))
        (ctx_push (ctx_push H u v_par (rename_typ f S)) v v_recv (open_rec_typ 0 u (rename_typ f C)))"
    using transport_two_scopes[OF rel _ fresh, where L=L and C=C and B="fv_typ T |\<union>| fv_typ U"] u
    by auto
  from eq have "rename_typ g T = rename_typ f T" "rename_typ g U = rename_typ f U"
    by (auto intro: rename_type_cong)
  with fresh_xy xy step rel' show "subtyp md
      (ctx_push (ctx_push H u v_par (rename_typ f S)) v v_recv (open_rec_typ 0 u (rename_typ f C)))
      objctx_empty [] (open_rec_typ 0 u (open_rec_typ 1 v (rename_typ f T)))
      (open_rec_typ 0 u (open_rec_typ 1 v (rename_typ f U)))"
    by (metis rename_open_type(1))
qed

inductive_simps indep_bound_simps [simp]:
  "typ_indep (avar_b k) typ_top"
  "typ_indep (avar_b k) typ_bot"
  "typ_indep (avar_b k) typ_nocap"
  "typ_indep (avar_b k) (typ_and S T)"
  "typ_indep (avar_b k) (typ_or S T)"
  "typ_indep (avar_b k) (typ_rcd (dec_typ A S T))"
  "typ_indep (avar_b k) (typ_rcd (dec_fld a S T))"
  "typ_indep (avar_b k) (typ_rcd (dec_met a C S T))"
  "typ_indep (avar_b k) (typ_sel x A y)"
  "typ_indep (avar_b k) (typ_fun S T)"
  "typ_indep (avar_b k) (typ_bnd T)"

lemma typ_nulary_iff:
  "typ_nulary T \<longleftrightarrow> T = typ_top \<or> T = typ_bot \<or> T = typ_nocap"
  by (auto elim: typ_nulary.cases intro: typ_nulary.intros)

lemma indep_rename_iff [simp]:
  "typ_indep (avar_b k) (rename_typ f T) \<longleftrightarrow> typ_indep (avar_b k) T"
  and "typ_indep (avar_b k) (typ_rcd (rename_dec f D)) \<longleftrightarrow> typ_indep (avar_b k) (typ_rcd D)"
  by (induction T and D arbitrary: k and k rule: typ.induct dec.induct) (simp_all add: typ_nulary_iff)

lemma ctx_transport_unused:
  assumes "ctx_transport md f G H" "x |\<notin>| ctx_support G"
  shows "ctx_transport md (f(x := y)) G H"
proof (unfold ctx_transport_def, intro conjI allI impI)
  fix z T
  assume b: "ctx_binds z T G"
  have "z \<noteq> x" "x |\<notin>| fv_typ T"
    using assms(2) ctx_binds_support(1,2)[OF b] by (auto dest: fsubsetD)
  with transported_var[OF assms(1) b] show "ty_var md H objctx_empty [] ((f(x := y)) z) (rename_typ (f(x := y)) T)"
    by simp
next
  fix z
  assume b: "ctx_vis G z"
  then have "z \<noteq> x" using ctx_vis_has_binding ctx_binds_support(1) assms(2) by blast
  with transported_vis[OF assms(1) b] show "ctx_vis H ((f(x := y)) z)" by simp
qed

lemma transport_bound_types:
  assumes rel: "ctx_transport md f G H"
    and hyp: "\<forall>x g K. ctx_transport md g G K \<longrightarrow>
      subtyp md K objctx_empty [] (rename_typ g (open_rec_typ 0 x S)) (rename_typ g (open_rec_typ 0 x T))"
  shows "\<forall>y. subtyp md H objctx_empty [] (open_rec_typ 0 y (rename_typ f S)) (open_rec_typ 0 y (rename_typ f T))"
proof
  fix y
  obtain x where x: "x |\<notin>| ctx_support G |\<union>| fv_typ S |\<union>| fv_typ T"
    using choose_fresh by blast
  with rel have "ctx_transport md (f(x := y)) G H" using ctx_transport_unused by auto
  from hyp[rule_format, OF this, of x] x
  show "subtyp md H objctx_empty [] (open_rec_typ 0 y (rename_typ f S)) (open_rec_typ 0 y (rename_typ f T))"
    by simp
qed

lemma transport_typing:
  "ty_var md G go e x T \<Longrightarrow> e = [] \<Longrightarrow> ctx_transport md f G H \<Longrightarrow> ty_var md H go [] (f x) (rename_typ f T)"
  and transport_subtype: "subtyp md G go e S T \<Longrightarrow> e = [] \<Longrightarrow> ctx_transport md f G H \<Longrightarrow> subtyp md H go [] (rename_typ f S) (rename_typ f T)"
  and transport_incap: "ty_incap md G go e S T \<Longrightarrow> e = [] \<Longrightarrow> ctx_transport md f G H \<Longrightarrow> ty_incap md H go [] (rename_typ f S) (rename_typ f T)"
proof (induction arbitrary: f H and f H and f H rule: ty_var_subtyp_ty_incap.inducts)
  case (subtyp_fun m G e S2 S1 L T1 T2 f H)
  have cast: "\<forall>x. x |\<notin>| L \<longrightarrow>
      (\<forall>g K. ctx_transport m g (ctx_push G x v_par S2) K \<longrightarrow>
        subtyp m K objctx_empty [] (rename_typ g (open_rec_typ 0 x T1)) (rename_typ g (open_rec_typ 0 x T2)))"
    using subtyp_fun by blast
  show ?case
    apply (simp only: rename_typ.simps)
    apply (rule Rodot_Typing.subtyp_fun[where vL="ctx_support H"])
    using subtyp_fun transport_subtyping_scope[OF _ cast, of f H]
    by blast+
next
  case (subtyp_typ m G e S2 S1 T1 T2 A f H)
  have cast1: "\<forall>x g K. ctx_transport m g G K \<longrightarrow>
    subtyp m K objctx_empty [] (rename_typ g (open_rec_typ 0 x S2)) (rename_typ g (open_rec_typ 0 x S1))"
    using subtyp_typ by blast
  have cast2: "\<forall>x g K. ctx_transport m g G K \<longrightarrow>
    subtyp m K objctx_empty [] (rename_typ g (open_rec_typ 0 x T1)) (rename_typ g (open_rec_typ 0 x T2))"
    using subtyp_typ by blast
  show ?case
    apply simp
    apply (rule Rodot_Typing.subtyp_typ)
    using subtyp_typ transport_bound_types[OF _ cast1, of f H] transport_bound_types[OF _ cast2, of f H]
    by blast+
next
  case (subtyp_met m G e S2 S1 L C2 C1 T1 T2 a f H)
  have cast1: "\<forall>x. x |\<notin>| L \<longrightarrow>
      (\<forall>g K. ctx_transport m g (ctx_push G x v_par S2) K \<longrightarrow>
        subtyp m K objctx_empty [] (rename_typ g (open_rec_typ 0 x C2)) (rename_typ g (open_rec_typ 0 x C1)))"
    using subtyp_met by blast
  have cast2: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>y. y \<noteq> x \<longrightarrow> y |\<notin>| L \<longrightarrow>
      (\<forall>g K. ctx_transport m g (ctx_push (ctx_push G x v_par S2) y v_recv (open_rec_typ 0 x C2)) K
        \<longrightarrow> subtyp m K objctx_empty []
          (rename_typ g (open_rec_typ 0 x (open_rec_typ 1 y T1)))
          (rename_typ g (open_rec_typ 0 x (open_rec_typ 1 y T2)))))"
    using subtyp_met by blast
  show ?case
    unfolding rename_typ.simps rename_dec.simps
  proof (rule Rodot_Typing.subtyp_met[where vL="ctx_support H |\<union>| fimage f (fv_typ S2)"])
    from subtyp_met show "subtyp m H objctx_empty [] (rename_typ f S2) (rename_typ f S1)" by blast
    from subtyp_met transport_subtyping_scope[OF _ cast1, of f H] show "\<forall>x. x |\<notin>| ctx_support H |\<union>| fimage f (fv_typ S2) \<longrightarrow>
        subtyp m (ctx_push H x v_par (rename_typ f S2)) objctx_empty []
          (open_rec_typ 0 x (rename_typ f C2)) (open_rec_typ 0 x (rename_typ f C1))"
      by auto
    from subtyp_met show "mode_sef' m = mode_sef_guarantee \<longrightarrow>
      typ_indep (avar_b 0) (rename_typ f C2) \<longrightarrow> typ_indep (avar_b 0) (rename_typ f C1)"
      by simp
    from subtyp_met transport_method_subtyping_scope[OF _ cast2, of f H]
    show "\<forall>x. x |\<notin>| ctx_support H |\<union>| fimage f (fv_typ S2) \<longrightarrow>
      (\<forall>y. y \<noteq> x \<longrightarrow> y |\<notin>| ctx_support H |\<union>| fimage f (fv_typ S2) \<longrightarrow>
        subtyp m (ctx_push (ctx_push H x v_par (rename_typ f S2)) y v_recv (open_rec_typ 0 x (rename_typ f C2)))
        objctx_empty [] (open_rec_typ 0 x (open_rec_typ 1 y (rename_typ f T1)))
        (open_rec_typ 0 x (open_rec_typ 1 y (rename_typ f T2))))"
      by blast
  qed
next
  case ty_var_sub
  then show ?case by (metis Rodot_Typing.ty_var_sub)
next
  case subtyp_trans
  then show ?case by (metis Rodot_Typing.subtyp_trans)
next
  case (ty_incap_sel m G e x A S T y U f H)
  from ty_incap_sel have rec: "ty_var m H objctx_empty [] (f x) (rename_typ f (typ_rcd (dec_typ A S T)))"
    by blast
  from ty_incap_sel have inh: "ty_incap m H objctx_empty [] (rename_typ f (open_rec_typ 0 y T)) (rename_typ f U)"
    by blast
  have "ty_incap m H objctx_empty [] (typ_sel (avar_f (f x)) A (avar_f (f y))) (rename_typ f U)"
    by (rule Rodot_Typing.ty_incap_sel[OF rec[simplified] inh[simplified]])
  then show ?case by simp
qed (auto intro: ty_var_subtyp_ty_incap.intros transported_var dest: tyq_empty_type)

lemma cofinite_subtype_instance:
  assumes all: "\<forall>x. x |\<notin>| L \<longrightarrow>
    subtyp md (ctx_push G x k S) objctx_empty [] (open_rec_typ 0 x T) (open_rec_typ 0 x U)"
    and arg: "ty_var md G objctx_empty [] z S" "ctx_vis G z"
  shows "subtyp md G objctx_empty [] (open_rec_typ 0 z T) (open_rec_typ 0 z U)"
proof -
  obtain x where x: "x |\<notin>| L |\<union>| ctx_support G |\<union>| fv_typ S |\<union>| fv_typ T |\<union>| fv_typ U"
    using choose_fresh by blast
  let ?f = "id(x := z)"
  have rel: "ctx_transport md ?f (ctx_push G x k S) G"
    using x arg by (auto simp: id_def intro!: ctx_transport_substitute ctx_transport_id simp: ctx_extends_def)
  from x all have "subtyp md (ctx_push G x k S) objctx_empty [] (open_rec_typ 0 x T) (open_rec_typ 0 x U)"
    by auto
  from transport_subtype[OF this refl rel] x show ?thesis by (simp add: id_def)
qed

lemma transport_capbound:
  "ty_capbnd md C G go e S T \<Longrightarrow> e = [] \<Longrightarrow> ctx_transport md f G H \<Longrightarrow>
    ty_capbnd md C H go [] (rename_typ f S) (rename_typ f T)"
proof (induction rule: ty_capbnd.induct)
  case (ty_capbnd_sel md G e x B S T C y U)
  from ty_capbnd_sel have v: "ty_var md H objctx_empty [] (f x) (typ_rcd (dec_typ B (rename_typ f S) (rename_typ f T)))"
    using transport_typing[where f=f and H=H and T="typ_rcd (dec_typ B S T)", OF _ refl] by auto
  from ty_capbnd_sel have cap: "ty_capbnd md C H objctx_empty [] (open_rec_typ 0 (f y) (rename_typ f T)) (rename_typ f U)"
    by simp
  from Rodot_Typing.ty_capbnd_sel[OF v cap] show ?case by simp
qed (auto intro: ty_capbnd.intros)

lemma transport_viewpoint:
  "viewpoint_adapt md x G objctx_empty [] S T \<Longrightarrow> ctx_transport md f G H \<Longrightarrow>
    viewpoint_adapt md (f x) H objctx_empty [] (rename_typ f S) (rename_typ f T)"
  by (cases "mode_viewpoint_adaptation' md")
     (auto simp: viewpoint_adapt_def elim!: viewpoint_adapt_cap.cases
        intro!: viewpoint_adapt_cap.intros transport_capbound transport_incap)

fun rename_object_ctx where
  "rename_object_ctx f objctx_empty = objctx_empty"
| "rename_object_ctx f (objctx_lit x T) = objctx_lit (f x) (rename_typ f T)"
| "rename_object_ctx f (objctx_heap x T) = objctx_heap (f x) (rename_typ f T)"

fun object_support where
  "object_support objctx_empty = {||}"
| "object_support (objctx_lit x T) = {|x|} |\<union>| fv_typ T"
| "object_support (objctx_heap x T) = {|x|} |\<union>| fv_typ T"

lemma rename_obj_cong:
  "(\<And>x. x |\<in>| object_support go \<Longrightarrow> f x = g x) \<Longrightarrow> rename_object_ctx f go = rename_object_ctx g go"
  by (cases go) (auto intro: rename_type_cong)

fun receiver_type where
  "receiver_type objctx_empty x y C = open_rec_typ 0 x C"
| "receiver_type (objctx_lit s T) x y C =
    typ_and (open_rec_typ 0 x C) (typ_and (open_rec_typ 0 s T) (open_rec_typ 0 y T))"
| "receiver_type (objctx_heap s T) x y C =
    typ_and (open_rec_typ 0 x C) (typ_and (open_rec_typ 0 s T) (open_rec_typ 0 y T))"

abbreviation method_base where
  "method_base md G \<equiv> if mode_visibility' md = mode_visibility_hide_method then ctx_hide G else G"

lemma method_context:
  "ctx_obj_met md G go x S y C =
    ctx_push (ctx_push (method_base md (ctx_obj G go)) x v_par S) y v_recv (receiver_type go x y C)"
  by (cases go) (simp_all add: ctx_obj_met_def Let_def)

lemma rename_receiver_type [simp]:
  "rename_typ f (receiver_type go x y C) =
    receiver_type (rename_object_ctx f go) (f x) (f y) (rename_typ f C)"
  by (cases go) simp_all

lemma rename_def_label [simp]:
  "def_label (rename_def f d) = def_label d"
  by (cases d) simp_all

lemma defs_induct_simple:
  assumes "P defs_nil" "\<And>ds d. P ds \<Longrightarrow> P (defs_cons ds d)"
  shows "P ds"
proof (induction ds rule: measure_induct_rule[where f=size])
  case (less ds)
  then show ?case by (cases ds) (auto intro: assms)
qed

lemma rename_def_lookup [simp]:
  "get_def l (rename_defs f ds) = map_option (rename_def f) (get_def l ds)"
  by (induction ds rule: defs_induct_simple) (simp_all split: if_splits)

lemma rename_object_literal_type [simp]:
  "rename_typ f (objlit_type md T) = objlit_type md (rename_typ f T)"
  by (cases "mode_objlit_refcaps' md") simp_all

lemma transport_term_scope:
  assumes rel: "ctx_transport md f G H"
    and step: "\<forall>x. x |\<notin>| L \<longrightarrow>
      (\<forall>g K. ctx_transport md g (ctx_push G x k S) K \<longrightarrow>
        ty_trm md K objctx_empty [] (rename_trm g (open_rec_trm 0 x t)) (rename_typ g T))"
  shows "\<forall>y. y |\<notin>| ctx_support H \<longrightarrow>
    ty_trm md (ctx_push H y k (rename_typ f S)) objctx_empty []
      (open_rec_trm 0 y (rename_trm f t)) (rename_typ f T)"
proof (intro allI impI)
  fix y
  assume y: "y |\<notin>| ctx_support H"
  show "ty_trm md (ctx_push H y k (rename_typ f S)) objctx_empty []
      (open_rec_trm 0 y (rename_trm f t)) (rename_typ f T)"
    by (rule transport_binder[OF rel y, where L=L and B="fv_trm t |\<union>| fv_typ T"
            and P="\<lambda>x g K. ty_trm md K objctx_empty [] (rename_trm g (open_rec_trm 0 x t)) (rename_typ g T)"])
       (use step in auto)
qed

lemma transport_function_scope:
  assumes rel: "ctx_transport md f G H"
    and step: "\<forall>x. x |\<notin>| L \<longrightarrow>
      (\<forall>g K. ctx_transport md g (ctx_push G x v_par S) K \<longrightarrow>
        ty_trm md K objctx_empty [] (rename_trm g (open_rec_trm 0 x t))
          (rename_typ g (open_rec_typ 0 x T)))"
  shows "\<forall>y. y |\<notin>| ctx_support H \<longrightarrow>
    ty_trm md (ctx_push H y v_par (rename_typ f S)) objctx_empty []
      (open_rec_trm 0 y (rename_trm f t)) (open_rec_typ 0 y (rename_typ f T))"
proof (intro allI impI)
  fix y
  assume y: "y |\<notin>| ctx_support H"
  show "ty_trm md (ctx_push H y v_par (rename_typ f S)) objctx_empty []
      (open_rec_trm 0 y (rename_trm f t)) (open_rec_typ 0 y (rename_typ f T))"
    by (rule transport_binder[OF rel y, where L=L and B="fv_trm t |\<union>| fv_typ T"
            and P="\<lambda>x g K. ty_trm md K objctx_empty [] (rename_trm g (open_rec_trm 0 x t))
              (rename_typ g (open_rec_typ 0 x T))"])
       (use step in auto)
qed

lemma transport_object_scope:
  assumes rel: "ctx_transport md f G H"
    and step: "\<forall>x. x |\<notin>| L \<longrightarrow>
      (\<forall>g K. ctx_transport md g (ctx_push G x v_self (open_rec_typ 0 x T))
          (ctx_obj K (rename_object_ctx g (objctx_lit x T))) \<longrightarrow>
        ty_defs md K (rename_object_ctx g (objctx_lit x T)) [] (rename_defs g (open_rec_defs 0 x ds))
          (rename_typ g (open_rec_typ 0 x T)))"
  shows "\<forall>y. y |\<notin>| ctx_support H \<longrightarrow>
    ty_defs md H (objctx_lit y (rename_typ f T)) []
      (open_rec_defs 0 y (rename_defs f ds)) (open_rec_typ 0 y (rename_typ f T))"
proof (intro allI impI)
  fix y
  assume y: "y |\<notin>| ctx_support H"
  obtain x where x: "x |\<notin>| L |\<union>| ctx_support G |\<union>| fv_typ T |\<union>| fv_defs ds"
    using choose_fresh by blast
  let ?g = "f(x := y)"
  from x have xf: "x |\<notin>| ctx_support G" by simp
  from ctx_transport_push_general[OF rel xf y, where k=v_self and S="open_rec_typ 0 x T"]
  have scope: "ctx_transport md ?g (ctx_push G x v_self (open_rec_typ 0 x T))
      (ctx_obj H (rename_object_ctx ?g (objctx_lit x T)))"
    by simp
  from x have fL: "x |\<notin>| L" by simp
  from step[rule_format, OF fL scope] x
  show "ty_defs md H (objctx_lit y (rename_typ f T)) []
      (open_rec_defs 0 y (rename_defs f ds)) (open_rec_typ 0 y (rename_typ f T))"
    by simp
qed

lemma transport_method_scope:
  assumes rel: "ctx_transport md f (ctx_obj G go) (ctx_obj H (rename_object_ctx f go))"
    and step: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>y. y \<noteq> x \<longrightarrow> y |\<notin>| L \<longrightarrow>
      (\<forall>g K. ctx_transport md g (ctx_obj_met md G go x S y C) K \<longrightarrow>
        ty_trm md K objctx_empty [] (rename_trm g (open_rec_trm 0 x (open_rec_trm 1 y t)))
          (rename_typ g (open_rec_typ 0 x (open_rec_typ 1 y T)))))"
  shows "\<forall>u. u |\<notin>| ctx_support (ctx_obj H (rename_object_ctx f go)) |\<union>| fimage f (fv_typ S) \<longrightarrow>
    (\<forall>v. v \<noteq> u \<longrightarrow> v |\<notin>| ctx_support (ctx_obj H (rename_object_ctx f go)) |\<union>| fimage f (fv_typ S) \<longrightarrow>
      ty_trm md (ctx_obj_met md H (rename_object_ctx f go) u (rename_typ f S) v (rename_typ f C)) objctx_empty []
        (open_rec_trm 0 u (open_rec_trm 1 v (rename_trm f t)))
        (open_rec_typ 0 u (open_rec_typ 1 v (rename_typ f T))))"
proof (intro allI impI)
  fix u v
  let ?G = "method_base md (ctx_obj G go)"
  let ?H = "method_base md (ctx_obj H (rename_object_ctx f go))"
  assume u: "u |\<notin>| ctx_support (ctx_obj H (rename_object_ctx f go)) |\<union>| fimage f (fv_typ S)"
    and v: "v \<noteq> u" "v |\<notin>| ctx_support (ctx_obj H (rename_object_ctx f go)) |\<union>| fimage f (fv_typ S)"
  let ?B = "object_support go |\<union>| fv_typ S |\<union>| fv_typ C |\<union>| fv_typ T |\<union>| fv_trm t"
  obtain x where x: "x |\<notin>| L |\<union>| ?B |\<union>| ctx_support ?G"
    using choose_fresh by blast
  let ?g = "f(x := u)"
  let ?G1 = "ctx_push ?G x v_par S"
  let ?H1 = "ctx_push ?H u v_par (rename_typ f S)"
  have rel1: "ctx_transport md ?g ?G1 ?H1"
    using rel x u by (auto intro: ctx_transport_hide ctx_transport_push)
  obtain y where y: "y |\<notin>| L |\<union>| ?B |\<union>| ctx_support ?G1"
    using choose_fresh by blast
  let ?g' = "?g(y := v)"
  have yx: "y \<noteq> x" using y by auto
  have eq: "rename_object_ctx ?g' go = rename_object_ctx f go"
    using x y by (intro rename_obj_cong) auto
  have scope: "ctx_transport md ?g' (ctx_obj_met md G go x S y C)
      (ctx_obj_met md H (rename_object_ctx f go) u (rename_typ f S) v (rename_typ f C))"
    using ctx_transport_push_general[OF rel1, where x=y and y=v and S="receiver_type go x y C" and k=v_recv]
      x y u v eq by (simp add: method_context fv_rename_type)
  from x y have fL: "x |\<notin>| L" "y |\<notin>| L" by auto
  from step[rule_format, OF fL(1) yx fL(2) scope] x y yx show "ty_trm md
      (ctx_obj_met md H (rename_object_ctx f go) u (rename_typ f S) v (rename_typ f C)) objctx_empty []
      (open_rec_trm 0 u (open_rec_trm 1 v (rename_trm f t)))
      (open_rec_typ 0 u (open_rec_typ 1 v (rename_typ f T)))"
    by simp
qed

lemma transport_actual_scopes:
  assumes rel: "ctx_transport md f G H"
    and arg: "ty_var md H objctx_empty [] u (rename_typ f S)" "ctx_vis H u"
    and rec: "ty_var md H objctx_empty [] v (receiver_type (rename_object_ctx f go) u v (rename_typ f C))" "ctx_vis H v"
  obtains x y g where "x |\<notin>| L" "y |\<notin>| L" "y \<noteq> x"
    "g x = u" "g y = v"
    "\<And>z. z |\<in>| B \<Longrightarrow> g z = f z"
    "ctx_transport md g
      (ctx_push (ctx_push G x v_par S) y v_recv (receiver_type go x y C)) H"
proof -
  let ?B = "B |\<union>| object_support go |\<union>| fv_typ S |\<union>| fv_typ C"
  obtain x where x: "x |\<notin>| L |\<union>| ?B |\<union>| ctx_support G"
    using choose_fresh by blast
  let ?g = "f(x := u)"
  let ?G1 = "ctx_push G x v_par S"
  have rel1: "ctx_transport md ?g ?G1 H"
    using x arg by (auto intro: ctx_transport_substitute[OF rel])
  obtain y where y: "y |\<notin>| L |\<union>| ?B |\<union>| ctx_support ?G1"
    using choose_fresh by blast
  let ?g' = "?g(y := v)"
  have eq: "rename_object_ctx ?g' go = rename_object_ctx f go"
    using x y by (intro rename_obj_cong) auto
  have "ctx_transport md ?g' (ctx_push ?G1 y v_recv (receiver_type go x y C)) H"
    using ctx_transport_substitute_general[OF rel1, where x=y and y=v and S="receiver_type go x y C" and k=v_recv]
      x y rec eq by simp
  with x y show thesis by (intro that[of x y ?g']) auto
qed

lemma cofinite_method_subtype_instance:
  assumes all: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>y. y \<noteq> x \<longrightarrow> y |\<notin>| L \<longrightarrow>
    subtyp md (ctx_push (ctx_push G x v_par S) y v_recv (open_rec_typ 0 x C)) objctx_empty []
      (open_rec_typ 0 x (open_rec_typ 1 y T)) (open_rec_typ 0 x (open_rec_typ 1 y U)))"
    and arg: "ty_var md G objctx_empty [] z S" "ctx_vis G z"
    and rec: "ty_var md G objctx_empty [] w (open_rec_typ 0 z C)" "ctx_vis G w"
  shows "subtyp md G objctx_empty [] (open_rec_typ 0 z (open_rec_typ 1 w T)) (open_rec_typ 0 z (open_rec_typ 1 w U))"
proof -
  have base: "ctx_transport md id G G" by (auto intro!: ctx_transport_id simp: ctx_extends_def)
  obtain x y g where x: "x |\<notin>| L" "y |\<notin>| L" "y \<noteq> x"
      and xy: "g x = z" "g y = w"
      and eq: "\<And>k. k |\<in>| fv_typ T |\<union>| fv_typ U \<Longrightarrow> g k = k"
      and rel: "ctx_transport md g
        (ctx_push (ctx_push G x v_par S) y v_recv (open_rec_typ 0 x C)) G"
    using transport_actual_scopes[OF base, where go=objctx_empty and C=C and S=S
        and u=z and v=w and L=L and B="fv_typ T |\<union>| fv_typ U"]
      arg rec by (auto simp: id_def)
  have "rename_typ g T = T" "rename_typ g U = U"
    using eq rename_type_cong[of _ _ "\<lambda>k. k"] by auto
  moreover from x all have "subtyp md (ctx_push (ctx_push G x v_par S) y v_recv (open_rec_typ 0 x C)) objctx_empty []
      (open_rec_typ 0 x (open_rec_typ 1 y T)) (open_rec_typ 0 x (open_rec_typ 1 y U))"
    by auto
  from transport_subtype[OF this refl rel] xy calculation show ?thesis by simp
qed

lemma transport_fun_variable:
  "ty_var md G objctx_empty [] x (typ_fun S T) \<Longrightarrow> ctx_transport md f G H \<Longrightarrow>
    ty_var md H objctx_empty [] (f x) (typ_fun (rename_typ f S) (rename_typ f T))"
  using transport_typing[where T="typ_fun S T", OF _ refl] by simp

lemma transport_record_variable:
  "ty_var md G objctx_empty [] x (typ_rcd D) \<Longrightarrow> ctx_transport md f G H \<Longrightarrow>
    ty_var md H objctx_empty [] (f x) (typ_rcd (rename_dec f D))"
  using transport_typing[where T="typ_rcd D", OF _ refl] by simp

lemma transport_field_variable:
  "ty_var md G objctx_empty [] x (typ_rcd (dec_fld a S T)) \<Longrightarrow> ctx_transport md f G H \<Longrightarrow>
    ty_var md H objctx_empty [] (f x) (typ_rcd (dec_fld a (rename_typ f S) (rename_typ f T)))"
  using transport_record_variable[where D="dec_fld a S T"] by simp

lemma transport_method_variable:
  "ty_var md G objctx_empty [] x (typ_rcd (dec_met a C S T)) \<Longrightarrow> ctx_transport md f G H \<Longrightarrow>
    ty_var md H objctx_empty [] (f x) (typ_rcd (dec_met a (rename_typ f C) (rename_typ f S) (rename_typ f T)))"
  using transport_record_variable[where D="dec_met a C S T"] by simp

lemma transport_mut_variable:
  "ty_var md G objctx_empty [] x (typ_rcd (dec_typ (typ_label_refcap a) typ_bot typ_bot)) \<Longrightarrow>
    ctx_transport md f G H \<Longrightarrow>
    ty_var md H objctx_empty [] (f x) (typ_rcd (dec_typ (typ_label_refcap a) typ_bot typ_bot))"
  using transport_record_variable[where D="dec_typ (typ_label_refcap a) typ_bot typ_bot"] by simp

lemma transport_open_variable:
  "ty_var md G objctx_empty [] x (open_rec_typ 0 z T) \<Longrightarrow> ctx_transport md f G H \<Longrightarrow>
    ty_var md H objctx_empty [] (f x) (open_rec_typ 0 (f z) (rename_typ f T))"
  using transport_typing[where T="open_rec_typ 0 z T", OF _ refl] by simp

lemma transport_terms:
  "ty_trm md G go e t T \<Longrightarrow> e = [] \<Longrightarrow>
    ctx_transport md f (ctx_obj G go) (ctx_obj H (rename_object_ctx f go)) \<Longrightarrow>
    ty_trm md H (rename_object_ctx f go) [] (rename_trm f t) (rename_typ f T)"
  and transport_literal: "ty_lit md G go e l T \<Longrightarrow> e = [] \<Longrightarrow>
    ctx_transport md f (ctx_obj G go) (ctx_obj H (rename_object_ctx f go)) \<Longrightarrow>
    ty_lit md H (rename_object_ctx f go) [] (rename_lit f l) (rename_typ f T)"
  and transport_definition: "ty_def md G go e d D \<Longrightarrow> e = [] \<Longrightarrow>
    ctx_transport md f (ctx_obj G go) (ctx_obj H (rename_object_ctx f go)) \<Longrightarrow>
    ty_def md H (rename_object_ctx f go) [] (rename_def f d) (rename_dec f D)"
  and transport_definitions: "ty_defs md G go e ds T \<Longrightarrow> e = [] \<Longrightarrow>
    ctx_transport md f (ctx_obj G go) (ctx_obj H (rename_object_ctx f go)) \<Longrightarrow>
    ty_defs md H (rename_object_ctx f go) [] (rename_defs f ds) (rename_typ f T)"
  apply (induction arbitrary: f H and f H and f H and f H rule: ty_trm_ty_lit_ty_def_ty_defs.inducts)
  apply (simp_all)
  apply (blast intro: ty_trm_var ty_trm_apply ty_trm_read ty_trm_write ty_trm_call
       transported_vis transport_typing[OF _ refl] transport_viewpoint transport_fun_variable
       transport_field_variable transport_method_variable transport_mut_variable transport_open_variable rename_indep)+
  subgoal by (rule ty_trm_let; blast intro: transport_term_scope)
  subgoal by (rule ty_trm_lit; blast intro: transport_term_scope)
  subgoal by (blast intro: ty_trm_sub transport_subtype[OF _ refl])
  subgoal by (rule ty_lit_fun; blast intro: transport_function_scope)
  subgoal by (rule ty_lit_obj; blast intro: transport_object_scope)
  subgoal by (metis open_type_injective_cofinite tyq_empty_type tyq_refl ty_def_typ)
  subgoal by (blast intro: ty_def_fld transported_vis transport_typing[OF _ refl])
  subgoal by (rule ty_def_met; blast intro: transport_method_scope)
  subgoal by (blast intro: ty_defs_one)
  subgoal by (auto simp: defs_hasnt_def intro: ty_defs_cons)
  done

lemma cofinite_term_instance:
  assumes all: "\<forall>x. x |\<notin>| L \<longrightarrow>
    ty_trm md (ctx_push G x k S) objctx_empty [] (open_rec_trm 0 x t) T"
    and arg: "ty_var md G objctx_empty [] z S" "ctx_vis G z"
  shows "ty_trm md G objctx_empty [] (open_rec_trm 0 z t) T"
proof -
  obtain x where x: "x |\<notin>| L |\<union>| ctx_support G |\<union>| fv_typ S |\<union>| fv_trm t |\<union>| fv_typ T"
    using choose_fresh by blast
  let ?f = "id(x := z)"
  have rel: "ctx_transport md ?f (ctx_push G x k S) G"
    using x arg by (auto simp: id_def intro!: ctx_transport_substitute ctx_transport_id simp: ctx_extends_def)
  from x all have "ty_trm md (ctx_push G x k S) objctx_empty [] (open_rec_trm 0 x t) T"
    by auto
  from transport_terms[OF this refl, simplified, OF rel] x show ?thesis by (simp add: id_def)
qed

lemma cofinite_function_instance:
  assumes all: "\<forall>x. x |\<notin>| L \<longrightarrow>
    ty_trm md (ctx_push G x v_par S) objctx_empty [] (open_rec_trm 0 x t) (open_rec_typ 0 x T)"
    and arg: "ty_var md G objctx_empty [] z S" "ctx_vis G z"
  shows "ty_trm md G objctx_empty [] (open_rec_trm 0 z t) (open_rec_typ 0 z T)"
proof -
  obtain x where x: "x |\<notin>| L |\<union>| ctx_support G |\<union>| fv_typ S |\<union>| fv_trm t |\<union>| fv_typ T"
    using choose_fresh by blast
  let ?f = "id(x := z)"
  have rel: "ctx_transport md ?f (ctx_push G x v_par S) G"
    using x arg by (auto simp: id_def intro!: ctx_transport_substitute ctx_transport_id simp: ctx_extends_def)
  from x all have "ty_trm md (ctx_push G x v_par S) objctx_empty [] (open_rec_trm 0 x t) (open_rec_typ 0 x T)"
    by auto
  from transport_terms[OF this refl, simplified, OF rel] x show ?thesis by (simp add: id_def)
qed

type_synonym declarations = "var \<Rightarrow> label \<Rightarrow> dec option"

definition exact_member where
  "exact_member W x A T \<longleftrightarrow> W x (label_typ A) = Some (dec_typ A T T)"

inductive store_subtype :: "mode \<Rightarrow> ctx \<Rightarrow> declarations \<Rightarrow> typ \<Rightarrow> typ \<Rightarrow> bool"
  for md :: mode and G :: ctx and W :: declarations where
  store_top: "store_subtype md G W vT typ_top"
  | store_bot: "store_subtype md G W typ_bot vT"
  | store_refl: "store_subtype md G W vT vT"
  | store_trans: "store_subtype md G W vS vT \<Longrightarrow> store_subtype md G W vT vU \<Longrightarrow> store_subtype md G W vS vU"
  | store_and11: "store_subtype md G W (typ_and vT vU) vT"
  | store_and12: "store_subtype md G W (typ_and vT vU) vU"
  | store_and2: "store_subtype md G W vS vT \<Longrightarrow> store_subtype md G W vS vU \<Longrightarrow> store_subtype md G W vS (typ_and vT vU)"
  | store_or11: "store_subtype md G W vT (typ_or vT vU)"
  | store_or12: "store_subtype md G W vU (typ_or vT vU)"
  | store_or2: "store_subtype md G W vS vT \<Longrightarrow> store_subtype md G W vU vT \<Longrightarrow> store_subtype md G W (typ_or vS vU) vT"
  | store_fld: "store_subtype md G W vT1 vT2 \<Longrightarrow> store_subtype md G W vU1 vU2 \<Longrightarrow> store_subtype md G W (typ_rcd (dec_fld va vT2 vU1)) (typ_rcd (dec_fld va vT1 vU2))"
  | store_typ: "(\<forall>vx. store_subtype md G W (open_rec_typ 0 vx vS2) (open_rec_typ 0 vx vS1)) \<Longrightarrow> (\<forall>vx. store_subtype md G W (open_rec_typ 0 vx vT1) (open_rec_typ 0 vx vT2)) \<Longrightarrow> store_subtype md G W (typ_rcd (dec_typ vA vS1 vT1)) (typ_rcd (dec_typ vA vS2 vT2))"
  | store_sel2: "exact_member W vx vA vD \<Longrightarrow> store_subtype md G W (open_rec_typ 0 vy vD) (typ_sel (avar_f vx) vA (avar_f vy))"
  | store_sel1: "exact_member W vx vA vD \<Longrightarrow> store_subtype md G W (typ_sel (avar_f vx) vA (avar_f vy)) (open_rec_typ 0 vy vD)"
  | store_fun: "(=) (mode_has_fun' md) True \<Longrightarrow> store_subtype md G W vS2 vS1 \<Longrightarrow> (\<forall>vx. ((vx |\<notin>| vL) \<longrightarrow> subtyp md (ctx_push G vx v_par vS2) objctx_empty [] (open_rec_typ 0 vx vT1) (open_rec_typ 0 vx vT2))) \<Longrightarrow> store_subtype md G W (typ_fun vS1 vT1) (typ_fun vS2 vT2)"
  | store_met: "store_subtype md G W vTZ2 vTZ1 \<Longrightarrow> (\<forall>vx. ((vx |\<notin>| vL) \<longrightarrow> subtyp md (ctx_push G vx v_par vTZ2) objctx_empty [] (open_rec_typ 0 vx vTC2) (open_rec_typ 0 vx vTC1))) \<Longrightarrow> ((=) (mode_sef' md) mode_sef_guarantee \<longrightarrow> (typ_indep (avar_b 0) vTC2 \<longrightarrow> typ_indep (avar_b 0) vTC1)) \<Longrightarrow> (\<forall>vx. ((vx |\<notin>| vL) \<longrightarrow> (\<forall>vy. (Not ((=) vy vx) \<longrightarrow> ((vy |\<notin>| vL) \<longrightarrow> subtyp md (ctx_push (ctx_push G vx v_par vTZ2) vy v_recv (open_rec_typ 0 vx vTC2)) objctx_empty [] (open_rec_typ 0 vx (open_rec_typ 1 vy vTR1)) (open_rec_typ 0 vx (open_rec_typ 1 vy vTR2))))))) \<Longrightarrow> store_subtype md G W (typ_rcd (dec_met vm vTC1 vTZ1 vTR1)) (typ_rcd (dec_met vm vTC2 vTZ2 vTR2))"
  | store_typ_and: "store_subtype md G W (typ_and (typ_rcd (dec_typ vA vS1 vT1)) (typ_rcd (dec_typ vA vS2 vT2))) (typ_rcd (dec_typ vA (typ_or vS1 vS2) (typ_and vT1 vT2)))"
  | store_dist: "store_subtype md G W (typ_and vT1 (typ_or vT2 vT3)) (typ_or (typ_and vT1 vT2) (typ_and vT1 vT3))"
  | store_nocap_bnd: "store_subtype md G W typ_nocap (typ_bnd vT)"
  | store_nocap_typ: "store_subtype md G W typ_nocap (typ_rcd (dec_typ (typ_label_normal vA) vT1 vT2))"
  | store_nocap_fld: "store_subtype md G W typ_nocap (typ_rcd (dec_fld va vT1 vT2))"
  | store_nocap_met: "store_subtype md G W typ_nocap (typ_rcd (dec_met va vTC vTZ vTR))"
  | store_nocap_fun: "(=) (mode_has_fun' md) True \<Longrightarrow> store_subtype md G W typ_nocap (typ_fun vTZ vTR)"
  | store_nocap_mut_top_boundless: "(=) (mode_top_nm' md) mode_top_nm_subtype \<Longrightarrow> store_subtype md G W typ_top (typ_or typ_nocap (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) vT1 vT2)))"
  | store_nocap_mut_top_complement: "(=) (mode_top_nm' md) mode_top_nm_complement \<Longrightarrow> store_subtype md G W typ_top (typ_or typ_nocap (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) typ_bot typ_bot)))"
  | store_nocap_mut_bot: "(=) (mode_top_nm' md) mode_top_nm_complement \<Longrightarrow> store_subtype md G W (typ_and typ_nocap (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) typ_bot typ_bot))) typ_bot"
  | store_mut_top: "(=) (mode_mut_top' md) mode_mut_top_subtype \<Longrightarrow> store_subtype md G W typ_top (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) typ_bot typ_top))"


lemma store_subtype_original:
  assumes precise: "\<And>x A U. exact_member W x A U \<Longrightarrow>
    ty_var md G objctx_empty [] x (typ_rcd (dec_typ A U U))"
    and "store_subtype md G W S T"
  shows "subtyp md G objctx_empty [] S T"
  using assms(2)
proof (induction rule: store_subtype.induct)
  case store_sel1
  then show ?case by (meson subtyp_sel1 precise)
next
  case store_sel2
  then show ?case by (meson subtyp_sel2 precise)
next
  case store_fun
  then show ?case by (meson subtyp_fun)
next
  case store_met
  then show ?case by (meson subtyp_met)
next
  case store_trans
  then show ?case by (meson subtyp_trans)
qed (auto intro: ty_var_subtyp_ty_incap.intros precise)

type_synonym function_bodies = "var \<Rightarrow> trm option"
type_synonym method_bodies = "var \<Rightarrow> met_label \<Rightarrow> trm option"

definition provides_function where
  "provides_function md G F x S T \<longleftrightarrow>
    (\<exists>t. F x = Some t \<and>
      (\<forall>z. ty_var md G objctx_empty [] z S \<longrightarrow> ctx_vis G z \<longrightarrow>
        ty_trm md G objctx_empty [] (open_rec_trm 0 z t) (open_rec_typ 0 z T)))"

definition provides_method where
  "provides_method md G M x a C S T \<longleftrightarrow>
    (\<exists>t. M x a = Some t \<and>
      (\<forall>z. ty_var md G objctx_empty [] z S \<longrightarrow> ctx_vis G z \<longrightarrow>
        ty_var md G objctx_empty [] x (open_rec_typ 0 z C) \<longrightarrow> ctx_vis G x \<longrightarrow>
        ty_trm md G objctx_empty [] (open_rec_trm 0 z (open_rec_trm 1 x t))
          (open_rec_typ 0 z (open_rec_typ 1 x T))))"

abbreviation boundless :: "mode \<Rightarrow> bool" where
  "boundless md \<equiv> mode_top_nm' md = mode_top_nm_subtype"

inductive admits ::
  "mode \<Rightarrow> ctx \<Rightarrow> declarations \<Rightarrow> function_bodies \<Rightarrow> method_bodies \<Rightarrow>
    var \<Rightarrow> bool \<Rightarrow> typ \<Rightarrow> bool"
  for md G W F M x
where
  top: "admits md G W F M x b typ_top"
| nocap: "boundless md \<Longrightarrow> b \<Longrightarrow> admits md G W F M x b typ_nocap"
| both: "admits md G W F M x b S \<Longrightarrow> admits md G W F M x b T \<Longrightarrow>
    admits md G W F M x b (typ_and S T)"
| or1: "admits md G W F M x b S \<Longrightarrow> admits md G W F M x b (typ_or S T)"
| or2: "admits md G W F M x b T \<Longrightarrow> admits md G W F M x b (typ_or S T)"
| sel: "exact_member W u A U \<Longrightarrow> admits md G W F M x b (open_rec_typ 0 v U) \<Longrightarrow>
    admits md G W F M x b (typ_sel (avar_f u) A (avar_f v))"
| bnd: "admits md G W F M x False (open_rec_typ 0 x T) \<Longrightarrow>
    admits md G W F M x True (open_rec_typ 0 x T) \<Longrightarrow> admits md G W F M x b (typ_bnd T)"
| bnd_nocap: "boundless md \<Longrightarrow> b \<Longrightarrow> admits md G W F M x b (typ_bnd T)"
| type_decl: "exact_member W x A U \<Longrightarrow>
    (\<And>z. store_subtype md G W (open_rec_typ 0 z S) (open_rec_typ 0 z U)) \<Longrightarrow>
    (\<And>z. store_subtype md G W (open_rec_typ 0 z U) (open_rec_typ 0 z T)) \<Longrightarrow>
    admits md G W F M x b (typ_rcd (dec_typ A S T))"
| typ_nocap: "boundless md \<Longrightarrow> b \<Longrightarrow>
    admits md G W F M x b (typ_rcd (dec_typ (typ_label_normal A) S T))"
| typ_cap: "boundless md \<Longrightarrow> \<not>b \<Longrightarrow>
    admits md G W F M x b (typ_rcd (dec_typ (typ_label_refcap A) S T))"
| fld: "W x (label_fld a) = Some (dec_fld a U U) \<Longrightarrow>
    store_subtype md G W S U \<Longrightarrow> store_subtype md G W U T \<Longrightarrow>
    admits md G W F M x b (typ_rcd (dec_fld a S T))"
| fld_nocap: "boundless md \<Longrightarrow> b \<Longrightarrow> admits md G W F M x b (typ_rcd (dec_fld a S T))"
| fn_type: "provides_function md G F x S T \<Longrightarrow> admits md G W F M x b (typ_fun S T)"
| fun_nocap: "boundless md \<Longrightarrow> b \<Longrightarrow> admits md G W F M x b (typ_fun S T)"
| method_type: "provides_method md G M x a C S T \<Longrightarrow> admits md G W F M x b (typ_rcd (dec_met a C S T))"
| met_nocap: "boundless md \<Longrightarrow> b \<Longrightarrow> admits md G W F M x b (typ_rcd (dec_met a C S T))"

inductive_simps admits_simps [simp]:
  "admits md G W F M x b typ_top"
  "admits md G W F M x b typ_bot"
  "admits md G W F M x b typ_nocap"
  "admits md G W F M x b (typ_and S T)"
  "admits md G W F M x b (typ_or S T)"
  "admits md G W F M x b (typ_bnd T)"
  "admits md G W F M x b (typ_sel (avar_f u) A (avar_f v))"
  "admits md G W F M x b (typ_rcd (dec_typ (typ_label_normal A) S T))"
  "admits md G W F M x b (typ_rcd (dec_typ (typ_label_refcap A) S T))"
  "admits md G W F M x b (typ_rcd (dec_fld a S T))"
  "admits md G W F M x b (typ_fun S T)"
  "admits md G W F M x b (typ_rcd (dec_met a C S T))"

abbreviation mutability where
  "mutability \<equiv> typ_label_refcap typ_refcap_mutability"

lemma exact_member_unique:
  "exact_member W x A S \<Longrightarrow> exact_member W x A T \<Longrightarrow> S = T"
  by (simp add: exact_member_def)

lemma boundless_cases:
  "boundless md \<Longrightarrow> mode_has_mutability' md"
  "mode_top_nm' md = mode_top_nm_complement \<Longrightarrow> mode_has_mutability' md"
  "mode_mut_top' md = mode_mut_top_subtype \<Longrightarrow> mode_has_mutability' md"
  by (cases md; simp add: mode_top_nm'_def mode_has_mutability'_def mode_mut_top'_def)+

lemma store_subtype_admits:
  assumes cap: "mode_has_mutability' md \<Longrightarrow> exact_member W x mutability typ_bot"
    and funcs: "\<And>S T U V. store_subtype md G W U S \<Longrightarrow>
      (\<exists>L. \<forall>z. z |\<notin>| L \<longrightarrow>
        subtyp md (ctx_push G z v_par U) objctx_empty [] (open_rec_typ 0 z T) (open_rec_typ 0 z V)) \<Longrightarrow>
      provides_function md G F x S T \<Longrightarrow> provides_function md G F x U V"
    and methods: "\<And>C1 S1 T1 C2 S2 T2 a. store_subtype md G W S2 S1 \<Longrightarrow>
      (\<exists>L. (\<forall>z. z |\<notin>| L \<longrightarrow> subtyp md (ctx_push G z v_par S2) objctx_empty []
        (open_rec_typ 0 z C2) (open_rec_typ 0 z C1)) \<and>
      (\<forall>z. z |\<notin>| L \<longrightarrow> (\<forall>w. w \<noteq> z \<longrightarrow> w |\<notin>| L \<longrightarrow>
        subtyp md (ctx_push (ctx_push G z v_par S2) w v_recv (open_rec_typ 0 z C2)) objctx_empty []
          (open_rec_typ 0 z (open_rec_typ 1 w T1)) (open_rec_typ 0 z (open_rec_typ 1 w T2))))) \<Longrightarrow>
      provides_method md G M x a C1 S1 T1 \<Longrightarrow> provides_method md G M x a C2 S2 T2"
    and "store_subtype md G W S T"
    and "admits md G W F M x b S"
  shows "admits md G W F M x b T"
  using assms(4,5)
proof (induction rule: store_subtype.induct)
  case (store_typ S2 S1 T1 T2 A)
  have lift:
    "(\<exists>U. exact_member W x A U \<and>
       (\<forall>z. store_subtype md G W (open_rec_typ 0 z S1) (open_rec_typ 0 z U)) \<and>
       (\<forall>z. store_subtype md G W (open_rec_typ 0 z U) (open_rec_typ 0 z T1)))
      \<Longrightarrow> (\<exists>U. exact_member W x A U \<and>
       (\<forall>z. store_subtype md G W (open_rec_typ 0 z S2) (open_rec_typ 0 z U)) \<and>
       (\<forall>z. store_subtype md G W (open_rec_typ 0 z U) (open_rec_typ 0 z T2)))"
    using store_typ.hyps by (meson store_trans)
  from lift store_typ.prems show ?case by (cases A) simp_all
next
  case (store_typ_and A S1 T1 S2 T2)
  then show ?case
    by (cases A) (auto intro!: store_or2 store_and2 dest: exact_member_unique)
next
  case (store_sel1 u A U v)
  then show ?case using exact_member_unique by fastforce
next
  case (store_sel2 u A U v)
  then show ?case by auto
next
  case (store_fun S2 S1 L T1 T2)
  then show ?case by (auto intro!: funcs)
next
  case (store_met S2 S1 L C2 C1 T1 T2 a)
  then show ?case by (auto intro!: methods)
next
  case (store_nocap_mut_top_complement)
  then show ?case
    by (auto intro!: store_bot intro: cap boundless_cases simp: mode_top_nm'_def split: mode.split_asm)
next
  case (store_nocap_mut_bot)
  then show ?case by (auto simp: mode_top_nm'_def split: mode.split_asm)
next
  case (store_mut_top)
  then show ?case by (auto intro: cap boundless_cases store_refl store_bot)
qed (auto intro: store_trans)

lemma typed_variable_binding_aux:
  "ty_var md G go e x T \<Longrightarrow> \<exists>U. ctx_binds x U G"
  and "subtyp md G go e S T \<Longrightarrow> True"
  and "ty_incap md G go e S T \<Longrightarrow> True"
  by (induction rule: ty_var_subtyp_ty_incap.inducts) auto

lemmas typed_variable_binding = typed_variable_binding_aux

lemma admits_type_bounds:
  assumes "\<forall>b. admits md G W F M x b (typ_rcd (dec_typ A S T))"
  obtains U where "exact_member W x A U"
    "\<And>z. store_subtype md G W (open_rec_typ 0 z S) (open_rec_typ 0 z U)"
    "\<And>z. store_subtype md G W (open_rec_typ 0 z U) (open_rec_typ 0 z T)"
proof (cases A)
  case typ_label_normal
  with assms that show ?thesis by (metis admits_simps(8) not_False_eq_True)
next
  case typ_label_refcap
  with assms that show ?thesis by (metis admits_simps(9) not_True_eq_False)
qed

locale typed_store_context =
  fixes md :: mode and G :: ctx and W :: declarations and F :: function_bodies and M :: method_bodies
  assumes visible: "ctx_binds x T G \<Longrightarrow> ctx_vis G x"
    and cap: "ctx_binds x T G \<Longrightarrow> mode_has_mutability' md \<Longrightarrow> exact_member W x mutability typ_bot"
    and precise: "exact_member W x A U \<Longrightarrow> ty_var md G objctx_empty [] x (typ_rcd (dec_typ A U U))"
    and installed: "ctx_binds x T G \<Longrightarrow> admits md G W F M x b T"
begin

lemma visible_typed:
  "ty_var md G objctx_empty [] x T \<Longrightarrow> ctx_vis G x"
  using typed_variable_binding visible by blast

lemma original_subtype:
  "store_subtype md G W S T \<Longrightarrow> subtyp md G objctx_empty [] S T"
  by (rule store_subtype_original) (rule precise, assumption)

lemma provides_function_subtype:
  assumes dom: "store_subtype md G W U S"
    and cod: "\<exists>L. \<forall>z. z |\<notin>| L \<longrightarrow>
      subtyp md (ctx_push G z v_par U) objctx_empty [] (open_rec_typ 0 z T) (open_rec_typ 0 z V)"
    and fn: "provides_function md G F x S T"
  shows "provides_function md G F x U V"
proof -
  from fn obtain body where body: "F x = Some body"
    "\<And>z. ty_var md G objctx_empty [] z S \<Longrightarrow> ctx_vis G z \<Longrightarrow>
      ty_trm md G objctx_empty [] (open_rec_trm 0 z body) (open_rec_typ 0 z T)"
    unfolding provides_function_def by blast
  from cod obtain L where cod': "\<forall>z. z |\<notin>| L \<longrightarrow>
      subtyp md (ctx_push G z v_par U) objctx_empty [] (open_rec_typ 0 z T) (open_rec_typ 0 z V)" by blast
  have "ty_trm md G objctx_empty [] (open_rec_trm 0 z body) (open_rec_typ 0 z V)"
    if a: "ty_var md G objctx_empty [] z U" for z
    using body(2)[OF ty_var_sub[OF a original_subtype[OF dom]] visible_typed[OF a]]
      cofinite_subtype_instance[OF cod' a visible_typed[OF a]]
    by (rule ty_trm_sub)
  with body(1) show ?thesis unfolding provides_function_def by blast
qed

lemma provides_method_subtype:
  assumes dom: "store_subtype md G W S2 S1"
    and rest: "\<exists>L. (\<forall>z. z |\<notin>| L \<longrightarrow> subtyp md (ctx_push G z v_par S2) objctx_empty []
        (open_rec_typ 0 z C2) (open_rec_typ 0 z C1)) \<and>
      (\<forall>z. z |\<notin>| L \<longrightarrow> (\<forall>w. w \<noteq> z \<longrightarrow> w |\<notin>| L \<longrightarrow>
        subtyp md (ctx_push (ctx_push G z v_par S2) w v_recv (open_rec_typ 0 z C2)) objctx_empty []
          (open_rec_typ 0 z (open_rec_typ 1 w T1)) (open_rec_typ 0 z (open_rec_typ 1 w T2))))"
    and met: "provides_method md G M x a C1 S1 T1"
  shows "provides_method md G M x a C2 S2 T2"
proof -
  from met obtain body where body: "M x a = Some body"
    "\<And>z. ty_var md G objctx_empty [] z S1 \<Longrightarrow> ctx_vis G z \<Longrightarrow>
      ty_var md G objctx_empty [] x (open_rec_typ 0 z C1) \<Longrightarrow> ctx_vis G x \<Longrightarrow>
      ty_trm md G objctx_empty [] (open_rec_trm 0 z (open_rec_trm 1 x body))
        (open_rec_typ 0 z (open_rec_typ 1 x T1))"
    unfolding provides_method_def by blast
  from rest obtain L where call: "\<forall>z. z |\<notin>| L \<longrightarrow>
      subtyp md (ctx_push G z v_par S2) objctx_empty [] (open_rec_typ 0 z C2) (open_rec_typ 0 z C1)"
    and ret: "\<forall>z. z |\<notin>| L \<longrightarrow> (\<forall>w. w \<noteq> z \<longrightarrow> w |\<notin>| L \<longrightarrow>
        subtyp md (ctx_push (ctx_push G z v_par S2) w v_recv (open_rec_typ 0 z C2)) objctx_empty []
          (open_rec_typ 0 z (open_rec_typ 1 w T1)) (open_rec_typ 0 z (open_rec_typ 1 w T2)))"
    by blast
  have "ty_trm md G objctx_empty [] (open_rec_trm 0 z (open_rec_trm 1 x body)) (open_rec_typ 0 z (open_rec_typ 1 x T2))"
    if a: "ty_var md G objctx_empty [] z S2" and r: "ty_var md G objctx_empty [] x (open_rec_typ 0 z C2)" for z
    using body(2)[OF ty_var_sub[OF a original_subtype[OF dom]] visible_typed[OF a]
        ty_var_sub[OF r cofinite_subtype_instance[OF call a visible_typed[OF a]]] visible_typed[OF r]]
      cofinite_method_subtype_instance[OF ret a visible_typed[OF a] r visible_typed[OF r]]
    by (rule ty_trm_sub)
  with body(1) show ?thesis unfolding provides_method_def by blast
qed

lemma admits_subtype:
  assumes "ctx_binds x U G" "store_subtype md G W S T" "admits md G W F M x b S"
  shows "admits md G W F M x b T"
  by (rule store_subtype_admits[OF cap[OF assms(1)] provides_function_subtype provides_method_subtype assms(2,3)])

lemma canonical_types:
  "ty_var m H go e x T \<Longrightarrow> m = md \<Longrightarrow> H = G \<Longrightarrow> e = [] \<Longrightarrow> \<forall>b. admits md G W F M x b T"
  and canonical_subtypes:
  "subtyp m H go e S T \<Longrightarrow> m = md \<Longrightarrow> H = G \<Longrightarrow> e = [] \<Longrightarrow> store_subtype md G W S T"
  and "ty_incap m H go e S T \<Longrightarrow> True"
  apply (induction rule: ty_var_subtyp_ty_incap.inducts)
  apply (auto intro: installed store_subtype.intros simp: tyq_empty_type)
  subgoal by (metis bool.exhaust)
  subgoal by (blast dest: typed_variable_binding intro: admits_subtype)
  subgoal by (blast dest: typed_variable_binding intro: cap store_bot store_refl)
  subgoal by (meson admits_type_bounds store_sel2 store_trans)
  subgoal by (meson admits_type_bounds store_sel1 store_trans)
  done

end

datatype allocation_type = allocated_function "typ" "typ" | allocated_object "typ"

type_synonym allocation_types = "allocation_type env"

fun allocated_type where
  "allocated_type md (allocated_function S T) = typ_fun S T"
| "allocated_type md (allocated_object T) = objlit_type md T"

fun allocation_context where
  "allocation_context md [] = ctx_empty"
| "allocation_context md ((x,A)#xs) = ctx_push (allocation_context md xs) x v_loc (allocated_type md A)"

lemma allocation_context_binds [simp]:
  "ctx_binds x T (allocation_context md A) \<longleftrightarrow>
    (\<exists>U. map_of A x = Some U \<and> T = allocated_type md U)"
  by (induction A) (auto split: prod.splits)

lemma allocation_context_vis [simp]:
  "ctx_vis (allocation_context md A) x \<longleftrightarrow> map_of A x \<noteq> None"
  by (induction A) (auto split: prod.splits)

fun dec_label where
  "dec_label (dec_typ A S T) = label_typ A"
| "dec_label (dec_fld l S T) = label_fld l"
| "dec_label (dec_met l C S T) = label_met l"

fun lookup_dec where
  "lookup_dec (typ_and T U) a = (case lookup_dec U a of None \<Rightarrow> lookup_dec T a | Some D \<Rightarrow> Some D)"
| "lookup_dec (typ_rcd D) a = (if dec_label D = a then Some D else None)"
| "lookup_dec _ _ = None"

inductive precise_dec where
  "precise_dec (dec_typ (typ_label_normal A) T T)"
| "precise_dec (dec_fld a T T)"
| "precise_dec (dec_met a C S T)"

inductive precise_object where
  single: "precise_dec D \<Longrightarrow> precise_object (typ_rcd D)"
| extend: "precise_object T \<Longrightarrow> precise_dec D \<Longrightarrow> lookup_dec T (dec_label D) = None \<Longrightarrow>
    precise_object (typ_and T (typ_rcd D))"

lemma lookup_dec_label:
  "lookup_dec T a = Some D \<Longrightarrow> dec_label D = a"
  by (induction T a rule: lookup_dec.induct) (auto split: option.splits if_splits)

lemma precise_lookup:
  "precise_object T \<Longrightarrow> lookup_dec T a = Some D \<Longrightarrow> precise_dec D"
  by (induction rule: precise_object.induct) (auto split: if_splits)

lemma cap_not_declared:
  "precise_object T \<Longrightarrow> lookup_dec T (label_typ (typ_label_refcap R)) = None"
  by (metis dec_label.simps lookup_dec_label option.exhaust precise_dec.cases precise_lookup typ_label.distinct)

lemma declared_type:
  "lookup_dec T a = Some D \<Longrightarrow> subtyp md G objctx_empty [] T (typ_rcd D)"
  by (induction T a rule: lookup_dec.induct)
     (auto intro: subtyp_refl subtyp_and12 subtyp_trans[OF subtyp_and11] subtyp_trans[OF subtyp_and12] split: option.splits if_splits)

definition allocation_declarations where
  "allocation_declarations md A x l =
    (case map_of A x of Some (allocated_object T) \<Rightarrow>
      (if mode_has_mutability' md \<and> l = label_typ mutability
       then Some (dec_typ mutability typ_bot typ_bot)
       else lookup_dec (open_rec_typ 0 x T) l)
     | _ \<Rightarrow> None)"

lemma mutability_modes:
  "mode_has_mutability' md \<longleftrightarrow> mode_objlit_refcaps' md = mode_objlit_refcaps_mutable"
  "mode_has_mutability' md \<Longrightarrow> \<not> mode_has_fun' md"
  by (cases md; simp add: mode_has_mutability'_def mode_objlit_refcaps'_def mode_has_fun'_def)+

lemma objliteral_type_elim:
  assumes "ty_var md G objctx_empty [] x (objlit_type md T)"
    and "typ_indep (avar_b 0) T"
  shows "ty_var md G objctx_empty [] x (open_rec_typ 0 x T)"
  using assms
  by (cases "mode_objlit_refcaps' md")
     (auto intro: ty_rec_elim ty_var_sub[OF _ subtyp_and11])

lemma objliteral_mutable:
  "ty_var md G objctx_empty [] x (objlit_type md T) \<Longrightarrow> mode_has_mutability' md \<Longrightarrow>
    ty_var md G objctx_empty [] x (typ_rcd (dec_typ mutability typ_bot typ_bot))"
  by (auto simp: mutability_modes intro: ty_var_sub[OF _ subtyp_and12])

lemma lookup_binding:
  "map_of A x = Some (allocated_object T) \<Longrightarrow> typ_indep (avar_b 0) T \<Longrightarrow>
    lookup_dec (open_rec_typ 0 x T) l = Some D \<Longrightarrow>
    ty_var md (allocation_context md A) objctx_empty [] x (typ_rcd D)"
  by (blast intro: ty_var_sub declared_type objliteral_type_elim ty_var_var allocation_context_binds[THEN iffD2])

definition project_var where
  "project_var e x = (case map_of e x of None \<Rightarrow> 0 | Some y \<Rightarrow> y)"

definition project_term where
  "project_term e t = rename_trm (project_var e) t"

lemma projected_var_bound:
  "project_var e x = y \<Longrightarrow> y \<noteq> 0 \<Longrightarrow> binds x y e"
  by (auto simp: project_var_def binds_def split: option.splits)

lemma project_term_open [simp]:
  "project_term e (open_rec_trm k x t) = open_rec_trm k (project_var e x) (project_term e t)"
  by (simp add: project_term_def)

definition heap_functions where
  "heap_functions h e x = (case map_of h x of Some (item_fun t) \<Rightarrow> Some (project_term e t) | _ \<Rightarrow> None)"

definition heap_methods where
  "heap_methods h e x a =
    (case map_of h x of Some (item_obj ds) \<Rightarrow>
        (case get_def (label_met a) ds of Some (def_met m t) \<Rightarrow> Some (project_term e t) | _ \<Rightarrow> None)
      | _ \<Rightarrow> None)"

definition context_weakening where
  "context_weakening G H \<longleftrightarrow> ctx_extends G H \<and> (\<forall>x. ctx_vis G x \<longrightarrow> ctx_vis H x)"

fun live_definition where
  "live_definition md G h e x ds (dec_typ A S T) = True"
| "live_definition md G h e x ds (dec_fld a S T) =
    (\<exists>z. defs_has ds (def_fld a (avar_f z)) \<and> ty_var md G objctx_empty [] z S)"
| "live_definition md G h e x ds (dec_met a C S T) =
    (\<forall>H. context_weakening G H \<longrightarrow> provides_method md H (heap_methods h e) x a C S T)"

definition heap_realizes where
  "heap_realizes md A h e \<longleftrightarrow>
    (\<forall>x. (map_of A x = None) = (map_of h x = None)) \<and>
    (\<forall>x S T. map_of A x = Some (allocated_function S T) \<longrightarrow>
      mode_has_fun' md \<and> (\<forall>H. context_weakening (allocation_context md A) H \<longrightarrow>
        provides_function md H (heap_functions h e) x S T)) \<and>
    (\<forall>x T. map_of A x = Some (allocated_object T) \<longrightarrow>
      typ_indep (avar_b 0) T \<and> precise_object (open_rec_typ 0 x T) \<and>
      (\<exists>ds. binds x (item_obj ds) h \<and> (\<forall>l D. lookup_dec (open_rec_typ 0 x T) l = Some D \<longrightarrow>
        live_definition md (allocation_context md A) h e x ds D)))"

lemma context_weakening_refl [simp]:
  "context_weakening G G"
  by (auto simp: context_weakening_def ctx_extends_def)

lemma context_weakening_trans:
  "context_weakening G H \<Longrightarrow> context_weakening H K \<Longrightarrow> context_weakening G K"
  by (auto simp: context_weakening_def ctx_extends_def)

lemma context_weakening_fresh:
  "x |\<notin>| ctx_support G \<Longrightarrow> context_weakening G (ctx_push G x k T)"
  by (auto simp: context_weakening_def intro: ctx_extends_fresh)

lemma provide_shape:
  assumes "precise_object T"
    and "\<And>l D. lookup_dec T l = Some D \<Longrightarrow> admits md G W F M x b (typ_rcd D)"
  shows "admits md G W F M x b T"
  using assms
  by (induction rule: precise_object.induct) (auto dest: lookup_dec_label)

lemma heap_installation:
  assumes real: "heap_realizes md A h e"
    and bind: "ctx_binds x T (allocation_context md A)"
  shows "admits md (allocation_context md A) (allocation_declarations md A)
    (heap_functions h e) (heap_methods h e) x b T"
proof -
  let ?G = "allocation_context md A"
  let ?W = "allocation_declarations md A"
  let ?F = "heap_functions h e"
  let ?M = "heap_methods h e"
  from bind obtain allocation where binding: "map_of A x = Some allocation" "T = allocated_type md allocation"
    by auto
  show ?thesis
  proof (cases allocation)
    case (allocated_function S U)
    with binding real show ?thesis
      by (auto simp: heap_realizes_def)
  next
    case (allocated_object U)
    with binding real obtain ds where shape: "precise_object (open_rec_typ 0 x U)"
      and values: "\<And>l D. lookup_dec (open_rec_typ 0 x U) l = Some D \<Longrightarrow> live_definition md ?G h e x ds D"
      by (auto simp: heap_realizes_def)
    have "admits md ?G ?W ?F ?M x b' (open_rec_typ 0 x U)" for b'
    proof (rule provide_shape[OF shape])
      fix l D
      assume lookup: "lookup_dec (open_rec_typ 0 x U) l = Some D"
      have dec: "precise_dec D" by (rule precise_lookup[OF shape lookup])
      from lookup cap_not_declared[OF shape] have not_cap: "l \<noteq> label_typ mutability" by auto
      with allocated_object binding lookup have W: "?W x l = Some D"
        by (simp add: allocation_declarations_def)
      from dec show "admits md ?G ?W ?F ?M x b' (typ_rcd D)"
      proof (cases rule: precise_dec.cases)
        case (1 a V)
        with lookup_dec_label[OF lookup] W show ?thesis
          by (auto simp: exact_member_def intro: store_refl)
      next
        case (2 a V)
        with lookup_dec_label[OF lookup] W show ?thesis
          by (auto intro: store_refl)
      next
        case (3 a C S V)
        with values[OF lookup] show ?thesis by auto
      qed
    qed
    then have bnd: "admits md ?G ?W ?F ?M x b (typ_bnd U)" by auto
    with binding allocated_object show ?thesis
      by (cases "mode_objlit_refcaps' md")
         (auto simp: exact_member_def allocation_declarations_def mutability_modes intro: store_refl)
  qed
qed

lemma heap_context:
  assumes ready: "heap_realizes md A h e"
  shows "typed_store_context md (allocation_context md A)
    (allocation_declarations md A) (heap_functions h e) (heap_methods h e)"
proof
  fix x T
  assume "ctx_binds x T (allocation_context md A)"
  then show "ctx_vis (allocation_context md A) x" by auto
next
  fix x T
  assume "ctx_binds x T (allocation_context md A)" "mode_has_mutability' md"
  with ready show "exact_member (allocation_declarations md A) x mutability typ_bot"
    by (auto simp: allocation_declarations_def heap_realizes_def exact_member_def
      dest: mutability_modes(2) split: allocation_type.splits)
next
  fix x l U
  assume exact: "exact_member (allocation_declarations md A) x l U"
  then obtain T where bind: "map_of A x = Some (allocated_object T)"
    by (auto simp: allocation_declarations_def exact_member_def split: option.splits allocation_type.splits)
  with ready have indep: "typ_indep (avar_b 0) T" by (simp add: heap_realizes_def)
  show "ty_var md (allocation_context md A) objctx_empty [] x (typ_rcd (dec_typ l U U))"
  proof (cases "mode_has_mutability' md \<and> l = mutability")
    case True
    with exact bind show ?thesis
      by (auto simp: exact_member_def allocation_declarations_def intro!: objliteral_mutable ty_var_var)
  next
    case False
    with exact bind have "lookup_dec (open_rec_typ 0 x T) (label_typ l) = Some (dec_typ l U U)"
      by (auto simp: exact_member_def allocation_declarations_def)
    from lookup_binding[OF bind indep this] show ?thesis .
  qed
next
  fix x T b
  assume "ctx_binds x T (allocation_context md A)"
  then show "admits md (allocation_context md A) (allocation_declarations md A) (heap_functions h e) (heap_methods h e) x b T"
    by (rule heap_installation[OF ready])
qed

lemma heap_field:
  assumes "heap_realizes md A h e"
    and typed_field: "ty_var md (allocation_context md A) objctx_empty [] x (typ_rcd (dec_fld a S T))"
  obtains ds z U where "binds x (item_obj ds) h" "defs_has ds (def_fld a (avar_f z))"
    "ty_var md (allocation_context md A) objctx_empty [] z U"
    "subtyp md (allocation_context md A) objctx_empty [] S U"
    "subtyp md (allocation_context md A) objctx_empty [] U T"
    "\<exists>R. map_of A x = Some (allocated_object R) \<and> lookup_dec (open_rec_typ 0 x R) (label_fld a) = Some (dec_fld a U U)"
proof -
  let ?G = "allocation_context md A"
  let ?W = "allocation_declarations md A"
  have ctxt: "typed_store_context md ?G ?W (heap_functions h e) (heap_methods h e)"
    by (rule heap_context[OF assms(1)])
  from typed_store_context.canonical_types[OF ctxt typed_field refl refl refl]
  obtain U where W: "?W x (label_fld a) = Some (dec_fld a U U)"
    and sub: "store_subtype md ?G ?W S U" "store_subtype md ?G ?W U T"
    by (metis admits_simps(10) not_False_eq_True)
  from W obtain R where R: "map_of A x = Some (allocated_object R)"
    "lookup_dec (open_rec_typ 0 x R) (label_fld a) = Some (dec_fld a U U)"
    by (auto simp: allocation_declarations_def split: option.splits allocation_type.splits)
  from R assms(1) obtain ds z where "binds x (item_obj ds) h" "defs_has ds (def_fld a (avar_f z))"
    "ty_var md ?G objctx_empty [] z U"
    unfolding heap_realizes_def by fastforce
  with sub R show thesis by (intro that[of ds z U]) (auto intro: typed_store_context.original_subtype[OF ctxt])
qed

lemma heap_function:
  assumes "heap_realizes md A h e"
    and "ty_var md (allocation_context md A) objctx_empty [] x (typ_fun S T)"
    and "ty_var md (allocation_context md A) objctx_empty [] z S"
  obtains t where "binds x (item_fun t) h"
    "ty_trm md (allocation_context md A) objctx_empty [] (open_rec_trm 0 z (project_term e t)) (open_rec_typ 0 z T)"
proof -
  from typed_store_context.canonical_types[OF heap_context[OF assms(1)] assms(2) refl refl refl]
  have "provides_function md (allocation_context md A) (heap_functions h e) x S T"
    by (metis admits_simps(11) not_False_eq_True)
  with assms(3) typed_store_context.visible_typed[OF heap_context[OF assms(1)] assms(3)] show thesis
    by (auto simp: provides_function_def heap_functions_def binds_def split: option.splits item.splits intro: that)
qed

lemma get_def_label:
  "get_def a ds = Some d \<Longrightarrow> def_label d = a"
  by (induction ds rule: defs_induct_simple) (auto split: if_splits)

lemma heap_method:
  assumes "heap_realizes md A h e"
    and "ty_var md (allocation_context md A) objctx_empty [] x (typ_rcd (dec_met a C S T))"
    and "ty_var md (allocation_context md A) objctx_empty [] z S"
    and "ty_var md (allocation_context md A) objctx_empty [] x (open_rec_typ 0 z C)"
  obtains ds t where "binds x (item_obj ds) h" "defs_has ds (def_met a t)"
    "ty_trm md (allocation_context md A) objctx_empty []
      (open_rec_trm 0 z (open_rec_trm 1 x (project_term e t))) (open_rec_typ 0 z (open_rec_typ 1 x T))"
proof -
  from typed_store_context.canonical_types[OF heap_context[OF assms(1)] assms(2) refl refl refl]
  have "provides_method md (allocation_context md A) (heap_methods h e) x a C S T"
    by (metis admits_simps(12) not_False_eq_True)
  with assms(3,4) typed_store_context.visible_typed[OF heap_context[OF assms(1)] assms(3)]
    typed_store_context.visible_typed[OF heap_context[OF assms(1)] assms(4)] show thesis
    by (auto simp: provides_method_def heap_methods_def binds_def defs_has_def
        split: option.splits item.splits decl.splits dest: get_def_label intro: that)
qed

lemma map_of_domain:
  "map_of e x \<noteq> None \<longleftrightarrow> x |\<in>| dom_env e"
  by (simp add: dom_env_def dom_map_of_conv_image_fst image_set)

lemma fresh_two:
  "\<exists>y w. y \<noteq> w \<and> fresh_in_config [y,w] c \<and> y |\<notin>| L \<and> w |\<notin>| L"
proof -
  obtain y where y: "y |\<notin>| fv_config c |\<union>| L" using choose_fresh by blast
  obtain w where "w |\<notin>| fv_config c |\<union>| L |\<union>| {|y|}" using choose_fresh by blast
  with y show ?thesis by (auto simp: fresh_in_config_def)
qed

lemma project_cons [simp]:
  "project_var ((w,y)#e) = (project_var e)(w := y)"
  by (rule ext) (simp add: project_var_def)

lemma project_term_fresh [simp]:
  "w |\<notin>| fv_trm t \<Longrightarrow> project_term ((w,y)#e) t = project_term e t"
  by (simp add: project_term_def rename_update_term)

lemma project_defs_fresh:
  "w |\<notin>| fv_defs ds \<Longrightarrow>
    rename_defs (project_var ((w,y)#e)) ds = rename_defs (project_var e) ds"
  by (simp add: rename_update_term)

lemma deref_not_bound:
  "map_of e x = None \<Longrightarrow> deref_avar e (avar_f x) = avar_f x"
  by (induction e) (auto split: prod.splits if_splits)

lemma deref_bound:
  assumes "binds x y e"
    and "\<And>w z. (w,z) \<in> set e \<Longrightarrow> map_of e z = None"
  shows "deref_avar e (avar_f x) = avar_f y"
  using assms
proof (induction e)
  case Nil then show ?case by (simp add: binds_def)
next
  case (Cons p e)
  obtain u v where p: "p = (u,v)" by (cases p) blast
  show ?case
  proof (cases "x = u")
    case True
    with p Cons.prems have "v = y" "map_of e v = None"
      by (auto simp: binds_def split: if_splits)
    with True p show ?thesis by (simp add: deref_not_bound)
  next
    case False
    from p False Cons.prems have "binds x y e" by (simp add: binds_def)
    have "deref_avar e (avar_f x) = avar_f y"
      using Cons.prems(2) p by (intro Cons.IH[OF \<open>binds x y e\<close>]) (force split: if_splits)
    with False p show ?thesis by simp
  qed
qed

definition good_renaming where
  "good_renaming h e \<longleftrightarrow>
    (\<forall>w y. binds w y e \<longrightarrow> y \<noteq> 0 \<and> map_of h y \<noteq> None) \<and>
    fset (dom_env e) \<inter> fset (dom_env h) = {} \<and> distinct (map fst e)"

lemma renaming_deref:
  assumes good: "good_renaming h e" and b: "binds x y e"
  shows "deref_avar e (avar_f x) = avar_f y"
proof (rule deref_bound[OF b])
  fix w z
  assume "(w,z) \<in> set e"
  with good have "binds w z e" by (auto simp: good_renaming_def binds_def intro: map_of_SomeI)
  with good have "map_of h z \<noteq> None" by (auto simp: good_renaming_def)
  with good show "map_of e z = None"
    by (auto simp: good_renaming_def map_of_domain)
qed

lemma lookup_heap_support:
  "map_of h x = Some i \<Longrightarrow> fv_item i |\<subseteq>| fv_values fv_item h"
  by (induction h) (auto split: prod.splits if_splits)

lemma lookup_def_support:
  "get_def l ds = Some d \<Longrightarrow> fv_def d |\<subseteq>| fv_defs ds"
  by (induction ds rule: defs_induct_simple) (auto split: if_splits)

lemma functions_fresh_renaming:
  "w |\<notin>| fv_values fv_item h \<Longrightarrow> heap_functions h ((w,y)#e) = heap_functions h e"
  by (rule ext) (auto simp: heap_functions_def dest: lookup_heap_support[THEN fsubsetD] split: option.splits item.splits)

lemma methods_fresh_renaming:
  assumes fresh: "w |\<notin>| fv_values fv_item h"
  shows "heap_methods h ((w,y)#e) = heap_methods h e"
proof (intro ext)
  fix x a
  show "heap_methods h ((w,y)#e) x a = heap_methods h e x a"
  proof (cases "map_of h x")
    case (Some i)
    then show ?thesis
    proof (cases i)
      case (item_obj ds)
      with Some fresh have "w |\<notin>| fv_defs ds"
        by (auto dest: lookup_heap_support[THEN fsubsetD])
      with Some item_obj show ?thesis
        by (auto simp: heap_methods_def dest: lookup_def_support[THEN fsubsetD] split: option.splits decl.splits)
    qed (simp add: heap_methods_def Some)
  qed (simp add: heap_methods_def)
qed

lemma heap_realizes_relabel:
  assumes "heap_realizes md A h e"
    and "heap_functions h e' = heap_functions h e"
    and "heap_methods h e' = heap_methods h e"
  shows "heap_realizes md A h e'"
  using assms unfolding heap_realizes_def
  by (auto, case_tac D; simp)

lemma heap_realizes_alias:
  "heap_realizes md A h e \<Longrightarrow> w |\<notin>| fv_values fv_item h \<Longrightarrow>
    heap_realizes md A h ((w,y)#e)"
  by (blast intro: heap_realizes_relabel functions_fresh_renaming methods_fresh_renaming)

lemma good_renaming_alias:
  assumes "good_renaming h e" "w |\<notin>| dom_env e" "w |\<notin>| dom_env h"
    "map_of h y \<noteq> None" "y \<noteq> 0"
  shows "good_renaming h ((w,y)#e)"
  using assms by (auto simp: good_renaming_def dom_env_def binds_def split: if_splits)

lemma field_replace:
  "get_def (label_fld a) ds = Some (def_fld a (avar_f z)) \<Longrightarrow>
    \<exists>ds'. defs_update ds a u ds' \<and> get_def (label_fld a) ds' = Some (def_fld a (avar_f u)) \<and>
      (\<forall>l. l \<noteq> label_fld a \<longrightarrow> get_def l ds' = get_def l ds)"
  by (induction ds rule: defs_induct_simple) (auto split: if_splits intro: defs_update.intros)

definition replace_item where
  "replace_item h x i = map (\<lambda>(y,j). (y, if y = x then i else j)) h"

lemma replace_item_dom [simp]:
  "map fst (replace_item h x i) = map fst h"
  by (induction h) (auto simp: replace_item_def split: prod.splits)

lemma replace_item_lookup [simp]:
  "map_of (replace_item h x i) y = (if y = x \<and> map_of h y \<noteq> None then Some i else map_of h y)"
  by (induction h) (auto simp: replace_item_def split: prod.splits)

lemma heap_methods_replace:
  "map_of h x = Some (item_obj ds) \<Longrightarrow>
    (\<And>l. l \<noteq> label_fld a \<Longrightarrow> get_def l ds' = get_def l ds) \<Longrightarrow>
    heap_methods (replace_item h x (item_obj ds')) e = heap_methods h e"
  by (intro ext) (simp add: heap_methods_def)

lemma heap_functions_replace:
  "map_of h x = Some (item_obj ds) \<Longrightarrow>
    heap_functions (replace_item h x (item_obj ds')) e = heap_functions h e"
  by (intro ext) (simp add: heap_functions_def)

lemma write_keeps_heap:
  assumes old: "heap_realizes md A h e" "map_of h x = Some (item_obj ds)"
    and ty: "map_of A x = Some (allocated_object T)"
      "lookup_dec (open_rec_typ 0 x T) (label_fld a) = Some (dec_fld a S S)"
      "ty_var md (allocation_context md A) objctx_empty [] u S"
    and new: "get_def (label_fld a) ds' = Some (def_fld a (avar_f u))"
      "\<And>l. l \<noteq> label_fld a \<Longrightarrow> get_def l ds' = get_def l ds"
  shows "heap_realizes md A (replace_item h x (item_obj ds')) e"
proof -
  have functions: "heap_functions (replace_item h x (item_obj ds')) e = heap_functions h e"
    by (rule heap_functions_replace[OF old(2)])
  have methods: "heap_methods (replace_item h x (item_obj ds')) e = heap_methods h e"
    by (rule heap_methods_replace[OF old(2) new(2)])
  from old ty new show ?thesis
    unfolding heap_realizes_def
    apply (simp add: functions)
    apply (intro conjI allI impI; (assumption | clarsimp simp: binds_def))
    subgoal for y R
      apply (cases "x = y")
       apply (rule exI[of _ ds'])
       apply (simp add: methods binds_def)
       apply (intro allI impI)
       apply (case_tac D; simp add: defs_has_def methods)
      apply blast
      done
    done
qed

inductive stack_accepts :: "mode \<Rightarrow> ctx \<Rightarrow> renv \<Rightarrow> stack \<Rightarrow> typ \<Rightarrow> bool"
  for md G e
where
  empty: "stack_accepts md G e stack_nil T"
| frame: "(\<forall>x. x |\<notin>| L \<longrightarrow>
      ty_trm md (ctx_push G x v_let S) objctx_empty [] (open_rec_trm 0 x (project_term e b)) T) \<Longrightarrow>
    stack_accepts md G e fs T \<Longrightarrow> stack_accepts md G e (stack_cons (frame_let b) fs) S"

lemma weaken_stack:
  "stack_accepts md G e fs T \<Longrightarrow> context_weakening G H \<Longrightarrow>
    w |\<notin>| stack_fv fs \<Longrightarrow> stack_accepts md H ((w,y)#e) fs T"
  apply (induction rule: stack_accepts.induct)
  subgoal by (rule stack_accepts.empty)
  subgoal for L S b T fs
    by (auto intro: stack_accepts.frame transport_term_scope ctx_transport_id
      simp: context_weakening_def project_term_def rename_update_term id_def)
  done

definition good_state where
  "good_state md c \<longleftrightarrow> (case c of config_mk t fs h e lv \<Rightarrow>
    (\<exists>A T. heap_realizes md A h e \<and> distinct (map fst h) \<and> map_of A 0 = None \<and>
       good_renaming h e \<and> ty_trm md (allocation_context md A) objctx_empty [] (project_term e t) T \<and>
       stack_accepts md (allocation_context md A) e fs T))"

lemma original_run:
  assumes "P c"
    and step: "\<And>d. P d \<Longrightarrow> answer d \<or> (\<exists>d'. red d d' \<and> P d')"
  shows "(\<exists>n ca. answer ca \<and> red_closure c n ca) \<or> (\<forall>n. \<exists>cn. red_closure c n cn)"
proof (cases "\<exists>n ca. answer ca \<and> red_closure c n ca")
  case True
  then show ?thesis ..
next
  case False
  have "\<exists>d. red_closure c n d \<and> P d" for n
  proof (induction n)
    case 0
    with assms(1) show ?case using red_closure.intros(1) by blast
  next
    case (Suc n)
    then obtain d where "red_closure c n d" and "P d" by blast
    with False step[OF \<open>P d\<close>] show ?case by (blast intro: red_closure.intros(2))
  qed
  then show ?thesis by blast
qed

fun head_typed :: "mode \<Rightarrow> ctx \<Rightarrow> trm \<Rightarrow> typ \<Rightarrow> bool" where
  "head_typed md G (trm_var (avar_f x)) T = ty_var md G objctx_empty [] x T"
| "head_typed md G (trm_apply (avar_f x) (avar_f z)) U =
    (\<exists>S T. ty_var md G objctx_empty [] x (typ_fun S T) \<and> ty_var md G objctx_empty [] z S \<and>
      U = open_rec_typ 0 z T)"
| "head_typed md G (trm_read (avar_f x) a) U =
    (\<exists>S T. ty_var md G objctx_empty [] x (typ_rcd (dec_fld a S T)) \<and> viewpoint_adapt md x G objctx_empty [] T U)"
| "head_typed md G (trm_write (avar_f x) a (avar_f z)) T =
    (\<exists>S. ty_var md G objctx_empty [] x (typ_rcd (dec_fld a S T)) \<and> ty_var md G objctx_empty [] z S)"
| "head_typed md G (trm_call (avar_f x) a (avar_f z)) U =
    (\<exists>C S T. ty_var md G objctx_empty [] x (typ_rcd (dec_met a C S T)) \<and> ty_var md G objctx_empty [] z S \<and>
      ty_var md G objctx_empty [] x (open_rec_typ 0 z C) \<and> U = open_rec_typ 0 z (open_rec_typ 1 x T))"
| "head_typed md G (trm_let t b) U =
    (\<exists>L T. ty_trm md G objctx_empty [] t T \<and>
      (\<forall>x. x |\<notin>| L \<longrightarrow> ty_trm md (ctx_push G x v_let T) objctx_empty [] (open_rec_trm 0 x b) U))"
| "head_typed md G (trm_lit l b) U =
    (\<exists>L T. ty_lit md G objctx_empty [] l T \<and>
      (\<forall>x. x |\<notin>| L \<longrightarrow> ty_trm md (ctx_push G x v_let T) objctx_empty [] (open_rec_trm 0 x b) U))"
| "head_typed md G t T = False"

lemma typed_head:
  "ty_trm md G go e t T \<Longrightarrow> e = [] \<Longrightarrow>
    \<exists>U. head_typed md G t U \<and> subtyp md G objctx_empty [] U T"
  and "ty_lit md G go e l T \<Longrightarrow> True"
  and "ty_def md G go e d D \<Longrightarrow> True"
  and "ty_defs md G go e ds T \<Longrightarrow> True"
  by (induction rule: ty_trm_ty_lit_ty_def_ty_defs.inducts)
     (auto intro: subtyp_refl subtyp_trans)

lemma projected_typed_variable:
  "ty_var md (allocation_context md A) objctx_empty [] (project_var e x) T \<Longrightarrow>
    map_of A 0 = None \<Longrightarrow> binds x (project_var e x) e"
  by (metis allocation_context_binds projected_var_bound typed_variable_binding)

lemma contextual_subtype:
  "context_weakening G H \<Longrightarrow> subtyp md G objctx_empty [] S T \<Longrightarrow> subtyp md H objctx_empty [] S T"
  by (auto simp: context_weakening_def intro: weaken_subtype)

lemma cofinite_subsumption:
  assumes "subtyp md G objctx_empty [] T U"
    and "\<forall>x. x |\<notin>| L \<longrightarrow> ty_trm md (ctx_push G x k S) objctx_empty [] (open_rec_trm 0 x t) T"
  shows "\<forall>x. x |\<notin>| L |\<union>| ctx_support G \<longrightarrow>
    ty_trm md (ctx_push G x k S) objctx_empty [] (open_rec_trm 0 x t) U"
  using assms by (blast intro: ty_trm_sub weaken_subtype ctx_extends_fresh)

lemma viewpoint_value:
  assumes "viewpoint_adapt md x (allocation_context md A) objctx_empty [] T U"
    and "heap_realizes md A h e"
    and "ty_var md (allocation_context md A) objctx_empty [] z T"
  shows "ty_var md (allocation_context md A) objctx_empty [] z U"
proof (cases "mode_viewpoint_adaptation' md")
  case mode_viewpoint_adaptation_same
  with assms show ?thesis by (simp add: viewpoint_adapt_def)
next
  case mode_viewpoint_adapt_mutability
  with assms(1) obtain raw B where B: "ty_incap md (allocation_context md A) objctx_empty [] T raw"
    and U: "U = typ_and raw (typ_rcd (dec_typ mutability typ_bot B))"
    by (auto simp: viewpoint_adapt_def elim: viewpoint_adapt_cap.cases)
  have mut: "mode_has_mutability' md"
    using mode_viewpoint_adapt_mutability
    by (cases md) (simp_all add: mode_viewpoint_adaptation'_def mode_has_mutability'_def)
  from heap_context[OF assms(2)] obtain D where "ctx_binds z D (allocation_context md A)"
    using typed_variable_binding assms(3) by blast
  have "ty_var md (allocation_context md A) objctx_empty [] z (typ_rcd (dec_typ mutability typ_bot typ_bot))"
    using typed_store_context.precise[OF heap_context[OF assms(2)]]
      typed_store_context.cap[OF heap_context[OF assms(2)] \<open>ctx_binds z D (allocation_context md A)\<close> mut]
    by blast
  with assms(3) U B show ?thesis
    by (blast intro: ty_var_and ty_var_sub resize_incap subtyp_typ subtyp_bot)
qed

lemma definition_precise:
  "ty_def md G go [] d D \<Longrightarrow> precise_dec D \<and> dec_label D = def_label d"
  by (auto elim!: ty_def.cases intro: precise_dec.intros dest: open_type_injective_cofinite tyq_empty_type)

lemma declarations_precise_aux:
  "ty_trm md G go e t T \<Longrightarrow> True"
  and "ty_lit md G go e l T \<Longrightarrow> True"
  and "ty_def md G go e d D \<Longrightarrow> True"
  and declarations_precise: "ty_defs md G go e ds T \<Longrightarrow> e = [] \<Longrightarrow>
    precise_object T \<and>
    (\<forall>l. (lookup_dec T l = None) = (get_def l ds = None)) \<and>
    (\<forall>l D. lookup_dec T l = Some D \<longrightarrow> (\<exists>d. get_def l ds = Some d \<and> ty_def md G go [] d D))"
  by (induction rule: ty_trm_ty_lit_ty_def_ty_defs.inducts)
     (auto intro!: precise_object.intros dest: definition_precise simp: defs_hasnt_def split: if_splits)

lemma deref_def_label [simp]:
  "def_label (deref_def e d) = def_label d"
  by (cases d) simp_all

lemma deref_lookup:
  "get_def l (deref_defs e ds) = map_option (deref_def e) (get_def l ds)"
  by (induction ds rule: defs_induct_simple) (simp_all split: if_splits)

lemma weak_transport:
  "context_weakening G H \<Longrightarrow> ctx_transport md id G H"
  by (auto simp: context_weakening_def intro: ctx_transport_id)

lemma weak_hide_transport:
  "context_weakening G H \<Longrightarrow> ctx_transport md id (method_base md G) H"
  by (auto simp: context_weakening_def ctx_extends_def intro: ctx_transport_id)

lemma install_self_transport:
  assumes "context_weakening (ctx_push G y v_loc (objlit_type md R)) H"
    and indep: "typ_indep (avar_b 0) R"
    and fresh: "y |\<notin>| ctx_support G"
  shows "ctx_transport md id (ctx_push G y v_self (open_rec_typ 0 y R)) H"
proof -
  have weak: "ctx_extends (ctx_push G y v_loc (objlit_type md R)) H"
    using assms by (simp add: context_weakening_def)
  have ty: "ty_var md H objctx_empty [] y (open_rec_typ 0 y R)"
    using weak indep
    by (auto simp: ctx_extends_def intro!: objliteral_type_elim ty_var_var)
  show ?thesis
    using assms(1) ty
    by (auto simp: ctx_transport_def context_weakening_def ctx_extends_def id_def intro: ty_var_var)
qed

lemma hide_transport_to_visible:
  "ctx_transport md f G H \<Longrightarrow> ctx_transport md f (method_base md G) H"
  by (auto simp: ctx_transport_def)

lemma instantiate_allocated_method:
  assumes def: "ty_def md G (objctx_lit y R) [] (def_met a t) (dec_met a C S T)"
    and H: "context_weakening (ctx_push G y v_loc (objlit_type md R)) H"
    and y: "y |\<notin>| ctx_support G" "typ_indep (avar_b 0) R"
    and z: "ty_var md H objctx_empty [] z S" "ctx_vis H z"
    and self: "ty_var md H objctx_empty [] y (open_rec_typ 0 z C)"
  shows "ty_trm md H objctx_empty [] (open_rec_trm 0 z (open_rec_trm 1 y t)) (open_rec_typ 0 z (open_rec_typ 1 y T))"
proof -
  let ?go = "objctx_lit y R"
  let ?base = "method_base md (ctx_obj G ?go)"
  have source: "ctx_transport md id ?base H"
    using install_self_transport[OF H y(2,1)] by (simp add: hide_transport_to_visible)
  have ys: "ty_var md H objctx_empty [] y (open_rec_typ 0 y R)"
    using install_self_transport[OF H y(2,1)] by (simp add: transported_var id_def)
  have rec: "ty_var md H objctx_empty [] y (receiver_type (rename_object_ctx id ?go) z y (rename_typ id C))"
    using ys self by (simp add: id_def ty_var_and)
  from H have vis: "ctx_vis H y" by (simp add: context_weakening_def)
  from def obtain L where method: "\<forall>p. p |\<notin>| L \<longrightarrow>
      (\<forall>q. q \<noteq> p \<longrightarrow> q |\<notin>| L \<longrightarrow>
        ty_trm md (ctx_obj_met md G ?go p S q C) objctx_empty []
          (open_rec_trm 0 p (open_rec_trm 1 q t)) (open_rec_typ 0 p (open_rec_typ 1 q T)))"
    by (auto elim!: ty_def.cases)
  obtain p q g where new: "p |\<notin>| L" "q |\<notin>| L" "q \<noteq> p"
      and pq: "g p = z" "g q = y"
      and same: "\<And>x. x |\<in>| fv_trm t |\<union>| fv_typ T \<Longrightarrow> g x = x"
      and rel: "ctx_transport md g (ctx_obj_met md G ?go p S q C) H"
    using transport_actual_scopes[OF source, where go="?go" and S=S and C=C and u=z and v=y
      and L=L and B="fv_trm t |\<union>| fv_typ T"] rec vis z
    by (simp add: method_context id_def)
  have "rename_trm g t = t" "rename_typ g T = T"
    using same rename_term_cong[of _ _ "\<lambda>x. x"] rename_type_cong[of _ _ "\<lambda>x. x"] by auto
  moreover from method new have "ty_trm md (ctx_obj_met md G ?go p S q C) objctx_empty []
      (open_rec_trm 0 p (open_rec_trm 1 q t)) (open_rec_typ 0 p (open_rec_typ 1 q T))" by auto
  from transport_terms[OF this refl, where f=g and H=H] rel pq calculation show ?thesis by simp
qed

lemma good_allocated_project:
  assumes old: "heap_realizes md A h e"
    and fresh: "y |\<notin>| ctx_support (allocation_context md A)"
      "y |\<notin>| dom_env h" "w |\<notin>| fv_values fv_item h"
    and dst: "allocation_context md ((y,U)#A) = H"
    and new_fun: "\<And>S T. U = allocated_function S T \<Longrightarrow>
      mode_has_fun' md \<and> (\<forall>K. context_weakening H K \<longrightarrow>
        provides_function md K (heap_functions ((y,i)#h) ((w,y)#e)) y S T)"
    and new_obj: "\<And>R. U = allocated_object R \<Longrightarrow>
      typ_indep (avar_b 0) R \<and> precise_object (open_rec_typ 0 y R) \<and>
      (\<exists>ds. i = item_obj ds \<and> (\<forall>l D. lookup_dec (open_rec_typ 0 y R) l = Some D \<longrightarrow>
         live_definition md H ((y,i)#h) ((w,y)#e) y ds D))"
  shows "heap_realizes md ((y,U)#A) ((y,i)#h) ((w,y)#e)"
proof -
  have weak: "context_weakening (allocation_context md A) H"
    using fresh(1) dst by (simp add: context_weakening_fresh)
  have F: "heap_functions ((y,i)#h) ((w,y)#e) x = heap_functions h e x" if "x \<noteq> y" for x
    using that functions_fresh_renaming[OF fresh(3), of y e]
    by (simp add: heap_functions_def)
  have M: "heap_methods ((y,i)#h) ((w,y)#e) x = heap_methods h e x" if "x \<noteq> y" for x
    using that methods_fresh_renaming[OF fresh(3), of y e]
    by (simp add: heap_methods_def)
  have live: "live_definition md H ((y,i)#h) ((w,y)#e) x ds D"
    if xy: "x \<noteq> y" and decl: "live_definition md (allocation_context md A) h e x ds D" for x ds D
    using decl M[OF xy] weak
    by (cases D) (auto simp: context_weakening_def provides_method_def intro: typing_ctx_extends
       dest: context_weakening_trans)
  from old new_fun new_obj dst show ?thesis
    unfolding heap_realizes_def
    by (auto simp: binds_def intro: live dest: context_weakening_trans[OF weak]
        split: if_splits simp: provides_function_def F)
qed

lemma allocates_function:
  assumes typed: "ty_lit md (allocation_context md A) objctx_empty []
      (lit_fun (rename_typ (project_var e) S) (project_term e t)) T"
    and old: "heap_realizes md A h e"
    and fresh: "y |\<notin>| ctx_support (allocation_context md A)" "y |\<notin>| dom_env h"
      "w |\<notin>| fv_values fv_item h" "w |\<notin>| fv_trm t"
  obtains U where "allocated_type md U = T"
    "heap_realizes md ((y,U)#A) ((y,item_fun t)#h) ((w,y)#e)"
proof -
  let ?G = "allocation_context md A"
  let ?S = "rename_typ (project_var e) S"
  from typed obtain R L where T: "T = typ_fun ?S R"
    and mode: "mode_has_fun' md"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow>
      ty_trm md (ctx_push ?G x v_par ?S) objctx_empty []
        (open_rec_trm 0 x (project_term e t)) (open_rec_typ 0 x R)"
    by (auto elim!: ty_lit.cases)
  let ?U = "allocated_function ?S R"
  let ?H = "allocation_context md ((y,?U)#A)"
  let ?h = "(y,item_fun t)#h"
  let ?e = "(w,y)#e"
  have weak: "context_weakening ?G ?H" using fresh(1) by (simp add: context_weakening_fresh)
  have ready: "provides_function md K (heap_functions ?h ?e) y ?S R"
    if wk: "context_weakening ?H K" for K
  proof -
    have "ty_trm md K objctx_empty [] (open_rec_trm 0 z (project_term e t)) (open_rec_typ 0 z R)"
      if z: "ty_var md K objctx_empty [] z ?S" "ctx_vis K z" for z
    proof -
      have rel: "ctx_transport md id ?G K"
        by (rule weak_transport[OF context_weakening_trans[OF weak wk]])
      have premise: "\<forall>x. x |\<notin>| L \<longrightarrow>
        (\<forall>f H. ctx_transport md f (ctx_push ?G x v_par ?S) H \<longrightarrow>
          ty_trm md H objctx_empty [] (rename_trm f (open_rec_trm 0 x (project_term e t)))
            (rename_typ f (open_rec_typ 0 x R)))"
        using body by (auto intro: transport_terms)
      from transport_function_scope[OF rel premise] have "\<forall>x. x |\<notin>| ctx_support K \<longrightarrow>
        ty_trm md (ctx_push K x v_par ?S) objctx_empty [] (open_rec_trm 0 x (project_term e t))
          (open_rec_typ 0 x R)"
        by (simp add: id_def)
      from cofinite_function_instance[OF this z] show ?thesis .
    qed
    with fresh show ?thesis by (auto simp: provides_function_def heap_functions_def)
  qed
  show thesis
    by (intro that[of ?U]) (use T mode ready good_allocated_project[OF old fresh(1-3) refl, where U="?U" and i="item_fun t"] in auto)
qed

lemma allocates_object:
  assumes typed: "ty_lit md (allocation_context md A) objctx_empty []
      (lit_obj (rename_typ (project_var e) S) (rename_defs (project_var e) ds)) T"
    and old: "heap_realizes md A h e" "good_renaming h e" "map_of A 0 = None"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow>
       ty_defs md (allocation_context md A) (objctx_lit x (rename_typ (project_var e) S)) []
         (open_rec_defs 0 x (rename_defs (project_var e) ds)) (open_rec_typ 0 x (rename_typ (project_var e) S))"
    and fresh: "y |\<notin>| L" "y |\<notin>| ctx_support (allocation_context md A)" "y |\<notin>| dom_env h"
      "w |\<notin>| fv_values fv_item h" "w |\<notin>| fv_defs ds" "w |\<notin>| dom_env e"
      "w |\<notin>| dom_env h" "y |\<notin>| dom_env e" "y \<noteq> w" "y \<noteq> 0"
  obtains U where "allocated_type md U = T"
    "heap_realizes md ((y,U)#A) ((y,item_obj (deref_defs ((w,y)#e) (open_rec_defs 0 w ds)))#h) ((w,y)#e)"
proof -
  let ?G = "allocation_context md A"
  let ?R = "rename_typ (project_var e) S"
  let ?U = "allocated_object ?R"
  let ?H = "allocation_context md ((y,?U)#A)"
  let ?e = "(w,y)#e"
  let ?opened = "open_rec_defs 0 w ds"
  let ?stored = "deref_defs ?e ?opened"
  let ?h = "(y,item_obj ?stored)#h"
  from typed have T: "T = objlit_type md ?R" and indep: "typ_indep (avar_b 0) ?R"
    by (auto elim!: ty_lit.cases)
  from body fresh have defs: "ty_defs md ?G (objctx_lit y ?R) [] (rename_defs (project_var ?e) ?opened) (open_rec_typ 0 y ?R)"
    by (simp add: project_defs_fresh)
  from declarations_precise[OF defs refl] have shape: "precise_object (open_rec_typ 0 y ?R)"
    and decls: "\<forall>l D. lookup_dec (open_rec_typ 0 y ?R) l = Some D \<longrightarrow>
      (\<exists>d. get_def l (rename_defs (project_var ?e) ?opened) = Some d \<and> ty_def md ?G (objctx_lit y ?R) [] d D)"
    by auto
  have rename: "good_renaming ?h ?e"
    using old(2) fresh(6-10)
    by (auto simp: good_renaming_def dom_env_def binds_def split: if_splits)
  have live: "live_definition md ?H ?h ?e y ?stored D"
    if lookup: "lookup_dec (open_rec_typ 0 y ?R) l = Some D" for l D
  proof -
    from decls lookup obtain raw where raw: "get_def l ?opened = Some raw"
      and typed_raw: "ty_def md ?G (objctx_lit y ?R) [] (rename_def (project_var ?e) raw) D"
      by (auto split: option.splits)
    have label: "def_label raw = l" using raw by (rule get_def_label)
    show ?thesis
    proof (cases raw)
      case (def_typ l' V)
      with typed_raw show ?thesis by (auto elim!: ty_def.cases)
    next
      case (def_fld a av)
      with typed_raw obtain x B where d: "D = dec_fld a B B" and av: "rename_avar (project_var ?e) av = avar_f x"
        and v: "ty_var md (ctx_push ?G y v_self (open_rec_typ 0 y ?R)) objctx_empty [] x B"
        by (auto elim!: ty_def.cases)
      from av obtain u where u: "av = avar_f u" "project_var ?e u = x" by (cases av) auto
      from transport_typing[OF v refl install_self_transport[OF context_weakening_refl indep fresh(2)]]
      have typed_x: "ty_var md ?H objctx_empty [] x B" by (simp add: id_def)
      from projected_typed_variable[of md "((y,?U)#A)" ?e u B] u typed_x old(3) fresh(10)
      have "binds u x ?e" by simp
      with raw label rename u d def_fld typed_x show ?thesis
        by (simp add: deref_lookup renaming_deref defs_has_def)
    next
      case (def_met a t)
      with typed_raw obtain C S V where met: "D = dec_met a C S V"
        "ty_def md ?G (objctx_lit y ?R) [] (def_met a (project_term ?e t)) D"
        by (auto simp: project_term_def elim!: ty_def.cases)
      have stored: "heap_methods ?h ?e y a = Some (project_term ?e t)"
        using raw label def_met by (simp add: heap_methods_def deref_lookup)
      show ?thesis
        using met stored
        by (auto simp: provides_method_def intro: instantiate_allocated_method[OF _ _ fresh(2) indep])
    qed
  qed
  show thesis
    by (intro that[of ?U])
       (use T indep shape live good_allocated_project[OF old(1) fresh(2-4) refl, where U="?U" and i="item_obj ?stored"] in auto)
qed

lemma new_allocated_state:
  assumes old: "good_renaming h e" "distinct (map fst h)" "map_of A 0 = None"
    and fresh: "fresh_in_config [y,w] (config_mk t fs h e lv)" "y \<noteq> 0"
      "y |\<notin>| ctx_support (allocation_context md A)" "w |\<notin>| fv_trm b"
    and ready: "heap_realizes md ((y,U)#A) ((y,i)#h) ((w,y)#e)"
    and k: "ty_trm md (ctx_push (allocation_context md A) y v_let (allocated_type md U)) objctx_empty []
      (open_rec_trm 0 y (project_term e b)) T"
    and stack: "stack_accepts md (allocation_context md A) e fs T"
  shows "good_state md (config_mk (open_rec_trm 0 w b) fs ((y,i)#h) ((w,y)#e) lv')"
proof -
  let ?G = "allocation_context md A"
  let ?H = "allocation_context md ((y,U)#A)"
  have ren: "good_renaming ((y,i)#h) ((w,y)#e)"
    using fresh(1,2) old(1)
    by (auto simp: good_renaming_def fresh_in_config_def dom_env_def binds_def split: if_splits)
  have rel: "ctx_transport md id (ctx_push ?G y v_let (allocated_type md U)) ?H"
    by (simp add: ctx_transport_id ctx_extends_def)
  from transport_terms[OF k refl] rel fresh(4) have "ty_trm md ?H objctx_empty [] (project_term ((w,y)#e) (open_rec_trm 0 w b)) T"
    by (simp add: id_def)
  moreover have "stack_accepts md ?H ((w,y)#e) fs T"
    using fresh stack by (auto simp: fresh_in_config_def intro!: weaken_stack context_weakening_fresh)
  ultimately show ?thesis using ren ready old fresh unfolding good_state_def
    by (auto intro!: exI[of _ "(y,U)#A"] exI[of _ T] simp: fresh_in_config_def dom_env_def)
qed

lemma step_literal:
  assumes ready: "heap_realizes md A h e" "good_renaming h e" "distinct (map fst h)" "map_of A 0 = None"
    and stack: "stack_accepts md (allocation_context md A) e fs T"
    and ty: "ty_lit md (allocation_context md A) objctx_empty []
        (rename_lit (project_var e) l) S"
    and cont: "\<forall>x. x |\<notin>| L \<longrightarrow>
      ty_trm md (ctx_push (allocation_context md A) x v_let S) objctx_empty []
        (open_rec_trm 0 x (project_term e b)) T"
  shows "\<exists>d. red (config_mk (trm_lit l b) fs h e lv) d \<and> good_state md d"
proof (cases l)
  case (lit_fun R t)
  let ?c = "config_mk (trm_lit l b) fs h e lv"
  let ?G = "allocation_context md A"
  obtain y w where fresh: "fresh_in_config [y,w] ?c"
    and extra: "y |\<notin>| ctx_support ?G |\<union>| L |\<union>| {|0|}"
    and ne: "y \<noteq> w"
    using fresh_two by blast
  from ty lit_fun have ty': "ty_lit md ?G objctx_empty []
    (lit_fun (rename_typ (project_var e) R) (project_term e t)) S"
    by (simp add: project_term_def)
  obtain U where U: "allocated_type md U = S"
    and installed: "heap_realizes md ((y,U)#A) ((y,item_fun t)#h) ((w,y)#e)"
    using allocates_function[OF ty' ready(1)] fresh extra lit_fun
    by (auto simp: fresh_in_config_def)
  have step: "red ?c (config_mk (open_rec_trm 0 w b) fs ((y,item_fun t)#h) ((w,y)#e) (fv_config ?c))"
    using lit_fun fresh ne by (simp add: red_let_fun)
  from new_allocated_state[OF ready(2-4) fresh _ _ _ installed _ stack] cont U extra fresh lit_fun step
  show ?thesis by (auto simp: fresh_in_config_def)
next
  case (lit_obj R ds)
  let ?c = "config_mk (trm_lit l b) fs h e lv"
  let ?G = "allocation_context md A"
  let ?R = "rename_typ (project_var e) R"
  from ty lit_obj have ty': "ty_lit md ?G objctx_empty [] (lit_obj ?R (rename_defs (project_var e) ds)) S"
    by simp
  from ty' obtain K where decls: "\<forall>x. x |\<notin>| K \<longrightarrow>
    ty_defs md ?G (objctx_lit x ?R) [] (open_rec_defs 0 x (rename_defs (project_var e) ds)) (open_rec_typ 0 x ?R)"
    by (auto elim!: ty_lit.cases)
  obtain y w where fresh: "fresh_in_config [y,w] ?c"
    and extra: "y |\<notin>| ctx_support ?G |\<union>| L |\<union>| K |\<union>| {|0|}"
    and ne: "y \<noteq> w"
    using fresh_two by blast
  let ?i = "item_obj (deref_defs ((w,y)#e) (open_rec_defs 0 w ds))"
  obtain U where U: "allocated_type md U = S"
    and installed: "heap_realizes md ((y,U)#A) ((y,?i)#h) ((w,y)#e)"
    using allocates_object[OF ty' ready(1,2,4) decls] fresh extra ne lit_obj
    by (auto simp: fresh_in_config_def)
  have step: "red ?c (config_mk (open_rec_trm 0 w b) fs ((y,?i)#h) ((w,y)#e) (fv_config ?c))"
    using lit_obj fresh ne by (simp add: red_let_obj)
  from new_allocated_state[OF ready(2-4) fresh _ _ _ installed _ stack] cont U extra fresh lit_obj step
  show ?thesis by (auto simp: fresh_in_config_def)
qed

lemma good_config_steps:
  assumes "good_state md c"
  shows "answer c \<or> (\<exists>d. red c d \<and> good_state md d)"
proof -
  obtain t fs h e lv where c: "c = config_mk t fs h e lv" by (cases c) blast
  with assms obtain A T where ready: "heap_realizes md A h e" "good_renaming h e" "distinct (map fst h)"
    "map_of A 0 = None"
    and typed: "ty_trm md (allocation_context md A) objctx_empty [] (project_term e t) T"
    and stack: "stack_accepts md (allocation_context md A) e fs T"
    by (auto simp: good_state_def)
  let ?G = "allocation_context md A"
  let ?p = "project_var e"
  let ?lv = "fv_config c"
  have simple_state: "good_state md (config_mk u fs h e ?lv)"
    if "ty_trm md ?G objctx_empty [] (project_term e u) T" for u
    using that ready stack by (auto simp: good_state_def)
  have present: "binds x (?p x) e" if "ty_var md ?G objctx_empty [] (?p x) S" for x S
    by (rule projected_typed_variable[OF that ready(4)])
  from typed_head[OF typed refl] obtain U where head: "head_typed md ?G (project_term e t) U"
    and subs: "subtyp md ?G objctx_empty [] U T"
    by blast
  show ?thesis
  proof (cases t)
    case (trm_var a)
    with head obtain x where a: "a = avar_f x" and x: "ty_var md ?G objctx_empty [] (?p x) U"
      by (cases a) (auto simp: project_term_def)
    have result: "ty_var md ?G objctx_empty [] (?p x) T" by (rule ty_var_sub[OF x subs])
    show ?thesis
    proof (cases fs)
      case stack_nil
      with c trm_var a show ?thesis using answer.intros by blast
    next
      case (stack_cons fr rs)
      then obtain b where fr: "fr = frame_let b" by (cases fr) blast
      from stack stack_cons fr obtain V L where k: "\<forall>z. z |\<notin>| L \<longrightarrow>
        ty_trm md (ctx_push ?G z v_let T) objctx_empty [] (open_rec_trm 0 z (project_term e b)) V"
        and tail: "stack_accepts md ?G e rs V"
        by (auto elim!: stack_accepts.cases)
      have vis: "ctx_vis ?G (?p x)" using result typed_variable_binding by auto
      from cofinite_term_instance[OF k result vis]
      have nxt: "ty_trm md ?G objctx_empty [] (project_term e (open_rec_trm 0 x b)) V" by simp
      have d: "good_state md (config_mk (open_rec_trm 0 x b) rs h e ?lv)"
        using ready tail nxt by (auto simp: good_state_def)
      from c trm_var a stack_cons fr d show ?thesis by (blast intro: red_let_var)
    qed
  next
    case (trm_read a m)
    with head obtain w S R where a: "a = avar_f w" and recv: "ty_var md ?G objctx_empty [] (?p w) (typ_rcd (dec_fld m S R))"
      and adapt: "viewpoint_adapt md (?p w) ?G objctx_empty [] R U"
      by (cases a) (auto simp: project_term_def)
    obtain ds z B where obj: "binds (?p w) (item_obj ds) h" and fld: "defs_has ds (def_fld m (avar_f z))"
      and z: "ty_var md ?G objctx_empty [] z B" and out: "subtyp md ?G objctx_empty [] B R"
      using heap_field[OF ready(1) recv] by blast
    have zT: "ty_var md ?G objctx_empty [] z T"
      by (rule ty_var_sub[OF viewpoint_value[OF adapt ready(1) ty_var_sub[OF z out]] subs])
    obtain v where fresh: "fresh_in_config [v] c" using fresh_two[where c=c and L="{||}"]
      by (auto simp: fresh_in_config_def)
    from fresh c have avoids: "v |\<notin>| fv_values fv_item h" "v |\<notin>| dom_env h"
      "v |\<notin>| dom_env e" "v |\<notin>| stack_fv fs"
      by (auto simp: fresh_in_config_def)
    from z ready(1,4) have live: "z \<noteq> 0" "map_of h z \<noteq> None"
      using typed_variable_binding by (auto simp: heap_realizes_def)
    have d: "good_state md (config_mk (trm_var (avar_f v)) fs h ((v,z)#e) ?lv)"
      unfolding good_state_def config.case
    proof (intro exI[of _ A] exI[of _ T] conjI)
      show "heap_realizes md A h ((v,z)#e)" by (rule heap_realizes_alias[OF ready(1) avoids(1)])
      show "distinct (map fst h)" "map_of A 0 = None" by (rule ready)+
      show "good_renaming h ((v,z)#e)" by (rule good_renaming_alias[OF ready(2) avoids(3,2) live(2,1)])
      show "ty_trm md ?G objctx_empty [] (project_term ((v,z)#e) (trm_var (avar_f v))) T"
        using zT typed_variable_binding by (auto simp: project_term_def intro!: ty_trm_var)
      show "stack_accepts md ?G ((v,z)#e) fs T"
        by (rule weaken_stack[OF stack context_weakening_refl avoids(4)])
    qed
    with c trm_read a fresh present[OF recv] obj fld show ?thesis by (blast intro: red_read)
  next
    case (trm_apply a b)
    with head obtain w v S R where ab: "a = avar_f w" "b = avar_f v"
      and recv: "ty_var md ?G objctx_empty [] (?p w) (typ_fun S R)"
      and arg: "ty_var md ?G objctx_empty [] (?p v) S" and U: "U = open_rec_typ 0 (?p v) R"
      by (cases a; cases b) (auto simp: project_term_def)
    from heap_function[OF ready(1) recv arg] obtain body where h: "binds (?p w) (item_fun body) h"
      and ty: "ty_trm md ?G objctx_empty [] (open_rec_trm 0 (?p v) (project_term e body)) U"
      using U by blast
    have d: "good_state md (config_mk (open_rec_trm 0 v body) fs h e ?lv)"
      by (rule simple_state) (simp add: ty_trm_sub[OF ty subs])
    from c trm_apply ab d h present[OF recv] show ?thesis by (blast intro: red_apply)
  next
    case (trm_let u b)
    with head obtain S L where u: "ty_trm md ?G objctx_empty [] (project_term e u) S"
      and b: "\<forall>x. x |\<notin>| L \<longrightarrow> ty_trm md (ctx_push ?G x v_let S) objctx_empty []
        (open_rec_trm 0 x (project_term e b)) U"
      by (auto simp: project_term_def)
    have stk: "stack_accepts md ?G e (stack_cons (frame_let b) fs) S"
      by (rule stack_accepts.frame[OF cofinite_subsumption[OF subs b] stack])
    from u stk ready have following: "good_state md (config_mk u (stack_cons (frame_let b) fs) h e ?lv)"
      by (auto simp: good_state_def)
    from c trm_let following show ?thesis by (blast intro: red_let_push)
  next
    case (trm_lit l b)
    with head obtain S L where l: "ty_lit md ?G objctx_empty [] (rename_lit ?p l) S"
      and b: "\<forall>x. x |\<notin>| L \<longrightarrow> ty_trm md (ctx_push ?G x v_let S) objctx_empty []
        (open_rec_trm 0 x (project_term e b)) U"
      by (auto simp: project_term_def)
    from c trm_lit step_literal[OF ready stack l cofinite_subsumption[OF subs b]] show ?thesis by blast
  next
    case (trm_write a m b)
    with head obtain w v S where ab: "a = avar_f w" "b = avar_f v"
      and recv: "ty_var md ?G objctx_empty [] (?p w) (typ_rcd (dec_fld m S U))"
      and arg: "ty_var md ?G objctx_empty [] (?p v) S"
      by (cases a; cases b) (auto simp: project_term_def)
    let ?y = "?p w"
    let ?z = "?p v"
    obtain ds u B R where obj: "binds ?y (item_obj ds) h" and fld: "defs_has ds (def_fld m (avar_f u))"
      and into: "subtyp md ?G objctx_empty [] S B" and out: "subtyp md ?G objctx_empty [] B U"
      and desc: "map_of A ?y = Some (allocated_object R)"
        "lookup_dec (open_rec_typ 0 ?y R) (label_fld m) = Some (dec_fld m B B)"
      using heap_field[OF ready(1) recv] by blast
    obtain ds' where upd: "defs_update ds m ?z ds'"
      and new: "get_def (label_fld m) ds' = Some (def_fld m (avar_f ?z))"
        "\<And>l. l \<noteq> label_fld m \<Longrightarrow> get_def l ds' = get_def l ds"
      using field_replace[of m ds u ?z] fld unfolding defs_has_def by auto
    let ?h = "replace_item h ?y (item_obj ds')"
    have heaps: "heap_update h ?y m ?z ?h"
      using obj upd ready(3) by (auto simp: heap_update_def binds_def dom_env_def)
    have rz: "ty_var md ?G objctx_empty [] ?z B" by (rule ty_var_sub[OF arg into])
    have store: "heap_realizes md A ?h e"
      using write_keeps_heap[OF ready(1) _ desc rz new] obj by (simp add: binds_def)
    have proj: "good_renaming ?h e" using ready(2) by (auto simp: good_renaming_def dom_env_def)
    have value: "ty_trm md ?G objctx_empty [] (project_term e (trm_var (avar_f v))) T"
      using ty_var_sub[OF ty_var_sub[OF rz out] subs] typed_variable_binding
      by (auto simp: project_term_def intro!: ty_trm_var)
    from value proj store ready stack have d: "good_state md (config_mk (trm_var (avar_f v)) fs ?h e ?lv)"
      by (auto simp: good_state_def)
    from c trm_write ab heaps d present[OF recv] present[OF arg] show ?thesis by (blast intro: red_write)
  next
    case (trm_call a m b)
    with head obtain w v C S R where ab: "a = avar_f w" "b = avar_f v"
      and recv: "ty_var md ?G objctx_empty [] (?p w) (typ_rcd (dec_met m C S R))"
      and arg: "ty_var md ?G objctx_empty [] (?p v) S"
      and check: "ty_var md ?G objctx_empty [] (?p w) (open_rec_typ 0 (?p v) C)"
      and U: "U = open_rec_typ 0 (?p v) (open_rec_typ 1 (?p w) R)"
      by (cases a; cases b) (auto simp: project_term_def)
    from heap_method[OF ready(1) recv arg check] obtain ds body where h: "binds (?p w) (item_obj ds) h"
      and def: "defs_has ds (def_met m body)"
      and ty: "ty_trm md ?G objctx_empty [] (open_rec_trm 0 (?p v) (open_rec_trm 1 (?p w) (project_term e body))) U"
      using U by blast
    have d: "good_state md (config_mk (open_rec_trm 0 v (open_rec_trm 1 w body)) fs h e ?lv)"
      by (rule simple_state) (simp add: ty_trm_sub[OF ty subs])
    from c trm_call ab h def d present[OF recv] show ?thesis by (blast intro: red_call)
  qed
qed

lemma initial_good_state:
  assumes "ty_trm md ctx_empty objctx_empty [] t T"
  shows "good_state md (config_mk t stack_nil [] [] lv)"
proof -
  have rel: "ctx_transport md (project_var []) ctx_empty ctx_empty" by (simp add: ctx_transport_def)
  from transport_terms[OF assms refl] rel
  have "ty_trm md ctx_empty objctx_empty [] (project_term [] t) (rename_typ (project_var []) T)"
    by (simp add: project_term_def)
  then show ?thesis
    using stack_accepts.empty
    by (auto simp: good_state_def heap_realizes_def good_renaming_def dom_env_def intro!: exI[of _ "[]"])
qed

inductive config_initial where "config_initial t (config_mk t stack_nil [] [] lv)"
theorem soundness_initial:
  "(\<forall>n x. open_rec_trm n x t = t) \<Longrightarrow> (\<forall>n x. open_rec_typ n x tT = tT) \<Longrightarrow>
   ty_trm md ctx_empty objctx_empty [] t tT \<Longrightarrow>
   \<exists>c. config_initial t c \<and> ((\<exists>n ca. answer ca \<and> red_closure c n ca) \<or>
    (\<forall>n. \<exists>cn. red_closure c n cn))"
proof -
  assume typed: "ty_trm md ctx_empty objctx_empty [] t tT"
  let ?c = "config_mk t stack_nil [] [] lv"
  have "config_initial t ?c" by (rule config_initial.intros)
  moreover have "(\<exists>n ca. answer ca \<and> red_closure ?c n ca) \<or> (\<forall>n. \<exists>cn. red_closure ?c n cn)"
    by (rule original_run[OF initial_good_state[OF typed] good_config_steps])
  ultimately show ?thesis by blast
qed
end
