theory Task
  imports Rodot_Typing
begin
inductive config_initial where "config_initial t (config_mk t stack_nil [] [] lv)"

lemma fresh_pair:
  fixes c :: config
  obtains x y where "fresh_in_config [x,y] c" "x \<noteq> y"
proof -
  let ?F = "fset (fv_config c)"
  have "\<exists>x. x \<notin> ?F"
    using finite_fset[of "fv_config c"] infinite_UNIV_nat by (metis UNIV_I UNIV_eq_I)
  then obtain x where x: "x \<notin> ?F" by blast
  have "finite (insert x ?F)" by simp
  then have "\<exists>y. y \<notin> insert x ?F"
    using infinite_UNIV_nat by (metis UNIV_eq_I)
  then obtain y where y: "y \<notin> insert x ?F" by blast
  show thesis
    using that x y by (auto simp: fresh_in_config_def)
qed

lemma safety_from_progress:
  assumes "I c"
    and preserve: "\<And>a b. I a \<Longrightarrow> red a b \<Longrightarrow> I b"
    and progress: "\<And>a. I a \<Longrightarrow> answer a \<or> (\<exists>b. red a b)"
  shows "(\<exists>n ca. answer ca \<and> red_closure c n ca) \<or>
    (\<forall>n. \<exists>cn. red_closure c n cn)"
proof (cases "\<exists>n ca. answer ca \<and> red_closure c n ca")
  case True
  then show ?thesis by (rule disjI1)
next
  case False
  have "\<forall>n. \<exists>cn. red_closure c n cn"
  proof
    fix n
    have "\<exists>cn. red_closure c n cn \<and> I cn"
    proof (induction n)
      case 0
      then show ?case using assms(1) red_closure.intros(1) by blast
    next
      case (Suc n)
      then obtain a where run: "red_closure c n a" and inv: "I a" by blast
      obtain b where "red a b" using progress[OF inv] False run by blast
      then show ?case using run preserve[OF inv] red_closure.intros(2) by blast
    qed
    then show "\<exists>cn. red_closure c n cn" by blast
  qed
  then show ?thesis by (rule disjI2)
qed

lemma variable_typing_has_binding:
  assumes "ty_var md g go e x T"
  shows "\<exists>U. ctx_binds x U g"
  using assms by (induction rule: ty_var_subtyp_ty_incap.inducts(1)) auto

lemma empty_variable_context:
  "\<not> ty_var md ctx_empty go e x T"
  using variable_typing_has_binding
  by (metis ctx_binds.cases ctx.distinct(1,5))

lemma initial_term_form:
  assumes "ty_trm md g go e t T" and "g = ctx_empty"
  shows "(\<exists>a b. t = trm_let a b) \<or> (\<exists>a b. t = trm_lit a b)"
  using assms
  by (induction rule: ty_trm_ty_lit_ty_def_ty_defs.inducts(1))
     (auto simp: empty_variable_context)

lemma initial_step:
  assumes "ty_trm md ctx_empty objctx_empty [] t T"
  shows "\<exists>d. red (config_mk t stack_nil [] [] lv) d"
proof -
  let ?c = "config_mk t stack_nil [] [] lv"
  from initial_term_form[OF assms refl]
  show ?thesis
  proof
    assume "\<exists>a b. t = trm_let a b"
    then show ?thesis by (metis red.red_let_push)
  next
    assume "\<exists>a b. t = trm_lit a b"
    then obtain a b where t: "t = trm_lit a b" by blast
    obtain x y where fresh: "fresh_in_config [x,y] ?c" and "x \<noteq> y"
      by (rule fresh_pair)
    then have "y \<noteq> x" by simp
    from fresh \<open>x \<noteq> y\<close> this show ?thesis
      unfolding t by (cases a) (meson red.red_let_fun red.red_let_obj)+
  qed
qed

lemma update_present_field_lookup:
  assumes "get_def l ds = Some (def_fld m v)" and "l = label_fld m"
  shows "\<exists>ds'. defs_update ds m x ds'"
  using assms
proof (induction l ds rule: get_def.induct)
  case (1 l)
  then show ?case by simp
next
  case (2 l ds d)
  show ?case
  proof (cases "def_label d = l")
    case True
    with 2 have "d = def_fld m v" by simp
    then show ?thesis by (meson defs_update.intros(1))
  next
    case False
    with 2 show ?thesis by (auto intro: defs_update.intros(2))
  qed
qed

lemma update_present_field:
  assumes "defs_has ds (def_fld m v)"
  shows "\<exists>ds'. defs_update ds m x ds'"
  using assms by (auto simp: defs_has_def intro: update_present_field_lookup)

lemma map_of_replace:
  "map_of (map (\<lambda>(z,v). (z, if z = x then u else v)) h) k =
   map_option (\<lambda>v. if k = x then u else v) (map_of h k)"
  by (induction h) (auto split: prod.splits)

lemma update_present_object_field:
  assumes "distinct (map fst h)"
    and bound: "binds x (item_obj ds) h"
    and field: "defs_has ds (def_fld m v)"
  shows "\<exists>h'. heap_update h x m y h'"
proof -
  obtain ds' where upd: "defs_update ds m y ds'"
    using update_present_field[OF field] by blast
  let ?h' = "map (\<lambda>(z,w). (z, if z = x then item_obj ds' else w)) h"
  have keys: "map fst ?h' = map fst h"
    by (induction h) (auto split: prod.splits)
  have "distinct (map fst ?h')" using assms(1) unfolding keys .
  moreover have "dom_env h = dom_env ?h'" by (simp only: dom_env_def keys)
  moreover have "\<And>z w. z \<noteq> x \<Longrightarrow> binds z w h \<Longrightarrow> binds z w ?h'"
    by (simp only: binds_def map_of_replace) simp
  moreover have "binds x (item_obj ds') ?h'"
    using bound by (simp only: binds_def map_of_replace) simp
  ultimately have "heap_update h x m y ?h'"
    using assms(1) bound upd by (auto simp only: heap_update_def)
  then show ?thesis by blast
qed

lemma typed_head:
  assumes "ty_trm md g go e t T"
  shows
    "(case t of
        trm_var a \<Rightarrow> (\<exists>x U. a = avar_f x \<and> ty_var md g objctx_empty e x U)
      | trm_read a m \<Rightarrow>
          (\<exists>x S U. a = avar_f x \<and>
            ty_var md g objctx_empty e x (typ_rcd (dec_fld m S U)))
      | trm_apply a b \<Rightarrow>
          (\<exists>x y S U. a = avar_f x \<and> b = avar_f y \<and>
            ty_var md g objctx_empty e x (typ_fun S U))
      | trm_let a b \<Rightarrow> True
      | trm_lit a b \<Rightarrow> True
      | trm_write a m b \<Rightarrow>
          (\<exists>x y S U. a = avar_f x \<and> b = avar_f y \<and>
            ty_var md g objctx_empty e x (typ_rcd (dec_fld m S U)) \<and>
            ty_var md g objctx_empty e y S)
      | trm_call a m b \<Rightarrow>
          (\<exists>x y C S U. a = avar_f x \<and> b = avar_f y \<and>
            ty_var md g objctx_empty e x (typ_rcd (dec_met m C S U))))"
  using assms
  by (induction rule: ty_trm_ty_lit_ty_def_ty_defs.inducts(1)) auto

lemma machine_progress:
  assumes typing: "ty_trm md g objctx_empty e t T"
    and heap_keys: "distinct (map fst h)"
    and env_lookup: "\<And>x U. ty_var md g objctx_empty e x U \<Longrightarrow> \<exists>p. binds x p e"
    and field_lookup: "\<And>x m S U.
      ty_var md g objctx_empty e x (typ_rcd (dec_fld m S U)) \<Longrightarrow>
      \<exists>p ds a. binds x p e \<and> binds p (item_obj ds) h \<and>
        defs_has ds (def_fld m (avar_f a))"
    and method_lookup: "\<And>x m C S U.
      ty_var md g objctx_empty e x (typ_rcd (dec_met m C S U)) \<Longrightarrow>
      \<exists>p ds b. binds x p e \<and> binds p (item_obj ds) h \<and> defs_has ds (def_met m b)"
    and function_lookup: "\<And>x S U.
      ty_var md g objctx_empty e x (typ_fun S U) \<Longrightarrow>
      \<exists>p b. binds x p e \<and> binds p (item_fun b) h"
  shows "answer (config_mk t fs h e lv) \<or> (\<exists>d. red (config_mk t fs h e lv) d)"
proof -
  let ?c = "config_mk t fs h e lv"
  obtain v w where fresh: "fresh_in_config [v,w] ?c" and distinct: "v \<noteq> w"
    by (rule fresh_pair)
  have single: "fresh_in_config [v] ?c"
    using fresh by (auto simp: fresh_in_config_def)
  note head = typed_head[OF typing]
  show ?thesis
  proof (cases t)
    case (trm_var a)
    with head obtain x where "a = avar_f x" by auto
    with trm_var have t: "t = trm_var (avar_f x)" by simp
    show ?thesis
    proof (cases fs)
      case stack_nil
      with t show ?thesis by (auto intro: answer.intros)
    next
      case (stack_cons f rest)
      obtain b where "f = frame_let b" by (cases f) auto
      with stack_cons t show ?thesis by (metis red.red_let_var)
    qed
  next
    case (trm_read a m)
    with head obtain x S U where "a = avar_f x"
      and "ty_var md g objctx_empty e x (typ_rcd (dec_fld m S U))"
      by auto
    then show ?thesis
      using trm_read single field_lookup by (metis red.red_read)
  next
    case (trm_apply a b)
    with head obtain x y S U where args: "a = avar_f x" "b = avar_f y"
      and "ty_var md g objctx_empty e x (typ_fun S U)" by auto
    then show ?thesis using trm_apply function_lookup by (metis red.red_apply)
  next
    case (trm_let a b)
    then show ?thesis by (auto intro: red.red_let_push)
  next
    case (trm_lit a b)
    then show ?thesis using fresh distinct
      by (cases a) (auto simp: neq_commute intro: red.red_let_obj red.red_let_fun)
  next
    case (trm_write a m b)
    with head obtain x y S U where args: "a = avar_f x" "b = avar_f y"
      and field: "ty_var md g objctx_empty e x (typ_rcd (dec_fld m S U))"
      and argument: "ty_var md g objctx_empty e y S"
      by auto
    obtain p ds k where "binds x p e" "binds p (item_obj ds) h"
      "defs_has ds (def_fld m (avar_f k))"
      using field_lookup[OF field] by blast
    moreover obtain q where "binds y q e" using env_lookup[OF argument] by blast
    ultimately show ?thesis using trm_write args heap_keys
      by (metis update_present_object_field red.red_write)
  next
    case (trm_call a m b)
    with head obtain x y C S U where args: "a = avar_f x" "b = avar_f y"
      and "ty_var md g objctx_empty e x (typ_rcd (dec_met m C S U))" by auto
    then show ?thesis using trm_call method_lookup by (metis red.red_call)
  qed
qed

fun rename_avar :: "(var \<Rightarrow> var) \<Rightarrow> avar \<Rightarrow> avar" where
  "rename_avar r (avar_b k) = avar_b k"
| "rename_avar r (avar_f x) = avar_f (r x)"

fun rename_typ :: "(var \<Rightarrow> var) \<Rightarrow> typ \<Rightarrow> typ"
and rename_dec :: "(var \<Rightarrow> var) \<Rightarrow> dec \<Rightarrow> dec" where
  "rename_typ r typ_top = typ_top"
| "rename_typ r typ_bot = typ_bot"
| "rename_typ r (typ_rcd d) = typ_rcd (rename_dec r d)"
| "rename_typ r (typ_and S T) = typ_and (rename_typ r S) (rename_typ r T)"
| "rename_typ r (typ_or S T) = typ_or (rename_typ r S) (rename_typ r T)"
| "rename_typ r (typ_sel a A b) = typ_sel (rename_avar r a) A (rename_avar r b)"
| "rename_typ r (typ_bnd T) = typ_bnd (rename_typ r T)"
| "rename_typ r (typ_fun S T) = typ_fun (rename_typ r S) (rename_typ r T)"
| "rename_typ r typ_nocap = typ_nocap"
| "rename_dec r (dec_typ A S T) = dec_typ A (rename_typ r S) (rename_typ r T)"
| "rename_dec r (dec_fld a S T) = dec_fld a (rename_typ r S) (rename_typ r T)"
| "rename_dec r (dec_met m C S T) = dec_met m (rename_typ r C) (rename_typ r S) (rename_typ r T)"

fun rename_trm :: "(var \<Rightarrow> var) \<Rightarrow> trm \<Rightarrow> trm"
and rename_lit :: "(var \<Rightarrow> var) \<Rightarrow> lit \<Rightarrow> lit"
and rename_def :: "(var \<Rightarrow> var) \<Rightarrow> decl \<Rightarrow> decl"
and rename_defs :: "(var \<Rightarrow> var) \<Rightarrow> defs \<Rightarrow> defs" where
  "rename_trm r (trm_var a) = trm_var (rename_avar r a)"
| "rename_trm r (trm_read a m) = trm_read (rename_avar r a) m"
| "rename_trm r (trm_apply a b) = trm_apply (rename_avar r a) (rename_avar r b)"
| "rename_trm r (trm_let a b) = trm_let (rename_trm r a) (rename_trm r b)"
| "rename_trm r (trm_lit l b) = trm_lit (rename_lit r l) (rename_trm r b)"
| "rename_trm r (trm_write a m b) = trm_write (rename_avar r a) m (rename_avar r b)"
| "rename_trm r (trm_call a m b) = trm_call (rename_avar r a) m (rename_avar r b)"
| "rename_lit r (lit_fun T a) = lit_fun (rename_typ r T) (rename_trm r a)"
| "rename_lit r (lit_obj T ds) = lit_obj (rename_typ r T) (rename_defs r ds)"
| "rename_def r (def_typ A T) = def_typ A (rename_typ r T)"
| "rename_def r (def_fld m a) = def_fld m (rename_avar r a)"
| "rename_def r (def_met m a) = def_met m (rename_trm r a)"
| "rename_defs r defs_nil = defs_nil"
| "rename_defs r (defs_cons ds d) = defs_cons (rename_defs r ds) (rename_def r d)"

lemma rename_open_avar [simp]:
  "rename_avar r (open_rec_avar k x a) = open_rec_avar k (r x) (rename_avar r a)"
  by (cases a) auto

lemma rename_open_type:
  "(\<forall>k x. rename_typ r (open_rec_typ k x T) = open_rec_typ k (r x) (rename_typ r T)) \<and>
   (\<forall>k x. rename_dec r (open_rec_dec k x D) = open_rec_dec k (r x) (rename_dec r D))"
  by (rule typ_dec.induct) auto

lemmas rename_open_typ [simp] = rename_open_type[THEN conjunct1, rule_format]
lemmas rename_open_dec [simp] = rename_open_type[THEN conjunct2, rule_format]

lemma rename_open_syntax:
  "(\<forall>k x. rename_trm r (open_rec_trm k x t) = open_rec_trm k (r x) (rename_trm r t)) \<and>
   (\<forall>k x. rename_lit r (open_rec_lit k x l) = open_rec_lit k (r x) (rename_lit r l)) \<and>
   (\<forall>k x. rename_def r (open_rec_def k x d) = open_rec_def k (r x) (rename_def r d)) \<and>
   (\<forall>k x. rename_defs r (open_rec_defs k x ds) = open_rec_defs k (r x) (rename_defs r ds))"
  by (rule trm_lit_decl_defs.induct) auto

lemmas rename_open_trm [simp] = rename_open_syntax[THEN conjunct1, rule_format]
lemmas rename_open_lit [simp] = rename_open_syntax[THEN conjunct2, THEN conjunct1, rule_format]
lemmas rename_open_def [simp] = rename_open_syntax[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
lemmas rename_open_defs [simp] = rename_open_syntax[THEN conjunct2, THEN conjunct2, THEN conjunct2, rule_format]

lemma rename_noop_avar:
  "(\<forall>x. x |\<in>| fv_avar a \<longrightarrow> r x = x) \<Longrightarrow> rename_avar r a = a"
  by (cases a) auto

lemma rename_noop_type:
  "((\<forall>x. x |\<in>| fv_typ T \<longrightarrow> r x = x) \<longrightarrow> rename_typ r T = T) \<and>
   ((\<forall>x. x |\<in>| fv_dec D \<longrightarrow> r x = x) \<longrightarrow> rename_dec r D = D)"
  by (rule typ_dec.induct) (auto intro: rename_noop_avar)

lemma rename_noop_syntax:
  "((\<forall>x. x |\<in>| fv_trm t \<longrightarrow> r x = x) \<longrightarrow> rename_trm r t = t) \<and>
   ((\<forall>x. x |\<in>| fv_lit l \<longrightarrow> r x = x) \<longrightarrow> rename_lit r l = l) \<and>
   ((\<forall>x. x |\<in>| fv_def d \<longrightarrow> r x = x) \<longrightarrow> rename_def r d = d) \<and>
   ((\<forall>x. x |\<in>| fv_defs ds \<longrightarrow> r x = x) \<longrightarrow> rename_defs r ds = ds)"
  by (rule trm_lit_decl_defs.induct)
     (auto intro: rename_noop_avar rename_noop_type[THEN conjunct1, rule_format])

lemmas rename_noop_typ = rename_noop_type[THEN conjunct1, rule_format]
lemmas rename_noop_trm = rename_noop_syntax[THEN conjunct1, rule_format]
lemmas rename_noop_defs = rename_noop_syntax[THEN conjunct2, THEN conjunct2, THEN conjunct2, rule_format]

lemma rename_label [simp]: "def_label (rename_def r d) = def_label d"
  by (cases d) simp_all

lemma rename_get_def [simp]:
  "get_def A (rename_defs r ds) = map_option (rename_def r) (get_def A ds)"
  by (induction A ds rule: get_def.induct) auto

lemma open_avar_injective_fresh:
  "x |\<notin>| fv_avar a \<Longrightarrow> x |\<notin>| fv_avar b \<Longrightarrow>
   open_rec_avar k x a = open_rec_avar k x b \<Longrightarrow> a = b"
  by (cases a; cases b) (auto split: if_splits)

lemma open_type_injective_fresh:
  "(\<forall>k x U. x |\<notin>| fv_typ T \<longrightarrow> x |\<notin>| fv_typ U \<longrightarrow>
    open_rec_typ k x T = open_rec_typ k x U \<longrightarrow> T = U) \<and>
   (\<forall>k x U. x |\<notin>| fv_dec D \<longrightarrow> x |\<notin>| fv_dec U \<longrightarrow>
    open_rec_dec k x D = open_rec_dec k x U \<longrightarrow> D = U)"
  apply (rule typ_dec.induct)
  apply (intro allI impI, case_tac U; (simp; blast intro: open_avar_injective_fresh))+
  done

lemma type_open_extensional:
  assumes "\<And>x. open_rec_typ k x T = open_rec_typ k x U"
  shows "T = U"
proof -
  have "finite (fset (fv_typ T |\<union>| fv_typ U))" by simp
  then obtain x where "x |\<notin>| fv_typ T |\<union>| fv_typ U"
    using infinite_UNIV_nat by (metis UNIV_eq_I)
  then show ?thesis using assms[of x] open_type_injective_fresh[THEN conjunct1, of T] by auto
qed

lemma empty_env_equal_vars:
  "tyq_var e x y \<Longrightarrow> e = [] \<Longrightarrow> x = y"
  by (induction rule: tyq_var.induct) (auto simp: binds_def)

lemma type_open_twice_extensional:
  "(\<And>x y. open_rec_typ i x (open_rec_typ j y S) = open_rec_typ i x (open_rec_typ j y T))
   \<Longrightarrow> S = T"
  by (rule type_open_extensional[where k=j], rule type_open_extensional[where k=i]) blast

lemma empty_env_equal_types:
  "tyq_typ e T U \<Longrightarrow> e = [] \<Longrightarrow> T = U"
  by (induction rule: tyq_typ.induct)
     (auto dest: empty_env_equal_vars intro: type_open_extensional type_open_twice_extensional)

type_synonym exact_members = "var \<Rightarrow> typ_label \<Rightarrow> typ option"

inductive exact_sub :: "exact_members \<Rightarrow> mode \<Rightarrow> ctx \<Rightarrow> typ \<Rightarrow> typ \<Rightarrow> bool"
  for M md g where
  exact_top: "exact_sub M md g vT typ_top"
| exact_bot: "exact_sub M md g typ_bot vT"
| exact_refl: "exact_sub M md g vT vT"
| exact_trans: "exact_sub M md g vS vT \<Longrightarrow> exact_sub M md g vT vU \<Longrightarrow> exact_sub M md g vS vU"
| exact_and11: "exact_sub M md g (typ_and vT vU) vT"
| exact_and12: "exact_sub M md g (typ_and vT vU) vU"
| exact_and2: "exact_sub M md g vS vT \<Longrightarrow> exact_sub M md g vS vU \<Longrightarrow> exact_sub M md g vS (typ_and vT vU)"
| exact_or11: "exact_sub M md g vT (typ_or vT vU)"
| exact_or12: "exact_sub M md g vU (typ_or vT vU)"
| exact_or2: "exact_sub M md g vS vT \<Longrightarrow> exact_sub M md g vU vT \<Longrightarrow> exact_sub M md g (typ_or vS vU) vT"
| exact_fld: "exact_sub M md g vT1 vT2 \<Longrightarrow> exact_sub M md g vU1 vU2 \<Longrightarrow> exact_sub M md g (typ_rcd (dec_fld va vT2 vU1)) (typ_rcd (dec_fld va vT1 vU2))"
| exact_typ: "(\<forall>vx. exact_sub M md g (open_rec_typ 0 vx vS2) (open_rec_typ 0 vx vS1)) \<Longrightarrow> (\<forall>vx. exact_sub M md g (open_rec_typ 0 vx vT1) (open_rec_typ 0 vx vT2)) \<Longrightarrow> exact_sub M md g (typ_rcd (dec_typ vA vS1 vT1)) (typ_rcd (dec_typ vA vS2 vT2))"
| exact_fun: "(=) (mode_has_fun' md) True \<Longrightarrow> exact_sub M md g vS2 vS1 \<Longrightarrow> (\<forall>vx. ((vx |\<notin>| vL) \<longrightarrow> subtyp md (ctx_push g vx v_par vS2) objctx_empty [] (open_rec_typ 0 vx vT1) (open_rec_typ 0 vx vT2))) \<Longrightarrow> exact_sub M md g (typ_fun vS1 vT1) (typ_fun vS2 vT2)"
| exact_met: "exact_sub M md g vTZ2 vTZ1 \<Longrightarrow> (\<forall>vx. ((vx |\<notin>| vL) \<longrightarrow> subtyp md (ctx_push g vx v_par vTZ2) objctx_empty [] (open_rec_typ 0 vx vTC2) (open_rec_typ 0 vx vTC1))) \<Longrightarrow> ((=) (mode_sef' md) mode_sef_guarantee \<longrightarrow> (typ_indep (avar_b 0) vTC2 \<longrightarrow> typ_indep (avar_b 0) vTC1)) \<Longrightarrow> (\<forall>vx. ((vx |\<notin>| vL) \<longrightarrow> (\<forall>vy. (Not ((=) vy vx) \<longrightarrow> ((vy |\<notin>| vL) \<longrightarrow> subtyp md (ctx_push (ctx_push g vx v_par vTZ2) vy v_recv (open_rec_typ 0 vx vTC2)) objctx_empty [] (open_rec_typ 0 vx (open_rec_typ 1 vy vTR1)) (open_rec_typ 0 vx (open_rec_typ 1 vy vTR2))))))) \<Longrightarrow> exact_sub M md g (typ_rcd (dec_met vm vTC1 vTZ1 vTR1)) (typ_rcd (dec_met vm vTC2 vTZ2 vTR2))"
| exact_typ_and: "exact_sub M md g (typ_and (typ_rcd (dec_typ vA vS1 vT1)) (typ_rcd (dec_typ vA vS2 vT2))) (typ_rcd (dec_typ vA (typ_or vS1 vS2) (typ_and vT1 vT2)))"
| exact_dist: "exact_sub M md g (typ_and vT1 (typ_or vT2 vT3)) (typ_or (typ_and vT1 vT2) (typ_and vT1 vT3))"
| exact_nocap_bnd: "exact_sub M md g typ_nocap (typ_bnd vT)"
| exact_nocap_typ: "exact_sub M md g typ_nocap (typ_rcd (dec_typ (typ_label_normal vA) vT1 vT2))"
| exact_nocap_fld: "exact_sub M md g typ_nocap (typ_rcd (dec_fld va vT1 vT2))"
| exact_nocap_met: "exact_sub M md g typ_nocap (typ_rcd (dec_met va vTC vTZ vTR))"
| exact_nocap_fun: "(=) (mode_has_fun' md) True \<Longrightarrow> exact_sub M md g typ_nocap (typ_fun vTZ vTR)"
| exact_nocap_mut_top_boundless: "(=) (mode_top_nm' md) mode_top_nm_subtype \<Longrightarrow> exact_sub M md g typ_top (typ_or typ_nocap (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) vT1 vT2)))"
| exact_nocap_mut_top_complement: "(=) (mode_top_nm' md) mode_top_nm_complement \<Longrightarrow> exact_sub M md g typ_top (typ_or typ_nocap (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) typ_bot typ_bot)))"
| exact_nocap_mut_bot: "(=) (mode_top_nm' md) mode_top_nm_complement \<Longrightarrow> exact_sub M md g (typ_and typ_nocap (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) typ_bot typ_bot))) typ_bot"
| exact_mut_top: "(=) (mode_mut_top' md) mode_mut_top_subtype \<Longrightarrow> exact_sub M md g typ_top (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) typ_bot typ_top))"
| exact_sel_lower: "M x A = Some T \<Longrightarrow>
    exact_sub M md g (open_rec_typ 0 y T) (typ_sel (avar_f x) A (avar_f y))"
| exact_sel_upper: "M x A = Some T \<Longrightarrow>
    exact_sub M md g (typ_sel (avar_f x) A (avar_f y)) (open_rec_typ 0 y T)"

lemma exact_sub_sound:
  assumes "\<And>x A T. M x A = Some T \<Longrightarrow>
    ty_var md g objctx_empty [] x (typ_rcd (dec_typ A T T))"
    and "exact_sub M md g S U"
  shows "subtyp md g objctx_empty [] S U"
  using assms(2)
  by (induction rule: exact_sub.induct)
     (auto intro: ty_var_subtyp_ty_incap.intros assms(1))


abbreviation mutable_label :: typ_label where
  "mutable_label \<equiv> typ_label_refcap typ_refcap_mutability"

abbreviation mutable_type :: "typ" where
  "mutable_type \<equiv> typ_rcd (dec_typ mutable_label typ_bot typ_bot)"

definition member_bounds where
  "member_bounds M md g S B T \<longleftrightarrow>
    (\<forall>z. exact_sub M md g (open_rec_typ 0 z S) (open_rec_typ 0 z B) \<and>
      exact_sub M md g (open_rec_typ 0 z B) (open_rec_typ 0 z T))"

inductive supports ::
  "exact_members \<Rightarrow> (var \<Rightarrow> typ \<Rightarrow> bool) \<Rightarrow>
   mode \<Rightarrow> ctx \<Rightarrow> var \<Rightarrow> bool \<Rightarrow> typ \<Rightarrow> bool"
   for M P md g x where
  support_top: "supports M P md g x r typ_top"
| support_and: "supports M P md g x r S \<Longrightarrow> supports M P md g x r T \<Longrightarrow>
    supports M P md g x r (typ_and S T)"
| support_or_l: "supports M P md g x r S \<Longrightarrow> supports M P md g x r (typ_or S T)"
| support_or_r: "supports M P md g x r T \<Longrightarrow> supports M P md g x r (typ_or S T)"
| support_rec: "supports M P md g x True (open_rec_typ 0 x T) \<Longrightarrow>
    supports M P md g x False (open_rec_typ 0 x T) \<Longrightarrow>
    supports M P md g x True (typ_bnd T)"
| support_rec_aux: "supports M P md g x False (typ_bnd T)"
| support_select: "M y A = Some B \<Longrightarrow> supports M P md g x r (open_rec_typ 0 z B) \<Longrightarrow>
    supports M P md g x r (typ_sel (avar_f y) A (avar_f z))"
| support_nocap_aux: "mode_top_nm' md = mode_top_nm_subtype \<Longrightarrow>
    supports M P md g x False typ_nocap"
| support_member: "M x (typ_label_normal A) = Some B \<Longrightarrow> member_bounds M md g S B T \<Longrightarrow>
    supports M P md g x True (typ_rcd (dec_typ (typ_label_normal A) S T))"
| support_member_aux: "supports M P md g x False (typ_rcd (dec_typ (typ_label_normal A) S T))"
| support_cap: "mode_has_mutability' md = True \<Longrightarrow> member_bounds M md g S typ_bot T \<Longrightarrow>
    supports M P md g x r (typ_rcd (dec_typ mutable_label S T))"
| support_cap_wide: "mode_top_nm' md = mode_top_nm_subtype \<Longrightarrow>
    supports M P md g x True (typ_rcd (dec_typ mutable_label S T))"
| support_field: "(r \<Longrightarrow> P x (typ_rcd (dec_fld a S T))) \<Longrightarrow>
    supports M P md g x r (typ_rcd (dec_fld a S T))"
| support_method: "(r \<Longrightarrow> P x (typ_rcd (dec_met m C S T))) \<Longrightarrow>
    supports M P md g x r (typ_rcd (dec_met m C S T))"
| support_function: "(r \<Longrightarrow> P x (typ_fun S T)) \<Longrightarrow>
    supports M P md g x r (typ_fun S T)"

inductive_cases support_botE: "supports M P md g x r typ_bot"
inductive_cases support_andE: "supports M P md g x r (typ_and S T)"
inductive_cases support_orE: "supports M P md g x r (typ_or S T)"
inductive_cases support_recE: "supports M P md g x True (typ_bnd T)"
inductive_cases support_nocapE: "supports M P md g x r typ_nocap"
inductive_cases support_selectE: "supports M P md g x r (typ_sel a A b)"
inductive_cases support_memberE: "supports M P md g x r (typ_rcd (dec_typ A S T))"
inductive_cases support_fieldE: "supports M P md g x r (typ_rcd (dec_fld a S T))"
inductive_cases support_methodE: "supports M P md g x r (typ_rcd (dec_met m C S T))"
inductive_cases support_functionE: "supports M P md g x r (typ_fun S T)"

lemma member_bounds_widen:
  assumes "member_bounds M md g S B T"
    and "\<forall>z. exact_sub M md g (open_rec_typ 0 z S') (open_rec_typ 0 z S)"
    and "\<forall>z. exact_sub M md g (open_rec_typ 0 z T) (open_rec_typ 0 z T')"
  shows "member_bounds M md g S' B T'"
  using assms unfolding member_bounds_def by (meson exact_sub.exact_trans)

lemma member_bounds_merge:
  assumes "member_bounds M md g S1 B T1" "member_bounds M md g S2 B T2"
  shows "member_bounds M md g (typ_or S1 S2) B (typ_and T1 T2)"
  using assms unfolding member_bounds_def
  by (auto intro: exact_sub.exact_or2 exact_sub.exact_and2)

lemma bottom_member_bounds:
  "member_bounds M md g typ_bot typ_bot U"
  by (simp add: member_bounds_def exact_sub.exact_bot)

lemma boundless_mutable:
  "mode_top_nm' md = mode_top_nm_subtype \<Longrightarrow> mode_has_mutability' md = True"
  by (cases md) (simp_all add: mode_top_nm'_def mode_has_mutability'_def)

lemma complement_mutable:
  "mode_top_nm' md = mode_top_nm_complement \<Longrightarrow> mode_has_mutability' md = True"
  by (cases md) (simp_all add: mode_top_nm'_def mode_has_mutability'_def)

lemma mut_top_mutable:
  "mode_mut_top' md = mode_mut_top_subtype \<Longrightarrow> mode_has_mutability' md = True"
  by (cases md) (simp_all add: mode_mut_top'_def mode_has_mutability'_def)

inductive head_sub :: "exact_members \<Rightarrow> mode \<Rightarrow> ctx \<Rightarrow> typ \<Rightarrow> typ \<Rightarrow> bool"
  for M md g where
  head_fld: "exact_sub M md g vT1 vT2 \<Longrightarrow> exact_sub M md g vU1 vU2 \<Longrightarrow> head_sub M md g (typ_rcd (dec_fld va vT2 vU1)) (typ_rcd (dec_fld va vT1 vU2))"
| head_fun: "(=) (mode_has_fun' md) True \<Longrightarrow> exact_sub M md g vS2 vS1 \<Longrightarrow> (\<forall>vx. ((vx |\<notin>| vL) \<longrightarrow> subtyp md (ctx_push g vx v_par vS2) objctx_empty [] (open_rec_typ 0 vx vT1) (open_rec_typ 0 vx vT2))) \<Longrightarrow> head_sub M md g (typ_fun vS1 vT1) (typ_fun vS2 vT2)"
| head_met: "exact_sub M md g vTZ2 vTZ1 \<Longrightarrow> (\<forall>vx. ((vx |\<notin>| vL) \<longrightarrow> subtyp md (ctx_push g vx v_par vTZ2) objctx_empty [] (open_rec_typ 0 vx vTC2) (open_rec_typ 0 vx vTC1))) \<Longrightarrow> ((=) (mode_sef' md) mode_sef_guarantee \<longrightarrow> (typ_indep (avar_b 0) vTC2 \<longrightarrow> typ_indep (avar_b 0) vTC1)) \<Longrightarrow> (\<forall>vx. ((vx |\<notin>| vL) \<longrightarrow> (\<forall>vy. (Not ((=) vy vx) \<longrightarrow> ((vy |\<notin>| vL) \<longrightarrow> subtyp md (ctx_push (ctx_push g vx v_par vTZ2) vy v_recv (open_rec_typ 0 vx vTC2)) objctx_empty [] (open_rec_typ 0 vx (open_rec_typ 1 vy vTR1)) (open_rec_typ 0 vx (open_rec_typ 1 vy vTR2))))))) \<Longrightarrow> head_sub M md g (typ_rcd (dec_met vm vTC1 vTZ1 vTR1)) (typ_rcd (dec_met vm vTC2 vTZ2 vTR2))"

definition closed_atoms where
  "closed_atoms M P md g \<longleftrightarrow> (\<forall>x S T. head_sub M md g S T \<longrightarrow> P x S \<longrightarrow> P x T)"

lemma closed_atom_step:
  "closed_atoms M P md g \<Longrightarrow> head_sub M md g S T \<Longrightarrow> P x S \<Longrightarrow> P x T"
  unfolding closed_atoms_def by blast

lemma normal_support_iff:
  "supports M P md g x r (typ_rcd (dec_typ (typ_label_normal A) S T)) \<longleftrightarrow>
   (\<not>r \<or> (\<exists>B. M x (typ_label_normal A) = Some B \<and> member_bounds M md g S B T))"
  by (cases r) (auto elim: support_memberE intro: support_member support_member_aux)

lemma cap_support_iff:
  "supports M P md g x r (typ_rcd (dec_typ mutable_label S T)) \<longleftrightarrow>
    (mode_has_mutability' md = True \<and> member_bounds M md g S typ_bot T) \<or>
    (r \<and> mode_top_nm' md = mode_top_nm_subtype)"
  by (auto elim: support_memberE intro: support_cap support_cap_wide)

lemma exact_sub_preserves_support:
  assumes atoms: "closed_atoms M P md g"
    and derivation: "exact_sub M md g S T"
  shows "supports M P md g x r S \<Longrightarrow> supports M P md g x r T"
  using derivation
proof (induction rule: exact_sub.induct)
  case exact_top
  show ?case by (rule support_top)
next
  case exact_bot
  then show ?case by (elim support_botE)
next
  case exact_refl
  then show ?case .
next
  case exact_trans
  then show ?case by blast
next
  case exact_and11
  then show ?case by (auto elim: support_andE)
next
  case exact_and12
  then show ?case by (auto elim: support_andE)
next
  case exact_and2
  then show ?case by (auto intro: support_and)
next
  case exact_or11
  then show ?case by (rule support_or_l)
next
  case exact_or12
  then show ?case by (rule support_or_r)
next
  case exact_or2
  then show ?case by (auto elim: support_orE)
next
  case (exact_fld S' S T T' a)
  have head: "head_sub M md g (typ_rcd (dec_fld a S T)) (typ_rcd (dec_fld a S' T'))"
    using exact_fld.hyps by (intro head_fld)
  show ?case
  proof (rule support_field)
    assume r
    with exact_fld.prems have "P x (typ_rcd (dec_fld a S T))" by (elim support_fieldE) blast
    then show "P x (typ_rcd (dec_fld a S' T'))" by (rule closed_atom_step[OF atoms head])
  qed
next
  case (exact_fun S' S L T T')
  have head: "head_sub M md g (typ_fun S T) (typ_fun S' T')"
    using exact_fun.hyps by (intro head_fun)
  show ?case
  proof (rule support_function)
    assume r
    with exact_fun.prems have "P x (typ_fun S T)" by (elim support_functionE) blast
    then show "P x (typ_fun S' T')" by (rule closed_atom_step[OF atoms head])
  qed
next
  case (exact_met S' S L C' C T T' m)
  have head: "head_sub M md g (typ_rcd (dec_met m C S T)) (typ_rcd (dec_met m C' S' T'))"
    using exact_met.hyps by (intro head_met)
  show ?case
  proof (rule support_method)
    assume r
    with exact_met.prems have "P x (typ_rcd (dec_met m C S T))" by (elim support_methodE) blast
    then show "P x (typ_rcd (dec_met m C' S' T'))" by (rule closed_atom_step[OF atoms head])
  qed
next
  case (exact_typ S' S T T' A)
  have lower: "\<forall>y. exact_sub M md g (open_rec_typ 0 y S') (open_rec_typ 0 y S)"
    using exact_typ by blast
  have upper: "\<forall>y. exact_sub M md g (open_rec_typ 0 y T) (open_rec_typ 0 y T')"
    using exact_typ by blast
  from exact_typ.prems show ?case
  proof (cases A)
    case (typ_label_normal a)
    then show ?thesis using exact_typ.prems
      by (auto simp: normal_support_iff intro: member_bounds_widen[OF _ lower upper])
  next
    case (typ_label_refcap a)
    moreover have "a = typ_refcap_mutability" by (cases a) simp
    ultimately show ?thesis using exact_typ.prems
      by (auto simp: cap_support_iff intro: member_bounds_widen[OF _ lower upper])
  qed
next
  case (exact_typ_and A S1 T1 S2 T2)
  then show ?case
  proof (cases A)
    case (typ_label_normal a)
    then show ?thesis using exact_typ_and
      by (auto simp: normal_support_iff elim!: support_andE intro: member_bounds_merge; blast intro: member_bounds_merge)
  next
    case (typ_label_refcap a)
    moreover have "a = typ_refcap_mutability" by (cases a) simp
    ultimately show ?thesis using exact_typ_and
      by (auto simp: cap_support_iff elim!: support_andE intro: member_bounds_merge; blast intro: member_bounds_merge)
  qed
next
  case exact_dist
  then show ?case by (auto elim!: support_andE support_orE intro: support_and support_or_l support_or_r)
next
  case exact_nocap_bnd
  then show ?case by (auto elim!: support_nocapE intro: support_rec_aux)
next
  case exact_nocap_typ
  then show ?case by (auto elim!: support_nocapE intro: support_member_aux)
next
  case exact_nocap_fld
  then show ?case by (auto elim!: support_nocapE intro: support_field)
next
  case exact_nocap_met
  then show ?case by (auto elim!: support_nocapE intro: support_method)
next
  case exact_nocap_fun
  then show ?case by (auto elim!: support_nocapE intro: support_function)
next
  case exact_nocap_mut_top_boundless
  then show ?case by (cases r) (auto intro: support_or_l support_or_r support_cap_wide support_nocap_aux)
next
  case exact_nocap_mut_top_complement
  have "mode_has_mutability' md = True"
    by (rule complement_mutable[OF exact_nocap_mut_top_complement.hyps])
  then show ?case by (intro support_or_r support_cap bottom_member_bounds)
next
  case exact_nocap_mut_bot
  then show ?case by (auto elim!: support_andE support_nocapE)
next
  case exact_mut_top
  have "mode_has_mutability' md = True" by (rule mut_top_mutable[OF exact_mut_top.hyps])
  then show ?case by (intro support_cap bottom_member_bounds)
next
  case exact_sel_lower
  then show ?case by (auto intro: support_select)
next
  case exact_sel_upper
  then show ?case by (auto elim: support_selectE)
qed

definition exact_context where
  "exact_context M P md g \<longleftrightarrow>
    closed_atoms M P md g \<and>
    (\<forall>x T. ctx_binds x T g \<longrightarrow>
      (\<forall>r. supports M P md g x r T) \<and>
      (mode_has_mutability' md = True \<longrightarrow> M x mutable_label = Some typ_bot))"

lemma supported_member:
  assumes well_formed: "exact_context M P md g"
    and variable: "ty_var md g go e x T0"
    and both: "\<And>r. supports M P md g x r (typ_rcd (dec_typ A S T))"
  obtains B where "M x A = Some B" "member_bounds M md g S B T"
proof (cases A)
  case (typ_label_normal a)
  then show thesis using both[of True] that by (auto elim: support_memberE)
next
  case (typ_label_refcap a)
  have A: "A = mutable_label" using typ_label_refcap by (cases a) auto
  obtain U where "ctx_binds x U g" using variable_typing_has_binding[OF variable] by blast
  then have "mode_has_mutability' md = True \<Longrightarrow> M x A = Some typ_bot"
    using well_formed A unfolding exact_context_def by blast
  with both[of False] A that show thesis by (auto elim: support_memberE)
qed

lemma exact_select_lower:
  "M x A = Some B \<Longrightarrow> member_bounds M md g S B T \<Longrightarrow>
   exact_sub M md g (open_rec_typ 0 y S) (typ_sel (avar_f x) A (avar_f y))"
  unfolding member_bounds_def by (meson exact_sub.exact_trans exact_sub.exact_sel_lower)

lemma exact_select_upper:
  "M x A = Some B \<Longrightarrow> member_bounds M md g S B T \<Longrightarrow>
   exact_sub M md g (typ_sel (avar_f x) A (avar_f y)) (open_rec_typ 0 y T)"
  unfolding member_bounds_def by (meson exact_sub.exact_trans exact_sub.exact_sel_upper)

lemma support_unbox:
  assumes "\<forall>s. supports M P md g x s (typ_bnd T)"
  shows "supports M P md g x r (open_rec_typ 0 x T)"
proof -
  from assms have "supports M P md g x True (typ_bnd T)" by blast
  then have "supports M P md g x True (open_rec_typ 0 x T)"
    "supports M P md g x False (open_rec_typ 0 x T)"
    by (auto elim: support_recE)
  then show ?thesis by (cases r) auto
qed

lemma support_subsumption:
  assumes "exact_context M P md g" "exact_sub M md g S T"
    "\<forall>r. supports M P md g x r S"
  shows "supports M P md g x r T"
proof -
  from assms(1) have "closed_atoms M P md g" unfolding exact_context_def by blast
  from exact_sub_preserves_support[OF this assms(2)] assms(3) show ?thesis by blast
qed

lemma exact_context_binding:
  "exact_context M P md g \<Longrightarrow> ctx_binds x T g \<Longrightarrow> supports M P md g x r T"
  unfolding exact_context_def by blast

lemma support_box:
  "(\<forall>r. supports M P md g x r (open_rec_typ 0 x T)) \<Longrightarrow>
    supports M P md g x r (typ_bnd T)"
  by (cases r) (auto intro: support_rec support_rec_aux)

lemma normalize_selection_lower:
  assumes G: "exact_context M P md g"
    and v: "ty_var md g go e x (typ_rcd (dec_typ A S T))"
    and both: "\<forall>r. supports M P md g x r (typ_rcd (dec_typ A S T))"
  shows "exact_sub M md g (open_rec_typ 0 y S) (typ_sel (avar_f x) A (avar_f y))"
proof -
  obtain B where "M x A = Some B" "member_bounds M md g S B T"
    using supported_member[OF G v] both by blast
  then show ?thesis by (rule exact_select_lower)
qed

lemma normalize_selection_upper:
  assumes G: "exact_context M P md g"
    and v: "ty_var md g go e x (typ_rcd (dec_typ A S T))"
    and both: "\<forall>r. supports M P md g x r (typ_rcd (dec_typ A S T))"
  shows "exact_sub M md g (typ_sel (avar_f x) A (avar_f y)) (open_rec_typ 0 y T)"
proof -
  obtain B where "M x A = Some B" "member_bounds M md g S B T"
    using supported_member[OF G v] both by blast
  then show ?thesis by (rule exact_select_upper)
qed

lemma normalize_typing_joint:
  "(ty_var md g go e x T \<longrightarrow> e = [] \<longrightarrow> exact_context M P md g \<longrightarrow>
    (\<forall>r. supports M P md g x r T)) \<and>
   (subtyp md g go e S T \<longrightarrow> e = [] \<longrightarrow> exact_context M P md g \<longrightarrow>
    exact_sub M md g S T) \<and>
   (ty_incap md g go e S T \<longrightarrow> True)"
  apply (rule ty_var_subtyp_ty_incap.induct)
  subgoal by (intro allI impI, rule exact_context_binding; assumption)
  subgoal by (intro allI impI, rule support_box; blast)
  subgoal by (intro allI impI, rule support_unbox; blast)
  subgoal by (intro allI impI, rule support_and; blast)
  subgoal for md g e x S T by (intro allI impI, rule support_subsumption[where S=S]; blast)
  subgoal by (intro allI impI, rule support_cap; (assumption | rule bottom_member_bounds))
  subgoal by (intro impI, rule exact_sub.exact_top)
  subgoal by (intro impI, rule exact_sub.exact_bot)
  subgoal by (intro impI, rule exact_sub.exact_refl)
  subgoal for md g e S T U by (intro impI, rule exact_sub.exact_trans[where vT=T]; blast)
  subgoal by (intro impI, rule exact_sub.exact_and11)
  subgoal by (intro impI, rule exact_sub.exact_and12)
  subgoal by (intro impI, rule exact_sub.exact_and2; blast)
  subgoal by (intro impI, rule exact_sub.exact_or11)
  subgoal by (intro impI, rule exact_sub.exact_or12)
  subgoal by (intro impI, rule exact_sub.exact_or2; blast)
  subgoal by (intro impI, rule exact_sub.exact_fld; blast)
  subgoal by (intro impI, rule exact_sub.exact_typ; blast)
  subgoal by (intro impI, rule normalize_selection_lower; blast)
  subgoal by (intro impI, rule normalize_selection_upper; blast)
  subgoal by (auto intro: exact_sub.exact_fun)
  subgoal by (auto intro: exact_sub.exact_met)
  subgoal by (metis empty_env_equal_types exact_sub.exact_refl)
  subgoal by (intro impI, rule exact_sub.exact_typ_and)
  subgoal by (intro impI, rule exact_sub.exact_dist)
  subgoal by (intro impI, rule exact_sub.exact_nocap_bnd)
  subgoal by (intro impI, rule exact_sub.exact_nocap_typ)
  subgoal by (intro impI, rule exact_sub.exact_nocap_fld)
  subgoal by (intro impI, rule exact_sub.exact_nocap_met)
  subgoal by (intro impI, rule exact_sub.exact_nocap_fun, assumption)
  subgoal by (intro impI, rule exact_sub.exact_nocap_mut_top_boundless, assumption)
  subgoal by (intro impI, rule exact_sub.exact_nocap_mut_top_complement, assumption)
  subgoal by (intro impI, rule exact_sub.exact_nocap_mut_bot, assumption)
  subgoal by (intro impI, rule exact_sub.exact_mut_top, assumption)
  by simp_all

lemmas normalize_typing =
  normalize_typing_joint[THEN conjunct1, rule_format]
  normalize_typing_joint[THEN conjunct2, THEN conjunct1, rule_format]

definition more_bindings where
  "more_bindings g h \<longleftrightarrow> (\<forall>x T. ctx_binds x T g \<longrightarrow> ctx_binds x T h)"

definition more_visible where
  "more_visible g h \<longleftrightarrow> (\<forall>x. ctx_vis g x \<longrightarrow> ctx_vis h x)"

inductive_cases lookup_pushE: "ctx_binds x T (ctx_push g w k U)"
inductive_cases lookup_hideE: "ctx_binds x T (ctx_hide g)"
inductive_cases visible_pushE: "ctx_vis (ctx_push g w k U) x"
inductive_cases visible_hideE: "ctx_vis (ctx_hide g) x"

lemma more_bindings_push:
  "more_bindings g h \<Longrightarrow> more_bindings (ctx_push g x k T) (ctx_push h x k T)"
  unfolding more_bindings_def by (auto elim!: lookup_pushE intro: ctx_binds.intros)

lemma more_bindings_hide:
  "more_bindings g (ctx_hide g)"
  unfolding more_bindings_def by (auto intro: ctx_binds.intros)

lemma more_bindings_hide_mono:
  "more_bindings g h \<Longrightarrow> more_bindings (ctx_hide g) (ctx_hide h)"
  unfolding more_bindings_def by (auto elim!: lookup_hideE intro: ctx_binds.intros)

lemma more_visible_push:
  "more_visible g h \<Longrightarrow> more_visible (ctx_push g x k T) (ctx_push h x k T)"
  unfolding more_visible_def by (auto elim!: visible_pushE intro: ctx_vis.intros)

lemma more_visible_hide:
  "more_visible (ctx_hide g) (ctx_hide h)"
  unfolding more_visible_def by (auto elim!: visible_hideE)

lemma weakening_var_joint:
  "(ty_var md g go e x T \<longrightarrow> (\<forall>h. more_bindings g h \<longrightarrow> ty_var md h go e x T)) \<and>
   (subtyp md g go e S U \<longrightarrow> (\<forall>h. more_bindings g h \<longrightarrow> subtyp md h go e S U)) \<and>
   (ty_incap md g go e A B \<longrightarrow> (\<forall>h. more_bindings g h \<longrightarrow> ty_incap md h go e A B))"
  apply (rule ty_var_subtyp_ty_incap.induct)
  subgoal by (meson more_bindings_def ty_var_var)
  subgoal by (meson ty_rec_intro)
  subgoal by (meson ty_rec_elim)
  subgoal by (meson ty_var_and)
  subgoal for md g e x T U by (intro allI impI, rule ty_var_sub[where vT=T]; blast)
  subgoal by (meson ty_var_mut_top)
  subgoal by (auto intro: subtyp_top)
  subgoal by (auto intro: subtyp_bot)
  subgoal by (auto intro: subtyp_refl)
  subgoal for md g e S T U by (intro allI impI, rule subtyp_trans[where vT=T]; blast)
  subgoal by (auto intro: subtyp_and11)
  subgoal by (auto intro: subtyp_and12)
  subgoal by (meson subtyp_and2)
  subgoal by (auto intro: subtyp_or11)
  subgoal by (auto intro: subtyp_or12)
  subgoal by (meson subtyp_or2)
  subgoal by (meson subtyp_fld)
  subgoal by (meson subtyp_typ)
  subgoal by (meson subtyp_sel2)
  subgoal by (meson subtyp_sel1)

  subgoal premises prems for md g e S2 S1 L T1 T2
  proof (intro allI impI)
    fix h
    assume ext: "more_bindings g h"
    have arg: "subtyp md h objctx_empty e S2 S1" using prems ext by blast
    have body: "\<forall>x. x |\<notin>| L \<longrightarrow> subtyp md (ctx_push h x v_par S2) objctx_empty e
      (open_rec_typ 0 x T1) (open_rec_typ 0 x T2)"
      using prems ext by (fastforce intro: more_bindings_push)
    show "subtyp md h objctx_empty e (typ_fun S1 T1) (typ_fun S2 T2)"
      using prems(1) arg body by (rule subtyp_fun)
  qed

  subgoal premises prems for md g e S2 S1 L C2 C1 T1 T2 m
  proof (intro allI impI)
    fix h
    assume ext: "more_bindings g h"
    have arg: "subtyp md h objctx_empty e S2 S1" using prems ext by blast
    have recv: "\<forall>x. x |\<notin>| L \<longrightarrow> subtyp md (ctx_push h x v_par S2) objctx_empty e
      (open_rec_typ 0 x C2) (open_rec_typ 0 x C1)"
      using prems ext by (fastforce intro: more_bindings_push)
    have ret: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>y. y \<noteq> x \<longrightarrow> y |\<notin>| L \<longrightarrow>
      subtyp md (ctx_push (ctx_push h x v_par S2) y v_recv (open_rec_typ 0 x C2)) objctx_empty e
        (open_rec_typ 0 x (open_rec_typ 1 y T1)) (open_rec_typ 0 x (open_rec_typ 1 y T2)))"
      using prems ext by (fastforce intro: more_bindings_push)
    show "subtyp md h objctx_empty e (typ_rcd (dec_met m C1 S1 T1)) (typ_rcd (dec_met m C2 S2 T2))"
      using arg recv prems(4) ret by (rule subtyp_met)
  qed
  subgoal by (auto intro: subtyp_tyq)
  subgoal by (auto intro: subtyp_typ_and)
  subgoal by (auto intro: subtyp_dist)
  subgoal by (auto intro: subtyp_nocap_bnd)
  subgoal by (auto intro: subtyp_nocap_typ)
  subgoal by (auto intro: subtyp_nocap_fld)
  subgoal by (auto intro: subtyp_nocap_met)
  subgoal by (auto intro: subtyp_nocap_fun)
  subgoal by (auto intro: subtyp_nocap_mut_top_boundless)
  subgoal by (auto intro: subtyp_nocap_mut_top_complement)
  subgoal by (auto intro: subtyp_nocap_mut_bot)
  subgoal by (auto intro: subtyp_mut_top)
  subgoal by (auto intro: ty_incap_top)
  subgoal by (auto intro: ty_incap_bot)
  subgoal by (auto intro: ty_incap_typ)
  subgoal by (auto intro: ty_incap_cap)
  subgoal by (auto intro: ty_incap_met)
  subgoal by (auto intro: ty_incap_fld)
  subgoal by (meson ty_incap_sel)
  subgoal by (auto intro: ty_incap_rec)
  subgoal by (meson ty_incap_and)
  subgoal by (meson ty_incap_or)
  subgoal by (auto intro: ty_incap_fun)
  subgoal by (meson ty_incap_nocap)
  done

lemmas weakening_var = weakening_var_joint[THEN conjunct1, rule_format]
lemmas weakening_sub = weakening_var_joint[THEN conjunct2, THEN conjunct1, rule_format]
lemmas weakening_incap = weakening_var_joint[THEN conjunct2, THEN conjunct2, rule_format]

fun context_names where
  "context_names ctx_empty = {||}"
| "context_names (ctx_push g x k T) = {|x|} |\<union>| fv_typ T |\<union>| context_names g"
| "context_names (ctx_stop g) = {||}"
| "context_names (ctx_hide g) = context_names g"

lemma lookup_context_names:
  "ctx_binds x T g \<Longrightarrow> x |\<in>| context_names g \<and> fv_typ T |\<subseteq>| context_names g"
  by (induction rule: ctx_binds.induct) auto

lemma visible_context_names:
  "ctx_vis g x \<Longrightarrow> x |\<in>| context_names g"
  by (induction rule: ctx_vis.induct) auto

definition typing_map where
  "typing_map md r g h \<longleftrightarrow>
    (\<forall>x T. ctx_binds x T g \<longrightarrow> ty_var md h objctx_empty [] (r x) (rename_typ r T)) \<and>
    (\<forall>x. ctx_vis g x \<longrightarrow> ctx_vis h (r x))"

definition fresh_for_map where
  "fresh_for_map r h x \<longleftrightarrow> r x = x \<and> (\<forall>y. r y = x \<longrightarrow> y = x) \<and>
    (\<forall>T. \<not>ctx_binds x T h) \<and> \<not>ctx_vis h x"

lemma fresh_for_map_push:
  "fresh_for_map r h x \<Longrightarrow> x \<noteq> z \<Longrightarrow> fresh_for_map r (ctx_push h z k T) x"
  unfolding fresh_for_map_def by (auto elim!: lookup_pushE visible_pushE)

lemma fresh_for_map_hide:
  "fresh_for_map r h x \<Longrightarrow> fresh_for_map r (ctx_hide h) x"
  unfolding fresh_for_map_def by (auto elim!: lookup_hideE visible_hideE)

lemma fresh_binding_includes:
  "(\<And>T. \<not>ctx_binds x T h) \<Longrightarrow> more_bindings h (ctx_push h x k U)"
  unfolding more_bindings_def by (metis ctx_binds.intros(2))

lemma typing_map_push:
  assumes maps: "typing_map md r g h" and fresh: "fresh_for_map r h x"
  shows "typing_map md r (ctx_push g x k T) (ctx_push h x k (rename_typ r T))"
proof -
  have more: "more_bindings h (ctx_push h x k (rename_typ r T))"
    using fresh unfolding fresh_for_map_def by (blast intro: fresh_binding_includes)
  show ?thesis using maps fresh
    unfolding typing_map_def fresh_for_map_def
    by (auto elim!: lookup_pushE visible_pushE intro: ty_var_var ctx_binds.intros ctx_vis.intros
        weakening_var[OF _ more] ty_var_var[OF ctx_binds.intros(1)])
qed

lemma typing_map_hide:
  "typing_map md r g h \<Longrightarrow> typing_map md r (ctx_hide g) (ctx_hide h)"
  unfolding typing_map_def
  by (auto elim!: lookup_hideE visible_hideE intro: weakening_var more_bindings_hide)

definition map_exclusions where
  "map_exclusions r h =
    Abs_fset ({x. r x \<noteq> x} \<union> (image r {x. r x \<noteq> x})) |\<union>| context_names h"

lemma fresh_for_map_outside:
  assumes finite: "finite {x. r x \<noteq> x}" and x: "x |\<notin>| map_exclusions r h"
  shows "fresh_for_map r h x"
proof -
  have fin: "finite ({x. r x \<noteq> x} \<union> (image r {x. r x \<noteq> x}))" using finite by simp
  from x have "x \<notin> {x. r x \<noteq> x} \<union> (image r {x. r x \<noteq> x})"
    "x |\<notin>| context_names h"
    unfolding map_exclusions_def using Abs_fset_inverse[of "_ :: var set"] fin by auto
  then show ?thesis unfolding fresh_for_map_def
    using lookup_context_names visible_context_names by (auto; blast)
qed

lemma fresh_for_map_fixed: "fresh_for_map r h x \<Longrightarrow> r x = x"
  by (simp add: fresh_for_map_def)

inductive_simps indep_bound_cases:
  "typ_indep (avar_b k) typ_top"
  "typ_indep (avar_b k) typ_bot"
  "typ_indep (avar_b k) typ_nocap"
  "typ_indep (avar_b k) (typ_rcd (dec_typ A S T))"
  "typ_indep (avar_b k) (typ_rcd (dec_fld a S T))"
  "typ_indep (avar_b k) (typ_rcd (dec_met m C S T))"
  "typ_indep (avar_b k) (typ_and S T)"
  "typ_indep (avar_b k) (typ_or S T)"
  "typ_indep (avar_b k) (typ_fun S T)"
  "typ_indep (avar_b k) (typ_bnd T)"
  "typ_indep (avar_b k) (typ_sel a A b)"

lemma rename_avar_bound_iff [simp]:
  "(rename_avar r a = avar_b k) = (a = avar_b k)"
  "(avar_b k = rename_avar r a) = (avar_b k = a)"
  by (cases a; simp)+

lemma rename_bound_indep:
  "(\<forall>k. typ_indep (avar_b k) (rename_typ r T) = typ_indep (avar_b k) T) \<and>
   (\<forall>k. typ_indep (avar_b k) (typ_rcd (rename_dec r D)) = typ_indep (avar_b k) (typ_rcd D))"
  by (rule typ_dec.induct) (auto simp: indep_bound_cases elim: typ_nulary.cases)

lemmas rename_indep [simp] = rename_bound_indep[THEN conjunct1, rule_format]

lemma rename_nulary:
  "typ_nulary T \<Longrightarrow> typ_nulary (rename_typ r T)"
  by (erule typ_nulary.cases) (auto intro: typ_nulary.intros)

lemma size_open_typ_joint:
  "(\<forall>k x. size (open_rec_typ k x T) = size T) \<and>
   (\<forall>k x. size (open_rec_dec k x D) = size D)"
  by (rule typ_dec.induct) auto

lemmas size_open_typ [simp] = size_open_typ_joint[THEN conjunct1, rule_format]

lemma exact_field_support:
  assumes "exact_context M P md g" "ty_var md g objctx_empty [] x (typ_rcd (dec_fld a S T))"
  shows "P x (typ_rcd (dec_fld a S T))"
proof -
  have "supports M P md g x True (typ_rcd (dec_fld a S T))"
    by (rule normalize_typing(1)[OF assms(2) refl assms(1)])
  then show ?thesis by (auto elim: support_fieldE)
qed

lemma exact_method_support:
  assumes "exact_context M P md g" "ty_var md g objctx_empty [] x (typ_rcd (dec_met m C S T))"
  shows "P x (typ_rcd (dec_met m C S T))"
proof -
  have "supports M P md g x True (typ_rcd (dec_met m C S T))"
    by (rule normalize_typing(1)[OF assms(2) refl assms(1)])
  then show ?thesis by (auto elim: support_methodE)
qed

lemma exact_function_support:
  assumes "exact_context M P md g" "ty_var md g objctx_empty [] x (typ_fun S T)"
  shows "P x (typ_fun S T)"
proof -
  have "supports M P md g x True (typ_fun S T)"
    by (rule normalize_typing(1)[OF assms(2) refl assms(1)])
  then show ?thesis by (auto elim: support_functionE)
qed


fun dec_name where
  "dec_name (dec_typ A S T) = label_typ A"
| "dec_name (dec_fld a S T) = label_fld a"
| "dec_name (dec_met m C S T) = label_met m"

fun declarations_of :: "typ \<Rightarrow> dec list" where
  "declarations_of (typ_rcd D) = [D]"
| "declarations_of (typ_and S T) = declarations_of S @ declarations_of T"
| "declarations_of _ = []"

fun declaration_tree :: "typ \<Rightarrow> bool" where
  "declaration_tree (typ_rcd D) = True"
| "declaration_tree (typ_and S T) = (declaration_tree S \<and> declaration_tree T)"
| "declaration_tree _ = False"

lemma type_definition_name:
  "ty_def md g go e d D \<Longrightarrow> def_label d = dec_name D"
  by (erule ty_def.cases) auto

lemma defs_has_append:
  "defs_has ds d \<Longrightarrow> def_label d \<noteq> def_label d' \<Longrightarrow> defs_has (defs_cons ds d') d"
  by (simp add: defs_has_def)

lemma defs_has_append_last:
  "defs_has (defs_cons ds d) d"
  by (simp add: defs_has_def)

lemma has_lacks_name:
  "defs_has ds d \<Longrightarrow> defs_hasnt ds A \<Longrightarrow> def_label d \<noteq> A"
  by (auto simp: defs_has_def defs_hasnt_def)

lemma typed_defs_view:
  "ty_defs md g go e (defs_cons ds d) T \<Longrightarrow>
   \<exists>D. ty_def md g go e d D \<and>
     ((ds = defs_nil \<and> T = typ_rcd D) \<or>
      (\<exists>S. ty_defs md g go e ds S \<and> defs_hasnt ds (def_label d) \<and> T = typ_and S (typ_rcd D)))"
  by (erule ty_defs.cases) auto

lemma typed_defs_shape:
  assumes "ty_defs md g go e ds T"
  shows "declaration_tree T \<and>
    (\<forall>D \<in> set (declarations_of T). \<exists>d. defs_has ds d \<and> ty_def md g go e d D) \<and>
    distinct (map dec_name (declarations_of T))"
  using assms
proof (induction ds arbitrary: T rule: measure_induct_rule[where f=size])
  case (less whole)
  show ?case
  proof (cases whole)
    case defs_nil
    with less.prems show ?thesis by (auto elim: ty_defs.cases)
  next
    case (defs_cons ds d)
    have td: "ty_defs md g go e (defs_cons ds d) T"
      using less.prems defs_cons by simp
    from typed_defs_view[OF td] obtain D where d: "ty_def md g go e d D"
      and form: "(ds = defs_nil \<and> T = typ_rcd D) \<or>
        (\<exists>S. ty_defs md g go e ds S \<and> defs_hasnt ds (def_label d) \<and> T = typ_and S (typ_rcd D))"
      by blast
    have label: "def_label d = dec_name D" by (rule type_definition_name[OF d])
    from form show ?thesis
    proof
      assume "ds = defs_nil \<and> T = typ_rcd D"
      then show ?thesis using d defs_cons by (auto intro: defs_has_append_last)
    next
      assume "\<exists>S. ty_defs md g go e ds S \<and> defs_hasnt ds (def_label d) \<and> T = typ_and S (typ_rcd D)"
      then obtain S where S: "ty_defs md g go e ds S" "defs_hasnt ds (def_label d)" "T = typ_and S (typ_rcd D)"
        by blast
      have small: "size ds < size whole" using defs_cons by simp
      from less.IH[OF small S(1)] have tree: "declaration_tree S" and
        lookup: "\<forall>E\<in>set (declarations_of S). \<exists>d'. defs_has ds d' \<and> ty_def md g go e d' E" and
        unique: "distinct (map dec_name (declarations_of S))" by simp_all
      have found: "\<forall>E\<in>set (declarations_of S). \<exists>d'. defs_has (defs_cons ds d) d' \<and> ty_def md g go e d' E"
        and notin: "dec_name D \<notin> image dec_name (set (declarations_of S))"
      proof -
        have step: "\<And>E. E \<in> set (declarations_of S) \<Longrightarrow>
          dec_name E \<noteq> dec_name D \<and> (\<exists>d'. defs_has (defs_cons ds d) d' \<and> ty_def md g go e d' E)"
        proof -
          fix E
          assume E: "E \<in> set (declarations_of S)"
          from lookup E obtain d' where hit: "defs_has ds d'" and typed: "ty_def md g go e d' E" by blast
          have neq: "def_label d' \<noteq> def_label d" by (rule has_lacks_name[OF hit S(2)])
          show "dec_name E \<noteq> dec_name D \<and> (\<exists>d'. defs_has (defs_cons ds d) d' \<and> ty_def md g go e d' E)"
          proof
            show "dec_name E \<noteq> dec_name D" using neq label type_definition_name[OF typed] by simp
            show "\<exists>d'. defs_has (defs_cons ds d) d' \<and> ty_def md g go e d' E"
              using defs_has_append[OF hit neq] typed by (intro exI[of _ d'] conjI)
          qed
        qed
        show "\<forall>E\<in>set (declarations_of S). \<exists>d'. defs_has (defs_cons ds d) d' \<and> ty_def md g go e d' E"
          by (intro ballI, rule step[THEN conjunct2])
        show "dec_name D \<notin> image dec_name (set (declarations_of S))"
        proof
          assume "dec_name D \<in> image dec_name (set (declarations_of S))"
          then obtain E where "E \<in> set (declarations_of S)" "dec_name D = dec_name E" by (elim imageE) simp
          from step[OF this(1), THEN conjunct1] this(2) show False by simp
        qed
      qed
      have last: "\<exists>d'. defs_has (defs_cons ds d) d' \<and> ty_def md g go e d' D"
        using defs_has_append_last[of ds d] d by blast
      show ?thesis using tree unique found last notin S(3) defs_cons by simp
    qed
  qed
qed

lemma declaration_projection:
  "D \<in> set (declarations_of T) \<Longrightarrow> subtyp md g objctx_empty e T (typ_rcd D)"
proof (induction T)
  case (typ_and S T)
  then show ?case
    by (auto intro: subtyp_trans[OF subtyp_and11] subtyp_trans[OF subtyp_and12])
qed (auto intro: subtyp_refl)

lemma supports_declaration_tree:
  "declaration_tree T \<Longrightarrow> (\<And>D. D \<in> set (declarations_of T) \<Longrightarrow>
     supports M P md g x r (typ_rcd D)) \<Longrightarrow> supports M P md g x r T"
  by (induction T) (auto intro: support_and)

lemma member_declaration_unique:
  "distinct (map dec_name ds) \<Longrightarrow> D \<in> set ds \<Longrightarrow> E \<in> set ds \<Longrightarrow>
    dec_name D = dec_name E \<Longrightarrow> D = E"
  by (meson distinct_map inj_onD)


datatype stored_type = stored_obj "typ" | stored_fun "typ" "typ"

fun stored_as where
  "stored_as md (stored_obj T) = objlit_type md T"
| "stored_as md (stored_fun S T) = typ_fun S T"

fun store_context where
  "store_context md [] = ctx_empty"
| "store_context md ((x,K)#ts) = ctx_push (store_context md ts) x v_loc (stored_as md K)"

lemma no_lookup_empty [simp]: "\<not>ctx_binds x T ctx_empty"
  by (auto elim: ctx_binds.cases)

lemma not_visible_empty [simp]: "\<not>ctx_vis ctx_empty x"
  by (auto elim: ctx_vis.cases)

lemma lookup_push_iff:
  "ctx_binds x T (ctx_push g w k U) \<longleftrightarrow> (if x=w then T=U else ctx_binds x T g)"
  by (auto elim: lookup_pushE intro: ctx_binds.intros)

lemma visible_push_iff:
  "ctx_vis (ctx_push g w k U) x \<longleftrightarrow> (if x=w then True else ctx_vis g x)"
  by (auto elim: visible_pushE intro: ctx_vis.intros)

lemma store_context_lookup:
  "ctx_binds x T (store_context md ts) \<longleftrightarrow> (\<exists>K. binds x K ts \<and> T = stored_as md K)"
proof (induction ts)
  case Nil
  then show ?case by (simp add: binds_def)
next
  case (Cons p ts)
  obtain w K where p: "p=(w,K)" by (cases p) auto
  show ?case using Cons.IH by (cases "x=w") (simp_all add: p lookup_push_iff binds_def)
qed

lemma store_context_visible:
  "ctx_vis (store_context md ts) x \<longleftrightarrow> (\<exists>K. binds x K ts)"
proof (induction ts)
  case Nil
  then show ?case by (simp add: binds_def)
next
  case (Cons p ts)
  obtain w K where p: "p=(w,K)" by (cases p) auto
  show ?case using Cons.IH by (cases "x=w") (simp_all add: p visible_push_iff binds_def)
qed

lemma store_typed_visible:
  "ty_var md (store_context md ts) objctx_empty [] x T \<Longrightarrow> ctx_vis (store_context md ts) x"
  using variable_typing_has_binding store_context_lookup store_context_visible by metis

lemma store_ctx_bound:
  "binds x K ts \<Longrightarrow> ty_var md (store_context md ts) objctx_empty [] x (stored_as md K)"
  by (meson store_context_lookup ty_var_var)

lemma stored_obj_open:
  assumes "binds x (stored_obj T) ts" "typ_indep (avar_b 0) T"
  shows "ty_var md (store_context md ts) objctx_empty [] x (open_rec_typ 0 x T)"
proof -
  have "ty_var md (store_context md ts) objctx_empty [] x (typ_bnd T)"
    using store_ctx_bound[OF assms(1), of md] by (cases "mode_objlit_refcaps' md") (auto intro: ty_var_sub[OF _ subtyp_and11])
  then show ?thesis using assms(2) by (rule ty_rec_elim)
qed

lemma mutable_obj_type:
  "mode_has_mutability' md = True \<Longrightarrow> objlit_type md T = typ_and (typ_bnd T) mutable_type"
  by (cases md) (simp_all add: mode_has_mutability'_def mode_objlit_refcaps'_def)

lemma stored_obj_mutable:
  "binds x (stored_obj T) ts \<Longrightarrow> mode_has_mutability' md = True \<Longrightarrow>
    ty_var md (store_context md ts) objctx_empty [] x mutable_type"
  using store_ctx_bound[of x "stored_obj T" ts md]
  by (auto simp: mutable_obj_type intro: ty_var_sub[OF _ subtyp_and12])

fun stored_correct where
  "stored_correct md g x (stored_obj T) (item_obj ds) =
    (typ_indep (avar_b 0) T \<and> ty_defs md g (objctx_heap x T) [] ds (open_rec_typ 0 x T))"
| "stored_correct md g x (stored_fun S T) (item_fun b) =
    (mode_has_fun' md = True \<and> (\<exists>L. \<forall>z. z |\<notin>| L \<longrightarrow>
      ty_trm md (ctx_push g z v_par S) objctx_empty [] (open_rec_trm 0 z b) (open_rec_typ 0 z T)))"
| "stored_correct md g x K i = False"

definition well_stored where
  "well_stored md h ts \<longleftrightarrow>
    distinct (map fst h) \<and> distinct (map fst ts) \<and>
    (\<forall>x K. binds x K ts \<longrightarrow> (\<exists>i. binds x i h \<and> stored_correct md (store_context md ts) x K i))"

lemma store_lookup:
  "well_stored md h ts \<Longrightarrow> binds x K ts \<Longrightarrow> \<exists>i. binds x i h \<and> stored_correct md (store_context md ts) x K i"
  unfolding well_stored_def by blast

definition member_at where
  "member_at md ts x A =
    (case map_of ts x of None \<Rightarrow> None | Some K \<Rightarrow>
      (case K of stored_fun S T \<Rightarrow> None | stored_obj T \<Rightarrow>
        (if A = mutable_label then (if mode_has_mutability' md then Some typ_bot else None)
         else case List.find (\<lambda>D. dec_name D = label_typ A) (declarations_of (open_rec_typ 0 x T)) of
           Some (dec_typ B S U) \<Rightarrow> Some S | _ \<Rightarrow> None)))"

lemma declaration_find:
  assumes "D \<in> set ds" "distinct (map dec_name ds)"
  shows "List.find (\<lambda>E. dec_name E = dec_name D) ds = Some D"
  using assms
proof (induction ds)
  case Nil
  then show ?case by simp
next
  case (Cons E ds)
  show ?case
  proof (cases "dec_name E = dec_name D")
    case True
    then have "E = D" using Cons.prems by (intro member_declaration_unique[where ds="E#ds"]) auto
    then show ?thesis by simp
  next
    case False
    then have "D \<in> set ds" using Cons.prems by auto
    then show ?thesis using False Cons by simp
  qed
qed

lemma stored_normal_member:
  assumes lookup: "binds x (stored_obj T) ts"
    and d: "dec_typ (typ_label_normal A) S S \<in> set (declarations_of (open_rec_typ 0 x T))"
    and distinct: "distinct (map dec_name (declarations_of (open_rec_typ 0 x T)))"
  shows "member_at md ts x (typ_label_normal A) = Some S"
  using lookup declaration_find[OF d distinct] by (simp add: member_at_def binds_def)

lemma find_result:
  "List.find P xs = Some x \<Longrightarrow> x \<in> set xs \<and> P x"
  by (induction xs) (auto split: if_splits)

lemma stored_exact_member:
  assumes ok: "well_stored md h ts" and mem: "member_at md ts x A = Some S"
  shows "ty_var md (store_context md ts) objctx_empty [] x (typ_rcd (dec_typ A S S))"
proof -
  obtain T where x: "binds x (stored_obj T) ts"
    using mem by (auto simp: member_at_def binds_def split: option.splits stored_type.splits dec.splits if_splits)
  let ?U = "open_rec_typ 0 x T"
  obtain i where i: "stored_correct md (store_context md ts) x (stored_obj T) i"
    using store_lookup[OF ok x] by blast
  with i obtain ds where indep: "typ_indep (avar_b 0) T"
    and defs: "ty_defs md (store_context md ts) (objctx_heap x T) [] ds ?U"
    by (cases i) auto
  show ?thesis
  proof (cases "A = mutable_label")
    case True
    with mem x have "S = typ_bot" "mode_has_mutability' md = True" by (auto simp: member_at_def binds_def split: if_splits)
    with stored_obj_mutable[OF x] True show ?thesis by simp
  next
    case False
    then obtain B U where hit: "List.find (\<lambda>D. dec_name D = label_typ A) (declarations_of ?U) = Some (dec_typ B S U)"
      using mem x by (auto simp: member_at_def binds_def split: option.splits dec.splits)
    have element: "dec_typ B S U \<in> set (declarations_of ?U)"
      by (rule find_result[OF hit, THEN conjunct1])
    have label: "B = A" using find_result[OF hit, THEN conjunct2] by simp
    note l = element label
    from typed_defs_shape[OF defs] l obtain d where d: "ty_def md (store_context md ts) (objctx_heap x T) [] d (dec_typ B S U)"
      by blast
    then have "S = U" by (auto elim: ty_def.cases)
    with l have "subtyp md (store_context md ts) objctx_empty [] ?U (typ_rcd (dec_typ A S S))"
      by (auto intro: declaration_projection)
    with stored_obj_open[OF x indep] show ?thesis by (rule ty_var_sub)
  qed
qed


fun heap_shape where
  "heap_shape h x (typ_rcd (dec_fld a S T)) =
    (\<exists>ds y. binds x (item_obj ds) h \<and> defs_has ds (def_fld a (avar_f y)))"
| "heap_shape h x (typ_rcd (dec_met m C S T)) =
    (\<exists>ds b. binds x (item_obj ds) h \<and> defs_has ds (def_met m b))"
| "heap_shape h x (typ_fun S T) = (\<exists>b. binds x (item_fun b) h)"
| "heap_shape h x T = False"

lemma heap_shape_closed:
  "closed_atoms M (heap_shape h) md g"
  unfolding closed_atoms_def by (auto elim!: head_sub.cases)

lemma typed_def_forces_concrete:
  assumes "ty_def md g go e d D"
  shows "(case D of
    dec_typ A S T \<Rightarrow> S = T \<and> (\<exists>a. A = typ_label_normal a)
    | dec_fld a S T \<Rightarrow> \<exists>v. d = def_fld a (avar_f v)
    | dec_met m C S T \<Rightarrow> \<exists>b. d = def_met m b)"
  using assms by (cases rule: ty_def.cases) auto

lemma store_decl_support:
  assumes obj: "binds x (stored_obj V) ts" "binds x (item_obj ds) h"
    and defs: "ty_defs md (store_context md ts) (objctx_heap x V) [] ds (open_rec_typ 0 x V)"
    and mem: "D \<in> set (declarations_of (open_rec_typ 0 x V))"
  shows "supports (member_at md ts) (heap_shape h) md (store_context md ts) x r (typ_rcd D)"
proof -
  from typed_defs_shape[OF defs] mem have distinct: "distinct (map dec_name (declarations_of (open_rec_typ 0 x V)))"
     and witness: "\<exists>d. defs_has ds d \<and> ty_def md (store_context md ts) (objctx_heap x V) [] d D" by blast+
  then obtain d where hit: "defs_has ds d" and d: "ty_def md (store_context md ts) (objctx_heap x V) [] d D" by blast
  show ?thesis
  proof (cases D)
    case (dec_typ A S T)
    then obtain a where A: "A = typ_label_normal a" and eq: "S = T" using typed_def_forces_concrete[OF d] by auto
    with dec_typ mem have "dec_typ (typ_label_normal a) S S \<in> set (declarations_of (open_rec_typ 0 x V))" by simp
    from stored_normal_member[OF obj(1) this distinct] A eq dec_typ show ?thesis
      by (auto simp: normal_support_iff member_bounds_def intro: exact_sub.exact_refl)
  next
    case (dec_fld a S T)
    with typed_def_forces_concrete[OF d] obtain v where d': "d = def_fld a (avar_f v)" by auto
    have "supports (member_at md ts) (heap_shape h) md (store_context md ts) x r (typ_rcd (dec_fld a S T))"
    proof (rule support_field)
      assume r
      show "heap_shape h x (typ_rcd (dec_fld a S T))" using hit d' obj(2) by auto
    qed
    with dec_fld show ?thesis by simp
  next
    case (dec_met m C S T)
    with typed_def_forces_concrete[OF d] obtain b where d': "d = def_met m b" by auto
    have "supports (member_at md ts) (heap_shape h) md (store_context md ts) x r (typ_rcd (dec_met m C S T))"
    proof (rule support_method)
      assume r
      show "heap_shape h x (typ_rcd (dec_met m C S T))" using hit d' obj(2) by auto
    qed
    with dec_met show ?thesis by simp
  qed
qed

lemma stored_shape_exact:
  assumes ok: "well_stored md h ts"
  shows "exact_context (member_at md ts) (heap_shape h) md (store_context md ts)"
proof (unfold exact_context_def, rule conjI)
  show "closed_atoms (member_at md ts) (heap_shape h) md (store_context md ts)"
    by (rule heap_shape_closed)
  let ?G = "store_context md ts"
  let ?S = "supports (member_at md ts) (heap_shape h) md ?G"
  show "\<forall>x T. ctx_binds x T ?G \<longrightarrow>
    (\<forall>r. ?S x r T) \<and> (mode_has_mutability' md = True \<longrightarrow> member_at md ts x mutable_label = Some typ_bot)"
  proof (intro allI impI)
  fix x T
  assume bind: "ctx_binds x T ?G"
  then obtain K where x: "binds x K ts" and T: "T = stored_as md K"
    using store_context_lookup by blast
  from store_lookup[OF ok x] obtain i where i: "binds x i h"
    and good: "stored_correct md ?G x K i" by blast
  show "(\<forall>r. ?S x r T) \<and>
    (mode_has_mutability' md = True \<longrightarrow> member_at md ts x mutable_label = Some typ_bot)"
  proof (rule conjI)
  show "\<forall>r. ?S x r T"
  proof (cases K)
    case (stored_obj V)
    then obtain ds where obj: "binds x (stored_obj V) ts" "binds x (item_obj ds) h"
      and defs: "ty_defs md ?G (objctx_heap x V) [] ds (open_rec_typ 0 x V)"
      using x i good by (cases i) auto
    let ?U = "open_rec_typ 0 x V"
    have tree: "declaration_tree ?U" using typed_defs_shape[OF defs] by blast
    have support: "\<And>r. ?S x r ?U"
      by (rule supports_declaration_tree[OF tree]) (rule store_decl_support[OF obj defs])
    have box: "\<And>r. ?S x r (typ_bnd V)" using support by (intro support_box) blast
    show ?thesis
    proof
      fix r
      show "?S x r T"
      proof (cases "mode_has_mutability' md")
        case True
        have mut: "mode_has_mutability' md = True" using True by simp
        have "?S x r mutable_type" by (rule support_cap[OF mut bottom_member_bounds])
        with T stored_obj mutable_obj_type[OF mut, of V] box show ?thesis
          by (auto intro: support_and)
      next
        case False
        then have "mode_objlit_refcaps' md = mode_objlit_refcaps_none"
          by (cases md) (simp_all add: mode_objlit_refcaps'_def mode_has_mutability'_def)
        with box T stored_obj show ?thesis by (auto intro: support_top support_and)
      qed
    qed
  next
    case (stored_fun S U)
    then obtain b where b: "binds x (item_fun b) h" using i good by (cases i) auto
    have "\<forall>r. ?S x r (typ_fun S U)"
    proof
      fix r
      show "?S x r (typ_fun S U)"
      proof (rule support_function)
        assume r
        show "heap_shape h x (typ_fun S U)" unfolding heap_shape.simps
          by (rule exI[of _ b]) (rule b)
      qed
    qed
    with stored_fun T show ?thesis by simp
  qed
  show "mode_has_mutability' md = True \<longrightarrow> member_at md ts x mutable_label = Some typ_bot"
  proof
  assume mut: "mode_has_mutability' md = True"
  from good mut have "K \<noteq> stored_fun S U" for S U
    by (cases i; cases md) (auto simp: mode_has_mutability'_def mode_has_fun'_def)
  then obtain V where "K = stored_obj V" by (cases K) auto
  with x mut show "member_at md ts x mutable_label = Some typ_bot" by (simp add: member_at_def binds_def)
  qed
  qed
  qed
qed

lemma store_field_canonical:
  "well_stored md h ts \<Longrightarrow>
    ty_var md (store_context md ts) objctx_empty [] x (typ_rcd (dec_fld a S T)) \<Longrightarrow>
    \<exists>ds y. binds x (item_obj ds) h \<and> defs_has ds (def_fld a (avar_f y))"
  using exact_field_support[OF stored_shape_exact] by simp

lemma store_method_canonical:
  "well_stored md h ts \<Longrightarrow>
    ty_var md (store_context md ts) objctx_empty [] x (typ_rcd (dec_met m C S T)) \<Longrightarrow>
    \<exists>ds b. binds x (item_obj ds) h \<and> defs_has ds (def_met m b)"
  using exact_method_support[OF stored_shape_exact] by simp

lemma store_function_canonical:
  "well_stored md h ts \<Longrightarrow> ty_var md (store_context md ts) objctx_empty [] x (typ_fun S T) \<Longrightarrow>
    \<exists>b. binds x (item_fun b) h"
  using exact_function_support[OF stored_shape_exact] by simp


lemma rename_avar_update:
  "z |\<notin>| fv_avar a \<Longrightarrow> rename_avar (r(z := y)) a = rename_avar r a"
  by (cases a) auto

lemma rename_type_update:
  "(z |\<notin>| fv_typ T \<longrightarrow> rename_typ (r(z := y)) T = rename_typ r T) \<and>
   (z |\<notin>| fv_dec D \<longrightarrow> rename_dec (r(z := y)) D = rename_dec r D)"
  by (rule typ_dec.induct[of
    "\<lambda>T. z |\<notin>| fv_typ T \<longrightarrow> rename_typ (r(z := y)) T = rename_typ r T"
    "\<lambda>D. z |\<notin>| fv_dec D \<longrightarrow> rename_dec (r(z := y)) D = rename_dec r D" T D])
    (simp_all add: rename_avar_update)

lemmas rename_typ_update = rename_type_update[THEN conjunct1, rule_format]

lemma typing_map_update:
  assumes maps: "typing_map md r g h" and z: "z |\<notin>| context_names g"
  shows "typing_map md (r(z := y)) g h"
proof (unfold typing_map_def, intro conjI allI impI)
  fix x T
  assume b: "ctx_binds x T g"
  have var: "ty_var md h objctx_empty [] (r x) (rename_typ r T)"
    using maps b unfolding typing_map_def by blast
  have neq: "x \<noteq> z" and out: "z |\<notin>| fv_typ T"
    using lookup_context_names[OF b] z by (auto simp: fsubset_iff)
  from var show "ty_var md h objctx_empty [] ((r(z := y)) x) (rename_typ (r(z := y)) T)"
    by (simp add: neq rename_typ_update[OF out])
next
  fix x
  assume vis: "ctx_vis g x"
  have neq: "x \<noteq> z" using z visible_context_names[OF vis] by blast
  from maps vis show "ctx_vis h ((r(z := y)) x)" unfolding typing_map_def by (simp add: neq)
qed

lemma outside_names:
  obtains x :: var where "x |\<notin>| F"
  using finite_fset[of F] infinite_UNIV_nat by (metis UNIV_eq_I)

lemma map_all_open_subtypes:
  assumes premise: "\<forall>x r. finite {v. r v \<noteq> v} \<longrightarrow> (\<forall>h. typing_map md r g h \<longrightarrow>
      subtyp md h objctx_empty [] (rename_typ r (open_rec_typ 0 x S)) (rename_typ r (open_rec_typ 0 x T)))"
    and fin: "finite {v. r v \<noteq> v}" and maps: "typing_map md r g h"
  shows "\<forall>y. subtyp md h objctx_empty [] (open_rec_typ 0 y (rename_typ r S)) (open_rec_typ 0 y (rename_typ r T))"
proof
  fix y
  obtain x where x: "x |\<notin>| context_names g |\<union>| fv_typ S |\<union>| fv_typ T" by (rule outside_names)
  let ?q = "r(x := y)"
  have sub: "{v. ?q v \<noteq> v} \<subseteq> insert x {v. r v \<noteq> v}"
    by auto
  have f: "finite {v. ?q v \<noteq> v}" by (rule finite_subset[OF sub]) (use fin in simp)
  have q: "typing_map md ?q g h" by (rule typing_map_update[OF maps]) (use x in auto)
  have eq: "rename_typ ?q S = rename_typ r S" "rename_typ ?q T = rename_typ r T"
    using x by (auto intro: rename_typ_update)
  have moved: "subtyp md h objctx_empty [] (rename_typ ?q (open_rec_typ 0 x S)) (rename_typ ?q (open_rec_typ 0 x T))"
  proof -
    have abs: "\<forall>r. finite {v. r v \<noteq> v} \<longrightarrow> (\<forall>h. typing_map md r g h \<longrightarrow>
      subtyp md h objctx_empty [] (rename_typ r (open_rec_typ 0 x S)) (rename_typ r (open_rec_typ 0 x T)))"
      by (rule spec[OF premise])
    from abs[THEN spec, of ?q] f q show ?thesis by blast
  qed
  from moved show "subtyp md h objctx_empty [] (open_rec_typ 0 y (rename_typ r S)) (open_rec_typ 0 y (rename_typ r T))"
    by (simp add: eq)
qed

lemma map_open_binder:
  assumes fin: "finite {x. r x \<noteq> x}" and m: "typing_map md r g h"
    and ih: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>h'. typing_map md r (ctx_push g x k S) h' \<longrightarrow> Q x h')"
    and x: "x |\<notin>| L |\<union>| map_exclusions r h"
  shows "r x = x \<and> Q x (ctx_push h x k (rename_typ r S))"
proof -
  have f: "fresh_for_map r h x" using x by (auto intro: fresh_for_map_outside[OF fin])
  have l: "x |\<notin>| L" using x by simp
  show ?thesis by (rule conjI[OF fresh_for_map_fixed[OF f] ih[rule_format, OF l typing_map_push[OF m f]]])
qed

lemma map_open_pair:
  assumes fin: "finite {x. r x \<noteq> x}" and m: "typing_map md r g h"
    and ih: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>y. y \<noteq> x \<longrightarrow> y |\<notin>| L \<longrightarrow>
      (\<forall>h'. typing_map md r (ctx_push (ctx_push g x k S) y l (U x y)) h' \<longrightarrow> Q x y h'))"
    and x: "x |\<notin>| L |\<union>| map_exclusions r h"
    and ne: "y \<noteq> x" and y: "y |\<notin>| L |\<union>| map_exclusions r h"
  shows "r x = x \<and> r y = y \<and> Q x y (ctx_push (ctx_push h x k (rename_typ r S)) y l (rename_typ r (U x y)))"
proof -
  have f: "fresh_for_map r h x" using x by (auto intro: fresh_for_map_outside[OF fin])
  have g: "fresh_for_map r h y" using y by (auto intro: fresh_for_map_outside[OF fin])
  have xl: "x |\<notin>| L" and yl: "y |\<notin>| L" using x y by simp_all
  have m': "typing_map md r (ctx_push (ctx_push g x k S) y l (U x y))
     (ctx_push (ctx_push h x k (rename_typ r S)) y l (rename_typ r (U x y)))"
    by (rule typing_map_push[OF typing_map_push[OF m f] fresh_for_map_push[OF g ne]])
  show ?thesis
    by (rule conjI[OF fresh_for_map_fixed[OF f] conjI[OF fresh_for_map_fixed[OF g] ih[rule_format, OF xl ne yl m']]])
qed

lemma map_sub_fun:
  assumes fin: "finite {x. r x \<noteq> x}" and mode: "mode_has_fun' md = True"
    and arg: "subtyp md h objctx_empty [] (rename_typ r S2) (rename_typ r S1)"
    and m: "typing_map md r g h"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>h. typing_map md r (ctx_push g x v_par S2) h \<longrightarrow>
       subtyp md h objctx_empty [] (rename_typ r (open_rec_typ 0 x T1)) (rename_typ r (open_rec_typ 0 x T2)))"
  shows "subtyp md h objctx_empty [] (rename_typ r (typ_fun S1 T1)) (rename_typ r (typ_fun S2 T2))"
proof -
  let ?K = "L |\<union>| map_exclusions r h"
  have b: "\<forall>x. x |\<notin>| ?K \<longrightarrow>
    subtyp md (ctx_push h x v_par (rename_typ r S2)) objctx_empty []
      (open_rec_typ 0 x (rename_typ r T1)) (open_rec_typ 0 x (rename_typ r T2))"
  proof (intro allI impI)
    fix x assume x: "x |\<notin>| ?K"
    from map_open_binder[OF fin m body x] show
      "subtyp md (ctx_push h x v_par (rename_typ r S2)) objctx_empty []
        (open_rec_typ 0 x (rename_typ r T1)) (open_rec_typ 0 x (rename_typ r T2))"
      by (elim conjE) simp
  qed
  show ?thesis using subtyp_fun[OF mode arg b] by simp
qed

lemma map_sub_met:
  assumes fin: "finite {x. r x \<noteq> x}"
    and arg: "subtyp md h objctx_empty [] (rename_typ r S2) (rename_typ r S1)"
    and m: "typing_map md r g h"
    and recv: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>h. typing_map md r (ctx_push g x v_par S2) h \<longrightarrow>
       subtyp md h objctx_empty [] (rename_typ r (open_rec_typ 0 x C2)) (rename_typ r (open_rec_typ 0 x C1)))"
    and sef: "mode_sef' md = mode_sef_guarantee \<longrightarrow> (typ_indep (avar_b 0) C2 \<longrightarrow> typ_indep (avar_b 0) C1)"
    and ret: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>y. y \<noteq> x \<longrightarrow> y |\<notin>| L \<longrightarrow>
      (\<forall>h. typing_map md r (ctx_push (ctx_push g x v_par S2) y v_recv (open_rec_typ 0 x C2)) h \<longrightarrow>
        subtyp md h objctx_empty [] (rename_typ r (open_rec_typ 0 x (open_rec_typ 1 y T1)))
          (rename_typ r (open_rec_typ 0 x (open_rec_typ 1 y T2)))))"
  shows "subtyp md h objctx_empty [] (rename_typ r (typ_rcd (dec_met m C1 S1 T1)))
      (rename_typ r (typ_rcd (dec_met m C2 S2 T2)))"
proof -
  let ?K = "L |\<union>| map_exclusions r h"
  let ?H = "\<lambda>x. ctx_push h x v_par (rename_typ r S2)"
  have c: "\<forall>x. x |\<notin>| ?K \<longrightarrow> subtyp md (?H x) objctx_empty []
    (open_rec_typ 0 x (rename_typ r C2)) (open_rec_typ 0 x (rename_typ r C1))"
  proof (intro allI impI)
    fix x assume x: "x |\<notin>| ?K"
    from map_open_binder[OF fin m recv x] show
      "subtyp md (?H x) objctx_empty [] (open_rec_typ 0 x (rename_typ r C2)) (open_rec_typ 0 x (rename_typ r C1))"
      by (elim conjE) simp
  qed
  have b: "\<forall>x. x |\<notin>| ?K \<longrightarrow> (\<forall>y. y \<noteq> x \<longrightarrow> y |\<notin>| ?K \<longrightarrow>
    subtyp md (ctx_push (?H x) y v_recv (open_rec_typ 0 x (rename_typ r C2))) objctx_empty []
      (open_rec_typ 0 x (open_rec_typ 1 y (rename_typ r T1)))
      (open_rec_typ 0 x (open_rec_typ 1 y (rename_typ r T2))))"
  proof (intro allI impI)
    fix x y
    assume x: "x |\<notin>| ?K" and ne: "y \<noteq> x" and y: "y |\<notin>| ?K"
    from map_open_pair[OF fin m ret x ne y]
    show "subtyp md (ctx_push (?H x) y v_recv (open_rec_typ 0 x (rename_typ r C2))) objctx_empty []
      (open_rec_typ 0 x (open_rec_typ 1 y (rename_typ r T1)))
      (open_rec_typ 0 x (open_rec_typ 1 y (rename_typ r T2)))"
      by (elim conjE) simp
  qed
  have s: "mode_sef' md = mode_sef_guarantee \<longrightarrow>
    (typ_indep (avar_b 0) (rename_typ r C2) \<longrightarrow> typ_indep (avar_b 0) (rename_typ r C1))" using sef by simp
  show ?thesis using subtyp_met[OF arg c s b] by simp
qed

lemma mapped_var_joint:
  "(ty_var md g go e x T \<longrightarrow> e = [] \<longrightarrow>
    (\<forall>r. finite {v. r v \<noteq> v} \<longrightarrow> (\<forall>h. typing_map md r g h \<longrightarrow> ty_var md h go [] (r x) (rename_typ r T)))) \<and>
   (subtyp md g go e S U \<longrightarrow> e = [] \<longrightarrow>
    (\<forall>r. finite {v. r v \<noteq> v} \<longrightarrow> (\<forall>h. typing_map md r g h \<longrightarrow> subtyp md h go [] (rename_typ r S) (rename_typ r U)))) \<and>
   (ty_incap md g go e A B \<longrightarrow> e = [] \<longrightarrow>
    (\<forall>r. finite {v. r v \<noteq> v} \<longrightarrow> (\<forall>h. typing_map md r g h \<longrightarrow> ty_incap md h go [] (rename_typ r A) (rename_typ r B))))"
  apply (rule ty_var_subtyp_ty_incap.induct)
  subgoal by (auto simp: typing_map_def)
  subgoal by (auto intro: ty_rec_intro)
  subgoal by (auto intro: ty_rec_elim)
  subgoal by (auto intro: ty_var_and)
  subgoal premises H for md g e x T U
  proof (intro allI impI)
    assume e: "e=[]"
    fix r h
    assume fin: "finite {v. r v \<noteq> v}" and map: "typing_map md r g h"
    have "ty_var md h objctx_empty [] (r x) (rename_typ r T)" "subtyp md h objctx_empty [] (rename_typ r T) (rename_typ r U)"
      using H e fin map by blast+
    then show "ty_var md h objctx_empty [] (r x) (rename_typ r U)" by (rule ty_var_sub)
  qed
  subgoal by (auto intro: ty_var_mut_top)
  subgoal by (auto intro: subtyp_top)
  subgoal by (auto intro: subtyp_bot)
  subgoal by (auto intro: subtyp_refl)
  subgoal premises H for md g e S T U
  proof (intro allI impI)
    assume e: "e=[]"
    fix r h
    assume fin: "finite {v. r v \<noteq> v}" and map: "typing_map md r g h"
    have "subtyp md h objctx_empty [] (rename_typ r S) (rename_typ r T)"
      "subtyp md h objctx_empty [] (rename_typ r T) (rename_typ r U)"
      using H e fin map by blast+
    then show "subtyp md h objctx_empty [] (rename_typ r S) (rename_typ r U)" by (rule subtyp_trans)
  qed
  subgoal by (auto intro: subtyp_and11)
  subgoal by (auto intro: subtyp_and12)
  subgoal by (auto intro: subtyp_and2)
  subgoal by (auto intro: subtyp_or11)
  subgoal by (auto intro: subtyp_or12)
  subgoal by (auto intro: subtyp_or2)
  subgoal by (auto intro: subtyp_fld)
  subgoal premises H for md g e S2 S1 T1 T2 A
  proof (intro allI impI)
    assume e: "e = []"
    fix r h
    assume fin: "finite {v. r v \<noteq> v}" and map: "typing_map md r g h"
    have pt: "\<forall>x r. finite {v. r v \<noteq> v} \<longrightarrow> (\<forall>h. typing_map md r g h \<longrightarrow>
       subtyp md h objctx_empty [] (rename_typ r (open_rec_typ 0 x S2)) (rename_typ r (open_rec_typ 0 x S1)))"
      "\<forall>x r. finite {v. r v \<noteq> v} \<longrightarrow> (\<forall>h. typing_map md r g h \<longrightarrow>
       subtyp md h objctx_empty [] (rename_typ r (open_rec_typ 0 x T1)) (rename_typ r (open_rec_typ 0 x T2)))"
      using H e by blast+
    show "subtyp md h objctx_empty [] (rename_typ r (typ_rcd (dec_typ A S1 T1)))
      (rename_typ r (typ_rcd (dec_typ A S2 T2)))"
      using subtyp_typ[OF map_all_open_subtypes[OF pt(1) fin map] map_all_open_subtypes[OF pt(2) fin map]] by simp
  qed
  subgoal premises H for md g e x A S T y
  proof (intro allI impI)
    assume e: "e=[]"
    fix r h
    assume fin: "finite {v. r v \<noteq> v}" and map: "typing_map md r g h"
    have v: "ty_var md h objctx_empty [] (r x) (typ_rcd (dec_typ A (rename_typ r S) (rename_typ r T)))"
      using H e fin map by auto
    show "subtyp md h objctx_empty [] (rename_typ r (open_rec_typ 0 y S))
      (rename_typ r (typ_sel (avar_f x) A (avar_f y)))"
      using subtyp_sel2[OF v, of "r y"] by simp
  qed
  subgoal premises H for md g e x A S T y
  proof (intro allI impI)
    assume e: "e=[]"
    fix r h
    assume fin: "finite {v. r v \<noteq> v}" and map: "typing_map md r g h"
    have v: "ty_var md h objctx_empty [] (r x) (typ_rcd (dec_typ A (rename_typ r S) (rename_typ r T)))"
      using H e fin map by auto
    show "subtyp md h objctx_empty [] (rename_typ r (typ_sel (avar_f x) A (avar_f y)))
        (rename_typ r (open_rec_typ 0 y T))"
      using subtyp_sel1[OF v, of "r y"] by simp
  qed
  subgoal premises H for md g e S2 S1 L T1 T2
  proof (intro allI impI)
    assume e: "e=[]"
    fix r h
    assume fin: "finite {v. r v \<noteq> v}" and map: "typing_map md r g h"
    have a: "subtyp md h objctx_empty [] (rename_typ r S2) (rename_typ r S1)" using H e fin map by blast
    have b: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>h. typing_map md r (ctx_push g x v_par S2) h \<longrightarrow>
       subtyp md h objctx_empty [] (rename_typ r (open_rec_typ 0 x T1)) (rename_typ r (open_rec_typ 0 x T2)))"
      using H e fin by blast
    show "subtyp md h objctx_empty [] (rename_typ r (typ_fun S1 T1)) (rename_typ r (typ_fun S2 T2))"
      by (rule map_sub_fun[OF fin H(1) a map b])
  qed
  subgoal premises H for md g e S2 S1 L C2 C1 T1 T2 m
  proof (intro allI impI)
    assume e: "e=[]"
    fix r h
    assume fin: "finite {v. r v \<noteq> v}" and map: "typing_map md r g h"
    have a: "subtyp md h objctx_empty [] (rename_typ r S2) (rename_typ r S1)" using H e fin map by blast
    have c: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>h. typing_map md r (ctx_push g x v_par S2) h \<longrightarrow>
       subtyp md h objctx_empty [] (rename_typ r (open_rec_typ 0 x C2)) (rename_typ r (open_rec_typ 0 x C1)))"
      using H e fin by blast
    have b: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>y. y \<noteq> x \<longrightarrow> y |\<notin>| L \<longrightarrow>
      (\<forall>h. typing_map md r (ctx_push (ctx_push g x v_par S2) y v_recv (open_rec_typ 0 x C2)) h \<longrightarrow>
       subtyp md h objctx_empty [] (rename_typ r (open_rec_typ 0 x (open_rec_typ 1 y T1)))
        (rename_typ r (open_rec_typ 0 x (open_rec_typ 1 y T2)))))"
      using H e fin by blast
    show "subtyp md h objctx_empty [] (rename_typ r (typ_rcd (dec_met m C1 S1 T1)))
       (rename_typ r (typ_rcd (dec_met m C2 S2 T2)))"
      by (rule map_sub_met[OF fin a map c H(4) b])
  qed
  subgoal by (metis empty_env_equal_types subtyp_refl)
  subgoal by (auto intro: subtyp_typ_and)
  subgoal by (auto intro: subtyp_dist)
  subgoal by (auto intro: subtyp_nocap_bnd)
  subgoal by (auto intro: subtyp_nocap_typ)
  subgoal by (auto intro: subtyp_nocap_fld)
  subgoal by (auto intro: subtyp_nocap_met)
  subgoal by (auto intro: subtyp_nocap_fun)
  subgoal by (auto intro: subtyp_nocap_mut_top_boundless)
  subgoal by (auto intro: subtyp_nocap_mut_top_complement)
  subgoal by (auto intro: subtyp_nocap_mut_bot)
  subgoal by (auto intro: subtyp_mut_top)
  subgoal by (auto intro: ty_incap_top)
  subgoal by (auto intro: ty_incap_bot)
  subgoal by (auto intro: ty_incap_typ)
  subgoal by (auto intro: ty_incap_cap)
  subgoal by (auto intro: ty_incap_met)
  subgoal by (auto intro: ty_incap_fld)
  subgoal premises H for md g e x A S T y U
  proof (intro allI impI)
    assume e: "e=[]"
    fix r h
    assume fin: "finite {v. r v \<noteq> v}" and map: "typing_map md r g h"
    have a: "ty_var md h objctx_empty [] (r x) (typ_rcd (dec_typ A (rename_typ r S) (rename_typ r T)))"
      using H e fin map by auto
    have b: "ty_incap md h objctx_empty [] (open_rec_typ 0 (r y) (rename_typ r T)) (rename_typ r U)"
      using H e fin map by auto
    show "ty_incap md h objctx_empty [] (rename_typ r (typ_sel (avar_f x) A (avar_f y))) (rename_typ r U)"
      using ty_incap_sel[OF a b] by simp
  qed
  subgoal by (auto intro: ty_incap_rec)
  subgoal by (auto intro: ty_incap_and)
  subgoal by (auto intro: ty_incap_or)
  subgoal by (auto intro: ty_incap_fun)
  subgoal by (auto intro: ty_incap_nocap)
  done

lemmas mapped_var = mapped_var_joint[THEN conjunct1, rule_format, rotated 2]
lemmas mapped_sub = mapped_var_joint[THEN conjunct2, THEN conjunct1, rule_format, rotated 2]
lemmas mapped_incap = mapped_var_joint[THEN conjunct2, THEN conjunct2, rule_format, rotated 2]

lemma tyq_reflexive:
  "tyq_typ e T T"
proof (induction T rule: measure_induct_rule[where f=size])
  case (less T)
  show ?case
  proof (cases T)
    case typ_top then show ?thesis by (simp add: tyq_typ.tyq_typ_nulary typ_nulary.intros)
  next
    case typ_bot then show ?thesis by (simp add: tyq_typ.tyq_typ_nulary typ_nulary.intros)
  next
    case typ_nocap then show ?thesis by (simp add: tyq_typ.tyq_typ_nulary typ_nulary.intros)
  next
    case (typ_and S U) then show ?thesis using less.IH by (auto intro: tyq_typ.tyq_typ_andor[OF typ_andor.intros(1)])
  next
    case (typ_or S U) then show ?thesis using less.IH by (auto intro: tyq_typ.tyq_typ_andor[OF typ_andor.intros(2)])
  next
    case (typ_sel a A b) then show ?thesis by (simp add: tyq_typ.tyq_typ_sel)
  next
    case (typ_bnd S) then show ?thesis using less.IH by (auto intro: tyq_typ.tyq_typ_bnd)
  next
    case (typ_fun S U) then show ?thesis using less.IH by (auto intro: tyq_typ.tyq_typ_fun)
  next
    case (typ_rcd d)
    show ?thesis unfolding typ_rcd
    proof (cases d)
      case (dec_typ A S U)
      then show "tyq_typ e (typ_rcd d) (typ_rcd d)"
        using typ_rcd less.IH by (auto intro!: tyq_typ.tyq_typ_typ)
    next
      case (dec_fld a S U)
      then show "tyq_typ e (typ_rcd d) (typ_rcd d)"
        using typ_rcd less.IH by (auto intro!: tyq_typ.tyq_typ_fld)
    next
      case (dec_met m C S U)
      then show "tyq_typ e (typ_rcd d) (typ_rcd d)"
        using typ_rcd less.IH by (auto intro!: tyq_typ.tyq_typ_met)
    qed
  qed
qed

lemma mapped_capbound:
  assumes fin: "finite {y. r y \<noteq> y}" and "ty_capbnd md C g go e S T" "e = []" "typing_map md r g h"
  shows "ty_capbnd md C h go [] (rename_typ r S) (rename_typ r T)"
  using assms(2-4)
proof (induction rule: ty_capbnd.induct)
  case (ty_capbnd_sel md g e x A S T C y U)
  have v: "ty_var md h objctx_empty [] (r x) (typ_rcd (dec_typ A (rename_typ r S) (rename_typ r T)))"
    using ty_capbnd_sel mapped_var[OF fin] by force
  have u: "ty_capbnd md C h objctx_empty [] (open_rec_typ 0 (r y) (rename_typ r T)) (rename_typ r U)"
    using ty_capbnd_sel by simp
  show ?case using Rodot_Typing.ty_capbnd_sel[OF v u] by simp
qed (auto intro: ty_capbnd.intros)

lemma mapped_viewpoint:
  assumes fin: "finite {y. r y \<noteq> y}" and maps: "typing_map md r g h"
    and a: "viewpoint_adapt md x g go [] S T"
  shows "viewpoint_adapt md (r x) h go [] (rename_typ r S) (rename_typ r T)"
proof (cases "mode_viewpoint_adaptation' md")
  case mode_viewpoint_adaptation_same
  with a show ?thesis by (simp add: viewpoint_adapt_def)
next
  case mode_viewpoint_adapt_mutability
  with a obtain W B where W: "ty_incap md g go [] S W" and B: "ty_capbnd md typ_refcap_mutability g go [] S B"
    and T: "T = typ_and W (typ_rcd (dec_typ mutable_label typ_bot
                   (typ_or B (typ_sel (avar_f x) mutable_label (avar_b 0)))))"
    unfolding viewpoint_adapt_def by (auto elim: viewpoint_adapt_cap.cases)
  from viewpoint_adapt_cap.intros[OF mapped_incap[OF fin maps W refl] mapped_capbound[OF fin B refl maps]]
  show ?thesis unfolding viewpoint_adapt_def using mode_viewpoint_adapt_mutability by (simp add: T)
qed

fun rename_object_ctx where
  "rename_object_ctx r objctx_empty = objctx_empty"
| "rename_object_ctx r (objctx_lit x T) = objctx_lit (r x) (rename_typ r T)"
| "rename_object_ctx r (objctx_heap x T) = objctx_heap (r x) (rename_typ r T)"

fun maps_self where
  "maps_self r h objctx_empty = True"
| "maps_self r h (objctx_lit x T) = fresh_for_map r h x"
| "maps_self r h (objctx_heap x T) = True"

lemma typing_map_obj:
  assumes m: "typing_map md r g h" and self: "maps_self r h go"
  shows "typing_map md r (ctx_obj g go) (ctx_obj h (rename_object_ctx r go))"
proof (cases go)
  case (objctx_lit x T)
  then have f: "fresh_for_map r h x" using self by simp
  from typing_map_push[OF m f, of v_self "open_rec_typ 0 x T"]
  show ?thesis by (simp add: objctx_lit fresh_for_map_fixed[OF f])
qed (use m in simp_all)

lemma lift_method_context:
  assumes maps: "typing_map md r (ctx_obj g go) (ctx_obj h (rename_object_ctx r go))"
    and z: "fresh_for_map r (ctx_obj h (rename_object_ctx r go)) z"
    and x: "fresh_for_map r (ctx_obj h (rename_object_ctx r go)) x"
    and distinct: "x \<noteq> z"
  shows "typing_map md r (ctx_obj_met md g go z S x C)
    (ctx_obj_met md h (rename_object_ctx r go) z (rename_typ r S) x (rename_typ r C))"
proof -
  let ?G = "ctx_obj g go"
  let ?H = "ctx_obj h (rename_object_ctx r go)"
  let ?vis = "\<lambda>G. if mode_visibility' md = mode_visibility_hide_method then ctx_hide G else G"
  have vis: "typing_map md r (?vis ?G) (?vis ?H)"
    using maps by (auto intro: typing_map_hide)
  have zf: "fresh_for_map r (?vis ?H) z" using z by (auto intro: fresh_for_map_hide)
  have xf: "\<And>k T. fresh_for_map r (ctx_push (?vis ?H) z k T) x"
    using x distinct by (auto intro: fresh_for_map_hide fresh_for_map_push)
  have lift: "\<And>U. typing_map md r (ctx_push (ctx_push (?vis ?G) z v_par S) x v_recv U)
      (ctx_push (ctx_push (?vis ?H) z v_par (rename_typ r S)) x v_recv (rename_typ r U))"
    by (rule typing_map_push[OF typing_map_push[OF vis zf] xf])
note fixed = fresh_for_map_fixed[OF z] fresh_for_map_fixed[OF x]
  show ?thesis
  proof (cases go)
    case objctx_empty
    with lift[of "open_rec_typ 0 z C"] fixed show ?thesis by (cases "mode_visibility' md = mode_visibility_hide_method") (simp_all add: ctx_obj_met_def Let_def)
  next
    case (objctx_lit w T)
    with lift[of "typ_and (open_rec_typ 0 z C) (typ_and (open_rec_typ 0 w T) (open_rec_typ 0 x T))"] fixed
    show ?thesis by (cases "mode_visibility' md = mode_visibility_hide_method") (simp_all add: ctx_obj_met_def Let_def)
  next
    case (objctx_heap w T)
    with lift[of "typ_and (open_rec_typ 0 z C) (typ_and (open_rec_typ 0 w T) (open_rec_typ 0 x T))"] fixed
    show ?thesis by (cases "mode_visibility' md = mode_visibility_hide_method") (simp_all add: ctx_obj_met_def Let_def)
  qed
qed

lemma typing_map_visible:
  "typing_map md r g h \<Longrightarrow> ctx_vis g x \<Longrightarrow> ctx_vis h (r x)"
  unfolding typing_map_def by blast

lemma rename_object_type [simp]:
  "rename_typ r (objlit_type md T) = objlit_type md (rename_typ r T)"
  by (cases "mode_objlit_refcaps' md") simp_all

lemma map_let_body:
  assumes fin: "finite {y. r y \<noteq> y}" and maps: "typing_map md r g h"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>h'. typing_map md r (ctx_push g x v_let T) h'
        \<longrightarrow> ty_trm md h' objctx_empty [] (rename_trm r (open_rec_trm 0 x b)) (rename_typ r U))"
  shows "\<exists>K. \<forall>x. x |\<notin>| K \<longrightarrow>
    ty_trm md (ctx_push h x v_let (rename_typ r T)) objctx_empty []
      (open_rec_trm 0 x (rename_trm r b)) (rename_typ r U)"
proof (rule exI[of _ "L |\<union>| map_exclusions r h"], intro allI impI)
  fix x assume x: "x |\<notin>| L |\<union>| map_exclusions r h"
  from map_open_binder[OF fin maps body x]
  show "ty_trm md (ctx_push h x v_let (rename_typ r T)) objctx_empty []
      (open_rec_trm 0 x (rename_trm r b)) (rename_typ r U)" by (elim conjE) simp
qed

lemma map_fun_body:
  assumes fin: "finite {y. r y \<noteq> y}" and maps: "typing_map md r g h"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>h'. typing_map md r (ctx_push g x v_par T) h'
        \<longrightarrow> ty_trm md h' objctx_empty [] (rename_trm r (open_rec_trm 0 x b))
        (rename_typ r (open_rec_typ 0 x U)))"
  shows "\<exists>K. \<forall>x. x |\<notin>| K \<longrightarrow>
    ty_trm md (ctx_push h x v_par (rename_typ r T)) objctx_empty []
      (open_rec_trm 0 x (rename_trm r b)) (open_rec_typ 0 x (rename_typ r U))"
proof (rule exI[of _ "L |\<union>| map_exclusions r h"], intro allI impI)
  fix x assume x: "x |\<notin>| L |\<union>| map_exclusions r h"
  from map_open_binder[OF fin maps body x]
  show "ty_trm md (ctx_push h x v_par (rename_typ r T)) objctx_empty []
      (open_rec_trm 0 x (rename_trm r b)) (open_rec_typ 0 x (rename_typ r U))" by (elim conjE) simp
qed

lemma map_obj_body:
  assumes fin: "finite {y. r y \<noteq> y}" and maps: "typing_map md r g h"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow>
      (\<forall>h'. typing_map md r g h' \<longrightarrow> maps_self r h' (objctx_lit x T) \<longrightarrow>
        ty_defs md h' (rename_object_ctx r (objctx_lit x T)) []
          (rename_defs r (open_rec_defs 0 x ds)) (rename_typ r (open_rec_typ 0 x T)))"
  shows "\<exists>K. \<forall>x. x |\<notin>| K \<longrightarrow>
    ty_defs md h (objctx_lit x (rename_typ r T)) []
      (open_rec_defs 0 x (rename_defs r ds)) (open_rec_typ 0 x (rename_typ r T))"
proof (rule exI[of _ "L |\<union>| map_exclusions r h"], intro allI impI)
  fix x
  assume x: "x |\<notin>| L |\<union>| map_exclusions r h"
  then have xf: "fresh_for_map r h x" by (auto intro: fresh_for_map_outside[OF fin])
  have xl: "x |\<notin>| L" using x by simp
  have self: "maps_self r h (objctx_lit x T)" using xf by simp
  from body[rule_format, OF xl maps self] fresh_for_map_fixed[OF xf]
  show "ty_defs md h (objctx_lit x (rename_typ r T)) []
    (open_rec_defs 0 x (rename_defs r ds)) (open_rec_typ 0 x (rename_typ r T))"
    by simp
qed

lemma map_met_body:
  assumes fin: "finite {y. r y \<noteq> y}" and maps: "typing_map md r g h" "maps_self r h go"
    and body: "\<forall>z. z |\<notin>| L \<longrightarrow> (\<forall>x. x \<noteq> z \<longrightarrow> x |\<notin>| L \<longrightarrow>
      (\<forall>h'. typing_map md r (ctx_obj_met md g go z S x C) h' \<longrightarrow>
        ty_trm md h' objctx_empty [] (rename_trm r (open_rec_trm 0 z (open_rec_trm 1 x b)))
          (rename_typ r (open_rec_typ 0 z (open_rec_typ 1 x T)))))"
  shows "\<exists>K. \<forall>z. z |\<notin>| K \<longrightarrow> (\<forall>x. x \<noteq> z \<longrightarrow> x |\<notin>| K \<longrightarrow>
    ty_trm md (ctx_obj_met md h (rename_object_ctx r go) z (rename_typ r S) x (rename_typ r C))
       objctx_empty [] (open_rec_trm 0 z (open_rec_trm 1 x (rename_trm r b)))
         (open_rec_typ 0 z (open_rec_typ 1 x (rename_typ r T))))"
proof -
  let ?H = "ctx_obj h (rename_object_ctx r go)"
  let ?K = "L |\<union>| map_exclusions r ?H"
  have obj: "typing_map md r (ctx_obj g go) ?H" by (rule typing_map_obj[OF maps])
  have fresh: "\<And>x. x |\<notin>| ?K \<Longrightarrow> fresh_for_map r ?H x"
    by (auto intro: fresh_for_map_outside[OF fin])
  show ?thesis
  proof (rule exI[of _ ?K], intro allI impI)
    fix z x
    assume z: "z |\<notin>| ?K" and x: "x |\<notin>| ?K" and distinct: "x \<noteq> z"
    have zl: "z |\<notin>| L" and xl: "x |\<notin>| L" using z x by simp_all
    from body[rule_format, OF zl distinct xl lift_method_context[OF obj fresh[OF z] fresh[OF x] distinct]]
    show "ty_trm md (ctx_obj_met md h (rename_object_ctx r go) z (rename_typ r S) x (rename_typ r C))
      objctx_empty [] (open_rec_trm 0 z (open_rec_trm 1 x (rename_trm r b)))
        (open_rec_typ 0 z (open_rec_typ 1 x (rename_typ r T)))"
      by (simp add: fresh_for_map_fixed[OF fresh[OF z]] fresh_for_map_fixed[OF fresh[OF x]])
  qed
qed

lemma map_type_eq:
  assumes fin: "finite {y. r y \<noteq> y}"
    and eq: "\<forall>x. x |\<notin>| L \<longrightarrow> tyq_typ [] (open_rec_typ 0 x S) (open_rec_typ 0 x T)"
  shows "\<exists>K. \<forall>x. x |\<notin>| K \<longrightarrow>
    tyq_typ [] (open_rec_typ 0 x (rename_typ r S)) (open_rec_typ 0 x (rename_typ r T))"
proof (rule exI[of _ "L |\<union>| map_exclusions r ctx_empty"], intro allI impI)
  fix x
  assume x: "x |\<notin>| L |\<union>| map_exclusions r ctx_empty"
  then have xl: "x |\<notin>| L" and rx: "r x = x"
    by (auto intro: fresh_for_map_fixed fresh_for_map_outside[OF fin])
  have "open_rec_typ 0 x S = open_rec_typ 0 x T"
    by (rule empty_env_equal_types[OF eq[rule_format, OF xl] refl])
  then have "rename_typ r (open_rec_typ 0 x S) = rename_typ r (open_rec_typ 0 x T)" by simp
  then show "tyq_typ [] (open_rec_typ 0 x (rename_typ r S)) (open_rec_typ 0 x (rename_typ r T))"
    by (simp add: rx tyq_reflexive)
qed

lemma mapped_terms_joint:
  assumes fin: "finite {x. r x \<noteq> x}"
  shows "(ty_trm md g go e t T \<longrightarrow> e = [] \<longrightarrow>
      (\<forall>h. typing_map md r g h \<longrightarrow> ty_trm md h (rename_object_ctx r go) [] (rename_trm r t) (rename_typ r T))) \<and>
    (ty_lit md g go e l U \<longrightarrow> e = [] \<longrightarrow>
      (\<forall>h. typing_map md r g h \<longrightarrow> ty_lit md h (rename_object_ctx r go) [] (rename_lit r l) (rename_typ r U))) \<and>
    (ty_def md g go e d D \<longrightarrow> e = [] \<longrightarrow>
      (\<forall>h. typing_map md r g h \<longrightarrow> maps_self r h go \<longrightarrow>
        ty_def md h (rename_object_ctx r go) [] (rename_def r d) (rename_dec r D))) \<and>
    (ty_defs md g go e ds V \<longrightarrow> e = [] \<longrightarrow>
      (\<forall>h. typing_map md r g h \<longrightarrow> maps_self r h go \<longrightarrow>
        ty_defs md h (rename_object_ctx r go) [] (rename_defs r ds) (rename_typ r V)))"
  apply (rule ty_trm_ty_lit_ty_def_ty_defs.induct)
  subgoal by (auto intro: ty_trm_var mapped_var[OF fin] typing_map_visible)
  subgoal premises H for md g x z e S T
  proof (intro allI impI)
    assume e: "e=[]"
    fix h assume mp: "typing_map md r g h"
    have v: "mode_visibility' md = mode_visibility_hide_method \<longrightarrow> ctx_vis h (r x)"
      "mode_visibility' md = mode_visibility_hide_method \<longrightarrow> ctx_vis h (r z)"
      using H(2,3) typing_map_visible[OF mp] by blast+
    have a: "ty_var md h objctx_empty [] (r x) (typ_fun (rename_typ r S) (rename_typ r T))"
      using mapped_var[OF fin mp H(4) e] by simp
    show "ty_trm md h (rename_object_ctx r objctx_empty) [] (rename_trm r (trm_apply (avar_f x) (avar_f z)))
        (rename_typ r (open_rec_typ 0 z T))"
      using ty_trm_apply[OF H(1) v a mapped_var[OF fin mp H(5) e]] by simp
  qed
  subgoal premises H for md g x e a S T U
  proof (intro allI impI)
    assume e: "e=[]"
    fix h assume mp: "typing_map md r g h"
    have v: "mode_visibility' md = mode_visibility_hide_method \<longrightarrow> ctx_vis h (r x)"
      using H(1) typing_map_visible[OF mp] by blast
    have a: "ty_var md h objctx_empty [] (r x) (typ_rcd (dec_fld a (rename_typ r S) (rename_typ r T)))"
      using mapped_var[OF fin mp H(2) e] by simp
    have w: "viewpoint_adapt md (r x) h objctx_empty [] (rename_typ r T) (rename_typ r U)"
      using mapped_viewpoint[OF fin mp] H(3) e by simp
    show "ty_trm md h (rename_object_ctx r objctx_empty) [] (rename_trm r (trm_read (avar_f x) a)) (rename_typ r U)"
      using ty_trm_read[OF v a w] by simp
  qed
  subgoal premises H for md g x y e a S T
  proof (intro allI impI)
    assume e: "e=[]"
    fix h assume mp: "typing_map md r g h"
    have v: "mode_visibility' md = mode_visibility_hide_method \<longrightarrow> ctx_vis h (r x)"
      "mode_visibility' md = mode_visibility_hide_method \<longrightarrow> ctx_vis h (r y)"
      using H(1,2) typing_map_visible[OF mp] by blast+
    have m: "mode_has_mutability' md = True \<longrightarrow> ty_var md h objctx_empty [] (r x) mutable_type"
      using H(3) mapped_var[OF fin mp _ e, where T=mutable_type] by simp
    have a: "ty_var md h objctx_empty [] (r x) (typ_rcd (dec_fld a (rename_typ r S) (rename_typ r T)))"
      using mapped_var[OF fin mp H(4) e] by simp
    show "ty_trm md h (rename_object_ctx r objctx_empty) [] (rename_trm r (trm_write (avar_f x) a (avar_f y))) (rename_typ r T)"
      using ty_trm_write[OF v m a mapped_var[OF fin mp H(5) e]] by simp
  qed
  subgoal premises H for md g x y e m C S T
  proof (intro allI impI)
    assume e: "e=[]"
    fix h assume mp: "typing_map md r g h"
    have v: "mode_visibility' md = mode_visibility_hide_method \<longrightarrow> ctx_vis h (r x)"
      "mode_visibility' md = mode_visibility_hide_method \<longrightarrow> ctx_vis h (r y)"
      using H(1,2) typing_map_visible[OF mp] by blast+
    have a: "ty_var md h objctx_empty [] (r x) (typ_rcd (dec_met m (rename_typ r C) (rename_typ r S) (rename_typ r T)))"
      using mapped_var[OF fin mp H(3) e] by simp
    have c: "ty_var md h objctx_empty [] (r x) (open_rec_typ 0 (r y) (rename_typ r C))"
      using mapped_var[OF fin mp H(6) e] by simp
    have i: "mode_sef' md = mode_sef_guarantee \<longrightarrow> typ_indep (avar_b 0) (rename_typ r C)"
      using H(5) by simp
    show "ty_trm md h (rename_object_ctx r objctx_empty) [] (rename_trm r (trm_call (avar_f x) m (avar_f y)))
      (rename_typ r (open_rec_typ 0 y (open_rec_typ 1 x T)))"
      using ty_trm_call[OF v a mapped_var[OF fin mp H(4) e] i c] by simp
  qed
  subgoal premises H for md g e a T L b U
  proof (intro allI impI)
    assume e: "e=[]"
    fix h assume m: "typing_map md r g h"
    have a: "ty_trm md h objctx_empty [] (rename_trm r a) (rename_typ r T)" using H e m by simp
    have ih: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>h'. typing_map md r (ctx_push g x v_let T) h'
         \<longrightarrow> ty_trm md h' objctx_empty [] (rename_trm r (open_rec_trm 0 x b)) (rename_typ r U))"
      using H e by auto
    from map_let_body[OF fin m ih] obtain K where K: "\<forall>x. x |\<notin>| K \<longrightarrow>
        ty_trm md (ctx_push h x v_let (rename_typ r T)) objctx_empty []
          (open_rec_trm 0 x (rename_trm r b)) (rename_typ r U)" by blast
    show "ty_trm md h (rename_object_ctx r objctx_empty) [] (rename_trm r (trm_let a b)) (rename_typ r U)"
      using ty_trm_let[OF a K] by simp
  qed
  subgoal premises H for md g e l T L b U
  proof (intro allI impI)
    assume e: "e=[]"
    fix h assume m: "typing_map md r g h"
    have l: "ty_lit md h objctx_empty [] (rename_lit r l) (rename_typ r T)" using H e m by simp
    have ih: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>h'. typing_map md r (ctx_push g x v_let T) h'
         \<longrightarrow> ty_trm md h' objctx_empty [] (rename_trm r (open_rec_trm 0 x b)) (rename_typ r U))"
      using H e by auto
    from map_let_body[OF fin m ih] obtain K where K: "\<forall>x. x |\<notin>| K \<longrightarrow>
        ty_trm md (ctx_push h x v_let (rename_typ r T)) objctx_empty []
          (open_rec_trm 0 x (rename_trm r b)) (rename_typ r U)" by blast
    show "ty_trm md h (rename_object_ctx r objctx_empty) [] (rename_trm r (trm_lit l b)) (rename_typ r U)"
      using ty_trm_lit[OF l K] by simp
  qed
  subgoal premises H for md g e t T U
  proof (intro allI impI)
    assume e: "e=[]"
    fix h assume m: "typing_map md r g h"
    have a: "ty_trm md h objctx_empty [] (rename_trm r t) (rename_typ r T)" using H e m by simp
    show "ty_trm md h (rename_object_ctx r objctx_empty) [] (rename_trm r t) (rename_typ r U)"
      using ty_trm_sub[OF a mapped_sub[OF fin m H(3) e]] by simp
  qed
  subgoal premises H for md L g T e t U
  proof (intro allI impI)
    assume e: "e=[]"
    fix h assume m: "typing_map md r g h"
    have ih: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>h'. typing_map md r (ctx_push g x v_par T) h'
        \<longrightarrow> ty_trm md h' objctx_empty [] (rename_trm r (open_rec_trm 0 x t))
        (rename_typ r (open_rec_typ 0 x U)))" using H e by auto
    from map_fun_body[OF fin m ih] obtain K where K: "\<forall>x. x |\<notin>| K \<longrightarrow>
      ty_trm md (ctx_push h x v_par (rename_typ r T)) objctx_empty []
        (open_rec_trm 0 x (rename_trm r t)) (open_rec_typ 0 x (rename_typ r U))" by blast
    show "ty_lit md h (rename_object_ctx r objctx_empty) [] (rename_lit r (lit_fun T t))
      (rename_typ r (typ_fun T U))" using ty_lit_fun[OF H(1) K] by simp
  qed
  subgoal premises H for L md g T e ds
  proof (intro allI impI)
    assume e: "e=[]"
    fix h assume m: "typing_map md r g h"
    have ih: "\<forall>x. x |\<notin>| L \<longrightarrow>
      (\<forall>h'. typing_map md r g h' \<longrightarrow> maps_self r h' (objctx_lit x T) \<longrightarrow>
        ty_defs md h' (rename_object_ctx r (objctx_lit x T)) []
          (rename_defs r (open_rec_defs 0 x ds)) (rename_typ r (open_rec_typ 0 x T)))"
      using H e by auto
    from map_obj_body[OF fin m ih] obtain K where K: "\<forall>x. x |\<notin>| K \<longrightarrow>
      ty_defs md h (objctx_lit x (rename_typ r T)) []
        (open_rec_defs 0 x (rename_defs r ds)) (open_rec_typ 0 x (rename_typ r T))" by blast
    have indep: "typ_indep (avar_b 0) (rename_typ r T)" using H by simp
    show "ty_lit md h (rename_object_ctx r objctx_empty) [] (rename_lit r (lit_obj T ds))
      (rename_typ r (objlit_type md T))" using ty_lit_obj[OF K indep] by simp
  qed
  subgoal premises H for L e T U md g go A
  proof (intro allI impI)
    assume e: "e=[]"
    fix h assume "typing_map md r g h" "maps_self r h go"
    have eq: "\<forall>x. x |\<notin>| L \<longrightarrow> tyq_typ [] (open_rec_typ 0 x T) (open_rec_typ 0 x U)"
      using H e by simp
    from map_type_eq[OF fin eq] obtain K where K: "\<forall>x. x |\<notin>| K \<longrightarrow>
      tyq_typ [] (open_rec_typ 0 x (rename_typ r T)) (open_rec_typ 0 x (rename_typ r U))" by blast
    show "ty_def md h (rename_object_ctx r go) [] (rename_def r (def_typ (typ_label_normal A) T))
      (rename_dec r (dec_typ (typ_label_normal A) U U))" using ty_def_typ[OF K] by simp
  qed
  subgoal by (auto intro: ty_def_fld typing_map_obj mapped_var[OF fin] typing_map_visible)
  subgoal premises H for L md g go S C e t T m
  proof (intro allI impI)
    assume e: "e=[]"
    fix h assume map: "typing_map md r g h" "maps_self r h go"
    have ih: "\<forall>z. z |\<notin>| L \<longrightarrow> (\<forall>x. x \<noteq> z \<longrightarrow> x |\<notin>| L \<longrightarrow>
      (\<forall>h'. typing_map md r (ctx_obj_met md g go z S x C) h' \<longrightarrow>
        ty_trm md h' objctx_empty [] (rename_trm r (open_rec_trm 0 z (open_rec_trm 1 x t)))
          (rename_typ r (open_rec_typ 0 z (open_rec_typ 1 x T)))))" using H e by auto
    from map_met_body[OF fin map ih] obtain K where K: "\<forall>z. z |\<notin>| K \<longrightarrow> (\<forall>x. x \<noteq> z \<longrightarrow> x |\<notin>| K \<longrightarrow>
      ty_trm md (ctx_obj_met md h (rename_object_ctx r go) z (rename_typ r S) x (rename_typ r C))
         objctx_empty [] (open_rec_trm 0 z (open_rec_trm 1 x (rename_trm r t)))
           (open_rec_typ 0 z (open_rec_typ 1 x (rename_typ r T))))" by blast
    show "ty_def md h (rename_object_ctx r go) [] (rename_def r (def_met m t))
      (rename_dec r (dec_met m C S T))" using ty_def_met[OF K] by simp
  qed
  subgoal by (auto intro: ty_defs_one)
  subgoal by (auto intro: ty_defs_cons simp: defs_hasnt_def)
  done

lemmas mapped_trm = mapped_terms_joint[THEN conjunct1, rule_format]
lemmas mapped_lit = mapped_terms_joint[THEN conjunct2, THEN conjunct1, rule_format]
lemmas mapped_def = mapped_terms_joint[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
lemmas mapped_defs = mapped_terms_joint[THEN conjunct2, THEN conjunct2, THEN conjunct2, rule_format]

lemma identity_on_context:
  assumes fixed_on: "\<And>x. x |\<in>| context_names g \<Longrightarrow> r x = x"
  shows "typing_map md r g g"
proof (unfold typing_map_def, intro conjI allI impI)
  fix x T
  assume b: "ctx_binds x T g"
  have "r x = x" "rename_typ r T = T"
    using lookup_context_names[OF b] fixed_on by (auto simp: fsubset_iff intro!: rename_noop_typ)
  then show "ty_var md g objctx_empty [] (r x) (rename_typ r T)" using ty_var_var[OF b] by simp
next
  fix x
  assume v: "ctx_vis g x"
  from v fixed_on[OF visible_context_names[OF v]] show "ctx_vis g (r x)" by simp
qed

lemma typing_map_inst:
  "typing_map md r g h \<Longrightarrow> ty_var md h objctx_empty [] (r x) (rename_typ r T)
   \<Longrightarrow> ctx_vis h (r x) \<Longrightarrow> typing_map md r (ctx_push g x k T) h"
  unfolding typing_map_def by (auto elim!: lookup_pushE visible_pushE)

lemma pick_one:
  fixes L F :: "var fset" and a :: var
  obtains x r where "x |\<notin>| L" "finite {v. r v \<noteq> v}" "r x = a"
    "\<And>v. v |\<in>| F \<Longrightarrow> r v = v"
proof -
  obtain x where x: "x |\<notin>| L |\<union>| F" by (rule outside_names)
  let ?r = "id(x := a)"
  have sub: "{v. ?r v \<noteq> v} \<subseteq> {x}" by auto
  have "finite {v. ?r v \<noteq> v}" by (rule finite_subset[OF sub]) simp
  with x show thesis by (intro that[of x ?r]) auto
qed

lemma pick_two:
  fixes L F :: "var fset" and a b :: var
  obtains x y r where "x |\<notin>| L" "y |\<notin>| L" "y \<noteq> x"
    "finite {v. r v \<noteq> v}" "r x = a" "r y = b"
    "\<And>v. v |\<in>| F \<Longrightarrow> r v = v"
proof -
  let ?F = "L |\<union>| F"
  obtain x where x: "x |\<notin>| ?F" by (rule outside_names)
  obtain y where y: "y |\<notin>| {|x|} |\<union>| ?F" by (rule outside_names)
  let ?r = "id(x := a, y := b)"
  have sub: "{v. ?r v \<noteq> v} \<subseteq> {x,y}" by auto
  have "finite {v. ?r v \<noteq> v}" by (rule finite_subset[OF sub]) simp
  with x y show thesis by (intro that[of x y ?r]) auto
qed

lemma instance_one:
  assumes arg: "ty_var md g objctx_empty [] a T" "ctx_vis g a"
  obtains x r where "x |\<notin>| L" "finite {v. r v \<noteq> v}" "r x = a"
    "\<And>v. v |\<in>| F \<Longrightarrow> r v = v"
    "typing_map md r (ctx_push g x k T) g"
proof -
  obtain x r where x: "x |\<notin>| L" and fin: "finite {v. r v \<noteq> v}" and a: "r x = a"
    and same: "\<And>v. v |\<in>| F |\<union>| context_names g |\<union>| fv_typ T \<Longrightarrow> r v = v"
    by (rule pick_one[where L=L and a=a and F="F |\<union>| context_names g |\<union>| fv_typ T"]) blast
  have base: "typing_map md r g g" using same by (auto intro!: identity_on_context)
  have ren: "rename_typ r T = T" using same by (auto intro!: rename_noop_typ)
  have lifted: "typing_map md r (ctx_push g x k T) g"
    by (rule typing_map_inst[OF base]) (use arg a ren in simp_all)
  show thesis by (rule that[OF x fin a _ lifted]) (use same in auto)
qed

lemma instantiate_subtype:
  assumes "ty_var md g objctx_empty [] a T" "ctx_vis g a"
    and "\<forall>x. x |\<notin>| L \<longrightarrow>
      subtyp md (ctx_push g x k T) objctx_empty [] (open_rec_typ 0 x S) (open_rec_typ 0 x U)"
  shows "subtyp md g objctx_empty [] (open_rec_typ 0 a S) (open_rec_typ 0 a U)"
proof -
  obtain x r where x: "x |\<notin>| L" and fin: "finite {v. r v \<noteq> v}"
    and rx: "r x = a" and id: "\<And>v. v |\<in>| fv_typ S |\<union>| fv_typ U \<Longrightarrow> r v = v"
    and maps: "typing_map md r (ctx_push g x k T) g"
    using instance_one[OF assms(1,2), of L "fv_typ S |\<union>| fv_typ U" k] by blast
  have ren: "rename_typ r S = S" "rename_typ r U = U"
    using id by (auto intro!: rename_noop_typ)
  have body: "subtyp md (ctx_push g x k T) objctx_empty [] (open_rec_typ 0 x S) (open_rec_typ 0 x U)"
    by (rule assms(3)[rule_format, OF x])
  from mapped_sub[OF fin maps body refl] show ?thesis by (simp add: rx ren)
qed

lemma instance_two:
  assumes arg: "ty_var md g objctx_empty [] a T" "ctx_vis g a"
    and recv: "ty_var md g objctx_empty [] b (open_rec_typ 0 a C)" "ctx_vis g b"
  obtains x y r where "x |\<notin>| L" "y |\<notin>| L" "y \<noteq> x"
    "finite {v. r v \<noteq> v}" "r x = a" "r y = b"
    "\<And>v. v |\<in>| F \<Longrightarrow> r v = v"
    "typing_map md r (ctx_push (ctx_push g x v_par T) y v_recv (open_rec_typ 0 x C)) g"
proof -
  obtain x y r where xy: "x |\<notin>| L" "y |\<notin>| L" "y \<noteq> x" "finite {v. r v \<noteq> v}" "r x = a" "r y = b"
    and fixed: "\<And>v. v |\<in>| F |\<union>| context_names g |\<union>| fv_typ T |\<union>| fv_typ C \<Longrightarrow> r v = v"
    by (rule pick_two[where L=L and a=a and b=b and F="F |\<union>| context_names g |\<union>| fv_typ T |\<union>| fv_typ C"]) blast
  have g: "typing_map md r g g" using fixed by (auto intro!: identity_on_context)
  have ren: "rename_typ r T = T" "rename_typ r C = C" using fixed by (auto intro!: rename_noop_typ)
  have argmap: "typing_map md r (ctx_push g x v_par T) g"
    by (rule typing_map_inst[OF g]) (use arg xy ren in simp_all)
  have maps: "typing_map md r (ctx_push (ctx_push g x v_par T) y v_recv (open_rec_typ 0 x C)) g"
    by (rule typing_map_inst[OF argmap]) (use recv xy ren in simp_all)
  show thesis by (rule that[OF xy _ maps]) (use fixed in auto)
qed

lemma instantiate_method_subtype:
  assumes arg: "ty_var md g objctx_empty [] a T" "ctx_vis g a"
    and recv: "ty_var md g objctx_empty [] b (open_rec_typ 0 a C)" "ctx_vis g b"
    and call: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>y. y \<noteq> x \<longrightarrow> y |\<notin>| L \<longrightarrow>
      subtyp md (ctx_push (ctx_push g x v_par T) y v_recv (open_rec_typ 0 x C)) objctx_empty []
        (open_rec_typ 0 x (open_rec_typ 1 y S)) (open_rec_typ 0 x (open_rec_typ 1 y U)))"
  shows "subtyp md g objctx_empty [] (open_rec_typ 0 a (open_rec_typ 1 b S)) (open_rec_typ 0 a (open_rec_typ 1 b U))"
proof -
  obtain x y r where xy: "x |\<notin>| L" "y |\<notin>| L" "y \<noteq> x"
    and fin: "finite {v. r v \<noteq> v}" and eq: "r x = a" "r y = b"
    and id: "\<And>v. v |\<in>| fv_typ S |\<union>| fv_typ U \<Longrightarrow> r v = v"
    and maps: "typing_map md r (ctx_push (ctx_push g x v_par T) y v_recv (open_rec_typ 0 x C)) g"
    using instance_two[OF arg recv, of L "fv_typ S |\<union>| fv_typ U"] by blast
  have ren: "rename_typ r S = S" "rename_typ r U = U"
    using id by (auto intro!: rename_noop_typ)
  have body: "subtyp md (ctx_push (ctx_push g x v_par T) y v_recv (open_rec_typ 0 x C)) objctx_empty []
    (open_rec_typ 0 x (open_rec_typ 1 y S)) (open_rec_typ 0 x (open_rec_typ 1 y U))"
    by (rule call[rule_format, OF xy(1,3,2)])
  from mapped_sub[OF fin maps body refl] show ?thesis by (simp add: eq ren)
qed

lemma subtyp_and_mono:
  assumes "subtyp md g objctx_empty e S S'" "subtyp md g objctx_empty e T T'"
  shows "subtyp md g objctx_empty e (typ_and S T) (typ_and S' T')"
  by (rule subtyp_and2[OF subtyp_trans[OF subtyp_and11 assms(1)] subtyp_trans[OF subtyp_and12 assms(2)]])

lemma subtyp_or_mono:
  assumes "subtyp md g objctx_empty e S S'" "subtyp md g objctx_empty e T T'"
  shows "subtyp md g objctx_empty e (typ_or S T) (typ_or S' T')"
  by (rule subtyp_or2[OF subtyp_trans[OF assms(1) subtyp_or11] subtyp_trans[OF assms(2) subtyp_or12]])

lemma strip_subtype_joint:
  "(ty_var md g go e x T \<longrightarrow> True) \<and>
   (subtyp md g go e S U \<longrightarrow> True) \<and>
   (ty_incap md g go e A B \<longrightarrow> subtyp md g go e A B)"
  apply (rule ty_var_subtyp_ty_incap.induct)
  apply (simp_all add: subtyp_refl subtyp_bot subtyp_top)
  subgoal by (meson subtyp_sel1 subtyp_trans)
  subgoal by (rule subtyp_and_mono; assumption)
  subgoal by (rule subtyp_or_mono; assumption)
  done

lemmas strip_subtype = strip_subtype_joint[THEN conjunct2, THEN conjunct2, rule_format]

lemma store_typed_mutable:
  assumes well: "well_stored md h ts" and typed: "ty_var md (store_context md ts) objctx_empty [] x T"
    and mut: "mode_has_mutability' md = True"
  shows "ty_var md (store_context md ts) objctx_empty [] x mutable_type"
proof -
  obtain K where K: "binds x K ts" using variable_typing_has_binding[OF typed] store_context_lookup by blast
  then obtain i where "stored_correct md (store_context md ts) x K i" using store_lookup[OF well] by blast
  with mut have "K \<noteq> stored_fun S U" for S U
    by (cases i; cases md) (auto simp: mode_has_mutability'_def mode_has_fun'_def)
  then obtain V where "K=stored_obj V" by (cases K) auto
  with K have "binds x (stored_obj V) ts" by simp
  then show ?thesis using mut by (rule stored_obj_mutable)
qed

lemma adapt_stored_value:
  assumes well: "well_stored md h ts"
    and v: "ty_var md (store_context md ts) objctx_empty [] y T"
    and adapt: "viewpoint_adapt md x (store_context md ts) objctx_empty [] T U"
  shows "ty_var md (store_context md ts) objctx_empty [] y U"
proof (cases "mode_viewpoint_adaptation' md")
  case mode_viewpoint_adaptation_same
  with v adapt show ?thesis by (simp add: viewpoint_adapt_def)
next
  case mode_viewpoint_adapt_mutability
  then have mut: "mode_has_mutability' md = True"
    by (cases md) (simp_all add: mode_viewpoint_adaptation'_def mode_has_mutability'_def)
  let ?G = "store_context md ts"
  from adapt mode_viewpoint_adapt_mutability obtain S B where strip: "ty_incap md ?G objctx_empty [] T S"
    and U: "U = typ_and S (typ_rcd (dec_typ mutable_label typ_bot
      (typ_or B (typ_sel (avar_f x) mutable_label (avar_b 0)))))"
    unfolding viewpoint_adapt_def by (auto elim: viewpoint_adapt_cap.cases)
  have "ty_var md ?G objctx_empty [] y S" by (rule ty_var_sub[OF v strip_subtype[OF strip]])
  moreover have "ty_var md ?G objctx_empty [] y
    (typ_rcd (dec_typ mutable_label typ_bot (typ_or B (typ_sel (avar_f x) mutable_label (avar_b 0)))))"
    by (rule ty_var_sub[OF store_typed_mutable[OF well v mut] subtyp_typ])
       (simp_all add: subtyp_refl subtyp_bot)
  ultimately show ?thesis unfolding U by (rule ty_var_and)
qed


lemma instantiate_body:
  assumes "ty_var md g objctx_empty [] a T" "ctx_vis g a"
    and "\<forall>x. x |\<notin>| L \<longrightarrow>
      ty_trm md (ctx_push g x k T) objctx_empty [] (open_rec_trm 0 x b) (open_rec_typ 0 x U)"
  shows "ty_trm md g objctx_empty [] (open_rec_trm 0 a b) (open_rec_typ 0 a U)"
proof -
  obtain x r where x: "x |\<notin>| L" and fin: "finite {v. r v \<noteq> v}"
    and rx: "r x = a" and id: "\<And>v. v |\<in>| fv_trm b |\<union>| fv_typ U \<Longrightarrow> r v = v"
    and maps: "typing_map md r (ctx_push g x k T) g"
    using instance_one[OF assms(1,2), of L "fv_trm b |\<union>| fv_typ U" k] by blast
  have ren: "rename_trm r b = b" "rename_typ r U = U"
    using id by (auto intro!: rename_noop_trm rename_noop_typ)
  have body: "ty_trm md (ctx_push g x k T) objctx_empty [] (open_rec_trm 0 x b) (open_rec_typ 0 x U)"
    by (rule assms(3)[rule_format, OF x])
  from mapped_trm[OF fin body refl maps] show ?thesis by (simp add: rx ren)
qed

lemma instantiate_let:
  assumes "ty_var md g objctx_empty [] a T" "ctx_vis g a"
    and "\<forall>x. x |\<notin>| L \<longrightarrow>
      ty_trm md (ctx_push g x v_let T) objctx_empty [] (open_rec_trm 0 x b) U"
  shows "ty_trm md g objctx_empty [] (open_rec_trm 0 a b) U"
proof -
  obtain x r where x: "x |\<notin>| L" and fin: "finite {v. r v \<noteq> v}"
    and rx: "r x = a" and id: "\<And>v. v |\<in>| fv_trm b |\<union>| fv_typ U \<Longrightarrow> r v = v"
    and maps: "typing_map md r (ctx_push g x v_let T) g"
    using instance_one[OF assms(1,2), of L "fv_trm b |\<union>| fv_typ U" v_let] by blast
  have ren: "rename_trm r b = b" "rename_typ r U = U"
    using id by (auto intro!: rename_noop_trm rename_noop_typ)
  have body: "ty_trm md (ctx_push g x v_let T) objctx_empty [] (open_rec_trm 0 x b) U"
    by (rule assms(3)[rule_format, OF x])
  from mapped_trm[OF fin body refl maps] show ?thesis by (simp add: rx ren)
qed

lemma unhide_map:
  "typing_map md r g h \<Longrightarrow> typing_map md r (ctx_hide g) h"
  unfolding typing_map_def by (auto elim!: lookup_hideE visible_hideE)

lemma invoke_typed_method:
  assumes method: "ty_def md g (objctx_heap x T) [] (def_met m b) (dec_met m C S U)"
    and arg: "ty_var md g objctx_empty [] z S" "ctx_vis g z"
    and recv: "ty_var md g objctx_empty [] x (open_rec_typ 0 z C)" "ctx_vis g x"
    and shape: "ty_var md g objctx_empty [] x (open_rec_typ 0 x T)"
  shows "ty_trm md g objctx_empty [] (open_rec_trm 0 z (open_rec_trm 1 x b))
    (open_rec_typ 0 z (open_rec_typ 1 x U))"
proof -
  obtain L where body: "\<forall>a. a |\<notin>| L \<longrightarrow> (\<forall>c. c \<noteq> a \<longrightarrow> c |\<notin>| L \<longrightarrow>
    ty_trm md (ctx_obj_met md g (objctx_heap x T) a S c C) objctx_empty []
      (open_rec_trm 0 a (open_rec_trm 1 c b)) (open_rec_typ 0 a (open_rec_typ 1 c U)))"
    using method by (cases rule: ty_def.cases) auto
  obtain a c r where fresh: "a |\<notin>| L" "c |\<notin>| L" "c \<noteq> a"
    and fin: "finite {v. r v \<noteq> v}" and r: "r a = z" "r c = x"
    and id: "\<And>v. v |\<in>| context_names g |\<union>| fv_typ C |\<union>| fv_typ S |\<union>|
                         fv_typ T |\<union>| fv_typ U |\<union>| fv_trm b \<Longrightarrow> r v = v"
    by (rule pick_two[where L=L and a=z and b=x and F="context_names g |\<union>| fv_typ C |\<union>| fv_typ S |\<union>| fv_typ T |\<union>| fv_typ U |\<union>| fv_trm b"]) blast
  have ren: "rename_typ r S = S" "rename_typ r C = C" "rename_typ r T = T"
      "rename_typ r U = U" "rename_trm r b = b" "r x = x"
    using id visible_context_names[OF recv(2)]
    by (auto intro!: rename_noop_typ rename_noop_trm)
  let ?G = "if mode_visibility' md = mode_visibility_hide_method then ctx_hide g else g"
  have base: "typing_map md r g g" using id by (auto intro!: identity_on_context)
  have vis: "typing_map md r ?G g" using base by (simp add: unhide_map)
  have mapped_arg: "typing_map md r (ctx_push ?G a v_par S) g"
    by (rule typing_map_inst[OF vis]) (use arg r ren in simp_all)
  let ?C = "typ_and (open_rec_typ 0 a C) (typ_and (open_rec_typ 0 x T) (open_rec_typ 0 c T))"
  have typed_recv: "ty_var md g objctx_empty [] (r c) (rename_typ r ?C)"
    using recv(1) shape by (simp add: r ren ty_var_and)
  have maps: "typing_map md r (ctx_obj_met md g (objctx_heap x T) a S c C) g"
    using typing_map_inst[OF mapped_arg typed_recv, of v_recv] recv(2)
    by (simp add: ctx_obj_met_def r Let_def)
  have typed: "ty_trm md (ctx_obj_met md g (objctx_heap x T) a S c C) objctx_empty []
      (open_rec_trm 0 a (open_rec_trm 1 c b)) (open_rec_typ 0 a (open_rec_typ 1 c U))"
    by (rule body[rule_format, OF fresh(1,3,2)])
  show ?thesis using mapped_trm[OF fin typed refl maps] by (simp add: r ren)
qed

definition ctx_extension where
  "ctx_extension g h \<longleftrightarrow> more_bindings g h \<and> more_visible g h"

lemma ctx_extension_refl: "ctx_extension g g"
  by (simp add: ctx_extension_def more_bindings_def more_visible_def)

lemma ctx_extension_trans:
  "ctx_extension g h \<Longrightarrow> ctx_extension h j \<Longrightarrow> ctx_extension g j"
  unfolding ctx_extension_def more_bindings_def more_visible_def by blast

lemma ctx_extension_push:
  "ctx_extension g h \<Longrightarrow> ctx_extension (ctx_push g x k T) (ctx_push h x k T)"
  unfolding ctx_extension_def by (auto intro: more_bindings_push more_visible_push)

lemma fresh_ctx_extension:
  assumes "x |\<notin>| context_names g"
  shows "ctx_extension g (ctx_push g x k T)"
  using assms unfolding ctx_extension_def more_bindings_def more_visible_def
  by (metis lookup_context_names visible_context_names ctx_binds.intros(2) ctx_vis.intros(2))

lemma rename_id [simp]:
  "rename_trm id t = t" "rename_typ id T = T" "rename_defs id ds = ds"
  by (simp_all add: rename_noop_trm rename_noop_typ rename_noop_defs)

lemma extension_map:
  "ctx_extension g h \<Longrightarrow> typing_map md id g h"
  unfolding ctx_extension_def more_bindings_def more_visible_def typing_map_def by (auto intro: ty_var_var)

lemma weakening_trm:
  "ty_trm md g objctx_empty [] t T \<Longrightarrow> ctx_extension g h \<Longrightarrow> ty_trm md h objctx_empty [] t T"
  using mapped_trm[of id md g objctx_empty "[]" t T h] by (simp add: extension_map)

lemma weakening_defs_heap:
  "ty_defs md g (objctx_heap x A) [] ds T \<Longrightarrow> ctx_extension g h
    \<Longrightarrow> ty_defs md h (objctx_heap x A) [] ds T"
  using mapped_defs[of id md g "objctx_heap x A" "[]" ds T h] by (simp add: extension_map)

lemma instantiate_body:
  assumes "ty_var md g objctx_empty [] a T" "ctx_vis g a"
    and "\<forall>x. x |\<notin>| L \<longrightarrow>
      ty_trm md (ctx_push g x k T) objctx_empty [] (open_rec_trm 0 x b) (open_rec_typ 0 x U)"
  shows "ty_trm md g objctx_empty [] (open_rec_trm 0 a b) (open_rec_typ 0 a U)"
proof -
  obtain x r where x: "x |\<notin>| L" and fin: "finite {v. r v \<noteq> v}"
    and rx: "r x = a" and id: "\<And>v. v |\<in>| fv_trm b |\<union>| fv_typ U \<Longrightarrow> r v = v"
    and maps: "typing_map md r (ctx_push g x k T) g"
    using instance_one[OF assms(1,2), of L "fv_trm b |\<union>| fv_typ U" k] by blast
  have ren: "rename_trm r b = b" "rename_typ r U = U"
    using id by (auto intro!: rename_noop_trm rename_noop_typ)
  have body: "ty_trm md (ctx_push g x k T) objctx_empty [] (open_rec_trm 0 x b) (open_rec_typ 0 x U)"
    by (rule assms(3)[rule_format, OF x])
  from mapped_trm[OF fin body refl maps] show ?thesis by (simp add: rx ren)
qed

lemma instantiate_let:
  assumes "ty_var md g objctx_empty [] a T" "ctx_vis g a"
    and "\<forall>x. x |\<notin>| L \<longrightarrow>
      ty_trm md (ctx_push g x v_let T) objctx_empty [] (open_rec_trm 0 x b) U"
  shows "ty_trm md g objctx_empty [] (open_rec_trm 0 a b) U"
proof -
  obtain x r where x: "x |\<notin>| L" and fin: "finite {v. r v \<noteq> v}"
    and rx: "r x = a" and id: "\<And>v. v |\<in>| fv_trm b |\<union>| fv_typ U \<Longrightarrow> r v = v"
    and maps: "typing_map md r (ctx_push g x v_let T) g"
    using instance_one[OF assms(1,2), of L "fv_trm b |\<union>| fv_typ U" v_let] by blast
  have ren: "rename_trm r b = b" "rename_typ r U = U"
    using id by (auto intro!: rename_noop_trm rename_noop_typ)
  have body: "ty_trm md (ctx_push g x v_let T) objctx_empty [] (open_rec_trm 0 x b) U"
    by (rule assms(3)[rule_format, OF x])
  from mapped_trm[OF fin body refl maps] show ?thesis by (simp add: rx ren)
qed

lemma unhide_map:
  "typing_map md r g h \<Longrightarrow> typing_map md r (ctx_hide g) h"
  unfolding typing_map_def by (auto elim!: lookup_hideE visible_hideE)

lemma invoke_typed_method:
  assumes method: "ty_def md g (objctx_heap x T) [] (def_met m b) (dec_met m C S U)"
    and arg: "ty_var md g objctx_empty [] z S" "ctx_vis g z"
    and recv: "ty_var md g objctx_empty [] x (open_rec_typ 0 z C)" "ctx_vis g x"
    and shape: "ty_var md g objctx_empty [] x (open_rec_typ 0 x T)"
  shows "ty_trm md g objctx_empty [] (open_rec_trm 0 z (open_rec_trm 1 x b))
    (open_rec_typ 0 z (open_rec_typ 1 x U))"
proof -
  obtain L where body: "\<forall>a. a |\<notin>| L \<longrightarrow> (\<forall>c. c \<noteq> a \<longrightarrow> c |\<notin>| L \<longrightarrow>
    ty_trm md (ctx_obj_met md g (objctx_heap x T) a S c C) objctx_empty []
      (open_rec_trm 0 a (open_rec_trm 1 c b)) (open_rec_typ 0 a (open_rec_typ 1 c U)))"
    using method by (cases rule: ty_def.cases) auto
  let ?F = "context_names g |\<union>| fv_typ C |\<union>| fv_typ S |\<union>| fv_typ T |\<union>| fv_typ U |\<union>| fv_trm b"
  obtain a c r where fresh: "a |\<notin>| L" "c |\<notin>| L" "c \<noteq> a"
    and fin: "finite {v. r v \<noteq> v}" and r: "r a = z" "r c = x"
    and id: "\<And>v. v |\<in>| ?F \<Longrightarrow> r v = v"
    by (rule pick_two[where L=L and F="?F" and a=z and b=x])
  have ren: "rename_typ r S = S" "rename_typ r C = C" "rename_typ r T = T"
      "rename_typ r U = U" "rename_trm r b = b" "r x = x"
    using id visible_context_names[OF recv(2)]
    by (auto intro!: rename_noop_typ rename_noop_trm)
  let ?G = "if mode_visibility' md = mode_visibility_hide_method then ctx_hide g else g"
  have base: "typing_map md r g g" using id by (auto intro!: identity_on_context)
  have vis: "typing_map md r ?G g" using base by (simp add: unhide_map)
  have mapped_arg: "typing_map md r (ctx_push ?G a v_par S) g"
    by (rule typing_map_inst[OF vis]) (use arg r ren in simp_all)
  let ?C = "typ_and (open_rec_typ 0 a C) (typ_and (open_rec_typ 0 x T) (open_rec_typ 0 c T))"
  have typed_recv: "ty_var md g objctx_empty [] (r c) (rename_typ r ?C)"
    using recv(1) shape by (simp add: r ren ty_var_and)
  have maps: "typing_map md r (ctx_obj_met md g (objctx_heap x T) a S c C) g"
    using typing_map_inst[OF mapped_arg typed_recv, of v_recv] recv(2)
    by (simp add: ctx_obj_met_def r Let_def)
  have typed: "ty_trm md (ctx_obj_met md g (objctx_heap x T) a S c C) objctx_empty []
      (open_rec_trm 0 a (open_rec_trm 1 c b)) (open_rec_typ 0 a (open_rec_typ 1 c U))"
    by (rule body[rule_format, OF fresh(1,3,2)])
  show ?thesis using mapped_trm[OF fin typed refl maps] by (simp add: r ren)
qed

inductive heap_atom for md h ts x where
  atom_fld:
    "binds x (stored_obj V) ts \<Longrightarrow> binds x (item_obj ds) h \<Longrightarrow> defs_has ds (def_fld a (avar_f v)) \<Longrightarrow>
     dec_fld a W W \<in> set (declarations_of (open_rec_typ 0 x V)) \<Longrightarrow>
     ty_var md (store_context md ts) objctx_empty [] v W \<Longrightarrow>
     subtyp md (store_context md ts) objctx_empty [] S W \<Longrightarrow>
     subtyp md (store_context md ts) objctx_empty [] W T \<Longrightarrow>
     heap_atom md h ts x (typ_rcd (dec_fld a S T))"
| atom_fun:
    "binds x (item_fun b) h \<Longrightarrow>
     (\<And>z. ty_var md (store_context md ts) objctx_empty [] z S \<Longrightarrow>
       ty_trm md (store_context md ts) objctx_empty [] (open_rec_trm 0 z b) (open_rec_typ 0 z T)) \<Longrightarrow>
     heap_atom md h ts x (typ_fun S T)"
| atom_met:
    "binds x (item_obj ds) h \<Longrightarrow> defs_has ds (def_met m b) \<Longrightarrow>
     (\<And>z. ty_var md (store_context md ts) objctx_empty [] z S \<Longrightarrow>
       ty_var md (store_context md ts) objctx_empty [] x (open_rec_typ 0 z C) \<Longrightarrow>
       ty_trm md (store_context md ts) objctx_empty [] (open_rec_trm 0 z (open_rec_trm 1 x b))
         (open_rec_typ 0 z (open_rec_typ 1 x T))) \<Longrightarrow>
     heap_atom md h ts x (typ_rcd (dec_met m C S T))"

inductive_cases heap_fieldE: "heap_atom md h ts x (typ_rcd (dec_fld a S T))"
inductive_cases heap_functionE: "heap_atom md h ts x (typ_fun S T)"
inductive_cases heap_methodE: "heap_atom md h ts x (typ_rcd (dec_met m C S T))"

lemma heap_atoms_closed:
  assumes ok: "well_stored md h ts"
  shows "closed_atoms (member_at md ts) (heap_atom md h ts) md (store_context md ts)"
proof (unfold closed_atoms_def, intro allI impI)
  let ?G = "store_context md ts"
  let ?M = "member_at md ts"
  fix x S T
  assume step: "head_sub ?M md ?G S T" and src: "heap_atom md h ts x S"
  from step show "heap_atom md h ts x T"
  proof (cases rule: head_sub.cases)
    case (head_fld S' S T T' a)
    from src head_fld obtain V ds v W where
      bind: "binds x (stored_obj V) ts" "binds x (item_obj ds) h" "defs_has ds (def_fld a (avar_f v))"
        "dec_fld a W W \<in> set (declarations_of (open_rec_typ 0 x V))" "ty_var md ?G objctx_empty [] v W"
      and s: "subtyp md ?G objctx_empty [] S W" and t: "subtyp md ?G objctx_empty [] W T"
      by (auto elim: heap_fieldE)
    from head_fld have s': "subtyp md ?G objctx_empty [] S' S" and t': "subtyp md ?G objctx_empty [] T T'"
      by (auto intro: exact_sub_sound[OF stored_exact_member[OF ok]])
    from atom_fld[OF bind subtyp_trans[OF s' s] subtyp_trans[OF t t']] head_fld show ?thesis by simp
  next
    case (head_fun S' S L T T')
    from src head_fun obtain b where b: "binds x (item_fun b) h"
      and body: "\<And>z. ty_var md ?G objctx_empty [] z S \<Longrightarrow>
        ty_trm md ?G objctx_empty [] (open_rec_trm 0 z b) (open_rec_typ 0 z T)"
      by (auto elim: heap_functionE)
    from head_fun have cast: "subtyp md ?G objctx_empty [] S' S"
      by (auto intro: exact_sub_sound[OF stored_exact_member[OF ok]])
    have ret: "\<forall>z. z |\<notin>| L \<longrightarrow>
      subtyp md (ctx_push ?G z v_par S') objctx_empty [] (open_rec_typ 0 z T) (open_rec_typ 0 z T')"
      using head_fun by blast
    have "heap_atom md h ts x (typ_fun S' T')"
    proof (rule atom_fun[OF b])
      fix z
      assume arg: "ty_var md ?G objctx_empty [] z S'"
      have call: "ty_trm md ?G objctx_empty [] (open_rec_trm 0 z b) (open_rec_typ 0 z T)"
        by (rule body[OF ty_var_sub[OF arg cast]])
      show "ty_trm md ?G objctx_empty [] (open_rec_trm 0 z b) (open_rec_typ 0 z T')"
        by (rule ty_trm_sub[OF call instantiate_subtype[OF arg store_typed_visible[OF arg] ret]])
    qed
    with head_fun show ?thesis by simp
  next
    case (head_met S' S L C' C T T' m)
    from src head_met obtain ds b where d: "binds x (item_obj ds) h" "defs_has ds (def_met m b)"
      and body: "\<And>z. ty_var md ?G objctx_empty [] z S \<Longrightarrow> ty_var md ?G objctx_empty [] x (open_rec_typ 0 z C) \<Longrightarrow>
       ty_trm md ?G objctx_empty [] (open_rec_trm 0 z (open_rec_trm 1 x b)) (open_rec_typ 0 z (open_rec_typ 1 x T))"
      by (auto elim: heap_methodE)
    from head_met have cast: "subtyp md ?G objctx_empty [] S' S"
      by (auto intro: exact_sub_sound[OF stored_exact_member[OF ok]])
    have recv: "\<forall>z. z |\<notin>| L \<longrightarrow> subtyp md (ctx_push ?G z v_par S') objctx_empty []
      (open_rec_typ 0 z C') (open_rec_typ 0 z C)" using head_met by blast
    have ret: "\<forall>z. z |\<notin>| L \<longrightarrow> (\<forall>y. y \<noteq> z \<longrightarrow> y |\<notin>| L \<longrightarrow>
      subtyp md (ctx_push (ctx_push ?G z v_par S') y v_recv (open_rec_typ 0 z C')) objctx_empty []
        (open_rec_typ 0 z (open_rec_typ 1 y T)) (open_rec_typ 0 z (open_rec_typ 1 y T')))"
      using head_met by blast
    have "heap_atom md h ts x (typ_rcd (dec_met m C' S' T'))"
    proof (rule atom_met[OF d])
      fix z
      assume arg: "ty_var md ?G objctx_empty [] z S'" and rc: "ty_var md ?G objctx_empty [] x (open_rec_typ 0 z C')"
      have v: "ctx_vis ?G z" "ctx_vis ?G x" using arg rc by (auto intro: store_typed_visible)
      have a: "ty_var md ?G objctx_empty [] z S" by (rule ty_var_sub[OF arg cast])
      have c: "ty_var md ?G objctx_empty [] x (open_rec_typ 0 z C)"
        by (rule ty_var_sub[OF rc instantiate_subtype[OF arg v(1) recv]])
      show "ty_trm md ?G objctx_empty [] (open_rec_trm 0 z (open_rec_trm 1 x b)) (open_rec_typ 0 z (open_rec_typ 1 x T'))"
        by (rule ty_trm_sub[OF body[OF a c] instantiate_method_subtype[OF arg v(1) rc v(2) ret]])
    qed
    with head_met show ?thesis by simp
  qed
qed


lemma store_decl_contract:
  assumes obj: "binds x (stored_obj V) ts" "binds x (item_obj ds) h"
    and defs: "ty_defs md (store_context md ts) (objctx_heap x V) [] ds (open_rec_typ 0 x V)"
    and indep: "typ_indep (avar_b 0) V"
    and mem: "D \<in> set (declarations_of (open_rec_typ 0 x V))"
  shows "supports (member_at md ts) (heap_atom md h ts) md (store_context md ts) x r (typ_rcd D)"
proof -
  let ?G = "store_context md ts"
  let ?P = "heap_atom md h ts"
  from typed_defs_shape[OF defs] mem have distinct: "distinct (map dec_name (declarations_of (open_rec_typ 0 x V)))"
     and witness: "\<exists>d. defs_has ds d \<and> ty_def md ?G (objctx_heap x V) [] d D" by blast+
  then obtain d where hit: "defs_has ds d" and d: "ty_def md ?G (objctx_heap x V) [] d D" by blast
  show ?thesis
  proof (cases D)
    case (dec_typ A S T)
    then obtain a where A: "A = typ_label_normal a" and eq: "S = T" using typed_def_forces_concrete[OF d] by auto
    with dec_typ mem have "dec_typ (typ_label_normal a) S S \<in> set (declarations_of (open_rec_typ 0 x V))" by simp
    from stored_normal_member[OF obj(1) this distinct] A eq dec_typ show ?thesis
      by (auto simp: normal_support_iff member_bounds_def exact_sub.exact_refl)
  next
    case (dec_fld a S T)
    with d obtain v where d': "d = def_fld a (avar_f v)" and W: "S = T"
      and v: "ty_var md ?G objctx_empty [] v S"
      by (cases rule: ty_def.cases) auto
    have dh: "defs_has ds (def_fld a (avar_f v))" using d' hit by simp
    have m: "dec_fld a S S \<in> set (declarations_of (open_rec_typ 0 x V))" using mem W dec_fld by simp
    have P: "?P x (typ_rcd (dec_fld a S S))" by (rule atom_fld[OF obj dh m v subtyp_refl subtyp_refl])
    show ?thesis unfolding dec_fld W by (rule support_field) (use P W in simp)
  next
    case (dec_met m C S T)
    with typed_def_forces_concrete[OF d] obtain b where d': "d = def_met m b" by auto
    have dh: "defs_has ds (def_met m b)" using d' hit by simp
    have tm: "ty_def md ?G (objctx_heap x V) [] (def_met m b) (dec_met m C S T)"
      using d d' dec_met by simp
    have P: "?P x (typ_rcd (dec_met m C S T))"
    proof (rule atom_met[OF obj(2) dh])
      fix z
      assume arg: "ty_var md ?G objctx_empty [] z S" and rec: "ty_var md ?G objctx_empty [] x (open_rec_typ 0 z C)"
      show "ty_trm md ?G objctx_empty [] (open_rec_trm 0 z (open_rec_trm 1 x b)) (open_rec_typ 0 z (open_rec_typ 1 x T))"
        by (rule invoke_typed_method[OF tm arg store_typed_visible[OF arg] rec store_typed_visible[OF rec] stored_obj_open[OF obj(1) indep]])
    qed
    show ?thesis unfolding dec_met by (rule support_method) (use P in simp)
  qed
qed
lemma stored_contract_exact:
  assumes ok: "well_stored md h ts"
  shows "exact_context (member_at md ts) (heap_atom md h ts) md (store_context md ts)"
proof (unfold exact_context_def, rule conjI)
  show "closed_atoms (member_at md ts) (heap_atom md h ts) md (store_context md ts)"
    by (rule heap_atoms_closed[OF ok])
  let ?G = "store_context md ts"
  let ?S = "supports (member_at md ts) (heap_atom md h ts) md ?G"
  show "\<forall>x T. ctx_binds x T ?G \<longrightarrow>
    (\<forall>r. ?S x r T) \<and> (mode_has_mutability' md = True \<longrightarrow> member_at md ts x mutable_label = Some typ_bot)"
  proof (intro allI impI)
  fix x T
  assume bind: "ctx_binds x T ?G"
  then obtain K where x: "binds x K ts" and T: "T = stored_as md K"
    using store_context_lookup by blast
  from store_lookup[OF ok x] obtain i where i: "binds x i h"
    and good: "stored_correct md ?G x K i" by blast
  show "(\<forall>r. ?S x r T) \<and>
    (mode_has_mutability' md = True \<longrightarrow> member_at md ts x mutable_label = Some typ_bot)"
  proof (rule conjI)
  show "\<forall>r. ?S x r T"
  proof (cases K)
    case (stored_obj V)
    then obtain ds where obj: "binds x (stored_obj V) ts" "binds x (item_obj ds) h"
      and defs: "ty_defs md ?G (objctx_heap x V) [] ds (open_rec_typ 0 x V)"
      and indep: "typ_indep (avar_b 0) V"
      using x i good by (cases i) auto
    let ?U = "open_rec_typ 0 x V"
    have tree: "declaration_tree ?U" using typed_defs_shape[OF defs] by blast
    have support: "\<And>r. ?S x r ?U"
      by (rule supports_declaration_tree[OF tree]) (rule store_decl_contract[OF obj defs indep])
    have box: "\<And>r. ?S x r (typ_bnd V)" using support by (intro support_box) blast
    show ?thesis
    proof
      fix r
      show "?S x r T"
      proof (cases "mode_has_mutability' md")
        case True
        have mut: "mode_has_mutability' md = True" using True by simp
        have "?S x r mutable_type" by (rule support_cap[OF mut bottom_member_bounds])
        with T stored_obj mutable_obj_type[OF mut, of V] box show ?thesis
          by (auto intro: support_and)
      next
        case False
        then have "mode_objlit_refcaps' md = mode_objlit_refcaps_none"
          by (cases md) (simp_all add: mode_objlit_refcaps'_def mode_has_mutability'_def)
        with box T stored_obj show ?thesis by (auto intro: support_top support_and)
      qed
    qed
  next
    case (stored_fun S U)
    then obtain b where b: "binds x (item_fun b) h" using i good by (cases i) auto
    from stored_fun b good i obtain L where body: "\<forall>z. z |\<notin>| L \<longrightarrow> ty_trm md
      (ctx_push ?G z v_par S) objctx_empty [] (open_rec_trm 0 z b) (open_rec_typ 0 z U)"
      by (auto simp: binds_def)
    have atom: "heap_atom md h ts x (typ_fun S U)"
    proof (rule atom_fun[OF b])
      fix z assume z: "ty_var md ?G objctx_empty [] z S"
      show "ty_trm md ?G objctx_empty [] (open_rec_trm 0 z b) (open_rec_typ 0 z U)"
        by (rule instantiate_body[OF z store_typed_visible[OF z] body])
    qed
    have "\<forall>r. ?S x r (typ_fun S U)" by (intro allI support_function) (rule atom)
    with stored_fun T show ?thesis by simp
  qed
  show "mode_has_mutability' md = True \<longrightarrow> member_at md ts x mutable_label = Some typ_bot"
  proof
  assume mut: "mode_has_mutability' md = True"
  from good mut have "K \<noteq> stored_fun S U" for S U
    by (cases i; cases md) (auto simp: mode_has_mutability'_def mode_has_fun'_def)
  then obtain V where "K = stored_obj V" by (cases K) auto
  with x mut show "member_at md ts x mutable_label = Some typ_bot" by (simp add: member_at_def binds_def)
  qed
  qed
  qed
qed

theorem soundness_initial:
  "(\<forall>n x. open_rec_trm n x t = t) \<Longrightarrow> (\<forall>n x. open_rec_typ n x tT = tT) \<Longrightarrow>
   ty_trm md ctx_empty objctx_empty [] t tT \<Longrightarrow>
   \<exists>c. config_initial t c \<and> ((\<exists>n ca. answer ca \<and> red_closure c n ca) \<or>
    (\<forall>n. \<exists>cn. red_closure c n cn))"
  sorry
end
