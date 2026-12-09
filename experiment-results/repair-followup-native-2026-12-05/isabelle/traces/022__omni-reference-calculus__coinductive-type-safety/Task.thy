theory Task
  imports Main
begin

datatype dtyp = TVar nat | Arr dtyp dtyp | TRef dtyp | TInt | TUnit
datatype trm = BV nat | FV nat | Abs trm | App trm trm | EUnit | Num nat | Loc nat | Ref trm | Get trm | Put trm trm | Rand trm

fun oprec where
  "oprec k u (BV i) = (if k=i then u else BV i)"
| "oprec k u (FV x) = FV x" | "oprec k u (Abs t) = Abs (oprec (Suc k) u t)"
| "oprec k u (App t v) = App (oprec k u t) (oprec k u v)"
| "oprec k u (EUnit) = EUnit"
| "oprec k u (Num t) = Num t"
| "oprec k u (Loc t) = Loc t"
| "oprec k u (Ref t) = Ref (oprec k u t)"
| "oprec k u (Get t) = Get (oprec k u t)"
| "oprec k u (Put t v) = Put (oprec k u t) (oprec k u v)"
| "oprec k u (Rand t) = Rand (oprec k u t)"
abbreviation opn where "opn t u \<equiv> oprec 0 u t"
inductive lc where
  lc_var: "lc (FV x)"
| lc_abs: "finite L \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> lc (opn t (FV x))) \<Longrightarrow> lc (Abs t)"
| lc_app: "lc t \<Longrightarrow> lc v \<Longrightarrow> lc (App t v)"
| lc_unit: "lc EUnit" | lc_int: "lc (Num n)" | lc_loc: "lc (Loc l)"
| lc_ref: "lc t \<Longrightarrow> lc (Ref t)" | lc_get: "lc t \<Longrightarrow> lc (Get t)"
| lc_set: "lc t \<Longrightarrow> lc v \<Longrightarrow> lc (Put t v)" | lc_rand: "lc t \<Longrightarrow> lc (Rand t)"

type_synonym 'a env = "(nat \<times> 'a) list"
type_synonym sto = "trm env"
type_synonym phi = "dtyp env"
abbreviation env_ok where "env_ok e \<equiv> distinct (map fst e)"
abbreviation binds where "binds x v e \<equiv> map_of e x = Some v"
inductive sto_ok where
  sto_nil: "sto_ok []"
| sto_push: "sto_ok m \<Longrightarrow> lc t \<Longrightarrow> sto_ok ((l,t)#m)"

inductive typing :: "phi \<Rightarrow> phi \<Rightarrow> trm \<Rightarrow> dtyp \<Rightarrow> bool" where
  t_var: "env_ok e \<Longrightarrow> binds x t e \<Longrightarrow> typing e y (FV x) t"
| t_abs: "finite L \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> typing ((x,u)#e) y (opn t (FV x)) b) \<Longrightarrow> typing e y (Abs t) (Arr u b)"
| t_app: "typing e y t (Arr a b) \<Longrightarrow> typing e y v a \<Longrightarrow> typing e y (App t v) b"
| t_unit: "env_ok e \<Longrightarrow> typing e y EUnit TUnit"
| t_num: "env_ok e \<Longrightarrow> typing e y (Num n) TInt"
| t_loc: "env_ok e \<Longrightarrow> binds l t y \<Longrightarrow> typing e y (Loc l) (TRef t)"
| t_ref: "typing e y t a \<Longrightarrow> typing e y (Ref t) (TRef a)"
| t_get: "typing e y t (TRef a) \<Longrightarrow> typing e y (Get t) a"
| t_put: "typing e y t (TRef a) \<Longrightarrow> typing e y v a \<Longrightarrow> typing e y (Put t v) TUnit"
| t_rand: "typing e y t TInt \<Longrightarrow> typing e y (Rand t) TInt"
inductive is_val where
  v_abs: "lc (Abs t) \<Longrightarrow> is_val (Abs t)" | v_unit: "is_val EUnit"
| v_num: "is_val (Num n)" | v_loc: "is_val (Loc l)"
definition sto_typing where "sto_typing y m \<longleftrightarrow> sto_ok m \<and>
  (\<forall>l. l \<notin> set (map fst m) \<longrightarrow> l \<notin> set (map fst y)) \<and>
  (\<forall>l a. binds l a y \<longrightarrow> (\<exists>t. is_val t \<and> binds l t m \<and> typing [] y t a))"
type_synonym conf = "trm \<times> sto"
(* The binder order in set_s lets Isabelle2025 derive the coinduction rule. *)
coinductive coomnibig :: "conf \<Rightarrow> (conf \<Rightarrow> bool) \<Rightarrow> bool" where
  val_s: "is_val (fst c) \<Longrightarrow> P c \<Longrightarrow> coomnibig c P"
| beta_s: "sto_ok m \<Longrightarrow> lc (Abs t) \<Longrightarrow> is_val v \<Longrightarrow> coomnibig (opn t v,m) P \<Longrightarrow> coomnibig (App (Abs t) v,m) P"
| rand_s: "(\<And>i. i < max n 1 \<Longrightarrow> P (Num i,m)) \<Longrightarrow> coomnibig (Rand (Num n),m) P"
| ref_s: "sto_ok m \<Longrightarrow> is_val t \<Longrightarrow> (\<And>l. l \<notin> set (map fst m) \<Longrightarrow> P (Loc l,(l,t)#m)) \<Longrightarrow> coomnibig (Ref t,m) P"
| get_s: "sto_ok m \<Longrightarrow> binds l t m \<Longrightarrow> P (t,m) \<Longrightarrow> coomnibig (Get (Loc l),m) P"
| set_s: "sto_ok m \<Longrightarrow> is_val v \<Longrightarrow> P (EUnit,(l,v)#m) \<Longrightarrow> coomnibig (Put (Loc l) v,m) P" for l m P v
| app_1: "\<not> is_val t \<Longrightarrow> coomnibig (t,m) Q \<Longrightarrow> (\<And>w m'. Q (w,m') \<Longrightarrow> coomnibig (App w v,m') P) \<Longrightarrow> coomnibig (App t v,m) P"
| app_2: "is_val t \<Longrightarrow> \<not> is_val v \<Longrightarrow> coomnibig (v,m) Q \<Longrightarrow> (\<And>w m'. Q (w,m') \<Longrightarrow> coomnibig (App t w,m') P) \<Longrightarrow> coomnibig (App t v,m) P"
| ref_1: "\<not> is_val t \<Longrightarrow> coomnibig (t,m) Q \<Longrightarrow> (\<And>w m'. Q (w,m') \<Longrightarrow> coomnibig (Ref w,m') P) \<Longrightarrow> coomnibig (Ref t,m) P"
| get_1: "coomnibig (t,m) Q \<Longrightarrow> (\<And>w m'. Q (w,m') \<Longrightarrow> coomnibig (Get w,m') P) \<Longrightarrow> coomnibig (Get t,m) P"
| set_1: "\<not> is_val t \<Longrightarrow> coomnibig (t,m) Q \<Longrightarrow> (\<And>w m'. Q (w,m') \<Longrightarrow> coomnibig (Put w v,m') P) \<Longrightarrow> coomnibig (Put t v,m) P"
| set_2: "is_val t \<Longrightarrow> \<not> is_val v \<Longrightarrow> coomnibig (v,m) Q \<Longrightarrow> (\<And>w m'. Q (w,m') \<Longrightarrow> coomnibig (Put t w,m') P) \<Longrightarrow> coomnibig (Put t v,m) P"
| rand_1: "\<not> is_val t \<Longrightarrow> coomnibig (t,m) Q \<Longrightarrow> (\<And>w m'. Q (w,m') \<Longrightarrow> coomnibig (Rand w,m') P) \<Longrightarrow> coomnibig (Rand t,m) P"

definition extends_e where "extends_e e f \<longleftrightarrow> (\<forall>x v. binds x v e \<longrightarrow> binds x v f)"
definition post :: "phi \<Rightarrow> dtyp \<Rightarrow> conf \<Rightarrow> bool" where
  "post y a c \<longleftrightarrow> (\<exists>z. extends_e y z \<and> sto_typing z (snd c) \<and> is_val (fst c) \<and> typing [] z (fst c) a)"
definition coomnibig_soundness where "coomnibig_soundness \<longleftrightarrow> (\<forall>m t y a. sto_typing y m \<longrightarrow> typing [] y t a \<longrightarrow> coomnibig (t,m) (post y a))"

lemma typing_lc: "typing e y t a \<Longrightarrow> lc t"
  by (induction rule: typing.induct) (auto intro: lc.intros)

lemma val_lc: "is_val t \<Longrightarrow> lc t"
  by (cases rule: is_val.cases) (auto intro: lc.intros)

lemma oprec_fixed_after_open:
  "i \<noteq> k \<Longrightarrow> oprec i u (oprec k (FV x) t) = oprec k (FV x) t
    \<Longrightarrow> oprec i u t = t"
proof (induction t arbitrary: i k)
  case (Abs t)
  have "Suc i \<noteq> Suc k" using Abs.prems(1) by simp
  moreover have "oprec (Suc i) u (oprec (Suc k) (FV x) t) = oprec (Suc k) (FV x) t"
    using Abs.prems(2) by simp
  ultimately have "oprec (Suc i) u t = t" by (rule Abs.IH)
  then show ?case by simp
qed (auto split: if_splits)

lemma lc_oprec_fixed: "lc t \<Longrightarrow> oprec k u t = t"
proof (induction arbitrary: k rule: lc.induct)
  case (lc_abs L t)
  obtain x where "x \<notin> L"
    using ex_new_if_finite[OF infinite_UNIV_nat lc_abs.hyps(1)] by blast
  then have "oprec (Suc k) u (opn t (FV x)) = opn t (FV x)"
    by (rule lc_abs.IH)
  then have "oprec (Suc k) u t = t"
    by (rule oprec_fixed_after_open[where i="Suc k" and k=0 and x=x and u=u and t=t, rotated]) simp
  then show ?case by simp
qed auto

lemma extends_e_refl [simp]: "extends_e e e"
  by (simp add: extends_e_def)

lemma extends_e_trans: "extends_e e f \<Longrightarrow> extends_e f g \<Longrightarrow> extends_e e g"
  unfolding extends_e_def by blast

lemma extends_e_lookup:
  "extends_e e f \<Longrightarrow> binds x a e \<Longrightarrow> binds x a f"
  unfolding extends_e_def by blast

lemma fresh_binding_extension:
  "l \<notin> set (map fst m) \<Longrightarrow> extends_e m ((l,t)#m)"
  by (auto simp: extends_e_def map_of_eq_None_iff[symmetric])

lemma typing_weaken:
  assumes "typing e y t a" "extends_e e f" "env_ok f" "extends_e y z"
  shows "typing f z t a"
  using assms
proof (induction arbitrary: f rule: typing.induct)
  case (t_var e x a y)
  have "binds x a f" by (rule extends_e_lookup[OF t_var.prems(1) t_var.hyps(2)])
  then show ?case using t_var.prems(2) by (rule typing.t_var[rotated])
next
  case (t_loc e l a y)
  have "binds l a z" by (rule extends_e_lookup[OF t_loc.prems(3) t_loc.hyps(2)])
  then show ?case using t_loc.prems(2) by (rule typing.t_loc[rotated])
next
  case (t_abs L u e y t b)
  let ?L = "L \<union> set (map fst f)"
  have "finite ?L" using t_abs.hyps(1) by simp
  moreover have "typing ((x,u)#f) z (opn t (FV x)) b" if "x \<notin> ?L" for x
  proof -
    have "extends_e ((x,u)#e) ((x,u)#f)"
      using t_abs.prems(1) by (auto simp: extends_e_def)
    moreover have "env_ok ((x,u)#f)" using t_abs.prems(2) that by simp
    ultimately show ?thesis
      using that t_abs.prems(3) by (intro t_abs.IH) auto
  qed
  ultimately show ?case by (rule typing.t_abs)
qed (auto intro: typing.intros)

fun free_vars :: "trm \<Rightarrow> nat set" where
  "free_vars (FV x) = {x}"
| "free_vars (Abs t) = free_vars t"
| "free_vars (App t v) = free_vars t \<union> free_vars v"
| "free_vars (Ref t) = free_vars t"
| "free_vars (Get t) = free_vars t"
| "free_vars (Put t v) = free_vars t \<union> free_vars v"
| "free_vars (Rand t) = free_vars t"
| "free_vars _ = {}"

lemma finite_free_vars [simp]: "finite (free_vars t)"
  by (induction t) auto

fun subst_fv :: "nat \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> trm" where
  "subst_fv x w (FV y) = (if x = y then w else FV y)"
| "subst_fv x w (Abs t) = Abs (subst_fv x w t)"
| "subst_fv x w (App t v) = App (subst_fv x w t) (subst_fv x w v)"
| "subst_fv x w (Ref t) = Ref (subst_fv x w t)"
| "subst_fv x w (Get t) = Get (subst_fv x w t)"
| "subst_fv x w (Put t v) = Put (subst_fv x w t) (subst_fv x w v)"
| "subst_fv x w (Rand t) = Rand (subst_fv x w t)"
| "subst_fv _ _ t = t"

lemma subst_fv_open:
  "lc w \<Longrightarrow> x \<noteq> z \<Longrightarrow>
    subst_fv x w (oprec k (FV z) t) = oprec k (FV z) (subst_fv x w t)"
  by (induction t arbitrary: k) (auto simp: lc_oprec_fixed)

lemma subst_fv_open_fresh:
  "x \<notin> free_vars t \<Longrightarrow> subst_fv x w (oprec k (FV x) t) = oprec k w t"
  by (induction t arbitrary: k) auto

lemma typing_subst:
  assumes "typing e y t b"
    and "env_ok f" "typing f y w a"
    and "\<And>c. binds x c e \<Longrightarrow> c = a"
    and "\<And>z c. z \<noteq> x \<Longrightarrow> binds z c e \<Longrightarrow> binds z c f"
  shows "typing f y (subst_fv x w t) b"
  using assms
proof (induction arbitrary: f rule: typing.induct)
  case (t_abs L u e y t b)
  let ?L = "insert x (L \<union> set (map fst f))"
  have "finite ?L" using t_abs.hyps(1) by simp
  moreover have "typing ((z,u)#f) y (opn (subst_fv x w t) (FV z)) b"
    if "z \<notin> ?L" for z
  proof -
    have fresh: "z \<notin> L" "z \<notin> set (map fst f)" "z \<noteq> x"
      using that by auto
    have ok: "env_ok ((z,u)#f)" using fresh t_abs.prems(1) by simp
    have "extends_e f ((z,u)#f)" by (rule fresh_binding_extension[OF fresh(2)])
    then have "typing ((z,u)#f) y w a"
      by (rule typing_weaken[OF t_abs.prems(2) _ ok extends_e_refl])
    then have "typing ((z,u)#f) y (subst_fv x w (opn t (FV z))) b"
      using fresh ok t_abs.prems(3,4) by (intro t_abs.IH) auto
    then show ?thesis
      using fresh t_abs.prems(2) by (simp add: subst_fv_open typing_lc neq_commute)
  qed
  ultimately show ?case by (simp only: subst_fv.simps) (rule typing.t_abs)
qed (auto intro: typing.intros)

inductive_cases typing_abs_cases: "typing e y (Abs t) a"
inductive_cases typing_abs_arr_cases: "typing e y (Abs t) (Arr a b)"

lemma typing_beta:
  assumes "typing [] y (Abs t) (Arr a b)" "typing [] y v a"
  shows "typing [] y (opn t v) b"
proof -
  obtain L where "finite L" and opened: "\<And>x. x \<notin> L \<Longrightarrow>
      typing [(x,a)] y (opn t (FV x)) b"
    using assms(1)
  proof (rule typing_abs_arr_cases)
    fix L
    assume fin: "finite L" and body: "\<And>x. x \<notin> L \<Longrightarrow>
      typing [(x,a)] y (opn t (FV x)) b"
    show thesis by (rule that[OF fin body])
  qed
  have "finite (L \<union> free_vars t)" using \<open>finite L\<close> by simp
  then obtain x where fresh: "x \<notin> L \<union> free_vars t"
    using ex_new_if_finite[OF infinite_UNIV_nat] by blast
  have xL: "x \<notin> L" and xt: "x \<notin> free_vars t" using fresh by auto
  have "typing [] y (subst_fv x v (opn t (FV x))) b"
    by (rule typing_subst[OF opened[OF xL], where a=a and x=x, OF _ assms(2)]) simp_all
  then show ?thesis by (simp add: subst_fv_open_fresh[OF xt])
qed

lemma typing_weaken_store:
  assumes "typing [] y t a" "extends_e y z"
  shows "typing [] z t a"
  by (rule typing_weaken[OF assms(1) extends_e_refl _ assms(2)]) simp

lemma sto_typing_ok: "sto_typing y m \<Longrightarrow> sto_ok m"
  by (simp add: sto_typing_def)

lemma sto_typing_read:
  "sto_typing y m \<Longrightarrow> binds l a y \<Longrightarrow>
    \<exists>t. is_val t \<and> binds l t m \<and> typing [] y t a"
  by (auto simp: sto_typing_def)

lemma sto_typing_alloc:
  assumes "sto_typing y m" "l \<notin> set (map fst m)" "is_val t" "typing [] y t a"
  shows "extends_e y ((l,a)#y)" and "sto_typing ((l,a)#y) ((l,t)#m)"
proof -
  have fresh: "l \<notin> set (map fst y)"
    using assms(1,2) unfolding sto_typing_def by blast
  then show ext: "extends_e y ((l,a)#y)" by (rule fresh_binding_extension)
  have ok: "sto_ok ((l,t)#m)"
    using assms by (auto intro: sto_ok.sto_push val_lc sto_typing_ok)
  have dom: "k \<notin> set (map fst ((l,t)#m)) \<Longrightarrow>
      k \<notin> set (map fst ((l,a)#y))" for k
    using assms(1) unfolding sto_typing_def by auto
  have cells: "\<exists>v. is_val v \<and> binds k v ((l,t)#m) \<and> typing [] ((l,a)#y) v b"
    if "binds k b ((l,a)#y)" for k b
  proof (cases "k = l")
    case True
    then have "b = a" using that by simp
    then show ?thesis using True assms(3) typing_weaken_store[OF assms(4) ext] by auto
  next
    case False
    then have "binds k b y" using that by simp
    then obtain v where "is_val v" "binds k v m" "typing [] y v b"
      using sto_typing_read[OF assms(1)] by blast
    then show ?thesis using False ext by (auto intro: typing_weaken_store)
  qed
  show "sto_typing ((l,a)#y) ((l,t)#m)"
    unfolding sto_typing_def using ok dom cells by blast
qed

lemma sto_typing_write:
  assumes "sto_typing y m" "binds l a y" "is_val t" "typing [] y t a"
  shows "sto_typing y ((l,t)#m)"
proof -
  have ok: "sto_ok ((l,t)#m)"
    using assms by (auto intro: sto_ok.sto_push val_lc sto_typing_ok)
  have dom: "k \<notin> set (map fst ((l,t)#m)) \<Longrightarrow> k \<notin> set (map fst y)" for k
    using assms(1) unfolding sto_typing_def by auto
  have cells: "\<exists>v. is_val v \<and> binds k v ((l,t)#m) \<and> typing [] y v b"
    if "binds k b y" for k b
  proof (cases "k = l")
    case True
    then have "b = a" using that assms(2) by simp
    then show ?thesis using True assms(3,4) by auto
  next
    case False
    note read = sto_typing_read[OF assms(1) that]
    obtain v where "is_val v" "binds k v m" "typing [] y v b"
      using read by blast
    then show ?thesis using False by auto
  qed
  show ?thesis unfolding sto_typing_def using ok dom cells by blast
qed

lemma post_value: "sto_typing y m \<Longrightarrow> is_val t \<Longrightarrow> typing [] y t a
    \<Longrightarrow> post y a (t,m)"
  unfolding post_def by (intro exI[of _ y]) simp

lemma post_weaken: "extends_e y z \<Longrightarrow> post z a c \<Longrightarrow> post y a c"
  unfolding post_def by (blast intro: extends_e_trans)

inductive_cases typing_fv_cases: "typing e y (FV x) a"
inductive_cases typing_unit_cases: "typing e y EUnit a"
inductive_cases typing_num_cases: "typing e y (Num n) a"
inductive_cases typing_loc_cases: "typing e y (Loc l) a"
inductive_cases typing_app_cases: "typing e y (App t v) a"
inductive_cases typing_ref_cases: "typing e y (Ref t) a"
inductive_cases typing_get_cases: "typing e y (Get t) a"
inductive_cases typing_put_cases: "typing e y (Put t v) a"
inductive_cases typing_rand_cases: "typing e y (Rand t) a"
inductive_cases typing_bv_cases: "typing e y (BV i) a"

lemma canonical_arr: "is_val t \<Longrightarrow> typing [] y t (Arr a b) \<Longrightarrow>
    \<exists>u. t = Abs u"
  by (cases rule: is_val.cases)
    (auto elim: typing_unit_cases typing_num_cases typing_loc_cases)

lemma canonical_ref: "is_val t \<Longrightarrow> typing [] y t (TRef a) \<Longrightarrow>
    \<exists>l. t = Loc l \<and> binds l a y"
  by (cases rule: is_val.cases)
    (auto elim: typing_abs_cases typing_unit_cases typing_num_cases typing_loc_cases)

lemma canonical_int: "is_val t \<Longrightarrow> typing [] y t TInt \<Longrightarrow>
    \<exists>n. t = Num n"
  by (cases rule: is_val.cases)
    (auto elim: typing_abs_cases typing_unit_cases typing_loc_cases)

definition typed_config where
  "typed_config c P \<longleftrightarrow>
    (\<exists>y a. sto_typing y (snd c) \<and> typing [] y (fst c) a \<and>
      (\<forall>d. post y a d \<longrightarrow> P d))"

lemma typed_configI:
  "sto_typing y m \<Longrightarrow> typing [] y t a \<Longrightarrow>
    (\<And>c. post y a c \<Longrightarrow> P c) \<Longrightarrow> typed_config (t,m) P"
  unfolding typed_config_def by (intro exI[of _ y] exI[of _ a]) auto

lemma typed_context:
  assumes m: "sto_typing y m" and t: "typing [] y t a"
    and rebuild: "\<And>z w. extends_e y z \<Longrightarrow> typing [] z w a \<Longrightarrow> typing [] z (F w) b"
    and result: "\<And>c. post y b c \<Longrightarrow> P c"
  shows "typed_config (t,m) (post y a)"
    and "\<forall>w m'. post y a (w,m') \<longrightarrow> typed_config (F w,m') P"
proof -
  show "typed_config (t,m) (post y a)" by (rule typed_configI[OF m t]) assumption
  have "typed_config (F w,m') P" if "post y a (w,m')" for w m'
  proof -
    from that obtain z where ext: "extends_e y z" and ok: "sto_typing z m'"
      and wt: "typing [] z w a"
      by (auto simp: post_def)
    show ?thesis
      by (rule typed_configI[OF ok rebuild[OF ext wt]]) (blast intro: result post_weaken[OF ext])
  qed
  then show "\<forall>w m'. post y a (w,m') \<longrightarrow> typed_config (F w,m') P" by blast
qed

lemma typed_config_sound:
  assumes "typed_config c P"
  shows "coomnibig c P"
  apply (rule coomnibig.coinduct[where X=typed_config, OF assms])
  subgoal premises invariant for c P
  proof -
    obtain t m y a where c: "c = (t,m)" and ms: "sto_typing y m"
      and wt: "typing [] y t a" and post: "\<And>d. post y a d \<Longrightarrow> P d"
      using invariant by (cases c) (auto simp: typed_config_def)
    have ok: "sto_ok m" by (rule sto_typing_ok[OF ms])
    show ?thesis
    proof (cases "is_val t")
      case True
      have "P (t,m)" by (rule post[OF post_value[OF ms True wt]])
      then show ?thesis using True by (simp add: c)
    next
      case False
      note nonval = False
      show ?thesis
      proof (cases t)
        case (BV i)
        then show ?thesis using wt by (auto elim: typing_bv_cases)
      next
        case (FV x)
        then show ?thesis using wt by (auto elim: typing_fv_cases)
      next
        case (Abs u)
        then show ?thesis using nonval typing_lc[OF wt] by (auto intro: is_val.v_abs)
      next
        case (App f v)
        obtain b where f: "typing [] y f (Arr b a)" and v: "typing [] y v b"
          using wt App by (auto elim: typing_app_cases)
        show ?thesis
        proof (cases "is_val f")
          case True
          note fv = True
          show ?thesis
          proof (cases "is_val v")
            case True
            obtain u where u: "f = Abs u" using canonical_arr[OF fv f] by blast
            have lc: "lc (Abs u)" using val_lc[OF fv] u by simp
            have opened: "typing [] y (opn u v) a" using f v unfolding u by (rule typing_beta)
            have "typed_config (opn u v,m) P" by (rule typed_configI[OF ms opened post])
            then show ?thesis using ok lc True by (fastforce simp: c App u)
          next
            case False
            have ctx: "typing [] z (App f w) a"
              if "extends_e y z" "typing [] z w b" for z w
              by (rule typing.t_app[OF typing_weaken_store[OF f that(1)] that(2)])
            show ?thesis using typed_context[OF ms v ctx post] fv False
              by (fastforce simp: c App)
          qed
        next
          case False
          have ctx: "typing [] z (App w v) a"
            if "extends_e y z" "typing [] z w (Arr b a)" for z w
            by (rule typing.t_app[OF that(2) typing_weaken_store[OF v that(1)]])
          show ?thesis using typed_context[OF ms f ctx post] False by (fastforce simp: c App)
        qed
      next
        case EUnit
        then show ?thesis using nonval is_val.v_unit by simp
      next
        case (Num n)
        then show ?thesis using nonval is_val.v_num by simp
      next
        case (Loc l)
        then show ?thesis using nonval is_val.v_loc by simp
      next
        case (Ref u)
        obtain b where a: "a = TRef b" and u: "typing [] y u b"
          using wt Ref by (auto elim: typing_ref_cases)
        show ?thesis
        proof (cases "is_val u")
          case True
          have result: "\<forall>l. l \<notin> set (map fst m) \<longrightarrow> P (Loc l,(l,u)#m)"
          proof (intro allI impI)
            fix l
            assume fresh: "l \<notin> set (map fst m)"
            note alloc = sto_typing_alloc[OF ms fresh True u]
            have loc: "typing [] ((l,b)#y) (Loc l) a" by (auto simp: a intro: typing.t_loc)
            have "post ((l,b)#y) a (Loc l,(l,u)#m)"
              by (rule post_value[OF alloc(2) is_val.v_loc loc])
            then show "P (Loc l,(l,u)#m)" by (intro post post_weaken[OF alloc(1)])
          qed
          show ?thesis using ok True result by (fastforce simp: c Ref)
        next
          case False
          have ctx: "typing [] z (Ref w) a" if "extends_e y z" "typing [] z w b" for z w
            using typing.t_ref[OF that(2)] by (simp add: a)
          show ?thesis using typed_context[OF ms u ctx post] False
            by (fastforce simp: c Ref)
        qed
      next
        case (Get u)
        have u: "typing [] y u (TRef a)" using wt Get by (auto elim: typing_get_cases)
        show ?thesis
        proof (cases "is_val u")
          case True
          obtain l where l: "u = Loc l" and lookup: "binds l a y"
            using canonical_ref[OF True u] by blast
          obtain v where vv: "is_val v" and bind: "binds l v m" and v: "typing [] y v a"
            using sto_typing_read[OF ms lookup] by blast
          have "P (v,m)" by (rule post[OF post_value[OF ms vv v]])
          then show ?thesis using ok bind by (fastforce simp: c Get l)
        next
          case False
          have ctx: "typing [] z (Get w) a" if "extends_e y z" "typing [] z w (TRef a)" for z w
            by (rule typing.t_get[OF that(2)])
          show ?thesis using typed_context[OF ms u ctx post]
            by (fastforce simp: c Get)
        qed
      next
        case (Put u v)
        obtain b where a: "a = TUnit" and u: "typing [] y u (TRef b)" and v: "typing [] y v b"
          using wt Put by (auto elim: typing_put_cases)
        show ?thesis
        proof (cases "is_val u")
          case True
          note uv = True
          show ?thesis
          proof (cases "is_val v")
            case True
            obtain l where l: "u = Loc l" and lookup: "binds l b y"
              using canonical_ref[OF uv u] by blast
            have updated: "sto_typing y ((l,v)#m)" by (rule sto_typing_write[OF ms lookup True v])
            have unit: "typing [] y EUnit a" by (simp add: a typing.t_unit)
            have "P (EUnit,(l,v)#m)" by (rule post[OF post_value[OF updated is_val.v_unit unit]])
            then show ?thesis using ok True by (fastforce simp: c Put l)
          next
            case False
            have ctx: "typing [] z (Put u w) a"
              if "extends_e y z" "typing [] z w b" for z w
              using typing.t_put[OF typing_weaken_store[OF u that(1)] that(2)] by (simp add: a)
            show ?thesis using typed_context[OF ms v ctx post] uv False
              by (fastforce simp: c Put)
          qed
        next
          case False
          have ctx: "typing [] z (Put w v) a"
            if "extends_e y z" "typing [] z w (TRef b)" for z w
            using typing.t_put[OF that(2) typing_weaken_store[OF v that(1)]] by (simp add: a)
          show ?thesis using typed_context[OF ms u ctx post] False by (fastforce simp: c Put)
        qed
      next
        case (Rand u)
        have a: "a = TInt" and u: "typing [] y u TInt"
          using wt Rand by (auto elim: typing_rand_cases)
        show ?thesis
        proof (cases "is_val u")
          case True
          obtain n where n: "u = Num n" using canonical_int[OF True u] by blast
          have number: "typing [] y (Num i) a" for i by (simp add: a typing.t_num)
          have "P (Num i,m)" for i by (rule post[OF post_value[OF ms is_val.v_num number]])
          then show ?thesis by (fastforce simp: c Rand n)
        next
          case False
          have ctx: "typing [] z (Rand w) a" if "extends_e y z" "typing [] z w TInt" for z w
            using typing.t_rand[OF that(2)] by (simp add: a)
          show ?thesis using typed_context[OF ms u ctx post] False
            by (fastforce simp: c Rand)
        qed
      qed
    qed
  qed
  done

theorem coomnibig_soundness_result: "coomnibig_soundness"
  unfolding coomnibig_soundness_def
  by (blast intro: typed_config_sound typed_configI)

end
