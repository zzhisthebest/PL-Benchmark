theory Task
  imports Main
  keywords "coinductive_gfp" :: thy_decl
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
text \<open>
  Isabelle2025's generated coinduction proof fails when its two
  simplification passes order the assignment premise differently.
  Use the standard greatest-fixed-point declaration and prove
  coinduction directly from that fixed point.
\<close>

ML \<open>
  local
    fun add_gfp _ heads rules monos params syntax lthy =
      let
        val (result, lthy') =
          Inductive.add_ind_def
            {quiet_mode = false, verbose = false, alt_name = Binding.empty,
             coind = true, no_elim = false, no_ind = true, skip_mono = false}
            heads rules monos params syntax lthy
        val binding = Binding.suffix_name "_gfp" (fst (the_single syntax))
      in
        (result, snd (Local_Theory.note ((binding, []), [#def result]) lthy'))
      end
  in
    val _ = Outer_Syntax.local_theory \<^command_keyword>\<open>coinductive_gfp\<close>
      "define a coinductive predicate and expose its greatest fixed point"
      (Inductive.gen_ind_decl add_gfp true)
  end
\<close>

coinductive_gfp coomnibig :: "conf \<Rightarrow> (conf \<Rightarrow> bool) \<Rightarrow> bool" where
  val_s: "is_val (fst c) \<Longrightarrow> P c \<Longrightarrow> coomnibig c P"
| beta_s: "sto_ok m \<Longrightarrow> lc (Abs t) \<Longrightarrow> is_val v \<Longrightarrow> coomnibig (opn t v,m) P \<Longrightarrow> coomnibig (App (Abs t) v,m) P"
| rand_s: "(\<And>i. i < max n 1 \<Longrightarrow> P (Num i,m)) \<Longrightarrow> coomnibig (Rand (Num n),m) P"
| ref_s: "sto_ok m \<Longrightarrow> is_val t \<Longrightarrow> (\<And>l. l \<notin> set (map fst m) \<Longrightarrow> P (Loc l,(l,t)#m)) \<Longrightarrow> coomnibig (Ref t,m) P"
| get_s: "sto_ok m \<Longrightarrow> binds l t m \<Longrightarrow> P (t,m) \<Longrightarrow> coomnibig (Get (Loc l),m) P"
| set_s: "sto_ok m \<Longrightarrow> is_val v \<Longrightarrow> P (EUnit,(l,v)#m) \<Longrightarrow> coomnibig (Put (Loc l) v,m) P"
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


lemma extends_e_refl: "extends_e e e"
  by (simp add: extends_e_def)

lemma extends_e_trans:
  "extends_e e f \<Longrightarrow> extends_e f g \<Longrightarrow> extends_e e g"
  by (auto simp: extends_e_def)

lemma extends_e_cons:
  "extends_e e f \<Longrightarrow> extends_e ((x,a)#e) ((x,a)#f)"
  by (auto simp: extends_e_def)

lemma extends_e_fresh:
  "x \<notin> set (map fst e) \<Longrightarrow> extends_e e ((x,a)#e)"
  by (auto simp: extends_e_def map_of_eq_None_iff[symmetric] split: if_splits)

lemma typing_weaken:
  assumes "typing e y t a"
  shows "\<And>f z. env_ok f \<Longrightarrow> extends_e e f \<Longrightarrow> extends_e y z
    \<Longrightarrow> typing f z t a"
  using assms
proof (induction rule: typing.induct)
  case (t_abs L u e y t b)
  show ?case
  proof (rule typing.t_abs[where L = "L \<union> set (map fst f)"])
    show "finite (L \<union> set (map fst f))" using t_abs.hyps(1) by simp
    fix x
    assume fresh: "x \<notin> L \<union> set (map fst f)"
    show "typing ((x,u)#f) z (opn t (FV x)) b"
      using fresh t_abs.prems
      by (auto intro: t_abs.IH extends_e_cons)
  qed
next
  case t_app
  then show ?case by (blast intro: typing.t_app)
next
  case t_put
  then show ?case by (blast intro: typing.t_put)
qed (auto simp: extends_e_def intro: typing.intros)

lemma typing_store_weaken:
  "typing [] y t a \<Longrightarrow> extends_e y z \<Longrightarrow> typing [] z t a"
  by (rule typing_weaken[where e = "[]"]) (auto simp: extends_e_def)

lemma typing_lc: "typing e y t a \<Longrightarrow> lc t"
  by (induction rule: typing.induct) (auto intro: lc.intros)

lemma value_lc: "is_val v \<Longrightarrow> lc v"
  by (cases rule: is_val.cases) (auto intro: lc.intros)

fun scoped where
  "scoped k (BV i) = (i < k)"
| "scoped k (FV x) = True"
| "scoped k (Abs t) = scoped (Suc k) t"
| "scoped k (App t v) = (scoped k t \<and> scoped k v)"
| "scoped k EUnit = True"
| "scoped k (Num n) = True"
| "scoped k (Loc l) = True"
| "scoped k (Ref t) = scoped k t"
| "scoped k (Get t) = scoped k t"
| "scoped k (Put t v) = (scoped k t \<and> scoped k v)"
| "scoped k (Rand t) = scoped k t"

lemma scoped_open_fv:
  "scoped k (oprec k (FV x) t) \<Longrightarrow> scoped (Suc k) t"
  by (induction t arbitrary: k) (auto split: if_splits)

lemma finite_nat_fresh: "finite (L :: nat set) \<Longrightarrow> \<exists>x. x \<notin> L"
  using infinite_UNIV_nat by (metis UNIV_eq_I)

lemma lc_scoped: "lc t \<Longrightarrow> scoped 0 t"
proof (induction rule: lc.induct)
  case (lc_abs L t)
  from finite_nat_fresh[OF lc_abs.hyps(1)] obtain x where "x \<notin> L" by blast
  from lc_abs.IH[OF this] have "scoped (Suc 0) t" by (rule scoped_open_fv)
  then show ?case by simp
qed auto

lemma scoped_oprec:
  "scoped j t \<Longrightarrow> j \<le> k \<Longrightarrow> oprec k u t = t"
  by (induction t arbitrary: j k) auto

fun subst_fv where
  "subst_fv x v (BV i) = BV i"
| "subst_fv x v (FV j) = (if j = x then v else FV j)"
| "subst_fv x v (Abs t) = Abs (subst_fv x v t)"
| "subst_fv x v (App t u) = App (subst_fv x v t) (subst_fv x v u)"
| "subst_fv x v EUnit = EUnit"
| "subst_fv x v (Num n) = Num n"
| "subst_fv x v (Loc l) = Loc l"
| "subst_fv x v (Ref t) = Ref (subst_fv x v t)"
| "subst_fv x v (Get t) = Get (subst_fv x v t)"
| "subst_fv x v (Put t u) = Put (subst_fv x v t) (subst_fv x v u)"
| "subst_fv x v (Rand t) = Rand (subst_fv x v t)"

lemma subst_fv_oprec:
  assumes "lc v"
  shows "subst_fv x v (oprec k u t) =
    oprec k (subst_fv x v u) (subst_fv x v t)"
  using scoped_oprec[OF lc_scoped[OF assms], of _ "subst_fv x v u"]
  by (induction t arbitrary: k) auto

lemma finite_subst_fv_support: "finite {x. subst_fv x v t \<noteq> t}"
proof (induction t)
  case (FV j)
  show ?case by (rule finite_subset[where B = "{j}"]) (auto split: if_splits)
next
  case App
  show ?case by (rule finite_subset[OF _ finite_UnI[OF App.IH]]) auto
next
  case Put
  show ?case by (rule finite_subset[OF _ finite_UnI[OF Put.IH]]) auto
qed simp_all

lemma typing_subst_fv:
  assumes "typing e y t b"
  shows "\<And>f. binds x a e \<Longrightarrow> env_ok f \<Longrightarrow>
    (\<And>j c. j \<noteq> x \<Longrightarrow> binds j c e \<Longrightarrow> binds j c f) \<Longrightarrow>
    typing [] y v a \<Longrightarrow> typing f y (subst_fv x v t) b"
  using assms
proof (induction rule: typing.induct)
  case (t_var e j b y)
  show ?case
    using t_var.hyps t_var.prems
    by (cases "j = x") (auto intro: typing.t_var typing_weaken
        simp: extends_e_def)
next
  case (t_abs L u e y t b)
  have closed: "lc v" using t_abs.prems(4) by (rule typing_lc)
  show ?case
    unfolding subst_fv.simps
  proof (rule typing.t_abs[where L = "insert x (L \<union> set (map fst f))"])
    show "finite (insert x (L \<union> set (map fst f)))"
      using t_abs.hyps(1) by simp
    fix j
    assume fresh: "j \<notin> insert x (L \<union> set (map fst f))"
    have "typing ((j,u)#f) y (subst_fv x v (opn t (FV j))) b"
    proof (rule t_abs.IH)
      show "j \<notin> L" using fresh by simp
      show "binds x a ((j,u)#e)" using fresh t_abs.prems(1) by auto
      show "env_ok ((j,u)#f)" using fresh t_abs.prems(2) by simp
      fix i c
      assume "i \<noteq> x" "binds i c ((j,u)#e)"
      then show "binds i c ((j,u)#f)"
        using t_abs.prems(3) by (cases "i = j") auto
    next
      show "typing [] y v a" by (rule t_abs.prems(4))
    qed
    then show "typing ((j,u)#f) y (opn (subst_fv x v t) (FV j)) b"
      using fresh by (simp add: subst_fv_oprec[OF closed])
  qed
qed (auto intro: typing.intros)

lemma typing_beta:
  assumes abs: "typing [] y (Abs t) (Arr a b)" and arg: "typing [] y v a"
  shows "typing [] y (opn t v) b"
proof -
  from abs obtain L where finite: "finite L" and
    body: "\<And>x. x \<notin> L \<Longrightarrow> typing [(x,a)] y (opn t (FV x)) b"
    by (cases rule: typing.cases) auto
  have "finite (L \<union> {x. subst_fv x v t \<noteq> t})"
    by (rule finite_UnI[OF finite finite_subst_fv_support])
  from finite_nat_fresh[OF this] obtain x where "x \<notin> L \<union> {x. subst_fv x v t \<noteq> t}"
    by blast
  then have fresh: "x \<notin> L" "subst_fv x v t = t" by auto
  have "typing [] y (subst_fv x v (opn t (FV x))) b"
    by (rule typing_subst_fv[OF body[OF fresh(1)], where a = a]) (use arg in auto)
  then show ?thesis
    using fresh(2) by (simp add: subst_fv_oprec[OF typing_lc[OF arg]])
qed

lemma sto_typing_lookup:
  "sto_typing y m \<Longrightarrow> binds l a y \<Longrightarrow>
    \<exists>v. is_val v \<and> binds l v m \<and> typing [] y v a"
  by (simp add: sto_typing_def)

lemma sto_typing_alloc:
  assumes store: "sto_typing y m" and fresh: "l \<notin> set (map fst m)"
    and val_v: "is_val v" and typed: "typing [] y v a"
  shows "extends_e y ((l,a)#y)" "sto_typing ((l,a)#y) ((l,v)#m)"
proof -
  from store fresh have "l \<notin> set (map fst y)"
    unfolding sto_typing_def by blast
  then show ext: "extends_e y ((l,a)#y)" by (rule extends_e_fresh)
  have store_ok: "sto_ok ((l,v)#m)"
    using store val_v by (auto simp: sto_typing_def intro: sto_ok.sto_push value_lc)
  have domain: "\<And>k. k \<notin> set (map fst ((l,v)#m)) \<Longrightarrow>
    k \<notin> set (map fst ((l,a)#y))"
    using store unfolding sto_typing_def by auto
  have lookup: "\<And>k b. binds k b ((l,a)#y) \<Longrightarrow>
    \<exists>w. is_val w \<and> binds k w ((l,v)#m) \<and> typing [] ((l,a)#y) w b"
  proof -
    fix k b
    assume binding: "binds k b ((l,a)#y)"
    show "\<exists>w. is_val w \<and> binds k w ((l,v)#m) \<and> typing [] ((l,a)#y) w b"
    proof (cases "k = l")
      case True
      then show ?thesis using binding val_v typing_store_weaken[OF typed ext]
        by auto
    next
      case False
      then have "binds k b y" using binding by simp
      then obtain w where "is_val w" "binds k w m" "typing [] y w b"
        using sto_typing_lookup[OF store] by blast
      then show ?thesis using False ext by (auto intro: typing_store_weaken)
    qed
  qed
  show "sto_typing ((l,a)#y) ((l,v)#m)"
    unfolding sto_typing_def using store_ok domain lookup by blast
qed

lemma sto_typing_update:
  assumes store: "sto_typing y m" and loc: "binds l a y"
    and val_v: "is_val v" and typed: "typing [] y v a"
  shows "sto_typing y ((l,v)#m)"
proof -
  have store_ok: "sto_ok ((l,v)#m)"
    using store val_v by (auto simp: sto_typing_def intro: sto_ok.sto_push value_lc)
  have lookup: "\<And>k b. binds k b y \<Longrightarrow>
    \<exists>w. is_val w \<and> binds k w ((l,v)#m) \<and> typing [] y w b"
  proof -
    fix k b
    assume binding: "binds k b y"
    show "\<exists>w. is_val w \<and> binds k w ((l,v)#m) \<and> typing [] y w b"
    proof (cases "k = l")
      case True
      then show ?thesis using binding loc val_v typed by auto
    next
      case False
      then show ?thesis using sto_typing_lookup[OF store binding] by auto
    qed
  qed
  show ?thesis using store_ok store lookup unfolding sto_typing_def by auto
qed

lemma canonical_abs:
  "typing [] y v (Arr a b) \<Longrightarrow> is_val v \<Longrightarrow> \<exists>t. v = Abs t"
  by (cases rule: is_val.cases) (auto elim: typing.cases)

lemma canonical_loc:
  "typing [] y v (TRef a) \<Longrightarrow> is_val v \<Longrightarrow> \<exists>l. v = Loc l"
  by (cases rule: is_val.cases) (auto elim: typing.cases)

lemma canonical_num:
  "typing [] y v TInt \<Longrightarrow> is_val v \<Longrightarrow> \<exists>n. v = Num n"
  by (cases rule: is_val.cases) (auto elim: typing.cases)

lemma post_value:
  "sto_typing y m \<Longrightarrow> is_val v \<Longrightarrow> typing [] y v a
    \<Longrightarrow> post y a (v,m)"
  unfolding post_def using extends_e_refl by fastforce

definition safe_config :: "conf \<Rightarrow> (conf \<Rightarrow> bool) \<Rightarrow> bool" where
  "safe_config c P \<longleftrightarrow>
    (\<exists>y a. sto_typing y (snd c) \<and> typing [] y (fst c) a \<and> (\<forall>d. post y a d \<longrightarrow> P d))"

lemma safe_configI:
  "sto_typing y m \<Longrightarrow> typing [] y t a \<Longrightarrow>
    (\<And>d. post y a d \<Longrightarrow> P d) \<Longrightarrow> safe_config (t,m) P"
  unfolding safe_config_def by auto

lemma safe_continuation:
  assumes rebuild: "\<And>z w. extends_e y z \<Longrightarrow> typing [] z w b \<Longrightarrow> typing [] z (F w) a"
    and result: "\<And>d. post y a d \<Longrightarrow> P d"
  shows "\<forall>w m'. post y b (w,m') \<longrightarrow> safe_config (F w,m') P"
proof (intro allI impI)
  fix w m'
  assume "post y b (w,m')"
  then obtain z where ext: "extends_e y z" and store: "sto_typing z m'"
    and typed: "typing [] z w b"
    unfolding post_def by auto
  show "safe_config (F w,m') P"
  proof (rule safe_configI[OF store rebuild[OF ext typed]])
    fix d
    assume "post z a d"
    then have "post y a d" using ext unfolding post_def by (meson extends_e_trans)
    then show "P d" by (rule result)
  qed
qed

lemma coomnibig_safe_config:
  assumes "safe_config c P"
  shows "coomnibig c P"
proof -
  have "safe_config \<le> coomnibig"
    unfolding coomnibig_gfp
    apply (rule gfp_upperbound)
    apply (unfold le_fun_def le_bool_def HOL.induct_forall_def HOL.induct_implies_def)
    apply (intro allI impI)
    subgoal premises safe for c P
    proof -
      from safe obtain t m y a where c: "c = (t,m)" and store: "sto_typing y m"
        and typed: "typing [] y t a" and result: "\<And>d. post y a d \<Longrightarrow> P d"
        unfolding safe_config_def by (cases c) auto
      from store have store_ok: "sto_ok m" by (simp add: sto_typing_def)
      show ?thesis
      proof (cases "is_val t")
        case True
        then have "P c" using c store typed by (auto intro: result post_value)
        then show ?thesis using True c by auto
      next
        case False
        note nonvalue = False
        show ?thesis
        proof (cases t)
          case (App f v)
          from typed App obtain b where fun_type: "typing [] y f (Arr b a)"
            and arg_type: "typing [] y v b"
            by (auto elim: typing.cases)
          show ?thesis
          proof (cases "is_val f")
            case False
            have sub: "safe_config (f,m) (post y (Arr b a))"
              by (rule safe_configI[OF store fun_type]) assumption
            have cont: "\<forall>w m'. post y (Arr b a) (w,m') \<longrightarrow> safe_config (App w v,m') P"
              by (rule safe_continuation[OF _ result]) (blast intro: typing.t_app typing_store_weaken[OF arg_type])
            show ?thesis using c App False sub cont
              by (auto intro!: exI[where x = "post y (Arr b a)"])
          next
            case True
            note fun_val = True
            show ?thesis
            proof (cases "is_val v")
              case True
              from canonical_abs[OF fun_type fun_val] obtain body where f: "f = Abs body"
                by blast
              have body_type: "typing [] y (opn body v) a"
                using fun_type[unfolded f] arg_type by (rule typing_beta)
              have "safe_config (opn body v,m) P"
                by (rule safe_configI[OF store body_type result])
              then show ?thesis
                using c App f store_ok typing_lc[OF fun_type] True by auto
            next
              case False
              have sub: "safe_config (v,m) (post y b)"
                by (rule safe_configI[OF store arg_type]) assumption
              have cont: "\<forall>w m'. post y b (w,m') \<longrightarrow> safe_config (App f w,m') P"
                by (rule safe_continuation[OF _ result]) (blast intro: typing.t_app typing_store_weaken[OF fun_type])
              show ?thesis using c App fun_val False sub cont
                by (auto intro!: exI[where x = "post y b"])
            qed
          qed
        next
          case (Ref v)
          from typed Ref obtain b where a: "a = TRef b" and arg_type: "typing [] y v b"
            by (auto elim: typing.cases)
          show ?thesis
          proof (cases "is_val v")
            case True
            have results: "\<forall>l. l \<notin> set (map fst m) \<longrightarrow> P (Loc l,(l,v)#m)"
            proof (intro allI impI)
              fix l
              assume fresh: "l \<notin> set (map fst m)"
              have "post y a (Loc l,(l,v)#m)"
                unfolding post_def a using sto_typing_alloc[OF store fresh True arg_type]
                by (auto intro!: exI[where x = "(l,b)#y"] intro: is_val.v_loc typing.t_loc)
              then show "P (Loc l,(l,v)#m)" by (rule result)
            qed
            show ?thesis using c Ref True store_ok results by auto
          next
            case False
            have sub: "safe_config (v,m) (post y b)"
              by (rule safe_configI[OF store arg_type]) assumption
            have cont: "\<forall>w m'. post y b (w,m') \<longrightarrow> safe_config (Ref w,m') P"
              unfolding a
              by (rule safe_continuation[OF _ result[unfolded a]]) (auto intro: typing.t_ref)
            show ?thesis using c Ref False sub cont
              by (auto intro!: exI[where x = "post y b"])
          qed
        next
          case (Get r)
          have loc_type: "typing [] y r (TRef a)"
            using typed Get by (auto elim: typing.cases)
          show ?thesis
          proof (cases "is_val r")
            case True
            then obtain l where loc: "r = Loc l" using canonical_loc[OF loc_type] by blast
            have "binds l a y" using loc_type loc by (auto elim: typing.cases)
            from sto_typing_lookup[OF store this] obtain v where
              "is_val v" and binding: "binds l v m" and "typing [] y v a"
              by blast
            then have "P (v,m)" by (blast intro: result post_value[OF store])
            then show ?thesis using c Get loc store_ok binding by auto
          next
            case False
            have sub: "safe_config (r,m) (post y (TRef a))"
              by (rule safe_configI[OF store loc_type]) assumption
            have cont: "\<forall>w m'. post y (TRef a) (w,m') \<longrightarrow> safe_config (Get w,m') P"
              by (rule safe_continuation[OF _ result]) (auto intro: typing.t_get)
            show ?thesis using c Get sub cont
              by (auto intro!: exI[where x = "post y (TRef a)"])
          qed
        next
          case (Put r v)
          from typed Put obtain b where a: "a = TUnit" and loc_type: "typing [] y r (TRef b)"
            and arg_type: "typing [] y v b"
            by (auto elim: typing.cases)
          show ?thesis
          proof (cases "is_val r")
            case False
            have sub: "safe_config (r,m) (post y (TRef b))"
              by (rule safe_configI[OF store loc_type]) assumption
            have cont: "\<forall>w m'. post y (TRef b) (w,m') \<longrightarrow> safe_config (Put w v,m') P"
              by (rule safe_continuation[OF _ result[unfolded a]])
                 (blast intro: typing.t_put typing_store_weaken[OF arg_type])
            show ?thesis using c Put False sub cont
              by (auto intro!: exI[where x = "post y (TRef b)"])
          next
            case True
            note loc_val = True
            show ?thesis
            proof (cases "is_val v")
              case True
              from canonical_loc[OF loc_type loc_val] obtain l where loc: "r = Loc l"
                by blast
              have "binds l b y" using loc_type loc by (auto elim: typing.cases)
              then have "sto_typing y ((l,v)#m)"
                by (rule sto_typing_update[OF store _ True arg_type])
              then have "P (EUnit,(l,v)#m)"
                by (intro result post_value) (auto simp: a intro: is_val.v_unit typing.t_unit)
              then show ?thesis using c Put loc store_ok True by auto
            next
              case False
              have sub: "safe_config (v,m) (post y b)"
                by (rule safe_configI[OF store arg_type]) assumption
              have cont: "\<forall>w m'. post y b (w,m') \<longrightarrow> safe_config (Put r w,m') P"
                by (rule safe_continuation[OF _ result[unfolded a]])
                   (blast intro: typing.t_put typing_store_weaken[OF loc_type])
              show ?thesis using c Put loc_val False sub cont
                by (auto intro!: exI[where x = "post y b"])
            qed
          qed
        next
          case (Rand v)
          from typed Rand have a: "a = TInt" and arg_type: "typing [] y v TInt"
            by (auto elim: typing.cases)
          show ?thesis
          proof (cases "is_val v")
            case True
            from canonical_num[OF arg_type True] obtain n where num: "v = Num n" by blast
            have "\<And>i. P (Num i,m)"
              by (intro result post_value[OF store]) (auto simp: a intro: is_val.v_num typing.t_num)
            then show ?thesis using c Rand num by auto
          next
            case False
            have sub: "safe_config (v,m) (post y TInt)"
              by (rule safe_configI[OF store arg_type]) assumption
            have cont: "\<forall>w m'. post y TInt (w,m') \<longrightarrow> safe_config (Rand w,m') P"
              by (rule safe_continuation[OF _ result[unfolded a]]) (auto intro: typing.t_rand)
            show ?thesis using c Rand False sub cont
              by (auto intro!: exI[where x = "post y TInt"])
          qed
        qed (use typed nonvalue in \<open>auto elim: typing.cases intro: is_val.intros typing_lc\<close>)
      qed
    qed
    done
  then show ?thesis using assms unfolding le_fun_def le_bool_def by blast
qed

theorem coomnibig_soundness_result: "coomnibig_soundness"
  unfolding coomnibig_soundness_def
proof (intro allI impI)
  fix m t y a
  assume "sto_typing y m" "typing [] y t a"
  then show "coomnibig (t,m) (post y a)"
    by (intro coomnibig_safe_config safe_configI) assumption
qed

end
