theory Task
  imports Main
  keywords "coinductive_rules" :: thy_defn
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

(* Isabelle2025 fails to derive the strong coinduction rule for this
   specification. Use the standard package for the fixed point and its
   introduction and elimination rules, then prove coinduction below. *)
ML \<open>
  fun add_coinductive_rules
      {quiet_mode, verbose, alt_name, coind, no_elim, no_ind = _, skip_mono}
      cs intros monos params names lthy =
    let
      val (result, lthy') =
        Inductive.add_ind_def
          {quiet_mode = quiet_mode, verbose = verbose, alt_name = alt_name,
           coind = coind, no_elim = no_elim, no_ind = true, skip_mono = skip_mono}
          cs intros monos params names lthy
      val step = Thm.prop_of (#def result) |> Logic.dest_equals |> snd |> dest_comb |> snd
    in
      (result, snd (Local_Theory.abbrev Syntax.mode_default
        ((Binding.name "coomnibig_step", NoSyn), step) lthy'))
    end

  val _ =
    Outer_Syntax.local_theory \<^command_keyword>\<open>coinductive_rules\<close>
      "define a greatest fixed point and derive its introduction and elimination rules"
      (Inductive.gen_ind_decl add_coinductive_rules true)
\<close>

declare [[inductive_internals = true]]

coinductive_rules coomnibig :: "conf \<Rightarrow> (conf \<Rightarrow> bool) \<Rightarrow> bool" where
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

declare [[inductive_internals = false]]

lemma coomnibig_coinduct:
  assumes "R c P"
    and "\<And>d Q. R d Q \<Longrightarrow> coomnibig_step R d Q"
  shows "coomnibig c P"
  unfolding coomnibig_def
proof (rule predicate2D[OF gfp_upperbound, where P=R])
  show "R \<le> coomnibig_step R" by (rule predicate2I) (erule assms(2))
  show "R c P" by fact
qed

definition extends_e where "extends_e e f \<longleftrightarrow> (\<forall>x v. binds x v e \<longrightarrow> binds x v f)"
definition post :: "phi \<Rightarrow> dtyp \<Rightarrow> conf \<Rightarrow> bool" where
  "post y a c \<longleftrightarrow> (\<exists>z. extends_e y z \<and> sto_typing z (snd c) \<and> is_val (fst c) \<and> typing [] z (fst c) a)"
definition coomnibig_soundness where "coomnibig_soundness \<longleftrightarrow> (\<forall>m t y a. sto_typing y m \<longrightarrow> typing [] y t a \<longrightarrow> coomnibig (t,m) (post y a))"

lemma extends_e_refl: "extends_e e e"
  unfolding extends_e_def by blast

lemma extends_e_trans: "extends_e e f \<Longrightarrow> extends_e f g \<Longrightarrow> extends_e e g"
  unfolding extends_e_def by blast

lemma extends_e_cons:
  "extends_e e f \<Longrightarrow> extends_e ((x,a)#e) ((x,a)#f)"
  by (auto simp: extends_e_def split: if_splits)

lemma typing_weaken:
  assumes "typing e y t a"
  shows "extends_e e f \<Longrightarrow> env_ok f \<Longrightarrow> extends_e y z \<Longrightarrow> typing f z t a"
  using assms
proof (induction arbitrary: f rule: typing.induct)
  case (t_abs L u e y t b)
  show ?case
  proof (rule typing.t_abs[where L="L \<union> set (map fst f)"])
    show "finite (L \<union> set (map fst f))" using t_abs.hyps by simp
  next
    fix x
    assume fresh: "x \<notin> L \<union> set (map fst f)"
    show "typing ((x,u)#f) z (opn t (FV x)) b"
      by (rule t_abs.IH) (use fresh t_abs.prems in \<open>auto intro: extends_e_cons\<close>)
  qed
qed (auto intro: typing.intros dest: extends_e_def[THEN iffD1, rule_format])

lemma typing_store_weaken:
  "typing [] y t a \<Longrightarrow> extends_e y z \<Longrightarrow> typing [] z t a"
  by (auto intro: typing_weaken extends_e_refl)

lemma typing_lc: "typing e y t a \<Longrightarrow> lc t"
  by (induction rule: typing.induct) (auto intro: lc.intros)

lemma is_val_lc: "is_val t \<Longrightarrow> lc t"
  by (cases rule: is_val.cases) (auto intro: lc.intros)

fun scoped :: "nat \<Rightarrow> trm \<Rightarrow> bool" where
  "scoped k (BV i) = (i < k)"
| "scoped k (Abs t) = scoped (Suc k) t"
| "scoped k (App t v) = (scoped k t \<and> scoped k v)"
| "scoped k (Ref t) = scoped k t"
| "scoped k (Get t) = scoped k t"
| "scoped k (Put t v) = (scoped k t \<and> scoped k v)"
| "scoped k (Rand t) = scoped k t"
| "scoped k _ = True"

lemma scoped_open_fv: "scoped k (oprec k (FV x) t) = scoped (Suc k) t"
  by (induction t arbitrary: k) auto

lemma lc_scoped: "lc t \<Longrightarrow> scoped 0 t"
proof (induction rule: lc.induct)
  case (lc_abs L t)
  then obtain x where "x \<notin> L" using ex_new_if_finite by blast
  with lc_abs show ?case by (simp add: scoped_open_fv)
qed auto

lemma scoped_open_identity: "scoped j t \<Longrightarrow> j \<le> k \<Longrightarrow> oprec k u t = t"
  by (induction t arbitrary: j k) auto

lemma lc_open_identity: "lc t \<Longrightarrow> oprec k u t = t"
  by (blast intro: scoped_open_identity lc_scoped zero_le)

fun subst_fv :: "nat \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> trm" where
  "subst_fv x v (FV y) = (if x = y then v else FV y)"
| "subst_fv x v (Abs t) = Abs (subst_fv x v t)"
| "subst_fv x v (App t u) = App (subst_fv x v t) (subst_fv x v u)"
| "subst_fv x v (Ref t) = Ref (subst_fv x v t)"
| "subst_fv x v (Get t) = Get (subst_fv x v t)"
| "subst_fv x v (Put t u) = Put (subst_fv x v t) (subst_fv x v u)"
| "subst_fv x v (Rand t) = Rand (subst_fv x v t)"
| "subst_fv x v t = t"

fun free_vars :: "trm \<Rightarrow> nat set" where
  "free_vars (FV x) = {x}"
| "free_vars (Abs t) = free_vars t"
| "free_vars (App t v) = free_vars t \<union> free_vars v"
| "free_vars (Ref t) = free_vars t"
| "free_vars (Get t) = free_vars t"
| "free_vars (Put t v) = free_vars t \<union> free_vars v"
| "free_vars (Rand t) = free_vars t"
| "free_vars _ = {}"

lemma finite_free_vars: "finite (free_vars t)"
  by (induction t) auto

lemma subst_open:
  "lc v \<Longrightarrow> subst_fv x v (oprec k u t) = oprec k (subst_fv x v u) (subst_fv x v t)"
  by (induction t arbitrary: k) (auto simp: lc_open_identity)

lemma subst_fresh: "x \<notin> free_vars t \<Longrightarrow> subst_fv x v t = t"
  by (induction t) auto

lemma typing_subst:
  assumes "typing e y t a"
  shows "typing [] y v b \<Longrightarrow> env_ok f \<Longrightarrow>
    (\<And>b'. binds x b' e \<Longrightarrow> b' = b) \<Longrightarrow>
    (\<And>w c. w \<noteq> x \<Longrightarrow> binds w c e \<Longrightarrow> binds w c f) \<Longrightarrow>
    typing f y (subst_fv x v t) a"
  using assms
proof (induction arbitrary: f rule: typing.induct)
  case (t_var e w a)
  then show ?case
    by (auto intro: typing.t_var typing_weaken[where e="[]"] extends_e_refl simp: extends_e_def)
next
  case (t_abs L u e y t a)
  have closed: "lc v" using t_abs.prems(1) by (rule typing_lc)
  show ?case
    unfolding subst_fv.simps
  proof (rule typing.t_abs[where L="insert x (L \<union> set (map fst f))"])
    show "finite (insert x (L \<union> set (map fst f)))" using t_abs.hyps by simp
  next
    fix w
    assume fresh: "w \<notin> insert x (L \<union> set (map fst f))"
    have "typing ((w,u)#f) y (subst_fv x v (opn t (FV w))) a"
      by (rule t_abs.IH)
         (use fresh t_abs.prems in \<open>auto simp del: map_of_eq_Some_iff split: if_splits\<close>)
    then show "typing ((w,u)#f) y (opn (subst_fv x v t) (FV w)) a"
      using fresh by (simp add: subst_open[OF closed])
  qed
qed (auto intro: typing.intros)

lemma typing_beta:
  assumes "typing [] y (Abs t) (Arr b a)" "typing [] y v b"
  shows "typing [] y (opn t v) a"
proof -
  from assms(1) obtain L where "finite L"
    and body: "\<And>x. x \<notin> L \<Longrightarrow> typing [(x,b)] y (opn t (FV x)) a"
    by (cases rule: typing.cases) auto
  then have "finite (L \<union> free_vars t)" by (simp add: finite_free_vars)
  then obtain x where fresh: "x \<notin> L \<union> free_vars t"
    using ex_new_if_finite by blast
  have "typing [] y (subst_fv x v (opn t (FV x))) a"
    using fresh assms(2) by (intro typing_subst[OF body]) auto
  moreover have "subst_fv x v (opn t (FV x)) = opn t v"
    using fresh by (simp add: subst_open[OF typing_lc[OF assms(2)]] subst_fresh)
  ultimately show ?thesis by simp
qed

lemma sto_typing_ok: "sto_typing y m \<Longrightarrow> sto_ok m"
  unfolding sto_typing_def by blast

lemma sto_typing_lookup:
  "sto_typing y m \<Longrightarrow> binds l a y \<Longrightarrow>
    \<exists>v. is_val v \<and> binds l v m \<and> typing [] y v a"
  unfolding sto_typing_def by blast

lemma sto_typing_update:
  assumes "sto_typing y m" "binds l a y" "is_val v" "typing [] y v a"
  shows "sto_typing y ((l,v)#m)"
  using assms
  unfolding sto_typing_def
  by (auto intro: sto_ok.sto_push is_val_lc)

lemma extends_e_new:
  "l \<notin> set (map fst y) \<Longrightarrow> extends_e y ((l,a)#y)"
  by (auto simp: extends_e_def simp flip: map_of_eq_None_iff)

lemma sto_typing_alloc:
  assumes store: "sto_typing y m" and fresh: "l \<notin> set (map fst m)"
    and val_v: "is_val v" and typed: "typing [] y v a"
  shows "extends_e y ((l,a)#y) \<and> sto_typing ((l,a)#y) ((l,v)#m)"
proof
  show ext: "extends_e y ((l,a)#y)"
    using store fresh unfolding sto_typing_def by (auto intro: extends_e_new)
  show "sto_typing ((l,a)#y) ((l,v)#m)"
    unfolding sto_typing_def
  proof (intro conjI allI impI)
    show "sto_ok ((l,v)#m)" using store val_v
      by (auto intro: sto_ok.sto_push sto_typing_ok is_val_lc)
  next
    fix k
    assume "k \<notin> set (map fst ((l,v)#m))"
    with store show "k \<notin> set (map fst ((l,a)#y))"
      unfolding sto_typing_def by auto
  next
    fix k b
    assume lookup: "binds k b ((l,a)#y)"
    show "\<exists>t. is_val t \<and> binds k t ((l,v)#m) \<and> typing [] ((l,a)#y) t b"
    proof (cases "k = l")
      case True
      then show ?thesis using lookup val_v typing_store_weaken[OF typed ext] by auto
    next
      case False
      with lookup have "binds k b y" by simp
      from sto_typing_lookup[OF store this]
      show ?thesis using False ext by (auto intro: typing_store_weaken)
    qed
  qed
qed

lemma typed_val_arr:
  "is_val t \<Longrightarrow> typing [] y t (Arr a b) \<Longrightarrow> \<exists>u. t = Abs u \<and> lc (Abs u)"
  by (cases rule: is_val.cases) (auto elim: typing.cases)

lemma typed_val_ref:
  "is_val t \<Longrightarrow> typing [] y t (TRef a) \<Longrightarrow> \<exists>l. t = Loc l \<and> binds l a y"
  by (cases rule: is_val.cases) (auto elim: typing.cases)

lemma typed_val_int:
  "is_val t \<Longrightarrow> typing [] y t TInt \<Longrightarrow> \<exists>n. t = Num n"
  by (cases rule: is_val.cases) (auto elim: typing.cases)

lemma postI:
  "extends_e y z \<Longrightarrow> sto_typing z m \<Longrightarrow> is_val t \<Longrightarrow>
    typing [] z t a \<Longrightarrow> post y a (t,m)"
  unfolding post_def by auto

lemma post_mono_store:
  "extends_e y z \<Longrightarrow> post z a c \<Longrightarrow> post y a c"
  unfolding post_def by (blast intro: extends_e_trans)

definition typed_post :: "conf \<Rightarrow> (conf \<Rightarrow> bool) \<Rightarrow> bool" where
  "typed_post c P \<longleftrightarrow>
    (\<exists>y a. sto_typing y (snd c) \<and> typing [] y (fst c) a \<and> (\<forall>d. post y a d \<longrightarrow> P d))"

lemma typed_postI:
  "sto_typing y m \<Longrightarrow> typing [] y t a \<Longrightarrow>
    (\<And>d. post y a d \<Longrightarrow> P d) \<Longrightarrow> typed_post (t,m) P"
  unfolding typed_post_def by auto

lemma typed_post_continue:
  assumes result: "post y b (w,m)"
    and typed: "\<And>z. extends_e y z \<Longrightarrow> typing [] z w b \<Longrightarrow> typing [] z (k w) a"
    and post: "\<And>d. post y a d \<Longrightarrow> P d"
  shows "typed_post (k w,m) P"
proof -
  from result obtain z where "extends_e y z" "sto_typing z m" "typing [] z w b"
    unfolding post_def by auto
  then show ?thesis
    by (blast intro: typed_postI typed post post_mono_store)
qed

lemma typed_post_step:
  assumes "typed_post c P"
  shows "coomnibig_step typed_post c P"
proof -
  obtain t m where conf: "c = (t,m)" by (cases c)
  from assms obtain y a where store: "sto_typing y m"
    and typed: "typing [] y t a" and accept: "\<And>d. post y a d \<Longrightarrow> P d"
    unfolding conf typed_post_def by auto
  have ok: "sto_ok m" by (rule sto_typing_ok[OF store])
  have subterm: "\<And>u b. typing [] y u b \<Longrightarrow> typed_post (u,m) (post y b)"
    by (blast intro: typed_postI store)
  have same_store: "\<And>u. is_val u \<Longrightarrow> typing [] y u a \<Longrightarrow> P (u,m)"
    by (blast intro: accept postI store extends_e_refl)
  consider
      (val) "is_val t"
    | (app) f v b where "t = App f v" "typing [] y f (Arr b a)" "typing [] y v b"
    | (ref) u b where "t = Ref u" "a = TRef b" "typing [] y u b"
    | (get) u where "t = Get u" "typing [] y u (TRef a)"
    | (put) u v b where "t = Put u v" "a = TUnit" "typing [] y u (TRef b)" "typing [] y v b"
    | (rand) u where "t = Rand u" "a = TInt" "typing [] y u TInt"
    using typed
    by (cases rule: typing.cases) (auto intro: is_val.intros lc.lc_abs typing_lc)
  then have "coomnibig_step typed_post (t,m) P"
  proof cases
    case val
    then have "P (t,m)" by (rule same_store[OF _ typed])
    with val show ?thesis by auto
  next
    case (app f v b)
    show ?thesis
    proof (cases "is_val f")
      case False
      have eval: "typed_post (f,m) (post y (Arr b a))" by (rule subterm[OF app(2)])
      have cont: "\<forall>w m'. post y (Arr b a) (w,m') \<longrightarrow> typed_post (App w v,m') P"
        by (intro allI impI typed_post_continue[where k="\<lambda>w. App w v"])
           (auto intro: typing.t_app typing_store_weaken[OF app(3)] accept)
      show ?thesis
        unfolding app(1) HOL.induct_forall_def HOL.induct_implies_def
        using False eval cont by (auto intro!: exI[where x="post y (Arr b a)"])
    next
      case True
      note val_f = True
      show ?thesis
      proof (cases "is_val v")
        case False
        have eval: "typed_post (v,m) (post y b)" by (rule subterm[OF app(3)])
        have cont: "\<forall>w m'. post y b (w,m') \<longrightarrow> typed_post (App f w,m') P"
          by (intro allI impI typed_post_continue[where k="App f"])
             (auto intro: typing.t_app typing_store_weaken[OF app(2)] accept)
        show ?thesis
          unfolding app(1) HOL.induct_forall_def HOL.induct_implies_def
          using val_f False eval cont by (auto intro!: exI[where x="post y b"])
      next
        case True
        obtain u where f: "f = Abs u" and closed: "lc (Abs u)"
          using typed_val_arr[OF val_f app(2)] by blast
        have "typing [] y (opn u v) a" using app(2,3) unfolding f by (rule typing_beta)
        then have "typed_post (opn u v,m) P" by (blast intro: typed_postI store accept)
        with True ok closed show ?thesis unfolding app(1) f by auto
      qed
    qed
  next
    case (ref u b)
    show ?thesis
    proof (cases "is_val u")
      case False
      have eval: "typed_post (u,m) (post y b)" by (rule subterm[OF ref(3)])
      have cont: "\<forall>w m'. post y b (w,m') \<longrightarrow> typed_post (Ref w,m') P"
        unfolding ref(2)
        by (intro allI impI typed_post_continue[where k=Ref]) (auto intro: typing.t_ref accept[unfolded ref(2)])
      show ?thesis
        unfolding ref(1) HOL.induct_forall_def HOL.induct_implies_def
        using False eval cont by (auto intro!: exI[where x="post y b"])
    next
      case True
      have alloc: "\<forall>l. l \<notin> set (map fst m) \<longrightarrow> P (Loc l,(l,u)#m)"
      proof (intro allI impI)
        fix l
        assume "l \<notin> set (map fst m)"
        from sto_typing_alloc[OF store this True ref(3)]
        have "post y a (Loc l,(l,u)#m)"
          unfolding ref(2) by (auto intro!: postI[where z="(l,b)#y"] typing.t_loc is_val.v_loc)
        then show "P (Loc l,(l,u)#m)" by (rule accept)
      qed
      show ?thesis
        unfolding ref(1) HOL.induct_forall_def HOL.induct_implies_def
        using True ok alloc by auto
    qed
  next
    case (get u)
    show ?thesis
    proof (cases "is_val u")
      case False
      have eval: "typed_post (u,m) (post y (TRef a))" by (rule subterm[OF get(2)])
      have cont: "\<forall>w m'. post y (TRef a) (w,m') \<longrightarrow> typed_post (Get w,m') P"
        by (intro allI impI typed_post_continue[where k=Get]) (auto intro: typing.t_get accept)
      show ?thesis
        unfolding get(1) HOL.induct_forall_def HOL.induct_implies_def
        using eval cont by (auto intro!: exI[where x="post y (TRef a)"])
    next
      case True
      obtain l where u: "u = Loc l" and loc: "binds l a y"
        using typed_val_ref[OF True get(2)] by blast
      obtain v where "is_val v" and lookup: "binds l v m" and "typing [] y v a"
        using sto_typing_lookup[OF store loc] by blast
      then have "P (v,m)" by (blast intro: same_store)
      with ok lookup show ?thesis unfolding get(1) u by auto
    qed
  next
    case (put u v b)
    show ?thesis
    proof (cases "is_val u")
      case False
      have eval: "typed_post (u,m) (post y (TRef b))" by (rule subterm[OF put(3)])
      have cont: "\<forall>w m'. post y (TRef b) (w,m') \<longrightarrow> typed_post (Put w v,m') P"
        by (intro allI impI typed_post_continue[where k="\<lambda>w. Put w v"])
           (auto intro: typing.t_put typing_store_weaken[OF put(4)] accept[unfolded put(2)])
      show ?thesis
        unfolding put(1) HOL.induct_forall_def HOL.induct_implies_def
        using False eval cont by (auto intro!: exI[where x="post y (TRef b)"])
    next
      case True
      note val_u = True
      show ?thesis
      proof (cases "is_val v")
        case False
        have eval: "typed_post (v,m) (post y b)" by (rule subterm[OF put(4)])
        have cont: "\<forall>w m'. post y b (w,m') \<longrightarrow> typed_post (Put u w,m') P"
          by (intro allI impI typed_post_continue[where k="Put u"])
             (auto intro: typing.t_put typing_store_weaken[OF put(3)] accept[unfolded put(2)])
        show ?thesis
          unfolding put(1) HOL.induct_forall_def HOL.induct_implies_def
          using val_u False eval cont by (auto intro!: exI[where x="post y b"])
      next
        case True
        obtain l where u: "u = Loc l" and loc: "binds l b y"
          using typed_val_ref[OF val_u put(3)] by blast
        have updated: "sto_typing y ((l,v)#m)" by (rule sto_typing_update[OF store loc True put(4)])
        have "post y a (EUnit,(l,v)#m)"
          unfolding put(2)
          by (rule postI[OF extends_e_refl updated is_val.v_unit typing.t_unit]) simp
        then have "P (EUnit,(l,v)#m)" by (rule accept)
        with True ok show ?thesis unfolding put(1) u by auto
      qed
    qed
  next
    case (rand u)
    show ?thesis
    proof (cases "is_val u")
      case False
      have eval: "typed_post (u,m) (post y TInt)" by (rule subterm[OF rand(3)])
      have cont: "\<forall>w m'. post y TInt (w,m') \<longrightarrow> typed_post (Rand w,m') P"
        by (intro allI impI typed_post_continue[where k=Rand])
           (auto intro: typing.t_rand accept[unfolded rand(2)])
      show ?thesis
        unfolding rand(1) HOL.induct_forall_def HOL.induct_implies_def
        using False eval cont by (auto intro!: exI[where x="post y TInt"])
    next
      case True
      obtain n where u: "u = Num n" using typed_val_int[OF True rand(3)] by blast
      have "\<And>i. P (Num i,m)"
        by (rule same_store[unfolded rand(2), OF is_val.v_num typing.t_num]) simp
      then show ?thesis
        unfolding rand(1) u HOL.induct_forall_def HOL.induct_implies_def by auto
    qed
  qed
  then show ?thesis unfolding conf .
qed

theorem coomnibig_soundness_result: "coomnibig_soundness"
  unfolding coomnibig_soundness_def
  by (blast intro: coomnibig_coinduct[OF typed_postI typed_post_step])

end
