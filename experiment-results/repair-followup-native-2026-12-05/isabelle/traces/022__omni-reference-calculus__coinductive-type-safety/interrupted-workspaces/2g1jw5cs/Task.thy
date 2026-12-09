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

(* Isabelle2025's generated coinduction proof can normalize the premises
   in different orders. An explicit binder order for set_s lets Isabelle
   generate the rule with the same premises and conclusion. *)
coinductive coomnibig :: "conf \<Rightarrow> (conf \<Rightarrow> bool) \<Rightarrow> bool" where
  val_s: "is_val (fst c) \<Longrightarrow> P c \<Longrightarrow> coomnibig c P"
| beta_s: "sto_ok m \<Longrightarrow> lc (Abs t) \<Longrightarrow> is_val v \<Longrightarrow> coomnibig (opn t v,m) P \<Longrightarrow> coomnibig (App (Abs t) v,m) P"
| rand_s: "(\<And>i. i < max n 1 \<Longrightarrow> P (Num i,m)) \<Longrightarrow> coomnibig (Rand (Num n),m) P"
| ref_s: "sto_ok m \<Longrightarrow> is_val t \<Longrightarrow> (\<And>l. l \<notin> set (map fst m) \<Longrightarrow> P (Loc l,(l,t)#m)) \<Longrightarrow> coomnibig (Ref t,m) P"
| get_s: "sto_ok m \<Longrightarrow> binds l t m \<Longrightarrow> P (t,m) \<Longrightarrow> coomnibig (Get (Loc l),m) P"
| set_s: "sto_ok m \<Longrightarrow> is_val v \<Longrightarrow> P (EUnit,(l,v)#m) \<Longrightarrow> coomnibig (Put (Loc l) v,m) P"
    for l P m v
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

lemma finite_nat_fresh:
  assumes "finite (L :: nat set)"
  obtains x where "x \<notin> L"
  using assms by (metis infinite_UNIV_nat subsetI subset_UNIV subset_antisym)

lemma typing_lc:
  "typing e y t a \<Longrightarrow> lc t"
  by (induction rule: typing.induct) (auto intro: lc.intros)

lemma oprec_injective_on_opening:
  assumes "i \<noteq> j" "oprec i u (oprec j (FV x) t) = oprec j (FV x) t"
  shows "oprec i u t = t"
  using assms
  by (induction t arbitrary: i j) (auto split: if_splits, metis nat.inject)

lemma lc_oprec:
  "lc t \<Longrightarrow> oprec k u t = t"
proof (induction arbitrary: k rule: lc.induct)
  case (lc_abs L t)
  then obtain x where "x \<notin> L"
    by (meson finite_nat_fresh)
  with lc_abs have "oprec (Suc k) u (opn t (FV x)) = opn t (FV x)"
    by blast
  from oprec_injective_on_opening[OF _ this] show ?case by simp
qed auto

lemma extends_e_refl: "extends_e e e"
  by (simp add: extends_e_def)

lemma extends_e_trans:
  "extends_e e f \<Longrightarrow> extends_e f g \<Longrightarrow> extends_e e g"
  by (auto simp: extends_e_def)

lemma extends_e_cons:
  "extends_e e f \<Longrightarrow> extends_e ((x,v)#e) ((x,v)#f)"
  by (auto simp: extends_e_def)

lemma typing_mono:
  assumes "typing e y t a" "env_ok f" "extends_e e f" "extends_e y z"
  shows "typing f z t a"
  using assms
proof (induction arbitrary: f z rule: typing.induct)
  case (t_var e x t y)
  then show ?case by (auto simp: extends_e_def intro: typing.t_var)
next
  case (t_abs L u e y t b)
  show ?case
  proof (rule typing.t_abs[where L="L \<union> set (map fst f)"])
    show "finite (L \<union> set (map fst f))" using t_abs.hyps(1) by simp
  next
    fix x
    assume fresh: "x \<notin> L \<union> set (map fst f)"
    show "typing ((x,u)#f) z (opn t (FV x)) b"
      by (rule t_abs.IH) (use fresh t_abs.prems in \<open>auto intro: extends_e_cons\<close>)
  qed
next
  case (t_loc e l t y)
  then show ?case by (auto simp: extends_e_def intro: typing.t_loc)
qed (blast intro: typing.intros)+

lemma typing_store_mono:
  "typing [] y t a \<Longrightarrow> extends_e y z \<Longrightarrow> typing [] z t a"
  by (rule typing_mono) (auto intro: extends_e_refl)

fun free_vars where
  "free_vars (BV i) = {}"
| "free_vars (FV x) = {x}"
| "free_vars (Abs t) = free_vars t"
| "free_vars (App t v) = free_vars t \<union> free_vars v"
| "free_vars EUnit = {}"
| "free_vars (Num n) = {}"
| "free_vars (Loc l) = {}"
| "free_vars (Ref t) = free_vars t"
| "free_vars (Get t) = free_vars t"
| "free_vars (Put t v) = free_vars t \<union> free_vars v"
| "free_vars (Rand t) = free_vars t"

lemma finite_free_vars [simp]: "finite (free_vars t)"
  by (induction t) auto

fun subst_fv where
  "subst_fv x u (BV i) = BV i"
| "subst_fv x u (FV y) = (if x = y then u else FV y)"
| "subst_fv x u (Abs t) = Abs (subst_fv x u t)"
| "subst_fv x u (App t v) = App (subst_fv x u t) (subst_fv x u v)"
| "subst_fv x u EUnit = EUnit"
| "subst_fv x u (Num n) = Num n"
| "subst_fv x u (Loc l) = Loc l"
| "subst_fv x u (Ref t) = Ref (subst_fv x u t)"
| "subst_fv x u (Get t) = Get (subst_fv x u t)"
| "subst_fv x u (Put t v) = Put (subst_fv x u t) (subst_fv x u v)"
| "subst_fv x u (Rand t) = Rand (subst_fv x u t)"

lemma subst_fv_oprec:
  "x \<noteq> z \<Longrightarrow> lc u \<Longrightarrow>
   subst_fv x u (oprec k (FV z) t) = oprec k (FV z) (subst_fv x u t)"
  by (induction t arbitrary: k) (auto simp: lc_oprec)

lemma subst_fv_open_fresh:
  "x \<notin> free_vars t \<Longrightarrow> subst_fv x u (oprec k (FV x) t) = oprec k u t"
  by (induction t arbitrary: k) auto

lemma typing_subst_fv:
  assumes "typing e y t b" "typing [] y u a" "binds x a e" "env_ok f"
    "\<And>z c. z \<noteq> x \<Longrightarrow> binds z c e \<Longrightarrow> binds z c f"
  shows "typing f y (subst_fv x u t) b"
  using assms
proof (induction arbitrary: f rule: typing.induct)
  case (t_var e z b y)
  show ?case
  proof (cases "x = z")
    case True
    then have "a = b" using t_var.hyps(2) t_var.prems(2) by simp
    moreover have "typing f y u a"
      by (rule typing_mono[OF t_var.prems(1,3)]) (simp_all add: extends_e_def)
    ultimately show ?thesis using True by simp
  next
    case False
    with t_var show ?thesis by (auto intro: typing.t_var)
  qed
next
  case (t_abs L c e y t b)
  show ?case
    unfolding subst_fv.simps
  proof (rule typing.t_abs[where L="insert x (L \<union> set (map fst f))"])
    show "finite (insert x (L \<union> set (map fst f)))"
      using t_abs.hyps(1) by simp
  next
    fix z
    assume fresh: "z \<notin> insert x (L \<union> set (map fst f))"
    have "typing ((z,c)#f) y (subst_fv x u (opn t (FV z))) b"
    proof (rule t_abs.IH)
      show "z \<notin> L" using fresh by simp
      show "typing [] y u a" by (rule t_abs.prems(1))
      show "binds x a ((z,c)#e)" using fresh t_abs.prems(2) by auto
      show "env_ok ((z,c)#f)" using fresh t_abs.prems(3) by simp
      fix w d
      assume "w \<noteq> x" "binds w d ((z,c)#e)"
      then show "binds w d ((z,c)#f)" using t_abs.prems(4) by auto
    qed
    then show "typing ((z,c)#f) y (opn (subst_fv x u t) (FV z)) b"
      using fresh typing_lc[OF t_abs.prems(1)] by (simp add: subst_fv_oprec)
  qed
qed (auto intro: typing.intros)

lemma typing_beta:
  assumes "typing [] y (Abs t) (Arr a b)" "typing [] y v a"
  shows "typing [] y (opn t v) b"
proof -
  from assms(1) obtain L where fin: "finite L"
    and body: "\<And>x. x \<notin> L \<Longrightarrow> typing [(x,a)] y (opn t (FV x)) b"
    by (cases rule: typing.cases) auto
  have "finite (L \<union> free_vars t)" using fin by simp
  then obtain x where fresh: "x \<notin> L \<union> free_vars t" by (rule finite_nat_fresh)
  have "typing [] y (subst_fv x v (opn t (FV x))) b"
    using fresh assms(2) by (intro typing_subst_fv[OF body]) auto
  then show ?thesis using fresh by (simp add: subst_fv_open_fresh)
qed

lemma sto_typing_ok: "sto_typing y m \<Longrightarrow> sto_ok m"
  by (simp add: sto_typing_def)

lemma sto_typing_lookup:
  "sto_typing y m \<Longrightarrow> binds l a y \<Longrightarrow>
   \<exists>t. is_val t \<and> binds l t m \<and> typing [] y t a"
  by (simp add: sto_typing_def)

lemma extends_e_fresh:
  assumes "sto_typing y m" "l \<notin> set (map fst m)"
  shows "extends_e y ((l,a)#y)"
proof -
  have "l \<notin> set (map fst y)" using assms unfolding sto_typing_def by blast
  then have "map_of y l = None" by (simp add: map_of_eq_None_iff)
  then show ?thesis by (auto simp: extends_e_def)
qed

lemma extends_e_same:
  "binds l a y \<Longrightarrow> extends_e y ((l,a)#y)"
  by (auto simp: extends_e_def)

lemma sto_typing_push:
  assumes store: "sto_typing y m"
    and val: "is_val v"
    and typed: "typing [] y v a"
    and ext: "extends_e y ((l,a)#y)"
  shows "sto_typing ((l,a)#y) ((l,v)#m)"
proof -
  have ok: "sto_ok ((l,v)#m)"
    by (rule sto_ok.sto_push[OF sto_typing_ok[OF store] typing_lc[OF typed]])
  have domain: "\<And>k. k \<notin> set (map fst ((l,v)#m)) \<Longrightarrow>
    k \<notin> set (map fst ((l,a)#y))"
    using store by (auto simp: sto_typing_def)
  have contents: "\<exists>t. is_val t \<and> binds k t ((l,v)#m) \<and> typing [] ((l,a)#y) t b"
    if binding: "binds k b ((l,a)#y)" for k b
  proof (cases "k = l")
    case True
    with binding val typing_store_mono[OF typed ext] show ?thesis
      by auto
  next
    case False
    with binding have "binds k b y" by simp
    from sto_typing_lookup[OF store this] False ext show ?thesis
      by (auto intro: typing_store_mono)
  qed
  show ?thesis using ok domain contents unfolding sto_typing_def by blast
qed

lemma postI:
  "extends_e y z \<Longrightarrow> sto_typing z m \<Longrightarrow> is_val t \<Longrightarrow>
   typing [] z t a \<Longrightarrow> post y a (t,m)"
  unfolding post_def by force

lemma post_extends:
  "extends_e y z \<Longrightarrow> post z a c \<Longrightarrow> post y a c"
  unfolding post_def by (blast intro: extends_e_trans)

lemma val_arr_form:
  "is_val t \<Longrightarrow> typing [] y t (Arr a b) \<Longrightarrow> \<exists>s. t = Abs s"
  by (cases rule: is_val.cases) (auto elim: typing.cases)

lemma val_ref_form:
  "is_val t \<Longrightarrow> typing [] y t (TRef a) \<Longrightarrow> \<exists>l. t = Loc l"
  by (cases rule: is_val.cases) (auto elim: typing.cases)

lemma val_int_form:
  "is_val t \<Longrightarrow> typing [] y t TInt \<Longrightarrow> \<exists>n. t = Num n"
  by (cases rule: is_val.cases) (auto elim: typing.cases)

(* Continuations keep their original postcondition as the store typing grows. *)
definition sound_state where
  "sound_state c P \<longleftrightarrow>
    (\<exists>y a. sto_typing y (snd c) \<and> typing [] y (fst c) a \<and> (\<forall>d. post y a d \<longrightarrow> P d))"

lemma sound_stateI:
  "sto_typing y m \<Longrightarrow> typing [] y t a \<Longrightarrow>
   (\<And>d. post y a d \<Longrightarrow> P d) \<Longrightarrow> sound_state (t,m) P"
  unfolding sound_state_def by force

lemma sound_state_resume:
  assumes post: "post y a (w,m)"
    and typed: "\<And>z. extends_e y z \<Longrightarrow> typing [] z w a \<Longrightarrow> typing [] z (f w) b"
    and result: "\<And>d. post y b d \<Longrightarrow> P d"
  shows "sound_state (f w,m) P"
proof -
  from post obtain z where ext: "extends_e y z" and store: "sto_typing z m"
    and w: "typing [] z w a"
    unfolding post_def by auto
  show ?thesis by (rule sound_stateI[OF store typed[OF ext w]]) (blast intro: post_extends[OF ext] result)
qed

lemma sound_state_coomnibig:
  assumes state: "sound_state c P"
  shows "coomnibig c P"
  using state
proof (coinduct rule: coomnibig.coinduct[where X=sound_state])
  case (coomnibig c P)
    obtain t m where conf: "c = (t,m)" by (cases c)
    from coomnibig obtain y a where store: "sto_typing y m"
      and typed: "typing [] y t a"
      and result: "\<And>d. post y a d \<Longrightarrow> P d"
      unfolding sound_state_def conf by auto
    have ok: "sto_ok m" by (rule sto_typing_ok[OF store])
    have eval: "sound_state (s,m) (post y b)" if "typing [] y s b" for s b
      by (rule sound_stateI[OF store that]) assumption
    have resume: "\<forall>w m'. post y b (w,m') \<longrightarrow> sound_state (f w,m') P"
      if "\<And>z w. extends_e y z \<Longrightarrow> typing [] z w b \<Longrightarrow> typing [] z (f w) a"
      for b f
      by (intro allI impI, rule sound_state_resume[where f=f and y=y and a=b and b=a])
         (assumption | rule that result)+
    have finish: "P (v,m)" if "is_val v" and "typing [] y v a" for v
      by (rule result[OF postI[OF extends_e_refl store that]])
    show ?case
    proof (cases "is_val t")
      case True
      then show ?thesis using finish[OF True typed] conf by force
    next
      case False
      note not_val = False
      show ?thesis
      proof (cases t)
        case (App s v)
        from typed[unfolded App] obtain b where s: "typing [] y s (Arr b a)"
          and v: "typing [] y v b"
          by (cases rule: typing.cases) auto
        show ?thesis
        proof (cases "is_val s")
          case False
          have cont: "\<forall>w m'. post y (Arr b a) (w,m') \<longrightarrow> sound_state (App w v,m') P"
            by (rule resume[where f="\<lambda>w. App w v"]) (blast intro: typing.t_app typing_store_mono[OF v])
          have ?app_1.0
            apply (rule exI[where x=s], rule exI[where x=m], rule exI[where x="post y (Arr b a)"],
                rule exI[where x=v], rule exI[where x=P])
            using conf[unfolded App] False eval[OF s] cont
            by blast
          then show ?thesis by blast
        next
          case True
          note val_s = True
          show ?thesis
          proof (cases "is_val v")
            case False
            have cont: "\<forall>w m'. post y b (w,m') \<longrightarrow> sound_state (App s w,m') P"
              by (rule resume[where f="App s"]) (blast intro: typing.t_app typing_store_mono[OF s])
            have ?app_2.0
              apply (rule exI[where x=s], rule exI[where x=v], rule exI[where x=m],
                  rule exI[where x="post y b"], rule exI[where x=P])
              using conf[unfolded App] val_s False eval[OF v] cont by blast
            then show ?thesis by blast
          next
            case True
            from val_arr_form[OF val_s s] obtain body where abs: "s = Abs body" by blast
            have opened: "typing [] y (opn body v) a" by (rule typing_beta[OF s[unfolded abs] v])
            have body_lc: "lc (Abs body)" by (rule typing_lc[OF s[unfolded abs]])
            have opened_state: "sound_state (opn body v,m) P"
              by (rule sound_stateI[OF store opened]) (rule result)
            have ?beta_s
              apply (rule exI[where x=m], rule exI[where x=body], rule exI[where x=v], rule exI[where x=P])
              using conf[unfolded App abs] ok body_lc True opened_state by blast
            then show ?thesis by blast
          qed
        qed
      next
        case (Ref s)
        from typed[unfolded Ref] obtain b where a: "a = TRef b" and s: "typing [] y s b"
          by (cases rule: typing.cases) auto
        show ?thesis
        proof (cases "is_val s")
          case False
          have cont: "\<forall>w m'. post y b (w,m') \<longrightarrow> sound_state (Ref w,m') P"
            by (rule resume[unfolded a, where f=Ref]) (blast intro: typing.t_ref)
          have ?ref_1.0
            apply (rule exI[where x=s], rule exI[where x=m], rule exI[where x="post y b"], rule exI[where x=P])
            using conf[unfolded Ref] False eval[OF s] cont by blast
          then show ?thesis by blast
        next
          case True
          have alloc: "\<forall>l. l \<notin> set (map fst m) \<longrightarrow> P (Loc l,(l,s)#m)"
          proof (intro allI impI)
            fix l
            assume fresh: "l \<notin> set (map fst m)"
            have ext: "extends_e y ((l,b)#y)" by (rule extends_e_fresh[OF store fresh])
            have store': "sto_typing ((l,b)#y) ((l,s)#m)"
              by (rule sto_typing_push[OF store True s ext])
            have loc: "typing [] ((l,b)#y) (Loc l) a"
              unfolding a by (rule typing.t_loc) simp_all
            show "P (Loc l,(l,s)#m)"
              by (rule result[OF postI[OF ext store' is_val.v_loc loc]])
          qed
          have ?ref_s
            apply (rule exI[where x=m], rule exI[where x=s], rule exI[where x=P])
            using conf[unfolded Ref] ok True alloc by blast
          then show ?thesis by blast
        qed
      next
        case (Get s)
        from typed[unfolded Get] have s: "typing [] y s (TRef a)"
          by (cases rule: typing.cases) auto
        show ?thesis
        proof (cases "is_val s")
          case False
          have cont: "\<forall>w m'. post y (TRef a) (w,m') \<longrightarrow> sound_state (Get w,m') P"
            by (rule resume[where f=Get]) (blast intro: typing.t_get)
          have ?get_1.0
            apply (rule exI[where x=s], rule exI[where x=m],
                rule exI[where x="post y (TRef a)"], rule exI[where x=P])
            using conf[unfolded Get] eval[OF s] cont by blast
          then show ?thesis by blast
        next
          case True
          from val_ref_form[OF True s] obtain l where loc: "s = Loc l" by blast
          from s[unfolded loc] have "binds l a y" by (cases rule: typing.cases) auto
          from sto_typing_lookup[OF store this] obtain v where
            binding: "binds l v m" and val: "is_val v" and v: "typing [] y v a"
            by blast
          have ?get_s
            apply (rule exI[where x=m], rule exI[where x=l], rule exI[where x=v], rule exI[where x=P])
            using conf[unfolded Get loc] ok binding finish[OF val v] by blast
          then show ?thesis by blast
        qed
      next
        case (Put s v)
        from typed[unfolded Put] obtain b where a: "a = TUnit"
          and s: "typing [] y s (TRef b)" and v: "typing [] y v b"
          by (cases rule: typing.cases) auto
        show ?thesis
        proof (cases "is_val s")
          case False
          have cont: "\<forall>w m'. post y (TRef b) (w,m') \<longrightarrow> sound_state (Put w v,m') P"
            by (rule resume[unfolded a, where f="\<lambda>w. Put w v"])
               (blast intro: typing.t_put typing_store_mono[OF v])
          have ?set_1.0
            apply (rule exI[where x=s], rule exI[where x=m], rule exI[where x="post y (TRef b)"],
                rule exI[where x=v], rule exI[where x=P])
            using conf[unfolded Put] False eval[OF s] cont by blast
          then show ?thesis by blast
        next
          case True
          note val_s = True
          show ?thesis
          proof (cases "is_val v")
            case False
            have cont: "\<forall>w m'. post y b (w,m') \<longrightarrow> sound_state (Put s w,m') P"
              by (rule resume[unfolded a, where f="Put s"])
                 (blast intro: typing.t_put typing_store_mono[OF s])
            have ?set_2.0
              apply (rule exI[where x=s], rule exI[where x=v], rule exI[where x=m],
                  rule exI[where x="post y b"], rule exI[where x=P])
              using conf[unfolded Put] val_s False eval[OF v] cont by blast
            then show ?thesis by blast
          next
            case True
            from val_ref_form[OF val_s s] obtain l where loc: "s = Loc l" by blast
            from s[unfolded loc] have "binds l b y" by (cases rule: typing.cases) auto
            then have ext: "extends_e y ((l,b)#y)" by (rule extends_e_same)
            have store': "sto_typing ((l,b)#y) ((l,v)#m)"
              by (rule sto_typing_push[OF store True v ext])
            have unit: "typing [] ((l,b)#y) EUnit a" unfolding a by (simp add: typing.t_unit)
            have updated: "P (EUnit,(l,v)#m)"
              by (rule result[OF postI[OF ext store' is_val.v_unit unit]])
            have ?set_s
              apply (rule exI[where x=l], rule exI[where x=P], rule exI[where x=m], rule exI[where x=v])
              using conf[unfolded Put loc] ok True updated by blast
            then show ?thesis by blast
          qed
        qed
      next
        case (Rand s)
        from typed[unfolded Rand] have a: "a = TInt" and s: "typing [] y s TInt"
          by (auto elim: typing.cases)
        show ?thesis
        proof (cases "is_val s")
          case False
          have cont: "\<forall>w m'. post y TInt (w,m') \<longrightarrow> sound_state (Rand w,m') P"
            by (rule resume[unfolded a, where f=Rand]) (blast intro: typing.t_rand)
          have ?rand_1.0
            apply (rule exI[where x=s], rule exI[where x=m], rule exI[where x="post y TInt"], rule exI[where x=P])
            using conf[unfolded Rand] False eval[OF s] cont by blast
          then show ?thesis by blast
        next
          case True
          from val_int_form[OF True s] obtain n where num: "s = Num n" by blast
          have outcomes: "P (Num i,m)" for i
            by (rule finish[OF is_val.v_num]) (simp add: a typing.t_num)
          have ?rand_s
            apply (rule exI[where x=n], rule exI[where x=P], rule exI[where x=m])
            using conf[unfolded Rand num] outcomes by blast
          then show ?thesis by blast
        qed
      qed (use typed not_val in \<open>auto intro: is_val.intros typing_lc elim: typing.cases\<close>)
    qed
qed

theorem coomnibig_soundness_result: "coomnibig_soundness"
proof (unfold coomnibig_soundness_def, intro allI impI)
  fix m t y a
  assume store: "sto_typing y m" and typed: "typing [] y t a"
  show "coomnibig (t,m) (post y a)"
    by (rule sound_state_coomnibig, rule sound_stateI[OF store typed]) assumption
qed

end
