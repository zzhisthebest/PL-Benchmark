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
coinductive coomnibig :: "conf \<Rightarrow> (conf \<Rightarrow> bool) \<Rightarrow> bool" where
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

theorem coomnibig_soundness_result: "coomnibig_soundness"
  sorry

end
