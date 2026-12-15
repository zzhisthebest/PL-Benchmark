theory Task
  imports Main
begin

datatype dtyp = TInt | TopT | BotT | Arr dtyp dtyp | UnionT dtyp dtyp | Inter dtyp dtyp | TUnit | Prim nat
type_synonym envp = "(nat \<times> dtyp) list"
abbreviation binds where "binds i a g \<equiv> (i,a) \<in> set g"

inductive wft :: "envp \<Rightarrow> dtyp \<Rightarrow> bool" for PG where
  wft_top: "wft PG TopT"
| wft_bot: "wft PG BotT"
| wft_int: "wft PG TInt"
| wft_arrow: "wft PG A \<Longrightarrow> wft PG B \<Longrightarrow> wft PG (Arr A B)"
| wft_or: "wft PG A \<Longrightarrow> wft PG B \<Longrightarrow> wft PG (UnionT A B)"
| wft_and: "wft PG A \<Longrightarrow> wft PG B \<Longrightarrow> wft PG (Inter A B)"
| wft_unit: "wft PG TUnit"
| wft_prim: "binds i A PG \<Longrightarrow> wft PG (Prim i)"

inductive okenvp :: "envp \<Rightarrow> bool" where
  okenvp_empty: "okenvp []"
| okenvp_cons: "okenvp PG \<Longrightarrow> i \<notin> set (map fst PG) \<Longrightarrow> okenvp ((i, TopT) # PG)"
| okenvp_sub: "okenvp PG \<Longrightarrow> wft PG (Prim j) \<Longrightarrow> i \<notin> set (map fst PG) \<Longrightarrow> okenvp ((i, (Prim j)) # PG)"

inductive declarative_subtyping :: "envp \<Rightarrow> dtyp \<Rightarrow> dtyp \<Rightarrow> bool" for PG where
  DS_refl: "okenvp PG \<Longrightarrow> wft PG A \<Longrightarrow> declarative_subtyping PG A A"
| DS_trans: "declarative_subtyping PG A B \<Longrightarrow> declarative_subtyping PG B C \<Longrightarrow> declarative_subtyping PG A C"
| DS_top: "okenvp PG \<Longrightarrow> wft PG A \<Longrightarrow> declarative_subtyping PG A TopT"
| DS_bot: "okenvp PG \<Longrightarrow> wft PG A \<Longrightarrow> declarative_subtyping PG BotT A"
| DS_arrow: "declarative_subtyping PG B A \<Longrightarrow> declarative_subtyping PG C D \<Longrightarrow> declarative_subtyping PG (Arr A C) (Arr B D)"
| DS_and: "declarative_subtyping PG A B \<Longrightarrow> declarative_subtyping PG A C \<Longrightarrow> declarative_subtyping PG A (Inter B C)"
| DS_andl: "okenvp PG \<Longrightarrow> wft PG A \<Longrightarrow> wft PG B \<Longrightarrow> declarative_subtyping PG (Inter A B) A"
| DS_andr: "okenvp PG \<Longrightarrow> wft PG A \<Longrightarrow> wft PG B \<Longrightarrow> declarative_subtyping PG (Inter A B) B"
| DS_or: "declarative_subtyping PG A C \<Longrightarrow> declarative_subtyping PG B C \<Longrightarrow> declarative_subtyping PG (UnionT A B) C"
| DS_orl: "okenvp PG \<Longrightarrow> wft PG A \<Longrightarrow> wft PG B \<Longrightarrow> declarative_subtyping PG A (UnionT A B)"
| DS_orr: "okenvp PG \<Longrightarrow> wft PG A \<Longrightarrow> wft PG B \<Longrightarrow> declarative_subtyping PG B (UnionT A B)"
| DS_distArr: "okenvp PG \<Longrightarrow> wft PG A \<Longrightarrow> wft PG B1 \<Longrightarrow> wft PG B2 \<Longrightarrow> declarative_subtyping PG (Inter (Arr A B1) (Arr A B2) ) (Arr A (Inter B1 B2))"
| DS_distArrU: "okenvp PG \<Longrightarrow> wft PG A1 \<Longrightarrow> wft PG A2 \<Longrightarrow> wft PG B \<Longrightarrow> declarative_subtyping PG (Inter (Arr A1 B) (Arr A2 B) ) (Arr (UnionT A1 A2) B)"
| DS_distOr: "okenvp PG \<Longrightarrow> wft PG A1 \<Longrightarrow> wft PG A2 \<Longrightarrow> wft PG B \<Longrightarrow> declarative_subtyping PG (Inter (UnionT A1 B) (UnionT A2 B) ) (UnionT (Inter A1 A2) B)"
| DS_prim: "okenvp PG \<Longrightarrow> binds i A PG \<Longrightarrow> declarative_subtyping PG (Prim i) A"

inductive ordinary where
  o_int: "ordinary TInt" | o_arrow: "ordinary (Arr a b)" | o_unit: "ordinary TUnit" | o_prim: "ordinary (Prim i)"
definition DisjSpec where "DisjSpec g a b \<longleftrightarrow> (\<forall>c. ordinary c \<longrightarrow> \<not> declarative_subtyping g c (Inter a b))"

datatype tm = BV nat | FV nat | Lit nat | AbsT tm | App tm tm | TypeOf tm dtyp tm dtyp tm | NullT | New nat
fun oprec where
  "oprec k u (BV i) = (if k=i then u else BV i)" | "oprec k u (FV x) = FV x"
| "oprec k u (Lit i) = Lit i" | "oprec k u (AbsT t) = AbsT (oprec (Suc k) u t)"
| "oprec k u (App t v) = App (oprec k u t) (oprec k u v)"
| "oprec k u (TypeOf t a v b w) = TypeOf (oprec k u t) a (oprec (Suc k) u v) b (oprec (Suc k) u w)"
| "oprec k u NullT = NullT" | "oprec k u (New p) = New p"
abbreviation opn where "opn t v \<equiv> oprec 0 v t"
abbreviation env_ok where "env_ok e \<equiv> distinct (map fst e)"

inductive lc where
  lc_var: "lc (FV x)" | lc_lit: "lc (Lit i)"
| lc_abs: "finite L \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> lc (opn t (FV x))) \<Longrightarrow> lc (AbsT t)"
| lc_app: "lc t \<Longrightarrow> lc v \<Longrightarrow> lc (App t v)"
| lc_typeof: "finite L \<Longrightarrow> lc t \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> lc (opn v (FV x))) \<Longrightarrow>
   (\<And>x. x \<notin> L \<Longrightarrow> lc (opn w (FV x))) \<Longrightarrow> lc (TypeOf t a v b w)"
| lc_null: "lc NullT" | lc_new: "lc (New p)"
inductive is_val where
  val_int: "is_val (Lit i)" | val_abs: "lc (AbsT t) \<Longrightarrow> is_val (AbsT t)"
| val_null: "is_val NullT" | val_new: "is_val (New p)"
inductive findtype where
  find_int: "findtype (Lit i) TInt"
| find_arr: "lc (AbsT e) \<Longrightarrow> findtype (AbsT e) (Arr TopT BotT)"
| find_null: "findtype NullT TUnit" | find_new: "findtype (New p) (Prim p)"
inductive typing :: "envp \<Rightarrow> (nat \<times> dtyp) list \<Rightarrow> tm \<Rightarrow> dtyp \<Rightarrow> bool" for pg where
  typ_lit: "env_ok g \<Longrightarrow> okenvp pg \<Longrightarrow> typing pg g (Lit i) TInt"
| typ_null: "env_ok g \<Longrightarrow> okenvp pg \<Longrightarrow> typing pg g NullT TUnit"
| typ_var: "env_ok g \<Longrightarrow> okenvp pg \<Longrightarrow> wft pg a \<Longrightarrow> map_of g x = Some a \<Longrightarrow> typing pg g (FV x) a"
| typ_app: "okenvp pg \<Longrightarrow> wft pg a \<Longrightarrow> wft pg b \<Longrightarrow> typing pg g e (Arr a b) \<Longrightarrow> typing pg g f a \<Longrightarrow> typing pg g (App e f) b"
| typ_sub: "typing pg g e b \<Longrightarrow> declarative_subtyping pg b a \<Longrightarrow> typing pg g e a"
| typ_abs: "finite L \<Longrightarrow> okenvp pg \<Longrightarrow> wft pg a \<Longrightarrow> wft pg b \<Longrightarrow>
    (\<And>x. x \<notin> L \<Longrightarrow> typing pg ((x,a)#g) (opn e (FV x)) b) \<Longrightarrow> typing pg g (AbsT e) (Arr a b)"
| typ_typeof: "finite L \<Longrightarrow> typing pg g e (UnionT a b) \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> typing pg ((x,a)#g) (opn v (FV x)) c) \<Longrightarrow>
    (\<And>x. x \<notin> L \<Longrightarrow> typing pg ((x,b)#g) (opn w (FV x)) c) \<Longrightarrow> DisjSpec pg a b \<Longrightarrow> typing pg g (TypeOf e a v b w) c"
| typ_prim: "env_ok g \<Longrightarrow> okenvp pg \<Longrightarrow> wft pg (Prim i) \<Longrightarrow> typing pg g (New i) (Prim i)"
inductive step :: "envp \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" for pg where
  step_appl: "lc f \<Longrightarrow> step pg e e' \<Longrightarrow> step pg (App e f) (App e' f)"
| step_appr: "is_val v \<Longrightarrow> step pg f f' \<Longrightarrow> step pg (App v f) (App v f')"
| step_beta: "lc (AbsT e) \<Longrightarrow> is_val v \<Longrightarrow> step pg (App (AbsT e) v) (opn e v)"
| step_typeof: "lc (TypeOf e a v b w) \<Longrightarrow> step pg e e' \<Longrightarrow> step pg (TypeOf e a v b w) (TypeOf e' a v b w)"
| step_typeofl: "lc (TypeOf v a e b f) \<Longrightarrow> is_val v \<Longrightarrow> findtype v c \<Longrightarrow> declarative_subtyping pg c a \<Longrightarrow> step pg (TypeOf v a e b f) (opn e v)"
| step_typeofr: "lc (TypeOf v a e b f) \<Longrightarrow> is_val v \<Longrightarrow> findtype v c \<Longrightarrow> declarative_subtyping pg c b \<Longrightarrow> step pg (TypeOf v a e b f) (opn f v)"

theorem preservation: "typing pg g e t \<Longrightarrow> step pg e e' \<Longrightarrow> typing pg g e' t"
  sorry

theorem progress: "typing pg [] e t \<Longrightarrow> is_val e \<or> (\<exists>e'. step pg e e')"
  sorry

end
