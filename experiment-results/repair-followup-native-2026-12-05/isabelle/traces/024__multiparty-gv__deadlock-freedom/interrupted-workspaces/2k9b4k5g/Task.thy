theory Task
  imports Typing "HOL-Library.Multiset"
begin

datatype object = Thread nat | Chan nat
primrec expr_refs :: "expr \<Rightarrow> object set" and val_refs :: "gval \<Rightarrow> object set" where
  "expr_refs (Val a) = val_refs a"
| "expr_refs (Var a) = {}"
| "expr_refs (PairE a b) = expr_refs a \<union> expr_refs b"
| "expr_refs (Inj a b) = expr_refs b"
| "expr_refs (InjN a b) = expr_refs b"
| "expr_refs (App a b) = expr_refs a \<union> expr_refs b"
| "expr_refs (UApp a b) = expr_refs a \<union> expr_refs b"
| "expr_refs (Lam a b) = expr_refs b"
| "expr_refs (ULam a b) = expr_refs b"
| "expr_refs (Send a b c d) = expr_refs b \<union> expr_refs d"
| "expr_refs (Recv a b) = expr_refs b"
| "expr_refs (LetE a b c) = expr_refs b \<union> expr_refs c"
| "expr_refs (LetUnit a b) = expr_refs a \<union> expr_refs b"
| "expr_refs (LetProd a b c d) = expr_refs c \<union> expr_refs d"
| "expr_refs (MatchVoid a) = expr_refs a"
| "expr_refs (MatchSum a b c d) = expr_refs a \<union> expr_refs c \<union> expr_refs d"
| "expr_refs (MatchSumN a b) = expr_refs a \<union> \<Union>(set (map expr_refs b))"
| "expr_refs (IfE a b c) = expr_refs a \<union> expr_refs b"
| "expr_refs (Spawn a) = \<Union>(set (map expr_refs a))"
| "expr_refs (Close a) = expr_refs a"
| "expr_refs (Relabel a b) = expr_refs b"
| "val_refs (UnitV) = {}"
| "val_refs (NatV a) = {}"
| "val_refs (PairV a b) = val_refs a \<union> val_refs b"
| "val_refs (InjV a b) = val_refs b"
| "val_refs (InjNV a b) = val_refs b"
| "val_refs (FunV a b) = expr_refs b"
| "val_refs (UFunV a b) = expr_refs b"
| "val_refs (ChanV a b) = {Chan (fst a)}"
definition buf_refs where "buf_refs vs = \<Union>(set (map (\<lambda>z. val_refs (snd z)) vs))"
fun obj_refs :: "expr list \<Rightarrow> heap \<Rightarrow> object \<Rightarrow> object set" where
  "obj_refs es h (Thread i) = (if i < length es then expr_refs (es!i) else {})"
| "obj_refs es h (Chan c) = {x. \<exists>p m q vs. fmlookup h (c,p) = Some m \<and> fmlookup m q = Some vs \<and> x \<in> buf_refs vs}"
definition thread_blocked where "thread_blocked es h i c \<longleftrightarrow> (\<exists>p q k f. ctx k \<and> i < length es \<and> es!i = k (Recv p (Val (ChanV (c,q) f))) \<and> fmlookup h (c,q) \<noteq> None \<and> popq (f p) (c,q) h = None)"
fun active :: "expr list \<Rightarrow> heap \<Rightarrow> object \<Rightarrow> bool" where
  "active es h (Thread i) = (i < length es \<and> es!i \<noteq> Val UnitV)"
| "active es h (Chan c) = (\<exists>p. fmlookup h (c,p) \<noteq> None)"
definition deadlock where "deadlock es h s \<longleftrightarrow> finite s \<and> s \<noteq> {} \<and>
  (\<forall>x\<in>s. active es h x) \<and> (\<forall>i. Thread i \<in> s \<longrightarrow> \<not> can_stepi i es h) \<and>
  (\<forall>i c. Thread i \<in> s \<longrightarrow> thread_blocked es h i c \<longrightarrow> Chan c \<in> s) \<and>
  (\<forall>c x. Chan c \<in> s \<longrightarrow> Chan c \<in> obj_refs es h x \<longrightarrow> x \<in> s)"
definition deadlock_free where "deadlock_free es h \<longleftrightarrow> (\<forall>s. \<not> deadlock es h s)"
inductive reachable for es h where
  "can_stepi i es h \<Longrightarrow> reachable es h (Thread i)"
| "reachable es h (Chan c) \<Longrightarrow> thread_blocked es h i c \<Longrightarrow> reachable es h (Thread i)"
| "Chan c \<in> obj_refs es h x \<Longrightarrow> reachable es h x \<Longrightarrow> reachable es h (Chan c)"
definition fully_reachable where "fully_reachable es h \<longleftrightarrow> (\<forall>x. active es h x \<longrightarrow> reachable es h x)"

section \<open>Typing with endpoint resources\<close>

lemma teq_eq: "teq a b \<Longrightarrow> a = b"
  by (coinduction arbitrary: a b rule: lty.coinduct)
     (erule teq.cases; auto simp: list.in_rel prod.rel_eq)

lemma seqv_eq: "seqv a b \<Longrightarrow> a = b"
  by (coinduction arbitrary: a b rule: sess.coinduct)
     (erule seqv.cases; auto simp: list.in_rel prod.rel_eq)

lemma relabel_id [simp]: "relabelT id s = s"
  by (coinduction arbitrary: s rule: sess.coinduct)
     (case_tac s; auto simp: relabelT.code list.rel_map prod.rel_map
       intro!: list.rel_refl_strong)

lemma relabel_comp: "relabelT f (relabelT g s) = relabelT (f \<circ> g) s"
  by (coinduction arbitrary: s rule: sess.coinduct)
     (case_tac s; auto simp: relabelT.code list.rel_map prod.rel_map
       intro!: list.rel_refl_strong)

datatype resource = Bound string | Endpoint ep sess

abbreviation closed_env :: "string \<Rightarrow> lty option" where
  "closed_env \<equiv> (\<lambda>_. None)"

definition use where
  "use x a = (if unrestricted a then {#} else {#Bound x#})"

inductive rt :: "(string \<Rightarrow> lty option) \<Rightarrow> expr \<Rightarrow> lty \<Rightarrow> resource multiset \<Rightarrow> bool"
  and vt :: "gval \<Rightarrow> lty \<Rightarrow> resource multiset \<Rightarrow> bool"
where
  rt_Val: "vt v a A \<Longrightarrow> rt g (Val v) a A"
| rt_Var: "g x = Some a \<Longrightarrow> rt g (Var x) a (use x a)"
| rt_Pair: "rt g e a A \<Longrightarrow> rt g f b B \<Longrightarrow> rt g (PairE e f) (PairT a b) (A+B)"
| rt_App: "rt g e (FunT a b) A \<Longrightarrow> rt g f a B \<Longrightarrow> rt g (App e f) b (A+B)"
| rt_UApp: "rt g e (UFunT a b) A \<Longrightarrow> rt g f a B \<Longrightarrow> rt g (UApp e f) b (A+B)"
| rt_Lam: "Bound x \<notin># A \<Longrightarrow> rt (g(x \<mapsto> a)) e b (A + use x a) \<Longrightarrow> rt g (Lam x e) (FunT a b) A"
| rt_ULam: "rt (g(x \<mapsto> a)) e b (use x a) \<Longrightarrow> rt g (ULam x e) (UFunT a b) {#}"
| rt_Send: "i < length xs \<Longrightarrow> rt g e (ChanT (SendT p xs)) A \<Longrightarrow> rt g f (fst (xs!i)) B \<Longrightarrow> rt g (Send p e i f) (ChanT (snd (xs!i))) (A+B)"
| rt_Recv: "rt g e (ChanT (RecvT p xs)) A \<Longrightarrow> rt g (Recv p e) (SumNT (map (\<lambda>x. PairT (ChanT (snd x)) (fst x)) xs)) A"
| rt_Let: "Bound x \<notin># B \<Longrightarrow> rt g e a A \<Longrightarrow> rt (g(x \<mapsto> a)) f b (B + use x a) \<Longrightarrow> rt g (LetE x e f) b (A+B)"
| rt_LetUnit: "rt g e UnitT A \<Longrightarrow> rt g f a B \<Longrightarrow> rt g (LetUnit e f) a (A+B)"
| rt_LetProd: "x \<noteq> y \<Longrightarrow> Bound x \<notin># B \<Longrightarrow> Bound y \<notin># B \<Longrightarrow>
     rt g e (PairT a b) A \<Longrightarrow> rt (g(x \<mapsto> a, y \<mapsto> b)) f t (B + use x a + use y b) \<Longrightarrow>
     rt g (LetProd x y e f) t (A+B)"
| rt_Void: "rt g e VoidT A \<Longrightarrow> rt g (MatchVoid e) t A"
| rt_Match: "Bound x \<notin># B \<Longrightarrow> rt g e (SumT a b) A \<Longrightarrow>
     rt (g(x \<mapsto> a)) l t (B + use x a) \<Longrightarrow> rt (g(x \<mapsto> b)) r t (B + use x b) \<Longrightarrow>
     rt g (MatchSum e x l r) t (A+B)"
| rt_InjN: "i < length ts \<Longrightarrow> rt g e (ts!i) A \<Longrightarrow> rt g (InjN i e) (SumNT ts) A"
| rt_MatchN: "length fs = length ts \<Longrightarrow> (ts = [] \<longrightarrow> B = {#}) \<Longrightarrow> rt g e (SumNT ts) A \<Longrightarrow>
     (\<And>i. i < length ts \<Longrightarrow> rt g (fs!i) (FunT (ts!i) t) B) \<Longrightarrow>
     rt g (MatchSumN e fs) t (A+B)"
| rt_If: "rt g e NatT A \<Longrightarrow> rt g f t B \<Longrightarrow> rt g j t B \<Longrightarrow> rt g (IfE e f j) t (A+B)"
| rt_Spawn: "length ss = Suc (length fs) \<Longrightarrow> consistent ss \<Longrightarrow>
     (\<And>i. i < length fs \<Longrightarrow> rt g (fs!i) (FunT (ChanT (ss!Suc i)) UnitT) (R i)) \<Longrightarrow>
     rt g (Spawn fs) (ChanT (ss!0)) (sum R {..<length fs})"
| rt_Close: "rt g e (ChanT EndT) A \<Longrightarrow> rt g (Close e) UnitT A"
| rt_Relabel: "rt g e (ChanT (relabelT f s)) A \<Longrightarrow> rt g (Relabel f e) (ChanT s) A"
| vt_Unit: "vt UnitV UnitT {#}"
| vt_Nat: "vt (NatV n) NatT {#}"
| vt_Pair: "vt v a A \<Longrightarrow> vt w b B \<Longrightarrow> vt (PairV v w) (PairT a b) (A+B)"
| vt_InjL: "vt v a A \<Longrightarrow> vt (InjV True v) (SumT a b) A"
| vt_InjR: "vt v b A \<Longrightarrow> vt (InjV False v) (SumT a b) A"
| vt_InjN: "i < length ts \<Longrightarrow> vt v (ts!i) A \<Longrightarrow> vt (InjNV i v) (SumNT ts) A"
| vt_Fun: "Bound x \<notin># A \<Longrightarrow> rt (closed_env(x \<mapsto> a)) e b (A + use x a) \<Longrightarrow>
     vt (FunV x e) (FunT a b) A"
| vt_UFun: "rt (closed_env(x \<mapsto> a)) e b (use x a) \<Longrightarrow> vt (UFunV x e) (UFunT a b) {#}"
| vt_Chan: "vt (ChanV k f) (ChanT s) {#Endpoint k (relabelT f s)#}"

inductive_cases rt_inv:
  "rt g (Val v) a A"
  "rt g (Var x) a A"
  "rt g (PairE e f) t A"
  "rt g (App e f) t A"
  "rt g (UApp e f) t A"
  "rt g (Lam x e) t A"
  "rt g (ULam x e) t A"
  "rt g (Send p e i f) t A"
  "rt g (Recv p e) t A"
  "rt g (LetE x e f) t A"
  "rt g (LetUnit e f) t A"
  "rt g (LetProd x y e f) t A"
  "rt g (MatchVoid e) t A"
  "rt g (MatchSum e x l r) t A"
  "rt g (Inj b e) t A"
  "rt g (InjN i e) t A"
  "rt g (MatchSumN e fs) t A"
  "rt g (IfE e l r) t A"
  "rt g (Spawn fs) t A"
  "rt g (Close e) t A"
  "rt g (Relabel f e) t A"

inductive_cases vt_shape:
  "vt v UnitT A" "vt v VoidT A" "vt v NatT A"
  "vt v (PairT a b) A" "vt v (SumT a b) A" "vt v (SumNT ts) A"
  "vt v (FunT a b) A" "vt v (UFunT a b) A" "vt v (ChanT s) A"

inductive_cases vt_inv:
  "vt UnitV t A" "vt (NatV n) t A"
  "vt (PairV v w) t A" "vt (InjV b v) t A" "vt (InjNV i v) t A"
  "vt (FunV x e) t A" "vt (UFunV x e) t A" "vt (ChanV k f) t A"

lemma rt_bound:
  "rt g e t A \<Longrightarrow> Bound x \<in># A \<Longrightarrow> g x \<noteq> None"
and vt_bound:
  "vt v t A \<Longrightarrow> Bound x \<notin># A"
  by (induction rule: rt_vt.induct)
     (auto simp: use_def set_mset_sum split: if_splits)

lemma vt_unrestricted:
  "vt v t A \<Longrightarrow> unrestricted t \<Longrightarrow> A = {#}"
  by (induction rule: rt_vt.inducts(2))
     (auto simp: list_all_iff_nth elim: unrestricted.cases)

definition resource_refs where
  "resource_refs R = {Chan (fst k) |k s. Endpoint k s \<in># R}"

lemma resource_refs_simps [simp]:
  "resource_refs {#} = {}"
  "resource_refs (use x a) = {}"
  "resource_refs (A+B) = resource_refs A \<union> resource_refs B"
  "resource_refs {#Endpoint k s#} = {Chan (fst k)}"
  "finite I \<Longrightarrow> resource_refs (sum R I) = (\<Union>i\<in>I. resource_refs (R i))"
  by (auto simp: resource_refs_def use_def set_mset_sum split: if_splits)

lemma rt_refs:
  "rt g e t A \<Longrightarrow> expr_refs e = resource_refs A"
and vt_refs:
  "vt v t A \<Longrightarrow> val_refs v = resource_refs A"
  by (induction rule: rt_vt.induct)
     (auto simp: set_conv_nth)

definition plug_resource where
  "plug_resource x S A =
     sum_mset (image_mset (\<lambda>r. if r = Bound x then S else {#r#}) A)"

lemma plug_resource_simps [simp]:
  "plug_resource x S {#} = {#}"
  "plug_resource x S (A+B) = plug_resource x S A + plug_resource x S B"
  "plug_resource x S {#r#} = (if r = Bound x then S else {#r#})"
  by (simp_all add: plug_resource_def)

lemma plug_resource_sum [simp]:
  "plug_resource x S (sum R I) = (\<Sum>i\<in>I. plug_resource x S (R i))"
  by (induction I rule: infinite_finite_induct) simp_all

lemma plug_resource_idle:
  "Bound x \<notin># A \<Longrightarrow> plug_resource x S A = A"
  by (induction A) (simp_all add: add_mset_add_single)

lemma plug_resource_fresh:
  "Bound y \<notin># S \<Longrightarrow> Bound y \<notin># A \<Longrightarrow> Bound y \<notin># plug_resource x S A"
  by (induction A) (auto simp: add_mset_add_single)

lemma plug_use_eq:
  "unrestricted a \<Longrightarrow> S = {#} \<Longrightarrow> plug_resource x S (use x a) = S"
  "\<not> unrestricted a \<Longrightarrow> plug_resource x S (use x a) = S"
  "x \<noteq> y \<Longrightarrow> plug_resource x S (use y b) = use y b"
  by (simp_all add: use_def)

lemma rt_subst:
  assumes "rt g e t A" "g x = Some a" "vt v a S"
  shows "rt (g(x := z)) (subst x v e) t (plug_resource x S A)"
  using assms(1,2)
proof (induction rule: rt_vt.inducts(1))
  case (rt_Val w b A g)
  then show ?case
    by (simp add: plug_resource_idle[OF vt_bound] rt.rt_Val)
next
  case (rt_Var g y b)
  then show ?case using assms(3) vt_unrestricted
    by (auto simp: use_def intro: rt.intros)
next
  case (rt_Lam y A g b e t)
  then show ?case using vt_bound[OF assms(3)]
    by (cases "x = y") (simp_all add: fun_upd_twist plug_resource_idle plug_use_eq
          intro!: rt.rt_Lam intro: plug_resource_fresh)
next
  case (rt_ULam g y b e t)
  then show ?case
    by (cases "x = y") (simp_all add: fun_upd_twist plug_use_eq intro!: rt.rt_ULam)
next
  case (rt_Let y B g e b A f t)
  then show ?case using vt_bound[OF assms(3)]
    by (cases "x = y") (simp_all add: fun_upd_twist plug_resource_idle plug_use_eq
          intro!: rt.rt_Let intro: plug_resource_fresh)
next
  case (rt_LetProd y w B g e b d A f t)
  then show ?case using vt_bound[OF assms(3)]
    by (cases "x = y \<or> x = w") (auto simp: fun_upd_twist plug_resource_idle plug_use_eq
          intro!: rt.rt_LetProd intro: plug_resource_fresh)
next
  case (rt_Match y B g e b d A l t r)
  then show ?case using vt_bound[OF assms(3)]
    by (cases "x = y") (simp_all add: fun_upd_twist plug_resource_idle plug_use_eq
          intro!: rt.rt_Match intro: plug_resource_fresh)
next
  case (rt_Spawn ss fs g R)
  then show ?case
    by (simp add: nth_map intro!: rt.rt_Spawn)
qed (auto simp: nth_map intro: rt.intros)

lemma rt_subst_closed:
  "rt (closed_env(x \<mapsto> a)) e t (A + use x a) \<Longrightarrow>
    Bound x \<notin># A \<Longrightarrow> vt v a S \<Longrightarrow>
    rt closed_env (subst x v e) t (A+S)"
  using rt_subst[where z=None] vt_unrestricted
  by (fastforce simp: plug_resource_idle use_def split: if_splits)

lemma rt_subst_closed2:
  assumes "rt (closed_env(x \<mapsto> a, y \<mapsto> b)) e t (A + use x a + use y b)"
    "x \<noteq> y" "Bound x \<notin># A" "Bound y \<notin># A" "vt u a U" "vt v b V"
  shows "rt closed_env (subst x u (subst y v e)) t (A+U+V)"
proof -
  have "rt (closed_env(x \<mapsto> a)) (subst y v e) t (A + use x a + V)"
    using rt_subst[OF assms(1), of b v V None] assms
      vt_unrestricted[OF assms(6)] plug_resource_idle[OF assms(4)]
    by (auto simp: fun_upd_def plug_resource_idle plug_use_eq use_def split: if_splits)
  then have "rt closed_env (subst x u (subst y v e)) t ((A+V)+U)"
    using assms vt_bound[OF assms(6)]
    by (auto simp: ac_simps intro: rt_subst_closed)
  then show ?thesis by (simp add: ac_simps)
qed

definition lin_keys where
  "lin_keys g = {x. \<exists>a. fmlookup g x = Some a \<and> \<not> unrestricted a}"

definition lin_resources where
  "lin_resources g = mset_set (Bound ` lin_keys g)"

lemma finite_lin_keys [simp]: "finite (lin_keys g)"
  by (rule finite_subset[OF _ finite_fmdom'[of g]]) (auto simp: lin_keys_def fmlookup_dom'_iff)

lemma lin_empty [simp]: "lin_resources fmempty = {#}"
  by (simp add: lin_resources_def lin_keys_def)

lemma lin_unrestricted: "env_unr g \<Longrightarrow> lin_resources g = {#}"
  by (auto simp: lin_resources_def lin_keys_def env_unr_def)

lemma lin_fresh: "fmlookup g x = None \<Longrightarrow> Bound x \<notin># lin_resources g"
  by (simp add: lin_resources_def lin_keys_def)

lemma lin_update:
  "fmlookup g x = None \<Longrightarrow> lin_resources (fmupd x a g) = lin_resources g + use x a"
  by (cases "unrestricted a")
     (auto simp: lin_resources_def lin_keys_def use_def image_Collect ac_simps
           intro!: arg_cong[where f=mset_set])

definition agrees where
  "agrees G g \<longleftrightarrow> (\<forall>x a. fmlookup g x = Some a \<longrightarrow> G x = Some a)"

lemma agrees_update:
  "agrees G g \<Longrightarrow> agrees (G(x \<mapsto> a)) (fmupd x a g)"
  by (auto simp: agrees_def)

lemma agrees_add:
  "disj_env g h \<Longrightarrow> agrees G (fmadd h g) \<Longrightarrow> agrees G g \<and> agrees G h"
  by (auto simp: agrees_def disj_env_def fmlookup_dom_iff dest: teq_eq)

lemma lin_add:
  assumes "disj_env g h"
  shows "lin_resources (fmadd h g) = lin_resources g + lin_resources h"
proof -
  have keys: "lin_keys (fmadd h g) = lin_keys g \<union> lin_keys h"
    "lin_keys g \<inter> lin_keys h = {}"
    using assms by (auto simp: lin_keys_def disj_env_def fmlookup_dom_iff dest: teq_eq)
  then show ?thesis
    unfolding lin_resources_def by (simp add: image_Un mset_set_Union)
qed

lemma union_env_lookups:
  assumes "disj_union g gs"
  shows "(\<forall>h\<in>set gs. \<forall>x t. fmlookup h x = Some t \<longrightarrow> fmlookup g x = Some t)"
    "(\<forall>x t. fmlookup g x = Some t \<longrightarrow> (\<exists>h\<in>set gs. fmlookup h x = Some t))"
  using assms by (auto simp: disj_union_def intro: teq.intros dest: teq_eq
      elim!: option.rel_cases split: option.splits)

lemma sum_mset_set_disjoint:
  assumes "finite I" "\<And>i. i \<in> I \<Longrightarrow> finite (F i)"
    "\<And>i j. i \<in> I \<Longrightarrow> j \<in> I \<Longrightarrow> i \<noteq> j \<Longrightarrow> F i \<inter> F j = {}"
  shows "(\<Sum>i\<in>I. mset_set (F i)) = mset_set (\<Union>i\<in>I. F i)"
  using assms by (induction I rule: finite_induct) (auto simp: mset_set_Union)

lemma lin_disj_union:
  assumes "disj_union g gs"
  shows "lin_resources g = (\<Sum>i<length gs. lin_resources (gs!i))"
proof -
  have disj: "lin_keys (gs!i) \<inter> lin_keys (gs!j) = {}"
    if "i < length gs" "j < length gs" "i \<noteq> j" for i j
    using assms that by (auto simp: disj_union_def disj_env_def lin_keys_def)
  have keys: "lin_keys g = (\<Union>i<length gs. lin_keys (gs!i))"
    using union_env_lookups[OF assms] by (auto simp: lin_keys_def set_conv_nth)
  show ?thesis unfolding lin_resources_def keys
    by (subst sum_mset_set_disjoint) (auto simp: disj image_UN)
qed

lemma rt_initial_aux:
  assumes "typed g e t" "agrees G g"
  shows "rt G e t (lin_resources g)"
  using assms
proof (induction arbitrary: G rule: typed.induct)
  case (3 g x t u)
  have "G x = Some t" using "3.prems" by (simp add: agrees_def)
  then show ?case using "3.hyps"
    by (simp add: lin_update lin_unrestricted teq_eq intro: rt.rt_Var)
next
  case (19 gs fs ss g)
  have A: "agrees G (gs!i)" if "i<length fs" for i
    using "19.hyps" "19.prems" union_env_lookups(1)[OF "19.hyps"(4)] that
    by (auto simp: agrees_def)
  show ?case using "19.hyps" "19.IH" A
    by (simp add: lin_disj_union intro!: rt.rt_Spawn)
qed (auto simp: lin_unrestricted lin_add lin_update intro: rt.intros
       dest: teq_eq agrees_update lin_fresh agrees_add)

lemma rt_initial:
  "typed fmempty e t \<Longrightarrow> rt closed_env e t {#}"
  using rt_initial_aux[of fmempty e t closed_env] by (simp add: agrees_def)

lemma rt_pure:
  assumes "pure_step e f" "rt closed_env e t A"
  shows "rt closed_env f t A"
  using assms
  by (cases rule: pure_step.cases)
     (fastforce elim!: rt_inv vt_inv simp: ac_simps relabel_comp
         intro: rt.intros rt_subst_closed rt_subst_closed2)+

lemma rt_ctx1:
  assumes "ctx1 k" "rt g (k e) t A"
  obtains u X Y where "A = X+Y" "rt g e u X"
    "\<And>f Z. rt g f u Z \<Longrightarrow> rt g (k f) t (Z+Y)"
  using assms
proof (cases rule: ctx1.cases)
  case (19 p fs)
  then obtain ss R where V: "length ss = Suc (length fs)" "consistent ss"
    "\<And>i. i < length fs \<Longrightarrow>
      rt g ((fs[p := e])!i) (FunT (ChanT (ss!Suc i)) UnitT) (R i)"
    "A = (\<Sum>i<length fs. R i)"
    using assms by (auto elim!: rt_inv)
  let ?I = "{..<length fs} - {p}"
  have p: "p \<in> {..<length fs}" using 19 by simp
  show ?thesis
  proof (rule that[where X="R p" and Y="sum R ?I" and u="FunT (ChanT (ss!Suc p)) UnitT"])
    show "A = R p + sum R ?I" using V(4) sum.remove[of "{..<length fs}" p R] p by simp
    show "rt g e (FunT (ChanT (ss!Suc p)) UnitT) (R p)" using V(3)[of p] p by simp
    fix f Z
    assume Z: "rt g f (FunT (ChanT (ss!Suc p)) UnitT) Z"
    have "rt g (Spawn (fs[p := f])) (ChanT (ss!0)) (sum (R(p := Z)) {..<length fs})"
      using Z V(1-3) p by (intro rt.rt_Spawn) (auto simp: nth_list_update)
    moreover have "sum (R(p := Z)) {..<length fs} = Z + sum R ?I"
      using p by (subst sum.remove[where x=p]) (auto intro!: sum.cong)
    ultimately show "rt g (k f) t (Z + sum R ?I)"
      using assms 19 V by (auto elim: rt_inv(19))
  qed
qed (fastforce elim!: rt_inv intro: rt.intros simp: ac_simps)+

lemma rt_ctx:
  assumes "ctx k" "rt g (k e) t A"
  obtains u X Y where "A = X+Y" "rt g e u X"
    "\<And>f Z. rt g f u Z \<Longrightarrow> rt g (k f) t (Z+Y)"
proof -
  have "\<exists>u X Y. A = X+Y \<and> rt g e u X
      \<and> (\<forall>f Z. rt g f u Z \<longrightarrow> rt g (k f) t (Z+Y))"
    using assms
  proof (induction arbitrary: A t rule: ctx.induct)
    case 1
    then show ?case by auto
  next
    case (2 k j)
    then obtain u X Y where X: "A = X+Y" "rt g (j e) u X"
      "\<And>f Z. rt g f u Z \<Longrightarrow> rt g (k f) t (Z+Y)"
      by (fastforce elim: rt_ctx1)
    obtain v B C where "X = B+C" "rt g e v B"
      "\<And>f Z. rt g f v Z \<Longrightarrow> rt g (j f) u (Z+C)"
      using 2.IH[OF X(2)] by blast
    then show ?case using X by (metis comp_apply add.assoc)
  qed
  then show ?thesis using that by blast
qed

definition poised where
  "poised h e A \<longleftrightarrow>
     (\<exists>e' h' ts. ctx_step e h e' h' ts) \<or>
     (\<exists>k p c q f xs. ctx k \<and> e = k (Recv p (Val (ChanV (c,q) f))) \<and>
       popq (f p) (c,q) h = None \<and> Endpoint (c,q) (RecvT (f p) xs) \<in># A)"

lemma poised_head:
  "head_step e h e' h' ts \<Longrightarrow> poised h e A"
  unfolding poised_def by (metis ctx.intros(1) ctx_step.intros id_apply)

lemma poised_ctx1:
  assumes "ctx1 k" "A \<subseteq># B" "poised h e A"
  shows "poised h (k e) B"
  using assms by (fastforce simp: poised_def elim!: ctx_step.cases
      intro: ctx_step.intros ctx.intros dest: mset_subset_eqD)

lemma fresh_channel: "\<exists>c. \<forall>p. fmlookup h (c,p) = None"
proof -
  have "finite (fst ` fmdom' h)" by simp
  then obtain c where "c \<notin> fst ` fmdom' h"
    by (metis finite_UNIV infinite_UNIV_nat subsetI)
  then show ?thesis by (metis fmdom'I fst_conv imageI not_Some_eq)
qed

lemma all_values:
  "(\<exists>vs. es = map Val vs) \<longleftrightarrow> (\<forall>i<length es. \<exists>v. es!i = Val v)"
  by (induction es) (auto simp: nth_Cons split: nat.splits)

lemma rt_progress:
  assumes "rt g e t A" "g = closed_env"
  shows "(\<exists>v. e = Val v) \<or> poised h e A"
  using assms
proof (induction rule: rt_vt.inducts(1))
  case (rt_Recv g e p xs A)
  then show ?case
    by (fastforce elim!: rt_inv(1) vt_shape(9) simp: poised_def relabelT.code
        intro!: ctx.intros(1) intro: poised_ctx1 ctx1.intros ctx_step.intros head_step.intros
        split: option.splits prod.splits)
next
  case (rt_Spawn ss fs g R)
  show ?case
  proof (cases "\<exists>vs. fs = map Val vs")
    case True
    then show ?thesis using fresh_channel[of h]
      by (blast intro: poised_head head_step.intros)
  next
    case False
    then obtain i where i: "i < length fs" "\<forall>v. fs!i \<noteq> Val v"
      by (auto simp: all_values)
    have "poised h (fs!i) (R i)" using rt_Spawn i by blast
    then have "poised h (Spawn (fs[i := fs!i])) (sum R {..<length fs})"
      using i by (intro poised_ctx1 ctx1.intros) (simp_all add: member_le_sum)
    then show ?thesis using i by (simp add: list_update_id)
  qed
qed (fastforce elim!: rt_inv(1) vt_shape
       intro: poised_head poised_ctx1 ctx1.intros head_step.intros pure_step.intros
       split: bool.splits)+

section \<open>The endpoint ownership forest\<close>

definition internal_edges where
  "internal_edges S E = size (filter_mset (\<lambda>(u,v). u \<in> S \<and> v \<in> S) E)"

definition ownership_forest where
  "ownership_forest E \<longleftrightarrow>
    (\<forall>S. finite S \<longrightarrow> S \<noteq> {} \<longrightarrow> internal_edges S E < card S)"

definition fan where "fan u C = image_mset (Pair u) C"

lemma internal_simps [simp]:
  "internal_edges S {#} = 0"
  "internal_edges S (E+F) = internal_edges S E + internal_edges S F"
  "internal_edges S {#(u,v)#} = (if u \<in> S \<and> v \<in> S then 1 else 0)"
  "internal_edges S (fan u C) = (if u \<in> S then size (filter_mset (\<lambda>v. v \<in> S) C) else 0)"
  by (auto simp: internal_edges_def fan_def filter_image_mset)

lemma internal_sum [simp]:
  "internal_edges S (sum R I) = (\<Sum>i\<in>I. internal_edges S (R i))"
  by (induction I rule: infinite_finite_induct) simp_all

lemma internal_mono:
  assumes "S \<subseteq> T"
  shows "internal_edges S E \<le> internal_edges T E"
  using assms by (induction E) (auto simp: internal_edges_def)

lemma forest_empty [simp]: "ownership_forest {#}"
  by (simp add: ownership_forest_def)

lemma forest_remove: "ownership_forest (E+F) \<Longrightarrow> ownership_forest E"
  unfolding ownership_forest_def by (simp; metis le_add1 le_less_trans)

lemma forest_swing:
  assumes "ownership_forest (E + {#(u,v)#} + fan x C)"
    "{u,v} = {x,y}"
  shows "ownership_forest (E + {#(u,v)#} + fan y C)"
proof (unfold ownership_forest_def, intro allI impI)
  fix S
  assume S: "finite S" "S \<noteq> {}"
  note bound = assms(1)[unfolded ownership_forest_def, rule_format]
  show "internal_edges S (E + {#(u,v)#} + fan y C) < card S"
  proof (cases "y \<in> S \<and> x \<notin> S")
    case False
    then show ?thesis using bound[OF S] by (auto split: if_splits)
  next
    case True
    let ?T = "insert x S"
    have uv: "u \<in> ?T" "v \<in> ?T" "\<not> (u \<in> S \<and> v \<in> S)"
      using assms(2) True by auto
    have "internal_edges S (E + {#(u,v)#} + fan y C) + 1
          \<le> internal_edges ?T (E + {#(u,v)#} + fan x C)"
      using internal_mono[of S ?T E] internal_mono[of S ?T "fan y C"] True uv
      by simp
    also have "... < card ?T" using bound[of ?T] S by simp
    also have "... = card S + 1" using S True by simp
    finally show ?thesis by simp
  qed
qed

lemma forest_spawn:
  fixes K :: "object set" and C :: "object \<Rightarrow> object multiset"
  assumes old: "ownership_forest (E + fan x (sum C K))"
    and K: "finite K" "x \<in> K" "c \<in> K"
    and apart: "\<And>u v. (u,v) \<in># E \<Longrightarrow> u \<notin> K \<and> v \<notin> K"
    and fresh: "\<And>u v. u \<in> K \<Longrightarrow> v \<in># C u \<Longrightarrow> v \<notin> K"
  shows "ownership_forest
     (E + (\<Sum>u\<in>K. fan u (C u)) + (\<Sum>u\<in>K-{c}. {#(u,c)#}))"
proof (unfold ownership_forest_def, intro allI impI)
  fix S
  assume S: "finite S" "S \<noteq> {}"
  let ?D = "S - K"
  let ?T = "insert x ?D"
  let ?M = "\<Sum>u\<in>K. fan u (C u)"
  let ?N = "\<Sum>u\<in>K-{c}. {#(u,c)#}"
  note bound = old[unfolded ownership_forest_def, rule_format]
  have noS: "internal_edges S E = internal_edges ?D E"
    using apart by (auto simp: internal_edges_def intro!: arg_cong[where f=size] filter_mset_cong)
  have noT: "internal_edges ?T E = internal_edges ?D E"
    using apart K by (auto simp: internal_edges_def intro!: arg_cong[where f=size] filter_mset_cong)
  show "internal_edges S (E+?M+?N) < card S"
  proof (cases "S \<inter> K = {}")
    case True
    then have "internal_edges S ?M = 0" "internal_edges S ?N = 0"
      by (auto intro!: sum.neutral)
    then show ?thesis using bound[OF S] by simp
  next
    case False
    have C: "filter_mset (\<lambda>v. v \<in> S) (C u) =
      filter_mset (\<lambda>v. v \<in> ?T) (C u)" if "u \<in> K" for u
      using that fresh K by (intro filter_mset_cong) auto
    have dist: "fan x (sum C K) = (\<Sum>u\<in>K. fan x (C u))"
      using K(1) by (induction K rule: finite_induct) (simp_all add: fan_def)
    have M: "internal_edges S ?M \<le> internal_edges ?T (fan x (sum C K))"
      unfolding dist internal_sum using C by (intro sum_mono) simp
    have N: "internal_edges S ?N \<le> card (S \<inter> K) - 1"
    proof (cases "c \<in> S")
      case True
      have "internal_edges S ?N = card ((S \<inter> K) - {c})"
        using K(1) True by (simp add: sum.If_cases Int_commute Int_Diff)
      also have "... = card (S \<inter> K) - 1" using K True S by (simp add: card_Diff_singleton)
      finally show ?thesis by simp
    qed simp
    have Tc: "card ?T = card ?D + 1" using S K by simp
    have Sc: "card S = card ?D + card (S \<inter> K)"
      using S by (metis card_Diff_subset_Int finite_Int sup_inf_absorb sup_ge1 add.commute)
    have "internal_edges ?T (E + fan x (sum C K)) < card ?T"
      using S by (intro bound) simp_all
    moreover have "0 < card (S \<inter> K)" using S False by simp
    ultimately show ?thesis using noS noT M N Tc Sc by simp
  qed
qed

section \<open>Configuration typing\<close>

type_synonym message = "(nat \<times> gval) \<times> (lty \<times> resource multiset)"
type_synonym annotated_heap = "(nat,ep,message) bufs"

definition map_queues where "map_queues f = fmmap (fmmap (map f))"

definition message_type where "message_type m = (fst (fst m), fst (snd m))"

definition message_ok where
  "message_ok m \<longleftrightarrow> vt (snd (fst m)) (fst (snd m)) (snd (snd m))"

lift_definition channel_slice :: "nat \<Rightarrow> (ep,'a) fmap \<Rightarrow> (nat,'a) fmap"
  is "\<lambda>c f p. f (c,p)"
proof -
  fix c and f :: "ep \<Rightarrow> 'a option"
  assume "finite (dom f)"
  moreover have "dom (\<lambda>p. f (c,p)) \<subseteq> snd ` dom f" by force
  ultimately show "finite (dom (\<lambda>p. f (c,p)))" using finite_subset by blast
qed

lemma channel_lookup [simp]: "fmlookup (channel_slice c h) p = fmlookup h (c,p)"
  by transfer simp

lemma channel_slice_simps [simp]:
  "channel_slice c fmempty = fmempty"
  "channel_slice c (fmupd (d,q) v h) =
    (if c = d then fmupd q v (channel_slice c h) else channel_slice c h)"
  "channel_slice c (fmdrop (d,q) h) =
    (if c = d then fmdrop q (channel_slice c h) else channel_slice c h)"
  by (rule fmap_ext; simp; metis)+

lemma finmap_lookup [simp]:
  "fmlookup (finmap xs) i = (if i < length xs then Some (xs!i) else None)"
  unfolding finmap_def fmlookup_of_list by (simp add: map_of_zip_nth)

lemma init_chans_lookup [simp]:
  "fmlookup (init_chans n) i = (if i < n then Some (finmap (replicate n [])) else None)"
  by (simp add: init_chans_def)

lemma fold_fmupd_lookup:
  "fmlookup (fold (\<lambda>p. fmupd (c,p) v) ps h) (d,q) =
    (if c = d \<and> q \<in> set ps then Some v else fmlookup h (d,q))"
  by (induction ps arbitrary: h) auto

lemma install_lookup [simp]:
  "fmlookup (install c n h) (d,q) =
    (if c = d \<and> q < n then Some (finmap (replicate n [])) else fmlookup h (d,q))"
  by (simp add: install_def fold_fmupd_lookup)

lemma install_slice:
  "(\<forall>p. fmlookup h (c,p) = None) \<Longrightarrow>
     channel_slice d (install c n h) = (if d = c then init_chans n else channel_slice d h)"
  by (rule fmap_ext) auto

lemma map_queues_simps [simp]:
  "map_queues f fmempty = fmempty"
  "map_queues f (fmupd k m h) = fmupd k (fmmap (map f) m) (map_queues f h)"
  "map_queues f (fmdrop k h) = fmdrop k (map_queues f h)"
  "map_queues f (install c n h) = install c n (map_queues f h)"
  unfolding map_queues_def
  by (rule fmap_ext; simp; rename_tac k; try (case_tac k);
       auto intro!: fmap_ext)+

lemma push_map_queues:
  "map_queues f (push p k v h) = push p k (f v) (map_queues f h)"
  by (auto simp: push_def map_queues_def split: option.splits intro!: fmap_ext)

lemma pop_map_queues:
  "popq p k h = Some (v,h') \<Longrightarrow>
   popq p k (map_queues f h) = Some (f v,map_queues f h')"
  by (auto simp: popq_def map_queues_def split: option.splits list.splits intro!: fmap_ext)

lemma pop_map_queues_inv:
  "popq p k (map_queues f h) = Some (v,j) \<Longrightarrow>
   \<exists>w h'. popq p k h = Some (w,h') \<and> f w = v \<and> map_queues f h' = j"
  by (auto simp: popq_def map_queues_def split: option.splits list.splits intro!: fmap_ext)

lemma slice_push:
  "channel_slice d (push p (c,q) v h) =
   (if d = c then push p q v (channel_slice d h) else channel_slice d h)"
  by (simp add: push_def split: option.splits)

lemma slice_pop:
  "popq p (c,q) h = Some (v,h') \<Longrightarrow>
    popq p q (channel_slice c h) = Some (v, channel_slice c h') \<and>
    (\<forall>d. d \<noteq> c \<longrightarrow> channel_slice d h' = channel_slice d h)"
  by (auto simp: popq_def split: option.splits list.splits)

lemma slice_pop_empty:
  "popq p q (channel_slice c h) = None \<longleftrightarrow> popq p (c,q) h = None"
  by (auto simp: popq_def split: option.splits list.splits)

definition fmap_sum where "fmap_sum F h = (\<Sum>k\<in>fmdom' h. F k (the (fmlookup h k)))"

lemma fmap_sum_empty [simp]: "fmap_sum F fmempty = 0"
  by (simp add: fmap_sum_def)

lemma fmap_sum_split:
  "fmap_sum F h = (case fmlookup h k of None \<Rightarrow> 0 | Some v \<Rightarrow> F k v)
                  + fmap_sum F (fmdrop k h)"
  unfolding fmap_sum_def
  by (cases "fmlookup h k") (auto simp: fmlookup_dom'_iff sum.remove intro!: sum.cong)

lemma fmap_sum_update:
  "fmap_sum F (fmupd k v h) = F k v + fmap_sum F (fmdrop k h)"
  by (subst fmap_sum_split[where k=k]) simp

definition tag where "tag x A = image_mset (Pair x) A"

fun target where
  "target (Endpoint k s) = Chan (fst k)"
| "target (Bound x) = Thread 0"

definition graph where
  "graph M = image_mset (\<lambda>(x,r). (x,target r)) M"

definition thread_inventory where
  "thread_inventory rs = (\<Sum>i<length rs. tag (Thread i) (rs!i))"

definition queue_inventory where
  "queue_inventory c vs = tag (Chan c) (sum_list (map (snd \<circ> snd) vs))"

definition buffer_inventory where
  "buffer_inventory H = fmap_sum (\<lambda>k. fmap_sum (\<lambda>_. queue_inventory (fst k))) H"

definition inventory where
  "inventory rs H = thread_inventory rs + buffer_inventory H"

definition session_inventory where
  "session_inventory S = fmap_sum (\<lambda>k s. {#Endpoint k s#}) S"

definition sessions_ok where
  "sessions_ok H S \<longleftrightarrow>
    (\<forall>c. sbufs_typed (channel_slice c (map_queues message_type H)) (channel_slice c S))"

definition buffers_ok where
  "buffers_ok H \<longleftrightarrow>
    (\<forall>k m p vs. fmlookup H k = Some m \<longrightarrow>
      fmlookup m p = Some vs \<longrightarrow> (\<forall>v\<in>set vs. message_ok v))"

definition state_ok where
  "state_ok es rs H S \<longleftrightarrow>
    length es = length rs \<and>
    (\<forall>i<length es. rt closed_env (es!i) UnitT (rs!i)) \<and>
    buffers_ok H \<and> sessions_ok H S \<and>
    image_mset snd (inventory rs H) = session_inventory S \<and>
    ownership_forest (graph (inventory rs H))"

lemma session_inventory_member [simp]:
  "Endpoint k s \<in># session_inventory S \<longleftrightarrow> fmlookup S k = Some s"
  "Bound x \<notin># session_inventory S"
  by (auto simp: session_inventory_def fmap_sum_def set_mset_sum fmlookup_dom'_iff)

lemma sessions_domains:
  "sessions_ok H S \<Longrightarrow> (fmlookup H k = None) = (fmlookup S k = None)"
  by (cases k) (auto simp: sessions_ok_def map_queues_def fmlookup_dom_iff
       dest!: sbufs_typed.cases)

lemma heap_lookup_Some:
  "fmlookup H k = Some m \<Longrightarrow> fmlookup (map_queues f H) k = Some (fmmap (map f) m)"
  by (simp add: map_queues_def)

lemma session_member:
  "fmlookup S k = Some s \<Longrightarrow> image_mset snd M = session_inventory S \<Longrightarrow>
    \<exists>x. (x,Endpoint k s) \<in># M"
  by (metis image_iff session_inventory_member(1) set_image_mset surj_pair)

lemma session_lookup:
  "(x,Endpoint k s) \<in># M \<Longrightarrow> image_mset snd M = session_inventory S \<Longrightarrow>
    fmlookup S k = Some s"
  by (metis imageI session_inventory_member(1) set_image_mset snd_conv)

lemma tag_simps [simp]:
  "tag x {#} = {#}"
  "tag x (A+B) = tag x A + tag x B"
  "tag x {#r#} = {#(x,r)#}"
  "image_mset snd (tag x A) = A"
  "graph (A+B) = graph A + graph B"
  "graph {#(x,r)#} = {#(x,target r)#}"
  "graph (tag x A) = fan x (image_mset target A)"
  by (simp_all add: tag_def graph_def fan_def image_mset.compositionality)

lemma queue_inventory_simps [simp]:
  "queue_inventory c [] = {#}"
  "queue_inventory c (v#vs) = tag (Chan c) (snd (snd v)) + queue_inventory c vs"
  "queue_inventory c (vs@ws) = queue_inventory c vs + queue_inventory c ws"
  by (simp_all add: queue_inventory_def)

lemma thread_inventory_split:
  assumes "i < length rs"
  defines "rest \<equiv> (\<Sum>j\<in>{..<length rs}-{i}. tag (Thread j) (rs!j))"
  shows "thread_inventory rs = tag (Thread i) (rs!i) + rest"
    "thread_inventory (rs[i := A]) = tag (Thread i) A + rest"
  unfolding rest_def thread_inventory_def using assms(1)
  by (subst sum.remove[where x=i]; auto simp: nth_list_update intro!: sum.cong)+

lemma thread_inventory_append:
  "thread_inventory (rs@ts) =
    thread_inventory rs + (\<Sum>i<length ts. tag (Thread (length rs+i)) (ts!i))"
proof -
  have "{..<length rs+length ts} = {..<length rs} \<union> ((+) (length rs)) ` {..<length ts}"
    by (auto simp: image_iff) (metis add.commute le_add_diff_inverse less_diff_conv)
  then show ?thesis
    by (simp add: thread_inventory_def sum.union_disjoint sum.reindex inj_on_def
        nth_append intro!: sum.cong)
qed

lemma buffer_inventory_update:
  assumes "fmlookup H (c,q) = Some m" "fmlookup m p = Some vs"
  defines "B \<equiv> fmap_sum (\<lambda>k. fmap_sum (\<lambda>_. queue_inventory (fst k))) (fmdrop (c,q) H) +
               fmap_sum (\<lambda>_. queue_inventory c) (fmdrop p m)"
  shows "buffer_inventory H = B + queue_inventory c vs"
    "buffer_inventory (fmupd (c,q) (fmupd p ws m) H) = B + queue_inventory c ws"
  unfolding buffer_inventory_def B_def
  by (subst fmap_sum_split[where k="(c,q)"]; simp add: assms fmap_sum_update
      fmap_sum_split[OF refl, where k=p] ac_simps)+

theorem deadlock_freedom_and_full_reachability:
  "typed fmempty e UnitT \<Longrightarrow> steps [e] fmempty es h \<Longrightarrow> deadlock_free es h \<and> fully_reachable es h"
  sorry

end
