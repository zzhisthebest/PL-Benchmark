theory Task
  imports Main
begin

datatype avar = Bound nat | Free nat
datatype dtyp = TopT | BotT | Sel avar | AllT dtyp dtyp | Bnd dtyp dtyp
type_synonym env = "(nat \<times> dtyp) list"

fun lc_var where "lc_var n (Bound i) = (i<n)" | "lc_var n (Free x) = True"
fun lc_at :: "nat \<Rightarrow> dtyp \<Rightarrow> bool" where
  "lc_at n TopT = True" | "lc_at n BotT = True" | "lc_at n (Sel v) = lc_var n v"
| "lc_at n (AllT t u) = (lc_at n t \<and> lc_at (Suc n) u)"
| "lc_at n (Bnd s u) = (lc_at n s \<and> lc_at n u)"
fun open_v where "open_v k u (Bound i) = (if k=i then Free u else Bound i)" | "open_v k u (Free x) = Free x"
fun open_t :: "nat \<Rightarrow> nat \<Rightarrow> dtyp \<Rightarrow> dtyp" where
  "open_t k u TopT = TopT" | "open_t k u BotT = BotT" | "open_t k u (Sel x) = Sel (open_v k u x)"
| "open_t k u (AllT t v) = AllT (open_t k u t) (open_t (Suc k) u v)"
| "open_t k u (Bnd t v) = Bnd (open_t k u t) (open_t k u v)"
fun fv where "fv TopT = {}" | "fv BotT = {}" | "fv (Sel (Bound i)) = {}" | "fv (Sel (Free x)) = {x}"
| "fv (AllT t u) = fv t \<union> fv u" | "fv (Bnd t u) = fv t \<union> fv u"
definition dom_e :: "env \<Rightarrow> nat set" where "dom_e g = set (map fst g)"
definition fv_e :: "env \<Rightarrow> nat set" where "fv_e g = dom_e g \<union> (\<Union>t\<in>set (map snd g). fv t)"
inductive wf_env where
  nil: "wf_env []"
| cons: "x \<notin> fv t \<union> fv_e g \<Longrightarrow> fv t \<subseteq> dom_e g \<Longrightarrow> wf_env g \<Longrightarrow> lc_at 0 t \<Longrightarrow> wf_env ((x,t)#g)"
fun is_sel where "is_sel (Sel x) = True" | "is_sel _ = False"

inductive revealing :: "env \<Rightarrow> dtyp \<Rightarrow> env \<Rightarrow> dtyp \<Rightarrow> bool" where
  rv_stop: "\<not> is_sel t \<Longrightarrow> revealing g t g t"
| rv_top: "revealing g t [] TopT"
| rv_bot: "revealing g t h BotT \<Longrightarrow> revealing (pre @ ((x,t)#g)) (Sel (Free x)) [] BotT"
| rv_bnd: "revealing g t h (Bnd l u) \<Longrightarrow> revealing h u h' u' \<Longrightarrow> revealing (pre @ ((x,t)#g)) (Sel (Free x)) h' u'"
inductive upcast :: "env \<Rightarrow> avar \<Rightarrow> env \<Rightarrow> dtyp \<Rightarrow> bool" where
  uc_top: "upcast g x [] TopT"
| uc_bot: "revealing g t h BotT \<Longrightarrow> upcast (pre @ ((x,t)#g)) (Free x) [] BotT"
| uc_bnd: "revealing g t h (Bnd l u) \<Longrightarrow> upcast (pre @ ((x,t)#g)) (Free x) h u"
inductive downcast :: "env \<Rightarrow> avar \<Rightarrow> env \<Rightarrow> dtyp \<Rightarrow> bool" where
  dc_bot: "downcast g x [] BotT"
| dc_top: "revealing g t h BotT \<Longrightarrow> downcast (pre @ ((x,t)#g)) (Free x) [] TopT"
| dc_bnd: "revealing g t h (Bnd l u) \<Longrightarrow> downcast (pre @ ((x,t)#g)) (Free x) h l"

inductive stareat :: "nat set \<Rightarrow> env \<Rightarrow> dtyp \<Rightarrow> dtyp \<Rightarrow> env \<Rightarrow> bool" where
  sa_bot: "stareat L g BotT t h"
| sa_top: "stareat L g t TopT h"
| sa_refl: "stareat L g (Sel v) (Sel v) h"
| sa_bnd: "stareat L h s2 s1 g \<Longrightarrow> stareat L g u1 u2 h \<Longrightarrow> stareat L g (Bnd s1 u1) (Bnd s2 u2) h"
| sa_all: "x \<notin> fv_e g \<union> fv t1 \<union> fv t2 \<union> fv u1 \<union> fv u2 \<union> fv_e h \<union> L \<Longrightarrow>
   stareat L h t2 t1 g \<Longrightarrow> stareat (L \<union> {x} \<union> fv t2) ((x,t1)#g) (open_t 0 x u1) (open_t 0 x u2) ((x,t2)#h) \<Longrightarrow>
   stareat L g (AllT t1 u1) (AllT t2 u2) h"
| sa_left: "upcast g x g' t \<Longrightarrow> stareat L g' t u h \<Longrightarrow> stareat L g (Sel x) u h"
| sa_right: "downcast h x h' u \<Longrightarrow> stareat L g t u h' \<Longrightarrow> stareat L g t (Sel x) h"

inductive subtysk :: "nat set \<Rightarrow> env \<Rightarrow> dtyp \<Rightarrow> dtyp \<Rightarrow> env \<Rightarrow> bool" where
  ssk_bot: "subtysk L g BotT t h"
| ssk_top: "subtysk L g t TopT h"
| ssk_refl: "subtysk L g (Sel v) (Sel v) h"
| ssk_bnd: "subtysk L h s2 s1 g \<Longrightarrow> subtysk L g u1 u2 h \<Longrightarrow> subtysk L g (Bnd s1 u1) (Bnd s2 u2) h"
| ssk_all: "x \<notin> fv_e g \<union> fv t1 \<union> fv t2 \<union> fv u1 \<union> fv u2 \<union> fv_e h \<union> L \<Longrightarrow>
   subtysk L h t2 t1 g \<Longrightarrow> subtysk (L \<union> {x} \<union> fv t2) ((x,t1)#g) (open_t 0 x u1) (open_t 0 x u2) ((x,t2)#h) \<Longrightarrow>
   subtysk L g (AllT t1 u1) (AllT t2 u2) h"
| ssk_sel1: "(x,t) \<in> set h \<Longrightarrow> subtysk L h t (Bnd s TopT) g \<Longrightarrow> subtysk L g s (Sel (Free x)) h"
| ssk_sel2: "(x,t) \<in> set g \<Longrightarrow> subtysk L g t (Bnd BotT u) h \<Longrightarrow> subtysk L g (Sel (Free x)) u h"

theorem subtysk_equiv_stareat:
  "finite L \<Longrightarrow> wf_env g \<Longrightarrow> wf_env h \<Longrightarrow> fv s \<subseteq> dom_e g \<Longrightarrow> lc_at 0 s \<Longrightarrow> fv u \<subseteq> dom_e h \<Longrightarrow> lc_at 0 u \<Longrightarrow>
   subtysk (L \<union> fv_e g \<union> fv_e h \<union> fv s \<union> fv u) g s u h \<longleftrightarrow>
   stareat (L \<union> fv_e g \<union> fv_e h \<union> fv s \<union> fv u) g s u h"
  sorry

end
