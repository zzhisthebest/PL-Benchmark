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
inductive exposure where
  exp_stop: "\<not> is_sel t \<Longrightarrow> exposure g t t"
| exp_top: "exposure g t TopT"
| exp_bot: "exposure g t BotT \<Longrightarrow> exposure (pre @ ((x,t)#g)) (Sel (Free x)) BotT"
| exp_bnd: "exposure g t (Bnd l u) \<Longrightarrow> exposure g u u' \<Longrightarrow> exposure (pre @ ((x,t)#g)) (Sel (Free x)) u'"
inductive upcast_e where
  uce_top: "upcast_e g x TopT"
| uce_bot: "exposure g t BotT \<Longrightarrow> upcast_e (pre @ ((x,t)#g)) (Free x) BotT"
| uce_bnd: "exposure g t (Bnd l u) \<Longrightarrow> upcast_e (pre @ ((x,t)#g)) (Free x) u"
inductive downcast_e where
  dce_bot: "downcast_e g x BotT"
| dce_top: "exposure g t BotT \<Longrightarrow> downcast_e (pre @ ((x,t)#g)) (Free x) TopT"
| dce_bnd: "exposure g t (Bnd l u) \<Longrightarrow> downcast_e (pre @ ((x,t)#g)) (Free x) l"

inductive stp_subty :: "nat set \<Rightarrow> env \<Rightarrow> dtyp \<Rightarrow> dtyp \<Rightarrow> bool" where
  ss_top: "stp_subty L g t TopT"
| ss_bot: "stp_subty L g BotT t"
| ss_refl: "stp_subty L g (Sel x) (Sel x)"
| ss_bnd: "stp_subty L g s2 s1 \<Longrightarrow> stp_subty L g u1 u2 \<Longrightarrow> stp_subty L g (Bnd s1 u1) (Bnd s2 u2)"
| ss_all: "x \<notin> fv_e g \<union> fv t \<union> fv u1 \<union> fv u2 \<union> L \<Longrightarrow>
    stp_subty (L \<union> {x} \<union> fv t) ((x,t)#g) (open_t 0 x u1) (open_t 0 x u2) \<Longrightarrow> stp_subty L g (AllT t u1) (AllT t u2)"
| ss_left: "upcast_e g x t \<Longrightarrow> stp_subty L g t u \<Longrightarrow> stp_subty L g (Sel x) u"
| ss_right: "downcast_e g x t \<Longrightarrow> stp_subty L g u t \<Longrightarrow> stp_subty L g u (Sel x)"

inductive subtykn :: "nat set \<Rightarrow> env \<Rightarrow> dtyp \<Rightarrow> dtyp \<Rightarrow> bool" where
  snf_top: "subtykn L g t TopT"
| snf_bot: "subtykn L g BotT t"
| snf_refl: "subtykn L g (Sel x) (Sel x)"
| snf_bnd: "subtykn L g s2 s1 \<Longrightarrow> subtykn L g u1 u2 \<Longrightarrow> subtykn L g (Bnd s1 u1) (Bnd s2 u2)"
| snf_all: "x \<notin> fv_e g \<union> fv t \<union> fv u1 \<union> fv u2 \<union> L \<Longrightarrow>
    subtykn (L \<union> {x} \<union> fv t) ((x,t)#g) (open_t 0 x u1) (open_t 0 x u2) \<Longrightarrow> subtykn L g (AllT t u1) (AllT t u2)"
| snf_sel1: "(x,t) \<in> set g \<Longrightarrow> subtykn L g t (Bnd s TopT) \<Longrightarrow> subtykn L g s (Sel (Free x))"
| snf_sel2: "(x,t) \<in> set g \<Longrightarrow> subtykn L g t (Bnd BotT u) \<Longrightarrow> subtykn L g (Sel (Free x)) u"

theorem subtykn_equiv_stp_subty: "finite L \<Longrightarrow> wf_env g \<Longrightarrow> fv s \<subseteq> dom_e g \<Longrightarrow> lc_at 0 s \<Longrightarrow> fv u \<subseteq> dom_e g \<Longrightarrow> lc_at 0 u \<Longrightarrow>
    subtykn L g s u \<longleftrightarrow> stp_subty L g s u"
  sorry

end
