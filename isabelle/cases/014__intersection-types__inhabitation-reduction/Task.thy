theory Task
  imports Main
begin

datatype tm = Var nat | App tm tm | Lam tm
datatype sty = Atom nat | Arr sty "sty list" sty
type_synonym ty = "sty \<times> sty list"

inductive type_assignment :: "ty list \<Rightarrow> tm \<Rightarrow> sty \<Rightarrow> bool" where
  var: "x < length g \<Longrightarrow> g ! x = (s,ss) \<Longrightarrow> t \<in> set (s # ss) \<Longrightarrow> type_assignment g (Var x) t"
| app: "type_assignment g m (Arr s ss t) \<Longrightarrow> type_assignment g n s \<Longrightarrow>
    (\<And>a. a \<in> set ss \<Longrightarrow> type_assignment g n a) \<Longrightarrow> type_assignment g (App m n) t"
| lam: "type_assignment ((s,ss) # g) m t \<Longrightarrow> type_assignment g (Lam m) (Arr s ss t)"

definition CD_INH :: "(ty list \<times> sty) \<Rightarrow> bool" where
  "CD_INH p \<longleftrightarrow> (\<exists>m. type_assignment (fst p) m (snd p))"

type_synonym ssts = "((nat \<times> nat) \<times> (nat \<times> nat)) list"

inductive step :: "ssts \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> bool" where
  rewrite: "((a,b),(c,d)) \<in> set r \<Longrightarrow> step r (u @ a # b # v) (u @ c # d # v)"

definition SSTS01 :: "ssts \<Rightarrow> bool" where
  "SSTS01 r \<longleftrightarrow> (\<exists>n. rtranclp (step r) (replicate (Suc n) 0) (replicate (Suc n) 1))"

definition reduces :: "('a \<Rightarrow> bool) \<Rightarrow> ('b \<Rightarrow> bool) \<Rightarrow> bool" where
  "reduces P Q \<longleftrightarrow> (\<exists>f. \<forall>x. P x \<longleftrightarrow> Q (f x))"

(* Implementation slots: replace the dummy bodies, keeping the signatures. *)
definition map_instance :: "ssts \<Rightarrow> ty list \<times> sty" where
  "map_instance xs = ([], Atom 0)"

theorem reduction:
  "SSTS01 x \<longleftrightarrow> CD_INH (map_instance x)"
  sorry

export_code map_instance checking SML

end
