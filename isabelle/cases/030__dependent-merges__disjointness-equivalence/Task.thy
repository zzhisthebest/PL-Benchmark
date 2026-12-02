theory Task
  imports Main
begin

datatype dtyp = TInt | TopT | Inter dtyp dtyp | Rcd nat dtyp | Arr dtyp dtyp
inductive sub where
  sint: "sub TInt TInt"
| stop: "sub a TopT"
| sand: "sub a b \<Longrightarrow> sub a c \<Longrightarrow> sub a (Inter b c)"
| sandl: "sub a c \<Longrightarrow> sub (Inter a b) c"
| sandr: "sub b c \<Longrightarrow> sub (Inter a b) c"
| srcd: "sub a b \<Longrightarrow> sub (Rcd x a) (Rcd x b)"
| sarr: "sub c a \<Longrightarrow> sub b d \<Longrightarrow> sub (Arr a b) (Arr c d)"
inductive gord where
  GO_int: "gord TInt"
| GO_arrow: "gord b \<Longrightarrow> gord (Arr a b)"
| GO_rcd: "gord b \<Longrightarrow> gord (Rcd x b)"
definition cost_spec where "cost_spec a b \<longleftrightarrow> (\<exists>c. gord c \<and> sub a c \<and> sub b c)"
definition disjoint where "disjoint a b \<longleftrightarrow> \<not> cost_spec a b"

inductive algo_cost where
  cint: "algo_cost TInt TInt"
| candl: "algo_cost a c \<Longrightarrow> algo_cost (Inter a b) c"
| candr: "algo_cost b c \<Longrightarrow> algo_cost (Inter a b) c"
| crandl: "algo_cost a b \<Longrightarrow> algo_cost a (Inter b c)"
| crandr: "algo_cost a c \<Longrightarrow> algo_cost a (Inter b c)"
| carr: "algo_cost b d \<Longrightarrow> algo_cost (Arr a b) (Arr c d)"
| crcd: "algo_cost a b \<Longrightarrow> algo_cost (Rcd l a) (Rcd l b)"
definition algo_dis where "algo_dis a b \<longleftrightarrow> \<not> algo_cost a b"

theorem algo_dis_eqv: "disjoint a b \<longleftrightarrow> algo_dis a b"
  sorry

end
