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

inductive ordu :: "dtyp \<Rightarrow> bool" where
  OU_top: "ordu TopT"
| OU_bot: "ordu BotT"
| OU_int: "ordu TInt"
| OU_arrow: "ordu (Arr A B)"
| OU_and: "ordu A \<Longrightarrow> ordu B \<Longrightarrow> ordu (Inter A B)"
| OU_null: "ordu TUnit"
| OU_prim: "ordu (Prim i)"

inductive ordi :: "dtyp \<Rightarrow> bool" where
  OI_top: "ordi TopT"
| OI_bot: "ordi BotT"
| OI_int: "ordi TInt"
| OI_arrow: "ordu A \<Longrightarrow> ordi B \<Longrightarrow> ordi (Arr A B)"
| OI_or: "ordi A \<Longrightarrow> ordi B \<Longrightarrow> ordi (UnionT A B)"
| OI_null: "ordi TUnit"
| OI_prim: "ordi (Prim i)"

inductive splu :: "dtyp \<Rightarrow> dtyp \<Rightarrow> dtyp \<Rightarrow> bool" where
  SpU_or: "splu (UnionT A B) A B"
| SpU_andl: "splu A A1 A2 \<Longrightarrow> splu (Inter A B) (Inter A1 B) (Inter A2 B)"
| SpU_andr: "ordu A \<Longrightarrow> splu B B1 B2 \<Longrightarrow> splu (Inter A B) (Inter A B1) (Inter A B2)"

inductive spli :: "dtyp \<Rightarrow> dtyp \<Rightarrow> dtyp \<Rightarrow> bool" where
  SpI_and: "spli (Inter A B) A B"
| SpI_arrow: "spli B C D \<Longrightarrow> spli (Arr A B) (Arr A C) (Arr A D)"
| SpI_arrowUnion: "ordi D \<Longrightarrow> splu A B C \<Longrightarrow> spli (Arr A D) (Arr B D) (Arr C D)"
| SpI_orl: "spli A A1 A2 \<Longrightarrow> spli (UnionT A B) (UnionT A1 B) (UnionT A2 B)"
| SpI_orr: "ordi A \<Longrightarrow> spli B B1 B2 \<Longrightarrow> spli (UnionT A B) (UnionT A B1) (UnionT A B2)"

inductive algo_sub :: "envp \<Rightarrow> dtyp \<Rightarrow> dtyp \<Rightarrow> bool" where
  AS_refl: "okenvp PG \<Longrightarrow> wft PG A \<Longrightarrow> algo_sub PG A A"
| AS_prim_neq: "okenvp ((i, A) # PG) \<Longrightarrow> i \<noteq> n1 \<Longrightarrow> algo_sub PG (Prim n1) (Prim n2) \<Longrightarrow> algo_sub (((i, A))#PG) (Prim n1) (Prim n2)"
| AS_prim_eq: "okenvp (((n1,Prim j))#PG) \<Longrightarrow> algo_sub PG (Prim j) (Prim n2) \<Longrightarrow> algo_sub (((n1,Prim j))#PG) (Prim n1) (Prim n2)"
| AS_top: "okenvp PG \<Longrightarrow> wft PG A \<Longrightarrow> algo_sub PG A TopT"
| AS_bot: "okenvp PG \<Longrightarrow> wft PG A \<Longrightarrow> algo_sub PG BotT A"
| AS_arrow: "algo_sub PG B1 A1 \<Longrightarrow> algo_sub PG A2 B2 \<Longrightarrow> algo_sub PG (Arr A1 A2) (Arr B1 B2)"
| AS_and: "spli B B1 B2 \<Longrightarrow> algo_sub PG A B1 \<Longrightarrow> algo_sub PG A B2 \<Longrightarrow> algo_sub PG A B"
| AS_andl: "wft PG A2 \<Longrightarrow> spli A A1 A2 \<Longrightarrow> algo_sub PG A1 B \<Longrightarrow> algo_sub PG A B"
| AS_andr: "wft PG A1 \<Longrightarrow> spli A A1 A2 \<Longrightarrow> algo_sub PG A2 B \<Longrightarrow> algo_sub PG A B"
| AS_or: "splu A A1 A2 \<Longrightarrow> algo_sub PG A1 B \<Longrightarrow> algo_sub PG A2 B \<Longrightarrow> algo_sub PG A B"
| AS_orl: "wft PG B2 \<Longrightarrow> splu B B1 B2 \<Longrightarrow> algo_sub PG A B1 \<Longrightarrow> algo_sub PG A B"
| AS_orr: "wft PG B1 \<Longrightarrow> splu B B1 B2 \<Longrightarrow> algo_sub PG A B2 \<Longrightarrow> algo_sub PG A B"

theorem dsub2asub: "declarative_subtyping g a b \<longleftrightarrow> algo_sub g a b"
  sorry

theorem decidability: "algo_sub g a b \<or> \<not> algo_sub g a b"
  sorry

end
