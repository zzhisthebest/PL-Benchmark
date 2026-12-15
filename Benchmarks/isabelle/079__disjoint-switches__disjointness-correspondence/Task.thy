theory Task
  imports Main
begin

datatype dtyp = TopT | TInt | BotT | Arr dtyp dtyp | UnionT dtyp dtyp | TUnit
inductive subtyping where
  s_top: "subtyping a TopT"
| s_int: "subtyping TInt TInt"
| s_unit: "subtyping TUnit TUnit"
| s_arrow: "subtyping b1 a1 \<Longrightarrow> subtyping a2 b2 \<Longrightarrow> subtyping (Arr a1 a2) (Arr b1 b2)"
| s_ora: "subtyping a1 a \<Longrightarrow> subtyping a2 a \<Longrightarrow> subtyping (UnionT a1 a2) a"
| s_orb: "subtyping a a1 \<Longrightarrow> subtyping a (UnionT a1 a2)"
| s_orc: "subtyping a a2 \<Longrightarrow> subtyping a (UnionT a1 a2)"
| s_bot: "subtyping BotT a"
inductive bottomlike where
  bl_bot: "bottomlike BotT"
| bl_or: "bottomlike a \<Longrightarrow> bottomlike b \<Longrightarrow> bottomlike (UnionT a b)"
definition DisjSpec where "DisjSpec a b \<longleftrightarrow> (\<forall>c. subtyping c a \<and> subtyping c b \<longrightarrow> bottomlike c)"
inductive disjointness where
  ad_btmr: "disjointness a BotT"
| ad_btml: "disjointness BotT a"
| ad_intl: "disjointness TInt (Arr a b)"
| ad_intr: "disjointness (Arr a b) TInt"
| ad_unit_intl: "disjointness TUnit TInt"
| ad_unit_intr: "disjointness TInt TUnit"
| ad_unit_arrowl: "disjointness TUnit (Arr a b)"
| ad_unit_arrowr: "disjointness (Arr a b) TUnit"
| ad_orl: "disjointness a c \<Longrightarrow> disjointness b c \<Longrightarrow> disjointness (UnionT a b) c"
| ad_orr: "disjointness a c \<Longrightarrow> disjointness b c \<Longrightarrow> disjointness c (UnionT a b)"

theorem Disj_soundness: "disjointness a b \<Longrightarrow> DisjSpec a b"
  sorry

theorem Disj_completeness: "DisjSpec a b \<Longrightarrow> disjointness a b"
  sorry

end
