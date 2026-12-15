theory Task
  imports CBPV_Reduction
begin

datatype vty = VZero | VOne | VU cty | VSum vty vty | VProd vty vty
and cty = COne | CF vty | CPi cty cty | CArr vty cty

inductive type_v :: "vty list \<Rightarrow> valtm \<Rightarrow> vty \<Rightarrow> bool"
  and type_c :: "vty list \<Rightarrow> ctm \<Rightarrow> cty \<Rightarrow> bool" where
  VVar: "x < length g \<Longrightarrow> type_v g (VVar x) (g ! x)"
| VUnit: "type_v g (VUnit) VOne"
| VPair: "type_v g x a \<Longrightarrow> type_v g y b \<Longrightarrow> type_v g (VPair x y) (VProd a b)"
| VInj: "type_v g y (if x then a else b) \<Longrightarrow> type_v g (VInj x y) (VSum a b)"
| VThunk: "type_c g x b \<Longrightarrow> type_v g (VThunk x) (VU b)"
| CUnit: "type_c g (CUnit) COne"
| CLam: "type_c (a # g) x b \<Longrightarrow> type_c g (CLam x) (CArr a b)"
| CApp: "type_c g x (CArr a b) \<Longrightarrow> type_v g y a \<Longrightarrow> type_c g (CApp x y) b"
| CTuple: "type_c g x a \<Longrightarrow> type_c g y b \<Longrightarrow> type_c g (CTuple x y) (CPi a b)"
| CRet: "type_v g x a \<Longrightarrow> type_c g (CRet x) (CF a)"
| CLet: "type_c g x (CF a) \<Longrightarrow> type_c (a # g) y b \<Longrightarrow> type_c g (CLet x y) b"
| CProj: "type_c g y (CPi a b) \<Longrightarrow> type_c g (CProj x y) (if x then a else b)"
| CCaseZ: "type_v g x VZero \<Longrightarrow> type_c g (CCaseZ x) b"
| CCaseS: "type_v g x (VSum a b) \<Longrightarrow> type_c (a # g) y d \<Longrightarrow> type_c (b # g) z d \<Longrightarrow> type_c g (CCaseS x y z) d"
| CCaseP: "type_v g x (VProd a b) \<Longrightarrow> type_c (b # a # g) y d \<Longrightarrow> type_c g (CCaseP x y) d"
| CForce: "type_v g x (VU b) \<Longrightarrow> type_c g (CForce x) b"

inductive SN :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> bool" for r where
  intro: "(\<And>y. r x y \<Longrightarrow> SN r y) \<Longrightarrow> SN r x"

theorem strong_normalisation_cbpv:
  "type_c g p b \<Longrightarrow> SN (sstep (length g)) p"
  sorry

end
