theory CBPV_Observation
  imports CBPV_Reduction
begin

datatype vty = VZero | VOne | VU cty | VSum vty vty | VProd vty vty
and cty = COne | CF vty | CPi cty cty | CArr vty cty

datatype ground = GOne | GSum ground ground | GProd ground ground
primrec as_vty where
  "as_vty GOne = VOne"
| "as_vty (GSum a b) = VSum (as_vty a) (as_vty b)"
| "as_vty (GProd a b) = VProd (as_vty a) (as_vty b)"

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

datatype vctx = HoleV | KVPair0 vctx valtm | KVPair1 valtm vctx | KVInj1 bool vctx | KVThunk0 cctx
and cctx = HoleC | KCLam0 cctx | KCApp0 cctx valtm | KCApp1 ctm vctx | KCTuple0 cctx ctm | KCTuple1 ctm cctx | KCRet0 vctx | KCLet0 cctx ctm | KCLet1 ctm cctx | KCProj1 bool cctx | KCCaseZ0 vctx | KCCaseS0 vctx ctm ctm | KCCaseS1 valtm cctx ctm | KCCaseS2 valtm ctm cctx | KCCaseP0 vctx ctm | KCCaseP1 valtm cctx | KCForce0 vctx

primrec fill_v :: "vctx \<Rightarrow> valtm \<Rightarrow> ctm \<Rightarrow> valtm"
  and fill_c :: "cctx \<Rightarrow> valtm \<Rightarrow> ctm \<Rightarrow> ctm" where
  "fill_v HoleV v m = v"
| "fill_c HoleC v m = m"
| "fill_v (KVPair0 x y) v m = VPair (fill_v x v m) y"
| "fill_v (KVPair1 x y) v m = VPair x (fill_v y v m)"
| "fill_v (KVInj1 x y) v m = VInj x (fill_v y v m)"
| "fill_v (KVThunk0 x) v m = VThunk (fill_c x v m)"
| "fill_c (KCLam0 x) v m = CLam (fill_c x v m)"
| "fill_c (KCApp0 x y) v m = CApp (fill_c x v m) y"
| "fill_c (KCApp1 x y) v m = CApp x (fill_v y v m)"
| "fill_c (KCTuple0 x y) v m = CTuple (fill_c x v m) y"
| "fill_c (KCTuple1 x y) v m = CTuple x (fill_c y v m)"
| "fill_c (KCRet0 x) v m = CRet (fill_v x v m)"
| "fill_c (KCLet0 x y) v m = CLet (fill_c x v m) y"
| "fill_c (KCLet1 x y) v m = CLet x (fill_c y v m)"
| "fill_c (KCProj1 x y) v m = CProj x (fill_c y v m)"
| "fill_c (KCCaseZ0 x) v m = CCaseZ (fill_v x v m)"
| "fill_c (KCCaseS0 x y z) v m = CCaseS (fill_v x v m) y z"
| "fill_c (KCCaseS1 x y z) v m = CCaseS x (fill_c y v m) z"
| "fill_c (KCCaseS2 x y z) v m = CCaseS x y (fill_c z v m)"
| "fill_c (KCCaseP0 x y) v m = CCaseP (fill_v x v m) y"
| "fill_c (KCCaseP1 x y) v m = CCaseP x (fill_c y v m)"
| "fill_c (KCForce0 x) v m = CForce (fill_v x v m)"

inductive ctx_v :: "vty list \<Rightarrow> vty list \<Rightarrow> vctx \<Rightarrow> vty \<Rightarrow> (vty + cty) \<Rightarrow> bool"
  and ctx_c :: "vty list \<Rightarrow> vty list \<Rightarrow> cctx \<Rightarrow> cty \<Rightarrow> (vty + cty) \<Rightarrow> bool" where
  v_hole: "ctx_v g g HoleV a (Inl a)"
| c_hole: "ctx_c g g HoleC a (Inr a)"
| KVPair0: "ctx_v g delta x a h \<Longrightarrow> type_v g y b \<Longrightarrow> ctx_v g delta (KVPair0 x y) (VProd a b) h"
| KVPair1: "type_v g x a \<Longrightarrow> ctx_v g delta y b h \<Longrightarrow> ctx_v g delta (KVPair1 x y) (VProd a b) h"
| KVInj1: "ctx_v g delta y (if x then a else b) h \<Longrightarrow> ctx_v g delta (KVInj1 x y) (VSum a b) h"
| KVThunk0: "ctx_c g delta x b h \<Longrightarrow> ctx_v g delta (KVThunk0 x) (VU b) h"
| KCLam0: "ctx_c (a # g) delta x b h \<Longrightarrow> ctx_c g delta (KCLam0 x) (CArr a b) h"
| KCApp0: "ctx_c g delta x (CArr a b) h \<Longrightarrow> type_v g y a \<Longrightarrow> ctx_c g delta (KCApp0 x y) b h"
| KCApp1: "type_c g x (CArr a b) \<Longrightarrow> ctx_v g delta y a h \<Longrightarrow> ctx_c g delta (KCApp1 x y) b h"
| KCTuple0: "ctx_c g delta x a h \<Longrightarrow> type_c g y b \<Longrightarrow> ctx_c g delta (KCTuple0 x y) (CPi a b) h"
| KCTuple1: "type_c g x a \<Longrightarrow> ctx_c g delta y b h \<Longrightarrow> ctx_c g delta (KCTuple1 x y) (CPi a b) h"
| KCRet0: "ctx_v g delta x a h \<Longrightarrow> ctx_c g delta (KCRet0 x) (CF a) h"
| KCLet0: "ctx_c g delta x (CF a) h \<Longrightarrow> type_c (a # g) y b \<Longrightarrow> ctx_c g delta (KCLet0 x y) b h"
| KCLet1: "type_c g x (CF a) \<Longrightarrow> ctx_c (a # g) delta y b h \<Longrightarrow> ctx_c g delta (KCLet1 x y) b h"
| KCProj1: "ctx_c g delta y (CPi a b) h \<Longrightarrow> ctx_c g delta (KCProj1 x y) (if x then a else b) h"
| KCCaseZ0: "ctx_v g delta x VZero h \<Longrightarrow> ctx_c g delta (KCCaseZ0 x) b h"
| KCCaseS0: "ctx_v g delta x (VSum a b) h \<Longrightarrow> type_c (a # g) y d \<Longrightarrow> type_c (b # g) z d \<Longrightarrow> ctx_c g delta (KCCaseS0 x y z) d h"
| KCCaseS1: "type_v g x (VSum a b) \<Longrightarrow> ctx_c (a # g) delta y d h \<Longrightarrow> type_c (b # g) z d \<Longrightarrow> ctx_c g delta (KCCaseS1 x y z) d h"
| KCCaseS2: "type_v g x (VSum a b) \<Longrightarrow> type_c (a # g) y d \<Longrightarrow> ctx_c (b # g) delta z d h \<Longrightarrow> ctx_c g delta (KCCaseS2 x y z) d h"
| KCCaseP0: "ctx_v g delta x (VProd a b) h \<Longrightarrow> type_c (b # a # g) y d \<Longrightarrow> ctx_c g delta (KCCaseP0 x y) d h"
| KCCaseP1: "type_v g x (VProd a b) \<Longrightarrow> ctx_c (b # a # g) delta y d h \<Longrightarrow> ctx_c g delta (KCCaseP1 x y) d h"
| KCForce0: "ctx_v g delta x (VU b) h \<Longrightarrow> ctx_c g delta (KCForce0 x) b h"

inductive weak :: "ctm \<Rightarrow> ctm \<Rightarrow> bool" where
  primitive: "pstep x y \<Longrightarrow> weak x y"
| app: "weak x y \<Longrightarrow> weak (CApp x v) (CApp y v)"
| proj: "weak x y \<Longrightarrow> weak (CProj b x) (CProj b y)"
| letin: "weak x y \<Longrightarrow> weak (CLet x z) (CLet y z)"

definition comp_obseq where
  "comp_obseq g a m n \<longleftrightarrow> (\<forall>G k v. ctx_c [] g k (CF (as_vty G)) (Inr a) \<and> scoped_v 0 v \<longrightarrow>
   (rtranclp weak (fill_c k VUnit m) (CRet v) \<longleftrightarrow> rtranclp weak (fill_c k VUnit n) (CRet v)))"

end
