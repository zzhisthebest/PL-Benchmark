theory CBPV_Reduction
  imports CBPV_Syntax
begin

inductive pstep :: "ctm \<Rightarrow> ctm \<Rightarrow> bool" where
  force: "pstep (CForce (VThunk c)) c"
| app: "pstep (CApp (CLam c) v) (subst_c (vcons v VVar) c)"
| proj: "pstep (CProj b (CTuple c d)) (if b then c else d)"
| letin: "pstep (CLet (CRet v) c) (subst_c (vcons v VVar) c)"
| sumcase: "pstep (CCaseS (VInj b v) c d) (subst_c (vcons v VVar) (if b then c else d))"
| paircase: "pstep (CCaseP (VPair v w) c) (subst_c (vcons w (vcons v VVar)) c)"

inductive strong_c :: "ctm \<Rightarrow> ctm \<Rightarrow> bool"
  and strong_v :: "valtm \<Rightarrow> valtm \<Rightarrow> bool" where
  VPair_0: "strong_v x x' \<Longrightarrow> strong_v (VPair x y) (VPair x' y)"
| VPair_1: "strong_v y y' \<Longrightarrow> strong_v (VPair x y) (VPair x y')"
| VInj_1: "strong_v y y' \<Longrightarrow> strong_v (VInj x y) (VInj x y')"
| VThunk_0: "strong_c x x' \<Longrightarrow> strong_v (VThunk x) (VThunk x')"
| CForce_0: "strong_v x x' \<Longrightarrow> strong_c (CForce x) (CForce x')"
| CLam_0: "strong_c x x' \<Longrightarrow> strong_c (CLam x) (CLam x')"
| CApp_0: "strong_c x x' \<Longrightarrow> strong_c (CApp x y) (CApp x' y)"
| CApp_1: "strong_v y y' \<Longrightarrow> strong_c (CApp x y) (CApp x y')"
| CTuple_0: "strong_c x x' \<Longrightarrow> strong_c (CTuple x y) (CTuple x' y)"
| CTuple_1: "strong_c y y' \<Longrightarrow> strong_c (CTuple x y) (CTuple x y')"
| CRet_0: "strong_v x x' \<Longrightarrow> strong_c (CRet x) (CRet x')"
| CLet_0: "strong_c x x' \<Longrightarrow> strong_c (CLet x y) (CLet x' y)"
| CLet_1: "strong_c y y' \<Longrightarrow> strong_c (CLet x y) (CLet x y')"
| CProj_1: "strong_c y y' \<Longrightarrow> strong_c (CProj x y) (CProj x y')"
| CCaseZ_0: "strong_v x x' \<Longrightarrow> strong_c (CCaseZ x) (CCaseZ x')"
| CCaseS_0: "strong_v x x' \<Longrightarrow> strong_c (CCaseS x y z) (CCaseS x' y z)"
| CCaseS_1: "strong_c y y' \<Longrightarrow> strong_c (CCaseS x y z) (CCaseS x y' z)"
| CCaseS_2: "strong_c z z' \<Longrightarrow> strong_c (CCaseS x y z) (CCaseS x y z')"
| CCaseP_0: "strong_v x x' \<Longrightarrow> strong_c (CCaseP x y) (CCaseP x' y)"
| CCaseP_1: "strong_c y y' \<Longrightarrow> strong_c (CCaseP x y) (CCaseP x y')"
| primitive: "pstep x y \<Longrightarrow> strong_c x y"

definition sstep where "sstep n x y \<longleftrightarrow> scoped_c n x \<and> scoped_c n y \<and> strong_c x y"
definition sstep_value where "sstep_value n x y \<longleftrightarrow> scoped_v n x \<and> scoped_v n y \<and> strong_v x y"

end
