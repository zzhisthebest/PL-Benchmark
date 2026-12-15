theory Task
  imports Main
begin

typedecl grade
typedecl eff
datatype vty = VUnit | VThunk eff cty | VPair vty vty | VSum vty vty
and cty = CAbs grade vty cty | CF grade vty | CPair cty cty
datatype vtm = var_Val nat | vUnit | vThunk ctm | vPair vtm vtm | vInl vtm | vInr vtm
and ctm = cAbs grade ctm | cApp ctm vtm | cForce vtm | cSplit grade vtm ctm | cRet grade vtm | cLet grade ctm ctm | cPair ctm ctm | cFst ctm | cSnd ctm | cSeq vtm ctm | cCase grade vtm ctm ctm | cTick | cLet0 ctm ctm
fun liftR :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat" where
  "liftR f 0 = 0" | "liftR f (Suc n) = Suc (f n)"
fun rv :: "(nat \<Rightarrow> nat) \<Rightarrow> vtm \<Rightarrow> vtm" and rc :: "(nat \<Rightarrow> nat) \<Rightarrow> ctm \<Rightarrow> ctm" where
"rv f (var_Val i) = var_Val (f i)"
| "rv f (vUnit ) = vUnit "
| "rv f (vThunk m) = vThunk (rc f m)"
| "rv f (vPair v w) = vPair (rv f v) (rv f w)"
| "rv f (vInl v) = vInl (rv f v)"
| "rv f (vInr v) = vInr (rv f v)"
| "rc f (cAbs q m) = cAbs q (rc (liftR f) m)"
| "rc f (cApp m v) = cApp (rc f m) (rv f v)"
| "rc f (cForce v) = cForce (rv f v)"
| "rc f (cSplit q v m) = cSplit q (rv f v) (rc (liftR (liftR f)) m)"
| "rc f (cRet q v) = cRet q (rv f v)"
| "rc f (cLet q m n) = cLet q (rc f m) (rc (liftR f) n)"
| "rc f (cPair m n) = cPair (rc f m) (rc f n)"
| "rc f (cFst m) = cFst (rc f m)"
| "rc f (cSnd m) = cSnd (rc f m)"
| "rc f (cSeq v m) = cSeq (rv f v) (rc f m)"
| "rc f (cCase q v m n) = cCase q (rv f v) (rc (liftR f) m) (rc (liftR f) n)"
| "rc f (cTick ) = cTick "
| "rc f (cLet0 m n) = cLet0 (rc f m) (rc (liftR f) n)"
datatype NExp = N_var_Tm nat | N_abs grade NExp | N_app NExp NExp | N_unit  | N_seq NExp NExp | N_inl NExp | N_inr NExp | N_prod NExp NExp | N_fst NExp | N_snd NExp | N_case grade NExp NExp NExp | N_box grade NExp | N_unbox grade NExp NExp | N_ret NExp | N_bind grade NExp NExp | N_coerce NExp | N_tickT 
datatype NTyp = N_Unit  | N_Sum NTyp NTyp | N_With NTyp NTyp | N_Abs grade NTyp NTyp | N_Box grade NTyp | N_Mon eff NTyp
datatype VExp = V_var_Tm nat | V_abs grade VExp | V_app grade VExp VExp | V_unit  | V_seq VExp VExp | V_pair VExp VExp | V_split grade VExp VExp | V_inl VExp | V_inr VExp | V_case grade VExp VExp VExp | V_box grade VExp | V_unbox grade VExp VExp | V_ret VExp | V_bind grade VExp VExp | V_coerce VExp | V_tickT 
datatype VTyp = V_Unit  | V_Pair VTyp VTyp | V_Sum VTyp VTyp | V_Abs grade VTyp VTyp | V_Box grade VTyp | V_Mon eff VTyp

locale resources =
  fixes z u :: grade and qa qm :: "grade \<Rightarrow> grade \<Rightarrow> grade" and qle :: "grade \<Rightarrow> grade \<Rightarrow> bool"
    and eps tick :: eff and ea :: "eff \<Rightarrow> eff \<Rightarrow> eff"
  assumes addL: "qa z a = a" and addR: "qa a z = a"
    and mulL: "qm u a = a" and mulR: "qm a u = a" and annR: "qm a z = z" and annL: "qm z a = z"
    and qrefl: "qle a a" and qtrans: "qle a b \<Longrightarrow> qle b c \<Longrightarrow> qle a c"
    and monoL: "qle a b \<Longrightarrow> qle (qa c a) (qa c b)" and monoR: "qle a b \<Longrightarrow> qle (qa a c) (qa b c)"
    and nontrivial: "u \<noteq> z" and sumzero: "qle z (qa a b) \<Longrightarrow> a=z \<and> b=z" and prodzero: "qm a b=z \<Longrightarrow> a=z \<or> b=z"
    and effL: "ea eps x = x" and effR: "ea x eps = x" and effAssoc: "ea (ea x y) w = ea x (ea y w)"
begin
definition q_or_1 where "q_or_1 a = (if a=z then u else a)"
definition vadd where "vadd h j = map (\<lambda>(a,b). qa a b) (zip h j)"
abbreviation scale where "scale q h \<equiv> map (qm q) h"
abbreviation vle where "vle \<equiv> list_all2 qle"
abbreviation zeros where "zeros n \<equiv> replicate n z"
inductive subeff where
  "subeff x x" | "subeff x y \<Longrightarrow> subeff y w \<Longrightarrow> subeff x w"
| "subeff x y \<Longrightarrow> subeff (ea x w) (ea y w)" | "subeff x y \<Longrightarrow> subeff (ea w x) (ea w y)"

inductive VWt :: "grade list \<Rightarrow> vty list \<Rightarrow> vtm \<Rightarrow> vty \<Rightarrow> bool" and CWt :: "grade list \<Rightarrow> vty list \<Rightarrow> ctm \<Rightarrow> cty \<Rightarrow> eff \<Rightarrow> bool" where
  "i < length g \<Longrightarrow> VWt ((zeros (length g))[i:=u]) g (var_Val i) (g!i)"
| "CWt h g m b x \<Longrightarrow> VWt h g (vThunk m) (VThunk x b)"
| "VWt (zeros (length g)) g vUnit VUnit"
| "VWt h g v a \<Longrightarrow> VWt j g w b \<Longrightarrow> VWt (vadd h j) g (vPair v w) (VPair a b)"
| "VWt h g v a \<Longrightarrow> VWt h g (vInl v) (VSum a b)" | "VWt h g v b \<Longrightarrow> VWt h g (vInr v) (VSum a b)"
| "VWt j g v a \<Longrightarrow> vle h j \<Longrightarrow> VWt h g v a"
| "CWt (q#h) (a#g) m b x \<Longrightarrow> qle s q \<Longrightarrow> CWt h g (cAbs q m) (CAbs s a b) x"
| "CWt h g m (CAbs q a b) x \<Longrightarrow> VWt j g v a \<Longrightarrow> CWt (vadd h (scale q j)) g (cApp m v) b x"
| "VWt h g v (VThunk x b) \<Longrightarrow> CWt h g (cForce v) b x"
| "VWt h g v (VPair a b) \<Longrightarrow> CWt (q#q#j) (a#b#g) m t x \<Longrightarrow> CWt (vadd (scale q h) j) g (cSplit q v m) t x"
| "VWt h g v a \<Longrightarrow> CWt (scale q h) g (cRet q v) (CF q a) eps"
| "s = q_or_1 q \<Longrightarrow> CWt h g m (CF p a) x \<Longrightarrow> CWt (qm p s # j) (a#g) f b y \<Longrightarrow> CWt (vadd (scale s h) j) g (cLet q m f) b (ea x y)"
| "CWt h g m a x \<Longrightarrow> CWt h g f b x \<Longrightarrow> CWt h g (cPair m f) (CPair a b) x"
| "CWt h g m (CPair a b) x \<Longrightarrow> CWt h g (cFst m) a x" | "CWt h g m (CPair a b) x \<Longrightarrow> CWt h g (cSnd m) b x"
| "VWt h g v VUnit \<Longrightarrow> CWt j g m b x \<Longrightarrow> CWt (vadd h j) g (cSeq v m) b x"
| "VWt h g v (VSum a b) \<Longrightarrow> CWt (q#j) (a#g) m t x \<Longrightarrow> CWt (q#j) (b#g) f t x \<Longrightarrow> qle q u \<Longrightarrow> CWt (vadd (scale q h) j) g (cCase q v m f) t x"
| "CWt (zeros (length g)) g cTick (CF u VUnit) tick"
| "CWt j g m b x \<Longrightarrow> vle h j \<Longrightarrow> CWt h g m b x" | "CWt h g m b x \<Longrightarrow> subeff x y \<Longrightarrow> CWt h g m b y"
| "CWt h g m (CF p a) eps \<Longrightarrow> CWt (z#j) (a#g) f b x \<Longrightarrow> CWt j g (cLet0 m f) b x"

inductive NWt :: "grade list \<Rightarrow> NTyp list \<Rightarrow> NExp \<Rightarrow> NTyp \<Rightarrow> bool" where
"i < length g \<Longrightarrow> NWt ((zeros (length g))[i:=u]) g (N_var_Tm i) (g!i)"
| "NWt (q # h) (T1 # g) e T2 \<Longrightarrow> qle q' q \<Longrightarrow> NWt h g (N_abs q e) (N_Abs q' T1 T2)"
| "NWt h1 g e1 (N_Abs q T1 T2) \<Longrightarrow> NWt h2 g e2 T1 \<Longrightarrow> h = vadd h1 (scale q h2) \<Longrightarrow> NWt h g (N_app e1 e2) T2"
| "h = zeros (length g) \<Longrightarrow> NWt h g N_unit N_Unit"
| "NWt h1 g e1 N_Unit \<Longrightarrow> NWt h2 g e2 T \<Longrightarrow> h = vadd h1 h2 \<Longrightarrow> NWt h g (N_seq e1 e2) T"
| "NWt h g e T1 \<Longrightarrow> NWt h g (N_inl e) (N_Sum T1 T2)"
| "NWt h g e T2 \<Longrightarrow> NWt h g (N_inr e) (N_Sum T1 T2)"
| "NWt h g e1 T1 \<Longrightarrow> NWt h g e2 T2 \<Longrightarrow> NWt h g (N_prod e1 e2) (N_With T1 T2)"
| "NWt h g e (N_With T1 T2) \<Longrightarrow> NWt h g (N_fst e) T1"
| "NWt h g e (N_With T1 T2) \<Longrightarrow> NWt h g (N_snd e) T2"
| "NWt h1 g e (N_Sum T1 T2) \<Longrightarrow> NWt (q # h2) (T1 # g) e1 T \<Longrightarrow> NWt (q # h2) (T2 # g) e2 T \<Longrightarrow> h = vadd (scale q h1) h2 \<Longrightarrow> qle q u \<Longrightarrow> NWt h g (N_case q e e1 e2) T"
| "NWt h1 g e T \<Longrightarrow> h = (scale q h1) \<Longrightarrow> NWt h g (N_box q e) (N_Box q T)"
| "q2' = q_or_1 q2 \<Longrightarrow> NWt h1 g e1 (N_Box q1 T1) \<Longrightarrow> NWt ((qm q1 q2') # h2) (T1 # g) e2 T2 \<Longrightarrow> h = vadd (scale q2' h1) h2 \<Longrightarrow> NWt h g (N_unbox q2 e1 e2) T2"
| "NWt h' g e T \<Longrightarrow> vle h h' \<Longrightarrow> NWt h g e T"
| "NWt h g e T \<Longrightarrow> NWt h g (N_ret e) (N_Mon eps T)"
| "q' = q_or_1 q \<Longrightarrow> NWt h1 g e1 (N_Mon ef1 T1) \<Longrightarrow> NWt (q' # h2) (T1 # g) e2 (N_Mon ef2 T2) \<Longrightarrow> h = vadd (scale q' h1) h2 \<Longrightarrow> ea ef1 ef2 = ef \<Longrightarrow> NWt h g (N_bind q e1 e2) (N_Mon ef T2)"
| "NWt h g e (N_Mon ef T) \<Longrightarrow> subeff ef ef' \<Longrightarrow> NWt h g (N_coerce e) (N_Mon ef' T)"
| "h = zeros (length g) \<Longrightarrow> NWt h g N_tickT (N_Mon tick N_Unit)"
fun NTy :: "NTyp \<Rightarrow> cty" where
"NTy (N_Unit) = CF u VUnit"
| "NTy (N_Sum T1 T2) = CF u (VSum (VThunk eps (NTy T1)) (VThunk eps (NTy T2)))"
| "NTy (N_Abs q T1 T2) = CAbs q (VThunk eps (NTy T1)) (NTy T2)"
| "NTy (N_Box q T) = CF q (VThunk eps (NTy T))"
| "NTy (N_With T1 T2) = CPair (NTy T1) (NTy T2)"
| "NTy (N_Mon ef T) = CF u (VThunk ef (CF u (VThunk eps (NTy T))))"
fun NTr :: "NExp \<Rightarrow> ctm" where
"NTr (N_var_Tm i) = cForce (var_Val i)"
| "NTr (N_abs q e) = cAbs q (NTr e)"
| "NTr (N_app e1 e2) = cApp (NTr e1) (vThunk (NTr e2))"
| "NTr (N_unit) = cRet u vUnit"
| "NTr (N_seq e1 e2) = cLet u (NTr e1) (cSeq (var_Val 0) ((rc Suc) (NTr e2)))"
| "NTr (N_prod e1 e2) = cPair (NTr e1) (NTr e2)"
| "NTr (N_fst e) = cFst (NTr e)"
| "NTr (N_snd e) = cSnd (NTr e)"
| "NTr (N_inl e) = cRet u (vInl (vThunk (NTr e)))"
| "NTr (N_inr e) = cRet u (vInr (vThunk (NTr e)))"
| "NTr (N_case q e e1 e2) = cLet q (NTr e) (cCase q (var_Val 0) ((rc (liftR Suc)) (NTr e1)) ((rc (liftR Suc)) (NTr e2)))"
| "NTr (N_box q e) = cRet q (vThunk (NTr e))"
| "NTr (N_unbox q e1 e2) = cLet q (NTr e1) (NTr e2)"
| "NTr (N_ret e) = cRet u (vThunk (cRet u (vThunk (NTr e))))"
| "NTr (N_bind q' e1 e2) = (let q = q_or_1 q' in cRet u (vThunk (cLet q (cLet u (NTr e1) (cForce (var_Val 0))) (cLet u (NTr e2) (cForce (var_Val 0))))))"
| "NTr (N_coerce e) = cRet u (vThunk (cLet u (NTr e) (cForce (var_Val 0))))"
| "NTr (N_tickT) = cRet u (vThunk (cLet u cTick (cRet u (vThunk (cRet u (var_Val 0))))))"

inductive CBV_Wt :: "grade list \<Rightarrow> VTyp list \<Rightarrow> VExp \<Rightarrow> VTyp \<Rightarrow> bool" where
"i < length g \<Longrightarrow> CBV_Wt ((zeros (length g))[i:=u]) g (V_var_Tm i) (g!i)"
| "CBV_Wt (q # h) (T1 # g) e T2 \<Longrightarrow> qle q' q \<Longrightarrow> CBV_Wt h g (V_abs q e) (V_Abs q' T1 T2)"
| "q' = q_or_1 q \<Longrightarrow> CBV_Wt h1 g e1 (V_Abs q' T1 T2) \<Longrightarrow> CBV_Wt h2 g e2 T1 \<Longrightarrow> h = vadd h1 (scale q' h2) \<Longrightarrow> CBV_Wt h g (V_app q e1 e2) T2"
| "h = zeros (length g) \<Longrightarrow> CBV_Wt h g V_unit V_Unit"
| "CBV_Wt h1 g e1 V_Unit \<Longrightarrow> CBV_Wt h2 g e2 T \<Longrightarrow> h = vadd h1 h2 \<Longrightarrow> CBV_Wt h g (V_seq e1 e2) T"
| "CBV_Wt h1 g e1 T1 \<Longrightarrow> CBV_Wt h2 g e2 T2 \<Longrightarrow> h = vadd h1 h2 \<Longrightarrow> CBV_Wt h g (V_pair e1 e2) (V_Pair T1 T2)"
| "q' = q_or_1 q \<Longrightarrow> CBV_Wt h1 g e1 (V_Pair T1 T2) \<Longrightarrow> CBV_Wt (q' # (q' # h2)) (T1 # (T2 # g)) e2 T2 \<Longrightarrow> h = vadd (scale q' h1) h2 \<Longrightarrow> CBV_Wt h g (V_split q e1 e2) T2"
| "CBV_Wt h g e T1 \<Longrightarrow> CBV_Wt h g (V_inl e) (V_Sum T1 T2)"
| "CBV_Wt h g e T2 \<Longrightarrow> CBV_Wt h g (V_inr e) (V_Sum T1 T2)"
| "CBV_Wt h1 g e (V_Sum T1 T2) \<Longrightarrow> CBV_Wt (q # h2) (T1 # g) e1 T \<Longrightarrow> CBV_Wt (q # h2) (T2 # g) e2 T \<Longrightarrow> h = vadd (scale q h1) h2 \<Longrightarrow> qle q u \<Longrightarrow> CBV_Wt h g (V_case q e e1 e2) T"
| "q' = q_or_1 q \<Longrightarrow> CBV_Wt h1 g e T \<Longrightarrow> h = (scale q' h1) \<Longrightarrow> CBV_Wt h g (V_box q e) (V_Box q' T)"
| "q' = q_or_1 q2 \<Longrightarrow> CBV_Wt h1 g e1 (V_Box q1 T1) \<Longrightarrow> CBV_Wt ((qm q1 q') # h2) (T1 # g) e2 T2 \<Longrightarrow> h = vadd (scale q' h1) h2 \<Longrightarrow> CBV_Wt h g (V_unbox q2 e1 e2) T2"
| "CBV_Wt h' g e T \<Longrightarrow> vle h h' \<Longrightarrow> CBV_Wt h g e T"
| "CBV_Wt h g e T \<Longrightarrow> ef = eps \<Longrightarrow> CBV_Wt h g (V_ret e) (V_Mon ef T)"
| "q' = q_or_1 q \<Longrightarrow> CBV_Wt h1 g e1 (V_Mon ef1 T1) \<Longrightarrow> CBV_Wt (q' # h2) (T1 # g) e2 (V_Mon ef2 T2) \<Longrightarrow> h = vadd (scale q' h1) h2 \<Longrightarrow> ef = ea ef1 ef2 \<Longrightarrow> CBV_Wt h g (V_bind q e1 e2) (V_Mon ef T2)"
| "CBV_Wt h g e (V_Mon ef T) \<Longrightarrow> subeff ef ef' \<Longrightarrow> CBV_Wt h g (V_coerce e) (V_Mon ef' T)"
| "h = zeros (length g) \<Longrightarrow> CBV_Wt h g V_tickT (V_Mon tick V_Unit)"
fun VTy :: "VTyp \<Rightarrow> vty" where
"VTy (V_Unit) = VUnit"
| "VTy (V_Pair T1 T2) = VPair (VTy T1) (VTy T2)"
| "VTy (V_Sum T1 T2) = VSum (VTy T1) (VTy T2)"
| "VTy (V_Abs q T1 T2) = VThunk eps (CAbs q (VTy T1) (CF u (VTy T2)))"
| "VTy (V_Box q T) = VThunk eps (CF q (VTy T))"
| "VTy (V_Mon ef T) = VThunk ef (CF u (VTy T))"
fun VTr :: "VExp \<Rightarrow> ctm" where
"VTr (V_var_Tm i) = cRet u (var_Val i)"
| "VTr (V_abs q e) = cRet u (vThunk (cAbs q (VTr e)))"
| "VTr (V_app q e1 e2) = cLet u (VTr e1) (cLet q ((rc Suc) (VTr e2)) (cApp (cForce (var_Val (Suc 0))) (var_Val 0)))"
| "VTr (V_unit) = cRet u vUnit"
| "VTr (V_seq e1 e2) = cLet u (VTr e1) (cSeq (var_Val 0) ((rc Suc) (VTr e2)))"
| "VTr (V_pair e1 e2) = cLet u (VTr e1) (cLet u ((rc Suc) (VTr e2)) (cRet u (vPair (var_Val (Suc 0)) (var_Val 0))))"
| "VTr (V_split q' e1 e2) = (let q = q_or_1 q' in cLet q (VTr e1) (cSplit q (var_Val 0) ((rc (liftR (liftR Suc))) (VTr e2))))"
| "VTr (V_inl e) = cLet u (VTr e) (cRet u (vInl (var_Val 0)))"
| "VTr (V_inr e) = cLet u (VTr e) (cRet u (vInr (var_Val 0)))"
| "VTr (V_case q e e1 e2) = cLet q (VTr e) (cCase q (var_Val 0) ((rc (liftR Suc)) (VTr e1)) ((rc (liftR Suc)) (VTr e2)))"
| "VTr (V_box q e) = (let q' = q_or_1 q in cLet q (VTr e) (cRet u (vThunk (cRet q' (var_Val 0)))))"
| "VTr (V_unbox q e1 e2) = cLet q (VTr e1) (cLet q (cForce (var_Val 0)) ((rc (liftR Suc)) (VTr e2)))"
| "VTr (V_ret e) = cRet u (vThunk (VTr e))"
| "VTr (V_bind q e1 e2) = cRet u (vThunk (cLet q (cLet u (VTr e1) (cForce (var_Val 0))) (cLet u (VTr e2) (cForce (var_Val 0)))))"
| "VTr (V_coerce e) = cRet u (vThunk (cLet u (VTr e) (cForce (var_Val 0))))"
| "VTr (V_tickT) = cRet u (vThunk (cLet u cTick (cRet u (var_Val 0))))"

theorem cbn_translation_correct: "NWt h g e t \<Longrightarrow> CWt h (map (\<lambda>a. VThunk eps (NTy a)) g) (NTr e) (NTy t) eps"
  sorry

theorem cbv_translation_correct: "CBV_Wt h g e t \<Longrightarrow> CWt h (map VTy g) (VTr e) (CF u (VTy t)) eps"
  sorry

end

end
