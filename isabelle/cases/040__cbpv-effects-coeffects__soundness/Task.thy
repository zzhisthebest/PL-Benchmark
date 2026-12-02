theory Task
  imports Main
begin

typedecl grade
typedecl eff
datatype vty = VUnit | VThunk eff cty | VPair vty vty | VSum vty vty
and cty = CAbs grade vty cty | CF grade vty | CPair cty cty
datatype vtm = var_Val nat | vUnit | vThunk ctm | vPair vtm vtm | vInl vtm | vInr vtm
and ctm = cAbs grade ctm | cApp ctm vtm | cForce vtm | cSplit grade vtm ctm | cRet grade vtm | cLet grade ctm ctm | cPair ctm ctm | cFst ctm | cSnd ctm | cSeq vtm ctm | cCase grade vtm ctm ctm | cTick | cLet0 ctm ctm
fun vs :: "nat \<Rightarrow> vtm \<Rightarrow> bool" and cs :: "nat \<Rightarrow> ctm \<Rightarrow> bool" where
  "vs n (var_Val i) = (i<n)" | "vs n vUnit = True" | "vs n (vThunk m) = cs n m"
| "vs n (vPair v w) = (vs n v \<and> vs n w)" | "vs n (vInl v) = vs n v" | "vs n (vInr v) = vs n v"
| "cs n (cAbs q m) = cs (Suc n) m" | "cs n (cApp m v) = (cs n m \<and> vs n v)" | "cs n (cForce v) = vs n v"
| "cs n (cSplit q v m) = (vs n v \<and> cs (Suc (Suc n)) m)" | "cs n (cRet q v) = vs n v"
| "cs n (cLet q m p) = (cs n m \<and> cs (Suc n) p)" | "cs n (cPair m p) = (cs n m \<and> cs n p)"
| "cs n (cFst m) = cs n m" | "cs n (cSnd m) = cs n m" | "cs n (cSeq v m) = (vs n v \<and> cs n m)"
| "cs n (cCase q v m p) = (vs n v \<and> cs (Suc n) m \<and> cs (Suc n) p)" | "cs n cTick = True"
| "cs n (cLet0 m p) = (cs n m \<and> cs (Suc n) p)"

datatype vclos = VClosUnit | VClosThunk "grade list" "vclos list" ctm | VClosPair vclos vclos | VClosInl vclos | VClosInr vclos | JUNK
datatype cclos = CClosRet grade vclos | CClosAbs grade "grade list" "vclos list" ctm | CClosPair "grade list" "vclos list" ctm ctm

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


inductive EvalVal :: "grade list \<Rightarrow> vclos list \<Rightarrow> vtm \<Rightarrow> vclos \<Rightarrow> bool" where
  "i < length r \<Longrightarrow> EvalVal ((zeros (length r))[i:=u]) r (var_Val i) (r!i)"
| "EvalVal (zeros (length r)) r vUnit VClosUnit"
| "length h = length r \<Longrightarrow> cs (length r) m \<Longrightarrow> EvalVal h r (vThunk m) (VClosThunk h r m)"
| "EvalVal h r v w \<Longrightarrow> EvalVal j r f t \<Longrightarrow> EvalVal (vadd h j) r (vPair v f) (VClosPair w t)"
| "EvalVal h r v w \<Longrightarrow> EvalVal h r (vInl v) (VClosInl w)"
| "EvalVal h r v w \<Longrightarrow> EvalVal h r (vInr v) (VClosInr w)"
| "EvalVal j r v w \<Longrightarrow> vle h j \<Longrightarrow> EvalVal h r v w"

inductive EvalComp :: "grade list \<Rightarrow> vclos list \<Rightarrow> ctm \<Rightarrow> cclos \<Rightarrow> eff \<Rightarrow> bool" where
  "length h = length r \<Longrightarrow> cs (Suc (length r)) m \<Longrightarrow> qle p q \<Longrightarrow> EvalComp h r (cAbs q m) (CClosAbs p h r m) eps"
| "length h = length r \<Longrightarrow> cs (length r) m \<Longrightarrow> cs (length r) f \<Longrightarrow> EvalComp h r (cPair m f) (CClosPair h r m f) eps"
| "EvalComp h r m (CClosAbs q k s f) x \<Longrightarrow> EvalVal j r v w \<Longrightarrow> EvalComp (q#k) (w#s) f t y \<Longrightarrow> q \<noteq> z \<Longrightarrow> EvalComp (vadd h (scale q j)) r (cApp m v) t (ea x y)"
| "EvalVal h r v (VClosPair a b) \<Longrightarrow> EvalComp (q#q#j) (a#b#r) f t x \<Longrightarrow> q \<noteq> z \<Longrightarrow> EvalComp (vadd (scale q h) j) r (cSplit q v f) t x"
| "EvalVal h r v w \<Longrightarrow> q \<noteq> z \<Longrightarrow> EvalComp (scale q h) r (cRet q v) (CClosRet q w) eps"
| "s = q_or_1 q \<Longrightarrow> EvalComp h r m (CClosRet p w) x \<Longrightarrow> EvalComp (qm p s # j) (w#r) f t y \<Longrightarrow> EvalComp (vadd (scale s h) j) r (cLet q m f) t (ea x y)"
| "EvalVal h r v (VClosThunk k s m) \<Longrightarrow> EvalComp k s m t x \<Longrightarrow> EvalComp h r (cForce v) t x"
| "EvalComp h r m (CClosPair k s a b) x \<Longrightarrow> EvalComp k s a t y \<Longrightarrow> EvalComp h r (cFst m) t (ea x y)"
| "EvalComp h r m (CClosPair k s a b) x \<Longrightarrow> EvalComp k s b t y \<Longrightarrow> EvalComp h r (cSnd m) t (ea x y)"
| "EvalVal h r v VClosUnit \<Longrightarrow> EvalComp j r f t x \<Longrightarrow> EvalComp (vadd h j) r (cSeq v f) t x"
| "EvalVal h r v (VClosInl w) \<Longrightarrow> EvalComp (q#j) (w#r) m t x \<Longrightarrow> cs (Suc (length r)) f \<Longrightarrow> qle q u \<Longrightarrow> EvalComp (vadd (scale q h) j) r (cCase q v m f) t x"
| "EvalVal h r v (VClosInr w) \<Longrightarrow> EvalComp (q#j) (w#r) f t x \<Longrightarrow> cs (Suc (length r)) m \<Longrightarrow> qle q u \<Longrightarrow> EvalComp (vadd (scale q h) j) r (cCase q v m f) t x"
| "EvalComp h r m (CClosAbs z k s f) x \<Longrightarrow> EvalComp (z#k) (JUNK#s) f t y \<Longrightarrow> vs (length r) v \<Longrightarrow> EvalComp h r (cApp m v) t (ea x y)"
| "EvalComp (z#z#h) (JUNK#JUNK#r) f t x \<Longrightarrow> vs (length r) v \<Longrightarrow> EvalComp h r (cSplit z v f) t x"
| "vs (length r) v \<Longrightarrow> EvalComp (zeros (length r)) r (cRet z v) (CClosRet z JUNK) eps"
| "EvalComp (zeros (length r)) r cTick (CClosRet u VClosUnit) tick"
| "EvalComp j r m t x \<Longrightarrow> vle h j \<Longrightarrow> EvalComp h r m t x"
| "EvalComp (z#h) (JUNK#r) f t x \<Longrightarrow> cs (length r) m \<Longrightarrow> EvalComp h r (cLet0 m f) t x"

theorem soundness:
  "(\<forall>v a. VWt [] [] v a \<longrightarrow> (\<exists>w. EvalVal [] [] v w)) \<and>
   (\<forall>m q a x. CWt [] [] m (CF q a) x \<longrightarrow> (\<exists>t y. EvalComp [] [] m t y \<and> subeff y x))"
  sorry

end

end
