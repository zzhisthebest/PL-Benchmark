theory Task
  imports Main
begin

datatype attr = Lazy | Strict | Unknown
definition attr_le where "attr_le a b \<longleftrightarrow> a = Unknown \<or> a = b"
definition attr_add where "attr_add a b = (if a = Lazy then b else if b = Lazy then a else if a = Strict \<or> b = Strict then Strict else Unknown)"
definition adds where "adds g h = map (\<lambda>(a,b). attr_add a b) (zip g h)"
definition attrs_le where "attrs_le g h \<longleftrightarrow> list_all2 attr_le g h"
definition down where "down m xs = drop (length xs - m) xs"
datatype vty = VUnit | VThunk "attr list" cty | VProd vty vty | VSum vty vty
and cty = CAbs attr vty cty | CF vty
datatype vtm = vVar nat | vUnit | vThunk ctm | vPair vtm vtm | vInl vtm | vInr vtm
and ctm = cRet vtm | cLet ctm ctm | cForce vtm | cSeq vtm ctm | cAbs ctm | cApp ctm vtm | cSplit vtm ctm | cCase vtm ctm ctm | cSub ctm
fun vt :: "nat \<Rightarrow> vty \<Rightarrow> bool" and ct :: "nat \<Rightarrow> cty \<Rightarrow> bool" where
  "vt n VUnit = True" | "vt n (VThunk g b) = (length g=n \<and> ct n b)"
| "vt n (VProd a b) = (vt n a \<and> vt n b)" | "vt n (VSum a b) = (vt n a \<and> vt n b)"
| "ct n (CAbs q a b) = (vt n a \<and> ct n b)" | "ct n (CF a) = vt n a"
fun vs :: "nat \<Rightarrow> vtm \<Rightarrow> bool" and cs :: "nat \<Rightarrow> ctm \<Rightarrow> bool" where
  "vs n (vVar i) = (i<n)" | "vs n vUnit = True" | "vs n (vThunk m) = cs n m"
| "vs n (vPair v w) = (vs n v \<and> vs n w)" | "vs n (vInl v) = vs n v" | "vs n (vInr v) = vs n v"
| "cs n (cRet v) = vs n v" | "cs n (cLet m p) = (cs n m \<and> cs (Suc n) p)"
| "cs n (cForce v) = vs n v" | "cs n (cSeq v m) = (vs n v \<and> cs n m)" | "cs n (cAbs m) = cs (Suc n) m"
| "cs n (cApp m v) = (cs n m \<and> vs n v)" | "cs n (cSplit v m) = (vs n v \<and> cs (Suc (Suc n)) m)"
| "cs n (cCase v m p) = (vs n v \<and> cs (Suc n) m \<and> cs (Suc n) p)" | "cs n (cSub m) = cs n m"
fun map_vty :: "(attr list \<Rightarrow> attr list) \<Rightarrow> vty \<Rightarrow> vty" and map_cty :: "(attr list \<Rightarrow> attr list) \<Rightarrow> cty \<Rightarrow> cty" where
  "map_vty f VUnit = VUnit" | "map_vty f (VThunk g b) = VThunk (f g) (map_cty f b)"
| "map_vty f (VProd a b) = VProd (map_vty f a) (map_vty f b)" | "map_vty f (VSum a b) = VSum (map_vty f a) (map_vty f b)"
| "map_cty f (CF a) = CF (map_vty f a)" | "map_cty f (CAbs q a b) = CAbs q (map_vty f a) (map_cty f b)"
abbreviation up where "up \<equiv> map_vty (Cons Lazy)"
definition ctx_insert where "ctx_insert a g = map up (a#g)"
abbreviation lz where "lz n \<equiv> replicate n Lazy"

inductive VWt :: "attr list \<Rightarrow> vty list \<Rightarrow> vtm \<Rightarrow> vty \<Rightarrow> bool" and CWt :: "attr list \<Rightarrow> vty list \<Rightarrow> ctm \<Rightarrow> cty \<Rightarrow> bool" where
  "i < length g \<Longrightarrow> VWt ((lz (length g))[i:=Strict]) g (vVar i) (g!i)"
| "VWt (lz (length g)) g vUnit VUnit"
| "CWt h g m b \<Longrightarrow> VWt (lz (length g)) g (vThunk m) (VThunk h b)"
| "VWt h g v a \<Longrightarrow> VWt j g w b \<Longrightarrow> VWt (adds h j) g (vPair v w) (VProd a b)"
| "VWt h g v a \<Longrightarrow> vt (length g) b \<Longrightarrow> VWt h g (vInl v) (VSum a b)"
| "VWt h g v b \<Longrightarrow> vt (length g) a \<Longrightarrow> VWt h g (vInr v) (VSum a b)"
| "VWt h g v a \<Longrightarrow> CWt h g (cRet v) (CF a)"
| "CWt h g m (CF a) \<Longrightarrow> CWt (q#j) (ctx_insert a g) p b \<Longrightarrow> CWt (adds h j) g (cLet m p) (map_cty (down (length g)) b)"
| "VWt h g v (VThunk j b) \<Longrightarrow> CWt (adds h j) g (cForce v) b"
| "VWt h g v VUnit \<Longrightarrow> CWt j g m b \<Longrightarrow> CWt (adds h j) g (cSeq v m) b"
| "VWt h g v (VProd a b) \<Longrightarrow> CWt (q#s#j) (ctx_insert (up a) (ctx_insert b g)) m d \<Longrightarrow> CWt (adds h j) g (cSplit v m) (map_cty (down (length g)) d)"
| "VWt h g v (VSum a b) \<Longrightarrow> CWt (q#j) (ctx_insert a g) m c \<Longrightarrow> CWt (s#j) (ctx_insert b g) p d \<Longrightarrow> map_cty (down (length g)) c = map_cty (down (length g)) d \<Longrightarrow> CWt (adds h j) g (cCase v m p) (map_cty (down (length g)) c)"
| "vt (length g) a \<Longrightarrow> CWt (q#h) (ctx_insert a g) m b \<Longrightarrow> CWt h g (cAbs m) (CAbs q a (map_cty (down (length g)) b))"
| "CWt h g m (CAbs q a b) \<Longrightarrow> VWt j g v a \<Longrightarrow> CWt (adds h j) g (cApp m v) b"
| "CWt h g m b \<Longrightarrow> attrs_le j h \<Longrightarrow> CWt j g (cSub m) b"

datatype vclos = Absent | UnitV | Thunk "attr list" "vclos list" ctm | PairV vclos vclos | InlV vclos | InrV vclos
datatype cclos = Return vclos | Closure "attr list" "vclos list" ctm
primrec wf_vclos where
  "wf_vclos Absent = True" | "wf_vclos UnitV = True"
| "wf_vclos (Thunk g r m) = (list_all wf_vclos r \<and> cs (length r) m)"
| "wf_vclos (PairV v w) = (wf_vclos v \<and> wf_vclos w)" | "wf_vclos (InlV v) = wf_vclos v" | "wf_vclos (InrV v) = wf_vclos v"
fun down_v where
  "down_v n Absent = Absent" | "down_v n UnitV = UnitV"
| "down_v n (Thunk h r m) = Thunk (down n h) r m"
| "down_v n (PairV v w) = PairV (down_v n v) (down_v n w)"
| "down_v n (InlV v) = InlV (down_v n v)" | "down_v n (InrV v) = InrV (down_v n v)"
fun down_c where "down_c n (Return v) = Return (down_v n v)" | "down_c n (Closure h r m) = Closure (down n h) r m"

inductive EvalVal :: "attr list \<Rightarrow> vclos list \<Rightarrow> vtm \<Rightarrow> vclos \<Rightarrow> bool" where
  "i < length r \<Longrightarrow> r!i \<noteq> Absent \<Longrightarrow> EvalVal ((lz (length r))[i:=Strict]) r (vVar i) (r!i)"
| "EvalVal (lz (length r)) r vUnit UnitV"
| "length h = length r \<Longrightarrow> cs (length r) m \<Longrightarrow> EvalVal (lz (length r)) r (vThunk m) (Thunk h r m)"
| "EvalVal h r v w \<Longrightarrow> EvalVal j r u z \<Longrightarrow> EvalVal (adds h j) r (vPair v u) (PairV w z)"
| "EvalVal h r v w \<Longrightarrow> EvalVal h r (vInl v) (InlV w)"
| "EvalVal h r v w \<Longrightarrow> EvalVal h r (vInr v) (InrV w)"
inductive EvalComp :: "attr list \<Rightarrow> vclos list \<Rightarrow> ctm \<Rightarrow> cclos \<Rightarrow> bool" where
  "length h = length r \<Longrightarrow> cs (Suc (length r)) m \<Longrightarrow> EvalComp h r (cAbs m) (Closure h r m)"
| "EvalComp h r m (Closure s r' p) \<Longrightarrow> EvalVal j r v w \<Longrightarrow> length u = length r' \<Longrightarrow> length s \<le> length u \<Longrightarrow> s = down (length s) u \<Longrightarrow> EvalComp (q#u) (down_v (length s) w # r') p t \<Longrightarrow> EvalComp (adds h j) r (cApp m v) (down_c (length s) t)"
| "EvalVal h r v (PairV v1 v2) \<Longrightarrow> EvalComp (q#s#j) (v1#v2#r) m t \<Longrightarrow> EvalComp (adds h j) r (cSplit v m) (down_c (length r) t)"
| "EvalVal h r v w \<Longrightarrow> EvalComp h r (cRet v) (Return w)"
| "EvalComp h r m (Return w) \<Longrightarrow> EvalComp (q#j) (w#r) p t \<Longrightarrow> EvalComp (adds h j) r (cLet m p) (down_c (length r) t)"
| "EvalVal h r v (Thunk s r' m) \<Longrightarrow> EvalComp u r' m t \<Longrightarrow> length j = length r \<Longrightarrow> length s \<le> length u \<Longrightarrow> length s \<le> length j \<Longrightarrow> down (length s) u = s \<Longrightarrow> down (length s) j = s \<Longrightarrow> EvalComp (adds h j) r (cForce v) (down_c (length s) t)"
| "EvalVal h r v UnitV \<Longrightarrow> EvalComp j r m t \<Longrightarrow> EvalComp (adds h j) r (cSeq v m) t"
| "EvalVal h r v (InlV w) \<Longrightarrow> cs (Suc (length r)) p \<Longrightarrow> EvalComp (q#j) (w#r) m t \<Longrightarrow> EvalComp (adds h j) r (cCase v m p) (down_c (length r) t)"
| "EvalVal h r v (InrV w) \<Longrightarrow> cs (Suc (length r)) m \<Longrightarrow> EvalComp (q#j) (w#r) p t \<Longrightarrow> EvalComp (adds h j) r (cCase v m p) (down_c (length r) t)"
| "EvalComp j r m t \<Longrightarrow> attrs_le h j \<Longrightarrow> EvalComp h r (cSub m) t"

primrec LRv :: "nat \<Rightarrow> vty \<Rightarrow> vclos \<Rightarrow> bool" and LRc :: "nat \<Rightarrow> cty \<Rightarrow> cclos \<Rightarrow> bool" where
  "LRv n VUnit c = (c = UnitV)"
| "LRv n (VThunk g b) c = (\<exists>s h r m. length s \<le> n \<and> length s \<le> length r \<and> length h = length r \<and> list_all wf_vclos r \<and> cs (length r) m \<and> down (length s) g = s \<and> down (length s) h = s \<and> c = Thunk s r m \<and> (\<exists>t. EvalComp h r m t \<and> LRc n b (down_c (length s) t)))"
| "LRv n (VProd a b) c = (\<exists>v w. c = PairV v w \<and> LRv n a v \<and> LRv n b w)"
| "LRv n (VSum a b) c = (\<exists>v. (c = InlV v \<and> LRv n a v) \<or> (c = InrV v \<and> LRv n b v))"
| "LRc n (CF a) c = (\<exists>w. c = Return w \<and> LRv n a w)"
| "LRc n (CAbs q a b) c = (\<exists>s h r m. length s \<le> n \<and> length s \<le> length r \<and> length h = length r \<and> list_all wf_vclos r \<and> cs (Suc (length r)) m \<and> down (length s) h = s \<and> c = Closure s r m \<and>
    (\<forall>w. wf_vclos w \<and> LRv n a w \<longrightarrow> (\<exists>t. EvalComp (q#h) (down_v (length s) w # r) m t \<and> LRc n b (down_c (length s) t))))"

definition rho_ok where "rho_ok r g \<longleftrightarrow> (\<forall>i<length g. LRv (length g) (g!i) (r!i))"
theorem function_soundness:
  "length h = length g \<Longrightarrow> length r = length g \<Longrightarrow> list_all (vt (length g)) g \<Longrightarrow> list_all wf_vclos r \<Longrightarrow>
   rho_ok r g \<Longrightarrow> CWt h g m (CAbs q a b) \<Longrightarrow>
   \<exists>outer inner r' m'. length inner = length r' \<and> outer \<le> length inner \<and>
   list_all wf_vclos r' \<and> cs (Suc (length r')) m' \<and>
   EvalComp h r m (Closure (down outer inner) r' m') \<and>
   (\<forall>w. wf_vclos w \<and> LRv (length g) a w \<longrightarrow> (\<exists>t. EvalComp (q#inner) (down_v outer w # r') m' t))"
  sorry

end
