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


fun lift_ren :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat" where
  "lift_ren f 0 = 0" | "lift_ren f (Suc i) = Suc (f i)"
primrec ren_v :: "(nat \<Rightarrow> nat) \<Rightarrow> vtm \<Rightarrow> vtm" and ren_c :: "(nat \<Rightarrow> nat) \<Rightarrow> ctm \<Rightarrow> ctm" where
  "ren_v f (vVar i) = vVar (f i)" | "ren_v f vUnit = vUnit"
| "ren_v f (vThunk m) = vThunk (ren_c f m)" | "ren_v f (vPair v w) = vPair (ren_v f v) (ren_v f w)"
| "ren_v f (vInl v) = vInl (ren_v f v)" | "ren_v f (vInr v) = vInr (ren_v f v)"
| "ren_c f (cRet v) = cRet (ren_v f v)" | "ren_c f (cLet m p) = cLet (ren_c f m) (ren_c (lift_ren f) p)"
| "ren_c f (cForce v) = cForce (ren_v f v)" | "ren_c f (cSeq v m) = cSeq (ren_v f v) (ren_c f m)"
| "ren_c f (cAbs m) = cAbs (ren_c (lift_ren f) m)" | "ren_c f (cApp m v) = cApp (ren_c f m) (ren_v f v)"
| "ren_c f (cSplit v m) = cSplit (ren_v f v) (ren_c (lift_ren (lift_ren f)) m)"
| "ren_c f (cCase v m p) = cCase (ren_v f v) (ren_c (lift_ren f) m) (ren_c (lift_ren f) p)"
| "ren_c f (cSub m) = cSub (ren_c f m)"

datatype cbty = TUnit | TProd "attr list" cbty "attr list" cbty | TSum "attr list" cbty "attr list" cbty | TArrow "attr list" attr "attr list" cbty cbty
datatype cbterm = tVar nat | tUnit | tLet cbterm cbterm | tPair cbterm cbterm | tInl cbterm | tInr cbterm | tSeq cbterm cbterm | tAbs cbterm | tApp cbterm cbterm | tSplit cbterm cbterm | tCase cbterm cbterm cbterm | tSub cbterm
fun cb_scope where
  "cb_scope n TUnit = True"
| "cb_scope n (TProd g a h b) = (length g=n \<and> length h=n \<and> cb_scope n a \<and> cb_scope n b)"
| "cb_scope n (TSum g a h b) = (length g=n \<and> length h=n \<and> cb_scope n a \<and> cb_scope n b)"
| "cb_scope n (TArrow g q h a b) = (length g=n \<and> length h=n \<and> cb_scope n a \<and> cb_scope (Suc n) b)"
definition up_map where "up_map f g = hd g # f (tl g)"
primrec map_cbty where
  "map_cbty f TUnit = TUnit"
| "map_cbty f (TProd g a h b) = TProd (f g) (map_cbty f a) (f h) (map_cbty f b)"
| "map_cbty f (TSum g a h b) = TSum (f g) (map_cbty f a) (f h) (map_cbty f b)"
| "map_cbty f (TArrow g q h a b) = TArrow (f g) q (f h) (map_cbty f a) (map_cbty (up_map f) b)"
abbreviation cb_up where "cb_up \<equiv> map_cbty (Cons Lazy)"
abbreviation cb_down where "cb_down \<equiv> map_cbty tl"
definition cb_insert where "cb_insert a h g = map (\<lambda>(t,j). (cb_up t,Lazy#j)) ((a,h)#g)"

inductive cbnWt :: "attr list \<Rightarrow> (cbty \<times> attr list) list \<Rightarrow> cbterm \<Rightarrow> cbty \<Rightarrow> bool" where
  "i<length g \<Longrightarrow> (a,h) = g!i \<Longrightarrow> cbnWt (h[i:=Strict]) g (tVar i) a"
| "cbnWt (lz (length g)) g tUnit TUnit"
| "cbnWt j g m a \<Longrightarrow> cbnWt (q#h) (cb_insert a j g) p b \<Longrightarrow> cbnWt h g (tLet m p) (cb_down b)"
| "cbnWt h g m a \<Longrightarrow> cbnWt j g p b \<Longrightarrow> cbnWt (lz (length g)) g (tPair m p) (TProd h a j b)"
| "cbnWt h g m a \<Longrightarrow> length j = length g \<Longrightarrow> cb_scope (length g) b \<Longrightarrow> cbnWt (lz (length g)) g (tInl m) (TSum h a j b)"
| "cbnWt j g m b \<Longrightarrow> length h = length g \<Longrightarrow> cb_scope (length g) a \<Longrightarrow> cbnWt (lz (length g)) g (tInr m) (TSum h a j b)"
| "cbnWt h g m TUnit \<Longrightarrow> cbnWt j g p t \<Longrightarrow> cbnWt (adds h j) g (tSeq m p) t"
| "cbnWt h g m (TProd ha a hb b) \<Longrightarrow> cbnWt (q#s#j) (cb_insert (cb_up a) (Lazy#ha) (cb_insert b hb g)) p d \<Longrightarrow> cbnWt (adds h j) g (tSplit m p) (cb_down (cb_down d))"
| "cbnWt h g m (TSum ha a hb b) \<Longrightarrow> cbnWt (q#j) (cb_insert a ha g) p d \<Longrightarrow> cbnWt (s#j) (cb_insert b hb g) u f \<Longrightarrow> cb_down d = cb_down f \<Longrightarrow> cbnWt (adds h j) g (tCase m p u) (cb_down d)"
| "length ha = length g \<Longrightarrow> cb_scope (length g) a \<Longrightarrow> cbnWt (q#h) (cb_insert a ha g) m b \<Longrightarrow> cbnWt (lz (length g)) g (tAbs m) (TArrow ha q h a b)"
| "cbnWt h g m (TArrow ha q j a b) \<Longrightarrow> cbnWt ha g p a \<Longrightarrow> cbnWt (adds h j) g (tApp m p) (cb_down b)"
| "cbnWt j g m t \<Longrightarrow> attrs_le h j \<Longrightarrow> cbnWt h g (tSub m) t"

primrec translateType :: "nat \<Rightarrow> cbty \<Rightarrow> cty \<times> attr list" where
  "translateType n TUnit = (CF VUnit,lz n)"
| "translateType n (TProd h a j b) = (case (translateType n a,translateType n b) of ((A,u),(B,v)) \<Rightarrow> (CF (VProd (VThunk (adds h u) A) (VThunk (adds j v) B)),lz n))"
| "translateType n (TSum h a j b) = (case (translateType n a,translateType n b) of ((A,u),(B,v)) \<Rightarrow> (CF (VSum (VThunk (adds h u) A) (VThunk (adds j v) B)),lz n))"
| "translateType n (TArrow ha q h a b) = (case (translateType n a,translateType (Suc n) b) of ((A,u),(B,v)) \<Rightarrow> (CAbs (attr_add q (hd v)) (VThunk (adds ha u) A) (map_cty tl B),adds h (tl v)))"
definition translateContext where "translateContext g = map (\<lambda>(t,h). case translateType (length g) t of (a,j) \<Rightarrow> VThunk (adds h j) a) g"
primrec translateTerm where
  "translateTerm (tVar i) = cForce (vVar i)"
| "translateTerm tUnit = cRet vUnit"
| "translateTerm (tLet m p) = cLet (cRet (vThunk (translateTerm m))) (translateTerm p)"
| "translateTerm (tPair m p) = cRet (vPair (vThunk (translateTerm m)) (vThunk (translateTerm p)))"
| "translateTerm (tInl m) = cRet (vInl (vThunk (translateTerm m)))"
| "translateTerm (tInr m) = cRet (vInr (vThunk (translateTerm m)))"
| "translateTerm (tSeq m p) = cLet (translateTerm m) (cSeq (vVar 0) (ren_c Suc (translateTerm p)))"
| "translateTerm (tAbs m) = cAbs (translateTerm m)"
| "translateTerm (tApp m p) = cApp (translateTerm m) (vThunk (translateTerm p))"
| "translateTerm (tSplit m p) = cLet (translateTerm m) (cSplit (vVar 0) (ren_c (lift_ren (lift_ren Suc)) (translateTerm p)))"
| "translateTerm (tCase m p u) = cLet (translateTerm m) (cCase (vVar 0) (ren_c (lift_ren Suc) (translateTerm p)) (ren_c (lift_ren Suc) (translateTerm u)))"
| "translateTerm (tSub m) = cSub (translateTerm m)"

theorem translation_correct_returner:
  "length h = length g \<Longrightarrow> list_all (\<lambda>(t,j). cb_scope (length g) t \<and> length j = length g) g \<Longrightarrow>
   cbnWt h g e t \<Longrightarrow> (CF a,j) = translateType (length g) t \<Longrightarrow> CWt h (translateContext g) (translateTerm e) (CF a)"
  sorry

end
