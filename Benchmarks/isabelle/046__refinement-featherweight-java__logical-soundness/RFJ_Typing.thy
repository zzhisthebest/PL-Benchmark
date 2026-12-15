theory RFJ_Typing
  imports RFJ_Semantics
begin
fun tybc where "tybc b=TRefn TBool (PCons (ExpBinOp BEq (Bc b) (BV 0)) PEmpty)"
fun tyic where "tyic i=TRefn TInt (PCons (ExpBinOp BEq (Ic i) (BV 0)) PEmpty)"
definition intype :: "unop \<Rightarrow> rtype" where "intype opn=TRefn TBool PEmpty"
definition ty_un where "ty_un opn=TRefn TBool (PCons (ExpBinOp BEq (ExpUnOp opn (BV 1)) (BV 0)) PEmpty)"
definition intype2 where "intype2 opn=(let r=TRefn (if opn=BEq then TAny else TBool) PEmpty in (r,r))"
definition ty_bin where "ty_bin opn=TRefn TBool (PCons (ExpBinOp BEq (ExpBinOp opn (BV 2) (BV 1)) (BV 0)) PEmpty)"
type_synonym csub = "(nat \<times> expr) list"
fun cpsubst where "cpsubst [] ps=ps" | "cpsubst ((x,v)#th) ps=cpsubst th (psubFV x v ps)"
fun ctsubst where "ctsubst [] t=t" | "ctsubst ((x,v)#th) t=ctsubst th (tsubFV x v t)"
context rfj_tables
begin
inductive PEvalsTrue where "PEvalsTrue PEmpty" | "EvalsTo p (Bc True) \<Longrightarrow> PEvalsTrue ps \<Longrightarrow> PEvalsTrue (PCons p ps)"
inductive Denotes where
 "PEvalsTrue (psubBV (Ic i) ps) \<Longrightarrow> Denotes (TRefn TInt ps) (Ic i)"
| "PEvalsTrue (psubBV (Bc b) ps) \<Longrightarrow> Denotes (TRefn TBool ps) (Bc b)"
| "isValue (ExpNew c es) \<Longrightarrow> PEvalsTrue (psubBV (ExpNew c es) ps) \<Longrightarrow> Reffields c fs \<Longrightarrow> list_all2 Denotes (map (tsubBV (ExpNew c es)) (map field_type fs)) es \<Longrightarrow> Denotes (TRefn (TNom (TClass c)) ps) (ExpNew c es)"
| "Denotes (TRefn b1 ps) v \<Longrightarrow> FJSubtype b1 b \<Longrightarrow> Denotes (TRefn b ps) v"
inductive DenotesEnv :: "env \<Rightarrow> csub \<Rightarrow> bool" where
 "DenotesEnv [] []" | "DenotesEnv g th \<Longrightarrow> x\<notin>fst ` set g \<Longrightarrow> Denotes (ctsubst th t) v \<Longrightarrow> DenotesEnv ((x,t)#g) ((x,v)#th)"
definition LImplies where "LImplies g ps qs=(\<forall>th. DenotesEnv g th \<longrightarrow> PEvalsTrue (cpsubst th ps) \<longrightarrow> PEvalsTrue (cpsubst th qs))"
inductive Subtype where
 "FJSubtype b1 b2 \<Longrightarrow> finite nms \<Longrightarrow> (\<forall>y. y\<notin>nms \<longrightarrow> LImplies ((y,TRefn b1 PEmpty)#g) (openP_at 0 y ps) (openP_at 0 y qs)) \<Longrightarrow> Subtype g (TRefn b1 ps) (TRefn b2 qs)"
inductive HasFJtype :: "fjenv \<Rightarrow> expr \<Rightarrow> fjtype \<Rightarrow> bool" where
 "HasFJtype g (Bc b) TBool" | "HasFJtype g (Ic i) TInt" | "(x,b)\<in>set g \<Longrightarrow> HasFJtype g (FV x) b"
| "HasFJtype g e (erase (intype opn)) \<Longrightarrow> HasFJtype g (ExpUnOp opn e) (erase (ty_un opn))"
| "HasFJtype g e (erase (fst (intype2 opn))) \<Longrightarrow> HasFJtype g f (erase (snd (intype2 opn))) \<Longrightarrow> HasFJtype g (ExpBinOp opn e f) (erase (ty_bin opn))"
| "HasFJtype g e (TNom (TClass c)) \<Longrightarrow> m_type m c ps t rt \<Longrightarrow> HasFJtype g f (erase t) \<Longrightarrow> HasFJtype g (ExpMethodInvoc e m f) (erase rt)"
| "HasFJtype g e (TNom (TInterface i)) \<Longrightarrow> m_type_i m i ps t rt \<Longrightarrow> HasFJtype g f (erase t) \<Longrightarrow> HasFJtype g (ExpMethodInvoc e m f) (erase rt)"
| "HasFJtype g e (TNom (TClass c)) \<Longrightarrow> Reffields c fs \<Longrightarrow> i<length fs \<Longrightarrow> HasFJtype g (ExpFieldAccess e (field_name (fs!i))) (erase (field_type (fs!i)))"
| "Reffields c fs \<Longrightarrow> list_all2 (HasFJtype g) es (map erase (map field_type fs)) \<Longrightarrow> HasFJtype g (ExpNew c es) (TNom (TClass c))"
| "HasFJtype g ex b \<Longrightarrow> finite nms \<Longrightarrow> (\<forall>y. y\<notin>nms \<longrightarrow> HasFJtype ((y,b)#g) (open_at 0 y e) b') \<Longrightarrow> HasFJtype g (ExpLet ex e) b'"
| "HasFJtype g e s \<Longrightarrow> FJSubtype s t \<Longrightarrow> HasFJtype g e t"
inductive PIsBool where "PIsBool g PEmpty" | "HasFJtype g p TBool \<Longrightarrow> PIsBool g ps \<Longrightarrow> PIsBool g (PCons p ps)"
inductive WFtype where "WFtype g (TRefn b PEmpty)"
| "WFtype g (TRefn b PEmpty) \<Longrightarrow> ps\<noteq>PEmpty \<Longrightarrow> finite nms \<Longrightarrow> (\<forall>y. y\<notin>nms \<longrightarrow> PIsBool ((y,b)#erase_env g) (openP_at 0 y ps)) \<Longrightarrow> WFtype g (TRefn b ps)"
inductive Hastype :: "env \<Rightarrow> expr \<Rightarrow> rtype \<Rightarrow> bool" where
  TBC: "Hastype g (Bc b) (tybc b)" | TIC: "Hastype g (Ic i) (tyic i)"
| TUnOP: "Hastype g e t \<Longrightarrow> Subtype g t (intype opn) \<Longrightarrow> isLC_at 0 e \<Longrightarrow> Hastype g (ExpUnOp opn e) (tsubBV e (ty_un opn))"
| TBinOP: "Hastype g e t \<Longrightarrow> Subtype g t (fst (intype2 opn)) \<Longrightarrow> Hastype g f u \<Longrightarrow> Subtype g u (tsubBV e (snd (intype2 opn))) \<Longrightarrow> isLC_at 0 e \<Longrightarrow> isLC_at 0 f \<Longrightarrow> Hastype g (ExpBinOp opn e f) (tsubBV_at 1 e (tsubBV f (ty_bin opn)))"
| TVar: "(x,t)\<in>set g \<Longrightarrow> WFtype g t \<Longrightarrow> Hastype g (FV x) (self_type t (FV x))"
| TInvok: "Hastype g e (TRefn (TNom (TClass c)) qs) \<Longrightarrow> m_type m c ps t rt \<Longrightarrow> Subtype g (TRefn (TNom (TClass c)) qs) (TRefn (TNom (TClass c)) ps) \<Longrightarrow> Hastype g f t' \<Longrightarrow> Subtype g t' (tsubBV e t) \<Longrightarrow> isLC_at 0 f \<Longrightarrow> isLC_at 0 e \<Longrightarrow> Hastype g (ExpMethodInvoc e m f) (self_type (tsubBV_at 1 e (tsubBV f rt)) (ExpMethodInvoc e m f))"
| TInvokI: "Hastype g e (TRefn (TNom (TInterface c)) qs) \<Longrightarrow> m_type_i m c ps t rt \<Longrightarrow> Subtype g (TRefn (TNom (TInterface c)) qs) (TRefn (TNom (TInterface c)) ps) \<Longrightarrow> Hastype g f t' \<Longrightarrow> Subtype g t' (tsubBV e t) \<Longrightarrow> isLC_at 0 f \<Longrightarrow> isLC_at 0 e \<Longrightarrow> Hastype g (ExpMethodInvoc e m f) (self_type (tsubBV_at 1 e (tsubBV f rt)) (ExpMethodInvoc e m f))"
| TField: "isLC_at 0 e \<Longrightarrow> Hastype g e (TRefn (TNom (TClass c)) ps) \<Longrightarrow> Reffields c fs \<Longrightarrow> i<length fs \<Longrightarrow> f=field_name (fs!i) \<Longrightarrow> Hastype g (ExpFieldAccess e f) (self_type (tsubBV e (field_type (fs!i))) (ExpFieldAccess e f))"
| TNew: "(\<forall>e\<in>set es. isLC_at 0 e) \<Longrightarrow> Reffields c fs \<Longrightarrow> list_all2 (Hastype g) es ts \<Longrightarrow> list_all2 (Subtype g) ts (map (tsubBV (ExpNew c es)) (map field_type fs)) \<Longrightarrow> Hastype g (ExpNew c es) (self_type (TRefn (TNom (TClass c)) PEmpty) (ExpNew c es))"
| TLet: "WFtype g b' \<Longrightarrow> Hastype g ex b \<Longrightarrow> finite nms \<Longrightarrow> (\<forall>y. y\<notin>nms \<longrightarrow> Hastype ((y,b)#g) (open_at 0 y e) (openT_at 0 y b')) \<Longrightarrow> Hastype g (ExpLet ex e) (self_type b' (ExpLet ex e))"
| TSub: "Hastype g e s \<Longrightarrow> WFtype g t \<Longrightarrow> Subtype g s t \<Longrightarrow> Hastype g e t"
end
end
