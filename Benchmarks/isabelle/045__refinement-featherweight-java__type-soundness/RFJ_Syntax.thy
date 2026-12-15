theory RFJ_Syntax
  imports Main
begin
datatype nomtype = TClass nat | TInterface nat
datatype fjtype = TAny | TBool | TInt | TNom nomtype
datatype unop = UNot
datatype binop = BAnd | BOr | BEq
datatype expr = Bc bool | Ic int | BV nat | FV nat | ExpUnOp unop expr | ExpBinOp binop expr expr | ExpFieldAccess expr nat | ExpMethodInvoc expr nat expr | ExpNew nat "expr list" | ExpLet expr expr
datatype preds = PEmpty | PCons expr preds
datatype rtype = TRefn fjtype preds
fun erase where "erase (TRefn b ps)=b"
fun isValue where "isValue (Bc b)=True" | "isValue (Ic n)=True" | "isValue (ExpNew c es)=(\<forall>e\<in>set es. isValue e)" | "isValue e=False"
fun isLC_at :: "nat \<Rightarrow> expr \<Rightarrow> bool" where
"isLC_at j (Bc b) = True"
| "isLC_at j (Ic n) = True"
| "isLC_at j (BV i) = (i<j)"
| "isLC_at j (FV x) = True"
| "isLC_at j (ExpUnOp opn e) = isLC_at j e"
| "isLC_at j (ExpBinOp opn e f) = (isLC_at j e \<and> isLC_at j f)"
| "isLC_at j (ExpFieldAccess e k) = isLC_at j e"
| "isLC_at j (ExpMethodInvoc e m f) = (isLC_at j e \<and> isLC_at j f)"
| "isLC_at j (ExpNew c es) = (\<forall>z\<in>set es. isLC_at j z)"
| "isLC_at j (ExpLet e f) = (isLC_at j e \<and> isLC_at (Suc j) f)"
fun fv :: "expr \<Rightarrow> nat set" where
"fv  (Bc b) = {}"
| "fv  (Ic n) = {}"
| "fv  (BV i) = {}"
| "fv  (FV x) = {x}"
| "fv  (ExpUnOp opn e) = fv e"
| "fv  (ExpBinOp opn e f) = fv e \<union> fv f"
| "fv  (ExpFieldAccess e k) = fv e"
| "fv  (ExpMethodInvoc e m f) = fv e \<union> fv f"
| "fv  (ExpNew c es) = (\<Union>z\<in>set es. fv z)"
| "fv  (ExpLet e f) = fv e \<union> fv f"
fun subFV :: "nat \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> expr" where
"subFV j u (Bc b) = Bc b"
| "subFV j u (Ic n) = Ic n"
| "subFV j u (BV i) = BV i"
| "subFV j u (FV x) = (if x=j then u else FV x)"
| "subFV j u (ExpUnOp opn e) = ExpUnOp opn (subFV j u e)"
| "subFV j u (ExpBinOp opn e f) = ExpBinOp opn (subFV j u e) (subFV j u f)"
| "subFV j u (ExpFieldAccess e k) = ExpFieldAccess (subFV j u e) k"
| "subFV j u (ExpMethodInvoc e m f) = ExpMethodInvoc (subFV j u e) m (subFV j u f)"
| "subFV j u (ExpNew c es) = ExpNew c (map (subFV j u) es)"
| "subFV j u (ExpLet e f) = ExpLet (subFV j u e) (subFV j u f)"
fun subBV_at :: "nat \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> expr" where
"subBV_at j u (Bc b) = Bc b"
| "subBV_at j u (Ic n) = Ic n"
| "subBV_at j u (BV i) = (if i=j then u else BV i)"
| "subBV_at j u (FV x) = FV x"
| "subBV_at j u (ExpUnOp opn e) = ExpUnOp opn (subBV_at j u e)"
| "subBV_at j u (ExpBinOp opn e f) = ExpBinOp opn (subBV_at j u e) (subBV_at j u f)"
| "subBV_at j u (ExpFieldAccess e k) = ExpFieldAccess (subBV_at j u e) k"
| "subBV_at j u (ExpMethodInvoc e m f) = ExpMethodInvoc (subBV_at j u e) m (subBV_at j u f)"
| "subBV_at j u (ExpNew c es) = ExpNew c (map (subBV_at j u) es)"
| "subBV_at j u (ExpLet e f) = ExpLet (subBV_at j u e) (subBV_at (Suc j) u f)"
fun open_at :: "nat \<Rightarrow> nat \<Rightarrow> expr \<Rightarrow> expr" where
"open_at j y (Bc b) = Bc b"
| "open_at j y (Ic n) = Ic n"
| "open_at j y (BV i) = (if i=j then FV y else BV i)"
| "open_at j y (FV x) = FV x"
| "open_at j y (ExpUnOp opn e) = ExpUnOp opn (open_at j y e)"
| "open_at j y (ExpBinOp opn e f) = ExpBinOp opn (open_at j y e) (open_at j y f)"
| "open_at j y (ExpFieldAccess e k) = ExpFieldAccess (open_at j y e) k"
| "open_at j y (ExpMethodInvoc e m f) = ExpMethodInvoc (open_at j y e) m (open_at j y f)"
| "open_at j y (ExpNew c es) = ExpNew c (map (open_at j y) es)"
| "open_at j y (ExpLet e f) = ExpLet (open_at j y e) (open_at (Suc j) y f)"
fun psubFV where "psubFV x v PEmpty=PEmpty" | "psubFV x v (PCons e ps)=PCons (subFV x v e) (psubFV x v ps)"
fun tsubFV where "tsubFV x v (TRefn b ps)=TRefn b (psubFV x v ps)"
fun psubBV_at where "psubBV_at j v PEmpty=PEmpty" | "psubBV_at j v (PCons e ps)=PCons (subBV_at j v e) (psubBV_at j v ps)"
fun tsubBV_at where "tsubBV_at j v (TRefn b ps)=TRefn b (psubBV_at (Suc j) v ps)"
fun openP_at where "openP_at j y PEmpty=PEmpty" | "openP_at j y (PCons e ps)=PCons (open_at j y e) (openP_at j y ps)"
fun openT_at where "openT_at j y (TRefn b ps)=TRefn b (openP_at (Suc j) y ps)"
fun fvP where "fvP PEmpty={}" | "fvP (PCons e ps)=fv e \<union> fvP ps"
fun free_ty where "free_ty (TRefn b ps)=fvP ps"
abbreviation subBV where "subBV \<equiv> subBV_at 0"
abbreviation tsubBV where "tsubBV \<equiv> tsubBV_at 0"
abbreviation psubBV where "psubBV \<equiv> psubBV_at 0"
fun self_type where "self_type (TRefn b ps) e=TRefn b (PCons (ExpBinOp BEq e (BV 0)) ps)"
type_synonym env = "(nat \<times> rtype) list"
type_synonym fjenv = "(nat \<times> fjtype) list"
abbreviation erase_env where "erase_env g \<equiv> map (map_prod id erase) g"
datatype field = RefFDecl (field_type:rtype) (field_name:nat)
datatype assignment = Assgnmt expr expr
datatype ctor = KDecl nat "field list" "nat list" "assignment list"
datatype mdecl = MDecl rtype (decl_name:nat) preds rtype
datatype mdef = MDefn mdecl expr
fun method_name where "method_name (MDefn m e)=decl_name m"
datatype cdecl = RefCDecl (class_name:nat) nat "nat list" "field list" ctor "mdef list"
datatype idecl = RefIDecl (interface_name:nat) "mdecl list"
fun lookup_ref where "lookup_ref f k []=None" | "lookup_ref f k (x#xs)=(if k=f x then Some x else lookup_ref f k xs)"
fun ct_entry where "ct_entry (RefCDecl c d is fs k ms)=(distinct (map field_name fs) \<and> distinct (map method_name ms))"
fun it_entry where "it_entry (RefIDecl i ms)=distinct (map decl_name ms)"
locale rfj_tables =
 fixes object_id :: nat and ct :: "cdecl list" and it :: "idecl list"
 assumes ct_entries: "c\<in>set ct \<Longrightarrow> ct_entry c" and it_entries: "i\<in>set it \<Longrightarrow> it_entry i"
end
