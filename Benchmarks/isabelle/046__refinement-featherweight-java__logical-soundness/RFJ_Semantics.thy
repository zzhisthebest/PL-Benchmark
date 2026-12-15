theory RFJ_Semantics
  imports RFJ_Syntax
begin
fun veq where
 "veq (Ic n) (Ic m)=(n=m)"
| "veq (Bc a) (Bc b)=(a=b)"
| "veq (ExpNew c es) (ExpNew d fs)=(c=d \<and> list_all2 veq es fs)"
| "veq e f=False"
inductive compat2 where "compat2 BAnd (Bc b) (Bc c)" | "compat2 BOr (Bc b) (Bc c)" | "isValue v \<Longrightarrow> isValue w \<Longrightarrow> compat2 BEq v w"
fun bdelta where "bdelta BAnd (Bc x) (Bc y)=Bc (x \<and> y)" | "bdelta BOr (Bc x) (Bc y)=Bc (x \<or> y)" | "bdelta BEq x y=Bc (veq x y)" | "bdelta opn x y=undefined"
context rfj_tables
begin
inductive Reffields where
 "Reffields object_id []"
| "lookup_ref class_name c ct=Some (RefCDecl c d is fs k ms) \<Longrightarrow> Reffields d gs \<Longrightarrow> distinct (map field_name (gs@fs)) \<Longrightarrow> Reffields c (gs@fs)"
inductive m_type where
 "lookup_ref class_name c ct=Some (RefCDecl c d is fs k ms) \<Longrightarrow> lookup_ref method_name m ms=Some (MDefn (MDecl rt m ps t) e) \<Longrightarrow> m_type m c ps t rt"
| "lookup_ref class_name c ct=Some (RefCDecl c d is fs k ms) \<Longrightarrow> lookup_ref method_name m ms=None \<Longrightarrow> m_type m d ps t rt \<Longrightarrow> m_type m c ps t rt"
inductive m_type_i where
 "lookup_ref interface_name i it=Some (RefIDecl i ms) \<Longrightarrow> lookup_ref decl_name m ms=Some (MDecl rt m ps t) \<Longrightarrow> m_type_i m i ps t rt"
inductive m_body where
 "lookup_ref class_name c ct=Some (RefCDecl c d is fs k ms) \<Longrightarrow> lookup_ref method_name m ms=Some (MDefn (MDecl rt m ps t) e) \<Longrightarrow> m_body m c e"
| "lookup_ref class_name c ct=Some (RefCDecl c d is fs k ms) \<Longrightarrow> lookup_ref method_name m ms=None \<Longrightarrow> m_body m d e \<Longrightarrow> m_body m c e"
inductive Step where
 "Step e e' \<Longrightarrow> Step (ExpUnOp opn e) (ExpUnOp opn e')"
| "Step (ExpUnOp UNot (Bc b)) (Bc (\<not>b))"
| "Step e e' \<Longrightarrow> Step (ExpBinOp opn e f) (ExpBinOp opn e' f)"
| "isValue v \<Longrightarrow> Step e e' \<Longrightarrow> Step (ExpBinOp opn v e) (ExpBinOp opn v e')"
| "compat2 opn v w \<Longrightarrow> isValue v \<Longrightarrow> isValue w \<Longrightarrow> Step (ExpBinOp opn v w) (bdelta opn v w)"
| "Step e e' \<Longrightarrow> Step (ExpMethodInvoc e m f) (ExpMethodInvoc e' m f)"
| "isValue v \<Longrightarrow> Step e e' \<Longrightarrow> Step (ExpMethodInvoc v m e) (ExpMethodInvoc v m e')"
| "m_body m c e \<Longrightarrow> isValue v \<Longrightarrow> isValue (ExpNew c es) \<Longrightarrow> Step (ExpMethodInvoc (ExpNew c es) m v) (subBV_at 1 (ExpNew c es) (subBV v e))"
| "Reffields c fs \<Longrightarrow> i<length fs \<Longrightarrow> i<length es \<Longrightarrow> isValue (ExpNew c es) \<Longrightarrow> Step (ExpFieldAccess (ExpNew c es) (field_name (fs!i))) (es!i)"
| "Step e e' \<Longrightarrow> Step (ExpFieldAccess e f) (ExpFieldAccess e' f)"
| "i<length es \<Longrightarrow> i<length fs \<Longrightarrow> Step (es!i) (fs!i) \<Longrightarrow> (\<forall>j<length es. j\<noteq>i \<longrightarrow> es!j=fs!j) \<Longrightarrow> length es=length fs \<Longrightarrow> Step (ExpNew c es) (ExpNew c fs)"
| "Step e e' \<Longrightarrow> Step (ExpLet e f) (ExpLet e' f)"
| "isValue v \<Longrightarrow> Step (ExpLet v e) (subBV v e)"
inductive EvalsTo where "EvalsTo e e" | "Step e f \<Longrightarrow> EvalsTo f h \<Longrightarrow> EvalsTo e h"
inductive SubClass where
 "SubClass b b" | "SubClass b c \<Longrightarrow> SubClass c d \<Longrightarrow> SubClass b d"
| "lookup_ref class_name c ct=Some (RefCDecl c d is fs k ms) \<Longrightarrow> SubClass (TClass c) (TClass d)"
| "lookup_ref class_name c ct=Some (RefCDecl c d is fs k ms) \<Longrightarrow> i<length is \<Longrightarrow> SubClass (TClass c) (TInterface (is!i))"
inductive FJSubtype where "FJSubtype t TAny" | "FJSubtype TInt TInt" | "FJSubtype TBool TBool" | "SubClass c d \<Longrightarrow> FJSubtype (TNom c) (TNom d)"
end
end
