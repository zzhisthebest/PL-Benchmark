theory Task
  imports RFJ_Typing
begin
context rfj_tables
begin
definition wf_under where "wf_under c s = (\<forall>y. WFtype [(y,c)] (openT_at 0 y s))"
definition wf_under2 where "wf_under2 c a s = (\<forall>y z. y\<noteq>z \<longrightarrow> WFtype [(z,openT_at 0 y a),(y,c)] (openT_at 1 y (openT_at 0 z s)))"
definition subtype_under where "subtype_under c s t=(\<forall>y. Subtype [(y,c)] (openT_at 0 y s) (openT_at 0 y t))"
definition subtype_under2 where "subtype_under2 c a s t=(\<forall>y z. y\<noteq>z \<longrightarrow> Subtype [(z,openT_at 0 y a),(y,c)] (openT_at 1 y (openT_at 0 z s)) (openT_at 1 y (openT_at 0 z t)))"
definition overrides where "overrides m c d ps a r = (\<forall>s t qs. m_type m d qs s t \<longrightarrow>
 Subtype [] (TRefn (TNom (TClass c)) qs) (TRefn (TNom (TClass c)) ps) \<and> subtype_under (TRefn (TNom (TClass c)) qs) s a \<and> subtype_under2 (TRefn (TNom (TClass c)) qs) s r t)"
definition implements where "implements c m rt ps t = (\<exists>s u qs. m_type m c qs s u \<and>
 Subtype [] (TRefn (TNom (TClass c)) ps) (TRefn (TNom (TClass c)) qs) \<and> subtype_under (TRefn (TNom (TClass c)) ps) t s \<and> subtype_under2 (TRefn (TNom (TClass c)) ps) t u rt)"
inductive MType_OK where
 "lookup_ref class_name c ct=Some (RefCDecl c d is fs k ms) \<Longrightarrow>
  lookup_ref method_name m ms=Some (MDefn (MDecl rt m ps t) e) \<Longrightarrow> overrides m c d ps t rt \<Longrightarrow>
  a=TRefn (TNom (TClass c)) ps \<Longrightarrow> WFtype [] a \<Longrightarrow> wf_under a t \<Longrightarrow> wf_under2 a t rt \<Longrightarrow>
  (\<forall>y z. y\<noteq>z \<longrightarrow> Hastype [(z,openT_at 0 y t),(y,a)] (open_at 1 y (open_at 0 z e)) (openT_at 1 y (openT_at 0 z rt))) \<Longrightarrow>
  fv e={} \<Longrightarrow> free_ty t={} \<Longrightarrow> free_ty rt={} \<Longrightarrow> MType_OK c (MDefn (MDecl rt m ps t) e)"
inductive FType_OK where
 "free_ty t={} \<Longrightarrow> wf_under (TRefn (TNom (TClass c)) PEmpty) t \<Longrightarrow> FType_OK c (RefFDecl t f)"
inductive Class_implemented where
 "lookup_ref interface_name i it=Some (RefIDecl i ms) \<Longrightarrow>
  (\<forall>m rt ps t. lookup_ref decl_name m ms=Some (MDecl rt m ps t) \<longrightarrow> implements c m rt ps t) \<Longrightarrow> Class_implemented c i"
inductive CType_OK where
 "k=KDecl c (fs@gs) (map field_name gs) (map (\<lambda>f. Assgnmt (ExpFieldAccess (BV 0) f) (FV f)) (map field_name fs)) \<Longrightarrow>
  Reffields d gs \<Longrightarrow> distinct (map field_name (gs@fs)) \<Longrightarrow> (\<forall>m\<in>set ms. MType_OK c m) \<Longrightarrow> (\<forall>f\<in>set fs. FType_OK c f) \<Longrightarrow>
  lookup_ref class_name c ct=Some (RefCDecl c d is fs k ms) \<Longrightarrow> (\<forall>i\<in>set is. Class_implemented c i) \<Longrightarrow> CType_OK (RefCDecl c d is fs k ms)"
inductive MType_OK_I where
 "a=TRefn (TNom (TInterface i)) ps \<Longrightarrow> WFtype [] a \<Longrightarrow> wf_under a t \<Longrightarrow> wf_under2 a t rt \<Longrightarrow> free_ty t={} \<Longrightarrow> free_ty rt={} \<Longrightarrow> MType_OK_I i (MDecl rt m ps t)"
inductive IType_OK where
 "(\<forall>m\<in>set ms. MType_OK_I i m) \<Longrightarrow> lookup_ref interface_name i it=Some (RefIDecl i ms) \<Longrightarrow> IType_OK (RefIDecl i ms)"
fun csubst where "csubst [] e=e" | "csubst ((x,v)#th) e=csubst th (subFV x v e)"
definition LEntails where "LEntails g ps=(\<forall>th. DenotesEnv g th \<longrightarrow> PEvalsTrue (cpsubst th ps))"
inductive WFEnv where "WFEnv []" | "WFEnv g \<Longrightarrow> x\<notin>fst ` set g \<Longrightarrow> WFtype g t \<Longrightarrow> WFEnv ((x,t)#g)"
definition Terminating where "Terminating g e = (\<forall>th. DenotesEnv g th \<longrightarrow> (\<exists>v. EvalsTo (csubst th e) v \<and> isValue v))"
end
locale sane_rfj = rfj_tables +
 assumes cok: "\<And>c d is fs k ms. lookup_ref class_name c ct=Some (RefCDecl c d is fs k ms) \<Longrightarrow> CType_OK (RefCDecl c d is fs k ms)"
 and obj_notin_dom: "lookup_ref class_name object_id ct=None"
 and iok: "\<And>i ims. lookup_ref interface_name i it=Some (RefIDecl i ims) \<Longrightarrow> IType_OK (RefIDecl i ims)"
begin
theorem logical_soundness:
  "\<forall>(e::expr) (e'::expr) (t::rtype) g b ps. Hastype g e (TRefn b ps) \<longrightarrow> WFEnv g \<longrightarrow> Terminating g e \<longrightarrow> LEntails g (psubBV e ps)" 
  sorry
end
end
