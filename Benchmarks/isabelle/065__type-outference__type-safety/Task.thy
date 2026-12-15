(* Adapted from the Rocq formalization by Ross Tate, copyright 2025.
   Licensed under the Apache License, Version 2.0:
   https://www.apache.org/licenses/LICENSE-2.0 *)
theory Task
  imports Outference
begin
fun lift_name where "lift_name f 0=0" | "lift_name f (Suc n)=Suc (f n)"
primrec rename_e :: "('i,'m,'a) expression \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> ('i,'m,'a) expression" where
 "rename_e (EInput n a) f=EInput (f n) a"
| "rename_e (EInvoke e m args) f=EInvoke (rename_e e f) m (\<lambda>x. map_option (\<lambda>z. rename_e z f) (args x))"
| "rename_e (EObject i tr bs) f=EObject i tr (\<lambda>m. map_option (\<lambda>z. rename_e z (lift_name f)) (bs m))"
fun lift_sub where "lift_sub s 0 a=EInput 0 a" | "lift_sub s (Suc n) a=rename_e (s n a) Suc"
primrec esubstitute :: "('i,'m,'a) expression \<Rightarrow> (nat \<Rightarrow> 'a \<Rightarrow> ('i,'m,'a) expression) \<Rightarrow> ('i,'m,'a) expression" where
 "esubstitute (EInput n a) s=s n a"
| "esubstitute (EInvoke e m args) s=EInvoke (esubstitute e s) m (\<lambda>a. map_option (\<lambda>z. esubstitute z s) (args a))"
| "esubstitute (EObject i tr bs) s=EObject i tr (\<lambda>m. map_option (\<lambda>z. esubstitute z (lift_sub s)) (bs m))"
fun invoke_sub where "invoke_sub args 0 a=the (args a)" | "invoke_sub args (Suc n) a=EInput n a"
inductive is_value where "is_value (EObject i tr bs)"
context outference
begin
inductive steps_to where
 "steps_to e e' \<Longrightarrow> steps_to (EInvoke e m args) (EInvoke e' m args)"
| "m\<in>members tr \<Longrightarrow> bs m=Some body \<Longrightarrow> steps_to (EInvoke (EObject i tr bs) m args) (esubstitute body (invoke_sub args))"
theorem safety:
 assumes "hierarchy_wf" and "type_space_ok S" and "expr_wf [] e" and "t\<in>carrier S"
     and "hierarchy_valid" and "consistent S" and "check_expression S [] e t"
 shows "(is_value e \<or> (\<exists>e'. steps_to e e')) \<and> (\<forall>e'. steps_to e e' \<longrightarrow> check_expression S [] e' t)"
 sorry
end
end
