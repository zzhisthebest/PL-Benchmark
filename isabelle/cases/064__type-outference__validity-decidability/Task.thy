(* Adapted from the Rocq formalization by Ross Tate, copyright 2025.
   Licensed under the Apache License, Version 2.0:
   https://www.apache.org/licenses/LICENSE-2.0 *)
theory Task
  imports Outference
begin
(* Witness type slot: choose a HOL carrier for the models constructed by
   the positive branch. Unit is only the editable starter, not a bound. *)
type_synonym ('i,'m,'p,'a) positive_carrier = unit

(* Computational fields only. Domain-specific equality tests correspond to
   decidable equality from the Rocq Finite instances. *)
definition outference_test ::
  "'i list \<Rightarrow> ('i \<Rightarrow> 'p list) \<Rightarrow> ('m \<Rightarrow> 'a list) \<Rightarrow>
   ('i \<Rightarrow> 'i \<Rightarrow> bool) \<Rightarrow> ('i \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool) \<Rightarrow>
   ('m \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('m \<Rightarrow> bpath) \<Rightarrow>
   ('i \<Rightarrow> 'p \<Rightarrow> polarity) \<Rightarrow> ('i \<Rightarrow> 'm btree) \<Rightarrow>
   ('i \<Rightarrow> 'm \<Rightarrow> ('a,('i,'p) utype) msig) \<Rightarrow>
   ('i,'m,'a) expression \<Rightarrow> ('i,'p) utype \<Rightarrow> nat \<Rightarrow> bool option" where
  "outference_test ii pp aa ei ep ea path var tree sig e t fuel = None"
export_code outference_test checking SML

context outference
begin
definition program_valid_on :: "'s itself \<Rightarrow> ('i,'m,'a) expression \<Rightarrow> ('i,'p) utype \<Rightarrow> bool" where
 "program_valid_on _ e t = (hierarchy_valid \<and> (\<exists>S :: ('i,'p,'s) type_space.
   type_space_ok S \<and> consistent S \<and> check_expression S [] e (tsubst (stany S) (stinterface S) (\<lambda>p. undefined) t)))"
theorem programv_decider:
  fixes witness_space :: "'s itself"
  assumes "hierarchy_wf" and "set interface_list = interfaces" and "distinct interface_list"
    and "\<forall>i\<in>interfaces. set (params i) = iparam i \<and> distinct (params i)"
    and "\<forall>m\<in>methods. set (inputs m) = minput m \<and> distinct (inputs m)"
    and "\<And>i j. i \<in> interfaces \<Longrightarrow> j \<in> interfaces \<Longrightarrow> ei i j = (i=j)"
    and "\<And>i p q. i \<in> interfaces \<Longrightarrow> p \<in> iparam i \<Longrightarrow> q \<in> iparam i \<Longrightarrow> ep i p q = (p=q)"
    and "\<And>m a b. m \<in> methods \<Longrightarrow> a \<in> minput m \<Longrightarrow> b \<in> minput m \<Longrightarrow> ea m a b = (a=b)"
    and "expr_wf [] e" and "ut_wf {} t"
  defines "run \<equiv> outference_test interface_list params inputs ei ep ea scpath variance imethods usig e t"
  shows "(\<exists>k b. run k = Some b) \<and>
    (\<forall>k. run k = Some True \<longrightarrow> program_valid_on TYPE(('i,'m,'p,'a) positive_carrier) e t) \<and>
    (\<forall>k. run k = Some False \<longrightarrow> \<not> program_valid_on witness_space e t)"
  sorry
end
end
