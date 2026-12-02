(* Adapted from the Rocq formalization by Ross Tate, copyright 2025.
   Licensed under the Apache License, Version 2.0:
   https://www.apache.org/licenses/LICENSE-2.0 *)
theory Outference
  imports Main
begin
datatype polarity = Negative | Positive
fun times_sign where "times_sign Positive p=p" | "times_sign Negative Positive=Negative" | "times_sign Negative Negative=Positive"
fun signed_rel where "signed_rel r Negative x y=r y x" | "signed_rel r Positive x y=r x y"
datatype bpath = BEnd | BFirst bpath | BSecond bpath
datatype 'm btree = BEmpty | BNode "'m option" "'m btree" "'m btree"
fun key_at where "key_at BEmpty p=None" | "key_at (BNode h l r) BEnd=h" | "key_at (BNode h l r) (BFirst p)=key_at l p" | "key_at (BNode h l r) (BSecond p)=key_at r p"
datatype ('i,'m,'a) expression = EInput nat 'a | EInvoke "('i,'m,'a) expression" 'm "'a \<Rightarrow> ('i,'m,'a) expression option" | EObject 'i "'m btree" "'m \<Rightarrow> ('i,'m,'a) expression option"
datatype ('i,'p) utype = UVar 'p | UAny | UInterface 'i "'p \<Rightarrow> ('i,'p) utype option"
type_synonym ('a,'t) msig = "('a \<Rightarrow> 't option) \<times> 't"
locale outference =
 fixes interfaces :: "'i set" and methods :: "'m set" and scpath :: "'m \<Rightarrow> bpath"
   and iparam :: "'i \<Rightarrow> 'p set" and minput :: "'m \<Rightarrow> 'a set"
   and variance :: "'i \<Rightarrow> 'p \<Rightarrow> polarity" and imethods :: "'i \<Rightarrow> 'm btree"
   and usig :: "'i \<Rightarrow> 'm \<Rightarrow> ('a,('i,'p) utype) msig"
 assumes path_inj: "inj_on scpath methods"
begin
definition tree_ok where "tree_ok tr = (\<forall>p m. key_at tr p=Some m \<longrightarrow> m\<in>methods \<and> scpath m=p)"
definition members where "members tr = {m\<in>methods. key_at tr (scpath m)\<noteq>None}"
inductive expr_wf :: "'a set list \<Rightarrow> ('i,'m,'a) expression \<Rightarrow> bool" where
 "n<length g \<Longrightarrow> x\<in>g!n \<Longrightarrow> expr_wf g (EInput n x)"
| "expr_wf g e \<Longrightarrow> m\<in>methods \<Longrightarrow> dom args=minput m \<Longrightarrow> (\<forall>x\<in>minput m. expr_wf g (the (args x))) \<Longrightarrow> expr_wf g (EInvoke e m args)"
| "i\<in>interfaces \<Longrightarrow> tree_ok tr \<Longrightarrow> dom bs=members tr \<Longrightarrow> (\<forall>m\<in>members tr. expr_wf (minput m#g) (the (bs m))) \<Longrightarrow> expr_wf g (EObject i tr bs)"
inductive ut_wf :: "'p set \<Rightarrow> ('i,'p) utype \<Rightarrow> bool" where
 "p\<in>ps \<Longrightarrow> ut_wf ps (UVar p)" | "ut_wf ps UAny"
| "i\<in>interfaces \<Longrightarrow> dom args=iparam i \<Longrightarrow> (\<forall>p\<in>iparam i. ut_wf ps (the (args p))) \<Longrightarrow> ut_wf ps (UInterface i args)"
definition hierarchy_wf where "hierarchy_wf = (\<forall>i\<in>interfaces. tree_ok (imethods i) \<and>
 (\<forall>m\<in>members (imethods i). dom (fst (usig i m))=minput m \<and>
 (\<forall>a\<in>minput m. ut_wf (iparam i) (the (fst (usig i m) a))) \<and> ut_wf (iparam i) (snd (usig i m))))"
inductive user_variance where
 "user_variance v (UVar p) (v p)" | "user_variance v UAny sign"
| "(\<forall>p\<in>iparam i. user_variance v (the (args p)) (times_sign sign (variance i p))) \<Longrightarrow> user_variance v (UInterface i args) sign"
definition hierarchy_valid where "hierarchy_valid = (\<forall>i\<in>interfaces. \<forall>m\<in>members (imethods i).
 (\<forall>a\<in>minput m. user_variance (variance i) (the (fst (usig i m) a)) Negative) \<and> user_variance (variance i) (snd (usig i m)) Positive)"
end
primrec tsubst :: "'t \<Rightarrow> ('i \<Rightarrow> ('p \<Rightarrow> 't option) \<Rightarrow> 't) \<Rightarrow> ('p \<Rightarrow> 't) \<Rightarrow> ('i,'p) utype \<Rightarrow> 't" where
 "tsubst topval con rho (UVar p)=rho p"
| "tsubst topval con rho UAny=topval"
| "tsubst topval con rho (UInterface i args)=con i (\<lambda>x. map_option (tsubst topval con rho) (args x))"
record ('i,'p,'t) type_space =
  carrier :: "'t set"
  stany :: 't
  stinterface :: "'i \<Rightarrow> ('p \<Rightarrow> 't option) \<Rightarrow> 't"
  subt :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  unreachable :: "'t \<Rightarrow> bool"
context outference
begin
definition family where "family keys vals f = (dom f=keys \<and> (\<forall>x\<in>keys. the (f x)\<in>vals))"
definition type_space_ok where "type_space_ok S = (stany S\<in>carrier S \<and>
 (\<forall>i\<in>interfaces. \<forall>f. family (iparam i) (carrier S) f \<longrightarrow> stinterface S i f\<in>carrier S) \<and>
 (\<forall>x\<in>carrier S. subt S x x) \<and> (\<forall>x\<in>carrier S. \<forall>y\<in>carrier S. \<forall>z\<in>carrier S. subt S x y \<and> subt S y z \<longrightarrow> subt S x z) \<and>
 (\<forall>i\<in>interfaces. \<forall>f g. family (iparam i) (carrier S) f \<and> family (iparam i) (carrier S) g \<and>
  (\<forall>p\<in>iparam i. signed_rel (subt S) (variance i p) (the (f p)) (the (g p))) \<longrightarrow> subt S (stinterface S i f) (stinterface S i g)) \<and>
 (\<forall>i\<in>interfaces. \<forall>f. family (iparam i) (carrier S) f \<longrightarrow> subt S (stinterface S i f) (stany S)) \<and>
 (\<forall>x\<in>carrier S. \<forall>y\<in>carrier S. subt S x y \<and> unreachable S y \<longrightarrow> unreachable S x))"
definition consistent where "consistent S = (
 (\<forall>i\<in>interfaces. \<forall>j\<in>interfaces. \<forall>f g. family (iparam i) (carrier S) f \<and> family (iparam j) (carrier S) g \<and>
 subt S (stinterface S i f) (stinterface S j g) \<longrightarrow> i=j \<and> (\<forall>p\<in>iparam i. signed_rel (subt S) (variance i p) (the (f p)) (the (g p)))) \<and>
 \<not> unreachable S (stany S) \<and>
 (\<forall>i\<in>interfaces. \<forall>f. family (iparam i) (carrier S) f \<longrightarrow> \<not> subt S (stany S) (stinterface S i f) \<and> \<not> unreachable S (stinterface S i f)))"
abbreviation interpret_ty where "interpret_ty S f \<equiv> tsubst (stany S) (stinterface S) (\<lambda>p. the (f p))"
definition mssubst where "mssubst S f sig = ((\<lambda>a. map_option (interpret_ty S f) (fst sig a)),interpret_ty S f (snd sig))"
definition sig_ok where "sig_ok S m sig = (family (minput m) (carrier S) (fst sig) \<and> snd sig\<in>carrier S)"
definition sub_signature where "sub_signature S m a b = ((\<forall>x\<in>minput m. subt S (the (fst b x)) (the (fst a x))) \<and> subt S (snd a) (snd b))"
definition sub_body where "sub_body S tr sigs i f = (members (imethods i) \<subseteq> members tr \<and>
 (\<forall>m\<in>members (imethods i). sub_signature S m (sigs m) (mssubst S f (usig i m))))"
inductive check_method where
 "t\<in>carrier S \<Longrightarrow> m\<in>methods \<Longrightarrow> sig_ok S m sig \<Longrightarrow> unreachable S t \<Longrightarrow> check_method S m t sig"
| "i\<in>interfaces \<Longrightarrow> family (iparam i) (carrier S) f \<Longrightarrow> m\<in>members (imethods i) \<Longrightarrow> check_method S m (stinterface S i f) (mssubst S f (usig i m))"
inductive check_expression where
 "check_expression S g e t \<Longrightarrow> u\<in>carrier S \<Longrightarrow> subt S t u \<Longrightarrow> check_expression S g e u"
| "n<length g \<Longrightarrow> (g!n) x=Some t \<Longrightarrow> check_expression S g (EInput n x) t"
| "check_method S m t sig \<Longrightarrow> check_expression S g e t \<Longrightarrow> dom args=minput m \<Longrightarrow> (\<forall>a\<in>minput m. check_expression S g (the (args a)) (the (fst sig a))) \<Longrightarrow> check_expression S g (EInvoke e m args) (snd sig)"
| "i\<in>interfaces \<Longrightarrow> tree_ok tr \<Longrightarrow> dom bs=members tr \<Longrightarrow> family (iparam i) (carrier S) f \<Longrightarrow>
 (\<forall>m\<in>members tr. sig_ok S m (sigs m)) \<Longrightarrow> sub_body S tr sigs i f \<Longrightarrow>
 (\<forall>m\<in>members tr. check_expression S (fst (sigs m)#g) (the (bs m)) (snd (sigs m))) \<Longrightarrow> check_expression S g (EObject i tr bs) (stinterface S i f)"
end
end
