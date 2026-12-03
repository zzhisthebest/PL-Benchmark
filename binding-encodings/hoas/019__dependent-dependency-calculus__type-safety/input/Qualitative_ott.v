Require Import Metalib.Metatheory.

Require Export Metalib.LibLNgen.

Require Export Qual.grade_sig.

Require Export Qual.sort_sig.

Require Export Qual.Binder.

Definition tmvar : Set := var.

Definition grade : Set := grade.

Definition sort : Set := sort.

Definition econtext : Set := list ( atom * grade ).

Definition context : Set := list ( atom * (grade * tm) ).

Inductive lc_tm : tm -> Prop :=
 | lc_a_TyUnit :
     (lc_tm a_TyUnit)
 | lc_a_TmUnit :
     (lc_tm a_TmUnit)
 | lc_a_Pi : forall (psi:grade) (A:tm) (B:tm -> tm),
     Body B ->
     (lc_tm A) ->
      ( forall x , lc_tm  ( B (a_Var_f x) )  )  ->
     (lc_tm (a_Pi psi A B))
 | lc_a_Abs : forall (psi:grade) (A:tm) (a:tm -> tm),
     Body a ->
     (lc_tm A) ->
      ( forall x , lc_tm  ( a (a_Var_f x) )  )  ->
     (lc_tm (a_Abs psi A a))
 | lc_a_App : forall (a:tm) (psi:grade) (b:tm),
     (lc_tm a) ->
     (lc_tm b) ->
     (lc_tm (a_App a psi b))
 | lc_a_Type : forall (s:sort),
     (lc_tm (a_Type s))
 | lc_a_Var_f : forall (x:tmvar),
     (lc_tm (a_Var_f x))
 | lc_a_Sum : forall (A1 A2:tm),
     (lc_tm A1) ->
     (lc_tm A2) ->
     (lc_tm (a_Sum A1 A2))
 | lc_a_Inj1 : forall (a:tm),
     (lc_tm a) ->
     (lc_tm (a_Inj1 a))
 | lc_a_Inj2 : forall (a:tm),
     (lc_tm a) ->
     (lc_tm (a_Inj2 a))
 | lc_a_Case : forall (psi:grade) (a b1 b2:tm),
     (lc_tm a) ->
     (lc_tm b1) ->
     (lc_tm b2) ->
     (lc_tm (a_Case psi a b1 b2))
 | lc_a_WSigma : forall (psi:grade) (A:tm) (B:tm -> tm),
     Body B ->
     (lc_tm A) ->
      ( forall x , lc_tm  ( B (a_Var_f x) )  )  ->
     (lc_tm (a_WSigma psi A B))
 | lc_a_WPair : forall (a:tm) (psi:grade) (b:tm),
     (lc_tm a) ->
     (lc_tm b) ->
     (lc_tm (a_WPair a psi b))
 | lc_a_LetPair : forall (psi:grade) (a:tm) (b:tm -> tm),
     Body b ->
     (lc_tm a) ->
      ( forall x , lc_tm  ( b (a_Var_f x) )  )  ->
     (lc_tm (a_LetPair psi a b))
 | lc_a_SSigma : forall (psi:grade) (A:tm) (B:tm -> tm),
     Body B ->
     (lc_tm A) ->
      ( forall x , lc_tm  ( B (a_Var_f x) )  )  ->
     (lc_tm (a_SSigma psi A B))
 | lc_a_SPair : forall (a:tm) (psi:grade) (b:tm),
     (lc_tm a) ->
     (lc_tm b) ->
     (lc_tm (a_SPair a psi b))
 | lc_a_Proj1 : forall (psi:grade) (a:tm),
     (lc_tm a) ->
     (lc_tm (a_Proj1 psi a))
 | lc_a_Proj2 : forall (psi:grade) (a:tm),
     (lc_tm a) ->
     (lc_tm (a_Proj2 psi a)).

Local Open Scope grade_scope.

Definition labels : context -> econtext :=
  map (fun '(u , s) => u).

Definition meet_ctx_l (psi : grade) : context -> context :=
  map (fun '(g, A) => (psi + g, A)).

Inductive Step : tm -> tm -> Prop :=
 | S_AppCong : forall (a:tm) (psi:grade) (b a':tm),
     lc_tm b ->
     Step a a' ->
     Step (a_App a psi b) (a_App a' psi b)
 | S_Beta : forall (psi:grade) (A:tm) (a:tm -> tm) (b:tm),
     Body a ->
     lc_tm A ->
     lc_tm (a_Abs psi A a) ->
     lc_tm b ->
     Step (a_App  ( (a_Abs psi A a) )  psi b)  (a b )
 | S_CaseCong : forall (psi:grade) (a b1 b2 a':tm),
     lc_tm b1 ->
     lc_tm b2 ->
     Step a a' ->
     Step (a_Case psi a b1 b2) (a_Case psi a' b1 b2)
 | S_Case1Beta : forall (psi:grade) (a b1 b2:tm),
     lc_tm b2 ->
     lc_tm b1 ->
     lc_tm a ->
     Step (a_Case psi  ( (a_Inj1 a) )  b1 b2) (a_App b1 psi a)
 | S_Case2Beta : forall (psi:grade) (a b1 b2:tm),
     lc_tm b1 ->
     lc_tm b2 ->
     lc_tm a ->
     Step (a_Case psi  ( (a_Inj2 a) )  b1 b2) (a_App b2 psi a)
 | S_Proj1Cong : forall (psi:grade) (a a':tm),
     Step a a' ->
     Step (a_Proj1 psi a) (a_Proj1 psi a')
 | S_Proj2Cong : forall (psi:grade) (a a':tm),
     Step a a' ->
     Step (a_Proj2 psi a) (a_Proj2 psi a')
 | S_Proj1Beta : forall (psi:grade) (a1 a2:tm),
     lc_tm a2 ->
     lc_tm a1 ->
     Step (a_Proj1 psi (a_SPair a1 psi a2)) a1
 | S_Proj2Beta : forall (psi:grade) (a1 a2:tm),
     lc_tm a1 ->
     lc_tm a2 ->
     Step (a_Proj2 psi (a_SPair a1 psi a2)) a2
 | S_LetPairCong : forall (psi:grade) (a:tm) (b:tm -> tm) (a':tm),
     Body b ->
     lc_tm (a_LetPair psi a b) ->
     Step a a' ->
     Step (a_LetPair psi a b) (a_LetPair psi a' b)
 | S_LetPairBeta : forall (psi:grade) (a1:tm) (a2:tm) (b:tm -> tm),
     Body b ->
     lc_tm (a_LetPair psi (a_WPair a1 psi a2) b) ->
     lc_tm a1 ->
     lc_tm a2 ->
     Step (a_LetPair psi (a_WPair a1 psi a2) b) (a_App  (b a1 )   q_Bot  a2).

Inductive CGrade : econtext -> grade -> grade -> tm -> Prop :=
 | CG_Leq : forall (P:econtext) (phi phi0:grade) (a:tm),
      ( phi0  <=  phi )  ->
     Grade P phi a ->
     CGrade P phi phi0 a
 | CG_Nleq : forall (P:econtext) (phi phi0:grade) (a:tm),
     lc_tm a ->
      not (  (  ( phi0  <=  phi )  )  )  ->
      uniq  P  ->
     CGrade P phi phi0 a
with Grade : econtext -> grade -> tm -> Prop :=
 | G_Type : forall (P:econtext) (psi:grade) (s:sort),
      uniq  P  ->
     Grade P psi (a_Type s)
 | G_Var : forall (P:econtext) (psi:grade) (x:tmvar) (psi0:grade),
      uniq  P  ->
      ( psi0  <=  psi )  ->
      binds  x   psi0   P  ->
     Grade P psi (a_Var_f x)
 | G_Pi : forall (L:vars) (P:econtext) (psi psi0:grade) (A:tm) (B:tm -> tm),
     Body B ->
     Grade P psi A ->
      ( forall x , x \notin  L  -> Grade  (  ( x ~ psi )  ++ P )  psi  ( B (a_Var_f x) )  )  ->
     Grade P psi (a_Pi psi0 A B)
 | G_Abs : forall (L:vars) (P:econtext) (psi psi0:grade) (A:tm) (b:tm -> tm),
     Body b ->
      ( forall x , x \notin  L  -> Grade  (  ( x ~ psi0 )  ++ P )  psi  ( b (a_Var_f x) )  )  ->
     CGrade P psi  q_Top  A ->
     Grade P psi (a_Abs psi0 A b)
 | G_App : forall (P:econtext) (psi:grade) (b:tm) (psi0:grade) (a:tm),
     Grade P psi b ->
     CGrade P psi psi0 a ->
     Grade P psi (a_App b psi0 a)
 | G_WSigma : forall (L:vars) (P:econtext) (psi psi0:grade) (A:tm) (B:tm -> tm),
     Body B ->
     Grade P psi A ->
      ( forall x , x \notin  L  -> Grade  (  ( x ~ psi )  ++ P )  psi  ( B (a_Var_f x) )  )  ->
     Grade P psi (a_WSigma psi0 A B)
 | G_WPair : forall (P:econtext) (psi:grade) (a:tm) (psi0:grade) (b:tm),
     CGrade P psi psi0 a ->
     Grade P psi b ->
     Grade P psi (a_WPair a psi0 b)
 | G_LetPair : forall (L:vars) (P:econtext) (psi psi0:grade) (a:tm) (c:tm -> tm),
     Body c ->
     Grade P psi a ->
      ( forall x , x \notin  L  -> Grade  (  (  ( x ~ psi0 )  ++ P )  )  psi  ( c (a_Var_f x) )  )  ->
     Grade P psi (a_LetPair psi0 a c)
 | G_SSigma : forall (L:vars) (P:econtext) (psi psi0:grade) (A:tm) (B:tm -> tm),
     Body B ->
     Grade P psi A ->
      ( forall x , x \notin  L  -> Grade  (  ( x ~ psi )  ++ P )  psi  ( B (a_Var_f x) )  )  ->
     Grade P psi (a_SSigma psi0 A B)
 | G_SPair : forall (P:econtext) (psi:grade) (a:tm) (psi0:grade) (b:tm),
     CGrade P psi psi0 a ->
     Grade P psi b ->
     Grade P psi (a_SPair a psi0 b)
 | G_Proj1 : forall (P:econtext) (psi psi0:grade) (a:tm),
     Grade P psi a ->
      ( psi0  <=  psi )  ->
     Grade P psi (a_Proj1 psi0 a)
 | G_Proj2 : forall (P:econtext) (psi psi0:grade) (a:tm),
     Grade P psi a ->
     Grade P psi (a_Proj2 psi0 a)
 | G_Sum : forall (P:econtext) (psi:grade) (A B:tm),
     Grade P psi A ->
     Grade P psi B ->
     Grade P psi (a_Sum A B)
 | G_Inj1 : forall (P:econtext) (psi:grade) (a1:tm),
     Grade P psi a1 ->
     Grade P psi (a_Inj1 a1)
 | G_Inj2 : forall (P:econtext) (psi:grade) (a2:tm),
     Grade P psi a2 ->
     Grade P psi (a_Inj2 a2)
 | G_Case : forall (P:econtext) (psi psi0:grade) (a b1 b2:tm),
     Grade P psi a ->
     Grade P psi b1 ->
     Grade P psi b2 ->
      ( psi0  <=  psi )  ->
     Grade P psi (a_Case psi0 a b1 b2)
 | G_TyUnit : forall (P:econtext) (psi:grade),
      uniq  P  ->
     Grade P psi a_TyUnit
 | G_TmUnit : forall (P:econtext) (psi:grade),
      uniq  P  ->
     Grade P psi a_TmUnit.

Inductive CDefEq : econtext -> grade -> grade -> tm -> tm -> Prop :=
 | CDefEq_Leq : forall (P:econtext) (phi phi0:grade) (a b:tm),
      ( phi0  <=  phi )  ->
     DefEq P phi a b ->
     CDefEq P phi phi0 a b
 | CDefEq_Nleq : forall (P:econtext) (phi phi0:grade) (a b:tm),
     lc_tm a ->
     lc_tm b ->
      not (  (  ( phi0  <=  phi )  )  )  ->
      uniq  P  ->
     CDefEq P phi phi0 a b
with DefEq : econtext -> grade -> tm -> tm -> Prop :=
 | Eq_Refl : forall (P:econtext) (psi:grade) (a:tm),
     Grade P psi a ->
     DefEq P psi a a
 | Eq_Trans : forall (P:econtext) (psi:grade) (a c b:tm),
     DefEq P psi a b ->
     DefEq P psi b c ->
     DefEq P psi a c
 | Eq_Sym : forall (P:econtext) (psi:grade) (b a:tm),
     DefEq P psi a b ->
     DefEq P psi b a
 | Eq_Beta : forall (P:econtext) (psi:grade) (a b:tm),
     Grade P psi a ->
     Step a b ->
     Grade P psi b ->
     DefEq P psi a b
 | Eq_Pi : forall (L:vars) (P:econtext) (psi psi0:grade) (A1:tm) (B1:tm -> tm) (A2:tm) (B2:tm -> tm),
     Body B1 -> Body B2 ->
     DefEq P psi A1 A2 ->
      ( forall x , x \notin  L  -> DefEq  (  ( x ~ psi )  ++ P )  psi  ( B1 (a_Var_f x) )   ( B2 (a_Var_f x) )  )  ->
     DefEq P psi (a_Pi psi0 A1 B1) (a_Pi psi0 A2 B2)
 | Eq_Abs : forall (L:vars) (P:econtext) (psi psi0:grade) (A1:tm) (b1:tm -> tm) (A2:tm) (b2:tm -> tm),
     Body b1 -> Body b2 ->
     CDefEq P psi  q_Top  A1 A2 ->
      ( forall x , x \notin  L  -> DefEq  (  ( x ~ psi0 )  ++ P )  psi  ( b1 (a_Var_f x) )   ( b2 (a_Var_f x) )  )  ->
     DefEq P psi (a_Abs psi0 A1 b1) (a_Abs psi0 A2 b2)
 | Eq_App : forall (P:econtext) (psi:grade) (b1:tm) (psi0:grade) (a1 b2 a2:tm),
     DefEq P psi b1 b2 ->
     CDefEq P psi psi0 a1 a2 ->
     DefEq P psi (a_App b1 psi0 a1) (a_App b2 psi0 a2)
 | Eq_PiFst : forall (P:econtext) (psi:grade) (A1:tm) (A2:tm) (psi0:grade) (B1:tm -> tm) (B2:tm -> tm),
     Body B1 -> Body B2 ->
     DefEq P psi (a_Pi psi0 A1 B1) (a_Pi psi0 A2 B2) ->
     DefEq P psi A1 A2
 | Eq_PiSnd : forall (P:econtext) (psi:grade) (B1:tm -> tm) (a1:tm) (B2:tm -> tm) (a2:tm) (psi0:grade) (A1:tm) (A2:tm),
     Body B1 -> Body B2 ->
     DefEq P psi (a_Pi psi0 A1 B1) (a_Pi psi0 A2 B2) ->
     DefEq P psi a1 a2 ->
     DefEq P psi  (B1 a1 )   (B2 a2 )
 | Eq_WSigma : forall (L:vars) (P:econtext) (psi psi0:grade) (A1:tm) (B1:tm -> tm) (A2:tm) (B2:tm -> tm),
     Body B1 -> Body B2 ->
     DefEq P psi A1 A2 ->
      ( forall x , x \notin  L  -> DefEq  (  ( x ~ psi )  ++ P )  psi  ( B1 (a_Var_f x) )   ( B2 (a_Var_f x) )  )  ->
     DefEq P psi (a_WSigma psi0 A1 B1) (a_WSigma psi0 A2 B2)
 | Eq_WSigmaFst : forall (P:econtext) (psi:grade) (A1:tm) (A2:tm) (psi0:grade) (B1:tm -> tm) (B2:tm -> tm),
     Body B1 -> Body B2 ->
     DefEq P psi (a_WSigma psi0 A1 B1) (a_WSigma psi0 A2 B2) ->
     DefEq P psi A1 A2
 | Eq_WSigmaSnd : forall (P:econtext) (psi:grade) (B1:tm -> tm) (a:tm) (B2:tm -> tm) (psi0:grade) (A1:tm) (A2:tm),
     Body B1 -> Body B2 ->
     DefEq P psi (a_WSigma psi0 A1 B1) (a_WSigma psi0 A2 B2) ->
     Grade P psi a ->
     DefEq P psi  (B1 a )   (B2 a )
 | Eq_WPair : forall (P:econtext) (psi:grade) (a1:tm) (psi0:grade) (b1 a2 b2:tm),
     CDefEq P psi psi0 a1 a2 ->
     DefEq P psi b1 b2 ->
     DefEq P psi (a_WPair a1 psi0 b1) (a_WPair a2 psi0 b2)
 | Eq_LetPair : forall (L:vars) (P:econtext) (psi psi0:grade) (a1:tm) (b1:tm -> tm) (a2:tm) (b2:tm -> tm),
     Body b1 -> Body b2 ->
     DefEq P psi a1 a2 ->
      ( forall x , x \notin  L  -> DefEq   (  ( x ~ psi0 )  ++ P )   psi  ( b1 (a_Var_f x) )   ( b2 (a_Var_f x) )  )  ->
     DefEq P psi (a_LetPair psi0 a1 b1) (a_LetPair psi0 a2 b2)
 | Eq_SSigma : forall (L:vars) (P:econtext) (psi psi0:grade) (A1:tm) (B1:tm -> tm) (A2:tm) (B2:tm -> tm),
     Body B1 -> Body B2 ->
     DefEq P psi A1 A2 ->
      ( forall x , x \notin  L  -> DefEq  (  ( x ~ psi )  ++ P )  psi  ( B1 (a_Var_f x) )   ( B2 (a_Var_f x) )  )  ->
     DefEq P psi (a_SSigma psi0 A1 B1) (a_SSigma psi0 A2 B2)
 | Eq_SSigmaFst : forall (P:econtext) (psi:grade) (A1:tm) (A2:tm) (psi0:grade) (B1:tm -> tm) (B2:tm -> tm),
     Body B1 -> Body B2 ->
     DefEq P psi (a_SSigma psi0 A1 B1) (a_SSigma psi0 A2 B2) ->
     DefEq P psi A1 A2
 | Eq_SSigmaSnd : forall (P:econtext) (psi:grade) (B1:tm -> tm) (a1:tm) (B2:tm -> tm) (a2:tm) (psi0:grade) (A1:tm) (A2:tm),
     Body B1 -> Body B2 ->
     DefEq P psi (a_SSigma psi0 A1 B1) (a_SSigma psi0 A2 B2) ->
     DefEq P psi a1 a2 ->
     DefEq P psi  (B1 a1 )   (B2 a2 )
 | Eq_SPair : forall (P:econtext) (psi:grade) (a1:tm) (psi0:grade) (b1 a2 b2:tm),
     CDefEq P psi psi0 a1 a2 ->
     DefEq P psi b1 b2 ->
     DefEq P psi (a_SPair a1 psi0 b1) (a_SPair a2 psi0 b2)
 | Eq_Proj1 : forall (P:econtext) (psi psi0:grade) (a1 a2:tm),
     DefEq P psi a1 a2 ->
      ( psi0  <=  psi )  ->
     DefEq P psi (a_Proj1 psi0 a1) (a_Proj1 psi0 a2)
 | Eq_Proj2 : forall (P:econtext) (psi psi0:grade) (a1 a2:tm),
     DefEq P psi a1 a2 ->
     DefEq P psi (a_Proj2 psi0 a1) (a_Proj2 psi0 a2)
 | Eq_Sum : forall (P:econtext) (psi:grade) (A1 A2 A1' A2':tm),
     DefEq P psi A1 A1' ->
     DefEq P psi A2 A2' ->
     DefEq P psi (a_Sum A1 A2) (a_Sum A1' A2')
 | Eq_SumFst : forall (P:econtext) (psi:grade) (A1 A1' A2 A2':tm),
     DefEq P psi (a_Sum A1 A2) (a_Sum A1' A2') ->
     DefEq P psi A1 A1'
 | Eq_SumSnd : forall (P:econtext) (psi:grade) (A2 A2' A1 A1':tm),
     DefEq P psi (a_Sum A1 A2) (a_Sum A1' A2') ->
     DefEq P psi A2 A2'
 | Eq_Inj1 : forall (P:econtext) (psi:grade) (a1 a1':tm),
     DefEq P psi a1 a1' ->
     DefEq P psi (a_Inj1 a1) (a_Inj1 a1')
 | Eq_Inj2 : forall (P:econtext) (psi:grade) (a2 a2':tm),
     DefEq P psi a2 a2' ->
     DefEq P psi (a_Inj2 a2) (a_Inj2 a2')
 | Eq_Case : forall (P:econtext) (psi psi0:grade) (a b1 b2 a' b1' b2':tm),
     DefEq P psi a a' ->
     DefEq P psi b1 b1' ->
     DefEq P psi b2 b2' ->
      ( psi0  <=  psi )  ->
     DefEq P psi (a_Case psi0 a b1 b2) (a_Case psi0 a' b1' b2')
 | Eq_TyUnit : forall (P:econtext) (psi:grade),
      uniq  P  ->
     DefEq P psi a_TyUnit a_TyUnit
 | Eq_TmUnit : forall (P:econtext) (psi:grade),
      uniq  P  ->
     DefEq P psi a_TmUnit a_TmUnit
 | Eq_SubstIrrel : forall (L:vars) (P:econtext) (phi:grade) (b1:tm -> tm) (a1:tm) (b2:tm -> tm) (a2:tm) (psi:grade),
     Body b1 -> Body b2 ->
     lc_tm a1 ->
     lc_tm a2 ->
      True  ->
      True  ->
      ( forall x , x \notin  L  -> DefEq  (  ( x ~ psi )  ++ P )  phi  ( b1 (a_Var_f x) )   ( b2 (a_Var_f x) )  )  ->
      not (  (  ( psi  <=  phi )  )  )  ->
     DefEq P phi  (b1 a1 )   (b2 a2 ) .

Inductive Typing : context -> grade -> tm -> tm -> Prop :=
 | T_Type : forall (W:context) (psi:grade) (s1 s2:sort),
      uniq  W  ->
      ( psi  <=   q_C  )  ->
      axiom  s1   s2  ->
     Typing W psi (a_Type s1) (a_Type s2)
 | T_Conv : forall (W:context) (psi:grade) (a B A:tm) (s:sort),
     Typing W psi a A ->
     DefEq  (labels   (meet_ctx_l   q_C    W )  )   q_C  A B ->
     Typing  (meet_ctx_l   q_C    W )   q_C  B (a_Type s) ->
     Typing W psi a B
 | T_Var : forall (W:context) (psi:grade) (x:tmvar) (A:tm) (psi0:grade),
      uniq  W  ->
      ( psi0  <=  psi )  ->
      binds  x  ( psi0 ,  A )  W  ->
      ( psi  <=   q_C  )  ->
     Typing W psi (a_Var_f x) A
 | T_Pi : forall (L:vars) (W:context) (psi psi0:grade) (A:tm) (B:tm -> tm) (s3 s1 s2:sort),
     Body B ->
     Typing W psi A (a_Type s1) ->
      ( forall x , x \notin  L  -> Typing  (  ( x ~( psi , A ))  ++ W )  psi  ( B (a_Var_f x) )  (a_Type s2) )  ->
      rule_pi  s1   s2   s3  ->
     Typing W psi (a_Pi psi0 A B) (a_Type s3)
 | T_Abs : forall (L:vars) (W:context) (psi psi0:grade) (A:tm) (b:tm -> tm) (B:tm -> tm) (s:sort),
     Body b -> Body B ->
      ( forall x , x \notin  L  -> Typing  (  ( x ~(  (q_join  psi0   psi )  , A ))  ++ W )  psi  ( b (a_Var_f x) )   ( B (a_Var_f x) )  )  ->
     Typing  (meet_ctx_l   q_C    W )   q_C   ( (a_Pi psi0 A B) )  (a_Type s) ->
     Typing W psi (a_Abs psi0 A b) (a_Pi psi0 A B)
 | T_App : forall (W:context) (psi:grade) (b:tm) (psi0:grade) (a:tm) (B:tm -> tm) (A:tm),
     Body B ->
     Typing W psi b (a_Pi psi0 A B) ->
     Typing W  (q_join  psi0   psi )  a A ->
      ( psi0  <=   q_C  )  ->
     Typing W psi (a_App b psi0 a)  (B a )
 | T_AppIrrel : forall (W:context) (psi:grade) (b:tm) (psi0:grade) (a:tm) (B:tm -> tm) (A:tm),
     Body B ->
     Typing W psi b (a_Pi psi0 A B) ->
     Typing  (meet_ctx_l   q_C    W )   q_C  a A ->
      (  q_C   <  psi0 )  ->
     Typing W psi (a_App b psi0 a)  (B a )
 | T_WSigma : forall (L:vars) (W:context) (psi psi0:grade) (A:tm) (B:tm -> tm) (s3 s1 s2:sort),
     Body B ->
     Typing W psi A (a_Type s1) ->
      ( forall x , x \notin  L  -> Typing  (  ( x ~( psi , A ))  ++ W )  psi  ( B (a_Var_f x) )  (a_Type s2) )  ->
      rule_sig  s1   s2   s3  ->
     Typing W psi (a_WSigma psi0 A B) (a_Type s3)
 | T_WPair : forall (W:context) (psi:grade) (a:tm) (psi0:grade) (b:tm) (A:tm) (B:tm -> tm) (s:sort),
     Body B ->
     Typing  (meet_ctx_l   q_C    W )   q_C   ( (a_WSigma psi0 A B) )  (a_Type s) ->
     Typing W  (q_join  psi0   psi )  a A ->
     Typing W psi b  (B a )  ->
      ( psi0  <=   q_C  )  ->
     Typing W psi (a_WPair a psi0 b) (a_WSigma psi0 A B)
 | T_WPairIrrel : forall (W:context) (psi:grade) (a:tm) (psi0:grade) (b:tm) (A:tm) (B:tm -> tm) (s:sort),
     Body B ->
     Typing  (meet_ctx_l   q_C    W )   q_C   ( (a_WSigma psi0 A B) )  (a_Type s) ->
     Typing  (meet_ctx_l   q_C    W )   q_C  a A ->
      (  q_C   <  psi0 )  ->
     Typing W psi b  (B a )  ->
     Typing W psi (a_WPair a psi0 b) (a_WSigma psi0 A B)
| T_LetPair : forall (L:vars) (W:context) (psi psi0:grade) (a:tm) (c:tm -> tm) (C:tm -> tm) (B:tm -> tm) (A:tm) (s:sort),
     Body C -> Body c -> Body B ->
       ( forall x , x \notin  L  ->
               Typing ((x ~ (q_C, a_WSigma psi0 A B)) ++ meet_ctx_l q_C W) q_C (C (a_Var_f x)) (a_Type s))  ->
       Typing W psi a (a_WSigma psi0 A B) ->
       ( forall x , x \notin  L  ->
         forall y,  y \notin L \u {{x}} ->
               Typing ((x ~ ((q_join psi0 psi), A)) ++ W) psi (c (a_Var_f x))
                    (a_Pi q_Bot (B (a_Var_f x))
                           (fun z => replace y z (C (a_WPair (a_Var_f x) psi0 (a_Var_f y)))))) ->
       (Typing W psi (a_LetPair psi0 a c)  (C a))
 | T_SSigma : forall (L:vars) (W:context) (psi psi0:grade) (A:tm) (B:tm -> tm) (s3 s1 s2:sort),
     Body B ->
     Typing W psi A (a_Type s1) ->
      ( forall x , x \notin  L  -> Typing  (  ( x ~( psi , A ))  ++ W )  psi  ( B (a_Var_f x) )  (a_Type s2) )  ->
      rule_sig  s1   s2   s3  ->
     Typing W psi (a_SSigma psi0 A B) (a_Type s3)
 | T_SPair : forall (W:context) (psi:grade) (a:tm) (psi0:grade) (b:tm) (A:tm) (B:tm -> tm) (s:sort),
     Body B ->
     Typing  (meet_ctx_l   q_C    W )   q_C  (a_SSigma psi0 A B) (a_Type s) ->
     Typing W  (q_join  psi0   psi )  a A ->
     Typing W psi b  (B a )  ->
      ( psi0  <=   q_C  )  ->
     Typing W psi (a_SPair a psi0 b) (a_SSigma psi0 A B)
 | T_Proj1 : forall (W:context) (psi psi0:grade) (a:tm) (A:tm) (B:tm -> tm),
     Body B ->
     Typing W psi a (a_SSigma psi0 A B) ->
      ( psi0  <=  psi )  ->
     Typing W psi (a_Proj1 psi0 a) A
 | T_Proj2 : forall (W:context) (psi psi0:grade) (a:tm) (B:tm -> tm) (A:tm),
     Body B ->
     Typing W psi a (a_SSigma psi0 A B) ->
      ( psi0  <=   q_C  )  ->
     Typing W psi (a_Proj2 psi0 a)  (B (a_Proj1 psi0 a) )
 | T_Sum : forall (W:context) (psi:grade) (A B:tm) (s:sort),
     Typing W psi A (a_Type s) ->
     Typing W psi B (a_Type s) ->
     Typing W psi (a_Sum A B) (a_Type s)
 | T_Inj1 : forall (W:context) (psi:grade) (a1 A1 A2:tm) (s:sort),
     Typing W psi a1 A1 ->
     Typing  (meet_ctx_l   q_C    W )   q_C  (a_Sum A1 A2) (a_Type s) ->
     Typing W psi (a_Inj1 a1) (a_Sum A1 A2)
 | T_Inj2 : forall (W:context) (psi:grade) (a2 A1 A2:tm) (s:sort),
     Typing W psi a2 A2 ->
     Typing  (meet_ctx_l   q_C    W )   q_C  (a_Sum A1 A2) (a_Type s) ->
     Typing W psi (a_Inj2 a2) (a_Sum A1 A2)
| T_Case : forall (L:vars) (W:context) (psi psi0:grade) (a:tm) (b1:tm) (b2:tm) (B:tm -> tm) (A1:tm) (A2:tm) (B1:tm -> tm) (B2:tm -> tm) s,
     Body B -> Body B1 -> Body B2 ->
       ( forall z, z \notin    L ->  Typing  (  (  ( z ~(  q_C  , (a_Sum A1 A2) ))  ++  (  (meet_ctx_l   q_C    W )  )  )  )   q_C  (B (a_Var_f z)) (a_Type s)) ->
     Typing W psi a (a_Sum A1 A2) ->
      ( forall x , x \notin  L  ->   ( B1 (a_Var_f x) )  =   (B (a_Inj1 (a_Var_f x)) )    )  ->
      ( forall y , y \notin  L  ->   ( B2 (a_Var_f y) )  =   (B (a_Inj2 (a_Var_f y)) )    )  ->
     Typing W psi b1 (a_Pi psi0 A1 B1) ->
     Typing W psi b2 (a_Pi psi0 A2 B2) ->
      ( psi0  <=  psi )  ->
     Typing W psi (a_Case psi0 a b1 b2)  (B a )
 | T_TmUnit : forall (W:context) (psi:grade) (s:sort),
      uniq  W  ->
      ( psi  <=   q_C  )  ->
     Typing W psi a_TyUnit (a_Type s)
 | T_TyUnit : forall (W:context) (psi:grade),
      uniq  W  ->
      ( psi  <=   q_C  )  ->
     Typing W psi a_TmUnit a_TyUnit.

Inductive Ctx : context -> Prop :=
 | Ctx_Empty :
     Ctx  nil
 | Ctx_Cons : forall (W:context) (x:tmvar) (psi0:grade) (A:tm) (s:sort),
     Ctx W ->
     Typing  (meet_ctx_l   q_C    W )   q_C  A (a_Type s) ->
      ~ AtomSetImpl.In  x  (dom  W )  ->
     Ctx  (  ( x ~( psi0 , A ))  ++ W ) .

Inductive ValueType : tm -> Prop :=
 | ValueType_Type : forall (s:sort),
     ValueType (a_Type s)
 | ValueType_Unit :
     ValueType a_TyUnit
 | ValueType_Pi : forall (psi:grade) (A:tm) (B:tm -> tm),
     Body B ->
     lc_tm A ->
     lc_tm (a_Pi psi A B) ->
     ValueType (a_Pi psi A B)
 | ValueType_WSigma : forall (psi:grade) (A:tm) (B:tm -> tm),
     Body B ->
     lc_tm A ->
     lc_tm (a_WSigma psi A B) ->
     ValueType (a_WSigma psi A B)
 | ValueType_SSigma : forall (psi:grade) (A:tm) (B:tm -> tm),
     Body B ->
     lc_tm A ->
     lc_tm (a_SSigma psi A B) ->
     ValueType (a_SSigma psi A B)
 | ValueType_Sum : forall (A B:tm),
     lc_tm A ->
     lc_tm B ->
     ValueType (a_Sum A B).

Inductive Value : tm -> Prop :=
 | V_ValueType : forall (a:tm),
     ValueType a ->
     Value a
 | V_TmUnit :
     Value a_TmUnit
 | V_Abs : forall (psi:grade) (A:tm) (a:tm -> tm),
     Body a ->
     lc_tm A ->
     lc_tm (a_Abs psi A a) ->
     Value (a_Abs psi A a)
 | V_WPair : forall (a:tm) (psi:grade) (b:tm),
     lc_tm a ->
     lc_tm b ->
     Value (a_WPair a psi b)
 | V_SPair : forall (a:tm) (psi:grade) (b:tm),
     lc_tm a ->
     lc_tm b ->
     Value (a_SPair a psi b)
 | V_Inj1 : forall (a:tm),
     lc_tm a ->
     Value (a_Inj1 a)
 | V_Inj2 : forall (a:tm),
     lc_tm a ->
     Value (a_Inj2 a).
