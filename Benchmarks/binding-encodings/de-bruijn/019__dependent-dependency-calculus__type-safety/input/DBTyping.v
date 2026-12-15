Require Export Qual.DBGrades.
From Stdlib Require Import List.
Import ListNotations.
Open Scope grade_scope.
Definition context := list (grade * tm).
Definition labels (W:context) := List.map fst W.
Definition meet_ctx_l (psi:grade) (W:context) : context :=
  List.map (fun '(g,A) => (psi + g,A)) W.
Definition lookup_type i (W:context) :=
  option_map (fun '(p,A) => (p,ren (fun j => (S i + j)%nat) A)) (nth_error W i).

Definition pair_motive p :=
  subst (fun i => match i with 0 => a_WPair (a_Var 1) p (a_Var 0)
                               | S j => a_Var (S (S j)) end).
Definition branch_motive inj :=
  subst (fun i => match i with 0 => inj (a_Var 0) | S j => a_Var (S j) end).

Section TypingScope.
Variable external : nat.
Inductive Typing : context -> grade -> tm -> tm -> Prop :=
 | T_Type : forall (W:context) (psi:grade) (s1 s2:sort),
      ( psi  <=   q_C  )  ->
      axiom  s1   s2  ->
     Typing W psi (a_Type s1) (a_Type s2)
 | T_Conv : forall (W:context) (psi:grade) (a B A:tm) (s:sort),
     Typing W psi a A ->
     DefEq external (labels   (meet_ctx_l   q_C    W )  )   q_C  A B ->
     Typing  (meet_ctx_l   q_C    W )   q_C  B (a_Type s) ->
     Typing W psi a B
 | T_Var : forall (W:context) (psi:grade) (x:nat) (A:tm) (psi0:grade),
      ( psi0  <=  psi )  ->
      lookup_type x W = Some (psi0, A)  ->
      ( psi  <=   q_C  )  ->
     Typing W psi (a_Var x) A
 | T_Pi : forall (W:context) (psi psi0:grade) (A B:tm) (s3 s1 s2:sort),
     Typing W psi A (a_Type s1) ->
     Typing ((psi,A)::W) psi B (a_Type s2) ->
      rule_pi  s1   s2   s3  ->
     Typing W psi (a_Pi psi0 A B) (a_Type s3)
 | T_Abs : forall (W:context) (psi psi0:grade) (A b B:tm) (s:sort),
     Typing ((q_join psi0 psi, A)::W) psi b B ->
     Typing  (meet_ctx_l   q_C    W )   q_C   ( (a_Pi psi0 A B) )  (a_Type s) ->
     Typing W psi (a_Abs psi0 A b) (a_Pi psi0 A B)
 | T_App : forall (W:context) (psi:grade) (b:tm) (psi0:grade) (a B A:tm),
     Typing W psi b (a_Pi psi0 A B) ->
     Typing W  (q_join  psi0   psi )  a A ->
      ( psi0  <=   q_C  )  ->
     Typing W psi (a_App b psi0 a)  (open_tm_wrt_tm  B   a )
 | T_AppIrrel : forall (W:context) (psi:grade) (b:tm) (psi0:grade) (a B A:tm),
     Typing W psi b (a_Pi psi0 A B) ->
     Typing  (meet_ctx_l   q_C    W )   q_C  a A ->
      (  q_C   <  psi0 )  ->
     Typing W psi (a_App b psi0 a)  (open_tm_wrt_tm  B   a )
 | T_WSigma : forall (W:context) (psi psi0:grade) (A B:tm) (s3 s1 s2:sort),
     Typing W psi A (a_Type s1) ->
     Typing ((psi,A)::W) psi B (a_Type s2) ->
      rule_sig  s1   s2   s3  ->
     Typing W psi (a_WSigma psi0 A B) (a_Type s3)
 | T_WPair : forall (W:context) (psi:grade) (a:tm) (psi0:grade) (b A B:tm) (s:sort),
     Typing  (meet_ctx_l   q_C    W )   q_C   ( (a_WSigma psi0 A B) )  (a_Type s) ->
     Typing W  (q_join  psi0   psi )  a A ->
     Typing W psi b  (open_tm_wrt_tm  B   a )  ->
      ( psi0  <=   q_C  )  ->
     Typing W psi (a_WPair a psi0 b) (a_WSigma psi0 A B)
 | T_WPairIrrel : forall (W:context) (psi:grade) (a:tm) (psi0:grade) (b A B:tm) (s:sort),
     Typing  (meet_ctx_l   q_C    W )   q_C   ( (a_WSigma psi0 A B) )  (a_Type s) ->
     Typing  (meet_ctx_l   q_C    W )   q_C  a A ->
      (  q_C   <  psi0 )  ->
     Typing W psi b  (open_tm_wrt_tm  B   a )  ->
     Typing W psi (a_WPair a psi0 b) (a_WSigma psi0 A B)
| T_LetPair : forall (W:context) (psi psi0:grade) (a c C B A:tm) (s:sort),
       Typing ((q_C,a_WSigma psi0 A B)::meet_ctx_l q_C W) q_C C (a_Type s) ->
       Typing W psi a (a_WSigma psi0 A B) ->
       Typing ((q_join psi0 psi,A)::W) psi c (a_Pi q_Bot B (pair_motive psi0 C)) ->
       (Typing W psi (a_LetPair psi0 a c)  (open_tm_wrt_tm C a))
 | T_SSigma : forall (W:context) (psi psi0:grade) (A B:tm) (s3 s1 s2:sort),
     Typing W psi A (a_Type s1) ->
     Typing ((psi,A)::W) psi B (a_Type s2) ->
      rule_sig  s1   s2   s3  ->
     Typing W psi (a_SSigma psi0 A B) (a_Type s3)
 | T_SPair : forall (W:context) (psi:grade) (a:tm) (psi0:grade) (b A B:tm) (s:sort),
     Typing  (meet_ctx_l   q_C    W )   q_C  (a_SSigma psi0 A B) (a_Type s) ->
     Typing W  (q_join  psi0   psi )  a A ->
     Typing W psi b  (open_tm_wrt_tm  B   a )  ->
      ( psi0  <=   q_C  )  ->
     Typing W psi (a_SPair a psi0 b) (a_SSigma psi0 A B)
 | T_Proj1 : forall (W:context) (psi psi0:grade) (a A B:tm),
     Typing W psi a (a_SSigma psi0 A B) ->
      ( psi0  <=  psi )  ->
     Typing W psi (a_Proj1 psi0 a) A
 | T_Proj2 : forall (W:context) (psi psi0:grade) (a B A:tm),
     Typing W psi a (a_SSigma psi0 A B) ->
      ( psi0  <=   q_C  )  ->
     Typing W psi (a_Proj2 psi0 a)  (open_tm_wrt_tm  B   (a_Proj1 psi0 a) )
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
| T_Case : forall (W:context) (psi psi0:grade) (a b1 b2 B:tm) (A1 A2 B1 B2:tm) s,
     Typing ((q_C,a_Sum A1 A2)::meet_ctx_l q_C W) q_C B (a_Type s) ->
     Typing W psi a (a_Sum A1 A2) ->
     B1 = branch_motive a_Inj1 B ->
     B2 = branch_motive a_Inj2 B ->
     Typing W psi b1 (a_Pi psi0 A1 B1) ->
     Typing W psi b2 (a_Pi psi0 A2 B2) ->
      ( psi0  <=  psi )  ->
     Typing W psi (a_Case psi0 a b1 b2)  (open_tm_wrt_tm  B   a )
 | T_TmUnit : forall (W:context) (psi:grade) (s:sort),
      ( psi  <=   q_C  )  ->
     Typing W psi a_TyUnit (a_Type s)
 | T_TyUnit : forall (W:context) (psi:grade),
      ( psi  <=   q_C  )  ->
     Typing W psi a_TmUnit a_TyUnit.

Inductive Ctx : context -> Prop :=
 | Ctx_Empty :
     Ctx  nil
 | Ctx_Cons : forall (W:context) (psi0:grade) (A:tm) (s:sort),
     Ctx W ->
     Typing  (meet_ctx_l   q_C    W )   q_C  A (a_Type s) ->
     Ctx ((psi0,A)::W) .

End TypingScope.
Section ValueScope.
Variable width : nat.
Inductive ValueType : tm -> Prop :=
 | ValueType_Type : forall (s:sort),
     ValueType (a_Type s)
 | ValueType_Unit :
     ValueType a_TyUnit
 | ValueType_Pi : forall (psi:grade) (A B:tm),
     lc_at width A ->
     lc_at width (a_Pi psi A B) ->
     ValueType (a_Pi psi A B)
 | ValueType_WSigma : forall (psi:grade) (A B:tm),
     lc_at width A ->
     lc_at width (a_WSigma psi A B) ->
     ValueType (a_WSigma psi A B)
 | ValueType_SSigma : forall (psi:grade) (A B:tm),
     lc_at width A ->
     lc_at width (a_SSigma psi A B) ->
     ValueType (a_SSigma psi A B)
 | ValueType_Sum : forall (A B:tm),
     lc_at width A ->
     lc_at width B ->
     ValueType (a_Sum A B).

Inductive Value : tm -> Prop :=
 | V_ValueType : forall (a:tm),
     ValueType a ->
     Value a
 | V_TmUnit :
     Value a_TmUnit
 | V_Abs : forall (psi:grade) (A a:tm),
     lc_at width A ->
     lc_at width (a_Abs psi A a) ->
     Value (a_Abs psi A a)
 | V_WPair : forall (a:tm) (psi:grade) (b:tm),
     lc_at width a ->
     lc_at width b ->
     Value (a_WPair a psi b)
 | V_SPair : forall (a:tm) (psi:grade) (b:tm),
     lc_at width a ->
     lc_at width b ->
     Value (a_SPair a psi b)
 | V_Inj1 : forall (a:tm),
     lc_at width a ->
     Value (a_Inj1 a)
 | V_Inj2 : forall (a:tm),
     lc_at width a ->
     Value (a_Inj2 a).
End ValueScope.
