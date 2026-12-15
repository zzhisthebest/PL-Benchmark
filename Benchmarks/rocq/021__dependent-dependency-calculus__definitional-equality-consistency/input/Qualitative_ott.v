Require Import Metalib.Metatheory.

Require Export Metalib.LibLNgen.

Require Export Qual.grade_sig.

Require Export Qual.sort_sig.

Definition tmvar : Set := var.

Definition grade : Set := grade.

Definition sort : Set := sort.

Inductive tm : Set :=
 | a_TyUnit : tm
 | a_TmUnit : tm
 | a_Pi (psi:grade) (A:tm) (B:tm)
 | a_Abs (psi:grade) (A:tm) (a:tm)
 | a_App (a:tm) (psi:grade) (b:tm)
 | a_Type (s:sort)
 | a_Var_b (_:nat)
 | a_Var_f (x:tmvar)
 | a_Sum (A1:tm) (A2:tm)
 | a_Inj1 (a:tm)
 | a_Inj2 (a:tm)
 | a_Case (psi:grade) (a:tm) (b1:tm) (b2:tm)
 | a_WSigma (psi:grade) (A:tm) (B:tm)
 | a_WPair (a:tm) (psi:grade) (b:tm)
 | a_LetPair (psi:grade) (a:tm) (b:tm)
 | a_SSigma (psi:grade) (A:tm) (B:tm)
 | a_SPair (a:tm) (psi:grade) (b:tm)
 | a_Proj1 (psi:grade) (a:tm)
 | a_Proj2 (psi:grade) (a:tm).

Definition econtext : Set := list ( atom * grade ).

Fixpoint open_tm_wrt_tm_rec (k:nat) (a5:tm) (a_6:tm) {struct a_6}: tm :=
  match a_6 with
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | (a_Pi psi A B) => a_Pi psi (open_tm_wrt_tm_rec k a5 A) (open_tm_wrt_tm_rec (S k) a5 B)
  | (a_Abs psi A a) => a_Abs psi (open_tm_wrt_tm_rec k a5 A) (open_tm_wrt_tm_rec (S k) a5 a)
  | (a_App a psi b) => a_App (open_tm_wrt_tm_rec k a5 a) psi (open_tm_wrt_tm_rec k a5 b)
  | (a_Type s) => a_Type s
  | (a_Var_b nat) =>
      match lt_eq_lt_dec nat k with
        | inleft (left _) => a_Var_b nat
        | inleft (right _) => a5
        | inright _ => a_Var_b (nat - 1)
      end
  | (a_Var_f x) => a_Var_f x
  | (a_Sum A1 A2) => a_Sum (open_tm_wrt_tm_rec k a5 A1) (open_tm_wrt_tm_rec k a5 A2)
  | (a_Inj1 a) => a_Inj1 (open_tm_wrt_tm_rec k a5 a)
  | (a_Inj2 a) => a_Inj2 (open_tm_wrt_tm_rec k a5 a)
  | (a_Case psi a b1 b2) => a_Case psi (open_tm_wrt_tm_rec k a5 a) (open_tm_wrt_tm_rec k a5 b1) (open_tm_wrt_tm_rec k a5 b2)
  | (a_WSigma psi A B) => a_WSigma psi (open_tm_wrt_tm_rec k a5 A) (open_tm_wrt_tm_rec (S k) a5 B)
  | (a_WPair a psi b) => a_WPair (open_tm_wrt_tm_rec k a5 a) psi (open_tm_wrt_tm_rec k a5 b)
  | (a_LetPair psi a b) => a_LetPair psi (open_tm_wrt_tm_rec k a5 a) (open_tm_wrt_tm_rec (S k) a5 b)
  | (a_SSigma psi A B) => a_SSigma psi (open_tm_wrt_tm_rec k a5 A) (open_tm_wrt_tm_rec (S k) a5 B)
  | (a_SPair a psi b) => a_SPair (open_tm_wrt_tm_rec k a5 a) psi (open_tm_wrt_tm_rec k a5 b)
  | (a_Proj1 psi a) => a_Proj1 psi (open_tm_wrt_tm_rec k a5 a)
  | (a_Proj2 psi a) => a_Proj2 psi (open_tm_wrt_tm_rec k a5 a)
end.

Definition open_tm_wrt_tm a5 a_6 := open_tm_wrt_tm_rec 0 a_6 a5.

Inductive lc_tm : tm -> Prop :=
 | lc_a_TyUnit :
     (lc_tm a_TyUnit)
 | lc_a_TmUnit :
     (lc_tm a_TmUnit)
 | lc_a_Pi : forall (psi:grade) (A B:tm),
     (lc_tm A) ->
      ( forall x , lc_tm  ( open_tm_wrt_tm B (a_Var_f x) )  )  ->
     (lc_tm (a_Pi psi A B))
 | lc_a_Abs : forall (psi:grade) (A a:tm),
     (lc_tm A) ->
      ( forall x , lc_tm  ( open_tm_wrt_tm a (a_Var_f x) )  )  ->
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
 | lc_a_WSigma : forall (psi:grade) (A B:tm),
     (lc_tm A) ->
      ( forall x , lc_tm  ( open_tm_wrt_tm B (a_Var_f x) )  )  ->
     (lc_tm (a_WSigma psi A B))
 | lc_a_WPair : forall (a:tm) (psi:grade) (b:tm),
     (lc_tm a) ->
     (lc_tm b) ->
     (lc_tm (a_WPair a psi b))
 | lc_a_LetPair : forall (psi:grade) (a b:tm),
     (lc_tm a) ->
      ( forall x , lc_tm  ( open_tm_wrt_tm b (a_Var_f x) )  )  ->
     (lc_tm (a_LetPair psi a b))
 | lc_a_SSigma : forall (psi:grade) (A B:tm),
     (lc_tm A) ->
      ( forall x , lc_tm  ( open_tm_wrt_tm B (a_Var_f x) )  )  ->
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

Inductive Step : tm -> tm -> Prop :=
 | S_AppCong : forall (a:tm) (psi:grade) (b a':tm),
     lc_tm b ->
     Step a a' ->
     Step (a_App a psi b) (a_App a' psi b)
 | S_Beta : forall (psi:grade) (A a b:tm),
     lc_tm A ->
     lc_tm (a_Abs psi A a) ->
     lc_tm b ->
     Step (a_App  ( (a_Abs psi A a) )  psi b)  (open_tm_wrt_tm  a   b )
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
 | S_LetPairCong : forall (psi:grade) (a b a':tm),
     lc_tm (a_LetPair psi a b) ->
     Step a a' ->
     Step (a_LetPair psi a b) (a_LetPair psi a' b)
 | S_LetPairBeta : forall (psi:grade) (a1 a2 b:tm),
     lc_tm (a_LetPair psi (a_WPair a1 psi a2) b) ->
     lc_tm a1 ->
     lc_tm a2 ->
     Step (a_LetPair psi (a_WPair a1 psi a2) b) (a_App  (open_tm_wrt_tm  b   a1 )   q_Bot  a2).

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
 | G_Pi : forall (L:vars) (P:econtext) (psi psi0:grade) (A B:tm),
     Grade P psi A ->
      ( forall x , x \notin  L  -> Grade  (  ( x ~ psi )  ++ P )  psi  ( open_tm_wrt_tm B (a_Var_f x) )  )  ->
     Grade P psi (a_Pi psi0 A B)
 | G_Abs : forall (L:vars) (P:econtext) (psi psi0:grade) (A b:tm),
      ( forall x , x \notin  L  -> Grade  (  ( x ~ psi0 )  ++ P )  psi  ( open_tm_wrt_tm b (a_Var_f x) )  )  ->
     CGrade P psi  q_Top  A ->
     Grade P psi (a_Abs psi0 A b)
 | G_App : forall (P:econtext) (psi:grade) (b:tm) (psi0:grade) (a:tm),
     Grade P psi b ->
     CGrade P psi psi0 a ->
     Grade P psi (a_App b psi0 a)
 | G_WSigma : forall (L:vars) (P:econtext) (psi psi0:grade) (A B:tm),
     Grade P psi A ->
      ( forall x , x \notin  L  -> Grade  (  ( x ~ psi )  ++ P )  psi  ( open_tm_wrt_tm B (a_Var_f x) )  )  ->
     Grade P psi (a_WSigma psi0 A B)
 | G_WPair : forall (P:econtext) (psi:grade) (a:tm) (psi0:grade) (b:tm),
     CGrade P psi psi0 a ->
     Grade P psi b ->
     Grade P psi (a_WPair a psi0 b)
 | G_LetPair : forall (L:vars) (P:econtext) (psi psi0:grade) (a c:tm),
     Grade P psi a ->
      ( forall x , x \notin  L  -> Grade  (  (  ( x ~ psi0 )  ++ P )  )  psi  ( open_tm_wrt_tm c (a_Var_f x) )  )  ->
     Grade P psi (a_LetPair psi0 a c)
 | G_SSigma : forall (L:vars) (P:econtext) (psi psi0:grade) (A B:tm),
     Grade P psi A ->
      ( forall x , x \notin  L  -> Grade  (  ( x ~ psi )  ++ P )  psi  ( open_tm_wrt_tm B (a_Var_f x) )  )  ->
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
 | Eq_Pi : forall (L:vars) (P:econtext) (psi psi0:grade) (A1 B1 A2 B2:tm),
     DefEq P psi A1 A2 ->
      ( forall x , x \notin  L  -> DefEq  (  ( x ~ psi )  ++ P )  psi  ( open_tm_wrt_tm B1 (a_Var_f x) )   ( open_tm_wrt_tm B2 (a_Var_f x) )  )  ->
     DefEq P psi (a_Pi psi0 A1 B1) (a_Pi psi0 A2 B2)
 | Eq_Abs : forall (L:vars) (P:econtext) (psi psi0:grade) (A1 b1 A2 b2:tm),
     CDefEq P psi  q_Top  A1 A2 ->
      ( forall x , x \notin  L  -> DefEq  (  ( x ~ psi0 )  ++ P )  psi  ( open_tm_wrt_tm b1 (a_Var_f x) )   ( open_tm_wrt_tm b2 (a_Var_f x) )  )  ->
     DefEq P psi (a_Abs psi0 A1 b1) (a_Abs psi0 A2 b2)
 | Eq_App : forall (P:econtext) (psi:grade) (b1:tm) (psi0:grade) (a1 b2 a2:tm),
     DefEq P psi b1 b2 ->
     CDefEq P psi psi0 a1 a2 ->
     DefEq P psi (a_App b1 psi0 a1) (a_App b2 psi0 a2)
 | Eq_PiFst : forall (P:econtext) (psi:grade) (A1 A2:tm) (psi0:grade) (B1 B2:tm),
     DefEq P psi (a_Pi psi0 A1 B1) (a_Pi psi0 A2 B2) ->
     DefEq P psi A1 A2
 | Eq_PiSnd : forall (P:econtext) (psi:grade) (B1 a1 B2 a2:tm) (psi0:grade) (A1 A2:tm),
     DefEq P psi (a_Pi psi0 A1 B1) (a_Pi psi0 A2 B2) ->
     DefEq P psi a1 a2 ->
     DefEq P psi  (open_tm_wrt_tm  B1   a1 )   (open_tm_wrt_tm  B2   a2 )
 | Eq_WSigma : forall (L:vars) (P:econtext) (psi psi0:grade) (A1 B1 A2 B2:tm),
     DefEq P psi A1 A2 ->
      ( forall x , x \notin  L  -> DefEq  (  ( x ~ psi )  ++ P )  psi  ( open_tm_wrt_tm B1 (a_Var_f x) )   ( open_tm_wrt_tm B2 (a_Var_f x) )  )  ->
     DefEq P psi (a_WSigma psi0 A1 B1) (a_WSigma psi0 A2 B2)
 | Eq_WSigmaFst : forall (P:econtext) (psi:grade) (A1 A2:tm) (psi0:grade) (B1 B2:tm),
     DefEq P psi (a_WSigma psi0 A1 B1) (a_WSigma psi0 A2 B2) ->
     DefEq P psi A1 A2
 | Eq_WSigmaSnd : forall (P:econtext) (psi:grade) (B1 a B2:tm) (psi0:grade) (A1 A2:tm),
     DefEq P psi (a_WSigma psi0 A1 B1) (a_WSigma psi0 A2 B2) ->
     Grade P psi a ->
     DefEq P psi  (open_tm_wrt_tm  B1   a )   (open_tm_wrt_tm  B2   a )
 | Eq_WPair : forall (P:econtext) (psi:grade) (a1:tm) (psi0:grade) (b1 a2 b2:tm),
     CDefEq P psi psi0 a1 a2 ->
     DefEq P psi b1 b2 ->
     DefEq P psi (a_WPair a1 psi0 b1) (a_WPair a2 psi0 b2)
 | Eq_LetPair : forall (L:vars) (P:econtext) (psi psi0:grade) (a1 b1 a2 b2:tm),
     DefEq P psi a1 a2 ->
      ( forall x , x \notin  L  -> DefEq   (  ( x ~ psi0 )  ++ P )   psi  ( open_tm_wrt_tm b1 (a_Var_f x) )   ( open_tm_wrt_tm b2 (a_Var_f x) )  )  ->
     DefEq P psi (a_LetPair psi0 a1 b1) (a_LetPair psi0 a2 b2)
 | Eq_SSigma : forall (L:vars) (P:econtext) (psi psi0:grade) (A1 B1 A2 B2:tm),
     DefEq P psi A1 A2 ->
      ( forall x , x \notin  L  -> DefEq  (  ( x ~ psi )  ++ P )  psi  ( open_tm_wrt_tm B1 (a_Var_f x) )   ( open_tm_wrt_tm B2 (a_Var_f x) )  )  ->
     DefEq P psi (a_SSigma psi0 A1 B1) (a_SSigma psi0 A2 B2)
 | Eq_SSigmaFst : forall (P:econtext) (psi:grade) (A1 A2:tm) (psi0:grade) (B1 B2:tm),
     DefEq P psi (a_SSigma psi0 A1 B1) (a_SSigma psi0 A2 B2) ->
     DefEq P psi A1 A2
 | Eq_SSigmaSnd : forall (P:econtext) (psi:grade) (B1 a1 B2 a2:tm) (psi0:grade) (A1 A2:tm),
     DefEq P psi (a_SSigma psi0 A1 B1) (a_SSigma psi0 A2 B2) ->
     DefEq P psi a1 a2 ->
     DefEq P psi  (open_tm_wrt_tm  B1   a1 )   (open_tm_wrt_tm  B2   a2 )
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
 | Eq_SubstIrrel : forall (L:vars) (P:econtext) (phi:grade) (b1 a1 b2 a2:tm) (psi:grade),
     lc_tm a1 ->
     lc_tm a2 ->
      True  ->
      True  ->
      ( forall x , x \notin  L  -> DefEq  (  ( x ~ psi )  ++ P )  phi  ( open_tm_wrt_tm b1 (a_Var_f x) )   ( open_tm_wrt_tm b2 (a_Var_f x) )  )  ->
      not (  (  ( psi  <=  phi )  )  )  ->
     DefEq P phi  (open_tm_wrt_tm  b1   a1 )   (open_tm_wrt_tm  b2   a2 ) .

Inductive ValueType : tm -> Prop :=
 | ValueType_Type : forall (s:sort),
     ValueType (a_Type s)
 | ValueType_Unit :
     ValueType a_TyUnit
 | ValueType_Pi : forall (psi:grade) (A B:tm),
     lc_tm A ->
     lc_tm (a_Pi psi A B) ->
     ValueType (a_Pi psi A B)
 | ValueType_WSigma : forall (psi:grade) (A B:tm),
     lc_tm A ->
     lc_tm (a_WSigma psi A B) ->
     ValueType (a_WSigma psi A B)
 | ValueType_SSigma : forall (psi:grade) (A B:tm),
     lc_tm A ->
     lc_tm (a_SSigma psi A B) ->
     ValueType (a_SSigma psi A B)
 | ValueType_Sum : forall (A B:tm),
     lc_tm A ->
     lc_tm B ->
     ValueType (a_Sum A B).

Inductive Consistent : tm -> tm -> Prop :=
 | Consistent_a_Type : forall (s:sort),
     Consistent (a_Type s) (a_Type s)
 | Consistent_a_Unit :
     Consistent a_TyUnit a_TyUnit
 | Consistent_a_Pi : forall (psi:grade) (A B A' B':tm),
     lc_tm A ->
     lc_tm (a_Pi psi A B) ->
     lc_tm A' ->
     lc_tm (a_Pi psi A' B') ->
     Consistent  ( (a_Pi psi A B) )   ( (a_Pi psi A' B') )
 | Consistent_a_WSigma : forall (psi:grade) (A B A' B':tm),
     lc_tm A ->
     lc_tm (a_WSigma psi A B) ->
     lc_tm A' ->
     lc_tm (a_WSigma psi A' B') ->
     Consistent  ( (a_WSigma psi A B) )   ( (a_WSigma psi A' B') )
 | Consistent_a_SSigma : forall (psi:grade) (A B A' B':tm),
     lc_tm A ->
     lc_tm (a_SSigma psi A B) ->
     lc_tm A' ->
     lc_tm (a_SSigma psi A' B') ->
     Consistent  (a_SSigma psi A B)   (a_SSigma psi A' B')
 | Consistent_a_Sum : forall (A B A' B':tm),
     lc_tm A ->
     lc_tm B ->
     lc_tm A' ->
     lc_tm B' ->
     Consistent  ( (a_Sum A B) )   ( (a_Sum A' B') )
 | Consistent_a_Step_R : forall (a b:tm),
     lc_tm b ->
      not ( ValueType a )  ->
     Consistent a b
 | Consistent_a_Step_L : forall (a b:tm),
     lc_tm a ->
      not ( ValueType b )  ->
     Consistent a b.
