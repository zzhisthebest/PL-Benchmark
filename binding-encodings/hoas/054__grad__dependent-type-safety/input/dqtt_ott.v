Require Import Metalib.Metatheory.

Require Export Metalib.LibLNgen.

Require Export usage_sig.

Require Export Binder.

Definition tmvar : Set := var.

Definition usage : Set := usage.

Inductive sort : Set :=
 | Tm (A:tm).

Definition D : Set := list ( atom * sort ).

Definition context : Set := list ( atom * (usage * sort ) ).

Inductive lc_tm : tm -> Prop :=
 | lc_a_TyUnit :
     (lc_tm a_TyUnit)
 | lc_a_TmUnit :
     (lc_tm a_TmUnit)
 | lc_a_letunitB : forall (a b B:tm),
     (lc_tm a) ->
     (lc_tm b) ->
     (lc_tm B) ->
     (lc_tm (a_letunitB a b B))
 | lc_a_Pi : forall (q:usage) (A:tm) (B:tm -> tm),
     Body B ->
     (lc_tm A) ->
      ( forall x , lc_tm  ( B (a_Var_f x) )  )  ->
     (lc_tm (a_Pi q A B))
 | lc_a_Lam : forall (q:usage) (A:tm) (a:tm -> tm),
     Body a ->
     (lc_tm A) ->
      ( forall x , lc_tm  ( a (a_Var_f x) )  )  ->
     (lc_tm (a_Lam q A a))
 | lc_a_App : forall (a b:tm),
     (lc_tm a) ->
     (lc_tm b) ->
     (lc_tm (a_App a b))
 | lc_a_Box : forall (q:usage) (A:tm),
     (lc_tm A) ->
     (lc_tm (a_Box q A))
 | lc_a_LetBoxB : forall (a:tm) (b:tm -> tm) (B:tm),
     Body b ->
     (lc_tm a) ->
      ( forall x , lc_tm  ( b (a_Var_f x) )  )  ->
     (lc_tm B) ->
     (lc_tm (a_LetBoxB a b B))
 | lc_a_Type :
     (lc_tm a_Type)
 | lc_a_Var_f : forall (x:tmvar),
     (lc_tm (a_Var_f x))
 | lc_a_box : forall (q:usage) (a:tm),
     (lc_tm a) ->
     (lc_tm (a_box q a))
 | lc_a_Let : forall (a:tm) (b:tm -> tm),
     Body b ->
     (lc_tm a) ->
      ( forall x , lc_tm  ( b (a_Var_f x) )  )  ->
     (lc_tm (a_Let a b))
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
 | lc_a_Case : forall (q:usage) (a b1 b2 B:tm),
     (lc_tm a) ->
     (lc_tm b1) ->
     (lc_tm b2) ->
     (lc_tm B) ->
     (lc_tm (a_Case q a b1 b2 B))
 | lc_a_Sigma : forall (q:usage) (A:tm) (B:tm -> tm),
     Body B ->
     (lc_tm A) ->
      ( forall x , lc_tm  ( B (a_Var_f x) )  )  ->
     (lc_tm (a_Sigma q A B))
 | lc_a_Tensor : forall (a b:tm),
     (lc_tm a) ->
     (lc_tm b) ->
     (lc_tm (a_Tensor a b))
 | lc_a_Spread : forall (a:tm) (b:tm -> tm) (B:tm),
     Body b ->
     (lc_tm a) ->
      ( forall x , lc_tm  ( b (a_Var_f x) )  )  ->
     (lc_tm B) ->
     (lc_tm (a_Spread a b B)).

Definition subst_tm_tm (u:tm) (x:tmvar) (t:tm) := replace x u t.

Parameter Beta : tm -> tm -> Prop.

Local Open Scope usage_scope.

Inductive Step : tm -> tm -> Prop :=
 | S_AppCong : forall (a b a':tm),
     lc_tm b ->
     Step a a' ->
     Step (a_App a b) (a_App a' b)
 | S_Beta : forall (q:usage) (A:tm) (a:tm -> tm) (b:tm),
     Body a ->
     lc_tm A ->
     lc_tm (a_Lam q A a) ->
     lc_tm b ->
     Step (a_App  ( (a_Lam q A a) )  b)  (a b )
 | S_UnitCong : forall (a b B a':tm),
     lc_tm b ->
     lc_tm B ->
     Step a a' ->
     Step (a_letunitB a b B) (a_letunitB a' b B)
 | S_UnitBeta : forall (b B:tm),
     lc_tm B ->
     lc_tm b ->
     Step (a_letunitB a_TmUnit b B) b
 | S_BoxCong : forall (a:tm) (b:tm -> tm) (B:tm) (a':tm),
     Body b ->
     lc_tm (a_LetBoxB a b B) ->
     lc_tm B ->
     Step a a' ->
     Step (a_LetBoxB a b B) (a_LetBoxB a' b B)
 | S_BoxBeta : forall (q:usage) (a:tm) (b:tm -> tm) (B:tm),
     Body b ->
     lc_tm (a_LetBoxB (a_box q a) b B) ->
     lc_tm B ->
     lc_tm a ->
     Step (a_LetBoxB (a_box q a) b B)  (b a )
 | S_CaseCong : forall (q:usage) (a b1 b2 B a':tm),
     lc_tm b1 ->
     lc_tm b2 ->
     lc_tm B ->
     Step a a' ->
     Step (a_Case q a b1 b2 B) (a_Case q a' b1 b2 B)
 | S_Case1Beta : forall (q:usage) (a b1 b2 B:tm),
     lc_tm b2 ->
     lc_tm B ->
     lc_tm b1 ->
     lc_tm a ->
     Step (a_Case q  ( (a_Inj1 a) )  b1 b2 B) (a_App b1 a)
 | S_Case2Beta : forall (q:usage) (a b1 b2 B:tm),
     lc_tm b1 ->
     lc_tm B ->
     lc_tm b2 ->
     lc_tm a ->
     Step (a_Case q  ( (a_Inj2 a) )  b1 b2 B) (a_App b2 a)
 | S_SpreadCong : forall (a:tm) (b:tm -> tm) (B:tm) (a':tm),
     Body b ->
     lc_tm (a_Spread a b B) ->
     lc_tm B ->
     Step a a' ->
     Step (a_Spread a b B) (a_Spread a' b B)
 | S_SpreadBeta : forall (a0:tm) (a1:tm) (b:tm -> tm) (B:tm),
     Body b ->
     lc_tm (a_Spread (a_Tensor a0 a1) b B) ->
     lc_tm B ->
     lc_tm a0 ->
     lc_tm a1 ->
     Step (a_Spread (a_Tensor a0 a1) b B) (a_App  (b a0 )  a1).

Inductive Typing : D -> context -> tm -> tm -> Prop :=
 | T_sub : forall (D5:D) (G2:context) (a A:tm) (G1:context),
     Typing D5 G1 a A ->
      ctx_sub  D5   G1   G2  ->
     Typing D5 G2 a A
 | T_type :
     Typing  nil   nil  a_Type a_Type
 | T_var : forall (D5:D) (x:tmvar) (A:tm) (G:context),
      ~ AtomSetImpl.In  x  (dom  D5 )  ->
     Typing D5 G A a_Type ->
     Typing  (  ( x  ~ Tm A )  ++ D5 )   (  ( x ~(  1  ,Tm  A ))  ++   (ctx_mul   0    G )   )  (a_Var_f x) A
 | T_weak : forall (D5:D) (x:tmvar) (A:tm) (G1:context) (a B:tm) (G2:context),
      ~ AtomSetImpl.In  x  (dom  D5 )  ->
     Typing D5 G1 a B ->
     Typing D5 G2 A a_Type ->
     Typing  (  ( x  ~ Tm A )  ++ D5 )   (  ( x ~(  0  ,Tm  A ))  ++ G1 )  a B
 | T_pi : forall (L:vars) (D5:D) (G1 G2:context) (q:usage) (A:tm) (B:tm -> tm) (r:usage),
     Body B ->
     Typing D5 G1 A a_Type ->
      ( forall x , x \notin  L  -> Typing  (  ( x  ~ Tm A )  ++ D5 )   (  ( x ~( r ,Tm  A ))  ++ G2 )   ( B (a_Var_f x) )  a_Type )  ->
     Typing D5  (ctx_plus  G1   G2 )  (a_Pi q A B) a_Type
 | T_lam : forall (L:vars) (D5:D) (G1:context) (q:usage) (A:tm) (a:tm -> tm) (B:tm -> tm) (G2:context),
     Body a -> Body B ->
      ( forall x , x \notin  L  -> Typing  (  ( x  ~ Tm A )  ++ D5 )   (  ( x ~( q ,Tm  A ))  ++ G1 )   ( a (a_Var_f x) )   ( B (a_Var_f x) )  )  ->
     Typing D5 G2 A a_Type ->
     Typing D5 G1 (a_Lam q A a) (a_Pi q A B)
 | T_app : forall (D5:D) (G1:context) (q:usage) (G2:context) (a:tm) (b:tm) (B:tm -> tm) (A:tm),
     Body B ->
     Typing D5 G1 a (a_Pi q A B) ->
     Typing D5 G2 b A ->
     Typing D5  (ctx_plus  G1     (ctx_mul  q   G2 )   )  (a_App a b)  (B b )
 | T_conv : forall (D5:D) (G1:context) (a B A:tm) (G2:context),
     Typing D5 G1 a A ->
     Typing D5 G2 B a_Type ->
      Beta  A   B  ->
     Typing D5 G1 a B
 | T_unit :
     Typing  nil   nil  a_TmUnit a_TyUnit
 | T_Unit :
     Typing  nil   nil  a_TyUnit a_Type
 | T_UnitE : forall (L:vars) (D5:D) (G1 G2:context) (a:tm) (b:tm) (r:usage) (B:tm -> tm) (B1:tm) (G3:context),
     Body B ->
     Typing D5 G1 a a_TyUnit ->
      B1 =  (B a_TmUnit )   ->
     Typing D5 G2 b B1 ->
      ( forall y , y \notin  L  -> Typing  (  ( y  ~ Tm a_TyUnit )  ++ D5 )   (  ( y ~( r ,Tm  a_TyUnit ))  ++ G3 )   ( B (a_Var_f y) )  a_Type )  ->
     Typing D5  (ctx_plus  G1   G2 )  (a_letunitB a b  ( (a_Lam r a_TyUnit B) ) )  (B a )
 | T_Box : forall (D5:D) (G:context) (q:usage) (A:tm),
     Typing D5 G A a_Type ->
     Typing D5 G (a_Box q A) a_Type
 | T_box : forall (D5:D) (q:usage) (G:context) (a A:tm),
     Typing D5 G a A ->
     Typing D5  (ctx_mul  q   G )  (a_box q a) (a_Box q A)
 | T_letbox : forall (L:vars) (D5:D) (G1 G2:context) (a:tm) (b:tm -> tm) (r q:usage) (A:tm) (B:tm -> tm) (G3:context),
     Body b -> Body B ->
     Typing D5 G1 a (a_Box q A) ->
      ( forall x , x \notin  L  -> Typing  (  ( x  ~ Tm A )  ++ D5 )   (  ( x ~( q ,Tm  A ))  ++ G2 )   ( b (a_Var_f x) )   (B (a_box q (a_Var_f x)) )  )  ->
      ( forall y , y \notin  L  -> Typing  (  ( y  ~ Tm (a_Box q A) )  ++ D5 )   (  ( y ~( r ,Tm  (a_Box q A) ))  ++ G3 )   ( B (a_Var_f y) )  a_Type )  ->
     Typing D5  (ctx_plus  G1   G2 )  (a_LetBoxB a b  ( (a_Lam r (a_Box q A) B) ) )  (B a )
 | T_sum : forall (D5:D) (G1 G2:context) (A1 A2:tm),
     Typing D5 G1 A1 a_Type ->
     Typing D5 G2 A2 a_Type ->
     Typing D5  (ctx_plus  G1   G2 )  (a_Sum A1 A2) a_Type
 | T_inj1 : forall (D5:D) (G:context) (a A1 A2:tm) (G1:context),
     Typing D5 G a A1 ->
     Typing D5 G1 A2 a_Type ->
     Typing D5 G (a_Inj1 a) (a_Sum A1 A2)
 | T_inj2 : forall (D5:D) (G:context) (a A1 A2:tm) (G1:context),
     Typing D5 G a A2 ->
     Typing D5 G1 A1 a_Type ->
     Typing D5 G (a_Inj2 a) (a_Sum A1 A2)
 | T_case : forall (L:vars) (D5:D) (q:usage) (G1 G2:context) (a:tm) (b1:tm) (b2:tm) (r:usage) (A1:tm) (A2:tm) (B:tm -> tm) (B1:tm -> tm) (B2:tm -> tm) (G3:context),
     Body B1 -> Body B -> Body B2 ->
      (  1   <=  q )  ->
     Typing D5 G1 a (a_Sum A1 A2) ->
      ( forall x , x \notin  L  ->   ( B1 (a_Var_f x) )  =   (B (a_Inj1 (a_Var_f x)) )    )  ->
      ( forall x , x \notin  L  ->   ( B2 (a_Var_f x) )  =   (B (a_Inj2 (a_Var_f x)) )    )  ->
     Typing D5 G2 b1 (a_Pi q A1 B1) ->
     Typing D5 G2 b2 (a_Pi q A2 B2) ->
      ( forall y , y \notin  L  -> Typing  (  ( y  ~ Tm (a_Sum A1 A2) )  ++ D5 )   (  ( y ~( r ,Tm  (a_Sum A1 A2) ))  ++ G3 )   ( B (a_Var_f y) )  a_Type )  ->
     Typing D5  (ctx_plus    (ctx_mul  q   G1 )     G2 )  (a_Case q a b1 b2  ( (a_Lam r (a_Sum A1 A2) B) ) )  (B a )
 | T_Sigma : forall (L:vars) (D5:D) (G1 G2:context) (q:usage) (A:tm) (B:tm -> tm) (r:usage),
     Body B ->
     Typing D5 G1 A a_Type ->
      ( forall x , x \notin  L  -> Typing  (  ( x  ~ Tm A )  ++ D5 )   (  ( x ~( r ,Tm  A ))  ++ G2 )   ( B (a_Var_f x) )  a_Type )  ->
     Typing D5  (ctx_plus  G1   G2 )  (a_Sigma q A B) a_Type
 | T_Tensor : forall (L:vars) (D5:D) (q:usage) (G1 G2:context) (a:tm) (b:tm) (A:tm) (B:tm -> tm) (G3:context) (r:usage),
     Body B ->
     Typing D5 G1 a A ->
     Typing D5 G2 b  (B a )  ->
      ( forall x , x \notin  L  -> Typing  (  ( x  ~ Tm A )  ++ D5 )   (  ( x ~( r ,Tm  A ))  ++ G3 )   ( B (a_Var_f x) )  a_Type )  ->
     Typing D5  (ctx_plus    (ctx_mul  q   G1 )     G2 )  (a_Tensor a b) (a_Sigma q A B)
 | T_Spread : forall (L:vars) (D5:D) (G1 G2:context) (a:tm) (b:tm -> tm) (r:usage) (A:tm) (B:tm -> tm) (q:usage) (A1:tm) (A2:tm -> tm) (G3:context),
     Body b -> Body A2 -> Body B ->
      A = (a_Sigma q A1 A2)  ->
     Typing D5 G1 a A ->
      ( forall x , x \notin L ->
        forall y, y \notin L \u {{x}} ->
           Typing  ((x ~ Tm A1) ++ D5) ((x ~( q ,Tm A1 )) ++ G2 ) (b (a_Var_f x))
               (a_Pi 1 (A2 (a_Var_f x))
                     (fun z=> replace y z (B (a_Tensor (a_Var_f x) (a_Var_f y))))))  ->
      ( forall y , y \notin L -> Typing (y ~ Tm A ++ D5)  ((y ~(r , Tm A)) ++ G3)  (B (a_Var_f y)) a_Type)  ->
     Typing D5  (ctx_plus G1 G2)  (a_Spread a b  (a_Lam r A B))  (B a) .
