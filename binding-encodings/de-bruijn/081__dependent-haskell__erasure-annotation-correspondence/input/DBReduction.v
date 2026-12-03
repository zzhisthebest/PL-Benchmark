Require Export DBSyntax.

Inductive lc_constraint : nat -> constraint -> Prop :=    (* defn lc_constraint w *)
 | lc_Eq : forall (w:nat) (a b A:tm),
     (lc_tm w a) ->
     (lc_tm w b) ->
     (lc_tm w A) ->
     (lc_constraint w (Eq a b A))
with lc_co : nat -> co -> Prop :=    (* defn lc_co w *)
 | lc_g_Triv : forall (w:nat),
     (lc_co w g_Triv)
 | lc_g_Var_f : forall (w:nat) (c:covar),
     (lc_co w (g_Var_f c))
 | lc_g_Beta : forall (w:nat) (a b:tm),
     (lc_tm w a) ->
     (lc_tm w b) ->
     (lc_co w (g_Beta a b))
 | lc_g_Refl : forall (w:nat) (a:tm),
     (lc_tm w a) ->
     (lc_co w (g_Refl a))
 | lc_g_Refl2 : forall (w:nat) (a b:tm) (g:co),
     (lc_tm w a) ->
     (lc_tm w b) ->
     (lc_co w g) ->
     (lc_co w (g_Refl2 a b g))
 | lc_g_Sym : forall (w:nat) (g:co),
     (lc_co w g) ->
     (lc_co w (g_Sym g))
 | lc_g_Trans : forall (w:nat) (g1 g2:co),
     (lc_co w g1) ->
     (lc_co w g2) ->
     (lc_co w (g_Trans g1 g2))
 | lc_g_PiCong : forall (w:nat) (rho:relflag) (g1 g2:co),
     (lc_co w g1) ->
      (lc_co (S w) g2)  ->
     (lc_co w (g_PiCong rho g1 g2))
 | lc_g_AbsCong : forall (w:nat) (rho:relflag) (g1 g2:co),
     (lc_co w g1) ->
      (lc_co (S w) g2)  ->
     (lc_co w (g_AbsCong rho g1 g2))
 | lc_g_AppCong : forall (w:nat) (g1:co) (rho:relflag) (g2:co),
     (lc_co w g1) ->
     (lc_co w g2) ->
     (lc_co w (g_AppCong g1 rho g2))
 | lc_g_PiFst : forall (w:nat) (g:co),
     (lc_co w g) ->
     (lc_co w (g_PiFst g))
 | lc_g_CPiFst : forall (w:nat) (g:co),
     (lc_co w g) ->
     (lc_co w (g_CPiFst g))
 | lc_g_IsoSnd : forall (w:nat) (g:co),
     (lc_co w g) ->
     (lc_co w (g_IsoSnd g))
 | lc_g_PiSnd : forall (w:nat) (g1 g2:co),
     (lc_co w g1) ->
     (lc_co w g2) ->
     (lc_co w (g_PiSnd g1 g2))
 | lc_g_CPiCong : forall (w:nat) (g1 g3:co),
     (lc_co w g1) ->
      ( forall c , lc_co w  ( open_co_wrt_co g3 (g_Var_f c) )  )  ->
     (lc_co w (g_CPiCong g1 g3))
 | lc_g_CAbsCong : forall (w:nat) (g1 g3 g4:co),
     (lc_co w g1) ->
      ( forall c , lc_co w  ( open_co_wrt_co g3 (g_Var_f c) )  )  ->
     (lc_co w g4) ->
     (lc_co w (g_CAbsCong g1 g3 g4))
 | lc_g_CAppCong : forall (w:nat) (g g1 g2:co),
     (lc_co w g) ->
     (lc_co w g1) ->
     (lc_co w g2) ->
     (lc_co w (g_CAppCong g g1 g2))
 | lc_g_CPiSnd : forall (w:nat) (g g1 g2:co),
     (lc_co w g) ->
     (lc_co w g1) ->
     (lc_co w g2) ->
     (lc_co w (g_CPiSnd g g1 g2))
 | lc_g_Cast : forall (w:nat) (g1 g2:co),
     (lc_co w g1) ->
     (lc_co w g2) ->
     (lc_co w (g_Cast g1 g2))
 | lc_g_EqCong : forall (w:nat) (g1:co) (A:tm) (g2:co),
     (lc_co w g1) ->
     (lc_tm w A) ->
     (lc_co w g2) ->
     (lc_co w (g_EqCong g1 A g2))
 | lc_g_IsoConv : forall (w:nat) (phi1 phi2:constraint) (g:co),
     (lc_constraint w phi1) ->
     (lc_constraint w phi2) ->
     (lc_co w g) ->
     (lc_co w (g_IsoConv phi1 phi2 g))
 | lc_g_Eta : forall (w:nat) (a:tm),
     (lc_tm w a) ->
     (lc_co w (g_Eta a))
 | lc_g_Left : forall (w:nat) (g g':co),
     (lc_co w g) ->
     (lc_co w g') ->
     (lc_co w (g_Left g g'))
 | lc_g_Right : forall (w:nat) (g g':co),
     (lc_co w g) ->
     (lc_co w g') ->
     (lc_co w (g_Right g g'))
with lc_brs : nat -> brs -> Prop :=    (* defn lc_brs w *)
 | lc_br_None : forall (w:nat),
     (lc_brs w br_None)
 | lc_br_One : forall (w:nat) (K:datacon) (a:tm) (brs5:brs),
     (lc_tm w a) ->
     (lc_brs w brs5) ->
     (lc_brs w (br_One K a brs5))
with lc_tm : nat -> tm -> Prop :=    (* defn lc_tm w *)
 | lc_a_Star : forall (w:nat),
     (lc_tm w a_Star)
 | lc_a_Var : forall (w i:nat), i < w -> lc_tm w (a_Var i)
 | lc_a_Abs : forall (w:nat) (rho:relflag) (A b:tm),
     (lc_tm w A) ->
      (lc_tm (S w) b)  ->
     (lc_tm w (a_Abs rho A b))
 | lc_a_UAbs : forall (w:nat) (rho:relflag) (b:tm),
      (lc_tm (S w) b)  ->
     (lc_tm w (a_UAbs rho b))
 | lc_a_App : forall (w:nat) (a:tm) (rho:relflag) (b:tm),
     (lc_tm w a) ->
     (lc_tm w b) ->
     (lc_tm w (a_App a rho b))
 | lc_a_Fam : forall (w:nat) (F:tyfam),
     (lc_tm w (a_Fam F))
 | lc_a_Const : forall (w:nat) (T:const),
     (lc_tm w (a_Const T))
 | lc_a_Pi : forall (w:nat) (rho:relflag) (A B:tm),
     (lc_tm w A) ->
      (lc_tm (S w) B)  ->
     (lc_tm w (a_Pi rho A B))
 | lc_a_Conv : forall (w:nat) (a:tm) (g:co),
     (lc_tm w a) ->
     (lc_co w g) ->
     (lc_tm w (a_Conv a g))
 | lc_a_CPi : forall (w:nat) (phi:constraint) (B:tm),
     (lc_constraint w phi) ->
      ( forall c , lc_tm w  ( open_tm_wrt_co B (g_Var_f c) )  )  ->
     (lc_tm w (a_CPi phi B))
 | lc_a_CAbs : forall (w:nat) (phi:constraint) (b:tm),
     (lc_constraint w phi) ->
      ( forall c , lc_tm w  ( open_tm_wrt_co b (g_Var_f c) )  )  ->
     (lc_tm w (a_CAbs phi b))
 | lc_a_UCAbs : forall (w:nat) (b:tm),
      ( forall c , lc_tm w  ( open_tm_wrt_co b (g_Var_f c) )  )  ->
     (lc_tm w (a_UCAbs b))
 | lc_a_CApp : forall (w:nat) (a:tm) (g:co),
     (lc_tm w a) ->
     (lc_co w g) ->
     (lc_tm w (a_CApp a g))
 | lc_a_Bullet : forall (w:nat),
     (lc_tm w a_Bullet)
 | lc_a_DataCon : forall (w:nat) (K:datacon),
     (lc_tm w (a_DataCon K))
 | lc_a_Case : forall (w:nat) (a:tm) (brs5:brs),
     (lc_tm w a) ->
     (lc_brs w brs5) ->
     (lc_tm w (a_Case a brs5)).

Inductive CoercedValue : nat -> tm -> Prop :=    (* defn CoercedValue w *)
 | CV : forall (w:nat) (a:tm),
     Value w a ->
     CoercedValue w a
 | CC : forall (w:nat) (a:tm) (g:co),
     lc_co w g ->
     Value w a ->
     CoercedValue w  ( (a_Conv a g) )
with Value : nat -> tm -> Prop :=    (* defn Value w *)
 | Value_Star : forall (w:nat),
     Value w a_Star
 | Value_Pi : forall (w:nat) (rho:relflag) (A B:tm),
     lc_tm w A ->
     lc_tm w (a_Pi rho A B) ->
     Value w (a_Pi rho A B)
 | Value_CPi : forall (w:nat) (phi:constraint) (B:tm),
     lc_constraint w phi ->
     lc_tm w (a_CPi phi B) ->
     Value w (a_CPi phi B)
 | Value_AbsRel : forall (w:nat) (A a:tm),
     lc_tm w A ->
     lc_tm w (a_Abs Rel A a) ->
     Value w (a_Abs Rel A a)
 | Value_UAbsRel : forall (w:nat) (a:tm),
     lc_tm w (a_UAbs Rel a) ->
     Value w (a_UAbs Rel a)
 | Value_UAbsIrrel : forall (w:nat) (a:tm),
      (Value (S w) a)  ->
     Value w (a_UAbs Irrel a)
 | Value_AbsIrrel : forall (w:nat) (A a:tm),
     lc_tm w A ->
      (CoercedValue (S w) a)  ->
     Value w (a_Abs Irrel A a)
 | Value_CAbs : forall (w:nat) (phi:constraint) (a:tm),
     lc_constraint w phi ->
     lc_tm w (a_CAbs phi a) ->
     Value w (a_CAbs phi a)
 | Value_UCAbs : forall (w:nat) (a:tm),
     lc_tm w (a_UCAbs a) ->
     Value w (a_UCAbs a)
with value_type : nat -> tm -> Prop :=    (* defn value_type w *)
 | value_type_Star : forall (w:nat),
     value_type w a_Star
 | value_type_Pi : forall (w:nat) (rho:relflag) (A B:tm),
     lc_tm w A ->
     lc_tm w (a_Pi rho A B) ->
     value_type w (a_Pi rho A B)
 | value_type_CPi : forall (w:nat) (phi:constraint) (B:tm),
     lc_constraint w phi ->
     lc_tm w (a_CPi phi B) ->
     value_type w (a_CPi phi B).

(* defns Jconsistent *)
Inductive RhoCheck : relflag -> nat -> tm -> Prop :=
 | Rho_Rel : forall i a, True -> RhoCheck Rel i a
 | Rho_IrrRel : forall i a,
     inst_tm (fun j => if Nat.eqb i j then a_Star else a_Var j) a = a ->
     RhoCheck Irrel i a.

(* defns Jpar *)
Inductive Beta : nat -> tm -> tm -> Prop :=    (* defn Beta w *)
 | Beta_AppAbs : forall (w:nat) (rho:relflag) (v b:tm),
     lc_tm w b ->
     Value w  ( (a_UAbs rho v) )  ->
     Beta w (a_App  ( (a_UAbs rho v) )  rho b)  (open_tm_wrt_tm  v   b )
 | Beta_CAppCAbs : forall (w:nat) (a':tm),
     lc_tm w (a_UCAbs a') ->
     Beta w (a_CApp  ( (a_UCAbs a') )  g_Triv)  (open_tm_wrt_co  a'   g_Triv )
 | Beta_Axiom : forall (w:nat) (F:tyfam) (a A:tm),
      binds  F  (Ax  a A )   toplevel   ->
     Beta w (a_Fam F) a
with reduction_in_one : nat -> tm -> tm -> Prop :=    (* defn reduction_in_one w *)
 | E_AbsTerm : forall (w:nat) (a a':tm),
      (reduction_in_one (S w) a a')  ->
     reduction_in_one w (a_UAbs Irrel a) (a_UAbs Irrel a')
 | E_AppLeft : forall (w:nat) (a:tm) (rho:relflag) (b a':tm),
     lc_tm w b ->
     reduction_in_one w a a' ->
     reduction_in_one w (a_App a rho b) (a_App a' rho b)
 | E_CAppLeft : forall (w:nat) (a a':tm),
     reduction_in_one w a a' ->
     reduction_in_one w (a_CApp a g_Triv) (a_CApp a' g_Triv)
 | E_AppAbs : forall (w:nat) (rho:relflag) (v a:tm),
     lc_tm w a ->
     Value w  ( (a_UAbs rho v) )  ->
     reduction_in_one w (a_App  ( (a_UAbs rho v) )  rho a)  (open_tm_wrt_tm  v   a )
 | E_CAppCAbs : forall (w:nat) (b:tm),
     lc_tm w (a_UCAbs b) ->
     reduction_in_one w (a_CApp  ( (a_UCAbs b) )  g_Triv)  (open_tm_wrt_co  b   g_Triv )
 | E_Axiom : forall (w:nat) (F:tyfam) (a A:tm),
      binds  F  (Ax  a A )   toplevel   ->
     reduction_in_one w (a_Fam F) a
with reduction : nat -> tm -> tm -> Prop :=    (* defn reduction w *)
 | Equal : forall (w:nat) (a:tm),
     lc_tm w a ->
     reduction w a a
 | Step : forall (w:nat) (a a' b:tm),
     reduction_in_one w a b ->
     reduction w b a' ->
     reduction w a a'.
