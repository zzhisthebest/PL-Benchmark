Require Export Binding.
Inductive sort : Set :=  (*r binding classifier *)
 | Tm (A:tm)
 | Co (phi:constraint).

Inductive sig_sort : Set :=  (*r signature classifier *)
 | Cs (A:tm)
 | Ax (a:tm) (A:tm).

Definition context : Set := list ( atom * sort ).

Definition available_props : Type := atoms.

Definition sig : Set := list (atom * sig_sort).

Definition alpha_sort s s' := match s,s' with
 | Tm t,Tm u=>alpha_tm t u | Co p,Co q=>alpha_constraint p q | _,_=>False end.
Definition alpha_context (g h:context) :=
 List.Forall2 (fun a b:atom*sort => fst a=fst b /\ alpha_sort (snd a) (snd b)) g h.

Inductive lc_constraint : constraint -> Prop :=    (* defn lc_constraint *)
 | lc_Eq : forall (a b A:tm),
     (lc_tm a) ->
     (lc_tm b) ->
     (lc_tm A) ->
     (lc_constraint (Eq a b A))
with lc_co : co -> Prop :=    (* defn lc_co *)
 | lc_g_Triv :
     (lc_co g_Triv)
 | lc_g_Var_f : forall (c:covar),
     (lc_co (g_Var_f c))
 | lc_g_Beta : forall (a b:tm),
     (lc_tm a) ->
     (lc_tm b) ->
     (lc_co (g_Beta a b))
 | lc_g_Refl : forall (a:tm),
     (lc_tm a) ->
     (lc_co (g_Refl a))
 | lc_g_Refl2 : forall (a b:tm) (g:co),
     (lc_tm a) ->
     (lc_tm b) ->
     (lc_co g) ->
     (lc_co (g_Refl2 a b g))
 | lc_g_Sym : forall (g:co),
     (lc_co g) ->
     (lc_co (g_Sym g))
 | lc_g_Trans : forall (g1 g2:co),
     (lc_co g1) ->
     (lc_co g2) ->
     (lc_co (g_Trans g1 g2))
 | lc_g_PiCong : forall (bn_g2:atom) (rho:relflag) (g1 g2:co),
     (lc_co g1) ->
      ( forall x , lc_co  ( instantiate_co bn_g2 g2 (a_Var_f x) )  )  ->
     (lc_co (g_PiCong rho g1 bn_g2 g2))
 | lc_g_AbsCong : forall (bn_g2:atom) (rho:relflag) (g1 g2:co),
     (lc_co g1) ->
      ( forall x , lc_co  ( instantiate_co bn_g2 g2 (a_Var_f x) )  )  ->
     (lc_co (g_AbsCong rho g1 bn_g2 g2))
 | lc_g_AppCong : forall (g1:co) (rho:relflag) (g2:co),
     (lc_co g1) ->
     (lc_co g2) ->
     (lc_co (g_AppCong g1 rho g2))
 | lc_g_PiFst : forall (g:co),
     (lc_co g) ->
     (lc_co (g_PiFst g))
 | lc_g_CPiFst : forall (g:co),
     (lc_co g) ->
     (lc_co (g_CPiFst g))
 | lc_g_IsoSnd : forall (g:co),
     (lc_co g) ->
     (lc_co (g_IsoSnd g))
 | lc_g_PiSnd : forall (g1 g2:co),
     (lc_co g1) ->
     (lc_co g2) ->
     (lc_co (g_PiSnd g1 g2))
 | lc_g_CPiCong : forall (g1 g3:co),
     (lc_co g1) ->
      ( forall c , lc_co  ( open_co_wrt_co g3 (g_Var_f c) )  )  ->
     (lc_co (g_CPiCong g1 g3))
 | lc_g_CAbsCong : forall (g1 g3 g4:co),
     (lc_co g1) ->
      ( forall c , lc_co  ( open_co_wrt_co g3 (g_Var_f c) )  )  ->
     (lc_co g4) ->
     (lc_co (g_CAbsCong g1 g3 g4))
 | lc_g_CAppCong : forall (g g1 g2:co),
     (lc_co g) ->
     (lc_co g1) ->
     (lc_co g2) ->
     (lc_co (g_CAppCong g g1 g2))
 | lc_g_CPiSnd : forall (g g1 g2:co),
     (lc_co g) ->
     (lc_co g1) ->
     (lc_co g2) ->
     (lc_co (g_CPiSnd g g1 g2))
 | lc_g_Cast : forall (g1 g2:co),
     (lc_co g1) ->
     (lc_co g2) ->
     (lc_co (g_Cast g1 g2))
 | lc_g_EqCong : forall (g1:co) (A:tm) (g2:co),
     (lc_co g1) ->
     (lc_tm A) ->
     (lc_co g2) ->
     (lc_co (g_EqCong g1 A g2))
 | lc_g_IsoConv : forall (phi1 phi2:constraint) (g:co),
     (lc_constraint phi1) ->
     (lc_constraint phi2) ->
     (lc_co g) ->
     (lc_co (g_IsoConv phi1 phi2 g))
 | lc_g_Eta : forall (a:tm),
     (lc_tm a) ->
     (lc_co (g_Eta a))
 | lc_g_Left : forall (g g':co),
     (lc_co g) ->
     (lc_co g') ->
     (lc_co (g_Left g g'))
 | lc_g_Right : forall (g g':co),
     (lc_co g) ->
     (lc_co g') ->
     (lc_co (g_Right g g'))
with lc_brs : brs -> Prop :=    (* defn lc_brs *)
 | lc_br_None :
     (lc_brs br_None)
 | lc_br_One : forall (K:datacon) (a:tm) (brs5:brs),
     (lc_tm a) ->
     (lc_brs brs5) ->
     (lc_brs (br_One K a brs5))
with lc_tm : tm -> Prop :=    (* defn lc_tm *)
 | lc_a_Star :
     (lc_tm a_Star)
 | lc_a_Var_f : forall (x:tmvar),
     (lc_tm (a_Var_f x))
 | lc_a_Abs : forall (bn_b:atom) (rho:relflag) (A b:tm),
     (lc_tm A) ->
      ( forall x , lc_tm  ( instantiate_tm bn_b b (a_Var_f x) )  )  ->
     (lc_tm (a_Abs rho A bn_b b))
 | lc_a_UAbs : forall (bn_b:atom) (rho:relflag) (b:tm),
      ( forall x , lc_tm  ( instantiate_tm bn_b b (a_Var_f x) )  )  ->
     (lc_tm (a_UAbs rho bn_b b))
 | lc_a_App : forall (a:tm) (rho:relflag) (b:tm),
     (lc_tm a) ->
     (lc_tm b) ->
     (lc_tm (a_App a rho b))
 | lc_a_Fam : forall (F:tyfam),
     (lc_tm (a_Fam F))
 | lc_a_Const : forall (T:const),
     (lc_tm (a_Const T))
 | lc_a_Pi : forall (bn_B:atom) (rho:relflag) (A B:tm),
     (lc_tm A) ->
      ( forall x , lc_tm  ( instantiate_tm bn_B B (a_Var_f x) )  )  ->
     (lc_tm (a_Pi rho A bn_B B))
 | lc_a_Conv : forall (a:tm) (g:co),
     (lc_tm a) ->
     (lc_co g) ->
     (lc_tm (a_Conv a g))
 | lc_a_CPi : forall (phi:constraint) (B:tm),
     (lc_constraint phi) ->
      ( forall c , lc_tm  ( open_tm_wrt_co B (g_Var_f c) )  )  ->
     (lc_tm (a_CPi phi B))
 | lc_a_CAbs : forall (phi:constraint) (b:tm),
     (lc_constraint phi) ->
      ( forall c , lc_tm  ( open_tm_wrt_co b (g_Var_f c) )  )  ->
     (lc_tm (a_CAbs phi b))
 | lc_a_UCAbs : forall (b:tm),
      ( forall c , lc_tm  ( open_tm_wrt_co b (g_Var_f c) )  )  ->
     (lc_tm (a_UCAbs b))
 | lc_a_CApp : forall (a:tm) (g:co),
     (lc_tm a) ->
     (lc_co g) ->
     (lc_tm (a_CApp a g))
 | lc_a_Bullet :
     (lc_tm a_Bullet)
 | lc_a_DataCon : forall (K:datacon),
     (lc_tm (a_DataCon K))
 | lc_a_Case : forall (a:tm) (brs5:brs),
     (lc_tm a) ->
     (lc_brs brs5) ->
     (lc_tm (a_Case a brs5)).

(* defns LC_sort *)
Fixpoint fv_tm_tm_tm  (e:tm) {struct e} : atoms := match e with
 | a_Star => empty
 | a_Dangling p0 => empty
 | a_Var_f p0 => singleton p0
 | a_Abs p0 p1 binder p2 => (union (fv_tm_tm_tm p1) (remove binder (fv_tm_tm_tm p2)))
 | a_UAbs p0 binder p1 => (remove binder (fv_tm_tm_tm p1))
 | a_App p0 p1 p2 => (union (fv_tm_tm_tm p0) (fv_tm_tm_tm p2))
 | a_Fam p0 => empty
 | a_Const p0 => empty
 | a_Pi p0 p1 binder p2 => (union (fv_tm_tm_tm p1) (remove binder (fv_tm_tm_tm p2)))
 | a_Conv p0 p1 => (union (fv_tm_tm_tm p0) (fv_tm_tm_co p1))
 | a_CPi p0 p1 => (union (fv_tm_tm_constraint p0) (fv_tm_tm_tm p1))
 | a_CAbs p0 p1 => (union (fv_tm_tm_constraint p0) (fv_tm_tm_tm p1))
 | a_UCAbs p0 => (fv_tm_tm_tm p0)
 | a_CApp p0 p1 => (union (fv_tm_tm_tm p0) (fv_tm_tm_co p1))
 | a_Bullet => empty
 | a_DataCon p0 => empty
 | a_Case p0 p1 => (union (fv_tm_tm_tm p0) (fv_tm_tm_brs p1))
 end
with fv_tm_tm_brs  (e:brs) {struct e} : atoms := match e with
 | br_None => empty
 | br_One p0 p1 p2 => (union (fv_tm_tm_tm p1) (fv_tm_tm_brs p2))
 end
with fv_tm_tm_co  (e:co) {struct e} : atoms := match e with
 | g_Triv => empty
 | g_Var_b p0 => empty
 | g_Var_f p0 => empty
 | g_Beta p0 p1 => (union (fv_tm_tm_tm p0) (fv_tm_tm_tm p1))
 | g_Refl p0 => (fv_tm_tm_tm p0)
 | g_Refl2 p0 p1 p2 => (union (union (fv_tm_tm_tm p0) (fv_tm_tm_tm p1)) (fv_tm_tm_co p2))
 | g_Sym p0 => (fv_tm_tm_co p0)
 | g_Trans p0 p1 => (union (fv_tm_tm_co p0) (fv_tm_tm_co p1))
 | g_PiCong p0 p1 binder p2 => (union (fv_tm_tm_co p1) (remove binder (fv_tm_tm_co p2)))
 | g_AbsCong p0 p1 binder p2 => (union (fv_tm_tm_co p1) (remove binder (fv_tm_tm_co p2)))
 | g_AppCong p0 p1 p2 => (union (fv_tm_tm_co p0) (fv_tm_tm_co p2))
 | g_PiFst p0 => (fv_tm_tm_co p0)
 | g_CPiFst p0 => (fv_tm_tm_co p0)
 | g_IsoSnd p0 => (fv_tm_tm_co p0)
 | g_PiSnd p0 p1 => (union (fv_tm_tm_co p0) (fv_tm_tm_co p1))
 | g_CPiCong p0 p1 => (union (fv_tm_tm_co p0) (fv_tm_tm_co p1))
 | g_CAbsCong p0 p1 p2 => (union (union (fv_tm_tm_co p0) (fv_tm_tm_co p1)) (fv_tm_tm_co p2))
 | g_CAppCong p0 p1 p2 => (union (union (fv_tm_tm_co p0) (fv_tm_tm_co p1)) (fv_tm_tm_co p2))
 | g_CPiSnd p0 p1 p2 => (union (union (fv_tm_tm_co p0) (fv_tm_tm_co p1)) (fv_tm_tm_co p2))
 | g_Cast p0 p1 => (union (fv_tm_tm_co p0) (fv_tm_tm_co p1))
 | g_EqCong p0 p1 p2 => (union (union (fv_tm_tm_co p0) (fv_tm_tm_tm p1)) (fv_tm_tm_co p2))
 | g_IsoConv p0 p1 p2 => (union (union (fv_tm_tm_constraint p0) (fv_tm_tm_constraint p1)) (fv_tm_tm_co p2))
 | g_Eta p0 => (fv_tm_tm_tm p0)
 | g_Left p0 p1 => (union (fv_tm_tm_co p0) (fv_tm_tm_co p1))
 | g_Right p0 p1 => (union (fv_tm_tm_co p0) (fv_tm_tm_co p1))
 end
with fv_tm_tm_constraint  (e:constraint) {struct e} : atoms := match e with
 | Eq p0 p1 p2 => (union (union (fv_tm_tm_tm p0) (fv_tm_tm_tm p1)) (fv_tm_tm_tm p2))
 end.

Fixpoint erase_tm (a : tm) : tm :=
   match a with
   | a_Star    => a_Star
   | a_Dangling n => a_Dangling n
   | a_Var_f x => a_Var_f x
   | a_Abs rho A bn b => a_UAbs rho bn (erase_tm b)
   | a_UAbs rho bn b => a_UAbs rho bn (erase_tm b)
   | a_App a Rel b => a_App (erase_tm a) Rel (erase_tm b)
   | a_App a Irrel b => a_App (erase_tm a) Irrel a_Bullet
   | a_Const T => a_Const T
   | a_Fam F => a_Fam F
   | a_Pi rho A bn B => a_Pi rho (erase_tm A) bn (erase_tm B)
   | a_Conv a _ => erase_tm a
   | a_CPi phi B => a_CPi (erase_constraint phi) (erase_tm B)
   | a_CAbs phi b => a_UCAbs (erase_tm b)
   | a_UCAbs b => a_UCAbs (erase_tm b)
   | a_CApp a g => a_CApp (erase_tm a) g_Triv
   | a_DataCon K => a_Star  (* a_DataCon K *)
   | a_Case a brs => a_Star (* a_Case (erase_tm a) (erase_brs brs) *)
   | a_Bullet => a_Bullet
   end
with erase_brs (x : brs) : brs :=
   match x with
   | br_None => br_None
   | br_One k a y => br_One k (erase_tm a) (erase_brs y)
   end
with erase_constraint (phi : constraint) : constraint :=
   match phi with
   | Eq A B A1 => Eq (erase_tm A) (erase_tm B) (erase_tm A1)
   end.

Definition erase_sort s :=
 match s with
 | Tm a => Tm (erase_tm a)
 | Co p => Co (erase_constraint p)
end.

Definition erase_csort s :=
 match s with
 | Cs a   => Cs (erase_tm a)
 | Ax a A => Ax (erase_tm a) (erase_tm A)
end.

Definition erase_context G := map erase_sort G.
Definition erase_sig S := map erase_csort S.

(* -------------- A specific signature with Fix ------------ *)
Definition Fix : atom := proj1_sig (atom_fresh empty).

Definition fix_arg := proj1_sig (atom_fresh (singleton Fix)).
Definition fix_pi_arg := proj1_sig (atom_fresh (add fix_arg (singleton Fix))).
Definition FixDef : tm :=
 a_Abs Irrel a_Star Fix (a_Abs Rel (a_Pi Rel (a_Var_f Fix) fix_pi_arg (a_Var_f Fix)) fix_arg
  (a_App (a_Var_f fix_arg) Rel (a_App (a_App (a_Fam Fix) Irrel (a_Var_f Fix)) Rel (a_Var_f fix_arg)))).
Definition FixTy : tm :=
 a_Pi Irrel a_Star Fix (a_Pi Rel (a_Pi Rel (a_Var_f Fix) fix_pi_arg (a_Var_f Fix)) fix_arg (a_Var_f Fix)).

Definition an_toplevel : sig := Fix ~ Ax FixDef FixTy.

Definition toplevel : sig := erase_sig an_toplevel.

(** definitions *)

(* defns JValue *)
Inductive CoercedValue : tm -> Prop :=    (* defn CoercedValue *)
 | CV : forall (a:tm),
     Value a ->
     CoercedValue a
 | CC : forall (a:tm) (g:co),
     lc_co g ->
     Value a ->
     CoercedValue  ( (a_Conv a g) )
with Value : tm -> Prop :=    (* defn Value *)
 | Value_Star :
     Value a_Star
 | Value_Pi : forall (bn_B:atom) (rho:relflag) (A B:tm),
     lc_tm A ->
     lc_tm (a_Pi rho A bn_B B) ->
     Value (a_Pi rho A bn_B B)
 | Value_CPi : forall (phi:constraint) (B:tm),
     lc_constraint phi ->
     lc_tm (a_CPi phi B) ->
     Value (a_CPi phi B)
 | Value_AbsRel : forall (bn_a:atom) (A a:tm),
     lc_tm A ->
     lc_tm (a_Abs Rel A bn_a a) ->
     Value (a_Abs Rel A bn_a a)
 | Value_UAbsRel : forall (bn_a:atom) (a:tm),
     lc_tm (a_UAbs Rel bn_a a) ->
     Value (a_UAbs Rel bn_a a)
 | Value_UAbsIrrel : forall (bn_a:atom) (L:vars) (a:tm),
      ( forall x , x \notin  L  -> Value  ( instantiate_tm bn_a a (a_Var_f x) )  )  ->
     Value (a_UAbs Irrel bn_a a)
 | Value_AbsIrrel : forall (bn_a:atom) (L:vars) (A a:tm),
     lc_tm A ->
      ( forall x , x \notin  L  -> CoercedValue  ( instantiate_tm bn_a a (a_Var_f x) )  )  ->
     Value (a_Abs Irrel A bn_a a)
 | Value_CAbs : forall (phi:constraint) (a:tm),
     lc_constraint phi ->
     lc_tm (a_CAbs phi a) ->
     Value (a_CAbs phi a)
 | Value_UCAbs : forall (a:tm),
     lc_tm (a_UCAbs a) ->
     Value (a_UCAbs a)
with value_type : tm -> Prop :=    (* defn value_type *)
 | value_type_Star :
     value_type a_Star
 | value_type_Pi : forall (bn_B:atom) (rho:relflag) (A B:tm),
     lc_tm A ->
     lc_tm (a_Pi rho A bn_B B) ->
     value_type (a_Pi rho A bn_B B)
 | value_type_CPi : forall (phi:constraint) (B:tm),
     lc_constraint phi ->
     lc_tm (a_CPi phi B) ->
     value_type (a_CPi phi B).

(* defns Jconsistent *)
Inductive RhoCheck : relflag -> tmvar -> tm -> Prop :=    (* defn RhoCheck *)
 | Rho_Rel : forall (x:tmvar) (A:tm),
      True  ->
     RhoCheck Rel x A
 | Rho_IrrRel : forall (x:tmvar) (A:tm),
      x  \notin fv_tm_tm_tm  A  ->
     RhoCheck Irrel x A.

(* defns Jpar *)
Inductive Beta : tm -> tm -> Prop :=    (* defn Beta *)
 | Beta_AppAbs : forall (bn_v:atom) (rho:relflag) (v b:tm),
     lc_tm b ->
     Value  ( (a_UAbs rho bn_v v) )  ->
     Beta (a_App  ( (a_UAbs rho bn_v v) )  rho b)  (instantiate_tm bn_v v   b )
 | Beta_CAppCAbs : forall (a':tm),
     lc_tm (a_UCAbs a') ->
     Beta (a_CApp  ( (a_UCAbs a') )  g_Triv)  (open_tm_wrt_co  a'   g_Triv )
 | Beta_Axiom : forall (F:tyfam) (a A:tm),
      binds  F  (Ax  a A )   toplevel   ->
     Beta (a_Fam F) a
 | Beta_alpha : forall (v0 w0:tm) (v1 w1:tm),
    alpha_tm v0 w0 -> alpha_tm v1 w1 ->
    Beta w0 w1 -> Beta v0 v1

with reduction_in_one : tm -> tm -> Prop :=    (* defn reduction_in_one *)
 | E_AbsTerm : forall (bn_a bn_a':atom) (L:vars) (a a':tm),
      ( forall x , x \notin  L  -> reduction_in_one  ( instantiate_tm bn_a a (a_Var_f x) )   ( instantiate_tm bn_a' a' (a_Var_f x) )  )  ->
     reduction_in_one (a_UAbs Irrel bn_a a) (a_UAbs Irrel bn_a' a')
 | E_AppLeft : forall (a:tm) (rho:relflag) (b a':tm),
     lc_tm b ->
     reduction_in_one a a' ->
     reduction_in_one (a_App a rho b) (a_App a' rho b)
 | E_CAppLeft : forall (a a':tm),
     reduction_in_one a a' ->
     reduction_in_one (a_CApp a g_Triv) (a_CApp a' g_Triv)
 | E_AppAbs : forall (bn_v:atom) (rho:relflag) (v a:tm),
     lc_tm a ->
     Value  ( (a_UAbs rho bn_v v) )  ->
     reduction_in_one (a_App  ( (a_UAbs rho bn_v v) )  rho a)  (instantiate_tm bn_v v   a )
 | E_CAppCAbs : forall (b:tm),
     lc_tm (a_UCAbs b) ->
     reduction_in_one (a_CApp  ( (a_UCAbs b) )  g_Triv)  (open_tm_wrt_co  b   g_Triv )
 | E_Axiom : forall (F:tyfam) (a A:tm),
      binds  F  (Ax  a A )   toplevel   ->
     reduction_in_one (a_Fam F) a
 | reduction_in_one_alpha : forall (v0 w0:tm) (v1 w1:tm),
    alpha_tm v0 w0 -> alpha_tm v1 w1 ->
    reduction_in_one w0 w1 -> reduction_in_one v0 v1

with reduction : tm -> tm -> Prop :=    (* defn reduction *)
 | Equal : forall (a:tm),
     lc_tm a ->
     reduction a a
 | Step : forall (a a' b:tm),
     reduction_in_one a b ->
     reduction b a' ->
     reduction a a'
 | reduction_alpha : forall (v0 w0:tm) (v1 w1:tm),
    alpha_tm v0 w0 -> alpha_tm v1 w1 ->
    reduction w0 w1 -> reduction v0 v1
.

(* defns Jett *)
Inductive PropWff : context -> constraint -> Prop :=    (* defn PropWff *)
 | E_Wff : forall (G:context) (a b A:tm),
     Typing G a A ->
     Typing G b A ->
      ( Typing G A a_Star )  ->
     PropWff G (Eq a b A)
 | PropWff_alpha : forall (v0 w0:context) (v1 w1:constraint),
    alpha_context v0 w0 -> alpha_constraint v1 w1 ->
    PropWff w0 w1 -> PropWff v0 v1

with Typing : context -> tm -> tm -> Prop :=    (* defn Typing *)
 | E_Star : forall (G:context),
     Ctx G ->
     Typing G a_Star a_Star
 | E_Var : forall (G:context) (x:tmvar) (A:tm),
     Ctx G ->
      binds  x  (Tm  A )  G  ->
     Typing G (a_Var_f x) A
 | E_Pi : forall (bn_B:atom) (L:vars) (G:context) (rho:relflag) (A B:tm),
      ( forall x , x \notin  L  -> Typing  (( x ~ Tm  A ) ++  G )   ( instantiate_tm bn_B B (a_Var_f x) )  a_Star )  ->
      ( Typing G A a_Star )  ->
     Typing G (a_Pi rho A bn_B B) a_Star
 | E_Abs : forall (bn_a bn_B:atom) (L:vars) (G:context) (rho:relflag) (a A B:tm),
      ( forall x , x \notin  L  -> Typing  (( x ~ Tm  A ) ++  G )   ( instantiate_tm bn_a a (a_Var_f x) )   ( instantiate_tm bn_B B (a_Var_f x) )  )  ->
      ( Typing G A a_Star )  ->
      ( forall x , x \notin  L  -> RhoCheck rho x  ( instantiate_tm bn_a a (a_Var_f x) )  )  ->
     Typing G (a_UAbs rho bn_a a) (a_Pi rho A bn_B B)
 | E_App : forall (bn_B:atom) (G:context) (b a B A:tm),
     Typing G b (a_Pi Rel A bn_B B) ->
     Typing G a A ->
     Typing G (a_App b Rel a)  (instantiate_tm bn_B B   a )
 | E_IApp : forall (bn_B:atom) (G:context) (b B a A:tm),
     Typing G b (a_Pi Irrel A bn_B B) ->
     Typing G a A ->
     Typing G (a_App b Irrel a_Bullet)  (instantiate_tm bn_B B   a )
 | E_Conv : forall (G:context) (a B A:tm),
     Typing G a A ->
     DefEq G  (dom  G )  A B a_Star ->
      ( Typing G B a_Star )  ->
     Typing G a B
 | E_CPi : forall (L:vars) (G:context) (phi:constraint) (B:tm),
      ( forall c , c \notin  L  -> Typing  (( c ~ Co  phi ) ++  G )   ( open_tm_wrt_co B (g_Var_f c) )  a_Star )  ->
      ( PropWff G phi )  ->
     Typing G (a_CPi phi B) a_Star
 | E_CAbs : forall (L:vars) (G:context) (a:tm) (phi:constraint) (B:tm),
      ( forall c , c \notin  L  -> Typing  (( c ~ Co  phi ) ++  G )   ( open_tm_wrt_co a (g_Var_f c) )   ( open_tm_wrt_co B (g_Var_f c) )  )  ->
      ( PropWff G phi )  ->
     Typing G (a_UCAbs a) (a_CPi phi B)
 | E_CApp : forall (G:context) (a1 B1 a b A:tm),
     Typing G a1 (a_CPi  ( (Eq a b A) )  B1) ->
     DefEq G  (dom  G )  a b A ->
     Typing G (a_CApp a1 g_Triv)  (open_tm_wrt_co  B1   g_Triv )
 | E_Fam : forall (G:context) (F:tyfam) (A a:tm),
     Ctx G ->
      binds  F  (Ax  a A )   toplevel   ->
      ( Typing  nil  A a_Star )  ->
     Typing G (a_Fam F) A
 | Typing_alpha : forall (v0 w0:context) (v1 w1:tm) (v2 w2:tm),
    alpha_context v0 w0 -> alpha_tm v1 w1 -> alpha_tm v2 w2 ->
    Typing w0 w1 w2 -> Typing v0 v1 v2

with Iso : context -> available_props -> constraint -> constraint -> Prop :=    (* defn Iso *)
 | E_PropCong : forall (G:context) (D:available_props) (A1 B1 A A2 B2:tm),
     DefEq G D A1 A2 A ->
     DefEq G D B1 B2 A ->
     Iso G D (Eq A1 B1 A) (Eq A2 B2 A)
 | E_IsoConv : forall (G:context) (D:available_props) (A1 A2 A B:tm),
     DefEq G D A B a_Star ->
     PropWff G (Eq A1 A2 A) ->
     PropWff G (Eq A1 A2 B) ->
     Iso G D (Eq A1 A2 A) (Eq A1 A2 B)
 | E_CPiFst : forall (G:context) (D:available_props) (phi1 phi2:constraint) (B1 B2:tm),
     DefEq G D (a_CPi phi1 B1) (a_CPi phi2 B2) a_Star ->
     Iso G D phi1 phi2
 | Iso_alpha : forall (v0 w0:context) (v1:available_props) (v2 w2:constraint) (v3 w3:constraint),
    alpha_context v0 w0 -> alpha_constraint v2 w2 -> alpha_constraint v3 w3 ->
    Iso w0 v1 w2 w3 -> Iso v0 v1 v2 v3

with DefEq : context -> available_props -> tm -> tm -> tm -> Prop :=    (* defn DefEq *)
 | E_Assn : forall (G:context) (D:available_props) (a b A:tm) (c:covar),
     Ctx G ->
      binds  c  (Co   ( (Eq a b A) )  )  G  ->
      AtomSetImpl.In  c   D  ->
     DefEq G D a b A
 | E_Refl : forall (G:context) (D:available_props) (a A:tm),
     Typing G a A ->
     DefEq G D a a A
 | E_Sym : forall (G:context) (D:available_props) (a b A:tm),
     DefEq G D b a A ->
     DefEq G D a b A
 | E_Trans : forall (G:context) (D:available_props) (a b A a1:tm),
     DefEq G D a a1 A ->
     DefEq G D a1 b A ->
     DefEq G D a b A
 | E_Beta : forall (G:context) (D:available_props) (a1 a2 B:tm),
     Typing G a1 B ->
      ( Typing G a2 B )  ->
     Beta a1 a2 ->
     DefEq G D a1 a2 B
 | E_PiCong : forall (bn_B1 bn_B2:atom) (L:vars) (G:context) (D:available_props) (rho:relflag) (A1 B1 A2 B2:tm),
     DefEq G D A1 A2 a_Star ->
      ( forall x , x \notin  L  -> DefEq  (( x ~ Tm  A1 ) ++  G )  D  ( instantiate_tm bn_B1 B1 (a_Var_f x) )   ( instantiate_tm bn_B2 B2 (a_Var_f x) )  a_Star )  ->
      ( Typing G A1 a_Star )  ->
      ( Typing G (a_Pi rho A1 bn_B1 B1) a_Star )  ->
      ( Typing G (a_Pi rho A2 bn_B2 B2) a_Star )  ->
     DefEq G D  ( (a_Pi rho A1 bn_B1 B1) )   ( (a_Pi rho A2 bn_B2 B2) )  a_Star
 | E_AbsCong : forall (bn_b1 bn_b2 bn_B:atom) (L:vars) (G:context) (D:available_props) (rho:relflag) (b1 b2 A1 B:tm),
      ( forall x , x \notin  L  -> DefEq  (( x ~ Tm  A1 ) ++  G )  D  ( instantiate_tm bn_b1 b1 (a_Var_f x) )   ( instantiate_tm bn_b2 b2 (a_Var_f x) )   ( instantiate_tm bn_B B (a_Var_f x) )  )  ->
      ( Typing G A1 a_Star )  ->
      ( forall x , x \notin  L  -> RhoCheck rho x  ( instantiate_tm bn_b1 b1 (a_Var_f x) )  )  ->
      ( forall x , x \notin  L  -> RhoCheck rho x  ( instantiate_tm bn_b2 b2 (a_Var_f x) )  )  ->
     DefEq G D  ( (a_UAbs rho bn_b1 b1) )   ( (a_UAbs rho bn_b2 b2) )  (a_Pi rho A1 bn_B B)
 | E_AppCong : forall (bn_B:atom) (G:context) (D:available_props) (a1 a2 b1 b2 B A:tm),
     DefEq G D a1 b1 (a_Pi Rel A bn_B B) ->
     DefEq G D a2 b2 A ->
     DefEq G D (a_App a1 Rel a2) (a_App b1 Rel b2)  (instantiate_tm bn_B B   a2 )
 | E_IAppCong : forall (bn_B:atom) (G:context) (D:available_props) (a1 b1 B a A:tm),
     DefEq G D a1 b1 (a_Pi Irrel A bn_B B) ->
     Typing G a A ->
     DefEq G D (a_App a1 Irrel a_Bullet) (a_App b1 Irrel a_Bullet)  (instantiate_tm bn_B B   a )
 | E_PiFst : forall (bn_B1 bn_B2:atom) (G:context) (D:available_props) (A1 A2:tm) (rho:relflag) (B1 B2:tm),
     DefEq G D (a_Pi rho A1 bn_B1 B1) (a_Pi rho A2 bn_B2 B2) a_Star ->
     DefEq G D A1 A2 a_Star
 | E_PiSnd : forall (bn_B1 bn_B2:atom) (G:context) (D:available_props) (B1 a1 B2 a2:tm) (rho:relflag) (A1 A2:tm),
     DefEq G D (a_Pi rho A1 bn_B1 B1) (a_Pi rho A2 bn_B2 B2) a_Star ->
     DefEq G D a1 a2 A1 ->
     DefEq G D  (instantiate_tm bn_B1 B1   a1 )   (instantiate_tm bn_B2 B2   a2 )  a_Star
 | E_CPiCong : forall (L:vars) (G:context) (D:available_props) (phi1:constraint) (A:tm) (phi2:constraint) (B:tm),
     Iso G D phi1 phi2 ->
      ( forall c , c \notin  L  -> DefEq  (( c ~ Co  phi1 ) ++  G )  D  ( open_tm_wrt_co A (g_Var_f c) )   ( open_tm_wrt_co B (g_Var_f c) )  a_Star )  ->
      ( PropWff G phi1 )  ->
      ( Typing G (a_CPi phi1 A) a_Star )  ->
      ( Typing G (a_CPi phi2 B) a_Star )  ->
     DefEq G D (a_CPi phi1 A) (a_CPi phi2 B) a_Star
 | E_CAbsCong : forall (L:vars) (G:context) (D:available_props) (a b:tm) (phi1:constraint) (B:tm),
      ( forall c , c \notin  L  -> DefEq  (( c ~ Co  phi1 ) ++  G )  D  ( open_tm_wrt_co a (g_Var_f c) )   ( open_tm_wrt_co b (g_Var_f c) )   ( open_tm_wrt_co B (g_Var_f c) )  )  ->
      ( PropWff G phi1 )  ->
     DefEq G D  ( (a_UCAbs a) )   ( (a_UCAbs b) )  (a_CPi phi1 B)
 | E_CAppCong : forall (G:context) (D:available_props) (a1 b1 B a b A:tm),
     DefEq G D a1 b1 (a_CPi  ( (Eq a b A) )  B) ->
     DefEq G  (dom  G )  a b A ->
     DefEq G D (a_CApp a1 g_Triv) (a_CApp b1 g_Triv)  (open_tm_wrt_co  B   g_Triv )
 | E_CPiSnd : forall (G:context) (D:available_props) (B1 B2 a1 a2 A a1' a2' A':tm),
     DefEq G D (a_CPi  ( (Eq a1 a2 A) )  B1) (a_CPi  ( (Eq a1' a2' A') )  B2) a_Star ->
     DefEq G  (dom  G )  a1 a2 A ->
     DefEq G  (dom  G )  a1' a2' A' ->
     DefEq G D  (open_tm_wrt_co  B1   g_Triv )   (open_tm_wrt_co  B2   g_Triv )  a_Star
 | E_Cast : forall (G:context) (D:available_props) (a' b' A' a b A:tm),
     DefEq G D a b A ->
     Iso G D (Eq a b A) (Eq a' b' A') ->
     DefEq G D a' b' A'
 | E_EqConv : forall (G:context) (D:available_props) (a b B A:tm),
     DefEq G D a b A ->
     DefEq G  (dom  G )  A B a_Star ->
     DefEq G D a b B
 | E_IsoSnd : forall (G:context) (D:available_props) (A A' a b a' b':tm),
     Iso G D (Eq a b A) (Eq a' b' A') ->
     DefEq G D A A' a_Star
 | DefEq_alpha : forall (v0 w0:context) (v1:available_props) (v2 w2:tm) (v3 w3:tm) (v4 w4:tm),
    alpha_context v0 w0 -> alpha_tm v2 w2 -> alpha_tm v3 w3 -> alpha_tm v4 w4 ->
    DefEq w0 v1 w2 w3 w4 -> DefEq v0 v1 v2 v3 v4

with Ctx : context -> Prop :=    (* defn Ctx *)
 | E_Empty :
     Ctx  nil
 | E_ConsTm : forall (G:context) (x:tmvar) (A:tm),
     Ctx G ->
     Typing G A a_Star ->
      ~ AtomSetImpl.In  x  (dom  G )  ->
     Ctx  (( x ~ Tm  A ) ++  G )
 | E_ConsCo : forall (G:context) (c:covar) (phi:constraint),
     Ctx G ->
     PropWff G phi ->
      ~ AtomSetImpl.In  c  (dom  G )  ->
     Ctx  (( c ~ Co  phi ) ++  G ) 
 | Ctx_alpha : forall (v0 w0:context),
    alpha_context v0 w0 ->
    Ctx w0 -> Ctx v0
.

(* defns Jsig *)
Inductive AnnPropWff : context -> constraint -> Prop :=    (* defn AnnPropWff *)
 | An_Wff : forall (G:context) (a b A B:tm),
     AnnTyping G a A ->
     AnnTyping G b B ->
      (alpha_tm (erase_tm  A) (erase_tm  B))  ->
     AnnPropWff G (Eq a b A)
 | AnnPropWff_alpha : forall (v0 w0:context) (v1 w1:constraint),
    alpha_context v0 w0 -> alpha_constraint v1 w1 ->
    AnnPropWff w0 w1 -> AnnPropWff v0 v1

with AnnTyping : context -> tm -> tm -> Prop :=    (* defn AnnTyping *)
 | An_Star : forall (G:context),
     AnnCtx G ->
     AnnTyping G a_Star a_Star
 | An_Var : forall (G:context) (x:tmvar) (A:tm),
     AnnCtx G ->
      binds  x  (Tm  A )  G  ->
     AnnTyping G (a_Var_f x) A
 | An_Pi : forall (bn_B:atom) (L:vars) (G:context) (rho:relflag) (A B:tm),
      ( forall x , x \notin  L  -> AnnTyping  (( x ~ Tm  A ) ++  G )   ( instantiate_tm bn_B B (a_Var_f x) )  a_Star )  ->
      ( AnnTyping G A a_Star )  ->
     AnnTyping G (a_Pi rho A bn_B B) a_Star
 | An_Abs : forall (bn_a bn_B:atom) (L:vars) (G:context) (rho:relflag) (A a B:tm),
      ( AnnTyping G A a_Star )  ->
      ( forall x , x \notin  L  -> AnnTyping  (( x ~ Tm  A ) ++  G )   ( instantiate_tm bn_a a (a_Var_f x) )   ( instantiate_tm bn_B B (a_Var_f x) )  )  ->
      ( forall x , x \notin  L  -> RhoCheck rho x  (erase_tm   ( instantiate_tm bn_a a (a_Var_f x) )  )  )  ->
     AnnTyping G (a_Abs rho A bn_a a) (a_Pi rho A bn_B B)
 | An_App : forall (bn_B:atom) (G:context) (b:tm) (rho:relflag) (a B A:tm),
     AnnTyping G b (a_Pi rho A bn_B B) ->
     AnnTyping G a A ->
     AnnTyping G (a_App b rho a)  (instantiate_tm bn_B B   a )
 | An_Conv : forall (G:context) (a:tm) (g:co) (B A:tm),
     AnnTyping G a A ->
     AnnDefEq G  (dom  G )  g A B ->
     AnnTyping G B a_Star ->
     AnnTyping G (a_Conv a g) B
 | An_CPi : forall (L:vars) (G:context) (phi:constraint) (B:tm),
      ( AnnPropWff G phi )  ->
      ( forall c , c \notin  L  -> AnnTyping  (( c ~ Co  phi ) ++  G )   ( open_tm_wrt_co B (g_Var_f c) )  a_Star )  ->
     AnnTyping G (a_CPi phi B) a_Star
 | An_CAbs : forall (L:vars) (G:context) (phi:constraint) (a B:tm),
      ( AnnPropWff G phi )  ->
      ( forall c , c \notin  L  -> AnnTyping  (( c ~ Co  phi ) ++  G )   ( open_tm_wrt_co a (g_Var_f c) )   ( open_tm_wrt_co B (g_Var_f c) )  )  ->
     AnnTyping G (a_CAbs phi a) (a_CPi phi B)
 | An_CApp : forall (G:context) (a1:tm) (g:co) (B a b A1:tm),
     AnnTyping G a1 (a_CPi (Eq a b A1) B) ->
     AnnDefEq G  (dom  G )  g a b ->
     AnnTyping G (a_CApp a1 g)  (open_tm_wrt_co  B   g )
 | An_Fam : forall (G:context) (F:tyfam) (A a:tm),
     AnnCtx G ->
      binds  F  (Ax  a A )   an_toplevel   ->
      ( AnnTyping  nil  A a_Star )  ->
     AnnTyping G (a_Fam F) A
 | AnnTyping_alpha : forall (v0 w0:context) (v1 w1:tm) (v2 w2:tm),
    alpha_context v0 w0 -> alpha_tm v1 w1 -> alpha_tm v2 w2 ->
    AnnTyping w0 w1 w2 -> AnnTyping v0 v1 v2

with AnnIso : context -> available_props -> co -> constraint -> constraint -> Prop :=    (* defn AnnIso *)
 | An_PropCong : forall (G:context) (D:available_props) (g1:co) (A:tm) (g2:co) (A1 B1 A2 B2:tm),
     AnnDefEq G D g1 A1 A2 ->
     AnnDefEq G D g2 B1 B2 ->
     AnnPropWff G (Eq A1 B1 A) ->
     AnnPropWff G (Eq A2 B2 A) ->
     AnnIso G D  ( (g_EqCong g1 A g2) )   ( (Eq A1 B1 A) )   ( (Eq A2 B2 A) )
 | An_CPiFst : forall (G:context) (D:available_props) (g:co) (phi1 phi2:constraint) (A2 B2:tm),
     AnnDefEq G D g (a_CPi phi1 A2) (a_CPi phi2 B2) ->
     AnnIso G D (g_CPiFst g) phi1 phi2
 | An_IsoSym : forall (G:context) (D:available_props) (g:co) (phi2 phi1:constraint),
     AnnIso G D g phi1 phi2 ->
     AnnIso G D (g_Sym g) phi2 phi1
 | An_IsoConv : forall (G:context) (D:available_props) (a1 a2 A a1' a2' B:tm) (g:co),
     AnnDefEq G D g A B ->
     AnnPropWff G (Eq a1 a2 A) ->
     AnnPropWff G (Eq a1' a2' B) ->
      (alpha_tm (erase_tm  a1) (erase_tm  a1'))  ->
      (alpha_tm (erase_tm  a2) (erase_tm  a2'))  ->
     AnnIso G D (g_IsoConv  ( (Eq a1 a2 A) )   ( (Eq a1' a2' B) )  g)  ( (Eq a1 a2 A) )   ( (Eq a1' a2' B) )
 | AnnIso_alpha : forall (v0 w0:context) (v1:available_props) (v2 w2:co) (v3 w3:constraint) (v4 w4:constraint),
    alpha_context v0 w0 -> alpha_co v2 w2 -> alpha_constraint v3 w3 -> alpha_constraint v4 w4 ->
    AnnIso w0 v1 w2 w3 w4 -> AnnIso v0 v1 v2 v3 v4

with AnnDefEq : context -> available_props -> co -> tm -> tm -> Prop :=    (* defn AnnDefEq *)
 | An_Assn : forall (G:context) (D:available_props) (c:covar) (a b A:tm),
     AnnCtx G ->
      binds  c  (Co  (Eq a b A) )  G  ->
      AtomSetImpl.In  c   D  ->
     AnnDefEq G D (g_Var_f c) a b
 | An_Refl : forall (G:context) (D:available_props) (a A:tm),
     AnnTyping G a A ->
     AnnDefEq G D (g_Refl a) a a
 | An_EraseEq : forall (G:context) (D:available_props) (a b:tm) (g:co) (A B:tm),
     AnnTyping G a A ->
     AnnTyping G b B ->
      (alpha_tm (erase_tm  a) (erase_tm  b))  ->
     AnnDefEq G  (dom  G )  g A B ->
     AnnDefEq G D (g_Refl2 a b g) a b
 | An_Sym : forall (G:context) (D:available_props) (g:co) (a b B A:tm) (g1:co),
     AnnTyping G b B ->
     AnnTyping G a A ->
      ( AnnDefEq G  (dom  G )  g1 B A )  ->
     AnnDefEq G D g b a ->
     AnnDefEq G D (g_Sym g) a b
 | An_Trans : forall (G:context) (D:available_props) (g1 g2:co) (a b a1 A A1:tm) (g3:co),
     AnnDefEq G D g1 a a1 ->
     AnnDefEq G D g2 a1 b ->
      ( AnnTyping G a A )  ->
      ( AnnTyping G a1 A1 )  ->
      ( AnnDefEq G  (dom  G )  g3 A A1 )  ->
     AnnDefEq G D  ( (g_Trans g1 g2) )  a b
 | An_Beta : forall (G:context) (D:available_props) (a1 a2 B0 B1:tm),
     AnnTyping G a1 B0 ->
     AnnTyping G a2 B1 ->
      (alpha_tm (erase_tm  B0) (erase_tm  B1))  ->
     Beta  (erase_tm  a1 )   (erase_tm  a2 )  ->
     AnnDefEq G D (g_Beta a1 a2) a1 a2
 | An_PiCong : forall (bn_B1 bn_B2 bn_B3 bn_g2:atom) (L:vars) (G:context) (D:available_props) (rho:relflag) (g1 g2:co) (A1 B1 A2 B3 B2:tm),
     AnnDefEq G D g1 A1 A2 ->
      ( forall x , x \notin  L  -> AnnDefEq  (( x ~ Tm  A1 ) ++  G )  D  ( instantiate_co bn_g2 g2 (a_Var_f x) )   ( instantiate_tm bn_B1 B1 (a_Var_f x) )    (instantiate_tm bn_B2 B2   (a_Var_f x) )   )  ->
      ( forall x , x \notin  L  ->  (alpha_tm (instantiate_tm bn_B3 B3 (a_Var_f x)) (instantiate_tm bn_B2 B2   (a_Conv (a_Var_f x) (g_Sym g1)))) )  ->
     AnnTyping G (a_Pi rho A1 bn_B1 B1) a_Star ->
     AnnTyping G (a_Pi rho A1 bn_B2 B2) a_Star ->
     AnnTyping G (a_Pi rho A2 bn_B3 B3) a_Star ->
     AnnDefEq G D (g_PiCong rho g1 bn_g2 g2)  ( (a_Pi rho A1 bn_B1 B1) )   ( (a_Pi rho A2 bn_B3 B3) )
 | An_AbsCong : forall (bn_b2 bn_b1 bn_b3 bn_g2:atom) (L:vars) (G:context) (D:available_props) (rho:relflag) (g1 g2:co) (A1 b1 A2 b3 b2 B:tm),
     AnnDefEq G D g1 A1 A2 ->
      ( forall x , x \notin  L  -> AnnDefEq  (( x ~ Tm  A1 ) ++  G )  D  ( instantiate_co bn_g2 g2 (a_Var_f x) )   ( instantiate_tm bn_b1 b1 (a_Var_f x) )    (instantiate_tm bn_b2 b2   (a_Var_f x) )   )  ->
      ( forall x , x \notin  L  ->  (alpha_tm (instantiate_tm bn_b3 b3 (a_Var_f x)) (instantiate_tm bn_b2 b2   (a_Conv (a_Var_f x) (g_Sym g1)))) )  ->
      ( AnnTyping G A1 a_Star )  ->
     AnnTyping G A2 a_Star ->
      ( forall x , x \notin  L  -> RhoCheck rho x  (erase_tm   ( instantiate_tm bn_b1 b1 (a_Var_f x) )  )  )  ->
      ( forall x , x \notin  L  -> RhoCheck rho x  (erase_tm   ( instantiate_tm bn_b3 b3 (a_Var_f x) )  )  )  ->
      ( AnnTyping G  ( (a_Abs rho A1 bn_b2 b2) )  B )  ->
     AnnDefEq G D  ( (g_AbsCong rho g1 bn_g2 g2) )   ( (a_Abs rho A1 bn_b1 b1) )   ( (a_Abs rho A2 bn_b3 b3) )
 | An_AppCong : forall (G:context) (D:available_props) (g1:co) (rho:relflag) (g2:co) (a1 a2 b1 b2 A B:tm) (g3:co),
     AnnDefEq G D g1 a1 b1 ->
     AnnDefEq G D g2 a2 b2 ->
     AnnTyping G (a_App a1 rho a2) A ->
     AnnTyping G (a_App b1 rho b2) B ->
      ( AnnDefEq G  (dom  G )  g3 A B )  ->
     AnnDefEq G D (g_AppCong g1 rho g2) (a_App a1 rho a2) (a_App b1 rho b2)
 | An_PiFst : forall (bn_B1 bn_B2:atom) (G:context) (D:available_props) (g:co) (A1 A2:tm) (rho:relflag) (B1 B2:tm),
     AnnDefEq G D g (a_Pi rho A1 bn_B1 B1) (a_Pi rho A2 bn_B2 B2) ->
     AnnDefEq G D (g_PiFst g) A1 A2
 | An_PiSnd : forall (bn_B1 bn_B2:atom) (G:context) (D:available_props) (g1 g2:co) (B1 a1 B2 a2:tm) (rho:relflag) (A1 A2:tm),
     AnnDefEq G D g1 (a_Pi rho A1 bn_B1 B1) (a_Pi rho A2 bn_B2 B2) ->
     AnnDefEq G D g2 a1 a2 ->
     AnnTyping G a1 A1 ->
     AnnTyping G a2 A2 ->
     AnnDefEq G D (g_PiSnd g1 g2)   (instantiate_tm bn_B1 B1   a1 )     (instantiate_tm bn_B2 B2   a2 )
 | An_CPiCong : forall (L:vars) (G:context) (D:available_props) (g1 g3:co) (phi1:constraint) (B1:tm) (phi2:constraint) (B3 B2:tm),
     AnnIso G D g1 phi1 phi2 ->
      ( forall c , c \notin  L  -> AnnDefEq  (( c ~ Co  phi1 ) ++  G )  D  ( open_co_wrt_co g3 (g_Var_f c) )   ( open_tm_wrt_co B1 (g_Var_f c) )    (open_tm_wrt_co  B2   (g_Var_f c) )   )  ->
      ( forall c , c \notin  L  ->  (alpha_tm (open_tm_wrt_co B3 (g_Var_f c)) (open_tm_wrt_co  B2   (g_Cast (g_Var_f c) (g_Sym g1)))) )  ->
     AnnTyping G (a_CPi phi1 B1) a_Star ->
      ( AnnTyping G (a_CPi phi2 B3) a_Star )  ->
     AnnTyping G (a_CPi phi1 B2) a_Star ->
     AnnDefEq G D  ( (g_CPiCong g1 g3) )   ( (a_CPi phi1 B1) )   ( (a_CPi phi2 B3) )
 | An_CAbsCong : forall (L:vars) (G:context) (D:available_props) (g1 g3 g4:co) (phi1:constraint) (a1:tm) (phi2:constraint) (a3 a2 B1 B B2:tm),
     AnnIso G D g1 phi1 phi2 ->
      ( forall c , c \notin  L  -> AnnDefEq  (( c ~ Co  phi1 ) ++  G )  D  ( open_co_wrt_co g3 (g_Var_f c) )   ( open_tm_wrt_co a1 (g_Var_f c) )    (open_tm_wrt_co  a2   (g_Var_f c) )   )  ->
      ( forall c , c \notin  L  ->  (alpha_tm (open_tm_wrt_co a3 (g_Var_f c)) (open_tm_wrt_co  a2   (g_Cast (g_Var_f c) (g_Sym g1)))) )  ->
     AnnTyping G  ( (a_CAbs phi1 a1) )  (a_CPi phi1 B1) ->
     AnnTyping G  ( (a_CAbs phi1 a2) )  B ->
     AnnTyping G  ( (a_CAbs phi2 a3) )  (a_CPi phi2 B2) ->
     AnnDefEq G  (dom  G )  g4 (a_CPi phi1 B1) (a_CPi phi2 B2) ->
     AnnDefEq G D  ( (g_CAbsCong g1 g3 g4) )   ( (a_CAbs phi1 a1) )   ( (a_CAbs phi2 a3) )
 | An_CAppCong : forall (G:context) (D:available_props) (g1 g2 g3:co) (a1 b1 a2 b2 a3 b3 A B:tm) (g4:co),
     AnnDefEq G D g1 a1 b1 ->
     AnnDefEq G  (dom  G )  g2 a2 b2 ->
     AnnDefEq G  (dom  G )  g3 a3 b3 ->
     AnnTyping G (a_CApp a1 g2) A ->
     AnnTyping G (a_CApp b1 g3) B ->
      ( AnnDefEq G  (dom  G )  g4 A B )  ->
     AnnDefEq G D (g_CAppCong g1 g2 g3) (a_CApp a1 g2) (a_CApp b1 g3)
 | An_CPiSnd : forall (G:context) (D:available_props) (g1 g2 g3:co) (B1 B2 a a' A b b' B:tm),
     AnnDefEq G D g1  ( (a_CPi (Eq a a' A) B1) )   ( (a_CPi (Eq b b' B) B2) )  ->
     AnnDefEq G  (dom  G )  g2 a a' ->
     AnnDefEq G  (dom  G )  g3 b b' ->
     AnnDefEq G D (g_CPiSnd g1 g2 g3)  (open_tm_wrt_co  B1   g2 )   (open_tm_wrt_co  B2   g3 )
 | An_Cast : forall (G:context) (D:available_props) (g1 g2:co) (b b' a a' A B:tm),
     AnnDefEq G D g1 a a' ->
     AnnIso G D g2 (Eq a a' A) (Eq b b' B) ->
     AnnDefEq G D (g_Cast g1 g2) b b'
 | An_IsoSnd : forall (G:context) (D:available_props) (g:co) (A B a a' b b':tm),
     AnnIso G D g  ( (Eq a a' A) )   ( (Eq b b' B) )  ->
     AnnDefEq G D (g_IsoSnd g) A B
 | AnnDefEq_alpha : forall (v0 w0:context) (v1:available_props) (v2 w2:co) (v3 w3:tm) (v4 w4:tm),
    alpha_context v0 w0 -> alpha_co v2 w2 -> alpha_tm v3 w3 -> alpha_tm v4 w4 ->
    AnnDefEq w0 v1 w2 w3 w4 -> AnnDefEq v0 v1 v2 v3 v4

with AnnCtx : context -> Prop :=    (* defn AnnCtx *)
 | An_Empty :
     AnnCtx  nil
 | An_ConsTm : forall (G:context) (x:tmvar) (A:tm),
     AnnCtx G ->
     AnnTyping G A a_Star ->
      ~ AtomSetImpl.In  x  (dom  G )  ->
     AnnCtx  (( x ~ Tm  A ) ++  G )
 | An_ConsCo : forall (G:context) (c:covar) (phi:constraint),
     AnnCtx G ->
     AnnPropWff G phi ->
      ~ AtomSetImpl.In  c  (dom  G )  ->
     AnnCtx  (( c ~ Co  phi ) ++  G )
 | AnnCtx_alpha : forall (v0 w0:context),
    alpha_context v0 w0 ->
    AnnCtx w0 -> AnnCtx v0

with AnnSig : sig -> Prop :=    (* defn AnnSig *)
 | An_Sig_Empty :
     AnnSig  nil
 | An_Sig_ConsAx : forall (S:sig) (F:tyfam) (a A:tm),
     AnnSig S ->
     AnnTyping  nil  A a_Star ->
     AnnTyping  nil  a A ->
      ~ AtomSetImpl.In  F  (dom  S )  ->
     AnnSig  (( F ~ Ax a A )++ S ) .

(* defns Jred *)
