import Syntax

namespace DependentHaskell
open relflag tm brs co constraint sort sig_sort

def binds {α : Type} (x : Nat) (v : α) (g : List (Nat × α)) := (x,v) ∈ g
def dom {α : Type} (g : List (Nat × α)) := g.map Prod.fst

mutual
inductive lc_constraint : constraint → Prop where    
 | lc_Eq : ∀ (a b A:tm),
     (lc_tm a) →
     (lc_tm b) →
     (lc_tm A) →
     (lc_constraint (cEq a b A))
inductive lc_co : co → Prop where    
 | lc_g_Triv :
     (lc_co g_Triv)
 | lc_g_Var_f : ∀ (c:Nat),
     (lc_co (g_Var_f c))
 | lc_g_Beta : ∀ (a b:tm),
     (lc_tm a) →
     (lc_tm b) →
     (lc_co (g_Beta a b))
 | lc_g_Refl : ∀ (a:tm),
     (lc_tm a) →
     (lc_co (g_Refl a))
 | lc_g_Refl2 : ∀ (a b:tm) (g:co),
     (lc_tm a) →
     (lc_tm b) →
     (lc_co g) →
     (lc_co (g_Refl2 a b g))
 | lc_g_Sym : ∀ (g:co),
     (lc_co g) →
     (lc_co (g_Sym g))
 | lc_g_Trans : ∀ (g1 g2:co),
     (lc_co g1) →
     (lc_co g2) →
     (lc_co (g_Trans g1 g2))
 | lc_g_PiCong : ∀ (rho:relflag) (g1 g2:co),
     (lc_co g1) →
      ( ∀ x , lc_co  ( open_co_wrt_tm g2 (a_Var_f x) )  )  →
     (lc_co (g_PiCong rho g1 g2))
 | lc_g_AbsCong : ∀ (rho:relflag) (g1 g2:co),
     (lc_co g1) →
      ( ∀ x , lc_co  ( open_co_wrt_tm g2 (a_Var_f x) )  )  →
     (lc_co (g_AbsCong rho g1 g2))
 | lc_g_AppCong : ∀ (g1:co) (rho:relflag) (g2:co),
     (lc_co g1) →
     (lc_co g2) →
     (lc_co (g_AppCong g1 rho g2))
 | lc_g_PiFst : ∀ (g:co),
     (lc_co g) →
     (lc_co (g_PiFst g))
 | lc_g_CPiFst : ∀ (g:co),
     (lc_co g) →
     (lc_co (g_CPiFst g))
 | lc_g_IsoSnd : ∀ (g:co),
     (lc_co g) →
     (lc_co (g_IsoSnd g))
 | lc_g_PiSnd : ∀ (g1 g2:co),
     (lc_co g1) →
     (lc_co g2) →
     (lc_co (g_PiSnd g1 g2))
 | lc_g_CPiCong : ∀ (g1 g3:co),
     (lc_co g1) →
      ( ∀ c , lc_co  ( open_co_wrt_co g3 (g_Var_f c) )  )  →
     (lc_co (g_CPiCong g1 g3))
 | lc_g_CAbsCong : ∀ (g1 g3 g4:co),
     (lc_co g1) →
      ( ∀ c , lc_co  ( open_co_wrt_co g3 (g_Var_f c) )  )  →
     (lc_co g4) →
     (lc_co (g_CAbsCong g1 g3 g4))
 | lc_g_CAppCong : ∀ (g g1 g2:co),
     (lc_co g) →
     (lc_co g1) →
     (lc_co g2) →
     (lc_co (g_CAppCong g g1 g2))
 | lc_g_CPiSnd : ∀ (g g1 g2:co),
     (lc_co g) →
     (lc_co g1) →
     (lc_co g2) →
     (lc_co (g_CPiSnd g g1 g2))
 | lc_g_Cast : ∀ (g1 g2:co),
     (lc_co g1) →
     (lc_co g2) →
     (lc_co (g_Cast g1 g2))
 | lc_g_EqCong : ∀ (g1:co) (A:tm) (g2:co),
     (lc_co g1) →
     (lc_tm A) →
     (lc_co g2) →
     (lc_co (g_EqCong g1 A g2))
 | lc_g_IsoConv : ∀ (phi1 phi2:constraint) (g:co),
     (lc_constraint phi1) →
     (lc_constraint phi2) →
     (lc_co g) →
     (lc_co (g_IsoConv phi1 phi2 g))
 | lc_g_Eta : ∀ (a:tm),
     (lc_tm a) →
     (lc_co (g_Eta a))
 | lc_g_Left : ∀ (g g':co),
     (lc_co g) →
     (lc_co g') →
     (lc_co (g_Left g g'))
 | lc_g_Right : ∀ (g g':co),
     (lc_co g) →
     (lc_co g') →
     (lc_co (g_Right g g'))
inductive lc_brs : brs → Prop where    
 | lc_br_None :
     (lc_brs br_None)
 | lc_br_One : ∀ (K:Nat) (a:tm) (brs5:brs),
     (lc_tm a) →
     (lc_brs brs5) →
     (lc_brs (br_One K a brs5))
inductive lc_tm : tm → Prop where    
 | lc_a_Star :
     (lc_tm a_Star)
 | lc_a_Var_f : ∀ (x:Nat),
     (lc_tm (a_Var_f x))
 | lc_a_Abs : ∀ (rho:relflag) (A b:tm),
     (lc_tm A) →
      ( ∀ x , lc_tm  ( open_tm_wrt_tm b (a_Var_f x) )  )  →
     (lc_tm (a_Abs rho A b))
 | lc_a_UAbs : ∀ (rho:relflag) (b:tm),
      ( ∀ x , lc_tm  ( open_tm_wrt_tm b (a_Var_f x) )  )  →
     (lc_tm (a_UAbs rho b))
 | lc_a_App : ∀ (a:tm) (rho:relflag) (b:tm),
     (lc_tm a) →
     (lc_tm b) →
     (lc_tm (a_App a rho b))
 | lc_a_Fam : ∀ (F:Nat),
     (lc_tm (a_Fam F))
 | lc_a_Const : ∀ (T:Nat),
     (lc_tm (a_Const T))
 | lc_a_Pi : ∀ (rho:relflag) (A B:tm),
     (lc_tm A) →
      ( ∀ x , lc_tm  ( open_tm_wrt_tm B (a_Var_f x) )  )  →
     (lc_tm (a_Pi rho A B))
 | lc_a_Conv : ∀ (a:tm) (g:co),
     (lc_tm a) →
     (lc_co g) →
     (lc_tm (a_Conv a g))
 | lc_a_CPi : ∀ (phi:constraint) (B:tm),
     (lc_constraint phi) →
      ( ∀ c , lc_tm  ( open_tm_wrt_co B (g_Var_f c) )  )  →
     (lc_tm (a_CPi phi B))
 | lc_a_CAbs : ∀ (phi:constraint) (b:tm),
     (lc_constraint phi) →
      ( ∀ c , lc_tm  ( open_tm_wrt_co b (g_Var_f c) )  )  →
     (lc_tm (a_CAbs phi b))
 | lc_a_UCAbs : ∀ (b:tm),
      ( ∀ c , lc_tm  ( open_tm_wrt_co b (g_Var_f c) )  )  →
     (lc_tm (a_UCAbs b))
 | lc_a_CApp : ∀ (a:tm) (g:co),
     (lc_tm a) →
     (lc_co g) →
     (lc_tm (a_CApp a g))
 | lc_a_Bullet :
     (lc_tm a_Bullet)
 | lc_a_DataCon : ∀ (K:Nat),
     (lc_tm (a_DataCon K))
 | lc_a_Case : ∀ (a:tm) (brs5:brs),
     (lc_tm a) →
     (lc_brs brs5) →
     (lc_tm (a_Case a brs5))
end

mutual
def fv_tm_tm_co (g_5:co) : available_props :=
  match g_5 with
  | g_Triv => []
  | (g_Var_b nat) => []
  | (g_Var_f c) => []
  | (g_Beta a b) => (fv_tm_tm_tm a) ++ (fv_tm_tm_tm b)
  | (g_Refl a) => (fv_tm_tm_tm a)
  | (g_Refl2 a b g) => (fv_tm_tm_tm a) ++ (fv_tm_tm_tm b) ++ (fv_tm_tm_co g)
  | (g_Sym g) => (fv_tm_tm_co g)
  | (g_Trans g1 g2) => (fv_tm_tm_co g1) ++ (fv_tm_tm_co g2)
  | (g_PiCong rho g1 g2) => (fv_tm_tm_co g1) ++ (fv_tm_tm_co g2)
  | (g_AbsCong rho g1 g2) => (fv_tm_tm_co g1) ++ (fv_tm_tm_co g2)
  | (g_AppCong g1 rho g2) => (fv_tm_tm_co g1) ++ (fv_tm_tm_co g2)
  | (g_PiFst g) => (fv_tm_tm_co g)
  | (g_CPiFst g) => (fv_tm_tm_co g)
  | (g_IsoSnd g) => (fv_tm_tm_co g)
  | (g_PiSnd g1 g2) => (fv_tm_tm_co g1) ++ (fv_tm_tm_co g2)
  | (g_CPiCong g1 g3) => (fv_tm_tm_co g1) ++ (fv_tm_tm_co g3)
  | (g_CAbsCong g1 g3 g4) => (fv_tm_tm_co g1) ++ (fv_tm_tm_co g3) ++ (fv_tm_tm_co g4)
  | (g_CAppCong g g1 g2) => (fv_tm_tm_co g) ++ (fv_tm_tm_co g1) ++ (fv_tm_tm_co g2)
  | (g_CPiSnd g g1 g2) => (fv_tm_tm_co g) ++ (fv_tm_tm_co g1) ++ (fv_tm_tm_co g2)
  | (g_Cast g1 g2) => (fv_tm_tm_co g1) ++ (fv_tm_tm_co g2)
  | (g_EqCong g1 A g2) => (fv_tm_tm_co g1) ++ (fv_tm_tm_tm A) ++ (fv_tm_tm_co g2)
  | (g_IsoConv phi1 phi2 g) => (fv_tm_tm_constraint phi1) ++ (fv_tm_tm_constraint phi2) ++ (fv_tm_tm_co g)
  | (g_Eta a) => (fv_tm_tm_tm a)
  | (g_Left g g') => (fv_tm_tm_co g) ++ (fv_tm_tm_co g')
  | (g_Right g g') => (fv_tm_tm_co g) ++ (fv_tm_tm_co g')

def fv_tm_tm_brs (brs_6:brs) : available_props :=
  match brs_6 with
  | br_None => []
  | (br_One K a brs5) => (fv_tm_tm_tm a) ++ (fv_tm_tm_brs brs5)

def fv_tm_tm_tm (a5:tm) : available_props :=
  match a5 with
  | a_Star => []
  | (a_Var_b nat) => []
  | (a_Var_f x) => [x]
  | (a_Abs rho A b) => (fv_tm_tm_tm A) ++ (fv_tm_tm_tm b)
  | (a_UAbs rho b) => (fv_tm_tm_tm b)
  | (a_App a rho b) => (fv_tm_tm_tm a) ++ (fv_tm_tm_tm b)
  | (a_Fam F) => []
  | (a_Const T) => []
  | (a_Pi rho A B) => (fv_tm_tm_tm A) ++ (fv_tm_tm_tm B)
  | (a_Conv a g) => (fv_tm_tm_tm a) ++ (fv_tm_tm_co g)
  | (a_CPi phi B) => (fv_tm_tm_constraint phi) ++ (fv_tm_tm_tm B)
  | (a_CAbs phi b) => (fv_tm_tm_constraint phi) ++ (fv_tm_tm_tm b)
  | (a_UCAbs b) => (fv_tm_tm_tm b)
  | (a_CApp a g) => (fv_tm_tm_tm a) ++ (fv_tm_tm_co g)
  | a_Bullet => []
  | (a_DataCon K) => []
  | (a_Case a brs5) => (fv_tm_tm_tm a) ++ (fv_tm_tm_brs brs5)

def fv_tm_tm_constraint (phi5:constraint) : available_props :=
  match phi5 with
  | (cEq a b A) => (fv_tm_tm_tm a) ++ (fv_tm_tm_tm b) ++ (fv_tm_tm_tm A)
end

mutual
def erase_tm (a : tm) : tm :=
   match a with
   | a_Star    => a_Star
   | a_Var_b n => a_Var_b n
   | a_Var_f x => a_Var_f x
   | a_Abs rho A b => a_UAbs rho (erase_tm b)
   | a_UAbs rho b => a_UAbs rho (erase_tm b)
   | a_App a Rel b => a_App (erase_tm a) Rel (erase_tm b)
   | a_App a Irrel b => a_App (erase_tm a) Irrel a_Bullet
   | a_Const T => a_Const T
   | a_Fam F => a_Fam F
   | a_Pi rho A B => a_Pi rho (erase_tm A) (erase_tm B)
   | a_Conv a _ => erase_tm a
   | a_CPi phi B => a_CPi (erase_constraint phi) (erase_tm B)
   | a_CAbs phi b => a_UCAbs (erase_tm b)
   | a_UCAbs b => a_UCAbs (erase_tm b)
   | a_CApp a g => a_CApp (erase_tm a) g_Triv
   | a_DataCon K => a_Star  
   | a_Case a brs => a_Star 
   | a_Bullet => a_Bullet

def erase_brs (x : brs) : brs :=
   match x with
   | br_None => br_None
   | br_One k a y => br_One k (erase_tm a) (erase_brs y)

def erase_constraint (phi : constraint) : constraint :=
   match phi with
   | cEq A B A1 => cEq (erase_tm A) (erase_tm B) (erase_tm A1)
end

def erase_sort (s : sort) :=
 match s with
 | Tm a => Tm (erase_tm a)
 | Co p => Co (erase_constraint p)

def erase_csort (s : sig_sort) :=
 match s with
 | Cs a   => Cs (erase_tm a)
 | Ax a A => Ax (erase_tm a) (erase_tm A)

def erase_context G := (G : context).map (fun (x, v) => (x, erase_sort v))

def erase_sig S := (S : sig).map (fun (x, v) => (x, erase_csort v))

def Fix : Nat := 0

def FixDef : tm :=
  (a_Abs Irrel a_Star
         (a_Abs Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1))
                (a_App (a_Var_b 0) Rel
                       (a_App (a_App (a_Fam Fix) Irrel (a_Var_b 1)) Rel (a_Var_b 0)))))

def FixTy : tm :=
  a_Pi Irrel a_Star
       (a_Pi Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1))
             (a_Var_b 1))

def an_toplevel : sig := [(Fix, Ax FixDef FixTy)]

def toplevel : sig := erase_sig an_toplevel

mutual
inductive CoercedValue : tm → Prop where    
 | CV : ∀ (a:tm),
     Value a →
     CoercedValue a
 | CC : ∀ (a:tm) (g:co),
     lc_co g →
     Value a →
     CoercedValue  ( (a_Conv a g) )
inductive Value : tm → Prop where    
 | Value_Star :
     Value a_Star
 | Value_Pi : ∀ (rho:relflag) (A B:tm),
     lc_tm A →
     lc_tm (a_Pi rho A B) →
     Value (a_Pi rho A B)
 | Value_CPi : ∀ (phi:constraint) (B:tm),
     lc_constraint phi →
     lc_tm (a_CPi phi B) →
     Value (a_CPi phi B)
 | Value_AbsRel : ∀ (A a:tm),
     lc_tm A →
     lc_tm (a_Abs Rel A a) →
     Value (a_Abs Rel A a)
 | Value_UAbsRel : ∀ (a:tm),
     lc_tm (a_UAbs Rel a) →
     Value (a_UAbs Rel a)
 | Value_UAbsIrrel : ∀ (L:available_props) (a:tm),
      ( ∀ x , x ∉  L  → Value  ( open_tm_wrt_tm a (a_Var_f x) )  )  →
     Value (a_UAbs Irrel a)
 | Value_AbsIrrel : ∀ (L:available_props) (A a:tm),
     lc_tm A →
      ( ∀ x , x ∉  L  → CoercedValue  ( open_tm_wrt_tm a (a_Var_f x) )  )  →
     Value (a_Abs Irrel A a)
 | Value_CAbs : ∀ (phi:constraint) (a:tm),
     lc_constraint phi →
     lc_tm (a_CAbs phi a) →
     Value (a_CAbs phi a)
 | Value_UCAbs : ∀ (a:tm),
     lc_tm (a_UCAbs a) →
     Value (a_UCAbs a)
inductive value_type : tm → Prop where    
 | value_type_Star :
     value_type a_Star
 | value_type_Pi : ∀ (rho:relflag) (A B:tm),
     lc_tm A →
     lc_tm (a_Pi rho A B) →
     value_type (a_Pi rho A B)
 | value_type_CPi : ∀ (phi:constraint) (B:tm),
     lc_constraint phi →
     lc_tm (a_CPi phi B) →
     value_type (a_CPi phi B)
end

inductive RhoCheck : relflag → Nat → tm → Prop where    
 | Rho_Rel : ∀ (x:Nat) (A:tm),
      True  →
     RhoCheck Rel x A
 | Rho_IrrRel : ∀ (x:Nat) (A:tm),
      x  ∉ fv_tm_tm_tm  A  →
     RhoCheck Irrel x A

mutual
inductive Beta : tm → tm → Prop where    
 | Beta_AppAbs : ∀ (rho:relflag) (v b:tm),
     lc_tm b →
     Value  ( (a_UAbs rho v) )  →
     Beta (a_App  ( (a_UAbs rho v) )  rho b)  (open_tm_wrt_tm  v   b )
 | Beta_CAppCAbs : ∀ (a':tm),
     lc_tm (a_UCAbs a') →
     Beta (a_CApp  ( (a_UCAbs a') )  g_Triv)  (open_tm_wrt_co  a'   g_Triv )
 | Beta_Axiom : ∀ (F:Nat) (a A:tm),
      binds  F  (Ax  a A )   toplevel   →
     Beta (a_Fam F) a
inductive reduction_in_one : tm → tm → Prop where    
 | E_AbsTerm : ∀ (L:available_props) (a a':tm),
      ( ∀ x , x ∉  L  → reduction_in_one  ( open_tm_wrt_tm a (a_Var_f x) )   ( open_tm_wrt_tm a' (a_Var_f x) )  )  →
     reduction_in_one (a_UAbs Irrel a) (a_UAbs Irrel a')
 | E_AppLeft : ∀ (a:tm) (rho:relflag) (b a':tm),
     lc_tm b →
     reduction_in_one a a' →
     reduction_in_one (a_App a rho b) (a_App a' rho b)
 | E_CAppLeft : ∀ (a a':tm),
     reduction_in_one a a' →
     reduction_in_one (a_CApp a g_Triv) (a_CApp a' g_Triv)
 | E_AppAbs : ∀ (rho:relflag) (v a:tm),
     lc_tm a →
     Value  ( (a_UAbs rho v) )  →
     reduction_in_one (a_App  ( (a_UAbs rho v) )  rho a)  (open_tm_wrt_tm  v   a )
 | E_CAppCAbs : ∀ (b:tm),
     lc_tm (a_UCAbs b) →
     reduction_in_one (a_CApp  ( (a_UCAbs b) )  g_Triv)  (open_tm_wrt_co  b   g_Triv )
 | E_Axiom : ∀ (F:Nat) (a A:tm),
      binds  F  (Ax  a A )   toplevel   →
     reduction_in_one (a_Fam F) a
inductive reduction : tm → tm → Prop where    
 | Equal : ∀ (a:tm),
     lc_tm a →
     reduction a a
 | Step : ∀ (a a' b:tm),
     reduction_in_one a b →
     reduction b a' →
     reduction a a'
end

mutual
inductive PropWff : context → constraint → Prop where    
 | E_Wff : ∀ (G:context) (a b A:tm),
     Typing G a A →
     Typing G b A →
      ( Typing G A a_Star )  →
     PropWff G (cEq a b A)
inductive Typing : context → tm → tm → Prop where    
 | E_Star : ∀ (G:context),
     Ctx G →
     Typing G a_Star a_Star
 | E_Var : ∀ (G:context) (x:Nat) (A:tm),
     Ctx G →
      binds  x  (Tm  A )  G  →
     Typing G (a_Var_f x) A
 | E_Pi : ∀ (L:available_props) (G:context) (rho:relflag) (A B:tm),
      ( ∀ x , x ∉  L  → Typing  (( [(x, Tm A)]) ++  G )   ( open_tm_wrt_tm B (a_Var_f x) )  a_Star )  →
      ( Typing G A a_Star )  →
     Typing G (a_Pi rho A B) a_Star
 | E_Abs : ∀ (L:available_props) (G:context) (rho:relflag) (a A B:tm),
      ( ∀ x , x ∉  L  → Typing  (( [(x, Tm A)]) ++  G )   ( open_tm_wrt_tm a (a_Var_f x) )   ( open_tm_wrt_tm B (a_Var_f x) )  )  →
      ( Typing G A a_Star )  →
      ( ∀ x , x ∉  L  → RhoCheck rho x  ( open_tm_wrt_tm a (a_Var_f x) )  )  →
     Typing G (a_UAbs rho a) (a_Pi rho A B)
 | E_App : ∀ (G:context) (b a B A:tm),
     Typing G b (a_Pi Rel A B) →
     Typing G a A →
     Typing G (a_App b Rel a)  (open_tm_wrt_tm  B   a )
 | E_IApp : ∀ (G:context) (b B a A:tm),
     Typing G b (a_Pi Irrel A B) →
     Typing G a A →
     Typing G (a_App b Irrel a_Bullet)  (open_tm_wrt_tm  B   a )
 | E_Conv : ∀ (G:context) (a B A:tm),
     Typing G a A →
     DefEq G  (dom  G )  A B a_Star →
      ( Typing G B a_Star )  →
     Typing G a B
 | E_CPi : ∀ (L:available_props) (G:context) (phi:constraint) (B:tm),
      ( ∀ c , c ∉  L  → Typing  (( [(c, Co phi)]) ++  G )   ( open_tm_wrt_co B (g_Var_f c) )  a_Star )  →
      ( PropWff G phi )  →
     Typing G (a_CPi phi B) a_Star
 | E_CAbs : ∀ (L:available_props) (G:context) (a:tm) (phi:constraint) (B:tm),
      ( ∀ c , c ∉  L  → Typing  (( [(c, Co phi)]) ++  G )   ( open_tm_wrt_co a (g_Var_f c) )   ( open_tm_wrt_co B (g_Var_f c) )  )  →
      ( PropWff G phi )  →
     Typing G (a_UCAbs a) (a_CPi phi B)
 | E_CApp : ∀ (G:context) (a1 B1 a b A:tm),
     Typing G a1 (a_CPi  ( (cEq a b A) )  B1) →
     DefEq G  (dom  G )  a b A →
     Typing G (a_CApp a1 g_Triv)  (open_tm_wrt_co  B1   g_Triv )
 | E_Fam : ∀ (G:context) (F:Nat) (A a:tm),
     Ctx G →
      binds  F  (Ax  a A )   toplevel   →
      ( Typing  []  A a_Star )  →
     Typing G (a_Fam F) A
inductive Iso : context → available_props → constraint → constraint → Prop where    
 | E_PropCong : ∀ (G:context) (D:available_props) (A1 B1 A A2 B2:tm),
     DefEq G D A1 A2 A →
     DefEq G D B1 B2 A →
     Iso G D (cEq A1 B1 A) (cEq A2 B2 A)
 | E_IsoConv : ∀ (G:context) (D:available_props) (A1 A2 A B:tm),
     DefEq G D A B a_Star →
     PropWff G (cEq A1 A2 A) →
     PropWff G (cEq A1 A2 B) →
     Iso G D (cEq A1 A2 A) (cEq A1 A2 B)
 | E_CPiFst : ∀ (G:context) (D:available_props) (phi1 phi2:constraint) (B1 B2:tm),
     DefEq G D (a_CPi phi1 B1) (a_CPi phi2 B2) a_Star →
     Iso G D phi1 phi2
inductive DefEq : context → available_props → tm → tm → tm → Prop where    
 | E_Assn : ∀ (G:context) (D:available_props) (a b A:tm) (c:Nat),
     Ctx G →
      binds  c  (Co   ( (cEq a b A) )  )  G  →
      c ∈ D  →
     DefEq G D a b A
 | E_Refl : ∀ (G:context) (D:available_props) (a A:tm),
     Typing G a A →
     DefEq G D a a A
 | E_Sym : ∀ (G:context) (D:available_props) (a b A:tm),
     DefEq G D b a A →
     DefEq G D a b A
 | E_Trans : ∀ (G:context) (D:available_props) (a b A a1:tm),
     DefEq G D a a1 A →
     DefEq G D a1 b A →
     DefEq G D a b A
 | E_Beta : ∀ (G:context) (D:available_props) (a1 a2 B:tm),
     Typing G a1 B →
      ( Typing G a2 B )  →
     Beta a1 a2 →
     DefEq G D a1 a2 B
 | E_PiCong : ∀ (L:available_props) (G:context) (D:available_props) (rho:relflag) (A1 B1 A2 B2:tm),
     DefEq G D A1 A2 a_Star →
      ( ∀ x , x ∉  L  → DefEq  (( [(x, Tm A1)]) ++  G )  D  ( open_tm_wrt_tm B1 (a_Var_f x) )   ( open_tm_wrt_tm B2 (a_Var_f x) )  a_Star )  →
      ( Typing G A1 a_Star )  →
      ( Typing G (a_Pi rho A1 B1) a_Star )  →
      ( Typing G (a_Pi rho A2 B2) a_Star )  →
     DefEq G D  ( (a_Pi rho A1 B1) )   ( (a_Pi rho A2 B2) )  a_Star
 | E_AbsCong : ∀ (L:available_props) (G:context) (D:available_props) (rho:relflag) (b1 b2 A1 B:tm),
      ( ∀ x , x ∉  L  → DefEq  (( [(x, Tm A1)]) ++  G )  D  ( open_tm_wrt_tm b1 (a_Var_f x) )   ( open_tm_wrt_tm b2 (a_Var_f x) )   ( open_tm_wrt_tm B (a_Var_f x) )  )  →
      ( Typing G A1 a_Star )  →
      ( ∀ x , x ∉  L  → RhoCheck rho x  ( open_tm_wrt_tm b1 (a_Var_f x) )  )  →
      ( ∀ x , x ∉  L  → RhoCheck rho x  ( open_tm_wrt_tm b2 (a_Var_f x) )  )  →
     DefEq G D  ( (a_UAbs rho b1) )   ( (a_UAbs rho b2) )  (a_Pi rho A1 B)
 | E_AppCong : ∀ (G:context) (D:available_props) (a1 a2 b1 b2 B A:tm),
     DefEq G D a1 b1 (a_Pi Rel A B) →
     DefEq G D a2 b2 A →
     DefEq G D (a_App a1 Rel a2) (a_App b1 Rel b2)  (open_tm_wrt_tm  B   a2 )
 | E_IAppCong : ∀ (G:context) (D:available_props) (a1 b1 B a A:tm),
     DefEq G D a1 b1 (a_Pi Irrel A B) →
     Typing G a A →
     DefEq G D (a_App a1 Irrel a_Bullet) (a_App b1 Irrel a_Bullet)  (open_tm_wrt_tm  B   a )
 | E_PiFst : ∀ (G:context) (D:available_props) (A1 A2:tm) (rho:relflag) (B1 B2:tm),
     DefEq G D (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star →
     DefEq G D A1 A2 a_Star
 | E_PiSnd : ∀ (G:context) (D:available_props) (B1 a1 B2 a2:tm) (rho:relflag) (A1 A2:tm),
     DefEq G D (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star →
     DefEq G D a1 a2 A1 →
     DefEq G D  (open_tm_wrt_tm  B1   a1 )   (open_tm_wrt_tm  B2   a2 )  a_Star
 | E_CPiCong : ∀ (L:available_props) (G:context) (D:available_props) (phi1:constraint) (A:tm) (phi2:constraint) (B:tm),
     Iso G D phi1 phi2 →
      ( ∀ c , c ∉  L  → DefEq  (( [(c, Co phi1)]) ++  G )  D  ( open_tm_wrt_co A (g_Var_f c) )   ( open_tm_wrt_co B (g_Var_f c) )  a_Star )  →
      ( PropWff G phi1 )  →
      ( Typing G (a_CPi phi1 A) a_Star )  →
      ( Typing G (a_CPi phi2 B) a_Star )  →
     DefEq G D (a_CPi phi1 A) (a_CPi phi2 B) a_Star
 | E_CAbsCong : ∀ (L:available_props) (G:context) (D:available_props) (a b:tm) (phi1:constraint) (B:tm),
      ( ∀ c , c ∉  L  → DefEq  (( [(c, Co phi1)]) ++  G )  D  ( open_tm_wrt_co a (g_Var_f c) )   ( open_tm_wrt_co b (g_Var_f c) )   ( open_tm_wrt_co B (g_Var_f c) )  )  →
      ( PropWff G phi1 )  →
     DefEq G D  ( (a_UCAbs a) )   ( (a_UCAbs b) )  (a_CPi phi1 B)
 | E_CAppCong : ∀ (G:context) (D:available_props) (a1 b1 B a b A:tm),
     DefEq G D a1 b1 (a_CPi  ( (cEq a b A) )  B) →
     DefEq G  (dom  G )  a b A →
     DefEq G D (a_CApp a1 g_Triv) (a_CApp b1 g_Triv)  (open_tm_wrt_co  B   g_Triv )
 | E_CPiSnd : ∀ (G:context) (D:available_props) (B1 B2 a1 a2 A a1' a2' A':tm),
     DefEq G D (a_CPi  ( (cEq a1 a2 A) )  B1) (a_CPi  ( (cEq a1' a2' A') )  B2) a_Star →
     DefEq G  (dom  G )  a1 a2 A →
     DefEq G  (dom  G )  a1' a2' A' →
     DefEq G D  (open_tm_wrt_co  B1   g_Triv )   (open_tm_wrt_co  B2   g_Triv )  a_Star
 | E_Cast : ∀ (G:context) (D:available_props) (a' b' A' a b A:tm),
     DefEq G D a b A →
     Iso G D (cEq a b A) (cEq a' b' A') →
     DefEq G D a' b' A'
 | E_EqConv : ∀ (G:context) (D:available_props) (a b B A:tm),
     DefEq G D a b A →
     DefEq G  (dom  G )  A B a_Star →
     DefEq G D a b B
 | E_IsoSnd : ∀ (G:context) (D:available_props) (A A' a b a' b':tm),
     Iso G D (cEq a b A) (cEq a' b' A') →
     DefEq G D A A' a_Star
inductive Ctx : context → Prop where    
 | E_Empty :
     Ctx  []
 | E_ConsTm : ∀ (G:context) (x:Nat) (A:tm),
     Ctx G →
     Typing G A a_Star →
      x ∉ (dom  G )  →
     Ctx  (( [(x, Tm A)]) ++  G )
 | E_ConsCo : ∀ (G:context) (c:Nat) (phi:constraint),
     Ctx G →
     PropWff G phi →
      c ∉ (dom  G )  →
     Ctx  (( [(c, Co phi)]) ++  G )
end

mutual
inductive AnnPropWff : context → constraint → Prop where    
 | An_Wff : ∀ (G:context) (a b A B:tm),
     AnnTyping G a A →
     AnnTyping G b B →
      (  (erase_tm  A )   =   (erase_tm  B )  )  →
     AnnPropWff G (cEq a b A)
inductive AnnTyping : context → tm → tm → Prop where    
 | An_Star : ∀ (G:context),
     AnnCtx G →
     AnnTyping G a_Star a_Star
 | An_Var : ∀ (G:context) (x:Nat) (A:tm),
     AnnCtx G →
      binds  x  (Tm  A )  G  →
     AnnTyping G (a_Var_f x) A
 | An_Pi : ∀ (L:available_props) (G:context) (rho:relflag) (A B:tm),
      ( ∀ x , x ∉  L  → AnnTyping  (( [(x, Tm A)]) ++  G )   ( open_tm_wrt_tm B (a_Var_f x) )  a_Star )  →
      ( AnnTyping G A a_Star )  →
     AnnTyping G (a_Pi rho A B) a_Star
 | An_Abs : ∀ (L:available_props) (G:context) (rho:relflag) (A a B:tm),
      ( AnnTyping G A a_Star )  →
      ( ∀ x , x ∉  L  → AnnTyping  (( [(x, Tm A)]) ++  G )   ( open_tm_wrt_tm a (a_Var_f x) )   ( open_tm_wrt_tm B (a_Var_f x) )  )  →
      ( ∀ x , x ∉  L  → RhoCheck rho x  (erase_tm   ( open_tm_wrt_tm a (a_Var_f x) )  )  )  →
     AnnTyping G (a_Abs rho A a) (a_Pi rho A B)
 | An_App : ∀ (G:context) (b:tm) (rho:relflag) (a B A:tm),
     AnnTyping G b (a_Pi rho A B) →
     AnnTyping G a A →
     AnnTyping G (a_App b rho a)  (open_tm_wrt_tm  B   a )
 | An_Conv : ∀ (G:context) (a:tm) (g:co) (B A:tm),
     AnnTyping G a A →
     AnnDefEq G  (dom  G )  g A B →
     AnnTyping G B a_Star →
     AnnTyping G (a_Conv a g) B
 | An_CPi : ∀ (L:available_props) (G:context) (phi:constraint) (B:tm),
      ( AnnPropWff G phi )  →
      ( ∀ c , c ∉  L  → AnnTyping  (( [(c, Co phi)]) ++  G )   ( open_tm_wrt_co B (g_Var_f c) )  a_Star )  →
     AnnTyping G (a_CPi phi B) a_Star
 | An_CAbs : ∀ (L:available_props) (G:context) (phi:constraint) (a B:tm),
      ( AnnPropWff G phi )  →
      ( ∀ c , c ∉  L  → AnnTyping  (( [(c, Co phi)]) ++  G )   ( open_tm_wrt_co a (g_Var_f c) )   ( open_tm_wrt_co B (g_Var_f c) )  )  →
     AnnTyping G (a_CAbs phi a) (a_CPi phi B)
 | An_CApp : ∀ (G:context) (a1:tm) (g:co) (B a b A1:tm),
     AnnTyping G a1 (a_CPi (cEq a b A1) B) →
     AnnDefEq G  (dom  G )  g a b →
     AnnTyping G (a_CApp a1 g)  (open_tm_wrt_co  B   g )
 | An_Fam : ∀ (G:context) (F:Nat) (A a:tm),
     AnnCtx G →
      binds  F  (Ax  a A )   an_toplevel   →
      ( AnnTyping  []  A a_Star )  →
     AnnTyping G (a_Fam F) A
inductive AnnIso : context → available_props → co → constraint → constraint → Prop where    
 | An_PropCong : ∀ (G:context) (D:available_props) (g1:co) (A:tm) (g2:co) (A1 B1 A2 B2:tm),
     AnnDefEq G D g1 A1 A2 →
     AnnDefEq G D g2 B1 B2 →
     AnnPropWff G (cEq A1 B1 A) →
     AnnPropWff G (cEq A2 B2 A) →
     AnnIso G D  ( (g_EqCong g1 A g2) )   ( (cEq A1 B1 A) )   ( (cEq A2 B2 A) )
 | An_CPiFst : ∀ (G:context) (D:available_props) (g:co) (phi1 phi2:constraint) (A2 B2:tm),
     AnnDefEq G D g (a_CPi phi1 A2) (a_CPi phi2 B2) →
     AnnIso G D (g_CPiFst g) phi1 phi2
 | An_IsoSym : ∀ (G:context) (D:available_props) (g:co) (phi2 phi1:constraint),
     AnnIso G D g phi1 phi2 →
     AnnIso G D (g_Sym g) phi2 phi1
 | An_IsoConv : ∀ (G:context) (D:available_props) (a1 a2 A a1' a2' B:tm) (g:co),
     AnnDefEq G D g A B →
     AnnPropWff G (cEq a1 a2 A) →
     AnnPropWff G (cEq a1' a2' B) →
      (  (erase_tm  a1 )   =   (erase_tm  a1' )  )  →
      (  (erase_tm  a2 )   =   (erase_tm  a2' )  )  →
     AnnIso G D (g_IsoConv  ( (cEq a1 a2 A) )   ( (cEq a1' a2' B) )  g)  ( (cEq a1 a2 A) )   ( (cEq a1' a2' B) )
inductive AnnDefEq : context → available_props → co → tm → tm → Prop where    
 | An_Assn : ∀ (G:context) (D:available_props) (c:Nat) (a b A:tm),
     AnnCtx G →
      binds  c  (Co  (cEq a b A) )  G  →
      c ∈ D  →
     AnnDefEq G D (g_Var_f c) a b
 | An_Refl : ∀ (G:context) (D:available_props) (a A:tm),
     AnnTyping G a A →
     AnnDefEq G D (g_Refl a) a a
 | An_EraseEq : ∀ (G:context) (D:available_props) (a b:tm) (g:co) (A B:tm),
     AnnTyping G a A →
     AnnTyping G b B →
      (  (erase_tm  a )   =   (erase_tm  b )  )  →
     AnnDefEq G  (dom  G )  g A B →
     AnnDefEq G D (g_Refl2 a b g) a b
 | An_Sym : ∀ (G:context) (D:available_props) (g:co) (a b B A:tm) (g1:co),
     AnnTyping G b B →
     AnnTyping G a A →
      ( AnnDefEq G  (dom  G )  g1 B A )  →
     AnnDefEq G D g b a →
     AnnDefEq G D (g_Sym g) a b
 | An_Trans : ∀ (G:context) (D:available_props) (g1 g2:co) (a b a1 A A1:tm) (g3:co),
     AnnDefEq G D g1 a a1 →
     AnnDefEq G D g2 a1 b →
      ( AnnTyping G a A )  →
      ( AnnTyping G a1 A1 )  →
      ( AnnDefEq G  (dom  G )  g3 A A1 )  →
     AnnDefEq G D  ( (g_Trans g1 g2) )  a b
 | An_Beta : ∀ (G:context) (D:available_props) (a1 a2 B0 B1:tm),
     AnnTyping G a1 B0 →
     AnnTyping G a2 B1 →
      (  (erase_tm  B0 )   =   (erase_tm  B1 )  )  →
     Beta  (erase_tm  a1 )   (erase_tm  a2 )  →
     AnnDefEq G D (g_Beta a1 a2) a1 a2
 | An_PiCong : ∀ (L:available_props) (G:context) (D:available_props) (rho:relflag) (g1 g2:co) (A1 B1 A2 B3 B2:tm),
     AnnDefEq G D g1 A1 A2 →
      ( ∀ x , x ∉  L  → AnnDefEq  (( [(x, Tm A1)]) ++  G )  D  ( open_co_wrt_tm g2 (a_Var_f x) )   ( open_tm_wrt_tm B1 (a_Var_f x) )    (open_tm_wrt_tm  B2   (a_Var_f x) )   )  →
      ( ∀ x , x ∉  L  →  (  ( open_tm_wrt_tm B3 (a_Var_f x) )   =   (open_tm_wrt_tm  B2   (a_Conv (a_Var_f x) (g_Sym g1)) )  )  )  →
     AnnTyping G (a_Pi rho A1 B1) a_Star →
     AnnTyping G (a_Pi rho A1 B2) a_Star →
     AnnTyping G (a_Pi rho A2 B3) a_Star →
     AnnDefEq G D (g_PiCong rho g1 g2)  ( (a_Pi rho A1 B1) )   ( (a_Pi rho A2 B3) )
 | An_AbsCong : ∀ (L:available_props) (G:context) (D:available_props) (rho:relflag) (g1 g2:co) (A1 b1 A2 b3 b2 B:tm),
     AnnDefEq G D g1 A1 A2 →
      ( ∀ x , x ∉  L  → AnnDefEq  (( [(x, Tm A1)]) ++  G )  D  ( open_co_wrt_tm g2 (a_Var_f x) )   ( open_tm_wrt_tm b1 (a_Var_f x) )    (open_tm_wrt_tm  b2   (a_Var_f x) )   )  →
      ( ∀ x , x ∉  L  →  (  ( open_tm_wrt_tm b3 (a_Var_f x) )   =   (open_tm_wrt_tm  b2   (a_Conv (a_Var_f x) (g_Sym g1)) )  )  )  →
      ( AnnTyping G A1 a_Star )  →
     AnnTyping G A2 a_Star →
      ( ∀ x , x ∉  L  → RhoCheck rho x  (erase_tm   ( open_tm_wrt_tm b1 (a_Var_f x) )  )  )  →
      ( ∀ x , x ∉  L  → RhoCheck rho x  (erase_tm   ( open_tm_wrt_tm b3 (a_Var_f x) )  )  )  →
      ( AnnTyping G  ( (a_Abs rho A1 b2) )  B )  →
     AnnDefEq G D  ( (g_AbsCong rho g1 g2) )   ( (a_Abs rho A1 b1) )   ( (a_Abs rho A2 b3) )
 | An_AppCong : ∀ (G:context) (D:available_props) (g1:co) (rho:relflag) (g2:co) (a1 a2 b1 b2 A B:tm) (g3:co),
     AnnDefEq G D g1 a1 b1 →
     AnnDefEq G D g2 a2 b2 →
     AnnTyping G (a_App a1 rho a2) A →
     AnnTyping G (a_App b1 rho b2) B →
      ( AnnDefEq G  (dom  G )  g3 A B )  →
     AnnDefEq G D (g_AppCong g1 rho g2) (a_App a1 rho a2) (a_App b1 rho b2)
 | An_PiFst : ∀ (G:context) (D:available_props) (g:co) (A1 A2:tm) (rho:relflag) (B1 B2:tm),
     AnnDefEq G D g (a_Pi rho A1 B1) (a_Pi rho A2 B2) →
     AnnDefEq G D (g_PiFst g) A1 A2
 | An_PiSnd : ∀ (G:context) (D:available_props) (g1 g2:co) (B1 a1 B2 a2:tm) (rho:relflag) (A1 A2:tm),
     AnnDefEq G D g1 (a_Pi rho A1 B1) (a_Pi rho A2 B2) →
     AnnDefEq G D g2 a1 a2 →
     AnnTyping G a1 A1 →
     AnnTyping G a2 A2 →
     AnnDefEq G D (g_PiSnd g1 g2)   (open_tm_wrt_tm  B1   a1 )     (open_tm_wrt_tm  B2   a2 )
 | An_CPiCong : ∀ (L:available_props) (G:context) (D:available_props) (g1 g3:co) (phi1:constraint) (B1:tm) (phi2:constraint) (B3 B2:tm),
     AnnIso G D g1 phi1 phi2 →
      ( ∀ c , c ∉  L  → AnnDefEq  (( [(c, Co phi1)]) ++  G )  D  ( open_co_wrt_co g3 (g_Var_f c) )   ( open_tm_wrt_co B1 (g_Var_f c) )    (open_tm_wrt_co  B2   (g_Var_f c) )   )  →
      ( ∀ c , c ∉  L  →  (  ( open_tm_wrt_co B3 (g_Var_f c) )   =   (open_tm_wrt_co  B2   (g_Cast (g_Var_f c) (g_Sym g1)) )  )  )  →
     AnnTyping G (a_CPi phi1 B1) a_Star →
      ( AnnTyping G (a_CPi phi2 B3) a_Star )  →
     AnnTyping G (a_CPi phi1 B2) a_Star →
     AnnDefEq G D  ( (g_CPiCong g1 g3) )   ( (a_CPi phi1 B1) )   ( (a_CPi phi2 B3) )
 | An_CAbsCong : ∀ (L:available_props) (G:context) (D:available_props) (g1 g3 g4:co) (phi1:constraint) (a1:tm) (phi2:constraint) (a3 a2 B1 B B2:tm),
     AnnIso G D g1 phi1 phi2 →
      ( ∀ c , c ∉  L  → AnnDefEq  (( [(c, Co phi1)]) ++  G )  D  ( open_co_wrt_co g3 (g_Var_f c) )   ( open_tm_wrt_co a1 (g_Var_f c) )    (open_tm_wrt_co  a2   (g_Var_f c) )   )  →
      ( ∀ c , c ∉  L  →  (  ( open_tm_wrt_co a3 (g_Var_f c) )   =   (open_tm_wrt_co  a2   (g_Cast (g_Var_f c) (g_Sym g1)) )  )  )  →
     AnnTyping G  ( (a_CAbs phi1 a1) )  (a_CPi phi1 B1) →
     AnnTyping G  ( (a_CAbs phi1 a2) )  B →
     AnnTyping G  ( (a_CAbs phi2 a3) )  (a_CPi phi2 B2) →
     AnnDefEq G  (dom  G )  g4 (a_CPi phi1 B1) (a_CPi phi2 B2) →
     AnnDefEq G D  ( (g_CAbsCong g1 g3 g4) )   ( (a_CAbs phi1 a1) )   ( (a_CAbs phi2 a3) )
 | An_CAppCong : ∀ (G:context) (D:available_props) (g1 g2 g3:co) (a1 b1 a2 b2 a3 b3 A B:tm) (g4:co),
     AnnDefEq G D g1 a1 b1 →
     AnnDefEq G  (dom  G )  g2 a2 b2 →
     AnnDefEq G  (dom  G )  g3 a3 b3 →
     AnnTyping G (a_CApp a1 g2) A →
     AnnTyping G (a_CApp b1 g3) B →
      ( AnnDefEq G  (dom  G )  g4 A B )  →
     AnnDefEq G D (g_CAppCong g1 g2 g3) (a_CApp a1 g2) (a_CApp b1 g3)
 | An_CPiSnd : ∀ (G:context) (D:available_props) (g1 g2 g3:co) (B1 B2 a a' A b b' B:tm),
     AnnDefEq G D g1  ( (a_CPi (cEq a a' A) B1) )   ( (a_CPi (cEq b b' B) B2) )  →
     AnnDefEq G  (dom  G )  g2 a a' →
     AnnDefEq G  (dom  G )  g3 b b' →
     AnnDefEq G D (g_CPiSnd g1 g2 g3)  (open_tm_wrt_co  B1   g2 )   (open_tm_wrt_co  B2   g3 )
 | An_Cast : ∀ (G:context) (D:available_props) (g1 g2:co) (b b' a a' A B:tm),
     AnnDefEq G D g1 a a' →
     AnnIso G D g2 (cEq a a' A) (cEq b b' B) →
     AnnDefEq G D (g_Cast g1 g2) b b'
 | An_IsoSnd : ∀ (G:context) (D:available_props) (g:co) (A B a a' b b':tm),
     AnnIso G D g  ( (cEq a a' A) )   ( (cEq b b' B) )  →
     AnnDefEq G D (g_IsoSnd g) A B
inductive AnnCtx : context → Prop where    
 | An_Empty :
     AnnCtx  []
 | An_ConsTm : ∀ (G:context) (x:Nat) (A:tm),
     AnnCtx G →
     AnnTyping G A a_Star →
      x ∉ (dom  G )  →
     AnnCtx  (( [(x, Tm A)]) ++  G )
 | An_ConsCo : ∀ (G:context) (c:Nat) (phi:constraint),
     AnnCtx G →
     AnnPropWff G phi →
      c ∉ (dom  G )  →
     AnnCtx  (( [(c, Co phi)]) ++  G )
inductive AnnSig : sig → Prop where    
 | An_Sig_Empty :
     AnnSig  []
 | An_Sig_ConsAx : ∀ (S:sig) (F:Nat) (a A:tm),
     AnnSig S →
     AnnTyping  []  A a_Star →
     AnnTyping  []  a A →
      F ∉ (dom  S )  →
     AnnSig  (( [(F, Ax a A)])++ S )
end

end DependentHaskell
