namespace DependentHaskell

inductive relflag where
 | Rel : relflag
 | Irrel : relflag

mutual
inductive tm where
 | a_Star : tm
 | a_Var_b (_:Nat) : tm
 | a_Var_f (x:Nat) : tm
 | a_Abs (rho:relflag) (A:tm) (b:tm) : tm
 | a_UAbs (rho:relflag) (b:tm) : tm
 | a_App (a:tm) (rho:relflag) (b:tm) : tm
 | a_Fam (F:Nat) : tm
 | a_Const (T:Nat) : tm
 | a_Pi (rho:relflag) (A:tm) (B:tm) : tm
 | a_Conv (a:tm) (g:co) : tm
 | a_CPi (phi:constraint) (B:tm) : tm
 | a_CAbs (phi:constraint) (b:tm) : tm
 | a_UCAbs (b:tm) : tm
 | a_CApp (a:tm) (g:co) : tm
 | a_Bullet : tm
 | a_DataCon (K:Nat) : tm
 | a_Case (a:tm) (brs5:brs) : tm
inductive brs where
 | br_None : brs
 | br_One (K:Nat) (a:tm) (brs5:brs) : brs
inductive co where
 | g_Triv : co
 | g_Var_b (_:Nat) : co
 | g_Var_f (c:Nat) : co
 | g_Beta (a:tm) (b:tm) : co
 | g_Refl (a:tm) : co
 | g_Refl2 (a:tm) (b:tm) (g:co) : co
 | g_Sym (g:co) : co
 | g_Trans (g1:co) (g2:co) : co
 | g_PiCong (rho:relflag) (g1:co) (g2:co) : co
 | g_AbsCong (rho:relflag) (g1:co) (g2:co) : co
 | g_AppCong (g1:co) (rho:relflag) (g2:co) : co
 | g_PiFst (g:co) : co
 | g_CPiFst (g:co) : co
 | g_IsoSnd (g:co) : co
 | g_PiSnd (g1:co) (g2:co) : co
 | g_CPiCong (g1:co) (g3:co) : co
 | g_CAbsCong (g1:co) (g3:co) (g4:co) : co
 | g_CAppCong (g:co) (g1:co) (g2:co) : co
 | g_CPiSnd (g:co) (g1:co) (g2:co) : co
 | g_Cast (g1:co) (g2:co) : co
 | g_EqCong (g1:co) (A:tm) (g2:co) : co
 | g_IsoConv (phi1:constraint) (phi2:constraint) (g:co) : co
 | g_Eta (a:tm) : co
 | g_Left (g:co) (g':co) : co
 | g_Right (g:co) (g':co) : co
inductive constraint where
 | cEq (a:tm) (b:tm) (A:tm) : constraint

end

inductive sort where
 | Tm (A:tm) : sort
 | Co (phi:constraint) : sort

inductive sig_sort where
 | Cs (A:tm) : sig_sort
 | Ax (a:tm) (A:tm) : sig_sort

open relflag tm brs co constraint sort sig_sort
abbrev context := List (Nat × sort)
abbrev available_props := List Nat
abbrev sig := List (Nat × sig_sort)

mutual
def open_brs_wrt_tm_rec (k : Nat) (a5:tm) (brs_6:brs) : brs :=
  match brs_6 with
  | br_None => br_None
  | (br_One K a brs5) => br_One K (open_tm_wrt_tm_rec k a5 a) (open_brs_wrt_tm_rec k a5 brs5)

def open_tm_wrt_tm_rec (k : Nat) (a5:tm) (a_6:tm) : tm :=
  match a_6 with
  | a_Star => a_Star
  | (a_Var_b i) =>
      if i < k then a_Var_b i else if i = k then a5 else a_Var_b (i - 1)
  | (a_Var_f x) => a_Var_f x
  | (a_Abs rho A b) => a_Abs rho (open_tm_wrt_tm_rec k a5 A) (open_tm_wrt_tm_rec (Nat.succ k) a5 b)
  | (a_UAbs rho b) => a_UAbs rho (open_tm_wrt_tm_rec (Nat.succ k) a5 b)
  | (a_App a rho b) => a_App (open_tm_wrt_tm_rec k a5 a) rho (open_tm_wrt_tm_rec k a5 b)
  | (a_Fam F) => a_Fam F
  | (a_Const T) => a_Const T
  | (a_Pi rho A B) => a_Pi rho (open_tm_wrt_tm_rec k a5 A) (open_tm_wrt_tm_rec (Nat.succ k) a5 B)
  | (a_Conv a g) => a_Conv (open_tm_wrt_tm_rec k a5 a) (open_co_wrt_tm_rec k a5 g)
  | (a_CPi phi B) => a_CPi (open_constraint_wrt_tm_rec k a5 phi) (open_tm_wrt_tm_rec k a5 B)
  | (a_CAbs phi b) => a_CAbs (open_constraint_wrt_tm_rec k a5 phi) (open_tm_wrt_tm_rec k a5 b)
  | (a_UCAbs b) => a_UCAbs (open_tm_wrt_tm_rec k a5 b)
  | (a_CApp a g) => a_CApp (open_tm_wrt_tm_rec k a5 a) (open_co_wrt_tm_rec k a5 g)
  | a_Bullet => a_Bullet
  | (a_DataCon K) => a_DataCon K
  | (a_Case a brs5) => a_Case (open_tm_wrt_tm_rec k a5 a) (open_brs_wrt_tm_rec k a5 brs5)

def open_constraint_wrt_tm_rec (k : Nat) (a5:tm) (phi5:constraint) : constraint :=
  match phi5 with
  | (cEq a b A) => cEq (open_tm_wrt_tm_rec k a5 a) (open_tm_wrt_tm_rec k a5 b) (open_tm_wrt_tm_rec k a5 A)

def open_co_wrt_tm_rec (k : Nat) (a5:tm) (g_5:co) : co :=
  match g_5 with
  | g_Triv => g_Triv
  | (g_Var_b i) => g_Var_b i
  | (g_Var_f c) => g_Var_f c
  | (g_Beta a b) => g_Beta (open_tm_wrt_tm_rec k a5 a) (open_tm_wrt_tm_rec k a5 b)
  | (g_Refl a) => g_Refl (open_tm_wrt_tm_rec k a5 a)
  | (g_Refl2 a b g) => g_Refl2 (open_tm_wrt_tm_rec k a5 a) (open_tm_wrt_tm_rec k a5 b) (open_co_wrt_tm_rec k a5 g)
  | (g_Sym g) => g_Sym (open_co_wrt_tm_rec k a5 g)
  | (g_Trans g1 g2) => g_Trans (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g2)
  | (g_PiCong rho g1 g2) => g_PiCong rho (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec (Nat.succ k) a5 g2)
  | (g_AbsCong rho g1 g2) => g_AbsCong rho (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec (Nat.succ k) a5 g2)
  | (g_AppCong g1 rho g2) => g_AppCong (open_co_wrt_tm_rec k a5 g1) rho (open_co_wrt_tm_rec k a5 g2)
  | (g_PiFst g) => g_PiFst (open_co_wrt_tm_rec k a5 g)
  | (g_CPiFst g) => g_CPiFst (open_co_wrt_tm_rec k a5 g)
  | (g_IsoSnd g) => g_IsoSnd (open_co_wrt_tm_rec k a5 g)
  | (g_PiSnd g1 g2) => g_PiSnd (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g2)
  | (g_CPiCong g1 g3) => g_CPiCong (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g3)
  | (g_CAbsCong g1 g3 g4) => g_CAbsCong (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g3) (open_co_wrt_tm_rec k a5 g4)
  | (g_CAppCong g g1 g2) => g_CAppCong (open_co_wrt_tm_rec k a5 g) (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g2)
  | (g_CPiSnd g g1 g2) => g_CPiSnd (open_co_wrt_tm_rec k a5 g) (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g2)
  | (g_Cast g1 g2) => g_Cast (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g2)
  | (g_EqCong g1 A g2) => g_EqCong (open_co_wrt_tm_rec k a5 g1) (open_tm_wrt_tm_rec k a5 A) (open_co_wrt_tm_rec k a5 g2)
  | (g_IsoConv phi1 phi2 g) => g_IsoConv (open_constraint_wrt_tm_rec k a5 phi1) (open_constraint_wrt_tm_rec k a5 phi2) (open_co_wrt_tm_rec k a5 g)
  | (g_Eta a) => g_Eta (open_tm_wrt_tm_rec k a5 a)
  | (g_Left g g') => g_Left (open_co_wrt_tm_rec k a5 g) (open_co_wrt_tm_rec k a5 g')
  | (g_Right g g') => g_Right (open_co_wrt_tm_rec k a5 g) (open_co_wrt_tm_rec k a5 g')
end

mutual
def open_brs_wrt_co_rec (k : Nat) (g5:co) (brs_6:brs) : brs :=
  match brs_6 with
  | br_None => br_None
  | (br_One K a brs5) => br_One K (open_tm_wrt_co_rec k g5 a) (open_brs_wrt_co_rec k g5 brs5)

def open_tm_wrt_co_rec (k : Nat) (g5:co) (a5:tm) : tm :=
  match a5 with
  | a_Star => a_Star
  | (a_Var_b i) => a_Var_b i
  | (a_Var_f x) => a_Var_f x
  | (a_Abs rho A b) => a_Abs rho (open_tm_wrt_co_rec k g5 A) (open_tm_wrt_co_rec k g5 b)
  | (a_UAbs rho b) => a_UAbs rho (open_tm_wrt_co_rec k g5 b)
  | (a_App a rho b) => a_App (open_tm_wrt_co_rec k g5 a) rho (open_tm_wrt_co_rec k g5 b)
  | (a_Fam F) => a_Fam F
  | (a_Const T) => a_Const T
  | (a_Pi rho A B) => a_Pi rho (open_tm_wrt_co_rec k g5 A) (open_tm_wrt_co_rec k g5 B)
  | (a_Conv a g) => a_Conv (open_tm_wrt_co_rec k g5 a) (open_co_wrt_co_rec k g5 g)
  | (a_CPi phi B) => a_CPi (open_constraint_wrt_co_rec k g5 phi) (open_tm_wrt_co_rec (Nat.succ k) g5 B)
  | (a_CAbs phi b) => a_CAbs (open_constraint_wrt_co_rec k g5 phi) (open_tm_wrt_co_rec (Nat.succ k) g5 b)
  | (a_UCAbs b) => a_UCAbs (open_tm_wrt_co_rec (Nat.succ k) g5 b)
  | (a_CApp a g) => a_CApp (open_tm_wrt_co_rec k g5 a) (open_co_wrt_co_rec k g5 g)
  | a_Bullet => a_Bullet
  | (a_DataCon K) => a_DataCon K
  | (a_Case a brs5) => a_Case (open_tm_wrt_co_rec k g5 a) (open_brs_wrt_co_rec k g5 brs5)

def open_constraint_wrt_co_rec (k : Nat) (g5:co) (phi5:constraint) : constraint :=
  match phi5 with
  | (cEq a b A) => cEq (open_tm_wrt_co_rec k g5 a) (open_tm_wrt_co_rec k g5 b) (open_tm_wrt_co_rec k g5 A)

def open_co_wrt_co_rec (k : Nat) (g_5:co) (g__6:co) : co :=
  match g__6 with
  | g_Triv => g_Triv
  | (g_Var_b i) =>
      if i < k then g_Var_b i else if i = k then g_5 else g_Var_b (i - 1)
  | (g_Var_f c) => g_Var_f c
  | (g_Beta a b) => g_Beta (open_tm_wrt_co_rec k g_5 a) (open_tm_wrt_co_rec k g_5 b)
  | (g_Refl a) => g_Refl (open_tm_wrt_co_rec k g_5 a)
  | (g_Refl2 a b g) => g_Refl2 (open_tm_wrt_co_rec k g_5 a) (open_tm_wrt_co_rec k g_5 b) (open_co_wrt_co_rec k g_5 g)
  | (g_Sym g) => g_Sym (open_co_wrt_co_rec k g_5 g)
  | (g_Trans g1 g2) => g_Trans (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2)
  | (g_PiCong rho g1 g2) => g_PiCong rho (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2)
  | (g_AbsCong rho g1 g2) => g_AbsCong rho (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2)
  | (g_AppCong g1 rho g2) => g_AppCong (open_co_wrt_co_rec k g_5 g1) rho (open_co_wrt_co_rec k g_5 g2)
  | (g_PiFst g) => g_PiFst (open_co_wrt_co_rec k g_5 g)
  | (g_CPiFst g) => g_CPiFst (open_co_wrt_co_rec k g_5 g)
  | (g_IsoSnd g) => g_IsoSnd (open_co_wrt_co_rec k g_5 g)
  | (g_PiSnd g1 g2) => g_PiSnd (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2)
  | (g_CPiCong g1 g3) => g_CPiCong (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec (Nat.succ k) g_5 g3)
  | (g_CAbsCong g1 g3 g4) => g_CAbsCong (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec (Nat.succ k) g_5 g3) (open_co_wrt_co_rec k g_5 g4)
  | (g_CAppCong g g1 g2) => g_CAppCong (open_co_wrt_co_rec k g_5 g) (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2)
  | (g_CPiSnd g g1 g2) => g_CPiSnd (open_co_wrt_co_rec k g_5 g) (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2)
  | (g_Cast g1 g2) => g_Cast (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2)
  | (g_EqCong g1 A g2) => g_EqCong (open_co_wrt_co_rec k g_5 g1) (open_tm_wrt_co_rec k g_5 A) (open_co_wrt_co_rec k g_5 g2)
  | (g_IsoConv phi1 phi2 g) => g_IsoConv (open_constraint_wrt_co_rec k g_5 phi1) (open_constraint_wrt_co_rec k g_5 phi2) (open_co_wrt_co_rec k g_5 g)
  | (g_Eta a) => g_Eta (open_tm_wrt_co_rec k g_5 a)
  | (g_Left g g') => g_Left (open_co_wrt_co_rec k g_5 g) (open_co_wrt_co_rec k g_5 g')
  | (g_Right g g') => g_Right (open_co_wrt_co_rec k g_5 g) (open_co_wrt_co_rec k g_5 g')
end

def open_tm_wrt_co g5 a5 := open_tm_wrt_co_rec 0 a5 g5

def open_co_wrt_tm a5 g_5 := open_co_wrt_tm_rec 0 g_5 a5

def open_tm_wrt_tm a5 a_6 := open_tm_wrt_tm_rec 0 a_6 a5

def open_co_wrt_co g_5 g__6 := open_co_wrt_co_rec 0 g__6 g_5

end DependentHaskell
