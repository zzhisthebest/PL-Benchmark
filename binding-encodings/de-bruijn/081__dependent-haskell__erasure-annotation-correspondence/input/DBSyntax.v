Require Export Metalib.Metatheory.
(** syntax *)
Definition tmvar := var. (*r variables *)
Definition covar := var. (*r coercion variables *)
Definition datacon := atom.
Definition const := atom.
Definition tyfam := atom.
Inductive relflag : Set :=  (*r relevance flag *)
 | Rel : relflag
 | Irrel : relflag.

Inductive tm : Set :=  (*r types and kinds *)
 | a_Star : tm
 | a_Var (i:nat)
 | a_Abs (rho:relflag) (A:tm) (b:tm)
 | a_UAbs (rho:relflag) (b:tm)
 | a_App (a:tm) (rho:relflag) (b:tm)
 | a_Fam (F:tyfam)
 | a_Const (T:const)
 | a_Pi (rho:relflag) (A:tm) (B:tm)
 | a_Conv (a:tm) (g:co)
 | a_CPi (phi:constraint) (B:tm)
 | a_CAbs (phi:constraint) (b:tm)
 | a_UCAbs (b:tm)
 | a_CApp (a:tm) (g:co)
 | a_Bullet : tm
 | a_DataCon (K:datacon)
 | a_Case (a:tm) (brs5:brs)
with brs : Set :=  (*r case branches *)
 | br_None : brs
 | br_One (K:datacon) (a:tm) (brs5:brs)
with co : Set :=  (*r explicit coercions *)
 | g_Triv : co
 | g_Var_b (_:nat)
 | g_Var_f (c:covar)
 | g_Beta (a:tm) (b:tm)
 | g_Refl (a:tm)
 | g_Refl2 (a:tm) (b:tm) (g:co)
 | g_Sym (g:co)
 | g_Trans (g1:co) (g2:co)
 | g_PiCong (rho:relflag) (g1:co) (g2:co)
 | g_AbsCong (rho:relflag) (g1:co) (g2:co)
 | g_AppCong (g1:co) (rho:relflag) (g2:co)
 | g_PiFst (g:co)
 | g_CPiFst (g:co)
 | g_IsoSnd (g:co)
 | g_PiSnd (g1:co) (g2:co)
 | g_CPiCong (g1:co) (g3:co)
 | g_CAbsCong (g1:co) (g3:co) (g4:co)
 | g_CAppCong (g:co) (g1:co) (g2:co)
 | g_CPiSnd (g:co) (g1:co) (g2:co)
 | g_Cast (g1:co) (g2:co)
 | g_EqCong (g1:co) (A:tm) (g2:co)
 | g_IsoConv (phi1:constraint) (phi2:constraint) (g:co)
 | g_Eta (a:tm)
 | g_Left (g:co) (g':co)
 | g_Right (g:co) (g':co)
with constraint : Set :=  (*r props *)
 | Eq (a:tm) (b:tm) (A:tm).

Inductive sort : Set :=  (*r binding classifier *)
 | Tm (A:tm)
 | Co (phi:constraint).

Inductive sig_sort : Set :=  (*r signature classifier *)
 | Cs (A:tm)
 | Ax (a:tm) (A:tm).

Definition context : Set := list ( atom * sort ).

Definition available_props : Type := atoms.

Definition sig : Set := list (atom * sig_sort).


Definition lift_ren (f : nat -> nat) i := match i with 0 => 0 | S j => S (f j) end.

Fixpoint rename_brs (f : nat -> nat) (brs_6:brs) {struct brs_6}: brs :=
  match brs_6 with
  | br_None => br_None
  | (br_One K a brs5) => br_One K (rename_tm f a) (rename_brs f brs5)
end
with rename_tm (f : nat -> nat) (a_6:tm) {struct a_6}: tm :=
  match a_6 with
  | a_Star => a_Star
  | a_Var i => a_Var (f i)
  | (a_Abs rho A b) => a_Abs rho (rename_tm f A) (rename_tm (lift_ren f) b)
  | (a_UAbs rho b) => a_UAbs rho (rename_tm (lift_ren f) b)
  | (a_App a rho b) => a_App (rename_tm f a) rho (rename_tm f b)
  | (a_Fam F) => a_Fam F
  | (a_Const T) => a_Const T
  | (a_Pi rho A B) => a_Pi rho (rename_tm f A) (rename_tm (lift_ren f) B)
  | (a_Conv a g) => a_Conv (rename_tm f a) (rename_co f g)
  | (a_CPi phi B) => a_CPi (rename_constraint f phi) (rename_tm f B)
  | (a_CAbs phi b) => a_CAbs (rename_constraint f phi) (rename_tm f b)
  | (a_UCAbs b) => a_UCAbs (rename_tm f b)
  | (a_CApp a g) => a_CApp (rename_tm f a) (rename_co f g)
  | a_Bullet => a_Bullet
  | (a_DataCon K) => a_DataCon K
  | (a_Case a brs5) => a_Case (rename_tm f a) (rename_brs f brs5)
end
with rename_constraint (f : nat -> nat) (phi5:constraint) : constraint :=
  match phi5 with
  | (Eq a b A) => Eq (rename_tm f a) (rename_tm f b) (rename_tm f A)
end
with rename_co (f : nat -> nat) (g_5:co) {struct g_5}: co :=
  match g_5 with
  | g_Triv => g_Triv
  | (g_Var_b nat) => g_Var_b nat
  | (g_Var_f c) => g_Var_f c
  | (g_Beta a b) => g_Beta (rename_tm f a) (rename_tm f b)
  | (g_Refl a) => g_Refl (rename_tm f a)
  | (g_Refl2 a b g) => g_Refl2 (rename_tm f a) (rename_tm f b) (rename_co f g)
  | (g_Sym g) => g_Sym (rename_co f g)
  | (g_Trans g1 g2) => g_Trans (rename_co f g1) (rename_co f g2)
  | (g_PiCong rho g1 g2) => g_PiCong rho (rename_co f g1) (rename_co (lift_ren f) g2)
  | (g_AbsCong rho g1 g2) => g_AbsCong rho (rename_co f g1) (rename_co (lift_ren f) g2)
  | (g_AppCong g1 rho g2) => g_AppCong (rename_co f g1) rho (rename_co f g2)
  | (g_PiFst g) => g_PiFst (rename_co f g)
  | (g_CPiFst g) => g_CPiFst (rename_co f g)
  | (g_IsoSnd g) => g_IsoSnd (rename_co f g)
  | (g_PiSnd g1 g2) => g_PiSnd (rename_co f g1) (rename_co f g2)
  | (g_CPiCong g1 g3) => g_CPiCong (rename_co f g1) (rename_co f g3)
  | (g_CAbsCong g1 g3 g4) => g_CAbsCong (rename_co f g1) (rename_co f g3) (rename_co f g4)
  | (g_CAppCong g g1 g2) => g_CAppCong (rename_co f g) (rename_co f g1) (rename_co f g2)
  | (g_CPiSnd g g1 g2) => g_CPiSnd (rename_co f g) (rename_co f g1) (rename_co f g2)
  | (g_Cast g1 g2) => g_Cast (rename_co f g1) (rename_co f g2)
  | (g_EqCong g1 A g2) => g_EqCong (rename_co f g1) (rename_tm f A) (rename_co f g2)
  | (g_IsoConv phi1 phi2 g) => g_IsoConv (rename_constraint f phi1) (rename_constraint f phi2) (rename_co f g)
  | (g_Eta a) => g_Eta (rename_tm f a)
  | (g_Left g g') => g_Left (rename_co f g) (rename_co f g')
  | (g_Right g g') => g_Right (rename_co f g) (rename_co f g')
end.

Definition lift_inst (f : nat -> tm) i := match i with 0 => a_Var 0 | S j => rename_tm S (f j) end.

Fixpoint inst_brs (f : nat -> tm) (brs_6:brs) {struct brs_6}: brs :=
  match brs_6 with
  | br_None => br_None
  | (br_One K a brs5) => br_One K (inst_tm f a) (inst_brs f brs5)
end
with inst_tm (f : nat -> tm) (a_6:tm) {struct a_6}: tm :=
  match a_6 with
  | a_Star => a_Star
  | a_Var i => f i
  | (a_Abs rho A b) => a_Abs rho (inst_tm f A) (inst_tm (lift_inst f) b)
  | (a_UAbs rho b) => a_UAbs rho (inst_tm (lift_inst f) b)
  | (a_App a rho b) => a_App (inst_tm f a) rho (inst_tm f b)
  | (a_Fam F) => a_Fam F
  | (a_Const T) => a_Const T
  | (a_Pi rho A B) => a_Pi rho (inst_tm f A) (inst_tm (lift_inst f) B)
  | (a_Conv a g) => a_Conv (inst_tm f a) (inst_co f g)
  | (a_CPi phi B) => a_CPi (inst_constraint f phi) (inst_tm f B)
  | (a_CAbs phi b) => a_CAbs (inst_constraint f phi) (inst_tm f b)
  | (a_UCAbs b) => a_UCAbs (inst_tm f b)
  | (a_CApp a g) => a_CApp (inst_tm f a) (inst_co f g)
  | a_Bullet => a_Bullet
  | (a_DataCon K) => a_DataCon K
  | (a_Case a brs5) => a_Case (inst_tm f a) (inst_brs f brs5)
end
with inst_constraint (f : nat -> tm) (phi5:constraint) : constraint :=
  match phi5 with
  | (Eq a b A) => Eq (inst_tm f a) (inst_tm f b) (inst_tm f A)
end
with inst_co (f : nat -> tm) (g_5:co) {struct g_5}: co :=
  match g_5 with
  | g_Triv => g_Triv
  | (g_Var_b nat) => g_Var_b nat
  | (g_Var_f c) => g_Var_f c
  | (g_Beta a b) => g_Beta (inst_tm f a) (inst_tm f b)
  | (g_Refl a) => g_Refl (inst_tm f a)
  | (g_Refl2 a b g) => g_Refl2 (inst_tm f a) (inst_tm f b) (inst_co f g)
  | (g_Sym g) => g_Sym (inst_co f g)
  | (g_Trans g1 g2) => g_Trans (inst_co f g1) (inst_co f g2)
  | (g_PiCong rho g1 g2) => g_PiCong rho (inst_co f g1) (inst_co (lift_inst f) g2)
  | (g_AbsCong rho g1 g2) => g_AbsCong rho (inst_co f g1) (inst_co (lift_inst f) g2)
  | (g_AppCong g1 rho g2) => g_AppCong (inst_co f g1) rho (inst_co f g2)
  | (g_PiFst g) => g_PiFst (inst_co f g)
  | (g_CPiFst g) => g_CPiFst (inst_co f g)
  | (g_IsoSnd g) => g_IsoSnd (inst_co f g)
  | (g_PiSnd g1 g2) => g_PiSnd (inst_co f g1) (inst_co f g2)
  | (g_CPiCong g1 g3) => g_CPiCong (inst_co f g1) (inst_co f g3)
  | (g_CAbsCong g1 g3 g4) => g_CAbsCong (inst_co f g1) (inst_co f g3) (inst_co f g4)
  | (g_CAppCong g g1 g2) => g_CAppCong (inst_co f g) (inst_co f g1) (inst_co f g2)
  | (g_CPiSnd g g1 g2) => g_CPiSnd (inst_co f g) (inst_co f g1) (inst_co f g2)
  | (g_Cast g1 g2) => g_Cast (inst_co f g1) (inst_co f g2)
  | (g_EqCong g1 A g2) => g_EqCong (inst_co f g1) (inst_tm f A) (inst_co f g2)
  | (g_IsoConv phi1 phi2 g) => g_IsoConv (inst_constraint f phi1) (inst_constraint f phi2) (inst_co f g)
  | (g_Eta a) => g_Eta (inst_tm f a)
  | (g_Left g g') => g_Left (inst_co f g) (inst_co f g')
  | (g_Right g g') => g_Right (inst_co f g) (inst_co f g')
end.

Definition plug (a : tm) i := match i with 0 => a | S j => a_Var j end.
Definition open_tm_wrt_tm b a := inst_tm (plug a) b.
Definition open_co_wrt_tm b a := inst_co (plug a) b.

Fixpoint open_brs_wrt_co_rec (k:nat) (g5:co) (brs_6:brs) {struct brs_6}: brs :=
  match brs_6 with
  | br_None => br_None
  | (br_One K a brs5) => br_One K (open_tm_wrt_co_rec k g5 a) (open_brs_wrt_co_rec k g5 brs5)
end
with open_tm_wrt_co_rec (k:nat) (g5:co) (a5:tm) {struct a5}: tm :=
  match a5 with
  | a_Star => a_Star
  | a_Var i => a_Var i
  | (a_Abs rho A b) => a_Abs rho (open_tm_wrt_co_rec k g5 A) (open_tm_wrt_co_rec k (rename_co S g5) b)
  | (a_UAbs rho b) => a_UAbs rho (open_tm_wrt_co_rec k (rename_co S g5) b)
  | (a_App a rho b) => a_App (open_tm_wrt_co_rec k g5 a) rho (open_tm_wrt_co_rec k g5 b)
  | (a_Fam F) => a_Fam F
  | (a_Const T) => a_Const T
  | (a_Pi rho A B) => a_Pi rho (open_tm_wrt_co_rec k g5 A) (open_tm_wrt_co_rec k (rename_co S g5) B)
  | (a_Conv a g) => a_Conv (open_tm_wrt_co_rec k g5 a) (open_co_wrt_co_rec k g5 g)
  | (a_CPi phi B) => a_CPi (open_constraint_wrt_co_rec k g5 phi) (open_tm_wrt_co_rec (S k) g5 B)
  | (a_CAbs phi b) => a_CAbs (open_constraint_wrt_co_rec k g5 phi) (open_tm_wrt_co_rec (S k) g5 b)
  | (a_UCAbs b) => a_UCAbs (open_tm_wrt_co_rec (S k) g5 b)
  | (a_CApp a g) => a_CApp (open_tm_wrt_co_rec k g5 a) (open_co_wrt_co_rec k g5 g)
  | a_Bullet => a_Bullet
  | (a_DataCon K) => a_DataCon K
  | (a_Case a brs5) => a_Case (open_tm_wrt_co_rec k g5 a) (open_brs_wrt_co_rec k g5 brs5)
end
with open_constraint_wrt_co_rec (k:nat) (g5:co) (phi5:constraint) : constraint :=
  match phi5 with
  | (Eq a b A) => Eq (open_tm_wrt_co_rec k g5 a) (open_tm_wrt_co_rec k g5 b) (open_tm_wrt_co_rec k g5 A)
end
with open_co_wrt_co_rec (k:nat) (g_5:co) (g__6:co) {struct g__6}: co :=
  match g__6 with
  | g_Triv => g_Triv
  | (g_Var_b nat) =>
      match lt_eq_lt_dec nat k with
        | inleft (left _) => g_Var_b nat
        | inleft (right _) => g_5
        | inright _ => g_Var_b (nat - 1)
      end
  | (g_Var_f c) => g_Var_f c
  | (g_Beta a b) => g_Beta (open_tm_wrt_co_rec k g_5 a) (open_tm_wrt_co_rec k g_5 b)
  | (g_Refl a) => g_Refl (open_tm_wrt_co_rec k g_5 a)
  | (g_Refl2 a b g) => g_Refl2 (open_tm_wrt_co_rec k g_5 a) (open_tm_wrt_co_rec k g_5 b) (open_co_wrt_co_rec k g_5 g)
  | (g_Sym g) => g_Sym (open_co_wrt_co_rec k g_5 g)
  | (g_Trans g1 g2) => g_Trans (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2)
  | (g_PiCong rho g1 g2) => g_PiCong rho (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k (rename_co S g_5) g2)
  | (g_AbsCong rho g1 g2) => g_AbsCong rho (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k (rename_co S g_5) g2)
  | (g_AppCong g1 rho g2) => g_AppCong (open_co_wrt_co_rec k g_5 g1) rho (open_co_wrt_co_rec k g_5 g2)
  | (g_PiFst g) => g_PiFst (open_co_wrt_co_rec k g_5 g)
  | (g_CPiFst g) => g_CPiFst (open_co_wrt_co_rec k g_5 g)
  | (g_IsoSnd g) => g_IsoSnd (open_co_wrt_co_rec k g_5 g)
  | (g_PiSnd g1 g2) => g_PiSnd (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2)
  | (g_CPiCong g1 g3) => g_CPiCong (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec (S k) g_5 g3)
  | (g_CAbsCong g1 g3 g4) => g_CAbsCong (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec (S k) g_5 g3) (open_co_wrt_co_rec k g_5 g4)
  | (g_CAppCong g g1 g2) => g_CAppCong (open_co_wrt_co_rec k g_5 g) (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2)
  | (g_CPiSnd g g1 g2) => g_CPiSnd (open_co_wrt_co_rec k g_5 g) (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2)
  | (g_Cast g1 g2) => g_Cast (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2)
  | (g_EqCong g1 A g2) => g_EqCong (open_co_wrt_co_rec k g_5 g1) (open_tm_wrt_co_rec k g_5 A) (open_co_wrt_co_rec k g_5 g2)
  | (g_IsoConv phi1 phi2 g) => g_IsoConv (open_constraint_wrt_co_rec k g_5 phi1) (open_constraint_wrt_co_rec k g_5 phi2) (open_co_wrt_co_rec k g_5 g)
  | (g_Eta a) => g_Eta (open_tm_wrt_co_rec k g_5 a)
  | (g_Left g g') => g_Left (open_co_wrt_co_rec k g_5 g) (open_co_wrt_co_rec k g_5 g')
  | (g_Right g g') => g_Right (open_co_wrt_co_rec k g_5 g) (open_co_wrt_co_rec k g_5 g')
end.

Definition open_tm_wrt_co b g := open_tm_wrt_co_rec 0 g b.
Definition open_co_wrt_co b g := open_co_wrt_co_rec 0 g b.

Fixpoint erase_tm (a : tm) : tm :=
   match a with
   | a_Star    => a_Star
   | a_Var i => a_Var i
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

Definition FixDef : tm :=
  (a_Abs Irrel a_Star
         (a_Abs Rel (a_Pi Rel (a_Var 0) (a_Var 1))
                (a_App (a_Var 0) Rel
                       (a_App (a_App (a_Fam Fix) Irrel (a_Var 1)) Rel (a_Var 0))))).

Definition FixTy : tm :=
  a_Pi Irrel a_Star
       (a_Pi Rel (a_Pi Rel (a_Var 0) (a_Var 1))
             (a_Var 1)).

Definition an_toplevel : sig := Fix ~ Ax FixDef FixTy.

Definition toplevel : sig := erase_sig an_toplevel.

(** definitions *)
