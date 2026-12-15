Require Import Metalib.Metatheory.

Require Export Metalib.LibLNgen.

Require Export Qual.grade_sig.

Require Export Qual.sort_sig.



Definition grade : Set := grade.

Definition sort : Set := sort.

Inductive tm : Set :=
 | a_TyUnit : tm
 | a_TmUnit : tm
 | a_Pi (psi:grade) (A:tm) (B:tm)
 | a_Abs (psi:grade) (A:tm) (a:tm)
 | a_App (a:tm) (psi:grade) (b:tm)
 | a_Type (s:sort)
 | a_Var (i:nat)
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

Definition lift_ren (r:nat -> nat) i := match i with 0 => 0 | S j => S (r j) end.
Fixpoint ren (r:nat -> nat) (t:tm) : tm := match t with
| a_TyUnit  => a_TyUnit 
| a_TmUnit  => a_TmUnit 
| a_Pi p A B => a_Pi p (ren r A) (ren (lift_ren r) B)
| a_Abs p A b => a_Abs p (ren r A) (ren (lift_ren r) b)
| a_App a p b => a_App (ren r a) p (ren r b)
| a_Type s => a_Type s
| a_Var i => a_Var (r i)
| a_Sum a b => a_Sum (ren r a) (ren r b)
| a_Inj1 a => a_Inj1 (ren r a)
| a_Inj2 a => a_Inj2 (ren r a)
| a_Case p a b c => a_Case p (ren r a) (ren r b) (ren r c)
| a_WSigma p A B => a_WSigma p (ren r A) (ren (lift_ren r) B)
| a_WPair a p b => a_WPair (ren r a) p (ren r b)
| a_LetPair p a b => a_LetPair p (ren r a) (ren (lift_ren r) b)
| a_SSigma p A B => a_SSigma p (ren r A) (ren (lift_ren r) B)
| a_SPair a p b => a_SPair (ren r a) p (ren r b)
| a_Proj1 p a => a_Proj1 p (ren r a)
| a_Proj2 p a => a_Proj2 p (ren r a)
end.
Definition lift_sub (r:nat -> tm) i :=
  match i with 0 => a_Var 0 | S j => ren S (r j) end.
Fixpoint subst (r:nat -> tm) (t:tm) : tm := match t with
| a_TyUnit  => a_TyUnit 
| a_TmUnit  => a_TmUnit 
| a_Pi p A B => a_Pi p (subst r A) (subst (lift_sub r) B)
| a_Abs p A b => a_Abs p (subst r A) (subst (lift_sub r) b)
| a_App a p b => a_App (subst r a) p (subst r b)
| a_Type s => a_Type s
| a_Var i => r i
| a_Sum a b => a_Sum (subst r a) (subst r b)
| a_Inj1 a => a_Inj1 (subst r a)
| a_Inj2 a => a_Inj2 (subst r a)
| a_Case p a b c => a_Case p (subst r a) (subst r b) (subst r c)
| a_WSigma p A B => a_WSigma p (subst r A) (subst (lift_sub r) B)
| a_WPair a p b => a_WPair (subst r a) p (subst r b)
| a_LetPair p a b => a_LetPair p (subst r a) (subst (lift_sub r) b)
| a_SSigma p A B => a_SSigma p (subst r A) (subst (lift_sub r) B)
| a_SPair a p b => a_SPair (subst r a) p (subst r b)
| a_Proj1 p a => a_Proj1 p (subst r a)
| a_Proj2 p a => a_Proj2 p (subst r a)
end.
Definition open_tm_wrt_tm body arg :=
  subst (fun i => match i with 0 => arg | S j => a_Var j end) body.
Fixpoint lc_at (n:nat) (t:tm) : Prop := match t with
| a_TyUnit  => True
| a_TmUnit  => True
| a_Pi p A B => lc_at n A /\ lc_at (S n) B
| a_Abs p A b => lc_at n A /\ lc_at (S n) b
| a_App a p b => lc_at n a /\ lc_at n b
| a_Type s => True
| a_Var i => (i < n)%nat
| a_Sum a b => lc_at n a /\ lc_at n b
| a_Inj1 a => lc_at n a
| a_Inj2 a => lc_at n a
| a_Case p a b c => lc_at n a /\ lc_at n b /\ lc_at n c
| a_WSigma p A B => lc_at n A /\ lc_at (S n) B
| a_WPair a p b => lc_at n a /\ lc_at n b
| a_LetPair p a b => lc_at n a /\ lc_at (S n) b
| a_SSigma p A B => lc_at n A /\ lc_at (S n) B
| a_SPair a p b => lc_at n a /\ lc_at n b
| a_Proj1 p a => lc_at n a
| a_Proj2 p a => lc_at n a
end.
Inductive Step (width : nat) : tm -> tm -> Prop :=
 | S_AppCong : forall (a:tm) (psi:grade) (b a':tm),
     lc_at width b ->
     Step width a a' ->
     Step width (a_App a psi b) (a_App a' psi b)
 | S_Beta : forall (psi:grade) (A a b:tm),
     lc_at width A ->
     lc_at width (a_Abs psi A a) ->
     lc_at width b ->
     Step width (a_App  ( (a_Abs psi A a) )  psi b)  (open_tm_wrt_tm  a   b )
 | S_CaseCong : forall (psi:grade) (a b1 b2 a':tm),
     lc_at width b1 ->
     lc_at width b2 ->
     Step width a a' ->
     Step width (a_Case psi a b1 b2) (a_Case psi a' b1 b2)
 | S_Case1Beta : forall (psi:grade) (a b1 b2:tm),
     lc_at width b2 ->
     lc_at width b1 ->
     lc_at width a ->
     Step width (a_Case psi  ( (a_Inj1 a) )  b1 b2) (a_App b1 psi a)
 | S_Case2Beta : forall (psi:grade) (a b1 b2:tm),
     lc_at width b1 ->
     lc_at width b2 ->
     lc_at width a ->
     Step width (a_Case psi  ( (a_Inj2 a) )  b1 b2) (a_App b2 psi a)
 | S_Proj1Cong : forall (psi:grade) (a a':tm),
     Step width a a' ->
     Step width (a_Proj1 psi a) (a_Proj1 psi a')
 | S_Proj2Cong : forall (psi:grade) (a a':tm),
     Step width a a' ->
     Step width (a_Proj2 psi a) (a_Proj2 psi a')
 | S_Proj1Beta : forall (psi:grade) (a1 a2:tm),
     lc_at width a2 ->
     lc_at width a1 ->
     Step width (a_Proj1 psi (a_SPair a1 psi a2)) a1
 | S_Proj2Beta : forall (psi:grade) (a1 a2:tm),
     lc_at width a1 ->
     lc_at width a2 ->
     Step width (a_Proj2 psi (a_SPair a1 psi a2)) a2
 | S_LetPairCong : forall (psi:grade) (a b a':tm),
     lc_at width (a_LetPair psi a b) ->
     Step width a a' ->
     Step width (a_LetPair psi a b) (a_LetPair psi a' b)
 | S_LetPairBeta : forall (psi:grade) (a1 a2 b:tm),
     lc_at width (a_LetPair psi (a_WPair a1 psi a2) b) ->
     lc_at width a1 ->
     lc_at width a2 ->
     Step width (a_LetPair psi (a_WPair a1 psi a2) b) (a_App  (open_tm_wrt_tm  b   a1 )   q_Bot  a2).
