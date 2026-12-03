Require Import Metalib.Metatheory.

Require Export Metalib.LibLNgen.

Require Export Qual.grade_sig.

Require Export Qual.sort_sig.

From mathcomp Require Import ssreflect ssrbool.

Local Open Scope order_scope.

Local Close Scope bool_scope.



Inductive tm : Type :=
 | a_TyUnit : tm
 | a_TmUnit : tm
 | a_Pi (psi:grade) (A:tm) (B:tm)
 | a_Abs (psi:grade) (A:tm) (a:tm)
 | a_App (a:tm) (psi:grade) (b:tm)
 | a_Type (s:sort)
 | a_Var (i:nat)
 | a_CEq (psi:grade) (a:tm) (b:tm) (psi0:grade) (A:tm)
 | a_Refl : tm
 | a_Transp (a:tm) (b:tm)
 | a_T (psi:grade) (A:tm)
 | a_Box (psi:grade) (a:tm)
 | a_Unbox (psi:grade) (a:tm)
 | a_SSigma (psi:grade) (A:tm) (B:tm)
 | a_SPair (a:tm) (psi:grade) (b:tm)
 | a_Proj1 (psi:grade) (a:tm)
 | a_Proj2 (psi:grade) (a:tm)
 | a_Bool : tm
 | a_True : tm
 | a_False : tm
 | a_If (a:tm) (b0:tm) (b1:tm).

Definition lift_ren (r:nat->nat) i := match i with 0 => 0 | S j => S (r j) end.
Fixpoint ren (r:nat->nat) (t:tm) : tm := match t with
| a_TyUnit  => a_TyUnit 
| a_TmUnit  => a_TmUnit 
| a_Pi p A B => a_Pi p (ren r A) (ren (lift_ren r) B)
| a_Abs p A b => a_Abs p (ren r A) (ren (lift_ren r) b)
| a_App a p b => a_App (ren r a) p (ren r b)
| a_Type s => a_Type s
| a_Var i => a_Var (r i)
| a_CEq p a b q A => a_CEq p (ren r a) (ren r b) q (ren r A)
| a_Refl  => a_Refl 
| a_Transp a b => a_Transp (ren r a) (ren r b)
| a_T p A => a_T p (ren r A)
| a_Box p a => a_Box p (ren r a)
| a_Unbox p a => a_Unbox p (ren r a)
| a_SSigma p A B => a_SSigma p (ren r A) (ren (lift_ren r) B)
| a_SPair a p b => a_SPair (ren r a) p (ren r b)
| a_Proj1 p a => a_Proj1 p (ren r a)
| a_Proj2 p a => a_Proj2 p (ren r a)
| a_Bool  => a_Bool 
| a_True  => a_True 
| a_False  => a_False 
| a_If a b c => a_If (ren r a) (ren r b) (ren r c)
end.
Definition lift_inst (r:nat->tm) i := match i with 0 => a_Var 0 | S j => ren S (r j) end.
Fixpoint inst (r:nat->tm) (t:tm) : tm := match t with
| a_TyUnit  => a_TyUnit 
| a_TmUnit  => a_TmUnit 
| a_Pi p A B => a_Pi p (inst r A) (inst (lift_inst r) B)
| a_Abs p A b => a_Abs p (inst r A) (inst (lift_inst r) b)
| a_App a p b => a_App (inst r a) p (inst r b)
| a_Type s => a_Type s
| a_Var i => r i
| a_CEq p a b q A => a_CEq p (inst r a) (inst r b) q (inst r A)
| a_Refl  => a_Refl 
| a_Transp a b => a_Transp (inst r a) (inst r b)
| a_T p A => a_T p (inst r A)
| a_Box p a => a_Box p (inst r a)
| a_Unbox p a => a_Unbox p (inst r a)
| a_SSigma p A B => a_SSigma p (inst r A) (inst (lift_inst r) B)
| a_SPair a p b => a_SPair (inst r a) p (inst r b)
| a_Proj1 p a => a_Proj1 p (inst r a)
| a_Proj2 p a => a_Proj2 p (inst r a)
| a_Bool  => a_Bool 
| a_True  => a_True 
| a_False  => a_False 
| a_If a b c => a_If (inst r a) (inst r b) (inst r c)
end.
Fixpoint lc_at (n:nat) (t:tm) : Prop := match t with
| a_TyUnit  => True
| a_TmUnit  => True
| a_Pi p A B => lc_at n A /\ lc_at (S n) B
| a_Abs p A b => lc_at n A /\ lc_at (S n) b
| a_App a p b => lc_at n a /\ lc_at n b
| a_Type s => True
| a_Var i => Nat.lt i n
| a_CEq p a b q A => lc_at n a /\ lc_at n b /\ lc_at n A
| a_Refl  => True
| a_Transp a b => lc_at n a /\ lc_at n b
| a_T p A => lc_at n A
| a_Box p a => lc_at n a
| a_Unbox p a => lc_at n a
| a_SSigma p A B => lc_at n A /\ lc_at (S n) B
| a_SPair a p b => lc_at n a /\ lc_at n b
| a_Proj1 p a => lc_at n a
| a_Proj2 p a => lc_at n a
| a_Bool  => True
| a_True  => True
| a_False  => True
| a_If a b c => lc_at n a /\ lc_at n b /\ lc_at n c
end.
Definition open_tm_wrt_tm body arg := inst (fun i => match i with 0 => arg | S j => a_Var j end) body.
Definition context := list (grade * tm).
Definition econtext := list grade.
Definition labels (W:context) : econtext := List.map fst W.
Definition lookup_type i (W:context) :=
 option_map (fun '(p,A) => (p,ren (fun j => Nat.add (S i) j) A)) (nth_error W i).
Definition Value (a : tm) : bool :=
  match a with
  | a_SPair _ _ _ => true
  | a_SSigma _ _ _ => true
  | a_Pi _ _ _ => true
  | a_Abs _ _ _ => true
  | a_Type _ => true
  | a_CEq _ _ _ _ _ => true
  | a_Refl => true
  | a_Box psi _ => true
  | a_T psi _ => true
  | a_TyUnit => true
  | a_TmUnit => true
  | a_Bool => true
  | a_True => true
  | a_False => true
  | _ => false
  end.

Section Scope.
Variable external : nat.
Inductive GDefEq : econtext -> grade -> tm -> tm -> Prop :=
 | GE_Var : forall (P:econtext) (psi:grade) (x:nat) (psi0:grade),
      ( psi0  <=  psi )  ->
      nth_error P x = Some psi0  ->
     GDefEq P psi (a_Var x) (a_Var x)
 | GE_Type : forall (P:econtext) (psi:grade) (s:sort),
     GDefEq P psi (a_Type s) (a_Type s)
 | GE_Sym : forall (P:econtext) (psi:grade) (b a:tm),
     GDefEq P psi a b ->
     GDefEq P psi b a
 | GE_Trans : forall (P:econtext) (psi:grade) (a b b0:tm),
     GDefEq P psi a b0 ->
     GDefEq P psi b0 b ->
     GDefEq P psi a b
 | GE_App : forall (P:econtext) (psi:grade) (b0:tm) (psi0:grade) (a0 b1 a1:tm),
     GDefEq P psi b0 b1 ->
     CGDefEq P psi psi0 a0 a1 ->
     GDefEq P psi (a_App b0 psi0 a0) (a_App b1 psi0 a1)
 | GE_Abs : forall (P:econtext) (psi psi0:grade) (A0 b0 A1 b1:tm),
     lc_at (Nat.add (length P) external) A0 ->
     lc_at (Nat.add (length P) external) A1 ->
     GDefEq (psi0 :: P) psi b0 b1 ->
     GDefEq P psi (a_Abs psi0 A0 b0) (a_Abs psi0 A1 b1)
 | GE_Pi : forall (P:econtext) (psi psi0:grade) (A0 B0 A1 B1:tm),
     GDefEq P psi A0 A1 ->
     GDefEq (psi0 :: P) psi B0 B1 ->
     GDefEq P psi (a_Pi psi0 A0 B0) (a_Pi psi0 A1 B1)
 | GE_AppAbs : forall (P:econtext) (psi:grade) (a:tm) (psi0:grade) (b0 a0 b1 A:tm),
     GDefEq P psi a (a_Abs psi0 A a0) ->
     CGDefEq P psi psi0 b0 b1 ->
     GDefEq P psi (a_App a psi0 b0)  (open_tm_wrt_tm  a0   b1 )
 | GE_Refl : forall (P:econtext) (psi:grade),
     GDefEq P psi a_Refl a_Refl
 | GE_Transp : forall (P:econtext) (psi:grade) (a0 b0 a1 b1:tm),
     GDefEq P psi a0 a1 ->
     GDefEq P psi b0 b1 ->
     GDefEq P psi (a_Transp a0 b0) (a_Transp a1 b1)
 | GE_CEq : forall (P:econtext) (psi psi0:grade) (a0 b0:tm) (psi1:grade) (A0 a1 b1 A1:tm),
     lc_at (Nat.add (length P) external) A0 ->
     lc_at (Nat.add (length P) external) A1 ->
     GDefEq P psi a0 a1 ->
     GDefEq P psi b0 b1 ->
      ( psi0  <=  psi )  ->
     GDefEq P psi (a_CEq psi0 a0 b0 psi1 A0) (a_CEq psi0 a1 b1 psi1 A1)
 | GE_TranspRefl : forall (P:econtext) (psi:grade) (a0 b0 b1:tm),
     GDefEq P psi a0 a_Refl ->
     GDefEq P psi b0 b1 ->
     GDefEq P psi (a_Transp a0 b0) b1
 | GE_T : forall (P:econtext) (psi psi0:grade) (A B:tm),
     GDefEq P psi A B ->
     GDefEq P psi (a_T psi0 A) (a_T psi0 B)
 | GE_Box : forall (P:econtext) (psi psi0:grade) (a b:tm),
     CGDefEq P psi psi0 a b ->
     GDefEq P psi (a_Box psi0 a) (a_Box psi0 b)
 | GE_Unbox : forall (P:econtext) (psi psi0:grade) (a b:tm),
     GDefEq P psi a b ->
      ( psi0  <=  psi )  ->
     GDefEq P psi (a_Unbox psi0 a) (a_Unbox psi0 b)
 | GE_UnboxBox : forall (P:econtext) (psi psi0:grade) (a b:tm),
     GDefEq P psi a (a_Box psi0 b) ->
      ( psi0  <=  psi )  ->
     GDefEq P psi (a_Unbox psi0 a) b
 | GE_Proj1Cong : forall (P:econtext) (psi psi0:grade) (a0 a1:tm),
     GDefEq P psi a0 a1 ->
      ( psi0  <=  psi )  ->
     GDefEq P psi (a_Proj1 psi0 a0) (a_Proj1 psi0 a1)
 | GE_Proj2Cong : forall (P:econtext) (psi psi0:grade) (a0 a1:tm),
     GDefEq P psi a0 a1 ->
     GDefEq P psi (a_Proj2 psi0 a0) (a_Proj2 psi0 a1)
 | GE_Proj1Beta : forall (P:econtext) (psi psi0:grade) (b a1 a2:tm),
     GDefEq P psi b (a_SPair a1 psi0 a2) ->
      ( psi0  <=  psi )  ->
     GDefEq P psi (a_Proj1 psi0 b) a1
 | GE_Proj2Beta : forall (P:econtext) (psi psi0:grade) (b a2 a1:tm),
     GDefEq P psi b (a_SPair a1 psi0 a2) ->
     GDefEq P psi (a_Proj2 psi0 b) a2
 | GE_SPair : forall (P:econtext) (psi:grade) (a0:tm) (psi0:grade) (b0 a1 b1:tm),
     CGDefEq P psi psi0 a0 a1 ->
     GDefEq P psi b0 b1 ->
     GDefEq P psi (a_SPair a0 psi0 b0) (a_SPair a1 psi0 b1)
 | GE_SSigma : forall (P:econtext) (psi psi0:grade) (A0 B0 A1 B1:tm),
     GDefEq P psi A0 A1 ->
     GDefEq (psi0 :: P) psi B0 B1 ->
     GDefEq P psi (a_SSigma psi0 A0 B0) (a_SSigma psi0 A1 B1)
 | GE_TyUnit : forall (P:econtext) (psi:grade),
     GDefEq P psi a_TyUnit a_TyUnit
 | GE_TmUnit : forall (P:econtext) (psi:grade),
     GDefEq P psi a_TmUnit a_TmUnit
 | GE_Bool : forall (P:econtext) (psi:grade),
     GDefEq P psi a_Bool a_Bool
 | GE_True : forall (P:econtext) (psi:grade),
     GDefEq P psi a_True a_True
 | GE_False : forall (P:econtext) (psi:grade),
     GDefEq P psi a_False a_False
 | GE_If : forall (P:econtext) (psi:grade) (a0 b0 b1 a1 b2 b3:tm),
     GDefEq P psi a0 a1 ->
     GDefEq P psi b0 b2 ->
     GDefEq P psi b1 b3 ->
     GDefEq P psi (a_If a0 b0 b1) (a_If a1 b2 b3)
 | GE_IfTrue : forall (P:econtext) (psi:grade) (a0 b0 b1 b2 b3:tm),
     GDefEq P psi a0 a_True ->
     GDefEq P psi b0 b2 ->
     GDefEq P psi b1 b3 ->
     GDefEq P psi (a_If a0 b0 b1) b2
 | GE_IfFalse : forall (P:econtext) (psi:grade) (a0 b0 b1 b3 b2:tm),
     GDefEq P psi a0 a_False ->
     GDefEq P psi b0 b2 ->
     GDefEq P psi b1 b3 ->
     GDefEq P psi (a_If a0 b0 b1) b3
with CGDefEq : econtext -> grade -> grade -> tm -> tm -> Prop :=
 | CGE_Leq : forall (P:econtext) (psi psi0:grade) (a b:tm),
      ( psi0  <=  psi )  ->
     GDefEq P psi a b ->
     CGDefEq P psi psi0 a b
 | CGE_NLeq : forall (P:econtext) (psi psi0:grade) (a b:tm),
     lc_at (Nat.add (length P) external) a ->
     lc_at (Nat.add (length P) external) b ->
      not ( psi0  <=  psi )  ->
     CGDefEq P psi psi0 a b.

Inductive DefEq : econtext -> tm -> tm -> Prop :=
 | E_One : forall (P:econtext) (a b:tm) (psi:grade),
     GDefEq P psi a b ->
     DefEq P a b
 | E_Trans : forall (P:econtext) (a b b0:tm),
     DefEq P a b0 ->
     DefEq P b0 b ->
     DefEq P a b.

Inductive Ctx : context -> Prop :=
 | Ctx_Empty :
     Ctx  nil
 | Ctx_Cons : forall (W:context) (psi0:grade) (A:tm) (psi:grade) (s:sort),
     Ctx W ->
     Typing W psi A (a_Type s) ->
      
     Ctx ((psi0,A)::W)
with Typing : context -> grade -> tm -> tm -> Prop :=
 | T_Type : forall (W:context) (psi:grade) (s1 s2:sort),
     Ctx W ->
      axiom  s1   s2  ->
     Typing W psi (a_Type s1) (a_Type s2)
 | T_Var : forall (W:context) (psi:grade) (x:nat) (A:tm) (psi0:grade),
     Ctx W ->
      ( psi0  <=  psi )  ->
      lookup_type x W = Some (psi0,A)  ->
     Typing W psi (a_Var x) A
 | T_Pi : forall (W:context) (psi psi0:grade) (A B:tm) (s3 s1 s2:sort),
     Typing W psi A (a_Type s1) ->
     Typing ((psi0,A)::W) psi B (a_Type s2) ->
      rule_pi  s1   s2   s3  ->
     Typing W psi (a_Pi psi0 A B) (a_Type s3)
 | T_Abs : forall (W:context) (psi psi0:grade) (A b B:tm) (psi1:grade) (s:sort),
     Typing ((psi0,A)::W) psi b B  ->
     Typing W psi1  ( (a_Pi psi0 A B) )  (a_Type s) ->
     Typing W psi (a_Abs psi0 A b) (a_Pi psi0 A B)
 | T_App : forall (W:context) (psi:grade) (b:tm) (psi0:grade) (a B A:tm),
     Typing W psi b (a_Pi psi0 A B) ->
     Typing W psi0 a A ->
     Typing W psi (a_App b psi0 a)  (open_tm_wrt_tm  B   a )
 | T_Conv : forall (W:context) (psi:grade) (a B A:tm) (psi0:grade) (s:sort),
     Typing W psi a A ->
     Typing W psi0 B (a_Type s) ->
     DefEq  (labels  W )  A B ->
     Typing W psi a B
 | T_Refl : forall (W:context) (psi psi0:grade) (a:tm) (psi1:grade) (A:tm) (psi2:grade) (s:sort),
     Typing W psi2  (a_CEq psi0 a a psi1 A)  (a_Type s) ->
     Typing W psi a_Refl  (a_CEq psi0 a a psi1 A)
 | T_CEq : forall (W:context) (psi psi0:grade) (a b:tm) (psi1:grade) (A:tm) (s2:sort) (psi2:grade) (s1:sort),
     Typing W psi1 a A ->
     Typing W psi1 b A ->
     Typing W psi2 A (a_Type s1) ->
      rule_eq  s1   s2  ->
      ( psi1  <=  psi0 )  ->
      ( psi0  <=  psi )  ->
     Typing W psi  (a_CEq psi0 a b psi1 A)  (a_Type s2)
 | T_Transp : forall (W:context) (psi:grade) (a b B a1:tm) (psi0:grade) (A:tm) (psi1:grade) (s:sort) (a0:tm) (psi2:grade) (s1:sort),
     Typing ((psi1,A)::W) psi0 B (a_Type s) ->
     Typing W psi a  (a_CEq psi0 a0 a1 psi1 A)  ->
     Typing W psi b  (open_tm_wrt_tm  B   a0 )  ->
      Typing W psi2 A (a_Type s1)  ->
     Typing W psi (a_Transp a b)  (open_tm_wrt_tm  B   a1 )
 | T_T : forall (W:context) (psi psi0:grade) (A:tm) (s2 s1:sort),
     Typing W psi A (a_Type s1) ->
      rule_t  s1   s2  ->
     Typing W psi (a_T psi0 A) (a_Type s2)
 | T_Box : forall (W:context) (psi psi0:grade) (a A:tm) (psi1:grade) (s:sort),
     Typing W psi0 a A ->
     Typing W psi1 (a_T psi0 A) (a_Type s) ->
     Typing W psi (a_Box psi0 a) (a_T psi0 A)
 | T_Unbox : forall (W:context) (psi psi0:grade) (a A:tm),
     Typing W psi a (a_T psi0 A) ->
      ( psi0  <=  psi )  ->
     Typing W psi (a_Unbox psi0 a) A
 | T_SSigma : forall (W:context) (psi psi0:grade) (A B:tm) (s3 s1 s2:sort),
     Typing W psi A (a_Type s1) ->
     Typing ((psi0,A)::W) psi B (a_Type s2) ->
      rule_sig  s1   s2   s3  ->
     Typing W psi (a_SSigma psi0 A B) (a_Type s3)
 | T_SPair : forall (W:context) (psi:grade) (a:tm) (psi0:grade) (b A B:tm) (psi1:grade) (s:sort),
     Typing W psi1 (a_SSigma psi0 A B) (a_Type s) ->
     Typing W psi0 a A ->
     Typing W psi b  (open_tm_wrt_tm  B   a )  ->
     Typing W psi (a_SPair a psi0 b) (a_SSigma psi0 A B)
 | T_Proj1 : forall (W:context) (psi psi0:grade) (a A B:tm),
     Typing W psi a (a_SSigma psi0 A B) ->
      ( psi0  <=  psi )  ->
     Typing W psi (a_Proj1 psi0 a) A
 | T_Proj2 : forall (W:context) (psi psi0:grade) (a B A:tm),
     Typing W psi a (a_SSigma psi0 A B) ->
     Typing W psi0 (a_Proj1 psi0 a) A ->
     Typing W psi (a_Proj2 psi0 a)  (open_tm_wrt_tm  B   (a_Proj1 psi0 a) )
 | T_TyUnit : forall (W:context) (psi:grade) (s:sort),
     Ctx W ->
      rule_unit  s  ->
     Typing W psi a_TyUnit (a_Type s)
 | T_TmUnit : forall (W:context) (psi psi0:grade) (s:sort),
     Typing W psi0 a_TyUnit (a_Type s) ->
     Typing W psi a_TmUnit a_TyUnit
 | T_Bool : forall (W:context) (psi:grade) (s:sort),
     Ctx W ->
      rule_bool  s  ->
     Typing W psi a_Bool (a_Type s)
 | T_True : forall (W:context) (psi psi0:grade) (s:sort),
     Typing W psi0 a_Bool (a_Type s) ->
     Typing W psi a_True a_Bool
 | T_False : forall (W:context) (psi psi0:grade) (s:sort),
     Typing W psi0 a_Bool (a_Type s) ->
     Typing W psi a_False a_Bool
 | T_If : forall (W:context) (psi:grade) (a b0 b1 A:tm),
     Typing W psi a a_Bool ->
     Typing W psi b0 A ->
     Typing W psi b1 A ->
     Typing W psi (a_If a b0 b1) A.

End Scope.
Section Steps.
Variable width : nat.
Inductive Red : tm -> tm -> Prop :=
 | R_App : forall (a0:tm) (psi0:grade) (b a1:tm),
     lc_at width b ->
     Red a0 a1 ->
     Red (a_App a0 psi0 b) (a_App a1 psi0 b)
 | R_AppAbs : forall (psi0:grade) (A a b:tm),
     lc_at width A ->
     lc_at width (a_Abs psi0 A a) ->
     lc_at width b ->
     Red (a_App  ( (a_Abs psi0 A a) )  psi0 b)  (open_tm_wrt_tm  a   b )
 | R_Transp : forall (a b a0:tm),
     lc_at width b ->
     Red a a0 ->
     Red (a_Transp a b) (a_Transp a0 b)
 | R_TranspRefl : forall (a:tm),
     lc_at width a ->
     Red (a_Transp a_Refl a) a
 | R_Unbox : forall (psi0:grade) (a a0:tm),
     Red a a0 ->
     Red (a_Unbox psi0 a) (a_Unbox psi0 a0)
 | R_UnboxBox : forall (psi0:grade) (a:tm),
     lc_at width a ->
     Red (a_Unbox psi0  ( (a_Box psi0 a) ) ) a
 | R_Proj1Cong : forall (psi:grade) (a a':tm),
     Red a a' ->
     Red (a_Proj1 psi a) (a_Proj1 psi a')
 | R_Proj2Cong : forall (psi:grade) (a a':tm),
     Red a a' ->
     Red (a_Proj2 psi a) (a_Proj2 psi a')
 | R_Proj1Beta : forall (psi:grade) (a1 a2:tm),
     lc_at width a2 ->
     lc_at width a1 ->
     Red (a_Proj1 psi (a_SPair a1 psi a2)) a1
 | R_Proj2Beta : forall (psi:grade) (a1 a2:tm),
     lc_at width a1 ->
     lc_at width a2 ->
     Red (a_Proj2 psi (a_SPair a1 psi a2)) a2
 | R_If : forall (a b0 b1 a':tm),
     lc_at width b0 ->
     lc_at width b1 ->
     Red a a' ->
     Red (a_If a b0 b1) (a_If a' b0 b1)
 | R_IfTrue : forall (b0 b1:tm),
     lc_at width b1 ->
     lc_at width b0 ->
     Red (a_If a_True b0 b1) b0
 | R_IfFalse : forall (b0 b1:tm),
     lc_at width b0 ->
     lc_at width b1 ->
     Red (a_If a_False b0 b1) b1.

Inductive Reds : tm -> tm -> Prop :=
 | Rs_Refl : forall (a:tm),
     lc_at width a ->
     Reds a a
 | Rs_Step : forall (a0 a1 b:tm),
     Red a0 b ->
     Reds b a1 ->
     Reds a0 a1.

End Steps.
