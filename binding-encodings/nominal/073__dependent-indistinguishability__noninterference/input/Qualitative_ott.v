Require Import Metalib.Metatheory.

Require Export Metalib.LibLNgen.

Require Export Qual.grade_sig.

Require Export Qual.sort_sig.

From mathcomp Require Import ssreflect ssrbool.

Local Open Scope order_scope.

Local Close Scope bool_scope.

Definition tmvar : Set := var.

Inductive tm : Type :=
 | a_TyUnit
 | a_TmUnit
 | a_Pi (p:grade) (binder:atom) (A:tm) (B:tm)
 | a_Abs (p:grade) (binder:atom) (A:tm) (b:tm)
 | a_App (a:tm) (p:grade) (b:tm)
 | a_Type (s:sort)
 | a_dangling (i:nat)
 | a_Var_f (x:atom)
 | a_CEq (p:grade) (a:tm) (b:tm) (q:grade) (A:tm)
 | a_Refl
 | a_Transp (a:tm) (b:tm)
 | a_T (p:grade) (A:tm)
 | a_Box (p:grade) (a:tm)
 | a_Unbox (p:grade) (a:tm)
 | a_SSigma (p:grade) (binder:atom) (A:tm) (B:tm)
 | a_SPair (a:tm) (p:grade) (b:tm)
 | a_Proj1 (p:grade) (a:tm)
 | a_Proj2 (p:grade) (a:tm)
 | a_Bool
 | a_True
 | a_False
 | a_If (a:tm) (b:tm) (c:tm).

Definition econtext : Type := list ( atom * grade ).

Definition context : Type := list ( atom * (grade * tm) ).

Fixpoint names (e:tm) : atoms := match e with
| a_TyUnit => {}
| a_TmUnit => {}
| a_Pi p binder A B => (union (union (add binder {}) (names A)) (names B))
| a_Abs p binder A b => (union (union (add binder {}) (names A)) (names b))
| a_App a p b => (union (union {} (names a)) (names b))
| a_Type s => {}
| a_dangling i => {}
| a_Var_f x => (add x {})
| a_CEq p a b q A => (union (union (union {} (names a)) (names b)) (names A))
| a_Refl => {}
| a_Transp a b => (union (union {} (names a)) (names b))
| a_T p A => (union {} (names A))
| a_Box p a => (union {} (names a))
| a_Unbox p a => (union {} (names a))
| a_SSigma p binder A B => (union (union (add binder {}) (names A)) (names B))
| a_SPair a p b => (union (union {} (names a)) (names b))
| a_Proj1 p a => (union {} (names a))
| a_Proj2 p a => (union {} (names a))
| a_Bool => {}
| a_True => {}
| a_False => {}
| a_If a b c => (union (union (union {} (names a)) (names b)) (names c))
end.

Definition swap_atom (x y z:atom) := if Atom.eq_dec z x then y else if Atom.eq_dec z y then x else z.
Fixpoint walk (avoid:atoms) (perm : atom -> atom) (f:atom -> tm) (e:tm) : tm := match e with
| a_TyUnit => a_TyUnit
| a_TmUnit => a_TmUnit
| a_Pi p binder A B => let z := proj1_sig (atom_fresh avoid) in a_Pi p z (walk avoid perm f A) (walk (add z avoid) (fun u => swap_atom (perm binder) z (perm u)) (fun u => if Atom.eq_dec u z then a_Var_f z else f u) B)
| a_Abs p binder A b => let z := proj1_sig (atom_fresh avoid) in a_Abs p z (walk avoid perm f A) (walk (add z avoid) (fun u => swap_atom (perm binder) z (perm u)) (fun u => if Atom.eq_dec u z then a_Var_f z else f u) b)
| a_App a p b => a_App (walk avoid perm f a) p (walk avoid perm f b)
| a_Type s => a_Type s
| a_dangling i => a_dangling i
| a_Var_f x => f (perm x)
| a_CEq p a b q A => a_CEq p (walk avoid perm f a) (walk avoid perm f b) q (walk avoid perm f A)
| a_Refl => a_Refl
| a_Transp a b => a_Transp (walk avoid perm f a) (walk avoid perm f b)
| a_T p A => a_T p (walk avoid perm f A)
| a_Box p a => a_Box p (walk avoid perm f a)
| a_Unbox p a => a_Unbox p (walk avoid perm f a)
| a_SSigma p binder A B => let z := proj1_sig (atom_fresh avoid) in a_SSigma p z (walk avoid perm f A) (walk (add z avoid) (fun u => swap_atom (perm binder) z (perm u)) (fun u => if Atom.eq_dec u z then a_Var_f z else f u) B)
| a_SPair a p b => a_SPair (walk avoid perm f a) p (walk avoid perm f b)
| a_Proj1 p a => a_Proj1 p (walk avoid perm f a)
| a_Proj2 p a => a_Proj2 p (walk avoid perm f a)
| a_Bool => a_Bool
| a_True => a_True
| a_False => a_False
| a_If a b c => a_If (walk avoid perm f a) (walk avoid perm f b) (walk avoid perm f c)
end.
Definition open_tm_wrt_tm x e u := walk (add x (union (names e) (names u))) (fun a:atom => a) (fun y => if Atom.eq_dec y x then u else a_Var_f y) e.
Definition alpha (e f:tm) : Prop := let avoid := union (names e) (names f) in
  walk avoid (fun a:atom => a) a_Var_f e = walk avoid (fun a:atom => a) a_Var_f f.

Inductive lc_tm : tm -> Prop :=
 | lc_a_TyUnit :
     (lc_tm a_TyUnit)
 | lc_a_TmUnit :
     (lc_tm a_TmUnit)
 | lc_a_Pi : forall (binder_B:atom) (psi:grade) (A B:tm),
     (lc_tm A) ->
      (lc_tm B)  ->
     (lc_tm (a_Pi psi binder_B A B))
 | lc_a_Abs : forall (binder_a:atom) (psi:grade) (A a:tm),
     (lc_tm A) ->
      (lc_tm a)  ->
     (lc_tm (a_Abs psi binder_a A a))
 | lc_a_App : forall (a:tm) (psi:grade) (b:tm),
     (lc_tm a) ->
     (lc_tm b) ->
     (lc_tm (a_App a psi b))
 | lc_a_Type : forall (s:sort),
     (lc_tm (a_Type s))
 | lc_a_Var_f : forall (x:tmvar),
     (lc_tm (a_Var_f x))
 | lc_a_CEq : forall (psi:grade) (a b:tm) (psi0:grade) (A:tm),
     (lc_tm a) ->
     (lc_tm b) ->
     (lc_tm A) ->
     (lc_tm (a_CEq psi a b psi0 A))
 | lc_a_Refl :
     (lc_tm a_Refl)
 | lc_a_Transp : forall (a b:tm),
     (lc_tm a) ->
     (lc_tm b) ->
     (lc_tm (a_Transp a b))
 | lc_a_T : forall (psi:grade) (A:tm),
     (lc_tm A) ->
     (lc_tm (a_T psi A))
 | lc_a_Box : forall (psi:grade) (a:tm),
     (lc_tm a) ->
     (lc_tm (a_Box psi a))
 | lc_a_Unbox : forall (psi:grade) (a:tm),
     (lc_tm a) ->
     (lc_tm (a_Unbox psi a))
 | lc_a_SSigma : forall (binder_B:atom) (psi:grade) (A B:tm),
     (lc_tm A) ->
      (lc_tm B)  ->
     (lc_tm (a_SSigma psi binder_B A B))
 | lc_a_SPair : forall (a:tm) (psi:grade) (b:tm),
     (lc_tm a) ->
     (lc_tm b) ->
     (lc_tm (a_SPair a psi b))
 | lc_a_Proj1 : forall (psi:grade) (a:tm),
     (lc_tm a) ->
     (lc_tm (a_Proj1 psi a))
 | lc_a_Proj2 : forall (psi:grade) (a:tm),
     (lc_tm a) ->
     (lc_tm (a_Proj2 psi a))
 | lc_a_Bool :
     (lc_tm a_Bool)
 | lc_a_True :
     (lc_tm a_True)
 | lc_a_False :
     (lc_tm a_False)
 | lc_a_If : forall (a b0 b1:tm),
     (lc_tm a) ->
     (lc_tm b0) ->
     (lc_tm b1) ->
     (lc_tm (a_If a b0 b1)).

Definition labels : context -> econtext :=
  map (fun '(u , s) => u).

Definition Value (a : tm) : bool :=
  match a with
  | a_SPair _ _ _ => true
  | a_SSigma _ _ _ _ => true
  | a_Pi _ _ _ _ => true
  | a_Abs _ _ _ _ => true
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

Inductive GDefEq : econtext -> grade -> tm -> tm -> Prop :=
 | GE_Var : forall (P:econtext) (psi:grade) (x:tmvar) (psi0:grade),
      uniq  P  ->
      ( psi0  <=  psi )  ->
      binds  x   psi0   P  ->
     GDefEq P psi (a_Var_f x) (a_Var_f x)
 | GE_Type : forall (P:econtext) (psi:grade) (s:sort),
      uniq  P  ->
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
 | GE_Abs : forall (binder_b0 binder_b1:atom) (L:vars) (P:econtext) (psi psi0:grade) (A0 b0 A1 b1:tm),
     lc_tm A0 ->
     lc_tm A1 ->
      ( forall x , x \notin  L  -> GDefEq  (  ( x ~ psi0 )  ++ P )  psi  ( open_tm_wrt_tm binder_b0 b0 (a_Var_f x) )   ( open_tm_wrt_tm binder_b1 b1 (a_Var_f x) )  )  ->
     GDefEq P psi (a_Abs psi0 binder_b0 A0 b0) (a_Abs psi0 binder_b1 A1 b1)
 | GE_Pi : forall (binder_B0 binder_B1:atom) (L:vars) (P:econtext) (psi psi0:grade) (A0 B0 A1 B1:tm),
     GDefEq P psi A0 A1 ->
      ( forall x , x \notin  L  -> GDefEq  (  ( x ~ psi0 )  ++ P )  psi  ( open_tm_wrt_tm binder_B0 B0 (a_Var_f x) )   ( open_tm_wrt_tm binder_B1 B1 (a_Var_f x) )  )  ->
     GDefEq P psi (a_Pi psi0 binder_B0 A0 B0) (a_Pi psi0 binder_B1 A1 B1)
 | GE_AppAbs : forall (binder_a0:atom) (P:econtext) (psi:grade) (a:tm) (psi0:grade) (b0 a0 b1 A:tm),
     GDefEq P psi a (a_Abs psi0 binder_a0 A a0) ->
     CGDefEq P psi psi0 b0 b1 ->
     GDefEq P psi (a_App a psi0 b0)  (open_tm_wrt_tm binder_a0 a0   b1 )
 | GE_Refl : forall (P:econtext) (psi:grade),
      uniq  P  ->
     GDefEq P psi a_Refl a_Refl
 | GE_Transp : forall (P:econtext) (psi:grade) (a0 b0 a1 b1:tm),
     GDefEq P psi a0 a1 ->
     GDefEq P psi b0 b1 ->
     GDefEq P psi (a_Transp a0 b0) (a_Transp a1 b1)
 | GE_CEq : forall (P:econtext) (psi psi0:grade) (a0 b0:tm) (psi1:grade) (A0 a1 b1 A1:tm),
     lc_tm A0 ->
     lc_tm A1 ->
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
 | GE_SSigma : forall (binder_B0 binder_B1:atom) (L:vars) (P:econtext) (psi psi0:grade) (A0 B0 A1 B1:tm),
     GDefEq P psi A0 A1 ->
      ( forall x , x \notin  L  -> GDefEq  (  ( x ~ psi0 )  ++ P )  psi  ( open_tm_wrt_tm binder_B0 B0 (a_Var_f x) )   ( open_tm_wrt_tm binder_B1 B1 (a_Var_f x) )  )  ->
     GDefEq P psi (a_SSigma psi0 binder_B0 A0 B0) (a_SSigma psi0 binder_B1 A1 B1)
 | GE_TyUnit : forall (P:econtext) (psi:grade),
      uniq  P  ->
     GDefEq P psi a_TyUnit a_TyUnit
 | GE_TmUnit : forall (P:econtext) (psi:grade),
      uniq  P  ->
     GDefEq P psi a_TmUnit a_TmUnit
 | GE_Bool : forall (P:econtext) (psi:grade),
      uniq  P  ->
     GDefEq P psi a_Bool a_Bool
 | GE_True : forall (P:econtext) (psi:grade),
      uniq  P  ->
     GDefEq P psi a_True a_True
 | GE_False : forall (P:econtext) (psi:grade),
      uniq  P  ->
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
 | GE_Alpha P psi a b a' b' : GDefEq P psi a b -> alpha a a' -> alpha b b' -> GDefEq P psi a' b'
with CGDefEq : econtext -> grade -> grade -> tm -> tm -> Prop :=
 | CGE_Leq : forall (P:econtext) (psi psi0:grade) (a b:tm),
      ( psi0  <=  psi )  ->
     GDefEq P psi a b ->
     CGDefEq P psi psi0 a b
 | CGE_NLeq : forall (P:econtext) (psi psi0:grade) (a b:tm),
     lc_tm a ->
     lc_tm b ->
      not ( psi0  <=  psi )  ->
      uniq  P  ->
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
 | Ctx_Cons : forall (W:context) (x:tmvar) (psi0:grade) (A:tm) (psi:grade) (s:sort),
     Ctx W ->
     Typing W psi A (a_Type s) ->
      ~ AtomSetImpl.In  x  (dom  W )  ->
     Ctx  (  ( x ~( psi0 , A ))  ++ W )
with Typing : context -> grade -> tm -> tm -> Prop :=
 | T_Type : forall (W:context) (psi:grade) (s1 s2:sort),
     Ctx W ->
      axiom  s1   s2  ->
     Typing W psi (a_Type s1) (a_Type s2)
 | T_Var : forall (W:context) (psi:grade) (x:tmvar) (A:tm) (psi0:grade),
     Ctx W ->
      ( psi0  <=  psi )  ->
      binds  x  ( psi0 ,  A )  W  ->
     Typing W psi (a_Var_f x) A
 | T_Pi : forall (binder_B:atom) (L:vars) (W:context) (psi psi0:grade) (A B:tm) (s3 s1 s2:sort),
     Typing W psi A (a_Type s1) ->
      ( forall x , x \notin  L  -> Typing  (  ( x ~( psi0 , A ))  ++ W )  psi  ( open_tm_wrt_tm binder_B B (a_Var_f x) )  (a_Type s2) )  ->
      rule_pi  s1   s2   s3  ->
     Typing W psi (a_Pi psi0 binder_B A B) (a_Type s3)
 | T_Abs : forall (binder_B binder_b:atom) (L:vars) (W:context) (psi psi0:grade) (A b B:tm) (psi1:grade) (s:sort),
      ( forall x , x \notin  L  -> Typing  (  ( x ~( psi0 , A ))  ++ W )  psi  ( open_tm_wrt_tm binder_b b (a_Var_f x) )   ( open_tm_wrt_tm binder_B B (a_Var_f x) )  )  ->
     Typing W psi1  ( (a_Pi psi0 binder_B A B) )  (a_Type s) ->
     Typing W psi (a_Abs psi0 binder_b A b) (a_Pi psi0 binder_B A B)
 | T_App : forall (binder_B:atom) (W:context) (psi:grade) (b:tm) (psi0:grade) (a B A:tm),
     Typing W psi b (a_Pi psi0 binder_B A B) ->
     Typing W psi0 a A ->
     Typing W psi (a_App b psi0 a)  (open_tm_wrt_tm binder_B B   a )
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
 | T_Transp : forall (binder_B:atom) (L:vars) (W:context) (psi:grade) (a b B a1:tm) (psi0:grade) (A:tm) (psi1:grade) (s:sort) (a0:tm) (psi2:grade) (s1:sort),
      ( forall x , x \notin  L  -> Typing  (  ( x ~( psi1 , A ))  ++ W )  psi0  ( open_tm_wrt_tm binder_B B (a_Var_f x) )  (a_Type s) )  ->
     Typing W psi a  (a_CEq psi0 a0 a1 psi1 A)  ->
     Typing W psi b  (open_tm_wrt_tm binder_B B   a0 )  ->
      Typing W psi2 A (a_Type s1)  ->
     Typing W psi (a_Transp a b)  (open_tm_wrt_tm binder_B B   a1 )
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
 | T_SSigma : forall (binder_B:atom) (L:vars) (W:context) (psi psi0:grade) (A B:tm) (s3 s1 s2:sort),
     Typing W psi A (a_Type s1) ->
      ( forall x , x \notin  L  -> Typing  (  ( x ~( psi0 , A ))  ++ W )  psi  ( open_tm_wrt_tm binder_B B (a_Var_f x) )  (a_Type s2) )  ->
      rule_sig  s1   s2   s3  ->
     Typing W psi (a_SSigma psi0 binder_B A B) (a_Type s3)
 | T_SPair : forall (binder_B:atom) (W:context) (psi:grade) (a:tm) (psi0:grade) (b A B:tm) (psi1:grade) (s:sort),
     Typing W psi1 (a_SSigma psi0 binder_B A B) (a_Type s) ->
     Typing W psi0 a A ->
     Typing W psi b  (open_tm_wrt_tm binder_B B   a )  ->
     Typing W psi (a_SPair a psi0 b) (a_SSigma psi0 binder_B A B)
 | T_Proj1 : forall (binder_B:atom) (W:context) (psi psi0:grade) (a A B:tm),
     Typing W psi a (a_SSigma psi0 binder_B A B) ->
      ( psi0  <=  psi )  ->
     Typing W psi (a_Proj1 psi0 a) A
 | T_Proj2 : forall (binder_B:atom) (W:context) (psi psi0:grade) (a B A:tm),
     Typing W psi a (a_SSigma psi0 binder_B A B) ->
     Typing W psi0 (a_Proj1 psi0 a) A ->
     Typing W psi (a_Proj2 psi0 a)  (open_tm_wrt_tm binder_B B   (a_Proj1 psi0 a) )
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
     Typing W psi (a_If a b0 b1) A
 | T_Alpha W psi a A b B : Typing W psi a A -> alpha a b -> alpha A B -> Typing W psi b B.

Inductive Red : tm -> tm -> Prop :=
 | R_App : forall (a0:tm) (psi0:grade) (b a1:tm),
     lc_tm b ->
     Red a0 a1 ->
     Red (a_App a0 psi0 b) (a_App a1 psi0 b)
 | R_AppAbs : forall (binder_a:atom) (psi0:grade) (A a b:tm),
     lc_tm A ->
     lc_tm (a_Abs psi0 binder_a A a) ->
     lc_tm b ->
     Red (a_App  ( (a_Abs psi0 binder_a A a) )  psi0 b)  (open_tm_wrt_tm binder_a a   b )
 | R_Transp : forall (a b a0:tm),
     lc_tm b ->
     Red a a0 ->
     Red (a_Transp a b) (a_Transp a0 b)
 | R_TranspRefl : forall (a:tm),
     lc_tm a ->
     Red (a_Transp a_Refl a) a
 | R_Unbox : forall (psi0:grade) (a a0:tm),
     Red a a0 ->
     Red (a_Unbox psi0 a) (a_Unbox psi0 a0)
 | R_UnboxBox : forall (psi0:grade) (a:tm),
     lc_tm a ->
     Red (a_Unbox psi0  ( (a_Box psi0 a) ) ) a
 | R_Proj1Cong : forall (psi:grade) (a a':tm),
     Red a a' ->
     Red (a_Proj1 psi a) (a_Proj1 psi a')
 | R_Proj2Cong : forall (psi:grade) (a a':tm),
     Red a a' ->
     Red (a_Proj2 psi a) (a_Proj2 psi a')
 | R_Proj1Beta : forall (psi:grade) (a1 a2:tm),
     lc_tm a2 ->
     lc_tm a1 ->
     Red (a_Proj1 psi (a_SPair a1 psi a2)) a1
 | R_Proj2Beta : forall (psi:grade) (a1 a2:tm),
     lc_tm a1 ->
     lc_tm a2 ->
     Red (a_Proj2 psi (a_SPair a1 psi a2)) a2
 | R_If : forall (a b0 b1 a':tm),
     lc_tm b0 ->
     lc_tm b1 ->
     Red a a' ->
     Red (a_If a b0 b1) (a_If a' b0 b1)
 | R_IfTrue : forall (b0 b1:tm),
     lc_tm b1 ->
     lc_tm b0 ->
     Red (a_If a_True b0 b1) b0
 | R_IfFalse : forall (b0 b1:tm),
     lc_tm b0 ->
     lc_tm b1 ->
     Red (a_If a_False b0 b1) b1
 | R_Alpha a b c d : Red a b -> alpha a c -> alpha b d -> Red c d.

Inductive Reds : tm -> tm -> Prop :=
 | Rs_Refl : forall (a:tm),
     lc_tm a ->
     Reds a a
 | Rs_Step : forall (a0 a1 b:tm),
     Red a0 b ->
     Reds b a1 ->
     Reds a0 a1.
