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
 | a_Pi (psi:grade) (binder:atom) (A:tm) (B:tm)
 | a_Abs (psi:grade) (binder:atom) (A:tm) (a:tm)
 | a_App (a:tm) (psi:grade) (b:tm)
 | a_Type (s:sort)
 | a_dangling (i:nat)
 | a_Var_f (x:tmvar)
 | a_Sum (A1:tm) (A2:tm)
 | a_Inj1 (a:tm)
 | a_Inj2 (a:tm)
 | a_Case (psi:grade) (a:tm) (b1:tm) (b2:tm)
 | a_WSigma (psi:grade) (binder:atom) (A:tm) (B:tm)
 | a_WPair (a:tm) (psi:grade) (b:tm)
 | a_LetPair (psi:grade) (binder:atom) (a:tm) (b:tm)
 | a_SSigma (psi:grade) (binder:atom) (A:tm) (B:tm)
 | a_SPair (a:tm) (psi:grade) (b:tm)
 | a_Proj1 (psi:grade) (a:tm)
 | a_Proj2 (psi:grade) (a:tm).

Definition econtext : Set := list ( atom * grade ).

Definition context : Set := list ( atom * (grade * tm) ).

Fixpoint names (e:tm) : atoms := match e with
| a_TyUnit => {}
| a_TmUnit => {}
| a_Pi psi binder A B => (union (union (add binder {}) (names A)) (names B))
| a_Abs psi binder A a => (union (union (add binder {}) (names A)) (names a))
| a_App a psi b => (union (union {} (names a)) (names b))
| a_Type s => {}
| a_dangling i => {}
| a_Var_f x => (add x {})
| a_Sum A1 A2 => (union (union {} (names A1)) (names A2))
| a_Inj1 a => (union {} (names a))
| a_Inj2 a => (union {} (names a))
| a_Case psi a b1 b2 => (union (union (union {} (names a)) (names b1)) (names b2))
| a_WSigma psi binder A B => (union (union (add binder {}) (names A)) (names B))
| a_WPair a psi b => (union (union {} (names a)) (names b))
| a_LetPair psi binder a b => (union (union (add binder {}) (names a)) (names b))
| a_SSigma psi binder A B => (union (union (add binder {}) (names A)) (names B))
| a_SPair a psi b => (union (union {} (names a)) (names b))
| a_Proj1 psi a => (union {} (names a))
| a_Proj2 psi a => (union {} (names a))
end.
Definition swap_atom (x y z:atom) := if Atom.eq_dec z x then y else if Atom.eq_dec z y then x else z.
Fixpoint walk (avoid:atoms) (perm : atom -> atom) (f:atom -> tm) (e:tm) : tm := match e with
| a_TyUnit => a_TyUnit
| a_TmUnit => a_TmUnit
| a_Pi psi binder A B => let z := proj1_sig (atom_fresh avoid) in a_Pi psi z (walk avoid perm f A) (walk (add z avoid) (fun u => swap_atom (perm binder) z (perm u)) (fun u => if Atom.eq_dec u z then a_Var_f z else f u) B)
| a_Abs psi binder A a => let z := proj1_sig (atom_fresh avoid) in a_Abs psi z (walk avoid perm f A) (walk (add z avoid) (fun u => swap_atom (perm binder) z (perm u)) (fun u => if Atom.eq_dec u z then a_Var_f z else f u) a)
| a_App a psi b => a_App (walk avoid perm f a) psi (walk avoid perm f b)
| a_Type s => a_Type s
| a_dangling i => a_dangling i
| a_Var_f x => f (perm x)
| a_Sum A1 A2 => a_Sum (walk avoid perm f A1) (walk avoid perm f A2)
| a_Inj1 a => a_Inj1 (walk avoid perm f a)
| a_Inj2 a => a_Inj2 (walk avoid perm f a)
| a_Case psi a b1 b2 => a_Case psi (walk avoid perm f a) (walk avoid perm f b1) (walk avoid perm f b2)
| a_WSigma psi binder A B => let z := proj1_sig (atom_fresh avoid) in a_WSigma psi z (walk avoid perm f A) (walk (add z avoid) (fun u => swap_atom (perm binder) z (perm u)) (fun u => if Atom.eq_dec u z then a_Var_f z else f u) B)
| a_WPair a psi b => a_WPair (walk avoid perm f a) psi (walk avoid perm f b)
| a_LetPair psi binder a b => let z := proj1_sig (atom_fresh avoid) in a_LetPair psi z (walk avoid perm f a) (walk (add z avoid) (fun u => swap_atom (perm binder) z (perm u)) (fun u => if Atom.eq_dec u z then a_Var_f z else f u) b)
| a_SSigma psi binder A B => let z := proj1_sig (atom_fresh avoid) in a_SSigma psi z (walk avoid perm f A) (walk (add z avoid) (fun u => swap_atom (perm binder) z (perm u)) (fun u => if Atom.eq_dec u z then a_Var_f z else f u) B)
| a_SPair a psi b => a_SPair (walk avoid perm f a) psi (walk avoid perm f b)
| a_Proj1 psi a => a_Proj1 psi (walk avoid perm f a)
| a_Proj2 psi a => a_Proj2 psi (walk avoid perm f a)
end.
Definition open_tm_wrt_tm x e u := walk (add x (union (names e) (names u))) (fun a:atom => a) (fun y => if Atom.eq_dec y x then u else a_Var_f y) e.
Definition alpha (e f:tm) : Prop := let avoid := union (names e) (names f) in
  walk avoid (fun a:atom => a) a_Var_f e = walk avoid (fun a:atom => a) a_Var_f f.

Inductive lc_tm : tm -> Prop :=
 | lc_a_TyUnit :
     (lc_tm a_TyUnit)
 | lc_a_TmUnit :
     (lc_tm a_TmUnit)
 | lc_a_Pi : forall (bind_B:atom) (psi:grade) (A B:tm),
     (lc_tm A) ->
      (lc_tm B)  ->
     (lc_tm (a_Pi psi bind_B A B))
 | lc_a_Abs : forall (bind_a:atom) (psi:grade) (A a:tm),
     (lc_tm A) ->
      (lc_tm a)  ->
     (lc_tm (a_Abs psi bind_a A a))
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
 | lc_a_WSigma : forall (bind_B:atom) (psi:grade) (A B:tm),
     (lc_tm A) ->
      (lc_tm B)  ->
     (lc_tm (a_WSigma psi bind_B A B))
 | lc_a_WPair : forall (a:tm) (psi:grade) (b:tm),
     (lc_tm a) ->
     (lc_tm b) ->
     (lc_tm (a_WPair a psi b))
 | lc_a_LetPair : forall (bind_b:atom) (psi:grade) (a b:tm),
     (lc_tm a) ->
      (lc_tm b)  ->
     (lc_tm (a_LetPair psi bind_b a b))
 | lc_a_SSigma : forall (bind_B:atom) (psi:grade) (A B:tm),
     (lc_tm A) ->
      (lc_tm B)  ->
     (lc_tm (a_SSigma psi bind_B A B))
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

Definition labels : context -> econtext :=
  map (fun '(u , s) => u).

Definition meet_ctx_l (psi : grade) : context -> context :=
  map (fun '(g, A) => (psi + g, A)).

Inductive Step : tm -> tm -> Prop :=
 | S_AppCong : forall (a:tm) (psi:grade) (b a':tm),
     lc_tm b ->
     Step a a' ->
     Step (a_App a psi b) (a_App a' psi b)
 | S_Beta : forall (bind_a:atom) (psi:grade) (A a b:tm),
     lc_tm A ->
     lc_tm (a_Abs psi bind_a A a) ->
     lc_tm b ->
     Step (a_App  ( (a_Abs psi bind_a A a) )  psi b)  (open_tm_wrt_tm bind_a a b )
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
 | S_LetPairCong : forall (bind_b:atom) (psi:grade) (a b a':tm),
     lc_tm (a_LetPair psi bind_b a b) ->
     Step a a' ->
     Step (a_LetPair psi bind_b a b) (a_LetPair psi bind_b a' b)
 | S_LetPairBeta : forall (bind_b:atom) (psi:grade) (a1 a2 b:tm),
     lc_tm (a_LetPair psi bind_b (a_WPair a1 psi a2) b) ->
     lc_tm a1 ->
     lc_tm a2 ->
     Step (a_LetPair psi bind_b (a_WPair a1 psi a2) b) (a_App  (open_tm_wrt_tm bind_b b a1 )   q_Bot  a2)
 | S_Alpha a b c d : Step a b -> alpha a c -> alpha b d -> Step c d.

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
 | G_Pi : forall (bind_B:atom) (L:vars) (P:econtext) (psi psi0:grade) (A B:tm),
     Grade P psi A ->
      ( forall x , x \notin  L  -> Grade  (  ( x ~ psi )  ++ P )  psi  ( open_tm_wrt_tm bind_B B (a_Var_f x) )  )  ->
     Grade P psi (a_Pi psi0 bind_B A B)
 | G_Abs : forall (bind_b:atom) (L:vars) (P:econtext) (psi psi0:grade) (A b:tm),
      ( forall x , x \notin  L  -> Grade  (  ( x ~ psi0 )  ++ P )  psi  ( open_tm_wrt_tm bind_b b (a_Var_f x) )  )  ->
     CGrade P psi  q_Top  A ->
     Grade P psi (a_Abs psi0 bind_b A b)
 | G_App : forall (P:econtext) (psi:grade) (b:tm) (psi0:grade) (a:tm),
     Grade P psi b ->
     CGrade P psi psi0 a ->
     Grade P psi (a_App b psi0 a)
 | G_WSigma : forall (bind_B:atom) (L:vars) (P:econtext) (psi psi0:grade) (A B:tm),
     Grade P psi A ->
      ( forall x , x \notin  L  -> Grade  (  ( x ~ psi )  ++ P )  psi  ( open_tm_wrt_tm bind_B B (a_Var_f x) )  )  ->
     Grade P psi (a_WSigma psi0 bind_B A B)
 | G_WPair : forall (P:econtext) (psi:grade) (a:tm) (psi0:grade) (b:tm),
     CGrade P psi psi0 a ->
     Grade P psi b ->
     Grade P psi (a_WPair a psi0 b)
 | G_LetPair : forall (bind_c:atom) (L:vars) (P:econtext) (psi psi0:grade) (a c:tm),
     Grade P psi a ->
      ( forall x , x \notin  L  -> Grade  (  (  ( x ~ psi0 )  ++ P )  )  psi  ( open_tm_wrt_tm bind_c c (a_Var_f x) )  )  ->
     Grade P psi (a_LetPair psi0 bind_c a c)
 | G_SSigma : forall (bind_B:atom) (L:vars) (P:econtext) (psi psi0:grade) (A B:tm),
     Grade P psi A ->
      ( forall x , x \notin  L  -> Grade  (  ( x ~ psi )  ++ P )  psi  ( open_tm_wrt_tm bind_B B (a_Var_f x) )  )  ->
     Grade P psi (a_SSigma psi0 bind_B A B)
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
     Grade P psi a_TmUnit
 | G_Alpha P p a b : Grade P p a -> alpha a b -> Grade P p b.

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
 | Eq_Pi : forall (bind_B1 bind_B2:atom) (L:vars) (P:econtext) (psi psi0:grade) (A1 B1 A2 B2:tm),
     DefEq P psi A1 A2 ->
      ( forall x , x \notin  L  -> DefEq  (  ( x ~ psi )  ++ P )  psi  ( open_tm_wrt_tm bind_B1 B1 (a_Var_f x) )   ( open_tm_wrt_tm bind_B2 B2 (a_Var_f x) )  )  ->
     DefEq P psi (a_Pi psi0 bind_B1 A1 B1) (a_Pi psi0 bind_B2 A2 B2)
 | Eq_Abs : forall (bind_b1 bind_b2:atom) (L:vars) (P:econtext) (psi psi0:grade) (A1 b1 A2 b2:tm),
     CDefEq P psi  q_Top  A1 A2 ->
      ( forall x , x \notin  L  -> DefEq  (  ( x ~ psi0 )  ++ P )  psi  ( open_tm_wrt_tm bind_b1 b1 (a_Var_f x) )   ( open_tm_wrt_tm bind_b2 b2 (a_Var_f x) )  )  ->
     DefEq P psi (a_Abs psi0 bind_b1 A1 b1) (a_Abs psi0 bind_b2 A2 b2)
 | Eq_App : forall (P:econtext) (psi:grade) (b1:tm) (psi0:grade) (a1 b2 a2:tm),
     DefEq P psi b1 b2 ->
     CDefEq P psi psi0 a1 a2 ->
     DefEq P psi (a_App b1 psi0 a1) (a_App b2 psi0 a2)
 | Eq_PiFst : forall (bind_B1 bind_B2:atom) (P:econtext) (psi:grade) (A1 A2:tm) (psi0:grade) (B1 B2:tm),
     DefEq P psi (a_Pi psi0 bind_B1 A1 B1) (a_Pi psi0 bind_B2 A2 B2) ->
     DefEq P psi A1 A2
 | Eq_PiSnd : forall (bind_B1 bind_B2:atom) (P:econtext) (psi:grade) (B1 a1 B2 a2:tm) (psi0:grade) (A1 A2:tm),
     DefEq P psi (a_Pi psi0 bind_B1 A1 B1) (a_Pi psi0 bind_B2 A2 B2) ->
     DefEq P psi a1 a2 ->
     DefEq P psi  (open_tm_wrt_tm bind_B1 B1 a1 )   (open_tm_wrt_tm bind_B2 B2 a2 )
 | Eq_WSigma : forall (bind_B1 bind_B2:atom) (L:vars) (P:econtext) (psi psi0:grade) (A1 B1 A2 B2:tm),
     DefEq P psi A1 A2 ->
      ( forall x , x \notin  L  -> DefEq  (  ( x ~ psi )  ++ P )  psi  ( open_tm_wrt_tm bind_B1 B1 (a_Var_f x) )   ( open_tm_wrt_tm bind_B2 B2 (a_Var_f x) )  )  ->
     DefEq P psi (a_WSigma psi0 bind_B1 A1 B1) (a_WSigma psi0 bind_B2 A2 B2)
 | Eq_WSigmaFst : forall (bind_B1 bind_B2:atom) (P:econtext) (psi:grade) (A1 A2:tm) (psi0:grade) (B1 B2:tm),
     DefEq P psi (a_WSigma psi0 bind_B1 A1 B1) (a_WSigma psi0 bind_B2 A2 B2) ->
     DefEq P psi A1 A2
 | Eq_WSigmaSnd : forall (bind_B1 bind_B2:atom) (P:econtext) (psi:grade) (B1 a B2:tm) (psi0:grade) (A1 A2:tm),
     DefEq P psi (a_WSigma psi0 bind_B1 A1 B1) (a_WSigma psi0 bind_B2 A2 B2) ->
     Grade P psi a ->
     DefEq P psi  (open_tm_wrt_tm bind_B1 B1 a )   (open_tm_wrt_tm bind_B2 B2 a )
 | Eq_WPair : forall (P:econtext) (psi:grade) (a1:tm) (psi0:grade) (b1 a2 b2:tm),
     CDefEq P psi psi0 a1 a2 ->
     DefEq P psi b1 b2 ->
     DefEq P psi (a_WPair a1 psi0 b1) (a_WPair a2 psi0 b2)
 | Eq_LetPair : forall (bind_b1 bind_b2:atom) (L:vars) (P:econtext) (psi psi0:grade) (a1 b1 a2 b2:tm),
     DefEq P psi a1 a2 ->
      ( forall x , x \notin  L  -> DefEq   (  ( x ~ psi0 )  ++ P )   psi  ( open_tm_wrt_tm bind_b1 b1 (a_Var_f x) )   ( open_tm_wrt_tm bind_b2 b2 (a_Var_f x) )  )  ->
     DefEq P psi (a_LetPair psi0 bind_b1 a1 b1) (a_LetPair psi0 bind_b2 a2 b2)
 | Eq_SSigma : forall (bind_B1 bind_B2:atom) (L:vars) (P:econtext) (psi psi0:grade) (A1 B1 A2 B2:tm),
     DefEq P psi A1 A2 ->
      ( forall x , x \notin  L  -> DefEq  (  ( x ~ psi )  ++ P )  psi  ( open_tm_wrt_tm bind_B1 B1 (a_Var_f x) )   ( open_tm_wrt_tm bind_B2 B2 (a_Var_f x) )  )  ->
     DefEq P psi (a_SSigma psi0 bind_B1 A1 B1) (a_SSigma psi0 bind_B2 A2 B2)
 | Eq_SSigmaFst : forall (bind_B1 bind_B2:atom) (P:econtext) (psi:grade) (A1 A2:tm) (psi0:grade) (B1 B2:tm),
     DefEq P psi (a_SSigma psi0 bind_B1 A1 B1) (a_SSigma psi0 bind_B2 A2 B2) ->
     DefEq P psi A1 A2
 | Eq_SSigmaSnd : forall (bind_B1 bind_B2:atom) (P:econtext) (psi:grade) (B1 a1 B2 a2:tm) (psi0:grade) (A1 A2:tm),
     DefEq P psi (a_SSigma psi0 bind_B1 A1 B1) (a_SSigma psi0 bind_B2 A2 B2) ->
     DefEq P psi a1 a2 ->
     DefEq P psi  (open_tm_wrt_tm bind_B1 B1 a1 )   (open_tm_wrt_tm bind_B2 B2 a2 )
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
 | Eq_SubstIrrel : forall (bind_b1 bind_b2:atom) (L:vars) (P:econtext) (phi:grade) (b1 a1 b2 a2:tm) (psi:grade),
     lc_tm a1 ->
     lc_tm a2 ->
      True  ->
      True  ->
      ( forall x , x \notin  L  -> DefEq  (  ( x ~ psi )  ++ P )  phi  ( open_tm_wrt_tm bind_b1 b1 (a_Var_f x) )   ( open_tm_wrt_tm bind_b2 b2 (a_Var_f x) )  )  ->
      not (  (  ( psi  <=  phi )  )  )  ->
     DefEq P phi  (open_tm_wrt_tm bind_b1 b1 a1 )   (open_tm_wrt_tm bind_b2 b2 a2 ) 
 | Eq_Alpha P p a b c d : DefEq P p a b -> alpha a c -> alpha b d -> DefEq P p c d.

Inductive Typing : context -> grade -> tm -> tm -> Prop :=
 | T_Type : forall (W:context) (psi:grade) (s1 s2:sort),
      uniq  W  ->
      ( psi  <=   q_C  )  ->
      axiom  s1   s2  ->
     Typing W psi (a_Type s1) (a_Type s2)
 | T_Conv : forall (W:context) (psi:grade) (a B A:tm) (s:sort),
     Typing W psi a A ->
     DefEq  (labels   (meet_ctx_l   q_C    W )  )   q_C  A B ->
     Typing  (meet_ctx_l   q_C    W )   q_C  B (a_Type s) ->
     Typing W psi a B
 | T_Var : forall (W:context) (psi:grade) (x:tmvar) (A:tm) (psi0:grade),
      uniq  W  ->
      ( psi0  <=  psi )  ->
      binds  x  ( psi0 ,  A )  W  ->
      ( psi  <=   q_C  )  ->
     Typing W psi (a_Var_f x) A
 | T_Pi : forall (bind_B:atom) (L:vars) (W:context) (psi psi0:grade) (A B:tm) (s3 s1 s2:sort),
     Typing W psi A (a_Type s1) ->
      ( forall x , x \notin  L  -> Typing  (  ( x ~( psi , A ))  ++ W )  psi  ( open_tm_wrt_tm bind_B B (a_Var_f x) )  (a_Type s2) )  ->
      rule_pi  s1   s2   s3  ->
     Typing W psi (a_Pi psi0 bind_B A B) (a_Type s3)
 | T_Abs : forall (bind_B bind_b:atom) (L:vars) (W:context) (psi psi0:grade) (A b B:tm) (s:sort),
      ( forall x , x \notin  L  -> Typing  (  ( x ~(  (q_join  psi0   psi )  , A ))  ++ W )  psi  ( open_tm_wrt_tm bind_b b (a_Var_f x) )   ( open_tm_wrt_tm bind_B B (a_Var_f x) )  )  ->
     Typing  (meet_ctx_l   q_C    W )   q_C   ( (a_Pi psi0 bind_B A B) )  (a_Type s) ->
     Typing W psi (a_Abs psi0 bind_b A b) (a_Pi psi0 bind_B A B)
 | T_App : forall (bind_B:atom) (W:context) (psi:grade) (b:tm) (psi0:grade) (a B A:tm),
     Typing W psi b (a_Pi psi0 bind_B A B) ->
     Typing W  (q_join  psi0   psi )  a A ->
      ( psi0  <=   q_C  )  ->
     Typing W psi (a_App b psi0 a)  (open_tm_wrt_tm bind_B B a )
 | T_AppIrrel : forall (bind_B:atom) (W:context) (psi:grade) (b:tm) (psi0:grade) (a B A:tm),
     Typing W psi b (a_Pi psi0 bind_B A B) ->
     Typing  (meet_ctx_l   q_C    W )   q_C  a A ->
      (  q_C   <  psi0 )  ->
     Typing W psi (a_App b psi0 a)  (open_tm_wrt_tm bind_B B a )
 | T_WSigma : forall (bind_B:atom) (L:vars) (W:context) (psi psi0:grade) (A B:tm) (s3 s1 s2:sort),
     Typing W psi A (a_Type s1) ->
      ( forall x , x \notin  L  -> Typing  (  ( x ~( psi , A ))  ++ W )  psi  ( open_tm_wrt_tm bind_B B (a_Var_f x) )  (a_Type s2) )  ->
      rule_sig  s1   s2   s3  ->
     Typing W psi (a_WSigma psi0 bind_B A B) (a_Type s3)
 | T_WPair : forall (bind_B:atom) (W:context) (psi:grade) (a:tm) (psi0:grade) (b A B:tm) (s:sort),
     Typing  (meet_ctx_l   q_C    W )   q_C   ( (a_WSigma psi0 bind_B A B) )  (a_Type s) ->
     Typing W  (q_join  psi0   psi )  a A ->
     Typing W psi b  (open_tm_wrt_tm bind_B B a )  ->
      ( psi0  <=   q_C  )  ->
     Typing W psi (a_WPair a psi0 b) (a_WSigma psi0 bind_B A B)
 | T_WPairIrrel : forall (bind_B:atom) (W:context) (psi:grade) (a:tm) (psi0:grade) (b A B:tm) (s:sort),
     Typing  (meet_ctx_l   q_C    W )   q_C   ( (a_WSigma psi0 bind_B A B) )  (a_Type s) ->
     Typing  (meet_ctx_l   q_C    W )   q_C  a A ->
      (  q_C   <  psi0 )  ->
     Typing W psi b  (open_tm_wrt_tm bind_B B a )  ->
     Typing W psi (a_WPair a psi0 b) (a_WSigma psi0 bind_B A B)
| T_LetPair : forall (bind_B bind_c bind_C:atom) (L:vars) (W:context) (psi psi0:grade) (a c C B A:tm) (s:sort),
       ( forall x , x \notin  L  ->
               Typing ((x ~ (q_C, a_WSigma psi0 bind_B A B)) ++ meet_ctx_l q_C W) q_C (open_tm_wrt_tm bind_C C (a_Var_f x)) (a_Type s))  ->
       Typing W psi a (a_WSigma psi0 bind_B A B) ->
       ( forall x , x \notin  L  ->
         forall y,  y \notin L \u {{x}} ->
               Typing ((x ~ ((q_join psi0 psi), A)) ++ W) psi (open_tm_wrt_tm bind_c c (a_Var_f x))
                    (a_Pi q_Bot y (open_tm_wrt_tm bind_B B (a_Var_f x))
                           (open_tm_wrt_tm bind_C C (a_WPair (a_Var_f x) psi0 (a_Var_f y))))) ->
       (Typing W psi (a_LetPair psi0 bind_c a c)  (open_tm_wrt_tm bind_C C a))
 | T_SSigma : forall (bind_B:atom) (L:vars) (W:context) (psi psi0:grade) (A B:tm) (s3 s1 s2:sort),
     Typing W psi A (a_Type s1) ->
      ( forall x , x \notin  L  -> Typing  (  ( x ~( psi , A ))  ++ W )  psi  ( open_tm_wrt_tm bind_B B (a_Var_f x) )  (a_Type s2) )  ->
      rule_sig  s1   s2   s3  ->
     Typing W psi (a_SSigma psi0 bind_B A B) (a_Type s3)
 | T_SPair : forall (bind_B:atom) (W:context) (psi:grade) (a:tm) (psi0:grade) (b A B:tm) (s:sort),
     Typing  (meet_ctx_l   q_C    W )   q_C  (a_SSigma psi0 bind_B A B) (a_Type s) ->
     Typing W  (q_join  psi0   psi )  a A ->
     Typing W psi b  (open_tm_wrt_tm bind_B B a )  ->
      ( psi0  <=   q_C  )  ->
     Typing W psi (a_SPair a psi0 b) (a_SSigma psi0 bind_B A B)
 | T_Proj1 : forall (bind_B:atom) (W:context) (psi psi0:grade) (a A B:tm),
     Typing W psi a (a_SSigma psi0 bind_B A B) ->
      ( psi0  <=  psi )  ->
     Typing W psi (a_Proj1 psi0 a) A
 | T_Proj2 : forall (bind_B:atom) (W:context) (psi psi0:grade) (a B A:tm),
     Typing W psi a (a_SSigma psi0 bind_B A B) ->
      ( psi0  <=   q_C  )  ->
     Typing W psi (a_Proj2 psi0 a)  (open_tm_wrt_tm bind_B B (a_Proj1 psi0 a) )
 | T_Sum : forall (W:context) (psi:grade) (A B:tm) (s:sort),
     Typing W psi A (a_Type s) ->
     Typing W psi B (a_Type s) ->
     Typing W psi (a_Sum A B) (a_Type s)
 | T_Inj1 : forall (W:context) (psi:grade) (a1 A1 A2:tm) (s:sort),
     Typing W psi a1 A1 ->
     Typing  (meet_ctx_l   q_C    W )   q_C  (a_Sum A1 A2) (a_Type s) ->
     Typing W psi (a_Inj1 a1) (a_Sum A1 A2)
 | T_Inj2 : forall (W:context) (psi:grade) (a2 A1 A2:tm) (s:sort),
     Typing W psi a2 A2 ->
     Typing  (meet_ctx_l   q_C    W )   q_C  (a_Sum A1 A2) (a_Type s) ->
     Typing W psi (a_Inj2 a2) (a_Sum A1 A2)
| T_Case : forall (bind_B1 bind_B2 bind_B:atom) (L:vars) (W:context) (psi psi0:grade) (a b1 b2 B:tm) (A1 A2 B1 B2:tm) s,
       ( forall z, z \notin    L ->  Typing  (  (  ( z ~(  q_C  , (a_Sum A1 A2) ))  ++  (  (meet_ctx_l   q_C    W )  )  )  )   q_C  (open_tm_wrt_tm bind_B B (a_Var_f z)) (a_Type s)) ->
     Typing W psi a (a_Sum A1 A2) ->
      ( forall x , x \notin  L  -> alpha ( open_tm_wrt_tm bind_B1 B1 (a_Var_f x) ) (open_tm_wrt_tm bind_B B (a_Inj1 (a_Var_f x)) )    )  ->
      ( forall y , y \notin  L  -> alpha ( open_tm_wrt_tm bind_B2 B2 (a_Var_f y) ) (open_tm_wrt_tm bind_B B (a_Inj2 (a_Var_f y)) )    )  ->
     Typing W psi b1 (a_Pi psi0 bind_B1 A1 B1) ->
     Typing W psi b2 (a_Pi psi0 bind_B2 A2 B2) ->
      ( psi0  <=  psi )  ->
     Typing W psi (a_Case psi0 a b1 b2)  (open_tm_wrt_tm bind_B B a )
 | T_TmUnit : forall (W:context) (psi:grade) (s:sort),
      uniq  W  ->
      ( psi  <=   q_C  )  ->
     Typing W psi a_TyUnit (a_Type s)
 | T_TyUnit : forall (W:context) (psi:grade),
      uniq  W  ->
      ( psi  <=   q_C  )  ->
     Typing W psi a_TmUnit a_TyUnit
 | T_Alpha W p a A b B : Typing W p a A -> alpha a b -> alpha A B -> Typing W p b B.

Inductive Ctx : context -> Prop :=
 | Ctx_Empty :
     Ctx  nil
 | Ctx_Cons : forall (W:context) (x:tmvar) (psi0:grade) (A:tm) (s:sort),
     Ctx W ->
     Typing  (meet_ctx_l   q_C    W )   q_C  A (a_Type s) ->
      ~ AtomSetImpl.In  x  (dom  W )  ->
     Ctx  (  ( x ~( psi0 , A ))  ++ W ) .

Inductive ValueType : tm -> Prop :=
 | ValueType_Type : forall (s:sort),
     ValueType (a_Type s)
 | ValueType_Unit :
     ValueType a_TyUnit
 | ValueType_Pi : forall (bind_B:atom) (psi:grade) (A B:tm),
     lc_tm A ->
     lc_tm (a_Pi psi bind_B A B) ->
     ValueType (a_Pi psi bind_B A B)
 | ValueType_WSigma : forall (bind_B:atom) (psi:grade) (A B:tm),
     lc_tm A ->
     lc_tm (a_WSigma psi bind_B A B) ->
     ValueType (a_WSigma psi bind_B A B)
 | ValueType_SSigma : forall (bind_B:atom) (psi:grade) (A B:tm),
     lc_tm A ->
     lc_tm (a_SSigma psi bind_B A B) ->
     ValueType (a_SSigma psi bind_B A B)
 | ValueType_Sum : forall (A B:tm),
     lc_tm A ->
     lc_tm B ->
     ValueType (a_Sum A B).

Inductive Value : tm -> Prop :=
 | V_ValueType : forall (a:tm),
     ValueType a ->
     Value a
 | V_TmUnit :
     Value a_TmUnit
 | V_Abs : forall (bind_a:atom) (psi:grade) (A a:tm),
     lc_tm A ->
     lc_tm (a_Abs psi bind_a A a) ->
     Value (a_Abs psi bind_a A a)
 | V_WPair : forall (a:tm) (psi:grade) (b:tm),
     lc_tm a ->
     lc_tm b ->
     Value (a_WPair a psi b)
 | V_SPair : forall (a:tm) (psi:grade) (b:tm),
     lc_tm a ->
     lc_tm b ->
     Value (a_SPair a psi b)
 | V_Inj1 : forall (a:tm),
     lc_tm a ->
     Value (a_Inj1 a)
 | V_Inj2 : forall (a:tm),
     lc_tm a ->
     Value (a_Inj2 a).
