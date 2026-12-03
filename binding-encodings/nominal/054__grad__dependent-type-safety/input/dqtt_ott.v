Require Import Metalib.Metatheory.

Require Export Metalib.LibLNgen.

Require Export usage_sig.

Definition tmvar : Set := var.

Definition usage : Set := usage.

Inductive tm : Set :=
 | a_TyUnit  : tm
 | a_TmUnit  : tm
 | a_letunitB (a:tm) (b:tm) (B:tm) : tm
 | a_Pi (binder:atom) (q:usage) (A:tm) (B:tm) : tm
 | a_Lam (binder:atom) (q:usage) (A:tm) (a:tm) : tm
 | a_App (a:tm) (b:tm) : tm
 | a_Box (q:usage) (A:tm) : tm
 | a_LetBoxB (binder:atom) (a:tm) (b:tm) (B:tm) : tm
 | a_Type  : tm
 | a_dangling (i:nat) : tm
 | a_Var_f (x:tmvar) : tm
 | a_box (q:usage) (a:tm) : tm
 | a_Let (binder:atom) (a:tm) (b:tm) : tm
 | a_Sum (A1:tm) (A2:tm) : tm
 | a_Inj1 (a:tm) : tm
 | a_Inj2 (a:tm) : tm
 | a_Case (q:usage) (a:tm) (b1:tm) (b2:tm) (B:tm) : tm
 | a_Sigma (binder:atom) (q:usage) (A:tm) (B:tm) : tm
 | a_Tensor (a:tm) (b:tm) : tm
 | a_Spread (binder:atom) (a:tm) (b:tm) (B:tm) : tm.

Inductive sort : Set :=
 | Tm (A:tm).

Definition D : Set := list ( atom * sort ).

Definition context : Set := list ( atom * (usage * sort ) ).

Fixpoint names (e:tm) : atoms := match e with
| a_TyUnit  => empty
| a_TmUnit  => empty
| a_letunitB a b B => (union (union (union empty (names a)) (names b)) (names B))
| a_Pi binder q A B => (union (union (singleton binder) (names A)) (names B))
| a_Lam binder q A a => (union (union (singleton binder) (names A)) (names a))
| a_App a b => (union (union empty (names a)) (names b))
| a_Box q A => (union empty (names A))
| a_LetBoxB binder a b B => (union (union (union (singleton binder) (names a)) (names b)) (names B))
| a_Type  => empty
| a_dangling i => empty
| a_Var_f x => (singleton x)
| a_box q a => (union empty (names a))
| a_Let binder a b => (union (union (singleton binder) (names a)) (names b))
| a_Sum A1 A2 => (union (union empty (names A1)) (names A2))
| a_Inj1 a => (union empty (names a))
| a_Inj2 a => (union empty (names a))
| a_Case q a b1 b2 B => (union (union (union (union empty (names a)) (names b1)) (names b2)) (names B))
| a_Sigma binder q A B => (union (union (singleton binder) (names A)) (names B))
| a_Tensor a b => (union (union empty (names a)) (names b))
| a_Spread binder a b B => (union (union (union (singleton binder) (names a)) (names b)) (names B))
end.
Fixpoint fv_tm_tm (e:tm) : vars := match e with
| a_TyUnit  => empty
| a_TmUnit  => empty
| a_letunitB a b B => (union (union (union empty (fv_tm_tm a)) (fv_tm_tm b)) (fv_tm_tm B))
| a_Pi binder q A B => (union (union empty (fv_tm_tm A)) (remove binder (fv_tm_tm B)))
| a_Lam binder q A a => (union (union empty (fv_tm_tm A)) (remove binder (fv_tm_tm a)))
| a_App a b => (union (union empty (fv_tm_tm a)) (fv_tm_tm b))
| a_Box q A => (union empty (fv_tm_tm A))
| a_LetBoxB binder a b B => (union (union (union empty (fv_tm_tm a)) (remove binder (fv_tm_tm b))) (fv_tm_tm B))
| a_Type  => empty
| a_dangling i => empty
| a_Var_f x => (singleton x)
| a_box q a => (union empty (fv_tm_tm a))
| a_Let binder a b => (union (union empty (fv_tm_tm a)) (remove binder (fv_tm_tm b)))
| a_Sum A1 A2 => (union (union empty (fv_tm_tm A1)) (fv_tm_tm A2))
| a_Inj1 a => (union empty (fv_tm_tm a))
| a_Inj2 a => (union empty (fv_tm_tm a))
| a_Case q a b1 b2 B => (union (union (union (union empty (fv_tm_tm a)) (fv_tm_tm b1)) (fv_tm_tm b2)) (fv_tm_tm B))
| a_Sigma binder q A B => (union (union empty (fv_tm_tm A)) (remove binder (fv_tm_tm B)))
| a_Tensor a b => (union (union empty (fv_tm_tm a)) (fv_tm_tm b))
| a_Spread binder a b B => (union (union (union empty (fv_tm_tm a)) (remove binder (fv_tm_tm b))) (fv_tm_tm B))
end.
Definition swap_atom (x y z:atom) := if Atom.eq_dec z x then y else if Atom.eq_dec z y then x else z.
Fixpoint walk (avoid:atoms) (perm:atom -> atom) (f:atom -> tm) (e:tm) : tm := match e with
| a_TyUnit  => a_TyUnit 
| a_TmUnit  => a_TmUnit 
| a_letunitB a b B => a_letunitB (walk avoid perm f a) (walk avoid perm f b) (walk avoid perm f B)
| a_Pi binder q A B => let z := proj1_sig (atom_fresh avoid) in a_Pi z q (walk avoid perm f A) (walk (add z avoid) (fun u => swap_atom (perm binder) z (perm u)) (fun u => if Atom.eq_dec u z then a_Var_f z else f u) B)
| a_Lam binder q A a => let z := proj1_sig (atom_fresh avoid) in a_Lam z q (walk avoid perm f A) (walk (add z avoid) (fun u => swap_atom (perm binder) z (perm u)) (fun u => if Atom.eq_dec u z then a_Var_f z else f u) a)
| a_App a b => a_App (walk avoid perm f a) (walk avoid perm f b)
| a_Box q A => a_Box q (walk avoid perm f A)
| a_LetBoxB binder a b B => let z := proj1_sig (atom_fresh avoid) in a_LetBoxB z (walk avoid perm f a) (walk (add z avoid) (fun u => swap_atom (perm binder) z (perm u)) (fun u => if Atom.eq_dec u z then a_Var_f z else f u) b) (walk avoid perm f B)
| a_Type  => a_Type 
| a_dangling i => a_dangling i
| a_Var_f x => f (perm x)
| a_box q a => a_box q (walk avoid perm f a)
| a_Let binder a b => let z := proj1_sig (atom_fresh avoid) in a_Let z (walk avoid perm f a) (walk (add z avoid) (fun u => swap_atom (perm binder) z (perm u)) (fun u => if Atom.eq_dec u z then a_Var_f z else f u) b)
| a_Sum A1 A2 => a_Sum (walk avoid perm f A1) (walk avoid perm f A2)
| a_Inj1 a => a_Inj1 (walk avoid perm f a)
| a_Inj2 a => a_Inj2 (walk avoid perm f a)
| a_Case q a b1 b2 B => a_Case q (walk avoid perm f a) (walk avoid perm f b1) (walk avoid perm f b2) (walk avoid perm f B)
| a_Sigma binder q A B => let z := proj1_sig (atom_fresh avoid) in a_Sigma z q (walk avoid perm f A) (walk (add z avoid) (fun u => swap_atom (perm binder) z (perm u)) (fun u => if Atom.eq_dec u z then a_Var_f z else f u) B)
| a_Tensor a b => a_Tensor (walk avoid perm f a) (walk avoid perm f b)
| a_Spread binder a b B => let z := proj1_sig (atom_fresh avoid) in a_Spread z (walk avoid perm f a) (walk (add z avoid) (fun u => swap_atom (perm binder) z (perm u)) (fun u => if Atom.eq_dec u z then a_Var_f z else f u) b) (walk avoid perm f B)
end.
Definition open_tm_wrt_tm x e u := walk (add x (union (names e) (names u))) (fun a:atom=>a) (fun y=>if Atom.eq_dec y x then u else a_Var_f y) e.
Definition subst_tm_tm u x t := open_tm_wrt_tm x t u.
Definition alpha (a b:tm) := let avoid := union (names a) (names b) in
  walk avoid (fun a:atom=>a) a_Var_f a = walk avoid (fun a:atom=>a) a_Var_f b.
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
 | lc_a_Pi : forall (bind_B:atom) (q:usage) (A B:tm),
     (lc_tm A) ->
      (lc_tm B)  ->
     (lc_tm (a_Pi bind_B q A B))
 | lc_a_Lam : forall (bind_a:atom) (q:usage) (A a:tm),
     (lc_tm A) ->
      (lc_tm a)  ->
     (lc_tm (a_Lam bind_a q A a))
 | lc_a_App : forall (a b:tm),
     (lc_tm a) ->
     (lc_tm b) ->
     (lc_tm (a_App a b))
 | lc_a_Box : forall (q:usage) (A:tm),
     (lc_tm A) ->
     (lc_tm (a_Box q A))
 | lc_a_LetBoxB : forall (bind_b:atom) (a b B:tm),
     (lc_tm a) ->
      (lc_tm b)  ->
     (lc_tm B) ->
     (lc_tm (a_LetBoxB bind_b a b B))
 | lc_a_Type :
     (lc_tm a_Type)
 | lc_a_Var_f : forall (x:tmvar),
     (lc_tm (a_Var_f x))
 | lc_a_box : forall (q:usage) (a:tm),
     (lc_tm a) ->
     (lc_tm (a_box q a))
 | lc_a_Let : forall (bind_b:atom) (a b:tm),
     (lc_tm a) ->
      (lc_tm b)  ->
     (lc_tm (a_Let bind_b a b))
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
 | lc_a_Sigma : forall (bind_B:atom) (q:usage) (A B:tm),
     (lc_tm A) ->
      (lc_tm B)  ->
     (lc_tm (a_Sigma bind_B q A B))
 | lc_a_Tensor : forall (a b:tm),
     (lc_tm a) ->
     (lc_tm b) ->
     (lc_tm (a_Tensor a b))
 | lc_a_Spread : forall (bind_b:atom) (a b B:tm),
     (lc_tm a) ->
      (lc_tm b)  ->
     (lc_tm B) ->
     (lc_tm (a_Spread bind_b a b B)).

Parameter Beta : tm -> tm -> Prop.
(* Conversion acts on terms modulo alpha-renaming. *)
Definition beta_mod_alpha a b := exists a' b', alpha a a' /\ alpha b b' /\ Beta a' b'.
Local Open Scope usage_scope.

Inductive Step : tm -> tm -> Prop :=
 | S_AppCong : forall (a b a':tm),
     lc_tm b ->
     Step a a' ->
     Step (a_App a b) (a_App a' b)
 | S_Beta : forall (bind_a:atom) (q:usage) (A a b:tm),
     lc_tm A ->
     lc_tm (a_Lam bind_a q A a) ->
     lc_tm b ->
     Step (a_App  ( (a_Lam bind_a q A a) )  b)  (open_tm_wrt_tm bind_a a b )
 | S_UnitCong : forall (a b B a':tm),
     lc_tm b ->
     lc_tm B ->
     Step a a' ->
     Step (a_letunitB a b B) (a_letunitB a' b B)
 | S_UnitBeta : forall (b B:tm),
     lc_tm B ->
     lc_tm b ->
     Step (a_letunitB a_TmUnit b B) b
 | S_BoxCong : forall (bind_b:atom) (a b B a':tm),
     lc_tm (a_LetBoxB bind_b a b B) ->
     lc_tm B ->
     Step a a' ->
     Step (a_LetBoxB bind_b a b B) (a_LetBoxB bind_b a' b B)
 | S_BoxBeta : forall (bind_b:atom) (q:usage) (a b B:tm),
     lc_tm (a_LetBoxB bind_b (a_box q a) b B) ->
     lc_tm B ->
     lc_tm a ->
     Step (a_LetBoxB bind_b (a_box q a) b B)  (open_tm_wrt_tm bind_b b a )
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
 | S_SpreadCong : forall (bind_b:atom) (a b B a':tm),
     lc_tm (a_Spread bind_b a b B) ->
     lc_tm B ->
     Step a a' ->
     Step (a_Spread bind_b a b B) (a_Spread bind_b a' b B)
 | S_SpreadBeta : forall (bind_b:atom) (a0 a1 b B:tm),
     lc_tm (a_Spread bind_b (a_Tensor a0 a1) b B) ->
     lc_tm B ->
     lc_tm a0 ->
     lc_tm a1 ->
     Step (a_Spread bind_b (a_Tensor a0 a1) b B) (a_App  (open_tm_wrt_tm bind_b b a0 )  a1)
 | S_Alpha a b c d : Step a b -> alpha a c -> alpha b d -> Step c d.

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
 | T_pi : forall (bind_B:atom) (L:vars) (D5:D) (G1 G2:context) (q:usage) (A B:tm) (r:usage),
     Typing D5 G1 A a_Type ->
      ( forall x , x \notin  L  -> Typing  (  ( x  ~ Tm A )  ++ D5 )   (  ( x ~( r ,Tm  A ))  ++ G2 )   ( open_tm_wrt_tm bind_B B (a_Var_f x) )  a_Type )  ->
     Typing D5  (ctx_plus  G1   G2 )  (a_Pi bind_B q A B) a_Type
 | T_lam : forall (bind_a bind_B:atom) (L:vars) (D5:D) (G1:context) (q:usage) (A a B:tm) (G2:context),
      ( forall x , x \notin  L  -> Typing  (  ( x  ~ Tm A )  ++ D5 )   (  ( x ~( q ,Tm  A ))  ++ G1 )   ( open_tm_wrt_tm bind_a a (a_Var_f x) )   ( open_tm_wrt_tm bind_B B (a_Var_f x) )  )  ->
     Typing D5 G2 A a_Type ->
     Typing D5 G1 (a_Lam bind_a q A a) (a_Pi bind_B q A B)
 | T_app : forall (bind_B:atom) (D5:D) (G1:context) (q:usage) (G2:context) (a b B A:tm),
     Typing D5 G1 a (a_Pi bind_B q A B) ->
     Typing D5 G2 b A ->
     Typing D5  (ctx_plus  G1     (ctx_mul  q   G2 )   )  (a_App a b)  (open_tm_wrt_tm bind_B B b )
 | T_conv : forall (D5:D) (G1:context) (a B A:tm) (G2:context),
     Typing D5 G1 a A ->
     Typing D5 G2 B a_Type ->
      beta_mod_alpha A B ->
     Typing D5 G1 a B
 | T_unit :
     Typing  nil   nil  a_TmUnit a_TyUnit
 | T_Unit :
     Typing  nil   nil  a_TyUnit a_Type
 | T_UnitE : forall (bind_B:atom) (L:vars) (D5:D) (G1 G2:context) (a b:tm) (r:usage) (B B1:tm) (G3:context),
     Typing D5 G1 a a_TyUnit ->
      alpha B1 (open_tm_wrt_tm bind_B B a_TmUnit )   ->
     Typing D5 G2 b B1 ->
      ( forall y , y \notin  L  -> Typing  (  ( y  ~ Tm a_TyUnit )  ++ D5 )   (  ( y ~( r ,Tm  a_TyUnit ))  ++ G3 )   ( open_tm_wrt_tm bind_B B (a_Var_f y) )  a_Type )  ->
     Typing D5  (ctx_plus  G1   G2 )  (a_letunitB a b  ( (a_Lam bind_B r a_TyUnit B) ) )  (open_tm_wrt_tm bind_B B a )
 | T_Box : forall (D5:D) (G:context) (q:usage) (A:tm),
     Typing D5 G A a_Type ->
     Typing D5 G (a_Box q A) a_Type
 | T_box : forall (D5:D) (q:usage) (G:context) (a A:tm),
     Typing D5 G a A ->
     Typing D5  (ctx_mul  q   G )  (a_box q a) (a_Box q A)
 | T_letbox : forall (bind_b bind_B:atom) (L:vars) (D5:D) (G1 G2:context) (a b:tm) (r q:usage) (A B:tm) (G3:context),
     Typing D5 G1 a (a_Box q A) ->
      ( forall x , x \notin  L  -> Typing  (  ( x  ~ Tm A )  ++ D5 )   (  ( x ~( q ,Tm  A ))  ++ G2 )   ( open_tm_wrt_tm bind_b b (a_Var_f x) )   (open_tm_wrt_tm bind_B B (a_box q (a_Var_f x)) )  )  ->
      ( forall y , y \notin  L  -> Typing  (  ( y  ~ Tm (a_Box q A) )  ++ D5 )   (  ( y ~( r ,Tm  (a_Box q A) ))  ++ G3 )   ( open_tm_wrt_tm bind_B B (a_Var_f y) )  a_Type )  ->
     Typing D5  (ctx_plus  G1   G2 )  (a_LetBoxB bind_b a b  ( (a_Lam bind_B r (a_Box q A) B) ) )  (open_tm_wrt_tm bind_B B a )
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
 | T_case : forall (bind_B1 bind_B2 bind_B:atom) (L:vars) (D5:D) (q:usage) (G1 G2:context) (a b1 b2:tm) (r:usage) (A1 A2 B B1 B2:tm) (G3:context),
      (  1   <=  q )  ->
     Typing D5 G1 a (a_Sum A1 A2) ->
      ( forall x , x \notin  L  ->   alpha ( open_tm_wrt_tm bind_B1 B1 (a_Var_f x) ) (open_tm_wrt_tm bind_B B (a_Inj1 (a_Var_f x)) )    )  ->
      ( forall x , x \notin  L  ->   alpha ( open_tm_wrt_tm bind_B2 B2 (a_Var_f x) ) (open_tm_wrt_tm bind_B B (a_Inj2 (a_Var_f x)) )    )  ->
     Typing D5 G2 b1 (a_Pi bind_B1 q A1 B1) ->
     Typing D5 G2 b2 (a_Pi bind_B2 q A2 B2) ->
      ( forall y , y \notin  L  -> Typing  (  ( y  ~ Tm (a_Sum A1 A2) )  ++ D5 )   (  ( y ~( r ,Tm  (a_Sum A1 A2) ))  ++ G3 )   ( open_tm_wrt_tm bind_B B (a_Var_f y) )  a_Type )  ->
     Typing D5  (ctx_plus    (ctx_mul  q   G1 )     G2 )  (a_Case q a b1 b2  ( (a_Lam bind_B r (a_Sum A1 A2) B) ) )  (open_tm_wrt_tm bind_B B a )
 | T_Sigma : forall (bind_B:atom) (L:vars) (D5:D) (G1 G2:context) (q:usage) (A B:tm) (r:usage),
     Typing D5 G1 A a_Type ->
      ( forall x , x \notin  L  -> Typing  (  ( x  ~ Tm A )  ++ D5 )   (  ( x ~( r ,Tm  A ))  ++ G2 )   ( open_tm_wrt_tm bind_B B (a_Var_f x) )  a_Type )  ->
     Typing D5  (ctx_plus  G1   G2 )  (a_Sigma bind_B q A B) a_Type
 | T_Tensor : forall (bind_B:atom) (L:vars) (D5:D) (q:usage) (G1 G2:context) (a b A B:tm) (G3:context) (r:usage),
     Typing D5 G1 a A ->
     Typing D5 G2 b  (open_tm_wrt_tm bind_B B a )  ->
      ( forall x , x \notin  L  -> Typing  (  ( x  ~ Tm A )  ++ D5 )   (  ( x ~( r ,Tm  A ))  ++ G3 )   ( open_tm_wrt_tm bind_B B (a_Var_f x) )  a_Type )  ->
     Typing D5  (ctx_plus    (ctx_mul  q   G1 )     G2 )  (a_Tensor a b) (a_Sigma bind_B q A B)
 | T_Spread : forall (bind_A2 bind_b bind_B:atom) (L:vars) (D5:D) (G1 G2:context) (a b:tm) (r:usage) (A B:tm) (q:usage) (A1 A2:tm) (G3:context),
      alpha A (a_Sigma bind_A2 q A1 A2)  ->
     Typing D5 G1 a A ->
      ( forall x , x \notin L ->
        forall y, y \notin L \u {{x}} ->
           Typing  ((x ~ Tm A1) ++ D5) ((x ~( q ,Tm A1 )) ++ G2 ) (open_tm_wrt_tm bind_b b (a_Var_f x))
               (a_Pi y 1 (open_tm_wrt_tm bind_A2 A2 (a_Var_f x))
                     (open_tm_wrt_tm bind_B B (a_Tensor (a_Var_f x) (a_Var_f y)))))  ->
      ( forall y , y \notin L -> Typing (y ~ Tm A ++ D5)  ((y ~(r , Tm A)) ++ G3)  (open_tm_wrt_tm bind_B B (a_Var_f y)) a_Type)  ->
     Typing D5  (ctx_plus G1 G2)  (a_Spread bind_b a b  (a_Lam bind_B r A B))  (open_tm_wrt_tm bind_B B a) 
 | T_Alpha D5 G a A b B : Typing D5 G a A -> alpha a b -> alpha A B -> Typing D5 G b B.
