Require Import Metalib.Metatheory.
Require Export Qual.grade_sig Qual.sort_sig.
From Stdlib Require Import Lia.
Local Open Scope nat_scope.
Inductive shape (D:Type) : Type :=
| v_TyUnit  : shape D
| v_TmUnit  : shape D
| v_Pi (psi:grade) (A:D) (B:D -> D) : shape D
| v_Abs (psi:grade) (A:D) (a:D -> D) : shape D
| v_App (a:D) (psi:grade) (b:D) : shape D
| v_Type (s:sort) : shape D
| v_Var_b (i:nat) : shape D
| v_Var_f (x:atom) : shape D
| v_CEq (psi:grade) (a:D) (b:D) (psi0:grade) (A:D) : shape D
| v_Refl  : shape D
| v_Transp (a:D) (b:D) : shape D
| v_T (psi:grade) (A:D) : shape D
| v_Box (psi:grade) (a:D) : shape D
| v_Unbox (psi:grade) (a:D) : shape D
| v_SSigma (psi:grade) (A:D) (B:D -> D) : shape D
| v_SPair (a:D) (psi:grade) (b:D) : shape D
| v_Proj1 (psi:grade) (a:D) : shape D
| v_Proj2 (psi:grade) (a:D) : shape D
| v_Bool  : shape D
| v_True  : shape D
| v_False  : shape D
| v_If (a:D) (b0:D) (b1:D) : shape D.
Arguments v_TyUnit {D}.
Arguments v_TmUnit {D}.
Arguments v_Pi {D}.
Arguments v_Abs {D}.
Arguments v_App {D}.
Arguments v_Type {D}.
Arguments v_Var_b {D}.
Arguments v_Var_f {D}.
Arguments v_CEq {D}.
Arguments v_Refl {D}.
Arguments v_Transp {D}.
Arguments v_T {D}.
Arguments v_Box {D}.
Arguments v_Unbox {D}.
Arguments v_SSigma {D}.
Arguments v_SPair {D}.
Arguments v_Proj1 {D}.
Arguments v_Proj2 {D}.
Arguments v_Bool {D}.
Arguments v_True {D}.
Arguments v_False {D}.
Arguments v_If {D}.
Definition head {D} (v:shape D) : nat := match v with
| v_TyUnit  => 0
| v_TmUnit  => 1
| v_Pi _ _ _ => 2
| v_Abs _ _ _ => 3
| v_App _ _ _ => 4
| v_Type _ => 5
| v_Var_b _ => 6
| v_Var_f _ => 7
| v_CEq _ _ _ _ _ => 8
| v_Refl  => 9
| v_Transp _ _ => 10
| v_T _ _ => 11
| v_Box _ _ => 12
| v_Unbox _ _ => 13
| v_SSigma _ _ _ => 14
| v_SPair _ _ _ => 15
| v_Proj1 _ _ => 16
| v_Proj2 _ _ => 17
| v_Bool  => 18
| v_True  => 19
| v_False  => 20
| v_If _ _ _ => 21
end.
Module Type HOAS.
Parameter tm : Type.
Parameter Body : (tm -> tm) -> Prop.
Parameter view : tm -> shape tm.
Parameter size : tm -> nat.
Parameter a_TyUnit : tm.
Parameter a_TmUnit : tm.
Parameter a_Pi : grade -> tm -> (tm -> tm) -> tm.
Parameter a_Abs : grade -> tm -> (tm -> tm) -> tm.
Parameter a_App : tm -> grade -> tm -> tm.
Parameter a_Type : sort -> tm.
Parameter a_Var_b : nat -> tm.
Parameter a_Var_f : atom -> tm.
Parameter a_CEq : grade -> tm -> tm -> grade -> tm -> tm.
Parameter a_Refl : tm.
Parameter a_Transp : tm -> tm -> tm.
Parameter a_T : grade -> tm -> tm.
Parameter a_Box : grade -> tm -> tm.
Parameter a_Unbox : grade -> tm -> tm.
Parameter a_SSigma : grade -> tm -> (tm -> tm) -> tm.
Parameter a_SPair : tm -> grade -> tm -> tm.
Parameter a_Proj1 : grade -> tm -> tm.
Parameter a_Proj2 : grade -> tm -> tm.
Parameter a_Bool : tm.
Parameter a_True : tm.
Parameter a_False : tm.
Parameter a_If : tm -> tm -> tm -> tm.
Definition pack (v:shape tm) := match v with
| v_TyUnit  => a_TyUnit 
| v_TmUnit  => a_TmUnit 
| v_Pi psi A B => a_Pi psi A B
| v_Abs psi A a => a_Abs psi A a
| v_App a psi b => a_App a psi b
| v_Type s => a_Type s
| v_Var_b i => a_Var_b i
| v_Var_f x => a_Var_f x
| v_CEq psi a b psi0 A => a_CEq psi a b psi0 A
| v_Refl  => a_Refl 
| v_Transp a b => a_Transp a b
| v_T psi A => a_T psi A
| v_Box psi a => a_Box psi a
| v_Unbox psi a => a_Unbox psi a
| v_SSigma psi A B => a_SSigma psi A B
| v_SPair a psi b => a_SPair a psi b
| v_Proj1 psi a => a_Proj1 psi a
| v_Proj2 psi a => a_Proj2 psi a
| v_Bool  => a_Bool 
| v_True  => a_True 
| v_False  => a_False 
| v_If a b0 b1 => a_If a b0 b1
end.
Parameter pack_view : forall t, pack (view t) = t.
Parameter view_smaller : forall t, match view t with
| v_TyUnit  => True
| v_TmUnit  => True
| v_Pi psi A B => size A < size t /\ (forall x, size (B (a_Var_f x)) < size t)
| v_Abs psi A a => size A < size t /\ (forall x, size (a (a_Var_f x)) < size t)
| v_App a psi b => size a < size t /\ size b < size t
| v_Type s => True
| v_Var_b i => True
| v_Var_f x => True
| v_CEq psi a b psi0 A => size a < size t /\ size b < size t /\ size A < size t
| v_Refl  => True
| v_Transp a b => size a < size t /\ size b < size t
| v_T psi A => size A < size t
| v_Box psi a => size a < size t
| v_Unbox psi a => size a < size t
| v_SSigma psi A B => size A < size t /\ (forall x, size (B (a_Var_f x)) < size t)
| v_SPair a psi b => size a < size t /\ size b < size t
| v_Proj1 psi a => size a < size t
| v_Proj2 psi a => size a < size t
| v_Bool  => True
| v_True  => True
| v_False  => True
| v_If a b0 b1 => size a < size t /\ size b0 < size t /\ size b1 < size t
end.
Parameter body_id : Body (fun u=>u).
Parameter body_const : forall t, Body (fun _=>t).
Parameter view_TyUnit : view (a_TyUnit ) = v_TyUnit .
Parameter view_TmUnit : view (a_TmUnit ) = v_TmUnit .
Parameter view_Pi : forall (psi:grade) (A:tm) (B:tm -> tm), Body B -> exists g, view (a_Pi psi A B) = v_Pi psi A g /\ forall u,g u=B u.
Parameter valid_Pi : forall t (psi:grade) (A:tm) (B:tm -> tm), view t = v_Pi psi A B -> Body B.
Parameter view_Abs : forall (psi:grade) (A:tm) (a:tm -> tm), Body a -> exists g, view (a_Abs psi A a) = v_Abs psi A g /\ forall u,g u=a u.
Parameter valid_Abs : forall t (psi:grade) (A:tm) (a:tm -> tm), view t = v_Abs psi A a -> Body a.
Parameter view_App : forall (a:tm) (psi:grade) (b:tm), view (a_App a psi b) = v_App a psi b.
Parameter context_App : forall (a:tm -> tm) (psi:grade) (b:tm -> tm), Body a -> Body b -> Body (fun u=>a_App (a u) psi (b u)).
Parameter view_Type : forall (s:sort), view (a_Type s) = v_Type s.
Parameter view_Var_b : forall (i:nat), view (a_Var_b i) = v_Var_b i.
Parameter view_Var_f : forall (x:atom), view (a_Var_f x) = v_Var_f x.
Parameter view_CEq : forall (psi:grade) (a:tm) (b:tm) (psi0:grade) (A:tm), view (a_CEq psi a b psi0 A) = v_CEq psi a b psi0 A.
Parameter context_CEq : forall (psi:grade) (a:tm -> tm) (b:tm -> tm) (psi0:grade) (A:tm -> tm), Body a -> Body b -> Body A -> Body (fun u=>a_CEq psi (a u) (b u) psi0 (A u)).
Parameter view_Refl : view (a_Refl ) = v_Refl .
Parameter view_Transp : forall (a:tm) (b:tm), view (a_Transp a b) = v_Transp a b.
Parameter context_Transp : forall (a:tm -> tm) (b:tm -> tm), Body a -> Body b -> Body (fun u=>a_Transp (a u) (b u)).
Parameter view_T : forall (psi:grade) (A:tm), view (a_T psi A) = v_T psi A.
Parameter context_T : forall (psi:grade) (A:tm -> tm), Body A -> Body (fun u=>a_T psi (A u)).
Parameter view_Box : forall (psi:grade) (a:tm), view (a_Box psi a) = v_Box psi a.
Parameter context_Box : forall (psi:grade) (a:tm -> tm), Body a -> Body (fun u=>a_Box psi (a u)).
Parameter view_Unbox : forall (psi:grade) (a:tm), view (a_Unbox psi a) = v_Unbox psi a.
Parameter context_Unbox : forall (psi:grade) (a:tm -> tm), Body a -> Body (fun u=>a_Unbox psi (a u)).
Parameter view_SSigma : forall (psi:grade) (A:tm) (B:tm -> tm), Body B -> exists g, view (a_SSigma psi A B) = v_SSigma psi A g /\ forall u,g u=B u.
Parameter valid_SSigma : forall t (psi:grade) (A:tm) (B:tm -> tm), view t = v_SSigma psi A B -> Body B.
Parameter view_SPair : forall (a:tm) (psi:grade) (b:tm), view (a_SPair a psi b) = v_SPair a psi b.
Parameter context_SPair : forall (a:tm -> tm) (psi:grade) (b:tm -> tm), Body a -> Body b -> Body (fun u=>a_SPair (a u) psi (b u)).
Parameter view_Proj1 : forall (psi:grade) (a:tm), view (a_Proj1 psi a) = v_Proj1 psi a.
Parameter context_Proj1 : forall (psi:grade) (a:tm -> tm), Body a -> Body (fun u=>a_Proj1 psi (a u)).
Parameter view_Proj2 : forall (psi:grade) (a:tm), view (a_Proj2 psi a) = v_Proj2 psi a.
Parameter context_Proj2 : forall (psi:grade) (a:tm -> tm), Body a -> Body (fun u=>a_Proj2 psi (a u)).
Parameter view_Bool : view (a_Bool ) = v_Bool .
Parameter view_True : view (a_True ) = v_True .
Parameter view_False : view (a_False ) = v_False .
Parameter view_If : forall (a:tm) (b0:tm) (b1:tm), view (a_If a b0 b1) = v_If a b0 b1.
Parameter context_If : forall (a:tm -> tm) (b0:tm -> tm) (b1:tm -> tm), Body a -> Body b0 -> Body b1 -> Body (fun u=>a_If (a u) (b0 u) (b1 u)).
Parameter replace : atom -> tm -> tm -> tm.
Parameter scoped : nat -> tm -> Prop.
Parameter free_names : tm -> atoms.
Parameter scoped_view : forall k t, scoped k t <-> match view t with
| v_TyUnit => True
| v_TmUnit => True
| v_Pi psi A B => scoped k A /\ (forall z, scoped k (B (a_Var_f z)))
| v_Abs psi A a => scoped k A /\ (forall z, scoped k (a (a_Var_f z)))
| v_App a psi b => scoped k a /\ scoped k b
| v_Type s => True
| v_Var_b i => i < k
| v_Var_f x => True
| v_CEq psi a b psi0 A => scoped k a /\ scoped k b /\ scoped k A
| v_Refl => True
| v_Transp a b => scoped k a /\ scoped k b
| v_T psi A => scoped k A
| v_Box psi a => scoped k a
| v_Unbox psi a => scoped k a
| v_SSigma psi A B => scoped k A /\ (forall z, scoped k (B (a_Var_f z)))
| v_SPair a psi b => scoped k a /\ scoped k b
| v_Proj1 psi a => scoped k a
| v_Proj2 psi a => scoped k a
| v_Bool => True
| v_True => True
| v_False => True
| v_If a b0 b1 => scoped k a /\ scoped k b0 /\ scoped k b1
end.
Parameter free_names_variable : forall x, free_names (a_Var_f x) = singleton x.
Parameter free_names_unit : free_names a_TmUnit = empty.
Parameter free_names_true : free_names a_True = empty.
Parameter replace_variable : forall x y u,
  replace x u (a_Var_f y) = if Atom.eq_dec y x then u else a_Var_f y.
Parameter replace_bool : forall x u, replace x u a_Bool = a_Bool.
Parameter replace_true : forall x u, replace x u a_True = a_True.
Parameter replace_Pi : forall x y q A e u,
  x <> y -> scoped 0 e -> scoped 0 u -> ~ AtomSetImpl.In y (free_names u) ->
  replace x u (a_Pi q A (fun v => replace y v e)) =
    a_Pi q (replace x u A) (fun v => replace y v (replace x u e)).
Parameter replace_Abs : forall x y q A e u,
  x <> y -> scoped 0 e -> scoped 0 u -> ~ AtomSetImpl.In y (free_names u) ->
  replace x u (a_Abs q A (fun v => replace y v e)) =
    a_Abs q (replace x u A) (fun v => replace y v (replace x u e)).
Parameter replace_SSigma : forall x y q A e u,
  x <> y -> scoped 0 e -> scoped 0 u -> ~ AtomSetImpl.In y (free_names u) ->
  replace x u (a_SSigma q A (fun v => replace y v e)) =
    a_SSigma q (replace x u A) (fun v => replace y v (replace x u e)).
Parameter body_template : forall f, Body f <-> exists x t, forall u,f u=replace x u t.
Parameter fresh_eta : forall f g, Body f -> Body g -> exists L:atoms,
 forall x, ~ AtomSetImpl.In x L -> f (a_Var_f x)=g (a_Var_f x) -> forall u,f u=g u.
Parameter body_head : forall f, Body f -> (forall u,f u=u) \/ (forall u v,head (view (f u))=head (view (f v))).
Parameter instantiate_fresh : forall f, Body f -> exists L:atoms, forall x, ~ AtomSetImpl.In x L ->
  forall u, f u = replace x u (f (a_Var_f x)).
Parameter subst_a_If : forall x u a b c, replace x u (a_If a b c) = a_If (replace x u a) (replace x u b) (replace x u c).
Parameter subst_a_False : forall x u, replace x u (a_False) = a_False.
Parameter subst_a_TyUnit : forall x u, replace x u (a_TyUnit) = a_TyUnit.
Parameter subst_a_TmUnit : forall x u, replace x u (a_TmUnit) = a_TmUnit.
Parameter subst_a_Type : forall x u s, replace x u (a_Type s) = a_Type s.
Parameter subst_a_App : forall x u a q b, replace x u (a_App a q b) = a_App (replace x u a) q (replace x u b).
Parameter subst_a_CEq : forall x u q a b r c, replace x u (a_CEq q a b r c) = a_CEq q (replace x u a) (replace x u b) r (replace x u c).
Parameter subst_a_Refl : forall x u, replace x u (a_Refl) = a_Refl.
Parameter subst_a_Transp : forall x u a b, replace x u (a_Transp a b) = a_Transp (replace x u a) (replace x u b).
Parameter subst_a_T : forall x u q a, replace x u (a_T q a) = a_T q (replace x u a).
Parameter subst_a_Box : forall x u q a, replace x u (a_Box q a) = a_Box q (replace x u a).
Parameter subst_a_Unbox : forall x u q a, replace x u (a_Unbox q a) = a_Unbox q (replace x u a).
Parameter subst_a_SPair : forall x u a q b, replace x u (a_SPair a q b) = a_SPair (replace x u a) q (replace x u b).
Parameter subst_a_Proj1 : forall x u q a, replace x u (a_Proj1 q a) = a_Proj1 q (replace x u a).
Parameter subst_a_Proj2 : forall x u q a, replace x u (a_Proj2 q a) = a_Proj2 q (replace x u a).
Parameter Abs_ext : forall q a f g, (forall u, f u = g u) -> a_Abs q a f = a_Abs q a g.
Parameter Pi_ext : forall q a f g, (forall u, f u = g u) -> a_Pi q a f = a_Pi q a g.
Parameter SSigma_ext : forall q a f g, (forall u, f u = g u) -> a_SSigma q a f = a_SSigma q a g.
End HOAS.
Module Export Syntax : HOAS.
Inductive raw : Type :=
| r_TyUnit  : raw
| r_TmUnit  : raw
| r_Pi (psi:grade) (A:raw) (B:raw) : raw
| r_Abs (psi:grade) (A:raw) (a:raw) : raw
| r_App (a:raw) (psi:grade) (b:raw) : raw
| r_Type (s:sort) : raw
| r_Var_b (i:nat) : raw
| r_Var_f (x:atom) : raw
| r_CEq (psi:grade) (a:raw) (b:raw) (psi0:grade) (A:raw) : raw
| r_Refl  : raw
| r_Transp (a:raw) (b:raw) : raw
| r_T (psi:grade) (A:raw) : raw
| r_Box (psi:grade) (a:raw) : raw
| r_Unbox (psi:grade) (a:raw) : raw
| r_SSigma (psi:grade) (A:raw) (B:raw) : raw
| r_SPair (a:raw) (psi:grade) (b:raw) : raw
| r_Proj1 (psi:grade) (a:raw) : raw
| r_Proj2 (psi:grade) (a:raw) : raw
| r_Bool  : raw
| r_True  : raw
| r_False  : raw
| r_If (a:raw) (b0:raw) (b1:raw) : raw.
Fixpoint opening (k:nat) (u:raw) (e:raw) : raw := match e with
| r_TyUnit => r_TyUnit 
| r_TmUnit => r_TmUnit 
| r_Pi psi A B => r_Pi psi (opening k u A) (opening (S k) u B)
| r_Abs psi A a => r_Abs psi (opening k u A) (opening (S k) u a)
| r_App a psi b => r_App (opening k u a) psi (opening k u b)
| r_Type s => r_Type s
| r_Var_b i => if Nat.ltb i k then r_Var_b i else if Nat.eqb i k then u else r_Var_b (Nat.pred i)
| r_Var_f x => r_Var_f x
| r_CEq psi a b psi0 A => r_CEq psi (opening k u a) (opening k u b) psi0 (opening k u A)
| r_Refl => r_Refl 
| r_Transp a b => r_Transp (opening k u a) (opening k u b)
| r_T psi A => r_T psi (opening k u A)
| r_Box psi a => r_Box psi (opening k u a)
| r_Unbox psi a => r_Unbox psi (opening k u a)
| r_SSigma psi A B => r_SSigma psi (opening k u A) (opening (S k) u B)
| r_SPair a psi b => r_SPair (opening k u a) psi (opening k u b)
| r_Proj1 psi a => r_Proj1 psi (opening k u a)
| r_Proj2 psi a => r_Proj2 psi (opening k u a)
| r_Bool => r_Bool 
| r_True => r_True 
| r_False => r_False 
| r_If a b0 b1 => r_If (opening k u a) (opening k u b0) (opening k u b1)
end.
Fixpoint closing (k:nat) (y:atom) (e:raw) : raw := match e with
| r_TyUnit => r_TyUnit 
| r_TmUnit => r_TmUnit 
| r_Pi psi A B => r_Pi psi (closing k y A) (closing (S k) y B)
| r_Abs psi A a => r_Abs psi (closing k y A) (closing (S k) y a)
| r_App a psi b => r_App (closing k y a) psi (closing k y b)
| r_Type s => r_Type s
| r_Var_b i => r_Var_b (if Nat.ltb i k then i else S i)
| r_Var_f x => if Atom.eq_dec x y then r_Var_b k else r_Var_f x
| r_CEq psi a b psi0 A => r_CEq psi (closing k y a) (closing k y b) psi0 (closing k y A)
| r_Refl => r_Refl 
| r_Transp a b => r_Transp (closing k y a) (closing k y b)
| r_T psi A => r_T psi (closing k y A)
| r_Box psi a => r_Box psi (closing k y a)
| r_Unbox psi a => r_Unbox psi (closing k y a)
| r_SSigma psi A B => r_SSigma psi (closing k y A) (closing (S k) y B)
| r_SPair a psi b => r_SPair (closing k y a) psi (closing k y b)
| r_Proj1 psi a => r_Proj1 psi (closing k y a)
| r_Proj2 psi a => r_Proj2 psi (closing k y a)
| r_Bool => r_Bool 
| r_True => r_True 
| r_False => r_False 
| r_If a b0 b1 => r_If (closing k y a) (closing k y b0) (closing k y b1)
end.
Fixpoint weaken (k:nat) (e:raw) : raw := match e with
| r_TyUnit => r_TyUnit 
| r_TmUnit => r_TmUnit 
| r_Pi psi A B => r_Pi psi (weaken k A) (weaken (S k) B)
| r_Abs psi A a => r_Abs psi (weaken k A) (weaken (S k) a)
| r_App a psi b => r_App (weaken k a) psi (weaken k b)
| r_Type s => r_Type s
| r_Var_b i => r_Var_b (if Nat.ltb i k then i else S i)
| r_Var_f x => r_Var_f x
| r_CEq psi a b psi0 A => r_CEq psi (weaken k a) (weaken k b) psi0 (weaken k A)
| r_Refl => r_Refl 
| r_Transp a b => r_Transp (weaken k a) (weaken k b)
| r_T psi A => r_T psi (weaken k A)
| r_Box psi a => r_Box psi (weaken k a)
| r_Unbox psi a => r_Unbox psi (weaken k a)
| r_SSigma psi A B => r_SSigma psi (weaken k A) (weaken (S k) B)
| r_SPair a psi b => r_SPair (weaken k a) psi (weaken k b)
| r_Proj1 psi a => r_Proj1 psi (weaken k a)
| r_Proj2 psi a => r_Proj2 psi (weaken k a)
| r_Bool => r_Bool 
| r_True => r_True 
| r_False => r_False 
| r_If a b0 b1 => r_If (weaken k a) (weaken k b0) (weaken k b1)
end.
Fixpoint fv  (e:raw) : atoms := match e with
| r_TyUnit => empty
| r_TmUnit => empty
| r_Pi psi A B => (union (union empty (fv A)) (fv B))
| r_Abs psi A a => (union (union empty (fv A)) (fv a))
| r_App a psi b => (union (union empty (fv a)) (fv b))
| r_Type s => empty
| r_Var_b i => empty
| r_Var_f x => singleton x
| r_CEq psi a b psi0 A => (union (union (union empty (fv a)) (fv b)) (fv A))
| r_Refl => empty
| r_Transp a b => (union (union empty (fv a)) (fv b))
| r_T psi A => (union empty (fv A))
| r_Box psi a => (union empty (fv a))
| r_Unbox psi a => (union empty (fv a))
| r_SSigma psi A B => (union (union empty (fv A)) (fv B))
| r_SPair a psi b => (union (union empty (fv a)) (fv b))
| r_Proj1 psi a => (union empty (fv a))
| r_Proj2 psi a => (union empty (fv a))
| r_Bool => empty
| r_True => empty
| r_False => empty
| r_If a b0 b1 => (union (union (union empty (fv a)) (fv b0)) (fv b1))
end.
Fixpoint depth  (e:raw) : nat := match e with
| r_TyUnit => S (0)
| r_TmUnit => S (0)
| r_Pi psi A B => S ((depth A) + (depth B))
| r_Abs psi A a => S ((depth A) + (depth a))
| r_App a psi b => S ((depth a) + (depth b))
| r_Type s => S (0)
| r_Var_b i => S (0)
| r_Var_f x => S (0)
| r_CEq psi a b psi0 A => S ((depth a) + (depth b) + (depth A))
| r_Refl => S (0)
| r_Transp a b => S ((depth a) + (depth b))
| r_T psi A => S ((depth A))
| r_Box psi a => S ((depth a))
| r_Unbox psi a => S ((depth a))
| r_SSigma psi A B => S ((depth A) + (depth B))
| r_SPair a psi b => S ((depth a) + (depth b))
| r_Proj1 psi a => S ((depth a))
| r_Proj2 psi a => S ((depth a))
| r_Bool => S (0)
| r_True => S (0)
| r_False => S (0)
| r_If a b0 b1 => S ((depth a) + (depth b0) + (depth b1))
end.

Definition tm := raw.
Definition size := depth.
Definition inst b := fun u=>opening 0 u b.
Definition Body (f:tm->tm) := exists b, forall u, f u=inst b u.
Definition quote_body (f:tm->tm) :=
  let x := proj1_sig (atom_fresh (fv (f r_TyUnit))) in closing 0 x (f (r_Var_f x)).
Definition a_TyUnit := r_TyUnit.
Definition a_TmUnit := r_TmUnit.
Definition a_Pi (psi:grade) (A:tm) (B:tm -> tm) := r_Pi psi A (quote_body B).
Definition a_Abs (psi:grade) (A:tm) (a:tm -> tm) := r_Abs psi A (quote_body a).
Definition a_App := r_App.
Definition a_Type := r_Type.
Definition a_Var_b := r_Var_b.
Definition a_Var_f := r_Var_f.
Definition a_CEq := r_CEq.
Definition a_Refl := r_Refl.
Definition a_Transp := r_Transp.
Definition a_T := r_T.
Definition a_Box := r_Box.
Definition a_Unbox := r_Unbox.
Definition a_SSigma (psi:grade) (A:tm) (B:tm -> tm) := r_SSigma psi A (quote_body B).
Definition a_SPair := r_SPair.
Definition a_Proj1 := r_Proj1.
Definition a_Proj2 := r_Proj2.
Definition a_Bool := r_Bool.
Definition a_True := r_True.
Definition a_False := r_False.
Definition a_If := r_If.
Definition view (t:tm) : shape tm := match t with
| r_TyUnit => v_TyUnit 
| r_TmUnit => v_TmUnit 
| r_Pi psi A B => v_Pi psi A (inst B)
| r_Abs psi A a => v_Abs psi A (inst a)
| r_App a psi b => v_App a psi b
| r_Type s => v_Type s
| r_Var_b i => v_Var_b i
| r_Var_f x => v_Var_f x
| r_CEq psi a b psi0 A => v_CEq psi a b psi0 A
| r_Refl => v_Refl 
| r_Transp a b => v_Transp a b
| r_T psi A => v_T psi A
| r_Box psi a => v_Box psi a
| r_Unbox psi a => v_Unbox psi a
| r_SSigma psi A B => v_SSigma psi A (inst B)
| r_SPair a psi b => v_SPair a psi b
| r_Proj1 psi a => v_Proj1 psi a
| r_Proj2 psi a => v_Proj2 psi a
| r_Bool => v_Bool 
| r_True => v_True 
| r_False => v_False 
| r_If a b0 b1 => v_If a b0 b1
end.
Definition pack (v:shape tm) := match v with
| v_TyUnit  => a_TyUnit 
| v_TmUnit  => a_TmUnit 
| v_Pi psi A B => a_Pi psi A B
| v_Abs psi A a => a_Abs psi A a
| v_App a psi b => a_App a psi b
| v_Type s => a_Type s
| v_Var_b i => a_Var_b i
| v_Var_f x => a_Var_f x
| v_CEq psi a b psi0 A => a_CEq psi a b psi0 A
| v_Refl  => a_Refl 
| v_Transp a b => a_Transp a b
| v_T psi A => a_T psi A
| v_Box psi a => a_Box psi a
| v_Unbox psi a => a_Unbox psi a
| v_SSigma psi A B => a_SSigma psi A B
| v_SPair a psi b => a_SPair a psi b
| v_Proj1 psi a => a_Proj1 psi a
| v_Proj2 psi a => a_Proj2 psi a
| v_Bool  => a_Bool 
| v_True  => a_True 
| v_False  => a_False 
| v_If a b0 b1 => a_If a b0 b1
end.

Lemma fv_unit t : forall k, fv (opening k r_TyUnit t) = fv t.
Proof.
 induction t; intros; simpl; try reflexivity; try (repeat match goal with H : forall _, _ |- _ => progress rewrite H end; reflexivity).
 destruct (Nat.ltb i k), (Nat.eqb i k); reflexivity.
Qed.
Lemma cancel t : forall k x, ~ AtomSetImpl.In x (fv t) ->
 closing k x (opening k (r_Var_f x) t)=t.
Proof.
 induction t; intros k y H; simpl in *; try reflexivity;
 try solve [f_equal; match goal with IH : forall _ _, _ -> _ = _ |- _ => apply IH; fsetdec end].
 - destruct (Nat.ltb i k) eqn:L; simpl; [rewrite L; reflexivity|].
   destruct (Nat.eqb i k) eqn:E; simpl.
   + destruct (Atom.eq_dec y y); [apply Nat.eqb_eq in E; subst; reflexivity|contradiction].
   + apply Nat.ltb_ge in L; apply Nat.eqb_neq in E.
     replace (Nat.pred i <? k) with false by (symmetry; apply Nat.ltb_ge; lia).
     f_equal; lia.
 - destruct (Atom.eq_dec x y); subst; [exfalso; fsetdec|reflexivity].
Qed.
Lemma quote_inst b : quote_body (inst b) = b.
Proof. unfold quote_body, inst. apply cancel.
 rewrite <- (fv_unit b 0). exact (proj2_sig (atom_fresh _)). Qed.
Lemma quote_ext f g : (forall u,f u=g u) -> quote_body f=quote_body g.
Proof. intro H; unfold quote_body; rewrite !H; reflexivity. Qed.
Lemma open_weaken t : forall k u, opening k u (weaken k t)=t.
Proof. induction t; intros; simpl; try reflexivity;
 try (repeat match goal with H : forall _, _ |- _ => progress rewrite H end; reflexivity).
 destruct (i <? k) eqn:E; simpl.
 - rewrite E; reflexivity.
 - apply Nat.ltb_ge in E. assert (S i <? k = false) as L by (apply Nat.ltb_ge; lia).
   assert ((S i =? k)%nat = false) as N by (apply Nat.eqb_neq; lia).
   change ((if S i <? k then r_Var_b (S i) else if (S i =? k)%nat then u else r_Var_b i) = r_Var_b i).
   now rewrite L; rewrite N.
Qed.
Lemma depth_open t : forall k x, depth (opening k (r_Var_f x) t)=depth t.
Proof. induction t; intros; simpl; try reflexivity;
 try (repeat match goal with H : forall _, _ |- _ => progress rewrite H end; reflexivity).
 destruct (i <? k), ((i =? k)%nat); reflexivity. Qed.
Lemma pack_view t : pack (view t)=t.
Proof. destruct t; simpl; unfold a_Pi,a_Abs,a_SSigma; try rewrite quote_inst; reflexivity. Qed.
Lemma view_smaller t : match view t with
| v_TyUnit  => True
| v_TmUnit  => True
| v_Pi psi A B => size A < size t /\ (forall x, size (B (a_Var_f x)) < size t)
| v_Abs psi A a => size A < size t /\ (forall x, size (a (a_Var_f x)) < size t)
| v_App a psi b => size a < size t /\ size b < size t
| v_Type s => True
| v_Var_b i => True
| v_Var_f x => True
| v_CEq psi a b psi0 A => size a < size t /\ size b < size t /\ size A < size t
| v_Refl  => True
| v_Transp a b => size a < size t /\ size b < size t
| v_T psi A => size A < size t
| v_Box psi a => size a < size t
| v_Unbox psi a => size a < size t
| v_SSigma psi A B => size A < size t /\ (forall x, size (B (a_Var_f x)) < size t)
| v_SPair a psi b => size a < size t /\ size b < size t
| v_Proj1 psi a => size a < size t
| v_Proj2 psi a => size a < size t
| v_Bool  => True
| v_True  => True
| v_False  => True
| v_If a b0 b1 => size a < size t /\ size b0 < size t /\ size b1 < size t
end.
Proof. destruct t; simpl; unfold size, inst, a_Var_f; repeat split; intros; try rewrite depth_open; lia. Qed.
Lemma body_id : Body (fun u=>u).
Proof. exists (r_Var_b 0); reflexivity. Qed.
Lemma body_const t : Body (fun _=>t).
Proof. exists (weaken 0 t); intro; symmetry; apply open_weaken. Qed.
Lemma view_TyUnit : view (a_TyUnit ) = v_TyUnit .
Proof. intros; reflexivity. Qed.
Lemma view_TmUnit : view (a_TmUnit ) = v_TmUnit .
Proof. intros; reflexivity. Qed.
Lemma view_Pi : forall (psi:grade) (A:tm) (B:tm -> tm), Body B -> exists g, view (a_Pi psi A B) = v_Pi psi A g /\ forall u,g u=B u.
Proof. intros psi A B [w Hw]. exists (inst w). split; [|intro; symmetry; apply Hw]. unfold a_Pi; rewrite (quote_ext B (inst w) Hw); rewrite quote_inst; reflexivity. Qed.
Lemma valid_Pi : forall t (psi:grade) (A:tm) (B:tm -> tm), view t = v_Pi psi A B -> Body B.
Proof. intros t; destruct t; intros; simpl in *; try discriminate; match goal with H : _ = _ |- _ => inversion H; subst end; eexists; reflexivity. Qed.
Lemma view_Abs : forall (psi:grade) (A:tm) (a:tm -> tm), Body a -> exists g, view (a_Abs psi A a) = v_Abs psi A g /\ forall u,g u=a u.
Proof. intros psi A a [w Hw]. exists (inst w). split; [|intro; symmetry; apply Hw]. unfold a_Abs; rewrite (quote_ext a (inst w) Hw); rewrite quote_inst; reflexivity. Qed.
Lemma valid_Abs : forall t (psi:grade) (A:tm) (a:tm -> tm), view t = v_Abs psi A a -> Body a.
Proof. intros t; destruct t; intros; simpl in *; try discriminate; match goal with H : _ = _ |- _ => inversion H; subst end; eexists; reflexivity. Qed.
Lemma view_App : forall (a:tm) (psi:grade) (b:tm), view (a_App a psi b) = v_App a psi b.
Proof. intros; reflexivity. Qed.
Lemma context_App : forall (a:tm -> tm) (psi:grade) (b:tm -> tm), Body a -> Body b -> Body (fun u=>a_App (a u) psi (b u)).
Proof. intros a psi b [wa Ha] [wb Hb]. exists (r_App wa psi wb); intro u; rewrite Ha; rewrite Hb; reflexivity. Qed.
Lemma view_Type : forall (s:sort), view (a_Type s) = v_Type s.
Proof. intros; reflexivity. Qed.
Lemma view_Var_b : forall (i:nat), view (a_Var_b i) = v_Var_b i.
Proof. intros; reflexivity. Qed.
Lemma view_Var_f : forall (x:atom), view (a_Var_f x) = v_Var_f x.
Proof. intros; reflexivity. Qed.
Lemma view_CEq : forall (psi:grade) (a:tm) (b:tm) (psi0:grade) (A:tm), view (a_CEq psi a b psi0 A) = v_CEq psi a b psi0 A.
Proof. intros; reflexivity. Qed.
Lemma context_CEq : forall (psi:grade) (a:tm -> tm) (b:tm -> tm) (psi0:grade) (A:tm -> tm), Body a -> Body b -> Body A -> Body (fun u=>a_CEq psi (a u) (b u) psi0 (A u)).
Proof. intros psi a b psi0 A [wa Ha] [wb Hb] [wA HA]. exists (r_CEq psi wa wb psi0 wA); intro u; rewrite Ha; rewrite Hb; rewrite HA; reflexivity. Qed.
Lemma view_Refl : view (a_Refl ) = v_Refl .
Proof. intros; reflexivity. Qed.
Lemma view_Transp : forall (a:tm) (b:tm), view (a_Transp a b) = v_Transp a b.
Proof. intros; reflexivity. Qed.
Lemma context_Transp : forall (a:tm -> tm) (b:tm -> tm), Body a -> Body b -> Body (fun u=>a_Transp (a u) (b u)).
Proof. intros a b [wa Ha] [wb Hb]. exists (r_Transp wa wb); intro u; rewrite Ha; rewrite Hb; reflexivity. Qed.
Lemma view_T : forall (psi:grade) (A:tm), view (a_T psi A) = v_T psi A.
Proof. intros; reflexivity. Qed.
Lemma context_T : forall (psi:grade) (A:tm -> tm), Body A -> Body (fun u=>a_T psi (A u)).
Proof. intros psi A [wA HA]. exists (r_T psi wA); intro u; rewrite HA; reflexivity. Qed.
Lemma view_Box : forall (psi:grade) (a:tm), view (a_Box psi a) = v_Box psi a.
Proof. intros; reflexivity. Qed.
Lemma context_Box : forall (psi:grade) (a:tm -> tm), Body a -> Body (fun u=>a_Box psi (a u)).
Proof. intros psi a [wa Ha]. exists (r_Box psi wa); intro u; rewrite Ha; reflexivity. Qed.
Lemma view_Unbox : forall (psi:grade) (a:tm), view (a_Unbox psi a) = v_Unbox psi a.
Proof. intros; reflexivity. Qed.
Lemma context_Unbox : forall (psi:grade) (a:tm -> tm), Body a -> Body (fun u=>a_Unbox psi (a u)).
Proof. intros psi a [wa Ha]. exists (r_Unbox psi wa); intro u; rewrite Ha; reflexivity. Qed.
Lemma view_SSigma : forall (psi:grade) (A:tm) (B:tm -> tm), Body B -> exists g, view (a_SSigma psi A B) = v_SSigma psi A g /\ forall u,g u=B u.
Proof. intros psi A B [w Hw]. exists (inst w). split; [|intro; symmetry; apply Hw]. unfold a_SSigma; rewrite (quote_ext B (inst w) Hw); rewrite quote_inst; reflexivity. Qed.
Lemma valid_SSigma : forall t (psi:grade) (A:tm) (B:tm -> tm), view t = v_SSigma psi A B -> Body B.
Proof. intros t; destruct t; intros; simpl in *; try discriminate; match goal with H : _ = _ |- _ => inversion H; subst end; eexists; reflexivity. Qed.
Lemma view_SPair : forall (a:tm) (psi:grade) (b:tm), view (a_SPair a psi b) = v_SPair a psi b.
Proof. intros; reflexivity. Qed.
Lemma context_SPair : forall (a:tm -> tm) (psi:grade) (b:tm -> tm), Body a -> Body b -> Body (fun u=>a_SPair (a u) psi (b u)).
Proof. intros a psi b [wa Ha] [wb Hb]. exists (r_SPair wa psi wb); intro u; rewrite Ha; rewrite Hb; reflexivity. Qed.
Lemma view_Proj1 : forall (psi:grade) (a:tm), view (a_Proj1 psi a) = v_Proj1 psi a.
Proof. intros; reflexivity. Qed.
Lemma context_Proj1 : forall (psi:grade) (a:tm -> tm), Body a -> Body (fun u=>a_Proj1 psi (a u)).
Proof. intros psi a [wa Ha]. exists (r_Proj1 psi wa); intro u; rewrite Ha; reflexivity. Qed.
Lemma view_Proj2 : forall (psi:grade) (a:tm), view (a_Proj2 psi a) = v_Proj2 psi a.
Proof. intros; reflexivity. Qed.
Lemma context_Proj2 : forall (psi:grade) (a:tm -> tm), Body a -> Body (fun u=>a_Proj2 psi (a u)).
Proof. intros psi a [wa Ha]. exists (r_Proj2 psi wa); intro u; rewrite Ha; reflexivity. Qed.
Lemma view_Bool : view (a_Bool ) = v_Bool .
Proof. intros; reflexivity. Qed.
Lemma view_True : view (a_True ) = v_True .
Proof. intros; reflexivity. Qed.
Lemma view_False : view (a_False ) = v_False .
Proof. intros; reflexivity. Qed.
Lemma view_If : forall (a:tm) (b0:tm) (b1:tm), view (a_If a b0 b1) = v_If a b0 b1.
Proof. intros; reflexivity. Qed.
Lemma context_If : forall (a:tm -> tm) (b0:tm -> tm) (b1:tm -> tm), Body a -> Body b0 -> Body b1 -> Body (fun u=>a_If (a u) (b0 u) (b1 u)).
Proof. intros a b0 b1 [wa Ha] [wb0 Hb0] [wb1 Hb1]. exists (r_If wa wb0 wb1); intro u; rewrite Ha; rewrite Hb0; rewrite Hb1; reflexivity. Qed.

(* Public elimination principle for a syntactic function: its only use of
   its argument is substitution at occurrences of a fresh placeholder. *)
Definition replace x u t := opening 0 u (closing 0 x t).
Lemma body_template : forall f, Body f <-> exists x t, forall u,f u=replace x u t.
Proof.
 intro f; split.
 - intros [b H]. destruct (atom_fresh (fv b)) as [x Fresh].
   exists x, (opening 0 (r_Var_f x) b); intro u.
   unfold replace. rewrite (cancel b 0 x Fresh). apply H.
 - intros [x [t H]]; exists (closing 0 x t); exact H.
Qed.
Lemma fresh_eta : forall f g, Body f -> Body g -> exists L:atoms,
 forall x, ~ AtomSetImpl.In x L -> f (a_Var_f x)=g (a_Var_f x) -> forall u,f u=g u.
Proof.
 intros f g [b B] [c C]; exists (union (fv b) (fv c)); intros x H E u.
 rewrite (B (a_Var_f x)) in E; rewrite (C (a_Var_f x)) in E.
 apply (f_equal (closing 0 x)) in E. unfold inst, a_Var_f in E.
 assert (Hb : ~ AtomSetImpl.In x (fv b)) by fsetdec.
 assert (Hc : ~ AtomSetImpl.In x (fv c)) by fsetdec.
 rewrite (cancel b 0 x Hb) in E; rewrite (cancel c 0 x Hc) in E.
 rewrite (B u); rewrite (C u); now subst c.
Qed.
Lemma body_head : forall f, Body f -> (forall u,f u=u) \/ (forall u v,head (view (f u))=head (view (f v))).
Proof.
 intros f [w Hw]; destruct w; try solve [right; intros u v; rewrite (Hw u); rewrite (Hw v); reflexivity].
 destruct i; [left; exact Hw|right; intros u v; rewrite (Hw u); rewrite (Hw v); reflexivity].
Qed.

Fixpoint scoped (k:nat) (t:raw) : Prop := match t with
| r_TyUnit => True
| r_TmUnit => True
| r_Pi psi A B => scoped k A /\ scoped (S k) B
| r_Abs psi A a => scoped k A /\ scoped (S k) a
| r_App a psi b => scoped k a /\ scoped k b
| r_Type s => True
| r_Var_b i => i < k
| r_Var_f x => True
| r_CEq psi a b psi0 A => scoped k a /\ scoped k b /\ scoped k A
| r_Refl => True
| r_Transp a b => scoped k a /\ scoped k b
| r_T psi A => scoped k A
| r_Box psi a => scoped k a
| r_Unbox psi a => scoped k a
| r_SSigma psi A B => scoped k A /\ scoped (S k) B
| r_SPair a psi b => scoped k a /\ scoped k b
| r_Proj1 psi a => scoped k a
| r_Proj2 psi a => scoped k a
| r_Bool => True
| r_True => True
| r_False => True
| r_If a b0 b1 => scoped k a /\ scoped k b0 /\ scoped k b1
end.
Definition free_names := fv.
Lemma free_names_variable x : free_names (a_Var_f x) = singleton x.
Proof. reflexivity. Qed.
Lemma free_names_unit : free_names a_TmUnit = empty.
Proof. reflexivity. Qed.
Lemma free_names_true : free_names a_True = empty.
Proof. reflexivity. Qed.

Lemma replace_variable x y u :
  replace x u (a_Var_f y) = if Atom.eq_dec y x then u else a_Var_f y.
Proof.
  unfold replace, a_Var_f. simpl. destruct (Atom.eq_dec y x); reflexivity.
Qed.

Lemma replace_bool : forall x u, replace x u a_Bool = a_Bool.
Proof. reflexivity. Qed.
Lemma replace_true : forall x u, replace x u a_True = a_True.
Proof. reflexivity. Qed.

Local Lemma scoped_open_name e : forall d k x, d <= k ->
  scoped (S k) e <-> scoped k (opening d (a_Var_f x) e).
Proof.
  induction e; intros d k z H; simpl; try reflexivity.
  all: repeat match goal with
    | H : forall d k x, d <= k -> _ <-> _ |- context [scoped ?j (opening ?i (a_Var_f ?x) _)] =>
        progress rewrite <- (H i j x) by lia
    end; try reflexivity.
  destruct (i <? d) eqn:E.
  - apply Nat.ltb_lt in E. simpl. split; lia.
  - apply Nat.ltb_ge in E. destruct (i =? d) eqn:D; simpl.
    + apply Nat.eqb_eq in D. split; intros; auto; lia.
    + apply Nat.eqb_neq in D. split; lia.
Qed.
Local Lemma scoped_body_open k b :
  scoped (S k) b <-> forall x, scoped k (inst b (a_Var_f x)).
Proof.
  split.
  - intros H x. apply (scoped_open_name b 0 k x); [lia|exact H].
  - intro H. destruct (atom_fresh empty) as [x _].
    apply (scoped_open_name b 0 k x); [lia|apply H].
Qed.
Lemma scoped_view k t : scoped k t <-> match view t with
| v_TyUnit => True
| v_TmUnit => True
| v_Pi psi A B => scoped k A /\ (forall z, scoped k (B (a_Var_f z)))
| v_Abs psi A a => scoped k A /\ (forall z, scoped k (a (a_Var_f z)))
| v_App a psi b => scoped k a /\ scoped k b
| v_Type s => True
| v_Var_b i => i < k
| v_Var_f x => True
| v_CEq psi a b psi0 A => scoped k a /\ scoped k b /\ scoped k A
| v_Refl => True
| v_Transp a b => scoped k a /\ scoped k b
| v_T psi A => scoped k A
| v_Box psi a => scoped k a
| v_Unbox psi a => scoped k a
| v_SSigma psi A B => scoped k A /\ (forall z, scoped k (B (a_Var_f z)))
| v_SPair a psi b => scoped k a /\ scoped k b
| v_Proj1 psi a => scoped k a
| v_Proj2 psi a => scoped k a
| v_Bool => True
| v_True => True
| v_False => True
| v_If a b0 b1 => scoped k a /\ scoped k b0 /\ scoped k b1
end.
Proof. destruct t; simpl; try reflexivity; now rewrite scoped_body_open. Qed.

Local Lemma close_avoids_name e : forall k x,
  ~ AtomSetImpl.In x (fv e) -> closing k x e = weaken k e.
Proof.
  induction e; intros; simpl in *; try reflexivity;
    try solve [f_equal; match goal with IH : forall _ _, _ -> _ = _ |- _ => apply IH; fsetdec end].
  destruct (Atom.eq_dec x x0); [subst; exfalso; fsetdec|reflexivity].
Qed.

Local Lemma scoped_mono e : forall i j, i <= j -> scoped i e -> scoped j e.
Proof.
  induction e; intros; simpl in *; try lia; intuition eauto with arith.
Qed.
Local Lemma weaken_scoped e : forall k, scoped k e -> weaken k e = e.
Proof.
  induction e; intros; simpl in *; try reflexivity;
    try solve [f_equal; intuition eauto].
  assert ((i <? k) = true) as E by now apply Nat.ltb_lt.
  now rewrite E.
Qed.

Local Lemma close_below k i x : i < k ->
  closing k x (r_Var_b i) = r_Var_b i.
Proof.
  intro H. cbn [closing]. assert ((i <? k) = true) by now apply Nat.ltb_lt.
  now rewrite H0.
Qed.
Local Lemma open_below k i u : i < k ->
  opening k u (r_Var_b i) = r_Var_b i.
Proof.
  intro H. cbn [opening]. assert ((i <? k) = true) by now apply Nat.ltb_lt.
  now rewrite H0.
Qed.
Local Lemma open_here k u : opening k u (r_Var_b k) = u.
Proof. cbn [opening]. rewrite Nat.ltb_irrefl. now rewrite Nat.eqb_refl. Qed.
Local Lemma close_named k x : closing k x (r_Var_f x) = r_Var_b k.
Proof.
  change ((if Atom.eq_dec x x then r_Var_b k else r_Var_f x) = r_Var_b k).
  destruct (Atom.eq_dec x x) as [E|E]; [reflexivity|contradiction].
Qed.
Local Lemma close_other k x y : y <> x -> closing k x (r_Var_f y) = r_Var_f y.
Proof.
  intro D.
  change ((if Atom.eq_dec y x then r_Var_b k else r_Var_f y) = r_Var_f y).
  destruct (Atom.eq_dec y x) as [E|E]; [contradiction|reflexivity].
Qed.
Local Lemma open_named k u x : opening k u (r_Var_f x) = r_Var_f x.
Proof. reflexivity. Qed.

Local Lemma open_under_close e : forall k x y u,
  x <> y -> scoped k e -> scoped 0 u -> ~ AtomSetImpl.In y (fv u) ->
  opening (S k) u (closing (S k) x (closing k y e)) =
    closing k y (opening k u (closing k x e)).
Proof.
  induction e; intros k z y u D C U F; try reflexivity.
  all: try solve [simpl in *; f_equal; intuition eauto].
  - change (i < k) in C.
    assert (i < S k) as J by lia.
    rewrite (close_below k i y C).
    rewrite (close_below (S k) i z J).
    rewrite (close_below k i z C).
    rewrite (open_below (S k) i u J).
    rewrite (open_below k i u C).
    symmetry. exact (close_below k i y C).
  - destruct (Atom.eq_dec x y) as [->|Hxy].
    + assert (k < S k) as J by lia.
      assert (y <> z) as R by congruence.
      rewrite (close_named k y).
      rewrite (close_below (S k) k z J).
      rewrite (open_below (S k) k u J).
      rewrite (close_other k z y R).
      rewrite open_named.
      symmetry. apply close_named.
    + destruct (Atom.eq_dec x z) as [->|Hxz].
      * rewrite (close_other k y z D).
        repeat rewrite close_named.
        repeat rewrite open_here.
        rewrite (close_avoids_name u k y F).
        symmetry. apply weaken_scoped. eapply scoped_mono; [|exact U]. lia.
      * rewrite (close_other k y x Hxy).
        rewrite (close_other (S k) z x Hxz).
        rewrite (close_other k z x Hxz).
        repeat rewrite open_named.
        symmetry. exact (close_other k y x Hxy).
Qed.

Lemma replace_Pi x y q A e u :
  x <> y -> scoped 0 e -> scoped 0 u -> ~ AtomSetImpl.In y (free_names u) ->
  replace x u (a_Pi q A (fun v => replace y v e)) =
    a_Pi q (replace x u A) (fun v => replace y v (replace x u e)).
Proof.
  intros. unfold replace, a_Pi.
  change (quote_body (fun v => opening 0 v (closing 0 y e))) with (quote_body (inst (closing 0 y e))).
  rewrite !quote_inst.
  simpl. f_equal. now apply open_under_close.
Qed.

Lemma replace_Abs x y q A e u :
  x <> y -> scoped 0 e -> scoped 0 u -> ~ AtomSetImpl.In y (free_names u) ->
  replace x u (a_Abs q A (fun v => replace y v e)) =
    a_Abs q (replace x u A) (fun v => replace y v (replace x u e)).
Proof.
  intros. unfold replace, a_Abs.
  change (quote_body (fun v => opening 0 v (closing 0 y e))) with (quote_body (inst (closing 0 y e))).
  rewrite !quote_inst.
  simpl. f_equal. now apply open_under_close.
Qed.

Lemma replace_SSigma x y q A e u :
  x <> y -> scoped 0 e -> scoped 0 u -> ~ AtomSetImpl.In y (free_names u) ->
  replace x u (a_SSigma q A (fun v => replace y v e)) =
    a_SSigma q (replace x u A) (fun v => replace y v (replace x u e)).
Proof.
  intros. unfold replace, a_SSigma.
  change (quote_body (fun v => opening 0 v (closing 0 y e))) with (quote_body (inst (closing 0 y e))).
  rewrite !quote_inst.
  simpl. f_equal. now apply open_under_close.
Qed.
Lemma instantiate_fresh : forall f, Body f -> exists L:atoms, forall x, ~ AtomSetImpl.In x L ->
  forall u, f u = replace x u (f (a_Var_f x)).
Proof.
  intros f [w H]. exists (fv w). intros x Fresh u.
  rewrite (H u). rewrite (H (a_Var_f x)). unfold replace, inst, a_Var_f.
  now rewrite (cancel w 0 x Fresh).
Qed.
Lemma subst_a_If : forall x u a b c, replace x u (a_If a b c) = a_If (replace x u a) (replace x u b) (replace x u c).
Proof. reflexivity. Qed.
Lemma subst_a_False : forall x u, replace x u (a_False) = a_False.
Proof. reflexivity. Qed.
Lemma subst_a_TyUnit : forall x u, replace x u (a_TyUnit) = a_TyUnit.
Proof. reflexivity. Qed.
Lemma subst_a_TmUnit : forall x u, replace x u (a_TmUnit) = a_TmUnit.
Proof. reflexivity. Qed.
Lemma subst_a_Type : forall x u s, replace x u (a_Type s) = a_Type s.
Proof. reflexivity. Qed.
Lemma subst_a_App : forall x u a q b, replace x u (a_App a q b) = a_App (replace x u a) q (replace x u b).
Proof. reflexivity. Qed.
Lemma subst_a_CEq : forall x u q a b r c, replace x u (a_CEq q a b r c) = a_CEq q (replace x u a) (replace x u b) r (replace x u c).
Proof. reflexivity. Qed.
Lemma subst_a_Refl : forall x u, replace x u (a_Refl) = a_Refl.
Proof. reflexivity. Qed.
Lemma subst_a_Transp : forall x u a b, replace x u (a_Transp a b) = a_Transp (replace x u a) (replace x u b).
Proof. reflexivity. Qed.
Lemma subst_a_T : forall x u q a, replace x u (a_T q a) = a_T q (replace x u a).
Proof. reflexivity. Qed.
Lemma subst_a_Box : forall x u q a, replace x u (a_Box q a) = a_Box q (replace x u a).
Proof. reflexivity. Qed.
Lemma subst_a_Unbox : forall x u q a, replace x u (a_Unbox q a) = a_Unbox q (replace x u a).
Proof. reflexivity. Qed.
Lemma subst_a_SPair : forall x u a q b, replace x u (a_SPair a q b) = a_SPair (replace x u a) q (replace x u b).
Proof. reflexivity. Qed.
Lemma subst_a_Proj1 : forall x u q a, replace x u (a_Proj1 q a) = a_Proj1 q (replace x u a).
Proof. reflexivity. Qed.
Lemma subst_a_Proj2 : forall x u q a, replace x u (a_Proj2 q a) = a_Proj2 q (replace x u a).
Proof. reflexivity. Qed.
Lemma Abs_ext : forall q a f g, (forall u, f u = g u) -> a_Abs q a f = a_Abs q a g.
Proof. intros q a f g E. unfold a_Abs. now rewrite (quote_ext f g E). Qed.
Lemma Pi_ext : forall q a f g, (forall u, f u = g u) -> a_Pi q a f = a_Pi q a g.
Proof. intros q a f g E. unfold a_Pi. now rewrite (quote_ext f g E). Qed.
Lemma SSigma_ext : forall q a f g, (forall u, f u = g u) -> a_SSigma q a f = a_SSigma q a g.
Proof. intros q a f g E. unfold a_SSigma. now rewrite (quote_ext f g E). Qed.
End Syntax.
