Require Import Metalib.Metatheory.
Require Export Qual.grade_sig Qual.sort_sig.
From Stdlib Require Import Lia.
Local Open Scope nat_scope.
Inductive shape (D:Type) : Type :=
| v_TyUnit  : shape D
| v_TmUnit  : shape D
| v_Pi (psi:grade) (A:D) (B:D -> D) : shape D
| v_WSigma (psi:grade) (A:D) (B:D -> D) : shape D
| v_SSigma (psi:grade) (A:D) (B:D -> D) : shape D
| v_LetPair (psi:grade) (A:D) (B:D -> D) : shape D
| v_Abs (psi:grade) (A:D) (a:D -> D) : shape D
| v_App (a:D) (psi:grade) (b:D) : shape D
| v_Type (s:sort) : shape D
| v_Var_b (i:nat) : shape D
| v_Var_f (x:atom) : shape D
| v_Case (psi:grade) (a:D) (b:D) (A:D) : shape D
| v_Sum (a:D) (b:D) : shape D
| v_SPair (a:D) (psi:grade) (b:D) : shape D
| v_WPair (a:D) (psi:grade) (b:D) : shape D
| v_Proj1 (psi:grade) (a:D) : shape D
| v_Inj1 (a:D) : shape D
| v_Inj2 (a:D) : shape D
| v_Proj2 (psi:grade) (a:D) : shape D.
Arguments v_TyUnit {D}.
Arguments v_TmUnit {D}.
Arguments v_Pi {D}.
Arguments v_WSigma {D}.
Arguments v_SSigma {D}.
Arguments v_LetPair {D}.
Arguments v_Abs {D}.
Arguments v_App {D}.
Arguments v_Type {D}.
Arguments v_Var_b {D}.
Arguments v_Var_f {D}.
Arguments v_Case {D}.
Arguments v_Sum {D}.
Arguments v_SPair {D}.
Arguments v_WPair {D}.
Arguments v_Proj1 {D}.
Arguments v_Inj1 {D}.
Arguments v_Inj2 {D}.
Arguments v_Proj2 {D}.
Definition head {D} (v:shape D) : nat := match v with
| v_TyUnit  => 0
| v_TmUnit  => 1
| v_Pi _ _ _ => 2
| v_WSigma _ _ _ => 3
| v_SSigma _ _ _ => 4
| v_LetPair _ _ _ => 5
| v_Abs _ _ _ => 6
| v_App _ _ _ => 7
| v_Type _ => 8
| v_Var_b _ => 9
| v_Var_f _ => 10
| v_Case _ _ _ _ => 11
| v_Sum _ _ => 12
| v_SPair _ _ _ => 13
| v_WPair _ _ _ => 14
| v_Proj1 _ _ => 15
| v_Inj1 _ => 16
| v_Inj2 _ => 17
| v_Proj2 _ _ => 18
end.
Module Type HOAS.
Parameter tm : Set.
Parameter Body : (tm -> tm) -> Prop.
Parameter view : tm -> shape tm.
Parameter size : tm -> nat.
Parameter a_TyUnit : tm.
Parameter a_TmUnit : tm.
Parameter a_Pi : grade -> tm -> (tm -> tm) -> tm.
Parameter a_WSigma : grade -> tm -> (tm -> tm) -> tm.
Parameter a_SSigma : grade -> tm -> (tm -> tm) -> tm.
Parameter a_LetPair : grade -> tm -> (tm -> tm) -> tm.
Parameter a_Abs : grade -> tm -> (tm -> tm) -> tm.
Parameter a_App : tm -> grade -> tm -> tm.
Parameter a_Type : sort -> tm.
Parameter a_Var_b : nat -> tm.
Parameter a_Var_f : atom -> tm.
Parameter a_Case : grade -> tm -> tm -> tm -> tm.
Parameter a_Sum : tm -> tm -> tm.
Parameter a_SPair : tm -> grade -> tm -> tm.
Parameter a_WPair : tm -> grade -> tm -> tm.
Parameter a_Proj1 : grade -> tm -> tm.
Parameter a_Inj1 : tm -> tm.
Parameter a_Inj2 : tm -> tm.
Parameter a_Proj2 : grade -> tm -> tm.
Definition pack (v:shape tm) := match v with
| v_TyUnit  => a_TyUnit 
| v_TmUnit  => a_TmUnit 
| v_Pi psi A B => a_Pi psi A B
| v_WSigma psi A B => a_WSigma psi A B
| v_SSigma psi A B => a_SSigma psi A B
| v_LetPair psi A B => a_LetPair psi A B
| v_Abs psi A a => a_Abs psi A a
| v_App a psi b => a_App a psi b
| v_Type s => a_Type s
| v_Var_b i => a_Var_b i
| v_Var_f x => a_Var_f x
| v_Case psi a b A => a_Case psi a b A
| v_Sum a b => a_Sum a b
| v_SPair a psi b => a_SPair a psi b
| v_WPair a psi b => a_WPair a psi b
| v_Proj1 psi a => a_Proj1 psi a
| v_Inj1 a => a_Inj1 a
| v_Inj2 a => a_Inj2 a
| v_Proj2 psi a => a_Proj2 psi a
end.
Parameter pack_view : forall t, pack (view t) = t.
Parameter view_smaller : forall t, match view t with
| v_TyUnit  => True
| v_TmUnit  => True
| v_Pi psi A B => size A < size t /\ (forall x, size (B (a_Var_f x)) < size t)
| v_WSigma psi A B => size A < size t /\ (forall x, size (B (a_Var_f x)) < size t)
| v_SSigma psi A B => size A < size t /\ (forall x, size (B (a_Var_f x)) < size t)
| v_LetPair psi A B => size A < size t /\ (forall x, size (B (a_Var_f x)) < size t)
| v_Abs psi A a => size A < size t /\ (forall x, size (a (a_Var_f x)) < size t)
| v_App a psi b => size a < size t /\ size b < size t
| v_Type s => True
| v_Var_b i => True
| v_Var_f x => True
| v_Case psi a b A => size a < size t /\ size b < size t /\ size A < size t
| v_Sum a b => size a < size t /\ size b < size t
| v_SPair a psi b => size a < size t /\ size b < size t
| v_WPair a psi b => size a < size t /\ size b < size t
| v_Proj1 psi a => size a < size t
| v_Inj1 a => size a < size t
| v_Inj2 a => size a < size t
| v_Proj2 psi a => size a < size t
end.
Parameter body_id : Body (fun u=>u).
Parameter body_const : forall t, Body (fun _=>t).
Parameter view_TyUnit : view (a_TyUnit ) = v_TyUnit .
Parameter view_TmUnit : view (a_TmUnit ) = v_TmUnit .
Parameter view_Pi : forall (psi:grade) (A:tm) (B:tm -> tm), Body B -> exists g, view (a_Pi psi A B) = v_Pi psi A g /\ forall u,g u=B u.
Parameter view_WSigma : forall (psi:grade) (A:tm) (B:tm -> tm), Body B -> exists g, view (a_WSigma psi A B) = v_WSigma psi A g /\ forall u,g u=B u.
Parameter view_SSigma : forall (psi:grade) (A:tm) (B:tm -> tm), Body B -> exists g, view (a_SSigma psi A B) = v_SSigma psi A g /\ forall u,g u=B u.
Parameter view_LetPair : forall (psi:grade) (A:tm) (B:tm -> tm), Body B -> exists g, view (a_LetPair psi A B) = v_LetPair psi A g /\ forall u,g u=B u.
Parameter valid_Pi : forall t (psi:grade) (A:tm) (B:tm -> tm), view t = v_Pi psi A B -> Body B.
Parameter valid_WSigma : forall t (psi:grade) (A:tm) (B:tm -> tm), view t = v_WSigma psi A B -> Body B.
Parameter valid_SSigma : forall t (psi:grade) (A:tm) (B:tm -> tm), view t = v_SSigma psi A B -> Body B.
Parameter valid_LetPair : forall t (psi:grade) (A:tm) (B:tm -> tm), view t = v_LetPair psi A B -> Body B.
Parameter view_Abs : forall (psi:grade) (A:tm) (a:tm -> tm), Body a -> exists g, view (a_Abs psi A a) = v_Abs psi A g /\ forall u,g u=a u.
Parameter valid_Abs : forall t (psi:grade) (A:tm) (a:tm -> tm), view t = v_Abs psi A a -> Body a.
Parameter view_App : forall (a:tm) (psi:grade) (b:tm), view (a_App a psi b) = v_App a psi b.
Parameter context_App : forall (a:tm -> tm) (psi:grade) (b:tm -> tm), Body a -> Body b -> Body (fun u=>a_App (a u) psi (b u)).
Parameter view_Type : forall (s:sort), view (a_Type s) = v_Type s.
Parameter view_Var_b : forall (i:nat), view (a_Var_b i) = v_Var_b i.
Parameter view_Var_f : forall (x:atom), view (a_Var_f x) = v_Var_f x.
Parameter view_Case : forall (psi:grade) (a:tm) (b:tm) (A:tm), view (a_Case psi a b A) = v_Case psi a b A.
Parameter context_Case : forall (psi:grade) (a:tm -> tm) (b:tm -> tm) (A:tm -> tm), Body a -> Body b -> Body A -> Body (fun u=>a_Case psi (a u) (b u) (A u)).
Parameter view_Sum : forall (a:tm) (b:tm), view (a_Sum a b) = v_Sum a b.
Parameter context_Sum : forall (a:tm -> tm) (b:tm -> tm), Body a -> Body b -> Body (fun u=>a_Sum (a u) (b u)).
Parameter view_SPair : forall (a:tm) (psi:grade) (b:tm), view (a_SPair a psi b) = v_SPair a psi b.
Parameter view_WPair : forall (a:tm) (psi:grade) (b:tm), view (a_WPair a psi b) = v_WPair a psi b.
Parameter context_SPair : forall (a:tm -> tm) (psi:grade) (b:tm -> tm), Body a -> Body b -> Body (fun u=>a_SPair (a u) psi (b u)).
Parameter context_WPair : forall (a:tm -> tm) (psi:grade) (b:tm -> tm), Body a -> Body b -> Body (fun u=>a_WPair (a u) psi (b u)).
Parameter view_Proj1 : forall (psi:grade) (a:tm), view (a_Proj1 psi a) = v_Proj1 psi a.
Parameter view_Inj1 : forall (a:tm), view (a_Inj1 a) = v_Inj1 a.
Parameter view_Inj2 : forall (a:tm), view (a_Inj2 a) = v_Inj2 a.
Parameter context_Proj1 : forall (psi:grade) (a:tm -> tm), Body a -> Body (fun u=>a_Proj1 psi (a u)).
Parameter context_Inj1 : forall (a:tm -> tm), Body a -> Body (fun u=>a_Inj1 (a u)).
Parameter context_Inj2 : forall (a:tm -> tm), Body a -> Body (fun u=>a_Inj2 (a u)).
Parameter view_Proj2 : forall (psi:grade) (a:tm), view (a_Proj2 psi a) = v_Proj2 psi a.
Parameter context_Proj2 : forall (psi:grade) (a:tm -> tm), Body a -> Body (fun u=>a_Proj2 psi (a u)).
Parameter replace : atom -> tm -> tm -> tm.
Parameter scoped : nat -> tm -> Prop.
Parameter free_names : tm -> atoms.
Parameter scoped_view : forall k t, scoped k t <-> match view t with
| v_TyUnit => True
| v_TmUnit => True
| v_Pi psi A B => scoped k A /\ (forall z, scoped k (B (a_Var_f z)))
| v_WSigma psi A B => scoped k A /\ (forall z, scoped k (B (a_Var_f z)))
| v_SSigma psi A B => scoped k A /\ (forall z, scoped k (B (a_Var_f z)))
| v_LetPair psi A B => scoped k A /\ (forall z, scoped k (B (a_Var_f z)))
| v_Abs psi A a => scoped k A /\ (forall z, scoped k (a (a_Var_f z)))
| v_App a psi b => scoped k a /\ scoped k b
| v_Type s => True
| v_Var_b i => i < k
| v_Var_f x => True
| v_Case psi a b A => scoped k a /\ scoped k b /\ scoped k A
| v_Sum a b => scoped k a /\ scoped k b
| v_SPair a psi b => scoped k a /\ scoped k b
| v_WPair a psi b => scoped k a /\ scoped k b
| v_Proj1 psi a => scoped k a
| v_Inj1 a => scoped k a
| v_Inj2 a => scoped k a
| v_Proj2 psi a => scoped k a
end.
Parameter free_names_variable : forall x, free_names (a_Var_f x) = singleton x.
Parameter free_names_unit : free_names a_TmUnit = empty.
Parameter replace_variable : forall x y u,
  replace x u (a_Var_f y) = if Atom.eq_dec y x then u else a_Var_f y.
Parameter replace_Pi : forall x y q A e u,
  x <> y -> scoped 0 e -> scoped 0 u -> ~ AtomSetImpl.In y (free_names u) ->
  replace x u (a_Pi q A (fun v => replace y v e)) =
    a_Pi q (replace x u A) (fun v => replace y v (replace x u e)).
Parameter replace_WSigma : forall x y q A e u,
  x <> y -> scoped 0 e -> scoped 0 u -> ~ AtomSetImpl.In y (free_names u) ->
  replace x u (a_WSigma q A (fun v => replace y v e)) =
    a_WSigma q (replace x u A) (fun v => replace y v (replace x u e)).
Parameter replace_SSigma : forall x y q A e u,
  x <> y -> scoped 0 e -> scoped 0 u -> ~ AtomSetImpl.In y (free_names u) ->
  replace x u (a_SSigma q A (fun v => replace y v e)) =
    a_SSigma q (replace x u A) (fun v => replace y v (replace x u e)).
Parameter replace_LetPair : forall x y q A e u,
  x <> y -> scoped 0 e -> scoped 0 u -> ~ AtomSetImpl.In y (free_names u) ->
  replace x u (a_LetPair q A (fun v => replace y v e)) =
    a_LetPair q (replace x u A) (fun v => replace y v (replace x u e)).
Parameter replace_Abs : forall x y q A e u,
  x <> y -> scoped 0 e -> scoped 0 u -> ~ AtomSetImpl.In y (free_names u) ->
  replace x u (a_Abs q A (fun v => replace y v e)) =
    a_Abs q (replace x u A) (fun v => replace y v (replace x u e)).
Parameter body_template : forall f, Body f <-> exists x t, forall u,f u=replace x u t.
Parameter scoped_body_names : forall f k x y, Body f ->
  scoped k (f (a_Var_f x)) -> scoped k (f (a_Var_f y)).
Parameter fresh_eta : forall f g, Body f -> Body g -> exists L:atoms,
 forall x, ~ AtomSetImpl.In x L -> f (a_Var_f x)=g (a_Var_f x) -> forall u,f u=g u.
(* An admissible body is determined by its instance at any fresh name. *)
Parameter instantiate_fresh : forall f, Body f -> exists L:atoms, forall x, ~ AtomSetImpl.In x L -> forall u, f u = replace x u (f (a_Var_f x)).
Parameter body_head : forall f, Body f -> (forall u,f u=u) \/ (forall u v,head (view (f u))=head (view (f v))).
Parameter context_Abs_left : forall p f g, Body f -> Body g -> Body (fun u=>a_Abs p (f u) g).
Parameter context_Pi_left : forall p f g, Body f -> Body g -> Body (fun u=>a_Pi p (f u) g).
Parameter context_WSigma_left : forall p f g, Body f -> Body g -> Body (fun u=>a_WSigma p (f u) g).
Parameter context_SSigma_left : forall p f g, Body f -> Body g -> Body (fun u=>a_SSigma p (f u) g).
Parameter context_LetPair_left : forall p f g, Body f -> Body g -> Body (fun u=>a_LetPair p (f u) g).
Parameter subst_a_WPair : forall x u a q b, replace x u (a_WPair a q b) = a_WPair (replace x u a) q (replace x u b).
Parameter subst_a_SPair : forall x u a q b, replace x u (a_SPair a q b) = a_SPair (replace x u a) q (replace x u b).
Parameter subst_a_Sum : forall x u a b, replace x u (a_Sum a b) = a_Sum (replace x u a) (replace x u b).
Parameter subst_a_App : forall x u a q b, replace x u (a_App a q b) = a_App (replace x u a) q (replace x u b).
Parameter subst_a_Inj1 : forall x u a, replace x u (a_Inj1 a) = a_Inj1 (replace x u a).
Parameter subst_a_Inj2 : forall x u a, replace x u (a_Inj2 a) = a_Inj2 (replace x u a).
Parameter subst_a_Proj1 : forall x u q a, replace x u (a_Proj1 q a) = a_Proj1 q (replace x u a).
Parameter subst_a_Proj2 : forall x u q a, replace x u (a_Proj2 q a) = a_Proj2 q (replace x u a).
Parameter subst_a_Case : forall x u q a b c, replace x u (a_Case q a b c) = a_Case q (replace x u a) (replace x u b) (replace x u c).
Parameter subst_a_Type : forall x u s, replace x u (a_Type s) = a_Type s.
Parameter subst_a_TyUnit : forall x u , replace x u (a_TyUnit ) = a_TyUnit .
Parameter subst_a_TmUnit : forall x u , replace x u (a_TmUnit ) = a_TmUnit .
Parameter Pi_ext : forall q a f g, (forall u, f u = g u) -> a_Pi q a f = a_Pi q a g.
Parameter WSigma_ext : forall q a f g, (forall u, f u = g u) -> a_WSigma q a f = a_WSigma q a g.
Parameter SSigma_ext : forall q a f g, (forall u, f u = g u) -> a_SSigma q a f = a_SSigma q a g.
Parameter Abs_ext : forall q a f g, (forall u, f u = g u) -> a_Abs q a f = a_Abs q a g.
Parameter LetPair_ext : forall q a f g, (forall u, f u = g u) -> a_LetPair q a f = a_LetPair q a g.
End HOAS.
Module Export Syntax : HOAS.
Inductive raw : Set :=
| r_TyUnit  : raw
| r_TmUnit  : raw
| r_Pi (psi:grade) (A:raw) (B:raw) : raw
| r_WSigma (psi:grade) (A:raw) (B:raw) : raw
| r_SSigma (psi:grade) (A:raw) (B:raw) : raw
| r_LetPair (psi:grade) (A:raw) (B:raw) : raw
| r_Abs (psi:grade) (A:raw) (a:raw) : raw
| r_App (a:raw) (psi:grade) (b:raw) : raw
| r_Type (s:sort) : raw
| r_Var_b (i:nat) : raw
| r_Var_f (x:atom) : raw
| r_Case (psi:grade) (a:raw) (b:raw) (A:raw) : raw
| r_Sum (a:raw) (b:raw) : raw
| r_SPair (a:raw) (psi:grade) (b:raw) : raw
| r_WPair (a:raw) (psi:grade) (b:raw) : raw
| r_Proj1 (psi:grade) (a:raw) : raw
| r_Inj1 (a:raw) : raw
| r_Inj2 (a:raw) : raw
| r_Proj2 (psi:grade) (a:raw) : raw.
Fixpoint opening (k:nat) (u:raw) (e:raw) : raw := match e with
| r_TyUnit => r_TyUnit 
| r_TmUnit => r_TmUnit 
| r_Pi psi A B => r_Pi psi (opening k u A) (opening (S k) u B)
| r_WSigma psi A B => r_WSigma psi (opening k u A) (opening (S k) u B)
| r_SSigma psi A B => r_SSigma psi (opening k u A) (opening (S k) u B)
| r_LetPair psi A B => r_LetPair psi (opening k u A) (opening (S k) u B)
| r_Abs psi A a => r_Abs psi (opening k u A) (opening (S k) u a)
| r_App a psi b => r_App (opening k u a) psi (opening k u b)
| r_Type s => r_Type s
| r_Var_b i => if Nat.ltb i k then r_Var_b i else if Nat.eqb i k then u else r_Var_b (Nat.pred i)
| r_Var_f x => r_Var_f x
| r_Case psi a b A => r_Case psi (opening k u a) (opening k u b) (opening k u A)
| r_Sum a b => r_Sum (opening k u a) (opening k u b)
| r_SPair a psi b => r_SPair (opening k u a) psi (opening k u b)
| r_WPair a psi b => r_WPair (opening k u a) psi (opening k u b)
| r_Proj1 psi a => r_Proj1 psi (opening k u a)
| r_Inj1 a => r_Inj1 (opening k u a)
| r_Inj2 a => r_Inj2 (opening k u a)
| r_Proj2 psi a => r_Proj2 psi (opening k u a)
end.
Fixpoint closing (k:nat) (y:atom) (e:raw) : raw := match e with
| r_TyUnit => r_TyUnit 
| r_TmUnit => r_TmUnit 
| r_Pi psi A B => r_Pi psi (closing k y A) (closing (S k) y B)
| r_WSigma psi A B => r_WSigma psi (closing k y A) (closing (S k) y B)
| r_SSigma psi A B => r_SSigma psi (closing k y A) (closing (S k) y B)
| r_LetPair psi A B => r_LetPair psi (closing k y A) (closing (S k) y B)
| r_Abs psi A a => r_Abs psi (closing k y A) (closing (S k) y a)
| r_App a psi b => r_App (closing k y a) psi (closing k y b)
| r_Type s => r_Type s
| r_Var_b i => r_Var_b (if Nat.ltb i k then i else S i)
| r_Var_f x => if Atom.eq_dec x y then r_Var_b k else r_Var_f x
| r_Case psi a b A => r_Case psi (closing k y a) (closing k y b) (closing k y A)
| r_Sum a b => r_Sum (closing k y a) (closing k y b)
| r_SPair a psi b => r_SPair (closing k y a) psi (closing k y b)
| r_WPair a psi b => r_WPair (closing k y a) psi (closing k y b)
| r_Proj1 psi a => r_Proj1 psi (closing k y a)
| r_Inj1 a => r_Inj1 (closing k y a)
| r_Inj2 a => r_Inj2 (closing k y a)
| r_Proj2 psi a => r_Proj2 psi (closing k y a)
end.
Fixpoint weaken (k:nat) (e:raw) : raw := match e with
| r_TyUnit => r_TyUnit 
| r_TmUnit => r_TmUnit 
| r_Pi psi A B => r_Pi psi (weaken k A) (weaken (S k) B)
| r_WSigma psi A B => r_WSigma psi (weaken k A) (weaken (S k) B)
| r_SSigma psi A B => r_SSigma psi (weaken k A) (weaken (S k) B)
| r_LetPair psi A B => r_LetPair psi (weaken k A) (weaken (S k) B)
| r_Abs psi A a => r_Abs psi (weaken k A) (weaken (S k) a)
| r_App a psi b => r_App (weaken k a) psi (weaken k b)
| r_Type s => r_Type s
| r_Var_b i => r_Var_b (if Nat.ltb i k then i else S i)
| r_Var_f x => r_Var_f x
| r_Case psi a b A => r_Case psi (weaken k a) (weaken k b) (weaken k A)
| r_Sum a b => r_Sum (weaken k a) (weaken k b)
| r_SPair a psi b => r_SPair (weaken k a) psi (weaken k b)
| r_WPair a psi b => r_WPair (weaken k a) psi (weaken k b)
| r_Proj1 psi a => r_Proj1 psi (weaken k a)
| r_Inj1 a => r_Inj1 (weaken k a)
| r_Inj2 a => r_Inj2 (weaken k a)
| r_Proj2 psi a => r_Proj2 psi (weaken k a)
end.
Fixpoint fv  (e:raw) : atoms := match e with
| r_TyUnit => empty
| r_TmUnit => empty
| r_Pi psi A B => (union (union empty (fv A)) (fv B))
| r_WSigma psi A B => (union (union empty (fv A)) (fv B))
| r_SSigma psi A B => (union (union empty (fv A)) (fv B))
| r_LetPair psi A B => (union (union empty (fv A)) (fv B))
| r_Abs psi A a => (union (union empty (fv A)) (fv a))
| r_App a psi b => (union (union empty (fv a)) (fv b))
| r_Type s => empty
| r_Var_b i => empty
| r_Var_f x => singleton x
| r_Case psi a b A => (union (union (union empty (fv a)) (fv b)) (fv A))
| r_Sum a b => (union (union empty (fv a)) (fv b))
| r_SPair a psi b => (union (union empty (fv a)) (fv b))
| r_WPair a psi b => (union (union empty (fv a)) (fv b))
| r_Proj1 psi a => (union empty (fv a))
| r_Inj1 a => (union empty (fv a))
| r_Inj2 a => (union empty (fv a))
| r_Proj2 psi a => (union empty (fv a))
end.
Fixpoint depth  (e:raw) : nat := match e with
| r_TyUnit => S (0)
| r_TmUnit => S (0)
| r_Pi psi A B => S ((depth A) + (depth B))
| r_WSigma psi A B => S ((depth A) + (depth B))
| r_SSigma psi A B => S ((depth A) + (depth B))
| r_LetPair psi A B => S ((depth A) + (depth B))
| r_Abs psi A a => S ((depth A) + (depth a))
| r_App a psi b => S ((depth a) + (depth b))
| r_Type s => S (0)
| r_Var_b i => S (0)
| r_Var_f x => S (0)
| r_Case psi a b A => S ((depth a) + (depth b) + (depth A))
| r_Sum a b => S ((depth a) + (depth b))
| r_SPair a psi b => S ((depth a) + (depth b))
| r_WPair a psi b => S ((depth a) + (depth b))
| r_Proj1 psi a => S ((depth a))
| r_Inj1 a => S ((depth a))
| r_Inj2 a => S ((depth a))
| r_Proj2 psi a => S ((depth a))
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
Definition a_WSigma (psi:grade) (A:tm) (B:tm -> tm) := r_WSigma psi A (quote_body B).
Definition a_SSigma (psi:grade) (A:tm) (B:tm -> tm) := r_SSigma psi A (quote_body B).
Definition a_LetPair (psi:grade) (A:tm) (B:tm -> tm) := r_LetPair psi A (quote_body B).
Definition a_Abs (psi:grade) (A:tm) (a:tm -> tm) := r_Abs psi A (quote_body a).
Definition a_App := r_App.
Definition a_Type := r_Type.
Definition a_Var_b := r_Var_b.
Definition a_Var_f := r_Var_f.
Definition a_Case := r_Case.
Definition a_Sum := r_Sum.
Definition a_SPair := r_SPair.
Definition a_WPair := r_WPair.
Definition a_Proj1 := r_Proj1.
Definition a_Inj1 := r_Inj1.
Definition a_Inj2 := r_Inj2.
Definition a_Proj2 := r_Proj2.
Definition view (t:tm) : shape tm := match t with
| r_TyUnit => v_TyUnit 
| r_TmUnit => v_TmUnit 
| r_Pi psi A B => v_Pi psi A (inst B)
| r_WSigma psi A B => v_WSigma psi A (inst B)
| r_SSigma psi A B => v_SSigma psi A (inst B)
| r_LetPair psi A B => v_LetPair psi A (inst B)
| r_Abs psi A a => v_Abs psi A (inst a)
| r_App a psi b => v_App a psi b
| r_Type s => v_Type s
| r_Var_b i => v_Var_b i
| r_Var_f x => v_Var_f x
| r_Case psi a b A => v_Case psi a b A
| r_Sum a b => v_Sum a b
| r_SPair a psi b => v_SPair a psi b
| r_WPair a psi b => v_WPair a psi b
| r_Proj1 psi a => v_Proj1 psi a
| r_Inj1 a => v_Inj1 a
| r_Inj2 a => v_Inj2 a
| r_Proj2 psi a => v_Proj2 psi a
end.
Definition pack (v:shape tm) := match v with
| v_TyUnit  => a_TyUnit 
| v_TmUnit  => a_TmUnit 
| v_Pi psi A B => a_Pi psi A B
| v_WSigma psi A B => a_WSigma psi A B
| v_SSigma psi A B => a_SSigma psi A B
| v_LetPair psi A B => a_LetPair psi A B
| v_Abs psi A a => a_Abs psi A a
| v_App a psi b => a_App a psi b
| v_Type s => a_Type s
| v_Var_b i => a_Var_b i
| v_Var_f x => a_Var_f x
| v_Case psi a b A => a_Case psi a b A
| v_Sum a b => a_Sum a b
| v_SPair a psi b => a_SPair a psi b
| v_WPair a psi b => a_WPair a psi b
| v_Proj1 psi a => a_Proj1 psi a
| v_Inj1 a => a_Inj1 a
| v_Inj2 a => a_Inj2 a
| v_Proj2 psi a => a_Proj2 psi a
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
Proof. destruct t; simpl; unfold a_Pi,a_Abs,a_SSigma,a_WSigma,a_LetPair; try rewrite quote_inst; reflexivity. Qed.
Lemma view_smaller t : match view t with
| v_TyUnit  => True
| v_TmUnit  => True
| v_Pi psi A B => size A < size t /\ (forall x, size (B (a_Var_f x)) < size t)
| v_WSigma psi A B => size A < size t /\ (forall x, size (B (a_Var_f x)) < size t)
| v_SSigma psi A B => size A < size t /\ (forall x, size (B (a_Var_f x)) < size t)
| v_LetPair psi A B => size A < size t /\ (forall x, size (B (a_Var_f x)) < size t)
| v_Abs psi A a => size A < size t /\ (forall x, size (a (a_Var_f x)) < size t)
| v_App a psi b => size a < size t /\ size b < size t
| v_Type s => True
| v_Var_b i => True
| v_Var_f x => True
| v_Case psi a b A => size a < size t /\ size b < size t /\ size A < size t
| v_Sum a b => size a < size t /\ size b < size t
| v_SPair a psi b => size a < size t /\ size b < size t
| v_WPair a psi b => size a < size t /\ size b < size t
| v_Proj1 psi a => size a < size t
| v_Inj1 a => size a < size t
| v_Inj2 a => size a < size t
| v_Proj2 psi a => size a < size t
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
Lemma view_WSigma : forall (psi:grade) (A:tm) (B:tm -> tm), Body B -> exists g, view (a_WSigma psi A B) = v_WSigma psi A g /\ forall u,g u=B u.
Proof. intros psi A B [w Hw]. exists (inst w). split; [|intro; symmetry; apply Hw]. unfold a_WSigma; rewrite (quote_ext B (inst w) Hw); rewrite quote_inst; reflexivity. Qed.
Lemma view_SSigma : forall (psi:grade) (A:tm) (B:tm -> tm), Body B -> exists g, view (a_SSigma psi A B) = v_SSigma psi A g /\ forall u,g u=B u.
Proof. intros psi A B [w Hw]. exists (inst w). split; [|intro; symmetry; apply Hw]. unfold a_SSigma; rewrite (quote_ext B (inst w) Hw); rewrite quote_inst; reflexivity. Qed.
Lemma view_LetPair : forall (psi:grade) (A:tm) (B:tm -> tm), Body B -> exists g, view (a_LetPair psi A B) = v_LetPair psi A g /\ forall u,g u=B u.
Proof. intros psi A B [w Hw]. exists (inst w). split; [|intro; symmetry; apply Hw]. unfold a_LetPair; rewrite (quote_ext B (inst w) Hw); rewrite quote_inst; reflexivity. Qed.
Lemma valid_Pi : forall t (psi:grade) (A:tm) (B:tm -> tm), view t = v_Pi psi A B -> Body B.
Proof. intros t; destruct t; intros; simpl in *; try discriminate; match goal with H : _ = _ |- _ => inversion H; subst end; eexists; reflexivity. Qed.
Lemma valid_WSigma : forall t (psi:grade) (A:tm) (B:tm -> tm), view t = v_WSigma psi A B -> Body B.
Proof. intros t; destruct t; intros; simpl in *; try discriminate; match goal with H : _ = _ |- _ => inversion H; subst end; eexists; reflexivity. Qed.
Lemma valid_SSigma : forall t (psi:grade) (A:tm) (B:tm -> tm), view t = v_SSigma psi A B -> Body B.
Proof. intros t; destruct t; intros; simpl in *; try discriminate; match goal with H : _ = _ |- _ => inversion H; subst end; eexists; reflexivity. Qed.
Lemma valid_LetPair : forall t (psi:grade) (A:tm) (B:tm -> tm), view t = v_LetPair psi A B -> Body B.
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
Lemma view_Case : forall (psi:grade) (a:tm) (b:tm) (A:tm), view (a_Case psi a b A) = v_Case psi a b A.
Proof. intros; reflexivity. Qed.
Lemma context_Case : forall (psi:grade) (a:tm -> tm) (b:tm -> tm) (A:tm -> tm), Body a -> Body b -> Body A -> Body (fun u=>a_Case psi (a u) (b u) (A u)).
Proof. intros psi a b A [wa Ha] [wb Hb] [wA HA]. exists (r_Case psi wa wb wA); intro u; rewrite Ha; rewrite Hb; rewrite HA; reflexivity. Qed.
Lemma view_Sum : forall (a:tm) (b:tm), view (a_Sum a b) = v_Sum a b.
Proof. intros; reflexivity. Qed.
Lemma context_Sum : forall (a:tm -> tm) (b:tm -> tm), Body a -> Body b -> Body (fun u=>a_Sum (a u) (b u)).
Proof. intros a b [wa Ha] [wb Hb]. exists (r_Sum wa wb); intro u; rewrite Ha; rewrite Hb; reflexivity. Qed.
Lemma view_SPair : forall (a:tm) (psi:grade) (b:tm), view (a_SPair a psi b) = v_SPair a psi b.
Proof. intros; reflexivity. Qed.
Lemma view_WPair : forall (a:tm) (psi:grade) (b:tm), view (a_WPair a psi b) = v_WPair a psi b.
Proof. intros; reflexivity. Qed.
Lemma context_SPair : forall (a:tm -> tm) (psi:grade) (b:tm -> tm), Body a -> Body b -> Body (fun u=>a_SPair (a u) psi (b u)).
Proof. intros a psi b [wa Ha] [wb Hb]. exists (r_SPair wa psi wb); intro u; rewrite Ha; rewrite Hb; reflexivity. Qed.
Lemma context_WPair : forall (a:tm -> tm) (psi:grade) (b:tm -> tm), Body a -> Body b -> Body (fun u=>a_WPair (a u) psi (b u)).
Proof. intros a psi b [wa Ha] [wb Hb]. exists (r_WPair wa psi wb); intro u; rewrite Ha; rewrite Hb; reflexivity. Qed.
Lemma view_Proj1 : forall (psi:grade) (a:tm), view (a_Proj1 psi a) = v_Proj1 psi a.
Proof. intros; reflexivity. Qed.
Lemma view_Inj1 : forall (a:tm), view (a_Inj1 a) = v_Inj1 a.
Proof. intros; reflexivity. Qed.
Lemma view_Inj2 : forall (a:tm), view (a_Inj2 a) = v_Inj2 a.
Proof. intros; reflexivity. Qed.
Lemma context_Proj1 : forall (psi:grade) (a:tm -> tm), Body a -> Body (fun u=>a_Proj1 psi (a u)).
Proof. intros psi a [wa Ha]. exists (r_Proj1 psi wa); intro u; rewrite Ha; reflexivity. Qed.
Lemma context_Inj1 : forall (a:tm -> tm), Body a -> Body (fun u=>a_Inj1 (a u)).
Proof. intros a [wa Ha]. exists (r_Inj1 wa); intro u; rewrite Ha; reflexivity. Qed.
Lemma context_Inj2 : forall (a:tm -> tm), Body a -> Body (fun u=>a_Inj2 (a u)).
Proof. intros a [wa Ha]. exists (r_Inj2 wa); intro u; rewrite Ha; reflexivity. Qed.
Lemma view_Proj2 : forall (psi:grade) (a:tm), view (a_Proj2 psi a) = v_Proj2 psi a.
Proof. intros; reflexivity. Qed.
Lemma context_Proj2 : forall (psi:grade) (a:tm -> tm), Body a -> Body (fun u=>a_Proj2 psi (a u)).
Proof. intros psi a [wa Ha]. exists (r_Proj2 psi wa); intro u; rewrite Ha; reflexivity. Qed.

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
Lemma instantiate_fresh : forall f, Body f -> exists L:atoms, forall x, ~ AtomSetImpl.In x L -> forall u, f u = replace x u (f (a_Var_f x)).
Proof.
  intros f [w H]. exists (fv w). intros x Fresh u.
  rewrite (H u), (H (a_Var_f x)). unfold replace, inst, a_Var_f.
  now rewrite (cancel w 0 x Fresh).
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
Lemma context_Abs_left : forall p f g, Body f -> Body g -> Body (fun u=>a_Abs p (f u) g).
Proof.
 intros p f g [w H] G; exists (r_Abs p w (weaken 1 (quote_body g))).
 intro u; unfold a_Abs, inst; simpl; rewrite H; rewrite open_weaken; reflexivity.
Qed.
Lemma context_Pi_left : forall p f g, Body f -> Body g -> Body (fun u=>a_Pi p (f u) g).
Proof.
 intros p f g [w H] G; exists (r_Pi p w (weaken 1 (quote_body g))).
 intro u; unfold a_Pi, inst; simpl; rewrite H; rewrite open_weaken; reflexivity.
Qed.
Lemma context_WSigma_left : forall p f g, Body f -> Body g -> Body (fun u=>a_WSigma p (f u) g).
Proof.
 intros p f g [w H] G; exists (r_WSigma p w (weaken 1 (quote_body g))).
 intro u; unfold a_WSigma, inst; simpl; rewrite H; rewrite open_weaken; reflexivity.
Qed.
Lemma context_SSigma_left : forall p f g, Body f -> Body g -> Body (fun u=>a_SSigma p (f u) g).
Proof.
 intros p f g [w H] G; exists (r_SSigma p w (weaken 1 (quote_body g))).
 intro u; unfold a_SSigma, inst; simpl; rewrite H; rewrite open_weaken; reflexivity.
Qed.
Lemma context_LetPair_left : forall p f g, Body f -> Body g -> Body (fun u=>a_LetPair p (f u) g).
Proof.
 intros p f g [w H] G; exists (r_LetPair p w (weaken 1 (quote_body g))).
 intro u; unfold a_LetPair, inst; simpl; rewrite H; rewrite open_weaken; reflexivity.
Qed.

Fixpoint scoped (k:nat) (t:raw) : Prop := match t with
| r_TyUnit => True
| r_TmUnit => True
| r_Pi psi A B => scoped k A /\ scoped (S k) B
| r_WSigma psi A B => scoped k A /\ scoped (S k) B
| r_SSigma psi A B => scoped k A /\ scoped (S k) B
| r_LetPair psi A B => scoped k A /\ scoped (S k) B
| r_Abs psi A a => scoped k A /\ scoped (S k) a
| r_App a psi b => scoped k a /\ scoped k b
| r_Type s => True
| r_Var_b i => i < k
| r_Var_f x => True
| r_Case psi a b A => scoped k a /\ scoped k b /\ scoped k A
| r_Sum a b => scoped k a /\ scoped k b
| r_SPair a psi b => scoped k a /\ scoped k b
| r_WPair a psi b => scoped k a /\ scoped k b
| r_Proj1 psi a => scoped k a
| r_Inj1 a => scoped k a
| r_Inj2 a => scoped k a
| r_Proj2 psi a => scoped k a
end.
Definition free_names := fv.
Lemma free_names_variable x : free_names (a_Var_f x) = singleton x.
Proof. reflexivity. Qed.
Lemma free_names_unit : free_names a_TmUnit = empty.
Proof. reflexivity. Qed.

Lemma replace_variable x y u :
  replace x u (a_Var_f y) = if Atom.eq_dec y x then u else a_Var_f y.
Proof.
  unfold replace, a_Var_f. simpl. destruct (Atom.eq_dec y x); reflexivity.
Qed.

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
Lemma scoped_body_names f k x y : Body f ->
  scoped k (f (a_Var_f x)) -> scoped k (f (a_Var_f y)).
Proof.
  intros [b H]; rewrite !H; unfold inst.
  rewrite <- (scoped_open_name b 0 k x), <- (scoped_open_name b 0 k y) by lia.
  trivial.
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
| v_WSigma psi A B => scoped k A /\ (forall z, scoped k (B (a_Var_f z)))
| v_SSigma psi A B => scoped k A /\ (forall z, scoped k (B (a_Var_f z)))
| v_LetPair psi A B => scoped k A /\ (forall z, scoped k (B (a_Var_f z)))
| v_Abs psi A a => scoped k A /\ (forall z, scoped k (a (a_Var_f z)))
| v_App a psi b => scoped k a /\ scoped k b
| v_Type s => True
| v_Var_b i => i < k
| v_Var_f x => True
| v_Case psi a b A => scoped k a /\ scoped k b /\ scoped k A
| v_Sum a b => scoped k a /\ scoped k b
| v_SPair a psi b => scoped k a /\ scoped k b
| v_WPair a psi b => scoped k a /\ scoped k b
| v_Proj1 psi a => scoped k a
| v_Inj1 a => scoped k a
| v_Inj2 a => scoped k a
| v_Proj2 psi a => scoped k a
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
Proof. cbn [closing]. destruct (Atom.eq_dec x x); congruence. Qed.
Local Lemma close_other k x y : y <> x -> closing k x (r_Var_f y) = r_Var_f y.
Proof. cbn [closing]. destruct (Atom.eq_dec y x); congruence. Qed.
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
  change (quote_body (fun v => opening 0 v (closing 0 y (opening 0 u (closing 0 x e)))))
    with (quote_body (inst (closing 0 y (opening 0 u (closing 0 x e))))).
  rewrite quote_inst. simpl. f_equal. now apply open_under_close.
Qed.

Lemma replace_WSigma x y q A e u :
  x <> y -> scoped 0 e -> scoped 0 u -> ~ AtomSetImpl.In y (free_names u) ->
  replace x u (a_WSigma q A (fun v => replace y v e)) =
    a_WSigma q (replace x u A) (fun v => replace y v (replace x u e)).
Proof.
  intros. unfold replace, a_WSigma.
  change (quote_body (fun v => opening 0 v (closing 0 y e))) with (quote_body (inst (closing 0 y e))).
  rewrite !quote_inst.
  change (quote_body (fun v => opening 0 v (closing 0 y (opening 0 u (closing 0 x e)))))
    with (quote_body (inst (closing 0 y (opening 0 u (closing 0 x e))))).
  rewrite quote_inst. simpl. f_equal. now apply open_under_close.
Qed.

Lemma replace_SSigma x y q A e u :
  x <> y -> scoped 0 e -> scoped 0 u -> ~ AtomSetImpl.In y (free_names u) ->
  replace x u (a_SSigma q A (fun v => replace y v e)) =
    a_SSigma q (replace x u A) (fun v => replace y v (replace x u e)).
Proof.
  intros. unfold replace, a_SSigma.
  change (quote_body (fun v => opening 0 v (closing 0 y e))) with (quote_body (inst (closing 0 y e))).
  rewrite !quote_inst.
  change (quote_body (fun v => opening 0 v (closing 0 y (opening 0 u (closing 0 x e)))))
    with (quote_body (inst (closing 0 y (opening 0 u (closing 0 x e))))).
  rewrite quote_inst. simpl. f_equal. now apply open_under_close.
Qed.

Lemma replace_LetPair x y q A e u :
  x <> y -> scoped 0 e -> scoped 0 u -> ~ AtomSetImpl.In y (free_names u) ->
  replace x u (a_LetPair q A (fun v => replace y v e)) =
    a_LetPair q (replace x u A) (fun v => replace y v (replace x u e)).
Proof.
  intros. unfold replace, a_LetPair.
  change (quote_body (fun v => opening 0 v (closing 0 y e))) with (quote_body (inst (closing 0 y e))).
  rewrite !quote_inst.
  change (quote_body (fun v => opening 0 v (closing 0 y (opening 0 u (closing 0 x e)))))
    with (quote_body (inst (closing 0 y (opening 0 u (closing 0 x e))))).
  rewrite quote_inst. simpl. f_equal. now apply open_under_close.
Qed.

Lemma replace_Abs x y q A e u :
  x <> y -> scoped 0 e -> scoped 0 u -> ~ AtomSetImpl.In y (free_names u) ->
  replace x u (a_Abs q A (fun v => replace y v e)) =
    a_Abs q (replace x u A) (fun v => replace y v (replace x u e)).
Proof.
  intros. unfold replace, a_Abs.
  change (quote_body (fun v => opening 0 v (closing 0 y e))) with (quote_body (inst (closing 0 y e))).
  rewrite !quote_inst.
  change (quote_body (fun v => opening 0 v (closing 0 y (opening 0 u (closing 0 x e)))))
    with (quote_body (inst (closing 0 y (opening 0 u (closing 0 x e))))).
  rewrite quote_inst. simpl. f_equal. now apply open_under_close.
Qed.


Lemma subst_a_WPair : forall x u a q b, replace x u (a_WPair a q b) = a_WPair (replace x u a) q (replace x u b).
Proof. reflexivity. Qed.

Lemma subst_a_SPair : forall x u a q b, replace x u (a_SPair a q b) = a_SPair (replace x u a) q (replace x u b).
Proof. reflexivity. Qed.

Lemma subst_a_Sum : forall x u a b, replace x u (a_Sum a b) = a_Sum (replace x u a) (replace x u b).
Proof. reflexivity. Qed.

Lemma subst_a_App : forall x u a q b, replace x u (a_App a q b) = a_App (replace x u a) q (replace x u b).
Proof. reflexivity. Qed.

Lemma subst_a_Inj1 : forall x u a, replace x u (a_Inj1 a) = a_Inj1 (replace x u a).
Proof. reflexivity. Qed.

Lemma subst_a_Inj2 : forall x u a, replace x u (a_Inj2 a) = a_Inj2 (replace x u a).
Proof. reflexivity. Qed.

Lemma subst_a_Proj1 : forall x u q a, replace x u (a_Proj1 q a) = a_Proj1 q (replace x u a).
Proof. reflexivity. Qed.

Lemma subst_a_Proj2 : forall x u q a, replace x u (a_Proj2 q a) = a_Proj2 q (replace x u a).
Proof. reflexivity. Qed.

Lemma subst_a_Case : forall x u q a b c, replace x u (a_Case q a b c) = a_Case q (replace x u a) (replace x u b) (replace x u c).
Proof. reflexivity. Qed.

Lemma subst_a_Type : forall x u s, replace x u (a_Type s) = a_Type s.
Proof. reflexivity. Qed.

Lemma subst_a_TyUnit : forall x u , replace x u (a_TyUnit ) = a_TyUnit .
Proof. reflexivity. Qed.

Lemma subst_a_TmUnit : forall x u , replace x u (a_TmUnit ) = a_TmUnit .
Proof. reflexivity. Qed.
Lemma Pi_ext : forall q a f g, (forall u, f u = g u) -> a_Pi q a f = a_Pi q a g.
Proof. intros q a f g H; unfold a_Pi; now rewrite (quote_ext _ _ H). Qed.
Lemma WSigma_ext : forall q a f g, (forall u, f u = g u) -> a_WSigma q a f = a_WSigma q a g.
Proof. intros q a f g H; unfold a_WSigma; now rewrite (quote_ext _ _ H). Qed.
Lemma SSigma_ext : forall q a f g, (forall u, f u = g u) -> a_SSigma q a f = a_SSigma q a g.
Proof. intros q a f g H; unfold a_SSigma; now rewrite (quote_ext _ _ H). Qed.
Lemma Abs_ext : forall q a f g, (forall u, f u = g u) -> a_Abs q a f = a_Abs q a g.
Proof. intros q a f g H; unfold a_Abs; now rewrite (quote_ext _ _ H). Qed.
Lemma LetPair_ext : forall q a f g, (forall u, f u = g u) -> a_LetPair q a f = a_LetPair q a g.
Proof. intros q a f g H; unfold a_LetPair; now rewrite (quote_ext _ _ H). Qed.
End Syntax.
