Require Import Metalib.Metatheory.
Require Export usage_sig.
From Stdlib Require Import Lia.
Local Open Scope nat_scope.
Inductive shape (D:Type) : Type :=
| v_TyUnit  : shape D
| v_TmUnit  : shape D
| v_letunitB (a:D) (b:D) (B:D) : shape D
| v_Pi (q:usage) (A:D) (B:(D->D)) : shape D
| v_Lam (q:usage) (A:D) (a:(D->D)) : shape D
| v_App (a:D) (b:D) : shape D
| v_Box (q:usage) (A:D) : shape D
| v_LetBoxB (a:D) (b:(D->D)) (B:D) : shape D
| v_Type  : shape D
| v_Var_b (i:nat) : shape D
| v_Var_f (x:atom) : shape D
| v_box (q:usage) (a:D) : shape D
| v_Let (a:D) (b:(D->D)) : shape D
| v_Sum (A1:D) (A2:D) : shape D
| v_Inj1 (a:D) : shape D
| v_Inj2 (a:D) : shape D
| v_Case (q:usage) (a:D) (b1:D) (b2:D) (B:D) : shape D
| v_Sigma (q:usage) (A:D) (B:(D->D)) : shape D
| v_Tensor (a:D) (b:D) : shape D
| v_Spread (a:D) (b:(D->D)) (B:D) : shape D.
Arguments v_TyUnit {D}.
Arguments v_TmUnit {D}.
Arguments v_letunitB {D}.
Arguments v_Pi {D}.
Arguments v_Lam {D}.
Arguments v_App {D}.
Arguments v_Box {D}.
Arguments v_LetBoxB {D}.
Arguments v_Type {D}.
Arguments v_Var_b {D}.
Arguments v_Var_f {D}.
Arguments v_box {D}.
Arguments v_Let {D}.
Arguments v_Sum {D}.
Arguments v_Inj1 {D}.
Arguments v_Inj2 {D}.
Arguments v_Case {D}.
Arguments v_Sigma {D}.
Arguments v_Tensor {D}.
Arguments v_Spread {D}.
Definition head {D} (v:shape D) : nat := match v with
| v_TyUnit  => 0
| v_TmUnit  => 1
| v_letunitB _ _ _ => 2
| v_Pi _ _ _ => 3
| v_Lam _ _ _ => 4
| v_App _ _ => 5
| v_Box _ _ => 6
| v_LetBoxB _ _ _ => 7
| v_Type  => 8
| v_Var_b _ => 9
| v_Var_f _ => 10
| v_box _ _ => 11
| v_Let _ _ => 12
| v_Sum _ _ => 13
| v_Inj1 _ => 14
| v_Inj2 _ => 15
| v_Case _ _ _ _ _ => 16
| v_Sigma _ _ _ => 17
| v_Tensor _ _ => 18
| v_Spread _ _ _ => 19
end.
Module Type HOAS.
Parameter tm : Set.
Parameter Body : (tm -> tm) -> Prop.
Parameter view : tm -> shape tm.
Parameter size : tm -> nat.
Parameter fv_tm_tm : tm -> atoms.
Parameter a_TyUnit : tm.
Parameter a_TmUnit : tm.
Parameter a_letunitB : tm -> tm -> tm -> tm.
Parameter a_Pi : usage -> tm -> (tm->tm) -> tm.
Parameter a_Lam : usage -> tm -> (tm->tm) -> tm.
Parameter a_App : tm -> tm -> tm.
Parameter a_Box : usage -> tm -> tm.
Parameter a_LetBoxB : tm -> (tm->tm) -> tm -> tm.
Parameter a_Type : tm.
Parameter a_Var_b : nat -> tm.
Parameter a_Var_f : atom -> tm.
Parameter a_box : usage -> tm -> tm.
Parameter a_Let : tm -> (tm->tm) -> tm.
Parameter a_Sum : tm -> tm -> tm.
Parameter a_Inj1 : tm -> tm.
Parameter a_Inj2 : tm -> tm.
Parameter a_Case : usage -> tm -> tm -> tm -> tm -> tm.
Parameter a_Sigma : usage -> tm -> (tm->tm) -> tm.
Parameter a_Tensor : tm -> tm -> tm.
Parameter a_Spread : tm -> (tm->tm) -> tm -> tm.
Definition pack (v:shape tm) := match v with
| v_TyUnit  => a_TyUnit 
| v_TmUnit  => a_TmUnit 
| v_letunitB a b B => a_letunitB a b B
| v_Pi q A B => a_Pi q A B
| v_Lam q A a => a_Lam q A a
| v_App a b => a_App a b
| v_Box q A => a_Box q A
| v_LetBoxB a b B => a_LetBoxB a b B
| v_Type  => a_Type 
| v_Var_b i => a_Var_b i
| v_Var_f x => a_Var_f x
| v_box q a => a_box q a
| v_Let a b => a_Let a b
| v_Sum A1 A2 => a_Sum A1 A2
| v_Inj1 a => a_Inj1 a
| v_Inj2 a => a_Inj2 a
| v_Case q a b1 b2 B => a_Case q a b1 b2 B
| v_Sigma q A B => a_Sigma q A B
| v_Tensor a b => a_Tensor a b
| v_Spread a b B => a_Spread a b B
end.
Parameter pack_view : forall t,pack (view t)=t.
Parameter view_smaller : forall t,match view t with
| v_TyUnit  => True
| v_TmUnit  => True
| v_letunitB a b B => size a < size t /\ size b < size t /\ size B < size t
| v_Pi q A B => size A < size t /\ (forall x, size (B (a_Var_f x)) < size t)
| v_Lam q A a => size A < size t /\ (forall x, size (a (a_Var_f x)) < size t)
| v_App a b => size a < size t /\ size b < size t
| v_Box q A => size A < size t
| v_LetBoxB a b B => size a < size t /\ (forall x, size (b (a_Var_f x)) < size t) /\ size B < size t
| v_Type  => True
| v_Var_b i => True
| v_Var_f x => True
| v_box q a => size a < size t
| v_Let a b => size a < size t /\ (forall x, size (b (a_Var_f x)) < size t)
| v_Sum A1 A2 => size A1 < size t /\ size A2 < size t
| v_Inj1 a => size a < size t
| v_Inj2 a => size a < size t
| v_Case q a b1 b2 B => size a < size t /\ size b1 < size t /\ size b2 < size t /\ size B < size t
| v_Sigma q A B => size A < size t /\ (forall x, size (B (a_Var_f x)) < size t)
| v_Tensor a b => size a < size t /\ size b < size t
| v_Spread a b B => size a < size t /\ (forall x, size (b (a_Var_f x)) < size t) /\ size B < size t
end.
Parameter body_id : Body (fun u=>u).
Parameter body_const : forall t,Body (fun _=>t).
Parameter view_TyUnit : view (a_TyUnit )=v_TyUnit .
Parameter view_TmUnit : view (a_TmUnit )=v_TmUnit .
Parameter view_letunitB : forall (a:tm) (b:tm) (B:tm), view (a_letunitB a b B)=v_letunitB a b B.
Parameter context_letunitB : forall (a:(tm->tm)) (b:(tm->tm)) (B:(tm->tm)), Body a -> Body b -> Body B -> Body (fun u=>a_letunitB (a u) (b u) (B u)).
Parameter view_Pi : forall (q:usage) (A:tm) (B:(tm->tm)), Body B -> exists g, view (a_Pi q A B)=v_Pi q A g /\ forall u,g u=B u.
Parameter valid_Pi : forall t (q:usage) (A:tm) (B:(tm->tm)), view t=v_Pi q A B -> Body B.
Parameter context_Pi : forall (q:usage) (A:(tm->tm)) (B:(tm->tm)), Body A -> Body B -> Body (fun u=>a_Pi q (A u) B).
Parameter view_Lam : forall (q:usage) (A:tm) (a:(tm->tm)), Body a -> exists g, view (a_Lam q A a)=v_Lam q A g /\ forall u,g u=a u.
Parameter valid_Lam : forall t (q:usage) (A:tm) (a:(tm->tm)), view t=v_Lam q A a -> Body a.
Parameter context_Lam : forall (q:usage) (A:(tm->tm)) (a:(tm->tm)), Body A -> Body a -> Body (fun u=>a_Lam q (A u) a).
Parameter view_App : forall (a:tm) (b:tm), view (a_App a b)=v_App a b.
Parameter context_App : forall (a:(tm->tm)) (b:(tm->tm)), Body a -> Body b -> Body (fun u=>a_App (a u) (b u)).
Parameter view_Box : forall (q:usage) (A:tm), view (a_Box q A)=v_Box q A.
Parameter context_Box : forall (q:usage) (A:(tm->tm)), Body A -> Body (fun u=>a_Box q (A u)).
Parameter view_LetBoxB : forall (a:tm) (b:(tm->tm)) (B:tm), Body b -> exists g, view (a_LetBoxB a b B)=v_LetBoxB a g B /\ forall u,g u=b u.
Parameter valid_LetBoxB : forall t (a:tm) (b:(tm->tm)) (B:tm), view t=v_LetBoxB a b B -> Body b.
Parameter context_LetBoxB : forall (a:(tm->tm)) (b:(tm->tm)) (B:(tm->tm)), Body a -> Body b -> Body B -> Body (fun u=>a_LetBoxB (a u) b (B u)).
Parameter view_Type : view (a_Type )=v_Type .
Parameter view_Var_b : forall (i:nat), view (a_Var_b i)=v_Var_b i.
Parameter view_Var_f : forall (x:atom), view (a_Var_f x)=v_Var_f x.
Parameter view_box : forall (q:usage) (a:tm), view (a_box q a)=v_box q a.
Parameter context_box : forall (q:usage) (a:(tm->tm)), Body a -> Body (fun u=>a_box q (a u)).
Parameter view_Let : forall (a:tm) (b:(tm->tm)), Body b -> exists g, view (a_Let a b)=v_Let a g /\ forall u,g u=b u.
Parameter valid_Let : forall t (a:tm) (b:(tm->tm)), view t=v_Let a b -> Body b.
Parameter context_Let : forall (a:(tm->tm)) (b:(tm->tm)), Body a -> Body b -> Body (fun u=>a_Let (a u) b).
Parameter view_Sum : forall (A1:tm) (A2:tm), view (a_Sum A1 A2)=v_Sum A1 A2.
Parameter context_Sum : forall (A1:(tm->tm)) (A2:(tm->tm)), Body A1 -> Body A2 -> Body (fun u=>a_Sum (A1 u) (A2 u)).
Parameter view_Inj1 : forall (a:tm), view (a_Inj1 a)=v_Inj1 a.
Parameter context_Inj1 : forall (a:(tm->tm)), Body a -> Body (fun u=>a_Inj1 (a u)).
Parameter view_Inj2 : forall (a:tm), view (a_Inj2 a)=v_Inj2 a.
Parameter context_Inj2 : forall (a:(tm->tm)), Body a -> Body (fun u=>a_Inj2 (a u)).
Parameter view_Case : forall (q:usage) (a:tm) (b1:tm) (b2:tm) (B:tm), view (a_Case q a b1 b2 B)=v_Case q a b1 b2 B.
Parameter context_Case : forall (q:usage) (a:(tm->tm)) (b1:(tm->tm)) (b2:(tm->tm)) (B:(tm->tm)), Body a -> Body b1 -> Body b2 -> Body B -> Body (fun u=>a_Case q (a u) (b1 u) (b2 u) (B u)).
Parameter view_Sigma : forall (q:usage) (A:tm) (B:(tm->tm)), Body B -> exists g, view (a_Sigma q A B)=v_Sigma q A g /\ forall u,g u=B u.
Parameter valid_Sigma : forall t (q:usage) (A:tm) (B:(tm->tm)), view t=v_Sigma q A B -> Body B.
Parameter context_Sigma : forall (q:usage) (A:(tm->tm)) (B:(tm->tm)), Body A -> Body B -> Body (fun u=>a_Sigma q (A u) B).
Parameter view_Tensor : forall (a:tm) (b:tm), view (a_Tensor a b)=v_Tensor a b.
Parameter context_Tensor : forall (a:(tm->tm)) (b:(tm->tm)), Body a -> Body b -> Body (fun u=>a_Tensor (a u) (b u)).
Parameter view_Spread : forall (a:tm) (b:(tm->tm)) (B:tm), Body b -> exists g, view (a_Spread a b B)=v_Spread a g B /\ forall u,g u=b u.
Parameter valid_Spread : forall t (a:tm) (b:(tm->tm)) (B:tm), view t=v_Spread a b B -> Body b.
Parameter context_Spread : forall (a:(tm->tm)) (b:(tm->tm)) (B:(tm->tm)), Body a -> Body b -> Body B -> Body (fun u=>a_Spread (a u) b (B u)).
Parameter replace : atom -> tm -> tm -> tm.
Parameter body_template : forall f, Body f <-> exists x t, forall u,f u=replace x u t.
Parameter fresh_eta : forall f g, Body f -> Body g -> exists L:atoms,
 forall x, ~ AtomSetImpl.In x L -> f (a_Var_f x)=g (a_Var_f x) -> forall u,f u=g u.
Parameter body_head : forall f, Body f -> (forall u,f u=u) \/ (forall u v,head (view (f u))=head (view (f v))).
Parameter fv_view : forall t, fv_tm_tm t = match view t with
| v_TyUnit  => empty
| v_TmUnit  => empty
| v_letunitB a b B => (union (union (union empty (fv_tm_tm a)) (fv_tm_tm b)) (fv_tm_tm B))
| v_Pi q A B => (union (union empty (fv_tm_tm A)) (fv_tm_tm (B a_TyUnit)))
| v_Lam q A a => (union (union empty (fv_tm_tm A)) (fv_tm_tm (a a_TyUnit)))
| v_App a b => (union (union empty (fv_tm_tm a)) (fv_tm_tm b))
| v_Box q A => (union empty (fv_tm_tm A))
| v_LetBoxB a b B => (union (union (union empty (fv_tm_tm a)) (fv_tm_tm (b a_TyUnit))) (fv_tm_tm B))
| v_Type  => empty
| v_Var_b i => empty
| v_Var_f x => singleton x
| v_box q a => (union empty (fv_tm_tm a))
| v_Let a b => (union (union empty (fv_tm_tm a)) (fv_tm_tm (b a_TyUnit)))
| v_Sum A1 A2 => (union (union empty (fv_tm_tm A1)) (fv_tm_tm A2))
| v_Inj1 a => (union empty (fv_tm_tm a))
| v_Inj2 a => (union empty (fv_tm_tm a))
| v_Case q a b1 b2 B => (union (union (union (union empty (fv_tm_tm a)) (fv_tm_tm b1)) (fv_tm_tm b2)) (fv_tm_tm B))
| v_Sigma q A B => (union (union empty (fv_tm_tm A)) (fv_tm_tm (B a_TyUnit)))
| v_Tensor a b => (union (union empty (fv_tm_tm a)) (fv_tm_tm b))
| v_Spread a b B => (union (union (union empty (fv_tm_tm a)) (fv_tm_tm (b a_TyUnit))) (fv_tm_tm B))
end.
Parameter replace_TyUnit : forall y u , replace y u (a_TyUnit ) = a_TyUnit .
Parameter replace_TmUnit : forall y u , replace y u (a_TmUnit ) = a_TmUnit .
Parameter replace_letunitB : forall y u (a:tm) (b:tm) (B:tm), replace y u (a_letunitB a b B) = a_letunitB (replace y u a) (replace y u b) (replace y u B).
Parameter replace_App : forall y u (a:tm) (b:tm), replace y u (a_App a b) = a_App (replace y u a) (replace y u b).
Parameter replace_Box : forall y u (q:usage) (A:tm), replace y u (a_Box q A) = a_Box q (replace y u A).
Parameter replace_Type : forall y u , replace y u (a_Type ) = a_Type .
Parameter replace_Var_f : forall y u (x:atom), replace y u (a_Var_f x) = if Atom.eq_dec x y then u else a_Var_f x.
Parameter replace_box : forall y u (q:usage) (a:tm), replace y u (a_box q a) = a_box q (replace y u a).
Parameter replace_Sum : forall y u (A1:tm) (A2:tm), replace y u (a_Sum A1 A2) = a_Sum (replace y u A1) (replace y u A2).
Parameter replace_Inj1 : forall y u (a:tm), replace y u (a_Inj1 a) = a_Inj1 (replace y u a).
Parameter replace_Inj2 : forall y u (a:tm), replace y u (a_Inj2 a) = a_Inj2 (replace y u a).
Parameter replace_Case : forall y u (q:usage) (a:tm) (b1:tm) (b2:tm) (B:tm), replace y u (a_Case q a b1 b2 B) = a_Case q (replace y u a) (replace y u b1) (replace y u b2) (replace y u B).
Parameter replace_Tensor : forall y u (a:tm) (b:tm), replace y u (a_Tensor a b) = a_Tensor (replace y u a) (replace y u b).
End HOAS.
Module Export Syntax : HOAS.
Inductive raw : Set :=
| r_TyUnit  : raw
| r_TmUnit  : raw
| r_letunitB (a:raw) (b:raw) (B:raw) : raw
| r_Pi (q:usage) (A:raw) (B:raw) : raw
| r_Lam (q:usage) (A:raw) (a:raw) : raw
| r_App (a:raw) (b:raw) : raw
| r_Box (q:usage) (A:raw) : raw
| r_LetBoxB (a:raw) (b:raw) (B:raw) : raw
| r_Type  : raw
| r_Var_b (i:nat) : raw
| r_Var_f (x:atom) : raw
| r_box (q:usage) (a:raw) : raw
| r_Let (a:raw) (b:raw) : raw
| r_Sum (A1:raw) (A2:raw) : raw
| r_Inj1 (a:raw) : raw
| r_Inj2 (a:raw) : raw
| r_Case (q:usage) (a:raw) (b1:raw) (b2:raw) (B:raw) : raw
| r_Sigma (q:usage) (A:raw) (B:raw) : raw
| r_Tensor (a:raw) (b:raw) : raw
| r_Spread (a:raw) (b:raw) (B:raw) : raw.
Fixpoint opening (k:nat) (u:raw) (e:raw) : raw := match e with
| r_TyUnit  => r_TyUnit 
| r_TmUnit  => r_TmUnit 
| r_letunitB a b B => r_letunitB (opening k u a) (opening k u b) (opening k u B)
| r_Pi q A B => r_Pi q (opening k u A) (opening (S k) u B)
| r_Lam q A a => r_Lam q (opening k u A) (opening (S k) u a)
| r_App a b => r_App (opening k u a) (opening k u b)
| r_Box q A => r_Box q (opening k u A)
| r_LetBoxB a b B => r_LetBoxB (opening k u a) (opening (S k) u b) (opening k u B)
| r_Type  => r_Type 
| r_Var_b i => if Nat.ltb i k then r_Var_b i else if Nat.eqb i k then u else r_Var_b (Nat.pred i)
| r_Var_f x => r_Var_f x
| r_box q a => r_box q (opening k u a)
| r_Let a b => r_Let (opening k u a) (opening (S k) u b)
| r_Sum A1 A2 => r_Sum (opening k u A1) (opening k u A2)
| r_Inj1 a => r_Inj1 (opening k u a)
| r_Inj2 a => r_Inj2 (opening k u a)
| r_Case q a b1 b2 B => r_Case q (opening k u a) (opening k u b1) (opening k u b2) (opening k u B)
| r_Sigma q A B => r_Sigma q (opening k u A) (opening (S k) u B)
| r_Tensor a b => r_Tensor (opening k u a) (opening k u b)
| r_Spread a b B => r_Spread (opening k u a) (opening (S k) u b) (opening k u B)
end.
Fixpoint closing (k:nat) (y:atom) (e:raw) : raw := match e with
| r_TyUnit  => r_TyUnit 
| r_TmUnit  => r_TmUnit 
| r_letunitB a b B => r_letunitB (closing k y a) (closing k y b) (closing k y B)
| r_Pi q A B => r_Pi q (closing k y A) (closing (S k) y B)
| r_Lam q A a => r_Lam q (closing k y A) (closing (S k) y a)
| r_App a b => r_App (closing k y a) (closing k y b)
| r_Box q A => r_Box q (closing k y A)
| r_LetBoxB a b B => r_LetBoxB (closing k y a) (closing (S k) y b) (closing k y B)
| r_Type  => r_Type 
| r_Var_b i => r_Var_b (if Nat.ltb i k then i else S i)
| r_Var_f x => if Atom.eq_dec x y then r_Var_b k else r_Var_f x
| r_box q a => r_box q (closing k y a)
| r_Let a b => r_Let (closing k y a) (closing (S k) y b)
| r_Sum A1 A2 => r_Sum (closing k y A1) (closing k y A2)
| r_Inj1 a => r_Inj1 (closing k y a)
| r_Inj2 a => r_Inj2 (closing k y a)
| r_Case q a b1 b2 B => r_Case q (closing k y a) (closing k y b1) (closing k y b2) (closing k y B)
| r_Sigma q A B => r_Sigma q (closing k y A) (closing (S k) y B)
| r_Tensor a b => r_Tensor (closing k y a) (closing k y b)
| r_Spread a b B => r_Spread (closing k y a) (closing (S k) y b) (closing k y B)
end.
Fixpoint weaken (k:nat)  (e:raw) : raw := match e with
| r_TyUnit  => r_TyUnit 
| r_TmUnit  => r_TmUnit 
| r_letunitB a b B => r_letunitB (weaken k  a) (weaken k  b) (weaken k  B)
| r_Pi q A B => r_Pi q (weaken k  A) (weaken (S k)  B)
| r_Lam q A a => r_Lam q (weaken k  A) (weaken (S k)  a)
| r_App a b => r_App (weaken k  a) (weaken k  b)
| r_Box q A => r_Box q (weaken k  A)
| r_LetBoxB a b B => r_LetBoxB (weaken k  a) (weaken (S k)  b) (weaken k  B)
| r_Type  => r_Type 
| r_Var_b i => r_Var_b (if Nat.ltb i k then i else S i)
| r_Var_f x => r_Var_f x
| r_box q a => r_box q (weaken k  a)
| r_Let a b => r_Let (weaken k  a) (weaken (S k)  b)
| r_Sum A1 A2 => r_Sum (weaken k  A1) (weaken k  A2)
| r_Inj1 a => r_Inj1 (weaken k  a)
| r_Inj2 a => r_Inj2 (weaken k  a)
| r_Case q a b1 b2 B => r_Case q (weaken k  a) (weaken k  b1) (weaken k  b2) (weaken k  B)
| r_Sigma q A B => r_Sigma q (weaken k  A) (weaken (S k)  B)
| r_Tensor a b => r_Tensor (weaken k  a) (weaken k  b)
| r_Spread a b B => r_Spread (weaken k  a) (weaken (S k)  b) (weaken k  B)
end.
Fixpoint fv (e:raw) : atoms := match e with
| r_TyUnit  => empty
| r_TmUnit  => empty
| r_letunitB a b B => (union (union (union empty (fv a)) (fv b)) (fv B))
| r_Pi q A B => (union (union empty (fv A)) (fv B))
| r_Lam q A a => (union (union empty (fv A)) (fv a))
| r_App a b => (union (union empty (fv a)) (fv b))
| r_Box q A => (union empty (fv A))
| r_LetBoxB a b B => (union (union (union empty (fv a)) (fv b)) (fv B))
| r_Type  => empty
| r_Var_b i => empty
| r_Var_f x => singleton x
| r_box q a => (union empty (fv a))
| r_Let a b => (union (union empty (fv a)) (fv b))
| r_Sum A1 A2 => (union (union empty (fv A1)) (fv A2))
| r_Inj1 a => (union empty (fv a))
| r_Inj2 a => (union empty (fv a))
| r_Case q a b1 b2 B => (union (union (union (union empty (fv a)) (fv b1)) (fv b2)) (fv B))
| r_Sigma q A B => (union (union empty (fv A)) (fv B))
| r_Tensor a b => (union (union empty (fv a)) (fv b))
| r_Spread a b B => (union (union (union empty (fv a)) (fv b)) (fv B))
end.
Fixpoint depth (e:raw) : nat := match e with
| r_TyUnit  => S (0)
| r_TmUnit  => S (0)
| r_letunitB a b B => S ((depth a) + (depth b) + (depth B))
| r_Pi q A B => S ((depth A) + (depth B))
| r_Lam q A a => S ((depth A) + (depth a))
| r_App a b => S ((depth a) + (depth b))
| r_Box q A => S ((depth A))
| r_LetBoxB a b B => S ((depth a) + (depth b) + (depth B))
| r_Type  => S (0)
| r_Var_b i => S (0)
| r_Var_f x => S (0)
| r_box q a => S ((depth a))
| r_Let a b => S ((depth a) + (depth b))
| r_Sum A1 A2 => S ((depth A1) + (depth A2))
| r_Inj1 a => S ((depth a))
| r_Inj2 a => S ((depth a))
| r_Case q a b1 b2 B => S ((depth a) + (depth b1) + (depth b2) + (depth B))
| r_Sigma q A B => S ((depth A) + (depth B))
| r_Tensor a b => S ((depth a) + (depth b))
| r_Spread a b B => S ((depth a) + (depth b) + (depth B))
end.
Definition tm := raw.
Definition fv_tm_tm := fv.
Definition size := depth.
Definition inst b := fun u=>opening 0 u b.
Definition Body (f:tm->tm) := exists b, forall u, f u=inst b u.
Definition quote_body (f:tm->tm) :=
  let x := proj1_sig (atom_fresh (fv (f r_TyUnit))) in closing 0 x (f (r_Var_f x)).

Definition a_TyUnit := r_TyUnit.
Definition a_TmUnit := r_TmUnit.
Definition a_letunitB := r_letunitB.
Definition a_Pi (q:usage) (A:tm) (B:(tm->tm)) := r_Pi q A (quote_body B).
Definition a_Lam (q:usage) (A:tm) (a:(tm->tm)) := r_Lam q A (quote_body a).
Definition a_App := r_App.
Definition a_Box := r_Box.
Definition a_LetBoxB (a:tm) (b:(tm->tm)) (B:tm) := r_LetBoxB a (quote_body b) B.
Definition a_Type := r_Type.
Definition a_Var_b := r_Var_b.
Definition a_Var_f := r_Var_f.
Definition a_box := r_box.
Definition a_Let (a:tm) (b:(tm->tm)) := r_Let a (quote_body b).
Definition a_Sum := r_Sum.
Definition a_Inj1 := r_Inj1.
Definition a_Inj2 := r_Inj2.
Definition a_Case := r_Case.
Definition a_Sigma (q:usage) (A:tm) (B:(tm->tm)) := r_Sigma q A (quote_body B).
Definition a_Tensor := r_Tensor.
Definition a_Spread (a:tm) (b:(tm->tm)) (B:tm) := r_Spread a (quote_body b) B.
Definition view (t:tm) : shape tm := match t with
| r_TyUnit  => v_TyUnit 
| r_TmUnit  => v_TmUnit 
| r_letunitB a b B => v_letunitB a b B
| r_Pi q A B => v_Pi q A (inst B)
| r_Lam q A a => v_Lam q A (inst a)
| r_App a b => v_App a b
| r_Box q A => v_Box q A
| r_LetBoxB a b B => v_LetBoxB a (inst b) B
| r_Type  => v_Type 
| r_Var_b i => v_Var_b i
| r_Var_f x => v_Var_f x
| r_box q a => v_box q a
| r_Let a b => v_Let a (inst b)
| r_Sum A1 A2 => v_Sum A1 A2
| r_Inj1 a => v_Inj1 a
| r_Inj2 a => v_Inj2 a
| r_Case q a b1 b2 B => v_Case q a b1 b2 B
| r_Sigma q A B => v_Sigma q A (inst B)
| r_Tensor a b => v_Tensor a b
| r_Spread a b B => v_Spread a (inst b) B
end.
Definition pack (v:shape tm) := match v with
| v_TyUnit  => a_TyUnit 
| v_TmUnit  => a_TmUnit 
| v_letunitB a b B => a_letunitB a b B
| v_Pi q A B => a_Pi q A B
| v_Lam q A a => a_Lam q A a
| v_App a b => a_App a b
| v_Box q A => a_Box q A
| v_LetBoxB a b B => a_LetBoxB a b B
| v_Type  => a_Type 
| v_Var_b i => a_Var_b i
| v_Var_f x => a_Var_f x
| v_box q a => a_box q a
| v_Let a b => a_Let a b
| v_Sum A1 A2 => a_Sum A1 A2
| v_Inj1 a => a_Inj1 a
| v_Inj2 a => a_Inj2 a
| v_Case q a b1 b2 B => a_Case q a b1 b2 B
| v_Sigma q A B => a_Sigma q A B
| v_Tensor a b => a_Tensor a b
| v_Spread a b B => a_Spread a b B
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
Proof. destruct t; simpl; unfold a_Pi,a_Lam,a_LetBoxB,a_Let,a_Sigma,a_Spread; try rewrite quote_inst; reflexivity. Qed.

Lemma view_smaller t : match view t with
| v_TyUnit  => True
| v_TmUnit  => True
| v_letunitB a b B => size a < size t /\ size b < size t /\ size B < size t
| v_Pi q A B => size A < size t /\ (forall x, size (B (a_Var_f x)) < size t)
| v_Lam q A a => size A < size t /\ (forall x, size (a (a_Var_f x)) < size t)
| v_App a b => size a < size t /\ size b < size t
| v_Box q A => size A < size t
| v_LetBoxB a b B => size a < size t /\ (forall x, size (b (a_Var_f x)) < size t) /\ size B < size t
| v_Type  => True
| v_Var_b i => True
| v_Var_f x => True
| v_box q a => size a < size t
| v_Let a b => size a < size t /\ (forall x, size (b (a_Var_f x)) < size t)
| v_Sum A1 A2 => size A1 < size t /\ size A2 < size t
| v_Inj1 a => size a < size t
| v_Inj2 a => size a < size t
| v_Case q a b1 b2 B => size a < size t /\ size b1 < size t /\ size b2 < size t /\ size B < size t
| v_Sigma q A B => size A < size t /\ (forall x, size (B (a_Var_f x)) < size t)
| v_Tensor a b => size a < size t /\ size b < size t
| v_Spread a b B => size a < size t /\ (forall x, size (b (a_Var_f x)) < size t) /\ size B < size t
end.
Proof. destruct t; simpl; unfold size, inst, a_Var_f; repeat split; intros; try rewrite depth_open; lia. Qed.
Lemma body_id : Body (fun u=>u).
Proof. exists (r_Var_b 0); reflexivity. Qed.
Lemma body_const t : Body (fun _=>t).
Proof. exists (weaken 0 t); intro; symmetry; apply open_weaken. Qed.

Lemma view_TyUnit : view (a_TyUnit )=v_TyUnit .
Proof. intros; reflexivity. Qed.
Lemma view_TmUnit : view (a_TmUnit )=v_TmUnit .
Proof. intros; reflexivity. Qed.
Lemma view_letunitB : forall (a:tm) (b:tm) (B:tm), view (a_letunitB a b B)=v_letunitB a b B.
Proof. intros; reflexivity. Qed.
Lemma context_letunitB : forall (a:(tm->tm)) (b:(tm->tm)) (B:(tm->tm)), Body a -> Body b -> Body B -> Body (fun u=>a_letunitB (a u) (b u) (B u)).
Proof. intros a b B [wa Ha] [wb Hb] [wB HB]. exists (r_letunitB wa wb wB). intro u; rewrite Ha; rewrite Hb; rewrite HB; reflexivity. Qed.
Lemma view_Pi : forall (q:usage) (A:tm) (B:(tm->tm)), Body B -> exists g, view (a_Pi q A B)=v_Pi q A g /\ forall u,g u=B u.
Proof. intros q A B [w Hw]. exists (inst w); split; [|intro; symmetry; apply Hw]. unfold a_Pi; rewrite (quote_ext B (inst w) Hw); rewrite quote_inst; reflexivity. Qed.
Lemma valid_Pi : forall t (q:usage) (A:tm) (B:(tm->tm)), view t=v_Pi q A B -> Body B.
Proof. intros t; destruct t; intros; simpl in *; try discriminate; match goal with H : _ = _ |- _ => inversion H; subst end; eexists; reflexivity. Qed.
Lemma context_Pi : forall (q:usage) (A:(tm->tm)) (B:(tm->tm)), Body A -> Body B -> Body (fun u=>a_Pi q (A u) B).
Proof. intros q A B [wA HA] G. exists (r_Pi q wA (weaken 1 (quote_body B))). intro u; unfold a_Pi, inst; simpl; rewrite open_weaken; rewrite HA; reflexivity. Qed.
Lemma view_Lam : forall (q:usage) (A:tm) (a:(tm->tm)), Body a -> exists g, view (a_Lam q A a)=v_Lam q A g /\ forall u,g u=a u.
Proof. intros q A a [w Hw]. exists (inst w); split; [|intro; symmetry; apply Hw]. unfold a_Lam; rewrite (quote_ext a (inst w) Hw); rewrite quote_inst; reflexivity. Qed.
Lemma valid_Lam : forall t (q:usage) (A:tm) (a:(tm->tm)), view t=v_Lam q A a -> Body a.
Proof. intros t; destruct t; intros; simpl in *; try discriminate; match goal with H : _ = _ |- _ => inversion H; subst end; eexists; reflexivity. Qed.
Lemma context_Lam : forall (q:usage) (A:(tm->tm)) (a:(tm->tm)), Body A -> Body a -> Body (fun u=>a_Lam q (A u) a).
Proof. intros q A a [wA HA] G. exists (r_Lam q wA (weaken 1 (quote_body a))). intro u; unfold a_Lam, inst; simpl; rewrite open_weaken; rewrite HA; reflexivity. Qed.
Lemma view_App : forall (a:tm) (b:tm), view (a_App a b)=v_App a b.
Proof. intros; reflexivity. Qed.
Lemma context_App : forall (a:(tm->tm)) (b:(tm->tm)), Body a -> Body b -> Body (fun u=>a_App (a u) (b u)).
Proof. intros a b [wa Ha] [wb Hb]. exists (r_App wa wb). intro u; rewrite Ha; rewrite Hb; reflexivity. Qed.
Lemma view_Box : forall (q:usage) (A:tm), view (a_Box q A)=v_Box q A.
Proof. intros; reflexivity. Qed.
Lemma context_Box : forall (q:usage) (A:(tm->tm)), Body A -> Body (fun u=>a_Box q (A u)).
Proof. intros q A [wA HA]. exists (r_Box q wA). intro u; rewrite HA; reflexivity. Qed.
Lemma view_LetBoxB : forall (a:tm) (b:(tm->tm)) (B:tm), Body b -> exists g, view (a_LetBoxB a b B)=v_LetBoxB a g B /\ forall u,g u=b u.
Proof. intros a b B [w Hw]. exists (inst w); split; [|intro; symmetry; apply Hw]. unfold a_LetBoxB; rewrite (quote_ext b (inst w) Hw); rewrite quote_inst; reflexivity. Qed.
Lemma valid_LetBoxB : forall t (a:tm) (b:(tm->tm)) (B:tm), view t=v_LetBoxB a b B -> Body b.
Proof. intros t; destruct t; intros; simpl in *; try discriminate; match goal with H : _ = _ |- _ => inversion H; subst end; eexists; reflexivity. Qed.
Lemma context_LetBoxB : forall (a:(tm->tm)) (b:(tm->tm)) (B:(tm->tm)), Body a -> Body b -> Body B -> Body (fun u=>a_LetBoxB (a u) b (B u)).
Proof. intros a b B [wa Ha] G [wB HB]. exists (r_LetBoxB wa (weaken 1 (quote_body b)) wB). intro u; unfold a_LetBoxB, inst; simpl; rewrite open_weaken; rewrite Ha; rewrite HB; reflexivity. Qed.
Lemma view_Type : view (a_Type )=v_Type .
Proof. intros; reflexivity. Qed.
Lemma view_Var_b : forall (i:nat), view (a_Var_b i)=v_Var_b i.
Proof. intros; reflexivity. Qed.
Lemma view_Var_f : forall (x:atom), view (a_Var_f x)=v_Var_f x.
Proof. intros; reflexivity. Qed.
Lemma view_box : forall (q:usage) (a:tm), view (a_box q a)=v_box q a.
Proof. intros; reflexivity. Qed.
Lemma context_box : forall (q:usage) (a:(tm->tm)), Body a -> Body (fun u=>a_box q (a u)).
Proof. intros q a [wa Ha]. exists (r_box q wa). intro u; rewrite Ha; reflexivity. Qed.
Lemma view_Let : forall (a:tm) (b:(tm->tm)), Body b -> exists g, view (a_Let a b)=v_Let a g /\ forall u,g u=b u.
Proof. intros a b [w Hw]. exists (inst w); split; [|intro; symmetry; apply Hw]. unfold a_Let; rewrite (quote_ext b (inst w) Hw); rewrite quote_inst; reflexivity. Qed.
Lemma valid_Let : forall t (a:tm) (b:(tm->tm)), view t=v_Let a b -> Body b.
Proof. intros t; destruct t; intros; simpl in *; try discriminate; match goal with H : _ = _ |- _ => inversion H; subst end; eexists; reflexivity. Qed.
Lemma context_Let : forall (a:(tm->tm)) (b:(tm->tm)), Body a -> Body b -> Body (fun u=>a_Let (a u) b).
Proof. intros a b [wa Ha] G. exists (r_Let wa (weaken 1 (quote_body b))). intro u; unfold a_Let, inst; simpl; rewrite open_weaken; rewrite Ha; reflexivity. Qed.
Lemma view_Sum : forall (A1:tm) (A2:tm), view (a_Sum A1 A2)=v_Sum A1 A2.
Proof. intros; reflexivity. Qed.
Lemma context_Sum : forall (A1:(tm->tm)) (A2:(tm->tm)), Body A1 -> Body A2 -> Body (fun u=>a_Sum (A1 u) (A2 u)).
Proof. intros A1 A2 [wA1 HA1] [wA2 HA2]. exists (r_Sum wA1 wA2). intro u; rewrite HA1; rewrite HA2; reflexivity. Qed.
Lemma view_Inj1 : forall (a:tm), view (a_Inj1 a)=v_Inj1 a.
Proof. intros; reflexivity. Qed.
Lemma context_Inj1 : forall (a:(tm->tm)), Body a -> Body (fun u=>a_Inj1 (a u)).
Proof. intros a [wa Ha]. exists (r_Inj1 wa). intro u; rewrite Ha; reflexivity. Qed.
Lemma view_Inj2 : forall (a:tm), view (a_Inj2 a)=v_Inj2 a.
Proof. intros; reflexivity. Qed.
Lemma context_Inj2 : forall (a:(tm->tm)), Body a -> Body (fun u=>a_Inj2 (a u)).
Proof. intros a [wa Ha]. exists (r_Inj2 wa). intro u; rewrite Ha; reflexivity. Qed.
Lemma view_Case : forall (q:usage) (a:tm) (b1:tm) (b2:tm) (B:tm), view (a_Case q a b1 b2 B)=v_Case q a b1 b2 B.
Proof. intros; reflexivity. Qed.
Lemma context_Case : forall (q:usage) (a:(tm->tm)) (b1:(tm->tm)) (b2:(tm->tm)) (B:(tm->tm)), Body a -> Body b1 -> Body b2 -> Body B -> Body (fun u=>a_Case q (a u) (b1 u) (b2 u) (B u)).
Proof. intros q a b1 b2 B [wa Ha] [wb1 Hb1] [wb2 Hb2] [wB HB]. exists (r_Case q wa wb1 wb2 wB). intro u; rewrite Ha; rewrite Hb1; rewrite Hb2; rewrite HB; reflexivity. Qed.
Lemma view_Sigma : forall (q:usage) (A:tm) (B:(tm->tm)), Body B -> exists g, view (a_Sigma q A B)=v_Sigma q A g /\ forall u,g u=B u.
Proof. intros q A B [w Hw]. exists (inst w); split; [|intro; symmetry; apply Hw]. unfold a_Sigma; rewrite (quote_ext B (inst w) Hw); rewrite quote_inst; reflexivity. Qed.
Lemma valid_Sigma : forall t (q:usage) (A:tm) (B:(tm->tm)), view t=v_Sigma q A B -> Body B.
Proof. intros t; destruct t; intros; simpl in *; try discriminate; match goal with H : _ = _ |- _ => inversion H; subst end; eexists; reflexivity. Qed.
Lemma context_Sigma : forall (q:usage) (A:(tm->tm)) (B:(tm->tm)), Body A -> Body B -> Body (fun u=>a_Sigma q (A u) B).
Proof. intros q A B [wA HA] G. exists (r_Sigma q wA (weaken 1 (quote_body B))). intro u; unfold a_Sigma, inst; simpl; rewrite open_weaken; rewrite HA; reflexivity. Qed.
Lemma view_Tensor : forall (a:tm) (b:tm), view (a_Tensor a b)=v_Tensor a b.
Proof. intros; reflexivity. Qed.
Lemma context_Tensor : forall (a:(tm->tm)) (b:(tm->tm)), Body a -> Body b -> Body (fun u=>a_Tensor (a u) (b u)).
Proof. intros a b [wa Ha] [wb Hb]. exists (r_Tensor wa wb). intro u; rewrite Ha; rewrite Hb; reflexivity. Qed.
Lemma view_Spread : forall (a:tm) (b:(tm->tm)) (B:tm), Body b -> exists g, view (a_Spread a b B)=v_Spread a g B /\ forall u,g u=b u.
Proof. intros a b B [w Hw]. exists (inst w); split; [|intro; symmetry; apply Hw]. unfold a_Spread; rewrite (quote_ext b (inst w) Hw); rewrite quote_inst; reflexivity. Qed.
Lemma valid_Spread : forall t (a:tm) (b:(tm->tm)) (B:tm), view t=v_Spread a b B -> Body b.
Proof. intros t; destruct t; intros; simpl in *; try discriminate; match goal with H : _ = _ |- _ => inversion H; subst end; eexists; reflexivity. Qed.
Lemma context_Spread : forall (a:(tm->tm)) (b:(tm->tm)) (B:(tm->tm)), Body a -> Body b -> Body B -> Body (fun u=>a_Spread (a u) b (B u)).
Proof. intros a b B [wa Ha] G [wB HB]. exists (r_Spread wa (weaken 1 (quote_body b)) wB). intro u; unfold a_Spread, inst; simpl; rewrite open_weaken; rewrite Ha; rewrite HB; reflexivity. Qed.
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

Lemma fv_view : forall t, fv_tm_tm t = match view t with
| v_TyUnit  => empty
| v_TmUnit  => empty
| v_letunitB a b B => (union (union (union empty (fv_tm_tm a)) (fv_tm_tm b)) (fv_tm_tm B))
| v_Pi q A B => (union (union empty (fv_tm_tm A)) (fv_tm_tm (B a_TyUnit)))
| v_Lam q A a => (union (union empty (fv_tm_tm A)) (fv_tm_tm (a a_TyUnit)))
| v_App a b => (union (union empty (fv_tm_tm a)) (fv_tm_tm b))
| v_Box q A => (union empty (fv_tm_tm A))
| v_LetBoxB a b B => (union (union (union empty (fv_tm_tm a)) (fv_tm_tm (b a_TyUnit))) (fv_tm_tm B))
| v_Type  => empty
| v_Var_b i => empty
| v_Var_f x => singleton x
| v_box q a => (union empty (fv_tm_tm a))
| v_Let a b => (union (union empty (fv_tm_tm a)) (fv_tm_tm (b a_TyUnit)))
| v_Sum A1 A2 => (union (union empty (fv_tm_tm A1)) (fv_tm_tm A2))
| v_Inj1 a => (union empty (fv_tm_tm a))
| v_Inj2 a => (union empty (fv_tm_tm a))
| v_Case q a b1 b2 B => (union (union (union (union empty (fv_tm_tm a)) (fv_tm_tm b1)) (fv_tm_tm b2)) (fv_tm_tm B))
| v_Sigma q A B => (union (union empty (fv_tm_tm A)) (fv_tm_tm (B a_TyUnit)))
| v_Tensor a b => (union (union empty (fv_tm_tm a)) (fv_tm_tm b))
| v_Spread a b B => (union (union (union empty (fv_tm_tm a)) (fv_tm_tm (b a_TyUnit))) (fv_tm_tm B))
end.
Proof. intro t; destruct t; simpl; unfold fv_tm_tm, inst, a_TyUnit; try rewrite fv_unit; reflexivity. Qed.
Lemma replace_TyUnit : forall y u , replace y u (a_TyUnit ) = a_TyUnit .
Proof. intros; reflexivity. Qed.
Lemma replace_TmUnit : forall y u , replace y u (a_TmUnit ) = a_TmUnit .
Proof. intros; reflexivity. Qed.
Lemma replace_letunitB : forall y u (a:tm) (b:tm) (B:tm), replace y u (a_letunitB a b B) = a_letunitB (replace y u a) (replace y u b) (replace y u B).
Proof. intros; reflexivity. Qed.
Lemma replace_App : forall y u (a:tm) (b:tm), replace y u (a_App a b) = a_App (replace y u a) (replace y u b).
Proof. intros; reflexivity. Qed.
Lemma replace_Box : forall y u (q:usage) (A:tm), replace y u (a_Box q A) = a_Box q (replace y u A).
Proof. intros; reflexivity. Qed.
Lemma replace_Type : forall y u , replace y u (a_Type ) = a_Type .
Proof. intros; reflexivity. Qed.
Lemma replace_Var_f : forall y u (x:atom), replace y u (a_Var_f x) = if Atom.eq_dec x y then u else a_Var_f x.
Proof. intros; unfold replace,a_Var_f; simpl; destruct (Atom.eq_dec x y); reflexivity. Qed.
Lemma replace_box : forall y u (q:usage) (a:tm), replace y u (a_box q a) = a_box q (replace y u a).
Proof. intros; reflexivity. Qed.
Lemma replace_Sum : forall y u (A1:tm) (A2:tm), replace y u (a_Sum A1 A2) = a_Sum (replace y u A1) (replace y u A2).
Proof. intros; reflexivity. Qed.
Lemma replace_Inj1 : forall y u (a:tm), replace y u (a_Inj1 a) = a_Inj1 (replace y u a).
Proof. intros; reflexivity. Qed.
Lemma replace_Inj2 : forall y u (a:tm), replace y u (a_Inj2 a) = a_Inj2 (replace y u a).
Proof. intros; reflexivity. Qed.
Lemma replace_Case : forall y u (q:usage) (a:tm) (b1:tm) (b2:tm) (B:tm), replace y u (a_Case q a b1 b2 B) = a_Case q (replace y u a) (replace y u b1) (replace y u b2) (replace y u B).
Proof. intros; reflexivity. Qed.
Lemma replace_Tensor : forall y u (a:tm) (b:tm), replace y u (a_Tensor a b) = a_Tensor (replace y u a) (replace y u b).
Proof. intros; reflexivity. Qed.
End Syntax.
