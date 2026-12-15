From oadt Require Import lang_oadt.base.
From Stdlib Require Import Strings.String Strings.Ascii Lia PeanoNat.
Inductive shape (E B:Set) :=
 | v_EBVar (i:nat)
 | v_EFVar (x:atom)
 | v_EGVar (x:atom)
 | v_EUnitT
 | v_EBool (l:bool)
 | v_EProd (a:E) (b:E)
 | v_ESum (l:bool) (a:E) (b:E)
 | v_EPi (l:bool) (a:E) (b:B)
 | v_EUnitV
 | v_ELit (l:bool)
 | v_EAbs (l:bool) (a:E) (b:B)
 | v_EApp (a:E) (b:E)
 | v_ELet (a:E) (b:B)
 | v_EIte (l:bool) (a:E) (b:E) (c:E)
 | v_EPair (a:E) (b:E)
 | v_EProj (l:bool) (a:E)
 | v_EInj (l:bool) (h:bool) (a:E) (b:E)
 | v_ECase (l:bool) (a:E) (b:B) (c:B)
 | v_EFold (x:atom) (a:E)
 | v_EUnfold (x:atom) (a:E)
 | v_ESec (a:E)
 | v_ETape (a:E)
 | v_EMux (a:E) (b:E) (c:E)
 | v_EBoxedLit (l:bool)
 | v_EBoxedInj (l:bool) (a:E) (b:E).
Arguments v_EBVar {E B}.
Arguments v_EFVar {E B}.
Arguments v_EGVar {E B}.
Arguments v_EUnitT {E B}.
Arguments v_EBool {E B}.
Arguments v_EProd {E B}.
Arguments v_ESum {E B}.
Arguments v_EPi {E B}.
Arguments v_EUnitV {E B}.
Arguments v_ELit {E B}.
Arguments v_EAbs {E B}.
Arguments v_EApp {E B}.
Arguments v_ELet {E B}.
Arguments v_EIte {E B}.
Arguments v_EPair {E B}.
Arguments v_EProj {E B}.
Arguments v_EInj {E B}.
Arguments v_ECase {E B}.
Arguments v_EFold {E B}.
Arguments v_EUnfold {E B}.
Arguments v_ESec {E B}.
Arguments v_ETape {E B}.
Arguments v_EMux {E B}.
Arguments v_EBoxedLit {E B}.
Arguments v_EBoxedInj {E B}.
Definition head {E B} (v:shape E B) := match v with
 | v_EBVar i => 0
 | v_EFVar x => 1
 | v_EGVar x => 2
 | v_EUnitT => 3
 | v_EBool l => 4
 | v_EProd a b => 5
 | v_ESum l a b => 6
 | v_EPi l a b => 7
 | v_EUnitV => 8
 | v_ELit l => 9
 | v_EAbs l a b => 10
 | v_EApp a b => 11
 | v_ELet a b => 12
 | v_EIte l a b c => 13
 | v_EPair a b => 14
 | v_EProj l a => 15
 | v_EInj l h a b => 16
 | v_ECase l a b c => 17
 | v_EFold x a => 18
 | v_EUnfold x a => 19
 | v_ESec a => 20
 | v_ETape a => 21
 | v_EMux a b c => 22
 | v_EBoxedLit l => 23
 | v_EBoxedInj l a b => 24
 end.
Module Type HigherOrder.
Parameter expr binder : Set.
Parameter view : expr -> shape expr binder.
Parameter run : binder -> expr -> expr.
Parameter bind : (expr -> expr) -> binder.
Parameter abstract_atom : atom -> expr -> binder.
Parameter under_atom : atom -> binder -> expr -> binder.
Parameter height : expr -> nat.
Parameter binder_height : binder -> nat.
Definition Body (f:expr->expr) := exists b,forall u,f u=run b u.
Parameter EBVar : nat -> expr.
Parameter EFVar : atom -> expr.
Parameter EGVar : atom -> expr.
Parameter EUnitT : expr.
Parameter EBool : bool -> expr.
Parameter EProd : expr -> expr -> expr.
Parameter ESum : bool -> expr -> expr -> expr.
Parameter EPi : bool -> expr -> binder -> expr.
Parameter EUnitV : expr.
Parameter ELit : bool -> expr.
Parameter EAbs : bool -> expr -> binder -> expr.
Parameter EApp : expr -> expr -> expr.
Parameter ELet : expr -> binder -> expr.
Parameter EIte : bool -> expr -> expr -> expr -> expr.
Parameter EPair : expr -> expr -> expr.
Parameter EProj : bool -> expr -> expr.
Parameter EInj : bool -> bool -> expr -> expr -> expr.
Parameter ECase : bool -> expr -> binder -> binder -> expr.
Parameter EFold : atom -> expr -> expr.
Parameter EUnfold : atom -> expr -> expr.
Parameter ESec : expr -> expr.
Parameter ETape : expr -> expr.
Parameter EMux : expr -> expr -> expr -> expr.
Parameter EBoxedLit : bool -> expr.
Parameter EBoxedInj : bool -> expr -> expr -> expr.
Definition pack (v:shape expr binder) := match v with
 | v_EBVar i => EBVar i
 | v_EFVar x => EFVar x
 | v_EGVar x => EGVar x
 | v_EUnitT => EUnitT
 | v_EBool l => EBool l
 | v_EProd a b => EProd a b
 | v_ESum l a b => ESum l a b
 | v_EPi l a b => EPi l a b
 | v_EUnitV => EUnitV
 | v_ELit l => ELit l
 | v_EAbs l a b => EAbs l a b
 | v_EApp a b => EApp a b
 | v_ELet a b => ELet a b
 | v_EIte l a b c => EIte l a b c
 | v_EPair a b => EPair a b
 | v_EProj l a => EProj l a
 | v_EInj l h a b => EInj l h a b
 | v_ECase l a b c => ECase l a b c
 | v_EFold x a => EFold x a
 | v_EUnfold x a => EUnfold x a
 | v_ESec a => ESec a
 | v_ETape a => ETape a
 | v_EMux a b c => EMux a b c
 | v_EBoxedLit l => EBoxedLit l
 | v_EBoxedInj l a b => EBoxedInj l a b
 end.
Parameter view_EBVar : forall (i:nat), view (EBVar i)=(v_EBVar i).
Parameter view_EFVar : forall (x:atom), view (EFVar x)=(v_EFVar x).
Parameter view_EGVar : forall (x:atom), view (EGVar x)=(v_EGVar x).
Parameter view_EUnitT : view (EUnitT)=(v_EUnitT).
Parameter view_EBool : forall (l:bool), view (EBool l)=(v_EBool l).
Parameter view_EProd : forall (a:expr) (b:expr), view (EProd a b)=(v_EProd a b).
Parameter view_ESum : forall (l:bool) (a:expr) (b:expr), view (ESum l a b)=(v_ESum l a b).
Parameter view_EPi : forall (l:bool) (a:expr) (b:binder), view (EPi l a b)=(v_EPi l a b).
Parameter view_EUnitV : view (EUnitV)=(v_EUnitV).
Parameter view_ELit : forall (l:bool), view (ELit l)=(v_ELit l).
Parameter view_EAbs : forall (l:bool) (a:expr) (b:binder), view (EAbs l a b)=(v_EAbs l a b).
Parameter view_EApp : forall (a:expr) (b:expr), view (EApp a b)=(v_EApp a b).
Parameter view_ELet : forall (a:expr) (b:binder), view (ELet a b)=(v_ELet a b).
Parameter view_EIte : forall (l:bool) (a:expr) (b:expr) (c:expr), view (EIte l a b c)=(v_EIte l a b c).
Parameter view_EPair : forall (a:expr) (b:expr), view (EPair a b)=(v_EPair a b).
Parameter view_EProj : forall (l:bool) (a:expr), view (EProj l a)=(v_EProj l a).
Parameter view_EInj : forall (l:bool) (h:bool) (a:expr) (b:expr), view (EInj l h a b)=(v_EInj l h a b).
Parameter view_ECase : forall (l:bool) (a:expr) (b:binder) (c:binder), view (ECase l a b c)=(v_ECase l a b c).
Parameter view_EFold : forall (x:atom) (a:expr), view (EFold x a)=(v_EFold x a).
Parameter view_EUnfold : forall (x:atom) (a:expr), view (EUnfold x a)=(v_EUnfold x a).
Parameter view_ESec : forall (a:expr), view (ESec a)=(v_ESec a).
Parameter view_ETape : forall (a:expr), view (ETape a)=(v_ETape a).
Parameter view_EMux : forall (a:expr) (b:expr) (c:expr), view (EMux a b c)=(v_EMux a b c).
Parameter view_EBoxedLit : forall (l:bool), view (EBoxedLit l)=(v_EBoxedLit l).
Parameter view_EBoxedInj : forall (l:bool) (a:expr) (b:expr), view (EBoxedInj l a b)=(v_EBoxedInj l a b).
Parameter pack_view : forall e, pack (view e)=e.
Parameter bind_run : forall b,bind (run b)=b.
Parameter bind_ext : forall f g,(forall u,f u=g u)-> bind f=bind g.
Parameter bind_body : forall f,Body f -> forall u,run (bind f) u=f u.
Parameter body_identity : Body (fun u=>u).
Parameter body_uniform : forall f,Body f -> (forall u,f u=u) \/ (forall u v,head (view (f u))=head (view (f v))).
Parameter body_template : forall b,exists x e,b=abstract_atom x e.
Parameter body_fresh_eq : forall a b, exists n,forall x, n < String.length x -> run a (EFVar x)=run b (EFVar x) -> a=b.
Parameter run_height : forall b x, height (run b (EFVar x))=binder_height b.
Parameter height_view : forall e, height e = match view e with
 | v_EBVar i => S (0)
 | v_EFVar x => S (0)
 | v_EGVar x => S (0)
 | v_EUnitT => S (0)
 | v_EBool l => S (0)
 | v_EProd a b => S (height a + height b + 0)
 | v_ESum l a b => S (height a + height b + 0)
 | v_EPi l a b => S (height a + binder_height b + 0)
 | v_EUnitV => S (0)
 | v_ELit l => S (0)
 | v_EAbs l a b => S (height a + binder_height b + 0)
 | v_EApp a b => S (height a + height b + 0)
 | v_ELet a b => S (height a + binder_height b + 0)
 | v_EIte l a b c => S (height a + height b + height c + 0)
 | v_EPair a b => S (height a + height b + 0)
 | v_EProj l a => S (height a + 0)
 | v_EInj l h a b => S (height a + height b + 0)
 | v_ECase l a b c => S (height a + binder_height b + binder_height c + 0)
 | v_EFold x a => S (height a + 0)
 | v_EUnfold x a => S (height a + 0)
 | v_ESec a => S (height a + 0)
 | v_ETape a => S (height a + 0)
 | v_EMux a b c => S (height a + height b + height c + 0)
 | v_EBoxedLit l => S (0)
 | v_EBoxedInj l a b => S (height a + height b + 0)
 end.
Parameter body_EFVar : forall (x:atom), Body (fun u=>EFVar x).
Parameter body_EGVar : forall (x:atom), Body (fun u=>EGVar x).
Parameter body_EUnitT : Body (fun u=>EUnitT).
Parameter body_EBool : forall (l:bool), Body (fun u=>EBool l).
Parameter body_EProd : forall (a:expr -> expr) (b:expr -> expr), Body a -> Body b -> Body (fun u=>EProd (a u) (b u)).
Parameter body_ESum : forall (l:bool) (a:expr -> expr) (b:expr -> expr), Body a -> Body b -> Body (fun u=>ESum l (a u) (b u)).
Parameter body_EUnitV : Body (fun u=>EUnitV).
Parameter body_ELit : forall (l:bool), Body (fun u=>ELit l).
Parameter body_EApp : forall (a:expr -> expr) (b:expr -> expr), Body a -> Body b -> Body (fun u=>EApp (a u) (b u)).
Parameter body_EIte : forall (l:bool) (a:expr -> expr) (b:expr -> expr) (c:expr -> expr), Body a -> Body b -> Body c -> Body (fun u=>EIte l (a u) (b u) (c u)).
Parameter body_EPair : forall (a:expr -> expr) (b:expr -> expr), Body a -> Body b -> Body (fun u=>EPair (a u) (b u)).
Parameter body_EProj : forall (l:bool) (a:expr -> expr), Body a -> Body (fun u=>EProj l (a u)).
Parameter body_EInj : forall (l:bool) (h:bool) (a:expr -> expr) (b:expr -> expr), Body a -> Body b -> Body (fun u=>EInj l h (a u) (b u)).
Parameter body_EFold : forall (x:atom) (a:expr -> expr), Body a -> Body (fun u=>EFold x (a u)).
Parameter body_EUnfold : forall (x:atom) (a:expr -> expr), Body a -> Body (fun u=>EUnfold x (a u)).
Parameter body_ESec : forall (a:expr -> expr), Body a -> Body (fun u=>ESec (a u)).
Parameter body_ETape : forall (a:expr -> expr), Body a -> Body (fun u=>ETape (a u)).
Parameter body_EMux : forall (a:expr -> expr) (b:expr -> expr) (c:expr -> expr), Body a -> Body b -> Body c -> Body (fun u=>EMux (a u) (b u) (c u)).
Parameter body_EBoxedLit : forall (l:bool), Body (fun u=>EBoxedLit l).
Parameter body_boxed_inj : forall l a b,Body (fun _=>EBoxedInj l a b).
Parameter open_template_EBVar : forall z i u, run (abstract_atom z (EBVar i)) u = if Nat.eqb 0 i then u else EBVar i.
Parameter open_template_EFVar : forall z x u, run (abstract_atom z (EFVar x)) u = if String.eqb z x then u else EFVar x.
Parameter open_template_EGVar : forall z x u, run (abstract_atom z (EGVar x)) u = EGVar x.
Parameter open_template_EUnitT : forall z  u, run (abstract_atom z (EUnitT)) u = EUnitT.
Parameter open_template_EBool : forall z l u, run (abstract_atom z (EBool l)) u = EBool l.
Parameter open_template_EProd : forall z a b u, run (abstract_atom z (EProd a b)) u = EProd (run (abstract_atom z a) u) (run (abstract_atom z b) u).
Parameter open_template_ESum : forall z l a b u, run (abstract_atom z (ESum l a b)) u = ESum l (run (abstract_atom z a) u) (run (abstract_atom z b) u).
Parameter open_template_EPi : forall z l a b u, run (abstract_atom z (EPi l a b)) u = EPi l (run (abstract_atom z a) u) (under_atom z b u).
Parameter open_template_EUnitV : forall z  u, run (abstract_atom z (EUnitV)) u = EUnitV.
Parameter open_template_ELit : forall z l u, run (abstract_atom z (ELit l)) u = ELit l.
Parameter open_template_EAbs : forall z l a b u, run (abstract_atom z (EAbs l a b)) u = EAbs l (run (abstract_atom z a) u) (under_atom z b u).
Parameter open_template_EApp : forall z a b u, run (abstract_atom z (EApp a b)) u = EApp (run (abstract_atom z a) u) (run (abstract_atom z b) u).
Parameter open_template_ELet : forall z a b u, run (abstract_atom z (ELet a b)) u = ELet (run (abstract_atom z a) u) (under_atom z b u).
Parameter open_template_EIte : forall z l a b c u, run (abstract_atom z (EIte l a b c)) u = EIte l (run (abstract_atom z a) u) (run (abstract_atom z b) u) (run (abstract_atom z c) u).
Parameter open_template_EPair : forall z a b u, run (abstract_atom z (EPair a b)) u = EPair (run (abstract_atom z a) u) (run (abstract_atom z b) u).
Parameter open_template_EProj : forall z l a u, run (abstract_atom z (EProj l a)) u = EProj l (run (abstract_atom z a) u).
Parameter open_template_EInj : forall z l h a b u, run (abstract_atom z (EInj l h a b)) u = EInj l h (run (abstract_atom z a) u) (run (abstract_atom z b) u).
Parameter open_template_ECase : forall z l a b c u, run (abstract_atom z (ECase l a b c)) u = ECase l (run (abstract_atom z a) u) (under_atom z b u) (under_atom z c u).
Parameter open_template_EFold : forall z x a u, run (abstract_atom z (EFold x a)) u = EFold x (run (abstract_atom z a) u).
Parameter open_template_EUnfold : forall z x a u, run (abstract_atom z (EUnfold x a)) u = EUnfold x (run (abstract_atom z a) u).
Parameter open_template_ESec : forall z a u, run (abstract_atom z (ESec a)) u = ESec (run (abstract_atom z a) u).
Parameter open_template_ETape : forall z a u, run (abstract_atom z (ETape a)) u = ETape (run (abstract_atom z a) u).
Parameter open_template_EMux : forall z a b c u, run (abstract_atom z (EMux a b c)) u = EMux (run (abstract_atom z a) u) (run (abstract_atom z b) u) (run (abstract_atom z c) u).
Parameter open_template_EBoxedLit : forall z l u, run (abstract_atom z (EBoxedLit l)) u = EBoxedLit l.
Parameter open_template_EBoxedInj : forall z l a b u, run (abstract_atom z (EBoxedInj l a b)) u = EBoxedInj l a b.
Parameter abstract_after_read : forall b, exists n, forall x,n < String.length x -> abstract_atom x (run b (EFVar x))=b.
Parameter scoped : nat -> expr -> Prop.
Parameter scoped_binder : nat -> binder -> Prop.
Parameter local_name_bound : expr -> nat.
Parameter scoped_view : forall k e, scoped k e <-> match view e with
 | v_EBVar i => i < k
 | v_EProd a b | v_ESum _ a b | v_EApp a b | v_EPair a b | v_EInj _ _ a b =>
     scoped k a /\ scoped k b
 | v_EPi _ a b | v_EAbs _ a b | v_ELet a b => scoped k a /\ scoped_binder k b
 | v_ECase _ a b c => scoped k a /\ scoped_binder k b /\ scoped_binder k c
 | v_EIte _ a b c | v_EMux a b c => scoped k a /\ scoped k b /\ scoped k c
 | v_EProj _ a | v_EFold _ a | v_EUnfold _ a | v_ESec a | v_ETape a => scoped k a
 | _ => True
 end.
Parameter scoped_read : forall k b x, scoped_binder k b <-> scoped (S k) (run b (EFVar x)).
Parameter name_bound_unit : local_name_bound EUnitV = 0.
Parameter name_bound_lit : forall l, local_name_bound (ELit l) = 0.
Parameter name_bound_boxed_lit : forall l, local_name_bound (EBoxedLit l) = 0.
Parameter under_abstract : forall x y e u,
  x <> y -> scoped 0 e -> local_name_bound u < String.length y ->
  under_atom x (abstract_atom y e) u = abstract_atom y (run (abstract_atom x e) u).
Parameter run_unused : forall b x u, local_name_bound (run b (EFVar x)) < String.length x -> run b u = run b (EFVar x).
Parameter subst_name : atom -> expr -> expr -> expr.
Parameter subst_body : atom -> expr -> binder -> binder.
Parameter subst_name_view : forall z u e, subst_name z u e = match view e with
 | v_EBVar i => EBVar i
 | v_EFVar x => if String.eqb z x then u else EFVar x
 | v_EGVar x => EGVar x
 | v_EUnitT => EUnitT
 | v_EBool l => EBool l
 | v_EProd a b => EProd (subst_name z u a) (subst_name z u b)
 | v_ESum l a b => ESum l (subst_name z u a) (subst_name z u b)
 | v_EPi l a b => EPi l (subst_name z u a) (subst_body z u b)
 | v_EUnitV => EUnitV
 | v_ELit l => ELit l
 | v_EAbs l a b => EAbs l (subst_name z u a) (subst_body z u b)
 | v_EApp a b => EApp (subst_name z u a) (subst_name z u b)
 | v_ELet a b => ELet (subst_name z u a) (subst_body z u b)
 | v_EIte l a b c => EIte l (subst_name z u a) (subst_name z u b) (subst_name z u c)
 | v_EPair a b => EPair (subst_name z u a) (subst_name z u b)
 | v_EProj l a => EProj l (subst_name z u a)
 | v_EInj l h a b => EInj l h (subst_name z u a) (subst_name z u b)
 | v_ECase l a b c => ECase l (subst_name z u a) (subst_body z u b) (subst_body z u c)
 | v_EFold x a => EFold x (subst_name z u a)
 | v_EUnfold x a => EUnfold x (subst_name z u a)
 | v_ESec a => ESec (subst_name z u a)
 | v_ETape a => ETape (subst_name z u a)
 | v_EMux a b c => EMux (subst_name z u a) (subst_name z u b) (subst_name z u c)
 | v_EBoxedLit l => EBoxedLit l
 | v_EBoxedInj l a b => EBoxedInj l a b
 end.
Parameter run_at_fresh_name : forall b z u, local_name_bound (run b EUnitV) < String.length z ->
  run b u = subst_name z u (run b (EFVar z)).
Parameter subst_body_read : forall z u b y, z <> y -> scoped 0 u ->
  run (subst_body z u b) (EFVar y) = subst_name z u (run b (EFVar y)).
End HigherOrder.
Module Export Syntax : HigherOrder.
Inductive raw :=
 | r_EBVar (i:nat)
 | r_EFVar (x:atom)
 | r_EGVar (x:atom)
 | r_EUnitT
 | r_EBool (l:bool)
 | r_EProd (a:raw) (b:raw)
 | r_ESum (l:bool) (a:raw) (b:raw)
 | r_EPi (l:bool) (a:raw) (b:raw)
 | r_EUnitV
 | r_ELit (l:bool)
 | r_EAbs (l:bool) (a:raw) (b:raw)
 | r_EApp (a:raw) (b:raw)
 | r_ELet (a:raw) (b:raw)
 | r_EIte (l:bool) (a:raw) (b:raw) (c:raw)
 | r_EPair (a:raw) (b:raw)
 | r_EProj (l:bool) (a:raw)
 | r_EInj (l:bool) (h:bool) (a:raw) (b:raw)
 | r_ECase (l:bool) (a:raw) (b:raw) (c:raw)
 | r_EFold (x:atom) (a:raw)
 | r_EUnfold (x:atom) (a:raw)
 | r_ESec (a:raw)
 | r_ETape (a:raw)
 | r_EMux (a:raw) (b:raw) (c:raw)
 | r_EBoxedLit (l:bool)
 | r_EBoxedInj (l:bool) (a:raw) (b:raw).
Definition expr:=raw.
Definition binder:=raw.
(* The paper's opening leaves boxed injections opaque, even on malformed
   input. Only EFVar is a local name; global names are never captured. *)
Fixpoint at_depth k (s e:raw) {struct e} : raw := match e with
 | r_EBVar i => if Nat.eqb k i then s else e
 | r_EFVar x => r_EFVar x
 | r_EGVar x => r_EGVar x
 | r_EUnitT => r_EUnitT
 | r_EBool l => r_EBool l
 | r_EProd a b => r_EProd (at_depth k s a) (at_depth k s b)
 | r_ESum l a b => r_ESum l (at_depth k s a) (at_depth k s b)
 | r_EPi l a b => r_EPi l (at_depth k s a) (at_depth (S k) s b)
 | r_EUnitV => r_EUnitV
 | r_ELit l => r_ELit l
 | r_EAbs l a b => r_EAbs l (at_depth k s a) (at_depth (S k) s b)
 | r_EApp a b => r_EApp (at_depth k s a) (at_depth k s b)
 | r_ELet a b => r_ELet (at_depth k s a) (at_depth (S k) s b)
 | r_EIte l a b c => r_EIte l (at_depth k s a) (at_depth k s b) (at_depth k s c)
 | r_EPair a b => r_EPair (at_depth k s a) (at_depth k s b)
 | r_EProj l a => r_EProj l (at_depth k s a)
 | r_EInj l h a b => r_EInj l h (at_depth k s a) (at_depth k s b)
 | r_ECase l a b c => r_ECase l (at_depth k s a) (at_depth (S k) s b) (at_depth (S k) s c)
 | r_EFold x a => r_EFold x (at_depth k s a)
 | r_EUnfold x a => r_EUnfold x (at_depth k s a)
 | r_ESec a => r_ESec (at_depth k s a)
 | r_ETape a => r_ETape (at_depth k s a)
 | r_EMux a b c => r_EMux (at_depth k s a) (at_depth k s b) (at_depth k s c)
 | r_EBoxedLit l => r_EBoxedLit l
 | r_EBoxedInj l a b => e
 end.
Fixpoint close k (z:atom) (e:raw) {struct e} : raw := match e with
 | r_EBVar i => r_EBVar i
 | r_EFVar x => if String.eqb z x then r_EBVar k else e
 | r_EGVar x => r_EGVar x
 | r_EUnitT => r_EUnitT
 | r_EBool l => r_EBool l
 | r_EProd a b => r_EProd (close k z a) (close k z b)
 | r_ESum l a b => r_ESum l (close k z a) (close k z b)
 | r_EPi l a b => r_EPi l (close k z a) (close (S k) z b)
 | r_EUnitV => r_EUnitV
 | r_ELit l => r_ELit l
 | r_EAbs l a b => r_EAbs l (close k z a) (close (S k) z b)
 | r_EApp a b => r_EApp (close k z a) (close k z b)
 | r_ELet a b => r_ELet (close k z a) (close (S k) z b)
 | r_EIte l a b c => r_EIte l (close k z a) (close k z b) (close k z c)
 | r_EPair a b => r_EPair (close k z a) (close k z b)
 | r_EProj l a => r_EProj l (close k z a)
 | r_EInj l h a b => r_EInj l h (close k z a) (close k z b)
 | r_ECase l a b c => r_ECase l (close k z a) (close (S k) z b) (close (S k) z c)
 | r_EFold x a => r_EFold x (close k z a)
 | r_EUnfold x a => r_EUnfold x (close k z a)
 | r_ESec a => r_ESec (close k z a)
 | r_ETape a => r_ETape (close k z a)
 | r_EMux a b c => r_EMux (close k z a) (close k z b) (close k z c)
 | r_EBoxedLit l => r_EBoxedLit l
 | r_EBoxedInj l a b => e
 end.
Fixpoint ceiling e := match e with
 | r_EBVar i => 0
 | r_EFVar x => String.length x
 | r_EGVar x => 0
 | r_EUnitT => 0
 | r_EBool l => 0
 | r_EProd a b => (Nat.max (Nat.max 0 (ceiling a)) (ceiling b))
 | r_ESum l a b => (Nat.max (Nat.max 0 (ceiling a)) (ceiling b))
 | r_EPi l a b => (Nat.max (Nat.max 0 (ceiling a)) (ceiling b))
 | r_EUnitV => 0
 | r_ELit l => 0
 | r_EAbs l a b => (Nat.max (Nat.max 0 (ceiling a)) (ceiling b))
 | r_EApp a b => (Nat.max (Nat.max 0 (ceiling a)) (ceiling b))
 | r_ELet a b => (Nat.max (Nat.max 0 (ceiling a)) (ceiling b))
 | r_EIte l a b c => (Nat.max (Nat.max (Nat.max 0 (ceiling a)) (ceiling b)) (ceiling c))
 | r_EPair a b => (Nat.max (Nat.max 0 (ceiling a)) (ceiling b))
 | r_EProj l a => (Nat.max 0 (ceiling a))
 | r_EInj l h a b => (Nat.max (Nat.max 0 (ceiling a)) (ceiling b))
 | r_ECase l a b c => (Nat.max (Nat.max (Nat.max 0 (ceiling a)) (ceiling b)) (ceiling c))
 | r_EFold x a => (Nat.max 0 (ceiling a))
 | r_EUnfold x a => (Nat.max 0 (ceiling a))
 | r_ESec a => (Nat.max 0 (ceiling a))
 | r_ETape a => (Nat.max 0 (ceiling a))
 | r_EMux a b c => (Nat.max (Nat.max (Nat.max 0 (ceiling a)) (ceiling b)) (ceiling c))
 | r_EBoxedLit l => 0
 | r_EBoxedInj l a b => 0
 end.
Fixpoint height e := match e with
 | r_EBVar i => S (0)
 | r_EFVar x => S (0)
 | r_EGVar x => S (0)
 | r_EUnitT => S (0)
 | r_EBool l => S (0)
 | r_EProd a b => S (height a + height b + 0)
 | r_ESum l a b => S (height a + height b + 0)
 | r_EPi l a b => S (height a + height b + 0)
 | r_EUnitV => S (0)
 | r_ELit l => S (0)
 | r_EAbs l a b => S (height a + height b + 0)
 | r_EApp a b => S (height a + height b + 0)
 | r_ELet a b => S (height a + height b + 0)
 | r_EIte l a b c => S (height a + height b + height c + 0)
 | r_EPair a b => S (height a + height b + 0)
 | r_EProj l a => S (height a + 0)
 | r_EInj l h a b => S (height a + height b + 0)
 | r_ECase l a b c => S (height a + height b + height c + 0)
 | r_EFold x a => S (height a + 0)
 | r_EUnfold x a => S (height a + 0)
 | r_ESec a => S (height a + 0)
 | r_ETape a => S (height a + 0)
 | r_EMux a b c => S (height a + height b + height c + 0)
 | r_EBoxedLit l => S (0)
 | r_EBoxedInj l a b => S (height a + height b + 0)
 end.
Definition binder_height:=height.
Fixpoint fresh_name n := match n with 0=>EmptyString | S k=>String (ascii_of_nat 97) (fresh_name k) end.
Lemma fresh_length n : String.length (fresh_name n)=n.
Proof. induction n; cbn; congruence. Qed.
Lemma cancel : forall e k z,ceiling e < String.length z -> close k z (at_depth k (r_EFVar z) e)=e.
Proof. induction e; intros; cbn in *; try reflexivity;
 try solve [f_equal; match goal with IH : forall k z, _ -> _ = ?w |- _ = ?w => apply IH; lia end].
 - destruct (Nat.eqb k i) eqn:A; cbn; [rewrite String.eqb_refl; apply Nat.eqb_eq in A; subst|]; reflexivity.
 - destruct (String.eqb z x) eqn:A; [apply String.eqb_eq in A; subst; lia|reflexivity].
Qed.
Lemma probe : forall e k, ceiling (at_depth k r_EUnitV e)=ceiling e.
Proof. induction e; intros; cbn; try destruct (Nat.eqb k i); try reflexivity;
 repeat match goal with IH: forall k:nat, _ = _ |- _ => progress rewrite IH end; reflexivity. Qed.
Lemma open_size : forall e k x,height (at_depth k (r_EFVar x) e)=height e.
Proof. induction e; intros; cbn; try destruct (Nat.eqb k i); try reflexivity;
 repeat match goal with IH: forall k x, _ = _ |- _ => progress rewrite IH end; reflexivity. Qed.
Definition run (b:binder) (u:expr):expr := at_depth 0 u b.
Definition bind (f:expr->expr) : binder :=
 let x:=fresh_name (S (ceiling (f r_EUnitV))) in close 0 x (f (r_EFVar x)).
Definition abstract_atom x e := close 0 x e.
Definition under_atom x b u := at_depth 1 u (close 1 x b).
Definition Body (f:expr->expr) := exists b,forall u,f u=run b u.
Definition EBVar := r_EBVar.
Definition EFVar := r_EFVar.
Definition EGVar := r_EGVar.
Definition EUnitT := r_EUnitT.
Definition EBool := r_EBool.
Definition EProd := r_EProd.
Definition ESum := r_ESum.
Definition EPi := r_EPi.
Definition EUnitV := r_EUnitV.
Definition ELit := r_ELit.
Definition EAbs := r_EAbs.
Definition EApp := r_EApp.
Definition ELet := r_ELet.
Definition EIte := r_EIte.
Definition EPair := r_EPair.
Definition EProj := r_EProj.
Definition EInj := r_EInj.
Definition ECase := r_ECase.
Definition EFold := r_EFold.
Definition EUnfold := r_EUnfold.
Definition ESec := r_ESec.
Definition ETape := r_ETape.
Definition EMux := r_EMux.
Definition EBoxedLit := r_EBoxedLit.
Definition EBoxedInj := r_EBoxedInj.
Definition view (e:expr) : shape expr binder := match e with
 | r_EBVar i => v_EBVar i
 | r_EFVar x => v_EFVar x
 | r_EGVar x => v_EGVar x
 | r_EUnitT => v_EUnitT
 | r_EBool l => v_EBool l
 | r_EProd a b => v_EProd a b
 | r_ESum l a b => v_ESum l a b
 | r_EPi l a b => v_EPi l a b
 | r_EUnitV => v_EUnitV
 | r_ELit l => v_ELit l
 | r_EAbs l a b => v_EAbs l a b
 | r_EApp a b => v_EApp a b
 | r_ELet a b => v_ELet a b
 | r_EIte l a b c => v_EIte l a b c
 | r_EPair a b => v_EPair a b
 | r_EProj l a => v_EProj l a
 | r_EInj l h a b => v_EInj l h a b
 | r_ECase l a b c => v_ECase l a b c
 | r_EFold x a => v_EFold x a
 | r_EUnfold x a => v_EUnfold x a
 | r_ESec a => v_ESec a
 | r_ETape a => v_ETape a
 | r_EMux a b c => v_EMux a b c
 | r_EBoxedLit l => v_EBoxedLit l
 | r_EBoxedInj l a b => v_EBoxedInj l a b
 end.
Definition pack (v:shape expr binder) := match v with
 | v_EBVar i => EBVar i
 | v_EFVar x => EFVar x
 | v_EGVar x => EGVar x
 | v_EUnitT => EUnitT
 | v_EBool l => EBool l
 | v_EProd a b => EProd a b
 | v_ESum l a b => ESum l a b
 | v_EPi l a b => EPi l a b
 | v_EUnitV => EUnitV
 | v_ELit l => ELit l
 | v_EAbs l a b => EAbs l a b
 | v_EApp a b => EApp a b
 | v_ELet a b => ELet a b
 | v_EIte l a b c => EIte l a b c
 | v_EPair a b => EPair a b
 | v_EProj l a => EProj l a
 | v_EInj l h a b => EInj l h a b
 | v_ECase l a b c => ECase l a b c
 | v_EFold x a => EFold x a
 | v_EUnfold x a => EUnfold x a
 | v_ESec a => ESec a
 | v_ETape a => ETape a
 | v_EMux a b c => EMux a b c
 | v_EBoxedLit l => EBoxedLit l
 | v_EBoxedInj l a b => EBoxedInj l a b
 end.
Lemma view_EBVar : forall (i:nat), view (EBVar i)=(v_EBVar i).
Proof. reflexivity. Qed.
Lemma view_EFVar : forall (x:atom), view (EFVar x)=(v_EFVar x).
Proof. reflexivity. Qed.
Lemma view_EGVar : forall (x:atom), view (EGVar x)=(v_EGVar x).
Proof. reflexivity. Qed.
Lemma view_EUnitT : view (EUnitT)=(v_EUnitT).
Proof. reflexivity. Qed.
Lemma view_EBool : forall (l:bool), view (EBool l)=(v_EBool l).
Proof. reflexivity. Qed.
Lemma view_EProd : forall (a:expr) (b:expr), view (EProd a b)=(v_EProd a b).
Proof. reflexivity. Qed.
Lemma view_ESum : forall (l:bool) (a:expr) (b:expr), view (ESum l a b)=(v_ESum l a b).
Proof. reflexivity. Qed.
Lemma view_EPi : forall (l:bool) (a:expr) (b:binder), view (EPi l a b)=(v_EPi l a b).
Proof. reflexivity. Qed.
Lemma view_EUnitV : view (EUnitV)=(v_EUnitV).
Proof. reflexivity. Qed.
Lemma view_ELit : forall (l:bool), view (ELit l)=(v_ELit l).
Proof. reflexivity. Qed.
Lemma view_EAbs : forall (l:bool) (a:expr) (b:binder), view (EAbs l a b)=(v_EAbs l a b).
Proof. reflexivity. Qed.
Lemma view_EApp : forall (a:expr) (b:expr), view (EApp a b)=(v_EApp a b).
Proof. reflexivity. Qed.
Lemma view_ELet : forall (a:expr) (b:binder), view (ELet a b)=(v_ELet a b).
Proof. reflexivity. Qed.
Lemma view_EIte : forall (l:bool) (a:expr) (b:expr) (c:expr), view (EIte l a b c)=(v_EIte l a b c).
Proof. reflexivity. Qed.
Lemma view_EPair : forall (a:expr) (b:expr), view (EPair a b)=(v_EPair a b).
Proof. reflexivity. Qed.
Lemma view_EProj : forall (l:bool) (a:expr), view (EProj l a)=(v_EProj l a).
Proof. reflexivity. Qed.
Lemma view_EInj : forall (l:bool) (h:bool) (a:expr) (b:expr), view (EInj l h a b)=(v_EInj l h a b).
Proof. reflexivity. Qed.
Lemma view_ECase : forall (l:bool) (a:expr) (b:binder) (c:binder), view (ECase l a b c)=(v_ECase l a b c).
Proof. reflexivity. Qed.
Lemma view_EFold : forall (x:atom) (a:expr), view (EFold x a)=(v_EFold x a).
Proof. reflexivity. Qed.
Lemma view_EUnfold : forall (x:atom) (a:expr), view (EUnfold x a)=(v_EUnfold x a).
Proof. reflexivity. Qed.
Lemma view_ESec : forall (a:expr), view (ESec a)=(v_ESec a).
Proof. reflexivity. Qed.
Lemma view_ETape : forall (a:expr), view (ETape a)=(v_ETape a).
Proof. reflexivity. Qed.
Lemma view_EMux : forall (a:expr) (b:expr) (c:expr), view (EMux a b c)=(v_EMux a b c).
Proof. reflexivity. Qed.
Lemma view_EBoxedLit : forall (l:bool), view (EBoxedLit l)=(v_EBoxedLit l).
Proof. reflexivity. Qed.
Lemma view_EBoxedInj : forall (l:bool) (a:expr) (b:expr), view (EBoxedInj l a b)=(v_EBoxedInj l a b).
Proof. reflexivity. Qed.
Lemma pack_view : forall e, pack (view e)=e.
Proof. destruct e; reflexivity. Qed.
Lemma bind_run : forall b,bind (run b)=b.
Proof. intro; unfold bind,run; rewrite probe; apply cancel; rewrite fresh_length; lia. Qed.
Lemma bind_ext : forall f g,(forall u,f u=g u)-> bind f=bind g.
Proof. intros; unfold bind; repeat rewrite H; reflexivity. Qed.
Lemma bind_body : forall f,Body f -> forall u,run (bind f) u=f u.
Proof. intros f [b H] u; rewrite (bind_ext _ _ H),bind_run,H; reflexivity. Qed.
Lemma body_identity : Body (fun u=>u).
Proof. exists (r_EBVar 0); reflexivity. Qed.
Lemma body_uniform : forall f,Body f -> (forall u,f u=u) \/ (forall u v,head (view (f u))=head (view (f v))).
Proof. intros f [b H]; destruct b; try (right; intros; repeat rewrite H; reflexivity). destruct i; [left|right]; intros; repeat rewrite H; reflexivity. Qed.
Lemma body_template : forall b,exists x e,b=abstract_atom x e.
Proof. intros b; exists (fresh_name (S (ceiling b))), (run b (EFVar (fresh_name (S (ceiling b))))). symmetry; unfold abstract_atom,run,EFVar; apply cancel; rewrite fresh_length; lia. Qed.
Lemma body_fresh_eq : forall a b, exists n,forall x, n < String.length x -> run a (EFVar x)=run b (EFVar x) -> a=b.
Proof. intros a b; exists (Nat.max (ceiling a) (ceiling b)); intros x H E; apply (f_equal (close 0 x)) in E; unfold run,EFVar in E; rewrite !cancel in E by lia; exact E. Qed.
Lemma run_height : forall b x, height (run b (EFVar x))=binder_height b.
Proof. intros; apply open_size. Qed.
Lemma height_view : forall e, height e = match view e with
 | v_EBVar i => S (0)
 | v_EFVar x => S (0)
 | v_EGVar x => S (0)
 | v_EUnitT => S (0)
 | v_EBool l => S (0)
 | v_EProd a b => S (height a + height b + 0)
 | v_ESum l a b => S (height a + height b + 0)
 | v_EPi l a b => S (height a + binder_height b + 0)
 | v_EUnitV => S (0)
 | v_ELit l => S (0)
 | v_EAbs l a b => S (height a + binder_height b + 0)
 | v_EApp a b => S (height a + height b + 0)
 | v_ELet a b => S (height a + binder_height b + 0)
 | v_EIte l a b c => S (height a + height b + height c + 0)
 | v_EPair a b => S (height a + height b + 0)
 | v_EProj l a => S (height a + 0)
 | v_EInj l h a b => S (height a + height b + 0)
 | v_ECase l a b c => S (height a + binder_height b + binder_height c + 0)
 | v_EFold x a => S (height a + 0)
 | v_EUnfold x a => S (height a + 0)
 | v_ESec a => S (height a + 0)
 | v_ETape a => S (height a + 0)
 | v_EMux a b c => S (height a + height b + height c + 0)
 | v_EBoxedLit l => S (0)
 | v_EBoxedInj l a b => S (height a + height b + 0)
 end.
Proof. destruct e; reflexivity. Qed.
Lemma body_EFVar : forall (x:atom), Body (fun u=>EFVar x).
Proof. intros x . exists (r_EFVar x); intro u; reflexivity. Qed.
Lemma body_EGVar : forall (x:atom), Body (fun u=>EGVar x).
Proof. intros x . exists (r_EGVar x); intro u; reflexivity. Qed.
Lemma body_EUnitT : Body (fun u=>EUnitT).
Proof. exists (r_EUnitT); intro u; reflexivity. Qed.
Lemma body_EBool : forall (l:bool), Body (fun u=>EBool l).
Proof. intros l . exists (r_EBool l); intro u; reflexivity. Qed.
Lemma body_EProd : forall (a:expr -> expr) (b:expr -> expr), Body a -> Body b -> Body (fun u=>EProd (a u) (b u)).
Proof. intros a b [wa Ha] [wb Hb]. exists (r_EProd wa wb); intro u; rewrite Ha; rewrite Hb; reflexivity. Qed.
Lemma body_ESum : forall (l:bool) (a:expr -> expr) (b:expr -> expr), Body a -> Body b -> Body (fun u=>ESum l (a u) (b u)).
Proof. intros l a b [wa Ha] [wb Hb]. exists (r_ESum l wa wb); intro u; rewrite Ha; rewrite Hb; reflexivity. Qed.
Lemma body_EUnitV : Body (fun u=>EUnitV).
Proof. exists (r_EUnitV); intro u; reflexivity. Qed.
Lemma body_ELit : forall (l:bool), Body (fun u=>ELit l).
Proof. intros l . exists (r_ELit l); intro u; reflexivity. Qed.
Lemma body_EApp : forall (a:expr -> expr) (b:expr -> expr), Body a -> Body b -> Body (fun u=>EApp (a u) (b u)).
Proof. intros a b [wa Ha] [wb Hb]. exists (r_EApp wa wb); intro u; rewrite Ha; rewrite Hb; reflexivity. Qed.
Lemma body_EIte : forall (l:bool) (a:expr -> expr) (b:expr -> expr) (c:expr -> expr), Body a -> Body b -> Body c -> Body (fun u=>EIte l (a u) (b u) (c u)).
Proof. intros l a b c [wa Ha] [wb Hb] [wc Hc]. exists (r_EIte l wa wb wc); intro u; rewrite Ha; rewrite Hb; rewrite Hc; reflexivity. Qed.
Lemma body_EPair : forall (a:expr -> expr) (b:expr -> expr), Body a -> Body b -> Body (fun u=>EPair (a u) (b u)).
Proof. intros a b [wa Ha] [wb Hb]. exists (r_EPair wa wb); intro u; rewrite Ha; rewrite Hb; reflexivity. Qed.
Lemma body_EProj : forall (l:bool) (a:expr -> expr), Body a -> Body (fun u=>EProj l (a u)).
Proof. intros l a [wa Ha]. exists (r_EProj l wa); intro u; rewrite Ha; reflexivity. Qed.
Lemma body_EInj : forall (l:bool) (h:bool) (a:expr -> expr) (b:expr -> expr), Body a -> Body b -> Body (fun u=>EInj l h (a u) (b u)).
Proof. intros l h a b [wa Ha] [wb Hb]. exists (r_EInj l h wa wb); intro u; rewrite Ha; rewrite Hb; reflexivity. Qed.
Lemma body_EFold : forall (x:atom) (a:expr -> expr), Body a -> Body (fun u=>EFold x (a u)).
Proof. intros x a [wa Ha]. exists (r_EFold x wa); intro u; rewrite Ha; reflexivity. Qed.
Lemma body_EUnfold : forall (x:atom) (a:expr -> expr), Body a -> Body (fun u=>EUnfold x (a u)).
Proof. intros x a [wa Ha]. exists (r_EUnfold x wa); intro u; rewrite Ha; reflexivity. Qed.
Lemma body_ESec : forall (a:expr -> expr), Body a -> Body (fun u=>ESec (a u)).
Proof. intros a [wa Ha]. exists (r_ESec wa); intro u; rewrite Ha; reflexivity. Qed.
Lemma body_ETape : forall (a:expr -> expr), Body a -> Body (fun u=>ETape (a u)).
Proof. intros a [wa Ha]. exists (r_ETape wa); intro u; rewrite Ha; reflexivity. Qed.
Lemma body_EMux : forall (a:expr -> expr) (b:expr -> expr) (c:expr -> expr), Body a -> Body b -> Body c -> Body (fun u=>EMux (a u) (b u) (c u)).
Proof. intros a b c [wa Ha] [wb Hb] [wc Hc]. exists (r_EMux wa wb wc); intro u; rewrite Ha; rewrite Hb; rewrite Hc; reflexivity. Qed.
Lemma body_EBoxedLit : forall (l:bool), Body (fun u=>EBoxedLit l).
Proof. intros l . exists (r_EBoxedLit l); intro u; reflexivity. Qed.
Lemma body_boxed_inj : forall l a b,Body (fun _=>EBoxedInj l a b).
Proof. intros; exists (r_EBoxedInj l a b); reflexivity. Qed.
Lemma open_template_EBVar : forall z i u, run (abstract_atom z (EBVar i)) u = if Nat.eqb 0 i then u else EBVar i.
Proof. intros; reflexivity. Qed.
Lemma open_template_EFVar : forall z x u, run (abstract_atom z (EFVar x)) u = if String.eqb z x then u else EFVar x.
Proof. intros; unfold run,abstract_atom,EFVar; cbn; destruct (String.eqb z x); reflexivity. Qed.
Lemma open_template_EGVar : forall z x u, run (abstract_atom z (EGVar x)) u = EGVar x.
Proof. intros; reflexivity. Qed.
Lemma open_template_EUnitT : forall z  u, run (abstract_atom z (EUnitT)) u = EUnitT.
Proof. intros; reflexivity. Qed.
Lemma open_template_EBool : forall z l u, run (abstract_atom z (EBool l)) u = EBool l.
Proof. intros; reflexivity. Qed.
Lemma open_template_EProd : forall z a b u, run (abstract_atom z (EProd a b)) u = EProd (run (abstract_atom z a) u) (run (abstract_atom z b) u).
Proof. intros; reflexivity. Qed.
Lemma open_template_ESum : forall z l a b u, run (abstract_atom z (ESum l a b)) u = ESum l (run (abstract_atom z a) u) (run (abstract_atom z b) u).
Proof. intros; reflexivity. Qed.
Lemma open_template_EPi : forall z l a b u, run (abstract_atom z (EPi l a b)) u = EPi l (run (abstract_atom z a) u) (under_atom z b u).
Proof. intros; reflexivity. Qed.
Lemma open_template_EUnitV : forall z  u, run (abstract_atom z (EUnitV)) u = EUnitV.
Proof. intros; reflexivity. Qed.
Lemma open_template_ELit : forall z l u, run (abstract_atom z (ELit l)) u = ELit l.
Proof. intros; reflexivity. Qed.
Lemma open_template_EAbs : forall z l a b u, run (abstract_atom z (EAbs l a b)) u = EAbs l (run (abstract_atom z a) u) (under_atom z b u).
Proof. intros; reflexivity. Qed.
Lemma open_template_EApp : forall z a b u, run (abstract_atom z (EApp a b)) u = EApp (run (abstract_atom z a) u) (run (abstract_atom z b) u).
Proof. intros; reflexivity. Qed.
Lemma open_template_ELet : forall z a b u, run (abstract_atom z (ELet a b)) u = ELet (run (abstract_atom z a) u) (under_atom z b u).
Proof. intros; reflexivity. Qed.
Lemma open_template_EIte : forall z l a b c u, run (abstract_atom z (EIte l a b c)) u = EIte l (run (abstract_atom z a) u) (run (abstract_atom z b) u) (run (abstract_atom z c) u).
Proof. intros; reflexivity. Qed.
Lemma open_template_EPair : forall z a b u, run (abstract_atom z (EPair a b)) u = EPair (run (abstract_atom z a) u) (run (abstract_atom z b) u).
Proof. intros; reflexivity. Qed.
Lemma open_template_EProj : forall z l a u, run (abstract_atom z (EProj l a)) u = EProj l (run (abstract_atom z a) u).
Proof. intros; reflexivity. Qed.
Lemma open_template_EInj : forall z l h a b u, run (abstract_atom z (EInj l h a b)) u = EInj l h (run (abstract_atom z a) u) (run (abstract_atom z b) u).
Proof. intros; reflexivity. Qed.
Lemma open_template_ECase : forall z l a b c u, run (abstract_atom z (ECase l a b c)) u = ECase l (run (abstract_atom z a) u) (under_atom z b u) (under_atom z c u).
Proof. intros; reflexivity. Qed.
Lemma open_template_EFold : forall z x a u, run (abstract_atom z (EFold x a)) u = EFold x (run (abstract_atom z a) u).
Proof. intros; reflexivity. Qed.
Lemma open_template_EUnfold : forall z x a u, run (abstract_atom z (EUnfold x a)) u = EUnfold x (run (abstract_atom z a) u).
Proof. intros; reflexivity. Qed.
Lemma open_template_ESec : forall z a u, run (abstract_atom z (ESec a)) u = ESec (run (abstract_atom z a) u).
Proof. intros; reflexivity. Qed.
Lemma open_template_ETape : forall z a u, run (abstract_atom z (ETape a)) u = ETape (run (abstract_atom z a) u).
Proof. intros; reflexivity. Qed.
Lemma open_template_EMux : forall z a b c u, run (abstract_atom z (EMux a b c)) u = EMux (run (abstract_atom z a) u) (run (abstract_atom z b) u) (run (abstract_atom z c) u).
Proof. intros; reflexivity. Qed.
Lemma open_template_EBoxedLit : forall z l u, run (abstract_atom z (EBoxedLit l)) u = EBoxedLit l.
Proof. intros; reflexivity. Qed.
Lemma open_template_EBoxedInj : forall z l a b u, run (abstract_atom z (EBoxedInj l a b)) u = EBoxedInj l a b.
Proof. intros; reflexivity. Qed.
Lemma abstract_after_read : forall b, exists n, forall x,n < String.length x -> abstract_atom x (run b (EFVar x))=b.
Proof. intros b; exists (ceiling b); intros; apply cancel; assumption. Qed.

(* Closing a fresh name and substituting in a nested binder commute. Boxed
   injections are opaque to both operations, exactly as in the source. *)
Fixpoint scoped (k:nat) (e:raw) : Prop := match e with
 | r_EBVar i => i < k
 | r_EProd a b | r_ESum _ a b | r_EApp a b | r_EPair a b | r_EInj _ _ a b =>
     scoped k a /\ scoped k b
 | r_EPi _ a b | r_EAbs _ a b | r_ELet a b => scoped k a /\ scoped (S k) b
 | r_ECase _ a b c => scoped k a /\ scoped (S k) b /\ scoped (S k) c
 | r_EIte _ a b c | r_EMux a b c => scoped k a /\ scoped k b /\ scoped k c
 | r_EProj _ a | r_EFold _ a | r_EUnfold _ a | r_ESec a | r_ETape a => scoped k a
 | _ => True
 end.
Definition scoped_binder k (b:binder) := scoped (S k) b.
Definition local_name_bound := ceiling.
Lemma scoped_view k e : scoped k e <-> match view e with
 | v_EBVar i => i < k
 | v_EProd a b | v_ESum _ a b | v_EApp a b | v_EPair a b | v_EInj _ _ a b =>
     scoped k a /\ scoped k b
 | v_EPi _ a b | v_EAbs _ a b | v_ELet a b => scoped k a /\ scoped_binder k b
 | v_ECase _ a b c => scoped k a /\ scoped_binder k b /\ scoped_binder k c
 | v_EIte _ a b c | v_EMux a b c => scoped k a /\ scoped k b /\ scoped k c
 | v_EProj _ a | v_EFold _ a | v_EUnfold _ a | v_ESec a | v_ETape a => scoped k a
 | _ => True
 end.
Proof. destruct e; reflexivity. Qed.

Local Lemma scoped_open_name e : forall d k x, d < k ->
  scoped k e <-> scoped k (at_depth d (EFVar x) e).
Proof.
  induction e; intros d k z Hdk; simpl; try reflexivity.
  { destruct (d =? i) eqn:E; simpl; try reflexivity.
    apply Nat.eqb_eq in E; subst i; tauto. }
  all: repeat match goal with
    | H : forall d k x, d < k -> _ <-> _ |- context [scoped ?j (at_depth ?i (EFVar ?x) _)] =>
        progress rewrite <- (H i j x) by lia
    end; reflexivity.
Qed.
Lemma scoped_read k b x : scoped_binder k b <-> scoped (S k) (run b (EFVar x)).
Proof. apply scoped_open_name. lia. Qed.

Lemma name_bound_unit : local_name_bound EUnitV = 0.
Proof. reflexivity. Qed.
Lemma name_bound_lit l : local_name_bound (ELit l) = 0.
Proof. reflexivity. Qed.
Lemma name_bound_boxed_lit l : local_name_bound (EBoxedLit l) = 0.
Proof. reflexivity. Qed.

Local Lemma close_above_bound e : forall k y, ceiling e < String.length y -> close k y e = e.
Proof.
  induction e; intros; simpl in *; try reflexivity.
  { destruct (String.eqb y x) eqn:E; [apply String.eqb_eq in E; subst; lia|reflexivity]. }
  all: f_equal; match goal with H : forall _ _, _ -> _ = _ |- _ => apply H; lia end.
Qed.

Local Lemma open_under_close e : forall k x y u,
  x <> y -> scoped k e -> ceiling u < String.length y ->
  at_depth (S k) u (close (S k) x (close k y e)) = close k y (at_depth k u (close k x e)).
Proof.
  induction e; intros k z y u D C F; try reflexivity.
  { change ((if S k =? i then u else r_EBVar i) =
      close k y (if k =? i then u else r_EBVar i)).
    change (i < k) in C.
    assert ((S k =? i) = false) as E by (apply Nat.eqb_neq; lia).
    assert ((k =? i) = false) as G by (apply Nat.eqb_neq; lia).
    now rewrite E,G. }
  { cbn [close]. destruct (String.eqb y x) eqn:Ey.
    - apply String.eqb_eq in Ey; subst x.
      assert (String.eqb z y = false) as E by now apply String.eqb_neq.
      assert ((S k =? k) = false) as N by (apply Nat.eqb_neq; lia).
      cbn [close]. rewrite E.
      change ((if S k =? k then u else r_EBVar k) =
        (if String.eqb y y then r_EBVar k else r_EFVar y)).
      now rewrite N, String.eqb_refl.
    - destruct (String.eqb z x) eqn:Ex; cbn [close]; rewrite ?Ex.
      + change ((if S k =? S k then u else r_EBVar (S k)) =
          close k y (if k =? k then u else r_EBVar k)).
        now rewrite !Nat.eqb_refl, close_above_bound.
      + cbn [at_depth close]. now rewrite Ey. }
  all: simpl in *; f_equal; intuition eauto.
Qed.

Lemma under_abstract x y e u :
  x <> y -> scoped 0 e -> local_name_bound u < String.length y ->
  under_atom x (abstract_atom y e) u = abstract_atom y (run (abstract_atom x e) u).
Proof. apply open_under_close. Qed.

Local Lemma unused_slot e : forall k x u,
  ceiling (at_depth k (EFVar x) e) < String.length x ->
  at_depth k u e = at_depth k (EFVar x) e.
Proof.
  induction e; intros k z u H; simpl in *; try reflexivity.
  all: try solve [destruct (k =? i) eqn:E; simpl in *; [lia|reflexivity]].
  all: f_equal; match goal with IH : forall k x u, _ -> _ = ?r |- _ = _ =>
    apply IH; lia end.
Qed.
Lemma run_unused : forall b x u, local_name_bound (run b (EFVar x)) < String.length x -> run b u = run b (EFVar x).
Proof. intros b x u H; exact (unused_slot b 0 x u H). Qed.
Fixpoint subst_name (z:atom) (u e:raw) {struct e} : raw := match e with
 | r_EBVar i => e
 | r_EFVar x => if String.eqb z x then u else e
 | r_EGVar x => r_EGVar x
 | r_EUnitT => r_EUnitT
 | r_EBool l => r_EBool l
 | r_EProd a b => r_EProd (subst_name z u a) (subst_name z u b)
 | r_ESum l a b => r_ESum l (subst_name z u a) (subst_name z u b)
 | r_EPi l a b => r_EPi l (subst_name z u a) (subst_name z u b)
 | r_EUnitV => r_EUnitV
 | r_ELit l => r_ELit l
 | r_EAbs l a b => r_EAbs l (subst_name z u a) (subst_name z u b)
 | r_EApp a b => r_EApp (subst_name z u a) (subst_name z u b)
 | r_ELet a b => r_ELet (subst_name z u a) (subst_name z u b)
 | r_EIte l a b c => r_EIte l (subst_name z u a) (subst_name z u b) (subst_name z u c)
 | r_EPair a b => r_EPair (subst_name z u a) (subst_name z u b)
 | r_EProj l a => r_EProj l (subst_name z u a)
 | r_EInj l h a b => r_EInj l h (subst_name z u a) (subst_name z u b)
 | r_ECase l a b c => r_ECase l (subst_name z u a) (subst_name z u b) (subst_name z u c)
 | r_EFold x a => r_EFold x (subst_name z u a)
 | r_EUnfold x a => r_EUnfold x (subst_name z u a)
 | r_ESec a => r_ESec (subst_name z u a)
 | r_ETape a => r_ETape (subst_name z u a)
 | r_EMux a b c => r_EMux (subst_name z u a) (subst_name z u b) (subst_name z u c)
 | r_EBoxedLit l => r_EBoxedLit l
 | r_EBoxedInj l a b => e
 end.
Definition subst_body (z:atom) (u:expr) (b:binder) : binder := subst_name z u b.
Lemma subst_name_view : forall z u e, subst_name z u e = match view e with
 | v_EBVar i => EBVar i
 | v_EFVar x => if String.eqb z x then u else EFVar x
 | v_EGVar x => EGVar x
 | v_EUnitT => EUnitT
 | v_EBool l => EBool l
 | v_EProd a b => EProd (subst_name z u a) (subst_name z u b)
 | v_ESum l a b => ESum l (subst_name z u a) (subst_name z u b)
 | v_EPi l a b => EPi l (subst_name z u a) (subst_body z u b)
 | v_EUnitV => EUnitV
 | v_ELit l => ELit l
 | v_EAbs l a b => EAbs l (subst_name z u a) (subst_body z u b)
 | v_EApp a b => EApp (subst_name z u a) (subst_name z u b)
 | v_ELet a b => ELet (subst_name z u a) (subst_body z u b)
 | v_EIte l a b c => EIte l (subst_name z u a) (subst_name z u b) (subst_name z u c)
 | v_EPair a b => EPair (subst_name z u a) (subst_name z u b)
 | v_EProj l a => EProj l (subst_name z u a)
 | v_EInj l h a b => EInj l h (subst_name z u a) (subst_name z u b)
 | v_ECase l a b c => ECase l (subst_name z u a) (subst_body z u b) (subst_body z u c)
 | v_EFold x a => EFold x (subst_name z u a)
 | v_EUnfold x a => EUnfold x (subst_name z u a)
 | v_ESec a => ESec (subst_name z u a)
 | v_ETape a => ETape (subst_name z u a)
 | v_EMux a b c => EMux (subst_name z u a) (subst_name z u b) (subst_name z u c)
 | v_EBoxedLit l => EBoxedLit l
 | v_EBoxedInj l a b => EBoxedInj l a b
 end.
Proof. intros z u e; destruct e; reflexivity. Qed.
Local Lemma fresh_instance e : forall k z u, ceiling e < String.length z ->
  at_depth k u e = subst_name z u (at_depth k (EFVar z) e).
Proof.
  induction e; intros k z u F; simpl in *; try reflexivity.
  { destruct (k =? i); simpl; [now rewrite String.eqb_refl|reflexivity]. }
  { destruct (String.eqb z x) eqn:E; [apply String.eqb_eq in E; subst; lia|reflexivity]. }
  all: f_equal; match goal with IH : forall _ _ _, _ -> _ = _ |- _ => apply IH; lia end.
Qed.
Lemma run_at_fresh_name : forall b z u, local_name_bound (run b EUnitV) < String.length z ->
  run b u = subst_name z u (run b (EFVar z)).
Proof. intros b z u F. unfold local_name_bound, run in F. rewrite probe in F.
  apply fresh_instance; exact F. Qed.
Local Lemma opening_above e : forall k n a, n <= k -> scoped n e -> at_depth k a e=e.
Proof.
  induction e; intros k n v L C; simpl in *; try reflexivity.
  { destruct (k =? i) eqn:E; [apply Nat.eqb_eq in E; lia|reflexivity]. }
  all: f_equal; match goal with IH : forall _ _ _, _ -> _ -> _ = ?t |- _ = ?t =>
    first [apply IH with (n:=n); [lia|tauto]|apply IH with (n:=S n); [lia|tauto]] end.
Qed.
Local Lemma subst_open_read e : forall k z u y, z <> y -> scoped 0 u ->
  at_depth k (EFVar y) (subst_name z u e) = subst_name z u (at_depth k (EFVar y) e).
Proof.
  induction e; intros k z u y N C; simpl; try reflexivity.
  { destruct (k =? i); simpl; [apply String.eqb_neq in N; now rewrite N|reflexivity]. }
  { destruct (String.eqb z x); simpl; [apply opening_above with (n:=0); [lia|exact C]|reflexivity]. }
  all: f_equal; auto.
Qed.
Lemma subst_body_read : forall z u b y, z <> y -> scoped 0 u ->
  run (subst_body z u b) (EFVar y) = subst_name z u (run b (EFVar y)).
Proof. intros; apply subst_open_read; assumption. Qed.
End Syntax.
