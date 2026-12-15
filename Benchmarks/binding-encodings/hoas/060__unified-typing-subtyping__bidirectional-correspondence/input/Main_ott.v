Require Export Binding.
From Stdlib Require Import List PeanoNat.
Import ListNotations.
Definition var := nat.
Definition vars := list var.
Inductive binding : Set := bind_sub (e A:trm).
Definition env := list (var * binding).
Fixpoint lookup (x:var) (G:env) : option binding := match G with
 | [] => None | (p,b)::tl => if Nat.eqb x p then Some b else lookup x tl end.
Definition binds x b G := lookup x G = Some b.
Definition fresh x (G:env) := ~ In x (List.map fst G).
Definition ok (G:env) := NoDup (List.map fst G).
Definition extend (G:env) (x:var) (b:binding) := (x,b)::G.
Definition empty : env := [].

Inductive lc_trm : trm -> Prop :=
 | lc_trm_var_f : forall x, lc_trm (trm_var_f x)
 | lc_trm_star : lc_trm trm_star
 | lc_trm_top : lc_trm trm_top
 | lc_trm_app : forall a b,lc_trm a -> lc_trm b -> lc_trm (trm_app a b)
 | lc_trm_abs : forall (L:vars) a A f, Body f -> lc_trm a -> lc_trm A ->
     (forall x, ~ In x L -> lc_trm (f (trm_var_f x))) -> lc_trm (trm_abs a A f)
 | lc_trm_prod : forall (L:vars) a A f, Body f -> lc_trm a -> lc_trm A ->
     (forall x, ~ In x L -> lc_trm (f (trm_var_f x))) -> lc_trm (trm_prod a A f)
 | lc_trm_castup : forall a b,lc_trm a -> lc_trm b -> lc_trm (trm_castup a b)
 | lc_trm_castdn : forall a,lc_trm a -> lc_trm (trm_castdn a)
 | lc_trm_anno : forall a b,lc_trm a -> lc_trm b -> lc_trm (trm_anno a b).

Inductive reduct : trm -> trm -> Prop :=
 | reduct_beta : forall (e3 A e2:trm) (e1:trm->trm),
     Body e1 ->
     lc_trm e3 ->
     lc_trm A ->
     lc_trm (trm_abs e3 A e1) ->
     lc_trm e2 ->
     reduct (trm_app  ( (trm_abs e3 A e1) )  e2)  (e1 e2 )
 | reduct_app : forall (e1 e2 e1':trm),
     lc_trm e2 ->
     reduct e1 e1' ->
     reduct (trm_app e1 e2) (trm_app e1' e2)
 | reduct_castdn : forall (e1 e1':trm),
     reduct e1 e1' ->
     reduct (trm_castdn e1) (trm_castdn e1')
 | reduct_castelim : forall (A e:trm),
     lc_trm A ->
     lc_trm e ->
     reduct (trm_castdn  ( (trm_castup A e) ) ) e.

Inductive sub : env -> trm -> trm -> trm -> Prop :=
 | sub_ax : forall (G:env),
     wf G ->
     sub G trm_star trm_star trm_star
 | sub_var_refl : forall (G:env) (x5:var) (A e:trm),
     wf G ->
      binds ( x5 ) ( (bind_sub e A) ) ( G )  ->
     sub G (trm_var_f x5) (trm_var_f x5) A
 | sub_var_trans : forall (G:env) (x5:var) (e2 A e1:trm),
      binds ( x5 ) ( (bind_sub e1 A) ) ( G )  ->
     sub G e1 e2 A ->
     sub G (trm_var_f x5) e2 A
 | sub_top : forall (G:env) (e A:trm),
      sub ( G ) ( e ) ( e ) ( A )  ->
     sub G e trm_top A
 | sub_top_refl : forall (G:env) (A:trm),
      sub ( G ) ( A ) ( A ) ( trm_star )  ->
     sub G trm_top trm_top A
 | sub_abs : forall (L:vars) (G:env) (e1 A:trm) (e2 e2' B:trm->trm),
      Body e2 -> Body e2' -> Body B ->
      sub ( G ) ( e1 ) ( e1 ) ( A )  ->
      sub ( G ) ( A ) ( A ) ( trm_star )  ->
      ( forall x5 , ~ In x5 L  ->  sub  ( extend G x5 (bind_sub e1 A) )   ( e2 (trm_var_f x5) )   ( e2' (trm_var_f x5) )   ( B (trm_var_f x5) )   )  ->
      ( forall x5 , ~ In x5 L  ->  sub (  ( extend G x5 (bind_sub e1 A) )  ) (  ( B (trm_var_f x5) )  ) (  ( B (trm_var_f x5) )  ) ( trm_star )  )  ->
     sub G  ( (trm_abs e1 A e2) )   ( (trm_abs e1 A e2') )  (trm_prod e1 A B)
 | sub_app : forall (G:env) (e1 A e2 e3 B:trm) (C:trm->trm),
     Body C ->
     sub G e1 e2 (trm_prod e3 B C) ->
     sub G A e3 B ->
     sub G (trm_app e1 A) (trm_app e2 A)  (C A )
 | sub_prod : forall (L:vars) (G:env) (e A A':trm) (B B':trm->trm),
      Body B -> Body B' ->
     sub G A' A trm_star ->
      sub ( G ) ( e ) ( e ) ( A' )  ->
      sub ( G ) ( A ) ( A ) ( trm_star )  ->
      ( forall x5 , ~ In x5 L  ->   sub (  ( extend G x5 (bind_sub e A) )  ) (  ( B (trm_var_f x5) )  ) (  ( B (trm_var_f x5) )  ) ( trm_star )   )  ->
      ( forall x5 , ~ In x5 L  -> sub  ( extend G x5 (bind_sub e A') )   ( B (trm_var_f x5) )   ( B' (trm_var_f x5) )  trm_star )  ->
     sub G  ( (trm_prod e A B) )   ( (trm_prod e A' B') )  trm_star
 | sub_castup : forall (G:env) (B e1 e2 A:trm),
      sub ( G ) ( B ) ( B ) ( trm_star )  ->
     sub G e1 e2 A ->
     reduct B A ->
     sub G (trm_castup B e1) (trm_castup B e2) B
 | sub_castdn : forall (G:env) (e1 e2 B A:trm),
      sub ( G ) ( B ) ( B ) ( trm_star )  ->
     sub G e1 e2 A ->
     reduct A B ->
     sub G (trm_castdn e1) (trm_castdn e2) B
 | sub_sub : forall (G:env) (e1 e2 B A:trm),
     sub G e1 e2 A ->
     sub G A B trm_star ->
     sub G e1 e2 B
with wf : env -> Prop :=
 | wf_nil :
     wf  empty
 | wf_cons : forall (G:env) (x5:var) (e A:trm),
      sub ( G ) ( e ) ( e ) ( A )  ->
      sub ( G ) ( A ) ( A ) ( trm_star )  ->
      ( fresh x5 G)  ->
     wf  ( extend G x5 (bind_sub e A) ) .
