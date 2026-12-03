From TLC Require Import LibLN.

Inductive trm : Set :=
 | trm_ix (_:nat)
 | trm_star : trm
 | trm_top : trm
 | trm_app (e1:trm) (e2:trm)
 | trm_abs (e1:trm) (A:trm) (e2:trm)
 | trm_prod (e:trm) (A:trm) (B:trm)
 | trm_castup (A:trm) (e:trm)
 | trm_castdn (e:trm)
 | trm_anno (e:trm) (A:trm)  .

Inductive binding : Set :=
 | bind_sub (e:trm) (A:trm)  .

Definition env := list binding.

Definition up_ren (f:nat -> nat) i :=
 match i with 0 => 0 | S j => S (f j) end.

Fixpoint rename (f:nat -> nat) (e__6:trm) {struct e__6}: trm :=
  match e__6 with
  | (trm_ix nat) => trm_ix (f nat)
  | trm_star => trm_star
  | trm_top => trm_top
  | (trm_app e1 e2) => trm_app (rename f e1) (rename f e2)
  | (trm_abs e1 A e2) => trm_abs (rename f e1) (rename f A) (rename (up_ren f) e2)
  | (trm_prod e A B) => trm_prod (rename f e) (rename f A) (rename (up_ren f) B)
  | (trm_castup A e) => trm_castup (rename f A) (rename f e)
  | (trm_castdn e) => trm_castdn (rename f e)
  | (trm_anno e A) => trm_anno (rename f e) (rename f A)
end.

Definition up_sub (f:nat -> trm) i :=
 match i with 0 => trm_ix 0 | S j => rename S (f j) end.

Fixpoint subst_term (f:nat -> trm) (e__6:trm) {struct e__6}: trm :=
  match e__6 with
  | (trm_ix nat) => f nat
  | trm_star => trm_star
  | trm_top => trm_top
  | (trm_app e1 e2) => trm_app (subst_term f e1) (subst_term f e2)
  | (trm_abs e1 A e2) => trm_abs (subst_term f e1) (subst_term f A) (subst_term (up_sub f) e2)
  | (trm_prod e A B) => trm_prod (subst_term f e) (subst_term f A) (subst_term (up_sub f) B)
  | (trm_castup A e) => trm_castup (subst_term f A) (subst_term f e)
  | (trm_castdn e) => trm_castdn (subst_term f e)
  | (trm_anno e A) => trm_anno (subst_term f e) (subst_term f A)
end.

Definition open_trm_wrt_trm e_5 e__6 := subst_term (fun i => match i with 0 => e__6 | S j => trm_ix j end) e_5.

Inductive lc_trm : nat -> trm -> Prop :=
 | lc_trm_ix : forall d i, i < d -> lc_trm d (trm_ix i)
 | lc_trm_star : forall d,
     (lc_trm d trm_star)
 | lc_trm_top : forall d,
     (lc_trm d trm_top)
 | lc_trm_app : forall d (e1 e2:trm),
     (lc_trm d e1) ->
     (lc_trm d e2) ->
     (lc_trm d (trm_app e1 e2))
 | lc_trm_abs : forall d (e1 A e2:trm),
     (lc_trm d e1) ->
     (lc_trm d A) ->
      (lc_trm (S d) e2)  ->
     (lc_trm d (trm_abs e1 A e2))
 | lc_trm_prod : forall d (e A B:trm),
     (lc_trm d e) ->
     (lc_trm d A) ->
      (lc_trm (S d) B)  ->
     (lc_trm d (trm_prod e A B))
 | lc_trm_castup : forall d (A e:trm),
     (lc_trm d A) ->
     (lc_trm d e) ->
     (lc_trm d (trm_castup A e))
 | lc_trm_castdn : forall d (e:trm),
     (lc_trm d e) ->
     (lc_trm d (trm_castdn e))
 | lc_trm_anno : forall d (e A:trm),
     (lc_trm d e) ->
     (lc_trm d A) ->
     (lc_trm d (trm_anno e A)).

Inductive reduct (d:nat) : trm -> trm -> Prop :=
 | reduct_beta : forall (e3 A e1 e2:trm),
     lc_trm d e3 ->
     lc_trm d A ->
     lc_trm d (trm_abs e3 A e1) ->
     lc_trm d e2 ->
     reduct d (trm_app  ( (trm_abs e3 A e1) )  e2)  (open_trm_wrt_trm  e1   e2 )
 | reduct_app : forall (e1 e2 e1':trm),
     lc_trm d e2 ->
     reduct d e1 e1' ->
     reduct d (trm_app e1 e2) (trm_app e1' e2)
 | reduct_castdn : forall (e1 e1':trm),
     reduct d e1 e1' ->
     reduct d (trm_castdn e1) (trm_castdn e1')
 | reduct_castelim : forall (A e:trm),
     lc_trm d A ->
     lc_trm d e ->
     reduct d (trm_castdn  ( (trm_castup A e) ) ) e.

Definition lift_binding p := match p with
 | bind_sub e A => bind_sub (rename S e) (rename S A) end.
Fixpoint binding_at (G:env) (i:nat) : option binding :=
 match G with
 | nil => None
 | cons b tail => option_map lift_binding
     (match i with 0 => Some b | S j => binding_at tail j end)
 end.

(* Slots beyond the entries of G can represent free names absent from G.
   They are scoped but cannot be looked up as typed variables. *)
Section Ambient.
Variable extra : nat.
Inductive sub : env -> trm -> trm -> trm -> Prop :=
 | sub_ax : forall (G:env),
     wf G ->
     sub G trm_star trm_star trm_star
 | sub_var_refl : forall (G:env) (x5:nat) (A e:trm),
     wf G ->
      binding_at G x5 = Some (bind_sub e A)  ->
     sub G (trm_ix x5) (trm_ix x5) A
 | sub_var_trans : forall (G:env) (x5:nat) (e2 A e1:trm),
      binding_at G x5 = Some (bind_sub e1 A)  ->
     sub G e1 e2 A ->
     sub G (trm_ix x5) e2 A
 | sub_top : forall (G:env) (e A:trm),
      sub ( G ) ( e ) ( e ) ( A )  ->
     sub G e trm_top A
 | sub_top_refl : forall (G:env) (A:trm),
      sub ( G ) ( A ) ( A ) ( trm_star )  ->
     sub G trm_top trm_top A
 | sub_abs : forall (G:env) (e1 A e2 e2' B:trm),
      sub ( G ) ( e1 ) ( e1 ) ( A )  ->
      sub ( G ) ( A ) ( A ) ( trm_star )  ->
      (   sub  ( cons (bind_sub e1 A) G )   e2   e2'   B   )  ->
      (   sub (  ( cons (bind_sub e1 A) G )  ) (  B  ) (  B  ) ( trm_star )  )  ->
     sub G  ( (trm_abs e1 A e2) )   ( (trm_abs e1 A e2') )  (trm_prod e1 A B)
 | sub_app : forall (G:env) (e1 A e2 C e3 B:trm),
     sub G e1 e2 (trm_prod e3 B C) ->
     sub G A e3 B ->
     sub G (trm_app e1 A) (trm_app e2 A)  (open_trm_wrt_trm  C   A )
 | sub_prod : forall (G:env) (e A B A' B':trm),
     sub G A' A trm_star ->
      sub ( G ) ( e ) ( e ) ( A' )  ->
      sub ( G ) ( A ) ( A ) ( trm_star )  ->
      (    sub (  ( cons (bind_sub e A) G )  ) (  B  ) (  B  ) ( trm_star )   )  ->
      (  sub  ( cons (bind_sub e A') G )   B   B'  trm_star )  ->
     sub G  ( (trm_prod e A B) )   ( (trm_prod e A' B') )  trm_star
 | sub_castup : forall (G:env) (B e1 e2 A:trm),
      sub ( G ) ( B ) ( B ) ( trm_star )  ->
     sub G e1 e2 A ->
     reduct (List.length G + extra) B A ->
     sub G (trm_castup B e1) (trm_castup B e2) B
 | sub_castdn : forall (G:env) (e1 e2 B A:trm),
      sub ( G ) ( B ) ( B ) ( trm_star )  ->
     sub G e1 e2 A ->
     reduct (List.length G + extra) A B ->
     sub G (trm_castdn e1) (trm_castdn e2) B
 | sub_sub : forall (G:env) (e1 e2 B A:trm),
     sub G e1 e2 A ->
     sub G A B trm_star ->
     sub G e1 e2 B
with wf : env -> Prop :=
 | wf_nil :
     wf nil
 | wf_cons : forall (G:env) (e A:trm),
      sub ( G ) ( e ) ( e ) ( A )  ->
      sub ( G ) ( A ) ( A ) ( trm_star )  ->
     wf  ( cons (bind_sub e A) G ) .
End Ambient.
