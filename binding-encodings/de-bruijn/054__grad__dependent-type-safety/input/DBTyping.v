Require Export DBCore.
From Stdlib Require Import Lists.List.
Import ListNotations.

(* Telescope entries are written in the scope of their tail. *)
Definition D := list tm.
Definition context := list (usage * tm).
Definition scale (q : usage) (G : context) : context :=
  List.map (fun p => (qmul q (fst p), snd p)) G.
Fixpoint plus (G G' : context) : context :=
  match G, G' with
  | (p,A)::xs, (q,_)::ys => (qplus p q,A)::plus xs ys
  | _, _ => []
  end.
Inductive sub : D -> context -> context -> Prop :=
| sub_nil : sub [] [] []
| sub_cons : forall xs A p q G G', is_true (qleb p q) -> sub xs G G' ->
    sub (A::xs) ((p,A)::G) ((q,A)::G').

(* B was under one binder. Keep its outer variables and interpret its bound
   variable by arg in a scope enlarged by k. *)
Definition motive (k : nat) (B arg : tm) :=
  inst (fun i => match i with 0 => arg | S j => a_Var (k + j) end) B.

Section Rules.
Variable conv : nat -> tm -> tm -> Prop.
Inductive typing : D -> context -> tm -> tm -> Prop :=
| T_sub : forall d g h a A, typing d g a A -> sub d g h -> typing d h a A
| T_type : typing [] [] a_Type a_Type
| T_var : forall d g A, typing d g A a_Type ->
    typing (A::d) ((Lin,A)::scale Irr g) (a_Var 0) (ren S A)
| T_weak : forall d g h a B A, typing d g a B -> typing d h A a_Type ->
    typing (A::d) ((Irr,A)::g) (ren S a) (ren S B)
| T_pi : forall d g h q A B r, typing d g A a_Type ->
    typing (A::d) ((r,A)::h) B a_Type ->
    typing d (plus g h) (a_Pi q A B) a_Type
| T_lam : forall d g h q A a B,
    typing (A::d) ((q,A)::g) a B -> typing d h A a_Type ->
    typing d g (a_Lam q A a) (a_Pi q A B)
| T_app : forall d g h q a b A B,
    typing d g a (a_Pi q A B) -> typing d h b A ->
    typing d (plus g (scale q h)) (a_App a b) (open_body B b)
| T_conv : forall d g h a A B, typing d g a A -> typing d h B a_Type ->
    conv (length d) A B -> typing d g a B
| T_unit : typing [] [] a_TmUnit a_TyUnit
| T_Unit : typing [] [] a_TyUnit a_Type
| T_UnitE : forall d g h j a b r B B1, typing d g a a_TyUnit ->
    B1 = open_body B a_TmUnit -> typing d h b B1 ->
    typing (a_TyUnit::d) ((r,a_TyUnit)::j) B a_Type ->
    typing d (plus g h) (a_letunitB a b (a_Lam r a_TyUnit B)) (open_body B a)
| T_Box : forall d g q A, typing d g A a_Type -> typing d g (a_Box q A) a_Type
| T_box : forall d g q a A, typing d g a A -> typing d (scale q g) (a_box q a) (a_Box q A)
| T_letbox : forall d g h j a b r q A B, typing d g a (a_Box q A) ->
    typing (A::d) ((q,A)::h) b (motive 1 B (a_box q (a_Var 0))) ->
    typing (a_Box q A::d) ((r,a_Box q A)::j) B a_Type ->
    typing d (plus g h) (a_LetBoxB a b (a_Lam r (a_Box q A) B)) (open_body B a)
| T_sum : forall d g h A B, typing d g A a_Type -> typing d h B a_Type ->
    typing d (plus g h) (a_Sum A B) a_Type
| T_inj1 : forall d g h a A B, typing d g a A -> typing d h B a_Type ->
    typing d g (a_Inj1 a) (a_Sum A B)
| T_inj2 : forall d g h a A B, typing d g a B -> typing d h A a_Type ->
    typing d g (a_Inj2 a) (a_Sum A B)
| T_case : forall d q g h j a b1 b2 r A1 A2 B B1 B2,
    is_true (qleb Lin q) -> typing d g a (a_Sum A1 A2) ->
    B1 = motive 1 B (a_Inj1 (a_Var 0)) ->
    B2 = motive 1 B (a_Inj2 (a_Var 0)) ->
    typing d h b1 (a_Pi q A1 B1) -> typing d h b2 (a_Pi q A2 B2) ->
    typing (a_Sum A1 A2::d) ((r,a_Sum A1 A2)::j) B a_Type ->
    typing d (plus (scale q g) h) (a_Case q a b1 b2 (a_Lam r (a_Sum A1 A2) B))
      (open_body B a)
| T_Sigma : forall d g h q r A B, typing d g A a_Type ->
    typing (A::d) ((r,A)::h) B a_Type ->
    typing d (plus g h) (a_Sigma q A B) a_Type
| T_Tensor : forall d g h j q r a b A B, typing d g a A ->
    typing d h b (open_body B a) -> typing (A::d) ((r,A)::j) B a_Type ->
    typing d (plus (scale q g) h) (a_Tensor a b) (a_Sigma q A B)
| T_Spread : forall d g h j a b r A B q A1 A2,
    A = a_Sigma q A1 A2 -> typing d g a A ->
    typing (A1::d) ((q,A1)::h) b (a_Pi Lin A2 (motive 2 B (a_Tensor (a_Var 1) (a_Var 0)))) ->
    typing (A::d) ((r,A)::j) B a_Type ->
    typing d (plus g h) (a_Spread a b (a_Lam r A B)) (open_body B a).
End Rules.
