From Stdlib Require Import Arith Lia.
From Mctt.Core.Syntactic Require Import Syntax.

(* Candidate HOAS kernel for 027/028, checked against the original syntax.
   In M[σ], M has its own context. Only σ is in the current context.
   Keep the suspension as written, including identity or weakening. *)

Module Scope.

Fixpoint map_term (f : nat -> nat -> exp) (d : nat) (t : exp) : exp :=
  match t with
  | a_typ x0 => a_typ x0
  | a_nat => a_nat
  | a_zero => a_zero
  | a_succ x0 => a_succ (map_term f d x0)
  | a_natrec x0 x1 x2 x3 => a_natrec (map_term f (1 + d) x0) (map_term f d x1) (map_term f (2 + d) x2) (map_term f d x3)
  | a_pi x0 x1 => a_pi (map_term f d x0) (map_term f (1 + d) x1)
  | a_fn x0 x1 => a_fn (map_term f d x0) (map_term f (1 + d) x1)
  | a_app x0 x1 => a_app (map_term f d x0) (map_term f d x1)
  | a_sigma x0 x1 => a_sigma (map_term f d x0) (map_term f (1 + d) x1)
  | a_pair x0 x1 x2 x3 => a_pair (map_term f d x0) (map_term f d x1) (map_term f d x2) (map_term f (1 + d) x3)
  | a_fst x0 => a_fst (map_term f d x0)
  | a_snd x0 => a_snd (map_term f d x0)
  | a_eq x0 x1 x2 => a_eq (map_term f d x0) (map_term f d x1) (map_term f d x2)
  | a_refl x0 x1 => a_refl (map_term f d x0) (map_term f d x1)
  | a_eqrec x0 x1 x2 x3 x4 x5 => a_eqrec (map_term f d x0) (map_term f (3 + d) x1) (map_term f (1 + d) x2) (map_term f d x3) (map_term f d x4) (map_term f d x5)
  | a_var x0 => f d x0
  | a_sub x0 x1 => a_sub x0 (map_sub f d x1)
  end
with map_sub (f : nat -> nat -> exp) (d : nat) (t : sub) : sub :=
  match t with
  | a_id => a_id
  | a_weaken => a_weaken
  | a_compose x0 x1 => a_compose (map_sub f d x0) (map_sub f d x1)
  | a_extend x0 x1 => a_extend (map_sub f d x0) (map_term f d x1)
  end.
Fixpoint map_normal (f : nat -> nat -> ne) (d : nat) (t : nf) : nf :=
  match t with
  | nf_typ x0 => nf_typ x0
  | nf_nat => nf_nat
  | nf_zero => nf_zero
  | nf_succ x0 => nf_succ (map_normal f d x0)
  | nf_pi x0 x1 => nf_pi (map_normal f d x0) (map_normal f (1 + d) x1)
  | nf_fn x0 x1 => nf_fn (map_normal f d x0) (map_normal f (1 + d) x1)
  | nf_sigma x0 x1 => nf_sigma (map_normal f d x0) (map_normal f (1 + d) x1)
  | nf_pair x0 x1 x2 x3 => nf_pair (map_normal f d x0) (map_normal f d x1) (map_normal f d x2) (map_normal f (1 + d) x3)
  | nf_eq x0 x1 x2 => nf_eq (map_normal f d x0) (map_normal f d x1) (map_normal f d x2)
  | nf_refl x0 x1 => nf_refl (map_normal f d x0) (map_normal f d x1)
  | nf_neut x0 => nf_neut (map_neutral f d x0)
  end
with map_neutral (f : nat -> nat -> ne) (d : nat) (t : ne) : ne :=
  match t with
  | ne_natrec x0 x1 x2 x3 => ne_natrec (map_normal f (1 + d) x0) (map_normal f d x1) (map_normal f (2 + d) x2) (map_neutral f d x3)
  | ne_app x0 x1 => ne_app (map_neutral f d x0) (map_normal f d x1)
  | ne_fst x0 => ne_fst (map_neutral f d x0)
  | ne_snd x0 => ne_snd (map_neutral f d x0)
  | ne_var x0 => f d x0
  | ne_eqrec x0 x1 x2 x3 x4 x5 => ne_eqrec (map_normal f d x0) (map_normal f (3 + d) x1) (map_normal f (1 + d) x2) (map_normal f d x3) (map_normal f d x4) (map_neutral f d x5)
  end.

Definition shift_index (count depth index : nat) : nat :=
  if index <? depth then index else count + index.
Definition lift_term count t :=
  map_term (fun depth i => a_var (shift_index count depth i)) 0 t.
Definition lift_neutral count t :=
  map_neutral (fun depth i => ne_var (shift_index count depth i)) 0 t.

(* Substitutions for HOAS callbacks are distinct from object-level a_sub. *)
Definition term_slot (rho : nat -> exp) depth i :=
  if i <? depth then a_var i else lift_term depth (rho (i - depth)).
Definition neutral_slot (rho : nat -> ne) depth i :=
  if i <? depth then ne_var i else lift_neutral depth (rho (i - depth)).
Definition instantiate_term rho := map_term (term_slot rho) 0.
Definition instantiate_normal rho := map_normal (neutral_slot rho) 0.

(* Most-recent formal first. A callback may also reference outer variables. *)
Definition term_args arity (outer formals : nat -> exp) i :=
  if i <? arity then formals i else outer (i - arity).
Definition neutral_args arity (outer formals : nat -> ne) i :=
  if i <? arity then formals i else outer (i - arity).
Definition run_term arity (body : exp) outer formals :=
  instantiate_term (term_args arity outer formals) body.
Definition run_normal arity (body : nf) outer formals :=
  instantiate_normal (neutral_args arity outer formals) body.
Definition bind_term arity (f : (nat -> exp) -> (nat -> exp) -> exp) :=
  f (fun i => a_var (arity + i)) a_var.
Definition bind_normal arity (f : (nat -> ne) -> (nat -> ne) -> nf) :=
  f (fun i => ne_var (arity + i)) ne_var.

Scheme term_ind := Induction for exp Sort Prop
  with sub_ind := Induction for sub Sort Prop.
Combined Scheme term_sub_ind from term_ind, sub_ind.
Scheme normal_ind := Induction for nf Sort Prop
  with neutral_ind := Induction for ne Sort Prop.
Combined Scheme normal_neutral_ind from normal_ind, neutral_ind.

Lemma term_map_id f (H : forall d i, f d i = a_var i) :
  (forall t d, map_term f d t = t) /\ (forall s d, map_sub f d s = s).
Proof. apply term_sub_ind; intros; cbn; try rewrite H; f_equal; auto. Qed.
Lemma normal_map_id f (H : forall d i, f d i = ne_var i) :
  (forall t d, map_normal f d t = t) /\ (forall t d, map_neutral f d t = t).
Proof. apply normal_neutral_ind; intros; cbn; try rewrite H; f_equal; auto. Qed.

Lemma term_slot_id d i : term_slot a_var d i = a_var i.
Proof.
 unfold term_slot.
 destruct (i <? d) eqn:H; [reflexivity|].
 change (a_var (d + (i - d)) = a_var i).
 apply Nat.ltb_ge in H. f_equal. lia.
Qed.
Lemma neutral_slot_id d i : neutral_slot ne_var d i = ne_var i.
Proof.
 unfold neutral_slot.
 destruct (i <? d) eqn:H; [reflexivity|].
 change (ne_var (d + (i - d)) = ne_var i).
 apply Nat.ltb_ge in H. f_equal. lia.
Qed.
Lemma term_args_id k i : term_args k (fun n => a_var (k+n)) a_var i = a_var i.
Proof. unfold term_args; destruct (i <? k) eqn:H; [reflexivity|].
 apply Nat.ltb_ge in H; f_equal; lia. Qed.
Lemma neutral_args_id k i : neutral_args k (fun n => ne_var (k+n)) ne_var i = ne_var i.
Proof. unfold neutral_args; destruct (i <? k) eqn:H; [reflexivity|].
 apply Nat.ltb_ge in H; f_equal; lia. Qed.
Lemma bind_run_term k t : bind_term k (run_term k t) = t.
Proof.
 unfold bind_term,run_term,instantiate_term.
 assert (Id : forall d i,
   term_slot (term_args k (fun j => a_var (k+j)) a_var) d i = a_var i).
 { intros d i. transitivity (term_slot a_var d i).
   - unfold term_slot. now rewrite term_args_id.
   - apply term_slot_id. }
 apply (proj1 (term_map_id _ Id)).
Qed.
Lemma bind_run_normal k t : bind_normal k (run_normal k t) = t.
Proof.
 unfold bind_normal,run_normal,instantiate_normal.
 assert (Id : forall d i,
   neutral_slot (neutral_args k (fun j => ne_var (k+j)) ne_var) d i = ne_var i).
 { intros d i. transitivity (neutral_slot ne_var d i).
   - unfold neutral_slot. now rewrite neutral_args_id.
   - apply neutral_slot_id. }
 apply (proj1 (normal_map_id _ Id)).
Qed.

(* A callback denotes syntax only if it behaves like one fixed body on
   every collection of formal arguments and outer variables. *)
Definition term_body arity callback :=
  exists t, forall outer formals, callback outer formals = run_term arity t outer formals.
Definition normal_body arity callback :=
  exists t, forall outer formals, callback outer formals = run_normal arity t outer formals.

Lemma run_bind_term k callback :
  term_body k callback ->
  forall outer formals, run_term k (bind_term k callback) outer formals = callback outer formals.
Proof.
 intros [t H] outer formals.
 assert (B : bind_term k callback = t).
 { unfold bind_term at 1. rewrite H.
   change (bind_term k (run_term k t) = t). apply bind_run_term. }
 now rewrite B, H.
Qed.
Lemma run_bind_normal k callback :
  normal_body k callback ->
  forall outer formals, run_normal k (bind_normal k callback) outer formals = callback outer formals.
Proof.
 intros [t H] outer formals.
 assert (B : bind_normal k callback = t).
 { unfold bind_normal at 1. rewrite H.
   change (bind_normal k (run_normal k t) = t). apply bind_run_normal. }
 now rewrite B, H.
Qed.

Example weakening_suspension_keeps_its_subject :
  run_term 1 (a_sub (a_var 0) a_weaken) a_var (fun _ => a_zero) =
  a_sub (a_var 0) a_weaken.
Proof. reflexivity. Qed.
Example insertion_into_lambda_avoids_capture :
  run_term 1 (a_fn a_nat (a_app (a_var 1) (a_var 0))) a_var
    (fun _ => a_var 0) = a_fn a_nat (a_app (a_var 1) (a_var 0)).
Proof. reflexivity. Qed.
Example two_formals_in_succ_branch :
  run_term 2 (a_app (a_var 0) (a_var 1)) a_var
    (fun i => if i =? 0 then a_zero else a_succ a_zero) =
    a_app a_zero (a_succ a_zero).
Proof. reflexivity. Qed.
Example extension_instantiates_in_ambient_scope :
  run_term 1 (a_sub (a_var 0) (a_extend a_id (a_var 0))) a_var
    (fun _ => a_zero) = a_sub (a_var 0) (a_extend a_id a_zero).
Proof. reflexivity. Qed.
Example motive_keeps_binders_and_instantiates_the_outer_variable :
  run_normal 1 (nf_neut (ne_eqrec nf_nat (nf_neut (ne_var 3))
    (nf_neut (ne_var 0)) nf_zero nf_zero (ne_var 0)))
    ne_var (fun _ => ne_var 7) =
    nf_neut (ne_eqrec nf_nat (nf_neut (ne_var 10))
      (nf_neut (ne_var 0)) nf_zero nf_zero (ne_var 7)).
Proof. reflexivity. Qed.
Print Assumptions bind_run_term.
Print Assumptions bind_run_normal.
Print Assumptions run_bind_term.
Print Assumptions run_bind_normal.
End Scope.

