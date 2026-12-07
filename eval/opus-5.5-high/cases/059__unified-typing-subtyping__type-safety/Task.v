Set Implicit Arguments.

From TLC Require Import LibLN.
From Stdlib Require Import Lia.

Require Import Full_ott Full_Infra.

Implicit Types x : var.

(* ********************************************************************** *)
(** * Infrastructure *)

Fixpoint fv (t : trm) {struct t} : vars :=
  match t with
  | trm_var_b _ => \{}
  | trm_var_f x => \{x}
  | trm_star => \{}
  | trm_top => \{}
  | trm_app e1 e2 => fv e1 \u fv e2
  | trm_abs e1 A e2 => fv e1 \u fv A \u fv e2
  | trm_prod e A B => fv e \u fv A \u fv B
  | trm_castup A e => fv A \u fv e
  | trm_castdn e => fv e
  | trm_anno e A => fv e \u fv A
  end.

Fixpoint subst (z : var) (u : trm) (t : trm) {struct t} : trm :=
  match t with
  | trm_var_b n => trm_var_b n
  | trm_var_f x => If x = z then u else trm_var_f x
  | trm_star => trm_star
  | trm_top => trm_top
  | trm_app e1 e2 => trm_app (subst z u e1) (subst z u e2)
  | trm_abs e1 A e2 => trm_abs (subst z u e1) (subst z u A) (subst z u e2)
  | trm_prod e A B => trm_prod (subst z u e) (subst z u A) (subst z u B)
  | trm_castup A e => trm_castup (subst z u A) (subst z u e)
  | trm_castdn e => trm_castdn (subst z u e)
  | trm_anno e A => trm_anno (subst z u e) (subst z u A)
  end.

Fixpoint size (t : trm) {struct t} : nat :=
  match t with
  | trm_var_b _ => 1
  | trm_var_f _ => 1
  | trm_star => 1
  | trm_top => 1
  | trm_app e1 e2 => S (size e1 + size e2)
  | trm_abs e1 A e2 => S (size e1 + size A + size e2)
  | trm_prod e A B => S (size e + size A + size B)
  | trm_castup A e => S (size A + size e)
  | trm_castdn e => S (size e)
  | trm_anno e A => S (size e + size A)
  end.

Definition subst_bind (z : var) (u : trm) (b : binding) : binding :=
  match b with bind_sub e A => bind_sub (subst z u e) (subst z u A) end.

Definition fv_bind (b : binding) : vars :=
  match b with bind_sub e A => fv e \u fv A end.

Ltac gather_vars :=
  let A := gather_vars_with (fun x : vars => x) in
  let B := gather_vars_with (fun x : var => \{x}) in
  let C := gather_vars_with (fun x : env => dom x) in
  let D := gather_vars_with (fun x : trm => fv x) in
  constr:(A \u B \u C \u D).

Tactic Notation "pick_fresh" ident(x) :=
  let L := gather_vars in (pick_fresh_gen L x).

Tactic Notation "apply_fresh" constr(T) "as" ident(x) :=
  apply_fresh_base T gather_vars x.

Hint Constructors sub wf lc_trm reduct value ivalue : core.

Lemma size_open_var : forall t k x,
  size (open_trm_wrt_trm_rec k (trm_var_f x) t) = size t.
Proof.
  induction t; intros; simpl; try case_if; auto.
Qed.

Lemma size_pos : forall t, 0 < size t.
Proof. destruct t; simpl; lia. Qed.

Lemma open_rec_lc_core : forall t j v i u, i <> j ->
  open_trm_wrt_trm_rec j v t = open_trm_wrt_trm_rec i u (open_trm_wrt_trm_rec j v t) ->
  t = open_trm_wrt_trm_rec i u t.
Proof.
  induction t; introv Neq Equ; simpl in *; inversion Equ;
  f_equal*.
  case_nat*. case_nat*.
Qed.

Lemma open_rec_lc : forall t, lc_trm t -> forall k u,
  t = open_trm_wrt_trm_rec k u t.
Proof.
  induction 1; intros; simpl; f_equal*;
  pick_fresh x; apply (@open_rec_lc_core _ 0 (trm_var_f x)); auto;
  match goal with H: forall x5, x5 \notin _ -> forall k u, _ = _ |- _ =>
    apply H end; auto.
Qed.

Lemma subst_fresh : forall x t u, x \notin fv t -> subst x u t = t.
Proof.
  intros. induction t; simpl in *; notin_simpl; f_equal*.
  case_if*. subst. false. apply H. apply in_singleton_self.
Qed.

Lemma subst_open_rec : forall x u t1 t2 k, lc_trm u ->
  subst x u (open_trm_wrt_trm_rec k t2 t1) =
  open_trm_wrt_trm_rec k (subst x u t2) (subst x u t1).
Proof.
  intros. generalize dependent k. induction t1; intros; simpl; f_equal*.
  case_nat*. case_if*. apply* open_rec_lc.
Qed.

Lemma subst_open : forall x u t1 t2, lc_trm u ->
  subst x u (t1 ^^ t2) = (subst x u t1) ^^ (subst x u t2).
Proof. intros. apply* subst_open_rec. Qed.

Lemma subst_open_var : forall x y u t, y <> x -> lc_trm u ->
  (subst x u t) ^ y = subst x u (t ^ y).
Proof.
  introv Neq Wu. unfold open_trm_wrt_trm. rewrite* subst_open_rec.
  simpl. case_if*.
Qed.

Lemma subst_intro : forall x t u,
  x \notin fv t -> lc_trm u ->
  t ^^ u = subst x u (t ^ x).
Proof.
  introv Fr Wu. unfold open_trm_wrt_trm. rewrite* subst_open_rec.
  rewrite (@subst_fresh x t u Fr). simpl. case_if*.
Qed.

Lemma subst_lc : forall t x u, lc_trm t -> lc_trm u -> lc_trm (subst x u t).
Proof.
  induction 1; intros; simpl; auto.
  case_if*.
  apply_fresh lc_trm_abs as y; auto. rewrite* subst_open_var.
  apply_fresh lc_trm_prod as y; auto. rewrite* subst_open_var.
Qed.

Lemma fv_open_lower : forall y t k u,
  y \notin fv (open_trm_wrt_trm_rec k u t) -> y \notin fv t.
Proof.
  induction t; intros k u H; simpl in *; auto;
  repeat rewrite notin_union in *; intuition eauto.
Qed.

Lemma fv_open_upper : forall y t k u,
  y \notin fv t -> y \notin fv u -> y \notin fv (open_trm_wrt_trm_rec k u t).
Proof.
  induction t; intros; simpl in *; try case_if; auto.
Qed.

Lemma open_lc_body : forall L B u,
  (forall x, x \notin L -> lc_trm (B ^ x)) -> lc_trm u -> lc_trm (B ^^ u).
Proof.
  intros. pick_fresh x. rewrite* (@subst_intro x). apply* subst_lc.
Qed.

Lemma reduct_subst : forall x u t t', t --> t' -> lc_trm u ->
  subst x u t --> subst x u t'.
Proof.
  induction 1; intros; simpl; auto.
  rewrite* subst_open. apply reduct_beta; try apply* subst_lc.
  change (trm_abs (subst x u e3) (subst x u A) (subst x u e1))
    with (subst x u (trm_abs e3 A e1)). apply* subst_lc.
  apply reduct_app; auto. apply* subst_lc.
  apply reduct_castelim; apply* subst_lc.
Qed.

Lemma reduct_det : forall t t1 t2, t --> t1 -> t --> t2 -> t1 = t2.
Proof.
  intros t t1 t2 H1. generalize dependent t2.
  induction H1; intros t2 Hr; inversion Hr; subst; auto;
  try match goal with H: trm_abs _ _ _ --> _ |- _ => inversion H end;
  try match goal with H: trm_castup _ _ --> _ |- _ => inversion H end;
  f_equal; auto.
Qed.

(* ********************************************************************** *)
(** * Basic properties of the typing relation *)

Scheme sub_mut := Induction for sub Sort Prop
  with wf_mut := Induction for wf Sort Prop.
Combined Scheme sub_wf_mut from sub_mut, wf_mut.

Ltac lc_from_ih :=
  match goal with
  | IH: forall x5, x5 \notin _ -> _ /\ lc_trm (?e ^ x5) /\ _
    |- lc_trm (?e ^ ?y) => forwards* (?&?&?): (IH y)
  | IH: forall x5, x5 \notin _ -> _ /\ _ /\ lc_trm (?e ^ x5)
    |- lc_trm (?e ^ ?y) => forwards* (?&?&?): (IH y)
  end.

Lemma sub_regular : forall E t1 t2 T, sub E t1 t2 T ->
  wf E /\ lc_trm t1 /\ lc_trm t2.
Proof.
  induction 1; try solve [intuition auto].
  - split. intuition auto. split.
    apply_fresh lc_trm_abs as y; intuition auto; lc_from_ih.
    apply_fresh lc_trm_abs as y; intuition auto; lc_from_ih.
  - split. intuition auto. split.
    apply_fresh lc_trm_prod as y; intuition auto; lc_from_ih.
    apply_fresh lc_trm_prod as y; intuition auto; lc_from_ih.
Qed.

Lemma sub_wf : forall E t1 t2 T, sub E t1 t2 T -> wf E.
Proof. introv H. destruct (sub_regular H) as (?&?&?); auto. Qed.

Lemma sub_lc_l : forall E t1 t2 T, sub E t1 t2 T -> lc_trm t1.
Proof. introv H. destruct (sub_regular H) as (?&?&?); auto. Qed.

Lemma sub_lc_r : forall E t1 t2 T, sub E t1 t2 T -> lc_trm t2.
Proof. introv H. destruct (sub_regular H) as (?&?&?); auto. Qed.


Lemma sub_refl_l : forall E t1 t2 T, sub E t1 t2 T -> sub E t1 t1 T.
Proof.
  induction 1; eauto.
  - apply* sub_var_refl. apply* sub_wf.
Qed.

Lemma wf_push_inv : forall E x c A,
  wf (E & x ~ bind_sub c A) ->
  sub E c c A /\ sub E A A trm_star /\ x # E.
Proof.
  introv H. inversion H as [HE|G y e A0 H1 H2 H3 HE].
  - false. apply* empty_push_inv.
  - destruct (eq_push_inv HE) as [? [Hb ?]]. inversion Hb. subst. auto.
Qed.

Lemma wf_concat_inv : forall E F, wf (E & F) -> wf E.
Proof.
  intros E F. induction F using env_ind; intros.
  - rewrite concat_empty_r in H. auto.
  - rewrite concat_assoc in H. destruct v.
    apply IHF. apply wf_push_inv in H. destruct H as [H _].
    apply* sub_wf.
Qed.

Lemma wf_ok : forall E, wf E -> ok E.
Proof.
  intros E. induction E using env_ind; intros H.
  - apply ok_empty.
  - destruct v. apply wf_push_inv in H. destruct H as (?&?&?).
    apply* ok_push. apply IHE. apply* sub_wf.
Qed.

Ltac weaken_binder :=
  match goal with
  | IH: forall x5, x5 \notin _ -> forall G, _ = _ -> _ ->
        sub _ (?a ^ x5) (?b ^ x5) _
    |- sub _ (?a ^ ?y) (?b ^ ?y) _ =>
      rewrite <- concat_assoc; apply IH;
      [ auto | rewrite concat_assoc; auto
      | rewrite concat_assoc; apply wf_cons; auto ]
  end.

Lemma sub_weaken : forall E F G t1 t2 T,
  sub (E & G) t1 t2 T -> wf (E & F & G) -> sub (E & F & G) t1 t2 T.
Proof.
  introv H. remember (E & G) as EG. gen G.
  induction H; intros G0 EQ W; subst; eauto.
  - apply* sub_var_refl. apply* binds_weaken. apply* wf_ok.
  - apply* sub_var_trans. apply* binds_weaken. apply* wf_ok.
  - apply_fresh sub_abs as y; auto; weaken_binder.
  - apply_fresh sub_prod as y; auto; weaken_binder.
    eapply sub_refl_l. apply* IHsub1.
Qed.

Lemma sub_weaken_r : forall E F t1 t2 T,
  sub E t1 t2 T -> wf (E & F) -> sub (E & F) t1 t2 T.
Proof.
  introv H W. assert (sub (E & F & empty) t1 t2 T) as H'.
  apply sub_weaken; rewrite* concat_empty_r.
  rewrite* concat_empty_r in H'.
Qed.


Ltac inst_closed :=
  repeat match goal with
  | IH: forall y:var, y # ?G -> _, Hf: ?y # ?G |- _ =>
      destruct (IH y Hf) as (?&?&?&?); clear IH
  end.

Lemma closed_mut :
  (forall E t1 t2 T, sub E t1 t2 T -> forall y, y # E ->
     y \notin fv t1 /\ y \notin fv t2 /\ y \notin fv T /\
     (forall z c A, binds z (bind_sub c A) E -> y \notin fv c /\ y \notin fv A)) /\
  (forall E, wf E -> forall y z c A, binds z (bind_sub c A) E -> y # E ->
     y \notin fv c /\ y \notin fv A).
Proof.
  apply sub_wf_mut; intros; simpl in *; repeat rewrite notin_union.
  - splits; auto. intros. apply* H.
  - assert (y <> x5). intro; subst. apply (binds_fresh_inv b H0).
    destruct (H y _ _ _ b H0). rewrite notin_singleton. splits; auto.
    intros. apply* H.
  - assert (y <> x5). intro; subst. apply (binds_fresh_inv b H0).
    destruct (H y H0) as (?&?&?&?). rewrite notin_singleton. auto.
  - inst_closed. auto.
  - inst_closed. auto.
  - pick_fresh x.
    assert (Hy: y # G & x ~ bind_sub e1 A).
      rewrite dom_push. rewrite notin_union. split; auto.
    destruct (H1 x ltac:(auto) y Hy) as (Ha&Hb&Hc&_).
    apply fv_open_lower in Ha. apply fv_open_lower in Hb.
    apply fv_open_lower in Hc. inst_closed. auto.
  - inst_closed. simpl in *. repeat rewrite notin_union in *.
    intuition auto. apply* fv_open_upper.
  - pick_fresh x.
    assert (Hy: y # G & x ~ bind_sub e A).
      rewrite dom_push. rewrite notin_union. split; auto.
    assert (Hy': y # G & x ~ bind_sub e' A').
      rewrite dom_push. rewrite notin_union. split; auto.
    destruct (H2 x ltac:(auto) y Hy) as (Ha&_&_&_).
    destruct (H3 x ltac:(auto) y Hy') as (_&Hb&_&_).
    apply fv_open_lower in Ha. apply fv_open_lower in Hb.
    inst_closed. auto.
  - inst_closed. auto.
  - inst_closed. auto.
  - inst_closed. auto.
  - false. apply (binds_empty_inv H).
  - rewrite dom_push in H2. rewrite notin_union in H2. destruct H2 as [Hyx Hy].
    destruct (binds_push_inv H1) as [[? Hb]|[? Hb]].
    + inversion Hb; subst. inst_closed. auto.
    + inst_closed. eauto.
Qed.

Lemma wf_binds_closed : forall E z c A y,
  wf E -> binds z (bind_sub c A) E -> y # E ->
  y \notin fv c /\ y \notin fv A.
Proof. intros. apply (proj2 closed_mut E H y z c A H0 H1). Qed.

Lemma wf_push_closed : forall E x c A F,
  wf (E & x ~ bind_sub c A & F) -> x \notin fv c /\ x \notin fv A.
Proof.
  intros. apply wf_concat_inv in H. apply wf_push_inv in H.
  destruct H as (H&_&Hx).
  destruct ((proj1 closed_mut) _ _ _ _ H x Hx) as (?&_&?&_). auto.
Qed.

Lemma wf_left_closed : forall E x v F z c A,
  wf (E & x ~ v & F) -> binds z (bind_sub c A) E ->
  x \notin fv c /\ x \notin fv A.
Proof.
  intros. apply wf_concat_inv in H. destruct v.
  forwards (_&_&Hx): wf_push_inv H.
  apply wf_concat_inv in H. apply (wf_binds_closed H H0 Hx).
Qed.

(* ********************************************************************** *)
(** * Chains of subtyping at sort star, and inversion lemmas *)

Inductive chain (E : env) : trm -> trm -> Prop :=
  | chain_refl : forall X, chain E X X
  | chain_step : forall X Y Z,
      sub E X Y trm_star -> chain E Y Z -> chain E X Z.

Hint Constructors chain : core.

Lemma chain_snoc : forall E X Y Z,
  chain E X Y -> sub E Y Z trm_star -> chain E X Z.
Proof. induction 1; intros; eauto. Qed.

Lemma sub_chain : forall E a b X Y,
  sub E a b X -> chain E X Y -> sub E a b Y.
Proof. introv H C. gen a b. induction C; intros; eauto. Qed.

Lemma inv_var_typ : forall E x Y T, sub E (trm_var_f x) Y T ->
  exists c A, binds x (bind_sub c A) E /\ chain E A T.
Proof.
  introv H. remember (trm_var_f x) as X.
  induction H; inverts HeqX; eauto.
  destruct IHsub1 as (c&A0&?&?); auto. exists c A0. split*.
  eapply chain_snoc; eassumption.
Qed.

Lemma inv_var_r : forall E x Y T, sub E (trm_var_f x) Y T ->
  Y = trm_var_f x \/ Y = trm_top \/
  exists c A, binds x (bind_sub c A) E /\ sub E c Y A.
Proof.
  introv H. remember (trm_var_f x) as X.
  induction H; inverts HeqX; eauto 6.
Qed.

Lemma inv_star_typ : forall E Y T, sub E trm_star Y T -> chain E trm_star T.
Proof.
  introv H. remember trm_star as X.
  induction H; inverts HeqX; eauto.
  eapply chain_snoc; [apply IHsub1; auto | eassumption].
Qed.

Lemma inv_star_r : forall E Y T, sub E trm_star Y T ->
  Y = trm_star \/ Y = trm_top.
Proof.
  introv H. remember trm_star as X.
  induction H; inverts HeqX; eauto.
Qed.

Lemma inv_top_r : forall E Y T, sub E trm_top Y T -> Y = trm_top.
Proof.
  introv H. remember trm_top as X.
  induction H; inverts HeqX; eauto.
Qed.

Lemma inv_abs_typ : forall E c C b Y T, sub E (trm_abs c C b) Y T ->
  exists L D, chain E (trm_prod c C D) T /\
    (forall x, x \notin L ->
       sub (E & x ~ bind_sub c C) (b ^ x) (b ^ x) (D ^ x)) /\
    (forall x, x \notin L ->
       sub (E & x ~ bind_sub c C) (D ^ x) (D ^ x) trm_star) /\
    sub E c c C /\ sub E C C trm_star.
Proof.
  introv H. remember (trm_abs c C b) as X.
  induction H; inverts HeqX; eauto.
  - exists L B. splits; auto. intros. apply* sub_refl_l.
  - destruct IHsub1 as (L&D&?&?&?&?&?); auto.
    exists L D. splits; auto. eapply chain_snoc; eassumption.
Qed.

Lemma inv_abs_r : forall E c C b Y T, sub E (trm_abs c C b) Y T ->
  Y = trm_top \/ exists L b' D, Y = trm_abs c C b' /\
    (forall x, x \notin L ->
       sub (E & x ~ bind_sub c C) (b ^ x) (b' ^ x) (D ^ x)) /\
    chain E (trm_prod c C D) T.
Proof.
  introv H. remember (trm_abs c C b) as X.
  induction H; inverts HeqX; eauto.
  - right. exists L e2' B. splits; auto.
  - destruct IHsub1 as [?|(L&b'&D&?&?&?)]; auto.
    right. exists L b' D. splits; auto. eapply chain_snoc; eassumption.
Qed.

Lemma inv_app_typ : forall E e a Y T, sub E (trm_app e a) Y T ->
  exists c D C, sub E e e (trm_prod c D C) /\ sub E a c D /\
    chain E (C ^^ a) T.
Proof.
  introv H. remember (trm_app e a) as X.
  induction H; inverts HeqX; eauto.
  - exists e3 B C. splits; auto. apply* sub_refl_l.
  - destruct IHsub1 as (c&D&C&?&?&?); auto.
    exists c D C. splits; auto. eapply chain_snoc; eassumption.
Qed.

Lemma inv_app_r : forall E e a Y T, sub E (trm_app e a) Y T ->
  Y = trm_top \/ exists e' c D C, Y = trm_app e' a /\
    sub E e e' (trm_prod c D C).
Proof.
  introv H. remember (trm_app e a) as X.
  induction H; inverts HeqX; eauto 8.
Qed.

Lemma inv_prod_typ : forall E c A B Y T, sub E (trm_prod c A B) Y T ->
  chain E trm_star T.
Proof.
  introv H. remember (trm_prod c A B) as X.
  induction H; inverts HeqX; eauto.
  eapply chain_snoc; [apply IHsub1; auto | eassumption].
Qed.

Lemma inv_prod_r : forall E c A B Y T, sub E (trm_prod c A B) Y T ->
  Y = trm_top \/ exists L c' A' B', Y = trm_prod c' A' B' /\
    sub E A' A trm_star /\ sub E c' c A /\
    (forall x, x \notin L ->
       sub (E & x ~ bind_sub c' A') (B ^ x) (B' ^ x) trm_star) /\
    sub E c' c' A'.
Proof.
  introv H. remember (trm_prod c A B) as X.
  induction H; inverts HeqX; eauto.
  right. exists L e' A' B'. splits; auto.
Qed.

Lemma inv_castup_typ : forall E A0 e Y T, sub E (trm_castup A0 e) Y T ->
  exists A1, sub E e e A1 /\ A0 --> A1 /\ chain E A0 T /\
    sub E A0 A0 trm_star.
Proof.
  introv H. remember (trm_castup A0 e) as X.
  induction H; inverts HeqX; eauto.
  - exists A. splits; auto. apply* sub_refl_l.
  - destruct IHsub1 as (A1&?&?&?&?); auto.
    exists A1. splits; auto. eapply chain_snoc; eassumption.
Qed.

Lemma inv_castup_r : forall E A0 e Y T, sub E (trm_castup A0 e) Y T ->
  Y = trm_top \/ exists e' A1, Y = trm_castup A0 e' /\
    sub E e e' A1 /\ A0 --> A1 /\ chain E A0 T.
Proof.
  introv H. remember (trm_castup A0 e) as X.
  induction H; inverts HeqX; eauto 7.
  destruct IHsub1 as [?|(e'&A1&?&?&?&?)]; auto.
  right. exists e' A1. splits; auto. eapply chain_snoc; eassumption.
Qed.

Lemma inv_castdn_typ : forall E e Y T, sub E (trm_castdn e) Y T ->
  exists A1 B1, sub E e e A1 /\ A1 --> B1 /\ sub E B1 B1 trm_star /\
    chain E B1 T.
Proof.
  introv H. remember (trm_castdn e) as X.
  induction H; inverts HeqX; eauto.
  - exists A B. splits; auto. apply* sub_refl_l.
  - destruct IHsub1 as (A1&B1&?&?&?&?); auto.
    exists A1 B1. splits; auto. eapply chain_snoc; eassumption.
Qed.

Lemma inv_castdn_r : forall E e Y T, sub E (trm_castdn e) Y T ->
  Y = trm_top \/ exists e' A1, Y = trm_castdn e' /\ sub E e e' A1.
Proof.
  introv H. remember (trm_castdn e) as X.
  induction H; inverts HeqX; eauto 6.
Qed.

(* ********************************************************************** *)
(** * Retyping *)

Lemma sub_retype : forall E a b B, sub E a b B ->
  forall A, sub E a a A -> sub E a b A.
Proof.
  induction 1; intros A0 Ha; auto.
  - destruct (inv_var_typ Ha) as (c&A1&Hb&Hc).
    forwards Heq: binds_functional H Hb. inverts Heq.
    apply sub_chain with A1; auto. apply* sub_var_trans.
  - destruct (inv_abs_typ Ha) as (L'&D&Hch&Hb&HD&Hc&HC).
    apply sub_chain with (trm_prod e1 A D); auto.
    apply_fresh sub_abs as y; auto.
  - destruct (inv_app_typ Ha) as (c&D&C0&He&Ha'&Hch).
    apply sub_chain with (C0 ^^ A); auto.
    apply sub_app with c D; auto.
  - forwards Hch: inv_prod_typ Ha.
    apply sub_chain with trm_star; auto.
    apply sub_prod with (L := L); auto.
  - destruct (inv_castup_typ Ha) as (A1&He&Hr&Hch&HB).
    apply sub_chain with B; auto.
    apply sub_castup with A1; auto.
  - destruct (inv_castdn_typ Ha) as (A1&B1&He&Hr&HB1&Hch).
    apply sub_chain with B1; auto.
    apply sub_castdn with A1; auto.
Qed.

(* ********************************************************************** *)
(** * Narrowing (relative to transitivity at the bound) *)

Definition trans_at (e2 : trm) := forall E e1 A e3 B,
  sub E e1 e2 A -> sub E e2 e3 B -> sub E e1 e3 A.

Lemma empty_middle_inv : forall E x (v : binding) F,
  empty = E & x ~ v & F -> False.
Proof.
  intros. destruct (env_case F) as [->|(y&w&F'&->)].
  - rewrite concat_empty_r in H. apply* empty_push_inv.
  - rewrite concat_assoc in H. apply* empty_push_inv.
Qed.

Lemma fresh_mid_change : forall y E x (v w : binding) F,
  y # E & x ~ v & F -> y # E & x ~ w & F.
Proof.
  intros. repeat rewrite dom_concat in *. repeat rewrite dom_push in *.
  auto.
Qed.

Lemma sub_weaken_mid : forall E G F t1 t2 T,
  sub E t1 t2 T -> wf (E & G & F) -> sub (E & G & F) t1 t2 T.
Proof.
  intros. rewrite <- concat_assoc in *. apply* sub_weaken_r.
Qed.

Lemma wf_mid_cases : forall G y (b : binding) E x v F,
  G & y ~ b = E & x ~ v & F ->
  (F = empty /\ G = E /\ y = x /\ b = v) \/
  (exists F', F = F' & y ~ b /\ G = E & x ~ v & F').
Proof.
  intros. destruct (env_case F) as [->|(z&w&F'&->)].
  - rewrite concat_empty_r in H. destruct (eq_push_inv H) as (?&?&?).
    left. subst. auto.
  - rewrite concat_assoc in H. destruct (eq_push_inv H) as (?&?&?).
    right. subst. eauto.
Qed.

Lemma binds_mid_change : forall z (b : binding) E x v w F,
  binds z b (E & x ~ v & F) -> z <> x -> binds z b (E & x ~ w & F).
Proof.
  intros. destruct (binds_middle_inv H) as [?|[(?&?&?)|(?&?&?)]].
  - apply* binds_concat_right.
  - false.
  - apply* binds_concat_left.
Qed.

Lemma narrowing_mut : forall c' A' c'' A'' E0 x,
  trans_at c' -> sub E0 c'' c' A'' -> sub E0 A'' A' trm_star ->
  (forall E t1 t2 T, sub E t1 t2 T -> forall F,
     E = E0 & x ~ bind_sub c' A' & F ->
     sub (E0 & x ~ bind_sub c'' A'' & F) t1 t2 T) /\
  (forall E, wf E -> forall F,
     E = E0 & x ~ bind_sub c' A' & F ->
     wf (E0 & x ~ bind_sub c'' A'' & F)).
Proof.
  introv HT Hc HA. apply sub_wf_mut; intros; subst.
  - apply sub_ax. apply* H.
  - forwards W: H F. auto.
    tests Ex: (x5 = x).
    + forwards Hb: binds_middle_eq_inv b. apply* wf_ok. inverts Hb.
      apply sub_sub with A''.
      apply* sub_var_refl. apply* binds_middle_eq.
        destruct (ok_middle_inv (wf_ok W)). auto.
      apply* sub_weaken_mid.
    + apply* sub_var_refl. apply* binds_mid_change.
  - forwards S: H F. auto. forwards W: sub_wf S.
    tests Ex: (x5 = x).
    + forwards Hb: binds_middle_eq_inv b. apply wf_ok. apply* sub_wf.
      inverts Hb.
      apply sub_sub with A''.
      apply sub_var_trans with c''.
        apply* binds_middle_eq. destruct (ok_middle_inv (wf_ok W)). auto.
        apply (HT _ _ _ _ A'). apply* sub_weaken_mid. auto.
      apply* sub_weaken_mid.
    + apply* sub_var_trans. apply* binds_mid_change.
  - apply* sub_top.
  - apply* sub_top_refl.
  - apply_fresh sub_abs as y; auto.
    + rewrite <- concat_assoc. apply H1; auto. rewrite* concat_assoc.
    + rewrite <- concat_assoc. apply H2; auto. rewrite* concat_assoc.
  - apply* sub_app.
  - apply_fresh sub_prod as y; auto.
    + rewrite <- concat_assoc. apply H2; auto. rewrite* concat_assoc.
    + rewrite <- concat_assoc. apply H3; auto. rewrite* concat_assoc.
  - apply* sub_castup.
  - apply* sub_castdn.
  - apply* sub_sub.
  - false. apply* empty_middle_inv.
  - destruct (wf_mid_cases H1) as [(->&->&->&Hb)|(F'&->&->)].
    + inverts Hb. rewrite concat_empty_r. apply wf_cons.
      apply* sub_refl_l. apply* sub_refl_l. auto.
    + rewrite concat_assoc. apply wf_cons; auto;
      try apply* fresh_mid_change.
Qed.

Lemma narrowing : forall c' A' c'' A'' E0 x t1 t2 T,
  trans_at c' -> sub E0 c'' c' A'' -> sub E0 A'' A' trm_star ->
  sub (E0 & x ~ bind_sub c' A') t1 t2 T ->
  sub (E0 & x ~ bind_sub c'' A'') t1 t2 T.
Proof.
  intros. rewrite <- (concat_empty_r (E0 & x ~ bind_sub c'' A'')).
  apply* (proj1 (narrowing_mut x H H0 H1)). rewrite* concat_empty_r.
Qed.

(* ********************************************************************** *)
(** * Transitivity *)

Lemma size_open_var' : forall t x, size (t ^ x) = size t.
Proof. intros. apply size_open_var. Qed.

Lemma trans_aux : forall n e2, size e2 < n -> trans_at e2.
Proof.
  induction n; intros e2 Hs. lia.
  unfold trans_at. intros E e1 A e9 B9 H1. gen e9 B9. revert Hs.
  induction H1; intros Hs e9 B9 Hsec; simpl in Hs.
  - destruct (inv_star_r Hsec) as [->| ->]; auto.
  - destruct (inv_var_r Hsec) as [->|[->|(c&A1&Hb&Hc)]].
    + eauto.
    + apply sub_top. eauto.
    + forwards Heq: binds_functional H0 Hb. inverts Heq.
      apply* sub_var_trans.
  - apply sub_var_trans with e1; auto. apply* IHsub.
  - rewrite (inv_top_r Hsec). auto.
  - rewrite (inv_top_r Hsec). auto.
  - destruct (inv_abs_r Hsec) as [->|(L'&b''&D'&->&Hb&_)].
    + apply sub_top. apply_fresh sub_abs as y; auto.
      apply sub_refl_l with (e2' ^ y). auto.
    + apply_fresh sub_abs as y; auto.
      apply (IHn (e2' ^ y)) with (B := D' ^ y).
      rewrite size_open_var'. lia. auto. auto.
  - destruct (inv_app_r Hsec) as [->|(e'&c&D&C0&->&He)].
    + apply sub_top. apply sub_app with e3 B; auto. apply* sub_refl_l.
    + apply sub_app with e3 B; auto.
      apply (IHn e2) with (B := trm_prod c D C0); auto. lia.
  - destruct (inv_prod_r Hsec) as [->|(L'&c''&A''&B''&->&HA''&Hc''&HB''&Hc''')].
    + apply sub_top. apply_fresh sub_prod as y; auto.
    + assert (T1: trans_at A'). apply IHn. lia.
      assert (T2: trans_at e'). apply IHn. lia.
      apply_fresh sub_prod as y; auto.
      * apply (T1 _ _ _ _ trm_star); auto.
      * apply sub_sub with A'; auto. apply (T2 _ _ _ _ A); auto.
      * apply (IHn (B' ^ y)) with (B := trm_star).
        rewrite size_open_var'. lia.
        apply narrowing with (c' := e') (A' := A'); auto.
        apply* sub_retype.
        auto.
  - destruct (inv_castup_r Hsec) as [->|(e'&A1&->&He&_&_)].
    + apply sub_top. apply sub_castup with A; auto. apply* sub_refl_l.
    + apply sub_castup with A; auto.
      apply (IHn e2) with (B := A1); auto. lia.
  - destruct (inv_castdn_r Hsec) as [->|(e'&A1&->&He)].
    + apply sub_top. apply sub_castdn with A; auto. apply* sub_refl_l.
    + apply sub_castdn with A; auto.
      apply (IHn e2) with (B := A1); auto. lia.
  - apply sub_sub with A; auto. apply* IHsub1.
Qed.

Lemma sub_trans : forall e2, trans_at e2.
Proof. intros. apply (@trans_aux (S (size e2))). lia. Qed.

Lemma chain_collapse : forall E X Y, chain E X Y ->
  X = Y \/ sub E X Y trm_star.
Proof.
  induction 1; auto.
  destruct IHchain as [->|?]; auto.
  right. apply* sub_trans.
Qed.

(* ********************************************************************** *)
(** * Substitution *)

Lemma env_map_push_eq : forall (E0 F : env) x a y e A,
  E0 & map (subst_bind x a) F & y ~ bind_sub (subst x a e) (subst x a A) =
  E0 & map (subst_bind x a) (F & y ~ bind_sub e A).
Proof. intros. rewrite map_push. rewrite concat_assoc. reflexivity. Qed.

Lemma subst_mut : forall c D E0 x a, sub E0 a c D ->
  (forall E t1 t2 T, sub E t1 t2 T -> forall F,
     E = E0 & x ~ bind_sub c D & F ->
     sub (E0 & map (subst_bind x a) F)
         (subst x a t1) (subst x a t2) (subst x a T)) /\
  (forall E, wf E -> forall F,
     E = E0 & x ~ bind_sub c D & F ->
     wf (E0 & map (subst_bind x a) F)).
Proof.
  introv Ha. forwards La: sub_lc_l Ha.
  apply sub_wf_mut; intros; subst; simpl.
  - apply sub_ax. apply* H.
  - forwards W: H F. auto. case_if.
    + subst x5. forwards Hb: binds_middle_eq_inv b. apply* wf_ok. inverts Hb.
      forwards (_&Hx): wf_push_closed w. rewrite* subst_fresh.
      rewrite <- (concat_empty_r E0) in Ha.
      apply sub_weaken with (F := map (subst_bind x a) F) in Ha.
      rewrite concat_empty_r in Ha. apply* sub_refl_l.
      rewrite* concat_empty_r.
    + destruct (binds_middle_inv b) as [Hb|[(?&?&?)|(Hf&?&Hb)]].
      * apply sub_var_refl with (e := subst x a e); auto.
        apply binds_concat_right.
        apply (binds_map (subst_bind x a) Hb).
      * false.
      * forwards (Hx1&Hx2): wf_left_closed w Hb.
        rewrite (subst_fresh _ _ Hx2). apply sub_var_refl with (e := e); auto;
        try (apply* binds_concat_left; rewrite* dom_map).
  - forwards S: H F. auto. forwards W: sub_wf S. forwards W0: sub_wf s.
    case_if.
    + subst x5. forwards Hb: binds_middle_eq_inv b. apply* wf_ok. inverts Hb.
      forwards (Hx1&Hx2): wf_push_closed W0.
      rewrite (subst_fresh _ _ Hx1) in S. rewrite (subst_fresh _ _ Hx2) in *.
      apply (@sub_trans c _ _ _ _ D). apply sub_weaken_r; auto. exact S.
    + destruct (binds_middle_inv b) as [Hb|[(?&?&?)|(Hf&?&Hb)]].
      * apply sub_var_trans with (e1 := subst x a e1); auto.
        apply binds_concat_right.
        apply (binds_map (subst_bind x a) Hb).
      * false.
      * forwards (Hx1&Hx2): wf_left_closed W0 Hb.
        rewrite (subst_fresh _ _ Hx1) in S. rewrite (subst_fresh _ _ Hx2) in *.
        apply sub_var_trans with (e1 := e1); auto;
        try (apply* binds_concat_left; rewrite* dom_map).
  - apply* sub_top.
  - apply* sub_top_refl.
  - apply_fresh sub_abs as y; auto.
    + assert (Neq: y <> x) by auto.
      repeat rewrite (subst_open_var _ Neq La).
      rewrite env_map_push_eq. apply H1; auto; try rewrite* concat_assoc.
    + assert (Neq: y <> x) by auto.
      repeat rewrite (subst_open_var _ Neq La).
      rewrite env_map_push_eq. apply H2; auto; try rewrite* concat_assoc.
  - rewrite subst_open by exact La.
    apply sub_app with (subst x a e3) (subst x a B).
    apply* H. apply* H0.
  - apply_fresh sub_prod as y; auto.
    + assert (Neq: y <> x) by auto.
      repeat rewrite (subst_open_var _ Neq La).
      rewrite env_map_push_eq. apply H2; auto; try rewrite* concat_assoc.
    + assert (Neq: y <> x) by auto.
      repeat rewrite (subst_open_var _ Neq La).
      rewrite env_map_push_eq. apply H3; auto; try rewrite* concat_assoc.
  - apply sub_castup with (subst x a A); auto. apply* reduct_subst.
  - apply sub_castdn with (subst x a A); auto. apply* reduct_subst.
  - apply sub_sub with (subst x a A). apply* H. apply* H0.
  - false. apply* empty_middle_inv.
  - destruct (wf_mid_cases H1) as [(->&->&->&Hb)|(F'&->&->)].
    + rewrite map_empty. rewrite concat_empty_r. apply* sub_wf.
    + rewrite concat_assoc_map_push. simpl. apply wf_cons.
      apply* H. apply* H0.
      repeat rewrite dom_concat in *. repeat rewrite dom_push in *.
      rewrite dom_map. auto.
Qed.

Lemma sub_subst : forall E x c D t1 t2 T a,
  sub (E & x ~ bind_sub c D) t1 t2 T -> sub E a c D ->
  sub E (subst x a t1) (subst x a t2) (subst x a T).
Proof.
  intros. assert (H1 := proj1 (subst_mut x H0) _ _ _ _ H empty).
  rewrite map_empty in H1. repeat rewrite concat_empty_r in H1. apply* H1.
Qed.

Lemma sub_subst_open : forall L E c D t1 t2 T a,
  (forall x, x \notin L ->
     sub (E & x ~ bind_sub c D) (t1 ^ x) (t2 ^ x) (T ^ x)) ->
  sub E a c D ->
  sub E (t1 ^^ a) (t2 ^^ a) (T ^^ a).
Proof.
  intros. forwards La: sub_lc_l H0. pick_fresh y.
  rewrite (@subst_intro y t1), (@subst_intro y t2), (@subst_intro y T); auto.
  apply* sub_subst.
Qed.

Lemma sub_subst_open_star : forall L E c D t1 t2 a,
  (forall x, x \notin L ->
     sub (E & x ~ bind_sub c D) (t1 ^ x) (t2 ^ x) trm_star) ->
  sub E a c D ->
  sub E (t1 ^^ a) (t2 ^^ a) trm_star.
Proof.
  intros. forwards La: sub_lc_l H0. pick_fresh y.
  rewrite (@subst_intro y t1), (@subst_intro y t2); auto.
  change trm_star with (subst y a trm_star).
  apply* sub_subst.
Qed.

(* ********************************************************************** *)
(** * Subject reduction *)

Inductive th : trm -> Prop :=
  | th_top : th trm_top
  | th_app : forall e a, th e -> th (trm_app e a)
  | th_castdn : forall e, th e -> th (trm_castdn e).

Hint Constructors th : core.

Lemma th_noreduce : forall t, th t -> forall t', t --> t' -> False.
Proof.
  induction 1; intros t' R; inversion R; subst; eauto.
  inversion H. inversion H.
Qed.

Lemma sr_aux : forall n E X Y T, sub E X Y T -> size X < n ->
  forall X', X --> X' ->
  (exists Y', Y --> Y' /\ sub E X' Y' T) \/ th Y.
Proof.
  induction n; introv H Hs. lia.
  induction H; intros X' R; simpl in Hs;
    try solve [inversion R | right; auto].
  - inversion R as [c0 D0 b a0 Hl1 Hl2 Hl3 Hl4 | e0 a0 e1' Hl Hr | |];
      subst.
    + destruct (inv_abs_r H) as [->|(L'&b'&D'&->&Hb&Hch)]. right; auto.
      left. exists (b' ^^ A). split.
      * forwards Lr: sub_lc_r H. inversion Lr; subst.
        apply reduct_beta; auto.
      * destruct (chain_collapse Hch) as [Heq|Hsp].
        { inverts Heq. apply* sub_subst_open. }
        { destruct (inv_prod_r Hsp)
            as [Heq'|(L2&c''&A''&B''&Heq'&HA''&Hc''&HB''&_)].
          discriminate. inverts Heq'.
          assert (Ha0: sub G A c0 D0).
            apply (@sub_trans c'' _ _ _ _ D0 (sub_sub _ _ _ _ _ H0 HA'') Hc'').
          apply sub_sub with (D' ^^ A).
          apply* sub_subst_open.
          apply* sub_subst_open_star. }
    + destruct (IHsub1 ltac:(lia) _ Hr) as [(Y'&Hy&Hs')|Ht].
      * left. exists (trm_app Y' A). split.
        apply reduct_app; auto; apply* sub_lc_l.
        apply* sub_app.
      * right. auto.
  - inversion R as [| |e0 e1' Hr|A0 e Hl1 Hl2]; subst.
    + destruct (IHsub2 ltac:(lia) _ Hr) as [(Y'&Hy&Hs')|Ht].
      * left. exists (trm_castdn Y'). split; auto.
        apply* sub_castdn.
      * right. auto.
    + destruct (inv_castup_r H0) as [->|(e'&A1&->&He&Hr1&Hch)].
      right; auto.
      left. exists e'. split.
      * forwards Lr: sub_lc_r H0. inversion Lr; subst. auto.
      * destruct (chain_collapse Hch) as [<-|Hsp].
        { rewrite (reduct_det H1 Hr1). auto. }
        { destruct (IHn _ _ _ _ Hsp ltac:(simpl in Hs; lia) _ Hr1) as [(A''&HrA&HsA)|Ht].
          forwards Heq: reduct_det H1 HrA. subst. apply sub_sub with A1; auto.
          exfalso. apply (th_noreduce Ht H1). }
  - destruct (IHsub1 Hs _ R) as [(Y'&?&?)|?].
    left. exists Y'. split; eauto.
    right; auto.
Qed.

Theorem subject_reduction_wh : forall E t t' T,
  sub E t t T -> t --> t' -> sub E t' t' T.
Proof.
  introv H R.
  destruct (@sr_aux (S (size t)) _ _ _ _ H ltac:(lia) _ R)
    as [(Y'&HY&HS)|Ht].
  - rewrite <- (reduct_det R HY) in HS. auto.
  - exfalso. apply (th_noreduce Ht R).
Qed.

(* ********************************************************************** *)
(** * Progress *)

Definition red_shape (t : trm) : Prop :=
  (exists e a, t = trm_app e a) \/ (exists e, t = trm_castdn e) \/
  t = trm_top.

Lemma reduct_red_shape : forall t t', t --> t' -> red_shape t.
Proof. introv R. inversion R; unfold red_shape; eauto. Qed.

Lemma chain_shape : forall (P : trm -> Prop) E X Y,
  (forall X Y T, P X -> sub E X Y T -> P Y) ->
  chain E X Y -> P X -> P Y.
Proof. introv HP C. induction C; eauto. Qed.

Lemma chain_star_shape : forall E Y, chain E trm_star Y ->
  Y = trm_star \/ Y = trm_top.
Proof.
  intros. apply (@chain_shape (fun X => X = trm_star \/ X = trm_top) E trm_star Y); auto.
  intros X Y0 T [->| ->] Hs.
  apply* inv_star_r. right. apply* inv_top_r.
Qed.

Lemma chain_prod_shape : forall E c A B Y, chain E (trm_prod c A B) Y ->
  (exists c' A' B', Y = trm_prod c' A' B') \/ Y = trm_top.
Proof.
  intros. apply (@chain_shape (fun X =>
    (exists c' A' B', X = trm_prod c' A' B') \/ X = trm_top) E (trm_prod c A B) Y); eauto.
  intros X Y0 T [(c'&A'&B'&->)| ->] Hs.
  destruct (inv_prod_r Hs) as [->|(L&c''&A''&B''&->&_)]; eauto.
  right. apply* inv_top_r.
Qed.

Lemma chain_red_shape : forall E X Y, chain E X Y -> red_shape X ->
  red_shape Y.
Proof.
  intros. apply (@chain_shape red_shape E X Y); auto.
  intros X0 Y0 T [(e&a&->)|[(e&->)| ->]] Hs; unfold red_shape.
  destruct (inv_app_r Hs) as [->|(e'&c&D&C&->&_)]; eauto.
  destruct (inv_castdn_r Hs) as [->|(e'&A1&->&_)]; eauto.
  right. right. apply* inv_top_r.
Qed.

Lemma no_reduct_star : forall t, t = trm_star \/ t = trm_top ->
  forall t', t --> t' -> False.
Proof. introv [-> | ->] R; inversion R. Qed.

Lemma no_reduct_prod : forall t,
  (exists c A B, t = trm_prod c A B) \/ t = trm_top ->
  forall t', t --> t' -> False.
Proof. introv [(c&A&B&->)| ->] R; inversion R. Qed.

Lemma progress_aux : forall E t1 t2 T, sub E t1 t2 T -> E = empty ->
  value t1 \/ exists t', t1 --> t'.
Proof.
  induction 1; intros HE; subst; auto.
  - left. apply value_abs; try apply* sub_lc_l.
  - destruct IHsub1 as [V|(e1'&R)]; auto.
    + inversion V; subst.
      * forwards Hc: inv_star_typ H.
        destruct (chain_star_shape Hc); discriminate.
      * left. apply value_ivalue. apply ivalue_app; auto.
        apply* sub_lc_l.
      * right. eexists. apply reduct_beta; auto. apply* sub_lc_l.
      * forwards Hc: inv_prod_typ H.
        destruct (chain_star_shape Hc); discriminate.
      * destruct (inv_castup_typ H) as (A1&_&Hr&Hc&_).
        forwards Hs: chain_red_shape Hc. apply* reduct_red_shape.
        destruct Hs as [(?&?&?)|[(?&?)|?]]; discriminate.
    + right. exists (trm_app e1' A). apply reduct_app; auto.
      apply* sub_lc_l.
  - left. apply value_prod; try apply* sub_lc_l.
  - left. apply value_castup; apply* sub_lc_l.
  - destruct IHsub2 as [V|(e1'&R)]; auto.
    + inversion V; subst.
      * forwards Hc: inv_star_typ H0.
        exfalso. apply (no_reduct_star (chain_star_shape Hc) H1).
      * left. apply value_ivalue. apply* ivalue_castdn.
      * destruct (inv_abs_typ H0) as (L&D&Hc&_).
        exfalso. apply (no_reduct_prod (chain_prod_shape Hc) H1).
      * forwards Hc: inv_prod_typ H0.
        exfalso. apply (no_reduct_star (chain_star_shape Hc) H1).
      * right. exists e. apply* reduct_castelim.
    + right. exists (trm_castdn e1'). apply* reduct_castdn.
Qed.

Theorem progress_empty_wh : forall t T,
  sub empty t t T ->
  value t \/ exists t', t --> t'.
Proof. intros. apply* progress_aux. Qed.
