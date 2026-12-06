Require Export Arith.EqNat.

Require Export PeanoNat.

Require Import Coq.Arith.Arith.

Require Import Coq.Bool.Bool.

Require Import Coq.Program.Equality.

Require Import Coq.Lists.List.

Require Import Psatz.

Require Import ZArith.

Require Import Coq.Arith.Compare_dec.

Import ListNotations.

Require Import vars.

Require Import env.

Require Import nats.

Require Import qualifiers.

Require Import lang.

Require Import qenv.

Require Import ops.

Require Import killsep.

Require Import rules.

Require Import vtp_subst.

Import QualNotations.

Local Open Scope qualifiers.

Import OpeningNotations.

Local Open Scope opening.

Import SplicingNotations.

Local Open Scope splicing.

Import SubstitutionNotations.

Local Open Scope substitutions.

Inductive disjointq (Σ Σ' : senv) : qual -> qual -> Prop :=
| disj_bot : forall q,
    disjointq Σ Σ' q ∅
| disj_loc : forall T q q',
    closed_ty 0 0 (‖Σ‖) T ->
    closed_Qual 0 0 (‖Σ‖) q↑ ->
    ♦∉ q ->
    Σ' = [(T,q)] :: Σ ->
    disjointq Σ Σ' q' (&!‖Σ‖)
.

Arguments disj_loc { Σ Σ' }.

Notation " S → T ∋ q ⊕ q'" := (disjointq S T q q') (at level 10).

Definition CtxOK (Γ : tenv) (φ : qual) (Σ : senv) (ϰ : qual) (σ : store) : Prop :=
  qdom' σ ⊑↑ qdom Σ /\ ‖ σ ‖ = ‖ Σ ‖ /\
     φ ⊑↑ (qdom Σ) /\
  closed_Qual 0 0 (‖Σ‖) ϰ↑ /\
  kill_sep ϰ φ /\
  forall l o cty T q,
  (l ∈ₗ ϰ -> indexr l σ = Some None) /\ (~(l∈ₗ ϰ) ->
    l ∈ₗ φ ->
    indexr l Σ = Some cty ->
    (exists ctm, (indexr l σ = Some (Some ctm) /\ (‖ cty ‖) = (‖ ctm ‖)) /\
    (indexr o cty = Some (T,q) ->  (exists v, indexr o ctm = Some v /\
      value v /\ (q ⊑↑ φ -> vtp Σ ϰ φ v T q))))

  )
.

Fixpoint wf_step (t:tm) : Prop :=
  match t with
  | ttabs t1 => local_locs t1 = ∅
  | ttapp t1 => wf_step t1
  | tabs t1 => local_locs t1 = ∅
  | tapp t1 t2 => wf_step t1 /\ wf_step t2 /\ ((value t1) \/ local_locs t2 = ∅)
  | tref t1 => wf_step t1
  | trefat t1 t2 => wf_step t1 /\ wf_step t2 /\ (local_locs t1 = ∅ \/ (value t2))
  | tderef t1 => wf_step t1
  | tassign t1 t2 => wf_step t1 /\ wf_step t2 /\ ((value t1) \/ local_locs t2 = ∅)
  | twithr t1 t2 => wf_step t1 /\ wf_step t2 /\ (local_locs t2 = ∅)
  | twithc l t1 => wf_step t1
  | _ => True
  end.

Definition wf_store (σ : store) : Prop :=
    forall l o v, sindexr' l o σ = Some (v) -> wf_step v /\ value v.

Inductive envUpdate (Σ : senv) (φ : qual) (ϰ : qual) (LC : qual): senv -> qual -> qual -> Prop :=
| env_phi : forall Σ',

    Σ' ⊇₂ Σ ->
    ‖Σ'‖ = ‖Σ‖ ->
    envUpdate Σ φ ϰ LC Σ' φ ϰ
| env_fresh : forall T q,
    kill_sep ϰ q ->
    envUpdate Σ φ ϰ LC ([(T,q)] :: Σ) (φ ⊔ &!(‖Σ‖)) ϰ
| env_kill : forall l,
    l < (‖Σ‖) ->
    l ∈ₗ LC ->
    envUpdate Σ φ ϰ LC Σ (q_remove Σ l φ) (ϰ ⊔ &!l)
.

Inductive preserve (Γ : tenv) (Σ : senv) (ϰ : qual) (φ : qual) (LC : qual) (t' : tm) (T : ty) (d : qual) (σ' : store) : Prop :=
| Preserve : forall Σ' d' φ' ϰ',
    Σ' ⊇₂ Σ ->

    envUpdate Σ φ ϰ LC Σ' φ' ϰ' ->
    d' ⊑↑ φ' ->
    wf_senv Σ' ->
    CtxOK Γ φ' Σ' ϰ' σ' ->
    Σ → Σ' ∋ d ⊕ d'  ->
    has_type Γ φ' Σ' t' T (d ⋓ d') ->

    wf_store σ' ->
    wf_step t' ->
    preserve Γ Σ ϰ φ LC t' T d σ'.

Arguments Preserve {Γ Σ ϰ φ LC t' T d σ'}.


Require Import Coq.Logic.FunctionalExtensionality.

(* ===== D1 ===== *)

Lemma qual_eq : forall (q1 q2 : qual), qfresh q1 = qfresh q2 -> (forall x, qfvs q1 x = qfvs q2 x) -> (forall x, qbvs q1 x = qbvs q2 x) -> (forall x, qlocs q1 x = qlocs q2 x) -> q1 = q2.
Proof.
  intros [ [ [a b] c] d] [ [ [a' b'] c'] d']; unfold qfresh, qfvs, qbvs, qlocs; simpl; intros.
  subst. repeat f_equal; apply functional_extensionality; auto.
Qed.

Definition shiftn (n : nat) (f : nats) : nats := fun x => (n <=? x) && f (x - n).
Definition shift_q (n : nat) (q : qual) : qual := (qfresh q, shiftn n (qfvs q), qbvs q, qlocs q).
Definition substn (f : nats) : nats := fun x => f (S x).
Definition subst_q (q : qual) (dv : qual) : qual :=
  if qfvs q 0 then qor (qfresh q, substn (qfvs q), qbvs q, qlocs q) dv
  else (qfresh q, substn (qfvs q), qbvs q, qlocs q).

Arguments Nat.eqb _ _ : simpl nomatch.
Arguments Nat.ltb _ _ : simpl nomatch.
Arguments Nat.leb _ _ : simpl nomatch.

Definition qmark (n : nat) := True.

Ltac inst_pt p :=
  repeat match goal with
  | H : forall x : nat, _ |- _ =>
      let T := type of (H p) in
      lazymatch goal with
      | _ : T |- _ => fail
      | _ => pose proof (H p)
      end
  end.

Ltac inst_all :=
  repeat match goal with
  | H : context [?f ?t] |- _ =>
      is_var f; let T := type of (f t) in constr_eq T bool;
      lazymatch goal with
      | _ : qmark t |- _ => fail
      | _ => inst_pt t; assert (qmark t) by exact I
      end
  | |- context [?f ?t] =>
      is_var f; let T := type of (f t) in constr_eq T bool;
      lazymatch goal with
      | _ : qmark t |- _ => fail
      | _ => inst_pt t; assert (qmark t) by exact I
      end
  end;
  repeat match goal with H : qmark _ |- _ => clear H end.

Ltac qunf := unfold shift_q, subst_q, shiftn, substn, kill_sep, open_qual, qqplus, Subq, Q_lift, N_sub, N_lift, closed_Qual, closed_Nats, qmem, qor, qand, qdiff, qqplus, q_empty, qdom, qdom', n_or, n_and, n_diff, n_one, n_empty, n_dom, n_dom', qfresh, qfvs, qbvs, qlocs, Is_true in *.

Ltac qdestr := repeat match goal with q : qual |- _ => destruct q as [ [ [? ?] ?] ?] | q : prod (prod (prod bool _) _) _ |- _ => destruct q as [ [ [? ?] ?] ?] end.

Ltac boolty e := let T := type of e in constr_eq T bool.

Ltac isbc b := lazymatch b with true => idtac | false => idtac end.

Ltac qclean :=
  repeat match goal with
  | H : true = true -> _ |- _ => specialize (H eq_refl)
  | H : false = false -> _ |- _ => specialize (H eq_refl)
  | H : false = true -> _ |- _ => clear H
  | H : true = false -> _ |- _ => clear H
  | H : True -> _ |- _ => specialize (H I)
  | H : False -> _ |- _ => clear H
  | H : False |- _ => contradiction
  | H : false = true |- _ => discriminate
  | H : true = false |- _ => discriminate
  | H : True |- _ => clear H
  | H : _ /\ _ |- _ => destruct H
  | H : true = true |- _ => clear H
  | H : false = false |- _ => clear H
  | |- true = true => reflexivity
  | |- false = false => reflexivity
  | |- True => exact I
  | |- _ /\ _ => split
  | |- _ -> _ => intro
  | H : ?b = true |- _ => is_var b; subst b
  | H : ?b = false |- _ => is_var b; subst b
  | H : if ?b then True else False |- _ => is_var b; destruct b
  | H : ?f ?x = ?b |- context [?f ?x] => is_var f; isbc b; rewrite H
  | H : ?f ?x = ?b, H' : context [?f ?x] |- _ => is_var f; isbc b;
      tryif constr_eq H H' then fail else rewrite H in H'
  end; cbn -[Nat.eqb Nat.ltb Nat.leb] in *.

Ltac bsplit :=
  match goal with
  | |- context [ if ?f ?x then _ else _ ] => is_var f; boolty (f x); destruct (f x) eqn:?
  | H : context [ if ?f ?x then _ else _ ] |- _ => is_var f; boolty (f x); destruct (f x) eqn:?
  | |- context [ if ?b then _ else _ ] => is_var b; destruct b
  | H : context [ if ?b then _ else _ ] |- _ => is_var b; destruct b
  | |- context [ ?f ?x ] => is_var f; boolty (f x); destruct (f x) eqn:?
  | |- context [ Nat.eqb ?x ?y ] => destruct (Nat.eqb_spec x y); try subst
  | |- context [ Nat.ltb ?x ?y ] => destruct (Nat.ltb_spec x y)
  | |- context [ Nat.leb ?x ?y ] => destruct (Nat.leb_spec x y)
  | H : ?A |- _ => lazymatch A with _ -> _ => fail | _ => idtac end;
      match A with
      | context [ Nat.eqb ?x ?y ] => destruct (Nat.eqb_spec x y); try subst
      | context [ Nat.ltb ?x ?y ] => destruct (Nat.ltb_spec x y)
      | context [ Nat.leb ?x ?y ] => destruct (Nat.leb_spec x y)
      | context [ ?f ?x ] => is_var f; boolty (f x);
         lazymatch A with ?f' ?x' = ?b => tryif (constr_eq f f'; constr_eq x x') then fail else destruct (f x) eqn:? | _ => destruct (f x) eqn:? end
      end
  | b : bool |- _ => destruct b
  | H : context [ Nat.eqb ?x ?y ] |- _ => destruct (Nat.eqb_spec x y); try subst
  end.

Ltac add_diseq :=
  repeat match goal with
  | H1 : ?f ?x = true, H2 : ?f ?y = false |- _ =>
      is_var f;
      lazymatch goal with
      | _ : x <> y |- _ => fail
      | _ => assert (x <> y) by (intro; subst; congruence)
      end
  end.

Ltac qloop := cbn -[Nat.eqb Nat.ltb Nat.leb] in *; repeat rewrite Nat.eqb_refl in *; qclean; inst_all; cbn -[Nat.eqb Nat.ltb Nat.leb] in *; qclean;
  first [ solve [ trivial | lia | congruence ] | (bsplit; qloop) | (add_diseq; solve [lia]) | idtac ].

Ltac qcrush :=
  qdestr; qunf; cbn -[Nat.eqb Nat.ltb Nat.leb] in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  repeat split; intros;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  inst_all;
  qloop;
  intuition (try discriminate; try lia; try congruence).

Ltac qeq := apply qual_eq; qcrush.

(* ===== D2 ===== *)

(* ---------- list / indexr lemmas ---------- *)

Lemma indexr_some_lt : forall {A} (l : list A) x v, indexr x l = Some v -> x < length l.
Proof.
  induction l; simpl; intros. discriminate.
  destruct (Nat.eqb_spec x (length l)). lia. apply IHl in H. lia.
Qed.

Lemma indexr_lt_some : forall {A} (l : list A) x, x < length l -> exists v, indexr x l = Some v.
Proof.
  induction l; simpl; intros. lia.
  destruct (Nat.eqb_spec x (length l)). eauto. apply IHl. lia.
Qed.

Lemma indexr_ge_none : forall {A} (l : list A) x, length l <= x -> indexr x l = None.
Proof.
  intros. destruct (indexr x l) eqn:E; auto. apply indexr_some_lt in E. lia.
Qed.

Lemma indexr_head : forall {A} (x:A) l, indexr (length l) (x :: l) = Some x.
Proof. intros. simpl. rewrite Nat.eqb_refl. auto. Qed.

Lemma indexr_skip : forall {A} (x:A) l i, i <> length l -> indexr i (x :: l) = indexr i l.
Proof. intros. simpl. destruct (Nat.eqb_spec i (length l)); auto; lia. Qed.

Lemma indexr_skips : forall {A} (l' l : list A) i, i < length l -> indexr i (l' ++ l) = indexr i l.
Proof.
  induction l'; simpl; intros; auto. rewrite length_app.
  destruct (Nat.eqb_spec i (length l' + length l)). lia. auto.
Qed.

Lemma indexr_app_hi : forall {A} (l' l : list A) i, indexr (i + length l) (l' ++ l) = indexr i l'.
Proof.
  induction l'; simpl; intros.
  - apply indexr_ge_none. lia.
  - rewrite length_app. destruct (Nat.eqb_spec (i + length l) (length l' + length l));
    destruct (Nat.eqb_spec i (length l')); try lia; auto.
Qed.

Lemma indexr_map : forall {A B} (f : A -> B) l i, indexr i (map f l) = option_map f (indexr i l).
Proof.
  induction l; simpl; intros; auto. rewrite length_map. destruct (i =? length l); auto.
Qed.

Lemma indexr_extend : forall {A} (l' l : list A) i v, indexr i l = Some v -> indexr i (l' ++ l) = Some v.
Proof. intros. rewrite indexr_skips; auto. eapply indexr_some_lt; eauto. Qed.

(* ---------- closedness monotonicity ---------- *)

Lemma closed_Qual_mono : forall b f l q b' f' l', closed_Qual b f l q↑ -> b <= b' -> f <= f' -> l <= l' -> closed_Qual b' f' l' q↑.
Proof. intros. qcrush. Qed.

Lemma closed_ty_mono : forall b f l T, closed_ty b f l T -> forall b' f' l', b <= b' -> f <= f' -> l <= l' -> closed_ty b' f' l' T.
Proof.
  induction 1; intros; constructor; eauto using closed_Qual_mono; try lia.
  all: try (eapply IHclosed_ty2; lia).
  all: try (eapply closed_Qual_mono; eauto; lia).
Qed.

Lemma closed_tm_mono : forall b f l t, closed_tm b f l t -> forall b' f' l', b <= b' -> f <= f' -> l <= l' -> closed_tm b' f' l' t.
Proof.
  induction 1; intros; constructor; eauto; try lia.
  all: try (eapply IHclosed_tm; lia).
  all: try (eapply IHclosed_tm2; lia).
Qed.

(* ---------- opening closed things ---------- *)

Lemma open_qual_closed : forall b f l q k d, closed_Qual b f l q↑ -> b <= k -> open_qual k d q = q.
Proof.
  intros. unfold open_qual. destruct (qbvs q k) eqn:E; auto. exfalso.
  destruct H as [_ [H _]]. unfold closed_Nats, N_lift in H. specialize (H k E). lia.
Qed.

Lemma open_ty_closed : forall b f l T, closed_ty b f l T -> forall k U d, b <= k -> open_rec_ty k U d T = T.
Proof.
  induction 1; intros; simpl; auto.
  - destruct (Nat.eqb_spec k x); auto; lia.
  - erewrite IHclosed_ty1, IHclosed_ty2, (open_qual_closed _ _ _ d1), (open_qual_closed _ _ _ d2); eauto; lia.
  - erewrite IHclosed_ty, (open_qual_closed _ _ _ q); eauto.
  - erewrite IHclosed_ty1, IHclosed_ty2, (open_qual_closed _ _ _ d1), (open_qual_closed _ _ _ d2); eauto; lia.
Qed.

Lemma open_tm_closed : forall b f l t, closed_tm b f l t -> forall k u, b <= k -> open_rec_tm k u t = t.
Proof.
  induction 1; intros; simpl; auto.
  all: try (erewrite IHclosed_tm; eauto; lia).
  all: try (erewrite IHclosed_tm1, IHclosed_tm2; eauto; lia).
  destruct (Nat.eqb_spec k x); auto; lia.
Qed.

Lemma closed_qual_open2 : forall b f l q du dv, closed_Qual (S (S b)) f l q↑ -> closed_Qual b f l du↑ -> closed_Qual b f l dv↑ ->
  closed_Qual b f l (open_qual (S b) dv (open_qual b du q))↑.
Proof. intros. qcrush. Qed.

Lemma closed_qual_open1 : forall b f l q du, closed_Qual (S b) f l q↑ -> closed_Qual b f l du↑ ->
  closed_Qual b f l (open_qual b du q)↑.
Proof. intros. qcrush. Qed.

Ltac eqb_split := repeat (match goal with |- context [Nat.eqb ?a ?b] => destruct (Nat.eqb_spec a b); subst; simpl end).

Lemma closed_ty_open2 : forall T b f l U du V dv, closed_ty (S (S b)) f l T -> closed_ty b f l U -> closed_Qual b f l du↑ ->
  closed_ty b f l V -> closed_Qual b f l dv↑ ->
  closed_ty b f l (open_rec_ty (S b) V dv (open_rec_ty b U du T)).
Proof.
  induction T; intros; inversion H; subst; simpl; eqb_split.
  all: try (erewrite open_ty_closed; [ | eauto | lia ]).
  all: try solve [constructor; lia | auto].
  all: constructor; eauto using closed_qual_open2.
  all: try (apply closed_qual_open2; try (eapply closed_Qual_mono; eauto; lia); auto).
  all: apply IHT2; try (eapply closed_ty_mono; eauto; lia); try (eapply closed_Qual_mono; eauto; lia); auto.
Qed.

Lemma closed_ty_open1 : forall T b f l U du, closed_ty (S b) f l T -> closed_ty b f l U -> closed_Qual b f l du↑ ->
  closed_ty b f l (open_rec_ty b U du T).
Proof.
  induction T; intros; inversion H; subst; simpl; eqb_split.
  all: try solve [constructor; lia | auto].
  all: constructor; eauto using closed_qual_open1.
  all: try (apply IHT2; try (eapply closed_ty_mono; eauto; lia); try (eapply closed_Qual_mono; eauto; lia); auto).
  all: try (eapply closed_Qual_mono; eauto; lia).
  all: try (eapply closed_ty_mono; eauto; lia).
  all: apply closed_qual_open1; auto; eapply closed_Qual_mono; eauto; lia.
Qed.

Lemma closed_tm_open2 : forall t b f l u v, closed_tm (S (S b)) f l t -> closed_tm b f l u -> closed_tm b f l v ->
  closed_tm b f l (open_rec_tm (S b) v (open_rec_tm b u t)).
Proof.
  induction t; intros; inversion H; subst; simpl; eqb_split.
  all: try (erewrite open_tm_closed; [ | eauto | lia ]).
  all: try solve [constructor; lia | auto].
  all: constructor; eauto.
  all: try (apply IHt; try (eapply closed_tm_mono; eauto; lia); auto).
  all: try (apply IHt2; try (eapply closed_tm_mono; eauto; lia); auto).
Qed.

Lemma closed_tm_open1 : forall t b f l u, closed_tm (S b) f l t -> closed_tm b f l u ->
  closed_tm b f l (open_rec_tm b u t).
Proof.
  induction t; intros; inversion H; subst; simpl; eqb_split.
  all: try solve [constructor; lia | auto].
  all: constructor; eauto.
  all: try (apply IHt; try (eapply closed_tm_mono; eauto; lia); auto).
  all: try (apply IHt2; try (eapply closed_tm_mono; eauto; lia); auto).
Qed.

(* ===== D3 ===== *)

Fixpoint shift_ty (n : nat) (T : ty) : ty :=
  match T with
  | TTop => TTop
  | TVar (varF x) => TVar (varF (x + n))
  | TVar (varB x) => TVar (varB x)
  | TAll d1 d2 T1 T2 => TAll (shift_q n d1) (shift_q n d2) (shift_ty n T1) (shift_ty n T2)
  | TUnit => TUnit
  | TFun d1 d2 T1 T2 => TFun (shift_q n d1) (shift_q n d2) (shift_ty n T1) (shift_ty n T2)
  | TRef q T => TRef (shift_q n q) (shift_ty n T)
  end.

Fixpoint shift_tm (n : nat) (t : tm) : tm :=
  match t with
  | ttabs t => ttabs (shift_tm n t)
  | ttapp t => ttapp (shift_tm n t)
  | tunit => tunit
  | tvar (varF x) => tvar (varF (x + n))
  | tvar (varB x) => tvar (varB x)
  | tabs t => tabs (shift_tm n t)
  | tapp t1 t2 => tapp (shift_tm n t1) (shift_tm n t2)
  | tloc l o => tloc l o
  | tref t => tref (shift_tm n t)
  | tderef t => tderef (shift_tm n t)
  | tassign t1 t2 => tassign (shift_tm n t1) (shift_tm n t2)
  | trefat t1 t2 => trefat (shift_tm n t1) (shift_tm n t2)
  | twithr t1 t2 => twithr (shift_tm n t1) (shift_tm n t2)
  | twithc l t => twithc l (shift_tm n t)
  end.

Definition shift_b (n : nat) (a : binding * bool * ty * qual) : binding * bool * ty * qual :=
  match a with (bk, b, T, d) => (bk, b, shift_ty n T, shift_q n d) end.
Definition shift_ctx (n : nat) (G : tenv) : tenv := map (shift_b n) G.

Fixpoint subst_ty (T : ty) (U : ty) (dv : qual) : ty :=
  match T with
  | TTop => TTop
  | TVar (varF 0) => U
  | TVar (varF (S x)) => TVar (varF x)
  | TVar (varB x) => TVar (varB x)
  | TAll d1 d2 T1 T2 => TAll (subst_q d1 dv) (subst_q d2 dv) (subst_ty T1 U dv) (subst_ty T2 U dv)
  | TUnit => TUnit
  | TFun d1 d2 T1 T2 => TFun (subst_q d1 dv) (subst_q d2 dv) (subst_ty T1 U dv) (subst_ty T2 U dv)
  | TRef q T => TRef (subst_q q dv) (subst_ty T U dv)
  end.

Fixpoint subst_tm (t : tm) (v : tm) : tm :=
  match t with
  | ttabs t => ttabs (subst_tm t v)
  | ttapp t => ttapp (subst_tm t v)
  | tunit => tunit
  | tvar (varF 0) => v
  | tvar (varF (S x)) => tvar (varF x)
  | tvar (varB x) => tvar (varB x)
  | tabs t => tabs (subst_tm t v)
  | tapp t1 t2 => tapp (subst_tm t1 v) (subst_tm t2 v)
  | tloc l o => tloc l o
  | tref t => tref (subst_tm t v)
  | tderef t => tderef (subst_tm t v)
  | tassign t1 t2 => tassign (subst_tm t1 v) (subst_tm t2 v)
  | trefat t1 t2 => trefat (subst_tm t1 v) (subst_tm t2 v)
  | twithr t1 t2 => twithr (subst_tm t1 v) (subst_tm t2 v)
  | twithc l t => twithc l (subst_tm t v)
  end.

Definition subst_b (U : ty) (dv : qual) (a : binding * bool * ty * qual) : binding * bool * ty * qual :=
  match a with (bk, b, T, d) => (bk, b, subst_ty T U dv, subst_q d dv) end.
Definition subst_ctx (G : tenv) (U : ty) (dv : qual) : tenv := map (subst_b U dv) G.

(* ---------- shift lemmas ---------- *)

Lemma shift_q_open : forall n k d q, shift_q n (open_qual k d q) = open_qual k (shift_q n d) (shift_q n q).
Proof. intros. qeq. Qed.

Lemma shift_ty_open : forall n T k U d, shift_ty n (open_rec_ty k U d T) = open_rec_ty k (shift_ty n U) (shift_q n d) (shift_ty n T).
Proof.
  induction T; intros; simpl; try destruct v; simpl; repeat rewrite shift_q_open; try congruence.
  destruct (k =? i); auto.
Qed.

Lemma shift_tm_open : forall n t k u, shift_tm n (open_rec_tm k u t) = open_rec_tm k (shift_tm n u) (shift_tm n t).
Proof.
  induction t; intros; simpl; try destruct v; simpl; try congruence.
  destruct (k =? i); auto.
Qed.

Lemma closed_Qual_shift : forall b f l q n, closed_Qual b f l q↑ -> closed_Qual b (f + n) l (shift_q n q)↑.
Proof. intros. qcrush. Qed.

Lemma closed_ty_shift : forall b f l T n, closed_ty b f l T -> closed_ty b (f + n) l (shift_ty n T).
Proof. induction 1; simpl; constructor; auto using closed_Qual_shift; lia. Qed.

Lemma closed_tm_shift : forall b f l t n, closed_tm b f l t -> closed_tm b (f + n) l (shift_tm n t).
Proof. induction 1; simpl; constructor; auto; lia. Qed.

Lemma shift_q_closed : forall b l q n, closed_Qual b 0 l q↑ -> shift_q n q = q.
Proof. intros. qeq. Qed.

Lemma shift_ty_closed : forall b l T n, closed_ty b 0 l T -> shift_ty n T = T.
Proof. intros. remember 0 as f. induction H; subst; simpl; try lia; f_equal; eauto using shift_q_closed. Qed.

Lemma shift_tm_closed : forall b l t n, closed_tm b 0 l t -> shift_tm n t = t.
Proof. intros. remember 0 as f. induction H; subst; simpl; try lia; f_equal; eauto. Qed.

Lemma shift_q_or : forall n q1 q2, shift_q n (q1 ⊔ q2) = (shift_q n q1 ⊔ shift_q n q2).
Proof. intros. qeq. Qed.
Lemma shift_q_and : forall n q1 q2, shift_q n (q1 ⊓ q2) = (shift_q n q1 ⊓ shift_q n q2).
Proof. intros. qeq. Qed.
Lemma shift_q_fv : forall n x, shift_q n ($!x) = ($!(x + n)).
Proof. intros. qeq. Qed.
Lemma shift_q_loc : forall n l, shift_q n (&!l) = (&!l).
Proof. intros. qeq. Qed.
Lemma shift_q_empty : forall n, shift_q n ∅ = ∅.
Proof. intros. qeq. Qed.
Lemma shift_q_fresh : forall n, shift_q n {♦} = {♦}.
Proof. intros. qeq. Qed.
Lemma shift_q_sub : forall n q1 q2, q1 ⊑↑ q2 -> shift_q n q1 ⊑↑ shift_q n q2.
Proof. intros. qcrush. Qed.
Lemma shift_q_fresh_iff : forall n q, (♦∈ shift_q n q) <-> (♦∈ q).
Proof. intros. unfold shift_q. simpl. tauto. Qed.

Lemma local_locs_shift : forall n t, local_locs (shift_tm n t) = local_locs t.
Proof. induction t; simpl; try destruct v; simpl; congruence. Qed.

Definition llshape (q : qual) := qfresh q = false /\ (forall x, qfvs q x = false) /\ (forall x, qbvs q x = false).
Lemma llshape_or : forall a b, llshape a -> llshape b -> llshape (a ⊔ b).
Proof. unfold llshape. intros. qcrush. Qed.
Lemma local_locs_shape : forall t, llshape (local_locs t).
Proof.
  induction t; simpl; try destruct v; simpl; try apply llshape_or; auto; unfold llshape; simpl; auto.
Qed.
Lemma local_locs_nofv : forall t x, qfvs (local_locs t) x = false.
Proof. apply local_locs_shape. Qed.
Lemma local_locs_nobv : forall t x, qbvs (local_locs t) x = false.
Proof. apply local_locs_shape. Qed.
Lemma local_locs_nofresh : forall t, qfresh (local_locs t) = false.
Proof. apply local_locs_shape. Qed.

Lemma kill_sep_shift : forall n t q, kill_sep (local_locs t) q -> kill_sep (local_locs t) (shift_q n q).
Proof.
  intros. pose proof (local_locs_nofv t). pose proof (local_locs_nobv t). pose proof (local_locs_nofresh t).
  remember (local_locs t) as L. clear HeqL. qcrush.
Qed.

Lemma qdiff_shift : forall n t q, shift_q n (qdiff q (local_locs t)) = qdiff (shift_q n q) (local_locs t).
Proof.
  intros. pose proof (local_locs_nofv t). pose proof (local_locs_nobv t). pose proof (local_locs_nofresh t).
  remember (local_locs t) as L. clear HeqL. qeq.
Qed.

Lemma not_free_shift : forall n k T, not_free k T -> not_free k (shift_ty n T).
Proof.
  unfold not_free. intros. replace TUnit with (shift_ty n TUnit) by auto.
  replace q_empty with (shift_q n q_empty) by apply shift_q_empty.
  rewrite <- shift_ty_open. congruence.
Qed.

Lemma qqplus_shift : forall n q1 q2, shift_q n (q1 ⋓ q2) = (shift_q n q1 ⋓ shift_q n q2).
Proof. intros. qeq. Qed.

(* ---------- subst lemmas ---------- *)

Lemma subst_q_open : forall k d q dv b f l, closed_Qual b f l dv↑ -> b = 0 ->
  subst_q (open_qual k d q) dv = open_qual k (subst_q d dv) (subst_q q dv).
Proof. intros. subst. qeq. Qed.

Lemma subst_ty_open : forall T k U' d' U dv f l, closed_ty 0 f l U -> closed_Qual 0 f l dv↑ ->
  subst_ty (open_rec_ty k U' d' T) U dv = open_rec_ty k (subst_ty U' U dv) (subst_q d' dv) (subst_ty T U dv).
Proof.
  induction T; intros; simpl; try destruct v; simpl; repeat erewrite subst_q_open by eauto; try (erewrite IHT1, IHT2 by eauto); try (erewrite IHT by eauto); auto.
  - destruct i; simpl; auto. erewrite open_ty_closed; eauto. lia.
  - destruct (k =? i); auto.
Qed.

Lemma subst_tm_open : forall t k u w f l, closed_tm 0 f l w ->
  subst_tm (open_rec_tm k u t) w = open_rec_tm k (subst_tm u w) (subst_tm t w).
Proof.
  induction t; intros; simpl; try destruct v; simpl; try (erewrite IHt1, IHt2 by eauto); try (erewrite IHt by eauto); auto.
  - destruct i; simpl; auto. erewrite open_tm_closed; eauto. lia.
  - destruct (k =? i); auto.
Qed.

Lemma closed_Qual_subst : forall b f l q dv, closed_Qual b (S f) l q↑ -> closed_Qual 0 0 l dv↑ -> closed_Qual b f l (subst_q q dv)↑.
Proof. intros. qcrush. Qed.

Lemma closed_ty_subst : forall b f l T U dv, closed_ty b (S f) l T -> closed_ty 0 0 l U -> closed_Qual 0 0 l dv↑ -> closed_ty b f l (subst_ty T U dv).
Proof.
  intros. remember (S f) as f'. generalize dependent f. induction H; intros; subst; simpl; try constructor; eauto using closed_Qual_subst.
  destruct x. eapply closed_ty_mono; eauto; lia. constructor. lia.
Qed.

Lemma closed_tm_subst : forall b f l t v, closed_tm b (S f) l t -> closed_tm 0 0 l v -> closed_tm b f l (subst_tm t v).
Proof.
  intros. remember (S f) as f'. generalize dependent f. induction H; intros; subst; simpl; try constructor; eauto.
  destruct x. eapply closed_tm_mono; eauto; lia. constructor. lia.
Qed.

Lemma subst_q_closed : forall b l q dv, closed_Qual b 0 l q↑ -> subst_q q dv = q.
Proof. intros. qeq. Qed.

Lemma subst_ty_closed : forall b l T U dv, closed_ty b 0 l T -> subst_ty T U dv = T.
Proof. intros. remember 0 as f. induction H; subst; simpl; try lia; f_equal; eauto using subst_q_closed. Qed.

Lemma subst_tm_closed : forall b l t v, closed_tm b 0 l t -> subst_tm t v = t.
Proof. intros. remember 0 as f. induction H; subst; simpl; try lia; f_equal; eauto. Qed.

Lemma subst_q_or : forall q1 q2 dv, subst_q (q1 ⊔ q2) dv = (subst_q q1 dv ⊔ subst_q q2 dv).
Proof. intros. qeq. Qed.
Lemma subst_q_fv0 : forall dv, subst_q ($!0) dv = dv.
Proof. intros. qeq. Qed.
Lemma subst_q_fvS : forall x dv, subst_q ($!(S x)) dv = ($!x).
Proof. intros. qeq. Qed.
Lemma subst_q_loc : forall l dv, subst_q (&!l) dv = (&!l).
Proof. intros. qeq. Qed.
Lemma subst_q_empty : forall dv, subst_q ∅ dv = ∅.
Proof. intros. qeq. Qed.
Lemma subst_q_fresh : forall dv, subst_q {♦} dv = {♦}.
Proof. intros. qeq. Qed.
Lemma subst_q_sub : forall q1 q2 dv, q1 ⊑↑ q2 -> subst_q q1 dv ⊑↑ subst_q q2 dv.
Proof. intros. qcrush. Qed.
Lemma subst_q_fresh_iff : forall q dv, ♦∉ dv -> ((♦∈ subst_q q dv) <-> (♦∈ q)).
Proof. intros. split; intros; qcrush. Qed.
Lemma qqplus_subst : forall q1 q2 dv, ♦∉ dv -> subst_q (q1 ⋓ q2) dv = (subst_q q1 dv ⋓ subst_q q2 dv).
Proof. intros. qeq. Qed.

Lemma local_locs_subst : forall t w, local_locs w = ∅ -> local_locs (subst_tm t w) = local_locs t.
Proof. induction t; intros; simpl; try destruct v; simpl; try destruct i; simpl; try congruence; try (rewrite IHt1, IHt2; auto); try (rewrite IHt; auto). Qed.

Lemma local_locs_open : forall t k u, local_locs u = ∅ -> local_locs (open_rec_tm k u t) = local_locs t.
Proof. induction t; intros; simpl; try destruct v; simpl; try congruence; try (rewrite IHt1, IHt2; auto); try (rewrite IHt; auto).
  destruct (k =? i); auto. Qed.

Lemma not_free_subst : forall k T U dv f l, closed_ty 0 f l U -> closed_Qual 0 f l dv↑ -> not_free k T -> not_free k (subst_ty T U dv).
Proof.
  unfold not_free. intros. replace TUnit with (subst_ty TUnit U dv) at 1 by auto.
  rewrite <- (subst_q_empty dv) at 1.
  erewrite <- subst_ty_open; eauto. congruence.
Qed.

Lemma open_qual_empty_nobv : forall k q, open_qual k ∅ q = q -> qbvs q k = false.
Proof.
  intros. destruct (qbvs q k) eqn:E; auto. exfalso. unfold open_qual in H. rewrite E in H.
  apply (f_equal (fun q => qbvs q k)) in H. revert E H. clear. qcrush.
Qed.

Lemma open_qual_nobv : forall k q d, qbvs q k = false -> open_qual k d q = q.
Proof. intros. qeq. Qed.

Lemma not_free_open : forall T k U d, not_free k T -> open_rec_ty k U d T = T.
Proof.
  unfold not_free. induction T; intros; simpl in *; auto.
  - destruct v; auto. destruct (k =? i); auto. discriminate.
  - injection H; intros. f_equal; eauto; apply open_qual_nobv; apply open_qual_empty_nobv; auto.
  - injection H; intros. f_equal; eauto; apply open_qual_nobv; apply open_qual_empty_nobv; auto.
  - injection H; intros. f_equal; eauto; apply open_qual_nobv; apply open_qual_empty_nobv; auto.
Qed.

(* ===== D4 ===== *)

(* ---------- generic qualifier lemmas ---------- *)
Lemma Subq_refl : forall q, q ⊑↑ q.
Proof. intros. qcrush. Qed.
Lemma Subq_trans : forall a b c, a ⊑↑ b -> b ⊑↑ c -> a ⊑↑ c.
Proof. intros. qcrush. Qed.
Lemma Subq_or_l : forall a b, a ⊑↑ (a ⊔ b).
Proof. intros. qcrush. Qed.
Lemma Subq_or_r : forall a b, b ⊑↑ (a ⊔ b).
Proof. intros. qcrush. Qed.
Lemma Subq_or_lub : forall a b c, a ⊑↑ c -> b ⊑↑ c -> (a ⊔ b) ⊑↑ c.
Proof. intros. qcrush. Qed.
Lemma Subq_antisym : forall a b, a ⊑↑ b -> b ⊑↑ a -> a = b.
Proof. intros. qeq. Qed.
#[global] Hint Resolve Subq_refl Subq_or_l Subq_or_r Subq_or_lub : core.
Lemma Subq_fvs : forall (a b : qual) x, a ⊑↑ b -> qfvs a x = true -> qfvs b x = true.
Proof. intros. destruct H as [_ [H _]]. apply H. auto. Qed.
Lemma Subq_bvs : forall (a b : qual) x, a ⊑↑ b -> qbvs a x = true -> qbvs b x = true.
Proof. intros. destruct H as [_ [_ [H _]]]. apply H. auto. Qed.
Lemma Subq_locs : forall (a b : qual) x, a ⊑↑ b -> qlocs a x = true -> qlocs b x = true.
Proof. intros. destruct H as [_ [_ [_ H]]]. apply H. auto. Qed.
Lemma Subq_fresh : forall (a b : qual), a ⊑↑ b -> qfresh a = true -> qfresh b = true.
Proof. intros. qcrush. Qed.

Lemma Subq_intro : forall (a b : qual), (qfresh a = true -> qfresh b = true) -> (forall x, qfvs a x = true -> qfvs b x = true) ->
  (forall x, qbvs a x = true -> qbvs b x = true) -> (forall x, qlocs a x = true -> qlocs b x = true) -> a ⊑↑ b.
Proof. intros. unfold Subq, Q_lift, N_sub, N_lift. simpl. repeat split; auto.
  intros. destruct (qfresh a); simpl in *; try contradiction. rewrite H; auto. Qed.


(* ---------- q_trans ---------- *)

Lemma qt1_sub : forall (E : tenv) q, q ⊑↑ q_trans_one E q.
Proof.
  induction E; simpl; intros; auto.
  destruct (qfvs q (length E)); eauto using Subq_trans.
Qed.

Lemma qt1_add : forall (E : tenv) (q : qual) i a, indexr i E = Some a -> qfvs q i = true -> snd a ⊑↑ q_trans_one E q.
Proof.
  induction E; simpl; intros. discriminate.
  destruct (Nat.eqb_spec i (length E)).
  - inversion H; subst. rewrite H0. auto.
  - destruct (qfvs q (length E)); eauto using Subq_trans.
Qed.

Lemma qt1_bound : forall (E : tenv) (q X : qual), q ⊑↑ X -> (forall i a, indexr i E = Some a -> qfvs q i = true -> snd a ⊑↑ X) -> q_trans_one E q ⊑↑ X.
Proof.
  induction E; intros; simpl; auto.
  destruct (qfvs q (length E)) eqn:E1.
  - apply Subq_or_lub. apply IHE; auto. intros. apply H0 with (i := i); auto. rewrite indexr_skip; auto.
    apply indexr_some_lt in H1. lia.
    apply H0 with (i := length E); auto. apply indexr_head.
  - apply IHE; auto. intros. apply H0 with (i := i); auto. rewrite indexr_skip; auto.
    apply indexr_some_lt in H1. lia.
Qed.

Lemma qt1_mono : forall (E : tenv) q1 q2, q1 ⊑↑ q2 -> q_trans_one E q1 ⊑↑ q_trans_one E q2.
Proof.
  intros. apply qt1_bound. eapply Subq_trans; eauto using qt1_sub.
  intros. apply qt1_add with (i := i); auto. destruct H as [_ [H _]]. apply H. auto.
Qed.

Lemma qt_S : forall (E : tenv) n q, q_trans'' E q (S n) = q_trans_one E (q_trans'' E q n).
Proof.
  induction n; intros; simpl in *; auto.
Qed.

Lemma qt_mono : forall (E : tenv) n q1 q2, q1 ⊑↑ q2 -> q_trans'' E q1 n ⊑↑ q_trans'' E q2 n.
Proof.
  induction n; simpl; intros; auto. apply IHn. apply qt1_mono. auto.
Qed.

Lemma qt_sub : forall (E : tenv) n q, q ⊑↑ q_trans'' E q n.
Proof.
  induction n; simpl; intros; auto. eapply Subq_trans. apply qt1_sub. apply IHn.
Qed.

Lemma qt_fuel : forall (E : tenv) n q, q_trans'' E q n ⊑↑ q_trans'' E q (S n).
Proof.
  intros. rewrite qt_S. apply qt1_sub.
Qed.

Lemma qt_fuel_le : forall (E : tenv) n m q, n <= m -> q_trans'' E q n ⊑↑ q_trans'' E q m.
Proof.
  intros. induction H; auto. eapply Subq_trans; eauto using qt_fuel.
Qed.

Lemma qt_bound : forall (E : tenv) n (q X : qual), q ⊑↑ X -> (forall i a, indexr i E = Some a -> qfvs X i = true -> snd a ⊑↑ X) -> q_trans'' E q n ⊑↑ X.
Proof.
  induction n; simpl; intros; auto. apply IHn; auto. apply qt1_bound; auto.
  intros. apply H0 with (i := i); auto. destruct H as [_ [H _]]. apply H. auto.
Qed.

Lemma qt_add : forall (E : tenv) n (q : qual) i a, indexr i E = Some a -> qfvs (q_trans'' E q n) i = true -> snd a ⊑↑ q_trans'' E q (S n).
Proof.
  intros. rewrite qt_S. eapply qt1_add; eauto.
Qed.

Lemma q_trans_tenv_nil : forall q, q_trans_tenv [] q = q.
Proof. intros. unfold q_trans_tenv. simpl. auto. Qed.

(* ---------- saturation ---------- *)

Definition wf_ctx (E : tenv) : Prop := forall i a, indexr i E = Some a -> forall x, qfvs (snd a) x = true -> x < i.

Lemma wf_ctx_tail : forall a (E : tenv), wf_ctx (a :: E) -> wf_ctx E.
Proof.
  unfold wf_ctx. intros. apply H with (a := a0); auto. rewrite indexr_skip; auto.
  apply indexr_some_lt in H0. lia.
Qed.

Lemma qt1_nomax : forall (E : tenv) (X : qual), wf_ctx E -> qfvs X (length E) = false -> qfvs (q_trans_one E X) (length E) = false.
Proof.
  intros. remember (true, fun x => qfvs X x || (x <? length E), fun _ : nat => true, fun _ : nat => true) as Xb.
  assert (q_trans_one E X ⊑↑ Xb). {
    apply qt1_bound. subst. qcrush.
    intros. subst. specialize (H i a H1). apply indexr_some_lt in H1. remember (snd a) as qa. clear Heqqa. remember (length E) as m. clear Heqm. qcrush.
  }
  destruct (qfvs (q_trans_one E X) (length E)) eqn:E1; auto. subst. revert H1 E1 H0. generalize (q_trans_one E X). generalize (length E). clear. intros. qcrush.
Qed.

Lemma qt_cons_notin : forall a (E : tenv) k (X : qual), wf_ctx (a :: E) -> qfvs X (length E) = false ->
  q_trans'' (a :: E) X k = q_trans'' E X k.
Proof.
  induction k; intros; simpl; auto.
  rewrite H0. rewrite IHk; auto. apply qt1_nomax; eauto using wf_ctx_tail.
Qed.

Lemma qt_cons_in : forall a (E : tenv) k (Y : qual), wf_ctx (a :: E) -> qfvs Y (length E) = true -> snd a ⊑↑ Y ->
  q_trans'' (a :: E) Y k = q_trans'' E Y k.
Proof.
  induction k; intros; simpl; auto.
  rewrite H0. assert ((q_trans_one E Y ⊔ snd a) = q_trans_one E Y). {
    apply Subq_antisym; auto. apply Subq_or_lub; auto. eapply Subq_trans; eauto. apply qt1_sub. }
  rewrite H2. apply IHk; auto.
  pose proof (qt1_sub E Y). destruct H3 as [_ [H3 _]]. apply H3. auto.
  eapply Subq_trans; eauto. apply qt1_sub.
Qed.

Lemma qt_saturate : forall (E : tenv), wf_ctx E -> forall (q : qual) n, length E <= n -> q_trans'' E q n = q_trans'' E q (length E).
Proof.
  induction E; intros.
  - simpl in *. clear H0. induction n; simpl; auto.
  - simpl in H0. simpl length.
    destruct (qfvs q (length E)) eqn:E1.
    + destruct n. lia. simpl. rewrite E1.
      set (Y := q_trans_one E q ⊔ snd a).
      assert (HY1 : qfvs Y (length E) = true). {
        destruct (Subq_trans _ _ _ (qt1_sub E q) (Subq_or_l _ (snd a))) as [_ [HH _]]. apply HH. exact E1. }
      assert (HY2 : snd a ⊑↑ Y). { unfold Y. auto. }
      rewrite (qt_cons_in a E n Y H HY1 HY2). rewrite (qt_cons_in a E (length E) Y H HY1 HY2).
      apply IHE. eapply wf_ctx_tail; eauto. lia.
    + rewrite !qt_cons_notin; auto. assert (wf_ctx E) by (eapply wf_ctx_tail; eauto).
      rewrite (IHE H1 q n) by lia. symmetry. apply IHE; auto.
Qed.

Lemma q_trans_saturate : forall (E : tenv) (q : qual) n, wf_ctx E -> length E <= n -> q_trans'' E q n = q_trans_tenv E q.
Proof. intros. unfold q_trans_tenv. apply qt_saturate; auto. Qed.

(* ---------- q_trans and shifting ---------- *)

Definition unshift_q (n : nat) (q : qual) : qual := (qfresh q, fun x => qfvs q (x + n), qbvs q, qlocs q).

Lemma shift_unshift_sub : forall n (Y : qual), shift_q n (unshift_q n Y) ⊑↑ Y.
Proof. intros. unfold unshift_q. qcrush. Qed.

Lemma sub_unshift : forall n (q Y : qual), shift_q n q ⊑↑ Y -> q ⊑↑ unshift_q n Y.
Proof.
  intros. apply Subq_intro; intros; unfold unshift_q in *; simpl in *.
  - apply (Subq_fresh _ _ H). unfold shift_q; simpl; auto.
  - apply (Subq_fvs _ _ (x + n) H). unfold shift_q, shiftn; simpl. replace (x+n-n) with x by lia. apply andb_true_iff. split. apply Nat.leb_le. lia. replace (x + n - n) with x by lia. exact H0.
  - apply (Subq_bvs _ _ x H). auto.
  - apply (Subq_locs _ _ x H). auto.
Qed.

Lemma snd_shift_b : forall n a, snd (shift_b n a) = shift_q n (snd a).
Proof. intros. destruct a as [ [ [? ?] ?] ?]. auto. Qed.

Lemma snd_subst_b : forall U dv a, snd (subst_b U dv a) = subst_q (snd a) dv.
Proof. intros. destruct a as [ [ [? ?] ?] ?]. auto. Qed.

Lemma shift_ctx_length : forall n G, length (shift_ctx n G) = length G.
Proof. intros. unfold shift_ctx. apply length_map. Qed.

Lemma subst_ctx_length : forall G U dv, length (subst_ctx G U dv) = length G.
Proof. intros. unfold subst_ctx. apply length_map. Qed.

Lemma indexr_shift_ctx : forall n (G1 G2 : tenv) j, length G2 = n -> indexr (j + n) (shift_ctx n G1 ++ G2) = option_map (shift_b n) (indexr j G1).
Proof. intros. subst. rewrite indexr_app_hi. unfold shift_ctx. apply indexr_map. Qed.

Lemma indexr_subst_ctx : forall (G : tenv) U dv i, indexr i (subst_ctx G U dv) = option_map (subst_b U dv) (indexr i G).
Proof. intros. unfold subst_ctx. apply indexr_map. Qed.

Lemma indexr_snoc_S : forall {A} (G : list A) (x : A) i, indexr (S i) (G ++ [x]) = indexr i G.
Proof. intros. replace (S i) with (i + length [x]) by (simpl; lia). apply indexr_app_hi. Qed.

Lemma indexr_snoc_0 : forall {A} (G : list A) (x : A), indexr 0 (G ++ [x]) = Some x.
Proof. intros. rewrite indexr_skips. simpl. auto. simpl. lia. Qed.

Lemma qt1_shift : forall n (G1 G2 : tenv) (X : qual), length G2 = n ->
  q_trans_one (shift_ctx n G1 ++ G2) (shift_q n X) = shift_q n (q_trans_one G1 X).
Proof.
  intros. apply Subq_antisym.
  - apply qt1_bound. apply shift_q_sub. apply qt1_sub.
    intros. assert (n <= i /\ qfvs X (i - n) = true) as [Ha Hb]. {
      unfold shift_q, shiftn in H1. simpl in H1. apply andb_true_iff in H1. destruct H1. apply Nat.leb_le in H1. auto. }
    replace i with ((i - n) + n) in H0 by lia. rewrite indexr_shift_ctx in H0; auto.
    destruct (indexr (i-n) G1) eqn:Ei; inversion H0. subst a.
    rewrite snd_shift_b. apply shift_q_sub. eapply qt1_add; eauto.
  - set (Y := q_trans_one (shift_ctx n G1 ++ G2) (shift_q n X)).
    assert (q_trans_one G1 X ⊑↑ unshift_q n Y). {
      apply qt1_bound. apply sub_unshift. apply qt1_sub.
      intros j a Hj Hx. apply sub_unshift.
      pose proof (qt1_add (shift_ctx n G1 ++ G2) (shift_q n X) (j + n) (shift_b n a)) as HH.
      rewrite indexr_shift_ctx in HH; auto. rewrite Hj in HH. simpl in HH.
      assert (Hs : qfvs (shift_q n X) (j + n) = true). { unfold shift_q, shiftn; simpl. apply andb_true_iff. split. apply Nat.leb_le. lia. replace (j + n - n) with j by lia. exact Hx. }
      rewrite <- snd_shift_b. apply HH; auto. }
    eapply Subq_trans. apply shift_q_sub. eauto. apply shift_unshift_sub.
Qed.

Lemma qt_shift : forall n (G1 G2 : tenv) k (X : qual), length G2 = n ->
  q_trans'' (shift_ctx n G1 ++ G2) (shift_q n X) k = shift_q n (q_trans'' G1 X k).
Proof. induction k; intros; simpl; auto. rewrite qt1_shift; auto. Qed.

Lemma q_trans_tenv_shift : forall n (G1 G2 : tenv) (X : qual), length G2 = n -> wf_ctx G1 ->
  q_trans_tenv (shift_ctx n G1 ++ G2) (shift_q n X) = shift_q n (q_trans_tenv G1 X).
Proof.
  intros. unfold q_trans_tenv at 1. rewrite length_app, shift_ctx_length. rewrite qt_shift; auto.
  f_equal. apply q_trans_saturate; auto. lia.
Qed.

(* ---------- q_trans and substitution ---------- *)

Lemma subst_q_fv_inv : forall (X dv : qual) i l, closed_Qual 0 0 l dv↑ -> qfvs (subst_q X dv) i = true -> qfvs X (S i) = true.
Proof. intros. qcrush. Qed.

Lemma qt1_subst : forall (G : tenv) x U (dv X : qual) l, closed_Qual 0 0 l dv↑ ->
  q_trans_one (subst_ctx G U dv) (subst_q X dv) ⊑↑ subst_q (q_trans_one (G ++ [x]) X) dv.
Proof.
  intros. apply qt1_bound. apply subst_q_sub. apply qt1_sub.
  intros. rewrite indexr_subst_ctx in H0. destruct (indexr i G) eqn:Ei; inversion H0; subst a.
  rewrite snd_subst_b. apply subst_q_sub. apply qt1_add with (i := S i).
  rewrite indexr_snoc_S; auto. eapply subst_q_fv_inv; eauto.
Qed.

Lemma qt_subst : forall (G : tenv) x U (dv : qual) l k (X : qual), closed_Qual 0 0 l dv↑ ->
  q_trans'' (subst_ctx G U dv) (subst_q X dv) k ⊑↑ subst_q (q_trans'' (G ++ [x]) X k) dv.
Proof.
  induction k; intros; simpl; auto.
  eapply Subq_trans. apply qt_mono. eapply qt1_subst; eauto. apply IHk; auto.
Qed.

Definition sep_ok (E : tenv) (dv dx : qual) (X : qual) : Prop :=
  (forall i a, indexr i E = Some a -> qfvs X i = true -> snd a ⊑↑ X) /\
  (forall l, qlocs X l = true -> qlocs dv l = true -> qlocs dx l = true).

Lemma subst_q_fvs_eq : forall (q dv : qual) i, qfvs (subst_q q dv) i = qfvs q (S i) || (qfvs q 0 && qfvs dv i).
Proof. intros. qcrush. Qed.
Lemma subst_q_bvs_eq : forall (q dv : qual) i, qbvs (subst_q q dv) i = qbvs q i || (qfvs q 0 && qbvs dv i).
Proof. intros. qcrush. Qed.
Lemma subst_q_locs_eq : forall (q dv : qual) i, qlocs (subst_q q dv) i = qlocs q i || (qfvs q 0 && qlocs dv i).
Proof. intros. qcrush. Qed.
Lemma subst_q_fresh_eq : forall (q dv : qual), qfresh (subst_q q dv) = qfresh q || (qfvs q 0 && qfresh dv).
Proof. intros. qcrush. Qed.

Lemma ovl_fvs : forall (A B : qual) x, qfvs (A ⋒ B) x = qfvs A x && qfvs B x.
Proof. intros. qcrush. Qed.
Lemma ovl_bvs : forall (A B : qual) x, qbvs (A ⋒ B) x = qbvs A x && qbvs B x.
Proof. intros. qcrush. Qed.
Lemma ovl_locs : forall (A B : qual) x, qlocs (A ⋒ B) x = qlocs A x && qlocs B x.
Proof. intros. qcrush. Qed.
Lemma ovl_fresh : forall (A B : qual), qfresh (A ⋒ B) = true.
Proof. intros. qcrush. Qed.

Lemma overlap_subst_core : forall (A' B' Am Bm A B X dv dx : qual) l,
  A' ⊑↑ subst_q Am dv -> B' ⊑↑ subst_q Bm dv -> Am ⊑↑ A -> Bm ⊑↑ B ->
  (qfvs Am 0 = true -> dx ⊑↑ A) -> (qfvs Bm 0 = true -> dx ⊑↑ B) ->
  Am ⊑↑ X -> Bm ⊑↑ X -> (forall l, qlocs X l = true -> qlocs dv l = true -> qlocs dx l = true) ->
  closed_Qual 0 0 l dv↑ -> ♦∉ dv ->
  (A' ⋒ B') ⊑↑ subst_q (A ⋒ B) dv.
Proof.
  intros A' B' Am Bm A B X dv dx l HA' HB' HAm HBm HdA HdB HAX HBX Hsep Hcl Hfr.
  assert (Hdvf : forall i, qfvs dv i = false). { intros. destruct (qfvs dv i) eqn:E; auto. destruct Hcl as [Hc _]. apply Hc in E. lia. }
  assert (Hdvb : forall i, qbvs dv i = false). { intros. destruct (qbvs dv i) eqn:E; auto. destruct Hcl as [_ [Hc _]]. apply Hc in E. lia. }
  apply Subq_intro.
  - intros. rewrite subst_q_fresh_eq. apply orb_true_iff. left. unfold qor; simpl. apply orb_true_iff; right; reflexivity.
  - intros i Hi. rewrite ?ovl_fvs, ?ovl_bvs, ?ovl_locs in Hi. apply andb_true_iff in Hi as [Ha Hb].
    apply (Subq_fvs _ _ _ HA') in Ha. apply (Subq_fvs _ _ _ HB') in Hb. rewrite subst_q_fvs_eq, Hdvf in *. rewrite !andb_false_r, !orb_false_r in *.
    rewrite ?subst_q_fvs_eq, ?Hdvf, ?ovl_fvs. rewrite ?andb_false_r, ?orb_false_r. rewrite (Subq_fvs _ _ _ HAm Ha), (Subq_fvs _ _ _ HBm Hb). auto.
  - intros i Hi. rewrite ?ovl_fvs, ?ovl_bvs, ?ovl_locs in Hi. apply andb_true_iff in Hi as [Ha Hb].
    apply (Subq_bvs _ _ _ HA') in Ha. apply (Subq_bvs _ _ _ HB') in Hb. rewrite subst_q_bvs_eq, Hdvb in *. rewrite !andb_false_r, !orb_false_r in *.
    rewrite ?subst_q_bvs_eq, ?Hdvb, ?ovl_bvs. rewrite ?andb_false_r, ?orb_false_r. rewrite (Subq_bvs _ _ _ HAm Ha), (Subq_bvs _ _ _ HBm Hb). auto.
  - intros i Hi. rewrite ?ovl_fvs, ?ovl_bvs, ?ovl_locs in Hi. apply andb_true_iff in Hi as [Ha Hb].
    apply (Subq_locs _ _ _ HA') in Ha. apply (Subq_locs _ _ _ HB') in Hb. rewrite subst_q_locs_eq in *.
    rewrite ?subst_q_locs_eq, ?ovl_locs, ?ovl_fvs.
    apply orb_true_iff in Ha as [Ha | Ha]; apply orb_true_iff in Hb as [Hb | Hb].
    + rewrite (Subq_locs _ _ _ HAm Ha), (Subq_locs _ _ _ HBm Hb). auto.
    + apply andb_true_iff in Hb as [Hb1 Hb2]. specialize (HdB Hb1).
      assert (qlocs dx i = true) by (apply Hsep; [apply (Subq_locs _ _ _ HAX Ha) | exact Hb2]).
      rewrite (Subq_locs _ _ _ HAm Ha), (Subq_locs _ _ _ HdB H). auto.
    + apply andb_true_iff in Ha as [Ha1 Ha2]. specialize (HdA Ha1).
      assert (qlocs dx i = true) by (apply Hsep; [apply (Subq_locs _ _ _ HBX Hb) | exact Ha2]).
      rewrite (Subq_locs _ _ _ HBm Hb), (Subq_locs _ _ _ HdA H). auto.
    + apply andb_true_iff in Ha as [Ha1 Ha2]. apply andb_true_iff in Hb as [Hb1 Hb2].
      rewrite (Subq_fvs _ _ _ HAm Ha1), (Subq_fvs _ _ _ HBm Hb1), Ha2. simpl. rewrite orb_true_r. auto.
Qed.

(* ===== D5 ===== *)

Lemma sindexr_lt : forall {X} (S : list (list X)) l o v, sindexr l o S = Some v -> l < length S.
Proof.
  induction S; simpl; intros. discriminate.
  destruct (Nat.eqb_spec l (length S)). lia. apply IHS in H. lia.
Qed.

Lemma sindexr_indexr : forall {X} (S : list (list X)) l o v, sindexr l o S = Some v -> exists c, indexr l S = Some c /\ indexr o c = Some v.
Proof.
  induction S; simpl; intros. discriminate.
  destruct (Nat.eqb_spec l (length S)); eauto.
Qed.

Lemma indexr_sindexr : forall {X} (S : list (list X)) l o v c, indexr l S = Some c -> indexr o c = Some v -> sindexr l o S = Some v.
Proof.
  induction S; simpl; intros. discriminate.
  destruct (Nat.eqb_spec l (length S)). inversion H; subst; auto. eauto.
Qed.

Lemma closed_Qual_sub : forall b f l (d1 d2 : qual), d1 ⊑↑ d2 -> closed_Qual b f l d2↑ -> closed_Qual b f l d1↑.
Proof. intros. qcrush. Qed.

Lemma closed_Qual_or : forall b f l (d1 d2 : qual), closed_Qual b f l d1↑ -> closed_Qual b f l d2↑ -> closed_Qual b f l (d1 ⊔ d2)↑.
Proof. intros. qcrush. Qed.

Lemma closed_Qual_fv : forall b f l x, x < f -> closed_Qual b f l ($!x)↑.
Proof. intros. qcrush. Qed.

Lemma closed_Qual_loc : forall b f l x, x < l -> closed_Qual b f l (&!x)↑.
Proof. intros. qcrush. Qed.

Lemma closed_Qual_empty : forall b f l, closed_Qual b f l ∅↑.
Proof. intros. qcrush. Qed.

Lemma closed_Qual_fresh : forall b f l, closed_Qual b f l {♦}↑.
Proof. intros. qcrush. Qed.

#[global] Hint Resolve closed_Qual_or closed_Qual_empty closed_Qual_fresh : core.
#[global] Hint Resolve cl_TUnit cl_TTop cl_tsct : core.

Lemma qstp_closed : forall Γ Σ d1 d2, qstp Γ Σ d1 d2 -> closed_Qual 0 (length Γ) (length Σ) d1↑ /\ closed_Qual 0 (length Γ) (length Σ) d2↑.
Proof.
  induction 1.
  - split; auto. eapply closed_Qual_sub; eauto.
  - apply indexr_some_lt in H. split. apply closed_Qual_or. eapply closed_Qual_mono; eauto; lia. apply closed_Qual_fv; lia. apply closed_Qual_fv; lia.
  - apply indexr_some_lt in H. split. apply closed_Qual_or. eapply closed_Qual_mono; eauto; lia. apply closed_Qual_fv; lia. apply closed_Qual_fv; lia.
  - apply indexr_some_lt in H. split. apply closed_Qual_fv; lia. eapply closed_Qual_mono; eauto; lia.
  - apply indexr_some_lt in H. split. apply closed_Qual_fv; lia. eapply closed_Qual_mono; eauto; lia.
  - destruct IHqstp. split; apply closed_Qual_or; auto.
  - destruct IHqstp1, IHqstp2. split; auto.
Qed.

Lemma qstp_refl : forall Γ Σ d, closed_Qual 0 (length Γ) (length Σ) d↑ -> qstp Γ Σ d d.
Proof. intros. constructor; auto. Qed.

Lemma qstp_sub : forall Γ Σ (d1 d2 : qual), d1 ⊑↑ d2 -> closed_Qual 0 (length Γ) (length Σ) d2↑ -> qstp Γ Σ d1 d2.
Proof. intros. constructor; auto. Qed.

Lemma Subq_or_mono : forall (a b c d : qual), a ⊑↑ b -> c ⊑↑ d -> (a ⊔ c) ⊑↑ (b ⊔ d).
Proof. intros. qcrush. Qed.

Lemma qstp_empty : forall Σ d1 d2, qstp [] Σ d1 d2 -> d1 ⊑↑ d2.
Proof.
  intros. remember [] as G. induction H; subst; simpl in *; try discriminate; auto.
  - specialize (IHqstp eq_refl). apply Subq_or_mono; auto.
  - eapply Subq_trans. apply IHqstp1; auto. apply IHqstp2; auto.
Qed.

Lemma stp_closed : forall Γ Σ T1 d1 T2 d2, stp Γ Σ T1 d1 T2 d2 ->
  closed_ty 0 (length Γ) (length Σ) T1 /\ closed_ty 0 (length Γ) (length Σ) T2.
Proof.
  induction 1; intuition; try constructor; try (apply indexr_some_lt in H; lia).
  all: try (apply qstp_closed in H3; intuition).
  all: try (apply qstp_closed in H4; intuition).
  all: try (apply indexr_some_lt in H; lia).
Qed.

Lemma stp_qstp : forall Γ Σ T1 d1 T2 d2, stp Γ Σ T1 d1 T2 d2 -> qstp Γ Σ d1 d2.
Proof. induction 1; auto. eapply qs_trans; eauto. Qed.

Lemma stp_qual_irrel : forall Γ Σ T1 d1 T2 d2, stp Γ Σ T1 d1 T2 d2 -> forall d1' d2', qstp Γ Σ d1' d2' -> stp Γ Σ T1 d1' T2 d2'.
Proof.
  induction 1; intros.
  - constructor; auto.
  - econstructor; eauto.
  - eapply s_tvar_trans; eauto.
  - eapply s_all; eauto.
  - constructor; auto.
  - constructor; auto.
  - eapply s_fun; eauto.
  - eapply s_trans. apply IHstp1. apply qstp_refl. apply qstp_closed in H1. intuition. apply IHstp2. auto.
Qed.

Fixpoint ty_size (T : ty) : nat :=
  match T with
  | TAll _ _ T1 T2 => S (ty_size T1 + ty_size T2)
  | TFun _ _ T1 T2 => S (ty_size T1 + ty_size T2)
  | TRef _ T => S (ty_size T)
  | _ => 1
  end.

Lemma ty_size_open_var : forall T k x d, ty_size (open_rec_ty k (TVar x) d T) = ty_size T.
Proof. induction T; intros; simpl; auto. destruct v; auto. destruct (k =? i); auto. Qed.

Lemma ty_size_open' : forall {A} (G : list A) T, ty_size (open_ty' G T) = ty_size T.
Proof. intros. unfold open_ty', open_ty. rewrite !ty_size_open_var. auto. Qed.

Lemma closed_ty_open' : forall {A} (G : list A) T f l, closed_ty 2 f l T -> length G <= f -> closed_ty 0 (S (S f)) l (open_ty' G T).
Proof.
  intros. unfold open_ty', open_ty. apply closed_ty_open2.
  eapply closed_ty_mono; eauto. constructor. lia. apply closed_Qual_fv. lia. constructor. lia. apply closed_Qual_fv. lia.
Qed.

Lemma closed_qual_open' : forall {A} (G : list A) q f l, closed_Qual 2 f l q↑ -> length G <= f -> closed_Qual 0 (S (S f)) l (openq' G q)↑.
Proof.
  intros. unfold openq', openq. apply closed_qual_open2.
  eapply closed_Qual_mono; eauto. apply closed_Qual_fv. lia. apply closed_Qual_fv. lia.
Qed.

Lemma stp_refl' : forall n T, ty_size T < n -> forall Γ Σ d1 d2, closed_ty 0 (length Γ) (length Σ) T -> qstp Γ Σ d1 d2 -> stp Γ Σ T d1 T d2.
Proof.
  induction n; intros. lia.
  inversion H0; subst.
  - constructor; auto.
  - apply indexr_lt_some in H2 as [v Hv]. econstructor; eauto.
  - lia.
  - eapply s_all; eauto.
    apply IHn. simpl in H; lia. auto. apply qstp_refl; auto.
    apply IHn. rewrite ty_size_open'. simpl in H; lia. simpl. apply closed_ty_open'; auto.
    apply qstp_refl. simpl. apply closed_qual_open'; auto.
  - constructor; auto.
  - constructor; auto. apply IHn; auto. simpl in H; lia. constructor; auto.
    apply IHn; auto. simpl in H; lia. constructor; auto.
    apply qstp_refl; auto. apply qstp_refl; auto.
  - eapply s_fun; eauto.
    apply IHn. simpl in H; lia. auto. apply qstp_refl; auto.
    apply IHn. rewrite ty_size_open'. simpl in H; lia. simpl. apply closed_ty_open'; auto.
    apply qstp_refl. simpl. apply closed_qual_open'; auto.
Qed.

Lemma stp_refl : forall Γ Σ T d1 d2, closed_ty 0 (length Γ) (length Σ) T -> qstp Γ Σ d1 d2 -> stp Γ Σ T d1 T d2.
Proof. intros. eapply stp_refl'; eauto. Qed.

Lemma openq_sub : forall (df d1 d2 : qual), (d2 <~ᵈ df ; d1) ⊑↑ ((d2 <~ᵈ ∅ ; ∅) ⊔ df ⊔ d1).
Proof. intros. unfold openq. qcrush. Qed.

Lemma openq_empty_sub : forall (d2 : qual), (d2 <~ᵈ ∅ ; ∅) ⊑↑ d2.
Proof. intros. unfold openq. qcrush. Qed.

Lemma closed_openq : forall f l (df d1 d2 : qual), closed_Qual 2 f l d2↑ -> closed_Qual 0 f l df↑ -> closed_Qual 0 f l d1↑ -> closed_Qual 0 f l (d2 <~ᵈ df ; d1)↑.
Proof. intros. unfold openq. apply closed_qual_open2; auto. Qed.

Lemma closed_open_ty : forall f l T2 U du V dv, closed_ty 2 f l T2 -> closed_ty 0 f l U -> closed_Qual 0 f l du↑ -> closed_ty 0 f l V -> closed_Qual 0 f l dv↑ ->
  closed_ty 0 f l (T2 <~ᵀ U ~ du ; V ~ dv).
Proof. intros. unfold open_ty. apply closed_ty_open2; auto. Qed.

Lemma qdiff_sub : forall (a b : qual), qdiff a b ⊑↑ a.
Proof. intros. qcrush. Qed.

Lemma sub_fresh_or : forall (a b : qual), a ⊑↑ b -> a ⊑↑ (b ⊔ {♦}).
Proof. intros. qcrush. Qed.

Lemma sub_drop_fv : forall (d a : qual) x f l, d ⊑↑ ((a ⊔ $!x) ⊔ {♦}) -> closed_Qual 0 f l d↑ -> f <= x -> d ⊑↑ (a ⊔ {♦}).
Proof. intros. qcrush. Qed.

Lemma closed_Qual_qdiff : forall b f l (a c : qual), closed_Qual b f l a↑ -> closed_Qual b f l (qdiff a c)↑.
Proof. intros. qcrush. Qed.

Ltac inv_closed := repeat match goal with
  | H : closed_ty _ _ _ (TAll _ _ _ _) |- _ => inversion H; subst; clear H
  | H : closed_ty _ _ _ (TFun _ _ _ _) |- _ => inversion H; subst; clear H
  | H : closed_ty _ _ _ (TRef _ _) |- _ => inversion H; subst; clear H
  end.

Ltac dest5 H := destruct H as [? [? [? [? ?]]]].
Ltac split5 := split; [|split; [|split; [|split]]].

Lemma has_type_closed : forall Γ φ Σ t T d, has_type Γ φ Σ t T d ->
  closed_Qual 0 (length Γ) (length Σ) φ↑ /\ closed_tm 0 (length Γ) (length Σ) t /\ closed_ty 0 (length Γ) (length Σ) T /\
  closed_Qual 0 (length Γ) (length Σ) d↑ /\ d ⊑↑ (φ ⊔ {♦}).
Proof.
  induction 1.
  - (* t_tabs *) split5; auto. constructor; auto. eapply closed_Qual_sub; eauto. apply sub_fresh_or; auto.
  - (* t_tapp *) dest5 IHhas_type. inv_closed. split5; auto. constructor; auto. apply closed_open_ty; auto. apply closed_openq; auto.
    eapply Subq_trans. apply openq_sub. repeat apply Subq_or_lub; auto. apply sub_fresh_or; auto.
  - (* t_tapp_fresh *) dest5 IHhas_type. inv_closed. split5; auto. constructor; auto. apply closed_open_ty; auto. apply closed_openq; auto.
    eapply Subq_trans. apply openq_sub. repeat apply Subq_or_lub; auto.
  - (* t_base *) split5; auto. apply sub_fresh_or. apply Subq_intro; simpl; intros; discriminate.
  - (* t_var *) apply indexr_some_lt in H. split5; auto. constructor; auto. eapply closed_ty_mono; eauto; lia. apply closed_Qual_fv; auto.
    apply sub_fresh_or; auto.
  - (* t_abs *) split5; auto. constructor; auto. eapply closed_Qual_sub; eauto. apply sub_fresh_or; auto.
  - (* t_app *) dest5 IHhas_type1. dest5 IHhas_type2. inv_closed. split5; auto. constructor; auto. apply closed_open_ty; auto. apply closed_openq; auto.
    eapply Subq_trans. apply openq_sub. repeat apply Subq_or_lub; auto. subst.
    eapply Subq_trans; eauto. apply Subq_or_mono; auto. apply qdiff_sub.
  - (* t_app_fresh *) dest5 IHhas_type1. dest5 IHhas_type2. inv_closed. split5; auto. constructor; auto. apply closed_open_ty; auto. apply closed_openq; auto.
    eapply Subq_trans. apply openq_sub. repeat apply Subq_or_lub; auto. subst.
    eapply Subq_trans; eauto. apply Subq_or_mono; auto. apply qdiff_sub.
  - (* t_loc *) split5; auto. constructor. eapply sindexr_lt; eauto.
    constructor; auto. eapply closed_ty_mono; eauto; lia. eapply closed_Qual_mono; eauto; lia.
    apply closed_Qual_loc. eapply sindexr_lt; eauto. apply sub_fresh_or; auto.
  - (* t_ref *) dest5 IHhas_type. split5; auto; try (constructor; auto; fail); try apply Subq_or_r.
  - (* t_refat *) dest5 IHhas_type1. dest5 IHhas_type2. split5; auto; constructor; auto.
  - (* t_deref *) dest5 IHhas_type. inv_closed. split5; auto; try (constructor; auto; fail).
    apply sub_fresh_or; auto.
  - (* t_assign *) dest5 IHhas_type1. dest5 IHhas_type2. split5; auto; try (constructor; auto; fail).
    apply sub_fresh_or. apply Subq_intro; simpl; intros; discriminate.
  - (* t_sub *) dest5 IHhas_type. split5; auto. apply stp_closed in H0. intuition.
    apply stp_qstp in H0. apply qstp_closed in H0. intuition.
  - (* t_withr *) dest5 IHhas_type1. dest5 IHhas_type2. split5; auto. constructor; auto.
    simpl in *. eapply Subq_trans. eapply (sub_drop_fv d2 φd (S (length Γ)) (length Γ) (length Σ)); eauto. apply Subq_or_mono; auto.
  - (* t_withc *) dest5 IHhas_type. split5; auto. constructor; auto.
    all: try (eapply closed_ty_mono; eauto; lia); try (eapply closed_Qual_mono; eauto; lia).
Qed.

Lemma kill_sep_sub : forall (L X Y : qual), X ⊑↑ Y -> kill_sep L Y -> kill_sep L X.
Proof. intros. qcrush. Qed.

Lemma kill_sep_or : forall (L X Y : qual), kill_sep L X -> kill_sep L Y -> kill_sep L (X ⊔ Y).
Proof. intros. qcrush. Qed.

Lemma kill_sep_orL : forall (L1 L2 X : qual), kill_sep L1 X -> kill_sep L2 X -> kill_sep (L1 ⊔ L2) X.
Proof. intros. qcrush. Qed.

Lemma kill_sep_orL_inv : forall (L1 L2 X : qual), kill_sep (L1 ⊔ L2) X -> kill_sep L1 X /\ kill_sep L2 X.
Proof. intros. split; qcrush. Qed.

Lemma kill_sep_empty : forall X, kill_sep ∅ X.
Proof. intros. qcrush. Qed.

Lemma kill_sep_fresh : forall L, kill_sep L {♦}.
Proof. intros. qcrush. Qed.

Lemma kill_sep_qdiff : forall (L X φ : qual), X ⊑↑ (qdiff φ L ⊔ {♦}) -> kill_sep L X.
Proof. intros. qcrush. Qed.

Lemma kill_sep_openq : forall L (df d1 d2 : qual), kill_sep L df -> kill_sep L d1 -> kill_sep L d2 -> kill_sep L (d2 <~ᵈ df ; d1).
Proof.
  intros. eapply kill_sep_sub. apply openq_sub. repeat apply kill_sep_or; auto.
  eapply kill_sep_sub. apply openq_empty_sub. auto.
Qed.

Lemma kill_sep_rempty : forall L, kill_sep L ∅.
Proof. intros. qcrush. Qed.
#[global] Hint Resolve kill_sep_or kill_sep_orL kill_sep_empty kill_sep_fresh kill_sep_rempty : core.

Lemma local_locs_open' : forall {A} (G : list A) t, local_locs (open_tm' G t) = local_locs t.
Proof. intros. unfold open_tm'. rewrite !local_locs_open; auto. Qed.

Lemma kill_sep_of_phid : forall Γ φd Σ t T d φ L, has_type Γ φd Σ t T d -> qdiff φ L = φd -> kill_sep L d.
Proof. intros. apply has_type_closed in H. dest5 H. subst. eapply kill_sep_qdiff; eauto. Qed.

Lemma has_type_kill_sep : forall Γ φ Σ t T d, has_type Γ φ Σ t T d -> kill_sep (local_locs t) d.
Proof.
  induction 1; simpl; auto.
  all: try (apply kill_sep_openq; eauto using kill_sep_of_phid; fail).
  all: try (apply kill_sep_orL; eauto using kill_sep_of_phid; fail).
  - rewrite local_locs_open' in IHhas_type2. apply kill_sep_orL; auto.
    apply has_type_closed in H4. dest5 H4. apply has_type_closed in H. dest5 H.
    simpl in *. eapply kill_sep_sub. eapply (sub_drop_fv d2 φd (S (length Γ)) (length Γ) (length Σ)); eauto.
    apply kill_sep_or; auto.
Qed.

(* ===== D6 ===== *)

Lemma length_shift_app : forall n (G1 G2 : tenv), length G2 = n -> length (shift_ctx n G1 ++ G2) = length G1 + n.
Proof. intros. rewrite length_app, shift_ctx_length. lia. Qed.

Lemma indexr_shift : forall n (G1 G2 : tenv) x a, length G2 = n -> indexr x G1 = Some a -> indexr (x + n) (shift_ctx n G1 ++ G2) = Some (shift_b n a).
Proof. intros. rewrite indexr_shift_ctx; auto. rewrite H0. auto. Qed.

Lemma shift_fv_ext : forall n (q : qual) m, shift_q n (q ⊔ $!m ⊔ $!(S m)) = (shift_q n q ⊔ $!(m + n) ⊔ $!(S (m + n))).
Proof. intros. rewrite !shift_q_or, !shift_q_fv. auto. Qed.

Lemma shift_fv_ext1 : forall n (q : qual) m, shift_q n (q ⊔ $!(S m)) = (shift_q n q ⊔ $!(S (m + n))).
Proof. intros. rewrite !shift_q_or, !shift_q_fv. auto. Qed.

Lemma shift_open_tm' : forall {A B} n (G : list A) (G' : list B) t, length G' = length G + n -> shift_tm n (open_tm' G t) = open_tm' G' (shift_tm n t).
Proof. intros. unfold open_tm'. rewrite !shift_tm_open. simpl. rewrite H. auto. Qed.

Lemma shift_open_ty' : forall {A B} n (G : list A) (G' : list B) T, length G' = length G + n -> shift_ty n (open_ty' G T) = open_ty' G' (shift_ty n T).
Proof. intros. unfold open_ty', open_ty. rewrite !shift_ty_open. simpl. rewrite !shift_q_fv. rewrite H. auto. Qed.

Lemma shift_openq' : forall {A B} n (G : list A) (G' : list B) q, length G' = length G + n -> shift_q n (openq' G q) = openq' G' (shift_q n q).
Proof. intros. unfold openq', openq. rewrite !shift_q_open. rewrite !shift_q_fv. rewrite H. auto. Qed.

Lemma shift_open_ty : forall n T2 U du V dv, shift_ty n (T2 <~ᵀ U ~ du ; V ~ dv) = ((shift_ty n T2) <~ᵀ (shift_ty n U) ~ (shift_q n du) ; (shift_ty n V) ~ (shift_q n dv)).
Proof. intros. unfold open_ty. rewrite !shift_ty_open. auto. Qed.

Lemma shift_openq : forall n (d2 df d1 : qual), shift_q n (d2 <~ᵈ df ; d1) = ((shift_q n d2) <~ᵈ (shift_q n df) ; (shift_q n d1)).
Proof. intros. unfold openq. rewrite !shift_q_open. auto. Qed.

Lemma shift_ovl : forall n (A B : qual), shift_q n (A ⋒ B) = (shift_q n A ⋒ shift_q n B).
Proof. intros. rewrite shift_q_or, shift_q_and, shift_q_fresh. auto. Qed.

Lemma shift_sub_fresh : forall n (a b : qual), a ⊑↑ (b ⊔ {♦}) -> shift_q n a ⊑↑ (shift_q n b ⊔ {♦}).
Proof. intros. rewrite <- (shift_q_fresh n). rewrite <- shift_q_or. apply shift_q_sub. auto. Qed.

Lemma shift_nofresh : forall n (q : qual), ♦∉ q -> ♦∉ shift_q n q.
Proof. intros. rewrite shift_q_fresh_iff. auto. Qed.

#[global] Hint Resolve shift_nofresh shift_q_sub shift_sub_fresh kill_sep_shift : core.

Lemma qstp_shift : forall Γ1 Σ d1 d2, qstp Γ1 Σ d1 d2 -> forall Γ2, qstp (shift_ctx (length Γ2) Γ1 ++ Γ2) Σ (shift_q (length Γ2) d1) (shift_q (length Γ2) d2).
Proof.
  induction 1; intros G2; remember (length G2) as n.
  - constructor. auto. rewrite length_shift_app; auto. apply closed_Qual_shift; auto.
  - rewrite shift_q_or, !shift_q_fv. pose proof (indexr_shift n _ G2 _ _ (eq_sym Heqn) H) as Hi. simpl in Hi. eapply qs_self. apply Hi.
    apply closed_Qual_shift; auto. auto.
  - rewrite shift_q_or, !shift_q_fv. pose proof (indexr_shift n _ G2 _ _ (eq_sym Heqn) H) as Hi. simpl in Hi. eapply qs_self_all. apply Hi.
    apply closed_Qual_shift; auto. auto.
  - rewrite !shift_q_fv. pose proof (indexr_shift n _ G2 _ _ (eq_sym Heqn) H) as Hi. simpl in Hi. eapply qs_qvar. apply Hi.
    apply closed_ty_shift; auto. apply closed_Qual_shift; auto. auto.
  - rewrite !shift_q_fv. pose proof (indexr_shift n _ G2 _ _ (eq_sym Heqn) H) as Hi. simpl in Hi. eapply qs_qvar_ty. apply Hi.
    apply closed_ty_shift; auto. apply closed_Qual_shift; auto. auto.
  - rewrite !shift_q_or. apply qs_cong. subst. apply IHqstp. rewrite length_shift_app; auto. apply closed_Qual_shift; auto.
  - eapply qs_trans; subst; eauto.
Qed.

Lemma stp_shift : forall Γ1 Σ T1 d1 T2 d2, stp Γ1 Σ T1 d1 T2 d2 -> forall Γ2, stp (shift_ctx (length Γ2) Γ1 ++ Γ2) Σ (shift_ty (length Γ2) T1) (shift_q (length Γ2) d1) (shift_ty (length Γ2) T2) (shift_q (length Γ2) d2).
Proof.
  induction 1; intros G2; remember (length G2) as n; simpl.
  - constructor. rewrite length_shift_app; auto. apply closed_ty_shift; auto. subst. apply qstp_shift; auto.
  - eapply s_tvar_refl. eapply indexr_shift; eauto. subst. apply qstp_shift; auto.
  - pose proof (indexr_shift n _ G2 _ _ (eq_sym Heqn) H) as Hi. simpl in Hi. erewrite shift_ty_closed in Hi; eauto. eapply s_tvar_trans. apply Hi.
    auto. specialize (IHstp G2). rewrite <- Heqn in IHstp. erewrite shift_ty_closed in IHstp; eauto.
  - eapply s_all.
    + rewrite length_shift_app; auto. replace (TAll (shift_q n d1) (shift_q n d2) (shift_ty n T1) (shift_ty n T2)) with (shift_ty n (TAll d1 d2 T1 T2)) by auto. apply closed_ty_shift; auto.
    + rewrite length_shift_app; auto. replace (TAll (shift_q n d3) (shift_q n d4) (shift_ty n T3) (shift_ty n T4)) with (shift_ty n (TAll d3 d4 T3 T4)) by auto. apply closed_ty_shift; auto.
    + subst. apply qstp_shift; auto.
    + subst. apply IHstp1.
    + specialize (IHstp2 G2). rewrite <- Heqn in IHstp2. simpl in IHstp2. rewrite shift_q_fresh in IHstp2.
      erewrite !shift_open_ty', !shift_openq' in IHstp2; eauto; rewrite length_shift_app; auto.
  - constructor. subst. apply qstp_shift; auto.
  - constructor; subst; auto using qstp_shift.
    specialize (IHstp1 G2). rewrite shift_q_empty in IHstp1. auto.
    specialize (IHstp2 G2). rewrite shift_q_empty in IHstp2. auto.
  - eapply s_fun.
    + rewrite length_shift_app; auto. replace (TFun (shift_q n d1) (shift_q n d2) (shift_ty n T1) (shift_ty n T2)) with (shift_ty n (TFun d1 d2 T1 T2)) by auto. apply closed_ty_shift; auto.
    + rewrite length_shift_app; auto. replace (TFun (shift_q n d3) (shift_q n d4) (shift_ty n T3) (shift_ty n T4)) with (shift_ty n (TFun d3 d4 T3 T4)) by auto. apply closed_ty_shift; auto.
    + subst. apply qstp_shift; auto.
    + subst. apply IHstp1.
    + specialize (IHstp2 G2). rewrite <- Heqn in IHstp2. simpl in IHstp2. rewrite shift_q_fresh in IHstp2.
      erewrite !shift_open_ty', !shift_openq' in IHstp2; eauto; rewrite length_shift_app; auto.
  - eapply s_trans; subst; eauto.
Qed.

Lemma wf_ctx_cons : forall a (G : tenv), wf_ctx G -> (forall x, qfvs (snd a) x = true -> x < length G) -> wf_ctx (a :: G).
Proof.
  unfold wf_ctx. intros. destruct (Nat.eqb_spec i (length G)).
  - subst. rewrite indexr_head in H1. inversion H1; subst. auto.
  - rewrite indexr_skip in H1; auto. eapply H; eauto.
Qed.

Lemma closed_fv_bound : forall b f l (q : qual), closed_Qual b f l q↑ -> forall x, qfvs q x = true -> x < f.
Proof. intros. destruct H as [H _]. apply H. auto. Qed.

Lemma wf_ctx_nil : wf_ctx [].
Proof. unfold wf_ctx. intros. simpl in H. discriminate. Qed.

Lemma fresh_nofv : forall x, qfvs {♦} x = true -> False.
Proof. intros. simpl in H. discriminate. Qed.

#[global] Hint Resolve wf_ctx_nil : core.

Ltac fvb := match goal with Hx : qfvs ?q ?x = true, Hc : closed_Qual _ _ _ ?q↑ |- _ => apply (closed_fv_bound _ _ _ _ Hc) in Hx; lia end.
Ltac shift_cl := match goal with
  | |- closed_tm _ _ _ _ => rewrite ?length_shift_app by auto; apply closed_tm_shift; auto
  | |- closed_Qual _ _ _ _ => rewrite ?length_shift_app by auto; apply closed_Qual_shift; auto
  | |- closed_ty _ _ _ (shift_ty _ ?T) => rewrite ?length_shift_app by auto; apply (closed_ty_shift _ _ _ T); auto
  end.

Lemma has_type_shift : forall Γ1 φ Σ t T d, has_type Γ1 φ Σ t T d -> wf_ctx Γ1 -> forall Γ2,
  has_type (shift_ctx (length Γ2) Γ1 ++ Γ2) (shift_q (length Γ2) φ) Σ (shift_tm (length Γ2) t) (shift_ty (length Γ2) T) (shift_q (length Γ2) d).
Proof.
  induction 1; intros Hwf G2; remember (length G2) as n.
  - (* t_tabs *)
    pose proof (has_type_closed _ _ _ _ _ _ H6) as Hc. dest5 Hc.
    assert (Hwf' : wf_ctx ((bind_ty, false, T1, d1) :: (bind_tm, true, TAll d1 d2 T1 T2, df) :: Γ)). {
      inversion H0; subst. apply wf_ctx_cons. apply wf_ctx_cons; auto. all: simpl; intros.
      eapply (closed_fv_bound 0 (length Γ) (length Σ) df); eauto. eapply closed_Qual_sub; eauto.
      fvb. }
    specialize (IHhas_type Hwf' G2). rewrite <- Heqn in IHhas_type. rewrite shift_fv_ext in IHhas_type.
    rewrite (shift_open_tm' n Γ (shift_ctx n Γ ++ G2)), (shift_open_ty' n Γ (shift_ctx n Γ ++ G2)), (shift_openq' n Γ (shift_ctx n Γ ++ G2)) in IHhas_type by (rewrite length_shift_app; auto).
    simpl. apply t_tabs; try shift_cl; auto.
    + rewrite length_shift_app by (subst; auto). apply (closed_ty_shift _ _ _ (TAll d1 d2 T1 T2) n H0).
    + rewrite local_locs_shift; auto.
    + rewrite length_shift_app by (subst; auto). exact IHhas_type.
  - (* t_tapp *)
    specialize (IHhas_type Hwf G2). rewrite <- Heqn in IHhas_type.
    rewrite shift_open_ty, shift_openq. simpl. rewrite shift_q_empty.
    apply t_tapp; auto; try shift_cl.
    + rewrite <- (shift_q_empty n). rewrite <- shift_openq. auto.
    + apply not_free_shift. auto.
    + rewrite local_locs_shift. auto.
    + rewrite local_locs_shift. auto.
  - (* t_tapp_fresh *)
    specialize (IHhas_type Hwf G2). rewrite <- Heqn in IHhas_type.
    rewrite shift_open_ty, shift_openq. simpl. rewrite shift_q_empty.
    simpl in IHhas_type. rewrite shift_ovl in IHhas_type.
    rewrite <- !(q_trans_tenv_shift n Γ G2) in IHhas_type by (subst; auto).
    apply t_tapp_fresh; auto; try shift_cl.
    + intros. apply not_free_shift. apply H3. rewrite <- (shift_q_fresh_iff n). auto.
    + apply not_free_shift. auto.
    + rewrite <- (shift_q_empty n). rewrite <- shift_openq. auto.
    + rewrite !(q_trans_tenv_shift n Γ G2) by (subst; auto). rewrite <- shift_ovl. auto.
    + rewrite local_locs_shift. auto.
    + rewrite local_locs_shift. auto.
    + rewrite local_locs_shift. rewrite !(q_trans_tenv_shift n Γ G2) by (subst; auto). rewrite <- shift_ovl. auto.
  - (* t_base *)
    simpl. rewrite shift_q_empty. constructor. shift_cl.
  - (* t_var *)
    rewrite shift_q_fv. simpl. eapply t_var. eapply indexr_shift in H. apply H. auto.
    rewrite <- shift_q_fv. auto. shift_cl. apply closed_ty_shift; auto. apply closed_Qual_shift; auto.
  - (* t_abs *)
    pose proof (has_type_closed _ _ _ _ _ _ H6) as Hc. dest5 Hc.
    assert (Hwf' : wf_ctx ((bind_tm, false, T1, d1) :: (bind_tm, true, TFun d1 d2 T1 T2, df) :: Γ)). {
      inversion H0; subst. apply wf_ctx_cons. apply wf_ctx_cons; auto. all: simpl; intros.
      eapply (closed_fv_bound 0 (length Γ) (length Σ) df); eauto. eapply closed_Qual_sub; eauto.
      fvb. }
    specialize (IHhas_type Hwf' G2). rewrite <- Heqn in IHhas_type. rewrite shift_fv_ext in IHhas_type.
    rewrite (shift_open_tm' n Γ (shift_ctx n Γ ++ G2)), (shift_open_ty' n Γ (shift_ctx n Γ ++ G2)), (shift_openq' n Γ (shift_ctx n Γ ++ G2)) in IHhas_type by (rewrite length_shift_app; auto).
    simpl. apply t_abs; try shift_cl; auto.
    + rewrite length_shift_app by (subst; auto). apply (closed_ty_shift _ _ _ (TFun d1 d2 T1 T2) n H0).
    + rewrite local_locs_shift; auto.
    + rewrite length_shift_app by (subst; auto). exact IHhas_type.
  - (* t_app *)
    specialize (IHhas_type1 Hwf G2). specialize (IHhas_type2 Hwf G2). rewrite <- Heqn in *.
    rewrite shift_open_ty, shift_openq. simpl. rewrite shift_q_empty.
    eapply t_app; eauto.
    + rewrite <- (shift_q_empty n). rewrite <- shift_openq. auto.
    + apply not_free_shift. auto.
    + subst. rewrite qdiff_shift. rewrite local_locs_shift. auto.
    + rewrite !local_locs_shift. auto.
    + rewrite !local_locs_shift. apply kill_sep_orL_inv in H6 as [? ?]. auto.
  - (* t_app_fresh *)
    specialize (IHhas_type1 Hwf G2). specialize (IHhas_type2 Hwf G2). rewrite <- Heqn in *.
    rewrite shift_open_ty, shift_openq. simpl. rewrite shift_q_empty.
    simpl in IHhas_type1. rewrite shift_ovl in IHhas_type1.
    rewrite <- !(q_trans_tenv_shift n Γ G2) in IHhas_type1 by (subst; auto).
    eapply t_app_fresh; eauto.
    + intros. apply not_free_shift. apply H1. rewrite <- (shift_q_fresh_iff n). auto.
    + apply not_free_shift. auto.
    + rewrite <- (shift_q_empty n). rewrite <- shift_openq. auto.
    + rewrite !(q_trans_tenv_shift n Γ G2) by (subst; auto). rewrite <- shift_ovl. auto.
    + subst. rewrite qdiff_shift. rewrite local_locs_shift. auto.
    + rewrite !local_locs_shift. auto.
    + rewrite !local_locs_shift. apply kill_sep_orL_inv in H7 as [? ?]. auto.
    + rewrite !local_locs_shift. rewrite !(q_trans_tenv_shift n Γ G2) by (subst; auto). rewrite <- shift_ovl. auto.
  - (* t_loc *)
    simpl. rewrite shift_q_loc. erewrite (shift_q_closed _ _ q), (shift_ty_closed _ _ T); eauto.
    constructor; auto; try shift_cl. rewrite <- (shift_q_loc n). auto.
  - (* t_ref *)
    specialize (IHhas_type Hwf G2). rewrite <- Heqn in *. simpl. rewrite shift_q_fresh.
    constructor; auto; try shift_cl.
  - (* t_refat *)
    specialize (IHhas_type1 Hwf G2). specialize (IHhas_type2 Hwf G2). rewrite <- Heqn in *. simpl.
    eapply t_refat; eauto.
    + subst. rewrite qdiff_shift. rewrite local_locs_shift. auto.
    + rewrite local_locs_shift. auto.
  - (* t_deref *)
    specialize (IHhas_type Hwf G2). rewrite <- Heqn in *. simpl.
    eapply t_deref; eauto. rewrite local_locs_shift. auto.
  - (* t_assign *)
    specialize (IHhas_type1 Hwf G2). specialize (IHhas_type2 Hwf G2). rewrite <- Heqn in *. simpl. rewrite shift_q_empty.
    eapply t_assign; eauto.
    + subst. rewrite qdiff_shift. rewrite local_locs_shift. auto.
    + rewrite local_locs_shift. auto.
  - (* t_sub *)
    specialize (IHhas_type Hwf G2). rewrite <- Heqn in *.
    eapply t_sub. apply IHhas_type. subst; apply stp_shift; auto. apply shift_sub_fresh; auto. rewrite local_locs_shift; auto.
  - (* t_withr *)
    pose proof (has_type_closed _ _ _ _ _ _ H) as Hc. dest5 Hc.
    assert (Hwf' : wf_ctx ((bind_tm, false, TRef d1 T1, {♦}) :: (bind_tm, true, TUnit, {♦}) :: Γ)). {
      apply wf_ctx_cons. apply wf_ctx_cons; auto. intros. exfalso; eapply fresh_nofv; eauto.
      intros. exfalso; eapply fresh_nofv; eauto. }
    specialize (IHhas_type1 Hwf G2). specialize (IHhas_type2 Hwf' G2). rewrite <- Heqn in *.
    rewrite shift_fv_ext1 in IHhas_type2.
    rewrite (shift_open_tm' n Γ (shift_ctx n Γ ++ G2)) in IHhas_type2 by (rewrite length_shift_app; auto).
    cbn [shift_ctx map app shift_b] in IHhas_type2. rewrite shift_q_fresh in IHhas_type2.
    simpl. eapply t_withr with (φd := shift_q n φd).
    + exact IHhas_type1.
    + auto.
    + rewrite length_shift_app by (subst; auto). apply closed_ty_shift; auto.
    + rewrite length_shift_app by (subst; auto). apply closed_Qual_shift; auto.
    + rewrite length_shift_app by (subst; auto). apply closed_tm_shift; auto.
    + rewrite length_shift_app by (subst; auto). exact IHhas_type2.
    + auto.
    + rewrite local_locs_shift; auto.
  - (* t_withc *)
    specialize (IHhas_type Hwf G2). rewrite <- Heqn in *. simpl.
    erewrite (shift_q_closed _ _ d), (shift_ty_closed _ _ T) in *; eauto.
    constructor; auto.
Qed.

Lemma has_type_weaken_nil : forall φ Σ t T d, has_type [] φ Σ t T d -> forall Γ, has_type Γ φ Σ t T d.
Proof.
  intros. pose proof (has_type_closed _ _ _ _ _ _ H) as Hc. dest5 Hc. simpl in *.
  apply has_type_shift with (Γ2 := Γ) in H; auto. simpl in H.
  erewrite (shift_q_closed _ _ φ), (shift_tm_closed _ _ t), (shift_ty_closed _ _ T), (shift_q_closed _ _ d) in H; eauto.
Qed.

Lemma stp_weaken_nil : forall Σ T1 d1 T2 d2, stp [] Σ T1 d1 T2 d2 -> forall Γ, stp Γ Σ T1 d1 T2 d2.
Proof.
  intros. pose proof (stp_closed _ _ _ _ _ _ H) as [Hc1 Hc2]. pose proof (qstp_closed _ _ _ _ (stp_qstp _ _ _ _ _ _ H)) as [Hq1 Hq2].
  simpl in *. apply stp_shift with (Γ2 := Γ) in H; auto. simpl in H.
  erewrite (shift_q_closed _ _ d1), (shift_q_closed _ _ d2), (shift_ty_closed _ _ T1), (shift_ty_closed _ _ T2) in H; eauto.
Qed.

(* ===== D7 ===== *)

Lemma length_snoc : forall {A} (G : list A) (x : A), length (G ++ [x]) = S (length G).
Proof. intros. rewrite length_app. simpl. lia. Qed.

Lemma subst_fv_ext : forall (q dv : qual) m, subst_q (q ⊔ $!(S m) ⊔ $!(S (S m))) dv = (subst_q q dv ⊔ $!m ⊔ $!(S m)).
Proof. intros. rewrite !subst_q_or, !subst_q_fvS. auto. Qed.

Lemma subst_fv_ext1 : forall (q dv : qual) m, subst_q (q ⊔ $!(S (S m))) dv = (subst_q q dv ⊔ $!(S m)).
Proof. intros. rewrite !subst_q_or, !subst_q_fvS. auto. Qed.

Lemma subst_open_tm' : forall {A B} (G : list A) (G' : list B) t v l, length G = S (length G') -> closed_tm 0 0 l v ->
  subst_tm (open_tm' G t) v = open_tm' G' (subst_tm t v).
Proof. intros. unfold open_tm'. erewrite !subst_tm_open; eauto. rewrite H. simpl. auto. Qed.

Lemma subst_open_ty' : forall {A B} (G : list A) (G' : list B) T U dv l, length G = S (length G') -> closed_ty 0 0 l U -> closed_Qual 0 0 l dv↑ ->
  subst_ty (open_ty' G T) U dv = open_ty' G' (subst_ty T U dv).
Proof. intros. unfold open_ty', open_ty. erewrite !subst_ty_open; eauto. rewrite H. simpl. rewrite !subst_q_fvS. auto. Qed.

Lemma subst_openq' : forall {A B} (G : list A) (G' : list B) q dv l, length G = S (length G') -> closed_Qual 0 0 l dv↑ ->
  subst_q (openq' G q) dv = openq' G' (subst_q q dv).
Proof. intros. unfold openq', openq. erewrite !subst_q_open; eauto. rewrite H. rewrite !subst_q_fvS. auto. Qed.

Lemma subst_open_ty : forall T2 U' du V dv' U dv l, closed_ty 0 0 l U -> closed_Qual 0 0 l dv↑ ->
  subst_ty (T2 <~ᵀ U' ~ du ; V ~ dv') U dv = ((subst_ty T2 U dv) <~ᵀ (subst_ty U' U dv) ~ (subst_q du dv) ; (subst_ty V U dv) ~ (subst_q dv' dv)).
Proof. intros. unfold open_ty. erewrite !subst_ty_open; eauto. Qed.

Lemma subst_openq : forall (d2 df d1 dv : qual) l, closed_Qual 0 0 l dv↑ ->
  subst_q (d2 <~ᵈ df ; d1) dv = ((subst_q d2 dv) <~ᵈ (subst_q df dv) ; (subst_q d1 dv)).
Proof. intros. unfold openq. erewrite !subst_q_open; eauto. Qed.

Lemma subst_sub_fresh : forall (a b dv : qual), a ⊑↑ (b ⊔ {♦}) -> subst_q a dv ⊑↑ (subst_q b dv ⊔ {♦}).
Proof. intros. rewrite <- (subst_q_fresh dv). rewrite <- subst_q_or. apply subst_q_sub. auto. Qed.

Lemma subst_nofresh : forall (q dv : qual), ♦∉ dv -> ♦∉ q -> ♦∉ subst_q q dv.
Proof. intros. rewrite subst_q_fresh_iff; auto. Qed.

Lemma indexr_subst : forall (G : tenv) U dv i a, indexr i G = Some a -> indexr i (subst_ctx G U dv) = Some (subst_b U dv a).
Proof. intros. rewrite indexr_subst_ctx. rewrite H. auto. Qed.

#[global] Hint Resolve subst_q_sub subst_sub_fresh subst_nofresh : core.

Definition subst_ok (Σ : senv) (bx : bool) (Tx U : ty) (dx dv : qual) : Prop :=
  closed_ty 0 0 (length Σ) Tx /\ closed_ty 0 0 (length Σ) U /\ stp [] Σ U ∅ Tx ∅ /\
  closed_Qual 0 0 (length Σ) dx↑ /\ closed_Qual 0 0 (length Σ) dv↑ /\ ♦∉ dv /\
  (♦∉ dx -> dv ⊑↑ dx) /\ (bx = true -> ♦∉ dx -> dx ⊑↑ dv).

Ltac dok Hok := let H := fresh in pose proof Hok as H; destruct H as (HTx & HU & HUsub & Hdx & Hdv & Hdvf & Hq & Hself).

Lemma qstp_subst : forall E Σ d1 d2, qstp E Σ d1 d2 -> forall Γ bk bx Tx Ux dx dv, E = Γ ++ [(bk, bx, Tx, dx)] -> subst_ok Σ bx Tx Ux dx dv ->
  qstp (subst_ctx Γ Ux dv) Σ (subst_q d1 dv) (subst_q d2 dv).
Proof.
  induction 1; intros G bk bx Tx Ux dx dv HE Hok; subst; dok Hok.
  - constructor; auto. rewrite subst_ctx_length. rewrite length_snoc in H0. eapply closed_Qual_subst; eauto.
  - destruct f.
    + rewrite indexr_snoc_0 in H. injection H as E1 E2 E3 E4. subst. rewrite subst_q_or, subst_q_fv0. erewrite subst_q_closed by eauto.
      apply qstp_sub. apply Subq_or_lub; auto. rewrite subst_ctx_length. eapply closed_Qual_mono; eauto; lia.
    + rewrite indexr_snoc_S in H. apply (indexr_subst _ Ux dv) in H. simpl in H.
      rewrite subst_q_or, subst_q_fvS. eapply qs_self; eauto. eapply closed_Qual_subst; eauto.
  - destruct f.
    + rewrite indexr_snoc_0 in H. injection H as E1 E2 E3 E4. subst. rewrite subst_q_or, subst_q_fv0. erewrite subst_q_closed by eauto.
      apply qstp_sub. apply Subq_or_lub; auto. rewrite subst_ctx_length. eapply closed_Qual_mono; eauto; lia.
    + rewrite indexr_snoc_S in H. apply (indexr_subst _ Ux dv) in H. simpl in H.
      rewrite subst_q_or, subst_q_fvS. eapply qs_self_all; eauto. eapply closed_Qual_subst; eauto.
  - destruct x.
    + rewrite indexr_snoc_0 in H. injection H as E1 E2 E3 E4. subst. rewrite subst_q_fv0. erewrite subst_q_closed by eauto.
      apply qstp_sub; auto. rewrite subst_ctx_length. eapply closed_Qual_mono; eauto; lia.
    + rewrite indexr_snoc_S in H. apply (indexr_subst _ Ux dv) in H. simpl in H.
      rewrite subst_q_fvS. eapply qs_qvar; eauto. eapply closed_ty_subst; eauto. eapply closed_Qual_subst; eauto.
  - destruct x.
    + rewrite indexr_snoc_0 in H. injection H as E1 E2 E3 E4. subst. rewrite subst_q_fv0. erewrite subst_q_closed by eauto.
      apply qstp_sub; auto. rewrite subst_ctx_length. eapply closed_Qual_mono; eauto; lia.
    + rewrite indexr_snoc_S in H. apply (indexr_subst _ Ux dv) in H. simpl in H.
      rewrite subst_q_fvS. eapply qs_qvar_ty; eauto. eapply closed_ty_subst; eauto. eapply closed_Qual_subst; eauto.
  - rewrite !subst_q_or. apply qs_cong; eauto. rewrite subst_ctx_length. rewrite length_snoc in H0. eapply closed_Qual_subst; eauto.
  - eapply qs_trans; eauto.
Qed.

Lemma stp_subst : forall E Σ T1 d1 T2 d2, stp E Σ T1 d1 T2 d2 -> forall Γ bk bx Tx Ux dx dv, E = Γ ++ [(bk, bx, Tx, dx)] -> subst_ok Σ bx Tx Ux dx dv ->
  stp (subst_ctx Γ Ux dv) Σ (subst_ty T1 Ux dv) (subst_q d1 dv) (subst_ty T2 Ux dv) (subst_q d2 dv).
Proof.
  induction 1; intros G bk bx Tx Ux dx dv HE Hok; subst; dok Hok.
  - constructor. rewrite subst_ctx_length. rewrite length_snoc in H. eapply closed_ty_subst; eauto. eapply qstp_subst; eauto.
  - destruct x; simpl.
    + apply stp_refl. eapply closed_ty_mono; eauto; lia. eapply qstp_subst; eauto.
    + rewrite indexr_snoc_S in H. eapply s_tvar_refl. eapply indexr_subst; eauto. eapply qstp_subst; eauto.
  - destruct x; simpl.
    + rewrite indexr_snoc_0 in H. injection H as E1 E2 E3 E4. subst. specialize (IHstp G _ _ _ Ux _ dv eq_refl Hok).
      erewrite subst_ty_closed in IHstp; eauto.
      pose proof (qstp_closed _ _ _ _ (stp_qstp _ _ _ _ _ _ IHstp)) as [Hc1 Hc2].
      eapply s_trans; [ | apply IHstp]. eapply stp_qual_irrel. apply stp_weaken_nil. eauto. apply qstp_refl; auto.
    + rewrite indexr_snoc_S in H. apply (indexr_subst _ Ux dv) in H. simpl in H. erewrite subst_ty_closed in H; eauto.
      eapply s_tvar_trans; eauto. specialize (IHstp G bk bx Tx Ux dx dv eq_refl Hok). erewrite subst_ty_closed in IHstp; eauto.
  - simpl. specialize (IHstp2 ((bind_ty, false, T3, d3) :: (bind_tm, true, TAll d1 d2 T1 T2, {♦}) :: G) bk bx Tx Ux dx dv eq_refl Hok).
    simpl in IHstp2. rewrite subst_q_fresh in IHstp2.
    erewrite !(subst_open_ty' (G ++ [(bk, bx, Tx, dx)]) (subst_ctx G Ux dv)), !(subst_openq' (G ++ [(bk, bx, Tx, dx)]) (subst_ctx G Ux dv)) in IHstp2; eauto;
      try (rewrite length_snoc, subst_ctx_length; auto).
    eapply s_all; eauto.
    + rewrite subst_ctx_length. rewrite length_snoc in H. apply (closed_ty_subst _ _ _ (TAll d1 d2 T1 T2) Ux dv) in H; auto.
    + rewrite subst_ctx_length. rewrite length_snoc in H0. apply (closed_ty_subst _ _ _ (TAll d3 d4 T3 T4) Ux dv) in H0; auto.
    + eapply qstp_subst; eauto.
  - constructor. eapply qstp_subst; eauto.
  - simpl. constructor; try (eapply qstp_subst; eauto).
    specialize (IHstp1 G bk bx Tx Ux dx dv eq_refl Hok). rewrite subst_q_empty in IHstp1. auto.
    specialize (IHstp2 G bk bx Tx Ux dx dv eq_refl Hok). rewrite subst_q_empty in IHstp2. auto.
  - simpl. specialize (IHstp2 ((bind_tm, false, T3, d3) :: (bind_tm, true, TFun d1 d2 T1 T2, {♦}) :: G) bk bx Tx Ux dx dv eq_refl Hok).
    simpl in IHstp2. rewrite subst_q_fresh in IHstp2.
    erewrite !(subst_open_ty' (G ++ [(bk, bx, Tx, dx)]) (subst_ctx G Ux dv)), !(subst_openq' (G ++ [(bk, bx, Tx, dx)]) (subst_ctx G Ux dv)) in IHstp2; eauto;
      try (rewrite length_snoc, subst_ctx_length; auto).
    eapply s_fun; eauto.
    + rewrite subst_ctx_length. rewrite length_snoc in H. apply (closed_ty_subst _ _ _ (TFun d1 d2 T1 T2) Ux dv) in H; auto.
    + rewrite subst_ctx_length. rewrite length_snoc in H0. apply (closed_ty_subst _ _ _ (TFun d3 d4 T3 T4) Ux dv) in H0; auto.
    + eapply qstp_subst; eauto.
  - eapply s_trans; eauto.
Qed.

(* ---------- separation side condition for substitution ---------- *)

Lemma fv_or2_inv : forall (X : qual) i m, qfvs (X ⊔ $!m ⊔ $!(S m)) i = true -> i <> m -> i <> S m -> qfvs X i = true.
Proof. intros. qcrush. Qed.
Lemma locs_or2_inv : forall (X : qual) l m, qlocs (X ⊔ $!m ⊔ $!(S m)) l = true -> qlocs X l = true.
Proof. intros. qcrush. Qed.
Definition sep_cond (E : tenv) (φ dv dx : qual) : Prop := exists X, (φ ⊔ {♦}) ⊑↑ X /\ sep_ok E dv dx X.

Lemma sep_mono : forall E (φ φ' dv dx : qual), sep_cond E φ dv dx -> φ' ⊑↑ (φ ⊔ {♦}) -> sep_cond E φ' dv dx.
Proof.
  intros. destruct H as [X [H1 H2]]. exists X. split; auto. eapply Subq_trans; [ | apply H1].
  apply Subq_or_lub; auto.
Qed.

Lemma sep_ext : forall E (φ dv dx : qual) a s, sep_cond E φ dv dx -> snd a ⊑↑ (φ ⊔ {♦}) -> snd s ⊑↑ (φ ⊔ {♦}) ->
  sep_cond (a :: s :: E) (φ ⊔ $!(length E) ⊔ $!(S (length E))) dv dx.
Proof.
  intros. destruct H as [X [HX [Hcl Hl]]]. exists (X ⊔ $!(length E) ⊔ $!(S (length E))). split; [ | split].
  - clear - HX. qcrush.
  - intros i b Hi Hfv.
    assert (snd b ⊑↑ X). {
      destruct (Nat.eqb_spec i (S (length E))).
      + subst. simpl in Hi. rewrite Nat.eqb_refl in Hi. inversion Hi; subst. eapply Subq_trans; eauto.
      + destruct (Nat.eqb_spec i (length E)).
        * subst. simpl in Hi. destruct (Nat.eqb_spec (length E) (S (length E))); try lia. rewrite Nat.eqb_refl in Hi. inversion Hi; subst. eapply Subq_trans; eauto.
        * simpl in Hi. destruct (Nat.eqb_spec i (S (length E))); try lia. destruct (Nat.eqb_spec i (length E)); try lia.
          apply Hcl with (i := i); auto. eapply fv_or2_inv; eauto. }
    eapply Subq_trans; [apply H | apply Subq_or_l].
  - intros l HX' Hdv. apply Hl; auto. eapply locs_or2_inv; eauto.
Qed.

Lemma qt_overlap_subst : forall (G : tenv) bk bx Tx dx U dv (q1 q2 X : qual) l,
  closed_Qual 0 0 l dv↑ -> ♦∉ dv ->
  sep_ok (G ++ [(bk, bx, Tx, dx)]) dv dx X -> q1 ⊑↑ X -> q2 ⊑↑ X ->
  (q_trans_tenv (subst_ctx G U dv) (subst_q q1 dv) ⋒ q_trans_tenv (subst_ctx G U dv) (subst_q q2 dv))
    ⊑↑ subst_q (q_trans_tenv (G ++ [(bk, bx, Tx, dx)]) q1 ⋒ q_trans_tenv (G ++ [(bk, bx, Tx, dx)]) q2) dv.
Proof.
  intros. destruct H1 as [Hcl Hl].
  unfold q_trans_tenv. rewrite subst_ctx_length, length_snoc.
  eapply overlap_subst_core with (Am := q_trans'' (G ++ [(bk, bx, Tx, dx)]) q1 (length G))
                                 (Bm := q_trans'' (G ++ [(bk, bx, Tx, dx)]) q2 (length G)) (X := X) (dx := dx); eauto.
  - eapply qt_subst; eauto.
  - eapply qt_subst; eauto.
  - apply qt_fuel.
  - apply qt_fuel.
  - intros. change dx with (snd (bk, bx, Tx, dx)). eapply qt_add; eauto. apply indexr_snoc_0.
  - intros. change dx with (snd (bk, bx, Tx, dx)). eapply qt_add; eauto. apply indexr_snoc_0.
  - apply qt_bound; auto.
  - apply qt_bound; auto.
Qed.

Lemma ll_or_empty : forall (a b : qual), (a ⊔ b) = ∅ -> a = ∅ /\ b = ∅.
Proof.
  intros. split; apply Subq_antisym.
  - rewrite <- H. auto.
  - apply Subq_intro; simpl; intros; discriminate.
  - rewrite <- H. auto.
  - apply Subq_intro; simpl; intros; discriminate.
Qed.

Lemma loc_or_nonempty : forall l (a : qual), (&!l ⊔ a) <> ∅.
Proof. intros. intro. apply (f_equal (fun q => qlocs q l)) in H. simpl in H. unfold n_or, n_one, n_empty in H. rewrite Nat.eqb_refl in H. discriminate. Qed.

Lemma qdiff_empty : forall (q : qual), qdiff q ∅ = q.
Proof. intros. qeq. Qed.

Ltac llsplit := repeat match goal with
  | H : (local_locs _ ⊔ local_locs _) = ∅ |- _ => apply ll_or_empty in H as [? ?]
  | H : (&! _ ⊔ local_locs _) = ∅ |- _ => apply loc_or_nonempty in H; contradiction
  end.

Ltac phid := repeat match goal with
  | Hl : local_locs ?t = ∅, H : context [qdiff ?p (local_locs ?t)] |- _ => rewrite Hl in H
  | Hl : local_locs ?t = ∅ |- context [qdiff ?p (local_locs ?t)] => rewrite Hl
  end; rewrite ?qdiff_empty in *.
Ltac qdl := rewrite local_locs_subst by auto; match goal with Hl : local_locs ?t = ∅ |- qdiff _ (local_locs ?t) = _ => rewrite Hl; apply qdiff_empty end.
Ltac ks := rewrite ?local_locs_subst by auto;
  repeat match goal with
  | H : local_locs ?t = ∅ |- context [local_locs ?t] => rewrite H
  end; try apply kill_sep_empty; try (apply kill_sep_orL; apply kill_sep_empty).

Lemma has_type_subst : forall E φ Σ t T d, has_type E φ Σ t T d ->
  forall Γ bk bx Tx U dx dv v, E = Γ ++ [(bk, bx, Tx, dx)] -> subst_ok Σ bx Tx U dx dv ->
  local_locs t = ∅ -> sep_cond E φ dv dx ->
  closed_tm 0 0 (length Σ) v -> local_locs v = ∅ ->
  (bk = bind_tm -> forall Γ' φ', closed_Qual 0 (length Γ') (length Σ) φ'↑ -> dv ⊑↑ φ' -> has_type Γ' φ' Σ v Tx dv) ->
  has_type (subst_ctx Γ U dv) (subst_q φ dv) Σ (subst_tm t v) (subst_ty T U dv) (subst_q d dv).
Proof.
  induction 1; intros G bk bx Tx Ux dx dv v HE Hok Hll Hsep Hvc Hvll Hv; subst; dok Hok; simpl in Hll; llsplit.
  - (* t_tabs *)
    rewrite length_snoc in *.
    specialize (IHhas_type ((bind_ty, false, T1, d1) :: (bind_tm, true, TAll d1 d2 T1 T2, df) :: G) bk bx Tx Ux dx dv v eq_refl Hok).
    rewrite local_locs_open' in IHhas_type.
    specialize (IHhas_type Hll).
    assert (Hs : sep_cond ((bind_ty, false, T1, d1) :: (bind_tm, true, TAll d1 d2 T1 T2, df) :: G ++ [(bk, bx, Tx, dx)]) (df ⊔ $! (S (length G)) ⊔ $! (S (S (length G)))) dv dx). {
      rewrite <- length_snoc with (x := (bk, bx, Tx, dx)). apply sep_ext; simpl; auto. eapply sep_mono; eauto. apply sub_fresh_or; auto. }
    specialize (IHhas_type Hs Hvc Hvll Hv). rewrite subst_fv_ext in IHhas_type.
    erewrite (subst_open_tm' _ (subst_ctx G Ux dv)), (subst_open_ty' _ (subst_ctx G Ux dv)), (subst_openq' _ (subst_ctx G Ux dv)) in IHhas_type; eauto;
      try (rewrite length_snoc, subst_ctx_length; auto).
    simpl. apply t_tabs; try rewrite subst_ctx_length; auto.
    + eapply closed_tm_subst; eauto.
    + apply (closed_ty_subst _ _ _ (TAll d1 d2 T1 T2)); auto.
    + eapply closed_Qual_subst; eauto.
    + ks.
  - (* t_tapp *)
    specialize (IHhas_type G bk bx Tx Ux dx dv v eq_refl Hok Hll Hsep Hvc Hvll Hv).
    erewrite subst_open_ty, subst_openq; eauto. simpl. rewrite subst_q_empty.
    apply t_tapp; auto; try rewrite subst_ctx_length.
    + eapply closed_ty_subst; eauto. rewrite <- length_snoc with (x := (bk, bx, Tx, dx)). auto.
    + eapply closed_Qual_subst; eauto. rewrite <- length_snoc with (x := (bk, bx, Tx, dx)). auto.
    + rewrite <- (subst_q_empty dv). erewrite <- subst_openq; eauto.
    + eapply not_free_subst; eauto.
    + ks.
    + ks.
  - (* t_tapp_fresh *)
    pose proof Hsep as Hsep'. destruct Hsep' as [X [HX HXok]].
    specialize (IHhas_type G bk bx Tx Ux dx dv v eq_refl Hok Hll Hsep Hvc Hvll Hv).
    pose proof (has_type_closed _ _ _ _ _ _ H) as Hc0. dest5 Hc0.
    pose proof (has_type_closed _ _ _ _ _ _ IHhas_type) as Hc. destruct Hc as (Hc1 & Hc2 & Hc3 & Hc4 & Hc5).
    rewrite subst_ctx_length in *. rewrite length_snoc in *.
    assert (Hov1 : (q_trans_tenv (subst_ctx G Ux dv) (subst_q df dv) ⋒ q_trans_tenv (subst_ctx G Ux dv) (subst_q d1 dv))
        ⊑↑ subst_q (q_trans_tenv (G ++ [(bk, bx, Tx, dx)]) df ⋒ q_trans_tenv (G ++ [(bk, bx, Tx, dx)]) d1) dv). {
      eapply qt_overlap_subst; eauto; eapply Subq_trans; eauto; eapply Subq_trans; eauto; apply Subq_or_mono; auto. }
    assert (Hov2 : (q_trans_tenv (subst_ctx G Ux dv) (subst_q d1 dv) ⋒ q_trans_tenv (subst_ctx G Ux dv) (subst_q df dv))
        ⊑↑ subst_q (q_trans_tenv (G ++ [(bk, bx, Tx, dx)]) d1 ⋒ q_trans_tenv (G ++ [(bk, bx, Tx, dx)]) df) dv). {
      eapply qt_overlap_subst; eauto; eapply Subq_trans; eauto; eapply Subq_trans; eauto; apply Subq_or_mono; auto. }
    simpl in IHhas_type. simpl in Hc3. inversion Hc3; subst.
    erewrite subst_open_ty, subst_openq; eauto. simpl. rewrite subst_q_empty.
    apply t_tapp_fresh; auto; try rewrite subst_ctx_length.
    + eapply t_sub. apply IHhas_type.
      * eapply s_all; try rewrite subst_ctx_length; auto.
        -- constructor; auto. eapply closed_Qual_sub; eauto.
        -- apply qstp_refl. rewrite subst_ctx_length. auto.
        -- apply stp_refl. rewrite subst_ctx_length; auto. apply qstp_sub; auto. rewrite subst_ctx_length; auto.
        -- apply stp_refl. simpl. rewrite subst_ctx_length. apply closed_ty_open'; auto; try (rewrite subst_ctx_length; auto).
           apply qstp_refl. simpl. rewrite subst_ctx_length. apply closed_qual_open'; auto; rewrite subst_ctx_length; auto.
      * eapply Subq_trans; eauto.
      * ks.
    + eapply closed_ty_subst; eauto.
    + eapply closed_Qual_subst; eauto.
    + intros. eapply not_free_subst; eauto. apply H3. rewrite <- subst_q_fresh_iff; eauto.
    + eapply not_free_subst; eauto.
    + rewrite <- (subst_q_empty dv). erewrite <- subst_openq; eauto.
    + eapply Subq_trans. apply Hov2. rewrite <- (subst_q_fresh dv). rewrite <- subst_q_or. auto.
    + ks.
    + ks.
    + ks.
  - (* t_base *)
    simpl. rewrite subst_q_empty. constructor. rewrite subst_ctx_length. eapply closed_Qual_subst; eauto. rewrite <- length_snoc with (x := (bk, bx, Tx, dx)). auto.
  - (* t_var *)
    destruct x; simpl.
    + rewrite indexr_snoc_0 in H. injection H as E1 E2 E3 E4. subst. rewrite subst_q_fv0.
      erewrite subst_ty_closed; eauto. apply Hv; auto.
      rewrite subst_ctx_length. eapply closed_Qual_subst; eauto. rewrite <- length_snoc with (x := (bind_tm, b, T, d)). auto.
      match goal with Hx : $!0 ⊑↑ φ |- _ => pose proof (subst_q_sub _ _ dv Hx) as Hs; rewrite subst_q_fv0 in Hs; exact Hs end.
    + rewrite indexr_snoc_S in H. apply (indexr_subst _ Ux dv) in H. simpl in H. rewrite subst_q_fvS.
      eapply t_var; eauto.
      * match goal with Hx : $!(S x) ⊑↑ φ |- _ => pose proof (subst_q_sub _ _ dv Hx) as Hs; rewrite subst_q_fvS in Hs; exact Hs end.
      * rewrite subst_ctx_length. eapply closed_Qual_subst; eauto. rewrite <- length_snoc with (x := (bk, bx, Tx, dx)). auto.
      * eapply closed_ty_subst; eauto.
      * eapply closed_Qual_subst; eauto.
  - (* t_abs *)
    rewrite length_snoc in *.
    specialize (IHhas_type ((bind_tm, false, T1, d1) :: (bind_tm, true, TFun d1 d2 T1 T2, df) :: G) bk bx Tx Ux dx dv v eq_refl Hok).
    rewrite local_locs_open' in IHhas_type.
    specialize (IHhas_type Hll).
    assert (Hs : sep_cond ((bind_tm, false, T1, d1) :: (bind_tm, true, TFun d1 d2 T1 T2, df) :: G ++ [(bk, bx, Tx, dx)]) (df ⊔ $! (S (length G)) ⊔ $! (S (S (length G)))) dv dx). {
      rewrite <- length_snoc with (x := (bk, bx, Tx, dx)). apply sep_ext; simpl; auto. eapply sep_mono; eauto. apply sub_fresh_or; auto. }
    specialize (IHhas_type Hs Hvc Hvll Hv). rewrite subst_fv_ext in IHhas_type.
    erewrite (subst_open_tm' _ (subst_ctx G Ux dv)), (subst_open_ty' _ (subst_ctx G Ux dv)), (subst_openq' _ (subst_ctx G Ux dv)) in IHhas_type; eauto;
      try (rewrite length_snoc, subst_ctx_length; auto).
    simpl. apply t_abs; try rewrite subst_ctx_length; auto.
    + eapply closed_tm_subst; eauto.
    + apply (closed_ty_subst _ _ _ (TFun d1 d2 T1 T2)); auto.
    + eapply closed_Qual_subst; eauto.
    + ks.
  - (* t_app *)
    phid.
    specialize (IHhas_type1 G bk bx Tx Ux dx dv v eq_refl Hok). specialize (IHhas_type1 ltac:(assumption) Hsep Hvc Hvll Hv).
    pose proof (has_type_closed _ _ _ _ _ _ H0) as Hc0. dest5 Hc0.
    specialize (IHhas_type2 G bk bx Tx Ux dx dv v eq_refl Hok). specialize (IHhas_type2 ltac:(assumption) Hsep Hvc Hvll Hv).
    erewrite subst_open_ty, subst_openq; eauto. simpl. rewrite subst_q_empty.
    eapply t_app; eauto.
    + rewrite <- (subst_q_empty dv). erewrite <- subst_openq; eauto.
    + eapply not_free_subst; eauto.
    + qdl.
    + ks.
    + ks.
  - (* t_app_fresh *)
    phid.
    pose proof Hsep as Hsep'. destruct Hsep' as [X [HX HXok]].
    specialize (IHhas_type1 G bk bx Tx Ux dx dv v eq_refl Hok). specialize (IHhas_type1 ltac:(assumption) Hsep Hvc Hvll Hv).
    specialize (IHhas_type2 G bk bx Tx Ux dx dv v eq_refl Hok). specialize (IHhas_type2 ltac:(assumption) Hsep Hvc Hvll Hv).
    pose proof (has_type_closed _ _ _ _ _ _ H) as Hc0. dest5 Hc0.
    pose proof (has_type_closed _ _ _ _ _ _ H0) as Hc2. dest5 Hc2.
    pose proof (has_type_closed _ _ _ _ _ _ IHhas_type1) as Hc. destruct Hc as (Hc1 & Hc2 & Hc3 & Hc4 & Hc5).
    rewrite subst_ctx_length in *. rewrite length_snoc in *.
    assert (Hov1 : (q_trans_tenv (subst_ctx G Ux dv) (subst_q df dv) ⋒ q_trans_tenv (subst_ctx G Ux dv) (subst_q d1 dv))
        ⊑↑ subst_q (q_trans_tenv (G ++ [(bk, bx, Tx, dx)]) df ⋒ q_trans_tenv (G ++ [(bk, bx, Tx, dx)]) d1) dv). {
      eapply qt_overlap_subst; eauto; eapply Subq_trans; eauto; eapply Subq_trans; eauto; apply Subq_or_mono; auto. }
    assert (Hov2 : (q_trans_tenv (subst_ctx G Ux dv) (subst_q d1 dv) ⋒ q_trans_tenv (subst_ctx G Ux dv) (subst_q df dv))
        ⊑↑ subst_q (q_trans_tenv (G ++ [(bk, bx, Tx, dx)]) d1 ⋒ q_trans_tenv (G ++ [(bk, bx, Tx, dx)]) df) dv). {
      eapply qt_overlap_subst; eauto; eapply Subq_trans; eauto; eapply Subq_trans; eauto; apply Subq_or_mono; auto. }
    simpl in IHhas_type1. simpl in Hc3. inversion Hc3; subst.
    erewrite subst_open_ty, subst_openq; eauto. simpl. rewrite subst_q_empty.
    eapply t_app_fresh; eauto.
    + eapply t_sub. apply IHhas_type1.
      * eapply s_fun; try rewrite subst_ctx_length; auto.
        -- constructor; auto. eapply closed_Qual_sub; eauto.
        -- apply qstp_refl. rewrite subst_ctx_length. auto.
        -- apply stp_refl. rewrite subst_ctx_length; auto. apply qstp_sub; auto. rewrite subst_ctx_length; auto.
        -- apply stp_refl. simpl. rewrite subst_ctx_length. apply closed_ty_open'; auto; try (rewrite subst_ctx_length; auto).
           apply qstp_refl. simpl. rewrite subst_ctx_length. apply closed_qual_open'; auto; rewrite subst_ctx_length; auto.
      * eapply Subq_trans; eauto.
      * ks.
    + intros. eapply not_free_subst; eauto. apply H1. rewrite <- subst_q_fresh_iff; eauto.
    + eapply not_free_subst; eauto.
    + rewrite <- (subst_q_empty dv). erewrite <- subst_openq; eauto.
    + eapply Subq_trans. apply Hov2. rewrite <- (subst_q_fresh dv). rewrite <- subst_q_or. auto.
    + qdl.
    + ks.
    + ks.
    + ks.
  - (* t_loc *)
    simpl. rewrite subst_q_loc. erewrite (subst_q_closed _ _ q), (subst_ty_closed _ _ T); eauto.
    constructor; auto. rewrite subst_ctx_length. eapply closed_Qual_subst; eauto. rewrite <- length_snoc with (x := (bk, bx, Tx, dx)). auto.
    rewrite <- (subst_q_loc l dv). auto.
  - (* t_ref *)
    specialize (IHhas_type G bk bx Tx Ux dx dv v eq_refl Hok Hll Hsep Hvc Hvll Hv).
    simpl. rewrite subst_q_fresh. constructor; auto.
    rewrite subst_ctx_length. eapply closed_ty_subst; eauto. rewrite <- length_snoc with (x := (bk, bx, Tx, dx)). auto.
  - (* t_refat *)
    phid.
    specialize (IHhas_type1 G bk bx Tx Ux dx dv v eq_refl Hok). specialize (IHhas_type1 ltac:(assumption) Hsep Hvc Hvll Hv).
    specialize (IHhas_type2 G bk bx Tx Ux dx dv v eq_refl Hok). specialize (IHhas_type2 ltac:(assumption) Hsep Hvc Hvll Hv).
    simpl. eapply t_refat; eauto.
    + qdl.
    + ks.
  - (* t_deref *)
    specialize (IHhas_type G bk bx Tx Ux dx dv v eq_refl Hok Hll Hsep Hvc Hvll Hv).
    simpl. eapply t_deref; eauto. ks.
  - (* t_assign *)
    phid.
    specialize (IHhas_type1 G bk bx Tx Ux dx dv v eq_refl Hok). specialize (IHhas_type1 ltac:(assumption) Hsep Hvc Hvll Hv).
    specialize (IHhas_type2 G bk bx Tx Ux dx dv v eq_refl Hok). specialize (IHhas_type2 ltac:(assumption) Hsep Hvc Hvll Hv).
    simpl. rewrite subst_q_empty. eapply t_assign; eauto.
    + qdl.
    + ks.
  - (* t_sub *)
    specialize (IHhas_type G bk bx Tx Ux dx dv v eq_refl Hok Hll Hsep Hvc Hvll Hv).
    eapply t_sub; eauto. eapply stp_subst; eauto. ks.
  - (* t_withr *)
    rewrite length_snoc in *.
    specialize (IHhas_type1 G bk bx Tx Ux dx dv v eq_refl Hok). specialize (IHhas_type1 ltac:(assumption) Hsep Hvc Hvll Hv).
    specialize (IHhas_type2 ((bind_tm, false, TRef d1 T1, {♦}) :: (bind_tm, true, TUnit, {♦}) :: G) bk bx Tx Ux dx dv v eq_refl Hok).
    rewrite local_locs_open' in IHhas_type2. specialize (IHhas_type2 ltac:(assumption)).
    assert (Hs : sep_cond ((bind_tm, false, TRef d1 T1, {♦}) :: (bind_tm, true, TUnit, {♦}) :: G ++ [(bk, bx, Tx, dx)]) (φd ⊔ $! (S (S (length G)))) dv dx). {
      eapply sep_mono. apply sep_ext with (φ := φd).
      - eapply sep_mono; eauto. apply sub_fresh_or; auto.
      - simpl. apply Subq_or_r.
      - simpl. apply Subq_or_r.
      - rewrite length_snoc. clear. qcrush. }
    specialize (IHhas_type2 Hs Hvc Hvll Hv). rewrite subst_fv_ext1 in IHhas_type2.
    erewrite (subst_open_tm' _ (subst_ctx G Ux dv)) in IHhas_type2; eauto; try (rewrite length_snoc, subst_ctx_length; auto).
    simpl in IHhas_type2. rewrite subst_q_fresh in IHhas_type2.
    simpl. eapply t_withr with (φd := subst_q φd dv); eauto; try rewrite subst_ctx_length.
    + eapply closed_ty_subst; eauto.
    + eapply closed_Qual_subst; eauto.
    + eapply closed_tm_subst; eauto.
    + exact IHhas_type2.
    + ks.
Qed.

(* ===== D8 ===== *)

(* ---------- store extension ---------- *)

Lemma extends_2D_length : forall (Σ' Σ : senv), Σ' ⊇₂ Σ -> length Σ <= length Σ'.
Proof.
  intros. destruct (length Σ) eqn:E. lia.
  destruct (indexr_lt_some Σ n) as [c Hc]. lia.
  apply H in Hc as [c' [Hc' _]]. apply indexr_some_lt in Hc'. lia.
Qed.

Lemma extends_2D_sindexr : forall (Σ' Σ : senv) l o v, Σ' ⊇₂ Σ -> sindexr l o Σ = Some v -> sindexr l o Σ' = Some v.
Proof.
  intros. apply sindexr_indexr in H0 as [c [Hc Ho]]. apply H in Hc as [c' [Hc' [l' Hl']]]. subst.
  eapply indexr_sindexr; eauto. apply indexr_extend. auto.
Qed.

Ltac clmono := first [ eapply closed_Qual_mono; eauto; lia | eapply closed_ty_mono; eauto; lia | eapply closed_tm_mono; eauto; lia ].

Lemma qstp_store : forall Γ Σ d1 d2, qstp Γ Σ d1 d2 -> forall Σ', length Σ <= length Σ' -> qstp Γ Σ' d1 d2.
Proof.
  induction 1; intros.
  - apply qs_sq; auto. clmono.
  - eapply qs_self; eauto. clmono.
  - eapply qs_self_all; eauto. clmono.
  - eapply qs_qvar; eauto; clmono.
  - eapply qs_qvar_ty; eauto; clmono.
  - apply qs_cong; auto. clmono.
  - eapply qs_trans; eauto.
Qed.

Lemma stp_store : forall Γ Σ T1 d1 T2 d2, stp Γ Σ T1 d1 T2 d2 -> forall Σ', length Σ <= length Σ' -> stp Γ Σ' T1 d1 T2 d2.
Proof.
  induction 1; intros.
  - constructor; eauto using qstp_store. clmono.
  - econstructor; eauto using qstp_store.
  - eapply s_tvar_trans; eauto. clmono.
  - eapply s_all; eauto using qstp_store; clmono.
  - constructor; eauto using qstp_store.
  - constructor; eauto using qstp_store.
  - eapply s_fun; eauto using qstp_store; clmono.
  - eapply s_trans; eauto.
Qed.

Lemma has_type_store : forall Γ φ Σ t T d, has_type Γ φ Σ t T d -> forall Σ', Σ' ⊇₂ Σ -> has_type Γ φ Σ' t T d.
Proof.
  induction 1; intros Σ' Hext; pose proof (extends_2D_length _ _ Hext) as Hlen.
  - eapply t_tabs; eauto; clmono.
  - eapply t_tapp; eauto; clmono.
  - eapply t_tapp_fresh; eauto; clmono.
  - eapply t_base; eauto; clmono.
  - eapply t_var; eauto; clmono.
  - eapply t_abs; eauto; clmono.
  - eapply t_app; eauto.
  - eapply t_app_fresh; eauto.
  - eapply t_loc; eauto using extends_2D_sindexr; clmono.
  - eapply t_ref; eauto; clmono.
  - eapply t_refat; eauto.
  - eapply t_deref; eauto.
  - eapply t_assign; eauto.
  - eapply t_sub; eauto. eapply stp_store; eauto.
  - eapply t_withr; eauto; clmono.
  - eapply t_withc; eauto; try clmono. lia.
Qed.

(* ---------- φ weakening ---------- *)

Lemma qdiff_mono : forall (a b L : qual), a ⊑↑ b -> qdiff a L ⊑↑ qdiff b L.
Proof. intros. qcrush. Qed.

Lemma has_type_phi : forall Γ φ Σ t T d, has_type Γ φ Σ t T d -> forall φ', φ ⊑↑ φ' -> closed_Qual 0 (length Γ) (length Σ) φ'↑ -> has_type Γ φ' Σ t T d.
Proof.
  induction 1; intros φ' Hsub Hcl; subst.
  - eapply t_tabs; eauto. eapply Subq_trans; eauto.
  - eapply t_tapp; eauto. eapply Subq_trans; eauto. apply Subq_or_mono; auto. eapply Subq_trans; eauto.
  - eapply t_tapp_fresh; eauto. eapply Subq_trans; eauto. apply Subq_or_mono; auto.
    eapply Subq_trans; eauto. apply Subq_or_mono; auto. eapply Subq_trans; eauto. apply Subq_or_mono; auto.
  - constructor; auto.
  - eapply t_var; eauto. eapply Subq_trans; eauto.
  - eapply t_abs; eauto. eapply Subq_trans; eauto.
  - eapply t_app with (φd := qdiff φ' (local_locs t1)); eauto.
    all: try (apply IHhas_type2; [apply qdiff_mono; auto | apply closed_Qual_qdiff; auto]).
    all: try (eapply Subq_trans; eauto; apply Subq_or_mono; auto).
  - eapply t_app_fresh with (φd := qdiff φ' (local_locs t1)); eauto.
    all: try (apply IHhas_type2; [apply qdiff_mono; auto | apply closed_Qual_qdiff; auto]).
    all: try (eapply Subq_trans; eauto; apply Subq_or_mono; auto).
  - eapply t_loc; eauto. eapply Subq_trans; eauto.
  - eapply t_ref; eauto.
  - eapply t_refat with (φd := qdiff φ' (local_locs t2)); eauto.
    apply IHhas_type1; [apply qdiff_mono; auto | apply closed_Qual_qdiff; auto].
  - eapply t_deref; eauto. eapply Subq_trans; eauto.
  - eapply t_assign with (φd := qdiff φ' (local_locs t1)); eauto.
    apply IHhas_type2; [apply qdiff_mono; auto | apply closed_Qual_qdiff; auto].
  - eapply t_sub; eauto. eapply Subq_trans; eauto. apply Subq_or_mono; auto.
  - eapply t_withr; eauto. eapply Subq_trans; eauto.
  - eapply t_withc; eauto.
Qed.

(* ---------- retyping values under a different φ ---------- *)

Lemma nofresh_sub : forall (d φ : qual), d ⊑↑ (φ ⊔ {♦}) -> ♦∉ d -> d ⊑↑ φ.
Proof. intros. qcrush. Qed.

Lemma value_retype : forall Γ φ Σ v T d, has_type Γ φ Σ v T d -> Γ = [] -> value v -> forall φ', closed_Qual 0 0 (length Σ) φ'↑ -> d ⊑↑ (φ' ⊔ {♦}) -> has_type [] φ' Σ v T d.
Proof.
  induction 1; intros HG Hv φ' Hcl Hsub; subst.
  all: try (inversion Hv; fail).
  - eapply t_tabs; eauto. eapply nofresh_sub; eauto.
  - constructor; auto.
  - eapply t_abs; eauto. eapply nofresh_sub; eauto.
  - eapply t_loc; eauto. eapply nofresh_sub; eauto; try qcrush.
  - assert (d1 ⊑↑ d2) by (apply stp_qstp in H0; apply qstp_empty in H0; auto).
    eapply t_sub. apply IHhas_type; auto. eapply Subq_trans; eauto. eauto. auto. auto.
Qed.

(* ---------- narrowing ---------- *)

Definition narrow_entry (Σ : senv) (a' a : binding * bool * ty * qual) : Prop :=
  a' = a \/
  (exists b T T' d d', a = (bind_tm, b, T, d) /\ a' = (bind_tm, b, T', d') /\ (♦∈ d) /\ (♦∈ d')) \/
  (exists bk T T' d d', a = (bk, false, T, d) /\ a' = (bk, false, T', d') /\ closed_ty 0 0 (length Σ) T' /\ closed_ty 0 0 (length Σ) T /\
     stp [] Σ T' ∅ T ∅ /\ d' ⊑↑ d /\ closed_Qual 0 0 (length Σ) d'↑ /\ closed_Qual 0 0 (length Σ) d↑).

Definition ctx_narrow (Σ : senv) (G' G : tenv) : Prop :=
  length G' = length G /\ forall i a, indexr i G = Some a -> exists a', indexr i G' = Some a' /\ narrow_entry Σ a' a.

Lemma ctx_narrow_cons : forall Σ G' G a, ctx_narrow Σ G' G -> ctx_narrow Σ (a :: G') (a :: G).
Proof.
  intros. destruct H as [Hl H]. split. simpl. auto.
  intros. simpl in *. rewrite Hl. destruct (i =? length G). inversion H0; subst. exists a0. split; auto. left; auto.
  auto.
Qed.

Lemma open_ty'_len : forall {A B} (G : list A) (G' : list B) T, length G = length G' -> open_ty' G T = open_ty' G' T.
Proof. intros. unfold open_ty'. rewrite H. auto. Qed.
Lemma openq'_len : forall {A B} (G : list A) (G' : list B) q, length G = length G' -> openq' G q = openq' G' q.
Proof. intros. unfold openq'. rewrite H. auto. Qed.

Lemma fresh_sub_nofresh : forall (d' d : qual), d' ⊑↑ d -> ♦∉ d -> ♦∉ d'.
Proof. intros. qcrush. Qed.

Lemma qstp_narrow : forall G Σ d1 d2, qstp G Σ d1 d2 -> forall G', ctx_narrow Σ G' G -> qstp G' Σ d1 d2.
Proof.
  induction 1; intros G' [Hlen Hn].
  - apply qs_sq; auto. rewrite Hlen. auto.
  - apply Hn in H as [a' [Ha' Hna]]. destruct Hna as [ | [ | ]].
    + subst. eapply qs_self; eauto.
    + destruct H as (? & ? & ? & ? & ? & HH & ? & ? & ?). inversion HH; subst. contradiction.
    + destruct H as (? & ? & ? & ? & ? & HH & ?). inversion HH.
  - apply Hn in H as [a' [Ha' Hna]]. destruct Hna as [ | [ | ]].
    + subst. eapply qs_self_all; eauto.
    + destruct H as (? & ? & ? & ? & ? & HH & ? & ? & ?). inversion HH; subst. contradiction.
    + destruct H as (? & ? & ? & ? & ? & HH & ?). inversion HH.
  - pose proof (indexr_some_lt _ _ _ H) as Hlt. apply Hn in H as [a' [Ha' Hna]]. destruct Hna as [ | [ | ]].
    + subst. eapply qs_qvar; eauto.
    + destruct H as (? & ? & ? & ? & ? & HH & ? & ? & ?). inversion HH; subst. contradiction.
    + destruct H as (? & ? & ? & ? & ? & HH & HH' & Hc1 & Hc2 & Hs & Hsub & Hd1 & Hd2). inversion HH; subst.
      eapply qs_trans. eapply qs_qvar; eauto; try clmono. eapply fresh_sub_nofresh; eauto.
      apply qs_sq; auto. rewrite Hlen. clmono.
  - pose proof (indexr_some_lt _ _ _ H) as Hlt. apply Hn in H as [a' [Ha' Hna]]. destruct Hna as [ | [ | ]].
    + subst. eapply qs_qvar_ty; eauto.
    + destruct H as (? & ? & ? & ? & ? & HH & ? & ? & ?). inversion HH.
    + destruct H as (? & ? & ? & ? & ? & HH & HH' & Hc1 & Hc2 & Hs & Hsub & Hd1 & Hd2). inversion HH; subst.
      eapply qs_trans. eapply qs_qvar_ty; eauto; try clmono. eapply fresh_sub_nofresh; eauto.
      apply qs_sq; auto. rewrite Hlen. clmono.
  - apply qs_cong; auto. apply IHqstp. split; auto. rewrite Hlen. auto.
  - eapply qs_trans. apply IHqstp1. split; auto. apply IHqstp2. split; auto.
Qed.

Lemma stp_narrow : forall G Σ T1 d1 T2 d2, stp G Σ T1 d1 T2 d2 -> forall G', ctx_narrow Σ G' G -> stp G' Σ T1 d1 T2 d2.
Proof.
  induction 1; intros G' Hcn; pose proof Hcn as [Hlen Hn].
  - constructor. rewrite Hlen. auto. eapply qstp_narrow; eauto.
  - apply Hn in H as [a' [Ha' _]]. eapply s_tvar_refl; eauto. eapply qstp_narrow; eauto.
  - specialize (IHstp G' Hcn). apply Hn in H as [a' [Ha' Hna]]. destruct Hna as [ | [ | ]].
    + subst. eapply s_tvar_trans; eauto.
    + destruct H as (? & ? & ? & ? & ? & HH & ? & ? & ?). inversion HH.
    + destruct H as (? & ? & ? & ? & ? & HH & HH' & Hc1 & Hc2 & Hs & Hsub & Hd1 & Hd2). inversion HH; subst.
      eapply s_tvar_trans; eauto. eapply s_trans; [ | apply IHstp].
      eapply stp_qual_irrel. apply stp_weaken_nil. eauto. apply qstp_refl.
      apply stp_qstp in IHstp. apply qstp_closed in IHstp. intuition.
  - eapply s_all; try rewrite Hlen; eauto. eapply qstp_narrow; eauto.
    erewrite !(open_ty'_len G' Γ), !(openq'_len G' Γ); auto. apply IHstp2. apply ctx_narrow_cons. apply ctx_narrow_cons. auto.
  - constructor. eapply qstp_narrow; eauto.
  - constructor; eauto; eapply qstp_narrow; eauto.
  - eapply s_fun; try rewrite Hlen; eauto. eapply qstp_narrow; eauto.
    erewrite !(open_ty'_len G' Γ), !(openq'_len G' Γ); auto. apply IHstp2. apply ctx_narrow_cons. apply ctx_narrow_cons. auto.
  - eapply s_trans; eauto.
Qed.

(* ===== D9 ===== *)

Lemma value_ll : forall v, value v -> wf_step v -> local_locs v = ∅.
Proof. intros. inversion H; subst; simpl in *; auto. Qed.

Lemma vtp_kill : forall Σ ϰ φ v T d, vtp Σ ϰ φ v T d -> kill_sep ϰ d.
Proof. induction 1; auto. Qed.

Lemma vtp_closed : forall Σ ϰ φ v T d, vtp Σ ϰ φ v T d -> closed_Qual 0 0 (length Σ) d↑ /\ closed_ty 0 0 (length Σ) T.
Proof.
  induction 1.
  - split; auto. match goal with H : qstp [] _ df1 df2 |- _ => apply qstp_closed in H; simpl in H; intuition end.
  - split; auto.
  - split; auto. constructor; auto. match goal with H : stp [] _ T _ U _ |- _ => apply stp_closed in H; simpl in H; intuition end.
  - split; auto.
  - destruct IHvtp. split; auto.
Qed.

Lemma qstp_nil_trans_sub : forall Σ (a b c : qual), qstp [] Σ a b -> b ⊑↑ c -> closed_Qual 0 0 (length Σ) c↑ -> qstp [] Σ a c.
Proof. intros. eapply qs_trans; eauto. apply qs_sq; auto. Qed.

Lemma vtp_qual_weaken : forall Σ ϰ φ v T d, vtp Σ ϰ φ v T d -> forall d', d ⊑↑ d' -> closed_Qual 0 0 (length Σ) d'↑ -> kill_sep ϰ d' -> local_locs v = ∅ ->
  vtp Σ ϰ φ v T d'.
Proof.
  induction 1; intros d' Hsub Hcl Hk Hll; simpl in Hll.
  - eapply vtp_tabs; eauto. eapply qstp_nil_trans_sub; eauto. rewrite Hll. auto.
  - eapply vtp_base; eauto.
  - eapply vtp_loc with (T := T) (q1 := q1); eauto. eapply qstp_nil_trans_sub; eauto.
  - eapply vtp_abs; eauto. eapply qstp_nil_trans_sub; eauto. rewrite Hll. auto.
  - eapply vtp_top; eauto.
Qed.

Lemma narrow_bind_ty : forall Σ T3 d3 T1 d1 s, stp [] Σ T3 d3 T1 d1 -> closed_ty 0 0 (length Σ) T3 -> closed_ty 0 0 (length Σ) T1 ->
  closed_Qual 0 0 (length Σ) d3↑ -> closed_Qual 0 0 (length Σ) d1↑ -> forall bk,
  ctx_narrow Σ [(bk, false, T3, d3); s] [(bk, false, T1, d1); s].
Proof.
  intros. split; auto. intros. simpl in H4. destruct i as [ | [ | ]]; simpl in H4; try discriminate.
  - inversion H4; subst. eexists. split; [reflexivity | left; reflexivity].
  - inversion H4; subst. eexists. split. reflexivity. right. right.
    exists bk, T1, T3, d1, d3.
    refine (conj eq_refl (conj eq_refl (conj H0 (conj H1 (conj _ (conj _ (conj H2 H3))))))).
    + eapply stp_qual_irrel; eauto. apply qstp_refl. auto.
    + apply stp_qstp in H. apply qstp_empty in H. auto.
Qed.

Lemma narrow_self : forall Σ a T T' b, ctx_narrow Σ [a; (bind_tm, b, T', {♦})] [a; (bind_tm, b, T, {♦})].
Proof.
  intros. split; auto. intros. simpl in H. destruct i as [ | [ | ]]; simpl in H; try discriminate.
  - inversion H; subst. eexists. split. reflexivity. right. left.
    do 5 eexists. split; [reflexivity|]. split; [reflexivity|]. simpl; split; exact I.
  - inversion H; subst. eexists. split; [reflexivity | left; reflexivity].
Qed.

Lemma vtp_sub : forall G Σ T1 d1 T2 d2, stp G Σ T1 d1 T2 d2 -> G = [] -> forall ϰ φ v d d', vtp Σ ϰ φ v T1 d -> d ⊑↑ d' ->
  closed_Qual 0 0 (length Σ) d'↑ -> kill_sep ϰ d' -> local_locs v = ∅ -> vtp Σ ϰ φ v T2 d'.
Proof.
  induction 1; intros HG ϰ φ w d d' Hv Hsub Hcl Hk Hll; subst; simpl in *.
  - eapply vtp_top. eapply vtp_qual_weaken; eauto.
  - discriminate.
  - discriminate.
  - inversion Hv; subst. simpl in Hll.
    inversion H; subst. inversion H0; subst.
    eapply vtp_tabs; eauto.
    + eapply s_trans; eauto.
    + eapply qstp_nil_trans_sub; eauto.
    + eapply s_trans.
      * eapply stp_narrow; eauto. apply narrow_bind_ty; auto.
      * eapply stp_narrow; eauto. apply narrow_self.
    + rewrite Hll. auto.
  - inversion Hv; subst. eapply vtp_base; eauto.
  - inversion Hv; subst. pose proof (qstp_closed _ _ _ _ H2) as [? ?].
    eapply vtp_loc with (U := T2) (T := T) (q1 := q0); eauto.
    + eapply s_trans; eauto.
    + eapply s_trans; eauto.
    + eapply qstp_nil_trans_sub; eauto.
    + eapply qs_trans; eauto.
    + eapply qs_trans; eauto.
  - inversion Hv; subst. simpl in Hll.
    inversion H; subst. inversion H0; subst.
    eapply vtp_abs; eauto.
    + eapply s_trans; eauto.
    + eapply qstp_nil_trans_sub; eauto.
    + eapply s_trans.
      * eapply stp_narrow; eauto. apply narrow_bind_ty; auto.
      * eapply stp_narrow; eauto. apply narrow_self.
    + rewrite Hll. auto.
  - pose proof (vtp_closed _ _ _ _ _ _ Hv) as [Hc1 Hc2].
    eapply IHstp2; eauto. all: try (eapply IHstp1; eauto; eapply vtp_kill; eauto).
Qed.

Lemma has_type_vtp : forall Γ φ Σ v T d, has_type Γ φ Σ v T d -> Γ = [] -> value v -> local_locs v = ∅ -> forall ϰ, kill_sep ϰ d ->
  vtp Σ ϰ φ v T d.
Proof.
  induction 1; intros HG Hv Hll ϰ Hk; subst; simpl in *.
  all: try (inversion Hv; fail).
  - inversion H0; subst. eapply vtp_tabs; eauto.
    + apply stp_refl; auto. apply qstp_refl; auto.
    + apply qstp_refl. eapply closed_Qual_sub; eauto.
    + apply stp_refl. simpl. apply closed_ty_open'; auto. apply qstp_refl. simpl. apply closed_qual_open'; auto.
  - eapply vtp_base; eauto.
  - inversion H0; subst. eapply vtp_abs; eauto.
    + eapply closed_Qual_sub; eauto.
    + apply stp_refl; auto. apply qstp_refl; auto.
    + apply qstp_refl. eapply closed_Qual_sub; eauto.
    + apply stp_refl. simpl. apply closed_ty_open'; auto. apply qstp_refl. simpl. apply closed_qual_open'; auto.
  - pose proof (sindexr_lt _ _ _ _ H0). eapply vtp_loc with (T := T) (q1 := q) (q2 := q) (U := T); eauto.
    all: try (apply closed_Qual_loc; auto; fail).
    all: try (apply stp_refl; auto; apply qstp_refl; auto; fail).
    all: try (apply qstp_refl; auto; apply closed_Qual_loc; auto; fail).
    all: try (apply qstp_refl; auto; fail).
    all: apply (Subq_locs _ _ l H3); simpl; unfold n_one; apply Nat.eqb_refl.
  - pose proof (stp_qstp _ _ _ _ _ _ H0) as Hq. pose proof (qstp_closed _ _ _ _ Hq) as [_ Hc]. apply qstp_empty in Hq.
    eapply vtp_sub; eauto. apply IHhas_type; auto. eapply kill_sep_sub; eauto.
Qed.

Lemma vtp_has_type : forall Σ ϰ φ v T d, vtp Σ ϰ φ v T d -> d ⊑↑ (φ ⊔ {♦}) -> closed_Qual 0 0 (length Σ) φ↑ -> has_type [] φ Σ v T d.
Proof.
  induction 1; intros Hsub Hcl.
  - match goal with Hq0 : qstp [] _ df1 df2 |- _ => pose proof (qstp_empty _ _ _ Hq0) as Hq end.
    eapply t_sub. eapply t_tabs; eauto.
    + eapply nofresh_sub; eauto. eapply Subq_trans; eauto.
    + eapply kill_sep_sub; eauto.
    + eapply s_all; eauto.
    + auto.
    + simpl. auto.
  - eapply t_sub. apply t_base; auto. apply s_base. apply qstp_sub; auto. apply Subq_intro; simpl; intros; discriminate.
    auto. simpl. auto.
  - match goal with Hq0 : qstp [] _ (&!l) d |- _ => pose proof (qstp_empty _ _ _ Hq0) as Hq end.
    eapply t_sub. eapply t_loc; eauto. qcrush.
    eapply s_ref; eauto. auto. simpl. auto.
  - match goal with Hq0 : qstp [] _ df1 df2 |- _ => pose proof (qstp_empty _ _ _ Hq0) as Hq end.
    eapply t_sub. eapply t_abs; eauto.
    + eapply nofresh_sub; eauto. eapply Subq_trans; eauto.
    + eapply kill_sep_sub; eauto.
    + eapply s_fun; eauto.
    + auto.
    + simpl. auto.
  - pose proof (IHvtp Hsub Hcl) as Ht. pose proof (has_type_closed _ _ _ _ _ _ Ht) as Hc. dest5 Hc.
    eapply t_sub; eauto. apply s_top; auto. apply qstp_refl; auto.
    apply has_type_kill_sep in Ht. auto.
Qed.

Lemma vtp_mono : forall Σ ϰ φ v T d, vtp Σ ϰ φ v T d -> forall Σ' ϰ' φ', Σ' ⊇₂ Σ ->
  (forall l, qlocs d l = true -> qlocs φ' l = true) -> kill_sep ϰ' d -> vtp Σ' ϰ' φ' v T d.
Proof.
  induction 1; intros Σ' ϰ' φ' Hext Hl Hk; pose proof (extends_2D_length _ _ Hext) as Hlen.
  - eapply vtp_tabs; eauto; try clmono.
    eapply has_type_store; eauto. eapply stp_store; eauto. eapply qstp_store; eauto. eapply stp_store; eauto.
  - eapply vtp_base; eauto. clmono.
  - eapply vtp_loc with (T := T) (q1 := q1); eauto; try clmono.
    all: try (eapply extends_2D_sindexr; eauto; fail).
    all: try (eapply stp_store; eauto; fail).
    all: try (eapply qstp_store; eauto; fail).
    apply Hl. match goal with Hq0 : qstp [] _ (&!l) d |- _ => apply qstp_empty in Hq0; apply (Subq_locs _ _ l Hq0) end. simpl. unfold n_one. apply Nat.eqb_refl.
  - eapply vtp_abs; eauto; try clmono.
    eapply has_type_store; eauto. eapply stp_store; eauto. eapply qstp_store; eauto. eapply stp_store; eauto.
  - eapply vtp_top; eauto.
Qed.

(* ===== D10 ===== *)

(* ---------- list / store operation lemmas ---------- *)

Lemma update_length : forall {A} (σ : list A) l v, length (update σ l v) = length σ.
Proof. induction σ; simpl; intros; auto. destruct (l =? length σ); simpl; auto. Qed.

Lemma indexr_update_eq : forall {A} (σ : list A) l v, l < length σ -> indexr l (update σ l v) = Some v.
Proof.
  induction σ; simpl; intros. lia.
  destruct (Nat.eqb_spec l (length σ)); simpl.
  - subst. rewrite Nat.eqb_refl. auto.
  - rewrite update_length. destruct (Nat.eqb_spec l (length σ)); try lia. apply IHσ. lia.
Qed.

Lemma indexr_update_neq : forall {A} (σ : list A) l l' v, l' <> l -> indexr l' (update σ l v) = indexr l' σ.
Proof.
  induction σ; simpl; intros; auto.
  destruct (Nat.eqb_spec l (length σ)); simpl.
  - destruct (Nat.eqb_spec l' (length σ)); auto. lia.
  - rewrite update_length. destruct (l' =? length σ); auto.
Qed.

Lemma cinsert_length : forall {A} (σ : list (option (list A))) l v, length (cinsert σ l v) = length σ.
Proof. induction σ; simpl; intros; auto. destruct (l =? length σ); simpl; auto. Qed.

Lemma indexr_cinsert_eq : forall {A} (σ : list (option (list A))) l v c, indexr l σ = Some c -> indexr l (cinsert σ l v) = Some (insert' c v).
Proof.
  induction σ; simpl; intros. discriminate.
  destruct (Nat.eqb_spec l (length σ)); simpl.
  - inversion H; subst. rewrite Nat.eqb_refl. auto.
  - rewrite cinsert_length. destruct (Nat.eqb_spec l (length σ)); try lia. apply IHσ. auto.
Qed.

Lemma indexr_cinsert_neq : forall {A} (σ : list (option (list A))) l l' v, l' <> l -> indexr l' (cinsert σ l v) = indexr l' σ.
Proof.
  induction σ; simpl; intros; auto.
  destruct (Nat.eqb_spec l (length σ)); simpl.
  - destruct (Nat.eqb_spec l' (length σ)); auto. lia.
  - rewrite cinsert_length. destruct (l' =? length σ); auto.
Qed.

Lemma supdate_length : forall {A} (σ : list (option (list A))) l o v, length (supdate σ l o v) = length σ.
Proof. induction σ; simpl; intros; auto. destruct (l =? length σ); simpl; auto. Qed.

Lemma indexr_supdate_eq : forall {A} (σ : list (option (list A))) l o v c, indexr l σ = Some c -> indexr l (supdate σ l o v) = Some (update' c o v).
Proof.
  induction σ; simpl; intros. discriminate.
  destruct (Nat.eqb_spec l (length σ)); simpl.
  - inversion H; subst. rewrite Nat.eqb_refl. auto.
  - rewrite supdate_length. destruct (Nat.eqb_spec l (length σ)); try lia. apply IHσ. auto.
Qed.

Lemma indexr_supdate_neq : forall {A} (σ : list (option (list A))) l l' o v, l' <> l -> indexr l' (supdate σ l o v) = indexr l' σ.
Proof.
  induction σ; simpl; intros; auto.
  destruct (Nat.eqb_spec l (length σ)); simpl.
  - destruct (Nat.eqb_spec l' (length σ)); auto. lia.
  - rewrite supdate_length. destruct (l' =? length σ); auto.
Qed.

Lemma sindexr'_indexr : forall {X} (σ : list (option (list X))) l o, sindexr' l o σ = match indexr l σ with Some c => indexr' o c | None => None end.
Proof. induction σ; simpl; intros; auto. destruct (l =? length σ); auto. Qed.

Lemma indexr_cons_last : forall {A} (x : A) l, indexr 0 (l ++ [x]) = Some x.
Proof. intros. apply indexr_snoc_0. Qed.

Lemma indexr_extends_cons : forall {A} (c : list A) x o v, indexr o c = Some v -> indexr o (x :: c) = Some v.
Proof. intros. apply (indexr_extend [x]). auto. Qed.

(* ---------- misc ---------- *)

Lemma value_no_step : forall t σ t' σ', value t -> step t σ t' σ' -> False.
Proof. intros. inversion H; subst; inversion H0. Qed.

Lemma ll_empty_wf_step : forall t, local_locs t = ∅ -> wf_step t.
Proof.
  induction t; intros; simpl in *; auto; try (apply ll_or_empty in H as [? ?]; repeat split; auto).
Qed.

Lemma qqplus_empty : forall (d : qual), (d ⋓ ∅) = d.
Proof. intros. qeq. Qed.

Lemma qqplus_nofresh : forall (d d' : qual), ♦∉ d -> (d ⋓ d') = d.
Proof. intros. qeq. Qed.

Lemma qqplus_sub : forall (d1 d2 d' : qual), d1 ⊑↑ d2 -> (d1 ⋓ d') ⊑↑ (d2 ⋓ d').
Proof. intros. qcrush. Qed.

Lemma qqplus_sub_l : forall (d d' : qual), d ⊑↑ (d ⋓ d').
Proof. intros. qcrush. Qed.

Lemma qqplus_sub_or : forall (d d' : qual), (d ⋓ d') ⊑↑ (d ⊔ d').
Proof. intros. qcrush. Qed.

Lemma qqplus_fresh_iff : forall (d d' : qual), (♦∈ (d ⋓ d')) <-> (♦∈ d).
Proof. intros. split; intros; qcrush. Qed.

Lemma closed_qqplus : forall b f l (d d' : qual), closed_Qual b f l d↑ -> closed_Qual b f l d'↑ -> closed_Qual b f l (d ⋓ d')↑.
Proof. intros. qcrush. Qed.

Lemma open_qual_mono : forall k (d d' q q' : qual), d ⊑↑ d' -> q ⊑↑ q' -> open_qual k d q ⊑↑ open_qual k d' q'.
Proof. intros. qcrush. Qed.

Lemma open_qual_qqplus_d : forall k (d d' q : qual), open_qual k (d ⋓ d') q ⊑↑ ((open_qual k d q) ⋓ d').
Proof. intros. qcrush. Qed.

Lemma open_qual_qqplus_q : forall k (d q d' : qual), (forall x, qbvs d' x = false) -> open_qual k d (q ⋓ d') ⊑↑ ((open_qual k d q) ⋓ d').
Proof. intros. qcrush. Qed.

Lemma openq_qqplus_df : forall (d2 df d1 d' : qual), (forall x, qbvs d' x = false) -> (d2 <~ᵈ (df ⋓ d') ; d1) ⊑↑ ((d2 <~ᵈ df ; d1) ⋓ d').
Proof.
  intros. unfold openq. eapply Subq_trans. apply open_qual_mono. apply Subq_refl. apply open_qual_qqplus_d.
  apply open_qual_qqplus_q; auto.
Qed.

Lemma openq_qqplus_d1 : forall (d2 df d1 d' : qual), (d2 <~ᵈ df ; (d1 ⋓ d')) ⊑↑ ((d2 <~ᵈ df ; d1) ⋓ d').
Proof. intros. unfold openq. apply open_qual_qqplus_d. Qed.

Lemma openq_mono : forall (d2 d2' df df' d1 d1' : qual), d2 ⊑↑ d2' -> df ⊑↑ df' -> d1 ⊑↑ d1' -> (d2 <~ᵈ df ; d1) ⊑↑ (d2' <~ᵈ df' ; d1').
Proof. intros. unfold openq. apply open_qual_mono; auto. apply open_qual_mono; auto. Qed.

Definition qnofresh (d : qual) : qual := (false, qfvs d, qbvs d, qlocs d).

Lemma qnofresh_sub : forall d, qnofresh d ⊑↑ d.
Proof. intros. unfold qnofresh. qcrush. Qed.

Lemma qnofresh_nofresh : forall d, ♦∉ qnofresh d.
Proof. intros. unfold qnofresh. simpl. auto. Qed.

Lemma qnofresh_id : forall d, ♦∉ d -> qnofresh d = d.
Proof. intros. unfold qnofresh. qeq. Qed.

Lemma closed_qnofresh : forall b f l d, closed_Qual b f l d↑ -> closed_Qual b f l (qnofresh d)↑.
Proof. intros. unfold qnofresh. qcrush. Qed.

(* ---------- q_remove ---------- *)

Lemma q_remove'_shape : forall Σ k (q : qual) n, q_remove' Σ k q n = (false, n_empty, n_empty, fun x => (x <? n) && qlocs q x && negb (x =? k)).
Proof.
  induction n; simpl.
  - apply qual_eq; simpl; auto.
  - rewrite IHn. remember (qlocs q) as f. clear Heqf. qeq.
Qed.

Lemma q_remove_shape : forall Σ k (q : qual), q_remove Σ k q = (qfresh q, qfvs q, qbvs q, fun x => (x <? length Σ) && qlocs q x && negb (x =? k)).
Proof. intros. unfold q_remove. rewrite q_remove'_shape. remember (length Σ) as n. clear Heqn. qeq. Qed.

(* ---------- envUpdate ---------- *)

Lemma extends_2D_refl : forall Σ, Σ ⊇₂ Σ.
Proof. unfold extends_2D. intros. exists c. split; auto. exists []. auto. Qed.

Lemma extends_2D_cons : forall Σ x, (x :: Σ) ⊇₂ Σ.
Proof. unfold extends_2D. intros. exists c. split. rewrite indexr_skip; auto. apply indexr_some_lt in H. lia. exists []. auto. Qed.

Lemma extends_2D_trans : forall Σ1 Σ2 Σ3, Σ3 ⊇₂ Σ2 -> Σ2 ⊇₂ Σ1 -> Σ3 ⊇₂ Σ1.
Proof.
  unfold extends_2D. intros. apply H0 in H1 as [c2 [H1 [l1 E1]]]. apply H in H1 as [c3 [H3 [l3 E3]]].
  exists c3. split; auto. exists (l3 ++ l1). subst. rewrite app_assoc. auto.
Qed.

Lemma envUpdate_ext : forall Σ φ ϰ L Σ' φ' ϰ', envUpdate Σ φ ϰ L Σ' φ' ϰ' -> Σ' ⊇₂ Σ.
Proof. intros. inversion H; subst; auto using extends_2D_refl, extends_2D_cons. Qed.

Lemma envUpdate_len : forall Σ φ ϰ L Σ' φ' ϰ', envUpdate Σ φ ϰ L Σ' φ' ϰ' -> length Σ <= length Σ'.
Proof. intros. apply extends_2D_length. eapply envUpdate_ext; eauto. Qed.

Lemma envUpdate_LC : forall Σ φ ϰ L Σ' φ' ϰ' L', envUpdate Σ φ ϰ L Σ' φ' ϰ' -> L ⊑↑ L' -> envUpdate Σ φ ϰ L' Σ' φ' ϰ'.
Proof.
  intros. inversion H; subst.
  - constructor; auto.
  - constructor; auto.
  - apply env_kill; auto. match goal with Hs : L ⊑↑ L' |- _ => destruct Hs as [_ [_ [_ Hs]]]; apply Hs; auto end.
Qed.

Definition qrem (n l : nat) (φ : qual) : qual := (qfresh φ, qfvs φ, qbvs φ, fun x => (x <? n) && qlocs φ x && negb (x =? l)).

Lemma kill_closed_helper : forall (φ : qual) n l, closed_Qual 0 0 n φ↑ -> closed_Qual 0 0 n (qrem n l φ)↑.
Proof. intros. unfold qrem. qcrush. Qed.

Lemma kill_sub_helper : forall (φ q L : qual) n l, closed_Qual 0 0 n φ↑ -> q ⊑↑ (φ ⊔ {♦}) -> kill_sep L q -> qlocs L l = true -> q ⊑↑ (qrem n l φ ⊔ {♦}).
Proof. intros. unfold qrem. qcrush. Qed.

Lemma kill_sub_helper' : forall (φ q L : qual) n l, closed_Qual 0 0 n φ↑ -> q ⊑↑ φ -> kill_sep L q -> qlocs L l = true -> q ⊑↑ qrem n l φ.
Proof. intros. unfold qrem. qcrush. Qed.

Lemma kill_qdiff_helper : forall (φ L L' : qual) n l, closed_Qual 0 0 n φ↑ -> llshape L' -> L' ⊑↑ (L ⊔ &!n) -> qlocs L l = true -> qdiff φ L ⊑↑ qdiff (qrem n l φ) L'.
Proof.
  intros. destruct H0 as [Hf [Hv Hb]]. unfold qrem. apply Subq_intro; intros; simpl in *.
  - clear - Hf H0. qcrush.
  - clear - Hv H0. qcrush.
  - clear - Hb H0. qcrush.
  - unfold n_diff in *. apply andb_true_iff in H0 as [A B]. apply negb_true_iff in B.
    assert (x < n) by (destruct H as [_ [_ H]]; apply H; auto).
    assert (x <> l) by (intro; subst; congruence).
    destruct (qlocs L' x) eqn:E.
    + exfalso. apply (Subq_locs _ _ x H1) in E. simpl in E. unfold n_or, n_one in E. rewrite B in E. simpl in E.
      apply Nat.eqb_eq in E. lia.
    + rewrite A. destruct (Nat.ltb_spec x n); try lia. destruct (Nat.eqb_spec x l); try lia; auto.
Qed.

Lemma q_remove_qrem : forall Σ l φ, q_remove Σ l φ = qrem (length Σ) l φ.
Proof. intros. rewrite q_remove_shape. auto. Qed.

Lemma envUpdate_closed : forall Σ φ ϰ L Σ' φ' ϰ', envUpdate Σ φ ϰ L Σ' φ' ϰ' -> closed_Qual 0 0 (length Σ) φ↑ -> closed_Qual 0 0 (length Σ') φ'↑.
Proof.
  intros. inversion H; subst.
  - rewrite H2. auto.
  - simpl. apply closed_Qual_or. eapply closed_Qual_mono; eauto. apply closed_Qual_loc. lia.
  - rewrite q_remove_qrem. apply kill_closed_helper; auto.
Qed.

Lemma envUpdate_sub : forall Σ φ ϰ L Σ' φ' ϰ' (q : qual), envUpdate Σ φ ϰ L Σ' φ' ϰ' -> closed_Qual 0 0 (length Σ) φ↑ ->
  q ⊑↑ (φ ⊔ {♦}) -> kill_sep L q -> q ⊑↑ (φ' ⊔ {♦}).
Proof.
  intros. inversion H; subst.
  - auto.
  - eapply Subq_trans; eauto. apply Subq_or_mono; auto.
  - rewrite q_remove_qrem. eapply kill_sub_helper; eauto.
Qed.

Lemma envUpdate_sub' : forall Σ φ ϰ L Σ' φ' ϰ' (q : qual), envUpdate Σ φ ϰ L Σ' φ' ϰ' -> closed_Qual 0 0 (length Σ) φ↑ ->
  q ⊑↑ φ -> kill_sep L q -> q ⊑↑ φ'.
Proof.
  intros. inversion H; subst.
  - auto.
  - eapply Subq_trans; eauto.
  - rewrite q_remove_qrem. eapply kill_sub_helper'; eauto.
Qed.

Lemma qdiff_step_gen : forall (φ φ' L L' : qual) n, closed_Qual 0 0 n φ↑ -> llshape L' -> L' ⊑↑ (L ⊔ &!n) ->
  (qfresh φ = true -> qfresh φ' = true) -> (forall x, qfvs φ x = true -> qfvs φ' x = true) ->
  (forall x, qbvs φ x = true -> qbvs φ' x = true) -> (forall x, qlocs φ x = true -> qlocs L x = false -> qlocs φ' x = true) ->
  qdiff φ L ⊑↑ qdiff φ' L'.
Proof.
  intros φ φ' L L' n Hc [Hf [Hv Hb]] HL Hfr Hfv Hbv Hlc. apply Subq_intro; intros.
  - clear - H Hf Hfr. qcrush.
  - specialize (Hv x). specialize (Hfv x). clear - H Hv Hfv. qcrush.
  - specialize (Hb x). specialize (Hbv x). clear - H Hb Hbv. qcrush.
  - assert (A : qlocs φ x = true /\ qlocs L x = false) by (clear - H; qcrush). destruct A as [A1 A2].
    assert (x < n) by (destruct Hc as [_ [_ Hc]]; apply Hc; auto).
    assert (A3 : qlocs L' x = false). {
      destruct (qlocs L' x) eqn:E; auto. apply (Subq_locs _ _ x HL) in E. simpl in E. unfold n_or, n_one in E. rewrite A2 in E. simpl in E.
      apply Nat.eqb_eq in E. lia. }
    specialize (Hlc x A1 A2). clear - Hlc A3. qcrush.
Qed.

Lemma qdiff_step_helper : forall (φ L L' : qual) n, closed_Qual 0 0 n φ↑ -> llshape L' -> L' ⊑↑ (L ⊔ &!n) -> qdiff φ L ⊑↑ qdiff φ L'.
Proof. intros. eapply qdiff_step_gen; eauto. Qed.

Lemma qdiff_step_helper2 : forall (φ L L' : qual) n, closed_Qual 0 0 n φ↑ -> llshape L' -> L' ⊑↑ (L ⊔ &!n) -> qdiff φ L ⊑↑ qdiff (φ ⊔ &!n) L'.
Proof.
  intros. eapply qdiff_step_gen; eauto; intros; clear - H2; qcrush.
Qed.

Lemma envUpdate_qdiff : forall Σ φ ϰ L Σ' φ' ϰ' (L' : qual), envUpdate Σ φ ϰ L Σ' φ' ϰ' -> closed_Qual 0 0 (length Σ) φ↑ ->
  llshape L' -> L' ⊑↑ (L ⊔ &!(length Σ)) -> qdiff φ L ⊑↑ qdiff φ' L'.
Proof.
  intros. inversion H; subst.
  - eapply qdiff_step_helper; eauto.
  - eapply qdiff_step_helper2; eauto.
  - rewrite q_remove_qrem. eapply kill_qdiff_helper; eauto.
Qed.

Lemma ks_step : forall (L L' q : qual) b f n, kill_sep L q -> closed_Qual b f n q↑ -> L' ⊑↑ (L ⊔ &!n) -> kill_sep L' q.
Proof.
  intros L L' q b f n Hk Hc Hs. unfold kill_sep in *. apply Subq_intro; intros.
  - simpl. auto.
  - exfalso. assert (A : qfvs q x = true /\ qfvs L' x = true) by (clear - H; qcrush). destruct A as [A1 A2].
    apply (Subq_fvs _ _ x Hs) in A2. assert (qfvs (q ⊓ L) x = true) by (clear - A1 A2; qcrush).
    apply (Subq_fvs _ _ x Hk) in H0. simpl in H0. discriminate.
  - exfalso. assert (A : qbvs q x = true /\ qbvs L' x = true) by (clear - H; qcrush). destruct A as [A1 A2].
    apply (Subq_bvs _ _ x Hs) in A2. assert (qbvs (q ⊓ L) x = true) by (clear - A1 A2; qcrush).
    apply (Subq_bvs _ _ x Hk) in H0. simpl in H0. discriminate.
  - exfalso. assert (A : qlocs q x = true /\ qlocs L' x = true) by (clear - H; qcrush). destruct A as [A1 A2].
    apply (Subq_locs _ _ x Hs) in A2. assert (x < n) by (destruct Hc as [_ [_ Hc]]; apply Hc; auto).
    assert (qlocs L x = true) by (clear - A2 H0; qcrush).
    assert (qlocs (q ⊓ L) x = true) by (clear - A1 H1; qcrush).
    apply (Subq_locs _ _ x Hk) in H2. simpl in H2. discriminate.
Qed.

(* ---------- disjointq ---------- *)

Lemma disj_cases : forall Σ Σ' q q', disjointq Σ Σ' q q' -> q' = ∅ \/ (q' = &!(length Σ) /\ exists T qq, Σ' = [(T, qq)] :: Σ).
Proof. intros. inversion H; subst; auto. right. split; eauto. Qed.

Lemma disj_any : forall Σ Σ' q q' q2, disjointq Σ Σ' q q' -> disjointq Σ Σ' q2 q'.
Proof. intros. inversion H; subst. constructor. eapply disj_loc; eauto. Qed.

Lemma disj_closed : forall Σ Σ' q q', disjointq Σ Σ' q q' -> length Σ <= length Σ' -> closed_Qual 0 0 (length Σ') q'↑.
Proof. intros. apply disj_cases in H as [ | [? [? [? ?]]]]; subst; auto. apply closed_Qual_loc. simpl. lia. Qed.

Lemma disj_nobv : forall Σ Σ' q q', disjointq Σ Σ' q q' -> forall x, qbvs q' x = false.
Proof. intros. apply disj_cases in H as [ | [? _]]; subst; auto. Qed.

Lemma ovl_qqplus_l : forall (df d1 d' : qual) b f n, (d' = ∅ \/ d' = &!n) -> closed_Qual b f n d1↑ -> ((df ⋓ d') ⋒ d1) = (df ⋒ d1).
Proof. intros. destruct H; subst; qeq. Qed.

Lemma ovl_qqplus_r : forall (df d1 d' : qual) b f n, (d' = ∅ \/ d' = &!n) -> closed_Qual b f n d1↑ -> (d1 ⋒ (df ⋓ d')) = (d1 ⋒ df).
Proof. intros. destruct H; subst; qeq. Qed.

Lemma kill_sep_dprime : forall (d' : qual) l n, (d' = ∅ \/ d' = &!n) -> l < n -> kill_sep (&!l) d'.
Proof. intros. destruct H; subst; qcrush. Qed.

Lemma closed_dprime_loc : forall (d' q : qual) b f n, (d' = ∅ \/ d' = &!n) -> closed_Qual b f n q↑ -> (q ⋓ d') ⊑↑ (q ⊔ d').
Proof. intros. apply qqplus_sub_or. Qed.

(* ===== D11 ===== *)

Lemma qdom'_sub : forall (σ : store) (Σ : senv), length σ = length Σ -> qdom' σ ⊑↑ qdom Σ.
Proof.
  intros. apply Subq_intro; intros; simpl in *; auto.
  unfold n_dom', n_dom in *. apply andb_true_iff in H0 as [H0 _]. rewrite <- H. auto.
Qed.

Lemma closed_qdom : forall (φ : qual) (Σ : senv), closed_Qual 0 0 (length Σ) φ↑ -> φ ⊑↑ qdom Σ.
Proof. intros. unfold qdom. remember (length Σ) as n. unfold n_dom. rewrite <- Heqn. clear Heqn. qcrush. Qed.

Lemma qdom_closed : forall (φ : qual) (Σ : senv), φ ⊑↑ qdom Σ -> closed_Qual 0 0 (length Σ) φ↑.
Proof. intros. unfold qdom in *. remember (length Σ) as n. unfold n_dom in *. rewrite <- Heqn in *. clear Heqn. qcrush. Qed.

Lemma ctxok_closed : forall Γ φ Σ ϰ σ, CtxOK Γ φ Σ ϰ σ -> closed_Qual 0 0 (length Σ) φ↑.
Proof. intros. destruct H as [_ [_ [H _]]]. apply qdom_closed. auto. Qed.

Lemma ctxok_len : forall Γ φ Σ ϰ σ, CtxOK Γ φ Σ ϰ σ -> length σ = length Σ.
Proof. intros. destruct H as [_ [H _]]. auto. Qed.

Lemma ctxok_ks : forall Γ φ Σ ϰ σ, CtxOK Γ φ Σ ϰ σ -> kill_sep ϰ φ.
Proof. intros. destruct H as [_ [_ [_ [_ [H _]]]]]. auto. Qed.

Lemma ks_notin : forall (ϰ φ : qual) l, kill_sep ϰ φ -> qlocs φ l = true -> ~ (l ∈ₗ ϰ).
Proof. intros. intro. unfold qmem, N_lift in H1. clear - H H0 H1. qcrush. Qed.

Lemma ctxok_cell : forall Γ φ Σ ϰ σ l cty, CtxOK Γ φ Σ ϰ σ -> qlocs φ l = true -> indexr l Σ = Some cty ->
  exists ctm, indexr l σ = Some (Some ctm) /\ length cty = length ctm /\
    (forall o T q, indexr o cty = Some (T, q) -> exists v, indexr o ctm = Some v /\ value v /\ (q ⊑↑ φ -> vtp Σ ϰ φ v T q)).
Proof.
  intros. pose proof (ctxok_ks _ _ _ _ _ H) as Hks. destruct H as (_ & _ & _ & _ & _ & Hall).
  assert (Hn : ~ (l ∈ₗ ϰ)) by (eapply ks_notin; eauto).
  destruct (Hall l 0 cty TTop ∅) as [_ H]. destruct (H Hn H0 H1) as [ctm [ [Hc Hlen] _]].
  exists ctm. split; auto. split; auto. intros.
  destruct (Hall l o cty T q) as [_ Hx2]. destruct (Hx2 Hn H0 H1) as [ctm' [ [Hc' _] Hv]].
  rewrite Hc in Hc'. inversion Hc'; subst. auto.
Qed.

Lemma indexr_cons_eq : forall {A} (x : A) c o, indexr o (x :: c) = if o =? length c then Some x else indexr o c.
Proof. intros. auto. Qed.

Lemma ctxok_fresh : forall φ Σ ϰ σ T q v,
  CtxOK [] φ Σ ϰ σ -> wf_senv Σ ->
  (q ⊑↑ (φ ⊔ &!(length Σ)) -> vtp ([(T,q)] :: Σ) ϰ (φ ⊔ &!(length Σ)) v T q) -> value v ->
  CtxOK [] (φ ⊔ &!(length Σ)) ([(T,q)] :: Σ) ϰ (Some [v] :: σ).
Proof.
  intros φ Σ ϰ σ T q v Hc Hwf Hvt Hv.
  pose proof (ctxok_closed _ _ _ _ _ Hc) as Hφc. pose proof (ctxok_len _ _ _ _ _ Hc) as Hlen. pose proof (ctxok_ks _ _ _ _ _ Hc) as Hks.
  destruct Hc as (_ & _ & _ & Hϰ & _ & Hall).
  split. apply qdom'_sub. simpl. auto.
  split. simpl. auto.
  split. apply closed_qdom. simpl. apply closed_Qual_or. eapply closed_Qual_mono; eauto. apply closed_Qual_loc. lia.
  split. simpl. eapply closed_Qual_mono; eauto.
  split. { remember (length Σ) as n. clear - Hϰ Hks. qcrush. }
  intros l o cty T' q'. split.
  - intros Hl. assert (l < length Σ) by (destruct Hϰ as [_ [_ Hϰ]]; apply Hϰ; auto).
    rewrite indexr_skip by lia. destruct (Hall l o cty T' q') as [Hx _]. auto.
  - intros Hn Hl Hcty. destruct (Nat.eqb_spec l (length Σ)).
    + subst. rewrite indexr_head in Hcty. inversion Hcty; subst. exists [v]. split.
      * rewrite <- Hlen. rewrite indexr_head. auto.
      * intros. simpl in H. destruct o; simpl in H; try discriminate. inversion H; subst. exists v. simpl. auto.
    + rewrite indexr_skip in Hcty by auto.
      assert (Hl' : qlocs φ l = true). { unfold qmem, N_lift in Hl. simpl in Hl. unfold n_or, n_one in Hl. destruct (Nat.eqb_spec l (length Σ)); try lia. rewrite orb_false_r in Hl. auto. }
      destruct (Hall l o cty T' q') as [_ Hx]. destruct (Hx Hn Hl' Hcty) as [ctm [ [Hσ Hlc] Hval]].
      exists ctm. split. split; auto. rewrite indexr_skip; auto. lia.
      intros. destruct (Hval H) as [v' [Ho [Hv' Hvtp]]]. exists v'. split; auto. split; auto. intros Hq.
      pose proof (Hwf _ _ Hcty) as [_ Hws]. destruct (Hws _ _ _ H) as [_ [_ Hqc]].
      assert (q' ⊑↑ φ) by (remember (length Σ) as nn; clear - Hq Hqc; qcrush).
      eapply vtp_mono; eauto. apply extends_2D_cons. intros. apply (Subq_locs _ _ l0 H0) in H1. simpl. unfold n_or. rewrite H1. auto.
      eapply vtp_kill; eauto.
Qed.

Lemma update_extends : forall (Σ : senv) l cty x, indexr l Σ = Some cty -> update Σ l (x :: cty) ⊇₂ Σ.
Proof.
  unfold extends_2D. intros. destruct (Nat.eqb_spec l0 l).
  - subst. rewrite H in H0. inversion H0; subst. exists (x :: c). split. apply indexr_update_eq. eapply indexr_some_lt; eauto.
    exists [x]. auto.
  - exists c. split. rewrite indexr_update_neq; auto. exists []. auto.
Qed.

Lemma ctxok_insert : forall φ Σ ϰ σ l cty ctm T q v,
  CtxOK [] φ Σ ϰ σ -> qlocs φ l = true -> indexr l Σ = Some cty -> indexr l σ = Some (Some ctm) -> length cty = length ctm ->
  (q ⊑↑ φ -> vtp (update Σ l ((T,q) :: cty)) ϰ φ v T q) -> value v ->
  CtxOK [] φ (update Σ l ((T,q) :: cty)) ϰ (cinsert σ l v).
Proof.
  intros φ Σ ϰ σ l cty ctm T q v Hc Hl Hcty Hσ Hlc Hvt Hv.
  pose proof (ctxok_closed _ _ _ _ _ Hc) as Hφc. pose proof (ctxok_len _ _ _ _ _ Hc) as Hlen. pose proof (ctxok_ks _ _ _ _ _ Hc) as Hks.
  pose proof (update_extends Σ l cty (T,q) Hcty) as Hext.
  assert (Hlt : l < length Σ) by (eapply indexr_some_lt; eauto).
  assert (Hn : ~ (l ∈ₗ ϰ)) by (eapply ks_notin; eauto).
  destruct Hc as (_ & _ & _ & Hϰ & _ & Hall).
  split. apply qdom'_sub. rewrite cinsert_length, update_length. auto.
  split. rewrite cinsert_length, update_length. auto.
  split. apply closed_qdom. rewrite update_length. auto.
  split. rewrite update_length. auto.
  split. auto.
  intros l' o cty' T' q'. split.
  - intros Hl'. assert (l' <> l) by (intro; subst; contradiction). rewrite indexr_cinsert_neq; auto.
    destruct (Hall l' o cty' T' q') as [Hx _]. auto.
  - intros Hn' Hl' Hcty'. destruct (Nat.eqb_spec l' l).
    + subst. rewrite indexr_update_eq in Hcty' by auto. inversion Hcty'; subst.
      exists (v :: ctm). split. split. erewrite indexr_cinsert_eq; eauto. simpl. auto. simpl. auto.
      intros Ho. rewrite indexr_cons_eq in Ho. destruct (Nat.eqb_spec o (length cty)).
      * inversion Ho; subst. exists v. rewrite indexr_cons_eq. rewrite Hlc, Nat.eqb_refl. auto.
      * destruct (Hall l o cty T' q') as [_ Hx]. destruct (Hx Hn Hl Hcty) as [ctm0 [ [Hσ0 _] Hval]].
        rewrite Hσ in Hσ0. inversion Hσ0; subst. destruct (Hval Ho) as [v0 [Ho0 [Hv0 Hvt0]]].
        exists v0. rewrite indexr_cons_eq. rewrite <- Hlc. destruct (Nat.eqb_spec o (length cty)); try lia.
        split; auto. split; auto. intros. eapply vtp_mono; eauto. intros. apply (Subq_locs _ _ l0 H) in H0. auto.
        eapply vtp_kill; eauto.
    + rewrite indexr_update_neq in Hcty' by auto. rewrite indexr_cinsert_neq by auto.
      destruct (Hall l' o cty' T' q') as [_ Hx]. destruct (Hx Hn' Hl' Hcty') as [ctm0 [ [Hσ0 Hlc0] Hval]].
      exists ctm0. split; auto. intros. destruct (Hval H) as [v0 [Ho0 [Hv0 Hvt0]]]. exists v0. split; auto. split; auto.
      intros. eapply vtp_mono; eauto. intros. apply (Subq_locs _ _ l0 H0) in H1. auto. eapply vtp_kill; eauto.
Qed.

Lemma ctxok_assign : forall φ Σ ϰ σ l o cty ctm T q v,
  CtxOK [] φ Σ ϰ σ -> qlocs φ l = true -> indexr l Σ = Some cty -> indexr l σ = Some (Some ctm) -> length cty = length ctm ->
  indexr o cty = Some (T, q) -> (q ⊑↑ φ -> vtp Σ ϰ φ v T q) -> value v ->
  CtxOK [] φ Σ ϰ (supdate σ l o v).
Proof.
  intros φ Σ ϰ σ l o cty ctm T q v Hc Hl Hcty Hσ Hlc Ho Hvt Hv.
  pose proof (ctxok_len _ _ _ _ _ Hc) as Hlen. pose proof (ctxok_ks _ _ _ _ _ Hc) as Hks.
  assert (Hn : ~ (l ∈ₗ ϰ)) by (eapply ks_notin; eauto).
  assert (Hol : o < length ctm) by (rewrite <- Hlc; eapply indexr_some_lt; eauto).
  destruct Hc as (Hd & Hl0 & Hφ & Hϰ & Hk & Hall).
  split. apply qdom'_sub. rewrite supdate_length. auto.
  split. rewrite supdate_length. auto.
  split. auto. split. auto. split. auto.
  intros l' o' cty' T' q'. split.
  - intros Hl'. assert (l' <> l) by (intro; subst; contradiction). rewrite indexr_supdate_neq; auto.
    destruct (Hall l' o' cty' T' q') as [Hx _]. auto.
  - intros Hn' Hl' Hcty'. destruct (Nat.eqb_spec l' l).
    + subst. rewrite Hcty in Hcty'. inversion Hcty'; subst.
      exists (update ctm o v). split. split. erewrite indexr_supdate_eq; eauto. simpl. auto. rewrite update_length. auto.
      intros Ho'. destruct (Nat.eqb_spec o' o).
      * subst. rewrite Ho in Ho'. inversion Ho'; subst. exists v. rewrite indexr_update_eq; auto.
      * destruct (Hall l o' cty' T' q') as [_ Hx]. destruct (Hx Hn Hl Hcty) as [ctm0 [ [Hσ0 _] Hval]].
        rewrite Hσ in Hσ0. inversion Hσ0; subst. destruct (Hval Ho') as [v0 [Ho0 [Hv0 Hvt0]]].
        exists v0. rewrite indexr_update_neq; auto.
    + rewrite indexr_supdate_neq by auto.
      destruct (Hall l' o' cty' T' q') as [_ Hx]. destruct (Hx Hn' Hl' Hcty') as [ctm0 [ [Hσ0 Hlc0] Hval]].
      exists ctm0. split; auto.
Qed.

Lemma kill_sep_loc_notin : forall (q : qual) l, qlocs q l = false -> kill_sep (&!l) q.
Proof. intros. qcrush. Qed.

Lemma ctxok_kill : forall φ Σ ϰ σ l, CtxOK [] φ Σ ϰ σ -> l < length Σ ->
  CtxOK [] (q_remove Σ l φ) Σ (ϰ ⊔ &!l) (update σ l None).
Proof.
  intros φ Σ ϰ σ l Hc Hlt. rewrite q_remove_qrem.
  pose proof (ctxok_closed _ _ _ _ _ Hc) as Hφc. pose proof (ctxok_len _ _ _ _ _ Hc) as Hlen. pose proof (ctxok_ks _ _ _ _ _ Hc) as Hks.
  destruct Hc as (Hd & Hl0 & Hφ & Hϰ & Hk & Hall).
  assert (Hsub : qrem (length Σ) l φ ⊑↑ φ) by (unfold qrem; remember (length Σ) as n; clear; qcrush).
  split. apply qdom'_sub. rewrite update_length. auto.
  split. rewrite update_length. auto.
  split. apply closed_qdom. apply kill_closed_helper; auto.
  split. apply closed_Qual_or; auto. apply closed_Qual_loc; auto.
  split. { unfold qrem. remember (length Σ) as n. clear - Hks. qcrush. }
  intros l' o cty T q. split.
  - intros Hl'. destruct (Nat.eqb_spec l' l).
    + subst. apply indexr_update_eq. lia.
    + rewrite indexr_update_neq; auto. destruct (Hall l' o cty T q) as [Hx _]. apply Hx.
      unfold qmem, N_lift in *. clear - Hl' n. qcrush.
  - intros Hn' Hl' Hcty.
    assert (Hne : l' <> l). { intro. subst. apply Hn'. unfold qmem, N_lift. clear. qcrush. }
    assert (Hn : ~ (l' ∈ₗ ϰ)). { intro. apply Hn'. unfold qmem, N_lift in *. clear - H. qcrush. }
    assert (Hl : qlocs φ l' = true). { unfold qmem, N_lift in Hl'. apply (Subq_locs _ _ l' Hsub) in Hl'. auto. }
    rewrite indexr_update_neq by auto.
    destruct (Hall l' o cty T q) as [_ Hx]. destruct (Hx Hn Hl Hcty) as [ctm [ [Hσ Hlc] Hval]].
    exists ctm. split; auto. intros. destruct (Hval H) as [v [Ho [Hv Hvt]]]. exists v. split; auto. split; auto.
    intros Hq. eapply vtp_mono. apply Hvt. eapply Subq_trans; eauto. apply extends_2D_refl.
    intros. apply (Subq_locs _ _ l0 Hq) in H0. auto.
    assert (Hkq : kill_sep ϰ q) by (eapply kill_sep_sub; [ | apply Hks]; eapply Subq_trans; eauto).
    apply kill_sep_orL; auto. apply kill_sep_loc_notin. destruct (qlocs q l) eqn:E; auto. apply (Subq_locs _ _ l Hq) in E.
    unfold qrem in E. simpl in E. rewrite Nat.eqb_refl in E. rewrite andb_false_r in E. discriminate.
Qed.

(* ---------- wf_store / wf_senv ---------- *)

Lemma wf_store_get : forall σ l c o v, wf_store σ -> indexr l σ = Some (Some c) -> indexr o c = Some v -> wf_step v /\ value v.
Proof. intros. apply (H l o). rewrite sindexr'_indexr. rewrite H0. simpl. auto. Qed.

Lemma wf_store_fresh : forall σ v, wf_store σ -> wf_step v -> value v -> wf_store (Some [v] :: σ).
Proof.
  unfold wf_store. intros. simpl in H2. destruct (l =? length σ). simpl in H2. destruct o; simpl in H2; try discriminate.
  inversion H2; subst; auto. eapply H; eauto.
Qed.

Lemma wf_store_insert : forall σ l v, wf_store σ -> wf_step v -> value v -> wf_store (cinsert σ l v).
Proof.
  unfold wf_store. intros. rewrite sindexr'_indexr in H2. destruct (Nat.eqb_spec l0 l).
  - subst. destruct (indexr l σ) eqn:E.
    + erewrite indexr_cinsert_eq in H2; eauto. destruct o0; simpl in H2; try discriminate.
      destruct (o =? length l0). inversion H2; subst; auto.
      apply (H l o). rewrite sindexr'_indexr. rewrite E. simpl. auto.
    + assert (indexr l (cinsert σ l v) = None). { destruct (indexr l (cinsert σ l v)) eqn:E2; auto. apply indexr_some_lt in E2. rewrite cinsert_length in E2. apply indexr_lt_some in E2 as [? ?]. congruence. }
      rewrite H3 in H2. discriminate.
  - rewrite indexr_cinsert_neq in H2; auto. apply (H l0 o). rewrite sindexr'_indexr. auto.
Qed.

Lemma wf_store_assign : forall σ l o v, wf_store σ -> wf_step v -> value v -> wf_store (supdate σ l o v).
Proof.
  unfold wf_store. intros. rewrite sindexr'_indexr in H2. destruct (Nat.eqb_spec l0 l).
  - subst. destruct (indexr l σ) eqn:E.
    + erewrite indexr_supdate_eq in H2; eauto. destruct o1; simpl in H2; try discriminate.
      destruct (Nat.eqb_spec o0 o). subst.
      * destruct (Nat.ltb_spec o (length l0)).
        -- rewrite indexr_update_eq in H2; auto. inversion H2; subst; auto.
        -- exfalso. assert (length (update l0 o v) <= o) by (rewrite update_length; lia). rewrite indexr_ge_none in H2; auto. discriminate.
      * rewrite indexr_update_neq in H2; auto. apply (H l o0). rewrite sindexr'_indexr. rewrite E. simpl. auto.
    + assert (indexr l (supdate σ l o v) = None). { destruct (indexr l (supdate σ l o v)) eqn:E2; auto. apply indexr_some_lt in E2. rewrite supdate_length in E2. apply indexr_lt_some in E2 as [? ?]. congruence. }
      rewrite H3 in H2. discriminate.
  - rewrite indexr_supdate_neq in H2; auto. apply (H l0 o0). rewrite sindexr'_indexr. auto.
Qed.

Lemma wf_store_kill : forall σ l, wf_store σ -> wf_store (update σ l None).
Proof.
  unfold wf_store. intros. rewrite sindexr'_indexr in H0. destruct (Nat.eqb_spec l0 l).
  - subst. destruct (Nat.ltb_spec l (length σ)).
    + rewrite indexr_update_eq in H0; auto. discriminate.
    + rewrite indexr_ge_none in H0. discriminate. rewrite update_length. auto.
  - rewrite indexr_update_neq in H0; auto. apply (H l0 o). rewrite sindexr'_indexr. auto.
Qed.

Lemma wf_senvs_mono : forall L L' c, wf_senvs L c -> L <= L' -> wf_senvs L' c.
Proof. unfold wf_senvs. intros. apply H in H1 as [? [? ?]]. split; auto. split. clmono. clmono. Qed.

Lemma wf_senv_fresh : forall Σ T q, wf_senv Σ -> closed_ty 0 0 (length Σ) T -> closed_Qual 0 0 (length Σ) q↑ -> ♦∉ q -> wf_senv ([(T,q)] :: Σ).
Proof.
  unfold wf_senv. intros. simpl in H3. destruct (Nat.eqb_spec l (length Σ)).
  - inversion H3; subst. split. simpl. lia. unfold wf_senvs. intros. destruct x; simpl in H4; try discriminate. inversion H4; subst.
    split; auto. split; simpl; clmono.
  - apply H in H3 as [? ?]. split; auto. eapply wf_senvs_mono; eauto. simpl. lia.
Qed.

Lemma wf_senv_insert : forall Σ l cty T q, wf_senv Σ -> indexr l Σ = Some cty -> closed_ty 0 0 (length Σ) T -> closed_Qual 0 0 (length Σ) q↑ -> ♦∉ q ->
  wf_senv (update Σ l ((T,q) :: cty)).
Proof.
  unfold wf_senv. intros. rewrite update_length. destruct (Nat.eqb_spec l0 l).
  - subst. rewrite indexr_update_eq in H4 by (eapply indexr_some_lt; eauto). inversion H4; subst.
    apply H in H0 as [_ Hw]. split. simpl. lia. unfold wf_senvs. intros. rewrite indexr_cons_eq in H0.
    destruct (x =? length cty). inversion H0; subst. auto. eapply Hw; eauto.
  - rewrite indexr_update_neq in H4; auto. eapply H; eauto.
Qed.

(* ===== D12 ===== *)

Lemma sep_trivial : forall E (φ dv dx : qual), dv ⊑↑ dx -> sep_cond E φ dv dx.
Proof.
  intros. exists (true, fun _ => true, fun _ => true, fun _ => true). split; [ | split].
  - clear. qcrush.
  - intros. clear. qcrush.
  - intros. apply (Subq_locs _ _ l H). auto.
Qed.

Lemma subst2_tm : forall t u w l, closed_tm 2 0 l t -> closed_tm 0 0 l u -> closed_tm 0 0 l w ->
  subst_tm (subst_tm (open_tm' ([] : tenv) t) u) w = (t <~ᵗ u ; w).
Proof.
  intros. unfold open_tm', open_tm. simpl. erewrite !subst_tm_open; eauto. simpl.
  erewrite (subst_tm_closed _ _ t); eauto. erewrite (subst_tm_closed _ _ t); eauto.
  erewrite (subst_tm_closed _ _ u); eauto.
Qed.

Lemma subst2_ty : forall T U du V dv l, closed_ty 2 0 l T -> closed_ty 0 0 l U -> closed_Qual 0 0 l du↑ -> closed_ty 0 0 l V -> closed_Qual 0 0 l dv↑ ->
  subst_ty (subst_ty (open_ty' ([] : tenv) T) U du) V dv = (T <~ᵀ U ~ du ; V ~ dv).
Proof.
  intros. unfold open_ty', open_ty. simpl. erewrite !subst_ty_open; eauto. simpl.
  rewrite subst_q_fvS, !subst_q_fv0.
  erewrite (subst_ty_closed _ _ U), (subst_q_closed _ _ du), (subst_ty_closed _ _ T), (subst_ty_closed _ _ T); eauto.
Qed.

Lemma subst2_q : forall (q du dv : qual) l, closed_Qual 2 0 l q↑ -> closed_Qual 0 0 l du↑ -> closed_Qual 0 0 l dv↑ ->
  subst_q (subst_q (openq' ([] : tenv) q) du) dv = (q <~ᵈ du ; dv).
Proof.
  intros. unfold openq', openq. simpl. erewrite !subst_q_open; eauto.
  rewrite subst_q_fvS, !subst_q_fv0.
  erewrite (subst_q_closed _ _ du), (subst_q_closed _ _ q), (subst_q_closed _ _ q); eauto.
Qed.

Lemma subst2_phi : forall (q du dv : qual) l, closed_Qual 0 0 l q↑ -> closed_Qual 0 0 l du↑ ->
  subst_q (subst_q (q ⊔ $!0 ⊔ $!1) du) dv = (q ⊔ du ⊔ dv).
Proof.
  intros. rewrite !subst_q_or, subst_q_fv0, subst_q_fvS, subst_q_fv0.
  erewrite (subst_q_closed _ _ q); eauto. erewrite (subst_q_closed _ _ q); eauto. erewrite (subst_q_closed _ _ du); eauto.
Qed.

Lemma closed_ty_TAll_inv : forall b f l d1 d2 T1 T2, closed_ty b f l (TAll d1 d2 T1 T2) ->
  closed_Qual b f l d1↑ /\ closed_Qual (S (S b)) f l d2↑ /\ closed_ty b f l T1 /\ closed_ty (S (S b)) f l T2.
Proof. intros. inversion H; subst; auto. Qed.

Lemma closed_ty_TFun_inv : forall b f l d1 d2 T1 T2, closed_ty b f l (TFun d1 d2 T1 T2) ->
  closed_Qual b f l d1↑ /\ closed_Qual (S (S b)) f l d2↑ /\ closed_ty b f l T1 /\ closed_ty (S (S b)) f l T2.
Proof. intros. inversion H; subst; auto. Qed.

Lemma not_free_open_ty : forall T2 U du V dv, not_free 0 T2 -> (T2 <~ᵀ U ~ du ; V ~ dv) = (T2 <~ᵀ TUnit ~ ∅ ; V ~ dv).
Proof. intros. unfold open_ty. rewrite (not_free_open T2 0 U du), (not_free_open T2 0 TUnit ∅); auto. Qed.

Lemma mk_subst_ok : forall Σ bx Tx U dx dv, closed_ty 0 0 (length Σ) Tx -> closed_ty 0 0 (length Σ) U -> stp [] Σ U ∅ Tx ∅ ->
  closed_Qual 0 0 (length Σ) dx↑ -> closed_Qual 0 0 (length Σ) dv↑ -> ♦∉ dv -> (♦∉ dx -> dv ⊑↑ dx) -> (bx = true -> ♦∉ dx -> dx ⊑↑ dv) ->
  subst_ok Σ bx Tx U dx dv.
Proof. intros. unfold subst_ok. tauto. Qed.

Lemma ttapp_core : forall Σ ϰ φ tb dx d2 T1 T2 df dv,
  vtp Σ ϰ φ (ttabs tb) (TAll dx d2 T1 T2) df ->
  local_locs tb = ∅ ->
  closed_Qual 0 0 (length Σ) dv↑ -> ♦∉ dv -> (♦∉ dx -> dv ⊑↑ dx) ->
  (forall l, qlocs df l = true -> qlocs dv l = true -> qlocs dx l = true) ->
  dv ⊑↑ φ -> closed_Qual 0 0 (length Σ) φ↑ -> df ⊑↑ (φ ⊔ {♦}) -> (d2 <~ᵈ ∅ ; ∅) ⊑↑ (φ ⊔ {♦}) -> not_free 0 T2 ->
  has_type [] φ Σ (tb <~ᵗ (ttabs tb); tunit) (T2 <~ᵀ TUnit ~ ∅ ; T1 ~ dv) (d2 <~ᵈ df ; dv).
Proof.
  intros Σ ϰ φ tb dx d2 T1 T2 df dv Hv Hll Hdvc Hdvf Hdvx Hsep Hdvφ Hφc Hdfφ Hd2φ Hnf.
  inversion Hv; subst. rename T0 into T1', T3 into T2', d1 into d1', d0 into d2'.
  rename H4 into Hcl, H5 into Hcl1, H6 into Hcl2, H7 into Hbody, H8 into Hst, H9 into Hq, H13 into Hst2, H14 into Hd1, H16 into Hdf1.
  apply closed_ty_TAll_inv in Hcl1 as (Hcdx & Hcd2 & HcT1 & HcT2).
  apply closed_ty_TAll_inv in Hcl2 as (Hcd1' & Hcd2' & HcT1' & HcT2').
  pose proof (qstp_closed _ _ _ _ Hq) as [Hcdf1 Hcdf]. simpl in Hcdf1, Hcdf.
  pose proof (qstp_empty _ _ _ Hq) as Hdf1df.
  pose proof (qstp_empty _ _ _ (stp_qstp _ _ _ _ _ _ Hst)) as Hdxd1.
  assert (Hdf1φ : df1 ⊑↑ φ) by (eapply nofresh_sub; eauto; eapply Subq_trans; eauto).
  (* first substitution: the self reference *)
  assert (Hself : forall Γ' φ', closed_Qual 0 (length Γ') (length Σ) φ'↑ -> df1 ⊑↑ φ' -> has_type Γ' φ' Σ (ttabs tb) (TAll d1' d2' T1' T2') df1). {
    intros. eapply has_type_phi; eauto. apply has_type_weaken_nil.
    eapply t_tabs; eauto. constructor; auto. rewrite Hll. auto. }
  assert (Hok1 : subst_ok Σ true (TAll d1' d2' T1' T2') (TAll d1' d2' T1' T2') df1 df1).
  { apply mk_subst_ok; auto; try (constructor; auto; fail). apply stp_refl. constructor; auto. apply qstp_refl. auto. }
  assert (Hll1 : local_locs (tb <~²ᵗ ([] : tenv)) = ∅) by (rewrite local_locs_open'; auto).
  assert (Hc1 : closed_tm 0 0 (length Σ) (ttabs tb)) by (constructor; auto).
  assert (Hll1' : local_locs (ttabs tb) = ∅) by (simpl; auto).
  pose proof (has_type_subst _ _ _ _ _ _ Hbody [(bind_ty, false, T1', d1')] bind_tm true (TAll d1' d2' T1' T2') (TAll d1' d2' T1' T2') df1 df1 (ttabs tb)
                eq_refl Hok1 Hll1 (sep_trivial _ _ _ _ (Subq_refl _)) Hc1 Hll1' (fun _ => Hself)) as R1.
  simpl in R1. erewrite (subst_ty_closed _ _ T1'), (subst_q_closed _ _ d1') in R1; eauto.
  (* second substitution: the type argument *)
  assert (Hok2 : subst_ok Σ false T1' T1 d1' dv).
  { apply mk_subst_ok; auto. eapply stp_qual_irrel; eauto. apply qstp_refl. auto.
    intros. apply (Subq_trans _ dx _). apply Hdvx. eapply fresh_sub_nofresh; eauto. auto. intros; discriminate. }
  assert (Hll2 : local_locs (subst_tm (tb <~²ᵗ ([] : tenv)) (ttabs tb)) = ∅) by (rewrite local_locs_subst; auto).
  assert (Hsep2 : sep_cond [(bind_ty, false, T1', d1')] (subst_q (df1 ⊔ $!0 ⊔ $!1) df1) dv d1'). {
    exists (df1 ⊔ $!0 ⊔ d1' ⊔ {♦}). split.
    - rewrite !subst_q_or, subst_q_fv0, subst_q_fvS. erewrite (subst_q_closed _ _ df1); eauto. clear. qcrush.
    - split.
      + intros. simpl in H. destruct i; simpl in H; try discriminate. inversion H; subst. simpl. clear. qcrush.
      + intros. assert (qlocs df1 l = true \/ qlocs d1' l = true) as [Hl | Hl] by (clear - H; qcrush).
        * apply (Subq_locs _ _ l Hdxd1). apply Hsep; auto. apply (Subq_locs _ _ l Hdf1df). auto.
        * auto. }
  pose proof (has_type_subst _ _ _ _ _ _ R1 [] bind_ty false T1' T1 d1' dv tunit eq_refl Hok2 Hll2 Hsep2 (cl_tsct _ _ _) eq_refl
                (fun H => ltac:(discriminate H))) as Hres.
  simpl in Hres. erewrite (subst2_phi df1 df1 dv (length Σ)) in Hres; eauto.
  erewrite (subst2_tm _ _ _ (length Σ)), (subst2_ty _ _ _ _ _ (length Σ)), (subst2_q _ _ _ (length Σ)) in Hres; eauto.
  (* the result type *)
  assert (Hok3 : subst_ok Σ true (TAll d1' d2' T1' T2') (TAll d1' d2' T1' T2') {♦} df1).
  { apply mk_subst_ok; auto; try (constructor; auto; fail). apply stp_refl. constructor; auto. apply qstp_refl. auto.
    intros. exfalso. apply H. simpl. auto. intros. exfalso. apply H0. simpl. auto. }
  pose proof (stp_subst _ _ _ _ _ _ Hst2 [(bind_ty, false, T1, dx)] bind_tm true _ _ {♦} df1 eq_refl Hok3) as Hs1.
  simpl in Hs1. erewrite (subst_ty_closed _ _ T1), (subst_q_closed _ _ dx) in Hs1; eauto.
  assert (Hok4 : subst_ok Σ false T1 T1 dx dv). { apply mk_subst_ok; auto. apply stp_refl; auto. apply qstp_refl. auto. intros; discriminate. }
  pose proof (stp_subst _ _ _ _ _ _ Hs1 [] bind_ty false T1 T1 dx dv eq_refl Hok4) as Hs2.
  simpl in Hs2. erewrite !(subst2_ty _ _ _ _ _ (length Σ)), !(subst2_q _ _ _ (length Σ)) in Hs2; eauto.
  rewrite (not_free_open_ty T2 (TAll d1' d2' T1' T2') df1 T1 dv Hnf) in Hs2.
  pose proof (qstp_empty _ _ _ (stp_qstp _ _ _ _ _ _ Hs2)) as Hqq.
  eapply t_sub. eapply has_type_phi. apply Hres.
  - repeat apply Subq_or_lub; auto.
  - auto.
  - eapply stp_qual_irrel. apply Hs2. apply qstp_sub. eapply Subq_trans. apply Hqq. apply openq_mono; auto.
    simpl. apply closed_openq; auto.
  - eapply Subq_trans. apply openq_sub. repeat apply Subq_or_lub; auto. apply sub_fresh_or; auto.
  - unfold open_tm. rewrite !local_locs_open; simpl; auto; rewrite Hll; apply kill_sep_empty.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
Qed.

Lemma beta_core : forall Σ ϰ φ tb dx d2 T1 T2 df v dv,
  vtp Σ ϰ φ (tabs tb) (TFun dx d2 T1 T2) df ->
  local_locs tb = ∅ ->
  has_type [] φ Σ v T1 dv -> value v -> local_locs v = ∅ ->
  ♦∉ dv -> (♦∉ dx -> dv ⊑↑ dx) ->
  (forall l, qlocs df l = true -> qlocs dv l = true -> qlocs dx l = true) ->
  dv ⊑↑ φ -> closed_Qual 0 0 (length Σ) φ↑ -> df ⊑↑ (φ ⊔ {♦}) -> (d2 <~ᵈ ∅ ; ∅) ⊑↑ (φ ⊔ {♦}) -> not_free 0 T2 ->
  has_type [] φ Σ (tb <~ᵗ (tabs tb); v) (T2 <~ᵀ TUnit ~ ∅ ; T1 ~ dv) (d2 <~ᵈ df ; dv).
Proof.
  intros Σ ϰ φ tb dx d2 T1 T2 df v dv Hv Hll Hvt Hvv Hvll Hdvf Hdvx Hsep Hdvφ Hφc Hdfφ Hd2φ Hnf.
  inversion Hv; subst. rename T0 into T1', T3 into T2', d1 into d1', d0 into d2'.
  rename H4 into Hcl, H6 into Hcl1, H7 into Hcl2, H8 into Hbody, H9 into Hst, H10 into Hq, H14 into Hst2, H15 into Hd1, H17 into Hdf1.
  apply closed_ty_TFun_inv in Hcl1 as (Hcdx & Hcd2 & HcT1 & HcT2).
  apply closed_ty_TFun_inv in Hcl2 as (Hcd1' & Hcd2' & HcT1' & HcT2').
  pose proof (qstp_closed _ _ _ _ Hq) as [Hcdf1 Hcdf]. simpl in Hcdf1, Hcdf.
  pose proof (qstp_empty _ _ _ Hq) as Hdf1df.
  pose proof (qstp_empty _ _ _ (stp_qstp _ _ _ _ _ _ Hst)) as Hdxd1.
  pose proof (has_type_closed _ _ _ _ _ _ Hvt) as Hvc. dest5 Hvc. simpl in *.
  assert (Hdf1φ : df1 ⊑↑ φ) by (eapply nofresh_sub; eauto; eapply Subq_trans; eauto).
  (* first substitution: the self reference *)
  assert (Hself : forall Γ' φ', closed_Qual 0 (length Γ') (length Σ) φ'↑ -> df1 ⊑↑ φ' -> has_type Γ' φ' Σ (tabs tb) (TFun d1' d2' T1' T2') df1). {
    intros. eapply has_type_phi; eauto. apply has_type_weaken_nil.
    eapply t_abs; eauto. constructor; auto. rewrite Hll. auto. }
  assert (Hok1 : subst_ok Σ true (TFun d1' d2' T1' T2') (TFun d1' d2' T1' T2') df1 df1).
  { apply mk_subst_ok; auto; try (constructor; auto; fail). apply stp_refl. constructor; auto. apply qstp_refl. auto. }
  assert (Hll1 : local_locs (tb <~²ᵗ ([] : tenv)) = ∅) by (rewrite local_locs_open'; auto).
  assert (Hc1 : closed_tm 0 0 (length Σ) (tabs tb)) by (constructor; auto).
  assert (Hll1' : local_locs (tabs tb) = ∅) by (simpl; auto).
  pose proof (has_type_subst _ _ _ _ _ _ Hbody [(bind_tm, false, T1', d1')] bind_tm true (TFun d1' d2' T1' T2') (TFun d1' d2' T1' T2') df1 df1 (tabs tb)
                eq_refl Hok1 Hll1 (sep_trivial _ _ _ _ (Subq_refl _)) Hc1 Hll1' (fun _ => Hself)) as R1.
  simpl in R1. erewrite (subst_ty_closed _ _ T1'), (subst_q_closed _ _ d1') in R1; eauto.
  (* second substitution: the argument *)
  assert (Hok2 : subst_ok Σ false T1' T1 d1' dv).
  { apply mk_subst_ok; auto. eapply stp_qual_irrel; eauto. apply qstp_refl. auto.
    intros. apply (Subq_trans _ dx _). apply Hdvx. eapply fresh_sub_nofresh; eauto. auto. intros; discriminate. }
  assert (Hll2 : local_locs (subst_tm (tb <~²ᵗ ([] : tenv)) (tabs tb)) = ∅) by (rewrite local_locs_subst; auto).
  assert (Hsep2 : sep_cond [(bind_tm, false, T1', d1')] (subst_q (df1 ⊔ $!0 ⊔ $!1) df1) dv d1'). {
    exists (df1 ⊔ $!0 ⊔ d1' ⊔ {♦}). split.
    - rewrite !subst_q_or, subst_q_fv0, subst_q_fvS. erewrite (subst_q_closed _ _ df1); eauto. clear. qcrush.
    - split.
      + intros i a Hi Hfv. simpl in Hi. destruct i; simpl in Hi; try discriminate. inversion Hi; subst. simpl. clear. qcrush.
      + intros l Hl1 Hl2. assert (qlocs df1 l = true \/ qlocs d1' l = true) as [Hl | Hl] by (clear - Hl1; qcrush).
        * apply (Subq_locs _ _ l Hdxd1). apply Hsep; auto. apply (Subq_locs _ _ l Hdf1df). auto.
        * auto. }
  assert (Hvarg : forall Γ' φ', closed_Qual 0 (length Γ') (length Σ) φ'↑ -> dv ⊑↑ φ' -> has_type Γ' φ' Σ v T1' dv). {
    intros. eapply has_type_phi; eauto. apply has_type_weaken_nil. eapply value_retype; eauto.
    eapply t_sub. apply Hvt. eapply stp_qual_irrel; eauto. apply qstp_refl. auto. auto. rewrite Hvll. auto.
    all: try (apply sub_fresh_or; auto). }
  pose proof (has_type_subst _ _ _ _ _ _ R1 [] bind_tm false T1' T1 d1' dv v eq_refl Hok2 Hll2 Hsep2 H0 Hvll (fun _ => Hvarg)) as Hres.
  simpl in Hres. erewrite (subst2_phi df1 df1 dv (length Σ)) in Hres; eauto.
  erewrite (subst2_tm _ _ _ (length Σ)), (subst2_ty _ _ _ _ _ (length Σ)), (subst2_q _ _ _ (length Σ)) in Hres; eauto.
  (* the result type *)
  assert (Hok3 : subst_ok Σ true (TFun d1' d2' T1' T2') (TFun d1' d2' T1' T2') {♦} df1).
  { apply mk_subst_ok; auto; try (constructor; auto; fail). apply stp_refl. constructor; auto. apply qstp_refl. auto.
    intro Hx; exfalso; apply Hx; simpl; auto. intros _ Hx; exfalso; apply Hx; simpl; auto. }
  pose proof (stp_subst _ _ _ _ _ _ Hst2 [(bind_tm, false, T1, dx)] bind_tm true _ _ {♦} df1 eq_refl Hok3) as Hs1.
  simpl in Hs1. erewrite (subst_ty_closed _ _ T1), (subst_q_closed _ _ dx) in Hs1; eauto.
  assert (Hok4 : subst_ok Σ false T1 T1 dx dv). { apply mk_subst_ok; auto. apply stp_refl; auto. apply qstp_refl. auto. intros; discriminate. }
  pose proof (stp_subst _ _ _ _ _ _ Hs1 [] bind_tm false T1 T1 dx dv eq_refl Hok4) as Hs2.
  simpl in Hs2. erewrite !(subst2_ty _ _ _ _ _ (length Σ)), !(subst2_q _ _ _ (length Σ)) in Hs2; eauto.
  rewrite (not_free_open_ty T2 (TFun d1' d2' T1' T2') df1 T1 dv Hnf) in Hs2.
  pose proof (qstp_empty _ _ _ (stp_qstp _ _ _ _ _ _ Hs2)) as Hqq.
  eapply t_sub. eapply has_type_phi. apply Hres.
  - repeat apply Subq_or_lub; auto.
  - auto.
  - eapply stp_qual_irrel. apply Hs2. apply qstp_sub. eapply Subq_trans. apply Hqq. apply openq_mono; auto.
    simpl. apply closed_openq; auto.
  - eapply Subq_trans. apply openq_sub. repeat apply Subq_or_lub; auto; apply sub_fresh_or; auto.
  - unfold open_tm. rewrite !local_locs_open; simpl; auto; rewrite Hll; apply kill_sep_empty.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
Qed.

(* ===== D13 ===== *)

Lemma vtp_drop_fresh : forall Σ ϰ φ v T d, vtp Σ ϰ φ v T d -> vtp Σ ϰ φ v T (qnofresh d).
Proof.
  induction 1.
  - pose proof (qstp_empty _ _ _ H4) as Hq. pose proof (qstp_closed _ _ _ _ H4) as [_ Hc].
    eapply vtp_tabs; eauto.
    all: try (apply qstp_sub; [unfold qnofresh; clear - Hq H7; qcrush | apply closed_qnofresh; auto]; fail).
    all: try (eapply kill_sep_sub; [apply qnofresh_sub | auto]; fail).
  - apply vtp_base. apply closed_qnofresh; auto. eapply kill_sep_sub; [apply qnofresh_sub | auto].
  - pose proof (qstp_empty _ _ _ H7) as Hq.
    eapply vtp_loc with (T := T) (q1 := q1); eauto.
    all: try (apply closed_qnofresh; auto; fail).
    all: try (apply qstp_sub; [unfold qnofresh; clear - Hq; qcrush | apply closed_qnofresh; auto]; fail).
    all: try (eapply kill_sep_sub; [apply qnofresh_sub | auto]; fail).
  - pose proof (qstp_empty _ _ _ H5) as Hq.
    eapply vtp_abs; eauto.
    all: try (apply closed_qnofresh; auto; fail).
    all: try (apply qstp_sub; [unfold qnofresh; clear - Hq H8; qcrush | apply closed_qnofresh; auto]; fail).
    all: try (eapply kill_sep_sub; [apply qnofresh_sub | auto]; fail).
  - eapply vtp_top; eauto.
Qed.

Lemma value_drop_fresh : forall φ Σ v T d, has_type [] φ Σ v T d -> value v -> local_locs v = ∅ -> has_type [] φ Σ v T (qnofresh d).
Proof.
  intros. pose proof (has_type_closed _ _ _ _ _ _ H) as Hc. dest5 Hc.
  eapply vtp_has_type. apply vtp_drop_fresh. apply (has_type_vtp _ _ _ _ _ _ H eq_refl H0 H1 ∅ (kill_sep_empty d)).
  eapply Subq_trans; [apply qnofresh_sub | auto]. auto.
Qed.

Lemma empty_sub : forall (q : qual), ∅ ⊑↑ q.
Proof. intros. apply Subq_intro; simpl; intros; discriminate. Qed.

Lemma ll_closed : forall b f l t, closed_tm b f l t -> closed_Qual 0 0 l (local_locs t)↑.
Proof.
  induction 1; simpl; auto; try apply closed_Qual_or; auto. apply closed_Qual_loc; auto.
Qed.

Lemma t_sub_qual : forall φ Σ t T Y Z, has_type [] φ Σ t T Y -> Y ⊑↑ Z -> closed_Qual 0 0 (length Σ) Z↑ -> Z ⊑↑ (φ ⊔ {♦}) ->
  kill_sep (local_locs t) Z -> has_type [] φ Σ t T Z.
Proof.
  intros. pose proof (has_type_closed _ _ _ _ _ _ H) as Hc. dest5 Hc.
  eapply t_sub; eauto. apply stp_refl; auto. apply qstp_sub; auto.
Qed.

Lemma has_type_env : forall φ Σ t T d φ' Σ', has_type [] φ Σ t T d -> Σ' ⊇₂ Σ -> φ ⊑↑ φ' -> closed_Qual 0 0 (length Σ') φ'↑ -> has_type [] φ' Σ' t T d.
Proof. intros. eapply has_type_phi; eauto. eapply has_type_store; eauto. Qed.

Lemma value_env : forall φ Σ v T d φ' Σ', has_type [] φ Σ v T d -> value v -> Σ' ⊇₂ Σ -> closed_Qual 0 0 (length Σ') φ'↑ -> d ⊑↑ (φ' ⊔ {♦}) -> has_type [] φ' Σ' v T d.
Proof. intros. eapply value_retype; eauto. eapply has_type_store; eauto. Qed.

Lemma kill_sep_subL : forall (L L' X : qual), L' ⊑↑ L -> kill_sep L X -> kill_sep L' X.
Proof. intros. qcrush. Qed.

Definition preserve' (Σ : senv) (ϰ φ : qual) (t t' : tm) (T : ty) (d : qual) (σ' : store) : Prop :=
  exists Σ' d' φ' ϰ',
    Σ' ⊇₂ Σ /\ envUpdate Σ φ ϰ (local_locs t) Σ' φ' ϰ' /\ d' ⊑↑ φ' /\ wf_senv Σ' /\ CtxOK [] φ' Σ' ϰ' σ' /\
    disjointq Σ Σ' d d' /\ has_type [] φ' Σ' t' T (d ⋓ d') /\ wf_store σ' /\ wf_step t' /\
    kill_sep (local_locs t') d' /\ local_locs t' ⊑↑ (local_locs t ⊔ &!(length Σ)).

Lemma kill_sep_dprime_closed : forall (L d' : qual) n, (d' = ∅ \/ d' = &!n) -> closed_Qual 0 0 n L↑ -> kill_sep L d'.
Proof. intros. destruct H; subst. apply kill_sep_rempty. qcrush. Qed.

Lemma preserve_lift : forall Σ ϰ φ t t' T d σ' tw tw' Tw dw,
  preserve' Σ ϰ φ t t' T d σ' -> local_locs t ⊑↑ local_locs tw -> closed_tm 0 0 (length Σ) tw ->
  local_locs tw' ⊑↑ (local_locs tw ⊔ local_locs t') -> wf_step tw' ->
  (forall Σ' d' φ' ϰ', Σ' ⊇₂ Σ -> envUpdate Σ φ ϰ (local_locs t) Σ' φ' ϰ' -> d' ⊑↑ φ' -> wf_senv Σ' ->
       (d' = ∅ \/ d' = &!(length Σ)) -> closed_Qual 0 0 (length Σ') d'↑ -> (forall x, qbvs d' x = false) ->
       has_type [] φ' Σ' t' T (d ⋓ d') -> kill_sep (local_locs t') d' -> local_locs t' ⊑↑ (local_locs t ⊔ &!(length Σ)) ->
       CtxOK [] φ' Σ' ϰ' σ' ->
       has_type [] φ' Σ' tw' Tw (dw ⋓ d')) ->
  preserve' Σ ϰ φ tw tw' Tw dw σ'.
Proof.
  intros. destruct H as (Σ' & d' & φ' & ϰ' & Hext & Henv & Hd' & Hwf' & Hc' & Hdj & Ht' & Hst' & Hws' & Hks' & Hll').
  assert (Hdc : d' = ∅ \/ d' = &!(length Σ)) by (apply disj_cases in Hdj as [ | [? _]]; auto).
  pose proof (envUpdate_len _ _ _ _ _ _ _ Henv) as Hlen.
  exists Σ', d', φ', ϰ'.
  split. exact Hext.
  split. apply (envUpdate_LC _ _ _ _ _ _ _ _ Henv H0).
  split. exact Hd'. split. exact Hwf'. split. exact Hc'.
  split. eapply disj_any; eauto.
  split. apply (H4 Σ' d' φ' ϰ'); auto. eapply disj_closed; eauto. eapply disj_nobv; eauto.
  split. exact Hst'. split. exact H3.
  split. eapply kill_sep_subL; [apply H2 | ]. apply kill_sep_orL; auto. eapply kill_sep_dprime_closed; eauto. eapply ll_closed; eauto.
  eapply Subq_trans; [apply H2 | ]. apply Subq_or_lub. apply Subq_or_l. eapply Subq_trans; [apply Hll' | ].
  apply Subq_or_lub. eapply Subq_trans; [apply H0 | apply Subq_or_l]. apply Subq_or_r.
Qed.

(* ===== D14 ===== *)

Lemma qual_lift : forall Σ φ ϰ L Σ' φ' ϰ' (X d' Lt' : qual) b,
  envUpdate Σ φ ϰ L Σ' φ' ϰ' -> closed_Qual 0 0 (length Σ) φ↑ -> X ⊑↑ (φ ⊔ {♦}) -> kill_sep L X -> closed_Qual b 0 (length Σ) X↑ ->
  d' ⊑↑ φ' -> (d' = ∅ \/ d' = &!(length Σ)) -> kill_sep Lt' d' -> Lt' ⊑↑ (L ⊔ &!(length Σ)) ->
  (X ⋓ d') ⊑↑ (φ' ⊔ {♦}) /\ kill_sep Lt' (X ⋓ d').
Proof.
  intros. split.
  - eapply Subq_trans. apply qqplus_sub_or. apply Subq_or_lub. eapply envUpdate_sub; eauto. apply sub_fresh_or; auto.
  - eapply kill_sep_sub. apply qqplus_sub_or. apply kill_sep_or; auto. eapply ks_step; eauto.
Qed.

Lemma closed_lift : forall b n n' (X d' : qual), closed_Qual b 0 n X↑ -> n <= n' -> closed_Qual 0 0 n' d'↑ -> closed_Qual b 0 n' (X ⋓ d')↑.
Proof. intros. apply closed_qqplus. clmono. clmono. Qed.

Ltac get_wfs Hp := let H := fresh "Hws'" in
  pose proof Hp as H; destruct H as (? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & _ & H & _ & _).

Lemma open_ty_fresh_irrel : forall T2 T1 (d1 : qual), not_free 0 T2 -> ((♦∈ d1) -> not_free 1 T2) ->
  (T2 <~ᵀ TUnit ~ ∅ ; T1 ~ (qnofresh d1)) = (T2 <~ᵀ TUnit ~ ∅ ; T1 ~ d1).
Proof.
  intros. destruct (qfresh d1) eqn:E.
  - assert (Hf : ♦∈ d1) by (apply Is_true_eq_left; exact E).
    unfold open_ty. rewrite (not_free_open T2 0 TUnit ∅); auto. rewrite !(not_free_open T2 1); auto. all: apply H0; exact I.
  - rewrite qnofresh_id; auto. intro Hf. apply Is_true_eq_true in Hf. assert (qfresh d1 = true) by exact Hf. congruence.
Qed.

Lemma ovl_fresh_in : forall (A B : qual), ♦∈ (A ⋒ B).
Proof. intros. qcrush. Qed.

Lemma ovl_sub_l : forall (A B : qual), (A ⋒ B) ⊑↑ (A ⊔ {♦}).
Proof. intros. qcrush. Qed.

Lemma open_ty_qqplus_irrel : forall T2 T1 (d1 d' : qual), not_free 0 T2 -> ((♦∈ d1) -> not_free 1 T2) ->
  (T2 <~ᵀ TUnit ~ ∅ ; T1 ~ (d1 ⋓ d')) = (T2 <~ᵀ TUnit ~ ∅ ; T1 ~ d1).
Proof.
  intros. destruct (qfresh d1) eqn:E.
  - assert (Hf : ♦∈ d1) by (apply Is_true_eq_left; exact E).
    unfold open_ty. rewrite (not_free_open T2 0 TUnit ∅); auto. rewrite !(not_free_open T2 1); auto. all: apply H0; exact I.
  - rewrite qqplus_nofresh; auto. intro Hf. apply Is_true_eq_true in Hf. assert (qfresh d1 = true) by exact Hf. congruence.
Qed.

Lemma ovl_sub_r : forall (A B : qual), (A ⋒ B) ⊑↑ (B ⊔ {♦}).
Proof. intros. qcrush. Qed.

Lemma kill_sep_fromphi : forall (ϰ φ d : qual), kill_sep ϰ φ -> d ⊑↑ (φ ⊔ {♦}) -> kill_sep ϰ d.
Proof. intros. qcrush. Qed.

Lemma loc_sub_fresh_qqplus : forall n, (&!n) ⊑↑ ({♦} ⋓ &!n).
Proof. intros. qcrush. Qed.

Lemma loc_sub_of_mem : forall (φ : qual) l, qlocs φ l = true -> (&!l) ⊑↑ φ.
Proof. intros. qcrush. Qed.

Lemma closed_ty_TRef_inv : forall b f l q T, closed_ty b f l (TRef q T) -> closed_Qual b f l q↑ /\ closed_ty b f l T.
Proof. intros. inversion H; subst; auto. Qed.

Lemma closed_ty_cons : forall b f T x (Σ : senv), closed_ty b f (length Σ) T -> closed_ty b f (length (x :: Σ)) T.
Proof. intros. eapply closed_ty_mono; eauto; simpl; lia. Qed.
Lemma closed_Qual_cons : forall b f q x (Σ : senv), closed_Qual b f (length Σ) q↑ -> closed_Qual b f (length (x :: Σ)) q↑.
Proof. intros. eapply closed_Qual_mono; eauto; simpl; lia. Qed.
Lemma closed_tm_cons : forall b f t x (Σ : senv), closed_tm b f (length Σ) t -> closed_tm b f (length (x :: Σ)) t.
Proof. intros. eapply closed_tm_mono; eauto; simpl; lia. Qed.
Lemma closed_loc_cons : forall x (Σ : senv), closed_Qual 0 0 (length (x :: Σ)) (&!(length Σ))↑.
Proof. intros. apply closed_Qual_loc. simpl. lia. Qed.
Lemma closed_tloc_cons : forall x (Σ : senv), closed_tm 0 0 (length (x :: Σ)) (tloc (length Σ) 0).
Proof. intros. constructor. simpl. lia. Qed.

Lemma lt_len_cons : forall {A} (x : A) (l : list A), length l < length (x :: l).
Proof. intros. simpl. lia. Qed.

Lemma main_lemma : forall Γ φ Σ t T d, has_type Γ φ Σ t T d -> Γ = [] -> wf_senv Σ -> wf_step t ->
  value t \/ (forall ϰ σ, CtxOK [] φ Σ ϰ σ -> wf_store σ -> exists t' σ', step t σ t' σ' /\ preserve' Σ ϰ φ t t' T d σ').
Proof.
  induction 1; intros HG Hwf Hws; subst; simpl in Hws; try (left; constructor; fail).
  - (* t_tapp *)
    right. intros ϰ σ Hc Hst.
    pose proof (has_type_closed _ _ _ _ _ _ H) as Hcl. destruct Hcl as (Hφc & Htc & HTc & Hdfc & Hdfφ). simpl in *.
    apply closed_ty_TAll_inv in HTc as (Hcd1 & Hcd2 & HcT1 & HcT2).
    pose proof (has_type_kill_sep _ _ _ _ _ _ H) as Hkdf.
    assert (HX : (d2 <~ᵈ df ; d1) ⊑↑ (φ ⊔ {♦})). { eapply Subq_trans. apply openq_sub. repeat apply Subq_or_lub; auto. apply sub_fresh_or; auto. }
    assert (HXk : kill_sep (local_locs t) (d2 <~ᵈ df ; d1)) by (apply kill_sep_openq; auto).
    assert (HXc : closed_Qual 0 0 (length Σ) (d2 <~ᵈ df ; d1)↑) by (apply closed_openq; auto).
    destruct (IHhas_type eq_refl Hwf Hws) as [Hv | Hstep].
    + pose proof (has_type_vtp _ _ _ _ _ _ H eq_refl Hv (value_ll _ Hv Hws) ∅ (kill_sep_empty _)) as Hvt.
      inversion Hv; subst; inversion Hvt; subst. simpl in Hws.
      eexists _, σ. split. constructor.
      assert (Hll : local_locs (t0 <~ᵗ ttabs t0; tunit) = ∅) by (unfold open_tm; rewrite !local_locs_open; simpl; auto).
      exists Σ, q_empty, φ, ϰ.
      split. apply extends_2D_refl.
      split. apply env_phi; auto. apply extends_2D_refl.
      split. apply empty_sub.
      split. auto. split. auto. split. constructor.
      split. rewrite qqplus_empty. eapply ttapp_core; eauto. intros. auto.
      split. auto.
      split. apply ll_empty_wf_step; auto.
      split. apply kill_sep_rempty.
      rewrite Hll. apply empty_sub.
    + destruct (Hstep ϰ σ Hc Hst) as [t' [σ' [Hs Hp]]]. get_wfs Hp.
      exists (ttapp t'), σ'. split. constructor; auto.
      eapply (preserve_lift _ _ _ _ _ _ _ _ _ _ _ _ Hp); [ apply Subq_refl | constructor; auto | simpl; apply Subq_or_r | simpl; auto | ].
      intros Σ' d' φ' ϰ' Hext Henv Hd' Hwf' Hdc Hdcl Hdbv Ht' Hks' Hll' Hc'.
      pose proof (envUpdate_len _ _ _ _ _ _ _ Henv) as Hlen. pose proof (envUpdate_closed _ _ _ _ _ _ _ Henv Hφc) as Hφ'c.
      destruct (qual_lift _ _ _ _ _ _ _ _ _ (local_locs t') _ Henv Hφc HX HXk HXc Hd' Hdc Hks' Hll') as [Hq1 Hq2].
      eapply t_sub_qual.
      * eapply t_tapp with (df := df ⋓ d'); eauto; try clmono.
        -- eapply envUpdate_sub; eauto. eapply kill_sep_sub; [apply openq_empty_sub | auto].
        -- eapply envUpdate_sub'; eauto.
        -- eapply ks_step; eauto.
        -- eapply ks_step; eauto.
      * apply openq_qqplus_df; auto.
      * eapply closed_lift; eauto.
      * auto.
      * simpl. auto.
  - (* t_tapp_fresh *)
    rewrite !q_trans_tenv_nil in *.
    right. intros ϰ σ Hc Hst.
    pose proof (has_type_closed _ _ _ _ _ _ H) as Hcl. destruct Hcl as (Hφc & Htc & HTc & Hdfc & Hdfφ). simpl in *.
    apply closed_ty_TAll_inv in HTc as (Hcd1x & Hcd2 & HcT1 & HcT2).
    pose proof (has_type_kill_sep _ _ _ _ _ _ H) as Hkdf.
    assert (HX : (d2 <~ᵈ df ; d1) ⊑↑ (φ ⊔ {♦})). { eapply Subq_trans. apply openq_sub. repeat apply Subq_or_lub; auto. }
    assert (HXk : kill_sep (local_locs t) (d2 <~ᵈ df ; d1)) by (apply kill_sep_openq; auto).
    assert (HXc : closed_Qual 0 0 (length Σ) (d2 <~ᵈ df ; d1)↑) by (apply closed_openq; auto).
    destruct (IHhas_type eq_refl Hwf Hws) as [Hv | Hstep].
    + pose proof (has_type_vtp _ _ _ _ _ _ H eq_refl Hv (value_ll _ Hv Hws) ∅ (kill_sep_empty _)) as Hvt.
      inversion Hv; subst; inversion Hvt; subst. simpl in Hws.
      eexists _, σ. split. constructor.
      assert (Hll : local_locs (t0 <~ᵗ ttabs t0; tunit) = ∅) by (unfold open_tm; rewrite !local_locs_open; simpl; auto).
      exists Σ, q_empty, φ, ϰ.
      split. apply extends_2D_refl.
      split. apply env_phi; auto. apply extends_2D_refl.
      split. apply empty_sub.
      split. auto. split. auto. split. constructor.
      assert (Hcore : has_type [] φ Σ (t0 <~ᵗ ttabs t0; tunit) (T2 <~ᵀ TUnit ~ ∅ ; T1 ~ (qnofresh d1)) (d2 <~ᵈ df ; (qnofresh d1))). {
        eapply ttapp_core with (dv := qnofresh d1); eauto.
        all: try (apply closed_qnofresh; auto; fail).
        all: try (apply qnofresh_nofresh; fail).
        all: try (intros Hn; exfalso; apply Hn; apply ovl_fresh_in; fail).
        all: try (intros l Hl1 Hl2; rewrite ovl_locs; rewrite Hl1; unfold qnofresh in Hl2; simpl in Hl2; rewrite Hl2; auto; fail).
        all: eapply nofresh_sub; [eapply Subq_trans; [apply qnofresh_sub | eauto] | apply qnofresh_nofresh]. }
      split. rewrite qqplus_empty. rewrite <- open_ty_fresh_irrel; auto. eapply t_sub_qual; [apply Hcore | apply openq_mono; auto; apply qnofresh_sub | auto | auto | rewrite Hll; apply kill_sep_empty].
      split. auto.
      split. apply ll_empty_wf_step; auto.
      split. apply kill_sep_rempty.
      rewrite Hll. apply empty_sub.
    + destruct (Hstep ϰ σ Hc Hst) as [t' [σ' [Hs Hp]]]. get_wfs Hp.
      exists (ttapp t'), σ'. split. constructor; auto.
      eapply (preserve_lift _ _ _ _ _ _ _ _ _ _ _ _ Hp); [ apply Subq_refl | constructor; auto | simpl; apply Subq_or_r | simpl; auto | ].
      intros Σ' d' φ' ϰ' Hext Henv Hd' Hwf' Hdc Hdcl Hdbv Ht' Hks' Hll' Hc'.
      pose proof (envUpdate_len _ _ _ _ _ _ _ Henv) as Hlen. pose proof (envUpdate_closed _ _ _ _ _ _ _ Henv Hφc) as Hφ'c.
      destruct (qual_lift _ _ _ _ _ _ _ _ _ (local_locs t') _ Henv Hφc HX HXk HXc Hd' Hdc Hks' Hll') as [Hq1 Hq2].
      assert (Hcd1 : closed_Qual 0 0 (length Σ) d1↑) by auto.
      rewrite <- (ovl_qqplus_l df d1 d' 0 0 (length Σ)) in Ht'; auto.
      assert (Hov : (d1 ⋒ (df ⋓ d')) = (d1 ⋒ df)) by (eapply ovl_qqplus_r; eauto).
      eapply t_sub_qual.
      * eapply t_tapp_fresh with (df := df ⋓ d'); rewrite ?q_trans_tenv_nil; eauto; try clmono.
        -- eapply envUpdate_sub; eauto.
        -- eapply envUpdate_sub; eauto. eapply kill_sep_sub; [apply openq_empty_sub | auto].
        -- rewrite Hov. eapply envUpdate_sub; eauto.
        -- eapply ks_step; eauto.
        -- eapply ks_step; eauto.
        -- rewrite Hov. eapply ks_step; eauto. eapply closed_Qual_sub. apply ovl_sub_l. apply closed_Qual_or; eauto.
      * apply openq_qqplus_df; auto.
      * eapply closed_lift; eauto.
      * auto.
      * simpl. auto.
  - simpl in H. discriminate.
  - (* t_app *)
    right. intros ϰ σ Hc Hst. destruct Hws as (Hws1 & Hws2 & Hws3).
    pose proof (has_type_closed _ _ _ _ _ _ H) as Hcl1. destruct Hcl1 as (Hφc & Ht1c & HTc & Hdfc & Hdfφ). simpl in *.
    apply closed_ty_TFun_inv in HTc as (Hcd1 & Hcd2 & HcT1 & HcT2).
    pose proof (has_type_closed _ _ _ _ _ _ H0) as Hcl2. destruct Hcl2 as (_ & Ht2c & _ & _ & Hd1φd). simpl in *.
    pose proof (has_type_kill_sep _ _ _ _ _ _ H) as Hkdf. pose proof (has_type_kill_sep _ _ _ _ _ _ H0) as Hkd1.
    pose proof H6 as H6'. apply kill_sep_orL_inv in H6' as [Hk21 Hk22].
    assert (Hd1φ : d1 ⊑↑ (φ ⊔ {♦})) by (eapply Subq_trans; [apply Hd1φd | apply Subq_or_mono; auto; apply qdiff_sub]).
    assert (HX : (d2 <~ᵈ df ; d1) ⊑↑ (φ ⊔ {♦})). { eapply Subq_trans. apply openq_sub. repeat apply Subq_or_lub; auto. }
    assert (HXc : closed_Qual 0 0 (length Σ) (d2 <~ᵈ df ; d1)↑) by (apply closed_openq; auto).
    assert (Hkd1' : kill_sep (local_locs t1) d1) by (eapply kill_sep_of_phid; eauto).
    assert (HXk : kill_sep (local_locs t1 ⊔ local_locs t2) (d2 <~ᵈ df ; d1)) by (apply kill_sep_openq; auto).
    pose proof HXk as HXk'. apply kill_sep_orL_inv in HXk' as [HXk1 HXk2].
    destruct (IHhas_type1 eq_refl Hwf Hws1) as [Hv1 | Hstep1].
    + (* t1 value *)
      assert (Hll1 : local_locs t1 = ∅) by (apply value_ll; auto).
      rewrite Hll1, qdiff_empty in H0, IHhas_type2, Hd1φd.
      destruct (IHhas_type2 eq_refl Hwf Hws2) as [Hv2 | Hstep2].
      * (* beta *)
        assert (Hll2 : local_locs t2 = ∅) by (apply value_ll; auto).
        pose proof (has_type_vtp _ _ _ _ _ _ H eq_refl Hv1 Hll1 ∅ (kill_sep_empty _)) as Hvt.
        inversion Hv1; subst; inversion Hvt; subst. simpl in Hws1.
        eexists _, σ. split. constructor; auto.
        assert (Hll : local_locs (t <~ᵗ tabs t; t2) = ∅) by (unfold open_tm; rewrite !local_locs_open; simpl; auto).
        exists Σ, q_empty, φ, ϰ.
        split. apply extends_2D_refl.
        split. apply env_phi; auto. apply extends_2D_refl.
        split. apply empty_sub.
        split. auto. split. auto. split. constructor.
        split. rewrite qqplus_empty. eapply beta_core; eauto; intros; auto. eapply nofresh_sub; eauto.
        split. auto.
        split. apply ll_empty_wf_step; auto.
        split. apply kill_sep_rempty.
        rewrite Hll. apply empty_sub.
      * (* t2 steps *)
        destruct (Hstep2 ϰ σ Hc Hst) as [t2' [σ' [Hs Hp]]]. get_wfs Hp.
        exists (tapp t1 t2'), σ'. split. apply step_c_app_r; auto.
        eapply (preserve_lift _ _ _ _ _ _ _ _ _ _ _ _ Hp); [ simpl; apply Subq_or_r | constructor; auto | simpl; rewrite Hll1; apply Subq_or_lub; [apply empty_sub | apply Subq_or_r] | simpl; auto | ].
        intros Σ' d' φ' ϰ' Hext Henv Hd' Hwf' Hdc Hdcl Hdbv Ht' Hks' Hll' Hc'.
        pose proof (envUpdate_len _ _ _ _ _ _ _ Henv) as Hlen. pose proof (envUpdate_closed _ _ _ _ _ _ _ Henv Hφc) as Hφ'c.
        destruct (qual_lift _ _ _ _ _ _ _ _ _ (local_locs t1 ⊔ local_locs t2') _ Henv Hφc HX HXk2 HXc Hd' Hdc) as [Hq1 Hq2].
        { rewrite Hll1. apply kill_sep_orL; auto. }
        { rewrite Hll1. apply Subq_or_lub; [apply empty_sub | exact Hll']. }
        rewrite qqplus_nofresh in Ht'; auto.
        eapply t_sub_qual with (Y := d2 <~ᵈ df ; d1).
        -- eapply t_app with (φd := qdiff φ' (local_locs t1)) (T1 := T1) (d1 := d1) (df := df); eauto.
           ++ eapply value_env; eauto. eapply envUpdate_sub; eauto.
           ++ rewrite Hll1, qdiff_empty. exact Ht'.
           ++ eapply envUpdate_sub; eauto. eapply kill_sep_sub; [apply openq_empty_sub | auto].
           ++ eapply (ks_step (local_locs t2)); eauto.
           ++ rewrite Hll1. apply kill_sep_orL; auto. eapply (ks_step (local_locs t2)); eauto.
        -- apply qqplus_sub_l.
        -- eapply closed_lift; eauto.
        -- auto.
        -- simpl. auto.
    + (* t1 steps *)
      destruct (Hstep1 ϰ σ Hc Hst) as [t1' [σ' [Hs Hp]]]. get_wfs Hp.
      assert (Hll2 : local_locs t2 = ∅) by (destruct Hws3 as [Hv1 | ]; auto; exfalso; eapply value_no_step; eauto).
      exists (tapp t1' t2), σ'. split. apply step_c_app_l; auto.
      eapply (preserve_lift _ _ _ _ _ _ _ _ _ _ _ _ Hp); [ simpl; apply Subq_or_l | constructor; auto | simpl; rewrite Hll2; apply Subq_or_lub; [apply Subq_or_r | apply empty_sub] | simpl; auto | ].
      intros Σ' d' φ' ϰ' Hext Henv Hd' Hwf' Hdc Hdcl Hdbv Ht' Hks' Hll' Hc'.
      pose proof (envUpdate_len _ _ _ _ _ _ _ Henv) as Hlen. pose proof (envUpdate_closed _ _ _ _ _ _ _ Henv Hφc) as Hφ'c.
      destruct (qual_lift _ _ _ _ _ _ _ _ _ (local_locs t1' ⊔ local_locs t2) _ Henv Hφc HX HXk1 HXc Hd' Hdc) as [Hq1 Hq2].
      { rewrite Hll2. apply kill_sep_orL; auto. }
      { rewrite Hll2. apply Subq_or_lub; [exact Hll' | apply empty_sub]. }
      eapply t_sub_qual with (Y := d2 <~ᵈ (df ⋓ d') ; d1).
      * eapply t_app with (df := df ⋓ d') (φd := qdiff φ' (local_locs t1')) (T1 := T1) (d1 := d1); eauto.
        -- eapply has_type_env; eauto. eapply envUpdate_qdiff; eauto. apply local_locs_shape. apply closed_Qual_qdiff; auto.
        -- eapply envUpdate_sub; eauto. eapply kill_sep_sub; [apply openq_empty_sub | auto].
        -- rewrite Hll2. auto.
        -- rewrite Hll2. apply kill_sep_orL; auto. eapply (ks_step (local_locs t1)); eauto.
      * apply openq_qqplus_df; auto.
      * eapply closed_lift; eauto.
      * auto.
      * simpl. auto.
  - (* t_app_fresh *)
    rewrite !q_trans_tenv_nil in *.
    right. intros ϰ σ Hc Hst. destruct Hws as (Hws1 & Hws2 & Hws3).
    pose proof (has_type_closed _ _ _ _ _ _ H) as Hcl1. destruct Hcl1 as (Hφc & Ht1c & HTc & Hdfc & Hdfφ). simpl in *.
    apply closed_ty_TFun_inv in HTc as (Hcd1x & Hcd2 & HcT1 & HcT2).
    pose proof (has_type_closed _ _ _ _ _ _ H0) as Hcl2. destruct Hcl2 as (_ & Ht2c & _ & Hcd1 & Hd1φd). simpl in *.
    pose proof (has_type_kill_sep _ _ _ _ _ _ H) as Hkdf. pose proof (has_type_kill_sep _ _ _ _ _ _ H0) as Hkd1.
    pose proof H7 as H7'. apply kill_sep_orL_inv in H7' as [Hk21 Hk22].
    assert (Hd1φ : d1 ⊑↑ (φ ⊔ {♦})) by (eapply Subq_trans; [apply Hd1φd | apply Subq_or_mono; auto; apply qdiff_sub]).
    assert (HX : (d2 <~ᵈ df ; d1) ⊑↑ (φ ⊔ {♦})). { eapply Subq_trans. apply openq_sub. repeat apply Subq_or_lub; auto. }
    assert (HXc : closed_Qual 0 0 (length Σ) (d2 <~ᵈ df ; d1)↑) by (apply closed_openq; auto).
    assert (Hkd1' : kill_sep (local_locs t1) d1) by (eapply kill_sep_of_phid; eauto).
    assert (HXk : kill_sep (local_locs t1 ⊔ local_locs t2) (d2 <~ᵈ df ; d1)) by (apply kill_sep_openq; auto).
    pose proof HXk as HXk'. apply kill_sep_orL_inv in HXk' as [HXk1 HXk2].
    assert (Hovc : closed_Qual 0 0 (length Σ) (d1 ⋒ df)↑) by (eapply closed_Qual_sub; [apply ovl_sub_l | apply closed_Qual_or; auto]).
    destruct (IHhas_type1 eq_refl Hwf Hws1) as [Hv1 | Hstep1].
    + (* t1 value *)
      assert (Hll1 : local_locs t1 = ∅) by (apply value_ll; auto).
      rewrite Hll1, qdiff_empty in H0, IHhas_type2, Hd1φd.
      destruct (IHhas_type2 eq_refl Hwf Hws2) as [Hv2 | Hstep2].
      * (* beta *)
        assert (Hll2 : local_locs t2 = ∅) by (apply value_ll; auto).
        pose proof (has_type_vtp _ _ _ _ _ _ H eq_refl Hv1 Hll1 ∅ (kill_sep_empty _)) as Hvt.
        inversion Hv1; subst; inversion Hvt; subst. simpl in Hws1.
        eexists _, σ. split. constructor; auto.
        assert (Hll : local_locs (t <~ᵗ tabs t; t2) = ∅) by (unfold open_tm; rewrite !local_locs_open; simpl; auto).
        assert (Hcore : has_type [] φ Σ (t <~ᵗ tabs t; t2) (T2 <~ᵀ TUnit ~ ∅ ; T1 ~ (qnofresh d1)) (d2 <~ᵈ df ; (qnofresh d1))). {
          eapply beta_core with (dv := qnofresh d1); eauto.
          all: try (apply value_drop_fresh; auto; fail).
          all: try (apply qnofresh_nofresh; fail).
          all: try (intros Hn; exfalso; apply Hn; apply ovl_fresh_in; fail).
          all: try (intros l Hl1 Hl2; rewrite ovl_locs; rewrite Hl1; unfold qnofresh in Hl2; simpl in Hl2; rewrite Hl2; auto; fail).
          all: eapply nofresh_sub; [eapply Subq_trans; [apply qnofresh_sub | eauto] | apply qnofresh_nofresh]. }
        exists Σ, q_empty, φ, ϰ.
        split. apply extends_2D_refl.
        split. apply env_phi; auto. apply extends_2D_refl.
        split. apply empty_sub.
        split. auto. split. auto. split. constructor.
        split. rewrite qqplus_empty. rewrite <- open_ty_fresh_irrel; auto. eapply t_sub_qual; [apply Hcore | apply openq_mono; auto; apply qnofresh_sub | auto | auto | rewrite Hll; apply kill_sep_empty].
        split. auto.
        split. apply ll_empty_wf_step; auto.
        split. apply kill_sep_rempty.
        rewrite Hll. apply empty_sub.
      * (* t2 steps *)
        destruct (Hstep2 ϰ σ Hc Hst) as [t2' [σ' [Hs Hp]]]. get_wfs Hp.
        exists (tapp t1 t2'), σ'. split. apply step_c_app_r; auto.
        eapply (preserve_lift _ _ _ _ _ _ _ _ _ _ _ _ Hp); [ simpl; apply Subq_or_r | constructor; auto | simpl; rewrite Hll1; apply Subq_or_lub; [apply empty_sub | apply Subq_or_r] | simpl; auto | ].
        intros Σ' d' φ' ϰ' Hext Henv Hd' Hwf' Hdc Hdcl Hdbv Ht' Hks' Hll' Hc'.
        pose proof (envUpdate_len _ _ _ _ _ _ _ Henv) as Hlen. pose proof (envUpdate_closed _ _ _ _ _ _ _ Henv Hφc) as Hφ'c.
        destruct (qual_lift _ _ _ _ _ _ _ _ _ (local_locs t1 ⊔ local_locs t2') _ Henv Hφc HX HXk2 HXc Hd' Hdc) as [Hq1 Hq2].
        { rewrite Hll1. apply kill_sep_orL; auto. }
        { rewrite Hll1. apply Subq_or_lub; [apply empty_sub | exact Hll']. }
        rewrite <- (open_ty_qqplus_irrel T2 T1 d1 d'); auto.
        eapply t_sub_qual with (Y := d2 <~ᵈ df ; (d1 ⋓ d')).
        -- eapply t_app_fresh with (φd := qdiff φ' (local_locs t1)) (T1 := T1) (d1 := d1 ⋓ d') (df := df); rewrite ?q_trans_tenv_nil; eauto.
           ++ rewrite (ovl_qqplus_r d1 df d' 0 0 (length Σ)); auto. eapply value_env; eauto. eapply envUpdate_sub; eauto.
           ++ rewrite Hll1, qdiff_empty. exact Ht'.
           ++ intros Hf. apply H1. apply qqplus_fresh_iff in Hf. auto.
           ++ eapply envUpdate_sub; eauto. eapply kill_sep_sub; [apply openq_empty_sub | auto].
           ++ rewrite (ovl_qqplus_l d1 df d' 0 0 (length Σ)); auto. eapply envUpdate_sub; eauto.
              eapply kill_sep_sub; [apply ovl_sub_r | apply kill_sep_or; auto].
           ++ eapply (ks_step (local_locs t2)); eauto.
           ++ rewrite Hll1. apply kill_sep_orL; auto. eapply (ks_step (local_locs t2)); eauto.
           ++ rewrite Hll1. apply kill_sep_empty.
        -- apply openq_qqplus_d1.
        -- eapply closed_lift; eauto.
        -- auto.
        -- simpl. auto.
    + (* t1 steps *)
      destruct (Hstep1 ϰ σ Hc Hst) as [t1' [σ' [Hs Hp]]]. get_wfs Hp.
      assert (Hll2 : local_locs t2 = ∅) by (destruct Hws3 as [Hv1 | ]; auto; exfalso; eapply value_no_step; eauto).
      exists (tapp t1' t2), σ'. split. apply step_c_app_l; auto.
      eapply (preserve_lift _ _ _ _ _ _ _ _ _ _ _ _ Hp); [ simpl; apply Subq_or_l | constructor; auto | simpl; rewrite Hll2; apply Subq_or_lub; [apply Subq_or_r | apply empty_sub] | simpl; auto | ].
      intros Σ' d' φ' ϰ' Hext Henv Hd' Hwf' Hdc Hdcl Hdbv Ht' Hks' Hll' Hc'.
      pose proof (envUpdate_len _ _ _ _ _ _ _ Henv) as Hlen. pose proof (envUpdate_closed _ _ _ _ _ _ _ Henv Hφc) as Hφ'c.
      destruct (qual_lift _ _ _ _ _ _ _ _ _ (local_locs t1' ⊔ local_locs t2) _ Henv Hφc HX HXk1 HXc Hd' Hdc) as [Hq1 Hq2].
      { rewrite Hll2. apply kill_sep_orL; auto. }
      { rewrite Hll2. apply Subq_or_lub; [exact Hll' | apply empty_sub]. }
      rewrite <- (ovl_qqplus_l df d1 d' 0 0 (length Σ)) in Ht'; auto.
      assert (Hov : (d1 ⋒ (df ⋓ d')) = (d1 ⋒ df)) by (eapply ovl_qqplus_r; eauto).
      eapply t_sub_qual with (Y := d2 <~ᵈ (df ⋓ d') ; d1).
      * eapply t_app_fresh with (df := df ⋓ d') (φd := qdiff φ' (local_locs t1')) (T1 := T1) (d1 := d1); rewrite ?q_trans_tenv_nil; eauto.
        -- eapply has_type_env; eauto. eapply envUpdate_qdiff; eauto. apply local_locs_shape. apply closed_Qual_qdiff; auto.
        -- eapply envUpdate_sub; eauto. eapply kill_sep_sub; [apply openq_empty_sub | auto].
        -- rewrite Hov. eapply envUpdate_sub; eauto.
        -- rewrite Hll2. auto.
        -- rewrite Hll2. apply kill_sep_orL; auto. eapply (ks_step (local_locs t1)); eauto.
        -- rewrite Hov. eapply (ks_step (local_locs t1)); eauto.
      * apply openq_qqplus_df; auto.
      * eapply closed_lift; eauto.
      * auto.
      * simpl. auto.
  - (* t_ref *)
    right. intros ϰ σ Hc Hst.
    pose proof (has_type_closed _ _ _ _ _ _ H) as Hcl. destruct Hcl as (Hφc & Htc & HTc & Hd1c & Hd1φ). simpl in *.
    pose proof (ctxok_len _ _ _ _ _ Hc) as Hlenσ. pose proof (ctxok_ks _ _ _ _ _ Hc) as Hks.
    destruct (IHhas_type eq_refl Hwf Hws) as [Hv | Hstep].
    + assert (Hll : local_locs t = ∅) by (apply value_ll; auto).
      assert (Hk1 : kill_sep ϰ d1) by (eapply kill_sep_fromphi; eauto).
      exists (tloc (length σ) 0), (Some [t] :: σ). split. apply step_ref; auto.
      rewrite Hlenσ.
      exists ([(T, d1)] :: Σ), (&!(length Σ)), (φ ⊔ &!(length Σ)), ϰ.
      assert (Hφ'c : closed_Qual 0 0 (length ([(T, d1)] :: Σ)) (φ ⊔ &!(length Σ))↑).
      { simpl. apply closed_Qual_or. clmono. apply (closed_Qual_loc 0 0 (S (length Σ)) (length Σ)). lia. }
      split. apply extends_2D_cons.
      split. apply env_fresh. auto.
      split. apply Subq_or_r.
      split. apply wf_senv_fresh; auto.
      split. apply ctxok_fresh; auto. intros Hq. eapply vtp_mono. eapply has_type_vtp; eauto. apply extends_2D_cons.
        intros l Hl. apply (Subq_locs _ _ l Hq). auto. auto.
      split. eapply disj_loc; eauto.
      split. { eapply t_sub_qual with (Y := &!(length Σ)).
        * eapply t_loc; auto. all: try (simpl; rewrite Nat.eqb_refl; simpl; auto; fail). all: try (simpl; clmono). all: try apply Subq_or_r.
        * apply loc_sub_fresh_qqplus.
        * apply closed_qqplus. auto. apply (closed_Qual_loc 0 0 (length ([(T, d1)] :: Σ)) (length Σ)). simpl. apply le_n.
        * eapply Subq_trans. apply qqplus_sub_or. apply Subq_or_lub. auto. eapply Subq_trans; [ | apply Subq_or_l]. apply Subq_or_r.
        * simpl. auto. }
      split. apply wf_store_fresh; auto.
      split. simpl. auto.
      split. simpl. auto.
      simpl. apply empty_sub.
    + destruct (Hstep ϰ σ Hc Hst) as [t' [σ' [Hs Hp]]]. get_wfs Hp.
      exists (tref t'), σ'. split. constructor; auto.
      eapply (preserve_lift _ _ _ _ _ _ _ _ _ _ _ _ Hp); [ apply Subq_refl | constructor; auto | simpl; apply Subq_or_r | simpl; auto | ].
      intros Σ' d' φ' ϰ' Hext Henv Hd' Hwf' Hdc Hdcl Hdbv Ht' Hks' Hll' Hc'.
      pose proof (envUpdate_len _ _ _ _ _ _ _ Henv) as Hlen. pose proof (envUpdate_closed _ _ _ _ _ _ _ Henv Hφc) as Hφ'c.
      rewrite qqplus_nofresh in Ht'; auto.
      eapply t_sub_qual with (Y := {♦}).
      * eapply t_ref; eauto. clmono.
      * apply qqplus_sub_l.
      * apply closed_qqplus; auto.
      * try (eapply Subq_trans; [apply qqplus_sub_or | ]). apply Subq_or_lub; [apply Subq_or_r | apply sub_fresh_or; auto].
      * simpl. try (eapply kill_sep_sub; [apply qqplus_sub_or | ]). apply kill_sep_or; auto.
  - (* t_refat *)
    right. intros ϰ σ Hc Hst. destruct Hws as (Hws1 & Hws2 & Hws3).
    pose proof (has_type_closed _ _ _ _ _ _ H1) as Hcl2. destruct Hcl2 as (Hφc & Ht2c & HT2c & Hd2c & Hd2φ). simpl in *.
    pose proof (has_type_closed _ _ _ _ _ _ H) as Hcl1. destruct Hcl1 as (_ & Ht1c & HTc & Hdq & Hdφd). simpl in *.
    pose proof (has_type_kill_sep _ _ _ _ _ _ H1) as Hkd2.
    pose proof (ctxok_ks _ _ _ _ _ Hc) as Hks.
    destruct (IHhas_type2 eq_refl Hwf Hws2) as [Hv2 | Hstep2].
    + (* t2 value *)
      assert (Hll2 : local_locs t2 = ∅) by (apply value_ll; auto).
      rewrite Hll2, qdiff_empty in H, IHhas_type1, Hdφd.
      destruct (IHhas_type1 eq_refl Hwf Hws1) as [Hv1 | Hstep1].
      * (* allocate inside an existing arena *)
        assert (Hll1 : local_locs t1 = ∅) by (apply value_ll; auto).
        pose proof (has_type_vtp _ _ _ _ _ _ H1 eq_refl Hv2 Hll2 ∅ (kill_sep_empty _)) as Hvt.
        inversion Hv2; subst; inversion Hvt; subst.
        match goal with Hx : sindexr l o Σ = Some _ |- _ => rename Hx into Hsx end.
        match goal with Hx : l ∈ₗ φ |- _ => rename Hx into Hlφ end.
        match goal with Hx : qstp [] Σ (&!l) d2 |- _ => rename Hx into Hql end.
        apply sindexr_indexr in Hsx as [cty [Hcty Hocty]].
        assert (Hlφ' : qlocs φ l = true) by auto.
        destruct (ctxok_cell _ _ _ _ _ _ _ Hc Hlφ' Hcty) as [ctm [Hσl [Hlc _]]].
        exists (tloc l (length ctm)), (cinsert σ l t1). split. apply step_refat; auto.
        assert (Hlt : l < length Σ) by (eapply indexr_some_lt; eauto).
        assert (Hext : update Σ l ((T, d) :: cty) ⊇₂ Σ) by (apply update_extends; auto).
        assert (Hlen' : length (update Σ l ((T, d) :: cty)) = length Σ) by apply update_length.
        assert (Hk1 : kill_sep ϰ d) by (eapply kill_sep_fromphi; eauto).
        exists (update Σ l ((T, d) :: cty)), q_empty, φ, ϰ.
        split. auto.
        split. apply env_phi; auto.
        split. apply empty_sub.
        split. apply wf_senv_insert; auto.
        split. eapply ctxok_insert; eauto. intros. eapply vtp_mono. eapply has_type_vtp; eauto. auto.
          intros. apply (Subq_locs _ _ l0 H2). auto. auto.
        split. constructor.
        split. { rewrite qqplus_empty. eapply t_sub_qual with (Y := &!l).
          - eapply t_loc; try rewrite Hlen'; simpl; auto.
            all: try (eapply indexr_sindexr; [apply indexr_update_eq; auto | rewrite indexr_cons_eq; rewrite <- Hlc; rewrite Nat.eqb_refl; auto]; fail).
            all: try (apply loc_sub_of_mem; auto; fail).
            all: rewrite ?update_length; auto.
          - apply qstp_empty in Hql. auto.
          - rewrite Hlen'. auto.
          - auto.
          - simpl. auto. }
        split. apply wf_store_insert; auto.
        split. simpl. auto.
        split. simpl. auto.
        simpl. apply empty_sub.
      * (* t1 steps *)
        destruct (Hstep1 ϰ σ Hc Hst) as [t1' [σ' [Hs Hp]]]. get_wfs Hp.
        exists (trefat t1' t2), σ'. split. apply step_c_refat_l; auto.
        eapply (preserve_lift _ _ _ _ _ _ _ _ _ _ _ _ Hp); [ simpl; apply Subq_or_l | constructor; auto | simpl; rewrite Hll2; apply Subq_or_lub; [apply Subq_or_r | apply empty_sub] | simpl; auto | ].
        intros Σ' d' φ' ϰ' Hext Henv Hd' Hwf' Hdc Hdcl Hdbv Ht' Hks' Hll' Hc'.
        pose proof (envUpdate_len _ _ _ _ _ _ _ Henv) as Hlen. pose proof (envUpdate_closed _ _ _ _ _ _ _ Henv Hφc) as Hφ'c.
        destruct (qual_lift _ _ _ _ _ _ _ _ _ (local_locs t1' ⊔ local_locs t2) _ Henv Hφc Hd2φ H3 Hd2c Hd' Hdc) as [Hq1 Hq2].
        { rewrite Hll2. apply kill_sep_orL; auto. }
        { rewrite Hll2. apply Subq_or_lub; [exact Hll' | apply empty_sub]. }
        rewrite qqplus_nofresh in Ht'; auto.
        eapply t_sub_qual with (Y := d2).
        -- eapply t_refat with (φd := qdiff φ' (local_locs t2)); eauto.
           ++ rewrite Hll2, qdiff_empty. auto.
           ++ eapply value_env; eauto. eapply envUpdate_sub; eauto.
           ++ eapply (ks_step (local_locs t1)); eauto.
        -- apply qqplus_sub_l.
        -- eapply closed_lift; eauto.
        -- auto.
        -- simpl. auto.
    + (* t2 steps *)
      destruct (Hstep2 ϰ σ Hc Hst) as [t2' [σ' [Hs Hp]]]. get_wfs Hp.
      assert (Hll1 : local_locs t1 = ∅) by (destruct Hws3 as [ | Hv2]; auto; exfalso; eapply value_no_step; eauto).
      exists (trefat t1 t2'), σ'. split. apply step_c_refat_r; auto.
      eapply (preserve_lift _ _ _ _ _ _ _ _ _ _ _ _ Hp); [ simpl; apply Subq_or_r | constructor; auto | simpl; rewrite Hll1; apply Subq_or_lub; [apply empty_sub | apply Subq_or_r] | simpl; auto | ].
      intros Σ' d' φ' ϰ' Hext Henv Hd' Hwf' Hdc Hdcl Hdbv Ht' Hks' Hll' Hc'.
      pose proof (envUpdate_len _ _ _ _ _ _ _ Henv) as Hlen. pose proof (envUpdate_closed _ _ _ _ _ _ _ Henv Hφc) as Hφ'c.
      eapply t_refat with (φd := qdiff φ' (local_locs t2')); eauto.
      * eapply has_type_env; eauto. eapply envUpdate_qdiff; eauto. apply local_locs_shape. apply closed_Qual_qdiff; auto.
      * rewrite Hll1. auto.
  - (* t_deref *)
    right. intros ϰ σ Hc Hst.
    pose proof (has_type_closed _ _ _ _ _ _ H) as Hcl. destruct Hcl as (Hφc & Htc & HTc & Hdc & Hdφ). simpl in *.
    apply closed_ty_TRef_inv in HTc as [Hcd1 HcT].
    destruct (IHhas_type eq_refl Hwf Hws) as [Hv | Hstep].
    + assert (Hll : local_locs t = ∅) by (apply value_ll; auto).
      pose proof (has_type_vtp _ _ _ _ _ _ H eq_refl Hv Hll ∅ (kill_sep_empty _)) as Hvt.
      inversion Hv; subst; inversion Hvt; subst.
      match goal with Hx : sindexr l o Σ = Some _ |- _ => rename Hx into Hsx end.
      match goal with Hx : l ∈ₗ φ |- _ => rename Hx into Hlφ end.
      match goal with Hx : qstp [] Σ q1 d1 |- _ => rename Hx into Hq12 end.
      match goal with Hx : qstp [] Σ d1 q1 |- _ => rename Hx into Hq21 end.
      match goal with Hx : stp [] Σ T0 ∅ T ∅ |- _ => rename Hx into Hs1 end.
      apply sindexr_indexr in Hsx as [cty [Hcty Hocty]].
      assert (Hlφ' : qlocs φ l = true) by auto.
      destruct (ctxok_cell _ _ _ _ _ _ _ Hc Hlφ' Hcty) as [ctm [Hσl [Hlc Hval]]].
      destruct (Hval _ _ _ Hocty) as [v [Hov [Hvv Hvtp]]].
      destruct (wf_store_get _ _ _ _ _ Hst Hσl Hov) as [Hwv _].
      assert (Hq : q1 = d1) by (apply Subq_antisym; eapply qstp_empty; eauto).
      subst q1.
      exists v, σ. split. eapply step_deref; eauto.
      exists Σ, q_empty, φ, ϰ.
      split. apply extends_2D_refl.
      split. apply env_phi; auto. apply extends_2D_refl.
      split. apply empty_sub.
      split. auto. split. auto. split. constructor.
      split. { rewrite qqplus_empty.
        assert (Hv0 : has_type [] φ Σ v T0 d1) by (eapply vtp_has_type; [apply Hvtp; auto | apply sub_fresh_or; auto | auto]).
        eapply t_sub; [apply Hv0 | | apply sub_fresh_or; auto | rewrite value_ll; auto].
        eapply stp_qual_irrel; eauto. }
      split. auto.
      split. auto.
      split. apply kill_sep_rempty.
      rewrite value_ll; auto; apply empty_sub.
    + destruct (Hstep ϰ σ Hc Hst) as [t' [σ' [Hs Hp]]]. get_wfs Hp.
      exists (tderef t'), σ'. split. constructor; auto.
      eapply (preserve_lift _ _ _ _ _ _ _ _ _ _ _ _ Hp); [ apply Subq_refl | constructor; auto | simpl; apply Subq_or_r | simpl; auto | ].
      intros Σ' d' φ' ϰ' Hext Henv Hd' Hwf' Hdc' Hdcl Hdbv Ht' Hks' Hll' Hc'.
      pose proof (envUpdate_len _ _ _ _ _ _ _ Henv) as Hlen. pose proof (envUpdate_closed _ _ _ _ _ _ _ Henv Hφc) as Hφ'c.
      rewrite qqplus_nofresh; auto.
      eapply t_deref; eauto.
      * eapply envUpdate_sub'; eauto.
      * eapply ks_step; eauto.
  - (* t_assign *)
    right. intros ϰ σ Hc Hst. destruct Hws as (Hws1 & Hws2 & Hws3).
    pose proof (has_type_closed _ _ _ _ _ _ H) as Hcl1. destruct Hcl1 as (Hφc & Ht1c & HTc & Hdc & Hdφ). simpl in *.
    apply closed_ty_TRef_inv in HTc as [Hcd1 HcT].
    pose proof (has_type_closed _ _ _ _ _ _ H0) as Hcl2. destruct Hcl2 as (_ & Ht2c & _ & _ & Hd1φd). simpl in *.
    pose proof (ctxok_ks _ _ _ _ _ Hc) as Hks.
    destruct (IHhas_type1 eq_refl Hwf Hws1) as [Hv1 | Hstep1].
    + assert (Hll1 : local_locs t1 = ∅) by (apply value_ll; auto).
      rewrite Hll1, qdiff_empty in H0, IHhas_type2, Hd1φd.
      destruct (IHhas_type2 eq_refl Hwf Hws2) as [Hv2 | Hstep2].
      * (* assignment *)
        assert (Hll2 : local_locs t2 = ∅) by (apply value_ll; auto).
        pose proof (has_type_vtp _ _ _ _ _ _ H eq_refl Hv1 Hll1 ∅ (kill_sep_empty _)) as Hvt.
        inversion Hv1; subst; inversion Hvt; subst.
        match goal with Hx : sindexr l o Σ = Some _ |- _ => rename Hx into Hsx end.
        match goal with Hx : l ∈ₗ φ |- _ => rename Hx into Hlφ end.
        match goal with Hx : qstp [] Σ q1 d1 |- _ => rename Hx into Hq12 end.
        match goal with Hx : qstp [] Σ d1 q1 |- _ => rename Hx into Hq21 end.
        match goal with Hx : stp [] Σ T ∅ T0 ∅ |- _ => rename Hx into Hs2 end.
        apply sindexr_indexr in Hsx as [cty [Hcty Hocty]].
        assert (Hlφ' : qlocs φ l = true) by auto.
        destruct (ctxok_cell _ _ _ _ _ _ _ Hc Hlφ' Hcty) as [ctm [Hσl [Hlc _]]].
        assert (Hq : q1 = d1) by (apply Subq_antisym; eapply qstp_empty; eauto). subst q1.
        assert (Hol : o < length ctm) by (rewrite <- Hlc; eapply indexr_some_lt; eauto).
        assert (Hk1 : kill_sep ϰ d1) by (eapply kill_sep_fromphi; eauto).
        exists tunit, (supdate σ l o t2). split. eapply step_assign; eauto. eapply indexr_some_lt; eauto.
        exists Σ, q_empty, φ, ϰ.
        split. apply extends_2D_refl.
        split. apply env_phi; auto. apply extends_2D_refl.
        split. apply empty_sub.
        split. auto.
        split. eapply ctxok_assign; eauto. intros. eapply vtp_sub. eapply stp_qual_irrel. apply Hs2. apply qstp_refl. auto. auto.
          eapply has_type_vtp; eauto. apply Subq_refl. auto. auto. auto.
        split. constructor.
        split. rewrite qqplus_empty. constructor. auto.
        split. apply wf_store_assign; auto.
        split. simpl. auto.
        split. simpl. auto.
        simpl. apply empty_sub.
      * (* t2 steps *)
        destruct (Hstep2 ϰ σ Hc Hst) as [t2' [σ' [Hs Hp]]]. get_wfs Hp.
        exists (tassign t1 t2'), σ'. split. apply step_c_assign_r; auto.
        eapply (preserve_lift _ _ _ _ _ _ _ _ _ _ _ _ Hp); [ simpl; apply Subq_or_r | constructor; auto | simpl; rewrite Hll1; apply Subq_or_lub; [apply empty_sub | apply Subq_or_r] | simpl; auto | ].
        intros Σ' d' φ' ϰ' Hext Henv Hd' Hwf' Hdc' Hdcl Hdbv Ht' Hks' Hll' Hc'.
        pose proof (envUpdate_len _ _ _ _ _ _ _ Henv) as Hlen. pose proof (envUpdate_closed _ _ _ _ _ _ _ Henv Hφc) as Hφ'c.
        rewrite qqplus_nofresh in Ht'; auto.
        change (∅ ⋓ d') with q_empty.
        eapply t_assign with (φd := qdiff φ' (local_locs t1)) (d := d) (d1 := d1) (T := T); eauto.
        -- eapply value_env; eauto. eapply envUpdate_sub; eauto.
        -- rewrite Hll1, qdiff_empty. auto.
        -- eapply (ks_step (local_locs t2)); eauto.
    + destruct (Hstep1 ϰ σ Hc Hst) as [t1' [σ' [Hs Hp]]]. get_wfs Hp.
      assert (Hll2 : local_locs t2 = ∅) by (destruct Hws3 as [Hv1 | ]; auto; exfalso; eapply value_no_step; eauto).
      exists (tassign t1' t2), σ'. split. apply step_c_assign_l; auto.
      eapply (preserve_lift _ _ _ _ _ _ _ _ _ _ _ _ Hp); [ simpl; apply Subq_or_l | constructor; auto | simpl; rewrite Hll2; apply Subq_or_lub; [apply Subq_or_r | apply empty_sub] | simpl; auto | ].
      intros Σ' d' φ' ϰ' Hext Henv Hd' Hwf' Hdc' Hdcl Hdbv Ht' Hks' Hll' Hc'.
      pose proof (envUpdate_len _ _ _ _ _ _ _ Henv) as Hlen. pose proof (envUpdate_closed _ _ _ _ _ _ _ Henv Hφc) as Hφ'c.
      change (∅ ⋓ d') with q_empty.
      eapply t_assign with (φd := qdiff φ' (local_locs t1')) (d := d ⋓ d') (d1 := d1) (T := T); eauto.
      * eapply has_type_env; eauto. eapply envUpdate_qdiff; eauto. apply local_locs_shape. apply closed_Qual_qdiff; auto.
      * rewrite Hll2. auto.
  - (* t_sub *)
    destruct (IHhas_type eq_refl Hwf Hws) as [Hv | Hstep]. left; auto.
    right. intros ϰ σ Hc Hst.
    pose proof (has_type_closed _ _ _ _ _ _ H) as Hcl. destruct Hcl as (Hφc & Htc & HTc & Hdc & Hdφ). simpl in *.
    pose proof (stp_qstp _ _ _ _ _ _ H0) as Hq. pose proof (qstp_closed _ _ _ _ Hq) as [Hd1c Hd2c]. apply qstp_empty in Hq. simpl in *.
    destruct (Hstep ϰ σ Hc Hst) as [t' [σ' [Hs Hp]]]. get_wfs Hp.
    exists t', σ'. split; auto.
    eapply (preserve_lift _ _ _ _ _ _ _ _ _ _ _ _ Hp); [ apply Subq_refl | auto | apply Subq_or_r | auto | ].
    intros Σ' d' φ' ϰ' Hext Henv Hd' Hwf' Hdc' Hdcl Hdbv Ht' Hks' Hll' Hc'.
    pose proof (envUpdate_len _ _ _ _ _ _ _ Henv) as Hlen. pose proof (envUpdate_closed _ _ _ _ _ _ _ Henv Hφc) as Hφ'c.
    destruct (qual_lift _ _ _ _ _ _ _ _ _ (local_locs t') _ Henv Hφc H1 H2 Hd2c Hd' Hdc' Hks' Hll') as [Hq1 Hq2].
    eapply t_sub. apply Ht'.
    * eapply stp_qual_irrel. eapply stp_store; eauto. apply qstp_sub. apply qqplus_sub; auto. eapply closed_lift; eauto.
    * auto.
    * auto.
  - (* t_withr *)
    right. intros ϰ σ Hc Hst. destruct Hws as (Hws1 & Hws2 & Hll2).
    pose proof (has_type_closed _ _ _ _ _ _ H) as Hcl1. destruct Hcl1 as (Hφc & Ht1c & HT1c & Hd1c & Hd1φ). simpl in *.
    pose proof (has_type_closed _ _ _ _ _ _ H4) as Hclb. destruct Hclb as (_ & _ & _ & _ & Hd2b). simpl in *.
    pose proof (ctxok_len _ _ _ _ _ Hc) as Hlenσ. pose proof (ctxok_ks _ _ _ _ _ Hc) as Hks.
    assert (Hφdc : closed_Qual 0 0 (length Σ) φd↑) by (eapply closed_Qual_sub; eauto).
    assert (Hd2φd : d2 ⊑↑ (φd ⊔ {♦})) by (eapply (sub_drop_fv d2 φd 1 0 (length Σ)); eauto).
    assert (Hd2φ : d2 ⊑↑ (φ ⊔ {♦})) by (eapply Subq_trans; eauto; apply Subq_or_mono; auto).
    assert (Hk2 : kill_sep (local_locs t1) d2) by (eapply kill_sep_sub; [apply Hd2φd | apply kill_sep_or; auto]).
    destruct (IHhas_type1 eq_refl Hwf Hws1) as [Hv | Hstep].
    + (* enter the arena *)
      assert (Hll1 : local_locs t1 = ∅) by (apply value_ll; auto).
      assert (Hk1 : kill_sep ϰ d1) by (eapply kill_sep_fromphi; eauto).
      exists (twithc (length σ) (t2 <~ᵗ tunit; (tloc (length σ) 0))), (Some [t1] :: σ). split. apply step_twithr; auto.
      rewrite Hlenσ.
      set (Σ' := [(T1, d1)] :: Σ).
      assert (Hext : Σ' ⊇₂ Σ) by apply extends_2D_cons.
      assert (HlenΣ' : length Σ' = S (length Σ)) by auto.
      assert (Hφ'c : closed_Qual 0 0 (length Σ') (φ ⊔ &!(length Σ))↑).
      { rewrite HlenΣ'. apply closed_Qual_or. clmono. apply (closed_Qual_loc 0 0 (S (length Σ)) (length Σ)). apply le_n. }
      assert (Hlt : local_locs (t2 <~ᵗ tunit; (tloc (length Σ) 0)) = ∅) by (unfold open_tm; rewrite !local_locs_open; simpl; auto).
      (* first substitution: the unit self reference *)
      assert (Hb : has_type [(bind_tm, false, TRef d1 T1, {♦}); (bind_tm, true, TUnit, {♦})] (φd ⊔ $!1) Σ' (t2 <~²ᵗ ([] : tenv)) T2 d2)
        by (eapply has_type_store; eauto).
      assert (Hok1 : subst_ok Σ' true TUnit TUnit {♦} ∅).
      { apply mk_subst_ok; auto. apply stp_refl; auto. apply qstp_refl; auto. intros Hx; exfalso; apply Hx; simpl; auto. intros _ Hx; exfalso; apply Hx; simpl; auto. }
      assert (Hllb : local_locs (t2 <~²ᵗ ([] : tenv)) = ∅) by (rewrite local_locs_open'; auto).
      pose proof (has_type_subst _ _ _ _ _ _ Hb [(bind_tm, false, TRef d1 T1, {♦})] bind_tm true TUnit TUnit {♦} ∅ tunit
                    eq_refl Hok1 Hllb (sep_trivial _ _ _ _ (empty_sub _)) (cl_tsct _ _ _) eq_refl
                    (fun _ Γ' φ' Hφ' _ => t_base Γ' Σ' φ' Hφ')) as R1.
      simpl in R1. rewrite subst_q_fresh in R1. erewrite (subst_q_closed _ _ d1), (subst_ty_closed _ _ T1) in R1; eauto.
      rewrite subst_q_or, subst_q_fvS in R1. erewrite (subst_q_closed _ _ φd) in R1; eauto.
      erewrite (subst_ty_closed _ _ T2), (subst_q_closed _ _ d2) in R1; eauto.
      (* second substitution: the arena reference *)
      assert (Hok2 : subst_ok Σ' false (TRef d1 T1) (TRef d1 T1) {♦} (&!(length Σ))).
      { assert (HcR : closed_ty 0 0 (length Σ') (TRef d1 T1)) by (constructor; [apply closed_ty_cons | apply closed_Qual_cons]; auto).
        apply mk_subst_ok; auto.
        - apply stp_refl; auto. apply qstp_refl; auto.
        - apply closed_loc_cons.
        - intros Hx; exfalso; apply Hx; simpl; auto.
        - intros; discriminate. }
      assert (Hll3 : local_locs (subst_tm (t2 <~²ᵗ ([] : tenv)) tunit) = ∅) by (rewrite local_locs_subst; auto).
      assert (Hsep2 : sep_cond [(bind_tm, false, TRef d1 T1, {♦})] (φd ⊔ $!0) (&!(length Σ)) {♦}). {
        exists (φd ⊔ $!0 ⊔ {♦}). split.
        - clear. qcrush.
        - split.
          + intros i a Hi Hfv. simpl in Hi. destruct i; simpl in Hi; try discriminate. inversion Hi; subst. simpl. clear. qcrush.
          + intros l Hl1 Hl2. exfalso. assert (qlocs φd l = true) by (clear - Hl1; qcrush).
            assert (l < length Σ) by (destruct Hφdc as [_ [_ Hφdc]]; apply Hφdc; auto).
            simpl in Hl2. unfold n_one in Hl2. apply Nat.eqb_eq in Hl2. lia. }
      assert (Hvloc : forall Γ' φ', closed_Qual 0 (length Γ') (length Σ') φ'↑ -> (&!(length Σ)) ⊑↑ φ' -> has_type Γ' φ' Σ' ((tloc (length Σ) 0)) (TRef d1 T1) (&!(length Σ))). {
        intros. eapply t_loc; auto.
        - simpl. rewrite Nat.eqb_refl. simpl. auto.
        - clmono.
        - clmono. }
      assert (Hcl3 : closed_tm 0 0 (length Σ') ((tloc (length Σ) 0))) by (constructor; rewrite HlenΣ'; apply le_n).
      pose proof (has_type_subst _ _ _ _ _ _ R1 [] bind_tm false (TRef d1 T1) (TRef d1 T1) {♦} (&!(length Σ)) ((tloc (length Σ) 0))
                    eq_refl Hok2 Hll3 Hsep2 Hcl3 eq_refl (fun _ => Hvloc)) as R2.
      simpl in R2. rewrite subst_q_or, subst_q_fv0 in R2. erewrite (subst_q_closed _ _ φd) in R2; eauto.
      erewrite (subst_ty_closed _ _ T2), (subst_q_closed _ _ d2) in R2; eauto.
      erewrite (subst2_tm _ _ _ (length Σ')) in R2; eauto. 2: clmono.
      exists Σ', q_empty, (φ ⊔ &!(length Σ)), ϰ.
      split. auto.
      split. apply env_fresh. auto.
      split. apply empty_sub.
      split. apply wf_senv_fresh; auto.
      split. apply ctxok_fresh; auto. intros Hq. eapply vtp_mono. eapply has_type_vtp; eauto. apply extends_2D_cons.
        intros l Hl. apply (Subq_locs _ _ l Hq). auto. auto.
      split. constructor.
      split. { rewrite qqplus_empty. apply t_withc.
        - apply lt_len_cons.
        - eapply has_type_phi; eauto. apply Subq_or_mono; auto.
        - apply closed_ty_cons; auto.
        - apply closed_Qual_cons; auto.
        - apply kill_sep_loc_notin. destruct (qlocs d2 (length Σ)) eqn:E; auto. destruct H2 as [_ [_ H2]]. apply H2 in E. lia. }
      split. apply wf_store_fresh; auto.
      split. simpl. apply ll_empty_wf_step; auto.
      split. apply kill_sep_rempty.
      simpl. rewrite Hlt. clear. qcrush.
    + (* t1 steps *)
      destruct (Hstep ϰ σ Hc Hst) as [t1' [σ' [Hs Hp]]]. get_wfs Hp.
      exists (twithr t1' t2), σ'. split. apply step_c_twithr_l; auto.
      eapply (preserve_lift _ _ _ _ _ _ _ _ _ _ _ _ Hp); [ simpl; apply Subq_or_l | constructor; auto | simpl; rewrite Hll2; apply Subq_or_lub; [apply Subq_or_r | apply empty_sub] | simpl; auto | ].
      intros Σ' d' φ' ϰ' Hext Henv Hd' Hwf' Hdc' Hdcl Hdbv Ht' Hks' Hll' Hc'.
      pose proof (envUpdate_len _ _ _ _ _ _ _ Henv) as Hlen. pose proof (envUpdate_closed _ _ _ _ _ _ _ Henv Hφc) as Hφ'c.
      destruct (qual_lift _ _ _ _ _ _ _ _ _ (local_locs t1' ⊔ local_locs t2) _ Henv Hφc Hd2φ Hk2 H2 Hd' Hdc') as [Hq1 Hq2].
      { rewrite Hll2. apply kill_sep_orL; auto. }
      { rewrite Hll2. apply Subq_or_lub; [exact Hll' | apply empty_sub]. }
      rewrite qqplus_nofresh in Ht'; auto.
      eapply t_sub_qual with (Y := d2).
      * eapply t_withr with (φd := φd); eauto; try clmono.
        -- eapply has_type_store; eauto.
        -- eapply envUpdate_sub'; eauto.
        -- eapply (ks_step (local_locs t1)); eauto.
      * apply qqplus_sub_l.
      * eapply closed_lift; eauto.
      * auto.
      * simpl. auto.
  - (* t_withc *)
    right. intros ϰ σ Hc Hst.
    pose proof (has_type_closed _ _ _ _ _ _ H0) as Hcl. destruct Hcl as (Hφc & Htc & _ & _ & Hdφ). simpl in *.
    destruct (IHhas_type eq_refl Hwf Hws) as [Hv | Hstep].
    + assert (Hll : local_locs t = ∅) by (apply value_ll; auto).
      pose proof (ctxok_len _ _ _ _ _ Hc) as Hlenσ.
      exists t, (update σ l None). split. apply step_twithc; auto.
      exists Σ, q_empty, (q_remove Σ l φ), (ϰ ⊔ &!l).
      split. apply extends_2D_refl.
      split. apply env_kill; auto. unfold qmem, N_lift. simpl. unfold n_or, n_one. rewrite Nat.eqb_refl. auto.
      split. apply empty_sub.
      split. auto.
      split. apply ctxok_kill; auto.
      split. constructor.
      split. { rewrite qqplus_empty. eapply value_retype; eauto.
        - rewrite q_remove_qrem. apply kill_closed_helper; auto.
        - rewrite q_remove_qrem. eapply kill_sub_helper; eauto. simpl. unfold n_one. apply Nat.eqb_refl. }
      split. apply wf_store_kill; auto.
      split. auto.
      split. apply kill_sep_rempty.
      rewrite Hll. apply empty_sub.
    + destruct (Hstep ϰ σ Hc Hst) as [t' [σ' [Hs Hp]]]. get_wfs Hp.
      exists (twithc l t'), σ'. split. apply step_c_twithc; auto.
      eapply (preserve_lift _ _ _ _ _ _ _ _ _ _ _ _ Hp); [ simpl; apply Subq_or_r | constructor; auto | simpl; apply Subq_or_lub; [eapply Subq_trans; [apply Subq_or_l | apply Subq_or_l] | apply Subq_or_r] | simpl; auto | ].
      intros Σ' d' φ' ϰ' Hext Henv Hd' Hwf' Hdc' Hdcl Hdbv Ht' Hks' Hll' Hc'.
      pose proof (envUpdate_len _ _ _ _ _ _ _ Henv) as Hlen.
      apply t_withc; auto.
      * lia.
      * clmono.
      * apply closed_qqplus; auto. clmono.
      * eapply kill_sep_sub. apply qqplus_sub_or. apply kill_sep_or; auto. eapply kill_sep_dprime; eauto.
Qed.

Theorem type_safety: forall {Σ ϰ t T d φ},
  has_type [] φ Σ t T d -> wf_senv Σ -> wf_step t -> (
    value t \/
    (forall {σ} , CtxOK [] φ Σ ϰ σ -> wf_store σ ->
      (exists t' σ',
        step t σ t' σ' /\ preserve [] Σ ϰ φ (local_locs t) t' T d σ'
      )
    )
  ).
Proof.
  intros. destruct (main_lemma _ _ _ _ _ _ H eq_refl H0 H1) as [Hv | Hs].
  - left. auto.
  - right. intros σ Hc Hst. destruct (Hs ϰ σ Hc Hst) as [t' [σ' [Hstep Hp]]].
    exists t', σ'. split; auto.
    destruct Hp as (Σ' & d' & φ' & ϰ' & Hext & Henv & Hd' & Hwf' & Hc' & Hdj & Ht' & Hst' & Hws' & _ & _).
    econstructor; eauto.
Qed.
