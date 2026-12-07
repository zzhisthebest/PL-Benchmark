From Mctt.Core Require Import Base.

From Mctt.Core.Semantic Require Export NbE.

Import Domain_Notations.

(* ======== PERDef.v ======== *)
From Stdlib Require Import Lia List Relations.Relation_Definitions.
From Equations Require Import Equations.
Generalizable All Variables.

Definition rel_equiv (R R' : relation domain) : Prop := forall m m', R m m' <-> R' m m'.

(* ---------- neutral / top PERs ---------- *)
Definition per_bot (c c' : domain_ne) : Prop :=
  forall s, exists L, {{ Rne c in s ↘ L }} /\ {{ Rne c' in s ↘ L }}.

Definition per_top (d d' : domain_nf) : Prop :=
  forall s, exists M, {{ Rnf d in s ↘ M }} /\ {{ Rnf d' in s ↘ M }}.

Definition per_top_typ (a a' : domain) : Prop :=
  forall s, exists M, {{ Rtyp a in s ↘ M }} /\ {{ Rtyp a' in s ↘ M }}.

(* ---------- element PERs for each type former ---------- *)
Inductive per_nat : relation domain :=
| per_nat_zero : per_nat d_zero d_zero
| per_nat_succ : forall m m', per_nat m m' -> per_nat (d_succ m) (d_succ m')
| per_nat_neut : forall a a' c c', per_bot c c' -> per_nat (d_neut a c) (d_neut a' c').

Inductive per_ne : relation domain :=
| per_ne_intro : forall a a' c c', per_bot c c' -> per_ne (d_neut a c) (d_neut a' c').

Definition per_func (in_rel : relation domain) (out_rel : domain -> domain -> relation domain) : relation domain :=
  fun f f' => forall c c', in_rel c c' ->
    exists r r', {{ $| f & c |↘ r }} /\ {{ $| f' & c' |↘ r' }} /\ out_rel c c' r r'.

Definition per_sigma (in_rel : relation domain) (out_rel : domain -> domain -> relation domain) : relation domain :=
  fun p p' => exists m m' n n',
    {{ π₁ p ↘ m }} /\ {{ π₁ p' ↘ m' }} /\ {{ π₂ p ↘ n }} /\ {{ π₂ p' ↘ n' }} /\
    in_rel m m' /\ out_rel m m' n n'.

Inductive per_eq (R : relation domain) (m1 m2 : domain) : relation domain :=
| per_eq_refl : forall n n', R n n' -> R m1 n -> R m2 n -> per_eq R m1 m2 (d_refl n) (d_refl n')
| per_eq_neut : forall a a' c c', per_bot c c' -> per_eq R m1 m2 (d_neut a c) (d_neut a' c').

(* ---------- PER of types (indexed by element PER) ---------- *)
Inductive per_univ_elem_core (i : nat) (univ_rel : forall j, j < i -> relation domain)
  : relation domain -> domain -> domain -> Prop :=
| pue_univ : forall j (H : j < i) elem_rel,
    rel_equiv elem_rel (univ_rel j H) ->
    per_univ_elem_core i univ_rel elem_rel (d_univ j) (d_univ j)
| pue_nat : forall elem_rel,
    rel_equiv elem_rel per_nat ->
    per_univ_elem_core i univ_rel elem_rel d_nat d_nat
| pue_pi : forall a a' ρ ρ' B B' in_rel out_rel elem_rel,
    per_univ_elem_core i univ_rel in_rel a a' ->
    (forall c c', in_rel c c' -> exists b b', {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\
        per_univ_elem_core i univ_rel (out_rel c c') b b') ->
    rel_equiv elem_rel (per_func in_rel out_rel) ->
    per_univ_elem_core i univ_rel elem_rel (d_pi a ρ B) (d_pi a' ρ' B')
| pue_sigma : forall a a' ρ ρ' B B' in_rel out_rel elem_rel,
    per_univ_elem_core i univ_rel in_rel a a' ->
    (forall c c', in_rel c c' -> exists b b', {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\
        per_univ_elem_core i univ_rel (out_rel c c') b b') ->
    rel_equiv elem_rel (per_sigma in_rel out_rel) ->
    per_univ_elem_core i univ_rel elem_rel (d_sigma a ρ B) (d_sigma a' ρ' B')
| pue_eq : forall a a' m1 m1' m2 m2' in_rel elem_rel,
    per_univ_elem_core i univ_rel in_rel a a' ->
    in_rel m1 m1' -> in_rel m2 m2' ->
    rel_equiv elem_rel (per_eq in_rel m1 m2) ->
    per_univ_elem_core i univ_rel elem_rel (d_eq a m1 m2) (d_eq a' m1' m2')
| pue_neut : forall a a' b b' elem_rel,
    per_bot b b' ->
    rel_equiv elem_rel per_ne ->
    per_univ_elem_core i univ_rel elem_rel (d_neut a b) (d_neut a' b').

Equations per_univ_elem (i : nat) : relation domain -> domain -> domain -> Prop by wf i lt :=
  per_univ_elem i := per_univ_elem_core i (fun j _ A B => exists R, per_univ_elem j R A B).

(* the PER of types at level j (= element PER of the universe d_univ j) *)
Definition per_univ (j : nat) : relation domain := fun A B => exists R, per_univ_elem j R A B.

(* ---------- semantic relations on syntax + environments ---------- *)
Definition rel_typ (i : nat) (A : typ) (ρ : env) (A' : typ) (ρ' : env) (R : relation domain) : Prop :=
  exists a a', {{ ⟦ A ⟧ ρ ↘ a }} /\ {{ ⟦ A' ⟧ ρ' ↘ a' }} /\ per_univ_elem i R a a'.

Definition rel_exp (M : exp) (ρ : env) (M' : exp) (ρ' : env) (R : relation domain) : Prop :=
  exists m m', {{ ⟦ M ⟧ ρ ↘ m }} /\ {{ ⟦ M' ⟧ ρ' ↘ m' }} /\ R m m'.

Definition rel_sub (σ : sub) (ρ : env) (σ' : sub) (ρ' : env) (R : relation env) : Prop :=
  exists ρσ ρ'σ', {{ ⟦ σ ⟧s ρ ↘ ρσ }} /\ {{ ⟦ σ' ⟧s ρ' ↘ ρ'σ' }} /\ R ρσ ρ'σ'.

(* PER on environments, by recursion on the (pair of) syntactic contexts *)
Fixpoint ctx_rel (Γ Γ' : ctx) : env -> env -> Prop :=
  match Γ, Γ' with
  | nil, nil => fun _ _ => True
  | A :: Γ, A' :: Γ' => fun ρ ρ' =>
      ctx_rel Γ Γ' (drop_env ρ) (drop_env ρ') /\
      exists i R, rel_typ i A (drop_env ρ) A' (drop_env ρ') R /\ R (ρ 0) (ρ' 0)
  | _, _ => fun _ _ => False
  end.

(* semantic well-formedness of a pair of contexts (the universe level of each type is uniform in the environment) *)
Fixpoint sem_ctx (Γ Γ' : ctx) : Prop :=
  match Γ, Γ' with
  | nil, nil => True
  | A :: Γ, A' :: Γ' => sem_ctx Γ Γ' /\
      exists i, forall ρ ρ', ctx_rel Γ Γ' ρ ρ' -> exists R, rel_typ i A ρ A' ρ' R
  | _, _ => False
  end.

(* Γ ⊨ M ≈ M' : A *)
Definition sem_exp (Γ : ctx) (M M' : exp) (A : typ) : Prop :=
  sem_ctx Γ Γ /\
  exists i, forall ρ ρ', ctx_rel Γ Γ ρ ρ' -> exists R, rel_typ i A ρ A ρ' R /\ rel_exp M ρ M' ρ' R.

(* Γ ⊨s σ ≈ σ' : Δ *)
Definition sem_sub (Γ : ctx) (σ σ' : sub) (Δ : ctx) : Prop :=
  sem_ctx Γ Γ /\ sem_ctx Δ Δ /\
  forall ρ ρ', ctx_rel Γ Γ ρ ρ' -> rel_sub σ ρ σ' ρ' (ctx_rel Δ Δ).

(* Γ ⊨ A ⊆ A' *)
Definition sem_subtyp (Γ : ctx) (A A' : typ) : Prop :=
  sem_ctx Γ Γ /\
  exists i j, forall ρ ρ', ctx_rel Γ Γ ρ ρ' ->
    exists R R', rel_typ i A ρ A ρ' R /\ rel_typ j A' ρ A' ρ' R' /\ (forall m m', R m m' -> R' m m').

(* ⊨ Γ ⊆ Γ' *)
Definition sem_ctx_subtyp (Γ Γ' : ctx) : Prop :=
  sem_ctx Γ Γ /\ sem_ctx Γ' Γ' /\ forall ρ ρ', ctx_rel Γ Γ ρ ρ' -> ctx_rel Γ' Γ' ρ ρ'.

(* ======== PEREval.v ======== *)
From Stdlib Require Import Lia List Arith.Wf_nat Relations.Relation_Definitions.
Generalizable All Variables.

Scheme pb_eval_exp_mut_ind := Induction for eval_exp Sort Prop
with pb_eval_natrec_mut_ind := Induction for eval_natrec Sort Prop
with pb_eval_app_mut_ind := Induction for eval_app Sort Prop
with pb_eval_snd_mut_ind := Induction for eval_snd Sort Prop
with pb_eval_eqrec_mut_ind := Induction for eval_eqrec Sort Prop
with pb_eval_sub_mut_ind := Induction for eval_sub Sort Prop.
Combined Scheme pb_eval_mutind from pb_eval_exp_mut_ind, pb_eval_natrec_mut_ind, pb_eval_app_mut_ind,
  pb_eval_snd_mut_ind, pb_eval_eqrec_mut_ind, pb_eval_sub_mut_ind.

Lemma eval_fst_det : forall p r r', {{ π₁ p ↘ r }} -> {{ π₁ p ↘ r' }} -> r = r'.
Proof.
  intros * H1 H2. inversion H1; subst; inversion H2; subst; reflexivity.
Qed.

Ltac pb_det_step :=
  match goal with
  | H : forall x, ?P x -> ?a = x, H' : ?P ?y |- _ =>
      let E := fresh "E" in
      pose proof (H _ H') as E;
      match type of E with ?a1 = ?a1 => fail 1 | _ => idtac end;
      clear H; try (injection E as E); subst
  end.

Lemma pb_eval_det :
  (forall M ρ m, {{ ⟦ M ⟧ ρ ↘ m }} -> forall m', {{ ⟦ M ⟧ ρ ↘ m' }} -> m = m') /\
  (forall A MZ MS m ρ r, {{ rec m ⟦return A | zero -> MZ | succ -> MS end⟧ ρ ↘ r }} ->
     forall r', {{ rec m ⟦return A | zero -> MZ | succ -> MS end⟧ ρ ↘ r' }} -> r = r') /\
  (forall f a r, {{ $| f & a |↘ r }} -> forall r', {{ $| f & a |↘ r' }} -> r = r') /\
  (forall p r, {{ π₂ p ↘ r }} -> forall r', {{ π₂ p ↘ r' }} -> r = r') /\
  (forall a B BR m1 m2 n ρ r, {{ eqrec n as Eq a m1 m2 ⟦return B | refl -> BR end⟧ ρ ↘ r }} ->
     forall r', {{ eqrec n as Eq a m1 m2 ⟦return B | refl -> BR end⟧ ρ ↘ r' }} -> r = r') /\
  (forall σ ρ ρ1, {{ ⟦ σ ⟧s ρ ↘ ρ1 }} -> forall ρ2, {{ ⟦ σ ⟧s ρ ↘ ρ2 }} -> ρ1 = ρ2).
Proof.
  apply pb_eval_mutind; intros;
    match goal with
    | H : _ |- _ => inversion H; subst; clear H
    end; try reflexivity; repeat pb_det_step; try reflexivity.
  all: try (eapply eval_fst_det; eassumption).
Qed.

Lemma eval_exp_det : forall M ρ m m', {{ ⟦ M ⟧ ρ ↘ m }} -> {{ ⟦ M ⟧ ρ ↘ m' }} -> m = m'.
Proof. intros * H1 H2. exact (proj1 pb_eval_det _ _ _ H1 _ H2). Qed.
Lemma eval_natrec_det : forall A MZ MS m ρ r r',
    {{ rec m ⟦return A | zero -> MZ | succ -> MS end⟧ ρ ↘ r }} ->
    {{ rec m ⟦return A | zero -> MZ | succ -> MS end⟧ ρ ↘ r' }} -> r = r'.
Proof. intros * H1 H2. exact (proj1 (proj2 pb_eval_det) _ _ _ _ _ _ H1 _ H2). Qed.
Lemma eval_app_det : forall f a r r', {{ $| f & a |↘ r }} -> {{ $| f & a |↘ r' }} -> r = r'.
Proof. intros * H1 H2. exact (proj1 (proj2 (proj2 pb_eval_det)) _ _ _ H1 _ H2). Qed.
Lemma eval_snd_det : forall p r r', {{ π₂ p ↘ r }} -> {{ π₂ p ↘ r' }} -> r = r'.
Proof. intros * H1 H2. exact (proj1 (proj2 (proj2 (proj2 pb_eval_det))) _ _ H1 _ H2). Qed.
Lemma eval_eqrec_det : forall n a m1 m2 B BR ρ r r',
    {{ eqrec n as Eq a m1 m2 ⟦return B | refl -> BR end⟧ ρ ↘ r }} ->
    {{ eqrec n as Eq a m1 m2 ⟦return B | refl -> BR end⟧ ρ ↘ r' }} -> r = r'.
Proof. intros * H1 H2. exact (proj1 (proj2 (proj2 (proj2 (proj2 pb_eval_det)))) _ _ _ _ _ _ _ _ H1 _ H2). Qed.
Lemma eval_sub_det : forall σ ρ ρ1 ρ2, {{ ⟦ σ ⟧s ρ ↘ ρ1 }} -> {{ ⟦ σ ⟧s ρ ↘ ρ2 }} -> ρ1 = ρ2.
Proof. intros * H1 H2. exact (proj2 (proj2 (proj2 (proj2 (proj2 pb_eval_det)))) _ _ _ H1 _ H2). Qed.

Scheme pb_read_nf_mut_ind := Induction for read_nf Sort Prop
with pb_read_ne_mut_ind := Induction for read_ne Sort Prop
with pb_read_typ_mut_ind := Induction for read_typ Sort Prop.
Combined Scheme pb_read_mutind from pb_read_nf_mut_ind, pb_read_ne_mut_ind, pb_read_typ_mut_ind.

Ltac pb_distinct H1 H2 a b :=
  tryif (constr_eq H1 H2) then fail else (tryif (constr_eq a b) then fail else idtac).

Ltac pb_eval_unify :=
  match goal with
  | H1 : eval_exp _ _ ?a, H2 : eval_exp _ _ ?b |- _ =>
      pb_distinct H1 H2 a b;
      let E := fresh "E" in
      assert (E : a = b) by (eapply eval_exp_det; [exact H1 | exact H2]);
      clear H2; inversion E; subst
  | H1 : eval_app _ _ ?a, H2 : eval_app _ _ ?b |- _ =>
      pb_distinct H1 H2 a b;
      let E := fresh "E" in
      assert (E : a = b) by (eapply eval_app_det; [exact H1 | exact H2]);
      clear H2; inversion E; subst
  | H1 : eval_fst _ ?a, H2 : eval_fst _ ?b |- _ =>
      pb_distinct H1 H2 a b;
      let E := fresh "E" in
      assert (E : a = b) by (eapply eval_fst_det; [exact H1 | exact H2]);
      clear H2; inversion E; subst
  | H1 : eval_snd _ ?a, H2 : eval_snd _ ?b |- _ =>
      pb_distinct H1 H2 a b;
      let E := fresh "E" in
      assert (E : a = b) by (eapply eval_snd_det; [exact H1 | exact H2]);
      clear H2; inversion E; subst
  end.

Lemma pb_read_det :
  (forall s d M, {{ Rnf d in s ↘ M }} -> forall M', {{ Rnf d in s ↘ M' }} -> M = M') /\
  (forall s c M, {{ Rne c in s ↘ M }} -> forall M', {{ Rne c in s ↘ M' }} -> M = M') /\
  (forall s a M, {{ Rtyp a in s ↘ M }} -> forall M', {{ Rtyp a in s ↘ M' }} -> M = M').
Proof.
  apply pb_read_mutind; intros;
    match goal with
    | H : _ |- _ => inversion H; subst; clear H
    end; try reflexivity; repeat pb_eval_unify; repeat pb_det_step; try reflexivity.
Qed.

Lemma read_nf_det : forall d s M M', {{ Rnf d in s ↘ M }} -> {{ Rnf d in s ↘ M' }} -> M = M'.
Proof. intros * H1 H2. exact (proj1 pb_read_det _ _ _ H1 _ H2). Qed.
Lemma read_ne_det : forall c s M M', {{ Rne c in s ↘ M }} -> {{ Rne c in s ↘ M' }} -> M = M'.
Proof. intros * H1 H2. exact (proj1 (proj2 pb_read_det) _ _ _ H1 _ H2). Qed.
Lemma read_typ_det : forall a s M M', {{ Rtyp a in s ↘ M }} -> {{ Rtyp a in s ↘ M' }} -> M = M'.
Proof. intros * H1 H2. exact (proj2 (proj2 pb_read_det) _ _ _ H1 _ H2). Qed.

(* per_bot is a PER *)
Lemma per_bot_sym : forall c c', per_bot c c' -> per_bot c' c.
Proof.
  intros c c' H s. destruct (H s) as [L [H1 H2]]. eauto.
Qed.

Lemma per_bot_trans : forall c c' c'', per_bot c c' -> per_bot c' c'' -> per_bot c c''.
Proof.
  intros c c' c'' H1 H2 s.
  destruct (H1 s) as [L [Ha Hb]]. destruct (H2 s) as [L' [Hc Hd]].
  assert (L = L') by (eapply read_ne_det; eassumption). subst. eauto.
Qed.

Lemma per_bot_var : forall s, per_bot (d_var s) (d_var s).
Proof.
  intros s s'. eexists. split; apply read_ne_var.
Qed.

(* ================= realizability ================= *)

(* induction principle for the core relation, with induction hypotheses under exists *)
Fixpoint pb_core_ind (i : nat) (univ_rel : forall j, j < i -> relation domain)
  (P : relation domain -> domain -> domain -> Prop)
  (hu : forall j (H : j < i) elem_rel, rel_equiv elem_rel (univ_rel j H) -> P elem_rel (d_univ j) (d_univ j))
  (hn : forall elem_rel, rel_equiv elem_rel per_nat -> P elem_rel d_nat d_nat)
  (hpi : forall a a' ρ ρ' B B' in_rel out_rel elem_rel,
    P in_rel a a' ->
    (forall c c', in_rel c c' -> exists b b', {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\
        P (out_rel c c') b b') ->
    rel_equiv elem_rel (per_func in_rel out_rel) ->
    P elem_rel (d_pi a ρ B) (d_pi a' ρ' B'))
  (hsi : forall a a' ρ ρ' B B' in_rel out_rel elem_rel,
    P in_rel a a' ->
    (forall c c', in_rel c c' -> exists b b', {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\
        P (out_rel c c') b b') ->
    rel_equiv elem_rel (per_sigma in_rel out_rel) ->
    P elem_rel (d_sigma a ρ B) (d_sigma a' ρ' B'))
  (he : forall a a' m1 m1' m2 m2' in_rel elem_rel,
    P in_rel a a' ->
    in_rel m1 m1' -> in_rel m2 m2' ->
    rel_equiv elem_rel (per_eq in_rel m1 m2) ->
    P elem_rel (d_eq a m1 m2) (d_eq a' m1' m2'))
  (hne : forall a a' b b' elem_rel,
    per_bot b b' -> rel_equiv elem_rel per_ne ->
    P elem_rel (d_neut a b) (d_neut a' b'))
  R a a' (H : per_univ_elem_core i univ_rel R a a') {struct H} : P R a a'.
Proof.
  destruct H.
  - eapply hu; eassumption.
  - eapply hn; eassumption.
  - eapply hpi; try eassumption.
    + eapply pb_core_ind; eassumption.
    + intros c c' hc. destruct (H0 c c' hc) as (b & b' & e1 & e2 & d).
      exists b, b'. repeat split; try assumption.
      eapply pb_core_ind; eassumption.
  - eapply hsi; try eassumption.
    + eapply pb_core_ind; eassumption.
    + intros c c' hc. destruct (H0 c c' hc) as (b & b' & e1 & e2 & d).
      exists b, b'. repeat split; try assumption.
      eapply pb_core_ind; eassumption.
  - eapply he; try eassumption.
    eapply pb_core_ind; eassumption.
  - eapply hne; eassumption.
Qed.

Definition pb_Q (R : relation domain) (a a' : domain) : Prop :=
  per_top_typ a a' /\
  (forall c c', R c c' -> per_top (d_dom a c) (d_dom a' c')) /\
  (forall b b', per_bot b b' -> R (d_neut a b) (d_neut a' b')).

Lemma pb_per_univ_elem_unfold : forall i R a a',
  per_univ_elem i R a a' <->
  per_univ_elem_core i (fun j _ A B => exists R, per_univ_elem j R A B) R a a'.
Proof.
  intros. rewrite per_univ_elem_equation_1. reflexivity.
Qed.

Lemma pb_rel_equiv_refl : forall R, rel_equiv R R.
Proof. intros R m m'; reflexivity. Qed.

Lemma pb_per_nat_top : forall c c', per_nat c c' -> per_top (d_dom d_nat c) (d_dom d_nat c').
Proof.
  intros c c' H. induction H; intros s.
  - eexists. split; apply read_nf_zero.
  - destruct (IHper_nat s) as [M [H1 H2]]. eexists. split; apply read_nf_succ; eassumption.
  - destruct (H s) as [L [H1 H2]]. eexists. split; apply read_nf_nat_neut; eassumption.
Qed.

Lemma pb_per_bot_fst : forall e e', per_bot e e' -> per_bot (d_fst e) (d_fst e').
Proof.
  intros e e' Hb s. destruct (Hb s) as (L & H1 & H2). eexists. split; apply read_ne_fst; eassumption.
Qed.

Lemma pb_per_bot_snd : forall e e', per_bot e e' -> per_bot (d_snd e) (d_snd e').
Proof.
  intros e e' Hb s. destruct (Hb s) as (L & H1 & H2). eexists. split; apply read_ne_snd; eassumption.
Qed.

Lemma pb_realize_lvl : forall i R a a', per_univ_elem i R a a' -> pb_Q R a a'.
Proof.
  intros i. induction i as [i IHi] using lt_wf_ind.
  intros R a a' H. apply pb_per_univ_elem_unfold in H.
  induction H as [j Hj ER Hrel | ER Hrel
    | a a' ρ ρ' B B' in_rel out_rel ER IHin IHout Hrel
    | a a' ρ ρ' B B' in_rel out_rel ER IHin IHout Hrel
    | a a' m1 m1' m2 m2' in_rel ER IHin h1 h2 Hrel
    | a a' b b' ER Hbot Hrel] using pb_core_ind; unfold pb_Q.
  - (* univ *)
    repeat split.
    + intros s. eexists. split; apply read_typ_univ.
    + intros c c' Hc. apply (proj1 (Hrel _ _)) in Hc. destruct Hc as [R0 HR0].
      destruct (IHi _ Hj _ _ _ HR0) as [Ht _]. intros s.
      destruct (Ht s) as [M [H1 H2]]. eexists. split; apply read_nf_type; eassumption.
    + intros b b' Hb. apply (proj2 (Hrel _ _)).
      exists per_ne. apply pb_per_univ_elem_unfold. eapply pue_neut; [eassumption | apply pb_rel_equiv_refl].
  - (* nat *)
    repeat split.
    + intros s; eexists; split; apply read_typ_nat.
    + intros c c' Hc. apply pb_per_nat_top. apply (proj1 (Hrel _ _)) in Hc; exact Hc.
    + intros b b' Hb. apply (proj2 (Hrel _ _)). apply per_nat_neut; exact Hb.
  - (* pi *)
    destruct IHin as (Ta & Te & Tn).
    assert (Hv : forall s, in_rel (d_neut a (d_var s)) (d_neut a' (d_var s)))
      by (intros; apply Tn; apply per_bot_var).
    repeat split.
    + intros s. destruct (Ta s) as (A & HA1 & HA2).
      destruct (IHout _ _ (Hv s)) as (b & b' & e1 & e2 & Tb & _ & _).
      destruct (Tb (S s)) as (B0 & HB1 & HB2).
      eexists. split; eapply read_typ_pi; eassumption.
    + intros f f' Hf s. apply (proj1 (Hrel _ _)) in Hf.
      destruct (Ta s) as (A & HA1 & HA2).
      destruct (Hf _ _ (Hv s)) as (r & r' & ap1 & ap2 & Ro).
      destruct (IHout _ _ (Hv s)) as (b & b' & e1 & e2 & Tb & Tbe & Tbn).
      destruct (Tbe _ _ Ro (S s)) as (M & HM1 & HM2).
      eexists. split; eapply read_nf_fn; eassumption.
    + intros e e' Hb. apply (proj2 (Hrel _ _)). intros c c' Hc.
      destruct (IHout _ _ Hc) as (b & b' & e1 & e2 & Tb & Tbe & Tbn).
      eexists _, _. split; [apply eval_app_neut; exact e1 |]. split; [apply eval_app_neut; exact e2|].
      apply Tbn. intros s.
      destruct (Hb s) as (L & HL1 & HL2). destruct (Te _ _ Hc s) as (N & HN1 & HN2).
      eexists. split; apply read_ne_app; eassumption.
  - (* sigma *)
    destruct IHin as (Ta & Te & Tn).
    assert (Hv : forall s, in_rel (d_neut a (d_var s)) (d_neut a' (d_var s)))
      by (intros; apply Tn; apply per_bot_var).
    repeat split.
    + intros s. destruct (Ta s) as (A & HA1 & HA2).
      destruct (IHout _ _ (Hv s)) as (b & b' & e1 & e2 & Tb & _ & _).
      destruct (Tb (S s)) as (B0 & HB1 & HB2).
      eexists. split; eapply read_typ_sigma; eassumption.
    + intros p p' Hp s. apply (proj1 (Hrel _ _)) in Hp.
      destruct Hp as (m & m' & n & n' & f1 & f2 & s1 & s2 & Hm & Hn).
      destruct (Ta s) as (A & HA1 & HA2).
      destruct (IHout _ _ (Hv s)) as (b & b' & e1 & e2 & Tb & _ & _).
      destruct (Tb (S s)) as (B0 & HB1 & HB2).
      destruct (Te _ _ Hm s) as (M & HM1 & HM2).
      destruct (IHout _ _ Hm) as (bm & bm' & em1 & em2 & _ & Tbme & _).
      destruct (Tbme _ _ Hn s) as (N & HN1 & HN2).
      eexists. split; eapply read_nf_sigma; eassumption.
    + intros e e' Hb. apply (proj2 (Hrel _ _)).
      assert (Hc : in_rel (d_neut a (d_fst e)) (d_neut a' (d_fst e')))
        by (apply Tn; apply pb_per_bot_fst; exact Hb).
      destruct (IHout _ _ Hc) as (b & b' & e1 & e2 & Tb & Tbe & Tbn).
      exists (d_neut a (d_fst e)), (d_neut a' (d_fst e')), (d_neut b (d_snd e)), (d_neut b' (d_snd e')).
      repeat split.
      * apply eval_fst_neut.
      * apply eval_fst_neut.
      * apply eval_snd_neut; exact e1.
      * apply eval_snd_neut; exact e2.
      * exact Hc.
      * apply Tbn. apply pb_per_bot_snd; exact Hb.
  - (* eq *)
    destruct IHin as (Ta & Te & Tn).
    repeat split.
    + intros s. destruct (Ta s) as (A & HA1 & HA2).
      destruct (Te _ _ h1 s) as (M1 & HM1 & HM1').
      destruct (Te _ _ h2 s) as (M2 & HM2 & HM2').
      eexists. split; apply read_typ_eq; eassumption.
    + intros c c' Hc s. apply (proj1 (Hrel _ _)) in Hc.
      destruct Hc as [n n' Hn _ _ | a0 a1 c0 c1 Hb].
      * destruct (Ta s) as (A & HA1 & HA2). destruct (Te _ _ Hn s) as (M & HM1 & HM2).
        eexists. split; apply read_nf_refl; eassumption.
      * destruct (Hb s) as (L & H1 & H2). eexists. split; apply read_nf_eq_neut; eassumption.
    + intros b b' Hb. apply (proj2 (Hrel _ _)). apply per_eq_neut. exact Hb.
  - (* neut *)
    repeat split.
    + intros s. destruct (Hbot s) as (L & H1 & H2). eexists. split; apply read_typ_neut; eassumption.
    + intros c c' Hc s. apply (proj1 (Hrel _ _)) in Hc.
      destruct Hc as [a0 a1 c0 c1 Hc]. destruct (Hc s) as (L & H1 & H2).
      eexists. split; apply read_nf_neut; eassumption.
    + intros b0 b0' Hb. apply (proj2 (Hrel _ _)). apply per_ne_intro. exact Hb.
Qed.

Lemma per_univ_elem_realize : forall i R a a',
    per_univ_elem i R a a' ->
    per_top_typ a a' /\
    (forall c c', R c c' -> per_top (d_dom a c) (d_dom a' c')) /\
    (forall b b', per_bot b b' -> R (d_neut a b) (d_neut a' b')).
Proof. exact pb_realize_lvl. Qed.

Lemma initial_env_exists : forall Γ, sem_ctx Γ Γ -> exists ρ, initial_env Γ ρ /\ ctx_rel Γ Γ ρ ρ.
Proof.
  induction Γ as [|A Γ IH]; intros Hs.
  - exists empty_env. split; [constructor | simpl; trivial].
  - destruct Hs as [Hs (i0 & HA)]. destruct (IH Hs) as (ρ & Hi & Hr).
    destruct (HA _ _ Hr) as (R & a & a' & e1 & e2 & Hu).
    assert (a' = a) by (eapply eval_exp_det; eassumption). subst a'.
    exists (extend_env ρ (d_neut a (d_var (length Γ)))). split.
    + econstructor; eassumption.
    + simpl. split.
      * exact Hr.
      * exists i0, R. split.
        -- exists a, a. repeat split; assumption.
        -- apply (proj2 (proj2 (per_univ_elem_realize _ _ _ _ Hu))). apply per_bot_var.
Qed.

(* ======== PERAlg.v ======== *)
From Stdlib Require Import Lia Wf_nat Relations.Relation_Definitions.
Generalizable All Variables.

Definition pa_core (i : nat) : relation domain -> domain -> domain -> Prop :=
  per_univ_elem_core i (fun j _ => per_univ j).

Lemma pa_unfold : forall i R a a', per_univ_elem i R a a' <-> pa_core i R a a'.
Proof.
  intros. rewrite per_univ_elem_equation_1. reflexivity.
Qed.

Section pa_ind_sec.
Variable P : nat -> relation domain -> domain -> domain -> Prop.
Variable i : nat.
Hypothesis Hu : forall j (H : j < i) R, rel_equiv R (per_univ j) -> P i R (d_univ j) (d_univ j).
Hypothesis Hn : forall R, rel_equiv R per_nat -> P i R d_nat d_nat.
Hypothesis Hp : forall a a' ρ ρ' B B' in_rel out_rel R,
    pa_core i in_rel a a' -> P i in_rel a a' ->
    (forall c c', in_rel c c' -> exists b b', {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\
       pa_core i (out_rel c c') b b' /\ P i (out_rel c c') b b') ->
    rel_equiv R (per_func in_rel out_rel) -> P i R (d_pi a ρ B) (d_pi a' ρ' B').
Hypothesis Hs : forall a a' ρ ρ' B B' in_rel out_rel R,
    pa_core i in_rel a a' -> P i in_rel a a' ->
    (forall c c', in_rel c c' -> exists b b', {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\
       pa_core i (out_rel c c') b b' /\ P i (out_rel c c') b b') ->
    rel_equiv R (per_sigma in_rel out_rel) -> P i R (d_sigma a ρ B) (d_sigma a' ρ' B').
Hypothesis He : forall a a' m1 m1' m2 m2' in_rel R,
    pa_core i in_rel a a' -> P i in_rel a a' -> in_rel m1 m1' -> in_rel m2 m2' ->
    rel_equiv R (per_eq in_rel m1 m2) -> P i R (d_eq a m1 m2) (d_eq a' m1' m2').
Hypothesis Hne : forall a a' b b' R, per_bot b b' -> rel_equiv R per_ne -> P i R (d_neut a b) (d_neut a' b').

Fixpoint pa_core_ind R a a' (H : pa_core i R a a') : P i R a a'.
Proof.
  unfold pa_core in H.
  destruct H as [j Hj R Hr | R Hr | a a' ρ ρ' B B' in_rel out_rel R H1 H2 H3 | a a' ρ ρ' B B' in_rel out_rel R H1 H2 H3
    | a a' m1 m1' m2 m2' in_rel R H1 H2 H3 H4 | a a' b b' R H1 H2].
  - apply Hu; assumption.
  - apply Hn; assumption.
  - refine (Hp _ _ _ _ _ _ _ _ _ H1 (pa_core_ind _ _ _ H1) _ H3).
    intros c c' Hc. destruct (H2 c c' Hc) as (b & b' & e1 & e2 & d).
    exists b, b'. exact (conj e1 (conj e2 (conj d (pa_core_ind _ _ _ d)))).
  - refine (Hs _ _ _ _ _ _ _ _ _ H1 (pa_core_ind _ _ _ H1) _ H3).
    intros c c' Hc. destruct (H2 c c' Hc) as (b & b' & e1 & e2 & d).
    exists b, b'. exact (conj e1 (conj e2 (conj d (pa_core_ind _ _ _ d)))).
  - eapply He; try eassumption. apply pa_core_ind. exact H1.
  - eapply Hne; eassumption.
Defined.
End pa_ind_sec.

(* ---------- tactics / small helpers ---------- *)
Ltac pa_det_step :=
  match goal with
  | H1 : eval_exp ?M ?ρ ?m, H2 : eval_exp ?M ?ρ ?m' |- _ =>
      assert_fails (constr_eq m m');
      let E := fresh "E" in
      assert (E : m' = m) by (eapply eval_exp_det; [exact H2 | exact H1]);
      rewrite E in *; clear E
  | H1 : eval_app ?f ?a ?m, H2 : eval_app ?f ?a ?m' |- _ =>
      assert_fails (constr_eq m m');
      let E := fresh "E" in
      assert (E : m' = m) by (eapply eval_app_det; [exact H2 | exact H1]);
      rewrite E in *; clear E
  | H1 : eval_fst ?f ?m, H2 : eval_fst ?f ?m' |- _ =>
      assert_fails (constr_eq m m');
      let E := fresh "E" in
      assert (E : m' = m) by (eapply eval_fst_det; [exact H2 | exact H1]);
      rewrite E in *; clear E
  | H1 : eval_snd ?f ?m, H2 : eval_snd ?f ?m' |- _ =>
      assert_fails (constr_eq m m');
      let E := fresh "E" in
      assert (E : m' = m) by (eapply eval_snd_det; [exact H2 | exact H1]);
      rewrite E in *; clear E
  end.
Ltac pa_det := repeat pa_det_step.

Lemma pa_re_refl : forall R, rel_equiv R R.
Proof. unfold rel_equiv; intros; reflexivity. Qed.
Lemma pa_re_sym : forall R R', rel_equiv R R' -> rel_equiv R' R.
Proof. unfold rel_equiv; intros R R' H m m'; symmetry; apply H. Qed.
Lemma pa_re_trans : forall R R' R'', rel_equiv R R' -> rel_equiv R' R'' -> rel_equiv R R''.
Proof. unfold rel_equiv; intros R R' R'' H1 H2 m m'; rewrite H1; apply H2. Qed.
#[local] Hint Resolve pa_re_refl : pa_db.

Definition pa_flip (R : relation domain) : relation domain := fun m m' => R m' m.

Lemma pa_per_nat_sym : forall m m', per_nat m m' -> per_nat m' m.
Proof.
  intros m m' H. induction H; constructor; auto using per_bot_sym.
Qed.
Lemma pa_per_nat_trans : forall m m' m'', per_nat m m' -> per_nat m' m'' -> per_nat m m''.
Proof.
  intros m m' m'' H. revert m''. induction H; intros m'' H2; inversion H2; subst; try constructor; eauto using per_bot_trans.
Qed.
Lemma pa_per_ne_sym : forall m m', per_ne m m' -> per_ne m' m.
Proof. intros m m' H. inversion H; subst. constructor; auto using per_bot_sym. Qed.
Lemma pa_per_ne_trans : forall m m' m'', per_ne m m' -> per_ne m' m'' -> per_ne m m''.
Proof. intros m m' m'' H H2. inversion H; subst. inversion H2; subst. constructor; eauto using per_bot_trans. Qed.

(* ---------- morphism ---------- *)
Lemma pa_core_morph : forall i R R' a a', pa_core i R a a' -> rel_equiv R R' -> pa_core i R' a a'.
Proof.
  intros i R R' a a' H He. unfold pa_core in *.
  destruct H as [j Hj R Hr | R Hr | a a' ρ ρ' B B' in_rel out_rel R H1 H2 H3 | a a' ρ ρ' B B' in_rel out_rel R H1 H2 H3
    | a a' m1 m1' m2 m2' in_rel R H1 H2 H3 H4 | a a' b b' R H1 H2];
  [ apply pue_univ | apply pue_nat | eapply pue_pi | eapply pue_sigma | eapply pue_eq | apply pue_neut ];
  try eassumption;
  (eapply pa_re_trans; [apply pa_re_sym; exact He | assumption]).
Qed.

Lemma per_univ_elem_morphism : forall i R R' a a',
    per_univ_elem i R a a' -> rel_equiv R R' -> per_univ_elem i R' a a'.
Proof.
  intros i R R' a a' H He. apply pa_unfold in H. apply pa_unfold. eauto using pa_core_morph.
Qed.

(* ---------- cumulativity ---------- *)
Lemma pa_core_cumu : forall i R a a', pa_core i R a a' -> forall j, i <= j -> pa_core j R a a'.
Proof.
  intros i R a a' H.
  refine (pa_core_ind (fun i R a a' => forall k, i <= k -> pa_core k R a a') i _ _ _ _ _ _ R a a' H);
    clear H; unfold pa_core.
  - intros j Hj R0 Hr k Hk. assert (Hjk : j < k) by lia. eapply pue_univ with (H := Hjk); assumption.
  - intros R0 Hr k Hk. apply pue_nat; assumption.
  - intros a0 a0' ρ ρ' B B' in_rel out_rel R0 H0 IH0 H1 H2 k Hk.
    eapply pue_pi; [ apply IH0; assumption | | eassumption ].
    intros c c' Hc. destruct (H1 c c' Hc) as (b & b' & e1 & e2 & d & IH).
    exists b, b'. split; [|split]; auto.
  - intros a0 a0' ρ ρ' B B' in_rel out_rel R0 H0 IH0 H1 H2 k Hk.
    eapply pue_sigma; [ apply IH0; assumption | | eassumption ].
    intros c c' Hc. destruct (H1 c c' Hc) as (b & b' & e1 & e2 & d & IH).
    exists b, b'. split; [|split]; auto.
  - intros a0 a0' m1 m1' m2 m2' in_rel R0 H0 IH0 H1 H2 H3 k Hk.
    eapply pue_eq; [ apply IH0; assumption | eassumption | eassumption | eassumption ].
  - intros. eapply pue_neut; eassumption.
Qed.

Lemma per_univ_elem_cumu : forall i j R a a',
    per_univ_elem i R a a' -> i <= j -> per_univ_elem j R a a'.
Proof.
  intros. apply pa_unfold. eapply pa_core_cumu; [|eassumption]. apply pa_unfold. assumption.
Qed.

(* ---------- congruence of the element relations ---------- *)
Lemma pa_per_func_cong : forall in1 in2 out1 out2,
    rel_equiv in1 in2 -> (forall c c', in1 c c' -> rel_equiv (out1 c c') (out2 c c')) ->
    rel_equiv (per_func in1 out1) (per_func in2 out2).
Proof.
  intros in1 in2 out1 out2 Hin Hout f f'. unfold per_func. split.
  - intros H c c' Hc. apply Hin in Hc. destruct (H c c' Hc) as (r & r' & e1 & e2 & o).
    exists r, r'. split; [|split]; auto. apply (Hout c c' Hc). assumption.
  - intros H c c' Hc. destruct (H c c' (proj1 (Hin c c') Hc)) as (r & r' & e1 & e2 & o).
    exists r, r'. split; [|split]; auto. apply (Hout c c' Hc). assumption.
Qed.
Lemma pa_per_sigma_cong : forall in1 in2 out1 out2,
    rel_equiv in1 in2 -> (forall c c', in1 c c' -> rel_equiv (out1 c c') (out2 c c')) ->
    rel_equiv (per_sigma in1 out1) (per_sigma in2 out2).
Proof.
  intros in1 in2 out1 out2 Hin Hout f f'. unfold per_sigma. split.
  - intros (m & m' & n & n' & e1 & e2 & e3 & e4 & i1 & o1). exists m, m', n, n'.
    repeat split; auto. apply Hin; auto. apply (Hout m m' i1); auto.
  - intros (m & m' & n & n' & e1 & e2 & e3 & e4 & i1 & o1). exists m, m', n, n'.
    assert (i0 : in1 m m') by (apply Hin; auto).
    repeat split; auto. apply (Hout m m' i0); auto.
Qed.
Lemma pa_per_eq_cong : forall in1 in2 m1 m2,
    rel_equiv in1 in2 -> rel_equiv (per_eq in1 m1 m2) (per_eq in2 m1 m2).
Proof.
  intros in1 in2 m1 m2 Hin x y. split; intros H; inversion H; subst.
  - constructor; apply Hin; auto.
  - apply per_eq_neut; auto.
  - constructor; apply Hin; auto.
  - apply per_eq_neut; auto.
Qed.

(* ---------- right irrelevance (core level) ---------- *)
Lemma pa_RI : forall i R a a', pa_core i R a a' -> forall j R' a'', pa_core j R' a a'' -> rel_equiv R R'.
Proof.
  intros i R a a' H.
  refine (pa_core_ind (fun i R a a' => forall j R' a'', pa_core j R' a a'' -> rel_equiv R R') i _ _ _ _ _ _ R a a' H);
    clear H; unfold pa_core.
  - intros j Hj R0 Hr k R' a'' H2. inversion H2; subst.
    eapply pa_re_trans; [exact Hr | apply pa_re_sym; eassumption].
  - intros R0 Hr k R' a'' H2. inversion H2; subst.
    eapply pa_re_trans; [exact Hr | apply pa_re_sym; eassumption].
  - intros a0 a0' ρ ρ' B B' in_rel out_rel R0 Hin IHin Hf He k R' a'' H2.
    inversion H2 as [| | a1 a1' ρ1 ρ1' B1 B1' in1 out1 R1 Hin1 Hf1 He1 | | |]; subst.
    pose proof (IHin _ _ _ Hin1) as Hr.
    eapply pa_re_trans; [exact He | eapply pa_re_trans; [ | apply pa_re_sym; exact He1]].
    apply pa_per_func_cong; [assumption|].
    intros c c' Hc.
    destruct (Hf c c' Hc) as (b & b' & e1 & e2 & d & IH).
    destruct (Hf1 c c' (proj1 (Hr c c') Hc)) as (b1 & b1' & e1' & e2' & d1).
    pa_det. eapply IH. exact d1.
  - intros a0 a0' ρ ρ' B B' in_rel out_rel R0 Hin IHin Hf He k R' a'' H2.
    inversion H2 as [| | | a1 a1' ρ1 ρ1' B1 B1' in1 out1 R1 Hin1 Hf1 He1 | |]; subst.
    pose proof (IHin _ _ _ Hin1) as Hr.
    eapply pa_re_trans; [exact He | eapply pa_re_trans; [ | apply pa_re_sym; exact He1]].
    apply pa_per_sigma_cong; [assumption|].
    intros c c' Hc.
    destruct (Hf c c' Hc) as (b & b' & e1 & e2 & d & IH).
    destruct (Hf1 c c' (proj1 (Hr c c') Hc)) as (b1 & b1' & e1' & e2' & d1).
    pa_det. eapply IH. exact d1.
  - intros a0 a0' m1 m1' m2 m2' in_rel R0 Hin IHin H1 H2 He k R' a'' H3.
    inversion H3 as [| | | | a1 a1' m3 m3' m4 m4' in1 R1 Hin1 H4 H5 He1 |]; subst.
    pose proof (IHin _ _ _ Hin1) as Hr.
    eapply pa_re_trans; [exact He | eapply pa_re_trans; [ | apply pa_re_sym; exact He1]].
    apply pa_per_eq_cong; assumption.
  - intros a0 a0' b b' R0 H1 H2 k R' a'' H3. inversion H3 as [| | | | | a1 a1' b1 b1' R1 H4 H5]; subst.
    eapply pa_re_trans; [exact H2 | apply pa_re_sym; exact H5].
Qed.

(* ---------- the main invariant ---------- *)
Definition pa_Q (i : nat) (R : relation domain) (a a' : domain) : Prop :=
  pa_core i (pa_flip R) a' a /\
  (forall m m', R m m' -> R m' m) /\
  (forall m m' m'', R m m' -> R m' m'' -> R m m'') /\
  (forall R' a'', pa_core i R' a' a'' -> pa_core i R a a'').

Definition pa_lvl (k : nat) : Prop := forall R a a', pa_core k R a a' -> pa_Q k R a a'.

Lemma pa_sym_equiv : forall R, (forall m m', R m m' -> R m' m) -> rel_equiv R (pa_flip R).
Proof. intros R H m m'; split; apply H. Qed.

Lemma pa_flip_re : forall R R', rel_equiv (pa_flip R) (pa_flip R') -> rel_equiv R R'.
Proof. intros R R' H m m'. exact (H m' m). Qed.

Lemma pa_Q_in_equiv : forall i in_rel a a' in2 a2,
    pa_Q i in_rel a a' -> pa_core i in2 a' a2 -> rel_equiv in_rel in2.
Proof.
  intros i in_rel a a' in2 a2 (QS & QE & QTr & QT) H.
  eapply pa_re_trans; [apply pa_sym_equiv; exact QE|].
  eapply pa_RI; eassumption.
Qed.

(* ----- universes ----- *)
Lemma pa_univ_sym : forall k, pa_lvl k -> forall A B, per_univ k A B -> per_univ k B A.
Proof.
  intros k Hk A B (R & H). apply pa_unfold in H. destruct (Hk _ _ _ H) as (QS & _).
  exists (pa_flip R). apply pa_unfold. exact QS.
Qed.
Lemma pa_univ_trans : forall k, pa_lvl k -> forall A B C, per_univ k A B -> per_univ k B C -> per_univ k A C.
Proof.
  intros k Hk A B C (R & H) (R' & H'). apply pa_unfold in H. apply pa_unfold in H'.
  destruct (Hk _ _ _ H) as (_ & _ & _ & QT).
  exists R. apply pa_unfold. eapply QT. exact H'.
Qed.

Lemma pa_Q_univ : forall i j (Hj : j < i) R, pa_lvl j -> rel_equiv R (per_univ j) -> pa_Q i R (d_univ j) (d_univ j).
Proof.
  intros i j Hj R Hl Hr.
  assert (Hs : forall m m', R m m' -> R m' m).
  { intros m m' H. apply Hr in H. apply Hr. eapply pa_univ_sym; eauto. }
  assert (Ht : forall m m' m'', R m m' -> R m' m'' -> R m m'').
  { intros m m' m'' H1 H2. apply Hr in H1. apply Hr in H2. apply Hr. eapply pa_univ_trans; eauto. }
  unfold pa_Q. repeat split; auto.
  - unfold pa_core. eapply pue_univ with (H := Hj).
    eapply pa_re_trans; [ apply pa_re_sym; apply pa_sym_equiv; exact Hs | exact Hr ].
  - intros R' a'' H. unfold pa_core in *. inversion H; subst.
    eapply pue_univ with (H := Hj). exact Hr.
Qed.

(* ----- nat ----- *)
Lemma pa_Q_nat : forall i R, rel_equiv R per_nat -> pa_Q i R d_nat d_nat.
Proof.
  intros i R Hr.
  assert (Hs : forall m m', R m m' -> R m' m).
  { intros m m' H. apply Hr in H. apply Hr. apply pa_per_nat_sym. auto. }
  assert (Ht : forall m m' m'', R m m' -> R m' m'' -> R m m'').
  { intros m m' m'' H1 H2. apply Hr in H1. apply Hr in H2. apply Hr. eapply pa_per_nat_trans; eauto. }
  unfold pa_Q. repeat split; auto.
  - unfold pa_core. apply pue_nat.
    eapply pa_re_trans; [ apply pa_re_sym; apply pa_sym_equiv; exact Hs | exact Hr ].
  - intros R' a'' H. unfold pa_core in *. inversion H; subst. apply pue_nat. exact Hr.
Qed.

(* ----- neutrals ----- *)
Lemma pa_Q_neut : forall i a a' b b' R, per_bot b b' -> rel_equiv R per_ne -> pa_Q i R (d_neut a b) (d_neut a' b').
Proof.
  intros i a a' b b' R Hb Hr.
  assert (Hs : forall m m', R m m' -> R m' m).
  { intros m m' H. apply Hr in H. apply Hr. apply pa_per_ne_sym. auto. }
  assert (Ht : forall m m' m'', R m m' -> R m' m'' -> R m m'').
  { intros m m' m'' H1 H2. apply Hr in H1. apply Hr in H2. apply Hr. eapply pa_per_ne_trans; eauto. }
  unfold pa_Q. repeat split; auto.
  - unfold pa_core. apply pue_neut; [apply per_bot_sym; auto|].
    eapply pa_re_trans; [ apply pa_re_sym; apply pa_sym_equiv; exact Hs | exact Hr ].
  - intros R' a'' H. unfold pa_core in *. inversion H; subst.
    apply pue_neut; [ eapply per_bot_trans; eauto | exact Hr ].
Qed.

(* ----- Eq ----- *)
Lemma pa_per_eq_flip : forall in_rel m1 m1' m2 m2',
    (forall m m', in_rel m m' -> in_rel m' m) -> (forall m m' m'', in_rel m m' -> in_rel m' m'' -> in_rel m m'') ->
    in_rel m1 m1' -> in_rel m2 m2' ->
    rel_equiv (pa_flip (per_eq in_rel m1 m2)) (per_eq (pa_flip in_rel) m1' m2').
Proof.
  intros in_rel m1 m1' m2 m2' Hs Ht H1 H2 x y. unfold pa_flip. split; intros H; inversion H; subst.
  - constructor; unfold pa_flip; eauto.
  - apply per_eq_neut; apply per_bot_sym; auto.
  - constructor; unfold pa_flip in *; eauto.
  - apply per_eq_neut; apply per_bot_sym; auto.
Qed.

Lemma pa_flip_cong : forall R R', rel_equiv R R' -> rel_equiv (pa_flip R) (pa_flip R').
Proof. intros R R' H m m'. exact (H m' m). Qed.

Lemma pa_Q_eq : forall i a a' m1 m1' m2 m2' in_rel R,
    pa_core i in_rel a a' -> pa_Q i in_rel a a' -> in_rel m1 m1' -> in_rel m2 m2' ->
    rel_equiv R (per_eq in_rel m1 m2) -> pa_Q i R (d_eq a m1 m2) (d_eq a' m1' m2').
Proof.
  intros i a a' m1 m1' m2 m2' in_rel R Hin HQ H1 H2 Hr.
  pose proof HQ as (QS & Hs & Ht & QT).
  assert (Hs' : forall m m', R m m' -> R m' m).
  { intros x y H. apply Hr in H. apply Hr. inversion H; subst.
    - constructor; eauto.
    - apply per_eq_neut. apply per_bot_sym; auto. }
  assert (Ht' : forall m m' m'', R m m' -> R m' m'' -> R m m'').
  { intros x y z Hxy Hyz. apply Hr in Hxy. apply Hr in Hyz. apply Hr.
    inversion Hxy; subst; inversion Hyz; subst.
    - constructor; eauto.
    - apply per_eq_neut. eapply per_bot_trans; eauto. }
  unfold pa_Q. repeat split; auto.
  - unfold pa_core. eapply pue_eq; [ exact QS | | | ].
    + apply Hs; auto.
    + apply Hs; auto.
    + eapply pa_re_trans; [ apply pa_flip_cong; exact Hr | ].
      apply pa_per_eq_flip; auto.
  - intros R' a'' H. unfold pa_core in H.
    inversion H as [| | | | a1 a1' m3 m3' m4 m4' in1 R1 Hin1 H4 H5 He1 |]; subst.
    pose proof (pa_Q_in_equiv _ _ _ _ _ _ HQ Hin1) as Heq.
    unfold pa_core. eapply pue_eq with (in_rel := in_rel); [ eapply QT; exact Hin1 | | | exact Hr ].
    + eapply Ht; [exact H1 | apply Heq; exact H4].
    + eapply Ht; [exact H2 | apply Heq; exact H5].
Qed.

(* ----- Pi and Sigma ----- *)
Definition pa_fam (i : nat) (in_rel : relation domain) (out_rel : domain -> domain -> relation domain)
  (B : exp) (ρ : env) (B' : exp) (ρ' : env) : Prop :=
  forall c c', in_rel c c' -> exists b b', {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\
    pa_core i (out_rel c c') b b' /\ pa_Q i (out_rel c c') b b'.

Lemma pa_fam_irrel : forall i in_rel out_rel B ρ B' ρ' x y x' y',
    pa_fam i in_rel out_rel B ρ B' ρ' -> in_rel x y -> in_rel x' y' -> in_rel x y' ->
    rel_equiv (out_rel x y) (out_rel x' y').
Proof.
  intros i in_rel out_rel B ρ B' ρ' x y x' y' Hf Hxy Hxy' Hxy''.
  destruct (Hf x y Hxy) as (b1 & b1' & e1 & e1' & d1 & Q1).
  destruct (Hf x y' Hxy'') as (b2 & b2' & e2 & e2' & d2 & Q2).
  destruct (Hf x' y' Hxy') as (b3 & b3' & e3 & e3' & d3 & Q3).
  pa_det.
  eapply pa_re_trans.
  - eapply pa_RI; [exact d1 | exact d2].
  - apply pa_flip_re. eapply pa_RI; [exact (proj1 Q2) | exact (proj1 Q3)].
Qed.

Lemma pa_fam_irrel' : forall i in_rel out_rel B ρ B' ρ' x y x' y' r r',
    pa_fam i in_rel out_rel B ρ B' ρ' -> in_rel x y -> in_rel x' y' -> in_rel x y' ->
    out_rel x y r r' -> out_rel x' y' r r'.
Proof. intros. exact (proj1 (pa_fam_irrel i in_rel out_rel B ρ B' ρ' x y x' y' H H0 H1 H2 r r') H3). Qed.

Lemma pa_fam_out_sym : forall i in_rel out_rel B ρ B' ρ' c c' r r',
    pa_fam i in_rel out_rel B ρ B' ρ' -> in_rel c c' -> out_rel c c' r r' -> out_rel c c' r' r.
Proof.
  intros i in_rel out_rel B ρ B' ρ' c c' r r' Hf Hc H.
  destruct (Hf c c' Hc) as (b & b' & e1 & e2 & d & (_ & Hs & _)). auto.
Qed.
Lemma pa_fam_out_trans : forall i in_rel out_rel B ρ B' ρ' c c' r r' r'',
    pa_fam i in_rel out_rel B ρ B' ρ' -> in_rel c c' -> out_rel c c' r r' -> out_rel c c' r' r'' -> out_rel c c' r r''.
Proof.
  intros i in_rel out_rel B ρ B' ρ' c c' r r' r'' Hf Hc H H'.
  destruct (Hf c c' Hc) as (b & b' & e1 & e2 & d & (_ & _ & Ht & _)). eauto.
Qed.

Lemma pa_Q_pi : forall i a a' ρ ρ' B B' in_rel out_rel R,
    pa_core i in_rel a a' -> pa_Q i in_rel a a' -> pa_fam i in_rel out_rel B ρ B' ρ' ->
    rel_equiv R (per_func in_rel out_rel) -> pa_Q i R (d_pi a ρ B) (d_pi a' ρ' B').
Proof.
  intros i a a' ρ ρ' B B' in_rel out_rel R Hin HQ Hf Hr.
  pose proof HQ as (QS & Hs & Ht & QT).
  assert (Hrefl : forall c c', in_rel c c' -> in_rel c c) by (intros c c' H; eauto).
  assert (Hsym : forall f f', per_func in_rel out_rel f f' -> per_func in_rel out_rel f' f).
  { intros f f' H c c' Hc. destruct (H c' c (Hs _ _ Hc)) as (r & r' & e1 & e2 & o).
    exists r', r. split; [|split]; auto.
    pose proof (pa_fam_out_sym _ _ _ _ _ _ _ _ _ _ _ Hf (Hs _ _ Hc) o) as o0; clear o; rename o0 into o.
    exact (pa_fam_irrel' _ _ _ _ _ _ _ c' c c c' _ _ Hf (Hs _ _ Hc) Hc (Hrefl _ _ (Hs _ _ Hc)) o). }
  assert (Htr : forall f f' f'', per_func in_rel out_rel f f' -> per_func in_rel out_rel f' f'' ->
                  per_func in_rel out_rel f f'').
  { intros f f' f'' H1 H2 c c'' Hc.
    destruct (H1 c c (Hrefl _ _ Hc)) as (r & r1 & e1 & e2 & o1).
    destruct (H2 c c'' Hc) as (r1' & r'' & e2' & e3 & o2). pa_det.
    exists r, r''. split; [|split]; auto.
    eapply pa_fam_out_trans; [exact Hf | exact Hc | | exact o2].
    exact (pa_fam_irrel' _ _ _ _ _ _ _ c c c c'' _ _ Hf (Hrefl _ _ Hc) Hc Hc o1). }
  assert (Hs' : forall m m', R m m' -> R m' m).
  { intros x y H. apply Hr in H. apply Hr. auto. }
  assert (Ht' : forall m m' m'', R m m' -> R m' m'' -> R m m'').
  { intros x y z Hxy Hyz. apply Hr in Hxy. apply Hr in Hyz. apply Hr. eauto. }
  unfold pa_Q. repeat split; auto.
  - unfold pa_core. eapply pue_pi with (in_rel := pa_flip in_rel) (out_rel := fun c' c => pa_flip (out_rel c c')).
    + exact QS.
    + intros c' c Hc. destruct (Hf c c' Hc) as (b & b' & e1 & e2 & d & Q').
      exists b', b. split; [|split]; auto. exact (proj1 Q').
    + eapply pa_re_trans; [ apply pa_flip_cong; exact Hr | ].
      intros f f'. unfold pa_flip, per_func. split.
      * intros H c' c Hc. destruct (H c c' Hc) as (r & r' & e1 & e2 & o).
        exists r', r. auto.
      * intros H c c' Hc. destruct (H c' c Hc) as (r & r' & e1 & e2 & o).
        exists r', r. auto.
  - intros R' a'' H. unfold pa_core in H.
    inversion H as [| | a1 a1' ρ1 ρ1' B1 B1' in1 out1 R1 Hin1 Hf1 He1 | | |]; subst.
    pose proof (pa_Q_in_equiv _ _ _ _ _ _ HQ Hin1) as Heq.
    unfold pa_core. eapply pue_pi with (in_rel := in_rel) (out_rel := out_rel); [ eapply QT; exact Hin1 | | exact Hr ].
    intros c c'' Hc. destruct (Hf c c'' Hc) as (b & b' & e1 & e2 & d & Q1).
    assert (Hc'' : in1 c'' c'') by (apply Heq; eauto).
    destruct (Hf1 c'' c'' Hc'') as (b1' & b'' & e2' & e3 & d2). pa_det.
    exists b, b''. split; [|split]; auto.
    destruct Q1 as (_ & _ & _ & QT1). eapply QT1. exact d2.
Qed.

Lemma pa_Q_sigma : forall i a a' ρ ρ' B B' in_rel out_rel R,
    pa_core i in_rel a a' -> pa_Q i in_rel a a' -> pa_fam i in_rel out_rel B ρ B' ρ' ->
    rel_equiv R (per_sigma in_rel out_rel) -> pa_Q i R (d_sigma a ρ B) (d_sigma a' ρ' B').
Proof.
  intros i a a' ρ ρ' B B' in_rel out_rel R Hin HQ Hf Hr.
  pose proof HQ as (QS & Hs & Ht & QT).
  assert (Hrefl : forall c c', in_rel c c' -> in_rel c c) by (intros c c' H; eauto).
  assert (Hsym : forall f f', per_sigma in_rel out_rel f f' -> per_sigma in_rel out_rel f' f).
  { intros f f' (m & m' & n & n' & e1 & e2 & e3 & e4 & i1 & o).
    exists m', m, n', n. repeat split; auto.
    pose proof (pa_fam_out_sym _ _ _ _ _ _ _ _ _ _ _ Hf i1 o) as o0; clear o; rename o0 into o.
    exact (pa_fam_irrel' _ _ _ _ _ _ _ m m' m' m _ _ Hf i1 (Hs _ _ i1) (Hrefl _ _ i1) o). }
  assert (Htr : forall f f' f'', per_sigma in_rel out_rel f f' -> per_sigma in_rel out_rel f' f'' ->
                  per_sigma in_rel out_rel f f'').
  { intros f f' f'' (m & m' & n & n' & e1 & e2 & e3 & e4 & i1 & o1)
      (m2 & m'' & n2 & n'' & e1' & e5 & e3' & e6 & i2 & o2). pa_det.
    assert (i3 : in_rel m m'') by eauto.
    exists m, m'', n, n''. repeat split; auto.
    eapply pa_fam_out_trans; [exact Hf | exact i3 | | ].
    - exact (pa_fam_irrel' _ _ _ _ _ _ _ m m' m m'' _ _ Hf i1 i3 i3 o1).
    - exact (pa_fam_irrel' _ _ _ _ _ _ _ m' m'' m m'' _ _ Hf i2 i3 i2 o2). }
  assert (Hs' : forall m m', R m m' -> R m' m).
  { intros x y H. apply Hr in H. apply Hr. auto. }
  assert (Ht' : forall m m' m'', R m m' -> R m' m'' -> R m m'').
  { intros x y z Hxy Hyz. apply Hr in Hxy. apply Hr in Hyz. apply Hr. eauto. }
  unfold pa_Q. repeat split; auto.
  - unfold pa_core. eapply pue_sigma with (in_rel := pa_flip in_rel) (out_rel := fun c' c => pa_flip (out_rel c c')).
    + exact QS.
    + intros c' c Hc. destruct (Hf c c' Hc) as (b & b' & e1 & e2 & d & Q').
      exists b', b. split; [|split]; auto. exact (proj1 Q').
    + eapply pa_re_trans; [ apply pa_flip_cong; exact Hr | ].
      intros f f'. unfold pa_flip, per_sigma. split.
      * intros (m & m' & n & n' & e1 & e2 & e3 & e4 & i1 & o).
        exists m', m, n', n. repeat split; assumption.
      * intros (m & m' & n & n' & e1 & e2 & e3 & e4 & i1 & o).
        exists m', m, n', n. repeat split; assumption.
  - intros R' a'' H. unfold pa_core in H.
    inversion H as [| | | a1 a1' ρ1 ρ1' B1 B1' in1 out1 R1 Hin1 Hf1 He1 | |]; subst.
    pose proof (pa_Q_in_equiv _ _ _ _ _ _ HQ Hin1) as Heq.
    unfold pa_core. eapply pue_sigma with (in_rel := in_rel) (out_rel := out_rel); [ eapply QT; exact Hin1 | | exact Hr ].
    intros c c'' Hc. destruct (Hf c c'' Hc) as (b & b' & e1 & e2 & d & Q1).
    assert (Hc'' : in1 c'' c'') by (apply Heq; eauto).
    destruct (Hf1 c'' c'' Hc'') as (b1' & b'' & e2' & e3 & d2). pa_det.
    exists b, b''. split; [|split]; auto.
    destruct Q1 as (_ & _ & _ & QT1). eapply QT1. exact d2.
Qed.

Lemma pa_main : forall i, pa_lvl i.
Proof.
  intros i. induction i as [i IH] using lt_wf_ind.
  intros R a a' H.
  refine (pa_core_ind (fun i R a a' => pa_Q i R a a') i _ _ _ _ _ _ R a a' H); clear H.
  - intros j Hj R0 Hr. exact (pa_Q_univ _ _ Hj _ (IH j Hj) Hr).
  - intros R0 Hr. apply pa_Q_nat; assumption.
  - intros a0 a0' ρ ρ' B B' in_rel out_rel R0 Hin IHin Hf He. eapply pa_Q_pi; eassumption.
  - intros a0 a0' ρ ρ' B B' in_rel out_rel R0 Hin IHin Hf He. eapply pa_Q_sigma; eassumption.
  - intros a0 a0' m1 m1' m2 m2' in_rel R0 Hin IHin H1 H2 He. eapply pa_Q_eq; eassumption.
  - intros a0 a0' b b' R0 H1 H2. apply pa_Q_neut; assumption.
Qed.

(* ================= B. PER algebra ================= *)
Lemma per_univ_elem_sym : forall i R a a',
    per_univ_elem i R a a' -> per_univ_elem i (fun m m' => R m' m) a' a.
Proof.
  intros i R a a' H. apply pa_unfold in H. apply pa_unfold.
  destruct (pa_main i _ _ _ H) as (QS & _). exact QS.
Qed.
Lemma per_univ_elem_trans : forall i R R' a a' a'',
    per_univ_elem i R a a' -> per_univ_elem i R' a' a'' -> per_univ_elem i R a a''.
Proof.
  intros i R R' a a' a'' H H'. apply pa_unfold in H. apply pa_unfold in H'. apply pa_unfold.
  destruct (pa_main i _ _ _ H) as (_ & _ & _ & QT). eapply QT. exact H'.
Qed.
Lemma per_univ_elem_right_irrel : forall i j R R' a a' a'',
    per_univ_elem i R a a' -> per_univ_elem j R' a a'' -> rel_equiv R R'.
Proof.
  intros i j R R' a a' a'' H H'. apply pa_unfold in H. apply pa_unfold in H'. eapply pa_RI; eassumption.
Qed.
Lemma per_univ_elem_left_irrel : forall i j R R' a a' a'',
    per_univ_elem i R a a'' -> per_univ_elem j R' a' a'' -> rel_equiv R R'.
Proof.
  intros i j R R' a a' a'' H H'.
  apply per_univ_elem_sym in H. apply per_univ_elem_sym in H'.
  apply pa_flip_re. eapply per_univ_elem_right_irrel; eassumption.
Qed.
Lemma per_univ_elem_refl_l : forall i R a a', per_univ_elem i R a a' -> per_univ_elem i R a a.
Proof.
  intros i R a a' H. eapply per_univ_elem_trans; [exact H|]. apply per_univ_elem_sym. exact H.
Qed.
Lemma per_elem_sym : forall i R a a' m m', per_univ_elem i R a a' -> R m m' -> R m' m.
Proof.
  intros i R a a' m m' H H1. apply pa_unfold in H.
  destruct (pa_main i _ _ _ H) as (_ & Hs & _). auto.
Qed.
Lemma per_elem_trans : forall i R a a' m m' m'', per_univ_elem i R a a' -> R m m' -> R m' m'' -> R m m''.
Proof.
  intros i R a a' m m' m'' H H1 H2. apply pa_unfold in H.
  destruct (pa_main i _ _ _ H) as (_ & _ & Ht & _). eauto.
Qed.
Lemma per_univ_elem_refl_r : forall i R a a', per_univ_elem i R a a' -> per_univ_elem i R a' a'.
Proof.
  intros i R a a' H.
  pose proof (per_univ_elem_sym _ _ _ _ H) as H1.
  apply per_univ_elem_refl_l in H1.
  eapply per_univ_elem_morphism; [exact H1|].
  intros m m'. split; eapply per_elem_sym; eassumption.
Qed.

(* ================= C. clean inversion / introduction of type formers ================= *)
Definition fam_rel (i : nat) (B : exp) (ρ : env) (B' : exp) (ρ' : env) : domain -> domain -> relation domain :=
  fun c c' r r' => exists b b' R', {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\ per_univ_elem i R' b b' /\ R' r r'.

Lemma pa_fam_rel_equiv : forall i B ρ B' ρ' c c' b b' R',
    {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} -> per_univ_elem i R' b b' ->
    rel_equiv R' (fam_rel i B ρ B' ρ' c c').
Proof.
  intros i B ρ B' ρ' c c' b b' R' e1 e2 d r r'. split.
  - intros H. exists b, b', R'. auto.
  - intros (b0 & b0' & R0 & e1' & e2' & d0 & H0). pa_det.
    pose proof (per_univ_elem_right_irrel _ _ _ _ _ _ _ d d0) as Hq. apply Hq. exact H0.
Qed.

Lemma per_univ_elem_univ_inv : forall i R j a',
    per_univ_elem i R (d_univ j) a' -> a' = d_univ j /\ j < i /\ rel_equiv R (per_univ j).
Proof.
  intros i R j a' H. apply pa_unfold in H. unfold pa_core in H. inversion H; subst. auto.
Qed.
Lemma per_univ_elem_univ_intro : forall i j, j < i -> per_univ_elem i (per_univ j) (d_univ j) (d_univ j).
Proof.
  intros i j Hj. apply pa_unfold. unfold pa_core. eapply pue_univ with (H := Hj). apply pa_re_refl.
Qed.
Lemma per_univ_elem_nat_inv : forall i R a', per_univ_elem i R d_nat a' -> a' = d_nat /\ rel_equiv R per_nat.
Proof.
  intros i R a' H. apply pa_unfold in H. unfold pa_core in H. inversion H; subst. auto.
Qed.
Lemma per_univ_elem_nat_intro : forall i, per_univ_elem i per_nat d_nat d_nat.
Proof.
  intros i. apply pa_unfold. unfold pa_core. apply pue_nat. apply pa_re_refl.
Qed.

Lemma per_univ_elem_pi_inv : forall i R a ρ B a'',
    per_univ_elem i R (d_pi a ρ B) a'' ->
    exists a' ρ' B' in_rel, a'' = d_pi a' ρ' B' /\ per_univ_elem i in_rel a a' /\
      (forall c c', in_rel c c' -> exists b b' R', {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\ per_univ_elem i R' b b') /\
      rel_equiv R (per_func in_rel (fam_rel i B ρ B' ρ')).
Proof.
  intros i R a ρ B a'' H. apply pa_unfold in H. unfold pa_core in H.
  inversion H as [| | a1 a1' ρ1 ρ1' B1 B1' in1 out1 R1 Hin1 Hf1 He1 | | |]; subst.
  exists a1', ρ1', B1', in1. split; [reflexivity|]. split; [apply pa_unfold; exact Hin1|]. split.
  - intros c c' Hc. destruct (Hf1 c c' Hc) as (b & b' & e1 & e2 & d).
    exists b, b', (out1 c c'). split; [|split]; auto. apply pa_unfold. exact d.
  - eapply pa_re_trans; [exact He1|]. apply pa_per_func_cong; [apply pa_re_refl|].
    intros c c' Hc. destruct (Hf1 c c' Hc) as (b & b' & e1 & e2 & d).
    apply pa_fam_rel_equiv with (b := b) (b' := b'); auto. apply pa_unfold. exact d.
Qed.
Lemma per_univ_elem_pi_intro : forall i a a' ρ ρ' B B' in_rel,
    per_univ_elem i in_rel a a' ->
    (forall c c', in_rel c c' -> exists b b' R', {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\ per_univ_elem i R' b b') ->
    per_univ_elem i (per_func in_rel (fam_rel i B ρ B' ρ')) (d_pi a ρ B) (d_pi a' ρ' B').
Proof.
  intros i a a' ρ ρ' B B' in_rel Hin Hf. apply pa_unfold. unfold pa_core.
  eapply pue_pi with (in_rel := in_rel) (out_rel := fam_rel i B ρ B' ρ').
  - apply pa_unfold. exact Hin.
  - intros c c' Hc. destruct (Hf c c' Hc) as (b & b' & R' & e1 & e2 & d).
    exists b, b'. split; [|split]; auto. apply pa_unfold.
    eapply per_univ_elem_morphism; [exact d|]. eapply pa_fam_rel_equiv; eauto.
  - apply pa_re_refl.
Qed.
Lemma per_univ_elem_sigma_inv : forall i R a ρ B a'',
    per_univ_elem i R (d_sigma a ρ B) a'' ->
    exists a' ρ' B' in_rel, a'' = d_sigma a' ρ' B' /\ per_univ_elem i in_rel a a' /\
      (forall c c', in_rel c c' -> exists b b' R', {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\ per_univ_elem i R' b b') /\
      rel_equiv R (per_sigma in_rel (fam_rel i B ρ B' ρ')).
Proof.
  intros i R a ρ B a'' H. apply pa_unfold in H. unfold pa_core in H.
  inversion H as [| | | a1 a1' ρ1 ρ1' B1 B1' in1 out1 R1 Hin1 Hf1 He1 | |]; subst.
  exists a1', ρ1', B1', in1. split; [reflexivity|]. split; [apply pa_unfold; exact Hin1|]. split.
  - intros c c' Hc. destruct (Hf1 c c' Hc) as (b & b' & e1 & e2 & d).
    exists b, b', (out1 c c'). split; [|split]; auto. apply pa_unfold. exact d.
  - eapply pa_re_trans; [exact He1|]. apply pa_per_sigma_cong; [apply pa_re_refl|].
    intros c c' Hc. destruct (Hf1 c c' Hc) as (b & b' & e1 & e2 & d).
    apply pa_fam_rel_equiv with (b := b) (b' := b'); auto. apply pa_unfold. exact d.
Qed.
Lemma per_univ_elem_sigma_intro : forall i a a' ρ ρ' B B' in_rel,
    per_univ_elem i in_rel a a' ->
    (forall c c', in_rel c c' -> exists b b' R', {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\ per_univ_elem i R' b b') ->
    per_univ_elem i (per_sigma in_rel (fam_rel i B ρ B' ρ')) (d_sigma a ρ B) (d_sigma a' ρ' B').
Proof.
  intros i a a' ρ ρ' B B' in_rel Hin Hf. apply pa_unfold. unfold pa_core.
  eapply pue_sigma with (in_rel := in_rel) (out_rel := fam_rel i B ρ B' ρ').
  - apply pa_unfold. exact Hin.
  - intros c c' Hc. destruct (Hf c c' Hc) as (b & b' & R' & e1 & e2 & d).
    exists b, b'. split; [|split]; auto. apply pa_unfold.
    eapply per_univ_elem_morphism; [exact d|]. eapply pa_fam_rel_equiv; eauto.
  - apply pa_re_refl.
Qed.
Lemma per_univ_elem_eq_inv : forall i R a m1 m2 a'',
    per_univ_elem i R (d_eq a m1 m2) a'' ->
    exists a' m1' m2' in_rel, a'' = d_eq a' m1' m2' /\ per_univ_elem i in_rel a a' /\
      in_rel m1 m1' /\ in_rel m2 m2' /\ rel_equiv R (per_eq in_rel m1 m2).
Proof.
  intros i R a m1 m2 a'' H. apply pa_unfold in H. unfold pa_core in H.
  inversion H as [| | | | a1 a1' m3 m3' m4 m4' in1 R1 Hin1 H4 H5 He1 |]; subst.
  exists a1', m3', m4', in1. split; [reflexivity|]; split; [apply pa_unfold; exact Hin1|]; split; [assumption|]; split; assumption.
Qed.
Lemma per_univ_elem_eq_intro : forall i a a' m1 m1' m2 m2' in_rel,
    per_univ_elem i in_rel a a' -> in_rel m1 m1' -> in_rel m2 m2' ->
    per_univ_elem i (per_eq in_rel m1 m2) (d_eq a m1 m2) (d_eq a' m1' m2').
Proof.
  intros i a a' m1 m1' m2 m2' in_rel Hin H1 H2. apply pa_unfold. unfold pa_core.
  eapply pue_eq with (in_rel := in_rel); [apply pa_unfold; exact Hin | exact H1 | exact H2 | apply pa_re_refl].
Qed.
Lemma per_univ_elem_neut_inv : forall i R a b a'',
    per_univ_elem i R (d_neut a b) a'' ->
    exists a' b', a'' = d_neut a' b' /\ per_bot b b' /\ rel_equiv R per_ne.
Proof.
  intros i R a b a'' H. apply pa_unfold in H. unfold pa_core in H.
  inversion H; subst. eauto.
Qed.
Lemma per_univ_elem_neut_intro : forall i a a' b b', per_bot b b' -> per_univ_elem i per_ne (d_neut a b) (d_neut a' b').
Proof.
  intros i a a' b b' H. apply pa_unfold. unfold pa_core. apply pue_neut; [exact H | apply pa_re_refl].
Qed.

(* ================= E. environment PERs ================= *)
Lemma ctx_rel_sym : forall Γ Γ' ρ ρ', ctx_rel Γ Γ' ρ ρ' -> ctx_rel Γ' Γ ρ' ρ.
Proof.
  induction Γ as [|A Γ IH]; intros [|A' Γ'] ρ ρ' H; simpl in H |- *; try contradiction; auto.
  destruct H as (H1 & i & R & (a & a' & e1 & e2 & d) & HR).
  split; [apply IH; auto|].
  exists i, (pa_flip R). split.
  - exists a', a. split; [|split]; auto. apply per_univ_elem_sym. auto.
  - exact HR.
Qed.

Lemma ctx_rel_trans : forall Γ Γ' Γ'' ρ ρ' ρ'', ctx_rel Γ Γ' ρ ρ' -> ctx_rel Γ' Γ'' ρ' ρ'' -> ctx_rel Γ Γ'' ρ ρ''.
Proof.
  induction Γ as [|A Γ IH]; intros [|A' Γ'] [|A'' Γ''] ρ ρ' ρ'' H H'; simpl in H, H' |- *; try contradiction; auto.
  destruct H as (H1 & i & R & (a & a' & e1 & e2 & d) & HR).
  destruct H' as (H1' & j & R' & (b' & b'' & e1' & e2' & d') & HR').
  split; [eapply IH; eauto|].
  pa_det.
  exists (Nat.max i j), R.
  assert (d1 : per_univ_elem (Nat.max i j) R a a') by (eapply per_univ_elem_cumu; [exact d | lia]).
  assert (d2 : per_univ_elem (Nat.max i j) R' a' b'') by (eapply per_univ_elem_cumu; [exact d' | lia]).
  split.
  - exists a, b''. split; [|split]; auto. eapply per_univ_elem_trans; eassumption.
  - pose proof (per_univ_elem_right_irrel _ _ _ _ _ _ _ (per_univ_elem_sym _ _ _ _ d1) d2) as Hq.
    assert (HR2 : R (ρ'' 0) (ρ' 0)) by (apply Hq; exact HR').
    eapply per_elem_trans; [exact d1 | exact HR | eapply per_elem_sym; [exact d1 | exact HR2]].
Qed.

Lemma ctx_rel_refl_l : forall Γ Γ' ρ ρ', ctx_rel Γ Γ' ρ ρ' -> ctx_rel Γ Γ ρ ρ.
Proof. intros. eapply ctx_rel_trans; [eassumption | apply ctx_rel_sym; eassumption]. Qed.
Lemma ctx_rel_refl_r : forall Γ Γ' ρ ρ', ctx_rel Γ Γ' ρ ρ' -> ctx_rel Γ' Γ' ρ' ρ'.
Proof. intros. eapply ctx_rel_trans; [apply ctx_rel_sym; eassumption | eassumption]. Qed.

Lemma ctx_rel_extend : forall Γ A ρ ρ' i R m m',
    ctx_rel Γ Γ ρ ρ' -> rel_typ i A ρ A ρ' R -> R m m' -> ctx_rel (A :: Γ) (A :: Γ) (extend_env ρ m) (extend_env ρ' m').
Proof.
  intros Γ A ρ ρ' i R m m' H H1 H2. simpl. split.
  - exact H.
  - exists i, R. split; [exact H1 | exact H2].
Qed.

(* ======== SemAlg.v ======== *)
From Stdlib Require Import Lia List Relations.Relation_Definitions.
Generalizable All Variables.

(* ---------- helpers on rel_equiv ---------- *)
Lemma g1_eqv_refl : forall R, rel_equiv R R.
Proof. intros R m m'; tauto. Qed.
Lemma g1_eqv_sym : forall R R', rel_equiv R R' -> rel_equiv R' R.
Proof. intros R R' H m m'; symmetry; apply H. Qed.
Lemma g1_eqv_trans : forall R R' R'', rel_equiv R R' -> rel_equiv R' R'' -> rel_equiv R R''.
Proof. intros R R' R'' H1 H2 m m'; rewrite (H1 m m'); apply H2. Qed.

(* all element PERs along a connected chain of PER-types coincide *)
Lemma g1_per_conn : forall i j k R R' S a a' b b',
    per_univ_elem i R a a' -> per_univ_elem j R' b b' -> per_univ_elem k S a b -> rel_equiv R R'.
Proof.
  intros * H1 H2 H3.
  pose proof (per_univ_elem_refl_l _ _ _ _ H1) as H1l.
  pose proof (per_univ_elem_refl_l _ _ _ _ H2) as H2l.
  pose proof (per_univ_elem_right_irrel _ _ _ _ _ _ _ H1 H3) as E1.
  pose proof (per_univ_elem_right_irrel _ _ _ _ _ _ _ H2 H2l) as E2.
  pose proof (per_univ_elem_left_irrel _ _ _ _ _ _ _ H3 H2l) as E3.
  eapply g1_eqv_trans; [exact E1|].
  eapply g1_eqv_trans; [exact E3|].
  apply g1_eqv_sym; exact E2.
Qed.

Lemma g1_per_sym : forall i R a a', per_univ_elem i R a a' -> per_univ_elem i (fun m m' => R m' m) a' a.
Proof. intros; apply per_univ_elem_sym; auto. Qed.

Lemma g1_per_trans : forall i j R R' a b c,
    per_univ_elem i R a b -> per_univ_elem j R' b c -> per_univ_elem (Nat.max i j) R a c.
Proof.
  intros * H1 H2.
  eapply per_univ_elem_trans.
  - eapply per_univ_elem_cumu; [exact H1|lia].
  - eapply per_univ_elem_cumu; [exact H2|lia].
Qed.

(* transport of related elements along connected types *)
Lemma g1_elem_transport : forall i j k R R' S a a' b b' m m',
    per_univ_elem i R a a' -> per_univ_elem j R' b b' -> per_univ_elem k S a b -> R m m' -> R' m m'.
Proof. intros * H1 H2 H3 H4. eapply g1_per_conn in H3; [|exact H1|exact H2]. apply H3; auto. Qed.

(* equal types give equal relations *)
Lemma g1_per_same : forall i j R R' a a', per_univ_elem i R a a' -> per_univ_elem j R' a a' -> rel_equiv R R'.
Proof. intros * H1 H2. eapply g1_per_conn; [exact H1|exact H2|]. eapply per_univ_elem_refl_l; eauto. Qed.

(* ---------- determinism of evaluation ---------- *)
Ltac g1_det :=
  repeat match goal with
  | H1 : eval_exp ?M ?r ?m1, H2 : eval_exp ?M ?r ?m2 |- _ =>
      tryif constr_eq m1 m2 then fail else
      let E := fresh "E" in
      assert (E : m1 = m2) by (eapply eval_exp_det; eauto); subst
  | H1 : eval_sub ?M ?r ?m1, H2 : eval_sub ?M ?r ?m2 |- _ =>
      tryif constr_eq m1 m2 then fail else
      let E := fresh "E" in
      assert (E : m1 = m2) by (eapply eval_sub_det; eauto); subst
  end.

(* ---------- ctx_rel for same context ---------- *)
Lemma g1_ctx_rel_sym : forall Γ ρ ρ', ctx_rel Γ Γ ρ ρ' -> ctx_rel Γ Γ ρ' ρ.
Proof. intros; eapply ctx_rel_sym; eauto. Qed.
Lemma g1_ctx_rel_refl_l : forall Γ ρ ρ', ctx_rel Γ Γ ρ ρ' -> ctx_rel Γ Γ ρ ρ.
Proof. intros; eapply ctx_rel_refl_l; eauto. Qed.
Lemma g1_ctx_rel_refl_r : forall Γ ρ ρ', ctx_rel Γ Γ ρ ρ' -> ctx_rel Γ Γ ρ' ρ'.
Proof. intros; eapply ctx_rel_refl_r; eauto. Qed.
Lemma g1_ctx_rel_trans : forall Γ ρ ρ' ρ'', ctx_rel Γ Γ ρ ρ' -> ctx_rel Γ Γ ρ' ρ'' -> ctx_rel Γ Γ ρ ρ''.
Proof. intros; eapply ctx_rel_trans; eauto. Qed.

(* ---------- semantic expressions ---------- *)
Lemma g1_rel_typ_cumu : forall i j A A' ρ ρ' R, rel_typ i A ρ A' ρ' R -> i <= j -> rel_typ j A ρ A' ρ' R.
Proof.
  intros * (a & a' & H1 & H2 & H3) Hle. exists a, a'. repeat split; auto. eapply per_univ_elem_cumu; eauto.
Qed.

Lemma sem_exp_refl_l : forall Γ M M' A, sem_exp Γ M M' A -> sem_exp Γ M M A.
Proof.
  intros Γ M M' A [Hc [i H]]. split; auto. exists i. intros ρ ρ' Hρ.
  destruct (H ρ ρ' Hρ) as (R & (a & a' & Ha & Ha' & HR) & (m & m' & Hm & Hm' & Hmm')).
  destruct (H ρ' ρ' (g1_ctx_rel_refl_r _ _ _ Hρ)) as (R2 & (b & b' & Hb & Hb' & HR2) & (n & n' & Hn & Hn' & Hnn')).
  g1_det.
  assert (E : rel_equiv R R2) by (eapply g1_per_conn; [exact HR|exact HR2|exact HR]).
  exists R. split; [do 2 eexists; eauto|].
  exists m, n. repeat split; auto.
  eapply per_elem_trans; [exact HR| exact Hmm'|].
  eapply per_elem_sym; [exact HR|]. apply E. auto.
Qed.

Lemma sem_exp_sym : forall Γ M M' A, sem_exp Γ M M' A -> sem_exp Γ M' M A.
Proof.
  intros Γ M M' A [Hc [i H]]. split; auto. exists i. intros ρ ρ' Hρ.
  destruct (H ρ' ρ (g1_ctx_rel_sym _ _ _ Hρ)) as (R & (a & a' & Ha & Ha' & HR) & (m & m' & Hm & Hm' & Hmm')).
  exists (fun m m' => R m' m). split.
  - exists a', a. repeat split; auto. apply per_univ_elem_sym; auto.
  - exists m', m. repeat split; auto.
Qed.

Lemma sem_exp_refl_r : forall Γ M M' A, sem_exp Γ M M' A -> sem_exp Γ M' M' A.
Proof. intros. eapply sem_exp_refl_l, sem_exp_sym; eauto. Qed.

Lemma sem_exp_trans : forall Γ M M' M'' A, sem_exp Γ M M' A -> sem_exp Γ M' M'' A -> sem_exp Γ M M'' A.
Proof.
  intros Γ M M' M'' A H1 H2.
  pose proof (sem_exp_refl_l _ _ _ _ H2) as H3.
  destruct H1 as [Hc [i1 H1]], H2 as [_ [i2 H2]], H3 as [_ [i3 H3]]. split; auto.
  exists (Nat.max i1 i2). intros ρ ρ' Hρ.
  destruct (H1 ρ ρ' Hρ) as (R & (a & a' & Ha & Ha' & HR) & (m & m' & Hm & Hm' & Hmm')).
  destruct (H2 ρ ρ' Hρ) as (R2 & (b & b' & Hb & Hb' & HR2) & (n & n' & Hn & Hn' & Hnn')).
  destruct (H3 ρ ρ' Hρ) as (R3 & (c & c' & Hc1 & Hc2 & HR3) & (p & p' & Hp & Hp' & Hpp')).
  g1_det.
  assert (E2 : rel_equiv R R2) by (eapply g1_per_same; [exact HR|exact HR2]).
  assert (E3 : rel_equiv R R3) by (eapply g1_per_same; [exact HR|exact HR3]).
  exists R. split.
  - eapply g1_rel_typ_cumu with (i := i1); [do 2 eexists; eauto|lia].
  - exists m, n'. repeat split; auto.
    eapply per_elem_trans; [exact HR| exact Hmm'|].
    eapply per_elem_trans; [exact HR| |apply E2; exact Hnn'].
    eapply per_elem_sym; [exact HR|]. apply E3. auto.
Qed.

(* ---------- semantic substitutions ---------- *)
Lemma sem_sub_sym : forall Γ σ σ' Δ, sem_sub Γ σ σ' Δ -> sem_sub Γ σ' σ Δ.
Proof.
  intros Γ σ σ' Δ (Hc & Hd & H). split; [|split]; auto. intros ρ ρ' Hρ.
  destruct (H ρ' ρ (g1_ctx_rel_sym _ _ _ Hρ)) as (r & r' & H1 & H2 & H3).
  exists r', r. repeat split; auto. apply g1_ctx_rel_sym; auto.
Qed.

Lemma sem_sub_refl_l : forall Γ σ σ' Δ, sem_sub Γ σ σ' Δ -> sem_sub Γ σ σ Δ.
Proof.
  intros Γ σ σ' Δ (Hc & Hd & H). split; [|split]; auto. intros ρ ρ' Hρ.
  destruct (H ρ ρ' Hρ) as (r & r' & H1 & H2 & H3).
  destruct (H ρ' ρ' (g1_ctx_rel_refl_r _ _ _ Hρ)) as (s & s' & H4 & H5 & H6).
  g1_det.
  exists r, s. repeat split; auto.
  eapply g1_ctx_rel_trans; [exact H3|]. apply g1_ctx_rel_sym; auto.
Qed.

Lemma sem_sub_refl_r : forall Γ σ σ' Δ, sem_sub Γ σ σ' Δ -> sem_sub Γ σ' σ' Δ.
Proof. intros. eapply sem_sub_refl_l, sem_sub_sym; eauto. Qed.

Lemma sem_sub_trans : forall Γ σ σ' σ'' Δ, sem_sub Γ σ σ' Δ -> sem_sub Γ σ' σ'' Δ -> sem_sub Γ σ σ'' Δ.
Proof.
  intros Γ σ σ' σ'' Δ H1 H2.
  pose proof (sem_sub_refl_l _ _ _ _ H2) as H3.
  destruct H1 as (Hc & Hd & H1), H2 as (_ & _ & H2), H3 as (_ & _ & H3). split; [|split]; auto. intros ρ ρ' Hρ.
  destruct (H1 ρ ρ' Hρ) as (r & r' & E1 & E2 & E3).
  destruct (H2 ρ ρ' Hρ) as (s & s' & F1 & F2 & F3).
  destruct (H3 ρ ρ' Hρ) as (t & t' & G1 & G2 & G3).
  g1_det.
  exists r, s'. repeat split; auto.
  eapply g1_ctx_rel_trans; [exact E3|].
  eapply g1_ctx_rel_trans; [|exact F3].
  apply g1_ctx_rel_sym; auto.
Qed.

(* ---------- types as elements of universes ---------- *)
Lemma g1_eval_typ_inv : forall i ρ a, {{ ⟦ Type@i ⟧ ρ ↘ a }} -> a = d_univ i.
Proof. intros * H; inversion H; auto. Qed.

(* a semantic type: unfolding sem_exp Γ A A' (a_typ i) *)
Lemma g1_sem_typ_inv : forall Γ A A' i ρ ρ',
    sem_exp Γ A A' (a_typ i) -> ctx_rel Γ Γ ρ ρ' ->
    exists a a' R, {{ ⟦ A ⟧ ρ ↘ a }} /\ {{ ⟦ A' ⟧ ρ' ↘ a' }} /\ per_univ_elem i R a a'.
Proof.
  intros * [_ [j H]] Hρ.
  destruct (H ρ ρ' Hρ) as (R & (u & u' & Hu & Hu' & HR) & (m & m' & Hm & Hm' & Hmm')).
  apply g1_eval_typ_inv in Hu, Hu'. subst.
  destruct (per_univ_elem_univ_inv _ _ _ _ HR) as (_ & Hj & Heq).
  apply Heq in Hmm' as (R' & HR').
  exists m, m', R'. auto.
Qed.

Lemma g1_sem_typ_intro : forall Γ A A' i,
    sem_ctx Γ Γ ->
    (forall ρ ρ', ctx_rel Γ Γ ρ ρ' -> exists a a' R, {{ ⟦ A ⟧ ρ ↘ a }} /\ {{ ⟦ A' ⟧ ρ' ↘ a' }} /\ per_univ_elem i R a a') ->
    sem_exp Γ A A' (a_typ i).
Proof.
  intros * Hc H. split; auto. exists (S i). intros ρ ρ' Hρ.
  destruct (H ρ ρ' Hρ) as (a & a' & R & H1 & H2 & H3).
  exists (per_univ i). split.
  - exists (d_univ i), (d_univ i). repeat split; try constructor. apply per_univ_elem_univ_intro; lia.
  - exists a, a'. repeat split; auto. exists R; auto.
Qed.

Lemma sem_ctx_cons : forall Γ A i, sem_exp Γ A A (a_typ i) -> sem_ctx (A :: Γ) (A :: Γ).
Proof.
  intros Γ A i H. split; [apply (proj1 H)|]. exists i. intros ρ ρ' Hρ.
  destruct (g1_sem_typ_inv _ _ _ _ _ _ H Hρ) as (a & a' & R & H1 & H2 & H3).
  exists R, a, a'. auto.
Qed.

Lemma sem_exp_ctx : forall Γ M M' A, sem_exp Γ M M' A -> sem_ctx Γ Γ.
Proof. intros * [H _]; auto. Qed.

(* conversion *)
Lemma sem_exp_conv_eq : forall Γ A A' i M M', sem_exp Γ A A' (a_typ i) -> sem_exp Γ M M' A -> sem_exp Γ M M' A'.
Proof.
  intros Γ A A' i M M' H1 H2.
  destruct H2 as [Hc [j H2]]. split; auto. exists (Nat.max (Nat.max i j) i). intros ρ ρ' Hρ.
  destruct (H2 ρ ρ' Hρ) as (R & (a & b & Ha & Hb & HR) & (m & m' & Hm & Hm' & Hmm')).
  destruct (g1_sem_typ_inv _ _ _ _ _ _ H1 Hρ) as (a1 & a1' & R1 & E1 & E2 & E3).
  destruct (g1_sem_typ_inv _ _ _ _ _ _ H1 (g1_ctx_rel_refl_l _ _ _ Hρ)) as (a2 & a2' & R2 & F1 & F2 & F3).
  destruct (g1_sem_typ_inv _ _ _ _ _ _ H1 (g1_ctx_rel_refl_r _ _ _ Hρ)) as (a3 & a3' & R3 & G1 & G2 & G3).
  g1_det.
  pose proof (g1_per_trans _ _ _ _ _ _ _ (g1_per_sym _ _ _ _ F3) HR) as T1.
  pose proof (g1_per_trans _ _ _ _ _ _ _ T1 G3) as T2.
  exists (fun m m' => R2 m' m). split.
  - exists a2', a3'. repeat split; auto.
  - exists m, m'. repeat split; auto.
    exact (g1_elem_transport _ _ _ R (fun m m' => R2 m' m) _ _ _ _ _ m m' HR T2 F3 Hmm').
Qed.

Lemma sem_exp_conv_subtyp : forall Γ A A' M M', sem_subtyp Γ A A' -> sem_exp Γ M M' A -> sem_exp Γ M M' A'.
Proof.
  intros Γ A A' M M' [_ [i [j H1]]] [Hc [k H2]]. split; auto. exists j. intros ρ ρ' Hρ.
  destruct (H1 ρ ρ' Hρ) as (R & R' & (a & a' & Ha & Ha' & HR) & (b & b' & Hb & Hb' & HR') & Hsub).
  destruct (H2 ρ ρ' Hρ) as (R2 & (c & c' & Hc1 & Hc2 & HR2) & (m & m' & Hm & Hm' & Hmm')).
  g1_det.
  assert (E : rel_equiv R2 R) by (eapply g1_per_same; [exact HR2|exact HR]).
  exists R'. split; [do 2 eexists; eauto|].
  exists m, m'. repeat split; auto. apply Hsub, E; auto.
Qed.

Lemma sem_exp_sub : forall Γ Δ σ σ' M M' A, sem_sub Γ σ σ' Δ -> sem_exp Δ M M' A ->
    sem_exp Γ (a_sub M σ) (a_sub M' σ') (a_sub A σ).
Proof.
  intros Γ Δ σ σ' M M' A H1 [Hd [i H2]].
  pose proof (sem_sub_refl_l _ _ _ _ H1) as H3.
  destruct H1 as (Hc & _ & H1), H3 as (_ & _ & H3). split; auto. exists i. intros ρ ρ' Hρ.
  destruct (H1 ρ ρ' Hρ) as (r & r' & E1 & E2 & E3).
  destruct (H3 ρ ρ' Hρ) as (s & s' & F1 & F2 & F3).
  assert (Es : s = r) by (eapply eval_sub_det; eauto). subst s.
  destruct (H2 r r' E3) as (R & (a & a' & Ha & Ha' & HR) & (m & m' & Hm & Hm' & Hmm')).
  destruct (H2 r s' F3) as (R2 & (b & b' & Hb & Hb' & HR2) & _).
  g1_det.
  assert (E : rel_equiv R R2) by (eapply g1_per_conn; [exact HR|exact HR2|]; eapply per_univ_elem_refl_l; exact HR).
  exists R2. split.
  - exists b, b'. repeat split; auto; [eapply eval_exp_sub; eauto|eapply eval_exp_sub; eauto].
  - exists m, m'. repeat split; auto; [eapply eval_exp_sub; eauto|eapply eval_exp_sub; eauto|apply E; auto].
Qed.

(* ======== FT_G1.v ======== *)
From Stdlib Require Import Lia List Relations.Relation_Definitions.
Generalizable All Variables.

(* ---------- inversion of evaluation ---------- *)
Lemma g1_inv_sub_exp : forall M σ ρ m, {{ ⟦ M[σ] ⟧ ρ ↘ m }} -> exists ρ', {{ ⟦ σ ⟧s ρ ↘ ρ' }} /\ {{ ⟦ M ⟧ ρ' ↘ m }}.
Proof. intros * H; inversion H; subst; eauto. Qed.
Lemma g1_inv_comp : forall σ τ ρ r, {{ ⟦ σ ∘ τ ⟧s ρ ↘ r }} -> exists s, {{ ⟦ τ ⟧s ρ ↘ s }} /\ {{ ⟦ σ ⟧s s ↘ r }}.
Proof. intros * H; inversion H; subst; eauto. Qed.
Lemma g1_inv_id : forall ρ r, {{ ⟦ Id ⟧s ρ ↘ r }} -> r = ρ.
Proof. intros * H; inversion H; subst; eauto. Qed.
Lemma g1_inv_wk : forall ρ r, {{ ⟦ Wk ⟧s ρ ↘ r }} -> r = drop_env ρ.
Proof. intros * H; inversion H; subst; eauto. Qed.
Lemma g1_inv_ext : forall σ M ρ r, {{ ⟦ σ ,, M ⟧s ρ ↘ r }} ->
    exists s m, {{ ⟦ σ ⟧s ρ ↘ s }} /\ {{ ⟦ M ⟧ ρ ↘ m }} /\ r = extend_env s m.
Proof. intros * H; inversion H; subst; eauto 8. Qed.
Lemma g1_inv_var : forall x ρ m, {{ ⟦ # x ⟧ ρ ↘ m }} -> m = ρ x.
Proof. intros * H; inversion H; subst; eauto. Qed.

(* ---------- eval-equivalence ---------- *)
Definition g1_eeq_exp (M N : exp) := forall ρ m, {{ ⟦ M ⟧ ρ ↘ m }} <-> {{ ⟦ N ⟧ ρ ↘ m }}.
Definition g1_eeq_sub (σ τ : sub) := forall ρ r, {{ ⟦ σ ⟧s ρ ↘ r }} <-> {{ ⟦ τ ⟧s ρ ↘ r }}.

Lemma g1_sem_exp_eeq_l : forall Γ M N M' A, g1_eeq_exp N M -> sem_exp Γ M M' A -> sem_exp Γ N M' A.
Proof.
  intros * E [Hc [i H]]. split; auto. exists i. intros ρ ρ' Hρ.
  destruct (H ρ ρ' Hρ) as (R & Ht & m & m' & Hm & Hm' & Hr). exists R. split; auto.
  exists m, m'. repeat split; auto. apply E; auto.
Qed.
Lemma g1_sem_exp_eeq_r : forall Γ M M' N' A, g1_eeq_exp N' M' -> sem_exp Γ M M' A -> sem_exp Γ M N' A.
Proof.
  intros * E [Hc [i H]]. split; auto. exists i. intros ρ ρ' Hρ.
  destruct (H ρ ρ' Hρ) as (R & Ht & m & m' & Hm & Hm' & Hr). exists R. split; auto.
  exists m, m'. repeat split; auto. apply E; auto.
Qed.
Lemma g1_sem_sub_eeq_l : forall Γ Δ σ τ σ', g1_eeq_sub τ σ -> sem_sub Γ σ σ' Δ -> sem_sub Γ τ σ' Δ.
Proof.
  intros * E (Hc & Hd & H). split; [|split]; auto. intros ρ ρ' Hρ.
  destruct (H ρ ρ' Hρ) as (r & r' & H1 & H2 & H3). exists r, r'. repeat split; auto. apply E; auto.
Qed.
Lemma g1_sem_sub_eeq_r : forall Γ Δ σ σ' τ', g1_eeq_sub τ' σ' -> sem_sub Γ σ σ' Δ -> sem_sub Γ σ τ' Δ.
Proof.
  intros * E (Hc & Hd & H). split; [|split]; auto. intros ρ ρ' Hρ.
  destruct (H ρ ρ' Hρ) as (r & r' & H1 & H2 & H3). exists r, r'. repeat split; auto. apply E; auto.
Qed.

(* ---------- semantic types under substitution ---------- *)
Lemma g1_rel_typ_sub : forall i A A' σ σ' ρ ρ' r r' R,
    {{ ⟦ σ ⟧s ρ ↘ r }} -> {{ ⟦ σ' ⟧s ρ' ↘ r' }} -> rel_typ i A r A' r' R ->
    rel_typ i (a_sub A σ) ρ (a_sub A' σ') ρ' R.
Proof.
  intros * H1 H2 (a & a' & Ha & Ha' & HR). exists a, a'. repeat split; auto; econstructor; eauto.
Qed.
Lemma g1_rel_exp_sub : forall M M' σ σ' ρ ρ' r r' R,
    {{ ⟦ σ ⟧s ρ ↘ r }} -> {{ ⟦ σ' ⟧s ρ' ↘ r' }} -> rel_exp M r M' r' R ->
    rel_exp (a_sub M σ) ρ (a_sub M' σ') ρ' R.
Proof.
  intros * H1 H2 (a & a' & Ha & Ha' & HR). exists a, a'. repeat split; auto; econstructor; eauto.
Qed.

Lemma g1_ctx_rel_cons : forall Γ A ρ ρ', ctx_rel (A :: Γ) (A :: Γ) ρ ρ' <->
  (ctx_rel Γ Γ (drop_env ρ) (drop_env ρ') /\ exists i R, rel_typ i A (drop_env ρ) A (drop_env ρ') R /\ R (ρ 0) (ρ' 0)).
Proof. intros; simpl; tauto. Qed.

(* semantic lookup *)
Lemma g1_lookup : forall x A Γ, {{ #x : A ∈ Γ }} -> sem_ctx Γ Γ ->
  exists i, forall ρ ρ', ctx_rel Γ Γ ρ ρ' -> exists R, rel_typ i A ρ A ρ' R /\ R (ρ x) (ρ' x).
Proof.
  intros x A Γ H. induction H; intros Hc.
  - destruct Hc as [_ [i Hi]]. exists i. intros ρ ρ' Hρ.
    destruct Hρ as [H1 (i' & R' & (a & a' & Ha & Ha' & HR') & HRm)].
    destruct (Hi _ _ H1) as (R & (b & b' & Hb & Hb' & HR)).
    g1_det.
    exists R. split.
    + exists b, b'. repeat split; auto; econstructor; eauto; constructor.
    + eapply g1_per_same in HR; [|exact HR']. apply HR; auto.
  - destruct Hc as [Hc _]. destruct (IHctx_lookup Hc) as (i & Hi). exists i. intros ρ ρ' Hρ.
    destruct Hρ as [H1 _]. destruct (Hi _ _ H1) as (R & Ht & HR). exists R. split; auto.
    destruct Ht as (a & a' & Ha & Ha' & Hr). exists a, a'. repeat split; auto; econstructor; eauto; constructor.
Qed.

(* ---------- contexts ---------- *)
Lemma sem_wf_ctx_empty : sem_ctx nil nil.
Proof. exact I. Qed.

Lemma sem_wf_ctx_extend : `( sem_ctx Γ Γ -> sem_exp Γ A A (a_typ i) -> sem_ctx (A :: Γ) (A :: Γ) ).
Proof. intros; eapply sem_ctx_cons; eauto. Qed.

Lemma sem_wf_ctx_sub_empty : sem_ctx_subtyp nil nil.
Proof. repeat split; auto. Qed.

Lemma sem_wf_ctx_sub_extend : `( sem_ctx_subtyp Γ Δ -> sem_exp Γ A A (a_typ i) -> sem_exp Δ A' A' (a_typ i) ->
    sem_subtyp Γ A A' -> sem_ctx_subtyp (A :: Γ) (A' :: Δ) ).
Proof.
  intros Γ Δ A i A' (Hc & Hd & H) H1 H2 [_ [k0 [l0 H3]]].
  split; [|split].
  - eapply sem_ctx_cons; eauto.
  - eapply sem_ctx_cons; eauto.
  - intros ρ ρ' Hρ. apply g1_ctx_rel_cons in Hρ as [Hρ (j & R & (a & a' & Ha & Ha' & HR) & HRm)].
    apply g1_ctx_rel_cons. split; [apply H; auto|].
    destruct (H3 _ _ Hρ) as (R1 & R2 & (b & b' & Hb & Hb' & HR1) & (c & c' & Hc1 & Hc2 & HR2) & Hsub).
    g1_det.
    exists l0, R2. split; [exists c, c'; auto|]. apply Hsub.
    eapply g1_per_same in HR1; [|exact HR]. apply HR1; auto.
Qed.

(* ---------- expressions ---------- *)
Lemma sem_wf_vlookup : `( sem_ctx Γ Γ -> {{ #x : A ∈ Γ }} -> sem_exp Γ (a_var x) (a_var x) A ).
Proof.
  intros Γ x A Hc Hl. split; auto. destruct (g1_lookup _ _ _ Hl Hc) as (i & Hi). exists i. intros ρ ρ' Hρ.
  destruct (Hi _ _ Hρ) as (R & Ht & HR). exists R. split; auto.
  exists (ρ x), (ρ' x). repeat split; auto; constructor.
Qed.

Lemma sem_wf_exp_sub : `( sem_sub Γ σ σ Δ -> sem_exp Δ M M A -> sem_exp Γ (a_sub M σ) (a_sub M σ) (a_sub A σ) ).
Proof. intros; eapply sem_exp_sub; eauto. Qed.

Lemma sem_wf_exp_subtyp : `( sem_exp Γ M M A -> sem_exp Γ A' A' (a_typ i) -> sem_subtyp Γ A A' -> sem_exp Γ M M A' ).
Proof. intros; eapply sem_exp_conv_subtyp; eauto. Qed.

(* ---------- substitutions ---------- *)
Lemma g1_sem_sub_impl_r : forall Γ Δ σ σ' τ', (forall ρ r, {{ ⟦ τ' ⟧s ρ ↘ r }} -> {{ ⟦ σ' ⟧s ρ ↘ r }}) ->
  sem_sub Γ σ τ' Δ -> sem_sub Γ σ σ' Δ.
Proof.
  intros * E (Hc & Hd & H). split; [|split]; auto. intros ρ ρ' Hρ.
  destruct (H ρ ρ' Hρ) as (r & r' & H1 & H2 & H3). exists r, r'. repeat split; auto.
Qed.

Lemma g1_sub_id : forall Γ, sem_ctx Γ Γ -> sem_sub Γ a_id a_id Γ.
Proof.
  intros Γ Hc. split; [|split]; auto. intros ρ ρ' Hρ. exists ρ, ρ'. repeat split; auto; constructor.
Qed.

Lemma g1_sub_weaken : forall Γ A, sem_ctx (A :: Γ) (A :: Γ) -> sem_sub (A :: Γ) a_weaken a_weaken Γ.
Proof.
  intros Γ A Hc. split; [|split]; auto; [apply Hc|].
  intros ρ ρ' Hρ. exists (drop_env ρ), (drop_env ρ'). repeat split; try constructor. apply Hρ.
Qed.

Lemma g1_sub_compose : forall Γ Γ' Γ'' τ τ' σ σ', sem_sub Γ τ τ' Γ' -> sem_sub Γ' σ σ' Γ'' ->
  sem_sub Γ (a_compose σ τ) (a_compose σ' τ') Γ''.
Proof.
  intros * (Hc & Hd & H1) (_ & He & H2). split; [|split]; auto. intros ρ ρ' Hρ.
  destruct (H1 ρ ρ' Hρ) as (r & r' & E1 & E2 & E3).
  destruct (H2 r r' E3) as (t & t' & F1 & F2 & F3).
  exists t, t'. repeat split; auto; econstructor; eauto.
Qed.

Lemma g1_sub_extend : forall Γ Δ σ σ' A i M M', sem_sub Γ σ σ' Δ -> sem_exp Δ A A (a_typ i) ->
  sem_exp Γ M M' (a_sub A σ) -> sem_sub Γ (a_extend σ M) (a_extend σ' M') (A :: Δ).
Proof.
  intros * H1 H2 H3.
  pose proof (sem_sub_refl_l _ _ _ _ H1) as H1'.
  destruct H1 as (Hc & Hd & H1), H1' as (_ & _ & H1'), H3 as [_ [j0 H3]].
  split; [|split]; auto. { eapply sem_ctx_cons; eauto. }
  intros ρ ρ' Hρ.
  destruct (H1 ρ ρ' Hρ) as (r & r' & E1 & E2 & E3).
  destruct (H1' ρ ρ' Hρ) as (s & s' & F1 & F2 & F3).
  assert (Es : s = r) by (eapply eval_sub_det; eauto). subst s.
  destruct (H3 ρ ρ' Hρ) as (R & (a & a' & Ha & Ha' & HR) & (m & m' & Hm & Hm' & Hmm')).
  apply g1_inv_sub_exp in Ha as (r0 & Hr0 & Ha). apply g1_inv_sub_exp in Ha' as (r1 & Hr1 & Ha').
  assert (Er0 : r0 = r) by (eapply eval_sub_det; eauto). subst r0.
  assert (Er1 : r1 = s') by (eapply eval_sub_det; eauto). subst r1.
  destruct (g1_sem_typ_inv _ _ _ _ _ _ H2 E3) as (b & b' & RA & Hb & Hb' & HRA).
  exists (extend_env r m), (extend_env r' m'). split; [econstructor; eauto|]. split; [econstructor; eauto|].
  apply g1_ctx_rel_cons. split; [exact E3|]. exists i, RA. split; [exists b, b'; auto|].
  simpl. assert (Eb : b = a) by (eapply eval_exp_det; eauto). subst b.
  eapply g1_elem_transport; [exact HR|exact HRA| |exact Hmm'].
  eapply per_univ_elem_refl_l; exact HR.
Qed.

Lemma g1_sub_subtyp : forall Γ Δ Δ' σ σ', sem_sub Γ σ σ' Δ -> sem_ctx Δ' Δ' -> sem_ctx_subtyp Δ Δ' -> sem_sub Γ σ σ' Δ'.
Proof.
  intros * (Hc & Hd & H) Hd' (_ & _ & Hs). split; [|split]; auto. intros ρ ρ' Hρ.
  destruct (H ρ ρ' Hρ) as (r & r' & H1 & H2 & H3). exists r, r'. repeat split; auto.
Qed.

Lemma sem_wf_sub_id : `( sem_ctx Γ Γ -> sem_sub Γ a_id a_id Γ ).
Proof. intros; apply g1_sub_id; auto. Qed.
Lemma sem_wf_sub_weaken : `( sem_ctx (A :: Γ) (A :: Γ) -> sem_sub (A :: Γ) a_weaken a_weaken Γ ).
Proof. intros; apply g1_sub_weaken; auto. Qed.
Lemma sem_wf_sub_compose : `( sem_sub Γ1 σ2 σ2 Γ2 -> sem_sub Γ2 σ1 σ1 Γ3 -> sem_sub Γ1 (a_compose σ1 σ2) (a_compose σ1 σ2) Γ3 ).
Proof. intros; eapply g1_sub_compose; eauto. Qed.
Lemma sem_wf_sub_extend : `( sem_sub Γ σ σ Δ -> sem_exp Δ A A (a_typ i) -> sem_exp Γ M M (a_sub A σ) ->
    sem_sub Γ (a_extend σ M) (a_extend σ M) (A :: Δ) ).
Proof. intros; eapply g1_sub_extend; eauto. Qed.
Lemma sem_wf_sub_subtyp : `( sem_sub Γ σ σ Δ -> sem_ctx Δ' Δ' -> sem_ctx_subtyp Δ Δ' -> sem_sub Γ σ σ Δ' ).
Proof. intros; eapply g1_sub_subtyp; eauto. Qed.

(* ---------- substitution equalities ---------- *)
Lemma sem_wf_sub_eq_id : `( sem_ctx Γ Γ -> sem_sub Γ a_id a_id Γ ).
Proof. intros; apply g1_sub_id; auto. Qed.
Lemma sem_wf_sub_eq_weaken : `( sem_ctx (A :: Γ) (A :: Γ) -> sem_sub (A :: Γ) a_weaken a_weaken Γ ).
Proof. intros; apply g1_sub_weaken; auto. Qed.
Lemma sem_wf_sub_eq_compose_cong : `( sem_sub Γ τ τ' Γ' -> sem_sub Γ' σ σ' Γ'' ->
    sem_sub Γ (a_compose σ τ) (a_compose σ' τ') Γ'' ).
Proof. intros; eapply g1_sub_compose; eauto. Qed.
Lemma sem_wf_sub_eq_extend_cong : `( sem_sub Γ σ σ' Δ -> sem_exp Δ A A (a_typ i) -> sem_exp Γ M M' (a_sub A σ) ->
    sem_sub Γ (a_extend σ M) (a_extend σ' M') (A :: Δ) ).
Proof. intros; eapply g1_sub_extend; eauto. Qed.

Lemma sem_wf_sub_eq_id_compose_right : `( sem_sub Γ σ σ Δ -> sem_sub Γ (a_compose a_id σ) σ Δ ).
Proof.
  intros. eapply g1_sem_sub_eeq_l; [|eauto]. intros ρ r. split; intros E.
  - apply g1_inv_comp in E as (s & H1 & H2). apply g1_inv_id in H2. subst; auto.
  - econstructor; eauto. constructor.
Qed.
Lemma sem_wf_sub_eq_id_compose_left : `( sem_sub Γ σ σ Δ -> sem_sub Γ (a_compose σ a_id) σ Δ ).
Proof.
  intros. eapply g1_sem_sub_eeq_l; [|eauto]. intros ρ r. split; intros E.
  - apply g1_inv_comp in E as (s & H1 & H2). apply g1_inv_id in H1. subst; auto.
  - econstructor; eauto. constructor.
Qed.
Lemma sem_wf_sub_eq_compose_assoc : `( sem_sub Γ' σ σ Γ -> sem_sub Γ'' σ' σ' Γ' -> sem_sub Γ''' σ'' σ'' Γ'' ->
    sem_sub Γ''' (a_compose (a_compose σ σ') σ'') (a_compose σ (a_compose σ' σ'')) Γ ).
Proof.
  intros * H1 H2 H3.
  assert (H : sem_sub Γ''' (a_compose σ (a_compose σ' σ'')) (a_compose σ (a_compose σ' σ'')) Γ)
    by (eapply g1_sub_compose; [eapply g1_sub_compose; eauto|eauto]).
  eapply g1_sem_sub_eeq_l; [|exact H]. intros ρ r. split; intros E.
  - apply g1_inv_comp in E as (s & E1 & E2). apply g1_inv_comp in E2 as (t & E2 & E3).
    repeat (econstructor; eauto).
  - apply g1_inv_comp in E as (s & E1 & E2). apply g1_inv_comp in E1 as (t & E1 & E3).
    repeat (econstructor; eauto).
Qed.

Lemma sem_wf_sub_eq_extend_compose : `( sem_sub Γ' σ σ Γ'' -> sem_exp Γ'' A A (a_typ i) -> sem_exp Γ' M M (a_sub A σ) ->
    sem_sub Γ τ τ Γ' -> sem_sub Γ (a_compose (a_extend σ M) τ) (a_extend (a_compose σ τ) (a_sub M τ)) (A :: Γ'') ).
Proof.
  intros * H1 H2 H3 H4.
  assert (H : sem_sub Γ (a_compose (a_extend σ M) τ) (a_compose (a_extend σ M) τ) (A :: Γ''))
    by (eapply g1_sub_compose; [exact H4|eapply g1_sub_extend; eauto]).
  eapply g1_sem_sub_eeq_r; [|exact H]. intros ρ r. split; intros E.
  - apply g1_inv_ext in E as (s & m & E1 & E2 & ->). apply g1_inv_comp in E1 as (u & E1 & E3).
    apply g1_inv_sub_exp in E2 as (u' & E2 & E4). g1_det.
    eapply eval_sub_compose; [exact E1|]. eapply eval_sub_extend; eauto.
  - apply g1_inv_comp in E as (u & E1 & E2). apply g1_inv_ext in E2 as (s & m & E2 & E3 & ->).
    eapply eval_sub_extend; [eapply eval_sub_compose; eauto|eapply eval_exp_sub; eauto].
Qed.

Lemma sem_wf_sub_eq_p_extend : `( sem_sub Γ' σ σ Γ -> sem_exp Γ A A (a_typ i) -> sem_exp Γ' M M (a_sub A σ) ->
    sem_sub Γ' (a_compose a_weaken (a_extend σ M)) σ Γ ).
Proof.
  intros * H1 H2 H3.
  assert (H : sem_sub Γ' (a_compose a_weaken (a_extend σ M)) (a_compose a_weaken (a_extend σ M)) Γ).
  { eapply g1_sub_compose; [eapply g1_sub_extend; eauto|].
    apply g1_sub_weaken. eapply sem_ctx_cons; eauto. }
  eapply g1_sem_sub_impl_r; [|exact H]. intros ρ r E.
  apply g1_inv_comp in E as (s & E1 & E2). apply g1_inv_wk in E2. subst.
  apply g1_inv_ext in E1 as (u & m & E1 & E2 & ->). exact E1.
Qed.

Lemma sem_wf_sub_eq_extend : `( sem_sub Γ' σ σ (A :: Γ) ->
    sem_sub Γ' σ (a_extend (a_compose a_weaken σ) (a_sub (a_var 0) σ)) (A :: Γ) ).
Proof.
  intros Γ' σ A Γ (Hc & Hd & H). split; [|split]; auto. intros ρ ρ' Hρ.
  destruct (H ρ ρ' Hρ) as (r & r' & H1 & H2 & H3).
  exists r, (extend_env (drop_env r') (r' 0)). split; [exact H1|]. split.
  - econstructor; [econstructor; eauto; constructor|econstructor; eauto; constructor].
  - apply g1_ctx_rel_cons in H3 as [H3 H4]. apply g1_ctx_rel_cons. split; assumption.
Qed.

Lemma sem_wf_sub_eq_sym : `( sem_sub Γ σ σ' Δ -> sem_sub Γ σ' σ Δ ).
Proof. intros; apply sem_sub_sym; auto. Qed.
Lemma sem_wf_sub_eq_trans : `( sem_sub Γ σ σ' Δ -> sem_sub Γ σ' σ'' Δ -> sem_sub Γ σ σ'' Δ ).
Proof. intros; eapply sem_sub_trans; eauto. Qed.
Lemma sem_wf_sub_eq_subtyp : `( sem_sub Γ σ σ' Δ -> sem_ctx Δ' Δ' -> sem_ctx_subtyp Δ Δ' -> sem_sub Γ σ σ' Δ' ).
Proof. intros; eapply g1_sub_subtyp; eauto. Qed.

(* ---------- expressions: equalities ---------- *)
Lemma g1_sub_inv : forall Γ σ σ' Δ ρ ρ', sem_sub Γ σ σ' Δ -> ctx_rel Γ Γ ρ ρ' ->
  exists r r', {{ ⟦ σ ⟧s ρ ↘ r }} /\ {{ ⟦ σ' ⟧s ρ' ↘ r' }} /\ ctx_rel Δ Δ r r'.
Proof. intros * (_ & _ & H) Hρ; apply H; auto. Qed.

Lemma g1_per_univ_univ : forall i, per_univ (S i) (d_univ i) (d_univ i).
Proof. intros. exists (per_univ i). apply per_univ_elem_univ_intro; lia. Qed.

Lemma g1_rel_typ_univ : forall i j ρ ρ', j < i -> rel_typ i (a_typ j) ρ (a_typ j) ρ' (per_univ j).
Proof.
  intros. exists (d_univ j), (d_univ j). repeat split; try constructor. apply per_univ_elem_univ_intro; auto.
Qed.

Lemma sem_wf_exp_eq_typ_sub : `( sem_sub Γ σ σ Δ -> sem_exp Γ (a_sub (a_typ i) σ) (a_typ i) (a_typ (S i)) ).
Proof.
  intros Γ σ Δ i H. split; [apply H|]. exists (S (S i)). intros ρ ρ' Hρ.
  destruct (g1_sub_inv _ _ _ _ _ _ H Hρ) as (r & r' & H1 & H2 & H3).
  exists (per_univ (S i)). split; [apply g1_rel_typ_univ; lia|].
  exists (d_univ i), (d_univ i). repeat split; try constructor; [|apply g1_per_univ_univ].
  econstructor; eauto. constructor.
Qed.

Lemma sem_wf_exp_eq_nat_sub : `( sem_sub Γ σ σ Δ -> sem_exp Γ (a_sub a_nat σ) a_nat (a_typ 0) ).
Proof.
  intros Γ σ Δ H. split; [apply H|]. exists 1. intros ρ ρ' Hρ.
  destruct (g1_sub_inv _ _ _ _ _ _ H Hρ) as (r & r' & H1 & H2 & H3).
  exists (per_univ 0). split; [apply g1_rel_typ_univ; lia|].
  exists d_nat, d_nat. repeat split; try constructor.
  - econstructor; eauto. constructor.
  - exists per_nat. apply per_univ_elem_nat_intro.
Qed.

Lemma sem_wf_exp_eq_zero_sub : `( sem_sub Γ σ σ Δ -> sem_exp Γ (a_sub a_zero σ) a_zero a_nat ).
Proof.
  intros Γ σ Δ H. split; [apply H|]. exists 0. intros ρ ρ' Hρ.
  destruct (g1_sub_inv _ _ _ _ _ _ H Hρ) as (r & r' & H1 & H2 & H3).
  exists per_nat. split.
  - exists d_nat, d_nat. split; [constructor|]. split; [constructor|]. apply per_univ_elem_nat_intro.
  - exists d_zero, d_zero. repeat split; try constructor. econstructor; eauto. constructor.
Qed.

Lemma sem_wf_exp_eq_var : `( sem_ctx Γ Γ -> {{ #x : A ∈ Γ }} -> sem_exp Γ (a_var x) (a_var x) A ).
Proof. intros; apply sem_wf_vlookup; auto. Qed.

Lemma sem_wf_exp_eq_var_0_sub : `( sem_sub Γ σ σ Δ -> sem_exp Δ A A (a_typ i) -> sem_exp Γ M M (a_sub A σ) ->
    sem_exp Γ (a_sub (a_var 0) (a_extend σ M)) M (a_sub A σ) ).
Proof.
  intros Γ σ Δ A i M H1 H2 H3. destruct H3 as [Hc [j H3]]. split; auto. exists j. intros ρ ρ' Hρ.
  destruct (g1_sub_inv _ _ _ _ _ _ H1 Hρ) as (r & r' & E1 & E2 & E3).
  destruct (H3 ρ ρ' Hρ) as (R & Ht & m & m' & Hm & Hm' & Hmm').
  exists R. split; auto. exists m, m'. repeat split; auto.
  eapply eval_exp_sub; [eapply eval_sub_extend; eauto|constructor].
Qed.

Lemma sem_wf_exp_eq_var_S_sub : `( sem_sub Γ σ σ Δ -> sem_exp Δ A A (a_typ i) -> sem_exp Γ M M (a_sub A σ) -> {{ #x : B ∈ Δ }} ->
    sem_exp Γ (a_sub (a_var (S x)) (a_extend σ M)) (a_sub (a_var x) σ) (a_sub B σ) ).
Proof.
  intros Γ σ Δ A i M x B H1 H2 H3 Hl. destruct H3 as [Hc [j H3]]. split; auto.
  destruct (g1_lookup _ _ _ Hl (proj1 (proj2 H1))) as (k & Hk). exists k. intros ρ ρ' Hρ.
  destruct (g1_sub_inv _ _ _ _ _ _ H1 Hρ) as (r & r' & E1 & E2 & E3).
  destruct (H3 ρ ρ' Hρ) as (R0 & Ht & m & m' & Hm & Hm' & Hmm').
  destruct (Hk _ _ E3) as (Rb & Hb & HRb).
  exists Rb. split; [eapply g1_rel_typ_sub; eauto|].
  exists (r x), (r' x). repeat split; auto.
  - eapply eval_exp_sub; [eapply eval_sub_extend; eauto|exact (eval_exp_var (S x) (extend_env r m))].
  - eapply eval_exp_sub; [eauto|constructor].
Qed.

Lemma sem_wf_exp_eq_var_weaken : `( sem_ctx (B :: Γ) (B :: Γ) -> {{ #x : A ∈ Γ }} ->
    sem_exp (B :: Γ) (a_sub (a_var x) a_weaken) (a_var (S x)) (a_sub A a_weaken) ).
Proof.
  intros * Hc Hl. split; auto.
  destruct (g1_lookup _ _ _ Hl (proj1 Hc)) as (k & Hk). exists k. intros ρ ρ' Hρ.
  apply g1_ctx_rel_cons in Hρ as [Hρ _].
  destruct (Hk _ _ Hρ) as (R & Ht & HR).
  exists R. split; [eapply g1_rel_typ_sub; [apply eval_sub_weaken|apply eval_sub_weaken|exact Ht]|].
  exists (ρ (S x)), (ρ' (S x)). repeat split; auto.
  - eapply eval_exp_sub; [apply eval_sub_weaken|exact (eval_exp_var x (drop_env ρ))].
  - constructor.
Qed.

Lemma sem_wf_exp_eq_sub_cong : `( sem_exp Δ M M' A -> sem_sub Γ σ σ' Δ -> sem_exp Γ (a_sub M σ) (a_sub M' σ') (a_sub A σ) ).
Proof. intros; eapply sem_exp_sub; eauto. Qed.

Lemma sem_wf_exp_eq_sub_id : `( sem_exp Γ M M A -> sem_exp Γ (a_sub M a_id) M A ).
Proof.
  intros. eapply g1_sem_exp_eeq_l; [|eauto]. intros ρ m. split; intros E.
  - apply g1_inv_sub_exp in E as (s & E1 & E2). apply g1_inv_id in E1. subst; auto.
  - eapply eval_exp_sub; eauto. constructor.
Qed.

Lemma sem_wf_exp_eq_sub_compose : `( sem_sub Γ τ τ Γ' -> sem_sub Γ' σ σ Γ'' -> sem_exp Γ'' M M A ->
    sem_exp Γ (a_sub M (a_compose σ τ)) (a_sub (a_sub M σ) τ) (a_sub A (a_compose σ τ)) ).
Proof.
  intros * H1 H2 H3.
  assert (H : sem_exp Γ (a_sub M (a_compose σ τ)) (a_sub M (a_compose σ τ)) (a_sub A (a_compose σ τ)))
    by (eapply sem_exp_sub; [eapply g1_sub_compose; eauto|exact H3]).
  eapply g1_sem_exp_eeq_r; [|exact H]. intros ρ m. split; intros E.
  - apply g1_inv_sub_exp in E as (s & E1 & E2). apply g1_inv_sub_exp in E2 as (t & E2 & E3).
    eapply eval_exp_sub; [|exact E3]. econstructor; eauto.
  - apply g1_inv_sub_exp in E as (s & E1 & E2). apply g1_inv_comp in E1 as (t & E1 & E3).
    eapply eval_exp_sub; [exact E1|]. eapply eval_exp_sub; eauto.
Qed.

Lemma sem_wf_exp_eq_subtyp : `( sem_exp Γ M M' A -> sem_exp Γ A' A' (a_typ i) -> sem_subtyp Γ A A' -> sem_exp Γ M M' A' ).
Proof. intros; eapply sem_exp_conv_subtyp; eauto. Qed.
Lemma sem_wf_exp_eq_sym : `( sem_exp Γ M M' A -> sem_exp Γ M' M A ).
Proof. intros; apply sem_exp_sym; auto. Qed.
Lemma sem_wf_exp_eq_trans : `( sem_exp Γ M M' A -> sem_exp Γ M' M'' A -> sem_exp Γ M M'' A ).
Proof. intros; eapply sem_exp_trans; eauto. Qed.

(* ---------- subtyping ---------- *)
Lemma sem_wf_subtyp_refl : `( sem_exp Γ M' M' (a_typ i) -> sem_exp Γ M M' (a_typ i) -> sem_subtyp Γ M M' ).
Proof.
  intros Γ M' i M H1 H2.
  pose proof (sem_exp_refl_l _ _ _ _ H2) as H2l. pose proof (sem_exp_refl_l _ _ _ _ H1) as H1l.
  split; [apply H1|]. exists i, i. intros ρ ρ' Hρ.
  destruct (g1_sem_typ_inv _ _ _ _ _ _ H2l Hρ) as (a & a' & R & E1 & E2 & E3).
  destruct (g1_sem_typ_inv _ _ _ _ _ _ H1l Hρ) as (b & b' & R' & F1 & F2 & F3).
  destruct (g1_sem_typ_inv _ _ _ _ _ _ H2 (g1_ctx_rel_refl_l _ _ _ Hρ)) as (c & c' & S & G1 & G2 & G3).
  g1_det.
  exists R, R'. split; [do 2 eexists; eauto|]. split; [do 2 eexists; eauto|].
  intros m m' Hm. eapply g1_elem_transport; [exact E3|exact F3|exact G3|exact Hm].
Qed.

Lemma sem_wf_subtyp_trans : `( sem_subtyp Γ M M' -> sem_subtyp Γ M' M'' -> sem_subtyp Γ M M'' ).
Proof.
  intros Γ M M' M'' [Hc [i1 [j1 H1]]] [_ [i2 [j2 H2]]]. split; auto. exists i1, j2. intros ρ ρ' Hρ.
  destruct (H1 ρ ρ' Hρ) as (R & R1 & Ht & (a & a' & Ha & Ha' & HR1) & Hs1).
  destruct (H2 ρ ρ' Hρ) as (R2 & R3 & (b & b' & Hb & Hb' & HR2) & Ht3 & Hs2).
  g1_det.
  exists R, R3. split; auto. split; auto.
  intros m m' Hm. apply Hs2. eapply g1_per_same in HR1; [|exact HR2]. apply HR1; auto.
Qed.

Lemma sem_wf_subtyp_univ : `( sem_ctx Γ Γ -> i < j -> sem_subtyp Γ (a_typ i) (a_typ j) ).
Proof.
  intros Γ i j Hc Hij. split; auto. exists (S i), (S j). intros ρ ρ' Hρ.
  exists (per_univ i), (per_univ j). split; [apply g1_rel_typ_univ; lia|]. split; [apply g1_rel_typ_univ; lia|].
  intros m m' (R & HR). exists R. eapply per_univ_elem_cumu; eauto; lia.
Qed.

Lemma g1_fam_incl : forall Γ A A' B B' i,
  sem_exp Γ A A (a_typ i) -> sem_exp Γ A' A' (a_typ i) -> sem_exp Γ A A' (a_typ i) ->
  sem_exp (A :: Γ) B B (a_typ i) -> sem_exp (A' :: Γ) B' B' (a_typ i) -> sem_subtyp (A' :: Γ) B B' ->
  forall ρ ρ', ctx_rel Γ Γ ρ ρ' ->
  exists a a' b b' in1 in2, {{ ⟦ A ⟧ ρ ↘ a }} /\ {{ ⟦ A ⟧ ρ' ↘ a' }} /\ {{ ⟦ A' ⟧ ρ ↘ b }} /\ {{ ⟦ A' ⟧ ρ' ↘ b' }} /\
    per_univ_elem i in1 a a' /\ per_univ_elem i in2 b b' /\ rel_equiv in1 in2 /\
    (forall c c', in1 c c' -> exists x x' R, {{ ⟦ B ⟧ ρ ↦ c ↘ x }} /\ {{ ⟦ B ⟧ ρ' ↦ c' ↘ x' }} /\ per_univ_elem i R x x') /\
    (forall c c', in2 c c' -> exists x x' R, {{ ⟦ B' ⟧ ρ ↦ c ↘ x }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ x' }} /\ per_univ_elem i R x x') /\
    (forall c c' r r', in1 c c' -> fam_rel i B ρ B ρ' c c' r r' -> fam_rel i B' ρ B' ρ' c c' r r').
Proof.
  intros * H1 H2 H3 H4 H5 H6 ρ ρ' Hρ.
  destruct (g1_sem_typ_inv _ _ _ _ _ _ H1 Hρ) as (a & a' & in1 & E1 & E2 & E3).
  destruct (g1_sem_typ_inv _ _ _ _ _ _ H2 Hρ) as (b & b' & in2 & F1 & F2 & F3).
  destruct (g1_sem_typ_inv _ _ _ _ _ _ H3 (g1_ctx_rel_refl_l _ _ _ Hρ)) as (a0 & b0 & S & G1 & G2 & G3).
  assert (Ea0 : a0 = a) by (eapply eval_exp_det; eauto). subst a0.
  assert (Eb0 : b0 = b) by (eapply eval_exp_det; eauto). subst b0.
  assert (Hq : rel_equiv in1 in2) by (eapply g1_per_conn; [exact E3|exact F3|exact G3]).
  assert (X1 : forall c c', in1 c c' -> ctx_rel (A :: Γ) (A :: Γ) (extend_env ρ c) (extend_env ρ' c')).
  { intros. eapply (ctx_rel_extend Γ A ρ ρ' i in1); [exact Hρ| |auto]. exists a, a'; auto. }
  assert (X2 : forall c c', in2 c c' -> ctx_rel (A' :: Γ) (A' :: Γ) (extend_env ρ c) (extend_env ρ' c')).
  { intros. eapply (ctx_rel_extend Γ A' ρ ρ' i in2); [exact Hρ| |auto]. exists b, b'; auto. }
  exists a, a', b, b', in1, in2. repeat (split; [assumption|]).
  split.
  - intros c c' Hc. destruct (g1_sem_typ_inv _ _ _ _ _ _ H4 (X1 _ _ Hc)) as (x & x' & R & Hx & Hx' & HR). exists x, x', R; auto.
  - split.
    + intros c c' Hc. destruct (g1_sem_typ_inv _ _ _ _ _ _ H5 (X2 _ _ Hc)) as (x & x' & R & Hx & Hx' & HR). exists x, x', R; auto.
    + intros c c' r r' Hc (x & x' & R & Hx & Hx' & HR & Hr).
      assert (Hc2 : in2 c c') by (apply Hq; auto).
      destruct H6 as [_ [i0 [j0 H6]]].
      destruct (H6 _ _ (X2 _ _ Hc2)) as (Rs & Rs' & (x0 & x0' & Hx0 & Hx0' & HRs) & (y & y' & Hy & Hy' & HRs') & Hsub).
      destruct (g1_sem_typ_inv _ _ _ _ _ _ H5 (X2 _ _ Hc2)) as (y0 & y0' & R2 & Hy0 & Hy0' & HR2).
      assert (Ex : x0 = x) by (eapply eval_exp_det; eauto). subst x0.
      assert (Ex' : x0' = x') by (eapply eval_exp_det; eauto). subst x0'.
      assert (Ey : y0 = y) by (eapply eval_exp_det; eauto). subst y0.
      assert (Ey' : y0' = y') by (eapply eval_exp_det; eauto). subst y0'.
      assert (E1' : rel_equiv R Rs) by (eapply g1_per_same; [exact HR|exact HRs]).
      assert (E2' : rel_equiv R2 Rs') by (eapply g1_per_same; [exact HR2|exact HRs']).
      exists y, y', R2. repeat split; auto. apply E2', Hsub, E1'; auto.
Qed.

Lemma sem_wf_subtyp_pi : `( sem_exp Γ A A (a_typ i) -> sem_exp Γ A' A' (a_typ i) -> sem_exp Γ A A' (a_typ i) ->
    sem_exp (A :: Γ) B B (a_typ i) -> sem_exp (A' :: Γ) B' B' (a_typ i) -> sem_subtyp (A' :: Γ) B B' ->
    sem_subtyp Γ (a_pi A B) (a_pi A' B') ).
Proof.
  intros Γ A i A' B B' H1 H2 H3 H4 H5 H6.
  split; [apply H1|]. exists i, i. intros ρ ρ' Hρ.
  destruct (g1_fam_incl _ _ _ _ _ _ H1 H2 H3 H4 H5 H6 _ _ Hρ)
    as (a & a' & b & b' & in1 & in2 & E1 & E2 & E3 & E4 & P1 & P2 & Hq & Q1 & Q2 & Incl).
  exists (per_func in1 (fam_rel i B ρ B ρ')), (per_func in2 (fam_rel i B' ρ B' ρ')).
  split; [|split].
  - exists (d_pi a ρ B), (d_pi a' ρ' B). split; [constructor; auto|]. split; [constructor; auto|].
    apply per_univ_elem_pi_intro; auto.
  - exists (d_pi b ρ B'), (d_pi b' ρ' B'). split; [constructor; auto|]. split; [constructor; auto|].
    apply per_univ_elem_pi_intro; auto.
  - intros f f' Hf c c' Hc. apply Hq in Hc. destruct (Hf _ _ Hc) as (r & r' & Hr & Hr' & Hfr).
    exists r, r'. split; [exact Hr|]. split; [exact Hr'|]. apply Incl; auto.
Qed.

Lemma sem_wf_subtyp_sigma : `( sem_exp Γ A A (a_typ i) -> sem_exp Γ A' A' (a_typ i) -> sem_exp Γ A A' (a_typ i) ->
    sem_exp (A :: Γ) B B (a_typ i) -> sem_exp (A' :: Γ) B' B' (a_typ i) -> sem_subtyp (A' :: Γ) B B' ->
    sem_subtyp Γ (a_sigma A B) (a_sigma A' B') ).
Proof.
  intros Γ A i A' B B' H1 H2 H3 H4 H5 H6.
  split; [apply H1|]. exists i, i. intros ρ ρ' Hρ.
  destruct (g1_fam_incl _ _ _ _ _ _ H1 H2 H3 H4 H5 H6 _ _ Hρ)
    as (a & a' & b & b' & in1 & in2 & E1 & E2 & E3 & E4 & P1 & P2 & Hq & Q1 & Q2 & Incl).
  exists (per_sigma in1 (fam_rel i B ρ B ρ')), (per_sigma in2 (fam_rel i B' ρ B' ρ')).
  split; [|split].
  - exists (d_sigma a ρ B), (d_sigma a' ρ' B). split; [constructor; auto|]. split; [constructor; auto|].
    apply per_univ_elem_sigma_intro; auto.
  - exists (d_sigma b ρ B'), (d_sigma b' ρ' B'). split; [constructor; auto|]. split; [constructor; auto|].
    apply per_univ_elem_sigma_intro; auto.
  - intros p p' (m & m' & n & n' & Hm & Hm' & Hn & Hn' & Hin & Hfam).
    exists m, m', n, n'. split; [exact Hm|]. split; [exact Hm'|]. split; [exact Hn|]. split; [exact Hn'|]. split; [apply Hq; auto|apply Incl; auto].
Qed.

(* ======== FT_G2.v ======== *)
From Stdlib Require Import Lia List Relations.Relation_Definitions.
Generalizable All Variables.

(* ---------- evaluation inversion helpers ---------- *)
Lemma g2_eval_typ_inv : forall i ρ a, eval_exp (a_typ i) ρ a -> a = d_univ i.
Proof. intros. inversion H; subst; reflexivity. Qed.

Lemma g2_eval_nat_inv : forall ρ a, eval_exp a_nat ρ a -> a = d_nat.
Proof. intros. inversion H; subst; reflexivity. Qed.

Lemma g2_eval_sub_inv : forall M σ ρ x, eval_exp (a_sub M σ) ρ x -> exists ρσ, eval_sub σ ρ ρσ /\ eval_exp M ρσ x.
Proof. intros. inversion H; subst. eauto. Qed.

Lemma g2_eval_extend_inv : forall σ M ρ ρ'', eval_sub (a_extend σ M) ρ ρ'' ->
  exists ρσ m, ρ'' = extend_env ρσ m /\ eval_sub σ ρ ρσ /\ eval_exp M ρ m.
Proof. intros. inversion H; subst. eauto. Qed.

Lemma g2_eval_compose_inv : forall σ τ ρ ρ'', eval_sub (a_compose σ τ) ρ ρ'' ->
  exists ρτ, eval_sub τ ρ ρτ /\ eval_sub σ ρτ ρ''.
Proof. intros. inversion H; subst. eauto. Qed.

Lemma g2_eval_weaken_inv : forall ρ ρ'', eval_sub a_weaken ρ ρ'' -> ρ'' = drop_env ρ.
Proof. intros. inversion H; subst. reflexivity. Qed.

Lemma g2_eval_id_inv : forall ρ ρ'', eval_sub a_id ρ ρ'' -> ρ'' = ρ.
Proof. intros. inversion H; subst. reflexivity. Qed.

Lemma g2_eval_var_inv : forall x ρ d, eval_exp (a_var x) ρ d -> d = ρ x.
Proof. intros. inversion H; subst. reflexivity. Qed.

Lemma g2_eval_succ_inv : forall M ρ d, eval_exp (a_succ M) ρ d -> exists m, d = d_succ m /\ eval_exp M ρ m.
Proof. intros. inversion H; subst. eauto. Qed.

Lemma g2_eval_natrec_inv : forall M A MZ MS ρ r, eval_exp (a_natrec A MZ MS M) ρ r ->
  exists m, eval_exp M ρ m /\ eval_natrec A MZ MS m ρ r.
Proof. intros. inversion H; subst. eauto. Qed.

Lemma g2_eval_sub_extend_id : forall A M ρ x,
  eval_exp (a_sub A (a_extend a_id M)) ρ x <-> exists m, eval_exp M ρ m /\ eval_exp A (extend_env ρ m) x.
Proof.
  split; intro H.
  - apply g2_eval_sub_inv in H as [ρσ [H1 H2]].
    apply g2_eval_extend_inv in H1 as [ρ1 [m [-> [H3 H4]]]].
    apply g2_eval_id_inv in H3 as ->. eauto.
  - destruct H as [m [? ?]].
    econstructor; [|eassumption].
    econstructor; [constructor|assumption].
Qed.

Lemma g2_eval_sub_wk2_succ : forall A ρ x,
  eval_exp (a_sub A (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) ρ x
  <-> eval_exp A (extend_env (drop_env (drop_env ρ)) (d_succ (ρ 1))) x.
Proof.
  split; intro H.
  - apply g2_eval_sub_inv in H as [ρσ [H1 H2]].
    apply g2_eval_extend_inv in H1 as [ρ1 [m [-> [H3 H4]]]].
    apply g2_eval_compose_inv in H3 as [ρ2 [H5 H6]].
    apply g2_eval_weaken_inv in H5 as ->.
    apply g2_eval_weaken_inv in H6 as ->.
    apply g2_eval_succ_inv in H4 as [m' [-> H7]].
    apply g2_eval_var_inv in H7 as ->.
    assumption.
  - econstructor; [|eassumption].
    econstructor.
    + eapply eval_sub_compose; constructor.
    + repeat constructor.
Qed.

(* ---------- semantic natrec ---------- *)
Definition g2_HA i A1 ρ1 A2 ρ2 : Prop :=
  forall m m', per_nat m m' -> exists a a' R,
    eval_exp A1 (extend_env ρ1 m) a /\ eval_exp A2 (extend_env ρ2 m') a' /\ per_univ_elem i R a a'.

Definition g2_HZ i A1 MZ1 ρ1 A2 MZ2 ρ2 : Prop :=
  exists mz mz' a a' R,
    eval_exp MZ1 ρ1 mz /\ eval_exp MZ2 ρ2 mz' /\
    eval_exp A1 (extend_env ρ1 d_zero) a /\ eval_exp A2 (extend_env ρ2 d_zero) a' /\
    per_univ_elem i R a a' /\ R mz mz'.

Definition g2_HS i A1 MS1 ρ1 A2 MS2 ρ2 : Prop :=
  forall m m' r r' a a' R, per_nat m m' ->
    eval_exp A1 (extend_env ρ1 m) a -> eval_exp A2 (extend_env ρ2 m') a' ->
    per_univ_elem i R a a' -> R r r' ->
    exists ms ms' b b' R2,
      eval_exp MS1 (extend_env (extend_env ρ1 m) r) ms /\
      eval_exp MS2 (extend_env (extend_env ρ2 m') r') ms' /\
      eval_exp A1 (extend_env ρ1 (d_succ m)) b /\ eval_exp A2 (extend_env ρ2 (d_succ m')) b' /\
      per_univ_elem i R2 b b' /\ R2 ms ms'.

Lemma g2_natrec_per_bot : forall i A1 MS1 ρ1 A2 MS2 ρ2 mz mz' c c',
  g2_HA i A1 ρ1 A2 ρ2 ->
  g2_HS i A1 MS1 ρ1 A2 MS2 ρ2 ->
  (exists a a' R, eval_exp A1 (extend_env ρ1 d_zero) a /\ eval_exp A2 (extend_env ρ2 d_zero) a' /\
     per_univ_elem i R a a' /\ R mz mz') ->
  per_bot c c' ->
  per_bot (d_natrec ρ1 A1 mz MS1 c) (d_natrec ρ2 A2 mz' MS2 c').
Proof.
  intros i A1 MS1 ρ1 A2 MS2 ρ2 mz mz' c c' HA HS [az [az' [Rz [Ez1 [Ez2 [Hz Rmz]]]]]] Hc s.
  assert (Hn : per_nat (d_neut d_nat (d_var s)) (d_neut d_nat (d_var s)))
    by (constructor; apply per_bot_var).
  destruct (HA _ _ Hn) as [as1 [as2 [Rs [E1 [E2 Hs]]]]].
  pose proof (per_univ_elem_realize _ _ _ _ Hs) as [Ttop [_ Rbot]].
  destruct (Ttop (S s)) as [B' [HB1 HB2]].
  pose proof (per_univ_elem_realize _ _ _ _ Hz) as [_ [Rtopz _]].
  destruct (Rtopz _ _ Rmz s) as [MZ' [HZ1 HZ2]].
  assert (Hn' : per_nat (d_succ (d_neut d_nat (d_var s))) (d_succ (d_neut d_nat (d_var s)))) by (constructor; exact Hn).
  destruct (HS _ _ _ _ _ _ _ Hn E1 E2 Hs (Rbot _ _ (per_bot_var (S s))))
    as [ms [ms' [bs [bs' [R2 [Em1 [Em2 [Eb1 [Eb2 [H2 Rms]]]]]]]]]].
  pose proof (per_univ_elem_realize _ _ _ _ H2) as [_ [Rtop2 _]].
  destruct (Rtop2 _ _ Rms (S (S s))) as [MS' [HS1 HS2]].
  destruct (Hc s) as [M [Hc1 Hc2]].
  exists (ne_natrec B' MZ' MS' M); split; eapply read_ne_natrec; eassumption.
Qed.

Lemma g2_natrec_main : forall i A1 MZ1 MS1 ρ1 A2 MZ2 MS2 ρ2,
  g2_HA i A1 ρ1 A2 ρ2 -> g2_HZ i A1 MZ1 ρ1 A2 MZ2 ρ2 -> g2_HS i A1 MS1 ρ1 A2 MS2 ρ2 ->
  forall m m', per_nat m m' -> exists r r' a a' R,
    eval_natrec A1 MZ1 MS1 m ρ1 r /\ eval_natrec A2 MZ2 MS2 m' ρ2 r' /\
    eval_exp A1 (extend_env ρ1 m) a /\ eval_exp A2 (extend_env ρ2 m') a' /\
    per_univ_elem i R a a' /\ R r r'.
Proof.
  intros i A1 MZ1 MS1 ρ1 A2 MZ2 MS2 ρ2 HA HZ HS m m' Hm.
  destruct HZ as [mz [mz' [az [az' [Rz [Hmz1 [Hmz2 [Hz1 [Hz2 [Hz Rmz]]]]]]]]]].
  induction Hm.
  - exists mz, mz', az, az', Rz. repeat split; try assumption; constructor; assumption.
  - destruct IHHm as [r [r' [a [a' [R [E1 [E2 [E3 [E4 [E5 E6]]]]]]]]]].
    destruct (HS _ _ _ _ _ _ _ Hm E3 E4 E5 E6) as [ms [ms' [b [b' [R2 [F1 [F2 [F3 [F4 [F5 F6]]]]]]]]]].
    exists ms, ms', b, b', R2. repeat split; try assumption; econstructor; eassumption.
  - destruct (HA _ _ (per_nat_neut a a' c c' H)) as [a1 [a2 [R [E1 [E2 E3]]]]].
    exists (d_neut a1 (d_natrec ρ1 A1 mz MS1 c)), (d_neut a2 (d_natrec ρ2 A2 mz' MS2 c')), a1, a2, R.
    repeat split; try assumption.
    + econstructor; eassumption.
    + econstructor; eassumption.
    + apply (per_univ_elem_realize _ _ _ _ E3).
      eapply g2_natrec_per_bot; try eassumption. 
      exists az, az', Rz. repeat split; assumption.
Qed.

(* ---------- extracting the hypotheses from semantic judgments ---------- *)
Lemma g2_eval_zero_inv : forall ρ d, eval_exp a_zero ρ d -> d = d_zero.
Proof. intros. inversion H; subst. reflexivity. Qed.

Lemma g2_conv_rel : forall i j R1 R a a' a'' m m',
  per_univ_elem i R1 a a' -> per_univ_elem j R a a'' -> R m m' -> R1 m m'.
Proof.
  intros * H1 H2 H3.
  pose proof (per_univ_elem_right_irrel _ _ _ _ _ _ _ H1 H2) as E.
  apply E. assumption.
Qed.

Lemma g2_rel_typ_nat : forall i ρ1 ρ2, rel_typ i a_nat ρ1 a_nat ρ2 per_nat.
Proof.
  intros. exists d_nat, d_nat. refine (conj (eval_exp_nat _) (conj (eval_exp_nat _) _)). apply per_univ_elem_nat_intro.
Qed.

Lemma g2_ctx_ext_nat : forall Δ ρ1 ρ2 m m',
  ctx_rel Δ Δ ρ1 ρ2 -> per_nat m m' ->
  ctx_rel (a_nat :: Δ) (a_nat :: Δ) (extend_env ρ1 m) (extend_env ρ2 m').
Proof. intros. eapply ctx_rel_extend; [eassumption| apply (g2_rel_typ_nat 0) |assumption]. Qed.

Lemma g2_sem_typ_inv : forall Γ A A' i ρ ρ', sem_exp Γ A A' (a_typ i) -> ctx_rel Γ Γ ρ ρ' ->
  exists a a' R, eval_exp A ρ a /\ eval_exp A' ρ' a' /\ per_univ_elem i R a a'.
Proof.
  intros * [_ [j H]] Hρ.
  destruct (H _ _ Hρ) as [R [[t1 [t2 [E1 [E2 Hu]]]] [a [a' [E3 [E4 Hr]]]]]].
  apply g2_eval_typ_inv in E1. apply g2_eval_typ_inv in E2. subst.
  destruct (per_univ_elem_univ_inv _ _ _ _ Hu) as [_ [_ Hq]].
  apply Hq in Hr. destruct Hr as [R' Hr]. eauto 10.
Qed.

Lemma g2_sem_HA : forall Δ A A' i ρ1 ρ2,
  sem_exp (a_nat :: Δ) A A' (a_typ i) -> ctx_rel Δ Δ ρ1 ρ2 -> g2_HA i A ρ1 A' ρ2.
Proof.
  intros * H Hρ m m' Hm.
  eapply g2_sem_typ_inv; [exact H|]. apply g2_ctx_ext_nat; assumption.
Qed.

Lemma g2_sem_HZ : forall Δ A A' MZ MZ' i ρ1 ρ2,
  sem_exp (a_nat :: Δ) A A' (a_typ i) ->
  sem_exp Δ MZ MZ' (a_sub A (a_extend a_id a_zero)) ->
  ctx_rel Δ Δ ρ1 ρ2 -> g2_HZ i A MZ ρ1 A' MZ' ρ2.
Proof.
  intros * HA [_ [j H]] Hρ.
  destruct (H _ _ Hρ) as [R [[t1 [t2 [E1 [E2 Hu]]]] [mz [mz' [Em1 [Em2 Hr]]]]]].
  apply g2_eval_sub_extend_id in E1 as [z1 [Ez1 E1]].
  apply g2_eval_sub_extend_id in E2 as [z2 [Ez2 E2]].
  apply g2_eval_zero_inv in Ez1. apply g2_eval_zero_inv in Ez2. subst.
  destruct (g2_sem_HA _ _ _ _ _ _ HA Hρ d_zero d_zero per_nat_zero) as [a0 [a0' [R1 [F1 [F2 F3]]]]].
  assert (a0 = t1) by (eapply eval_exp_det; eassumption). subst.
  exists mz, mz', t1, a0', R1. repeat split; try assumption.
  eapply g2_conv_rel; [exact F3 | exact Hu | exact Hr].
Qed.

Lemma g2_sem_HS : forall Δ A A' MS MS' i ρ1 ρ2,
  sem_exp (a_nat :: Δ) A A (a_typ i) ->
  sem_exp (a_nat :: Δ) A A' (a_typ i) ->
  sem_exp (A :: a_nat :: Δ) MS MS' (a_sub A (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) ->
  ctx_rel Δ Δ ρ1 ρ2 -> g2_HS i A MS ρ1 A' MS' ρ2.
Proof.
  intros * HAA HAA' [_ [j HMS]] Hρ m m' r r' a a' R Hm E1 E2 Hu Hr.
  destruct (g2_sem_HA _ _ _ _ _ _ HAA Hρ m m' Hm) as [a0 [a0' [R0 [F1 [F2 F3]]]]].
  assert (a0 = a) by (eapply eval_exp_det; eassumption). subst a0.
  assert (Hc : ctx_rel (A :: a_nat :: Δ) (A :: a_nat :: Δ)
                 (extend_env (extend_env ρ1 m) r) (extend_env (extend_env ρ2 m') r')).
  { eapply ctx_rel_extend.
    - apply g2_ctx_ext_nat; eassumption.
    - exists a, a0'. eauto.
    - eapply g2_conv_rel; [exact F3|exact Hu|exact Hr]. }
  destruct (HMS _ _ Hc) as [R3 [[t1 [t2 [E3 [E4 Hu3]]]] [ms [ms' [Em1 [Em2 Hr3]]]]]].
  apply g2_eval_sub_wk2_succ in E3. apply g2_eval_sub_wk2_succ in E4.
  change (eval_exp A (extend_env ρ1 (d_succ m)) t1) in E3.
  change (eval_exp A (extend_env ρ2 (d_succ m')) t2) in E4.
  destruct (g2_sem_HA _ _ _ _ _ _ HAA' Hρ _ _ (per_nat_succ _ _ Hm)) as [b0 [b0' [R4 [G1 [G2 G3]]]]].
  assert (b0 = t1) by (eapply eval_exp_det; eassumption). subst b0.
  exists ms, ms', t1, b0', R4. repeat split; try assumption.
  eapply g2_conv_rel; [exact G3 | exact Hu3 | exact Hr3].
Qed.

Lemma g2_sem_nat_inv : forall Γ M M' ρ ρ', sem_exp Γ M M' a_nat -> ctx_rel Γ Γ ρ ρ' ->
  exists m m', eval_exp M ρ m /\ eval_exp M' ρ' m' /\ per_nat m m'.
Proof.
  intros * [_ [j H]] Hρ.
  destruct (H _ _ Hρ) as [R [[t1 [t2 [E1 [E2 Hu]]]] [m [m' [Em1 [Em2 Hr]]]]]].
  apply g2_eval_nat_inv in E1. apply g2_eval_nat_inv in E2. subst.
  destruct (per_univ_elem_nat_inv _ _ _ Hu) as [_ Hq].
  apply Hq in Hr. eauto.
Qed.

Lemma sem_wf_exp_eq_natrec_cong : `(
  sem_exp (a_nat :: Γ) A A (a_typ i) ->
  sem_exp (a_nat :: Γ) A A' (a_typ i) ->
  sem_exp Γ MZ MZ' (a_sub A (a_extend a_id a_zero)) ->
  sem_exp (A :: a_nat :: Γ) MS MS' (a_sub A (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) ->
  sem_exp Γ M M' a_nat ->
  sem_exp Γ (a_natrec A MZ MS M) (a_natrec A' MZ' MS' M') (a_sub A (a_extend a_id M)) ).
Proof.
  intros * HAA HAA' HZ HS HM.
  split; [eapply sem_exp_ctx; exact HM|].
  exists i. intros ρ ρ' Hρ.
  pose proof (ctx_rel_refl_r _ _ _ _ Hρ) as Hρ'.
  destruct (g2_sem_nat_inv _ _ _ _ _ HM Hρ) as [m [m' [Em [Em' Hm]]]].
  destruct (g2_sem_nat_inv _ _ _ _ _ (sem_exp_refl_l _ _ _ _ HM) Hρ) as [m0 [m2 [Em0 [Em2 Hm2]]]].
  assert (m0 = m) by (eapply eval_exp_det; eassumption). subst m0.
  destruct (g2_natrec_main i A MZ MS ρ A' MZ' MS' ρ'
              (g2_sem_HA _ _ _ _ _ _ HAA' Hρ) (g2_sem_HZ _ _ _ _ _ _ _ _ HAA' HZ Hρ)
              (g2_sem_HS _ _ _ _ _ _ _ _ HAA HAA' HS Hρ) _ _ Hm)
    as [r [r' [a [a1' [R1 [N1 [N2 [Ea [Ea1 [Hu1 Hr1]]]]]]]]]].
  destruct (g2_sem_HA _ _ _ _ _ _ HAA Hρ _ _ Hm2) as [a0 [a2 [R0 [F1 [F2 F3]]]]].
  assert (a0 = a) by (eapply eval_exp_det; eassumption). subst a0.
  exists R0. split.
  - exists a, a2. split; [|split; [|exact F3]].
    + apply g2_eval_sub_extend_id. eauto.
    + apply g2_eval_sub_extend_id. eauto.
  - exists r, r'. split; [|split].
    + econstructor; eassumption.
    + econstructor; eassumption.
    + eapply g2_conv_rel; [exact F3 | exact Hu1 | exact Hr1].
Qed.

Lemma sem_wf_natrec : `(
  sem_exp (a_nat :: Γ) A A (a_typ i) ->
  sem_exp Γ MZ MZ (a_sub A (a_extend a_id a_zero)) ->
  sem_exp (A :: a_nat :: Γ) MS MS (a_sub A (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) ->
  sem_exp Γ M M a_nat ->
  sem_exp Γ (a_natrec A MZ MS M) (a_natrec A MZ MS M) (a_sub A (a_extend a_id M)) ).
Proof.
  intros * HA HZ HS HM.
  eapply sem_wf_exp_eq_natrec_cong; eassumption.
Qed.

Lemma sem_wf_exp_eq_nat_beta_zero : `(
  sem_exp (a_nat :: Γ) A A (a_typ i) ->
  sem_exp Γ MZ MZ (a_sub A (a_extend a_id a_zero)) ->
  sem_exp (A :: a_nat :: Γ) MS MS (a_sub A (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) ->
  sem_exp Γ (a_natrec A MZ MS a_zero) MZ (a_sub A (a_extend a_id a_zero)) ).
Proof.
  intros * HA [Hctx [j HZ]] HS.
  split; [exact Hctx|].
  exists j. intros ρ ρ' Hρ.
  destruct (HZ _ _ Hρ) as [R [Ht [mz [mz' [Em1 [Em2 Hr]]]]]].
  exists R. split; [exact Ht|].
  exists mz, mz'. split; [|split; [exact Em2|exact Hr]].
  econstructor; [constructor|]. constructor. exact Em1.
Qed.

Lemma sem_wf_exp_eq_nat_beta_succ : `(
  sem_exp (a_nat :: Γ) A A (a_typ i) ->
  sem_exp Γ MZ MZ (a_sub A (a_extend a_id a_zero)) ->
  sem_exp (A :: a_nat :: Γ) MS MS (a_sub A (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) ->
  sem_exp Γ M M a_nat ->
  sem_exp Γ (a_natrec A MZ MS (a_succ M))
            (a_sub MS (a_extend (a_extend a_id M) (a_natrec A MZ MS M)))
            (a_sub A (a_extend a_id (a_succ M))) ).
Proof.
  intros * HAA HZ HS HM.
  split; [eapply sem_exp_ctx; exact HM|].
  exists i. intros ρ ρ' Hρ.
  destruct (g2_sem_nat_inv _ _ _ _ _ HM Hρ) as [m [m' [Em [Em' Hm]]]].
  destruct (g2_natrec_main i A MZ MS ρ A MZ MS ρ'
              (g2_sem_HA _ _ _ _ _ _ HAA Hρ) (g2_sem_HZ _ _ _ _ _ _ _ _ HAA HZ Hρ)
              (g2_sem_HS _ _ _ _ _ _ _ _ HAA HAA HS Hρ) _ _ Hm)
    as [r [r' [a [a1' [R1 [N1 [N2 [Ea [Ea1 [Hu1 Hr1]]]]]]]]]].
  destruct (g2_sem_HS _ _ _ _ _ _ _ _ HAA HAA HS Hρ _ _ _ _ _ _ _ Hm Ea Ea1 Hu1 Hr1)
    as [ms [ms' [b [b' [R2 [F1 [F2 [F3 [F4 [F5 F6]]]]]]]]]].
  exists R2. split.
  - exists b, b'. split; [|split; [|exact F5]];
      apply g2_eval_sub_extend_id; eexists; split; try eassumption; constructor; assumption.
  - exists ms, ms'. split; [|split; [|exact F6]].
    + econstructor; [constructor; exact Em|]. econstructor; eassumption.
    + econstructor; [|exact F2].
      econstructor; [econstructor; [constructor|exact Em']|].
      econstructor; [exact Em'|]. exact N2.
Qed.

(* ---------- simple rules ---------- *)
Lemma sem_wf_typ : `( sem_ctx Γ Γ -> sem_exp Γ (a_typ i) (a_typ i) (a_typ (S i)) ).
Proof.
  intros * Hc. split; [exact Hc|]. exists (S (S i)). intros ρ ρ' _.
  exists (per_univ (S i)). split.
  - exists (d_univ (S i)), (d_univ (S i)).
    split; [constructor|split; [constructor|apply per_univ_elem_univ_intro; lia]].
  - exists (d_univ i), (d_univ i). split; [constructor|split; [constructor|]].
    exists (per_univ i). apply per_univ_elem_univ_intro. lia.
Qed.

Lemma sem_wf_nat : `( sem_ctx Γ Γ -> sem_exp Γ a_nat a_nat (a_typ 0) ).
Proof.
  intros * Hc. split; [exact Hc|]. exists 1. intros ρ ρ' _.
  exists (per_univ 0). split.
  - exists (d_univ 0), (d_univ 0).
    split; [constructor|split; [constructor|apply per_univ_elem_univ_intro; lia]].
  - exists d_nat, d_nat. split; [constructor|split; [constructor|]].
    exists per_nat. apply per_univ_elem_nat_intro.
Qed.

Lemma sem_wf_zero : `( sem_ctx Γ Γ -> sem_exp Γ a_zero a_zero a_nat ).
Proof.
  intros * Hc. split; [exact Hc|]. exists 0. intros ρ ρ' _.
  exists per_nat. split; [apply g2_rel_typ_nat|].
  exists d_zero, d_zero. split; [constructor|split; [constructor|constructor]].
Qed.

Lemma sem_wf_exp_eq_succ_cong : `( sem_exp Γ M M' a_nat -> sem_exp Γ (a_succ M) (a_succ M') a_nat ).
Proof.
  intros * H. split; [eapply sem_exp_ctx; exact H|]. exists 0. intros ρ ρ' Hρ.
  destruct (g2_sem_nat_inv _ _ _ _ _ H Hρ) as [m [m' [E1 [E2 Hm]]]].
  exists per_nat. split; [apply g2_rel_typ_nat|].
  exists (d_succ m), (d_succ m'). split; [|split]; try (constructor; assumption).
Qed.

Lemma sem_wf_succ : `( sem_exp Γ M M a_nat -> sem_exp Γ (a_succ M) (a_succ M) a_nat ).
Proof. intros. apply sem_wf_exp_eq_succ_cong. assumption. Qed.

Lemma g2_sem_sub_inv : forall Γ σ σ' Δ ρ ρ', sem_sub Γ σ σ' Δ -> ctx_rel Γ Γ ρ ρ' ->
  exists ρσ ρ'σ, eval_sub σ ρ ρσ /\ eval_sub σ' ρ' ρ'σ /\ ctx_rel Δ Δ ρσ ρ'σ.
Proof. intros * [_ [_ H]] Hρ. destruct (H _ _ Hρ) as [a [b [? [? ?]]]]. eauto. Qed.

Lemma sem_wf_exp_eq_succ_sub : `(
  sem_sub Γ σ σ Δ -> sem_exp Δ M M a_nat ->
  sem_exp Γ (a_sub (a_succ M) σ) (a_succ (a_sub M σ)) a_nat ).
Proof.
  intros * Hs HM. split; [destruct Hs as [? _]; assumption|]. exists 0. intros ρ ρ' Hρ.
  destruct (g2_sem_sub_inv _ _ _ _ _ _ Hs Hρ) as [ρσ [ρ'σ [S1 [S2 Hσ]]]].
  destruct (g2_sem_nat_inv _ _ _ _ _ HM Hσ) as [m [m' [E1 [E2 Hm]]]].
  exists per_nat. split; [apply g2_rel_typ_nat|].
  exists (d_succ m), (d_succ m'). split; [|split].
  - econstructor; [exact S1|]. constructor. exact E1.
  - constructor. econstructor; eassumption.
  - constructor. exact Hm.
Qed.

(* ---------- natrec and substitution ---------- *)
Lemma g2_eval_sub_iff : forall M σ ρ ρσ x, eval_sub σ ρ ρσ ->
  (eval_exp (a_sub M σ) ρ x <-> eval_exp M ρσ x).
Proof.
  split; intro H1.
  - apply g2_eval_sub_inv in H1 as [ρ1 [H2 H3]].
    assert (ρ1 = ρσ) by (eapply eval_sub_det; eassumption). subst. assumption.
  - econstructor; eassumption.
Qed.

Lemma g2_eval_q : forall σ ρ ρσ m, eval_sub σ ρ ρσ ->
  eval_sub (a_extend (a_compose σ a_weaken) (a_var 0)) (extend_env ρ m) (extend_env ρσ m).
Proof.
  intros. eapply eval_sub_extend; [|constructor].
  eapply eval_sub_compose; [apply eval_sub_weaken|]. exact H.
Qed.

Lemma g2_transport_HA : forall i A σ ρσ ρσ' ρ',
  eval_sub σ ρ' ρσ' -> g2_HA i A ρσ A ρσ' -> g2_HA i A ρσ (a_sub A (a_extend (a_compose σ a_weaken) (a_var 0))) ρ'.
Proof.
  intros * Hσ H m m' Hm. destruct (H _ _ Hm) as [a [a' [R [E1 [E2 E3]]]]].
  exists a, a', R. split; [exact E1|split; [|exact E3]].
  apply g2_eval_sub_iff with (ρσ := extend_env ρσ' m'); [apply g2_eval_q; exact Hσ| exact E2].
Qed.

Lemma g2_transport_HZ : forall i A MZ σ ρσ ρσ' ρ',
  eval_sub σ ρ' ρσ' -> g2_HZ i A MZ ρσ A MZ ρσ' -> g2_HZ i A MZ ρσ (a_sub A (a_extend (a_compose σ a_weaken) (a_var 0))) (a_sub MZ σ) ρ'.
Proof.
  intros * Hσ [mz [mz' [a [a' [R [E1 [E2 [E3 [E4 [E5 E6]]]]]]]]]].
  exists mz, mz', a, a', R. repeat split; try assumption.
  - apply g2_eval_sub_iff with (ρσ := ρσ'); assumption.
  - apply g2_eval_sub_iff with (ρσ := extend_env ρσ' d_zero); [apply g2_eval_q; exact Hσ| exact E4].
Qed.

Lemma g2_transport_HS : forall i A MS σ ρσ ρσ' ρ',
  eval_sub σ ρ' ρσ' -> g2_HS i A MS ρσ A MS ρσ' ->
  g2_HS i A MS ρσ (a_sub A (a_extend (a_compose σ a_weaken) (a_var 0))) (a_sub MS (a_extend (a_compose (a_extend (a_compose σ a_weaken) (a_var 0)) a_weaken) (a_var 0))) ρ'.
Proof.
  intros * Hσ H m m' r r' a a' R Hm E1 E2 Hu Hr.
  assert (Hq : forall m, eval_sub (a_extend (a_compose σ a_weaken) (a_var 0)) (extend_env ρ' m) (extend_env ρσ' m)) by (intro; apply g2_eval_q; exact Hσ).
  apply g2_eval_sub_iff with (ρσ := extend_env ρσ' m') in E2; [|apply Hq].
  destruct (H _ _ _ _ _ _ _ Hm E1 E2 Hu Hr) as [ms [ms' [b [b' [R2 [F1 [F2 [F3 [F4 [F5 F6]]]]]]]]]].
  exists ms, ms', b, b', R2. repeat split; try assumption.
  - apply g2_eval_sub_iff with (ρσ := extend_env (extend_env ρσ' m') r');
      [apply g2_eval_q; apply Hq| exact F2].
  - apply g2_eval_sub_iff with (ρσ := extend_env ρσ' (d_succ m')); [apply Hq| exact F4].
Qed.

Lemma sem_wf_exp_eq_natrec_sub : `(
  sem_sub Γ σ σ Δ ->
  sem_exp (a_nat :: Δ) A A (a_typ i) ->
  sem_exp Δ MZ MZ (a_sub A (a_extend a_id a_zero)) ->
  sem_exp (A :: a_nat :: Δ) MS MS (a_sub A (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) ->
  sem_exp Δ M M a_nat ->
  sem_exp Γ (a_sub (a_natrec A MZ MS M) σ)
            (a_natrec (a_sub A (a_extend (a_compose σ a_weaken) (a_var 0))) (a_sub MZ σ) (a_sub MS (a_extend (a_compose (a_extend (a_compose σ a_weaken) (a_var 0)) a_weaken) (a_var 0))) (a_sub M σ))
            (a_sub A (a_extend σ (a_sub M σ))) ).
Proof.
  intros * Hs HAA HZ HS HM.
  split; [destruct Hs as [? _]; assumption|]. exists i. intros ρ ρ' Hρ.
  destruct (g2_sem_sub_inv _ _ _ _ _ _ Hs Hρ) as [ρσ [ρ'σ [S1 [S2 Hσ]]]].
  destruct (g2_sem_nat_inv _ _ _ _ _ HM Hσ) as [m [m' [Em [Em' Hm]]]].
  destruct (g2_natrec_main i A MZ MS ρσ (a_sub A (a_extend (a_compose σ a_weaken) (a_var 0))) (a_sub MZ σ) (a_sub MS (a_extend (a_compose (a_extend (a_compose σ a_weaken) (a_var 0)) a_weaken) (a_var 0))) ρ'
              (g2_transport_HA _ _ _ _ _ _ S2 (g2_sem_HA _ _ _ _ _ _ HAA Hσ))
              (g2_transport_HZ _ _ _ _ _ _ _ S2 (g2_sem_HZ _ _ _ _ _ _ _ _ HAA HZ Hσ))
              (g2_transport_HS _ _ _ _ _ _ _ S2 (g2_sem_HS _ _ _ _ _ _ _ _ HAA HAA HS Hσ)) _ _ Hm)
    as [r [r' [a [a1' [R1 [N1 [N2 [Ea [Ea1 [Hu1 Hr1]]]]]]]]]].
  destruct (g2_sem_HA _ _ _ _ _ _ HAA Hσ _ _ Hm) as [a0 [a2 [R0 [F1 [F2 F3]]]]].
  assert (a0 = a) by (eapply eval_exp_det; eassumption). subst a0.
  exists R0. split.
  - exists a, a2. split; [|split; [|exact F3]].
    + econstructor; [|exact F1]. econstructor; [exact S1|]. econstructor; eassumption.
    + econstructor; [|exact F2]. econstructor; [exact S2|]. econstructor; eassumption.
  - exists r, r'. split; [|split].
    + econstructor; [exact S1|]. econstructor; eassumption.
    + econstructor; [econstructor; eassumption|]. exact N2.
    + eapply g2_conv_rel; [exact F3 | exact Hu1 | exact Hr1].
Qed.

(* ======== FT_G3.v ======== *)
From Stdlib Require Import Lia List PeanoNat Relations.Relation_Definitions.
Generalizable All Variables.

(* ---------- general helpers ---------- *)
Ltac g3_det := repeat match goal with
  | H1 : eval_exp ?M ?ρ ?m1, H2 : eval_exp ?M ?ρ ?m2 |- _ =>
      assert_fails (constr_eq m1 m2);
      let E := fresh in assert (E : m1 = m2) by (eapply eval_exp_det; eassumption);
      first [subst m2 | subst m1]
  | H1 : eval_sub ?σ ?ρ ?m1, H2 : eval_sub ?σ ?ρ ?m2 |- _ =>
      assert_fails (constr_eq m1 m2);
      let E := fresh in assert (E : m1 = m2) by (eapply eval_sub_det; eassumption);
      first [subst m2 | subst m1]
  end.

Ltac g3_sub_id := eapply eval_exp_sub; [apply eval_sub_extend; [apply eval_sub_id | eassumption] | eassumption].

Lemma g3_eval_typ_inv : forall i ρ a, eval_exp (a_typ i) ρ a -> a = d_univ i.
Proof. intros. inversion H; reflexivity. Qed.

Lemma g3_eval_pi_inv : forall A B ρ p, eval_exp (a_pi A B) ρ p -> exists a, eval_exp A ρ a /\ p = d_pi a ρ B.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma g3_rel_typ : forall i A ρ ρ' a a' R,
    eval_exp A ρ a -> eval_exp A ρ' a' -> per_univ_elem i R a a' -> rel_typ i A ρ A ρ' R.
Proof. intros. exists a, a'; auto. Qed.

(* evaluation of q σ *)
Lemma g3_eval_q : forall σ ρ ρσ c, eval_sub σ ρ ρσ ->
    eval_sub (a_extend (a_compose σ a_weaken) (a_var 0)) (extend_env ρ c) (extend_env ρσ c).
Proof.
  intros. simpl. apply eval_sub_extend.
  - eapply eval_sub_compose; [apply eval_sub_weaken | exact H].
  - exact (eval_exp_var 0 (extend_env ρ c)).
Qed.

(* ---------- application ---------- *)
Lemma g3_app_core : forall j R a ρ B a1 ρ' B1 f f' i RA n0 n1 n2,
    per_univ_elem j R (d_pi a ρ B) (d_pi a1 ρ' B1) -> R f f' ->
    per_univ_elem i RA a a1 -> RA n0 n1 -> RA n0 n2 ->
    exists b0 b1 R1 r r', eval_exp B (extend_env ρ n0) b0 /\ eval_exp B1 (extend_env ρ' n1) b1 /\
      per_univ_elem j R1 b0 b1 /\ eval_app f n0 r /\ eval_app f' n2 r' /\ R1 r r'.
Proof.
  intros * Hp Hf HA H01 H02.
  destruct (per_univ_elem_pi_inv _ _ _ _ _ _ Hp) as (a' & ρ'' & B' & in_rel & Heq & Hin & Hfam & Hequiv).
  injection Heq as ? ? ?; subst.
  assert (Hrel : rel_equiv RA in_rel) by (eapply per_univ_elem_right_irrel; eauto).
  apply (proj1 (Hequiv _ _)) in Hf.
  destruct (Hfam n0 n1 (proj1 (Hrel _ _) H01)) as (b0 & b1 & R1 & Hb0 & Hb1 & HR1).
  destruct (Hf n0 n2 (proj1 (Hrel _ _) H02)) as (r & r' & Hr & Hr' & b & b' & R2 & Hb & Hb' & HR2 & Hrr).
  g3_det.
  assert (Heq2 : rel_equiv R1 R2) by (eapply per_univ_elem_right_irrel; eauto).
  exists b0, b1, R1, r, r'. repeat split; auto. apply (proj2 (Heq2 _ _)); auto.
Qed.

(* typing a type *)
Lemma g3_typ_inv : forall Γ A A' i, sem_exp Γ A A' (a_typ i) ->
    sem_ctx Γ Γ /\ forall ρ ρ', ctx_rel Γ Γ ρ ρ' ->
      exists a a' R, eval_exp A ρ a /\ eval_exp A' ρ' a' /\ per_univ_elem i R a a'.
Proof.
  intros * [Hc [j H]]. split; [exact Hc|]. intros ρ ρ' Hr.
  destruct (H _ _ Hr) as (R & (u & u' & Hu & Hu' & Hp) & (a & a' & Ha & Ha' & HR)).
  apply g3_eval_typ_inv in Hu, Hu'; subst.
  destruct (per_univ_elem_univ_inv _ _ _ _ Hp) as (_ & _ & Heq).
  destruct (proj1 (Heq a a') HR) as [R' HR'].
  eexists _, _, _; eauto.
Qed.

Lemma g3_typ_intro : forall Γ A A' i, sem_ctx Γ Γ ->
    (forall ρ ρ', ctx_rel Γ Γ ρ ρ' ->
      exists a a' R, eval_exp A ρ a /\ eval_exp A' ρ' a' /\ per_univ_elem i R a a') ->
    sem_exp Γ A A' (a_typ i).
Proof.
  intros * Hc H. split; [exact Hc|]. exists (S i). intros ρ ρ' Hr.
  destruct (H _ _ Hr) as (a & a' & R & Ha & Ha' & HR).
  exists (per_univ i). split.
  - exists (d_univ i), (d_univ i). split; [apply eval_exp_typ | split; [apply eval_exp_typ | apply per_univ_elem_univ_intro; lia]].
  - exists a, a'. split; [auto|split; [auto|exists R; auto]].
Qed.

Lemma g3_app_ctx : forall Γ A B M M' N N',
    sem_exp Γ M M' (a_pi A B) -> sem_exp Γ N N' A ->
    exists j, forall ρ ρ', ctx_rel Γ Γ ρ ρ' ->
    exists R1 n0 n1 n2 m m' b0 b1 r r',
      eval_exp N ρ n0 /\ eval_exp N ρ' n1 /\ eval_exp N' ρ' n2 /\
      eval_exp M ρ m /\ eval_exp M' ρ' m' /\
      eval_exp B (extend_env ρ n0) b0 /\ eval_exp B (extend_env ρ' n1) b1 /\
      per_univ_elem j R1 b0 b1 /\ eval_app m n0 r /\ eval_app m' n2 r' /\ R1 r r'.
Proof.
  intros * HM HN.
  pose proof (sem_exp_refl_l _ _ _ _ HN) as HNN.
  destruct HM as [_ [j HM]]. destruct HN as [_ [i HN]]. destruct HNN as [_ [i2 HNN]].
  exists j. intros ρ ρ' Hr.
  destruct (HM _ _ Hr) as (R & (p & p' & Hp & Hp' & Hper) & (m & m' & Hm & Hm' & HRm)).
  destruct (HN _ _ Hr) as (RA & (aN & aN' & HaN & HaN' & HperA) & (n0 & n2 & Hn0 & Hn2 & HRN)).
  destruct (HNN _ _ Hr) as (RA2 & (aN2 & aN2' & HaN2 & HaN2' & HperA2) & (n0' & n1 & Hn0' & Hn1 & HRN2)).
  apply g3_eval_pi_inv in Hp as (a & Ha & ->).
  apply g3_eval_pi_inv in Hp' as (a1 & Ha1 & ->).
  g3_det.
  assert (Hq : rel_equiv RA RA2) by (eapply per_univ_elem_right_irrel; eauto).
  destruct (g3_app_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hper HRm HperA (proj2 (Hq _ _) HRN2) HRN) as (b0 & b1 & R1 & r & r' & ?).
  exists R1, n0, n1, n2, m, m', b0, b1, r, r'. tauto.
Qed.

Lemma sem_wf_exp_eq_app_cong : `( sem_exp Γ A A (a_typ i) -> sem_exp (A :: Γ) B B (a_typ i) ->
    sem_exp Γ M M' (a_pi A B) -> sem_exp Γ N N' A ->
    sem_exp Γ (a_app M N) (a_app M' N') (a_sub B (a_extend a_id N)) ).
Proof.
  intros * _ _ HM HN. split; [eapply sem_exp_ctx; eauto|].
  destruct (g3_app_ctx _ _ _ _ _ _ _ HM HN) as (j & Hj). exists j. intros ρ ρ' Hr.
  destruct (Hj _ _ Hr) as (R1 & n0 & n1 & n2 & m & m' & b0 & b1 & r & r' & H).
  decompose [and] H; clear H.
  exists R1. split.
  - exists b0, b1. repeat split; auto.
    + eapply eval_exp_sub; [apply eval_sub_extend; [apply eval_sub_id | eassumption] | eassumption].
    + eapply eval_exp_sub; [apply eval_sub_extend; [apply eval_sub_id | eassumption] | eassumption].
  - exists r, r'. repeat split; auto; eapply eval_exp_app; eauto.
Qed.

Lemma sem_wf_app : `( sem_exp Γ A A (a_typ i) -> sem_exp (A :: Γ) B B (a_typ i) ->
    sem_exp Γ M M (a_pi A B) -> sem_exp Γ N N A ->
    sem_exp Γ (a_app M N) (a_app M N) (a_sub B (a_extend a_id N)) ).
Proof. intros. eapply sem_wf_exp_eq_app_cong; eauto. Qed.

Lemma sem_wf_exp_eq_app_sub : `( sem_sub Γ σ σ Δ -> sem_exp Δ A A (a_typ i) -> sem_exp (A :: Δ) B B (a_typ i) ->
    sem_exp Δ M M (a_pi A B) -> sem_exp Δ N N A ->
    sem_exp Γ (a_sub (a_app M N) σ) (a_app (a_sub M σ) (a_sub N σ)) (a_sub B (a_extend σ (a_sub N σ))) ).
Proof.
  intros * Hs _ _ HM HN. destruct Hs as (Hc & HcΔ & Hs). split; auto.
  destruct (g3_app_ctx _ _ _ _ _ _ _ HM HN) as (j & Hj). exists j. intros ρ ρ' Hr.
  destruct (Hs _ _ Hr) as (ρσ & ρ'σ & Hσ & Hσ' & Hd).
  destruct (Hj _ _ Hd) as (R1 & n0 & n1 & n2 & m & m' & b0 & b1 & r & r' & H).
  decompose [and] H; clear H. g3_det.
  exists R1. split.
  - exists b0, b1. repeat split; auto.
    + eapply eval_exp_sub; [apply eval_sub_extend; [exact Hσ | eapply eval_exp_sub; eassumption] | eassumption].
    + eapply eval_exp_sub; [apply eval_sub_extend; [exact Hσ' | eapply eval_exp_sub; eassumption] | eassumption].
  - exists r, r'. repeat split; auto.
    + eapply eval_exp_sub; [exact Hσ | eapply eval_exp_app; eauto].
    + eapply eval_exp_app; [eapply eval_exp_sub | eapply eval_exp_sub | ]; eauto.
Qed.

Lemma sem_wf_exp_eq_pi_beta : `( sem_exp Γ A A (a_typ i) -> sem_exp (A :: Γ) B B (a_typ i) ->
    sem_exp (A :: Γ) M M B -> sem_exp Γ N N A ->
    sem_exp Γ (a_app (a_fn A M) N) (a_sub M (a_extend a_id N)) (a_sub B (a_extend a_id N)) ).
Proof.
  intros * _ _ HM HN. split; [eapply sem_exp_ctx; eauto|].
  destruct HM as [_ [j HM]]. destruct HN as [_ [i0 HN]]. exists j. intros ρ ρ' Hr.
  destruct (HN _ _ Hr) as (RA & (a & a' & Ha & Ha' & HperA) & (n & n' & Hn & Hn' & HRN)).
  destruct (HM (extend_env ρ n) (extend_env ρ' n')) as (R & (b & b' & Hb & Hb' & Hper) & (m & m' & Hm & Hm' & HR)).
  { eapply ctx_rel_extend; eauto. eapply g3_rel_typ; eauto. }
  exists R. split.
  - exists b, b'. repeat split; auto; g3_sub_id.
  - exists m, m'. repeat split; auto.
    + eapply eval_exp_app; [apply eval_exp_fn | eassumption | apply eval_app_fn; eassumption].
    + eapply eval_exp_sub; [apply eval_sub_extend; [apply eval_sub_id | eassumption] | eassumption].
Qed.

Lemma sem_wf_exp_eq_pi_eta : `( sem_exp Γ A A (a_typ i) -> sem_exp (A :: Γ) B B (a_typ i) ->
    sem_exp Γ M M (a_pi A B) ->
    sem_exp Γ M (a_fn A (a_app (a_sub M a_weaken) (a_var 0))) (a_pi A B) ).
Proof.
  intros * _ _ HM. split; [eapply sem_exp_ctx; eauto|].
  destruct HM as [_ [j HM]]. exists j. intros ρ ρ' Hr.
  destruct (HM _ _ Hr) as (R & (p & p' & Hp & Hp' & Hper) & (m & m' & Hm & Hm' & HR)).
  exists R. split.
  - exists p, p'. auto.
  - exists m, (d_fn ρ' (a_app (a_sub M a_weaken) (a_var 0))). repeat split; auto; [apply eval_exp_fn|].
    apply g3_eval_pi_inv in Hp as (a & Ha & ->).
    apply g3_eval_pi_inv in Hp' as (a1 & Ha1 & ->).
    destruct (per_univ_elem_pi_inv _ _ _ _ _ _ Hper) as (a' & ρ'' & B' & in_rel & Heq & Hin & Hfam & Hequiv).
    injection Heq as E1 E2 E3; subst a' ρ'' B'.
    apply (proj2 (Hequiv _ _)). apply (proj1 (Hequiv _ _)) in HR.
    intros c c' Hc. destruct (HR c c' Hc) as (r & r' & Hr1 & Hr2 & Hfr).
    exists r, r'. repeat split; auto.
    apply eval_app_fn. eapply eval_exp_app; [|apply (eval_exp_var 0 (extend_env ρ' c')) | eassumption].
    eapply eval_exp_sub; [apply eval_sub_weaken | exact Hm'].
Qed.

(* ---------- Pi ---------- *)
Lemma sem_wf_pi : `( sem_exp Γ A A (a_typ i) -> sem_exp (A :: Γ) B B (a_typ i) ->
    sem_exp Γ (a_pi A B) (a_pi A B) (a_typ i) ).
Proof.
  intros * HA HB. apply g3_typ_intro; [eapply sem_exp_ctx; eauto|].
  intros ρ ρ' Hr. destruct (g3_typ_inv _ _ _ _ HA) as [_ HA'], (g3_typ_inv _ _ _ _ HB) as [_ HB'].
  destruct (HA' _ _ Hr) as (a & a' & RA & Ha & Ha' & HpA).
  eexists (d_pi a ρ B), (d_pi a' ρ' B), _. split; [apply eval_exp_pi; eauto|]. split; [apply eval_exp_pi; eauto|].
  eapply per_univ_elem_pi_intro; eauto.
  intros c c' Hc. destruct (HB' (extend_env ρ c) (extend_env ρ' c')) as (b & b' & R & ?).
  { eapply ctx_rel_extend; eauto. eapply g3_rel_typ; eauto. }
  exists b, b', R. tauto.
Qed.

Lemma sem_wf_exp_eq_pi_cong : `( sem_exp Γ A A (a_typ i) -> sem_exp Γ A A' (a_typ i) ->
    sem_exp (A :: Γ) B B' (a_typ i) -> sem_exp Γ (a_pi A B) (a_pi A' B') (a_typ i) ).
Proof.
  intros * HA HAA HB. apply g3_typ_intro; [eapply sem_exp_ctx; eauto|].
  intros ρ ρ' Hr. destruct (g3_typ_inv _ _ _ _ HA) as [_ HA'], (g3_typ_inv _ _ _ _ HB) as [_ HB'],
    (g3_typ_inv _ _ _ _ HAA) as [_ HAA'].
  destruct (HA' _ _ Hr) as (a & a1 & RA & Ha & Ha1 & HpA).
  destruct (HAA' _ _ Hr) as (a2 & a2' & RA' & Ha2 & Ha2' & HpA').
  g3_det.
  assert (Hq : rel_equiv RA RA') by (eapply per_univ_elem_right_irrel; eauto).
  eexists (d_pi a ρ B), (d_pi a2' ρ' B'), _. split; [apply eval_exp_pi; eauto|]. split; [apply eval_exp_pi; eauto|].
  eapply per_univ_elem_pi_intro; eauto.
  intros c c' Hc. destruct (HB' (extend_env ρ c) (extend_env ρ' c')) as (b & b' & R & ?).
  { eapply ctx_rel_extend; [exact Hr | eapply g3_rel_typ; eauto | apply (proj2 (Hq _ _)); auto]. }
  exists b, b', R. tauto.
Qed.

Lemma sem_wf_exp_eq_pi_sub : `( sem_sub Γ σ σ Δ -> sem_exp Δ A A (a_typ i) -> sem_exp (A :: Δ) B B (a_typ i) ->
    sem_exp Γ (a_sub (a_pi A B) σ) (a_pi (a_sub A σ) (a_sub B (a_extend (a_compose σ a_weaken) (a_var 0)))) (a_typ i) ).
Proof.
  intros * Hs HA HB. destruct Hs as (Hc & HcΔ & Hs). apply g3_typ_intro; auto.
  intros ρ ρ' Hr. destruct (g3_typ_inv _ _ _ _ HA) as [_ HA'], (g3_typ_inv _ _ _ _ HB) as [_ HB'].
  destruct (Hs _ _ Hr) as (ρσ & ρ'σ & Hσ & Hσ' & Hd).
  destruct (HA' _ _ Hd) as (a & a' & RA & Ha & Ha' & HpA).
  eexists (d_pi a ρσ B), (d_pi a' ρ' (a_sub B (a_extend (a_compose σ a_weaken) (a_var 0)))), _.
  split; [eapply eval_exp_sub; [exact Hσ | apply eval_exp_pi; eauto] |].
  split; [apply eval_exp_pi; eapply eval_exp_sub; eauto |].
  eapply per_univ_elem_pi_intro; eauto.
  intros c c' Hcc. destruct (HB' (extend_env ρσ c) (extend_env ρ'σ c')) as (b & b' & R & ?).
  { eapply ctx_rel_extend; eauto. eapply g3_rel_typ; eauto. }
  exists b, b', R. repeat split; try tauto.
  eapply eval_exp_sub; [apply g3_eval_q; exact Hσ' | tauto].
Qed.

(* ---------- lambda ---------- *)
(* the Pi type at the common level max i j *)
Lemma g3_pi_type : forall Γ A B i j, sem_exp Γ A A (a_typ i) ->
    (forall ρ ρ', ctx_rel (A :: Γ) (A :: Γ) ρ ρ' -> exists R, rel_typ j B ρ B ρ' R) ->
    forall ρ ρ', ctx_rel Γ Γ ρ ρ' ->
    exists a a' RA, eval_exp A ρ a /\ eval_exp A ρ' a' /\ per_univ_elem (Nat.max i j) RA a a' /\
      (forall c c', RA c c' -> ctx_rel (A :: Γ) (A :: Γ) (extend_env ρ c) (extend_env ρ' c')) /\
      per_univ_elem (Nat.max i j) (per_func RA (fam_rel (Nat.max i j) B ρ B ρ')) (d_pi a ρ B) (d_pi a' ρ' B).
Proof.
  intros * HA Hj ρ ρ' Hr.
  destruct (g3_typ_inv _ _ _ _ HA) as [_ HA'].
  destruct (HA' _ _ Hr) as (a & a' & RA & Ha & Ha' & HpA).
  exists a, a', RA. repeat split; auto.
  - eapply per_univ_elem_cumu; eauto. apply Nat.le_max_l.
  - intros. eapply ctx_rel_extend; eauto. eapply g3_rel_typ; eauto.
  - eapply per_univ_elem_pi_intro.
    + eapply per_univ_elem_cumu; eauto. apply Nat.le_max_l.
    + intros c c' Hc.
      destruct (Hj (extend_env ρ c) (extend_env ρ' c')) as (R & b & b' & Hb & Hb' & Hper).
      { eapply ctx_rel_extend; eauto. eapply g3_rel_typ; eauto. }
      exists b, b', R. repeat split; auto. eapply per_univ_elem_cumu; eauto. apply Nat.le_max_r.
Qed.

(* family of bodies *)
Lemma g3_body : forall Γ A B M M' k j ρ ρ',
    (forall ρ ρ', ctx_rel (A :: Γ) (A :: Γ) ρ ρ' -> exists R, rel_typ j B ρ B ρ' R /\ rel_exp M ρ M' ρ' R) ->
    j <= k -> ctx_rel (A :: Γ) (A :: Γ) ρ ρ' ->
    exists b b' R r r', eval_exp B ρ b /\ eval_exp B ρ' b' /\ per_univ_elem k R b b' /\
      eval_exp M ρ r /\ eval_exp M' ρ' r' /\ R r r'.
Proof.
  intros * HM Hjk Hr.
  destruct (HM _ _ Hr) as (R & (b & b' & Hb & Hb' & Hper) & (r & r' & Hr1 & Hr2 & HR)).
  exists b, b', R, r, r'. repeat split; auto.
  eapply per_univ_elem_cumu; eauto.
Qed.

Lemma g3_body_lvl : forall Γ A B M M' j,
    (forall ρ ρ', ctx_rel (A :: Γ) (A :: Γ) ρ ρ' -> exists R, rel_typ j B ρ B ρ' R /\ rel_exp M ρ M' ρ' R) ->
    forall ρ ρ', ctx_rel (A :: Γ) (A :: Γ) ρ ρ' -> exists R, rel_typ j B ρ B ρ' R.
Proof. intros * H ρ ρ' Hr. destruct (H _ _ Hr) as (R & ? & _). eauto. Qed.

Lemma sem_wf_exp_eq_fn_cong : `( sem_exp Γ A A (a_typ i) -> sem_exp Γ A A' (a_typ i) ->
    sem_exp (A :: Γ) M M' B -> sem_exp Γ (a_fn A M) (a_fn A' M') (a_pi A B) ).
Proof.
  intros * HA _ HM. split; [eapply sem_exp_ctx; eauto|].
  destruct HM as [_ [j HM]]. exists (Nat.max i j). intros ρ ρ' Hr.
  destruct (g3_pi_type _ _ _ _ _ HA (g3_body_lvl _ _ _ _ _ _ HM) _ _ Hr) as (a & a' & RA & Ha & Ha' & HpA & Hext & Hpi).
  exists (per_func RA (fam_rel (Nat.max i j) B ρ B ρ')). split.
  - exists (d_pi a ρ B), (d_pi a' ρ' B). repeat split; auto; apply eval_exp_pi; auto.
  - exists (d_fn ρ M), (d_fn ρ' M'). repeat split; try apply eval_exp_fn.
    intros c c' Hc.
    destruct (g3_body _ _ _ _ _ (Nat.max i j) j _ _ HM (Nat.le_max_r _ _) (Hext _ _ Hc)) as (b & b' & R & r & r' & ?).
    exists r, r'. repeat split; try tauto; try (apply eval_app_fn; tauto).
    exists b, b', R. tauto.
Qed.

Lemma sem_wf_fn : `( sem_exp Γ A A (a_typ i) -> sem_exp (A :: Γ) M M B ->
    sem_exp Γ (a_fn A M) (a_fn A M) (a_pi A B) ).
Proof. intros. eapply sem_wf_exp_eq_fn_cong; eauto. Qed.

Lemma sem_wf_exp_eq_fn_sub : `( sem_sub Γ σ σ Δ -> sem_exp Δ A A (a_typ i) -> sem_exp (A :: Δ) M M B ->
    sem_exp Γ (a_sub (a_fn A M) σ) (a_fn (a_sub A σ) (a_sub M (a_extend (a_compose σ a_weaken) (a_var 0))))
      (a_sub (a_pi A B) σ) ).
Proof.
  intros * Hs HA HM. destruct Hs as (Hc & HcΔ & Hs). split; auto.
  destruct HM as [_ [j HM]]. exists (Nat.max i j). intros ρ ρ' Hr.
  destruct (Hs _ _ Hr) as (ρσ & ρ'σ & Hσ & Hσ' & Hd).
  destruct (g3_pi_type _ _ _ _ _ HA (g3_body_lvl _ _ _ _ _ _ HM) _ _ Hd) as (a & a' & RA & Ha & Ha' & HpA & Hext & Hpi).
  exists (per_func RA (fam_rel (Nat.max i j) B ρσ B ρ'σ)). split.
  - exists (d_pi a ρσ B), (d_pi a' ρ'σ B). repeat split; auto; (eapply eval_exp_sub; [eassumption | apply eval_exp_pi; auto]).
  - exists (d_fn ρσ M), (d_fn ρ' (a_sub M (a_extend (a_compose σ a_weaken) (a_var 0)))). repeat split.
    + eapply eval_exp_sub; [exact Hσ | apply eval_exp_fn].
    + apply eval_exp_fn.
    + intros c c' Hcc.
      destruct (g3_body _ _ _ _ _ (Nat.max i j) j _ _ HM (Nat.le_max_r _ _) (Hext _ _ Hcc)) as (b & b' & R & r & r' & ?).
      exists r, r'. repeat split.
      * apply eval_app_fn; tauto.
      * apply eval_app_fn. eapply eval_exp_sub; [apply g3_eval_q; exact Hσ' | tauto].
      * exists b, b', R. tauto.
Qed.

(* ======== FT_G4.v ======== *)
From Stdlib Require Import Lia Relations.Relation_Definitions.
Generalizable All Variables.

(* ---------------- evaluation inversions / constructions ---------------- *)
Lemma g4_inv_sigma : forall A B ρ x, eval_exp (a_sigma A B) ρ x ->
  exists a, x = d_sigma a ρ B /\ eval_exp A ρ a.
Proof. intros * H. inversion H; subst. eauto. Qed.

Lemma g4_inv_sub_ext : forall B σ M ρ b, eval_exp (a_sub B (a_extend σ M)) ρ b ->
  exists ρσ m, eval_sub σ ρ ρσ /\ eval_exp M ρ m /\ eval_exp B (extend_env ρσ m) b.
Proof.
  intros * H. inversion H; subst.
  match goal with H : eval_sub (a_extend _ _) _ _ |- _ => inversion H; subst end.
  eauto.
Qed.

Lemma g4_inv_inst : forall B M ρ b, eval_exp (a_sub B (a_extend a_id M)) ρ b ->
  exists m, eval_exp M ρ m /\ eval_exp B (extend_env ρ m) b.
Proof.
  intros * H. apply g4_inv_sub_ext in H as (ρσ & m & Hs & Hm & Hb).
  inversion Hs; subst. eauto.
Qed.

Lemma g4_eval_inst : forall B M ρ m b, eval_exp M ρ m -> eval_exp B (extend_env ρ m) b ->
  eval_exp (a_sub B (a_extend a_id M)) ρ b.
Proof.
  intros. eapply eval_exp_sub; [|eassumption].
  apply eval_sub_extend; [apply eval_sub_id | assumption].
Qed.

Lemma g4_eval_q : forall σ ρ ρσ c, eval_sub σ ρ ρσ ->
  eval_sub {{{ q σ }}} (extend_env ρ c) (extend_env ρσ c).
Proof.
  intros. apply eval_sub_extend.
  - eapply eval_sub_compose; [apply eval_sub_weaken | eassumption].
  - apply eval_exp_var.
Qed.

Ltac g4_det :=
  repeat match goal with
  | H1 : eval_exp ?M ?ρ ?a, H2 : eval_exp ?M ?ρ ?b |- _ =>
      tryif constr_eq a b then fail else
      (let E := fresh in assert (E : b = a) by (eapply eval_exp_det; eassumption); (subst b || subst a))
  | H1 : eval_fst ?M ?a, H2 : eval_fst ?M ?b |- _ =>
      tryif constr_eq a b then fail else
      (let E := fresh in assert (E : b = a) by (eapply eval_fst_det; eassumption); (subst b || subst a))
  | H1 : eval_snd ?M ?a, H2 : eval_snd ?M ?b |- _ =>
      tryif constr_eq a b then fail else
      (let E := fresh in assert (E : b = a) by (eapply eval_snd_det; eassumption); (subst b || subst a))
  end.

(* ---------------- types ---------------- *)
Lemma g4_sem_ctx : forall Γ M M' A, sem_exp Γ M M' A -> sem_ctx Γ Γ.
Proof. intros * [H _]. exact H. Qed.

Lemma g4_typ_inv : forall Γ A A' i ρ ρ', sem_exp Γ A A' (a_typ i) -> ctx_rel Γ Γ ρ ρ' ->
  exists a a' R, eval_exp A ρ a /\ eval_exp A' ρ' a' /\ per_univ_elem i R a a'.
Proof.
  intros * [_ [j0 H]] Hρ. destruct (H _ _ Hρ) as (R0 & (a0 & a0' & Ha0 & Ha0' & HR0) & (m & m' & Hm & Hm' & HR)).
  inversion Ha0; subst. inversion Ha0'; subst.
  apply per_univ_elem_univ_inv in HR0 as (_ & _ & Heq).
  apply Heq in HR as [R HR]. eauto 10.
Qed.

Lemma g4_typ_intro : forall Γ A A' i, sem_ctx Γ Γ ->
  (forall ρ ρ', ctx_rel Γ Γ ρ ρ' -> exists a a' R, eval_exp A ρ a /\ eval_exp A' ρ' a' /\ per_univ_elem i R a a') ->
  sem_exp Γ A A' (a_typ i).
Proof.
  intros * Hc H. split; [assumption|]. exists (S i). intros ρ ρ' Hρ.
  destruct (H _ _ Hρ) as (a & a' & R & Ha & Ha' & HR).
  exists (per_univ i). split.
  - exists (d_univ i), (d_univ i). repeat split; try apply eval_exp_typ.
    apply per_univ_elem_univ_intro. lia.
  - exists a, a'. repeat split; auto. exists R. auto.
Qed.

(* evaluation-equality transfer: M' evaluates like M, A' like A *)
Lemma g4_exp_ev : forall Γ M M' A A', sem_exp Γ M M A ->
  (forall ρ, ctx_rel Γ Γ ρ ρ -> forall m, eval_exp M ρ m -> eval_exp M' ρ m) ->
  (forall ρ, ctx_rel Γ Γ ρ ρ -> forall a, eval_exp A ρ a -> eval_exp A' ρ a) ->
  sem_exp Γ M M' A'.
Proof.
  intros * [Hc [i H]] HM HA. split; [assumption|]. exists i. intros ρ ρ' Hρ.
  destruct (H _ _ Hρ) as (R & (a & a' & Ha & Ha' & HR) & (m & m' & Hm & Hm' & Hmm)).
  pose proof (ctx_rel_refl_l _ _ _ _ Hρ) as Hl. pose proof (ctx_rel_refl_r _ _ _ _ Hρ) as Hr.
  exists R. split.
  - exists a, a'. repeat split; auto.
  - exists m, m'. repeat split; auto.
Qed.

(* the family of a Sigma type *)
Lemma g4_sigma_ty : forall Γ A A' B B' i ρ ρ',
  sem_exp Γ A A (a_typ i) -> sem_exp Γ A A' (a_typ i) -> sem_exp (A :: Γ) B B' (a_typ i) ->
  ctx_rel Γ Γ ρ ρ' ->
  exists a a' R, eval_exp A ρ a /\ eval_exp A' ρ' a' /\ per_univ_elem i R a a' /\
    (forall c c', R c c' -> exists b b' R', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b' /\ per_univ_elem i R' b b').
Proof.
  intros * HA HA' HB Hρ.
  destruct (g4_typ_inv _ _ _ _ _ _ HA Hρ) as (a & a1 & R1 & Ha & Ha1 & HR1).
  destruct (g4_typ_inv _ _ _ _ _ _ HA' Hρ) as (a0 & a' & R2 & Ha0 & Ha' & HR2).
  g4_det.
  exists a, a', R2. repeat split; auto.
  intros c c' Hcc.
  assert (Hrt : rel_typ i A ρ A ρ' R1) by (exists a, a1; auto).
  assert (R1 c c') by (eapply per_univ_elem_right_irrel in HR1; [|exact HR2]; apply HR1; exact Hcc).
  pose proof (ctx_rel_extend _ _ _ _ _ _ _ _ Hρ Hrt H) as Hext.
  destruct (g4_typ_inv _ _ _ _ _ _ HB Hext) as (b & b' & R' & Hb & Hb' & HR'). eauto 10.
Qed.

(* decomposition of a semantic element of a Sigma type *)
Lemma g4_sigma_dec : forall Γ A B M M', sem_exp Γ M M' (a_sigma A B) ->
  exists j, forall ρ ρ', ctx_rel Γ Γ ρ ρ' ->
  exists a a' Rin, eval_exp A ρ a /\ eval_exp A ρ' a' /\ per_univ_elem j Rin a a' /\
   (forall c c', Rin c c' -> exists b b' R', eval_exp B (extend_env ρ c) b /\ eval_exp B (extend_env ρ' c') b' /\ per_univ_elem j R' b b') /\
   exists R, per_univ_elem j R (d_sigma a ρ B) (d_sigma a' ρ' B) /\ rel_equiv R (per_sigma Rin (fam_rel j B ρ B ρ')) /\
   exists m m', eval_exp M ρ m /\ eval_exp M' ρ' m' /\ R m m'.
Proof.
  intros * [_ [j H]]. exists j. intros ρ ρ' Hρ. destruct (H _ _ Hρ) as (R & (s & s' & Hs & Hs' & HR) & (m & m' & Hm & Hm' & Hmm)).
  apply g4_inv_sigma in Hs as (a & -> & Ha). apply g4_inv_sigma in Hs' as (a' & -> & Ha').
  pose proof HR as HR0.
  apply per_univ_elem_sigma_inv in HR as (a1 & ρ1 & B1 & Rin & Heq & Hin & Hfam & Hequiv).
  inversion Heq; subst.
  exists a, a1, Rin. split; [auto|]. split; [auto|]. split; [auto|]. split; [auto|].
  exists R. split; [auto|]. split; [auto|].
  exists m, m'. auto.
Qed.

(* ---------------- projections ---------------- *)
Lemma g4_fst : forall Γ M M' A B, sem_exp Γ M M' (a_sigma A B) -> sem_exp Γ (a_fst M) (a_fst M') A.
Proof.
  intros * H. destruct (g4_sigma_dec _ _ _ _ _ H) as [j Hd].
  split; [eapply g4_sem_ctx; eauto|]. exists j. intros ρ ρ' Hρ.
  destruct (Hd _ _ Hρ) as (a & a' & Rin & Ha & Ha' & Hin & Hfam & R & HR & Heq & m & m' & Hm & Hm' & Hmm).
  apply Heq in Hmm as (m1 & m1' & n & n' & H1 & H1' & H2 & H2' & Hr1 & Hr2).
  exists Rin. split.
  - exists a, a'. auto.
  - exists m1, m1'. repeat split; eauto using eval_exp_fst.
Qed.

Lemma g4_snd : forall Γ M M' A B, sem_exp Γ M M' (a_sigma A B) ->
  sem_exp Γ (a_snd M) (a_snd M') (a_sub B (a_extend a_id (a_fst M))).
Proof.
  intros * H. pose proof (sem_exp_refl_l _ _ _ _ H) as Hl.
  destruct (g4_sigma_dec _ _ _ _ _ Hl) as [j Hd]. destruct (g4_sigma_dec _ _ _ _ _ H) as [j2 Hd2].
  split; [eapply g4_sem_ctx; eauto|]. exists j. intros ρ ρ' Hρ.
  destruct (Hd _ _ Hρ) as (a & a' & Rin & Ha & Ha' & Hin & Hfam & R & HR & Heq & m & mM' & Hm & HmM' & Hmm).
  destruct (Hd2 _ _ Hρ) as (a2 & a2' & Rin2 & Ha2 & Ha2' & Hin2 & Hfam2 & R2 & HR2 & Heq2 & m2 & m' & Hm2 & Hm' & Hmm2).
  g4_det.
  apply Heq in Hmm as (x1 & x1'' & n1 & n1'' & Hx1 & Hx1'' & Hn1 & Hn1'' & Hr1 & b & b'' & R'' & Hb & Hb'' & HR'' & Hnn).
  apply Heq2 in Hmm2 as (y1 & y1' & n2 & n2' & Hy1 & Hy1' & Hn2 & Hn2' & Hs1 & b2 & b2' & R2' & Hb2 & Hb2' & HR2' & Hnn2).
  g4_det.
  pose proof (per_univ_elem_right_irrel _ _ _ _ _ _ _ HR'' HR2') as Hirr.
  exists R''. split.
  - exists b, b''. repeat split; auto.
    + eapply g4_eval_inst; [eapply eval_exp_fst|]; eauto.
    + eapply g4_eval_inst; [eapply eval_exp_fst|]; eauto.
  - exists n1, n2'. repeat split; eauto using eval_exp_snd.
    apply Hirr. auto.
Qed.

(* ---------------- pairs ---------------- *)
Lemma g4_pair : forall Γ A B M M' N N' A1 A2 B1 B2 i,
  sem_exp Γ A A (a_typ i) -> sem_exp (A :: Γ) B B (a_typ i) -> sem_exp Γ M M' A ->
  sem_exp Γ N N' (a_sub B (a_extend a_id M)) ->
  sem_exp Γ (a_pair M A1 N B1) (a_pair M' A2 N' B2) (a_sigma A B).
Proof.
  intros * HA HB HM HN. destruct HM as [_ [j HM]]. destruct HN as [_ [k HN]]. split; [eapply g4_sem_ctx; eauto|]. exists i. intros ρ ρ' Hρ.
  destruct (g4_sigma_ty _ _ _ _ _ _ _ _ HA HA HB Hρ) as (a & a' & Rin & Ha & Ha' & Hin & Hfam).
  exists (per_sigma Rin (fam_rel i B ρ B ρ')). split.
  - exists (d_sigma a ρ B), (d_sigma a' ρ' B). repeat split; [constructor; auto | constructor; auto |].
    apply per_univ_elem_sigma_intro; auto.
  - destruct (HM _ _ Hρ) as (R & (a0 & a0' & Ha0 & Ha0' & HR) & (m & m' & Hm & Hm' & Hmm)).
    g4_det.
    assert (Hin' : Rin m m') by (eapply per_univ_elem_right_irrel in HR; [|exact Hin]; apply HR; exact Hmm).
    destruct (Hfam _ _ Hin') as (b & b' & R' & Hb & Hb' & HR').
    destruct (HN _ _ Hρ) as (S & (b0 & b0' & Hb0 & Hb0' & HS) & (n & n' & Hn & Hn' & Hnn)).
    apply g4_inv_inst in Hb0 as (m0 & Hm0 & Hb0).
    apply g4_inv_inst in Hb0' as (m0' & Hm0' & Hb0').
    g4_det.
    assert (HRS : rel_equiv R' S) by (eapply per_univ_elem_right_irrel; eassumption).
    exists (d_pair m n), (d_pair m' n'). repeat split; try (constructor; auto).
    exists m, m', n, n'. repeat split; try constructor; auto.
    exists b, b', R'. repeat split; auto. apply HRS. auto.
Qed.

(* ---------------- the contract lemmas ---------------- *)
Lemma sem_wf_sigma : `( sem_exp Γ A A (a_typ i) -> sem_exp (A :: Γ) B B (a_typ i) ->
  sem_exp Γ (a_sigma A B) (a_sigma A B) (a_typ i) ).
Proof.
  intros * HA HB. apply g4_typ_intro; [eapply g4_sem_ctx; eauto|]. intros ρ ρ' Hρ.
  destruct (g4_sigma_ty _ _ _ _ _ _ _ _ HA HA HB Hρ) as (a & a' & R & Ha & Ha' & HR & Hfam).
  exists (d_sigma a ρ B), (d_sigma a' ρ' B). eexists. repeat split; try (constructor; auto).
  apply per_univ_elem_sigma_intro; eauto.
Qed.

Lemma sem_wf_fst : `( sem_exp Γ A A (a_typ i) -> sem_exp (A :: Γ) B B (a_typ i) -> sem_exp Γ M M (a_sigma A B) ->
  sem_exp Γ (a_fst M) (a_fst M) A ).
Proof. intros. eapply g4_fst; eauto. Qed.

Lemma sem_wf_snd : `( sem_exp Γ A A (a_typ i) -> sem_exp (A :: Γ) B B (a_typ i) -> sem_exp Γ M M (a_sigma A B) ->
  sem_exp Γ (a_snd M) (a_snd M) (a_sub B (a_extend a_id (a_fst M))) ).
Proof. intros. eapply g4_snd; eauto. Qed.

Lemma sem_wf_pair : `( sem_exp Γ A A (a_typ i) -> sem_exp (A :: Γ) B B (a_typ i) -> sem_exp Γ M M A ->
  sem_exp Γ N N (a_sub B (a_extend a_id M)) -> sem_exp Γ (a_pair M A N B) (a_pair M A N B) (a_sigma A B) ).
Proof. intros. eapply g4_pair; eauto. Qed.

Lemma sem_wf_exp_eq_sigma_cong : `( sem_exp Γ A A (a_typ i) -> sem_exp Γ A A' (a_typ i) ->
  sem_exp (A :: Γ) B B' (a_typ i) -> sem_exp Γ (a_sigma A B) (a_sigma A' B') (a_typ i) ).
Proof.
  intros * HA HA' HB. apply g4_typ_intro; [eapply g4_sem_ctx; eauto|]. intros ρ ρ' Hρ.
  destruct (g4_sigma_ty _ _ _ _ _ _ _ _ HA HA' HB Hρ) as (a & a' & R & Ha & Ha' & HR & Hfam).
  exists (d_sigma a ρ B), (d_sigma a' ρ' B'). eexists. repeat split; try (constructor; auto).
  apply per_univ_elem_sigma_intro; eauto.
Qed.

Lemma sem_wf_exp_eq_sigma_sub : `( sem_sub Γ σ σ Δ -> sem_exp Δ A A (a_typ i) -> sem_exp (A :: Δ) B B (a_typ i) ->
  sem_exp Γ (a_sub (a_sigma A B) σ) (a_sigma (a_sub A σ) (a_sub B {{{ q σ }}})) (a_typ i) ).
Proof.
  intros * (Hc & _ & Hσ) HA HB. apply g4_typ_intro; [assumption|]. intros ρ ρ' Hρ.
  destruct (Hσ _ _ Hρ) as (ρσ & ρ'σ & Hs & Hs' & Hrel).
  destruct (g4_sigma_ty _ _ _ _ _ _ _ _ HA HA HB Hrel) as (a & a' & R & Ha & Ha' & HR & Hfam).
  exists (d_sigma a ρσ B), (d_sigma a' ρ' (a_sub B {{{ q σ }}})). eexists. repeat split.
  - eapply eval_exp_sub; [eassumption|]. constructor; auto.
  - constructor. eapply eval_exp_sub; eassumption.
  - apply per_univ_elem_sigma_intro; [exact HR|].
    intros c c' Hcc. destruct (Hfam _ _ Hcc) as (b & b' & R' & Hb & Hb' & HR').
    exists b, b', R'. repeat split; auto.
    eapply eval_exp_sub; [apply g4_eval_q; eassumption | assumption].
Qed.

Lemma sem_wf_exp_eq_pair_cong : `( sem_exp Γ A A (a_typ i) -> sem_exp Γ A A' (a_typ i) ->
  sem_exp (A :: Γ) B B' (a_typ i) -> sem_exp Γ M M' A -> sem_exp Γ N N' (a_sub B (a_extend a_id M)) ->
  sem_exp Γ (a_pair M A N B) (a_pair M' A' N' B') (a_sigma A B) ).
Proof.
  intros * HA HA' HB HM HN. eapply g4_pair; eauto.
  eapply sem_exp_refl_l; eauto.
Qed.

Lemma sem_wf_exp_eq_pair_sub : `( sem_sub Γ σ σ Δ -> sem_exp Δ A A (a_typ i) -> sem_exp (A :: Δ) B B (a_typ i) ->
  sem_exp Δ M M A -> sem_exp Δ N N (a_sub B (a_extend a_id M)) ->
  sem_exp Γ (a_sub (a_pair M A N B) σ)
    (a_pair (a_sub M σ) (a_sub A σ) (a_sub N σ) (a_sub B {{{ q σ }}})) (a_sub (a_sigma A B) σ) ).
Proof.
  intros * Hσ HA HB HM HN.
  pose proof (sem_exp_sub _ _ _ _ _ _ _ Hσ (g4_pair _ _ _ _ _ _ _ A A B B _ HA HB HM HN)) as H.
  eapply g4_exp_ev; [exact H| |intros; auto].
  intros ρ _ m Hm. inversion Hm; subst. match goal with H : eval_exp (a_pair _ _ _ _) _ _ |- _ => inversion H; subst end.
  apply eval_exp_pair; eapply eval_exp_sub; eassumption.
Qed.

Lemma sem_wf_exp_eq_fst_cong : `( sem_exp Γ A A (a_typ i) -> sem_exp (A :: Γ) B B (a_typ i) ->
  sem_exp Γ M M' (a_sigma A B) -> sem_exp Γ (a_fst M) (a_fst M') A ).
Proof. intros. eapply g4_fst; eauto. Qed.

Lemma sem_wf_exp_eq_snd_cong : `( sem_exp Γ A A (a_typ i) -> sem_exp (A :: Γ) B B (a_typ i) ->
  sem_exp Γ M M' (a_sigma A B) -> sem_exp Γ (a_snd M) (a_snd M') (a_sub B (a_extend a_id (a_fst M))) ).
Proof. intros. eapply g4_snd; eauto. Qed.

Lemma sem_wf_exp_eq_fst_sub : `( sem_sub Γ σ σ Δ -> sem_exp Δ A A (a_typ i) -> sem_exp (A :: Δ) B B (a_typ i) ->
  sem_exp Δ M M (a_sigma A B) -> sem_exp Γ (a_sub (a_fst M) σ) (a_fst (a_sub M σ)) (a_sub A σ) ).
Proof.
  intros * Hσ HA HB HM.
  pose proof (sem_exp_sub _ _ _ _ _ _ _ Hσ (g4_fst _ _ _ _ _ HM)) as H.
  eapply g4_exp_ev; [exact H| |intros; auto].
  intros ρ _ m Hm. inversion Hm; subst. match goal with H : eval_exp (a_fst _) _ _ |- _ => inversion H; subst end.
  eauto using eval_exp_sub, eval_exp_fst.
Qed.

Lemma sem_wf_exp_eq_snd_sub : `( sem_sub Γ σ σ Δ -> sem_exp Δ A A (a_typ i) -> sem_exp (A :: Δ) B B (a_typ i) ->
  sem_exp Δ M M (a_sigma A B) ->
  sem_exp Γ (a_sub (a_snd M) σ) (a_snd (a_sub M σ)) (a_sub B (a_extend σ (a_fst (a_sub M σ)))) ).
Proof.
  intros * Hσ HA HB HM.
  pose proof (sem_exp_sub _ _ _ _ _ _ _ Hσ (g4_snd _ _ _ _ _ HM)) as H.
  eapply g4_exp_ev; [exact H| |].
  - intros ρ _ m Hm. inversion Hm; subst. match goal with H : eval_exp (a_snd _) _ _ |- _ => inversion H; subst end.
    eauto using eval_exp_sub, eval_exp_snd.
  - intros ρ _ b Hb. inversion Hb; subst.
    apply g4_inv_inst in H5 as (m1 & Hm1 & Hb1).
    inversion Hm1; subst.
    eapply eval_exp_sub; [|eassumption].
    apply eval_sub_extend; [eassumption|].
    eauto using eval_exp_sub, eval_exp_fst.
Qed.

Lemma sem_wf_exp_eq_fst_beta : `( sem_exp Γ A A (a_typ i) -> sem_exp (A :: Γ) B B (a_typ i) -> sem_exp Γ M M A ->
  sem_exp Γ N N (a_sub B (a_extend a_id M)) -> sem_exp Γ (a_fst (a_pair M A N B)) M A ).
Proof.
  intros * HA HB HM HN. apply sem_exp_sym. eapply g4_exp_ev; [exact HM| |intros; auto].
  intros ρ Hρ m Hm. destruct HN as [_ [k HN]]. destruct (HN _ _ Hρ) as (S & _ & (n & n' & Hn & _)).
  eauto using eval_exp_fst, eval_exp_pair, eval_fst_pair.
Qed.

Lemma sem_wf_exp_eq_snd_beta : `( sem_exp Γ A A (a_typ i) -> sem_exp (A :: Γ) B B (a_typ i) -> sem_exp Γ M M A ->
  sem_exp Γ N N (a_sub B (a_extend a_id M)) -> sem_exp Γ (a_snd (a_pair M A N B)) N (a_sub B (a_extend a_id M)) ).
Proof.
  intros * HA HB HM HN. apply sem_exp_sym. eapply g4_exp_ev; [exact HN| |intros; auto].
  intros ρ Hρ n Hn. destruct HM as [_ [k HM]]. destruct (HM _ _ Hρ) as (S & _ & (m & m' & Hm & _)).
  eauto using eval_exp_snd, eval_exp_pair, eval_snd_pair.
Qed.

Lemma sem_wf_exp_eq_sigma_eta : `( sem_exp Γ A A (a_typ i) -> sem_exp (A :: Γ) B B (a_typ i) -> sem_exp Γ M M (a_sigma A B) ->
  sem_exp Γ M (a_pair (a_fst M) A (a_snd M) B) (a_sigma A B) ).
Proof.
  intros * HA HB HM. destruct (g4_sigma_dec _ _ _ _ _ HM) as [j Hd]. split; [eapply g4_sem_ctx; eauto|]. exists j. intros ρ ρ' Hρ.
  destruct (Hd _ _ Hρ) as (a & a' & Rin & Ha & Ha' & Hin & Hfam & R & HR & Heq & m & m' & Hm & Hm' & Hmm).
  pose proof Hmm as Hmm0. apply Heq in Hmm as (m1 & m1' & n & n' & H1 & H1' & H2 & H2' & Hr1 & Hr2).
  exists R. split.
  - exists (d_sigma a ρ B), (d_sigma a' ρ' B). repeat split; [constructor; auto | constructor; auto | exact HR].
  - exists m, (d_pair m1' n'). split; [exact Hm|]. split.
    + apply eval_exp_pair; [eapply eval_exp_fst | eapply eval_exp_snd]; eassumption.
    + apply Heq. exists m1, m1', n, n'. repeat split; auto; constructor.
Qed.

(* ======== FT_G5.v ======== *)
From Stdlib Require Import Lia List Relations.Relation_Definitions.
Generalizable All Variables.

(* ===== general helpers ===== *)

Ltac g5_det :=
  repeat match goal with
  | H1 : eval_exp ?M ?r ?x, H2 : eval_exp ?M ?r ?y |- _ =>
      first [ constr_eq x y; fail 1 | assert (x = y) by (eapply eval_exp_det; eauto); subst; try clear H2 ]
  end.

Lemma g5_typ_inv : forall Γ A A' i ρ ρ',
    sem_exp Γ A A' (a_typ i) -> ctx_rel Γ Γ ρ ρ' ->
    exists a a' R, eval_exp A ρ a /\ eval_exp A' ρ' a' /\ per_univ_elem i R a a'.
Proof.
  intros * [_ [i0 H]] Hρ.
  destruct (H _ _ Hρ) as (R & (a0 & a0' & Ha0 & Ha0' & HR) & (a & a' & Ha & Ha' & HRa)).
  inversion Ha0; subst. inversion Ha0'; subst.
  apply per_univ_elem_univ_inv in HR as (_ & _ & Heq).
  apply Heq in HRa. destruct HRa as [R' HR']. eauto 8.
Qed.

Lemma g5_typ_intro : forall Γ A A' i,
    sem_ctx Γ Γ ->
    (forall ρ ρ', ctx_rel Γ Γ ρ ρ' -> exists a a' R, eval_exp A ρ a /\ eval_exp A' ρ' a' /\ per_univ_elem i R a a') ->
    sem_exp Γ A A' (a_typ i).
Proof.
  intros * Hc H. split; [auto|]. exists (S i). intros ρ ρ' Hρ.
  destruct (H _ _ Hρ) as (a & a' & R & Ha & Ha' & HR).
  exists (per_univ i). split.
  - exists (d_univ i), (d_univ i). split; [constructor|]. split; [constructor|].
    apply per_univ_elem_univ_intro. lia.
  - exists a, a'. repeat split; eauto. exists R. auto.
Qed.

Lemma g5_exp_inv_u : forall Γ M M' A,
    sem_exp Γ M M' A ->
    exists i, forall ρ ρ', ctx_rel Γ Γ ρ ρ' ->
    exists a a' R m m', eval_exp A ρ a /\ eval_exp A ρ' a' /\ per_univ_elem i R a a' /\
      eval_exp M ρ m /\ eval_exp M' ρ' m' /\ R m m'.
Proof.
  intros * [_ [i H]]. exists i. intros ρ ρ' Hρ.
  destruct (H _ _ Hρ) as (R & (a & a' & Ha & Ha' & HR) & (m & m' & Hm & Hm' & HRm)).
  eauto 12.
Qed.

Lemma g5_exp_inv : forall Γ M M' A ρ ρ',
    sem_exp Γ M M' A -> ctx_rel Γ Γ ρ ρ' ->
    exists a a' i R m m', eval_exp A ρ a /\ eval_exp A ρ' a' /\ per_univ_elem i R a a' /\
      eval_exp M ρ m /\ eval_exp M' ρ' m' /\ R m m'.
Proof.
  intros * H Hρ. destruct (g5_exp_inv_u _ _ _ _ H) as (i & H1).
  destruct (H1 _ _ Hρ) as (a & a' & R & m & m' & ?). eauto 12.
Qed.

(* element of a typed expression, w.r.t. a given PER of the type *)
Lemma g5_elem_in : forall Γ M M' A ρ ρ' i R a a'',
    sem_exp Γ M M' A -> ctx_rel Γ Γ ρ ρ' -> eval_exp A ρ a -> per_univ_elem i R a a'' ->
    exists m m', eval_exp M ρ m /\ eval_exp M' ρ' m' /\ R m m'.
Proof.
  intros * H Hρ Ha HR.
  destruct (g5_exp_inv _ _ _ _ _ _ H Hρ) as (a1 & a1' & i1 & R1 & m & m' & Ha1 & Ha1' & HR1 & Hm & Hm' & Hmm).
  pose proof (eval_exp_det _ _ _ _ Ha Ha1); subst a1.
  pose proof (per_univ_elem_right_irrel _ _ _ _ _ _ _ HR1 HR) as E.
  exists m, m'. repeat split; auto. apply E. auto.
Qed.

Lemma g5_transport : forall i j k R1 R2 R3 a1 a1' a2 a2' x y,
    per_univ_elem i R1 a1 a1' -> per_univ_elem j R2 a1 a2 -> per_univ_elem k R3 a2 a2' -> R1 x y -> R3 x y.
Proof.
  intros * H1 H2 H3 Hxy.
  pose proof (per_univ_elem_right_irrel _ _ _ _ _ _ _ H1 H2) as E1.
  pose proof (per_elem_sym _ _ _ _ _ _ H2 (proj1 (E1 _ _) Hxy)) as Hs.
  apply per_univ_elem_sym in H2.
  pose proof (per_univ_elem_right_irrel _ _ _ _ _ _ _ H2 H3) as E2.
  apply E2. exact Hs.
Qed.

Lemma g5_per_eq_equiv : forall R R' m1 m2 n n',
    rel_equiv R R' -> per_eq R m1 m2 n n' -> per_eq R' m1 m2 n n'.
Proof.
  intros * E H. destruct H.
  - constructor; apply E; auto.
  - constructor; auto.
Qed.

Lemma g5_sub_ctx : forall Γ σ σ' Δ ρ ρ',
    sem_sub Γ σ σ' Δ -> ctx_rel Γ Γ ρ ρ' ->
    exists ρσ ρ'σ, eval_sub σ ρ ρσ /\ eval_sub σ' ρ' ρ'σ /\ ctx_rel Δ Δ ρσ ρ'σ.
Proof.
  intros * (_ & _ & H) Hρ. destruct (H _ _ Hρ) as (ρσ & ρ'σ & ?). eauto.
Qed.

(* element of an Eq-typed expression *)
Lemma g5_eq_elem : forall Γ A N N' M1 M2 ρ ρ' i R a a'' m1 m2,
    sem_exp Γ N N' (a_eq A M1 M2) -> ctx_rel Γ Γ ρ ρ' ->
    eval_exp A ρ a -> per_univ_elem i R a a'' -> eval_exp M1 ρ m1 -> eval_exp M2 ρ m2 ->
    exists n n', eval_exp N ρ n /\ eval_exp N' ρ' n' /\ per_eq R m1 m2 n n'.
Proof.
  intros * H Hρ Ha HR H1 H2.
  destruct (g5_exp_inv _ _ _ _ _ _ H Hρ) as (aN & aN' & k & RN & n & n' & HaN & HaN' & HRN & Hn & Hn' & Hnn).
  inversion HaN; subst. g5_det.
  apply per_univ_elem_eq_inv in HRN as (a2 & m1' & m2' & in_rel & _ & Hin & _ & _ & E).
  pose proof (per_univ_elem_right_irrel _ _ _ _ _ _ _ HR Hin) as E2.
  exists n, n'. repeat split; auto.
  apply (g5_per_eq_equiv in_rel); [|apply E; auto].
  intros x y; symmetry; apply E2.
Qed.

(* extended environments for the context of the eqrec motive *)
Definition g5_eqctx (A : typ) (Γ : ctx) : ctx :=
  a_eq (a_sub A (a_compose a_weaken a_weaken)) (a_var 1) (a_var 0) :: a_sub A a_weaken :: A :: Γ.

Lemma g5_ctx_rel_eqrec : forall Γ A i ρ ρ' a a' R m1 m1' m2 m2' n n',
    ctx_rel Γ Γ ρ ρ' -> eval_exp A ρ a -> eval_exp A ρ' a' -> per_univ_elem i R a a' ->
    R m1 m1' -> R m2 m2' -> per_eq R m1 m2 n n' ->
    ctx_rel (g5_eqctx A Γ) (g5_eqctx A Γ)
      (extend_env (extend_env (extend_env ρ m1) m2) n)
      (extend_env (extend_env (extend_env ρ' m1') m2') n').
Proof.
  intros * Hc Ha Ha' HR H1 H2 Hn.
  assert (Hrt : rel_typ i A ρ A ρ' R) by (exists a, a'; auto).
  pose proof (ctx_rel_extend _ _ _ _ _ _ _ _ Hc Hrt H1) as C1.
  assert (Hrt2 : rel_typ i (a_sub A a_weaken) (extend_env ρ m1) (a_sub A a_weaken) (extend_env ρ' m1') R).
  { exists a, a'. repeat split; auto; eapply eval_exp_sub; try eapply eval_sub_weaken; eauto. }
  pose proof (ctx_rel_extend _ _ _ _ _ _ _ _ C1 Hrt2 H2) as C2.
  assert (Hrt3 : rel_typ i (a_eq (a_sub A (a_compose a_weaken a_weaken)) (a_var 1) (a_var 0))
                   (extend_env (extend_env ρ m1) m2) (a_eq (a_sub A (a_compose a_weaken a_weaken)) (a_var 1) (a_var 0))
                   (extend_env (extend_env ρ' m1') m2') (per_eq R m1 m2)).
  { exists (d_eq a m1 m2), (d_eq a' m1' m2'). repeat split.
    - constructor.
      + eapply eval_exp_sub; [eapply eval_sub_compose; apply eval_sub_weaken|]. eauto.
      + constructor.
      + constructor.
    - constructor.
      + eapply eval_exp_sub; [eapply eval_sub_compose; apply eval_sub_weaken|]. eauto.
      + constructor.
      + constructor.
    - eapply per_univ_elem_eq_intro; eauto. }
  exact (ctx_rel_extend _ _ _ _ _ _ _ _ C2 Hrt3 Hn).
Qed.

Lemma g5_motive_inst : forall Γ A B B' i j ρ ρ' a a' R x x' y y' z z',
    sem_exp (g5_eqctx A Γ) B B' (a_typ j) -> ctx_rel Γ Γ ρ ρ' ->
    eval_exp A ρ a -> eval_exp A ρ' a' -> per_univ_elem i R a a' ->
    R x x' -> R y y' -> per_eq R x y z z' ->
    exists b b' R', eval_exp B (extend_env (extend_env (extend_env ρ x) y) z) b /\
                    eval_exp B' (extend_env (extend_env (extend_env ρ' x') y') z') b' /\
                    per_univ_elem j R' b b'.
Proof.
  intros * HB Hc Ha Ha' HR H1 H2 Hz.
  eapply g5_typ_inv; [exact HB|].
  eapply g5_ctx_rel_eqrec; eauto.
Qed.

(* the reflexivity branch *)
Lemma g5_eval_motive_refl : forall B A ρ x bb,
    eval_exp (a_sub B (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub A a_weaken) (a_var 0)))) (extend_env ρ x) bb ->
    eval_exp B (extend_env (extend_env (extend_env ρ x) x) (d_refl x)) bb.
Proof.
  intros * H. inversion H; subst.
  inversion H2; subst. inversion H3; subst. inversion H7; subst.
  inversion H4; subst. inversion H9; subst. inversion H10; subst. exact H5.
Qed.

Lemma g5_BR_inst : forall Γ A B BR BR' ρ ρ' x x',
    sem_exp (A :: Γ) BR BR' (a_sub B (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub A a_weaken) (a_var 0)))) ->
    ctx_rel (A :: Γ) (A :: Γ) (extend_env ρ x) (extend_env ρ' x') ->
    exists br br', eval_exp BR (extend_env ρ x) br /\ eval_exp BR' (extend_env ρ' x') br' /\
      forall bb bb2 R k, eval_exp B (extend_env (extend_env (extend_env ρ x) x) (d_refl x)) bb ->
                         per_univ_elem k R bb bb2 -> R br br'.
Proof.
  intros * H Hc.
  destruct (g5_exp_inv _ _ _ _ _ _ H Hc) as (a & a' & i & R0 & br & br' & Ha & Ha' & HR0 & Hbr & Hbr' & Hr).
  apply g5_eval_motive_refl in Ha.
  exists br, br'. repeat split; auto.
  intros bb bb2 R k Hbb HR.
  pose proof (eval_exp_det _ _ _ _ Ha Hbb); subst.
  pose proof (per_univ_elem_right_irrel _ _ _ _ _ _ _ HR0 HR) as E.
  apply E. auto.
Qed.

(* ===== the eqrec core ===== *)

Definition g5_HB (j : nat) (R : relation domain) (ρ1 : env) (B : exp) (ρ2 : env) (B' : exp) : Prop :=
  forall x x' y y' z z', R x x' -> R y y' -> per_eq R x y z z' ->
    exists b b' R', eval_exp B (extend_env (extend_env (extend_env ρ1 x) y) z) b /\
                    eval_exp B' (extend_env (extend_env (extend_env ρ2 x') y') z') b' /\
                    per_univ_elem j R' b b'.

Definition g5_HBR (R : relation domain) (ρ1 : env) (B BR : exp) (ρ2 : env) (BR' : exp) : Prop :=
  forall x x', R x x' ->
    exists br br', eval_exp BR (extend_env ρ1 x) br /\ eval_exp BR' (extend_env ρ2 x') br' /\
      forall bb bb2 R' k, eval_exp B (extend_env (extend_env (extend_env ρ1 x) x) (d_refl x)) bb ->
                          per_univ_elem k R' bb bb2 -> R' br br'.

Lemma g5_eqrec_bot : forall i j a a' R ρ1 ρ2 B B' BR BR' m1 m1' m2 m2' nn nn',
    per_univ_elem i R a a' -> R m1 m1' -> R m2 m2' ->
    g5_HB j R ρ1 B ρ2 B' -> g5_HBR R ρ1 B BR ρ2 BR' -> per_bot nn nn' ->
    per_bot (d_eqrec ρ1 a B BR m1 m2 nn) (d_eqrec ρ2 a' B' BR' m1' m2' nn').
Proof.
  intros * HR H1 H2 HB HBR Hnn s.
  destruct (per_univ_elem_realize _ _ _ _ HR) as (Htyp & Hdom & Hneut).
  destruct (Htyp s) as (A0 & HA & HA').
  destruct (Hdom _ _ H1 s) as (M1 & HM1 & HM1').
  destruct (Hdom _ _ H2 s) as (M2 & HM2 & HM2').
  destruct (Hnn s) as (N & HN & HN').
  set (xs := d_neut a (d_var s)). set (xs' := d_neut a' (d_var s)).
  set (ys := d_neut a (d_var (S s))). set (ys' := d_neut a' (d_var (S s))).
  assert (Hx : R xs xs') by (apply Hneut; apply per_bot_var).
  assert (Hy : R ys ys') by (apply Hneut; apply per_bot_var).
  assert (Hxx : R xs xs) by (eapply per_elem_trans; [exact HR|exact Hx|eapply per_elem_sym; eauto]).
  assert (Hz : per_eq R xs ys (d_neut (d_eq a xs ys) (d_var (S (S s)))) (d_neut (d_eq a' xs' ys') (d_var (S (S s)))))
    by (apply per_eq_neut; apply per_bot_var).
  destruct (HB _ _ _ _ _ _ Hx Hy Hz) as (b & b' & R1 & Hb & Hb' & HR1).
  destruct (per_univ_elem_realize _ _ _ _ HR1) as (Htyp1 & _ & _).
  destruct (Htyp1 (S (S (S s)))) as (B0 & HB0 & HB0').
  assert (Hr : per_eq R xs xs (d_refl xs) (d_refl xs')) by (constructor; auto).
  destruct (HB _ _ _ _ _ _ Hx Hx Hr) as (bbr & bbr' & R2 & Hbbr & Hbbr' & HR2).
  destruct (HBR _ _ Hx) as (br & br' & Hbr & Hbr' & Hbrr).
  pose proof (Hbrr _ _ _ _ Hbbr HR2) as Hbrbr.
  destruct (per_univ_elem_realize _ _ _ _ HR2) as (_ & Hdom2 & _).
  destruct (Hdom2 _ _ Hbrbr (S s)) as (BR0 & HBR0 & HBR0').
  exists (ne_eqrec A0 B0 BR0 M1 M2 N). split.
  - eapply read_ne_eqrec; eassumption.
  - eapply read_ne_eqrec; eassumption.
Qed.

Lemma g5_eqrec_core : forall i j a a' R ρ1 ρ2 B B' BR BR' m1 m1' m2 m2' n n',
    per_univ_elem i R a a' -> R m1 m1' -> R m2 m2' ->
    g5_HB j R ρ1 B ρ2 B' -> g5_HB j R ρ1 B ρ1 B -> g5_HBR R ρ1 B BR ρ2 BR' ->
    per_eq R m1 m2 n n' ->
    exists b b' R' r r', eval_exp B (extend_env (extend_env (extend_env ρ1 m1) m2) n) b /\
      eval_exp B' (extend_env (extend_env (extend_env ρ2 m1') m2') n') b' /\
      per_univ_elem j R' b b' /\
      eval_eqrec a B BR m1 m2 n ρ1 r /\ eval_eqrec a' B' BR' m1' m2' n' ρ2 r' /\ R' r r'.
Proof.
  intros * HR H1 H2 HB HB11 HBR Hn.
  destruct (HB _ _ _ _ _ _ H1 H2 Hn) as (b & b' & R' & Hb & Hb' & HR').
  inversion Hn; subst.
  - (* refl *)
    rename n0 into c. rename n'0 into c'.
    rename H into Hcc'. rename H0 into Hm1c. rename H3 into Hm2c.
    destruct (HBR _ _ Hcc') as (br & br' & Hbr & Hbr' & Hbrr).
    assert (Hcc : R c c) by (eapply per_elem_trans; [exact HR|exact Hcc'|eapply per_elem_sym; eauto]).
    assert (Hr1 : per_eq R c c (d_refl c) (d_refl c')) by (constructor; auto).
    destruct (HB _ _ _ _ _ _ Hcc' Hcc' Hr1) as (bb & bb' & R1 & Hbb & Hbb' & HR1).
    assert (Hr2 : per_eq R c c (d_refl c) (d_refl c)) by (constructor; auto).
    assert (Hcm1 : R c m1) by (eapply per_elem_sym; eauto).
    assert (Hcm2 : R c m2) by (eapply per_elem_sym; eauto).
    destruct (HB11 _ _ _ _ _ _ Hcm1 Hcm2 Hr2) as (bb1 & bb2 & R3 & Hbb1 & Hbb2 & HR3).
    g5_det.
    exists bb2, b', R', br, br'. repeat split; try eassumption.
    + constructor. eassumption.
    + constructor. eassumption.
    + eapply g5_transport; [exact HR1|exact HR3|exact HR'|].
      eapply Hbrr; eauto.
  - (* neutral *)
    exists b, b', R'. 
    eexists. eexists. repeat split; try eassumption.
    + constructor. eassumption.
    + constructor. eassumption.
    + eapply (proj2 (proj2 (per_univ_elem_realize _ _ _ _ HR'))).
      eapply g5_eqrec_bot; eauto.
Qed.

(* ===== Eq formation and refl ===== *)

Lemma g5_eq_cong : forall Γ A A' i M M' N N',
    sem_exp Γ A A' (a_typ i) -> sem_exp Γ M M' A -> sem_exp Γ N N' A ->
    sem_exp Γ (a_eq A M N) (a_eq A' M' N') (a_typ i).
Proof.
  intros * HA HM HN. apply g5_typ_intro; [exact (proj1 HA)|]. intros ρ ρ' Hρ.
  destruct (g5_typ_inv _ _ _ _ _ _ HA Hρ) as (a & a' & R & Ha & Ha' & HR).
  destruct (g5_elem_in _ _ _ _ _ _ _ _ _ _ HM Hρ Ha HR) as (m & m' & Hm & Hm' & Hmm).
  destruct (g5_elem_in _ _ _ _ _ _ _ _ _ _ HN Hρ Ha HR) as (n & n' & Hn & Hn' & Hnn).
  exists (d_eq a m n), (d_eq a' m' n'), (per_eq R m n). repeat split; try (constructor; assumption).
  eapply per_univ_elem_eq_intro; eauto.
Qed.

Lemma g5_refl_cong : forall Γ A A' i M M',
    sem_exp Γ A A' (a_typ i) -> sem_exp Γ M M' A ->
    sem_exp Γ (a_refl A M) (a_refl A' M') (a_eq A M M).
Proof.
  intros * HA HM. split; [exact (proj1 HA)|]. 
  destruct (g5_exp_inv_u _ _ _ _ (sem_exp_refl_l _ _ _ _ HM)) as (i1 & Hu).
  exists i1. intros ρ ρ' Hρ.
  destruct (Hu _ _ Hρ) as (a & a' & R & m & mr & Ha & Ha' & HR & Hm & Hmr & Hmmr).
  destruct (g5_elem_in _ _ _ _ _ _ _ _ _ _ HM Hρ Ha HR) as (m1 & m' & Hm1 & Hm' & Hmm').
  pose proof (eval_exp_det _ _ _ _ Hm Hm1); subst m1.
  assert (Hmm : R m m) by (eapply per_elem_trans; [exact HR|exact Hmmr|eapply per_elem_sym; eauto]).
  exists (per_eq R m m). split.
  - exists (d_eq a m m), (d_eq a' mr mr). repeat split.
    + constructor; auto.
    + constructor; auto.
    + eapply per_univ_elem_eq_intro; eauto.
  - exists (d_refl m), (d_refl m'). repeat split; try (constructor; assumption).

Qed.

Lemma sem_wf_eq : `( sem_exp Γ A A (a_typ i) -> sem_exp Γ M M A -> sem_exp Γ N N A ->
                      sem_exp Γ (a_eq A M N) (a_eq A M N) (a_typ i) ).
Proof. intros. eapply g5_eq_cong; eauto. Qed.

Lemma sem_wf_refl : `( sem_exp Γ A A (a_typ i) -> sem_exp Γ M M A ->
                       sem_exp Γ (a_refl A M) (a_refl A M) (a_eq A M M) ).
Proof. intros. eapply g5_refl_cong; eauto. Qed.

Lemma sem_wf_exp_eq_eq_cong : `( sem_exp Γ A A' (a_typ i) -> sem_exp Γ M M' A -> sem_exp Γ N N' A ->
                                  sem_exp Γ (a_eq A M N) (a_eq A' M' N') (a_typ i) ).
Proof. intros. eapply g5_eq_cong; eauto. Qed.

Lemma sem_wf_exp_eq_refl_cong : `( sem_exp Γ A A' (a_typ i) -> sem_exp Γ M M' A ->
                                    sem_exp Γ (a_refl A M) (a_refl A' M') (a_eq A M M) ).
Proof. intros. eapply g5_refl_cong; eauto. Qed.

(* ===== substitution rules for Eq / refl ===== *)

Lemma sem_wf_exp_eq_eq_sub : `( sem_sub Γ σ σ Δ -> sem_exp Δ A A (a_typ i) -> sem_exp Δ M M A -> sem_exp Δ N N A ->
                                 sem_exp Γ (a_sub (a_eq A M N) σ) (a_eq (a_sub A σ) (a_sub M σ) (a_sub N σ)) (a_typ i) ).
Proof.
  intros * Hσ HA HM HN. apply g5_typ_intro; [exact (proj1 Hσ)|]. intros ρ ρ' Hρ.
  destruct (g5_sub_ctx _ _ _ _ _ _ Hσ Hρ) as (ρσ & ρ'σ & Hs & Hs' & Hρσ).
  destruct (g5_typ_inv _ _ _ _ _ _ HA Hρσ) as (a & a' & R & Ha & Ha' & HR).
  destruct (g5_elem_in _ _ _ _ _ _ _ _ _ _ HM Hρσ Ha HR) as (m & m' & Hm & Hm' & Hmm).
  destruct (g5_elem_in _ _ _ _ _ _ _ _ _ _ HN Hρσ Ha HR) as (n & n' & Hn & Hn' & Hnn).
  exists (d_eq a m n), (d_eq a' m' n'), (per_eq R m n). repeat split.
  - eapply eval_exp_sub; [exact Hs|]. constructor; auto.
  - constructor; eapply eval_exp_sub; eauto.
  - eapply per_univ_elem_eq_intro; eauto.
Qed.

Lemma sem_wf_exp_eq_refl_sub : `( sem_sub Γ σ σ Δ -> sem_exp Δ A A (a_typ i) -> sem_exp Δ M M A ->
                                   sem_exp Γ (a_sub (a_refl A M) σ) (a_refl (a_sub A σ) (a_sub M σ)) (a_sub (a_eq A M M) σ) ).
Proof.
  intros * Hσ HA HM. split; [exact (proj1 Hσ)|]. 
  destruct (g5_exp_inv_u _ _ _ _ HM) as (i1 & Hu).
  exists i1. intros ρ ρ' Hρ.
  destruct (g5_sub_ctx _ _ _ _ _ _ Hσ Hρ) as (ρσ & ρ'σ & Hs & Hs' & Hρσ).
  destruct (Hu _ _ Hρσ) as (a & a' & R & m & mr & Ha & Ha' & HR & Hm & Hmr & Hmmr).
  assert (Hmm : R m m) by (eapply per_elem_trans; [exact HR|exact Hmmr|eapply per_elem_sym; eauto]).
  exists (per_eq R m m). split.
  - exists (d_eq a m m), (d_eq a' mr mr). repeat split.
    + eapply eval_exp_sub; [exact Hs|]. constructor; auto.
    + eapply eval_exp_sub; [exact Hs'|]. constructor; auto.
    + eapply per_univ_elem_eq_intro; eauto.
  - exists (d_refl m), (d_refl mr). repeat split.
    + eapply eval_exp_sub; [exact Hs|]. constructor; auto.
    + constructor. eapply eval_exp_sub; eauto.
    + constructor; auto.
Qed.

(* ===== eqrec ===== *)

Lemma g5_eval_ext3 : forall ρ M1 M2 N m1 m2 n,
    eval_exp M1 ρ m1 -> eval_exp M2 ρ m2 -> eval_exp N ρ n ->
    eval_sub (a_extend (a_extend (a_extend a_id M1) M2) N) ρ (extend_env (extend_env (extend_env ρ m1) m2) n).
Proof. intros. repeat constructor; auto. Qed.

Lemma g5_eqrec_cong : forall Γ A A' M1 M1' M2 M2' B B' BR BR' N N' i j,
    sem_exp Γ A A (a_typ i) -> sem_exp Γ M1 M1 A -> sem_exp Γ M2 M2 A ->
    sem_exp Γ A A' (a_typ i) -> sem_exp Γ M1 M1' A -> sem_exp Γ M2 M2' A ->
    sem_exp (g5_eqctx A Γ) B B' (a_typ j) ->
    sem_exp (A :: Γ) BR BR' (a_sub B (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub A a_weaken) (a_var 0)))) ->
    sem_exp Γ N N' (a_eq A M1 M2) ->
    sem_exp Γ (a_eqrec A B BR M1 M2 N) (a_eqrec A' B' BR' M1' M2' N')
      (a_sub B (a_extend (a_extend (a_extend a_id M1) M2) N)).
Proof.
  intros * HA HM1 HM2 HAA' HM1' HM2' HB HBR HN.
  split; [exact (proj1 HA)|]. exists j. intros ρ ρ' Hρ.
  destruct (g5_typ_inv _ _ _ _ _ _ HA Hρ) as (a & ar & R & Ha & Har & HR).
  destruct (g5_typ_inv _ _ _ _ _ _ HAA' Hρ) as (a2 & aa & R2 & Ha2 & Haa & HR2).
  pose proof (eval_exp_det _ _ _ _ Ha Ha2); subst a2.
  pose proof (per_univ_elem_right_irrel _ _ _ _ _ _ _ HR HR2) as E.
  destruct (g5_elem_in _ _ _ _ _ _ _ _ _ _ (sem_exp_refl_l _ _ _ _ HM1) Hρ Ha HR) as (m1 & m1r & Hm1 & Hm1r & H1r).
  destruct (g5_elem_in _ _ _ _ _ _ _ _ _ _ (sem_exp_refl_l _ _ _ _ HM2) Hρ Ha HR) as (m2 & m2r & Hm2 & Hm2r & H2r).
  destruct (g5_elem_in _ _ _ _ _ _ _ _ _ _ HM1' Hρ Ha HR2) as (m1_ & m1' & Hm1_ & Hm1' & H1').
  destruct (g5_elem_in _ _ _ _ _ _ _ _ _ _ HM2' Hρ Ha HR2) as (m2_ & m2' & Hm2_ & Hm2' & H2').
  pose proof (eval_exp_det _ _ _ _ Hm1 Hm1_); subst m1_.
  pose proof (eval_exp_det _ _ _ _ Hm2 Hm2_); subst m2_.
  destruct (g5_eq_elem _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sem_exp_refl_l _ _ _ _ HN) Hρ Ha HR Hm1 Hm2)
    as (n & nr & Hn & Hnr & Hnnr).
  destruct (g5_eq_elem _ _ _ _ _ _ _ _ _ _ _ _ _ _ HN Hρ Ha HR Hm1 Hm2)
    as (n_ & n' & Hn_ & Hn' & Hnn').
  pose proof (eval_exp_det _ _ _ _ Hn Hn_); subst n_.
  assert (Hρl : ctx_rel Γ Γ ρ ρ) by (eapply ctx_rel_refl_l; eauto).
  assert (Hρr : ctx_rel Γ Γ ρ' ρ') by (eapply ctx_rel_refl_r; eauto).
  assert (Hc1 : forall x x', R x x' -> R2 x x') by (intros; apply E; auto).
  assert (Hc2 : forall x x', R2 x x' -> R x x') by (intros; apply E; auto).
  assert (HBc : g5_HB j R2 ρ B ρ' B').
  { intros x x' y y' z z' Hx Hy Hz.
    eapply g5_motive_inst; eauto using g5_per_eq_equiv.
    eapply g5_per_eq_equiv; [|exact Hz]. intros u v; symmetry; apply E. }
  assert (HB11 : g5_HB j R2 ρ B ρ B).
  { intros x x' y y' z z' Hx Hy Hz.
    eapply (g5_motive_inst _ _ _ _ i j ρ ρ a a R x x' y y' z z' (sem_exp_refl_l _ _ _ _ HB) Hρl Ha Ha (per_univ_elem_refl_l _ _ _ _ HR));
      [apply Hc2; auto|apply Hc2; auto|].
    eapply g5_per_eq_equiv; [|exact Hz]. intros u v; symmetry; apply E. }
  assert (HBRc : g5_HBR R2 ρ B BR ρ' BR').
  { intros x x' Hx. apply Hc2 in Hx.
    eapply g5_BR_inst; [exact HBR|].
    eapply (ctx_rel_extend _ _ _ _ i R x x' Hρ); [|exact Hx]. exists a, ar. auto. }
  assert (Hnn'' : per_eq R2 m1 m2 n n') by (eapply g5_per_eq_equiv; [exact E|exact Hnn']).
  destruct (g5_eqrec_core _ _ _ _ _ _ _ _ _ _ _ m1 m1' m2 m2' n n' HR2 H1' H2'
              HBc HB11 HBRc Hnn'') as (b & b' & R' & r & r' & Hb & Hb' & HRb & Hr & Hr' & Hrr').
  destruct (g5_motive_inst _ _ _ _ i j ρ ρ' a ar R m1 m1r m2 m2r n nr (sem_exp_refl_l _ _ _ _ HB) Hρ Ha Har HR
              H1r H2r Hnnr) as (b1 & b1r & R'' & Hb1 & Hb1r & HR'').
  pose proof (eval_exp_det _ _ _ _ Hb Hb1); subst b1.
  pose proof (per_univ_elem_right_irrel _ _ _ _ _ _ _ HRb HR'') as E3.
  exists R''. split.
  - exists b, b1r. repeat split; auto.
    + eapply eval_exp_sub; [eapply g5_eval_ext3; eauto|auto].
    + eapply eval_exp_sub; [eapply g5_eval_ext3; eauto|auto].
  - exists r, r'. repeat split.
    + econstructor; eauto.
    + econstructor; eauto.
    + apply E3. auto.
Qed.

Lemma sem_wf_exp_eq_eqrec_cong :
  `( sem_exp Γ A A (a_typ i) -> sem_exp Γ M1 M1 A -> sem_exp Γ M2 M2 A ->
     sem_exp Γ A A' (a_typ i) -> sem_exp Γ M1 M1' A -> sem_exp Γ M2 M2' A ->
     sem_exp (a_eq (a_sub A (a_compose a_weaken a_weaken)) (a_var 1) (a_var 0) :: a_sub A a_weaken :: A :: Γ) B B' (a_typ j) ->
     sem_exp (A :: Γ) BR BR' (a_sub B (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub A a_weaken) (a_var 0)))) ->
     sem_exp Γ N N' (a_eq A M1 M2) ->
     sem_exp Γ (a_eqrec A B BR M1 M2 N) (a_eqrec A' B' BR' M1' M2' N')
       (a_sub B (a_extend (a_extend (a_extend a_id M1) M2) N)) ).
Proof. intros. eapply g5_eqrec_cong; eauto. Qed.

Lemma sem_wf_eqrec :
  `( sem_exp Γ A A (a_typ i) -> sem_exp Γ M1 M1 A -> sem_exp Γ M2 M2 A ->
     sem_exp (a_eq (a_sub A (a_compose a_weaken a_weaken)) (a_var 1) (a_var 0) :: a_sub A a_weaken :: A :: Γ) B B (a_typ j) ->
     sem_exp (A :: Γ) BR BR (a_sub B (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub A a_weaken) (a_var 0)))) ->
     sem_exp Γ N N (a_eq A M1 M2) ->
     sem_exp Γ (a_eqrec A B BR M1 M2 N) (a_eqrec A B BR M1 M2 N)
       (a_sub B (a_extend (a_extend (a_extend a_id M1) M2) N)) ).
Proof. intros. eapply g5_eqrec_cong; eauto. Qed.

Lemma sem_wf_exp_eq_eqrec_beta :
  `( sem_exp Γ A A (a_typ i) -> sem_exp Γ M M A ->
     sem_exp (a_eq (a_sub A (a_compose a_weaken a_weaken)) (a_var 1) (a_var 0) :: a_sub A a_weaken :: A :: Γ) B B (a_typ j) ->
     sem_exp (A :: Γ) BR BR (a_sub B (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub A a_weaken) (a_var 0)))) ->
     sem_exp Γ (a_eqrec A B BR M M (a_refl A M)) (a_sub BR (a_extend a_id M))
       (a_sub B (a_extend (a_extend (a_extend a_id M) M) (a_refl A M))) ).
Proof.
  intros * HA HM HB HBR.
  split; [exact (proj1 HA)|]. exists j. intros ρ ρ' Hρ.
  destruct (g5_typ_inv _ _ _ _ _ _ HA Hρ) as (a & ar & R & Ha & Har & HR).
  destruct (g5_elem_in _ _ _ _ _ _ _ _ _ _ (sem_exp_refl_l _ _ _ _ HM) Hρ Ha HR) as (m & mr & Hm & Hmr & Hmmr).
  assert (Hmm : R m m) by (eapply per_elem_trans; [exact HR|exact Hmmr|eapply per_elem_sym; eauto]).
  assert (Hz : per_eq R m m (d_refl m) (d_refl mr)) by (constructor; auto).
  destruct (g5_motive_inst _ _ _ _ i j ρ ρ' a ar R m mr m mr (d_refl m) (d_refl mr) HB Hρ Ha Har HR Hmmr Hmmr Hz)
    as (b & b' & R' & Hb & Hb' & HR').
  destruct (g5_BR_inst _ _ _ _ _ ρ ρ' m mr HBR) as (br & br' & Hbr & Hbr' & Hbrr).
  { eapply (ctx_rel_extend _ _ _ _ i R m mr Hρ); [exists a, ar; auto|exact Hmmr]. }
  exists R'. split.
  - exists b, b'. repeat split; auto;
      eapply eval_exp_sub; try eapply g5_eval_ext3; eauto; repeat constructor; eauto.
  - exists br, br'. repeat split; auto.
    + econstructor; try eassumption; [constructor; eassumption|]. constructor. auto.
    + eapply eval_exp_sub; [|exact Hbr']. repeat constructor; auto.
    + eapply Hbrr; eauto.
Qed.

(* ===== substitution rule for eqrec ===== *)

Lemma g5_eval_q : forall σ ρ ρσ x, eval_sub σ ρ ρσ -> eval_sub {{{ q σ }}} (extend_env ρ x) (extend_env ρσ x).
Proof.
  intros * H. change (eval_sub (a_extend (a_compose σ a_weaken) (a_var 0)) (extend_env ρ x) (extend_env ρσ x)). constructor.
  - econstructor; [apply eval_sub_weaken|exact H].
  - constructor.
Qed.

Lemma g5_eval_q3 : forall σ B ρ ρσ x y z b,
    eval_sub σ ρ ρσ ->
    eval_exp B (extend_env (extend_env (extend_env ρσ x) y) z) b ->
    eval_exp (a_sub B {{{ q (q (q σ)) }}}) (extend_env (extend_env (extend_env ρ x) y) z) b.
Proof.
  intros * Hs Hb. eapply eval_exp_sub; [|exact Hb].
  repeat apply g5_eval_q. exact Hs.
Qed.

Lemma g5_eval_ext3_sub : forall σ ρ ρσ M1 M2 N m1 m2 n,
    eval_sub σ ρ ρσ -> eval_exp M1 ρσ m1 -> eval_exp M2 ρσ m2 -> eval_exp N ρσ n ->
    eval_sub (a_extend (a_extend (a_extend σ (a_sub M1 σ)) (a_sub M2 σ)) (a_sub N σ)) ρ
      (extend_env (extend_env (extend_env ρσ m1) m2) n).
Proof.
  intros. repeat constructor; auto; eapply eval_exp_sub; eauto.
Qed.

Lemma sem_wf_exp_eq_eqrec_sub :
  `( sem_sub Γ σ σ Δ -> sem_exp Δ A A (a_typ i) -> sem_exp Δ M1 M1 A -> sem_exp Δ M2 M2 A ->
     sem_exp (a_eq (a_sub A (a_compose a_weaken a_weaken)) (a_var 1) (a_var 0) :: a_sub A a_weaken :: A :: Δ) B B (a_typ j) ->
     sem_exp (A :: Δ) BR BR (a_sub B (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub A a_weaken) (a_var 0)))) ->
     sem_exp Δ N N (a_eq A M1 M2) ->
     sem_exp Γ (a_sub (a_eqrec A B BR M1 M2 N) σ)
       (a_eqrec (a_sub A σ) (a_sub B {{{ q (q (q σ)) }}}) (a_sub BR {{{ q σ }}}) (a_sub M1 σ) (a_sub M2 σ) (a_sub N σ))
       (a_sub B (a_extend (a_extend (a_extend σ (a_sub M1 σ)) (a_sub M2 σ)) (a_sub N σ))) ).
Proof.
  intros * Hσ HA HM1 HM2 HB HBR HN.
  split; [exact (proj1 Hσ)|]. exists j. intros ρ ρ' Hρ.
  destruct (g5_sub_ctx _ _ _ _ _ _ Hσ Hρ) as (ρσ & ρ'σ & Hs & Hs' & Hρσ).
  destruct (g5_typ_inv _ _ _ _ _ _ HA Hρσ) as (a & ar & R & Ha & Har & HR).
  destruct (g5_elem_in _ _ _ _ _ _ _ _ _ _ HM1 Hρσ Ha HR) as (m1 & m1r & Hm1 & Hm1r & H1r).
  destruct (g5_elem_in _ _ _ _ _ _ _ _ _ _ HM2 Hρσ Ha HR) as (m2 & m2r & Hm2 & Hm2r & H2r).
  destruct (g5_eq_elem _ _ _ _ _ _ _ _ _ _ _ _ _ _ HN Hρσ Ha HR Hm1 Hm2) as (n & nr & Hn & Hnr & Hnnr).
  assert (Hρl : ctx_rel Δ Δ ρσ ρσ) by (eapply ctx_rel_refl_l; eauto).
  assert (HBc : g5_HB j R ρσ B ρ' (a_sub B {{{ q (q (q σ)) }}})).
  { intros x x' y y' z z' Hx Hy Hz.
    destruct (g5_motive_inst _ _ _ _ i j ρσ ρ'σ a ar R x x' y y' z z' HB Hρσ Ha Har HR Hx Hy Hz)
      as (b & b' & R' & Hb & Hb' & HR').
    exists b, b', R'. repeat split; auto. eapply g5_eval_q3; eauto. }
  assert (HB11 : g5_HB j R ρσ B ρσ B).
  { intros x x' y y' z z' Hx Hy Hz.
    eapply g5_motive_inst; eauto. exact (per_univ_elem_refl_l _ _ _ _ HR). }
  assert (HBRc : g5_HBR R ρσ B BR ρ' (a_sub BR {{{ q σ }}})).
  { intros x x' Hx.
    destruct (g5_BR_inst _ _ _ _ _ ρσ ρ'σ x x' HBR) as (br & br' & Hbr & Hbr' & Hbrr).
    { eapply (ctx_rel_extend _ _ _ _ i R x x' Hρσ); [exists a, ar; auto|exact Hx]. }
    exists br, br'. repeat split; auto.
    eapply eval_exp_sub; [|exact Hbr']. apply g5_eval_q. exact Hs'. }
  destruct (g5_eqrec_core _ _ _ _ _ _ _ _ _ _ _ m1 m1r m2 m2r n nr HR H1r H2r
              HBc HB11 HBRc Hnnr) as (b & b' & R' & r & r' & Hb & Hb' & HRb & Hr & Hr' & Hrr').
  destruct (g5_motive_inst _ _ _ _ i j ρσ ρ'σ a ar R m1 m1r m2 m2r n nr HB Hρσ Ha Har HR
              H1r H2r Hnnr) as (b1 & b1r & R'' & Hb1 & Hb1r & HR'').
  pose proof (eval_exp_det _ _ _ _ Hb Hb1); subst b1.
  pose proof (per_univ_elem_right_irrel _ _ _ _ _ _ _ HRb HR'') as E3.
  exists R''. split.
  - exists b, b1r. repeat split; auto.
    + eapply eval_exp_sub; [eapply g5_eval_ext3_sub; eauto|auto].
    + eapply eval_exp_sub; [eapply g5_eval_ext3_sub; eauto|auto].
  - exists r, r'. repeat split.
    + eapply eval_exp_sub; [exact Hs|]. econstructor; eauto.
    + econstructor; try (eapply eval_exp_sub; eassumption); eauto.
    + apply E3. auto.
Qed.

(* ======== FT_Main.v ======== *)
From Stdlib Require Import Lia List Relations.Relation_Definitions.
Generalizable All Variables.

Scheme g1_wf_ctx_ind' := Induction for wf_ctx Sort Prop
  with g1_wf_ctx_sub_ind' := Induction for wf_ctx_sub Sort Prop
  with g1_wf_exp_ind' := Induction for wf_exp Sort Prop
  with g1_wf_sub_ind' := Induction for wf_sub Sort Prop
  with g1_wf_exp_eq_ind' := Induction for wf_exp_eq Sort Prop
  with g1_wf_sub_eq_ind' := Induction for wf_sub_eq Sort Prop
  with g1_wf_subtyp_ind' := Induction for wf_subtyp Sort Prop.
Combined Scheme g1_wf_mut_ind from g1_wf_ctx_ind', g1_wf_ctx_sub_ind', g1_wf_exp_ind', g1_wf_sub_ind',
  g1_wf_exp_eq_ind', g1_wf_sub_eq_ind', g1_wf_subtyp_ind'.

Theorem completeness_fundamental :
  (forall Γ, wf_ctx Γ -> sem_ctx Γ Γ) /\
  (forall Γ Γ', wf_ctx_sub Γ Γ' -> sem_ctx_subtyp Γ Γ') /\
  (forall Γ A M, wf_exp Γ A M -> sem_exp Γ M M A) /\
  (forall Γ Δ σ, wf_sub Γ Δ σ -> sem_sub Γ σ σ Δ) /\
  (forall Γ A M M', wf_exp_eq Γ A M M' -> sem_exp Γ M M' A) /\
  (forall Γ Δ σ σ', wf_sub_eq Γ Δ σ σ' -> sem_sub Γ σ σ' Δ) /\
  (forall Γ A A', wf_subtyp Γ A A' -> sem_subtyp Γ A A').
Proof.
  apply g1_wf_mut_ind; intros.
  - eapply sem_wf_ctx_empty; eauto.
  - eapply sem_wf_ctx_extend; eauto.
  - eapply sem_wf_ctx_sub_empty; eauto.
  - eapply sem_wf_ctx_sub_extend; eauto.
  - eapply sem_wf_typ; eauto.
  - eapply sem_wf_nat; eauto.
  - eapply sem_wf_zero; eauto.
  - eapply sem_wf_succ; eauto.
  - eapply sem_wf_natrec; eauto.
  - eapply sem_wf_pi; eauto.
  - eapply sem_wf_fn; eauto.
  - eapply sem_wf_app; eauto.
  - eapply sem_wf_sigma; eauto.
  - eapply sem_wf_pair; eauto.
  - eapply sem_wf_fst; eauto.
  - eapply sem_wf_snd; eauto.
  - eapply sem_wf_vlookup; eauto.
  - eapply sem_wf_eq; eauto.
  - eapply sem_wf_refl; eauto.
  - eapply sem_wf_eqrec; eauto.
  - eapply sem_wf_exp_sub; eauto.
  - eapply sem_wf_exp_subtyp; eauto.
  - eapply sem_wf_sub_id; eauto.
  - eapply sem_wf_sub_weaken; eauto.
  - eapply sem_wf_sub_compose; eauto.
  - eapply sem_wf_sub_extend; eauto.
  - eapply sem_wf_sub_subtyp; eauto.
  - eapply sem_wf_exp_eq_typ_sub; eauto.
  - eapply sem_wf_exp_eq_nat_sub; eauto.
  - eapply sem_wf_exp_eq_zero_sub; eauto.
  - eapply sem_wf_exp_eq_succ_sub; eauto.
  - eapply sem_wf_exp_eq_succ_cong; eauto.
  - eapply sem_wf_exp_eq_natrec_cong; eauto.
  - eapply sem_wf_exp_eq_natrec_sub; eauto.
  - eapply sem_wf_exp_eq_nat_beta_zero; eauto.
  - eapply sem_wf_exp_eq_nat_beta_succ; eauto.
  - eapply sem_wf_exp_eq_pi_sub; eauto.
  - eapply sem_wf_exp_eq_pi_cong; eauto.
  - eapply sem_wf_exp_eq_fn_cong; eauto.
  - eapply sem_wf_exp_eq_fn_sub; eauto.
  - eapply sem_wf_exp_eq_app_cong; eauto.
  - eapply sem_wf_exp_eq_app_sub; eauto.
  - eapply sem_wf_exp_eq_pi_beta; eauto.
  - eapply sem_wf_exp_eq_pi_eta; eauto.
  - eapply sem_wf_exp_eq_sigma_sub; eauto.
  - eapply sem_wf_exp_eq_sigma_cong; eauto.
  - eapply sem_wf_exp_eq_pair_cong; eauto.
  - eapply sem_wf_exp_eq_pair_sub; eauto.
  - eapply sem_wf_exp_eq_fst_cong; eauto.
  - eapply sem_wf_exp_eq_fst_sub; eauto.
  - eapply sem_wf_exp_eq_snd_cong; eauto.
  - eapply sem_wf_exp_eq_snd_sub; eauto.
  - eapply sem_wf_exp_eq_fst_beta; eauto.
  - eapply sem_wf_exp_eq_snd_beta; eauto.
  - eapply sem_wf_exp_eq_sigma_eta; eauto.
  - eapply sem_wf_exp_eq_eq_sub; eauto.
  - eapply sem_wf_exp_eq_refl_sub; eauto.
  - eapply sem_wf_exp_eq_eqrec_sub; eauto.
  - eapply sem_wf_exp_eq_eq_cong; eauto.
  - eapply sem_wf_exp_eq_refl_cong; eauto.
  - eapply sem_wf_exp_eq_eqrec_cong; eauto.
  - eapply sem_wf_exp_eq_eqrec_beta; eauto.
  - eapply sem_wf_exp_eq_var; eauto.
  - eapply sem_wf_exp_eq_var_0_sub; eauto.
  - eapply sem_wf_exp_eq_var_S_sub; eauto.
  - eapply sem_wf_exp_eq_var_weaken; eauto.
  - eapply sem_wf_exp_eq_sub_cong; eauto.
  - eapply sem_wf_exp_eq_sub_id; eauto.
  - eapply sem_wf_exp_eq_sub_compose; eauto.
  - eapply sem_wf_exp_eq_subtyp; eauto.
  - eapply sem_wf_exp_eq_sym; eauto.
  - eapply sem_wf_exp_eq_trans; eauto.
  - eapply sem_wf_sub_eq_id; eauto.
  - eapply sem_wf_sub_eq_weaken; eauto.
  - eapply sem_wf_sub_eq_compose_cong; eauto.
  - eapply sem_wf_sub_eq_extend_cong; eauto.
  - eapply sem_wf_sub_eq_id_compose_right; eauto.
  - eapply sem_wf_sub_eq_id_compose_left; eauto.
  - eapply sem_wf_sub_eq_compose_assoc; eauto.
  - eapply sem_wf_sub_eq_extend_compose; eauto.
  - eapply sem_wf_sub_eq_p_extend; eauto.
  - eapply sem_wf_sub_eq_extend; eauto.
  - eapply sem_wf_sub_eq_sym; eauto.
  - eapply sem_wf_sub_eq_trans; eauto.
  - eapply sem_wf_sub_eq_subtyp; eauto.
  - eapply sem_wf_subtyp_refl; eauto.
  - eapply sem_wf_subtyp_trans; eauto.
  - eapply sem_wf_subtyp_univ; eauto.
  - eapply sem_wf_subtyp_pi; eauto.
  - eapply sem_wf_subtyp_sigma; eauto.
Qed.

Theorem completeness_nbe : forall Γ M A, {{ Γ ⊢ M : A }} -> exists W, nbe Γ M A W.
Proof.
  intros Γ M A H.
  pose proof (proj1 (proj2 (proj2 completeness_fundamental)) _ _ _ H) as Hs.
  destruct Hs as [Hc [i Hs]].
  destruct (initial_env_exists _ Hc) as (ρ & Hi & Hρ).
  destruct (Hs _ _ Hρ) as (R & (a & a' & Ha & Ha' & HR) & (m & m' & Hm & Hm' & Hmm')).
  destruct (per_univ_elem_realize _ _ _ _ HR) as (_ & Hd & _).
  destruct (Hd _ _ Hmm' (length Γ)) as (W & HW & _).
  exists W. eapply nbe_run; [exact Hi|exact Ha|exact Hm|exact HW].
Qed.

(* ======== SynBase.v ======== *)
From Coq Require Import List Classes.RelationClasses Setoid Morphisms Arith Lia.
Generalizable All Variables.

Create HintDb s_mctt.

#[export] Hint Constructors wf_ctx wf_ctx_sub wf_exp wf_sub wf_exp_eq wf_sub_eq wf_subtyp ctx_lookup : s_mctt.

(* the following rules have premises with uninstantiated middle terms; lower their priority *)
#[export] Remove Hints wf_exp_eq_trans wf_sub_eq_trans wf_subtyp_trans wf_exp_subtyp wf_sub_subtyp
  wf_exp_eq_subtyp wf_sub_eq_subtyp wf_exp_eq_sym wf_sub_eq_sym : s_mctt.
#[export] Hint Resolve wf_exp_eq_sym wf_sub_eq_sym | 5 : s_mctt.
Create HintDb s_mctt_heavy.
#[export] Hint Resolve wf_exp_eq_trans wf_sub_eq_trans wf_subtyp_trans wf_exp_subtyp wf_sub_subtyp
  wf_exp_eq_subtyp wf_sub_eq_subtyp : s_mctt_heavy.
Ltac s_mauto_heavy := eauto 6 with s_mctt s_mctt_heavy.

Tactic Notation "mauto" := eauto 6 with s_mctt.
Tactic Notation "mauto" integer(n) := eauto n with s_mctt.
Tactic Notation "mauto" "using" uconstr(l) := eauto 6 using l with s_mctt.
Tactic Notation "mauto" integer(n) "using" uconstr(l) := eauto n using l with s_mctt.

Scheme s_wf_ctx_ind := Minimality for wf_ctx Sort Prop
with s_wf_ctx_sub_ind := Minimality for wf_ctx_sub Sort Prop
with s_wf_exp_ind := Minimality for wf_exp Sort Prop
with s_wf_sub_ind := Minimality for wf_sub Sort Prop
with s_wf_exp_eq_ind := Minimality for wf_exp_eq Sort Prop
with s_wf_sub_eq_ind := Minimality for wf_sub_eq Sort Prop
with s_wf_subtyp_ind := Minimality for wf_subtyp Sort Prop.

Combined Scheme wf_judge_mut_ind from
  s_wf_ctx_ind, s_wf_ctx_sub_ind, s_wf_exp_ind, s_wf_sub_ind,
  s_wf_exp_eq_ind, s_wf_sub_eq_ind, s_wf_subtyp_ind.


Lemma s_wf_ctx_inv : forall Γ A, {{ ⊢ Γ, A }} -> {{ ⊢ Γ }} /\ exists i, {{ Γ ⊢ A : Type@i }}.
Proof. intros * H. inversion H; subst; eauto. Qed.

Lemma s_wf_ctx_inv_ctx : forall Γ A, {{ ⊢ Γ, A }} -> {{ ⊢ Γ }}.
Proof. intros * H. apply s_wf_ctx_inv in H; tauto. Qed.

Lemma s_wf_ctx_inv_typ : forall Γ A, {{ ⊢ Γ, A }} -> exists i, {{ Γ ⊢ A : Type@i }}.
Proof. intros * H. apply s_wf_ctx_inv in H; tauto. Qed.

#[export] Hint Resolve s_wf_ctx_inv_ctx : s_mctt.

Lemma s_ctx_mut :
  (forall Γ, {{ ⊢ Γ }} -> True) /\
  (forall Γ Γ', {{ ⊢ Γ ⊆ Γ' }} -> {{ ⊢ Γ }} /\ {{ ⊢ Γ' }}) /\
  (forall Γ A M, {{ Γ ⊢ M : A }} -> {{ ⊢ Γ }}) /\
  (forall Γ Δ σ, {{ Γ ⊢s σ : Δ }} -> {{ ⊢ Γ }} /\ {{ ⊢ Δ }}) /\
  (forall Γ A M M', {{ Γ ⊢ M ≈ M' : A }} -> {{ ⊢ Γ }}) /\
  (forall Γ Δ σ σ', {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ ⊢ Γ }} /\ {{ ⊢ Δ }}) /\
  (forall Γ A A', {{ Γ ⊢ A ⊆ A' }} -> {{ ⊢ Γ }}).
Proof.
  apply wf_judge_mut_ind; intros; try split; try tauto;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    try solve [eauto with s_mctt].
Qed.

Lemma s_ctx_sub_ctx : forall Γ Γ', {{ ⊢ Γ ⊆ Γ' }} -> {{ ⊢ Γ }} /\ {{ ⊢ Γ' }}.
Proof. apply s_ctx_mut. Qed.
Lemma s_exp_ctx : forall Γ A M, {{ Γ ⊢ M : A }} -> {{ ⊢ Γ }}.
Proof. apply s_ctx_mut. Qed.
Lemma s_sub_ctx : forall Γ Δ σ, {{ Γ ⊢s σ : Δ }} -> {{ ⊢ Γ }} /\ {{ ⊢ Δ }}.
Proof. apply s_ctx_mut. Qed.
Lemma s_exp_eq_ctx : forall Γ A M M', {{ Γ ⊢ M ≈ M' : A }} -> {{ ⊢ Γ }}.
Proof. apply s_ctx_mut. Qed.
Lemma s_sub_eq_ctx : forall Γ Δ σ σ', {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ ⊢ Γ }} /\ {{ ⊢ Δ }}.
Proof. apply s_ctx_mut. Qed.
Lemma s_subtyp_ctx : forall Γ A A', {{ Γ ⊢ A ⊆ A' }} -> {{ ⊢ Γ }}.
Proof. apply s_ctx_mut. Qed.

(* ======== SynTool.v ======== *)
From Coq Require Import List Arith Lia.
From Mctt.Core.Syntactic Require Import System.
Generalizable All Variables.

Lemma s_sub_ctx_l : forall Γ Δ σ, {{ Γ ⊢s σ : Δ }} -> {{ ⊢ Γ }}.
Proof. intros * H; apply s_sub_ctx in H; tauto. Qed.
Lemma s_sub_ctx_r : forall Γ Δ σ, {{ Γ ⊢s σ : Δ }} -> {{ ⊢ Δ }}.
Proof. intros * H; apply s_sub_ctx in H; tauto. Qed.
Lemma s_sub_eq_ctx_l : forall Γ Δ σ σ', {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ ⊢ Γ }}.
Proof. intros * H; apply s_sub_eq_ctx in H; tauto. Qed.
Lemma s_sub_eq_ctx_r : forall Γ Δ σ σ', {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ ⊢ Δ }}.
Proof. intros * H; apply s_sub_eq_ctx in H; tauto. Qed.
Lemma s_ctx_sub_ctx_l : forall Γ Γ', {{ ⊢ Γ ⊆ Γ' }} -> {{ ⊢ Γ }}.
Proof. intros * H; apply s_ctx_sub_ctx in H; tauto. Qed.
Lemma s_ctx_sub_ctx_r : forall Γ Γ', {{ ⊢ Γ ⊆ Γ' }} -> {{ ⊢ Γ' }}.
Proof. intros * H; apply s_ctx_sub_ctx in H; tauto. Qed.

#[export] Hint Resolve s_exp_ctx s_exp_eq_ctx s_subtyp_ctx s_sub_ctx_l s_sub_ctx_r
  s_sub_eq_ctx_l s_sub_eq_ctx_r s_ctx_sub_ctx_l s_ctx_sub_ctx_r : s_mctt.

(** Reflexivity *)
Lemma exp_eq_refl : forall Γ M A, {{ Γ ⊢ M : A }} -> {{ Γ ⊢ M ≈ M : A }}.
Proof.
  intros. eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym |]; apply wf_exp_eq_sub_id; eassumption.
Qed.

Lemma sub_eq_refl : forall Γ σ Δ, {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢s σ ≈ σ : Δ }}.
Proof.
  intros. eapply wf_sub_eq_trans; [eapply wf_sub_eq_sym |]; apply wf_sub_eq_id_compose_right; eassumption.
Qed.

#[export] Hint Resolve exp_eq_refl sub_eq_refl : s_mctt.

(** Conversion *)
Lemma s_conv : forall Γ M A A' i,
    {{ Γ ⊢ M : A }} -> {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ A' : Type@i }} -> {{ Γ ⊢ M : A' }}.
Proof. intros. eapply wf_exp_subtyp; eauto using wf_subtyp_refl. Qed.

Lemma s_conv_eq : forall Γ M M' A A' i,
    {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ A' : Type@i }} -> {{ Γ ⊢ M ≈ M' : A' }}.
Proof. intros. eapply wf_exp_eq_subtyp; eauto using wf_subtyp_refl. Qed.

Lemma s_typ_sub_typ : forall Γ σ Δ i, {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ Type@i : Type@(S i) }}.
Proof. intros. eauto using wf_typ, s_sub_ctx_l. Qed.

Lemma s_conv_typ_sub : forall Γ σ Δ M i,
    {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ M : Type@i[σ] }} -> {{ Γ ⊢ M : Type@i }}.
Proof.
  intros. eapply s_conv; eauto using wf_exp_eq_typ_sub, s_typ_sub_typ.
Qed.

Lemma s_conv_eq_typ_sub : forall Γ σ Δ M M' i,
    {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ M ≈ M' : Type@i[σ] }} -> {{ Γ ⊢ M ≈ M' : Type@i }}.
Proof.
  intros. eapply s_conv_eq; eauto using wf_exp_eq_typ_sub, s_typ_sub_typ.
Qed.

Lemma s_sub_typ : forall Γ Δ σ A i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ A[σ] : Type@i }}.
Proof.
  intros. eapply s_conv_typ_sub; eauto using wf_exp_sub.
Qed.

Lemma s_sub_cong_typ : forall Γ Δ σ σ' A A' i,
    {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Δ ⊢ A ≈ A' : Type@i }} ->
    {{ Γ ⊢ A[σ] ≈ A'[σ'] : Type@i }}.
Proof.
  intros. eapply s_conv_eq_typ_sub; eauto using wf_exp_eq_sub_cong.
Qed.

Lemma s_sub_typ_eq : forall Γ Δ σ A A' i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ A[σ] ≈ A'[σ] : Type@i }}.
Proof. intros. eapply s_sub_cong_typ; eauto using sub_eq_refl. Qed.

Lemma s_sub_eq_typ : forall Γ Δ σ σ' A i,
    {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
    {{ Γ ⊢ A[σ] ≈ A[σ'] : Type@i }}.
Proof. intros. eapply s_sub_cong_typ; eauto using exp_eq_refl. Qed.

Lemma s_sub_id_eq : forall Γ A i, {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ A[Id] ≈ A : Type@i }}.
Proof. intros. apply wf_exp_eq_sub_id; assumption. Qed.

Lemma s_sub_comp_eq : forall Γ Γ' Γ'' τ σ A i,
    {{ Γ ⊢s τ : Γ' }} -> {{ Γ' ⊢s σ : Γ'' }} -> {{ Γ'' ⊢ A : Type@i }} ->
    {{ Γ ⊢ A[σ∘τ] ≈ A[σ][τ] : Type@i }}.
Proof.
  intros. eapply s_conv_eq_typ_sub with (σ := {{{ σ∘τ }}}); eauto using wf_exp_eq_sub_compose, wf_sub_compose.
Qed.

Lemma s_sub_typ_ctx : forall Γ Δ σ A i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ ⊢ Γ, A[σ] }}.
Proof. intros. eauto using wf_ctx_extend, s_sub_typ, s_sub_ctx_l. Qed.

Lemma s_wk_typ : forall Γ B A i, {{ Γ ⊢ A : Type@i }} -> {{ ⊢ Γ, B }} -> {{ Γ, B ⊢ A[Wk] : Type@i }}.
Proof. intros. eapply s_sub_typ; eauto using wf_sub_weaken. Qed.

Lemma s_wk_exp : forall Γ B A M, {{ Γ ⊢ M : A }} -> {{ ⊢ Γ, B }} -> {{ Γ, B ⊢ M[Wk] : A[Wk] }}.
Proof. intros. eapply wf_exp_sub; eauto using wf_sub_weaken. Qed.

Lemma s_lookup_typ : forall x A Γ, {{ #x : A ∈ Γ }} -> {{ ⊢ Γ }} -> exists i, {{ Γ ⊢ A : Type@i }}.
Proof.
  intros * H. induction H; intros Hc; destruct (s_wf_ctx_inv _ _ Hc) as [Hc' [i Hi]].
  - eexists; eauto using s_wk_typ.
  - destruct (IHctx_lookup Hc') as [j Hj]. eexists. eapply s_wk_typ; eauto.
Qed.

Lemma s_conv_sub_eq : forall Γ Δ σ σ' A M i,
    {{ Γ ⊢ M : A[σ] }} -> {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢s σ' : Δ }} -> {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
    {{ Γ ⊢ M : A[σ'] }}.
Proof.
  intros. eapply s_conv; eauto using s_sub_eq_typ, s_sub_typ.
Qed.

Lemma s_conv_eq_sub_eq : forall Γ Δ σ σ' A M M' i,
    {{ Γ ⊢ M ≈ M' : A[σ] }} -> {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢s σ' : Δ }} -> {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
    {{ Γ ⊢ M ≈ M' : A[σ'] }}.
Proof.
  intros. eapply s_conv_eq; eauto using s_sub_eq_typ, s_sub_typ.
Qed.

Lemma s_sub_extend : forall Γ Δ σ A A' M i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ M : A' }} -> {{ Γ ⊢ A' ≈ A[σ] : Type@i }} ->
    {{ Γ ⊢s σ,,M : Δ, A }}.
Proof.
  intros. eapply wf_sub_extend; eauto. eapply s_conv; eauto using s_sub_typ.
Qed.

Lemma s_q_typ : forall Γ Δ σ A B i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ B ≈ A[σ] : Type@i }} -> {{ Γ ⊢ B : Type@i }} ->
    {{ Γ, B ⊢s q σ : Δ, A }}.
Proof.
  intros * Hσ HA HB HB'.
  assert (Hc : {{ ⊢ Γ, B }}) by eauto using wf_ctx_extend, s_sub_ctx_l.
  eapply s_sub_extend with (A' := {{{ B[Wk] }}}) (i := i); eauto using wf_sub_compose, wf_sub_weaken.
  - eapply wf_vlookup; eauto using ctx_lookup.
  - eapply wf_exp_eq_trans; [eapply s_sub_typ_eq; eauto using wf_sub_weaken |].
    eapply wf_exp_eq_sym. eapply s_sub_comp_eq; eauto using wf_sub_weaken.
Qed.

Lemma s_q_typ_refl : forall Γ Δ σ A i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ, A[σ] ⊢s q σ : Δ, A }}.
Proof.
  intros. eapply s_q_typ; eauto using s_sub_typ, exp_eq_refl.
Qed.

Lemma s_sub_id_ext : forall Γ M A i, {{ Γ ⊢ M : A }} -> {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢s Id,,M : Γ, A }}.
Proof.
  intros. eapply s_sub_extend with (i := i) (A' := A); eauto using wf_sub_id, s_exp_ctx.
  eapply wf_exp_eq_sym. apply s_sub_id_eq; auto.
Qed.

Lemma s_sub_typ_id_ext : forall Γ M A B i j,
    {{ Γ ⊢ M : A }} -> {{ Γ ⊢ A : Type@i }} -> {{ Γ, A ⊢ B : Type@j }} -> {{ Γ ⊢ B[Id,,M] : Type@j }}.
Proof. intros. eapply s_sub_typ; eauto using s_sub_id_ext. Qed.

Lemma s_ctx_sub_ext : forall Γ Γ' A i,
    {{ ⊢ Γ ⊆ Γ' }} -> {{ Γ ⊢ A : Type@i }} -> {{ Γ' ⊢ A : Type@i }} -> {{ ⊢ Γ, A ⊆ Γ', A }}.
Proof.
  intros. eapply wf_ctx_sub_extend; eauto.
  eapply wf_subtyp_refl; eauto using exp_eq_refl.
Qed.

Lemma s_ctx_sub_ext_subtyp : forall Γ Γ' A A' i,
    {{ ⊢ Γ ⊆ Γ' }} -> {{ Γ ⊢ A : Type@i }} -> {{ Γ' ⊢ A' : Type@i }} -> {{ Γ ⊢ A ≈ A' : Type@i }} ->
    {{ Γ ⊢ A' : Type@i }} -> {{ ⊢ Γ, A ⊆ Γ', A' }}.
Proof.
  intros. eapply wf_ctx_sub_extend; eauto using wf_subtyp_refl.
Qed.

(** the context of eqrec *)
Lemma s_eqctx_wf : forall Γ A i,
    {{ Γ ⊢ A : Type@i }} ->
    {{ ⊢ Γ, A }} /\ {{ ⊢ Γ, A, A[Wk] }} /\ {{ Γ, A, A[Wk] ⊢ Eq A[Wk∘Wk] #1 #0 : Type@i }} /\
    {{ ⊢ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros * HA.
  assert (H1 : {{ ⊢ Γ, A }}) by eauto using wf_ctx_extend, s_exp_ctx.
  assert (H2 : {{ Γ, A ⊢ A[Wk] : Type@i }}) by eauto using s_wk_typ.
  assert (H3 : {{ ⊢ Γ, A, A[Wk] }}) by eauto using wf_ctx_extend.
  assert (H4 : {{ Γ, A, A[Wk] ⊢ A[Wk∘Wk] : Type@i }}).
  { eapply s_sub_typ; eauto using wf_sub_compose, wf_sub_weaken. }
  assert (H5 : {{ Γ, A, A[Wk] ⊢ A[Wk][Wk] ≈ A[Wk∘Wk] : Type@i }}).
  { eapply wf_exp_eq_sym. eapply s_sub_comp_eq; eauto using wf_sub_weaken. }
  assert (H6 : {{ Γ, A, A[Wk] ⊢ #0 : A[Wk∘Wk] }}).
  { eapply s_conv; eauto. eapply wf_vlookup; eauto using ctx_lookup. }
  assert (H7 : {{ Γ, A, A[Wk] ⊢ #1 : A[Wk∘Wk] }}).
  { eapply s_conv; eauto. eapply wf_vlookup; eauto using ctx_lookup. }
  assert (H8 : {{ Γ, A, A[Wk] ⊢ Eq A[Wk∘Wk] #1 #0 : Type@i }}) by eauto using wf_eq.
  repeat split; eauto using wf_ctx_extend.
Qed.

Lemma s_subtyp_ind : forall (P : ctx -> typ -> typ -> Prop),
    (forall Γ M M' i, {{ Γ ⊢ M' : Type@i }} -> {{ Γ ⊢ M ≈ M' : Type@i }} -> P Γ M M') ->
    (forall Γ M M' M'', {{ Γ ⊢ M ⊆ M' }} -> P Γ M M' -> {{ Γ ⊢ M' ⊆ M'' }} -> P Γ M' M'' -> P Γ M M'') ->
    (forall Γ i j, {{ ⊢ Γ }} -> i < j -> P Γ {{{ Type@i }}} {{{ Type@j }}}) ->
    (forall Γ A A' B B' i,
        {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ A' : Type@i }} -> {{ Γ ⊢ A ≈ A' : Type@i }} ->
        {{ Γ, A ⊢ B : Type@i }} -> {{ Γ, A' ⊢ B' : Type@i }} ->
        {{ Γ, A' ⊢ B ⊆ B' }} -> P {{{ Γ, A' }}} B B' -> P Γ {{{ Π A B }}} {{{ Π A' B' }}}) ->
    (forall Γ A A' B B' i,
        {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ A' : Type@i }} -> {{ Γ ⊢ A ≈ A' : Type@i }} ->
        {{ Γ, A ⊢ B : Type@i }} -> {{ Γ, A' ⊢ B' : Type@i }} ->
        {{ Γ, A' ⊢ B ⊆ B' }} -> P {{{ Γ, A' }}} B B' -> P Γ {{{ Σ A B }}} {{{ Σ A' B' }}}) ->
    forall Γ A A', {{ Γ ⊢ A ⊆ A' }} -> P Γ A A'.
Proof.
  intros P H1 H2 H3 H4 H5.
  assert (key : (forall Γ, {{ ⊢ Γ }} -> True) /\ (forall Γ Γ', {{ ⊢ Γ ⊆ Γ' }} -> True) /\
    (forall Γ A M, {{ Γ ⊢ M : A }} -> True) /\ (forall Γ Δ σ, {{ Γ ⊢s σ : Δ }} -> True) /\
    (forall Γ A M M', {{ Γ ⊢ M ≈ M' : A }} -> True) /\ (forall Γ Δ σ σ', {{ Γ ⊢s σ ≈ σ' : Δ }} -> True) /\
    (forall Γ A A', {{ Γ ⊢ A ⊆ A' }} -> P Γ A A')).
  { apply wf_judge_mut_ind; intros; try exact I; eauto. }
  tauto.
Qed.

Lemma s_subtyp_sub : forall Γ Δ σ A A',
    {{ Δ ⊢ A ⊆ A' }} -> {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ A[σ] ⊆ A'[σ] }}.
Proof.
  intros Γ Δ σ A A' H. revert Γ σ.
  induction H using s_subtyp_ind; intros Γ' σ Hσ.
  - eapply wf_subtyp_refl; eauto using s_sub_typ, s_sub_typ_eq.
  - eauto using wf_subtyp_trans.
  - assert (Hc : {{ ⊢ Γ' }}) by eauto using s_sub_ctx_l.
    assert (Hi : {{ Γ' ⊢ Type@i : Type@(S i) }}) by eauto using wf_typ.
    assert (Hj : {{ Γ' ⊢ Type@j : Type@(S j) }}) by eauto using wf_typ.
    eapply wf_subtyp_trans; [eapply wf_subtyp_refl |].
    + eapply Hi.
    + eapply wf_exp_eq_typ_sub; eauto.
    + eapply wf_subtyp_trans; [eapply wf_subtyp_univ; eauto |].
      eapply wf_subtyp_refl.
      * eapply s_sub_typ; eauto using wf_typ, s_sub_ctx_r.
      * eapply wf_exp_eq_sym. eapply wf_exp_eq_typ_sub; eauto.
  - assert (HA' : {{ Γ' ⊢ A'[σ] : Type@i }}) by eauto using s_sub_typ.
    assert (HA : {{ Γ' ⊢ A[σ] : Type@i }}) by eauto using s_sub_typ.
    assert (HB : {{ Γ', A[σ] ⊢ B[q σ] : Type@i }}).
    { eapply s_sub_typ; eauto using s_q_typ_refl. }
    assert (HB' : {{ Γ', A'[σ] ⊢ B'[q σ] : Type@i }}).
    { eapply s_sub_typ; eauto using s_q_typ_refl. }
    assert (Hq : {{ Γ', A'[σ] ⊢s q σ : Γ, A' }}) by eauto using s_q_typ_refl.
    assert (Hpi : {{ Γ' ⊢ Π A[σ] B[q σ] : Type@i }}) by eauto using wf_pi.
    assert (Hpi' : {{ Γ' ⊢ Π A'[σ] B'[q σ] : Type@i }}) by eauto using wf_pi.
    eapply wf_subtyp_trans; [eapply wf_subtyp_refl |].
    + eapply Hpi.
    + eapply wf_exp_eq_pi_sub; eauto.
    + eapply wf_subtyp_trans; [eapply wf_subtyp_pi |].
      * exact HA.
      * exact HA'.
      * eauto using s_sub_typ_eq.
      * exact HB.
      * exact HB'.
      * eauto.
      * eapply wf_subtyp_refl.
        -- eapply s_sub_typ; eauto using wf_pi.
        -- eapply wf_exp_eq_sym. eapply wf_exp_eq_pi_sub; eauto.
  - assert (HA' : {{ Γ' ⊢ A'[σ] : Type@i }}) by eauto using s_sub_typ.
    assert (HA : {{ Γ' ⊢ A[σ] : Type@i }}) by eauto using s_sub_typ.
    assert (HB : {{ Γ', A[σ] ⊢ B[q σ] : Type@i }}).
    { eapply s_sub_typ; eauto using s_q_typ_refl. }
    assert (HB' : {{ Γ', A'[σ] ⊢ B'[q σ] : Type@i }}).
    { eapply s_sub_typ; eauto using s_q_typ_refl. }
    assert (Hq : {{ Γ', A'[σ] ⊢s q σ : Γ, A' }}) by eauto using s_q_typ_refl.
    assert (Hpi : {{ Γ' ⊢ Σ A[σ] B[q σ] : Type@i }}) by eauto using wf_sigma.
    assert (Hpi' : {{ Γ' ⊢ Σ A'[σ] B'[q σ] : Type@i }}) by eauto using wf_sigma.
    eapply wf_subtyp_trans; [eapply wf_subtyp_refl |].
    + eapply Hpi.
    + eapply wf_exp_eq_sigma_sub; eauto.
    + eapply wf_subtyp_trans; [eapply wf_subtyp_sigma |].
      * exact HA.
      * exact HA'.
      * eauto using s_sub_typ_eq.
      * exact HB.
      * exact HB'.
      * eauto.
      * eapply wf_subtyp_refl.
        -- eapply s_sub_typ; eauto using wf_sigma.
        -- eapply wf_exp_eq_sym. eapply wf_exp_eq_sigma_sub; eauto.
Qed.

(* ======== SynCtx.v ======== *)
From Coq Require Import List Arith Lia.
From Mctt.Core.Syntactic Require Import System.
Generalizable All Variables.

Lemma s_ctx_sub_inv_ext : forall Γ1 Γ A,
    {{ ⊢ Γ1 ⊆ Γ, A }} ->
    exists Γ0 A1 i, Γ1 = {{{ Γ0, A1 }}} /\ {{ ⊢ Γ0 ⊆ Γ }} /\ {{ Γ0 ⊢ A1 : Type@i }} /\ {{ Γ ⊢ A : Type@i }} /\
                    {{ Γ0 ⊢ A1 ⊆ A }}.
Proof.
  intros * H. inversion H; subst. eauto 10.
Qed.

Lemma s_ctx_lookup_inv : forall x B Γ A,
    {{ #(S x) : B ∈ Γ, A }} -> exists C, B = {{{ C[Wk] }}} /\ {{ #x : C ∈ Γ }}.
Proof.
  intros * H. inversion H; subst. eauto.
Qed.

Definition s_lk_ctx (Γ : ctx) : Prop :=
  forall Γ1, {{ ⊢ Γ1 ⊆ Γ }} -> forall x A, {{ #x : A ∈ Γ }} ->
    exists B i, {{ #x : B ∈ Γ1 }} /\ {{ Γ1 ⊢ B ⊆ A }} /\ {{ Γ1 ⊢ A : Type@i }}.

Lemma s_lk_ctx_ext : forall Γ A i,
    s_lk_ctx Γ -> (forall Γ1, {{ ⊢ Γ1 ⊆ Γ }} -> {{ Γ1 ⊢ A : Type@i }}) -> s_lk_ctx {{{ Γ, A }}}.
Proof.
  intros Γ A i IH HA Γ1' Hs x B Hl.
  destruct (s_ctx_sub_inv_ext _ _ _ Hs) as (Γ1 & A1 & j & -> & Hs' & H1 & H2 & H3).
  assert (Hc : {{ ⊢ Γ1, A1 }}) by eauto using wf_ctx_extend, s_ctx_sub_ctx_l.
  destruct x.
  - inversion Hl; subst. exists {{{ A1[Wk] }}}, i. repeat split; eauto using ctx_lookup, s_subtyp_sub, wf_sub_weaken, s_wk_typ.
  - destruct (s_ctx_lookup_inv _ _ _ _ Hl) as (C & -> & HC). destruct (IH _ Hs' _ _ HC) as (B1 & k & HB1 & HB2 & HB3).
    exists {{{ B1[Wk] }}}, k. repeat split; eauto using ctx_lookup, s_subtyp_sub, wf_sub_weaken, s_wk_typ.
Qed.

Lemma s_lk_ctx_empty : s_lk_ctx {{{ ⋅ }}}.
Proof. intros Γ1 Hs x A Hl. inversion Hl. Qed.

(** tactics *)
Ltac s_cs_spec Hs :=
  repeat match goal with
  | H : forall Γ1, wf_ctx_sub Γ1 ?Γ -> _ |- _ => specialize (H _ Hs)
  end.

Ltac s_cs_ty :=
  first [ eassumption
        | (eapply wf_nat; eauto with s_mctt s_mctt_heavy)
        | (eapply s_wk_typ; [ s_cs_ty | eauto using wf_ctx_extend with s_mctt s_mctt_heavy ])
        | (eapply s_eqctx_wf; s_cs_ty) ].

Ltac s_cs_build Hs :=
  match goal with
  | |- wf_ctx_sub ?C1 ?C =>
      first [ exact Hs
            | (eapply s_ctx_sub_ext; [ s_cs_build Hs | s_cs_ty | s_cs_ty ]) ]
  end.

Ltac s_subst_base G0 G1 C :=
  match C with
  | G0 => G1
  | cons ?X ?C' => let C1 := s_subst_base G0 G1 C' in constr:(cons X C1)
  end.

Ltac s_cs_ext Hs :=
  match type of Hs with
  | wf_ctx_sub ?G1 ?G0 =>
    repeat match goal with
    | H : forall Γ1, wf_ctx_sub Γ1 (cons ?X ?C) -> _ |- _ =>
        let C1 := s_subst_base G0 G1 (cons X C) in
        let Hs' := fresh "Hs'" in
        assert (Hs' : wf_ctx_sub C1 (cons X C)) by (s_cs_build Hs);
        specialize (H _ Hs'); clear Hs'
    end
  end.

Lemma s_ctxsub_mut :
  (forall Γ, {{ ⊢ Γ }} -> s_lk_ctx Γ) /\
  (forall Γ Γ', {{ ⊢ Γ ⊆ Γ' }} -> True) /\
  (forall Γ A M, {{ Γ ⊢ M : A }} -> forall Γ1, {{ ⊢ Γ1 ⊆ Γ }} -> {{ Γ1 ⊢ M : A }}) /\
  (forall Γ Δ σ, {{ Γ ⊢s σ : Δ }} -> forall Γ1, {{ ⊢ Γ1 ⊆ Γ }} -> {{ Γ1 ⊢s σ : Δ }}) /\
  (forall Γ A M M', {{ Γ ⊢ M ≈ M' : A }} -> forall Γ1, {{ ⊢ Γ1 ⊆ Γ }} -> {{ Γ1 ⊢ M ≈ M' : A }}) /\
  (forall Γ Δ σ σ', {{ Γ ⊢s σ ≈ σ' : Δ }} -> forall Γ1, {{ ⊢ Γ1 ⊆ Γ }} -> {{ Γ1 ⊢s σ ≈ σ' : Δ }}) /\
  (forall Γ A A', {{ Γ ⊢ A ⊆ A' }} -> forall Γ1, {{ ⊢ Γ1 ⊆ Γ }} -> {{ Γ1 ⊢ A ⊆ A' }}).
Proof.
  apply wf_judge_mut_ind; intros.
  1: exact s_lk_ctx_empty.
  1: (eapply s_lk_ctx_ext; eauto).
  1: exact I.
  1: exact I.
  all: try (match goal with Hs : wf_ctx_sub _ _ |- _ => s_cs_spec Hs; s_cs_ext Hs; eauto with s_mctt s_mctt_heavy end).
  - (* var *)
    match goal with
    | Hs : wf_ctx_sub _ _, Hl : s_lk_ctx _, Hx : ctx_lookup _ _ _ |- _ =>
      destruct (Hl _ Hs _ _ Hx) as (B & i & HB & Hsub & HA);
      eapply wf_exp_subtyp; [ eapply wf_vlookup; [ eauto with s_mctt s_mctt_heavy | exact HB ] | exact HA | exact Hsub ]
    end.
  - (* wk *)
    match goal with Hs : wf_ctx_sub _ _ |- _ =>
      destruct (s_ctx_sub_inv_ext _ _ _ Hs) as (Γ0 & A1 & j & -> & Hs' & H1' & H2' & H3');
      eapply wf_sub_subtyp; [ eapply wf_sub_weaken; eauto using wf_ctx_extend, s_ctx_sub_ctx_l
                            | eauto using s_ctx_sub_ctx_r | exact Hs' ] end.
  - (* eq var *)
    match goal with
    | Hs : wf_ctx_sub _ _, Hl : s_lk_ctx _, Hx : ctx_lookup _ _ _ |- _ =>
      destruct (Hl _ Hs _ _ Hx) as (B & i & HB & Hsub & HA);
      eapply wf_exp_eq_subtyp; [ eapply wf_exp_eq_var; [ eauto with s_mctt s_mctt_heavy | exact HB ] | exact HA | exact Hsub ]
    end.
  - (* var weaken *)
      destruct (s_ctx_sub_inv_ext _ _ _ H2) as (Γ0 & A1 & j & -> & Hs' & H1' & H2' & H3').
      destruct (H0 _ H2 _ _ (there _ _ _ _ H1)) as (B1 & i & HB1 & Hsub & HA).
      destruct (s_ctx_lookup_inv _ _ _ _ HB1) as (C & -> & HC).
      eapply wf_exp_eq_subtyp; [ eapply wf_exp_eq_var_weaken; [ eauto using wf_ctx_extend, s_ctx_sub_ctx_l | exact HC ] | exact HA | exact Hsub ].
  - (* sub eq wk *)
    match goal with Hs : wf_ctx_sub _ _ |- _ =>
      destruct (s_ctx_sub_inv_ext _ _ _ Hs) as (Γ0 & A1 & j & -> & Hs' & H1' & H2' & H3');
      eapply wf_sub_eq_subtyp; [ eapply wf_sub_eq_weaken; eauto using wf_ctx_extend, s_ctx_sub_ctx_l
                            | eauto using s_ctx_sub_ctx_r | exact Hs' ] end.
Qed.

Lemma ctx_sub_exp : forall Γ M A Γ', {{ Γ' ⊢ M : A }} -> {{ ⊢ Γ ⊆ Γ' }} -> {{ Γ ⊢ M : A }}.
Proof. intros. eapply (proj1 (proj2 (proj2 s_ctxsub_mut))); eauto. Qed.
Lemma ctx_sub_sub : forall Γ σ Δ Γ', {{ Γ' ⊢s σ : Δ }} -> {{ ⊢ Γ ⊆ Γ' }} -> {{ Γ ⊢s σ : Δ }}.
Proof. intros. eapply (proj1 (proj2 (proj2 (proj2 s_ctxsub_mut)))); eauto. Qed.
Lemma ctx_sub_exp_eq : forall Γ M M' A Γ', {{ Γ' ⊢ M ≈ M' : A }} -> {{ ⊢ Γ ⊆ Γ' }} -> {{ Γ ⊢ M ≈ M' : A }}.
Proof. intros. eapply (proj1 (proj2 (proj2 (proj2 (proj2 s_ctxsub_mut))))); eauto. Qed.
Lemma ctx_sub_sub_eq : forall Γ σ σ' Δ Γ', {{ Γ' ⊢s σ ≈ σ' : Δ }} -> {{ ⊢ Γ ⊆ Γ' }} -> {{ Γ ⊢s σ ≈ σ' : Δ }}.
Proof. intros. eapply (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 s_ctxsub_mut)))))); eauto. Qed.
Lemma ctx_sub_subtyp : forall Γ A A' Γ', {{ Γ' ⊢ A ⊆ A' }} -> {{ ⊢ Γ ⊆ Γ' }} -> {{ Γ ⊢ A ⊆ A' }}.
Proof. intros. eapply (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 s_ctxsub_mut)))))); eauto. Qed.

Lemma s_lift : forall Γ A i j, {{ Γ ⊢ A : Type@i }} -> i <= j -> {{ Γ ⊢ A : Type@j }}.
Proof.
  intros * H Hle. destruct (Nat.eq_dec i j) as [-> | Hne]; auto.
  eapply wf_exp_subtyp; [ exact H | | eapply wf_subtyp_univ; [ eauto with s_mctt s_mctt_heavy | lia ] ].
  eauto using wf_typ with s_mctt s_mctt_heavy.
Qed.

Lemma s_lift2 : forall Γ A B i j, {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ B : Type@j }} ->
  {{ Γ ⊢ A : Type@(max i j) }} /\ {{ Γ ⊢ B : Type@(max i j) }}.
Proof. intros; split; eapply s_lift; eauto; lia. Qed.

Lemma s_ctx_sub_refl_mut : forall Γ, {{ ⊢ Γ }} -> {{ ⊢ Γ ⊆ Γ }}.
Proof.
  intros Γ H. induction H; eauto using s_ctx_sub_ext, wf_ctx_sub_empty.
Qed.

(* ======== SynTool2.v ======== *)
From Coq Require Import List Arith Lia.
From Mctt.Core.Syntactic Require Import System.
Generalizable All Variables.

Ltac s_trans X := eapply wf_exp_eq_trans with (M' := X).
Ltac s_strans X := eapply wf_sub_eq_trans with (σ' := X).

Lemma s_pi_typ : forall Γ A B i j,
    {{ Γ ⊢ A : Type@i }} -> {{ Γ, A ⊢ B : Type@j }} -> {{ Γ ⊢ Π A B : Type@(max i j) }}.
Proof.
  intros. eapply wf_pi.
  - eapply s_lift; eauto. lia.
  - eapply s_lift; eauto. lia.
Qed.

Lemma s_sigma_typ : forall Γ A B i j,
    {{ Γ ⊢ A : Type@i }} -> {{ Γ, A ⊢ B : Type@j }} -> {{ Γ ⊢ Σ A B : Type@(max i j) }}.
Proof.
  intros. eapply wf_sigma.
  - eapply s_lift; eauto. lia.
  - eapply s_lift; eauto. lia.
Qed.

Lemma s_sub_exp_nat : forall Γ Δ σ M, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ M : ℕ }} -> {{ Γ ⊢ M[σ] : ℕ }}.
Proof.
  intros. eapply s_conv; eauto using wf_exp_sub, wf_exp_eq_nat_sub.
  eapply wf_nat; eauto using s_sub_ctx_l.
Qed.

Lemma s_sub_ext_eq : forall Γ Δ σ σ' A M M' i,
    {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢s σ' : Δ }} -> {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
    {{ Γ ⊢ M ≈ M' : A[σ'] }} -> {{ Γ ⊢s σ,,M ≈ σ',,M' : Δ, A }}.
Proof.
  intros. eapply wf_sub_eq_extend_cong; eauto.
  eapply s_conv_eq; [ eassumption | eapply wf_exp_eq_sym; eapply s_sub_eq_typ; eauto | eapply s_sub_typ; eauto ].
Qed.

Lemma s_id_ext_eq : forall Γ A M M' i,
    {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢s Id,,M ≈ Id,,M' : Γ, A }}.
Proof.
  intros. eapply wf_sub_eq_extend_cong; eauto using wf_sub_eq_id, s_exp_eq_ctx.
  eapply s_conv_eq; [ eassumption | eapply wf_exp_eq_sym; eapply s_sub_id_eq; eauto | eapply s_sub_typ; eauto using wf_sub_id, s_exp_eq_ctx ].
Qed.

Lemma s_ctx_eq_sub : forall Γ A A' i,
    {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ A' : Type@i }} -> {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ ⊢ Γ, A' ⊆ Γ, A }}.
Proof.
  intros. eapply wf_ctx_sub_extend; eauto using s_ctx_sub_refl_mut, s_exp_ctx.
  eapply wf_subtyp_refl; eauto using wf_exp_eq_sym.
Qed.

Lemma s_idext_comp_eq : forall Γ Δ σ N B j,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ N : B }} -> {{ Δ ⊢ B : Type@j }} ->
    {{ Γ ⊢s (Id,,N)∘σ ≈ σ,,N[σ] : Δ, B }}.
Proof.
  intros. s_strans {{{ (Id∘σ),,N[σ] }}}.
  - eapply wf_sub_eq_extend_compose with (Γ'' := Δ); eauto using wf_sub_id, s_sub_ctx_r.
    eapply s_conv; eauto. eapply wf_exp_eq_sym. eapply s_sub_id_eq; eauto.
    eapply s_sub_typ; eauto using wf_sub_id, s_sub_ctx_r.
  - eapply s_sub_ext_eq with (i := j) (σ := {{{ Id∘σ }}}) (σ' := {{{ σ }}}).
    + eapply wf_sub_compose; eauto using wf_sub_id, s_sub_ctx_r.
    + assumption.
    + eapply wf_sub_eq_id_compose_right; eauto.
    + assumption.
    + eapply exp_eq_refl. eapply wf_exp_sub; eauto.
Qed.

Lemma s_comp_idext : forall Γ Δ σ N B C i j,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ N : B }} -> {{ Δ ⊢ B : Type@j }} -> {{ Δ, B ⊢ C : Type@i }} ->
    {{ Γ ⊢ C[Id,,N][σ] ≈ C[σ,,N[σ]] : Type@i }}.
Proof.
  intros. s_trans {{{ C[(Id,,N)∘σ] }}}.
  - eapply wf_exp_eq_sym. eapply s_sub_comp_eq; eauto using s_sub_id_ext.
  - eapply s_sub_eq_typ; eauto using s_idext_comp_eq.
    eapply wf_sub_compose; eauto using s_sub_id_ext.
Qed.

Lemma s_var0_typ : forall Γ Δ σ A B i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ B ≈ A[σ] : Type@i }} -> {{ Γ ⊢ B : Type@i }} ->
    {{ Γ, B ⊢ #0 : A[σ∘Wk] }}.
Proof.
  intros * Hσ HA HB HB'.
  assert (Hc : {{ ⊢ Γ, B }}) by eauto using wf_ctx_extend, s_sub_ctx_l.
  eapply s_conv with (A := {{{ B[Wk] }}}) (i := i).
  - eapply wf_vlookup; eauto using ctx_lookup.
  - eapply wf_exp_eq_trans; [eapply s_sub_typ_eq; eauto using wf_sub_weaken |].
    eapply wf_exp_eq_sym. eapply s_sub_comp_eq; eauto using wf_sub_weaken.
  - eapply s_sub_typ; eauto using wf_sub_compose, wf_sub_weaken.
Qed.

Lemma s_q_comp_ext : forall Γ Γ1 Δ σ τ N A i,
    {{ Γ1 ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢s τ : Γ1 }} -> {{ Γ ⊢ N : A[σ∘τ] }} ->
    {{ Γ ⊢s (q σ)∘(τ,,N) ≈ (σ∘τ),,N : Δ, A }}.
Proof.
  intros * Hσ HA Hτ HN.
  assert (HAσ : {{ Γ1 ⊢ A[σ] : Type@i }}) by eauto using s_sub_typ.
  assert (Hcomp : {{ Γ ⊢ A[σ∘τ] ≈ A[σ][τ] : Type@i }}) by eauto using s_sub_comp_eq.
  assert (HN' : {{ Γ ⊢ N : A[σ][τ] }}).
  { eapply s_conv; eauto. eapply s_sub_typ; eauto. }
  assert (Hext : {{ Γ ⊢s τ,,N : Γ1, A[σ] }}) by (eapply wf_sub_extend; eauto).
  assert (Hc : {{ ⊢ Γ1, A[σ] }}) by eauto using wf_ctx_extend, s_sub_ctx_r.
  assert (Hs1 : {{ Γ1, A[σ] ⊢s σ∘Wk : Δ }}) by eauto using wf_sub_compose, wf_sub_weaken.
  assert (Hv0 : {{ Γ1, A[σ] ⊢ #0 : A[σ∘Wk] }}) by (eapply s_var0_typ; eauto using exp_eq_refl).
  assert (Hwk : {{ Γ1, A[σ] ⊢s Wk : Γ1 }}) by eauto using wf_sub_weaken.
  assert (E : {{ Γ ⊢s (σ∘Wk)∘(τ,,N) ≈ σ∘τ : Δ }}).
  { s_strans {{{ σ∘(Wk∘(τ,,N)) }}}.
    - eapply wf_sub_eq_compose_assoc; eauto.
    - eapply wf_sub_eq_compose_cong; eauto using sub_eq_refl.
      eapply wf_sub_eq_p_extend; eauto. }
  s_strans {{{ ((σ∘Wk)∘(τ,,N)),,#0[τ,,N] }}}.
  - eapply wf_sub_eq_extend_compose with (Γ'' := Δ); eauto.
  - eapply s_sub_ext_eq with (i := i) (σ := {{{ (σ∘Wk)∘(τ,,N) }}}) (σ' := {{{ σ∘τ }}}).
    + eapply wf_sub_compose; eauto.
    + eapply wf_sub_compose; eauto.
    + exact E.
    + exact HA.
    + eapply s_conv_eq; [ eapply wf_exp_eq_var_0_sub; eauto | eapply wf_exp_eq_sym; exact Hcomp | eapply s_sub_typ; eauto using wf_sub_compose ].
Qed.

Lemma s_sub_id_comp_right_eq : forall Γ Δ σ, {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢s σ∘Id ≈ σ : Δ }}.
Proof. intros. eapply wf_sub_eq_id_compose_left; eauto. Qed.

Lemma s_q_idext_sub_eq : forall Γ Δ σ N A i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ N : A[σ] }} ->
    {{ Γ ⊢s (q σ)∘(Id,,N) ≈ σ,,N : Δ, A }}.
Proof.
  intros * Hσ HA HN.
  assert (Hi : {{ Γ ⊢s Id : Γ }}) by eauto using wf_sub_id, s_sub_ctx_l.
  assert (Hσi : {{ Γ ⊢s σ∘Id ≈ σ : Δ }}) by eauto using s_sub_id_comp_right_eq.
  s_strans {{{ (σ∘Id),,N }}}.
  - eapply s_q_comp_ext; eauto.
    eapply s_conv; eauto.
    + eapply wf_exp_eq_sym. eapply s_sub_eq_typ; eauto using wf_sub_compose.
    + eapply s_sub_typ; eauto using wf_sub_compose.
  - eapply s_sub_ext_eq with (i := i) (σ := {{{ σ∘Id }}}) (σ' := {{{ σ }}}); eauto using wf_sub_compose.
    eapply exp_eq_refl; auto.
Qed.

Lemma s_q_idext : forall Γ Δ σ N A C i j,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ N : A[σ] }} -> {{ Δ, A ⊢ C : Type@j }} ->
    {{ Γ ⊢ C[q σ][Id,,N] ≈ C[σ,,N] : Type@j }}.
Proof.
  intros * Hσ HA HN HC.
  assert (HAσ : {{ Γ ⊢ A[σ] : Type@i }}) by eauto using s_sub_typ.
  assert (Hid : {{ Γ ⊢s Id,,N : Γ, A[σ] }}) by eauto using s_sub_id_ext.
  assert (Hq : {{ Γ, A[σ] ⊢s q σ : Δ, A }}) by eauto using s_q_typ_refl.
  s_trans {{{ C[(q σ)∘(Id,,N)] }}}.
  - eapply wf_exp_eq_sym. eapply s_sub_comp_eq; eauto.
  - eapply s_sub_eq_typ; eauto using wf_sub_compose, s_q_idext_sub_eq.
Qed.

Lemma s_wk_var0 : forall Γ A i, {{ Γ ⊢ A : Type@i }} -> {{ Γ, A ⊢s Wk,,#0 ≈ Id : Γ, A }}.
Proof.
  intros * HA.
  assert (Hc : {{ ⊢ Γ, A }}) by eauto using wf_ctx_extend, s_exp_ctx.
  assert (Hw : {{ Γ, A ⊢s Wk : Γ }}) by eauto using wf_sub_weaken.
  assert (Hi : {{ Γ, A ⊢s Id : Γ, A }}) by eauto using wf_sub_id.
  assert (H0 : {{ Γ, A ⊢ #0 : A[Wk] }}) by (eapply wf_vlookup; eauto using ctx_lookup).
  assert (Hwi : {{ Γ, A ⊢s Wk∘Id ≈ Wk : Γ }}) by eauto using s_sub_id_comp_right_eq.
  s_strans {{{ (Wk∘Id),,#0[Id] }}}.
  - eapply s_sub_ext_eq with (i := i) (σ := {{{ Wk }}}) (σ' := {{{ Wk∘Id }}}); eauto using wf_sub_compose.
    + eapply wf_sub_eq_sym; auto.
    + eapply s_conv_eq with (A := {{{ A[Wk] }}}) (i := i); [ eapply wf_exp_eq_sym; eapply wf_exp_eq_sub_id; eauto | eapply s_sub_eq_typ with (σ := {{{ Wk }}}) (σ' := {{{ Wk∘Id }}}); eauto using wf_sub_compose, wf_sub_eq_sym | eapply s_sub_typ; eauto using wf_sub_compose ].
  - eapply wf_sub_eq_sym. eapply wf_sub_eq_extend; eauto.
Qed.

Lemma s_eta_app_typ : forall Γ A B M i,
    {{ Γ ⊢ A : Type@i }} -> {{ Γ, A ⊢ B : Type@i }} -> {{ Γ ⊢ M : Π A B }} ->
    {{ Γ, A ⊢ M[Wk] #0 : B }}.
Proof.
  intros * HA HB HM.
  assert (Hc : {{ ⊢ Γ, A }}) by eauto using wf_ctx_extend, s_exp_ctx.
  assert (Hw : {{ Γ, A ⊢s Wk : Γ }}) by eauto using wf_sub_weaken.
  assert (HAw : {{ Γ, A ⊢ A[Wk] : Type@i }}) by eauto using s_sub_typ.
  assert (Hq : {{ Γ, A, A[Wk] ⊢s q Wk : Γ, A }}) by eauto using s_q_typ_refl.
  assert (HBq : {{ Γ, A, A[Wk] ⊢ B[q Wk] : Type@i }}) by eauto using s_sub_typ.
  assert (HPi : {{ Γ, A ⊢ Π A[Wk] B[q Wk] : Type@i }}) by eauto using wf_pi.
  assert (H0 : {{ Γ, A ⊢ #0 : A[Wk] }}) by (eapply wf_vlookup; eauto using ctx_lookup).
  assert (HM' : {{ Γ, A ⊢ M[Wk] : Π A[Wk] B[q Wk] }}).
  { eapply s_conv; [ eapply wf_exp_sub; eauto | | exact HPi ].
    eapply wf_exp_eq_pi_sub; eauto. }
  assert (Happ := wf_app _ _ _ _ _ _ HAw HBq HM' H0).
  eapply s_conv; [ exact Happ | | exact HB ].
  s_trans {{{ B[Wk,,#0] }}}.
  - eapply s_q_idext; eauto.
  - s_trans {{{ B[Id] }}}.
    + eapply s_sub_eq_typ; eauto using s_wk_var0.
      eapply s_sub_extend with (A' := {{{ A[Wk] }}}) (i := i); eauto using exp_eq_refl.
    + eapply wf_exp_eq_sub_id; auto.
Qed.

Lemma s_sub_ext_self : forall Γ Δ σ M A i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ M : A }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢s σ,,M[σ] : Δ, A }}.
Proof.
  intros. eapply wf_sub_extend; eauto using wf_exp_sub.
Qed.

Lemma s_wk_ext_typ_eq : forall Γ Δ σ A M C i j,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ M : A[σ] }} -> {{ Δ ⊢ C : Type@j }} ->
    {{ Γ ⊢ C[Wk][σ,,M] ≈ C[σ] : Type@j }}.
Proof.
  intros * Hσ HA HM HC.
  assert (Hext : {{ Γ ⊢s σ,,M : Δ, A }}) by (eapply wf_sub_extend; eauto).
  assert (Hc : {{ ⊢ Δ, A }}) by eauto using wf_ctx_extend, s_sub_ctx_r.
  assert (Hw : {{ Δ, A ⊢s Wk : Δ }}) by eauto using wf_sub_weaken.
  s_trans {{{ C[Wk∘(σ,,M)] }}}.
  - eapply wf_exp_eq_sym. eapply s_sub_comp_eq; eauto.
  - eapply s_sub_eq_typ; [ eauto using wf_sub_compose | | exact HC ].
    eapply wf_sub_eq_p_extend with (A := A); eauto.
Qed.

Lemma s_lift_eq : forall Γ M M' i j, {{ Γ ⊢ M ≈ M' : Type@i }} -> i <= j -> {{ Γ ⊢ M ≈ M' : Type@j }}.
Proof.
  intros * H Hle. destruct (Nat.eq_dec i j) as [-> | Hne]; auto.
  eapply wf_exp_eq_subtyp; [ exact H | | eapply wf_subtyp_univ; [ eauto with s_mctt s_mctt_heavy | lia ] ].
  eauto using wf_typ with s_mctt s_mctt_heavy.
Qed.

Lemma s_pi_dom_eq : forall Γ A A' B i j,
    {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ A' : Type@i }} -> {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ, A ⊢ B : Type@j }} ->
    {{ Γ ⊢ Π A' B ≈ Π A B : Type@(max i j) }}.
Proof.
  intros. assert (Hs : {{ ⊢ Γ, A' ⊆ Γ, A }}) by eauto using s_ctx_eq_sub.
  eapply wf_exp_eq_pi_cong.
  - eapply s_lift; eauto. lia.
  - eapply s_lift_eq; [ eapply wf_exp_eq_sym; eauto | lia ].
  - eapply s_lift_eq with (i := j); [ | lia ]. eapply exp_eq_refl. eapply ctx_sub_exp; eauto.
Qed.

Lemma s_sigma_dom_eq : forall Γ A A' B i j,
    {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ A' : Type@i }} -> {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ, A ⊢ B : Type@j }} ->
    {{ Γ ⊢ Σ A' B ≈ Σ A B : Type@(max i j) }}.
Proof.
  intros. assert (Hs : {{ ⊢ Γ, A' ⊆ Γ, A }}) by eauto using s_ctx_eq_sub.
  eapply wf_exp_eq_sigma_cong.
  - eapply s_lift; eauto. lia.
  - eapply s_lift_eq; [ eapply wf_exp_eq_sym; eauto | lia ].
  - eapply s_lift_eq with (i := j); [ | lia ]. eapply exp_eq_refl. eapply ctx_sub_exp; eauto.
Qed.

Lemma s_sigma_cong_flip : forall Γ A A' B B' i,
    {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ A' : Type@i }} -> {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ, A ⊢ B ≈ B' : Type@i }} ->
    {{ Γ ⊢ Σ A' B' ≈ Σ A B : Type@i }}.
Proof.
  intros. assert (Hs : {{ ⊢ Γ, A' ⊆ Γ, A }}) by eauto using s_ctx_eq_sub.
  eapply wf_exp_eq_sigma_cong; eauto using wf_exp_eq_sym.
  eapply wf_exp_eq_sym. eapply ctx_sub_exp_eq; eauto.
Qed.

Lemma s_pi_cong_flip : forall Γ A A' B B' i,
    {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ A' : Type@i }} -> {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ, A ⊢ B ≈ B' : Type@i }} ->
    {{ Γ ⊢ Π A' B' ≈ Π A B : Type@i }}.
Proof.
  intros. assert (Hs : {{ ⊢ Γ, A' ⊆ Γ, A }}) by eauto using s_ctx_eq_sub.
  eapply wf_exp_eq_pi_cong; eauto using wf_exp_eq_sym.
  eapply wf_exp_eq_sym. eapply ctx_sub_exp_eq; eauto.
Qed.

(* ======== SynNat.v ======== *)
From Coq Require Import List Arith Lia.
From Mctt.Core.Syntactic Require Import System.
Generalizable All Variables.

Lemma s_nat_ty : forall Γ, {{ ⊢ Γ }} -> {{ Γ ⊢ ℕ : Type@0 }}.
Proof. intros. eapply wf_nat; auto. Qed.

Lemma s_conv_nat_sub : forall Γ Δ σ M, {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ M : ℕ[σ] }} -> {{ Γ ⊢ M : ℕ }}.
Proof. intros. eapply s_conv; eauto using wf_exp_eq_nat_sub, s_nat_ty, s_sub_ctx_l. Qed.

Lemma s_conv_nat_sub' : forall Γ Δ σ M, {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ M : ℕ }} -> {{ Γ ⊢ M : ℕ[σ] }}.
Proof.
  intros. eapply s_conv; eauto using wf_exp_eq_sym, wf_exp_eq_nat_sub.
  eapply s_sub_typ; eauto using s_nat_ty, s_sub_ctx_r.
Qed.

Lemma s_conv_eq_nat_sub : forall Γ Δ σ M M', {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ M ≈ M' : ℕ[σ] }} -> {{ Γ ⊢ M ≈ M' : ℕ }}.
Proof. intros. eapply s_conv_eq; eauto using wf_exp_eq_nat_sub, s_nat_ty, s_sub_ctx_l. Qed.

Lemma s_conv_eq_nat_sub' : forall Γ Δ σ M M', {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ M ≈ M' : ℕ }} -> {{ Γ ⊢ M ≈ M' : ℕ[σ] }}.
Proof.
  intros. eapply s_conv_eq; eauto using wf_exp_eq_sym, wf_exp_eq_nat_sub.
  eapply s_sub_typ; eauto using s_nat_ty, s_sub_ctx_r.
Qed.

Lemma s_nat_sub_nat : forall Γ Δ σ, {{ Γ ⊢s σ : Δ }} -> {{ ⊢ Δ }} -> {{ Γ ⊢ ℕ[σ] ≈ ℕ : Type@0 }}.
Proof. intros. eapply wf_exp_eq_nat_sub; eauto. Qed.

(** #1 : ℕ in Γ,ℕ,X, and the substitution of the natrec step *)
Lemma s_nat_var1 : forall Γ X, {{ ⊢ Γ, ℕ, X }} -> {{ Γ, ℕ, X ⊢ #1 : ℕ }}.
Proof.
  intros * Hc.
  assert (Hc1 : {{ ⊢ Γ, ℕ }}) by eauto using s_wf_ctx_inv_ctx.
  assert (Hc0 : {{ ⊢ Γ }}) by eauto using s_wf_ctx_inv_ctx.
  assert (Hw : {{ Γ, ℕ, X ⊢s Wk : Γ, ℕ }}) by eauto using wf_sub_weaken.
  assert (Hv : {{ Γ, ℕ, X ⊢ #1 : ℕ[Wk][Wk] }}) by (eapply wf_vlookup; eauto using ctx_lookup).
  eapply s_conv_nat_sub; [ exact Hw | ].
  eapply s_conv; [ exact Hv | | eapply s_sub_typ; eauto using s_nat_ty, s_sub_ctx_r ].
  eapply s_sub_typ_eq; eauto. eapply wf_exp_eq_nat_sub; eauto using wf_sub_weaken.
Qed.

Lemma s_ms_sub : forall Γ X, {{ ⊢ Γ, ℕ, X }} -> {{ Γ, ℕ, X ⊢s Wk∘Wk,,succ #1 : Γ, ℕ }}.
Proof.
  intros * Hc.
  assert (Hc1 : {{ ⊢ Γ, ℕ }}) by eauto using s_wf_ctx_inv_ctx.
  assert (Hc0 : {{ ⊢ Γ }}) by eauto using s_wf_ctx_inv_ctx.
  assert (Hww : {{ Γ, ℕ, X ⊢s Wk∘Wk : Γ }}) by eauto using wf_sub_compose, wf_sub_weaken.
  eapply wf_sub_extend with (i := 0); eauto using s_nat_ty.
  eapply s_conv_nat_sub'; eauto using wf_succ, s_nat_var1.
Qed.

Lemma s_natrec_cong_rhs : forall Γ i A A' MZ' MS' M M',
  {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Γ, ℕ ⊢ A' : Type@i }} -> {{ Γ, ℕ ⊢ A ≈ A' : Type@i }} ->
  {{ Γ ⊢ MZ' : A[Id,,zero] }} -> {{ Γ, ℕ, A ⊢ MS' : A[Wk∘Wk,,succ #1] }} ->
  {{ Γ ⊢ M ≈ M' : ℕ }} -> {{ Γ ⊢ M : ℕ }} -> {{ Γ ⊢ M' : ℕ }} ->
  {{ Γ ⊢ rec M' return A' | zero -> MZ' | succ -> MS' end : A[Id,,M] }}.
Proof.
  intros * HA HA' HAA' HZ' HS' HMM' HM HM'.
  assert (Hc : {{ ⊢ Γ }}) by eauto using s_exp_ctx.
  assert (Hcn : {{ ⊢ Γ, ℕ }}) by eauto using wf_ctx_extend, s_nat_ty.
  assert (Hz : {{ Γ ⊢ zero : ℕ }}) by (eapply wf_zero; auto).
  assert (Hid0 : {{ Γ ⊢s Id,,zero : Γ, ℕ }}) by (eapply s_sub_id_ext; eauto using s_nat_ty).
  assert (Hsub : {{ ⊢ Γ, ℕ, A' ⊆ Γ, ℕ, A }}) by (eapply s_ctx_eq_sub; eauto).
  assert (HZ'' : {{ Γ ⊢ MZ' : A'[Id,,zero] }}).
  { eapply s_conv; [ exact HZ' | eapply s_sub_typ_eq; eauto | eapply s_sub_typ; eauto ]. }
  assert (HS'' : {{ Γ, ℕ, A' ⊢ MS' : A'[Wk∘Wk,,succ #1] }}).
  { assert (Hcn' : {{ ⊢ Γ, ℕ, A' }}) by eauto using wf_ctx_extend.
    pose proof (s_ms_sub _ _ Hcn') as Hms.
    eapply s_conv; [ eapply ctx_sub_exp; [ exact HS' | exact Hsub ] | eapply s_sub_typ_eq; eauto | eapply s_sub_typ; eauto ]. }
  assert (Hid : {{ Γ ⊢s Id,,M' ≈ Id,,M : Γ, ℕ }}).
  { eapply s_id_ext_eq; eauto using wf_exp_eq_sym, s_nat_ty. }
  eapply s_conv; [ eapply wf_natrec; eauto | | ].
  - eapply s_sub_cong_typ with (Δ := {{{ Γ, ℕ }}}); eauto using s_sub_id_ext, s_nat_ty, wf_exp_eq_sym.
  - eapply s_sub_typ_id_ext with (A := {{{ ℕ }}}) (i := 0); eauto using s_nat_ty.
Qed.

Lemma s_nat_sub_sub : forall Γ Δ Δ' σ τ,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢s τ : Δ' }} -> {{ Γ ⊢ ℕ[τ][σ] ≈ ℕ : Type@0 }}.
Proof.
  intros. eapply wf_exp_eq_trans; [ eapply s_sub_typ_eq; eauto using wf_exp_eq_nat_sub, s_sub_ctx_r | ].
  eapply wf_exp_eq_nat_sub; eauto.
Qed.

Lemma s_ms_comp_eq : forall Γ i A M R,
    {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Γ ⊢ M : ℕ }} -> {{ Γ ⊢ R : A[Id,,M] }} ->
    {{ Γ ⊢s (Wk∘Wk,,succ #1)∘(Id,,M,,R) ≈ Id,,succ M : Γ, ℕ }}.
Proof.
  intros * HA HM HR.
  assert (Hc : {{ ⊢ Γ }}) by eauto using s_exp_ctx.
  assert (Hn : {{ Γ ⊢ ℕ : Type@0 }}) by (eapply s_nat_ty; auto).
  assert (Hcn : {{ ⊢ Γ, ℕ }}) by eauto using wf_ctx_extend.
  assert (Hidm : {{ Γ ⊢s Id,,M : Γ, ℕ }}) by (eapply s_sub_id_ext; eauto).
  assert (Hτ : {{ Γ ⊢s Id,,M,,R : Γ, ℕ, A }}) by (eapply s_sub_extend with (A' := {{{ A[Id,,M] }}}) (i := i); eauto using exp_eq_refl, s_sub_typ).
  assert (Hcna : {{ ⊢ Γ, ℕ, A }}) by eauto using wf_ctx_extend.
  assert (Hww : {{ Γ, ℕ, A ⊢s Wk∘Wk : Γ }}) by eauto using wf_sub_compose, wf_sub_weaken.
  assert (Hid : {{ Γ ⊢s Id : Γ }}) by (eapply wf_sub_id; auto).
  assert (E1 : {{ Γ ⊢s (Wk∘Wk)∘(Id,,M,,R) ≈ Id : Γ }}).
  { s_strans {{{ Wk∘(Wk∘(Id,,M,,R)) }}}.
    - eapply wf_sub_eq_compose_assoc; eauto using wf_sub_weaken.
    - s_strans {{{ Wk∘(Id,,M) }}}.
      + eapply wf_sub_eq_compose_cong; [ eapply wf_sub_eq_p_extend with (A := A); eauto | eapply sub_eq_refl; eauto using wf_sub_weaken ].
      + eapply wf_sub_eq_p_extend with (A := {{{ ℕ }}}); eauto using s_conv_nat_sub'. }
  assert (E2 : {{ Γ ⊢ (succ #1)[Id,,M,,R] ≈ succ M : ℕ }}).
  { eapply wf_exp_eq_trans; [ eapply wf_exp_eq_succ_sub; eauto; eapply s_nat_var1; auto | ].
    eapply wf_exp_eq_succ_cong.
    eapply wf_exp_eq_trans with (M' := {{{ #0[Id,,M] }}}).
    - eapply s_conv_eq; [ eapply wf_exp_eq_var_S_sub with (A := A) (i := i) (B := {{{ ℕ[Wk] }}}); eauto using ctx_lookup | | eauto ].
      eapply s_nat_sub_sub; eauto using wf_sub_weaken.
    - eapply s_conv_eq_nat_sub with (σ := {{{ Id }}}); [ eauto | ].
      eapply wf_exp_eq_var_0_sub with (A := {{{ ℕ }}}) (i := 0); eauto using s_conv_nat_sub'. }
  assert (Hsucc : {{ Γ, ℕ, A ⊢ succ #1 : ℕ[Wk∘Wk] }}).
  { eapply s_conv_nat_sub'; eauto. eapply wf_succ. eapply s_nat_var1; auto. }
  s_strans {{{ ((Wk∘Wk)∘(Id,,M,,R)),,(succ #1)[Id,,M,,R] }}}.
  - eapply wf_sub_eq_extend_compose with (Γ'' := Γ) (A := {{{ ℕ }}}) (i := 0); eauto.
  - eapply s_sub_ext_eq with (i := 0) (σ := {{{ (Wk∘Wk)∘(Id,,M,,R) }}}) (σ' := {{{ Id }}}); eauto using wf_sub_compose.
    eapply s_conv_eq_nat_sub'; eauto.
Qed.

Lemma s_natrec_beta_succ_rhs : forall Γ i A MZ MS M,
  {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Γ ⊢ MZ : A[Id,,zero] }} ->
  {{ Γ, ℕ, A ⊢ MS : A[Wk∘Wk,,succ #1] }} -> {{ Γ ⊢ M : ℕ }} ->
  {{ Γ ⊢ MS[Id,,M,,rec M return A | zero -> MZ | succ -> MS end] : A[Id,,succ M] }}.
Proof.
  intros * HA HZ HS HM.
  assert (Hc : {{ ⊢ Γ }}) by eauto using s_exp_ctx.
  assert (HR : {{ Γ ⊢ rec M return A | zero -> MZ | succ -> MS end : A[Id,,M] }}) by (eapply wf_natrec; eauto).
  assert (Hn : {{ Γ ⊢ ℕ : Type@0 }}) by (eapply s_nat_ty; auto).
  assert (Hcn : {{ ⊢ Γ, ℕ }}) by eauto using wf_ctx_extend.
  assert (Hidm : {{ Γ ⊢s Id,,M : Γ, ℕ }}) by (eapply s_sub_id_ext; eauto).
  assert (Hτ : {{ Γ ⊢s Id,,M,,rec M return A | zero -> MZ | succ -> MS end : Γ, ℕ, A }}).
  { eapply s_sub_extend with (A' := {{{ A[Id,,M] }}}) (i := i); eauto using exp_eq_refl, s_sub_typ. }
  assert (Hcna : {{ ⊢ Γ, ℕ, A }}) by eauto using wf_ctx_extend.
  pose proof (s_ms_sub _ _ Hcna) as Hρ.
  assert (HE := s_ms_comp_eq _ _ _ _ _ HA HM HR).
  eapply s_conv; [ eapply wf_exp_sub; eauto | | eapply s_sub_typ_id_ext with (A := {{{ ℕ }}}) (i := 0); eauto using wf_succ ].
  eapply wf_exp_eq_trans; [ eapply wf_exp_eq_sym; eapply s_sub_comp_eq; eauto | ].
  eapply s_sub_eq_typ; eauto using wf_sub_compose.
Qed.

Lemma s_conv_eq_nat_sub2 : forall Γ Δ Δ' σ τ M M',
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢s τ : Δ' }} -> {{ Γ ⊢ M ≈ M' : ℕ[τ][σ] }} -> {{ Γ ⊢ M ≈ M' : ℕ }}.
Proof.
  intros. eapply s_conv_eq; eauto using s_nat_sub_sub, s_nat_ty, s_sub_ctx_l.
Qed.

Lemma s_wk_q : forall Γ Δ σ A B i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ B ≈ A[σ] : Type@i }} -> {{ Γ ⊢ B : Type@i }} ->
    {{ Γ, B ⊢s Wk∘(q σ) ≈ σ∘Wk : Δ }}.
Proof.
  intros. eapply wf_sub_eq_p_extend with (A := A); eauto using wf_sub_compose, wf_sub_weaken, s_var0_typ.
  eapply wf_sub_compose; eauto. eapply wf_sub_weaken. eauto using wf_ctx_extend, s_sub_ctx_l.
Qed.

Lemma s_qq_var1 : forall Γ Δ σ A i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ, ℕ ⊢ A : Type@i }} ->
    {{ Γ, ℕ, A[q σ] ⊢ #1[q (q σ)] ≈ #1 : ℕ }}.
Proof.
  intros * Hσ HA.
  assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
  assert (Hd : {{ ⊢ Δ }}) by eauto using s_sub_ctx_r.
  assert (Hn : {{ Δ ⊢ ℕ : Type@0 }}) by (eapply s_nat_ty; auto).
  assert (Hnγ : {{ Γ ⊢ ℕ : Type@0 }}) by (eapply s_nat_ty; auto).
  assert (Hcn : {{ ⊢ Γ, ℕ }}) by eauto using wf_ctx_extend.
  assert (Hq : {{ Γ, ℕ ⊢s q σ : Δ, ℕ }}).
  { eapply s_q_typ; eauto. eapply wf_exp_eq_sym. eapply wf_exp_eq_nat_sub; eauto. }
  assert (HAq : {{ Γ, ℕ ⊢ A[q σ] : Type@i }}) by (eapply s_sub_typ; eauto).
  assert (Hcna : {{ ⊢ Γ, ℕ, A[q σ] }}) by eauto using wf_ctx_extend.
  assert (Hqq : {{ Γ, ℕ, A[q σ] ⊢s q (q σ) : Δ, ℕ, A }}) by (eapply s_q_typ_refl; eauto).
  assert (Hw : {{ Γ, ℕ, A[q σ] ⊢s Wk : Γ, ℕ }}) by (eapply wf_sub_weaken; auto).
  assert (Hqw : {{ Γ, ℕ, A[q σ] ⊢s (q σ)∘Wk : Δ, ℕ }}) by (eapply wf_sub_compose; eauto).
  assert (H0 : {{ Γ, ℕ, A[q σ] ⊢ #0 : A[(q σ)∘Wk] }}) by (eapply s_var0_typ; eauto using exp_eq_refl, s_sub_typ).
  assert (Hwk2 : {{ Γ, ℕ, A[q σ] ⊢s Wk : Γ, ℕ }}) by exact Hw.
  assert (Ha : {{ Γ, ℕ, A[q σ] ⊢ #1[q (q σ)] ≈ #0[(q σ)∘Wk] : ℕ }}).
  { eapply s_conv_eq_nat_sub2 with (σ := {{{ (q σ)∘Wk }}}) (τ := {{{ Wk }}}); [ exact Hqw | eapply wf_sub_weaken; eauto using wf_ctx_extend | ].
    eapply wf_exp_eq_var_S_sub with (σ := {{{ (q σ)∘Wk }}}) (A := A) (i := i) (M := {{{ #0 }}}) (x := 0) (B := {{{ ℕ[Wk] }}}); eauto using ctx_lookup. }
  assert (Hb : {{ Γ, ℕ, A[q σ] ⊢ #0[(q σ)∘Wk] ≈ #0[q σ][Wk] : ℕ }}).
  { eapply s_conv_eq_nat_sub2 with (σ := {{{ (q σ)∘Wk }}}) (τ := {{{ Wk }}}); [ exact Hqw | eapply wf_sub_weaken; eauto using wf_ctx_extend | ].
    eapply wf_exp_eq_sub_compose with (Γ' := {{{ Γ, ℕ }}}) (Γ'' := {{{ Δ, ℕ }}}); eauto.
    eapply wf_vlookup; eauto using ctx_lookup, wf_ctx_extend. }
  assert (Hv0 : {{ Γ, ℕ ⊢ #0[q σ] ≈ #0 : ℕ[σ∘Wk] }}).
  { assert (Hcn' : {{ Γ, ℕ ⊢ #0 : ℕ[σ∘Wk] }}).
    { eapply s_conv_nat_sub'; [ eapply wf_sub_compose; eauto using wf_sub_weaken | ].
      eapply s_conv_nat_sub with (σ := {{{ Wk }}}); eauto using wf_sub_weaken.
      eapply wf_vlookup; eauto using ctx_lookup. }
    eapply wf_exp_eq_var_0_sub with (A := {{{ ℕ }}}) (i := 0) (σ := {{{ σ∘Wk }}}); eauto using wf_sub_compose, wf_sub_weaken. }
  assert (Hc' : {{ Γ, ℕ, A[q σ] ⊢ #0[q σ][Wk] ≈ #0[Wk] : ℕ }}).
  { eapply s_conv_eq_nat_sub2 with (σ := {{{ Wk }}}) (τ := {{{ σ∘Wk }}}); [ exact Hw | eapply wf_sub_compose; eauto using wf_sub_weaken | ].
    eapply wf_exp_eq_sub_cong with (Δ := {{{ Γ, ℕ }}}); [ exact Hv0 | eapply sub_eq_refl; exact Hw ]. }
  assert (Hd' : {{ Γ, ℕ, A[q σ] ⊢ #0[Wk] ≈ #1 : ℕ }}).
  { eapply s_conv_eq_nat_sub2 with (σ := {{{ Wk }}}) (τ := {{{ Wk }}}); [ exact Hw | eapply wf_sub_weaken; eauto | ].
    eapply wf_exp_eq_var_weaken; eauto using ctx_lookup. }
  eapply wf_exp_eq_trans; [ exact Ha | eapply wf_exp_eq_trans; [ exact Hb | eapply wf_exp_eq_trans; [ exact Hc' | exact Hd' ] ] ].
Qed.

Lemma s_natrec_qq : forall Γ Δ σ A i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ, ℕ ⊢ A : Type@i }} ->
    {{ Γ, ℕ, A[q σ] ⊢s (Wk∘Wk,,succ #1)∘(q (q σ)) ≈ (q σ)∘(Wk∘Wk,,succ #1) : Δ, ℕ }}.
Proof.
  intros * Hσ HA.
  assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
  assert (Hd : {{ ⊢ Δ }}) by eauto using s_sub_ctx_r.
  assert (Hn : {{ Δ ⊢ ℕ : Type@0 }}) by (eapply s_nat_ty; auto).
  assert (Hnγ : {{ Γ ⊢ ℕ : Type@0 }}) by (eapply s_nat_ty; auto).
  assert (Hcn : {{ ⊢ Γ, ℕ }}) by eauto using wf_ctx_extend.
  assert (Hq : {{ Γ, ℕ ⊢s q σ : Δ, ℕ }}).
  { eapply s_q_typ; eauto. eapply wf_exp_eq_sym. eapply wf_exp_eq_nat_sub; eauto. }
  assert (HAq : {{ Γ, ℕ ⊢ A[q σ] : Type@i }}) by (eapply s_sub_typ; eauto).
  assert (Hcna : {{ ⊢ Γ, ℕ, A[q σ] }}) by eauto using wf_ctx_extend.
  assert (Hqq : {{ Γ, ℕ, A[q σ] ⊢s q (q σ) : Δ, ℕ, A }}) by (eapply s_q_typ_refl; eauto).
  assert (Hw : {{ Γ, ℕ, A[q σ] ⊢s Wk : Γ, ℕ }}) by (eapply wf_sub_weaken; auto).
  assert (Hww : {{ Γ, ℕ, A[q σ] ⊢s Wk∘Wk : Γ }}) by (eapply wf_sub_compose; eauto using wf_sub_weaken).
  assert (Hcnd : {{ ⊢ Δ, ℕ }}) by eauto using wf_ctx_extend.
  assert (Hcnda : {{ ⊢ Δ, ℕ, A }}) by eauto using wf_ctx_extend.
  assert (Hwd : {{ Δ, ℕ, A ⊢s Wk : Δ, ℕ }}) by (eapply wf_sub_weaken; auto).
  assert (Hwd' : {{ Δ, ℕ ⊢s Wk : Δ }}) by (eapply wf_sub_weaken; auto).
  assert (Hms : {{ Γ, ℕ, A[q σ] ⊢s Wk∘Wk,,succ #1 : Γ, ℕ }}) by (eapply s_ms_sub; auto).
  assert (Hsucc : {{ Γ, ℕ, A[q σ] ⊢ succ #1 : ℕ[σ∘(Wk∘Wk)] }}).
  { eapply s_conv_nat_sub'; [ eapply wf_sub_compose; eauto | eapply wf_succ; eapply s_nat_var1; auto ]. }
  (* sub part *)
  assert (Q : {{ Γ, ℕ, A[q σ] ⊢s (Wk∘Wk)∘(q (q σ)) ≈ σ∘(Wk∘Wk) : Δ }}).
  { assert (Hwqq : {{ Γ, ℕ, A[q σ] ⊢s Wk∘(q (q σ)) ≈ (q σ)∘Wk : Δ, ℕ }}).
    { eapply s_wk_q with (A := A) (i := i); eauto using exp_eq_refl. }
    assert (Hwq : {{ Γ, ℕ ⊢s Wk∘(q σ) ≈ σ∘Wk : Δ }}).
    { eapply s_wk_q with (A := {{{ ℕ }}}) (i := 0); eauto using exp_eq_refl.
      eapply wf_exp_eq_sym. eapply wf_exp_eq_nat_sub; eauto. }
    assert (Hqw : {{ Γ, ℕ, A[q σ] ⊢s (q σ)∘Wk : Δ, ℕ }}) by (eapply wf_sub_compose; eauto).
    s_strans {{{ Wk∘(Wk∘(q (q σ))) }}}.
    - eapply wf_sub_eq_compose_assoc; eauto.
    - s_strans {{{ Wk∘((q σ)∘Wk) }}}.
      + eapply wf_sub_eq_compose_cong; [ exact Hwqq | eapply sub_eq_refl; exact Hwd' ].
      + s_strans {{{ (Wk∘(q σ))∘Wk }}}.
        * eapply wf_sub_eq_sym. eapply wf_sub_eq_compose_assoc; eauto.
        * s_strans {{{ (σ∘Wk)∘Wk }}}.
          -- eapply wf_sub_eq_compose_cong; [ eapply sub_eq_refl; exact Hw | exact Hwq ].
          -- eapply wf_sub_eq_compose_assoc; eauto using wf_sub_weaken. }
  assert (V : {{ Γ, ℕ, A[q σ] ⊢ (succ #1)[q (q σ)] ≈ succ #1 : ℕ }}).
  { eapply wf_exp_eq_trans; [ eapply wf_exp_eq_succ_sub; [ exact Hqq | eapply s_nat_var1; auto ] | ].
    eapply wf_exp_eq_succ_cong. eapply s_qq_var1; eauto. }
  s_strans {{{ (σ∘(Wk∘Wk)),,succ #1 }}}.
  - s_strans {{{ ((Wk∘Wk)∘(q (q σ))),,(succ #1)[q (q σ)] }}}.
    + eapply wf_sub_eq_extend_compose with (Γ' := {{{ Δ, ℕ, A }}}) (Γ'' := Δ) (A := {{{ ℕ }}}) (i := 0);
        [ eapply wf_sub_compose; eauto using wf_sub_weaken | exact Hn
        | eapply s_conv_nat_sub' with (σ := {{{ Wk∘Wk }}}) (Δ := Δ); [ eapply wf_sub_compose; eauto using wf_sub_weaken | eapply wf_succ; eapply s_nat_var1; exact Hcnda ]
        | exact Hqq ].
    + eapply s_sub_ext_eq with (i := 0) (σ := {{{ (Wk∘Wk)∘(q (q σ)) }}}) (σ' := {{{ σ∘(Wk∘Wk) }}});
        [ eapply wf_sub_compose; [ exact Hqq | eapply wf_sub_compose; [ exact Hwd | exact Hwd' ] ]
        | eapply wf_sub_compose; [ exact Hww | exact Hσ ]
        | exact Q | exact Hn
        | eapply s_conv_eq_nat_sub'; [ eapply wf_sub_compose; [ exact Hww | exact Hσ ] | exact V ] ].
  - eapply wf_sub_eq_sym. eapply s_q_comp_ext with (A := {{{ ℕ }}}) (i := 0) (Γ1 := Γ); eauto.
Qed.

Lemma s_natrec_sub_rhs : forall Γ Δ σ i A MZ MS M,
  {{ Γ ⊢s σ : Δ }} -> {{ Δ, ℕ ⊢ A : Type@i }} -> {{ Δ ⊢ MZ : A[Id,,zero] }} ->
  {{ Δ, ℕ, A ⊢ MS : A[Wk∘Wk,,succ #1] }} -> {{ Δ ⊢ M : ℕ }} ->
  {{ Γ ⊢ rec M[σ] return A[q σ] | zero -> MZ[σ] | succ -> MS[q (q σ)] end : A[σ,,M[σ]] }}.
Proof.
  intros * Hσ HA HZ HS HM.
  assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
  assert (Hd : {{ ⊢ Δ }}) by eauto using s_sub_ctx_r.
  assert (Hn : {{ Δ ⊢ ℕ : Type@0 }}) by (eapply s_nat_ty; auto).
  assert (Hnγ : {{ Γ ⊢ ℕ : Type@0 }}) by (eapply s_nat_ty; auto).
  assert (Hcn : {{ ⊢ Γ, ℕ }}) by eauto using wf_ctx_extend.
  assert (Hq : {{ Γ, ℕ ⊢s q σ : Δ, ℕ }}).
  { eapply s_q_typ; eauto. eapply wf_exp_eq_sym. eapply wf_exp_eq_nat_sub; eauto. }
  assert (HAq : {{ Γ, ℕ ⊢ A[q σ] : Type@i }}) by (eapply s_sub_typ; eauto).
  assert (Hcna : {{ ⊢ Γ, ℕ, A[q σ] }}) by eauto using wf_ctx_extend.
  assert (Hqq : {{ Γ, ℕ, A[q σ] ⊢s q (q σ) : Δ, ℕ, A }}) by (eapply s_q_typ_refl; eauto).
  assert (Hcnd : {{ ⊢ Δ, ℕ }}) by eauto using wf_ctx_extend.
  assert (Hcnda : {{ ⊢ Δ, ℕ, A }}) by eauto using wf_ctx_extend.
  assert (Hms : {{ Γ, ℕ, A[q σ] ⊢s Wk∘Wk,,succ #1 : Γ, ℕ }}) by (eapply s_ms_sub; auto).
  assert (Hms' : {{ Δ, ℕ, A ⊢s Wk∘Wk,,succ #1 : Δ, ℕ }}) by (eapply s_ms_sub; auto).
  assert (Hzs : {{ Γ ⊢ zero : ℕ[σ] }}).
  { eapply s_conv_nat_sub'; eauto. eapply wf_zero; auto. }
  assert (HZs : {{ Γ ⊢ MZ[σ] : A[q σ][Id,,zero] }}).
  { eapply s_conv; [ eapply wf_exp_sub; eassumption | | eapply s_sub_typ_id_ext with (A := {{{ ℕ }}}) (i := 0); eauto using wf_zero ].
    eapply wf_exp_eq_trans; [ eapply s_comp_idext with (B := {{{ ℕ }}}) (j := 0); eauto using wf_zero | ].
    eapply wf_exp_eq_trans with (M' := {{{ A[σ,,zero] }}}).
    - eapply s_sub_cong_typ with (Δ := {{{ Δ, ℕ }}}); [ eapply s_sub_ext_self; eauto using wf_zero | | eapply exp_eq_refl; eauto ].
      eapply s_sub_ext_eq with (i := 0) (σ := {{{ σ }}}) (σ' := {{{ σ }}}); [ exact Hσ | exact Hσ | eapply sub_eq_refl; exact Hσ | exact Hn | ].
      eapply s_conv_eq_nat_sub'; [ exact Hσ | eapply wf_exp_eq_zero_sub; eauto ].
    - eapply wf_exp_eq_sym. eapply s_q_idext with (A := {{{ ℕ }}}) (i := 0); eauto. }
  assert (HSs : {{ Γ, ℕ, A[q σ] ⊢ MS[q (q σ)] : A[q σ][Wk∘Wk,,succ #1] }}).
  { eapply s_conv; [ eapply wf_exp_sub; [ exact Hqq | exact HS ] | | eapply s_sub_typ; [ exact Hms | eapply s_sub_typ; eauto ] ].
    eapply wf_exp_eq_trans; [ eapply wf_exp_eq_sym; eapply s_sub_comp_eq with (Γ' := {{{ Δ, ℕ, A }}}) (Γ'' := {{{ Δ, ℕ }}}); eauto | ].
    eapply wf_exp_eq_trans; [ eapply s_sub_eq_typ with (σ := {{{ (Wk∘Wk,,succ #1)∘(q (q σ)) }}}) (σ' := {{{ (q σ)∘(Wk∘Wk,,succ #1) }}}) (Δ := {{{ Δ, ℕ }}}); eauto using wf_sub_compose, s_natrec_qq | ].
    eapply s_sub_comp_eq with (Γ' := {{{ Γ, ℕ }}}) (Γ'' := {{{ Δ, ℕ }}}); eauto. }
  assert (HMs : {{ Γ ⊢ M[σ] : ℕ }}) by (eapply s_sub_exp_nat; eauto).
  eapply s_conv; [ eapply wf_natrec; eauto | | eapply s_sub_typ; eauto using s_sub_ext_self ].
  eapply s_q_idext with (A := {{{ ℕ }}}) (i := 0); eauto using s_conv_nat_sub'.
Qed.

(* ======== SynEq.v ======== *)
From Coq Require Import List Arith Lia.
From Mctt.Core.Syntactic Require Import System.
Generalizable All Variables.

Lemma s_eqctx_vars : forall Γ A i,
    {{ Γ ⊢ A : Type@i }} ->
    {{ Γ, A, A[Wk] ⊢ A[Wk∘Wk] : Type@i }} /\ {{ Γ, A, A[Wk] ⊢ #1 : A[Wk∘Wk] }} /\ {{ Γ, A, A[Wk] ⊢ #0 : A[Wk∘Wk] }}.
Proof.
  intros * HA.
  assert (H1 : {{ ⊢ Γ, A }}) by eauto using wf_ctx_extend, s_exp_ctx.
  assert (H2 : {{ Γ, A ⊢ A[Wk] : Type@i }}) by eauto using s_wk_typ.
  assert (H3 : {{ ⊢ Γ, A, A[Wk] }}) by eauto using wf_ctx_extend.
  assert (H4 : {{ Γ, A, A[Wk] ⊢ A[Wk∘Wk] : Type@i }}).
  { eapply s_sub_typ; eauto using wf_sub_compose, wf_sub_weaken. }
  assert (H5 : {{ Γ, A, A[Wk] ⊢ A[Wk][Wk] ≈ A[Wk∘Wk] : Type@i }}).
  { eapply wf_exp_eq_sym. eapply s_sub_comp_eq; eauto using wf_sub_weaken. }
  repeat split; auto; eapply s_conv; eauto; eapply wf_vlookup; eauto using ctx_lookup.
Qed.

Lemma s_ext_typ : forall Γ Δ σ A M1 i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ M1 : A[σ] }} -> {{ Γ ⊢s σ,,M1 : Δ, A }}.
Proof. intros. eapply wf_sub_extend; eauto. Qed.

Lemma s_ext2_typ : forall Γ Δ σ A M1 M2 i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ M1 : A[σ] }} -> {{ Γ ⊢ M2 : A[σ] }} ->
    {{ Γ ⊢s σ,,M1,,M2 : Δ, A, A[Wk] }}.
Proof.
  intros. assert (Hs1 : {{ Γ ⊢s σ,,M1 : Δ, A }}) by (eapply s_ext_typ; eauto).
  assert (Hc : {{ ⊢ Δ, A }}) by eauto using wf_ctx_extend, s_sub_ctx_r.
  eapply s_sub_extend with (A' := {{{ A[σ] }}}) (i := i); eauto using s_wk_typ.
  - eapply wf_exp_eq_sym. eapply s_wk_ext_typ_eq; eauto.
Qed.

Lemma s_ext2_comp : forall Γ Δ σ A M1 M2 i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ M1 : A[σ] }} -> {{ Γ ⊢ M2 : A[σ] }} ->
    {{ Γ ⊢s (Wk∘Wk)∘(σ,,M1,,M2) ≈ σ : Δ }}.
Proof.
  intros * Hσ HA H1 H2.
  assert (Hs1 : {{ Γ ⊢s σ,,M1 : Δ, A }}) by (eapply s_ext_typ; eauto).
  assert (Hs2 : {{ Γ ⊢s σ,,M1,,M2 : Δ, A, A[Wk] }}) by (eapply s_ext2_typ; eauto).
  assert (Hc : {{ ⊢ Δ, A }}) by eauto using wf_ctx_extend, s_sub_ctx_r.
  assert (HAw : {{ Δ, A ⊢ A[Wk] : Type@i }}) by eauto using s_wk_typ.
  assert (Hc2 : {{ ⊢ Δ, A, A[Wk] }}) by eauto using wf_ctx_extend.
  assert (HM2 : {{ Γ ⊢ M2 : A[Wk][σ,,M1] }}).
  { eapply s_conv; [ exact H2 | eapply wf_exp_eq_sym; eapply s_wk_ext_typ_eq; eauto | eapply s_sub_typ; eauto using s_wk_typ ]. }
  s_strans {{{ Wk∘(Wk∘(σ,,M1,,M2)) }}}.
  - eapply wf_sub_eq_compose_assoc; eauto using wf_sub_weaken.
  - s_strans {{{ Wk∘(σ,,M1) }}}.
    + eapply wf_sub_eq_compose_cong; [ eapply wf_sub_eq_p_extend with (A := {{{ A[Wk] }}}); eauto | eapply sub_eq_refl; eauto using wf_sub_weaken ].
    + eapply wf_sub_eq_p_extend with (A := A); eauto.
Qed.

Lemma s_ext2_wk2_eq : forall Γ Δ σ A M1 M2 i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ M1 : A[σ] }} -> {{ Γ ⊢ M2 : A[σ] }} ->
    {{ Γ ⊢ A[Wk∘Wk][σ,,M1,,M2] ≈ A[σ] : Type@i }}.
Proof.
  intros * Hσ HA H1 H2.
  assert (Hs2 : {{ Γ ⊢s σ,,M1,,M2 : Δ, A, A[Wk] }}) by (eapply s_ext2_typ; eauto).
  assert (Hc : {{ ⊢ Δ, A }}) by eauto using wf_ctx_extend, s_sub_ctx_r.
  assert (HAw : {{ Δ, A ⊢ A[Wk] : Type@i }}) by eauto using s_wk_typ.
  assert (Hc2 : {{ ⊢ Δ, A, A[Wk] }}) by eauto using wf_ctx_extend.
  eapply wf_exp_eq_trans; [ eapply wf_exp_eq_sym; eapply s_sub_comp_eq with (Γ' := {{{ Δ, A, A[Wk] }}}) (Γ'' := Δ); eauto using wf_sub_compose, wf_sub_weaken | ].
  eapply s_sub_eq_typ; eauto using wf_sub_compose, wf_sub_weaken, s_ext2_comp.
Qed.

Lemma s_ext2_var1 : forall Γ Δ σ A M1 M2 i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ M1 : A[σ] }} -> {{ Γ ⊢ M2 : A[σ] }} ->
    {{ Γ ⊢ #1[σ,,M1,,M2] ≈ M1 : A[σ] }}.
Proof.
  intros * Hσ HA H1 H2.
  assert (Hs1 : {{ Γ ⊢s σ,,M1 : Δ, A }}) by (eapply s_ext_typ; eauto).
  assert (Hc : {{ ⊢ Δ, A }}) by eauto using wf_ctx_extend, s_sub_ctx_r.
  assert (HAw : {{ Δ, A ⊢ A[Wk] : Type@i }}) by eauto using s_wk_typ.
  assert (HM2 : {{ Γ ⊢ M2 : A[Wk][σ,,M1] }}).
  { eapply s_conv; [ exact H2 | eapply wf_exp_eq_sym; eapply s_wk_ext_typ_eq; eauto | eapply s_sub_typ; eauto ]. }
  eapply wf_exp_eq_trans.
  - eapply s_conv_eq; [ eapply wf_exp_eq_var_S_sub with (A := {{{ A[Wk] }}}) (i := i) (M := M2) (x := 0) (B := {{{ A[Wk] }}}) (σ := {{{ σ,,M1 }}}); eauto using ctx_lookup | | eauto using s_sub_typ ].
    eapply s_wk_ext_typ_eq; eauto.
  - eapply wf_exp_eq_var_0_sub; eauto.
Qed.

Lemma s_ext2_var0 : forall Γ Δ σ A M1 M2 i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ M1 : A[σ] }} -> {{ Γ ⊢ M2 : A[σ] }} ->
    {{ Γ ⊢ #0[σ,,M1,,M2] ≈ M2 : A[σ] }}.
Proof.
  intros * Hσ HA H1 H2.
  assert (Hs1 : {{ Γ ⊢s σ,,M1 : Δ, A }}) by (eapply s_ext_typ; eauto).
  assert (Hc : {{ ⊢ Δ, A }}) by eauto using wf_ctx_extend, s_sub_ctx_r.
  assert (HAw : {{ Δ, A ⊢ A[Wk] : Type@i }}) by eauto using s_wk_typ.
  assert (HM2 : {{ Γ ⊢ M2 : A[Wk][σ,,M1] }}).
  { eapply s_conv; [ exact H2 | eapply wf_exp_eq_sym; eapply s_wk_ext_typ_eq; eauto | eapply s_sub_typ; eauto ]. }
  eapply s_conv_eq; [ eapply wf_exp_eq_var_0_sub with (A := {{{ A[Wk] }}}) (i := i) (σ := {{{ σ,,M1 }}}); eauto | eapply s_wk_ext_typ_eq; eauto | eauto using s_sub_typ ].
Qed.

Lemma s_ext2_eq : forall Γ Δ σ A M1 M2 i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ M1 : A[σ] }} -> {{ Γ ⊢ M2 : A[σ] }} ->
    {{ Γ ⊢ (Eq A[Wk∘Wk] #1 #0)[σ,,M1,,M2] ≈ Eq A[σ] M1 M2 : Type@i }}.
Proof.
  intros * Hσ HA H1 H2.
  assert (Hs2 : {{ Γ ⊢s σ,,M1,,M2 : Δ, A, A[Wk] }}) by (eapply s_ext2_typ; eauto).
  destruct (s_eqctx_vars _ _ _ HA) as (V0 & V1 & V2).
  assert (Hw : {{ Γ ⊢ A[Wk∘Wk][σ,,M1,,M2] ≈ A[σ] : Type@i }}) by (eapply s_ext2_wk2_eq; eauto).
  eapply wf_exp_eq_trans; [ eapply wf_exp_eq_eq_sub; eauto | ].
  eapply wf_exp_eq_eq_cong; [ exact Hw | | ].
  - eapply s_conv_eq; [ eapply s_ext2_var1; eauto | eapply wf_exp_eq_sym; exact Hw | eapply s_sub_typ; eauto using s_sub_typ ].
  - eapply s_conv_eq; [ eapply s_ext2_var0; eauto | eapply wf_exp_eq_sym; exact Hw | eapply s_sub_typ; eauto using s_sub_typ ].
Qed.

Lemma s_eqrec_sub_typ : forall Γ Δ σ A M1 M2 N i,
  {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ M1 : A[σ] }} -> {{ Γ ⊢ M2 : A[σ] }} ->
  {{ Γ ⊢ N : Eq A[σ] M1 M2 }} ->
  {{ Γ ⊢s σ,,M1,,M2,,N : Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros * Hσ HA H1 H2 HN.
  assert (Hs2 : {{ Γ ⊢s σ,,M1,,M2 : Δ, A, A[Wk] }}) by (eapply s_ext2_typ; eauto).
  destruct (s_eqctx_vars _ _ _ HA) as (V0 & V1 & V2).
  assert (HE : {{ Δ, A, A[Wk] ⊢ Eq A[Wk∘Wk] #1 #0 : Type@i }}) by (eapply wf_eq; eauto).
  eapply s_sub_extend with (A' := {{{ Eq A[σ] M1 M2 }}}) (i := i); eauto.
  eapply wf_exp_eq_sym. eapply s_ext2_eq; eauto.
Qed.

Lemma s_conv_id : forall Γ A M i, {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ M : A }} -> {{ Γ ⊢ M : A[Id] }}.
Proof.
  intros. eapply s_conv; eauto using wf_exp_eq_sym, s_sub_id_eq.
  eapply s_sub_typ; eauto using wf_sub_id, s_exp_ctx.
Qed.

Lemma s_wk_id_ext : forall Γ A M i,
    {{ Γ ⊢ M : A }} -> {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ A[Wk][Id,,M] ≈ A : Type@i }}.
Proof.
  intros. eapply wf_exp_eq_trans; [ eapply s_wk_ext_typ_eq with (A := A) (i := i); eauto using wf_sub_id, s_exp_ctx, s_conv_id | ].
  eapply s_sub_id_eq; auto.
Qed.

Lemma s_ext2_eq_id : forall Γ A M1 M2 i,
    {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ M1 : A }} -> {{ Γ ⊢ M2 : A }} ->
    {{ Γ ⊢ (Eq A[Wk∘Wk] #1 #0)[Id,,M1,,M2] ≈ Eq A M1 M2 : Type@i }}.
Proof.
  intros.
  assert (Hc : {{ ⊢ Γ }}) by eauto using s_exp_ctx.
  eapply wf_exp_eq_trans; [ eapply s_ext2_eq with (σ := {{{ Id }}}); eauto using wf_sub_id, s_conv_id | ].
  eapply wf_exp_eq_eq_cong; [ eapply s_sub_id_eq; auto | eapply exp_eq_refl; eapply s_conv_id; eauto | eapply exp_eq_refl; eapply s_conv_id; eauto ].
Qed.

Lemma s_eqrec_id_typ : forall Γ A M1 M2 N i,
  {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ M1 : A }} -> {{ Γ ⊢ M2 : A }} -> {{ Γ ⊢ N : Eq A M1 M2 }} ->
  {{ Γ ⊢s Id,,M1,,M2,,N : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros * HA H1 H2 HN.
  assert (Hc : {{ ⊢ Γ }}) by eauto using s_exp_ctx.
  assert (HE : {{ Γ ⊢ Eq A M1 M2 : Type@i }}) by (eapply wf_eq; eauto).
  assert (Hs2 : {{ Γ ⊢s Id,,M1,,M2 : Γ, A, A[Wk] }}) by (eapply s_ext2_typ; eauto using wf_sub_id, s_conv_id).
  destruct (s_eqctx_vars _ _ _ HA) as (V0 & V1 & V2).
  eapply s_sub_extend with (A' := {{{ Eq A M1 M2 }}}) (i := i); eauto.
  - eapply wf_eq; eauto.
  - eapply wf_exp_eq_sym. eapply s_ext2_eq_id; eauto.
Qed.

Lemma s_ext_comp_cong : forall Γ Δ Δ0 τ ρ ρ' N N' X k,
    {{ Γ ⊢s τ : Δ }} -> {{ Δ ⊢s ρ : Δ0 }} -> {{ Δ0 ⊢ X : Type@k }} -> {{ Δ ⊢ N : X[ρ] }} ->
    {{ Γ ⊢s ρ∘τ ≈ ρ' : Δ0 }} -> {{ Γ ⊢s ρ' : Δ0 }} -> {{ Γ ⊢ N[τ] ≈ N' : X[ρ'] }} ->
    {{ Γ ⊢s (ρ,,N)∘τ ≈ ρ',,N' : Δ0, X }}.
Proof.
  intros.
  s_strans {{{ (ρ∘τ),,N[τ] }}}.
  - eapply wf_sub_eq_extend_compose with (Γ'' := Δ0); eauto.
  - eapply s_sub_ext_eq with (i := k) (σ := {{{ ρ∘τ }}}) (σ' := {{{ ρ' }}}); eauto using wf_sub_compose.
Qed.

Lemma s_eqrec_sub_lhs_sub_eq : forall Γ Δ σ i A M1 M2 N,
  {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Δ ⊢ M1 : A }} -> {{ Δ ⊢ M2 : A }} -> {{ Δ ⊢ N : Eq A M1 M2 }} ->
  {{ Γ ⊢s (Id,,M1,,M2,,N)∘σ ≈ σ,,M1[σ],,M2[σ],,N[σ] : Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros * Hσ HA H1 H2 HN.
  assert (Hc : {{ ⊢ Δ }}) by eauto using s_sub_ctx_r.
  assert (Hid : {{ Δ ⊢s Id : Δ }}) by (eapply wf_sub_id; auto).
  assert (H1' : {{ Γ ⊢ M1[σ] : A[σ] }}) by (eapply wf_exp_sub; eauto).
  assert (H2' : {{ Γ ⊢ M2[σ] : A[σ] }}) by (eapply wf_exp_sub; eauto).
  assert (Hr1 : {{ Δ ⊢s Id,,M1 : Δ, A }}) by (eapply s_sub_id_ext; eauto).
  assert (Hr2 : {{ Δ ⊢s Id,,M1,,M2 : Δ, A, A[Wk] }}) by (eapply s_ext2_typ; eauto using s_conv_id).
  assert (Hr1' : {{ Γ ⊢s σ,,M1[σ] : Δ, A }}) by (eapply s_ext_typ; eauto).
  assert (Hr2' : {{ Γ ⊢s σ,,M1[σ],,M2[σ] : Δ, A, A[Wk] }}) by (eapply s_ext2_typ; eauto).
  destruct (s_eqctx_vars _ _ _ HA) as (V0 & V1 & V2).
  assert (HAw : {{ Δ, A ⊢ A[Wk] : Type@i }}) by (eapply s_wk_typ; eauto using wf_ctx_extend).
  assert (HE : {{ Δ, A, A[Wk] ⊢ Eq A[Wk∘Wk] #1 #0 : Type@i }}) by (eapply wf_eq; eauto).
  (* step 1 *)
  assert (S1 : {{ Γ ⊢s (Id,,M1)∘σ ≈ σ,,M1[σ] : Δ, A }}).
  { eapply s_ext_comp_cong with (X := A) (k := i); eauto.
    - eapply s_conv_id; eauto.
    - eapply wf_sub_eq_id_compose_right; eauto.
    - eapply exp_eq_refl; auto. }
  assert (S2 : {{ Γ ⊢s (Id,,M1,,M2)∘σ ≈ σ,,M1[σ],,M2[σ] : Δ, A, A[Wk] }}).
  { eapply s_ext_comp_cong with (X := {{{ A[Wk] }}}) (k := i); eauto.
    - eapply s_conv; [ exact H2 | eapply wf_exp_eq_sym; eapply s_wk_id_ext; eauto | eapply s_sub_typ; eauto ].
    - eapply s_conv_eq; [ eapply exp_eq_refl; exact H2' | eapply wf_exp_eq_sym; eapply s_wk_ext_typ_eq; eauto | eapply s_sub_typ; eauto ]. }
  assert (HNs : {{ Γ ⊢ N[σ] : Eq A[σ] M1[σ] M2[σ] }}).
  { eapply s_conv; [ eapply wf_exp_sub; eassumption | eapply wf_exp_eq_eq_sub; eauto | eapply wf_eq; eauto using s_sub_typ ]. }
  eapply s_ext_comp_cong with (X := {{{ Eq A[Wk∘Wk] #1 #0 }}}) (k := i); eauto.
  - eapply s_conv; [ exact HN | eapply wf_exp_eq_sym; eapply s_ext2_eq_id; eauto | eapply s_sub_typ; eauto ].
  - eapply s_conv_eq; [ eapply exp_eq_refl; exact HNs | eapply wf_exp_eq_sym; eapply s_ext2_eq; eauto | eapply s_sub_typ; eauto ].
Qed.

Lemma s_eqrec_sub_lhs_eq : forall Γ Δ σ i A M1 M2 j B N,
  {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Δ ⊢ M1 : A }} -> {{ Δ ⊢ M2 : A }} ->
  {{ Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊢ B : Type@j }} -> {{ Δ ⊢ N : Eq A M1 M2 }} ->
  {{ Γ ⊢ B[Id,,M1,,M2,,N][σ] ≈ B[σ,,M1[σ],,M2[σ],,N[σ]] : Type@j }}.
Proof.
  intros * Hσ HA H1 H2 HB HN.
  assert (Hρ : {{ Δ ⊢s Id,,M1,,M2,,N : Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}) by (eapply s_eqrec_id_typ; eauto).
  eapply wf_exp_eq_trans; [ eapply wf_exp_eq_sym; eapply s_sub_comp_eq; eauto | ].
  eapply s_sub_eq_typ; eauto using wf_sub_compose, s_eqrec_sub_lhs_sub_eq.
Qed.

(** q-related equalities *)
Lemma s_wk_qwk : forall Γ Δ σ A0 A1 B0 B1 i j,
  {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A0 : Type@i }} -> {{ Δ, A0 ⊢ A1 : Type@j }} ->
  {{ Γ ⊢ B0 ≈ A0[σ] : Type@i }} -> {{ Γ ⊢ B0 : Type@i }} ->
  {{ Γ, B0 ⊢ B1 ≈ A1[q σ] : Type@j }} -> {{ Γ, B0 ⊢ B1 : Type@j }} ->
  {{ Γ, B0, B1 ⊢s Wk∘((q σ)∘Wk) ≈ σ∘(Wk∘Wk) : Δ }}.
Proof.
  intros * Hσ HA0 HA1 HB0 HB0' HB1 HB1'.
  assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
  assert (Hq : {{ Γ, B0 ⊢s q σ : Δ, A0 }}) by (eapply s_q_typ; eauto).
  assert (Hcb : {{ ⊢ Γ, B0 }}) by eauto using wf_ctx_extend.
  assert (Hcbb : {{ ⊢ Γ, B0, B1 }}) by eauto using wf_ctx_extend.
  assert (Hw1 : {{ Γ, B0, B1 ⊢s Wk : Γ, B0 }}) by (eapply wf_sub_weaken; auto).
  assert (Hw0 : {{ Γ, B0 ⊢s Wk : Γ }}) by (eapply wf_sub_weaken; auto).
  assert (Hwd : {{ Δ, A0 ⊢s Wk : Δ }}) by (eapply wf_sub_weaken; eauto using wf_ctx_extend, s_sub_ctx_r).
  assert (Hwq : {{ Γ, B0 ⊢s Wk∘(q σ) ≈ σ∘Wk : Δ }}) by (eapply s_wk_q with (A := A0) (i := i); eauto).
  s_strans {{{ (Wk∘(q σ))∘Wk }}}.
  - eapply wf_sub_eq_sym. eapply wf_sub_eq_compose_assoc; eauto.
  - s_strans {{{ (σ∘Wk)∘Wk }}}.
    + eapply wf_sub_eq_compose_cong; [ eapply sub_eq_refl; exact Hw1 | exact Hwq ].
    + eapply wf_sub_eq_compose_assoc; eauto.
Qed.

Lemma s_qq_wkwk : forall Γ Δ σ A0 A1 B0 B1 i j,
  {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A0 : Type@i }} -> {{ Δ, A0 ⊢ A1 : Type@j }} ->
  {{ Γ ⊢ B0 ≈ A0[σ] : Type@i }} -> {{ Γ ⊢ B0 : Type@i }} ->
  {{ Γ, B0 ⊢ B1 ≈ A1[q σ] : Type@j }} -> {{ Γ, B0 ⊢ B1 : Type@j }} ->
  {{ Γ, B0, B1 ⊢s (Wk∘Wk)∘(q (q σ)) ≈ σ∘(Wk∘Wk) : Δ }}.
Proof.
  intros * Hσ HA0 HA1 HB0 HB0' HB1 HB1'.
  assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
  assert (Hq : {{ Γ, B0 ⊢s q σ : Δ, A0 }}) by (eapply s_q_typ; eauto).
  assert (Hqq : {{ Γ, B0, B1 ⊢s q (q σ) : Δ, A0, A1 }}) by (eapply s_q_typ; eauto).
  assert (Hcb : {{ ⊢ Γ, B0 }}) by eauto using wf_ctx_extend.
  assert (Hcbb : {{ ⊢ Γ, B0, B1 }}) by eauto using wf_ctx_extend.
  assert (Hcd : {{ ⊢ Δ, A0 }}) by eauto using wf_ctx_extend, s_sub_ctx_r.
  assert (Hcd' : {{ ⊢ Δ, A0, A1 }}) by eauto using wf_ctx_extend.
  assert (Hwd : {{ Δ, A0 ⊢s Wk : Δ }}) by (eapply wf_sub_weaken; auto).
  assert (Hwd' : {{ Δ, A0, A1 ⊢s Wk : Δ, A0 }}) by (eapply wf_sub_weaken; auto).
  assert (Hwqq : {{ Γ, B0, B1 ⊢s Wk∘(q (q σ)) ≈ (q σ)∘Wk : Δ, A0 }}).
  { eapply s_wk_q with (A := A1) (i := j); eauto. }
  assert (Hqw : {{ Γ, B0, B1 ⊢s (q σ)∘Wk : Δ, A0 }}) by (eapply wf_sub_compose; eauto using wf_sub_weaken).
  s_strans {{{ Wk∘(Wk∘(q (q σ))) }}}.
  - eapply wf_sub_eq_compose_assoc; eauto.
  - s_strans {{{ Wk∘((q σ)∘Wk) }}}.
    + eapply wf_sub_eq_compose_cong; [ exact Hwqq | eapply sub_eq_refl; exact Hwd ].
    + eapply s_wk_qwk; eauto.
Qed.


Lemma s_qq_var1_gen : forall Γ Δ σ A0 A1 B0 B1 i j,
  {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A0 : Type@i }} -> {{ Δ, A0 ⊢ A1 : Type@j }} ->
  {{ Γ ⊢ B0 ≈ A0[σ] : Type@i }} -> {{ Γ ⊢ B0 : Type@i }} ->
  {{ Γ, B0 ⊢ B1 ≈ A1[q σ] : Type@j }} -> {{ Γ, B0 ⊢ B1 : Type@j }} ->
  {{ Γ, B0, B1 ⊢ #1[q (q σ)] ≈ #1 : A0[σ∘(Wk∘Wk)] }}.
Proof.
  intros * Hσ HA0 HA1 HB0 HB0' HB1 HB1'.
  assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
  assert (Hd : {{ ⊢ Δ }}) by eauto using s_sub_ctx_r.
  assert (Hq : {{ Γ, B0 ⊢s q σ : Δ, A0 }}) by (eapply s_q_typ; eauto).
  assert (Hqq : {{ Γ, B0, B1 ⊢s q (q σ) : Δ, A0, A1 }}) by (eapply s_q_typ; eauto).
  assert (Hcb : {{ ⊢ Γ, B0 }}) by eauto using wf_ctx_extend.
  assert (Hcbb : {{ ⊢ Γ, B0, B1 }}) by eauto using wf_ctx_extend.
  assert (Hcd : {{ ⊢ Δ, A0 }}) by eauto using wf_ctx_extend.
  assert (Hw1 : {{ Γ, B0, B1 ⊢s Wk : Γ, B0 }}) by (eapply wf_sub_weaken; auto).
  assert (Hw0 : {{ Γ, B0 ⊢s Wk : Γ }}) by (eapply wf_sub_weaken; auto).
  assert (Hwd : {{ Δ, A0 ⊢s Wk : Δ }}) by (eapply wf_sub_weaken; auto).
  assert (Hqw : {{ Γ, B0, B1 ⊢s (q σ)∘Wk : Δ, A0 }}) by (eapply wf_sub_compose; eauto).
  assert (Hσw : {{ Γ, B0 ⊢s σ∘Wk : Δ }}) by (eapply wf_sub_compose; eauto).
  assert (Hwwσ : {{ Γ, B0, B1 ⊢s σ∘(Wk∘Wk) : Δ }}) by (eapply wf_sub_compose; [ eapply wf_sub_compose; [ exact Hw1 | exact Hw0 ] | exact Hσ ]).
  assert (HA0T : {{ Γ, B0, B1 ⊢ A0[σ∘(Wk∘Wk)] : Type@i }}) by (eapply s_sub_typ; eauto).
  assert (H0 : {{ Γ, B0, B1 ⊢ #0 : A1[(q σ)∘Wk] }}) by (eapply s_var0_typ; eauto).
  (* type equalities *)
  assert (TA : {{ Γ, B0, B1 ⊢ A0[Wk][(q σ)∘Wk] ≈ A0[σ∘(Wk∘Wk)] : Type@i }}).
  { eapply wf_exp_eq_trans; [ eapply wf_exp_eq_sym; eapply s_sub_comp_eq with (Γ' := {{{ Δ, A0 }}}); eauto | ].
    eapply s_sub_eq_typ; [ eapply wf_sub_compose; eauto | | exact HA0 ].
    eapply s_wk_qwk with (A0 := A0) (A1 := A1) (i := i) (j := j); eauto. }
  assert (TC : {{ Γ, B0, B1 ⊢ A0[σ∘Wk][Wk] ≈ A0[σ∘(Wk∘Wk)] : Type@i }}).
  { eapply wf_exp_eq_trans; [ eapply wf_exp_eq_sym; eapply s_sub_comp_eq with (Γ' := {{{ Γ, B0 }}}) (Γ'' := Δ); eauto | ].
    eapply s_sub_eq_typ; [ eapply wf_sub_compose; eauto | | exact HA0 ].
    eapply wf_sub_eq_compose_assoc; eauto. }
  assert (TD : {{ Γ, B0, B1 ⊢ B0[Wk][Wk] ≈ A0[σ∘(Wk∘Wk)] : Type@i }}).
  { eapply wf_exp_eq_trans with (M' := {{{ A0[σ][Wk][Wk] }}}).
    - eapply s_sub_typ_eq; [ exact Hw1 | ]. eapply s_sub_typ_eq; [ exact Hw0 | exact HB0 ].
    - eapply wf_exp_eq_trans with (M' := {{{ A0[σ∘Wk][Wk] }}}); [ | exact TC ].
      eapply s_sub_typ_eq; [ exact Hw1 | ].
      eapply wf_exp_eq_sym. eapply s_sub_comp_eq with (Γ' := Γ); eauto. }
  (* chain *)
  assert (Ha : {{ Γ, B0, B1 ⊢ #1[q (q σ)] ≈ #0[(q σ)∘Wk] : A0[σ∘(Wk∘Wk)] }}).
  { eapply s_conv_eq; [ | exact TA | exact HA0T ].
    eapply wf_exp_eq_var_S_sub with (σ := {{{ (q σ)∘Wk }}}) (A := A1) (i := j) (M := {{{ #0 }}}) (x := 0) (B := {{{ A0[Wk] }}}); eauto using ctx_lookup. }
  assert (Hb : {{ Γ, B0, B1 ⊢ #0[(q σ)∘Wk] ≈ #0[q σ][Wk] : A0[σ∘(Wk∘Wk)] }}).
  { eapply s_conv_eq; [ | exact TA | exact HA0T ].
    eapply wf_exp_eq_sub_compose with (Γ' := {{{ Γ, B0 }}}) (Γ'' := {{{ Δ, A0 }}}); eauto.
    eapply wf_vlookup; eauto using ctx_lookup. }
  assert (Hv0 : {{ Γ, B0 ⊢ #0[q σ] ≈ #0 : A0[σ∘Wk] }}).
  { eapply wf_exp_eq_var_0_sub with (A := A0) (i := i) (σ := {{{ σ∘Wk }}}); eauto.
    eapply s_var0_typ; eauto. }
  assert (Hc' : {{ Γ, B0, B1 ⊢ #0[q σ][Wk] ≈ #0[Wk] : A0[σ∘(Wk∘Wk)] }}).
  { eapply s_conv_eq; [ | exact TC | exact HA0T ].
    eapply wf_exp_eq_sub_cong with (Δ := {{{ Γ, B0 }}}); [ exact Hv0 | eapply sub_eq_refl; exact Hw1 ]. }
  assert (Hd' : {{ Γ, B0, B1 ⊢ #0[Wk] ≈ #1 : A0[σ∘(Wk∘Wk)] }}).
  { eapply s_conv_eq; [ | exact TD | exact HA0T ].
    eapply wf_exp_eq_var_weaken; eauto using ctx_lookup. }
  eapply wf_exp_eq_trans; [ exact Ha | eapply wf_exp_eq_trans; [ exact Hb | eapply wf_exp_eq_trans; [ exact Hc' | exact Hd' ] ] ].
Qed.

Lemma s_eq_q1 : forall Γ Δ σ A i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
    {{ Γ, A[σ] ⊢ A[σ][Wk] ≈ A[Wk][q σ] : Type@i }}.
Proof.
  intros * Hσ HA.
  assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
  assert (Hd : {{ ⊢ Δ }}) by eauto using s_sub_ctx_r.
  assert (HAs : {{ Γ ⊢ A[σ] : Type@i }}) by (eapply s_sub_typ; eauto).
  assert (Hcb : {{ ⊢ Γ, A[σ] }}) by eauto using wf_ctx_extend.
  assert (Hq : {{ Γ, A[σ] ⊢s q σ : Δ, A }}) by (eapply s_q_typ_refl; eauto).
  assert (Hcd : {{ ⊢ Δ, A }}) by eauto using wf_ctx_extend.
  assert (Hw : {{ Γ, A[σ] ⊢s Wk : Γ }}) by (eapply wf_sub_weaken; auto).
  assert (Hwd : {{ Δ, A ⊢s Wk : Δ }}) by (eapply wf_sub_weaken; auto).
  eapply wf_exp_eq_trans; [ eapply wf_exp_eq_sym; eapply s_sub_comp_eq with (Γ' := Γ) (Γ'' := Δ); eauto | ].
  eapply wf_exp_eq_trans with (M' := {{{ A[Wk∘(q σ)] }}}).
  - eapply s_sub_eq_typ; [ eapply wf_sub_compose; eauto | | exact HA ].
    eapply wf_sub_eq_sym. eapply s_wk_q with (A := A) (i := i); eauto using exp_eq_refl.
  - eapply s_sub_comp_eq with (Γ' := {{{ Δ, A }}}) (Γ'' := Δ); eauto.
Qed.

Lemma s_q2_typ : forall Γ Δ σ A i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
    {{ Γ, A[σ], A[σ][Wk] ⊢s q (q σ) : Δ, A, A[Wk] }}.
Proof.
  intros * Hσ HA.
  assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
  assert (Hd : {{ ⊢ Δ }}) by eauto using s_sub_ctx_r.
  assert (HAs : {{ Γ ⊢ A[σ] : Type@i }}) by (eapply s_sub_typ; eauto).
  assert (Hcb : {{ ⊢ Γ, A[σ] }}) by eauto using wf_ctx_extend.
  assert (Hq : {{ Γ, A[σ] ⊢s q σ : Δ, A }}) by (eapply s_q_typ_refl; eauto).
  assert (Hcd : {{ ⊢ Δ, A }}) by eauto using wf_ctx_extend.
  assert (HAw : {{ Δ, A ⊢ A[Wk] : Type@i }}) by (eapply s_wk_typ; eauto).
  eapply s_q_typ with (A := {{{ A[Wk] }}}) (i := i); eauto using s_wk_typ, s_eq_q1.
Qed.

Lemma s_ta_eq : forall Γ Δ σ A0 A1 B0 B1 i j,
  {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A0 : Type@i }} -> {{ Δ, A0 ⊢ A1 : Type@j }} ->
  {{ Γ ⊢ B0 ≈ A0[σ] : Type@i }} -> {{ Γ ⊢ B0 : Type@i }} ->
  {{ Γ, B0 ⊢ B1 ≈ A1[q σ] : Type@j }} -> {{ Γ, B0 ⊢ B1 : Type@j }} ->
  {{ Γ, B0, B1 ⊢ A0[Wk][(q σ)∘Wk] ≈ A0[σ∘(Wk∘Wk)] : Type@i }}.
Proof.
  intros * Hσ HA0 HA1 HB0 HB0' HB1 HB1'.
  assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
  assert (Hq : {{ Γ, B0 ⊢s q σ : Δ, A0 }}) by (eapply s_q_typ; eauto).
  assert (Hcb : {{ ⊢ Γ, B0 }}) by eauto using wf_ctx_extend.
  assert (Hcbb : {{ ⊢ Γ, B0, B1 }}) by eauto using wf_ctx_extend.
  assert (Hcd : {{ ⊢ Δ, A0 }}) by eauto using wf_ctx_extend, s_sub_ctx_r.
  assert (Hw1 : {{ Γ, B0, B1 ⊢s Wk : Γ, B0 }}) by (eapply wf_sub_weaken; auto).
  assert (Hwd : {{ Δ, A0 ⊢s Wk : Δ }}) by (eapply wf_sub_weaken; auto).
  eapply wf_exp_eq_trans; [ eapply wf_exp_eq_sym; eapply s_sub_comp_eq with (Γ' := {{{ Δ, A0 }}}); eauto using wf_sub_compose | ].
  eapply s_sub_eq_typ; [ eapply wf_sub_compose; eauto using wf_sub_compose | | exact HA0 ].
  eapply s_wk_qwk with (A0 := A0) (A1 := A1) (i := i) (j := j); eauto.
Qed.

 Lemma s_eq_q2 : forall Γ Δ σ A i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
    {{ Γ, A[σ], A[σ][Wk] ⊢ Eq A[σ][Wk∘Wk] #1 #0 ≈ (Eq A[Wk∘Wk] #1 #0)[q (q σ)] : Type@i }}.
Proof.
  intros * Hσ HA.
  assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
  assert (Hd : {{ ⊢ Δ }}) by eauto using s_sub_ctx_r.
  assert (HAs : {{ Γ ⊢ A[σ] : Type@i }}) by (eapply s_sub_typ; eauto).
  assert (Hcb : {{ ⊢ Γ, A[σ] }}) by eauto using wf_ctx_extend.
  assert (Hq : {{ Γ, A[σ] ⊢s q σ : Δ, A }}) by (eapply s_q_typ_refl; eauto).
  assert (Hcd : {{ ⊢ Δ, A }}) by eauto using wf_ctx_extend.
  assert (HAw : {{ Δ, A ⊢ A[Wk] : Type@i }}) by (eapply s_wk_typ; eauto).
  assert (HAsw : {{ Γ, A[σ] ⊢ A[σ][Wk] : Type@i }}) by (eapply s_wk_typ; eauto).
  assert (Hcbb : {{ ⊢ Γ, A[σ], A[σ][Wk] }}) by eauto using wf_ctx_extend.
  assert (Hqq : {{ Γ, A[σ], A[σ][Wk] ⊢s q (q σ) : Δ, A, A[Wk] }}) by (eapply s_q2_typ; eauto).
  assert (Hcdd : {{ ⊢ Δ, A, A[Wk] }}) by eauto using wf_ctx_extend.
  destruct (s_eqctx_vars _ _ _ HA) as (V0 & V1 & V2).
  assert (Hw1 : {{ Γ, A[σ], A[σ][Wk] ⊢s Wk : Γ, A[σ] }}) by (eapply wf_sub_weaken; auto).
  assert (Hw0 : {{ Γ, A[σ] ⊢s Wk : Γ }}) by (eapply wf_sub_weaken; auto).
  assert (Hwwσ : {{ Γ, A[σ], A[σ][Wk] ⊢s σ∘(Wk∘Wk) : Δ }}) by (eapply wf_sub_compose; [ eapply wf_sub_compose; [ exact Hw1 | exact Hw0 ] | exact Hσ ]).
  assert (HT : {{ Γ, A[σ], A[σ][Wk] ⊢ A[σ∘(Wk∘Wk)] : Type@i }}) by (eapply s_sub_typ; eauto).
  assert (Hww : {{ Γ, A[σ], A[σ][Wk] ⊢s Wk∘Wk : Γ }}) by (eapply wf_sub_compose; eauto).
  assert (d1 : {{ Γ, A[σ], A[σ][Wk] ⊢ A[Wk∘Wk][q (q σ)] ≈ A[σ∘(Wk∘Wk)] : Type@i }}).
  { eapply wf_exp_eq_trans; [ eapply wf_exp_eq_sym; eapply s_sub_comp_eq with (Γ' := {{{ Δ, A, A[Wk] }}}) (Γ'' := Δ); eauto using wf_sub_compose, wf_sub_weaken | ].
    eapply s_sub_eq_typ; [ eapply wf_sub_compose; eauto using wf_sub_compose, wf_sub_weaken | | exact HA ].
    eapply s_qq_wkwk with (A0 := A) (A1 := {{{ A[Wk] }}}) (i := i) (j := i); eauto using exp_eq_refl, s_eq_q1. }
  assert (d1' : {{ Γ, A[σ], A[σ][Wk] ⊢ A[σ][Wk∘Wk] ≈ A[Wk∘Wk][q (q σ)] : Type@i }}).
  { eapply wf_exp_eq_trans with (M' := {{{ A[σ∘(Wk∘Wk)] }}}); [ | eapply wf_exp_eq_sym; exact d1 ].
    eapply wf_exp_eq_sym. eapply s_sub_comp_eq with (Γ' := Γ) (Γ'' := Δ); eauto. }
  assert (HT' : {{ Γ, A[σ], A[σ][Wk] ⊢ A[Wk∘Wk][q (q σ)] : Type@i }}) by (eapply s_sub_typ; eauto).
  assert (HT'' : {{ Γ, A[σ], A[σ][Wk] ⊢ A[σ][Wk∘Wk] : Type@i }}) by (eapply s_sub_typ; eauto).
  assert (dT : {{ Γ, A[σ], A[σ][Wk] ⊢ A[σ∘(Wk∘Wk)] ≈ A[σ][Wk∘Wk] : Type@i }}) by (eapply s_sub_comp_eq with (Γ' := Γ) (Γ'' := Δ); eauto).
  assert (v1 : {{ Γ, A[σ], A[σ][Wk] ⊢ #1 ≈ #1[q (q σ)] : A[σ][Wk∘Wk] }}).
  { eapply s_conv_eq; [ eapply wf_exp_eq_sym; eapply s_qq_var1_gen with (A0 := A) (A1 := {{{ A[Wk] }}}) (i := i) (j := i); eauto using exp_eq_refl, s_eq_q1 | exact dT | exact HT'' ]. }
  assert (H0 : {{ Γ, A[σ], A[σ][Wk] ⊢ #0 : A[Wk][(q σ)∘Wk] }}).
  { eapply s_var0_typ with (A := {{{ A[Wk] }}}) (i := i) (σ := {{{ q σ }}}); eauto using s_eq_q1, s_wk_typ. }
  assert (v0 : {{ Γ, A[σ], A[σ][Wk] ⊢ #0 ≈ #0[q (q σ)] : A[σ][Wk∘Wk] }}).
  { eapply s_conv_eq; [ | eapply wf_exp_eq_trans; [ eapply s_ta_eq with (A0 := A) (A1 := {{{ A[Wk] }}}) (B0 := {{{ A[σ] }}}) (B1 := {{{ A[σ][Wk] }}}) (i := i) (j := i); eauto using exp_eq_refl, s_eq_q1 | exact dT ] | exact HT'' ].
    eapply wf_exp_eq_sym. eapply wf_exp_eq_var_0_sub with (A := {{{ A[Wk] }}}) (i := i) (σ := {{{ (q σ)∘Wk }}}); eauto using s_wk_typ, wf_sub_compose, wf_sub_weaken. }
  eapply wf_exp_eq_trans with (M' := {{{ Eq A[Wk∘Wk][q (q σ)] #1[q (q σ)] #0[q (q σ)] }}}); [ | eapply wf_exp_eq_sym; eapply wf_exp_eq_eq_sub with (Δ := {{{ Δ, A, A[Wk] }}}); eauto ].
  eapply wf_exp_eq_eq_cong; [ exact d1' | exact v1 | ].
  exact v0.
Qed.

Lemma s_q3_typ : forall Γ Δ σ A i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
    {{ Γ, A[σ], A[σ][Wk], Eq A[σ][Wk∘Wk] #1 #0 ⊢s q (q (q σ)) : Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros * Hσ HA.
  assert (HAs : {{ Γ ⊢ A[σ] : Type@i }}) by (eapply s_sub_typ; eauto).
  destruct (s_eqctx_vars _ _ _ HA) as (V0 & V1 & V2).
  destruct (s_eqctx_vars _ _ _ HAs) as (W0 & W1 & W2).
  assert (HE : {{ Δ, A, A[Wk] ⊢ Eq A[Wk∘Wk] #1 #0 : Type@i }}) by (eapply wf_eq; eauto).
  assert (HE' : {{ Γ, A[σ], A[σ][Wk] ⊢ Eq A[σ][Wk∘Wk] #1 #0 : Type@i }}) by (eapply wf_eq; eauto).
  eapply s_q_typ with (A := {{{ Eq A[Wk∘Wk] #1 #0 }}}) (i := i); eauto using s_q2_typ, s_eq_q2.
Qed.

Lemma s_wk_ty_eq1 : forall Γ Δ σ A i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
    {{ Γ, A[σ] ⊢ A[σ∘Wk] ≈ A[Wk][q σ] : Type@i }}.
Proof.
  intros * Hσ HA.
  assert (HAs : {{ Γ ⊢ A[σ] : Type@i }}) by (eapply s_sub_typ; eauto).
  assert (Hc : {{ ⊢ Γ, A[σ] }}) by eauto using wf_ctx_extend, s_sub_ctx_l.
  eapply wf_exp_eq_trans; [ eapply s_sub_comp_eq with (Γ' := Γ) (Γ'' := Δ); eauto using wf_sub_weaken | ].
  eapply s_eq_q1; eauto.
Qed.

Lemma s_var0_q : forall Γ Δ σ A i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
    {{ Γ, A[σ] ⊢ #0[q σ] ≈ #0 : A[σ][Wk] }}.
Proof.
  intros * Hσ HA.
  assert (HAs : {{ Γ ⊢ A[σ] : Type@i }}) by (eapply s_sub_typ; eauto).
  assert (Hc : {{ ⊢ Γ, A[σ] }}) by eauto using wf_ctx_extend, s_sub_ctx_l.
  assert (H0 : {{ Γ, A[σ] ⊢ #0 : A[σ∘Wk] }}) by (eapply s_var0_typ; eauto using exp_eq_refl).
  eapply s_conv_eq; [ eapply wf_exp_eq_var_0_sub with (A := A) (i := i) (σ := {{{ σ∘Wk }}}); eauto using wf_sub_compose, wf_sub_weaken | | eapply s_wk_typ; eauto ].
  eapply s_sub_comp_eq with (Γ' := Γ) (Γ'' := Δ); eauto using wf_sub_weaken.
Qed.

(** Ewk(A)[q σ,,#0] ≈ Eq A[σ][Wk] #0 #0 *)
Lemma s_ewk_q0 : forall Γ Δ σ A i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
    {{ Γ, A[σ] ⊢ (Eq A[Wk∘Wk] #1 #0)[q σ,,#0] ≈ Eq A[σ][Wk] #0 #0 : Type@i }}.
Proof.
  intros * Hσ HA.
  assert (HAs : {{ Γ ⊢ A[σ] : Type@i }}) by (eapply s_sub_typ; eauto).
  assert (Hc : {{ ⊢ Γ, A[σ] }}) by eauto using wf_ctx_extend, s_sub_ctx_l.
  assert (H0 : {{ Γ, A[σ] ⊢ #0 : A[σ∘Wk] }}) by (eapply s_var0_typ; eauto using exp_eq_refl).
  assert (Hσw : {{ Γ, A[σ] ⊢s σ∘Wk : Δ }}) by (eapply wf_sub_compose; eauto using wf_sub_weaken).
  assert (Hcomp : {{ Γ, A[σ] ⊢ A[σ∘Wk] ≈ A[σ][Wk] : Type@i }}) by (eapply s_sub_comp_eq with (Γ' := Γ) (Γ'' := Δ); eauto using wf_sub_weaken).
  assert (HAsw : {{ Γ, A[σ] ⊢ A[σ][Wk] : Type@i }}) by (eapply s_wk_typ; eauto).
  eapply wf_exp_eq_trans; [ eapply s_ext2_eq with (σ := {{{ σ∘Wk }}}) (M1 := {{{ #0 }}}) (M2 := {{{ #0 }}}); eauto | ].
  eapply wf_exp_eq_eq_cong; [ exact Hcomp | eapply exp_eq_refl; exact H0 | eapply exp_eq_refl; exact H0 ].
Qed.

Lemma s_ewk_q0_sub : forall Γ Δ σ A i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
    {{ Γ, A[σ] ⊢ (Eq A[Wk] #0 #0)[q σ] ≈ (Eq A[Wk∘Wk] #1 #0)[q σ,,#0] : Type@i }}.
Proof.
  intros * Hσ HA.
  assert (HAs : {{ Γ ⊢ A[σ] : Type@i }}) by (eapply s_sub_typ; eauto).
  assert (Hc : {{ ⊢ Γ, A[σ] }}) by eauto using wf_ctx_extend, s_sub_ctx_l.
  assert (Hcd : {{ ⊢ Δ, A }}) by eauto using wf_ctx_extend, s_sub_ctx_r.
  assert (Hq : {{ Γ, A[σ] ⊢s q σ : Δ, A }}) by (eapply s_q_typ_refl; eauto).
  assert (HAw : {{ Δ, A ⊢ A[Wk] : Type@i }}) by (eapply s_wk_typ; eauto).
  assert (H0 : {{ Δ, A ⊢ #0 : A[Wk] }}) by (eapply wf_vlookup; eauto using ctx_lookup).
  assert (HAsw : {{ Γ, A[σ] ⊢ A[σ][Wk] : Type@i }}) by (eapply s_wk_typ; eauto).
  assert (Hv : {{ Γ, A[σ] ⊢ #0[q σ] ≈ #0 : A[Wk][q σ] }}).
  { eapply s_conv_eq; [ eapply s_var0_q; eauto | eapply s_eq_q1; eauto | eapply s_sub_typ; eauto ]. }
  eapply wf_exp_eq_trans; [ eapply wf_exp_eq_eq_sub; eauto | ].
  eapply wf_exp_eq_trans with (M' := {{{ Eq A[σ][Wk] #0 #0 }}}); [ | eapply wf_exp_eq_sym; eapply s_ewk_q0; eauto ].
  eapply wf_exp_eq_eq_cong; [ eapply wf_exp_eq_sym; eapply s_eq_q1; eauto | exact Hv | exact Hv ].
Qed.

Lemma s_id_var0_eq : forall Γ A i,
    {{ Γ ⊢ A : Type@i }} ->
    {{ Γ, A ⊢s Id,,#0 ≈ Wk,,#0,,#0 : Γ, A, A[Wk] }}.
Proof.
  intros * HA.
  assert (Hc : {{ ⊢ Γ, A }}) by eauto using wf_ctx_extend, s_exp_ctx.
  assert (Hw : {{ Γ, A ⊢s Wk : Γ }}) by (eapply wf_sub_weaken; auto).
  assert (Hi : {{ Γ, A ⊢s Id : Γ, A }}) by (eapply wf_sub_id; auto).
  assert (H0 : {{ Γ, A ⊢ #0 : A[Wk] }}) by (eapply wf_vlookup; eauto using ctx_lookup).
  assert (HAw : {{ Γ, A ⊢ A[Wk] : Type@i }}) by (eapply s_wk_typ; eauto).
  assert (Hw0 : {{ Γ, A ⊢s Wk,,#0 : Γ, A }}) by (eapply s_ext_typ; eauto).
  eapply s_sub_ext_eq with (i := i) (σ := {{{ Id }}}) (σ' := {{{ Wk,,#0 }}}).
  - exact Hi.
  - exact Hw0.
  - eapply wf_sub_eq_sym. eapply s_wk_var0; eauto.
  - exact HAw.
  - eapply s_conv_eq; [ eapply exp_eq_refl; exact H0 | eapply wf_exp_eq_sym; eapply s_wk_ext_typ_eq with (A := A) (i := i); eauto | eapply s_sub_typ; eauto ].
Qed.

Lemma s_ewk_id0 : forall Γ A i,
    {{ Γ ⊢ A : Type@i }} ->
    {{ Γ, A ⊢ (Eq A[Wk∘Wk] #1 #0)[Id,,#0] ≈ Eq A[Wk] #0 #0 : Type@i }}.
Proof.
  intros * HA.
  assert (Hc : {{ ⊢ Γ, A }}) by eauto using wf_ctx_extend, s_exp_ctx.
  assert (Hw : {{ Γ, A ⊢s Wk : Γ }}) by (eapply wf_sub_weaken; auto).
  assert (Hi : {{ Γ, A ⊢s Id : Γ, A }}) by (eapply wf_sub_id; auto).
  assert (H0 : {{ Γ, A ⊢ #0 : A[Wk] }}) by (eapply wf_vlookup; eauto using ctx_lookup).
  assert (HAw : {{ Γ, A ⊢ A[Wk] : Type@i }}) by (eapply s_wk_typ; eauto).
  destruct (s_eqctx_vars _ _ _ HA) as (V0 & V1 & V2).
  assert (HE : {{ Γ, A, A[Wk] ⊢ Eq A[Wk∘Wk] #1 #0 : Type@i }}) by (eapply wf_eq; eauto).
  assert (Hρ1 : {{ Γ, A ⊢s Id,,#0 : Γ, A, A[Wk] }}).
  { eapply s_sub_extend with (A' := {{{ A[Wk] }}}) (i := i); [ eapply wf_sub_id; exact Hc | exact HAw | exact H0 | eapply wf_exp_eq_sym; eapply s_sub_id_eq; exact HAw ]. }
  assert (H0' : {{ Γ, A ⊢ #0 : A[Wk][Wk,,#0] }}).
  { eapply s_conv; [ exact H0 | eapply wf_exp_eq_sym; eapply s_wk_ext_typ_eq with (σ := {{{ Wk }}}) (Δ := Γ) (A := A) (C := A) (i := i) (j := i); eauto using wf_sub_weaken | eapply s_sub_typ; [ eapply s_ext_typ with (i := i); eauto | eauto ] ]. }
  assert (Hρ2 : {{ Γ, A ⊢s Wk,,#0,,#0 : Γ, A, A[Wk] }}).
  { eapply s_ext2_typ; eauto. }
  eapply wf_exp_eq_trans; [ eapply s_sub_eq_typ with (σ' := {{{ Wk,,#0,,#0 }}}); eauto using s_id_var0_eq | ].
  eapply s_ext2_eq; eauto.
Qed.

Lemma s_refl_ext_typ : forall Γ A i,
    {{ Γ ⊢ A : Type@i }} ->
    {{ Γ, A ⊢s Id,,#0,,refl A[Wk] #0 : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros * HA.
  assert (Hc : {{ ⊢ Γ, A }}) by eauto using wf_ctx_extend, s_exp_ctx.
  assert (H0 : {{ Γ, A ⊢ #0 : A[Wk] }}) by (eapply wf_vlookup; eauto using ctx_lookup).
  assert (HAw : {{ Γ, A ⊢ A[Wk] : Type@i }}) by (eapply s_wk_typ; eauto).
  destruct (s_eqctx_vars _ _ _ HA) as (V0 & V1 & V2).
  assert (HE : {{ Γ, A, A[Wk] ⊢ Eq A[Wk∘Wk] #1 #0 : Type@i }}) by (eapply wf_eq; eauto).
  assert (Hρ1 : {{ Γ, A ⊢s Id,,#0 : Γ, A, A[Wk] }}).
  { eapply s_sub_extend with (A' := {{{ A[Wk] }}}) (i := i); [ eapply wf_sub_id; exact Hc | exact HAw | exact H0 | eapply wf_exp_eq_sym; eapply s_sub_id_eq; exact HAw ]. }
  eapply s_sub_extend with (A' := {{{ Eq A[Wk] #0 #0 }}}) (i := i);
    [ exact Hρ1 | exact HE | eapply wf_refl; [ exact HAw | exact H0 ] | eapply wf_exp_eq_sym; eapply s_ewk_id0; exact HA ].
Qed.

Lemma s_eqrec_qe : forall Γ Δ σ A i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
    {{ Γ, A[σ] ⊢s (Id,,#0,,refl A[Wk] #0)∘(q σ) ≈ (q (q (q σ)))∘(Id,,#0,,refl A[σ][Wk] #0) : Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros * Hσ HA.
  assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
  assert (Hd : {{ ⊢ Δ }}) by eauto using s_sub_ctx_r.
  assert (HAs : {{ Γ ⊢ A[σ] : Type@i }}) by (eapply s_sub_typ; eauto).
  assert (Hcb : {{ ⊢ Γ, A[σ] }}) by eauto using wf_ctx_extend.
  assert (Hcd : {{ ⊢ Δ, A }}) by eauto using wf_ctx_extend.
  assert (Hq : {{ Γ, A[σ] ⊢s q σ : Δ, A }}) by (eapply s_q_typ_refl; eauto).
  assert (HAw : {{ Δ, A ⊢ A[Wk] : Type@i }}) by (eapply s_wk_typ; eauto).
  assert (HAsw : {{ Γ, A[σ] ⊢ A[σ][Wk] : Type@i }}) by (eapply s_wk_typ; eauto).
  assert (H0 : {{ Δ, A ⊢ #0 : A[Wk] }}) by (eapply wf_vlookup; eauto using ctx_lookup).
  assert (Hcdd : {{ ⊢ Δ, A, A[Wk] }}) by eauto using wf_ctx_extend.
  destruct (s_eqctx_vars _ _ _ HA) as (V0 & V1 & V2).
  assert (HEA : {{ Δ, A, A[Wk] ⊢ Eq A[Wk∘Wk] #1 #0 : Type@i }}) by (eapply wf_eq; eauto).
  assert (Hρ1 : {{ Δ, A ⊢s Id,,#0 : Δ, A, A[Wk] }}).
  { eapply s_sub_extend with (A' := {{{ A[Wk] }}}) (i := i); [ eapply wf_sub_id; exact Hcd | exact HAw | exact H0 | eapply wf_exp_eq_sym; eapply s_sub_id_eq; exact HAw ]. }
  assert (Hrefl : {{ Δ, A ⊢ refl A[Wk] #0 : (Eq A[Wk∘Wk] #1 #0)[Id,,#0] }}).
  { eapply s_conv; [ eapply wf_refl; [ exact HAw | exact H0 ] | eapply wf_exp_eq_sym; eapply s_ewk_id0; exact HA | eapply s_sub_typ; eauto ]. }
  assert (Hv : {{ Γ, A[σ] ⊢ #0[q σ] ≈ #0 : A[Wk][q σ] }}).
  { eapply s_conv_eq; [ eapply s_var0_q; eauto | eapply s_eq_q1; eauto | eapply s_sub_typ; eauto ]. }
  assert (H0q : {{ Γ, A[σ] ⊢ #0 : A[Wk][q σ] }}).
  { eapply s_conv; [ eapply wf_vlookup; eauto using ctx_lookup | eapply s_eq_q1; eauto | eapply s_sub_typ; eauto ]. }
  assert (Hqo : {{ Γ, A[σ] ⊢s q σ,,#0 : Δ, A, A[Wk] }}) by (eapply s_ext_typ; eauto).
  assert (Ea : {{ Γ, A[σ] ⊢s (Id,,#0)∘(q σ) ≈ q σ,,#0 : Δ, A, A[Wk] }}).
  { eapply s_ext_comp_cong with (X := {{{ A[Wk] }}}) (k := i); eauto using wf_sub_id.
    - eapply s_conv_id; eauto.
    - eapply wf_sub_eq_id_compose_right; eauto. }
  assert (HRt : {{ Γ, A[σ] ⊢ (Eq A[Wk] #0 #0)[q σ] ≈ (Eq A[Wk∘Wk] #1 #0)[q σ,,#0] : Type@i }}) by (eapply s_ewk_q0_sub; eauto).
  assert (Hq0 : {{ Δ, A ⊢ #0 : A[Wk] }}) by exact H0.
  assert (Eb : {{ Γ, A[σ] ⊢ (refl A[Wk] #0)[q σ] ≈ refl A[σ][Wk] #0 : (Eq A[Wk∘Wk] #1 #0)[q σ,,#0] }}).
  { eapply s_conv_eq; [ | exact HRt | eapply s_sub_typ; [ exact Hqo | exact HEA ] ].
    eapply wf_exp_eq_trans; [ eapply wf_exp_eq_refl_sub with (A := {{{ A[Wk] }}}) (i := i) (M := {{{ #0 }}}); eauto | ].
    eapply s_conv_eq; [ eapply wf_exp_eq_refl_cong with (A := {{{ A[Wk][q σ] }}}) (A' := {{{ A[σ][Wk] }}}) (i := i) (M := {{{ #0[q σ] }}}) (M' := {{{ #0 }}}) | | ].
    - eapply wf_exp_eq_sym. eapply s_eq_q1; eauto.
    - exact Hv.
    - eapply wf_exp_eq_sym. eapply wf_exp_eq_eq_sub with (Δ := {{{ Δ, A }}}); eauto.
    - eapply s_sub_typ; [ exact Hq | eapply wf_eq; eauto ]. }
  assert (HR' : {{ Γ, A[σ] ⊢ refl A[σ][Wk] #0 : (Eq A[Wk∘Wk] #1 #0)[q σ,,#0] }}).
  { eapply s_conv; [ eapply wf_refl; [ exact HAsw | eapply wf_vlookup; eauto using ctx_lookup ] | eapply wf_exp_eq_sym; eapply s_ewk_q0; eauto | eapply s_sub_typ; [ exact Hqo | exact HEA ] ]. }
  s_strans {{{ (q σ,,#0),,refl A[σ][Wk] #0 }}}.
  - eapply s_ext_comp_cong with (X := {{{ Eq A[Wk∘Wk] #1 #0 }}}) (k := i); eauto using exp_eq_refl.
  - eapply wf_sub_eq_sym.
    (* goal: Q3∘(Id,,#0,,R') ≈ (q σ,,#0),,R' *)
    assert (Hcbb : {{ ⊢ Γ, A[σ], A[σ][Wk] }}) by eauto using wf_ctx_extend.
    assert (Hqq : {{ Γ, A[σ], A[σ][Wk] ⊢s q (q σ) : Δ, A, A[Wk] }}) by (eapply s_q2_typ; eauto).
    assert (Hτ : {{ Γ, A[σ] ⊢s Id,,#0 : Γ, A[σ], A[σ][Wk] }}).
    { eapply s_sub_extend with (A' := {{{ A[σ][Wk] }}}) (i := i); [ eapply wf_sub_id; exact Hcb | exact HAsw | eapply wf_vlookup; eauto using ctx_lookup | eapply wf_exp_eq_sym; eapply s_sub_id_eq; exact HAsw ]. }
    assert (QI0 : {{ Γ, A[σ] ⊢s (q (q σ))∘(Id,,#0) ≈ q σ,,#0 : Δ, A, A[Wk] }}).
    { eapply s_q_idext_sub_eq with (A := {{{ A[Wk] }}}) (i := i); eauto. }
    assert (Hqτ : {{ Γ, A[σ] ⊢s (q (q σ))∘(Id,,#0) : Δ, A, A[Wk] }}) by (eapply wf_sub_compose; eauto).
    s_strans {{{ ((q (q σ))∘(Id,,#0)),,refl A[σ][Wk] #0 }}}.
    + eapply s_q_comp_ext with (Γ1 := {{{ Γ, A[σ], A[σ][Wk] }}}) (A := {{{ Eq A[Wk∘Wk] #1 #0 }}}) (i := i); eauto.
      eapply s_conv; [ exact HR' | | eapply s_sub_typ; eauto ].
      eapply s_sub_eq_typ with (σ := {{{ q σ,,#0 }}}) (σ' := {{{ (q (q σ))∘(Id,,#0) }}}); eauto using wf_sub_eq_sym.
    + eapply s_sub_ext_eq with (i := i) (σ := {{{ (q (q σ))∘(Id,,#0) }}}) (σ' := {{{ q σ,,#0 }}}); eauto.
      eapply exp_eq_refl; exact HR'.
Qed.

Lemma s_eqrec_qi : forall Γ Δ σ A M1 M2 N i,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ M1 : A[σ] }} -> {{ Γ ⊢ M2 : A[σ] }} ->
    {{ Γ ⊢ N : Eq A[σ] M1 M2 }} ->
    {{ Γ ⊢s (q (q (q σ)))∘(Id,,M1,,M2,,N) ≈ σ,,M1,,M2,,N : Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros * Hσ HA H1 H2 HN.
  assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
  assert (Hd : {{ ⊢ Δ }}) by eauto using s_sub_ctx_r.
  assert (HAs : {{ Γ ⊢ A[σ] : Type@i }}) by (eapply s_sub_typ; eauto).
  assert (Hcb : {{ ⊢ Γ, A[σ] }}) by eauto using wf_ctx_extend.
  assert (Hcd : {{ ⊢ Δ, A }}) by eauto using wf_ctx_extend.
  assert (Hq : {{ Γ, A[σ] ⊢s q σ : Δ, A }}) by (eapply s_q_typ_refl; eauto).
  assert (HAw : {{ Δ, A ⊢ A[Wk] : Type@i }}) by (eapply s_wk_typ; eauto).
  assert (Hcdd : {{ ⊢ Δ, A, A[Wk] }}) by eauto using wf_ctx_extend.
  destruct (s_eqctx_vars _ _ _ HA) as (V0 & V1 & V2).
  assert (HEA : {{ Δ, A, A[Wk] ⊢ Eq A[Wk∘Wk] #1 #0 : Type@i }}) by (eapply wf_eq; eauto).
  assert (Hqq : {{ Γ, A[σ], A[σ][Wk] ⊢s q (q σ) : Δ, A, A[Wk] }}) by (eapply s_q2_typ; eauto).
  assert (Hid : {{ Γ ⊢s Id : Γ }}) by (eapply wf_sub_id; auto).
  assert (H1' : {{ Γ ⊢ M1 : A[σ][Id] }}) by (eapply s_conv_id; eauto).
  assert (H2' : {{ Γ ⊢ M2 : A[σ][Id] }}) by (eapply s_conv_id; eauto).
  assert (Hτ1 : {{ Γ ⊢s Id,,M1 : Γ, A[σ] }}) by (eapply s_ext_typ; eauto).
  assert (Hτ2 : {{ Γ ⊢s Id,,M1,,M2 : Γ, A[σ], A[σ][Wk] }}) by (eapply s_ext2_typ with (i := i); eauto).
  assert (HQ1 : {{ Γ ⊢s (q σ)∘(Id,,M1) ≈ σ,,M1 : Δ, A }}) by (eapply s_q_idext_sub_eq; eauto).
  assert (E1 : {{ Γ ⊢ A[Wk][σ,,M1] ≈ A[σ] : Type@i }}) by (eapply s_wk_ext_typ_eq with (A := A) (i := i) (j := i); eauto).
  assert (Hs1 : {{ Γ ⊢s σ,,M1 : Δ, A }}) by (eapply s_ext_typ; eauto).
  assert (Hs1' : {{ Γ ⊢s (q σ)∘(Id,,M1) : Δ, A }}) by (eapply wf_sub_compose; eauto).
  assert (E2 : {{ Γ ⊢ A[Wk][(q σ)∘(Id,,M1)] ≈ A[Wk][σ,,M1] : Type@i }}) by (eapply s_sub_eq_typ with (Δ := {{{ Δ, A }}}); eauto).
  assert (HM2 : {{ Γ ⊢ M2 : A[Wk][(q σ)∘(Id,,M1)] }}).
  { eapply s_conv; [ exact H2 | eapply wf_exp_eq_sym; eapply wf_exp_eq_trans; [ exact E2 | exact E1 ] | eapply s_sub_typ; eauto ]. }
  assert (HQ : {{ Γ ⊢s (q (q σ))∘(Id,,M1,,M2) ≈ σ,,M1,,M2 : Δ, A, A[Wk] }}).
  { s_strans {{{ ((q σ)∘(Id,,M1)),,M2 }}}.
    - eapply s_q_comp_ext with (Γ1 := {{{ Γ, A[σ] }}}) (A := {{{ A[Wk] }}}) (i := i); eauto.
    - eapply s_sub_ext_eq with (i := i) (σ := {{{ (q σ)∘(Id,,M1) }}}) (σ' := {{{ σ,,M1 }}}); eauto.
      eapply s_conv_eq; [ eapply exp_eq_refl; exact H2 | eapply wf_exp_eq_sym; exact E1 | eapply s_sub_typ; eauto ]. }
  assert (Hs2 : {{ Γ ⊢s σ,,M1,,M2 : Δ, A, A[Wk] }}) by (eapply s_ext2_typ; eauto).
  assert (HQ' : {{ Γ ⊢s (q (q σ))∘(Id,,M1,,M2) : Δ, A, A[Wk] }}) by (eapply wf_sub_compose; eauto).
  assert (HNe : {{ Γ ⊢ N : (Eq A[Wk∘Wk] #1 #0)[σ,,M1,,M2] }}).
  { eapply s_conv; [ exact HN | eapply wf_exp_eq_sym; eapply s_ext2_eq; eauto | eapply s_sub_typ; eauto ]. }
  s_strans {{{ ((q (q σ))∘(Id,,M1,,M2)),,N }}}.
  - eapply s_q_comp_ext with (Γ1 := {{{ Γ, A[σ], A[σ][Wk] }}}) (A := {{{ Eq A[Wk∘Wk] #1 #0 }}}) (i := i); eauto.
    eapply s_conv; [ exact HNe | | eapply s_sub_typ; eauto ].
    eapply s_sub_eq_typ with (σ := {{{ σ,,M1,,M2 }}}) (σ' := {{{ (q (q σ))∘(Id,,M1,,M2) }}}); eauto using wf_sub_eq_sym.
  - eapply s_sub_ext_eq with (i := i) (σ := {{{ (q (q σ))∘(Id,,M1,,M2) }}}) (σ' := {{{ σ,,M1,,M2 }}}); eauto.
    eapply exp_eq_refl; exact HNe.
Qed.

Lemma s_eqrec_sub_rhs : forall Γ Δ σ i A M1 M2 j B BR N,
  {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Δ ⊢ M1 : A }} -> {{ Δ ⊢ M2 : A }} ->
  {{ Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊢ B : Type@j }} ->
  {{ Δ, A ⊢ BR : B[Id,,#0,,refl A[Wk] #0] }} -> {{ Δ ⊢ N : Eq A M1 M2 }} ->
  {{ Γ ⊢ eqrec N[σ] as Eq A[σ] M1[σ] M2[σ] return B[q (q (q σ))] | refl -> BR[q σ] end : B[σ,,M1[σ],,M2[σ],,N[σ]] }}.
Proof.
  intros * Hσ HA H1 H2 HB HBR HN.
  assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
  assert (Hd : {{ ⊢ Δ }}) by eauto using s_sub_ctx_r.
  assert (HAs : {{ Γ ⊢ A[σ] : Type@i }}) by (eapply s_sub_typ; eauto).
  assert (Hcb : {{ ⊢ Γ, A[σ] }}) by eauto using wf_ctx_extend.
  assert (Hcd : {{ ⊢ Δ, A }}) by eauto using wf_ctx_extend.
  assert (Hq : {{ Γ, A[σ] ⊢s q σ : Δ, A }}) by (eapply s_q_typ_refl; eauto).
  assert (Hq3 : {{ Γ, A[σ], A[σ][Wk], Eq A[σ][Wk∘Wk] #1 #0 ⊢s q (q (q σ)) : Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}) by (eapply s_q3_typ; eauto).
  assert (H1s : {{ Γ ⊢ M1[σ] : A[σ] }}) by (eapply wf_exp_sub; eauto).
  assert (H2s : {{ Γ ⊢ M2[σ] : A[σ] }}) by (eapply wf_exp_sub; eauto).
  assert (HNs : {{ Γ ⊢ N[σ] : Eq A[σ] M1[σ] M2[σ] }}).
  { eapply s_conv; [ eapply wf_exp_sub; eassumption | eapply wf_exp_eq_eq_sub; eauto | eapply wf_eq; eauto ]. }
  assert (HBq : {{ Γ, A[σ], A[σ][Wk], Eq A[σ][Wk∘Wk] #1 #0 ⊢ B[q (q (q σ))] : Type@j }}) by (eapply s_sub_typ; eauto).
  assert (Hρe : {{ Δ, A ⊢s Id,,#0,,refl A[Wk] #0 : Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}) by (eapply s_refl_ext_typ; eauto).
  assert (Hρe' : {{ Γ, A[σ] ⊢s Id,,#0,,refl A[σ][Wk] #0 : Γ, A[σ], A[σ][Wk], Eq A[σ][Wk∘Wk] #1 #0 }}) by (eapply s_refl_ext_typ; eauto).
  assert (Hρ3 : {{ Γ ⊢s Id,,M1[σ],,M2[σ],,N[σ] : Γ, A[σ], A[σ][Wk], Eq A[σ][Wk∘Wk] #1 #0 }}) by (eapply s_eqrec_id_typ; eauto).
  assert (Hρ3' : {{ Γ ⊢s σ,,M1[σ],,M2[σ],,N[σ] : Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}) by (eapply s_eqrec_sub_typ; eauto using exp_eq_refl).
  assert (HBR' : {{ Γ, A[σ] ⊢ BR[q σ] : B[q (q (q σ))][Id,,#0,,refl A[σ][Wk] #0] }}).
  { eapply s_conv; [ eapply wf_exp_sub; [ exact Hq | exact HBR ] | | eapply s_sub_typ; eauto ].
    eapply wf_exp_eq_trans; [ eapply wf_exp_eq_sym; eapply s_sub_comp_eq with (Γ' := {{{ Δ, A }}}) (Γ'' := {{{ Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}}); eauto | ].
    eapply wf_exp_eq_trans; [ eapply s_sub_eq_typ with (σ := {{{ (Id,,#0,,refl A[Wk] #0)∘(q σ) }}}) (σ' := {{{ (q (q (q σ)))∘(Id,,#0,,refl A[σ][Wk] #0) }}}) (Δ := {{{ Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}}); eauto using wf_sub_compose, s_eqrec_qe | ].
    eapply s_sub_comp_eq with (Γ' := {{{ Γ, A[σ], A[σ][Wk], Eq A[σ][Wk∘Wk] #1 #0 }}}) (Γ'' := {{{ Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}}); eauto. }
  eapply s_conv; [ eapply wf_eqrec with (j := j); eauto | | ].
  - eapply wf_exp_eq_trans; [ eapply wf_exp_eq_sym; eapply s_sub_comp_eq with (Γ' := {{{ Γ, A[σ], A[σ][Wk], Eq A[σ][Wk∘Wk] #1 #0 }}}) (Γ'' := {{{ Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}}); eauto | ].
    eapply s_sub_eq_typ with (Δ := {{{ Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}}); eauto using wf_sub_compose, s_eqrec_qi.
  - eapply s_sub_typ; eauto.
Qed.

Lemma s_eqrec_beta_rhs : forall Γ i A M j B BR,
  {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ M : A }} ->
  {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊢ B : Type@j }} ->
  {{ Γ, A ⊢ BR : B[Id,,#0,,refl A[Wk] #0] }} ->
  {{ Γ ⊢ BR[Id,,M] : B[Id,,M,,M,,refl A M] }}.
Proof.
  intros * HA HM HB HBR.
  assert (Hc : {{ ⊢ Γ }}) by eauto using s_exp_ctx.
  assert (Hcb : {{ ⊢ Γ, A }}) by eauto using wf_ctx_extend.
  assert (HAw : {{ Γ, A ⊢ A[Wk] : Type@i }}) by (eapply s_wk_typ; eauto).
  assert (H0 : {{ Γ, A ⊢ #0 : A[Wk] }}) by (eapply wf_vlookup; eauto using ctx_lookup).
  destruct (s_eqctx_vars _ _ _ HA) as (V0 & V1 & V2).
  assert (HEA : {{ Γ, A, A[Wk] ⊢ Eq A[Wk∘Wk] #1 #0 : Type@i }}) by (eapply wf_eq; eauto).
  assert (Hτ : {{ Γ ⊢s Id,,M : Γ, A }}) by (eapply s_sub_id_ext; eauto).
  assert (Hρe : {{ Γ, A ⊢s Id,,#0,,refl A[Wk] #0 : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}) by (eapply s_refl_ext_typ; eauto).
  assert (Hρ1 : {{ Γ, A ⊢s Id,,#0 : Γ, A, A[Wk] }}).
  { eapply s_sub_extend with (A' := {{{ A[Wk] }}}) (i := i); [ eapply wf_sub_id; exact Hcb | exact HAw | exact H0 | eapply wf_exp_eq_sym; eapply s_sub_id_eq; exact HAw ]. }
  assert (Hrefl : {{ Γ, A ⊢ refl A[Wk] #0 : (Eq A[Wk∘Wk] #1 #0)[Id,,#0] }}).
  { eapply s_conv; [ eapply wf_refl; [ exact HAw | exact H0 ] | eapply wf_exp_eq_sym; eapply s_ewk_id0; exact HA | eapply s_sub_typ; eauto ]. }
  assert (Hid : {{ Γ ⊢s Id : Γ }}) by (eapply wf_sub_id; auto).
  assert (HM' : {{ Γ ⊢ M : A[Id] }}) by (eapply s_conv_id; eauto).
  assert (Hww : {{ Γ ⊢ A[Wk][Id,,M] ≈ A : Type@i }}) by (eapply s_wk_id_ext; eauto).
  assert (Hv0 : {{ Γ ⊢ #0[Id,,M] ≈ M : A[Wk][Id,,M] }}).
  { eapply s_conv_eq; [ eapply wf_exp_eq_var_0_sub with (A := A) (i := i); eauto | | eapply s_sub_typ; eauto ].
    eapply wf_exp_eq_trans; [ eapply s_sub_id_eq; auto | eapply wf_exp_eq_sym; exact Hww ]. }
  assert (HMM : {{ Γ ⊢s Id,,M,,M : Γ, A, A[Wk] }}).
  { eapply s_ext2_typ with (σ := {{{ Id }}}) (i := i); eauto. }
  assert (Ea : {{ Γ ⊢s (Id,,#0)∘(Id,,M) ≈ Id,,M,,M : Γ, A, A[Wk] }}).
  { eapply s_ext_comp_cong with (X := {{{ A[Wk] }}}) (k := i) (ρ := {{{ Id }}}) (ρ' := {{{ Id,,M }}}) (N := {{{ #0 }}}) (N' := M) (τ := {{{ Id,,M }}}) (Δ := {{{ Γ, A }}}) (Δ0 := {{{ Γ, A }}}).
    - exact Hτ.
    - eapply wf_sub_id; exact Hcb.
    - exact HAw.
    - eapply s_conv_id; [ exact HAw | exact H0 ].
    - eapply wf_sub_eq_id_compose_right; exact Hτ.
    - exact Hτ.
    - exact Hv0. }
  assert (HZ : {{ Γ ⊢ (Eq A[Wk] #0 #0)[Id,,M] ≈ (Eq A[Wk∘Wk] #1 #0)[Id,,M,,M] : Type@i }}).
  { eapply wf_exp_eq_trans; [ eapply wf_exp_eq_eq_sub with (Δ := {{{ Γ, A }}}); eauto | ].
    eapply wf_exp_eq_trans with (M' := {{{ Eq A M M }}}); [ | eapply wf_exp_eq_sym; eapply s_ext2_eq_id; eauto ].
    eapply wf_exp_eq_eq_cong; [ exact Hww | exact Hv0 | exact Hv0 ]. }
  assert (Eb : {{ Γ ⊢ (refl A[Wk] #0)[Id,,M] ≈ refl A M : (Eq A[Wk∘Wk] #1 #0)[Id,,M,,M] }}).
  { eapply s_conv_eq; [ | exact HZ | eapply s_sub_typ; [ exact HMM | exact HEA ] ].
    eapply wf_exp_eq_trans; [ eapply wf_exp_eq_refl_sub with (A := {{{ A[Wk] }}}) (i := i) (M := {{{ #0 }}}); eauto | ].
    eapply s_conv_eq; [ eapply wf_exp_eq_refl_cong with (A := {{{ A[Wk][Id,,M] }}}) (A' := A) (i := i) (M := {{{ #0[Id,,M] }}}) (M' := M); eauto | | ].
    - eapply wf_exp_eq_sym. eapply wf_exp_eq_eq_sub with (Δ := {{{ Γ, A }}}); eauto.
    - eapply s_sub_typ; eauto. eapply wf_eq; eauto. }
  assert (HE : {{ Γ ⊢s (Id,,#0,,refl A[Wk] #0)∘(Id,,M) ≈ Id,,M,,M,,refl A M : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}).
  { eapply s_ext_comp_cong with (X := {{{ Eq A[Wk∘Wk] #1 #0 }}}) (k := i) (ρ := {{{ Id,,#0 }}}) (ρ' := {{{ Id,,M,,M }}}) (N := {{{ refl A[Wk] #0 }}}) (N' := {{{ refl A M }}}) (τ := {{{ Id,,M }}}) (Δ := {{{ Γ, A }}}) (Δ0 := {{{ Γ, A, A[Wk] }}}).
    - exact Hτ.
    - exact Hρ1.
    - exact HEA.
    - exact Hrefl.
    - exact Ea.
    - exact HMM.
    - exact Eb. }
  assert (HMr : {{ Γ ⊢ refl A M : Eq A M M }}) by (eapply wf_refl; eauto).
  assert (Hρ3 : {{ Γ ⊢s Id,,M,,M,,refl A M : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}) by (eapply s_eqrec_id_typ; eauto).
  eapply s_conv; [ eapply wf_exp_sub; [ exact Hτ | exact HBR ] | | eapply s_sub_typ; eauto ].
  eapply wf_exp_eq_trans; [ eapply wf_exp_eq_sym; eapply s_sub_comp_eq; eauto | ].
  eapply s_sub_eq_typ with (Δ := {{{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}}); eauto using wf_sub_compose.
Qed.

Lemma s_eqctx_sub : forall Γ A A' i,
    {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ A' : Type@i }} -> {{ Γ ⊢ A ≈ A' : Type@i }} ->
    {{ ⊢ Γ, A', A'[Wk], Eq A'[Wk∘Wk] #1 #0 ⊆ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros * HA HA' HAA'.
  assert (Hc : {{ ⊢ Γ }}) by eauto using s_exp_ctx.
  assert (Hcb : {{ ⊢ Γ, A }}) by eauto using wf_ctx_extend.
  assert (Hcb' : {{ ⊢ Γ, A' }}) by eauto using wf_ctx_extend.
  assert (s1 : {{ ⊢ Γ, A' ⊆ Γ, A }}) by (eapply s_ctx_eq_sub; eauto).
  assert (HAw : {{ Γ, A ⊢ A[Wk] : Type@i }}) by (eapply s_wk_typ; eauto).
  assert (HAw' : {{ Γ, A' ⊢ A'[Wk] : Type@i }}) by (eapply s_wk_typ; eauto).
  assert (HAw'' : {{ Γ, A' ⊢ A[Wk] : Type@i }}) by (eapply s_wk_typ; eauto).
  assert (Hw' : {{ Γ, A' ⊢s Wk : Γ }}) by (eapply wf_sub_weaken; auto).
  assert (s2 : {{ ⊢ Γ, A', A'[Wk] ⊆ Γ, A, A[Wk] }}).
  { eapply s_ctx_sub_ext_subtyp with (i := i); eauto. eapply s_sub_typ_eq; eauto using wf_exp_eq_sym. }
  destruct (s_eqctx_vars _ _ _ HA) as (V0 & V1 & V2).
  destruct (s_eqctx_vars _ _ _ HA') as (W0 & W1 & W2).
  assert (HE : {{ Γ, A, A[Wk] ⊢ Eq A[Wk∘Wk] #1 #0 : Type@i }}) by (eapply wf_eq; eauto).
  assert (HE' : {{ Γ, A', A'[Wk] ⊢ Eq A'[Wk∘Wk] #1 #0 : Type@i }}) by (eapply wf_eq; eauto).
  assert (HE'' : {{ Γ, A', A'[Wk] ⊢ Eq A[Wk∘Wk] #1 #0 : Type@i }}) by (eapply ctx_sub_exp; eauto).
  assert (Hcc : {{ ⊢ Γ, A', A'[Wk] }}) by eauto using wf_ctx_extend.
  assert (Hww : {{ Γ, A', A'[Wk] ⊢s Wk∘Wk : Γ }}) by (eapply wf_sub_compose; eauto using wf_sub_weaken).
  eapply s_ctx_sub_ext_subtyp with (i := i); eauto.
  eapply wf_exp_eq_eq_cong; [ eapply s_sub_typ_eq; eauto using wf_exp_eq_sym | eapply exp_eq_refl; exact W1 | eapply exp_eq_refl; exact W2 ].
Qed.

Lemma s_eqrec_cong_rhs : forall Γ i A A' M1 M2 M1' M2' j B B' BR' N N',
  {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ A' : Type@i }} -> {{ Γ ⊢ A ≈ A' : Type@i }} ->
  {{ Γ ⊢ M1 : A }} -> {{ Γ ⊢ M2 : A }} -> {{ Γ ⊢ M1' : A }} -> {{ Γ ⊢ M2' : A }} ->
  {{ Γ ⊢ M1 ≈ M1' : A }} -> {{ Γ ⊢ M2 ≈ M2' : A }} ->
  {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊢ B : Type@j }} ->
  {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊢ B' : Type@j }} ->
  {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊢ B ≈ B' : Type@j }} ->
  {{ Γ, A ⊢ BR' : B[Id,,#0,,refl A[Wk] #0] }} ->
  {{ Γ ⊢ N ≈ N' : Eq A M1 M2 }} -> {{ Γ ⊢ N : Eq A M1 M2 }} -> {{ Γ ⊢ N' : Eq A M1 M2 }} ->
  {{ Γ ⊢ eqrec N' as Eq A' M1' M2' return B' | refl -> BR' end : B[Id,,M1,,M2,,N] }}.
Proof.
  intros * HA HA' HAA' H1 H2 H1' H2' H11 H22 HB HB' HBB' HBR' HNN' HN HN'.
  assert (Hc : {{ ⊢ Γ }}) by eauto using s_exp_ctx.
  assert (Hcb : {{ ⊢ Γ, A }}) by eauto using wf_ctx_extend.
  assert (Hcb' : {{ ⊢ Γ, A' }}) by eauto using wf_ctx_extend.
  assert (HAA'' : {{ Γ ⊢ A' ≈ A : Type@i }}) by (eapply wf_exp_eq_sym; eauto).
  assert (Hs1 : {{ ⊢ Γ, A' ⊆ Γ, A }}) by (eapply s_ctx_eq_sub; eauto).
  assert (Hs3 : {{ ⊢ Γ, A', A'[Wk], Eq A'[Wk∘Wk] #1 #0 ⊆ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}) by (eapply s_eqctx_sub; eauto).
  assert (HB'' : {{ Γ, A', A'[Wk], Eq A'[Wk∘Wk] #1 #0 ⊢ B' : Type@j }}) by (eapply ctx_sub_exp; eauto).
  assert (H1'' : {{ Γ ⊢ M1' : A' }}) by (eapply s_conv; eauto).
  assert (H2'' : {{ Γ ⊢ M2' : A' }}) by (eapply s_conv; eauto).
  assert (HEq : {{ Γ ⊢ Eq A M1 M2 ≈ Eq A' M1' M2' : Type@i }}) by (eapply wf_exp_eq_eq_cong; eauto).
  assert (HN'' : {{ Γ ⊢ N' : Eq A' M1' M2' }}).
  { eapply s_conv; [ exact HN' | exact HEq | eapply wf_eq; eauto ]. }
  (* BR *)
  assert (HAw : {{ Γ, A ⊢ A[Wk] : Type@i }}) by (eapply s_wk_typ; eauto).
  assert (HAw' : {{ Γ, A' ⊢ A'[Wk] : Type@i }}) by (eapply s_wk_typ; eauto).
  assert (HAww : {{ Γ, A' ⊢ A[Wk] ≈ A'[Wk] : Type@i }}).
  { eapply s_sub_typ_eq; eauto using wf_sub_weaken. }
  assert (Hρe : {{ Γ, A ⊢s Id,,#0,,refl A[Wk] #0 : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}) by (eapply s_refl_ext_typ; eauto).
  assert (Hρe' : {{ Γ, A' ⊢s Id,,#0,,refl A'[Wk] #0 : Γ, A', A'[Wk], Eq A'[Wk∘Wk] #1 #0 }}) by (eapply s_refl_ext_typ; eauto).
  assert (Hρe1 : {{ Γ, A' ⊢s Id,,#0,,refl A'[Wk] #0 : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}).
  { eapply wf_sub_subtyp; [ exact Hρe' | eauto using s_ctx_sub_ctx_r | exact Hs3 ]. }
  assert (Hρe2 : {{ Γ, A' ⊢s Id,,#0,,refl A[Wk] #0 : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}) by (eapply ctx_sub_sub; eauto).
  assert (SE : {{ Γ, A' ⊢s Id,,#0,,refl A[Wk] #0 ≈ Id,,#0,,refl A'[Wk] #0 : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}).
  { assert (HAw'' : {{ Γ, A' ⊢ A[Wk] : Type@i }}) by (eapply s_wk_typ; eauto).
    assert (H0 : {{ Γ, A' ⊢ #0 : A[Wk] }}).
    { eapply s_conv; [ eapply wf_vlookup; eauto using ctx_lookup | eapply wf_exp_eq_sym; exact HAww | exact HAw'' ]. }
    assert (Hρ1 : {{ Γ, A ⊢s Id,,#0 : Γ, A, A[Wk] }}).
    { assert (H0A : {{ Γ, A ⊢ #0 : A[Wk] }}) by (eapply wf_vlookup; eauto using ctx_lookup).
      eapply s_sub_extend with (A' := {{{ A[Wk] }}}) (i := i); [ eapply wf_sub_id; exact Hcb | exact HAw | exact H0A | eapply wf_exp_eq_sym; eapply s_sub_id_eq; exact HAw ]. }
    assert (Hρ1' : {{ Γ, A' ⊢s Id,,#0 : Γ, A, A[Wk] }}) by (eapply ctx_sub_sub; eauto).
    destruct (s_eqctx_vars _ _ _ HA) as (V0 & V1 & V2).
    assert (HEA : {{ Γ, A, A[Wk] ⊢ Eq A[Wk∘Wk] #1 #0 : Type@i }}) by (eapply wf_eq; eauto).
    eapply s_sub_ext_eq with (i := i) (σ := {{{ Id,,#0 }}}) (σ' := {{{ Id,,#0 }}}); [ exact Hρ1' | exact Hρ1' | eapply sub_eq_refl; exact Hρ1' | exact HEA | ].
    eapply s_conv_eq with (i := i).
    - eapply wf_exp_eq_refl_cong with (A := {{{ A[Wk] }}}) (A' := {{{ A'[Wk] }}}) (i := i) (M := {{{ #0 }}}) (M' := {{{ #0 }}}); [ exact HAww | eapply exp_eq_refl; exact H0 ].
    - eapply wf_exp_eq_sym. eapply ctx_sub_exp_eq; [ eapply s_ewk_id0; exact HA | exact Hs1 ].
    - eapply s_sub_typ; [ exact Hρ1' | exact HEA ]. }
  assert (HBR'' : {{ Γ, A' ⊢ BR' : B'[Id,,#0,,refl A'[Wk] #0] }}).
  { assert (HB'1 : {{ Γ, A' ⊢s Id,,#0,,refl A[Wk] #0 : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}) by exact Hρe2.
    eapply s_conv; [ eapply ctx_sub_exp; [ exact HBR' | exact Hs1 ] | | eapply s_sub_typ; [ exact Hρe' | exact HB'' ] ].
    eapply wf_exp_eq_trans with (M' := {{{ B'[Id,,#0,,refl A[Wk] #0] }}}).
    - eapply s_sub_cong_typ with (Δ := {{{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}}); eauto using sub_eq_refl.
    - eapply s_sub_eq_typ with (Δ := {{{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}}); eauto. }
  assert (HN1 : {{ Γ ⊢ N' : Eq A M1' M2' }}).
  { eapply s_conv; [ exact HN' | | eapply wf_eq; eauto ].
    eapply wf_exp_eq_eq_cong; eauto using exp_eq_refl. }
  assert (Hρ' : {{ Γ ⊢s Id,,M1',,M2',,N' : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}) by (eapply s_eqrec_id_typ; eauto).
  assert (Hρ : {{ Γ ⊢s Id,,M1,,M2,,N : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}) by (eapply s_eqrec_id_typ; eauto).
  assert (Hid : {{ Γ ⊢s Id : Γ }}) by (eapply wf_sub_id; auto).
  assert (H1id : {{ Γ ⊢ M1 : A[Id] }}) by (eapply s_conv_id; eauto).
  assert (H1id' : {{ Γ ⊢ M1' : A[Id] }}) by (eapply s_conv_id; eauto).
  assert (H2id : {{ Γ ⊢ M2 : A[Id] }}) by (eapply s_conv_id; eauto).
  assert (H2id' : {{ Γ ⊢ M2' : A[Id] }}) by (eapply s_conv_id; eauto).
  assert (Hr1 : {{ Γ ⊢s Id,,M1 : Γ, A }}) by (eapply s_ext_typ; eauto).
  assert (Hr1' : {{ Γ ⊢s Id,,M1' : Γ, A }}) by (eapply s_ext_typ; eauto).
  assert (Hr2 : {{ Γ ⊢s Id,,M1,,M2 : Γ, A, A[Wk] }}) by (eapply s_ext2_typ with (i := i); eauto).
  assert (Hr2' : {{ Γ ⊢s Id,,M1',,M2' : Γ, A, A[Wk] }}) by (eapply s_ext2_typ with (i := i); eauto).
  destruct (s_eqctx_vars _ _ _ HA) as (V0 & V1 & V2).
  assert (HEA : {{ Γ, A, A[Wk] ⊢ Eq A[Wk∘Wk] #1 #0 : Type@i }}) by (eapply wf_eq; eauto).
  assert (E1 : {{ Γ ⊢s Id,,M1' ≈ Id,,M1 : Γ, A }}) by (eapply s_id_ext_eq; eauto using wf_exp_eq_sym).
  assert (E2 : {{ Γ ⊢s Id,,M1',,M2' ≈ Id,,M1,,M2 : Γ, A, A[Wk] }}).
  { eapply s_sub_ext_eq with (i := i) (σ := {{{ Id,,M1' }}}) (σ' := {{{ Id,,M1 }}}); [ exact Hr1' | exact Hr1 | exact E1 | exact HAw | ].
    eapply s_conv_eq; [ eapply wf_exp_eq_sym; exact H22 | eapply wf_exp_eq_sym; eapply s_wk_id_ext; eauto | eapply s_sub_typ; eauto using s_ext_typ ]. }
  assert (HNe : {{ Γ ⊢ N' ≈ N : (Eq A[Wk∘Wk] #1 #0)[Id,,M1,,M2] }}).
  { eapply s_conv_eq; [ eapply wf_exp_eq_sym; exact HNN' | eapply wf_exp_eq_sym; eapply s_ext2_eq_id; eauto | eapply s_sub_typ; eauto ]. }
  assert (SEq : {{ Γ ⊢s Id,,M1',,M2',,N' ≈ Id,,M1,,M2,,N : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}).
  { eapply s_sub_ext_eq with (i := i) (σ := {{{ Id,,M1',,M2' }}}) (σ' := {{{ Id,,M1,,M2 }}}); eauto. }
  eapply s_conv; [ eapply wf_eqrec with (j := j); eauto | | eapply s_sub_typ; eauto ].
  eapply wf_exp_eq_trans with (M' := {{{ B[Id,,M1',,M2',,N'] }}}).
  - eapply s_sub_typ_eq; [ exact Hρ' | eapply wf_exp_eq_sym; exact HBB' ].
  - eapply s_sub_eq_typ with (Δ := {{{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}}); eauto.
Qed.

(* ======== SynPresup.v ======== *)
From Coq Require Import List Arith Lia.
From Mctt.Core.Syntactic Require Import System.
Generalizable All Variables.

Lemma s_presup_mut :
  (forall Γ, {{ ⊢ Γ }} -> True) /\
  (forall Γ Γ', {{ ⊢ Γ ⊆ Γ' }} -> True) /\
  (forall Γ A M, {{ Γ ⊢ M : A }} -> exists i, {{ Γ ⊢ A : Type@i }}) /\
  (forall Γ Δ σ, {{ Γ ⊢s σ : Δ }} -> True) /\
  (forall Γ A M M', {{ Γ ⊢ M ≈ M' : A }} ->
     {{ Γ ⊢ M : A }} /\ {{ Γ ⊢ M' : A }} /\ exists i, {{ Γ ⊢ A : Type@i }}) /\
  (forall Γ Δ σ σ', {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Γ ⊢s σ : Δ }} /\ {{ Γ ⊢s σ' : Δ }}) /\
  (forall Γ A A', {{ Γ ⊢ A ⊆ A' }} -> exists i j, {{ Γ ⊢ A : Type@i }} /\ {{ Γ ⊢ A' : Type@j }}).
Proof.
  apply wf_judge_mut_ind; intros.
  1-4: exact I.
  (* exp *)
  - (* typ *) exists (S (S i)). eapply wf_typ; eauto.
  - exists 1. eapply wf_typ; eauto.
  - exists 0. eapply wf_nat; eauto.
  - exists 0. eapply wf_nat; eauto using s_exp_ctx.
  - (* natrec *) exists i. eapply s_sub_typ_id_ext with (A := {{{ ℕ }}}) (i := 0); eauto using wf_nat, s_exp_ctx.
  - (* pi *) exists (S i). eapply wf_typ; eauto using s_exp_ctx.
  - (* fn *) destruct H2 as [j Hj]. exists (max i j). eapply s_pi_typ; eauto.
  - (* app *) exists i. eapply s_sub_typ_id_ext; eauto.
  - (* sigma *) exists (S i). eapply wf_typ; eauto using s_exp_ctx.
  - (* pair *) exists i. eapply wf_sigma; eauto.
  - (* fst *) exists i. eauto.
  - (* snd *) exists i. eapply s_sub_typ_id_ext with (A := A); eauto using wf_fst.
  - (* var *) eapply s_lookup_typ; eauto.
  - (* eq *) exists (S i). eapply wf_typ; eauto using s_exp_ctx.
  - (* refl *) exists i. eapply wf_eq; eauto using wf_refl.
  - (* eqrec *) exists j. eapply s_sub_typ; [ | eassumption ].
    eapply s_eqrec_id_typ; eauto.
  - (* exp_sub *) destruct H2 as [i Hi]. exists i. eapply s_sub_typ; eauto.
  - (* exp_subtyp *) exists i. eauto.
  (* sub *)
  - exact I. - exact I. - exact I. - exact I. - exact I.
  (* exp_eq *)
  - (* typ_sub *)
    assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
    assert (Hd : {{ ⊢ Δ }}) by eauto using s_sub_ctx_r.
    repeat split.
    + eapply s_sub_typ; eauto using wf_typ.
    + eapply wf_typ; auto.
    + exists (S (S i)). eapply wf_typ; auto.
  - (* nat_sub *)
    assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
    assert (Hd : {{ ⊢ Δ }}) by eauto using s_sub_ctx_r.
    repeat split.
    + eapply s_sub_typ; eauto using wf_nat.
    + eapply wf_nat; auto.
    + exists 1. eapply wf_typ; auto.
  - (* zero_sub *)
    assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
    assert (Hd : {{ ⊢ Δ }}) by eauto using s_sub_ctx_r.
    repeat split.
    + eapply s_sub_exp_nat; eauto using wf_zero.
    + eapply wf_zero; auto.
    + exists 0. eapply wf_nat; auto.
  - (* succ_sub *)
    assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
    repeat split.
    + eapply s_sub_exp_nat; eauto using wf_succ.
    + eapply wf_succ. eapply s_sub_exp_nat; eauto.
    + exists 0. eapply wf_nat; auto.
  - (* succ_cong *)
    destruct H0 as (H1 & H2 & _).
    repeat split; eauto using wf_succ.
    exists 0. eapply wf_nat; eauto using s_exp_ctx.
  - (* natrec_cong *)
    destruct H2 as (HA1 & HA' & _), H4 as (HZ & HZ' & _), H6 as (HS & HS' & _), H8 as (HM & HM' & _).
    repeat split.
    + eapply wf_natrec; eauto.
    + eapply s_natrec_cong_rhs; eauto.
    + exists i. eapply s_sub_typ_id_ext with (A := {{{ ℕ }}}) (i := 0); eauto using wf_nat, s_exp_ctx.
  - (* natrec_sub *)
    assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
    assert (Hd : {{ ⊢ Δ }}) by eauto using s_sub_ctx_r.
    assert (Hn : {{ Δ ⊢ ℕ : Type@0 }}) by (eapply wf_nat; auto).
    repeat split.
    + eapply s_conv; [ eapply wf_exp_sub; [ eassumption | eapply wf_natrec; eauto ] | | ].
      * eapply s_comp_idext with (B := {{{ ℕ }}}) (j := 0); eauto.
      * eapply s_sub_typ; eauto using s_sub_ext_self.
    + eapply s_natrec_sub_rhs; eauto.
    + exists i. eapply s_sub_typ; eauto using s_sub_ext_self.
  - (* nat_beta_zero *)
    assert (Hc : {{ ⊢ Γ }}) by eauto using s_exp_ctx.
    repeat split.
    + eapply wf_natrec; eauto using wf_zero.
    + eauto.
    + exists i. eapply s_sub_typ_id_ext with (A := {{{ ℕ }}}) (i := 0); eauto using wf_nat, wf_zero.
  - (* nat_beta_succ *)
    assert (Hc : {{ ⊢ Γ }}) by eauto using s_exp_ctx.
    repeat split.
    + eapply wf_natrec; eauto using wf_succ.
    + eapply s_natrec_beta_succ_rhs; eauto.
    + exists i. eapply s_sub_typ_id_ext with (A := {{{ ℕ }}}) (i := 0); eauto using wf_nat, wf_succ.
  - (* pi_sub *)
    assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
    repeat split.
    + eapply s_sub_typ; eauto using wf_pi.
    + eapply wf_pi; [ eapply s_sub_typ; eauto | eapply s_sub_typ; eauto using s_q_typ_refl ].
    + exists (S i). eapply wf_typ; auto.
  - (* pi_cong *)
    destruct H2 as (HA1 & HA' & _), H4 as (HB & HB' & _).
    assert (Hs : {{ ⊢ Γ, A' ⊆ Γ, A }}) by eauto using s_ctx_eq_sub.
    repeat split.
    + eapply wf_pi; eauto.
    + eapply wf_pi; eauto. eapply ctx_sub_exp; eauto.
    + exists (S i). eapply wf_typ; eauto using s_exp_ctx.
  - (* fn_cong *)
    destruct H2 as (HA1 & HA' & _), H4 as (HM & HM' & [j HB]).
    assert (Hs : {{ ⊢ Γ, A' ⊆ Γ, A }}) by eauto using s_ctx_eq_sub.
    repeat split.
    + eapply wf_fn; eauto.
    + eapply s_conv with (A := {{{ Π A' B }}}) (i := max i j).
      * eapply wf_fn; eauto. eapply ctx_sub_exp; eauto.
      * eapply s_pi_dom_eq; eauto.
      * eapply s_pi_typ; eauto.
    + exists (max i j). eapply s_pi_typ; eauto.
  - (* fn_sub *)
    destruct H4 as [j HB].
    assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
    assert (HAk : {{ Δ ⊢ A : Type@(max i j) }}) by (eapply s_lift; eauto; lia).
    assert (HBk : {{ Δ, A ⊢ B : Type@(max i j) }}) by (eapply s_lift; eauto; lia).
    assert (HPi : {{ Δ ⊢ Π A B : Type@(max i j) }}) by eauto using wf_pi.
    repeat split.
    + eapply wf_exp_sub; eauto using wf_fn.
    + eapply s_conv with (A := {{{ Π A[σ] B[q σ] }}}) (i := max i j).
      * eapply wf_fn; [ eapply s_sub_typ; eauto | eapply wf_exp_sub; eauto using s_q_typ_refl ].
      * eapply wf_exp_eq_sym. eapply wf_exp_eq_pi_sub; eauto.
      * eapply s_sub_typ; eauto.
    + exists (max i j). eapply s_sub_typ; eauto.
  - (* app_cong *)
    destruct H4 as (HM & HM' & _), H6 as (HN & HN' & _).
    assert (Hid : {{ Γ ⊢s Id,,N' ≈ Id,,N : Γ, A }}) by (eapply s_id_ext_eq; eauto using wf_exp_eq_sym).
    repeat split.
    + eapply wf_app; eauto.
    + eapply s_conv with (A := {{{ B[Id,,N'] }}}) (i := i).
      * eapply wf_app; eauto.
      * eapply s_sub_cong_typ with (Δ := {{{ Γ, A }}}); eauto using s_sub_id_ext, exp_eq_refl.
      * eapply s_sub_typ_id_ext; eauto.
    + exists i. eapply s_sub_typ_id_ext; eauto.
  - (* app_sub *)
    assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
    assert (HM' : {{ Γ ⊢ M[σ] : Π A[σ] B[q σ] }}).
    { eapply s_conv; [ eapply wf_exp_sub; eauto | eapply wf_exp_eq_pi_sub; eauto | eapply wf_pi; [ eapply s_sub_typ; eauto | eapply s_sub_typ; eauto using s_q_typ_refl ] ]. }
    assert (HN' : {{ Γ ⊢ N[σ] : A[σ] }}) by (eapply wf_exp_sub; eauto).
    repeat split.
    + eapply s_conv; [ eapply wf_exp_sub; [ eassumption | eapply wf_app; eauto ] | eapply s_comp_idext with (B := A) (j := i); eauto | eapply s_sub_typ; eauto using s_sub_ext_self ].
    + eapply s_conv; [ eapply wf_app; [ eapply s_sub_typ; eauto | eapply s_sub_typ; eauto using s_q_typ_refl | exact HM' | exact HN' ] | | eapply s_sub_typ; eauto using s_sub_ext_self ].
      eapply s_q_idext; eauto.
    + exists i. eapply s_sub_typ; eauto using s_sub_ext_self.
  - (* pi_beta *)
    repeat split.
    + eapply wf_app; eauto using wf_fn.
    + eapply wf_exp_sub; eauto using s_sub_id_ext.
    + exists i. eapply s_sub_typ_id_ext; eauto.
  - (* pi_eta *)
    repeat split.
    + eauto.
    + eapply wf_fn; eauto using s_eta_app_typ.
    + exists i. eapply wf_pi; eauto.
  - (* sigma_sub *)
    assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
    repeat split.
    + eapply s_sub_typ; eauto using wf_sigma.
    + eapply wf_sigma; [ eapply s_sub_typ; eauto | eapply s_sub_typ; eauto using s_q_typ_refl ].
    + exists (S i). eapply wf_typ; auto.
  - (* sigma_cong *)
    destruct H2 as (HA1 & HA' & _), H4 as (HB & HB' & _).
    assert (Hs : {{ ⊢ Γ, A' ⊆ Γ, A }}) by eauto using s_ctx_eq_sub.
    repeat split.
    + eapply wf_sigma; eauto.
    + eapply wf_sigma; eauto. eapply ctx_sub_exp; eauto.
    + exists (S i). eapply wf_typ; eauto using s_exp_ctx.
  - (* pair_cong *)
    destruct H2 as (HA1 & HA' & _), H4 as (HB & HB' & _), H6 as (HM & HM' & _), H8 as (HN & HN' & _).
    assert (Hs : {{ ⊢ Γ, A' ⊆ Γ, A }}) by eauto using s_ctx_eq_sub.
    assert (HB'' : {{ Γ, A ⊢ B' : Type@i }}) by eauto.
    repeat split.
    + eapply wf_pair; eauto.
    + eapply s_conv with (A := {{{ Σ A' B' }}}) (i := i).
      * eapply wf_pair.
        -- exact HA'.
        -- eapply ctx_sub_exp; eauto.
        -- eapply s_conv; eauto.
        -- eapply s_conv with (A := {{{ B[Id,,M] }}}) (i := i); [ exact HN' | | eapply s_sub_typ_id_ext; eauto ].
           eapply s_sub_cong_typ with (Δ := {{{ Γ, A }}}); eauto using s_sub_id_ext, s_id_ext_eq.
      * eapply s_sigma_cong_flip; eauto.
      * eapply wf_sigma; eauto.
    + exists i. eapply wf_sigma; eauto.
  - (* pair_sub *)
    assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
    assert (Hq : {{ Γ, A[σ] ⊢s q σ : Δ, A }}) by eauto using s_q_typ_refl.
    assert (HAs : {{ Γ ⊢ A[σ] : Type@i }}) by (eapply s_sub_typ; eauto).
    assert (HBs : {{ Γ, A[σ] ⊢ B[q σ] : Type@i }}) by (eapply s_sub_typ; eauto).
    assert (HMs : {{ Γ ⊢ M[σ] : A[σ] }}) by (eapply wf_exp_sub; eauto).
    assert (HSs : {{ Γ ⊢ B[q σ][Id,,M[σ]] : Type@i }}) by (eapply s_sub_typ_id_ext; eauto).
    assert (HPs : {{ Γ ⊢ (Σ A B)[σ] : Type@i }}) by (eapply s_sub_typ; eauto using wf_sigma).
    repeat split.
    + eapply wf_exp_sub; eauto using wf_pair.
    + eapply s_conv with (A := {{{ Σ A[σ] B[q σ] }}}) (i := i).
      * eapply wf_pair; eauto.
        eapply s_conv; [ eapply wf_exp_sub; eassumption | | exact HSs ].
        eapply wf_exp_eq_trans; [ eapply s_comp_idext with (B := A) (j := i); eauto |].
        eapply wf_exp_eq_sym. eapply s_q_idext; eauto.
      * eapply wf_exp_eq_sym. eapply wf_exp_eq_sigma_sub; eauto.
      * exact HPs.
    + exists i. exact HPs.
  - (* fst_cong *)
    destruct H4 as (HM & HM' & _).
    repeat split; eauto using wf_fst.
  - (* fst_sub *)
    assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
    repeat split.
    + eapply wf_exp_sub; eauto using wf_fst.
    + eapply wf_fst with (B := {{{ B[q σ] }}}) (i := i); [ eapply s_sub_typ; eauto | eapply s_sub_typ; eauto using s_q_typ_refl | ].
      eapply s_conv; [ eapply wf_exp_sub; eassumption | eapply wf_exp_eq_sigma_sub; eauto | ].
      eapply wf_sigma; [ eapply s_sub_typ; eauto | eapply s_sub_typ; eauto using s_q_typ_refl ].
    + exists i. eapply s_sub_typ; eauto.
  - (* snd_cong *)
    destruct H4 as (HM & HM' & _).
    assert (Hfst : {{ Γ ⊢ fst M ≈ fst M' : A }}) by (eapply wf_exp_eq_fst_cong; eauto).
    assert (Hid : {{ Γ ⊢s Id,,fst M' ≈ Id,,fst M : Γ, A }}) by (eapply s_id_ext_eq; eauto using wf_exp_eq_sym).
    repeat split.
    + eapply wf_snd; eauto.
    + eapply s_conv with (A := {{{ B[Id,,fst M'] }}}) (i := i).
      * eapply wf_snd; eauto.
      * eapply s_sub_cong_typ with (Δ := {{{ Γ, A }}}); eauto using s_sub_id_ext, wf_fst, exp_eq_refl.
      * eapply s_sub_typ_id_ext with (A := A); eauto using wf_fst.
    + exists i. eapply s_sub_typ_id_ext with (A := A); eauto using wf_fst.
  - (* snd_sub *)
    assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
    assert (Hq : {{ Γ, A[σ] ⊢s q σ : Δ, A }}) by eauto using s_q_typ_refl.
    assert (HAs : {{ Γ ⊢ A[σ] : Type@i }}) by (eapply s_sub_typ; eauto).
    assert (HBs : {{ Γ, A[σ] ⊢ B[q σ] : Type@i }}) by (eapply s_sub_typ; eauto).
    assert (HMs : {{ Γ ⊢ M[σ] : Σ A[σ] B[q σ] }}).
    { eapply s_conv; [ eapply wf_exp_sub; eassumption | eapply wf_exp_eq_sigma_sub; eauto | eapply wf_sigma; eauto ]. }
    assert (Hfs : {{ Γ ⊢ fst M[σ] : A[σ] }}) by (eapply wf_fst; eauto).
    assert (Hs1 : {{ Γ ⊢s σ,,fst M[σ] : Δ, A }}) by (eapply wf_sub_extend; eauto).
    repeat split.
    + eapply s_conv; [ eapply wf_exp_sub; [ eassumption | eapply wf_snd; eauto ] | | eapply s_sub_typ; eauto ].
      eapply wf_exp_eq_trans; [ eapply s_comp_idext with (B := A) (j := i); eauto using wf_fst |].
      eapply s_sub_cong_typ with (Δ := {{{ Δ, A }}}); [ eapply s_sub_ext_self; eauto using wf_fst | | eapply exp_eq_refl; eauto ].
      eapply s_sub_ext_eq with (i := i) (σ := {{{ σ }}}) (σ' := {{{ σ }}}); [ eassumption | eassumption | eapply sub_eq_refl; eassumption | eassumption | eapply wf_exp_eq_fst_sub; eauto ].
    + eapply s_conv; [ eapply wf_snd; eauto | | eapply s_sub_typ; eauto ].
      eapply s_q_idext; eauto.
    + exists i. eapply s_sub_typ; eauto.
  - (* fst_beta *)
    repeat split.
    + eapply wf_fst; eauto using wf_pair.
    + eauto.
    + exists i. eauto.
  - (* snd_beta *)
    assert (Hfst : {{ Γ ⊢ fst (⟨ M : A ; N : B ⟩) ≈ M : A }}) by (eapply wf_exp_eq_fst_beta; eauto).
    assert (Hpair : {{ Γ ⊢ ⟨ M : A ; N : B ⟩ : Σ A B }}) by (eapply wf_pair; eauto).
    repeat split.
    + eapply s_conv with (A := {{{ B[Id,,fst (⟨ M : A ; N : B ⟩)] }}}) (i := i).
      * eapply wf_snd; eauto.
      * eapply s_sub_cong_typ with (Δ := {{{ Γ, A }}}); eauto using s_sub_id_ext, wf_fst, s_id_ext_eq, exp_eq_refl.
      * eapply s_sub_typ_id_ext with (A := A); eauto.
    + eauto.
    + exists i. eapply s_sub_typ_id_ext with (A := A); eauto.
  - (* sigma_eta *)
    repeat split.
    + eauto.
    + eapply wf_pair; eauto using wf_fst, wf_snd.
    + exists i. eapply wf_sigma; eauto.
  - (* eq_sub *)
    assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
    repeat split.
    + eapply s_sub_typ; eauto using wf_eq.
    + eapply wf_eq; [ eapply s_sub_typ; eauto | eapply wf_exp_sub; eauto | eapply wf_exp_sub; eauto ].
    + exists (S i). eapply wf_typ; auto.
  - (* refl_sub *)
    assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
    assert (HE : {{ Γ ⊢ (Eq A M M)[σ] : Type@i }}) by (eapply s_sub_typ; eauto using wf_eq).
    repeat split.
    + eapply wf_exp_sub; eauto using wf_refl.
    + eapply s_conv with (A := {{{ Eq A[σ] M[σ] M[σ] }}}) (i := i).
      * eapply wf_refl; [ eapply s_sub_typ; eauto | eapply wf_exp_sub; eauto ].
      * eapply wf_exp_eq_sym. eapply wf_exp_eq_eq_sub; eauto.
      * exact HE.
    + exists i. exact HE.
  - (* eqrec_sub *)
    assert (Hc : {{ ⊢ Γ }}) by eauto using s_sub_ctx_l.
    assert (HE : {{ Γ ⊢ B[σ,,M1[σ],,M2[σ],,N[σ]] : Type@j }}).
    { eapply s_sub_typ; [ | eassumption ].
      eapply s_eqrec_sub_typ; eauto.
      - eapply wf_exp_sub; eauto.
      - eapply wf_exp_sub; eauto.
      - eapply s_conv; [ eapply wf_exp_sub; eassumption | eapply wf_exp_eq_eq_sub; eauto | ].
        eapply wf_eq; [ eapply s_sub_typ; eauto | eapply wf_exp_sub; eauto | eapply wf_exp_sub; eauto ]. }
    repeat split.
    + eapply s_conv; [ eapply wf_exp_sub; [ eassumption | eapply wf_eqrec; eauto ] | | exact HE ].
      eapply s_eqrec_sub_lhs_eq; eauto.
    + eapply s_eqrec_sub_rhs; eauto.
    + exists j. exact HE.
  - (* eq_cong *)
    destruct H0 as (HA1 & HA' & _), H2 as (HM & HM' & _), H4 as (HN & HN' & _).
    assert (Hc : {{ ⊢ Γ }}) by eauto using s_exp_ctx.
    repeat split.
    + eapply wf_eq; eauto.
    + eapply wf_eq; eauto; eapply s_conv; eauto.
    + exists (S i). eapply wf_typ; auto.
  - (* refl_cong *)
    destruct H0 as (HA1 & HA' & _), H2 as (HM & HM' & _).
    assert (HE : {{ Γ ⊢ Eq A M M : Type@i }}) by (eapply wf_eq; eauto).
    repeat split.
    + eapply wf_refl; eauto.
    + eapply s_conv with (A := {{{ Eq A' M' M' }}}) (i := i).
      * eapply wf_refl; [ eauto | eapply s_conv; eauto ].
      * eapply wf_exp_eq_eq_cong; [ eapply wf_exp_eq_sym; eauto | | ].
        -- eapply s_conv_eq; [ eapply wf_exp_eq_sym; eassumption | eassumption | eauto ].
        -- eapply s_conv_eq; [ eapply wf_exp_eq_sym; eassumption | eassumption | eauto ].
      * exact HE.
    + exists i. exact HE.
  - (* eqrec_cong *)
    destruct H6 as (HA1 & HA' & _), H8 as (HM1a & HM1b & _), H10 as (HM2a & HM2b & _),
             H12 as (HB1 & HB' & _), H14 as (HBR1 & HBR' & _), H16 as (HN1 & HN' & _).
    repeat split.
    + eapply wf_eqrec; [ exact H | exact H1 | exact H3 | exact HB1 | exact HBR1 | exact HN1 ].
    + eapply (s_eqrec_cong_rhs Γ i A A' M1 M2 M1' M2' j B B' BR' N N'); eauto.
    + exists j. eapply s_sub_typ; [ | eassumption ]. eapply s_eqrec_id_typ; eauto.
  - (* eqrec_beta *)
    assert (Hc : {{ ⊢ Γ }}) by eauto using s_exp_ctx.
    assert (Hr : {{ Γ ⊢ refl A M : Eq A M M }}) by (eapply wf_refl; eauto).
    repeat split.
    + eapply wf_eqrec; eauto.
    + eapply s_eqrec_beta_rhs; eauto.
    + exists j. eapply s_sub_typ; [ | eassumption ]. eapply s_eqrec_id_typ; eauto.
  - (* var *)
    repeat split.
    + eapply wf_vlookup; eauto.
    + eapply wf_vlookup; eauto.
    + eapply s_lookup_typ; eauto.
  - (* var_0_sub *)
    assert (Hc : {{ ⊢ Δ, A }}) by eauto using wf_ctx_extend, s_sub_ctx_r.
    assert (Hext : {{ Γ ⊢s σ,,M : Δ, A }}) by (eapply wf_sub_extend; eauto).
    repeat split.
    + eapply s_conv; [ eapply wf_exp_sub; [ exact Hext | eapply wf_vlookup; eauto using ctx_lookup ] | | eapply s_sub_typ; eauto ].
      eapply s_wk_ext_typ_eq; eauto.
    + exact H3.
    + exists i. eapply s_sub_typ; eauto.
  - (* var_S_sub *)
    assert (HB : exists j, {{ Δ ⊢ B : Type@j }}) by (eapply s_lookup_typ; eauto using s_sub_ctx_r).
    destruct HB as [j HB].
    assert (Hc : {{ ⊢ Δ, A }}) by eauto using wf_ctx_extend, s_sub_ctx_r.
    assert (Hext : {{ Γ ⊢s σ,,M : Δ, A }}) by (eapply wf_sub_extend; eauto).
    repeat split.
    + eapply s_conv; [ eapply wf_exp_sub; [ exact Hext | eapply wf_vlookup; eauto using ctx_lookup ] | | eapply s_sub_typ; eauto ].
      eapply s_wk_ext_typ_eq with (A := A); eauto.
    + eapply wf_exp_sub; eauto. eapply wf_vlookup; eauto using s_sub_ctx_r.
    + exists j. eapply s_sub_typ; eauto.
  - (* var_weaken *)
    assert (HA : exists j, {{ Γ ⊢ A : Type@j }}) by (eapply s_lookup_typ; eauto using s_wf_ctx_inv_ctx).
    destruct HA as [j HA].
    repeat split.
    + eapply wf_exp_sub; [ eapply wf_sub_weaken; eassumption | eapply wf_vlookup; [ eapply s_wf_ctx_inv_ctx; eassumption | eassumption ] ].
    + eapply wf_vlookup; eauto using ctx_lookup.
    + exists j. eapply s_wk_typ; eauto.
  - (* sub_cong *)
    destruct H0 as (HM & HM' & [i HA]), H2 as (Hs1 & Hs2).
    repeat split.
    + eapply wf_exp_sub; eauto.
    + eapply s_conv; [ eapply wf_exp_sub; eassumption | eapply wf_exp_eq_sym; eapply s_sub_eq_typ; eauto | eapply s_sub_typ; eauto ].
    + exists i. eapply s_sub_typ; eauto.
  - (* sub_id *)
    destruct H0 as [i HA].
    assert (Hc : {{ ⊢ Γ }}) by eauto using s_exp_ctx.
    repeat split.
    + eapply s_conv; [ eapply wf_exp_sub; [ eapply wf_sub_id; auto | eassumption ] | eapply s_sub_id_eq; eauto | eauto ].
    + eauto.
    + eauto.
  - (* sub_compose *)
    destruct H4 as [i HA].
    repeat split.
    + eapply wf_exp_sub; eauto using wf_sub_compose.
    + eapply s_conv with (A := {{{ A[σ][τ] }}}) (i := i).
      * eapply wf_exp_sub; eauto using wf_exp_sub.
      * eapply wf_exp_eq_sym. eapply s_sub_comp_eq; eauto.
      * eapply s_sub_typ; eauto using wf_sub_compose.
    + exists i. eapply s_sub_typ; eauto using wf_sub_compose.
  - (* subtyp *)
    destruct H0 as (HM & HM' & _).
    repeat split; eauto using wf_exp_subtyp.
  - (* sym *)
    destruct H0 as (? & ? & ?). repeat split; eauto.
  - (* trans *)
    destruct H0 as (? & ? & ?), H2 as (? & ? & ?). repeat split; eauto.
  (* sub_eq *)
  - repeat split; eauto using wf_sub_id.
  - repeat split; eauto using wf_sub_weaken.
  - destruct H0 as (? & ?), H2 as (? & ?). split; eapply wf_sub_compose; eauto.
  - destruct H0 as (S1 & S2), H4 as (HM1 & HM2 & _).
    split.
    + eapply wf_sub_extend; eauto.
    + eapply wf_sub_extend; eauto. eapply s_conv; [ exact HM2 | eapply s_sub_eq_typ; eauto | eapply s_sub_typ; eauto ].
  - split; [ eapply wf_sub_compose; eauto using wf_sub_id, s_sub_ctx_r | assumption ].
  - split; [ eapply wf_sub_compose; eauto using wf_sub_id, s_sub_ctx_l | assumption ].
  - split.
    + eapply wf_sub_compose; [ eassumption | eapply wf_sub_compose; eassumption ].
    + eapply wf_sub_compose; [ eapply wf_sub_compose; eassumption | eassumption ].
  - split.
    + eapply wf_sub_compose; [ eassumption | eapply wf_sub_extend; eauto ].
    + eapply wf_sub_extend; [ eapply wf_sub_compose; eauto | eauto | ].
      eapply s_conv; [ eapply wf_exp_sub; eassumption | eapply wf_exp_eq_sym; eapply s_sub_comp_eq; eauto | eapply s_sub_typ; eauto using wf_sub_compose ].
  - assert (Hc : {{ ⊢ Γ, A }}) by eauto using wf_ctx_extend, s_sub_ctx_r.
    split.
    + eapply wf_sub_compose; [ eapply wf_sub_extend; eauto | eapply wf_sub_weaken; auto ].
    + assumption.
  - assert (Hc : {{ ⊢ Γ, A }}) by eauto using s_sub_ctx_r.
    destruct (s_wf_ctx_inv _ _ Hc) as [Hc' [i HA]].
    split.
    + assumption.
    + eapply wf_sub_extend; [ eapply wf_sub_compose; eauto using wf_sub_weaken | eauto | ].
      eapply s_conv; [ eapply wf_exp_sub; [ eassumption | eapply wf_vlookup; eauto using ctx_lookup ] | eapply wf_exp_eq_sym; eapply s_sub_comp_eq; eauto using wf_sub_weaken | eapply s_sub_typ; eauto using wf_sub_compose, wf_sub_weaken ].
  - destruct H0 as (? & ?). split; auto.
  - destruct H0 as (? & ?), H2 as (? & ?). split; auto.
  - destruct H0 as (? & ?). split; eapply wf_sub_subtyp; eauto.
  (* subtyp *)
  - destruct H2 as (HM & _ & _). exists i, i. split; auto.
  - destruct H0 as (i & j & ? & ?), H2 as (j' & k & ? & ?). exists i, k. split; auto.
  - exists (S i), (S j). split; eapply wf_typ; auto.
  - exists i, i. split; eapply wf_pi; eauto.
  - exists i, i. split; eapply wf_sigma; eauto.
Qed.

(* ======== SynCor.v ======== *)
From Coq Require Import List Arith Lia.
From Mctt.Core.Syntactic Require Import System.
Generalizable All Variables.

(** * Presupposition *)
Lemma presup_ctx_sub : forall Γ Γ', {{ ⊢ Γ ⊆ Γ' }} -> {{ ⊢ Γ }} /\ {{ ⊢ Γ' }}.
Proof. apply s_ctx_sub_ctx. Qed.

Lemma presup_exp : forall Γ M A, {{ Γ ⊢ M : A }} -> {{ ⊢ Γ }} /\ exists i, {{ Γ ⊢ A : Type@i }}.
Proof.
  intros. split; [ eapply s_exp_ctx; eauto | eapply (proj1 (proj2 (proj2 s_presup_mut))); eauto ].
Qed.

Lemma presup_sub : forall Γ σ Δ, {{ Γ ⊢s σ : Δ }} -> {{ ⊢ Γ }} /\ {{ ⊢ Δ }}.
Proof. intros. eapply s_sub_ctx; eauto. Qed.

Lemma presup_exp_eq : forall Γ M M' A, {{ Γ ⊢ M ≈ M' : A }} ->
  {{ Γ ⊢ M : A }} /\ {{ Γ ⊢ M' : A }} /\ exists i, {{ Γ ⊢ A : Type@i }}.
Proof. intros. eapply (proj1 (proj2 (proj2 (proj2 (proj2 s_presup_mut))))); eauto. Qed.

Lemma presup_sub_eq : forall Γ σ σ' Δ, {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Γ ⊢s σ : Δ }} /\ {{ Γ ⊢s σ' : Δ }}.
Proof. intros. eapply (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 s_presup_mut)))))); eauto. Qed.

Lemma presup_subtyp : forall Γ A A', {{ Γ ⊢ A ⊆ A' }} ->
  exists i j, {{ Γ ⊢ A : Type@i }} /\ {{ Γ ⊢ A' : Type@j }}.
Proof. intros. eapply (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 s_presup_mut)))))); eauto. Qed.

Lemma wf_ctx_extend_inv : forall Γ A, {{ ⊢ Γ, A }} -> {{ ⊢ Γ }} /\ exists i, {{ Γ ⊢ A : Type@i }}.
Proof. apply s_wf_ctx_inv. Qed.

(** * Context subtyping *)
Lemma ctx_sub_refl : forall Γ, {{ ⊢ Γ }} -> {{ ⊢ Γ ⊆ Γ }}.
Proof. apply s_ctx_sub_refl_mut. Qed.

Lemma ctx_sub_trans : forall Γ Γ' Γ'', {{ ⊢ Γ ⊆ Γ' }} -> {{ ⊢ Γ' ⊆ Γ'' }} -> {{ ⊢ Γ ⊆ Γ'' }}.
Proof.
  intros Γ Γ' Γ'' H1 H2. revert Γ Γ' H1 H2.
  induction Γ'' as [| A2 Γ2 IH]; intros Γ Γ' H1 H2.
  - inversion H2; subst. inversion H1; subst. constructor.
  - destruct (s_ctx_sub_inv_ext _ _ _ H2) as (Γ0' & A1 & j & -> & Hs2 & HA1 & HA2 & Hst2).
    destruct (s_ctx_sub_inv_ext _ _ _ H1) as (Γ0 & A0 & i & -> & Hs1 & HA0 & HA1' & Hst1).
    assert (Hs : {{ ⊢ Γ0 ⊆ Γ2 }}) by (eapply IH; eauto).
    assert (Hst : {{ Γ0 ⊢ A1 ⊆ A2 }}) by (eapply ctx_sub_subtyp; eauto).
    eapply wf_ctx_sub_extend with (i := max i j); eauto.
    + eapply s_lift; eauto. lia.
    + eapply s_lift; eauto. lia.
    + eapply wf_subtyp_trans; eauto.
Qed.

(** * Type conversion *)
Lemma exp_conv : forall Γ M A A' i, {{ Γ ⊢ M : A }} -> {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ M : A' }}.
Proof.
  intros * HM HA. destruct (presup_exp_eq _ _ _ _ HA) as (_ & HA' & _).
  eapply s_conv; eauto.
Qed.

Lemma exp_eq_conv : forall Γ M M' A A' i,
  {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ M ≈ M' : A' }}.
Proof.
  intros * HM HA. destruct (presup_exp_eq _ _ _ _ HA) as (_ & HA' & _).
  eapply s_conv_eq; eauto.
Qed.

(* ======== SynCore.v ======== *)
From Coq Require Import List Arith Lia.
From Mctt.Core.Syntactic Require Import System.
Generalizable All Variables.

(** * Post-presupposition toolbox (hint friendly forms) *)

Lemma s_exp_ty : forall Γ M A, {{ Γ ⊢ M : A }} -> exists i, {{ Γ ⊢ A : Type@i }}.
Proof. intros. destruct (presup_exp _ _ _ H) as [_ ?]; auto. Qed.

Lemma s_exp_eq_l : forall Γ M M' A, {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ M : A }}.
Proof. intros. destruct (presup_exp_eq _ _ _ _ H) as (? & ? & ?); auto. Qed.
Lemma s_exp_eq_r : forall Γ M M' A, {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ M' : A }}.
Proof. intros. destruct (presup_exp_eq _ _ _ _ H) as (? & ? & ?); auto. Qed.
Lemma s_sub_eq_l : forall Γ σ σ' Δ, {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Γ ⊢s σ : Δ }}.
Proof. intros. destruct (presup_sub_eq _ _ _ _ H); auto. Qed.
Lemma s_sub_eq_r : forall Γ σ σ' Δ, {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Γ ⊢s σ' : Δ }}.
Proof. intros. destruct (presup_sub_eq _ _ _ _ H); auto. Qed.
Lemma s_subtyp_l : forall Γ A A', {{ Γ ⊢ A ⊆ A' }} -> exists i, {{ Γ ⊢ A : Type@i }}.
Proof. intros. destruct (presup_subtyp _ _ _ H) as (? & ? & ? & ?); eauto. Qed.
Lemma s_subtyp_r : forall Γ A A', {{ Γ ⊢ A ⊆ A' }} -> exists i, {{ Γ ⊢ A' : Type@i }}.
Proof. intros. destruct (presup_subtyp _ _ _ H) as (? & ? & ? & ?); eauto. Qed.

(** type equality gives well-typedness of both sides *)
Lemma s_ty_eq_l : forall Γ A A' i, {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ A : Type@i }}.
Proof. intros; eapply s_exp_eq_l; eauto. Qed.
Lemma s_ty_eq_r : forall Γ A A' i, {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ A' : Type@i }}.
Proof. intros; eapply s_exp_eq_r; eauto. Qed.

(** conversion *)
Lemma s_conv_subtyp : forall Γ M A A', {{ Γ ⊢ M : A }} -> {{ Γ ⊢ A ⊆ A' }} -> {{ Γ ⊢ M : A' }}.
Proof.
  intros. destruct (presup_subtyp _ _ _ H0) as (i & j & _ & ?).
  eapply wf_exp_subtyp; eauto.
Qed.

Lemma s_subtyp_of_eq : forall Γ A A' i, {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ A ⊆ A' }}.
Proof. intros. eapply wf_subtyp_refl; eauto using s_ty_eq_r. Qed.

Lemma s_exp_eq_subtyp_conv : forall Γ M M' A A', {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ A ⊆ A' }} -> {{ Γ ⊢ M ≈ M' : A' }}.
Proof.
  intros. destruct (presup_subtyp _ _ _ H0) as (i & j & _ & ?).
  eapply wf_exp_eq_subtyp; eauto.
Qed.

(** substitutions *)
Lemma s_sub_id_ext_N : forall Γ N A, {{ Γ ⊢ N : A }} -> {{ Γ ⊢s Id,,N : Γ, A }}.
Proof. intros. destruct (presup_exp _ _ _ H) as [? [? ?]]. eapply s_sub_id_ext; eauto. Qed.

Lemma s_wk_exp_ty : forall Γ B M A j, {{ Γ ⊢ B : Type@j }} -> {{ Γ ⊢ M : A }} -> {{ Γ, B ⊢ M[Wk] : A[Wk] }}.
Proof. intros. eapply s_wk_exp; eauto using wf_ctx_extend, s_exp_ctx. Qed.

Lemma s_wk_ty_ty : forall Γ B A i j, {{ Γ ⊢ B : Type@j }} -> {{ Γ ⊢ A : Type@i }} -> {{ Γ, B ⊢ A[Wk] : Type@i }}.
Proof. intros. eapply s_wk_typ; eauto using wf_ctx_extend, s_exp_ctx. Qed.

Lemma s_sub_exp_eq_comp : forall Γ Γ' Γ'' τ σ M A,
    {{ Γ ⊢s τ : Γ' }} -> {{ Γ' ⊢s σ : Γ'' }} -> {{ Γ'' ⊢ M : A }} ->
    {{ Γ ⊢ M[σ][τ] ≈ M[σ∘τ] : A[σ][τ] }}.
Proof.
  intros. destruct (presup_exp _ _ _ H1) as [_ [i HA]].
  eapply s_conv_eq; [ eapply wf_exp_eq_sym; eapply wf_exp_eq_sub_compose; eauto | eapply s_sub_comp_eq; eauto | ].
  eapply s_sub_typ; eauto. eapply s_sub_typ; eauto.
Qed.

Lemma s_sub_eq_sub_cong : forall Γ Δ σ σ' A M,
    {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Δ ⊢ M : A }} -> {{ Γ ⊢ M[σ] ≈ M[σ'] : A[σ] }}.
Proof. intros. eapply wf_exp_eq_sub_cong; eauto using exp_eq_refl. Qed.

(** replace the last context type by an equal one *)
Lemma s_ctx_sub_of_eq : forall Γ A A' i, {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ ⊢ Γ, A ⊆ Γ, A' }}.
Proof.
  intros. pose proof (presup_exp_eq _ _ _ _ H) as (HA & HA' & _).
  eapply s_ctx_sub_ext_subtyp with (i := i); eauto using ctx_sub_refl, s_exp_ctx.
Qed.

Lemma s_ctx_eq_exp : forall Γ A A' i M B, {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ, A ⊢ M : B }} -> {{ Γ, A' ⊢ M : B }}.
Proof. intros. eapply ctx_sub_exp; eauto. eapply s_ctx_sub_of_eq. eapply wf_exp_eq_sym; eauto. Qed.
Lemma s_ctx_eq_exp_eq : forall Γ A A' i M M' B, {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ, A ⊢ M ≈ M' : B }} -> {{ Γ, A' ⊢ M ≈ M' : B }}.
Proof. intros. eapply ctx_sub_exp_eq; eauto. eapply s_ctx_sub_of_eq. eapply wf_exp_eq_sym; eauto. Qed.
Lemma s_ctx_eq_sub_core : forall Γ A A' i σ Δ, {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ, A ⊢s σ : Δ }} -> {{ Γ, A' ⊢s σ : Δ }}.
Proof. intros. eapply ctx_sub_sub; eauto. eapply s_ctx_sub_of_eq. eapply wf_exp_eq_sym; eauto. Qed.
Lemma s_ctx_eq_sub_eq : forall Γ A A' i σ σ' Δ, {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ, A ⊢s σ ≈ σ' : Δ }} -> {{ Γ, A' ⊢s σ ≈ σ' : Δ }}.
Proof. intros. eapply ctx_sub_sub_eq; eauto. eapply s_ctx_sub_of_eq. eapply wf_exp_eq_sym; eauto. Qed.
Lemma s_ctx_eq_subtyp : forall Γ A A' i B B', {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ, A ⊢ B ⊆ B' }} -> {{ Γ, A' ⊢ B ⊆ B' }}.
Proof. intros. eapply ctx_sub_subtyp; eauto. eapply s_ctx_sub_of_eq. eapply wf_exp_eq_sym; eauto. Qed.

(** lookups *)
Lemma s_lookup_wk : forall x A Γ, {{ #x : A ∈ Γ }} -> exists B, A = {{{ B[Wk] }}}.
Proof. intros * H. inversion H; subst; eexists; reflexivity. Qed.

Lemma s_lookup_exp : forall Γ x A, {{ #x : A ∈ Γ }} -> {{ ⊢ Γ }} -> {{ Γ ⊢ #x : A }}.
Proof. intros; eapply wf_vlookup; eauto. Qed.

(** hints *)
#[export] Hint Resolve exp_eq_refl sub_eq_refl s_exp_ctx s_sub_ctx_l s_sub_ctx_r s_sub_typ s_q_typ_refl
  s_sub_id_ext_N s_wk_exp_ty s_wk_ty_ty s_conv_subtyp s_subtyp_of_eq s_lookup_exp wf_ctx_extend_inv : s_mctt.

(* ======== GlueDef.v ======== *)
(* Definitions of the Kripke gluing logical relation (team GA).  No lemmas here except trivial unfoldings. *)
From Stdlib Require Import Lia List Relations.Relation_Definitions.
From Equations Require Import Equations.
Generalizable All Variables.

(* ---------------- Kripke weakenings ---------------- *)
Reserved Notation "Δ ⊢w τ : Γ" (in custom judg at level 80, Δ custom exp, τ custom exp, Γ custom exp).

Inductive weakening : ctx -> sub -> ctx -> Prop :=
| weakening_id : `( {{ ⊢ Γ }} -> {{ Γ ⊢w Id : Γ }} )
| weakening_wk : `( {{ Δ ⊢w τ : Γ }} -> {{ ⊢ Δ, A }} -> {{ Δ, A ⊢w τ∘Wk : Γ }} )
| weakening_conv : `( {{ Δ ⊢w τ : Γ }} -> {{ Δ ⊢s τ ≈ τ' : Γ }} -> {{ Δ ⊢w τ' : Γ }} )
where "Δ ⊢w τ : Γ" := (weakening Δ τ Γ) (in custom judg) : type_scope.

(* ---------------- predicates ---------------- *)
Definition typ_pred := ctx -> typ -> Prop.
Definition glu_exp_pred := ctx -> exp -> typ -> domain -> Prop.
Definition typ_pred_equiv (P P' : typ_pred) : Prop := forall Δ A, P Δ A <-> P' Δ A.
Definition exp_pred_equiv (El El' : glu_exp_pred) : Prop := forall Δ M A m, El Δ M A m <-> El' Δ M A m.

(* neutral clause: M (of type A) reads back, at every Kripke extension, to the neutral c *)
Definition glu_ne_clause (Δ : ctx) (M : exp) (A : typ) (c : domain_ne) : Prop :=
  forall Δ' τ, {{ Δ' ⊢w τ : Δ }} ->
    exists L, {{ Rne c in (length Δ') ↘ L }} /\ {{ Δ' ⊢ M[τ] ≈ L : A[τ] }}.

(* ---------------- universes ---------------- *)
Definition univ_glu_typ_pred (j : nat) : typ_pred :=
  fun Δ A => exists k, S j <= k /\ {{ Δ ⊢ A ≈ Type@j : Type@k }}.

(* UG = the glue structure predicate at the lower level j *)
Definition univ_glu_exp_pred (j : nat) (R : relation domain)
  (UG : relation domain -> typ_pred -> glu_exp_pred -> domain -> Prop) : glu_exp_pred :=
  fun Δ M A m => {{ Δ ⊢ M : A }} /\ R m m /\ (exists k, S j <= k /\ {{ Δ ⊢ A ≈ Type@j : Type@k }}) /\
    exists R' P' El', UG R' P' El' m /\ P' Δ M /\
      (* strong form of escape, at exactly level j *)
      forall Δ' τ W, {{ Δ' ⊢w τ : Δ }} -> {{ Rtyp m in (length Δ') ↘ W }} -> {{ Δ' ⊢ M[τ] ≈ W : Type@j }}.

(* ---------------- natural numbers ---------------- *)
Inductive glu_nat : ctx -> exp -> domain -> Prop :=
| glu_nat_zero : forall Δ M, {{ Δ ⊢ M ≈ zero : ℕ }} -> glu_nat Δ M d_zero
| glu_nat_succ : forall Δ M M' m', {{ Δ ⊢ M' : ℕ }} -> {{ Δ ⊢ M ≈ succ M' : ℕ }} -> glu_nat Δ M' m' -> glu_nat Δ M (d_succ m')
| glu_nat_neut : forall Δ M a c, {{ Δ ⊢ M : ℕ }} -> glu_ne_clause Δ M a_nat c -> glu_nat Δ M (d_neut a c).

Definition nat_glu_typ_pred : typ_pred := fun Δ A => exists k, {{ Δ ⊢ A ≈ ℕ : Type@k }}.
Definition nat_glu_exp_pred (R : relation domain) : glu_exp_pred :=
  fun Δ M A m => {{ Δ ⊢ M : A }} /\ R m m /\ (exists k, {{ Δ ⊢ A ≈ ℕ : Type@k }}) /\ glu_nat Δ M m.

(* ---------------- Pi ---------------- *)
(* data shared by the type predicate and the element predicate (Kripke) *)
Definition pi_sigma_data (IP : typ_pred) (IEl : glu_exp_pred) (OP : domain -> typ_pred)
  (F : exp -> exp -> exp) (k : nat) (A1 B1 : exp) (Δ : ctx) (A : typ) : Prop :=
  {{ Δ ⊢ A1 : Type@k }} /\ {{ Δ, A1 ⊢ B1 : Type@k }} /\ {{ Δ ⊢ A ≈ ^(F A1 B1) : Type@k }} /\
  forall Δ' τ, {{ Δ' ⊢w τ : Δ }} ->
    IP Δ' {{{ A1[τ] }}} /\ forall N c, IEl Δ' N {{{ A1[τ] }}} c -> OP c Δ' {{{ B1[τ,,N] }}}.

Definition pi_glu_typ_pred (IP : typ_pred) (IEl : glu_exp_pred) (OP : domain -> typ_pred) : typ_pred :=
  fun Δ A => exists k A1 B1, pi_sigma_data IP IEl OP a_pi k A1 B1 Δ A.

Definition pi_glu_exp_pred (R : relation domain) (IP : typ_pred) (IEl : glu_exp_pred)
  (OP : domain -> typ_pred) (OEl : domain -> glu_exp_pred) : glu_exp_pred :=
  fun Δ M A m => {{ Δ ⊢ M : A }} /\ R m m /\
    exists k A1 B1, pi_sigma_data IP IEl OP a_pi k A1 B1 Δ A /\
      forall Δ' τ N c, {{ Δ' ⊢w τ : Δ }} -> IEl Δ' N {{{ A1[τ] }}} c ->
        exists r, {{ $| m & c |↘ r }} /\ OEl c Δ' {{{ M[τ] N }}} {{{ B1[τ,,N] }}} r.

(* ---------------- Sigma ---------------- *)
Definition sigma_glu_typ_pred (IP : typ_pred) (IEl : glu_exp_pred) (OP : domain -> typ_pred) : typ_pred :=
  fun Δ A => exists k A1 B1, pi_sigma_data IP IEl OP a_sigma k A1 B1 Δ A.

Definition sigma_glu_exp_pred (R : relation domain) (IP : typ_pred) (IEl : glu_exp_pred)
  (OP : domain -> typ_pred) (OEl : domain -> glu_exp_pred) : glu_exp_pred :=
  fun Δ M A m => {{ Δ ⊢ M : A }} /\ R m m /\
    exists k A1 B1, pi_sigma_data IP IEl OP a_sigma k A1 B1 Δ A /\
      exists m1 m2, {{ π₁ m ↘ m1 }} /\ {{ π₂ m ↘ m2 }} /\
        IEl Δ {{{ fst M }}} A1 m1 /\ OEl m1 Δ {{{ snd M }}} {{{ B1[Id,,fst M] }}} m2.

(* ---------------- Eq ---------------- *)
Definition eq_data (IP : typ_pred) (IEl : glu_exp_pred) (m1 m2 : domain)
  (k : nat) (A1 M1 M2 : exp) (Δ : ctx) (A : typ) : Prop :=
  {{ Δ ⊢ A1 : Type@k }} /\ {{ Δ ⊢ M1 : A1 }} /\ {{ Δ ⊢ M2 : A1 }} /\
  {{ Δ ⊢ A ≈ Eq A1 M1 M2 : Type@k }} /\
  IP Δ A1 /\ IEl Δ M1 A1 m1 /\ IEl Δ M2 A1 m2.

Definition eq_glu_typ_pred (IP : typ_pred) (IEl : glu_exp_pred) (m1 m2 : domain) : typ_pred :=
  fun Δ A => exists k A1 M1 M2, eq_data IP IEl m1 m2 k A1 M1 M2 Δ A.

Definition glu_eq_elem (IEl : glu_exp_pred) (Δ : ctx) (M : exp) (A A1 : typ) (m : domain) : Prop :=
  (exists N n, m = d_refl n /\ IEl Δ N A1 n /\ (exists k, {{ Δ ⊢ A ≈ Eq A1 N N : Type@k }}) /\ {{ Δ ⊢ M ≈ refl A1 N : Eq A1 N N }}) \/
  (exists a c, m = d_neut a c /\ glu_ne_clause Δ M A c).

Definition eq_glu_exp_pred (R : relation domain) (IP : typ_pred) (IEl : glu_exp_pred) (m1 m2 : domain) : glu_exp_pred :=
  fun Δ M A m => {{ Δ ⊢ M : A }} /\ R m m /\
    exists k A1 M1 M2, eq_data IP IEl m1 m2 k A1 M1 M2 Δ A /\ glu_eq_elem IEl Δ M A A1 m.

(* ---------------- neutral types ---------------- *)
Definition ne_glu_typ_pred (c : domain_ne) : typ_pred :=
  fun Δ A => exists k, {{ Δ ⊢ A : Type@k }} /\
    forall Δ' τ, {{ Δ' ⊢w τ : Δ }} -> exists L, {{ Rne c in (length Δ') ↘ L }} /\ {{ Δ' ⊢ A[τ] ≈ L : Type@k }}.

Definition ne_glu_exp_pred (c0 : domain_ne) (R : relation domain) : glu_exp_pred :=
  fun Δ M A m => {{ Δ ⊢ M : A }} /\ R m m /\ ne_glu_typ_pred c0 Δ A /\ exists a c, m = d_neut a c /\ glu_ne_clause Δ M A c.

(* ---------------- the glue relation for types ---------------- *)
(* glu_univ_elem i R P El a : a is a semantic type (at level i) with element PER R, glued by
   the type predicate P and the element predicate El. *)
Inductive glu_univ_elem_core (i : nat)
  (univ_glu : forall j, j < i -> relation domain -> typ_pred -> glu_exp_pred -> domain -> Prop)
  : relation domain -> typ_pred -> glu_exp_pred -> domain -> Prop :=
| glu_univ_elem_core_univ : forall j (H : j < i) R P El,
    rel_equiv R (per_univ j) ->
    typ_pred_equiv P (univ_glu_typ_pred j) ->
    exp_pred_equiv El (univ_glu_exp_pred j R (univ_glu j H)) ->
    glu_univ_elem_core i univ_glu R P El (d_univ j)
| glu_univ_elem_core_nat : forall R P El,
    rel_equiv R per_nat ->
    typ_pred_equiv P nat_glu_typ_pred ->
    exp_pred_equiv El (nat_glu_exp_pred R) ->
    glu_univ_elem_core i univ_glu R P El d_nat
| glu_univ_elem_core_pi : forall a ρ B R P El IR IP IEl (OR : domain -> relation domain) (OP : domain -> typ_pred) (OEl : domain -> glu_exp_pred),
    per_univ_elem i R (d_pi a ρ B) (d_pi a ρ B) ->
    glu_univ_elem_core i univ_glu IR IP IEl a ->
    (forall c, IR c c -> exists b, {{ ⟦ B ⟧ ρ ↦ c ↘ b }}) ->
    (forall c b, IR c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> glu_univ_elem_core i univ_glu (OR c) (OP c) (OEl c) b) ->
    typ_pred_equiv P (pi_glu_typ_pred IP IEl OP) ->
    exp_pred_equiv El (pi_glu_exp_pred R IP IEl OP OEl) ->
    glu_univ_elem_core i univ_glu R P El (d_pi a ρ B)
| glu_univ_elem_core_sigma : forall a ρ B R P El IR IP IEl (OR : domain -> relation domain) (OP : domain -> typ_pred) (OEl : domain -> glu_exp_pred),
    per_univ_elem i R (d_sigma a ρ B) (d_sigma a ρ B) ->
    glu_univ_elem_core i univ_glu IR IP IEl a ->
    (forall c, IR c c -> exists b, {{ ⟦ B ⟧ ρ ↦ c ↘ b }}) ->
    (forall c b, IR c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> glu_univ_elem_core i univ_glu (OR c) (OP c) (OEl c) b) ->
    typ_pred_equiv P (sigma_glu_typ_pred IP IEl OP) ->
    exp_pred_equiv El (sigma_glu_exp_pred R IP IEl OP OEl) ->
    glu_univ_elem_core i univ_glu R P El (d_sigma a ρ B)
| glu_univ_elem_core_eq : forall a m1 m2 R P El IR IP IEl,
    per_univ_elem i R (d_eq a m1 m2) (d_eq a m1 m2) ->
    glu_univ_elem_core i univ_glu IR IP IEl a ->
    typ_pred_equiv P (eq_glu_typ_pred IP IEl m1 m2) ->
    exp_pred_equiv El (eq_glu_exp_pred R IP IEl m1 m2) ->
    glu_univ_elem_core i univ_glu R P El (d_eq a m1 m2)
| glu_univ_elem_core_neut : forall a b R P El,
    per_bot b b ->
    rel_equiv R per_ne ->
    typ_pred_equiv P (ne_glu_typ_pred b) ->
    exp_pred_equiv El (ne_glu_exp_pred b R) ->
    glu_univ_elem_core i univ_glu R P El (d_neut a b).

Equations glu_univ_elem (i : nat) : relation domain -> typ_pred -> glu_exp_pred -> domain -> Prop by wf i lt :=
  glu_univ_elem i := glu_univ_elem_core i (fun j _ => glu_univ_elem j).

(* ---------------- glue for environments / substitutions ---------------- *)
(* glu_ctx Δ σ Γ ρ : σ : Δ → Γ is a substitution, ρ an environment for Γ, glued *)
Fixpoint glu_ctx_aux (Γ : ctx) (Δ : ctx) (σ : sub) (ρ : env) : Prop :=
  {{ Δ ⊢s σ : Γ }} /\
  match Γ with
  | nil => True
  | A :: Γ' =>
      glu_ctx_aux Γ' Δ {{{ Wk∘σ }}} (drop_env ρ) /\
      exists i R P El a, {{ ⟦ A ⟧ ^(drop_env ρ) ↘ a }} /\ glu_univ_elem i R P El a /\
        P Δ {{{ A[Wk∘σ] }}} /\ El Δ {{{ #0[σ] }}} {{{ A[Wk∘σ] }}} (ρ 0)
  end.

Definition glu_ctx (Δ : ctx) (σ : sub) (Γ : ctx) (ρ : env) : Prop := glu_ctx_aux Γ Δ σ ρ.

(* ---------------- glue judgments ---------------- *)
Definition glu_exp (Γ : ctx) (M : exp) (A : typ) : Prop :=
  {{ Γ ⊢ M : A }} /\
  forall Δ σ ρ, glu_ctx Δ σ Γ ρ ->
    exists i R P El a m, {{ ⟦ A ⟧ ρ ↘ a }} /\ {{ ⟦ M ⟧ ρ ↘ m }} /\ glu_univ_elem i R P El a /\
      El Δ {{{ M[σ] }}} {{{ A[σ] }}} m.

Definition glu_sub (Γ : ctx) (τ : sub) (Γ' : ctx) : Prop :=
  {{ Γ ⊢s τ : Γ' }} /\
  forall Δ σ ρ, glu_ctx Δ σ Γ ρ ->
    exists ρ', {{ ⟦ τ ⟧s ρ ↘ ρ' }} /\ glu_ctx Δ {{{ τ∘σ }}} Γ' ρ'.

Definition glu_subtyp (Γ : ctx) (A A' : typ) : Prop :=
  {{ Γ ⊢ A ⊆ A' }} /\
  forall Δ σ ρ, glu_ctx Δ σ Γ ρ ->
    exists i R P El a i' R' P' El' a',
      {{ ⟦ A ⟧ ρ ↘ a }} /\ {{ ⟦ A' ⟧ ρ ↘ a' }} /\
      glu_univ_elem i R P El a /\ glu_univ_elem i' R' P' El' a' /\
      forall M m, El Δ M {{{ A[σ] }}} m -> El' Δ M {{{ A'[σ] }}} m.

Definition glu_ctx_subtyp (Γ Γ' : ctx) : Prop :=
  {{ ⊢ Γ ⊆ Γ' }} /\ forall Δ σ ρ, glu_ctx Δ σ Γ ρ -> glu_ctx Δ σ Γ' ρ.

(* ======== GlueCoreA.v ======== *)
(* Team GA, sub-team A: core lemmas on weakenings and syntactic helpers *)
From Stdlib Require Import Lia List PeanoNat Relations.Relation_Definitions.
Generalizable All Variables.


(* ============ syntactic helpers ============ *)
Lemma ga_typ_sub : forall Γ σ Δ A k, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Γ ⊢ A[σ] : Type@k }}.
Proof.
  intros * Hs HA.
  eapply exp_conv.
  - eapply wf_exp_sub; eauto.
  - eapply wf_exp_eq_typ_sub; eauto.
Qed.

Lemma ga_typ_eq_sub : forall Γ σ Δ A A' k, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A ≈ A' : Type@k }} -> {{ Γ ⊢ A[σ] ≈ A'[σ] : Type@k }}.
Proof.
  intros * Hs HA.
  eapply exp_eq_conv.
  - eapply wf_exp_eq_sub_cong; [eassumption | eapply sub_eq_refl; eassumption].
  - eapply wf_exp_eq_typ_sub; eauto.
Qed.

Lemma ga_typ_eq_sub_sub : forall Γ σ σ' Δ A k, {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Γ ⊢ A[σ] ≈ A[σ'] : Type@k }}.
Proof.
  intros * Hs HA.
  eapply presup_sub_eq in Hs as Hs0; destruct Hs0 as [Hs1 _].
  eapply exp_eq_conv.
  - eapply wf_exp_eq_sub_cong; [eapply exp_eq_refl; eassumption | eassumption].
  - eapply wf_exp_eq_typ_sub; eauto.
Qed.

Lemma ga_typ_sub_comp : forall Γ τ Γ' σ Γ'' A k, {{ Γ ⊢s τ : Γ' }} -> {{ Γ' ⊢s σ : Γ'' }} -> {{ Γ'' ⊢ A : Type@k }} -> {{ Γ ⊢ A[σ][τ] ≈ A[σ∘τ] : Type@k }}.
Proof.
  intros * Ht Hs HA.
  eapply exp_eq_conv.
  - eapply wf_exp_eq_sym. eapply wf_exp_eq_sub_compose; eauto.
  - eapply wf_exp_eq_typ_sub. eapply wf_sub_compose; eauto.
Qed.

Lemma ga_exp_sub_comp : forall Γ τ Γ' σ Γ'' M A, {{ Γ ⊢s τ : Γ' }} -> {{ Γ' ⊢s σ : Γ'' }} -> {{ Γ'' ⊢ M : A }} -> {{ Γ ⊢ M[σ][τ] ≈ M[σ∘τ] : A[σ∘τ] }}.
Proof.
  intros. eapply wf_exp_eq_sym. eapply wf_exp_eq_sub_compose; eauto.
Qed.

Lemma ga_typ_sub_id : forall Γ A k, {{ Γ ⊢ A : Type@k }} -> {{ Γ ⊢ A[Id] ≈ A : Type@k }}.
Proof.
  intros. eapply wf_exp_eq_sub_id; eauto.
Qed.

Lemma ga_exp_sub_cong_sub : forall Γ σ σ' Δ M A, {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Δ ⊢ M : A }} -> {{ Γ ⊢ M[σ] ≈ M[σ'] : A[σ] }}.
Proof.
  intros. eapply wf_exp_eq_sub_cong; [eapply exp_eq_refl|]; eassumption.
Qed.

Lemma ga_sub_q : forall Γ σ Δ A k, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Γ, A[σ] ⊢s q σ : Δ, A }}.
Proof.
  intros * Hs HA.
  assert (HAs : {{ Γ ⊢ A[σ] : Type@k }}) by (eapply ga_typ_sub; eassumption).
  assert (Hctx : {{ ⊢ Γ, A[σ] }}).
  { eapply presup_sub in Hs as [? ?]. eapply wf_ctx_extend; eassumption. }
  simpl.
  eapply wf_sub_extend.
  - eapply wf_sub_compose; [eapply wf_sub_weaken; eassumption | eassumption].
  - eassumption.
  - eapply exp_conv.
    + eapply wf_vlookup; [eassumption | constructor].
    + eapply ga_typ_sub_comp; [eapply wf_sub_weaken; eassumption | eassumption | eassumption].
Qed.

Lemma ga_sub_eq_compose_cong_l : forall Γ σ σ' Δ τ Γ', {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Γ' ⊢s τ : Γ }} -> {{ Γ' ⊢s σ∘τ ≈ σ'∘τ : Δ }}.
Proof.
  intros. eapply wf_sub_eq_compose_cong; [eapply sub_eq_refl|]; eassumption.
Qed.

Lemma ga_sub_eq_compose_cong_r : forall Γ τ τ' Γ' σ Δ, {{ Γ ⊢s τ ≈ τ' : Γ' }} -> {{ Γ' ⊢s σ : Δ }} -> {{ Γ ⊢s σ∘τ ≈ σ∘τ' : Δ }}.
Proof.
  intros. eapply wf_sub_eq_compose_cong; [|eapply sub_eq_refl]; eassumption.
Qed.

(* ============ cumulativity ============ *)
Lemma glu_exp_cumu : forall Γ M i j, {{ Γ ⊢ M : Type@i }} -> i <= j -> {{ Γ ⊢ M : Type@j }}.
Proof.
  intros * H Hle.
  destruct (Nat.eq_dec i j) as [-> | Hne]; [assumption |].
  pose proof (presup_exp _ _ _ H) as [Hc _].
  eapply wf_exp_subtyp; [eassumption | eapply wf_typ; eassumption |].
  eapply wf_subtyp_univ; [assumption | lia].
Qed.

Lemma glu_exp_eq_cumu : forall Γ M M' i j, {{ Γ ⊢ M ≈ M' : Type@i }} -> i <= j -> {{ Γ ⊢ M ≈ M' : Type@j }}.
Proof.
  intros * H Hle.
  destruct (Nat.eq_dec i j) as [-> | Hne]; [assumption |].
  pose proof (presup_exp_eq _ _ _ _ H) as [H1 [_ _]].
  pose proof (proj1 (presup_exp _ _ _ H1)) as Hc.
  eapply wf_exp_eq_subtyp; [eassumption | eapply wf_typ; eassumption |].
  eapply wf_subtyp_univ; [assumption | lia].
Qed.

(* ============ weakenings ============ *)
Lemma weakening_sub : forall Δ τ Γ, {{ Δ ⊢w τ : Γ }} -> {{ Δ ⊢s τ : Γ }}.
Proof.
  intros * H. induction H.
  - apply wf_sub_id; assumption.
  - eapply wf_sub_compose; [eapply wf_sub_weaken; eassumption | assumption].
  - eapply presup_sub_eq; eassumption.
Qed.

Lemma weakening_ctx : forall Δ τ Γ, {{ Δ ⊢w τ : Γ }} -> {{ ⊢ Δ }} /\ {{ ⊢ Γ }}.
Proof.
  intros * H. induction H.
  - split; assumption.
  - split; [assumption | tauto].
  - assumption.
Qed.

Lemma weakening_compose : forall Δ' τ' Δ τ Γ, {{ Δ' ⊢w τ' : Δ }} -> {{ Δ ⊢w τ : Γ }} -> {{ Δ' ⊢w τ∘τ' : Γ }}.
Proof.
  intros * H. revert τ Γ. induction H; intros τ0 Γ0 Hw.
  - eapply weakening_conv; [eassumption|].
    eapply wf_sub_eq_sym. eapply wf_sub_eq_id_compose_left. eapply weakening_sub; eassumption.
  - eapply weakening_conv.
    + eapply weakening_wk; [eapply IHweakening; eassumption | assumption].
    + eapply wf_sub_eq_compose_assoc.
      * eapply weakening_sub; eassumption.
      * eapply weakening_sub; eassumption.
      * eapply wf_sub_weaken; eassumption.
  - eapply weakening_conv.
    + eapply IHweakening; eassumption.
    + eapply wf_sub_eq_compose_cong.
      * eassumption.
      * eapply sub_eq_refl; eapply weakening_sub; eassumption.
Qed.

Lemma weakening_length : forall Δ τ Γ, {{ Δ ⊢w τ : Γ }} -> length Γ <= length Δ.
Proof.
  intros * H. induction H; simpl; lia.
Qed.

Lemma weakening_wk_only : forall Γ A, {{ ⊢ Γ, A }} -> {{ Γ, A ⊢w Wk : Γ }}.
Proof.
  intros * H.
  pose proof (wf_ctx_extend_inv _ _ H) as [HG _].
  eapply weakening_conv.
  - eapply weakening_wk; [eapply weakening_id; eassumption | eassumption].
  - eapply wf_sub_eq_id_compose_right. eapply wf_sub_weaken; eassumption.
Qed.

Lemma ga_weakening_var_strong : forall Δ τ Γ, {{ Δ ⊢w τ : Γ }} -> forall x A, {{ #x : A ∈ Γ }} ->
    exists C k, {{ #(x + (length Δ - length Γ)) : C ∈ Δ }} /\ {{ Δ ⊢ A[τ] ≈ C : Type@k }} /\
                  {{ Δ ⊢ #x[τ] ≈ #(x + (length Δ - length Γ)) : A[τ] }}.
Proof.
  intros * H. induction H; intros x A0 Hl.
  - rename H into HG.
    pose proof (wf_vlookup _ _ _ HG Hl) as Hv.
    pose proof (presup_exp _ _ _ Hv) as [_ [i HA]].
    replace (x + (length Γ - length Γ)) with x by lia.
    exists A0, i. split; [assumption|]. split.
    + eapply ga_typ_sub_id; eassumption.
    + eapply exp_eq_conv.
      * eapply wf_exp_eq_sub_id; eassumption.
      * eapply wf_exp_eq_sym. eapply ga_typ_sub_id; eassumption.
  - rename H into Hw, H0 into Hc.
    pose proof (weakening_ctx _ _ _ Hw) as [HD HG].
    pose proof (weakening_sub _ _ _ Hw) as Hs.
    pose proof (weakening_length _ _ _ Hw) as Hlen.
    destruct (IHweakening x A0 Hl) as (C & k & Hlk & HAC & Heq).
    pose proof (wf_vlookup _ _ _ HG Hl) as Hv.
    pose proof (presup_exp _ _ _ Hv) as [_ [i HA]].
    pose proof (wf_sub_weaken _ _ Hc) as Hwk.
    replace (x + (length (A :: Δ) - length Γ)) with (S (x + (length Δ - length Γ))) by (simpl length; lia).
    exists {{{ C[Wk] }}}, (max i k).
    pose proof (ga_typ_sub_comp _ _ _ _ _ _ _ Hwk Hs HA) as Hcomp.
    pose proof (ga_typ_eq_sub _ _ _ _ _ _ Hwk HAC) as HCW.
    assert (Hcomp' : {{ Δ, A ⊢ A0[τ][Wk] ≈ A0[τ∘Wk] : Type@(max i k) }})
      by (eapply glu_exp_eq_cumu; [eassumption | lia]).
    assert (HCW' : {{ Δ, A ⊢ A0[τ][Wk] ≈ C[Wk] : Type@(max i k) }})
      by (eapply glu_exp_eq_cumu; [eassumption | lia]).
    assert (Hty : {{ Δ, A ⊢ A0[τ∘Wk] ≈ C[Wk] : Type@(max i k) }})
      by (eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym; eassumption | eassumption]).
    split; [constructor; assumption |]. split; [exact Hty |].
    eapply wf_exp_eq_trans.
    + eapply wf_exp_eq_sub_compose; eassumption.
    + eapply wf_exp_eq_trans.
      * eapply exp_eq_conv.
        -- eapply wf_exp_eq_sub_cong; [eassumption | eapply sub_eq_refl; eassumption].
        -- eassumption.
      * eapply exp_eq_conv.
        -- eapply wf_exp_eq_var_weaken; [assumption | eassumption].
        -- eapply wf_exp_eq_sym. eassumption.
  - rename H into Hw, H0 into He.
    pose proof (weakening_ctx _ _ _ Hw) as [HD HG].
    destruct (IHweakening x A0 Hl) as (C & k & Hlk & HAC & Heq).
    pose proof (wf_vlookup _ _ _ HG Hl) as Hv.
    pose proof (presup_exp _ _ _ Hv) as [_ [i HA]].
    exists C, (max i k). split; [assumption|].
    pose proof (ga_typ_eq_sub_sub _ _ _ _ _ _ He HA) as Hst.
    assert (Hst' : {{ Δ ⊢ A0[τ] ≈ A0[τ'] : Type@(max i k) }})
      by (eapply glu_exp_eq_cumu; [eassumption | lia]).
    assert (HAC' : {{ Δ ⊢ A0[τ] ≈ C : Type@(max i k) }})
      by (eapply glu_exp_eq_cumu; [eassumption | lia]).
    split.
    + eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym; eassumption | eassumption].
    + eapply wf_exp_eq_trans.
      * eapply ga_exp_sub_cong_sub; [eapply wf_sub_eq_sym; eassumption | eassumption].
      * eapply exp_eq_conv; [eassumption | eassumption].
Qed.

Lemma weakening_var : forall Δ τ Γ x A, {{ Δ ⊢w τ : Γ }} -> {{ #x : A ∈ Γ }} ->
    {{ Δ ⊢ #x[τ] ≈ #(x + (length Δ - length Γ)) : A[τ] }}.
Proof.
  intros * H Hl.
  destruct (ga_weakening_var_strong _ _ _ H _ _ Hl) as (? & ? & _ & _ & ?). assumption.
Qed.

(* ======== GlueCoreS.v ======== *)
(* Team GA, sub-team S: explicit substitution calculus equations *)
Generalizable All Variables.

(* ---- helpers ---- *)
Lemma ga_ext_inv : forall Γ A B C, {{ Γ, A ⊢ B : C }} -> exists i, {{ Γ ⊢ A : Type@i }}.
Proof.
  intros * H. pose proof (presup_exp _ _ _ H) as [Hc _].
  destruct (wf_ctx_extend_inv _ _ Hc) as [_ ?]. assumption.
Qed.

Lemma ga_sub_eq_extend_cong : forall Γ σ σ' Δ A k M M' C,
    {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Γ ⊢ M ≈ M' : C }} -> {{ Γ ⊢ C ≈ A[σ] : Type@k }} ->
    {{ Γ ⊢s σ,,M ≈ σ',,M' : Δ, A }}.
Proof.
  intros. eapply wf_sub_eq_extend_cong; [eassumption | eassumption |].
  eapply exp_eq_conv; eassumption.
Qed.

Lemma ga_var0_q : forall Γ σ Δ A k, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Γ, A[σ] ⊢ #0 : A[σ∘Wk] }}.
Proof.
  intros * Hs HA.
  assert (HAs : {{ Γ ⊢ A[σ] : Type@k }}) by (eapply ga_typ_sub; eassumption).
  assert (Hctx : {{ ⊢ Γ, A[σ] }}).
  { eapply presup_sub in Hs as [? ?]. eapply wf_ctx_extend; eassumption. }
  eapply exp_conv.
  - eapply wf_vlookup; [eassumption | constructor].
  - eapply ga_typ_sub_comp; [eapply wf_sub_weaken; eassumption | eassumption | eassumption].
Qed.

Lemma ga_sub_ext : forall Γ' τ Γ σ Δ A N k,
    {{ Γ' ⊢s τ : Γ }} -> {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Γ' ⊢ N : A[σ][τ] }} ->
    {{ Γ' ⊢s τ,,N : Γ, A[σ] }}.
Proof.
  intros * Ht Hs HA HN.
  eapply wf_sub_extend; [eassumption | eapply ga_typ_sub; eassumption | eassumption].
Qed.

(* (q σ)∘(τ,,N) ≈ (σ∘τ),,N *)
Lemma ga_sub_eq_q_ext : forall Γ' τ Γ σ Δ A N k,
    {{ Γ' ⊢s τ : Γ }} -> {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Γ' ⊢ N : A[σ][τ] }} ->
    {{ Γ' ⊢s (q σ)∘(τ,,N) ≈ (σ∘τ),,N : Δ, A }}.
Proof.
  intros * Ht Hs HA HN.
  pose proof (ga_sub_ext _ _ _ _ _ _ _ _ Ht Hs HA HN) as HT.
  assert (HAs : {{ Γ ⊢ A[σ] : Type@k }}) by (eapply ga_typ_sub; eassumption).
  assert (Hctx : {{ ⊢ Γ, A[σ] }}).
  { eapply presup_sub in Hs as [? ?]. eapply wf_ctx_extend; eassumption. }
  assert (Hwk : {{ Γ, A[σ] ⊢s Wk : Γ }}) by (eapply wf_sub_weaken; eassumption).
  assert (Hsw : {{ Γ, A[σ] ⊢s σ∘Wk : Δ }}) by (eapply wf_sub_compose; eassumption).
  pose proof (ga_var0_q _ _ _ _ _ Hs HA) as Hv0.
  assert (E2 : {{ Γ' ⊢s (σ∘Wk)∘(τ,,N) ≈ σ∘τ : Δ }}).
  { eapply wf_sub_eq_trans.
    - eapply wf_sub_eq_compose_assoc; eassumption.
    - eapply ga_sub_eq_compose_cong_r; [| eassumption].
      eapply wf_sub_eq_p_extend; eassumption. }
  simpl.
  eapply wf_sub_eq_trans.
  - eapply wf_sub_eq_extend_compose; eassumption.
  - eapply ga_sub_eq_extend_cong; [exact E2 | exact HA | | ].
    + eapply wf_exp_eq_var_0_sub; eassumption.
    + eapply wf_exp_eq_trans.
      * eapply ga_typ_sub_comp; eassumption.
      * eapply wf_exp_eq_sym. eapply ga_typ_eq_sub_sub; eassumption.
Qed.

Lemma ga_typ_q_ext : forall Γ' τ Γ σ Δ A B N k,
    {{ Γ' ⊢s τ : Γ }} -> {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Δ, A ⊢ B : Type@k }} ->
    {{ Γ' ⊢ N : A[σ][τ] }} -> {{ Γ' ⊢ B[q σ][τ,,N] ≈ B[σ∘τ,,N] : Type@k }}.
Proof.
  intros * Ht Hs HA HB HN.
  pose proof (ga_sub_ext _ _ _ _ _ _ _ _ Ht Hs HA HN) as HT.
  eapply wf_exp_eq_trans.
  - eapply ga_typ_sub_comp; [exact HT | eapply ga_sub_q; eassumption | eassumption].
  - eapply ga_typ_eq_sub_sub; [| eassumption].
    eapply ga_sub_eq_q_ext; eassumption.
Qed.

Lemma ga_typ_q_ext1 : forall Γ σ Δ A B N k,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Δ, A ⊢ B : Type@k }} -> {{ Γ ⊢ N : A[σ] }} ->
    {{ Γ ⊢ B[q σ][Id,,N] ≈ B[σ,,N] : Type@k }}.
Proof.
  intros * Hs HA HB HN.
  pose proof (presup_sub _ _ _ Hs) as [HG _].
  assert (HAs : {{ Γ ⊢ A[σ] : Type@k }}) by (eapply ga_typ_sub; eassumption).
  assert (HId : {{ Γ ⊢s Id : Γ }}) by (eapply wf_sub_id; eassumption).
  assert (HN' : {{ Γ ⊢ N : A[σ][Id] }}).
  { eapply exp_conv; [eassumption |]. eapply wf_exp_eq_sym. eapply ga_typ_sub_id; eassumption. }
  eapply wf_exp_eq_trans.
  - eapply ga_typ_q_ext; eassumption.
  - eapply ga_typ_eq_sub_sub; [| eassumption].
    assert (Hc : {{ Γ ⊢s σ∘Id ≈ σ : Δ }}) by (eapply wf_sub_eq_id_compose_left; eassumption).
    eapply ga_sub_eq_extend_cong; [exact Hc | exact HA | eapply exp_eq_refl; exact HN | ].
    eapply ga_typ_eq_sub_sub; [eapply wf_sub_eq_sym; exact Hc | eassumption].
Qed.

Lemma ga_app_sub_conv : forall Γ σ Δ A B X X' N k,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Δ, A ⊢ B : Type@k }} ->
    {{ Γ ⊢ X ≈ X' : (Π A B)[σ] }} -> {{ Γ ⊢ N : A[σ] }} -> {{ Γ ⊢ X N ≈ X' N : B[σ,,N] }}.
Proof.
  intros * Hs HA HB HX HN.
  assert (HAs : {{ Γ ⊢ A[σ] : Type@k }}) by (eapply ga_typ_sub; eassumption).
  assert (HBs : {{ Γ, A[σ] ⊢ B[q σ] : Type@k }})
    by (eapply ga_typ_sub; [eapply ga_sub_q; eassumption | eassumption]).
  eapply exp_eq_conv.
  - eapply wf_exp_eq_app_cong; [exact HAs | exact HBs | | eapply exp_eq_refl; exact HN].
    eapply exp_eq_conv; [exact HX |].
    eapply wf_exp_eq_pi_sub; eassumption.
  - eapply ga_typ_q_ext1; eassumption.
Qed.

Lemma ga_typ_sub_ext_cong : forall Γ σ Δ A B N N' k,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ, A ⊢ B : Type@k }} -> {{ Γ ⊢ N ≈ N' : A[σ] }} ->
    {{ Γ ⊢ B[σ,,N] ≈ B[σ,,N'] : Type@k }}.
Proof.
  intros * Hs HB HN.
  destruct (ga_ext_inv _ _ _ _ HB) as [i HA].
  eapply ga_typ_eq_sub_sub; [| exact HB].
  eapply wf_sub_eq_extend_cong; [eapply sub_eq_refl; exact Hs | exact HA | exact HN].
Qed.

Lemma ga_typ_ext_cong : forall Δ A B N N' k,
    {{ Δ, A ⊢ B : Type@k }} -> {{ Δ ⊢ N ≈ N' : A }} -> {{ Δ ⊢ B[Id,,N] ≈ B[Id,,N'] : Type@k }}.
Proof.
  intros * HB HN.
  destruct (ga_ext_inv _ _ _ _ HB) as [i HA].
  pose proof (presup_exp _ _ _ HB) as [Hc _].
  destruct (wf_ctx_extend_inv _ _ Hc) as [HD _].
  eapply ga_typ_sub_ext_cong; [eapply wf_sub_id; exact HD | exact HB |].
  eapply exp_eq_conv; [exact HN |].
  eapply wf_exp_eq_sym. eapply ga_typ_sub_id; exact HA.
Qed.

Lemma ga_typ_ext_sub : forall Γ τ Δ A B N k,
    {{ Γ ⊢s τ : Δ }} -> {{ Δ, A ⊢ B : Type@k }} -> {{ Δ ⊢ N : A }} ->
    {{ Γ ⊢ B[Id,,N][τ] ≈ B[τ,,N[τ]] : Type@k }}.
Proof.
  intros * Ht HB HN.
  destruct (ga_ext_inv _ _ _ _ HB) as [i HA].
  pose proof (presup_sub _ _ _ Ht) as [HG HD].
  assert (HId : {{ Δ ⊢s Id : Δ }}) by (eapply wf_sub_id; exact HD).
  assert (HN' : {{ Δ ⊢ N : A[Id] }}).
  { eapply exp_conv; [eassumption |]. eapply wf_exp_eq_sym. eapply ga_typ_sub_id; exact HA. }
  assert (HE : {{ Δ ⊢s Id,,N : Δ, A }}) by (eapply wf_sub_extend; eassumption).
  assert (Hc : {{ Γ ⊢s Id∘τ ≈ τ : Δ }}) by (eapply wf_sub_eq_id_compose_right; exact Ht).
  eapply wf_exp_eq_trans.
  - eapply ga_typ_sub_comp; eassumption.
  - eapply ga_typ_eq_sub_sub; [| exact HB].
    eapply wf_sub_eq_trans.
    + eapply wf_sub_eq_extend_compose; eassumption.
    + eapply ga_sub_eq_extend_cong; [exact Hc | exact HA | | ].
      * eapply exp_eq_refl. eapply wf_exp_sub; eassumption.
      * eapply ga_typ_sub_comp; [exact Ht | exact HId | exact HA].
Qed.

Lemma ga_typ_wk_var0 : forall Γ A B k, {{ Γ, A ⊢ B : Type@k }} -> {{ Γ, A ⊢ B[Wk,,#0] ≈ B : Type@k }}.
Proof.
  intros * HB.
  destruct (ga_ext_inv _ _ _ _ HB) as [i HA].
  pose proof (presup_exp _ _ _ HB) as [Hc _].
  assert (HId : {{ Γ, A ⊢s Id : Γ, A }}) by (eapply wf_sub_id; exact Hc).
  assert (Hwk : {{ Γ, A ⊢s Wk : Γ }}) by (eapply wf_sub_weaken; exact Hc).
  assert (Hc' : {{ Γ, A ⊢s Wk∘Id ≈ Wk : Γ }}) by (eapply wf_sub_eq_id_compose_left; exact Hwk).
  assert (Hv : {{ Γ, A ⊢ #0 : A[Wk] }}) by (eapply wf_vlookup; [exact Hc | constructor]).
  assert (E : {{ Γ, A ⊢s Id ≈ Wk,,#0 : Γ, A }}).
  { eapply wf_sub_eq_trans; [eapply wf_sub_eq_extend; exact HId |].
    eapply ga_sub_eq_extend_cong; [exact Hc' | exact HA | | ].
    - eapply wf_exp_eq_sub_id. exact Hv.
    - eapply wf_exp_eq_sym. eapply ga_typ_eq_sub_sub; [exact Hc' | exact HA]. }
  eapply wf_exp_eq_trans.
  - eapply wf_exp_eq_sym. eapply ga_typ_eq_sub_sub; [exact E | exact HB].
  - eapply ga_typ_sub_id; exact HB.
Qed.

(* ======== GlueCoreB1.v ======== *)
(* team GA: core lemmas about glu_univ_elem (part B1) *)
From Stdlib Require Import Lia List Relations.Relation_Definitions.
From Equations Require Import Equations.
Generalizable All Variables.

Lemma ga_glu_unfold : forall i R P El a,
    glu_univ_elem i R P El a <-> glu_univ_elem_core i (fun j _ => glu_univ_elem j) R P El a.
Proof.
  intros. rewrite glu_univ_elem_equation_1. reflexivity.
Qed.

Lemma ga_glu_fold : forall i R P El a,
    glu_univ_elem_core i (fun j _ => glu_univ_elem j) R P El a -> glu_univ_elem i R P El a.
Proof. intros. apply ga_glu_unfold. assumption. Qed.

Lemma ga_glu_unf : forall i R P El a,
    glu_univ_elem i R P El a -> glu_univ_elem_core i (fun j _ => glu_univ_elem j) R P El a.
Proof. intros. apply ga_glu_unfold. assumption. Qed.

Lemma glu_univ_elem_univ_inv : forall i R P El j,
    glu_univ_elem i R P El (d_univ j) ->
    j < i /\ rel_equiv R (per_univ j) /\ typ_pred_equiv P (univ_glu_typ_pred j) /\
    exp_pred_equiv El (univ_glu_exp_pred j R (glu_univ_elem j)).
Proof.
  intros * H. apply ga_glu_unf in H. inversion H; subst. exact (conj H1 (conj H2 (conj H3 H7))).
Qed.

Lemma glu_univ_elem_univ_intro : forall i R P El j,
    j < i -> rel_equiv R (per_univ j) -> typ_pred_equiv P (univ_glu_typ_pred j) ->
    exp_pred_equiv El (univ_glu_exp_pred j R (glu_univ_elem j)) ->
    glu_univ_elem i R P El (d_univ j).
Proof.
  intros. apply ga_glu_fold. econstructor; eauto.
Qed.

Lemma glu_univ_elem_nat_inv : forall i R P El,
    glu_univ_elem i R P El d_nat ->
    rel_equiv R per_nat /\ typ_pred_equiv P nat_glu_typ_pred /\ exp_pred_equiv El (nat_glu_exp_pred R).
Proof.
  intros * H. apply ga_glu_unf in H. inversion H; subst. repeat apply conj; assumption.
Qed.

Lemma glu_univ_elem_nat_intro : forall i R P El,
    rel_equiv R per_nat -> typ_pred_equiv P nat_glu_typ_pred -> exp_pred_equiv El (nat_glu_exp_pred R) ->
    glu_univ_elem i R P El d_nat.
Proof.
  intros. apply ga_glu_fold. econstructor; eauto.
Qed.

Lemma glu_univ_elem_pi_inv : forall i R P El a ρ B,
    glu_univ_elem i R P El (d_pi a ρ B) ->
    exists IR IP IEl OR OP OEl,
      per_univ_elem i R (d_pi a ρ B) (d_pi a ρ B) /\ glu_univ_elem i IR IP IEl a /\
      (forall c, IR c c -> exists b, {{ ⟦ B ⟧ ρ ↦ c ↘ b }}) /\
      (forall c b, IR c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> glu_univ_elem i (OR c) (OP c) (OEl c) b) /\
      typ_pred_equiv P (pi_glu_typ_pred IP IEl OP) /\ exp_pred_equiv El (pi_glu_exp_pred R IP IEl OP OEl).
Proof.
  intros * H. apply ga_glu_unf in H. inversion H; subst.
  do 6 eexists. repeat apply conj; eauto using ga_glu_fold.
Qed.

Lemma glu_univ_elem_sigma_inv : forall i R P El a ρ B,
    glu_univ_elem i R P El (d_sigma a ρ B) ->
    exists IR IP IEl OR OP OEl,
      per_univ_elem i R (d_sigma a ρ B) (d_sigma a ρ B) /\ glu_univ_elem i IR IP IEl a /\
      (forall c, IR c c -> exists b, {{ ⟦ B ⟧ ρ ↦ c ↘ b }}) /\
      (forall c b, IR c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> glu_univ_elem i (OR c) (OP c) (OEl c) b) /\
      typ_pred_equiv P (sigma_glu_typ_pred IP IEl OP) /\ exp_pred_equiv El (sigma_glu_exp_pred R IP IEl OP OEl).
Proof.
  intros * H. apply ga_glu_unf in H. inversion H; subst.
  do 6 eexists. repeat apply conj; eauto using ga_glu_fold.
Qed.

Lemma glu_univ_elem_eq_inv : forall i R P El a m1 m2,
    glu_univ_elem i R P El (d_eq a m1 m2) ->
    exists IR IP IEl,
      per_univ_elem i R (d_eq a m1 m2) (d_eq a m1 m2) /\ glu_univ_elem i IR IP IEl a /\
      typ_pred_equiv P (eq_glu_typ_pred IP IEl m1 m2) /\ exp_pred_equiv El (eq_glu_exp_pred R IP IEl m1 m2).
Proof.
  intros * H. apply ga_glu_unf in H. inversion H; subst.
  do 3 eexists. repeat apply conj; eauto using ga_glu_fold.
Qed.

Lemma glu_univ_elem_eq_intro : forall i R a m1 m2 IR IP IEl P El,
    per_univ_elem i R (d_eq a m1 m2) (d_eq a m1 m2) -> glu_univ_elem i IR IP IEl a ->
    typ_pred_equiv P (eq_glu_typ_pred IP IEl m1 m2) -> exp_pred_equiv El (eq_glu_exp_pred R IP IEl m1 m2) ->
    glu_univ_elem i R P El (d_eq a m1 m2).
Proof.
  intros. apply ga_glu_fold. econstructor; eauto using ga_glu_unf.
Qed.

Lemma glu_univ_elem_neut_inv : forall i R P El a b,
    glu_univ_elem i R P El (d_neut a b) ->
    per_bot b b /\ rel_equiv R per_ne /\ typ_pred_equiv P (ne_glu_typ_pred b) /\ exp_pred_equiv El (ne_glu_exp_pred b R).
Proof.
  intros * H. apply ga_glu_unf in H. inversion H; subst. repeat apply conj; assumption.
Qed.

Lemma glu_univ_elem_neut_intro : forall i R P El a b,
    per_bot b b -> rel_equiv R per_ne -> typ_pred_equiv P (ne_glu_typ_pred b) -> exp_pred_equiv El (ne_glu_exp_pred b R) ->
    glu_univ_elem i R P El (d_neut a b).
Proof.
  intros. apply ga_glu_fold. econstructor; eauto.
Qed.

(* raw intros for Pi / Sigma, with the family given *)
Lemma ga_pi_raw_intro : forall i R P El a ρ B IR IP IEl OR OP OEl,
    per_univ_elem i R (d_pi a ρ B) (d_pi a ρ B) -> glu_univ_elem i IR IP IEl a ->
    (forall c, IR c c -> exists b, {{ ⟦ B ⟧ ρ ↦ c ↘ b }}) ->
    (forall c b, IR c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> glu_univ_elem i (OR c) (OP c) (OEl c) b) ->
    typ_pred_equiv P (pi_glu_typ_pred IP IEl OP) -> exp_pred_equiv El (pi_glu_exp_pred R IP IEl OP OEl) ->
    glu_univ_elem i R P El (d_pi a ρ B).
Proof.
  intros. apply ga_glu_fold. econstructor; eauto using ga_glu_unf.
Qed.

Lemma ga_sigma_raw_intro : forall i R P El a ρ B IR IP IEl OR OP OEl,
    per_univ_elem i R (d_sigma a ρ B) (d_sigma a ρ B) -> glu_univ_elem i IR IP IEl a ->
    (forall c, IR c c -> exists b, {{ ⟦ B ⟧ ρ ↦ c ↘ b }}) ->
    (forall c b, IR c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> glu_univ_elem i (OR c) (OP c) (OEl c) b) ->
    typ_pred_equiv P (sigma_glu_typ_pred IP IEl OP) -> exp_pred_equiv El (sigma_glu_exp_pred R IP IEl OP OEl) ->
    glu_univ_elem i R P El (d_sigma a ρ B).
Proof.
  intros. apply ga_glu_fold. econstructor; eauto using ga_glu_unf.
Qed.

(* ---------- basic facts about elements ---------- *)
Lemma ga_rel_equiv_sym : forall (R R' : relation domain), rel_equiv R R' -> rel_equiv R' R.
Proof. intros R R' H m m'. symmetry. apply H. Qed.

Lemma ga_elem_facts : forall i R P El a Δ M A m, glu_univ_elem i R P El a -> El Δ M A m ->
    {{ Δ ⊢ M : A }} /\ R m m /\ P Δ A.
Proof.
  intros * H He. apply ga_glu_unf in H. inversion H; subst;
    match goal with HE : exp_pred_equiv _ _ |- _ => apply HE in He end;
    match goal with HP : typ_pred_equiv _ _ |- _ => rename HP into HPe end; cbn in He.
  - destruct He as (?&?&?&?). repeat apply conj; try assumption. apply HPe. assumption.
  - destruct He as (?&?&?&?). repeat apply conj; try assumption. apply HPe. assumption.
  - destruct He as (?&?&k&A1&B1&?&?). repeat apply conj; try assumption. apply HPe. exists k, A1, B1. assumption.
  - destruct He as (?&?&k&A1&B1&?&?). repeat apply conj; try assumption. apply HPe. exists k, A1, B1. assumption.
  - destruct He as (?&?&k&A1&M1&M2&?&?). repeat apply conj; try assumption. apply HPe. exists k, A1, M1, M2. assumption.
  - destruct He as (?&?&?&?). repeat apply conj; try assumption. apply HPe. assumption.
Qed.

Lemma glu_univ_elem_per : forall i R P El a, glu_univ_elem i R P El a -> per_univ_elem i R a a.
Proof.
  intros * H. apply ga_glu_unf in H. inversion H; subst.
  - eapply per_univ_elem_morphism; [apply per_univ_elem_univ_intro; assumption|].
    apply ga_rel_equiv_sym; assumption.
  - eapply per_univ_elem_morphism; [apply per_univ_elem_nat_intro|].
    apply ga_rel_equiv_sym; assumption.
  - assumption.
  - assumption.
  - assumption.
  - eapply per_univ_elem_morphism; [apply per_univ_elem_neut_intro; eassumption|].
    apply ga_rel_equiv_sym; assumption.
Qed.

Lemma glu_univ_elem_elem_per : forall i R P El a Δ M A m, glu_univ_elem i R P El a -> El Δ M A m -> R m m.
Proof. intros * H He. destruct (ga_elem_facts _ _ _ _ _ _ _ _ _ H He) as (?&?&?). assumption. Qed.
Lemma glu_univ_elem_elem_typ : forall i R P El a Δ M A m, glu_univ_elem i R P El a -> El Δ M A m ->
    {{ Δ ⊢ M : A }}.
Proof. intros * H He. destruct (ga_elem_facts _ _ _ _ _ _ _ _ _ H He) as (?&?&?). assumption. Qed.
Lemma glu_univ_elem_elem_typ_pred : forall i R P El a Δ M A m, glu_univ_elem i R P El a -> El Δ M A m -> P Δ A.
Proof. intros * H He. destruct (ga_elem_facts _ _ _ _ _ _ _ _ _ H He) as (?&?&?). assumption. Qed.

Lemma ga_eq_typ_wf : forall Δ A B k, {{ Δ ⊢ A ≈ B : Type@k }} -> exists k, {{ Δ ⊢ A : Type@k }}.
Proof. intros * H. apply presup_exp_eq in H as (?&?&?). eauto. Qed.

Lemma glu_univ_elem_typ_wf : forall i R P El a Δ A, glu_univ_elem i R P El a -> P Δ A -> exists k, {{ Δ ⊢ A : Type@k }}.
Proof.
  intros * H HPA. apply ga_glu_unf in H. inversion H; subst;
    match goal with HP : typ_pred_equiv _ _ |- _ => apply HP in HPA end; cbn in HPA.
  - destruct HPA as (k&?&?). eapply ga_eq_typ_wf; eassumption.
  - destruct HPA as [k ?]. eapply ga_eq_typ_wf; eassumption.
  - destruct HPA as (k&A1&B1&?&?&?&?). eapply ga_eq_typ_wf; eassumption.
  - destruct HPA as (k&A1&B1&?&?&?&?). eapply ga_eq_typ_wf; eassumption.
  - destruct HPA as (k&A1&M1&M2&?&?&?&?&?&?&?). eapply ga_eq_typ_wf; eassumption.
  - destruct HPA as (k&?&?). eauto.
Qed.

(* ---------- equivalence algebra ---------- *)
Lemma ga1_re_trans : forall (R R' R'' : relation domain), rel_equiv R R' -> rel_equiv R' R'' -> rel_equiv R R''.
Proof. intros R R' R'' H1 H2 m m'. rewrite (H1 m m'). apply H2. Qed.
Lemma ga_pe_sym : forall (P P' : typ_pred), typ_pred_equiv P P' -> typ_pred_equiv P' P.
Proof. intros P P' H Δ A. symmetry. apply H. Qed.
Lemma ga_pe_trans : forall (P P' P'' : typ_pred), typ_pred_equiv P P' -> typ_pred_equiv P' P'' -> typ_pred_equiv P P''.
Proof. intros P P' P'' H1 H2 Δ A. rewrite (H1 Δ A). apply H2. Qed.
Lemma ga_ee_sym : forall (E E' : glu_exp_pred), exp_pred_equiv E E' -> exp_pred_equiv E' E.
Proof. intros E E' H Δ M A m. symmetry. apply H. Qed.
Lemma ga_ee_trans : forall (E E' E'' : glu_exp_pred), exp_pred_equiv E E' -> exp_pred_equiv E' E'' -> exp_pred_equiv E E''.
Proof. intros E E' E'' H1 H2 Δ M A m. rewrite (H1 Δ M A m). apply H2. Qed.
Lemma ga_re_refl : forall (R : relation domain), rel_equiv R R.
Proof. intros R m m'. reflexivity. Qed.
Lemma ga_pe_refl : forall (P : typ_pred), typ_pred_equiv P P.
Proof. intros P Δ A. reflexivity. Qed.
Lemma ga_ee_refl : forall (E : glu_exp_pred), exp_pred_equiv E E.
Proof. intros E Δ M A m. reflexivity. Qed.

(* dependence of the element predicates on R *)
Lemma ga_univ_exp_R : forall j R R' UG, rel_equiv R R' ->
    exp_pred_equiv (univ_glu_exp_pred j R UG) (univ_glu_exp_pred j R' UG).
Proof.
  intros * H Δ M A m. unfold univ_glu_exp_pred. rewrite (H m m). reflexivity.
Qed.
Lemma ga_nat_exp_R : forall R R', rel_equiv R R' -> exp_pred_equiv (nat_glu_exp_pred R) (nat_glu_exp_pred R').
Proof. intros * H Δ M A m. unfold nat_glu_exp_pred. rewrite (H m m). reflexivity. Qed.
Lemma ga_pi_exp_R : forall R R' IP IEl OP OEl, rel_equiv R R' ->
    exp_pred_equiv (pi_glu_exp_pred R IP IEl OP OEl) (pi_glu_exp_pred R' IP IEl OP OEl).
Proof. intros * H Δ M A m. unfold pi_glu_exp_pred. rewrite (H m m). reflexivity. Qed.
Lemma ga_sigma_exp_R : forall R R' IP IEl OP OEl, rel_equiv R R' ->
    exp_pred_equiv (sigma_glu_exp_pred R IP IEl OP OEl) (sigma_glu_exp_pred R' IP IEl OP OEl).
Proof. intros * H Δ M A m. unfold sigma_glu_exp_pred. rewrite (H m m). reflexivity. Qed.
Lemma ga_eq_exp_R : forall R R' IP IEl m1 m2, rel_equiv R R' ->
    exp_pred_equiv (eq_glu_exp_pred R IP IEl m1 m2) (eq_glu_exp_pred R' IP IEl m1 m2).
Proof. intros * H Δ M A m. unfold eq_glu_exp_pred. rewrite (H m m). reflexivity. Qed.
Lemma ga_ne_exp_R : forall c R R', rel_equiv R R' -> exp_pred_equiv (ne_glu_exp_pred c R) (ne_glu_exp_pred c R').
Proof. intros * H Δ M A m. unfold ne_glu_exp_pred. rewrite (H m m). reflexivity. Qed.

Ltac ga_solve_glu := first [eassumption | eapply ga_glu_fold; eassumption | (intros ? ? ?; intros; eapply ga_glu_fold; eauto)].

Lemma glu_univ_elem_morphism : forall i R P El a R' P' El',
    glu_univ_elem i R P El a -> rel_equiv R R' -> typ_pred_equiv P P' -> exp_pred_equiv El El' ->
    glu_univ_elem i R' P' El' a.
Proof.
  intros * H HR HP HE. apply ga_glu_unf in H. inversion H; subst.
  - apply glu_univ_elem_univ_intro; try assumption.
    + eapply ga1_re_trans; [apply ga_rel_equiv_sym; eassumption|]. assumption.
    + eapply ga_pe_trans; [apply ga_pe_sym; eassumption|]. assumption.
    + eapply ga_ee_trans; [apply ga_ee_sym; eassumption|].
      eapply ga_ee_trans; [eassumption|]. apply ga_univ_exp_R. assumption.
  - apply glu_univ_elem_nat_intro.
    + eapply ga1_re_trans; [apply ga_rel_equiv_sym; eassumption|]. assumption.
    + eapply ga_pe_trans; [apply ga_pe_sym; eassumption|]. assumption.
    + eapply ga_ee_trans; [apply ga_ee_sym; eassumption|].
      eapply ga_ee_trans; [eassumption|]. apply ga_nat_exp_R. assumption.
  - eapply ga_pi_raw_intro; try ga_solve_glu.
    + eapply per_univ_elem_morphism; eassumption.
    + eapply ga_pe_trans; [apply ga_pe_sym; eassumption|]. assumption.
    + eapply ga_ee_trans; [apply ga_ee_sym; eassumption|].
      eapply ga_ee_trans; [eassumption|]. apply ga_pi_exp_R. assumption.
  - eapply ga_sigma_raw_intro; try ga_solve_glu.
    + eapply per_univ_elem_morphism; eassumption.
    + eapply ga_pe_trans; [apply ga_pe_sym; eassumption|]. assumption.
    + eapply ga_ee_trans; [apply ga_ee_sym; eassumption|].
      eapply ga_ee_trans; [eassumption|]. apply ga_sigma_exp_R. assumption.
  - eapply glu_univ_elem_eq_intro; try ga_solve_glu.
    + eapply per_univ_elem_morphism; eassumption.
    + eapply ga_pe_trans; [apply ga_pe_sym; eassumption|]. assumption.
    + eapply ga_ee_trans; [apply ga_ee_sym; eassumption|].
      eapply ga_ee_trans; [eassumption|]. apply ga_eq_exp_R. assumption.
  - apply glu_univ_elem_neut_intro.
    + assumption.
    + eapply ga1_re_trans; [apply ga_rel_equiv_sym; eassumption|]. assumption.
    + eapply ga_pe_trans; [apply ga_pe_sym; eassumption|]. assumption.
    + eapply ga_ee_trans; [apply ga_ee_sym; eassumption|].
      eapply ga_ee_trans; [eassumption|]. apply ga_ne_exp_R. assumption.
Qed.

Lemma ga_cumu_core : forall i j R P El a,
    glu_univ_elem_core i (fun j _ => glu_univ_elem j) R P El a -> i <= j -> glu_univ_elem j R P El a.
Proof.
  intros i j R P El a H. induction H; intros Hij.
  - apply glu_univ_elem_univ_intro; try assumption. lia.
  - apply glu_univ_elem_nat_intro; assumption.
  - eapply ga_pi_raw_intro; eauto using per_univ_elem_cumu.
  - eapply ga_sigma_raw_intro; eauto using per_univ_elem_cumu.
  - eapply glu_univ_elem_eq_intro; eauto using per_univ_elem_cumu.
  - apply glu_univ_elem_neut_intro; assumption.
Qed.

Lemma glu_univ_elem_cumu : forall i j R P El a, glu_univ_elem i R P El a -> i <= j -> glu_univ_elem j R P El a.
Proof. intros. eapply ga_cumu_core; [apply ga_glu_unf|]; eassumption. Qed.

(* ---------- congruence of the predicate constructors ---------- *)
Definition ga_fam_p (IEl : glu_exp_pred) (OP OP' : domain -> typ_pred) : Prop :=
  forall Δ N A c, IEl Δ N A c -> typ_pred_equiv (OP c) (OP' c).
Definition ga_fam_e (IEl : glu_exp_pred) (OEl OEl' : domain -> glu_exp_pred) : Prop :=
  forall Δ N A c, IEl Δ N A c -> exp_pred_equiv (OEl c) (OEl' c).

Lemma ga_fam_p_sym : forall IEl IEl' OP OP', exp_pred_equiv IEl IEl' -> ga_fam_p IEl OP OP' -> ga_fam_p IEl' OP' OP.
Proof.
  intros * HE HO Δ N A c Hel. apply ga_pe_sym. eapply HO. apply HE. eassumption.
Qed.
Lemma ga_fam_e_sym : forall IEl IEl' OEl OEl', exp_pred_equiv IEl IEl' -> ga_fam_e IEl OEl OEl' -> ga_fam_e IEl' OEl' OEl.
Proof.
  intros * HE HO Δ N A c Hel. apply ga_ee_sym. eapply HO. apply HE. eassumption.
Qed.

Lemma ga1_psd_imp : forall F k A1 B1 Δ A IP IP' IEl IEl' OP OP',
    typ_pred_equiv IP IP' -> exp_pred_equiv IEl IEl' -> ga_fam_p IEl OP OP' ->
    pi_sigma_data IP IEl OP F k A1 B1 Δ A -> pi_sigma_data IP' IEl' OP' F k A1 B1 Δ A.
Proof.
  intros * HP HE HO (h1&h2&h3&h4). refine (conj h1 (conj h2 (conj h3 _))).
  intros Δ' τ Hτ. destruct (h4 Δ' τ Hτ) as [h5 h6]. split.
  - apply HP. exact h5.
  - intros N c Hel. pose proof (proj2 (HE _ _ _ _) Hel) as Hel0.
    apply (HO _ _ _ _ Hel0). exact (h6 N c Hel0).
Qed.

Lemma ga_pi_typ_equiv : forall IP IP' IEl IEl' OP OP',
    typ_pred_equiv IP IP' -> exp_pred_equiv IEl IEl' -> ga_fam_p IEl OP OP' ->
    typ_pred_equiv (pi_glu_typ_pred IP IEl OP) (pi_glu_typ_pred IP' IEl' OP').
Proof.
  intros * HP HE HO Δ A. split; intros (k&A1&B1&H); exists k, A1, B1.
  - eapply ga1_psd_imp; eassumption.
  - eapply ga1_psd_imp; [apply ga_pe_sym; eassumption | apply ga_ee_sym; eassumption | eapply ga_fam_p_sym; eassumption | eassumption].
Qed.
Lemma ga_sigma_typ_equiv : forall IP IP' IEl IEl' OP OP',
    typ_pred_equiv IP IP' -> exp_pred_equiv IEl IEl' -> ga_fam_p IEl OP OP' ->
    typ_pred_equiv (sigma_glu_typ_pred IP IEl OP) (sigma_glu_typ_pred IP' IEl' OP').
Proof.
  intros * HP HE HO Δ A. split; intros (k&A1&B1&H); exists k, A1, B1.
  - eapply ga1_psd_imp; eassumption.
  - eapply ga1_psd_imp; [apply ga_pe_sym; eassumption | apply ga_ee_sym; eassumption | eapply ga_fam_p_sym; eassumption | eassumption].
Qed.

Lemma ga_pi_exp_imp : forall R R' IP IP' IEl IEl' OP OP' OEl OEl' Δ M A m,
    rel_equiv R R' -> typ_pred_equiv IP IP' -> exp_pred_equiv IEl IEl' -> ga_fam_p IEl OP OP' -> ga_fam_e IEl OEl OEl' ->
    pi_glu_exp_pred R IP IEl OP OEl Δ M A m -> pi_glu_exp_pred R' IP' IEl' OP' OEl' Δ M A m.
Proof.
  intros * HR HP HE HO HOE (h0&h1&k&A1&B1&hd&hf).
  refine (conj h0 (conj (proj1 (HR _ _) h1) _)). exists k, A1, B1. split.
  - eapply ga1_psd_imp; eassumption.
  - intros Δ' τ N c Hτ Hel. pose proof (proj2 (HE _ _ _ _) Hel) as Hel0.
    destruct (hf Δ' τ N c Hτ Hel0) as (r&hr&hel). exists r. split; [exact hr|].
    apply (HOE _ _ _ _ Hel0). exact hel.
Qed.

Lemma ga_pi_exp_equiv : forall R R' IP IP' IEl IEl' OP OP' OEl OEl',
    rel_equiv R R' -> typ_pred_equiv IP IP' -> exp_pred_equiv IEl IEl' -> ga_fam_p IEl OP OP' -> ga_fam_e IEl OEl OEl' ->
    exp_pred_equiv (pi_glu_exp_pred R IP IEl OP OEl) (pi_glu_exp_pred R' IP' IEl' OP' OEl').
Proof.
  intros * HR HP HE HO HOE Δ M A m. split; intros H.
  - eapply ga_pi_exp_imp; eassumption.
  - eapply ga_pi_exp_imp; [apply ga_rel_equiv_sym; eassumption | apply ga_pe_sym; eassumption | apply ga_ee_sym; eassumption
      | eapply ga_fam_p_sym; eassumption | eapply ga_fam_e_sym; eassumption | eassumption].
Qed.

Lemma ga_sigma_exp_imp : forall R R' IP IP' IEl IEl' OP OP' OEl OEl' Δ M A m,
    rel_equiv R R' -> typ_pred_equiv IP IP' -> exp_pred_equiv IEl IEl' -> ga_fam_p IEl OP OP' -> ga_fam_e IEl OEl OEl' ->
    sigma_glu_exp_pred R IP IEl OP OEl Δ M A m -> sigma_glu_exp_pred R' IP' IEl' OP' OEl' Δ M A m.
Proof.
  intros * HR HP HE HO HOE (h0&h1&k&A1&B1&hd&m1&m2&e1&e2&hi&ho).
  refine (conj h0 (conj (proj1 (HR _ _) h1) _)). exists k, A1, B1. split.
  - eapply ga1_psd_imp; eassumption.
  - exists m1, m2. repeat apply conj; try assumption.
    + apply HE. assumption.
    + apply (HOE _ _ _ _ hi). assumption.
Qed.

Lemma ga_sigma_exp_equiv : forall R R' IP IP' IEl IEl' OP OP' OEl OEl',
    rel_equiv R R' -> typ_pred_equiv IP IP' -> exp_pred_equiv IEl IEl' -> ga_fam_p IEl OP OP' -> ga_fam_e IEl OEl OEl' ->
    exp_pred_equiv (sigma_glu_exp_pred R IP IEl OP OEl) (sigma_glu_exp_pred R' IP' IEl' OP' OEl').
Proof.
  intros * HR HP HE HO HOE Δ M A m. split; intros H.
  - eapply ga_sigma_exp_imp; eassumption.
  - eapply ga_sigma_exp_imp; [apply ga_rel_equiv_sym; eassumption | apply ga_pe_sym; eassumption | apply ga_ee_sym; eassumption
      | eapply ga_fam_p_sym; eassumption | eapply ga_fam_e_sym; eassumption | eassumption].
Qed.

Lemma ga_eq_data_imp : forall IP IP' IEl IEl' m1 m2 k A1 M1 M2 Δ A,
    typ_pred_equiv IP IP' -> exp_pred_equiv IEl IEl' ->
    eq_data IP IEl m1 m2 k A1 M1 M2 Δ A -> eq_data IP' IEl' m1 m2 k A1 M1 M2 Δ A.
Proof.
  intros * HP HE (h1&h2&h3&h4&h5&h6&h7). repeat apply conj; try assumption.
  - apply HP. assumption.
  - apply HE. assumption.
  - apply HE. assumption.
Qed.

Lemma ga_eq_typ_equiv : forall IP IP' IEl IEl' m1 m2,
    typ_pred_equiv IP IP' -> exp_pred_equiv IEl IEl' ->
    typ_pred_equiv (eq_glu_typ_pred IP IEl m1 m2) (eq_glu_typ_pred IP' IEl' m1 m2).
Proof.
  intros * HP HE Δ A. split; intros (k&A1&M1&M2&H); exists k, A1, M1, M2.
  - eapply ga_eq_data_imp; eassumption.
  - eapply ga_eq_data_imp; [apply ga_pe_sym; eassumption | apply ga_ee_sym; eassumption | eassumption].
Qed.

Lemma ga_eq_elem_imp : forall IEl IEl' Δ M A A1 m, exp_pred_equiv IEl IEl' ->
    glu_eq_elem IEl Δ M A A1 m -> glu_eq_elem IEl' Δ M A A1 m.
Proof.
  intros * HE [(N&n&h1&h2&h3)|(a&c&h1&h2)].
  - left. exists N, n. destruct h3 as (h3&h4). repeat apply conj; try assumption. apply HE. assumption.
  - right. exists a, c. split; assumption.
Qed.

Lemma ga_eq_exp_equiv : forall R R' IP IP' IEl IEl' m1 m2,
    rel_equiv R R' -> typ_pred_equiv IP IP' -> exp_pred_equiv IEl IEl' ->
    exp_pred_equiv (eq_glu_exp_pred R IP IEl m1 m2) (eq_glu_exp_pred R' IP' IEl' m1 m2).
Proof.
  intros * HR HP HE Δ M A m. split; intros (h0&h1&k&A1&M1&M2&hd&he).
  - refine (conj h0 (conj (proj1 (HR _ _) h1) _)). exists k, A1, M1, M2. split.
    + eapply ga_eq_data_imp; eassumption.
    + eapply ga_eq_elem_imp; eassumption.
  - refine (conj h0 (conj (proj2 (HR _ _) h1) _)). exists k, A1, M1, M2. split.
    + eapply ga_eq_data_imp; [apply ga_pe_sym; eassumption | apply ga_ee_sym; eassumption | eassumption].
    + eapply ga_eq_elem_imp; [apply ga_ee_sym; eassumption | eassumption].
Qed.

Definition ga_equivs (R : relation domain) (P : typ_pred) (El : glu_exp_pred)
  (R' : relation domain) (P' : typ_pred) (El' : glu_exp_pred) : Prop :=
  rel_equiv R R' /\ typ_pred_equiv P P' /\ exp_pred_equiv El El'.

Lemma ga_unique_same : forall i R P El a R' P' El',
    glu_univ_elem i R P El a -> glu_univ_elem i R' P' El' a -> ga_equivs R P El R' P' El'.
Proof.
  intros i R P El a R' P' El' H. apply ga_glu_unf in H. revert R' P' El'.
  induction H as [ j Hj R P El HR HP HE
                 | R P El HR HP HE
                 | a ρ B R P El IR IP IEl OR OP OEl Hper Hdom IHdom Hev Hfam IHfam HP HE
                 | a ρ B R P El IR IP IEl OR OP OEl Hper Hdom IHdom Hev Hfam IHfam HP HE
                 | a m1 m2 R P El IR IP IEl Hper Hdom IHdom HP HE
                 | a b R P El Hb HR HP HE ];
    intros R' P' El' H'.
  - apply glu_univ_elem_univ_inv in H' as (_&HR'&HP'&HE').
    repeat apply conj.
    + eapply ga1_re_trans; [eassumption|]. apply ga_rel_equiv_sym. assumption.
    + eapply ga_pe_trans; [eassumption|]. apply ga_pe_sym. assumption.
    + eapply ga_ee_trans; [eassumption|]. eapply ga_ee_trans; [|apply ga_ee_sym; eassumption].
      apply ga_univ_exp_R. eapply ga1_re_trans; [exact HR | apply ga_rel_equiv_sym; exact HR'].
  - apply glu_univ_elem_nat_inv in H' as (HR'&HP'&HE').
    repeat apply conj.
    + eapply ga1_re_trans; [eassumption|]. apply ga_rel_equiv_sym. assumption.
    + eapply ga_pe_trans; [eassumption|]. apply ga_pe_sym. assumption.
    + eapply ga_ee_trans; [eassumption|]. eapply ga_ee_trans; [|apply ga_ee_sym; eassumption].
      apply ga_nat_exp_R. eapply ga1_re_trans; [exact HR | apply ga_rel_equiv_sym; exact HR'].
  - apply glu_univ_elem_pi_inv in H' as (IR'&IP'&IEl'&OR'&OP'&OEl'&Hper'&Hdom'&Hev'&Hfam'&HP'&HE').
    destruct (IHdom _ _ _ Hdom') as (hIR&hIP&hIEl).
    assert (hfam : forall c, IR c c -> typ_pred_equiv (OP c) (OP' c) /\ exp_pred_equiv (OEl c) (OEl' c)).
    { intros c Hc. destruct (Hev c Hc) as [b hb].
      destruct (IHfam c b Hc hb _ _ _ (Hfam' c b (proj1 (hIR c c) Hc) hb)) as (_&?&?). split; assumption. }
    assert (hOP : ga_fam_p IEl OP OP') by (intros Δ N A c Hel; exact (proj1 (hfam c (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ (ga_glu_fold _ _ _ _ _ Hdom) Hel)))).
    assert (hOE : ga_fam_e IEl OEl OEl') by (intros Δ N A c Hel; exact (proj2 (hfam c (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ (ga_glu_fold _ _ _ _ _ Hdom) Hel)))).
    assert (hR : rel_equiv R R') by (eapply per_univ_elem_right_irrel; eassumption).
    repeat apply conj; [assumption| |].
    + eapply ga_pe_trans; [eassumption|]. eapply ga_pe_trans; [|apply ga_pe_sym; eassumption].
      apply ga_pi_typ_equiv; assumption.
    + eapply ga_ee_trans; [eassumption|]. eapply ga_ee_trans; [|apply ga_ee_sym; eassumption].
      apply ga_pi_exp_equiv; assumption.
  - apply glu_univ_elem_sigma_inv in H' as (IR'&IP'&IEl'&OR'&OP'&OEl'&Hper'&Hdom'&Hev'&Hfam'&HP'&HE').
    destruct (IHdom _ _ _ Hdom') as (hIR&hIP&hIEl).
    assert (hfam : forall c, IR c c -> typ_pred_equiv (OP c) (OP' c) /\ exp_pred_equiv (OEl c) (OEl' c)).
    { intros c Hc. destruct (Hev c Hc) as [b hb].
      destruct (IHfam c b Hc hb _ _ _ (Hfam' c b (proj1 (hIR c c) Hc) hb)) as (_&?&?). split; assumption. }
    assert (hOP : ga_fam_p IEl OP OP') by (intros Δ N A c Hel; exact (proj1 (hfam c (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ (ga_glu_fold _ _ _ _ _ Hdom) Hel)))).
    assert (hOE : ga_fam_e IEl OEl OEl') by (intros Δ N A c Hel; exact (proj2 (hfam c (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ (ga_glu_fold _ _ _ _ _ Hdom) Hel)))).
    assert (hR : rel_equiv R R') by (eapply per_univ_elem_right_irrel; eassumption).
    repeat apply conj; [assumption| |].
    + eapply ga_pe_trans; [eassumption|]. eapply ga_pe_trans; [|apply ga_pe_sym; eassumption].
      apply ga_sigma_typ_equiv; assumption.
    + eapply ga_ee_trans; [eassumption|]. eapply ga_ee_trans; [|apply ga_ee_sym; eassumption].
      apply ga_sigma_exp_equiv; assumption.
  - apply glu_univ_elem_eq_inv in H' as (IR'&IP'&IEl'&Hper'&Hdom'&HP'&HE').
    destruct (IHdom _ _ _ Hdom') as (hIR&hIP&hIEl).
    assert (hR : rel_equiv R R') by (eapply per_univ_elem_right_irrel; eassumption).
    repeat apply conj; [assumption| |].
    + eapply ga_pe_trans; [eassumption|]. eapply ga_pe_trans; [|apply ga_pe_sym; eassumption].
      apply ga_eq_typ_equiv; assumption.
    + eapply ga_ee_trans; [eassumption|]. eapply ga_ee_trans; [|apply ga_ee_sym; eassumption].
      apply ga_eq_exp_equiv; assumption.
  - apply glu_univ_elem_neut_inv in H' as (_&HR'&HP'&HE').
    assert (hR : rel_equiv R R').
    { eapply ga1_re_trans; [eassumption|]. apply ga_rel_equiv_sym. assumption. }
    repeat apply conj; [assumption| |].
    + eapply ga_pe_trans; [eassumption|]. apply ga_pe_sym. assumption.
    + eapply ga_ee_trans; [eassumption|]. eapply ga_ee_trans; [|apply ga_ee_sym; eassumption].
      apply ga_ne_exp_R. assumption.
Qed.

Lemma glu_univ_elem_unique : forall i j R P El a R' P' El',
    glu_univ_elem i R P El a -> glu_univ_elem j R' P' El' a ->
    rel_equiv R R' /\ typ_pred_equiv P P' /\ exp_pred_equiv El El'.
Proof.
  intros * H H'. eapply ga_unique_same.
  - eapply (glu_univ_elem_cumu i (Nat.max i j)); [exact H | lia].
  - eapply (glu_univ_elem_cumu j (Nat.max i j)); [exact H' | lia].
Qed.

(* ---------- induction principle for per_univ_elem (the family premise is existential) ---------- *)
Lemma ga_per_unfold : forall i R a a',
    per_univ_elem i R a a' <-> per_univ_elem_core i (fun j _ A B => exists R, per_univ_elem j R A B) R a a'.
Proof. intros. rewrite per_univ_elem_equation_1. reflexivity. Qed.

Lemma ga_per_ind : forall i (Q : relation domain -> domain -> domain -> Prop),
    (forall j, j < i -> forall R, rel_equiv R (per_univ j) -> Q R (d_univ j) (d_univ j)) ->
    (forall R, rel_equiv R per_nat -> Q R d_nat d_nat) ->
    (forall a a' ρ ρ' B B' in_rel out_rel R,
        per_univ_elem i in_rel a a' -> Q in_rel a a' ->
        (forall c c', in_rel c c' -> exists b b', {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\
           per_univ_elem i (out_rel c c') b b' /\ Q (out_rel c c') b b') ->
        rel_equiv R (per_func in_rel out_rel) -> Q R (d_pi a ρ B) (d_pi a' ρ' B')) ->
    (forall a a' ρ ρ' B B' in_rel out_rel R,
        per_univ_elem i in_rel a a' -> Q in_rel a a' ->
        (forall c c', in_rel c c' -> exists b b', {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\
           per_univ_elem i (out_rel c c') b b' /\ Q (out_rel c c') b b') ->
        rel_equiv R (per_sigma in_rel out_rel) -> Q R (d_sigma a ρ B) (d_sigma a' ρ' B')) ->
    (forall a a' m1 m1' m2 m2' in_rel R,
        per_univ_elem i in_rel a a' -> Q in_rel a a' -> in_rel m1 m1' -> in_rel m2 m2' ->
        rel_equiv R (per_eq in_rel m1 m2) -> Q R (d_eq a m1 m2) (d_eq a' m1' m2')) ->
    (forall a a' b b' R, per_bot b b' -> rel_equiv R per_ne -> Q R (d_neut a b) (d_neut a' b')) ->
    forall R a a', per_univ_elem i R a a' -> Q R a a'.
Proof.
  intros i Q c1 c2 c3 c4 c5 c6.
  assert (Hc : forall R a a', per_univ_elem_core i (fun j _ A B => exists R, per_univ_elem j R A B) R a a' -> Q R a a').
  { refine (fix IH R a a' (H : per_univ_elem_core i (fun j _ A B => exists R, per_univ_elem j R A B) R a a') {struct H} : Q R a a' := _).
    destruct H as [ j Hj R He | R He
                  | a a' ρ ρ' B B' in_rel out_rel R Hd Hf He
                  | a a' ρ ρ' B B' in_rel out_rel R Hd Hf He
                  | a a' m1 m1' m2 m2' in_rel R Hd H1 H2 He
                  | a a' b b' R Hb He ].
    - exact (c1 j Hj R He).
    - exact (c2 R He).
    - refine (c3 a a' ρ ρ' B B' in_rel out_rel R (proj2 (ga_per_unfold _ _ _ _) Hd) (IH _ _ _ Hd) _ He).
      intros c c' Hc. destruct (Hf c c' Hc) as (b&b'&e1&e2&D).
      exists b, b'. refine (conj e1 (conj e2 (conj (proj2 (ga_per_unfold _ _ _ _) D) (IH _ _ _ D)))).
    - refine (c4 a a' ρ ρ' B B' in_rel out_rel R (proj2 (ga_per_unfold _ _ _ _) Hd) (IH _ _ _ Hd) _ He).
      intros c c' Hc. destruct (Hf c c' Hc) as (b&b'&e1&e2&D).
      exists b, b'. refine (conj e1 (conj e2 (conj (proj2 (ga_per_unfold _ _ _ _) D) (IH _ _ _ D)))).
    - exact (c5 a a' m1 m1' m2 m2' in_rel R (proj2 (ga_per_unfold _ _ _ _) Hd) (IH _ _ _ Hd) H1 H2 He).
    - exact (c6 a a' b b' R Hb He). }
  intros R a a' H. apply Hc. apply ga_per_unfold. exact H.
Qed.

(* ---------- existence ---------- *)
Lemma ga_family : forall i IR ρ B,
    (forall c b, IR c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> exists R0 P0 El0, glu_univ_elem i R0 P0 El0 b) ->
    exists (OR : domain -> relation domain) (OP : domain -> typ_pred) (OEl : domain -> glu_exp_pred),
      forall c b, IR c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> glu_univ_elem i (OR c) (OP c) (OEl c) b.
Proof.
  intros i IR ρ B Hex.
  exists (fun c r r' => exists b R' P' El', {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ glu_univ_elem i R' P' El' b /\ R' r r'),
         (fun c Δ T => exists b R' P' El', {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ glu_univ_elem i R' P' El' b /\ P' Δ T),
         (fun c Δ M T m => exists b R' P' El', {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ glu_univ_elem i R' P' El' b /\ El' Δ M T m).
  intros c b Hc Hb. destruct (Hex c b Hc Hb) as (R0&P0&El0&Hg).
  eapply glu_univ_elem_morphism; [exact Hg| | |].
  - intros r r'. split; intros H.
    + exists b, R0, P0, El0. auto.
    + destruct H as (b'&R'&P'&El'&e&Hg'&H). rewrite (eval_exp_det _ _ _ _ Hb e) in Hg.
      destruct (ga_unique_same _ _ _ _ _ _ _ _ Hg Hg') as (h&_). apply h. exact H.
  - intros Δ T. split; intros H.
    + exists b, R0, P0, El0. auto.
    + destruct H as (b'&R'&P'&El'&e&Hg'&H). rewrite (eval_exp_det _ _ _ _ Hb e) in Hg.
      destruct (ga_unique_same _ _ _ _ _ _ _ _ Hg Hg') as (_&h&_). apply h. exact H.
  - intros Δ M T m. split; intros H.
    + exists b, R0, P0, El0. auto.
    + destruct H as (b'&R'&P'&El'&e&Hg'&H). rewrite (eval_exp_det _ _ _ _ Hb e) in Hg.
      destruct (ga_unique_same _ _ _ _ _ _ _ _ Hg Hg') as (_&_&h). apply h. exact H.
Qed.

Lemma ga_exists_aux : forall i R a a', per_univ_elem i R a a' -> a = a' ->
    exists P El, glu_univ_elem i R P El a.
Proof.
  intros i R a a' H Heq.
  refine (ga_per_ind i (fun R a a' => a = a' -> per_univ_elem i R a a' -> exists P El, glu_univ_elem i R P El a)
            _ _ _ _ _ _ R a a' H Heq H); clear R a a' H Heq.
  - intros j Hj R HR _ _. eexists _, _. eapply glu_univ_elem_univ_intro; [exact Hj|exact HR|apply ga_pe_refl|apply ga_ee_refl].
  - intros R HR _ _. eexists _, _. eapply glu_univ_elem_nat_intro; [exact HR|apply ga_pe_refl|apply ga_ee_refl].
  - intros a a' ρ ρ' B B' in_rel out_rel R Hd IHd Hf He Heq Hper.
    injection Heq as <- <- <-.
    destruct (IHd eq_refl Hd) as (IP&IEl&Hg).
    assert (Hfam : forall c b, in_rel c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> exists R0 P0 El0, glu_univ_elem i R0 P0 El0 b).
    { intros c b Hc Hb. destruct (Hf c c Hc) as (b1&b2&e1&e2&D&IH).
      pose proof (eval_exp_det _ _ _ _ e1 e2) as <-.
      destruct (IH eq_refl D) as (P0&El0&Hg0).
      pose proof (eval_exp_det _ _ _ _ Hb e1) as ->. eauto. }
    destruct (ga_family i in_rel ρ B Hfam) as (OR&OP&OEl&Hfam').
    eexists _, _. eapply ga_pi_raw_intro; [exact Hper|exact Hg| | exact Hfam' | apply ga_pe_refl | apply ga_ee_refl].
    intros c Hc. destruct (Hf c c Hc) as (b1&b2&e1&_). eauto.
  - intros a a' ρ ρ' B B' in_rel out_rel R Hd IHd Hf He Heq Hper.
    injection Heq as <- <- <-.
    destruct (IHd eq_refl Hd) as (IP&IEl&Hg).
    assert (Hfam : forall c b, in_rel c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> exists R0 P0 El0, glu_univ_elem i R0 P0 El0 b).
    { intros c b Hc Hb. destruct (Hf c c Hc) as (b1&b2&e1&e2&D&IH).
      pose proof (eval_exp_det _ _ _ _ e1 e2) as <-.
      destruct (IH eq_refl D) as (P0&El0&Hg0).
      pose proof (eval_exp_det _ _ _ _ Hb e1) as ->. eauto. }
    destruct (ga_family i in_rel ρ B Hfam) as (OR&OP&OEl&Hfam').
    eexists _, _. eapply ga_sigma_raw_intro; [exact Hper|exact Hg| | exact Hfam' | apply ga_pe_refl | apply ga_ee_refl].
    intros c Hc. destruct (Hf c c Hc) as (b1&b2&e1&_). eauto.
  - intros a a' m1 m1' m2 m2' in_rel R Hd IHd H1 H2 He Heq Hper.
    injection Heq as <- <- <-.
    destruct (IHd eq_refl Hd) as (IP&IEl&Hg).
    eexists _, _. eapply glu_univ_elem_eq_intro; [exact Hper|exact Hg|apply ga_pe_refl|apply ga_ee_refl].
  - intros a a' b b' R Hb He Heq Hper.
    injection Heq as <- <-.
    eexists _, _. eapply glu_univ_elem_neut_intro; [exact Hb|exact He|apply ga_pe_refl|apply ga_ee_refl].
Qed.

Lemma glu_univ_elem_exists : forall i R a, per_univ_elem i R a a -> exists P El, glu_univ_elem i R P El a.
Proof. intros. eapply ga_exists_aux; [eassumption|reflexivity]. Qed.

Lemma ga_fam_exists : forall i a ρ B IR IP IEl in_rel a' ρ' B',
    glu_univ_elem i IR IP IEl a -> d_pi a ρ B = d_pi a' ρ' B' \/ d_sigma a ρ B = d_sigma a' ρ' B' ->
    per_univ_elem i in_rel a a' ->
    (forall c c', in_rel c c' -> exists b b' R', {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\ per_univ_elem i R' b b') ->
    (forall c, IR c c -> exists b, {{ ⟦ B ⟧ ρ ↦ c ↘ b }}) /\
    (forall c b, IR c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> exists R0 P0 El0, glu_univ_elem i R0 P0 El0 b).
Proof.
  intros * Hg Heq Hd Hf.
  assert (a' = a /\ ρ' = ρ /\ B' = B) as (->&->&->).
  { destruct Heq as [Heq|Heq]; injection Heq as <- <- <-; auto. }
  assert (hIR : rel_equiv IR in_rel) by (eapply per_univ_elem_right_irrel; [eapply glu_univ_elem_per; exact Hg | exact Hd]).
  split.
  - intros c Hc. destruct (Hf c c (proj1 (hIR c c) Hc)) as (b&_&_&e&_). eauto.
  - intros c b Hc Hb. destruct (Hf c c (proj1 (hIR c c) Hc)) as (b1&b2&R'&e1&e2&D).
    pose proof (eval_exp_det _ _ _ _ Hb e1) as ->. pose proof (eval_exp_det _ _ _ _ e1 e2) as <-.
    destruct (glu_univ_elem_exists _ _ _ (per_univ_elem_refl_l _ _ _ _ D)) as (P0&El0&?). eauto.
Qed.

Lemma glu_univ_elem_pi_intro : forall i R a ρ B IR IP IEl,
    per_univ_elem i R (d_pi a ρ B) (d_pi a ρ B) -> glu_univ_elem i IR IP IEl a ->
    exists P El OR OP OEl,
      (forall c, IR c c -> exists b, {{ ⟦ B ⟧ ρ ↦ c ↘ b }}) /\
      (forall c b, IR c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> glu_univ_elem i (OR c) (OP c) (OEl c) b) /\
      glu_univ_elem i R P El (d_pi a ρ B) /\
      typ_pred_equiv P (pi_glu_typ_pred IP IEl OP) /\ exp_pred_equiv El (pi_glu_exp_pred R IP IEl OP OEl).
Proof.
  intros * Hper Hg.
  destruct (per_univ_elem_pi_inv _ _ _ _ _ _ Hper) as (a'&ρ'&B'&in_rel&Heq&Hd&Hf&_).
  destruct (ga_fam_exists i a ρ B IR IP IEl in_rel a' ρ' B' Hg (or_introl Heq) Hd Hf) as (H1&H2).
  destruct (ga_family i IR ρ B H2) as (OR&OP&OEl&Hfam).
  exists (pi_glu_typ_pred IP IEl OP), (pi_glu_exp_pred R IP IEl OP OEl), OR, OP, OEl.
  refine (conj H1 (conj Hfam (conj _ (conj (ga_pe_refl _) (ga_ee_refl _))))).
  eapply ga_pi_raw_intro; [exact Hper|exact Hg|exact H1|exact Hfam|apply ga_pe_refl|apply ga_ee_refl].
Qed.

Lemma glu_univ_elem_sigma_intro : forall i R a ρ B IR IP IEl,
    per_univ_elem i R (d_sigma a ρ B) (d_sigma a ρ B) -> glu_univ_elem i IR IP IEl a ->
    exists P El OR OP OEl,
      (forall c, IR c c -> exists b, {{ ⟦ B ⟧ ρ ↦ c ↘ b }}) /\
      (forall c b, IR c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> glu_univ_elem i (OR c) (OP c) (OEl c) b) /\
      glu_univ_elem i R P El (d_sigma a ρ B) /\
      typ_pred_equiv P (sigma_glu_typ_pred IP IEl OP) /\ exp_pred_equiv El (sigma_glu_exp_pred R IP IEl OP OEl).
Proof.
  intros * Hper Hg.
  destruct (per_univ_elem_sigma_inv _ _ _ _ _ _ Hper) as (a'&ρ'&B'&in_rel&Heq&Hd&Hf&_).
  destruct (ga_fam_exists i a ρ B IR IP IEl in_rel a' ρ' B' Hg (or_intror Heq) Hd Hf) as (H1&H2).
  destruct (ga_family i IR ρ B H2) as (OR&OP&OEl&Hfam).
  exists (sigma_glu_typ_pred IP IEl OP), (sigma_glu_exp_pred R IP IEl OP OEl), OR, OP, OEl.
  refine (conj H1 (conj Hfam (conj _ (conj (ga_pe_refl _) (ga_ee_refl _))))).
  eapply ga_sigma_raw_intro; [exact Hper|exact Hg|exact H1|exact Hfam|apply ga_pe_refl|apply ga_ee_refl].
Qed.


(* ======== GlueCoreB2.v ======== *)
From Stdlib Require Import Lia List Relations.Relation_Definitions Arith.Wf_nat.
Generalizable All Variables.

(* ===================== induction principle on glue derivations ===================== *)

Section ga_ind.
Variable i : nat.
Variable Q : relation domain -> typ_pred -> glu_exp_pred -> domain -> Prop.
Hypothesis Hu : forall j (H : j < i) R P El,
    rel_equiv R (per_univ j) -> typ_pred_equiv P (univ_glu_typ_pred j) ->
    exp_pred_equiv El (univ_glu_exp_pred j R (glu_univ_elem j)) -> Q R P El (d_univ j).
Hypothesis Hn : forall R P El,
    rel_equiv R per_nat -> typ_pred_equiv P nat_glu_typ_pred -> exp_pred_equiv El (nat_glu_exp_pred R) ->
    Q R P El d_nat.
Hypothesis Hpi : forall a ρ B R P El IR IP IEl (OR : domain -> relation domain) (OP : domain -> typ_pred) (OEl : domain -> glu_exp_pred),
    per_univ_elem i R (d_pi a ρ B) (d_pi a ρ B) ->
    glu_univ_elem i IR IP IEl a -> Q IR IP IEl a ->
    (forall c, IR c c -> exists b, {{ ⟦ B ⟧ ρ ↦ c ↘ b }}) ->
    (forall c b, IR c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> glu_univ_elem i (OR c) (OP c) (OEl c) b /\ Q (OR c) (OP c) (OEl c) b) ->
    typ_pred_equiv P (pi_glu_typ_pred IP IEl OP) ->
    exp_pred_equiv El (pi_glu_exp_pred R IP IEl OP OEl) -> Q R P El (d_pi a ρ B).
Hypothesis Hsi : forall a ρ B R P El IR IP IEl (OR : domain -> relation domain) (OP : domain -> typ_pred) (OEl : domain -> glu_exp_pred),
    per_univ_elem i R (d_sigma a ρ B) (d_sigma a ρ B) ->
    glu_univ_elem i IR IP IEl a -> Q IR IP IEl a ->
    (forall c, IR c c -> exists b, {{ ⟦ B ⟧ ρ ↦ c ↘ b }}) ->
    (forall c b, IR c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> glu_univ_elem i (OR c) (OP c) (OEl c) b /\ Q (OR c) (OP c) (OEl c) b) ->
    typ_pred_equiv P (sigma_glu_typ_pred IP IEl OP) ->
    exp_pred_equiv El (sigma_glu_exp_pred R IP IEl OP OEl) -> Q R P El (d_sigma a ρ B).
Hypothesis He : forall a m1 m2 R P El IR IP IEl,
    per_univ_elem i R (d_eq a m1 m2) (d_eq a m1 m2) ->
    glu_univ_elem i IR IP IEl a -> Q IR IP IEl a ->
    typ_pred_equiv P (eq_glu_typ_pred IP IEl m1 m2) ->
    exp_pred_equiv El (eq_glu_exp_pred R IP IEl m1 m2) -> Q R P El (d_eq a m1 m2).
Hypothesis Hne : forall a b R P El,
    per_bot b b -> rel_equiv R per_ne -> typ_pred_equiv P (ne_glu_typ_pred b) ->
    exp_pred_equiv El (ne_glu_exp_pred b R) -> Q R P El (d_neut a b).

Lemma ga_glu_ind_b2 : forall R P El a, glu_univ_elem i R P El a -> Q R P El a.
Proof.
  intros R P El a H. apply ga_glu_unfold in H.
  induction H as [j Hj R P El h1 h2 h3 | R P El h1 h2 h3
    | a ρ B R P El IR IP IEl OR OP OEl h1 h2 IH2 h3 h4 IH4 h5 h6
    | a ρ B R P El IR IP IEl OR OP OEl h1 h2 IH2 h3 h4 IH4 h5 h6
    | a m1 m2 R P El IR IP IEl h1 h2 IH2 h3 h4 | a b R P El h1 h2 h3 h4].
  - eapply Hu; eauto.
  - eapply Hn; eauto.
  - eapply Hpi; [exact h1 | apply ga_glu_unfold; exact h2 | exact IH2 | exact h3
      | intros c b hc hev; split; [apply ga_glu_unfold; exact (h4 c b hc hev) | exact (IH4 c b hc hev)]
      | exact h5 | exact h6].
  - eapply Hsi; [exact h1 | apply ga_glu_unfold; exact h2 | exact IH2 | exact h3
      | intros c b hc hev; split; [apply ga_glu_unfold; exact (h4 c b hc hev) | exact (IH4 c b hc hev)]
      | exact h5 | exact h6].
  - eapply He; [exact h1 | apply ga_glu_unfold; exact h2 | exact IH2 | exact h3 | exact h4].
  - eapply Hne; eauto.
Qed.
End ga_ind.

(* ===================== small algebra ===================== *)
Lemma ga_tpe_sym : forall P P', typ_pred_equiv P P' -> typ_pred_equiv P' P.
Proof. intros P P' H Δ A. symmetry. apply H. Qed.
Lemma ga_tpe_trans : forall P P' P'', typ_pred_equiv P P' -> typ_pred_equiv P' P'' -> typ_pred_equiv P P''.
Proof. intros P P' P'' H1 H2 Δ A. rewrite (H1 Δ A). apply H2. Qed.
Lemma ga_epe_sym : forall E E', exp_pred_equiv E E' -> exp_pred_equiv E' E.
Proof. intros E E' H Δ M A m. symmetry. apply H. Qed.
Lemma ga_epe_trans : forall E E' E'', exp_pred_equiv E E' -> exp_pred_equiv E' E'' -> exp_pred_equiv E E''.
Proof. intros E E' E'' H1 H2 Δ M A m. rewrite (H1 Δ M A m). apply H2. Qed.
Lemma ga_re_sym : forall R R', rel_equiv R R' -> rel_equiv R' R.
Proof. intros R R' H m m'. symmetry. apply H. Qed.
Lemma ga_re_trans : forall R R' R'', rel_equiv R R' -> rel_equiv R' R'' -> rel_equiv R R''.
Proof. intros R R' R'' H1 H2 m m'. rewrite (H1 m m'). apply H2. Qed.

Lemma ga_R_refl_r : forall i R a a' m m', per_univ_elem i R a a' -> R m m' -> R m' m'.
Proof. intros i R a a' m m' h hR. eapply per_elem_trans; [exact h | eapply per_elem_sym; eauto | exact hR]. Qed.

(* element PER of a glue derivation is the PER of any PER-derivation *)
Lemma ga_irrel1 : forall i j R P El R0 a a', glu_univ_elem i R P El a -> per_univ_elem j R0 a a' -> rel_equiv R R0.
Proof. intros. eapply per_univ_elem_right_irrel; [eapply glu_univ_elem_per; eauto | eauto]. Qed.
Lemma ga_irrel2 : forall j k R0 R2 P' El' a a', glu_univ_elem k R2 P' El' a' -> per_univ_elem j R0 a a' -> rel_equiv R0 R2.
Proof. intros. eapply per_univ_elem_left_irrel; [eauto | eapply glu_univ_elem_per; eauto]. Qed.

Lemma ga_ne_clause_per : forall c c' Δ M A, per_bot c c' -> glu_ne_clause Δ M A c -> glu_ne_clause Δ M A c'.
Proof.
  intros c c' Δ M A hb h Δ' τ hτ.
  destruct (h Δ' τ hτ) as (L & hL & hE).
  destruct (hb (length Δ')) as (L0 & h1 & h2).
  pose proof (read_ne_det _ _ _ _ hL h1). subst. eauto.
Qed.

Lemma ga_ne_typ_per : forall b b' Δ A, per_bot b b' -> ne_glu_typ_pred b Δ A -> ne_glu_typ_pred b' Δ A.
Proof.
  intros b b' Δ A hb (k & hA & h). exists k; split; [exact hA|].
  intros Δ' τ hτ. destruct (h Δ' τ hτ) as (L & hL & hE).
  destruct (hb (length Δ')) as (L0 & h1 & h2).
  pose proof (read_ne_det _ _ _ _ hL h1). subst. eauto.
Qed.

Lemma ga_ne_el_imp : forall b b' R R2 Δ M A m, per_bot b b' -> (R m m -> R2 m m) ->
  ne_glu_exp_pred b R Δ M A m -> ne_glu_exp_pred b' R2 Δ M A m.
Proof. intros b b' R R2 Δ M A m hb hR (h1 & h2 & h3 & h4). exact (conj h1 (conj (hR h2) (conj (ga_ne_typ_per _ _ _ _ hb h3) h4))). Qed.

Lemma ga_glu_nat_per : forall Δ M m, glu_nat Δ M m -> forall m', per_nat m m' -> glu_nat Δ M m'.
Proof.
  intros Δ M m H. induction H; intros mm hp; inversion hp; subst.
  - apply glu_nat_zero; auto.
  - eapply glu_nat_succ; eauto.
  - apply glu_nat_neut; [assumption | eapply ga_ne_clause_per; eauto].
Qed.

(* ===================== Pi / Sigma data equivalence ===================== *)
Definition ga_sub_hyp (IR : relation domain) (OP OP' : domain -> typ_pred) (OEl OEl' : domain -> glu_exp_pred) : Prop :=
  forall c, IR c c -> (forall Δ A, OP c Δ A -> OP' c Δ A) /\ (forall Δ M A m, OEl c Δ M A m -> OEl' c Δ M A m).

Lemma ga_psd_imp : forall IR IP IEl OP IP' IEl' OP' OEl OEl' F k A1 B1 Δ A,
  (forall Δ A, IP Δ A -> IP' Δ A) -> exp_pred_equiv IEl IEl' -> (forall Δ N A c, IEl Δ N A c -> IR c c) ->
  ga_sub_hyp IR OP OP' OEl OEl' ->
  pi_sigma_data IP IEl OP F k A1 B1 Δ A -> pi_sigma_data IP' IEl' OP' F k A1 B1 Δ A.
Proof.
  intros IR IP IEl OP IP' IEl' OP' OEl OEl' F k A1 B1 Δ A hP hE hIR hO (h1 & h2 & h3 & h4).
  refine (conj h1 (conj h2 (conj h3 _))).
  intros Δ' τ hτ. destruct (h4 Δ' τ hτ) as [hp ho]. split; [apply hP; exact hp|].
  intros N c hN. apply (hE Δ' N _ c) in hN as hN0.
  apply (proj1 (hO c (hIR _ _ _ _ hN0))). apply ho. exact hN0.
Qed.

Lemma ga_pi_el_imp : forall IR IP IEl OP OEl IP' IEl' OP' OEl' R R2 Δ M A m,
  (forall Δ A, IP Δ A -> IP' Δ A) -> exp_pred_equiv IEl IEl' -> (forall Δ N A c, IEl Δ N A c -> IR c c) ->
  ga_sub_hyp IR OP OP' OEl OEl' -> (R m m -> R2 m m) ->
  pi_glu_exp_pred R IP IEl OP OEl Δ M A m -> pi_glu_exp_pred R2 IP' IEl' OP' OEl' Δ M A m.
Proof.
  intros IR IP IEl OP OEl IP' IEl' OP' OEl' R R2 Δ M A m hP hE hIR hO hR (h1 & h2 & k & A1 & B1 & hd & hf).
  refine (conj h1 (conj (hR h2) (ex_intro _ k (ex_intro _ A1 (ex_intro _ B1 (conj _ _)))))).
  - eapply ga_psd_imp; eauto.
  - intros Δ' τ N c hτ hN. apply (hE Δ' N _ c) in hN as hN0.
    destruct (hf Δ' τ N c hτ hN0) as (r & ha & ho).
    exists r; split; [exact ha|]. apply (proj2 (hO c (hIR _ _ _ _ hN0))). exact ho.
Qed.

Lemma ga_sigma_el_imp : forall IR IP IEl OP OEl IP' IEl' OP' OEl' R R2 Δ M A m,
  (forall Δ A, IP Δ A -> IP' Δ A) -> exp_pred_equiv IEl IEl' -> (forall Δ N A c, IEl Δ N A c -> IR c c) ->
  ga_sub_hyp IR OP OP' OEl OEl' -> (R m m -> R2 m m) ->
  sigma_glu_exp_pred R IP IEl OP OEl Δ M A m -> sigma_glu_exp_pred R2 IP' IEl' OP' OEl' Δ M A m.
Proof.
  intros IR IP IEl OP OEl IP' IEl' OP' OEl' R R2 Δ M A m hP hE hIR hO hR (h1 & h2 & k & A1 & B1 & hd & m1 & m2 & p1 & p2 & hI & hOe).
  refine (conj h1 (conj (hR h2) (ex_intro _ k (ex_intro _ A1 (ex_intro _ B1 (conj _ (ex_intro _ m1 (ex_intro _ m2 (conj p1 (conj p2 (conj _ _)))))))))) ).
  - eapply ga_psd_imp; eauto.
  - apply hE; exact hI.
  - apply (proj2 (hO m1 (hIR _ _ _ _ hI))). exact hOe.
Qed.

Lemma ga_dep_equiv : forall i i' IR IP IEl a IR' IP' IEl' a' (OP OP' : domain -> typ_pred) (OEl OEl' : domain -> glu_exp_pred),
  glu_univ_elem i IR IP IEl a -> glu_univ_elem i' IR' IP' IEl' a' -> rel_equiv IR IR' ->
  typ_pred_equiv IP IP' -> exp_pred_equiv IEl IEl' ->
  (forall c, IR c c -> typ_pred_equiv (OP c) (OP' c) /\ exp_pred_equiv (OEl c) (OEl' c)) ->
  typ_pred_equiv (pi_glu_typ_pred IP IEl OP) (pi_glu_typ_pred IP' IEl' OP') /\
  typ_pred_equiv (sigma_glu_typ_pred IP IEl OP) (sigma_glu_typ_pred IP' IEl' OP') /\
  (forall R R2, rel_equiv R R2 -> exp_pred_equiv (pi_glu_exp_pred R IP IEl OP OEl) (pi_glu_exp_pred R2 IP' IEl' OP' OEl')) /\
  (forall R R2, rel_equiv R R2 -> exp_pred_equiv (sigma_glu_exp_pred R IP IEl OP OEl) (sigma_glu_exp_pred R2 IP' IEl' OP' OEl')).
Proof.
  intros i i' IR IP IEl a IR' IP' IEl' a' OP OP' OEl OEl' hg hg' hIR hIP hIE hO.
  assert (e1 : forall Δ N A c, IEl Δ N A c -> IR c c) by (intros; eapply glu_univ_elem_elem_per; eauto).
  assert (e2 : forall Δ N A c, IEl' Δ N A c -> IR' c c) by (intros; eapply glu_univ_elem_elem_per; eauto).
  assert (fw : ga_sub_hyp IR OP OP' OEl OEl').
  { intros c hc. destruct (hO c hc) as [h1 h2]. split; [intros Δ A; apply h1 | intros Δ M A m; apply h2]. }
  assert (bw : ga_sub_hyp IR' OP' OP OEl' OEl).
  { intros c hc. destruct (hO c (proj2 (hIR c c) hc)) as [h1 h2]. split; [intros Δ A; apply h1 | intros Δ M A m; apply h2]. }
  assert (hP1 : forall Δ A, IP Δ A -> IP' Δ A) by (intros Δ A; apply hIP).
  assert (hP2 : forall Δ A, IP' Δ A -> IP Δ A) by (intros Δ A; apply hIP).
  pose proof (ga_epe_sym _ _ hIE) as hIE'.
  split; [|split; [|split]].
  - intros Δ A; split; intros (k & A1 & B1 & hd); exists k, A1, B1.
    + eapply ga_psd_imp; [exact hP1 | exact hIE | exact e1 | exact fw | exact hd].
    + eapply ga_psd_imp; [exact hP2 | exact hIE' | exact e2 | exact bw | exact hd].
  - intros Δ A; split; intros (k & A1 & B1 & hd); exists k, A1, B1.
    + eapply ga_psd_imp; [exact hP1 | exact hIE | exact e1 | exact fw | exact hd].
    + eapply ga_psd_imp; [exact hP2 | exact hIE' | exact e2 | exact bw | exact hd].
  - intros R R2 hRR Δ M A m; split; intro h.
    + eapply ga_pi_el_imp; [exact hP1 | exact hIE | exact e1 | exact fw | apply hRR | exact h].
    + eapply ga_pi_el_imp; [exact hP2 | exact hIE' | exact e2 | exact bw | apply hRR | exact h].
  - intros R R2 hRR Δ M A m; split; intro h.
    + eapply ga_sigma_el_imp; [exact hP1 | exact hIE | exact e1 | exact fw | apply hRR | exact h].
    + eapply ga_sigma_el_imp; [exact hP2 | exact hIE' | exact e2 | exact bw | apply hRR | exact h].
Qed.

(* ===================== Eq equivalence ===================== *)
Definition ga_QA (R : relation domain) (El : glu_exp_pred) : Prop :=
  forall Δ M A m m', R m m' -> El Δ M A m -> El Δ M A m'.
Definition ga_QB (i : nat) (P : typ_pred) (El : glu_exp_pred) (a : domain) : Prop :=
  forall R0 a', per_univ_elem i R0 a a' -> forall R2 P' El', glu_univ_elem i R2 P' El' a' ->
    typ_pred_equiv P P' /\ exp_pred_equiv El El'.

Lemma ga_eq_equiv : forall i IR IP IEl a IP' IEl' m1 m2 m1' m2' R R2,
  glu_univ_elem i IR IP IEl a -> ga_QA IR IEl -> IR m1 m1' -> IR m2 m2' ->
  typ_pred_equiv IP IP' -> exp_pred_equiv IEl IEl' -> rel_equiv R R2 ->
  typ_pred_equiv (eq_glu_typ_pred IP IEl m1 m2) (eq_glu_typ_pred IP' IEl' m1' m2') /\
  exp_pred_equiv (eq_glu_exp_pred R IP IEl m1 m2) (eq_glu_exp_pred R2 IP' IEl' m1' m2').
Proof.
  intros i IR IP IEl a IP' IEl' m1 m2 m1' m2' R R2 hg hQA h1 h2 hP hE hR.
  assert (hper := glu_univ_elem_per _ _ _ _ _ hg).
  assert (hm : forall m m', IR m m' -> forall Δ M A, IEl Δ M A m <-> IEl' Δ M A m').
  { intros m m' hmm Δ M A. split; intro h.
    - apply hE. eapply hQA; eauto.
    - apply hE in h. eapply hQA; [eapply per_elem_sym; eauto | exact h]. }
  assert (hd : forall k A1 M1 M2 Δ A, eq_data IP IEl m1 m2 k A1 M1 M2 Δ A <-> eq_data IP' IEl' m1' m2' k A1 M1 M2 Δ A).
  { intros. unfold eq_data. split; intros (a1 & a2 & a3 & a4 & a5 & a6 & a7);
      refine (conj a1 (conj a2 (conj a3 (conj a4 (conj _ (conj _ _)))))).
    - apply hP; exact a5.
    - apply (hm _ _ h1); exact a6.
    - apply (hm _ _ h2); exact a7.
    - apply hP; exact a5.
    - apply (hm _ _ h1); exact a6.
    - apply (hm _ _ h2); exact a7. }
  assert (hge : forall Δ M A A1 m, glu_eq_elem IEl Δ M A A1 m <-> glu_eq_elem IEl' Δ M A A1 m).
  { intros. unfold glu_eq_elem. split; intros [(N & n & e & hN & hc) | h].
    - left; exists N, n; refine (conj e (conj _ hc)); apply hE; exact hN.
    - right; exact h.
    - left; exists N, n; refine (conj e (conj _ hc)); apply hE; exact hN.
    - right; exact h. }
  split.
  - intros Δ A. split; intros (k & A1 & M1 & M2 & h); exists k, A1, M1, M2; apply hd; exact h.
  - intros Δ M A m. split; intros (a1 & a2 & k & A1 & M1 & M2 & h & hg2); refine (conj a1 (conj _ (ex_intro _ k (ex_intro _ A1 (ex_intro _ M1 (ex_intro _ M2 (conj _ _))))))).
    + apply hR; exact a2.
    + apply hd; exact h.
    + apply hge; exact hg2.
    + apply hR; exact a2.
    + apply hd; exact h.
    + apply hge; exact hg2.
Qed.

(* ===================== the cases ===================== *)
Definition ga_B (i : nat) : Prop := forall R a a', per_univ_elem i R a a' ->
  forall R1 P El, glu_univ_elem i R1 P El a -> forall R2 P' El', glu_univ_elem i R2 P' El' a' ->
  typ_pred_equiv P P' /\ exp_pred_equiv El El'.
Definition ga_Q (i : nat) (R : relation domain) (P : typ_pred) (El : glu_exp_pred) (a : domain) : Prop :=
  glu_univ_elem i R P El a -> ga_QA R El /\ ga_QB i P El a.

Lemma ga_case_univ : forall i, (forall j, j < i -> ga_B j) -> forall j (Hj : j < i) R P El,
  rel_equiv R (per_univ j) -> typ_pred_equiv P (univ_glu_typ_pred j) ->
  exp_pred_equiv El (univ_glu_exp_pred j R (glu_univ_elem j)) -> ga_Q i R P El (d_univ j).
Proof.
  intros i IHB j Hj R P El hR hP hEl hglu. split.
  - intros Δ M A m m' hRm hE.
    apply hEl in hE. apply hEl.
    destruct hE as (hM & hRmm & hA & R' & P' & El' & hg & hP' & hesc).
    destruct (proj1 (hR _ _) hRm) as [R0 hper].
    assert (hper' := per_univ_elem_refl_r _ _ _ _ hper).
    destruct (glu_univ_elem_exists _ _ _ hper') as (P0 & El0 & hg0).
    destruct (IHB j Hj _ _ _ hper _ _ _ hg _ _ _ hg0) as [hPP _].
    refine (conj hM (conj _ (conj hA (ex_intro _ R0 (ex_intro _ P0 (ex_intro _ El0 (conj hg0 (conj _ _)))))))).
    + apply hR. exists R0. exact hper'.
    + apply hPP; exact hP'.
    + intros Δ' τ W hτ hW.
      destruct (proj1 (per_univ_elem_realize _ _ _ _ hper) (length Δ')) as (M0 & h1 & h2).
      pose proof (read_typ_det _ _ _ _ hW h2). subst W.
      apply hesc; auto.
  - intros R0 a' hper' R2 P' El' hglu'.
    destruct (per_univ_elem_univ_inv _ _ _ _ hper') as (-> & _ & hR0).
    destruct (glu_univ_elem_univ_inv _ _ _ _ _ hglu') as (_ & hR2 & hP2 & hEl2).
    assert (hRR : rel_equiv R R2) by (eapply ga_re_trans; [exact hR | apply ga_re_sym; exact hR2]).
    split.
    + exact (ga_tpe_trans _ _ _ hP (ga_tpe_sym _ _ hP2)).
    + eapply ga_epe_trans; [exact hEl | eapply ga_epe_trans; [|exact (ga_epe_sym _ _ hEl2)]].
      intros Δ M A m. unfold univ_glu_exp_pred. split; intros (h1 & h2 & h3 & h4);
        refine (conj h1 (conj _ (conj h3 h4))); apply hRR; exact h2.
Qed.

Lemma ga_case_nat : forall i R P El,
  rel_equiv R per_nat -> typ_pred_equiv P nat_glu_typ_pred ->
  exp_pred_equiv El (nat_glu_exp_pred R) -> ga_Q i R P El d_nat.
Proof.
  intros i R P El hR hP hEl hglu.
  assert (hper := glu_univ_elem_per _ _ _ _ _ hglu). split.
  - intros Δ M A m m' hRm hE. apply hEl in hE. apply hEl.
    destruct hE as (hM & hRmm & hA & hn).
    refine (conj hM (conj (ga_R_refl_r _ _ _ _ _ _ hper hRm) (conj hA _))).
    eapply ga_glu_nat_per; [exact hn | apply hR; exact hRm].
  - intros R0 a' hper' R2 P' El' hglu'.
    destruct (per_univ_elem_nat_inv _ _ _ hper') as (-> & hR0).
    destruct (glu_univ_elem_nat_inv _ _ _ _ hglu') as (hR2 & hP2 & hEl2).
    assert (hRR : rel_equiv R R2) by (eapply ga_re_trans; [exact hR | apply ga_re_sym; exact hR2]).
    split.
    + exact (ga_tpe_trans _ _ _ hP (ga_tpe_sym _ _ hP2)).
    + eapply ga_epe_trans; [exact hEl | eapply ga_epe_trans; [|exact (ga_epe_sym _ _ hEl2)]].
      intros Δ M A m. unfold nat_glu_exp_pred. split; intros (h1 & h2 & h3 & h4);
        refine (conj h1 (conj _ (conj h3 h4))); apply hRR; exact h2.
Qed.

Lemma ga_case_neut : forall i a b R P El,
  per_bot b b -> rel_equiv R per_ne -> typ_pred_equiv P (ne_glu_typ_pred b) ->
  exp_pred_equiv El (ne_glu_exp_pred b R) -> ga_Q i R P El (d_neut a b).
Proof.
  intros i a b R P El hb hR hP hEl hglu.
  assert (hper := glu_univ_elem_per _ _ _ _ _ hglu). split.
  - intros Δ M A m m' hRm hE. apply hEl in hE. apply hEl.
    destruct hE as (hM & hRmm & hnt & a0 & c & e & hcl). subst m.
    apply hR in hRm. inversion hRm as [a1 a2 c1 c2 hb2]. subst.
    refine (conj hM (conj (ga_R_refl_r _ _ _ _ _ _ hper (proj2 (hR _ _) hRm)) (conj hnt _))).
    refine (ex_intro _ _ (ex_intro _ _ (conj eq_refl _))).
    eapply ga_ne_clause_per; eauto.
  - intros R0 a' hper' R2 P' El' hglu'.
    destruct (per_univ_elem_neut_inv _ _ _ _ _ hper') as (a1 & b' & -> & hbb & hR0).
    destruct (glu_univ_elem_neut_inv _ _ _ _ _ _ hglu') as (hb' & hR2 & hP2 & hEl2).
    assert (hRR : rel_equiv R R2).
    { eapply ga_re_trans; [exact hR | apply ga_re_sym; exact hR2]. }
    assert (hRR' : rel_equiv R2 R) by (apply ga_re_sym; exact hRR).
    split.
    + eapply ga_tpe_trans; [exact hP | eapply ga_tpe_trans; [|exact (ga_tpe_sym _ _ hP2)]].
      intros Δ A. split; apply ga_ne_typ_per; [exact hbb | apply per_bot_sym; exact hbb].
    + eapply ga_epe_trans; [exact hEl | eapply ga_epe_trans; [|exact (ga_epe_sym _ _ hEl2)]].
      intros Δ M A m. split; intro h.
      * eapply ga_ne_el_imp; [exact hbb | apply hRR | exact h].
      * eapply ga_ne_el_imp; [apply per_bot_sym; exact hbb | apply hRR' | exact h].
Qed.

Lemma ga_case_pi : forall i a ρ B R P El IR IP IEl (OR : domain -> relation domain) (OP : domain -> typ_pred) (OEl : domain -> glu_exp_pred),
  per_univ_elem i R (d_pi a ρ B) (d_pi a ρ B) ->
  glu_univ_elem i IR IP IEl a -> ga_Q i IR IP IEl a ->
  (forall c, IR c c -> exists b, {{ ⟦ B ⟧ ρ ↦ c ↘ b }}) ->
  (forall c b, IR c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> glu_univ_elem i (OR c) (OP c) (OEl c) b /\ ga_Q i (OR c) (OP c) (OEl c) b) ->
  typ_pred_equiv P (pi_glu_typ_pred IP IEl OP) -> exp_pred_equiv El (pi_glu_exp_pred R IP IEl OP OEl) ->
  ga_Q i R P El (d_pi a ρ B).
Proof.
  intros i a ρ B R P El IR IP IEl OR OP OEl hper hdom IHd hex hcod hP hEl hglu.
  destruct (IHd hdom) as [IHdA IHdB].
  destruct (per_univ_elem_pi_inv _ _ _ _ _ _ hper) as (a1 & ρ1 & Bq & in_rel & heq & hin & hfam & hR).
  injection heq as e1 e2 e3. subst.
  assert (hIRe : rel_equiv in_rel IR).
  { eapply per_univ_elem_right_irrel; [exact hin | eapply glu_univ_elem_per; exact hdom]. }
  split.
  - intros Δ M A m m' hRm hE. apply hEl in hE. apply hEl.
    destruct hE as (hM & hRmm & k & A1 & B1 & hd & hf).
    refine (conj hM (conj (ga_R_refl_r _ _ _ _ _ _ hper hRm) (ex_intro _ k (ex_intro _ A1 (ex_intro _ B1 (conj hd _)))))).
    intros Δ' τ N c hτ hN.
    destruct (hf Δ' τ N c hτ hN) as (r & happ & hOE).
    pose proof (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ hdom hN) as hcc.
    destruct (proj1 (hR m m') hRm c c (proj2 (hIRe c c) hcc)) as (r1 & r1' & happ1 & happ1' & hfr).
    destruct hfr as (b & b' & R' & hb & hb' & hpb & hR').
    pose proof (eval_app_det _ _ _ _ happ happ1). subst r1.
    destruct (hcod c b hcc hb) as (hgb & IHb).
    destruct (IHb hgb) as [IHbA IHbB].
    assert (hRO : rel_equiv R' (OR c)).
    { eapply per_univ_elem_right_irrel; [exact hpb | eapply glu_univ_elem_per; exact hgb]. }
    exists r1'; split; [exact happ1' |].
    eapply IHbA; [apply hRO; exact hR' | exact hOE].
  - intros R0 a' hper' R2 P' El' hglu'.
    destruct (per_univ_elem_pi_inv _ _ _ _ _ _ hper') as (a2 & ρ2 & B2 & in_rel' & heq' & hin' & hfam' & hR0).
    subst a'.
    destruct (glu_univ_elem_pi_inv _ _ _ _ _ _ _ hglu') as (IR' & IP' & IEl' & OR' & OP' & OEl' & hper2 & hdom' & hex' & hcod' & hP' & hEl').
    destruct (IHdB _ _ hin' _ _ _ hdom') as [hIP hIEl].
    assert (hIR1 : rel_equiv IR in_rel').
    { eapply per_univ_elem_right_irrel; [eapply glu_univ_elem_per; exact hdom | exact hin']. }
    assert (hIR2 : rel_equiv in_rel' IR').
    { eapply per_univ_elem_left_irrel; [exact hin' | eapply glu_univ_elem_per; exact hdom']. }
    assert (hIR : rel_equiv IR IR') by (eapply ga_re_trans; eauto).
    assert (hO : forall c, IR c c -> typ_pred_equiv (OP c) (OP' c) /\ exp_pred_equiv (OEl c) (OEl' c)).
    { intros c hc.
      destruct (hfam' c c (proj1 (hIR1 c c) hc)) as (b & b' & R' & hb & hb' & hpb).
      destruct (hcod c b hc hb) as (hgb & IHb).
      destruct (IHb hgb) as [_ IHbB].
      exact (IHbB R' b' hpb _ _ _ (hcod' c b' (proj1 (hIR c c) hc) hb')). }
    destruct (ga_dep_equiv _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdom hdom' hIR hIP hIEl hO) as (hT & _ & hE & _).
    assert (hRR : rel_equiv R R2).
    { eapply ga_re_trans; [eapply ga_irrel1; [exact hglu | exact hper'] | eapply ga_irrel2; [exact hglu' | exact hper']]. }
    split.
    + eapply ga_tpe_trans; [exact hP | eapply ga_tpe_trans; [exact hT | exact (ga_tpe_sym _ _ hP')]].
    + eapply ga_epe_trans; [exact hEl | eapply ga_epe_trans; [exact (hE _ _ hRR) | exact (ga_epe_sym _ _ hEl')]].
Qed.

Lemma ga_case_sigma : forall i a ρ B R P El IR IP IEl (OR : domain -> relation domain) (OP : domain -> typ_pred) (OEl : domain -> glu_exp_pred),
  per_univ_elem i R (d_sigma a ρ B) (d_sigma a ρ B) ->
  glu_univ_elem i IR IP IEl a -> ga_Q i IR IP IEl a ->
  (forall c, IR c c -> exists b, {{ ⟦ B ⟧ ρ ↦ c ↘ b }}) ->
  (forall c b, IR c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> glu_univ_elem i (OR c) (OP c) (OEl c) b /\ ga_Q i (OR c) (OP c) (OEl c) b) ->
  typ_pred_equiv P (sigma_glu_typ_pred IP IEl OP) -> exp_pred_equiv El (sigma_glu_exp_pred R IP IEl OP OEl) ->
  ga_Q i R P El (d_sigma a ρ B).
Proof.
  intros i a ρ B R P El IR IP IEl OR OP OEl hper hdom IHd hex hcod hP hEl hglu.
  destruct (IHd hdom) as [IHdA IHdB].
  assert (hperd := glu_univ_elem_per _ _ _ _ _ hdom).
  destruct (per_univ_elem_sigma_inv _ _ _ _ _ _ hper) as (a1 & ρ1 & Bq & in_rel & heq & hin & hfam & hR).
  injection heq as e1 e2 e3. subst.
  assert (hIRe : rel_equiv in_rel IR).
  { eapply per_univ_elem_right_irrel; [exact hin | exact hperd]. }
  split.
  - intros Δ M A m m' hRm hE. apply hEl in hE. apply hEl.
    destruct hE as (hM & hRmm & k & A1 & B1 & hd & m1 & m2 & p1 & p2 & hI & hOe).
    destruct (proj1 (hR m m') hRm) as (n1 & n1' & n2 & n2' & q1 & q1' & q2 & q2' & hin12 & hfr).
    destruct hfr as (b & b' & R' & hb & hb' & hpb & hR').
    assert (e1 : n1 = m1) by (eapply eval_fst_det; eauto). subst n1.
    assert (e2 : n2 = m2) by (eapply eval_snd_det; eauto). subst n2.
    pose proof (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ hdom hI) as hcc.
    assert (hIR12 : IR m1 n1') by (apply hIRe; exact hin12).
    assert (hcc' : IR n1' n1') by (eapply ga_R_refl_r; eauto).
    assert (hI' : IEl Δ {{{ fst M }}} A1 n1') by (eapply IHdA; eauto).
    destruct (hcod m1 b hcc hb) as (hgb & IHb).
    destruct (IHb hgb) as [IHbA IHbB].
    destruct (hcod n1' b' hcc' hb') as (hgb' & _).
    destruct (IHbB R' b' hpb _ _ _ hgb') as [_ hOEe].
    assert (hRO : rel_equiv R' (OR m1)).
    { eapply per_univ_elem_right_irrel; [exact hpb | eapply glu_univ_elem_per; exact hgb]. }
    pose proof (IHbA _ _ _ _ _ ((proj1 (hRO _ _)) hR') hOe) as hOe'.
    refine (conj hM (conj (ga_R_refl_r _ _ _ _ _ _ hper hRm) (ex_intro _ k (ex_intro _ A1 (ex_intro _ B1 (conj hd
      (ex_intro _ n1' (ex_intro _ n2' (conj q1' (conj q2' (conj hI' _)))))))))) ).
    apply (proj1 (hOEe _ _ _ _)). exact hOe'.
  - intros R0 a' hper' R2 P' El' hglu'.
    destruct (per_univ_elem_sigma_inv _ _ _ _ _ _ hper') as (a2 & ρ2 & B2 & in_rel' & heq' & hin' & hfam' & hR0).
    subst a'.
    destruct (glu_univ_elem_sigma_inv _ _ _ _ _ _ _ hglu') as (IR' & IP' & IEl' & OR' & OP' & OEl' & hper2 & hdom' & hex' & hcod' & hP' & hEl').
    destruct (IHdB _ _ hin' _ _ _ hdom') as [hIP hIEl].
    assert (hIR1 : rel_equiv IR in_rel').
    { eapply per_univ_elem_right_irrel; [exact hperd | exact hin']. }
    assert (hIR2 : rel_equiv in_rel' IR').
    { eapply per_univ_elem_left_irrel; [exact hin' | eapply glu_univ_elem_per; exact hdom']. }
    assert (hIR : rel_equiv IR IR') by (eapply ga_re_trans; eauto).
    assert (hO : forall c, IR c c -> typ_pred_equiv (OP c) (OP' c) /\ exp_pred_equiv (OEl c) (OEl' c)).
    { intros c hc.
      destruct (hfam' c c (proj1 (hIR1 c c) hc)) as (b & b' & R' & hb & hb' & hpb).
      destruct (hcod c b hc hb) as (hgb & IHb).
      destruct (IHb hgb) as [_ IHbB].
      exact (IHbB R' b' hpb _ _ _ (hcod' c b' (proj1 (hIR c c) hc) hb')). }
    destruct (ga_dep_equiv _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdom hdom' hIR hIP hIEl hO) as (_ & hT & _ & hE).
    assert (hRR : rel_equiv R R2).
    { eapply ga_re_trans; [eapply ga_irrel1; [exact hglu | exact hper'] | eapply ga_irrel2; [exact hglu' | exact hper']]. }
    split.
    + eapply ga_tpe_trans; [exact hP | eapply ga_tpe_trans; [exact hT | exact (ga_tpe_sym _ _ hP')]].
    + eapply ga_epe_trans; [exact hEl | eapply ga_epe_trans; [exact (hE _ _ hRR) | exact (ga_epe_sym _ _ hEl')]].
Qed.

Lemma ga_case_eq : forall i a m1 m2 R P El IR IP IEl,
  per_univ_elem i R (d_eq a m1 m2) (d_eq a m1 m2) ->
  glu_univ_elem i IR IP IEl a -> ga_Q i IR IP IEl a ->
  typ_pred_equiv P (eq_glu_typ_pred IP IEl m1 m2) ->
  exp_pred_equiv El (eq_glu_exp_pred R IP IEl m1 m2) -> ga_Q i R P El (d_eq a m1 m2).
Proof.
  intros i a m1 m2 R P El IR IP IEl hper hdom IHd hP hEl hglu.
  destruct (IHd hdom) as [IHdA IHdB].
  assert (hperd := glu_univ_elem_per _ _ _ _ _ hdom).
  destruct (per_univ_elem_eq_inv _ _ _ _ _ _ hper) as (a1 & n1 & n2 & in_rel & heq & hin & hm1 & hm2 & hR).
  injection heq as e1 e2 e3. subst.
  assert (hIRe : rel_equiv in_rel IR).
  { eapply per_univ_elem_right_irrel; [exact hin | exact hperd]. }
  split.
  - intros Δ M A m m' hRm hE. apply hEl in hE. apply hEl.
    destruct hE as (hM & hRmm & k & A1 & M1 & M2 & hd & hge).
    refine (conj hM (conj (ga_R_refl_r _ _ _ _ _ _ hper hRm) (ex_intro _ k (ex_intro _ A1 (ex_intro _ M1 (ex_intro _ M2 (conj hd _))))))).
    apply (proj1 (hR m m')) in hRm.
    destruct hge as [(N & n & e & hN & hk & hconv) | (a0 & c & e & hcl)]; subst m.
    + inversion hRm as [n0 n0' h1 h2 h3 | ]. subst.
      left. exists N, n0'. refine (conj eq_refl (conj _ (conj hk hconv))).
      eapply IHdA; [apply hIRe; exact h1 | exact hN].
    + inversion hRm as [ | a1' a2' c1 c2 hb]. subst.
      right. exists a2', c2. refine (conj eq_refl _).
      eapply ga_ne_clause_per; eauto.
  - intros R0 a' hper' R2 P' El' hglu'.
    destruct (per_univ_elem_eq_inv _ _ _ _ _ _ hper') as (a2 & n1' & n2' & in_rel' & heq' & hin' & hm1' & hm2' & hR0).
    subst a'.
    destruct (glu_univ_elem_eq_inv _ _ _ _ _ _ _ hglu') as (IR' & IP' & IEl' & hper2 & hdom' & hP' & hEl').
    destruct (IHdB _ _ hin' _ _ _ hdom') as [hIP hIEl].
    assert (hIR1 : rel_equiv IR in_rel').
    { eapply per_univ_elem_right_irrel; [exact hperd | exact hin']. }
    assert (hRR : rel_equiv R R2).
    { eapply ga_re_trans; [eapply ga_irrel1; [exact hglu | exact hper'] | eapply ga_irrel2; [exact hglu' | exact hper']]. }
    destruct (ga_eq_equiv _ _ _ _ _ _ _ _ _ _ _ _ _ hdom IHdA (proj2 (hIR1 _ _) hm1') (proj2 (hIR1 _ _) hm2') hIP hIEl hRR) as [hT hE].
    split.
    + eapply ga_tpe_trans; [exact hP | eapply ga_tpe_trans; [exact hT | exact (ga_tpe_sym _ _ hP')]].
    + eapply ga_epe_trans; [exact hEl | eapply ga_epe_trans; [exact hE | exact (ga_epe_sym _ _ hEl')]].
Qed.

Lemma ga_core : forall i, (forall j, j < i -> ga_B j) ->
  forall R P El a, glu_univ_elem i R P El a -> ga_QA R El /\ ga_QB i P El a.
Proof.
  intros i IHB R P El a H.
  refine (ga_glu_ind_b2 i (ga_Q i)
    (fun j Hj R P El h1 h2 h3 => ga_case_univ i IHB j Hj R P El h1 h2 h3)
    (ga_case_nat i) (ga_case_pi i) (ga_case_sigma i) (ga_case_eq i) (ga_case_neut i) R P El a H H).
Qed.

Lemma ga_all_B : forall i, ga_B i.
Proof.
  induction i as [i IH] using lt_wf_ind.
  intros R a a' hper R1 P El hg R2 P' El' hg'.
  exact (proj2 (ga_core i IH _ _ _ _ hg) R a' hper R2 P' El' hg').
Qed.

Lemma glu_univ_elem_per_univ : forall i R a a', per_univ_elem i R a a' ->
    forall j R1 P El, glu_univ_elem j R1 P El a -> forall k R2 P' El', glu_univ_elem k R2 P' El' a' ->
    typ_pred_equiv P P' /\ exp_pred_equiv El El'.
Proof.
  intros i R a a' hper j R1 P El hg k R2 P' El' hg'.
  assert (hi : i <= Nat.max i (Nat.max j k)) by lia.
  assert (hj : j <= Nat.max i (Nat.max j k)) by lia.
  assert (hk : k <= Nat.max i (Nat.max j k)) by lia.
  eapply ga_all_B;
    [eapply per_univ_elem_cumu; [exact hper | exact hi]
    | eapply glu_univ_elem_cumu; [exact hg | exact hj]
    | eapply glu_univ_elem_cumu; [exact hg' | exact hk]].
Qed.

Lemma glu_univ_elem_elem_per_irrel : forall i R P El a, glu_univ_elem i R P El a ->
    forall Δ M A m m', R m m' -> El Δ M A m -> El Δ M A m'.
Proof.
  intros i R P El a H. exact (proj1 (ga_core i (fun j _ => ga_all_B j) R P El a H)).
Qed.


(* ======== GlueCoreC1.v ======== *)
(* Core glue lemmas (team GA), part C1: closure properties of the predicate constructors. *)
From Stdlib Require Import Lia List Relations.Relation_Definitions Arith.Wf_nat Arith.PeanoNat.
Generalizable All Variables.


(* induction principle for the glue relation with IH for sub-structures and lower levels *)
Lemma ga_glu_ind : forall (Q : nat -> relation domain -> typ_pred -> glu_exp_pred -> domain -> Prop),
  (forall i j R P El, j < i -> rel_equiv R (per_univ j) -> typ_pred_equiv P (univ_glu_typ_pred j) ->
     exp_pred_equiv El (univ_glu_exp_pred j R (glu_univ_elem j)) ->
     (forall R' P' El' m, glu_univ_elem j R' P' El' m -> Q j R' P' El' m) ->
     Q i R P El (d_univ j)) ->
  (forall i R P El, rel_equiv R per_nat -> typ_pred_equiv P nat_glu_typ_pred ->
     exp_pred_equiv El (nat_glu_exp_pred R) -> Q i R P El d_nat) ->
  (forall i a ρ B R P El IR IP IEl OR OP OEl,
     per_univ_elem i R (d_pi a ρ B) (d_pi a ρ B) -> glu_univ_elem i IR IP IEl a -> Q i IR IP IEl a ->
     (forall c, IR c c -> exists b, {{ ⟦ B ⟧ ρ ↦ c ↘ b }}) ->
     (forall c b, IR c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> glu_univ_elem i (OR c) (OP c) (OEl c) b /\ Q i (OR c) (OP c) (OEl c) b) ->
     typ_pred_equiv P (pi_glu_typ_pred IP IEl OP) -> exp_pred_equiv El (pi_glu_exp_pred R IP IEl OP OEl) ->
     Q i R P El (d_pi a ρ B)) ->
  (forall i a ρ B R P El IR IP IEl OR OP OEl,
     per_univ_elem i R (d_sigma a ρ B) (d_sigma a ρ B) -> glu_univ_elem i IR IP IEl a -> Q i IR IP IEl a ->
     (forall c, IR c c -> exists b, {{ ⟦ B ⟧ ρ ↦ c ↘ b }}) ->
     (forall c b, IR c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> glu_univ_elem i (OR c) (OP c) (OEl c) b /\ Q i (OR c) (OP c) (OEl c) b) ->
     typ_pred_equiv P (sigma_glu_typ_pred IP IEl OP) -> exp_pred_equiv El (sigma_glu_exp_pred R IP IEl OP OEl) ->
     Q i R P El (d_sigma a ρ B)) ->
  (forall i a m1 m2 R P El IR IP IEl,
     per_univ_elem i R (d_eq a m1 m2) (d_eq a m1 m2) -> glu_univ_elem i IR IP IEl a -> Q i IR IP IEl a ->
     typ_pred_equiv P (eq_glu_typ_pred IP IEl m1 m2) -> exp_pred_equiv El (eq_glu_exp_pred R IP IEl m1 m2) ->
     Q i R P El (d_eq a m1 m2)) ->
  (forall i a b R P El, per_bot b b -> rel_equiv R per_ne -> typ_pred_equiv P (ne_glu_typ_pred b) ->
     exp_pred_equiv El (ne_glu_exp_pred b R) -> Q i R P El (d_neut a b)) ->
  forall i R P El a, glu_univ_elem i R P El a -> Q i R P El a.
Proof.
  intros Q Hu Hn Hp Hs He Hne i. induction i as [i IH] using lt_wf_ind.
  intros R P El a H. apply ga_glu_unfold in H.
  induction H.
  - eapply Hu; eauto.
  - eapply Hn; eauto.
  - eapply Hp; eauto; [apply ga_glu_unfold; assumption | ].
    intros c b Hc Hb. split; [apply ga_glu_unfold; eauto | eauto].
  - eapply Hs; eauto; [apply ga_glu_unfold; assumption | ].
    intros c b Hc Hb. split; [apply ga_glu_unfold; eauto | eauto].
  - eapply He; eauto. apply ga_glu_unfold; assumption.
  - eapply Hne; eauto.
Qed.

(* ---------------- small syntactic helpers ---------------- *)
Lemma ga_exp_eq_sub : forall Γ σ Δ M M' A, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ M[σ] ≈ M'[σ] : A[σ] }}.
Proof. intros. eapply wf_exp_eq_sub_cong; [eassumption | apply sub_eq_refl; assumption]. Qed.

Lemma ga_exp_eq_trans3 : forall Γ M1 M2 M3 M4 A, {{ Γ ⊢ M1 ≈ M2 : A }} -> {{ Γ ⊢ M2 ≈ M3 : A }} -> {{ Γ ⊢ M3 ≈ M4 : A }} -> {{ Γ ⊢ M1 ≈ M4 : A }}.
Proof. intros. eapply wf_exp_eq_trans; [eassumption | eapply wf_exp_eq_trans; eassumption]. Qed.

Lemma ga_typ_of_exp : forall Γ M A, {{ Γ ⊢ M : A }} -> exists k, {{ Γ ⊢ A : Type@k }}.
Proof. intros. apply presup_exp in H as [_ ?]. assumption. Qed.

(* a weakening composed with a weakening *)
Lemma ga_wk_ty_comp : forall Δ'' τ' Δ' τ Δ A k,
    {{ Δ'' ⊢w τ' : Δ' }} -> {{ Δ' ⊢w τ : Δ }} -> {{ Δ ⊢ A : Type@k }} ->
    {{ Δ'' ⊢ A[τ][τ'] ≈ A[τ∘τ'] : Type@k }}.
Proof. intros. eapply ga_typ_sub_comp; [eapply weakening_sub; eassumption | eapply weakening_sub; eassumption | eassumption]. Qed.

Lemma ga_wk_exp_comp : forall Δ'' τ' Δ' τ Δ M A,
    {{ Δ'' ⊢w τ' : Δ' }} -> {{ Δ' ⊢w τ : Δ }} -> {{ Δ ⊢ M : A }} ->
    {{ Δ'' ⊢ M[τ][τ'] ≈ M[τ∘τ'] : A[τ∘τ'] }}.
Proof. intros. eapply ga_exp_sub_comp; [eapply weakening_sub; eassumption | eapply weakening_sub; eassumption | eassumption]. Qed.

(* ---------------- neutral clause ---------------- *)
Lemma ga_ne_conv_exp : forall Δ M M' A c, glu_ne_clause Δ M A c -> {{ Δ ⊢ M ≈ M' : A }} -> glu_ne_clause Δ M' A c.
Proof.
  intros * H Heq Δ' τ Hτ. destruct (H _ _ Hτ) as (L & HL & Heq').
  exists L. split; [exact HL |].
  eapply wf_exp_eq_trans; [| exact Heq'].
  apply wf_exp_eq_sym. eapply ga_exp_eq_sub; [eapply weakening_sub; eassumption | eassumption].
Qed.

Lemma ga_ne_conv_typ : forall Δ M A A' k c, glu_ne_clause Δ M A c -> {{ Δ ⊢ A ≈ A' : Type@k }} ->
    glu_ne_clause Δ M A' c.
Proof.
  intros * H Heq Δ' τ Hτ. destruct (H _ _ Hτ) as (L & HL & Heq').
  exists L. split; [exact HL |].
  eapply exp_eq_conv; [exact Heq' |]. eapply ga_typ_eq_sub; [eapply weakening_sub; eassumption | eassumption].
Qed.

Lemma ga_ne_mono : forall Δ M A c Δ' τ, {{ Δ ⊢ M : A }} -> glu_ne_clause Δ M A c -> {{ Δ' ⊢w τ : Δ }} ->
    glu_ne_clause Δ' {{{ M[τ] }}} {{{ A[τ] }}} c.
Proof.
  intros * HM H Hτ Δ'' τ' Hτ'. destruct (H _ _ (weakening_compose _ _ _ _ _ Hτ' Hτ)) as (L & HL & Heq).
  exists L. split; [exact HL |].
  destruct (ga_typ_of_exp _ _ _ HM) as [k HA].
  eapply wf_exp_eq_trans.
  - eapply exp_eq_conv; [eapply ga_wk_exp_comp; eassumption |].
    apply wf_exp_eq_sym. eapply ga_wk_ty_comp; eassumption.
  - eapply exp_eq_conv; [exact Heq |]. apply wf_exp_eq_sym. eapply ga_wk_ty_comp; eassumption.
Qed.

(* ---------------- level helpers ---------------- *)
Lemma ga_eq_lvl : forall Δ A A' X k0 k', {{ Δ ⊢ A ≈ X : Type@k0 }} -> {{ Δ ⊢ A ≈ A' : Type@k' }} ->
    {{ Δ ⊢ A' ≈ X : Type@(Nat.max k0 k') }}.
Proof.
  intros. eapply wf_exp_eq_trans.
  - apply wf_exp_eq_sym. eapply glu_exp_eq_cumu; [eassumption | apply Nat.le_max_r].
  - eapply glu_exp_eq_cumu; [eassumption | apply Nat.le_max_l].
Qed.

Lemma ga_typ_lvl_l : forall Δ A k k', {{ Δ ⊢ A : Type@k }} -> {{ Δ ⊢ A : Type@(Nat.max k k') }}.
Proof. intros. eapply glu_exp_cumu; [eassumption | apply Nat.le_max_l]. Qed.
Lemma ga_eq_lvl_l : forall Δ A A' k k', {{ Δ ⊢ A ≈ A' : Type@k }} -> {{ Δ ⊢ A ≈ A' : Type@(Nat.max k k') }}.
Proof. intros. eapply glu_exp_eq_cumu; [eassumption | apply Nat.le_max_l]. Qed.
Lemma ga_eq_lvl_r : forall Δ A A' k k', {{ Δ ⊢ A ≈ A' : Type@k' }} -> {{ Δ ⊢ A ≈ A' : Type@(Nat.max k k') }}.
Proof. intros. eapply glu_exp_eq_cumu; [eassumption | apply Nat.le_max_r]. Qed.

(* ---------------- nat ---------------- *)
Lemma ga_nat_sub_typ : forall Δ' τ Δ M, {{ Δ' ⊢s τ : Δ }} -> {{ Δ ⊢ M : ℕ }} -> {{ Δ' ⊢ M[τ] : ℕ }}.
Proof.
  intros. eapply exp_conv; [eapply wf_exp_sub; eassumption |]. eapply wf_exp_eq_nat_sub; eassumption.
Qed.

Lemma ga_nat_sub_eq : forall Δ' τ Δ M M', {{ Δ' ⊢s τ : Δ }} -> {{ Δ ⊢ M ≈ M' : ℕ }} -> {{ Δ' ⊢ M[τ] ≈ M'[τ] : ℕ }}.
Proof.
  intros. eapply exp_eq_conv; [eapply ga_exp_eq_sub; eassumption |]. eapply wf_exp_eq_nat_sub; eassumption.
Qed.

Lemma ga_nat_conv : forall Δ M m, glu_nat Δ M m -> forall M', {{ Δ ⊢ M ≈ M' : ℕ }} -> glu_nat Δ M' m.
Proof.
  intros Δ M m H. induction H; intros M'' Heq.
  - constructor. eapply wf_exp_eq_trans; [apply wf_exp_eq_sym; eassumption | eassumption].
  - econstructor; [eassumption | | eassumption].
    eapply wf_exp_eq_trans; [apply wf_exp_eq_sym; eassumption | eassumption].
  - pose proof (presup_exp_eq _ _ _ _ Heq) as (_ & ? & _).
    econstructor; [assumption |]. eapply ga_ne_conv_exp; eassumption.
Qed.

Lemma ga_nat_mono : forall Δ M m, glu_nat Δ M m -> forall Δ' τ, {{ Δ' ⊢w τ : Δ }} -> glu_nat Δ' {{{ M[τ] }}} m.
Proof.
  intros Δ M m H. induction H; intros Δ' τ Hτ.
  - constructor.
    eapply wf_exp_eq_trans; [eapply ga_nat_sub_eq; [eapply weakening_sub; eassumption | eassumption] |].
    eapply wf_exp_eq_zero_sub; eapply weakening_sub; eassumption.
  - refine (glu_nat_succ _ _ (a_sub M' τ) _ _ _ _); [eapply ga_nat_sub_typ; [eapply weakening_sub; eassumption | assumption] | | eauto].
    eapply wf_exp_eq_trans; [eapply ga_nat_sub_eq; [eapply weakening_sub; eassumption | eassumption] |].
    eapply wf_exp_eq_succ_sub; [eapply weakening_sub; eassumption | assumption].
  - econstructor; [eapply ga_nat_sub_typ; [eapply weakening_sub; eassumption | assumption] |].
    eapply ga_ne_conv_typ; [eapply ga_ne_mono; eassumption | eapply wf_exp_eq_nat_sub; eapply weakening_sub; eassumption].
Qed.

(* ---------------- closure properties ---------------- *)
Definition ga_closed (P : typ_pred) (El : glu_exp_pred) : Prop :=
  (forall Δ A A' k, P Δ A -> {{ Δ ⊢ A ≈ A' : Type@k }} -> P Δ A') /\
  (forall Δ M A A' m k, El Δ M A m -> {{ Δ ⊢ A ≈ A' : Type@k }} -> El Δ M A' m) /\
  (forall Δ M M' A m, El Δ M A m -> {{ Δ ⊢ M ≈ M' : A }} -> El Δ M' A m) /\
  (forall Δ A Δ' τ, P Δ A -> {{ Δ' ⊢w τ : Δ }} -> P Δ' {{{ A[τ] }}}) /\
  (forall Δ M A m Δ' τ, El Δ M A m -> {{ Δ' ⊢w τ : Δ }} -> El Δ' {{{ M[τ] }}} {{{ A[τ] }}} m).

Lemma ga_closed_equiv : forall P El P' El', ga_closed P El -> typ_pred_equiv P P' -> exp_pred_equiv El El' -> ga_closed P' El'.
Proof.
  intros P El P' El' (H1 & H2 & H3 & H4 & H5) HP HE.
  repeat split.
  - intros. apply HP. eapply H1; [apply HP; eassumption | eassumption].
  - intros. apply HE. eapply H2; [apply HE; eassumption | eassumption].
  - intros. apply HE. eapply H3; [apply HE; eassumption | eassumption].
  - intros. apply HP. eapply H4; [apply HP; eassumption | eassumption].
  - intros. apply HE. eapply H5; [apply HE; eassumption | eassumption].
Qed.


Lemma ga_eq_typ_l : forall Δ A A' k, {{ Δ ⊢ A ≈ A' : Type@k }} -> {{ Δ ⊢ A : Type@k }}.
Proof. intros. apply presup_exp_eq in H as (? & _ & _). assumption. Qed.
Lemma ga_eq_typ_r : forall Δ A A' k, {{ Δ ⊢ A ≈ A' : Type@k }} -> {{ Δ ⊢ A' : Type@k }}.
Proof. intros. apply presup_exp_eq in H as (_ & ? & _). assumption. Qed.

(* ne types *)
Lemma ga_ne_typ_conv : forall c Δ A A' k, ne_glu_typ_pred c Δ A -> {{ Δ ⊢ A ≈ A' : Type@k }} -> ne_glu_typ_pred c Δ A'.
Proof.
  intros c Δ A A' k (k0 & HA & H) Heq. exists (Nat.max k0 k). split.
  - eapply glu_exp_cumu; [eapply ga_eq_typ_r; eassumption | apply Nat.le_max_r].
  - intros Δ' τ Hτ. destruct (H _ _ Hτ) as (L & HL & HeqL). exists L. split; [exact HL |].
    eapply wf_exp_eq_trans.
    + eapply glu_exp_eq_cumu; [| apply Nat.le_max_r].
      apply wf_exp_eq_sym. eapply ga_typ_eq_sub; [eapply weakening_sub; eassumption | eassumption].
    + eapply glu_exp_eq_cumu; [eassumption | apply Nat.le_max_l].
Qed.

Lemma ga_ne_typ_mono : forall c Δ A Δ' τ, ne_glu_typ_pred c Δ A -> {{ Δ' ⊢w τ : Δ }} -> ne_glu_typ_pred c Δ' {{{ A[τ] }}}.
Proof.
  intros c Δ A Δ' τ (k & HA & H) Hτ. exists k. split.
  - eapply ga_typ_sub; [eapply weakening_sub; eassumption | assumption].
  - intros Δ'' τ' Hτ'. destruct (H _ _ (weakening_compose _ _ _ _ _ Hτ' Hτ)) as (L & HL & HeqL).
    exists L. split; [exact HL |].
    eapply wf_exp_eq_trans; [| exact HeqL]. eapply ga_wk_ty_comp; eassumption.
Qed.


Ltac ga_split5 := unfold ga_closed; refine (conj _ (conj _ (conj _ (conj _ _)))).

Lemma ga_closed_ne : forall c0 R, ga_closed (ne_glu_typ_pred c0) (ne_glu_exp_pred c0 R).
Proof.
  intros c0 R. ga_split5.
  - intros. eapply ga_ne_typ_conv; eassumption.
  - intros Δ M A A' m k (HM & HR & HP & a & c & Hm & Hc) Heq.
    split; [eapply exp_conv; eassumption | split; [assumption | split]].
    + eapply ga_ne_typ_conv; eassumption.
    + exists a, c. split; [assumption |]. eapply ga_ne_conv_typ; eassumption.
  - intros Δ M M' A m (HM & HR & HP & a & c & Hm & Hc) Heq.
    split; [| split; [assumption | split; [assumption |]]].
    + apply presup_exp_eq in Heq as (_ & ? & _). assumption.
    + exists a, c. split; [assumption |]. eapply ga_ne_conv_exp; eassumption.
  - intros. eapply ga_ne_typ_mono; eassumption.
  - intros Δ M A m Δ' τ (HM & HR & HP & a & c & Hm & Hc) Hτ.
    split; [| split; [assumption | split]].
    + eapply wf_exp_sub; [eapply weakening_sub; eassumption | assumption].
    + eapply ga_ne_typ_mono; eassumption.
    + exists a, c. split; [assumption |]. eapply ga_ne_mono; eassumption.
Qed.

Lemma ga_closed_nat : forall R, ga_closed nat_glu_typ_pred (nat_glu_exp_pred R).
Proof.
  intros R. ga_split5.
  - intros Δ A A' k (k0 & H) Heq. exists (Nat.max k0 k). eapply ga_eq_lvl; eassumption.
  - intros Δ M A A' m k (HM & HR & (k0 & H) & Hn) Heq.
    split; [eapply exp_conv; eassumption | split; [assumption | split]].
    + exists (Nat.max k0 k). eapply ga_eq_lvl; eassumption.
    + assumption.
  - intros Δ M M' A m (HM & HR & (k0 & H) & Hn) Heq.
    split; [| split; [assumption | split; [exists k0; assumption |]]].
    + apply presup_exp_eq in Heq as (_ & ? & _). assumption.
    + eapply ga_nat_conv; [eassumption |]. eapply exp_eq_conv; eassumption.
  - intros Δ A Δ' τ (k & H) Hτ. exists k.
    eapply wf_exp_eq_trans; [eapply ga_typ_eq_sub; [eapply weakening_sub; eassumption | eassumption] |].
    eapply glu_exp_eq_cumu; [eapply wf_exp_eq_nat_sub; eapply weakening_sub; eassumption | lia].
  - intros Δ M A m Δ' τ (HM & HR & (k & H) & Hn) Hτ.
    split; [| split; [assumption | split]].
    + eapply wf_exp_sub; [eapply weakening_sub; eassumption | assumption].
    + exists k.
      eapply wf_exp_eq_trans; [eapply ga_typ_eq_sub; [eapply weakening_sub; eassumption | eassumption] |].
      eapply glu_exp_eq_cumu; [eapply wf_exp_eq_nat_sub; eapply weakening_sub; eassumption | lia].
    + eapply ga_nat_mono; eassumption.
Qed.

Lemma ga_typ_u_sub : forall Δ' σ Δ j, {{ Δ' ⊢s σ : Δ }} -> {{ Δ' ⊢ Type@j[σ] ≈ Type@j : Type@(S j) }}.
Proof. intros. eapply wf_exp_eq_typ_sub. eassumption. Qed.

(* the equality  M[τ] ≈ M'[τ] : Type@j  from M ≈ M' : Type@j *)
Lemma ga_u_eq_sub : forall Δ' τ Δ M M' j, {{ Δ' ⊢s τ : Δ }} -> {{ Δ ⊢ M ≈ M' : Type@j }} -> {{ Δ' ⊢ M[τ] ≈ M'[τ] : Type@j }}.
Proof.
  intros. eapply exp_eq_conv; [eapply ga_exp_eq_sub; eassumption |]. eapply ga_typ_u_sub. eassumption.
Qed.

Lemma ga_closed_univ : forall j R,
    (forall R' P' El' m, glu_univ_elem j R' P' El' m -> ga_closed P' El') ->
    ga_closed (univ_glu_typ_pred j) (univ_glu_exp_pred j R (glu_univ_elem j)).
Proof.
  intros j R HQ. ga_split5.
  - intros Δ A A' k (k0 & Hle & H) Heq. exists (Nat.max k0 k). split; [lia | eapply ga_eq_lvl; eassumption].
  - intros Δ M A A' m k (HM & HR & (k0 & Hle & H) & Hn) Heq.
    split; [eapply exp_conv; eassumption | split; [assumption | split]].
    + exists (Nat.max k0 k). split; [lia | eapply ga_eq_lvl; eassumption].
    + assumption.
  - intros Δ M M' A m (HM & HR & (k0 & Hle & H) & R' & P' & El' & HG & HP & Hs) Heq.
    assert (HeqU : {{ Δ ⊢ M ≈ M' : Type@j }}) by (eapply exp_eq_conv; eassumption).
    assert (HeqU' : {{ Δ ⊢ M' ≈ M : Type@j }}) by (apply wf_exp_eq_sym; assumption).
    split; [| split; [assumption | split; [exists k0; split; assumption |]]].
    + apply presup_exp_eq in Heq as (_ & ? & _). assumption.
    + exists R', P', El'. split; [assumption | split].
      * eapply (proj1 (HQ _ _ _ _ HG)); eassumption.
      * intros Δ' τ W Hτ HW. eapply wf_exp_eq_trans; [| eapply Hs; eassumption].
        eapply ga_u_eq_sub; [eapply weakening_sub; eassumption | eassumption].
  - intros Δ A Δ' τ (k & Hle & H) Hτ. exists k. split; [assumption |].
    eapply wf_exp_eq_trans; [eapply ga_typ_eq_sub; [eapply weakening_sub; eassumption | eassumption] |].
    eapply glu_exp_eq_cumu; [eapply ga_typ_u_sub; eapply weakening_sub; eassumption | assumption].
  - intros Δ M A m Δ' τ (HM & HR & (k & Hle & H) & R' & P' & El' & HG & HP & Hs) Hτ.
    split; [| split; [assumption | split]].
    + eapply wf_exp_sub; [eapply weakening_sub; eassumption | assumption].
    + exists k. split; [assumption |].
      eapply wf_exp_eq_trans; [eapply ga_typ_eq_sub; [eapply weakening_sub; eassumption | eassumption] |].
      eapply glu_exp_eq_cumu; [eapply ga_typ_u_sub; eapply weakening_sub; eassumption | assumption].
    + exists R', P', El'. split; [assumption | split].
      * eapply (proj1 (proj2 (proj2 (proj2 (HQ _ _ _ _ HG))))); eassumption.
      * intros Δ'' τ' W Hτ' HW.
        pose proof (weakening_compose _ _ _ _ _ Hτ' Hτ) as Hc.
        assert (HMU : {{ Δ ⊢ M : Type@j }}) by (eapply exp_conv; eassumption).
        eapply wf_exp_eq_trans; [| eapply Hs; eassumption].
        eapply exp_eq_conv; [eapply ga_wk_exp_comp; eassumption |].
        eapply ga_typ_u_sub. eapply weakening_sub. eassumption.
Qed.

(* ---------------- Pi / Sigma ---------------- *)
Lemma ga_psd_conv : forall IP IEl OP F k A1 B1 Δ A A' k',
    pi_sigma_data IP IEl OP F k A1 B1 Δ A -> {{ Δ ⊢ A ≈ A' : Type@k' }} ->
    pi_sigma_data IP IEl OP F (Nat.max k k') A1 B1 Δ A'.
Proof.
  intros * (HA1 & HB1 & Heq & Hkr) Hk. refine (conj _ (conj _ (conj _ _))).
  - eapply ga_typ_lvl_l; eassumption.
  - eapply ga_typ_lvl_l; eassumption.
  - eapply ga_eq_lvl; eassumption.
  - assumption.
Qed.

Lemma ga_psd_mono : forall (F : exp -> exp -> exp) IP IEl OP,
    (forall Γ σ Δ A B k, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Δ, A ⊢ B : Type@k }} ->
       {{ Γ ⊢ ^(F A B)[σ] ≈ ^(F {{{ A[σ] }}} {{{ B[q σ] }}}) : Type@k }}) ->
    ga_closed IP IEl ->
    (forall c, (exists Δ N A0 m, IEl Δ N A0 m /\ m = c) -> forall Δ B B' k, OP c Δ B -> {{ Δ ⊢ B ≈ B' : Type@k }} -> OP c Δ B') ->
    (forall Δ M A m, IEl Δ M A m -> {{ Δ ⊢ M : A }}) ->
    forall k A1 B1 Δ A Δ' τ,
    pi_sigma_data IP IEl OP F k A1 B1 Δ A -> {{ Δ' ⊢w τ : Δ }} ->
    pi_sigma_data IP IEl OP F k {{{ A1[τ] }}} {{{ B1[q τ] }}} Δ' {{{ A[τ] }}}.
Proof.
  intros F IP IEl OP HSUB (HIP & HIEl_t & _ & _ & _) HOP Hty k A1 B1 Δ A Δ' τ (HA1 & HB1 & Heq & Hkr) Hτ.
  pose proof (weakening_sub _ _ _ Hτ) as Hτs.
  refine (conj _ (conj _ (conj _ _))).
  - eapply ga_typ_sub; eassumption.
  - eapply ga_typ_sub; [eapply ga_sub_q; eassumption | eassumption].
  - eapply wf_exp_eq_trans; [eapply ga_typ_eq_sub; eassumption | eapply HSUB; eassumption].
  - intros Δ'' τ' Hτ'. pose proof (weakening_compose _ _ _ _ _ Hτ' Hτ) as Hc.
    pose proof (weakening_sub _ _ _ Hτ') as Hτ's.
    destruct (Hkr _ _ Hc) as [HIPc HOPc].
    pose proof (ga_wk_ty_comp _ _ _ _ _ _ _ Hτ' Hτ HA1) as Hcomp.
    split.
    + eapply HIP; [exact HIPc | apply wf_exp_eq_sym; exact Hcomp].
    + intros N c HN. pose proof (Hty _ _ _ _ HN) as HNty.
      eapply HOP; [exists Δ'', N, {{{ A1[τ][τ'] }}}, c; split; [exact HN | reflexivity] | | ].
      * eapply HOPc. eapply HIEl_t; [exact HN | exact Hcomp].
      * apply wf_exp_eq_sym. eapply ga_typ_q_ext; try eassumption.
Qed.


Lemma ga_closed_pi : forall R IP IEl OP OEl,
    ga_closed IP IEl ->
    (forall c, (exists Δ N A0 m, IEl Δ N A0 m /\ m = c) -> ga_closed (OP c) (OEl c)) ->
    (forall Δ M A m, IEl Δ M A m -> {{ Δ ⊢ M : A }}) ->
    ga_closed (pi_glu_typ_pred IP IEl OP) (pi_glu_exp_pred R IP IEl OP OEl).
Proof.
  intros R IP IEl OP OEl HI HF Hty.
  assert (HOPc : forall c, (exists Δ N A0 m, IEl Δ N A0 m /\ m = c) -> forall Δ B B' k, OP c Δ B -> {{ Δ ⊢ B ≈ B' : Type@k }} -> OP c Δ B').
  { intros c Hc Δ B B' k HB Heq. destruct (HF c Hc) as (H1 & _). eapply H1; eassumption. }
  assert (HSUB : forall Γ σ Δ A B k, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Δ, A ⊢ B : Type@k }} ->
       {{ Γ ⊢ (Π A B)[σ] ≈ Π A[σ] B[q σ] : Type@k }}) by (intros; eapply wf_exp_eq_pi_sub; eassumption).
  ga_split5.
  - intros Δ A A' k (k0 & A1 & B1 & Hd) Heq. exists (Nat.max k0 k), A1, B1. eapply ga_psd_conv; eassumption.
  - intros Δ M A A' m k (HM & HR & k0 & A1 & B1 & Hd & Happ) Heq.
    split; [eapply exp_conv; eassumption | split; [assumption |]].
    exists (Nat.max k0 k), A1, B1. split; [eapply ga_psd_conv; eassumption | assumption].
  - intros Δ M M' A m (HM & HR & k0 & A1 & B1 & Hd & Happ) Heq.
    pose proof Hd as (HA1 & HB1 & HAeq & Hkr).
    pose proof Heq as Heq0.
    apply presup_exp_eq in Heq as (_ & HM' & _).
    split; [assumption | split; [assumption |]].
    exists k0, A1, B1. split; [exact Hd |].
    intros Δ' τ N c Hτ HN. destruct (Happ _ _ N c Hτ HN) as (r & Hr & HO). exists r. split; [exact Hr |].
    destruct (HF c) as (_ & _ & H3 & _ & _).
    { exists Δ', N, {{{ A1[τ] }}}, c. split; [exact HN | reflexivity]. }
    eapply H3; [exact HO |].
    pose proof (weakening_sub _ _ _ Hτ) as Hτs.
    eapply ga_app_sub_conv with (σ := τ) (A := A1) (B := B1) (k := k0);
      [exact Hτs | exact HA1 | exact HB1 | | exact (Hty _ _ _ _ HN)].
    eapply ga_exp_eq_sub; [exact Hτs |]. eapply exp_eq_conv; [exact Heq0 | exact HAeq].
  - intros Δ A Δ' τ (k & A1 & B1 & Hd) Hτ. exists k, {{{ A1[τ] }}}, {{{ B1[q τ] }}}.
    eapply ga_psd_mono; eassumption.
  - intros Δ M A m Δ' τ (HM & HR & k0 & A1 & B1 & Hd & Happ) Hτ.
    pose proof (weakening_sub _ _ _ Hτ) as Hτs.
    split; [eapply wf_exp_sub; eassumption | split; [assumption |]].
    exists k0, {{{ A1[τ] }}}, {{{ B1[q τ] }}}. split.
    + eapply ga_psd_mono; eassumption.
    + pose proof Hd as (HA1 & HB1 & HAeq & Hkr).
      intros Δ'' τ' N c Hτ' HN.
      pose proof (weakening_compose _ _ _ _ _ Hτ' Hτ) as Hc.
      pose proof (weakening_sub _ _ _ Hc) as Hcs.
      pose proof (ga_wk_ty_comp _ _ _ _ _ _ _ Hτ' Hτ HA1) as Hcomp.
      pose proof (Hty _ _ _ _ HN) as HNty.
      assert (HN' : IEl Δ'' N {{{ A1[τ∘τ'] }}} c) by (eapply (proj1 (proj2 HI)); eassumption).
      destruct (Happ _ _ N c Hc HN') as (r & Hr & HO). exists r. split; [exact Hr |].
      destruct (HF c) as (_ & Et & E & _ & _).
      { exists Δ'', N, {{{ A1[τ][τ'] }}}, c. split; [exact HN | reflexivity]. }
      eapply Et; [| apply wf_exp_eq_sym; eapply ga_typ_q_ext; [eapply weakening_sub; exact Hτ' | eapply weakening_sub; exact Hτ | exact HA1 | exact HB1 | exact HNty]].
      eapply E; [exact HO |].
      eapply ga_app_sub_conv with (σ := {{{ τ∘τ' }}}) (A := A1) (B := B1) (k := k0);
        [exact Hcs | exact HA1 | exact HB1 | | exact (Hty _ _ _ _ HN')].
      apply wf_exp_eq_sym. eapply exp_eq_conv; [eapply ga_wk_exp_comp; eassumption |].
      eapply ga_typ_eq_sub; [exact Hcs | exact HAeq].
Qed.

(* ======== GlueCoreK.v ======== *)
(* Core glue lemmas (team GA), part K: closure properties for Sigma and Eq. *)
From Stdlib Require Import Lia List Relations.Relation_Definitions Arith.Wf_nat Arith.PeanoNat.
Generalizable All Variables.

(* ---------------- Sigma ---------------- *)
Lemma ga_closed_sigma : forall R IP IEl OP OEl,
    ga_closed IP IEl ->
    (forall c, (exists Δ N A0 m, IEl Δ N A0 m /\ m = c) -> ga_closed (OP c) (OEl c)) ->
    (forall Δ M A m, IEl Δ M A m -> {{ Δ ⊢ M : A }}) ->
    ga_closed (sigma_glu_typ_pred IP IEl OP) (sigma_glu_exp_pred R IP IEl OP OEl).
Proof.
  intros R IP IEl OP OEl HI HF Hty.
  assert (HOPc : forall c, (exists Δ N A0 m, IEl Δ N A0 m /\ m = c) -> forall Δ B B' k, OP c Δ B -> {{ Δ ⊢ B ≈ B' : Type@k }} -> OP c Δ B').
  { intros c Hc Δ B B' k HB Heq. destruct (HF c Hc) as (H1 & _). eapply H1; eassumption. }
  assert (HSUB : forall Γ σ Δ A B k, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Δ, A ⊢ B : Type@k }} ->
       {{ Γ ⊢ (Σ A B)[σ] ≈ Σ A[σ] B[q σ] : Type@k }}) by (intros; eapply wf_exp_eq_sigma_sub; eassumption).
  ga_split5.
  - intros Δ A A' k (k0 & A1 & B1 & Hd) Heq. exists (Nat.max k0 k), A1, B1. eapply ga_psd_conv; eassumption.
  - intros Δ M A A' m k (HM & HR & k0 & A1 & B1 & Hd & Hrest) Heq.
    split; [eapply exp_conv; eassumption | split; [assumption |]].
    exists (Nat.max k0 k), A1, B1. split; [eapply ga_psd_conv; eassumption | assumption].
  - intros Δ M M' A m (HM & HR & k0 & A1 & B1 & Hd & m1 & m2 & H1 & H2 & HI1 & HO1) Heq.
    pose proof Hd as (HA1 & HB1 & HAeq & Hkr).
    pose proof Heq as Heq0.
    apply presup_exp_eq in Heq as (_ & HM' & _).
    assert (HeqS : {{ Δ ⊢ M ≈ M' : Σ A1 B1 }}) by (eapply exp_eq_conv; eassumption).
    assert (HFst : {{ Δ ⊢ fst M ≈ fst M' : A1 }}) by (eapply wf_exp_eq_fst_cong; eassumption).
    assert (HSnd : {{ Δ ⊢ snd M ≈ snd M' : B1[Id,,fst M] }}) by (eapply wf_exp_eq_snd_cong; eassumption).
    split; [assumption | split; [assumption |]].
    exists k0, A1, B1. split; [exact Hd |].
    exists m1, m2. split; [exact H1 | split; [exact H2 | split]].
    + eapply (proj1 (proj2 (proj2 HI))); eassumption.
    + destruct (HF m1) as (_ & Et & E & _ & _).
      { exists Δ, {{{ fst M }}}, A1, m1. split; [exact HI1 | reflexivity]. }
      eapply Et; [| eapply ga_typ_ext_cong; eassumption].
      eapply E; eassumption.
  - intros Δ A Δ' τ (k & A1 & B1 & Hd) Hτ. exists k, {{{ A1[τ] }}}, {{{ B1[q τ] }}}.
    eapply ga_psd_mono; eassumption.
  - intros Δ M A m Δ' τ (HM & HR & k0 & A1 & B1 & Hd & m1 & m2 & H1 & H2 & HI1 & HO1) Hτ.
    pose proof (weakening_sub _ _ _ Hτ) as Hτs.
    pose proof Hd as (HA1 & HB1 & HAeq & Hkr).
    assert (HMS : {{ Δ ⊢ M : Σ A1 B1 }}) by (eapply exp_conv; eassumption).
    assert (HF1 : {{ Δ ⊢ fst M : A1 }}) by (eapply wf_fst; eassumption).
    assert (HMs : {{ Δ' ⊢ M[τ] : (Σ A1 B1)[τ] }}) by (eapply wf_exp_sub; eassumption).
    assert (HMs' : {{ Δ' ⊢ M[τ] : Σ A1[τ] B1[q τ] }})
      by (eapply exp_conv; [exact HMs | eapply wf_exp_eq_sigma_sub; eassumption]).
    assert (HA1s : {{ Δ' ⊢ A1[τ] : Type@k0 }}) by (eapply ga_typ_sub; eassumption).
    assert (HB1s : {{ Δ', A1[τ] ⊢ B1[q τ] : Type@k0 }})
      by (eapply ga_typ_sub; [eapply ga_sub_q; eassumption | eassumption]).
    assert (HFs : {{ Δ' ⊢ fst (M[τ]) : A1[τ] }}) by (eapply wf_fst; eassumption).
    assert (HFeq : {{ Δ' ⊢ (fst M)[τ] ≈ fst (M[τ]) : A1[τ] }}) by (eapply wf_exp_eq_fst_sub; eassumption).
    assert (HSeq : {{ Δ' ⊢ (snd M)[τ] ≈ snd (M[τ]) : B1[τ,,fst (M[τ])] }}) by (eapply wf_exp_eq_snd_sub; eassumption).
    split; [eapply wf_exp_sub; eassumption | split; [assumption |]].
    exists k0, {{{ A1[τ] }}}, {{{ B1[q τ] }}}. split; [eapply ga_psd_mono; eassumption |].
    exists m1, m2. split; [exact H1 | split; [exact H2 | split]].
    + destruct HI as (_ & _ & E & _ & Em).
      eapply E; [eapply Em; eassumption | exact HFeq].
    + destruct (HF m1) as (_ & Et & E & _ & Em).
      { exists Δ, {{{ fst M }}}, A1, m1. split; [exact HI1 | reflexivity]. }
      assert (HT1 : {{ Δ' ⊢ (B1[Id,,fst M])[τ] ≈ B1[τ,,fst (M[τ])] : Type@k0 }}).
      { eapply wf_exp_eq_trans; [eapply ga_typ_ext_sub; eassumption |].
        eapply ga_typ_sub_ext_cong; [exact Hτs | exact HB1 | exact HFeq]. }
      assert (HT : {{ Δ' ⊢ (B1[Id,,fst M])[τ] ≈ B1[q τ][Id,,fst (M[τ])] : Type@k0 }}).
      { eapply wf_exp_eq_trans; [exact HT1 |].
        apply wf_exp_eq_sym. eapply ga_typ_q_ext1; eassumption. }
      refine (Et _ _ _ _ _ _ (E _ _ _ _ _ (Em _ _ _ _ _ _ HO1 Hτ) _) HT).
      eapply exp_eq_conv; [exact HSeq |].
      apply wf_exp_eq_sym. exact HT1.
Qed.

(* ---------------- Eq ---------------- *)
Lemma ga_eq_data_conv : forall IP IEl m1 m2 k A1 M1 M2 Δ A A' k',
    eq_data IP IEl m1 m2 k A1 M1 M2 Δ A -> {{ Δ ⊢ A ≈ A' : Type@k' }} ->
    eq_data IP IEl m1 m2 (Nat.max k k') A1 M1 M2 Δ A'.
Proof.
  intros * (HA1 & HM1 & HM2 & Heq & HP & HE1 & HE2) Hk.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))); try assumption.
  - eapply ga_typ_lvl_l; eassumption.
  - eapply ga_eq_lvl; eassumption.
Qed.

Lemma ga_eq_data_mono : forall IP IEl m1 m2 k A1 M1 M2 Δ A Δ' τ,
    ga_closed IP IEl -> (forall Δ M A m, IEl Δ M A m -> {{ Δ ⊢ M : A }}) ->
    eq_data IP IEl m1 m2 k A1 M1 M2 Δ A -> {{ Δ' ⊢w τ : Δ }} ->
    eq_data IP IEl m1 m2 k {{{ A1[τ] }}} {{{ M1[τ] }}} {{{ M2[τ] }}} Δ' {{{ A[τ] }}}.
Proof.
  intros * (_ & _ & _ & HIPm & HIElm) Hty (HA1 & HM1 & HM2 & Heq & HP & HE1 & HE2) Hτ.
  pose proof (weakening_sub _ _ _ Hτ) as Hτs.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
  - eapply ga_typ_sub; eassumption.
  - eapply wf_exp_sub; eassumption.
  - eapply wf_exp_sub; eassumption.
  - eapply wf_exp_eq_trans; [eapply ga_typ_eq_sub; eassumption |].
    eapply wf_exp_eq_eq_sub; eassumption.
  - eapply HIPm; eassumption.
  - eapply HIElm; eassumption.
  - eapply HIElm; eassumption.
Qed.

Lemma ga_eq_elem_conv_typ : forall IEl Δ M A A' A1 m k,
    glu_eq_elem IEl Δ M A A1 m -> {{ Δ ⊢ A ≈ A' : Type@k }} -> glu_eq_elem IEl Δ M A' A1 m.
Proof.
  intros * [(N & n & Hm & HN & (k0 & Heq) & HM) | (a & c & Hm & Hc)] Hk.
  - left. exists N, n. split; [exact Hm | split; [exact HN | split; [| exact HM]]].
    exists (Nat.max k0 k). eapply ga_eq_lvl; eassumption.
  - right. exists a, c. split; [exact Hm |]. eapply ga_ne_conv_typ; eassumption.
Qed.

Lemma ga_eq_elem_conv_term : forall IEl Δ M M' A A1 m,
    glu_eq_elem IEl Δ M A A1 m -> {{ Δ ⊢ M ≈ M' : A }} ->
    glu_eq_elem IEl Δ M' A A1 m.
Proof.
  intros * [(N & n & Hm & HN & (k0 & Heq) & HM) | (a & c & Hm & Hc)] Hk.
  - left. exists N, n. split; [exact Hm | split; [exact HN | split; [exists k0; exact Heq |]]].
    eapply wf_exp_eq_trans; [| exact HM].
    apply wf_exp_eq_sym. eapply exp_eq_conv; eassumption.
  - right. exists a, c. split; [exact Hm |]. eapply ga_ne_conv_exp; eassumption.
Qed.

Lemma ga_eq_elem_mono : forall IP IEl m1 m2 k A1 M1 M2 Δ A M m Δ' τ,
    ga_closed IP IEl -> (forall Δ M A m, IEl Δ M A m -> {{ Δ ⊢ M : A }}) ->
    eq_data IP IEl m1 m2 k A1 M1 M2 Δ A -> {{ Δ ⊢ M : A }} ->
    glu_eq_elem IEl Δ M A A1 m -> {{ Δ' ⊢w τ : Δ }} ->
    glu_eq_elem IEl Δ' {{{ M[τ] }}} {{{ A[τ] }}} {{{ A1[τ] }}} m.
Proof.
  intros IP IEl m1 m2 k A1 M1 M2 Δ A M m Δ' τ (_ & _ & _ & _ & HIElm) Hty (HA1 & _) HM
    [(N & n & Hm & HN & (k0 & Heq) & HMe) | (a & c & Hm & Hc)] Hτ.
  - pose proof (weakening_sub _ _ _ Hτ) as Hτs.
    pose proof (Hty _ _ _ _ HN) as HNty.
    left. exists {{{ N[τ] }}}, n. split; [exact Hm | split; [eapply HIElm; eassumption | split]].
    + exists (Nat.max k0 k). eapply wf_exp_eq_trans.
      * eapply glu_exp_eq_cumu; [eapply ga_typ_eq_sub; eassumption | apply Nat.le_max_l].
      * eapply glu_exp_eq_cumu; [eapply wf_exp_eq_eq_sub; eassumption | apply Nat.le_max_r].
    + eapply exp_eq_conv; [| eapply wf_exp_eq_eq_sub; eassumption].
      eapply wf_exp_eq_trans; [eapply ga_exp_eq_sub; eassumption |].
      eapply wf_exp_eq_refl_sub; eassumption.
  - right. exists a, c. split; [exact Hm |]. eapply ga_ne_mono; eassumption.
Qed.

Lemma ga_closed_eq : forall R IP IEl m1 m2,
    ga_closed IP IEl ->
    (forall Δ M A m, IEl Δ M A m -> {{ Δ ⊢ M : A }}) ->
    ga_closed (eq_glu_typ_pred IP IEl m1 m2) (eq_glu_exp_pred R IP IEl m1 m2).
Proof.
  intros R IP IEl m1 m2 HI Hty.
  ga_split5.
  - intros Δ A A' k (k0 & A1 & N1 & N2 & Hd) Heq. exists (Nat.max k0 k), A1, N1, N2. eapply ga_eq_data_conv; eassumption.
  - intros Δ M A A' m k (HM & HR & k0 & A1 & N1 & N2 & Hd & Hel) Heq.
    split; [eapply exp_conv; eassumption | split; [assumption |]].
    exists (Nat.max k0 k), A1, N1, N2. split; [eapply ga_eq_data_conv; eassumption |].
    eapply ga_eq_elem_conv_typ; eassumption.
  - intros Δ M M' A m (HM & HR & k0 & A1 & N1 & N2 & Hd & Hel) Heq.
    pose proof Heq as Heq0. apply presup_exp_eq in Heq as (_ & HM' & _).
    split; [assumption | split; [assumption |]].
    exists k0, A1, N1, N2. split; [exact Hd |].
    eapply ga_eq_elem_conv_term; eassumption.
  - intros Δ A Δ' τ (k & A1 & N1 & N2 & Hd) Hτ. exists k, {{{ A1[τ] }}}, {{{ N1[τ] }}}, {{{ N2[τ] }}}.
    eapply ga_eq_data_mono; eassumption.
  - intros Δ M A m Δ' τ (HM & HR & k0 & A1 & N1 & N2 & Hd & Hel) Hτ.
    split; [eapply wf_exp_sub; [eapply weakening_sub; eassumption | assumption] | split; [assumption |]].
    exists k0, {{{ A1[τ] }}}, {{{ N1[τ] }}}, {{{ N2[τ] }}}. split; [eapply ga_eq_data_mono; eassumption |].
    eapply ga_eq_elem_mono; eassumption.
Qed.

(* ======== GlueCoreR.v ======== *)
(* Team GA, sub-team R: escape / reflection lemmas *)
From Stdlib Require Import Lia PeanoNat.
Generalizable All Variables.

(* ---------------- helpers ---------------- *)
Lemma ga_ctx_ext : forall Δ A k, {{ Δ ⊢ A : Type@k }} -> {{ ⊢ Δ, A }}.
Proof.
  intros * H. pose proof (presup_exp _ _ _ H) as [? _]. eapply wf_ctx_extend; eassumption.
Qed.

(* codomain equality in the extended context *)
Lemma ga_codom_eq : forall Δ A1 B1 B' k k'',
    {{ Δ, A1 ⊢ B1 : Type@k }} -> {{ Δ, A1 ⊢ B1[Wk,,#0] ≈ B' : Type@k'' }} ->
    {{ Δ, A1 ⊢ B1 ≈ B' : Type@(max k k'') }}.
Proof.
  intros * HB H.
  eapply wf_exp_eq_trans.
  - eapply glu_exp_eq_cumu; [eapply wf_exp_eq_sym; eapply ga_typ_wk_var0; exact HB | lia].
  - eapply glu_exp_eq_cumu; [exact H | lia].
Qed.

Lemma ga_typ_ext_sub_gen : forall Γ τ Δ' σ Δ A B N k,
    {{ Γ ⊢s τ : Δ' }} -> {{ Δ' ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Δ, A ⊢ B : Type@k }} -> {{ Δ' ⊢ N : A[σ] }} ->
    {{ Γ ⊢ B[σ,,N][τ] ≈ B[σ∘τ,,N[τ]] : Type@k }}.
Proof.
  intros * Ht Hs HA HB HN.
  assert (HE : {{ Δ' ⊢s σ,,N : Δ, A }}) by (eapply wf_sub_extend; eassumption).
  eapply wf_exp_eq_trans.
  - eapply ga_typ_sub_comp; eassumption.
  - eapply ga_typ_eq_sub_sub; [| exact HB].
    eapply wf_sub_eq_extend_compose; eassumption.
Qed.

Lemma ga_app_sub_cong : forall Γ σ Δ A B X X' N N' k,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Δ, A ⊢ B : Type@k }} ->
    {{ Γ ⊢ X ≈ X' : (Π A B)[σ] }} -> {{ Γ ⊢ N ≈ N' : A[σ] }} -> {{ Γ ⊢ X N ≈ X' N' : B[σ,,N] }}.
Proof.
  intros * Hs HA HB HX HN.
  assert (HAs : {{ Γ ⊢ A[σ] : Type@k }}) by (eapply ga_typ_sub; eassumption).
  assert (HBs : {{ Γ, A[σ] ⊢ B[q σ] : Type@k }})
    by (eapply ga_typ_sub; [eapply ga_sub_q; eassumption | eassumption]).
  pose proof (presup_exp_eq _ _ _ _ HN) as [HN1 _].
  eapply exp_eq_conv.
  - eapply wf_exp_eq_app_cong; [exact HAs | exact HBs | | exact HN].
    eapply exp_eq_conv; [exact HX |].
    eapply wf_exp_eq_pi_sub; eassumption.
  - eapply ga_typ_q_ext1; eassumption.
Qed.

(* A ≈ Π A1 B1 gives A[τ] ≈ Π A1[τ] B1[q τ] *)
Lemma ga_pi_sub_eq : forall Δ A A1 B1 k Δ' τ,
    {{ Δ ⊢ A ≈ Π A1 B1 : Type@k }} -> {{ Δ ⊢ A1 : Type@k }} -> {{ Δ, A1 ⊢ B1 : Type@k }} -> {{ Δ' ⊢s τ : Δ }} ->
    {{ Δ' ⊢ A[τ] ≈ Π A1[τ] B1[q τ] : Type@k }}.
Proof.
  intros * HA HA1 HB1 Ht.
  eapply wf_exp_eq_trans; [eapply ga_typ_eq_sub; eassumption |].
  eapply wf_exp_eq_pi_sub; eassumption.
Qed.

Lemma ga_sigma_sub_eq : forall Δ A A1 B1 k Δ' τ,
    {{ Δ ⊢ A ≈ Σ A1 B1 : Type@k }} -> {{ Δ ⊢ A1 : Type@k }} -> {{ Δ, A1 ⊢ B1 : Type@k }} -> {{ Δ' ⊢s τ : Δ }} ->
    {{ Δ' ⊢ A[τ] ≈ Σ A1[τ] B1[q τ] : Type@k }}.
Proof.
  intros * HA HA1 HB1 Ht.
  eapply wf_exp_eq_trans; [eapply ga_typ_eq_sub; eassumption |].
  eapply wf_exp_eq_sigma_sub; eassumption.
Qed.

Lemma ga_sigma_conv : forall Δ M A A1 B1 k,
    {{ Δ ⊢ M : A }} -> {{ Δ ⊢ A ≈ Σ A1 B1 : Type@k }} -> {{ Δ ⊢ M : Σ A1 B1 }}.
Proof. intros. eapply exp_conv; eassumption. Qed.

(* ---------------- escape ---------------- *)
Lemma ga_pi_eta_esc : forall Δ M A A1 B1 A' M'' k k',
    {{ Δ ⊢ M : A }} -> {{ Δ ⊢ A ≈ Π A1 B1 : Type@k }} -> {{ Δ ⊢ A1 : Type@k }} -> {{ Δ, A1 ⊢ B1 : Type@k }} ->
    {{ Δ ⊢ A1 ≈ A' : Type@k' }} -> {{ Δ, A1 ⊢ M[Wk] #0 ≈ M'' : B1[Wk,,#0] }} ->
    {{ Δ ⊢ M ≈ λ A' M'' : A }}.
Proof.
  intros * HM HA HA1 HB1 HA' HM''.
  assert (HM1 : {{ Δ ⊢ M : Π A1 B1 }}) by (eapply exp_conv; eassumption).
  eapply exp_eq_conv; [| eapply wf_exp_eq_sym; exact HA].
  eapply wf_exp_eq_trans.
  - eapply wf_exp_eq_pi_eta; eassumption.
  - eapply wf_exp_eq_fn_cong.
    + eapply glu_exp_cumu; [exact HA1 | instantiate (1 := max k k'); lia].
    + eapply glu_exp_eq_cumu; [exact HA' | lia].
    + eapply exp_eq_conv; [exact HM'' |].
      eapply ga_typ_wk_var0; exact HB1.
Qed.

Lemma ga_pi_typ_esc : forall Δ A A1 B1 A' B' k k' k'',
    {{ Δ ⊢ A ≈ Π A1 B1 : Type@k }} -> {{ Δ ⊢ A1 : Type@k }} -> {{ Δ, A1 ⊢ B1 : Type@k }} ->
    {{ Δ ⊢ A1 ≈ A' : Type@k' }} -> {{ Δ, A1 ⊢ B1[Wk,,#0] ≈ B' : Type@k'' }} ->
    exists kk, {{ Δ ⊢ A ≈ Π A' B' : Type@kk }}.
Proof.
  intros * HA HA1 HB1 HA' HB'.
  exists (max k (max k' k'')).
  eapply wf_exp_eq_trans.
  - eapply glu_exp_eq_cumu; [exact HA | lia].
  - eapply wf_exp_eq_pi_cong.
    + eapply glu_exp_cumu; [exact HA1 | lia].
    + eapply glu_exp_eq_cumu; [exact HA' | lia].
    + eapply glu_exp_eq_cumu; [eapply ga_codom_eq; eassumption | lia].
Qed.

Lemma ga_sigma_typ_esc : forall Δ A A1 B1 A' B' k k' k'',
    {{ Δ ⊢ A ≈ Σ A1 B1 : Type@k }} -> {{ Δ ⊢ A1 : Type@k }} -> {{ Δ, A1 ⊢ B1 : Type@k }} ->
    {{ Δ ⊢ A1 ≈ A' : Type@k' }} -> {{ Δ, A1 ⊢ B1[Wk,,#0] ≈ B' : Type@k'' }} ->
    exists kk, {{ Δ ⊢ A ≈ Σ A' B' : Type@kk }}.
Proof.
  intros * HA HA1 HB1 HA' HB'.
  exists (max k (max k' k'')).
  eapply wf_exp_eq_trans.
  - eapply glu_exp_eq_cumu; [exact HA | lia].
  - eapply wf_exp_eq_sigma_cong.
    + eapply glu_exp_cumu; [exact HA1 | lia].
    + eapply glu_exp_eq_cumu; [exact HA' | lia].
    + eapply glu_exp_eq_cumu; [eapply ga_codom_eq; eassumption | lia].
Qed.

Lemma ga_sigma_pair_esc : forall Δ M A A1 B1 A' B' M' N' k k' k'',
    {{ Δ ⊢ M : A }} -> {{ Δ ⊢ A ≈ Σ A1 B1 : Type@k }} -> {{ Δ ⊢ A1 : Type@k }} -> {{ Δ, A1 ⊢ B1 : Type@k }} ->
    {{ Δ ⊢ A1 ≈ A' : Type@k' }} -> {{ Δ, A1 ⊢ B1[Wk,,#0] ≈ B' : Type@k'' }} ->
    {{ Δ ⊢ fst M ≈ M' : A1 }} -> {{ Δ ⊢ snd M ≈ N' : B1[Id,,fst M] }} ->
    {{ Δ ⊢ M ≈ ⟨ M' : A' ; N' : B' ⟩ : A }}.
Proof.
  intros * HM HA HA1 HB1 HA' HB' HF HS.
  assert (HM1 : {{ Δ ⊢ M : Σ A1 B1 }}) by (eapply exp_conv; eassumption).
  eapply exp_eq_conv; [| eapply wf_exp_eq_sym; exact HA].
  eapply wf_exp_eq_trans.
  - eapply wf_exp_eq_sigma_eta; eassumption.
  - eapply wf_exp_eq_pair_cong.
    + eapply glu_exp_cumu; [exact HA1 | instantiate (1 := max k (max k' k'')); lia].
    + eapply glu_exp_eq_cumu; [exact HA' | lia].
    + eapply glu_exp_eq_cumu; [eapply ga_codom_eq; eassumption | lia].
    + exact HF.
    + exact HS.
Qed.

Lemma ga_eq_typ_esc : forall Δ A A1 M1 M2 A' M1' M2' k k',
    {{ Δ ⊢ A ≈ Eq A1 M1 M2 : Type@k }} -> {{ Δ ⊢ A1 : Type@k }} -> {{ Δ ⊢ M1 : A1 }} -> {{ Δ ⊢ M2 : A1 }} ->
    {{ Δ ⊢ A1 ≈ A' : Type@k' }} -> {{ Δ ⊢ M1 ≈ M1' : A1 }} -> {{ Δ ⊢ M2 ≈ M2' : A1 }} ->
    exists kk, {{ Δ ⊢ A ≈ Eq A' M1' M2' : Type@kk }}.
Proof.
  intros * HA HA1 HM1 HM2 HA' H1 H2.
  exists (max k k').
  eapply wf_exp_eq_trans.
  - eapply glu_exp_eq_cumu; [exact HA | lia].
  - eapply wf_exp_eq_eq_cong.
    + eapply glu_exp_eq_cumu; [exact HA' | lia].
    + exact H1.
    + exact H2.
Qed.

Lemma ga_refl_esc : forall Δ M A A1 N A' N' k k',
    {{ Δ ⊢ M ≈ refl A1 N : Eq A1 N N }} -> {{ Δ ⊢ A ≈ Eq A1 N N : Type@k }} -> {{ Δ ⊢ A1 : Type@k }} -> {{ Δ ⊢ N : A1 }} ->
    {{ Δ ⊢ A1 ≈ A' : Type@k' }} -> {{ Δ ⊢ N ≈ N' : A1 }} ->
    {{ Δ ⊢ M ≈ refl A' N' : A }}.
Proof.
  intros * HM HA HA1 HN HA' HN'.
  eapply exp_eq_conv; [| eapply wf_exp_eq_sym; exact HA].
  eapply wf_exp_eq_trans; [exact HM |].
  eapply wf_exp_eq_refl_cong; eassumption.
Qed.

(* ---------------- reflection ---------------- *)
Lemma ga_app_typing : forall Δ M A A1 B1 k Δ' τ N,
    {{ Δ ⊢ M : A }} -> {{ Δ ⊢ A ≈ Π A1 B1 : Type@k }} -> {{ Δ ⊢ A1 : Type@k }} -> {{ Δ, A1 ⊢ B1 : Type@k }} ->
    {{ Δ' ⊢w τ : Δ }} -> {{ Δ' ⊢ N : A1[τ] }} -> {{ Δ' ⊢ M[τ] N : B1[τ,,N] }}.
Proof.
  intros * HM HA HA1 HB1 Hw HN.
  pose proof (weakening_sub _ _ _ Hw) as Ht.
  assert (HMs : {{ Δ' ⊢ M[τ] : Π A1[τ] B1[q τ] }}).
  { eapply exp_conv; [eapply wf_exp_sub; eassumption |].
    eapply ga_pi_sub_eq; eassumption. }
  eapply exp_conv.
  - eapply wf_app; [eapply ga_typ_sub; eassumption | eapply ga_typ_sub; [eapply ga_sub_q; eassumption | eassumption] | exact HMs | exact HN].
  - eapply ga_typ_q_ext1; eassumption.
Qed.

Lemma ga_reflect_app : forall Δ M A A1 B1 k Δ' τ N Δ'' τ'' L1 N0,
    {{ Δ ⊢ M : A }} -> {{ Δ ⊢ A ≈ Π A1 B1 : Type@k }} -> {{ Δ ⊢ A1 : Type@k }} -> {{ Δ, A1 ⊢ B1 : Type@k }} ->
    {{ Δ' ⊢w τ : Δ }} -> {{ Δ' ⊢ N : A1[τ] }} -> {{ Δ'' ⊢w τ'' : Δ' }} ->
    {{ Δ'' ⊢ M[τ∘τ''] ≈ L1 : A[τ∘τ''] }} -> {{ Δ'' ⊢ N[τ''] ≈ N0 : A1[τ][τ''] }} ->
    {{ Δ'' ⊢ (M[τ] N)[τ''] ≈ L1 N0 : B1[τ,,N][τ''] }}.
Proof.
  intros * HM HA HA1 HB1 Hw HN Hw'' HL HN0.
  pose proof (weakening_sub _ _ _ Hw) as Ht.
  pose proof (weakening_sub _ _ _ Hw'') as Ht''.
  assert (Htt : {{ Δ'' ⊢s τ∘τ'' : Δ }}) by (eapply wf_sub_compose; eassumption).
  assert (HA1s : {{ Δ' ⊢ A1[τ] : Type@k }}) by (eapply ga_typ_sub; eassumption).
  assert (HB1s : {{ Δ', A1[τ] ⊢ B1[q τ] : Type@k }})
    by (eapply ga_typ_sub; [eapply ga_sub_q; eassumption | eassumption]).
  assert (HMs : {{ Δ' ⊢ M[τ] : Π A1[τ] B1[q τ] }}).
  { eapply exp_conv; [eapply wf_exp_sub; eassumption |].
    eapply ga_pi_sub_eq; eassumption. }
  (* the type conversion A[τ∘τ''] ≈ (Π A1[τ] B1[q τ])[τ''] *)
  assert (HT : {{ Δ'' ⊢ A[τ∘τ''] ≈ (Π A1[τ] B1[q τ])[τ''] : Type@k }}).
  { eapply wf_exp_eq_trans; [eapply ga_typ_eq_sub; [exact Htt | exact HA] |].
    eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym; eapply ga_typ_sub_comp; [exact Ht'' | exact Ht | eapply wf_pi; eassumption] |].
    eapply ga_typ_eq_sub; [exact Ht'' |].
    eapply wf_exp_eq_pi_sub; eassumption. }
  assert (HX : {{ Δ'' ⊢ M[τ][τ''] ≈ L1 : (Π A1[τ] B1[q τ])[τ''] }}).
  { eapply exp_eq_conv; [| exact HT].
    eapply wf_exp_eq_trans; [| exact HL].
    eapply ga_exp_sub_comp; eassumption. }
  pose proof (ga_app_sub_cong _ _ _ _ _ _ _ _ _ _ Ht'' HA1s HB1s HX HN0) as H1.
  pose proof (wf_exp_eq_app_sub _ _ _ _ _ _ _ _ Ht'' HA1s HB1s HMs HN) as H2.
  pose proof (presup_exp_eq _ _ _ _ HN0) as [HNl _].
  eapply exp_eq_conv.
  - eapply wf_exp_eq_trans; [exact H2 | exact H1].
  - eapply wf_exp_eq_trans.
    + eapply ga_typ_q_ext; [exact Ht'' | exact Ht | exact HA1 | exact HB1 | ].
      exact HNl.
    + eapply wf_exp_eq_sym. eapply ga_typ_ext_sub_gen; eassumption.
Qed.

Lemma ga_fst_typing : forall Δ M A A1 B1 k, {{ Δ ⊢ M : A }} -> {{ Δ ⊢ A ≈ Σ A1 B1 : Type@k }} -> {{ Δ ⊢ A1 : Type@k }} -> {{ Δ, A1 ⊢ B1 : Type@k }} ->
    {{ Δ ⊢ fst M : A1 }}.
Proof.
  intros * HM HA HA1 HB1.
  eapply wf_fst; [exact HA1 | exact HB1 |]. eapply ga_sigma_conv; eassumption.
Qed.

Lemma ga_snd_typing : forall Δ M A A1 B1 k, {{ Δ ⊢ M : A }} -> {{ Δ ⊢ A ≈ Σ A1 B1 : Type@k }} -> {{ Δ ⊢ A1 : Type@k }} -> {{ Δ, A1 ⊢ B1 : Type@k }} ->
    {{ Δ ⊢ snd M : B1[Id,,fst M] }}.
Proof.
  intros * HM HA HA1 HB1.
  eapply wf_snd; [exact HA1 | exact HB1 |]. eapply ga_sigma_conv; eassumption.
Qed.

Lemma ga_reflect_fst : forall Δ M A A1 B1 k Δ' τ L,
    {{ Δ ⊢ M : A }} -> {{ Δ ⊢ A ≈ Σ A1 B1 : Type@k }} -> {{ Δ ⊢ A1 : Type@k }} -> {{ Δ, A1 ⊢ B1 : Type@k }} ->
    {{ Δ' ⊢w τ : Δ }} -> {{ Δ' ⊢ M[τ] ≈ L : A[τ] }} -> {{ Δ' ⊢ (fst M)[τ] ≈ fst L : A1[τ] }}.
Proof.
  intros * HM HA HA1 HB1 Hw HL.
  pose proof (weakening_sub _ _ _ Hw) as Ht.
  assert (HM1 : {{ Δ ⊢ M : Σ A1 B1 }}) by (eapply ga_sigma_conv; eassumption).
  eapply wf_exp_eq_trans.
  - eapply wf_exp_eq_fst_sub; eassumption.
  - eapply wf_exp_eq_fst_cong.
    + eapply ga_typ_sub; eassumption.
    + eapply ga_typ_sub; [eapply ga_sub_q; eassumption | eassumption].
    + eapply exp_eq_conv; [exact HL |].
      eapply ga_sigma_sub_eq; eassumption.
Qed.

Lemma ga_reflect_snd : forall Δ M A A1 B1 k Δ' τ L,
    {{ Δ ⊢ M : A }} -> {{ Δ ⊢ A ≈ Σ A1 B1 : Type@k }} -> {{ Δ ⊢ A1 : Type@k }} -> {{ Δ, A1 ⊢ B1 : Type@k }} ->
    {{ Δ' ⊢w τ : Δ }} -> {{ Δ' ⊢ M[τ] ≈ L : A[τ] }} -> {{ Δ' ⊢ (snd M)[τ] ≈ snd L : B1[Id,,fst M][τ] }}.
Proof.
  intros * HM HA HA1 HB1 Hw HL.
  pose proof (weakening_sub _ _ _ Hw) as Ht.
  assert (HM1 : {{ Δ ⊢ M : Σ A1 B1 }}) by (eapply ga_sigma_conv; eassumption).
  assert (HA1s : {{ Δ' ⊢ A1[τ] : Type@k }}) by (eapply ga_typ_sub; eassumption).
  assert (HB1s : {{ Δ', A1[τ] ⊢ B1[q τ] : Type@k }})
    by (eapply ga_typ_sub; [eapply ga_sub_q; eassumption | eassumption]).
  assert (HL' : {{ Δ' ⊢ M[τ] ≈ L : Σ A1[τ] B1[q τ] }}).
  { eapply exp_eq_conv; [exact HL |]. eapply ga_sigma_sub_eq; eassumption. }
  pose proof (presup_exp_eq _ _ _ _ HL') as [HMs _].
  assert (HF : {{ Δ' ⊢ fst (M[τ]) : A1[τ] }}) by (eapply wf_fst; eassumption).
  (* type of the result *)
  assert (HT : {{ Δ' ⊢ B1[Id,,fst M][τ] ≈ B1[τ,,fst (M[τ])] : Type@k }}).
  { eapply wf_exp_eq_trans.
    - eapply ga_typ_ext_sub; [exact Ht | exact HB1 | eapply wf_fst; eassumption].
    - eapply ga_typ_sub_ext_cong; [exact Ht | exact HB1 |].
      eapply wf_exp_eq_fst_sub; eassumption. }
  eapply exp_eq_conv; [| eapply wf_exp_eq_sym; exact HT].
  eapply wf_exp_eq_trans.
  - eapply wf_exp_eq_snd_sub; eassumption.
  - eapply exp_eq_conv.
    + eapply wf_exp_eq_snd_cong; [exact HA1s | exact HB1s | exact HL'].
    + eapply ga_typ_q_ext1; eassumption.
Qed.

(* ======== GlueCoreC2.v ======== *)
(* Core glue lemmas (team GA), part C2: closure, mono, conv of glued predicates. *)
From Stdlib Require Import Lia List Relations.Relation_Definitions Arith.Wf_nat Arith.PeanoNat.
Generalizable All Variables.

Lemma ga_glu_closed : forall i R P El a, glu_univ_elem i R P El a -> ga_closed P El.
Proof.
  intros i R P El a H.
  revert i R P El a H.
  refine (ga_glu_ind (fun _ _ P El _ => ga_closed P El) _ _ _ _ _ _).
  - intros i j R P El Hj HR HP HE HQ. eapply ga_closed_equiv; [eapply ga_closed_univ; intros; eapply HQ; eassumption | apply ga_tpe_sym; eassumption | apply ga_epe_sym; eassumption].
  - intros i R P El HR HP HE. eapply ga_closed_equiv; [eapply ga_closed_nat | apply ga_tpe_sym; eassumption | apply ga_epe_sym; eassumption].
  - intros i a ρ B R P El IR IP IEl OR OP OEl Hper HGd HQd Hex Hfam HP HE.
    eapply ga_closed_equiv; [| apply ga_tpe_sym; eassumption | apply ga_epe_sym; eassumption].
    eapply ga_closed_pi; [exact HQd | | ].
    + intros c (Δ & N & A0 & m & HN & ->).
      pose proof (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ HGd HN) as HIR.
      destruct (Hex _ HIR) as (b & Hb). destruct (Hfam _ _ HIR Hb) as [_ HQ]. exact HQ.
    + intros Δ M A m HN. eapply glu_univ_elem_elem_typ; eassumption.
  - intros i a ρ B R P El IR IP IEl OR OP OEl Hper HGd HQd Hex Hfam HP HE.
    eapply ga_closed_equiv; [| apply ga_tpe_sym; eassumption | apply ga_epe_sym; eassumption].
    eapply ga_closed_sigma; [exact HQd | | ].
    + intros c (Δ & N & A0 & m & HN & ->).
      pose proof (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ HGd HN) as HIR.
      destruct (Hex _ HIR) as (b & Hb). destruct (Hfam _ _ HIR Hb) as [_ HQ]. exact HQ.
    + intros Δ M A m HN. eapply glu_univ_elem_elem_typ; eassumption.
  - intros i a m1 m2 R P El IR IP IEl Hper HGd HQd HP HE.
    eapply ga_closed_equiv; [| apply ga_tpe_sym; eassumption | apply ga_epe_sym; eassumption].
    eapply ga_closed_eq; [exact HQd |].
    intros Δ M A m HN. eapply glu_univ_elem_elem_typ; eassumption.
  - intros i a b R P El Hb HR HP HE. eapply ga_closed_equiv; [eapply ga_closed_ne | apply ga_tpe_sym; eassumption | apply ga_epe_sym; eassumption].
Qed.

Lemma glu_univ_elem_typ_conv : forall i R P El a Δ A A' k,
    glu_univ_elem i R P El a -> P Δ A -> {{ Δ ⊢ A ≈ A' : Type@k }} -> P Δ A'.
Proof. intros. destruct (ga_glu_closed _ _ _ _ _ H) as (X1 & _). eapply X1; eassumption. Qed.
Lemma glu_univ_elem_exp_conv_typ : forall i R P El a Δ M A A' m k,
    glu_univ_elem i R P El a -> El Δ M A m -> {{ Δ ⊢ A ≈ A' : Type@k }} -> El Δ M A' m.
Proof. intros. destruct (ga_glu_closed _ _ _ _ _ H) as (_ & X1 & _). eapply X1; eassumption. Qed.
Lemma glu_univ_elem_exp_conv : forall i R P El a Δ M M' A m,
    glu_univ_elem i R P El a -> El Δ M A m -> {{ Δ ⊢ M ≈ M' : A }} -> El Δ M' A m.
Proof. intros. destruct (ga_glu_closed _ _ _ _ _ H) as (_ & _ & X1 & _). eapply X1; eassumption. Qed.
Lemma glu_univ_elem_typ_mono : forall i R P El a Δ A Δ' τ,
    glu_univ_elem i R P El a -> P Δ A -> {{ Δ' ⊢w τ : Δ }} -> P Δ' {{{ A[τ] }}}.
Proof. intros. destruct (ga_glu_closed _ _ _ _ _ H) as (_ & _ & _ & X1 & _). eapply X1; eassumption. Qed.
Lemma glu_univ_elem_exp_mono : forall i R P El a Δ M A m Δ' τ,
    glu_univ_elem i R P El a -> El Δ M A m -> {{ Δ' ⊢w τ : Δ }} -> El Δ' {{{ M[τ] }}} {{{ A[τ] }}} m.
Proof. intros. destruct (ga_glu_closed _ _ _ _ _ H) as (_ & _ & _ & _ & X1). eapply X1; eassumption. Qed.

(* ======== GlueCoreC3.v ======== *)
(* Core glue lemmas (team GA), part C3: escape and reflection. *)
From Stdlib Require Import Lia List Relations.Relation_Definitions Arith.Wf_nat Arith.PeanoNat.
Generalizable All Variables.

Lemma ga_var_clause : forall Δ A k, {{ Δ ⊢ A : Type@k }} ->
    glu_ne_clause {{{ Δ, A }}} {{{ #0 }}} {{{ A[Wk] }}} (d_var (length Δ)).
Proof.
  intros Δ A k HA Δ' τ Hτ.
  assert (Hlk : {{ #0 : A[Wk] ∈ Δ, A }}) by constructor.
  pose proof (weakening_var _ _ _ _ _ Hτ Hlk) as Heq. simpl in Heq.
  exists (ne_var (length Δ' - length Δ - 1)). split.
  - apply read_ne_var.
  - replace (length Δ' - length Δ - 1) with (length Δ' - S (length Δ)) by lia. exact Heq.
Qed.

Lemma ga_ne_id : forall Δ M A c, {{ Δ ⊢ M : A }} -> glu_ne_clause Δ M A c ->
    exists L, {{ Rne c in (length Δ) ↘ L }} /\ {{ Δ ⊢ M ≈ L : A }}.
Proof.
  intros Δ M A c HM H. pose proof (presup_exp _ _ _ HM) as [HΔ [k HA]].
  destruct (H Δ {{{ Id }}} (weakening_id _ HΔ)) as (L & HL & Heq). exists L. split; [exact HL |].
  eapply wf_exp_eq_trans; [apply wf_exp_eq_sym; apply wf_exp_eq_sub_id; exact HM |].
  eapply exp_eq_conv; [exact Heq |]. eapply ga_typ_sub_id. exact HA.
Qed.

Lemma ga_nat_escape : forall Δ M m, glu_nat Δ M m ->
    exists W, {{ Rnf ⇓ ℕ m in (length Δ) ↘ W }} /\ {{ Δ ⊢ M ≈ W : ℕ }}.
Proof.
  intros Δ M m H. induction H.
  - exists nf_zero. split; [apply read_nf_zero | assumption].
  - destruct IHglu_nat as (W & HW & Heq). exists (nf_succ W). split; [apply read_nf_succ; assumption |].
    eapply wf_exp_eq_trans; [eassumption |]. apply wf_exp_eq_succ_cong. assumption.
  - destruct (ga_ne_id _ _ _ _ H H0) as (L & HL & Heq). exists (nf_neut L). split; [apply read_nf_nat_neut; assumption | assumption].
Qed.

Definition ga_QE (a : domain) (P : typ_pred) (El : glu_exp_pred) : Prop :=
  (forall Δ A, P Δ A -> exists W k, {{ Rtyp a in (length Δ) ↘ W }} /\ {{ Δ ⊢ A ≈ W : Type@k }}) /\
  (forall Δ M A m, El Δ M A m -> exists W, {{ Rnf ⇓ a m in (length Δ) ↘ W }} /\ {{ Δ ⊢ M ≈ W : A }}) /\
  (forall Δ M A c, P Δ A -> per_bot c c -> {{ Δ ⊢ M : A }} -> glu_ne_clause Δ M A c -> El Δ M A (d_neut a c)).

Lemma ga_QE_nat : forall R P El, rel_equiv R per_nat -> typ_pred_equiv P nat_glu_typ_pred ->
    exp_pred_equiv El (nat_glu_exp_pred R) -> ga_QE d_nat P El.
Proof.
  intros R P El HR HP HE. refine (conj _ (conj _ _)).
  - intros Δ A HPA. apply HP in HPA as (k & Heq). exists nf_nat, k. split; [apply read_typ_nat | assumption].
  - intros Δ M A m HEl. apply HE in HEl as (HM & HRm & (k & HA) & Hn).
    destruct (ga_nat_escape _ _ _ Hn) as (W & HW & Heq). exists W. split; [assumption |].
    eapply exp_eq_conv; [exact Heq | apply wf_exp_eq_sym; exact HA].
  - intros Δ M A c HPA Hc HM Hclause. apply HE. apply HP in HPA as (k & HA).
    split; [assumption | split; [| split; [exists k; assumption |]]].
    + apply HR. apply per_nat_neut. assumption.
    + apply glu_nat_neut.
      * eapply exp_conv; eassumption.
      * eapply ga_ne_conv_typ; eassumption.
Qed.

Lemma ga_QE_neut : forall a b R P El, per_bot b b -> rel_equiv R per_ne -> typ_pred_equiv P (ne_glu_typ_pred b) ->
    exp_pred_equiv El (ne_glu_exp_pred b R) -> ga_QE (d_neut a b) P El.
Proof.
  intros a b R P El Hb HR HP HE. refine (conj _ (conj _ _)).
  - intros Δ A HPA. apply HP in HPA as (k & HA & Hcl).
    pose proof (presup_exp _ _ _ HA) as [HΔ _].
    destruct (Hcl Δ {{{ Id }}} (weakening_id _ HΔ)) as (L & HL & Heq).
    exists (nf_neut L), k. split; [apply read_typ_neut; assumption |].
    eapply wf_exp_eq_trans; [apply wf_exp_eq_sym; eapply ga_typ_sub_id; exact HA | exact Heq].
  - intros Δ M A m HEl. apply HE in HEl as (HM & HRm & HPA & a' & c' & -> & Hcl).
    destruct (ga_ne_id _ _ _ _ HM Hcl) as (L & HL & Heq). exists (nf_neut L). split; [apply read_nf_neut; assumption | assumption].
  - intros Δ M A c HPA Hc HM Hclause. apply HE.
    split; [assumption | split; [| split; [apply HP; assumption |]]].
    + apply HR. apply per_ne_intro. assumption.
    + exists (d_neut a b), c. split; [reflexivity | assumption].
Qed.

Lemma ga_QE_univ : forall j R P El,
    rel_equiv R (per_univ j) -> typ_pred_equiv P (univ_glu_typ_pred j) ->
    exp_pred_equiv El (univ_glu_exp_pred j R (glu_univ_elem j)) ->
    (forall R' P' El' m, glu_univ_elem j R' P' El' m -> ga_QE m P' El') ->
    ga_QE (d_univ j) P El.
Proof.
  intros j R P El HR HP HE HQ. refine (conj _ (conj _ _)).
  - intros Δ A HPA. apply HP in HPA as (k & Hle & Heq). exists (nf_typ j), k. split; [apply read_typ_univ | assumption].
  - intros Δ M A m HEl. apply HE in HEl as (HM & HRm & (k & Hle & HA) & R' & P' & El' & HG & HP' & Hs).
    destruct (HQ _ _ _ _ HG) as (HT & _ & _).
    destruct (HT _ _ HP') as (W & k' & HW & _).
    exists W. split; [apply read_nf_type; assumption |].
    assert (HMU : {{ Δ ⊢ M : Type@j }}) by (eapply exp_conv; eassumption).
    pose proof (presup_exp _ _ _ HM) as [HΔ _].
    pose proof (Hs Δ {{{ Id }}} W (weakening_id _ HΔ) HW) as Hs0.
    eapply exp_eq_conv; [| apply wf_exp_eq_sym; exact HA].
    eapply wf_exp_eq_trans; [apply wf_exp_eq_sym; apply wf_exp_eq_sub_id; exact HMU | exact Hs0].
  - intros Δ M A c HPA Hc HM Hclause. apply HP in HPA as (k & Hle & HA).
    assert (HMU : {{ Δ ⊢ M : Type@j }}) by (eapply exp_conv; eassumption).
    assert (HAU : forall Δ' τ, {{ Δ' ⊢w τ : Δ }} -> {{ Δ' ⊢ A[τ] ≈ Type@j : Type@k }}).
    { intros Δ' τ Hτ. eapply wf_exp_eq_trans; [eapply ga_typ_eq_sub; [eapply weakening_sub; eassumption | eassumption] |].
      eapply glu_exp_eq_cumu; [eapply ga_typ_u_sub; eapply weakening_sub; eassumption | assumption]. }
    assert (HR' : R (d_neut (d_univ j) c) (d_neut (d_univ j) c)).
    { apply HR. exists per_ne. apply per_univ_elem_neut_intro. assumption. }
    apply HE. split; [assumption | split; [assumption | split; [exists k; split; assumption |]]].
    exists per_ne, (ne_glu_typ_pred c), (ne_glu_exp_pred c per_ne).
    assert (HPc : ne_glu_typ_pred c Δ M).
    { exists j. split; [assumption |]. intros Δ' τ Hτ. destruct (Hclause _ _ Hτ) as (L & HL & Heq). exists L. split; [exact HL |].
      eapply exp_eq_conv; [exact Heq | apply HAU; assumption]. }
    split; [| split; [exact HPc |]].
    + apply glu_univ_elem_neut_intro; [assumption | intros; split; tauto | intros Δ0 A0; reflexivity | intros Δ0 M0 A0 m0; reflexivity].
    + intros Δ' τ W Hτ HW. inversion HW; subst.
      destruct (Hclause _ _ Hτ) as (L & HL & Heq).
      assert (L = B) by (eapply read_ne_det; eassumption). subst.
      eapply exp_eq_conv; [exact Heq | apply HAU; assumption].
Qed.

Lemma ga_per_bot_app : forall c a n, per_bot c c -> per_top (d_dom a n) (d_dom a n) ->
    per_bot (d_app c (d_dom a n)) (d_app c (d_dom a n)).
Proof.
  intros c a n Hc Hn s. destruct (Hc s) as (L1 & HL1 & _). destruct (Hn s) as (N0 & HN0 & _).
  exists (ne_app L1 N0). split; apply read_ne_app; assumption.
Qed.

Lemma ga_psd_var : forall i a ρ B IR IP IEl OR OP OEl F k A1 B1 Δ A,
    glu_univ_elem i IR IP IEl a -> ga_QE a IP IEl ->
    (forall c, IR c c -> exists b, {{ ⟦ B ⟧ ρ ↦ c ↘ b }}) ->
    (forall c b, IR c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> glu_univ_elem i (OR c) (OP c) (OEl c) b /\ ga_QE b (OP c) (OEl c)) ->
    pi_sigma_data IP IEl OP F k A1 B1 Δ A ->
    exists A' k' b,
      {{ Rtyp a in (length Δ) ↘ A' }} /\ {{ Δ ⊢ A1 ≈ A' : Type@k' }} /\
      IEl {{{ Δ, A1 }}} {{{ #0 }}} {{{ A1[Wk] }}} (d_neut a (d_var (length Δ))) /\
      {{ ⟦ B ⟧ ρ ↦ ^(d_neut a (d_var (length Δ))) ↘ b }} /\
      OP (d_neut a (d_var (length Δ))) {{{ Δ, A1 }}} {{{ B1[Wk,,#0] }}} /\
      ga_QE b (OP (d_neut a (d_var (length Δ)))) (OEl (d_neut a (d_var (length Δ)))).
Proof.
  intros i a ρ B IR IP IEl OR OP OEl F k A1 B1 Δ A HGd (HQ1 & HQ2 & HQ3) Hex Hfam (HA1 & HB1 & HAeq & Hkr).
  pose proof (presup_exp _ _ _ HA1) as [HΔ _].
  pose proof (wf_ctx_extend _ _ _ HΔ HA1) as HΔA.
  pose proof (weakening_wk_only _ _ HΔA) as HWk.
  destruct (Hkr Δ {{{ Id }}} (weakening_id _ HΔ)) as [HIP0 _].
  destruct (HQ1 _ _ HIP0) as (A' & k' & HW & Heq).
  destruct (Hkr _ _ HWk) as [HIP1 Hkr1].
  assert (HN : IEl {{{ Δ, A1 }}} {{{ #0 }}} {{{ A1[Wk] }}} (d_neut a (d_var (length Δ)))).
  { apply HQ3; [exact HIP1 | apply per_bot_var | | eapply ga_var_clause; exact HA1].
    eapply wf_vlookup; [exact HΔA | constructor]. }
  exists A', (Nat.max k k'). 
  pose proof (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ HGd HN) as HIR.
  destruct (Hex _ HIR) as (b & Hb).
  destruct (Hfam _ _ HIR Hb) as [_ HQb].
  exists b. refine (conj HW (conj _ (conj HN (conj Hb (conj _ HQb))))).
  - eapply wf_exp_eq_trans; [apply wf_exp_eq_sym; eapply glu_exp_eq_cumu; [eapply ga_typ_sub_id; exact HA1 | apply Nat.le_max_l] |].
    eapply glu_exp_eq_cumu; [exact Heq | apply Nat.le_max_r].
  - exact (Hkr1 _ _ HN).
Qed.

Lemma ga_QE_pi : forall i a ρ B R P El IR IP IEl OR OP OEl,
    per_univ_elem i R (d_pi a ρ B) (d_pi a ρ B) -> glu_univ_elem i IR IP IEl a -> ga_QE a IP IEl ->
    (forall c, IR c c -> exists b, {{ ⟦ B ⟧ ρ ↦ c ↘ b }}) ->
    (forall c b, IR c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> glu_univ_elem i (OR c) (OP c) (OEl c) b /\ ga_QE b (OP c) (OEl c)) ->
    typ_pred_equiv P (pi_glu_typ_pred IP IEl OP) -> exp_pred_equiv El (pi_glu_exp_pred R IP IEl OP OEl) ->
    ga_QE (d_pi a ρ B) P El.
Proof.
  intros i a ρ B R P El IR IP IEl OR OP OEl Hper HGd HQd Hex Hfam HP HE.
  pose proof HQd as (HQ1 & HQ2 & HQ3).
  refine (conj _ (conj _ _)).
  - intros Δ A HPA. apply HP in HPA as (k & A1 & B1 & Hd).
    destruct (ga_psd_var _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HGd HQd Hex Hfam Hd) as (A' & k' & b & HW & Heq & HN & Hb & HOPc & HQb).
    destruct (proj1 HQb _ _ HOPc) as (B' & k'' & HWB & HeqB).
    destruct Hd as (HA1 & HB1 & HAeq & _).
    destruct (ga_pi_typ_esc _ _ _ _ (nf_to_exp A') (nf_to_exp B') _ _ _ HAeq HA1 HB1 Heq HeqB) as (kk & Hkk).
    exists (nf_pi A' B'), kk. split; [| exact Hkk].
    eapply read_typ_pi; eassumption.
  - intros Δ M A m HEl. apply HE in HEl as (HM & HRm & k & A1 & B1 & Hd & Happ).
    destruct (ga_psd_var _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HGd HQd Hex Hfam Hd) as (A' & k' & b & HW & Heq & HN & Hb & HOPc & HQb).
    destruct Hd as (HA1 & HB1 & HAeq & Hkr).
    pose proof (presup_exp _ _ _ HA1) as [HΔ _].
    pose proof (weakening_wk_only _ _ (wf_ctx_extend _ _ _ HΔ HA1)) as HWk.
    destruct (Happ _ _ {{{ #0 }}} _ HWk HN) as (r & Hr & HO).
    destruct (proj1 (proj2 HQb) _ _ _ _ HO) as (M'' & HRn & HeqM).
    exists (nf_fn A' M''). split.
    + eapply read_nf_fn; eassumption.
    + eapply ga_pi_eta_esc; eassumption.
  - intros Δ M A c HPA Hc HM Hcl. apply HP in HPA as (k & A1 & B1 & Hd).
    pose proof (per_univ_elem_realize _ _ _ _ Hper) as (_ & _ & Hreal).
    apply HE. split; [assumption | split; [apply Hreal; assumption |]].
    exists k, A1, B1. split; [exact Hd |].
    pose proof Hd as (HA1 & HB1 & HAeq & Hkr).
    intros Δ' τ N c' Hτ HN.
    pose proof (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ HGd HN) as HIR.
    pose proof (glu_univ_elem_elem_typ _ _ _ _ _ _ _ _ _ HGd HN) as HNty.
    destruct (Hex _ HIR) as (b & Hb). destruct (Hfam _ _ HIR Hb) as [_ HQb].
    exists (d_neut b (d_app c (d_dom a c'))). split; [apply eval_app_neut; assumption |].
    pose proof (glu_univ_elem_per _ _ _ _ _ HGd) as Hpera.
    pose proof (per_univ_elem_realize _ _ _ _ Hpera) as (_ & Hrealtop & _).
    apply (proj2 (proj2 HQb)).
    + exact (proj2 (Hkr _ _ Hτ) _ _ HN).
    + apply ga_per_bot_app; [assumption | apply Hrealtop; assumption].
    + eapply ga_app_typing; try eassumption.
    + intros Δ'' τ'' Hτ''.
      destruct (Hcl _ {{{ τ∘τ'' }}} (weakening_compose _ _ _ _ _ Hτ'' Hτ)) as (L1 & HL1 & HeqL1).
      pose proof (glu_univ_elem_exp_mono _ _ _ _ _ _ _ _ _ _ _ HGd HN Hτ'') as HN2.
      destruct (proj1 (proj2 HQd) _ _ _ _ HN2) as (N0 & HRn & HeqN).
      exists (ne_app L1 N0). split; [apply read_ne_app; assumption |].
      eapply ga_reflect_app; try eassumption.
Qed.

Lemma ga_per_bot_fst : forall c, per_bot c c -> per_bot (d_fst c) (d_fst c).
Proof. intros c Hc s. destruct (Hc s) as (L & HL & _). exists (ne_fst L). split; apply read_ne_fst; assumption. Qed.
Lemma ga_per_bot_snd : forall c, per_bot c c -> per_bot (d_snd c) (d_snd c).
Proof. intros c Hc s. destruct (Hc s) as (L & HL & _). exists (ne_snd L). split; apply read_ne_snd; assumption. Qed.

Lemma ga_QE_sigma : forall i a ρ B R P El IR IP IEl OR OP OEl,
    per_univ_elem i R (d_sigma a ρ B) (d_sigma a ρ B) -> glu_univ_elem i IR IP IEl a -> ga_QE a IP IEl ->
    (forall c, IR c c -> exists b, {{ ⟦ B ⟧ ρ ↦ c ↘ b }}) ->
    (forall c b, IR c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> glu_univ_elem i (OR c) (OP c) (OEl c) b /\ ga_QE b (OP c) (OEl c)) ->
    typ_pred_equiv P (sigma_glu_typ_pred IP IEl OP) -> exp_pred_equiv El (sigma_glu_exp_pred R IP IEl OP OEl) ->
    ga_QE (d_sigma a ρ B) P El.
Proof.
  intros i a ρ B R P El IR IP IEl OR OP OEl Hper HGd HQd Hex Hfam HP HE.
  pose proof HQd as (HQ1 & HQ2 & HQ3).
  refine (conj _ (conj _ _)).
  - intros Δ A HPA. apply HP in HPA as (k & A1 & B1 & Hd).
    destruct (ga_psd_var _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HGd HQd Hex Hfam Hd) as (A' & k' & b & HW & Heq & HN & Hb & HOPc & HQb).
    destruct (proj1 HQb _ _ HOPc) as (B' & k'' & HWB & HeqB).
    destruct Hd as (HA1 & HB1 & HAeq & _).
    destruct (ga_sigma_typ_esc _ _ _ _ (nf_to_exp A') (nf_to_exp B') _ _ _ HAeq HA1 HB1 Heq HeqB) as (kk & Hkk).
    exists (nf_sigma A' B'), kk. split; [| exact Hkk].
    eapply read_typ_sigma; eassumption.
  - intros Δ M A m HEl. apply HE in HEl as (HM & HRm & k & A1 & B1 & Hd & m1 & m2 & Hp1 & Hp2 & HI1 & HO).
    destruct (ga_psd_var _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HGd HQd Hex Hfam Hd) as (A' & k' & b & HW & Heq & HN & Hb & HOPc & HQb).
    destruct (proj1 HQb _ _ HOPc) as (B' & k'' & HWB & HeqB).
    destruct Hd as (HA1 & HB1 & HAeq & Hkr).
    pose proof (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ HGd HI1) as HIR1.
    destruct (Hex _ HIR1) as (b' & Hb'). destruct (Hfam _ _ HIR1 Hb') as [_ HQb'].
    destruct (proj1 (proj2 HQd) _ _ _ _ HI1) as (M' & HRM & HeqM).
    destruct (proj1 (proj2 HQb') _ _ _ _ HO) as (N' & HRN & HeqN).
    exists (nf_pair M' A' N' B'). split.
    + eapply read_nf_sigma; eassumption.
    + eapply ga_sigma_pair_esc; eassumption.
  - intros Δ M A c HPA Hc HM Hcl. apply HP in HPA as (k & A1 & B1 & Hd).
    pose proof (per_univ_elem_realize _ _ _ _ Hper) as (_ & _ & Hreal).
    pose proof Hd as (HA1 & HB1 & HAeq & Hkr).
    pose proof (glu_univ_elem_per _ _ _ _ _ HGd) as Hpera.
    pose proof (per_univ_elem_realize _ _ _ _ Hpera) as (_ & _ & Hreala).
    pose proof (presup_exp _ _ _ HA1) as [HΔ _].
    destruct (ga_glu_closed _ _ _ _ _ HGd) as (CT & CE & _ & _ & _).
    assert (HIR1 : IR (d_neut a (d_fst c)) (d_neut a (d_fst c))) by (apply Hreala; apply ga_per_bot_fst; assumption).
    destruct (Hex _ HIR1) as (b & Hb). destruct (Hfam _ _ HIR1 Hb) as [_ HQb].
    apply HE. split; [assumption | split; [apply Hreal; assumption |]].
    exists k, A1, B1. split; [exact Hd |].
    exists (d_neut a (d_fst c)), (d_neut b (d_snd c)).
    split; [apply eval_fst_neut |]. split; [apply eval_snd_neut; assumption |].
    assert (HIP : IP Δ A1).
    { destruct (Hkr Δ {{{ Id }}} (weakening_id _ HΔ)) as [H1 _]. eapply CT; [exact H1 |]. eapply ga_typ_sub_id. exact HA1. }
    assert (HFst : IEl Δ {{{ fst M }}} A1 (d_neut a (d_fst c))).
    { apply HQ3; [exact HIP | apply ga_per_bot_fst; assumption | eapply ga_fst_typing; eassumption |].
      intros Δ' τ Hτ. destruct (Hcl _ _ Hτ) as (L & HL & Heq). exists (ne_fst L). split; [apply read_ne_fst; assumption |].
      eapply ga_reflect_fst; eassumption. }
    split; [exact HFst |].
    apply (proj2 (proj2 HQb)).
    + destruct (Hkr Δ {{{ Id }}} (weakening_id _ HΔ)) as [_ H2]. apply H2.
      eapply CE; [exact HFst |]. apply wf_exp_eq_sym. eapply ga_typ_sub_id. exact HA1.
    + apply ga_per_bot_snd; assumption.
    + eapply ga_snd_typing; eassumption.
    + intros Δ' τ Hτ. destruct (Hcl _ _ Hτ) as (L & HL & Heq). exists (ne_snd L). split; [apply read_ne_snd; assumption |].
      eapply ga_reflect_snd; eassumption.
Qed.

Lemma ga_QE_eq : forall i a m1 m2 R P El IR IP IEl,
    per_univ_elem i R (d_eq a m1 m2) (d_eq a m1 m2) -> glu_univ_elem i IR IP IEl a -> ga_QE a IP IEl ->
    typ_pred_equiv P (eq_glu_typ_pred IP IEl m1 m2) -> exp_pred_equiv El (eq_glu_exp_pred R IP IEl m1 m2) ->
    ga_QE (d_eq a m1 m2) P El.
Proof.
  intros i a m1 m2 R P El IR IP IEl Hper HGd HQd HP HE.
  pose proof HQd as (HQ1 & HQ2 & HQ3).
  refine (conj _ (conj _ _)).
  - intros Δ A HPA. apply HP in HPA as (k & A1 & M1 & M2 & (HA1 & HM1 & HM2 & HAeq & HIP & HI1 & HI2)).
    destruct (HQ1 _ _ HIP) as (A' & k' & HW & Heq).
    destruct (HQ2 _ _ _ _ HI1) as (M1' & HW1 & Heq1).
    destruct (HQ2 _ _ _ _ HI2) as (M2' & HW2 & Heq2).
    destruct (ga_eq_typ_esc _ _ _ _ _ (nf_to_exp A') (nf_to_exp M1') (nf_to_exp M2') _ _ HAeq HA1 HM1 HM2 Heq Heq1 Heq2) as (kk & Hkk).
    exists (nf_eq A' M1' M2'), kk. split; [| exact Hkk].
    eapply read_typ_eq; eassumption.
  - intros Δ M A m HEl. apply HE in HEl as (HM & HRm & k & A1 & M1 & M2 & (HA1 & HM1 & HM2 & HAeq & HIP & HI1 & HI2) & Hge).
    destruct (HQ1 _ _ HIP) as (A' & k' & HW & Heq).
    destruct Hge as [(N & n & -> & HIN & (k2 & HAeq2) & HMeq) | (a' & c & -> & Hcl)].
    + destruct (HQ2 _ _ _ _ HIN) as (N' & HWN & HeqN).
      exists (nf_refl A' N'). split; [eapply read_nf_refl; eassumption |].
      pose proof (glu_univ_elem_elem_typ _ _ _ _ _ _ _ _ _ HGd HIN) as HNty.
      eapply ga_refl_esc with (k := Nat.max k k2) (k' := k'); try eassumption.
      * eapply glu_exp_eq_cumu; [exact HAeq2 | apply Nat.le_max_r].
      * eapply glu_exp_cumu; [exact HA1 | apply Nat.le_max_l].
    + destruct (ga_ne_id _ _ _ _ HM Hcl) as (L & HL & HeqL).
      exists (nf_neut L). split; [apply read_nf_eq_neut; assumption | assumption].
  - intros Δ M A c HPA Hc HM Hcl. apply HP in HPA as (k & A1 & M1 & M2 & Hd).
    pose proof (per_univ_elem_realize _ _ _ _ Hper) as (_ & _ & Hreal).
    apply HE. split; [assumption | split; [apply Hreal; assumption |]].
    exists k, A1, M1, M2. split; [exact Hd |].
    right. exists (d_eq a m1 m2), c. split; [reflexivity | assumption].
Qed.

Lemma ga_glu_QE : forall i R P El a, glu_univ_elem i R P El a -> ga_QE a P El.
Proof.
  intros i R P El a H. revert i R P El a H.
  refine (ga_glu_ind (fun _ _ P El a => ga_QE a P El) _ _ _ _ _ _).
  - intros i j R P El Hj HR HP HE HQ. eapply ga_QE_univ; eassumption.
  - intros i R P El HR HP HE. eapply ga_QE_nat; eassumption.
  - intros i a ρ B R P El IR IP IEl OR OP OEl Hper HGd HQd Hex Hfam HP HE.
    eapply ga_QE_pi; eassumption.
  - intros i a ρ B R P El IR IP IEl OR OP OEl Hper HGd HQd Hex Hfam HP HE.
    eapply ga_QE_sigma; eassumption.
  - intros i a m1 m2 R P El IR IP IEl Hper HGd HQd HP HE. eapply ga_QE_eq; eassumption.
  - intros i a b R P El Hb HR HP HE. eapply ga_QE_neut; eassumption.
Qed.

Lemma glu_univ_elem_typ_escape : forall i R P El a Δ A,
    glu_univ_elem i R P El a -> P Δ A ->
    exists W k, {{ Rtyp a in (length Δ) ↘ W }} /\ {{ Δ ⊢ A ≈ W : Type@k }}.
Proof. intros. destruct (ga_glu_QE _ _ _ _ _ H) as (X & _). eapply X. eassumption. Qed.
Lemma glu_univ_elem_exp_escape : forall i R P El a Δ M A m,
    glu_univ_elem i R P El a -> El Δ M A m ->
    exists W, {{ Rnf ⇓ a m in (length Δ) ↘ W }} /\ {{ Δ ⊢ M ≈ W : A }}.
Proof. intros. destruct (ga_glu_QE _ _ _ _ _ H) as (_ & X & _). eapply X. eassumption. Qed.
Lemma glu_univ_elem_reflect : forall i R P El a Δ M A c,
    glu_univ_elem i R P El a -> P Δ A -> per_bot c c -> {{ Δ ⊢ M : A }} ->
    (forall Δ' τ, {{ Δ' ⊢w τ : Δ }} -> exists L, {{ Rne c in (length Δ') ↘ L }} /\ {{ Δ' ⊢ M[τ] ≈ L : A[τ] }}) ->
    El Δ M A (d_neut a c).
Proof. intros. destruct (ga_glu_QE _ _ _ _ _ H) as (_ & _ & X). eapply X; eassumption. Qed.
Lemma glu_univ_elem_var : forall i R P El a Δ A,
    glu_univ_elem i R P El a -> P Δ A ->
    El (A :: Δ) {{{ #0 }}} {{{ A[Wk] }}} (d_neut a (d_var (length Δ))).
Proof.
  intros i R P El a Δ A H HP. destruct (glu_univ_elem_typ_wf _ _ _ _ _ _ _ H HP) as [k HA].
  pose proof (presup_exp _ _ _ HA) as [HΔ _].
  pose proof (weakening_wk_only _ _ (wf_ctx_extend _ _ _ HΔ HA)) as HWk.
  eapply glu_univ_elem_reflect; [exact H | | apply per_bot_var | | eapply ga_var_clause; exact HA].
  - eapply glu_univ_elem_typ_mono; eassumption.
  - eapply wf_vlookup; [eapply wf_ctx_extend; eassumption | constructor].
Qed.

Lemma glu_univ_elem_exp_per_conv : forall i R P El a Δ M M' A m m',
    glu_univ_elem i R P El a -> El Δ M A m -> El Δ M' A m' -> R m m' -> {{ Δ ⊢ M ≈ M' : A }}.
Proof.
  intros i R P El a Δ M M' A m m' HG H1 H2 HR.
  destruct (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ _ HG H1) as (W & HW & Heq).
  destruct (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ _ HG H2) as (W' & HW' & Heq').
  pose proof (per_univ_elem_realize _ _ _ _ (glu_univ_elem_per _ _ _ _ _ HG)) as (_ & Hrt & _).
  destruct (Hrt _ _ HR (length Δ)) as (N & HN & HN').
  assert (W = N) by (eapply read_nf_det; eassumption).
  assert (W' = N) by (eapply read_nf_det; eassumption). subst.
  eapply wf_exp_eq_trans; [exact Heq | apply wf_exp_eq_sym; exact Heq'].
Qed.

Lemma glu_univ_elem_typ_per_conv : forall i R a a' Δ A A',
    per_univ_elem i R a a' -> forall j R1 P1 El1, glu_univ_elem j R1 P1 El1 a -> forall k R2 P2 El2, glu_univ_elem k R2 P2 El2 a' ->
    P1 Δ A -> P2 Δ A' -> exists k', {{ Δ ⊢ A ≈ A' : Type@k' }}.
Proof.
  intros i R a a' Δ A A' Hper j R1 P1 El1 HG1 k R2 P2 El2 HG2 HP1 HP2.
  destruct (glu_univ_elem_typ_escape _ _ _ _ _ _ _ HG1 HP1) as (W & k1 & HW & Heq).
  destruct (glu_univ_elem_typ_escape _ _ _ _ _ _ _ HG2 HP2) as (W' & k2 & HW' & Heq').
  pose proof (per_univ_elem_realize _ _ _ _ Hper) as (Hrt & _ & _).
  destruct (Hrt (length Δ)) as (N & HN & HN').
  assert (W = N) by (eapply read_typ_det; eassumption).
  assert (W' = N) by (eapply read_typ_det; eassumption). subst.
  exists (Nat.max k1 k2). eapply wf_exp_eq_trans.
  - eapply glu_exp_eq_cumu; [exact Heq | apply Nat.le_max_l].
  - apply wf_exp_eq_sym. eapply glu_exp_eq_cumu; [exact Heq' | apply Nat.le_max_r].
Qed.

(* ======== GlueCoreG.v ======== *)
(* Team GA, sub-team G: glue for environments *)
From Stdlib Require Import Lia List PeanoNat Relations.Relation_Definitions.
Generalizable All Variables.

(* ============ trivial facts ============ *)
Lemma glu_ctx_sub : forall Δ σ Γ ρ, glu_ctx Δ σ Γ ρ -> {{ Δ ⊢s σ : Γ }}.
Proof. intros *; unfold glu_ctx; destruct Γ; simpl; intros [H _]; exact H. Qed.
Lemma glu_ctx_wf : forall Δ σ Γ ρ, glu_ctx Δ σ Γ ρ -> {{ ⊢ Δ }} /\ {{ ⊢ Γ }}.
Proof. intros * H. eapply presup_sub, glu_ctx_sub. exact H. Qed.
Lemma glu_ctx_nil : forall Δ σ ρ, {{ Δ ⊢s σ : ⋅ }} -> glu_ctx Δ σ nil ρ.
Proof. intros; unfold glu_ctx; simpl; split; [assumption | exact I]. Qed.
Lemma glu_ctx_cons_iff : forall Δ σ A Γ ρ, glu_ctx Δ σ (A :: Γ) ρ <->
    ({{ Δ ⊢s σ : Γ, A }} /\ glu_ctx Δ {{{ Wk∘σ }}} Γ (drop_env ρ) /\
     exists i R P El a, {{ ⟦ A ⟧ ^(drop_env ρ) ↘ a }} /\ glu_univ_elem i R P El a /\
       P Δ {{{ A[Wk∘σ] }}} /\ El Δ {{{ #0[σ] }}} {{{ A[Wk∘σ] }}} (ρ 0)).
Proof. intros; unfold glu_ctx; simpl; tauto. Qed.
Lemma glu_exp_wf : forall Γ M A, glu_exp Γ M A -> {{ Γ ⊢ M : A }}.
Proof. intros * H; apply H. Qed.
Lemma glu_sub_wf : forall Γ σ Δ, glu_sub Γ σ Δ -> {{ Γ ⊢s σ : Δ }}.
Proof. intros * H; apply H. Qed.
Lemma glu_subtyp_wf : forall Γ A A', glu_subtyp Γ A A' -> {{ Γ ⊢ A ⊆ A' }}.
Proof. intros * H; apply H. Qed.
Lemma glu_ctx_subtyp_wf : forall Γ Γ', glu_ctx_subtyp Γ Γ' -> {{ ⊢ Γ ⊆ Γ' }}.
Proof. intros * H; apply H. Qed.

(* ============ ctx_rel ============ *)
Lemma glu_ctx_ctx_rel : forall Δ σ Γ ρ, glu_ctx Δ σ Γ ρ -> ctx_rel Γ Γ ρ ρ.
Proof.
  intros Δ σ Γ. revert Δ σ. induction Γ as [|A Γ IH]; intros Δ σ ρ H.
  - exact I.
  - apply glu_ctx_cons_iff in H as (_ & H2 & i & R & P & El & a & Ha & Hg & HP & HE).
    simpl. split; [eapply IH; exact H2 |].
    exists i, R. split.
    + exists a, a. repeat split; [exact Ha | exact Ha | eapply glu_univ_elem_per; exact Hg].
    + eapply glu_univ_elem_elem_per; eassumption.
Qed.

(* ============ syntactic helpers ============ *)
Lemma ga_ty_wk_sub : forall Δ σ Γ B A k, {{ Δ ⊢s σ : Γ, B }} -> {{ Γ ⊢ A : Type@k }} ->
    {{ Δ ⊢ A[Wk][σ] ≈ A[Wk∘σ] : Type@k }}.
Proof.
  intros * Hs HA. pose proof (presup_sub _ _ _ Hs) as [_ Hc].
  eapply ga_typ_sub_comp; [exact Hs | eapply wf_sub_weaken; exact Hc | exact HA].
Qed.

Lemma ga_wk_assoc : forall Δ σ Γ A Δ' τ, {{ Δ ⊢s σ : Γ, A }} -> {{ Δ' ⊢s τ : Δ }} ->
    {{ Δ' ⊢s Wk∘(σ∘τ) ≈ (Wk∘σ)∘τ : Γ }}.
Proof.
  intros * Hs Ht. pose proof (presup_sub _ _ _ Hs) as [_ Hc].
  eapply wf_sub_eq_sym. eapply wf_sub_eq_compose_assoc; [eapply wf_sub_weaken; exact Hc | exact Hs | exact Ht].
Qed.

Lemma ga_ty_assoc : forall Δ σ Γ A Δ' τ k, {{ Δ ⊢s σ : Γ, A }} -> {{ Δ' ⊢s τ : Δ }} -> {{ Γ ⊢ A : Type@k }} ->
    {{ Δ' ⊢ A[Wk∘σ][τ] ≈ A[Wk∘(σ∘τ)] : Type@k }}.
Proof.
  intros * Hs Ht HA. pose proof (presup_sub _ _ _ Hs) as [_ Hc].
  assert (Hw : {{ Δ ⊢s Wk∘σ : Γ }}) by (eapply wf_sub_compose; [exact Hs | eapply wf_sub_weaken; exact Hc]).
  eapply wf_exp_eq_trans.
  - eapply ga_typ_sub_comp; [exact Ht | exact Hw | exact HA].
  - eapply ga_typ_eq_sub_sub; [| exact HA].
    eapply wf_sub_eq_sym. eapply ga_wk_assoc; eassumption.
Qed.

Lemma ga_ctx_ext_ty : forall Δ σ Γ A, {{ Δ ⊢s σ : Γ, A }} -> exists k, {{ Γ ⊢ A : Type@k }}.
Proof.
  intros * Hs. pose proof (presup_sub _ _ _ Hs) as [_ Hc].
  destruct (wf_ctx_extend_inv _ _ Hc) as [_ ?]. assumption.
Qed.

(* ============ conversion ============ *)
Lemma glu_ctx_conv : forall Δ σ σ' Γ ρ, glu_ctx Δ σ Γ ρ -> {{ Δ ⊢s σ ≈ σ' : Γ }} -> glu_ctx Δ σ' Γ ρ.
Proof.
  intros Δ σ σ' Γ. revert Δ σ σ'. induction Γ as [|A Γ IH]; intros Δ σ σ' ρ H He.
  - apply glu_ctx_nil. eapply presup_sub_eq; exact He.
  - apply glu_ctx_cons_iff in H as (Hs & H2 & i & R & P & El & a & Ha & Hg & HP & HE).
    pose proof (presup_sub_eq _ _ _ _ He) as [_ Hs'].
    destruct (ga_ctx_ext_ty _ _ _ _ Hs) as [k HA].
    pose proof (presup_sub _ _ _ Hs) as [_ Hc].
    assert (Hwk : {{ Δ ⊢s Wk∘σ ≈ Wk∘σ' : Γ }})
      by (eapply ga_sub_eq_compose_cong_r; [exact He | eapply wf_sub_weaken; exact Hc]).
    assert (Hty : {{ Δ ⊢ A[Wk∘σ] ≈ A[Wk∘σ'] : Type@k }}) by (eapply ga_typ_eq_sub_sub; eassumption).
    assert (Hv : {{ Γ, A ⊢ #0 : A[Wk] }}) by (eapply wf_vlookup; [exact Hc | constructor]).
    assert (Hx : {{ Δ ⊢ #0[σ] ≈ #0[σ'] : A[Wk∘σ] }}).
    { eapply exp_eq_conv; [eapply ga_exp_sub_cong_sub; [exact He | exact Hv] |].
      eapply ga_ty_wk_sub; eassumption. }
    apply glu_ctx_cons_iff. split; [exact Hs' |]. split.
    + eapply IH; eassumption.
    + exists i, R, P, El, a. repeat split; [exact Ha | exact Hg | | ].
      * eapply glu_univ_elem_typ_conv; eassumption.
      * eapply glu_univ_elem_exp_conv_typ; [exact Hg | | exact Hty].
        eapply glu_univ_elem_exp_conv; [exact Hg | exact HE | exact Hx].
Qed.

(* ============ Kripke monotonicity ============ *)
Lemma glu_ctx_mono : forall Δ σ Γ ρ Δ' τ, glu_ctx Δ σ Γ ρ -> {{ Δ' ⊢w τ : Δ }} -> glu_ctx Δ' {{{ σ∘τ }}} Γ ρ.
Proof.
  intros Δ σ Γ. revert Δ σ. induction Γ as [|A Γ IH]; intros Δ σ ρ Δ' τ H Hw.
  - apply glu_ctx_nil. eapply wf_sub_compose; [eapply weakening_sub; exact Hw | eapply glu_ctx_sub; exact H].
  - pose proof (glu_ctx_sub _ _ _ _ H) as Hs.
    apply glu_ctx_cons_iff in H as (_ & H2 & i & R & P & El & a & Ha & Hg & HP & HE).
    pose proof (weakening_sub _ _ _ Hw) as Ht.
    destruct (ga_ctx_ext_ty _ _ _ _ Hs) as [k HA].
    pose proof (presup_sub _ _ _ Hs) as [_ Hc].
    assert (Hty : {{ Δ' ⊢ A[Wk∘σ][τ] ≈ A[Wk∘(σ∘τ)] : Type@k }}) by (eapply ga_ty_assoc; eassumption).
    assert (Hst : {{ Δ' ⊢s σ∘τ : Γ, A }}) by (eapply wf_sub_compose; eassumption).
    assert (Hv : {{ Γ, A ⊢ #0 : A[Wk] }}) by (eapply wf_vlookup; [exact Hc | constructor]).
    assert (Hx : {{ Δ' ⊢ #0[σ][τ] ≈ #0[σ∘τ] : A[Wk∘(σ∘τ)] }}).
    { eapply exp_eq_conv; [eapply ga_exp_sub_comp; eassumption |].
      eapply ga_ty_wk_sub; eassumption. }
    apply glu_ctx_cons_iff. split; [exact Hst |]. split.
    + eapply glu_ctx_conv; [eapply IH; eassumption |].
      eapply wf_sub_eq_sym. eapply ga_wk_assoc; eassumption.
    + exists i, R, P, El, a. repeat split; [exact Ha | exact Hg | | ].
      * eapply glu_univ_elem_typ_conv; [exact Hg | | exact Hty].
        eapply glu_univ_elem_typ_mono; eassumption.
      * eapply glu_univ_elem_exp_conv; [exact Hg | | exact Hx].
        eapply glu_univ_elem_exp_conv_typ; [exact Hg | | exact Hty].
        eapply glu_univ_elem_exp_mono; eassumption.
Qed.

(* ============ extension ============ *)
Lemma glu_ctx_extend : forall Γ A k Δ σ ρ i R P El a N c,
    {{ Γ ⊢ A : Type@k }} -> glu_ctx Δ σ Γ ρ -> {{ ⟦ A ⟧ ρ ↘ a }} -> glu_univ_elem i R P El a ->
    P Δ {{{ A[σ] }}} -> El Δ N {{{ A[σ] }}} c -> glu_ctx Δ {{{ σ,,N }}} (A :: Γ) d{{{ ρ ↦ c }}}.
Proof.
  intros * HA Hg Hev Hgl HP HE.
  pose proof (glu_ctx_sub _ _ _ _ Hg) as Hs.
  pose proof (glu_univ_elem_elem_typ _ _ _ _ _ _ _ _ _ Hgl HE) as HN.
  assert (Hext : {{ Δ ⊢s σ,,N : Γ, A }}) by (eapply wf_sub_extend; eassumption).
  assert (Hp : {{ Δ ⊢s Wk∘(σ,,N) ≈ σ : Γ }}) by (eapply wf_sub_eq_p_extend; eassumption).
  assert (Hty : {{ Δ ⊢ A[σ] ≈ A[Wk∘(σ,,N)] : Type@k }})
    by (eapply ga_typ_eq_sub_sub; [eapply wf_sub_eq_sym; exact Hp | exact HA]).
  assert (Hx : {{ Δ ⊢ N ≈ #0[σ,,N] : A[Wk∘(σ,,N)] }}).
  { eapply exp_eq_conv; [| exact Hty]. eapply wf_exp_eq_sym. eapply wf_exp_eq_var_0_sub; eassumption. }
  apply glu_ctx_cons_iff. split; [exact Hext |]. split.
  - eapply glu_ctx_conv; [exact Hg | eapply wf_sub_eq_sym; exact Hp].
  - exists i, R, P, El, a. repeat split; [exact Hev | exact Hgl | | ].
    + eapply glu_univ_elem_typ_conv; eassumption.
    + change ((extend_env ρ c) 0) with c.
      eapply glu_univ_elem_exp_conv; [exact Hgl | | exact Hx].
      eapply glu_univ_elem_exp_conv_typ; eassumption.
Qed.

(* ============ lookup ============ *)
Lemma glu_ctx_lookup : forall Δ σ Γ ρ x A, glu_ctx Δ σ Γ ρ -> {{ #x : A ∈ Γ }} ->
    exists i R P El a, {{ ⟦ A ⟧ ρ ↘ a }} /\ glu_univ_elem i R P El a /\
      P Δ {{{ A[σ] }}} /\ El Δ {{{ #x[σ] }}} {{{ A[σ] }}} (ρ x).
Proof.
  intros Δ σ Γ ρ x A Hg Hl. revert Δ σ ρ Hg.
  induction Hl; intros Δ σ ρ Hg.
  - rename A into A0, Γ into Γ0.
    pose proof (glu_ctx_sub _ _ _ _ Hg) as Hs.
    apply glu_ctx_cons_iff in Hg as (_ & H2 & i & R & P & El & a & Ha & Hg & HP & HE).
    destruct (ga_ctx_ext_ty _ _ _ _ Hs) as [k HA].
    assert (Hty : {{ Δ ⊢ A0[Wk∘σ] ≈ A0[Wk][σ] : Type@k }})
      by (eapply wf_exp_eq_sym; eapply ga_ty_wk_sub; eassumption).
    exists i, R, P, El, a. repeat split.
    + eapply eval_exp_sub; [apply eval_sub_weaken | exact Ha].
    + exact Hg.
    + eapply glu_univ_elem_typ_conv; eassumption.
    + eapply glu_univ_elem_exp_conv_typ; eassumption.
  - rename A into A0, Γ into Γ0, B into B0, n into x.
    pose proof (glu_ctx_sub _ _ _ _ Hg) as Hs.
    pose proof (presup_sub _ _ _ Hs) as [_ Hc].
    destruct (wf_ctx_extend_inv _ _ Hc) as [HG0 _].
    apply glu_ctx_cons_iff in Hg as (_ & H2 & _).
    destruct (IHHl _ _ _ H2) as (i & R & P & El & a & Ha & Hg & HP & HE).
    pose proof (wf_vlookup _ _ _ HG0 Hl) as Hv.
    destruct (presup_exp _ _ _ Hv) as [_ [k HA]].
    assert (Hty : {{ Δ ⊢ A0[Wk∘σ] ≈ A0[Wk][σ] : Type@k }})
      by (eapply wf_exp_eq_sym; eapply ga_ty_wk_sub; eassumption).
    assert (Hwk : {{ Γ0, B0 ⊢s Wk : Γ0 }}) by (eapply wf_sub_weaken; exact Hc).
    assert (Hx : {{ Δ ⊢ #x[Wk∘σ] ≈ #(S x)[σ] : A0[Wk∘σ] }}).
    { eapply wf_exp_eq_trans; [eapply wf_exp_eq_sub_compose; eassumption |].
      eapply exp_eq_conv; [| exact (wf_exp_eq_sym _ _ _ _ Hty)].
      eapply wf_exp_eq_sub_cong; [eapply wf_exp_eq_var_weaken; eassumption | eapply sub_eq_refl; exact Hs]. }
    exists i, R, P, El, a. repeat split.
    + eapply eval_exp_sub; [apply eval_sub_weaken | exact Ha].
    + exact Hg.
    + eapply glu_univ_elem_typ_conv; eassumption.
    + eapply glu_univ_elem_exp_conv_typ; [exact Hg | | exact Hty].
      eapply glu_univ_elem_exp_conv; [exact Hg | exact HE | exact Hx].
Qed.

(* ============ snoc ============ *)
Lemma glu_ctx_snoc : forall Γ A k ρ i R P El a,
    glu_ctx Γ {{{ Id }}} Γ ρ -> {{ Γ ⊢ A : Type@k }} -> {{ ⟦ A ⟧ ρ ↘ a }} -> glu_univ_elem i R P El a ->
    P Γ {{{ A[Id] }}} ->
    glu_ctx {{{ Γ, A }}} {{{ Id }}} {{{ Γ, A }}} (extend_env ρ (d_neut a (d_var (length Γ)))).
Proof.
  intros * Hg HA Hev Hgl HP.
  pose proof (glu_ctx_wf _ _ _ _ Hg) as [HG _].
  assert (Hc : {{ ⊢ Γ, A }}) by (eapply wf_ctx_extend; eassumption).
  assert (Hwo : {{ Γ, A ⊢w Wk : Γ }}) by (eapply weakening_wk_only; exact Hc).
  assert (HId : {{ Γ, A ⊢s Id : Γ, A }}) by (eapply wf_sub_id; exact Hc).
  assert (HIdG : {{ Γ ⊢s Id : Γ }}) by (eapply wf_sub_id; exact HG).
  assert (Hwk : {{ Γ, A ⊢s Wk : Γ }}) by (eapply wf_sub_weaken; exact Hc).
  assert (Hcomm : {{ Γ, A ⊢s Id∘Wk ≈ Wk∘Id : Γ }}).
  { eapply wf_sub_eq_trans; [eapply wf_sub_eq_id_compose_right; exact Hwk |
      eapply wf_sub_eq_sym; eapply wf_sub_eq_id_compose_left; exact Hwk]. }
  assert (Hty1 : {{ Γ, A ⊢ A[Id][Wk] ≈ A[Wk∘Id] : Type@k }}).
  { eapply wf_exp_eq_trans; [eapply ga_typ_sub_comp; eassumption |].
    eapply ga_typ_eq_sub_sub; eassumption. }
  assert (Hty2 : {{ Γ, A ⊢ A[Wk] ≈ A[Wk∘Id] : Type@k }}).
  { eapply ga_typ_eq_sub_sub; [| exact HA].
    eapply wf_sub_eq_sym. eapply wf_sub_eq_id_compose_left. exact Hwk. }
  assert (HPA : P Γ A) by (eapply glu_univ_elem_typ_conv; [exact Hgl | exact HP | eapply ga_typ_sub_id; exact HA]).
  assert (Hv : {{ Γ, A ⊢ #0 : A[Wk] }}) by (eapply wf_vlookup; [exact Hc | constructor]).
  assert (Hx : {{ Γ, A ⊢ #0 ≈ #0[Id] : A[Wk] }}) by (eapply wf_exp_eq_sym; eapply wf_exp_eq_sub_id; exact Hv).
  apply glu_ctx_cons_iff. split; [exact HId |]. split.
  - eapply glu_ctx_conv; [eapply glu_ctx_mono; [exact Hg | exact Hwo] | exact Hcomm].
  - exists i, R, P, El, a. repeat split; [exact Hev | exact Hgl | | ].
    + eapply glu_univ_elem_typ_conv; [exact Hgl | | exact Hty1].
      eapply glu_univ_elem_typ_mono; eassumption.
    + change ((extend_env ρ (d_neut a (d_var (length Γ)))) 0) with (d_neut a (d_var (length Γ))).
      eapply glu_univ_elem_exp_conv_typ; [exact Hgl | | exact Hty2].
      eapply glu_univ_elem_exp_conv; [exact Hgl | | exact Hx].
      eapply glu_univ_elem_var; eassumption.
Qed.

(* ======== Case_H1a.v ======== *)
(* Case lemmas of team H1a: glu_wf_typ, glu_wf_nat, glu_wf_zero, glu_wf_succ, glu_wf_vlookup, glu_wf_exp_sub *)
From Stdlib Require Import Lia List Relations.Relation_Definitions.
Generalizable All Variables.

(* ---------- syntactic helpers ---------- *)
Lemma h1a_type_sub_eq : forall Γ σ Δ k, {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ Type@k[σ] ≈ Type@k : Type@(S k) }}.
Proof. intros; eapply wf_exp_eq_typ_sub; eassumption. Qed.

(* M[σ][τ] ≈ M[σ∘τ] for a type M *)
Lemma h1a_sub_sub_typ : forall Δ' τ Δ σ Γ M k,
    {{ Δ' ⊢s τ : Δ }} -> {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ M : Type@k }} ->
    {{ Δ' ⊢ M[σ][τ] ≈ M[σ∘τ] : Type@k }}.
Proof.
  intros * Hτ Hσ HM.
  assert (Hc : {{ Δ' ⊢s σ∘τ : Γ }}) by (eapply wf_sub_compose; eassumption).
  pose proof (wf_exp_eq_sub_compose _ _ _ _ _ _ _ Hτ Hσ HM) as H.
  apply wf_exp_eq_sym in H.
  eapply exp_eq_conv; [exact H|].
  destruct (presup_sub _ _ _ Hc) as [Hw _].
  eapply wf_exp_eq_typ_sub; eassumption.
Qed.

(* M[σ][τ] ≈ M[σ∘τ] with arbitrary type A *)
Lemma h1a_sub_sub_eq : forall Δ' τ Δ σ Γ M A,
    {{ Δ' ⊢s τ : Δ }} -> {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ M : A }} ->
    {{ Δ' ⊢ M[σ∘τ] ≈ M[σ][τ] : A[σ∘τ] }}.
Proof. intros; eapply wf_exp_eq_sub_compose; eassumption. Qed.

(* ---------- glu_wf_typ ---------- *)
Lemma glu_wf_typ :
  `( {{ ⊢ Γ }} ->
     glu_exp Γ {{{ Type@i }}} {{{ Type@(S i) }}} ).
Proof.
  intros * HΓ. split.
  - apply wf_typ; assumption.
  - intros Δ σ ρ Hg.
    pose proof (glu_ctx_sub _ _ _ _ Hg) as Hσ.
    set (R1 := per_univ i).
    set (P1 := univ_glu_typ_pred i).
    set (El1 := univ_glu_exp_pred i R1 (glu_univ_elem i)).
    set (R2 := per_univ (S i)).
    set (P2 := univ_glu_typ_pred (S i)).
    set (El2 := univ_glu_exp_pred (S i) R2 (glu_univ_elem (S i))).
    assert (H1 : glu_univ_elem (S i) R1 P1 El1 (d_univ i)).
    { apply glu_univ_elem_univ_intro; [lia | | |]; intros; split; auto. }
    assert (H2 : glu_univ_elem (S (S i)) R2 P2 El2 (d_univ (S i))).
    { apply glu_univ_elem_univ_intro; [lia | | |]; intros; split; auto. }
    exists (S (S i)), R2, P2, El2, (d_univ (S i)), (d_univ i).
    repeat split; try (constructor; fail); try exact H2.
    unfold El2, univ_glu_exp_pred.
    repeat split.
    + eapply wf_exp_sub; [exact Hσ | apply wf_typ; assumption].
    + exists R1. apply per_univ_elem_univ_intro; lia.
    + exists (S (S i)). split; [lia|]. eapply h1a_type_sub_eq; exact Hσ.
    + exists R1, P1, El1. repeat split.
      * exact H1.
      * exists (S i). split; [lia|]. eapply h1a_type_sub_eq; exact Hσ.
      * intros Δ' τ W Hτ HW.
        inversion HW; subst. simpl.
        pose proof (weakening_sub _ _ _ Hτ) as Hτ'.
        assert (HT : {{ Γ ⊢ Type@i : Type@(S i) }}) by (apply wf_typ; assumption).
        pose proof (h1a_sub_sub_typ _ _ _ _ _ _ _ Hτ' Hσ HT) as E1.
        eapply wf_exp_eq_trans; [exact E1|].
        eapply h1a_type_sub_eq; eapply wf_sub_compose; eassumption.
Qed.

(* ---------- glu_wf_nat ---------- *)
Lemma glu_wf_nat :
  `( {{ ⊢ Γ }} ->
     glu_exp Γ {{{ ℕ }}} {{{ Type@0 }}} ).
Proof.
  intros * HΓ. split.
  - apply wf_nat; assumption.
  - intros Δ σ ρ Hg.
    pose proof (glu_ctx_sub _ _ _ _ Hg) as Hσ.
    set (R1 := per_nat).
    set (P1 := nat_glu_typ_pred).
    set (El1 := nat_glu_exp_pred R1).
    set (R2 := per_univ 0).
    set (P2 := univ_glu_typ_pred 0).
    set (El2 := univ_glu_exp_pred 0 R2 (glu_univ_elem 0)).
    assert (H1 : glu_univ_elem 0 R1 P1 El1 d_nat).
    { apply glu_univ_elem_nat_intro; intros; split; auto. }
    assert (H2 : glu_univ_elem 1 R2 P2 El2 (d_univ 0)).
    { apply glu_univ_elem_univ_intro; [lia | | |]; intros; split; auto. }
    exists 1, R2, P2, El2, (d_univ 0), d_nat.
    repeat split; try (constructor; fail); try exact H2.
    unfold El2, univ_glu_exp_pred.
    repeat split.
    + eapply wf_exp_sub; [exact Hσ | apply wf_nat; assumption].
    + exists R1. apply per_univ_elem_nat_intro.
    + exists 1. split; [lia|]. eapply h1a_type_sub_eq; exact Hσ.
    + exists R1, P1, El1. repeat split.
      * exact H1.
      * exists 0. eapply wf_exp_eq_nat_sub; exact Hσ.
      * intros Δ' τ W Hτ HW.
        inversion HW; subst. simpl.
        pose proof (weakening_sub _ _ _ Hτ) as Hτ'.
        assert (HT : {{ Γ ⊢ ℕ : Type@0 }}) by (apply wf_nat; assumption).
        pose proof (h1a_sub_sub_typ _ _ _ _ _ _ _ Hτ' Hσ HT) as E1.
        eapply wf_exp_eq_trans; [exact E1|].
        eapply wf_exp_eq_nat_sub; eapply wf_sub_compose; eassumption.
Qed.

(* ---------- glu_wf_zero ---------- *)
Lemma glu_wf_zero :
  `( {{ ⊢ Γ }} ->
     glu_exp Γ {{{ zero }}} {{{ ℕ }}} ).
Proof.
  intros * HΓ. split.
  - apply wf_zero; assumption.
  - intros Δ σ ρ Hg.
    pose proof (glu_ctx_sub _ _ _ _ Hg) as Hσ.
    set (R1 := per_nat).
    set (P1 := nat_glu_typ_pred).
    set (El1 := nat_glu_exp_pred R1).
    assert (H1 : glu_univ_elem 0 R1 P1 El1 d_nat).
    { apply glu_univ_elem_nat_intro; intros; split; auto. }
    exists 0, R1, P1, El1, d_nat, d_zero.
    repeat split; try (constructor; fail); try exact H1.
    + eapply wf_exp_sub; [exact Hσ | apply wf_zero; assumption].
    + exists 0. eapply wf_exp_eq_nat_sub; exact Hσ.
    + constructor. eapply wf_exp_eq_zero_sub; exact Hσ.
Qed.

(* ---------- glu_wf_succ ---------- *)
Lemma glu_wf_succ :
  `( glu_exp Γ M {{{ ℕ }}} ->
     glu_exp Γ {{{ succ M }}} {{{ ℕ }}} ).
Proof.
  intros * [HM Hg0]. split.
  - apply wf_succ; assumption.
  - intros Δ σ ρ Hg.
    pose proof (glu_ctx_sub _ _ _ _ Hg) as Hσ.
    destruct (Hg0 _ _ _ Hg) as (i & R & P & El & a & m & Ha & Hm & Hgl & HEl).
    inversion Ha; subst.
    destruct (glu_univ_elem_nat_inv _ _ _ _ Hgl) as (HR & HP & HEl').
    apply HEl' in HEl as (HMt & HRm & [k0 Hk0] & Hnat); pose proof (ex_intro (fun k => {{ Δ ⊢ ℕ[σ] ≈ ℕ : Type@k }}) k0 Hk0) as Hk.
    exists i, R, P, El, d_nat, (d_succ m).
    repeat split.
    + constructor.
    + constructor; assumption.
    + exact Hgl.
    + apply HEl'. repeat split.
      * eapply wf_exp_sub; [exact Hσ | apply wf_succ; assumption].
      * apply HR in HRm. apply HR. constructor; assumption.
      * exact Hk.
      * eapply glu_nat_succ; [eapply exp_conv; eassumption|  |exact Hnat].
        eapply wf_exp_eq_succ_sub; eassumption.
Qed.

(* ---------- glu_wf_vlookup ---------- *)
Lemma glu_wf_vlookup :
  `( {{ ⊢ Γ }} ->
     {{ #x : A ∈ Γ }} ->
     glu_exp Γ {{{ #x }}} A ).
Proof.
  intros * HΓ Hx. split.
  - apply wf_vlookup; assumption.
  - intros Δ σ ρ Hg.
    destruct (glu_ctx_lookup _ _ _ _ _ _ Hg Hx) as (i & R & P & El & a & Ha & Hgl & HP & HEl).
    exists i, R, P, El, a, (ρ x). repeat split; try assumption.
    constructor.
Qed.

(* ---------- glu_wf_exp_sub ---------- *)
Lemma glu_wf_exp_sub :
  `( glu_sub Γ σ Δ ->
     glu_exp Δ M A ->
     glu_exp Γ {{{ M[σ] }}} {{{ A[σ] }}} ).
Proof.
  intros * [Hσ Hs] [HM Hg0]. split.
  - eapply wf_exp_sub; eassumption.
  - intros Δ0 τ ρ Hg.
    pose proof (glu_ctx_sub _ _ _ _ Hg) as Hτ.
    destruct (Hs _ _ _ Hg) as (ρ' & Hev & Hg').
    destruct (Hg0 _ _ _ Hg') as (i & R & P & El & a & m & Ha & Hm & Hgl & HEl).
    exists i, R, P, El, a, m. repeat split.
    + econstructor; eassumption.
    + econstructor; eassumption.
    + exact Hgl.
    + destruct (presup_exp _ _ _ HM) as [_ [k HA]].
      assert (E1 : {{ Δ0 ⊢ M[σ∘τ] ≈ M[σ][τ] : A[σ∘τ] }})
        by (eapply wf_exp_eq_sub_compose; eassumption).
      pose proof (h1a_sub_sub_typ _ _ _ _ _ _ _ Hτ Hσ HA) as E2.
      apply wf_exp_eq_sym in E2.
      eapply glu_univ_elem_exp_conv_typ; [exact Hgl| |exact E2].
      eapply glu_univ_elem_exp_conv; [exact Hgl|exact HEl|exact E1].
Qed.

(* ======== Case_H1b.v ======== *)
From Stdlib Require Import Lia List Relations.Relation_Definitions.
Generalizable All Variables.

#[local] Hint Constructors wf_ctx wf_exp wf_sub wf_exp_eq wf_sub_eq wf_subtyp ctx_lookup : h1b_db.

Lemma h1b_natrec_inv : forall Γ B R, {{ Γ ⊢ R : B }} -> forall A MZ MS M, R = {{{ rec M return A | zero -> MZ | succ -> MS end }}} ->
  exists i, {{ Γ, ℕ ⊢ A : Type@i }} /\ {{ Γ ⊢ MZ : A[Id,,zero] }} /\ {{ Γ, ℕ, A ⊢ MS : A[Wk∘Wk,,succ #1] }} /\ {{ Γ ⊢ M : ℕ }}.
Proof.
  induction 1; intros A0 MZ0 MS0 M0 E; try discriminate E.
  - injection E as <- <- <- <-. eexists; eauto.
  - eapply IHwf_exp1; eauto.
Qed.

Lemma h1b_wf_ext : forall Δ C k, {{ Δ ⊢ C : Type@k }} -> {{ ⊢ Δ, C }}.
Proof. intros * H; destruct (presup_exp _ _ _ H) as [? _]; eauto with h1b_db. Qed.

Lemma h1b_tysub_eq : forall Γ σ Δ M M' k, {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ M ≈ M' : Type@k[σ] }} -> {{ Γ ⊢ M ≈ M' : Type@k }}.
Proof. intros * Hσ H. eapply exp_eq_conv; [exact H | eapply wf_exp_eq_typ_sub; eassumption]. Qed.

Lemma h1b_sub_typ : forall Δ Γ σ A k, {{ Δ ⊢ A : Type@k }} -> {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ A[σ] : Type@k }}.
Proof.
  intros * HA Hσ.
  eapply exp_conv; [eapply wf_exp_sub; eassumption | eapply wf_exp_eq_typ_sub; eassumption].
Qed.

Lemma h1b_sub_cong_typ : forall Γ σ σ' Δ A A' k, {{ Δ ⊢ A ≈ A' : Type@k }} -> {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Γ ⊢ A[σ] ≈ A'[σ'] : Type@k }}.
Proof.
  intros * HA Hσ. destruct (presup_sub_eq _ _ _ _ Hσ) as [Hσ1 _].
  eapply h1b_tysub_eq; [exact Hσ1 | eapply wf_exp_eq_sub_cong; eassumption].
Qed.

Lemma h1b_comp_typ : forall Γ τ Γ' σ Γ'' A k, {{ Γ ⊢s τ : Γ' }} -> {{ Γ' ⊢s σ : Γ'' }} -> {{ Γ'' ⊢ A : Type@k }} ->
  {{ Γ ⊢ A[σ∘τ] ≈ A[σ][τ] : Type@k }}.
Proof.
  intros. eapply h1b_tysub_eq; [eapply wf_sub_compose; eassumption | eapply wf_exp_eq_sub_compose; eassumption].
Qed.

Lemma h1b_id_typ : forall Γ A k, {{ Γ ⊢ A : Type@k }} -> {{ Γ ⊢ A[Id] ≈ A : Type@k }}.
Proof.
  intros * H. destruct (presup_exp _ _ _ H) as [Hc _].
  eapply wf_exp_eq_sub_id; exact H.
Qed.

(* the variable 0 in the extended context *)
Lemma h1b_q_var : forall Δ σ Γ B C k, {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ B : Type@k }} -> {{ Δ ⊢ C ≈ B[σ] : Type@k }} ->
  {{ Δ, C ⊢ #0 : B[σ∘Wk] }}.
Proof.
  intros * Hσ HB HC.
  destruct (presup_exp_eq _ _ _ _ HC) as [HC1 [HC2 _]].
  assert (Hwf : {{ ⊢ Δ, C }}) by (eapply h1b_wf_ext; exact HC1).
  assert (HWk : {{ Δ, C ⊢s Wk : Δ }}) by (eapply wf_sub_weaken; exact Hwf).
  eapply exp_conv.
  - eapply wf_vlookup; [exact Hwf | constructor].
  - eapply wf_exp_eq_trans; [eapply h1b_sub_cong_typ; [exact HC | apply sub_eq_refl; exact HWk] | ].
    eapply wf_exp_eq_sym. eapply h1b_comp_typ; eassumption.
Qed.

Lemma h1b_q_sub : forall Δ σ Γ B C k, {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ B : Type@k }} -> {{ Δ ⊢ C ≈ B[σ] : Type@k }} ->
  {{ Δ, C ⊢s q σ : Γ, B }}.
Proof.
  intros * Hσ HB HC.
  destruct (presup_exp_eq _ _ _ _ HC) as [HC1 [HC2 _]].
  assert (Hwf : {{ ⊢ Δ, C }}) by (eapply h1b_wf_ext; exact HC1).
  assert (HWk : {{ Δ, C ⊢s Wk : Δ }}) by (eapply wf_sub_weaken; exact Hwf).
  simpl. eapply wf_sub_extend.
  - eapply wf_sub_compose; eassumption.
  - exact HB.
  - eapply h1b_q_var; eassumption.
Qed.

Lemma h1b_q_ext : forall Δ' T Δ Sg Γ B C k R, {{ Δ' ⊢s T : Δ }} -> {{ Δ ⊢s Sg : Γ }} -> {{ Γ ⊢ B : Type@k }} ->
  {{ Δ ⊢ C ≈ B[Sg] : Type@k }} -> {{ Δ' ⊢ R : C[T] }} ->
  {{ Δ' ⊢s (q Sg)∘(T,,R) ≈ (Sg∘T),,R : Γ, B }}.
Proof.
  intros * HT HS HB HC HR.
  destruct (presup_exp_eq _ _ _ _ HC) as [HC1 [HC2 _]].
  assert (Hwf : {{ ⊢ Δ, C }}) by (eapply h1b_wf_ext; exact HC1).
  assert (HWk : {{ Δ, C ⊢s Wk : Δ }}) by (eapply wf_sub_weaken; exact Hwf).
  assert (HSWk : {{ Δ, C ⊢s Sg∘Wk : Γ }}) by (eapply wf_sub_compose; eassumption).
  assert (H0 : {{ Δ, C ⊢ #0 : B[Sg∘Wk] }}) by (eapply h1b_q_var; eassumption).
  assert (HTR : {{ Δ' ⊢s T,,R : Δ, C }}) by (eapply wf_sub_extend; eassumption).
  assert (HTy : {{ Δ' ⊢ C[T] ≈ B[Sg∘T] : Type@k }}).
  { eapply wf_exp_eq_trans; [eapply h1b_sub_cong_typ; [exact HC | apply sub_eq_refl; exact HT] | ].
    eapply wf_exp_eq_sym. eapply h1b_comp_typ; eassumption. }
  assert (Hσσ : {{ Δ' ⊢s (Sg∘Wk)∘(T,,R) ≈ Sg∘T : Γ }}).
  { eapply wf_sub_eq_trans.
    - eapply wf_sub_eq_compose_assoc; eassumption.
    - eapply wf_sub_eq_compose_cong; [eapply wf_sub_eq_p_extend; [exact HT | exact HC1 | exact HR] | apply sub_eq_refl; exact HS]. }
  assert (H0eq : {{ Δ' ⊢ #0[T,,R] ≈ R : B[(Sg∘Wk)∘(T,,R)] }}).
  { eapply exp_eq_conv.
    - eapply wf_exp_eq_var_0_sub; [exact HT | exact HC1 | exact HR].
    - eapply wf_exp_eq_trans; [exact HTy | ].
      eapply wf_exp_eq_sym. eapply h1b_sub_cong_typ; [apply exp_eq_refl; exact HB | exact Hσσ]. }
  eapply wf_sub_eq_trans.
  - eapply wf_sub_eq_extend_compose; [exact HSWk | exact HB | exact H0 | exact HTR].
  - eapply wf_sub_eq_extend_cong; [exact Hσσ | exact HB | exact H0eq].
Qed.

Lemma h1b_q_cong : forall Δ σ σ' Γ B C k, {{ Δ ⊢s σ ≈ σ' : Γ }} -> {{ Γ ⊢ B : Type@k }} -> {{ Δ ⊢ C ≈ B[σ] : Type@k }} ->
  {{ Δ, C ⊢s q σ ≈ q σ' : Γ, B }}.
Proof.
  intros * Hσ HB HC.
  destruct (presup_sub_eq _ _ _ _ Hσ) as [Hσ1 _].
  destruct (presup_exp_eq _ _ _ _ HC) as [HC1 [HC2 _]].
  assert (Hwf : {{ ⊢ Δ, C }}) by (eapply h1b_wf_ext; exact HC1).
  assert (HWk : {{ Δ, C ⊢s Wk : Δ }}) by (eapply wf_sub_weaken; exact Hwf).
  simpl. eapply wf_sub_eq_extend_cong.
  - eapply wf_sub_eq_compose_cong; [apply sub_eq_refl; exact HWk | exact Hσ].
  - exact HB.
  - apply exp_eq_refl. eapply h1b_q_var; eassumption.
Qed.

Lemma h1b_q_comp : forall Δ'' τ Δ' σ Γ B C C' k, {{ Δ'' ⊢s τ : Δ' }} -> {{ Δ' ⊢s σ : Γ }} -> {{ Γ ⊢ B : Type@k }} ->
  {{ Δ' ⊢ C ≈ B[σ] : Type@k }} -> {{ Δ'' ⊢ C' ≈ C[τ] : Type@k }} ->
  {{ Δ'', C' ⊢s (q σ)∘(q τ) ≈ q (σ∘τ) : Γ, B }}.
Proof.
  intros * Hτ Hσ HB HC HC'.
  destruct (presup_exp_eq _ _ _ _ HC) as [HC1 [HC2 _]].
  destruct (presup_exp_eq _ _ _ _ HC') as [HC'1 [HC'2 _]].
  assert (Hwf : {{ ⊢ Δ'', C' }}) by (eapply h1b_wf_ext; exact HC'1).
  assert (HWk : {{ Δ'', C' ⊢s Wk : Δ'' }}) by (eapply wf_sub_weaken; exact Hwf).
  assert (HτWk : {{ Δ'', C' ⊢s τ∘Wk : Δ' }}) by (eapply wf_sub_compose; eassumption).
  assert (H0 : {{ Δ'', C' ⊢ #0 : C[τ∘Wk] }}) by (eapply h1b_q_var; eassumption).
  assert (HC'' : {{ Δ'' ⊢ C' ≈ B[σ∘τ] : Type@k }}).
  { eapply wf_exp_eq_trans; [exact HC' | ].
    eapply wf_exp_eq_trans; [eapply h1b_sub_cong_typ; [exact HC | apply sub_eq_refl; exact Hτ] | ].
    eapply wf_exp_eq_sym. eapply h1b_comp_typ; eassumption. }
  assert (H0' : {{ Δ'', C' ⊢ #0 : B[(σ∘τ)∘Wk] }}).
  { eapply h1b_q_var; [eapply wf_sub_compose; eassumption | exact HB | exact HC'']. }
  assert (Hass : {{ Δ'', C' ⊢s σ∘(τ∘Wk) ≈ (σ∘τ)∘Wk : Γ }}).
  { eapply wf_sub_eq_sym. eapply wf_sub_eq_compose_assoc; eassumption. }
  simpl. eapply wf_sub_eq_trans.
  - eapply h1b_q_ext with (T := {{{ τ∘Wk }}}); [exact HτWk | exact Hσ | exact HB | exact HC | exact H0].
  - eapply wf_sub_eq_extend_cong; [exact Hass | exact HB | ].
    eapply exp_eq_conv; [apply exp_eq_refl; exact H0' | ].
    eapply h1b_sub_cong_typ; [apply exp_eq_refl; exact HB | ].
    eapply wf_sub_eq_sym; exact Hass.
Qed.

(* ---------- natural-number typing helpers ---------- *)
Lemma h1b_nat_ty : forall Δ σ Γ, {{ Δ ⊢s σ : Γ }} -> {{ Δ ⊢ ℕ[σ] ≈ ℕ : Type@0 }}.
Proof. intros; eapply wf_exp_eq_nat_sub; eassumption. Qed.

Lemma h1b_nat_ty_sub : forall Δ' s Δ A, {{ Δ ⊢ A ≈ ℕ : Type@0 }} -> {{ Δ' ⊢s s : Δ }} -> {{ Δ' ⊢ A[s] ≈ ℕ : Type@0 }}.
Proof.
  intros * H Hs. eapply wf_exp_eq_trans.
  - eapply h1b_sub_cong_typ; [exact H | apply sub_eq_refl; exact Hs].
  - eapply h1b_nat_ty; exact Hs.
Qed.

Lemma h1b_N_typ : forall Δ σ Γ N, {{ Δ ⊢s σ : Γ }} -> {{ Δ ⊢ N : ℕ }} -> {{ Δ ⊢ N : ℕ[σ] }}.
Proof. intros * Hσ HN. eapply exp_conv; [exact HN | apply wf_exp_eq_sym; eapply h1b_nat_ty; exact Hσ]. Qed.

Lemma h1b_N_typ' : forall Δ σ Γ N, {{ Δ ⊢s σ : Γ }} -> {{ Δ ⊢ N : ℕ[σ] }} -> {{ Δ ⊢ N : ℕ }}.
Proof. intros * Hσ HN. eapply exp_conv; [exact HN | eapply h1b_nat_ty; exact Hσ]. Qed.

Lemma h1b_nat_wf : forall Γ, {{ ⊢ Γ }} -> {{ Γ ⊢ ℕ : Type@0 }}.
Proof. intros; eauto with h1b_db. Qed.

Lemma h1b_ext_nat : forall Δ σ Γ N, {{ Δ ⊢s σ : Γ }} -> {{ Δ ⊢ N : ℕ }} -> {{ Δ ⊢s σ,,N : Γ, ℕ }}.
Proof.
  intros * Hσ HN. destruct (presup_sub _ _ _ Hσ) as [_ HΓ].
  eapply wf_sub_extend; [exact Hσ | apply h1b_nat_wf; exact HΓ | eapply h1b_N_typ; eassumption].
Qed.

Lemma h1b_ext_nat_cong : forall Δ σ σ' Γ N N', {{ Δ ⊢s σ ≈ σ' : Γ }} -> {{ Δ ⊢ N ≈ N' : ℕ }} -> {{ Δ ⊢s σ,,N ≈ σ',,N' : Γ, ℕ }}.
Proof.
  intros * Hσ HN. destruct (presup_sub_eq _ _ _ _ Hσ) as [Hσ1 _]. destruct (presup_sub _ _ _ Hσ1) as [_ HΓ].
  eapply wf_sub_eq_extend_cong; [exact Hσ | apply h1b_nat_wf; exact HΓ | ].
  eapply exp_eq_conv; [exact HN | apply wf_exp_eq_sym; eapply h1b_nat_ty; exact Hσ1].
Qed.

Lemma h1b_q_nat : forall Δ σ Γ, {{ Δ ⊢s σ : Γ }} -> {{ Δ, ℕ ⊢s q σ : Γ, ℕ }}.
Proof.
  intros * Hσ. destruct (presup_sub _ _ _ Hσ) as [_ HΓ].
  eapply h1b_q_sub; [exact Hσ | apply h1b_nat_wf; exact HΓ | apply wf_exp_eq_sym; eapply h1b_nat_ty; exact Hσ].
Qed.

(* A[q σ][T,,R] ≈ A[(σ∘T),,R] *)
Lemma h1b_E1 : forall Δ' T Δ σ Γ A i R, {{ Δ' ⊢s T : Δ }} -> {{ Δ ⊢s σ : Γ }} -> {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Δ' ⊢ R : ℕ }} ->
  {{ Δ' ⊢ A[q σ][T,,R] ≈ A[(σ∘T),,R] : Type@i }}.
Proof.
  intros * HT Hσ HA HR. destruct (presup_sub _ _ _ Hσ) as [_ HΓ].
  assert (HTR : {{ Δ' ⊢s T,,R : Δ, ℕ }}) by (eapply h1b_ext_nat; eassumption).
  eapply wf_exp_eq_trans.
  - eapply wf_exp_eq_sym. eapply h1b_comp_typ; [exact HTR | eapply h1b_q_nat; exact Hσ | exact HA].
  - eapply h1b_sub_cong_typ; [apply exp_eq_refl; exact HA | ].
    eapply h1b_q_ext; [exact HT | exact Hσ | apply h1b_nat_wf; exact HΓ | apply wf_exp_eq_sym; eapply h1b_nat_ty; exact Hσ | eapply h1b_N_typ; eassumption].
Qed.

(* A[Id,,N0][σ] ≈ A[σ,,N0[σ]] *)
Lemma h1b_F0 : forall Δ σ Γ N0 A i, {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ N0 : ℕ }} -> {{ Γ, ℕ ⊢ A : Type@i }} ->
  {{ Δ ⊢ A[Id,,N0][σ] ≈ A[σ,,N0[σ]] : Type@i }}.
Proof.
  intros * Hσ HN HA. destruct (presup_sub _ _ _ Hσ) as [HΔ HΓ].
  assert (HId : {{ Γ ⊢s Id : Γ }}) by (apply wf_sub_id; exact HΓ).
  assert (HIN : {{ Γ ⊢s Id,,N0 : Γ, ℕ }}) by (apply h1b_ext_nat; assumption).
  assert (HN0σ : {{ Δ ⊢ N0[σ] : ℕ }}) by (eapply h1b_N_typ'; [exact Hσ | eapply wf_exp_sub; eassumption]).
  eapply wf_exp_eq_trans.
  - eapply wf_exp_eq_sym. eapply h1b_comp_typ; [exact Hσ | exact HIN | exact HA].
  - eapply h1b_sub_cong_typ; [apply exp_eq_refl; exact HA | ].
    eapply wf_sub_eq_trans.
    + eapply wf_sub_eq_extend_compose; [exact HId | apply h1b_nat_wf; exact HΓ | eapply h1b_N_typ; eassumption | exact Hσ].
    + eapply h1b_ext_nat_cong; [eapply wf_sub_eq_id_compose_right; exact Hσ | apply exp_eq_refl; exact HN0σ].
Qed.

Lemma h1b_ty_zero : forall Δ σ Γ A i N, {{ Δ ⊢s σ : Γ }} -> {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Δ ⊢ N ≈ zero : ℕ }} ->
  {{ Δ ⊢ A[Id,,zero][σ] ≈ A[σ,,N] : Type@i }}.
Proof.
  intros * Hσ HA HN. destruct (presup_sub _ _ _ Hσ) as [HΔ HΓ].
  eapply wf_exp_eq_trans.
  - eapply h1b_F0; [exact Hσ | eauto with h1b_db | exact HA].
  - eapply h1b_sub_cong_typ; [apply exp_eq_refl; exact HA | ].
    eapply h1b_ext_nat_cong; [apply sub_eq_refl; exact Hσ | ].
    eapply wf_exp_eq_trans; [eapply wf_exp_eq_zero_sub; exact Hσ | apply wf_exp_eq_sym; exact HN].
Qed.

Lemma h1b_var1 : forall Γ A i, {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Γ, ℕ, A ⊢ #1 : ℕ }}.
Proof.
  intros * HA. pose proof (h1b_wf_ext _ _ _ HA) as Hwf.
  destruct (wf_ctx_extend_inv _ _ Hwf) as [Hwf1 _].
  destruct (wf_ctx_extend_inv _ _ Hwf1) as [HΓ _].
  assert (HW1 : {{ Γ, ℕ, A ⊢s Wk : Γ, ℕ }}) by (apply wf_sub_weaken; exact Hwf).
  assert (HW2 : {{ Γ, ℕ ⊢s Wk : Γ }}) by (apply wf_sub_weaken; exact Hwf1).
  eapply exp_conv.
  - eapply wf_vlookup; [exact Hwf | ]. constructor. constructor.
  - eapply h1b_nat_ty_sub; [eapply h1b_nat_ty; exact HW2 | exact HW1].
Qed.

Lemma h1b_WWs : forall Γ A i, {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Γ, ℕ, A ⊢s Wk∘Wk,,succ #1 : Γ, ℕ }}.
Proof.
  intros * HA. pose proof (h1b_wf_ext _ _ _ HA) as Hwf.
  destruct (wf_ctx_extend_inv _ _ Hwf) as [Hwf1 _].
  assert (HW1 : {{ Γ, ℕ, A ⊢s Wk : Γ, ℕ }}) by (apply wf_sub_weaken; exact Hwf).
  assert (HW2 : {{ Γ, ℕ ⊢s Wk : Γ }}) by (apply wf_sub_weaken; exact Hwf1).
  eapply h1b_ext_nat; [eapply wf_sub_compose; eassumption | eapply wf_succ; eapply h1b_var1; exact HA].
Qed.

Lemma h1b_F2 : forall Δ σ Γ A i N' R', {{ Δ ⊢s σ : Γ }} -> {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Δ ⊢ N' : ℕ }} -> {{ Δ ⊢ R' : A[σ,,N'] }} ->
  {{ Δ ⊢s (Wk∘Wk,,succ #1)∘((σ,,N'),,R') ≈ σ,,succ N' : Γ, ℕ }}.
Proof.
  intros * Hσ HA HN HR. destruct (presup_sub _ _ _ Hσ) as [HΔ HΓ].
  pose proof (h1b_wf_ext _ _ _ HA) as Hwf.
  destruct (wf_ctx_extend_inv _ _ Hwf) as [Hwf1 _].
  assert (HW1 : {{ Γ, ℕ, A ⊢s Wk : Γ, ℕ }}) by (apply wf_sub_weaken; exact Hwf).
  assert (HW2 : {{ Γ, ℕ ⊢s Wk : Γ }}) by (apply wf_sub_weaken; exact Hwf1).
  assert (HσN : {{ Δ ⊢s σ,,N' : Γ, ℕ }}) by (apply h1b_ext_nat; assumption).
  assert (HE : {{ Δ ⊢s (σ,,N'),,R' : Γ, ℕ, A }}) by (eapply wf_sub_extend; eassumption).
  assert (Hs1 : {{ Γ, ℕ, A ⊢ succ #1 : ℕ }}) by (eapply wf_succ; eapply h1b_var1; exact HA).
  assert (HWW : {{ Γ, ℕ, A ⊢s Wk∘Wk : Γ }}) by (eapply wf_sub_compose; eassumption).
  eapply wf_sub_eq_trans.
  - eapply wf_sub_eq_extend_compose; [exact HWW | apply h1b_nat_wf; exact HΓ | eapply h1b_N_typ; eassumption | exact HE].
  - eapply h1b_ext_nat_cong.
    + eapply wf_sub_eq_trans; [eapply wf_sub_eq_compose_assoc; eassumption | ].
      eapply wf_sub_eq_trans; [eapply wf_sub_eq_compose_cong; [eapply wf_sub_eq_p_extend; eassumption | apply sub_eq_refl; exact HW2] | ].
      eapply wf_sub_eq_p_extend; [exact Hσ | apply h1b_nat_wf; exact HΓ | eapply h1b_N_typ; eassumption].
    + eapply wf_exp_eq_trans; [eapply wf_exp_eq_succ_sub; [exact HE | exact (h1b_var1 _ _ _ HA)] | ].
      eapply wf_exp_eq_succ_cong.
      eapply wf_exp_eq_trans.
      * eapply exp_eq_conv; [eapply wf_exp_eq_var_S_sub; [exact HσN | exact HA | exact HR | constructor] | ].
        eapply h1b_nat_ty_sub; [eapply h1b_nat_ty; exact HW2 | exact HσN].
      * eapply exp_eq_conv; [eapply wf_exp_eq_var_0_sub; [exact Hσ | apply h1b_nat_wf; exact HΓ | eapply h1b_N_typ; eassumption] | ].
        eapply h1b_nat_ty; exact Hσ.
Qed.

Lemma h1b_ty_succ : forall Δ σ Γ A i N N' R', {{ Δ ⊢s σ : Γ }} -> {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Δ ⊢ N ≈ succ N' : ℕ }} ->
  {{ Δ ⊢ N' : ℕ }} -> {{ Δ ⊢ R' : A[σ,,N'] }} ->
  {{ Δ ⊢ A[Wk∘Wk,,succ #1][(σ,,N'),,R'] ≈ A[σ,,N] : Type@i }}.
Proof.
  intros * Hσ HA HN HN' HR.
  assert (HσN : {{ Δ ⊢s σ,,N' : Γ, ℕ }}) by (apply h1b_ext_nat; assumption).
  assert (HE : {{ Δ ⊢s (σ,,N'),,R' : Γ, ℕ, A }}) by (eapply wf_sub_extend; eassumption).
  eapply wf_exp_eq_trans.
  - eapply wf_exp_eq_sym. eapply h1b_comp_typ; [exact HE | eapply h1b_WWs; exact HA | exact HA].
  - eapply h1b_sub_cong_typ; [apply exp_eq_refl; exact HA | ].
    eapply wf_sub_eq_trans; [eapply h1b_F2; eassumption | ].
    eapply h1b_ext_nat_cong; [apply sub_eq_refl; exact Hσ | apply wf_exp_eq_sym; exact HN].
Qed.

#[local] Ltac h1b_ntac :=
  first [ (eapply h1b_nat_ty; eassumption)
        | (eapply h1b_nat_ty_sub; swap 1 2; [eassumption | h1b_ntac]) ].

Lemma h1b_var0 : forall Γ, {{ ⊢ Γ, ℕ }} -> {{ Γ, ℕ ⊢ #0 : ℕ }}.
Proof.
  intros * Hwf. destruct (wf_ctx_extend_inv _ _ Hwf) as [HΓ _].
  assert (HW : {{ Γ, ℕ ⊢s Wk : Γ }}) by (apply wf_sub_weaken; exact Hwf).
  eapply exp_conv; [eapply wf_vlookup; [exact Hwf | constructor] | eapply h1b_nat_ty; exact HW].
Qed.

(* the variable #1 under q q *)
Lemma h1b_G3_var : forall Θ X Γ A i C, {{ Θ ⊢s X : Γ }} -> {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Θ, ℕ ⊢ C ≈ A[q X] : Type@i }} ->
  {{ Θ, ℕ, C ⊢ (succ #1)[q (q X)] ≈ succ #1 : ℕ }}.
Proof.
  intros * HX HA HC.
  destruct (presup_sub _ _ _ HX) as [HΘ HΓ].
  assert (HX1 : {{ Θ, ℕ ⊢s q X : Γ, ℕ }}) by (apply h1b_q_nat; exact HX).
  assert (HX2 : {{ Θ, ℕ, C ⊢s q (q X) : Γ, ℕ, A }}) by (eapply h1b_q_sub; [exact HX1 | exact HA | exact HC]).
  destruct (presup_exp_eq _ _ _ _ HC) as [HC1 _].
  pose proof (h1b_wf_ext _ _ _ HC1) as Hwf.
  destruct (wf_ctx_extend_inv _ _ Hwf) as [Hwf1 _].
  assert (HW1 : {{ Θ, ℕ, C ⊢s Wk : Θ, ℕ }}) by (apply wf_sub_weaken; exact Hwf).
  assert (HW2 : {{ Θ, ℕ ⊢s Wk : Θ }}) by (apply wf_sub_weaken; exact Hwf1).
  assert (HXW : {{ Θ, ℕ ⊢s X∘Wk : Γ }}) by (eapply wf_sub_compose; eassumption).
  assert (HW3 : {{ Γ, ℕ ⊢s Wk : Γ }}) by (apply wf_sub_weaken; apply wf_ctx_extend with (i := 0); [exact HΓ | apply h1b_nat_wf; exact HΓ]).
  assert (HX1W : {{ Θ, ℕ, C ⊢s (q X)∘Wk : Γ, ℕ }}) by (eapply wf_sub_compose; eassumption).
  assert (HV0 : {{ Θ, ℕ ⊢ #0 : ℕ[Wk] }}) by (eapply wf_vlookup; [exact Hwf1 | constructor]).
  assert (HV0' : {{ Θ, ℕ, C ⊢ #0 : A[(q X)∘Wk] }}) by (eapply h1b_q_var; eassumption).
  assert (Hb : {{ Θ, ℕ, C ⊢ #1[q (q X)] ≈ #0[(q X)∘Wk] : ℕ }}).
  { eapply exp_eq_conv; [eapply wf_exp_eq_var_S_sub; [exact HX1W | exact HA | exact HV0' | constructor] | ].
    h1b_ntac. }
  assert (HV0G : {{ Γ, ℕ ⊢ #0 : ℕ[Wk] }}).
  { eapply wf_vlookup; [apply wf_ctx_extend with (i := 0); [exact HΓ | apply h1b_nat_wf; exact HΓ] | constructor]. }
  assert (Hc : {{ Θ, ℕ, C ⊢ #0[(q X)∘Wk] ≈ #0[q X][Wk] : ℕ }}).
  { eapply exp_eq_conv; [eapply wf_exp_eq_sub_compose; [exact HW1 | exact HX1 | exact HV0G] | ].
    h1b_ntac. }
  assert (Hd : {{ Θ, ℕ ⊢ #0[q X] ≈ #0 : ℕ }}).
  { eapply exp_eq_conv; [eapply wf_exp_eq_var_0_sub; [exact HXW | apply h1b_nat_wf; exact HΓ | eapply h1b_N_typ; [exact HXW | apply h1b_var0; exact Hwf1]] | ].
    h1b_ntac. }
  assert (Hd' : {{ Θ, ℕ, C ⊢ #0[q X][Wk] ≈ #0[Wk] : ℕ }}).
  { eapply exp_eq_conv; [eapply wf_exp_eq_sub_cong; [exact Hd | apply sub_eq_refl; exact HW1] | ].
    h1b_ntac. }
  assert (He : {{ Θ, ℕ, C ⊢ #0[Wk] ≈ #1 : ℕ }}).
  { eapply exp_eq_conv; [eapply wf_exp_eq_var_weaken; [exact Hwf | constructor] | ].
    h1b_ntac. }
  eapply wf_exp_eq_trans.
  - eapply wf_exp_eq_succ_sub; [exact HX2 | eapply h1b_var1; exact HA].
  - eapply wf_exp_eq_succ_cong.
    eapply wf_exp_eq_trans; [exact Hb | ].
    eapply wf_exp_eq_trans; [exact Hc | ].
    eapply wf_exp_eq_trans; [exact Hd' | exact He].
Qed.

Lemma h1b_G3 : forall Θ X Γ A i C, {{ Θ ⊢s X : Γ }} -> {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Θ, ℕ ⊢ C ≈ A[q X] : Type@i }} ->
  {{ Θ, ℕ, C ⊢s (Wk∘Wk,,succ #1)∘(q (q X)) ≈ (q X)∘(Wk∘Wk,,succ #1) : Γ, ℕ }}.
Proof.
  intros * HX HA HC.
  destruct (presup_sub _ _ _ HX) as [HΘ HΓ].
  assert (HX1 : {{ Θ, ℕ ⊢s q X : Γ, ℕ }}) by (apply h1b_q_nat; exact HX).
  assert (HX2 : {{ Θ, ℕ, C ⊢s q (q X) : Γ, ℕ, A }}) by (eapply h1b_q_sub; [exact HX1 | exact HA | exact HC]).
  destruct (presup_exp_eq _ _ _ _ HC) as [HC1 _].
  pose proof (h1b_wf_ext _ _ _ HC1) as Hwf.
  destruct (wf_ctx_extend_inv _ _ Hwf) as [Hwf1 _].
  pose proof (h1b_wf_ext _ _ _ HA) as HwfG.
  destruct (wf_ctx_extend_inv _ _ HwfG) as [HwfG1 _].
  assert (HW1 : {{ Θ, ℕ, C ⊢s Wk : Θ, ℕ }}) by (apply wf_sub_weaken; exact Hwf).
  assert (HW2 : {{ Θ, ℕ ⊢s Wk : Θ }}) by (apply wf_sub_weaken; exact Hwf1).
  assert (HWa : {{ Γ, ℕ, A ⊢s Wk : Γ, ℕ }}) by (apply wf_sub_weaken; exact HwfG).
  assert (HW3 : {{ Γ, ℕ ⊢s Wk : Γ }}) by (apply wf_sub_weaken; exact HwfG1).
  assert (HXW : {{ Θ, ℕ ⊢s X∘Wk : Γ }}) by (eapply wf_sub_compose; eassumption).
  assert (HX1W : {{ Θ, ℕ, C ⊢s (q X)∘Wk : Γ, ℕ }}) by (eapply wf_sub_compose; eassumption).
  assert (HV0' : {{ Θ, ℕ, C ⊢ #0 : A[(q X)∘Wk] }}) by (eapply h1b_q_var; eassumption).
  assert (HV0 : {{ Θ, ℕ ⊢ #0 : ℕ[X∘Wk] }}) by (eapply h1b_N_typ; [exact HXW | apply h1b_var0; exact Hwf1]).
  assert (HWW : {{ Θ, ℕ, C ⊢s Wk∘Wk : Θ }}) by (eapply wf_sub_compose; eassumption).
  assert (HWWA : {{ Γ, ℕ, A ⊢s Wk∘Wk : Γ }}) by (eapply wf_sub_compose; eassumption).
  assert (Hs1 : {{ Θ, ℕ, C ⊢ succ #1 : ℕ }}) by (eapply wf_succ; eapply h1b_var1; exact HC1).
  assert (Hsub : {{ Θ, ℕ, C ⊢s (Wk∘Wk)∘(q (q X)) ≈ X∘(Wk∘Wk) : Γ }}).
  { eapply wf_sub_eq_trans; [eapply wf_sub_eq_compose_assoc; eassumption | ].
    eapply wf_sub_eq_trans.
    - eapply wf_sub_eq_compose_cong; [eapply wf_sub_eq_p_extend; [exact HX1W | exact HA | exact HV0'] | apply sub_eq_refl; exact HW3].
    - eapply wf_sub_eq_trans; [eapply wf_sub_eq_sym; eapply wf_sub_eq_compose_assoc; eassumption | ].
      eapply wf_sub_eq_trans.
      + eapply wf_sub_eq_compose_cong; [apply sub_eq_refl; exact HW1 | eapply wf_sub_eq_p_extend; [exact HXW | apply h1b_nat_wf; exact HΓ | exact HV0]].
      + eapply wf_sub_eq_compose_assoc; eassumption. }
  eapply wf_sub_eq_trans.
  - eapply wf_sub_eq_extend_compose; [exact HWWA | apply h1b_nat_wf; exact HΓ | eapply h1b_N_typ; [exact HWWA | eapply wf_succ; eapply h1b_var1; exact HA] | exact HX2].
  - eapply wf_sub_eq_trans.
    + eapply h1b_ext_nat_cong; [exact Hsub | eapply h1b_G3_var; eassumption].
    + eapply wf_sub_eq_sym. eapply h1b_q_ext; [exact HWW | exact HX | apply h1b_nat_wf; exact HΓ | apply wf_exp_eq_sym; eapply h1b_nat_ty; exact HX | eapply h1b_N_typ; eassumption].
Qed.

Lemma h1b_G3_ty : forall Θ X Γ A i C, {{ Θ ⊢s X : Γ }} -> {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Θ, ℕ ⊢ C ≈ A[q X] : Type@i }} ->
  {{ Θ, ℕ, C ⊢ A[Wk∘Wk,,succ #1][q (q X)] ≈ A[q X][Wk∘Wk,,succ #1] : Type@i }}.
Proof.
  intros * HX HA HC.
  destruct (presup_exp_eq _ _ _ _ HC) as [HC1 _].
  assert (HX1 : {{ Θ, ℕ ⊢s q X : Γ, ℕ }}) by (apply h1b_q_nat; exact HX).
  assert (HX2 : {{ Θ, ℕ, C ⊢s q (q X) : Γ, ℕ, A }}) by (eapply h1b_q_sub; [exact HX1 | exact HA | exact HC]).
  assert (HWs : {{ Θ, ℕ, C ⊢s Wk∘Wk,,succ #1 : Θ, ℕ }}) by (eapply h1b_WWs; exact HC1).
  eapply wf_exp_eq_trans.
  - eapply wf_exp_eq_sym. eapply h1b_comp_typ; [exact HX2 | eapply h1b_WWs; exact HA | exact HA].
  - eapply wf_exp_eq_trans.
    + eapply h1b_sub_cong_typ; [apply exp_eq_refl; exact HA | eapply h1b_G3; eassumption].
    + eapply h1b_comp_typ; [exact HWs | exact HX1 | exact HA].
Qed.

Lemma h1b_ty_cong : forall Δ σ Γ A i N N', {{ Δ ⊢s σ : Γ }} -> {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Δ ⊢ N ≈ N' : ℕ }} ->
  {{ Δ ⊢ A[σ,,N] ≈ A[σ,,N'] : Type@i }}.
Proof.
  intros * Hσ HA HN. eapply h1b_sub_cong_typ; [apply exp_eq_refl; exact HA | ].
  eapply h1b_ext_nat_cong; [apply sub_eq_refl; exact Hσ | exact HN].
Qed.

Lemma h1b_E1' : forall Δ σ Γ A i N, {{ Δ ⊢s σ : Γ }} -> {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Δ ⊢ N : ℕ }} ->
  {{ Δ ⊢ A[q σ][Id,,N] ≈ A[σ,,N] : Type@i }}.
Proof.
  intros * Hσ HA HN. destruct (presup_sub _ _ _ Hσ) as [HΔ _].
  eapply wf_exp_eq_trans; [eapply h1b_E1; [apply wf_sub_id; exact HΔ | exact Hσ | exact HA | exact HN] | ].
  eapply h1b_sub_cong_typ; [apply exp_eq_refl; exact HA | ].
  eapply h1b_ext_nat_cong; [eapply wf_sub_eq_id_compose_left; exact Hσ | apply exp_eq_refl; exact HN].
Qed.

(* A[q σ][q τ][Id,,N] ≈ A[σ∘τ,,N] *)
Lemma h1b_E1_comp : forall Δ' τ Δ σ Γ A i N, {{ Δ' ⊢s τ : Δ }} -> {{ Δ ⊢s σ : Γ }} -> {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Δ' ⊢ N : ℕ }} ->
  {{ Δ' ⊢ A[q σ][q τ][Id,,N] ≈ A[(σ∘τ),,N] : Type@i }}.
Proof.
  intros * Hτ Hσ HA HN. destruct (presup_sub _ _ _ Hτ) as [HΔ' _].
  assert (HAσ : {{ Δ, ℕ ⊢ A[q σ] : Type@i }}) by (eapply h1b_sub_typ; [exact HA | apply h1b_q_nat; exact Hσ]).
  assert (Hτ' : {{ Δ' ⊢s τ∘Id : Δ }}) by (eapply wf_sub_compose; [apply wf_sub_id; exact HΔ' | exact Hτ]).
  eapply wf_exp_eq_trans; [eapply h1b_E1; [apply wf_sub_id; exact HΔ' | exact Hτ | exact HAσ | exact HN] | ].
  eapply wf_exp_eq_trans; [eapply h1b_E1; [exact Hτ' | exact Hσ | exact HA | exact HN] | ].
  eapply h1b_sub_cong_typ; [apply exp_eq_refl; exact HA | ].
  eapply h1b_ext_nat_cong; [ | apply exp_eq_refl; exact HN].
  eapply wf_sub_eq_compose_cong; [eapply wf_sub_eq_id_compose_left; exact Hτ | apply sub_eq_refl; exact Hσ].
Qed.

(* ---------- the substituted recursor ---------- *)
Definition h1b_rec (A MZ MS : exp) (σ : sub) (N : exp) : exp :=
  {{{ rec N return A[q σ] | zero -> MZ[σ] | succ -> MS[q (q σ)] end }}}.

Lemma h1b_rec_data : forall Γ A i MZ MS Δ σ, {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Γ ⊢ MZ : A[Id,,zero] }} ->
  {{ Γ, ℕ, A ⊢ MS : A[Wk∘Wk,,succ #1] }} -> {{ Δ ⊢s σ : Γ }} ->
  {{ Δ, ℕ ⊢ A[q σ] : Type@i }} /\ {{ Δ ⊢ MZ[σ] : A[q σ][Id,,zero] }} /\
  {{ Δ, ℕ, A[q σ] ⊢ MS[q (q σ)] : A[q σ][Wk∘Wk,,succ #1] }}.
Proof.
  intros * HA HMZ HMS Hσ. destruct (presup_sub _ _ _ Hσ) as [HΔ HΓ].
  split; [eapply h1b_sub_typ; [exact HA | apply h1b_q_nat; exact Hσ] | ].
  assert (Hz : {{ Γ ⊢ zero : ℕ }}) by (apply wf_zero; exact HΓ).
  pose proof (wf_exp_eq_natrec_sub _ _ _ _ _ _ _ _ Hσ HA HMZ HMS Hz) as Heq.
  destruct (presup_exp_eq _ _ _ _ Heq) as [_ [Hr _]].
  destruct (h1b_natrec_inv _ _ _ Hr _ _ _ _ eq_refl) as [i' [_ [H2 [H3 _]]]].
  split; assumption.
Qed.

Lemma h1b_rec_typ : forall Γ A i MZ MS Δ σ N, {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Γ ⊢ MZ : A[Id,,zero] }} ->
  {{ Γ, ℕ, A ⊢ MS : A[Wk∘Wk,,succ #1] }} -> {{ Δ ⊢s σ : Γ }} -> {{ Δ ⊢ N : ℕ }} ->
  {{ Δ ⊢ ^(h1b_rec A MZ MS σ N) : A[σ,,N] }}.
Proof.
  intros * HA HMZ HMS Hσ HN. destruct (h1b_rec_data _ _ _ _ _ _ _ HA HMZ HMS Hσ) as [H1 [H2 H3]].
  unfold h1b_rec. eapply exp_conv; [eapply wf_natrec; eassumption | eapply h1b_E1'; eassumption].
Qed.

Lemma h1b_rec_cong : forall Γ A i MZ MS Δ σ N N', {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Γ ⊢ MZ : A[Id,,zero] }} ->
  {{ Γ, ℕ, A ⊢ MS : A[Wk∘Wk,,succ #1] }} -> {{ Δ ⊢s σ : Γ }} -> {{ Δ ⊢ N ≈ N' : ℕ }} ->
  {{ Δ ⊢ ^(h1b_rec A MZ MS σ N) ≈ ^(h1b_rec A MZ MS σ N') : A[σ,,N] }}.
Proof.
  intros * HA HMZ HMS Hσ HN. destruct (h1b_rec_data _ _ _ _ _ _ _ HA HMZ HMS Hσ) as [H1 [H2 H3]].
  destruct (presup_exp_eq _ _ _ _ HN) as [HN1 _].
  unfold h1b_rec. eapply exp_eq_conv.
  - eapply wf_exp_eq_natrec_cong; [exact H1 | apply exp_eq_refl; exact H1 | apply exp_eq_refl; exact H2 | apply exp_eq_refl; exact H3 | exact HN].
  - eapply h1b_E1'; eassumption.
Qed.

Lemma h1b_rec_zero : forall Γ A i MZ MS Δ σ N, {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Γ ⊢ MZ : A[Id,,zero] }} ->
  {{ Γ, ℕ, A ⊢ MS : A[Wk∘Wk,,succ #1] }} -> {{ Δ ⊢s σ : Γ }} -> {{ Δ ⊢ N ≈ zero : ℕ }} ->
  {{ Δ ⊢ ^(h1b_rec A MZ MS σ N) ≈ MZ[σ] : A[σ,,N] }}.
Proof.
  intros * HA HMZ HMS Hσ HN. destruct (h1b_rec_data _ _ _ _ _ _ _ HA HMZ HMS Hσ) as [H1 [H2 H3]].
  destruct (presup_sub _ _ _ Hσ) as [HΔ HΓ].
  assert (Hz : {{ Δ ⊢ zero : ℕ }}) by (apply wf_zero; exact HΔ).
  eapply wf_exp_eq_trans.
  - eapply h1b_rec_cong; [exact HA | exact HMZ | exact HMS | exact Hσ | exact HN].
  - eapply exp_eq_conv.
    + unfold h1b_rec. eapply wf_exp_eq_nat_beta_zero; eassumption.
    + eapply wf_exp_eq_trans; [eapply h1b_E1'; eassumption | ].
      eapply h1b_ty_cong; [exact Hσ | exact HA | apply wf_exp_eq_sym; exact HN].
Qed.

Lemma h1b_q_Id_ext : forall Δ σ Γ N', {{ Δ ⊢s σ : Γ }} -> {{ Δ ⊢ N' : ℕ }} -> {{ Δ ⊢s (q σ)∘(Id,,N') ≈ σ,,N' : Γ, ℕ }}.
Proof.
  intros * Hσ HN'. destruct (presup_sub _ _ _ Hσ) as [HΔ HΓ].
  eapply wf_sub_eq_trans.
  - eapply h1b_q_ext; [apply wf_sub_id; exact HΔ | exact Hσ | apply h1b_nat_wf; exact HΓ | apply wf_exp_eq_sym; eapply h1b_nat_ty; exact Hσ | ].
    eapply h1b_N_typ; [apply wf_sub_id; exact HΔ | exact HN'].
  - eapply h1b_ext_nat_cong; [eapply wf_sub_eq_id_compose_left; exact Hσ | apply exp_eq_refl; exact HN'].
Qed.

Lemma h1b_rec_succ : forall Γ A i MZ MS Δ σ N N', {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Γ ⊢ MZ : A[Id,,zero] }} ->
  {{ Γ, ℕ, A ⊢ MS : A[Wk∘Wk,,succ #1] }} -> {{ Δ ⊢s σ : Γ }} -> {{ Δ ⊢ N ≈ succ N' : ℕ }} -> {{ Δ ⊢ N' : ℕ }} ->
  {{ Δ ⊢ ^(h1b_rec A MZ MS σ N) ≈ MS[(σ,,N'),,^(h1b_rec A MZ MS σ N')] : A[σ,,N] }}.
Proof.
  intros * HA HMZ HMS Hσ HN HN'. destruct (h1b_rec_data _ _ _ _ _ _ _ HA HMZ HMS Hσ) as [H1 [H2 H3]].
  destruct (presup_sub _ _ _ Hσ) as [HΔ HΓ].
  set (R' := h1b_rec A MZ MS σ N').
  assert (HR' : {{ Δ ⊢ R' : A[σ,,N'] }}) by (eapply h1b_rec_typ; eassumption).
  assert (HR'' : {{ Δ ⊢ R' : A[q σ][Id,,N'] }}).
  { eapply exp_conv; [exact HR' | apply wf_exp_eq_sym; eapply h1b_E1'; eassumption]. }
  assert (HσN : {{ Δ ⊢s σ,,N' : Γ, ℕ }}) by (apply h1b_ext_nat; assumption).
  assert (HE : {{ Δ ⊢s (σ,,N'),,R' : Γ, ℕ, A }}) by (eapply wf_sub_extend; eassumption).
  assert (HqId : {{ Δ ⊢s (q σ)∘(Id,,N') ≈ σ,,N' : Γ, ℕ }}) by (apply h1b_q_Id_ext; assumption).
  assert (HIdN : {{ Δ ⊢s Id,,N' : Δ, ℕ }}) by (apply h1b_ext_nat; [apply wf_sub_id; exact HΔ | exact HN']).
  assert (HqN : {{ Δ, ℕ ⊢s q σ : Γ, ℕ }}) by (apply h1b_q_nat; exact Hσ).
  assert (HE0 : {{ Δ ⊢s (Id,,N'),,R' : Δ, ℕ, A[q σ] }}) by (eapply wf_sub_extend; eassumption).
  assert (HqE : {{ Δ ⊢s (q (q σ))∘((Id,,N'),,R') ≈ (σ,,N'),,R' : Γ, ℕ, A }}).
  { eapply wf_sub_eq_trans.
    - eapply h1b_q_ext; [exact HIdN | exact HqN | exact HA | apply exp_eq_refl; exact H1 | exact HR''].
    - eapply wf_sub_eq_extend_cong; [exact HqId | exact HA | ].
      eapply exp_eq_conv; [apply exp_eq_refl; exact HR' | ].
      eapply h1b_sub_cong_typ; [apply exp_eq_refl; exact HA | apply wf_sub_eq_sym; exact HqId]. }
  assert (HWA : {{ Γ, ℕ, A ⊢s Wk∘Wk,,succ #1 : Γ, ℕ }}) by (eapply h1b_WWs; exact HA).
  assert (Hty : {{ Δ ⊢ A[σ,,succ N'] ≈ A[σ,,N] : Type@i }}).
  { eapply h1b_ty_cong; [exact Hσ | exact HA | apply wf_exp_eq_sym; exact HN]. }
  eapply wf_exp_eq_trans.
  - eapply h1b_rec_cong; [exact HA | exact HMZ | exact HMS | exact Hσ | exact HN].
  - eapply wf_exp_eq_trans.
    + eapply exp_eq_conv.
      * unfold h1b_rec. eapply wf_exp_eq_nat_beta_succ; eassumption.
      * eapply wf_exp_eq_trans; [eapply h1b_E1'; [exact Hσ | exact HA | eapply wf_succ; exact HN'] | exact Hty].
    + (* MS[q q σ][E0] ≈ MS[E] *)
      eapply exp_eq_conv.
      * eapply wf_exp_eq_trans.
        -- eapply wf_exp_eq_sym. eapply wf_exp_eq_sub_compose; [exact HE0 | | exact HMS].
           simpl. eapply h1b_q_sub; [exact HqN | exact HA | apply exp_eq_refl; exact H1].
        -- eapply wf_exp_eq_sub_cong; [apply exp_eq_refl; exact HMS | exact HqE].
      * eapply wf_exp_eq_trans.
        -- eapply h1b_sub_cong_typ; [apply exp_eq_refl; eapply h1b_sub_typ; [exact HA | exact HWA] | exact HqE].
        -- eapply h1b_ty_succ; eassumption.
Qed.

Lemma h1b_ty_sub_ext : forall Δ' τ Δ σ Γ A i N, {{ Δ' ⊢s τ : Δ }} -> {{ Δ ⊢s σ : Γ }} -> {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Δ ⊢ N : ℕ }} ->
  {{ Δ' ⊢ A[σ,,N][τ] ≈ A[(σ∘τ),,N[τ]] : Type@i }}.
Proof.
  intros * Hτ Hσ HA HN. destruct (presup_sub _ _ _ Hσ) as [HΔ HΓ].
  assert (HσN : {{ Δ ⊢s σ,,N : Γ, ℕ }}) by (apply h1b_ext_nat; assumption).
  eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym; eapply h1b_comp_typ; [exact Hτ | exact HσN | exact HA] | ].
  eapply h1b_sub_cong_typ; [apply exp_eq_refl; exact HA | ].
  eapply wf_sub_eq_extend_compose; [exact Hσ | apply h1b_nat_wf; exact HΓ | eapply h1b_N_typ; eassumption | exact Hτ].
Qed.

Lemma h1b_rec_sub : forall Γ A i MZ MS Δ σ Δ' τ N L B' MZ' MS',
  {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Γ ⊢ MZ : A[Id,,zero] }} -> {{ Γ, ℕ, A ⊢ MS : A[Wk∘Wk,,succ #1] }} ->
  {{ Δ ⊢s σ : Γ }} -> {{ Δ' ⊢s τ : Δ }} -> {{ Δ ⊢ N : ℕ }} -> {{ Δ' ⊢ N[τ] ≈ L : ℕ }} ->
  {{ Δ', ℕ ⊢ A[q (σ∘τ)] ≈ B' : Type@i }} ->
  {{ Δ' ⊢ MZ[σ∘τ] ≈ MZ' : A[Id,,zero][σ∘τ] }} ->
  {{ Δ', ℕ, A[q σ][q τ] ⊢ MS[q (q (σ∘τ))] ≈ MS' : A[Wk∘Wk,,succ #1][q (q (σ∘τ))] }} ->
  {{ Δ' ⊢ (^(h1b_rec A MZ MS σ N))[τ] ≈ rec L return B' | zero -> MZ' | succ -> MS' end : A[σ,,N][τ] }}.
Proof.
  intros * HA HMZ HMS Hσ Hτ HN HNL HB HZ HS.
  destruct (h1b_rec_data _ _ _ _ _ _ _ HA HMZ HMS Hσ) as [H1 [H2 H3]].
  destruct (presup_sub _ _ _ Hσ) as [HΔ HΓ].
  destruct (presup_sub _ _ _ Hτ) as [HΔ' _].
  destruct (presup_exp_eq _ _ _ _ HNL) as [HNτ _].
  assert (Hστ : {{ Δ' ⊢s σ∘τ : Γ }}) by (eapply wf_sub_compose; eassumption).
  assert (HqN : {{ Δ, ℕ ⊢s q σ : Γ, ℕ }}) by (apply h1b_q_nat; exact Hσ).
  assert (HqτN : {{ Δ', ℕ ⊢s q τ : Δ, ℕ }}) by (apply h1b_q_nat; exact Hτ).
  assert (HA1 : {{ Δ', ℕ ⊢ A[q σ][q τ] : Type@i }}) by (eapply h1b_sub_typ; eassumption).
  assert (HQ : {{ Δ', ℕ ⊢s (q σ)∘(q τ) ≈ q (σ∘τ) : Γ, ℕ }}).
  { eapply h1b_q_comp; [exact Hτ | exact Hσ | apply h1b_nat_wf; exact HΓ | apply wf_exp_eq_sym; eapply h1b_nat_ty; exact Hσ | apply wf_exp_eq_sym; eapply h1b_nat_ty; exact Hτ]. }
  assert (HA1eq : {{ Δ', ℕ ⊢ A[q σ][q τ] ≈ A[q (σ∘τ)] : Type@i }}).
  { eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym; eapply h1b_comp_typ; [exact HqτN | exact HqN | exact HA] | ].
    eapply h1b_sub_cong_typ; [apply exp_eq_refl; exact HA | exact HQ]. }
  (* the three type conversions *)
  assert (Hconv1 : {{ Δ' ⊢ A[q σ][τ,,N[τ]] ≈ A[(σ∘τ),,N[τ]] : Type@i }}) by (eapply h1b_E1; eassumption).
  assert (Hconv2 : {{ Δ' ⊢ A[q σ][q τ][Id,,N[τ]] ≈ A[(σ∘τ),,N[τ]] : Type@i }}) by (eapply h1b_E1_comp; eassumption).
  assert (Hconv3 : {{ Δ' ⊢ A[(σ∘τ),,N[τ]] ≈ A[σ,,N][τ] : Type@i }}).
  { apply wf_exp_eq_sym. eapply h1b_ty_sub_ext; eassumption. }
  (* MZ premise *)
  assert (HZ' : {{ Δ' ⊢ MZ[σ][τ] ≈ MZ' : A[q σ][q τ][Id,,zero] }}).
  { eapply exp_eq_conv.
    - eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym; eapply wf_exp_eq_sub_compose; [exact Hτ | exact Hσ | exact HMZ] | exact HZ].
    - eapply wf_exp_eq_trans.
      + eapply h1b_F0; [exact Hστ | apply wf_zero; exact HΓ | exact HA].
      + eapply wf_exp_eq_trans.
        * eapply h1b_ty_cong; [exact Hστ | exact HA | eapply wf_exp_eq_zero_sub; exact Hστ].
        * eapply wf_exp_eq_sym. eapply h1b_E1_comp; [exact Hτ | exact Hσ | exact HA | apply wf_zero; exact HΔ']. }
  (* MS premise *)
  assert (Hq1 : {{ Δ', ℕ, A[q σ][q τ] ⊢s q (q τ) : Δ, ℕ, A[q σ] }}) by (eapply h1b_q_sub; [exact HqτN | exact H1 | apply exp_eq_refl; exact HA1]).
  assert (Hq2 : {{ Δ, ℕ, A[q σ] ⊢s q (q σ) : Γ, ℕ, A }}) by (eapply h1b_q_sub; [exact HqN | exact HA | apply exp_eq_refl; exact H1]).
  assert (HG : {{ Δ', ℕ, A[q σ][q τ] ⊢s (q (q σ))∘(q (q τ)) ≈ q (q (σ∘τ)) : Γ, ℕ, A }}).
  { eapply wf_sub_eq_trans.
    - eapply h1b_q_comp; [exact HqτN | exact HqN | exact HA | apply exp_eq_refl; exact H1 | apply exp_eq_refl; exact HA1].
    - eapply h1b_q_cong; [exact HQ | exact HA | ].
      eapply wf_exp_eq_trans; [exact HA1eq | ].
      eapply wf_exp_eq_sym. eapply h1b_sub_cong_typ; [apply exp_eq_refl; exact HA | exact HQ]. }
  assert (HWs : {{ Γ, ℕ, A ⊢s Wk∘Wk,,succ #1 : Γ, ℕ }}) by (eapply h1b_WWs; exact HA).
  assert (HS' : {{ Δ', ℕ, A[q σ][q τ] ⊢ MS[q (q σ)][q (q τ)] ≈ MS' : A[q σ][q τ][Wk∘Wk,,succ #1] }}).
  { eapply exp_eq_conv.
    - eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym; eapply wf_exp_eq_sub_compose; [exact Hq1 | exact Hq2 | exact HMS] | ].
      eapply wf_exp_eq_trans; [eapply wf_exp_eq_sub_cong; [apply exp_eq_refl; exact HMS | exact HG] | ].
      eapply exp_eq_conv; [exact HS | ].
      eapply h1b_sub_cong_typ; [apply exp_eq_refl; eapply h1b_sub_typ; [exact HA | exact HWs] | apply wf_sub_eq_sym; exact HG].
    - eapply wf_exp_eq_trans; [eapply h1b_sub_cong_typ; [apply exp_eq_refl; eapply h1b_sub_typ; [exact HA | exact HWs] | exact HG] | ].
      eapply wf_exp_eq_trans; [eapply h1b_G3_ty; [exact Hστ | exact HA | exact HA1eq] | ].
      eapply h1b_sub_cong_typ; [apply wf_exp_eq_sym; exact HA1eq | apply sub_eq_refl; eapply h1b_WWs; exact HA1]. }
  eapply exp_eq_conv; [ | exact Hconv3].
  eapply wf_exp_eq_trans.
  - eapply exp_eq_conv; [ | exact Hconv1].
    unfold h1b_rec. eapply wf_exp_eq_natrec_sub; [exact Hτ | exact H1 | exact H2 | exact H3 | exact HN].
  - eapply exp_eq_conv; [ | exact Hconv2].
    eapply wf_exp_eq_natrec_cong; [exact HA1 | eapply wf_exp_eq_trans; [exact HA1eq | exact HB] | exact HZ' | exact HS' | exact HNL].
Qed.

(* ====================== semantic part ====================== *)
Lemma h1b_eval_typ_inv : forall i ρ a, {{ ⟦ Type@i ⟧ ρ ↘ a }} -> a = d_univ i.
Proof. intros * H. inversion H. reflexivity. Qed.

Lemma h1b_eval_nat_inv : forall ρ a, {{ ⟦ ℕ ⟧ ρ ↘ a }} -> a = d_nat.
Proof. intros * H. inversion H. reflexivity. Qed.

Lemma h1b_eval_zero_inv : forall ρ a, {{ ⟦ zero ⟧ ρ ↘ a }} -> a = d_zero.
Proof. intros * H. inversion H. reflexivity. Qed.

#[local] Ltac h1b_inv_sub :=
  repeat (match goal with Hs : eval_sub _ _ _ |- _ => inversion Hs; subst; clear Hs end).

Lemma h1b_eval_id_ext : forall A M ρ a, {{ ⟦ A[Id,,M] ⟧ ρ ↘ a }} <-> exists m, {{ ⟦ M ⟧ ρ ↘ m }} /\ {{ ⟦ A ⟧ ρ ↦ m ↘ a }}.
Proof.
  intros; split.
  - intros H. inversion H; subst. h1b_inv_sub. eexists; split; eassumption.
  - intros [m [H1 H2]]. econstructor; [ | exact H2]. repeat econstructor; eassumption.
Qed.

Lemma h1b_eval_WWs : forall A ρ x y a, {{ ⟦ A[Wk∘Wk,,succ #1] ⟧ ρ ↦ x ↦ y ↘ a }} <-> {{ ⟦ A ⟧ ρ ↦ succ x ↘ a }}.
Proof.
  intros; split.
  - intros H. inversion H; subst. h1b_inv_sub.
    match goal with Hv : eval_exp (a_succ _) _ _ |- _ => inversion Hv; subst; clear Hv end.
    match goal with Hv : eval_exp (a_var _) _ _ |- _ => inversion Hv; subst; clear Hv end.
    simpl in *. assumption.
  - intros H. econstructor; [ | exact H]. repeat econstructor.
Qed.

Lemma h1b_sem_exp : forall Γ M A, {{ Γ ⊢ M : A }} -> forall ρ, ctx_rel Γ Γ ρ ρ ->
  exists i R a m, {{ ⟦ A ⟧ ρ ↘ a }} /\ {{ ⟦ M ⟧ ρ ↘ m }} /\ per_univ_elem i R a a /\ R m m.
Proof.
  intros * H ρ Hρ.
  pose proof (proj1 (proj2 (proj2 completeness_fundamental)) _ _ _ H) as [_ [i0 Hs]].
  destruct (Hs ρ ρ Hρ) as [R [[a [a' [Ha [Ha' Hper]]]] [m [m' [Hm [Hm' HR]]]]]].
  pose proof (eval_exp_det _ _ _ _ Ha Ha'); subst a'.
  pose proof (eval_exp_det _ _ _ _ Hm Hm'); subst m'.
  exists i0, R, a, m. repeat split; try assumption.
Qed.

Lemma h1b_sem_type : forall Γ A i, {{ Γ ⊢ A : Type@i }} -> forall ρ, ctx_rel Γ Γ ρ ρ ->
  exists a R, {{ ⟦ A ⟧ ρ ↘ a }} /\ per_univ_elem i R a a.
Proof.
  intros * H ρ Hρ. destruct (h1b_sem_exp _ _ _ H _ Hρ) as [i0 [R [a0 [m [Ha [Hm [Hper HR]]]]]]].
  apply h1b_eval_typ_inv in Ha; subst a0.
  destruct (per_univ_elem_univ_inv _ _ _ _ Hper) as [_ [_ Heq]].
  apply Heq in HR. destruct HR as [R' HR']. exists m, R'. split; assumption.
Qed.

Lemma h1b_ctx_rel_nat : forall Γ ρ s, ctx_rel Γ Γ ρ ρ ->
  ctx_rel (a_nat :: Γ) (a_nat :: Γ) (extend_env ρ (d_neut d_nat (d_var s))) (extend_env ρ (d_neut d_nat (d_var s))).
Proof.
  intros * Hρ. eapply ctx_rel_extend with (i := 0) (R := per_nat); [exact Hρ | | ].
  - exists d_nat, d_nat. split; [constructor | split; [constructor | apply per_univ_elem_nat_intro]].
  - apply per_nat_neut. apply per_bot_var.
Qed.

Lemma h1b_per_bot_natrec : forall Γ A i MZ MS ρ mz c,
  {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Γ ⊢ MZ : A[Id,,zero] }} -> {{ Γ, ℕ, A ⊢ MS : A[Wk∘Wk,,succ #1] }} ->
  ctx_rel Γ Γ ρ ρ -> {{ ⟦ MZ ⟧ ρ ↘ mz }} -> per_bot c c ->
  per_bot (d_natrec ρ A mz MS c) (d_natrec ρ A mz MS c).
Proof.
  intros * HA HMZ HMS Hρ Hmz Hc s.
  set (x := d_neut d_nat (d_var s)).
  destruct (h1b_sem_type _ _ _ HA _ (h1b_ctx_rel_nat _ ρ s Hρ)) as [b [Rb [Hb Hperb]]].
  destruct (per_univ_elem_realize _ _ _ _ Hperb) as [Hrb [Hrb2 Hrb3]].
  destruct (Hrb (S s)) as [B' [HB' _]].
  destruct (h1b_sem_exp _ _ _ HMZ _ Hρ) as [iz [Rz [az [mz' [Haz [Hmz' [Hperz HRz]]]]]]].
  pose proof (eval_exp_det _ _ _ _ Hmz Hmz'); subst mz'.
  apply h1b_eval_id_ext in Haz. destruct Haz as [m0 [Hm0 Haz]].
  apply h1b_eval_zero_inv in Hm0; subst m0.
  destruct (per_univ_elem_realize _ _ _ _ Hperz) as [_ [Hrz2 _]].
  destruct (Hrz2 _ _ HRz s) as [MZ' [HMZ' _]].
  (* MS *)
  assert (Hρ2 : ctx_rel (A :: a_nat :: Γ) (A :: a_nat :: Γ) (extend_env (extend_env ρ x) (d_neut b (d_var (S s)))) (extend_env (extend_env ρ x) (d_neut b (d_var (S s))))).
  { eapply ctx_rel_extend with (i := i) (R := Rb); [apply h1b_ctx_rel_nat; exact Hρ | | ].
    - exists b, b. repeat split; try assumption.
    - apply Hrb3. apply per_bot_var. }
  destruct (h1b_sem_exp _ _ _ HMS _ Hρ2) as [is [Rs [bs0 [ms [Hbs0 [Hms [Hpers HRs]]]]]]].
  apply h1b_eval_WWs in Hbs0.
  destruct (per_univ_elem_realize _ _ _ _ Hpers) as [_ [Hrs2 _]].
  destruct (Hrs2 _ _ HRs (S (S s))) as [MS' [HMS' _]].
  destruct (Hc s) as [M0 [HM0 _]].
  eexists. split; eapply read_ne_natrec; eassumption.
Qed.

(* ====================== glue part ====================== *)
Lemma h1b_glu_type : forall Γ A i Δ σ ρ, glu_exp Γ A {{{ Type@i }}} -> glu_ctx Δ σ Γ ρ ->
  exists R P El a, {{ ⟦ A ⟧ ρ ↘ a }} /\ glu_univ_elem i R P El a /\ P Δ {{{ A[σ] }}} /\
    (forall Δ' τ W, {{ Δ' ⊢w τ : Δ }} -> {{ Rtyp a in (length Δ') ↘ W }} -> {{ Δ' ⊢ A[σ][τ] ≈ W : Type@i }}).
Proof.
  intros * [_ H] Hctx.
  destruct (H _ _ _ Hctx) as [i0 [R [P [El [a0 [m [Ha0 [Hm [Hglu Hel]]]]]]]]].
  apply h1b_eval_typ_inv in Ha0; subst a0.
  destruct (glu_univ_elem_univ_inv _ _ _ _ _ Hglu) as [_ [_ [_ Hequiv]]].
  apply Hequiv in Hel. destruct Hel as [_ [_ [_ [R' [P' [El' [Hg [HP Hesc]]]]]]]].
  exists R', P', El', m. repeat split; assumption.
Qed.

Lemma h1b_glu_nat_typ : forall Δ N m, glu_nat Δ N m -> {{ Δ ⊢ N : ℕ }}.
Proof.
  intros * H. inversion H; subst.
  - destruct (presup_exp_eq _ _ _ _ H0) as [? _]. assumption.
  - destruct (presup_exp_eq _ _ _ _ H1) as [? _]. assumption.
  - assumption.
Qed.

Lemma h1b_nat_glu : glu_univ_elem 0 per_nat nat_glu_typ_pred (nat_glu_exp_pred per_nat) d_nat.
Proof.
  apply glu_univ_elem_nat_intro; intros; unfold rel_equiv, typ_pred_equiv, exp_pred_equiv; intros; tauto.
Qed.

Lemma h1b_ctx_ext_nat : forall Δ σ Γ ρ N m, glu_ctx Δ σ Γ ρ -> {{ Δ ⊢ N : ℕ }} -> glu_nat Δ N m -> per_nat m m ->
  glu_ctx Δ {{{ σ,,N }}} (a_nat :: Γ) (extend_env ρ m).
Proof.
  intros * Hctx HN Hnat Hper.
  pose proof (glu_ctx_sub _ _ _ _ Hctx) as Hσ.
  destruct (glu_ctx_wf _ _ _ _ Hctx) as [HΔ HΓ].
  eapply glu_ctx_extend with (i := 0) (R := per_nat) (P := nat_glu_typ_pred) (El := nat_glu_exp_pred per_nat) (a := d_nat).
  - apply h1b_nat_wf; exact HΓ.
  - exact Hctx.
  - constructor.
  - apply h1b_nat_glu.
  - exists 0. eapply h1b_nat_ty; exact Hσ.
  - repeat split.
    + eapply h1b_N_typ; eassumption.
    + exact Hper.
    + exists 0. eapply h1b_nat_ty; exact Hσ.
    + exact Hnat.
Qed.

Lemma h1b_ctx_var : forall Δ σ Γ A k i R P El a A1 ρ, glu_ctx Δ σ Γ ρ -> {{ Γ ⊢ A : Type@k }} -> {{ ⟦ A ⟧ ρ ↘ a }} ->
  glu_univ_elem i R P El a -> P Δ {{{ A[σ] }}} -> {{ Δ ⊢ A1 ≈ A[σ] : Type@k }} ->
  glu_ctx {{{ Δ, A1 }}} {{{ q σ }}} (A :: Γ) (extend_env ρ (d_neut a (d_var (length Δ)))).
Proof.
  intros * Hctx HA Ha Hglu HP HA1.
  pose proof (glu_ctx_sub _ _ _ _ Hctx) as Hσ.
  destruct (presup_exp_eq _ _ _ _ HA1) as [HA1t _].
  pose proof (h1b_wf_ext _ _ _ HA1t) as Hwf.
  assert (HWk : {{ Δ, A1 ⊢w Wk : Δ }}) by (apply weakening_wk_only; exact Hwf).
  assert (HWks : {{ Δ, A1 ⊢s Wk : Δ }}) by (apply wf_sub_weaken; exact Hwf).
  assert (HAσ : {{ Δ, A1 ⊢ A[σ∘Wk] ≈ A[σ][Wk] : Type@k }}) by (eapply h1b_comp_typ; eassumption).
  assert (HA1W : {{ Δ, A1 ⊢ A1[Wk] ≈ A[σ∘Wk] : Type@k }}).
  { eapply wf_exp_eq_trans; [eapply h1b_sub_cong_typ; [exact HA1 | apply sub_eq_refl; exact HWks] | ].
    apply wf_exp_eq_sym; exact HAσ. }
  eapply glu_ctx_extend with (A := A) (k := k) (Δ := A1 :: Δ) (σ := {{{ σ∘Wk }}}) (i := i) (R := R) (P := P) (El := El) (a := a).
  - exact HA.
  - eapply glu_ctx_mono; eassumption.
  - exact Ha.
  - exact Hglu.
  - eapply glu_univ_elem_typ_conv with (A := {{{ A[σ][Wk] }}}); [exact Hglu | eapply glu_univ_elem_typ_mono; [exact Hglu | exact HP | exact HWk] | apply wf_exp_eq_sym; exact HAσ].
  - eapply glu_univ_elem_exp_conv_typ with (A := {{{ A1[Wk] }}}); [exact Hglu | | exact HA1W].
    eapply glu_univ_elem_var; [exact Hglu | ].
    eapply glu_univ_elem_typ_conv; [exact Hglu | exact HP | apply wf_exp_eq_sym; exact HA1].
Qed.

Lemma h1b_A1eq : forall Δ' τ Δ σ Γ A i, {{ Δ' ⊢s τ : Δ }} -> {{ Δ ⊢s σ : Γ }} -> {{ Γ, ℕ ⊢ A : Type@i }} ->
  {{ Δ', ℕ ⊢ A[q σ][q τ] ≈ A[q (σ∘τ)] : Type@i }}.
Proof.
  intros * Hτ Hσ HA. destruct (presup_sub _ _ _ Hσ) as [HΔ HΓ].
  assert (HqN : {{ Δ, ℕ ⊢s q σ : Γ, ℕ }}) by (apply h1b_q_nat; exact Hσ).
  assert (HqτN : {{ Δ', ℕ ⊢s q τ : Δ, ℕ }}) by (apply h1b_q_nat; exact Hτ).
  assert (HQ : {{ Δ', ℕ ⊢s (q σ)∘(q τ) ≈ q (σ∘τ) : Γ, ℕ }}).
  { eapply h1b_q_comp; [exact Hτ | exact Hσ | apply h1b_nat_wf; exact HΓ | apply wf_exp_eq_sym; eapply h1b_nat_ty; exact Hσ | apply wf_exp_eq_sym; eapply h1b_nat_ty; exact Hτ]. }
  eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym; eapply h1b_comp_typ; [exact HqτN | exact HqN | exact HA] | ].
  eapply h1b_sub_cong_typ; [apply exp_eq_refl; exact HA | exact HQ].
Qed.

Lemma h1b_main : forall Γ A i MZ MS Δ σ ρ,
  glu_exp {{{ Γ, ℕ }}} A {{{ Type@i }}} -> glu_exp Γ MZ {{{ A[Id,,zero] }}} -> glu_exp {{{ Γ, ℕ, A }}} MS {{{ A[Wk∘Wk,,succ #1] }}} ->
  glu_ctx Δ σ Γ ρ ->
  forall N m, glu_nat Δ N m -> per_nat m m ->
  exists a r j R P El, {{ ⟦ A ⟧ ρ ↦ m ↘ a }} /\ {{ rec m ⟦return A | zero -> MZ | succ -> MS end⟧ ρ ↘ r }} /\
    glu_univ_elem j R P El a /\ El Δ {{{ ^(h1b_rec A MZ MS σ N) }}} {{{ A[σ,,N] }}} r.
Proof.
  intros * hA hMZ hMS Hctx.
  pose proof (glu_exp_wf _ _ _ hA) as HAw. pose proof (glu_exp_wf _ _ _ hMZ) as HMZw. pose proof (glu_exp_wf _ _ _ hMS) as HMSw.
  pose proof (glu_ctx_sub _ _ _ _ Hctx) as Hσ.
  destruct (glu_ctx_wf _ _ _ _ Hctx) as [HΔ HΓ].
  intros N m Hnat. induction Hnat as [Δ0 N0 HN0 | Δ0 N0 N' m' HN' HN0 Hnat IH | Δ0 N0 a c HN0 Hne]; intros Hper.
  - (* zero *)
    destruct hMZ as [_ HMZ]. destruct (HMZ _ _ _ Hctx) as [j [R [P [El [a1 [mz [Ha1 [Hmz [Hglu Hel]]]]]]]]].
    apply h1b_eval_id_ext in Ha1. destruct Ha1 as [m0 [Hm0 Ha1]]. apply h1b_eval_zero_inv in Hm0; subst m0.
    exists a1, mz, j, R, P, El. split; [exact Ha1 | split; [constructor; exact Hmz | split; [exact Hglu | ]]].
    eapply glu_univ_elem_exp_conv; [exact Hglu | | ].
    + eapply glu_univ_elem_exp_conv_typ; [exact Hglu | exact Hel | eapply h1b_ty_zero; eassumption].
    + apply wf_exp_eq_sym. eapply h1b_rec_zero; eassumption.
  - (* succ *)
    inversion Hper; subst.
    destruct (IH Hctx Hσ HΔ H1) as [a' [r' [j' [R' [P' [El' [Ha' [Hr' [Hglu' Hel']]]]]]]]].
    pose proof (h1b_ctx_ext_nat Δ0 σ Γ ρ N' m' Hctx HN' Hnat H1) as Hc1.
    pose proof (glu_univ_elem_elem_typ_pred _ _ _ _ _ _ _ _ _ Hglu' Hel') as HP'.
    pose proof (glu_ctx_extend _ _ _ _ _ _ _ _ _ _ _ _ _ HAw Hc1 Ha' Hglu' HP' Hel') as Hc2.
    destruct hMS as [_ HMS]. destruct (HMS _ _ _ Hc2) as [j [R [P [El [a2 [ms [Ha2 [Hms [Hglu Hel]]]]]]]]].
    apply h1b_eval_WWs in Ha2.
    exists a2, ms, j, R, P, El. split; [exact Ha2 | split; [eapply eval_natrec_succ; eassumption | split; [exact Hglu | ]]].
    pose proof (h1b_rec_typ _ _ _ _ _ _ _ N' HAw HMZw HMSw Hσ HN') as HR'.
    eapply glu_univ_elem_exp_conv; [exact Hglu | | ].
    + eapply glu_univ_elem_exp_conv_typ; [exact Hglu | exact Hel | eapply h1b_ty_succ; eassumption].
    + apply wf_exp_eq_sym. eapply h1b_rec_succ; eassumption.
  - (* neutral *)
    inversion Hper; subst.
    pose proof (glu_nat_neut Δ0 N0 a c HN0 Hne) as Hnat0.
    pose proof (h1b_ctx_ext_nat Δ0 σ Γ ρ N0 (d_neut a c) Hctx HN0 Hnat0 Hper) as Hc1.
    destruct (h1b_glu_type _ _ _ _ _ _ hA Hc1) as [R1 [P1 [El1 [a1 [Ha1 [Hg1 [HP1 _]]]]]]].
    destruct hMZ as [_ HMZ]. destruct (HMZ _ _ _ Hctx) as [j [R [P [El [bz [mz [Hbz [Hmz _]]]]]]]].
    exists a1, (d_neut a1 (d_natrec ρ A mz MS c)), i, R1, P1, El1.
    split; [exact Ha1 | split; [econstructor; eassumption | split; [exact Hg1 | ]]].
    assert (Hbot : per_bot c c) by assumption.
    pose proof (h1b_rec_typ _ _ _ _ _ _ _ N0 HAw HMZw HMSw Hσ HN0) as Hrt.
    eapply glu_univ_elem_reflect with (c := d_natrec ρ A mz MS c); [exact Hg1 | | | exact Hrt | ].
    + exact HP1.
    + eapply h1b_per_bot_natrec; [exact HAw | exact HMZw | exact HMSw | eapply glu_ctx_ctx_rel; exact Hctx | exact Hmz | exact Hbot].
    + intros Δ' τ Hτ.
      pose proof (weakening_sub _ _ _ Hτ) as Hτs.
      destruct (weakening_ctx _ _ _ Hτ) as [HΔ' _].
      destruct (Hne _ _ Hτ) as [L0 [HL0 HNL]].
      pose proof (glu_ctx_mono _ _ _ _ _ _ Hctx Hτ) as Hctx'.
      pose proof (wf_sub_compose _ _ _ _ _ Hτs Hσ) as Hστ.
      assert (HNL' : {{ Δ' ⊢ N0[τ] ≈ L0 : ℕ }}) by (eapply exp_eq_conv; [exact HNL | eapply h1b_nat_ty; exact Hτs]).
      assert (Hwfℕ : {{ ⊢ Δ', ℕ }}) by (eapply wf_ctx_extend; [exact HΔ' | apply h1b_nat_wf; exact HΔ']).
      assert (Hcv : glu_ctx {{{ Δ', ℕ }}} {{{ q (σ∘τ) }}} (a_nat :: Γ) (extend_env ρ (d_neut d_nat (d_var (length Δ'))))).
      { eapply h1b_ctx_var with (k := 0) (i := 0) (R := per_nat) (P := nat_glu_typ_pred) (El := nat_glu_exp_pred per_nat) (a := d_nat) (A := a_nat);
          [exact Hctx' | apply h1b_nat_wf; exact HΓ | constructor | apply h1b_nat_glu | exists 0; eapply h1b_nat_ty; exact Hστ | ].
        apply wf_exp_eq_sym. eapply h1b_nat_ty; exact Hστ. }
      destruct (h1b_glu_type _ _ _ _ _ _ hA Hcv) as [R2 [P2 [El2 [b [Hb [Hg2 [HP2 Hesc2]]]]]]].
      destruct (glu_univ_elem_typ_escape _ _ _ _ _ _ _ Hg2 HP2) as [B' [k [HB' _]]].
      assert (HqN : {{ Δ', ℕ ⊢s q (σ∘τ) : Γ, ℕ }}) by (apply h1b_q_nat; exact Hστ).
      assert (HBeq : {{ Δ', ℕ ⊢ A[q (σ∘τ)] ≈ B' : Type@i }}).
      { eapply wf_exp_eq_trans; [apply wf_exp_eq_sym; eapply wf_exp_eq_sub_id; eapply h1b_sub_typ; eassumption | ].
        eapply Hesc2; [apply weakening_id; exact Hwfℕ | exact HB']. }
      destruct (HMZ _ _ _ Hctx') as [j' [R3 [P3 [El3 [bz' [mz' [Hbz' [Hmz' [Hg3 Hel3]]]]]]]]].
      pose proof (eval_exp_det _ _ _ _ Hmz Hmz'); subst mz'.
      apply h1b_eval_id_ext in Hbz'. destruct Hbz' as [m0 [Hm0 Hbz']]. apply h1b_eval_zero_inv in Hm0; subst m0.
      destruct (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ _ Hg3 Hel3) as [MZ' [HMZ'r HMZ'e]].
      pose proof (h1b_A1eq _ _ _ _ _ _ _ Hτs Hσ HAw) as HA1eq.
      assert (Hcv2 : glu_ctx ({{{ A[q σ][q τ] }}} :: a_nat :: Δ') {{{ q (q (σ∘τ)) }}} (A :: a_nat :: Γ)
        (extend_env (extend_env ρ (d_neut d_nat (d_var (length Δ')))) (d_neut b (d_var (length (a_nat :: Δ')))))).
      { eapply h1b_ctx_var with (k := i) (i := i) (R := R2) (P := P2) (El := El2) (a := b); [exact Hcv | exact HAw | exact Hb | exact Hg2 | exact HP2 | exact HA1eq]. }
      destruct hMS as [_ HMS]. destruct (HMS _ _ _ Hcv2) as [j2 [R4 [P4 [El4 [bs [ms [Hbs [Hms [Hg4 Hel4]]]]]]]]].
      apply h1b_eval_WWs in Hbs.
      destruct (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ _ Hg4 Hel4) as [MS' [HMS'r HMS'e]].
      exists (ne_natrec B' MZ' MS' L0). split.
      * eapply read_ne_natrec; [exact Hb | exact HB' | exact Hbz' | exact HMZ'r | exact Hbs | exact Hms | exact HMS'r | exact HL0].
      * refine (h1b_rec_sub Γ A i MZ MS Δ0 σ Δ' τ N0 (ne_to_exp L0) (nf_to_exp B') (nf_to_exp MZ') (nf_to_exp MS') HAw HMZw HMSw Hσ Hτs HN0
          HNL' HBeq HMZ'e HMS'e).
Qed.

Lemma glu_wf_natrec :
  `( glu_exp {{{ Γ, ℕ }}} A {{{ Type@i }}} ->
     glu_exp Γ MZ {{{ A[Id,,zero] }}} ->
     glu_exp {{{ Γ, ℕ, A }}} MS {{{ A[Wk∘Wk,,succ #1] }}} ->
     glu_exp Γ M {{{ ℕ }}} ->
     glu_exp Γ {{{ rec M return A | zero -> MZ | succ -> MS end }}} {{{ A[Id,,M] }}} ).
Proof.
  intros * hA hMZ hMS hM.
  pose proof (glu_exp_wf _ _ _ hA) as HAw. pose proof (glu_exp_wf _ _ _ hMZ) as HMZw.
  pose proof (glu_exp_wf _ _ _ hMS) as HMSw. pose proof (glu_exp_wf _ _ _ hM) as HMw.
  split.
  { eapply wf_natrec; eassumption. }
  intros Δ σ ρ Hctx.
  pose proof (glu_ctx_sub _ _ _ _ Hctx) as Hσ.
  destruct hM as [_ HM]. destruct (HM _ _ _ Hctx) as [i0 [R0 [P0 [El0 [a0 [m0 [Ha0 [Hm0 [Hg0 Hel0]]]]]]]]].
  apply h1b_eval_nat_inv in Ha0; subst a0.
  destruct (glu_univ_elem_nat_inv _ _ _ _ Hg0) as [HR0 [_ HEl0]].
  apply HEl0 in Hel0. destruct Hel0 as [_ [HRm [_ Hnat]]].
  apply HR0 in HRm.
  destruct (h1b_main _ _ _ _ _ _ _ _ hA hMZ hMS Hctx _ _ Hnat HRm) as [a [r [j [R [P [El [Ha [Hr [Hg Hel]]]]]]]]].
  exists j, R, P, El, a, r. repeat split.
  - apply h1b_eval_id_ext. exists m0. split; assumption.
  - eapply eval_exp_natrec; eassumption.
  - exact Hg.
  - eapply glu_univ_elem_exp_conv_typ with (A := {{{ A[σ,,M[σ]] }}}); [exact Hg | | ].
    + eapply glu_univ_elem_exp_conv; [exact Hg | exact Hel | ].
      apply wf_exp_eq_sym. eapply wf_exp_eq_natrec_sub; eassumption.
    + apply wf_exp_eq_sym. eapply h1b_F0; [exact Hσ | exact HMw | exact HAw].
Qed.

(* ======== Case_H2.v ======== *)
(* Case lemmas glu_wf_pi, glu_wf_fn, glu_wf_app (team H2). *)
From Stdlib Require Import Lia List Relations.Relation_Definitions.
Generalizable All Variables.

(* ================= syntactic toolbox ================= *)
Lemma h2_ctx_ext : `( {{ Γ ⊢ A : Type@i }} -> {{ ⊢ Γ, A }} ).
Proof. intros. destruct (presup_exp _ _ _ H) as [? _]. eapply wf_ctx_extend; eassumption. Qed.

Lemma h2_typ_sub : `( {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ Type@i[σ] ≈ Type@i : Type@(S i) }} ).
Proof. intros. eapply wf_exp_eq_typ_sub; eassumption. Qed.

(* type judgments are insensitive to the universe-substitution annotation *)
Lemma h2_eq_sub_typ : `( {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ M ≈ M' : Type@i[σ] }} -> {{ Γ ⊢ M ≈ M' : Type@i }} ).
Proof. intros. eapply exp_eq_conv; [eassumption | eapply h2_typ_sub; eassumption]. Qed.

Lemma h2_exp_sub_typ : `( {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ A[σ] : Type@i }} ).
Proof.
  intros. eapply exp_conv; [eapply wf_exp_sub; eassumption | eapply h2_typ_sub; eassumption].
Qed.

Lemma h2_comp_typ : `( {{ Γ ⊢s τ : Γ' }} -> {{ Γ' ⊢s σ : Γ'' }} -> {{ Γ'' ⊢ A : Type@i }} ->
  {{ Γ ⊢ A[σ][τ] ≈ A[σ∘τ] : Type@i }} ).
Proof.
  intros. eapply h2_eq_sub_typ with (σ := {{{ σ∘τ }}}); [eapply wf_sub_compose; eassumption|].
  eapply wf_exp_eq_sym. eapply wf_exp_eq_sub_compose; eassumption.
Qed.

Lemma h2_comp_typ' : `( {{ Γ ⊢s τ : Γ' }} -> {{ Γ' ⊢s σ : Γ'' }} -> {{ Γ'' ⊢ A : Type@i }} ->
  {{ Γ ⊢ A[σ∘τ] ≈ A[σ][τ] : Type@i }} ).
Proof. intros. eapply wf_exp_eq_sym. eapply h2_comp_typ; eassumption. Qed.

Lemma h2_sub_q : `( {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ, A[σ] ⊢s q σ : Δ, A }} ).
Proof.
  intros.
  assert (HA : {{ Γ ⊢ A[σ] : Type@i }}) by (eapply h2_exp_sub_typ; eassumption).
  assert (Hc : {{ ⊢ Γ, A[σ] }}) by (eapply h2_ctx_ext; eassumption).
  assert (Hwk : {{ Γ, A[σ] ⊢s Wk : Γ }}) by (eapply wf_sub_weaken; eassumption).
  simpl. eapply wf_sub_extend; [eapply wf_sub_compose; eassumption | eassumption |].
  eapply exp_conv.
  - eapply wf_vlookup; [exact Hc | constructor].
  - eapply h2_comp_typ; [exact Hwk | eassumption | eassumption].
Qed.

Lemma h2_ty_eq : `( {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ A[σ] ≈ A[σ'] : Type@i }} ).
Proof.
  intros. destruct (presup_sub_eq _ _ _ _ H) as [Hs _].
  eapply h2_eq_sub_typ; [exact Hs|]. eapply wf_exp_eq_sub_cong; [apply exp_eq_refl; eassumption | eassumption].
Qed.

Lemma h2_ext_sub : `( {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@k }} -> {{ Δ' ⊢s τ : Δ }} -> {{ Δ' ⊢ N : A[σ][τ] }} ->
  {{ Δ' ⊢s τ,,N : Δ, A[σ] }} ).
Proof.
  intros. eapply wf_sub_extend; [eassumption | eapply h2_exp_sub_typ; eassumption | eassumption].
Qed.

Lemma h2_q_ext : `( {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@k }} -> {{ Δ' ⊢s τ : Δ }} -> {{ Δ' ⊢ N : A[σ][τ] }} ->
  {{ Δ' ⊢s (q σ)∘(τ,,N) ≈ (σ∘τ),,N : Γ, A }} ).
Proof.
  intros.
  assert (HA : {{ Δ ⊢ A[σ] : Type@k }}) by (eapply h2_exp_sub_typ; eassumption).
  assert (Hc : {{ ⊢ Δ, A[σ] }}) by (eapply h2_ctx_ext; eassumption).
  assert (Hwk : {{ Δ, A[σ] ⊢s Wk : Δ }}) by (eapply wf_sub_weaken; eassumption).
  assert (He : {{ Δ' ⊢s τ,,N : Δ, A[σ] }}) by (eapply h2_ext_sub; eassumption).
  assert (Hσw : {{ Δ, A[σ] ⊢s σ∘Wk : Γ }}) by (eapply wf_sub_compose; eassumption).
  assert (Hv0 : {{ Δ, A[σ] ⊢ #0 : A[σ∘Wk] }}).
  { eapply exp_conv; [eapply wf_vlookup; [exact Hc | constructor] | eapply h2_comp_typ; eassumption]. }
  assert (Hs1 : {{ Δ' ⊢s (σ∘Wk)∘(τ,,N) ≈ σ∘τ : Γ }}).
  { eapply wf_sub_eq_trans.
    - eapply wf_sub_eq_compose_assoc; [eassumption | exact Hwk | exact He].
    - eapply wf_sub_eq_compose_cong.
      + eapply wf_sub_eq_p_extend; [eassumption | exact HA | eassumption].
      + apply sub_eq_refl; eassumption. }
  simpl. eapply wf_sub_eq_trans.
  - eapply wf_sub_eq_extend_compose; [exact Hσw | eassumption | exact Hv0 | exact He].
  - eapply wf_sub_eq_extend_cong; [exact Hs1 | eassumption |].
    eapply exp_eq_conv.
    + eapply wf_exp_eq_var_0_sub; [eassumption | exact HA | eassumption].
    + eapply wf_exp_eq_trans; [eapply h2_comp_typ; eassumption |].
      eapply wf_exp_eq_sym. eapply h2_ty_eq; [exact Hs1 | eassumption].
Qed.

Lemma h2_B_comp : `( {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@j }} -> {{ Γ, A ⊢ B : Type@k }} ->
  {{ Δ' ⊢s τ : Δ }} -> {{ Δ' ⊢ N : A[σ][τ] }} ->
  {{ Δ' ⊢ B[q σ][τ,,N] ≈ B[(σ∘τ),,N] : Type@k }} ).
Proof.
  intros.
  assert (Hq : {{ Δ, A[σ] ⊢s q σ : Γ, A }}) by (eapply h2_sub_q; eassumption).
  assert (He : {{ Δ' ⊢s τ,,N : Δ, A[σ] }}) by (eapply h2_ext_sub; eassumption).
  eapply wf_exp_eq_trans; [eapply h2_comp_typ; eassumption|].
  eapply h2_ty_eq; [eapply h2_q_ext; eassumption | eassumption].
Qed.

Lemma h2_N_id : `( {{ Δ ⊢ N : A }} -> {{ Δ ⊢ N : A[Id] }} ).
Proof.
  intros. destruct (presup_exp _ _ _ H) as [? [i ?]].
  eapply exp_conv; [eassumption|]. eapply wf_exp_eq_sym. eapply wf_exp_eq_sub_id; eassumption.
Qed.

Lemma h2_B_inst : `( {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@j }} -> {{ Γ, A ⊢ B : Type@k }} ->
  {{ Δ ⊢ N : A[σ] }} ->
  {{ Δ ⊢ B[q σ][Id,,N] ≈ B[σ,,N] : Type@k }} ).
Proof.
  intros.
  assert (HN : {{ Δ ⊢ N : A[σ][Id] }}) by (apply h2_N_id; assumption).
  assert (Hid : {{ ⊢ Δ }}) by (destruct (presup_sub _ _ _ H); assumption).
  eapply wf_exp_eq_trans; [eapply h2_B_comp; [eassumption | eassumption | eassumption | apply wf_sub_id; exact Hid | exact HN] |].
  eapply h2_ty_eq; [| eassumption].
  eapply wf_sub_eq_extend_cong.
  - eapply wf_sub_eq_id_compose_left; eassumption.
  - eassumption.
  - eapply exp_eq_conv; [apply exp_eq_refl; exact H2 |].
    eapply h2_ty_eq; [apply wf_sub_eq_sym; eapply wf_sub_eq_id_compose_left; eassumption | eassumption].
Qed.

Lemma h2_q_id : `( {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@j }} -> {{ Δ ⊢ N : A[σ] }} ->
  {{ Δ ⊢s (q σ)∘(Id,,N) ≈ σ,,N : Γ, A }} ).
Proof.
  intros.
  assert (HN : {{ Δ ⊢ N : A[σ][Id] }}) by (apply h2_N_id; assumption).
  assert (Hid : {{ ⊢ Δ }}) by (destruct (presup_sub _ _ _ H); assumption).
  eapply wf_sub_eq_trans; [eapply h2_q_ext; [eassumption | eassumption | apply wf_sub_id; exact Hid | exact HN] |].
  eapply wf_sub_eq_extend_cong.
  - eapply wf_sub_eq_id_compose_left; eassumption.
  - eassumption.
  - eapply exp_eq_conv; [apply exp_eq_refl; exact H1 |].
    eapply h2_ty_eq; [apply wf_sub_eq_sym; eapply wf_sub_eq_id_compose_left; eassumption | eassumption].
Qed.

Lemma h2_fn_beta : `( {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@k }} -> {{ Γ, A ⊢ B : Type@k }} -> {{ Γ, A ⊢ M : B }} ->
  {{ Δ' ⊢s τ : Δ }} -> {{ Δ' ⊢ N : A[σ][τ] }} ->
  {{ Δ' ⊢ (λ A M)[σ][τ] N ≈ M[(σ∘τ),,N] : B[(σ∘τ),,N] }} ).
Proof.
  intros.
  assert (Hs' : {{ Δ' ⊢s σ∘τ : Γ }}) by (eapply wf_sub_compose; eassumption).
  assert (HN' : {{ Δ' ⊢ N : A[σ∘τ] }}).
  { eapply exp_conv; [eassumption | eapply h2_comp_typ; eassumption]. }
  assert (HA' : {{ Δ' ⊢ A[σ∘τ] : Type@k }}) by (eapply h2_exp_sub_typ; eassumption).
  assert (Hq : {{ Δ', A[σ∘τ] ⊢s q (σ∘τ) : Γ, A }}) by (eapply h2_sub_q; eassumption).
  assert (HB' : {{ Δ', A[σ∘τ] ⊢ B[q (σ∘τ)] : Type@k }}) by (eapply h2_exp_sub_typ; eassumption).
  assert (HM' : {{ Δ', A[σ∘τ] ⊢ M[q (σ∘τ)] : B[q (σ∘τ)] }}) by (eapply wf_exp_sub; eassumption).
  assert (Hpi : {{ Δ' ⊢ (Π A B)[σ∘τ] ≈ Π A[σ∘τ] B[q (σ∘τ)] : Type@k }}) by (eapply wf_exp_eq_pi_sub; eassumption).
  assert (HF : {{ Δ' ⊢ (λ A M)[σ][τ] ≈ λ A[σ∘τ] M[q (σ∘τ)] : Π A[σ∘τ] B[q (σ∘τ)] }}).
  { eapply exp_eq_conv; [| exact Hpi].
    eapply wf_exp_eq_trans.
    - eapply wf_exp_eq_sym. eapply wf_exp_eq_sub_compose; [eassumption | eassumption | eapply wf_fn; eassumption].
    - eapply wf_exp_eq_fn_sub; eassumption. }
  assert (Happ : {{ Δ' ⊢ (λ A M)[σ][τ] N ≈ (λ A[σ∘τ] M[q (σ∘τ)]) N : B[q (σ∘τ)][Id,,N] }}).
  { eapply wf_exp_eq_app_cong; [exact HA' | exact HB' | exact HF | apply exp_eq_refl; exact HN']. }
  assert (Hbeta : {{ Δ' ⊢ (λ A[σ∘τ] M[q (σ∘τ)]) N ≈ M[q (σ∘τ)][Id,,N] : B[q (σ∘τ)][Id,,N] }}).
  { eapply wf_exp_eq_pi_beta; eassumption. }
  assert (HBi : {{ Δ' ⊢ B[q (σ∘τ)][Id,,N] ≈ B[(σ∘τ),,N] : Type@k }}) by (eapply h2_B_inst; eassumption).
  assert (Hqe : {{ Δ' ⊢s (q (σ∘τ))∘(Id,,N) ≈ (σ∘τ),,N : Γ, A }}) by (eapply h2_q_id; eassumption).
  assert (HId : {{ Δ' ⊢s Id,,N : Δ', A[σ∘τ] }}).
  { eapply wf_sub_extend; [apply wf_sub_id; destruct (presup_sub _ _ _ Hs'); assumption | exact HA' |].
    apply h2_N_id; exact HN'. }
  assert (Hm : {{ Δ' ⊢ M[q (σ∘τ)][Id,,N] ≈ M[(σ∘τ),,N] : B[(σ∘τ),,N] }}).
  { eapply exp_eq_conv.
    - eapply wf_exp_eq_trans.
      + eapply wf_exp_eq_sym. eapply wf_exp_eq_sub_compose; [exact HId | exact Hq | eassumption].
      + eapply wf_exp_eq_sub_cong; [apply exp_eq_refl; eassumption | exact Hqe].
    - eapply h2_ty_eq; [exact Hqe | eassumption]. }
  eapply wf_exp_eq_trans; [| exact Hm].
  eapply exp_eq_conv; [| exact HBi].
  eapply wf_exp_eq_trans; [exact Happ | exact Hbeta].
Qed.

Lemma h2_app_sub : `( {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@i }} -> {{ Γ, A ⊢ B : Type@i }} ->
  {{ Γ ⊢ M : Π A B }} -> {{ Γ ⊢ N : A }} ->
  {{ Δ ⊢ M[σ][Id] N[σ] ≈ (M N)[σ] : B[σ,,N[σ]] }} ).
Proof.
  intros.
  assert (HA' : {{ Δ ⊢ A[σ] : Type@i }}) by (eapply h2_exp_sub_typ; eassumption).
  assert (Hq : {{ Δ, A[σ] ⊢s q σ : Γ, A }}) by (eapply h2_sub_q; eassumption).
  assert (HB' : {{ Δ, A[σ] ⊢ B[q σ] : Type@i }}) by (eapply h2_exp_sub_typ; eassumption).
  assert (HNσ : {{ Δ ⊢ N[σ] : A[σ] }}) by (eapply wf_exp_sub; eassumption).
  assert (Hpi : {{ Δ ⊢ (Π A B)[σ] ≈ Π A[σ] B[q σ] : Type@i }}) by (eapply wf_exp_eq_pi_sub; eassumption).
  assert (HMσ : {{ Δ ⊢ M[σ] : (Π A B)[σ] }}) by (eapply wf_exp_sub; eassumption).
  assert (Hmid : {{ Δ ⊢ M[σ][Id] ≈ M[σ] : Π A[σ] B[q σ] }}).
  { eapply exp_eq_conv; [eapply wf_exp_eq_sub_id; exact HMσ | exact Hpi]. }
  assert (Happ : {{ Δ ⊢ M[σ][Id] N[σ] ≈ M[σ] N[σ] : B[q σ][Id,,N[σ]] }}).
  { eapply wf_exp_eq_app_cong; [exact HA' | exact HB' | exact Hmid | apply exp_eq_refl; exact HNσ]. }
  assert (Hsub : {{ Δ ⊢ (M N)[σ] ≈ M[σ] N[σ] : B[σ,,N[σ]] }}) by (eapply wf_exp_eq_app_sub; eassumption).
  assert (HBi : {{ Δ ⊢ B[q σ][Id,,N[σ]] ≈ B[σ,,N[σ]] : Type@i }}) by (eapply h2_B_inst; eassumption).
  eapply wf_exp_eq_trans; [| eapply wf_exp_eq_sym; exact Hsub].
  eapply exp_eq_conv; [exact Happ | exact HBi].
Qed.

Lemma h2_B_sub : `( {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@j }} -> {{ Γ, A ⊢ B : Type@k }} -> {{ Γ ⊢ N : A }} ->
  {{ Δ ⊢ B[σ,,N[σ]] ≈ B[Id,,N][σ] : Type@k }} ).
Proof.
  intros.
  assert (Hid : {{ ⊢ Γ }}) by (destruct (presup_sub _ _ _ H); assumption).
  assert (HNσ : {{ Δ ⊢ N[σ] : A[σ] }}) by (eapply wf_exp_sub; eassumption).
  assert (HN : {{ Γ ⊢ N : A[Id] }}) by (apply h2_N_id; assumption).
  assert (HI : {{ Γ ⊢s Id,,N : Γ, A }}).
  { eapply wf_sub_extend; [apply wf_sub_id; exact Hid | eassumption | exact HN]. }
  eapply wf_exp_eq_trans; [| eapply h2_comp_typ'; [exact H | exact HI | eassumption]].
  eapply h2_ty_eq; [| eassumption].
  eapply wf_sub_eq_trans with (σ' := {{{ (Id∘σ),,N[σ] }}}); [| eapply wf_sub_eq_sym; eapply wf_sub_eq_extend_compose; [apply wf_sub_id; exact Hid | eassumption | exact HN | exact H]].
  eapply wf_sub_eq_extend_cong.
  - apply wf_sub_eq_sym. eapply wf_sub_eq_id_compose_right; eassumption.
  - eassumption.
  - apply exp_eq_refl; exact HNσ.
Qed.

Ltac h2_det :=
  match goal with
  | H1 : eval_exp ?M ?ρ ?a, H2 : eval_exp ?M ?ρ ?b |- _ =>
      tryif constr_eq a b then fail else
      let E := fresh "E" in
      assert (E : a = b) by (eapply eval_exp_det; [exact H1 | exact H2]);
      first [subst a | subst b | rewrite E in *]; try clear E
  end.

(* ================= semantic helpers ================= *)
Lemma h2_glu_typ : forall Γ A i Δ σ ρ, glu_exp Γ A {{{ Type@i }}} -> glu_ctx Δ σ Γ ρ ->
  exists R P El a, {{ ⟦ A ⟧ ρ ↘ a }} /\ glu_univ_elem i R P El a /\ P Δ {{{ A[σ] }}} /\
    (forall Δ' τ W, {{ Δ' ⊢w τ : Δ }} -> {{ Rtyp a in (length Δ') ↘ W }} -> {{ Δ' ⊢ A[σ][τ] ≈ W : Type@i }}).
Proof.
  intros * [_ H] Hg.
  destruct (H _ _ _ Hg) as (i' & R & P & El & a & m & Ha & Hm & Hglu & HEl).
  inversion Ha; subst.
  destruct (glu_univ_elem_univ_inv _ _ _ _ _ Hglu) as (Hlt & HR & HP & HE).
  apply HE in HEl. destruct HEl as (_ & _ & _ & R' & P' & El' & Hg' & HP' & Hesc).
  exists R', P', El', m. repeat split; assumption.
Qed.

Lemma h2_ext : forall Γ A k Δ σ ρ i IR IP IEl a Δ' τ N c,
  {{ Γ ⊢ A : Type@k }} -> glu_ctx Δ σ Γ ρ -> {{ ⟦ A ⟧ ρ ↘ a }} -> glu_univ_elem i IR IP IEl a -> IP Δ {{{ A[σ] }}} ->
  {{ Δ' ⊢w τ : Δ }} -> IEl Δ' N {{{ A[σ][τ] }}} c -> glu_ctx Δ' {{{ (σ∘τ),,N }}} (A :: Γ) d{{{ ρ ↦ c }}}.
Proof.
  intros * HA Hg Ha Hglu HP Hw HEl.
  assert (Hτ : {{ Δ' ⊢s τ : Δ }}) by (apply weakening_sub; exact Hw).
  assert (Hσ : {{ Δ ⊢s σ : Γ }}) by (eapply glu_ctx_sub; exact Hg).
  assert (Hc : {{ Δ' ⊢ A[σ][τ] ≈ A[σ∘τ] : Type@k }}) by (eapply h2_comp_typ; eassumption).
  eapply glu_ctx_extend; [exact HA | eapply glu_ctx_mono; eassumption | exact Ha | exact Hglu | | ].
  - eapply glu_univ_elem_typ_conv with (A := {{{ A[σ][τ] }}}); [exact Hglu | eapply glu_univ_elem_typ_mono; [exact Hglu | exact HP | exact Hw] | exact Hc].
  - eapply glu_univ_elem_exp_conv_typ; [exact Hglu | exact HEl | exact Hc].
Qed.

Lemma h2_sem_pi : forall Γ A B k ρ a, {{ Γ ⊢ A : Type@k }} -> {{ Γ, A ⊢ B : Type@k }} -> ctx_rel Γ Γ ρ ρ ->
  {{ ⟦ A ⟧ ρ ↘ a }} -> exists R, per_univ_elem k R (d_pi a ρ B) (d_pi a ρ B).
Proof.
  intros * HA HB Hrel Ha.
  assert (Hs : sem_exp Γ {{{ Π A B }}} {{{ Π A B }}} {{{ Type@k }}}).
  { apply (proj1 (proj2 (proj2 completeness_fundamental))). eapply wf_pi; eassumption. }
  destruct Hs as [_ [i0 Hs]].
  destruct (Hs ρ ρ Hrel) as (R & (a1 & a1' & H1 & H1' & Hper) & (m & m' & Hm & Hm' & HR)).
  inversion H1; subst. inversion H1'; subst.
  destruct (per_univ_elem_univ_inv _ _ _ _ Hper) as (_ & _ & Hequiv).
  inversion Hm; subst. inversion Hm'; subst.
  repeat h2_det.
  apply Hequiv in HR. exact HR.
Qed.

Lemma h2_sem_fn : forall Γ A B M k R ρ a, {{ Γ ⊢ λ A M : Π A B }} -> ctx_rel Γ Γ ρ ρ ->
  {{ ⟦ A ⟧ ρ ↘ a }} -> per_univ_elem k R (d_pi a ρ B) (d_pi a ρ B) -> R (d_fn ρ M) (d_fn ρ M).
Proof.
  intros * HM Hrel Ha Hper.
  assert (Hs : sem_exp Γ {{{ λ A M }}} {{{ λ A M }}} {{{ Π A B }}}).
  { apply (proj1 (proj2 (proj2 completeness_fundamental))). exact HM. }
  destruct Hs as [_ [i0 Hs]].
  destruct (Hs ρ ρ Hrel) as (R0 & (a1 & a1' & H1 & H1' & Hper0) & (m & m' & Hm & Hm' & HR)).
  inversion H1; subst. inversion H1'; subst.
  repeat h2_det.
  inversion Hm; subst. inversion Hm'; subst.
  apply (per_univ_elem_right_irrel _ _ _ _ _ _ _ Hper0 Hper). exact HR.
Qed.

Lemma h2_pi_data : forall Γ A B k Δ σ ρ (IR : relation domain) (IP : typ_pred) (IEl : glu_exp_pred) (OR : domain -> relation domain) (OP : domain -> typ_pred) (OEl : domain -> glu_exp_pred) i (a : domain),
  {{ Γ ⊢ A : Type@k }} -> {{ Γ, A ⊢ B : Type@k }} -> glu_ctx Δ σ Γ ρ ->
  glu_univ_elem i IR IP IEl a -> IP Δ {{{ A[σ] }}} ->
  (forall c b, IR c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> glu_univ_elem i (OR c) (OP c) (OEl c) b) ->
  (forall Δ' τ N c, {{ Δ' ⊢w τ : Δ }} -> IEl Δ' N {{{ A[σ][τ] }}} c ->
     exists b i2 R2 P2 El2, {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ glu_univ_elem i2 R2 P2 El2 b /\ P2 Δ' {{{ B[(σ∘τ),,N] }}}) ->
  pi_sigma_data IP IEl OP a_pi k {{{ A[σ] }}} {{{ B[q σ] }}} Δ {{{ (Π A B)[σ] }}}.
Proof.
  intros * HA HB Hg Hglu HP Hfam Hcod.
  assert (Hσ : {{ Δ ⊢s σ : Γ }}) by (eapply glu_ctx_sub; exact Hg).
  unfold pi_sigma_data.
  refine (conj _ (conj _ (conj _ _))).
  - eapply h2_exp_sub_typ; eassumption.
  - eapply h2_exp_sub_typ; [eapply h2_sub_q; eassumption | eassumption].
  - eapply wf_exp_eq_pi_sub; eassumption.
  - intros Δ' τ Hw. split.
    + eapply glu_univ_elem_typ_mono; [exact Hglu | exact HP | exact Hw].
    + intros N c HEl.
      destruct (Hcod _ _ _ _ Hw HEl) as (b & i2 & R2 & P2 & El2 & Hb & Hg2 & HP2).
      pose proof (Hfam c b (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ Hglu HEl) Hb) as Hgo.
      repeat h2_det.
      destruct (glu_univ_elem_unique _ _ _ _ _ _ _ _ _ Hgo Hg2) as (_ & Hp & _).
      assert (Hτ : {{ Δ' ⊢s τ : Δ }}) by (apply weakening_sub; exact Hw).
      assert (HN : {{ Δ' ⊢ N : A[σ][τ] }}) by (eapply glu_univ_elem_elem_typ; [exact Hglu | exact HEl]).
      eapply glu_univ_elem_typ_conv; [exact Hgo | apply Hp; exact HP2 |].
      eapply wf_exp_eq_sym. eapply h2_B_comp; eassumption.
Qed.

Lemma h2_pi_esc : forall Γ A B i Δ σ ρ a IR IP IEl,
  glu_exp Γ A {{{ Type@i }}} -> glu_exp {{{ Γ, A }}} B {{{ Type@i }}} -> glu_ctx Δ σ Γ ρ -> {{ ⟦ A ⟧ ρ ↘ a }} ->
  glu_univ_elem i IR IP IEl a -> IP Δ {{{ A[σ] }}} ->
  (forall Δ' τ (W : nf), {{ Δ' ⊢w τ : Δ }} -> {{ Rtyp a in (length Δ') ↘ W }} -> {{ Δ' ⊢ A[σ][τ] ≈ W : Type@i }}) ->
  forall Δ' τ (W : nf), {{ Δ' ⊢w τ : Δ }} -> {{ Rtyp ^(d_pi a ρ B) in (length Δ') ↘ W }} -> {{ Δ' ⊢ (Π A B)[σ][τ] ≈ W : Type@i }}.
Proof.
  intros * HA HB Hg Ha Hglu HP Hesc Δ' τ W Hw Hr.
  inversion Hr as [| | ? ? ? ? ? ? ? Hra Hevb Hrb | | | ]; subst.
  rename Hra into HrA. 
  assert (Hτ : {{ Δ' ⊢s τ : Δ }}) by (apply weakening_sub; exact Hw).
  assert (Hσ : {{ Δ ⊢s σ : Γ }}) by (eapply glu_ctx_sub; exact Hg).
  assert (HAs := glu_exp_wf _ _ _ HA). assert (HBs := glu_exp_wf _ _ _ HB).
  assert (Hστ : {{ Δ' ⊢s σ∘τ : Γ }}) by (eapply wf_sub_compose; eassumption).
  assert (Hcomp : {{ Δ' ⊢ A[σ][τ] ≈ A[σ∘τ] : Type@i }}) by (eapply h2_comp_typ; eassumption).
  assert (HA1 : {{ Δ' ⊢ A[σ∘τ] ≈ ^(nf_to_exp A0) : Type@i }}).
  { eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym; exact Hcomp | eapply Hesc; eassumption]. }
  assert (HAτ : {{ Δ' ⊢ A[σ∘τ] : Type@i }}) by (eapply h2_exp_sub_typ; eassumption).
  assert (HPτ : IP Δ' {{{ A[σ∘τ] }}}).
  { eapply glu_univ_elem_typ_conv with (A := {{{ A[σ][τ] }}}); [exact Hglu | eapply glu_univ_elem_typ_mono; [exact Hglu | exact HP | exact Hw] | exact Hcomp]. }
  assert (Hc : {{ ⊢ Δ', A[σ∘τ] }}) by (eapply h2_ctx_ext; exact HAτ).
  assert (Hwk : {{ Δ', A[σ∘τ] ⊢w Wk : Δ' }}) by (apply weakening_wk_only; exact Hc).
  assert (Hvar := glu_univ_elem_var _ _ _ _ _ Δ' {{{ A[σ∘τ] }}} Hglu HPτ).
  assert (Hwkσ : {{ Δ', A[σ∘τ] ⊢s Wk : Δ' }}) by (apply weakening_sub; exact Hwk).
  assert (Hcw : {{ Δ', A[σ∘τ] ⊢ A[σ∘τ][Wk] ≈ A[(σ∘τ)∘Wk] : Type@i }}) by (eapply h2_comp_typ; eassumption).
  assert (Hg1 : glu_ctx Δ' {{{ σ∘τ }}} Γ ρ) by (eapply glu_ctx_mono; eassumption).
  assert (Hg2 : glu_ctx {{{ Δ', A[σ∘τ] }}} {{{ (σ∘τ)∘Wk }}} Γ ρ) by (eapply glu_ctx_mono; eassumption).
  assert (Hext : glu_ctx {{{ Δ', A[σ∘τ] }}} {{{ ((σ∘τ)∘Wk),,#0 }}} {{{ Γ, A }}} d{{{ ρ ↦ ⇑! a (length Δ') }}}).
  { eapply glu_ctx_extend; [exact HAs | exact Hg2 | exact Ha | exact Hglu | | ].
    - eapply glu_univ_elem_typ_conv with (A := {{{ A[σ∘τ][Wk] }}}); [exact Hglu | eapply glu_univ_elem_typ_mono; [exact Hglu | exact HPτ | exact Hwk] | exact Hcw].
    - eapply glu_univ_elem_exp_conv_typ; [exact Hglu | exact Hvar | exact Hcw]. }
  destruct (h2_glu_typ _ _ _ _ _ _ HB Hext) as (R0 & P0 & El0 & b0 & Hb0 & Hgb0 & HPb0 & Hescb).
  repeat h2_det.
  assert (HBesc := Hescb _ {{{ Id }}} _ (weakening_id _ Hc) Hrb).
  assert (HBsub : {{ Δ', A[σ∘τ] ⊢ B[((σ∘τ)∘Wk),,#0] : Type@i }}).
  { eapply h2_exp_sub_typ; [eapply glu_ctx_sub; exact Hext | exact HBs]. }
  assert (HB1 : {{ Δ', A[σ∘τ] ⊢ B[q (σ∘τ)] ≈ ^(nf_to_exp B') : Type@i }}).
  { eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym; eapply wf_exp_eq_sub_id; exact HBsub | exact HBesc]. }
  assert (HΠ : {{ Γ ⊢ Π A B : Type@i }}) by (eapply wf_pi; eassumption).
  simpl.
  eapply wf_exp_eq_trans; [eapply h2_comp_typ; eassumption |].
  eapply wf_exp_eq_trans; [eapply wf_exp_eq_pi_sub; eassumption |].
  eapply wf_exp_eq_pi_cong; eassumption.
Qed.

Lemma glu_wf_pi :
  `( glu_exp Γ A {{{ Type@i }}} ->
     glu_exp {{{ Γ, A }}} B {{{ Type@i }}} ->
     glu_exp Γ {{{ Π A B }}} {{{ Type@i }}} ).
Proof.
  intros * HA HB.
  assert (HAs := glu_exp_wf _ _ _ HA). assert (HBs := glu_exp_wf _ _ _ HB).
  split; [eapply wf_pi; eassumption|].
  intros Δ σ ρ Hg.
  assert (Hσ : {{ Δ ⊢s σ : Γ }}) by (eapply glu_ctx_sub; exact Hg).
  destruct (h2_glu_typ _ _ _ _ _ _ HA Hg) as (IR & IP & IEl & a & Ha & Hglu & HP & Hesc).
  destruct (h2_sem_pi _ _ _ _ _ _ HAs HBs (glu_ctx_ctx_rel _ _ _ _ Hg) Ha) as (R & Hper).
  destruct (glu_univ_elem_pi_intro _ _ _ _ _ _ _ _ Hper Hglu) as (P & El & OR & OP & OEl & Hex & Hfam & Hgpi & HPe & HEle).
  assert (Hcod : forall Δ' τ N c, {{ Δ' ⊢w τ : Δ }} -> IEl Δ' N {{{ A[σ][τ] }}} c ->
     exists b i2 R2 P2 El2, {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ glu_univ_elem i2 R2 P2 El2 b /\ P2 Δ' {{{ B[(σ∘τ),,N] }}}).
  { intros Δ' τ N c Hw HEl.
    destruct (h2_glu_typ _ _ _ _ _ _ HB (h2_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HAs Hg Ha Hglu HP Hw HEl))
      as (R2 & P2 & El2 & b & Hb & Hg2 & HP2 & _).
    exists b, i, R2, P2, El2. repeat split; assumption. }
  assert (Hdata := h2_pi_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HAs HBs Hg Hglu HP Hfam Hcod).
  exists (S i), (per_univ i), (univ_glu_typ_pred i), (univ_glu_exp_pred i (per_univ i) (glu_univ_elem i)), (d_univ i), (d_pi a ρ B).
  refine (conj _ (conj _ (conj _ _))).
  - apply eval_exp_typ.
  - apply eval_exp_pi; exact Ha.
  - eapply glu_univ_elem_univ_intro; [lia | intros ? ?; apply iff_refl | intros ? ?; apply iff_refl | intros ? ? ? ?; apply iff_refl].
  - unfold univ_glu_exp_pred.
    refine (conj _ (conj _ (conj _ _))).
    + eapply wf_exp_sub; [exact Hσ | eapply wf_pi; eassumption].
    + exists R; exact Hper.
    + exists (S i). split; [lia | eapply h2_typ_sub; exact Hσ].
    + exists R, P, El. refine (conj Hgpi (conj _ _)).
      * apply HPe. exists i, {{{ A[σ] }}}, {{{ B[q σ] }}}. exact Hdata.
      * intros Δ' τ W Hw Hr. eapply h2_pi_esc; eassumption.
Qed.

Lemma glu_wf_fn :
  `( glu_exp Γ A {{{ Type@i }}} ->
     glu_exp {{{ Γ, A }}} M B ->
     glu_exp Γ {{{ λ A M }}} {{{ Π A B }}} ).
Proof.
  intros * HA HM.
  assert (HAs := glu_exp_wf _ _ _ HA). assert (HMs := glu_exp_wf _ _ _ HM).
  destruct (presup_exp _ _ _ HMs) as [_ [j HBj]].
  assert (HAk : {{ Γ ⊢ A : Type@(max i j) }}) by (eapply glu_exp_cumu; [exact HAs | lia]).
  assert (HBk : {{ Γ, A ⊢ B : Type@(max i j) }}) by (eapply glu_exp_cumu; [exact HBj | lia]).
  assert (Hfn : {{ Γ ⊢ λ A M : Π A B }}) by (eapply wf_fn; eassumption).
  split; [exact Hfn|].
  intros Δ σ ρ Hg.
  assert (Hσ : {{ Δ ⊢s σ : Γ }}) by (eapply glu_ctx_sub; exact Hg).
  destruct (h2_glu_typ _ _ _ _ _ _ HA Hg) as (IR & IP & IEl & a & Ha & Hglu0 & HP & Hesc).
  assert (Hglu : glu_univ_elem (max i j) IR IP IEl a) by (eapply glu_univ_elem_cumu; [exact Hglu0 | lia]).
  destruct (h2_sem_pi _ _ _ _ _ _ HAk HBk (glu_ctx_ctx_rel _ _ _ _ Hg) Ha) as (R & Hper).
  destruct (glu_univ_elem_pi_intro _ _ _ _ _ _ _ _ Hper Hglu) as (P & El & OR & OP & OEl & Hex & Hfam & Hgpi & HPe & HEle).
  assert (Hcod : forall Δ' τ N c, {{ Δ' ⊢w τ : Δ }} -> IEl Δ' N {{{ A[σ][τ] }}} c ->
     exists b i2 R2 P2 El2, {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ glu_univ_elem i2 R2 P2 El2 b /\ P2 Δ' {{{ B[(σ∘τ),,N] }}}).
  { intros Δ' τ N c Hw HEl.
    destruct ((proj2 HM) _ _ _ (h2_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HAs Hg Ha Hglu HP Hw HEl))
      as (i2 & R2 & P2 & El2 & b & m & Hb & Hm & Hg2 & HEl2).
    exists b, i2, R2, P2, El2. repeat split; try assumption.
    eapply glu_univ_elem_elem_typ_pred; eassumption. }
  assert (Hdata := h2_pi_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HAk HBk Hg Hglu HP Hfam Hcod).
  exists (max i j), R, P, El, (d_pi a ρ B), (d_fn ρ M).
  refine (conj _ (conj _ (conj Hgpi _))).
  - apply eval_exp_pi; exact Ha.
  - apply eval_exp_fn.
  - apply (proj2 (HEle _ _ _ _)). unfold pi_glu_exp_pred.
    refine (conj _ (conj _ _)).
    + eapply wf_exp_sub; eassumption.
    + eapply h2_sem_fn; [exact Hfn | eapply glu_ctx_ctx_rel; exact Hg | exact Ha | exact Hper].
    + exists (max i j), {{{ A[σ] }}}, {{{ B[q σ] }}}. split; [exact Hdata|].
      intros Δ' τ N c Hw HEl.
      assert (Hτ : {{ Δ' ⊢s τ : Δ }}) by (apply weakening_sub; exact Hw).
      assert (HN : {{ Δ' ⊢ N : A[σ][τ] }}) by (eapply glu_univ_elem_elem_typ; [exact Hglu | exact HEl]).
      destruct ((proj2 HM) _ _ _ (h2_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HAs Hg Ha Hglu HP Hw HEl))
        as (i2 & R2 & P2 & El2 & b & m & Hb & Hm & Hg2 & HEl2).
      pose proof (Hfam c b (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ Hglu HEl) Hb) as Hgo.
      repeat h2_det.
      destruct (glu_univ_elem_unique _ _ _ _ _ _ _ _ _ Hgo Hg2) as (_ & _ & Hel).
      exists m. split; [eapply eval_app_fn; exact Hm |].
      apply Hel.
      eapply glu_univ_elem_exp_conv_typ; [exact Hg2 | | eapply wf_exp_eq_sym; eapply h2_B_comp; eassumption].
      eapply glu_univ_elem_exp_conv; [exact Hg2 | exact HEl2 |].
      eapply wf_exp_eq_sym. eapply h2_fn_beta; eassumption.
Qed.

Lemma glu_wf_app :
  `( glu_exp Γ A {{{ Type@i }}} ->
     glu_exp {{{ Γ, A }}} B {{{ Type@i }}} ->
     glu_exp Γ M {{{ Π A B }}} ->
     glu_exp Γ N A ->
     glu_exp Γ {{{ M N }}} {{{ B[Id,,N] }}} ).
Proof.
  intros * HA HB HM HN.
  assert (HAs := glu_exp_wf _ _ _ HA). assert (HBs := glu_exp_wf _ _ _ HB).
  assert (HMs := glu_exp_wf _ _ _ HM). assert (HNs := glu_exp_wf _ _ _ HN).
  split; [eapply wf_app; eassumption|].
  intros Δ σ ρ Hg.
  assert (Hσ : {{ Δ ⊢s σ : Γ }}) by (eapply glu_ctx_sub; exact Hg).
  assert (HΔ : {{ ⊢ Δ }}) by (destruct (presup_sub _ _ _ Hσ); assumption).
  destruct ((proj2 HM) _ _ _ Hg) as (i1 & R1 & P1 & El1 & a1 & m & Ha1 & Hm & Hg1 & HEl1).
  destruct ((proj2 HN) _ _ _ Hg) as (i2 & R2 & P2 & El2 & a2 & n & Ha2 & Hn & Hg2 & HEl2).
  inversion Ha1; subst. repeat h2_det.
  destruct (glu_univ_elem_pi_inv _ _ _ _ _ _ _ Hg1) as (IR & IP & IEl & OR0 & OP & OEl & Hper & HgA & Hex & Hfam & HP & HE).
  apply (proj1 (HE _ _ _ _)) in HEl1.
  destruct HEl1 as (HMt & HRm & k & A1 & B1 & Hdata & Hap).
  destruct Hdata as (HA1 & HB1 & Heq & Hkr).
  destruct (glu_univ_elem_unique _ _ _ _ _ _ _ _ _ Hg2 HgA) as (_ & HP2 & Hel2).
  assert (HNel : IEl Δ {{{ N[σ] }}} {{{ A[σ] }}} n) by (apply Hel2; exact HEl2).
  assert (HPA : IP Δ {{{ A[σ] }}}) by (eapply glu_univ_elem_elem_typ_pred; [exact HgA | exact HNel]).
  destruct (Hkr _ {{{ Id }}} (weakening_id _ HΔ)) as [HPA1 Hkr1].
  destruct (glu_univ_elem_typ_per_conv _ _ _ _ _ _ _ (glu_univ_elem_per _ _ _ _ _ HgA) _ _ _ _ HgA _ _ _ _ HgA HPA HPA1)
    as (k1 & HAeq).
  assert (HNel' : IEl Δ {{{ N[σ] }}} {{{ A1[Id] }}} n) by (eapply glu_univ_elem_exp_conv_typ; [exact HgA | exact HNel | exact HAeq]).
  destruct (Hap _ {{{ Id }}} _ _ (weakening_id _ HΔ) HNel') as (r & Hr & HOEl).
  destruct (Hex n (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ HgA HNel)) as (b & Hb).
  pose proof (Hfam n b (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ HgA HNel) Hb) as Hgo.
  assert (Hext : glu_ctx Δ {{{ σ,,N[σ] }}} {{{ Γ, A }}} d{{{ ρ ↦ n }}}).
  { eapply glu_ctx_extend; [exact HAs | exact Hg | eassumption | exact HgA | exact HPA | exact HNel]. }
  destruct (h2_glu_typ _ _ _ _ _ _ HB Hext) as (R3 & P3 & El3 & b3 & Hb3 & Hg3 & HP3 & _).
  repeat h2_det.
  destruct (glu_univ_elem_unique _ _ _ _ _ _ _ _ _ Hgo Hg3) as (_ & Hp3 & _).
  assert (HOP1 : OP n Δ {{{ B1[Id,,N[σ]] }}}) by (apply Hkr1; exact HNel').
  assert (HOP2 : OP n Δ {{{ B[σ,,N[σ]] }}}) by (apply Hp3; exact HP3).
  destruct (glu_univ_elem_typ_per_conv _ _ _ _ _ _ _ (glu_univ_elem_per _ _ _ _ _ Hgo) _ _ _ _ Hgo _ _ _ _ Hgo HOP1 HOP2)
    as (k2 & HBeq).
  eexists i1, (OR0 n), (OP n), (OEl n), _, r.
  refine (conj _ (conj _ (conj Hgo _))).
  - eapply eval_exp_sub; [eapply eval_sub_extend; [apply eval_sub_id | exact Hn] | exact Hb].
  - eapply eval_exp_app; eassumption.
  - eapply glu_univ_elem_exp_conv_typ; [exact Hgo | | eapply h2_B_sub; eassumption].
    eapply glu_univ_elem_exp_conv; [exact Hgo | | eapply h2_app_sub; eassumption].
    eapply glu_univ_elem_exp_conv_typ; [exact Hgo | exact HOEl | exact HBeq].
Qed.

(* ======== Case_H3.v ======== *)
From Stdlib Require Import Lia List Relations.Relation_Definitions.
Generalizable All Variables.

(* ================= syntactic toolbox ================= *)
Lemma h3_conv_tyeq : forall Γ M M' k σ Δ,
    {{ Γ ⊢ M ≈ M' : Type@k[σ] }} -> {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ M ≈ M' : Type@k }}.
Proof.
  intros. eapply exp_eq_conv; [eassumption |]. eapply wf_exp_eq_typ_sub; eassumption.
Qed.

Lemma h3_conv_ty : forall Γ M k σ Δ,
    {{ Γ ⊢ M : Type@k[σ] }} -> {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ M : Type@k }}.
Proof.
  intros. eapply exp_conv; [eassumption |]. eapply wf_exp_eq_typ_sub; eassumption.
Qed.

Lemma h3_sub_typ : forall Γ σ Δ A k,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Γ ⊢ A[σ] : Type@k }}.
Proof.
  intros. eapply h3_conv_ty; [eapply wf_exp_sub; eassumption | eassumption].
Qed.

Lemma h3_comp_eq : forall Γ τ Γ' σ Γ'' A k,
    {{ Γ ⊢s τ : Γ' }} -> {{ Γ' ⊢s σ : Γ'' }} -> {{ Γ'' ⊢ A : Type@k }} ->
    {{ Γ ⊢ A[σ][τ] ≈ A[σ∘τ] : Type@k }}.
Proof.
  intros. apply wf_exp_eq_sym. eapply h3_conv_tyeq; [eapply wf_exp_eq_sub_compose; eassumption | eapply wf_sub_compose; eassumption].
Qed.

Lemma h3_ctx_ext : forall Γ A k, {{ Γ ⊢ A : Type@k }} -> {{ ⊢ Γ, A }}.
Proof.
  intros. destruct (presup_exp _ _ _ H) as [? _]. eapply wf_ctx_extend; eassumption.
Qed.

Lemma h3_qsub : forall Γ σ Δ A k,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Γ, A[σ] ⊢s q σ : Δ, A }}.
Proof.
  intros.
  assert (HA : {{ Γ ⊢ A[σ] : Type@k }}) by (eapply h3_sub_typ; eassumption).
  assert (Hc : {{ ⊢ Γ, A[σ] }}) by (eapply h3_ctx_ext; eassumption).
  assert (Hwk : {{ Γ, A[σ] ⊢s Wk : Γ }}) by (eapply wf_sub_weaken; eassumption).
  simpl. eapply wf_sub_extend; [eapply wf_sub_compose; eassumption | eassumption |].
  eapply exp_conv.
  - eapply wf_vlookup; [exact Hc | constructor].
  - eapply h3_comp_eq; eassumption.
Qed.

Lemma h3_sub_cong_ty : forall Γ σ σ' Δ B k,
    {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Δ ⊢ B : Type@k }} -> {{ Γ ⊢ B[σ] ≈ B[σ'] : Type@k }}.
Proof.
  intros. eapply h3_conv_tyeq; [eapply wf_exp_eq_sub_cong; [apply exp_eq_refl; eassumption | eassumption] |].
  destruct (presup_sub_eq _ _ _ _ H) as [? _]. eassumption.
Qed.

Lemma h3_tm_conv_sub : forall Γ σ σ' Δ M A k,
    {{ Γ ⊢ M : A[σ] }} -> {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Γ ⊢ M : A[σ'] }}.
Proof.
  intros. eapply exp_conv; [eassumption | eapply h3_sub_cong_ty; eassumption].
Qed.

Lemma h3_ext_sub : forall Γ' τ Γ σ Δ A k N,
    {{ Γ' ⊢s τ : Γ }} -> {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Γ' ⊢ N : A[σ][τ] }} ->
    {{ Γ' ⊢s τ,,N : Γ, A[σ] }}.
Proof.
  intros. eapply wf_sub_extend; [eassumption | eapply h3_sub_typ; eassumption | eassumption].
Qed.

Lemma h3_ext_sub2 : forall Γ' τ Γ σ Δ A k N,
    {{ Γ' ⊢s τ : Γ }} -> {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Γ' ⊢ N : A[σ][τ] }} ->
    {{ Γ' ⊢s (σ∘τ),,N : Δ, A }}.
Proof.
  intros. eapply wf_sub_extend; [eapply wf_sub_compose; eassumption | eassumption |].
  eapply exp_conv; [eassumption | eapply h3_comp_eq; eassumption].
Qed.

Lemma h3_qext : forall Γ' τ Γ σ Δ A k N,
    {{ Γ' ⊢s τ : Γ }} -> {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Γ' ⊢ N : A[σ][τ] }} ->
    {{ Γ' ⊢s (q σ)∘(τ,,N) ≈ (σ∘τ),,N : Δ, A }}.
Proof.
  intros.
  assert (HA : {{ Γ ⊢ A[σ] : Type@k }}) by (eapply h3_sub_typ; eassumption).
  assert (Hc : {{ ⊢ Γ, A[σ] }}) by (eapply h3_ctx_ext; eassumption).
  assert (Hwk : {{ Γ, A[σ] ⊢s Wk : Γ }}) by (eapply wf_sub_weaken; eassumption).
  assert (Hτ : {{ Γ' ⊢s τ,,N : Γ, A[σ] }}) by (eapply h3_ext_sub; eassumption).
  assert (Hσwk : {{ Γ, A[σ] ⊢s σ∘Wk : Δ }}) by (eapply wf_sub_compose; eassumption).
  assert (Hv : {{ Γ, A[σ] ⊢ #0 : A[σ∘Wk] }}).
  { eapply exp_conv; [eapply wf_vlookup; [exact Hc | constructor] | eapply h3_comp_eq; eassumption]. }
  simpl.
  eapply wf_sub_eq_trans.
  - eapply wf_sub_eq_extend_compose; eassumption.
  - assert (Hpe : {{ Γ' ⊢s Wk∘(τ,,N) ≈ τ : Γ }}) by (eapply wf_sub_eq_p_extend; eassumption).
    assert (Hs : {{ Γ' ⊢s (σ∘Wk)∘(τ,,N) ≈ σ∘τ : Δ }}).
    { eapply wf_sub_eq_trans; [eapply wf_sub_eq_compose_assoc; eassumption |].
      eapply wf_sub_eq_compose_cong; [eassumption | apply sub_eq_refl; eassumption]. }
    eapply wf_sub_eq_extend_cong; [eassumption | eassumption |].
    eapply exp_eq_conv.
    + eapply wf_exp_eq_var_0_sub; eassumption.
    + eapply wf_exp_eq_trans; [eapply h3_comp_eq; eassumption |].
      apply wf_exp_eq_sym. eapply h3_sub_cong_ty; eassumption.
Qed.

Lemma h3_Bq_eq : forall Γ' τ Γ σ Δ A B k N,
    {{ Γ' ⊢s τ : Γ }} -> {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Δ, A ⊢ B : Type@k }} ->
    {{ Γ' ⊢ N : A[σ][τ] }} ->
    {{ Γ' ⊢ B[q σ][τ,,N] ≈ B[(σ∘τ),,N] : Type@k }}.
Proof.
  intros.
  eapply wf_exp_eq_trans.
  - apply wf_exp_eq_sym.
    assert (Hτ : {{ Γ' ⊢s τ,,N : Γ, A[σ] }}) by (eapply h3_ext_sub; eassumption).
    assert (Hq : {{ Γ, A[σ] ⊢s q σ : Δ, A }}) by (eapply h3_qsub; eassumption).
    eapply h3_conv_tyeq; [eapply wf_exp_eq_sub_compose; eassumption | eapply wf_sub_compose; eassumption].
  - eapply h3_sub_cong_ty; [eapply h3_qext; eassumption | eassumption].
Qed.

Lemma h3_sub_id_ty : forall Γ A k, {{ Γ ⊢ A : Type@k }} -> {{ Γ ⊢ A[Id] ≈ A : Type@k }}.
Proof.
  intros. eapply wf_exp_eq_sub_id; eassumption.
Qed.

Lemma h3_Bq_id : forall Γ σ Δ A B k N,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Δ, A ⊢ B : Type@k }} -> {{ Γ ⊢ N : A[σ] }} ->
    {{ Γ ⊢ B[q σ][Id,,N] ≈ B[σ,,N] : Type@k }}.
Proof.
  intros.
  destruct (presup_sub _ _ _ H) as [Hc ?].
  assert (HI : {{ Γ ⊢s Id : Γ }}) by (apply wf_sub_id; exact Hc).
  assert (HA : {{ Γ ⊢ A[σ] : Type@k }}) by (eapply h3_sub_typ; eassumption).
  assert (HN : {{ Γ ⊢ N : A[σ][Id] }}) by (eapply exp_conv; [eassumption | apply wf_exp_eq_sym; apply h3_sub_id_ty; exact HA]).
  eapply wf_exp_eq_trans; [eapply h3_Bq_eq; eassumption |].
  assert (Hσ : {{ Γ ⊢s σ∘Id ≈ σ : Δ }}) by (apply wf_sub_eq_id_compose_left; eassumption).
  eapply h3_sub_cong_ty; [| eassumption].
  eapply wf_sub_eq_extend_cong; [exact Hσ | eassumption |].
  apply exp_eq_refl. eapply h3_tm_conv_sub; [eassumption | apply wf_sub_eq_sym; exact Hσ | eassumption].
Qed.

Lemma h3_Bid_sub : forall Γ σ Δ A B k M,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Δ, A ⊢ B : Type@k }} -> {{ Δ ⊢ M : A }} ->
    {{ Γ ⊢ B[Id,,M][σ] ≈ B[σ,,M[σ]] : Type@k }}.
Proof.
  intros.
  destruct (presup_sub _ _ _ H) as [Hc Hd].
  assert (HI : {{ Δ ⊢s Id : Δ }}) by (apply wf_sub_id; exact Hd).
  assert (HM : {{ Δ ⊢ M : A[Id] }}) by (eapply exp_conv; [eassumption | apply wf_exp_eq_sym; apply h3_sub_id_ty; eassumption]).
  assert (HIM : {{ Δ ⊢s Id,,M : Δ, A }}) by (eapply wf_sub_extend; eassumption).
  assert (Hσ : {{ Γ ⊢s Id∘σ ≈ σ : Δ }}) by (apply wf_sub_eq_id_compose_right; eassumption).
  assert (HMσ : {{ Γ ⊢ M[σ] : A[σ] }}) by (eapply wf_exp_sub; eassumption).
  eapply wf_exp_eq_trans.
  - apply wf_exp_eq_sym. eapply h3_conv_tyeq; [eapply wf_exp_eq_sub_compose; eassumption | eapply wf_sub_compose; eassumption].
  - eapply h3_sub_cong_ty; [| eassumption].
    eapply wf_sub_eq_trans; [eapply wf_sub_eq_extend_compose; eassumption |].
    eapply wf_sub_eq_extend_cong; [exact Hσ | eassumption |].
    apply exp_eq_refl. eapply h3_tm_conv_sub; [eassumption | apply wf_sub_eq_sym; exact Hσ | eassumption].
Qed.

(* ================= semantic helpers ================= *)
Lemma h3_univ_el : forall Γ A i Δ σ ρ,
    glu_exp Γ A {{{ Type@i }}} -> glu_ctx Δ σ Γ ρ ->
    exists a IR IP IEl, {{ ⟦ A ⟧ ρ ↘ a }} /\ glu_univ_elem i IR IP IEl a /\ IP Δ {{{ A[σ] }}} /\
      (forall Δ' τ W, {{ Δ' ⊢w τ : Δ }} -> {{ Rtyp a in (length Δ') ↘ W }} -> {{ Δ' ⊢ A[σ][τ] ≈ W : Type@i }}).
Proof.
  intros * [_ H] Hg.
  destruct (H _ _ _ Hg) as (j & R & P & El & a0 & m & Ha0 & Hm & Hglu & HEl).
  inversion Ha0; subst.
  apply glu_univ_elem_univ_inv in Hglu as (_ & _ & _ & Hel).
  apply Hel in HEl. destruct HEl as (_ & _ & _ & R' & P' & El' & HU & HP & Hesc).
  exists m, R', P', El'. repeat split; assumption.
Qed.

Lemma h3_sem_rel : forall Γ M A Δ σ ρ a m j R,
    {{ Γ ⊢ M : A }} -> glu_ctx Δ σ Γ ρ -> {{ ⟦ A ⟧ ρ ↘ a }} -> {{ ⟦ M ⟧ ρ ↘ m }} ->
    per_univ_elem j R a a -> R m m.
Proof.
  intros * HM Hg Ha Hm Hper.
  pose proof (proj1 (proj2 (proj2 completeness_fundamental)) _ _ _ HM) as Hs.
  destruct Hs as [_ [i0 Hs]].
  destruct (Hs ρ ρ (glu_ctx_ctx_rel _ _ _ _ Hg)) as (R0 & (a0 & a0' & Ha0 & Ha0' & Hp0) & (m0 & m0' & Hm0 & Hm0' & HR0)).
  assert (a0 = a) by (eapply eval_exp_det; eassumption). 
  assert (a0' = a) by (eapply eval_exp_det; eassumption).
  assert (m0 = m) by (eapply eval_exp_det; eassumption).
  assert (m0' = m) by (eapply eval_exp_det; eassumption).
  subst.
  pose proof (per_univ_elem_right_irrel _ _ _ _ _ _ _ Hp0 Hper) as Heq.
  apply Heq. exact HR0.
Qed.

Lemma h3_per_ty : forall Γ A i Δ σ ρ a,
    {{ Γ ⊢ A : Type@i }} -> glu_ctx Δ σ Γ ρ -> {{ ⟦ A ⟧ ρ ↘ a }} ->
    exists R, per_univ_elem i R a a.
Proof.
  intros * HA Hg Ha.
  pose proof (proj1 (proj2 (proj2 completeness_fundamental)) _ _ _ HA) as Hs.
  destruct Hs as [_ [i0 Hs]].
  destruct (Hs ρ ρ (glu_ctx_ctx_rel _ _ _ _ Hg)) as (R0 & (a0 & a0' & Ha0 & Ha0' & Hp0) & (m0 & m0' & Hm0 & Hm0' & HR0)).
  inversion Ha0; subst. inversion Ha0'; subst.
  apply per_univ_elem_univ_inv in Hp0 as (_ & Hlt & Hr).
  apply Hr in HR0.
  assert (m0 = a) by (eapply eval_exp_det; eassumption).
  assert (m0' = a) by (eapply eval_exp_det; eassumption).
  subst. destruct HR0 as [R HR]. exists R. exact HR.
Qed.

Definition h3_sigma_esc (A B : exp) (i : nat) (Δ : ctx) (σ : sub) (a : domain) (ρ : env) : Prop :=
  forall Δ' τ W, {{ Δ' ⊢w τ : Δ }} -> {{ Rtyp ^(d_sigma a ρ B) in (length Δ') ↘ W }} ->
    {{ Δ' ⊢ (Σ A B)[σ][τ] ≈ W : Type@i }}.

Lemma h3_sigma_struct : forall Γ A B i Δ σ ρ,
    glu_exp Γ A {{{ Type@i }}} -> glu_exp {{{ Γ, A }}} B {{{ Type@i }}} -> glu_ctx Δ σ Γ ρ ->
    exists a IR IP IEl (OR : domain -> relation domain) (OP : domain -> typ_pred) (OEl : domain -> glu_exp_pred) R P El,
      {{ ⟦ A ⟧ ρ ↘ a }} /\ glu_univ_elem i IR IP IEl a /\ IP Δ {{{ A[σ] }}} /\
      (forall Δ' τ W, {{ Δ' ⊢w τ : Δ }} -> {{ Rtyp a in (length Δ') ↘ W }} -> {{ Δ' ⊢ A[σ][τ] ≈ W : Type@i }}) /\
      (forall c, IR c c -> exists b, {{ ⟦ B ⟧ ρ ↦ c ↘ b }}) /\
      (forall c b, IR c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> glu_univ_elem i (OR c) (OP c) (OEl c) b) /\
      glu_univ_elem i R P El (d_sigma a ρ B) /\
      typ_pred_equiv P (sigma_glu_typ_pred IP IEl OP) /\ exp_pred_equiv El (sigma_glu_exp_pred R IP IEl OP OEl) /\
      pi_sigma_data IP IEl OP a_sigma i {{{ A[σ] }}} {{{ B[q σ] }}} Δ {{{ (Σ A B)[σ] }}} /\
      h3_sigma_esc A B i Δ σ a ρ.
Proof.
  intros * HgA HgB Hg.
  assert (HAty : {{ Γ ⊢ A : Type@i }}) by (apply glu_exp_wf; exact HgA).
  assert (HBty : {{ Γ, A ⊢ B : Type@i }}) by (apply glu_exp_wf; exact HgB).
  assert (Hσ : {{ Δ ⊢s σ : Γ }}) by (eapply glu_ctx_sub; eassumption).
  destruct (glu_ctx_wf _ _ _ _ Hg) as [HcΔ HcΓ].
  destruct (h3_univ_el _ _ _ _ _ _ HgA Hg) as (a & IR & IP & IEl & Ha & Hglu & HIP & Hesc).
  assert (HΣ : {{ Γ ⊢ Σ A B : Type@i }}) by (eapply wf_sigma; eassumption).
  assert (HΣev : {{ ⟦ Σ A B ⟧ ρ ↘ ^(d_sigma a ρ B) }}) by (constructor; exact Ha).
  destruct (h3_per_ty _ _ _ _ _ _ _ HΣ Hg HΣev) as [R Hper].
  destruct (glu_univ_elem_sigma_intro _ _ _ _ _ _ _ _ Hper Hglu) as (P & El & OR & OP & OEl & Hex & Hfam & HgΣ & HP & HEl).
  exists a, IR, IP, IEl, OR, OP, OEl, R, P, El.
  (* Kripke clause *)
  assert (Hkr : forall Δ' τ, {{ Δ' ⊢w τ : Δ }} -> IP Δ' {{{ A[σ][τ] }}} /\
     forall N c, IEl Δ' N {{{ A[σ][τ] }}} c -> OP c Δ' {{{ B[q σ][τ,,N] }}}).
  { intros Δ' τ Hw. split.
    - eapply glu_univ_elem_typ_mono; eassumption.
    - intros N c HN.
      assert (Hτ : {{ Δ' ⊢s τ : Δ }}) by (eapply weakening_sub; eassumption).
      pose proof (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ Hglu HN) as HRc.
      destruct (Hex c HRc) as (b & Hb).
      pose proof (Hfam c b HRc Hb) as HgOR.
      pose proof (glu_ctx_mono _ _ _ _ _ _ Hg Hw) as Hgτ.
      assert (Heq : {{ Δ' ⊢ A[σ][τ] ≈ A[σ∘τ] : Type@i }}) by (eapply h3_comp_eq; eassumption).
      pose proof (glu_univ_elem_typ_mono _ _ _ _ _ _ _ _ _ Hglu HIP Hw) as HIP'.
      pose proof (glu_univ_elem_typ_conv _ _ _ _ _ _ _ _ _ Hglu HIP' Heq) as HIP2.
      pose proof (glu_univ_elem_exp_conv_typ _ _ _ _ _ _ _ _ _ _ _ Hglu HN Heq) as HN2.
      pose proof (glu_ctx_extend Γ A i Δ' _ ρ i IR IP IEl a N c HAty Hgτ Ha Hglu HIP2 HN2) as Hg2.
      destruct (h3_univ_el _ _ _ _ _ _ HgB Hg2) as (b2 & OR2 & OP2 & OEl2 & Hb2 & HgB2 & HOP2 & _).
      assert (b2 = b) by (eapply eval_exp_det; eassumption). subst b2.
      destruct (glu_univ_elem_unique _ _ _ _ _ _ _ _ _ HgB2 HgOR) as (_ & Hpe & _).
      apply Hpe in HOP2.
      pose proof (glu_univ_elem_elem_typ _ _ _ _ _ _ _ _ _ Hglu HN) as HNty.
      assert (HeqB : {{ Δ' ⊢ B[q σ][τ,,N] ≈ B[(σ∘τ),,N] : Type@i }}) by (eapply h3_Bq_eq; [exact Hτ | exact Hσ | exact HAty | exact HBty | exact HNty]).
      eapply glu_univ_elem_typ_conv; [exact HgOR | exact HOP2 |].
      apply wf_exp_eq_sym. exact HeqB. }
  assert (Hdata : pi_sigma_data IP IEl OP a_sigma i {{{ A[σ] }}} {{{ B[q σ] }}} Δ {{{ (Σ A B)[σ] }}}).
  { unfold pi_sigma_data. repeat split.
    - eapply h3_sub_typ; eassumption.
    - eapply h3_sub_typ; [eapply h3_qsub; eassumption | eassumption].
    - eapply wf_exp_eq_sigma_sub; eassumption.
    - intros; eapply Hkr; eassumption.
    - intros; eapply Hkr; eassumption. }
  refine (conj Ha (conj Hglu (conj HIP (conj Hesc (conj Hex (conj Hfam (conj HgΣ (conj HP (conj HEl (conj Hdata _)))))))))).
  unfold h3_sigma_esc.
  intros Δ' τ W Hw HR.
  inversion HR; subst.
  rename H3 into HRa. rename H5 into HEvB. rename H6 into HRB.
  pose proof (weakening_ctx _ _ _ Hw) as [HcΔ' _].
  assert (Hτ : {{ Δ' ⊢s τ : Δ }}) by (eapply weakening_sub; eassumption).
  assert (Hστ : {{ Δ' ⊢s σ∘τ : Γ }}) by (eapply wf_sub_compose; eassumption).
  pose proof (glu_ctx_mono _ _ _ _ _ _ Hg Hw) as Hgτ.
  assert (Heq : {{ Δ' ⊢ A[σ][τ] ≈ A[σ∘τ] : Type@i }}) by (eapply h3_comp_eq; eassumption).
  pose proof (glu_univ_elem_typ_mono _ _ _ _ _ _ _ _ _ Hglu HIP Hw) as HIP'.
  pose proof (glu_univ_elem_typ_conv _ _ _ _ _ _ _ _ _ Hglu HIP' Heq) as HIP2.
  assert (HA' : {{ Δ' ⊢ A[σ∘τ] : Type@i }}) by (eapply h3_sub_typ; eassumption).
  assert (HcA' : {{ ⊢ Δ', A[σ∘τ] }}) by (eapply h3_ctx_ext; eassumption).
  pose proof (glu_univ_elem_var _ _ _ _ _ _ _ Hglu HIP2) as Hv.
  pose proof (weakening_wk_only _ _ HcA') as Hwk.
  pose proof (glu_ctx_mono _ _ _ _ _ _ Hgτ Hwk) as Hg3.
  assert (HWk : {{ Δ', A[σ∘τ] ⊢s Wk : Δ' }}) by (apply wf_sub_weaken; exact HcA').
  assert (Heq2 : {{ Δ', A[σ∘τ] ⊢ A[σ∘τ][Wk] ≈ A[(σ∘τ)∘Wk] : Type@i }}) by (eapply h3_comp_eq; eassumption).
  pose proof (glu_univ_elem_typ_mono _ _ _ _ _ _ _ _ _ Hglu HIP2 Hwk) as HP3.
  pose proof (glu_univ_elem_typ_conv _ _ _ _ _ _ _ _ _ Hglu HP3 Heq2) as HP4.
  pose proof (glu_univ_elem_exp_conv_typ _ _ _ _ _ _ _ _ _ _ _ Hglu Hv Heq2) as Hv4.
  pose proof (glu_ctx_extend Γ A i {{{ Δ', A[σ∘τ] }}} {{{ (σ∘τ)∘Wk }}} ρ i IR IP IEl a {{{ #0 }}}
                (d_neut a (d_var (length Δ'))) HAty Hg3 Ha Hglu HP4 Hv4) as Hg4.
  destruct (h3_univ_el _ _ _ _ _ _ HgB Hg4) as (b2 & OR2 & OP2 & OEl2 & Hb2 & HgB2 & HOP2 & Hesc2).
  assert (b2 = b) by (eapply eval_exp_det; eassumption). subst b2.
  pose proof (Hesc2 {{{ Δ', A[σ∘τ] }}} {{{ Id }}} B' (weakening_id _ HcA') HRB) as HBesc.
  assert (HBq : {{ Δ', A[σ∘τ] ⊢ B[q (σ∘τ)] : Type@i }}) by (eapply h3_sub_typ; [eapply h3_qsub; eassumption | eassumption]).
  eapply wf_exp_eq_trans; [eapply h3_comp_eq; [exact Hτ | exact Hσ | exact HΣ] |].
  eapply wf_exp_eq_trans; [eapply wf_exp_eq_sigma_sub; eassumption |].
  simpl. eapply wf_exp_eq_sigma_cong.
  - exact HA'.
  - eapply wf_exp_eq_trans; [apply wf_exp_eq_sym; exact Heq |]. eapply Hesc; eassumption.
  - eapply wf_exp_eq_trans; [apply wf_exp_eq_sym; apply h3_sub_id_ty; exact HBq |]. exact HBesc.
Qed.

(* ================= glu_wf_sigma ================= *)
Lemma glu_wf_sigma :
  `( glu_exp Γ A {{{ Type@i }}} ->
     glu_exp {{{ Γ, A }}} B {{{ Type@i }}} ->
     glu_exp Γ {{{ Σ A B }}} {{{ Type@i }}} ).
Proof.
  intros Γ A i B HgA HgB.
  assert (HAty : {{ Γ ⊢ A : Type@i }}) by (apply glu_exp_wf; exact HgA).
  assert (HBty : {{ Γ, A ⊢ B : Type@i }}) by (apply glu_exp_wf; exact HgB).
  assert (HΣ : {{ Γ ⊢ Σ A B : Type@i }}) by (eapply wf_sigma; eassumption).
  split; [exact HΣ |].
  intros Δ σ ρ Hg.
  destruct (h3_sigma_struct _ _ _ _ _ _ _ HgA HgB Hg)
    as (a & IR & IP & IEl & OR & OP & OEl & R & P & El & Ha & Hglu & HIP & Hesc & Hex & Hfam & HgΣ & HP & HEl & Hdata & HescΣ).
  assert (Hσ : {{ Δ ⊢s σ : Γ }}) by (eapply glu_ctx_sub; eassumption).
  exists (S i), (per_univ i), (univ_glu_typ_pred i), (univ_glu_exp_pred i (per_univ i) (glu_univ_elem i)), (d_univ i), (d_sigma a ρ B).
  refine (conj (eval_exp_typ _ _) (conj (eval_exp_sigma _ _ _ _ Ha) (conj _ _))).
  - apply glu_univ_elem_univ_intro; try lia; unfold rel_equiv, typ_pred_equiv, exp_pred_equiv; intros; tauto.
  - split; [eapply wf_exp_sub; eassumption |].
    split; [exists R; eapply glu_univ_elem_per; exact HgΣ |].
    split; [exists (S i); split; [lia | eapply wf_exp_eq_typ_sub; eassumption] |].
    exists R, P, El. split; [exact HgΣ |]. split.
    + apply HP. exists i, {{{ A[σ] }}}, {{{ B[q σ] }}}. exact Hdata.
    + exact HescΣ.
Qed.

(* ================= syntactic facts about pairs under a substitution ================= *)
Lemma h3_id_ext_cong : forall Γ A k M M',
    {{ Γ ⊢ A : Type@k }} -> {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢s Id,,M ≈ Id,,M' : Γ, A }}.
Proof.
  intros. destruct (presup_exp_eq _ _ _ _ H0) as [? [? _]].
  destruct (presup_exp _ _ _ H1) as [Hc _].
  eapply wf_sub_eq_extend_cong; [apply wf_sub_eq_id; exact Hc | eassumption |].
  eapply exp_eq_conv; [eassumption | apply wf_exp_eq_sym; apply h3_sub_id_ty; eassumption].
Qed.

Lemma h3_pair_eqs : forall Γ A B M N i Δ σ,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@i }} -> {{ Γ, A ⊢ B : Type@i }} -> {{ Γ ⊢ M : A }} ->
    {{ Γ ⊢ N : B[Id,,M] }} ->
    {{ Δ ⊢ fst (⟨ M : A ; N : B ⟩[σ]) ≈ M[σ] : A[σ] }} /\
    {{ Δ ⊢ B[Id,,M][σ] ≈ B[q σ][Id,,fst (⟨ M : A ; N : B ⟩[σ])] : Type@i }} /\
    {{ Δ ⊢ snd (⟨ M : A ; N : B ⟩[σ]) ≈ N[σ] : B[q σ][Id,,fst (⟨ M : A ; N : B ⟩[σ])] }}.
Proof.
  intros * Hσ HA HB HM HN.
  assert (HAσ : {{ Δ ⊢ A[σ] : Type@i }}) by (eapply h3_sub_typ; eassumption).
  assert (HBq : {{ Δ, A[σ] ⊢ B[q σ] : Type@i }}) by (eapply h3_sub_typ; [eapply h3_qsub; eassumption | eassumption]).
  assert (HMσ : {{ Δ ⊢ M[σ] : A[σ] }}) by (eapply wf_exp_sub; eassumption).
  assert (HNσ : {{ Δ ⊢ N[σ] : B[Id,,M][σ] }}) by (eapply wf_exp_sub; eassumption).
  assert (HBM : {{ Δ ⊢ B[Id,,M][σ] ≈ B[q σ][Id,,M[σ]] : Type@i }}).
  { eapply wf_exp_eq_trans; [eapply h3_Bid_sub; eassumption |].
    apply wf_exp_eq_sym. eapply h3_Bq_id; eassumption. }
  assert (HNσ' : {{ Δ ⊢ N[σ] : B[q σ][Id,,M[σ]] }}) by (eapply exp_conv; eassumption).
  assert (HΣeq : {{ Δ ⊢ (Σ A B)[σ] ≈ Σ A[σ] B[q σ] : Type@i }}) by (eapply wf_exp_eq_sigma_sub; eassumption).
  assert (HPS : {{ Δ ⊢ ⟨ M : A ; N : B ⟩[σ] ≈ ⟨ M[σ] : A[σ] ; N[σ] : B[q σ] ⟩ : (Σ A B)[σ] }})
    by (eapply wf_exp_eq_pair_sub; eassumption).
  assert (HPS2 : {{ Δ ⊢ ⟨ M : A ; N : B ⟩[σ] ≈ ⟨ M[σ] : A[σ] ; N[σ] : B[q σ] ⟩ : Σ A[σ] B[q σ] }})
    by (eapply exp_eq_conv; eassumption).
  assert (Ha : {{ Δ ⊢ fst (⟨ M : A ; N : B ⟩[σ]) ≈ M[σ] : A[σ] }}).
  { eapply wf_exp_eq_trans; [eapply wf_exp_eq_fst_cong; eassumption | eapply wf_exp_eq_fst_beta; eassumption]. }
  assert (Hb' : {{ Δ ⊢ B[q σ][Id,,M[σ]] ≈ B[q σ][Id,,fst (⟨ M : A ; N : B ⟩[σ])] : Type@i }}).
  { eapply h3_sub_cong_ty; [| exact HBq].
    eapply h3_id_ext_cong; [exact HAσ | apply wf_exp_eq_sym; exact Ha]. }
  split; [exact Ha |]. split.
  - eapply wf_exp_eq_trans; eassumption.
  - eapply wf_exp_eq_trans; [eapply wf_exp_eq_snd_cong; eassumption |].
    eapply exp_eq_conv; [eapply wf_exp_eq_snd_beta; eassumption | exact Hb'].
Qed.

Lemma h3_eval_id_ext : forall B M ρ m b,
    {{ ⟦ B[Id,,M] ⟧ ρ ↘ b }} -> {{ ⟦ M ⟧ ρ ↘ m }} -> {{ ⟦ B ⟧ ρ ↦ m ↘ b }}.
Proof.
  intros * H Hm. inversion H; subst.
  match goal with Hs : eval_sub (a_extend a_id _) _ _ |- _ => inversion Hs; subst end.
  match goal with Hs : eval_sub a_id _ _ |- _ => inversion Hs; subst end.
  assert (m0 = m) by (eapply eval_exp_det; eassumption). subst. assumption.
Qed.

(* ================= glu_wf_pair ================= *)
Lemma glu_wf_pair :
  `( glu_exp Γ A {{{ Type@i }}} ->
     glu_exp {{{ Γ, A }}} B {{{ Type@i }}} ->
     glu_exp Γ M A ->
     glu_exp Γ N {{{ B[Id,,M] }}} ->
     glu_exp Γ {{{ ⟨ M : A ; N : B ⟩ }}} {{{ Σ A B }}} ).
Proof.
  intros Γ A i B M N HgA HgB HgM HgN.
  assert (HAty : {{ Γ ⊢ A : Type@i }}) by (apply glu_exp_wf; exact HgA).
  assert (HBty : {{ Γ, A ⊢ B : Type@i }}) by (apply glu_exp_wf; exact HgB).
  assert (HMty : {{ Γ ⊢ M : A }}) by (apply glu_exp_wf; exact HgM).
  assert (HNty : {{ Γ ⊢ N : B[Id,,M] }}) by (apply glu_exp_wf; exact HgN).
  assert (Hpair : {{ Γ ⊢ ⟨ M : A ; N : B ⟩ : Σ A B }}) by (eapply wf_pair; eassumption).
  split; [exact Hpair |].
  intros Δ σ ρ Hg.
  destruct (h3_sigma_struct _ _ _ _ _ _ _ HgA HgB Hg)
    as (a & IR & IP & IEl & OR & OP & OEl & R & P & El & Ha & Hglu & HIP & Hesc & Hex & Hfam & HgΣ & HP & HEl & Hdata & HescΣ).
  assert (Hσ : {{ Δ ⊢s σ : Γ }}) by (eapply glu_ctx_sub; eassumption).
  (* glue of M *)
  destruct (proj2 HgM _ _ _ Hg) as (iM & RM & PM & ElM & aM & m1 & HaM & HmM & HgluM & HElM).
  assert (aM = a) by (eapply eval_exp_det; eassumption). subst aM.
  destruct (glu_univ_elem_unique _ _ _ _ _ _ _ _ _ HgluM Hglu) as (_ & _ & HeqM).
  apply HeqM in HElM.
  (* glue of N *)
  destruct (proj2 HgN _ _ _ Hg) as (iN & RN & PN & ElN & aN & n1 & HaN & HnN & HgluN & HElN).
  pose proof (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ Hglu HElM) as HRm1.
  apply h3_eval_id_ext with (m := m1) in HaN; [| exact HmM].
  destruct (Hex m1 HRm1) as (b & Hb).
  pose proof (Hfam m1 b HRm1 Hb) as HgluB.
  assert (aN = b) by (eapply eval_exp_det; eassumption). subst aN.
  destruct (glu_univ_elem_unique _ _ _ _ _ _ _ _ _ HgluN HgluB) as (_ & _ & HeqN).
  apply HeqN in HElN.
  destruct (h3_pair_eqs _ _ _ _ _ _ _ _ Hσ HAty HBty HMty HNty) as (E1 & E2 & E3).
  exists i, R, P, El, (d_sigma a ρ B), (d_pair m1 n1).
  refine (conj (eval_exp_sigma _ _ _ _ Ha) (conj (eval_exp_pair _ _ _ _ _ _ _ HmM HnN) (conj HgΣ _))).
  apply HEl. unfold sigma_glu_exp_pred.
  split; [eapply wf_exp_sub; eassumption |].
  split.
  { eapply h3_sem_rel; [exact Hpair | exact Hg | eapply eval_exp_sigma; exact Ha | | eapply glu_univ_elem_per; exact HgΣ].
    eapply eval_exp_pair; eassumption. }
  exists i, {{{ A[σ] }}}, {{{ B[q σ] }}}. split; [exact Hdata |].
  {
    exists m1, n1. refine (conj (eval_fst_pair _ _) (conj (eval_snd_pair _ _) (conj _ _))).
    + eapply glu_univ_elem_exp_conv; [exact Hglu | exact HElM |].
      apply wf_exp_eq_sym. exact E1.
    + eapply glu_univ_elem_exp_conv; [| |].
      * exact HgluB.
      * eapply glu_univ_elem_exp_conv_typ; [exact HgluB | exact HElN | exact E2].
      * apply wf_exp_eq_sym. exact E3.
  }
Qed.

(* ================= elements of a Sigma type ================= *)
Lemma h3_sigma_elem : forall Γ A B M i Δ σ ρ,
    glu_exp Γ A {{{ Type@i }}} -> glu_exp {{{ Γ, A }}} B {{{ Type@i }}} ->
    glu_exp Γ M {{{ Σ A B }}} -> glu_ctx Δ σ Γ ρ ->
    exists a IR IP IEl (OR : domain -> relation domain) (OP : domain -> typ_pred) (OEl : domain -> glu_exp_pred) R P El m m1 m2,
      {{ ⟦ A ⟧ ρ ↘ a }} /\ glu_univ_elem i IR IP IEl a /\ IP Δ {{{ A[σ] }}} /\
      (forall c, IR c c -> exists b, {{ ⟦ B ⟧ ρ ↦ c ↘ b }}) /\
      (forall c b, IR c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> glu_univ_elem i (OR c) (OP c) (OEl c) b) /\
      glu_univ_elem i R P El (d_sigma a ρ B) /\
      {{ ⟦ M ⟧ ρ ↘ m }} /\ {{ π₁ m ↘ m1 }} /\ {{ π₂ m ↘ m2 }} /\
      IEl Δ {{{ fst (M[σ]) }}} {{{ A[σ] }}} m1 /\
      OEl m1 Δ {{{ snd (M[σ]) }}} {{{ B[σ,,fst (M[σ])] }}} m2.
Proof.
  intros * HgA HgB HgM Hg.
  assert (HAty : {{ Γ ⊢ A : Type@i }}) by (apply glu_exp_wf; exact HgA).
  assert (HBty : {{ Γ, A ⊢ B : Type@i }}) by (apply glu_exp_wf; exact HgB).
  assert (HMty : {{ Γ ⊢ M : Σ A B }}) by (apply glu_exp_wf; exact HgM).
  assert (Hσ : {{ Δ ⊢s σ : Γ }}) by (eapply glu_ctx_sub; eassumption).
  destruct (glu_ctx_wf _ _ _ _ Hg) as [HcΔ HcΓ].
  destruct (h3_sigma_struct _ _ _ _ _ _ _ HgA HgB Hg)
    as (a & IR & IP & IEl & OR & OP & OEl & R & P & El & Ha & Hglu & HIP & Hesc & Hex & Hfam & HgΣ & HP & HEl & Hdata & HescΣ).
  destruct (proj2 HgM _ _ _ Hg) as (iM & RM & PM & ElM & aM & m & HaM & HmM & HgluM & HElM).
  inversion HaM; subst.
  match goal with H : eval_exp A ρ ?a' |- _ => assert (a' = a) by (eapply eval_exp_det; eassumption); subst end.
  destruct (glu_univ_elem_unique _ _ _ _ _ _ _ _ _ HgluM HgΣ) as (_ & _ & HeqM).
  apply HeqM in HElM. apply HEl in HElM.
  destruct HElM as (_ & _ & k & A1 & B1 & Hd & m1 & m2 & Hf1 & Hf2 & HIEl & HOEl).
  exists a, IR, IP, IEl, OR, OP, OEl, R, P, El, m, m1, m2.
  (* A1 versus A[σ] *)
  destruct Hd as (HA1 & HB1 & Hd3 & Hkr).
  destruct (Hkr _ _ (weakening_id _ HcΔ)) as [HIP1 _].
  assert (HA1' : IP Δ A1).
  { eapply glu_univ_elem_typ_conv; [exact Hglu | exact HIP1 | apply h3_sub_id_ty; exact HA1]. }
  destruct (glu_univ_elem_typ_per_conv _ _ _ _ Δ A1 {{{ A[σ] }}} (glu_univ_elem_per _ _ _ _ _ Hglu) _ _ _ _ Hglu _ _ _ _ Hglu HA1' HIP)
    as [k1 HA1eq].
  assert (HIEl' : IEl Δ {{{ fst (M[σ]) }}} {{{ A[σ] }}} m1).
  { eapply glu_univ_elem_exp_conv_typ; eassumption. }
  assert (HIRm1 : IR m1 m1) by (eapply glu_univ_elem_elem_per; [exact Hglu | exact HIEl']).
  destruct (Hex m1 HIRm1) as (b & Hb).
  pose proof (Hfam m1 b HIRm1 Hb) as HgluB.
  (* B1[Id,,N0] versus B[σ,,N0] *)
  pose proof (glu_univ_elem_elem_typ_pred _ _ _ _ _ _ _ _ _ HgluB HOEl) as HOP1.
  assert (Hgx : glu_ctx Δ {{{ σ,,fst (M[σ]) }}} {{{ Γ, A }}} d{{{ ρ ↦ m1 }}}).
  { eapply glu_ctx_extend; try eassumption. }
  destruct (h3_univ_el _ _ _ _ _ _ HgB Hgx) as (b2 & OR2 & OP2 & OEl2 & Hb2 & HgB2 & HOP2 & _).
  assert (b2 = b) by (eapply eval_exp_det; eassumption). subst b2.
  destruct (glu_univ_elem_unique _ _ _ _ _ _ _ _ _ HgB2 HgluB) as (_ & Hpe & _).
  apply Hpe in HOP2.
  destruct (glu_univ_elem_typ_per_conv _ _ _ _ Δ {{{ B1[Id,,fst (M[σ])] }}} {{{ B[σ,,fst (M[σ])] }}}
              (glu_univ_elem_per _ _ _ _ _ HgluB) _ _ _ _ HgluB _ _ _ _ HgluB HOP1 HOP2) as [k2 HBeq].
  refine (conj Ha (conj Hglu (conj HIP (conj Hex (conj Hfam (conj HgΣ (conj HmM (conj Hf1 (conj Hf2 (conj HIEl' _)))))))))).
  eapply glu_univ_elem_exp_conv_typ; eassumption.
Qed.

(* ================= glu_wf_fst ================= *)
Lemma glu_wf_fst :
  `( glu_exp Γ A {{{ Type@i }}} ->
     glu_exp {{{ Γ, A }}} B {{{ Type@i }}} ->
     glu_exp Γ M {{{ Σ A B }}} ->
     glu_exp Γ {{{ fst M }}} A ).
Proof.
  intros Γ A i B M HgA HgB HgM.
  assert (HAty : {{ Γ ⊢ A : Type@i }}) by (apply glu_exp_wf; exact HgA).
  assert (HBty : {{ Γ, A ⊢ B : Type@i }}) by (apply glu_exp_wf; exact HgB).
  assert (HMty : {{ Γ ⊢ M : Σ A B }}) by (apply glu_exp_wf; exact HgM).
  split; [eapply wf_fst; eassumption |].
  intros Δ σ ρ Hg.
  assert (Hσ : {{ Δ ⊢s σ : Γ }}) by (eapply glu_ctx_sub; eassumption).
  destruct (h3_sigma_elem _ _ _ _ _ _ _ _ HgA HgB HgM Hg)
    as (a & IR & IP & IEl & OR & OP & OEl & R & P & El & m & m1 & m2 & Ha & Hglu & HIP & Hex & Hfam & HgΣ & HmM & Hf1 & Hf2 & HIEl & HOEl).
  exists i, IR, IP, IEl, a, m1.
  refine (conj Ha (conj _ (conj Hglu _))).
  - eapply eval_exp_fst; eassumption.
  - eapply glu_univ_elem_exp_conv; [exact Hglu | exact HIEl |].
    apply wf_exp_eq_sym. eapply wf_exp_eq_fst_sub; eassumption.
Qed.

(* ================= glu_wf_snd ================= *)
Lemma glu_wf_snd :
  `( glu_exp Γ A {{{ Type@i }}} ->
     glu_exp {{{ Γ, A }}} B {{{ Type@i }}} ->
     glu_exp Γ M {{{ Σ A B }}} ->
     glu_exp Γ {{{ snd M }}} {{{ B[Id,,fst M] }}} ).
Proof.
  intros Γ A i B M HgA HgB HgM.
  assert (HAty : {{ Γ ⊢ A : Type@i }}) by (apply glu_exp_wf; exact HgA).
  assert (HBty : {{ Γ, A ⊢ B : Type@i }}) by (apply glu_exp_wf; exact HgB).
  assert (HMty : {{ Γ ⊢ M : Σ A B }}) by (apply glu_exp_wf; exact HgM).
  split; [eapply wf_snd; eassumption |].
  intros Δ σ ρ Hg.
  assert (Hσ : {{ Δ ⊢s σ : Γ }}) by (eapply glu_ctx_sub; eassumption).
  destruct (h3_sigma_elem _ _ _ _ _ _ _ _ HgA HgB HgM Hg)
    as (a & IR & IP & IEl & OR & OP & OEl & R & P & El & m & m1 & m2 & Ha & Hglu & HIP & Hex & Hfam & HgΣ & HmM & Hf1 & Hf2 & HIEl & HOEl).
  assert (HIRm1 : IR m1 m1) by (eapply glu_univ_elem_elem_per; [exact Hglu | exact HIEl]).
  destruct (Hex m1 HIRm1) as (b & Hb).
  pose proof (Hfam m1 b HIRm1 Hb) as HgluB.
  exists i, (OR m1), (OP m1), (OEl m1), b, m2.
  refine (conj _ (conj _ (conj HgluB _))).
  - eapply eval_exp_sub; [eapply eval_sub_extend; [apply eval_sub_id | eapply eval_exp_fst; eassumption] | exact Hb].
  - eapply eval_exp_snd; eassumption.
  - assert (HFM : {{ Γ ⊢ fst M : A }}) by (eapply wf_fst; eassumption).
    assert (HeqB : {{ Δ ⊢ B[σ,,fst (M[σ])] ≈ B[Id,,fst M][σ] : Type@i }}).
    { apply wf_exp_eq_sym. eapply wf_exp_eq_trans; [eapply h3_Bid_sub; eassumption |].
      eapply h3_sub_cong_ty; [| exact HBty].
      eapply wf_sub_eq_extend_cong; [apply sub_eq_refl; exact Hσ | exact HAty |].
      eapply wf_exp_eq_fst_sub; eassumption. }
    eapply glu_univ_elem_exp_conv_typ; [exact HgluB | | exact HeqB].
    eapply glu_univ_elem_exp_conv; [exact HgluB | exact HOEl |].
    apply wf_exp_eq_sym. eapply wf_exp_eq_snd_sub; eassumption.
Qed.

(* ======== Case_H4.v ======== *)
From Stdlib Require Import Lia List Relations.Relation_Definitions.
Generalizable All Variables.

(* ================= syntactic toolbox ================= *)
Lemma h4_conv_tyeq : forall Γ M M' k σ Δ,
    {{ Γ ⊢ M ≈ M' : Type@k[σ] }} -> {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ M ≈ M' : Type@k }}.
Proof.
  intros. eapply exp_eq_conv; [eassumption |]. eapply wf_exp_eq_typ_sub; eassumption.
Qed.

Lemma h4_conv_ty : forall Γ M k σ Δ,
    {{ Γ ⊢ M : Type@k[σ] }} -> {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ M : Type@k }}.
Proof.
  intros. eapply exp_conv; [eassumption |]. eapply wf_exp_eq_typ_sub; eassumption.
Qed.

Lemma h4_sub_typ : forall Γ σ Δ A k,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Γ ⊢ A[σ] : Type@k }}.
Proof.
  intros. eapply h4_conv_ty; [eapply wf_exp_sub; eassumption | eassumption].
Qed.

Lemma h4_comp_eq : forall Γ τ Γ' σ Γ'' A k,
    {{ Γ ⊢s τ : Γ' }} -> {{ Γ' ⊢s σ : Γ'' }} -> {{ Γ'' ⊢ A : Type@k }} ->
    {{ Γ ⊢ A[σ][τ] ≈ A[σ∘τ] : Type@k }}.
Proof.
  intros. apply wf_exp_eq_sym. eapply h4_conv_tyeq; [eapply wf_exp_eq_sub_compose; eassumption | eapply wf_sub_compose; eassumption].
Qed.

Lemma h4_ctx_ext : forall Γ A k, {{ Γ ⊢ A : Type@k }} -> {{ ⊢ Γ, A }}.
Proof.
  intros. destruct (presup_exp _ _ _ H) as [? _]. eapply wf_ctx_extend; eassumption.
Qed.

Lemma h4_qsub : forall Γ σ Δ A k,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Γ, A[σ] ⊢s q σ : Δ, A }}.
Proof.
  intros.
  assert (HA : {{ Γ ⊢ A[σ] : Type@k }}) by (eapply h4_sub_typ; eassumption).
  assert (Hc : {{ ⊢ Γ, A[σ] }}) by (eapply h4_ctx_ext; eassumption).
  assert (Hwk : {{ Γ, A[σ] ⊢s Wk : Γ }}) by (eapply wf_sub_weaken; eassumption).
  simpl. eapply wf_sub_extend; [eapply wf_sub_compose; eassumption | eassumption |].
  eapply exp_conv.
  - eapply wf_vlookup; [exact Hc | constructor].
  - eapply h4_comp_eq; eassumption.
Qed.

Lemma h4_sub_cong_ty : forall Γ σ σ' Δ B k,
    {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Δ ⊢ B : Type@k }} -> {{ Γ ⊢ B[σ] ≈ B[σ'] : Type@k }}.
Proof.
  intros. eapply h4_conv_tyeq; [eapply wf_exp_eq_sub_cong; [apply exp_eq_refl; eassumption | eassumption] |].
  destruct (presup_sub_eq _ _ _ _ H) as [? _]. eassumption.
Qed.

Lemma h4_tm_conv_sub : forall Γ σ σ' Δ M A k,
    {{ Γ ⊢ M : A[σ] }} -> {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Γ ⊢ M : A[σ'] }}.
Proof.
  intros. eapply exp_conv; [eassumption | eapply h4_sub_cong_ty; eassumption].
Qed.

Lemma h4_ext_sub : forall Γ' τ Γ σ Δ A k N,
    {{ Γ' ⊢s τ : Γ }} -> {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Γ' ⊢ N : A[σ][τ] }} ->
    {{ Γ' ⊢s τ,,N : Γ, A[σ] }}.
Proof.
  intros. eapply wf_sub_extend; [eassumption | eapply h4_sub_typ; eassumption | eassumption].
Qed.

Lemma h4_ext_sub2 : forall Γ' τ Γ σ Δ A k N,
    {{ Γ' ⊢s τ : Γ }} -> {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Γ' ⊢ N : A[σ][τ] }} ->
    {{ Γ' ⊢s (σ∘τ),,N : Δ, A }}.
Proof.
  intros. eapply wf_sub_extend; [eapply wf_sub_compose; eassumption | eassumption |].
  eapply exp_conv; [eassumption | eapply h4_comp_eq; eassumption].
Qed.

Lemma h4_qext : forall Γ' τ Γ σ Δ A k N,
    {{ Γ' ⊢s τ : Γ }} -> {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Γ' ⊢ N : A[σ][τ] }} ->
    {{ Γ' ⊢s (q σ)∘(τ,,N) ≈ (σ∘τ),,N : Δ, A }}.
Proof.
  intros.
  assert (HA : {{ Γ ⊢ A[σ] : Type@k }}) by (eapply h4_sub_typ; eassumption).
  assert (Hc : {{ ⊢ Γ, A[σ] }}) by (eapply h4_ctx_ext; eassumption).
  assert (Hwk : {{ Γ, A[σ] ⊢s Wk : Γ }}) by (eapply wf_sub_weaken; eassumption).
  assert (Hτ : {{ Γ' ⊢s τ,,N : Γ, A[σ] }}) by (eapply h4_ext_sub; eassumption).
  assert (Hσwk : {{ Γ, A[σ] ⊢s σ∘Wk : Δ }}) by (eapply wf_sub_compose; eassumption).
  assert (Hv : {{ Γ, A[σ] ⊢ #0 : A[σ∘Wk] }}).
  { eapply exp_conv; [eapply wf_vlookup; [exact Hc | constructor] | eapply h4_comp_eq; eassumption]. }
  simpl.
  eapply wf_sub_eq_trans.
  - eapply wf_sub_eq_extend_compose; eassumption.
  - assert (Hpe : {{ Γ' ⊢s Wk∘(τ,,N) ≈ τ : Γ }}) by (eapply wf_sub_eq_p_extend; eassumption).
    assert (Hs : {{ Γ' ⊢s (σ∘Wk)∘(τ,,N) ≈ σ∘τ : Δ }}).
    { eapply wf_sub_eq_trans; [eapply wf_sub_eq_compose_assoc; eassumption |].
      eapply wf_sub_eq_compose_cong; [eassumption | apply sub_eq_refl; eassumption]. }
    eapply wf_sub_eq_extend_cong; [eassumption | eassumption |].
    eapply exp_eq_conv.
    + eapply wf_exp_eq_var_0_sub; eassumption.
    + eapply wf_exp_eq_trans; [eapply h4_comp_eq; eassumption |].
      apply wf_exp_eq_sym. eapply h4_sub_cong_ty; eassumption.
Qed.

Lemma h4_Bq_eq : forall Γ' τ Γ σ Δ A B k N,
    {{ Γ' ⊢s τ : Γ }} -> {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Δ, A ⊢ B : Type@k }} ->
    {{ Γ' ⊢ N : A[σ][τ] }} ->
    {{ Γ' ⊢ B[q σ][τ,,N] ≈ B[(σ∘τ),,N] : Type@k }}.
Proof.
  intros.
  eapply wf_exp_eq_trans.
  - apply wf_exp_eq_sym.
    assert (Hτ : {{ Γ' ⊢s τ,,N : Γ, A[σ] }}) by (eapply h4_ext_sub; eassumption).
    assert (Hq : {{ Γ, A[σ] ⊢s q σ : Δ, A }}) by (eapply h4_qsub; eassumption).
    eapply h4_conv_tyeq; [eapply wf_exp_eq_sub_compose; eassumption | eapply wf_sub_compose; eassumption].
  - eapply h4_sub_cong_ty; [eapply h4_qext; eassumption | eassumption].
Qed.

Lemma h4_sub_id_ty : forall Γ A k, {{ Γ ⊢ A : Type@k }} -> {{ Γ ⊢ A[Id] ≈ A : Type@k }}.
Proof.
  intros. eapply wf_exp_eq_sub_id; eassumption.
Qed.

Lemma h4_Bq_id : forall Γ σ Δ A B k N,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Δ, A ⊢ B : Type@k }} -> {{ Γ ⊢ N : A[σ] }} ->
    {{ Γ ⊢ B[q σ][Id,,N] ≈ B[σ,,N] : Type@k }}.
Proof.
  intros.
  destruct (presup_sub _ _ _ H) as [Hc ?].
  assert (HI : {{ Γ ⊢s Id : Γ }}) by (apply wf_sub_id; exact Hc).
  assert (HA : {{ Γ ⊢ A[σ] : Type@k }}) by (eapply h4_sub_typ; eassumption).
  assert (HN : {{ Γ ⊢ N : A[σ][Id] }}) by (eapply exp_conv; [eassumption | apply wf_exp_eq_sym; apply h4_sub_id_ty; exact HA]).
  eapply wf_exp_eq_trans; [eapply h4_Bq_eq; eassumption |].
  assert (Hσ : {{ Γ ⊢s σ∘Id ≈ σ : Δ }}) by (apply wf_sub_eq_id_compose_left; eassumption).
  eapply h4_sub_cong_ty; [| eassumption].
  eapply wf_sub_eq_extend_cong; [exact Hσ | eassumption |].
  apply exp_eq_refl. eapply h4_tm_conv_sub; [eassumption | apply wf_sub_eq_sym; exact Hσ | eassumption].
Qed.

Lemma h4_Bid_sub : forall Γ σ Δ A B k M,
    {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@k }} -> {{ Δ, A ⊢ B : Type@k }} -> {{ Δ ⊢ M : A }} ->
    {{ Γ ⊢ B[Id,,M][σ] ≈ B[σ,,M[σ]] : Type@k }}.
Proof.
  intros.
  destruct (presup_sub _ _ _ H) as [Hc Hd].
  assert (HI : {{ Δ ⊢s Id : Δ }}) by (apply wf_sub_id; exact Hd).
  assert (HM : {{ Δ ⊢ M : A[Id] }}) by (eapply exp_conv; [eassumption | apply wf_exp_eq_sym; apply h4_sub_id_ty; eassumption]).
  assert (HIM : {{ Δ ⊢s Id,,M : Δ, A }}) by (eapply wf_sub_extend; eassumption).
  assert (Hσ : {{ Γ ⊢s Id∘σ ≈ σ : Δ }}) by (apply wf_sub_eq_id_compose_right; eassumption).
  assert (HMσ : {{ Γ ⊢ M[σ] : A[σ] }}) by (eapply wf_exp_sub; eassumption).
  eapply wf_exp_eq_trans.
  - apply wf_exp_eq_sym. eapply h4_conv_tyeq; [eapply wf_exp_eq_sub_compose; eassumption | eapply wf_sub_compose; eassumption].
  - eapply h4_sub_cong_ty; [| eassumption].
    eapply wf_sub_eq_trans; [eapply wf_sub_eq_extend_compose; eassumption |].
    eapply wf_sub_eq_extend_cong; [exact Hσ | eassumption |].
    apply exp_eq_refl. eapply h4_tm_conv_sub; [eassumption | apply wf_sub_eq_sym; exact Hσ | eassumption].
Qed.

(* ================= semantic / glue helpers ================= *)
Lemma h4_typ_data : forall Γ A i Δ σ ρ,
    glu_exp Γ A {{{ Type@i }}} -> glu_ctx Δ σ Γ ρ ->
    exists a IR IP IEl, {{ ⟦ A ⟧ ρ ↘ a }} /\ glu_univ_elem i IR IP IEl a /\ IP Δ {{{ A[σ] }}} /\
      {{ Δ ⊢ A[σ] : Type@i }} /\
      (forall Δ' τ W, {{ Δ' ⊢w τ : Δ }} -> {{ Rtyp a in (length Δ') ↘ W }} -> {{ Δ' ⊢ A[σ][τ] ≈ W : Type@i }}).
Proof.
  intros * [_ H] Hg.
  destruct (H _ _ _ Hg) as (j & R & P & El & a0 & m & Ha0 & Hm & Hglu & HEl).
  inversion Ha0; subst.
  apply glu_univ_elem_univ_inv in Hglu as (_ & _ & _ & Hel).
  apply Hel in HEl. destruct HEl as (Hty & _ & _ & R' & P' & El' & HU & HP & Hesc).
  exists m, R', P', El'. repeat split; try assumption.
  eapply h4_conv_ty; [exact Hty | eapply glu_ctx_sub; exact Hg].
Qed.

Lemma h4_elem_data : forall Γ M A Δ σ ρ a i R P El,
    glu_exp Γ M A -> glu_ctx Δ σ Γ ρ -> {{ ⟦ A ⟧ ρ ↘ a }} -> glu_univ_elem i R P El a ->
    exists m, {{ ⟦ M ⟧ ρ ↘ m }} /\ El Δ {{{ M[σ] }}} {{{ A[σ] }}} m.
Proof.
  intros * [_ H] Hg Ha HG.
  destruct (H _ _ _ Hg) as (j & R0 & P0 & El0 & a0 & m & Ha0 & Hm & HG0 & HEl).
  assert (a0 = a) by (eapply eval_exp_det; eassumption). subst a0.
  destruct (glu_univ_elem_unique _ _ _ _ _ _ _ _ _ HG0 HG) as (_ & _ & Heq).
  exists m. split; [exact Hm | apply Heq; exact HEl].
Qed.

Lemma h4_eq_glue : forall i IR IP IEl a m1 m2,
    glu_univ_elem i IR IP IEl a -> IR m1 m1 -> IR m2 m2 ->
    glu_univ_elem i (per_eq IR m1 m2) (eq_glu_typ_pred IP IEl m1 m2)
      (eq_glu_exp_pred (per_eq IR m1 m2) IP IEl m1 m2) (d_eq a m1 m2).
Proof.
  intros * HG H1 H2.
  eapply glu_univ_elem_eq_intro; [| exact HG | unfold typ_pred_equiv; intros; reflexivity | unfold exp_pred_equiv; intros; reflexivity].
  eapply per_univ_elem_eq_intro; [eapply glu_univ_elem_per; exact HG | exact H1 | exact H2].
Qed.

Lemma h4_sub_cong_tm : forall Δ' τ Δ M M' k,
    {{ Δ ⊢ M ≈ M' : Type@k }} -> {{ Δ' ⊢s τ : Δ }} -> {{ Δ' ⊢ M[τ] ≈ M'[τ] : Type@k }}.
Proof.
  intros. eapply h4_conv_tyeq; [eapply wf_exp_eq_sub_cong; [eassumption | apply sub_eq_refl; eassumption] | eassumption].
Qed.

Lemma h4_eq_sub_sub : forall Δ' τ Δ σ Γ A M N i A' M' N',
    {{ Δ' ⊢s τ : Δ }} -> {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ M : A }} -> {{ Γ ⊢ N : A }} ->
    {{ Δ' ⊢ A[σ][τ] ≈ A' : Type@i }} -> {{ Δ' ⊢ M[σ][τ] ≈ M' : A[σ][τ] }} -> {{ Δ' ⊢ N[σ][τ] ≈ N' : A[σ][τ] }} ->
    {{ Δ' ⊢ (Eq A M N)[σ][τ] ≈ Eq A' M' N' : Type@i }}.
Proof.
  intros * Hτ Hσ HA HM HN Ea Em En.
  assert (HAσ : {{ Δ ⊢ A[σ] : Type@i }}) by (eapply h4_sub_typ; eassumption).
  assert (HMσ : {{ Δ ⊢ M[σ] : A[σ] }}) by (eapply wf_exp_sub; eassumption).
  assert (HNσ : {{ Δ ⊢ N[σ] : A[σ] }}) by (eapply wf_exp_sub; eassumption).
  eapply wf_exp_eq_trans.
  - eapply h4_sub_cong_tm; [eapply wf_exp_eq_eq_sub; eassumption | eassumption].
  - eapply wf_exp_eq_trans.
    + eapply wf_exp_eq_eq_sub; eassumption.
    + eapply wf_exp_eq_eq_cong; eassumption.
Qed.

Lemma glu_wf_eq :
  `( glu_exp Γ A {{{ Type@i }}} ->
     glu_exp Γ M A ->
     glu_exp Γ N A ->
     glu_exp Γ {{{ Eq A M N }}} {{{ Type@i }}} ).
Proof.
  intros * HA HM HN.
  assert (HAt := glu_exp_wf _ _ _ HA). assert (HMt := glu_exp_wf _ _ _ HM). assert (HNt := glu_exp_wf _ _ _ HN).
  split; [eapply wf_eq; eassumption |].
  intros Δ σ ρ Hc.
  pose proof (glu_ctx_sub _ _ _ _ Hc) as Hσ.
  destruct (h4_typ_data _ _ _ _ _ _ HA Hc) as (a & IR & IP & IEl & Ha & Hga & HP & HAty & Hesc).
  destruct (h4_elem_data _ _ _ _ _ _ _ _ _ _ _ HM Hc Ha Hga) as (m1 & Hm1 & HEl1).
  destruct (h4_elem_data _ _ _ _ _ _ _ _ _ _ _ HN Hc Ha Hga) as (m2 & Hm2 & HEl2).
  pose proof (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ Hga HEl1) as HR1.
  pose proof (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ Hga HEl2) as HR2.
  pose proof (h4_eq_glue _ _ _ _ _ _ _ Hga HR1 HR2) as Heq.
  exists (S i), (per_univ i), (univ_glu_typ_pred i), (univ_glu_exp_pred i (per_univ i) (glu_univ_elem i)), (d_univ i), (d_eq a m1 m2).
  split; [constructor |].
  split; [eapply eval_exp_eq; eassumption |].
  split.
  { apply glu_univ_elem_univ_intro; [lia | | |]; unfold rel_equiv, typ_pred_equiv, exp_pred_equiv; intros; reflexivity. }
  unfold univ_glu_exp_pred.
  refine (conj _ (conj _ (conj _ _))).
  - eapply wf_exp_sub; [exact Hσ | eapply wf_eq; eassumption].
  - exists (per_eq IR m1 m2). eapply per_univ_elem_eq_intro; [eapply glu_univ_elem_per; exact Hga | exact HR1 | exact HR2].
  - exists (S i). split; [lia | eapply wf_exp_eq_typ_sub; eassumption].
  - exists (per_eq IR m1 m2), (eq_glu_typ_pred IP IEl m1 m2), (eq_glu_exp_pred (per_eq IR m1 m2) IP IEl m1 m2).
    refine (conj Heq (conj _ _)).
    + exists i, {{{ A[σ] }}}, {{{ M[σ] }}}, {{{ N[σ] }}}.
      repeat split.
      * exact HAty.
      * eapply wf_exp_sub; eassumption.
      * eapply wf_exp_sub; eassumption.
      * eapply wf_exp_eq_eq_sub; eassumption.
      * exact HP.
      * exact HEl1.
      * exact HEl2.
    + intros Δ' τ W Hτ HW.
      inversion HW; subst. simpl.
      pose proof (weakening_sub _ _ _ Hτ) as Hτs.
      match goal with
      | Hra : read_typ _ a _, Hr1 : read_nf _ (d_dom a m1) _, Hr2 : read_nf _ (d_dom a m2) _ |- _ =>
        pose proof (Hesc _ _ _ Hτ Hra) as E1;
        destruct (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ _ Hga (glu_univ_elem_exp_mono _ _ _ _ _ _ _ _ _ _ _ Hga HEl1 Hτ)) as (W1 & HW1 & E2);
        destruct (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ _ Hga (glu_univ_elem_exp_mono _ _ _ _ _ _ _ _ _ _ _ Hga HEl2 Hτ)) as (W2 & HW2 & E3);
        pose proof (read_nf_det _ _ _ _ HW1 Hr1) as ->;
        pose proof (read_nf_det _ _ _ _ HW2 Hr2) as ->;
        eapply h4_eq_sub_sub; eassumption
      end.
Qed.

Lemma glu_wf_refl :
  `( glu_exp Γ A {{{ Type@i }}} ->
     glu_exp Γ M A ->
     glu_exp Γ {{{ refl A M }}} {{{ Eq A M M }}} ).
Proof.
  intros * HA HM.
  assert (HAt := glu_exp_wf _ _ _ HA). assert (HMt := glu_exp_wf _ _ _ HM).
  split; [eapply wf_refl; eassumption |].
  intros Δ σ ρ Hc.
  pose proof (glu_ctx_sub _ _ _ _ Hc) as Hσ.
  destruct (h4_typ_data _ _ _ _ _ _ HA Hc) as (a & IR & IP & IEl & Ha & Hga & HP & HAty & Hesc).
  destruct (h4_elem_data _ _ _ _ _ _ _ _ _ _ _ HM Hc Ha Hga) as (m & Hm & HEl).
  pose proof (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ Hga HEl) as HR.
  pose proof (h4_eq_glue _ _ _ _ _ _ _ Hga HR HR) as Heq.
  exists i, (per_eq IR m m), (eq_glu_typ_pred IP IEl m m), (eq_glu_exp_pred (per_eq IR m m) IP IEl m m), (d_eq a m m), (d_refl m).
  split; [eapply eval_exp_eq; eassumption |].
  split; [eapply eval_exp_refl; eassumption |].
  split; [exact Heq |].
  refine (conj _ (conj _ _)).
  - eapply wf_exp_sub; [exact Hσ | eapply wf_refl; eassumption].
  - constructor; exact HR.
  - assert (HMσ : {{ Δ ⊢ M[σ] : A[σ] }}) by (eapply wf_exp_sub; eassumption).
    exists i, {{{ A[σ] }}}, {{{ M[σ] }}}, {{{ M[σ] }}}.
    split.
    + repeat split; try assumption.
      eapply wf_exp_eq_eq_sub; eassumption.
    + left. exists {{{ M[σ] }}}, m. repeat split; try assumption.
      * exists i. eapply wf_exp_eq_eq_sub; eassumption.
      * eapply exp_eq_conv; [eapply wf_exp_eq_refl_sub; eassumption |].
        eapply wf_exp_eq_eq_sub; eassumption.
Qed.

(* ================= syntactic lemmas for eqrec ================= *)
Lemma h4_Wk : forall Γ A k, {{ Γ ⊢ A : Type@k }} -> {{ Γ, A ⊢s Wk : Γ }}.
Proof. intros. eapply wf_sub_weaken; eapply h4_ctx_ext; eassumption. Qed.

Lemma h4_wkA : forall Γ A k, {{ Γ ⊢ A : Type@k }} -> {{ Γ, A ⊢ A[Wk] : Type@k }}.
Proof. intros. eapply h4_sub_typ; [eapply h4_Wk; eassumption | eassumption]. Qed.

Lemma h4_v0 : forall Γ A k, {{ Γ ⊢ A : Type@k }} -> {{ Γ, A ⊢ #0 : A[Wk] }}.
Proof. intros. eapply wf_vlookup; [eapply h4_ctx_ext; eassumption | constructor]. Qed.

Lemma h4_ctx2 : forall Γ A k, {{ Γ ⊢ A : Type@k }} -> {{ ⊢ Γ, A, A[Wk] }}.
Proof. intros. eapply h4_ctx_ext. eapply h4_wkA; eassumption. Qed.

Lemma h4_wkwk : forall Γ A k, {{ Γ ⊢ A : Type@k }} -> {{ Γ, A, A[Wk] ⊢s Wk∘Wk : Γ }}.
Proof.
  intros. eapply wf_sub_compose; eapply h4_Wk; [eapply h4_wkA | ]; eassumption.
Qed.

Lemma h4_E_wf : forall Γ A k, {{ Γ ⊢ A : Type@k }} ->
    {{ Γ, A, A[Wk] ⊢ A[Wk∘Wk] : Type@k }} /\ {{ Γ, A, A[Wk] ⊢ #1 : A[Wk∘Wk] }} /\ {{ Γ, A, A[Wk] ⊢ #0 : A[Wk∘Wk] }}.
Proof.
  intros * HA.
  assert (HAw : {{ Γ, A ⊢ A[Wk] : Type@k }}) by (eapply h4_wkA; exact HA).
  assert (Hc2 : {{ ⊢ Γ, A, A[Wk] }}) by (eapply h4_ctx2; exact HA).
  assert (Hcmp : {{ Γ, A, A[Wk] ⊢ A[Wk][Wk] ≈ A[Wk∘Wk] : Type@k }}).
  { eapply h4_comp_eq; [eapply h4_Wk; exact HAw | eapply h4_Wk; exact HA | exact HA]. }
  repeat split.
  - eapply h4_sub_typ; [eapply h4_wkwk; exact HA | exact HA].
  - eapply exp_conv; [| exact Hcmp]. eapply wf_vlookup; [exact Hc2 |]. constructor. constructor.
  - eapply exp_conv; [| exact Hcmp]. eapply wf_vlookup; [exact Hc2 |]. constructor.
Qed.

Lemma h4_Etyp : forall Γ A k, {{ Γ ⊢ A : Type@k }} -> {{ Γ, A, A[Wk] ⊢ Eq A[Wk∘Wk] #1 #0 : Type@k }}.
Proof. intros * HA. destruct (h4_E_wf _ _ _ HA) as (? & ? & ?). eapply wf_eq; eassumption. Qed.

Lemma h4_E1 : forall Δ σ Γ A k X,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@k }} -> {{ Δ ⊢ X : A[σ] }} -> {{ Δ ⊢ A[Wk][σ,,X] ≈ A[σ] : Type@k }}.
Proof.
  intros * Hσ HA HX.
  assert (Hs : {{ Δ ⊢s σ,,X : Γ, A }}) by (eapply wf_sub_extend; eassumption).
  eapply wf_exp_eq_trans.
  - eapply h4_comp_eq; [exact Hs | eapply h4_Wk; exact HA | exact HA].
  - eapply h4_sub_cong_ty; [| exact HA].
    eapply wf_sub_eq_p_extend; eassumption.
Qed.

Lemma h4_E2 : forall Δ σ Γ A k X Y,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@k }} -> {{ Δ ⊢ X : A[σ] }} -> {{ Δ ⊢ Y : A[σ] }} ->
    {{ Δ ⊢ A[Wk][Wk][σ,,X,,Y] ≈ A[σ] : Type@k }}.
Proof.
  intros * Hσ HA HX HY.
  assert (Hs : {{ Δ ⊢s σ,,X : Γ, A }}) by (eapply wf_sub_extend; eassumption).
  assert (HAw : {{ Γ, A ⊢ A[Wk] : Type@k }}) by (eapply h4_wkA; exact HA).
  assert (E1 : {{ Δ ⊢ A[Wk][σ,,X] ≈ A[σ] : Type@k }}) by (eapply h4_E1; eassumption).
  assert (HY' : {{ Δ ⊢ Y : A[Wk][σ,,X] }}) by (eapply exp_conv; [exact HY | apply wf_exp_eq_sym; exact E1]).
  eapply wf_exp_eq_trans; [| exact E1].
  eapply h4_E1; eassumption.
Qed.

Lemma h4_E4g : forall Δ τ Γ A k y,
    {{ Δ ⊢s τ : Γ, A }} -> {{ Γ ⊢ A : Type@k }} -> {{ Δ ⊢ y : A[Wk][τ] }} ->
    {{ Δ ⊢ (Eq A[Wk∘Wk] #1 #0)[τ,,y] ≈ Eq A[Wk][τ] #0[τ] y : Type@k }}.
Proof.
  intros * Hτ HA Hy.
  destruct (h4_E_wf _ _ _ HA) as (HA2 & H1 & H0).
  assert (HAw : {{ Γ, A ⊢ A[Wk] : Type@k }}) by (eapply h4_wkA; exact HA).
  assert (Hς : {{ Δ ⊢s τ,,y : Γ, A, A[Wk] }}) by (eapply wf_sub_extend; eassumption).
  assert (Hcmp : {{ Γ, A, A[Wk] ⊢ A[Wk][Wk] ≈ A[Wk∘Wk] : Type@k }}).
  { eapply h4_comp_eq; [eapply h4_Wk; exact HAw | eapply h4_Wk; exact HA | exact HA]. }
  assert (EA : {{ Δ ⊢ A[Wk∘Wk][τ,,y] ≈ A[Wk][τ] : Type@k }}).
  { eapply wf_exp_eq_trans.
    - eapply h4_sub_cong_tm; [apply wf_exp_eq_sym; exact Hcmp | exact Hς].
    - eapply h4_E1; eassumption. }
  eapply wf_exp_eq_trans.
  - eapply wf_exp_eq_eq_sub; eassumption.
  - eapply wf_exp_eq_eq_cong.
    + exact EA.
    + eapply exp_eq_conv; [eapply wf_exp_eq_var_S_sub; [exact Hτ | exact HAw | exact Hy | constructor] |].
      apply wf_exp_eq_sym. exact EA.
    + eapply exp_eq_conv; [eapply wf_exp_eq_var_0_sub; [exact Hτ | exact HAw | exact Hy] |].
      apply wf_exp_eq_sym. exact EA.
Qed.

Lemma h4_E4 : forall Δ σ Γ A k X Y,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@k }} -> {{ Δ ⊢ X : A[σ] }} -> {{ Δ ⊢ Y : A[σ] }} ->
    {{ Δ ⊢ (Eq A[Wk∘Wk] #1 #0)[σ,,X,,Y] ≈ Eq A[σ] X Y : Type@k }}.
Proof.
  intros * Hσ HA HX HY.
  assert (Hs : {{ Δ ⊢s σ,,X : Γ, A }}) by (eapply wf_sub_extend; eassumption).
  assert (E1 : {{ Δ ⊢ A[Wk][σ,,X] ≈ A[σ] : Type@k }}) by (eapply h4_E1; eassumption).
  assert (HY' : {{ Δ ⊢ Y : A[Wk][σ,,X] }}) by (eapply exp_conv; [exact HY | apply wf_exp_eq_sym; exact E1]).
  assert (HAw : {{ Γ, A ⊢ A[Wk] : Type@k }}) by (eapply h4_wkA; exact HA).
  eapply wf_exp_eq_trans.
  - eapply h4_E4g; eassumption.
  - eapply wf_exp_eq_eq_cong.
    + exact E1.
    + eapply exp_eq_conv; [eapply wf_exp_eq_var_0_sub; eassumption |].
      apply wf_exp_eq_sym. exact E1.
    + apply exp_eq_refl. exact HY'.
Qed.

(* typing of 2-fold extensions over a substitution into Γ, A *)
Lemma h4_ext2_typ : forall Δ τ Γ A k y z,
    {{ Δ ⊢s τ : Γ, A }} -> {{ Γ ⊢ A : Type@k }} -> {{ Δ ⊢ y : A[Wk][τ] }} ->
    {{ Δ ⊢ z : (Eq A[Wk∘Wk] #1 #0)[τ,,y] }} ->
    {{ Δ ⊢s τ,,y,,z : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros * Hτ HA Hy Hz.
  assert (HAw : {{ Γ, A ⊢ A[Wk] : Type@k }}) by (eapply h4_wkA; exact HA).
  eapply wf_sub_extend; [eapply wf_sub_extend; eassumption | eapply h4_Etyp; exact HA | exact Hz].
Qed.

Lemma h4_ext3_typ : forall Δ σ Γ A k X Y Z,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@k }} -> {{ Δ ⊢ X : A[σ] }} -> {{ Δ ⊢ Y : A[σ] }} ->
    {{ Δ ⊢ Z : Eq A[σ] X Y }} ->
    {{ Δ ⊢s σ,,X,,Y,,Z : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros * Hσ HA HX HY HZ.
  assert (Hs : {{ Δ ⊢s σ,,X : Γ, A }}) by (eapply wf_sub_extend; eassumption).
  assert (E1 : {{ Δ ⊢ A[Wk][σ,,X] ≈ A[σ] : Type@k }}) by (eapply h4_E1; eassumption).
  assert (HY' : {{ Δ ⊢ Y : A[Wk][σ,,X] }}) by (eapply exp_conv; [exact HY | apply wf_exp_eq_sym; exact E1]).
  eapply h4_ext2_typ; [exact Hs | exact HA | exact HY' |].
  eapply exp_conv; [exact HZ | apply wf_exp_eq_sym; eapply h4_E4; eassumption].
Qed.

(* #0 of the context Δ, A[σ] has type A[σ∘Wk] *)
Lemma h4_v0q : forall Δ σ Γ A k,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@k }} -> {{ Δ, A[σ] ⊢ #0 : A[σ∘Wk] }}.
Proof.
  intros.
  assert (HA : {{ Δ ⊢ A[σ] : Type@k }}) by (eapply h4_sub_typ; eassumption).
  assert (Hc : {{ ⊢ Δ, A[σ] }}) by (eapply h4_ctx_ext; eassumption).
  assert (Hwk : {{ Δ, A[σ] ⊢s Wk : Δ }}) by (eapply wf_sub_weaken; eassumption).
  eapply exp_conv; [eapply wf_vlookup; [exact Hc | constructor] | eapply h4_comp_eq; eassumption].
Qed.

Lemma h4_Q2 : forall Δ σ Γ A k,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@k }} ->
    {{ Δ, A[σ] ⊢ A[σ][Wk] ≈ A[Wk][q σ] : Type@k }}.
Proof.
  intros * Hσ HA.
  assert (HAσ : {{ Δ ⊢ A[σ] : Type@k }}) by (eapply h4_sub_typ; eassumption).
  assert (Hc : {{ ⊢ Δ, A[σ] }}) by (eapply h4_ctx_ext; eassumption).
  assert (HWk : {{ Δ, A[σ] ⊢s Wk : Δ }}) by (eapply wf_sub_weaken; eassumption).
  assert (Hq : {{ Δ, A[σ] ⊢s q σ : Γ, A }}) by (eapply h4_qsub; eassumption).
  assert (Hσw : {{ Δ, A[σ] ⊢s σ∘Wk : Γ }}) by (eapply wf_sub_compose; eassumption).
  assert (Hv : {{ Δ, A[σ] ⊢ #0 : A[σ∘Wk] }}) by (eapply h4_v0q; eassumption).
  assert (Hpe : {{ Δ, A[σ] ⊢s Wk∘(q σ) ≈ σ∘Wk : Γ }}) by (simpl; eapply wf_sub_eq_p_extend; eassumption).
  eapply wf_exp_eq_trans.
  - eapply h4_comp_eq; [exact HWk | exact Hσ | exact HA].
  - apply wf_exp_eq_sym.
    eapply wf_exp_eq_trans.
    + eapply h4_comp_eq; [exact Hq | eapply h4_Wk; exact HA | exact HA].
    + eapply h4_sub_cong_ty; eassumption.
Qed.

Lemma h4_R2 : forall Δ σ Γ A k,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@k }} ->
    {{ Δ, A[σ], A[σ][Wk] ⊢ A[σ][Wk][Wk] ≈ A[Wk][(q σ)∘Wk] : Type@k }}.
Proof.
  intros * Hσ HA.
  assert (HAσ : {{ Δ ⊢ A[σ] : Type@k }}) by (eapply h4_sub_typ; eassumption).
  assert (Hq : {{ Δ, A[σ] ⊢s q σ : Γ, A }}) by (eapply h4_qsub; eassumption).
  assert (HAw : {{ Γ, A ⊢ A[Wk] : Type@k }}) by (eapply h4_wkA; exact HA).
  assert (HY2 : {{ Δ, A[σ] ⊢ A[σ][Wk] : Type@k }}) by (eapply h4_wkA; exact HAσ).
  assert (Hc2 : {{ ⊢ Δ, A[σ], A[σ][Wk] }}) by (eapply h4_ctx_ext; exact HY2).
  assert (HWk : {{ Δ, A[σ], A[σ][Wk] ⊢s Wk : Δ, A[σ] }}) by (eapply wf_sub_weaken; exact Hc2).
  eapply wf_exp_eq_trans.
  - eapply h4_sub_cong_tm; [eapply h4_Q2; eassumption | exact HWk].
  - eapply h4_comp_eq; [exact HWk | exact Hq | exact HAw].
Qed.

Lemma h4_qq_typ : forall Δ σ Γ A k,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@k }} ->
    {{ Δ, A[σ], A[σ][Wk] ⊢s q (q σ) : Γ, A, A[Wk] }}.
Proof.
  intros * Hσ HA.
  assert (HAσ : {{ Δ ⊢ A[σ] : Type@k }}) by (eapply h4_sub_typ; eassumption).
  assert (Hq : {{ Δ, A[σ] ⊢s q σ : Γ, A }}) by (eapply h4_qsub; eassumption).
  assert (HAw : {{ Γ, A ⊢ A[Wk] : Type@k }}) by (eapply h4_wkA; exact HA).
  assert (HY2 : {{ Δ, A[σ] ⊢ A[σ][Wk] : Type@k }}) by (eapply h4_wkA; exact HAσ).
  assert (Hc2 : {{ ⊢ Δ, A[σ], A[σ][Wk] }}) by (eapply h4_ctx_ext; exact HY2).
  assert (HWk : {{ Δ, A[σ], A[σ][Wk] ⊢s Wk : Δ, A[σ] }}) by (eapply wf_sub_weaken; exact Hc2).
  simpl. eapply wf_sub_extend; [eapply wf_sub_compose; eassumption | exact HAw |].
  eapply exp_conv; [eapply wf_vlookup; [exact Hc2 | constructor] |].
  eapply h4_R2; eassumption.
Qed.

Lemma h4_Q3 : forall Δ σ Γ A k,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@k }} ->
    {{ Δ, A[σ], A[σ][Wk] ⊢ Eq A[σ][Wk∘Wk] #1 #0 ≈ (Eq A[Wk∘Wk] #1 #0)[q (q σ)] : Type@k }}.
Proof.
  intros * Hσ HA.
  destruct (h4_E_wf _ _ _ HA) as (HA2 & H1 & H0).
  assert (HAσ : {{ Δ ⊢ A[σ] : Type@k }}) by (eapply h4_sub_typ; eassumption).
  assert (Hc1 : {{ ⊢ Δ, A[σ] }}) by (eapply h4_ctx_ext; exact HAσ).
  assert (HWk1 : {{ Δ, A[σ] ⊢s Wk : Δ }}) by (eapply wf_sub_weaken; exact Hc1).
  assert (Hq : {{ Δ, A[σ] ⊢s q σ : Γ, A }}) by (eapply h4_qsub; eassumption).
  assert (HAw : {{ Γ, A ⊢ A[Wk] : Type@k }}) by (eapply h4_wkA; exact HA).
  assert (HY2 : {{ Δ, A[σ] ⊢ A[σ][Wk] : Type@k }}) by (eapply h4_wkA; exact HAσ).
  assert (Hc2 : {{ ⊢ Δ, A[σ], A[σ][Wk] }}) by (eapply h4_ctx_ext; exact HY2).
  assert (HWk : {{ Δ, A[σ], A[σ][Wk] ⊢s Wk : Δ, A[σ] }}) by (eapply wf_sub_weaken; exact Hc2).
  assert (Hτ' : {{ Δ, A[σ], A[σ][Wk] ⊢s (q σ)∘Wk : Γ, A }}) by (eapply wf_sub_compose; eassumption).
  assert (R2 : {{ Δ, A[σ], A[σ][Wk] ⊢ A[σ][Wk][Wk] ≈ A[Wk][(q σ)∘Wk] : Type@k }}) by (eapply h4_R2; eassumption).
  assert (Hv0 : {{ Δ, A[σ], A[σ][Wk] ⊢ #0 : A[Wk][(q σ)∘Wk] }}).
  { eapply exp_conv; [eapply wf_vlookup; [exact Hc2 | constructor] | exact R2]. }
  assert (Hς : {{ Δ, A[σ], A[σ][Wk] ⊢s q (q σ) : Γ, A, A[Wk] }}) by (eapply h4_qq_typ; eassumption).
  assert (Hcmp : {{ Γ, A, A[Wk] ⊢ A[Wk][Wk] ≈ A[Wk∘Wk] : Type@k }}).
  { eapply h4_comp_eq; [eapply h4_Wk; exact HAw | eapply h4_Wk; exact HA | exact HA]. }
  assert (EA1 : {{ Δ, A[σ], A[σ][Wk] ⊢ A[Wk∘Wk][q (q σ)] ≈ A[Wk][(q σ)∘Wk] : Type@k }}).
  { eapply wf_exp_eq_trans.
    - eapply h4_sub_cong_tm; [apply wf_exp_eq_sym; exact Hcmp | exact Hς].
    - simpl. eapply h4_E1; [exact Hτ' | exact HAw | exact Hv0]. }
  assert (Hcmp2 : {{ Δ, A[σ], A[σ][Wk] ⊢ A[σ][Wk][Wk] ≈ A[σ][Wk∘Wk] : Type@k }}).
  { eapply h4_comp_eq; [exact HWk | eapply h4_Wk; exact HAσ | exact HAσ]. }
  assert (EA : {{ Δ, A[σ], A[σ][Wk] ⊢ A[Wk∘Wk][q (q σ)] ≈ A[σ][Wk∘Wk] : Type@k }}).
  { eapply wf_exp_eq_trans; [exact EA1 |].
    eapply wf_exp_eq_trans; [apply wf_exp_eq_sym; exact R2 | exact Hcmp2]. }
  assert (HT0 : {{ Δ, A[σ], A[σ][Wk] ⊢ #0 : A[σ][Wk∘Wk] }}).
  { eapply exp_conv; [eapply wf_vlookup; [exact Hc2 | constructor] | exact Hcmp2]. }
  assert (HT1 : {{ Δ, A[σ], A[σ][Wk] ⊢ #1 : A[σ][Wk∘Wk] }}).
  { eapply exp_conv; [eapply wf_vlookup; [exact Hc2 | constructor; constructor] | exact Hcmp2]. }
  apply wf_exp_eq_sym.
  eapply wf_exp_eq_trans.
  - eapply wf_exp_eq_eq_sub; eassumption.
  - eapply wf_exp_eq_eq_cong.
    + exact EA.
    + (* #1[ς] ≈ #1 *)
      eapply exp_eq_conv; [| apply wf_exp_eq_sym; exact EA1].
      assert (Ta : {{ Δ, A[σ], A[σ][Wk] ⊢ A[σ][Wk][Wk] ≈ A[σ∘Wk][Wk] : Type@k }}).
      { eapply h4_sub_cong_tm; [eapply h4_comp_eq; [exact HWk1 | exact Hσ | exact HA] | exact HWk]. }
      assert (Hv : {{ Δ, A[σ] ⊢ #0 : A[σ∘Wk] }}) by (eapply h4_v0q; eassumption).
      assert (HσW : {{ Δ, A[σ] ⊢s σ∘Wk : Γ }}) by (eapply wf_sub_compose; eassumption).
      assert (HAwk : {{ Γ, A ⊢ #0 : A[Wk] }}) by (eapply h4_v0; exact HA).
      eapply wf_exp_eq_trans.
      * simpl. eapply wf_exp_eq_var_S_sub; [exact Hτ' | exact HAw | exact Hv0 | constructor].
      * eapply wf_exp_eq_trans.
        -- eapply wf_exp_eq_sub_compose; [exact HWk | exact Hq | exact HAwk].
        -- eapply wf_exp_eq_trans.
           ++ eapply exp_eq_conv.
              ** eapply wf_exp_eq_sub_cong.
                 --- simpl. eapply wf_exp_eq_var_0_sub; [exact HσW | exact HA | exact Hv].
                 --- apply sub_eq_refl. exact HWk.
              ** eapply wf_exp_eq_trans; [apply wf_exp_eq_sym; exact Ta | exact R2].
           ++ eapply exp_eq_conv; [| exact R2].
              eapply wf_exp_eq_var_weaken; [exact Hc2 | constructor].
    + (* #0[ς] ≈ #0 *)
      eapply exp_eq_conv; [| apply wf_exp_eq_sym; exact EA1].
      simpl. eapply wf_exp_eq_var_0_sub; [exact Hτ' | exact HAw | exact Hv0].
Qed.

(* ================= glue: extension by a variable ================= *)
Lemma h4_var_ext : forall Γ A k Δ σ ρ i R P El a Y k',
    {{ Γ ⊢ A : Type@k }} -> glu_ctx Δ σ Γ ρ -> {{ ⟦ A ⟧ ρ ↘ a }} -> glu_univ_elem i R P El a ->
    P Δ {{{ A[σ] }}} -> {{ Δ ⊢ Y ≈ A[σ] : Type@k' }} ->
    glu_ctx {{{ Δ, Y }}} {{{ q σ }}} {{{ Γ, A }}} (extend_env ρ (d_neut a (d_var (length Δ)))).
Proof.
  intros * HA Hc Ha Hg HP Hconv.
  pose proof (glu_ctx_sub _ _ _ _ Hc) as Hσ.
  destruct (presup_exp_eq _ _ _ _ Hconv) as (HY & _).
  assert (HcY : {{ ⊢ Δ, Y }}) by (eapply h4_ctx_ext; exact HY).
  assert (HWk : {{ Δ, Y ⊢s Wk : Δ }}) by (eapply wf_sub_weaken; exact HcY).
  pose proof (weakening_wk_only _ _ HcY) as HW.
  pose proof (glu_ctx_mono _ _ _ _ _ _ Hc HW) as Hbase.
  assert (HPY : P Δ Y) by (eapply glu_univ_elem_typ_conv; [exact Hg | exact HP | apply wf_exp_eq_sym; exact Hconv]).
  pose proof (glu_univ_elem_var _ _ _ _ _ _ _ Hg HPY) as Hvar.
  assert (e1 : {{ Δ, Y ⊢ Y[Wk] ≈ A[σ][Wk] : Type@k' }}) by (eapply h4_sub_cong_tm; eassumption).
  assert (HAσ : {{ Δ ⊢ A[σ] : Type@k }}) by (eapply h4_sub_typ; eassumption).
  assert (e2 : {{ Δ, Y ⊢ A[σ][Wk] ≈ A[σ∘Wk] : Type@k }}) by (eapply h4_comp_eq; eassumption).
  eapply glu_ctx_extend; try eassumption.
  - eapply glu_univ_elem_typ_conv; [exact Hg | | exact e2].
    eapply glu_univ_elem_typ_mono; eassumption.
  - eapply glu_univ_elem_exp_conv_typ; [exact Hg | | exact e2].
    eapply glu_univ_elem_exp_conv_typ; [exact Hg | exact Hvar | exact e1].
Qed.

Lemma h4_eval_wk : forall A ρ v a, {{ ⟦ A ⟧ ρ ↘ a }} -> {{ ⟦ A[Wk] ⟧ ^(extend_env ρ v) ↘ a }}.
Proof. intros. eapply eval_exp_sub; [apply eval_sub_weaken | exact H]. Qed.

Lemma h4_eval_wkwk : forall A ρ v1 v2 a, {{ ⟦ A ⟧ ρ ↘ a }} -> {{ ⟦ A[Wk∘Wk] ⟧ ^(extend_env (extend_env ρ v1) v2) ↘ a }}.
Proof.
  intros. eapply eval_exp_sub; [eapply eval_sub_compose; apply eval_sub_weaken | exact H].
Qed.

Lemma h4_realize_var : forall i R a s, per_univ_elem i R a a -> R (d_neut a (d_var s)) (d_neut a (d_var s)).
Proof.
  intros * H. destruct (per_univ_elem_realize _ _ _ _ H) as (_ & _ & Hn).
  apply Hn. apply per_bot_var.
Qed.

Lemma h4_lookup_glue : forall Δ ς Γ' ρ' x T a i IR IP IEl,
    glu_ctx Δ ς Γ' ρ' -> {{ #x : T ∈ Γ' }} -> {{ ⟦ T ⟧ ρ' ↘ a }} -> glu_univ_elem i IR IP IEl a ->
    IP Δ {{{ T[ς] }}} /\ IEl Δ {{{ #x[ς] }}} {{{ T[ς] }}} (ρ' x).
Proof.
  intros * Hc Hl Ha Hg.
  destruct (glu_ctx_lookup _ _ _ _ _ _ Hc Hl) as (i' & R' & P' & El' & a' & Ha' & Hg' & HP' & HEl').
  assert (a' = a) by (eapply eval_exp_det; eassumption). subst a'.
  destruct (glu_univ_elem_unique _ _ _ _ _ _ _ _ _ Hg' Hg) as (_ & HPe & HEe).
  split; [apply HPe; exact HP' | apply HEe; exact HEl'].
Qed.

Lemma h4_ctx3_var : forall Γ A i Δ σ ρ IR IP IEl a,
    {{ Γ ⊢ A : Type@i }} -> glu_ctx Δ σ Γ ρ -> {{ ⟦ A ⟧ ρ ↘ a }} -> glu_univ_elem i IR IP IEl a ->
    IP Δ {{{ A[σ] }}} ->
    glu_ctx {{{ Δ, A[σ], A[σ][Wk], Eq A[σ][Wk∘Wk] #1 #0 }}} {{{ q (q (q σ)) }}}
      {{{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}}
      (extend_env (extend_env (extend_env ρ (d_neut a (d_var (length Δ))))
                    (d_neut a (d_var (S (length Δ)))))
         (d_neut (d_eq a (d_neut a (d_var (length Δ))) (d_neut a (d_var (S (length Δ))))) (d_var (S (S (length Δ)))))).
Proof.
  intros * HA Hc Ha Hg HP.
  pose proof (glu_ctx_sub _ _ _ _ Hc) as Hσ.
  pose proof (glu_univ_elem_per _ _ _ _ _ Hg) as Hper.
  assert (HAσ : {{ Δ ⊢ A[σ] : Type@i }}) by (eapply h4_sub_typ; eassumption).
  assert (HAw : {{ Γ, A ⊢ A[Wk] : Type@i }}) by (eapply h4_wkA; exact HA).
  set (v1 := d_neut a (d_var (length Δ))).
  set (v2 := d_neut a (d_var (S (length Δ)))).
  (* step 1 *)
  pose proof (h4_var_ext _ _ _ _ _ _ _ _ _ _ _ _ _ HA Hc Ha Hg HP (exp_eq_refl _ _ _ HAσ)) as H1.
  (* step 2 *)
  assert (HW1 : {{ Δ, A[σ] ⊢w Wk : Δ }}).
  { apply weakening_wk_only. eapply h4_ctx_ext. exact HAσ. }
  assert (HP2 : IP {{{ Δ, A[σ] }}} {{{ A[Wk][q σ] }}}).
  { eapply glu_univ_elem_typ_conv; [exact Hg | | eapply h4_Q2; eassumption].
    eapply glu_univ_elem_typ_mono; eassumption. }
  pose proof (h4_var_ext _ _ _ _ _ _ _ _ _ _ _ _ _ HAw H1 (h4_eval_wk _ _ v1 _ Ha) Hg HP2 (h4_Q2 _ _ _ _ _ Hσ HA)) as H2.
  (* step 3 *)
  set (ρ2 := extend_env (extend_env ρ v1) v2).
  assert (HR1 : IR v1 v1) by (eapply h4_realize_var; exact Hper).
  assert (HR2 : IR v2 v2) by (eapply h4_realize_var; exact Hper).
  pose proof (h4_eq_glue _ _ _ _ _ _ _ Hg HR1 HR2) as Heq.
  destruct (h4_E_wf _ _ _ HA) as (HA2 & HE1 & HE0).
  assert (Hqq : {{ Δ, A[σ], A[σ][Wk] ⊢s q (q σ) : Γ, A, A[Wk] }}) by (eapply h4_qq_typ; eassumption).
  assert (Hcmp : {{ Γ, A, A[Wk] ⊢ A[Wk][Wk] ≈ A[Wk∘Wk] : Type@i }}).
  { eapply h4_comp_eq; [eapply h4_Wk; exact HAw | eapply h4_Wk; exact HA | exact HA]. }
  assert (Hev : {{ ⟦ A[Wk][Wk] ⟧ ^ρ2 ↘ a }}) by (apply h4_eval_wk; apply h4_eval_wk; exact Ha).
  destruct (h4_lookup_glue _ _ _ _ 1 _ _ _ _ _ _ H2 ltac:(constructor; constructor) Hev Hg) as (HPl & HEl1).
  destruct (h4_lookup_glue _ _ _ _ 0 _ _ _ _ _ _ H2 ltac:(constructor) Hev Hg) as (_ & HEl0).
  assert (Ec : {{ Δ, A[σ], A[σ][Wk] ⊢ A[Wk][Wk][q (q σ)] ≈ A[Wk∘Wk][q (q σ)] : Type@i }}).
  { eapply h4_sub_cong_tm; eassumption. }
  assert (HP3 : eq_glu_typ_pred IP IEl v1 v2 {{{ Δ, A[σ], A[σ][Wk] }}} {{{ (Eq A[Wk∘Wk] #1 #0)[q (q σ)] }}}).
  { exists i, {{{ A[Wk∘Wk][q (q σ)] }}}, {{{ #1[q (q σ)] }}}, {{{ #0[q (q σ)] }}}.
    repeat split.
    - eapply h4_sub_typ; eassumption.
    - eapply wf_exp_sub; eassumption.
    - eapply wf_exp_sub; eassumption.
    - eapply wf_exp_eq_eq_sub; eassumption.
    - eapply glu_univ_elem_typ_conv; [exact Hg | exact HPl | exact Ec].
    - eapply glu_univ_elem_exp_conv_typ; [exact Hg | exact HEl1 | exact Ec].
    - eapply glu_univ_elem_exp_conv_typ; [exact Hg | exact HEl0 | exact Ec]. }
  assert (Hv1 : {{ ⟦ #1 ⟧ ^ρ2 ↘ ^v1 }}) by apply eval_exp_var.
  assert (Hv0 : {{ ⟦ #0 ⟧ ^ρ2 ↘ ^v2 }}) by apply eval_exp_var.
  pose proof (h4_var_ext _ _ _ _ _ _ _ _ _ _ _ _ _ (h4_Etyp _ _ _ HA) H2 
    (eval_exp_eq _ _ _ _ _ _ _ (h4_eval_wkwk _ _ _ _ _ Ha) Hv1 Hv0) Heq HP3 (h4_Q3 _ _ _ _ _ Hσ HA)) as H3.
  exact H3.
Qed.

(* ================= more syntactic lemmas ================= *)
Lemma h4_qqq_typ : forall Δ σ Γ A k,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@k }} ->
    {{ Δ, A[σ], A[σ][Wk], Eq A[σ][Wk∘Wk] #1 #0 ⊢s q (q (q σ)) : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros * Hσ HA.
  assert (HAσ : {{ Δ ⊢ A[σ] : Type@k }}) by (eapply h4_sub_typ; eassumption).
  assert (HY2 : {{ Δ, A[σ] ⊢ A[σ][Wk] : Type@k }}) by (eapply h4_wkA; exact HAσ).
  assert (Hc2 : {{ ⊢ Δ, A[σ], A[σ][Wk] }}) by (eapply h4_ctx_ext; exact HY2).
  assert (Hqq : {{ Δ, A[σ], A[σ][Wk] ⊢s q (q σ) : Γ, A, A[Wk] }}) by (eapply h4_qq_typ; eassumption).
  assert (HE : {{ Γ, A, A[Wk] ⊢ Eq A[Wk∘Wk] #1 #0 : Type@k }}) by (eapply h4_Etyp; exact HA).
  pose proof (h4_Q3 _ _ _ _ _ Hσ HA) as Q3.
  destruct (presup_exp_eq _ _ _ _ Q3) as (HY3 & _).
  assert (Hc3 : {{ ⊢ Δ, A[σ], A[σ][Wk], Eq A[σ][Wk∘Wk] #1 #0 }}) by (eapply h4_ctx_ext; exact HY3).
  assert (HWk : {{ Δ, A[σ], A[σ][Wk], Eq A[σ][Wk∘Wk] #1 #0 ⊢s Wk : Δ, A[σ], A[σ][Wk] }}) by (eapply wf_sub_weaken; exact Hc3).
  simpl. eapply wf_sub_extend; [eapply wf_sub_compose; eassumption | exact HE |].
  eapply exp_conv; [eapply wf_vlookup; [exact Hc3 | constructor] |].
  eapply wf_exp_eq_trans.
  - eapply h4_sub_cong_tm; [exact Q3 | exact HWk].
  - eapply h4_comp_eq; eassumption.
Qed.

Lemma h4_nat3 : forall Δ' τ Δ σ Γ A k y z,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@k }} -> {{ Δ' ⊢s τ : Δ, A[σ] }} ->
    {{ Δ' ⊢ y : A[Wk][q σ][τ] }} -> {{ Δ' ⊢ z : (Eq A[Wk∘Wk] #1 #0)[q (q σ)][τ,,y] }} ->
    {{ Δ' ⊢s (q (q (q σ)))∘(τ,,y,,z) ≈ ((q σ ∘ τ),,y),,z : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros * Hσ HA Hτ Hy Hz.
  assert (HAσ : {{ Δ ⊢ A[σ] : Type@k }}) by (eapply h4_sub_typ; eassumption).
  assert (HAw : {{ Γ, A ⊢ A[Wk] : Type@k }}) by (eapply h4_wkA; exact HA).
  assert (Hq : {{ Δ, A[σ] ⊢s q σ : Γ, A }}) by (eapply h4_qsub; eassumption).
  assert (Hqq : {{ Δ, A[σ], A[σ][Wk] ⊢s q (q σ) : Γ, A, A[Wk] }}) by (eapply h4_qq_typ; eassumption).
  assert (HE : {{ Γ, A, A[Wk] ⊢ Eq A[Wk∘Wk] #1 #0 : Type@k }}) by (eapply h4_Etyp; exact HA).
  assert (Q2 : {{ Δ, A[σ] ⊢ A[σ][Wk] ≈ A[Wk][q σ] : Type@k }}) by (eapply h4_Q2; eassumption).
  assert (HY2 : {{ Δ, A[σ] ⊢ A[σ][Wk] : Type@k }}) by (eapply h4_wkA; exact HAσ).
  assert (Hy' : {{ Δ' ⊢ y : A[σ][Wk][τ] }}).
  { eapply exp_conv; [exact Hy |]. apply wf_exp_eq_sym. eapply h4_sub_cong_tm; [exact Q2 | exact Hτ]. }
  assert (Hτy : {{ Δ' ⊢s τ,,y : Δ, A[σ], A[σ][Wk] }}) by (eapply wf_sub_extend; eassumption).
  assert (L2 : {{ Δ' ⊢s (q (q σ))∘(τ,,y) ≈ (q σ∘τ),,y : Γ, A, A[Wk] }}).
  { eapply h4_qext; eassumption. }
  assert (L3 : {{ Δ' ⊢s (q (q (q σ)))∘(τ,,y,,z) ≈ ((q (q σ))∘(τ,,y)),,z : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}).
  { eapply h4_qext; eassumption. }
  eapply wf_sub_eq_trans; [exact L3 |].
  eapply wf_sub_eq_extend_cong; [exact L2 | exact HE |].
  eapply exp_eq_conv; [apply exp_eq_refl; exact Hz |].
  eapply h4_comp_eq; [exact Hτy | exact Hqq | exact HE].
Qed.

Lemma h4_ext2_cong : forall Δ τ τ' Γ A k y y' z z',
    {{ Δ ⊢s τ ≈ τ' : Γ, A }} -> {{ Γ ⊢ A : Type@k }} ->
    {{ Δ ⊢ y ≈ y' : A[Wk][τ] }} -> {{ Δ ⊢ z ≈ z' : (Eq A[Wk∘Wk] #1 #0)[τ,,y] }} ->
    {{ Δ ⊢s τ,,y,,z ≈ τ',,y',,z' : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros * Hτ HA Hy Hz.
  assert (HAw : {{ Γ, A ⊢ A[Wk] : Type@k }}) by (eapply h4_wkA; exact HA).
  eapply wf_sub_eq_extend_cong; [eapply wf_sub_eq_extend_cong; eassumption | eapply h4_Etyp; exact HA | exact Hz].
Qed.

Lemma h4_idext : forall Δ σ Γ A k x y,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@k }} -> {{ Δ ⊢ x : A[σ] }} -> {{ Δ ⊢ y : A[σ] }} ->
    {{ Δ ⊢s Id,,x : Δ, A[σ] }} /\ {{ Δ ⊢ y : A[σ][Wk][Id,,x] }} /\ {{ Δ ⊢ x : A[σ][Id] }}.
Proof.
  intros * Hσ HA Hx Hy.
  destruct (presup_sub _ _ _ Hσ) as (HΔ & _).
  assert (HAσ : {{ Δ ⊢ A[σ] : Type@k }}) by (eapply h4_sub_typ; eassumption).
  assert (HI : {{ Δ ⊢s Id : Δ }}) by (apply wf_sub_id; exact HΔ).
  assert (Hx' : {{ Δ ⊢ x : A[σ][Id] }}) by (eapply exp_conv; [exact Hx | apply wf_exp_eq_sym; apply h4_sub_id_ty; exact HAσ]).
  repeat split.
  - eapply wf_sub_extend; eassumption.
  - eapply exp_conv; [exact Hy |]. apply wf_exp_eq_sym.
    eapply wf_exp_eq_trans; [eapply h4_E1; eassumption | apply h4_sub_id_ty; exact HAσ].
  - exact Hx'.
Qed.

Lemma h4_Ez : forall Δ σ Γ A k x y,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@k }} -> {{ Δ ⊢ x : A[σ] }} -> {{ Δ ⊢ y : A[σ] }} ->
    {{ Δ ⊢ (Eq A[Wk∘Wk] #1 #0)[q (q σ)][Id,,x,,y] ≈ Eq A[σ] x y : Type@k }}.
Proof.
  intros * Hσ HA Hx Hy.
  destruct (presup_sub _ _ _ Hσ) as (HΔ & _).
  assert (HAσ : {{ Δ ⊢ A[σ] : Type@k }}) by (eapply h4_sub_typ; eassumption).
  assert (HI : {{ Δ ⊢s Id : Δ }}) by (apply wf_sub_id; exact HΔ).
  destruct (h4_idext _ _ _ _ _ _ _ Hσ HA Hx Hy) as (Hs1 & Hy1 & Hx1).
  assert (HY2 : {{ Δ, A[σ] ⊢ A[σ][Wk] : Type@k }}) by (eapply h4_wkA; exact HAσ).
  assert (Hs2 : {{ Δ ⊢s Id,,x,,y : Δ, A[σ], A[σ][Wk] }}) by (eapply wf_sub_extend; eassumption).
  pose proof (h4_Q3 _ _ _ _ _ Hσ HA) as Q3.
  eapply wf_exp_eq_trans.
  - apply wf_exp_eq_sym. eapply h4_sub_cong_tm; [exact Q3 | exact Hs2].
  - eapply wf_exp_eq_trans.
    + assert (Hy2 : {{ Δ ⊢ y : A[σ][Id] }}) by (eapply exp_conv; [exact Hy | apply wf_exp_eq_sym; apply h4_sub_id_ty; exact HAσ]).
      eapply h4_E4; [exact HI | exact HAσ | exact Hx1 | exact Hy2].
    + eapply wf_exp_eq_eq_cong.
      * apply h4_sub_id_ty; exact HAσ.
      * apply exp_eq_refl; exact Hx1.
      * eapply exp_eq_conv; [apply exp_eq_refl; exact Hy | apply wf_exp_eq_sym; apply h4_sub_id_ty; exact HAσ].
Qed.

Lemma h4_eq_id : forall Δ A i x y,
    {{ Δ ⊢ A : Type@i }} -> {{ Δ ⊢ x : A }} -> {{ Δ ⊢ y : A }} ->
    {{ Δ ⊢ Eq A x y ≈ Eq A[Id] x y : Type@i }}.
Proof.
  intros * HA Hx Hy.
  assert (E : {{ Δ ⊢ A[Id] ≈ A : Type@i }}) by (apply h4_sub_id_ty; exact HA).
  eapply wf_exp_eq_eq_cong.
  - apply wf_exp_eq_sym; exact E.
  - apply exp_eq_refl; exact Hx.
  - apply exp_eq_refl; exact Hy.
Qed.

Lemma h4_T1 : forall Δ σ Γ A i B j x y z,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@i }} -> {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊢ B : Type@j }} ->
    {{ Δ ⊢ x : A[σ] }} -> {{ Δ ⊢ y : A[σ] }} -> {{ Δ ⊢ z : Eq A[σ] x y }} ->
    {{ Δ ⊢ B[q (q (q σ))][Id,,x,,y,,z] ≈ B[σ,,x,,y,,z] : Type@j }}.
Proof.
  intros * Hσ HA HB Hx Hy Hz.
  destruct (presup_sub _ _ _ Hσ) as (HΔ & _).
  assert (HAσ : {{ Δ ⊢ A[σ] : Type@i }}) by (eapply h4_sub_typ; eassumption).
  assert (HAw : {{ Γ, A ⊢ A[Wk] : Type@i }}) by (eapply h4_wkA; exact HA).
  assert (HE : {{ Γ, A, A[Wk] ⊢ Eq A[Wk∘Wk] #1 #0 : Type@i }}) by (eapply h4_Etyp; exact HA).
  assert (HI : {{ Δ ⊢s Id : Δ }}) by (apply wf_sub_id; exact HΔ).
  assert (Hq : {{ Δ, A[σ] ⊢s q σ : Γ, A }}) by (eapply h4_qsub; eassumption).
  assert (Hqq : {{ Δ, A[σ], A[σ][Wk] ⊢s q (q σ) : Γ, A, A[Wk] }}) by (eapply h4_qq_typ; eassumption).
  assert (Hqqq := h4_qqq_typ _ _ _ _ _ Hσ HA).
  destruct (h4_idext _ _ _ _ _ _ _ Hσ HA Hx Hy) as (Hs1 & Hy1 & Hx1).
  assert (HY2 : {{ Δ, A[σ] ⊢ A[σ][Wk] : Type@i }}) by (eapply h4_wkA; exact HAσ).
  assert (Hs2 : {{ Δ ⊢s Id,,x,,y : Δ, A[σ], A[σ][Wk] }}) by (eapply wf_sub_extend; eassumption).
  pose proof (h4_Q3 _ _ _ _ _ Hσ HA) as Q3.
  pose proof (h4_Q2 _ _ _ _ _ Hσ HA) as Q2.
  pose proof (h4_Ez _ _ _ _ _ _ _ Hσ HA Hx Hy) as Ez.
  assert (Ez'' : {{ Δ ⊢ (Eq A[σ][Wk∘Wk] #1 #0)[Id,,x,,y] ≈ Eq A[σ] x y : Type@i }}).
  { eapply wf_exp_eq_trans; [eapply h4_sub_cong_tm; [exact Q3 | exact Hs2] | exact Ez]. }
  assert (Hy' : {{ Δ ⊢ y : A[σ][Id] }}) by (eapply exp_conv; [exact Hy | apply wf_exp_eq_sym; apply h4_sub_id_ty; exact HAσ]).
  assert (Hθ : {{ Δ ⊢s Id,,x,,y,,z : Δ, A[σ], A[σ][Wk], Eq A[σ][Wk∘Wk] #1 #0 }}).
  { eapply (h4_ext3_typ Δ {{{ Id }}} Δ {{{ A[σ] }}} i x y z); try eassumption.
    - eapply exp_conv; [exact Hz | eapply h4_eq_id; eassumption]. }
  assert (Hy3 : {{ Δ ⊢ y : A[Wk][q σ][Id,,x] }}).
  { eapply exp_conv; [exact Hy1 |].
    eapply h4_sub_cong_tm; [exact Q2 | exact Hs1]. }
  assert (Hzθ : {{ Δ ⊢ z : (Eq A[Wk∘Wk] #1 #0)[q (q σ)][Id,,x,,y] }}).
  { eapply exp_conv; [exact Hz | apply wf_exp_eq_sym; exact Ez]. }
  assert (N3 := h4_nat3 _ _ _ _ _ _ _ _ _ Hσ HA Hs1 Hy3 Hzθ).
  assert (L1 : {{ Δ ⊢s (q σ)∘(Id,,x) ≈ (σ∘Id),,x : Γ, A }}) by (eapply h4_qext; eassumption).
  assert (Es : {{ Δ ⊢s (q σ)∘(Id,,x) ≈ σ,,x : Γ, A }}).
  { eapply wf_sub_eq_trans; [exact L1 |].
    eapply wf_sub_eq_extend_cong; [apply wf_sub_eq_id_compose_left; exact Hσ | exact HA |].
    eapply exp_eq_conv; [apply exp_eq_refl; exact Hx1 |].
    eapply h4_comp_eq; [exact HI | exact Hσ | exact HA]. }
  assert (L2 : {{ Δ ⊢s (q (q σ))∘(Id,,x,,y) ≈ (q σ∘(Id,,x)),,y : Γ, A, A[Wk] }}) by (eapply h4_qext; eassumption).
  assert (Hy4 : {{ Δ ⊢ y : A[Wk][q σ∘(Id,,x)] }}).
  { eapply exp_conv; [exact Hy3 |]. eapply h4_comp_eq; [exact Hs1 | exact Hq | exact HAw]. }
  assert (Hz4 : {{ Δ ⊢ z : (Eq A[Wk∘Wk] #1 #0)[(q σ∘(Id,,x)),,y] }}).
  { eapply exp_conv; [exact Hzθ |].
    eapply wf_exp_eq_trans; [eapply h4_comp_eq; [exact Hs2 | exact Hqq | exact HE] |].
    eapply h4_sub_cong_ty; [exact L2 | exact HE]. }
  eapply wf_exp_eq_trans.
  - eapply h4_comp_eq; [exact Hθ | exact Hqqq | exact HB].
  - eapply h4_sub_cong_ty; [| exact HB].
    eapply wf_sub_eq_trans; [exact N3 |].
    eapply h4_ext2_cong; [exact Es | exact HA | apply exp_eq_refl; exact Hy4 | apply exp_eq_refl; exact Hz4].
Qed.

Lemma h4_S4 : forall Γ A i M1 M2 N,
    {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ M1 : A }} -> {{ Γ ⊢ M2 : A }} -> {{ Γ ⊢ N : Eq A M1 M2 }} ->
    {{ Γ ⊢s Id,,M1 : Γ, A }} /\ {{ Γ ⊢ M2 : A[Wk][Id,,M1] }} /\
    {{ Γ ⊢s Id,,M1,,M2 : Γ, A, A[Wk] }} /\
    {{ Γ ⊢ N : (Eq A[Wk∘Wk] #1 #0)[Id,,M1,,M2] }} /\
    {{ Γ ⊢s Id,,M1,,M2,,N : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }} /\
    {{ Γ ⊢ A[Wk][Id,,M1] ≈ A : Type@i }} /\
    {{ Γ ⊢ (Eq A[Wk∘Wk] #1 #0)[Id,,M1,,M2] ≈ Eq A M1 M2 : Type@i }}.
Proof.
  intros * HA HM1 HM2 HN.
  destruct (presup_exp _ _ _ HM1) as (HΓ & _).
  assert (HI : {{ Γ ⊢s Id : Γ }}) by (apply wf_sub_id; exact HΓ).
  assert (EId : {{ Γ ⊢ A[Id] ≈ A : Type@i }}) by (apply h4_sub_id_ty; exact HA).
  assert (HM1' : {{ Γ ⊢ M1 : A[Id] }}) by (eapply exp_conv; [exact HM1 | apply wf_exp_eq_sym; exact EId]).
  assert (HM2' : {{ Γ ⊢ M2 : A[Id] }}) by (eapply exp_conv; [exact HM2 | apply wf_exp_eq_sym; exact EId]).
  assert (HS1 : {{ Γ ⊢s Id,,M1 : Γ, A }}) by (eapply wf_sub_extend; eassumption).
  assert (E1 : {{ Γ ⊢ A[Wk][Id,,M1] ≈ A : Type@i }}).
  { eapply wf_exp_eq_trans; [eapply h4_E1; eassumption | exact EId]. }
  assert (HM2'' : {{ Γ ⊢ M2 : A[Wk][Id,,M1] }}) by (eapply exp_conv; [exact HM2 | apply wf_exp_eq_sym; exact E1]).
  assert (HAw : {{ Γ, A ⊢ A[Wk] : Type@i }}) by (eapply h4_wkA; exact HA).
  assert (HS2 : {{ Γ ⊢s Id,,M1,,M2 : Γ, A, A[Wk] }}) by (eapply wf_sub_extend; eassumption).
  assert (EN : {{ Γ ⊢ (Eq A[Wk∘Wk] #1 #0)[Id,,M1,,M2] ≈ Eq A M1 M2 : Type@i }}).
  { eapply wf_exp_eq_trans; [eapply h4_E4; eassumption |].
    apply wf_exp_eq_sym. eapply h4_eq_id; eassumption. }
  assert (HN' : {{ Γ ⊢ N : (Eq A[Wk∘Wk] #1 #0)[Id,,M1,,M2] }}) by (eapply exp_conv; [exact HN | apply wf_exp_eq_sym; exact EN]).
  repeat split; try assumption.
  eapply wf_sub_extend; [exact HS2 | eapply h4_Etyp; exact HA | exact HN'].
Qed.

Lemma h4_E5 : forall Δ σ Γ A i M1 M2 N B j,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ M1 : A }} -> {{ Γ ⊢ M2 : A }} -> {{ Γ ⊢ N : Eq A M1 M2 }} ->
    {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊢ B : Type@j }} ->
    {{ Δ ⊢ B[Id,,M1,,M2,,N][σ] ≈ B[σ,,M1[σ],,M2[σ],,N[σ]] : Type@j }}.
Proof.
  intros * Hσ HA HM1 HM2 HN HB.
  destruct (h4_S4 _ _ _ _ _ _ HA HM1 HM2 HN) as (HS1 & HM2'' & HS2 & HN' & HS3 & E1 & EN).
  destruct (presup_sub _ _ _ Hσ) as (HΔ & HΓ).
  assert (HI : {{ Γ ⊢s Id : Γ }}) by (apply wf_sub_id; exact HΓ).
  assert (EId : {{ Γ ⊢ A[Id] ≈ A : Type@i }}) by (apply h4_sub_id_ty; exact HA).
  assert (HM1' : {{ Γ ⊢ M1 : A[Id] }}) by (eapply exp_conv; [exact HM1 | apply wf_exp_eq_sym; exact EId]).
  assert (HAw : {{ Γ, A ⊢ A[Wk] : Type@i }}) by (eapply h4_wkA; exact HA).
  assert (HE : {{ Γ, A, A[Wk] ⊢ Eq A[Wk∘Wk] #1 #0 : Type@i }}) by (eapply h4_Etyp; exact HA).
  assert (HM1σ : {{ Δ ⊢ M1[σ] : A[σ] }}) by (eapply wf_exp_sub; eassumption).
  assert (HM2σ : {{ Δ ⊢ M2[σ] : A[σ] }}) by (eapply wf_exp_sub; eassumption).
  assert (HNσ : {{ Δ ⊢ N[σ] : (Eq A M1 M2)[σ] }}) by (eapply wf_exp_sub; eassumption).
  (* C1 *)
  assert (C1 : {{ Δ ⊢s (Id,,M1)∘σ ≈ (Id∘σ),,M1[σ] : Γ, A }}).
  { eapply wf_sub_eq_extend_compose; [exact HI | exact HA | exact HM1' | exact Hσ]. }
  assert (Eidσ : {{ Δ ⊢s Id∘σ ≈ σ : Γ }}) by (apply wf_sub_eq_id_compose_right; exact Hσ).
  assert (C1' : {{ Δ ⊢s (Id,,M1)∘σ ≈ σ,,M1[σ] : Γ, A }}).
  { eapply wf_sub_eq_trans; [exact C1 |].
    eapply wf_sub_eq_extend_cong; [exact Eidσ | exact HA |].
    eapply exp_eq_conv; [apply exp_eq_refl; exact HM1σ |].
    apply wf_exp_eq_sym. eapply h4_sub_cong_ty; eassumption. }
  (* C2 *)
  assert (C2 : {{ Δ ⊢s (Id,,M1,,M2)∘σ ≈ ((Id,,M1)∘σ),,M2[σ] : Γ, A, A[Wk] }}).
  { eapply wf_sub_eq_extend_compose; [exact HS1 | exact HAw | exact HM2'' | exact Hσ]. }
  assert (Ey : {{ Δ ⊢ A[Wk][(Id,,M1)∘σ] ≈ A[σ] : Type@i }}).
  { eapply wf_exp_eq_trans.
    - apply wf_exp_eq_sym. eapply h4_comp_eq; [exact Hσ | exact HS1 | exact HAw].
    - eapply h4_sub_cong_tm; [exact E1 | exact Hσ]. }
  assert (C2' : {{ Δ ⊢s (Id,,M1,,M2)∘σ ≈ σ,,M1[σ],,M2[σ] : Γ, A, A[Wk] }}).
  { eapply wf_sub_eq_trans; [exact C2 |].
    eapply wf_sub_eq_extend_cong; [exact C1' | exact HAw |].
    eapply exp_eq_conv; [apply exp_eq_refl; exact HM2σ |].
    apply wf_exp_eq_sym. exact Ey. }
  assert (C3 : {{ Δ ⊢s (Id,,M1,,M2,,N)∘σ ≈ ((Id,,M1,,M2)∘σ),,N[σ] : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}).
  { eapply wf_sub_eq_extend_compose; [exact HS2 | eapply h4_Etyp; exact HA | exact HN' | exact Hσ]. }
  assert (HSσ : {{ Δ ⊢s (Id,,M1,,M2,,N)∘σ ≈ σ,,M1[σ],,M2[σ],,N[σ] : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}).
  { eapply wf_sub_eq_trans; [exact C3 |].
    eapply wf_sub_eq_extend_cong; [exact C2' | exact HE |].
    eapply exp_eq_conv; [apply exp_eq_refl; exact HNσ |].
    eapply wf_exp_eq_trans; [apply wf_exp_eq_sym; eapply h4_sub_cong_tm; [exact EN | exact Hσ] |].
    eapply h4_comp_eq; [exact Hσ | exact HS2 | exact HE]. }
  eapply wf_exp_eq_trans.
  - eapply h4_comp_eq; [exact Hσ | exact HS3 | exact HB].
  - eapply h4_sub_cong_ty; [exact HSσ | exact HB].
Qed.

Lemma h4_EId : forall Γ A i,
    {{ Γ ⊢ A : Type@i }} ->
    {{ Γ, A ⊢ (Eq A[Wk∘Wk] #1 #0)[Id,,#0] ≈ Eq A[Wk] #0 #0 : Type@i }}.
Proof.
  intros * HA.
  assert (HAw : {{ Γ, A ⊢ A[Wk] : Type@i }}) by (eapply h4_wkA; exact HA).
  assert (Hv : {{ Γ, A ⊢ #0 : A[Wk] }}) by (eapply h4_v0; exact HA).
  assert (HI : {{ Γ, A ⊢s Id : Γ, A }}) by (apply wf_sub_id; eapply h4_ctx_ext; exact HA).
  assert (EId : {{ Γ, A ⊢ A[Wk][Id] ≈ A[Wk] : Type@i }}) by (apply h4_sub_id_ty; exact HAw).
  assert (Hv' : {{ Γ, A ⊢ #0 : A[Wk][Id] }}) by (eapply exp_conv; [exact Hv | apply wf_exp_eq_sym; exact EId]).
  eapply wf_exp_eq_trans.
  - eapply h4_E4g; eassumption.
  - eapply wf_exp_eq_eq_cong.
    + exact EId.
    + eapply exp_eq_conv; [eapply wf_exp_eq_sub_id; exact Hv | apply wf_exp_eq_sym; exact EId].
    + eapply exp_eq_conv; [apply exp_eq_refl; exact Hv | apply wf_exp_eq_sym; exact EId].
Qed.

Lemma h4_Th_typ : forall Γ A i,
    {{ Γ ⊢ A : Type@i }} ->
    {{ Γ, A ⊢ refl A[Wk] #0 : (Eq A[Wk∘Wk] #1 #0)[Id,,#0] }} /\
    {{ Γ, A ⊢s Id,,#0,,refl A[Wk] #0 : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros * HA.
  assert (HAw : {{ Γ, A ⊢ A[Wk] : Type@i }}) by (eapply h4_wkA; exact HA).
  assert (Hv : {{ Γ, A ⊢ #0 : A[Wk] }}) by (eapply h4_v0; exact HA).
  assert (HI : {{ Γ, A ⊢s Id : Γ, A }}) by (apply wf_sub_id; eapply h4_ctx_ext; exact HA).
  assert (EId : {{ Γ, A ⊢ A[Wk][Id] ≈ A[Wk] : Type@i }}) by (apply h4_sub_id_ty; exact HAw).
  assert (Hv' : {{ Γ, A ⊢ #0 : A[Wk][Id] }}) by (eapply exp_conv; [exact Hv | apply wf_exp_eq_sym; exact EId]).
  assert (Hz : {{ Γ, A ⊢ refl A[Wk] #0 : (Eq A[Wk∘Wk] #1 #0)[Id,,#0] }}).
  { eapply exp_conv; [eapply wf_refl; eassumption | apply wf_exp_eq_sym; eapply h4_EId; exact HA]. }
  split; [exact Hz |].
  eapply h4_ext2_typ; eassumption.
Qed.

Lemma h4_E7a : forall Δ σ Γ A i B j,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@i }} -> {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊢ B : Type@j }} ->
    {{ Δ, A[σ] ⊢ B[q (q (q σ))][Id,,#0,,refl A[σ][Wk] #0] ≈ B[(q σ),,#0,,refl A[σ][Wk] #0] : Type@j }}.
Proof.
  intros * Hσ HA HB.
  assert (HAσ : {{ Δ ⊢ A[σ] : Type@i }}) by (eapply h4_sub_typ; eassumption).
  assert (Hc1 : {{ ⊢ Δ, A[σ] }}) by (eapply h4_ctx_ext; exact HAσ).
  assert (HAw : {{ Γ, A ⊢ A[Wk] : Type@i }}) by (eapply h4_wkA; exact HA).
  assert (HE : {{ Γ, A, A[Wk] ⊢ Eq A[Wk∘Wk] #1 #0 : Type@i }}) by (eapply h4_Etyp; exact HA).
  assert (HI : {{ Δ, A[σ] ⊢s Id : Δ, A[σ] }}) by (apply wf_sub_id; exact Hc1).
  assert (Hq : {{ Δ, A[σ] ⊢s q σ : Γ, A }}) by (eapply h4_qsub; eassumption).
  assert (Hqq : {{ Δ, A[σ], A[σ][Wk] ⊢s q (q σ) : Γ, A, A[Wk] }}) by (eapply h4_qq_typ; eassumption).
  pose proof (h4_qqq_typ _ _ _ _ _ Hσ HA) as Hqqq.
  destruct (h4_Th_typ _ _ _ HAσ) as (Hz0 & Hθ').
  pose proof (h4_Q2 _ _ _ _ _ Hσ HA) as Q2.
  pose proof (h4_Q3 _ _ _ _ _ Hσ HA) as Q3.
  assert (HY2 : {{ Δ, A[σ] ⊢ A[σ][Wk] : Type@i }}) by (eapply h4_wkA; exact HAσ).
  assert (Hv : {{ Δ, A[σ] ⊢ #0 : A[σ][Wk] }}) by (eapply h4_v0; exact HAσ).
  assert (EId : {{ Δ, A[σ] ⊢ A[Wk][q σ][Id] ≈ A[Wk][q σ] : Type@i }}).
  { apply h4_sub_id_ty. eapply h4_sub_typ; [exact Hq | exact HAw]. }
  assert (Hy : {{ Δ, A[σ] ⊢ #0 : A[Wk][q σ][Id] }}).
  { eapply exp_conv; [exact Hv |]. eapply wf_exp_eq_trans; [exact Q2 | apply wf_exp_eq_sym; exact EId]. }
  assert (Hs2 : {{ Δ, A[σ] ⊢s Id,,#0 : Δ, A[σ], A[σ][Wk] }}).
  { eapply wf_sub_extend; [exact HI | exact HY2 |].
    eapply exp_conv; [exact Hv | apply wf_exp_eq_sym; apply h4_sub_id_ty; exact HY2]. }
  assert (Hz : {{ Δ, A[σ] ⊢ refl A[σ][Wk] #0 : (Eq A[Wk∘Wk] #1 #0)[q (q σ)][Id,,#0] }}).
  { eapply exp_conv; [exact Hz0 |].
    eapply h4_sub_cong_tm; [exact Q3 | exact Hs2]. }
  assert (HIs : {{ Δ, A[σ] ⊢s Id : Δ, A[σ] }}) by exact HI.
  assert (Hy4 : {{ Δ, A[σ] ⊢ #0 : A[Wk][q σ∘Id] }}).
  { eapply exp_conv; [exact Hy |]. eapply h4_comp_eq; [exact HI | exact Hq | exact HAw]. }
  assert (L2 : {{ Δ, A[σ] ⊢s (q (q σ))∘(Id,,#0) ≈ (q σ∘Id),,#0 : Γ, A, A[Wk] }}) by (eapply h4_qext; eassumption).
  assert (Hs2' : {{ Δ, A[σ] ⊢s Id,,#0 : Δ, A[σ], A[σ][Wk] }}) by exact Hs2.
  assert (Hz4 : {{ Δ, A[σ] ⊢ refl A[σ][Wk] #0 : (Eq A[Wk∘Wk] #1 #0)[(q σ∘Id),,#0] }}).
  { eapply exp_conv; [exact Hz |].
    eapply wf_exp_eq_trans; [eapply h4_comp_eq; [exact Hs2 | exact Hqq | exact HE] |].
    eapply h4_sub_cong_ty; [exact L2 | exact HE]. }
  pose proof (h4_nat3 _ _ _ _ _ _ _ _ _ Hσ HA HI Hy Hz) as N3.
  eapply wf_exp_eq_trans.
  - eapply h4_comp_eq; [exact Hθ' | exact Hqqq | exact HB].
  - eapply h4_sub_cong_ty; [| exact HB].
    eapply wf_sub_eq_trans; [exact N3 |].
    (* (q σ∘Id),,#0,,refl.. ≈ q σ,,#0,,refl.. *)
    eapply h4_ext2_cong.
    + eapply wf_sub_eq_id_compose_left; exact Hq.
    + exact HA.
    + apply exp_eq_refl. exact Hy4.
    + apply exp_eq_refl. exact Hz4.
Qed.

Lemma h4_E7b : forall Δ σ Γ A i B j,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@i }} -> {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊢ B : Type@j }} ->
    {{ Δ, A[σ] ⊢ B[Id,,#0,,refl A[Wk] #0][q σ] ≈ B[(q σ),,#0,,refl A[σ][Wk] #0] : Type@j }}.
Proof.
  intros * Hσ HA HB.
  assert (HAσ : {{ Δ ⊢ A[σ] : Type@i }}) by (eapply h4_sub_typ; eassumption).
  assert (Hc1 : {{ ⊢ Δ, A[σ] }}) by (eapply h4_ctx_ext; exact HAσ).
  assert (HΓ1 : {{ ⊢ Γ, A }}) by (eapply h4_ctx_ext; exact HA).
  assert (HAw : {{ Γ, A ⊢ A[Wk] : Type@i }}) by (eapply h4_wkA; exact HA).
  assert (HE : {{ Γ, A, A[Wk] ⊢ Eq A[Wk∘Wk] #1 #0 : Type@i }}) by (eapply h4_Etyp; exact HA).
  assert (HWk1 : {{ Δ, A[σ] ⊢s Wk : Δ }}) by (eapply wf_sub_weaken; exact Hc1).
  assert (Hq : {{ Δ, A[σ] ⊢s q σ : Γ, A }}) by (eapply h4_qsub; eassumption).
  assert (HσW : {{ Δ, A[σ] ⊢s σ∘Wk : Γ }}) by (eapply wf_sub_compose; eassumption).
  assert (Hvq : {{ Δ, A[σ] ⊢ #0 : A[σ∘Wk] }}) by (eapply h4_v0q; eassumption).
  destruct (h4_Th_typ _ _ _ HA) as (Hz & Hθ).
  pose proof (h4_Q2 _ _ _ _ _ Hσ HA) as Q2.
  assert (HI : {{ Γ, A ⊢s Id : Γ, A }}) by (apply wf_sub_id; exact HΓ1).
  assert (Hv : {{ Γ, A ⊢ #0 : A[Wk] }}) by (eapply h4_v0; exact HA).
  assert (EIdA : {{ Γ, A ⊢ A[Wk][Id] ≈ A[Wk] : Type@i }}) by (apply h4_sub_id_ty; exact HAw).
  assert (Hv' : {{ Γ, A ⊢ #0 : A[Wk][Id] }}) by (eapply exp_conv; [exact Hv | apply wf_exp_eq_sym; exact EIdA]).
  assert (Hθ1 : {{ Γ, A ⊢s Id,,#0 : Γ, A, A[Wk] }}) by (eapply wf_sub_extend; eassumption).
  assert (EId := h4_EId _ _ _ HA).
  assert (Hcw : {{ Δ, A[σ] ⊢ A[σ∘Wk] ≈ A[Wk][Id∘q σ] : Type@i }}).
  { eapply wf_exp_eq_trans; [apply wf_exp_eq_sym; eapply h4_comp_eq; [exact HWk1 | exact Hσ | exact HA] |].
    eapply wf_exp_eq_trans; [exact Q2 |].
    apply wf_exp_eq_sym. eapply h4_sub_cong_ty; [apply wf_sub_eq_id_compose_right; exact Hq | exact HAw]. }
  assert (H0Q : {{ Δ, A[σ] ⊢ #0[q σ] ≈ #0 : A[Wk][Id∘q σ] }}).
  { eapply exp_eq_conv; [| exact Hcw].
    simpl. eapply wf_exp_eq_var_0_sub; [exact HσW | exact HA | exact Hvq]. }
  assert (Hcw2 : {{ Δ, A[σ] ⊢ A[Wk][Id∘q σ] ≈ A[Wk][q σ] : Type@i }}).
  { eapply h4_sub_cong_ty; [apply wf_sub_eq_id_compose_right; exact Hq | exact HAw]. }
  assert (H0Q' : {{ Δ, A[σ] ⊢ #0[q σ] ≈ #0 : A[Wk][q σ] }}) by (eapply exp_eq_conv; [exact H0Q | exact Hcw2]).
  assert (Ca : {{ Δ, A[σ] ⊢s (Id,,#0,,refl A[Wk] #0)∘(q σ) ≈ ((Id,,#0)∘(q σ)),,(refl A[Wk] #0)[q σ] : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}).
  { eapply wf_sub_eq_extend_compose; [exact Hθ1 | exact HE | exact Hz | exact Hq]. }
  assert (Cb : {{ Δ, A[σ] ⊢s (Id,,#0)∘(q σ) ≈ (Id∘(q σ)),,#0[q σ] : Γ, A, A[Wk] }}).
  { eapply wf_sub_eq_extend_compose; [exact HI | exact HAw | exact Hv' | exact Hq]. }
  assert (Cc : {{ Δ, A[σ] ⊢s (Id∘(q σ)),,#0[q σ] ≈ (q σ),,#0 : Γ, A, A[Wk] }}).
  { eapply wf_sub_eq_extend_cong; [apply wf_sub_eq_id_compose_right; exact Hq | exact HAw | exact H0Q]. }
  (* Z[Q] ≈ z0 *)
  assert (HAwq : {{ Δ, A[σ] ⊢ A[Wk][q σ] : Type@i }}) by (eapply h4_sub_typ; [exact Hq | exact HAw]).
  assert (Zr : {{ Δ, A[σ] ⊢ (refl A[Wk] #0)[q σ] ≈ refl A[Wk][q σ] #0[q σ] : (Eq A[Wk] #0 #0)[q σ] }}).
  { eapply wf_exp_eq_refl_sub; eassumption. }
  assert (Zc : {{ Δ, A[σ] ⊢ refl A[Wk][q σ] #0[q σ] ≈ refl A[σ][Wk] #0 : Eq A[Wk][q σ] #0[q σ] #0[q σ] }}).
  { eapply wf_exp_eq_refl_cong; [apply wf_exp_eq_sym; exact Q2 | exact H0Q']. }
  assert (T21 : {{ Δ, A[σ] ⊢ Eq A[Wk][q σ] #0[q σ] #0[q σ] ≈ (Eq A[Wk] #0 #0)[q σ] : Type@i }}).
  { apply wf_exp_eq_sym. eapply wf_exp_eq_eq_sub; eassumption. }
  assert (convE : {{ Δ, A[σ] ⊢ (Eq A[Wk] #0 #0)[q σ] ≈ (Eq A[Wk∘Wk] #1 #0)[(Id,,#0)∘(q σ)] : Type@i }}).
  { eapply wf_exp_eq_trans; [apply wf_exp_eq_sym; eapply h4_sub_cong_tm; [exact EId | exact Hq] |].
    eapply h4_comp_eq; [exact Hq | exact Hθ1 | exact HE]. }
  assert (Cd : {{ Δ, A[σ] ⊢ (refl A[Wk] #0)[q σ] ≈ refl A[σ][Wk] #0 : (Eq A[Wk∘Wk] #1 #0)[(Id,,#0)∘(q σ)] }}).
  { eapply exp_eq_conv; [| exact convE].
    eapply wf_exp_eq_trans; [exact Zr |].
    eapply exp_eq_conv; [exact Zc | exact T21]. }
  assert (Cd' : {{ Δ, A[σ] ⊢ (refl A[Wk] #0)[q σ] ≈ refl A[σ][Wk] #0 : (Eq A[Wk∘Wk] #1 #0)[(Id,,#0)∘(q σ)] }}) by exact Cd.
  assert (Hς : {{ Δ, A[σ] ⊢s (Id,,#0,,refl A[Wk] #0)∘(q σ) ≈ (q σ),,#0,,refl A[σ][Wk] #0 : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}).
  { eapply wf_sub_eq_trans; [exact Ca |].
    eapply wf_sub_eq_extend_cong; [eapply wf_sub_eq_trans; [exact Cb | exact Cc] | exact HE | exact Cd']. }
  eapply wf_exp_eq_trans.
  - eapply h4_comp_eq; [exact Hq | exact Hθ | exact HB].
  - eapply h4_sub_cong_ty; [exact Hς | exact HB].
Qed.

Lemma h4_E7 : forall Δ σ Γ A i B j,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@i }} -> {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊢ B : Type@j }} ->
    {{ Δ, A[σ] ⊢ B[Id,,#0,,refl A[Wk] #0][q σ] ≈ B[q (q (q σ))][Id,,#0,,refl A[σ][Wk] #0] : Type@j }}.
Proof.
  intros. eapply wf_exp_eq_trans; [eapply h4_E7b; eassumption |].
  apply wf_exp_eq_sym. eapply h4_E7a; eassumption.
Qed.

Lemma h4_SL_neut : forall Δ σ Γ A i B j BR M1 M2 N A' M1' M2' N' B' BR',
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ M1 : A }} -> {{ Γ ⊢ M2 : A }} -> {{ Γ ⊢ N : Eq A M1 M2 }} ->
    {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊢ B : Type@j }} ->
    {{ Γ, A ⊢ BR : B[Id,,#0,,refl A[Wk] #0] }} ->
    {{ Δ ⊢ A[σ] ≈ A' : Type@i }} -> {{ Δ ⊢ M1[σ] ≈ M1' : A[σ] }} -> {{ Δ ⊢ M2[σ] ≈ M2' : A[σ] }} ->
    {{ Δ ⊢ N[σ] ≈ N' : (Eq A M1 M2)[σ] }} ->
    {{ Δ, A[σ], A[σ][Wk], Eq A[σ][Wk∘Wk] #1 #0 ⊢ B[q (q (q σ))] ≈ B' : Type@j }} ->
    {{ Δ, A[σ] ⊢ BR[q σ] ≈ BR' : B[Id,,#0,,refl A[Wk] #0][q σ] }} ->
    {{ Δ ⊢ (eqrec N as Eq A M1 M2 return B | refl -> BR end)[σ]
         ≈ eqrec N' as Eq A' M1' M2' return B' | refl -> BR' end : B[Id,,M1,,M2,,N][σ] }}.
Proof.
  intros * Hσ HA HM1 HM2 HN HB HBR Ea Em1 Em2 En Eb Ebr.
  assert (HAσ : {{ Δ ⊢ A[σ] : Type@i }}) by (eapply h4_sub_typ; eassumption).
  assert (HM1σ : {{ Δ ⊢ M1[σ] : A[σ] }}) by (eapply wf_exp_sub; eassumption).
  assert (HM2σ : {{ Δ ⊢ M2[σ] : A[σ] }}) by (eapply wf_exp_sub; eassumption).
  assert (HNσ : {{ Δ ⊢ N[σ] : (Eq A M1 M2)[σ] }}) by (eapply wf_exp_sub; eassumption).
  assert (EqS : {{ Δ ⊢ (Eq A M1 M2)[σ] ≈ Eq A[σ] M1[σ] M2[σ] : Type@i }}) by (eapply wf_exp_eq_eq_sub; eassumption).
  assert (HNσ' : {{ Δ ⊢ N[σ] : Eq A[σ] M1[σ] M2[σ] }}) by (eapply exp_conv; [exact HNσ | exact EqS]).
  assert (En' : {{ Δ ⊢ N[σ] ≈ N' : Eq A[σ] M1[σ] M2[σ] }}) by (eapply exp_eq_conv; [exact En | exact EqS]).
  assert (Ebr' : {{ Δ, A[σ] ⊢ BR[q σ] ≈ BR' : B[q (q (q σ))][Id,,#0,,refl A[σ][Wk] #0] }}).
  { eapply exp_eq_conv; [exact Ebr | eapply h4_E7; eassumption]. }
  assert (S1 : {{ Δ ⊢ (eqrec N as Eq A M1 M2 return B | refl -> BR end)[σ]
        ≈ eqrec N[σ] as Eq A[σ] M1[σ] M2[σ] return B[q (q (q σ))] | refl -> BR[q σ] end
        : B[σ,,M1[σ],,M2[σ],,N[σ]] }}).
  { eapply wf_exp_eq_eqrec_sub; eassumption. }
  assert (S2 : {{ Δ ⊢ eqrec N[σ] as Eq A[σ] M1[σ] M2[σ] return B[q (q (q σ))] | refl -> BR[q σ] end
        ≈ eqrec N' as Eq A' M1' M2' return B' | refl -> BR' end
        : B[q (q (q σ))][Id,,M1[σ],,M2[σ],,N[σ]] }}).
  { eapply wf_exp_eq_eqrec_cong; eassumption. }
  assert (T1 : {{ Δ ⊢ B[q (q (q σ))][Id,,M1[σ],,M2[σ],,N[σ]] ≈ B[σ,,M1[σ],,M2[σ],,N[σ]] : Type@j }}).
  { eapply h4_T1; eassumption. }
  eapply exp_eq_conv.
  - eapply wf_exp_eq_trans; [exact S1 |].
    eapply exp_eq_conv; [exact S2 | exact T1].
  - apply wf_exp_eq_sym. eapply h4_E5; eassumption.
Qed.

Lemma h4_SL_refl : forall Δ σ Γ A i B j BR M1 M2 N N',
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ M1 : A }} -> {{ Γ ⊢ M2 : A }} -> {{ Γ ⊢ N : Eq A M1 M2 }} ->
    {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊢ B : Type@j }} ->
    {{ Γ, A ⊢ BR : B[Id,,#0,,refl A[Wk] #0] }} ->
    {{ Δ ⊢ N' : A[σ] }} -> {{ Δ ⊢ M1[σ] ≈ N' : A[σ] }} -> {{ Δ ⊢ M2[σ] ≈ N' : A[σ] }} ->
    {{ Δ ⊢ N[σ] ≈ refl A[σ] N' : Eq A[σ] M1[σ] M2[σ] }} ->
    {{ Δ ⊢ (eqrec N as Eq A M1 M2 return B | refl -> BR end)[σ] ≈ BR[q σ][Id,,N'] : B[σ,,M1[σ],,M2[σ],,N[σ]] }}.
Proof.
  intros * Hσ HA HM1 HM2 HN HB HBR HN' Em1 Em2 Hn.
  assert (HAσ : {{ Δ ⊢ A[σ] : Type@i }}) by (eapply h4_sub_typ; eassumption).
  assert (HM1σ : {{ Δ ⊢ M1[σ] : A[σ] }}) by (eapply wf_exp_sub; eassumption).
  assert (HM2σ : {{ Δ ⊢ M2[σ] : A[σ] }}) by (eapply wf_exp_sub; eassumption).
  assert (Hq : {{ Δ, A[σ] ⊢s q σ : Γ, A }}) by (eapply h4_qsub; eassumption).
  pose proof (h4_qqq_typ _ _ _ _ _ Hσ HA) as Hqqq.
  assert (HBq : {{ Δ, A[σ], A[σ][Wk], Eq A[σ][Wk∘Wk] #1 #0 ⊢ B[q (q (q σ))] : Type@j }}) by (eapply h4_sub_typ; eassumption).
  assert (HBRq : {{ Δ, A[σ] ⊢ BR[q σ] : B[q (q (q σ))][Id,,#0,,refl A[σ][Wk] #0] }}).
  { eapply exp_conv; [eapply wf_exp_sub; eassumption | eapply h4_E7; eassumption]. }
  assert (HNσ' : {{ Δ ⊢ N[σ] : Eq A[σ] M1[σ] M2[σ] }}).
  { destruct (presup_exp_eq _ _ _ _ Hn) as (H & _). exact H. }
  assert (S1 : {{ Δ ⊢ (eqrec N as Eq A M1 M2 return B | refl -> BR end)[σ]
        ≈ eqrec N[σ] as Eq A[σ] M1[σ] M2[σ] return B[q (q (q σ))] | refl -> BR[q σ] end
        : B[σ,,M1[σ],,M2[σ],,N[σ]] }}).
  { eapply wf_exp_eq_eqrec_sub; eassumption. }
  assert (S2 : {{ Δ ⊢ eqrec N[σ] as Eq A[σ] M1[σ] M2[σ] return B[q (q (q σ))] | refl -> BR[q σ] end
        ≈ eqrec (refl A[σ] N') as Eq A[σ] N' N' return B[q (q (q σ))] | refl -> BR[q σ] end
        : B[q (q (q σ))][Id,,M1[σ],,M2[σ],,N[σ]] }}).
  { eapply wf_exp_eq_eqrec_cong; try eassumption.
    - apply exp_eq_refl; exact HAσ.
    - apply exp_eq_refl; exact HBq.
    - apply exp_eq_refl; exact HBRq. }
  assert (HNr : {{ Δ ⊢ refl A[σ] N' : Eq A[σ] N' N' }}) by (eapply wf_refl; eassumption).
  assert (S3 : {{ Δ ⊢ eqrec (refl A[σ] N') as Eq A[σ] N' N' return B[q (q (q σ))] | refl -> BR[q σ] end
        ≈ BR[q σ][Id,,N'] : B[q (q (q σ))][Id,,N',,N',,refl A[σ] N'] }}).
  { eapply wf_exp_eq_eqrec_beta; eassumption. }
  assert (T1a : {{ Δ ⊢ B[q (q (q σ))][Id,,M1[σ],,M2[σ],,N[σ]] ≈ B[σ,,M1[σ],,M2[σ],,N[σ]] : Type@j }}).
  { eapply h4_T1; eassumption. }
  assert (T1b : {{ Δ ⊢ B[q (q (q σ))][Id,,N',,N',,refl A[σ] N'] ≈ B[σ,,N',,N',,refl A[σ] N'] : Type@j }}).
  { eapply h4_T1; eassumption. }
  assert (Tc : {{ Δ ⊢ B[σ,,N',,N',,refl A[σ] N'] ≈ B[σ,,M1[σ],,M2[σ],,N[σ]] : Type@j }}).
  { eapply h4_sub_cong_ty; [| exact HB].
    assert (HN'1 : {{ Δ ⊢ N' : A[σ] }}) by exact HN'.
    assert (EqE : {{ Δ ⊢ Eq A[σ] M1[σ] M2[σ] ≈ Eq A[σ] N' N' : Type@i }}).
    { eapply wf_exp_eq_eq_cong; [apply exp_eq_refl; exact HAσ | exact Em1 | exact Em2]. }
    assert (Hs1 : {{ Δ ⊢s σ,,N' : Γ, A }}) by (eapply wf_sub_extend; eassumption).
    assert (E1 : {{ Δ ⊢ A[Wk][σ,,N'] ≈ A[σ] : Type@i }}) by (eapply h4_E1; eassumption).
    eapply h4_ext2_cong.
    - eapply wf_sub_eq_extend_cong; [apply sub_eq_refl; exact Hσ | exact HA |].
      apply wf_exp_eq_sym. exact Em1.
    - exact HA.
    - eapply exp_eq_conv; [apply wf_exp_eq_sym; exact Em2 | apply wf_exp_eq_sym; exact E1].
    - eapply exp_eq_conv; [apply wf_exp_eq_sym; exact Hn |].
      eapply wf_exp_eq_trans; [exact EqE | apply wf_exp_eq_sym; eapply h4_E4; eassumption]. }
  eapply wf_exp_eq_trans; [exact S1 |].
  eapply wf_exp_eq_trans.
  - eapply exp_eq_conv; [exact S2 | exact T1a].
  - eapply exp_eq_conv; [exact S3 |].
    eapply wf_exp_eq_trans; [exact T1b | exact Tc].
Qed.

Lemma h4_SL_refl4 : forall Δ σ Γ A i B j BR N',
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@i }} ->
    {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊢ B : Type@j }} ->
    {{ Γ, A ⊢ BR : B[Id,,#0,,refl A[Wk] #0] }} ->
    {{ Δ ⊢ N' : A[σ] }} ->
    {{ Δ ⊢ BR[q σ][Id,,N'] ≈ BR[σ,,N'] : B[Id,,#0,,refl A[Wk] #0][σ,,N'] }}.
Proof.
  intros * Hσ HA HB HBR HN'.
  destruct (presup_sub _ _ _ Hσ) as (HΔ & _).
  assert (HAσ : {{ Δ ⊢ A[σ] : Type@i }}) by (eapply h4_sub_typ; eassumption).
  assert (HI : {{ Δ ⊢s Id : Δ }}) by (apply wf_sub_id; exact HΔ).
  assert (Hq : {{ Δ, A[σ] ⊢s q σ : Γ, A }}) by (eapply h4_qsub; eassumption).
  assert (HN'1 : {{ Δ ⊢ N' : A[σ][Id] }}) by (eapply exp_conv; [exact HN' | apply wf_exp_eq_sym; apply h4_sub_id_ty; exact HAσ]).
  assert (Hs : {{ Δ ⊢s Id,,N' : Δ, A[σ] }}) by (eapply wf_sub_extend; eassumption).
  destruct (h4_Th_typ _ _ _ HA) as (_ & Hθ).
  assert (HBθ : {{ Γ, A ⊢ B[Id,,#0,,refl A[Wk] #0] : Type@j }}) by (eapply h4_sub_typ; eassumption).
  assert (L1 : {{ Δ ⊢s (q σ)∘(Id,,N') ≈ (σ∘Id),,N' : Γ, A }}) by (eapply h4_qext; eassumption).
  assert (Es : {{ Δ ⊢s (q σ)∘(Id,,N') ≈ σ,,N' : Γ, A }}).
  { eapply wf_sub_eq_trans; [exact L1 |].
    eapply wf_sub_eq_extend_cong; [apply wf_sub_eq_id_compose_left; exact Hσ | exact HA |].
    eapply exp_eq_conv; [apply exp_eq_refl; exact HN' |].
    eapply wf_exp_eq_trans; [apply wf_exp_eq_sym; apply h4_sub_id_ty; exact HAσ |].
    eapply h4_comp_eq; [exact HI | exact Hσ | exact HA]. }
  eapply exp_eq_conv.
  - eapply wf_exp_eq_trans.
    + apply wf_exp_eq_sym. eapply wf_exp_eq_sub_compose; eassumption.
    + eapply wf_exp_eq_sub_cong; [apply exp_eq_refl; exact HBR | exact Es].
  - eapply h4_sub_cong_ty; [exact Es | exact HBθ].
Qed.

(* ================= semantic helpers for eqrec ================= *)
Lemma h4_sem_typ : forall Γ B j ρ ρ',
    sem_exp Γ B B {{{ Type@j }}} -> ctx_rel Γ Γ ρ ρ' ->
    exists b b' R, eval_exp B ρ b /\ eval_exp B ρ' b' /\ per_univ_elem j R b b'.
Proof.
  intros * [_ [i0 H]] Hρ.
  destruct (H _ _ Hρ) as (R & (a0 & a0' & Ha0 & Ha0' & HR) & (m & m' & Hm & Hm' & Hmm)).
  inversion Ha0; subst. inversion Ha0'; subst.
  apply per_univ_elem_univ_inv in HR as (_ & _ & Heq).
  apply Heq in Hmm. destruct Hmm as [R' HR']. exists m, m', R'. auto.
Qed.

Lemma h4_ctx_rel3 : forall Γ A i ρ ρ' a a' R m1 m1' m2 m2' n n',
    ctx_rel Γ Γ ρ ρ' -> eval_exp A ρ a -> eval_exp A ρ' a' -> per_univ_elem i R a a' ->
    R m1 m1' -> R m2 m2' -> per_eq R m1 m2 n n' ->
    ctx_rel {{{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}} {{{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}}
      (extend_env (extend_env (extend_env ρ m1) m2) n)
      (extend_env (extend_env (extend_env ρ' m1') m2') n').
Proof.
  intros * Hc Ha Ha' HR H1 H2 Hn.
  assert (Hrt : rel_typ i A ρ A ρ' R) by (exists a, a'; auto).
  pose proof (ctx_rel_extend _ _ _ _ _ _ _ _ Hc Hrt H1) as C1.
  assert (Hrt2 : rel_typ i (a_sub A a_weaken) (extend_env ρ m1) (a_sub A a_weaken) (extend_env ρ' m1') R).
  { exists a, a'. repeat split; auto; eapply eval_exp_sub; try eapply eval_sub_weaken; eauto. }
  pose proof (ctx_rel_extend _ _ _ _ _ _ _ _ C1 Hrt2 H2) as C2.
  assert (Hrt3 : rel_typ i (a_eq (a_sub A (a_compose a_weaken a_weaken)) (a_var 1) (a_var 0))
                   (extend_env (extend_env ρ m1) m2) (a_eq (a_sub A (a_compose a_weaken a_weaken)) (a_var 1) (a_var 0))
                   (extend_env (extend_env ρ' m1') m2') (per_eq R m1 m2)).
  { exists (d_eq a m1 m2), (d_eq a' m1' m2'). repeat split.
    - constructor.
      + eapply eval_exp_sub; [eapply eval_sub_compose; apply eval_sub_weaken|]. eauto.
      + constructor.
      + constructor.
    - constructor.
      + eapply eval_exp_sub; [eapply eval_sub_compose; apply eval_sub_weaken|]. eauto.
      + constructor.
      + constructor.
    - eapply per_univ_elem_eq_intro; eauto. }
  exact (ctx_rel_extend _ _ _ _ _ _ _ _ C2 Hrt3 Hn).
Qed.

Lemma h4_eval_motive_refl : forall B A ρ x bb,
    eval_exp (a_sub B (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub A a_weaken) (a_var 0)))) (extend_env ρ x) bb ->
    eval_exp B (extend_env (extend_env (extend_env ρ x) x) (d_refl x)) bb.
Proof.
  intros * H. inversion H; subst.
  inversion H2; subst. inversion H3; subst. inversion H7; subst.
  inversion H4; subst. inversion H9; subst. inversion H10; subst. exact H5.
Qed.

Lemma h4_eval_motive_refl' : forall B A ρ x bb,
    eval_exp B (extend_env (extend_env (extend_env ρ x) x) (d_refl x)) bb ->
    eval_exp (a_sub B (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub A a_weaken) (a_var 0)))) (extend_env ρ x) bb.
Proof.
  intros * H.
  eapply eval_exp_sub; [| exact H].
  eapply eval_sub_extend; [eapply eval_sub_extend; [apply eval_sub_id | apply eval_exp_var] |].
  eapply eval_exp_refl. apply eval_exp_var.
Qed.

Lemma h4_eqrec_bot : forall Γ A B BR i j ρ a R m1 m2 c,
    sem_exp {{{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}} B B {{{ Type@j }}} ->
    sem_exp {{{ Γ, A }}} BR BR {{{ B[Id,,#0,,refl A[Wk] #0] }}} ->
    ctx_rel Γ Γ ρ ρ -> eval_exp A ρ a -> per_univ_elem i R a a -> R m1 m1 -> R m2 m2 -> per_bot c c ->
    per_bot (d_eqrec ρ a B BR m1 m2 c) (d_eqrec ρ a B BR m1 m2 c).
Proof.
  intros * HB HBR Hc Ha HR H1 H2 Hcc s.
  destruct (per_univ_elem_realize _ _ _ _ HR) as (Htyp & Hdom & Hneut).
  destruct (Htyp s) as (A0 & HA & _).
  destruct (Hdom _ _ H1 s) as (M1 & HM1 & _).
  destruct (Hdom _ _ H2 s) as (M2 & HM2 & _).
  destruct (Hcc s) as (N & HN & _).
  set (xs := d_neut a (d_var s)).
  set (ys := d_neut a (d_var (S s))).
  assert (Hx : R xs xs) by (apply Hneut; apply per_bot_var).
  assert (Hy : R ys ys) by (apply Hneut; apply per_bot_var).
  assert (Hz : per_eq R xs ys (d_neut (d_eq a xs ys) (d_var (S (S s)))) (d_neut (d_eq a xs ys) (d_var (S (S s)))))
    by (apply per_eq_neut; apply per_bot_var).
  destruct (h4_sem_typ _ _ _ _ _ HB (h4_ctx_rel3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Ha Ha HR Hx Hy Hz))
    as (b & b' & R1 & Hb & Hb' & HR1).
  assert (b' = b) by (eapply eval_exp_det; eassumption). subst b'.
  destruct (per_univ_elem_realize _ _ _ _ HR1) as (Htyp1 & _ & _).
  destruct (Htyp1 (S (S (S s)))) as (B0 & HB0 & _).
  assert (Hr : per_eq R xs xs (d_refl xs) (d_refl xs)) by (constructor; auto).
  destruct (h4_sem_typ _ _ _ _ _ HB (h4_ctx_rel3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Ha Ha HR Hx Hx Hr))
    as (bbr & bbr' & R2 & Hbbr & Hbbr' & HR2).
  (* the branch *)
  assert (Hcx : ctx_rel {{{ Γ, A }}} {{{ Γ, A }}} (extend_env ρ xs) (extend_env ρ xs)).
  { eapply (ctx_rel_extend _ _ _ _ i R xs xs Hc); [exists a, a; repeat split; assumption | exact Hx]. }
  destruct HBR as [_ [i0 HBR]].
  destruct (HBR _ _ Hcx) as (R0 & (t & t' & Ht & Ht' & HR0) & (br & br' & Hbr & Hbr' & Hbrr)).
  apply h4_eval_motive_refl in Ht.
  assert (t = bbr) by (eapply eval_exp_det; eassumption). subst t.
  assert (br' = br) by (eapply eval_exp_det; eassumption). subst br'.
  destruct (per_univ_elem_realize _ _ _ _ HR0) as (_ & Hdom2 & _).
  destruct (Hdom2 _ _ Hbrr (S s)) as (BR0 & HBR0 & _).
  exists (ne_eqrec A0 B0 BR0 M1 M2 N). split.
  - eapply read_ne_eqrec; eassumption.
  - eapply read_ne_eqrec; eassumption.
Qed.

(* ================= the readback of the neutral eqrec ================= *)
Lemma h4_eqrec_read : forall Γ A i M1 M2 B j BR Δ σ ρ a m1 m2 c N,
    glu_exp Γ A {{{ Type@i }}} -> glu_exp Γ M1 A -> glu_exp Γ M2 A ->
    glu_exp {{{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}} B {{{ Type@j }}} ->
    glu_exp {{{ Γ, A }}} BR {{{ B[Id,,#0,,refl A[Wk] #0] }}} ->
    {{ Γ ⊢ N : Eq A M1 M2 }} ->
    glu_ctx Δ σ Γ ρ -> {{ ⟦ A ⟧ ρ ↘ a }} -> {{ ⟦ M1 ⟧ ρ ↘ m1 }} -> {{ ⟦ M2 ⟧ ρ ↘ m2 }} ->
    (exists N0, {{ Rne c in (length Δ) ↘ N0 }} /\ {{ Δ ⊢ N[σ] ≈ N0 : (Eq A M1 M2)[σ] }}) ->
    exists L, {{ Rne ^(d_eqrec ρ a B BR m1 m2 c) in (length Δ) ↘ L }} /\
      {{ Δ ⊢ (eqrec N as Eq A M1 M2 return B | refl -> BR end)[σ] ≈ L : B[Id,,M1,,M2,,N][σ] }}.
Proof.
  intros * HAg HM1g HM2g HBg HBRg HN Hc Ha Hm1 Hm2 (N0 & HN0 & En).
  pose proof (glu_exp_wf _ _ _ HAg) as HA. pose proof (glu_exp_wf _ _ _ HM1g) as HM1.
  pose proof (glu_exp_wf _ _ _ HM2g) as HM2. pose proof (glu_exp_wf _ _ _ HBg) as HB.
  pose proof (glu_exp_wf _ _ _ HBRg) as HBR.
  pose proof (glu_ctx_sub _ _ _ _ Hc) as Hσ.
  destruct (h4_typ_data _ _ _ _ _ _ HAg Hc) as (a0 & IR & IP & IEl & Ha0 & Hg & HP & HAty & Hesc).
  assert (a0 = a) by (eapply eval_exp_det; eassumption). subst a0.
  destruct (h4_elem_data _ _ _ _ _ _ _ _ _ _ _ HM1g Hc Ha Hg) as (m1' & Hm1' & HEl1).
  destruct (h4_elem_data _ _ _ _ _ _ _ _ _ _ _ HM2g Hc Ha Hg) as (m2' & Hm2' & HEl2).
  assert (m1' = m1) by (eapply eval_exp_det; eassumption). subst m1'.
  assert (m2' = m2) by (eapply eval_exp_det; eassumption). subst m2'.
  pose proof (glu_univ_elem_per _ _ _ _ _ Hg) as Hper.
  destruct (per_univ_elem_realize _ _ _ _ Hper) as (Htyp & Hdom & Hneut).
  destruct (glu_ctx_wf _ _ _ _ Hc) as (HΔ & HΓ).
  (* readbacks *)
  destruct (Htyp (length Δ)) as (A0 & HA0 & _).
  assert (EA : {{ Δ ⊢ A[σ] ≈ A0 : Type@i }}).
  { eapply wf_exp_eq_trans; [apply wf_exp_eq_sym; apply h4_sub_id_ty; exact HAty |].
    eapply Hesc; [apply weakening_id; exact HΔ | exact HA0]. }
  destruct (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ _ Hg HEl1) as (M1' & HM1' & Em1).
  destruct (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ _ Hg HEl2) as (M2' & HM2' & Em2).
  (* the motive *)
  pose proof (h4_ctx3_var _ _ _ _ _ _ _ _ _ _ HA Hc Ha Hg HP) as Hc3.
  destruct (h4_typ_data _ _ _ _ _ _ HBg Hc3) as (bv & IRb & IPb & IElb & Hbv & Hgb & HPb & HBty & Hescb).
  destruct (glu_ctx_wf _ _ _ _ Hc3) as (HΔ3 & _).
  pose proof (glu_univ_elem_per _ _ _ _ _ Hgb) as Hperb.
  destruct (per_univ_elem_realize _ _ _ _ Hperb) as (Htypb & _ & _).
  destruct (Htypb (S (S (S (length Δ))))) as (B0 & HB0 & _).
  assert (EB : {{ Δ, A[σ], A[σ][Wk], Eq A[σ][Wk∘Wk] #1 #0 ⊢ B[q (q (q σ))] ≈ B0 : Type@j }}).
  { eapply wf_exp_eq_trans; [apply wf_exp_eq_sym; apply h4_sub_id_ty; exact HBty |].
    eapply Hescb; [apply weakening_id; exact HΔ3 | exact HB0]. }
  (* the branch *)
  assert (HAσ : {{ Δ ⊢ A[σ] : Type@i }}) by exact HAty.
  pose proof (h4_var_ext _ _ _ _ _ _ _ _ _ _ _ _ _ HA Hc Ha Hg HP (exp_eq_refl _ _ _ HAσ)) as Hc1.
  destruct HBRg as [_ HBRg'].
  destruct (HBRg' _ _ _ Hc1) as (i' & R' & P' & El' & t & br & Ht & Hbr & Hgt & HElt).
  apply h4_eval_motive_refl in Ht.
  destruct (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ _ Hgt HElt) as (BR0 & HBR0 & Ebr).
  exists (ne_eqrec A0 B0 BR0 M1' M2' N0). split.
  - eapply read_ne_eqrec; eassumption.
  - simpl. eapply h4_SL_neut; eassumption.
Qed.

Lemma h4_refl_conv : forall Δ A1 A' k N0 N' M1 M2,
    {{ Δ ⊢ A1 ≈ A' : Type@k }} -> {{ Δ ⊢ N0 ≈ refl A1 N' : Eq A1 N' N' }} -> {{ Δ ⊢ N' : A1 }} ->
    {{ Δ ⊢ M1 ≈ N' : A' }} -> {{ Δ ⊢ M2 ≈ N' : A' }} ->
    {{ Δ ⊢ N0 ≈ refl A' N' : Eq A' M1 M2 }}.
Proof.
  intros * EA Hn HN' Em1 Em2.
  assert (EqE : {{ Δ ⊢ Eq A1 N' N' ≈ Eq A' M1 M2 : Type@k }}).
  { eapply wf_exp_eq_eq_cong; [exact EA | | ].
    - apply wf_exp_eq_sym. eapply exp_eq_conv; [exact Em1 | apply wf_exp_eq_sym; exact EA].
    - apply wf_exp_eq_sym. eapply exp_eq_conv; [exact Em2 | apply wf_exp_eq_sym; exact EA]. }
  eapply exp_eq_conv; [| exact EqE].
  eapply wf_exp_eq_trans; [exact Hn |].
  eapply wf_exp_eq_refl_cong; [exact EA | apply exp_eq_refl; exact HN'].
Qed.

Lemma h4_glu_ctx3 : forall Γ A i Δ σ ρ IR IP IEl a X Y Z x y z,
    {{ Γ ⊢ A : Type@i }} -> glu_ctx Δ σ Γ ρ -> {{ ⟦ A ⟧ ρ ↘ a }} -> glu_univ_elem i IR IP IEl a ->
    IP Δ {{{ A[σ] }}} -> IEl Δ X {{{ A[σ] }}} x -> IEl Δ Y {{{ A[σ] }}} y ->
    eq_glu_exp_pred (per_eq IR x y) IP IEl x y Δ Z {{{ Eq A[σ] X Y }}} z ->
    glu_ctx Δ {{{ σ,,X,,Y,,Z }}} {{{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}}
      (extend_env (extend_env (extend_env ρ x) y) z).
Proof.
  intros * HA Hc Ha Hg HP HX HY HZ.
  pose proof (glu_ctx_sub _ _ _ _ Hc) as Hσ.
  assert (HAσ : {{ Δ ⊢ A[σ] : Type@i }}) by (eapply h4_sub_typ; eassumption).
  pose proof (glu_univ_elem_elem_typ _ _ _ _ _ _ _ _ _ Hg HX) as HXt.
  pose proof (glu_univ_elem_elem_typ _ _ _ _ _ _ _ _ _ Hg HY) as HYt.
  pose proof (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ Hg HX) as HRx.
  pose proof (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ Hg HY) as HRy.
  assert (HAw : {{ Γ, A ⊢ A[Wk] : Type@i }}) by (eapply h4_wkA; exact HA).
  assert (Hs1 : {{ Δ ⊢s σ,,X : Γ, A }}) by (eapply wf_sub_extend; eassumption).
  assert (E1 : {{ Δ ⊢ A[Wk][σ,,X] ≈ A[σ] : Type@i }}) by (eapply h4_E1; eassumption).
  pose proof (glu_ctx_extend _ _ _ _ _ _ _ _ _ _ _ _ _ HA Hc Ha Hg HP HX) as H1.
  pose proof (glu_ctx_extend _ _ _ _ _ _ _ _ _ _ _ _ _ HAw H1 (h4_eval_wk _ _ x _ Ha) Hg
    (glu_univ_elem_typ_conv _ _ _ _ _ _ _ _ _ Hg HP (wf_exp_eq_sym _ _ _ _ E1))
    (glu_univ_elem_exp_conv_typ _ _ _ _ _ _ _ _ _ _ _ Hg HY (wf_exp_eq_sym _ _ _ _ E1))) as H2.
  pose proof (h4_eq_glue _ _ _ _ _ _ _ Hg HRx HRy) as Heq.
  assert (E4 : {{ Δ ⊢ (Eq A[Wk∘Wk] #1 #0)[σ,,X,,Y] ≈ Eq A[σ] X Y : Type@i }}) by (eapply h4_E4; eassumption).
  assert (Hev : {{ ⟦ Eq A[Wk∘Wk] #1 #0 ⟧ ^(extend_env (extend_env ρ x) y) ↘ ^(d_eq a x y) }}).
  { eapply eval_exp_eq; [eapply h4_eval_wkwk; exact Ha | apply eval_exp_var | apply eval_exp_var]. }
  eapply glu_ctx_extend; [eapply h4_Etyp; exact HA | exact H2 | exact Hev | exact Heq | | ].
  - exists i, {{{ A[σ] }}}, X, Y. repeat split; try assumption.
  - eapply glu_univ_elem_exp_conv_typ; [exact Heq | exact HZ | apply wf_exp_eq_sym; exact E4].
Qed.

Lemma h4_sem_of : forall Γ A M, {{ Γ ⊢ M : A }} -> sem_exp Γ M M A.
Proof. intros. exact (proj1 (proj2 (proj2 completeness_fundamental)) _ _ _ H). Qed.

Lemma glu_wf_eqrec :
  `( glu_exp Γ A {{{ Type@i }}} ->
     glu_exp Γ M1 A ->
     glu_exp Γ M2 A ->
     glu_exp {{{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}} B {{{ Type@j }}} ->
     glu_exp {{{ Γ, A }}} BR {{{ B[Id,,#0,,refl A[Wk] #0] }}} ->
     glu_exp Γ N {{{ Eq A M1 M2 }}} ->
     glu_exp Γ {{{ eqrec N as Eq A M1 M2 return B | refl -> BR end }}} {{{ B[Id,,M1,,M2,,N] }}} ).
Proof.
  intros * HAg HM1g HM2g HBg HBRg HNg.
  pose proof (glu_exp_wf _ _ _ HAg) as HA. pose proof (glu_exp_wf _ _ _ HM1g) as HM1.
  pose proof (glu_exp_wf _ _ _ HM2g) as HM2. pose proof (glu_exp_wf _ _ _ HBg) as HB.
  pose proof (glu_exp_wf _ _ _ HBRg) as HBR. pose proof (glu_exp_wf _ _ _ HNg) as HN.
  assert (HE : {{ Γ ⊢ eqrec N as Eq A M1 M2 return B | refl -> BR end : B[Id,,M1,,M2,,N] }}) by (eapply wf_eqrec; eassumption).
  split; [exact HE |].
  intros Δ σ ρ Hc.
  pose proof (glu_ctx_sub _ _ _ _ Hc) as Hσ.
  destruct (h4_typ_data _ _ _ _ _ _ HAg Hc) as (a & IR & IP & IEl & Ha & Hg & HP & HAty & Hesc).
  destruct (h4_elem_data _ _ _ _ _ _ _ _ _ _ _ HM1g Hc Ha Hg) as (m1 & Hm1 & HEl1).
  destruct (h4_elem_data _ _ _ _ _ _ _ _ _ _ _ HM2g Hc Ha Hg) as (m2 & Hm2 & HEl2).
  pose proof (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ Hg HEl1) as HR1.
  pose proof (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ Hg HEl2) as HR2.
  pose proof (glu_univ_elem_per _ _ _ _ _ Hg) as Hper.
  pose proof (h4_eq_glue _ _ _ _ _ _ _ Hg HR1 HR2) as Heq.
  assert (Haeq : {{ ⟦ Eq A M1 M2 ⟧ ρ ↘ ^(d_eq a m1 m2) }}) by (eapply eval_exp_eq; eassumption).
  destruct (h4_elem_data _ _ _ _ _ _ _ _ _ _ _ HNg Hc Haeq Heq) as (n & Hn & HEln).
  assert (EqS : {{ Δ ⊢ (Eq A M1 M2)[σ] ≈ Eq A[σ] M1[σ] M2[σ] : Type@i }}) by (eapply wf_exp_eq_eq_sub; eassumption).
  pose proof (glu_univ_elem_exp_conv_typ _ _ _ _ _ _ _ _ _ _ _ Heq HEln EqS) as HEln'.
  pose proof (h4_glu_ctx3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA Hc Ha Hg HP HEl1 HEl2 HEln') as Hc3.
  destruct (h4_typ_data _ _ _ _ _ _ HBg Hc3) as (b & IRb & IPb & IElb & Hb & Hgb & HPb & HBty & Hescb).
  destruct (h4_S4 _ _ _ _ _ _ HA HM1 HM2 HN) as (HS1 & HM2'' & HS2 & HN' & HS3 & _ & _).
  assert (E5 : {{ Δ ⊢ B[Id,,M1,,M2,,N][σ] ≈ B[σ,,M1[σ],,M2[σ],,N[σ]] : Type@j }}) by (eapply h4_E5; eassumption).
  assert (Hbt : {{ ⟦ B[Id,,M1,,M2,,N] ⟧ ρ ↘ b }}).
  { eapply eval_exp_sub; [| exact Hb].
    eapply eval_sub_extend; [eapply eval_sub_extend; [eapply eval_sub_extend; [apply eval_sub_id | exact Hm1] | exact Hm2] | exact Hn]. }
  exists j, IRb, IPb, IElb, b.
  destruct HEln as (HNty & HRn & k & A1 & M1' & M2' & Hdata & Hglu).
  destruct Hglu as [(N' & n'' & Hnn'' & HEl' & (k' & Ekk) & Hnn) | (a' & c & Hnc & Hne)].
  - (* refl *)
    subst n.
    destruct Hdata as (HA1ty & HM1'ty & HM2'ty & Econv & HIP1 & HIEl1' & HIEl2').
    pose proof HRn as HRn0.
    inversion HRn as [n1 n2 Hn1 Hm1n Hm2n | ]; subst.
    destruct (glu_univ_elem_typ_per_conv _ _ _ _ _ _ _ Hper _ _ _ _ Hg _ _ _ _ Hg HIP1 HP) as (k1 & EA1).
    pose proof (glu_univ_elem_exp_conv_typ _ _ _ _ _ _ _ _ _ _ _ Hg HEl' EA1) as HEl'A.
    pose proof (glu_univ_elem_exp_per_conv _ _ _ _ _ _ _ _ _ _ _ Hg HEl1 HEl'A Hm1n) as Em1.
    pose proof (glu_univ_elem_exp_per_conv _ _ _ _ _ _ _ _ _ _ _ Hg HEl2 HEl'A Hm2n) as Em2.
    pose proof (glu_univ_elem_elem_typ _ _ _ _ _ _ _ _ _ Hg HEl'A) as HN'A.
    pose proof (glu_univ_elem_elem_typ _ _ _ _ _ _ _ _ _ Hg HEl') as HN'1.
    assert (Hn1' : {{ Δ ⊢ N[σ] ≈ refl A[σ] N' : Eq A[σ] M1[σ] M2[σ] }}).
    { eapply h4_refl_conv; eassumption. }
    pose proof (glu_ctx_extend _ _ _ _ _ _ _ _ _ _ _ _ _ HA Hc Ha Hg HP HEl'A) as Hc1.
    destruct HBRg as [_ HBRg'].
    destruct (HBRg' _ _ _ Hc1) as (i' & R' & P' & El' & tb & br & Ht & Hbr & Hgt & HElt).
    apply h4_eval_motive_refl in Ht.
    pose proof (glu_ctx_ctx_rel _ _ _ _ Hc) as Hcr.
    pose proof (h4_ctx_rel3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcr Ha Ha Hper Hm1n Hm2n HRn0) as Hcr3.
    destruct (h4_sem_typ _ _ _ _ _ (h4_sem_of _ _ _ HB) Hcr3) as (b1 & b1' & R1 & Hb1 & Hb1' & HR1').
    assert (b1 = b) by (eapply eval_exp_det; eassumption). subst b1.
    assert (b1' = tb) by (eapply eval_exp_det; eassumption). subst b1'.
    destruct (glu_univ_elem_per_univ _ _ _ _ HR1' _ _ _ _ Hgb _ _ _ _ Hgt) as (_ & HElEq).
    pose proof (glu_univ_elem_elem_typ_pred _ _ _ _ _ _ _ _ _ Hgt HElt) as HPt.
    destruct (glu_univ_elem_typ_per_conv _ _ _ _ _ _ _ HR1' _ _ _ _ Hgb _ _ _ _ Hgt HPb HPt) as (k2 & EBT).
    pose proof (h4_SL_refl _ _ _ _ _ _ _ _ _ _ _ _ Hσ HA HM1 HM2 HN HB HBR HN'A Em1 Em2 Hn1') as S.
    pose proof (h4_SL_refl4 _ _ _ _ _ _ _ _ _ Hσ HA HB HBR HN'A) as S4.
    exists br. split; [exact Hbt |]. split.
    + eapply eval_exp_eqrec; [exact Ha | exact Hm1 | exact Hm2 | exact Hn |].
      apply eval_eqrec_refl. exact Hbr.
    + split; [exact Hgb |].
      eapply glu_univ_elem_exp_conv_typ; [exact Hgb | | apply wf_exp_eq_sym; exact E5].
      eapply glu_univ_elem_exp_conv; [exact Hgb | | apply wf_exp_eq_sym; exact S].
      eapply glu_univ_elem_exp_conv_typ; [exact Hgb | | apply wf_exp_eq_sym; exact EBT].
      eapply glu_univ_elem_exp_conv; [exact Hgb | | apply wf_exp_eq_sym; exact S4].
      apply HElEq. exact HElt.
  - (* neutral *)
    subst n.
    inversion HRn as [| a1 a2 c1 c2 Hbot]; subst.
    pose proof (h4_eqrec_bot _ _ _ _ _ _ _ _ _ _ _ _ (h4_sem_of _ _ _ HB) (h4_sem_of _ _ _ HBR)
      (glu_ctx_ctx_rel _ _ _ _ Hc) Ha Hper HR1 HR2 Hbot) as Hbot'.
    exists (d_neut b (d_eqrec ρ a B BR m1 m2 c)). split; [exact Hbt |]. split.
    + eapply eval_exp_eqrec; [exact Ha | exact Hm1 | exact Hm2 | exact Hn |].
      apply eval_eqrec_neut. exact Hb.
    + split; [exact Hgb |].
      eapply glu_univ_elem_reflect; [exact Hgb | | exact Hbot' | | ].
      * eapply glu_univ_elem_typ_conv; [exact Hgb | exact HPb | apply wf_exp_eq_sym; exact E5].
      * eapply wf_exp_sub; eassumption.
      * intros Δ' τ Hτ.
        pose proof (weakening_sub _ _ _ Hτ) as Hτs.
        pose proof (glu_ctx_mono _ _ _ _ _ _ Hc Hτ) as Hc'.
        destruct (Hne _ _ Hτ) as (N0 & HN0 & En).
        assert (HEqty : {{ Γ ⊢ Eq A M1 M2 : Type@i }}) by (eapply wf_eq; eassumption).
        assert (En2 : {{ Δ' ⊢ N[σ∘τ] ≈ N0 : (Eq A M1 M2)[σ∘τ] }}).
        { eapply wf_exp_eq_trans; [eapply wf_exp_eq_sub_compose; eassumption |].
          eapply exp_eq_conv; [exact En |]. eapply h4_comp_eq; eassumption. }
        destruct (h4_eqrec_read Γ A i M1 M2 B j BR Δ' {{{ σ∘τ }}} ρ a m1 m2 c N HAg HM1g HM2g HBg HBRg HN Hc' Ha Hm1 Hm2
                    (ex_intro _ N0 (conj HN0 En2))) as (L & HL & EL).
        exists L. split; [exact HL |].
        assert (HT : {{ Γ ⊢ B[Id,,M1,,M2,,N] : Type@j }}) by (eapply h4_sub_typ; eassumption).
        eapply exp_eq_conv.
        -- eapply wf_exp_eq_trans; [| exact EL].
           apply wf_exp_eq_sym. eapply wf_exp_eq_sub_compose; eassumption.
        -- apply wf_exp_eq_sym. eapply h4_comp_eq; eassumption.
Qed.

(* ======== Case_H5.v ======== *)
(* Case lemmas of team H5: glu_wf_exp_subtyp, glu_wf_sub_{id,weaken,compose,extend,subtyp}. *)
From Stdlib Require Import Lia List Relations.Relation_Definitions.
Generalizable All Variables.

(* ---- evaluation inversion helpers ---- *)
Lemma h5_eval_typ_inv : forall i ρ a, {{ ⟦ Type@i ⟧ ρ ↘ a }} -> a = d_univ i.
Proof. intros * H; inversion H; reflexivity. Qed.

Lemma h5_eval_sub_inv : forall A σ ρ a, {{ ⟦ A[σ] ⟧ ρ ↘ a }} ->
    exists ρ', {{ ⟦ σ ⟧s ρ ↘ ρ' }} /\ {{ ⟦ A ⟧ ρ' ↘ a }}.
Proof. intros * H; inversion H; subst; eexists; eauto. Qed.

(* ---- glu_wf_exp_subtyp ---- *)
Lemma glu_wf_exp_subtyp :
  `( glu_exp Γ M A ->
     glu_exp Γ A' {{{ Type@i }}} ->
     glu_subtyp Γ A A' ->
     glu_exp Γ M A' ).
Proof.
  intros * [HM HM'] [HA' _] [Hsub Hsub'].
  split.
  - eapply wf_exp_subtyp; eassumption.
  - intros Δ σ ρ Hglu.
    destruct (HM' _ _ _ Hglu) as (i0 & R & P & El & a & m & Ha & Hm & HG & HEl).
    destruct (Hsub' _ _ _ Hglu) as (i1 & R1 & P1 & El1 & a1 & i2 & R2 & P2 & El2 & a2 & Ha1 & Ha2 & HG1 & HG2 & Hincl).
    assert (a1 = a) by (eapply eval_exp_det; eassumption); subst a1.
    destruct (glu_univ_elem_unique _ _ _ _ _ _ _ _ _ HG HG1) as (_ & _ & HEq).
    exists i2, R2, P2, El2, a2, m. repeat split; try assumption.
    apply Hincl. apply HEq. assumption.
Qed.

(* ---- glu_wf_sub_id ---- *)
Lemma glu_wf_sub_id :
  `( {{ ⊢ Γ }} ->
     glu_sub Γ {{{ Id }}} Γ ).
Proof.
  intros * Hwf. split.
  - apply wf_sub_id; assumption.
  - intros Δ σ ρ Hglu.
    exists ρ. split.
    + apply eval_sub_id.
    + pose proof (glu_ctx_sub _ _ _ _ Hglu) as Hs.
      eapply glu_ctx_conv; [eassumption|].
      apply wf_sub_eq_sym. apply wf_sub_eq_id_compose_right. assumption.
Qed.

(* ---- glu_wf_sub_weaken ---- *)
Lemma glu_wf_sub_weaken :
  `( {{ ⊢ Γ, A }} ->
     glu_sub {{{ Γ, A }}} {{{ Wk }}} Γ ).
Proof.
  intros * Hwf. split.
  - apply wf_sub_weaken; assumption.
  - intros Δ σ ρ Hglu.
    apply glu_ctx_cons_iff in Hglu as (_ & Hglu & _).
    exists (drop_env ρ). split.
    + apply eval_sub_weaken.
    + assumption.
Qed.

(* ---- glu_wf_sub_compose ---- *)
Lemma glu_wf_sub_compose :
  `( glu_sub Γ1 σ2 Γ2 ->
     glu_sub Γ2 σ1 Γ3 ->
     glu_sub Γ1 {{{ σ1∘σ2 }}} Γ3 ).
Proof.
  intros * [H2 H2'] [H1 H1'].
  split.
  - eapply wf_sub_compose; eassumption.
  - intros Δ σ ρ Hglu.
    destruct (H2' _ _ _ Hglu) as (ρ' & He2 & Hg2).
    destruct (H1' _ _ _ Hg2) as (ρ'' & He1 & Hg1).
    exists ρ''. split.
    + eapply eval_sub_compose; eassumption.
    + eapply glu_ctx_conv; [eassumption|].
      apply wf_sub_eq_sym.
      eapply wf_sub_eq_compose_assoc; [exact H1 | exact H2 | exact (glu_ctx_sub _ _ _ _ Hglu)].
Qed.

(* ---- glu_wf_sub_subtyp ---- *)
Lemma glu_wf_sub_subtyp :
  `( glu_sub Γ σ Δ ->
     {{ ⊢ Δ' }} ->
     glu_ctx_subtyp Δ Δ' ->
     glu_sub Γ σ Δ' ).
Proof.
  intros * [Hs Hs'] Hwf [Hcs Hcs'].
  split.
  - eapply wf_sub_subtyp; eassumption.
  - intros Δ0 σ0 ρ Hglu.
    destruct (Hs' _ _ _ Hglu) as (ρ' & He & Hg).
    exists ρ'. split; [assumption | apply Hcs'; assumption].
Qed.

(* ---- glu_wf_sub_extend ---- *)
Lemma glu_wf_sub_extend :
  `( glu_sub Γ σ Δ ->
     glu_exp Δ A {{{ Type@i }}} ->
     glu_exp Γ M {{{ A[σ] }}} ->
     glu_sub Γ {{{ σ,,M }}} {{{ Δ, A }}} ).
Proof.
  intros * [Hs Hs'] [HA HA'] [HM HM'].
  split.
  - eapply wf_sub_extend; eassumption.
  - intros Δ0 σ0 ρ Hglu.
    pose proof (glu_ctx_sub _ _ _ _ Hglu) as Hs0.
    destruct (Hs' _ _ _ Hglu) as (ρ' & He & Hg).
    destruct (HA' _ _ _ Hg) as (i0 & R & P & El & a & m & Ha & Hm & HG & HEl).
    apply h5_eval_typ_inv in Ha; subst a.
    apply glu_univ_elem_univ_inv in HG as (Hlt & HR & HP & HE).
    apply HE in HEl as (_ & _ & _ & R' & P' & El' & HG' & HP' & _).
    destruct (HM' _ _ _ Hglu) as (i1 & R1 & P1 & El1 & a1 & m1 & Ha1 & Hm1 & HG1 & HEl1).
    apply h5_eval_sub_inv in Ha1 as (ρ'1 & He1 & Ha1).
    assert (ρ'1 = ρ') by (eapply eval_sub_det; eassumption); subst ρ'1.
    assert (a1 = m) by (eapply eval_exp_det; eassumption); subst a1.
    destruct (glu_univ_elem_unique _ _ _ _ _ _ _ _ _ HG1 HG') as (_ & _ & HEq).
    assert (Hconv : {{ Δ0 ⊢ A[σ∘σ0] ≈ A[σ][σ0] : Type@i }}).
    { eapply exp_eq_conv.
      - eapply wf_exp_eq_sub_compose; [exact Hs0 | exact Hs | exact HA].
      - eapply wf_exp_eq_typ_sub. eapply wf_sub_compose; [exact Hs0 | exact Hs]. }
    exists (extend_env ρ' m1). split.
    + eapply eval_sub_extend; eassumption.
    + eapply glu_ctx_conv.
      * eapply (glu_ctx_extend Δ A i Δ0 {{{ σ∘σ0 }}} ρ' i R' P' El' m {{{ M[σ0] }}} m1); try assumption.
        apply HEq in HEl1. eapply glu_univ_elem_exp_conv_typ; [exact HG' | exact HEl1 | ].
        apply wf_exp_eq_sym. exact Hconv.
      * apply wf_sub_eq_sym. eapply wf_sub_eq_extend_compose; eassumption.
Qed.

(* ======== Case_H6.v ======== *)
(* Case lemmas of team H6: subtyping and context subtyping cases of the glue fundamental theorem. *)
From Stdlib Require Import Lia List Relations.Relation_Definitions.
Generalizable All Variables.

(* substitution of subtyping (from team S's toolbox) *)
Lemma h6_subtyp_sub : forall Γ Δ σ A A',
    {{ Δ ⊢ A ⊆ A' }} -> {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ A[σ] ⊆ A'[σ] }}.
Proof. intros. eapply s_subtyp_sub; eassumption. Qed.

(* ============ syntactic helpers ============ *)
Lemma h6_typ_sub : forall Γ Δ σ A i, {{ Γ ⊢ A : Type@i }} -> {{ Δ ⊢s σ : Γ }} -> {{ Δ ⊢ A[σ] : Type@i }}.
Proof.
  intros. eapply exp_conv; [eapply wf_exp_sub; eassumption | eapply wf_exp_eq_typ_sub; eassumption].
Qed.

Lemma h6_ty_sub_eq : forall Δ σ1 σ2 Γ A i, {{ Δ ⊢s σ1 ≈ σ2 : Γ }} -> {{ Γ ⊢ A : Type@i }} ->
    {{ Δ ⊢ A[σ1] ≈ A[σ2] : Type@i }}.
Proof.
  intros * H1 H2. destruct (presup_sub_eq _ _ _ _ H1) as [H3 _].
  eapply exp_eq_conv; [eapply wf_exp_eq_sub_cong; [eapply exp_eq_refl; eassumption | eassumption]
                      | eapply wf_exp_eq_typ_sub; eassumption].
Qed.

Lemma h6_ty_sub_comp : forall Δ' τ Δ σ Γ A i, {{ Δ' ⊢s τ : Δ }} -> {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@i }} ->
    {{ Δ' ⊢ A[σ∘τ] ≈ A[σ][τ] : Type@i }}.
Proof.
  intros * H1 H2 H3.
  eapply exp_eq_conv; [eapply wf_exp_eq_sub_compose; eassumption
                      | eapply wf_exp_eq_typ_sub; eapply wf_sub_compose; eassumption].
Qed.

Lemma h6_ty_sub_comp_sym : forall Δ' τ Δ σ Γ A i, {{ Δ' ⊢s τ : Δ }} -> {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@i }} ->
    {{ Δ' ⊢ A[σ][τ] ≈ A[σ∘τ] : Type@i }}.
Proof.
  intros. eapply wf_exp_eq_sym. eapply h6_ty_sub_comp; eassumption.
Qed.

Lemma h6_sub_q : forall Δ σ Γ A i, {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@i }} ->
    {{ Δ, A[σ] ⊢s q σ : Γ, A }}.
Proof.
  intros * H1 H2. 
  assert (Hs : {{ Δ ⊢ A[σ] : Type@i }}) by (eapply h6_typ_sub; eassumption).
  destruct (presup_sub _ _ _ H1) as [H3 H4].
  assert (Hc : {{ ⊢ Δ, A[σ] }}) by (eapply wf_ctx_extend; eassumption).
  simpl. eapply wf_sub_extend; [ | eassumption | ].
  - eapply wf_sub_compose; [eapply wf_sub_weaken; eassumption | eassumption].
  - eapply exp_conv; [eapply wf_vlookup; [exact Hc | constructor]
                     | eapply h6_ty_sub_comp_sym; [eapply wf_sub_weaken; eassumption | eassumption | eassumption]].
Qed.

(* B[σ',,N] ≈ B[q σ][τ,,N] *)
Lemma h6_ext_eq : forall Δ' τ Δ σ σ' Γ A B N i,
    {{ Δ' ⊢s τ : Δ }} -> {{ Δ ⊢s σ : Γ }} -> {{ Δ' ⊢s σ' ≈ σ∘τ : Γ }} ->
    {{ Γ ⊢ A : Type@i }} -> {{ Γ, A ⊢ B : Type@i }} -> {{ Δ' ⊢ N : A[σ'] }} ->
    {{ Δ' ⊢ B[σ',,N] ≈ B[q σ][τ,,N] : Type@i }}.
Proof.
  intros * Ht Hs Hσ HA HB HN.
  destruct (presup_sub _ _ _ Ht) as [HΔ' HΔ].
  destruct (presup_sub _ _ _ Hs) as [_ HΓ].
  destruct (presup_sub_eq _ _ _ _ Hσ) as [Hσ1 Hσ2].
  assert (HAs : {{ Δ ⊢ A[σ] : Type@i }}) by (eapply h6_typ_sub; eassumption).
  assert (HcA : {{ ⊢ Δ, A[σ] }}) by (eapply wf_ctx_extend; eassumption).
  assert (HσWk : {{ Δ, A[σ] ⊢s σ∘Wk : Γ }}) by (eapply wf_sub_compose; [eapply wf_sub_weaken; eassumption | eassumption]).
  assert (Hq : {{ Δ, A[σ] ⊢s q σ : Γ, A }}) by (eapply h6_sub_q; eassumption).
  assert (HστN : {{ Δ' ⊢ A[σ'] ≈ A[σ][τ] : Type@i }}).
  { eapply wf_exp_eq_trans; [eapply h6_ty_sub_eq; eassumption | eapply h6_ty_sub_comp; eassumption]. }
  assert (HN' : {{ Δ' ⊢ N : A[σ][τ] }}) by (eapply exp_conv; eassumption).
  assert (Hτ : {{ Δ' ⊢s τ,,N : Δ, A[σ] }}) by (eapply wf_sub_extend; eassumption).
  (* sub equation *)
  assert (E1 : {{ Δ' ⊢s Wk∘(τ,,N) ≈ τ : Δ }}) by (eapply wf_sub_eq_p_extend; eassumption).
  assert (E2 : {{ Δ' ⊢s (σ∘Wk)∘(τ,,N) ≈ σ∘τ : Γ }}).
  { eapply wf_sub_eq_trans; [eapply wf_sub_eq_compose_assoc; [exact Hs | eapply wf_sub_weaken; eassumption | exact Hτ] | ].
    eapply wf_sub_eq_compose_cong; [exact E1 | eapply sub_eq_refl; eassumption]. }
  assert (E3 : {{ Δ' ⊢ #0[τ,,N] ≈ N : A[σ][τ] }}) by (eapply wf_exp_eq_var_0_sub; eassumption).
  assert (E4 : {{ Δ' ⊢s (q σ)∘(τ,,N) ≈ (σ∘τ),,N : Γ, A }}).
  { simpl.
    eapply wf_sub_eq_trans; [eapply wf_sub_eq_extend_compose; [exact HσWk | exact HA | | exact Hτ] | ].
    - eapply exp_conv; [eapply wf_vlookup; [exact HcA | constructor] | eapply h6_ty_sub_comp_sym; [eapply wf_sub_weaken; eassumption | eassumption | eassumption]].
    - eapply wf_sub_eq_extend_cong; [exact E2 | exact HA | ].
      eapply exp_eq_conv; [exact E3 | ].
      eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym; eapply h6_ty_sub_comp; eassumption | ].
      eapply h6_ty_sub_eq; [eapply wf_sub_eq_sym; exact E2 | exact HA]. }
  assert (E5 : {{ Δ' ⊢s σ',,N ≈ (q σ)∘(τ,,N) : Γ, A }}).
  { eapply wf_sub_eq_trans; [ | eapply wf_sub_eq_sym; exact E4].
    eapply wf_sub_eq_extend_cong; [exact Hσ | exact HA | ].
    eapply exp_eq_refl; eassumption. }
  eapply wf_exp_eq_trans.
  - eapply exp_eq_conv; [eapply wf_exp_eq_sub_cong; [eapply exp_eq_refl; exact HB | exact E5] | ].
    eapply wf_exp_eq_typ_sub. eapply wf_sub_extend; eassumption.
  - eapply exp_eq_conv; [eapply wf_exp_eq_sub_compose; [exact Hτ | exact Hq | exact HB] | ].
    eapply wf_exp_eq_typ_sub. eapply wf_sub_compose; [exact Hτ | exact Hq].
Qed.

(* ============ completeness consequences ============ *)
Lemma h6_cf_exp_eq : forall Γ A M M', {{ Γ ⊢ M ≈ M' : A }} -> sem_exp Γ M M' A.
Proof. destruct completeness_fundamental as (_ & _ & _ & _ & H & _). exact H. Qed.

Lemma h6_cf_subtyp : forall Γ A A', {{ Γ ⊢ A ⊆ A' }} -> sem_subtyp Γ A A'.
Proof. destruct completeness_fundamental as (_ & _ & _ & _ & _ & _ & H). exact H. Qed.

Lemma h6_sem_typ_eq : forall Γ M M' i ρ, {{ Γ ⊢ M ≈ M' : Type@i }} -> ctx_rel Γ Γ ρ ρ ->
    exists m m' R, {{ ⟦ M ⟧ ρ ↘ m }} /\ {{ ⟦ M' ⟧ ρ ↘ m' }} /\ per_univ_elem i R m m'.
Proof.
  intros * H Hr. apply h6_cf_exp_eq in H. destruct H as [_ [i1 H]].
  destruct (H _ _ Hr) as (R & (a & a' & Ha & Ha' & Hp) & (m & m' & Hm & Hm' & HR)).
  inversion Ha; subst. inversion Ha'; subst.
  apply per_univ_elem_univ_inv in Hp as (_ & _ & Heq).
  apply Heq in HR as (R' & HR'). exists m, m', R'. repeat split; assumption.
Qed.

Lemma h6_sem_typ : forall Γ M i ρ, {{ Γ ⊢ M : Type@i }} -> ctx_rel Γ Γ ρ ρ ->
    exists m R, {{ ⟦ M ⟧ ρ ↘ m }} /\ per_univ_elem i R m m.
Proof.
  intros * H Hr. apply exp_eq_refl in H. destruct (h6_sem_typ_eq _ _ _ _ _ H Hr) as (m & m' & R & H1 & H2 & H3).
  assert (m = m') by (eapply eval_exp_det; eassumption). subst. eauto.
Qed.

Lemma h6_sub_R : forall Γ A A' ρ, {{ Γ ⊢ A ⊆ A' }} -> ctx_rel Γ Γ ρ ρ ->
    forall a a' i R i' R', {{ ⟦ A ⟧ ρ ↘ a }} -> {{ ⟦ A' ⟧ ρ ↘ a' }} ->
    per_univ_elem i R a a -> per_univ_elem i' R' a' a' -> forall m m', R m m' -> R' m m'.
Proof.
  intros * H Hr * Ha Ha' Hp Hp'. apply h6_cf_subtyp in H. destruct H as [_ [i1 [j1 H]]].
  destruct (H _ _ Hr) as (Rs & Rs' & (a1 & a2 & Ha1 & Ha2 & Hp1) & (a1' & a2' & Ha1' & Ha2' & Hp1') & Hinc).
  assert (a1 = a) by (eapply eval_exp_det; eassumption).
  assert (a2 = a) by (eapply eval_exp_det; eassumption).
  assert (a1' = a') by (eapply eval_exp_det; eassumption).
  assert (a2' = a') by (eapply eval_exp_det; eassumption). subst.
  intros m m' HR.
  assert (Heq : rel_equiv R Rs) by (eapply per_univ_elem_right_irrel; eassumption).
  assert (Heq' : rel_equiv R' Rs') by (eapply per_univ_elem_right_irrel; eassumption).
  apply Heq'. apply Hinc. apply Heq. exact HR.
Qed.

(* ============ glue helpers ============ *)
Lemma h6_typ_glu : forall Γ M i Δ σ ρ, glu_exp Γ M {{{ Type@i }}} -> glu_ctx Δ σ Γ ρ ->
    exists m R P El, {{ ⟦ M ⟧ ρ ↘ m }} /\ glu_univ_elem i R P El m /\ P Δ {{{ M[σ] }}}.
Proof.
  intros * [_ H] Hc. destruct (H _ _ _ Hc) as (i0 & R0 & P0 & El0 & a & m & Ha & Hm & Hg & HE).
  inversion Ha; subst.
  apply glu_univ_elem_univ_inv in Hg as (_ & _ & _ & Heq).
  apply Heq in HE as (_ & _ & _ & R' & P' & El' & Hg' & HP & _).
  eauto 8.
Qed.

(* ============ ctx_sub cases ============ *)
Lemma glu_wf_ctx_sub_empty :
  glu_ctx_subtyp nil nil.
Proof. split; [constructor | intros; assumption]. Qed.

Lemma glu_wf_ctx_sub_extend :
  `( glu_ctx_subtyp Γ Δ ->
     glu_exp Γ A {{{ Type@i }}} ->
     glu_exp Δ A' {{{ Type@i }}} ->
     glu_subtyp Γ A A' ->
     glu_ctx_subtyp {{{ Γ, A }}} {{{ Δ, A' }}} ).
Proof.
  intros * [Hcs Hc] HA HA' Hs.
  destruct (presup_ctx_sub _ _ Hcs) as [_ HwfΔ].
  assert (Hcs' : {{ ⊢ Γ, A ⊆ Δ, A' }}) by (eapply wf_ctx_sub_extend; [exact Hcs | apply HA | apply HA' | apply Hs]).
  split; [exact Hcs' | ].
  intros Δ0 σ ρ Hg. apply glu_ctx_cons_iff in Hg as (Hσ & Hg1 & i0 & R & P & El & a & Ha & Hgl & HP & HEl).
  apply glu_ctx_cons_iff.
  destruct Hs as [_ Hs]. destruct (Hs _ _ _ Hg1) as (i1 & R1 & P1 & El1 & a1 & i2 & R2 & P2 & El2 & a2 & Ha1 & Ha2 & Hg1' & Hg2 & Hinc).
  assert (a1 = a) by (eapply eval_exp_det; eassumption). subst a1.
  destruct (glu_univ_elem_unique _ _ _ _ _ _ _ _ _ Hgl Hg1') as (_ & _ & Heq).
  pose proof (Hinc _ _ (proj1 (Heq _ _ _ _) HEl)) as HEl2.
  repeat split.
  - eapply wf_sub_subtyp; [exact Hσ | | exact Hcs'].
    eapply wf_ctx_extend; [exact HwfΔ | apply HA'].
  - apply Hc. exact Hg1.
  - exists i2, R2, P2, El2, a2. repeat split; try assumption.
    eapply glu_univ_elem_elem_typ_pred; eassumption.
Qed.

(* ============ subtyping: refl, trans, univ ============ *)
Lemma glu_wf_subtyp_refl :
  `( glu_exp Γ M' {{{ Type@i }}} ->
     {{ Γ ⊢ M ≈ M' : Type@i }} ->
     glu_subtyp Γ M M' ).
Proof.
  intros * HM' Heq. split.
  - eapply wf_subtyp_refl; [apply HM' | exact Heq].
  - intros Δ σ ρ Hg.
    pose proof (glu_ctx_ctx_rel _ _ _ _ Hg) as Hr.
    destruct (h6_typ_glu _ _ _ _ _ _ HM' Hg) as (m' & R' & P' & El' & Hm' & Hgl' & HP').
    destruct (h6_sem_typ_eq _ _ _ _ _ Heq Hr) as (m0 & m1 & R & Hm0 & Hm1 & Hp).
    assert (m1 = m') by (eapply eval_exp_det; eassumption). subst m1.
    destruct (glu_univ_elem_exists _ _ _ (per_univ_elem_refl_l _ _ _ _ Hp)) as (P & El & Hgl).
    destruct (glu_univ_elem_per_univ _ _ _ _ Hp _ _ _ _ Hgl _ _ _ _ Hgl') as (HPeq & HElEq).
    exists i, R, P, El, m0, i, R', P', El', m'. repeat split; try assumption.
    intros N n HE.
    pose proof (glu_univ_elem_elem_typ_pred _ _ _ _ _ _ _ _ _ Hgl HE) as HPM.
    destruct (glu_univ_elem_typ_per_conv _ _ _ _ Δ _ _ Hp _ _ _ _ Hgl _ _ _ _ Hgl' HPM (HP')) as [k Hk].
    eapply glu_univ_elem_exp_conv_typ; [exact Hgl' | | exact Hk].
    apply HElEq. exact HE.
Qed.

Lemma glu_wf_subtyp_trans :
  `( glu_subtyp Γ M M' ->
     glu_subtyp Γ M' M'' ->
     glu_subtyp Γ M M'' ).
Proof.
  intros * [H1 S1] [H2 S2]. split; [eapply wf_subtyp_trans; eassumption | ].
  intros Δ σ ρ Hg.
  destruct (S1 _ _ _ Hg) as (i1 & R1 & P1 & El1 & a1 & i2 & R2 & P2 & El2 & a2 & Ha1 & Ha2 & G1 & G2 & I1).
  destruct (S2 _ _ _ Hg) as (j2 & R2' & P2' & El2' & a2' & j3 & R3 & P3 & El3 & a3 & Hb2 & Hb3 & G2' & G3 & I2).
  assert (a2' = a2) by (eapply eval_exp_det; eassumption). subst a2'.
  destruct (glu_univ_elem_unique _ _ _ _ _ _ _ _ _ G2 G2') as (_ & _ & Heq).
  exists i1, R1, P1, El1, a1, j3, R3, P3, El3, a3. repeat split; try assumption.
  intros N n HE. apply I2. apply Heq. apply I1. exact HE.
Qed.

Lemma glu_wf_subtyp_univ :
  `( {{ ⊢ Γ }} ->
     i < j ->
     glu_subtyp Γ {{{ Type@i }}} {{{ Type@j }}} ).
Proof.
  intros * HΓ Hij. split; [apply wf_subtyp_univ; assumption | ].
  intros Δ σ ρ Hg. pose proof (glu_ctx_sub _ _ _ _ Hg) as Hσ.
  pose (Pi := univ_glu_typ_pred i). pose (Ei := univ_glu_exp_pred i (per_univ i) (glu_univ_elem i)).
  pose (Pj := univ_glu_typ_pred j). pose (Ej := univ_glu_exp_pred j (per_univ j) (glu_univ_elem j)).
  assert (Gi : glu_univ_elem (S i) (per_univ i) Pi Ei (d_univ i)).
  { apply glu_univ_elem_univ_intro; [lia | intros ?; reflexivity | intros ? ?; reflexivity | intros ? ? ? ?; reflexivity]. }
  assert (Gj : glu_univ_elem (S j) (per_univ j) Pj Ej (d_univ j)).
  { apply glu_univ_elem_univ_intro; [lia | intros ?; reflexivity | intros ? ?; reflexivity | intros ? ? ? ?; reflexivity]. }
  exists (S i), (per_univ i), Pi, Ei, (d_univ i), (S j), (per_univ j), Pj, Ej, (d_univ j).
  refine (conj _ (conj _ (conj Gi (conj Gj _)))); [constructor | constructor | ].
  intros N n HE. unfold Ei, univ_glu_exp_pred in HE. destruct HE as (HN & HR & _ & R' & P' & El' & Hg' & HP' & Hesc).
  unfold Ej, univ_glu_exp_pred.
  assert (Heqi : {{ Δ ⊢ Type@i[σ] ≈ Type@i : Type@(S i) }}) by (eapply wf_exp_eq_typ_sub; exact Hσ).
  assert (Heqj : {{ Δ ⊢ Type@j[σ] ≈ Type@j : Type@(S j) }}) by (eapply wf_exp_eq_typ_sub; exact Hσ).
  repeat split.
  - eapply exp_conv; [ | eapply wf_exp_eq_sym; exact Heqj].
    eapply glu_exp_cumu; [eapply exp_conv; [exact HN | exact Heqi] | lia].
  - destruct HR as [R0 HR0]. exists R0. eapply per_univ_elem_cumu; [exact HR0 | lia].
  - exists (S j). split; [lia | exact Heqj].
  - exists R', P', El'. repeat split.
    + eapply glu_univ_elem_cumu; [exact Hg' | lia].
    + exact HP'.
    + intros Δ' τ W Hw HW. eapply glu_exp_eq_cumu; [eapply Hesc; eassumption | lia].
Qed.

(* ============ the family comparison used by Pi and Sigma ============ *)
Lemma h6_fam : forall Γ A A' B B' i Δ' σ' ρ a a' R P El R' P' El' Rr N c,
  {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ A' : Type@i }} ->
  glu_exp {{{ Γ, A }}} B {{{ Type@i }}} -> glu_exp {{{ Γ, A' }}} B' {{{ Type@i }}} ->
  glu_subtyp {{{ Γ, A' }}} B B' ->
  glu_ctx Δ' σ' Γ ρ -> {{ ⟦ A ⟧ ρ ↘ a }} -> {{ ⟦ A' ⟧ ρ ↘ a' }} ->
  glu_univ_elem i R P El a -> glu_univ_elem i R' P' El' a' -> per_univ_elem i Rr a a' ->
  P Δ' {{{ A[σ'] }}} -> P' Δ' {{{ A'[σ'] }}} -> El' Δ' N {{{ A'[σ'] }}} c ->
  forall b j OR OP OEl, {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> glu_univ_elem j OR OP OEl b ->
  forall b' j' OR' OP' OEl', {{ ⟦ B' ⟧ ρ ↦ c ↘ b' }} -> glu_univ_elem j' OR' OP' OEl' b' ->
  OP Δ' {{{ B[σ',,N] }}} /\ OP' Δ' {{{ B'[σ',,N] }}} /\
  forall M m, OEl Δ' M {{{ B[σ',,N] }}} m -> OEl' Δ' M {{{ B'[σ',,N] }}} m.
Proof.
  intros * HA HA' gB gB' sB Hg Ha Ha' Hgl Hgl' Hper HP HP' HEl' * HbB HglB * HbB' HglB'.
  destruct (glu_univ_elem_per_univ _ _ _ _ Hper _ _ _ _ Hgl _ _ _ _ Hgl') as (HPeq & HElEq).
  destruct (glu_univ_elem_typ_per_conv _ _ _ _ Δ' _ _ Hper _ _ _ _ Hgl _ _ _ _ Hgl' HP HP') as [k Hk].
  assert (HEl : El Δ' N {{{ A[σ'] }}} c).
  { eapply glu_univ_elem_exp_conv_typ; [exact Hgl | apply HElEq; exact HEl' | ].
    eapply wf_exp_eq_sym. exact Hk. }
  pose proof (glu_ctx_extend _ _ _ _ _ _ _ _ _ _ _ _ _ HA Hg Ha Hgl HP HEl) as Hcx.
  pose proof (glu_ctx_extend _ _ _ _ _ _ _ _ _ _ _ _ _ HA' Hg Ha' Hgl' HP' HEl') as Hcx'.
  destruct (h6_typ_glu _ _ _ _ _ _ gB Hcx) as (m1 & R1 & P1 & El1 & Hm1 & Hg1 & HP1).
  destruct (h6_typ_glu _ _ _ _ _ _ gB' Hcx') as (m2 & R2 & P2 & El2 & Hm2 & Hg2 & HP2).
  assert (m1 = b) by (eapply eval_exp_det; eassumption). subst m1.
  assert (m2 = b') by (eapply eval_exp_det; eassumption). subst m2.
  destruct (glu_univ_elem_unique _ _ _ _ _ _ _ _ _ Hg1 HglB) as (_ & HPe1 & _).
  destruct (glu_univ_elem_unique _ _ _ _ _ _ _ _ _ Hg2 HglB') as (_ & HPe2 & _).
  repeat split.
  - apply HPe1. exact HP1.
  - apply HPe2. exact HP2.
  - intros M m HE.
    destruct sB as [_ sB]. destruct (sB _ _ _ Hcx') as (i1 & Ra & Pa & Ea & a1 & i2 & Rb & Pb & Eb & a2 & Hea & Heb & Gea & Geb & Hinc).
    assert (a1 = b) by (eapply eval_exp_det; eassumption). subst a1.
    assert (a2 = b') by (eapply eval_exp_det; eassumption). subst a2.
    destruct (glu_univ_elem_unique _ _ _ _ _ _ _ _ _ Gea HglB) as (_ & _ & HE1).
    destruct (glu_univ_elem_unique _ _ _ _ _ _ _ _ _ Geb HglB') as (_ & _ & HE2).
    apply HE2. apply Hinc. apply HE1. exact HE.
Qed.

(* ============ subtyping: pi ============ *)
Lemma glu_wf_subtyp_pi :
  `( glu_exp Γ A {{{ Type@i }}} ->
     glu_exp Γ A' {{{ Type@i }}} ->
     {{ Γ ⊢ A ≈ A' : Type@i }} ->
     glu_exp {{{ Γ, A }}} B {{{ Type@i }}} ->
     glu_exp {{{ Γ, A' }}} B' {{{ Type@i }}} ->
     glu_subtyp {{{ Γ, A' }}} B B' ->
     glu_subtyp Γ {{{ Π A B }}} {{{ Π A' B' }}} ).
Proof.
  intros * gA gA' eqA gB gB' sB.
  pose proof (glu_exp_wf _ _ _ gA) as HA. pose proof (glu_exp_wf _ _ _ gA') as HA'.
  pose proof (glu_exp_wf _ _ _ gB) as HB. pose proof (glu_exp_wf _ _ _ gB') as HB'.
  assert (Hsyn : {{ Γ ⊢ Π A B ⊆ Π A' B' }}) by (eapply wf_subtyp_pi; try eassumption; apply sB).
  split; [exact Hsyn | ].
  intros Δ σ ρ Hg.
  pose proof (glu_ctx_ctx_rel _ _ _ _ Hg) as Hr.
  pose proof (glu_ctx_sub _ _ _ _ Hg) as Hσ.
  destruct (h6_typ_glu _ _ _ _ _ _ gA Hg) as (a & R & P & El & Ha & Hgl & HP).
  destruct (h6_typ_glu _ _ _ _ _ _ gA' Hg) as (a' & R' & P' & El' & Ha' & Hgl' & HP').
  destruct (h6_sem_typ_eq _ _ _ _ _ eqA Hr) as (a0 & a0' & Rr & Ha0 & Ha0' & Hper).
  assert (a0 = a) by (eapply eval_exp_det; eassumption). subst a0.
  assert (a0' = a') by (eapply eval_exp_det; eassumption). subst a0'.
  destruct (glu_univ_elem_per_univ _ _ _ _ Hper _ _ _ _ Hgl _ _ _ _ Hgl') as (HPeq & HElEq).
  assert (HΠ : {{ Γ ⊢ Π A B : Type@i }}) by (eapply wf_pi; eassumption).
  assert (HΠ' : {{ Γ ⊢ Π A' B' : Type@i }}) by (eapply wf_pi; eassumption).
  assert (Hp : {{ ⟦ Π A B ⟧ ρ ↘ ^(d_pi a ρ B) }}) by (constructor; exact Ha).
  assert (Hp' : {{ ⟦ Π A' B' ⟧ ρ ↘ ^(d_pi a' ρ B') }}) by (constructor; exact Ha').
  destruct (h6_sem_typ _ _ _ _ HΠ Hr) as (p & Rp & Hp0 & Hperp).
  assert (p = d_pi a ρ B) by (eapply eval_exp_det; eassumption). subst p.
  destruct (h6_sem_typ _ _ _ _ HΠ' Hr) as (p & Rp' & Hp0' & Hperp').
  assert (p = d_pi a' ρ B') by (eapply eval_exp_det; eassumption). subst p.
  destruct (glu_univ_elem_pi_intro _ _ _ _ _ _ _ _ Hperp Hgl) as (P1 & El1 & OR0 & OP & OEl & Hex & Hfam0 & Hg1 & HP1 & HEl1).
  assert (Hfam : forall c, R c c -> exists b OR, {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ glu_univ_elem i OR (OP c) (OEl c) b)
    by (intros c hc; destruct (Hex c hc) as [b hb]; exists b, (OR0 c); split; [exact hb | apply Hfam0; assumption]).
  destruct (glu_univ_elem_pi_intro _ _ _ _ _ _ _ _ Hperp' Hgl') as (P1' & El1' & OR0' & OP' & OEl' & Hex' & Hfam0' & Hg1' & HP1' & HEl1').
  assert (Hfam' : forall c, R' c c -> exists b OR, {{ ⟦ B' ⟧ ρ ↦ c ↘ b }} /\ glu_univ_elem i OR (OP' c) (OEl' c) b)
    by (intros c hc; destruct (Hex' c hc) as [b hb]; exists b, (OR0' c); split; [exact hb | apply Hfam0'; assumption]).
  (* the family comparison at every Kripke extension *)
  assert (Hft : forall Δ' τ N c, {{ Δ' ⊢w τ : Δ }} -> El' Δ' N {{{ A'[σ][τ] }}} c ->
            exists OR OR', OP c Δ' {{{ B[σ∘τ,,N] }}} /\ OP' c Δ' {{{ B'[σ∘τ,,N] }}} /\
              (forall M m, OEl c Δ' M {{{ B[σ∘τ,,N] }}} m -> OEl' c Δ' M {{{ B'[σ∘τ,,N] }}} m) /\
              {{ Δ' ⊢ N : A'[σ∘τ] }} /\ exists b b' j j', {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ ↦ c ↘ b' }} /\
                 glu_univ_elem j OR (OP c) (OEl c) b /\ glu_univ_elem j' OR' (OP' c) (OEl' c) b').
  { intros Δ' τ N c Hw HN.
    pose proof (weakening_sub _ _ _ Hw) as Hτ.
    pose proof (glu_ctx_mono _ _ _ _ _ _ Hg Hw) as Hg''.
    assert (HPa : P Δ' {{{ A[σ∘τ] }}}).
    { eapply (glu_univ_elem_typ_conv _ _ _ _ _ _ {{{ A[σ][τ] }}}); [exact Hgl | eapply glu_univ_elem_typ_mono; eassumption | ].
      eapply h6_ty_sub_comp_sym; eassumption. }
    assert (HP'a : P' Δ' {{{ A'[σ∘τ] }}}).
    { eapply (glu_univ_elem_typ_conv _ _ _ _ _ _ {{{ A'[σ][τ] }}}); [exact Hgl' | eapply glu_univ_elem_typ_mono; eassumption | ].
      eapply h6_ty_sub_comp_sym; eassumption. }
    assert (HNe : El' Δ' N {{{ A'[σ∘τ] }}} c).
    { eapply glu_univ_elem_exp_conv_typ; [exact Hgl' | exact HN | ].
      eapply h6_ty_sub_comp_sym; eassumption. }
    destruct (Hfam c (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ Hgl (proj2 (HElEq _ _ _ _) HN))) as (b & OR & HbB & HglB).
    destruct (Hfam' c (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ Hgl' HN)) as (b' & OR' & HbB' & HglB').
    pose proof (h6_fam _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA HA' gB gB' sB Hg'' Ha Ha' Hgl Hgl' Hper HPa HP'a HNe
                  _ _ _ _ _ HbB HglB _ _ _ _ _ HbB' HglB') as (X & Y & Z).
    exists OR, OR'. repeat split; try assumption.
    - eapply glu_univ_elem_elem_typ; [exact Hgl' | exact HNe].
    - exists b, b', i, i. repeat split; assumption. }
  exists i, Rp, P1, El1, (d_pi a ρ B), i, Rp', P1', El1', (d_pi a' ρ B').
  refine (conj Hp (conj Hp' (conj Hg1 (conj Hg1' _)))).
  intros M m HE. apply HEl1 in HE. apply HEl1'.
  unfold pi_glu_exp_pred in HE |- *.
  destruct HE as (HM & HRm & k & A1 & B1 & Hdata & Happ).
  unfold pi_sigma_data in Hdata. destruct Hdata as (HA1 & HB1 & Heq1 & Hkrip).
  assert (HsA' : {{ Δ ⊢ A'[σ] : Type@i }}) by (eapply h6_typ_sub; eassumption).
  assert (Hq : {{ Δ, A'[σ] ⊢s q σ : Γ, A' }}) by (eapply h6_sub_q; eassumption).
  refine (conj _ (conj _ _)).
  - eapply wf_exp_subtyp; [exact HM | eapply h6_typ_sub; eassumption | eapply h6_subtyp_sub; eassumption].
  - eapply h6_sub_R; [exact Hsyn | exact Hr | exact Hp | exact Hp' | | | exact HRm].
    + eapply glu_univ_elem_per; exact Hg1.
    + eapply glu_univ_elem_per; exact Hg1'.
  - exists i, {{{ A'[σ] }}}, {{{ B'[q σ] }}}.
    split.
    + unfold pi_sigma_data. refine (conj HsA' (conj _ (conj _ _))).
      * eapply h6_typ_sub; eassumption.
      * eapply wf_exp_eq_pi_sub; eassumption.
      * intros Δ' τ Hw.
        pose proof (weakening_sub _ _ _ Hw) as Hτ.
        split.
        -- eapply glu_univ_elem_typ_mono; eassumption.
        -- intros N c HN.
           destruct (Hft _ _ _ _ Hw HN) as (OR & OR' & X & Y & Z & HNt & b & b' & j & j' & Hb & Hb' & Hglb & Hglb').
           eapply glu_univ_elem_typ_conv; [exact Hglb' | exact Y | ].
           exact (h6_ext_eq Δ' τ Δ σ {{{ σ∘τ }}} Γ A' B' N i Hτ Hσ (sub_eq_refl _ _ _ (wf_sub_compose _ _ _ _ _ Hτ Hσ)) HA' HB' HNt).
    + intros Δ' τ N c Hw HN.
      pose proof (weakening_sub _ _ _ Hw) as Hτ.
      destruct (Hft _ _ _ _ Hw HN) as (OR & OR' & X & Y & Z & HNt & b & b' & j & j' & Hb & Hb' & Hglb & Hglb').
      destruct (Hkrip _ _ Hw) as [HPA1 HOP1].
      assert (HP'a : P' Δ' {{{ A'[σ][τ] }}}) by (eapply glu_univ_elem_typ_mono; eassumption).
      destruct (glu_univ_elem_typ_per_conv _ _ _ _ Δ' _ _ Hper _ _ _ _ Hgl _ _ _ _ Hgl' HPA1 HP'a) as [k1 Hk1].
      assert (HN1 : El Δ' N {{{ A1[τ] }}} c).
      { eapply glu_univ_elem_exp_conv_typ; [exact Hgl | apply HElEq; exact HN | ].
        eapply wf_exp_eq_sym. exact Hk1. }
      destruct (Happ _ _ _ _ Hw HN1) as (r & Happr & HOEl).
      pose proof (HOP1 _ _ HN1) as HOP1'.
      destruct (glu_univ_elem_typ_per_conv _ _ _ _ Δ' {{{ B1[τ,,N] }}} {{{ B[σ∘τ,,N] }}}
                  (glu_univ_elem_per _ _ _ _ _ Hglb) _ _ _ _ Hglb _ _ _ _ Hglb HOP1' X) as [k2 Hk2].
      assert (HOEl2 : OEl c Δ' {{{ M[τ] N }}} {{{ B[σ∘τ,,N] }}} r)
        by (eapply glu_univ_elem_exp_conv_typ; eassumption).
      exists r. split; [exact Happr | ].
      eapply glu_univ_elem_exp_conv_typ; [exact Hglb' | apply Z; exact HOEl2 | ].
           exact (h6_ext_eq Δ' τ Δ σ {{{ σ∘τ }}} Γ A' B' N i Hτ Hσ (sub_eq_refl _ _ _ (wf_sub_compose _ _ _ _ _ Hτ Hσ)) HA' HB' HNt).
Qed.

(* ============ subtyping: sigma ============ *)
Lemma glu_wf_subtyp_sigma :
  `( glu_exp Γ A {{{ Type@i }}} ->
     glu_exp Γ A' {{{ Type@i }}} ->
     {{ Γ ⊢ A ≈ A' : Type@i }} ->
     glu_exp {{{ Γ, A }}} B {{{ Type@i }}} ->
     glu_exp {{{ Γ, A' }}} B' {{{ Type@i }}} ->
     glu_subtyp {{{ Γ, A' }}} B B' ->
     glu_subtyp Γ {{{ Σ A B }}} {{{ Σ A' B' }}} ).
Proof.
  intros * gA gA' eqA gB gB' sB.
  pose proof (glu_exp_wf _ _ _ gA) as HA. pose proof (glu_exp_wf _ _ _ gA') as HA'.
  pose proof (glu_exp_wf _ _ _ gB) as HB. pose proof (glu_exp_wf _ _ _ gB') as HB'.
  assert (Hsyn : {{ Γ ⊢ Σ A B ⊆ Σ A' B' }}) by (eapply wf_subtyp_sigma; try eassumption; apply sB).
  split; [exact Hsyn | ].
  intros Δ σ ρ Hg.
  pose proof (glu_ctx_ctx_rel _ _ _ _ Hg) as Hr.
  pose proof (glu_ctx_sub _ _ _ _ Hg) as Hσ.
  destruct (h6_typ_glu _ _ _ _ _ _ gA Hg) as (a & R & P & El & Ha & Hgl & HP).
  destruct (h6_typ_glu _ _ _ _ _ _ gA' Hg) as (a' & R' & P' & El' & Ha' & Hgl' & HP').
  destruct (h6_sem_typ_eq _ _ _ _ _ eqA Hr) as (a0 & a0' & Rr & Ha0 & Ha0' & Hper).
  assert (a0 = a) by (eapply eval_exp_det; eassumption). subst a0.
  assert (a0' = a') by (eapply eval_exp_det; eassumption). subst a0'.
  destruct (glu_univ_elem_per_univ _ _ _ _ Hper _ _ _ _ Hgl _ _ _ _ Hgl') as (HPeq & HElEq).
  assert (HΣ : {{ Γ ⊢ Σ A B : Type@i }}) by (eapply wf_sigma; eassumption).
  assert (HΣ' : {{ Γ ⊢ Σ A' B' : Type@i }}) by (eapply wf_sigma; eassumption).
  assert (Hp : {{ ⟦ Σ A B ⟧ ρ ↘ ^(d_sigma a ρ B) }}) by (constructor; exact Ha).
  assert (Hp' : {{ ⟦ Σ A' B' ⟧ ρ ↘ ^(d_sigma a' ρ B') }}) by (constructor; exact Ha').
  destruct (h6_sem_typ _ _ _ _ HΣ Hr) as (p & Rp & Hp0 & Hperp).
  assert (p = d_sigma a ρ B) by (eapply eval_exp_det; eassumption). subst p.
  destruct (h6_sem_typ _ _ _ _ HΣ' Hr) as (p & Rp' & Hp0' & Hperp').
  assert (p = d_sigma a' ρ B') by (eapply eval_exp_det; eassumption). subst p.
  destruct (glu_univ_elem_sigma_intro _ _ _ _ _ _ _ _ Hperp Hgl) as (P1 & El1 & OR0 & OP & OEl & Hex & Hfam0 & Hg1 & HP1 & HEl1).
  assert (Hfam : forall c, R c c -> exists b OR, {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ glu_univ_elem i OR (OP c) (OEl c) b)
    by (intros c hc; destruct (Hex c hc) as [b hb]; exists b, (OR0 c); split; [exact hb | apply Hfam0; assumption]).
  destruct (glu_univ_elem_sigma_intro _ _ _ _ _ _ _ _ Hperp' Hgl') as (P1' & El1' & OR0' & OP' & OEl' & Hex' & Hfam0' & Hg1' & HP1' & HEl1').
  assert (Hfam' : forall c, R' c c -> exists b OR, {{ ⟦ B' ⟧ ρ ↦ c ↘ b }} /\ glu_univ_elem i OR (OP' c) (OEl' c) b)
    by (intros c hc; destruct (Hex' c hc) as [b hb]; exists b, (OR0' c); split; [exact hb | apply Hfam0'; assumption]).
  (* the family comparison at every Kripke extension *)
  assert (Hft : forall Δ' τ N c, {{ Δ' ⊢w τ : Δ }} -> El' Δ' N {{{ A'[σ][τ] }}} c ->
            exists OR OR', OP c Δ' {{{ B[σ∘τ,,N] }}} /\ OP' c Δ' {{{ B'[σ∘τ,,N] }}} /\
              (forall M m, OEl c Δ' M {{{ B[σ∘τ,,N] }}} m -> OEl' c Δ' M {{{ B'[σ∘τ,,N] }}} m) /\
              {{ Δ' ⊢ N : A'[σ∘τ] }} /\ exists b b' j j', {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ ↦ c ↘ b' }} /\
                 glu_univ_elem j OR (OP c) (OEl c) b /\ glu_univ_elem j' OR' (OP' c) (OEl' c) b').
  { intros Δ' τ N c Hw HN.
    pose proof (weakening_sub _ _ _ Hw) as Hτ.
    pose proof (glu_ctx_mono _ _ _ _ _ _ Hg Hw) as Hg''.
    assert (HPa : P Δ' {{{ A[σ∘τ] }}}).
    { eapply (glu_univ_elem_typ_conv _ _ _ _ _ _ {{{ A[σ][τ] }}}); [exact Hgl | eapply glu_univ_elem_typ_mono; eassumption | ].
      eapply h6_ty_sub_comp_sym; eassumption. }
    assert (HP'a : P' Δ' {{{ A'[σ∘τ] }}}).
    { eapply (glu_univ_elem_typ_conv _ _ _ _ _ _ {{{ A'[σ][τ] }}}); [exact Hgl' | eapply glu_univ_elem_typ_mono; eassumption | ].
      eapply h6_ty_sub_comp_sym; eassumption. }
    assert (HNe : El' Δ' N {{{ A'[σ∘τ] }}} c).
    { eapply glu_univ_elem_exp_conv_typ; [exact Hgl' | exact HN | ].
      eapply h6_ty_sub_comp_sym; eassumption. }
    destruct (Hfam c (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ Hgl (proj2 (HElEq _ _ _ _) HN))) as (b & OR & HbB & HglB).
    destruct (Hfam' c (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ Hgl' HN)) as (b' & OR' & HbB' & HglB').
    pose proof (h6_fam _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA HA' gB gB' sB Hg'' Ha Ha' Hgl Hgl' Hper HPa HP'a HNe
                  _ _ _ _ _ HbB HglB _ _ _ _ _ HbB' HglB') as (X & Y & Z).
    exists OR, OR'. repeat split; try assumption.
    - eapply glu_univ_elem_elem_typ; [exact Hgl' | exact HNe].
    - exists b, b', i, i. repeat split; assumption. }
  exists i, Rp, P1, El1, (d_sigma a ρ B), i, Rp', P1', El1', (d_sigma a' ρ B').
  refine (conj Hp (conj Hp' (conj Hg1 (conj Hg1' _)))).
  intros M m HE. apply HEl1 in HE. apply HEl1'.
  unfold sigma_glu_exp_pred in HE |- *.
  destruct HE as (HM & HRm & k & A1 & B1 & Hdata & m1 & m2 & Hm1 & Hm2 & HI & HO).
  unfold pi_sigma_data in Hdata. destruct Hdata as (HA1 & HB1 & Heq1 & Hkrip).
  assert (HsA' : {{ Δ ⊢ A'[σ] : Type@i }}) by (eapply h6_typ_sub; eassumption).
  assert (Hq : {{ Δ, A'[σ] ⊢s q σ : Γ, A' }}) by (eapply h6_sub_q; eassumption).
  destruct (presup_sub _ _ _ Hσ) as [HΔ _].
  refine (conj _ (conj _ _)).
  - eapply wf_exp_subtyp; [exact HM | eapply h6_typ_sub; eassumption | eapply h6_subtyp_sub; eassumption].
  - eapply h6_sub_R; [exact Hsyn | exact Hr | exact Hp | exact Hp' | | | exact HRm].
    + eapply glu_univ_elem_per; exact Hg1.
    + eapply glu_univ_elem_per; exact Hg1'.
  - exists i, {{{ A'[σ] }}}, {{{ B'[q σ] }}}.
    refine (conj _ _).
    + unfold pi_sigma_data. refine (conj HsA' (conj _ (conj _ _))).
      * eapply h6_typ_sub; eassumption.
      * eapply wf_exp_eq_sigma_sub; eassumption.
      * intros Δ' τ Hw.
        pose proof (weakening_sub _ _ _ Hw) as Hτ.
        split.
        -- eapply glu_univ_elem_typ_mono; eassumption.
        -- intros N c HN.
           destruct (Hft _ _ _ _ Hw HN) as (OR & OR' & X & Y & Z & HNt & b & b' & j & j' & Hb & Hb' & Hglb & Hglb').
           eapply glu_univ_elem_typ_conv; [exact Hglb' | exact Y | ].
           exact (h6_ext_eq Δ' τ Δ σ {{{ σ∘τ }}} Γ A' B' N i Hτ Hσ (sub_eq_refl _ _ _ (wf_sub_compose _ _ _ _ _ Hτ Hσ)) HA' HB' HNt).
    + pose proof (glu_univ_elem_elem_typ_pred _ _ _ _ _ _ _ _ _ Hgl HI) as HPA1.
      destruct (glu_univ_elem_typ_per_conv _ _ _ _ Δ _ _ Hper _ _ _ _ Hgl _ _ _ _ Hgl' HPA1 HP') as [k1 Hk1].
      assert (HI1 : El Δ {{{ fst M }}} {{{ A'[σ] }}} m1).
      { eapply glu_univ_elem_exp_conv_typ; eassumption. }
      assert (HI' : El' Δ {{{ fst M }}} {{{ A'[σ] }}} m1) by (apply HElEq; exact HI1).
      destruct (Hfam m1 (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ Hgl HI1)) as (b & OR & HbB & HglB).
      destruct (Hfam' m1 (glu_univ_elem_elem_per _ _ _ _ _ _ _ _ _ Hgl' HI')) as (b' & OR' & HbB' & HglB').
      pose proof (h6_fam _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA HA' gB gB' sB Hg Ha Ha' Hgl Hgl' Hper HP HP' HI'
                    _ _ _ _ _ HbB HglB _ _ _ _ _ HbB' HglB') as (X & Y & Z).
      pose proof (glu_univ_elem_elem_typ_pred _ _ _ _ _ _ _ _ _ HglB HO) as HOP1.
      destruct (glu_univ_elem_typ_per_conv _ _ _ _ Δ {{{ B1[Id,,fst M] }}} {{{ B[σ,,fst M] }}}
                  (glu_univ_elem_per _ _ _ _ _ HglB) _ _ _ _ HglB _ _ _ _ HglB HOP1 X) as [k2 Hk2].
      assert (HO2 : OEl m1 Δ {{{ snd M }}} {{{ B[σ,,fst M] }}} m2)
        by (eapply glu_univ_elem_exp_conv_typ; eassumption).
      pose proof (glu_univ_elem_elem_typ _ _ _ _ _ _ _ _ _ Hgl' HI') as HNt.
      exists m1, m2. refine (conj Hm1 (conj Hm2 (conj HI' _))).
      eapply glu_univ_elem_exp_conv_typ; [exact HglB' | apply Z; exact HO2 | ].
      exact (h6_ext_eq Δ {{{ Id }}} Δ σ σ Γ A' B' {{{ fst M }}} i (wf_sub_id _ HΔ) Hσ
               (wf_sub_eq_sym _ _ _ _ (wf_sub_eq_id_compose_left _ _ _ Hσ)) HA' HB' HNt).
Qed.

(* ======== GlueMainReal.v ======== *)
(* Assembly of the fundamental theorem of glue from the case lemmas (team GA). *)
From Stdlib Require Import Lia List Relations.Relation_Definitions.
Generalizable All Variables.

Scheme glu_wf_ctx_ind := Induction for wf_ctx Sort Prop
with glu_wf_ctx_sub_ind := Induction for wf_ctx_sub Sort Prop
with glu_wf_exp_ind := Induction for wf_exp Sort Prop
with glu_wf_sub_ind := Induction for wf_sub Sort Prop
with glu_wf_exp_eq_ind := Induction for wf_exp_eq Sort Prop
with glu_wf_sub_eq_ind := Induction for wf_sub_eq Sort Prop
with glu_wf_subtyp_ind := Induction for wf_subtyp Sort Prop.
Combined Scheme glu_wf_mut_ind from glu_wf_ctx_ind, glu_wf_ctx_sub_ind, glu_wf_exp_ind, glu_wf_sub_ind,
  glu_wf_exp_eq_ind, glu_wf_sub_eq_ind, glu_wf_subtyp_ind.

#[local] Ltac glu_syn :=
  first [ eassumption
        | (eapply glu_exp_wf; eassumption)
        | (eapply glu_sub_wf; eassumption)
        | (eapply glu_subtyp_wf; eassumption)
        | (eapply glu_ctx_subtyp_wf; eassumption) ].

Theorem glue_fundamental :
  (forall Γ, wf_ctx Γ -> wf_ctx Γ) /\
  (forall Γ Γ', wf_ctx_sub Γ Γ' -> glu_ctx_subtyp Γ Γ') /\
  (forall Γ A M, wf_exp Γ A M -> glu_exp Γ M A) /\
  (forall Γ Δ σ, wf_sub Γ Δ σ -> glu_sub Γ σ Δ) /\
  (forall Γ A M M', wf_exp_eq Γ A M M' -> wf_exp_eq Γ A M M') /\
  (forall Γ Δ σ σ', wf_sub_eq Γ Δ σ σ' -> wf_sub_eq Γ Δ σ σ') /\
  (forall Γ A A', wf_subtyp Γ A A' -> glu_subtyp Γ A A').
Proof.
  apply glu_wf_mut_ind;
  [
  exact wf_ctx_empty
  |
  intros; eapply wf_ctx_extend; glu_syn
  |
  intros; solve [ eapply glu_wf_ctx_sub_empty; glu_syn ]
  |
  intros; solve [ eapply glu_wf_ctx_sub_extend; glu_syn ]
  |
  intros; solve [ eapply glu_wf_typ; glu_syn ]
  |
  intros; solve [ eapply glu_wf_nat; glu_syn ]
  |
  intros; solve [ eapply glu_wf_zero; glu_syn ]
  |
  intros; solve [ eapply glu_wf_succ; glu_syn ]
  |
  intros; solve [ eapply glu_wf_natrec; glu_syn ]
  |
  intros; solve [ eapply glu_wf_pi; glu_syn ]
  |
  intros; solve [ eapply glu_wf_fn; glu_syn ]
  |
  intros; solve [ eapply glu_wf_app; glu_syn ]
  |
  intros; solve [ eapply glu_wf_sigma; glu_syn ]
  |
  intros; solve [ eapply glu_wf_pair; glu_syn ]
  |
  intros; solve [ eapply glu_wf_fst; glu_syn ]
  |
  intros; solve [ eapply glu_wf_snd; glu_syn ]
  |
  intros; solve [ eapply glu_wf_vlookup; glu_syn ]
  |
  intros; solve [ eapply glu_wf_eq; glu_syn ]
  |
  intros; solve [ eapply glu_wf_refl; glu_syn ]
  |
  intros; solve [ eapply glu_wf_eqrec; glu_syn ]
  |
  intros; solve [ eapply glu_wf_exp_sub; glu_syn ]
  |
  intros; solve [ eapply glu_wf_exp_subtyp; glu_syn ]
  |
  intros; solve [ eapply glu_wf_sub_id; glu_syn ]
  |
  intros; solve [ eapply glu_wf_sub_weaken; glu_syn ]
  |
  intros; solve [ eapply glu_wf_sub_compose; glu_syn ]
  |
  intros; solve [ eapply glu_wf_sub_extend; glu_syn ]
  |
  intros; solve [ eapply glu_wf_sub_subtyp; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_typ_sub; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_nat_sub; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_zero_sub; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_succ_sub; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_succ_cong; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_natrec_cong; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_natrec_sub; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_nat_beta_zero; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_nat_beta_succ; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_pi_sub; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_pi_cong; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_fn_cong; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_fn_sub; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_app_cong; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_app_sub; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_pi_beta; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_pi_eta; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_sigma_sub; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_sigma_cong; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_pair_cong; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_pair_sub; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_fst_cong; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_fst_sub; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_snd_cong; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_snd_sub; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_fst_beta; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_snd_beta; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_sigma_eta; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_eq_sub; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_refl_sub; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_eqrec_sub; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_eq_cong; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_refl_cong; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_eqrec_cong; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_eqrec_beta; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_var; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_var_0_sub; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_var_S_sub; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_var_weaken; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_sub_cong; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_sub_id; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_sub_compose; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_subtyp; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_sym; glu_syn ]
  |
  intros; solve [ eapply wf_exp_eq_trans; glu_syn ]
  |
  intros; solve [ eapply wf_sub_eq_id; glu_syn ]
  |
  intros; solve [ eapply wf_sub_eq_weaken; glu_syn ]
  |
  intros; solve [ eapply wf_sub_eq_compose_cong; glu_syn ]
  |
  intros; solve [ eapply wf_sub_eq_extend_cong; glu_syn ]
  |
  intros; solve [ eapply wf_sub_eq_id_compose_right; glu_syn ]
  |
  intros; solve [ eapply wf_sub_eq_id_compose_left; glu_syn ]
  |
  intros; solve [ eapply wf_sub_eq_compose_assoc; glu_syn ]
  |
  intros; solve [ eapply wf_sub_eq_extend_compose; glu_syn ]
  |
  intros; solve [ eapply wf_sub_eq_p_extend; glu_syn ]
  |
  intros; solve [ eapply wf_sub_eq_extend; glu_syn ]
  |
  intros; solve [ eapply wf_sub_eq_sym; glu_syn ]
  |
  intros; solve [ eapply wf_sub_eq_trans; glu_syn ]
  |
  intros; solve [ eapply wf_sub_eq_subtyp; glu_syn ]
  |
  intros; solve [ eapply glu_wf_subtyp_refl; glu_syn ]
  |
  intros; solve [ eapply glu_wf_subtyp_trans; glu_syn ]
  |
  intros; solve [ eapply glu_wf_subtyp_univ; glu_syn ]
  |
  intros; solve [ eapply glu_wf_subtyp_pi; glu_syn ]
  |
  intros; solve [ eapply glu_wf_subtyp_sigma; glu_syn ]
  ].
Qed.

Corollary glue_fundamental_exp : forall Γ M A, {{ Γ ⊢ M : A }} -> glu_exp Γ M A.
Proof. intros. exact (proj1 (proj2 (proj2 glue_fundamental)) _ _ _ H). Qed.
Corollary glue_fundamental_sub : forall Γ σ Δ, {{ Γ ⊢s σ : Δ }} -> glu_sub Γ σ Δ.
Proof. intros. exact (proj1 (proj2 (proj2 (proj2 glue_fundamental))) _ _ _ H). Qed.
Corollary glue_fundamental_subtyp : forall Γ A A', {{ Γ ⊢ A ⊆ A' }} -> glu_subtyp Γ A A'.
Proof. intros. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 glue_fundamental))))) _ _ _ H). Qed.

(* the identity substitution is glued with the initial environment *)
Lemma glu_ctx_init : forall Γ ρ, {{ ⊢ Γ }} -> initial_env Γ ρ -> glu_ctx Γ {{{ Id }}} Γ ρ.
Proof.
  intros Γ ρ Hwf Hinit. induction Hinit.
  - apply glu_ctx_nil. apply wf_sub_id. assumption.
  - destruct (wf_ctx_extend_inv _ _ Hwf) as [HΓ [k HA]].
    pose proof (IHHinit HΓ) as IH.
    destruct (glue_fundamental_exp _ _ _ HA) as [_ HA'].
    destruct (HA' _ _ _ IH) as (i & R & P & El & a0 & m & Ha0 & Hm & HG & HEl).
    inversion Ha0; subst a0.
    assert (m = a) by (eapply eval_exp_det; eassumption); subst m.
    apply glu_univ_elem_univ_inv in HG as (Hlt & HR & HP & HE).
    apply HE in HEl as (_ & _ & _ & R' & P' & El' & HG' & HP'' & _).
    eapply glu_ctx_snoc; eassumption.
Qed.

Theorem glue_soundness : forall Γ M A, {{ Γ ⊢ M : A }} -> exists W, nbe Γ M A W /\ {{ Γ ⊢ M ≈ W : A }}.
Proof.
  intros Γ M A H.
  destruct (presup_exp _ _ _ H) as [Hwf [k HA]].
  destruct (initial_env_exists Γ ((proj1 completeness_fundamental) _ Hwf)) as (ρ & Hinit & _).
  pose proof (glu_ctx_init _ _ Hwf Hinit) as Hglu.
  destruct (glue_fundamental_exp _ _ _ H) as [_ HM].
  destruct (HM _ _ _ Hglu) as (i & R & P & El & a & m & Ha & Hm & HG & HEl).
  destruct (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ _ HG HEl) as (W & HW & Heq).
  exists W. split.
  - econstructor; eassumption.
  - assert (HAid : {{ Γ ⊢ A[Id] ≈ A : Type@k }}) by (apply wf_exp_eq_sub_id; assumption).
    assert (HMid : {{ Γ ⊢ M[Id] ≈ M : A }}) by (apply wf_exp_eq_sub_id; assumption).
    eapply wf_exp_eq_trans.
    + apply wf_exp_eq_sym. exact HMid.
    + eapply exp_eq_conv; eassumption.
Qed.


(* ======== final theorem ======== *)
Theorem soundness : forall {Γ M A},
    {{ Γ ⊢ M : A }} ->
    exists W, nbe Γ M A W /\ {{ Γ ⊢ M ≈ W : A }}.
Proof.
  intros Γ M A H.
  exact (glue_soundness Γ M A H).
Qed.
