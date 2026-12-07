Require Import Qual.geq.
Require Import Qual.defeq.

From Stdlib Require Import Relations Arith Lia.

Set Implicit Arguments.



Unset Implicit Arguments.
Open Scope nat_scope.


(* ---------- basic locally nameless infrastructure ---------- *)

Fixpoint fv (t : tm) : atoms :=
  match t with
  | a_TyUnit => {}
  | a_TmUnit => {}
  | a_Pi _ A B => fv A \u fv B
  | a_Abs _ A b => fv A \u fv b
  | a_App a _ b => fv a \u fv b
  | a_Type _ => {}
  | a_Var_b _ => {}
  | a_Var_f x => {{x}}
  | a_Sum A B => fv A \u fv B
  | a_Inj1 a => fv a
  | a_Inj2 a => fv a
  | a_Case _ a b1 b2 => fv a \u fv b1 \u fv b2
  | a_WSigma _ A B => fv A \u fv B
  | a_WPair a _ b => fv a \u fv b
  | a_LetPair _ a b => fv a \u fv b
  | a_SSigma _ A B => fv A \u fv B
  | a_SPair a _ b => fv a \u fv b
  | a_Proj1 _ a => fv a
  | a_Proj2 _ a => fv a
  end.

Fixpoint wf (k : nat) (t : tm) : Prop :=
  match t with
  | a_TyUnit => True
  | a_TmUnit => True
  | a_Pi _ A B => wf k A /\ wf (S k) B
  | a_Abs _ A b => wf k A /\ wf (S k) b
  | a_App a _ b => wf k a /\ wf k b
  | a_Type _ => True
  | a_Var_b n => n < k
  | a_Var_f _ => True
  | a_Sum A B => wf k A /\ wf k B
  | a_Inj1 a => wf k a
  | a_Inj2 a => wf k a
  | a_Case _ a b1 b2 => wf k a /\ wf k b1 /\ wf k b2
  | a_WSigma _ A B => wf k A /\ wf (S k) B
  | a_WPair a _ b => wf k a /\ wf k b
  | a_LetPair _ a b => wf k a /\ wf (S k) b
  | a_SSigma _ A B => wf k A /\ wf (S k) B
  | a_SPair a _ b => wf k a /\ wf k b
  | a_Proj1 _ a => wf k a
  | a_Proj2 _ a => wf k a
  end.

Fixpoint subst (x : atom) (u : tm) (t : tm) : tm :=
  match t with
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_Pi q A B => a_Pi q (subst x u A) (subst x u B)
  | a_Abs q A b => a_Abs q (subst x u A) (subst x u b)
  | a_App a q b => a_App (subst x u a) q (subst x u b)
  | a_Type s => a_Type s
  | a_Var_b n => a_Var_b n
  | a_Var_f y => if y == x then u else a_Var_f y
  | a_Sum A B => a_Sum (subst x u A) (subst x u B)
  | a_Inj1 a => a_Inj1 (subst x u a)
  | a_Inj2 a => a_Inj2 (subst x u a)
  | a_Case q a b1 b2 => a_Case q (subst x u a) (subst x u b1) (subst x u b2)
  | a_WSigma q A B => a_WSigma q (subst x u A) (subst x u B)
  | a_WPair a q b => a_WPair (subst x u a) q (subst x u b)
  | a_LetPair q a b => a_LetPair q (subst x u a) (subst x u b)
  | a_SSigma q A B => a_SSigma q (subst x u A) (subst x u B)
  | a_SPair a q b => a_SPair (subst x u a) q (subst x u b)
  | a_Proj1 q a => a_Proj1 q (subst x u a)
  | a_Proj2 q a => a_Proj2 q (subst x u a)
  end.

Fixpoint close_rec (k : nat) (x : atom) (t : tm) : tm :=
  match t with
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_Pi q A B => a_Pi q (close_rec k x A) (close_rec (S k) x B)
  | a_Abs q A b => a_Abs q (close_rec k x A) (close_rec (S k) x b)
  | a_App a q b => a_App (close_rec k x a) q (close_rec k x b)
  | a_Type s => a_Type s
  | a_Var_b n => a_Var_b n
  | a_Var_f y => if y == x then a_Var_b k else a_Var_f y
  | a_Sum A B => a_Sum (close_rec k x A) (close_rec k x B)
  | a_Inj1 a => a_Inj1 (close_rec k x a)
  | a_Inj2 a => a_Inj2 (close_rec k x a)
  | a_Case q a b1 b2 => a_Case q (close_rec k x a) (close_rec k x b1) (close_rec k x b2)
  | a_WSigma q A B => a_WSigma q (close_rec k x A) (close_rec (S k) x B)
  | a_WPair a q b => a_WPair (close_rec k x a) q (close_rec k x b)
  | a_LetPair q a b => a_LetPair q (close_rec k x a) (close_rec (S k) x b)
  | a_SSigma q A B => a_SSigma q (close_rec k x A) (close_rec (S k) x B)
  | a_SPair a q b => a_SPair (close_rec k x a) q (close_rec k x b)
  | a_Proj1 q a => a_Proj1 q (close_rec k x a)
  | a_Proj2 q a => a_Proj2 q (close_rec k x a)
  end.

Fixpoint size (t : tm) : nat :=
  match t with
  | a_TyUnit => 1
  | a_TmUnit => 1
  | a_Pi _ A B => S (size A + size B)
  | a_Abs _ A b => S (size A + size b)
  | a_App a _ b => S (size a + size b)
  | a_Type _ => 1
  | a_Var_b _ => 1
  | a_Var_f _ => 1
  | a_Sum A B => S (size A + size B)
  | a_Inj1 a => S (size a)
  | a_Inj2 a => S (size a)
  | a_Case _ a b1 b2 => S (size a + size b1 + size b2)
  | a_WSigma _ A B => S (size A + size B)
  | a_WPair a _ b => S (size a + size b)
  | a_LetPair _ a b => S (size a + size b)
  | a_SSigma _ A B => S (size A + size B)
  | a_SPair a _ b => S (size a + size b)
  | a_Proj1 _ a => S (size a)
  | a_Proj2 _ a => S (size a)
  end.

Ltac ln_simp :=
  simpl; intros;
  repeat match goal with
    | [ H : _ /\ _ |- _ ] => destruct H
    | [ |- _ /\ _ ] => split
    end.

(* generic structural induction tactic: after induction, simplify and use IH *)
Ltac ind_t t := induction t; ln_simp.

Lemma wf_mono : forall t k, wf k t -> wf (S k) t.
Proof.
  intro t; induction t; ln_simp; try lia; eauto.
Qed.

Lemma wf_le : forall t k l, (k <= l)%nat -> wf k t -> wf l t.
  intros t k l H. induction H; auto using wf_mono.
Qed.

Ltac ltcase :=
  match goal with
  | [ |- context [lt_eq_lt_dec ?a ?b] ] => destruct (lt_eq_lt_dec a b) as [[?|?]|?]
  | [ H : context [lt_eq_lt_dec ?a ?b] |- _ ] => destruct (lt_eq_lt_dec a b) as [[?|?]|?]
  end.

Ltac atomcase :=
  match goal with
  | [ |- context [?y == ?x] ] => destruct (y == x); try simpl; try (match goal with [H : ?a <> ?a |- _] => exfalso; apply H; reflexivity end)
  end.

Hint Resolve notin_union : core.
Hint Extern 3 (le _ _) => lia : core.
Hint Extern 3 (lt _ _) => lia : core.
Ltac decomp_notin :=
  repeat match goal with
  | [ H : ?x `notin` union ?a ?b |- _ ] =>
      let H1 := fresh "Hn" in let H2 := fresh "Hn" in
      pose proof (notin_union_1 _ _ _ H) as H1; pose proof (notin_union_2 _ _ _ H) as H2; clear H
  end.


Lemma open_rec_wf_id : forall t k v, wf k t -> open_tm_wrt_tm_rec k v t = t.
Proof.
  intro t; induction t; ln_simp; try (f_equal; eauto; fail).
  ltcase; try lia; auto.
Qed.

Ltac pre := intros; simpl in *; decomp_notin;
  repeat match goal with H : _ /\ _ |- _ => destruct H end.

Ltac rec_t := multimatch goal with [ IH : forall _, _ |- _ ] => (eapply IH; first [ eassumption | lia | auto ]) end.

Ltac cong_t := try reflexivity; try (f_equal; rec_t; fail).

Lemma subst_fresh : forall t x u, x `notin` fv t -> subst x u t = t.
Proof.
  intro t; induction t; pre; cong_t.
  atomcase; auto. subst. exfalso. apply H. fsetdec.
Qed.

Lemma subst_open_rec : forall t x u v k, wf 0 u ->
  subst x u (open_tm_wrt_tm_rec k v t) = open_tm_wrt_tm_rec k (subst x u v) (subst x u t).
Proof.
  intro t; induction t; pre; cong_t.
  - ltcase; simpl; auto.
  - atomcase; simpl; auto. symmetry. apply open_rec_wf_id. eapply wf_le with (k := 0); [lia | auto].
Qed.

Hint Resolve wf_mono : core.

Lemma subst_intro : forall t x u k, x `notin` fv t ->
  open_tm_wrt_tm_rec k u t = subst x u (open_tm_wrt_tm_rec k (a_Var_f x) t).
Proof.
  intro t; induction t; pre; cong_t.
  - ltcase; simpl; auto. rewrite eq_dec_refl. auto.
  - atomcase; simpl; auto. subst. exfalso. apply H. fsetdec.
Qed.

Lemma fv_open_notin : forall t x u k, x `notin` fv t -> x `notin` fv u -> x `notin` fv (open_tm_wrt_tm_rec k u t).
Proof.
  intro t; induction t; pre; eauto 8. ltcase; simpl; auto.
Qed.

Lemma fv_open_sup : forall t x u k, x `notin` fv (open_tm_wrt_tm_rec k u t) -> x `notin` fv t.
Proof.
  intro t; induction t; pre; eauto 8.
Qed.

Lemma wf_open_rec : forall t j k c, (j <= k)%nat -> wf (S k) t -> wf k c -> wf k (open_tm_wrt_tm_rec j c t).
Proof.
  intro t; induction t; pre; try (rec_t; fail); try (ltcase; simpl; auto; lia).
  all: repeat split; try rec_t; auto.
Qed.

Lemma wf_open_inv : forall t k x, wf k (open_tm_wrt_tm_rec k (a_Var_f x) t) -> wf (S k) t.
Proof.
  intro t; induction t; pre.
  all: try (repeat split; try rec_t; auto; fail).
  - ltcase; simpl in *; auto; lia.
Qed.

Ltac wf_t := try (repeat split; try rec_t; auto; fail).

Lemma wf_subst : forall t k x u, wf k t -> wf k u -> wf k (subst x u t).
Proof.
  intro t; induction t; pre; wf_t.
  - atomcase; simpl; auto.
Qed.

Lemma open_close : forall t k x, wf k t -> open_tm_wrt_tm_rec k (a_Var_f x) (close_rec k x t) = t.
Proof.
  intro t; induction t; pre; cong_t.
  - ltcase; simpl; auto; lia.
  - atomcase; simpl; auto. subst. ltcase; auto; lia.
Qed.

Lemma fv_close : forall t k x, x `notin` fv (close_rec k x t).
Proof.
  intro t; induction t; pre; eauto 8.
  - atomcase; simpl; auto.
Qed.

Lemma close_open : forall t k x, wf (S k) t -> x `notin` fv t -> close_rec k x (open_tm_wrt_tm_rec k (a_Var_f x) t) = t.
Proof.
  intro t; induction t; pre; cong_t.
  - ltcase; simpl; auto; try lia. rewrite eq_dec_refl. simpl. subst. reflexivity.
  - atomcase; simpl; auto. subst. exfalso. apply H0. fsetdec.
Qed.

Lemma wf_close : forall t k x, wf k t -> wf (S k) (close_rec k x t).
Proof.
  intro t; induction t; pre; wf_t.
  - atomcase; simpl; auto.
Qed.

Lemma size_open : forall t k x, size (open_tm_wrt_tm_rec k (a_Var_f x) t) = size t.
Proof.
  intro t; induction t; pre; try reflexivity; try (repeat match goal with [ IH : forall _ _, size _ = size _ |- _ ] => rewrite IH end; reflexivity).
  - ltcase; simpl; auto.
Qed.

Open Scope nat_scope.

(* ---------- parallel reduction ---------- *)

Inductive par : tm -> tm -> Prop :=
 | par_TyUnit : par a_TyUnit a_TyUnit
 | par_TmUnit : par a_TmUnit a_TmUnit
 | par_Type : forall s, par (a_Type s) (a_Type s)
 | par_Var : forall x, par (a_Var_f x) (a_Var_f x)
 | par_Pi : forall L q A A' B B',
     par A A' ->
     (forall x, x `notin` L -> par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     par (a_Pi q A B) (a_Pi q A' B')
 | par_Abs : forall L q A A' b b',
     par A A' ->
     (forall x, x `notin` L -> par (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x))) ->
     par (a_Abs q A b) (a_Abs q A' b')
 | par_App : forall a a' q b b',
     par a a' -> par b b' -> par (a_App a q b) (a_App a' q b')
 | par_Sum : forall A A' B B',
     par A A' -> par B B' -> par (a_Sum A B) (a_Sum A' B')
 | par_Inj1 : forall a a', par a a' -> par (a_Inj1 a) (a_Inj1 a')
 | par_Inj2 : forall a a', par a a' -> par (a_Inj2 a) (a_Inj2 a')
 | par_Case : forall q a a' b1 b1' b2 b2',
     par a a' -> par b1 b1' -> par b2 b2' ->
     par (a_Case q a b1 b2) (a_Case q a' b1' b2')
 | par_WSigma : forall L q A A' B B',
     par A A' ->
     (forall x, x `notin` L -> par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     par (a_WSigma q A B) (a_WSigma q A' B')
 | par_WPair : forall a a' q b b',
     par a a' -> par b b' -> par (a_WPair a q b) (a_WPair a' q b')
 | par_LetPair : forall L q a a' b b',
     par a a' ->
     (forall x, x `notin` L -> par (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x))) ->
     par (a_LetPair q a b) (a_LetPair q a' b')
 | par_SSigma : forall L q A A' B B',
     par A A' ->
     (forall x, x `notin` L -> par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     par (a_SSigma q A B) (a_SSigma q A' B')
 | par_SPair : forall a a' q b b',
     par a a' -> par b b' -> par (a_SPair a q b) (a_SPair a' q b')
 | par_Proj1 : forall q a a', par a a' -> par (a_Proj1 q a) (a_Proj1 q a')
 | par_Proj2 : forall q a a', par a a' -> par (a_Proj2 q a) (a_Proj2 q a')
 | par_Beta : forall a q q' A' b' c c',
     par a (a_Abs q' A' b') -> par c c' ->
     par (a_App a q c) (open_tm_wrt_tm b' c')
 | par_Case1 : forall q a a' b1 b1' b2 b2',
     par a (a_Inj1 a') -> par b1 b1' -> par b2 b2' ->
     par (a_Case q a b1 b2) (a_App b1' q a')
 | par_Case2 : forall q a a' b1 b1' b2 b2',
     par a (a_Inj2 a') -> par b1 b1' -> par b2 b2' ->
     par (a_Case q a b1 b2) (a_App b2' q a')
 | par_Proj1B : forall q a q' a1' a2',
     par a (a_SPair a1' q' a2') ->
     par (a_Proj1 q a) a1'
 | par_Proj2B : forall q a q' a1' a2',
     par a (a_SPair a1' q' a2') ->
     par (a_Proj2 q a) a2'
 | par_LetPairB : forall L q a q' a1' a2' b b',
     par a (a_WPair a1' q' a2') ->
     (forall x, x `notin` L -> par (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x))) ->
     par (a_LetPair q a b) (a_App (open_tm_wrt_tm b' a1') q_Bot a2').

Hint Constructors par : core.

Lemma open_wf : forall B x, wf 0 (open_tm_wrt_tm B (a_Var_f x)) -> wf 1 B.
Proof. intros. apply wf_open_inv with (x := x). exact H. Qed.

Lemma open_wf0 : forall B u, wf 1 B -> wf 0 u -> wf 0 (open_tm_wrt_tm B u).
Proof. intros. unfold open_tm_wrt_tm. apply wf_open_rec; auto. Qed.

Lemma body_wf : forall L B B',
  (forall x, x `notin` L -> wf 0 (open_tm_wrt_tm B (a_Var_f x)) /\ wf 0 (open_tm_wrt_tm B' (a_Var_f x))) ->
  wf 1 B /\ wf 1 B'.
Proof.
  intros. pick fresh y for L. destruct (H y ltac:(auto)).
  split; eapply open_wf; eauto.
Qed.

Ltac body_wf_t :=
  repeat match goal with
  | [ H : forall x : atom, x `notin` ?L -> wf 0 _ /\ wf 0 _ |- _ ] =>
    let H' := fresh "Hb" in pose proof (body_wf _ _ _ H) as H'; clear H
  | [ H : _ /\ _ |- _ ] => destruct H
  end.

Lemma par_wf : forall a b, par a b -> wf 0 a /\ wf 0 b.
Proof.
  intros a b H. induction H; body_wf_t; simpl in *; body_wf_t.
  all: try (repeat split; auto; fail).
  all: repeat split; auto; try (apply open_wf0; auto; fail).
Qed.

Lemma size_open0 : forall B x, size (open_tm_wrt_tm B (a_Var_f x)) = size B.
Proof. intros. unfold open_tm_wrt_tm. apply size_open. Qed.

Lemma par_refl_n : forall n t, size t <= n -> wf 0 t -> par t t.
Proof.
  induction n; intros t Hs Hw.
  - destruct t; simpl in Hs; lia.
  - assert (IH : forall B x, size B <= n -> wf 1 B -> par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))).
    { intros. apply IHn. rewrite size_open0; auto. apply open_wf0; auto. simpl. auto. }
    destruct t; simpl in Hs, Hw; repeat match goal with H : _ /\ _ |- _ => destruct H end; try lia.
    all: try (econstructor; solve [ (apply IHn; [lia|assumption]) | (intros; apply IH; [lia|assumption]) | assumption ]).
  Unshelve. all: exact empty.
Qed.

Lemma par_refl : forall t, wf 0 t -> par t t.
Proof. intros. eapply par_refl_n; eauto. Qed.

Lemma subst_var_neq : forall (x y : tmvar) s, y <> x -> subst x s (a_Var_f y) = a_Var_f y.
Proof. intros. cbn [subst]. destruct (y == x); congruence. Qed.

Lemma open_subst_var : forall B x y s, y <> x -> wf 0 s ->
  open_tm_wrt_tm (subst x s B) (a_Var_f y) = subst x s (open_tm_wrt_tm B (a_Var_f y)).
Proof.
  intros. unfold open_tm_wrt_tm. rewrite subst_open_rec; auto.
  rewrite subst_var_neq; auto.
Qed.

Ltac bd := intros y Hy; rewrite !open_subst_var; try (first [fsetdec | assumption]);
  multimatch goal with [ H : forall x : atom, @?P x |- _ ] => (apply H; try fsetdec; auto) end.

Lemma par_subst : forall a a', par a a' -> forall u u' z, par u u' ->
  par (subst z u a) (subst z u' a').
Proof.
  intros a a' H. induction H; intros u u' z Hs; simpl; try (econstructor; eauto; fail).
  - destruct (x == z); auto.
  - pose proof (par_wf _ _ Hs) as [W1 W2].
    apply par_Pi with (L := L \u {{z}}); auto.
    bd.
  - pose proof (par_wf _ _ Hs) as [W1 W2].
    apply par_Abs with (L := L \u {{z}}); auto.
    bd.
  - pose proof (par_wf _ _ Hs) as [W1 W2].
    apply par_WSigma with (L := L \u {{z}}); auto.
    bd.
  - pose proof (par_wf _ _ Hs) as [W1 W2].
    apply par_LetPair with (L := L \u {{z}}); auto.
    bd.
  - pose proof (par_wf _ _ Hs) as [W1 W2].
    apply par_SSigma with (L := L \u {{z}}); auto.
    bd.
  - pose proof (par_wf _ _ Hs) as [W1 W2].
    unfold open_tm_wrt_tm at 1. rewrite subst_open_rec; auto.
    eapply par_Beta; eauto.
  - pose proof (par_wf _ _ Hs) as [W1 W2].
    unfold open_tm_wrt_tm at 1. rewrite subst_open_rec; auto.
    simpl.
    eapply par_LetPairB with (L := L \u {{z}}); eauto.
    bd.
Qed.

Open Scope nat_scope.

Lemma par_open : forall L B B' c c',
  (forall x, x `notin` L -> par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
  par c c' -> par (open_tm_wrt_tm B c) (open_tm_wrt_tm B' c').
Proof.
  intros. pick fresh y for (L \u fv B \u fv B').
  unfold open_tm_wrt_tm. rewrite (subst_intro B y c 0), (subst_intro B' y c' 0); try fsetdec.
  apply par_subst; auto. apply H. fsetdec.
Qed.

Lemma par_rename : forall B D y0 y,
  par (open_tm_wrt_tm B (a_Var_f y0)) (open_tm_wrt_tm D (a_Var_f y0)) ->
  y0 `notin` fv B -> y0 `notin` fv D ->
  par (open_tm_wrt_tm B (a_Var_f y)) (open_tm_wrt_tm D (a_Var_f y)).
Proof.
  intros.
  unfold open_tm_wrt_tm in *. rewrite (subst_intro B y0 (a_Var_f y) 0), (subst_intro D y0 (a_Var_f y) 0); auto.
  apply par_subst; auto.
Qed.

Lemma body_diamond : forall B B' B'' L1 L2,
  (forall y, y `notin` L1 -> forall c, par (open_tm_wrt_tm B (a_Var_f y)) c ->
     exists d, par (open_tm_wrt_tm B' (a_Var_f y)) d /\ par c d) ->
  (forall y, y `notin` L2 -> par (open_tm_wrt_tm B (a_Var_f y)) (open_tm_wrt_tm B'' (a_Var_f y))) ->
  exists D L3,
    (forall y, y `notin` L3 -> par (open_tm_wrt_tm B' (a_Var_f y)) (open_tm_wrt_tm D (a_Var_f y))) /\
    (forall y, y `notin` L3 -> par (open_tm_wrt_tm B'' (a_Var_f y)) (open_tm_wrt_tm D (a_Var_f y))).
Proof.
  intros B B' B'' L1 L2 H1 H2.
  pick fresh y0 for (L1 \u L2 \u fv B' \u fv B'').
  destruct (H1 y0 ltac:(fsetdec) _ (H2 y0 ltac:(fsetdec))) as [d0 [P1 P2]].
  pose proof (par_wf _ _ P1) as [W1 W2].
  exists (close_rec 0 y0 d0), empty. 
  assert (E : open_tm_wrt_tm (close_rec 0 y0 d0) (a_Var_f y0) = d0).
  { unfold open_tm_wrt_tm. apply open_close. auto. }
  assert (N : y0 `notin` fv (close_rec 0 y0 d0)) by apply fv_close.
  split; intros y _; apply par_rename with (y0 := y0); auto; try (rewrite E; auto); try fsetdec.
Qed.

Ltac ih_all :=
  repeat match goal with
  | [ IH : forall c, par ?X c -> exists d, par _ d /\ par c d, H : par ?X ?Y |- _ ] =>
       let d := fresh "d" in
       destruct (IH Y H) as [d [? ?]]; clear IH
  end.

Ltac body_all :=
  repeat match goal with
  | [ IH : forall y : atom, y `notin` ?L1 -> forall c, par (open_tm_wrt_tm ?B (a_Var_f y)) c ->
        exists d, par (open_tm_wrt_tm ?B' (a_Var_f y)) d /\ par c d,
      H : forall y : atom, y `notin` ?L2 -> par (open_tm_wrt_tm ?B (a_Var_f y)) (open_tm_wrt_tm ?B'' (a_Var_f y)) |- _ ] =>
      let D := fresh "D" in let L := fresh "L" in
      destruct (body_diamond _ _ _ _ _ IH H) as [D [L [? ?]]]; clear IH
  end.

Ltac inv_shapes :=
  repeat match goal with
  | [ H : par (a_Abs _ _ _) _ |- _ ] => inversion H; subst; clear H
  | [ H : par (a_Inj1 _) _ |- _ ] => inversion H; subst; clear H
  | [ H : par (a_Inj2 _) _ |- _ ] => inversion H; subst; clear H
  | [ H : par (a_SPair _ _ _) _ |- _ ] => inversion H; subst; clear H
  | [ H : par (a_WPair _ _ _) _ |- _ ] => inversion H; subst; clear H
  end.

Ltac fin :=
  first
  [ (eexists; split; eapply par_open; eassumption)
  | (eexists; split; [ eapply par_Beta; eassumption | eapply par_open; eassumption ])
  | (eexists; split; [ eapply par_open; eassumption | eapply par_Beta; eassumption ])
  | (eexists; split; [ eapply par_Proj1B; eassumption | eassumption ])
  | (eexists; split; [ eapply par_Proj2B; eassumption | eassumption ])
  | (eexists; split; [ eassumption | eapply par_Proj1B; eassumption ])
  | (eexists; split; [ eassumption | eapply par_Proj2B; eassumption ])
  | (eexists; split; [ eassumption | eassumption ])
  | (eexists; split; [ eapply par_Case1; eassumption | econstructor; eassumption ])
  | (eexists; split; [ eapply par_Case2; eassumption | econstructor; eassumption ])
  | (eexists; split; [ econstructor; eassumption | eapply par_Case1; eassumption ])
  | (eexists; split; [ econstructor; eassumption | eapply par_Case2; eassumption ])
  | (eexists; split; econstructor; eassumption)
  | (eexists; split; [ eapply par_LetPairB; eassumption | econstructor; [ eapply par_open; eassumption | eassumption ] ])
  | (eexists; split; [ econstructor; [ eapply par_open; eassumption | eassumption ] | eapply par_LetPairB; eassumption ])
  | (eexists; split; (econstructor; [ eapply par_open; eassumption | eassumption ]))
  ].

Lemma par_diamond : forall a b, par a b -> forall c, par a c -> exists d, par b d /\ par c d.
Proof.
  intros a b H. induction H; intros c0 Hc; inversion Hc; subst; clear Hc; ih_all; body_all.
  all: try (eexists; split; econstructor; eassumption; fail).
  all: inv_shapes.
  all: try fin.
Qed.

(* ---------- multi-step reduction and confluence ---------- *)

Definition rt := clos_refl_trans tm par.

Lemma rt_par : forall a b, par a b -> rt a b.
Proof. intros. apply rt_step; auto. Qed.

Lemma rt_refl' : forall a, rt a a.
Proof. intros. apply rt_refl. Qed.

Lemma rt_trans' : forall a b c, rt a b -> rt b c -> rt a c.
Proof. intros. eapply rt_trans; eauto. Qed.

Lemma strip : forall a b, par a b -> forall c, rt a c -> exists d, rt b d /\ par c d.
Proof.
  intros a b H c Hr. revert b H. induction Hr; intros b0 Hb.
  - destruct (par_diamond _ _ Hb _ H) as [d [? ?]]. exists d; split; auto using rt_par.
  - exists b0. split; auto using rt_refl'.
  - destruct (IHHr1 _ Hb) as [d1 [? ?]].
    destruct (IHHr2 _ H0) as [d2 [? ?]].
    exists d2. split; eauto using rt_trans'.
Qed.

Lemma confluence : forall a b, rt a b -> forall c, rt a c -> exists d, rt b d /\ rt c d.
Proof.
  intros a b Hab. induction Hab; intros c0 Hc.
  - destruct (strip _ _ H _ Hc) as [d [? ?]]. exists d; split; auto using rt_par.
  - exists c0. split; auto using rt_refl'.
  - destruct (IHHab1 _ Hc) as [d1 [? ?]].
    destruct (IHHab2 _ H) as [d2 [? ?]].
    exists d2. split; eauto using rt_trans'.
Qed.

Lemma rt_wf : forall a b, rt a b -> wf 0 a -> wf 0 b.
Proof.
  intros a b H. induction H; intros; auto.
  apply par_wf in H. tauto.
Qed.

Definition conv (a b : tm) : Prop := exists c, rt a c /\ rt b c.

Lemma conv_refl : forall a, conv a a.
Proof. intros. exists a; split; apply rt_refl'. Qed.

Lemma conv_sym : forall a b, conv a b -> conv b a.
Proof. intros a b [c [? ?]]. exists c; auto. Qed.

Lemma conv_trans : forall a b c, conv a b -> conv b c -> conv a c.
Proof.
  intros a b c [x [H1 H2]] [y [H3 H4]].
  destruct (confluence _ _ H2 _ H3) as [d [? ?]].
  exists d; split; eauto using rt_trans'.
Qed.

Lemma conv_par : forall a b, par a b -> conv a b.
Proof. intros. exists b; split; auto using rt_par, rt_refl'. Qed.

Open Scope nat_scope.

(* ---------- congruence of rt and conv ---------- *)

Lemma rt_map : forall (f : tm -> tm), (forall a a', par a a' -> par (f a) (f a')) ->
  forall a a', rt a a' -> rt (f a) (f a').
Proof.
  intros f Hf a a' H. induction H.
  - apply rt_par. auto.
  - apply rt_refl'.
  - eapply rt_trans'; eauto.
Qed.

Lemma rt_bin : forall (f : tm -> tm -> tm),
  (forall a a' b b', par a a' -> par b b' -> par (f a b) (f a' b')) ->
  forall a a' b b', wf 0 a -> wf 0 b -> rt a a' -> rt b b' -> rt (f a b) (f a' b').
Proof.
  intros f Hf a a' b b' Wa Wb Ra Rb.
  eapply rt_trans'.
  - apply (rt_map (fun x => f x b)); [ | exact Ra ]. intros. apply Hf; auto. apply par_refl; auto.
  - apply (rt_map (fun y => f a' y)); [ | exact Rb ]. intros. apply Hf; auto. apply par_refl. eapply rt_wf; eauto.
Qed.

Lemma conv_un : forall (f : tm -> tm), (forall a a', par a a' -> par (f a) (f a')) ->
  forall a a', conv a a' -> conv (f a) (f a').
Proof.
  intros f Hf a a' [c [H1 H2]]. exists (f c); split; apply rt_map; auto.
Qed.

Lemma conv_bin : forall (f : tm -> tm -> tm),
  (forall a a' b b', par a a' -> par b b' -> par (f a b) (f a' b')) ->
  forall a a' b b', wf 0 a -> wf 0 a' -> wf 0 b -> wf 0 b' -> conv a a' -> conv b b' -> conv (f a b) (f a' b').
Proof.
  intros f Hf a a' b b' Wa Wa' Wb Wb' [c [H1 H2]] [d [H3 H4]].
  exists (f c d); split; apply rt_bin; auto.
Qed.

Lemma conv_ter : forall (f : tm -> tm -> tm -> tm),
  (forall a a' b b' c c', par a a' -> par b b' -> par c c' -> par (f a b c) (f a' b' c')) ->
  forall a a' b b' c c', wf 0 a -> wf 0 a' -> wf 0 b -> wf 0 b' -> wf 0 c -> wf 0 c' ->
  conv a a' -> conv b b' -> conv c c' -> conv (f a b c) (f a' b' c').
Proof.
  intros f Hf a a' b b' c c' Wa Wa' Wb Wb' Wc Wc' [x [H1 H2]] [y [H3 H4]] [z [H5 H6]].
  assert (HR : forall a0 a0' b0 b0' c0 c0', wf 0 a0 -> wf 0 b0 -> wf 0 c0 -> rt a0 a0' -> rt b0 b0' -> rt c0 c0' -> rt (f a0 b0 c0) (f a0' b0' c0')).
  { intros a0 a0' b0 b0' c0 c0' Wa0 Wb0 Wc0 Ra Rb Rc. eapply rt_trans'.
    - apply (rt_map (fun x => f x b0 c0)); [ | exact Ra ]. intros. apply Hf; auto; apply par_refl; auto.
    - eapply rt_trans'.
      + apply (rt_map (fun x => f a0' x c0)); [ | exact Rb ]. intros. apply Hf; auto; apply par_refl; auto. eapply rt_wf; eauto.
      + apply (rt_map (fun x => f a0' b0' x)); [ | exact Rc ]. intros. apply Hf; auto; apply par_refl; auto; eapply rt_wf; eauto. }
  exists (f x y z); split; apply HR; auto.
Qed.

(* binders *)

Lemma par_close_body : forall B y W, y `notin` fv B -> wf 1 B ->
  par (open_tm_wrt_tm B (a_Var_f y)) W ->
  forall x, par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm (close_rec 0 y W) (a_Var_f x)).
Proof.
  intros B y W Hy Hw Hp x.
  pose proof (par_wf _ _ Hp) as [W1 W2].
  assert (E : open_tm_wrt_tm (close_rec 0 y W) (a_Var_f y) = W).
  { unfold open_tm_wrt_tm. apply open_close. auto. }
  apply par_rename with (y0 := y); auto.
  - rewrite E. auto.
  - apply fv_close.
Qed.

Lemma rt_bind_gen : forall (F : tm -> tm),
  (forall B B' L, (forall x, x `notin` L -> par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) -> par (F B) (F B')) ->
  forall y X W, rt X W -> forall B, y `notin` fv B -> wf 1 B -> X = open_tm_wrt_tm B (a_Var_f y) ->
  rt (F B) (F (close_rec 0 y W)).
Proof.
  intros F HF y X W H. induction H; intros B Hy Hw E; subst.
  - apply rt_par. apply HF with (L := empty). intros. apply par_close_body; auto.
  - unfold open_tm_wrt_tm. rewrite close_open; auto. apply rt_refl'.
  - assert (Hw1 : wf 0 (open_tm_wrt_tm B (a_Var_f y))).
    { apply open_wf0; simpl; auto. }
    pose proof (rt_wf _ _ H Hw1) as Hw2.
    eapply rt_trans'.
    + apply IHclos_refl_trans1; auto.
    + apply IHclos_refl_trans2 with (B := close_rec 0 y y0); try apply fv_close.
      * apply wf_close; auto.
      * unfold open_tm_wrt_tm. rewrite open_close; auto.
Qed.

Lemma conv_bind : forall (F : tm -> tm -> tm),
  (forall A A' B B' L, par A A' ->
     (forall x, x `notin` L -> par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
     par (F A B) (F A' B')) ->
  forall A A' B B' y, wf 0 A -> wf 0 A' -> wf 1 B -> wf 1 B' -> y `notin` fv B -> y `notin` fv B' ->
  conv A A' -> conv (open_tm_wrt_tm B (a_Var_f y)) (open_tm_wrt_tm B' (a_Var_f y)) ->
  conv (F A B) (F A' B').
Proof.
  intros F HF A A' B B' y WA WA' WB WB' Hy Hy' [c [H1 H2]] [W [H3 H4]].
  assert (S1 : forall A0 A1 B0, wf 1 B0 -> rt A0 A1 -> rt (F A0 B0) (F A1 B0)).
  { intros A0 A1 B0 HB R. apply (rt_map (fun x => F x B0)); [ | exact R ]. intros. eapply HF with (L := empty); auto.
    intros. apply par_refl. apply open_wf0; auto; simpl; auto. }
  assert (Wc : wf 0 c) by (eapply rt_wf; eauto).
  exists (F c (close_rec 0 y W)). split.
  - eapply rt_trans'. apply S1; eauto.
    eapply (rt_bind_gen (F c) _ y _ _ H3 B Hy WB Logic.eq_refl).
  - eapply rt_trans'. apply S1; eauto.
    eapply (rt_bind_gen (F c) _ y _ _ H4 B' Hy' WB' Logic.eq_refl).
  Unshelve.
  all: intros; eapply HF with (L := L); eauto using par_refl.
Qed.

(* inversion of reductions from value types *)

Lemma par_inv_Pi : forall q A B c, par (a_Pi q A B) c ->
  exists A' B' L, c = a_Pi q A' B' /\ par A A' /\
    (forall x, x `notin` L -> par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))).
Proof. intros. inversion H; subst. eauto 10. Qed.

Lemma par_inv_WSigma : forall q A B c, par (a_WSigma q A B) c ->
  exists A' B' L, c = a_WSigma q A' B' /\ par A A' /\
    (forall x, x `notin` L -> par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))).
Proof. intros. inversion H; subst. eauto 10. Qed.

Lemma par_inv_SSigma : forall q A B c, par (a_SSigma q A B) c ->
  exists A' B' L, c = a_SSigma q A' B' /\ par A A' /\
    (forall x, x `notin` L -> par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))).
Proof. intros. inversion H; subst. eauto 10. Qed.

Lemma par_inv_Sum : forall A B c, par (a_Sum A B) c ->
  exists A' B', c = a_Sum A' B' /\ par A A' /\ par B B'.
Proof. intros. inversion H; subst. eauto. Qed.

Definition bodyrt (B B' : tm) : Prop :=
  exists L, forall x, x `notin` L -> rt (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)).

Lemma bodyrt_refl : forall B, bodyrt B B.
Proof. intros. exists empty. intros. apply rt_refl'. Qed.

Lemma bodyrt_trans : forall B1 B2 B3, bodyrt B1 B2 -> bodyrt B2 B3 -> bodyrt B1 B3.
Proof.
  intros B1 B2 B3 [L1 H1] [L2 H2]. exists (L1 \u L2). intros. eapply rt_trans'; [apply H1 | apply H2]; fsetdec.
Qed.

Lemma bodyrt_par : forall B B' L, (forall x, x `notin` L -> par (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) -> bodyrt B B'.
Proof. intros. exists L. intros. apply rt_par. auto. Qed.

Lemma rt_inv_Pi : forall X c, rt X c -> forall q A B, X = a_Pi q A B ->
  exists A' B', c = a_Pi q A' B' /\ rt A A' /\ bodyrt B B'.
Proof.
  intros X c H. induction H; intros q A B E; subst.
  - destruct (par_inv_Pi _ _ _ _ H) as [A' [B' [L [? [? ?]]]]]. subst.
    exists A', B'. repeat split; auto using rt_par. eapply bodyrt_par; eauto.
  - exists A, B. repeat split; auto using rt_refl', bodyrt_refl.
  - destruct (IHclos_refl_trans1 _ _ _ Logic.eq_refl) as [A1 [B1 [? [? ?]]]]. subst.
    destruct (IHclos_refl_trans2 _ _ _ Logic.eq_refl) as [A2 [B2 [? [? ?]]]]. subst.
    exists A2, B2. repeat split; eauto using rt_trans', bodyrt_trans.
Qed.

Lemma rt_inv_WSigma : forall X c, rt X c -> forall q A B, X = a_WSigma q A B ->
  exists A' B', c = a_WSigma q A' B' /\ rt A A' /\ bodyrt B B'.
Proof.
  intros X c H. induction H; intros q A B E; subst.
  - destruct (par_inv_WSigma _ _ _ _ H) as [A' [B' [L [? [? ?]]]]]. subst.
    exists A', B'. repeat split; auto using rt_par. eapply bodyrt_par; eauto.
  - exists A, B. repeat split; auto using rt_refl', bodyrt_refl.
  - destruct (IHclos_refl_trans1 _ _ _ Logic.eq_refl) as [A1 [B1 [? [? ?]]]]. subst.
    destruct (IHclos_refl_trans2 _ _ _ Logic.eq_refl) as [A2 [B2 [? [? ?]]]]. subst.
    exists A2, B2. repeat split; eauto using rt_trans', bodyrt_trans.
Qed.

Lemma rt_inv_SSigma : forall X c, rt X c -> forall q A B, X = a_SSigma q A B ->
  exists A' B', c = a_SSigma q A' B' /\ rt A A' /\ bodyrt B B'.
Proof.
  intros X c H. induction H; intros q A B E; subst.
  - destruct (par_inv_SSigma _ _ _ _ H) as [A' [B' [L [? [? ?]]]]]. subst.
    exists A', B'. repeat split; auto using rt_par. eapply bodyrt_par; eauto.
  - exists A, B. repeat split; auto using rt_refl', bodyrt_refl.
  - destruct (IHclos_refl_trans1 _ _ _ Logic.eq_refl) as [A1 [B1 [? [? ?]]]]. subst.
    destruct (IHclos_refl_trans2 _ _ _ Logic.eq_refl) as [A2 [B2 [? [? ?]]]]. subst.
    exists A2, B2. repeat split; eauto using rt_trans', bodyrt_trans.
Qed.

Lemma rt_inv_Sum : forall X c, rt X c -> forall A B, X = a_Sum A B ->
  exists A' B', c = a_Sum A' B' /\ rt A A' /\ rt B B'.
Proof.
  intros X c H. induction H; intros A B E; subst.
  - destruct (par_inv_Sum _ _ _ H) as [A' [B' [? [? ?]]]]. subst.
    exists A', B'. repeat split; auto using rt_par.
  - exists A, B. repeat split; auto using rt_refl'.
  - destruct (IHclos_refl_trans1 _ _ Logic.eq_refl) as [A1 [B1 [? [? ?]]]]. subst.
    destruct (IHclos_refl_trans2 _ _ Logic.eq_refl) as [A2 [B2 [? [? ?]]]]. subst.
    exists A2, B2. repeat split; eauto using rt_trans'.
Qed.

Lemma rt_inv_Type : forall X c, rt X c -> forall s, X = a_Type s -> c = a_Type s.
Proof.
  intros X c H. induction H; intros s E; subst.
  - inversion H; subst; auto.
  - auto.
  - apply IHclos_refl_trans2. apply IHclos_refl_trans1. auto.
Qed.

Lemma rt_inv_TyUnit : forall X c, rt X c -> X = a_TyUnit -> c = a_TyUnit.
Proof.
  intros X c H. induction H; intros E; subst.
  - inversion H; subst; auto.
  - auto.
  - apply IHclos_refl_trans2. apply IHclos_refl_trans1. auto.
Qed.

Lemma rt_subst : forall a a', rt a a' -> wf 0 a -> forall u u' z, wf 0 u -> rt u u' ->
  rt (subst z u a) (subst z u' a').
Proof.
  intros a a' H Wa u u' z Wu Ru.
  eapply rt_trans'.
  - apply (rt_map (fun x => subst z x a)); [ | exact Ru ]. intros. apply par_subst; auto. apply par_refl; auto.
  - assert (Wu' : wf 0 u') by (eapply rt_wf; eauto).
    apply (rt_map (fun x => subst z u' x)); [ | exact H ]. intros. apply par_subst; auto. apply par_refl; auto.
Qed.

Lemma conv_open : forall B B' u u' y, wf 1 B -> wf 1 B' -> wf 0 u -> wf 0 u' ->
  y `notin` fv B -> y `notin` fv B' ->
  conv (open_tm_wrt_tm B (a_Var_f y)) (open_tm_wrt_tm B' (a_Var_f y)) -> conv u u' ->
  conv (open_tm_wrt_tm B u) (open_tm_wrt_tm B' u').
Proof.
  intros B B' u u' y WB WB' Wu Wu' Hy Hy' [W [H1 H2]] [c [H3 H4]].
  assert (W1 : wf 0 (open_tm_wrt_tm B (a_Var_f y))) by (apply open_wf0; simpl; auto).
  assert (W2 : wf 0 (open_tm_wrt_tm B' (a_Var_f y))) by (apply open_wf0; simpl; auto).
  exists (subst y c W). split.
  - unfold open_tm_wrt_tm at 1. rewrite (subst_intro B y u 0); auto.
    apply rt_subst; auto.
  - unfold open_tm_wrt_tm at 1. rewrite (subst_intro B' y u' 0); auto.
    apply rt_subst; auto.
Qed.

Lemma conv_inv_Pi : forall q q' A1 B1 A2 B2, conv (a_Pi q A1 B1) (a_Pi q' A2 B2) ->
  q = q' /\ conv A1 A2 /\ exists L, forall x, x `notin` L ->
    conv (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x)).
Proof.
  intros q q' A1 B1 A2 B2 [c [H1 H2]].
  destruct (rt_inv_Pi _ _ H1 _ _ _ Logic.eq_refl) as [A3 [B3 [E1 [R1 [L1 R2]]]]].
  destruct (rt_inv_Pi _ _ H2 _ _ _ Logic.eq_refl) as [A4 [B4 [E2 [R3 [L2 R4]]]]].
  rewrite E1 in E2. inversion E2; subst. repeat split.
  - exists A4; auto.
  - exists (L1 \u L2). intros. exists (open_tm_wrt_tm B4 (a_Var_f x)); split; [apply R2 | apply R4]; fsetdec.
Qed.

Lemma conv_inv_WSigma : forall q q' A1 B1 A2 B2, conv (a_WSigma q A1 B1) (a_WSigma q' A2 B2) ->
  q = q' /\ conv A1 A2 /\ exists L, forall x, x `notin` L ->
    conv (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x)).
Proof.
  intros q q' A1 B1 A2 B2 [c [H1 H2]].
  destruct (rt_inv_WSigma _ _ H1 _ _ _ Logic.eq_refl) as [A3 [B3 [E1 [R1 [L1 R2]]]]].
  destruct (rt_inv_WSigma _ _ H2 _ _ _ Logic.eq_refl) as [A4 [B4 [E2 [R3 [L2 R4]]]]].
  rewrite E1 in E2. inversion E2; subst. repeat split.
  - exists A4; auto.
  - exists (L1 \u L2). intros. exists (open_tm_wrt_tm B4 (a_Var_f x)); split; [apply R2 | apply R4]; fsetdec.
Qed.

Lemma conv_inv_SSigma : forall q q' A1 B1 A2 B2, conv (a_SSigma q A1 B1) (a_SSigma q' A2 B2) ->
  q = q' /\ conv A1 A2 /\ exists L, forall x, x `notin` L ->
    conv (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x)).
Proof.
  intros q q' A1 B1 A2 B2 [c [H1 H2]].
  destruct (rt_inv_SSigma _ _ H1 _ _ _ Logic.eq_refl) as [A3 [B3 [E1 [R1 [L1 R2]]]]].
  destruct (rt_inv_SSigma _ _ H2 _ _ _ Logic.eq_refl) as [A4 [B4 [E2 [R3 [L2 R4]]]]].
  rewrite E1 in E2. inversion E2; subst. repeat split.
  - exists A4; auto.
  - exists (L1 \u L2). intros. exists (open_tm_wrt_tm B4 (a_Var_f x)); split; [apply R2 | apply R4]; fsetdec.
Qed.

Lemma conv_inv_Sum : forall A1 B1 A2 B2, conv (a_Sum A1 B1) (a_Sum A2 B2) -> conv A1 A2 /\ conv B1 B2.
Proof.
  intros A1 B1 A2 B2 [c [H1 H2]].
  destruct (rt_inv_Sum _ _ H1 _ _ Logic.eq_refl) as [A3 [B3 [E1 [R1 R2]]]].
  destruct (rt_inv_Sum _ _ H2 _ _ Logic.eq_refl) as [A4 [B4 [E2 [R3 R4]]]].
  rewrite E1 in E2. inversion E2; subst. split; [exists A4 | exists B4]; auto.
Qed.

(* head classification *)

Inductive head : Type :=
 | H_Type : sort -> head
 | H_Unit : head
 | H_Pi : grade -> head
 | H_W : grade -> head
 | H_S : grade -> head
 | H_Sum : head
 | H_other : head.

Definition hd (t : tm) : head :=
  match t with
  | a_Type s => H_Type s
  | a_TyUnit => H_Unit
  | a_Pi q _ _ => H_Pi q
  | a_WSigma q _ _ => H_W q
  | a_SSigma q _ _ => H_S q
  | a_Sum _ _ => H_Sum
  | _ => H_other
  end.

Lemma rt_hd : forall t c, rt t c -> hd t <> H_other -> hd c = hd t.
Proof.
  intros t c H Hn. destruct t; simpl in Hn; try congruence; simpl.
  - rewrite (rt_inv_TyUnit _ _ H Logic.eq_refl). reflexivity.
  - destruct (rt_inv_Pi _ _ H _ _ _ Logic.eq_refl) as [A' [B' [E _]]]. subst. reflexivity.
  - rewrite (rt_inv_Type _ _ H _ Logic.eq_refl). reflexivity.
  - destruct (rt_inv_Sum _ _ H _ _ Logic.eq_refl) as [A' [B' [E _]]]. subst. reflexivity.
  - destruct (rt_inv_WSigma _ _ H _ _ _ Logic.eq_refl) as [A' [B' [E _]]]. subst. reflexivity.
  - destruct (rt_inv_SSigma _ _ H _ _ _ Logic.eq_refl) as [A' [B' [E _]]]. subst. reflexivity.
Qed.

Lemma conv_hd : forall a b, conv a b -> hd a <> H_other -> hd b <> H_other -> hd a = hd b.
Proof.
  intros a b [c [H1 H2]] Ha Hb.
  rewrite <- (rt_hd _ _ H1 Ha). rewrite <- (rt_hd _ _ H2 Hb). reflexivity.
Qed.

Open Scope nat_scope.
Local Open Scope grade_scope.

(* ---------- erasure ---------- *)

Fixpoint er (psi : grade) (t : tm) : tm :=
  match t with
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_Pi q A B => a_Pi q (er psi A) (er psi B)
  | a_Abs q A b => a_Abs q (if q_leb q_Top psi then er psi A else a_TmUnit) (er psi b)
  | a_App a q b => a_App (er psi a) q (if q_leb q psi then er psi b else a_TmUnit)
  | a_Type s => a_Type s
  | a_Var_b n => a_Var_b n
  | a_Var_f x => a_Var_f x
  | a_Sum A B => a_Sum (er psi A) (er psi B)
  | a_Inj1 a => a_Inj1 (er psi a)
  | a_Inj2 a => a_Inj2 (er psi a)
  | a_Case q a b1 b2 => a_Case q (er psi a) (er psi b1) (er psi b2)
  | a_WSigma q A B => a_WSigma q (er psi A) (er psi B)
  | a_WPair a q b => a_WPair (if q_leb q psi then er psi a else a_TmUnit) q (er psi b)
  | a_LetPair q a b => a_LetPair q (er psi a) (er psi b)
  | a_SSigma q A B => a_SSigma q (er psi A) (er psi B)
  | a_SPair a q b => a_SPair (if q_leb q psi then er psi a else a_TmUnit) q (er psi b)
  | a_Proj1 q a => a_Proj1 q (er psi a)
  | a_Proj2 q a => a_Proj2 q (er psi a)
  end.

Ltac qcase :=
  match goal with
  | [ |- context [q_leb ?a ?b] ] => destruct (q_leb a b)
  end.

Lemma er_open_rec : forall t psi k u,
  er psi (open_tm_wrt_tm_rec k u t) = open_tm_wrt_tm_rec k (er psi u) (er psi t).
Proof.
  intro t; induction t; intros; simpl; repeat qcase; simpl; try (f_equal; eauto; fail).
  - ltcase; simpl; auto.
Qed.

Lemma er_open : forall t psi u, er psi (open_tm_wrt_tm t u) = open_tm_wrt_tm (er psi t) (er psi u).
Proof. intros. unfold open_tm_wrt_tm. apply er_open_rec. Qed.

Lemma er_open_var : forall t psi y, er psi (open_tm_wrt_tm t (a_Var_f y)) = open_tm_wrt_tm (er psi t) (a_Var_f y).
Proof. intros. apply er_open. Qed.

Lemma er_wf : forall t psi k, wf k t -> wf k (er psi t).
Proof.
  intro t; induction t; pre; simpl; repeat qcase; simpl; try (repeat split; try rec_t; auto; fail).
Qed.

Lemma er_fv : forall t psi x, x `notin` fv t -> x `notin` fv (er psi t).
Proof.
  intro t; induction t; pre; simpl; repeat qcase; simpl; eauto 8.
Qed.

Lemma open_indep : forall t k x u v,
  x `notin` fv (open_tm_wrt_tm_rec k (a_Var_f x) t) -> open_tm_wrt_tm_rec k u t = open_tm_wrt_tm_rec k v t.
Proof.
  intro t; induction t; intros; simpl in *; decomp_notin; try (f_equal; eauto; fail).
  - ltcase; simpl in *; auto. exfalso. apply H. fsetdec.
Qed.

Lemma lc_wf : forall a, lc_tm a -> wf 0 a.
Proof.
  intros a H. induction H; simpl; auto.
  all: repeat split; auto.
  all: try (pick fresh y for (empty : atoms); apply (open_wf _ y); eauto; fail).
Qed.

Lemma body_wf1 : forall L B, (forall x, x `notin` L -> wf 0 (open_tm_wrt_tm B (a_Var_f x))) -> wf 1 B.
Proof. intros. pick fresh y for L. eapply open_wf. apply H. auto. Qed.

Scheme Grade_ind' := Induction for Grade Sort Prop
  with CGrade_ind' := Induction for CGrade Sort Prop.
Combined Scheme Grade_mutind from Grade_ind', CGrade_ind'.

Lemma Grade_wf_mut :
  (forall P psi a, Grade P psi a -> wf 0 a) /\ (forall P phi phi0 a, CGrade P phi phi0 a -> wf 0 a).
Proof.
  apply Grade_mutind; intros; simpl; auto.
  all: try (repeat split; auto; fail).
  all: try (repeat split; auto; eapply body_wf1; eauto; fail).
  all: try (apply lc_wf; auto).
Qed.

Lemma Grade_wf : forall P psi a, Grade P psi a -> wf 0 a.
Proof. intros. eapply (proj1 Grade_wf_mut); eauto. Qed.

Lemma CGrade_wf : forall P phi phi0 a, CGrade P phi phi0 a -> wf 0 a.
Proof. intros. eapply (proj2 Grade_wf_mut); eauto. Qed.

Definition InvP (P : econtext) (psi : grade) (a : tm) : Prop :=
  forall x g, binds x g P -> ~ (g <= psi) -> x `notin` fv (er psi a).

Lemma inv_bodyx : forall L P g' psi B,
  (forall y, y `notin` L -> InvP (y ~ g' ++ P) psi (open_tm_wrt_tm B (a_Var_f y))) -> InvP P psi B.
Proof.
  intros L P g' psi B H x g Hb Hn.
  pick fresh y for (L \u {{x}}).
  assert (Hy : y `notin` L) by fsetdec.
  pose proof (H y Hy x g (binds_app_r _ _ _ _ _ Hb) Hn) as H1.
  rewrite er_open_var in H1. eapply fv_open_sup; eauto.
Qed.

Lemma binds_uniq_contra : forall (P : econtext) x g g' psi,
  uniq P -> binds x g P -> binds x g' P -> g' <= psi -> ~ (g <= psi) -> False.
Proof.
  intros. assert (g = g') by (eapply binds_unique; eauto). subst. auto.
Qed.

Lemma Grade_inv_mut :
  (forall P psi a, Grade P psi a -> InvP P psi a) /\
  (forall P phi phi0 a, CGrade P phi phi0 a -> phi0 <= phi -> InvP P phi a).
Proof.
  apply Grade_mutind; intros; unfold InvP, is_true in *; intros xx gg Hb Hn; simpl; try (repeat apply notin_union; eauto; fail).
  - assert (xx <> x).
    { intro Hx. subst xx. eapply (binds_uniq_contra P x gg psi0 psi); eauto. }
    fsetdec.
  - apply notin_union; [eauto | eapply inv_bodyx; eauto].
  - apply notin_union; [ | eapply inv_bodyx; eauto].
    destruct (q_leb q_Top psi) eqn:E; simpl; [eauto | fsetdec].
  - apply notin_union; [eauto | ].
    destruct (q_leb psi0 psi) eqn:E; simpl; [eauto | fsetdec].
  - apply notin_union; [eauto | eapply inv_bodyx; eauto].
  - apply notin_union; [ | eauto].
    destruct (q_leb psi0 psi) eqn:E; simpl; [eauto | fsetdec].
  - apply notin_union; [eauto | eapply inv_bodyx; eauto].
  - apply notin_union; [eauto | eapply inv_bodyx; eauto].
  - apply notin_union; [ | eauto].
    destruct (q_leb psi0 psi) eqn:E; simpl; [eauto | fsetdec].
Qed.

Lemma Grade_inv : forall P psi a, Grade P psi a -> InvP P psi a.
Proof. intros. eapply (proj1 Grade_inv_mut); eauto. Qed.

Lemma er_wf0 : forall t psi, wf 0 t -> wf 0 (er psi t).
Proof. intros. apply er_wf. auto. Qed.

Lemma erc_wf : forall q t psi, wf 0 t -> wf 0 (if q_leb q psi then er psi t else a_TmUnit).
Proof. intros. destruct (q_leb q psi); simpl; auto using er_wf0. Qed.

Lemma Bot_leq : forall psi, q_Bot <= psi.
Proof.
  intros. apply leq_meet. rewrite meet_comm. apply meet_Bot_r.
Qed.

Ltac leqtrue q phi E :=
  assert (E : q_leb q phi = true) by (unfold is_true in *; assumption).

Lemma Step_par : forall a b, Step a b -> forall P psi, Grade P psi a -> par (er psi a) (er psi b).
Proof.
  intros a b H. induction H; intros P phi Hg; inversion Hg; subst; simpl.
  - (* AppCong *)
    apply par_App; [ eapply IHStep; eauto | apply par_refl; apply erc_wf; apply lc_wf; auto ].
  - (* Beta *)
    match goal with H : Grade _ _ (a_Abs _ _ _) |- _ => inversion H; subst end.
    rewrite er_open.
    pose proof (lc_wf _ H0) as W. simpl in W. destruct W as [WA Wa].
    pose proof (lc_wf _ H1) as Wb.
    destruct (q_leb psi phi) eqn:E.
    + eapply par_Beta.
      * apply par_refl. simpl. repeat split; auto using er_wf0.
        -- destruct (q_leb q_Top phi); simpl; auto using er_wf0.
        -- apply er_wf; auto.
      * apply par_refl. auto using er_wf0.
    + assert (HI : open_tm_wrt_tm (er phi a) a_TmUnit = open_tm_wrt_tm (er phi a) (er phi b)).
      { pick fresh x for L. unfold open_tm_wrt_tm. eapply open_indep with (x := x).
        pose proof (Grade_inv _ _ _ (H7 x ltac:(auto))) as HH.
        assert (Hn : ~ (psi <= phi)) by (unfold is_true; rewrite E; discriminate).
        pose proof (HH x psi ltac:(auto) Hn) as HH2.
        rewrite er_open_var in HH2. exact HH2. }
      rewrite <- HI. eapply par_Beta.
      * apply par_refl. simpl. repeat split; auto using er_wf0.
        -- destruct (q_leb q_Top phi); simpl; auto using er_wf0.
        -- apply er_wf; auto.
      * apply par_refl. simpl. auto.
  - (* CaseCong *)
    apply par_Case; [ eapply IHStep; eauto | apply par_refl; apply er_wf0; apply lc_wf; auto .. ].
  - (* Case1Beta *)
    leqtrue psi phi E. rewrite E.
    eapply par_Case1; [ apply par_refl; simpl; apply er_wf0; apply lc_wf; auto .. ].
  - (* Case2Beta *)
    leqtrue psi phi E. rewrite E.
    eapply par_Case2; [ apply par_refl; simpl; apply er_wf0; apply lc_wf; auto .. ].
  - (* Proj1Cong *)
    apply par_Proj1. eapply IHStep; eauto.
  - (* Proj2Cong *)
    apply par_Proj2. eapply IHStep; eauto.
  - (* Proj1Beta *)
    leqtrue psi phi E. rewrite E.
    eapply par_Proj1B. apply par_refl. simpl.
    repeat split; auto using er_wf0, lc_wf.
  - (* Proj2Beta *)
    eapply par_Proj2B. apply par_refl. simpl.
    repeat split; auto using er_wf0, lc_wf. apply erc_wf. apply lc_wf; auto.
  - (* LetPairCong *)
    apply par_LetPair with (L := empty).
    + eapply IHStep; eauto.
    + intros. apply par_refl. apply open_wf0; simpl; auto.
      pose proof (lc_wf _ H) as W. simpl in W. destruct W as [_ W]. apply er_wf. auto.
  - (* LetPairBeta *)
    pose proof (lc_wf _ H) as W. simpl in W. destruct W as [[W1 W2] W3].
    rewrite er_open.
    assert (EB : q_leb q_Bot phi = true) by (pose proof (Bot_leq phi) as X; unfold is_true in X; exact X).
    rewrite EB.
    assert (Wb : wf 1 (er phi b)) by (apply er_wf; auto).
    assert (Wbx : forall x, wf 0 (open_tm_wrt_tm (er phi b) (a_Var_f x))) by (intros; apply open_wf0; simpl; auto).
    destruct (q_leb psi phi) eqn:E.
    + eapply par_LetPairB with (L := empty).
      * apply par_refl. simpl. repeat split; auto using er_wf0, lc_wf.
      * intros. apply par_refl. auto.
    + assert (HI : open_tm_wrt_tm (er phi b) a_TmUnit = open_tm_wrt_tm (er phi b) (er phi a1)).
      { pick fresh x for L. unfold open_tm_wrt_tm. eapply open_indep with (x := x).
        pose proof (Grade_inv _ _ _ (H8 x ltac:(auto))) as HH.
        assert (Hn : ~ (psi <= phi)) by (unfold is_true; rewrite E; discriminate).
        pose proof (HH x psi ltac:(auto) Hn) as HH2.
        rewrite er_open_var in HH2. exact HH2. }
      rewrite <- HI.
      eapply par_LetPairB with (L := empty).
      * apply par_refl. simpl. repeat split; auto using er_wf0, lc_wf.
      * intros. apply par_refl. auto.
Qed.

Open Scope nat_scope.
Local Open Scope grade_scope.

Scheme DefEq_ind' := Induction for DefEq Sort Prop
  with CDefEq_ind' := Induction for CDefEq Sort Prop.
Combined Scheme DefEq_mutind from DefEq_ind', CDefEq_ind'.

Definition SD (P : econtext) (psi : grade) (a b : tm) : Prop :=
  wf 0 a /\ wf 0 b /\ InvP P psi a /\ InvP P psi b /\ conv (er psi a) (er psi b).

Definition SC (P : econtext) (phi phi0 : grade) (a b : tm) : Prop :=
  wf 0 a /\ wf 0 b /\ (phi0 <= phi -> InvP P phi a /\ InvP P phi b /\ conv (er phi a) (er phi b)).

Definition ea (psi q : grade) (t : tm) : tm := if q_leb q psi then er psi t else a_TmUnit.

Lemma ea_wf : forall psi q t, wf 0 t -> wf 0 (ea psi q t).
Proof. intros. unfold ea. apply erc_wf. auto. Qed.

Lemma ea_conv : forall psi q a1 a2,
  (q <= psi -> conv (er psi a1) (er psi a2)) -> conv (ea psi q a1) (ea psi q a2).
Proof.
  intros. unfold ea. destruct (q_leb q psi) eqn:E.
  - apply H. unfold is_true. auto.
  - apply conv_refl.
Qed.

Lemma ea_fv : forall P psi q t, (q <= psi -> InvP P psi t) ->
  forall x g, binds x g P -> ~ (g <= psi) -> x `notin` fv (ea psi q t).
Proof.
  intros. unfold ea. destruct (q_leb q psi) eqn:E; simpl; auto.
  apply (H Logic.eq_refl x g); auto.
Qed.

Lemma er_Pi : forall psi q A B, er psi (a_Pi q A B) = a_Pi q (er psi A) (er psi B). Proof. auto. Qed.
Lemma er_WSigma : forall psi q A B, er psi (a_WSigma q A B) = a_WSigma q (er psi A) (er psi B). Proof. auto. Qed.
Lemma er_SSigma : forall psi q A B, er psi (a_SSigma q A B) = a_SSigma q (er psi A) (er psi B). Proof. auto. Qed.
Lemma er_Abs : forall psi q A b, er psi (a_Abs q A b) = a_Abs q (ea psi q_Top A) (er psi b). Proof. auto. Qed.
Lemma er_App : forall psi q a b, er psi (a_App a q b) = a_App (er psi a) q (ea psi q b). Proof. auto. Qed.
Lemma er_WPair : forall psi q a b, er psi (a_WPair a q b) = a_WPair (ea psi q a) q (er psi b). Proof. auto. Qed.
Lemma er_SPair : forall psi q a b, er psi (a_SPair a q b) = a_SPair (ea psi q a) q (er psi b). Proof. auto. Qed.

(* the body lemma *)
Lemma body_SD : forall L P g' psi B1 B2,
  (forall x, x `notin` L -> SD (x ~ g' ++ P) psi (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))) ->
  wf 1 B1 /\ wf 1 B2 /\ InvP P psi B1 /\ InvP P psi B2 /\
  exists y, y `notin` fv (er psi B1) \u fv (er psi B2) /\
    conv (open_tm_wrt_tm (er psi B1) (a_Var_f y)) (open_tm_wrt_tm (er psi B2) (a_Var_f y)).
Proof.
  intros L P g' psi B1 B2 H.
  pick fresh z for L.
  destruct (H z ltac:(auto)) as [W1 [W2 [I1 [I2 C]]]].
  repeat split.
  - eapply open_wf; eauto.
  - eapply open_wf; eauto.
  - eapply inv_bodyx with (L := L); intros y Hy; apply H; auto.
  - eapply inv_bodyx with (L := L); intros y Hy; apply H; auto.
  - pick fresh y for (L \u fv (er psi B1) \u fv (er psi B2)).
    exists y. split; [fsetdec | ].
    destruct (H y ltac:(auto)) as [_ [_ [_ [_ C']]]].
    rewrite !er_open_var in C'. exact C'.
Qed.

(* congruence lemmas for conv *)

Lemma cv_App : forall q a a' b b', wf 0 a -> wf 0 a' -> wf 0 b -> wf 0 b' ->
  conv a a' -> conv b b' -> conv (a_App a q b) (a_App a' q b').
Proof. intros. apply (conv_bin (fun x y => a_App x q y)); auto. Qed.

Lemma cv_Sum : forall a a' b b', wf 0 a -> wf 0 a' -> wf 0 b -> wf 0 b' ->
  conv a a' -> conv b b' -> conv (a_Sum a b) (a_Sum a' b').
Proof. intros. apply (conv_bin (fun x y => a_Sum x y)); auto. Qed.

Lemma cv_WPair : forall q a a' b b', wf 0 a -> wf 0 a' -> wf 0 b -> wf 0 b' ->
  conv a a' -> conv b b' -> conv (a_WPair a q b) (a_WPair a' q b').
Proof. intros. apply (conv_bin (fun x y => a_WPair x q y)); auto. Qed.

Lemma cv_SPair : forall q a a' b b', wf 0 a -> wf 0 a' -> wf 0 b -> wf 0 b' ->
  conv a a' -> conv b b' -> conv (a_SPair a q b) (a_SPair a' q b').
Proof. intros. apply (conv_bin (fun x y => a_SPair x q y)); auto. Qed.

Lemma cv_Inj1 : forall a a', conv a a' -> conv (a_Inj1 a) (a_Inj1 a').
Proof. intros. apply (conv_un (fun x => a_Inj1 x)); auto. Qed.

Lemma cv_Inj2 : forall a a', conv a a' -> conv (a_Inj2 a) (a_Inj2 a').
Proof. intros. apply (conv_un (fun x => a_Inj2 x)); auto. Qed.

Lemma cv_Proj1 : forall q a a', conv a a' -> conv (a_Proj1 q a) (a_Proj1 q a').
Proof. intros. apply (conv_un (fun x => a_Proj1 q x)); auto. Qed.

Lemma cv_Proj2 : forall q a a', conv a a' -> conv (a_Proj2 q a) (a_Proj2 q a').
Proof. intros. apply (conv_un (fun x => a_Proj2 q x)); auto. Qed.

Lemma cv_Case : forall q a a' b1 b1' b2 b2', wf 0 a -> wf 0 a' -> wf 0 b1 -> wf 0 b1' -> wf 0 b2 -> wf 0 b2' ->
  conv a a' -> conv b1 b1' -> conv b2 b2' -> conv (a_Case q a b1 b2) (a_Case q a' b1' b2').
Proof. intros. apply (conv_ter (fun x y z => a_Case q x y z)); auto. Qed.

Lemma cv_Pi : forall q A A' B B' y, wf 0 A -> wf 0 A' -> wf 1 B -> wf 1 B' ->
  y `notin` fv B -> y `notin` fv B' -> conv A A' ->
  conv (open_tm_wrt_tm B (a_Var_f y)) (open_tm_wrt_tm B' (a_Var_f y)) ->
  conv (a_Pi q A B) (a_Pi q A' B').
Proof.
  intros. apply (conv_bind (fun x y => a_Pi q x y)) with (y := y); auto.
  intros. eapply par_Pi; eauto.
Qed.

Lemma cv_Abs : forall q A A' B B' y, wf 0 A -> wf 0 A' -> wf 1 B -> wf 1 B' ->
  y `notin` fv B -> y `notin` fv B' -> conv A A' ->
  conv (open_tm_wrt_tm B (a_Var_f y)) (open_tm_wrt_tm B' (a_Var_f y)) ->
  conv (a_Abs q A B) (a_Abs q A' B').
Proof.
  intros. apply (conv_bind (fun x y => a_Abs q x y)) with (y := y); auto.
  intros. eapply par_Abs; eauto.
Qed.

Lemma cv_WSigma : forall q A A' B B' y, wf 0 A -> wf 0 A' -> wf 1 B -> wf 1 B' ->
  y `notin` fv B -> y `notin` fv B' -> conv A A' ->
  conv (open_tm_wrt_tm B (a_Var_f y)) (open_tm_wrt_tm B' (a_Var_f y)) ->
  conv (a_WSigma q A B) (a_WSigma q A' B').
Proof.
  intros. apply (conv_bind (fun x y => a_WSigma q x y)) with (y := y); auto.
  intros. eapply par_WSigma; eauto.
Qed.

Lemma cv_SSigma : forall q A A' B B' y, wf 0 A -> wf 0 A' -> wf 1 B -> wf 1 B' ->
  y `notin` fv B -> y `notin` fv B' -> conv A A' ->
  conv (open_tm_wrt_tm B (a_Var_f y)) (open_tm_wrt_tm B' (a_Var_f y)) ->
  conv (a_SSigma q A B) (a_SSigma q A' B').
Proof.
  intros. apply (conv_bind (fun x y => a_SSigma q x y)) with (y := y); auto.
  intros. eapply par_SSigma; eauto.
Qed.

Lemma cv_LetPair : forall q A A' B B' y, wf 0 A -> wf 0 A' -> wf 1 B -> wf 1 B' ->
  y `notin` fv B -> y `notin` fv B' -> conv A A' ->
  conv (open_tm_wrt_tm B (a_Var_f y)) (open_tm_wrt_tm B' (a_Var_f y)) ->
  conv (a_LetPair q A B) (a_LetPair q A' B').
Proof.
  intros. apply (conv_bind (fun x y => a_LetPair q x y)) with (y := y); auto.
  intros. eapply par_LetPair; eauto.
Qed.

Open Scope nat_scope.
Local Open Scope grade_scope.

(* introduction and elimination for binder types *)

Lemma SD_open : forall P psi B1 B2 a1 a2,
  wf 1 B1 -> wf 1 B2 -> wf 0 a1 -> wf 0 a2 ->
  InvP P psi B1 -> InvP P psi B2 -> InvP P psi a1 -> InvP P psi a2 ->
  (exists L, forall x, x `notin` L ->
     conv (open_tm_wrt_tm (er psi B1) (a_Var_f x)) (open_tm_wrt_tm (er psi B2) (a_Var_f x))) ->
  conv (er psi a1) (er psi a2) ->
  SD P psi (open_tm_wrt_tm B1 a1) (open_tm_wrt_tm B2 a2).
Proof.
  intros P psi B1 B2 a1 a2 WB1 WB2 Wa1 Wa2 IB1 IB2 Ia1 Ia2 [L CB] Ca.
  unfold SD. repeat split.
  - apply open_wf0; auto.
  - apply open_wf0; auto.
  - intros x g Hb Hn. rewrite er_open. apply fv_open_notin; [exact (IB1 x g Hb Hn) | exact (Ia1 x g Hb Hn)].
  - intros x g Hb Hn. rewrite er_open. apply fv_open_notin; [exact (IB2 x g Hb Hn) | exact (Ia2 x g Hb Hn)].
  - rewrite !er_open.
    pick fresh y for (L \u fv (er psi B1) \u fv (er psi B2)).
    eapply conv_open with (y := y); auto using er_wf, er_wf0.
Qed.

Lemma SD_Pi_inv : forall P psi q q' A1 B1 A2 B2,
  SD P psi (a_Pi q A1 B1) (a_Pi q' A2 B2) ->
  q = q' /\ wf 0 A1 /\ wf 1 B1 /\ wf 0 A2 /\ wf 1 B2 /\
  InvP P psi A1 /\ InvP P psi B1 /\ InvP P psi A2 /\ InvP P psi B2 /\
  conv (er psi A1) (er psi A2) /\
  exists L, forall x, x `notin` L ->
     conv (open_tm_wrt_tm (er psi B1) (a_Var_f x)) (open_tm_wrt_tm (er psi B2) (a_Var_f x)).
Proof.
  intros P psi q q' A1 B1 A2 B2 [W1 [W2 [I1 [I2 C]]]].
  rewrite !er_Pi in C.
  destruct (conv_inv_Pi _ _ _ _ _ _ C) as [E [CA CB]].
  simpl in W1, W2. destruct W1, W2.
  repeat split; auto.
  - intros x g Hb Hn. specialize (I1 x g Hb Hn). simpl in I1. fsetdec.
  - intros x g Hb Hn. specialize (I1 x g Hb Hn). simpl in I1. fsetdec.
  - intros x g Hb Hn. specialize (I2 x g Hb Hn). simpl in I2. fsetdec.
  - intros x g Hb Hn. specialize (I2 x g Hb Hn). simpl in I2. fsetdec.
Qed.

Lemma SD_WSigma_inv : forall P psi q q' A1 B1 A2 B2,
  SD P psi (a_WSigma q A1 B1) (a_WSigma q' A2 B2) ->
  q = q' /\ wf 0 A1 /\ wf 1 B1 /\ wf 0 A2 /\ wf 1 B2 /\
  InvP P psi A1 /\ InvP P psi B1 /\ InvP P psi A2 /\ InvP P psi B2 /\
  conv (er psi A1) (er psi A2) /\
  exists L, forall x, x `notin` L ->
     conv (open_tm_wrt_tm (er psi B1) (a_Var_f x)) (open_tm_wrt_tm (er psi B2) (a_Var_f x)).
Proof.
  intros P psi q q' A1 B1 A2 B2 [W1 [W2 [I1 [I2 C]]]].
  rewrite !er_WSigma in C.
  destruct (conv_inv_WSigma _ _ _ _ _ _ C) as [E [CA CB]].
  simpl in W1, W2. destruct W1, W2.
  repeat split; auto.
  - intros x g Hb Hn. specialize (I1 x g Hb Hn). simpl in I1. fsetdec.
  - intros x g Hb Hn. specialize (I1 x g Hb Hn). simpl in I1. fsetdec.
  - intros x g Hb Hn. specialize (I2 x g Hb Hn). simpl in I2. fsetdec.
  - intros x g Hb Hn. specialize (I2 x g Hb Hn). simpl in I2. fsetdec.
Qed.

Lemma SD_SSigma_inv : forall P psi q q' A1 B1 A2 B2,
  SD P psi (a_SSigma q A1 B1) (a_SSigma q' A2 B2) ->
  q = q' /\ wf 0 A1 /\ wf 1 B1 /\ wf 0 A2 /\ wf 1 B2 /\
  InvP P psi A1 /\ InvP P psi B1 /\ InvP P psi A2 /\ InvP P psi B2 /\
  conv (er psi A1) (er psi A2) /\
  exists L, forall x, x `notin` L ->
     conv (open_tm_wrt_tm (er psi B1) (a_Var_f x)) (open_tm_wrt_tm (er psi B2) (a_Var_f x)).
Proof.
  intros P psi q q' A1 B1 A2 B2 [W1 [W2 [I1 [I2 C]]]].
  rewrite !er_SSigma in C.
  destruct (conv_inv_SSigma _ _ _ _ _ _ C) as [E [CA CB]].
  simpl in W1, W2. destruct W1, W2.
  repeat split; auto.
  - intros x g Hb Hn. specialize (I1 x g Hb Hn). simpl in I1. fsetdec.
  - intros x g Hb Hn. specialize (I1 x g Hb Hn). simpl in I1. fsetdec.
  - intros x g Hb Hn. specialize (I2 x g Hb Hn). simpl in I2. fsetdec.
  - intros x g Hb Hn. specialize (I2 x g Hb Hn). simpl in I2. fsetdec.
Qed.

Lemma SD_Sum_inv : forall P psi A1 B1 A2 B2,
  SD P psi (a_Sum A1 B1) (a_Sum A2 B2) ->
  wf 0 A1 /\ wf 0 B1 /\ wf 0 A2 /\ wf 0 B2 /\
  InvP P psi A1 /\ InvP P psi B1 /\ InvP P psi A2 /\ InvP P psi B2 /\
  conv (er psi A1) (er psi A2) /\ conv (er psi B1) (er psi B2).
Proof.
  intros P psi A1 B1 A2 B2 [W1 [W2 [I1 [I2 C]]]].
  simpl in C. destruct (conv_inv_Sum _ _ _ _ C) as [CA CB].
  simpl in W1, W2. destruct W1, W2.
  repeat split; auto.
  - intros x g Hb Hn. specialize (I1 x g Hb Hn). simpl in I1. fsetdec.
  - intros x g Hb Hn. specialize (I1 x g Hb Hn). simpl in I1. fsetdec.
  - intros x g Hb Hn. specialize (I2 x g Hb Hn). simpl in I2. fsetdec.
  - intros x g Hb Hn. specialize (I2 x g Hb Hn). simpl in I2. fsetdec.
Qed.

Open Scope nat_scope.
Local Open Scope grade_scope.

Ltac sdsplit := unfold SD; repeat split; auto.

Lemma DefEq_SD_mut :
  (forall P psi a b, DefEq P psi a b -> SD P psi a b) /\
  (forall P phi phi0 a b, CDefEq P phi phi0 a b -> SC P phi phi0 a b).
Proof.
  apply DefEq_mutind.
  - (* Refl *)
    intros P psi a Hg. unfold SD. repeat split.
    + eapply Grade_wf; eauto.
    + eapply Grade_wf; eauto.
    + apply Grade_inv; auto.
    + apply Grade_inv; auto.
    + apply conv_refl.
  - (* Trans *)
    intros P psi a c b H1 IH1 H2 IH2.
    destruct IH1 as [Wa [Wb [Ia [Ib C1]]]]. destruct IH2 as [_ [Wc [_ [Ic C2]]]].
    unfold SD. repeat split; auto. eapply conv_trans; eauto.
  - (* Sym *)
    intros P psi b a H IH.
    destruct IH as [Wa [Wb [Ia [Ib C]]]].
    unfold SD. repeat split; auto. apply conv_sym; auto.
  - (* Beta *)
    intros P psi a b Hg1 Hs Hg2. unfold SD. repeat split.
    + eapply Grade_wf; eauto.
    + eapply Grade_wf; eauto.
    + apply Grade_inv; auto.
    + apply Grade_inv; auto.
    + apply conv_par. eapply Step_par; eauto.
  - (* Pi *)
    intros L P psi psi0 A1 B1 A2 B2 H1 IH1 H2 IH2.
    destruct IH1 as [WA1 [WA2 [IA1 [IA2 CA]]]].
    destruct (body_SD _ _ _ _ _ _ IH2) as [WB1 [WB2 [IB1 [IB2 [y [Hy CB]]]]]].
    unfold SD; repeat split; try (simpl; auto; fail).
    + intros x g Hb Hn; simpl; apply notin_union; [exact (IA1 x g Hb Hn) | exact (IB1 x g Hb Hn)].
    + intros x g Hb Hn; simpl; apply notin_union; [exact (IA2 x g Hb Hn) | exact (IB2 x g Hb Hn)].
    + rewrite !er_Pi. eapply cv_Pi with (y := y); auto using er_wf, er_wf0; fsetdec.
  - (* Abs *)
    intros L P psi psi0 A1 b1 A2 b2 H1 IH1 H2 IH2.
    destruct IH1 as [WA1 [WA2 IHA]].
    destruct (body_SD _ _ _ _ _ _ IH2) as [WB1 [WB2 [IB1 [IB2 [y [Hy CB]]]]]].
    unfold SD; repeat split; try (simpl; auto; fail).
    + intros x g Hb Hn; rewrite er_Abs; simpl; apply notin_union;
        [eapply ea_fv; eauto; intros; apply IHA; auto | exact (IB1 x g Hb Hn)].
    + intros x g Hb Hn; rewrite er_Abs; simpl; apply notin_union;
        [eapply ea_fv; eauto; intros; apply IHA; auto | exact (IB2 x g Hb Hn)].
    + rewrite !er_Abs. eapply cv_Abs with (y := y); auto using er_wf, er_wf0, ea_wf; try fsetdec.
      apply ea_conv. intros. apply IHA; auto.
  - (* App *)
    intros P psi b1 psi0 a1 b2 a2 H1 IH1 H2 IH2.
    destruct IH1 as [WB1 [WB2 [IB1 [IB2 CB]]]].
    destruct IH2 as [WA1 [WA2 IHA]].
    unfold SD; repeat split; try (simpl; auto; fail).
    + intros x g Hb Hn; rewrite er_App; simpl; apply notin_union;
        [exact (IB1 x g Hb Hn) | eapply ea_fv; eauto; intros; apply IHA; auto].
    + intros x g Hb Hn; rewrite er_App; simpl; apply notin_union;
        [exact (IB2 x g Hb Hn) | eapply ea_fv; eauto; intros; apply IHA; auto].
    + rewrite !er_App. apply cv_App; auto using er_wf0, ea_wf.
      apply ea_conv. intros. apply IHA; auto.
  - (* PiFst *)
    intros P psi A1 A2 psi0 B1 B2 H IH.
    destruct (SD_Pi_inv _ _ _ _ _ _ _ _ IH) as [E [WA1 [WB1 [WA2 [WB2 [IA1 [IB1 [IA2 [IB2 [CA CB]]]]]]]]]].
    unfold SD. repeat split; auto.
  - (* PiSnd *)
    intros P psi B1 a1 B2 a2 psi0 A1 A2 H1 IH1 H2 IH2.
    destruct (SD_Pi_inv _ _ _ _ _ _ _ _ IH1) as [E [WA1 [WB1 [WA2 [WB2 [IA1 [IB1 [IA2 [IB2 [CA CB]]]]]]]]]].
    destruct IH2 as [Wa1 [Wa2 [Ia1 [Ia2 Ca]]]].
    apply SD_open; auto.
  - (* WSigma *)
    intros L P psi psi0 A1 B1 A2 B2 H1 IH1 H2 IH2.
    destruct IH1 as [WA1 [WA2 [IA1 [IA2 CA]]]].
    destruct (body_SD _ _ _ _ _ _ IH2) as [WB1 [WB2 [IB1 [IB2 [y [Hy CB]]]]]].
    unfold SD; repeat split; try (simpl; auto; fail).
    + intros x g Hb Hn; simpl; apply notin_union; [exact (IA1 x g Hb Hn) | exact (IB1 x g Hb Hn)].
    + intros x g Hb Hn; simpl; apply notin_union; [exact (IA2 x g Hb Hn) | exact (IB2 x g Hb Hn)].
    + rewrite !er_WSigma. eapply cv_WSigma with (y := y); auto using er_wf, er_wf0; fsetdec.
  - (* WSigmaFst *)
    intros P psi A1 A2 psi0 B1 B2 H IH.
    destruct (SD_WSigma_inv _ _ _ _ _ _ _ _ IH) as [E [WA1 [WB1 [WA2 [WB2 [IA1 [IB1 [IA2 [IB2 [CA CB]]]]]]]]]].
    unfold SD. repeat split; auto.
  - (* WSigmaSnd *)
    intros P psi B1 a B2 psi0 A1 A2 H IH Hg.
    destruct (SD_WSigma_inv _ _ _ _ _ _ _ _ IH) as [E [WA1 [WB1 [WA2 [WB2 [IA1 [IB1 [IA2 [IB2 [CA CB]]]]]]]]]].
    pose proof (Grade_wf _ _ _ Hg) as Wa. pose proof (Grade_inv _ _ _ Hg) as Ia.
    apply SD_open; auto. apply conv_refl.
  - (* WPair *)
    intros P psi a1 psi0 b1 a2 b2 H1 IH1 H2 IH2.
    destruct IH1 as [WA1 [WA2 IHA]].
    destruct IH2 as [WB1 [WB2 [IB1 [IB2 CB]]]].
    unfold SD; repeat split; try (simpl; auto; fail).
    + intros x g Hb Hn; rewrite er_WPair; simpl; apply notin_union;
        [eapply ea_fv; eauto; intros; apply IHA; auto | exact (IB1 x g Hb Hn)].
    + intros x g Hb Hn; rewrite er_WPair; simpl; apply notin_union;
        [eapply ea_fv; eauto; intros; apply IHA; auto | exact (IB2 x g Hb Hn)].
    + rewrite !er_WPair. apply cv_WPair; auto using er_wf0, ea_wf.
      apply ea_conv. intros. apply IHA; auto.
  - (* LetPair *)
    intros L P psi psi0 a1 b1 a2 b2 H1 IH1 H2 IH2.
    destruct IH1 as [WA1 [WA2 [IA1 [IA2 CA]]]].
    destruct (body_SD _ _ _ _ _ _ IH2) as [WB1 [WB2 [IB1 [IB2 [y [Hy CB]]]]]].
    unfold SD; repeat split; try (simpl; auto; fail).
    + intros x g Hb Hn; simpl; apply notin_union; [exact (IA1 x g Hb Hn) | exact (IB1 x g Hb Hn)].
    + intros x g Hb Hn; simpl; apply notin_union; [exact (IA2 x g Hb Hn) | exact (IB2 x g Hb Hn)].
    + simpl. eapply cv_LetPair with (y := y); auto using er_wf, er_wf0; fsetdec.
  - (* SSigma *)
    intros L P psi psi0 A1 B1 A2 B2 H1 IH1 H2 IH2.
    destruct IH1 as [WA1 [WA2 [IA1 [IA2 CA]]]].
    destruct (body_SD _ _ _ _ _ _ IH2) as [WB1 [WB2 [IB1 [IB2 [y [Hy CB]]]]]].
    unfold SD; repeat split; try (simpl; auto; fail).
    + intros x g Hb Hn; simpl; apply notin_union; [exact (IA1 x g Hb Hn) | exact (IB1 x g Hb Hn)].
    + intros x g Hb Hn; simpl; apply notin_union; [exact (IA2 x g Hb Hn) | exact (IB2 x g Hb Hn)].
    + rewrite !er_SSigma. eapply cv_SSigma with (y := y); auto using er_wf, er_wf0; fsetdec.
  - (* SSigmaFst *)
    intros P psi A1 A2 psi0 B1 B2 H IH.
    destruct (SD_SSigma_inv _ _ _ _ _ _ _ _ IH) as [E [WA1 [WB1 [WA2 [WB2 [IA1 [IB1 [IA2 [IB2 [CA CB]]]]]]]]]].
    unfold SD. repeat split; auto.
  - (* SSigmaSnd *)
    intros P psi B1 a1 B2 a2 psi0 A1 A2 H1 IH1 H2 IH2.
    destruct (SD_SSigma_inv _ _ _ _ _ _ _ _ IH1) as [E [WA1 [WB1 [WA2 [WB2 [IA1 [IB1 [IA2 [IB2 [CA CB]]]]]]]]]].
    destruct IH2 as [Wa1 [Wa2 [Ia1 [Ia2 Ca]]]].
    apply SD_open; auto.
  - (* SPair *)
    intros P psi a1 psi0 b1 a2 b2 H1 IH1 H2 IH2.
    destruct IH1 as [WA1 [WA2 IHA]].
    destruct IH2 as [WB1 [WB2 [IB1 [IB2 CB]]]].
    unfold SD; repeat split; try (simpl; auto; fail).
    + intros x g Hb Hn; rewrite er_SPair; simpl; apply notin_union;
        [eapply ea_fv; eauto; intros; apply IHA; auto | exact (IB1 x g Hb Hn)].
    + intros x g Hb Hn; rewrite er_SPair; simpl; apply notin_union;
        [eapply ea_fv; eauto; intros; apply IHA; auto | exact (IB2 x g Hb Hn)].
    + rewrite !er_SPair. apply cv_SPair; auto using er_wf0, ea_wf.
      apply ea_conv. intros. apply IHA; auto.
  - (* Proj1 *)
    intros P psi psi0 a1 a2 H IH Hle.
    destruct IH as [W1 [W2 [I1 [I2 C]]]].
    unfold SD. repeat split; simpl; auto. apply cv_Proj1; auto.
  - (* Proj2 *)
    intros P psi psi0 a1 a2 H IH.
    destruct IH as [W1 [W2 [I1 [I2 C]]]].
    unfold SD. repeat split; simpl; auto. apply cv_Proj2; auto.
  - (* Sum *)
    intros P psi A1 A2 A1' A2' H1 IH1 H2 IH2.
    destruct IH1 as [WA1 [WA2 [IA1 [IA2 CA]]]]. destruct IH2 as [WB1 [WB2 [IB1 [IB2 CB]]]].
    unfold SD; repeat split; try (simpl; auto; fail).
    + intros x g Hb Hn; simpl; apply notin_union; [exact (IA1 x g Hb Hn) | exact (IB1 x g Hb Hn)].
    + intros x g Hb Hn; simpl; apply notin_union; [exact (IA2 x g Hb Hn) | exact (IB2 x g Hb Hn)].
    + simpl. apply cv_Sum; auto using er_wf0.
  - (* SumFst *)
    intros P psi A1 A1' A2 A2' H IH.
    destruct (SD_Sum_inv _ _ _ _ _ _ IH) as [WA1 [WB1 [WA2 [WB2 [IA1 [IB1 [IA2 [IB2 [CA CB]]]]]]]]].
    unfold SD. repeat split; auto.
  - (* SumSnd *)
    intros P psi A2 A2' A1 A1' H IH.
    destruct (SD_Sum_inv _ _ _ _ _ _ IH) as [WA1 [WB1 [WA2 [WB2 [IA1 [IB1 [IA2 [IB2 [CA CB]]]]]]]]].
    unfold SD. repeat split; auto.
  - (* Inj1 *)
    intros P psi a1 a1' H IH.
    destruct IH as [W1 [W2 [I1 [I2 C]]]].
    unfold SD. repeat split; simpl; auto. apply cv_Inj1; auto.
  - (* Inj2 *)
    intros P psi a2 a2' H IH.
    destruct IH as [W1 [W2 [I1 [I2 C]]]].
    unfold SD. repeat split; simpl; auto. apply cv_Inj2; auto.
  - (* Case *)
    intros P psi psi0 a b1 b2 a' b1' b2' H1 IH1 H2 IH2 H3 IH3 Hle.
    destruct IH1 as [Wa [Wa' [Ia [Ia' Ca]]]].
    destruct IH2 as [Wb1 [Wb1' [Ib1 [Ib1' Cb1]]]].
    destruct IH3 as [Wb2 [Wb2' [Ib2 [Ib2' Cb2]]]].
    unfold SD; repeat split; try (simpl; auto; fail).
    + intros x g Hb Hn; simpl; repeat apply notin_union;
        [exact (Ia x g Hb Hn) | exact (Ib1 x g Hb Hn) | exact (Ib2 x g Hb Hn)].
    + intros x g Hb Hn; simpl; repeat apply notin_union;
        [exact (Ia' x g Hb Hn) | exact (Ib1' x g Hb Hn) | exact (Ib2' x g Hb Hn)].
    + simpl. apply cv_Case; auto using er_wf0.
  - (* TyUnit *)
    intros P psi Hu. unfold SD. repeat split; simpl; auto.
    + intros x g Hb Hn. simpl. fsetdec.
    + intros x g Hb Hn. simpl. fsetdec.
    + apply conv_refl.
  - (* TmUnit *)
    intros P psi Hu. unfold SD. repeat split; simpl; auto.
    + intros x g Hb Hn. simpl. fsetdec.
    + intros x g Hb Hn. simpl. fsetdec.
    + apply conv_refl.
  - (* SubstIrrel *)
    intros L P phi b1 a1 b2 a2 psi Hl1 Hl2 T1 T2 H IH Hn.
    destruct (body_SD _ _ _ _ _ _ IH) as [WB1 [WB2 [IB1 [IB2 [y [Hy CB]]]]]].
    pose proof (lc_wf _ Hl1) as Wa1. pose proof (lc_wf _ Hl2) as Wa2.
    assert (Ind1 : forall u v, open_tm_wrt_tm (er phi b1) u = open_tm_wrt_tm (er phi b1) v).
    { intros u v. pick fresh x for L. destruct (IH x ltac:(auto)) as [_ [_ [I1 _]]].
      pose proof (I1 x psi ltac:(auto) Hn) as H1. rewrite er_open_var in H1.
      unfold open_tm_wrt_tm. eapply open_indep. exact H1. }
    assert (Ind2 : forall u v, open_tm_wrt_tm (er phi b2) u = open_tm_wrt_tm (er phi b2) v).
    { intros u v. pick fresh x for L. destruct (IH x ltac:(auto)) as [_ [_ [_ [I2 _]]]].
      pose proof (I2 x psi ltac:(auto) Hn) as H1. rewrite er_open_var in H1.
      unfold open_tm_wrt_tm. eapply open_indep. exact H1. }
    unfold SD. repeat split.
    + apply open_wf0; auto.
    + apply open_wf0; auto.
    + intros x g Hb Hn'. rewrite er_open. rewrite (Ind1 _ a_TmUnit).
      apply fv_open_notin; [exact (IB1 x g Hb Hn') | simpl; fsetdec].
    + intros x g Hb Hn'. rewrite er_open. rewrite (Ind2 _ a_TmUnit).
      apply fv_open_notin; [exact (IB2 x g Hb Hn') | simpl; fsetdec].
    + rewrite !er_open. rewrite (Ind1 _ a_TmUnit). rewrite (Ind2 _ a_TmUnit).
      eapply conv_open with (y := y) (u := a_TmUnit) (u' := a_TmUnit);
        auto using er_wf, er_wf0, conv_refl; try fsetdec.
  - (* CDefEq_Leq *)
    intros P phi phi0 a b Hle H IH.
    destruct IH as [W1 [W2 [I1 [I2 C]]]].
    unfold SC. split; [auto | split; [auto | intros _; repeat split; auto]].
  - (* CDefEq_Nleq *)
    intros P phi phi0 a b Hl1 Hl2 Hn Hu.
    unfold SC. split; [apply lc_wf; auto | split; [apply lc_wf; auto | intros Hc; exfalso; apply Hn; exact Hc]].
Qed.

Open Scope nat_scope.

Lemma wf_lc_n : forall n a, size a <= n -> wf 0 a -> lc_tm a.
Proof.
  induction n; intros a Hs Hw.
  - destruct a; simpl in Hs; lia.
  - assert (IH : forall B, size B <= n -> wf 1 B -> forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x))).
    { intros B HB W x. apply IHn. rewrite size_open0; auto. apply open_wf0; simpl; auto. }
    destruct a; simpl in Hs, Hw; repeat match goal with H : _ /\ _ |- _ => destruct H end; try lia.
    all: try (constructor; solve [ (apply IHn; [lia|assumption]) | (intros; apply IH; [lia|assumption]) | assumption ]).
Qed.

Lemma wf_lc : forall a, wf 0 a -> lc_tm a.
Proof. intros. eapply wf_lc_n; eauto. Qed.

Lemma er_hd : forall psi t, hd (er psi t) = hd t.
Proof. intros psi t0. destruct t0; simpl; auto. Qed.

Lemma consistent_of_hd : forall a b, ValueType a -> ValueType b -> hd a = hd b -> Consistent a b.
Proof.
  intros a b Ha Hb E.
  inversion Ha; subst; inversion Hb; subst; simpl in E; try discriminate; try (injection E; intros; subst);
    try (constructor; assumption).
Qed.

Lemma value_of_hd : forall a, lc_tm a -> hd a <> H_other -> ValueType a.
Proof.
  intros a Hl H. destruct a; simpl in H; try (exfalso; apply H; reflexivity).
  - constructor.
  - inversion Hl; subst. constructor; auto.
  - constructor.
  - inversion Hl; subst. constructor; auto.
  - inversion Hl; subst. constructor; auto.
  - inversion Hl; subst. constructor; auto.
Qed.

Lemma value_hd : forall a, ValueType a -> hd a <> H_other.
Proof. intros a H. inversion H; simpl; discriminate. Qed.

Lemma hd_other_dec : forall a, {hd a = H_other} + {hd a <> H_other}.
Proof. intros a. destruct a; simpl; first [ left; reflexivity | right; discriminate ]. Qed.

Set Implicit Arguments.

Theorem DefEq_Consistent : forall S D A B, DefEq S D A B -> Consistent A B.
Proof.
  intros S D A B H.
  destruct (proj1 DefEq_SD_mut _ _ _ _ H) as [WA [WB [IA [IB C]]]].
  pose proof (wf_lc _ WA) as LA. pose proof (wf_lc _ WB) as LB.
  destruct (hd_other_dec A) as [HA | HA].
  - apply Consistent_a_Step_R; auto. intro V. apply (value_hd _ V). exact HA.
  - destruct (hd_other_dec B) as [HB | HB].
    + apply Consistent_a_Step_L; auto. intro V. apply (value_hd _ V). exact HB.
    + apply consistent_of_hd; [apply value_of_hd; auto | apply value_of_hd; auto | ].
      pose proof (conv_hd _ _ C) as E. rewrite !er_hd in E. apply E; auto.
Qed.

