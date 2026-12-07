Require Import Program.Equality.

Require Import Metalib.Metatheory.

Require Import Language Infra.

Definition i : Set := nat.

Definition sctx : Set := list ( i * typ ).

Inductive sexp :=
  | se_i : nat -> sexp
  | se_lit : nat -> sexp
  | se_unit : sexp
  | se_abs : nat -> sexp -> sexp
  | se_app : sexp -> sexp -> sexp
  | se_merge : sexp -> sexp -> sexp.

Inductive lityp : typ -> Prop :=
  | li_int : lityp int
  | li_top : lityp top
  | li_arr : forall (A B:typ),
      lityp A ->
      lityp B ->
      lityp (arr A B)
  | li_and : forall (A B:typ),
      lityp A ->
      lityp B ->
      lityp (and A B).

Definition sbinds (x : i) (A : typ) (E : list (i * typ)) : Prop := In (x, A) E.

Fixpoint sdom (E : list (i * typ)) {struct E} : list i :=
  match E with
    | nil => nil
    | (x, A) :: E' => cons x (sdom E')
  end.

Inductive suniq : list (i * typ) -> Prop :=
  | suniq_nil :
      suniq nil
  | suniq_push : forall x A E,
      suniq E ->
      ~ In x (sdom E) ->
      suniq (cons (x, A) E).

Fixpoint ctx_sw (E : list (i * typ)) {struct E} : typ :=
  match E with
    | nil => top
    | (x, A) :: E' => and (ctx_sw E') (rcd x A)
  end.

Inductive contains: nat -> typ -> Prop:=
  | ct_rcd : forall x A,
      contains x (rcd x A)
  | ct_andl : forall x A B,
      contains x A ->
      contains x (and A B)
  | ct_andr : forall x A B,
      contains x B ->
      contains x (and A B).

Definition fresh x A := ~ (contains x A).

Inductive styping : sctx -> sexp -> typ -> exp -> Prop :=
  | styping_lit : forall (G:sctx) (i5:i),
      suniq  G  ->
      styping G (se_lit i5) int (lit i5)
  | styping_top : forall (G:sctx),
      suniq  G  ->
      styping G se_unit top unit
  | styping_var : forall (G:sctx) (x:i) (A:typ),
      suniq G  ->
      sbinds  x A G  ->
      lityp A ->
      styping G (se_i x) A (proj  ( (ann ctx (rcd x A)) )  x)
  | styping_abs : forall (G:sctx) (x:i) (A:typ) (ee:sexp) (B:typ) (e:exp),
      styping  (cons ( x , A )  G )  ee B e ->
      lityp A ->
      lityp B ->
      styping G (se_abs x ee) (arr A B) (ann (lam wh e) (arr (rcd x A) B))
  | styping_app : forall (G:sctx) (ee1 ee2:sexp) (B:typ) (e1 e2:exp) (A:typ),
      styping G ee1 (arr A B) e1 ->
      styping G ee2 A e2 ->
      lityp A ->
      lityp B ->
      styping G (se_app ee1 ee2) B (app e1 e2)
  | styping_merge : forall (G:sctx) (ee1 ee2:sexp) (B:typ) (e1 e2:exp) (A:typ) (m:nat),
    styping G ee1 A e1 ->
    styping G ee2 B e2 ->
    lityp A ->
    lityp B ->
    disjoint A B ->
    fresh m A ->
    styping G (se_merge ee1 ee2) (and A B) (box (rec m ctx) (merge (box (proj ctx m) e1) (box (proj (ann ctx (rcd m (ctx_sw G))) m) e2)))
  | styping_sub : forall (G:sctx) (ee1 ee2:sexp) (B:typ) (e1 e2:exp) (A:typ) (m:nat),
    styping G ee1 A e1 ->
    lityp A ->
    lityp B ->
    sub A B ->
    styping G ee1 B (ann e1 B).

Lemma sub_refl : forall A, sub A A.
Proof.
  induction A; try constructor; auto using sub, sandl, sandr.
Qed.

Lemma styping_suniq : forall G ee A e, styping G ee A e -> suniq G.
Proof.
  intros G ee A e H. induction H; auto.
  inversion IHstyping; auto.
Qed.

Lemma sub_rcd_inv : forall x A C, gord C -> sub (rcd x A) C -> exists C', C = rcd x C'.
Proof.
  intros x A C Hg H. inversion H; subst; try (inversion Hg; fail).
  eexists; reflexivity.
Qed.

Lemma sub_rcd_ctx : forall E x C, sub (ctx_sw E) (rcd x C) -> In x (sdom E).
Proof.
  induction E as [|[y B] E IH]; intros x C H; simpl in *.
  - inversion H.
  - inversion H; subst.
    + right. eapply IH; eauto.
    + match goal with Hs : sub (rcd _ _) (rcd _ _) |- _ => inversion Hs; subst end. left. reflexivity.
Qed.

Lemma sub_rcd_contains : forall A m C, sub A (rcd m C) -> contains m A.
Proof.
  intros A m C H. remember (rcd m C) as T. induction H; inversion HeqT; subst;
    auto using contains.
Qed.

Lemma disj_ctx : forall E x A, ~ In x (sdom E) -> disjoint (ctx_sw E) (rcd x A).
Proof.
  intros E x A Hn [C [Hg [H1 H2]]].
  destruct (sub_rcd_inv _ _ _ Hg H2) as [C' ->].
  apply Hn. eapply sub_rcd_ctx; eauto.
Qed.

Lemma disj_rcd : forall m G A, ~ contains m A -> disjoint (rcd m G) A.
Proof.
  intros m G A Hn [C [Hg [H1 H2]]].
  destruct (sub_rcd_inv _ _ _ Hg H1) as [C' ->].
  apply Hn. eapply sub_rcd_contains; eauto.
Qed.

Lemma sub_ctx_rcd : forall E x A, sbinds x A E -> sub (ctx_sw E) (rcd x A).
Proof.
  induction E as [|[y B] E IH]; intros x A H; simpl in *.
  - destruct H.
  - destruct H as [H|H].
    + inversion H; subst. apply sandr. apply srcd. apply sub_refl.
    + apply sandl. apply IH. exact H.
Qed.

Theorem encoding_complete: forall sctx A ee e,
  styping sctx ee A e ->
  has_type (ctx_sw sctx) e inf A.
Proof.
  intros G A ee e H. induction H.
  - apply tlit.
  - apply tunit.
  - apply tproj. apply tann. eapply tsub; [apply tctx|]. apply sub_ctx_rcd. auto.
  - pose proof (styping_suniq _ _ _ _ H) as Hu. inversion Hu; subst.
    eapply tlam with (A' := A) (fm := wh).
    + apply disj_ctx. auto.
    + constructor.
    + apply sub_refl.
    + eapply tsub; [exact IHstyping | apply sub_refl].
  - eapply tapp; [exact IHstyping1|]. eapply tsub; [exact IHstyping2 | apply sub_refl].
  - eapply tbox.
    + apply trec. apply tctx.
    + eapply tmrg.
      * eapply tbox; [apply tproj; apply tctx | exact IHstyping1].
      * eapply tbox; [|exact IHstyping2].
        apply tproj. apply tann. eapply tsub; [apply tctx|]. apply sandl. apply sub_refl.
      * assumption.
      * apply disj_rcd. assumption.
  - apply tann. eapply tsub; [exact IHstyping | assumption].
Qed.
