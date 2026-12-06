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

Theorem encoding_complete: forall sctx A ee e,
  styping sctx ee A e ->
  has_type (ctx_sw sctx) e inf A.
Proof.
  assert (Hrefl : forall T, sub T T).
  { induction T; constructor; auto using sandl, sandr. }
  assert (Hsuniq : forall G ee T e, styping G ee T e -> suniq G).
  { intros G ee T e H; induction H; auto. inversion IHstyping; auto. }
  assert (Hbinds : forall G x T, sbinds x T G -> sub (ctx_sw G) (rcd x T)).
  { induction G as [|[y U] G IH]; intros x T Hb; unfold sbinds in Hb; simpl in *.
    - contradiction.
    - destruct Hb as [Heq | Hin].
      + inversion Heq; subst. apply sandr. apply Hrefl.
      + apply sandl. apply IH. exact Hin. }
  assert (Hnotin : forall G x C, ~ In x (sdom G) -> sub (ctx_sw G) (rcd x C) -> False).
  { induction G as [|[y U] G IH]; intros x C Hn Hs; simpl in *.
    - inversion Hs.
    - inversion Hs; subst.
      + eapply IH; eauto.
      + match goal with Hr : sub (rcd _ _) (rcd _ _) |- _ => inversion Hr; subst end.
        apply Hn. left. reflexivity. }
  assert (Hcont : forall T x C, sub T (rcd x C) -> contains x T).
  { intros T x C Hs. remember (rcd x C) as R. revert x C HeqR.
    induction Hs; intros; try discriminate.
    - apply ct_andl. eauto.
    - apply ct_andr. eauto.
    - inversion HeqR; subst. apply ct_rcd. }
  assert (Hgord_rcd : forall x T C, gord C -> sub (rcd x T) C -> exists C', C = rcd x C').
  { intros x T C Hg Hs. inversion Hs; subst; inversion Hg; subst; eauto. }
  intros G A ee e H. induction H.
  - apply tlit.
  - apply tunit.
  - apply tproj. apply tann. eapply tsub. apply tctx. apply Hbinds. assumption.
  - simpl in IHstyping.
    pose proof (Hsuniq _ _ _ _ H) as Hu. inversion Hu; subst.
    eapply tlam with (A' := A).
    + intros [C [Hg [Hs1 Hs2]]].
      destruct (Hgord_rcd _ _ _ Hg Hs2) as [C' ->].
      eapply Hnotin; eauto.
    + apply ext_wh.
    + apply Hrefl.
    + eapply tsub. exact IHstyping. apply Hrefl.
  - eapply tapp. exact IHstyping1. eapply tsub. exact IHstyping2. apply Hrefl.
  - eapply tbox. apply trec. apply tctx.
    apply tmrg.
    + eapply tbox. apply tproj. apply tctx. exact IHstyping1.
    + eapply tbox. apply tproj. apply tann. eapply tsub. apply tctx.
      apply sandl. apply Hrefl. exact IHstyping2.
    + assumption.
    + intros [C [Hg [Hs1 Hs2]]].
      destruct (Hgord_rcd _ _ _ Hg Hs1) as [C' ->].
      apply H4. eapply Hcont; eauto.
  - apply tann. eapply tsub. exact IHstyping. assumption.
Qed.

Print Assumptions encoding_complete.
