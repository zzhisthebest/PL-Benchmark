Require Import Program.Equality.

Require Import Metalib.Metatheory.

Require Import Lia.

Require Import Language Infra.

(** ** Basic facts about values and steps *)

Lemma value_no_step : forall e, value e -> forall v e', ~ step v e e'.
Proof.
  intros e H. induction H; intros v0 e' S; inversion S; subst;
  first [ eapply IHvalue1; eassumption | eapply IHvalue2; eassumption | eapply IHvalue; eassumption
        | match goal with H : value (ann _ _) |- _ => inversion H
          | H : ~ value _ |- _ => apply H; constructor; assumption end ].
Qed.

Lemma step_env_value : forall v e e', step v e e' -> value v.
Proof.
  intros v e e' S. induction S; auto.
  - inversion IHS; auto.
Qed.

Lemma value_closure : forall v2 fm A A' e B,
  value v2 -> ext A fm A' -> value (box v2 (ann (lam fm e) (arr A B))).
Proof.
  intros. inversion H0; subst; constructor; auto.
Qed.

Lemma ext_fun : forall A fm A1 A2, ext A fm A1 -> ext A fm A2 -> A1 = A2.
Proof.
  intros. inversion H; subst; inversion H0; subst; auto.
Qed.

Lemma constr_fun : forall A v fm v3 v3',
  constr A v fm v3 -> constr A v fm v3' -> v3 = v3'.
Proof.
  intros. inversion H; subst; inversion H0; subst; auto.
Qed.

Lemma genv_fun : forall A v, genv A v -> forall v', genv A v' -> v = v'.
Proof.
  intros A v H. induction H; intros v' H'; inversion H'; subst; auto.
  - f_equal. f_equal. f_equal. auto. 
  - f_equal; auto.
  - f_equal; auto.
Qed.

Lemma cast_toplike : forall v C v', casting v C v' -> toplike C -> genv C v'.
Proof.
  intros v C v' H. induction H; intros T; auto.
  - constructor.
  - inversion T.
  - inversion T; subst. constructor; auto.
  - inversion T; subst. constructor; auto.
  - exfalso. inversion T; subst. auto.
Qed.

Lemma toplike_dec : forall C, toplike C \/ ~ toplike C.
Proof.
  induction C.
  - right. intro Ht. inversion Ht.
  - left. constructor.
  - destruct IHC1, IHC2.
    + left. constructor; auto.
    + right. intro Ht. inversion Ht; auto.
    + right. intro Ht. inversion Ht; auto.
    + right. intro Ht. inversion Ht; auto.
  - destruct IHC.
    + left. constructor; auto.
    + right. intro Ht. inversion Ht; auto.
  - destruct IHC2.
    + left. constructor; auto.
    + right. intro Ht. inversion Ht; auto.
Qed.

(** ** Subtyping *)

Lemma sub_refl : forall A, sub A A.
Proof.
  induction A; constructor; auto.
  - apply sandl; auto.
  - apply sandr; auto.
Qed.

Fixpoint size (t : typ) : nat :=
  match t with
  | int => 1
  | top => 1
  | and a b => S (size a + size b)
  | rcd _ a => S (size a)
  | arr a b => S (size a + size b)
  end.

Ltac trans_tac := simpl in *; lia.

Ltac trans_ih IH :=
  match goal with
  | |- sub ?X ?Z =>
    multimatch goal with
    | H1 : sub X ?Y, H2 : sub ?Y Z |- _ =>
      eapply IH with (B := Y); [ trans_tac | exact H1 | exact H2 ]
    end
  end.

Lemma sub_trans_aux : forall n A B C, size A + size B + size C <= n ->
  sub A B -> sub B C -> sub A C.
Proof.
  induction n; intros A B C Hn H1 H2.
  - destruct A, B, C; simpl in Hn; lia.
  - pose proof H1 as H1'.
    inversion H1; subst.
    + exact H2.
    + inversion H2; subst.
      * apply stop.
      * apply sand; trans_ih IHn.
    + inversion H2; subst.
      * apply stop.
      * apply sand; trans_ih IHn.
      * trans_ih IHn.
      * trans_ih IHn.
    + apply sandl. trans_ih IHn.
    + apply sandr. trans_ih IHn.
    + inversion H2; subst.
      * apply stop.
      * apply sand; trans_ih IHn.
      * constructor. trans_ih IHn.
    + inversion H2; subst.
      * apply stop.
      * apply sand; trans_ih IHn.
      * constructor; trans_ih IHn.
Qed.

Lemma sub_trans : forall A B C, sub A B -> sub B C -> sub A C.
Proof.
  intros. eapply sub_trans_aux with (n := size A + size B + size C); eauto.
Qed.

(** ** Top-like / gord types *)

Lemma gord_not_toplike : forall C, gord C -> ~ toplike C.
Proof.
  intros C H. induction H; intro T; inversion T; auto.
Qed.

Lemma sub_top_toplike : forall A C, sub A C -> A = top -> toplike C.
Proof.
  intros A C H. induction H; intro E; try discriminate; subst.
  - constructor.
  - constructor; auto.
Qed.

Lemma disjoint_top : forall A, disjoint top A.
Proof.
  intros A [C [Hg [Hs _]]].
  eapply gord_not_toplike; eauto using sub_top_toplike.
Qed.

(** ** Covariant-only subtyping (ignores arrow domains) *)

Inductive subc : typ -> typ -> Prop :=
  | cint : subc int int
  | ctop : forall A, subc A top
  | cand : forall A B C, subc A B -> subc A C -> subc A (and B C)
  | candl : forall A B C, subc A C -> subc (and A B) C
  | candr : forall A B C, subc B C -> subc (and A B) C
  | crcd : forall x A B, subc A B -> subc (rcd x A) (rcd x B)
  | carr : forall A B C D, subc B D -> subc (arr A B) (arr C D).

Lemma sub_subc : forall A B, sub A B -> subc A B.
Proof.
  intros A B H. induction H; eauto using cint, ctop, cand, candl, candr, crcd, carr.
Qed.

Lemma subc_and_inv : forall A D, subc A D -> forall B C, D = and B C -> subc A B /\ subc A C.
Proof.
  intros A D H. induction H; intros B0 C0 E; try discriminate.
  - inversion E; subst. auto.
  - destruct (IHsubc _ _ E). split; apply candl; auto.
  - destruct (IHsubc _ _ E). split; apply candr; auto.
Qed.

Lemma subc_int : forall A D, subc A D -> D = int -> sub A int.
Proof.
  intros A D H. induction H; intro E; try discriminate; subst.
  - constructor.
  - apply sandl; auto.
  - apply sandr; auto.
Qed.

Lemma subc_rcd : forall A D, subc A D -> forall x Y, D = rcd x Y ->
  exists Y1, sub A (rcd x Y1) /\ subc Y1 Y.
Proof.
  intros A D H. induction H; intros x0 Y0 E; try discriminate.
  - destruct (IHsubc _ _ E) as [Y1 [? ?]]. exists Y1. split; auto. apply sandl; auto.
  - destruct (IHsubc _ _ E) as [Y1 [? ?]]. exists Y1. split; auto. apply sandr; auto.
  - inversion E; subst. exists A. split; [ apply srcd, sub_refl | auto ].
Qed.

Lemma subc_arr : forall A D, subc A D -> forall X Y, D = arr X Y ->
  exists X1 Y1, sub A (arr X1 Y1) /\ subc Y1 Y.
Proof.
  intros A D H. induction H; intros X0 Y0 E; try discriminate.
  - destruct (IHsubc _ _ E) as [X1 [Y1 [? ?]]]. exists X1, Y1. split; auto. apply sandl; auto.
  - destruct (IHsubc _ _ E) as [X1 [Y1 [? ?]]]. exists X1, Y1. split; auto. apply sandr; auto.
  - inversion E; subst. exists A, B. split; [ apply sarr; apply sub_refl | auto ].
Qed.

Lemma subc_cost : forall C, ~ toplike C -> forall A1 A2, subc A1 C -> subc A2 C ->
  exists D, gord D /\ sub A1 D /\ sub A2 D.
Proof.
  induction C; intros NT A1 A2 H1 H2.
  - exists int. repeat split; try constructor; eauto using subc_int.
  - exfalso. apply NT. constructor.
  - destruct (subc_and_inv _ _ H1 _ _ eq_refl) as [H11 H12].
    destruct (subc_and_inv _ _ H2 _ _ eq_refl) as [H21 H22].
    destruct (toplike_dec C1) as [T1 | T1].
    + destruct (toplike_dec C2) as [T2 | T2].
      * exfalso. apply NT. constructor; auto.
      * apply IHC2; auto.
    + apply IHC1; auto.
  - destruct (subc_rcd _ _ H1 _ _ eq_refl) as [Y1 [S1 R1]].
    destruct (subc_rcd _ _ H2 _ _ eq_refl) as [Y2 [S2 R2]].
    destruct (IHC (fun T => NT (TL_rcd _ _ T)) _ _ R1 R2) as [D [G [? ?]]].
    exists (rcd n D). repeat split.
    + constructor; auto.
    + eapply sub_trans; eauto. constructor; auto.
    + eapply sub_trans; eauto. constructor; auto.
  - destruct (subc_arr _ _ H1 _ _ eq_refl) as [X1 [Y1 [S1 R1]]].
    destruct (subc_arr _ _ H2 _ _ eq_refl) as [X2 [Y2 [S2 R2]]].
    destruct (IHC2 (fun T => NT (TL_arr _ _ T)) _ _ R1 R2) as [D [G [? ?]]].
    exists (arr (and X1 X2) D). repeat split.
    + constructor; auto.
    + eapply sub_trans; eauto. constructor; auto. apply sandl, sub_refl.
    + eapply sub_trans; eauto. constructor; auto. apply sandr, sub_refl.
Qed.

(** ** Soundness of casting w.r.t. [subc] *)

Lemma lam_no_type : forall G fm e m A, ~ has_type G (lam fm e) m A.
Proof.
  intros G fm e m A H. inversion H; subst.
  match goal with H' : has_type _ (lam _ _) inf _ |- _ => inversion H' end.
Qed.

Lemma closure_type : forall G v fm e A B X,
  has_type G (box v (ann (lam fm e) (arr A B))) inf X ->
  exists C, X = arr C B.
Proof.
  intros G v fm e A B X H. inversion H; subst.
  match goal with H' : has_type _ (ann _ _) inf _ |- _ => inversion H'; subst end.
  - exfalso. eapply lam_no_type. eauto.
  - eauto.
Qed.

Lemma cast_subc : forall v C v', casting v C v' -> forall G A, has_type G v inf A -> subc A C.
Proof.
  intros v C v' H. induction H; intros G A0 T.
  - constructor.
  - inversion T; subst. constructor.
  - inversion T; subst; apply candl; eauto.
  - inversion T; subst; apply candr; eauto.
  - constructor; eauto.
  - inversion T; subst. constructor; eauto.
  - destruct (closure_type _ _ _ _ _ _ _ T) as [C0 E]. subst.
    constructor. apply sub_subc; auto.
  - destruct (closure_type _ _ _ _ _ _ _ T) as [C0 E]. subst.
    constructor. apply sub_subc; auto.
Qed.

(** ** Disjointness implies consistency *)

Lemma disjoint_consistent : forall G1 G2 v1 v2 A1 A2,
  has_type G1 v1 inf A1 -> has_type G2 v2 inf A2 ->
  disjoint A1 A2 -> consistencySpec v1 v2.
Proof.
  intros G1 G2 v1 v2 A1 A2 T1 T2 Dj C r1 r2 H1 H2.
  destruct (toplike_dec C) as [TL | NT].
  - eapply genv_fun; eapply cast_toplike; eauto.
  - exfalso. apply Dj.
    destruct (subc_cost C NT A1 A2 (cast_subc _ _ _ H1 _ _ T1) (cast_subc _ _ _ H2 _ _ T2))
      as [D [? [? ?]]].
    exists D. auto.
Qed.

Lemma typed_merge_consistent : forall G e1 e2 A,
  has_type G (merge e1 e2) inf A -> consistencySpec e1 e2.
Proof.
  intros G e1 e2 A H. inversion H; subst.
  - eapply disjoint_consistent; eauto.
  - auto.
Qed.

Ltac nord := try (match goal with Ho : ord _ |- _ => solve [inversion Ho] end).

Lemma cast_unique : forall v C r1, casting v C r1 ->
  forall G A, has_type G v inf A -> forall r2, casting v C r2 -> r1 = r2.
Proof.
  intros v C r1 H. induction H; intros G A0 T r2 Hc.
  - inversion Hc; subst; auto; nord.
  - inversion Hc; subst; auto; nord.
  - pose proof (typed_merge_consistent _ _ _ _ T) as Cs.
    inversion Hc; subst; nord.
    + inversion T; subst; eapply IHcasting; eauto.
    + eapply Cs; eauto.
  - pose proof (typed_merge_consistent _ _ _ _ T) as Cs.
    inversion Hc; subst; nord.
    + symmetry. eapply Cs; eauto.
    + inversion T; subst; eapply IHcasting; eauto.
  - inversion Hc; subst; nord.
    f_equal; [ eapply IHcasting1 | eapply IHcasting2 ]; eauto.
  - inversion T; subst. inversion Hc; subst; nord.
    f_equal. eapply IHcasting; eauto.
  - inversion Hc; subst.
    + reflexivity.
    + exfalso. auto.
  - inversion Hc; subst.
    + exfalso. auto.
    + eapply genv_fun; eauto.
Qed.

(** ** Typing of values is independent of the environment *)

Lemma value_any_env : forall v, value v ->
  forall G A, has_type G v inf A -> forall G', has_type G' v inf A.
Proof.
  intros v Hv. induction Hv; intros G A0 T G'.
  - inversion T; subst. constructor.
  - inversion T; subst. constructor.
  - inversion T; subst.
    + eapply tcon; eauto. eapply disjoint_consistent; eauto.
    + eapply tcon; eauto.
  - inversion T; subst. constructor. eauto.
  - inversion T; subst. econstructor; eauto.
  - inversion T; subst. econstructor; eauto.
Qed.

Ltac ns :=
  match goal with
  | Hv : value ?e, Hs : step _ ?e _ |- _ =>
    exfalso; exact (value_no_step _ Hv _ _ Hs)
  end.

Theorem gen_step_unique: forall e m A G,
  has_type G e m A -> forall v e1 e2,
  has_type top v inf G ->
  step v e e1 ->
  step v e e2 ->
  e1 = e2.
Proof.
  intros e m A G H. induction H; intros v e1' e2' Hv S1 S2.
  - inversion S1.
  - inversion S1.
  - inversion S1; subst. inversion S2; subst. reflexivity.
  - (* tmrg *)
    inversion S1; subst; inversion S2; subst; try ns.
    + (* mrgr / mrgr *)
      f_equal. eapply IHhas_type2; [ | eassumption | eassumption ].
      eapply tmrg.
      * exact Hv.
      * eapply value_any_env; eauto.
      * exact H2.
      * apply disjoint_top.
    + f_equal. erewrite IHhas_type1; eauto.
  - exfalso. eapply value_no_step with (e := merge v1 v2); [ constructor; auto | exact S1 ].
  - (* tann *)
    inversion S1; subst; inversion S2; subst; try ns; try (exfalso; eapply lam_no_type; exact H).
    + inversion H; subst. eapply cast_unique; eauto.
    + f_equal. eapply IHhas_type; eauto.
  - (* tlam *)
    inversion S1; subst; inversion S2; subst;
      try (match goal with Hh : value (lam _ _) |- _ => inversion Hh
                         | Hs : step _ (lam _ _) _ |- _ => inversion Hs end);
      reflexivity.
  - (* tapp *)
    inversion S1; subst; inversion S2; subst; try ns.
    + (* beta / beta *)
      assert (A'0 = A') by (eapply ext_fun; eauto). subst.
      assert (v1'0 = v1').
      { inversion H0; subst. eapply cast_unique; eauto. }
      subst.
      assert (v5 = v3) by (eapply constr_fun; eauto). subst.
      reflexivity.
    + exfalso. match goal with Hs : step _ (box _ _) _ |- _ =>
        eapply value_no_step; [ eapply value_closure; eauto | exact Hs ] end.
    + exfalso. match goal with Hs : step _ (box _ _) _ |- _ =>
        eapply value_no_step; [ eapply value_closure; eauto | exact Hs ] end.
    + f_equal. eapply IHhas_type1; eauto.
    + f_equal. eapply IHhas_type2; eauto.
  - (* tbox *)
    inversion S1; subst; inversion S2; subst; try ns.
    + reflexivity.
    + f_equal. eapply IHhas_type2; [ | eassumption | eassumption ].
      eapply value_any_env; [ eapply step_env_value; eassumption | exact H ].
    + exfalso. match goal with Hs1 : step ?x _ _, Hs2 : step _ ?x _ |- _ =>
        exact (value_no_step _ (step_env_value _ _ _ Hs1) _ _ Hs2) end.
    + exfalso. match goal with Hs1 : step ?x _ _, Hs2 : step _ ?x _ |- _ =>
        exact (value_no_step _ (step_env_value _ _ _ Hs1) _ _ Hs2) end.
    + f_equal. eapply IHhas_type1; eauto.
  - eapply IHhas_type; eauto.
  - inversion S1; subst; inversion S2; subst.
    f_equal. eapply IHhas_type; eauto.
  - inversion S1; subst; inversion S2; subst; try ns.
    + reflexivity.
    + exfalso. eapply value_no_step; [ apply vrec; eassumption | eassumption ].
    + exfalso. eapply value_no_step; [ apply vrec; eassumption | eassumption ].
    + f_equal. eapply IHhas_type; eauto.
Qed.
