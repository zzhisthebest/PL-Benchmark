Require Import Program.Equality.

Require Import Metalib.Metatheory.

Require Import Language Infra.
Require Import Lia.


(* ---------- subtyping ---------- *)

Lemma sub_refl : forall A, sub A A.
Proof.
  induction A; eauto using sub.
Qed.

Fixpoint tsize (A : typ) : nat :=
  match A with
  | and A B => S (tsize A + tsize B)
  | rcd _ A => S (tsize A)
  | arr A B => S (tsize A + tsize B)
  | _ => 1
  end.

Lemma sub_and_inv : forall A B C, sub A (and B C) -> sub A B /\ sub A C.
Proof.
  intros A B C H. dependent induction H; eauto using sub.
  - destruct (IHsub B C eq_refl); eauto using sub.
  - destruct (IHsub B C eq_refl); eauto using sub.
Qed.

Lemma sub_trans_aux : forall n A B C, tsize A + tsize B + tsize C <= n ->
  sub A B -> sub B C -> sub A C.
Proof.
  induction n; intros A B C Hn H1 H2.
  - destruct A; simpl in Hn; lia.
  - assert (Tr : forall A' B' C', tsize A' + tsize B' + tsize C' <= n ->
                    sub A' B' -> sub B' C' -> sub A' C') by exact IHn.
    clear IHn.
    inversion H2; subst.
    + assumption.
    + constructor.
    + apply sand; (refine (Tr _ _ _ _ H1 _); [ | assumption ]); simpl in *; lia.
    + destruct (sub_and_inv _ _ _ H1) as [H3 H4].
      refine (Tr _ _ _ _ H3 _); [ | assumption ]; simpl in *; lia.
    + destruct (sub_and_inv _ _ _ H1) as [H3 H4].
      refine (Tr _ _ _ _ H4 _); [ | assumption ]; simpl in *; lia.
    + inversion H1; subst;
      first [ (apply srcd; (refine (Tr _ _ _ _ _ _); [ | eassumption | eassumption ]); simpl in *; lia)
            | (apply sandl; (refine (Tr _ _ _ _ _ _); [ | eassumption | eassumption ]); simpl in *; lia)
            | (apply sandr; (refine (Tr _ _ _ _ _ _); [ | eassumption | eassumption ]); simpl in *; lia) ].
    + inversion H1; subst;
      first [ (apply sarr; (refine (Tr _ _ _ _ _ _); [ | eassumption | eassumption ]); simpl in *; lia)
            | (apply sandl; (refine (Tr _ _ _ _ _ _); [ | eassumption | eassumption ]); simpl in *; lia)
            | (apply sandr; (refine (Tr _ _ _ _ _ _); [ | eassumption | eassumption ]); simpl in *; lia) ].
Qed.

Lemma sub_trans : forall A B C, sub A B -> sub B C -> sub A C.
Proof.
  intros. eapply sub_trans_aux; eauto.
Qed.

Lemma sub_top_all : forall C, sub top C -> forall A, sub A C.
Proof.
  intros C H. dependent induction H; eauto using sub.
Qed.

Lemma sub_and_ord_inv : forall A B C, sub (and A B) C -> ord C -> sub A C \/ sub B C.
Proof.
  intros A B C H Ho. inversion H; subst; try (inversion Ho; fail); eauto.
Qed.

(* ---------- toplike ---------- *)

Lemma toplike_dec : forall D, toplike D \/ ~ toplike D.
Proof.
  induction D.
  - right; intro H; inversion H.
  - left; constructor.
  - destruct IHD1, IHD2.
    + left; constructor; auto.
    + right; intro Hc; inversion Hc; auto.
    + right; intro Hc; inversion Hc; auto.
    + right; intro Hc; inversion Hc; auto.
  - destruct IHD.
    + left; constructor; auto.
    + right; intro Hc; inversion Hc; auto.
  - destruct IHD2.
    + left; constructor; auto.
    + right; intro Hc; inversion Hc; auto.
Qed.

Lemma notop_gord : forall D, ~ toplike D -> exists Y, gord Y /\ sub D Y.
Proof.
  induction D; intros H.
  - exists int; split; constructor.
  - exfalso; apply H; constructor.
  - destruct (toplike_dec D1) as [T1 | T1].
    + destruct (toplike_dec D2) as [T2 | T2].
      * exfalso; apply H; constructor; auto.
      * destruct (IHD2 T2) as [Y [? ?]]. exists Y; split; auto using sub.
    + destruct (IHD1 T1) as [Y [? ?]]. exists Y; split; auto using sub.
  - assert (~ toplike D) by (intro; apply H; constructor; auto).
    destruct (IHD H0) as [Y [? ?]]. exists (rcd n Y); split; constructor; auto.
  - assert (~ toplike D2) by (intro; apply H; constructor; auto).
    destruct (IHD2 H0) as [Y [? ?]]. exists (arr D1 Y); split; constructor; auto using sub_refl.
Qed.

Lemma toplike_sub : forall B D, sub B D -> toplike B -> toplike D.
Proof.
  intros B D H. induction H; intros Ht; try (inversion Ht; fail).
  - constructor.
  - constructor; auto.
  - inversion Ht; subst; auto.
  - inversion Ht; subst; auto.
  - inversion Ht; subst. constructor; auto.
  - inversion Ht; subst. constructor; auto.
Qed.

Lemma toplike_genv : forall D, toplike D -> exists v, genv D v.
Proof.
  intros D H. induction H.
  - exists unit; constructor.
  - destruct IHtoplike1 as [v1 ?], IHtoplike2 as [v2 ?]. exists (merge v1 v2); constructor; auto.
  - destruct IHtoplike as [v ?]. eexists; constructor; eauto.
  - destruct IHtoplike as [v ?]. eexists; constructor; eauto.
Qed.

Lemma genv_toplike : forall A v, genv A v -> toplike A.
Proof.
  intros A v H. induction H; constructor; auto.
Qed.

Lemma genv_det : forall A v1, genv A v1 -> forall w, genv A w -> v1 = w.
Proof.
  intros A v1 H. induction H; intros w Hw; inversion Hw; subst; auto.
  - f_equal. f_equal. f_equal. auto.
  - f_equal; auto.
  - f_equal; auto.
Qed.

Lemma genv_value : forall A v, genv A v -> value v.
Proof.
  intros A v H. induction H; constructor; auto; constructor.
Qed.

(* ---------- disjoint ---------- *)

Lemma disjoint_top : forall A, disjoint top A.
Proof.
  intros A [C [Hg [H1 H2]]]. inversion Hg; subst; inversion H1.
Qed.

Lemma disjoint_sym : forall A B, disjoint A B -> disjoint B A.
Proof.
  intros A B H [C [? [? ?]]]. apply H. exists C; auto.
Qed.

Lemma disjoint_sub : forall A' A B, sub A' A -> disjoint A' B -> disjoint A B.
Proof.
  intros A' A B Hs H [C [? [? ?]]]. apply H. exists C; repeat split; eauto using sub_trans.
Qed.

Lemma disjoint_andl : forall A1 A2 B, disjoint (and A1 A2) B -> disjoint A1 B.
Proof.
  intros A1 A2 B H. apply (disjoint_sub (and A1 A2)); auto.
  apply sandl; apply sub_refl.
Qed.

Lemma disjoint_andr : forall A1 A2 B, disjoint (and A1 A2) B -> disjoint A2 B.
Proof.
  intros A1 A2 B H. apply (disjoint_sub (and A1 A2)); auto.
  apply sandr; apply sub_refl.
Qed.
Lemma disjoint_int : ~ disjoint int int.
Proof.
  intro H. apply H. exists int; repeat split; constructor.
Qed.

Lemma disjoint_rcd : forall x A B, disjoint (rcd x A) (rcd x B) -> disjoint A B.
Proof.
  intros x A B H [C [? [? ?]]]. apply H. exists (rcd x C); repeat split; constructor; auto.
Qed.

Lemma disjoint_arr : forall C0 B1 C0' B2 D,
  disjoint (arr C0 B1) (arr C0' B2) -> ~ toplike D -> sub B1 D -> sub B2 D -> False.
Proof.
  intros C0 B1 C0' B2 D H Ht H1 H2.
  destruct (notop_gord D Ht) as [Y [Hg Hs]].
  apply H. exists (arr (and C0 C0') Y). repeat split.
  - constructor; auto.
  - constructor; eauto using sub, sub_refl, sub_trans.
  - constructor; eauto using sub, sub_refl, sub_trans.
Qed.

(* ---------- structural facts about step ---------- *)

Lemma step_value_env : forall v e e', step v e e' -> value v.
Proof.
  intros v e e' H. induction H; auto.
  - inversion IHstep; auto.
Qed.

Lemma value_nostep : forall e, value e -> forall v e', step v e e' -> False.
Proof.
  intros e H. induction H; intros v0 e' Hs; inversion Hs; subst; eauto;
    try match goal with
    | Hx : value (ann _ _) |- _ => inversion Hx
    | Hx : ~ value (box _ _) |- _ => apply Hx; constructor; auto
    end.
Qed.

(* ---------- typing inversions ---------- *)

Definition vtyp (v : exp) (A : typ) := exists G, has_type G v inf A.

Lemma inv_lit : forall G i T, has_type G (lit i) inf T -> T = int.
Proof.
  intros. inversion H; auto.
Qed.

Lemma inv_unit : forall G T, has_type G unit inf T -> T = top.
Proof.
  intros. inversion H; auto.
Qed.

Lemma inv_rec : forall G x w T, has_type G (rec x w) inf T ->
  exists A, T = rcd x A /\ has_type G w inf A.
Proof.
  intros. inversion H; subst. eauto.
Qed.

Lemma inv_merge : forall G a b T, has_type G (merge a b) inf T ->
  exists A B, T = and A B /\ has_type G a inf A /\
    ((has_type (and G A) b inf B /\ disjoint A B /\ disjoint G A) \/
     (has_type G b inf B /\ value a /\ value b /\ consistencySpec a b)).
Proof.
  intros. inversion H; subst.
  - eexists _, _; repeat split; eauto.
  - eexists _, _; repeat split; eauto.
Qed.

Lemma lam_not_chk : forall G fm e T, has_type G (lam fm e) chk T -> False.
Proof.
  intros. inversion H; subst. inversion H0.
Qed.

Lemma inv_ann_lam : forall G fm e A0 B0 T, has_type G (ann (lam fm e) (arr A0 B0)) inf T ->
  exists C0 A0', T = arr C0 B0 /\ ext A0 fm A0' /\ sub C0 A0' /\
    has_type (and G A0) e chk B0 /\ disjoint G A0.
Proof.
  intros. inversion H; subst.
  - exfalso; eapply lam_not_chk; eauto.
  - eexists _, _; repeat split; eauto.
Qed.

Lemma inv_clos : forall G w fm e A0 B0 T, has_type G (box w (ann (lam fm e) (arr A0 B0))) inf T ->
  exists C0 A0' B', T = arr C0 B0 /\ ext A0 fm A0' /\ sub C0 A0' /\
    has_type G w inf B' /\ has_type (and B' A0) e chk B0 /\ disjoint B' A0.
Proof.
  intros. inversion H; subst.
  match goal with Hx : has_type _ (ann _ _) inf _ |- _ =>
    destruct (inv_ann_lam _ _ _ _ _ _ Hx) as [C0 [A0' [? [? [? [? ?]]]]]] end.
  subst. eexists _, _, _; repeat split; eauto.
Qed.

Lemma vtyp_merge : forall a b T, vtyp (merge a b) T ->
  exists A B, T = and A B /\ vtyp a A /\ vtyp b B.
Proof.
  intros a b T [G H]. destruct (inv_merge _ _ _ _ H) as [A [B [? [? [[? [? ?]] | [? ?]]]]]].
  - subst. eexists _, _; repeat split; eauto; econstructor; eauto.
  - subst. eexists _, _; repeat split; eauto; econstructor; eauto.
Qed.

Lemma vtyp_rec : forall x w T, vtyp (rec x w) T ->
  exists A, T = rcd x A /\ vtyp w A.
Proof.
  intros x w T [G H]. destruct (inv_rec _ _ _ _ H) as [A [? ?]].
  subst. eexists; split; eauto; econstructor; eauto.
Qed.

Lemma vtyp_clos : forall w fm e A0 B0 T, vtyp (box w (ann (lam fm e) (arr A0 B0))) T ->
  exists C0, T = arr C0 B0.
Proof.
  intros w fm e A0 B0 T [G H]. destruct (inv_clos _ _ _ _ _ _ _ H) as [C0 [? [? [? ?]]]].
  eauto.
Qed.

(* ---------- consistency of disjointly typed values ---------- *)

Lemma value_merge_inv : forall a b, value (merge a b) -> value a /\ value b.
Proof.
  intros. inversion H; auto.
Qed.

Lemma value_rec_inv : forall x a, value (rec x a) -> value a.
Proof.
  intros. inversion H; auto.
Qed.

Lemma cons_int : forall v2 C u2, casting v2 C u2 -> C = int ->
  forall Bt, value v2 -> vtyp v2 Bt -> disjoint int Bt -> False.
Proof.
  intros v2 C u2 H. induction H; intros E Bt Hv Ht Hd; try discriminate.
  - destruct Ht as [G Ht]. rewrite (inv_lit _ _ _ Ht) in Hd. apply disjoint_int; auto.
  - destruct (value_merge_inv _ _ Hv).
    destruct (vtyp_merge _ _ _ Ht) as [B1 [B2 [? [? ?]]]]. subst.
    eapply IHcasting; eauto. apply disjoint_sym. eapply disjoint_andl. apply disjoint_sym; eauto.
  - destruct (value_merge_inv _ _ Hv).
    destruct (vtyp_merge _ _ _ Ht) as [B1 [B2 [? [? ?]]]]. subst.
    eapply IHcasting; eauto. apply disjoint_sym. eapply disjoint_andr. apply disjoint_sym; eauto.
Qed.

Lemma cons_rcd : forall x w' C' A',
  (forall v3 u3 Bt, value v3 -> vtyp v3 Bt -> disjoint A' Bt -> casting v3 C' u3 -> w' = u3) ->
  forall v2 C u2, casting v2 C u2 -> C = rcd x C' ->
  forall Bt, value v2 -> vtyp v2 Bt -> disjoint (rcd x A') Bt -> rec x w' = u2.
Proof.
  intros x w' C' A' P v2 C u2 H. induction H; intros E Bt Hv Ht Hd; try discriminate.
  - destruct (value_merge_inv _ _ Hv).
    destruct (vtyp_merge _ _ _ Ht) as [B1 [B2 [? [? ?]]]]. subst.
    eapply IHcasting; eauto. apply disjoint_sym. eapply disjoint_andl. apply disjoint_sym; eauto.
  - destruct (value_merge_inv _ _ Hv).
    destruct (vtyp_merge _ _ _ Ht) as [B1 [B2 [? [? ?]]]]. subst.
    eapply IHcasting; eauto. apply disjoint_sym. eapply disjoint_andr. apply disjoint_sym; eauto.
  - injection E; intros; subst.
    destruct (vtyp_rec _ _ _ Ht) as [B1 [? ?]]. subst.
    f_equal. apply (P v v' B1); [ eauto using value_rec_inv | assumption | eapply disjoint_rcd; eassumption | assumption ].
Qed.

Lemma cons_arr : forall w1 fm1 e1 A1 B1 C1 D u1 A,
  vtyp (box w1 (ann (lam fm1 e1) (arr A1 B1))) A ->
  casting (box w1 (ann (lam fm1 e1) (arr A1 B1))) (arr C1 D) u1 ->
  forall v2 C u2, casting v2 C u2 -> C = arr C1 D ->
  forall Bt, value v2 -> vtyp v2 Bt -> disjoint A Bt -> u1 = u2.
Proof.
  intros w1 fm1 e1 A1 B1 C1 D u1 A Ht1 H1 v2 C u2 H. induction H; intros E Bt Hv Ht Hd; try discriminate.
  - destruct (value_merge_inv _ _ Hv).
    destruct (vtyp_merge _ _ _ Ht) as [B2 [B3 [? [? ?]]]]. subst.
    eapply IHcasting; eauto. apply disjoint_sym. eapply disjoint_andl. apply disjoint_sym; eauto.
  - destruct (value_merge_inv _ _ Hv).
    destruct (vtyp_merge _ _ _ Ht) as [B2 [B3 [? [? ?]]]]. subst.
    eapply IHcasting; eauto. apply disjoint_sym. eapply disjoint_andr. apply disjoint_sym; eauto.
  - injection E; intros; subst.
    inversion H1; subst.
    + destruct (vtyp_clos _ _ _ _ _ _ Ht1) as [C0 ?].
      destruct (vtyp_clos _ _ _ _ _ _ Ht) as [C0' ?]. subst.
      exfalso. eapply disjoint_arr; eauto.
    + contradiction.
  - injection E; intros; subst.
    inversion H1; subst.
    + contradiction.
    + eapply genv_det; eauto.
Qed.

Lemma cons_aux : forall v1 C u1, casting v1 C u1 ->
  forall w2 z2 At Bt, value v1 -> value w2 -> vtyp v1 At -> vtyp w2 Bt -> disjoint At Bt ->
  casting w2 C z2 -> u1 = z2.
Proof.
  intros v1 C u1 Hc1. induction Hc1; intros w2 z2 At Bt Hva Hvb Hta Htb Hdd Hc2.
  - inversion Hc2; subst; auto;
    match goal with Ho : ord top |- _ => inversion Ho end.
  - exfalso. destruct Hta as [G Hta]. rewrite (inv_lit _ _ _ Hta) in Hdd.
    eapply cons_int; eauto.
  - destruct (value_merge_inv _ _ Hva).
    destruct (vtyp_merge _ _ _ Hta) as [A1 [A2 [? [? ?]]]]. subst.
    apply (IHHc1 w2 z2 A1 Bt); auto. eapply disjoint_andl; eauto.
  - destruct (value_merge_inv _ _ Hva).
    destruct (vtyp_merge _ _ _ Hta) as [A1 [A2 [? [? ?]]]]. subst.
    apply (IHHc1 w2 z2 A2 Bt); auto. eapply disjoint_andr; eauto.
  - inversion Hc2; subst; try (match goal with Ho : ord (and _ _) |- _ => inversion Ho end).
    f_equal; [ eapply IHHc1_1 | eapply IHHc1_2 ]; eassumption.
  - destruct (vtyp_rec _ _ _ Hta) as [A' [? ?]]. subst.
    eapply cons_rcd; try eassumption; auto.
    intros. eapply IHHc1; eauto using value_rec_inv.
  - eapply cons_arr; [ exact Hta | eapply cast_arr; eauto | exact Hc2 | reflexivity | exact Hvb | exact Htb | exact Hdd ].
  - eapply cons_arr; [ exact Hta | eapply cast_arr_tl; eauto | exact Hc2 | reflexivity | exact Hvb | exact Htb | exact Hdd ].
Qed.

Lemma cons_typed : forall a b A B, value a -> value b -> vtyp a A -> vtyp b B ->
  disjoint A B -> consistencySpec a b.
Proof.
  intros a b A B Ha Hb Hta Htb Hd. unfold consistencySpec. intros C a' b' Hc1 Hc2.
  eapply cons_aux; eauto.
Qed.

Lemma merge_inv_full : forall G a b T, has_type G (merge a b) inf T -> value a -> value b ->
  exists A B, T = and A B /\ vtyp a A /\ vtyp b B /\ consistencySpec a b.
Proof.
  intros G a b T H Hva Hvb.
  destruct (inv_merge _ _ _ _ H) as [A [B [ET [Ha [[Hb [Hd1 Hd2]] | [Hb [_ [_ Hc]]]]]]]]; subst.
  - exists A, B. split; [ reflexivity | ].
    assert (Hta : vtyp a A) by (exists G; auto).
    assert (Htb : vtyp b B) by (exists (and G A); auto).
    repeat split; auto. eapply cons_typed; eauto.
  - exists A, B. split; [ reflexivity | ].
    assert (Hta : vtyp a A) by (exists G; auto).
    assert (Htb : vtyp b B) by (exists G; auto).
    repeat split; auto.
Qed.

Lemma value_typ_any : forall w, value w -> forall G A, has_type G w inf A ->
  forall G', has_type G' w inf A.
Proof.
  intros w Hv. induction Hv; intros G0 T Ht G'.
  - rewrite (inv_lit _ _ _ Ht). constructor.
  - rewrite (inv_unit _ _ Ht). constructor.
  - destruct (merge_inv_full _ _ _ _ Ht Hv1 Hv2) as [A1 [A2 [? [[Ga Ha] [[Gb Hb] ?]]]]]. subst.
    eapply tcon; eauto.
  - destruct (inv_rec _ _ _ _ Ht) as [A1 [? ?]]. subst. constructor; eauto.
  - destruct (inv_clos _ _ _ _ _ _ _ Ht) as [C0 [A0' [B' [? [? [? [? [? ?]]]]]]]]. subst.
    eapply tbox; [ eapply IHHv; eauto | eapply tlam; eauto ].
  - destruct (inv_clos _ _ _ _ _ _ _ Ht) as [C0 [A0' [B' [? [? [? [? [? ?]]]]]]]]. subst.
    eapply tbox; [ eapply IHHv; eauto | eapply tlam; eauto ].
Qed.

Lemma vtyp_any : forall w A G, value w -> vtyp w A -> has_type G w inf A.
Proof.
  intros w A G Hv [G0 H]. eapply value_typ_any; eauto.
Qed.

Lemma cv_typed : forall a b A B, value a -> value b -> vtyp a A -> vtyp b B ->
  consistencySpec a b -> vtyp (merge a b) (and A B).
Proof.
  intros a b A B Ha Hb [Ga Hta] [Gb Htb] Hc.
  exists top. eapply tcon; eauto using value_typ_any.
Qed.

(* ---------- consistent values and determinism of casting ---------- *)

Inductive cv : exp -> Prop :=
  | cv_lit : forall i, cv (lit i)
  | cv_unit : cv unit
  | cv_merge : forall a b, cv a -> cv b -> consistencySpec a b -> cv (merge a b)
  | cv_rec : forall x w, cv w -> cv (rec x w)
  | cv_box : forall a e, cv (box a e).

Lemma value_cv : forall v, value v -> forall A, vtyp v A -> cv v.
Proof.
  intros v Hv. induction Hv; intros T Ht.
  - constructor.
  - constructor.
  - destruct Ht as [G Ht].
    destruct (merge_inv_full _ _ _ _ Ht Hv1 Hv2) as [A1 [A2 [? [? [? ?]]]]].
    constructor; eauto.
  - destruct (vtyp_rec _ _ _ Ht) as [A1 [? ?]]. constructor; eauto.
  - constructor.
  - constructor.
Qed.

Lemma cast_det : forall v C u1, casting v C u1 -> cv v ->
  forall u2, casting v C u2 -> u1 = u2.
Proof.
  intros v C u1 Hc1. induction Hc1; intros Hcv u2 Hc2.
  - inversion Hc2; subst; auto;
    try (match goal with Ho : ord top |- _ => inversion Ho end).
  - inversion Hc2; subst; auto.
  - inversion Hcv; subst.
    inversion Hc2; subst;
      try (match goal with Ho : ord _ |- _ => inversion Ho; fail end).
    + eapply IHHc1; eauto.
    + match goal with Hk : consistencySpec _ _ |- _ => eapply Hk; eassumption end.
  - inversion Hcv; subst.
    inversion Hc2; subst;
      try (match goal with Ho : ord _ |- _ => inversion Ho; fail end).
    + symmetry. match goal with Hk : consistencySpec _ _ |- _ => eapply Hk; eassumption end.
    + eapply IHHc1; eauto.
  - inversion Hc2; subst; try (match goal with Ho : ord (and _ _) |- _ => inversion Ho end).
    f_equal; [ eapply IHHc1_1 | eapply IHHc1_2 ]; eauto.
  - inversion Hcv; subst. inversion Hc2; subst. f_equal. eapply IHHc1; eauto.
  - inversion Hc2; subst; auto. contradiction.
  - inversion Hc2; subst. contradiction. eapply genv_det; eauto.
Qed.

Lemma genv_cast : forall v C u, casting v C u -> forall A, genv A v -> genv C u.
Proof.
  intros v C u Hc. induction Hc; intros T Hg.
  - constructor.
  - inversion Hg.
  - inversion Hg; subst. eauto.
  - inversion Hg; subst. eauto.
  - constructor; eauto.
  - inversion Hg; subst. constructor; eapply IHHc; eauto.
  - inversion Hg; subst. exfalso. apply H0.
    eapply toplike_sub; eauto. eapply genv_toplike; eauto.
  - assumption.
Qed.

Lemma genv_typed : forall A v, genv A v -> forall G, has_type G v inf A.
Proof.
  intros A v H. induction H; intros G.
  - constructor.
  - eapply tbox; [ constructor | ].
    eapply tlam; [ apply disjoint_top | constructor | apply sub_refl | ].
    eapply tsub; [ apply IHgenv | apply sub_refl ].
  - eapply tcon; eauto using genv_value.
    intros C u1 u2 H1 H2.
    eapply genv_det; eapply genv_cast; eauto.
  - constructor; auto.
Qed.

(* ---------- transitivity of casting ---------- *)

Lemma lift_mrgl : forall a C u, casting a C u -> forall b, casting (merge a b) C u.
Proof.
  intros a C u H. induction H; intros b0.
  - constructor.
  - eapply cast_mrgl; constructor.
  - eapply cast_mrgl; [ eapply cast_mrgl; eauto | assumption ].
  - eapply cast_mrgl; [ eapply cast_mrgr; eauto | assumption ].
  - eapply cast_and; auto.
  - eapply cast_mrgl; [ eapply cast_rcd; eauto | constructor ].
  - eapply cast_mrgl; [ eapply cast_arr; eauto | constructor ].
  - eapply cast_mrgl; [ eapply cast_arr_tl; eauto | constructor ].
Qed.

Lemma lift_mrgr : forall a C u, casting a C u -> forall b, casting (merge b a) C u.
Proof.
  intros a C u H. induction H; intros b0.
  - constructor.
  - eapply cast_mrgr; constructor.
  - eapply cast_mrgr; [ eapply cast_mrgl; eauto | assumption ].
  - eapply cast_mrgr; [ eapply cast_mrgr; eauto | assumption ].
  - eapply cast_and; auto.
  - eapply cast_mrgr; [ eapply cast_rcd; eauto | constructor ].
  - eapply cast_mrgr; [ eapply cast_arr; eauto | constructor ].
  - eapply cast_mrgr; [ eapply cast_arr_tl; eauto | constructor ].
Qed.

Lemma unit_cast : forall m C u, casting m C u -> m = unit -> forall v, casting v C u.
Proof.
  intros m C u H. induction H; intros E v0; try discriminate.
  - constructor.
  - constructor; auto.
Qed.

Lemma merge_elim : forall m C u, casting m C u -> forall a b v,
  m = merge a b ->
  (forall C0 u0, casting a C0 u0 -> casting v C0 u0) ->
  (forall C0 u0, casting b C0 u0 -> casting v C0 u0) ->
  casting v C u.
Proof.
  intros m C u H. induction H; intros a0 b0 v0 E Ha Hb; try discriminate.
  - constructor.
  - injection E; intros; subst. auto.
  - injection E; intros; subst. auto.
  - constructor; eauto.
Qed.

Lemma rec_elim : forall m C u, casting m C u -> forall x w' w,
  m = rec x w' ->
  (forall C0 u0, casting w' C0 u0 -> casting w C0 u0) ->
  casting (rec x w) C u.
Proof.
  intros m C u H. induction H; intros x0 w0 w1 E Hw; try discriminate.
  - constructor.
  - constructor; eauto.
  - injection E; intros; subst. constructor; auto.
Qed.

Lemma arr_elim : forall m C u, casting m C u -> forall w fm e A B D,
  m = box w (ann (lam fm e) (arr A D)) -> sub B D -> value w ->
  casting (box w (ann (lam fm e) (arr A B))) C u.
Proof.
  intros m C u H. induction H; intros w0 fm0 e0 A0 B0 D0 E Hs Hv; try discriminate.
  - constructor.
  - constructor; eauto.
  - injection E; intros; subst.
    eapply cast_arr; eauto using sub_trans.
  - injection E; intros; subst.
    eapply cast_arr_tl; eauto using sub_trans.
Qed.

Lemma arrtl_elim : forall m C u, casting m C u -> forall w fm e A B A' C0 D,
  genv (arr C0 D) m -> toplike D -> sub B D -> sub C0 A' -> ext A fm A' -> value w ->
  casting (box w (ann (lam fm e) (arr A B))) C u.
Proof.
  intros m C u H. induction H; intros w0 fm0 e0 A0 B0 A0' C00 D0 Hg Ht Hs Hs' Hext Hv;
    try (inversion Hg; fail).
  - constructor.
  - inversion Hg; subst. constructor; eauto.
  - inversion Hg; subst.
    exfalso. apply H0. eapply toplike_sub; eauto.
  - inversion Hg; subst.
    match goal with Hx : ext _ bl _ |- _ => inversion Hx; subst end.
    eapply cast_arr_tl; eauto using sub_trans.
Qed.

Lemma cast_trans : forall v A v1, casting v A v1 ->
  forall C u, casting v1 C u -> casting v C u.
Proof.
  intros v A v1 H. induction H; intros C0 u0 Hc.
  - eapply unit_cast; eauto.
  - assumption.
  - apply lift_mrgl. auto.
  - apply lift_mrgr. auto.
  - eapply merge_elim; eauto.
  - eapply rec_elim; eauto.
  - eapply arr_elim; eauto.
  - eapply arrtl_elim; eauto.
Qed.

Lemma cast_sound : forall v C v', casting v C v' ->
  forall B, value v -> vtyp v B -> value v' /\ vtyp v' C.
Proof.
  intros v C v' H. induction H; intros T Hv Ht.
  - split; [ constructor | exists top; constructor ].
  - split; [ constructor | exists top; constructor ].
  - destruct (value_merge_inv _ _ Hv).
    destruct (vtyp_merge _ _ _ Ht) as [A1 [A2 [? [? ?]]]]. subst.
    eapply IHcasting; eauto.
  - destruct (value_merge_inv _ _ Hv).
    destruct (vtyp_merge _ _ _ Ht) as [A1 [A2 [? [? ?]]]]. subst.
    eapply IHcasting; eauto.
  - destruct (IHcasting1 _ Hv Ht) as [Hv1 Ht1].
    destruct (IHcasting2 _ Hv Ht) as [Hv2 Ht2].
    pose proof (value_cv _ Hv _ Ht) as Hcv.
    split; [ constructor; auto | ].
    apply cv_typed; auto.
    intros C0 u1 u2 Hu1 Hu2.
    exact (cast_det _ _ _ (cast_trans _ _ _ H _ _ Hu1) Hcv _ (cast_trans _ _ _ H0 _ _ Hu2)).
  - destruct (vtyp_rec _ _ _ Ht) as [A1 [? ?]]. subst.
    destruct (IHcasting _ (value_rec_inv _ _ Hv) H1) as [Hv1 [G Ht1]].
    split; [ constructor; auto | exists G; constructor; auto ].
  - destruct Ht as [G Ht].
    destruct (inv_clos _ _ _ _ _ _ _ Ht) as [C0 [A0' [B' [? [? [? [? [? ?]]]]]]]]. subst.
    split.
    + inversion H1; subst; constructor; inversion Hv; auto.
    + exists G. eapply tbox; [ eassumption | ].
      eapply tlam with (A' := A'); [ assumption | assumption | assumption | ].
      match goal with Hx : has_type _ _ chk _ |- _ => inversion Hx; subst end.
      eapply tsub; [ eassumption | eapply sub_trans; eauto ].
  - split; [ eapply genv_value; eauto | exists top; eapply genv_typed; eauto ].
Qed.


Lemma sub_rcd_inv : forall y A x C, sub (rcd y A) (rcd x C) -> y = x /\ sub A C.
Proof.
  intros. inversion H; subst; auto.
Qed.

Lemma cast_exist_clos : forall w fm e A B C1 D T, value w ->
  vtyp (box w (ann (lam fm e) (arr A B))) T -> sub T (arr C1 D) ->
  exists v', casting (box w (ann (lam fm e) (arr A B))) (arr C1 D) v'.
Proof.
  intros w fm e A B C1 D T Hv [G Ht] Hs.
  destruct (inv_clos _ _ _ _ _ _ _ Ht) as [C0 [A0' [B' [? [? [? [? [? ?]]]]]]]]. subst.
  inversion Hs; subst.
  destruct (toplike_dec D) as [Hd | Hd].
  - destruct (toplike_genv (arr C1 D)) as [v' ?]; [ constructor; auto | ].
    exists v'. eapply cast_arr_tl; eauto using sub_trans.
  - eexists. eapply cast_arr; eauto using sub_trans.
Qed.

Lemma cast_exist : forall C v, value v -> forall B, vtyp v B -> sub B C ->
  exists v', casting v C v'.
Proof.
  induction C; intros v Hv T Ht Hs.
  - revert T Ht Hs. induction Hv as [i | | a b Hv1 IHHv1 Hv2 IHHv2 | x w Hw IHw | e1 e A B Hw IHw | e1 e A B l Hw IHw]; intros T Ht Hs.
    + exists (lit i). constructor.
    + destruct Ht as [G Ht0]. rewrite (inv_unit _ _ Ht0) in Hs. inversion Hs.
    + destruct (vtyp_merge _ _ _ Ht) as [A1 [A2 [? [Ha Hb]]]]. subst.
      destruct (sub_and_ord_inv _ _ _ Hs O_int) as [H | H].
      * destruct (IHHv1 _ Ha H) as [v' ?]. exists v'. eapply cast_mrgl; eauto; constructor.
      * destruct (IHHv2 _ Hb H) as [v' ?]. exists v'. eapply cast_mrgr; eauto; constructor.
    + destruct (vtyp_rec _ _ _ Ht) as [A1 [? ?]]. subst. inversion Hs.
    + destruct (vtyp_clos _ _ _ _ _ _ Ht) as [C0 ?]. subst. inversion Hs.
    + destruct (vtyp_clos _ _ _ _ _ _ Ht) as [C0 ?]. subst. inversion Hs.
  - exists unit. constructor.
  - destruct (sub_and_inv _ _ _ Hs) as [H1 H2].
    destruct (IHC1 _ Hv _ Ht H1) as [v1 ?].
    destruct (IHC2 _ Hv _ Ht H2) as [v2 ?].
    exists (merge v1 v2). constructor; auto.
  - revert T Ht Hs. induction Hv as [i | | a b Hv1 IHHv1 Hv2 IHHv2 | x w Hw IHw | e1 e A B Hw IHw | e1 e A B l Hw IHw]; intros T Ht Hs.
    + destruct Ht as [G Ht0]. rewrite (inv_lit _ _ _ Ht0) in Hs. inversion Hs.
    + destruct Ht as [G Ht0]. rewrite (inv_unit _ _ Ht0) in Hs. inversion Hs.
    + destruct (vtyp_merge _ _ _ Ht) as [A1 [A2 [? [Ha Hb]]]]. subst.
      destruct (sub_and_ord_inv _ _ _ Hs (O_rcd _ _)) as [H | H].
      * destruct (IHHv1 _ Ha H) as [v' ?]. exists v'. eapply cast_mrgl; eauto; constructor.
      * destruct (IHHv2 _ Hb H) as [v' ?]. exists v'. eapply cast_mrgr; eauto; constructor.
    + destruct (vtyp_rec _ _ _ Ht) as [A1 [Eq1 Hwt]]. subst. destruct (sub_rcd_inv _ _ _ _ Hs) as [Ey Hs2]. subst.
      destruct (IHC _ Hw _ Hwt Hs2) as [v' ?]. exists (rec n v'). constructor; auto.
    + destruct (vtyp_clos _ _ _ _ _ _ Ht) as [C0 ?]. subst. inversion Hs.
    + destruct (vtyp_clos _ _ _ _ _ _ Ht) as [C0 ?]. subst. inversion Hs.
  - revert T Ht Hs. induction Hv as [i | | a b Hv1 IHHv1 Hv2 IHHv2 | x w Hw IHw | e1 e A B Hw IHw | e1 e A B l Hw IHw]; intros T Ht Hs.
    + destruct Ht as [G Ht0]. rewrite (inv_lit _ _ _ Ht0) in Hs. inversion Hs.
    + destruct Ht as [G Ht0]. rewrite (inv_unit _ _ Ht0) in Hs. inversion Hs.
    + destruct (vtyp_merge _ _ _ Ht) as [A1 [A2 [? [Ha Hb]]]]. subst.
      destruct (sub_and_ord_inv _ _ _ Hs (O_arrow _ _)) as [H | H].
      * destruct (IHHv1 _ Ha H) as [v' ?]. exists v'. eapply cast_mrgl; eauto; constructor.
      * destruct (IHHv2 _ Hb H) as [v' ?]. exists v'. eapply cast_mrgr; eauto; constructor.
    + destruct (vtyp_rec _ _ _ Ht) as [A1 [? ?]]. subst. inversion Hs.
    + eapply cast_exist_clos; eauto.
    + eapply cast_exist_clos; eauto.
Qed.

(* ---------- helpers for progress and preservation ---------- *)

Lemma chk_inv : forall G e A, has_type G e chk A -> exists B, has_type G e inf B /\ sub B A.
Proof.
  intros. inversion H; subst. eauto.
Qed.

Lemma ext_det : forall A fm A1 A2, ext A fm A1 -> ext A fm A2 -> A1 = A2.
Proof.
  intros A fm A1 A2 H1 H2. inversion H1; subst; inversion H2; subst; auto.
Qed.

Lemma constr_exist : forall A fm A', ext A fm A' -> forall v, exists v3, constr A v fm v3.
Proof.
  intros A fm A' H v. inversion H; subst.
  - eexists; constructor.
  - eexists; constructor.
Qed.

Lemma constr_typ : forall A fm A', ext A fm A' -> forall v v3, constr A v fm v3 ->
  value v -> vtyp v A' -> value v3 /\ vtyp v3 A.
Proof.
  intros A fm A' He v v3 Hc Hv Ht. inversion He; subst; inversion Hc; subst; auto.
  split; [ constructor; auto | ].
  destruct Ht as [G Ht]. exists G. constructor; auto.
Qed.

Lemma value_arr : forall e, value e -> forall G A B, has_type G e inf (arr A B) ->
  exists w fm e0 A0 A0', e = box w (ann (lam fm e0) (arr A0 B)) /\ value w /\
    ext A0 fm A0' /\ sub A A0'.
Proof.
  intros e Hv G A B Ht. inversion Hv; subst.
  - inversion Ht.
  - inversion Ht.
  - destruct (inv_merge _ _ _ _ Ht) as [A1 [B1 [E ?]]]. discriminate.
  - destruct (inv_rec _ _ _ _ Ht) as [A1 [E ?]]. discriminate.
  - destruct (inv_clos _ _ _ _ _ _ _ Ht) as [C0 [A0' [B' [E [? [? ?]]]]]].
    injection E; intros; subst. eexists _, _, _, _, _; repeat split; eauto.
  - destruct (inv_clos _ _ _ _ _ _ _ Ht) as [C0 [A0' [B' [E [? [? ?]]]]]].
    injection E; intros; subst. eexists _, _, _, _, _; repeat split; eauto.
Qed.

Lemma value_rcd : forall e, value e -> forall G x A, has_type G e inf (rcd x A) ->
  exists w, e = rec x w /\ value w.
Proof.
  intros e Hv G x A Ht. inversion Hv; subst.
  - inversion Ht.
  - inversion Ht.
  - destruct (inv_merge _ _ _ _ Ht) as [A1 [B1 [E ?]]]. discriminate.
  - destruct (inv_rec _ _ _ _ Ht) as [A1 [E ?]]. injection E; intros; subst. eauto.
  - destruct (inv_clos _ _ _ _ _ _ _ Ht) as [C0 [A0' [B' [E ?]]]]. discriminate.
  - destruct (inv_clos _ _ _ _ _ _ _ Ht) as [C0 [A0' [B' [E ?]]]]. discriminate.
Qed.

Lemma value_box_dec : forall e1 e2, value e1 -> value (box e1 e2) \/ ~ value (box e1 e2).
Proof.
  intros e1 e2 Hv.
  destruct e2 as [i | | | a b | e0 t | n e0 | e0 n | f e0 | a b | a b];
    try (right; intro Hc; inversion Hc; fail).
  destruct e0 as [i | | | a b | e3 t3 | n e3 | e3 n | f e3 | a b | a b];
    try (right; intro Hc; inversion Hc; fail).
  destruct t as [ | | a b | n a | t1 t2]; try (right; intro Hc; inversion Hc; fail).
  destruct f.
  - left. constructor; auto.
  - destruct t1 as [ | | a2 b2 | n2 a2 | t5 t6]; try (right; intro Hc; inversion Hc; fail).
    left. constructor; auto.
Qed.

Lemma env_ext : forall v v1 G G1 A, value v -> value v1 -> has_type top v inf G ->
  has_type G1 v1 inf A -> disjoint G A -> has_type top (merge v v1) inf (and G A).
Proof.
  intros. eapply tmrg; [ eassumption | eapply value_typ_any; eassumption | assumption | apply disjoint_top ].
Qed.

(* ---------- progress ---------- *)

Lemma progress : forall G e m A, has_type G e m A -> forall v, value v ->
  has_type top v inf G -> value e \/ exists e', step v e e'.
Proof.
  intros G e m A H. induction H; intros v Hv Hvt.
  - left; constructor.
  - left; constructor.
  - right. eexists. constructor; auto.
  - destruct (IHhas_type1 v Hv Hvt) as [Hv1 | [e1' Hs]].
    + destruct (IHhas_type2 (merge v e1) (vmrg _ _ Hv Hv1) (env_ext _ _ _ _ _ Hv Hv1 Hvt H H2))
        as [Hv2 | [e2' Hs]].
      * left; constructor; auto.
      * right. eexists. eapply step_mrgr; eauto.
    + right. eexists. eapply step_mrgl; eauto.
  - left; constructor; auto.
  - destruct (IHhas_type v Hv Hvt) as [Hv1 | [e' Hs]].
    + destruct (chk_inv _ _ _ H) as [B [Hb Hsb]].
      destruct (cast_exist _ _ Hv1 B (ex_intro _ G Hb) Hsb) as [v' Hc].
      right. eexists. eapply step_annv; eauto.
    + right. eexists. apply step_anne; eauto.
  - right. eexists. eapply step_switch; auto.
  - destruct (IHhas_type1 v Hv Hvt) as [Hv1 | [e' Hs]].
    + destruct (value_arr _ Hv1 _ _ _ H) as [w [fm [e0 [A0 [A0' [E [Hw [Hext Hsub]]]]]]]]. subst.
      destruct (IHhas_type2 v Hv Hvt) as [Hv2 | [e2' Hs]].
      * destruct (chk_inv _ _ _ H0) as [B2 [Hb Hsb]].
        destruct (cast_exist A0' _ Hv2 B2 (ex_intro _ G Hb) (sub_trans _ _ _ Hsb Hsub)) as [v' Hc].
        destruct (constr_exist _ _ _ Hext v') as [v3 Hk].
        right. eexists. eapply step_beta; eauto.
      * right. eexists. apply step_appr; eauto.
    + right. eexists. apply step_appl; eauto.
  - destruct (IHhas_type1 v Hv Hvt) as [Hv1 | [e1' Hs]].
    + assert (Hvt1 : has_type top e1 inf B) by (eapply value_typ_any; eauto).
      destruct (IHhas_type2 e1 Hv1 Hvt1) as [Hv2 | [e2' Hs]].
      * right. eexists. apply step_boxv; auto.
      * destruct (value_box_dec e1 e2 Hv1) as [Hb | Hb].
        -- left; auto.
        -- right. eexists. apply step_boxe; eauto.
    + right. eexists. apply step_boxc; eauto.
  - auto.
  - destruct (IHhas_type v Hv Hvt) as [Hv1 | [e' Hs]].
    + left; constructor; auto.
    + right. eexists. apply step_rcde; eauto.
  - destruct (IHhas_type v Hv Hvt) as [Hv1 | [e' Hs]].
    + destruct (value_rcd _ Hv1 _ _ _ H) as [w [E Hw]]. subst.
      right. eexists. apply step_projv; auto.
    + right. eexists. apply step_proje; eauto.
Qed.

(* ---------- preservation ---------- *)

Lemma inv_proj : forall G e x T, has_type G (proj e x) inf T -> has_type G e inf (rcd x T).
Proof.
  intros. inversion H; subst. assumption.
Qed.

Lemma inv_app : forall G e1 e2 T, has_type G (app e1 e2) inf T ->
  exists A, has_type G e1 inf (arr A T) /\ has_type G e2 chk A.
Proof.
  intros. inversion H; subst. eauto.
Qed.

Lemma inv_box : forall G e1 e2 T, has_type G (box e1 e2) inf T ->
  exists B, has_type G e1 inf B /\ has_type B e2 inf T.
Proof.
  intros. inversion H; subst. eauto.
Qed.

Lemma preservation_inf : forall v e e', step v e e' -> forall G A, value v ->
  has_type top v inf G -> has_type G e inf A -> has_type G e' inf A.
Proof.
  intros v e e' Hs.
  induction Hs as
    [ v Hvv
    | v v1 A v1' Hvv Hcast Hv1
    | v e e' A Hs IH
    | v e e' v1 Hs IH Hv1
    | v e1 e1' e2 Hs IH
    | v e' e x Hs IH
    | v v1 x Hvv Hv1
    | v e' e x Hs IH
    | v e A B fm Hvv
    | v v1 A B v1' e v2 A' fm v3 Hext Hcast Hvv Hv1 Hv2 Hconstr
    | v e1 e1' e2 Hs IH
    | v v1 e2 e2' Hs IH Hv1
    | v v1 v2 Hvv Hv1 Hv2
    | e e' v v1 Hs IH Hvv Hnv
    | e1 e2 v e Hs IH Hvv ];
  intros G T Hve Hte Hty.
  - (* ctx *)
    inversion Hty; subst. eapply value_typ_any; eauto.
  - (* annv *)
    inversion Hty; subst.
    + destruct (chk_inv _ _ _ H1) as [B [Hb Hsb]].
      destruct (cast_sound _ _ _ Hcast B Hv1 (ex_intro _ G Hb)) as [Hv1' Hvt].
      eapply vtyp_any; eauto.
    + inversion Hv1.
  - (* anne *)
    inversion Hty; subst.
    + destruct (chk_inv _ _ _ H1) as [B [Hb Hsb]].
      constructor. eapply tsub; [ eapply IH; eauto | assumption ].
    + inversion Hs.
  - (* mrgr *)
    destruct (inv_merge _ _ _ _ Hty) as [A1 [B1 [ET [Ha [[Hb [Hd1 Hd2]] | [Hb [_ [Hve2 _]]]]]]]]; subst.
    + eapply tmrg; try eassumption.
      eapply IH; [ constructor; auto | | exact Hb ].
      eapply env_ext; eauto.
    + exfalso. eapply value_nostep; eauto.
  - (* mrgl *)
    destruct (inv_merge _ _ _ _ Hty) as [A1 [B1 [ET [Ha [[Hb [Hd1 Hd2]] | [Hb [Hve1 _]]]]]]]; subst.
    + eapply tmrg; try eassumption. eapply IH; eauto.
    + exfalso. eapply value_nostep; eauto.
  - (* rcde *)
    destruct (inv_rec _ _ _ _ Hty) as [A1 [ET Hb]]; subst.
    constructor. eapply IH; eauto.
  - (* projv *)
    pose proof (inv_proj _ _ _ _ Hty) as Hp.
    destruct (inv_rec _ _ _ _ Hp) as [A1 [ET Hb]]. injection ET; intros; subst. assumption.
  - (* proje *)
    pose proof (inv_proj _ _ _ _ Hty) as Hp.
    econstructor. eapply IH; eauto.
  - (* switch *)
    eapply tbox with (B := G); [ eapply value_typ_any; eauto | exact Hty ].
  - (* beta *)
    destruct (inv_app _ _ _ _ Hty) as [A1 [Hf Hx]].
    destruct (inv_clos _ _ _ _ _ _ _ Hf) as [C0 [A0' [B' [ET [Hext2 [Hsub [Hb [Hbody Hdis]]]]]]]].
    injection ET; intros; subst.
    destruct (chk_inv _ _ _ Hx) as [B2 [Hb2 Hsb2]].
    rewrite (ext_det _ _ _ _ Hext Hext2) in *.
    destruct (cast_sound _ _ _ Hcast B2 Hv1 (ex_intro _ G Hb2)) as [Hv1' Hvt1].
    destruct (constr_typ _ _ _ Hext2 _ _ Hconstr Hv1' Hvt1) as [Hv3 Hvt3].
    assert (Hvt2 : vtyp v2 B') by (exists G; auto).
    eapply tbox with (B := and B' A).
    + eapply tcon; eauto using vtyp_any.
      eapply cons_typed; eauto.
    + constructor. assumption.
  - (* appl *)
    destruct (inv_app _ _ _ _ Hty) as [A1 [Hf Hx]].
    econstructor; [ eapply IH; eauto | eauto ].
  - (* appr *)
    destruct (inv_app _ _ _ _ Hty) as [A1 [Hf Hx]].
    destruct (chk_inv _ _ _ Hx) as [B [Hb Hsb]].
    econstructor; [ eauto | eapply tsub; [ eapply IH; eauto | eauto ] ].
  - (* boxv *)
    destruct (inv_box _ _ _ _ Hty) as [B [Hb1 Hb2]].
    eapply value_typ_any; eauto.
  - (* boxe *)
    destruct (inv_box _ _ _ _ Hty) as [B [Hb1 Hb2]].
    eapply tbox; [ eassumption | ].
    assert (Hvv1 : value v1) by (eapply step_value_env; exact Hs).
    eapply IH; [ exact Hvv1 | eapply value_typ_any; [ exact Hvv1 | exact Hb1 ] | assumption ].
  - (* boxc *)
    destruct (inv_box _ _ _ _ Hty) as [B [Hb1 Hb2]].
    eapply tbox; [ | eassumption ]. eapply IH; eauto.
Qed.

Lemma preservation : forall v e e', step v e e' -> forall G m A, value v ->
  has_type top v inf G -> has_type G e m A -> has_type G e' m A.
Proof.
  intros v e e' Hs G m A Hv Ht Hty. destruct m.
  - eapply preservation_inf; eauto.
  - destruct (chk_inv _ _ _ Hty) as [B [Hb Hsb]].
    eapply tsub; [ eapply preservation_inf; eauto | assumption ].
Qed.

Lemma preservation_star : forall v e e', star exp (step v) e e' -> forall G m A, value v ->
  has_type top v inf G -> has_type G e m A -> has_type G e' m A.
Proof.
  intros v e e' Hs. induction Hs; intros G m A Hv Ht Hty.
  - assumption.
  - eapply IHHs; eauto. eapply preservation; eauto.
Qed.

Notation "v |- e ->* e'" := ((star exp (step v)) e e') (at level 68).

Theorem gen_type_safety : forall G e m A,
  has_type G e m A -> forall v e',
  value v ->
  has_type top v inf G ->
  v |- e ->* e' ->
  value e' \/
  (exists e'', step v e' e'').
Proof.
  intros G e m A Hty v e' Hv Hvt Hstar.
  eapply progress; eauto.
  eapply preservation_star; eauto.
Qed.

