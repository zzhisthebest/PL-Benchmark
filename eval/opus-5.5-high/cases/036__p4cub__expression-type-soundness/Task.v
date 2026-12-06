Require Import Coq.micromega.Lia.

From Poulet4.P4cub.Semantics.Dynamic Require Import BigStep.Value.Typing BigStep.Semantics.

Require Import Poulet4.P4cub.Semantics.Static.Typing Poulet4.Utils.ForallMap.
Require Import Poulet4.Utils.P4Arith Poulet4.P4cub.Semantics.Static.Util Poulet4.P4cub.Semantics.Dynamic.BigStep.ExprUtil.
Require Import Coq.ZArith.ZArith.


Local Open Scope Z_scope.
Lemma bit_mod_bound_bound : forall w n, BitArith.bound w (BitArith.mod_bound w n).
Proof.
  intros w n. unfold BitArith.bound, BitArith.mod_bound, BitArith.upper_bound.
  pose proof (Z.pow_pos_nonneg 2 (Z.of_N w) ltac:(lia) ltac:(lia)).
  pose proof (Z.mod_pos_bound n (Z.pow 2 (Z.of_N w)) H). lia.
Qed.

Lemma bit_sat_bound_bound : forall w n, BitArith.bound w (BitArith.sat_bound w n).
Proof.
  intros w n. unfold BitArith.bound, BitArith.sat_bound, BitArith.maxZ, BitArith.upper_bound.
  pose proof (Z.pow_pos_nonneg 2 (Z.of_N w) ltac:(lia) ltac:(lia)).
  destruct (n >? Z.pow 2 (Z.of_N w) - 1) eqn:E1; [lia|].
  destruct (n <? 0) eqn:E2; lia.
Qed.

Lemma int_mod_amt : forall w,
    IntArith.mod_amt w = 2 * IntArith.upper_bound w /\ 0 < IntArith.upper_bound w.
Proof.
  intros w. unfold IntArith.mod_amt, IntArith.upper_bound.
  split.
  - replace (Z.pos w) with (Z.succ (Z.pos w - 1)) at 1 by lia.
    rewrite Z.pow_succ_r by lia. reflexivity.
  - apply Z.pow_pos_nonneg; lia.
Qed.

Lemma int_mod_bound_bound : forall w n, IntArith.bound w (IntArith.mod_bound w n).
Proof.
  intros w n. unfold IntArith.bound, IntArith.mod_bound, IntArith.maxZ, IntArith.minZ.
  destruct (int_mod_amt w) as [H1 H2]. rewrite H1.
  pose proof (Z.mod_pos_bound n (2 * IntArith.upper_bound w) ltac:(lia)).
  destruct (n mod (2 * IntArith.upper_bound w) <? IntArith.upper_bound w) eqn:E; lia.
Qed.

Lemma int_sat_bound_bound : forall w n, IntArith.bound w (IntArith.sat_bound w n).
Proof.
  intros w n. unfold IntArith.bound, IntArith.sat_bound, IntArith.maxZ, IntArith.minZ.
  destruct (int_mod_amt w) as [_ H2].
  destruct (n >? IntArith.upper_bound w - 1) eqn:E1; [lia|].
  destruct (n <? - IntArith.upper_bound w) eqn:E2; lia.
Qed.

Lemma le_lbool_to_val_bound : forall l order res,
    0 <= res < order ->
    0 <= BitArith.le_lbool_to_val l order res < order * Z.pow 2 (Z.of_nat (length l)).
Proof.
  induction l as [| b l IH]; intros order res H; cbn [BitArith.le_lbool_to_val length].
  - simpl; lia.
  - destruct b; rewrite Z.shiftl_mul_pow2 by lia; change (Z.pow 2 1) with 2;
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia;
    [specialize (IH (order * 2) (res + order) ltac:(lia))
    | specialize (IH (order * 2) res ltac:(lia))]; rewrite Z.mul_assoc; lia.
Qed.

Lemma from_lbool_bound : forall bits,
    BitArith.bound (fst (BitArith.from_lbool bits)) (snd (BitArith.from_lbool bits)).
Proof.
  intros bits. unfold BitArith.from_lbool, BitArith.lbool_to_val, BitArith.bound, BitArith.upper_bound.
  simpl. rewrite Zcomplements.Zlength_correct, Znat.Z2N.id by lia.
  pose proof (le_lbool_to_val_bound (rev bits) 1 0 ltac:(lia)).
  rewrite length_rev in H. lia.
Qed.

Lemma le_to_lbool'_length : forall n v res,
    length (le_to_lbool' n v res) = (n + length res)%nat.
Proof.
  induction n; intros; simpl; [reflexivity|]. rewrite IHn. simpl. lia.
Qed.

Lemma to_lbool_length : forall w n, length (to_lbool w n) = N.to_nat w.
Proof.
  intros. unfold to_lbool. rewrite le_to_lbool'_length. simpl. lia.
Qed.

Lemma bitstring_slice'_length : forall {A} (bits : list A) lo hi acc,
    (lo <= hi < length bits)%nat ->
    length (Ops.bitstring_slice' bits lo hi acc) = (length acc + (hi - lo + 1))%nat.
Proof.
  intros A. induction bits as [| a bits IH]; intros lo hi acc H; simpl in *.
  - lia.
  - destruct lo as [| lo]; destruct hi as [| hi].
    + simpl. lia.
    + rewrite IH by lia. simpl. lia.
    + lia.
    + rewrite IH by lia. lia.
Qed.


Lemma slice_lbool_bound : forall hi lo w n,
    (Npos lo <= Npos hi < w)%N ->
    let '(w', n') := BitArith.from_lbool
                      (Ops.bitstring_slice (to_lbool w n) (Pos.to_nat lo) (Pos.to_nat hi)) in
    w' = (Npos hi - Npos lo + 1)%N /\ BitArith.bound w' n'.
Proof.
  intros hi lo w n H.
  pose proof (from_lbool_bound (Ops.bitstring_slice (to_lbool w n) (Pos.to_nat lo) (Pos.to_nat hi))) as Hb.
  destruct (BitArith.from_lbool _) as [w' n'] eqn:E. simpl in Hb. split; [|exact Hb].
  unfold BitArith.from_lbool in E. inversion E; subst.
  rewrite Zcomplements.Zlength_correct. unfold Ops.bitstring_slice.
  rewrite bitstring_slice'_length; rewrite ?length_rev, ?to_lbool_length; cbn [length]; lia.
Qed.

Local Close Scope Z_scope.

Section ExpInd.
  Variable P : Exp.t -> Prop.
  Hypothesis HBool : forall b, P (Exp.Bool b).
  Hypothesis HVarBit : forall m w n, P (Exp.VarBit m w n).
  Hypothesis HBit : forall w n, P (Exp.Bit w n).
  Hypothesis HInt : forall w n, P (Exp.Int w n).
  Hypothesis HVar : forall t og x, P (Exp.Var t og x).
  Hypothesis HSlice : forall hi lo e, P e -> P (Exp.Slice hi lo e).
  Hypothesis HCast : forall t e, P e -> P (Exp.Cast t e).
  Hypothesis HUop : forall t op e, P e -> P (Exp.Uop t op e).
  Hypothesis HBop : forall t op e1 e2, P e1 -> P e2 -> P (Exp.Bop t op e1 e2).
  Hypothesis HLists : forall ls es, Forall P es -> P (Exp.Lists ls es).
  Hypothesis HIndex : forall t e1 e2, P e1 -> P e2 -> P (Exp.Index t e1 e2).
  Hypothesis HMember : forall t x e, P e -> P (Exp.Member t x e).
  Hypothesis HError : forall err, P (Exp.Error err).

  Fixpoint exp_ind' (e : Exp.t) : P e :=
    match e with
    | Exp.Bool b => HBool b
    | Exp.VarBit m w n => HVarBit m w n
    | Exp.Bit w n => HBit w n
    | Exp.Int w n => HInt w n
    | Exp.Var t og x => HVar t og x
    | Exp.Slice hi lo e => HSlice hi lo e (exp_ind' e)
    | Exp.Cast t e => HCast t e (exp_ind' e)
    | Exp.Uop t op e => HUop t op e (exp_ind' e)
    | Exp.Bop t op e1 e2 => HBop t op e1 e2 (exp_ind' e1) (exp_ind' e2)
    | Exp.Lists ls es =>
        HLists ls es
          ((fix F (es : list Exp.t) : Forall P es :=
              match es with
              | [] => Forall_nil P
              | e :: es => Forall_cons e (exp_ind' e) (F es)
              end) es)
    | Exp.Index t e1 e2 => HIndex t e1 e2 (exp_ind' e1) (exp_ind' e2)
    | Exp.Member t x e => HMember t x e (exp_ind' e)
    | Exp.Error err => HError err
    end.
End ExpInd.

Lemma Forall2_nth_error_both : forall {A B} (R : A -> B -> Prop) l1 l2 n a b,
    Forall2 R l1 l2 -> nth_error l1 n = Some a -> nth_error l2 n = Some b -> R a b.
Proof.
  intros A B R l1 l2 n a b H. revert n.
  induction H; intros [| n] H1 H2; simpl in *; try discriminate.
  - inversion H1; inversion H2; subst; assumption.
  - eauto.
Qed.

Lemma Forall2_nth_error_r : forall {A B} (R : A -> B -> Prop) l1 l2 n b,
    Forall2 R l1 l2 -> nth_error l2 n = Some b -> exists a, nth_error l1 n = Some a.
Proof.
  intros A B R l1 l2 n b H. revert n.
  induction H; intros [| n] H2; simpl in *; try discriminate; eauto.
Qed.

Lemma Forall2_repeat_In : forall {A B} (R : A -> B -> Prop) l x k a,
    Forall2 R l (repeat x k) -> In a l -> R a x.
Proof.
  intros A B R l x k a H. remember (repeat x k) as r eqn:Er. revert k Er.
  induction H; intros k Er Hin; [destruct Hin|].
  destruct k; simpl in Er; inversion Er; subst.
  destruct Hin as [-> | Hin]; eauto.
Qed.

Ltac inv H := inversion H; subst; clear H.

Ltac unfold_ops :=
  unfold BitArith.plus_mod, BitArith.plus_sat, BitArith.minus_mod, BitArith.minus_sat,
    BitArith.mult_mod, BitArith.shift_left, BitArith.shift_right, BitArith.bit_not,
    BitArith.bit_and, BitArith.bit_or, BitArith.bit_xor, BitArith.neg, BitArith.concat,
    IntArith.plus_mod, IntArith.plus_sat, IntArith.minus_mod, IntArith.minus_sat,
    IntArith.mult_mod, IntArith.shift_left, IntArith.shift_right, IntArith.bit_not,
    IntArith.bit_and, IntArith.bit_or, IntArith.bit_xor, IntArith.neg, IntArith.concat.

Ltac bound_tac :=
  unfold_ops;
  first
    [ assumption
    | apply bit_mod_bound_bound | apply bit_sat_bound_bound
    | apply int_mod_bound_bound | apply int_sat_bound_bound
    | unfold BitArith.bound, BitArith.upper_bound;
      repeat match goal with |- context [if ?b then _ else _] => destruct b end;
      simpl; lia ].

Ltac vfin :=
  repeat match goal with
         | H : type_lst_ok _ _ _ |- _ => inv H
         end;
  cbn in *; unfold Basics.apply in *;
  repeat match goal with
         | H : match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?
         end;
  try discriminate;
  repeat match goal with H : Some _ = Some _ |- _ => inv H end;
  try solve
      [ constructor
      | constructor; bound_tac
      | econstructor; [econstructor | eassumption] ].

Ltac some_tac :=
  cbn; unfold Basics.apply;
  repeat match goal with
         | |- context [match ?x with _ => _ end] => destruct x
         end;
  eauto.

Section BigStepTheorems.

Section ExpPreservation.

Theorem exp_big_step_preservation : forall ϵ e v Δ Γ τ,
        ⟨ ϵ, e ⟩ ⇓ v ->
        Forall2 type_val ϵ Γ ->
        `⟨ Δ, Γ ⟩ ⊢ e ∈ τ ->
        ⊢ᵥ v ∈ τ.
Proof.
  intros ϵ e v Δ Γ τ Hev Henv; revert v τ Hev.
  induction e using exp_ind'; intros v τ Hev Ht; inv Hev; inv Ht;
    repeat match goal with
      | IH : forall v τ, ⟨ ?ϵ, ?e ⟩ ⇓ v -> _ -> _,
          H : ⟨ ?ϵ, ?e ⟩ ⇓ ?v0, H' : `⟨ _, _ ⟩ ⊢ ?e ∈ _ |- _ =>
          let Hv := fresh "Hv" in pose proof IH _ _ H H' as Hv; clear H
      end.
  - constructor.
  - constructor; assumption.
  - constructor; assumption.
  - constructor; assumption.
  - eapply Forall2_nth_error_both; eauto.
  - (* slice *)
    match goal with H : numeric_width _ _ |- _ => inv H end;
    inv Hv; unfold slice_val in *; try discriminate;
    match goal with
    | H : context [BitArith.from_lbool (Ops.bitstring_slice (to_lbool ?w ?n) _ _)] |- _ =>
        pose proof (slice_lbool_bound hi lo w n ltac:(assumption)) as Hs;
        destruct (BitArith.from_lbool _) eqn:Ef; destruct Hs; subst;
        inv H; constructor; assumption
    end.
  - (* cast *)
    match goal with H : proper_cast _ _ |- _ => inv H end;
    inv Hv; vfin.
  - (* uop *)
    match goal with H : una_type _ _ _ |- _ => inv H end;
    repeat match goal with H : numeric _ |- _ => destruct H as [? H]; inv H end;
    inv Hv; vfin.
  - (* bop *)
    match goal with H : bin_type _ _ _ _ |- _ => inv H end;
    repeat match goal with H : numeric _ |- _ => destruct H as [? H]; inv H end;
    repeat match goal with H : numeric_width _ _ |- _ => inv H end;
    try solve [vfin];
    inv Hv; inv Hv0; vfin.
  - (* lists *)
    match goal with H : type_lst_ok _ _ _ |- _ => rename H into Hok end.
    econstructor; [exact Hok|].
    clear Hok.
    match goal with
    | H1 : Forall2 (exp_big_step _) _ _, H2 : Forall2 (type_exp _ _) _ _ |- _ =>
        rename H1 into Hes; rename H2 into Hts
    end.
    revert τs Hts. induction Hes; intros τs Hts; inv Hts; inv H; constructor; eauto.
  - (* index *)
    match goal with H : type_val (Syntax.Val.Lists _ _) _ |- _ => inv H end.
    match goal with H : type_lst_ok _ _ _ |- _ => inv H end.
    eapply Forall2_repeat_In; [eassumption|].
    eapply nth_error_In; eassumption.
  - (* member *)
    inv Hv. match goal with H : type_lst_ok _ _ _ |- _ => inv H end;
    eapply Forall2_nth_error_both; eauto.
  - constructor.
Qed.

End ExpPreservation.

Section ExpProgress.

Theorem exp_big_step_progress : forall Δ Γ e τ ϵ,
        Forall2 type_val ϵ Γ ->
        `⟨ Δ, Γ ⟩ ⊢ e ∈ τ ->
        exists v, ⟨ ϵ, e ⟩ ⇓ v.
Proof.
  intros Δ Γ e τ ϵ Henv; revert τ.
  induction e using exp_ind'; intros τ Ht; inv Ht;
    repeat match goal with
      | IH : forall τ, `⟨ _, _ ⟩ ⊢ ?e ∈ τ -> exists v, _,
          H : `⟨ _, _ ⟩ ⊢ ?e ∈ _ |- _ =>
          let v := fresh "v" in let Hv := fresh "Hev" in let Ht := fresh "Hvt" in
          destruct (IH _ H) as [v Hv];
          pose proof exp_big_step_preservation _ _ _ _ _ _ Hv Henv H as Ht;
          clear IH H
      end.
  - eexists; constructor.
  - eexists; constructor.
  - eexists; constructor.
  - eexists; constructor.
  - match goal with H : nth_error Γ _ = Some _ |- _ =>
      destruct (Forall2_nth_error_r _ _ _ _ _ Henv H) as [v Hv] end.
    eexists; constructor; eassumption.
  - (* slice *)
    match goal with H : numeric_width _ _ |- _ => inv H end;
    inv Hvt; try match goal with H : type_lst_ok _ _ _ |- _ => solve [inv H] end;
    match goal with
    | Hev : ⟨ _, _ ⟩ ⇓ ?v |- _ =>
        assert (exists v', slice_val hi lo v = Some v') as [? ?]
          by (unfold slice_val;
              match goal with |- context [BitArith.from_lbool ?b] => destruct (BitArith.from_lbool b) end;
              unfold Basics.apply; eauto);
        eexists; econstructor; eassumption
    end.
  - (* cast *)
    match goal with H : proper_cast _ _ |- _ => inv H end;
    inv Hvt; try match goal with H : type_lst_ok _ _ _ |- _ => inv H end;
    match goal with
    | Hev : ⟨ _, _ ⟩ ⇓ ?v |- exists _, ⟨ _, Exp.Cast ?τ _ ⟩ ⇓ _ =>
        assert (exists v', eval_cast τ v = Some v') as [? ?] by some_tac;
        eexists; econstructor; eassumption
    end.
  - (* uop *)
    match goal with H : una_type _ _ _ |- _ => inv H end;
    repeat match goal with H : numeric _ |- _ => destruct H as [? H]; inv H end;
    inv Hvt; try match goal with H : type_lst_ok _ _ _ |- _ => inv H end;
    match goal with
    | Hev : ⟨ _, _ ⟩ ⇓ ?v |- exists _, ⟨ _, Exp.Uop _ ?op _ ⟩ ⇓ _ =>
        assert (exists v', eval_una op v = Some v') as [? ?] by some_tac;
        eexists; econstructor; eassumption
    end.
  - (* bop *)
    match goal with H : bin_type _ _ _ _ |- _ => inv H end;
    repeat match goal with H : numeric _ |- _ => destruct H as [? H]; inv H end;
    repeat match goal with H : numeric_width _ _ |- _ => inv H end;
    try solve [eexists; econstructor; [reflexivity | eassumption | eassumption]];
    inv Hvt; inv Hvt0; try match goal with H : type_lst_ok _ _ _ |- _ => solve [inv H] end;
    match goal with
    | H1 : ⟨ _, e1 ⟩ ⇓ ?v1, H2 : ⟨ _, e2 ⟩ ⇓ ?v2 |- exists _, ⟨ _, Exp.Bop _ ?op _ _ ⟩ ⇓ _ =>
        assert (exists v', eval_bin op v1 v2 = Some v') as [? ?] by some_tac;
        eexists; econstructor; eassumption
    end.
  - (* lists *)
    match goal with
    | H : Forall2 (type_exp _ _) _ _ |- _ => rename H into Hts
    end.
    assert (exists vs, Forall2 (exp_big_step ϵ) es vs) as [vs Hvs].
    { clear - H Hts. revert τs Hts. induction H; intros τs Hts; inv Hts.
      - eauto.
      - match goal with
        | IHx : forall τ, `⟨ _, _ ⟩ ⊢ x ∈ τ -> exists v, _, H : `⟨ _, _ ⟩ ⊢ x ∈ _ |- _ =>
            destruct (IHx _ H) as [v Hv]
        end.
        edestruct IHForall as [vs Hvs]; eauto. }
    eexists; constructor; eassumption.
  - (* index *)
    inv Hvt0. match goal with H : type_lst_ok _ _ _ |- _ => inv H end.
    inv Hvt; try match goal with H : type_lst_ok _ _ _ |- _ => solve [inv H] end.
    match goal with
    | H : Forall2 type_val ?vs _ |- _ => pose proof Forall2_length H as Hlen
    end.
    rewrite repeat_length in Hlen.
    destruct (nth_error vs (Z.to_nat n)) as [v' |] eqn:Hn.
    + eexists; econstructor; eassumption.
    + exfalso. apply nth_error_None in Hn.
      unfold BitArith.bound, BitArith.upper_bound in *. lia.
  - (* member *)
    inv Hvt. match goal with H : type_lst_ok _ _ _ |- _ => inv H end;
    match goal with
    | H : Forall2 type_val _ _, H' : nth_error _ _ = Some _ |- _ =>
        destruct (Forall2_nth_error_r _ _ _ _ _ H H') as [v' Hv']
    end;
    eexists; econstructor; eassumption.
  - eexists; constructor.
Qed.

End ExpProgress.

End BigStepTheorems.
