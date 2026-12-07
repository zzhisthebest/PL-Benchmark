Require Import Coq.micromega.Lia Coq.ZArith.ZArith Coq.NArith.NArith Coq.Lists.List Poulet4.Utils.P4Arith Poulet4.P4cub.Semantics.Dynamic.BigStep.ExprUtil.
Require Poulet4.P4light.Semantics.Ops.
Import ListNotations.
From Poulet4.P4cub.Semantics.Dynamic.BigStep Require Import Value.Syntax.
Local Open Scope val_scope.

From Poulet4.P4cub.Semantics.Dynamic Require Import BigStep.Value.Typing BigStep.Semantics.

Require Import Poulet4.P4cub.Semantics.Static.Typing Poulet4.Utils.ForallMap.


Section Helpers.

Local Open Scope Z_scope.

Lemma bit_mb w x : BitArith.bound w (BitArith.mod_bound w x).
Proof.
  unfold BitArith.bound, BitArith.mod_bound, BitArith.upper_bound.
  assert (0 < 2 ^ Z.of_N w) by (apply Z.pow_pos_nonneg; lia).
  pose proof (Z.mod_pos_bound x (2 ^ Z.of_N w) H). lia.
Qed.

Lemma bit_sb w x : BitArith.bound w (BitArith.sat_bound w x).
Proof.
  unfold BitArith.bound, BitArith.sat_bound, BitArith.maxZ, BitArith.upper_bound.
  assert (0 < 2 ^ Z.of_N w) by (apply Z.pow_pos_nonneg; lia).
  destruct (x >? 2 ^ Z.of_N w - 1) eqn:H1.
  - lia.
  - destruct (x <? 0) eqn:H2; lia.
Qed.

Lemma int_mb w x : IntArith.bound w (IntArith.mod_bound w x).
Proof.
  unfold IntArith.bound, IntArith.mod_bound, IntArith.minZ, IntArith.maxZ,
    IntArith.upper_bound, IntArith.mod_amt.
  assert (Hp : 0 < 2 ^ (Z.pos w - 1)) by (apply Z.pow_pos_nonneg; lia).
  assert (Hm : 2 ^ Z.pos w = 2 * 2 ^ (Z.pos w - 1)).
  { replace (Z.pos w) with (1 + (Z.pos w - 1)) at 1 by lia.
    rewrite Z.pow_add_r by lia. simpl. lia. }
  assert (0 < 2 ^ Z.pos w) by lia.
  pose proof (Z.mod_pos_bound x (2 ^ Z.pos w) H).
  destruct (x mod 2 ^ Z.pos w <? 2 ^ (Z.pos w - 1)) eqn:E.
  - apply Z.ltb_lt in E. lia.
  - apply Z.ltb_ge in E. lia.
Qed.

Lemma int_sb w x : IntArith.bound w (IntArith.sat_bound w x).
Proof.
  unfold IntArith.bound, IntArith.sat_bound, IntArith.minZ, IntArith.maxZ,
    IntArith.upper_bound.
  assert (Hp : 0 < 2 ^ (Z.pos w - 1)) by (apply Z.pow_pos_nonneg; lia).
  destruct (x >? 2 ^ (Z.pos w - 1) - 1) eqn:H1.
  - lia.
  - destruct (x <? - 2 ^ (Z.pos w - 1)) eqn:H2; apply Z.gtb_ltb in H1 || idtac;
      try (apply Z.ltb_lt in H2); try (apply Z.ltb_ge in H2); try lia.
    all: apply Z.gtb_ltb in H1; apply Z.ltb_ge in H1; lia.
Qed.

Lemma to_lbool'_length n v acc :
  length (le_to_lbool' n v acc) = (n + length acc)%nat.
Proof.
  revert v acc. induction n; intros; simpl; auto.
  rewrite IHn. simpl. lia.
Qed.

Lemma to_lbool_length w v : length (to_lbool w v) = N.to_nat w.
Proof.
  unfold to_lbool. rewrite to_lbool'_length. simpl. lia.
Qed.

Lemma le_lbool_bound bits : forall order res,
    0 < order -> 0 <= res -> res < order ->
    0 <= BitArith.le_lbool_to_val bits order res < order * 2 ^ Z.of_nat (length bits).
Proof.
  induction bits as [|b bits IH]; intros order res H1 H2 H3.
  - cbn [BitArith.le_lbool_to_val length]. rewrite Z.pow_0_r. lia.
  - assert (E : Z.shiftl order 1 = 2 * order) by (rewrite Z.shiftl_mul_pow2 by lia; rewrite Z.pow_1_r; lia).
    cbn [length]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    destruct b; cbn [BitArith.le_lbool_to_val]; rewrite E.
    + specialize (IH (2 * order) (res + order)). lia.
    + specialize (IH (2 * order) res). lia.
Qed.

Lemma lbool_to_val_bound bits :
  BitArith.bound (Z.to_N (Zlength bits)) (BitArith.lbool_to_val bits 1 0).
Proof.
  unfold BitArith.lbool_to_val, BitArith.bound, BitArith.upper_bound.
  pose proof (le_lbool_bound (rev bits) 1 0 ltac:(lia) ltac:(lia) ltac:(lia)).
  rewrite length_rev in H.
  rewrite Zlength_correct. rewrite Z2N.id by lia. lia.
Qed.

Lemma slice'_length (l : list bool) : forall lo hi acc,
    (lo <= hi < length l)%nat ->
    length (Ops.bitstring_slice' l lo hi acc) = (length acc + (hi - lo) + 1)%nat.
Proof.
  induction l as [|b l IH]; intros lo hi acc H; simpl in *.
  - lia.
  - destruct lo as [|lo], hi as [|hi]; simpl.
    + lia.
    + rewrite IH by lia. simpl. lia.
    + lia.
    + rewrite IH by lia. lia.
Qed.

Lemma slice_val_bound hi lo w v v' :
  (Npos lo <= Npos hi < w)%N ->
  (match v with
   | Val.Bit w' _ => w' = w
   | Val.Int w' _ => Npos w' = w
   | _ => False
   end) ->
  slice_val hi lo v = Some v' ->
  type_val v' (Typ.Bit (Npos hi - Npos lo + 1)%N).
Proof.
  intros Hw Hv Hs.
  assert (Hgen : forall (w0 : N) (z : Z), (N.pos hi < w0)%N ->
    let bits := to_lbool w0 z in
    let bits' := Ops.bitstring_slice bits (Pos.to_nat lo) (Pos.to_nat hi) in
    type_val (Val.Bit (fst (BitArith.from_lbool bits')) (snd (BitArith.from_lbool bits')))
      (Typ.Bit (Npos hi - Npos lo + 1)%N)).
  { intros w0 z Hlt bits bits'.
    assert (Hl : length bits' = (Pos.to_nat hi - Pos.to_nat lo + 1)%nat).
    { unfold bits', Ops.bitstring_slice.
      rewrite slice'_length; simpl.
      - lia.
      - rewrite length_rev. unfold bits. rewrite to_lbool_length. lia. }
    unfold BitArith.from_lbool; cbn [fst snd].
    assert (Hz : Z.to_N (Zlength bits') = (Npos hi - Npos lo + 1)%N).
    { rewrite Zlength_correct, Hl. lia. }
    rewrite <- Hz. constructor.
    apply lbool_to_val_bound. }
  destruct v as [| w1 n1 | w1 n1 | | |]; try contradiction; simpl in Hs; injection Hs as <-.
  - pose proof (Hgen w1 n1 ltac:(lia)) as H0. cbv zeta in H0. exact H0.
  - pose proof (Hgen (Npos w1) n1 ltac:(lia)) as H0. cbv zeta in H0. exact H0.
Qed.


End Helpers.

Require Import Poulet4.P4cub.Semantics.Static.Util.

Section BigStepTheorems.

Section Helpers2.
Lemma F2_nth_l {A B} (R : A -> B -> Prop) l l' :
  Forall2 R l l' -> forall i a, nth_error l i = Some a ->
  exists b, nth_error l' i = Some b /\ R a b.
Proof.
  intros H. induction H; intros [|i] a Ha; simpl in *; try discriminate.
  - injection Ha as <-. eauto.
  - eauto.
Qed.

Lemma F2_nth_r {A B} (R : A -> B -> Prop) l l' :
  Forall2 R l l' -> forall i b, nth_error l' i = Some b ->
  exists a, nth_error l i = Some a /\ R a b.
Proof.
  intros H. induction H; intros [|i] a Ha; simpl in *; try discriminate.
  - injection Ha as <-. eauto.
  - eauto.
Qed.

Lemma F2_repeat {A B} (R : A -> B -> Prop) vs t k :
  Forall2 R vs (repeat t k) -> length vs = k /\ Forall (fun x => R x t) vs.
Proof.
  revert k. induction vs as [|v vs IH]; intros [|k] H; simpl in H;
    try (inversion H; fail).
  - split; auto.
  - inversion H; subst. destruct (IH k H5) as [? ?]. split; simpl; auto.
Qed.

Lemma F2_pres {A B C} (Q : A -> C -> Prop) (R : A -> B -> Prop) (S : C -> B -> Prop)
  (es : list A) (vs : list C) :
  Forall2 Q es vs -> forall ts, Forall2 R es ts ->
  Forall (fun e => forall v t, Q e v -> R e t -> S v t) es ->
  Forall2 S vs ts.
Proof.
  intros H. induction H; intros ts Hr Hf.
  - inversion Hr; constructor.
  - inversion Hr; subst. inversion Hf; subst.
    constructor; eauto.
Qed.

Lemma F2_ex {A B C} (R : A -> B -> Prop) (Q : A -> C -> Prop) es ts :
  Forall2 R es ts ->
  Forall (fun e => forall t, R e t -> exists v, Q e v) es ->
  exists vs, Forall2 Q es vs.
Proof.
  intros H. induction H; intros Hf.
  - exists []. constructor.
  - inversion Hf as [|? ? H2 H3]; subst.
    destruct (H2 _ H) as [v Hv]. destruct (IHForall2 H3) as [vs Hvs].
    exists (v :: vs). constructor; auto.
Qed.

Lemma tv_bool v : ⊢ᵥ v ∈ Typ.Bool -> exists b, v = Val.Bool b.
Proof. intros H. inversion H; subst; try (inversion H0; fail). eauto. Qed.

Lemma tv_bit v w : ⊢ᵥ v ∈ Typ.Bit w -> exists n, v = w VW n /\ BitArith.bound w n.
Proof. intros H. inversion H; subst; try (inversion H0; fail). eauto. Qed.

Lemma tv_int v w : ⊢ᵥ v ∈ Typ.Int w -> exists n, v = w VS n /\ IntArith.bound w n.
Proof. intros H. inversion H; subst; try (inversion H0; fail). eauto. Qed.

Lemma tv_struct v b ts : ⊢ᵥ v ∈ Typ.Struct b ts ->
  exists ls vs, v = Val.Lists ls vs /\ Forall2 type_val vs ts /\ type_lst_ok ls (Typ.Struct b ts) ts.
Proof. intros H. inversion H; subst. inversion H0; subst; eauto. Qed.

Lemma tv_hdr v ts : ⊢ᵥ v ∈ Typ.Struct true ts ->
  exists b vs, v = Val.Lists (Lst.Header b) vs /\ Forall2 type_val vs ts.
Proof. intros H. inversion H; subst. inversion H0; subst; eauto. Qed.

Lemma tv_array v n t : ⊢ᵥ v ∈ Typ.Array n t ->
  exists ls vs, v = Val.Lists ls vs /\ length vs = N.to_nat n /\ Forall (fun x => ⊢ᵥ x ∈ t) vs.
Proof.
  intros H. inversion H; subst. inversion H0; subst.
  apply F2_repeat in H1 as [? ?]. eauto.
Qed.

Fixpoint exp_ind' (P : Exp.t -> Prop)
  (H1 : forall b, P (Exp.Bool b))
  (H2 : forall m w n, P (Exp.VarBit m w n))
  (H3 : forall w n, P (Exp.Bit w n))
  (H4 : forall w n, P (Exp.Int w n))
  (H5 : forall t og x, P (Exp.Var t og x))
  (H6 : forall hi lo e, P e -> P (Exp.Slice hi lo e))
  (H7 : forall t e, P e -> P (Exp.Cast t e))
  (H8 : forall t op e, P e -> P (Exp.Uop t op e))
  (H9 : forall t op e1 e2, P e1 -> P e2 -> P (Exp.Bop t op e1 e2))
  (H10 : forall ls es, Forall P es -> P (Exp.Lists ls es))
  (H11 : forall t e1 e2, P e1 -> P e2 -> P (Exp.Index t e1 e2))
  (H12 : forall t x e, P e -> P (Exp.Member t x e))
  (H13 : forall err, P (Exp.Error err))
  (e : Exp.t) {struct e} : P e :=
  let rec := exp_ind' P H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 in
  match e with
  | Exp.Bool b => H1 b
  | Exp.VarBit m w n => H2 m w n
  | Exp.Bit w n => H3 w n
  | Exp.Int w n => H4 w n
  | Exp.Var t og x => H5 t og x
  | Exp.Slice hi lo e => H6 hi lo e (rec e)
  | Exp.Cast t e => H7 t e (rec e)
  | Exp.Uop t op e => H8 t op e (rec e)
  | Exp.Bop t op e1 e2 => H9 t op e1 e2 (rec e1) (rec e2)
  | Exp.Lists ls es => H10 ls es
      ((fix go (es : list Exp.t) : Forall P es :=
          match es with
          | [] => Forall_nil _
          | e :: es => Forall_cons _ (rec e) (go es)
          end) es)
  | Exp.Index t e1 e2 => H11 t e1 e2 (rec e1) (rec e2)
  | Exp.Member t x e => H12 t x e (rec e)
  | Exp.Error err => H13 err
  end.

Ltac canon := repeat match goal with
  | H : ⊢ᵥ ?v ∈ Typ.Bool |- _ =>
      destruct (tv_bool _ H) as [? ?]; subst v; clear H
  | H : ⊢ᵥ ?v ∈ Typ.Bit ?w |- _ =>
      destruct (tv_bit _ _ H) as (? & ? & ?); subst v; clear H
  | H : ⊢ᵥ ?v ∈ Typ.Int ?w |- _ =>
      destruct (tv_int _ _ H) as (? & ? & ?); subst v; clear H
  | H : ⊢ᵥ ?v ∈ Typ.Struct true ?ts |- _ =>
      destruct (tv_hdr _ _ H) as (? & ? & ? & ?); subst v; clear H
  end.

Ltac nums := repeat match goal with
  | H : numeric _ |- _ => destruct H as [? H]
  end;
  repeat match goal with
  | H : numeric_width _ _ |- _ => inversion H; subst; clear H
  end.

Ltac bnd := first [ apply bit_mb | apply bit_sb | apply int_mb | apply int_sb | assumption ].

Lemma una_pres op τ τ' v v' :
  una_type op τ τ' -> ⊢ᵥ v ∈ τ -> eval_una op v = Some v' -> ⊢ᵥ v' ∈ τ'.
Proof.
  intros Hu Hv He. inversion Hu; subst; nums; canon; simpl in He;
    try discriminate; injection He as <-; try solve [constructor; try bnd].
  - eapply typ_lists; [apply type_header_ok | assumption].
Qed.

Lemma una_prog op τ τ' v :
  una_type op τ τ' -> ⊢ᵥ v ∈ τ -> exists v', eval_una op v = Some v'.
Proof.
  intros Hu Hv. inversion Hu; subst; nums; canon; simpl; eexists; reflexivity.
Qed.

Lemma bin_pres op τ1 τ2 τ v1 v2 v :
  bin_type op τ1 τ2 τ -> ⊢ᵥ v1 ∈ τ1 -> ⊢ᵥ v2 ∈ τ2 ->
  eval_bin op v1 v2 = Some v -> ⊢ᵥ v ∈ τ.
Proof.
  intros Hb H1 H2 He. inversion Hb; subst; nums; canon; simpl in He;
    try discriminate; injection He as <-; try solve [constructor; try bnd].
  all: try solve [constructor; unfold BitArith.concat, IntArith.concat; bnd].
Qed.

Lemma bin_prog op τ1 τ2 τ v1 v2 :
  bin_type op τ1 τ2 τ -> ⊢ᵥ v1 ∈ τ1 -> ⊢ᵥ v2 ∈ τ2 ->
  exists v, eval_bin op v1 v2 = Some v.
Proof.
  intros Hb H1 H2. inversion Hb; subst; nums; canon; simpl; try (eexists; reflexivity).
  all: destruct x1; simpl; eexists; reflexivity.
Qed.

Lemma ec_bit_s w w' z : eval_cast (Typ.Bit w) (Val.Int w' z) = Some (w VW (BitArith.mod_bound w z)).
Proof. destruct w as [|[p|p|]]; reflexivity. Qed.

Lemma ec_bit_w w w' z : eval_cast (Typ.Bit w) (Val.Bit w' z) = Some (w VW (BitArith.mod_bound w z)).
Proof. destruct w as [|[p|p|]]; reflexivity. Qed.

Lemma ec_int_s w w' z : eval_cast (Typ.Int w) (Val.Int w' z) = Some (w VS (IntArith.mod_bound w z)).
Proof. reflexivity. Qed.

Lemma ec_int_w w w' z : eval_cast (Typ.Int w) (Val.Bit w' z) = Some (w VS (IntArith.mod_bound w z)).
Proof. reflexivity. Qed.

Lemma cast_pres τ τ' v v' :
  proper_cast τ' τ -> ⊢ᵥ v ∈ τ' -> eval_cast τ v = Some v' -> ⊢ᵥ v' ∈ τ.
Proof.
  intros Hp Hv He. inversion Hp; subst; canon;
    try rewrite ec_bit_s in He; try rewrite ec_bit_w in He;
    try rewrite ec_int_s in He; try rewrite ec_int_w in He; simpl in He.
  all: try discriminate; try (injection He as <-; try solve [constructor; try bnd]).
  - destruct x; constructor; cbv; split; reflexivity.
  - eapply typ_lists; [apply type_struct_ok | assumption].
Qed.

Lemma cast_prog τ τ' v :
  proper_cast τ' τ -> ⊢ᵥ v ∈ τ' -> exists v', eval_cast τ v = Some v'.
Proof.
  intros Hp Hv. inversion Hp; subst; canon; try (rewrite ec_bit_s; eexists; reflexivity); try (rewrite ec_bit_w; eexists; reflexivity); try (eexists; reflexivity).
Qed.


Lemma slice_val_bit hi lo w n : exists v', slice_val hi lo (w VW n) = Some v'.
Proof.
  unfold slice_val.
  destruct (BitArith.from_lbool (Ops.bitstring_slice (to_lbool w n) (Pos.to_nat lo) (Pos.to_nat hi))) as [a b]; eexists; reflexivity.
Qed.

Lemma slice_val_int hi lo w n : exists v', slice_val hi lo (w VS n) = Some v'.
Proof.
  unfold slice_val.
  destruct (BitArith.from_lbool (Ops.bitstring_slice (to_lbool (Npos w) n) (Pos.to_nat lo) (Pos.to_nat hi))) as [a b]; eexists; reflexivity.
Qed.
End Helpers2.
Section ExpPreservation.

Theorem exp_big_step_preservation : forall ϵ e v Δ Γ τ,
        ⟨ ϵ, e ⟩ ⇓ v ->
        Forall2 type_val ϵ Γ ->
        `⟨ Δ, Γ ⟩ ⊢ e ∈ τ ->
        ⊢ᵥ v ∈ τ.
Proof.
  intros ϵ e. induction e using exp_ind'; intros v Δ Γ τ Hbs HF Ht;
    inversion Hbs; subst; inversion Ht; subst.
  - constructor.
  - constructor; assumption.
  - constructor; assumption.
  - constructor; assumption.
  - (* var *)
    destruct (F2_nth_l _ _ _ HF _ _ ltac:(eassumption)) as (b & Hb & Hv).
    assert (b = τ) by congruence. subst. exact Hv.
  - (* slice *)
    pose proof (IHe _ _ _ _ ltac:(eassumption) HF ltac:(eassumption)) as Hv.
    match goal with H : numeric_width _ _ |- _ => inversion H; subst end.
    + apply tv_bit in Hv as (n & -> & Hn).
      eapply slice_val_bound; [eassumption | | eassumption]; simpl; reflexivity.
    + apply tv_int in Hv as (n & -> & Hn).
      eapply slice_val_bound; [eassumption | | eassumption]; simpl; reflexivity.
  - (* cast *)
    pose proof (IHe _ _ _ _ ltac:(eassumption) HF ltac:(eassumption)) as Hv.
    eapply cast_pres; eauto.
  - (* uop *)
    pose proof (IHe _ _ _ _ ltac:(eassumption) HF ltac:(eassumption)) as Hv.
    eapply una_pres; eauto.
  - (* bop *)
    pose proof (IHe1 _ _ _ _ ltac:(eassumption) HF ltac:(eassumption)) as Hv1.
    pose proof (IHe2 _ _ _ _ ltac:(eassumption) HF ltac:(eassumption)) as Hv2.
    eapply bin_pres; eauto.
  - (* lists *)
    eapply typ_lists; [eassumption|].
    eapply F2_pres; [eassumption|eassumption|].
    eapply Forall_impl; [|eassumption].
    intros a Ha v0 t Hq Hr. eapply Ha; eassumption.
  - (* index *)
    pose proof (IHe1 _ _ _ _ ltac:(eassumption) HF ltac:(eassumption)) as Hv.
    destruct (tv_array _ _ _ Hv) as (ls' & vs' & Heq & Hl & Hf).
    injection Heq as <- <-.
    rewrite Forall_forall in Hf. apply Hf. eapply nth_error_In. eassumption.
  - (* member *)
    pose proof (IHe _ _ _ _ ltac:(eassumption) HF ltac:(eassumption)) as Hv.
    destruct (tv_struct _ _ _ Hv) as (ls' & vs' & Heq & Hvs & Hok).
    injection Heq as <- <-.
    destruct (F2_nth_l _ _ _ Hvs _ _ ltac:(eassumption)) as (b0 & Hb & Hb2).
    assert (b0 = τ) by congruence. subst. exact Hb2.
  - (* error *) constructor.
Qed.

End ExpPreservation.

Section ExpProgress.

Theorem exp_big_step_progress : forall Δ Γ e τ ϵ,
        Forall2 type_val ϵ Γ ->
        `⟨ Δ, Γ ⟩ ⊢ e ∈ τ ->
        exists v, ⟨ ϵ, e ⟩ ⇓ v.
Proof.
  intros Δ Γ e. revert Δ Γ. induction e using exp_ind'; intros Δ Γ τ ϵ HF Ht;
    inversion Ht; subst.
  - eexists; constructor.
  - eexists; constructor.
  - eexists; constructor.
  - eexists; constructor.
  - (* var *)
    destruct (F2_nth_r _ _ _ HF _ _ ltac:(eassumption)) as (a & Ha & _).
    eexists; econstructor; eassumption.
  - (* slice *)
    destruct (IHe _ _ _ _ HF ltac:(eassumption)) as [v Hv].
    pose proof (exp_big_step_preservation _ _ _ _ _ _ Hv HF ltac:(eassumption)) as Hty.
    match goal with H : numeric_width _ _ |- _ => inversion H; subst end.
    + apply tv_bit in Hty as (n & -> & Hn).
      destruct (slice_val_bit hi lo w n) as [v' Hs].
      eexists. econstructor; eassumption.
    + apply tv_int in Hty as (n & -> & Hn).
      destruct (slice_val_int hi lo w0 n) as [v' Hs].
      eexists. econstructor; eassumption.
  - (* cast *)
    destruct (IHe _ _ _ _ HF ltac:(eassumption)) as [v Hv].
    pose proof (exp_big_step_preservation _ _ _ _ _ _ Hv HF ltac:(eassumption)) as Hty.
    destruct (cast_prog _ _ _ ltac:(eassumption) Hty) as [v' Hv'].
    eexists. econstructor; eassumption.
  - (* uop *)
    destruct (IHe _ _ _ _ HF ltac:(eassumption)) as [v Hv].
    pose proof (exp_big_step_preservation _ _ _ _ _ _ Hv HF ltac:(eassumption)) as Hty.
    destruct (una_prog _ _ _ _ ltac:(eassumption) Hty) as [v' Hv'].
    eexists. econstructor; eassumption.
  - (* bop *)
    destruct (IHe1 _ _ _ _ HF ltac:(eassumption)) as [v1 Hv1].
    destruct (IHe2 _ _ _ _ HF ltac:(eassumption)) as [v2 Hv2].
    pose proof (exp_big_step_preservation _ _ _ _ _ _ Hv1 HF ltac:(eassumption)) as Hty1.
    pose proof (exp_big_step_preservation _ _ _ _ _ _ Hv2 HF ltac:(eassumption)) as Hty2.
    destruct (bin_prog _ _ _ _ _ _ ltac:(eassumption) Hty1 Hty2) as [v Hv].
    eexists. econstructor; eassumption.
  - (* lists *)
    destruct (F2_ex _ (exp_big_step ϵ) _ _ ltac:(eassumption)) as [vs Hvs].
    + eapply Forall_impl; [|eassumption].
      intros a Ha t Ht'. eapply Ha; eassumption.
    + eexists. constructor. eassumption.
  - (* index *)
    destruct (IHe1 _ _ _ _ HF ltac:(eassumption)) as [v1 Hv1].
    destruct (IHe2 _ _ _ _ HF ltac:(eassumption)) as [v2 Hv2].
    pose proof (exp_big_step_preservation _ _ _ _ _ _ Hv1 HF ltac:(eassumption)) as Hty1.
    pose proof (exp_big_step_preservation _ _ _ _ _ _ Hv2 HF ltac:(eassumption)) as Hty2.
    destruct (tv_array _ _ _ Hty1) as (ls' & vs' & -> & Hl & Hf).
    apply tv_bit in Hty2 as (n & -> & Hn).
    unfold BitArith.bound, BitArith.upper_bound in *.
    destruct (nth_error vs' (Z.to_nat n)) as [v|] eqn:E.
    + eexists. econstructor; eassumption.
    + exfalso. apply nth_error_None in E.
      rewrite Hl in E. rewrite Z_N_nat in E. lia.
  - (* member *)
    destruct (IHe _ _ _ _ HF ltac:(eassumption)) as [v Hv].
    pose proof (exp_big_step_preservation _ _ _ _ _ _ Hv HF ltac:(eassumption)) as Hty.
    destruct (tv_struct _ _ _ Hty) as (ls' & vs' & -> & Hvs & Hok).
    destruct (F2_nth_r _ _ _ Hvs _ _ ltac:(eassumption)) as (a & Ha & _).
    eexists. econstructor; eassumption.
  - eexists; constructor.
Qed.

End ExpProgress.

End BigStepTheorems.
