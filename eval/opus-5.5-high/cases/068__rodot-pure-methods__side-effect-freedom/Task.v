Set Implicit Arguments.

Require Import LibExtra AbstractSyntax TypingMode GeneralTyping.

Require Import OperationalSemantics ConfigTyping MethodCall.

(* ===== supporting development ===== *)
Require Import Equivalence Indep Deref.
Require Import RecordTypes InertContext EnvCorrespondence TFree HeapCorrespondence ConfigVarkinds HeapUpdate.
Require Import Coq.Program.Equality Lia.
From TLC Require Import LibFset.

(* ---------- D1 ---------- *)

(* ---------- mode facts ---------- *)
Definition sefm (m: mode) := mode_sef' m = mode_sef_guarantee /\ mode_has_mutability' m = true.

Ltac mcase m := destruct m; simpl in *; try discriminate; try tauto.

Lemma sefm_fun m: sefm m -> mode_has_fun' m = false.
Proof. unfold sefm; intros [H1 H2]; mcase m; reflexivity. Qed.
Lemma sefm_incap m: sefm m -> mode_incap' m = mode_incap_nocap.
Proof. unfold sefm; intros [H1 H2]; mcase m; reflexivity. Qed.
Lemma sefm_hasincap m: sefm m -> mode_has_incap' m = true.
Proof. unfold sefm; intros [H1 H2]; mcase m; reflexivity. Qed.
Lemma sefm_vis m: sefm m -> mode_visibility' m = mode_visibility_hide_method.
Proof. unfold sefm; intros [H1 H2]; mcase m; reflexivity. Qed.
Lemma sefm_refcaps m: sefm m -> mode_refcaps' m = mode_refcaps_mutability.
Proof. unfold sefm; intros [H1 H2]; mcase m; reflexivity. Qed.
Lemma sefm_corr m: sefm m -> mode_refcap_corr' m = mode_refcap_corr_ref_mutability.
Proof. unfold sefm; intros [H1 H2]; mcase m; reflexivity. Qed.
Lemma sefm_vpa m: sefm m -> mode_viewpoint_adaptation' m = mode_viewpoint_adapt_mutability.
Proof. unfold sefm; intros [H1 H2]; mcase m; reflexivity. Qed.
Lemma sefm_objlit m: sefm m -> mode_objlit_refcaps' m = mode_objlit_refcaps_mutable.
Proof. unfold sefm; intros [H1 H2]; mcase m; reflexivity. Qed.
Lemma sefm_topnm m: sefm m ->
  mode_top_nm' m = mode_top_nm_subtype \/ mode_top_nm' m = mode_top_nm_complement.
Proof. unfold sefm; intros [H1 H2]; mcase m. Qed.

(* ---------- sizes ---------- *)
Fixpoint typ_size (T: typ) : nat :=
  match T with
  | typ_top | typ_bot | typ_nocap | typ_sel _ _ _ => 1
  | typ_rcd D => S (dec_size D)
  | typ_and T1 T2 | typ_or T1 T2 | typ_fun T1 T2 => S (typ_size T1 + typ_size T2)
  | typ_bnd T => S (typ_size T)
  end
with dec_size (D: dec) : nat :=
  match D with
  | dec_typ _ T1 T2 | dec_fld _ T1 T2 => S (typ_size T1 + typ_size T2)
  | dec_met _ T1 T2 T3 => S (typ_size T1 + typ_size T2 + typ_size T3)
  end.

Scheme typ_mut := Induction for typ Sort Prop
with dec_mut := Induction for dec Sort Prop.
Combined Scheme typ_dec_mut from typ_mut, dec_mut.

Lemma size_open_rec: (forall T n x, typ_size (open_rec_typ n x T) = typ_size T)
  /\ (forall D n x, dec_size (open_rec_dec n x D) = dec_size D).
Proof.
  apply typ_dec_mut; intros; simpl; try rewrite H; try rewrite H0; try rewrite H1; auto.
Qed.

Lemma size_open: forall T n x, typ_size (open_rec n x T) = typ_size T.
Proof. intros. apply size_open_rec. Qed.

(* ---------- type equivalence ---------- *)
Lemma tyq_refl_size: forall n e T, typ_size T < n -> tyq_typ e T T.
Proof.
  induction n; intros e T Hs; [inversion Hs|].
  destruct T; simpl in Hs.
  - apply tyq_typ_nulary; constructor.
  - apply tyq_typ_nulary; constructor.
  - destruct d; simpl in Hs.
    + apply tyq_typ_typ; intros x; apply IHn; rewrite size_open; lia.
    + apply tyq_typ_fld; apply IHn; lia.
    + apply tyq_typ_met; intros; try apply IHn; repeat rewrite size_open; lia.
  - apply tyq_typ_andor; [constructor| apply IHn; lia | apply IHn; lia].
  - apply tyq_typ_andor; [constructor| apply IHn; lia | apply IHn; lia].
  - apply tyq_typ_sel.
  - apply tyq_typ_bnd; intros; apply IHn; rewrite size_open; lia.
  - apply tyq_typ_fun; intros; apply IHn; try rewrite size_open; lia.
  - apply tyq_typ_nulary; constructor.
Qed.

Lemma tyq_refl: forall e T, tyq_typ e T T.
Proof. intros. eapply tyq_refl_size; eauto. Qed.

Lemma tyq_sym: forall e T U, tyq_typ e T U -> tyq_typ e U T.
Proof.
  introv H; induction H; try solve [constructor; auto].
  - apply tyq_typ_sel_normal. apply tyq_var_sym; auto.
Qed.


Lemma tyq_and_inv: forall e A B V, tyq_typ e (typ_and A B) V ->
  exists A' B', V = typ_and A' B' /\ tyq_typ e A A' /\ tyq_typ e B B'.
Proof.
  introv H. remember (typ_and A B) as X. destruct H; try discriminate.
  - subst; inversion H.
  - destruct H; inversion HeqX; subst; eauto.
Qed.

Lemma tyq_or_inv: forall e A B V, tyq_typ e (typ_or A B) V ->
  exists A' B', V = typ_or A' B' /\ tyq_typ e A A' /\ tyq_typ e B B'.
Proof.
  introv H. remember (typ_or A B) as X. destruct H; try discriminate.
  - subst; inversion H.
  - destruct H; inversion HeqX; subst; eauto.
Qed.

Lemma tyq_nulary_inv: forall e A V, typ_nulary A -> tyq_typ e A V -> V = A.
Proof.
  introv HA H. destruct H; auto; try solve [inversion HA].
  destruct H; inversion HA.
Qed.


Ltac tyq_struct H' c :=
  inversion H'; subst;
  try match goal with Hn: typ_nulary _ |- _ => inversion Hn end;
  try match goal with Ha: typ_andor _ |- _ => destruct Ha; discriminate end;
  apply c; intros; unfold typing_equiv in *; eauto.

Lemma tyq_trans: forall e T U, tyq_typ e T U -> forall V, tyq_typ e U V -> tyq_typ e T V.
Proof.
  introv H; induction H; introv H'.
  - apply tyq_nulary_inv in H'; subst; auto. constructor; auto.
  - destruct H.
    + apply tyq_and_inv in H'. destruct H' as (?&?&?&?&?); subst.
      apply tyq_typ_andor; [constructor| apply IHtyq_typ; auto | apply IHtyq_typ0; auto].
    + apply tyq_or_inv in H'. destruct H' as (?&?&?&?&?); subst.
      apply tyq_typ_andor; [constructor| apply IHtyq_typ; auto | apply IHtyq_typ0; auto].
  - tyq_struct H' tyq_typ_fun.
  - tyq_struct H' tyq_typ_fld.
  - tyq_struct H' tyq_typ_typ.
  - inversion H'; subst;
    try match goal with Hn: typ_nulary _ |- _ => inversion Hn end;
    try match goal with Ha: typ_andor _ |- _ => destruct Ha; discriminate end.
    + apply tyq_typ_sel_normal; eapply tyq_var_trans; eauto.
    + apply tyq_typ_sel_normal; auto.
  - auto.
  - tyq_struct H' tyq_typ_bnd.
  - tyq_struct H' tyq_typ_met.
Qed.
#[export] Hint Unfold typing_equiv: core.

Ltac tyq_kill := try match goal with Hn: typ_nulary _ |- _ => solve [inversion Hn] end;
  try match goal with Ha: typ_andor _ |- _ => solve [destruct Ha; discriminate] end.
Ltac use_tyq_hyp := match goal with Hq: forall _: var, typing_equiv _ _ _ |- _ => apply Hq end.

(* ---------- D2 ---------- *)

Notation mutl := (typ_label_refcap typ_refcap_mutability).
Notation mutrcd S U := (typ_rcd (dec_typ mutl S U)).
Notation mutbot := (mutrcd typ_bot typ_bot).

(* and-components *)
Inductive comp : typ -> typ -> Prop :=
| comp_refl T: comp T T
| comp_and1 T A B: comp T (typ_and A B) -> comp T A
| comp_and2 T A B: comp T (typ_and A B) -> comp T B.
#[export] Hint Constructors comp: core.

Lemma comp_trans: forall A B, comp A B -> forall C, comp B C -> comp A C.
Proof. introv H1 H2; induction H2; eauto. Qed.

Lemma comp_and_inv: forall A B X, comp (typ_and A B) X -> X = typ_and A B \/ comp A X \/ comp B X.
Proof.
  introv H; remember (typ_and A B) as Y; induction H; subst; auto;
  destruct IHcomp as [Heq|[Hc|Hc]]; auto; try (inverts Heq; auto); eauto.
Qed.

Lemma comp_rcd_inv: forall D X, comp (typ_rcd D) X -> X = typ_rcd D.
Proof. introv H; remember (typ_rcd D) as Y; induction H; subst; auto; specialize (IHcomp eq_refl); discriminate. Qed.

Lemma open_dec_label: forall n x D, label_of (open_rec_dec n x D) = label_of D.
Proof. destruct D; reflexivity. Qed.

Lemma record_dec_open: forall D n x, record_dec D -> record_dec (open_rec_dec n x D).
Proof. introv H; inverts H; simpl; constructor. Qed.

Lemma record_typ_open: forall R ls, record_typ R ls -> forall n x, record_typ (open_rec_typ n x R) ls.
Proof.
  introv H; induction H; intros; simpl.
  - subst. rewrite <- (open_dec_label n x). constructor; auto using record_dec_open.
  - subst. rewrite <- (open_dec_label n x). constructor; auto using record_dec_open.
    rewrite open_dec_label; auto.
Qed.

Lemma rec_comp_rcd: forall R ls, record_typ R ls -> forall D, comp R (typ_rcd D) ->
  record_dec D /\ label_of D \in ls.
Proof.
  introv H; induction H; intros ? Hc.
  - apply comp_rcd_inv in Hc; inverts Hc. split; auto. subst; apply in_singleton_self.
  - apply comp_and_inv in Hc. destruct Hc as [Hc|[Hc|Hc]]; [discriminate| |].
    + destruct (IHrecord_typ _ Hc) as [? ?]. split; auto. rewrite in_union; auto.
    + apply comp_rcd_inv in Hc; inverts Hc. split; auto. rewrite in_union; right; subst; apply in_singleton_self.
Qed.

Lemma rec_comp_uniq: forall R ls, record_typ R ls -> forall D1 D2,
  comp R (typ_rcd D1) -> comp R (typ_rcd D2) -> label_of D1 = label_of D2 -> D1 = D2.
Proof.
  introv H; induction H; intros D1 D2 Hc1 Hc2 Hl.
  - apply comp_rcd_inv in Hc1; apply comp_rcd_inv in Hc2. inverts Hc1; inverts Hc2; auto.
  - apply comp_and_inv in Hc1; apply comp_and_inv in Hc2.
    destruct Hc1 as [Hc1|[Hc1|Hc1]]; [discriminate| |]; destruct Hc2 as [Hc2|[Hc2|Hc2]]; try discriminate.
    + eauto.
    + apply comp_rcd_inv in Hc2; inverts Hc2. destruct (rec_comp_rcd H Hc1) as [? ?]. subst. rewrite Hl in *. false.
    + apply comp_rcd_inv in Hc1; inverts Hc1. destruct (rec_comp_rcd H Hc2) as [? ?]. subst. rewrite <- Hl in *. false.
    + apply comp_rcd_inv in Hc1; apply comp_rcd_inv in Hc2; inverts Hc1; inverts Hc2; auto.
Qed.

Lemma rec_comp_nobnd: forall R ls, record_typ R ls -> forall T, comp R (typ_bnd T) -> False.
Proof.
  introv H; induction H; intros ? Hc.
  - apply comp_rcd_inv in Hc; discriminate.
  - apply comp_and_inv in Hc. destruct Hc as [Hc|[Hc|Hc]]; [discriminate|eauto|].
    apply comp_rcd_inv in Hc; discriminate.
Qed.

Lemma comp_bnd_inv: forall R X, comp (typ_bnd R) X -> X = typ_bnd R.
Proof. introv H; remember (typ_bnd R) as Y; induction H; subst; auto; specialize (IHcomp eq_refl); discriminate. Qed.

Lemma objref_comp: forall R M X, comp (typ_and (typ_bnd R) M) X ->
  X = typ_and (typ_bnd R) M \/ X = typ_bnd R \/ comp M X.
Proof.
  introv H. apply comp_and_inv in H. destruct H as [H|[H|H]]; auto.
  apply comp_bnd_inv in H; auto.
Qed.

Section Inert.
Context {typing_mode: Mode}.
Context (Hm: sefm typing_mode).
Context (G: ctx).
Context (HG: inert G).

Lemma inert_binds: forall x T, ctx_binds x T G ->
  exists R Tb ls, T = typ_and (typ_bnd R) (mutrcd typ_bot Tb) /\ record_typ R ls /\ typ_indep_b 0 R.
Proof.
  clear -Hm HG. induction HG; introv Hb.
  - inverts Hb.
  - inverts Hb; eauto.
    match goal with Hi: inert_typ _ _ |- _ => inverts Hi end.
    + match goal with Hf: mode_has_fun' _ = true |- _ => rewrite (sefm_fun Hm) in Hf; discriminate end.
    + match goal with Hr: record_type _ |- _ => destruct Hr as [ls Hls] end.
      match goal with Hr: refcap_inert_type _ _ |- _ =>
        unfold refcap_inert_type in Hr; rewrite (sefm_refcaps Hm) in Hr; inverts Hr end;
      do 3 eexists; splits; eauto.
Qed.

Inductive prec (x: var) : typ -> Prop :=
| prec_bind T: ctx_binds x T G -> prec x T
| prec_and1 T U: prec x (typ_and T U) -> prec x T
| prec_and2 T U: prec x (typ_and T U) -> prec x U
| prec_rec T: prec x (typ_bnd T) -> prec x (open x T).

Lemma prec_char: forall x T, prec x T -> exists R Tb ls,
  ctx_binds x (typ_and (typ_bnd R) (mutrcd typ_bot Tb)) G /\ record_typ R ls /\ typ_indep_b 0 R /\
  (comp (typ_and (typ_bnd R) (mutrcd typ_bot Tb)) T \/ comp (open x R) T).
Proof.
  introv H; induction H.
  - forwards (R&Tb&ls&->&?&?): inert_binds H. do 3 eexists; splits; eauto.
  - destruct IHprec as (R&Tb&ls&?&?&?&[?|?]); do 3 eexists; splits; eauto.
  - destruct IHprec as (R&Tb&ls&?&?&?&[?|?]); do 3 eexists; splits; eauto.
  - destruct IHprec as (R&Tb&ls&?&?&?&[Hc|Hc]); do 3 eexists; splits; eauto.
    + apply objref_comp in Hc. destruct Hc as [Hc|[Hc|Hc]]; try discriminate.
      * inverts Hc. right; auto.
      * apply comp_rcd_inv in Hc; discriminate.
    + false. eapply (rec_comp_nobnd (record_typ_open H1 0 x)); eauto.
Qed.

Lemma binds_fun: forall x T1 T2 G', ctx_binds x T1 G' -> ctx_binds x T2 G' -> T1 = T2.
Proof.
  introv H1; induction H1; introv H2; inverts H2; auto; try congruence.
Qed.

Lemma prec_rcd: forall x D, prec x (typ_rcd D) -> exists R Tb ls,
  ctx_binds x (typ_and (typ_bnd R) (mutrcd typ_bot Tb)) G /\ record_typ R ls /\ typ_indep_b 0 R /\
  ((D = dec_typ mutl typ_bot Tb) \/ (comp (open x R) (typ_rcd D) /\ record_dec D)).
Proof.
  introv H. forwards (R&Tb&ls&?&?&?&[Hc|Hc]): prec_char H; do 3 eexists; splits; eauto.
  - apply objref_comp in Hc. destruct Hc as [Hc|[Hc|Hc]]; try discriminate.
    apply comp_rcd_inv in Hc. inverts Hc; auto.
  - right; split; auto. eapply (rec_comp_rcd (record_typ_open H1 0 x)); eauto.
Qed.

Lemma prec_typ_lower: forall x L S U, prec x (typ_rcd (dec_typ L S U)) -> S = typ_bot \/ S = U.
Proof.
  introv H. forwards (R&Tb&ls&?&?&?&[Hd|(?&Hd)]): prec_rcd H.
  - inverts Hd; auto.
  - inverts Hd; auto.
Qed.

Lemma prec_typ_uniq: forall x L S U S' U', prec x (typ_rcd (dec_typ L S U)) ->
  prec x (typ_rcd (dec_typ L S' U')) -> S = S' /\ U = U'.
Proof.
  introv H1 H2. forwards (R&Tb&ls&Hb&?&?&[Hd|(Hc1&Hd1)]): prec_rcd H1;
  forwards (R'&Tb'&ls'&Hb'&?&?&[Hd'|(Hc2&Hd2)]): prec_rcd H2;
  forwards Heq: binds_fun Hb Hb'; inverts Heq.
  - inverts Hd; inverts Hd'; auto.
  - inverts Hd; inverts Hd2.
  - inverts Hd'; inverts Hd1.
  - forwards Heq: rec_comp_uniq Hc1 Hc2; [apply record_typ_open; eauto| reflexivity|]. inverts Heq; auto.
Qed.

End Inert.

(* ---------- D2b ---------- *)

(* ---------- opening commutes ---------- *)
Lemma avar_open_comm: forall (a: avar) i j x y, i <> j ->
  open_rec i x (open_rec j y a) = open_rec j y (open_rec i x a).
Proof.
  intros [k|z] i j x y Hij; simpl; auto.
  repeat (case_if; simpl); auto; subst; try congruence.
Qed.

Lemma open_comm_rec: (forall T i j x y, i <> j ->
    open_rec_typ i x (open_rec_typ j y T) = open_rec_typ j y (open_rec_typ i x T))
  /\ (forall D i j x y, i <> j ->
    open_rec_dec i x (open_rec_dec j y D) = open_rec_dec j y (open_rec_dec i x D)).
Proof.
  apply typ_dec_mut; intros; simpl; f_equal; auto;
  try solve [apply avar_open_comm; auto].
Qed.

Lemma open_comm: forall (T: typ) i j x y, i <> j ->
  open_rec i x (open_rec j y T) = open_rec j y (open_rec i x T).
Proof. intros. apply (proj1 open_comm_rec); auto. Qed.

(* ---------- equivalence is preserved by opening ---------- *)
Lemma tyq_open: forall e T1 T2, tyq_typ e T1 T2 -> forall n y, tyq_typ e (open_rec_typ n y T1) (open_rec_typ n y T2).
Proof.
  introv H; induction H; intros; unfold typing_equiv in *.
  - inverts H; simpl; apply tyq_typ_nulary; constructor.
  - destruct H; simpl.
    + apply (tyq_typ_andor (T:=typ_and)); [constructor|apply IHtyq_typ|apply IHtyq_typ0].
    + apply (tyq_typ_andor (T:=typ_or)); [constructor|apply IHtyq_typ|apply IHtyq_typ0].
  - simpl. apply tyq_typ_fun; unfold typing_equiv in *; eauto. intros z.
    unfold open. rewrite !(@open_comm _ 0 (S n)); auto.
  - simpl. apply tyq_typ_fld; unfold typing_equiv in *; eauto.
  - simpl. apply tyq_typ_typ; unfold typing_equiv in *; intros z; unfold open; rewrite !(@open_comm _ 0 (S n)); auto.
  - simpl. apply tyq_typ_sel_normal; auto.
  - simpl. apply tyq_typ_sel.
  - simpl. apply tyq_typ_bnd; unfold typing_equiv in *; intros z; unfold open; rewrite !(@open_comm _ 0 (S n)); auto.
  - simpl. apply tyq_typ_met; unfold typing_equiv in *; intros; unfold open; eauto.
    + rewrite !(@open_comm _ 0 (S n)); auto.
    + rewrite !(@open_comm _ 1 (S (S n))); auto. rewrite !(@open_comm _ 0 (S (S n))); auto.
Qed.

(* ---------- independence and opening with equivalent variables ---------- *)
Lemma indep_open_tyq: forall e v T, typ_indep v T -> forall k, v = avar_b k ->
  forall x x', tyq_var e x x' -> tyq_typ e (open_rec_typ k x T) (open_rec_typ k x' T).
Proof.
  introv H; induction H; introv Hv Hx; subst; try discriminate; simpl.
  - inverts H; simpl; apply tyq_typ_nulary; constructor.
  - apply (tyq_typ_andor (T:=typ_and)); [constructor|eauto|eauto].
  - apply (tyq_typ_andor (T:=typ_or)); [constructor|eauto|eauto].
  - apply tyq_typ_fld; eauto.
  - inverts Hv. apply tyq_typ_typ; intros z; apply tyq_open; eauto.
  - inverts Hv. apply tyq_typ_fun; [eauto|]. intros z; apply tyq_open; eauto.
  - assert (E1: open_rec k x v1 = v1) by (destruct v1; simpl; auto; case_if; subst; auto; false).
    assert (E2: open_rec k x' v1 = v1) by (destruct v1; simpl; auto; case_if; subst; auto; false).
    assert (E3: open_rec k x v2 = v2) by (destruct v2; simpl; auto; case_if; subst; auto; false).
    assert (E4: open_rec k x' v2 = v2) by (destruct v2; simpl; auto; case_if; subst; auto; false).
    simpl in *. rewrite E1, E2, E3, E4. apply tyq_typ_sel.
  - assert (E3: open_rec k x v2 = v2) by (destruct v2; simpl; auto; case_if; subst; auto; false).
    assert (E4: open_rec k x' v2 = v2) by (destruct v2; simpl; auto; case_if; subst; auto; false).
    simpl in *. rewrite E3, E4.
    destruct v1 as [i|z]; simpl.
    + case_if; [apply tyq_typ_sel_normal; auto| apply tyq_typ_sel].
    + apply tyq_typ_sel.
  - inverts Hv. apply tyq_typ_bnd; intros z; apply tyq_open; eauto.
  - inverts Hv. apply tyq_typ_met; intros; repeat apply tyq_open; eauto.
Qed.

Lemma indep_and_inv: forall v A B, typ_indep v (typ_and A B) -> typ_indep v A /\ typ_indep v B.
Proof. introv H; inverts H as H; [inverts H|]; auto. Qed.

Lemma indep_comp: forall v R X, typ_indep v R -> comp R X -> typ_indep v X.
Proof. introv Hi Hc; induction Hc; auto; forwards (?&?): indep_and_inv (IHHc Hi); auto. Qed.

Lemma comp_open: forall R n x X, comp (open_rec_typ n x R) X -> exists X0, comp R X0 /\ X = open_rec_typ n x X0.
Proof.
  introv H; remember (open_rec_typ n x R) as Y. induction H; subst.
  - eauto.
  - destruct IHcomp as (X0&Hc&Heq); auto. destruct X0; inverts Heq. eauto.
  - destruct IHcomp as (X0&Hc&Heq); auto. destruct X0; inverts Heq. eauto.
Qed.

Lemma binds_dom: forall x T G, ctx_binds x T G -> x \in ctx_dom G.
Proof.
  introv H; induction H; simpl; try rewrite in_union; auto.
  left; apply in_singleton_self.
Qed.

Lemma k_after_binds: forall v vk t G1 G2, ctx_binds_k_after v vk t G1 G2 -> ctx_binds v t G1.
Proof. introv H; induction H; constructor; auto. Qed.

Section Alias.
Context {typing_mode: Mode}.
Context (Hm: sefm typing_mode).

Lemma k_after_suffix: forall G1 v vk t G2, ctx_binds_k_after v vk t G1 G2 -> inert G1 ->
  forall z T, ctx_binds z T G2 -> ctx_binds z T G1.
Proof.
  introv H; induction H; introv Hi Hb; inverts Hi.
  - constructor; auto. intro; subst. apply binds_dom in Hb. contradiction.
  - constructor; eauto. intro; subst. forwards Hb': IHctx_binds_k_after; eauto.
    apply binds_dom in Hb'. contradiction.
Qed.

Lemma corr_binds: forall G e, inert G -> renv_corr G e -> forall w y, binds w y e ->
  exists R Tb, ctx_binds w (typ_and (typ_bnd R) (mutrcd typ_bot Tb)) G /\
               ctx_binds y (typ_and (typ_bnd R) (mutrcd typ_bot typ_bot)) G.
Proof.
  introv Hi Hc; induction Hc; introv Hb.
  - false. eapply binds_empty_inv; eauto.
  - apply binds_push_inv in Hb. destruct Hb as [(->&->)|(?&Hb)]; eauto.
    inverts H1.
    + match goal with Hr: match mode_refcap_corr' _ with _ => _ end |- _ =>
        rewrite (sefm_corr Hm) in Hr; destruct Hr as (Tb&->&->) end.
      exists T Tb. split.
      * eapply k_after_binds; eauto.
      * eapply k_after_suffix; eauto. eapply k_after_binds; eauto.
    + rewrite (sefm_fun Hm) in *; discriminate.
Qed.

Definition same_rec G x x' := x = x' \/ exists R Tb Tb',
  ctx_binds x (typ_and (typ_bnd R) (mutrcd typ_bot Tb)) G /\
  ctx_binds x' (typ_and (typ_bnd R) (mutrcd typ_bot Tb')) G.

Lemma tyq_var_same: forall G e, inert G -> renv_corr G e -> forall x x', tyq_var e x x' -> same_rec G x x'.
Proof.
  introv Hi Hc H; revert Hc; induction H; intros Hc;
  repeat match goal with IH: renv_corr _ _ -> _ |- _ => specialize (IH Hc) end.
  - left; auto.
  - right. destruct (corr_binds Hi Hc H) as (R&Tb&?&?). eauto 6.
  - destruct IHtyq_var as [->|(R&Tb&Tb'&?&?)]; [left|right]; eauto 6.
  - destruct IHtyq_var as [->|(R&Tb&Tb'&H1&H2)]; auto.
    destruct IHtyq_var0 as [->|(R'&Tc&Tc'&H3&H4)]; [right; eauto 6|].
    forwards Heq: binds_fun H2 H3. inverts Heq. right; eauto 6.
Qed.

Lemma prec_comp: forall G x T U, prec G x T -> comp T U -> prec G x U.
Proof. introv H Hc; induction Hc; eauto using prec. Qed.

Lemma comp_open_fwd: forall R X, comp R X -> forall n x, comp (open_rec_typ n x R) (open_rec_typ n x X).
Proof. introv H; induction H; intros; simpl in *; eauto. Qed.

(* the record declarations of equivalent variables are equivalent *)
Lemma alias_prec: forall G e, inert G -> renv_corr G e -> forall x x' D,
  tyq_var e x x' -> prec G x (typ_rcd D) -> record_dec D ->
  exists D', prec G x' (typ_rcd D') /\ record_dec D' /\ tyq_typ e (typ_rcd D) (typ_rcd D').
Proof.
  introv Hi Hc Hx Hp Hr.
  forwards [->|(R&Tb&Tb'&Hb&Hb')]: tyq_var_same Hi Hc Hx.
  - exists D; splits; auto. apply tyq_refl.
  - forwards (R1&Tb1&ls&Hb1&Hrec&Hind&[Hd|(Hcomp&_)]): prec_rcd Hm Hi Hp.
    + subst. inverts Hr.
    + forwards Heq: binds_fun Hb Hb1. inverts Heq.
      forwards (X0&Hc0&HX): comp_open Hcomp. destruct X0; inverts HX.
      exists (open_rec_dec 0 x' d). splits.
      * eapply prec_comp. eapply prec_rec. eapply prec_and1. eapply prec_bind. eauto.
        apply (comp_open_fwd Hc0 0 x').
      * forwards Hd: rec_comp_rcd Hrec Hc0. destruct Hd as [Hd _].
        apply record_dec_open; auto.
      * forwards Hid: indep_comp Hind Hc0.
        assert (Ht := indep_open_tyq Hid eq_refl Hx). simpl in Ht. auto.
Qed.
End Alias.

(* ---------- D3 ---------- *)

Section Tight.
Context {typing_mode: Mode}.
Context (Hm: sefm typing_mode).
Context (G: ctx).
Context (e: renv).

Definition is_bl := mode_top_nm' typing_mode = mode_top_nm_subtype.
Definition is_cp := mode_top_nm' typing_mode = mode_top_nm_complement.
Definition has_mt := mode_mut_top' typing_mode = mode_mut_top_subtype.

Definition metsub TC1 TZ1 TR1 TC2 TZ2 TR2 := exists L,
  G⁏e ⊢ TZ2 <: TZ1 /\
  (forall x, x \notin L -> G § x / v_par ~ TZ2 ⁏e ⊢ open x TC2 <: open x TC1) /\
  (mode_has_sef typing_mode -> typ_indep_b 0 TC2 -> typ_indep_b 0 TC1) /\
  (forall x, x \notin L -> forall y, y <> x -> y \notin L ->
    (ctx_met G x TZ2 y TC2) ⁏e ⊢ open_met x y TR1 <: open_met x y TR2).

Inductive tsub : typ -> typ -> Prop :=
| ts_top T: tsub T typ_top
| ts_bot T: tsub typ_bot T
| ts_refl T: tsub T T
| ts_trans S T U: tsub S T -> tsub T U -> tsub S U
| ts_and11 T U: tsub (typ_and T U) T
| ts_and12 T U: tsub (typ_and T U) U
| ts_and2 S T U: tsub S T -> tsub S U -> tsub S (typ_and T U)
| ts_or11 T U: tsub T (typ_or T U)
| ts_or12 T U: tsub U (typ_or T U)
| ts_or2 S T U: tsub S T -> tsub U T -> tsub (typ_or S U) T
| ts_fld a T1 T2 U1 U2: tsub T1 T2 -> tsub U1 U2 ->
    tsub (typ_rcd (dec_fld a T2 U1)) (typ_rcd (dec_fld a T1 U2))
| ts_typ A S1 T1 S2 T2: (forall x, tsub (open x S2) (open x S1)) ->
    (forall x, tsub (open x T1) (open x T2)) ->
    tsub (typ_rcd (dec_typ A S1 T1)) (typ_rcd (dec_typ A S2 T2))
| ts_sel2 x A y S T: prec G x (typ_rcd (dec_typ A S T)) -> tsub (open y S) (typ_sel (avar_f x) A (avar_f y))
| ts_sel1 x A y S T: prec G x (typ_rcd (dec_typ A S T)) -> tsub (typ_sel (avar_f x) A (avar_f y)) (open y T)
| ts_met m TC1 TZ1 TR1 TC2 TZ2 TR2: metsub TC1 TZ1 TR1 TC2 TZ2 TR2 ->
    tsub (typ_rcd (dec_met m TC1 TZ1 TR1)) (typ_rcd (dec_met m TC2 TZ2 TR2))
| ts_tyq T1 T2: tyq_typ e T1 T2 -> tsub T1 T2
| ts_typ_and A S1 T1 S2 T2: tsub (typ_and (typ_rcd (dec_typ A S1 T1)) (typ_rcd (dec_typ A S2 T2)))
    (typ_rcd (dec_typ A (typ_or S1 S2) (typ_and T1 T2)))
| ts_dist T1 T2 T3: tsub (typ_and T1 (typ_or T2 T3)) (typ_or (typ_and T1 T2) (typ_and T1 T3))
| ts_nocap_bnd T: tsub typ_nocap (typ_bnd T)
| ts_nocap_typ A T1 T2: tsub typ_nocap (typ_rcd (dec_typ (typ_label_normal A) T1 T2))
| ts_nocap_fld a T1 T2: tsub typ_nocap (typ_rcd (dec_fld a T1 T2))
| ts_nocap_met a TC TZ TR: tsub typ_nocap (typ_rcd (dec_met a TC TZ TR))
| ts_bl T1 T2: is_bl -> tsub typ_top (typ_or typ_nocap (mutrcd T1 T2))
| ts_cp1: is_cp -> tsub typ_top (typ_or typ_nocap mutbot)
| ts_cp2: is_cp -> tsub (typ_and typ_nocap mutbot) typ_bot
| ts_mt: has_mt -> tsub typ_top (mutrcd typ_bot typ_top).

(* method chains *)
Inductive mchain : typ -> typ -> Prop :=
| mc_refl T: mchain T T
| mc_sub m TC1 TZ1 TR1 TC2 TZ2 TR2 T3: metsub TC1 TZ1 TR1 TC2 TZ2 TR2 ->
    mchain (typ_rcd (dec_met m TC2 TZ2 TR2)) T3 -> mchain (typ_rcd (dec_met m TC1 TZ1 TR1)) T3
| mc_tyq T1 T2 T3: tyq_typ e T1 T2 -> mchain T2 T3 -> mchain T1 T3.

Inductive nct : typ -> Prop :=
| nct_bnd T: nct (typ_bnd T)
| nct_typ A T1 T2: nct (typ_rcd (dec_typ (typ_label_normal A) T1 T2))
| nct_fld a T1 T2: nct (typ_rcd (dec_fld a T1 T2))
| nct_met a TC TZ TR: nct (typ_rcd (dec_met a TC TZ TR)).

Definition split_ok M := (is_bl /\ exists T1 T2, M = mutrcd T1 T2) \/ (is_cp /\ M = mutbot).

Inductive tcombo (I: list typ) : typ_label -> typ -> typ -> Prop :=
| tc_hyp L S T: List.In (typ_rcd (dec_typ L S T)) I -> tcombo I L S T
| tc_mt: has_mt -> tcombo I mutl typ_bot typ_top
| tc_join L S1 T1 S2 T2: tcombo I L S1 T1 -> tcombo I L S2 T2 ->
    tcombo I L (typ_or S1 S2) (typ_and T1 T2).

Inductive seq : list typ -> typ -> Prop :=
| sq_ax I Y T: List.In Y I -> tyq_typ e Y T -> seq I T
| sq_top I: seq I typ_top
| sq_bot I W: List.In typ_bot I -> seq I W
| sq_and_l I A B W: List.In (typ_and A B) I -> seq (A :: B :: I) W -> seq I W
| sq_or_l I A B W: List.In (typ_or A B) I -> seq (A :: I) W -> seq (B :: I) W -> seq I W
| sq_sel_l I x L p S U W: List.In (typ_sel (avar_f x) L (avar_f p)) I ->
    prec G x (typ_rcd (dec_typ L S U)) -> seq (open p U :: I) W -> seq I W
| sq_and_r I A B: seq I A -> seq I B -> seq I (typ_and A B)
| sq_or_r1 I A B: seq I A -> seq I (typ_or A B)
| sq_or_r2 I A B: seq I B -> seq I (typ_or A B)
| sq_sel_r I x L p S U: prec G x (typ_rcd (dec_typ L S U)) -> seq I (open p S) ->
    seq I (typ_sel (avar_f x) L (avar_f p))
| sq_typ I L S T S0 T0: tcombo I L S0 T0 -> (forall x, tsub (open x S) (open x S0)) ->
    (forall x, tsub (open x T0) (open x T)) -> seq I (typ_rcd (dec_typ L S T))
| sq_fld I a S T S0 T0: List.In (typ_rcd (dec_fld a S0 T0)) I -> tsub S S0 -> tsub T0 T ->
    seq I (typ_rcd (dec_fld a S T))
| sq_met I Y m TC TZ TR: List.In Y I -> mchain Y (typ_rcd (dec_met m TC TZ TR)) ->
    seq I (typ_rcd (dec_met m TC TZ TR))
| sq_nocap I W: List.In typ_nocap I -> nct W -> seq I W
| sq_cp I W: is_cp -> List.In typ_nocap I -> seq I mutbot -> seq I W
| sq_split I M W: split_ok M -> seq (typ_nocap :: I) W -> seq (M :: I) W -> seq I W.

Hint Constructors tsub mchain nct tcombo seq: core.

Definition incl_l (I I': list typ) := forall h, List.In h I -> List.In h I'.

Lemma incl_cons: forall I I' h, incl_l I I' -> incl_l (h :: I) (h :: I').
Proof. unfold incl_l; simpl; intros; intuition. Qed.
Lemma incl_cons_r: forall I I' h, incl_l I I' -> incl_l I (h :: I').
Proof. unfold incl_l; simpl; intros; intuition. Qed.
Lemma incl_refl: forall I, incl_l I I.
Proof. unfold incl_l; auto. Qed.
Hint Resolve incl_cons incl_cons_r incl_refl: core.

Lemma tcombo_weaken: forall I L S T, tcombo I L S T -> forall I', incl_l I I' -> tcombo I' L S T.
Proof. introv H; induction H; intros; eauto. Qed.


Ltac use_ih := match goal with IH: forall I2, incl_l _ I2 -> _ |- _ => apply IH end.

Lemma seq_weaken: forall I W, seq I W -> forall I', incl_l I I' -> seq I' W.
Proof.
  introv H; induction H; intros I' Hi;
  try solve [econstructor; eauto using tcombo_weaken].
  eapply sq_typ; [eapply tcombo_weaken; eauto| |]; eauto.
Qed.

Lemma seq_weaken1: forall I W h, seq I W -> seq (h :: I) W.
Proof. intros. eapply seq_weaken; eauto. Qed.

End Tight.
#[export] Hint Constructors mchain nct tcombo: core.
#[export] Hint Resolve incl_cons incl_cons_r incl_refl: core.
Lemma incl_cons_l: forall I I' h, incl_l (h :: I) I' -> incl_l I I'.
Proof. unfold incl_l; simpl; intros; auto. Qed.
Lemma incl_cons2_l: forall I I' h1 h2, incl_l (h1 :: h2 :: I) I' -> incl_l I I'.
Proof. unfold incl_l; simpl; intros; auto. Qed.

(* ---------- D4 ---------- *)

Section Closure.
Context {typing_mode: Mode}.
Context (Hm: sefm typing_mode).
Context (G: ctx).
Context (e: renv).
Context (HG: inert G).

Notation seq := (seq G e).
Notation tsub := (tsub G e).

Ltac lcomm :=
  first [ eapply sq_and_l; [eassumption|]; solve [eauto]
        | eapply sq_or_l; [eassumption| |]; solve [eauto]
        | eapply sq_sel_l; [eassumption|eassumption|]; solve [eauto]
        | apply sq_bot; assumption
        | eapply sq_cp; eassumption
        | eapply sq_split; [eassumption| |]; solve [eauto] ].

Ltac nct_kill := match goal with Hn: nct _ |- _ => solve [inverts Hn] end.

Lemma seq_bot: forall I W, seq I typ_bot -> seq I W.
Proof.
  introv H. remember typ_bot as X. induction H; subst; try discriminate; try lcomm; try nct_kill.
  all: try solve [eapply sq_cp; eauto].
  match goal with Hq: tyq_typ _ _ _ |- _ => apply tyq_sym in Hq; apply tyq_nulary_inv in Hq; [subst| constructor] end.
  apply sq_bot; auto.
Qed.

Lemma seq_and_inv: forall I A B, seq I (typ_and A B) -> seq I A /\ seq I B.
Proof.
  introv H. remember (typ_and A B) as X. induction H; subst; try discriminate; try nct_kill.
  all: try solve [split; eapply sq_cp; eauto].
  all: try solve [split; apply sq_bot; auto].
  all: try solve [match goal with H: typ_and _ _ = typ_and _ _ |- _ => inverts H; auto end].
  all: try solve [destruct IHseq as [? ?]; auto; split; eapply sq_and_l; eauto].
  all: try solve [destruct IHseq as [? ?]; auto; split; eapply sq_sel_l; eauto].
  all: try solve [destruct IHseq1 as [? ?]; auto; destruct IHseq2 as [? ?]; auto; split; eapply sq_or_l; eauto].
  all: try solve [destruct IHseq1 as [? ?]; auto; destruct IHseq2 as [? ?]; auto; split; eapply sq_split; eauto].
  match goal with Hq: tyq_typ _ _ _ |- _ => forwards (A'&B'&->&?&?): tyq_and_inv (tyq_sym Hq) end.
  split; eapply sq_and_l; eauto.
  - eapply sq_ax with (Y := A'); [simpl; auto| apply tyq_sym; auto].
  - eapply sq_ax with (Y := B'); [simpl; auto| apply tyq_sym; auto].
Qed.

Context (Hc: renv_corr G e).

Lemma mchain_snoc_tyq: forall T1 T2, mchain G e T1 T2 -> forall T3, tyq_typ e T2 T3 -> mchain G e T1 T3.
Proof. introv H; induction H; intros; eauto. Qed.

Lemma mchain_snoc_sub: forall T1 m TC1 TZ1 TR1, mchain G e T1 (typ_rcd (dec_met m TC1 TZ1 TR1)) ->
  forall TC2 TZ2 TR2, metsub G e TC1 TZ1 TR1 TC2 TZ2 TR2 -> mchain G e T1 (typ_rcd (dec_met m TC2 TZ2 TR2)).
Proof.
  introv H; remember (typ_rcd (dec_met m TC1 TZ1 TR1)) as X; revert m TC1 TZ1 TR1 HeqX.
  induction H; intros; subst; eauto.
Qed.

Lemma nct_tyq: forall T1 T2, nct T1 -> tyq_typ e T1 T2 -> nct T2.
Proof. introv H Hq; inverts H; inversion Hq; subst; tyq_kill; constructor. Qed.

Lemma tyq_rcd_typ_inv: forall L S U X, tyq_typ e (typ_rcd (dec_typ L S U)) X ->
  exists S' U', X = typ_rcd (dec_typ L S' U') /\ (forall y, tyq_typ e (open y S) (open y S')) /\
     (forall y, tyq_typ e (open y U) (open y U')).
Proof. introv H; inversion H; subst; tyq_kill; eauto 7. Qed.

Lemma tyq_rcd_fld_inv: forall a S U X, tyq_typ e (typ_rcd (dec_fld a S U)) X ->
  exists S' U', X = typ_rcd (dec_fld a S' U') /\ tyq_typ e S S' /\ tyq_typ e U U'.
Proof. introv H; inversion H; subst; tyq_kill; eauto 7. Qed.

Lemma seq_tyq: forall I T1, seq I T1 -> forall T2, tyq_typ e T1 T2 -> seq I T2.
Proof.
  introv H; induction H; intros T2 Hq.
  - eapply sq_ax; eauto. eapply tyq_trans; eauto.
  - apply tyq_nulary_inv in Hq; [subst; auto| constructor]. apply sq_top.
  - apply sq_bot; auto.
  - eapply sq_and_l; eauto.
  - eapply sq_or_l; eauto.
  - eapply sq_sel_l; eauto.
  - forwards (A'&B'&->&?&?): tyq_and_inv Hq. apply sq_and_r; eauto.
  - forwards (A'&B'&->&?&?): tyq_or_inv Hq. apply sq_or_r1; eauto.
  - forwards (A'&B'&->&?&?): tyq_or_inv Hq. apply sq_or_r2; eauto.
  - inversion Hq; subst; tyq_kill.
    + forwards (R&Tb&ls&?&?&?&[Hd|(?&Hd)]): prec_rcd Hm HG H; [inverts Hd|].
      match goal with Hv: @typing_equiv var _ _ _ _ |- _ => forwards (D'&Hp'&Hr'&Hq'): (alias_prec Hm HG Hc Hv H Hd) end.
      forwards (S'&U'&Heq&HS&HU): tyq_rcd_typ_inv Hq'. inverts Heq.
      eapply sq_sel_r; eauto.
    + eapply sq_sel_r; eauto.
  - forwards (S'&U'&->&HS&HU): tyq_rcd_typ_inv Hq.
    eapply sq_typ; eauto; intros z.
    + eapply ts_trans; [apply ts_tyq; apply tyq_sym; eauto| eauto].
    + eapply ts_trans; [eauto| apply ts_tyq; eauto].
  - forwards (S'&U'&->&HS&HU): tyq_rcd_fld_inv Hq.
    eapply sq_fld; eauto.
    + eapply ts_trans; [apply ts_tyq; apply tyq_sym; eauto| eauto].
    + eapply ts_trans; [eauto| apply ts_tyq; eauto].
  - forwards HX: mchain_snoc_tyq H0 Hq.
    inversion Hq; subst; tyq_kill. eapply sq_met; eauto.
  - eapply sq_nocap; eauto using nct_tyq.
  - eapply sq_cp; eauto.
  - eapply sq_split; eauto.
Qed.


Lemma seq_or_elim: forall I S1 S2 U, seq I (typ_or S1 S2) ->
  (forall I', incl_l I I' -> seq I' S1 -> seq I' U) ->
  (forall I', incl_l I I' -> seq I' S2 -> seq I' U) -> seq I U.
Proof.
  introv H. remember (typ_or S1 S2) as X. revert S1 S2 HeqX.
  induction H; intros S1 S2 HeqX F1 F2; subst; try discriminate; try nct_kill.
  - forwards (A'&B'&->&?&?): tyq_or_inv (tyq_sym H0).
    eapply sq_or_l; eauto.
    + apply F1; [auto|]. eapply sq_ax with (Y := A'); simpl; auto. apply tyq_sym; auto.
    + apply F2; [auto|]. eapply sq_ax with (Y := B'); simpl; auto. apply tyq_sym; auto.
  - apply sq_bot; auto.
  - eapply sq_and_l; eauto. eapply IHseq; eauto; intros I2 Hi2 HS;
    [apply F1|apply F2]; eauto using incl_cons2_l.
  - eapply sq_or_l; eauto; [eapply IHseq1|eapply IHseq2]; eauto; intros I2 Hi2 HS;
    [apply F1|apply F2|apply F1|apply F2]; eauto using incl_cons_l.
  - eapply sq_sel_l; eauto. eapply IHseq; eauto; intros I2 Hi2 HS;
    [apply F1|apply F2]; eauto using incl_cons_l.
  - inverts HeqX. apply F1; auto.
  - inverts HeqX. apply F2; auto.
  - eapply sq_cp; eauto.
  - eapply sq_split; eauto; [eapply IHseq1|eapply IHseq2]; eauto; intros I2 Hi2 HS;
    [apply F1|apply F2|apply F1|apply F2]; eauto using incl_cons_l.
Qed.

Lemma seq_nocap: forall I W, seq I typ_nocap -> nct W -> seq I W.
Proof.
  introv H. remember typ_nocap as X. revert HeqX.
  induction H; intros HeqX Hn; subst; try discriminate; try nct_kill.
  - apply tyq_sym in H0; apply tyq_nulary_inv in H0; [subst|constructor]. eapply sq_nocap; eauto.
  - apply sq_bot; auto.
  - eapply sq_and_l; eauto.
  - eapply sq_or_l; eauto.
  - eapply sq_sel_l; eauto.
  - eapply sq_cp; eauto.
  - eapply sq_split; eauto.
Qed.

Lemma seq_nocap_cp: forall I W, is_cp -> seq I typ_nocap -> seq I mutbot -> seq I W.
Proof.
  introv Hcp H. remember typ_nocap as X. revert HeqX.
  induction H; intros HeqX Hmb; subst; try discriminate; try nct_kill.
  - apply tyq_sym in H0; apply tyq_nulary_inv in H0; [subst|constructor]. eapply sq_cp; eauto.
  - apply sq_bot; auto.
  - eapply sq_and_l; eauto. apply IHseq; auto. apply seq_weaken1; apply seq_weaken1; auto.
  - eapply sq_or_l; eauto; [apply IHseq1|apply IHseq2]; auto; apply seq_weaken1; auto.
  - eapply sq_sel_l; eauto. apply IHseq; auto. apply seq_weaken1; auto.
  - eapply sq_cp; eauto.
  - eapply sq_split; eauto; [apply IHseq1|apply IHseq2]; auto; apply seq_weaken1; auto.
Qed.

Lemma seq_sel1: forall I x L p S U, seq I (typ_sel (avar_f x) L (avar_f p)) ->
  prec G x (typ_rcd (dec_typ L S U)) -> seq I (open p U).
Proof.
  introv H. remember (typ_sel (avar_f x) L (avar_f p)) as X. revert x L p S U HeqX.
  induction H; intros x0 L0 p0 Sx Ux HeqX Hp; subst; try discriminate; try nct_kill.
  - inversion H0; subst; tyq_kill.
    + forwards (R&Tb&ls&?&?&?&[Hd|(?&Hd)]): prec_rcd Hm HG Hp; [inverts Hd|].
      match goal with Hv: @typing_equiv var _ _ _ _ |- _ => forwards (D'&Hp'&Hr'&Hq'): (alias_prec Hm HG Hc (tyq_var_sym Hv) Hp Hd) end.
      forwards (S'&U'&Heq&HS&HU): tyq_rcd_typ_inv Hq'. inverts Heq.
      eapply sq_sel_l; eauto. eapply sq_ax with (Y := open p0 U'); simpl; auto. apply tyq_sym; auto.
    + eapply sq_sel_l; eauto. eapply sq_ax with (Y := open p0 Ux); simpl; eauto. apply tyq_refl.
  - apply sq_bot; auto.
  - eapply sq_and_l; eauto.
  - eapply sq_or_l; eauto.
  - eapply sq_sel_l; eauto.
  - inverts HeqX. forwards (->&->): prec_typ_uniq Hm HG H Hp.
    forwards [->| ->]: prec_typ_lower Hm HG H; auto. apply seq_bot; auto.
  - eapply sq_cp; eauto.
  - eapply sq_split; eauto.
Qed.

Ltac Lcases := first
  [ apply sq_bot; assumption
  | eapply sq_and_l; [eassumption|]; solve [eauto]
  | eapply sq_or_l; [eassumption| |]; solve [eauto]
  | eapply sq_sel_l; [eassumption|eassumption|]; solve [eauto]
  | eapply sq_cp; eassumption
  | eapply sq_split; [eassumption| |]; solve [eauto] ].

Lemma seq_fld_sub: forall I a T1 T2 U1 U2, seq I (typ_rcd (dec_fld a T2 U1)) ->
  tsub T1 T2 -> tsub U1 U2 -> seq I (typ_rcd (dec_fld a T1 U2)).
Proof.
  introv H. remember (typ_rcd (dec_fld a T2 U1)) as X. revert T2 U1 HeqX.
  induction H; intros T2' U1' HeqX H1' H2'; subst; try discriminate; try Lcases.
  - forwards (S'&U'&Heq&HS&HU): tyq_rcd_fld_inv (tyq_sym H0). subst.
    eapply sq_fld; eauto.
    + eapply ts_trans; [eauto| apply ts_tyq; eauto].
    + eapply ts_trans; [apply ts_tyq; apply tyq_sym; eauto| eauto].
  - inverts HeqX. eapply sq_fld; eauto using ts_trans.
  - eapply sq_nocap; eauto.
Qed.

Lemma seq_typ_sub: forall I L S1 T1 S2 T2, seq I (typ_rcd (dec_typ L S1 T1)) ->
  (forall x, tsub (open x S2) (open x S1)) -> (forall x, tsub (open x T1) (open x T2)) ->
  seq I (typ_rcd (dec_typ L S2 T2)).
Proof.
  introv H. remember (typ_rcd (dec_typ L S1 T1)) as X. revert S1 T1 HeqX.
  induction H; intros S1' T1' HeqX H1' H2'; subst; try discriminate; try Lcases.
  - forwards (S'&U'&Heq&HS&HU): tyq_rcd_typ_inv (tyq_sym H0). subst.
    eapply sq_typ; [apply tc_hyp; eauto| |]; intros z.
    + eapply ts_trans; [eauto| apply ts_tyq; eauto].
    + eapply ts_trans; [apply ts_tyq; apply tyq_sym; eauto| eauto].
  - inverts HeqX. eapply sq_typ; eauto using ts_trans.
  - inverts H0; eapply sq_nocap; eauto.
Qed.

Lemma seq_met_sub: forall I m TC1 TZ1 TR1 TC2 TZ2 TR2, seq I (typ_rcd (dec_met m TC1 TZ1 TR1)) ->
  metsub G e TC1 TZ1 TR1 TC2 TZ2 TR2 -> seq I (typ_rcd (dec_met m TC2 TZ2 TR2)).
Proof.
  introv H. remember (typ_rcd (dec_met m TC1 TZ1 TR1)) as X. revert TC1 TZ1 TR1 HeqX.
  induction H; intros TC1' TZ1' TR1' HeqX Hms; subst; try discriminate; try Lcases.
  - eapply sq_met; [eassumption| eapply mc_tyq; [eassumption| eapply mc_sub; [eassumption| apply mc_refl]]].
  - inverts HeqX. eapply sq_met; eauto. eapply mchain_snoc_sub; eauto.
  - eapply sq_nocap; eauto.
Qed.

Lemma combine_inner: forall I L S2 T2, seq I (typ_rcd (dec_typ L S2 T2)) ->
  forall S1 T1 S01 T01, tcombo I L S01 T01 ->
  (forall x, tsub (open x S1) (open x S01)) -> (forall x, tsub (open x T01) (open x T1)) ->
  seq I (typ_rcd (dec_typ L (typ_or S1 S2) (typ_and T1 T2))).
Proof.
  introv H. remember (typ_rcd (dec_typ L S2 T2)) as X. revert S2 T2 HeqX.
  induction H; intros S2' T2' HeqX S1 T1 S01 T01 Hcb HS1 HT1; subst; try discriminate.
  - forwards (S'&U'&Heq&HS&HU): tyq_rcd_typ_inv (tyq_sym H0). subst.
    eapply sq_typ. eapply tc_join. exact Hcb. apply tc_hyp; eauto.
    + intros z; simpl. apply ts_or2.
      * eapply ts_trans; [apply HS1| apply ts_or11].
      * eapply ts_trans; [apply ts_tyq; eauto| apply ts_or12].
    + intros z; simpl. apply ts_and2.
      * eapply ts_trans; [apply ts_and11| apply HT1].
      * eapply ts_trans; [apply ts_and12| apply ts_tyq; apply tyq_sym; eauto].
  - apply sq_bot; auto.
  - eapply sq_and_l; eauto. eapply IHseq; eauto. eapply tcombo_weaken; eauto.
  - eapply sq_or_l; eauto; [eapply IHseq1|eapply IHseq2]; eauto; eapply tcombo_weaken; eauto.
  - eapply sq_sel_l; eauto. eapply IHseq; eauto. eapply tcombo_weaken; eauto.
  - inverts HeqX. eapply sq_typ. eapply tc_join; [exact Hcb| exact H].
    + intros z; simpl. apply ts_or2.
      * eapply ts_trans; [apply HS1| apply ts_or11].
      * eapply ts_trans; [apply H0| apply ts_or12].
    + intros z; simpl. apply ts_and2.
      * eapply ts_trans; [apply ts_and11| apply HT1].
      * eapply ts_trans; [apply ts_and12| apply H1].
  - inverts H0. eapply sq_nocap; eauto.
  - eapply sq_cp; eauto.
  - eapply sq_split; eauto; [eapply IHseq1|eapply IHseq2]; eauto; eapply tcombo_weaken; eauto.
Qed.

Lemma seq_typ_combine: forall I L S1 T1 S2 T2, seq I (typ_rcd (dec_typ L S1 T1)) ->
  seq I (typ_rcd (dec_typ L S2 T2)) -> seq I (typ_rcd (dec_typ L (typ_or S1 S2) (typ_and T1 T2))).
Proof.
  introv H. remember (typ_rcd (dec_typ L S1 T1)) as X. revert S1 T1 HeqX.
  induction H; intros S1' T1' HeqX H2; subst; try discriminate.
  - forwards (S'&U'&Heq&HS&HU): tyq_rcd_typ_inv (tyq_sym H0). subst.
    eapply (combine_inner H2) with (S01 := S') (T01 := U');
      [apply tc_hyp; exact H| intros z; apply ts_tyq; apply HS | intros z; apply ts_tyq; apply tyq_sym; apply HU].
  - apply sq_bot; auto.
  - eapply sq_and_l; eauto. eapply IHseq; eauto. apply seq_weaken1; apply seq_weaken1; auto.
  - eapply sq_or_l; eauto; [eapply IHseq1|eapply IHseq2]; eauto; apply seq_weaken1; auto.
  - eapply sq_sel_l; eauto. eapply IHseq; eauto. apply seq_weaken1; auto.
  - inverts HeqX. eapply combine_inner; eauto.
  - inverts H0. eapply sq_nocap; eauto.
  - eapply sq_cp; eauto.
  - eapply sq_split; eauto; [eapply IHseq1|eapply IHseq2]; eauto; apply seq_weaken1; auto.
Qed.

Lemma seq_dist: forall I T1 T2 T3, seq I (typ_and T1 (typ_or T2 T3)) ->
  seq I (typ_or (typ_and T1 T2) (typ_and T1 T3)).
Proof.
  introv H. apply seq_and_inv in H. destruct H as [H1 H2].
  eapply seq_or_elim; eauto; intros I' Hi HS.
  - apply sq_or_r1. apply sq_and_r; auto. eapply seq_weaken; eauto.
  - apply sq_or_r2. apply sq_and_r; auto. eapply seq_weaken; eauto.
Qed.

Theorem seq_tsub: forall S T, tsub S T -> forall I, seq I S -> seq I T.
Proof.
  introv H; induction H; intros I HS.
  - apply sq_top.
  - apply seq_bot; auto.
  - auto.
  - auto.
  - apply seq_and_inv in HS; tauto.
  - apply seq_and_inv in HS; tauto.
  - apply sq_and_r; auto.
  - apply sq_or_r1; auto.
  - apply sq_or_r2; auto.
  - eapply seq_or_elim; eauto.
  - eapply seq_fld_sub; eauto.
  - eapply seq_typ_sub; eauto.
  - eapply sq_sel_r; eauto.
  - eapply seq_sel1; eauto.
  - eapply seq_met_sub; eauto.
  - eapply seq_tyq; eauto.
  - apply seq_and_inv in HS. destruct HS. apply seq_typ_combine; auto.
  - apply seq_dist; auto.
  - eapply seq_nocap; eauto.
  - eapply seq_nocap; eauto.
  - eapply seq_nocap; eauto.
  - eapply seq_nocap; eauto.
  - eapply sq_split with (M := mutrcd T1 T2).
    + left; split; eauto.
    + apply sq_or_r1. eapply sq_ax with (Y := typ_nocap); simpl; auto. apply tyq_refl.
    + apply sq_or_r2. eapply sq_ax with (Y := mutrcd T1 T2); simpl; auto. apply tyq_refl.
  - eapply sq_split with (M := mutbot).
    + right; split; eauto.
    + apply sq_or_r1. eapply sq_ax with (Y := typ_nocap); simpl; auto. apply tyq_refl.
    + apply sq_or_r2. eapply sq_ax with (Y := mutbot); simpl; auto. apply tyq_refl.
  - apply seq_and_inv in HS. destruct HS. eapply seq_nocap_cp; eauto.
  - eapply sq_typ. apply tc_mt; auto.
    + intros; simpl; apply ts_refl.
    + intros; simpl; apply ts_refl.
Qed.
End Closure.

(* ---------- D5 ---------- *)

Section Phi.
Context {typing_mode: Mode}.
Context (Hm: sefm typing_mode).
Context (G: ctx).
Context (e: renv).
Context (HG: inert G).
Context (Hc: renv_corr G e).

Inductive phi (x: var) : typ -> Prop :=
| phi_seq I T: gens x I -> seq G e I T -> phi x T
with gens (x: var) : list typ -> Prop :=
| gens_nil: gens x nil
| gens_prec I T: prec G x T -> gens x I -> gens x (T :: I)
| gens_rec I T: phi x (open x T) -> typ_indep_b 0 T -> G⁏e ⊢ open x T ∶icp open x T ->
    gens x I -> gens x (typ_bnd T :: I).

Definition gen x h := prec G x h \/ exists T, h = typ_bnd T /\ phi x (open x T) /\ typ_indep_b 0 T /\
  G⁏e ⊢ open x T ∶icp open x T.

Definition hyps (P: typ -> Prop) x I := forall h, List.In h I -> gen x h \/ P h.

Lemma gens_hyps: forall x I, gens x I -> forall P, hyps P x I.
Proof.
  introv H; induction H; intros P h Hin; simpl in Hin; try contradiction.
  - destruct Hin as [<-|Hin]; [left; left; auto| apply IHgens; auto].
  - destruct Hin as [<-|Hin]; [left; right; eauto 6| apply IHgens; auto].
Qed.

Lemma hyps_cons: forall (P: typ -> Prop) x I h, hyps P x I -> P h -> hyps P x (h :: I).
Proof. unfold hyps; simpl; introv H Hp Hin; destruct Hin as [<-|]; auto. Qed.

Lemma rec_comp_shape: forall R ls, record_typ R ls -> forall X, comp R X ->
  (exists D, X = typ_rcd D) \/ (exists ls', record_typ X ls').
Proof.
  introv Hr H; revert Hr; induction H; intros Hr; eauto.
  - destruct (IHcomp Hr) as [(D&Hd)|(ls'&Hr')]; [inversion Hd|]. inverts Hr'; eauto.
  - destruct (IHcomp Hr) as [(D&Hd)|(ls'&Hr')]; [inversion Hd|]. inverts Hr'; eauto.
Qed.

Lemma record_shape: forall R ls, record_typ R ls -> (exists D, R = typ_rcd D) \/ (exists A B, R = typ_and A B).
Proof. introv H; inverts H; eauto. Qed.

Lemma prec_shape: forall x T, prec G x T ->
  (exists A B, T = typ_and A B) \/ (exists R, T = typ_bnd R /\ prec G x (open x R)) \/ (exists D, T = typ_rcd D).
Proof.
  introv H. forwards (R&Tb&ls&Hb&Hr&Hi&[Hcp|Hcp]): prec_char Hm HG H.
  - apply objref_comp in Hcp. destruct Hcp as [->|[->|Hcp]].
    + left; eauto.
    + right; left. eexists; split; eauto. eapply prec_rec. eapply prec_and1. apply prec_bind; eauto.
    + apply comp_rcd_inv in Hcp; subst; eauto.
  - forwards Hrec: record_typ_open Hr 0 x.
    forwards [(D&->)|(ls'&Hr')]: rec_comp_shape Hrec Hcp; eauto.
    forwards [(D&->)|(A&B&->)]: record_shape Hr'; eauto.
Qed.

Lemma phi_tsub: forall x S T, phi x S -> tsub G e S T -> phi x T.
Proof. introv H Hs; inverts H. eapply phi_seq; eauto. eapply seq_tsub; eauto. Qed.

Lemma phi_prec: forall x T, prec G x T -> phi x T.
Proof.
  intros. eapply phi_seq. apply gens_prec; eauto. apply gens_nil.
  eapply sq_ax with (Y := T); simpl; auto. apply tyq_refl.
Qed.

Definition noM h := exists T1 T2, h = mutrcd T1 T2.
Definition isNocap h := h = typ_nocap.
Definition lowP h := (is_bl /\ h = typ_nocap) \/ (is_cp /\ h = mutbot).

Ltac gen_kill := match goal with
  | Hh: hyps _ ?x ?I, Hin: List.In ?h ?I |- _ =>
    let Hg := fresh in destruct (Hh _ Hin) as [[Hg|(?&?&?)]|Hg]; try discriminate;
    try (apply prec_shape in Hg; destruct Hg as [(?&?&?)|[(?&?&?)|(?&?)]]; discriminate);
    try (destruct Hg as (?&?&?); discriminate);
    try (destruct Hg as [(_&?)|(_&?)]; discriminate);
    try (unfold isNocap in Hg; discriminate);
    try (subst; discriminate)
  end.

Lemma hyps_cons_gen: forall (P: typ -> Prop) x I h, hyps P x I -> gen x h -> hyps P x (h :: I).
Proof. unfold hyps; simpl; introv H Hp Hin; destruct Hin as [<-|]; auto. Qed.

Lemma hyps_and: forall (P: typ -> Prop) x I A B, hyps P x I -> List.In (typ_and A B) I ->
  (forall T1 T2, P (typ_and T1 T2) -> False) -> hyps P x (A :: B :: I).
Proof.
  introv Hh Hin HP. destruct (Hh _ Hin) as [[Hg|(T'&Heq&_)]|Hp]; try discriminate.
  - apply hyps_cons_gen; [apply hyps_cons_gen|]; auto; left; eauto using prec.
  - false; eauto.
Qed.

Lemma hyps_rec_elim: forall I T, seq G e I (typ_bnd T) -> forall x, hyps noM x I -> phi x (open x T).
Proof.
  introv H. remember (typ_bnd T) as X. revert T HeqX.
  induction H; intros Tz HeqX x0 Hh; subst; try discriminate.
  all: try solve [gen_kill].
  - inversion H0; subst; tyq_kill.
    destruct (Hh _ H) as [[Hg|(T'&Heq&Hp&_)]|(?&?&?)]; try discriminate.
    + apply prec_shape in Hg; destruct Hg as [(?&?&?)|[(R&Heq&Hp)|(?&?)]]; try discriminate.
      inverts Heq. eapply phi_tsub. apply phi_prec; eauto. apply ts_tyq; use_tyq_hyp.
    + inverts Heq. eapply phi_tsub; eauto. apply ts_tyq; use_tyq_hyp.
  - apply IHseq; auto. apply hyps_and; auto. intros ? ? (?&?&?); discriminate.
  - apply IHseq2; auto. apply hyps_cons; auto.
    destruct H as [(_&T1&T2&->)|(_&->)]; unfold noM; eauto.
Qed.

Lemma tcombo_normal: forall I L S0 T0, tcombo I L S0 T0 -> forall A x, L = typ_label_normal A ->
  hyps noM x I -> exists Sp Up, prec G x (typ_rcd (dec_typ L Sp Up)) /\
  (forall z, tsub G e (open z S0) (open z Sp)) /\ (forall z, tsub G e (open z Up) (open z T0)).
Proof.
  introv H; induction H; introv HL Hh; subst.
  - destruct (Hh _ H) as [[Hg|(T'&Heq&_)]|(?&?&Heq)]; try discriminate.
    exists S T; splits; eauto using ts_refl.
  - discriminate.
  - forwards (Sp1&Up1&Hp1&HS1&HU1): IHtcombo1; eauto.
    forwards (Sp2&Up2&Hp2&HS2&HU2): IHtcombo2; eauto.
    forwards (->&->): prec_typ_uniq Hm HG Hp1 Hp2.
    exists Sp2 Up2; splits; auto; intros z; simpl.
    + apply ts_or2; auto.
    + apply ts_and2; auto.
Qed.

Lemma hyps_sel_normal: forall I T, seq G e I T -> forall A S U x, T = typ_rcd (dec_typ (typ_label_normal A) S U) ->
  hyps noM x I -> exists Sp Up, prec G x (typ_rcd (dec_typ (typ_label_normal A) Sp Up)) /\
  (forall z, tsub G e (open z S) (open z Sp)) /\ (forall z, tsub G e (open z Up) (open z U)).
Proof.
  introv H; induction H; introv HeqX Hh; subst; try discriminate.
  all: try solve [gen_kill].
  - forwards (S'&U'&Heq&HS&HU): tyq_rcd_typ_inv (tyq_sym H0). subst.
    destruct (Hh _ H) as [[Hg|(T'&Heq&_)]|(?&?&Heq)]; try discriminate.
    exists S' U'; splits; auto; intros z; apply ts_tyq; [apply HS| apply tyq_sym; apply HU].
  - eapply IHseq; eauto. apply hyps_and; auto. intros ? ? (?&?&?); discriminate.
  - inverts HeqX. forwards (Sp&Up&Hp&HS&HU): tcombo_normal H; eauto.
    exists Sp Up; splits; auto; intros z; eapply ts_trans; eauto.
  - eapply IHseq2; eauto. apply hyps_cons; auto.
    destruct H as [(_&T1&T2&->)|(_&->)]; unfold noM; eauto.
Qed.


Lemma bl_cp_excl: is_bl -> is_cp -> False.
Proof. unfold is_bl, is_cp; intros H1 H2; rewrite H1 in H2; discriminate. Qed.

Lemma tcombo_mut_up: forall I L S0 T0, tcombo I L S0 T0 -> L = mutl -> forall x R Tb,
  hyps isNocap x I -> ctx_binds x (typ_and (typ_bnd R) (mutrcd typ_bot Tb)) G ->
  forall z, tsub G e (open z Tb) (open z T0).
Proof.
  introv H; induction H; introv HL Hh Hb; subst; intros z.
  - destruct (Hh _ H) as [[Hg|(T'&Heq&_)]|Heq]; try discriminate; try (unfold isNocap in Heq; discriminate).
    forwards (R1&Tb1&ls&Hb1&?&?&[Hd|(_&Hd)]): prec_rcd Hm HG Hg; [|inverts Hd].
    inverts Hd. forwards Heq: binds_fun Hb Hb1. inverts Heq. apply ts_refl.
  - simpl; apply ts_top.
  - simpl; apply ts_and2; eauto.
Qed.

Lemma tcombo_mut_low: forall I L S0 T0, tcombo I L S0 T0 -> L = mutl -> forall x,
  hyps lowP x I -> forall z, tsub G e (open z S0) typ_bot.
Proof.
  introv H; induction H; introv HL Hh; subst; intros z.
  - destruct (Hh _ H) as [[Hg|(T'&Heq&_)]|[(_&Heq)|(_&Heq)]]; try discriminate.
    + forwards (R1&Tb1&ls&Hb1&?&?&[Hd|(_&Hd)]): prec_rcd Hm HG Hg; [|inverts Hd].
      inverts Hd. simpl; apply ts_refl.
    + inverts Heq. simpl; apply ts_refl.
  - simpl; apply ts_refl.
  - simpl; apply ts_or2; eauto.
Qed.

Lemma hyps_sel_mut_up: forall I T, seq G e I T -> forall S U x R Tb, T = mutrcd S U ->
  hyps isNocap x I -> ctx_binds x (typ_and (typ_bnd R) (mutrcd typ_bot Tb)) G ->
  forall z, tsub G e (open z Tb) (open z U).
Proof.
  introv H; induction H; introv HeqX Hh Hb; subst; try discriminate; intros z.
  all: try solve [gen_kill].
  - forwards (S'&U'&Heq&HS&HU): tyq_rcd_typ_inv (tyq_sym H0). subst.
    destruct (Hh _ H) as [[Hg|(T'&Heq&_)]|Heq]; try discriminate; try (unfold isNocap in Heq; discriminate).
    forwards (R1&Tb1&ls&Hb1&?&?&[Hd|(_&Hd)]): prec_rcd Hm HG Hg; [|inverts Hd].
    inverts Hd. forwards Heq: binds_fun Hb Hb1. inverts Heq.
    apply ts_tyq; apply tyq_sym; apply HU.
  - eapply IHseq with (x := x); eauto. apply hyps_and; auto. intros ? ? Hx; discriminate.
  - inverts HeqX. eapply ts_trans; [eapply tcombo_mut_up; eauto| eauto].
  - inverts H0.
  - forwards Hb': IHseq; eauto. eapply ts_trans; [apply Hb'| simpl; apply ts_bot].
  - eapply IHseq1 with (x := x); eauto. apply hyps_cons; auto. reflexivity.
Qed.

Lemma hyps_sel_mut_low: forall I T, seq G e I T -> forall S U x, T = mutrcd S U ->
  hyps lowP x I -> forall z, tsub G e (open z S) typ_bot.
Proof.
  introv H; induction H; introv HeqX Hh; subst; try discriminate; intros z.
  all: try solve [gen_kill].
  - forwards (S'&U'&Heq&HS&HU): tyq_rcd_typ_inv (tyq_sym H0). subst.
    destruct (Hh _ H) as [[Hg|(T'&Heq&_)]|[(_&Heq)|(_&Heq)]]; try discriminate.
    + forwards (R1&Tb1&ls&Hb1&?&?&[Hd|(_&Hd)]): prec_rcd Hm HG Hg; [|inverts Hd].
      inverts Hd. eapply ts_trans; [apply ts_tyq; apply HS| simpl; apply ts_refl].
    + inverts Heq. eapply ts_trans; [apply ts_tyq; apply HS| simpl; apply ts_refl].
  - eapply IHseq with (x := x); eauto. apply hyps_and; auto. intros ? ? [(_&Hx)|(_&Hx)]; discriminate.
  - inverts HeqX. eapply ts_trans; [eauto| eapply tcombo_mut_low; eauto].
  - inverts H0.
  - destruct (Hh _ H0) as [[Hg|(T'&Heq&_)]|[(Hbl&_)|(_&Heq)]]; try discriminate.
    + apply prec_shape in Hg; destruct Hg as [(?&?&?)|[(?&?&?)|(?&?)]]; discriminate.
    + false; eapply bl_cp_excl; eauto.
  - destruct H as [(Hbl&T1&T2&->)|(Hcp&->)].
    + eapply IHseq1 with (x := x); eauto. apply hyps_cons; auto. left; auto.
    + eapply IHseq2 with (x := x); eauto. apply hyps_cons; auto. right; auto.
Qed.

Lemma phi_sel_premise: forall x T0 L S U, ctx_binds x T0 G -> phi x (typ_rcd (dec_typ L S U)) ->
  forall p, tsub G e (open p S) (typ_sel (avar_f x) L (avar_f p)) /\
            tsub G e (typ_sel (avar_f x) L (avar_f p)) (open p U).
Proof.
  introv Hb Hp. inverts Hp as Hgs Hsq. intros p. destruct L as [A|c].
  - forwards (Sp&Up&Hpr&HS&HU): (hyps_sel_normal (x:=x) Hsq eq_refl (gens_hyps Hgs noM)).
    split.
    + eapply ts_trans; [apply HS| eapply ts_sel2; eauto].
    + eapply ts_trans; [eapply ts_sel1; eauto| apply HU].
  - destruct c. forwards (R&Tb&ls&->&?&?): inert_binds Hm HG Hb.
    assert (Hpm: prec G x (mutrcd typ_bot Tb)) by (eapply prec_and2; apply prec_bind; eauto).
    split.
    + eapply ts_trans; [eapply (hyps_sel_mut_low (x:=x) Hsq eq_refl (gens_hyps Hgs lowP))| apply ts_bot].
    + eapply ts_trans; [eapply ts_sel1; eauto| eapply (hyps_sel_mut_up (x:=x) Hsq eq_refl (gens_hyps Hgs isNocap)); eauto].
Qed.

Lemma gens_app: forall x I1, gens x I1 -> forall I2, gens x I2 -> gens x (I1 ++ I2).
Proof. introv H; induction H; intros; simpl; [auto| apply gens_prec; auto| apply gens_rec; auto]. Qed.

Lemma phi_and: forall x T1 T2, phi x T1 -> phi x T2 -> phi x (typ_and T1 T2).
Proof.
  introv H1 H2; inverts H1 as Hg1 Hs1; inverts H2 as Hg2 Hs2.
  eapply phi_seq. apply (gens_app Hg1 Hg2).
  apply sq_and_r; eapply seq_weaken; eauto; intros h Hh; apply List.in_or_app; auto.
Qed.

Lemma phi_mut_top: forall x T0, ctx_binds x T0 G -> phi x (mutrcd typ_bot typ_top).
Proof.
  introv Hb. forwards (R&Tb&ls&->&?&?): inert_binds Hm HG Hb.
  eapply phi_seq. eapply gens_prec. eapply prec_and2; apply prec_bind; eauto. apply gens_nil.
  eapply sq_typ. apply tc_hyp. simpl; left; reflexivity.
  - intros; simpl; apply ts_refl.
  - intros; simpl; apply ts_top.
Qed.
End Phi.

Scheme tv_mut := Induction for ty_var Sort Prop
with st_mut := Induction for subtyp Sort Prop
with ti_mut := Induction for ty_incap Sort Prop.
Combined Scheme tv_st_ti_mut from tv_mut, st_mut, ti_mut.

Section G2T.
Context {typing_mode: Mode}.
Context (Hm: sefm typing_mode).
Context (G: ctx).
Context (e: renv).
Context (HG: inert G).
Context (Hc: renv_corr G e).

Lemma gen_to_tight:
 (forall G0 Go e0 x T, ty_var typing_mode G0 Go e0 x T -> G0 = G -> e0 = e ->
    (exists T0, ctx_binds x T0 G) /\ phi G e x T) /\
 (forall G0 Go e0 S T, subtyp typing_mode G0 Go e0 S T -> G0 = G -> e0 = e -> tsub G e S T) /\
 (forall G0 Go e0 S T, ty_incap typing_mode G0 Go e0 S T -> True).
Proof.
  apply tv_st_ti_mut; intros; subst; auto.
  all: try solve [apply ts_top]; try solve [apply ts_bot]; try solve [apply ts_refl];
    try solve [eapply ts_trans; eauto]; try solve [apply ts_and11]; try solve [apply ts_and12];
    try solve [apply ts_and2; auto]; try solve [apply ts_or11]; try solve [apply ts_or12];
    try solve [apply ts_or2; auto]; try solve [apply ts_fld; auto]; try solve [apply ts_typ; auto];
    try solve [apply ts_tyq; auto]; try solve [apply ts_typ_and]; try solve [apply ts_dist];
    try solve [apply ts_nocap_bnd]; try solve [apply ts_nocap_typ]; try solve [apply ts_nocap_fld];
    try solve [apply ts_nocap_met]; try solve [apply ts_bl; auto]; try solve [apply ts_cp1; auto];
    try solve [apply ts_cp2; auto]; try solve [apply ts_mt; auto].
  - split; eauto. apply phi_prec; auto. apply prec_bind; auto.
  - destruct H as [[T0 Hb] Hp]; auto. split; eauto.
    eapply phi_seq. eapply gens_rec; eauto. apply o0. apply (sefm_hasincap Hm). apply gens_nil.
    eapply sq_ax with (Y := typ_bnd T); simpl; auto. apply tyq_refl.
  - destruct H as [[T0 Hb] Hp]; auto. split; eauto.
    inverts Hp as Hgs Hsq. eapply hyps_rec_elim; eauto. apply gens_hyps; auto.
  - destruct H as [[T0 Hb] Hp1]; auto. destruct H0 as [_ Hp2]; auto. split; eauto. apply phi_and; auto.
  - destruct H as [[T0 Hb] Hp1]; auto. split; eauto. eapply phi_tsub; eauto.
  - destruct H as [[T0 Hb] Hp1]; auto. split; eauto. eapply phi_mut_top; eauto.
  - destruct H as [[T0 Hb] Hp]; auto. destruct (phi_sel_premise Hm HG Hb Hp y); auto.
  - destruct H as [[T0 Hb] Hp]; auto. destruct (phi_sel_premise Hm HG Hb Hp y); auto.
  - rewrite (sefm_fun Hm) in *; discriminate.
  - apply ts_met. exists L; splits; auto.
  - rewrite (sefm_fun Hm) in *; discriminate.
Qed.
End G2T.

(* ---------- D6 ---------- *)

Inductive bm (V: var -> typ_label -> var -> Prop) : typ -> Prop :=
| bm_top: bm V typ_top
| bm_nocap: bm V typ_nocap
| bm_typ A S U: bm V (typ_rcd (dec_typ (typ_label_normal A) S U))
| bm_fld a S U: bm V (typ_rcd (dec_fld a S U))
| bm_met m S U W: bm V (typ_rcd (dec_met m S U W))
| bm_bnd T: bm V (typ_bnd T)
| bm_fun S T: bm V (typ_fun S T)
| bm_and A B: bm V A -> bm V B -> bm V (typ_and A B)
| bm_or1 A B: bm V A -> bm V (typ_or A B)
| bm_or2 A B: bm V B -> bm V (typ_or A B)
| bm_sel x L y: V x L y -> bm V (typ_sel (avar_f x) L (avar_f y))
| bm_mut S U: (forall p, bm V (open p U)) -> bm V (mutrcd S U).
#[export] Hint Constructors bm: core.

Lemma bm_mono: forall (V W: var -> typ_label -> var -> Prop), (forall x L y, V x L y -> W x L y) ->
  forall T, bm V T -> bm W T.
Proof. introv HVW H; induction H; eauto. Qed.

Section Model.
Context {typing_mode: Mode}.
Context (Hm: sefm typing_mode).
Context (G: ctx).
Context (e: renv).
Context (HG: inert G).
Context (Hc: renv_corr G e).

Definition is_normal (L: typ_label) := exists A, L = typ_label_normal A.

Definition Fm (V: var -> typ_label -> var -> Prop) x L y := exists x' S U,
  (x' = x \/ (is_normal L /\ tyq_var e x x')) /\ prec G x' (typ_rcd (dec_typ L S U)) /\ bm V (open y U).

Definition Vs x L y := forall W: var -> typ_label -> var -> Prop,
  (forall x L y, Fm W x L y -> W x L y) -> W x L y.

Lemma Fm_mono: forall V W, (forall x L y, V x L y -> W x L y) -> forall x L y, Fm V x L y -> Fm W x L y.
Proof. introv H (x'&S&U&?&?&?). exists x' S U; splits; eauto using bm_mono. Qed.

Lemma Vs_fold: forall x L y, Fm Vs x L y -> Vs x L y.
Proof.
  introv H. intros W HW. apply HW. eapply Fm_mono; [|eauto]. intros. apply H0; auto.
Qed.

Lemma Vs_unfold: forall x L y, Vs x L y -> Fm Vs x L y.
Proof.
  introv H. apply H. intros. eapply Fm_mono; [|eauto]. intros. apply Vs_fold; auto.
Qed.

Notation bms := (bm Vs).

Lemma bm_and_inv: forall V A B, bm V (typ_and A B) -> bm V A /\ bm V B.
Proof. introv H; inverts H; auto. Qed.
Lemma bm_or_inv: forall V A B, bm V (typ_or A B) -> bm V A \/ bm V B.
Proof. introv H; inverts H; auto. Qed.
Lemma bm_mut_inv: forall V S U, bm V (mutrcd S U) -> forall p, bm V (open p U).
Proof. introv H; inverts H; auto. Qed.
Lemma bm_bot: forall V, bm V typ_bot -> False.
Proof. introv H; inverts H. Qed.

(* equivalence invariance *)
Lemma Vs_alias: forall x x' A y, tyq_var e x x' -> Vs x (typ_label_normal A) y -> Vs x' (typ_label_normal A) y.
Proof.
  introv Hx H. apply Vs_unfold in H. destruct H as (x0&S&U&Hal&Hp&Hb).
  apply Vs_fold. exists x0 S U; splits; auto. right; split; [eexists; eauto|].
  destruct Hal as [->|(_&Hal)].
  - apply tyq_var_sym; auto.
  - eapply tyq_var_trans; [apply tyq_var_sym; eauto| auto].
Qed.

Lemma bm_tyq_gen: forall e' T1 T2, tyq_typ e' T1 T2 -> e' = e -> bms T1 -> bms T2.
Proof.
  introv H; induction H; intros He Hb; subst.
  - auto.
  - destruct H; [apply bm_and_inv in Hb| apply bm_or_inv in Hb]; intuition.
  - auto.
  - auto.
  - destruct B as [A|c]; auto. destruct c. inverts Hb. apply bm_mut; intros p. apply H2; auto.
  - inverts Hb. apply bm_sel. eapply Vs_alias; eauto.
  - auto.
  - auto.
  - auto.
Qed.
Lemma bm_tyq: forall T1 T2, tyq_typ e T1 T2 -> bms T1 -> bms T2.
Proof. intros; eapply bm_tyq_gen; eauto. Qed.

Lemma bm_sel1: forall x A y S T, prec G x (typ_rcd (dec_typ A S T)) -> Vs x A y -> bms (open y T).
Proof.
  introv Hp HV. apply Vs_unfold in HV. destruct HV as (x'&S'&U'&[->|(Hn&Hal)]&Hp'&Hb).
  - forwards (_&->): prec_typ_uniq Hm HG Hp Hp'. auto.
  - destruct Hn as [A' ->].
    forwards (R&Tb&ls&?&?&?&[Hd|(_&Hd)]): prec_rcd Hm HG Hp'; [inverts Hd|].
    forwards (D'&Hp''&Hr''&Hq''): (alias_prec Hm HG Hc (tyq_var_sym Hal) Hp' Hd).
    forwards (S''&U''&Heq&HS&HU): tyq_rcd_typ_inv Hq''. inverts Heq.
    forwards (_&->): prec_typ_uniq Hm HG Hp Hp''.
    eapply bm_tyq; eauto.
Qed.

Lemma bm_sel2: forall x A y S T, prec G x (typ_rcd (dec_typ A S T)) -> bms (open y S) -> Vs x A y.
Proof.
  introv Hp Hb. forwards [->| ->]: prec_typ_lower Hm HG Hp.
  - simpl in Hb. inverts Hb.
  - apply Vs_fold. exists x T T; splits; auto.
Qed.

Lemma tsub_bm: forall S T, tsub G e S T -> bms S -> bms T.
Proof.
  introv H; induction H; intros Hb; auto.
  - inverts Hb.
  - apply bm_and_inv in Hb; tauto.
  - apply bm_and_inv in Hb; tauto.
  - apply bm_or_inv in Hb; intuition.
  - destruct A as [A|c]; auto. destruct c. inverts Hb. constructor; intros p. auto.
  - apply bm_sel; eapply bm_sel2; eauto.
  - inverts Hb. eapply bm_sel1; eauto.
  - eapply bm_tyq; eauto.
  - apply bm_and_inv in Hb. destruct Hb as [H1 H2]. destruct A as [A|c]; auto. destruct c.
    inverts H1; inverts H2. constructor; intros p; simpl; auto.
  - apply bm_and_inv in Hb. destruct Hb as [H1 H2]. apply bm_or_inv in H2. destruct H2; auto.
  - apply bm_and_inv in Hb. destruct Hb as [_ H2]. inverts H2 as Hall. specialize (Hall (var_gen \{})). simpl in Hall. inverts Hall.
Qed.

Lemma tcombo_bm: forall I L S0 T0, tcombo I L S0 T0 -> L = mutl -> (forall h, List.In h I -> bms h) ->
  forall p, bms (open p T0).
Proof.
  introv H; induction H; introv HL Hh; subst; intros p.
  - forwards Hb: Hh H. inverts Hb. auto.
  - simpl; auto.
  - simpl; constructor; eauto.
Qed.

Lemma seq_bm: forall I W, seq G e I W -> (forall h, List.In h I -> bms h) -> bms W.
Proof.
  introv H; induction H; intros Hh; auto.
  - eapply bm_tyq; eauto.
  - forwards Hb: Hh H. inverts Hb.
  - forwards Hb: Hh H. apply bm_and_inv in Hb. apply IHseq. intros h [<-|[<-|Hin]]; intuition.
  - forwards Hb: Hh H. apply bm_or_inv in Hb. destruct Hb.
    + apply IHseq1. intros h [<-|Hin]; auto.
    + apply IHseq2. intros h [<-|Hin]; auto.
  - forwards Hb: Hh H. inverts Hb. apply IHseq. intros h [<-|Hin]; auto. eapply bm_sel1; eauto.
  - apply bm_sel. eapply bm_sel2; eauto.
  - destruct L as [A|c]; auto. destruct c. constructor; intros p.
    eapply tsub_bm; eauto. eapply tcombo_bm; eauto.
  - inverts H0; constructor.
  - forwards Hb: IHseq Hh. inverts Hb as Hall. specialize (Hall (var_gen \{})). simpl in Hall. inverts Hall.
  - apply IHseq1. intros h [<-|Hin]; auto.
Qed.

Lemma record_bm: forall R ls, record_typ R ls -> bms R.
Proof.
  introv H; induction H; subst.
  - inverts H; constructor.
  - constructor; auto. inverts H0; constructor.
Qed.

Definition ro_ok x := exists R Tb, ctx_binds x (typ_and (typ_bnd R) (mutrcd typ_bot Tb)) G /\
  forall p, bms (open p Tb).

Lemma prec_bm: forall x h, ro_ok x -> prec G x h -> bms h.
Proof.
  introv (R&Tb&Hb&Hro) Hp. forwards (R1&Tb1&ls&Hb1&Hr&Hi&[Hcp|Hcp]): prec_char Hm HG Hp;
  forwards Heq: binds_fun Hb Hb1; inverts Heq.
  - apply objref_comp in Hcp. destruct Hcp as [->|[->|Hcp]]; auto.
    apply comp_rcd_inv in Hcp; subst; auto.
  - forwards Hrec: record_typ_open Hr 0 x.
    forwards [(D&->)|(ls'&Hr')]: rec_comp_shape Hrec Hcp.
    + forwards (Hd&_): rec_comp_rcd Hrec Hcp. inverts Hd; constructor.
    + eapply record_bm; eauto.
Qed.

Lemma phi_bm: forall x T, ro_ok x -> phi G e x T -> bms T.
Proof.
  introv Hro Hp. inverts Hp as Hgs Hsq. eapply seq_bm; eauto.
  clear Hsq. induction Hgs; intros h Hin; simpl in Hin; try contradiction;
  destruct Hin as [<-|Hin]; auto. eapply prec_bm; eauto.
Qed.

Lemma ro_not_mutbot: forall x, ro_ok x -> G⁏e ⊢ x ∶ mutbot -> False.
Proof.
  introv Hro Ht. forwards (_&Hp): (proj1 (gen_to_tight Hm HG Hc)) Ht; eauto.
  forwards Hb: phi_bm Hro Hp. inverts Hb as Hall. specialize (Hall (var_gen \{})). simpl in Hall. inverts Hall.
Qed.
End Model.

(* ---------- D7 ---------- *)

Section Back.
Context {typing_mode: Mode}.
Context (Hm: sefm typing_mode).
Context (G: ctx).
Context (e: renv).
Context (HG: inert G).

Lemma prec_gen: forall x T, prec G x T -> G⁏e ⊢ x ∶ T.
Proof.
  introv H; induction H.
  - apply ty_var_var; auto.
  - eapply ty_var_sub; eauto. apply subtyp_and11.
  - eapply ty_var_sub; eauto. apply subtyp_and12.
  - apply ty_rec_elim; auto.
    forwards (R&Tb&ls&Hb&?&Hi&[Hc|Hc]): prec_char Hm HG H.
    + apply objref_comp in Hc. destruct Hc as [Hc|[Hc|Hc]]; try discriminate.
      * inverts Hc; auto.
      * apply comp_rcd_inv in Hc; discriminate.
    + false. eapply (rec_comp_nobnd (record_typ_open H0 0 x)); eauto.
Qed.

Lemma tight_gen: forall S T, tsub G e S T -> G⁏e ⊢ S <: T.
Proof.
  introv H; induction H.
  all: try solve [constructor; auto].
  all: try solve [econstructor; eauto].
  - eapply subtyp_sel2. apply prec_gen; eauto.
  - eapply subtyp_sel1. apply prec_gen; eauto.
  - destruct H as (L&?&?&?&?). eapply subtyp_met; eauto.
Qed.
End Back.

Lemma icp_props: forall {typing_mode: Mode} G Go e T T', ty_incap typing_mode G Go e T T' ->
  G⁏e ⊢ T <: T' /\ G⁏e ⊢ typ_nocap <: T'.
Proof.
  introv H; induction H; repeat match goal with IH: _ /\ _ |- _ => destruct IH end; split;
  try solve [constructor; auto]; try solve [econstructor; eauto]; try assumption.
  all: try solve [eapply subtyp_trans; [eapply subtyp_sel1; eauto| auto]].
  all: try solve [apply subtyp_and2; [eapply subtyp_trans; [apply subtyp_and11|eassumption]
                                     |eapply subtyp_trans; [apply subtyp_and12|eassumption]]].
  all: try solve [apply subtyp_and2; assumption].
  all: try solve [apply subtyp_or2; [eapply subtyp_trans; [eassumption|apply subtyp_or11]
                                    |eapply subtyp_trans; [eassumption|apply subtyp_or12]]].
  all: try solve [eapply subtyp_trans; [eassumption|apply subtyp_or11]].
  all: eapply subtyp_trans; [apply H4|apply subtyp_or11].
Qed.

(* ---------- D8 ---------- *)

Section Transfer.
Context {typing_mode: Mode}.
Context (Hm: sefm typing_mode).
Context (G: ctx).
Context (e: renv).
Context (HG: inert G).
Context (Hc: renv_corr G e).

Inductive tr (I': list typ) : typ -> Prop :=
| tr_eq h h': List.In h' I' -> tyq_typ e h' h -> tr I' h
| tr_mut S T S' T': List.In (mutrcd S' T') I' -> (forall z, tsub G e (open z S) (open z S')) ->
    (forall z, tsub G e (open z T') (open z T)) -> tr I' (mutrcd S T)
| tr_and A B: tr I' A -> tr I' B -> tr I' (typ_and A B).

Lemma tr_weaken: forall I' h, tr I' h -> forall I'', incl_l I' I'' -> tr I'' h.
Proof. introv H; induction H; intros; [eapply tr_eq| eapply tr_mut| apply tr_and]; eauto. Qed.

Lemma tr_seq: forall I' h, tr I' h -> forall W, tyq_typ e h W -> seq G e I' W.
Proof.
  introv H; induction H; introv Hq.
  - eapply sq_ax; eauto. eapply tyq_trans; eauto.
  - forwards (S1&T1&Heq&HS&HU): tyq_rcd_typ_inv Hq. subst.
    eapply sq_typ. apply tc_hyp; eauto.
    + intros z; eapply ts_trans; [apply ts_tyq; apply tyq_sym; apply HS| auto].
    + intros z; eapply ts_trans; [eauto| apply ts_tyq; apply HU].
  - forwards (A'&B'&->&?&?): tyq_and_inv Hq. apply sq_and_r; eauto.
Qed.

Lemma tcombo_transfer: forall I L S0 T0, tcombo I L S0 T0 -> forall I', (forall h, List.In h I -> tr I' h) ->
  exists S0' T0', tcombo I' L S0' T0' /\ (forall z, tsub G e (open z S0) (open z S0')) /\
     (forall z, tsub G e (open z T0') (open z T0)).
Proof.
  introv H; induction H; introv Ht.
  - forwards Htr: Ht H. inverts Htr as Hin Hq.
    + forwards (S'&U'&Heq&HS&HU): tyq_rcd_typ_inv (tyq_sym Hq). subst.
      exists S' U'; splits; eauto; intros z; apply ts_tyq; auto. apply tyq_sym; auto.
    + exists S' T'; splits; eauto.
  - exists typ_bot typ_top; splits; eauto; intros; apply ts_refl.
  - forwards (S1'&T1'&?&HS1&HT1): IHtcombo1 Ht. forwards (S2'&T2'&?&HS2&HT2): IHtcombo2 Ht.
    exists (typ_or S1' S2') (typ_and T1' T2'); splits; eauto; intros z; simpl.
    + apply ts_or2; [eapply ts_trans; [eauto|apply ts_or11]| eapply ts_trans; [eauto|apply ts_or12]].
    + apply ts_and2; [eapply ts_trans; [apply ts_and11|eauto]| eapply ts_trans; [apply ts_and12|eauto]].
Qed.

Lemma mchain_met_src: forall Y W, mchain G e Y W -> forall m TC TZ TR, W = typ_rcd (dec_met m TC TZ TR) ->
  exists m' TC' TZ' TR', Y = typ_rcd (dec_met m' TC' TZ' TR').
Proof.
  introv H; induction H; introv HW; subst; eauto.
  forwards (m'&TC'&TZ'&TR'&->): IHmchain; eauto.
  inversion H; subst; tyq_kill; eauto.
Qed.

Lemma tr_nulary: forall I' h, tr I' h -> typ_nulary h -> List.In h I'.
Proof.
  introv H Hn; inverts H as Hin Hq.
  - apply tyq_sym in Hq; apply tyq_nulary_inv in Hq; auto. subst; auto.
  - inverts Hn.
  - inverts Hn.
Qed.

Lemma seq_transfer: forall I W, seq G e I W -> forall I', (forall h, List.In h I -> tr I' h) -> seq G e I' W.
Proof.
  introv H; induction H; introv Ht.
  - eapply tr_seq; eauto.
  - apply sq_top.
  - apply sq_bot. apply tr_nulary; auto. constructor.
  - forwards Htr: Ht H. inverts Htr as Hin Hq.
    + forwards (A'&B'&->&HA&HB): tyq_and_inv (tyq_sym Hq). eapply sq_and_l; eauto. apply IHseq.
      intros h [<-|[<-|Hin']].
      * eapply tr_eq with (h' := A'); [simpl; auto| apply tyq_sym; exact HA].
      * eapply tr_eq with (h' := B'); [simpl; auto| apply tyq_sym; exact HB].
      * eapply tr_weaken; eauto.
    + apply IHseq. intros h [<-|[<-|Hin']]; auto.
  - forwards Htr: Ht H. inverts Htr as Hin Hq.
    forwards (A'&B'&->&HA&HB): tyq_or_inv (tyq_sym Hq). eapply sq_or_l; eauto.
    + apply IHseq1. intros h [<-|Hin']; [eapply tr_eq with (h' := A'); [simpl; auto| apply tyq_sym; exact HA]| eapply tr_weaken; eauto].
    + apply IHseq2. intros h [<-|Hin']; [eapply tr_eq with (h' := B'); [simpl; auto| apply tyq_sym; exact HB]| eapply tr_weaken; eauto].
  - forwards Htr: Ht H. inverts Htr as Hin Hq.
    inversion Hq; subst; tyq_kill.
    + forwards (R&Tb&ls&?&?&?&[Hd|(?&Hd)]): prec_rcd Hm HG H0; [inverts Hd|].
      first [ forwards (D'&Hp'&Hr'&Hq'): (alias_prec Hm HG Hc (tyq_var_sym H5) H0 Hd) | match goal with Hv: tyq_var _ _ _ |- _ => forwards (D'&Hp'&Hr'&Hq'): (alias_prec Hm HG Hc (tyq_var_sym Hv) H0 Hd) end ].

      forwards (S'&U'&Heq&HS&HU): tyq_rcd_typ_inv Hq'. inverts Heq.
      eapply sq_sel_l; eauto. apply IHseq.
      intros h [<-|Hin']; [eapply tr_eq with (h' := open p U'); [simpl; auto| apply tyq_sym; apply HU]| eapply tr_weaken; eauto].

    + eapply sq_sel_l; eauto. apply IHseq.
      intros h [<-|Hin']; [eapply tr_eq with (h' := open p U); [simpl; auto| apply tyq_refl]| eapply tr_weaken; eauto].
  - apply sq_and_r; auto.
  - apply sq_or_r1; auto.
  - apply sq_or_r2; auto.
  - eapply sq_sel_r; eauto.
  - forwards (S0'&T0'&?&HS&HT): tcombo_transfer H Ht.
    eapply sq_typ; eauto; intros z; eapply ts_trans; eauto.
  - forwards Htr: Ht H. inverts Htr as Hin Hq.
    forwards (S'&U'&Heq&HS&HU): tyq_rcd_fld_inv (tyq_sym Hq). subst.
    eapply sq_fld; eauto.
    + eapply ts_trans; [eauto| apply ts_tyq; auto].
    + eapply ts_trans; [apply ts_tyq; apply tyq_sym; eauto| eauto].
  - forwards Htr: Ht H. forwards (m'&TC'&TZ'&TR'&->): mchain_met_src H0; eauto.
    inverts Htr as Hin Hq. eapply sq_met; eauto.
  - apply sq_nocap; auto. apply tr_nulary; auto. constructor.
  - apply sq_cp; auto. apply tr_nulary; auto. constructor.
  - eapply sq_split; eauto.
    + apply IHseq1. intros h [<-|Hin']; [eapply tr_eq; simpl; eauto; apply tyq_refl| eapply tr_weaken; eauto].
    + apply IHseq2. intros h [<-|Hin']; [eapply tr_eq; simpl; eauto; apply tyq_refl| eapply tr_weaken; eauto].
Qed.
End Transfer.

Scheme phi_mut2 := Induction for phi Sort Prop with gens_mut2 := Induction for gens Sort Prop.

Section Alias2.
Context {typing_mode: Mode}.
Context (Hm: sefm typing_mode).
Context (G: ctx).
Context (e: renv).
Context (HG: inert G).
Context (Hc: renv_corr G e).
Context (v w: var) (R Tv Tw: typ).
Context (Hbv: ctx_binds v (typ_and (typ_bnd R) (mutrcd typ_bot Tv)) G).
Context (Hbw: ctx_binds w (typ_and (typ_bnd R) (mutrcd typ_bot Tw)) G).
Context (Hvw: tyq_var e v w).

Lemma prec_transfer: forall h M, prec G v h ->
  (forall I', List.In M I' -> tr G e I' (mutrcd typ_bot Tv)) ->
  exists Hs, (forall h', List.In h' Hs -> prec G w h') /\
    forall I', List.In M I' -> (forall h', List.In h' Hs -> List.In h' I') -> tr G e I' h.
Proof.
  introv Hp HM. forwards (R1&Tb1&ls&Hb1&Hr&Hi&[Hcp|Hcp]): prec_char Hm HG Hp;
  forwards Heq: binds_fun Hbv Hb1; inverts Heq.
  - assert (HbR: prec G w (typ_bnd R1)) by (eapply prec_and1; apply prec_bind; eauto).
    apply objref_comp in Hcp. destruct Hcp as [->|[->|Hcp]].
    + exists (List.cons (typ_bnd R1) List.nil). split.
      * intros h' [<-|[]]; auto.
      * introv HMI Hin. apply tr_and; auto. eapply tr_eq; [apply Hin; simpl; eauto| apply tyq_refl].
    + exists (List.cons (typ_bnd R1) List.nil). split.
      * intros h' [<-|[]]; auto.
      * introv HMI Hin. eapply tr_eq; [apply Hin; simpl; eauto| apply tyq_refl].
    + apply comp_rcd_inv in Hcp; subst. exists (@nil typ). split; [intros ? []|]. introv HMI _; auto.
  - forwards (X0&Hc0&->): comp_open Hcp.
    exists (List.cons (open_rec_typ 0 w X0) List.nil). split.
    + intros h' [<-|[]]. eapply prec_comp. eapply prec_rec. eapply prec_and1. apply prec_bind; eauto.
      apply comp_open_fwd; auto.
    + introv HMI Hin. eapply tr_eq; [apply Hin; simpl; eauto|].
      forwards Hid: indep_comp Hi Hc0. apply (indep_open_tyq Hid eq_refl (tyq_var_sym Hvw)).
Qed.

Lemma rec_gen_transfer: forall T, phi G e w (open v T) -> typ_indep_b 0 T ->
  G⁏e ⊢ open v T ∶icp open v T ->
  phi G e w (open w T) /\ G⁏e ⊢ open w T ∶icp open w T.
Proof.
  introv Hp Hi Hicp.
  assert (Hq: tyq_typ e (open v T) (open w T)) by apply (indep_open_tyq Hi eq_refl Hvw).
  split.
  - eapply phi_tsub; eauto. apply ts_tyq; auto.
  - apply ty_incap_nocap. apply (sefm_incap Hm).
    destruct (icp_props Hicp) as [_ Hnc]. eapply subtyp_trans; eauto. apply subtyp_tyq; auto.
Qed.

(* (1) dominated transfer: w at least as capable as v *)
Context (Hdom: forall z, tsub G e (open z Tw) (open z Tv)).

Lemma alias_dom_phi: forall U, phi G e v U -> phi G e w U.
Proof.
  intros U Hp0.
  apply (@phi_mut2 _ G e v (fun U _ => phi G e w U) (fun I _ => exists I', gens G e w I' /\
     List.In (mutrcd typ_bot Tw) I' /\ forall h, List.In h I -> tr G e I' h)); intros; auto.
  - destruct H as (I'&Hg&_&Ht). eapply phi_seq; eauto. eapply seq_transfer; eauto.
  - exists (List.cons (mutrcd typ_bot Tw) List.nil). splits; simpl; auto.
    + apply gens_prec; [eapply prec_and2; apply prec_bind; eauto| apply gens_nil].
    + intros ? [].
  - destruct H as (I'&Hg&HM&Ht).
    forwards (Hs&Hp&Htr): prec_transfer (mutrcd typ_bot Tw) p.
    { introv Hin. eapply tr_mut; eauto. intros; apply ts_refl. }
    exists (Hs ++ I')%list. splits.
    + clear -Hp Hg. induction Hs; simpl; auto. apply gens_prec; auto. apply Hp; simpl; auto.
      apply IHHs. intros; apply Hp; simpl; auto.
    + apply List.in_or_app; auto.
    + intros h [<-|Hin].
      * apply Htr; [apply List.in_or_app; auto| intros; apply List.in_or_app; auto].
      * eapply tr_weaken; eauto. intros h' Hh'; apply List.in_or_app; auto.
  - destruct H0 as (I'&Hg&HM&Ht).
    forwards (Hp'&Hicp'): rec_gen_transfer T H t o.
    exists (List.cons (typ_bnd T) I'). splits.
    + apply gens_rec; auto.
    + simpl; right; auto.
    + intros h [<-|Hin].
      * eapply tr_eq with (h' := typ_bnd T); [simpl; auto| apply tyq_refl].
      * eapply tr_weaken; eauto.
Qed.
End Alias2.

Section Alias3.
Context {typing_mode: Mode}.
Context (Hm: sefm typing_mode).
Context (G: ctx).
Context (e: renv).
Context (HG: inert G).
Context (Hc: renv_corr G e).
Context (v w: var) (R Tv Tw: typ).
Context (Hbv: ctx_binds v (typ_and (typ_bnd R) (mutrcd typ_bot Tv)) G).
Context (Hbw: ctx_binds w (typ_and (typ_bnd R) (mutrcd typ_bot Tw)) G).
Context (Hvw: tyq_var e v w).

Lemma split_choice: exists M, split_ok M /\ forall I', List.In M I' -> tr G e I' (mutrcd typ_bot Tv).
Proof.
  destruct (sefm_topnm Hm) as [Hbl|Hcp].
  - exists (mutrcd typ_bot Tv). split; [left; split; eauto|].
    introv Hin. eapply tr_eq; eauto. apply tyq_refl.
  - exists mutbot. split; [right; split; auto|].
    introv Hin. eapply tr_mut; eauto; intros; simpl; [apply ts_refl| apply ts_bot].
Qed.

Lemma alias_nc_phi: forall U, phi G e v U -> G⁏e ⊢ typ_nocap <: U -> phi G e w U.
Proof.
  destruct split_choice as (M&HMok&HM).
  intros U Hp0.
  apply (@phi_mut2 _ G e v (fun U _ => G⁏e ⊢ typ_nocap <: U -> phi G e w U)
    (fun I _ => exists I', gens G e w I' /\ forall h, List.In h I -> tr G e (List.cons M I') h)); intros.
  - destruct H as (I'&Hg&Ht). eapply phi_seq; eauto.
    eapply sq_split; eauto.
    + assert (Ht': tsub G e typ_nocap T) by (eapply (proj1 (proj2 (gen_to_tight Hm HG Hc))); eauto).
      eapply (seq_tsub Hm HG Hc Ht'). eapply sq_ax with (Y := typ_nocap); simpl; auto. apply tyq_refl.
    + eapply seq_transfer; eauto.
  - exists (@List.nil typ). split; [apply gens_nil| intros ? []].
  - destruct H as (I'&Hg&Ht).
    forwards (Hs&Hp&Htr): (prec_transfer Hm HG Hbv Hbw Hvw M p HM).
    exists (Hs ++ I')%list. split.
    + clear -Hp Hg. induction Hs; simpl; auto. apply gens_prec; auto. apply Hp; simpl; auto.
      apply IHHs. intros; apply Hp; simpl; auto.
    + intros h [<-|Hin].
      * apply Htr; [simpl; auto| intros; simpl; right; apply List.in_or_app; auto].
      * eapply tr_weaken; eauto. intros h' [<-|Hh']; simpl; auto. right; apply List.in_or_app; auto.
  - destruct H0 as (I'&Hg&Ht).
    assert (Hnc: G⁏e ⊢ typ_nocap <: open v T) by (apply (icp_props o)).
    forwards (Hp'&Hicp'): (rec_gen_transfer Hm HG Hc Hvw (H Hnc) t o).
    exists (List.cons (typ_bnd T) I'). split.
    + apply gens_rec; auto.
    + intros h [<-|Hin].
      * eapply tr_eq with (h' := typ_bnd T); [simpl; auto| apply tyq_refl].
      * eapply tr_weaken; eauto.
  - eauto.
Qed.
End Alias3.

(* ---------- D9 ---------- *)

(* ---------- simultaneous renaming of free variables ---------- *)
Definition ra (s: var -> var) (a: avar) : avar :=
  match a with avar_b i => avar_b i | avar_f x => avar_f (s x) end.

Fixpoint rt (s: var -> var) (T: typ) : typ :=
  match T with
  | typ_top => typ_top | typ_bot => typ_bot | typ_nocap => typ_nocap
  | typ_rcd D => typ_rcd (rd s D)
  | typ_and T1 T2 => typ_and (rt s T1) (rt s T2)
  | typ_or T1 T2 => typ_or (rt s T1) (rt s T2)
  | typ_sel a L b => typ_sel (ra s a) L (ra s b)
  | typ_bnd T => typ_bnd (rt s T)
  | typ_fun T1 T2 => typ_fun (rt s T1) (rt s T2)
  end
with rd (s: var -> var) (D: dec) : dec :=
  match D with
  | dec_typ L T U => dec_typ L (rt s T) (rt s U)
  | dec_fld a T U => dec_fld a (rt s T) (rt s U)
  | dec_met m T1 T2 T3 => dec_met m (rt s T1) (rt s T2) (rt s T3)
  end.

Fixpoint rtrm (s: var -> var) (t: trm) : trm :=
  match t with
  | trm_var a => trm_var (ra s a)
  | trm_read a l => trm_read (ra s a) l
  | trm_apply a b => trm_apply (ra s a) (ra s b)
  | trm_let t1 t2 => trm_let (rtrm s t1) (rtrm s t2)
  | trm_lit l t => trm_lit (rlit s l) (rtrm s t)
  | trm_write a l b => trm_write (ra s a) l (ra s b)
  | trm_call a m b => trm_call (ra s a) m (ra s b)
  end
with rlit (s: var -> var) (l: lit) : lit :=
  match l with
  | lit_fun T t => lit_fun (rt s T) (rtrm s t)
  | lit_obj T ds => lit_obj (rt s T) (rdefs s ds)
  end
with rdef (s: var -> var) (d: def) : def :=
  match d with
  | def_typ L T => def_typ L (rt s T)
  | def_fld a b => def_fld a (ra s b)
  | def_met m t => def_met m (rtrm s t)
  end
with rdefs (s: var -> var) (ds: defs) : defs :=
  match ds with
  | defs_nil => defs_nil
  | defs_cons ds d => defs_cons (rdefs s ds) (rdef s d)
  end.

Definition roc (s: var -> var) (Go: objctx) : objctx :=
  match Go with
  | objctx_empty => objctx_empty
  | objctx_lit x T => objctx_lit (s x) (rt s T)
  | objctx_heap y T => objctx_heap (s y) (rt s T)
  end.

Scheme trm_mut := Induction for trm Sort Prop
with lit_mut := Induction for lit Sort Prop
with def_mut := Induction for def Sort Prop
with defs_mut := Induction for defs Sort Prop.
Combined Scheme trm_all_mut from trm_mut, lit_mut, def_mut, defs_mut.

Lemma ra_open: forall s a n x, ra s (open_rec n x a) = open_rec n (s x) (ra s a).
Proof. intros s [i|y] n x; simpl; auto. case_if; simpl; auto. Qed.

Lemma rt_open_rec: (forall T s n x, rt s (open_rec_typ n x T) = open_rec_typ n (s x) (rt s T)) /\
  (forall D s n x, rd s (open_rec_dec n x D) = open_rec_dec n (s x) (rd s D)).
Proof. apply typ_dec_mut; intros; simpl; f_equal; auto; apply ra_open. Qed.

Lemma rt_open: forall (T: typ) s n x, rt s (open_rec n x T) = open_rec n (s x) (rt s T).
Proof. intros. apply (proj1 rt_open_rec). Qed.

Lemma rtrm_open_rec:
  (forall t s n x, rtrm s (open_rec_trm n x t) = open_rec_trm n (s x) (rtrm s t)) /\
  (forall l s n x, rlit s (open_rec_lit n x l) = open_rec_lit n (s x) (rlit s l)) /\
  (forall d s n x, rdef s (open_rec_def n x d) = open_rec_def n (s x) (rdef s d)) /\
  (forall ds s n x, rdefs s (open_rec_defs n x ds) = open_rec_defs n (s x) (rdefs s ds)).
Proof.
  apply trm_all_mut; intros; simpl; f_equal; auto; try apply ra_open; try apply (proj1 rt_open_rec).
Qed.

Lemma in_u_l: forall (v: var) E F, v \in E -> v \in E \u F.
Proof. intros; rewrite in_union; auto. Qed.
Lemma in_u_r: forall (v: var) E F, v \in F -> v \in E \u F.
Proof. intros; rewrite in_union; auto. Qed.
Hint Resolve in_u_l in_u_r in_singleton_self: core.

Lemma ra_agree: forall a s1 s2, (forall v, v \in fv a -> s1 v = s2 v) -> ra s1 a = ra s2 a.
Proof. intros [i|x] s1 s2 H; simpl; auto. f_equal; apply H; simpl; auto. Qed.

Lemma rt_agree_rec: (forall T s1 s2, (forall v, v \in fv_typ T -> s1 v = s2 v) -> rt s1 T = rt s2 T) /\
  (forall D s1 s2, (forall v, v \in fv_dec D -> s1 v = s2 v) -> rd s1 D = rd s2 D).
Proof.
  apply typ_dec_mut; intros; simpl in *; f_equal; auto;
  try (apply ra_agree; intros; apply H; simpl; auto; fail);
  try (match goal with IH: forall s1 s2, _ -> _ = _ |- _ = _ => apply IH; intros; apply H; simpl; auto end).
Qed.

Lemma rt_agree: forall (T: typ) s1 s2, (forall v, v \in fv T -> s1 v = s2 v) -> rt s1 T = rt s2 T.
Proof. intros. apply (proj1 rt_agree_rec); auto. Qed.

Definition upd (s: var -> var) (y x: var) : var -> var := fun v => If v = y then x else s v.

Lemma upd_eq: forall s y x, upd s y x y = x.
Proof. intros; unfold upd; case_if; auto. Qed.
Lemma upd_neq: forall s y x v, v <> y -> upd s y x v = s v.
Proof. intros; unfold upd; case_if; auto. Qed.

Lemma rt_upd_fresh: forall (T: typ) s y x, y \notin fv T -> rt (upd s y x) T = rt s T.
Proof. intros. apply rt_agree. intros v Hv. apply upd_neq. intro; subst; auto. Qed.

Lemma rt_upd_open: forall (T: typ) s y x n, y \notin fv T ->
  rt (upd s y x) (open_rec n y T) = open_rec n x (rt s T).
Proof. intros. rewrite rt_open, upd_eq, rt_upd_fresh; auto. Qed.

Lemma rt_nulary: forall s T, typ_nulary T -> rt s T = T.
Proof. introv H; inverts H; auto. Qed.

(* independence is preserved by renaming *)
Lemma indep_rt: forall v T, typ_indep v T -> forall k, v = avar_b k -> forall s, typ_indep (avar_b k) (rt s T).
Proof.
  introv H; induction H; introv Hv; intros s; subst; try discriminate; simpl.
  - rewrite rt_nulary; auto. apply typ_indep_nulary; auto.
  - apply typ_indep_and; eauto.
  - apply typ_indep_or; eauto.
  - apply typ_indep_fld; eauto.
  - inverts Hv. apply typ_indep_typ_b; eauto.
  - inverts Hv. apply typ_indep_fun_b; eauto.
  - apply typ_indep_sel; destruct v1; destruct v2; simpl in *; congruence.
  - apply typ_indep_sel_normal; destruct v2; simpl in *; congruence.
  - inverts Hv. apply typ_indep_bnd_b; eauto.
  - inverts Hv. apply typ_indep_met_b; eauto.
Qed.

Definition eok (e e': renv) (s: var -> var) := forall v1 v2, tyq_var e v1 v2 -> tyq_var e' (s v1) (s v2).

Lemma tyq_var_iso: forall e a b y, tyq_var e a b -> y \notin dom e -> y \notin fv_env e -> (a = y <-> b = y).
Proof.
  introv H; induction H; introv Hd Hr; try tauto.
  - split; intro; subst.
    + false. eapply binds_fresh_inv; eauto.
    + forwards Hn: fv_in_values_binds (fun x: var => \{x}) H Hr. simpl in Hn. false. apply Hn. apply in_singleton_self.
Qed.

Lemma eok_upd: forall e e' s y x, eok e e' s -> y \notin dom e -> y \notin fv_env e -> eok e e' (upd s y x).
Proof.
  introv Hs Hd Hr. intros v1 v2 Hv. forwards Hiso: tyq_var_iso Hv Hd Hr.
  destruct (classic (v1 = y)) as [->|Hn].
  - assert (v2 = y) by tauto. subst. rewrite upd_eq. apply tyq_var_refl.
  - assert (v2 <> y) by tauto. rewrite !upd_neq; auto.
Qed.

Lemma eok_id: forall e, eok e e (fun v => v).
Proof. intros e v1 v2 H; auto. Qed.

Ltac pick_y L := let y := fresh "y" in let Hy := fresh "Hy" in destruct (var_fresh L) as [y Hy].

Lemma rt_upd2_openmet: forall (T: typ) s a b x y, a <> b -> a \notin fv T -> b \notin fv T ->
  rt (upd (upd s a x) b y) (open a (open_rec 1 b T)) = open x (open_rec 1 y (rt s T)).
Proof.
  intros. unfold open. rewrite rt_open, rt_open, upd_eq, upd_neq, upd_eq by auto.
  rewrite rt_upd_fresh, rt_upd_fresh; auto.
Qed.

Lemma tyq_rt: forall e T1 T2, tyq_typ e T1 T2 -> forall e' s, eok e e' s -> tyq_typ e' (rt s T1) (rt s T2).
Proof.
  introv H; induction H; intros e' s Hs; simpl.
  - rewrite rt_nulary; auto. apply tyq_typ_nulary; auto.
  - destruct H; simpl; [apply (tyq_typ_andor (T:=typ_and))| apply (tyq_typ_andor (T:=typ_or))];
      try constructor; eauto.
  - apply tyq_typ_fun; eauto. intros x.
    pick_y (fv t12 \u fv t22 \u dom e \u fv_env e).
    rewrite <- (@rt_upd_open t12 s y x 0), <- (@rt_upd_open t22 s y x 0) by auto.
    apply H1. apply eok_upd; auto.
  - apply tyq_typ_fld; eauto.
  - apply tyq_typ_typ; intros x.
    + pick_y (fv t11 \u fv t21 \u dom e \u fv_env e).
      rewrite <- (@rt_upd_open t11 s y x 0), <- (@rt_upd_open t21 s y x 0) by auto.
      apply H0. apply eok_upd; auto.
    + pick_y (fv t12 \u fv t22 \u dom e \u fv_env e).
      rewrite <- (@rt_upd_open t12 s y x 0), <- (@rt_upd_open t22 s y x 0) by auto.
      apply H2. apply eok_upd; auto.
  - apply tyq_typ_sel_normal; auto.
  - apply tyq_typ_sel.
  - apply tyq_typ_bnd; intros x.
    pick_y (fv t1 \u fv t2 \u dom e \u fv_env e).
    rewrite <- (@rt_upd_open t1 s y x 0), <- (@rt_upd_open t2 s y x 0) by auto.
    apply H0. apply eok_upd; auto.
  - apply tyq_typ_met; eauto.
    + intros x. pick_y (fv t11 \u fv t21 \u dom e \u fv_env e).
      rewrite <- (@rt_upd_open t11 s y x 0), <- (@rt_upd_open t21 s y x 0) by auto.
      apply H0. apply eok_upd; auto.
    + intros x x2. pick_y (fv t13 \u fv t23 \u dom e \u fv_env e).
      pick_y (fv t13 \u fv t23 \u dom e \u fv_env e \u \{y}).
      rewrite <- (@rt_upd2_openmet t13 s y y0 x x2), <- (@rt_upd2_openmet t23 s y y0 x x2) by auto.
      apply H3. apply eok_upd; auto. apply eok_upd; auto.
Qed.

Lemma tyq_var_mono9: forall e x y, tyq_var e x y -> forall e', (forall v w, binds v w e -> binds v w e') -> tyq_var e' x y.
Proof.
  introv H; induction H; intros e' He.
  - apply tyq_var_refl.
  - apply tyq_var_binds; auto.
  - apply tyq_var_sym; auto.
  - eapply tyq_var_trans; eauto.
Qed.

Lemma eok_id_incl: forall e e', (forall v w, binds v w e -> binds v w e') -> eok e e' (fun v => v).
Proof. intros e e' H v1 v2 Hv. eapply tyq_var_mono9; eauto. Qed.

(* ---------- D10 ---------- *)

Inductive ext : ctx -> ctx -> Prop :=
| ext_refl G: ext G G
| ext_push G G' x vk T: ext G G' -> x \notin ctx_dom G' -> ext G (ctx_push G' x vk T)
| ext_hide G G': ext G G' -> ext G (ctx_hide G').
#[export] Hint Constructors ext: core.

Lemma ext_trans: forall A B, ext A B -> forall C, ext B C -> ext A C.
Proof. introv H1 H2; induction H2; eauto. Qed.

Lemma ext_dom: forall A B, ext A B -> forall y, y \in ctx_dom A -> y \in ctx_dom B.
Proof. introv H; induction H; intros; simpl; auto. Qed.

Lemma ext_binds: forall A B, ext A B -> forall y U, ctx_binds y U A -> ctx_binds y U B.
Proof.
  introv H; induction H; introv Hb; auto.
  - apply ctx_binds_n; auto. intro; subst. apply H0. eapply ext_dom; eauto. eapply binds_dom; eauto.
  - apply ctx_binds_hide; auto.
Qed.

Lemma indep_rt_inv_rec:
  (forall T s k, typ_indep (avar_b k) (rt s T) -> typ_indep (avar_b k) T) /\
  (forall D s k, typ_indep (avar_b k) (typ_rcd (rd s D)) -> typ_indep (avar_b k) (typ_rcd D)).
Proof.
  apply typ_dec_mut; intros; simpl in *.
  - apply typ_indep_nulary; constructor.
  - apply typ_indep_nulary; constructor.
  - eauto.
  - inverts H1 as H1; [inverts H1|]. apply typ_indep_and; eauto.
  - inverts H1 as H1; [inverts H1|]. apply typ_indep_or; eauto.
  - inverts H as H; [inverts H| |].
    + apply typ_indep_sel; destruct a; destruct a0; simpl in *; congruence.
    + apply typ_indep_sel_normal; destruct a0; simpl in *; congruence.
  - inverts H0 as H0; [inverts H0|]. apply typ_indep_bnd_b; eauto.
  - inverts H1 as H1; [inverts H1|]. apply typ_indep_fun_b; eauto.
  - apply typ_indep_nulary; constructor.
  - inverts H1 as H1; [inverts H1|]. apply typ_indep_typ_b; eauto.
  - inverts H1 as H1; [inverts H1|]. apply typ_indep_fld; eauto.
  - inverts H2 as H2; [inverts H2|]. apply typ_indep_met_b; eauto.
Qed.

Lemma indep_rt_inv: forall T s k, typ_indep (avar_b k) (rt s T) -> typ_indep (avar_b k) T.
Proof. intros. eapply (proj1 indep_rt_inv_rec); eauto. Qed.

Lemma binds_fv: forall y U G, ctx_binds y U G -> forall v, v \in fv U -> v \in ctx_fv G.
Proof. introv H; induction H; intros; simpl; auto. Qed.

Section Morph.
Context {typing_mode: Mode}.
Context (e: renv).

Definition mok (G G': ctx) (s: var -> var) := forall y U, ctx_binds y U G ->
  forall D, ext G' D -> D ⁏ e ⊢ s y ∶ rt s U.

Lemma mok_ext: forall G G' s, mok G G' s -> forall G'', ext G' G'' -> mok G G'' s.
Proof. introv H He. intros y U Hb D HD. apply H; auto. eapply ext_trans; eauto. Qed.

Lemma mok_hide: forall G G' s, mok G G' s -> mok (ctx_hide G) (ctx_hide G') s.
Proof.
  introv H. intros y U Hb D HD. inverts Hb. apply H; auto. eapply ext_trans; [|eauto]. auto.
Qed.

Lemma mok_upd_fresh: forall G G' s y x, mok G G' s -> y \notin ctx_dom G -> y \notin ctx_fv G ->
  mok G G' (upd s y x).
Proof.
  introv H Hd Hf. intros v U Hb D HD. rewrite upd_neq.
  - rewrite rt_upd_fresh. apply H; auto. intro Hy. apply Hf. eapply binds_fv; eauto.
  - intro; subst. apply Hd. eapply binds_dom; eauto.
Qed.

Lemma mok_push: forall G G' s y x vk T, mok G G' s -> y \notin ctx_dom G -> y \notin ctx_fv G ->
  x \notin ctx_dom G' ->
  mok (G § y / vk ~ T) (G' § x / vk ~ rt (upd s y x) T) (upd s y x).
Proof.
  introv H Hd Hf Hx. intros v U Hb D HD. inverts Hb.
  - rewrite upd_eq. apply ty_var_var. eapply ext_binds; eauto. apply ctx_binds_e.
  - eapply mok_upd_fresh; eauto. eapply ext_trans; [|eauto]. auto.
Qed.
End Morph.

Section Morph1.
Context {typing_mode: Mode}.
Context (et: renv).

Ltac fresh_y L := let y := fresh "y" in let Hy := fresh "Hy" in destruct (var_fresh L) as [y Hy].

Lemma morph1:
 (forall G Go e0 x T, ty_var typing_mode G Go e0 x T -> forall G' sg, mok et G G' sg -> eok e0 et sg ->
    G'⁏et ⊢ sg x ∶ rt sg T) /\
 (forall G Go e0 S T, subtyp typing_mode G Go e0 S T -> forall G' sg, mok et G G' sg -> eok e0 et sg ->
    G'⁏et ⊢ rt sg S <: rt sg T) /\
 (forall G Go e0 S T, ty_incap typing_mode G Go e0 S T -> forall G' sg, mok et G G' sg -> eok e0 et sg ->
    G'⁏et ⊢ rt sg S ∶icp rt sg T).
Proof.
  apply tv_st_ti_mut; intros; subst; simpl in *;
  repeat match goal with IH: ?a = ?a -> _ |- _ => specialize (IH eq_refl) end.
  (* ty_var *)
  - match goal with Hm: mok _ _ _ _ |- _ => apply Hm end; auto.
  - apply ty_rec_intro; [rewrite <- rt_open; eauto | eapply indep_rt; eauto |].
    intros Hi; rewrite <- rt_open. match goal with IH: mode_has_incap' _ = true -> _ |- _ => eapply IH; eauto end.
  - rewrite rt_open; apply ty_rec_elim; [eauto|eapply indep_rt; eauto].
  - apply ty_var_and; eauto.
  - eapply ty_var_sub; eauto.
  - eapply ty_var_mut_top; eauto.
  (* subtyp *)
  - apply subtyp_top.
  - apply subtyp_bot.
  - apply subtyp_refl.
  - eapply subtyp_trans; eauto.
  - apply subtyp_and11.
  - apply subtyp_and12.
  - apply subtyp_and2; eauto.
  - apply subtyp_or11.
  - apply subtyp_or12.
  - apply subtyp_or2; eauto.
  - apply subtyp_fld; eauto.
  - apply subtyp_typ; intros x.
    + fresh_y (fv S1 \u fv S2 \u ctx_dom G \u ctx_fv G \u dom e \u fv_env e).
      rewrite <- (@rt_upd_open S2 sg y x 0), <- (@rt_upd_open S1 sg y x 0) by auto.
      apply H; auto. apply mok_upd_fresh; auto. apply eok_upd; auto.
    + fresh_y (fv T1 \u fv T2 \u ctx_dom G \u ctx_fv G \u dom e \u fv_env e).
      rewrite <- (@rt_upd_open T1 sg y x 0), <- (@rt_upd_open T2 sg y x 0) by auto.
      apply H0; auto. apply mok_upd_fresh; auto. apply eok_upd; auto.
  - rewrite rt_open. eapply subtyp_sel2. match goal with IH: forall G' sg, _ |- _ => eapply IH; eauto end.
  - rewrite rt_open. eapply subtyp_sel1. match goal with IH: forall G' sg, _ |- _ => eapply IH; eauto end.
  - apply subtyp_fun with (L := ctx_dom G'); eauto. intros x Hx.
    fresh_y (L \u fv S2 \u fv T1 \u fv T2 \u ctx_dom G \u ctx_fv G \u dom e \u fv_env e).
    rewrite <- (@rt_upd_open T1 sg y x 0), <- (@rt_upd_open T2 sg y x 0) by auto.
    rewrite <- (@rt_upd_fresh S2 sg y x) by auto.
    apply H0; auto. apply mok_push; auto. apply eok_upd; auto.
  - apply subtyp_met with (L := ctx_dom G'); eauto.
    + intros x Hx.
      fresh_y (L \u fv TC1 \u fv TC2 \u fv TZ2 \u ctx_dom G \u ctx_fv G \u dom e \u fv_env e).
      rewrite <- (@rt_upd_open TC2 sg y x 0), <- (@rt_upd_open TC1 sg y x 0) by auto.
      rewrite <- (@rt_upd_fresh TZ2 sg y x) by auto.
      apply H0; auto. apply mok_push; auto. apply eok_upd; auto.
    + intros Hs Hi. eapply indep_rt; eauto. apply t; auto. eapply indep_rt_inv; eauto.
    + intros x Hx y Hyx Hy.
      fresh_y (L \u fv TC1 \u fv TC2 \u fv TZ2 \u fv TR1 \u fv TR2 \u ctx_dom G \u ctx_fv G \u dom e \u fv_env e).
      rename y0 into a. rename Hy0 into Ha.
      fresh_y (L \u fv TC1 \u fv TC2 \u fv TZ2 \u fv TR1 \u fv TR2 \u ctx_dom G \u ctx_fv G \u dom e \u fv_env e \u \{a}).
      rename y0 into b. rename Hy0 into Hb.
      rewrite <- (@rt_upd2_openmet TR1 sg a b x y), <- (@rt_upd2_openmet TR2 sg a b x y) by auto.
      assert (E1: rt sg TZ2 = rt (upd sg a x) TZ2) by (rewrite rt_upd_fresh; auto).
      assert (E2: open x (rt sg TC2) = rt (upd (upd sg a x) b y) (open a TC2)).
      { rewrite rt_open, upd_neq, upd_eq by auto. rewrite rt_upd_fresh, rt_upd_fresh; auto. }
      rewrite E1, E2.
      apply H1; auto.
      * apply mok_push; [apply mok_push; auto| | |]; simpl; auto.
      * apply eok_upd; auto. apply eok_upd; auto.
  - apply subtyp_tyq. eapply tyq_rt; eauto.
  - apply subtyp_typ_and.
  - apply subtyp_dist.
  - apply subtyp_nocap_bnd.
  - apply subtyp_nocap_typ.
  - apply subtyp_nocap_fld.
  - apply subtyp_nocap_met.
  - apply subtyp_nocap_fun; auto.
  - apply subtyp_nocap_mut_top_boundless; auto.
  - apply subtyp_nocap_mut_top_complement; auto.
  - apply subtyp_nocap_mut_bot; auto.
  - apply subtyp_mut_top; auto.
  (* incap *)
  - apply ty_incap_top.
  - apply ty_incap_bot.
  - apply ty_incap_typ.
  - apply ty_incap_cap.
  - apply ty_incap_met.
  - apply ty_incap_fld.
  - eapply ty_incap_sel.
    + match goal with IH: forall G' sg, mok _ _ _ _ -> _ -> _ ⁏ _ ⊢ _ ∶ _ |- _ => eapply IH; eauto end.
    + rewrite <- rt_open. eauto.
  - apply ty_incap_rec.
  - apply ty_incap_and; eauto.
  - apply ty_incap_or; eauto.
  - apply ty_incap_fun; auto.
  - apply ty_incap_nocap; eauto.
Qed.
End Morph1.

Lemma rt_id_rec: (forall T, rt (fun v => v) T = T) /\ (forall D, rd (fun v => v) D = D).
Proof. apply typ_dec_mut; intros; simpl; f_equal; auto; match goal with |- ra _ ?a = ?a => destruct a; auto end. Qed.
Lemma rt_id: forall T, rt (fun v => v) T = T.
Proof. apply rt_id_rec. Qed.

Section Morph1b.
Context {typing_mode: Mode}.
Context (e et: renv).

Lemma morph_var: forall G (x: var) T G' sg, G⁏e ⊢ x ∶ T -> mok et G G' sg -> eok e et sg -> G'⁏et ⊢ sg x ∶ rt sg T.
Proof. intros. eapply (proj1 (morph1 et)); eauto. Qed.
Lemma morph_sub: forall G S T G' sg, G⁏e ⊢ S <: T -> mok et G G' sg -> eok e et sg -> G'⁏et ⊢ rt sg S <: rt sg T.
Proof. intros. eapply (proj1 (proj2 (morph1 et))); eauto. Qed.
Lemma morph_icp: forall G S T G' sg, G⁏e ⊢ S ∶icp T -> mok et G G' sg -> eok e et sg -> G'⁏et ⊢ rt sg S ∶icp rt sg T.
Proof. intros. eapply (proj2 (proj2 (morph1 et))); eauto. Qed.

Lemma morph_cpb: forall C G Go e0 S T, ty_capbnd typing_mode C G Go e0 S T -> e0 = e -> forall G' sg, mok et G G' sg -> eok e et sg ->
  G'⁏et ⊢ rt sg S ∶cpb⟦C⟧ rt sg T.
Proof.
  introv H; induction H; intros; subst; simpl; try solve [constructor; eauto].
  - eapply ty_capbnd_sel.
    + forwards Hv: morph_var H H2 H3. simpl in Hv. eauto.
    + rewrite <- rt_open. eauto.
Qed.

Lemma morph_vpa: forall x G T U G' sg, G⁏e ⊢ x ▷ T ⟶ U -> mok et G G' sg -> eok e et sg ->
  G'⁏et ⊢ sg x ▷ rt sg T ⟶ rt sg U.
Proof.
  introv H Hm He. unfold viewpoint_adapt in *.
  destruct (mode_viewpoint_adaptation' typing_mode); [subst; auto|].
  inverts H as H1 H2. simpl.
  apply viewpoint_adapt_cap_strip_combine.
  - eapply morph_icp; eauto.
  - eapply morph_cpb; eauto.
Qed.
End Morph1b.

Section Subst.
Context {typing_mode: Mode}.
Context (e: renv).

Lemma mok_id_ext: forall G D, ext G D -> mok e G D (fun v => v).
Proof. introv H. intros y U Hb D' HD. rewrite rt_id. apply ty_var_var. apply (ext_binds (ext_trans H HD)); auto. Qed.

Lemma weaken_var: forall G D (x: var) T, G⁏e ⊢ x ∶ T -> ext G D -> D⁏e ⊢ x ∶ T.
Proof. introv H He. forwards Hx: morph_var H (mok_id_ext He) (@eok_id e). rewrite rt_id in Hx. auto. Qed.

Lemma weaken_sub: forall G D S T, G⁏e ⊢ S <: T -> ext G D -> D⁏e ⊢ S <: T.
Proof. introv H He. forwards Hx: morph_sub H (mok_id_ext He) (@eok_id e). rewrite !rt_id in Hx. auto. Qed.

Lemma mok_subst1: forall G x vk U a, G⁏e ⊢ a ∶ U -> x \notin ctx_dom G -> x \notin ctx_fv G -> x \notin fv U ->
  mok e (G § x / vk ~ U) G (upd (fun v => v) x a).
Proof.
  introv Ha Hd Hf Hu. intros v U' Hb D HD. inverts Hb.
  - rewrite upd_eq, rt_upd_fresh, rt_id; auto. eapply weaken_var; eauto.
  - rewrite upd_neq, rt_upd_fresh, rt_id; auto.
    + apply ty_var_var. eapply ext_binds; eauto.
    + intro. apply Hf. eapply binds_fv; eauto.
Qed.
End Subst.

Section Subst2.
Context {typing_mode: Mode}.
Context (e: renv).

Lemma mok_subst2: forall G x y TZ TC a r, G⁏e ⊢ a ∶ TZ -> G⁏e ⊢ r ∶ open a TC -> x <> y ->
  x \notin ctx_dom G -> x \notin ctx_fv G -> x \notin fv TZ -> x \notin fv TC ->
  y \notin ctx_dom G -> y \notin ctx_fv G -> y \notin fv TZ -> y \notin fv TC ->
  mok e (G § x / v_par ~ TZ § y / v_recv ~ open x TC) G (upd (upd (fun v => v) x a) y r).
Proof.
  intros G x y TZ TC a r Ha Hr Hxy Hxd Hxf Hxz Hxc Hyd Hyf Hyz Hyc. intros v U' Hb D HD. inverts Hb.
  - rewrite upd_eq, rt_open, upd_neq, upd_eq by auto. rewrite rt_upd_fresh, rt_upd_fresh, rt_id; auto.
    eapply weaken_var; eauto.
  - match goal with H: ctx_binds _ _ (_ § _ / _ ~ _) |- _ => inverts H end.
    + rewrite upd_neq, upd_eq by auto. rewrite rt_upd_fresh, rt_upd_fresh, rt_id; auto. eapply weaken_var; eauto.
    + rewrite upd_neq, upd_neq by auto. rewrite rt_upd_fresh, rt_upd_fresh, rt_id.
      * apply ty_var_var. eapply ext_binds; eauto.
      * intro. apply Hxf. eapply binds_fv; eauto.
      * intro. apply Hyf. eapply binds_fv; eauto.
Qed.
End Subst2.

(* ---------- D11 ---------- *)

Lemma rtrm_agree_rec:
  (forall t s1 s2, (forall v, v \in fv_trm t -> s1 v = s2 v) -> rtrm s1 t = rtrm s2 t) /\
  (forall l s1 s2, (forall v, v \in fv_lit l -> s1 v = s2 v) -> rlit s1 l = rlit s2 l) /\
  (forall d s1 s2, (forall v, v \in fv_def d -> s1 v = s2 v) -> rdef s1 d = rdef s2 d) /\
  (forall ds s1 s2, (forall v, v \in fv_defs ds -> s1 v = s2 v) -> rdefs s1 ds = rdefs s2 ds).
Proof.
  apply trm_all_mut; intros; simpl in *; f_equal;
  try (apply ra_agree; intros; match goal with H: forall v, _ -> _ |- _ => apply H; simpl; auto end; fail);
  try (apply rt_agree; intros; match goal with H: forall v, _ -> _ |- _ => apply H; simpl; auto end; fail);
  try (match goal with IH: forall s1 s2, _ -> _ = _ |- _ = _ => apply IH; intros;
       match goal with H: forall v, _ -> _ |- _ => apply H; simpl; auto end end).
  all: reflexivity.
Qed.

Lemma rtrm_upd_fresh: forall t s y x, y \notin fv_trm t -> rtrm (upd s y x) t = rtrm s t.
Proof. intros. apply (proj1 rtrm_agree_rec). intros v Hv. apply upd_neq. intro; subst; auto. Qed.
Lemma rdefs_upd_fresh: forall ds s y x, y \notin fv_defs ds -> rdefs (upd s y x) ds = rdefs s ds.
Proof. intros. apply (proj2 (proj2 (proj2 rtrm_agree_rec))). intros v Hv. apply upd_neq. intro; subst; auto. Qed.

Lemma rdef_label: forall s d, label_of (rdef s d) = label_of d.
Proof. intros s []; reflexivity. Qed.

Lemma get_def_r: forall s l ds, get_def l (rdefs s ds) = option_map (rdef s) (get_def l ds).
Proof.
  intros s l ds; induction ds; simpl; auto.
  rewrite rdef_label. case_if; auto.
Qed.

Lemma defs_hasnt_r: forall s ds l, defs_hasnt ds l -> defs_hasnt (rdefs s ds) l.
Proof. unfold defs_hasnt; intros. rewrite get_def_r, H; auto. Qed.

Lemma vis_dom: forall G y, ctx_vis G y -> y \in ctx_dom G.
Proof. introv H; induction H; simpl; auto. Qed.

Definition vok (G G': ctx) (s: var -> var) := forall y, ctx_vis G y -> ctx_vis G' (s y).

Lemma vok_push: forall G G' s y x vk T T', vok G G' s -> x \notin ctx_dom G' ->
  vok (G § y / vk ~ T) (G' § x / vk ~ T') (upd s y x).
Proof.
  introv H Hx. intros v Hv. inverts Hv.
  - rewrite upd_eq. constructor.
  - rewrite upd_neq; auto. apply ctx_vis_n; auto.
    intro Heq. apply Hx. rewrite <- Heq. apply vis_dom; auto.
Qed.

Lemma vok_hide: forall G G' s, vok (ctx_hide G) G' s.
Proof. intros G G' s y H. inverts H. Qed.

Lemma vok_upd_fresh: forall G G' s y x, vok G G' s -> y \notin ctx_dom G -> vok G G' (upd s y x).
Proof. introv H Hy. intros v Hv. rewrite upd_neq; auto. intro; subst. apply Hy, vis_dom; auto. Qed.

Scheme tt_mut := Induction for ty_trm Sort Prop
with tl_mut := Induction for ty_lit Sort Prop
with td_mut := Induction for ty_def Sort Prop
with tds_mut := Induction for ty_defs Sort Prop.
Combined Scheme ttld_mut from tt_mut, tl_mut, td_mut, tds_mut.

Definition fv_oc (Go: objctx) : vars :=
  match Go with objctx_empty => \{} | objctx_lit x T => \{x} \u fv T | objctx_heap y T => \{y} \u fv T end.

Lemma rt_upd2_fresh: forall (T: typ) s a b x y, a \notin fv T -> b \notin fv T ->
  rt (upd (upd s a x) b y) T = rt s T.
Proof. intros. rewrite rt_upd_fresh, rt_upd_fresh; auto. Qed.

Lemma rt_upd2_open_a: forall (T: typ) s a b x y, a <> b -> a \notin fv T -> b \notin fv T ->
  rt (upd (upd s a x) b y) (open a T) = open x (rt s T).
Proof. intros. rewrite rt_open, upd_neq, upd_eq, rt_upd2_fresh; auto. Qed.

Lemma rt_upd2_open_b: forall (T: typ) s a b x y, a \notin fv T -> b \notin fv T ->
  rt (upd (upd s a x) b y) (open b T) = open y (rt s T).
Proof. intros. rewrite rt_open, upd_eq, rt_upd2_fresh; auto. Qed.

Lemma rt_upd2_open_z: forall (T: typ) s a b x y z, z <> a -> z <> b -> a \notin fv T -> b \notin fv T ->
  rt (upd (upd s a x) b y) (open z T) = open (s z) (rt s T).
Proof. intros. rewrite rt_open, upd_neq, upd_neq, rt_upd2_fresh; auto. Qed.

Section MetCtx.
Context {typing_mode: Mode}.
Context (e: renv).

Lemma okm_met: forall G G' Go s a b x y TZ TC,
  mok e (ctx_obj G Go) (ctx_obj G' (roc s Go)) s -> vok (ctx_obj G Go) (ctx_obj G' (roc s Go)) s ->
  a \notin ctx_dom (ctx_obj G Go) \u ctx_fv (ctx_obj G Go) \u fv TZ \u fv TC \u fv_oc Go ->
  b \notin ctx_dom (ctx_obj G Go) \u ctx_fv (ctx_obj G Go) \u fv TZ \u fv TC \u fv_oc Go \u \{a} ->
  x \notin ctx_dom (ctx_obj G' (roc s Go)) -> y <> x -> y \notin ctx_dom (ctx_obj G' (roc s Go)) ->
  mok e (ctx_obj_met typing_mode G Go a TZ b TC)
        (ctx_obj_met typing_mode G' (roc s Go) x (rt s TZ) y (rt s TC)) (upd (upd s a x) b y) /\
  vok (ctx_obj_met typing_mode G Go a TZ b TC)
        (ctx_obj_met typing_mode G' (roc s Go) x (rt s TZ) y (rt s TC)) (upd (upd s a x) b y).
Proof.
  introv Hm Hv Ha Hb Hx Hyx Hy.
  assert (HTZ: rt s TZ = rt (upd s a x) TZ) by (rewrite rt_upd_fresh; auto).
  assert (Hba: b <> a) by auto.
  assert (Hm0: mok e (vis_hide typing_mode (ctx_obj G Go)) (vis_hide typing_mode (ctx_obj G' (roc s Go))) s)
    by (destruct (mode_visibility' typing_mode); auto using mok_hide).
  assert (Hv0: vok (vis_hide typing_mode (ctx_obj G Go)) (vis_hide typing_mode (ctx_obj G' (roc s Go))) s)
    by (destruct (mode_visibility' typing_mode); auto using vok_hide).
  assert (Hd0: forall G0, ctx_dom (vis_hide typing_mode G0) = ctx_dom G0)
    by (intros; destruct (mode_visibility' typing_mode); auto).
  assert (Hf0: forall G0, ctx_fv (vis_hide typing_mode G0) = ctx_fv G0)
    by (intros; destruct (mode_visibility' typing_mode); auto).
  (* generic two pushes *)
  assert (Gen: forall TC0 TC0', TC0' = rt (upd (upd s a x) b y) TC0 -> a \notin ctx_fv (ctx_obj G Go) ->
     mok e (vis_hide typing_mode (ctx_obj G Go) § a / v_par ~ TZ § b / v_recv ~ TC0)
           (vis_hide typing_mode (ctx_obj G' (roc s Go)) § x / v_par ~ rt s TZ § y / v_recv ~ TC0')
           (upd (upd s a x) b y) /\
     vok (vis_hide typing_mode (ctx_obj G Go) § a / v_par ~ TZ § b / v_recv ~ TC0)
           (vis_hide typing_mode (ctx_obj G' (roc s Go)) § x / v_par ~ rt s TZ § y / v_recv ~ TC0')
           (upd (upd s a x) b y)).
  { intros TC0 TC0' -> Hfa. rewrite HTZ. split.
    - apply mok_push; simpl; try rewrite Hd0; try rewrite Hf0; auto.
      apply mok_push; try rewrite Hd0; try rewrite Hf0; auto.
    - apply vok_push; simpl; try rewrite Hd0; auto. apply vok_push; try rewrite Hd0; auto. }
  unfold ctx_obj_met; destruct Go as [|z T|z T]; simpl in *.
  - apply Gen; auto. rewrite rt_upd2_open_a; auto.
  - apply Gen; auto. simpl. rewrite rt_upd2_open_a, rt_upd2_open_z, rt_upd2_open_b; auto.
  - apply Gen; auto. simpl. rewrite rt_upd2_open_a, rt_upd2_open_z, rt_upd2_open_b; auto.
Qed.
End MetCtx.

Section Morph2.
Context {typing_mode: Mode}.
Context (et: renv).

Ltac fresh_y L := let y := fresh "y" in let Hy := fresh "Hy" in destruct (var_fresh L) as [y Hy].

Lemma rtrm_upd_open: forall t s y x n, y \notin fv_trm t ->
  rtrm (upd s y x) (open_rec_trm n y t) = open_rec_trm n x (rtrm s t).
Proof. intros. rewrite (proj1 rtrm_open_rec), upd_eq, rtrm_upd_fresh; auto. Qed.
Lemma rdefs_upd_open: forall ds s y x n, y \notin fv_defs ds ->
  rdefs (upd s y x) (open_rec_defs n y ds) = open_rec_defs n x (rdefs s ds).
Proof. intros. rewrite (proj2 (proj2 (proj2 rtrm_open_rec))), upd_eq, rdefs_upd_fresh; auto. Qed.

Ltac renh := match goal with Hm: mok _ ?G0 ?G1 ?s, Hv: vok ?G0 ?G1 ?s, He: eok _ _ ?s |- _ =>
  repeat match goal with H: @obj_typing var _ G0 _ _ _ _ |- _ =>
           let Hn := fresh "R" in pose proof (morph_var H Hm He) as Hn; simpl in Hn; clear H end;
  repeat match goal with H: @subtyping _ G0 _ _ _ _ |- _ =>
           let Hn := fresh "R" in pose proof (morph_sub H Hm He) as Hn; simpl in Hn; clear H end;
  repeat match goal with H: _ -> ctx_vis G0 ?x |- _ =>
           let Hn := fresh "V" in
           assert (Hn: mode_visibility' typing_mode = mode_visibility_hide_method -> ctx_vis G1 (s x))
             by (intro; apply Hv; auto); clear H end
 end.

Lemma rtrm_upd2_openmet: forall t s a b x y, a <> b -> a \notin fv_trm t -> b \notin fv_trm t ->
  rtrm (upd (upd s a x) b y) (open a (open_rec 1 b t)) = open x (open_rec 1 y (rtrm s t)).
Proof.
  intros. unfold open. rewrite !(proj1 rtrm_open_rec), upd_neq, upd_eq, upd_eq by auto.
  rewrite rtrm_upd_fresh, rtrm_upd_fresh; auto.
Qed.

Lemma morph2:
 (forall G Go e0 t T, ty_trm typing_mode G Go e0 t T -> forall G' sg,
    mok et G G' sg -> vok G G' sg -> eok e0 et sg -> G'⁏et ⊢ rtrm sg t ∶ rt sg T) /\
 (forall G Go e0 l T, ty_lit typing_mode G Go e0 l T -> forall G' sg,
    mok et G G' sg -> vok G G' sg -> eok e0 et sg -> G'⁏et ⊢ rlit sg l ∶ rt sg T) /\
 (forall G Go e0 d D, ty_def typing_mode G Go e0 d D -> forall G' sg,
    mok et (ctx_obj G Go) (ctx_obj G' (roc sg Go)) sg -> vok (ctx_obj G Go) (ctx_obj G' (roc sg Go)) sg ->
    eok e0 et sg -> G' §§ roc sg Go ⁏et ⊢ rdef sg d ∶d rd sg D) /\
 (forall G Go e0 ds T, ty_defs typing_mode G Go e0 ds T -> forall G' sg,
    mok et (ctx_obj G Go) (ctx_obj G' (roc sg Go)) sg -> vok (ctx_obj G Go) (ctx_obj G' (roc sg Go)) sg ->
    eok e0 et sg -> G' §§ roc sg Go ⁏et ⊢ rdefs sg ds ∶ rt sg T).
Proof.
  apply ttld_mut; intros; subst; simpl in *;
  repeat match goal with IH: ?a = ?a -> _ |- _ => specialize (IH eq_refl) end.
  - renh. apply ty_trm_var; auto.
  - renh. rewrite rt_open. eapply ty_trm_apply; eauto.
  - eapply ty_trm_read; [intros Hv0; auto| |].
    + match goal with Hm: mok _ _ _ _, He: eok _ _ _ |- _ => forwards Hx: morph_var o Hm He end. simpl in Hx. eauto.
    + eapply morph_vpa; eauto.
  - eapply ty_trm_write; [| | intros Hmu; match goal with Hm: mok _ _ _ _, He: eok _ _ _ |- _ => forwards Hx: morph_var (o Hmu) Hm He end; simpl in Hx; exact Hx | |]; renh; eauto.
  - renh. rewrite !rt_open in *. eapply ty_trm_call; eauto. intros Hs; eapply indep_rt; eauto.
  - apply ty_trm_let with (L := ctx_dom G') (T := rt sg T); [eauto| intros x Hx].
    fresh_y (L \u fv_trm u \u fv U \u fv T \u ctx_dom G \u ctx_fv G \u dom e \u fv_env e).
    replace (open x (rtrm sg u)) with (rtrm (upd sg y x) (open y u)) by (apply rtrm_upd_open; auto).
    rewrite <- (@rt_upd_fresh U sg y x), <- (@rt_upd_fresh T sg y x) by auto.
    apply H0; auto; [apply mok_push| apply vok_push| apply eok_upd]; auto.
  - apply ty_trm_lit with (L := ctx_dom G') (T := rt sg T); [eauto| intros x Hx].
    fresh_y (L \u fv_trm u \u fv U \u fv T \u ctx_dom G \u ctx_fv G \u dom e \u fv_env e).
    replace (open x (rtrm sg u)) with (rtrm (upd sg y x) (open y u)) by (apply rtrm_upd_open; auto).
    rewrite <- (@rt_upd_fresh U sg y x), <- (@rt_upd_fresh T sg y x) by auto.
    apply H0; auto; [apply mok_push| apply vok_push| apply eok_upd]; auto.
  - renh. eapply ty_trm_sub; eauto.
  - apply ty_lit_fun with (L := ctx_dom G'); [auto| intros x Hx].
    fresh_y (L \u fv_trm t \u fv U \u fv T \u ctx_dom G \u ctx_fv G \u dom e \u fv_env e).
    replace (open x (rtrm sg t)) with (rtrm (upd sg y x) (open y t)) by (apply rtrm_upd_open; auto).
    rewrite <- (@rt_upd_open U sg y x 0), <- (@rt_upd_fresh T sg y x) by auto.
    apply H; auto; [apply mok_push| apply vok_push| apply eok_upd]; auto.
  - assert (Hgoal: G'⁏et ⊢ lit_obj (rt sg T) (rdefs sg ds) ∶ typ_objlit typing_mode (rt sg T)).
    { apply ty_lit_obj with (L := ctx_dom G'); [|eapply indep_rt; eauto]. intros x Hx.
      fresh_y (L \u fv_defs ds \u fv T \u ctx_dom G \u ctx_fv G \u dom e \u fv_env e).
      replace (open x (rdefs sg ds)) with (rdefs (upd sg y x) (open y ds)) by (apply rdefs_upd_open; auto).
      replace (open x (rt sg T)) with (rt (upd sg y x) (open y T)) by (apply rt_upd_open; auto).
      replace (objctx_lit x (rt sg T)) with (objctx_lit (upd sg y x y) (rt (upd sg y x) T))
        by (rewrite upd_eq, rt_upd_fresh; auto).
      apply H; auto.
      - rewrite <- rt_open. rewrite upd_eq. apply mok_push; auto.
      - rewrite upd_eq. apply vok_push; auto.
      - apply eok_upd; auto. }
    destruct (mode_objlit_refcaps' typing_mode); simpl in *; exact Hgoal.
  - apply ty_def_typ with (L := L \u fv T \u fv U \u dom e \u fv_env e). intros x Hx.
    fresh_y (L \u fv T \u fv U \u dom e \u fv_env e).
    rewrite <- (@rt_upd_open T sg y x 0), <- (@rt_upd_open U sg y x 0) by auto.
    eapply tyq_rt; [apply t; auto| apply eok_upd; auto].
  - apply ty_def_fld; [intros Hv; match goal with Hvk: vok _ _ _ |- _ => apply Hvk end; auto| eapply morph_var; eauto].
  - apply ty_def_met with (L := ctx_dom (G' §§& roc sg Go)). intros xz Hxz xc Hneq Hxc.
    fresh_y (L \u fv_trm t \u fv TR \u fv TZ \u fv TC \u ctx_dom (G §§& Go) \u ctx_fv (G §§& Go) \u fv_oc Go \u dom e \u fv_env e).
    rename y into a. rename Hy into Ha.
    fresh_y (L \u fv_trm t \u fv TR \u fv TZ \u fv TC \u ctx_dom (G §§& Go) \u ctx_fv (G §§& Go) \u fv_oc Go \u dom e \u fv_env e \u \{a}).
    rename y into b. rename Hy into Hb.
    replace (open xz (open_rec 1 xc (rtrm sg t))) with (rtrm (upd (upd sg a xz) b xc) (open a (open_rec 1 b t)))
      by (apply rtrm_upd2_openmet; auto).
    rewrite <- (@rt_upd2_openmet TR sg a b xz xc) by auto.
    forwards (Hmk&Hvk): (@okm_met _ et G G' Go sg a b xz xc TZ TC H0 H1); auto.
    apply H; auto. apply eok_upd; auto. apply eok_upd; auto.
  - apply ty_defs_one; eauto.
  - apply ty_defs_cons; eauto. rewrite rdef_label. apply defs_hasnt_r; auto.
Qed.
End Morph2.

(* ---------- D12 ---------- *)

Section Inv.
Context {typing_mode: Mode}.
Context (e: renv).

Lemma inv_var: forall G t T, G⁏e ⊢ t ∶ T -> forall x, t = trm_var (avar_f x) ->
  exists T0, vis_var typing_mode G x /\ G⁏e ⊢ x ∶ T0 /\ G⁏e ⊢ T0 <: T.
Proof.
  introv H; remember objctx_empty as Go; remember e as e0; induction H; intros; subst; try discriminate.
  - inverts H1. eauto 6 using subtyp_refl.
  - forwards (T0&?&?&?): IHty_trm; eauto. exists T0; splits; eauto using subtyp_trans.
Qed.

Ltac invgen IH := forwards: IH; eauto; repeat match goal with H: exists _, _ |- _ => destruct H end;
  repeat match goal with H: _ /\ _ |- _ => destruct H end.

Lemma inv_read: forall G t T, G⁏e ⊢ t ∶ T -> forall x a, t = trm_read (avar_f x) a ->
  exists S T' U, vis_var typing_mode G x /\ G⁏e ⊢ x ∶ typ_rcd (dec_fld a S T') /\
     G⁏e ⊢ x ▷ T' ⟶ U /\ G⁏e ⊢ U <: T.
Proof.
  introv H; remember objctx_empty as Go; remember e as e0; induction H; intros; subst; try discriminate.
  - inverts H2. exists S T U; splits; eauto using subtyp_refl.
  - forwards (S'&T'&U'&?&?&?&?): IHty_trm; eauto. exists S' T' U'; splits; eauto using subtyp_trans.
Qed.

Lemma inv_write: forall G t T, G⁏e ⊢ t ∶ T -> forall x a y, t = trm_write (avar_f x) a (avar_f y) ->
  exists S T', vis_var typing_mode G x /\ vis_var typing_mode G y /\ mut_var_writeable typing_mode G e x /\
     G⁏e ⊢ x ∶ typ_rcd (dec_fld a S T') /\ G⁏e ⊢ y ∶ S /\ G⁏e ⊢ T' <: T.
Proof.
  introv H; remember objctx_empty as Go; remember e as e0; induction H; intros; subst; try discriminate.
  - inverts H4. exists S T; splits; eauto using subtyp_refl.
  - forwards (S'&T'&?&?&?&?&?&?): IHty_trm; eauto. exists S' T'; splits; eauto using subtyp_trans.
Qed.

Lemma inv_call: forall G t T, G⁏e ⊢ t ∶ T -> forall x m y, t = trm_call (avar_f x) m (avar_f y) ->
  exists TC TZ TR, vis_var typing_mode G x /\ vis_var typing_mode G y /\
     G⁏e ⊢ x ∶ typ_rcd (dec_met m TC TZ TR) /\ G⁏e ⊢ y ∶ TZ /\
     (mode_has_sef typing_mode -> typ_indep_b 0 TC) /\ G⁏e ⊢ x ∶ (open y TC) /\
     G⁏e ⊢ open_met y x TR <: T.
Proof.
  introv H; remember objctx_empty as Go; remember e as e0; induction H; intros; subst; try discriminate.
  - inverts H5. exists TC TZ TR; splits; eauto using subtyp_refl.
  - forwards (TC'&TZ'&TR'&?&?&?&?&?&?&?): IHty_trm; eauto. exists TC' TZ' TR'; splits; eauto using subtyp_trans.
Qed.

Lemma inv_let: forall G t T, G⁏e ⊢ t ∶ T -> forall t1 t2, t = trm_let t1 t2 ->
  exists L T1 U, G⁏e ⊢ t1 ∶ T1 /\ (forall x, x \notin L -> G § x / v_let ~ T1 ⁏e ⊢ open x t2 ∶ U) /\
     G⁏e ⊢ U <: T.
Proof.
  introv H; remember objctx_empty as Go; remember e as e0; induction H; intros; subst; try discriminate.
  - inverts H2. exists L T U; splits; eauto using subtyp_refl.
  - forwards (L'&T1&U'&?&?&?): IHty_trm; eauto. exists L' T1 U'; splits; eauto using subtyp_trans.
Qed.

Lemma inv_lit: forall G t T, G⁏e ⊢ t ∶ T -> forall l t2, t = trm_lit l t2 ->
  exists L T1 U, G⁏e ⊢ l ∶ T1 /\ (forall x, x \notin L -> G § x / v_let ~ T1 ⁏e ⊢ open x t2 ∶ U) /\
     G⁏e ⊢ U <: T.
Proof.
  introv H; remember objctx_empty as Go; remember e as e0; induction H; intros; subst; try discriminate.
  - inverts H2. exists L T U; splits; eauto using subtyp_refl.
  - forwards (L'&T1&U'&?&?&?): IHty_trm; eauto. exists L' T1 U'; splits; eauto using subtyp_trans.
Qed.
End Inv.

(* ---------- D13 ---------- *)

Section CF.
Context {typing_mode: Mode}.
Context (Hm: sefm typing_mode).
Context (G: ctx).
Context (e: renv).
Context (HG: inert G).
Context (Hc: renv_corr G e).

Ltac gen_kill := match goal with
  | Hh: hyps _ _ _ ?x ?I, Hin: List.In ?h ?I |- _ =>
    let Hg := fresh in destruct (Hh _ Hin) as [[Hg|(?&?&?)]|Hg]; try discriminate;
    try (apply (prec_shape Hm HG) in Hg; destruct Hg as [(?&?&?)|[(?&?&?)|(?&?)]]; discriminate);
    try (destruct Hg as (?&?&?); discriminate)
  end.

Lemma prec_fld: forall x a S U, prec G x (typ_rcd (dec_fld a S U)) -> S = U.
Proof.
  introv H. forwards (R&Tb&ls&?&?&?&[Hd|(_&Hd)]): prec_rcd Hm HG H; inverts Hd; auto.
Qed.

Lemma hyps_fld: forall I T, seq G e I T -> forall a S U x, T = typ_rcd (dec_fld a S U) ->
  hyps G e noM x I -> exists F, prec G x (typ_rcd (dec_fld a F F)) /\ tsub G e S F /\ tsub G e F U.
Proof.
  introv H; induction H; introv HeqX Hh; subst; try discriminate.
  all: try solve [gen_kill].
  - forwards (S'&U'&Heq&HS&HU): tyq_rcd_fld_inv (tyq_sym H0). subst.
    destruct (Hh _ H) as [[Hg|(T'&Heq&_)]|(?&?&Heq)]; try discriminate.
    forwards ->: prec_fld Hg. exists U'; splits; auto; apply ts_tyq; auto. apply tyq_sym; auto.
  - eapply IHseq; eauto. eapply hyps_and; eauto. intros ? ? (?&?&?); discriminate.
  - inverts HeqX. destruct (Hh _ H) as [[Hg|(T'&Heq&_)]|(?&?&Heq)]; try discriminate.
    forwards ->: prec_fld Hg. eauto.
  - eapply IHseq2; eauto. apply hyps_cons; auto.
    destruct H as [(_&T1&T2&->)|(_&->)]; unfold noM; eauto.
Qed.

Lemma cf_fld: forall x a S U, G⁏e ⊢ x ∶ typ_rcd (dec_fld a S U) ->
  exists F, prec G x (typ_rcd (dec_fld a F F)) /\ tsub G e S F /\ tsub G e F U.
Proof.
  introv Ht. forwards (_&Hp): (proj1 (gen_to_tight Hm HG Hc)) Ht; eauto.
  inverts Hp as Hgs Hsq. eapply hyps_fld; eauto. apply gens_hyps; auto.
Qed.

Lemma hyps_met: forall I T, seq G e I T -> forall m TC TZ TR x, T = typ_rcd (dec_met m TC TZ TR) ->
  hyps G e noM x I -> exists D0, prec G x (typ_rcd D0) /\ mchain G e (typ_rcd D0) T.
Proof.
  introv H; induction H; introv HeqX Hh; subst; try discriminate.
  all: try solve [gen_kill].
  - forwards (m0&TC0&TZ0&TR0&HeqM): mchain_met_src (mc_tyq H0 (mc_refl G e _)); eauto. subst Y.
    destruct (Hh _ H) as [[Hg|(T'&Heq&_)]|(?&?&Heq)]; try discriminate.
    exists (dec_met m0 TC0 TZ0 TR0); split; auto. eapply mc_tyq; eauto.
  - eapply IHseq; eauto. eapply hyps_and; eauto. intros ? ? (?&?&?); discriminate.
  - inverts HeqX. forwards (?&?&?&?&->): mchain_met_src H0; eauto.
    destruct (Hh _ H) as [[Hg|(T'&Heq&_)]|(?&?&Heq)]; try discriminate. eauto.
  - eapply IHseq2; eauto. apply hyps_cons; auto.
    destruct H as [(_&T1&T2&->)|(_&->)]; unfold noM; eauto.
Qed.

Lemma cf_met: forall x m TC TZ TR, G⁏e ⊢ x ∶ typ_rcd (dec_met m TC TZ TR) ->
  exists D0, prec G x (typ_rcd D0) /\ mchain G e (typ_rcd D0) (typ_rcd (dec_met m TC TZ TR)).
Proof.
  introv Ht. forwards (_&Hp): (proj1 (gen_to_tight Hm HG Hc)) Ht; eauto.
  inverts Hp as Hgs Hsq. eapply hyps_met; eauto. apply gens_hyps; auto.
Qed.

Ltac fresh_y L := let y := fresh "y" in let Hy := fresh "Hy" in destruct (var_fresh L) as [y Hy].

Lemma chain_call: forall T1 T2, mchain G e T1 T2 -> forall m TC TZ TR, T2 = typ_rcd (dec_met m TC TZ TR) ->
  forall a r, G⁏e ⊢ a ∶ TZ -> G⁏e ⊢ r ∶ open a TC ->
  exists m0 TC0 TZ0 TR0, T1 = typ_rcd (dec_met m0 TC0 TZ0 TR0) /\ G⁏e ⊢ a ∶ TZ0 /\
    G⁏e ⊢ open a TC <: open a TC0 /\ G⁏e ⊢ open_met a r TR0 <: open_met a r TR.
Proof.
  introv H; induction H; introv HeqT Ha Hr; subst.
  - repeat eexists; eauto using subtyp_refl.
  - destruct (IHmchain _ _ _ _ eq_refl a r Ha Hr) as (mm&TC0&TZ0&TR0&Heq&Ha'&HC&HR). inverts Heq.
    destruct H as (L&HZ&HCs&Hsef&HRs).
    assert (Ha1: G⁏e ⊢ a ∶ TZ0) by auto.
    assert (Hr1: G⁏e ⊢ r ∶ open a TC0) by (eapply ty_var_sub; eauto).
    fresh_y (L \u ctx_dom G \u ctx_fv G \u fv TZ0 \u fv TC0 \u fv TC1 \u fv TR1 \u fv TR0 \u dom e \u fv_env e).
    rename y into x. rename Hy into Hx.
    fresh_y (L \u ctx_dom G \u ctx_fv G \u fv TZ0 \u fv TC0 \u fv TC1 \u fv TR1 \u fv TR0 \u dom e \u fv_env e \u \{x}).
    exists mm TC1 TZ1 TR1; splits; auto.
    + eapply ty_var_sub; eauto.
    + eapply subtyp_trans; [eauto|].
      forwards Hs: morph_sub (HCs x ltac:(auto)) (mok_subst1 (vk:=v_par) (x:=x) Ha1 ltac:(auto) ltac:(auto) ltac:(auto)) (@eok_upd e e (fun v => v) x a (@eok_id e) ltac:(auto) ltac:(auto)); auto.
      rewrite !rt_open, upd_eq, rt_upd_fresh, rt_upd_fresh, rt_id, rt_id in Hs; auto.
    + eapply subtyp_trans; [|eauto].
      forwards Hs: morph_sub (HRs x ltac:(auto) y ltac:(auto) ltac:(auto)) (@mok_subst2 _ e G x y TZ0 TC0 a r Ha1 Hr1 ltac:(auto) ltac:(auto) ltac:(auto) ltac:(auto) ltac:(auto) ltac:(auto) ltac:(auto) ltac:(auto) ltac:(auto))
        (@eok_upd e e _ y r (@eok_upd e e (fun v => v) x a (@eok_id e) ltac:(auto) ltac:(auto)) ltac:(auto) ltac:(auto)); auto.
      rewrite !rt_upd2_openmet in Hs; auto. rewrite !rt_id in Hs; auto.
  - destruct (IHmchain _ _ _ _ eq_refl a r Ha Hr) as (mm&TC0&TZ0&TR0&Heq&Ha'&HC&HR). subst.
    inversion H; subst; tyq_kill.
    exists mm t11 t12 t13; splits; auto.
    + eapply ty_var_sub; eauto. apply subtyp_tyq. apply tyq_sym; auto.
    + eapply subtyp_trans; [eauto|]. apply subtyp_tyq. apply tyq_sym; use_tyq_hyp.
    + eapply subtyp_trans; [|eauto]. apply subtyp_tyq. match goal with Hq: forall _ _ : var, _ |- _ => apply Hq end.
Qed.
End CF.

(* ---------- D14 ---------- *)

Definition gincl (G G': ctx) := forall x T, ctx_binds x T G -> ctx_binds x T G'.
Definition eincl (e e': renv) := forall v w, binds v w e -> binds v w e'.

Lemma tyq_var_mono: forall e x y, tyq_var e x y -> forall e', eincl e e' -> tyq_var e' x y.
Proof.
  introv H; induction H; intros e' He.
  - apply tyq_var_refl.
  - apply tyq_var_binds; auto.
  - apply tyq_var_sym; auto.
  - eapply tyq_var_trans; eauto.
Qed.

Lemma prec_mono: forall G x T, prec G x T -> forall G', gincl G G' -> prec G' x T.
Proof. introv H; induction H; intros; eauto using prec. Qed.

Lemma Vs_mono: forall G e G' e', gincl G G' -> eincl e e' ->
  forall x L y, Vs G e x L y -> Vs G' e' x L y.
Proof.
  introv Hg He Hv. apply Hv. intros x0 L0 y0 (x'&S&U&Hal&Hp&Hb).
  apply Vs_fold. exists x' S U; splits.
  - destruct Hal as [->|(Hn&Hq)]; auto. right; split; auto. eapply tyq_var_mono; eauto.
  - eapply prec_mono; eauto.
  - auto.
Qed.

Lemma bm_ctx_mono: forall G e G' e' T, gincl G G' -> eincl e e' -> bm (Vs G e) T -> bm (Vs G' e') T.
Proof. introv Hg He Hb. eapply bm_mono; [|eauto]. intros; eapply Vs_mono; eauto. Qed.

Lemma ro_ok_mono: forall G e G' e' r, gincl G G' -> eincl e e' -> ro_ok G e r -> ro_ok G' e' r.
Proof. introv Hg He (R&Tb&Hb&Hro). exists R Tb; split; auto. intros p; eapply bm_ctx_mono; eauto. Qed.

Lemma ext_gincl: forall G G', ext G G' -> gincl G G'.
Proof. intros G G' H x T Hb. eapply ext_binds; eauto. Qed.

Lemma av_open: forall v n x a, avar_f v = open_rec n x a -> v = x \/ a = avar_f v.
Proof. intros v n x [i|y] H; simpl in H; [case_if in H; inverts H; auto| inverts H; auto]. Qed.

Ltac tfo_av := match goal with H: avar_f _ = _ |- _ =>
  destruct (@av_open _ _ _ _ H) as [?|?]; subst; [left; reflexivity| right; constructor] end.

Lemma tfree_open_rec:
  (forall t v n x, tfree_trm v (open_rec_trm n x t) -> v = x \/ tfree_trm v t) /\
  (forall l v n x, tfree_lit v (open_rec_lit n x l) -> v = x \/ tfree_lit v l) /\
  (forall d v n x, tfree_def v (open_rec_def n x d) -> v = x \/ tfree_def v d) /\
  (forall ds v n x, tfree_defs v (open_rec_defs n x ds) -> v = x \/ tfree_defs v ds).
Proof.
  apply trm_all_mut; intros; simpl in *.
  - inversion H; subst. tfo_av.
  - inversion H; subst. tfo_av.
  - inversion H; subst.
    + match goal with Hq: avar_f _ = _ |- _ => destruct (@av_open _ _ _ _ Hq) as [?|?]; subst; [left; auto| right; apply tfree_trm_apply_l] end.
    + match goal with Hq: avar_f _ = _ |- _ => destruct (@av_open _ _ _ _ Hq) as [?|?]; subst; [left; auto| right; apply tfree_trm_apply_r] end.
  - inversion H1; subst.
    + destruct (H _ _ _ ltac:(eassumption)); [left; auto| right; apply tfree_trm_let_l; auto].
    + destruct (H0 _ _ _ ltac:(eassumption)); [left; auto| right; apply tfree_trm_let_r; auto].
  - inversion H1; subst.
    + destruct (H _ _ _ ltac:(eassumption)); [left; auto| right; apply tfree_trm_lit_l; auto].
    + destruct (H0 _ _ _ ltac:(eassumption)); [left; auto| right; apply tfree_trm_lit_r; auto].
  - inversion H; subst.
    + match goal with Hq: avar_f _ = _ |- _ => destruct (@av_open _ _ _ _ Hq) as [?|?]; subst; [left; auto| right; apply tfree_trm_write_l] end.
    + match goal with Hq: avar_f _ = _ |- _ => destruct (@av_open _ _ _ _ Hq) as [?|?]; subst; [left; auto| right; apply tfree_trm_write_r] end.
  - inversion H; subst.
    + match goal with Hq: avar_f _ = _ |- _ => destruct (@av_open _ _ _ _ Hq) as [?|?]; subst; [left; auto| right; apply tfree_trm_call_l] end.
    + match goal with Hq: avar_f _ = _ |- _ => destruct (@av_open _ _ _ _ Hq) as [?|?]; subst; [left; auto| right; apply tfree_trm_call_r] end.
  - inversion H0; subst. destruct (H _ _ _ ltac:(eassumption)); [left; auto| right; apply tfree_lit_fun; auto].
  - inversion H0; subst. destruct (H _ _ _ ltac:(eassumption)); [left; auto| right; apply tfree_lit_obj; auto].
  - inversion H.
  - inversion H; subst. tfo_av.
  - inversion H0; subst. destruct (H _ _ _ ltac:(eassumption)); [left; auto| right; apply tfree_def_met; auto].
  - inversion H.
  - inversion H1; subst.
    + destruct (H _ _ _ ltac:(eassumption)); [left; auto| right; apply tfree_defs_cons_l; auto].
    + destruct (H0 _ _ _ ltac:(eassumption)); [left; auto| right; apply tfree_defs_cons_r; auto].
Qed.

Scheme tft_mut := Induction for tfree_trm Sort Prop
with tfl_mut := Induction for tfree_lit Sort Prop
with tfd_mut := Induction for tfree_def Sort Prop
with tfds_mut := Induction for tfree_defs Sort Prop.
Combined Scheme tf_mut from tft_mut, tfl_mut, tfd_mut, tfds_mut.

Lemma tfree_open_rev_rec:
  (forall v t, tfree_trm v t -> forall n x, tfree_trm v (open_rec_trm n x t)) /\
  (forall v l, tfree_lit v l -> forall n x, tfree_lit v (open_rec_lit n x l)) /\
  (forall v d, tfree_def v d -> forall n x, tfree_def v (open_rec_def n x d)) /\
  (forall v ds, tfree_defs v ds -> forall n x, tfree_defs v (open_rec_defs n x ds)).
Proof.
  apply tf_mut; intros; simpl.
  all: first [ constructor; auto; fail
             | apply tfree_trm_let_r; auto | apply tfree_trm_lit_r; auto | apply tfree_trm_apply_r
             | apply tfree_trm_write_r | apply tfree_trm_call_r | apply tfree_defs_cons_r; auto ].
Qed.

Lemma vis_push_inv: forall G x vk T v, ctx_vis (G § x / vk ~ T) v -> v <> x -> ctx_vis G v.
Proof. introv H Hn; inverts H; auto; false. Qed.

Section TfreeVis.
Context {typing_mode: Mode}.
Context (Hm: sefm typing_mode).

Ltac fin_vis Hv := first
  [ match goal with Hc: _ -> ctx_vis ?G ?v |- ctx_vis ?G ?v => apply Hc; exact Hv end
  | match goal with IH: forall v, _ v ?t -> ctx_vis ?G v, Ht: _ ?v ?t |- ctx_vis ?G ?v => apply IH; exact Ht end
  | match goal with IH: forall x, x \notin ?L -> forall v, _ v _ -> ctx_vis _ v, Ht: _ ?v ?u |- ctx_vis ?G ?v =>
      let z := fresh "z" in let Hz := fresh "Hz" in destruct (var_fresh (L \u \{v})) as [z Hz];
      eapply (@vis_push_inv _ z); [apply (IH z); [auto| first [apply (proj1 tfree_open_rev_rec); exact Ht
                                                         | apply (proj2 (proj2 (proj2 tfree_open_rev_rec))); exact Ht]] | auto] end ].

Lemma tfree_vis:
 (forall G Go e t T, ty_trm typing_mode G Go e t T -> forall v, tfree_trm v t -> ctx_vis G v) /\
 (forall G Go e l T, ty_lit typing_mode G Go e l T -> forall v, tfree_lit v l -> ctx_vis G v) /\
 (forall G Go e d D, ty_def typing_mode G Go e d D -> forall v, tfree_def v d -> ctx_vis (ctx_obj G Go) v) /\
 (forall G Go e ds T, ty_defs typing_mode G Go e ds T -> forall v, tfree_defs v ds -> ctx_vis (ctx_obj G Go) v).
Proof.
  assert (Hv: mode_visibility' typing_mode = mode_visibility_hide_method) by apply (sefm_vis Hm).
  apply ttld_mut; intros;
  match goal with Ht: _ ?v _ |- ctx_vis _ ?v => inversion Ht; subst end; simpl in *.
  all: try fin_vis Hv.
  - false. destruct (var_fresh (L \u \{v})) as [xz Hxz]. destruct (var_fresh (L \u \{v} \u \{xz})) as [xc Hxc].
    assert (Hvis: ctx_vis (ctx_obj_met typing_mode G Go xz TZ xc TC) v).
    { apply H; auto. apply (proj1 tfree_open_rev_rec). apply (proj1 tfree_open_rev_rec). auto. }
    unfold ctx_obj_met in Hvis; destruct Go; rewrite Hv in Hvis;
    repeat match goal with Hq: ctx_vis _ _ |- _ => inverts Hq end; auto.
  - inversion H3.
Qed.
End TfreeVis.

Lemma tfree_fv_rec:
  (forall v t, tfree_trm v t -> v \in fv_trm t) /\
  (forall v l, tfree_lit v l -> v \in fv_lit l) /\
  (forall v d, tfree_def v d -> v \in fv_def d) /\
  (forall v ds, tfree_defs v ds -> v \in fv_defs ds).
Proof. apply tf_mut; intros; simpl; repeat rewrite in_union; auto; try apply in_singleton_self. Qed.

Lemma tfree_stack_fv: forall v X, tfree_stack v X -> v \in stack_fv X.
Proof.
  introv H; induction H; simpl; rewrite in_union; auto.
  left. simpl. apply (proj1 tfree_fv_rec); auto.
Qed.

(* ---------- D15 ---------- *)

Lemma rtrm_id_rec:
  (forall t, rtrm (fun v => v) t = t) /\ (forall l, rlit (fun v => v) l = l) /\
  (forall d, rdef (fun v => v) d = d) /\ (forall ds, rdefs (fun v => v) ds = ds).
Proof.
  apply trm_all_mut; intros; simpl; f_equal; auto; try apply rt_id;
  try match goal with |- ra _ ?a = ?a => destruct a; auto end.
Qed.
Lemma rtrm_id: forall t, rtrm (fun v => v) t = t.
Proof. apply rtrm_id_rec. Qed.
Lemma rdefs_id: forall ds, rdefs (fun v => v) ds = ds.
Proof. apply rtrm_id_rec. Qed.
Lemma roc_id: forall Go, roc (fun v => v) Go = Go.
Proof. intros []; simpl; auto; rewrite rt_id; auto. Qed.

Inductive pext : ctx -> ctx -> Prop :=
| pext_refl G: pext G G
| pext_push G G' x vk T: pext G G' -> x \notin ctx_dom G' -> pext G (G' § x / vk ~ T).
#[export] Hint Constructors pext: core.

Lemma pext_ext: forall G G', pext G G' -> ext G G'.
Proof. introv H; induction H; eauto. Qed.

Lemma pext_vis: forall G G', pext G G' -> forall v, ctx_vis G v -> ctx_vis G' v.
Proof.
  introv H; induction H; intros v Hv; auto.
  apply ctx_vis_n; auto. intro; subst. apply H0. eapply ext_dom; [apply pext_ext; eauto|]. apply vis_dom; auto.
Qed.

Section Weak.
Context {typing_mode: Mode}.
Context (e: renv).

Lemma weaken_trm: forall G G' t T, G⁏e ⊢ t ∶ T -> pext G G' -> G'⁏e ⊢ t ∶ T.
Proof.
  introv Ht Hp.
  assert (Hm1: mok e G G' (fun v => v)) by (apply mok_id_ext; apply pext_ext; auto).
  assert (Hv1: vok G G' (fun v => v)) by (intros v Hv; eapply pext_vis; eauto).
  pose proof ((proj1 (morph2 e)) _ _ _ _ _ Ht _ _ Hm1 Hv1 (@eok_id e)) as H.
  rewrite rtrm_id, rt_id in H. auto.
Qed.

Lemma weaken_defs: forall G G' Go (ds: defs) T, G §§ Go ⁏e ⊢ ds ∶ T -> pext (ctx_obj G Go) (ctx_obj G' Go) ->
  G' §§ Go ⁏e ⊢ ds ∶ T.
Proof.
  introv Ht Hp.
  assert (Hm1: mok e (ctx_obj G Go) (ctx_obj G' (roc (fun v => v) Go)) (fun v => v))
    by (rewrite roc_id; apply mok_id_ext; apply pext_ext; auto).
  assert (Hv1: vok (ctx_obj G Go) (ctx_obj G' (roc (fun v => v) Go)) (fun v => v))
    by (rewrite roc_id; intros v Hv; eapply pext_vis; eauto).
  pose proof ((proj2 (proj2 (proj2 (morph2 e)))) _ _ _ _ _ Ht _ _ Hm1 Hv1 (@eok_id e)) as H.
  rewrite rdefs_id, rt_id, roc_id in H. auto.
Qed.

(* narrowing of the most recent binding *)
Lemma narrow_trm: forall G x vk S T t U, G § x / vk ~ T ⁏e ⊢ t ∶ U -> G⁏e ⊢ S <: T -> x \notin ctx_dom G ->
  G § x / vk ~ S ⁏e ⊢ t ∶ U.
Proof.
  introv Ht Hs Hx.
  assert (Hm1: mok e (G § x / vk ~ T) (G § x / vk ~ S) (fun v => v)).
  { intros y U' Hb D HD. rewrite rt_id. inverts Hb.
    + eapply ty_var_sub. apply ty_var_var. eapply ext_binds; eauto. apply ctx_binds_e.
      eapply weaken_sub; eauto. eapply ext_trans; [|eauto]. eauto.
    + apply ty_var_var. eapply ext_binds; eauto. apply ctx_binds_n; auto. }
  assert (Hv1: vok (G § x / vk ~ T) (G § x / vk ~ S) (fun v => v)).
  { intros v Hv. inverts Hv; [constructor| apply ctx_vis_n; auto]. }
  pose proof ((proj1 (morph2 e)) _ _ _ _ _ Ht _ _ Hm1 Hv1 (@eok_id e)) as H.
  rewrite rtrm_id, rt_id in H. auto.
Qed.

Lemma ty_stack_sub: forall G T X U, ty_stack G e T X U -> forall S, G⁏e ⊢ S <: T -> ty_stack G e S X U.
Proof.
  introv H; remember e as e0; induction H; intros S0 HS; subst.
  - apply ty_stack_nil. eapply subtyp_trans; eauto.
  - apply ty_stack_let with (L := L \u ctx_dom G) (T := T); auto.
    intros x Hx. apply narrow_trm with (T := S); auto.
Qed.

Lemma weaken_trm_push: forall G G' x vk S t T, G § x / vk ~ S ⁏e ⊢ t ∶ T -> pext G G' -> x \notin ctx_dom G' ->
  G' § x / vk ~ S ⁏e ⊢ t ∶ T.
Proof.
  introv Ht Hp Hx.
  assert (Hd: x \notin ctx_dom G) by (intro; apply Hx; eapply ext_dom; [apply pext_ext; eauto| auto]).
  assert (Hm1: mok e (G § x / vk ~ S) (G' § x / vk ~ S) (fun v => v)).
  { intros y U' Hb D HD. rewrite rt_id. apply ty_var_var. eapply ext_binds; eauto. inverts Hb.
    - apply ctx_binds_e.
    - apply ctx_binds_n; auto. apply (ext_binds (pext_ext Hp)); auto. }
  assert (Hv1: vok (G § x / vk ~ S) (G' § x / vk ~ S) (fun v => v)).
  { intros v Hv. inverts Hv; [constructor| apply ctx_vis_n; auto]. eapply pext_vis; eauto. }
  pose proof ((proj1 (morph2 e)) _ _ _ _ _ Ht _ _ Hm1 Hv1 (@eok_id e)) as H.
  rewrite rtrm_id, rt_id in H. auto.
Qed.

Lemma ty_stack_weaken: forall G T X U, ty_stack G e T X U -> forall G', pext G G' -> ty_stack G' e T X U.
Proof.
  introv H; remember e as e0; induction H; intros G' Hp; subst.
  - apply ty_stack_nil. eapply weaken_sub; eauto. apply pext_ext; auto.
  - apply ty_stack_let with (L := L \u ctx_dom G') (T := T); auto.
    intros x Hx. eapply weaken_trm_push; eauto.
Qed.
End Weak.

Section WeakE.
Context {typing_mode: Mode}.

Lemma eincl_eok: forall e e', eincl e e' -> eok e e' (fun v => v).
Proof. intros. apply eok_id_incl; auto. Qed.

Lemma wk_var: forall G G' e e' (x: var) T, G⁏e ⊢ x ∶ T -> pext G G' -> eincl e e' -> G'⁏e' ⊢ x ∶ T.
Proof.
  introv H Hp He. forwards Hx: morph_var H (mok_id_ext e' (pext_ext Hp)) (eincl_eok He). rewrite rt_id in Hx. auto.
Qed.

Lemma wk_sub: forall G G' e e' S T, G⁏e ⊢ S <: T -> pext G G' -> eincl e e' -> G'⁏e' ⊢ S <: T.
Proof.
  introv H Hp He. forwards Hx: morph_sub H (mok_id_ext e' (pext_ext Hp)) (eincl_eok He). rewrite !rt_id in Hx. auto.
Qed.

Lemma wk_trm: forall G G' e e' t T, G⁏e ⊢ t ∶ T -> pext G G' -> eincl e e' -> G'⁏e' ⊢ t ∶ T.
Proof.
  introv Ht Hp He.
  assert (Hv1: vok G G' (fun v => v)) by (intros v Hv; eapply pext_vis; eauto).
  pose proof ((proj1 (morph2 e')) _ _ _ _ _ Ht _ _ (mok_id_ext e' (pext_ext Hp)) Hv1 (eincl_eok He)) as H.
  rewrite rtrm_id, rt_id in H. auto.
Qed.

Lemma wk_defs: forall G G' e e' Go (ds: defs) T, G §§ Go ⁏e ⊢ ds ∶ T -> pext (ctx_obj G Go) (ctx_obj G' Go) ->
  eincl e e' -> G' §§ Go ⁏e' ⊢ ds ∶ T.
Proof.
  introv Ht Hp He.
  assert (Hm1: mok e' (ctx_obj G Go) (ctx_obj G' (roc (fun v => v) Go)) (fun v => v))
    by (rewrite roc_id; apply mok_id_ext; apply pext_ext; auto).
  assert (Hv1: vok (ctx_obj G Go) (ctx_obj G' (roc (fun v => v) Go)) (fun v => v))
    by (rewrite roc_id; intros v Hv; eapply pext_vis; eauto).
  pose proof ((proj2 (proj2 (proj2 (morph2 e')))) _ _ _ _ _ Ht _ _ Hm1 Hv1 (eincl_eok He)) as H.
  rewrite rdefs_id, rt_id, roc_id in H. auto.
Qed.

Lemma wk_trm_push: forall G G' e e' x vk S t T, G § x / vk ~ S ⁏e ⊢ t ∶ T -> pext G G' -> x \notin ctx_dom G' ->
  eincl e e' -> G' § x / vk ~ S ⁏e' ⊢ t ∶ T.
Proof.
  introv Ht Hp Hx He.
  assert (Hd: x \notin ctx_dom G) by (intro; apply Hx; eapply ext_dom; [apply pext_ext; eauto| auto]).
  assert (Hm1: mok e' (G § x / vk ~ S) (G' § x / vk ~ S) (fun v => v)).
  { intros y U' Hb D HD. rewrite rt_id. apply ty_var_var. eapply ext_binds; eauto. inverts Hb.
    - apply ctx_binds_e.
    - apply ctx_binds_n; auto. apply (ext_binds (pext_ext Hp)); auto. }
  assert (Hv1: vok (G § x / vk ~ S) (G' § x / vk ~ S) (fun v => v)).
  { intros v Hv. inverts Hv; [constructor| apply ctx_vis_n; auto]. eapply pext_vis; eauto. }
  pose proof ((proj1 (morph2 e')) _ _ _ _ _ Ht _ _ Hm1 Hv1 (eincl_eok He)) as H.
  rewrite rtrm_id, rt_id in H. auto.
Qed.

Lemma wk_stack: forall G e T X U, ty_stack G e T X U -> forall G' e', pext G G' -> eincl e e' -> ty_stack G' e' T X U.
Proof.
  introv H; induction H; intros G' e' Hp He.
  - apply ty_stack_nil. eapply wk_sub; eauto.
  - apply ty_stack_let with (L := L \u ctx_dom G') (T := T); auto.
    intros x Hx. eapply wk_trm_push; eauto.
Qed.
End WeakE.

(* ---------- D16 ---------- *)

Fixpoint conj (l: list typ) : typ :=
  match l with List.nil => typ_top | List.cons h l0 => typ_and h (conj l0) end.

Section Sound.
Context {typing_mode: Mode}.
Context (Hm: sefm typing_mode).
Context (G: ctx).
Context (e: renv).
Context (HG: inert G).

Lemma conj_in: forall I h, List.In h I -> G⁏e ⊢ conj I <: h.
Proof.
  induction I; intros h Hin; simpl in *; [contradiction|].
  destruct Hin as [<-|Hin]; [apply subtyp_and11| eapply subtyp_trans; [apply subtyp_and12| auto]].
Qed.

Lemma conj_incl: forall I I', incl_l I I' -> G⁏e ⊢ conj I' <: conj I.
Proof.
  induction I; intros I' Hi; simpl; [apply subtyp_top|].
  apply subtyp_and2; [apply conj_in; apply Hi; simpl; auto| apply IHI; intros h Hh; apply Hi; simpl; auto].
Qed.

Lemma sub_and_comm: forall A B, G⁏e ⊢ typ_and A B <: typ_and B A.
Proof. intros; apply subtyp_and2; [apply subtyp_and12| apply subtyp_and11]. Qed.

(* distributing a context over a union *)
Lemma sub_dist_ctx: forall C A B W, G⁏e ⊢ typ_and A C <: W -> G⁏e ⊢ typ_and B C <: W ->
  G⁏e ⊢ typ_and (typ_or A B) C <: W.
Proof.
  intros. eapply subtyp_trans; [apply sub_and_comm|].
  eapply subtyp_trans; [apply subtyp_dist|].
  apply subtyp_or2; (eapply subtyp_trans; [apply sub_and_comm| auto]).
Qed.

Lemma tcombo_sound: forall I L S0 T0, tcombo I L S0 T0 -> G⁏e ⊢ conj I <: typ_rcd (dec_typ L S0 T0).
Proof.
  introv H; induction H.
  - apply conj_in; auto.
  - eapply subtyp_trans; [apply subtyp_top| apply subtyp_mut_top; auto].
  - eapply subtyp_trans; [apply subtyp_and2; [exact IHtcombo1| exact IHtcombo2]| apply subtyp_typ_and].
Qed.

Lemma mchain_sound: forall T1 T2, mchain G e T1 T2 -> G⁏e ⊢ T1 <: T2.
Proof.
  introv H; induction H.
  - apply subtyp_refl.
  - eapply subtyp_trans; [|eauto]. destruct H as (L&?&?&?&?). eapply subtyp_met; eauto.
  - eapply subtyp_trans; [|eauto]. apply subtyp_tyq; auto.
Qed.

Lemma seq_sound: forall I W, seq G e I W -> G⁏e ⊢ conj I <: W.
Proof.
  introv H; induction H.
  - eapply subtyp_trans; [apply conj_in; eauto| apply subtyp_tyq; auto].
  - apply subtyp_top.
  - eapply subtyp_trans; [apply conj_in; eauto| apply subtyp_bot].
  - eapply subtyp_trans; [|eauto]. simpl. apply subtyp_and2; [|apply subtyp_and2].
    + eapply subtyp_trans; [apply conj_in; eauto| apply subtyp_and11].
    + eapply subtyp_trans; [apply conj_in; eauto| apply subtyp_and12].
    + apply subtyp_refl.
  - eapply subtyp_trans; [| apply sub_dist_ctx; [exact IHseq1| exact IHseq2]]. apply subtyp_and2; [apply conj_in; auto|apply subtyp_refl].
  - eapply subtyp_trans; [|exact IHseq]. simpl. apply subtyp_and2; [|apply subtyp_refl].
    eapply subtyp_trans; [apply conj_in; eauto| eapply subtyp_sel1; apply prec_gen; eauto].
  - simpl; apply subtyp_and2; auto.
  - eapply subtyp_trans; [eauto| apply subtyp_or11].
  - eapply subtyp_trans; [eauto| apply subtyp_or12].
  - eapply subtyp_trans; [eauto| eapply subtyp_sel2; apply prec_gen; eauto].
  - eapply subtyp_trans; [apply tcombo_sound; eauto| apply subtyp_typ; intros; apply tight_gen; auto].
  - eapply subtyp_trans; [apply conj_in; eauto| apply subtyp_fld; apply tight_gen; auto].
  - eapply subtyp_trans; [apply conj_in; eauto| apply mchain_sound; auto].
  - eapply subtyp_trans; [apply conj_in; eauto|]. inverts H0; first [apply subtyp_nocap_bnd | apply subtyp_nocap_typ | apply subtyp_nocap_fld | apply subtyp_nocap_met].
  - eapply subtyp_trans; [|apply subtyp_bot]. eapply subtyp_trans; [|apply subtyp_nocap_mut_bot; auto].
    apply subtyp_and2; auto. apply conj_in; auto.
  - eapply subtyp_trans; [| apply sub_dist_ctx; [exact IHseq1| exact IHseq2]]. apply subtyp_and2; [|apply subtyp_refl].
    eapply subtyp_trans; [apply subtyp_top|]. destruct H as [(Hbl&T1&T2&->)|(Hcp&->)].
    + apply subtyp_nocap_mut_top_boundless; auto.
    + apply subtyp_nocap_mut_top_complement; auto.
Qed.

Lemma phi_sound: forall x T0, ctx_binds x T0 G -> forall T, phi G e x T -> G⁏e ⊢ x ∶ T.
Proof.
  introv Hb. intros T Hp.
  apply (@phi_mut2 _ G e x (fun U _ => G⁏e ⊢ x ∶ U) (fun I _ => G⁏e ⊢ x ∶ conj I)); intros; auto.
  - eapply ty_var_sub; eauto. eapply seq_sound; eauto.
  - simpl. eapply ty_var_sub; [apply ty_var_var; eauto| apply subtyp_top].
  - simpl. apply ty_var_and; auto. apply prec_gen; auto.
  - simpl. apply ty_var_and; auto. apply ty_rec_intro; auto.
Qed.
End Sound.

(* ---------- D17 ---------- *)

Section Inv.
Context {typing_mode: Mode}.
Context (Hm: sefm typing_mode).
Context (Old: vars).
Context (fs0: stack).

Definition item_ok G e y it := exists U Tb ds G2 z Tz, it = item_obj ds /\
  ctx_binds_k_after y v_loc (typ_and (typ_bnd U) (mutrcd typ_bot Tb)) G G2 /\
  ctx_binds z (typ_and (typ_bnd U) (mutrcd typ_bot Tz)) G /\ tyq_var e z y /\
  G §§ objctx_heap z U ⁏e ⊢ ds ∶ open z U /\
  (forall f yv, defs_has ds (def_fld f (avar_f yv)) -> exists Ty G3, ctx_binds_k_after yv v_loc Ty G G3).

Definition HI G e Σ := inert G /\ renv_corr G e /\ ok e /\ ok Σ /\
  (forall y it, binds y it Σ -> item_ok G e y it) /\
  (forall w T G2, ctx_binds_k_after w v_ref T G G2 -> exists y, binds w y e).

Definition fresh_ok G (C: vars) := forall v, (v \in ctx_dom G \/ v \in ctx_fv G) -> v \in C.

Definition term_ok G e t S :=
  exists X T0 T1, S = stack_append X fs0 /\ G⁏e ⊢ t ∶ T0 /\ ty_stack G e T0 X T1 /\
    (forall r y, (tfree_trm r t \/ tfree_stack r X) -> binds r y e -> y \in Old -> ro_ok G e r) /\
    (forall r, (tfree_trm r t \/ tfree_stack r X) -> r \in dom e).

Definition nf_ok G e (Σ: heap) := forall y ds f yv S U, binds y (item_obj ds) Σ -> y \notin Old ->
  defs_has ds (def_fld f (avar_f yv)) -> yv \in Old -> prec G y (typ_rcd (dec_fld f S U)) -> bm (Vs G e) U.

Definition Inv G (c: config) := match c with config_mk t St Σ e Lv =>
  HI G e Σ /\ fresh_ok G (fv_config c) /\ term_ok G e t St /\ nf_ok G e Σ end.

Definition active (c: config) := match c with config_mk t St Σ e Lv =>
  ~ (St = fs0 /\ exists w, t = trm_var (avar_f w)) end.

Definition old_kept (c c': config) := forall y it, y \in Old -> binds y it (config_heap c) -> binds y it (config_heap c').


Lemma in_fvc_lv: forall v t St Σ e Lv, v \in Lv -> v \in fv_config (config_mk t St Σ e Lv).
Proof. intros. simpl. repeat rewrite in_union. tauto. Qed.

Lemma fresh_ok_grow: forall G C C', fresh_ok G C -> (forall v, v \in C -> v \in C') -> fresh_ok G C'.
Proof. unfold fresh_ok; auto. Qed.

Lemma pres_let_push: forall G s u St Σ e Lv,
  Inv G (config_mk (trm_let s u) St Σ e Lv) ->
  Inv G (config_mk s (stack_cons (frame_let u) St) Σ e (fv_config (config_mk (trm_let s u) St Σ e Lv))).
Proof.
  introv (HH&Hf&(X&T0&T1&HS&Ht&Hst&Hro&Hdom)&Hnf). splits; auto.
  - eapply fresh_ok_grow; [eassumption|]. intros v Hv. apply in_fvc_lv. exact Hv.
  - forwards (L&T2&U&Hs&Hu&HU): inv_let Ht; eauto.
    exists (stack_cons (frame_let u) X) T2 T1. splits.
    + subst; reflexivity.
    + auto.
    + apply ty_stack_let with (L := L) (T := U); auto. eapply ty_stack_sub; eauto.
    + intros r y [Hr|Hr] Hb Hy; apply (Hro r y); auto.
      * left; apply tfree_trm_let_l; auto.
      * inverts Hr; [left; apply tfree_trm_let_r; auto| right; auto].
    + intros r [Hr|Hr]; apply Hdom.
      * left; apply tfree_trm_let_l; auto.
      * inverts Hr; [left; apply tfree_trm_let_r; auto| right; auto].
Qed.

Lemma ty_stack_cons_inv: forall G e T t X U, ty_stack G e T (stack_cons (frame_let t) X) U ->
  exists L T2, (forall x, x \notin L -> G § x / v_let ~ T ⁏e ⊢ open x t ∶ T2) /\ ty_stack G e T2 X U.
Proof. introv H; inverts H; eauto. Qed.

Lemma pres_let_var: forall G x t St Σ e Lv,
  Inv G (config_mk (trm_var (avar_f x)) (stack_cons (frame_let t) St) Σ e Lv) ->
  active (config_mk (trm_var (avar_f x)) (stack_cons (frame_let t) St) Σ e Lv) ->
  Inv G (config_mk (open x t) St Σ e (fv_config (config_mk (trm_var (avar_f x)) (stack_cons (frame_let t) St) Σ e Lv))).
Proof.
  introv (HH&Hf&(X&T0&T1&HS&Ht&Hst&Hro&Hdom)&Hnf) Hact. splits; auto.
  - eapply fresh_ok_grow; [eassumption|]. intros v Hv. apply in_fvc_lv. exact Hv.
  - destruct X as [|[t'] X'].
    + simpl in HS. subst. false. apply Hact. split; eauto.
    + simpl in HS. inverts HS.
      forwards (T0'&Hvis&Hx&Hsub): inv_var Ht; eauto.
      forwards (L&T2&Hbody&Hst'): ty_stack_cons_inv Hst.
      exists X' T2 T1. splits; auto.
      * destruct (var_fresh (L \u fv_trm t' \u fv T2 \u fv T0 \u ctx_dom G \u ctx_fv G \u dom e \u fv_env e)) as [z Hz].
        assert (HxT: G⁏e ⊢ x ∶ T0) by (eapply ty_var_sub; eauto).
        assert (Hm1: mok e (G § z / v_let ~ T0) G (upd (fun v => v) z x)) by (apply mok_subst1; auto).
        assert (Hv1: vok (G § z / v_let ~ T0) G (upd (fun v => v) z x)).
        { intros v Hv. inverts Hv.
          - rewrite upd_eq. apply Hvis. apply (sefm_vis Hm).
          - rewrite upd_neq; auto. }
        assert (He1: eok e e (upd (fun v => v) z x)) by (apply eok_upd; auto; apply eok_id).
        pose proof ((proj1 (morph2 e)) _ _ _ _ _ (Hbody z ltac:(auto)) _ _ Hm1 Hv1 He1) as Hn.
        rewrite rt_upd_fresh, rt_id in Hn; auto.
        unfold open in Hn. rewrite (proj1 rtrm_open_rec), upd_eq, rtrm_upd_fresh, rtrm_id in Hn; auto.
      * intros r y [Hr|Hr] Hb Hy.
        -- forwards [->|Hr']: (proj1 tfree_open_rec) Hr.
           ++ apply (Hro x y); auto. left; constructor.
           ++ apply (Hro r y); auto. right; apply tfree_stack_cons_l; auto.
        -- apply (Hro r y); auto. right; apply tfree_stack_cons_r; auto.
      * intros r [Hr|Hr].
        -- forwards [->|Hr']: (proj1 tfree_open_rec) Hr.
           ++ apply Hdom. left; constructor.
           ++ apply Hdom. right; apply tfree_stack_cons_l; auto.
        -- apply Hdom. right; apply tfree_stack_cons_r; auto.
Qed.
End Inv.

(* ---------- D18 ---------- *)

Lemma inert_vis: forall {typing_mode: Mode} G y T, inert G -> ctx_binds y T G -> ctx_vis G y.
Proof.
  introv HG Hb. induction HG; inverts Hb; [apply ctx_vis_e| apply ctx_vis_n; auto].
Qed.

Lemma k_after_trans: forall {typing_mode: Mode} G1 w vk Tw G2, ctx_binds_k_after w vk Tw G1 G2 -> inert G1 ->
  forall y vk' Ty G3, ctx_binds_k_after y vk' Ty G2 G3 -> ctx_binds_k_after y vk' Ty G1 G3.
Proof.
  introv H; induction H; introv Hi Hy; inverts Hi.
  - apply ctx_binds_k_n; auto. intro; subst. apply k_after_binds in Hy. apply binds_dom in Hy. contradiction.
  - apply ctx_binds_k_n; eauto. intro; subst.
    forwards Hk: IHctx_binds_k_after; eauto. apply k_after_binds in Hk. apply binds_dom in Hk. contradiction.
Qed.

Lemma corr_loc: forall {typing_mode: Mode} G e, inert G -> renv_corr G e -> forall w y, binds w y e ->
  exists Ty G3, ctx_binds_k_after y v_loc Ty G G3.
Proof.
  introv Hi Hc; induction Hc; introv Hb.
  - false. eapply binds_empty_inv; eauto.
  - apply binds_push_inv in Hb. destruct Hb as [(->&->)|(?&Hb)]; eauto.
    do 2 eexists. eapply k_after_trans; eauto.
Qed.

Lemma defs_update_has: forall ds a y ds', defs_update ds a y ds' -> defs_has ds' (def_fld a (avar_f y)).
Proof.
  introv H; induction H; unfold defs_has in *; simpl in *.
  - case_if; auto.
  - case_if; auto.
Qed.

Lemma defs_update_other: forall ds a y ds', defs_update ds a y ds' -> forall d, label_of d <> label_fld a ->
  defs_has ds' d -> defs_has ds d.
Proof.
  introv H; induction H; intros d0 Hl Hd; unfold defs_has in *; simpl in *.
  - case_if; auto.
  - case_if; auto.
Qed.

Lemma defs_update_hasnt: forall ds a y ds', defs_update ds a y ds' -> forall l, defs_hasnt ds l -> defs_hasnt ds' l.
Proof.
  introv H; induction H; intros l Hl; unfold defs_hasnt in *; simpl in *.
  - case_if; auto.
  - case_if; auto.
Qed.

Section DefsTyping.
Context {typing_mode: Mode}.

Lemma defs_fld_typing: forall G Go e ds T, G §§ Go ⁏e ⊢ ds ∶ T -> forall a v, defs_has ds (def_fld a (avar_f v)) ->
  exists F, G §§& Go ⁏e ⊢ v ∶ F /\ comp T (typ_rcd (dec_fld a F F)).
Proof.
  introv H; induction H; introv Hd; unfold defs_has in Hd; simpl in Hd.
  - case_if in Hd; try discriminate. inverts Hd. inverts H. eauto.
  - case_if in Hd.
    + inverts Hd. inverts H0. eexists; split; eauto.
    + forwards (F&Hv&Hc): IHty_defs; eauto. eexists; split; eauto.
      eapply comp_trans; [|eauto]. eauto.
Qed.

Lemma defs_update_typing: forall ds a y ds', defs_update ds a y ds' -> forall G Go e T,
  G §§ Go ⁏e ⊢ ds ∶ T ->
  (forall F, comp T (typ_rcd (dec_fld a F F)) -> G §§& Go ⁏e ⊢ y ∶ F /\ ctx_vis (G §§& Go) y) ->
  G §§ Go ⁏e ⊢ ds' ∶ T.
Proof.
  introv Hu; induction Hu; introv Ht Hy.
  - inverts Ht as Ht1 Ht2.
    + inverts Ht1. forwards (Hv&Hvis): Hy; eauto. apply ty_defs_one. apply ty_def_fld; auto.
    + inverts Ht2. forwards (Hv&Hvis): Hy. eauto. apply ty_defs_cons; auto. apply ty_def_fld; auto.
  - inverts Ht as Ht1 Ht2 Ht3.
    + inverts Hu.
    + apply ty_defs_cons; auto.
      * apply IHHu; auto. intros F Hc. apply Hy. eapply comp_trans; [|eauto]. eauto.
      * eapply defs_update_hasnt; eauto.
Qed.
End DefsTyping.

(* ---------- D19 ---------- *)

Lemma heap_update_back: forall s x a y s' z v, heap_update s x a y s' -> binds z v s' -> z <> x -> binds z v s.
Proof.
  introv (Ho&Ho'&Hd&Hfw&_) Hb Hz. forwards Hin: get_some_inv Hb. rewrite <- Hd in Hin.
  forwards (v0&Hv0): get_some Hin. forwards Hb': Hfw Hz Hv0. forwards ->: binds_functional Hb Hb'. auto.
Qed.

Section W.
Context {typing_mode: Mode}.
Context (Hm: sefm typing_mode).

Lemma prec_dec_uniq: forall G x D1 D2, inert G -> prec G x (typ_rcd D1) -> prec G x (typ_rcd D2) ->
  label_of D1 = label_of D2 -> D1 = D2.
Proof.
  introv HG H1 H2 Hl. forwards (R&Tb&ls&Hb&?&?&[Hd|(Hc1&Hd1)]): prec_rcd Hm HG H1;
  forwards (R'&Tb'&ls'&Hb'&?&?&[Hd'|(Hc2&Hd2)]): prec_rcd Hm HG H2;
  forwards Heq: binds_fun Hb Hb'; inverts Heq; subst; auto.
  - inverts Hd2; simpl in Hl; discriminate.
  - inverts Hd1; simpl in Hl; discriminate.
  - eapply (rec_comp_uniq (record_typ_open H 0 x)); eauto.
Qed.

Lemma prec_of_item: forall G y U Tb G2 X, ctx_binds_k_after y v_loc (typ_and (typ_bnd U) (mutrcd typ_bot Tb)) G G2 ->
  comp (open y U) X -> prec G y X.
Proof.
  introv Hk Hc. eapply prec_comp; [|eauto]. eapply prec_rec. eapply prec_and1. apply prec_bind.
  eapply k_after_binds; eauto.
Qed.

(* the declared field type of the object at y agrees with the precise field type of an alias w *)
Lemma fld_alias: forall G e w y a F F', inert G -> renv_corr G e -> binds w y e ->
  prec G w (typ_rcd (dec_fld a F F)) -> prec G y (typ_rcd (dec_fld a F' F')) -> tyq_typ e F F'.
Proof.
  introv HG Hc Hb Hw Hy.
  forwards (R&Tb&ls&?&?&?&[Hd|(_&Hd)]): prec_rcd Hm HG Hw; [inverts Hd|].
  forwards (D2&Hp2&Hr2&Hq2): (alias_prec Hm HG Hc (tyq_var_binds Hb) Hw Hd).
  destruct (tyq_rcd_fld_inv Hq2) as (S1&U1&Heq&Hs1&Hs2). inverts Heq.
  assert (Heq2: dec_fld a S1 U1 = dec_fld a F' F'). { eapply prec_dec_uniq. exact HG. exact Hp2. exact Hy. reflexivity. } inverts Heq2. auto.
Qed.


Lemma prec_of_bind: forall G z U Tz X, ctx_binds z (typ_and (typ_bnd U) (mutrcd typ_bot Tz)) G ->
  comp (open z U) X -> prec G z X.
Proof.
  introv Hb Hc. eapply prec_comp; [|exact Hc]. eapply prec_rec. eapply prec_and1. apply prec_bind. exact Hb.
Qed.

Lemma fld_alias_q: forall G e w y a F F', inert G -> renv_corr G e -> tyq_var e w y ->
  prec G w (typ_rcd (dec_fld a F F)) -> prec G y (typ_rcd (dec_fld a F' F')) -> tyq_typ e F F'.
Proof.
  introv HG Hc Hb Hw Hy.
  forwards (R&Tb&ls&?&?&?&[Hd|(_&Hd)]): prec_rcd Hm HG Hw; [inverts Hd|].
  forwards (D2&Hp2&Hr2&Hq2): (alias_prec Hm HG Hc Hb Hw Hd).
  destruct (tyq_rcd_fld_inv Hq2) as (S1&U1&Heq&Hs1&Hs2). inverts Heq.
  assert (Heq2: dec_fld a S1 U1 = dec_fld a F' F'). { eapply prec_dec_uniq. exact HG. exact Hp2. exact Hy. reflexivity. } inverts Heq2. auto.
Qed.

Context (Old: vars).
Context (fs0: stack).

Lemma pres_write: forall G wObj m wArg St Σ e Lv yObj yArg Σ',
  Inv Old fs0 G (config_mk (trm_write (avar_f wObj) m (avar_f wArg)) St Σ e Lv) ->
  heap_update Σ yObj m yArg Σ' -> binds wObj yObj e -> binds wArg yArg e ->
  yObj \notin Old /\ (forall y it, y \in Old -> binds y it Σ -> binds y it Σ') /\
  Inv Old fs0 G (config_mk (trm_var (avar_f wArg)) St Σ' e
     (fv_config (config_mk (trm_write (avar_f wObj) m (avar_f wArg)) St Σ e Lv))).
Proof.
  introv HI Hup HbO HbA.
  destruct HI as ((HG&Hc&Hoe&HoS&Hit&Href)&Hf&(X&T0&T1&HS&Ht&Hst&Hro&Hdom)&Hnf).
  forwards (S&T'&Hvx&Hvy&Hmut&Hx&Hy&HT): inv_write Ht; eauto.
  assert (HmutW: G⁏e ⊢ wObj ∶ mutbot) by (apply Hmut; apply (proj2 Hm)).
  assert (Hnold: yObj \notin Old).
  { intro Hin. forwards Hro': Hro wObj yObj; eauto. left; apply tfree_trm_write_l.
    eapply ro_not_mutbot; eauto. }
  destruct Hup as (Ho&Ho'&Hd&Hfw&(ds&ds'&Hb1&Hu&Hb2)).
  forwards (U&Tb&ds0&G2&z&Tz&Heq&Hk&Hbz&Hzy&Hdt&Hlocs): Hit Hb1. inverts Heq.
  assert (Hwz: tyq_var e wObj z) by (eapply tyq_var_trans; [apply tyq_var_binds; exact HbO| apply tyq_var_sym; exact Hzy]).
  forwards (F&HpF&HSF&HFT): cf_fld Hm HG Hc Hx.
  forwards (R&Tbw&HbwA&HbyA): (corr_binds Hm HG Hc HbA).
  assert (Hfld: forall F0, comp (open z U) (typ_rcd (dec_fld m F0 F0)) ->
     G⁏e ⊢ yArg ∶ F0 /\ ctx_vis G yArg /\ phi G e wArg F0).
  { intros F0 Hc0. assert (Hp0z: prec G z (typ_rcd (dec_fld m F0 F0))) by (eapply prec_of_bind; eauto).
    assert (HFF: tyq_typ e F F0) by (apply (fld_alias_q HG Hc Hwz HpF Hp0z)).
    assert (HwF: G⁏e ⊢ wArg ∶ F0).
    { eapply ty_var_sub; [eauto|]. eapply subtyp_trans; [eapply tight_gen; eauto| apply subtyp_tyq; auto]. }
    assert (Hph: phi G e wArg F0) by (eapply (proj1 (gen_to_tight Hm HG Hc)); eauto).
    splits; auto.
    - eapply phi_sound; [exact Hm| exact HG| exact HbyA|].
      eapply (alias_dom_phi Hm HG Hc HbwA HbyA (tyq_var_binds HbA)); [intros z0; simpl; apply ts_bot| exact Hph].
    - eapply inert_vis; eauto. }
  assert (Hds': G §§ objctx_heap z U ⁏e ⊢ ds' ∶ open z U).
  { eapply defs_update_typing; eauto. intros F0 Hc0. forwards (?&?&?): Hfld Hc0. simpl; auto. }
  splits; auto.
  - intros y it Hy0 Hb0. apply Hfw; auto. intro; subst; auto.
  - splits.
    + splits; auto. intros y it Hb0. destruct (classic (y = yObj)) as [->|Hne].
      * forwards ->: binds_functional Hb0 Hb2. exists U Tb ds' G2 z Tz. splits; auto.
        intros f yv Hhas. destruct (classic (label_fld f = label_fld m)) as [Hl|Hl].
        -- inverts Hl. forwards Hhas': defs_update_has Hu. unfold defs_has in Hhas, Hhas'. simpl in *.
           rewrite Hhas in Hhas'. inverts Hhas'. eapply corr_loc; eauto.
        -- apply (Hlocs f). eapply defs_update_other; eauto.
      * apply Hit. eapply heap_update_back; eauto. splits; eauto.
    + eapply fresh_ok_grow; [eassumption|]. intros v Hv. apply in_fvc_lv. exact Hv.
    + exists X T' T1. splits; auto.
      * apply ty_trm_var; auto. eapply ty_var_sub; eauto. eapply subtyp_trans; eapply tight_gen; eauto.
      * eapply ty_stack_sub; eauto.
      * intros r y [Hr|Hr] Hb Hy0.
        -- inverts Hr. apply (Hro wArg y); auto. left; apply tfree_trm_write_r.
        -- apply (Hro r y); auto.
        * intros r [Hr|Hr].
          -- inverts Hr. eapply get_some_inv; eauto.
          -- apply Hdom; auto.
    + intros y ds1 f yv S0 U0 Hb0 Hy0 Hhas Hyv Hp0. destruct (classic (y = yObj)) as [->|Hne].
      * forwards Heqd: binds_functional Hb0 Hb2. inverts Heqd. destruct (classic (label_fld f = label_fld m)) as [Hl|Hl].
        -- inverts Hl. forwards Hhas': defs_update_has Hu. unfold defs_has in Hhas, Hhas'. simpl in *.
           rewrite Hhas in Hhas'. inverts Hhas'.
           forwards ->: prec_fld Hm HG Hp0.
           assert (HFF: tyq_typ e F U0) by (apply (fld_alias HG Hc HbO HpF Hp0)).
           assert (HwF: G⁏e ⊢ wArg ∶ U0).
           { eapply ty_var_sub; [eauto|]. eapply subtyp_trans; [eapply tight_gen; eauto| apply subtyp_tyq; auto]. }
           eapply (phi_bm Hm HG Hc). apply (Hro wArg yArg); auto. left; apply tfree_trm_write_r.
           eapply (proj1 (gen_to_tight Hm HG Hc)); eauto.
        -- apply (Hnf yObj ds0 f yv S0 U0); auto. eapply defs_update_other; eauto.
      * apply (Hnf y ds1 f yv S0 U0); auto. eapply heap_update_back; eauto. splits; eauto.
Qed.
End W.

(* ---------- D20 ---------- *)

Section R.
Context {typing_mode: Mode}.
Context (Hm: sefm typing_mode).

Lemma capbnd_bm: forall G e, inert G -> renv_corr G e -> forall C Go e0 T Tc, ty_capbnd typing_mode C G Go e0 T Tc -> e0 = e ->
  bm (Vs G e) T -> forall p, bm (Vs G e) (open p Tc).
Proof.
  introv HG Hc H; induction H; intros He Hb p; subst; simpl; auto.
  all: try solve [inverts Hb].
  all: try solve [inverts Hb as Hall; apply Hall].
  all: try solve [destruct C; destruct C'; false].
  all: try solve [inverts Hb; constructor; auto].
  all: try solve [inverts Hb; [apply bm_or1| apply bm_or2]; auto].
  forwards ([T0 Hbx]&Hph): (proj1 (gen_to_tight Hm HG Hc)) H; eauto.
  forwards (_&Hs): phi_sel_premise Hm HG Hbx Hph y.
  apply IHty_capbnd; auto. eapply tsub_bm; eauto.
Qed.

Lemma prec_strengthen: forall G z vk U y T, prec (G § z / vk ~ U) y T -> y <> z -> prec G y T.
Proof.
  introv H Hy; remember (G § z / vk ~ U) as G'; induction H; subst; eauto using prec.
  inverts H; [false|]; apply prec_bind; auto.
Qed.

Lemma renv_corr_push: forall G e, renv_corr G e -> forall z vk U, z \notin ctx_dom G -> renv_corr (G § z / vk ~ U) e.
Proof.
  introv H; induction H; intros z vk U Hz.
  - apply renv_corr_empty.
  - eapply renv_corr_ref; eauto. apply ctx_binds_k_n; auto. intro; subst.
    apply Hz. eapply binds_dom. eapply k_after_binds; eauto.
Qed.

Lemma item_ok_push: forall G e y it x vk U e', item_ok G e y it -> x \notin ctx_dom G -> eincl e e' ->
  item_ok (G § x / vk ~ U) e' y it.
Proof.
  introv (U0&Tb&ds&G2&z&Tz&->&Hk&Hbz&Hzy&Ht&Hl) Hz He. exists U0 Tb ds G2 z Tz. splits; auto.
  - apply ctx_binds_k_n; auto. intro; subst. apply Hz. eapply binds_dom. eapply k_after_binds; eauto.
  - apply ctx_binds_n; auto. intro; subst. apply Hz. eapply binds_dom; eauto.
  - eapply tyq_var_mono; eauto.
  - eapply wk_defs; eauto. simpl. apply pext_push; auto.
  - intros f yv Hh. forwards (Ty&G3&Hk'): Hl Hh. exists Ty G3. apply ctx_binds_k_n; auto.
    intro; subst. apply Hz. eapply binds_dom. eapply k_after_binds; eauto.
Qed.

Definition clean (C: vars) (c0: var) : var -> var := fun v => If v \in C then v else c0.

Lemma clean_in: forall C c0 v, v \in C -> clean C c0 v = v.
Proof. intros; unfold clean; case_if; auto. Qed.

Lemma rt_clean: forall C c0 T, (forall v, v \in fv T -> v \in C) -> rt (clean C c0) T = T.
Proof. intros. rewrite <- (rt_id T) at 2. apply rt_agree. intros; apply clean_in; auto. Qed.

Lemma rtrm_clean: forall C c0 t, (forall v, v \in fv_trm t -> v \in C) -> rtrm (clean C c0) t = t.
Proof. intros. rewrite <- (rtrm_id t) at 2. apply (proj1 rtrm_agree_rec). intros; apply clean_in; auto. Qed.

Lemma mok_clean: forall e G C c0, (forall v, v \in ctx_dom G \/ v \in ctx_fv G -> v \in C) ->
  mok e G G (clean C c0).
Proof.
  introv HC. intros y U Hb D HD. rewrite clean_in, rt_clean.
  - apply ty_var_var. eapply ext_binds; eauto.
  - intros v Hv. apply HC. right. eapply binds_fv; eauto.
  - apply HC. left. eapply binds_dom; eauto.
Qed.

Lemma vok_clean: forall G C c0, (forall v, v \in ctx_dom G -> v \in C) -> vok G G (clean C c0).
Proof. introv HC. intros y Hv. rewrite clean_in; auto. apply HC. apply vis_dom; auto. Qed.

Lemma eok_clean: forall e C c0, (forall v, v \in dom e \/ v \in fv_env e -> v \in C) -> eok e e (clean C c0).
Proof.
  introv HC. intros v1 v2 Hv.
  destruct (classic (v1 \in dom e \/ v1 \in fv_env e)) as [Hin1|Hn1].
  - destruct (classic (v2 \in dom e \/ v2 \in fv_env e)) as [Hin2|Hn2].
    + rewrite !clean_in; auto.
    + assert (v1 = v2) by (apply (proj2 (tyq_var_iso Hv (fun H => Hn2 (or_introl H)) (fun H => Hn2 (or_intror H)))); auto).
      subst. apply tyq_var_refl.
  - assert (v2 = v1) by (apply (proj1 (tyq_var_iso Hv (fun H => Hn1 (or_introl H)) (fun H => Hn1 (or_intror H)))); auto).
    subst. apply tyq_var_refl.
Qed.

Lemma stack_morph: forall G e T X U, ty_stack G e T X U -> forall sg,
  mok e G G sg -> vok G G sg -> eok e e sg -> (forall v, v \in stack_fv X -> sg v = v) ->
  ty_stack G e (rt sg T) X (rt sg U).
Proof.
  introv H; induction H; intros sg Hmk Hvk Hek Hfx.
  - apply ty_stack_nil. eapply morph_sub; eauto.
  - apply ty_stack_let with (L := L \u ctx_dom G) (T := rt sg T); auto.
    + apply IHty_stack; auto. intros v Hv; apply Hfx; simpl; auto.
    + intros x Hx.
      destruct (var_fresh (L \u fv_trm t \u fv S \u fv T \u ctx_dom G \u ctx_fv G \u dom e \u fv_env e)) as [y Hy].
      assert (Hmk': mok e (G § y / v_let ~ S) (G § x / v_let ~ rt (upd sg y x) S) (upd sg y x))
        by (apply mok_push; auto).
      assert (Hvk': vok (G § y / v_let ~ S) (G § x / v_let ~ rt (upd sg y x) S) (upd sg y x))
        by (apply vok_push; auto).
      assert (Hek': eok e e (upd sg y x)) by (apply eok_upd; auto).
      pose proof ((proj1 (morph2 e)) _ _ _ _ _ (H0 y ltac:(auto)) _ _ Hmk' Hvk' Hek') as Hn.
      rewrite rt_upd_fresh in Hn; auto. rewrite rt_upd_fresh in Hn; auto.
      unfold open in Hn. rewrite (proj1 rtrm_open_rec), upd_eq, rtrm_upd_fresh in Hn; auto.
      replace (rtrm sg t) with t in Hn; auto.
      symmetry. rewrite <- (rtrm_id t) at 2. apply (proj1 rtrm_agree_rec). intros v Hv. apply Hfx. simpl. auto.
Qed.

Lemma inert_loc_typ: forall G y T G2, inert G -> ctx_binds_k_after y v_loc T G G2 ->
  exists R ls, T = typ_and (typ_bnd R) mutbot /\ record_typ R ls /\ typ_indep_b 0 R.
Proof.
  introv HG Hk. induction HG; inverts Hk; auto.
  match goal with Hi: inert_typ _ _ |- _ => inverts Hi end.
  - rewrite (sefm_fun Hm) in *; discriminate.
  - match goal with Hr: record_type _ |- _ => destruct Hr as [ls Hls] end.
    match goal with Hr: refcap_inert_type _ _ |- _ =>
      unfold refcap_inert_type in Hr; rewrite (sefm_refcaps Hm) in Hr; inverts Hr end. eauto.
Qed.

Lemma rt_clean_fv_rec: forall C c0, c0 \in C ->
  (forall T v, v \in fv_typ (rt (clean C c0) T) -> v \in C) /\
  (forall D v, v \in fv_dec (rd (clean C c0) D) -> v \in C).
Proof.
  introv Hc0. apply typ_dec_mut; intros; simpl in *;
  repeat match goal with H: _ \in _ \u _ |- _ => rewrite in_union in H; destruct H as [H|H] end;
  try solve [rewrite in_empty in *; contradiction]; auto.
  all: match goal with H: ?w \in fv (ra _ ?a) |- _ => destruct a; simpl in H;
    [rewrite in_empty in H; contradiction| rewrite in_singleton in H; subst; unfold clean; case_if; auto] end.
Qed.

Lemma rt_clean_fv: forall C c0 T v, c0 \in C -> v \in fv (rt (clean C c0) T) -> v \in C.
Proof. introv Hc0 Hv. eapply (proj1 (rt_clean_fv_rec Hc0)); eauto. Qed.
End R.

(* ---------- D21 ---------- *)

Lemma stack_fv_app: forall X fs v, v \in stack_fv X -> v \in stack_fv (stack_append X fs).
Proof. induction X; intros; simpl in *; [rewrite in_empty in H; contradiction|]. rewrite in_union in *. intuition. Qed.

Lemma in_fvc_t: forall v t St Σ e Lv, v \in fv_trm t -> v \in fv_config (config_mk t St Σ e Lv).
Proof. intros. simpl. repeat rewrite in_union. tauto. Qed.

Section Read.
Context {typing_mode: Mode}.
Context (Hm: sefm typing_mode).
Context (Old: vars).
Context (fs0: stack).

Lemma pres_read: forall G wObj m St Σ e Lv yObj yVal wVal ds,
  Inv Old fs0 G (config_mk (trm_read (avar_f wObj) m) St Σ e Lv) ->
  wVal \notin fv_config (config_mk (trm_read (avar_f wObj) m) St Σ e Lv) ->
  binds wObj yObj e -> binds yObj (item_obj ds) Σ -> defs_has ds (def_fld m (avar_f yVal)) ->
  exists G', Inv Old fs0 G' (config_mk (trm_var (avar_f wVal)) St Σ (e & wVal ~ yVal)
     (fv_config (config_mk (trm_read (avar_f wObj) m) St Σ e Lv))).
Proof.
  introv HI Hfr HbO HbY Hhas.
  set (C := fv_config (config_mk (trm_read (avar_f wObj) m) St Σ e Lv)) in *.
  destruct HI as ((HG&Hc&Hoe&HoS&Hit&Href)&Hf&(X&T0&T1&HS&Ht&Hst&Hro&Hdom)&Hnf).
  forwards (S&T'&U&Hvx&Hx&Hvp&HU): inv_read Ht; eauto.
  unfold viewpoint_adapt in Hvp. rewrite (sefm_vpa Hm) in Hvp. inverts Hvp as Hicp Hcpb.
  assert (HwC: wObj \in C) by (subst C; simpl; repeat rewrite in_union; simpl; auto).
  set (sg := clean C wObj).
  assert (HmkC: mok e G G sg) by (apply mok_clean; auto).
  assert (HvkC: vok G G sg) by (apply vok_clean; intros v Hv; apply Hf; auto).
  assert (HekC: eok e e sg) by (apply eok_clean; intros v Hv; subst C; simpl; repeat rewrite in_union; tauto).
  assert (Hsw: sg wObj = wObj) by (unfold sg; apply clean_in; auto).
  forwards Hx': morph_var Hx HmkC HekC. rewrite Hsw in Hx'. simpl in Hx'.
  forwards Hicp': morph_icp Hicp HmkC HekC.
  pose proof (@morph_cpb _ e e _ _ _ _ _ _ Hcpb eq_refl _ _ HmkC HekC) as Hcpb'.
  forwards HU': morph_sub HU HmkC HekC.
  forwards Hst': stack_morph Hst HmkC HvkC HekC.
  { intros v Hv. apply clean_in. unfold C. simpl.
    assert (Hvs: v \in stack_fv St) by (subst St; apply stack_fv_app; auto).
    repeat rewrite in_union. tauto. }
  simpl in HU'. rewrite Hsw in HU'.
  set (T'' := rt sg T') in *. set (Ts := rt sg Tstrip) in *. set (Tc := rt sg Tcap) in *.
  forwards (F&HpF&HSF&HFT): cf_fld Hm HG Hc Hx'.
  forwards (U_y&Tb_y&ds0&G2&z&Tz&Heq&Hk&Hbz&Hzy&Hdt&Hlocs): Hit HbY. inverts Heq.
  assert (Hwz: tyq_var e wObj z) by (eapply tyq_var_trans; [apply tyq_var_binds; exact HbO| apply tyq_var_sym; exact Hzy]).
  forwards (F_y&HyF&Hcomp): defs_fld_typing Hdt Hhas. simpl in HyF.
  assert (Hp_y: prec G z (typ_rcd (dec_fld m F_y F_y))) by (eapply prec_of_bind; eauto).
  assert (HFFy: tyq_typ e F F_y) by (apply (fld_alias_q Hm HG Hc Hwz HpF Hp_y)).
  assert (HyT: G⁏e ⊢ yVal ∶ T'').
  { eapply ty_var_sub; [eauto|]. eapply subtyp_trans; [apply subtyp_tyq; apply tyq_sym; eauto| eapply tight_gen; eauto]. }
  forwards (HTs&Hnc): icp_props Hicp'.
  forwards (Ty&G3&Hky): Hlocs Hhas.
  forwards (R&lsR&->&HrR&HiR): inert_loc_typ Hm HG Hky.
  assert (HinC: forall v, v \in ctx_dom G \/ v \in ctx_fv G -> v \in C) by (intros; apply Hf; auto).
  assert (Hnd: wVal \notin ctx_dom G) by (intro Hin; apply Hfr; apply HinC; auto).
  assert (Hnfv: wVal \notin ctx_fv G) by (intro Hin; apply Hfr; apply HinC; auto).
  assert (Hbyv: ctx_binds yVal (typ_and (typ_bnd R) mutbot) G) by (eapply k_after_binds; eauto).
  assert (HnR: wVal \notin fv R) by (intro Hin; apply Hnfv; eapply binds_fv; eauto; simpl; auto).
  set (Tb' := typ_or Tc (typ_sel (avar_f wObj) mutl (avar_b 0))).
  assert (HTbC: forall v, v \in fv Tb' -> v \in C).
  { intros v Hv. unfold Tb' in Hv. simpl in Hv. repeat rewrite in_union in Hv.
    destruct Hv as [Hv|[Hv|Hv]].
    - eapply rt_clean_fv; eauto.
    - rewrite in_singleton in Hv; subst; auto.
    - rewrite in_empty in Hv; contradiction. }
  assert (HnTb: wVal \notin fv Tb') by (intro Hin; apply Hfr; auto).
  assert (Hne: wVal # e) by (intro Hin; apply Hfr; unfold C; simpl; repeat rewrite in_union; tauto).
  set (G' := G § wVal / v_ref ~ typ_and (typ_bnd R) (mutrcd typ_bot Tb')).
  set (e' := e & wVal ~ yVal).
  assert (HG': inert G').
  { apply inert_push; auto.
    - constructor.
    - apply inert_typ_obj; [eexists; eauto| |auto].
      unfold refcap_inert_type. rewrite (sefm_refcaps Hm). constructor.
    - intro Hin. change (wVal \in fv_typ R \u (\{} \u fv_typ Tb')) in Hin. repeat rewrite in_union in Hin. rewrite in_empty in Hin. destruct Hin as [H1|[H1|H1]]; [apply HnR; exact H1| exact H1| apply HnTb; exact H1]. }
  assert (Hc': renv_corr G' e').
  { eapply renv_corr_ref with (G2 := G) (G3 := G3) (Ty := typ_and (typ_bnd R) mutbot).
    - apply ctx_binds_k_e.
    - auto.
    - apply typ_corr_obj. rewrite (sefm_corr Hm). exists Tb'. split; reflexivity.
    - apply renv_corr_push; auto. }
  assert (Hpx: pext G G') by (apply pext_push; auto).
  assert (Hei: eincl e e') by (intros v w Hb; apply binds_push_neq; auto; intro; subst; apply Hne; eapply get_some_inv; eauto).
  assert (HbyG': ctx_binds yVal (typ_and (typ_bnd R) mutbot) G').
  { apply ctx_binds_n; auto. intro; subst. apply Hnd. eapply binds_dom; eauto. }
  assert (HbwG': ctx_binds wVal (typ_and (typ_bnd R) (mutrcd typ_bot Tb')) G') by apply ctx_binds_e.
  assert (HwTs: G'⁏e' ⊢ wVal ∶ Ts).
  { assert (H1: G'⁏e' ⊢ yVal ∶ Ts) by (eapply wk_var; eauto; eapply ty_var_sub; eauto).
    assert (H2: G'⁏e' ⊢ typ_nocap <: Ts) by (eapply wk_sub; eauto).
    forwards (_&Hph): (proj1 (gen_to_tight Hm HG' Hc')) H1; eauto.
    assert (Hq: tyq_var e' yVal wVal) by (apply tyq_var_sym; apply tyq_var_binds; unfold e'; apply binds_push_eq).
    pose proof (alias_nc_phi Hm HG' Hc' HbyG' HbwG' Hq Hph H2) as Hph'.
    eapply phi_sound; eauto. }
  assert (HwT: G'⁏e' ⊢ trm_var (avar_f wVal) ∶ typ_and Ts (mutrcd typ_bot Tb')).
  { apply ty_trm_var; [intros; apply ctx_vis_e|]. apply ty_var_and; auto.
    eapply prec_gen; eauto. eapply prec_and2. apply prec_bind; eauto. }
  assert (Hgi: gincl G G') by (apply ext_gincl; apply pext_ext; auto).
  assert (HXC: forall v, v \in stack_fv X -> v \in C).
  { intros v Hv. unfold C; simpl. assert (Hvs: v \in stack_fv St) by (subst St; apply stack_fv_app; auto).
    repeat rewrite in_union. tauto. }
  exists G'. splits.
  - splits; auto.
    + unfold e'. apply ok_push; auto.
    + intros y it Hb. eapply item_ok_push; eauto.
    + intros w0 T0x G0 Hk0. unfold G' in Hk0. inverts Hk0.
      * exists yVal. unfold e'. apply binds_push_eq.
      * match goal with Hq: ctx_binds_k_after _ _ _ G _ |- _ => forwards (y0&Hy0): Href Hq end. exists y0. apply Hei; auto.
  - intros v [Hv|Hv]; simpl in Hv; repeat rewrite in_union in Hv.
    + destruct Hv as [Hv|Hv].
      * rewrite in_singleton in Hv; subst. apply in_fvc_t. simpl. apply in_singleton_self.
      * apply in_fvc_lv. apply HinC; auto.
    + apply in_fvc_lv. rewrite !in_empty in Hv. rewrite in_singleton in Hv.
      destruct Hv as [[Hv|[Hv|[Hv|[Hv|Hv]]]]|Hv]; try contradiction.
      * apply HinC; right. eapply binds_fv; eauto. simpl. repeat rewrite in_union; auto.
      * eapply rt_clean_fv; eauto.
      * subst; auto.
      * apply HinC; auto.
  - exists X (typ_and Ts (mutrcd typ_bot Tb')) (rt sg T1). splits; auto.
    + eapply wk_stack; eauto. eapply ty_stack_sub; eauto.
    + intros r y [Hr|Hr] Hb Hy.
      * inverts Hr. unfold e' in Hb. apply binds_push_eq_inv in Hb. subst y.
        exists R Tb'. split; auto. intros p. unfold Tb'. simpl. case_if; try solve [false].
        destruct (classic (yObj \in Old)) as [Hold|Hnold].
        -- forwards (R0&Tb0&Hb0&Hall): Hro wObj yObj; eauto. left; apply tfree_trm_read.
           apply bm_or2. apply bm_sel. apply Vs_fold. exists wObj typ_bot Tb0. splits; auto.
           ++ eapply prec_and2. apply prec_bind. apply Hgi; exact Hb0.
           ++ eapply bm_ctx_mono; eauto.
        -- assert (Hb1: bm (Vs G e) F_y).
           { forwards (Dy&Hpy&Hry&Hqy): (alias_prec Hm HG Hc Hzy Hp_y (rd_fld m F_y)).
             destruct (tyq_rcd_fld_inv Hqy) as (S1&U1&Heq1&Hs1&Hs2). inverts Heq1.
             forwards Heq2: prec_fld Hm HG Hpy. subst S1.
             eapply bm_tyq; [apply tyq_sym; exact Hs2|]. eapply Hnf; eauto. }
           assert (Hb2: bm (Vs G e) T'').
           { eapply (tsub_bm Hm HG Hc); eauto. eapply bm_tyq; eauto. apply tyq_sym; auto. }
           apply bm_or1. eapply bm_ctx_mono; eauto. eapply (capbnd_bm Hm HG Hc); eauto.
      * assert (Hrw: r <> wVal) by (intro; subst; apply Hfr; apply HXC; apply tfree_stack_fv; auto).
        unfold e' in Hb. apply binds_push_neq_inv in Hb; auto.
        eapply ro_ok_mono; eauto.
    + intros r [Hr|Hr].
      * inverts Hr. unfold e'. rewrite dom_push. rewrite in_union, in_singleton; auto.
      * unfold e'. rewrite dom_push. rewrite in_union; right; auto.
  - intros y ds1 f yv S0 U0 Hb Hy Hh Hyv Hp.
    assert (Hyw: y <> wVal).
    { intro; subst. apply Hfr. unfold C; simpl. assert (Hd0: wVal \in dom Σ) by (eapply get_some_inv; eauto). repeat rewrite in_union. tauto. }
    forwards Hp': prec_strengthen Hp Hyw. eapply bm_ctx_mono; eauto.
Qed.
End Read.

(* ---------- D22 ---------- *)

Lemma defs_met_typing: forall {typing_mode: Mode} G Go e ds T, G §§ Go ⁏e ⊢ ds ∶ T ->
  forall m t, defs_has ds (def_met m t) ->
  exists TC TZ TR L, comp T (typ_rcd (dec_met m TC TZ TR)) /\
    (forall xz, xz \notin L -> forall xc, xc <> xz -> xc \notin L ->
      ctx_obj_met typing_mode G Go xz TZ xc TC ⁏e ⊢ open_met xz xc t ∶ open_met xz xc TR).
Proof.
  introv H; induction H; introv Hd; unfold defs_has in Hd; simpl in Hd.
  - case_if in Hd; try discriminate. inverts Hd. inverts H. eauto 7.
  - case_if in Hd.
    + inverts Hd. inverts H0. exists TC TZ TR L. split; eauto.
    + forwards (TC&TZ&TR&L&Hc&Hb): IHty_defs; eauto. exists TC TZ TR L. split; eauto.
      eapply comp_trans; [|eauto]. eauto.
Qed.

Lemma mchain_label: forall {typing_mode: Mode} G e T1 T2, mchain G e T1 T2 ->
  forall m TC TZ TR m0 TC0 TZ0 TR0, T2 = typ_rcd (dec_met m TC TZ TR) -> T1 = typ_rcd (dec_met m0 TC0 TZ0 TR0) -> m0 = m.
Proof.
  introv H; induction H; introv H2 H1.
  - rewrite H2 in H1. inverts H1. auto.
  - subst. inverts H1. eapply IHmchain; eauto.
  - subst. inversion H; subst; tyq_kill. eapply IHmchain; eauto.
Qed.

Section Call.
Context {typing_mode: Mode}.
Context (Hm: sefm typing_mode).
Context (Old: vars).
Context (fs0: stack).

Lemma pres_call: forall G wObj m wArg St Σ e Lv yObj ds t,
  Inv Old fs0 G (config_mk (trm_call (avar_f wObj) m (avar_f wArg)) St Σ e Lv) ->
  binds yObj (item_obj ds) Σ -> defs_has ds (def_met m t) -> binds wObj yObj e ->
  Inv Old fs0 G (config_mk (open wArg (open_rec 1 wObj t)) St Σ e
     (fv_config (config_mk (trm_call (avar_f wObj) m (avar_f wArg)) St Σ e Lv))).
Proof.
  introv HI HbY Hhas HbO.
  destruct HI as ((HG&Hc&Hoe&HoS&Hit&Href)&Hf&(X&T0&T1&HS&Ht&Hst&Hro&Hdom)&Hnf).
  forwards (TC&TZ&TR&Hvx&Hvy&Hx&Hy&Hsef&Hrc&HT): inv_call Ht; eauto.
  forwards (D0&HpD0&Hch): cf_met Hm HG Hc Hx.
  destruct (chain_call Hch eq_refl Hy Hrc) as (m0&TC0&TZ0&TR0&HD0&Ha0&HC0&HR0). inverts HD0.
  assert (Hmm: m0 = m) by (eapply mchain_label; eauto). subst m0.
  forwards (U_y&Tb_y&ds0&G2&z&Tz&Heq&Hk&Hbz&Hzy&Hdt&Hlocs): Hit HbY. inverts Heq.
  assert (Hwz: tyq_var e wObj z) by (eapply tyq_var_trans; [apply tyq_var_binds; exact HbO| apply tyq_var_sym; exact Hzy]).
  forwards (TC'&TZ'&TR'&L&Hcomp&Hbody): defs_met_typing Hdt Hhas.
  assert (Hp': prec G z (typ_rcd (dec_met m TC' TZ' TR'))) by (eapply prec_of_bind; eauto).
  forwards (D'&HpD'&Hr'&Hq'): (alias_prec Hm HG Hc Hwz HpD0 (rd_met _ _ _ _)).
  inversion Hq'; subst; tyq_kill.
  assert (Heq: dec_met m t21 t22 t23 = dec_met m TC' TZ' TR') by (eapply prec_dec_uniq; eauto). inverts Heq.
  match goal with
  | H1: forall x, typing_equiv e (open x TC0) (open x TC'), H2: typing_equiv e TZ0 TZ',
    H3: forall x y, typing_equiv e (open x (open_rec 1 y TR0)) (open x (open_rec 1 y TR')) |- _ =>
    rename H1 into HqC; rename H2 into HqZ; rename H3 into HqR end.
  assert (HaZ: G⁏e ⊢ wArg ∶ TZ') by (eapply ty_var_sub; eauto; apply subtyp_tyq; auto).
  assert (HrC: G⁏e ⊢ wObj ∶ open wArg TC').
  { eapply ty_var_sub; [eauto|]. eapply subtyp_trans; [eauto| apply subtyp_tyq; apply HqC]. }
  assert (HR: G⁏e ⊢ open wArg (open_rec 1 wObj TR') <: T0).
  { eapply subtyp_trans; [apply subtyp_tyq; apply tyq_sym; apply HqR| eapply subtyp_trans; eauto]. }
  forwards (R&Tb&HbW&HbYR): (corr_binds Hm HG Hc HbO).
  assert (HUR: U_y = R).
  { destruct (tyq_var_same Hm HG Hc Hwz) as [Heqz|(R'&Tb1'&Tb2'&Hb1'&Hb2')].
    - subst z. forwards Heq: binds_fun HbW Hbz. inverts Heq; auto.
    - forwards Heq1: binds_fun HbW Hb1'. forwards Heq2: binds_fun Hbz Hb2'. inverts Heq1; inverts Heq2; auto. }
  subst U_y.
  forwards (R1&Tb1&ls1&Heq1&Hrec1&Hind1): inert_binds Hm HG HbW. inverts Heq1.
  assert (HrU1: G⁏e ⊢ wObj ∶ open wObj R1).
  { apply prec_gen; auto. eapply prec_rec. eapply prec_and1. apply prec_bind; eauto. }
  assert (HrU2: G⁏e ⊢ wObj ∶ open z R1).
  { eapply ty_var_sub; eauto. apply subtyp_tyq. apply (indep_open_tyq Hind1 eq_refl Hwz). }
  destruct (var_fresh (L \u fv_trm t \u fv TR' \u fv TZ' \u fv TC' \u fv R1 \u ctx_dom G \u ctx_fv G \u dom e \u fv_env e \u \{z})) as [xz Hxz].
  destruct (var_fresh (L \u fv_trm t \u fv TR' \u fv TZ' \u fv TC' \u fv R1 \u ctx_dom G \u ctx_fv G \u dom e \u fv_env e \u \{z} \u \{xz})) as [xc Hxc].
  assert (Hxzc: xc <> xz) by auto.
  assert (Hb0 := Hbody xz ltac:(auto) xc Hxzc ltac:(auto)).
  set (sg := upd (upd (fun v => v) xz wArg) xc wObj).
  assert (Hmk: mok e (ctx_obj_met typing_mode G (objctx_heap z R1) xz TZ' xc TC') G sg).
  { unfold ctx_obj_met. rewrite (sefm_vis Hm). intros v U Hb D HD. inverts Hb as Hb.
    - unfold sg. rewrite upd_eq. simpl.
      rewrite rt_upd2_open_a, rt_upd2_open_z, rt_upd2_open_b, !rt_id; auto.
      eapply weaken_var; eauto. apply ty_var_and; auto. apply ty_var_and; auto.
    - match goal with Hq: ctx_binds _ _ (_ § _ / _ ~ _) |- _ => inverts Hq end.
      + unfold sg. rewrite upd_neq, upd_eq; auto. rewrite rt_upd2_fresh, rt_id; auto. eapply weaken_var; eauto.
      + match goal with Hq: ctx_binds _ _ (ctx_hide _) |- _ => inverts Hq end.
        assert (Hvd: v \in ctx_dom G) by (eapply binds_dom; eauto).
        unfold sg. rewrite !upd_neq; try (intro; subst; auto).
        assert (Hz1: xz \notin ctx_fv G) by auto. assert (Hz2: xc \notin ctx_fv G) by auto.
        rewrite rt_upd2_fresh, rt_id; [| intro Hin; apply Hz1; eapply binds_fv; eauto | intro Hin; apply Hz2; eapply binds_fv; eauto].
        apply ty_var_var. eapply ext_binds; eauto. }
  assert (Hvk: vok (ctx_obj_met typing_mode G (objctx_heap z R1) xz TZ' xc TC') G sg).
  { unfold ctx_obj_met. rewrite (sefm_vis Hm). intros v Hv. inverts Hv.
    - unfold sg. rewrite upd_eq. apply Hvx. apply (sefm_vis Hm).
    - match goal with Hq: ctx_vis _ _ |- _ => inverts Hq end.
      + unfold sg. rewrite upd_neq, upd_eq; auto. apply Hvy. apply (sefm_vis Hm).
      + match goal with Hq: ctx_vis (ctx_hide _) _ |- _ => inverts Hq end. }
  assert (Hek: eok e e sg) by (unfold sg; apply eok_upd; auto; apply eok_upd; auto; apply eok_id).
  pose proof ((proj1 (morph2 e)) _ _ _ _ _ Hb0 _ _ Hmk Hvk Hek) as Hn.
  unfold sg in Hn. rewrite rtrm_upd2_openmet, rt_upd2_openmet, rtrm_id, rt_id in Hn; auto.
  split; [splits; auto|]. split; [|split; [|auto]].
  - eapply fresh_ok_grow; [eassumption|]. intros v Hv. apply in_fvc_lv. exact Hv.
  - exists X (open wArg (open_rec 1 wObj TR')) T1. splits; auto.
    + eapply ty_stack_sub; eauto.
    + intros r y [Hr|Hr] Hb Hy0.
      * destruct ((proj1 tfree_open_rec) _ _ _ _ Hr) as [->|Hr1].
        -- apply (Hro wArg y); auto. left; apply tfree_trm_call_r.
        -- destruct ((proj1 tfree_open_rec) _ _ _ _ Hr1) as [->|Hr2].
           ++ apply (Hro wObj y); auto. left; apply tfree_trm_call_l.
           ++ false.
              assert (Hrt: tfree_trm r (open xz (open_rec 1 xc t))).
              { apply (proj1 tfree_open_rev_rec). apply (proj1 tfree_open_rev_rec). auto. }
              forwards Hvis: (proj1 (tfree_vis Hm)) Hb0 Hrt.
              unfold ctx_obj_met in Hvis. rewrite (sefm_vis Hm) in Hvis.
              forwards Hrf: (proj1 tfree_fv_rec) Hr2.
              inverts Hvis; [auto|]. match goal with Hq: ctx_vis _ _ |- _ => inverts Hq end; [auto|]. match goal with Hq: ctx_vis (ctx_hide _) _ |- _ => inverts Hq end.
      * apply (Hro r y); auto.
    + intros r [Hr|Hr].
      * destruct ((proj1 tfree_open_rec) _ _ _ _ Hr) as [->|Hr1].
        -- apply Hdom. left; apply tfree_trm_call_r.
        -- destruct ((proj1 tfree_open_rec) _ _ _ _ Hr1) as [->|Hr2].
           ++ apply Hdom. left; apply tfree_trm_call_l.
           ++ false.
              assert (Hrt: tfree_trm r (open xz (open_rec 1 xc t))).
              { apply (proj1 tfree_open_rev_rec). apply (proj1 tfree_open_rev_rec). auto. }
              forwards Hvis: (proj1 (tfree_vis Hm)) Hb0 Hrt.
              unfold ctx_obj_met in Hvis. rewrite (sefm_vis Hm) in Hvis.
              forwards Hrf: (proj1 tfree_fv_rec) Hr2.
              inverts Hvis; [auto|]. match goal with Hq: ctx_vis _ _ |- _ => inverts Hq end; [auto|]. match goal with Hq: ctx_vis (ctx_hide _) _ |- _ => inverts Hq end.
      * apply Hdom; auto.
Qed.
End Call.

(* ---------- D23 ---------- *)

Section Lit.
Context {typing_mode: Mode}.

Lemma def_typing_record: forall G Go e d D, G §§ Go ⁏e ⊢ d ∶d D -> record_dec D /\ label_of D = label_of d.
Proof. introv H; inverts H; split; auto; constructor. Qed.

Lemma defs_record: forall G Go e ds TT, G §§ Go ⁏e ⊢ ds ∶ TT ->
  exists ls, record_typ TT ls /\ forall l, l \in ls -> get_def l ds <> None.
Proof.
  introv H; induction H.
  - forwards (Hr&Hl): def_typing_record H. exists \{label_of D}. split.
    + constructor; auto.
    + intros l Hin. rewrite in_singleton in Hin. subst. simpl. rewrite Hl. case_if; discriminate.
  - destruct IHty_defs as (ls&Hr&Hls). forwards (Hrd&Hl): def_typing_record H0.
    exists (ls \u \{label_of D}). split.
    + constructor; auto. intro Hin. apply Hls in Hin. rewrite Hl in Hin. apply Hin. auto.
    + intros l Hin. rewrite in_union in Hin. simpl. case_if; try discriminate.
      destruct Hin as [Hin|Hin]; auto. rewrite in_singleton in Hin. subst. match goal with Hc: ~ _ = _ |- _ => false; apply Hc; rewrite Hl; auto end.
Qed.

Lemma avar_open_inj: forall n x (a b: avar), open_rec n x a = open_rec n x b -> x \notin fv a -> x \notin fv b -> a = b.
Proof.
  intros n x [i|y] [j|z] H Ha Hb; simpl in H.
  - repeat case_if; inverts H; auto. subst; auto.
  - case_if; inverts H. simpl in Hb. false. apply Hb. apply in_singleton_self.
  - case_if; inverts H. simpl in Ha. false. apply Ha. apply in_singleton_self.
  - inverts H; auto.
Qed.

Lemma open_inj_rec: (forall T1 T2 n x, open_rec_typ n x T1 = open_rec_typ n x T2 -> x \notin fv_typ T1 -> x \notin fv_typ T2 -> T1 = T2)
  /\ (forall D1 D2 n x, open_rec_dec n x D1 = open_rec_dec n x D2 -> x \notin fv_dec D1 -> x \notin fv_dec D2 -> D1 = D2).
Proof.
  apply typ_dec_mut; intros;
  match goal with
  | Heq: open_rec_typ _ _ _ = open_rec_typ _ _ ?T2 |- _ => destruct T2; simpl in Heq; inversion Heq; subst; clear Heq
  | Heq: open_rec_dec _ _ _ = open_rec_dec _ _ ?D2 |- _ => destruct D2; simpl in Heq; inversion Heq; subst; clear Heq
  end; simpl in *; f_equal;
  repeat match goal with H: _ \notin _ \u _ |- _ => apply notin_union in H; destruct H end;
  try solve [eapply avar_open_inj; eauto];
  try solve [match goal with IH: forall T2 n x, _ -> _ -> _ -> ?A = T2 |- ?A = _ => eapply IH; eauto end];
  try solve [match goal with IH: forall D2 n x, _ -> _ -> _ -> ?A = D2 |- ?A = _ => eapply IH; eauto end].
  all: reflexivity.
Qed.

Lemma record_dec_open_inv: forall n x d, record_dec (open_rec_dec n x d) -> x \notin fv_dec d -> record_dec d.
Proof.
  intros n x [L t0 t1|a t0 t1|m t0 t1 t2] H Hx; simpl in *; inversion H; subst;
  repeat match goal with H: _ \notin _ \u _ |- _ => apply notin_union in H; destruct H end.
  all: first [ constructor; fail
             | match goal with Hq: typ_bot = open_rec_typ _ _ ?t |- _ => destruct t; inverts Hq; constructor end
             | match goal with Hq: open_rec_typ _ _ _ = open_rec_typ _ _ _ |- _ => forwards Heq: (proj1 open_inj_rec) Hq; auto; subst; constructor end ].
Qed.

Lemma record_typ_open_inv: forall n x R ls, record_typ (open_rec_typ n x R) ls -> x \notin fv_typ R -> record_typ R ls.
Proof.
  introv H. remember (open_rec_typ n x R) as R'. revert R HeqR'.
  induction H; intros R0 HeqR' Hx; destruct R0; simpl in HeqR'; inverts HeqR'; simpl in Hx.
  - subst l. rewrite open_dec_label. constructor; auto. eapply record_dec_open_inv; eauto.
  - apply notin_union in Hx. destruct Hx as [Hx1 Hx2].
    destruct R0_2; simpl in H5; inverts H5. simpl in Hx2. subst l. rewrite open_dec_label.
    constructor; eauto.
    + eapply record_dec_open_inv; eauto.
    + rewrite <- (open_dec_label n x). auto.
Qed.

Lemma push_cons: forall (e: env var) x v, (e & x ~ v) = cons (x,v) e.
Proof. intros. rewrite LibEnv.EnvOps.concat_def, LibEnv.EnvOps.single_def. simpl. reflexivity. Qed.

Definition dv (e: renv) (t: var) := match get t e with Some y => y | None => t end.

Lemma deref_avar_get: forall e t, ok e -> (forall v w, binds v w e -> w \notin dom e) ->
  deref e (avar_f t) = avar_f (dv e t).
Proof.
  intros e; induction e using env_ind; intros t Ho Hv.
  - unfold dv. rewrite get_empty. rewrite LibEnv.EnvOps.empty_def. reflexivity.
  - destruct (ok_push_inv Ho) as [Hoe Hxe].
    assert (Hve: forall v0 w, binds v0 w e -> w \notin dom e).
    { intros v0 w Hb. assert (Hvx: v0 <> x) by (intro; subst; eapply binds_fresh_inv; eauto).
      forwards Hd: Hv v0 w. apply binds_push_neq; auto. rewrite dom_push in Hd. auto. }
    assert (Hvn: v \notin dom e).
    { forwards Hd: Hv x v. apply binds_push_eq. rewrite dom_push in Hd. auto. }
    rewrite push_cons. unfold deref, deref_avar. simpl. fold (@deref_base avar AvarSubstVar e).
    unfold dv. rewrite <- push_cons. rewrite get_push. case_if.
    + forwards Hi: IHe v; auto. unfold dv in Hi. rewrite get_none in Hi; auto.
    + forwards Hi: IHe t; auto.
Qed.

Lemma deref_def_label: forall e d, label_of (deref_def e d) = label_of d.
Proof. intros e []; reflexivity. Qed.

Lemma deref_hasnt: forall e ds l, defs_hasnt ds l -> defs_hasnt (deref_defs_fix e ds) l.
Proof.
  intros e ds l; induction ds; unfold defs_hasnt in *; simpl; intros H; auto.
  rewrite deref_def_label. case_if; auto.
Qed.

Lemma deref_defs_typing: forall G Go e0 ds T, G §§ Go ⁏e0 ⊢ ds ∶ T -> forall e, ok e ->
  (forall v w, binds v w e -> w \notin dom e) ->
  (forall t F, G §§& Go ⁏e0 ⊢ t ∶ F -> vis_var typing_mode (G §§& Go) t ->
     G §§& Go ⁏e0 ⊢ dv e t ∶ F /\ vis_var typing_mode (G §§& Go) (dv e t)) ->
  G §§ Go ⁏e0 ⊢ deref_defs_fix e ds ∶ T.
Proof.
  introv H; induction H; introv Ho Hv Hf; simpl.
  - apply ty_defs_one. inverts H; simpl.
    + eapply ty_def_typ; eauto.
    + rewrite (deref_avar_get _ Ho Hv). match goal with Ht: _ ⁏ _ ⊢ t ∶ _, Hvv: _ -> ctx_vis _ t |- _ => destruct (Hf _ _ Ht Hvv) end.
      apply ty_def_fld; auto.
    + eapply ty_def_met; eauto.
  - apply ty_defs_cons; auto.
    + inverts H0; simpl.
      * eapply ty_def_typ; eauto.
      * rewrite (deref_avar_get _ Ho Hv). match goal with Ht: _ ⁏ _ ⊢ t ∶ _, Hvv: _ -> ctx_vis _ t |- _ => destruct (Hf _ _ Ht Hvv) end.
        apply ty_def_fld; auto.
      * eapply ty_def_met; eauto.
    + rewrite deref_def_label. apply deref_hasnt; auto.
Qed.
End Lit.

Section LitHeap.
Context {typing_mode: Mode}.
Context (e: renv).

Lemma okm_met_lh: forall G G' x0 T s a b x y TZ TC,
  mok e (G § x0 / v_self ~ open x0 T) G' s -> vok (G § x0 / v_self ~ open x0 T) G' s ->
  a \notin ctx_dom (G § x0 / v_self ~ open x0 T) \u ctx_fv (G § x0 / v_self ~ open x0 T) \u fv TZ \u fv TC \u \{x0} \u fv T ->
  b \notin ctx_dom (G § x0 / v_self ~ open x0 T) \u ctx_fv (G § x0 / v_self ~ open x0 T) \u fv TZ \u fv TC \u \{x0} \u fv T \u \{a} ->
  x \notin ctx_dom G' -> y <> x -> y \notin ctx_dom G' ->
  mok e (ctx_obj_met typing_mode G (objctx_lit x0 T) a TZ b TC)
        (ctx_obj_met typing_mode G' (objctx_heap (s x0) (rt s T)) x (rt s TZ) y (rt s TC)) (upd (upd s a x) b y) /\
  vok (ctx_obj_met typing_mode G (objctx_lit x0 T) a TZ b TC)
        (ctx_obj_met typing_mode G' (objctx_heap (s x0) (rt s T)) x (rt s TZ) y (rt s TC)) (upd (upd s a x) b y).
Proof.
  introv Hm Hv Ha Hb Hx Hyx Hy.
  set (G0 := G § x0 / v_self ~ open x0 T) in *.
  assert (HTZ: rt s TZ = rt (upd s a x) TZ) by (rewrite rt_upd_fresh; auto).
  assert (Hba: b <> a) by auto.
  assert (Hm0: mok e (vis_hide typing_mode G0) (vis_hide typing_mode G') s)
    by (destruct (mode_visibility' typing_mode); auto using mok_hide).
  assert (Hv0: vok (vis_hide typing_mode G0) (vis_hide typing_mode G') s)
    by (destruct (mode_visibility' typing_mode); auto using vok_hide).
  assert (Hd0: forall G1, ctx_dom (vis_hide typing_mode G1) = ctx_dom G1)
    by (intros; destruct (mode_visibility' typing_mode); auto).
  assert (Hf0: forall G1, ctx_fv (vis_hide typing_mode G1) = ctx_fv G1)
    by (intros; destruct (mode_visibility' typing_mode); auto).
  assert (Gen: forall TC0 TC0', TC0' = rt (upd (upd s a x) b y) TC0 ->
     mok e (vis_hide typing_mode G0 § a / v_par ~ TZ § b / v_recv ~ TC0)
           (vis_hide typing_mode G' § x / v_par ~ rt s TZ § y / v_recv ~ TC0')
           (upd (upd s a x) b y) /\
     vok (vis_hide typing_mode G0 § a / v_par ~ TZ § b / v_recv ~ TC0)
           (vis_hide typing_mode G' § x / v_par ~ rt s TZ § y / v_recv ~ TC0')
           (upd (upd s a x) b y)).
  { intros TC0 TC0' ->. rewrite HTZ. split.
    - apply mok_push; simpl; try rewrite Hd0; try rewrite Hf0; auto.
      apply mok_push; try rewrite Hd0; try rewrite Hf0; auto.
    - apply vok_push; simpl; try rewrite Hd0; auto. apply vok_push; try rewrite Hd0; auto. }
  unfold ctx_obj_met. simpl. apply Gen. simpl.
  rewrite rt_upd2_open_a, rt_upd2_open_z, rt_upd2_open_b; auto.
Qed.

Ltac fresh_y L := let y := fresh "y" in let Hy := fresh "Hy" in destruct (var_fresh L) as [y Hy].

Lemma lit_heap_def: forall G0 Go e0 d D, G0 §§ Go ⁏e0 ⊢ d ∶d D -> forall x0 T, Go = objctx_lit x0 T ->
  forall G' sg, mok e (G0 § x0 / v_self ~ open x0 T) G' sg -> vok (G0 § x0 / v_self ~ open x0 T) G' sg -> eok e0 e sg ->
  G' §§ objctx_heap (sg x0) (rt sg T) ⁏e ⊢ rdef sg d ∶d rd sg D.
Proof.
  introv H; inverts H; introv HGo Hmk Hvk Hek; subst; simpl.
  - apply ty_def_typ with (L := L \u fv T \u fv U \u dom e0 \u fv_env e0). intros x Hx.
    fresh_y (L \u fv T \u fv U \u dom e0 \u fv_env e0).
    repeat match goal with H: _ \notin _ \u _ |- _ => apply notin_union in H; destruct H end.
    rewrite <- (@rt_upd_open T sg y x 0), <- (@rt_upd_open U sg y x 0) by assumption.
    eapply tyq_rt; [apply H0; assumption| apply eok_upd; assumption].
  - apply ty_def_fld.
    + intros Hv. apply Hvk. match goal with Hc: _ -> ctx_vis _ _ |- _ => apply Hc; exact Hv end.
    + eapply morph_var; [eassumption| exact Hmk| exact Hek].
  - apply ty_def_met with (L := ctx_dom G'). intros xz Hxz xc Hneq Hxc.
    set (G1 := G0 § x0 / v_self ~ open x0 T) in *.
    fresh_y (L \u fv_trm t \u fv TR \u fv TZ \u fv TC \u ctx_dom G1 \u ctx_fv G1 \u \{x0} \u fv T \u dom e0 \u fv_env e0).
    rename y into a. rename Hy into Ha. assert (Ha0 := Ha).
    fresh_y (L \u fv_trm t \u fv TR \u fv TZ \u fv TC \u ctx_dom G1 \u ctx_fv G1 \u \{x0} \u fv T \u dom e0 \u fv_env e0 \u \{a}).
    rename y into b. rename Hy into Hb. assert (Hb0 := Hb).
    assert (Fa: a \notin ctx_dom G1 \u ctx_fv G1 \u fv TZ \u fv TC \u \{x0} \u fv T) by (intro Hin; apply Ha0; repeat rewrite in_union in *; tauto).
    assert (Fb: b \notin ctx_dom G1 \u ctx_fv G1 \u fv TZ \u fv TC \u \{x0} \u fv T \u \{a}) by (intro Hin; apply Hb0; repeat rewrite in_union in *; tauto).
    destruct (@okm_met_lh G0 G' x0 T sg a b xz xc TZ TC Hmk Hvk Fa Fb Hxz Hneq Hxc) as [Hmk2 Hvk2].
    repeat match goal with H: _ \notin _ \u _ |- _ => apply notin_union in H; destruct H end.
    assert (Hab: a <> b) by (intro; subst; match goal with H: b \notin \{b} |- _ => apply H; apply in_singleton_self end).
    replace (open xz (open_rec 1 xc (rtrm sg t))) with (rtrm (upd (upd sg a xz) b xc) (open a (open_rec 1 b t)))
      by (apply rtrm_upd2_openmet; assumption).
    rewrite <- (@rt_upd2_openmet TR sg a b xz xc) by auto.
    assert (Hl0: a \notin L) by assumption. assert (Hl1: b \notin L) by assumption.
    match goal with Hbd: forall xz, xz \notin L -> forall xc, xc <> xz -> _ |- _ => pose proof ((proj1 (morph2 e)) _ _ _ _ _ (Hbd a Hl0 b (fun H => Hab (eq_sym H)) Hl1) _ _ Hmk2 Hvk2) as Hn end.
    apply Hn. apply eok_upd; try assumption. apply eok_upd; assumption.
Qed.

Lemma lit_heap: forall G0 Go e0 ds TT, G0 §§ Go ⁏e0 ⊢ ds ∶ TT -> forall x0 T, Go = objctx_lit x0 T ->
  forall G' sg, mok e (G0 § x0 / v_self ~ open x0 T) G' sg -> vok (G0 § x0 / v_self ~ open x0 T) G' sg -> eok e0 e sg ->
  G' §§ objctx_heap (sg x0) (rt sg T) ⁏e ⊢ rdefs sg ds ∶ rt sg TT.
Proof.
  introv H; induction H; introv HGo Hmk Hvk Hek; subst; simpl.
  - apply ty_defs_one. eapply lit_heap_def; eauto.
  - apply ty_defs_cons; eauto.
    + eapply lit_heap_def; eauto.
    + rewrite rdef_label. apply defs_hasnt_r; auto.
Qed.
End LitHeap.

(* ---------- D24 ---------- *)

Lemma k_after_kind: forall {typing_mode: Mode} G, inert G -> forall x vk1 vk2 T1 T2 G1 G2,
  ctx_binds_k_after x vk1 T1 G G1 -> ctx_binds_k_after x vk2 T2 G G2 -> vk1 = vk2.
Proof.
  intros tm G HG; induction HG; intros x0 vk1 vk2 T1 T2 G1 G2 K1 K2; inverts K1; inverts K2; auto; try congruence; eauto.
Qed.

Lemma corr_ref: forall {typing_mode: Mode} G e, renv_corr G e -> forall w y, binds w y e ->
  exists Tw G2, ctx_binds_k_after w v_ref Tw G G2.
Proof.
  introv Hc; induction Hc; introv Hb.
  - false. eapply binds_empty_inv; eauto.
  - apply binds_push_inv in Hb. destruct Hb as [(->&->)|(?&Hb)]; eauto.
Qed.

Lemma vals_not_keys: forall {typing_mode: Mode} G e, inert G -> renv_corr G e -> forall v w, binds v w e -> w \notin dom e.
Proof.
  introv HG Hc Hb Hin. forwards (Ty&G3&Hk1): corr_loc HG Hc Hb.
  forwards (y'&Hb'): get_some Hin. forwards (Tw&G2&Hk2): corr_ref Hc Hb'.
  forwards: k_after_kind HG Hk1 Hk2. discriminate.
Qed.

Lemma deref_has: forall e ds f a', defs_has (deref_defs_fix e ds) (def_fld f a') ->
  exists a, defs_has ds (def_fld f a) /\ deref e a = a'.
Proof.
  intros e ds; induction ds; unfold defs_has; simpl; introv H; [discriminate|].
  rewrite deref_def_label in H. case_if.
  - inverts H as Hd. destruct d; simpl in Hd; inverts Hd. exists a. split; auto.
  - forwards (a&Ha&Hd): IHds H. exists a. split; auto.
Qed.

Lemma has_tfree: forall ds f t, defs_has ds (def_fld f (avar_f t)) -> tfree_defs t ds.
Proof.
  intros ds; induction ds; unfold defs_has; simpl; introv H; [discriminate|].
  case_if in H.
  - inverts H. apply tfree_defs_cons_r. constructor.
  - apply tfree_defs_cons_l. eapply IHds; eauto.
Qed.

Lemma defs_fld_var: forall {typing_mode: Mode} G Go e ds T, G §§ Go ⁏e ⊢ ds ∶ T -> forall f a,
  defs_has ds (def_fld f a) -> exists t, a = avar_f t.
Proof.
  introv H; induction H; introv Hd; unfold defs_has in Hd; simpl in Hd.
  - case_if in Hd; try discriminate. inverts Hd. inverts H. eauto.
  - case_if in Hd; eauto. inverts Hd. inverts H0. eauto.
Qed.

Lemma in_fvh_push: forall (Σ: heap) y it, y \in fv_heap (Σ & y ~ it).
Proof. intros. rewrite in_union. left. rewrite dom_push. rewrite in_union, in_singleton. auto. Qed.

Section LetObj.
Context {typing_mode: Mode}.
Context (Hm: sefm typing_mode).
Context (Old: vars).
Context (fs0: stack).

Lemma pres_let_obj: forall G T ds t St Σ e Lv y w,
  Inv Old fs0 G (config_mk (trm_lit (lit_obj T ds) t) St Σ e Lv) ->
  y \notin fv_config (config_mk (trm_lit (lit_obj T ds) t) St Σ e Lv) ->
  w \notin fv_config (config_mk (trm_lit (lit_obj T ds) t) St Σ e Lv) ->
  w <> y -> y \notin Old ->
  exists G', Inv Old fs0 G' (config_mk (open w t) St (Σ & y ~ item_obj (deref_defs (e & w ~ y) (open w ds))) (e & w ~ y)
     (fv_config (config_mk (trm_lit (lit_obj T ds) t) St Σ e Lv))).
Proof.
  introv HI Hfy Hfw Hwy HyO.
  set (C := fv_config (config_mk (trm_lit (lit_obj T ds) t) St Σ e Lv)) in *.
  destruct HI as ((HG&Hc&Hoe&HoS&Hit&Href)&Hf&(X&T0&T1&HS&Ht&Hst&Hro&Hdom)&Hnf).
  forwards (L&Tl&U&Hl&Hbody&HU): inv_lit Ht; eauto.
  inverts Hl as Hds Hind.
  rewrite (sefm_objlit Hm) in Hbody.
  assert (HinC: forall v, v \in ctx_dom G \/ v \in ctx_fv G -> v \in C) by (intros; apply Hf; auto).
  assert (HtC: forall v, v \in fv_trm (trm_lit (lit_obj T ds) t) -> v \in C) by (intros v Hv; unfold C; rewrite !in_union; auto).
  assert (HTC: forall v, v \in fv T -> v \in C) by (intros v Hv; apply HtC; simpl; rewrite !in_union; auto).
  assert (HdsC: forall v, v \in fv_defs ds -> v \in C) by (intros v Hv; apply HtC; simpl; rewrite !in_union; auto).
  assert (HtC': forall v, v \in fv_trm t -> v \in C) by (intros v Hv; apply HtC; simpl; rewrite !in_union; auto).
  assert (HeC: forall v, v \in dom e -> v \in C) by (intros v Hv; unfold C; rewrite !in_union; tauto).
  assert (HefC: forall v, v \in fv_env e -> v \in C) by (intros v Hv; unfold C; rewrite !in_union; tauto).
  assert (HΣC: forall v, v \in dom Σ -> v \in C) by (intros v Hv; unfold C; rewrite !in_union; tauto).
  assert (Hyd: y \notin ctx_dom G) by (intro Hin; apply Hfy; auto).
  assert (Hyf: y \notin ctx_fv G) by (intro Hin; apply Hfy; auto).
  assert (Hwd: w \notin ctx_dom G) by (intro Hin; apply Hfw; auto).
  assert (Hwf: w \notin ctx_fv G) by (intro Hin; apply Hfw; auto).
  assert (HyT: y \notin fv T) by (intro Hin; apply Hfy; auto).
  assert (HwT: w \notin fv T) by (intro Hin; apply Hfw; auto).
  assert (Hwe: w # e) by (intro Hin; apply Hfw; auto).
  assert (HyΣ: y # Σ) by (intro Hin; apply Hfy; auto).
  set (TT := typ_and (typ_bnd T) mutbot).
  destruct (var_fresh (L \u L0 \u fv T \u fv_defs ds \u fv_trm t \u fv U \u ctx_dom G \u ctx_fv G \u dom e \u fv_env e \u \{y} \u \{w})) as [x Hx].
  repeat match goal with H: x \notin _ \u _ |- _ => apply notin_union in H; destruct H end.
  assert (Hxy: x <> y) by (intro; subst; match goal with H: y \notin \{y} |- _ => apply H; apply in_singleton_self end).
  assert (Hxw: x <> w) by (intro; subst; match goal with H: w \notin \{w} |- _ => apply H; apply in_singleton_self end).
  forwards (ls&Hrec&_): defs_record (Hds x ltac:(auto)).
  assert (HrT: record_typ T ls) by (eapply record_typ_open_inv; eauto).
  set (G1 := G § y / v_loc ~ TT).
  set (G' := G1 § w / v_ref ~ TT).
  set (e' := e & w ~ y).
  assert (HTTy: y \notin fv TT).
  { intro Hin. unfold TT in Hin. simpl in Hin. repeat rewrite in_union in Hin. repeat rewrite in_empty in Hin. intuition. }
  assert (HTTw: w \notin fv TT).
  { intro Hin. unfold TT in Hin. simpl in Hin. repeat rewrite in_union in Hin. repeat rewrite in_empty in Hin. intuition. }
  assert (HTTx: x \notin fv TT).
  { intro Hin. unfold TT in Hin. simpl in Hin. repeat rewrite in_union in Hin. repeat rewrite in_empty in Hin. intuition. }
  assert (Hwd1: w \notin ctx_dom G1).
  { unfold G1. simpl. rewrite notin_union. split; auto. }
  assert (Hwf1: w \notin ctx_fv G1).
  { unfold G1. simpl. rewrite notin_union. split; auto. }
  assert (HG1: inert G1).
  { apply inert_push; auto.
    - constructor.
    - apply inert_typ_obj; [eexists; eauto| |auto].
      unfold refcap_inert_type. rewrite (sefm_refcaps Hm). constructor. }
  assert (HG': inert G').
  { apply inert_push; auto.
    - constructor.
    - apply inert_typ_obj; [eexists; eauto| |auto].
      unfold refcap_inert_type. rewrite (sefm_refcaps Hm). constructor. }
  assert (Hc': renv_corr G' e').
  { eapply renv_corr_ref with (G2 := G1) (G3 := G) (Ty := TT).
    - apply ctx_binds_k_e.
    - apply ctx_binds_k_e.
    - apply typ_corr_obj. rewrite (sefm_corr Hm). exists typ_bot. split; reflexivity.
    - apply renv_corr_push; auto. apply renv_corr_push; auto. }
  assert (Hpx: pext G G') by (unfold G', G1; apply pext_push; auto).
  assert (Hei: eincl e e') by (intros v w0 Hb; apply binds_push_neq; auto; intro; subst; apply Hwe; eapply get_some_inv; eauto).
  assert (Hoe': ok e') by (unfold e'; apply ok_push; auto).
  assert (Hbw: ctx_binds w TT G') by apply ctx_binds_e.
  assert (Hby: ctx_binds y TT G') by (apply ctx_binds_n; auto; apply ctx_binds_e).
  assert (Hbwy: binds w y e') by (unfold e'; apply binds_push_eq).
  assert (Hwy': tyq_var e' w y) by (apply tyq_var_binds; auto).
  assert (Hvw: ctx_vis G' w) by apply ctx_vis_e.
  assert (HwoT: forall D, ext G' D -> D⁏e' ⊢ w ∶ open w T).
  { intros D HD. eapply weaken_var; eauto. apply prec_gen; auto. eapply prec_rec. eapply prec_and1. apply prec_bind; eauto. }
  (* the object's definitions, typed at the heap *)
  set (sg := upd (fun v => v) x w).
  assert (Hmk: mok e' (G § x / v_self ~ open x T) G' sg).
  { intros v V Hb D HD. inverts Hb as Hne Hb.
    - unfold sg. rewrite upd_eq. rewrite rt_upd_open, rt_id; auto.
    - unfold sg. rewrite upd_neq; auto. rewrite rt_upd_fresh, rt_id.
      + apply ty_var_var. eapply ext_binds; eauto. eapply ext_binds; [apply pext_ext; exact Hpx| exact Hb].
      + intro Hin. match goal with H: x \notin ctx_fv G |- _ => apply H end. eapply binds_fv; eauto. }
  assert (Hvk: vok (G § x / v_self ~ open x T) G' sg).
  { intros v Hv. destruct (classic (v = x)) as [->|Hne].
    - unfold sg. rewrite upd_eq. auto.
    - unfold sg. rewrite upd_neq; auto. eapply pext_vis; eauto. eapply vis_push_inv; eauto. }
  assert (Hek: eok e e' sg) by (unfold sg; apply eok_upd; auto; apply eok_id_incl; auto).
  pose proof (@lit_heap _ e' _ _ _ _ _ (Hds x ltac:(auto)) x T eq_refl G' sg Hmk Hvk Hek) as Hlh.
  unfold sg in Hlh. rewrite upd_eq, rt_upd_fresh, rt_id, rdefs_upd_open, rdefs_id, rt_upd_open, rt_id in Hlh; auto.
  assert (Hgi: gincl G G') by (apply ext_gincl; apply pext_ext; auto).
  assert (Hvnk: forall v w0, binds v w0 e' -> w0 \notin dom e') by (eapply vals_not_keys; eauto).
  assert (Hfd: forall t0 F, G' §§& objctx_heap w T ⁏e' ⊢ t0 ∶ F -> vis_var typing_mode (G' §§& objctx_heap w T) t0 ->
     G' §§& objctx_heap w T ⁏e' ⊢ dv e' t0 ∶ F /\ vis_var typing_mode (G' §§& objctx_heap w T) (dv e' t0)).
  { simpl. intros t0 F Ht0 Hv0. unfold dv. destruct (get t0 e') as [yv|] eqn:Hg; [|auto].
    assert (Hg': binds t0 yv e') by exact Hg.
    forwards (R&Tb&HbR&HbY): corr_binds Hm HG' Hc' Hg'.
    forwards (_&Hph): (proj1 (gen_to_tight Hm HG' Hc')) Ht0; eauto.
    split.
    - eapply phi_sound; [exact Hm| exact HG'| exact HbY|].
      eapply (alias_dom_phi Hm HG' Hc' HbR HbY (tyq_var_binds Hg')); [intros z0; simpl; apply ts_bot| exact Hph].
    - intros _. eapply inert_vis; eauto. }
  assert (Hds': G' §§ objctx_heap w T ⁏e' ⊢ deref_defs_fix e' (open w ds) ∶ open w T)
    by (eapply deref_defs_typing; eauto).
  assert (Hfl: forall f yv, defs_has (deref_defs_fix e' (open w ds)) (def_fld f (avar_f yv)) ->
     exists t0, defs_has (open w ds) (def_fld f (avar_f t0)) /\ binds t0 yv e' /\
       (t0 = w \/ tfree_trm t0 (trm_lit (lit_obj T ds) t))).
  { intros f yv Hh. forwards (a&Ha&Hda): deref_has Hh.
    forwards (t0&->): defs_fld_var Hlh Ha.
    assert (Ht0: t0 = w \/ tfree_trm t0 (trm_lit (lit_obj T ds) t)).
    { forwards Htf: has_tfree Ha. destruct ((proj2 (proj2 (proj2 tfree_open_rec))) _ _ _ _ Htf) as [->|Htf']; auto.
      right. apply tfree_trm_lit_l. apply tfree_lit_obj. auto. }
    assert (Hin: t0 \in dom e').
    { destruct Ht0 as [->|Ht0].
      - eapply get_some_inv; eauto.
      - unfold e'. rewrite dom_push, in_union. right. apply Hdom. auto. }
    forwards (yv'&Hb'): get_some Hin.
    rewrite (deref_avar_get _ Hoe' Hvnk) in Hda. unfold dv in Hda. unfold binds in Hb'. rewrite Hb' in Hda. inverts Hda.
    exists t0. splits; auto. }
  assert (Hnew: item_ok G' e' y (item_obj (deref_defs e' (open w ds)))).
  { exists T typ_bot (deref_defs e' (open w ds)) G w typ_bot. splits; auto.
    - apply ctx_binds_k_n; [intro; subst; auto|]. apply ctx_binds_k_e.
    - intros f yv Hh. forwards (t0&_&Hb0&_): Hfl Hh. eapply corr_loc; eauto. }
  assert (Hmk2: mok e' (G § x / v_let ~ TT) G' sg).
  { intros v V Hb D HD. inverts Hb as Hne Hb.
    - unfold sg. rewrite upd_eq. rewrite rt_upd_fresh, rt_id; auto. apply ty_var_var. eapply ext_binds; eauto.
    - unfold sg. rewrite upd_neq; auto. rewrite rt_upd_fresh, rt_id.
      + apply ty_var_var. eapply ext_binds; [exact HD|]. eapply ext_binds; [apply pext_ext; exact Hpx| exact Hb].
      + intro Hin. match goal with H: x \notin ctx_fv G |- _ => apply H end. eapply binds_fv; eauto. }
  assert (Hvk2: vok (G § x / v_let ~ TT) G' sg).
  { intros v Hv. destruct (classic (v = x)) as [->|Hne].
    - unfold sg. rewrite upd_eq. auto.
    - unfold sg. rewrite upd_neq; auto. eapply pext_vis; eauto. eapply vis_push_inv; eauto. }
  assert (Hb0: G § x / v_let ~ TT ⁏e ⊢ open x t ∶ U) by (apply Hbody; auto).
  pose proof ((proj1 (morph2 e')) _ _ _ _ _ Hb0 _ _ Hmk2 Hvk2 Hek) as Hn.
  unfold sg in Hn. rewrite rtrm_upd_open, rtrm_id, rt_upd_fresh, rt_id in Hn; auto.
  assert (Hdom1: forall r, tfree_trm r t -> r \in dom e) by (intros r Hr; apply Hdom; left; apply tfree_trm_lit_r; auto).
  assert (Hdom2: forall r, tfree_stack r X -> r \in dom e) by (intros r Hr; apply Hdom; right; auto).
  assert (Hdw: forall r, r \in dom e -> r <> w) by (intros r Hr Heq; subst; auto).
  exists G'. splits.
  - splits; auto.
    + intros y0 it Hb. apply binds_push_inv in Hb. destruct Hb as [(->&->)|(Hne&Hb)].
      * exact Hnew.
      * eapply item_ok_push; [eapply item_ok_push; eauto| auto| intros ? ? ?; auto].
    + intros w0 Tw0 G0 Hk0. unfold G', G1 in Hk0. inverts Hk0 as Hne0 Hk0.
      * exists y. auto.
      * inverts Hk0 as Hne1 Hk1. forwards (y0&Hy0): Href Hk1. exists y0. apply Hei; auto.
  - intros v Hv.
    assert (Hv': v \in C \/ v = y \/ v = w).
    { destruct Hv as [Hv|Hv]; unfold G', G1, TT in Hv; simpl in Hv; repeat rewrite in_union in Hv;
      repeat rewrite in_singleton in Hv; repeat rewrite in_empty in Hv; intuition. }
    destruct Hv' as [Hv'|[Hvy|Hvw']]; [| subst v| subst v].
    + apply in_fvc_lv. exact Hv'.
    + pose proof (in_fvh_push Σ y (item_obj (deref_defs e' (open w ds)))) as Hq0. simpl. rewrite !in_union in *. tauto.
    + assert (Hq0: w \in dom e') by (eapply get_some_inv; eauto). simpl. unfold e' in Hq0. rewrite !in_union. tauto.
  - exists X U T1. splits; auto.
    + eapply wk_stack; eauto. eapply ty_stack_sub; eauto.
    + intros r y0 [Hr|Hr] Hb Hy0.
      * destruct ((proj1 tfree_open_rec) _ _ _ _ Hr) as [->|Hr'].
        -- unfold e' in Hb. apply binds_push_eq_inv in Hb. subst. contradiction.
        -- unfold e' in Hb. apply binds_push_neq_inv in Hb; [|apply Hdw; auto].
           eapply ro_ok_mono; eauto. apply (Hro r y0); auto. left; apply tfree_trm_lit_r; auto.
      * unfold e' in Hb. apply binds_push_neq_inv in Hb; [|apply Hdw; auto].
        eapply ro_ok_mono; eauto.
    + intros r [Hr|Hr].
      * destruct ((proj1 tfree_open_rec) _ _ _ _ Hr) as [->|Hr'].
        -- eapply get_some_inv; eauto.
        -- unfold e'. rewrite dom_push, in_union. right. auto.
      * unfold e'. rewrite dom_push, in_union. right. auto.
  - intros y0 ds1 f yv S0 U0 Hb Hy0 Hh Hyv Hp.
    apply binds_push_inv in Hb. destruct Hb as [(->&Heq)|(Hne&Hb)].
    + inverts Heq. destruct (Hfl f yv Hh) as (t0&Hh0&Hbt0&Ht0).
      destruct Ht0 as [->|Ht0].
      * forwards Heq: binds_functional Hbt0 Hbwy. subst. contradiction.
      * assert (Hrd: t0 \in dom e) by (apply Hdom; left; auto).
        assert (Hb1: binds t0 yv e) by (unfold e' in Hbt0; apply binds_push_neq_inv in Hbt0; auto).
        assert (Hro1: ro_ok G' e' t0) by (eapply ro_ok_mono; eauto).
        forwards (F&HtF&HcF): defs_fld_typing Hlh Hh0. simpl in HtF.
        assert (HpF: prec G' w (typ_rcd (dec_fld f F F))) by (eapply prec_of_bind; eauto).
        forwards ->: prec_fld Hm HG' Hp.
        assert (HFF: tyq_typ e' F U0) by (apply (fld_alias_q Hm HG' Hc' Hwy' HpF Hp)).
        forwards (_&Hph): (proj1 (gen_to_tight Hm HG' Hc')) HtF; eauto.
        eapply bm_tyq; [exact HFF|]. eapply (phi_bm Hm HG' Hc'); eauto.
    + assert (Hy0w: y0 <> w) by (intro; subst; apply Hfw; apply HΣC; eapply get_some_inv; eauto).
      forwards Hp1: prec_strengthen Hp Hy0w. forwards Hp2: prec_strengthen Hp1 Hne.
      eapply bm_ctx_mono; [exact Hgi| exact Hei| eapply Hnf; eauto].
Qed.
End LetObj.

(* ---------- D25 ---------- *)

Lemma av_fv_open: forall (a: avar) k y v, v \in fv (open_rec k y a) -> v \in fv a \/ v = y.
Proof.
  intros [i|z] k y v H; simpl in *; [case_if; simpl in H|]; auto;
  try (rewrite in_singleton in H; auto); try (rewrite in_empty in H; contradiction).
Qed.

Lemma fv_open_rec:
  (forall T k y v, v \in fv_typ (open_rec_typ k y T) -> v \in fv_typ T \/ v = y) /\
  (forall D k y v, v \in fv_dec (open_rec_dec k y D) -> v \in fv_dec D \/ v = y).
Proof.
  apply typ_dec_mut; intros; simpl in *;
  repeat match goal with H: _ \in _ \u _ |- _ => rewrite in_union in H; destruct H as [H|H] end;
  repeat rewrite in_union;
  try solve [rewrite in_empty in *; contradiction];
  try solve [match goal with IH: forall k y v, v \in ?F (open_rec_typ k y ?T) -> _, H: _ \in ?F (open_rec_typ _ _ ?T) |- _ =>
    destruct (IH _ _ _ H); auto end];
  try solve [match goal with IH: forall k y v, v \in ?F (open_rec_dec k y ?T) -> _, H: _ \in ?F (open_rec_dec _ _ ?T) |- _ =>
    destruct (IH _ _ _ H); auto end].
  all: destruct (@av_fv_open _ _ _ _ H); tauto.
Qed.

Lemma notin_fv_open: forall T k y x, x \notin fv_typ T -> x <> y -> x \notin fv_typ (open_rec_typ k y T).
Proof. introv H1 H2 Hin. destruct ((proj1 fv_open_rec) _ _ _ _ Hin); auto. Qed.

Lemma av_open_bneq: forall (a: avar) n k y, k <> n -> (avar_b n <> a <-> avar_b n <> open_rec k y a).
Proof.
  intros [i|z] n k y Hk; simpl; [case_if|]; split; intros H Heq; try discriminate; subst; auto.
  inverts Heq. auto.
Qed.

Ltac indep_ctor := first [ eapply typ_indep_and | eapply typ_indep_or | eapply typ_indep_fld
  | eapply typ_indep_typ_b | eapply typ_indep_fun_b | eapply typ_indep_bnd_b | eapply typ_indep_met_b ].
Ltac indep_ih :=
  match goal with
  | |- typ_indep (avar_b ?m) (open_rec_typ ?k' ?y ?T0) =>
    match goal with IH: forall n k y, k <> n -> (typ_indep (avar_b n) T0 <-> _), Hh: typ_indep (avar_b m) T0 |- _ =>
      apply (proj1 (IH m k' y ltac:(lia))); exact Hh end
  | |- typ_indep (avar_b ?m) ?T0 =>
    match goal with IH: forall n k y, k <> n -> (typ_indep (avar_b n) T0 <-> _), Hh: typ_indep (avar_b m) (open_rec_typ ?k' ?y T0) |- _ =>
      apply (proj2 (IH m k' y ltac:(lia))); exact Hh end
  end.

Lemma indep_open_other_rec:
  (forall T n k y, k <> n -> (typ_indep (avar_b n) T <-> typ_indep (avar_b n) (open_rec_typ k y T))) /\
  (forall D n k y, k <> n -> (typ_indep (avar_b n) (typ_rcd D) <-> typ_indep (avar_b n) (typ_rcd (open_rec_dec k y D)))).
Proof.
  apply typ_dec_mut; intros.
  all: try solve [simpl; apply H; auto].
  all: try solve [simpl; split; intro Hi; apply typ_indep_nulary; constructor].
  all: try solve [simpl; split; intro Hi; (inverts Hi as Hn; [inverts Hn|]); indep_ctor; indep_ih].
  simpl. split; intro Hi; (inverts Hi as Hn; [inverts Hn| |]).
  - apply typ_indep_sel; first [apply (proj1 (@av_open_bneq _ n k y H)); auto | apply (proj1 (@av_open_bneq _ n k y H)); auto].
  - apply typ_indep_sel_normal; first [apply (proj1 (@av_open_bneq _ n k y H)); auto | apply (proj1 (@av_open_bneq _ n k y H)); auto].
  - apply typ_indep_sel; [apply (proj2 (@av_open_bneq a n k y H))| apply (proj2 (@av_open_bneq a0 n k y H))]; auto.
  - apply typ_indep_sel_normal; apply (proj2 (@av_open_bneq a0 n k y H)); auto.
Qed.

Lemma indep_open_other: forall T n k y, k <> n -> typ_indep (avar_b n) T -> typ_indep (avar_b n) (open_rec_typ k y T).
Proof. intros. apply (proj1 indep_open_other_rec); auto. Qed.

Lemma indep_open_other_inv: forall T n k y, k <> n -> typ_indep (avar_b n) (open_rec_typ k y T) -> typ_indep (avar_b n) T.
Proof. intros. eapply (proj1 indep_open_other_rec); eauto. Qed.

Lemma open_nulary_inv: forall n x T U, typ_nulary U -> open_rec_typ n x T = U -> T = U.
Proof. intros n x T U Hn Heq. subst U. destruct T; simpl in Hn; inverts Hn; auto. Qed.

Ltac split_notin := repeat match goal with H: _ \notin _ \u _ |- _ => apply notin_union in H; destruct H end.

Lemma indep_bind1: forall n x B1 B2,
  (forall y, forall n0 x0 T1 T2, open_rec_typ 0 y (open_rec_typ (S n) x B1) = open_rec_typ n0 x0 T1 -> open_rec_typ 0 y (open_rec_typ (S n) x B2) = open_rec_typ n0 x0 T2 ->
     x0 \notin fv_typ T1 -> x0 \notin fv_typ T2 -> typ_indep (avar_b n0) T2 -> typ_indep (avar_b n0) T1) ->
  x \notin fv_typ B1 -> x \notin fv_typ B2 ->
  typ_indep (avar_b (S n)) B2 -> typ_indep (avar_b (S n)) B1.
Proof.
  introv IH F1 F2 Hi.
  destruct (var_fresh (fv_typ B1 \u fv_typ B2 \u \{x})) as [y Hy]. split_notin.
  assert (Hxy: x <> y) by (intro; subst; match goal with H: y \notin \{y} |- _ => apply H; apply in_singleton_self end).
  apply (@indep_open_other_inv _ (S n) 0 y); [lia|].
  eapply (IH y (S n) x).
  - apply (proj1 open_comm_rec). lia.
  - apply (proj1 open_comm_rec). lia.
  - apply notin_fv_open; auto.
  - apply notin_fv_open; auto.
  - apply indep_open_other; [lia| auto].
Qed.

Lemma indep_bind2: forall n x B1 B2,
  (forall y z, forall n0 x0 T1 T2, open_rec_typ 0 y (open_rec_typ 1 z (open_rec_typ (S (S n)) x B1)) = open_rec_typ n0 x0 T1 ->
     open_rec_typ 0 y (open_rec_typ 1 z (open_rec_typ (S (S n)) x B2)) = open_rec_typ n0 x0 T2 ->
     x0 \notin fv_typ T1 -> x0 \notin fv_typ T2 -> typ_indep (avar_b n0) T2 -> typ_indep (avar_b n0) T1) ->
  x \notin fv_typ B1 -> x \notin fv_typ B2 ->
  typ_indep (avar_b (S (S n))) B2 -> typ_indep (avar_b (S (S n))) B1.
Proof.
  introv IH F1 F2 Hi.
  destruct (var_fresh (fv_typ B1 \u fv_typ B2 \u \{x})) as [y Hy]. split_notin.
  destruct (var_fresh (fv_typ B1 \u fv_typ B2 \u \{x} \u \{y})) as [z Hz]. split_notin.
  assert (Hxy: x <> y) by (intro; subst; match goal with H: y \notin \{y} |- _ => apply H; apply in_singleton_self end).
  assert (Hxz: x <> z) by (intro; subst; match goal with H: z \notin \{z} |- _ => apply H; apply in_singleton_self end).
  apply (@indep_open_other_inv _ (S (S n)) 1 z); [lia|].
  apply (@indep_open_other_inv _ (S (S n)) 0 y); [lia|].
  eapply (IH y z (S (S n)) x).
  - rewrite ((proj1 open_comm_rec) B1 1 (S (S n))); [|lia]. apply (proj1 open_comm_rec). lia.
  - rewrite ((proj1 open_comm_rec) B2 1 (S (S n))); [|lia]. apply (proj1 open_comm_rec). lia.
  - apply notin_fv_open; auto. apply notin_fv_open; auto.
  - apply notin_fv_open; auto. apply notin_fv_open; auto.
  - apply indep_open_other; [lia|]. apply indep_open_other; [lia| auto].
Qed.

Lemma indep_tyq_rev_gen: forall e U1 U2, tyq_typ e U1 U2 -> forall n x T1 T2,
  U1 = open_rec_typ n x T1 -> U2 = open_rec_typ n x T2 -> x \notin fv_typ T1 -> x \notin fv_typ T2 ->
  typ_indep (avar_b n) T2 -> typ_indep (avar_b n) T1.
Proof.
  intros e U1 U2 H; induction H; intros n x T1 T2 E1 E2 F1 F2 Hi.
  - forwards ->: open_nulary_inv H (eq_sym E1). apply typ_indep_nulary; auto.
  - inverts H;
    destruct T1; simpl in E1; inverts E1; destruct T2; simpl in E2; inverts E2; simpl in F1, F2; split_notin;
    (inverts Hi as Hn; [inverts Hn|]); first [apply typ_indep_and | apply typ_indep_or]; eauto.
  - destruct T1; simpl in E1; inverts E1; destruct T2; simpl in E2; inverts E2; simpl in F1, F2; split_notin;
    (inverts Hi as Hn; [inverts Hn|]). apply typ_indep_fun_b; eauto.
    eapply indep_bind1; eauto.
  - destruct T1; simpl in E1; inverts E1; destruct d; simpl in *; inverts H2;
    destruct T2; simpl in E2; inverts E2; destruct d; simpl in *; inverts H2; split_notin;
    (inverts Hi as Hn; [inverts Hn|]). apply typ_indep_fld; eauto.
  - destruct T1; simpl in E1; inverts E1 as Ed1; destruct d; simpl in Ed1; inverts Ed1;
    destruct T2; simpl in E2; inverts E2 as Ed2; destruct d; simpl in Ed2; inverts Ed2; simpl in F1, F2; split_notin;
    (inverts Hi as Hn; [inverts Hn|]). apply typ_indep_typ_b; eapply indep_bind1; eauto.
  - destruct T1; simpl in E1; inverts E1; destruct T2; simpl in E2; inverts E2; simpl in F1, F2; split_notin.
    match goal with Hq: open_rec _ _ ?a = open_rec _ _ ?b |- _ =>
      assert (Hab: a = b) by (eapply avar_open_inj; eauto) end. subst.
    inverts Hi as Hn; [inverts Hn| |]; apply typ_indep_sel_normal; auto.
  - assert (Heq: T1 = T2) by (apply ((proj1 open_inj_rec) T1 T2 n x); [congruence| auto| auto]). subst. auto.
  - destruct T1; simpl in E1; inverts E1; destruct T2; simpl in E2; inverts E2; simpl in F1, F2; split_notin;
    (inverts Hi as Hn; [inverts Hn|]). apply typ_indep_bnd_b; eapply indep_bind1; eauto.
  - destruct T1; simpl in E1; inverts E1 as Ed1; destruct d; simpl in Ed1; inverts Ed1;
    destruct T2; simpl in E2; inverts E2 as Ed2; destruct d; simpl in Ed2; inverts Ed2; simpl in F1, F2; split_notin;
    (inverts Hi as Hn; [inverts Hn|]). apply typ_indep_met_b; [eapply indep_bind1| |eapply indep_bind2]; eauto.
Qed.

Lemma indep_tyq_rev: forall e T1 T2, (forall x, tyq_typ e (open_rec_typ 0 x T1) (open_rec_typ 0 x T2)) ->
  typ_indep (avar_b 0) T2 -> typ_indep (avar_b 0) T1.
Proof.
  introv H Hi. destruct (var_fresh (fv_typ T1 \u fv_typ T2)) as [x Hx]. split_notin.
  eapply indep_tyq_rev_gen; eauto.
Qed.

Section Chain.
Context {typing_mode: Mode}.
Context (G: ctx).
Context (e: renv).

Lemma chain_tc: forall T1 T2, mchain G e T1 T2 -> forall m TC TZ TR, T2 = typ_rcd (dec_met m TC TZ TR) ->
  forall a, G⁏e ⊢ a ∶ TZ ->
  exists m0 TC0 TZ0 TR0, T1 = typ_rcd (dec_met m0 TC0 TZ0 TR0) /\ G⁏e ⊢ a ∶ TZ0 /\
    G⁏e ⊢ open a TC <: open a TC0 /\ (mode_has_sef typing_mode -> typ_indep_b 0 TC -> typ_indep_b 0 TC0).
Proof.
  introv H; induction H; introv HeqT Ha; subst.
  - repeat eexists; eauto using subtyp_refl.
  - destruct (IHmchain _ _ _ _ eq_refl a Ha) as (mm&TC0&TZ0&TR0&Heq&Ha'&HC&HI). inverts Heq.
    destruct H as (L&HZ&HCs&Hsef&HRs).
    assert (Ha1: G⁏e ⊢ a ∶ TZ0) by auto.
    destruct (var_fresh (L \u ctx_dom G \u ctx_fv G \u fv TZ0 \u fv TC0 \u fv TC1 \u dom e \u fv_env e)) as [x Hx].
    exists mm TC1 TZ1 TR1; splits; auto.
    + eapply ty_var_sub; eauto.
    + eapply subtyp_trans; [eauto|].
      forwards Hs: morph_sub (HCs x ltac:(auto)) (mok_subst1 (vk:=v_par) (x:=x) Ha1 ltac:(auto) ltac:(auto) ltac:(auto)) (@eok_upd e e (fun v => v) x a (@eok_id e) ltac:(auto) ltac:(auto)); auto.
      rewrite !rt_open, upd_eq, rt_upd_fresh, rt_upd_fresh, rt_id, rt_id in Hs; auto.
  - destruct (IHmchain _ _ _ _ eq_refl a Ha) as (mm&TC0&TZ0&TR0&Heq&Ha'&HC&HI). subst.
    inversion H; subst; tyq_kill.
    exists mm t11 t12 t13; splits; auto.
    + eapply ty_var_sub; eauto. apply subtyp_tyq. apply tyq_sym; auto.
    + eapply subtyp_trans; [eauto|]. apply subtyp_tyq. apply tyq_sym; use_tyq_hyp.
    + intros Hs Hi. eapply indep_tyq_rev; [|apply HI; auto]. intros x.
      match goal with Hq: forall x, typing_equiv _ (open _ t11) _ |- _ => apply Hq end.
Qed.
End Chain.

(* ---------- D26 ---------- *)

Lemma fv_env_push: forall A (f: A -> vars) (E: env A) x v, fv_in_values f (E & x ~ v) = f v \u fv_in_values f E.
Proof. intros. rewrite LibEnv.EnvOps.concat_def, LibEnv.EnvOps.single_def. unfold fv_in_values.
  rewrite !LibEnv.EnvOps.values_def. rewrite LibList.app_cons_l, LibList.app_nil_l, LibList.map_cons, LibList.fold_right_cons. reflexivity. Qed.

Lemma kdom_k: forall {typing_mode: Mode} G, inert G -> forall v vk, v \in ctx_kdom vk G -> exists T G2, ctx_binds_k_after v vk T G G2.
Proof.
  intros tm G HG; induction HG; intros v vk0 Hin; simpl in Hin.
  - rewrite in_empty in Hin; contradiction.
  - case_if.
    + subst. rewrite in_union, in_singleton in Hin. destruct (classic (v = x)) as [->|Hne].
      * exists T G. apply ctx_binds_k_e.
      * destruct Hin as [Hin|Hin]; [contradiction|]. forwards (T'&G2&Hk): IHHG Hin. exists T' G2. apply ctx_binds_k_n; auto.
    + forwards (T'&G2&Hk): IHHG Hin. exists T' G2. apply ctx_binds_k_n; auto.
      intro; subst. apply H1. eapply binds_dom. eapply k_after_binds; eauto.
Qed.

Lemma k_kdom: forall v vk T G G2, ctx_binds_k_after v vk T G G2 -> v \in ctx_kdom vk G.
Proof.
  introv H; induction H; simpl; case_if; try rewrite in_union, in_singleton; auto.
Qed.

Lemma dvk_has: forall G ds, defs_varkinds G ds -> forall d, defs_has ds d -> def_varkinds G d.
Proof.
  introv H; induction H; introv Hd; unfold defs_has in Hd; simpl in Hd; [discriminate|].
  case_if in Hd; [inverts Hd; auto| apply IHdefs_varkinds; auto].
Qed.

Section Init.
Context {typing_mode: Mode}.
Context (Hm: sefm typing_mode).

Lemma init_inv: forall G t s Σ e Lv T, ty_config G (config_mk t s Σ e Lv) T ->
  HI G e Σ /\ fresh_ok G (fv_config (config_mk t s Σ e Lv)) /\ (exists T0, G⁏e ⊢ t ∶ T0) /\
  (forall v, tfree_trm v t -> exists y, binds v y e).
Proof.
  introv Hty. inversion Hty as [? ? ? ? ? ? T0x ? HG Hhc Hst Hks Ht Hkt Hnf Hnull Hseal Hcl HclU]; subst.
  destruct Hhc as (Hok&Hwk&HoS&Hoe&HdS&Hde&Hc&Hit).
  assert (Href: forall w T0 G2, ctx_binds_k_after w v_ref T0 G G2 -> exists y, binds w y e).
  { introv Hk. forwards Hin: k_kdom Hk. rewrite Hde in Hin. forwards (y&Hy): get_some Hin. eauto. }
  splits.
  - splits; auto. intros y it Hb.
    assert (Hin: y \in dom Σ) by (eapply get_some_inv; eauto).
    forwards Hti: Hit Hin. inverts Hti as.
    + intros; match goal with Hf: mode_has_fun' _ = true |- _ => rewrite (sefm_fun Hm) in Hf; discriminate end.
    + intros U0 S0 ds Hbx Hbi Htd Hdk.
      forwards ->: binds_functional Hb Hbi.
      rewrite <- HdS in Hin. forwards (T'&G2&Hk): kdom_k HG Hin.
      forwards (R&ls&->&HrR&HiR): inert_loc_typ Hm HG Hk.
      forwards Heq: binds_fun Hbx (k_after_binds Hk). inverts Heq.
      exists R typ_bot ds G2 y typ_bot. splits; auto.
      * apply tyq_var_refl.
      * intros f yv Hh. forwards Hdv: dvk_has Hdk Hh. inverts Hdv. auto.
  - intros v [Hv|Hv]; destruct Hnf as ((Hd1&Hd2)&_); [apply Hd1| apply Hd2]; auto.
  - eauto.
  - intros v Hv. forwards (T0&G2&Hk): Hkt Hv. eauto.
Qed.
End Init.

Section Start.
Context {typing_mode: Mode}.
Context (Hm: sefm typing_mode).

Lemma start: forall w1 m w2 TZv fs Σ e Lv G T w1' w2' yObj ds t,
  ty_config G (config_mk (trm_call (avar_f w1) m (avar_f w2)) fs Σ e Lv) T ->
  G⁏e ⊢ w1 ∶ typ_rcd (dec_met m typ_nocap TZv typ_top) -> G⁏e ⊢ w2 ∶ TZv -> G⁏e ⊢ typ_nocap <: TZv ->
  w1' \notin fv_config (config_mk (trm_call (avar_f w1) m (avar_f w2)) fs Σ e Lv) ->
  w2' \notin fv_config (config_mk (trm_call (avar_f w1) m (avar_f w2)) fs Σ e Lv) -> w1' <> w2' ->
  binds w1 yObj e -> binds yObj (item_obj ds) Σ -> defs_has ds (def_met m t) ->
  exists y2 G', binds w2 y2 e /\
    Inv (dom Σ) fs G' (config_mk (open w2' (open_rec 1 w1' t)) fs Σ (e & w1' ~ yObj & w2' ~ y2)
      (fv_config (config_mk (trm_call (avar_f w1') m (avar_f w2')) fs Σ (e & w1' ~ yObj & w2' ~ y2) Lv))).
Proof.
  introv Hty Hp1 Hp2 Hp3 Hf1 Hf2 Hne HbO HbY Hhas.
  set (C := fv_config (config_mk (trm_call (avar_f w1) m (avar_f w2)) fs Σ e Lv)) in *.
  forwards ((HG&Hc&Hoe&HoS&Hit&Href)&Hfr&(T0&Ht)&Htf): init_inv Hm Hty.
  forwards (y2&Hb2): Htf w2. apply tfree_trm_call_r.
  assert (Hb1: binds w1 yObj e) by auto.
  forwards (R1&Tb1&HbR1&HbY1): corr_binds Hm HG Hc Hb1.
  forwards (R2&Tb2&HbR2&HbY2): corr_binds Hm HG Hc Hb2.
  forwards (R1'&Tb1'&ls1&Heq1&Hrec1&Hind1): inert_binds Hm HG HbR1. injection Heq1; intros; subst R1' Tb1'.
  forwards (R2'&Tb2'&ls2&Heq2&Hrec2&Hind2): inert_binds Hm HG HbR2. injection Heq2; intros; subst R2' Tb2'.
  assert (HinC: forall v, v \in ctx_dom G \/ v \in ctx_fv G -> v \in C) by (intros; apply Hfr; auto).
  assert (HeC: forall v, v \in dom e -> v \in C) by (intros v Hv; unfold C; rewrite !in_union; tauto).
  assert (H1d: w1' \notin ctx_dom G) by (intro Hin; apply Hf1; auto).
  assert (H1f: w1' \notin ctx_fv G) by (intro Hin; apply Hf1; auto).
  assert (H2d: w2' \notin ctx_dom G) by (intro Hin; apply Hf2; auto).
  assert (H2f: w2' \notin ctx_fv G) by (intro Hin; apply Hf2; auto).
  assert (H1R: w1' \notin fv R1) by (intro Hin; apply H1f; eapply binds_fv; [exact HbR1|]; simpl; rewrite !in_union; auto).
  assert (H2R: w2' \notin fv R2) by (intro Hin; apply H2f; eapply binds_fv; [exact HbR2|]; simpl; rewrite !in_union; auto).
  assert (H2R1: w2' \notin fv R1) by (intro Hin; apply H2f; eapply binds_fv; [exact HbR1|]; simpl; rewrite !in_union; auto).
  assert (H1e: w1' # e) by (intro Hin; apply Hf1; auto).
  assert (H2e: w2' # e) by (intro Hin; apply Hf2; auto).
  set (TR1 := typ_and (typ_bnd R1) (mutrcd typ_bot typ_top)).
  set (TR2 := typ_and (typ_bnd R2) (mutrcd typ_bot typ_top)).
  set (G1 := G § w1' / v_ref ~ TR1).
  set (G' := G1 § w2' / v_ref ~ TR2).
  set (e1 := e & w1' ~ yObj).
  set (e' := e1 & w2' ~ y2).
  assert (Hne1: w2' <> w1') by auto.
  assert (HTR1: w1' \notin fv TR1) by (intro Hin; unfold TR1 in Hin; simpl in Hin; repeat rewrite in_union in Hin; repeat rewrite in_empty in Hin; intuition).
  assert (HTR2: w2' \notin fv TR2) by (intro Hin; unfold TR2 in Hin; simpl in Hin; repeat rewrite in_union in Hin; repeat rewrite in_empty in Hin; intuition).
  assert (Hd1: w2' \notin ctx_dom G1) by (unfold G1; simpl; rewrite notin_union; split; auto; rewrite notin_singleton; auto).
  assert (Hfv1: w2' \notin ctx_fv G1).
  { unfold G1; simpl. rewrite notin_union. split; auto. }
  assert (HG1: inert G1).
  { apply inert_push; auto. constructor. apply inert_typ_obj; [eexists; eauto| |auto].
    unfold refcap_inert_type. rewrite (sefm_refcaps Hm). constructor. }
  assert (HG': inert G').
  { apply inert_push; auto. constructor. apply inert_typ_obj; [eexists; eauto| |auto].
    unfold refcap_inert_type. rewrite (sefm_refcaps Hm). constructor. }
  assert (Hpx: pext G G') by (unfold G', G1; apply pext_push; auto).
  assert (Hgi: gincl G G') by (apply ext_gincl; apply pext_ext; auto).
  assert (H2e1: w2' # e1) by (unfold e1; rewrite dom_push; rewrite notin_union; split; auto; rewrite notin_singleton; auto).
  assert (Hei1: eincl e e1) by (intros v w0 Hb; unfold e1; apply binds_push_neq; auto; intro; subst; apply H1e; eapply get_some_inv; eauto).
  assert (Hei2: eincl e1 e') by (intros v w0 Hb; unfold e'; apply binds_push_neq; auto; intro; subst; apply H2e1; eapply get_some_inv; eauto).
  assert (Hei: eincl e e') by (intros v w0 Hb; apply Hei2; apply Hei1; auto).
  assert (Hoe': ok e') by (unfold e', e1; apply ok_push; [apply ok_push|]; auto).
  forwards (Ty1&G31&Hky1): corr_loc HG Hc Hb1.
  forwards (Ty2&G32&Hky2): corr_loc HG Hc Hb2.
  assert (HTy1: Ty1 = typ_and (typ_bnd R1) mutbot) by (eapply binds_fun; [apply (k_after_binds Hky1)| exact HbY1]).
  assert (HTy2: Ty2 = typ_and (typ_bnd R2) mutbot) by (eapply binds_fun; [apply (k_after_binds Hky2)| exact HbY2]).
  subst Ty1 Ty2.
  assert (Hc': renv_corr G' e').
  { eapply renv_corr_ref with (G2 := G1) (G3 := G32) (Ty := typ_and (typ_bnd R2) mutbot).
    - apply ctx_binds_k_e.
    - apply ctx_binds_k_n; [|auto]. intro; subst. apply H1d. eapply binds_dom. eapply k_after_binds; eauto.
    - apply typ_corr_obj. rewrite (sefm_corr Hm). exists typ_top. split; reflexivity.
    - eapply renv_corr_ref with (G2 := G) (G3 := G31) (Ty := typ_and (typ_bnd R1) mutbot).
      + apply ctx_binds_k_n; auto. apply ctx_binds_k_e.
      + auto.
      + apply typ_corr_obj. rewrite (sefm_corr Hm). exists typ_top. split; reflexivity.
      + apply renv_corr_push; auto. apply renv_corr_push; auto. }
  assert (HbW1: ctx_binds w1' TR1 G') by (apply ctx_binds_n; auto; apply ctx_binds_e).
  assert (HbW2: ctx_binds w2' TR2 G') by apply ctx_binds_e.
  assert (HbR1': ctx_binds w1 (typ_and (typ_bnd R1) (mutrcd typ_bot Tb1)) G') by (apply Hgi; auto).
  assert (HbR2': ctx_binds w2 (typ_and (typ_bnd R2) (mutrcd typ_bot Tb2)) G') by (apply Hgi; auto).
  assert (Hq1: tyq_var e' w1 w1').
  { eapply tyq_var_trans; [apply tyq_var_binds; apply Hei; exact Hb1|]. apply tyq_var_sym. apply tyq_var_binds.
    unfold e'. apply binds_push_neq; auto. unfold e1. apply binds_push_eq. }
  assert (Hq2: tyq_var e' w2 w2').
  { eapply tyq_var_trans; [apply tyq_var_binds; apply Hei; exact Hb2|]. apply tyq_var_sym. apply tyq_var_binds.
    unfold e'. apply binds_push_eq. }
  (* typings in G' *)
  assert (Hp1': G'⁏e' ⊢ w1 ∶ typ_rcd (dec_met m typ_nocap TZv typ_top)) by (eapply wk_var; eauto).
  assert (Hp2': G'⁏e' ⊢ w2 ∶ TZv) by (eapply wk_var; eauto).
  assert (Hp3': G'⁏e' ⊢ typ_nocap <: TZv) by (eapply wk_sub; eauto).
  assert (Hw2Z: G'⁏e' ⊢ w2' ∶ TZv).
  { forwards (_&Hph): (proj1 (gen_to_tight Hm HG' Hc')) Hp2'; eauto.
    eapply phi_sound; [exact Hm| exact HG'| exact HbW2|].
    eapply (alias_nc_phi Hm HG' Hc' HbR2' HbW2 Hq2); eauto. }
  forwards (D0&HpD0&Hch2): cf_met Hm HG' Hc' Hp1'.
  destruct (chain_tc Hch2 eq_refl Hw2Z) as (m0&TC0&TZ0&TR0&HeqD0&Hw2Z0&Hnc&_). inverts HeqD0.
  assert (Hm0: m0 = m) by (eapply mchain_label; eauto). subst m0.
  simpl in Hnc.
  forwards (TC&TZ&TR&Hvx&Hvy&Hx&Hy&Hsef&Hrc&HT): inv_call Ht; eauto.
  assert (Hx': G'⁏e' ⊢ w1 ∶ typ_rcd (dec_met m TC TZ TR)) by (eapply wk_var; eauto).
  assert (Hy': G'⁏e' ⊢ w2 ∶ TZ) by (eapply wk_var; eauto).
  assert (Hrc': G'⁏e' ⊢ w1 ∶ open w2 TC) by (eapply wk_var; eauto).
  forwards (D1&HpD1&Hch1): cf_met Hm HG' Hc' Hx'.
  destruct (chain_tc Hch1 eq_refl Hy') as (m1&TC1&TZ1&TR1x&HeqD1&_&HC1&HI1). inverts HeqD1.
  assert (Hm1: m1 = m) by (eapply mchain_label; eauto). subst m1.
  assert (HeqD: dec_met m TC1 TZ1 TR1x = dec_met m TC0 TZ0 TR0) by (eapply (prec_dec_uniq Hm HG'); eauto).
  inverts HeqD.
  assert (Hind: typ_indep_b 0 TC0) by (apply HI1; [apply (proj1 Hm)| apply Hsef; apply (proj1 Hm)]).
  assert (Hw1C: G'⁏e' ⊢ w1 ∶ open w2' TC0).
  { eapply ty_var_sub; [eapply ty_var_sub; [exact Hrc'| exact HC1]|].
    apply subtyp_tyq. apply (indep_open_tyq Hind eq_refl Hq2). }
  assert (Hw1'C: G'⁏e' ⊢ w1' ∶ open w2' TC0).
  { forwards (_&Hph): (proj1 (gen_to_tight Hm HG' Hc')) Hw1C; eauto.
    eapply phi_sound; [exact Hm| exact HG'| exact HbW1|].
    eapply (alias_nc_phi Hm HG' Hc' HbR1' HbW1 Hq1); eauto. }
  assert (Hw1'D: G'⁏e' ⊢ w1' ∶ typ_rcd (dec_met m TC0 TZ0 TR0)).
  { assert (Hw1D: G'⁏e' ⊢ w1 ∶ typ_rcd (dec_met m TC0 TZ0 TR0)) by (apply prec_gen; auto).
    forwards (_&Hph): (proj1 (gen_to_tight Hm HG' Hc')) Hw1D; eauto.
    eapply phi_sound; [exact Hm| exact HG'| exact HbW1|].
    eapply (alias_nc_phi Hm HG' Hc' HbR1' HbW1 Hq1); eauto. apply subtyp_nocap_met. }
  assert (Hcall: G'⁏e' ⊢ trm_call (avar_f w1') m (avar_f w2') ∶ open_met w2' w1' TR0).
  { apply ty_trm_call with (TC := TC0) (TZ := TZ0); auto.
    - intros _. eapply inert_vis; eauto.
    - intros _. eapply inert_vis; eauto. }
  assert (HbW1e: binds w1' yObj e') by (unfold e'; apply binds_push_neq; auto; unfold e1; apply binds_push_eq).
  assert (HbW2e: binds w2' y2 e') by (unfold e'; apply binds_push_eq).
  assert (HC1s: forall v, v \in C -> v \in fv_config (config_mk (trm_call (avar_f w1') m (avar_f w2')) fs Σ e' Lv)).
  { intros v Hv. unfold C in Hv. simpl in Hv |- *. rewrite !in_union in Hv |- *.
    assert (Hde: forall u, u \in dom e -> u \in dom e') by (intros u Hu; forwards (yu&Hyu): get_some Hu; eapply get_some_inv; apply Hei; eauto).
    assert (Hfe: forall u, u \in fv_env e -> u \in fv_env e').
    { intros u Hu. unfold e', e1. rewrite !fv_env_push. rewrite !in_union. auto. }
    assert (Hw1d: w1 \in dom e') by (apply Hde; eapply get_some_inv; eauto).
    assert (Hw2d: w2 \in dom e') by (apply Hde; eapply get_some_inv; eauto).
    repeat match goal with H: _ \/ _ |- _ => destruct H as [H|H] end;
    try (rewrite in_singleton in Hv; subst v);
    try (apply Hde in Hv); try (apply Hfe in Hv); tauto. }
  assert (HInv1: Inv (dom Σ) fs G' (config_mk (trm_call (avar_f w1') m (avar_f w2')) fs Σ e' Lv)).
  { splits.
    - splits; auto.
      + intros y it Hb. eapply item_ok_push; [eapply item_ok_push; [apply Hit; exact Hb| auto| exact Hei1]| auto| exact Hei2].
      + intros w0 Tw0 G0 Hk0. unfold G', G1 in Hk0. inverts Hk0 as Hne0 Hk0.
        * exists y2. auto.
        * inverts Hk0 as Hne1 Hk1.
          -- exists yObj. auto.
          -- match goal with Hq: ctx_binds_k_after _ _ _ G _ |- _ => forwards (y0&Hy0): Href Hq end. exists y0. apply Hei; auto.
    - intros v Hv.
      assert (Hv': v \in C \/ v = w1' \/ v = w2').
      { destruct Hv as [Hv|Hv]; unfold G', G1, TR1, TR2 in Hv; simpl in Hv; repeat rewrite in_union in Hv;
        repeat rewrite in_singleton in Hv; repeat rewrite in_empty in Hv.
        - destruct Hv as [Hv|[Hv|Hv]]; auto.
        - assert (HR1C: forall u, u \in fv_typ R1 -> u \in C) by (intros u Hu; apply HinC; right; eapply binds_fv; [exact HbR1|]; simpl; rewrite !in_union; auto).
          assert (HR2C: forall u, u \in fv_typ R2 -> u \in C) by (intros u Hu; apply HinC; right; eapply binds_fv; [exact HbR2|]; simpl; rewrite !in_union; auto).
          intuition. }
      destruct Hv' as [Hv'|[->| ->]]; auto.
      + simpl. rewrite !in_union, !in_singleton. auto 10.
      + simpl. rewrite !in_union, !in_singleton. auto 10.
    - exists stack_nil (open_met w2' w1' TR0) (open_met w2' w1' TR0). splits; auto.
      + apply ty_stack_nil. apply subtyp_refl.
      + intros r y [Hr|Hr] Hb Hy0; [|inverts Hr].
        inverts Hr.
        * exists R1 typ_top. split; [exact HbW1|]. intros p. simpl. apply bm_top.
        * exists R2 typ_top. split; [exact HbW2|]. intros p. simpl. apply bm_top.
      + intros r [Hr|Hr]; [|inverts Hr]. inverts Hr; eapply get_some_inv; eauto.
    - intros y ds1 f yv S0 U0 Hb Hy0. false. apply Hy0. eapply get_some_inv; eauto. }
  exists y2 G'. split; auto.
  eapply (pres_call Hm); eauto.
Qed.
End Start.

(* ---------- D27 ---------- *)

(* ---------- environment update ---------- *)
Fixpoint eupd {A: Type} (E: env A) (y: var) (w: A) : env A :=
  match E with
  | nil => nil
  | cons (k, u) r => cons (k, If k = y then w else u) (eupd r y w)
  end.

Lemma push_cons_g: forall A (E: env A) x v, E & x ~ v = cons (x, v) E.
Proof. intros. rewrite LibEnv.EnvOps.concat_def, LibEnv.EnvOps.single_def. simpl. reflexivity. Qed.

Lemma eupd_push: forall A (E: env A) x u y w, eupd (E & x ~ u) y w = eupd E y w & x ~ (If x = y then w else u).
Proof. intros. rewrite !push_cons_g. reflexivity. Qed.

Lemma eupd_empty: forall A y (w: A), eupd (@LibEnv.EnvOps.empty A) y w = @LibEnv.EnvOps.empty A.
Proof. intros. rewrite LibEnv.EnvOps.empty_def. reflexivity. Qed.

Lemma eupd_dom: forall A (E: env A) y w, dom (eupd E y w) = dom E.
Proof.
  intros A E; induction E using env_ind; intros; [rewrite eupd_empty; auto|].
  rewrite eupd_push, !dom_push, IHE; auto.
Qed.

Lemma eupd_ok: forall A (E: env A) y w, ok E -> ok (eupd E y w).
Proof.
  intros A E; induction E using env_ind; intros y w Ho; [rewrite eupd_empty; auto|].
  destruct (ok_push_inv Ho). rewrite eupd_push. apply ok_push; auto. rewrite eupd_dom; auto.
Qed.

Lemma eupd_binds_eq: forall A (E: env A) y w, y \in dom E -> binds y w (eupd E y w).
Proof.
  intros A E; induction E using env_ind; intros y w Hin.
  - rewrite dom_empty, in_empty in Hin. contradiction.
  - rewrite eupd_push. rewrite dom_push, in_union, in_singleton in Hin. destruct (classic (y = x)) as [->|Hne].
    + case_if. apply binds_push_eq.
    + apply binds_push_neq; auto. apply IHE. destruct Hin; auto; contradiction.
Qed.

Lemma eupd_binds_neq: forall A (E: env A) y w z u, z <> y -> binds z u E -> binds z u (eupd E y w).
Proof.
  intros A E; induction E using env_ind; intros y w z u Hz Hb.
  - false. eapply binds_empty_inv; eauto.
  - rewrite eupd_push. apply binds_push_inv in Hb. destruct Hb as [(->&->)|(Hne&Hb)].
    + case_if. apply binds_push_eq.
    + apply binds_push_neq; auto.
Qed.

Lemma fv_env_binds: forall A (f: A -> vars) (E: env A) x v u, binds x v E -> u \in f v -> u \in fv_in_values f E.
Proof.
  intros A f E; induction E using env_ind; introv Hb Hu.
  - false. eapply binds_empty_inv; eauto.
  - rewrite fv_env_push, in_union. apply binds_push_inv in Hb. destruct Hb as [(->&->)|(Hne&Hb)]; eauto.
Qed.

Lemma fv_env_inv: forall A (f: A -> vars) (E: env A) u, ok E -> u \in fv_in_values f E -> exists x v, binds x v E /\ u \in f v.
Proof.
  intros A f E; induction E using env_ind; introv Ho Hu.
  - rewrite LibEnv.EnvOps.empty_def in Hu. unfold fv_in_values in Hu. rewrite LibEnv.EnvOps.values_def in Hu.
    simpl in Hu. rewrite in_empty in Hu. contradiction.
  - destruct (ok_push_inv Ho) as [Ho' Hx]. rewrite fv_env_push, in_union in Hu. destruct Hu as [Hu|Hu].
    + exists x v. split; auto.
    + forwards (x'&v'&Hb&Hu'): IHE Ho' Hu. exists x' v'. split; auto. apply binds_push_neq; auto.
      intro; subst. apply Hx. eapply get_some_inv; eauto.
Qed.

(* ---------- renaming of stacks and items ---------- *)
Definition rframe (s: var -> var) (f: frame) := match f with frame_let t => frame_let (rtrm s t) end.
Fixpoint rstack (s: var -> var) (st: stack) : stack :=
  match st with stack_nil => stack_nil | stack_cons f fs => stack_cons (rframe s f) (rstack s fs) end.
Definition ritem (s: var -> var) (it: item) :=
  match it with item_obj ds => item_obj (rdefs s ds) | item_fun t => item_fun (rtrm s t) end.

Lemma fv_ra: forall s (a: avar) v, v \in fv a -> s v \in fv (ra s a).
Proof. intros s [i|x] v H; simpl in *; [rewrite in_empty in H; contradiction| rewrite in_singleton in *; subst; auto]. Qed.

Ltac fvr_solve s :=
  repeat match goal with H: _ \in _ \u _ |- _ => rewrite in_union in H; destruct H as [H|H] end;
  repeat rewrite in_union;
  try solve [rewrite in_empty in *; contradiction];
  try solve [match goal with IH: forall s v, v \in ?F ?T -> s v \in _, H: ?v \in ?F ?T |- _ => specialize (IH s _ H); tauto end];
  try solve [match goal with H: _ \in fv ?a |- _ => pose proof (fv_ra s _ H); tauto end].

Lemma fv_rt_rec: (forall T s v, v \in fv_typ T -> s v \in fv_typ (rt s T)) /\
  (forall D s v, v \in fv_dec D -> s v \in fv_dec (rd s D)).
Proof. apply typ_dec_mut; intros; simpl in *; fvr_solve s. Qed.

Lemma fv_rtrm_rec:
  (forall t s v, v \in fv_trm t -> s v \in fv_trm (rtrm s t)) /\
  (forall l s v, v \in fv_lit l -> s v \in fv_lit (rlit s l)) /\
  (forall d s v, v \in fv_def d -> s v \in fv_def (rdef s d)) /\
  (forall ds s v, v \in fv_defs ds -> s v \in fv_defs (rdefs s ds)).
Proof.
  apply trm_all_mut; intros; simpl in *; fvr_solve s;
  repeat match goal with H: _ \in _ \u _ |- _ => rewrite in_union in H; destruct H as [H|H] end;
  repeat rewrite in_union;
  try solve [match goal with H: ?v \in fv_typ ?T |- _ => pose proof ((proj1 fv_rt_rec) T s v H); tauto end];
  try solve [match goal with H: ?v \in fv ?T |- _ => pose proof ((proj1 fv_rt_rec) T s v H); tauto end].
Qed.

Lemma fv_rstack: forall st s v, v \in fv st -> s v \in fv (rstack s st).
Proof.
  intros st; induction st; intros s v H; simpl in *; [rewrite in_empty in H; contradiction|].
  rewrite in_union in *. destruct f; simpl in *. destruct H as [H|H]; [left|right; auto].
  apply (proj1 fv_rtrm_rec); auto.
Qed.

Lemma fv_ritem: forall it s v, v \in fv it -> s v \in fv (ritem s it).
Proof. intros [ds|t] s v H; simpl in *; [apply (proj2 (proj2 (proj2 fv_rtrm_rec)))| apply (proj1 fv_rtrm_rec)]; auto. Qed.

Lemma fvc_iff: forall v t s (Σ: heap) (e: renv) Lv, v \in fv_config (config_mk t s Σ e Lv) <->
  v \in fv_trm t \/ v \in fv s \/ v \in dom Σ \/ v \in fv_env Σ \/ v \in dom e \/ v \in fv_env e \/ v \in Lv.
Proof. intros. simpl. rewrite !in_union. tauto. Qed.

(* ---------- inversions of renamed syntax ---------- *)
Lemma ra_f_inv: forall s a x, ra s a = avar_f x -> exists x', a = avar_f x' /\ s x' = x.
Proof. intros s [i|y] x H; simpl in H; inverts H; eauto. Qed.

Ltac rinv_av := repeat match goal with H: ra _ ?a = avar_f _ |- _ =>
  let a' := fresh "a" in let Ha := fresh "Ha" in let Hs := fresh "Hs" in
  destruct (ra_f_inv _ _ H) as (a'&Ha&Hs); subst a; clear H end.

Lemma rtrm_var_inv: forall s t x, rtrm s t = trm_var (avar_f x) -> exists x', t = trm_var (avar_f x') /\ s x' = x.
Proof. intros s t x H. destruct t; simpl in H; inverts H. rinv_av. eauto. Qed.

Lemma rtrm_read_inv: forall s t x m, rtrm s t = trm_read (avar_f x) m -> exists x', t = trm_read (avar_f x') m /\ s x' = x.
Proof. intros s t x m H. destruct t; simpl in H; inverts H. rinv_av. eauto. Qed.

Lemma rtrm_write_inv: forall s t x m y, rtrm s t = trm_write (avar_f x) m (avar_f y) ->
  exists x' y', t = trm_write (avar_f x') m (avar_f y') /\ s x' = x /\ s y' = y.
Proof. intros s t x m y H. destruct t; simpl in H; inverts H. rinv_av. eauto. Qed.

Lemma rtrm_call_inv: forall s t x m y, rtrm s t = trm_call (avar_f x) m (avar_f y) ->
  exists x' y', t = trm_call (avar_f x') m (avar_f y') /\ s x' = x /\ s y' = y.
Proof. intros s t x m y H. destruct t; simpl in H; inverts H. rinv_av. eauto. Qed.

Lemma rtrm_apply_inv: forall s t x y, rtrm s t = trm_apply (avar_f x) (avar_f y) ->
  exists x' y', t = trm_apply (avar_f x') (avar_f y').
Proof. intros s t x y H. destruct t; simpl in H; inverts H. rinv_av. eauto. Qed.

Lemma rtrm_let_inv: forall s t t1 t2, rtrm s t = trm_let t1 t2 ->
  exists t1' t2', t = trm_let t1' t2' /\ rtrm s t1' = t1 /\ rtrm s t2' = t2.
Proof. intros s t t1 t2 H. destruct t; simpl in H; inverts H. eauto. Qed.

Lemma rtrm_litobj_inv: forall s t T ds u, rtrm s t = trm_lit (lit_obj T ds) u ->
  exists T' ds' u', t = trm_lit (lit_obj T' ds') u' /\ rt s T' = T /\ rdefs s ds' = ds /\ rtrm s u' = u.
Proof. intros s t T ds u H. destruct t; simpl in H; inverts H as H1. destruct l; simpl in H1; inverts H1. eauto 7. Qed.

Lemma rtrm_litfun_inv: forall s t T t1 u, rtrm s t = trm_lit (lit_fun T t1) u ->
  exists T' t1' u', t = trm_lit (lit_fun T' t1') u'.
Proof. intros s t T t1 u H. destruct t; simpl in H; inverts H as H1. destruct l; simpl in H1; inverts H1. eauto 7. Qed.

Lemma rstack_cons_inv: forall s st t st0, rstack s st = stack_cons (frame_let t) st0 ->
  exists t' st', st = stack_cons (frame_let t') st' /\ rtrm s t' = t /\ rstack s st' = st0.
Proof. intros s st t st0 H. destruct st; simpl in H; inverts H as H1. destruct f; simpl in H1; inverts H1. eauto. Qed.

Lemma ritem_obj_inv: forall s it ds, ritem s it = item_obj ds -> exists ds', it = item_obj ds' /\ rdefs s ds' = ds.
Proof. intros s [ds'|t] ds H; simpl in H; inverts H; eauto. Qed.

Lemma rdefs_has_inv: forall s ds d, defs_has (rdefs s ds) d -> exists d', defs_has ds d' /\ rdef s d' = d.
Proof.
  intros s ds d H. unfold defs_has in *. rewrite get_def_r in H.
  destruct (get_def (label_of d) ds) eqn:Hg; simpl in H; inverts H.
  exists d0. split; auto. rewrite <- Hg. f_equal. symmetry. apply rdef_label.
Qed.

Lemma rdef_fld_inv: forall s d m y, rdef s d = def_fld m (avar_f y) -> exists y', d = def_fld m (avar_f y') /\ s y' = y.
Proof. intros s d m y H. destruct d; simpl in H; inverts H. rinv_av. eauto. Qed.

Lemma rdef_met_inv: forall s d m t, rdef s d = def_met m t -> exists t', d = def_met m t' /\ rtrm s t' = t.
Proof. intros s d m t H. destruct d; simpl in H; inverts H. eauto. Qed.

Lemma defs_update_r: forall ds0 a y ds1, defs_update ds0 a y ds1 -> forall s ds, rdefs s ds = ds0 -> s y = y ->
  exists ds', defs_update ds a y ds' /\ rdefs s ds' = ds1.
Proof.
  introv H; induction H; intros s D Heq Hy; destruct D as [|D0 d0]; simpl in Heq; try discriminate; injection Heq; intros Heq2 Heq1.
  - destruct d0; simpl in Heq2; inverts Heq2. exists (defs_cons D0 (def_fld a (avar_f x))). split.
    + constructor.
    + simpl. rewrite Hy. subst. auto.
  - destruct (IHdefs_update s D0 Heq1 Hy) as (D1&Hu&Hr). exists (defs_cons D1 d0). split.
    + constructor; auto. subst d. rewrite rdef_label in H0. auto.
    + simpl. rewrite Hr. subst. auto.
Qed.

Lemma rstack_app: forall s X Y, rstack s (stack_append X Y) = stack_append (rstack s X) (rstack s Y).
Proof. intros s X; induction X; intros; simpl; f_equal; auto. Qed.

Lemma rstack_agree: forall s st, (forall v, v \in fv st -> s v = v) -> rstack s st = st.
Proof.
  intros s st; induction st; intros H; simpl; auto. destruct f. simpl in *. f_equal.
  - f_equal. rewrite <- (rtrm_id t) at 2. apply (proj1 rtrm_agree_rec). intros v Hv. apply H. rewrite in_union; auto.
  - apply IHst. intros v Hv. apply H. rewrite in_union; auto.
Qed.

Lemma rtrm_agree_id: forall s t, (forall v, v \in fv_trm t -> s v = v) -> rtrm s t = t.
Proof. intros. rewrite <- (rtrm_id t) at 2. apply (proj1 rtrm_agree_rec). auto. Qed.

Lemma rdefs_agree_id: forall s ds, (forall v, v \in fv_defs ds -> s v = v) -> rdefs s ds = ds.
Proof. intros. rewrite <- (rdefs_id ds) at 2. apply (proj2 (proj2 (proj2 rtrm_agree_rec))). auto. Qed.

Lemma deref_b: forall (E: renv) n, deref E (avar_b n) = avar_b n.
Proof.
  intros E; induction E using env_ind; intros n.
  - rewrite LibEnv.EnvOps.empty_def. reflexivity.
  - rewrite push_cons. unfold deref, deref_avar. simpl. fold (@deref_base avar AvarSubstVar E).
    apply IHE.
Qed.

Lemma rdefs_deref: forall s Es Er, (forall a, ra s (deref Es a) = deref Er (ra s a)) ->
  forall D, rdefs s (deref_defs_fix Es D) = deref_defs_fix Er (rdefs s D).
Proof.
  introv Ha. intros D; induction D; simpl; auto. f_equal; auto.
  destruct d; simpl; auto. f_equal. apply Ha.
Qed.

Section Sim.
Context (w1 w1' w2 w2' y1 y2 : var).
Context (Hw12: w1' <> w2').

Definition rho := upd (upd (fun v => v) w1' w1) w2' w2.

Lemma rho_1: rho w1' = w1.
Proof. unfold rho. rewrite upd_neq; auto. apply upd_eq. Qed.
Lemma rho_2: rho w2' = w2.
Proof. unfold rho. apply upd_eq. Qed.
Lemma rho_o: forall v, v <> w1' -> v <> w2' -> rho v = v.
Proof. intros. unfold rho. rewrite !upd_neq; auto. Qed.

Definition Sim (cr cs: config) := match cr, cs with config_mk t s Σ e Lv, config_mk t' s' Σ' e' Lv' =>
  t = rtrm rho t' /\ s = rstack rho s' /\
  dom Σ = dom Σ' /\ (forall y it, binds y it Σ' -> binds y (ritem rho it) Σ) /\
  ok e /\ (forall v y, binds v y e -> binds v y e') /\ (forall v y, binds v y e' -> v <> w1' -> v <> w2' -> binds v y e) /\
  binds w1' y1 e' /\ binds w2' y2 e' /\ binds w1 y1 e /\ binds w2 y2 e /\
  (forall v, v \in Lv' -> v \in Lv \/ v = w1' \/ v = w2') end.

Lemma rho_cases: forall v, (v = w1' /\ rho v = w1) \/ (v = w2' /\ rho v = w2) \/ (v <> w1' /\ v <> w2' /\ rho v = v).
Proof.
  intros v. destruct (classic (v = w1')) as [->|H1]; [left; split; auto; apply rho_1|].
  destruct (classic (v = w2')) as [->|H2]; [right; left; split; auto; apply rho_2|].
  right; right; splits; auto. apply rho_o; auto.
Qed.

Lemma sim_fv: forall t s Σ e Lv t' s' Σ' e' Lv', Sim (config_mk t s Σ e Lv) (config_mk t' s' Σ' e' Lv') -> ok e' -> ok Σ' ->
  forall v, v \in fv_config (config_mk t' s' Σ' e' Lv') -> v \in fv_config (config_mk t s Σ e Lv) \/ v = w1' \/ v = w2'.
Proof.
  introv (Ht&Hs&HdΣ&HbΣ&Hoe&He1&He2&Hb1&Hb2&Hb1r&Hb2r&HLv) Hoe' HoΣ' Hv.
  destruct (rho_cases v) as [(->&_)|[(->&_)|(H1&H2&Hr)]]; auto. left.
  rewrite fvc_iff in Hv |- *.
  destruct Hv as [Hv|[Hv|[Hv|[Hv|[Hv|[Hv|Hv]]]]]].
  - left. subst t. rewrite <- Hr. apply (proj1 fv_rtrm_rec). auto.
  - right; left. subst s. rewrite <- Hr. apply fv_rstack. auto.
  - right; right; left. rewrite HdΣ. auto.
  - right; right; right; left. forwards (y&it&Hb&Hu): fv_env_inv HoΣ' Hv.
    eapply fv_env_binds; [apply HbΣ; exact Hb|]. rewrite <- Hr. apply fv_ritem. auto.
  - do 4 right; left. forwards (y&Hb): get_some Hv. eapply get_some_inv. apply He2; eauto.
  - do 5 right; left. forwards (x&u&Hb&Hu): fv_env_inv Hoe' Hv. change (v \in \{u}) in Hu. rewrite in_singleton in Hu. subst u.
    destruct (rho_cases x) as [(->&_)|[(->&_)|(Hx1&Hx2&_)]].
    + forwards ->: binds_functional Hb Hb1. eapply fv_env_binds; [exact Hb1r|]. simpl. apply in_singleton_self.
    + forwards ->: binds_functional Hb Hb2. eapply fv_env_binds; [exact Hb2r|]. simpl. apply in_singleton_self.
    + eapply fv_env_binds; [apply He2; eauto|]. simpl. apply in_singleton_self.
  - do 6 right. destruct (HLv _ Hv) as [?|[?|?]]; auto; contradiction.
Qed.
End Sim.

Lemma inv_basic: forall {typing_mode: Mode} Old fs0 G t s Σ e Lv, Inv Old fs0 G (config_mk t s Σ e Lv) ->
  inert G /\ renv_corr G e /\ ok e /\ ok Σ.
Proof. introv ((HG&Hc&Hoe&HoS&_)&_). auto. Qed.

Section Step.
Context {typing_mode: Mode}.
Context (Hm: sefm typing_mode).
Context (Old: vars).
Context (fs: stack).
Context (w1 w1' w2 w2' y1 y2 : var).
Context (Hw12: w1' <> w2').

Notation Sim := (Sim w1 w1' w2 w2' y1 y2).
Notation rho := (rho w1 w1' w2 w2').

Lemma env_tr: forall (e e': renv), (forall v y, binds v y e -> binds v y e') -> binds w1' y1 e' -> binds w2' y2 e' ->
  binds w1 y1 e -> binds w2 y2 e -> forall v' y, binds (rho v') y e -> binds v' y e'.
Proof.
  introv He1 Hb1 Hb2 Hb1r Hb2r. intros v' y Hb.
  destruct (rho_cases w1 w2 Hw12 v') as [(->&Hr)|[(->&Hr)|(_&_&Hr)]]; rewrite Hr in Hb.
  - forwards ->: binds_functional Hb Hb1r. auto.
  - forwards ->: binds_functional Hb Hb2r. auto.
  - auto.
Qed.

Lemma loc_not_w: forall G (e: renv) v Ty G3, inert G -> renv_corr G e -> ctx_binds_k_after v v_loc Ty G G3 ->
  forall w y, binds w y e -> v <> w.
Proof.
  introv HG Hc Hk Hb Heq. subst. forwards (Tw&G2&Hk2): corr_ref Hc Hb.
  forwards: k_after_kind HG Hk Hk2. discriminate.
Qed.

Lemma sim_env_push: forall (e e': renv) x y, (forall v y0, binds v y0 e -> binds v y0 e') ->
  (forall v y0, binds v y0 e' -> v <> w1' -> v <> w2' -> binds v y0 e) ->
  (forall v y0, binds v y0 (e & x ~ y) -> binds v y0 (e' & x ~ y)) /\
  (forall v y0, binds v y0 (e' & x ~ y) -> v <> w1' -> v <> w2' -> binds v y0 (e & x ~ y)).
Proof.
  introv He1 He2. split.
  - intros v y0 Hb. apply binds_push_inv in Hb. destruct Hb as [(->&->)|(Hne&Hb)]; [apply binds_push_eq| apply binds_push_neq; auto].
  - intros v y0 Hb H1 H2. apply binds_push_inv in Hb. destruct Hb as [(->&->)|(Hne&Hb)]; [apply binds_push_eq| apply binds_push_neq; auto].
Qed.

Lemma red_fv: forall c c', c ↦ c' -> forall v, v \in fv_config c -> v \in fv_config c'.
Proof. introv H; inverts H; intros v Hv; apply in_fvc_lv; auto. Qed.

Lemma sim_read: forall wObj m St Σ e Lv yObj yVal wVal ds cs G,
  Sim (config_mk (trm_read (avar_f wObj) m) St Σ e Lv) cs -> Inv Old fs G cs ->
  wVal \notin fv_config (config_mk (trm_read (avar_f wObj) m) St Σ e Lv) ->
  binds wObj yObj e -> binds yObj (item_obj ds) Σ -> defs_has ds (def_fld m (avar_f yVal)) ->
  wVal <> w1' -> wVal <> w2' ->
  exists G' cs', Sim (config_mk (trm_var (avar_f wVal)) St Σ (e & wVal ~ yVal)
      (fv_config (config_mk (trm_read (avar_f wObj) m) St Σ e Lv))) cs' /\ Inv Old fs G' cs' /\ old_kept Old cs cs'.
Proof.
  introv HS HI Hfr HbO HbY Hhas Hn1 Hn2.
  destruct cs as [t' s' Σ' e' Lv'].
  forwards (HG&Hc&Hoe'&HoS'): inv_basic HI.
  assert (HS0 := HS).
  destruct HS as (Ht&Hs&HdΣ&HbΣ&Hoe&He1&He2&Hb1&Hb2&Hb1r&Hb2r&HLv).
  forwards (wObj'&->&Hrw): rtrm_read_inv (eq_sym Ht).
  assert (HbO': binds wObj' yObj e') by (eapply (env_tr He1); eauto; rewrite Hrw; auto).
  assert (Hy: yObj \in dom Σ') by (rewrite <- HdΣ; eapply get_some_inv; eauto).
  forwards (it'&Hit'): get_some Hy.
  forwards Hit2: HbΣ Hit'. forwards Heq: binds_functional Hit2 HbY.
  forwards (ds'&->&Hds): ritem_obj_inv Heq.
  subst ds. forwards (d'&Hh'&Hd'): rdefs_has_inv Hhas.
  forwards (yVal'&->&Hry): rdef_fld_inv Hd'.
  assert (HI0 := HI). destruct HI0 as ((_&_&_&_&Hit&Href)&Hfo&Hto&Hnf).
  forwards (U&Tb&ds0&G2&z&Tz&Heqi&Hk&Hbz&Hzy&Hdt&Hlocs): Hit Hit'. inverts Heqi.
  forwards (Ty&G3&Hky): Hlocs Hh'.
  assert (Hyv: yVal' = yVal).
  { rewrite <- Hry. symmetry. apply rho_o.
    - eapply loc_not_w; eauto.
    - eapply loc_not_w; eauto. }
  subst yVal'.
  assert (Hfr': wVal \notin fv_config (config_mk (trm_read (avar_f wObj') m) s' Σ' e' Lv')).
  { intro Hin. forwards [Hc1|[Hc1|Hc1]]: sim_fv Hw12 HS0 Hoe' HoS' Hin; auto. }
  destruct (pres_read Hm HI Hfr' HbO' Hit' Hh') as [G' HI'].
  exists G' (config_mk (trm_var (avar_f wVal)) s' Σ' (e' & wVal ~ yVal) (fv_config (config_mk (trm_read (avar_f wObj') m) s' Σ' e' Lv'))).
  splits; auto.
  - forwards (Hp1&Hp2): sim_env_push wVal yVal He1 He2.
    assert (Hd: forall u y0, binds u y0 e -> u <> wVal).
    { intros u y0 Hb Heu. subst u. apply Hfr. rewrite fvc_iff. do 4 right; left. eapply get_some_inv; eauto. }
    simpl. splits.
    + rewrite rho_o; auto.
    + auto.
    + auto.
    + auto.
    + apply ok_push; auto; intro Hin; apply Hfr; rewrite fvc_iff; do 4 right; left; auto.
    + exact Hp1.
    + exact Hp2.
    + splits.
      * apply binds_push_neq; auto.
      * apply binds_push_neq; auto.
      * apply binds_push_neq; auto. intro Heu; first [exact (Hd w1 y1 Hb1r Heu) | exact (Hd w2 y2 Hb2r Heu)].
      * apply binds_push_neq; auto. intro Heu; first [exact (Hd w1 y1 Hb1r Heu) | exact (Hd w2 y2 Hb2r Heu)].
      * intros v Hv. exact (sim_fv Hw12 HS0 Hoe' HoS' Hv).
  - intros y it Hy0 Hb. auto.
Qed.

Lemma eupd_binds_inv: forall A (E: env A) y w z u, binds z u (eupd E y w) -> (z = y /\ u = w) \/ (z <> y /\ binds z u E).
Proof.
  intros A E; induction E using env_ind; intros y w z u Hb.
  - rewrite eupd_empty in Hb. false. eapply binds_empty_inv; eauto.
  - rewrite eupd_push in Hb. apply binds_push_inv in Hb. destruct Hb as [(->&->)|(Hne&Hb)].
    + case_if; [left; auto| right; split; auto; apply binds_push_eq].
    + destruct (IHE _ _ _ _ Hb) as [(->&->)|(Hne2&Hb2)]; [left; auto| right; split; auto; apply binds_push_neq; auto].
Qed.

Lemma sim_write: forall wObj m wArg St Σ e Lv yObj yArg Σr' cs G,
  Sim (config_mk (trm_write (avar_f wObj) m (avar_f wArg)) St Σ e Lv) cs -> Inv Old fs G cs ->
  heap_update Σ yObj m yArg Σr' -> binds wObj yObj e -> binds wArg yArg e ->
  yArg <> w1' -> yArg <> w2' ->
  exists G' cs', Sim (config_mk (trm_var (avar_f wArg)) St Σr' e
      (fv_config (config_mk (trm_write (avar_f wObj) m (avar_f wArg)) St Σ e Lv))) cs' /\ Inv Old fs G' cs' /\ old_kept Old cs cs'.
Proof.
  introv HS HI Hup HbO HbA Hn1 Hn2.
  destruct cs as [t' s' Σ' e' Lv'].
  forwards (HG&Hc&Hoe'&HoS'): inv_basic HI.
  assert (HS0 := HS).
  destruct HS as (Ht&Hs&HdΣ&HbΣ&Hoe&He1&He2&Hb1&Hb2&Hb1r&Hb2r&HLv).
  forwards (wObj'&wArg'&->&Hrw&Hra): rtrm_write_inv (eq_sym Ht).
  assert (HbO': binds wObj' yObj e') by (eapply (env_tr He1); eauto; rewrite Hrw; auto).
  assert (HbA': binds wArg' yArg e') by (eapply (env_tr He1); eauto; rewrite Hra; auto).
  destruct Hup as (HoΣ&HoΣr&HdΣr&Hfw&(dsr&dsr'&Hbr&Hu&Hbr')).
  assert (Hy: yObj \in dom Σ') by (rewrite <- HdΣ; eapply get_some_inv; eauto).
  forwards (it'&Hit'): get_some Hy.
  forwards Hit2: HbΣ Hit'. forwards Heq: binds_functional Hit2 Hbr.
  forwards (dss&->&Hds): ritem_obj_inv Heq.
  forwards (dss'&Hus&Hrs): defs_update_r Hu Hds. rewrite rho_o; auto.
  set (Σs' := eupd Σ' yObj (item_obj dss')).
  assert (Hups: heap_update Σ' yObj m yArg Σs').
  { splits; auto.
    - unfold Σs'. apply eupd_ok; auto.
    - unfold Σs'. rewrite eupd_dom; auto.
    - intros z v Hz Hb. unfold Σs'. apply eupd_binds_neq; auto.
    - exists dss dss'. splits; auto. unfold Σs'. apply eupd_binds_eq; auto. }
  forwards (HnO&Hkept&HI'): pres_write Hm HI Hups HbO' HbA'.
  exists G (config_mk (trm_var (avar_f wArg')) s' Σs' e' (fv_config (config_mk (trm_write (avar_f wObj') m (avar_f wArg')) s' Σ' e' Lv'))).
  splits; auto.
  - simpl. splits; auto.
    + rewrite Hra; auto.
    + rewrite <- HdΣr. unfold Σs'. rewrite eupd_dom. auto.
    + intros y it Hb. unfold Σs' in Hb. destruct (@eupd_binds_inv _ _ _ _ _ _ Hb) as [(->&->)|(Hne&Hb')].
      * simpl. rewrite Hrs. auto.
      * apply Hfw; auto.
    + splits; auto. intros v Hv. exact (sim_fv Hw12 HS0 Hoe' HoS' Hv).
Qed.

Lemma sim_same_env: forall t s Σ e Lv t' s' Σ' e' Lv' t2 s2 t2' s2' Σ2 Σ2',
  Sim (config_mk t s Σ e Lv) (config_mk t' s' Σ' e' Lv') -> ok e' -> ok Σ' ->
  t2 = rtrm rho t2' -> s2 = rstack rho s2' -> dom Σ2 = dom Σ2' -> (forall y it, binds y it Σ2' -> binds y (ritem rho it) Σ2) ->
  Sim (config_mk t2 s2 Σ2 e (fv_config (config_mk t s Σ e Lv))) (config_mk t2' s2' Σ2' e' (fv_config (config_mk t' s' Σ' e' Lv'))).
Proof.
  introv HS Hoe' HoS' H1 H2 H3 H4. assert (HS0 := HS).
  destruct HS as (Ht&Hs&HdΣ&HbΣ&Hoe&He1&He2&Hb1&Hb2&Hb1r&Hb2r&HLv).
  simpl. splits; auto. splits; auto. intros v Hv. exact (sim_fv Hw12 HS0 Hoe' HoS' Hv).
Qed.

Lemma sim_call: forall wObj m wArg St Σ e Lv yObj ds t cs G,
  Sim (config_mk (trm_call (avar_f wObj) m (avar_f wArg)) St Σ e Lv) cs -> Inv Old fs G cs ->
  binds yObj (item_obj ds) Σ -> defs_has ds (def_met m t) -> binds wObj yObj e ->
  exists G' cs', Sim (config_mk (open wArg (open_rec 1 wObj t)) St Σ e
      (fv_config (config_mk (trm_call (avar_f wObj) m (avar_f wArg)) St Σ e Lv))) cs' /\ Inv Old fs G' cs' /\ old_kept Old cs cs'.
Proof.
  introv HS HI HbY Hhas HbO.
  destruct cs as [t' s' Σ' e' Lv'].
  forwards (HG&Hc&Hoe'&HoS'): inv_basic HI.
  assert (HS0 := HS).
  destruct HS as (Ht&Hs&HdΣ&HbΣ&Hoe&He1&He2&Hb1&Hb2&Hb1r&Hb2r&HLv).
  forwards (wObj'&wArg'&->&Hrw&Hra): rtrm_call_inv (eq_sym Ht).
  assert (HbO': binds wObj' yObj e') by (eapply (env_tr He1); eauto; rewrite Hrw; auto).
  assert (Hy: yObj \in dom Σ') by (rewrite <- HdΣ; eapply get_some_inv; eauto).
  forwards (it'&Hit'): get_some Hy.
  forwards Hit2: HbΣ Hit'. forwards Heq: binds_functional Hit2 HbY.
  forwards (dss&->&Hds): ritem_obj_inv Heq. subst ds.
  forwards (d'&Hh'&Hd'): rdefs_has_inv Hhas.
  forwards (t''&->&Hrt): rdef_met_inv Hd'.
  forwards HI': pres_call Hm HI Hit' Hh' HbO'.
  exists G (config_mk (open wArg' (open_rec 1 wObj' t'')) s' Σ' e' (fv_config (config_mk (trm_call (avar_f wObj') m (avar_f wArg')) s' Σ' e' Lv'))).
  splits; auto.
  eapply sim_same_env; eauto.
  rewrite <- Hrt, <- Hrw, <- Hra. unfold open. rewrite !(proj1 rtrm_open_rec). auto.
  intros y it _ Hb. auto.
Qed.

Lemma sim_let_push: forall s0 u St Σ e Lv cs G,
  Sim (config_mk (trm_let s0 u) St Σ e Lv) cs -> Inv Old fs G cs ->
  exists G' cs', Sim (config_mk s0 (stack_cons (frame_let u) St) Σ e
      (fv_config (config_mk (trm_let s0 u) St Σ e Lv))) cs' /\ Inv Old fs G' cs' /\ old_kept Old cs cs'.
Proof.
  introv HS HI.
  destruct cs as [t' s' Σ' e' Lv'].
  forwards (HG&Hc&Hoe'&HoS'): inv_basic HI.
  assert (HS0 := HS).
  destruct HS as (Ht&Hs&HdΣ&HbΣ&Hoe&He1&He2&Hb1&Hb2&Hb1r&Hb2r&HLv).
  forwards (s0'&u'&->&Hr1&Hr2): rtrm_let_inv (eq_sym Ht).
  forwards HI': pres_let_push HI.
  exists G (config_mk s0' (stack_cons (frame_let u') s') Σ' e' (fv_config (config_mk (trm_let s0' u') s' Σ' e' Lv'))).
  splits; auto.
  - eapply sim_same_env; eauto. simpl. rewrite Hr2, Hs. auto.
  - intros y it _ Hb. auto.
Qed.

Context (Hfs: w1' \notin fv fs /\ w2' \notin fv fs).

Lemma rstack_fs: rstack rho fs = fs.
Proof.
  apply rstack_agree. intros v Hv. apply rho_o.
  - intro; subst. apply (proj1 Hfs). auto.
  - intro; subst. apply (proj2 Hfs). auto.
Qed.

Lemma sim_let_var: forall x t St Σ e Lv cs G,
  Sim (config_mk (trm_var (avar_f x)) (stack_cons (frame_let t) St) Σ e Lv) cs -> Inv Old fs G cs ->
  stack_cons (frame_let t) St <> fs ->
  exists G' cs', Sim (config_mk (open x t) St Σ e
      (fv_config (config_mk (trm_var (avar_f x)) (stack_cons (frame_let t) St) Σ e Lv))) cs' /\ Inv Old fs G' cs' /\ old_kept Old cs cs'.
Proof.
  introv HS HI Hact.
  destruct cs as [t' s' Σ' e' Lv'].
  forwards (HG&Hc&Hoe'&HoS'): inv_basic HI.
  assert (HS0 := HS).
  destruct HS as (Ht&Hs&HdΣ&HbΣ&Hoe&He1&He2&Hb1&Hb2&Hb1r&Hb2r&HLv).
  forwards (x'&->&Hrx): rtrm_var_inv (eq_sym Ht).
  forwards (t''&st''&->&Hrt&Hrs): rstack_cons_inv (eq_sym Hs).
  assert (Hac: active fs (config_mk (trm_var (avar_f x')) (stack_cons (frame_let t'') st'') Σ' e' Lv')).
  { simpl. intros (Heq&_). apply Hact. rewrite Hs, Heq. apply rstack_fs. }
  forwards HI': pres_let_var Hm HI Hac.
  exists G (config_mk (open x' t'') st'' Σ' e' (fv_config (config_mk (trm_var (avar_f x')) (stack_cons (frame_let t'') st'') Σ' e' Lv'))).
  splits; auto.
  - eapply sim_same_env; eauto. rewrite <- Hrt, <- Hrx. unfold open. rewrite (proj1 rtrm_open_rec). auto.
  - intros y it _ Hb. auto.
Qed.

Lemma dv_rho: forall (Es Er: renv),
  (forall u z, binds u z Es -> rho z = z) ->
  (forall v z, binds v z Es -> binds (rho v) z Er) ->
  (forall v, v \notin dom Es -> rho v = v /\ v \notin dom Er) ->
  forall v, rho (dv Es v) = dv Er (rho v).
Proof.
  introv HA HB HC. intros v. unfold dv. destruct (get v Es) eqn:Hg.
  - assert (Hb: binds v v0 Es) by exact Hg. rewrite (binds_get (HB _ _ Hb)). apply (HA _ _ Hb).
  - forwards Hn: get_none_inv Hg. destruct (HC _ Hn) as [Hr Hn2]. rewrite Hr. rewrite (get_none Hn2). auto.
Qed.

Lemma sim_let_obj: forall T ds t St Σ e Lv y w cs G,
  Sim (config_mk (trm_lit (lit_obj T ds) t) St Σ e Lv) cs -> Inv Old fs G cs ->
  y \notin fv_config (config_mk (trm_lit (lit_obj T ds) t) St Σ e Lv) ->
  w \notin fv_config (config_mk (trm_lit (lit_obj T ds) t) St Σ e Lv) -> w <> y ->
  y <> w1' -> y <> w2' -> w <> w1' -> w <> w2' -> y \notin Old ->
  exists G' cs', Sim (config_mk (open w t) St (Σ & y ~ item_obj (deref_defs (e & w ~ y) (open w ds))) (e & w ~ y)
      (fv_config (config_mk (trm_lit (lit_obj T ds) t) St Σ e Lv))) cs' /\ Inv Old fs G' cs' /\ old_kept Old cs cs'.
Proof.
  introv HS HI Hfy Hfw Hwy Hy1 Hy2 Hw1 Hw2 HyO.
  destruct cs as [t' s' Σ' e' Lv'].
  forwards (HG&Hc&Hoe'&HoS'): inv_basic HI.
  assert (HS0 := HS).
  destruct HS as (Ht&Hs&HdΣ&HbΣ&Hoe&He1&He2&Hb1&Hb2&Hb1r&Hb2r&HLv).
  forwards (T'&ds'&t''&->&HrT&Hrds&Hrt): rtrm_litobj_inv (eq_sym Ht).
  assert (Hfy': y \notin fv_config (config_mk (trm_lit (lit_obj T' ds') t'') s' Σ' e' Lv')).
  { intro Hin. forwards [Hc1|[Hc1|Hc1]]: sim_fv Hw12 HS0 Hoe' HoS' Hin; auto. }
  assert (Hfw': w \notin fv_config (config_mk (trm_lit (lit_obj T' ds') t'') s' Σ' e' Lv')).
  { intro Hin. forwards [Hc1|[Hc1|Hc1]]: sim_fv Hw12 HS0 Hoe' HoS' Hin; auto. }
  destruct (pres_let_obj Hm HI Hfy' Hfw' Hwy HyO) as [G' HI'].
  assert (Hde: forall u, u \in dom e -> u \in dom e') by (intros u Hu; forwards (yu&Hyu): get_some Hu; eapply get_some_inv; apply He1; eauto).
  assert (Hvnk: forall v z, binds v z e' -> z \notin dom e') by (eapply vals_not_keys; eauto).
  assert (Hwe': w # e') by (intro Hin; apply Hfw'; rewrite fvc_iff; do 4 right; left; auto).
  assert (Hwe: w # e) by (intro Hin; apply Hwe'; auto).
  assert (Hye': y # e') by (intro Hin; apply Hfy'; rewrite fvc_iff; do 4 right; left; auto).
  assert (Hzw: forall v z, binds v z e' -> z <> w).
  { intros v z Hb Heq. subst. apply Hfw'. rewrite fvc_iff. do 5 right; left. eapply fv_env_binds; [exact Hb|]. change (w \in \{w}). apply in_singleton_self. }
  set (Es := e' & w ~ y). set (Er := e & w ~ y).
  assert (HoEs: ok Es) by (apply ok_push; auto).
  assert (HoEr: ok Er) by (apply ok_push; auto).
  assert (HnEs: forall v z, binds v z Es -> z \notin dom Es).
  { intros v z Hb. unfold Es in *. rewrite dom_push, notin_union, notin_singleton.
    apply binds_push_inv in Hb. destruct Hb as [(->&->)|(Hne&Hb)]; split; auto; [eapply Hzw; eauto| eapply Hvnk; eauto]. }
  assert (HnEr: forall v z, binds v z Er -> z \notin dom Er).
  { intros v z Hb. unfold Er in *. rewrite dom_push, notin_union, notin_singleton.
    apply binds_push_inv in Hb. destruct Hb as [(->&->)|(Hne&Hb)].
    - split; auto; intro Hin; apply Hye'; apply Hde; auto.
    - split; [eapply Hzw; apply He1; eauto|]. intro Hin. eapply Hvnk; [apply He1; eauto| auto]. }
  assert (Hw1d: w1' \in dom e') by (eapply get_some_inv; eauto).
  assert (Hw2d: w2' \in dom e') by (eapply get_some_inv; eauto).
  assert (HA: forall u z, binds u z Es -> rho z = z).
  { intros u z Hb. unfold Es in Hb. apply binds_push_inv in Hb. destruct Hb as [(->&->)|(Hne&Hb)].
    - apply rho_o; auto.
    - apply rho_o; intro; subst; eapply Hvnk; eauto. }
  assert (HB: forall v z, binds v z Es -> binds (rho v) z Er).
  { intros v z Hb. unfold Es, Er in *. apply binds_push_inv in Hb. destruct Hb as [(->&->)|(Hne&Hb)].
    - rewrite rho_o; auto; apply binds_push_eq.
    - assert (Hw1w: w1 <> w) by (intro; subst; apply Hwe; eapply get_some_inv; eauto).
      assert (Hw2w: w2 <> w) by (intro; subst; apply Hwe; eapply get_some_inv; eauto).
      destruct (rho_cases w1 w2 Hw12 v) as [(->&Hr)|[(->&Hr)|(Hv1&Hv2&Hr)]]; rewrite Hr.
      + forwards ->: binds_functional Hb Hb1. apply binds_push_neq; auto.
      + forwards ->: binds_functional Hb Hb2. apply binds_push_neq; auto.
      + apply binds_push_neq; auto. }
  assert (HC: forall v, v \notin dom Es -> rho v = v /\ v \notin dom Er).
  { intros v Hv. unfold Es, Er in *. rewrite dom_push, notin_union in Hv |- *. destruct Hv as [Hv1 Hv2]. split.
    - apply rho_o; intro; subst; auto.
    - split; [auto| intro Hin; apply Hv2; apply Hde; auto]. }
  assert (Hav: forall a, ra rho (deref Es a) = deref Er (ra rho a)).
  { intros [n|v].
    - change (ra rho (avar_b n)) with (avar_b n). rewrite !deref_b. reflexivity.
    - simpl. rewrite (deref_avar_get _ HoEs HnEs), (deref_avar_get _ HoEr HnEr). simpl. f_equal. apply dv_rho; auto. }
  assert (Hit: ritem rho (item_obj (deref_defs Es (open w ds'))) = item_obj (deref_defs Er (open w ds))).
  { simpl. f_equal. change (rdefs rho (deref_defs_fix Es (open w ds')) = deref_defs_fix Er (open w ds)).
    rewrite (@rdefs_deref rho Es Er Hav). f_equal. rewrite <- Hrds. unfold open. rewrite (proj2 (proj2 (proj2 rtrm_open_rec))). rewrite rho_o; auto. }
  assert (Hw1w: w1 <> w) by (intro; subst; apply Hwe; eapply get_some_inv; eauto).
  assert (Hw2w: w2 <> w) by (intro; subst; apply Hwe; eapply get_some_inv; eauto).
  exists G' (config_mk (open w t'') s' (Σ' & y ~ item_obj (deref_defs (e' & w ~ y) (open w ds'))) (e' & w ~ y)
    (fv_config (config_mk (trm_lit (lit_obj T' ds') t'') s' Σ' e' Lv'))).
  splits; auto.
  - forwards (Hp1&Hp2): sim_env_push w y He1 He2.
    simpl. splits.
    + rewrite <- Hrt. unfold open. rewrite (proj1 rtrm_open_rec). rewrite rho_o; auto.
    + auto.
    + rewrite !dom_push. rewrite HdΣ. auto.
    + intros y0 it Hb. apply binds_push_inv in Hb. destruct Hb as [(->&->)|(Hne&Hb)].
      * fold Es. rewrite Hit. apply binds_push_eq.
      * apply binds_push_neq; auto.
    + apply ok_push; auto.
    + exact Hp1.
    + exact Hp2.
    + splits.
      * apply binds_push_neq; auto.
      * apply binds_push_neq; auto.
      * apply binds_push_neq; auto.
      * apply binds_push_neq; auto.
      * intros v Hv. exact (sim_fv Hw12 HS0 Hoe' HoS' Hv).
  - intros y0 it _ Hb. simpl in Hb |- *. apply binds_push_neq; auto.
    intro; subst. apply Hfy'. rewrite fvc_iff. do 2 right; left. eapply get_some_inv; eauto.
Qed.

Lemma ty_apply_fun: forall G Go e t T, ty_trm typing_mode G Go e t T -> forall a b, t = trm_apply a b -> mode_has_fun typing_mode.
Proof. introv H; induction H; introv Heq; try discriminate; eauto. Qed.

Lemma ty_litfun_fun: forall G Go e t T, ty_trm typing_mode G Go e t T -> forall T1 t1 u, t = trm_lit (lit_fun T1 t1) u -> mode_has_fun typing_mode.
Proof.
  introv H; induction H; introv Heq; try discriminate; eauto.
  inverts Heq. match goal with Hl: _ ⁏ _ ⊢ lit_fun _ _ ∶ _ |- _ => inverts Hl end. auto.
Qed.

Lemma sim_step_all: forall cr cr' cs G,
  Sim cr cs -> Inv Old fs G cs -> cr ↦ cr' ->
  ~ (config_stack cr = fs /\ exists w, config_trm cr = trm_var (avar_f w)) ->
  w1' \notin fv_config cr' -> w2' \notin fv_config cr' ->
  (forall y, y \in Old -> y \in dom (config_heap cr)) ->
  exists G' cs', Sim cr' cs' /\ Inv Old fs G' cs' /\ old_kept Old cs cs'.
Proof.
  introv HS HI Hred Hnfe Hf1 Hf2 HOld.
  assert (Hfr := red_fv Hred).
  assert (Hn1: forall v, v \in fv_config cr -> v <> w1') by (intros v Hv Heq; subst; apply Hf1; auto).
  assert (Hn2: forall v, v \in fv_config cr -> v <> w2') by (intros v Hv Heq; subst; apply Hf2; auto).
  assert (HI0 := HI). destruct cs as [t' s' Σ' e' Lv']. destruct HI0 as (_&_&(X&T0&T1&HSt&Ht&_)&_).
  inversion Hred; subst.
  - (* read *)
    match goal with Hf: fresh _ _ _ |- _ => destruct Hf as [Hfw _] end.
    eapply sim_read; eauto.
    + intro Heq; subst. apply Hf1. rewrite fvc_iff. do 4 right; left. rewrite dom_push, in_union, in_singleton. auto.
    + intro Heq; subst. apply Hf2. rewrite fvc_iff. do 4 right; left. rewrite dom_push, in_union, in_singleton. auto.
  - (* write *)
    eapply sim_write; eauto.
    + apply Hn1. rewrite fvc_iff. do 5 right; left. eapply fv_env_binds; [eassumption|]. change (yArg \in \{yArg}). apply in_singleton_self.
    + apply Hn2. rewrite fvc_iff. do 5 right; left. eapply fv_env_binds; [eassumption|]. change (yArg \in \{yArg}). apply in_singleton_self.
  - (* call *) eapply sim_call; eauto.
  - (* apply *)
    false. simpl in HS. destruct HS as (Htr&_). forwards (x'&y'&->): rtrm_apply_inv (eq_sym Htr).
    pose proof (ty_apply_fun Ht eq_refl) as Hf. rewrite (sefm_fun Hm) in Hf. discriminate.
  - (* let_fun *)
    false. simpl in HS. destruct HS as (Htr&_). forwards (T'&t1'&u'&->): rtrm_litfun_inv (eq_sym Htr).
    pose proof (ty_litfun_fun Ht eq_refl) as Hf. rewrite (sefm_fun Hm) in Hf. discriminate.
  - (* let_obj *)
    match goal with Hf: fresh _ _ _ |- _ => destruct Hf as [Hfy [Hfw _]] end.
    assert (Hfw': w \notin fv_config (config_mk (trm_lit (lit_obj T ds) t) fs0 Sigma e Lv)) by (intro Hin; apply Hfw; rewrite in_union; auto).
    eapply sim_let_obj; eauto.
    + intro Heq; subst. apply Hf1. rewrite fvc_iff. do 2 right; left. rewrite dom_push, in_union, in_singleton. auto.
    + intro Heq; subst. apply Hf2. rewrite fvc_iff. do 2 right; left. rewrite dom_push, in_union, in_singleton. auto.
    + intro Heq; subst. apply Hf1. rewrite fvc_iff. do 4 right; left. rewrite dom_push, in_union, in_singleton. auto.
    + intro Heq; subst. apply Hf2. rewrite fvc_iff. do 4 right; left. rewrite dom_push, in_union, in_singleton. auto.
    + intro Hin. apply HOld in Hin. apply Hfy. rewrite fvc_iff. do 2 right; left. auto.
  - (* let_var *)
    eapply sim_let_var; eauto. intro Heq. apply Hnfe. simpl. split; eauto.
  - (* let_push *) eapply sim_let_push; eauto.
Qed.
End Step.

(* ---------- D28 ---------- *)

Lemma rc_zero: forall c c', c ⊣ 0 ↦* c' -> c' = c.
Proof. introv H. inverts H. auto. Qed.

Lemma path_fv: forall c n c', c ⊣ n ↦* c' -> forall v, v \in fv_config c -> v \in fv_config c'.
Proof. introv H; induction H; intros v Hv; auto. eapply red_fv; eauto. Qed.

Lemma min_ex: forall (P: nat -> Prop) n, P n -> exists m, P m /\ m <= n /\ forall j, j < m -> ~ P j.
Proof.
  intros P n. induction n as [n IH] using (well_founded_induction Wf_nat.lt_wf). intros Hp.
  destruct (classic (exists j, j < n /\ P j)) as [(j&Hj&Hpj)|Hn].
  - forwards (m&Hm&Hle&Hmin): IH Hj Hpj. exists m. splits; auto. lia.
  - exists n. splits; auto. intros j Hj Hpj. apply Hn. eauto.
Qed.

Lemma step_suffix: forall C C' fs X, C ↦ C' -> config_stack C = stack_append X fs ->
  ~ (config_stack C = fs /\ exists w, config_trm C = trm_var (avar_f w)) ->
  exists X', config_stack C' = stack_append X' fs.
Proof.
  introv Hr HX Hn. inverts Hr; simpl in *; eauto.
  - destruct X as [|f X0]; simpl in HX.
    + false. apply Hn. split; eauto.
    + inverts HX. eauto.
  - exists (stack_cons (frame_let t) X). simpl. rewrite HX. auto.
Qed.

Lemma defs_has_fv: forall ds d, defs_has ds d -> forall v, v \in fv_def d -> v \in fv_defs ds.
Proof.
  intros ds; induction ds; introv Hd Hv; unfold defs_has in Hd; simpl in Hd; [discriminate|].
  simpl. rewrite in_union. case_if in Hd.
  - inverts Hd. auto.
  - left. eapply IHds; eauto.
Qed.

Lemma frame_min: forall c1 j0 c3,
  c1 ⊣ j0 ↦* c3 -> config_stack c3 = config_stack c1 -> (exists w, config_trm c3 = trm_var (avar_f w)) ->
  (forall j c, j < j0 -> c1 ⊣ j ↦* c -> ~ (config_stack c = config_stack c1 /\ exists w, config_trm c = trm_var (avar_f w))) ->
  frame_end_in c1 j0 c3.
Proof.
  introv Hp Hs Hw Hmin. unfold frame_end_in. splits; auto.
  assert (Gen: forall k' C4, c1 ⊣ k' ↦* C4 -> k' <= j0 -> exists X, config_stack C4 = stack_append X (config_stack c1)).
  { introv Hp'. induction Hp'; intros Hle.
    - exists stack_nil. auto.
    - forwards (X&HX): IHHp' Hp Hs Hmin. lia.
      eapply step_suffix; eauto. }
  unfold frame_within. intros k' C4 Hk Hp4. forwards (X&HX): Gen Hp4 Hk. exists X. auto.
Qed.

Lemma fv_var_eq: forall x: var, fv x = \{x}.
Proof. reflexivity. Qed.

Lemma ritem_agree_id: forall s it, (forall v, v \in fv it -> s v = v) -> ritem s it = it.
Proof.
  intros s [ds|t] H; simpl; f_equal; [apply rdefs_agree_id| apply rtrm_agree_id]; intros v Hv; apply H; simpl; auto.
Qed.

Section Main.
Context {typing_mode: Mode}.
Context (Hm: sefm typing_mode).
Context (w1 w2 w1' w2' y1 y2: var) (m: met_label) (TZv: typ) (fs: stack) (Σ1: heap) (e1: renv) (Lv1: vars) (G: ctx) (T: typ).
Context (Hty: ty_config G (config_mk (trm_call (avar_f w1) m (avar_f w2)) fs Σ1 e1 Lv1) T).
Context (Hp1: G⁏e1 ⊢ w1 ∶ typ_rcd (dec_met m typ_nocap TZv typ_top)).
Context (Hp2: G⁏e1 ⊢ w2 ∶ TZv).
Context (Hp3: G⁏e1 ⊢ typ_nocap <: TZv).
Context (Hf1: w1' \notin fv_config (config_mk (trm_call (avar_f w1) m (avar_f w2)) fs Σ1 e1 Lv1)).
Context (Hf2: w2' \notin fv_config (config_mk (trm_call (avar_f w1) m (avar_f w2)) fs Σ1 e1 Lv1)).
Context (Hw12: w1' <> w2').
Context (Hb1: binds w1 y1 e1).
Context (Hb2: binds w2 y2 e1).

Notation c1 := (config_mk (trm_call (avar_f w1) m (avar_f w2)) fs Σ1 e1 Lv1).
Notation Sim := (Sim w1 w1' w2 w2' y1 y2).
Notation rho := (rho w1 w1' w2 w2').

Lemma rho_c1: forall v, v \in fv_config c1 -> rho v = v.
Proof. intros v Hv. apply rho_o; intro; subst; auto. Qed.

Lemma first_step: forall c, c1 ↦ c ->
  exists G' cs, Sim c cs /\ Inv (dom Σ1) fs G' cs /\ (forall y it, binds y it Σ1 -> binds y it (config_heap cs)).
Proof.
  introv Hr. inversion Hr as [| | yObj wObj m0 Σ0 e0 Lv0 wArg t ds fs0 HbY Hhas HbO | | | | |]; subst.
  forwards ->: binds_functional HbO Hb1.
  destruct (start Hm Hty Hp1 Hp2 Hp3 Hf1 Hf2 Hw12 HbO HbY Hhas) as (y2'&G'&Hb2'&HI).
  forwards ->: binds_functional Hb2' Hb2.
  forwards ((HG&Hc&Hoe&HoS&_)&_): init_inv Hm Hty.
  assert (HΣ: forall v, v \in fv_env Σ1 -> rho v = v) by (intros v Hv; apply rho_c1; rewrite fvc_iff; tauto).
  assert (Ht: forall v, v \in fv_trm t -> rho v = v).
  { intros v Hv. apply HΣ. eapply fv_env_binds; [exact HbY|]. simpl. eapply defs_has_fv; eauto. }
  eexists G'. eexists. splits; [| exact HI|].
  - assert (H1e: w1' # e1) by (intro Hin; apply Hf1; rewrite fvc_iff; tauto).
    assert (H2e: w2' # e1) by (intro Hin; apply Hf2; rewrite fvc_iff; tauto).
    simpl. splits.
    + unfold open. rewrite !(proj1 rtrm_open_rec). rewrite rho_1, rho_2, rtrm_agree_id; auto.
    + symmetry. apply rstack_fs; auto. split; intro Hin; [apply Hf1| apply Hf2]; rewrite fvc_iff; tauto.
    + auto.
    + intros y it Hb. rewrite ritem_agree_id; auto. intros v Hv. apply HΣ. eapply fv_env_binds; eauto.
    + auto.
    + intros v y Hb. apply binds_push_neq; [apply binds_push_neq|]; auto.
      * intro; subst. apply H1e. eapply get_some_inv; eauto.
      * intro; subst. apply H2e. eapply get_some_inv; eauto.
    + intros v y Hb Hv1 Hv2. apply binds_push_inv in Hb. destruct Hb as [(->&->)|(_&Hb)]; [false; auto|].
      apply binds_push_inv in Hb. destruct Hb as [(->&->)|(_&Hb)]; [false; auto| auto].
    + splits.
      * apply binds_push_neq; [apply binds_push_eq| auto].
      * apply binds_push_eq.
      * auto.
      * auto.
      * intros v Hv.
        assert (Hy1: y1 \in fv_env e1) by (eapply fv_env_binds; [exact Hb1|]; rewrite fv_var_eq; apply in_singleton_self).
        assert (Hy2: y2 \in fv_env e1) by (eapply fv_env_binds; [exact Hb2|]; rewrite fv_var_eq; apply in_singleton_self).
        assert (Hd1: w1 \in dom e1) by (eapply get_some_inv; eauto).
        assert (Hd2: w2 \in dom e1) by (eapply get_some_inv; eauto).
        rewrite !dom_push, !fv_env_push, !fv_var_eq in Hv. repeat rewrite in_union in Hv. repeat rewrite in_union. repeat rewrite in_singleton in Hv.
        repeat match goal with H: _ \/ _ |- _ => destruct H as [H|H] end; try subst v; tauto.
  - intros y it Hb. auto.
Qed.

Lemma Hfs_c1: w1' \notin fv fs /\ w2' \notin fv fs.
Proof. split; intro Hin; [apply Hf1| apply Hf2]; rewrite fvc_iff; tauto. Qed.

Lemma main_ind: forall c0 n c, c0 ⊣ n ↦* c -> c0 = c1 -> 1 <= n ->
  (forall j c', j < n -> c1 ⊣ j ↦* c' -> ~ (config_stack c' = fs /\ exists w, config_trm c' = trm_var (avar_f w))) ->
  w1' \notin fv_config c -> w2' \notin fv_config c ->
  exists G' cs, Sim c cs /\ Inv (dom Σ1) fs G' cs /\ (forall y it, binds y it Σ1 -> binds y it (config_heap cs)).
Proof.
  introv Hp. induction Hp; intros Hc0 Hn Hnfe Hc1 Hc2; [lia|]. subst C1.
  destruct n as [|n'].
  - forwards ->: rc_zero Hp. apply first_step; auto.
  - assert (HC2a: w1' \notin fv_config C2) by (intro Hin; apply Hc1; eapply red_fv; eauto).
    assert (HC2b: w2' \notin fv_config C2) by (intro Hin; apply Hc2; eapply red_fv; eauto).
    assert (Hn': forall j c', j < S n' -> c1 ⊣ j ↦* c' -> ~ (config_stack c' = fs /\ exists w, config_trm c' = trm_var (avar_f w))).
    { intros j c' Hj Hp'. apply (Hnfe j c'); auto. }
    assert (H1n: 1 <= S n') by lia.
    destruct (IHHp eq_refl H1n Hn' HC2a HC2b) as (G0&cs&HS&HI&Hk).
    assert (Hne: ~ (config_stack C2 = fs /\ exists w, config_trm C2 = trm_var (avar_f w))) by (apply (Hnfe (S n') C2); auto).
    assert (HOld: forall y, y \in dom Σ1 -> y \in dom (config_heap C2)).
    { intros y Hy. forwards (it&Hit): get_some Hy. forwards Hit': Hk Hit.
      destruct C2 as [tC sC ΣC eC LvC]. destruct cs as [t' s' Σ' e' Lv'].
      destruct HS as (_&_&HdΣ&_). simpl in *. rewrite HdΣ. eapply get_some_inv; eauto. }
    destruct (@sim_step_all _ Hm (dom Σ1) fs w1 w1' w2 w2' y1 y2 Hw12 Hfs_c1 C2 C3 cs G0 HS HI H Hne Hc1 Hc2 HOld) as (G'&cs'&HS'&HI'&Hk').
    exists G' cs'. splits; auto. intros y it Hb. apply Hk'; [eapply get_some_inv; eauto| auto].
Qed.
End Main.

Theorem SefG_I_dev : forall (typing_mode : Mode) (w1 : var) (m : met_label) (w2 : var)
         (TZv : typ) (c1 : config) (G : ctx) (c4 : config) (k : nat),
  mode_has_sef typing_mode ->
  mode_has_mutability typing_mode ->
  config_trm c1 = trm_call (avar_f w1) m (avar_f w2) ->
  (G ⁏ (config_env c1) ⊢ w1 ∶ typ_rcd (dec_met m typ_nocap TZv typ_top) /\
   G ⁏ (config_env c1) ⊢ w2 ∶ TZv /\
   G ⁏ (config_env c1) ⊢ typ_nocap <: TZv) ->
  (exists T1, ty_config G c1 T1) ->
  c1 ⊣k↦* c4 ->
  (exists j c3, frame_end_in c1 j c3 /\ j < k) \/
  subheap_unchanged (config_heap c1) (config_heap c4).
Proof.
  introv Hs Hmu Htrm (Hp1&Hp2&Hp3) (T1&Hty) Hpath.
  assert (Hm: sefm typing_mode) by (split; auto).
  destruct c1 as [t fs Σ1 e1 Lv1]. simpl in Htrm, Hp1, Hp2, Hp3. subst t.
  destruct (classic (exists j c3, j < k /\ config_mk (trm_call (avar_f w1) m (avar_f w2)) fs Σ1 e1 Lv1 ⊣ j ↦* c3 /\
     config_stack c3 = fs /\ exists w, config_trm c3 = trm_var (avar_f w))) as [Hex|Hnex].
  - left. destruct Hex as (j&c3&Hj&Hp&Hs3&Hw3).
    destruct (min_ex (fun j => exists c3, config_mk (trm_call (avar_f w1) m (avar_f w2)) fs Σ1 e1 Lv1 ⊣ j ↦* c3 /\
       config_stack c3 = fs /\ exists w, config_trm c3 = trm_var (avar_f w)) j) as (j0&(c30&Hp0&Hs0&Hw0)&Hle&Hmin).
    { eauto. }
    exists j0 c30. split; [|lia].
    apply frame_min; auto.
    intros j' c Hj' Hp' (Hs'&Hw'). apply (Hmin j'); auto. eauto.
  - right.
    destruct k as [|k'].
    + forwards ->: rc_zero Hpath. auto.
    + forwards (_&_&_&Htf): init_inv Hm Hty.
      forwards (y1&Hb1): Htf w1. apply tfree_trm_call_l.
      forwards (y2&Hb2): Htf w2. apply tfree_trm_call_r.
      destruct (var_fresh (fv_config c4)) as [w1' Hw1'].
      destruct (var_fresh (fv_config c4 \u \{w1'})) as [w2' Hw2'].
      assert (Hne: w1' <> w2') by (intro; subst; apply Hw2'; rewrite in_union, in_singleton; auto).
      assert (Hw2'': w2' \notin fv_config c4) by (intro Hin; apply Hw2'; rewrite in_union; auto).
      assert (Hf1: w1' \notin fv_config (config_mk (trm_call (avar_f w1) m (avar_f w2)) fs Σ1 e1 Lv1))
        by (intro Hin; apply Hw1'; eapply path_fv; eauto).
      assert (Hf2: w2' \notin fv_config (config_mk (trm_call (avar_f w1) m (avar_f w2)) fs Σ1 e1 Lv1))
        by (intro Hin; apply Hw2''; eapply path_fv; eauto).
      assert (Hnfe: forall j c', j < S k' -> config_mk (trm_call (avar_f w1) m (avar_f w2)) fs Σ1 e1 Lv1 ⊣ j ↦* c' ->
        ~ (config_stack c' = fs /\ exists w, config_trm c' = trm_var (avar_f w))).
      { intros j c' Hj Hp' (Hs'&Hw'). apply Hnex. eauto 7. }
      assert (H1k: 1 <= S k') by lia.
      destruct (main_ind Hm Hty Hp1 Hp2 Hp3 Hf1 Hf2 Hne Hb1 Hb2 Hpath eq_refl H1k Hnfe Hw1' Hw2'') as (G'&cs&HS&HI&Hk).
      intros y it Hb. forwards Hb': Hk Hb.
      destruct c4 as [t4 s4 Σ4 e4 Lv4]. destruct cs as [t' s' Σ' e' Lv']. simpl in HS, Hb' |- *.
      destruct HS as (_&_&_&HbΣ&_). forwards Hb4: HbΣ Hb'.
      rewrite ritem_agree_id in Hb4; auto.
      intros v Hv. apply rho_o; auto; intro; subst; [apply Hf1| apply Hf2]; rewrite fvc_iff; do 3 right; left; eapply fv_env_binds; eauto.
Qed.

Theorem SefG_I :
  forall (typing_mode : Mode) (w1 : var) (m : met_label) (w2 : var)
         (TZv : typ) (c1 : config) (G : ctx) (c4 : config) (k : nat),
  mode_has_sef typing_mode ->
  mode_has_mutability typing_mode ->
  config_trm c1 = trm_call (avar_f w1) m (avar_f w2) ->
  (G ⁏ (config_env c1) ⊢ w1 ∶ typ_rcd (dec_met m typ_nocap TZv typ_top) /\
   G ⁏ (config_env c1) ⊢ w2 ∶ TZv /\
   G ⁏ (config_env c1) ⊢ typ_nocap <: TZv) ->
  (exists T1, ty_config G c1 T1) ->
  c1 ⊣k↦* c4 ->
  (exists j c3, frame_end_in c1 j c3 /\ j < k) \/
  subheap_unchanged (config_heap c1) (config_heap c4).
Proof.
  intros typing_mode w1 m w2 TZv c1 G c4 k H1 H2 H3 H4 H5 H6.
  exact (@SefG_I_dev typing_mode w1 m w2 TZv c1 G c4 k H1 H2 H3 H4 H5 H6).
Qed.
