From Mctt.Core Require Import Base.

From Mctt.Core.Semantic Require Export NbE.

Import Domain_Notations.

From Coq Require Import Lia PeanoNat List.

(* ===== Det ===== *)

Scheme eval_exp_mut := Induction for eval_exp Sort Prop
with eval_natrec_mut := Induction for eval_natrec Sort Prop
with eval_app_mut := Induction for eval_app Sort Prop
with eval_snd_mut := Induction for eval_snd Sort Prop
with eval_eqrec_mut := Induction for eval_eqrec Sort Prop
with eval_sub_mut := Induction for eval_sub Sort Prop.

Combined Scheme eval_mut from eval_exp_mut, eval_natrec_mut, eval_app_mut, eval_snd_mut, eval_eqrec_mut, eval_sub_mut.

Lemma eval_fst_det : forall m r r', eval_fst m r -> eval_fst m r' -> r = r'.
Proof. intros m r r' H1 H2; inversion H1; inversion H2; subst; congruence. Qed.

Ltac inv H := inversion H; subst; clear H.

Lemma eval_det :
  (forall M ρ r, eval_exp M ρ r -> forall r', eval_exp M ρ r' -> r = r') /\
  (forall A MZ MS m ρ r, eval_natrec A MZ MS m ρ r -> forall r', eval_natrec A MZ MS m ρ r' -> r = r') /\
  (forall m n r, eval_app m n r -> forall r', eval_app m n r' -> r = r') /\
  (forall m r, eval_snd m r -> forall r', eval_snd m r' -> r = r') /\
  (forall a B BR m1 m2 n ρ r, eval_eqrec a B BR m1 m2 n ρ r -> forall r', eval_eqrec a B BR m1 m2 n ρ r' -> r = r') /\
  (forall σ ρ r, eval_sub σ ρ r -> forall r', eval_sub σ ρ r' -> r = r').
Proof.
  apply eval_mut; intros;
  match goal with
  | H : _ |- _ => inv H
  end;
  repeat match goal with
  | H : forall r', ?P r' -> _ = r', H' : ?P _ |- _ => specialize (H _ H'); subst
  | H1 : eval_fst ?m ?r1, H2 : eval_fst ?m ?r2 |- _ => pose proof (eval_fst_det _ _ _ H1 H2); subst; clear H2
  | H : d_neut _ _ = d_neut _ _ |- _ => inv H
  | H : d_succ _ = d_succ _ |- _ => inv H
  | H : d_refl _ = d_refl _ |- _ => inv H
  | H : d_pair _ _ = d_pair _ _ |- _ => inv H
  end; try reflexivity; try discriminate.
Qed.

Lemma eval_exp_det : forall M ρ r r', eval_exp M ρ r -> eval_exp M ρ r' -> r = r'.
Proof. intros; eapply (proj1 eval_det); eauto. Qed.
Lemma eval_natrec_det : forall A MZ MS m ρ r r', eval_natrec A MZ MS m ρ r -> eval_natrec A MZ MS m ρ r' -> r = r'.
Proof. intros; eapply (proj1 (proj2 eval_det)); eauto. Qed.
Lemma eval_app_det : forall m n r r', eval_app m n r -> eval_app m n r' -> r = r'.
Proof. intros; eapply (proj1 (proj2 (proj2 eval_det))); eauto. Qed.
Lemma eval_snd_det : forall m r r', eval_snd m r -> eval_snd m r' -> r = r'.
Proof. intros; eapply (proj1 (proj2 (proj2 (proj2 eval_det)))); eauto. Qed.
Lemma eval_eqrec_det : forall a B BR m1 m2 n ρ r r', eval_eqrec a B BR m1 m2 n ρ r -> eval_eqrec a B BR m1 m2 n ρ r' -> r = r'.
Proof. intros; eapply (proj1 (proj2 (proj2 (proj2 (proj2 eval_det))))); eauto. Qed.
Lemma eval_sub_det : forall σ ρ r r', eval_sub σ ρ r -> eval_sub σ ρ r' -> r = r'.
Proof. intros; eapply (proj2 (proj2 (proj2 (proj2 (proj2 eval_det))))); eauto. Qed.

Scheme read_nf_mut := Induction for read_nf Sort Prop
with read_ne_mut := Induction for read_ne Sort Prop
with read_typ_mut := Induction for read_typ Sort Prop.
Combined Scheme read_mut from read_nf_mut, read_ne_mut, read_typ_mut.

Ltac det_step :=
  match goal with
  | H1 : eval_exp ?M ?ρ ?r1, H2 : eval_exp ?M ?ρ ?r2 |- _ =>
      let E := fresh in pose proof (eval_exp_det _ _ _ _ H1 H2) as E; subst r2; clear H2
  | H1 : eval_app ?M ?ρ ?r1, H2 : eval_app ?M ?ρ ?r2 |- _ =>
      let E := fresh in pose proof (eval_app_det _ _ _ _ H1 H2) as E; subst r2; clear H2
  | H1 : eval_fst ?M ?r1, H2 : eval_fst ?M ?r2 |- _ =>
      let E := fresh in pose proof (eval_fst_det _ _ _ H1 H2) as E; subst r2; clear H2
  | H1 : eval_snd ?M ?r1, H2 : eval_snd ?M ?r2 |- _ =>
      let E := fresh in pose proof (eval_snd_det _ _ _ H1 H2) as E; subst r2; clear H2
  | H1 : eval_sub ?M ?ρ ?r1, H2 : eval_sub ?M ?ρ ?r2 |- _ =>
      let E := fresh in pose proof (eval_sub_det _ _ _ _ H1 H2) as E; subst r2; clear H2
  | H1 : eval_natrec ?A ?MZ ?MS ?m ?ρ ?r1, H2 : eval_natrec ?A ?MZ ?MS ?m ?ρ ?r2 |- _ =>
      let E := fresh in pose proof (eval_natrec_det _ _ _ _ _ _ _ H1 H2) as E; subst r2; clear H2
  | H1 : eval_eqrec ?a ?B ?BR ?m1 ?m2 ?n ?ρ ?r1, H2 : eval_eqrec ?a ?B ?BR ?m1 ?m2 ?n ?ρ ?r2 |- _ =>
      let E := fresh in pose proof (eval_eqrec_det _ _ _ _ _ _ _ _ _ H1 H2) as E; subst r2; clear H2
  end.

Lemma read_det :
  (forall s m W, read_nf s m W -> forall W', read_nf s m W' -> W = W') /\
  (forall s m W, read_ne s m W -> forall W', read_ne s m W' -> W = W') /\
  (forall s m W, read_typ s m W -> forall W', read_typ s m W' -> W = W').
Proof.
  apply read_mut; intros;
  match goal with
  | H : _ |- _ => inv H
  end;
  repeat (det_step || match goal with
  | H : forall r', ?P r' -> _ = r', H' : ?P _ |- _ => specialize (H _ H'); subst
  end); try reflexivity; try discriminate.
Qed.

Lemma read_nf_det : forall s m W W', read_nf s m W -> read_nf s m W' -> W = W'.
Proof. intros; eapply (proj1 read_det); eauto. Qed.
Lemma read_ne_det : forall s m W W', read_ne s m W -> read_ne s m W' -> W = W'.
Proof. intros; eapply (proj1 (proj2 read_det)); eauto. Qed.
Lemma read_typ_det : forall s m W W', read_typ s m W -> read_typ s m W' -> W = W'.
Proof. intros; eapply (proj2 (proj2 read_det)); eauto. Qed.

(* ===== Per ===== *)

Definition rel := domain -> domain -> Prop.
Definition releq (R R' : rel) := forall x y, R x y <-> R' x y.
Definition PER (R : rel) := (forall x y, R x y -> R y x) /\ (forall x y z, R x y -> R y z -> R x z).

Definition per_bot (m m' : domain_ne) := forall s, exists L, read_ne s m L /\ read_ne s m' L.
Definition per_top (m m' : domain_nf) := forall s, exists W, read_nf s m W /\ read_nf s m' W.
Definition per_top_typ (a a' : domain) := forall s, exists W, read_typ s a W /\ read_typ s a' W.

Inductive per_nat : rel :=
| pn_zero : per_nat d_zero d_zero
| pn_succ : forall m m', per_nat m m' -> per_nat (d_succ m) (d_succ m')
| pn_neut : forall a a' m m', per_bot m m' -> per_nat (d_neut a m) (d_neut a' m').

Inductive per_ne : rel :=
| pne : forall a a' m m', per_bot m m' -> per_ne (d_neut a m) (d_neut a' m').

Inductive per_eq (RA : rel) (m1 m2 : domain) : rel :=
| peq_refl : forall n n', RA m1 n -> RA m2 n -> RA n n' -> per_eq RA m1 m2 (d_refl n) (d_refl n')
| peq_neut : forall a a' m m', per_bot m m' -> per_eq RA m1 m2 (d_neut a m) (d_neut a' m').


Inductive pue (i : nat -> Prop) (ur : nat -> rel) : domain -> domain -> rel -> Prop :=
| pue_univ : forall j R, i j -> releq R (ur j) -> pue i ur (d_univ j) (d_univ j) R
| pue_nat : forall R, releq R per_nat -> pue i ur d_nat d_nat R
| pue_pi : forall a ρ B a' ρ' B' RA (RB : domain -> domain -> rel) R,
    pue i ur a a' RA ->
    (forall c c', RA c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b') ->
    (forall c c' b b', RA c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' -> pue i ur b b' (RB c c')) ->
    releq R (fun f f' => forall c c', RA c c' -> exists r r', eval_app f c r /\ eval_app f' c' r' /\ RB c c' r r') ->
    pue i ur (d_pi a ρ B) (d_pi a' ρ' B') R
| pue_sigma : forall a ρ B a' ρ' B' RA (RB : domain -> domain -> rel) R,
    pue i ur a a' RA ->
    (forall c c', RA c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b') ->
    (forall c c' b b', RA c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' -> pue i ur b b' (RB c c')) ->
    releq R (fun p p' => exists x x' y y', eval_fst p x /\ eval_fst p' x' /\ RA x x' /\ eval_snd p y /\ eval_snd p' y' /\ RB x x' y y') ->
    pue i ur (d_sigma a ρ B) (d_sigma a' ρ' B') R
| pue_eq : forall a m1 m2 a' m1' m2' RA R,
    pue i ur a a' RA -> RA m1 m1' -> RA m2 m2' -> releq R (per_eq RA m1 m2) ->
    pue i ur (d_eq a m1 m2) (d_eq a' m1' m2') R
| pue_neut : forall a b a' b' R, per_bot b b' -> releq R per_ne -> pue i ur (d_neut a b) (d_neut a' b') R.

Fixpoint Urec (i : nat) : nat -> rel :=
  match i with
  | 0 => fun _ _ _ => False
  | S i' => fun j => if Nat.eqb j i' then (fun a b => exists R, pue (fun j => j < i') (Urec i') a b R) else Urec i' j
  end.

Definition PUE i := pue (fun j => j < i) (Urec i).

Lemma Urec_spec : forall i j a b, j < i -> (Urec i j a b <-> exists R, PUE j a b R).
Proof.
  induction i; intros; [lia|].
  simpl. destruct (Nat.eqb j i) eqn:E.
  - apply Nat.eqb_eq in E; subst. reflexivity.
  - apply Nat.eqb_neq in E. apply IHi. lia.
Qed.

Lemma releq_refl : forall R, releq R R.
Proof. firstorder. Qed.
Lemma releq_sym : forall R R', releq R R' -> releq R' R.
Proof. firstorder. Qed.
Lemma releq_trans : forall R R' R'', releq R R' -> releq R' R'' -> releq R R''.
Proof. unfold releq; intros; rewrite H; auto. Qed.

Lemma pue_resp : forall i ur a b R R', pue i ur a b R -> releq R R' -> pue i ur a b R'.
Proof.
  intros. inversion H; subst.
  - econstructor; eauto. eapply releq_trans; eauto using releq_sym.
  - econstructor; eauto. eapply releq_trans; eauto using releq_sym.
  - econstructor; eauto. eapply releq_trans; eauto using releq_sym.
  - eapply pue_sigma; eauto. eapply releq_trans; eauto using releq_sym.
  - econstructor; eauto. eapply releq_trans; eauto using releq_sym.
  - econstructor; eauto. eapply releq_trans; eauto using releq_sym.
Qed.

Lemma per_eq_resp : forall RA RA' m1 m2, releq RA RA' -> releq (per_eq RA m1 m2) (per_eq RA' m1 m2).
Proof.
  intros; split; intro Hx; destruct Hx; constructor; firstorder.
Qed.

Lemma pue_det_gen : forall i ur a b R, pue i ur a b R ->
  forall i' ur' b' R', pue i' ur' a b' R' ->
  (forall j, i j -> i' j -> releq (ur j) (ur' j)) -> releq R R'.
Proof.
  induction 1; intros i' ur' b'' R'' H' Hrec; inversion H'; subst.
  - idtac.
    eapply releq_trans; eauto. eapply releq_trans; [apply Hrec; eauto|]. apply releq_sym; auto.
  - eapply releq_trans; eauto using releq_sym.
  - rename H12 into HR'. rename H8 into Hex'. rename H11 into Hpue'. rename RA0 into RA'. rename RB0 into RB'.
    assert (HA : releq RA RA') by eauto.
    intros f f'. rewrite (H3 f f'), (HR' f f'). split; intros Hf c c' Hc.
    + assert (Hc0 : RA c c') by (apply HA; auto).
      destruct (Hf _ _ Hc0) as (r & r' & ? & ? & ?).
      destruct (H0 _ _ Hc0) as (b0 & b0' & ? & ?).
      destruct (Hex' _ _ Hc) as (b1 & b1' & ? & ?). det_step.
      assert (Hr : releq (RB c c') (RB' c c')) by (eapply H2; eauto).
      exists r, r'; repeat split; auto. apply Hr; auto.
    + assert (Hc0 : RA' c c') by (apply HA; auto).
      destruct (Hf _ _ Hc0) as (r & r' & ? & ? & ?).
      destruct (H0 _ _ Hc) as (b0 & b0' & ? & ?).
      destruct (Hex' _ _ Hc0) as (b1 & b1' & ? & ?). det_step.
      assert (Hr : releq (RB c c') (RB' c c')) by (eapply H2; eauto).
      exists r, r'; repeat split; auto. apply Hr; auto.
  - rename H12 into HR'. rename H8 into Hex'. rename H11 into Hpue'. rename RA0 into RA'. rename RB0 into RB'.
    assert (HA : releq RA RA') by eauto.
    intros p p'. rewrite (H3 p p'), (HR' p p'). split; intros (x & x' & y & y' & ? & ? & Hx & ? & ? & Hy).
    + assert (Hc0 : RA' x x') by (apply HA; auto).
      destruct (H0 _ _ Hx) as (b0 & b0' & ? & ?).
      destruct (Hex' _ _ Hc0) as (b1 & b1' & ? & ?). det_step.
      assert (Hr : releq (RB x x') (RB' x x')) by (eapply H2; eauto).
      exists x, x', y, y'; repeat split; auto. apply Hr; auto.
    + assert (Hc0 : RA x x') by (apply HA; auto).
      destruct (H0 _ _ Hc0) as (b0 & b0' & ? & ?).
      destruct (Hex' _ _ Hx) as (b1 & b1' & ? & ?). det_step.
      assert (Hr : releq (RB x x') (RB' x x')) by (eapply H2; eauto).
      exists x, x', y, y'; repeat split; auto. apply Hr; auto.
  - eapply releq_trans; eauto. eapply releq_trans; [|apply releq_sym; eauto].
    apply per_eq_resp; eauto.
  - eapply releq_trans; eauto using releq_sym.
Qed.

Lemma PUE_det_l : forall i a b R i' b' R', PUE i a b R -> PUE i' a b' R' -> releq R R'.
Proof.
  intros. eapply pue_det_gen; eauto.
  intros. intros x y. rewrite !Urec_spec; auto. reflexivity.
Qed.

Lemma pue_det_same : forall i ur a b R b' R', pue i ur a b R -> pue i ur a b' R' -> releq R R'.
Proof. intros. eapply pue_det_gen; eauto. intros; apply releq_refl. Qed.

Lemma PER_resp : forall R R', releq R R' -> PER R' -> PER R.
Proof. unfold releq, PER; intros R R' H [Hs Ht]; split; intros; rewrite H in *; eauto. Qed.

Lemma per_bot_sym : forall m m', per_bot m m' -> per_bot m' m.
Proof. unfold per_bot; intros; destruct (H s) as (L & ? & ?); eauto. Qed.
Lemma per_bot_trans : forall m m' m'', per_bot m m' -> per_bot m' m'' -> per_bot m m''.
Proof.
  unfold per_bot; intros; destruct (H s) as (L & ? & ?); destruct (H0 s) as (L' & ? & ?).
  pose proof (read_ne_det _ _ _ _ H2 H3); subst; eauto.
Qed.
Lemma per_top_sym : forall m m', per_top m m' -> per_top m' m.
Proof. unfold per_top; intros; destruct (H s) as (L & ? & ?); eauto. Qed.
Lemma per_top_trans : forall m m' m'', per_top m m' -> per_top m' m'' -> per_top m m''.
Proof.
  unfold per_top; intros; destruct (H s) as (L & ? & ?); destruct (H0 s) as (L' & ? & ?).
  pose proof (read_nf_det _ _ _ _ H2 H3); subst; eauto.
Qed.
Lemma per_top_typ_sym : forall m m', per_top_typ m m' -> per_top_typ m' m.
Proof. unfold per_top_typ; intros; destruct (H s) as (L & ? & ?); eauto. Qed.
Lemma per_top_typ_trans : forall m m' m'', per_top_typ m m' -> per_top_typ m' m'' -> per_top_typ m m''.
Proof.
  unfold per_top_typ; intros; destruct (H s) as (L & ? & ?); destruct (H0 s) as (L' & ? & ?).
  pose proof (read_typ_det _ _ _ _ H2 H3); subst; eauto.
Qed.

#[export] Hint Resolve per_bot_sym per_bot_trans per_top_sym per_top_trans per_top_typ_sym per_top_typ_trans : core.

Lemma per_nat_PER : PER per_nat.
Proof.
  split.
  - induction 1; constructor; auto.
  - intros x y z H; revert z; induction H; intros z H'; inversion H'; subst; constructor; eauto.
Qed.

Lemma per_ne_PER : PER per_ne.
Proof.
  split.
  - destruct 1; constructor; auto.
  - intros x y z H H'; destruct H; inversion H'; subst; constructor; eauto.
Qed.

Lemma per_eq_PER : forall RA m1 m2, PER RA -> PER (per_eq RA m1 m2).
Proof.
  intros RA m1 m2 [Hs Ht]; split.
  - destruct 1; constructor; eauto.
  - intros x y z H H'; destruct H; inversion H'; subst; constructor; eauto.
Qed.

Lemma per_eq_resp2 : forall RA m1 m2 m1' m2', PER RA -> RA m1 m1' -> RA m2 m2' ->
  releq (per_eq RA m1 m2) (per_eq RA m1' m2').
Proof.
  intros RA m1 m2 m1' m2' [Hs Ht] H1 H2 x y; split; destruct 1; constructor; eauto.
Qed.


Lemma pue_per_gen : forall i ur, (forall j, i j -> PER (ur j)) ->
  forall a b R, pue i ur a b R ->
  pue i ur b a R /\ PER R /\ (forall c R', pue i ur b c R' -> pue i ur a c R).
Proof.
  intros i ur Hur. induction 1.
  - split; [|split].
    + constructor; auto.
    + eapply PER_resp; eauto.
    + intros c R' H'; inversion H'; subst; constructor; auto.
  - split; [|split].
    + constructor; auto.
    + eapply PER_resp; eauto using per_nat_PER.
    + intros c R' H'; inversion H'; subst; constructor; auto.
  - rename H3 into HR. destruct IHpue as (HsA & [HsymA HtrA] & HtA).
    assert (Hcod : forall c c', RA c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b' /\ pue i ur b b' (RB c c')).
    { intros. destruct (H0 _ _ H3) as (b & b' & ? & ?). exists b, b'; eauto. }
    assert (HpB : forall c c', RA c c' -> PER (RB c c')).
    { intros. destruct (H0 _ _ H3) as (b & b' & ? & ?). eapply H2; eauto. }
    assert (Hl : forall c c' c'', RA c c' -> RA c c'' -> releq (RB c c') (RB c c'')).
    { intros. destruct (Hcod _ _ H3) as (?&?&?&?&?). destruct (Hcod _ _ H4) as (?&?&?&?&?). det_step. eapply pue_det_same; eauto. }
    assert (Hsw : forall c c', RA c c' -> releq (RB c c') (RB c' c)).
    { intros c c' Hc. assert (Hcc : RA c c) by eauto. assert (Hc'c : RA c' c) by eauto.
      eapply releq_trans; [apply Hl with (c'':=c); auto|].
      destruct (Hcod _ _ Hcc) as (b1 & b1' & ? & ? & ?).
      destruct (Hcod _ _ Hc'c) as (b2 & b2' & ? & ? & ?). det_step.
      destruct (H2 c c b1 b1' Hcc) as [Hs1 _]; auto.
      destruct (H2 c' c b2 b1' Hc'c) as [Hs2 _]; auto.
      eapply pue_det_same; [exact Hs1 | exact Hs2]. }
    split; [|split].
    + eapply pue_pi with (RB := fun c c' => RB c' c); [exact HsA | | | ].
      * intros c c' Hc. destruct (H0 c' c (HsymA _ _ Hc)) as (b & b' & ? & ?). eauto.
      * intros c c' b b' Hc E1 E2. eapply (H2 c' c b' b (HsymA _ _ Hc) E2 E1).
      * intros f f'. rewrite (HR f f'). split; intros Hf c c' Hc; destruct (Hf c c' Hc) as (r & r' & ? & ? & Hr);
          exists r, r'; repeat split; auto; apply (Hsw _ _ Hc); auto.
    + split.
      * intros f f' Hf. apply (HR f' f). rewrite (HR f f') in Hf. intros c c' Hc.
        destruct (Hf c' c (HsymA _ _ Hc)) as (r & r' & ? & ? & Hr). exists r', r. repeat split; auto.
        apply (Hsw _ _ Hc). apply (HpB _ _ (HsymA _ _ Hc)). auto.
      * intros f g h Hfg Hgh. rewrite (HR f g) in Hfg; rewrite (HR g h) in Hgh; rewrite (HR f h). intros c c' Hc.
        assert (Hcc : RA c' c') by eauto.
        destruct (Hfg c c' Hc) as (r1 & r2 & ? & ? & Hr12).
        destruct (Hgh c' c' Hcc) as (r2' & r3 & ? & ? & Hr23). det_step.
        exists r1, r3. repeat split; auto.
        apply (HpB _ _ Hc) with r2; auto.
        apply (Hsw _ _ Hc). apply (Hl c' c' c); auto.
    + intros t R' Hpue2. inversion Hpue2; subst.
      rename H7 into Hex'. rename H10 into Hpue'. rename RA0 into RA'. rename RB0 into RB'.
      assert (HAA : releq RA RA') by (eapply pue_det_same; eauto).
      eapply pue_pi with (RA := RA) (RB := RB); eauto.
      * intros c c'' Hc. destruct (H0 c c'' Hc) as (b & _ & ? & _).
        assert (Hc'' : RA' c'' c'') by (apply HAA; eauto).
        destruct (Hex' c'' c'' Hc'') as (_ & b'' & _ & ?). eauto.
      * intros c c'' b b'' Hc E1 E2. destruct (H0 c c'' Hc) as (b1 & b1' & ? & ?). det_step.
        assert (Hc'' : RA' c'' c'') by (apply HAA; eauto).
        eapply (H2 c c'' b b1' Hc); eauto.
  - rename H3 into HR. destruct IHpue as (HsA & [HsymA HtrA] & HtA).
    assert (Hcod : forall c c', RA c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b' /\ pue i ur b b' (RB c c')).
    { intros. destruct (H0 _ _ H3) as (b & b' & ? & ?). exists b, b'; eauto. }
    assert (HpB : forall c c', RA c c' -> PER (RB c c')).
    { intros. destruct (H0 _ _ H3) as (b & b' & ? & ?). eapply H2; eauto. }
    assert (Hl : forall c c' c'', RA c c' -> RA c c'' -> releq (RB c c') (RB c c'')).
    { intros. destruct (Hcod _ _ H3) as (?&?&?&?&?). destruct (Hcod _ _ H4) as (?&?&?&?&?). det_step. eapply pue_det_same; eauto. }
    assert (Hsw : forall c c', RA c c' -> releq (RB c c') (RB c' c)).
    { intros c c' Hc. assert (Hcc : RA c c) by eauto. assert (Hc'c : RA c' c) by eauto.
      eapply releq_trans; [apply Hl with (c'':=c); auto|].
      destruct (Hcod _ _ Hcc) as (b1 & b1' & ? & ? & ?).
      destruct (Hcod _ _ Hc'c) as (b2 & b2' & ? & ? & ?). det_step.
      destruct (H2 c c b1 b1' Hcc) as [Hs1 _]; auto.
      destruct (H2 c' c b2 b1' Hc'c) as [Hs2 _]; auto.
      eapply pue_det_same; [exact Hs1 | exact Hs2]. }
    split; [|split].
    + eapply pue_sigma with (RB := fun c c' => RB c' c); [exact HsA | | | ].
      * intros c c' Hc. destruct (H0 c' c (HsymA _ _ Hc)) as (b & b' & ? & ?). eauto.
      * intros c c' b b' Hc E1 E2. eapply (H2 c' c b' b (HsymA _ _ Hc) E2 E1).
      * intros p p'. rewrite (HR p p'). split; intros (x & x' & y & y' & ? & ? & Hx & ? & ? & Hy);
          exists x, x', y, y'; repeat split; auto; apply (Hsw _ _ Hx); auto.
    + split.
      * intros p p' Hp. apply (HR p' p). rewrite (HR p p') in Hp. destruct Hp as (x & x' & y & y' & ? & ? & Hx & ? & ? & Hy).
        exists x', x, y', y. repeat split; auto.
        apply (Hsw _ _ (HsymA _ _ Hx)). apply (HpB _ _ Hx). auto.
      * intros p p1 p2 Hp1 Hp2. rewrite (HR p p1) in Hp1; rewrite (HR p1 p2) in Hp2; rewrite (HR p p2).
        destruct Hp1 as (x & x1 & y & y1 & ? & ? & Hx & ? & ? & Hy).
        destruct Hp2 as (x1' & x2 & y1' & y2 & ? & ? & Hx' & ? & ? & Hy'). det_step. det_step.
        exists x, x2, y, y2. repeat split; eauto.
        apply (Hl x x1 x2); eauto.
        apply (HpB _ _ Hx) with y1; auto.
        apply (Hsw _ _ Hx). apply (Hl x1 x2 x); eauto.
    + intros t R' Hpue2. inversion Hpue2; subst.
      rename H7 into Hex'. rename H10 into Hpue'. rename RA0 into RA'. rename RB0 into RB'.
      assert (HAA : releq RA RA') by (eapply pue_det_same; eauto).
      eapply pue_sigma with (RA := RA) (RB := RB); eauto.
      * intros c c'' Hc. destruct (H0 c c'' Hc) as (b & _ & ? & _).
        assert (Hc'' : RA' c'' c'') by (apply HAA; eauto).
        destruct (Hex' c'' c'' Hc'') as (_ & b'' & _ & ?). eauto.
      * intros c c'' b b'' Hc E1 E2. destruct (H0 c c'' Hc) as (b1 & b1' & ? & ?). det_step.
        assert (Hc'' : RA' c'' c'') by (apply HAA; eauto).
        eapply (H2 c c'' b b1' Hc); eauto.
  - destruct IHpue as (HsA & HpA & HtA). pose proof HpA as [HsymA HtrA].
    split; [|split].
    + econstructor; eauto. eapply releq_trans; eauto. apply per_eq_resp2; eauto.
    + eapply PER_resp; eauto using per_eq_PER.
    + intros t R' Hpue2. inversion Hpue2; subst.
      assert (HAA : releq RA RA0) by (eapply pue_det_same; eauto).
      econstructor; eauto.
      * apply HtrA with m1'; auto. apply HAA; auto.
      * apply HtrA with m2'; auto. apply HAA; auto.
  - split; [|split].
    + constructor; auto.
    + eapply PER_resp; eauto using per_ne_PER.
    + intros t R' H'; inversion H'; subst; constructor; eauto.
Qed.

Lemma PUE_props : forall i a b R, PUE i a b R ->
  PUE i b a R /\ PER R /\ (forall c R', PUE i b c R' -> PUE i a c R).
Proof.
  induction i as [i IH] using (well_founded_induction Wf_nat.lt_wf).
  intros. apply pue_per_gen; auto.
  intros j Hj. split.
  - intros x y Hxy. apply Urec_spec in Hxy; auto. apply Urec_spec; auto.
    destruct Hxy as (R' & HR'). exists R'. apply (IH j Hj) in HR'. tauto.
  - intros x y z Hxy Hyz. apply Urec_spec in Hxy, Hyz; auto. apply Urec_spec; auto.
    destruct Hxy as (R' & HR'). destruct Hyz as (R'' & HR''). exists R'.
    apply (IH j Hj) in HR'. destruct HR' as (_ & _ & Ht). eauto.
Qed.

Lemma pue_cumu_gen : forall i ur a b R, pue i ur a b R ->
  forall i' ur', (forall j, i j -> i' j /\ releq (ur j) (ur' j)) -> pue i' ur' a b R.
Proof.
  induction 1; intros i' ur' Hj.
  - destruct (Hj j H). constructor; auto. eapply releq_trans; eauto.
  - constructor; auto.
  - eapply pue_pi; eauto.
  - eapply pue_sigma; eauto.
  - econstructor; eauto.
  - constructor; auto.
Qed.

Lemma PUE_cumu : forall i a b R i', PUE i a b R -> i <= i' -> PUE i' a b R.
Proof.
  intros. eapply pue_cumu_gen; eauto.
  intros j Hj. cbv beta in *. split; [lia|]. intros x y. rewrite !Urec_spec by lia. reflexivity.
Qed.


Lemma per_nat_top : forall x y, per_nat x y -> per_top (d_dom d_nat x) (d_dom d_nat y).
Proof.
  induction 1; intros s.
  - exists nf_zero; split; constructor.
  - destruct (IHper_nat s) as (W & ? & ?). exists (nf_succ W); split; constructor; auto.
  - destruct (H s) as (L & ? & ?). exists (nf_neut L); split; constructor; auto.
Qed.

Lemma per_bot_var : forall s, per_bot (d_var s) (d_var s).
Proof. intros s s'. eexists; split; constructor. Qed.

Lemma pue_real_gen : forall i ur,
  (forall j, i j -> forall a b, ur j a b -> per_top_typ a b) ->
  (forall j, i j -> forall m m', per_bot m m' -> ur j (d_neut (d_univ j) m) (d_neut (d_univ j) m')) ->
  forall a b R, pue i ur a b R ->
  per_top_typ a b /\ (forall m m', per_bot m m' -> R (d_neut a m) (d_neut b m')) /\
  (forall x y, R x y -> per_top (d_dom a x) (d_dom b y)).
Proof.
  intros i ur Hur_top Hur_bot. induction 1.
  - split; [|split].
    + intros s; exists (nf_typ j); split; constructor.
    + intros; apply H0; auto.
    + intros x y Hxy s. apply H0 in Hxy. destruct (Hur_top j H x y Hxy s) as (W & ? & ?).
      exists W; split; constructor; auto.
  - split; [|split].
    + intros s; exists nf_nat; split; constructor.
    + intros; apply H; constructor; auto.
    + intros; apply per_nat_top; apply H; auto.
  - rename H3 into HR. destruct IHpue as (ptA & reflA & reifyA).
    assert (Hvar : forall s, RA (d_neut a (d_var s)) (d_neut a' (d_var s))) by (intros; apply reflA; apply per_bot_var).
    split; [|split].
    + intros s. destruct (ptA s) as (A & ? & ?).
      destruct (H0 _ _ (Hvar s)) as (b & b' & Eb & Eb').
      destruct (H2 _ _ _ _ (Hvar s) Eb Eb') as (ptB & _ & _).
      destruct (ptB (S s)) as (B0 & ? & ?).
      exists (nf_pi A B0); split; econstructor; eauto.
    + intros m m' Hm. apply HR. intros c c' Hc.
      destruct (H0 _ _ Hc) as (b & b' & ? & ?).
      destruct (H2 _ _ _ _ Hc H3 H4) as (_ & reflB & _).
      eexists; eexists; split; [econstructor; eauto|split; [econstructor; eauto|]].
      apply reflB. intros s. destruct (Hm s) as (L & ? & ?). destruct (reifyA _ _ Hc s) as (N & ? & ?).
      exists (ne_app L N); split; constructor; auto.
    + intros f f' Hf s. rewrite (HR f f') in Hf. destruct (ptA s) as (A & ? & ?).
      destruct (Hf _ _ (Hvar s)) as (r & r' & ? & ? & Hr).
      destruct (H0 _ _ (Hvar s)) as (b & b' & Eb & Eb').
      destruct (H2 _ _ _ _ (Hvar s) Eb Eb') as (_ & _ & reifyB).
      destruct (reifyB _ _ Hr (S s)) as (W & ? & ?).
      exists (nf_fn A W); split; econstructor; eauto.
  - rename H3 into HR. destruct IHpue as (ptA & reflA & reifyA).
    assert (Hvar : forall s, RA (d_neut a (d_var s)) (d_neut a' (d_var s))) by (intros; apply reflA; apply per_bot_var).
    split; [|split].
    + intros s. destruct (ptA s) as (A & ? & ?).
      destruct (H0 _ _ (Hvar s)) as (b & b' & Eb & Eb').
      destruct (H2 _ _ _ _ (Hvar s) Eb Eb') as (ptB & _ & _).
      destruct (ptB (S s)) as (B0 & ? & ?).
      exists (nf_sigma A B0); split; econstructor; eauto.
    + intros m m' Hm. apply HR.
      assert (Hx : RA (d_neut a (d_fst m)) (d_neut a' (d_fst m'))).
      { apply reflA. intros s. destruct (Hm s) as (L & ? & ?). exists (ne_fst L); split; constructor; auto. }
      destruct (H0 _ _ Hx) as (b & b' & ? & ?).
      destruct (H2 _ _ _ _ Hx H3 H4) as (_ & reflB & _).
      do 4 eexists; repeat split; [econstructor|econstructor|exact Hx|econstructor; eauto|econstructor; eauto|].
      apply reflB. intros s. destruct (Hm s) as (L & ? & ?). exists (ne_snd L); split; constructor; auto.
    + intros p p' Hp s. rewrite (HR p p') in Hp. destruct Hp as (x & x' & y & y' & ? & ? & Hx & ? & ? & Hy).
      destruct (ptA s) as (A & ? & ?).
      destruct (H0 _ _ (Hvar s)) as (b & b' & Eb & Eb').
      destruct (H2 _ _ _ _ (Hvar s) Eb Eb') as (ptB & _ & _).
      destruct (ptB (S s)) as (B0 & ? & ?).
      destruct (H0 _ _ Hx) as (bx & bx' & Ebx & Ebx').
      destruct (H2 _ _ _ _ Hx Ebx Ebx') as (_ & _ & reifyB).
      destruct (reifyB _ _ Hy s) as (N & ? & ?).
      destruct (reifyA _ _ Hx s) as (M & ? & ?).
      exists (nf_pair M A N B0); split; econstructor; eauto.
  - destruct IHpue as (ptA & reflA & reifyA).
    split; [|split].
    + intros s. destruct (ptA s) as (A & ? & ?).
      destruct (reifyA _ _ H0 s) as (M1 & ? & ?). destruct (reifyA _ _ H1 s) as (M2 & ? & ?).
      exists (nf_eq A M1 M2); split; econstructor; eauto.
    + intros; apply H2; constructor; auto.
    + intros x y Hxy s. apply H2 in Hxy. destruct Hxy.
      * destruct (ptA s) as (A & ? & ?). destruct (reifyA _ _ H5 s) as (M & ? & ?).
        exists (nf_refl A M); split; econstructor; eauto.
      * destruct (H3 s) as (L & ? & ?). exists (nf_neut L); split; econstructor; eauto.
  - split; [|split].
    + intros s. destruct (H s) as (L & ? & ?). exists (nf_neut L); split; constructor; auto.
    + intros; apply H0; constructor; auto.
    + intros x y Hxy s. apply H0 in Hxy. destruct Hxy. destruct (H1 s) as (L & ? & ?).
      exists (nf_neut L); split; constructor; auto.
Qed.

Lemma PUE_real : forall i a b R, PUE i a b R ->
  per_top_typ a b /\ (forall m m', per_bot m m' -> R (d_neut a m) (d_neut b m')) /\
  (forall x y, R x y -> per_top (d_dom a x) (d_dom b y)).
Proof.
  induction i as [i IH] using (well_founded_induction Wf_nat.lt_wf).
  intros. eapply pue_real_gen; eauto.
  - intros j Hj x y Hxy. apply Urec_spec in Hxy; auto. destruct Hxy as (R' & HR').
    apply (IH j Hj) in HR'. tauto.
  - intros j Hj m m' Hm. apply Urec_spec; auto. exists per_ne. constructor; auto. apply releq_refl.
Qed.

(* the omega level: types of any finite universe level *)
Definition Uw (j : nat) : rel := fun a b => exists R, PUE j a b R.
Definition PUEw := pue (fun _ => True) Uw.

Lemma PUEw_props : forall a b R, PUEw a b R ->
  PUEw b a R /\ PER R /\ (forall c R', PUEw b c R' -> PUEw a c R).
Proof.
  intros. apply pue_per_gen; auto.
  intros j _. split.
  - intros x y (R' & HR'). exists R'. apply PUE_props in HR'. tauto.
  - intros x y z (R' & HR') (R'' & HR''). exists R'. apply PUE_props in HR'. destruct HR' as (_ & _ & Ht). eauto.
Qed.

Lemma PUEw_det : forall a b R b' R', PUEw a b R -> PUEw a b' R' -> releq R R'.
Proof. intros. eapply pue_det_gen; eauto. intros; apply releq_refl. Qed.

Lemma PUE_w : forall i a b R, PUE i a b R -> PUEw a b R.
Proof.
  intros. eapply pue_cumu_gen; eauto. intros j Hj. cbv beta in *. split; auto.
  intros x y. unfold Uw. rewrite Urec_spec by lia. reflexivity.
Qed.

Lemma PUEw_real : forall a b R, PUEw a b R ->
  per_top_typ a b /\ (forall m m', per_bot m m' -> R (d_neut a m) (d_neut b m')) /\
  (forall x y, R x y -> per_top (d_dom a x) (d_dom b y)).
Proof.
  intros. eapply pue_real_gen; eauto.
  - intros j _ x y (R' & HR'). apply PUE_real in HR'. tauto.
  - intros j _ m m' Hm. exists per_ne. constructor; auto. apply releq_refl.
Qed.

(* ===== El ===== *)


Lemma pue_pi_inv : forall i ur a ρ B t R, pue i ur (d_pi a ρ B) t R ->
  exists a' ρ' B' RA RB, t = d_pi a' ρ' B' /\ pue i ur a a' RA /\
    (forall c c', RA c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b') /\
    (forall c c' b b', RA c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' -> pue i ur b b' (RB c c')) /\
    releq R (fun f f' => forall c c', RA c c' -> exists r r', eval_app f c r /\ eval_app f' c' r' /\ RB c c' r r').
Proof. intros. inversion H; subst. do 5 eexists; repeat match goal with |- _ /\ _ => split end; eauto. Qed.

Lemma pue_sigma_inv : forall i ur a ρ B t R, pue i ur (d_sigma a ρ B) t R ->
  exists a' ρ' B' RA RB, t = d_sigma a' ρ' B' /\ pue i ur a a' RA /\
    (forall c c', RA c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b') /\
    (forall c c' b b', RA c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' -> pue i ur b b' (RB c c')) /\
    releq R (fun p p' => exists x x' y y', eval_fst p x /\ eval_fst p' x' /\ RA x x' /\ eval_snd p y /\ eval_snd p' y' /\ RB x x' y y').
Proof. intros. inversion H; subst. do 5 eexists; repeat match goal with |- _ /\ _ => split end; eauto. Qed.

Lemma pue_eq_inv : forall i ur a m1 m2 t R, pue i ur (d_eq a m1 m2) t R ->
  exists a' m1' m2' RA, t = d_eq a' m1' m2' /\ pue i ur a a' RA /\ RA m1 m1' /\ RA m2 m2' /\ releq R (per_eq RA m1 m2).
Proof. intros. inversion H; subst. do 4 eexists; repeat match goal with |- _ /\ _ => split end; eauto. Qed.

Lemma pue_univ_inv : forall i ur j t R, pue i ur (d_univ j) t R -> t = d_univ j /\ i j /\ releq R (ur j).
Proof. intros. inversion H; subst. repeat match goal with |- _ /\ _ => split end; eauto. Qed.

Lemma pue_nat_inv : forall i ur t R, pue i ur d_nat t R -> t = d_nat /\ releq R per_nat.
Proof. intros. inversion H; subst. repeat match goal with |- _ /\ _ => split end; eauto. Qed.

Lemma pue_neut_inv : forall i ur a m t R, pue i ur (d_neut a m) t R -> exists a' m', t = d_neut a' m' /\ per_bot m m' /\ releq R per_ne.
Proof. intros. inversion H; subst. do 2 eexists; repeat match goal with |- _ /\ _ => split end; eauto. Qed.
Definition TyL i a b := exists R, PUE i a b R.
Definition TyEq a b := exists R, PUEw a b R.
Definition El a : rel := fun x y => exists b R, PUEw a b R /\ R x y.

Lemma PUE_sym : forall i a b R, PUE i a b R -> PUE i b a R.
Proof. intros; apply PUE_props; auto. Qed.
Lemma PUE_trans : forall i a b c R R', PUE i a b R -> PUE i b c R' -> PUE i a c R.
Proof. intros; eapply PUE_props; eauto. Qed.
Lemma PUEw_sym : forall a b R, PUEw a b R -> PUEw b a R.
Proof. intros; apply PUEw_props; auto. Qed.
Lemma PUEw_PER : forall a b R, PUEw a b R -> PER R.
Proof. intros; apply PUEw_props in H; tauto. Qed.
Lemma PUEw_trans : forall a b c R R', PUEw a b R -> PUEw b c R' -> PUEw a c R.
Proof. intros; eapply PUEw_props; eauto. Qed.

Lemma PUEw_El : forall a b R, PUEw a b R -> releq (El a) R.
Proof.
  intros a b R H x y; split.
  - intros (b' & R' & H' & Hr). eapply PUEw_det; eauto.
  - intros Hr. exists b, R; auto.
Qed.
Lemma PUE_El : forall i a b R, PUE i a b R -> releq (El a) R.
Proof. intros. apply PUE_w in H. eapply PUEw_El; eauto. Qed.
Lemma PUE_El_r : forall i a b R, PUE i a b R -> releq (El b) R.
Proof. intros. apply PUE_sym in H. eapply PUE_El; eauto. Qed.
Lemma PUEw_El_r : forall a b R, PUEw a b R -> releq (El b) R.
Proof. intros. apply PUEw_sym in H. eapply PUEw_El; eauto. Qed.

Lemma TyL_sym : forall i a b, TyL i a b -> TyL i b a.
Proof. intros i a b (R & H); exists R; apply PUE_sym; auto. Qed.
Lemma TyL_trans : forall i a b c, TyL i a b -> TyL i b c -> TyL i a c.
Proof. intros i a b c (R & H) (R' & H'); exists R; eapply PUE_trans; eauto. Qed.
Lemma TyL_cumu : forall i j a b, TyL i a b -> i <= j -> TyL j a b.
Proof. intros i j a b (R & H) Hle; exists R; eapply PUE_cumu; eauto. Qed.
Lemma TyL_TyEq : forall i a b, TyL i a b -> TyEq a b.
Proof. intros i a b (R & H); exists R; eapply PUE_w; eauto. Qed.
Lemma TyEq_sym : forall a b, TyEq a b -> TyEq b a.
Proof. intros a b (R & H); exists R; apply PUEw_sym; auto. Qed.
Lemma TyEq_trans : forall a b c, TyEq a b -> TyEq b c -> TyEq a c.
Proof. intros a b c (R & H) (R' & H'); exists R; eapply PUEw_trans; eauto. Qed.
Lemma TyEq_refl_l : forall a b, TyEq a b -> TyEq a a.
Proof. eauto using TyEq_trans, TyEq_sym. Qed.
Lemma TyEq_refl_r : forall a b, TyEq a b -> TyEq b b.
Proof. eauto using TyEq_trans, TyEq_sym. Qed.

Lemma El_sym : forall a x y, El a x y -> El a y x.
Proof.
  intros a x y (b & R & H & Hr). exists b, R; split; auto.
  apply PUEw_PER in H. apply H; auto.
Qed.
Lemma El_trans : forall a x y z, El a x y -> El a y z -> El a x z.
Proof.
  intros a x y z (b & R & H & Hr) Hyz. apply (PUEw_El _ _ _ H) in Hyz.
  exists b, R; split; auto. apply PUEw_PER in H. eapply H; eauto.
Qed.
Lemma El_refl_l : forall a x y, El a x y -> El a x x.
Proof. eauto using El_trans, El_sym. Qed.
Lemma El_refl_r : forall a x y, El a x y -> El a y y.
Proof. eauto using El_trans, El_sym. Qed.

Lemma TyEq_El : forall a b x y, TyEq a b -> El a x y -> El b x y.
Proof.
  intros a b x y (R & H) Hxy. apply (PUEw_El _ _ _ H) in Hxy.
  apply (PUEw_El_r _ _ _ H); auto.
Qed.

Lemma TyEq_El_iff : forall a b x y, TyEq a b -> (El a x y <-> El b x y).
Proof. split; apply TyEq_El; auto using TyEq_sym. Qed.

(* Realizability *)
Lemma TyEq_top : forall a b, TyEq a b -> per_top_typ a b.
Proof. intros a b (R & H). apply PUEw_real in H. tauto. Qed.
Lemma TyEq_bot : forall a b m m', TyEq a b -> per_bot m m' -> El a (d_neut a m) (d_neut b m').
Proof.
  intros a b m m' (R & H) Hm. apply (PUEw_El _ _ _ H). apply PUEw_real in H. destruct H as (_ & H & _). auto.
Qed.
Lemma TyEq_El_top : forall a b x y, TyEq a b -> El a x y -> per_top (d_dom a x) (d_dom b y).
Proof.
  intros a b x y (R & H) Hxy. apply (PUEw_El _ _ _ H) in Hxy. apply PUEw_real in H. destruct H as (_ & _ & H). auto.
Qed.

(* Universes *)
Lemma TyL_univ : forall i j, j < i -> TyL i (d_univ j) (d_univ j).
Proof.
  intros. exists (fun a b => TyL j a b). constructor; auto.
  intros x y. unfold TyL. rewrite Urec_spec; auto. reflexivity.
Qed.

Lemma El_univ : forall j x y, El (d_univ j) x y <-> TyL j x y.
Proof.
  intros. destruct (TyL_univ (S j) j ltac:(lia)) as (R & H).
  rewrite (PUE_El _ _ _ _ H x y). inversion H; subst.
  match goal with Hr : releq R _ |- _ => rewrite (Hr x y) end. rewrite Urec_spec; auto. reflexivity.
Qed.

(* Nat *)
Lemma TyL_nat : forall i, TyL i d_nat d_nat.
Proof. intros; exists per_nat; constructor; apply releq_refl. Qed.

Lemma El_nat : forall x y, El d_nat x y <-> per_nat x y.
Proof.
  intros. destruct (TyL_nat 0) as (R & H). rewrite (PUE_El _ _ _ _ H x y). apply pue_nat_inv in H. destruct H as (_ & HR). apply HR.
Qed.

(* Neutral types *)
Lemma TyL_neut : forall i a a' m m', per_bot m m' -> TyL i (d_neut a m) (d_neut a' m').
Proof. intros; exists per_ne; constructor; auto; apply releq_refl. Qed.

Lemma El_neut : forall a m t x y, TyEq (d_neut a m) t -> (El (d_neut a m) x y <-> per_ne x y).
Proof.
  intros a m t x y (R & H). rewrite (PUEw_El _ _ _ H x y). apply pue_neut_inv in H. destruct H as (? & ? & _ & _ & HR). apply HR.
Qed.

(* Pi *)
Lemma TyL_pi : forall i a ρ B a' ρ' B', TyL i a a' ->
  (forall c c', El a c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b' /\ TyL i b b') ->
  TyL i (d_pi a ρ B) (d_pi a' ρ' B').
Proof.
  intros i a ρ B a' ρ' B' (RA & HA) HB.
  exists (fun f f' => forall c c', RA c c' -> exists r r', eval_app f c r /\ eval_app f' c' r' /\
     (fun x y => exists b, eval_exp B (extend_env ρ c) b /\ El b x y) r r').
  eapply pue_pi with (RB := fun c c' x y => exists b, eval_exp B (extend_env ρ c) b /\ El b x y); eauto.
  - intros c c' Hc. apply (PUE_El _ _ _ _ HA) in Hc. destruct (HB _ _ Hc) as (b & b' & ? & ? & _); eauto.
  - intros c c' b b' Hc Eb Eb'. apply (PUE_El _ _ _ _ HA) in Hc. destruct (HB _ _ Hc) as (b0 & b0' & ? & ? & (R0 & H0)).
    repeat det_step. eapply pue_resp; eauto.
    intros x y. split; [intros Hxy | intros (b1 & Eb1 & Hxy)].
    + exists b; split; auto. apply (PUE_El _ _ _ _ H0); auto.
    + det_step. apply (PUE_El _ _ _ _ H0); auto.
  - apply releq_refl.
Qed.

Lemma TyL_pi_inv : forall i a ρ B t, TyL i (d_pi a ρ B) t -> exists a' ρ' B', t = d_pi a' ρ' B' /\ TyL i a a' /\
  (forall c c', El a c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b' /\ TyL i b b').
Proof.
  intros i a ρ B t (R & H). apply pue_pi_inv in H. destruct H as (a' & ρ' & B' & RA & RB & -> & HA & Hex & Hcod & HR).
  exists a', ρ', B'; split; [reflexivity|split; [eexists; eauto|]].
  intros c c' Hc. apply (PUE_El _ _ _ _ HA) in Hc. destruct (Hex _ _ Hc) as (b & b' & Eb & Eb'). exists b, b'; repeat split; auto.
  eexists; apply (Hcod _ _ _ _ Hc Eb Eb').
Qed.

Lemma El_pi : forall a ρ B t f f', TyEq (d_pi a ρ B) t ->
  (El (d_pi a ρ B) f f' <-> forall c c', El a c c' -> exists b r r', eval_exp B (extend_env ρ c) b /\ eval_app f c r /\ eval_app f' c' r' /\ El b r r').
Proof.
  intros a ρ B t f f' (R & H). rewrite (PUEw_El _ _ _ H f f').
  apply pue_pi_inv in H. destruct H as (a' & ρ' & B' & RA & RB & -> & HA & Hex & Hcod & HR).
  rewrite (HR f f'). split; intros Hf c c' Hc.
  - apply (PUEw_El _ _ _ HA) in Hc. destruct (Hf _ _ Hc) as (r & r' & ? & ? & Hr).
    destruct (Hex _ _ Hc) as (b & b' & Eb & Eb'). exists b, r, r'; repeat split; auto.
    apply (PUEw_El _ _ _ (Hcod _ _ _ _ Hc Eb Eb')); auto.
  - pose proof Hc as Hc'. apply (PUEw_El _ _ _ HA) in Hc. destruct (Hf _ _ Hc) as (b & r & r' & Eb0 & ? & ? & Hr).
    destruct (Hex _ _ Hc') as (b0 & b' & Eb & Eb'). assert (b0 = b) by (eapply eval_exp_det; eauto); subst b0. exists r, r'; repeat split; auto.
    apply (PUEw_El _ _ _ (Hcod _ _ _ _ Hc' Eb Eb')); auto.
Qed.

(* Sigma *)
Lemma TyL_sigma : forall i a ρ B a' ρ' B', TyL i a a' ->
  (forall c c', El a c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b' /\ TyL i b b') ->
  TyL i (d_sigma a ρ B) (d_sigma a' ρ' B').
Proof.
  intros i a ρ B a' ρ' B' (RA & HA) HB.
  eexists.
  eapply pue_sigma with (RB := fun c c' x y => exists b, eval_exp B (extend_env ρ c) b /\ El b x y); eauto.
  - intros c c' Hc. apply (PUE_El _ _ _ _ HA) in Hc. destruct (HB _ _ Hc) as (b & b' & ? & ? & _); eauto.
  - intros c c' b b' Hc Eb Eb'. apply (PUE_El _ _ _ _ HA) in Hc. destruct (HB _ _ Hc) as (b0 & b0' & ? & ? & (R0 & H0)).
    repeat det_step. eapply pue_resp; eauto.
    intros x y. split; [intros Hxy | intros (b1 & Eb1 & Hxy)].
    + exists b; split; auto. apply (PUE_El _ _ _ _ H0); auto.
    + det_step. apply (PUE_El _ _ _ _ H0); auto.
  - apply releq_refl.
Qed.

Lemma TyL_sigma_inv : forall i a ρ B t, TyL i (d_sigma a ρ B) t -> exists a' ρ' B', t = d_sigma a' ρ' B' /\ TyL i a a' /\
  (forall c c', El a c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b' /\ TyL i b b').
Proof.
  intros i a ρ B t (R & H). apply pue_sigma_inv in H. destruct H as (a' & ρ' & B' & RA & RB & -> & HA & Hex & Hcod & HR).
  exists a', ρ', B'; split; [reflexivity|split; [eexists; eauto|]].
  intros c c' Hc. apply (PUE_El _ _ _ _ HA) in Hc. destruct (Hex _ _ Hc) as (b & b' & Eb & Eb'). exists b, b'; repeat split; auto.
  eexists; apply (Hcod _ _ _ _ Hc Eb Eb').
Qed.

Lemma El_sigma : forall a ρ B t p p', TyEq (d_sigma a ρ B) t ->
  (El (d_sigma a ρ B) p p' <-> exists x x' y y' b, eval_fst p x /\ eval_fst p' x' /\ El a x x' /\
     eval_snd p y /\ eval_snd p' y' /\ eval_exp B (extend_env ρ x) b /\ El b y y').
Proof.
  intros a ρ B t p p' (R & H). rewrite (PUEw_El _ _ _ H p p').
  apply pue_sigma_inv in H. destruct H as (a' & ρ' & B' & RA & RB & -> & HA & Hex & Hcod & HR).
  rewrite (HR p p'). split.
  - intros (x & x' & y & y' & ? & ? & Hx & ? & ? & Hy).
    destruct (Hex _ _ Hx) as (b & b' & Eb & Eb').
    exists x, x', y, y', b; repeat split; auto.
    + apply (PUEw_El _ _ _ HA); auto.
    + apply (PUEw_El _ _ _ (Hcod _ _ _ _ Hx Eb Eb')); auto.
  - intros (x & x' & y & y' & b & ? & ? & Hx & ? & ? & Eb0 & Hy).
    apply (PUEw_El _ _ _ HA) in Hx.
    destruct (Hex _ _ Hx) as (b0 & b' & Eb & Eb'). assert (b0 = b) by (eapply eval_exp_det; eauto); subst b0.
    exists x, x', y, y'; repeat split; auto.
    apply (PUEw_El _ _ _ (Hcod _ _ _ _ Hx Eb Eb')); auto.
Qed.

(* Eq *)
Lemma TyL_eq : forall i a a' m1 m1' m2 m2', TyL i a a' -> El a m1 m1' -> El a m2 m2' ->
  TyL i (d_eq a m1 m2) (d_eq a' m1' m2').
Proof.
  intros i a a' m1 m1' m2 m2' (RA & HA) H1 H2.
  exists (per_eq RA m1 m2). econstructor; eauto.
  - apply (PUE_El _ _ _ _ HA); auto.
  - apply (PUE_El _ _ _ _ HA); auto.
  - apply releq_refl.
Qed.

Lemma TyL_eq_inv : forall i a m1 m2 t, TyL i (d_eq a m1 m2) t -> exists a' m1' m2', t = d_eq a' m1' m2' /\ TyL i a a' /\
  El a m1 m1' /\ El a m2 m2'.
Proof.
  intros i a m1 m2 t (R & H). apply pue_eq_inv in H. destruct H as (a' & m1' & m2' & RA & -> & HA & H1 & H2 & HR).
  exists a', m1', m2'; split; [reflexivity|split; [eexists; eauto|]].
  split; apply (PUE_El _ _ _ _ HA); auto.
Qed.

Lemma El_eq : forall a m1 m2 t x y, TyEq (d_eq a m1 m2) t ->
  (El (d_eq a m1 m2) x y <-> per_eq (El a) m1 m2 x y).
Proof.
  intros a m1 m2 t x y (R & H). rewrite (PUEw_El _ _ _ H x y).
  apply pue_eq_inv in H. destruct H as (a' & m1' & m2' & RA & -> & HA & H1 & H2 & HR).
  rewrite (HR x y). apply per_eq_resp. intros u v. symmetry. apply (PUEw_El _ _ _ HA).
Qed.

Lemma TyEq_pi : forall a ρ B a' ρ' B', TyEq a a' ->
  (forall c c', El a c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b' /\ TyEq b b') ->
  TyEq (d_pi a ρ B) (d_pi a' ρ' B').
Proof.
  intros a ρ B a' ρ' B' (RA & HA) HB.
  eexists.
  eapply pue_pi with (RB := fun c c' x y => exists b, eval_exp B (extend_env ρ c) b /\ El b x y); eauto.
  - intros c c' Hc. apply (PUEw_El _ _ _ HA) in Hc. destruct (HB _ _ Hc) as (b & b' & ? & ? & _); eauto.
  - intros c c' b b' Hc Eb Eb'. apply (PUEw_El _ _ _ HA) in Hc. destruct (HB _ _ Hc) as (b0 & b0' & ? & ? & (R0 & H0)).
    repeat det_step. eapply pue_resp; eauto.
    intros x y. split; [intros Hxy | intros (b1 & Eb1 & Hxy)].
    + exists b; split; auto. apply (PUEw_El _ _ _ H0); auto.
    + det_step. apply (PUEw_El _ _ _ H0); auto.
  - apply releq_refl.
Qed.

(* ===== Sem ===== *)

Lemma drop_extend : forall ρ c, drop_env (extend_env ρ c) = ρ.
Proof. reflexivity. Qed.

Fixpoint CtxRel (Γ : ctx) : env -> env -> Prop :=
  match Γ with
  | nil => fun _ _ => True
  | A :: Γ' => fun ρ ρ' => CtxRel Γ' (drop_env ρ) (drop_env ρ') /\
       exists a a', eval_exp A (drop_env ρ) a /\ eval_exp A (drop_env ρ') a' /\ TyEq a a' /\ El a (ρ 0) (ρ' 0)
  end.

Fixpoint VCtx (Γ : ctx) : Prop :=
  match Γ with
  | nil => True
  | A :: Γ' => VCtx Γ' /\ forall ρ ρ', CtxRel Γ' ρ ρ' -> exists a a', eval_exp A ρ a /\ eval_exp A ρ' a' /\ TyEq a a'
  end.

Definition RelExp M ρ M' ρ' A := exists a a' m m', eval_exp A ρ a /\ eval_exp A ρ' a' /\ TyEq a a' /\
  eval_exp M ρ m /\ eval_exp M' ρ' m' /\ El a m m'.
Definition SEq Γ M M' A := VCtx Γ /\ forall ρ ρ', CtxRel Γ ρ ρ' -> RelExp M ρ M' ρ' A.
Definition STy Γ M A := SEq Γ M M A.
Definition SSubEq Γ σ σ' Δ := VCtx Γ /\ VCtx Δ /\ forall ρ ρ', CtxRel Γ ρ ρ' ->
  exists ρ1 ρ1', eval_sub σ ρ ρ1 /\ eval_sub σ' ρ' ρ1' /\ CtxRel Δ ρ1 ρ1'.
Definition SSub Γ σ Δ := SSubEq Γ σ σ Δ.
Definition SCtxSub Γ Δ := VCtx Γ /\ VCtx Δ /\ forall ρ ρ', CtxRel Γ ρ ρ' -> CtxRel Δ ρ ρ'.
Definition SSubtyp Γ A A' := VCtx Γ /\ forall ρ ρ', CtxRel Γ ρ ρ' -> exists a a' b b',
  eval_exp A ρ a /\ eval_exp A ρ' a' /\ TyEq a a' /\ eval_exp A' ρ b /\ eval_exp A' ρ' b' /\ TyEq b b' /\
  (forall x y, El a x y -> El b x y).

Lemma CtxRel_sym : forall Γ ρ ρ', CtxRel Γ ρ ρ' -> CtxRel Γ ρ' ρ.
Proof.
  induction Γ; simpl; intros; auto.
  destruct H as (H & a0 & a' & ? & ? & ? & ?). split; auto.
  exists a', a0; repeat split; auto using TyEq_sym.
  apply (TyEq_El _ _ _ _ H2). apply El_sym; auto.
Qed.

Lemma CtxRel_trans : forall Γ ρ ρ' ρ'', CtxRel Γ ρ ρ' -> CtxRel Γ ρ' ρ'' -> CtxRel Γ ρ ρ''.
Proof.
  induction Γ; simpl; intros; auto.
  destruct H as (H & a0 & a' & ? & ? & ? & ?). destruct H0 as (H0 & b0 & b' & ? & ? & ? & ?). det_step.
  split; eauto. exists a0, b'; repeat split; eauto using TyEq_trans.
  eapply El_trans; eauto. apply (TyEq_El a' a0); auto using TyEq_sym.
Qed.

Lemma CtxRel_refl_l : forall Γ ρ ρ', CtxRel Γ ρ ρ' -> CtxRel Γ ρ ρ.
Proof. eauto using CtxRel_trans, CtxRel_sym. Qed.
Lemma CtxRel_refl_r : forall Γ ρ ρ', CtxRel Γ ρ ρ' -> CtxRel Γ ρ' ρ'.
Proof. eauto using CtxRel_trans, CtxRel_sym. Qed.

#[export] Hint Resolve CtxRel_sym CtxRel_refl_l CtxRel_refl_r TyEq_sym El_sym TyEq_refl_l TyEq_refl_r El_refl_l El_refl_r : core.

Lemma CtxRel_cons : forall Γ A ρ ρ' c c' a a', CtxRel Γ ρ ρ' -> eval_exp A ρ a -> eval_exp A ρ' a' -> TyEq a a' -> El a c c' ->
  CtxRel (A :: Γ) (extend_env ρ c) (extend_env ρ' c').
Proof. simpl; intros. split; auto. exists a, a'; auto. Qed.

Lemma SEq_sym : forall Γ M M' A, SEq Γ M M' A -> SEq Γ M' M A.
Proof.
  intros Γ M M' A (HΓ & H). split; auto. intros ρ ρ' Hρ.
  destruct (H _ _ (CtxRel_sym _ _ _ Hρ)) as (a & a' & m & m' & ? & ? & ? & ? & ? & ?).
  exists a', a, m', m; repeat split; auto. apply (TyEq_El a); auto.
Qed.

Lemma SEq_trans : forall Γ M M' M'' A, SEq Γ M M' A -> SEq Γ M' M'' A -> SEq Γ M M'' A.
Proof.
  intros Γ M M' M'' A (HΓ & H) (_ & H'). split; auto. intros ρ ρ' Hρ.
  destruct (H _ _ (CtxRel_refl_l _ _ _ Hρ)) as (a & a' & m & m' & ? & ? & ? & ? & ? & ?).
  destruct (H' _ _ Hρ) as (b & b' & n & n' & ? & ? & ? & ? & ? & ?). repeat det_step.
  exists a, b', m, n'; repeat split; eauto using El_trans.
Qed.

Lemma SEq_refl_l : forall Γ M M' A, SEq Γ M M' A -> STy Γ M A.
Proof. intros. eapply SEq_trans; eauto using SEq_sym. Qed.
Lemma SEq_refl_r : forall Γ M M' A, SEq Γ M M' A -> STy Γ M' A.
Proof. intros. eapply SEq_trans; eauto using SEq_sym. Qed.

Lemma SSubEq_sym : forall Γ σ σ' Δ, SSubEq Γ σ σ' Δ -> SSubEq Γ σ' σ Δ.
Proof.
  intros Γ σ σ' Δ (HΓ & HΔ & H). repeat split; auto. intros ρ ρ' Hρ.
  destruct (H _ _ (CtxRel_sym _ _ _ Hρ)) as (ρ1 & ρ1' & ? & ? & ?). exists ρ1', ρ1; auto.
Qed.

Lemma SSubEq_trans : forall Γ σ σ' σ'' Δ, SSubEq Γ σ σ' Δ -> SSubEq Γ σ' σ'' Δ -> SSubEq Γ σ σ'' Δ.
Proof.
  intros Γ σ σ' σ'' Δ (HΓ & HΔ & H) (_ & _ & H'). repeat split; auto. intros ρ ρ' Hρ.
  destruct (H _ _ (CtxRel_refl_l _ _ _ Hρ)) as (ρ1 & ρ1' & ? & ? & ?).
  destruct (H' _ _ Hρ) as (ρ2 & ρ2' & ? & ? & ?). repeat det_step.
  exists ρ1, ρ2'; repeat split; eauto using CtxRel_trans.
Qed.

Lemma SSubEq_refl_l : forall Γ σ σ' Δ, SSubEq Γ σ σ' Δ -> SSub Γ σ Δ.
Proof. intros. eapply SSubEq_trans; eauto using SSubEq_sym. Qed.
Lemma SSubEq_refl_r : forall Γ σ σ' Δ, SSubEq Γ σ σ' Δ -> SSub Γ σ' Δ.
Proof. intros. eapply SSubEq_trans; eauto using SSubEq_sym. Qed.

(* universe *)
Lemma SEq_univ_elim : forall Γ A A' i, SEq Γ A A' (a_typ i) -> forall ρ ρ', CtxRel Γ ρ ρ' ->
  exists a a', eval_exp A ρ a /\ eval_exp A' ρ' a' /\ TyL i a a'.
Proof.
  intros Γ A A' i (HΓ & H) ρ ρ' Hρ. destruct (H _ _ Hρ) as (u & u' & a & a' & Hu & _ & _ & ? & ? & Ha).
  inversion Hu; subst. apply El_univ in Ha. eauto.
Qed.

Lemma SEq_univ_intro : forall Γ A A' i, VCtx Γ -> (forall ρ ρ', CtxRel Γ ρ ρ' ->
  exists a a', eval_exp A ρ a /\ eval_exp A' ρ' a' /\ TyL i a a') -> SEq Γ A A' (a_typ i).
Proof.
  intros Γ A A' i HΓ H. split; auto. intros ρ ρ' Hρ. destruct (H _ _ Hρ) as (a & a' & ? & ? & ?).
  exists (d_univ i), (d_univ i), a, a'; repeat split; try constructor; auto.
  - apply TyL_TyEq with (S i). apply TyL_univ; lia.
  - apply El_univ; auto.
Qed.

Lemma SEq_typ : forall Γ M M' A, SEq Γ M M' A -> forall ρ ρ', CtxRel Γ ρ ρ' ->
  exists a a', eval_exp A ρ a /\ eval_exp A ρ' a' /\ TyEq a a'.
Proof.
  intros Γ M M' A (HΓ & H) ρ ρ' Hρ. destruct (H _ _ Hρ) as (a & a' & ? & ? & ? & ? & ? & ? & ? & ?). eauto.
Qed.

Lemma SEq_VCtx : forall Γ M M' A, SEq Γ M M' A -> VCtx Γ.
Proof. intros Γ M M' A (H & _); auto. Qed.

Lemma VCtx_cons : forall Γ A i, STy Γ A (a_typ i) -> VCtx (A :: Γ).
Proof.
  intros. split; [eapply SEq_VCtx; eauto|]. intros ρ ρ' Hρ.
  destruct (SEq_univ_elim _ _ _ _ H _ _ Hρ) as (a & a' & ? & ? & ?). exists a, a'; eauto using TyL_TyEq.
Qed.

Lemma VCtx_lookup : forall Γ x B, ctx_lookup x B Γ -> VCtx Γ -> forall ρ ρ', CtxRel Γ ρ ρ' ->
  exists b b', eval_exp B ρ b /\ eval_exp B ρ' b' /\ TyEq b b' /\ El b (ρ x) (ρ' x).
Proof.
  induction 1; simpl; intros HΓ ρ ρ' Hρ.
  - destruct Hρ as (Hρ & a & a' & ? & ? & ? & ?). exists a, a'; repeat split; auto; econstructor; eauto; constructor.
  - destruct Hρ as (Hρ & _). destruct HΓ as (HΓ & _).
    destruct (IHctx_lookup HΓ _ _ Hρ) as (b & b' & ? & ? & ? & ?).
    exists b, b'; repeat split; auto; econstructor; eauto; constructor.
Qed.

Ltac simpl_env := cbn [extend_env drop_env] in *; rewrite ?drop_extend in *.

Ltac inv_evals := repeat (match goal with
 | H : eval_exp (a_typ _) _ _ |- _ => inv H
 | H : eval_exp a_nat _ _ |- _ => inv H
 | H : eval_exp a_zero _ _ |- _ => inv H
 | H : eval_exp (a_succ _) _ _ |- _ => inv H
 | H : eval_exp (a_natrec _ _ _ _) _ _ |- _ => inv H
 | H : eval_exp (a_pi _ _) _ _ |- _ => inv H
 | H : eval_exp (a_fn _ _) _ _ |- _ => inv H
 | H : eval_exp (a_app _ _) _ _ |- _ => inv H
 | H : eval_exp (a_sigma _ _) _ _ |- _ => inv H
 | H : eval_exp (a_pair _ _ _ _) _ _ |- _ => inv H
 | H : eval_exp (a_fst _) _ _ |- _ => inv H
 | H : eval_exp (a_snd _) _ _ |- _ => inv H
 | H : eval_exp (a_eq _ _ _) _ _ |- _ => inv H
 | H : eval_exp (a_refl _ _) _ _ |- _ => inv H
 | H : eval_exp (a_eqrec _ _ _ _ _ _) _ _ |- _ => inv H
 | H : eval_exp (a_var _) _ _ |- _ => inv H
 | H : eval_exp (a_sub _ _) _ _ |- _ => inv H
 | H : eval_sub a_id _ _ |- _ => inv H
 | H : eval_sub a_weaken _ _ |- _ => inv H
 | H : eval_sub (a_compose _ _) _ _ |- _ => inv H
 | H : eval_sub (a_extend _ _) _ _ |- _ => inv H
 | H : eval_app (d_fn _ _) _ _ |- _ => inv H
 | H : eval_fst (d_pair _ _) _ |- _ => inv H
 | H : eval_snd (d_pair _ _) _ |- _ => inv H
 | H : eval_natrec _ _ _ d_zero _ _ |- _ => inv H
 | H : eval_natrec _ _ _ (d_succ _) _ _ |- _ => inv H
 | H : eval_eqrec _ _ _ _ _ (d_refl _) _ _ |- _ => inv H
 end; simpl_env).

Lemma eval_exp_var' : forall x ρ r, ρ x = r -> eval_exp (a_var x) ρ r.
Proof. intros; subst; constructor. Qed.

Ltac eval_step := match goal with
 | |- eval_exp _ _ _ => first [eassumption | (eapply eval_exp_var'; reflexivity) | econstructor]
 | |- eval_sub _ _ _ => first [eassumption | econstructor]
 | |- eval_app _ _ _ => first [eassumption | econstructor]
 | |- eval_fst _ _ => first [eassumption | econstructor]
 | |- eval_snd _ _ => first [eassumption | econstructor]
 | |- eval_natrec _ _ _ _ _ _ => first [eassumption | econstructor]
 | |- eval_eqrec _ _ _ _ _ _ _ _ => first [eassumption | econstructor]
 end.
Ltac eval_con := repeat (cbn [extend_env drop_env]; rewrite ?drop_extend; eval_step).

Ltac dets := repeat det_step.

Ltac ctxrel := simpl_env; first
  [ solve [eauto 3 using CtxRel_sym, CtxRel_refl_l, CtxRel_refl_r]
  | solve [eauto 4 using CtxRel_trans, CtxRel_sym, CtxRel_refl_l, CtxRel_refl_r]
  | (eapply CtxRel_cons; [ctxrel | eval_con | eval_con | solve [eauto using TyL_TyEq, TyEq_trans] | solve [eauto]]) ].

Ltac inst H r r' :=
  let Hc := fresh "Hc" in
  match type of H with
  | SEq ?Γ _ _ _ => assert (Hc : CtxRel Γ r r') by ctxrel;
      destruct (proj2 H r r' Hc) as (?&?&?&?&?&?&?&?&?&?); clear Hc
  | STy ?Γ _ _ => assert (Hc : CtxRel Γ r r') by ctxrel;
      destruct (proj2 H r r' Hc) as (?&?&?&?&?&?&?&?&?&?); clear Hc
  | SSubEq ?Γ _ _ _ => assert (Hc : CtxRel Γ r r') by ctxrel;
      destruct (proj2 (proj2 H) r r' Hc) as (?&?&?&?&?); clear Hc
  | SSub ?Γ _ _ => assert (Hc : CtxRel Γ r r') by ctxrel;
      destruct (proj2 (proj2 H) r r' Hc) as (?&?&?&?&?); clear Hc
  | SSubtyp ?Γ _ _ => assert (Hc : CtxRel Γ r r') by ctxrel;
      destruct (proj2 H r r' Hc) as (?&?&?&?&?&?&?&?&?&?&?); clear Hc
  end; inv_evals; dets.

Ltac instU H r r' :=
  let Hc := fresh "Hc" in
  match type of H with
  | SEq ?Γ _ _ _ => assert (Hc : CtxRel Γ r r') by ctxrel;
      destruct (SEq_univ_elim _ _ _ _ H r r' Hc) as (?&?&?&?&?); clear Hc
  | STy ?Γ _ _ => assert (Hc : CtxRel Γ r r') by ctxrel;
      destruct (SEq_univ_elim _ _ _ _ H r r' Hc) as (?&?&?&?&?); clear Hc
  end; inv_evals; dets.

Lemma SEq_by_eval : forall Γ M1 M2 A N1 N2 B, SEq Γ M1 M2 A ->
  (forall ρ m, eval_exp M1 ρ m -> eval_exp N1 ρ m) ->
  (forall ρ m, eval_exp M2 ρ m -> eval_exp N2 ρ m) ->
  (forall ρ a, eval_exp A ρ a -> eval_exp B ρ a) -> SEq Γ N1 N2 B.
Proof.
  intros Γ M1 M2 A N1 N2 B (HΓ & H) H1 H2 H3. split; auto. intros ρ ρ' Hρ.
  destruct (H _ _ Hρ) as (a & a' & m & m' & ? & ? & ? & ? & ? & ?).
  exists a, a', m, m'; repeat split; auto.
Qed.

Lemma SEq_conv : forall Γ M M' A B, SEq Γ M M' A -> (forall ρ a, eval_exp A ρ a -> eval_exp B ρ a) -> SEq Γ M M' B.
Proof. intros. eapply SEq_by_eval; eauto. Qed.


Tactic Notation "inst" constr(H) constr(r) constr(r') "as" simple_intropattern(p) :=
  let Hc := fresh "Hc" in
  match type of H with
  | SEq ?Γ _ _ _ => assert (Hc : CtxRel Γ r r') by ctxrel;
      destruct (proj2 H r r' Hc) as p; clear Hc
  | STy ?Γ _ _ => assert (Hc : CtxRel Γ r r') by ctxrel;
      destruct (proj2 H r r' Hc) as p; clear Hc
  | SSubEq ?Γ _ _ _ => assert (Hc : CtxRel Γ r r') by ctxrel;
      destruct (proj2 (proj2 H) r r' Hc) as p; clear Hc
  | SSub ?Γ _ _ => assert (Hc : CtxRel Γ r r') by ctxrel;
      destruct (proj2 (proj2 H) r r' Hc) as p; clear Hc
  | SSubtyp ?Γ _ _ => assert (Hc : CtxRel Γ r r') by ctxrel;
      destruct (proj2 H r r' Hc) as p; clear Hc
  end.

Tactic Notation "instU" constr(H) constr(r) constr(r') "as" simple_intropattern(p) :=
  let Hc := fresh "Hc" in
  match type of H with
  | SEq ?Γ _ _ _ => assert (Hc : CtxRel Γ r r') by ctxrel;
      destruct (SEq_univ_elim _ _ _ _ H r r' Hc) as p; clear Hc
  | STy ?Γ _ _ => assert (Hc : CtxRel Γ r r') by ctxrel;
      destruct (SEq_univ_elim _ _ _ _ H r r' Hc) as p; clear Hc
  end.

(* ===== FT1 ===== *)

(* contexts *)
Lemma ft_ctx_empty : VCtx nil.
Proof. exact I. Qed.

Lemma ft_ctx_extend : forall Γ A i, VCtx Γ -> STy Γ A (a_typ i) -> VCtx (A :: Γ).
Proof. intros; eapply VCtx_cons; eauto. Qed.

Lemma ft_ctx_sub_empty : SCtxSub nil nil.
Proof. repeat split; auto. Qed.

Lemma ft_ctx_sub_extend : forall Γ Δ A A' i, SCtxSub Γ Δ -> STy Γ A (a_typ i) -> STy Δ A' (a_typ i) ->
  SSubtyp Γ A A' -> SCtxSub (A :: Γ) (A' :: Δ).
Proof.
  intros Γ Δ A A' i (HΓ & HΔ & H) HA HA' Hs. split; [|split]; eauto using VCtx_cons.
  intros ρ ρ' Hρ. cbn [CtxRel] in *. destruct Hρ as (Hρ & a & a' & Ea & Ea' & Ht & Hel). split; auto.
  inst Hs (drop_env ρ) (drop_env ρ') as (a0 & a0' & b & b' & Ea0 & Ea0' & Ht0 & Eb & Eb' & Htb & Hinc). dets.
  exists b, b'; repeat split; auto.
Qed.

(* substitutions *)
Lemma ft_sub_id : forall Γ, VCtx Γ -> SSub Γ a_id Γ.
Proof. intros. split; [|split]; auto. intros. do 2 eexists; repeat split; eauto; constructor. Qed.

Lemma ft_sub_weaken : forall Γ A, VCtx (A :: Γ) -> SSub (A :: Γ) a_weaken Γ.
Proof.
  intros Γ A H. split; [|split]; auto. apply H. intros ρ ρ' Hρ. destruct Hρ as (Hρ & _).
  do 2 eexists; repeat split; eauto; constructor.
Qed.

Lemma ft_sub_compose : forall Γ1 Γ2 Γ3 σ1 σ2 σ1' σ2', SSubEq Γ1 σ2 σ2' Γ2 -> SSubEq Γ2 σ1 σ1' Γ3 ->
  SSubEq Γ1 (a_compose σ1 σ2) (a_compose σ1' σ2') Γ3.
Proof.
  intros Γ1 Γ2 Γ3 σ1 σ2 σ1' σ2' H1 H2. destruct H1 as (? & ? & H1'). destruct H2 as (? & ? & H2').
  split; [|split]; auto. intros ρ ρ' Hρ.
  destruct (H1' _ _ Hρ) as (ρ1 & ρ1' & ? & ? & Hρ1).
  destruct (H2' _ _ Hρ1) as (ρ2 & ρ2' & ? & ? & ?).
  exists ρ2, ρ2'; repeat split; auto; econstructor; eauto.
Qed.

Lemma ft_sub_extend : forall Γ Δ σ σ' A M M' i, SSubEq Γ σ σ' Δ -> STy Δ A (a_typ i) -> SEq Γ M M' (a_sub A σ) ->
  SSubEq Γ (a_extend σ M) (a_extend σ' M') (A :: Δ).
Proof.
  intros Γ Δ σ σ' A M M' i Hσ HA HM. pose proof HM as [HΓ _].
  split; [|split]; eauto using VCtx_cons. intros ρ ρ' Hρ.
  inst Hσ ρ ρ' as (ρ1 & ρ1' & E1 & E1' & Hρ1).
  inst HM ρ ρ' as (a & a' & m & m' & Ea & Ea' & Ht & Em & Em' & Hel). inv_evals. dets.
  exists (extend_env ρ1 m), (extend_env ρ1' m'); split; [econstructor; eauto|split; [econstructor; eauto|]].
  instU HA ρ1 ρ1' as (b & b' & Eb & Eb' & Htb). dets.
  eapply CtxRel_cons; eauto using TyL_TyEq.
Qed.

Lemma ft_sub_subtyp : forall Γ Δ Δ' σ σ', SSubEq Γ σ σ' Δ -> VCtx Δ' -> SCtxSub Δ Δ' -> SSubEq Γ σ σ' Δ'.
Proof.
  intros Γ Δ Δ' σ σ' (HΓ & HΔ & H) HΔ' (_ & _ & Hs). split; [|split]; auto.
  intros ρ ρ' Hρ. destruct (H _ _ Hρ) as (ρ1 & ρ1' & ? & ? & ?). exists ρ1, ρ1'; auto.
Qed.

Lemma SSubEq_by_eval : forall Γ σ1 σ2 τ1 τ2 Δ, SSubEq Γ σ1 σ2 Δ ->
  (forall ρ ρ1, eval_sub σ1 ρ ρ1 -> eval_sub τ1 ρ ρ1) ->
  (forall ρ ρ1, eval_sub σ2 ρ ρ1 -> eval_sub τ2 ρ ρ1) -> SSubEq Γ τ1 τ2 Δ.
Proof.
  intros Γ σ1 σ2 τ1 τ2 Δ (HΓ & HΔ & H) H1 H2. split; [|split]; auto. intros ρ ρ' Hρ.
  destruct (H _ _ Hρ) as (ρ1 & ρ1' & ? & ? & ?). exists ρ1, ρ1'; auto.
Qed.

Lemma ft_sub_eq_id_compose_right : forall Γ σ Δ, SSub Γ σ Δ -> SSubEq Γ (a_compose a_id σ) σ Δ.
Proof. intros. eapply SSubEq_by_eval; eauto; intros; inv_evals; eval_con. Qed.

Lemma ft_sub_eq_id_compose_left : forall Γ σ Δ, SSub Γ σ Δ -> SSubEq Γ (a_compose σ a_id) σ Δ.
Proof. intros. eapply SSubEq_by_eval; eauto; intros; inv_evals; eval_con. Qed.

Lemma ft_sub_eq_compose_assoc : forall Γ Γ' Γ'' Γ''' σ σ' σ'', SSub Γ' σ Γ -> SSub Γ'' σ' Γ' -> SSub Γ''' σ'' Γ'' ->
  SSubEq Γ''' (a_compose (a_compose σ σ') σ'') (a_compose σ (a_compose σ' σ'')) Γ.
Proof.
  intros. eapply SSubEq_by_eval. eapply ft_sub_compose; [|eassumption]. eapply ft_sub_compose; eassumption.
  all: intros; inv_evals; eval_con.
Qed.

Lemma ft_sub_eq_extend_compose : forall Γ Γ' Γ'' σ A M τ i, SSub Γ' σ Γ'' -> STy Γ'' A (a_typ i) -> STy Γ' M (a_sub A σ) ->
  SSub Γ τ Γ' -> SSubEq Γ (a_compose (a_extend σ M) τ) (a_extend (a_compose σ τ) (a_sub M τ)) (A :: Γ'').
Proof.
  intros. eapply SSubEq_by_eval. eapply ft_sub_compose; [eassumption|]. eapply ft_sub_extend; eassumption.
  all: intros; inv_evals; eval_con.
Qed.

Lemma ft_sub_eq_p_extend : forall Γ Γ' σ A M i, SSub Γ' σ Γ -> STy Γ A (a_typ i) -> STy Γ' M (a_sub A σ) ->
  SSubEq Γ' (a_compose a_weaken (a_extend σ M)) σ Γ.
Proof.
  intros. eapply SSubEq_by_eval. eapply ft_sub_compose; [eapply ft_sub_extend; eassumption|]. 
  eapply ft_sub_weaken. eapply VCtx_cons; eauto.
  all: intros; inv_evals; eval_con.
Qed.

Lemma ft_sub_eq_extend : forall Γ Γ' σ A, SSub Γ' σ (A :: Γ) ->
  SSubEq Γ' σ (a_extend (a_compose a_weaken σ) (a_sub (a_var 0) σ)) (A :: Γ).
Proof.
  intros Γ Γ' σ A (HΓ' & HΓ & H). split; [|split]; auto. intros ρ ρ' Hρ.
  destruct (H _ _ Hρ) as (ρ1 & ρ1' & ? & ? & ?).
  exists ρ1, (extend_env (drop_env ρ1') (ρ1' 0)); split; [|split]; auto; eval_con.
Qed.

(* ===== FT2 ===== *)

Lemma ft_var : forall Γ x A, VCtx Γ -> ctx_lookup x A Γ -> SEq Γ (a_var x) (a_var x) A.
Proof.
  intros. split; auto. intros ρ ρ' Hρ. destruct (VCtx_lookup _ _ _ H0 H _ _ Hρ) as (b & b' & ? & ? & ? & ?).
  exists b, b', (ρ x), (ρ' x); repeat split; auto; constructor.
Qed.

Lemma ft_exp_sub_cong : forall Γ Δ M M' A σ σ', SEq Δ M M' A -> SSubEq Γ σ σ' Δ -> SEq Γ (a_sub M σ) (a_sub M' σ') (a_sub A σ).
Proof.
  intros Γ Δ M M' A σ σ' HM Hσ. split; [apply Hσ|]. intros ρ ρ' Hρ.
  inst Hσ ρ ρ' as (ρ1 & ρ1' & E1 & E1' & H1).
  inst Hσ ρ' ρ' as (ρ2 & ρ2' & E2 & E2' & H2). dets.
  inst HM ρ1 ρ1' as (a & a' & m & m' & Ea & Ea' & Ht & Em & Em' & Hel).
  inst HM ρ1 ρ2 as (b & b' & n & n' & Eb & Eb' & Htb & En & En' & Helb). dets.
  do 4 eexists; repeat split; [econstructor; eauto|econstructor; eauto|eauto|econstructor; eauto|econstructor; eauto|eauto].
Qed.

Lemma ft_exp_eq_subtyp : forall Γ M M' A A' i, SEq Γ M M' A -> STy Γ A' (a_typ i) -> SSubtyp Γ A A' -> SEq Γ M M' A'.
Proof.
  intros Γ M M' A A' i HM HA' Hs. split; [apply HM|]. intros ρ ρ' Hρ.
  inst HM ρ ρ' as (a & a' & m & m' & Ea & Ea' & Ht & Em & Em' & Hel).
  inst Hs ρ ρ' as (a0 & a0' & b & b' & Ea0 & Ea0' & Ht0 & Eb & Eb' & Htb & Hinc). dets.
  exists b, b', m, m'; repeat split; auto.
Qed.

Ltac by_eval H := eapply SEq_by_eval; [exact H| | |]; intros; inv_evals; dets; eval_con.

Lemma ft_var_0_sub : forall Γ Δ σ A M i, SSub Γ σ Δ -> STy Δ A (a_typ i) -> STy Γ M (a_sub A σ) ->
  SEq Γ (a_sub (a_var 0) (a_extend σ M)) M (a_sub A σ).
Proof.
  intros. assert (HΔ : VCtx (A :: Δ)) by (eapply VCtx_cons; eauto).
  pose proof (ft_exp_sub_cong _ _ _ _ _ _ _ (ft_var _ 0 (a_sub A a_weaken) HΔ (here _ _)) (ft_sub_extend _ _ _ _ _ _ _ _ H H0 H1)) as H2.
  by_eval H2.
Qed.

Lemma ft_var_S_sub : forall Γ Δ σ A M i x B, SSub Γ σ Δ -> STy Δ A (a_typ i) -> STy Γ M (a_sub A σ) ->
  ctx_lookup x B Δ -> SEq Γ (a_sub (a_var (S x)) (a_extend σ M)) (a_sub (a_var x) σ) (a_sub B σ).
Proof.
  intros. assert (HΔ : VCtx (A :: Δ)) by (eapply VCtx_cons; eauto).
  pose proof (ft_exp_sub_cong _ _ _ _ _ _ _ (ft_var _ (S x) (a_sub B a_weaken) HΔ (there _ _ _ _ H2)) (ft_sub_extend _ _ _ _ _ _ _ _ H H0 H1)) as H3.
  by_eval H3.
Qed.

Lemma ft_var_weaken : forall Γ B x A, VCtx (B :: Γ) -> ctx_lookup x A Γ ->
  SEq (B :: Γ) (a_sub (a_var x) a_weaken) (a_var (S x)) (a_sub A a_weaken).
Proof.
  intros. pose proof (ft_var _ (S x) (a_sub A a_weaken) H (there _ _ _ _ H0)) as H1.
  by_eval H1.
Qed.

Lemma ft_sub_id_exp : forall Γ M A, STy Γ M A -> SEq Γ (a_sub M a_id) M A.
Proof. intros. by_eval H. Qed.

Lemma ft_sub_compose_exp : forall Γ Γ' Γ'' τ σ M A, SSub Γ τ Γ' -> SSub Γ' σ Γ'' -> STy Γ'' M A ->
  SEq Γ (a_sub M (a_compose σ τ)) (a_sub (a_sub M σ) τ) (a_sub A (a_compose σ τ)).
Proof.
  intros. pose proof (ft_exp_sub_cong _ _ _ _ _ _ _ H1 (ft_sub_compose _ _ _ _ _ _ _ H H0)) as H2.
  by_eval H2.
Qed.

(* ===== FT3 ===== *)

Lemma ft_typ : forall Γ i, VCtx Γ -> STy Γ (a_typ i) (a_typ (S i)).
Proof.
  intros. apply SEq_univ_intro; auto. intros. do 2 eexists; repeat split; try constructor. apply TyL_univ; lia.
Qed.

Lemma ft_nat : forall Γ, VCtx Γ -> STy Γ a_nat (a_typ 0).
Proof.
  intros. apply SEq_univ_intro; auto. intros. do 2 eexists; repeat split; try constructor. apply TyL_nat.
Qed.

Lemma TyEq_nat : TyEq d_nat d_nat.
Proof. apply TyL_TyEq with 0; apply TyL_nat. Qed.
#[export] Hint Resolve TyEq_nat : core.

Lemma El_nat_intro : forall x y, per_nat x y -> El d_nat x y.
Proof. intros; apply El_nat; auto. Qed.
Lemma El_nat_elim : forall x y, El d_nat x y -> per_nat x y.
Proof. intros; apply El_nat; auto. Qed.
#[export] Hint Resolve El_nat_intro : core.

Lemma ft_zero : forall Γ, VCtx Γ -> STy Γ a_zero a_nat.
Proof.
  intros. split; auto. intros. exists d_nat, d_nat, d_zero, d_zero; split; [constructor|split; [constructor|split; [auto|split; [constructor|split; [constructor|]]]]]. apply El_nat_intro; constructor.
Qed.

Lemma ft_succ_cong : forall Γ M M', SEq Γ M M' a_nat -> SEq Γ (a_succ M) (a_succ M') a_nat.
Proof.
  intros Γ M M' HM. split; [apply HM|]. intros ρ ρ' Hρ.
  inst HM ρ ρ' as (a & a' & m & m' & Ea & Ea' & Ht & Em & Em' & Hel). inv_evals.
  exists d_nat, d_nat, (d_succ m), (d_succ m'); repeat split; try constructor; auto.
  apply El_nat_intro. constructor. apply El_nat_elim; auto.
Qed.

Lemma natrec_rel : forall A MZ MS ρ A' MZ' MS' ρ',
  (forall c c', per_nat c c' -> exists b b', eval_exp A (extend_env ρ c) b /\ eval_exp A' (extend_env ρ' c') b' /\ TyEq b b') ->
  (exists mz mz' bz, eval_exp MZ ρ mz /\ eval_exp MZ' ρ' mz' /\ eval_exp A (extend_env ρ d_zero) bz /\ El bz mz mz') ->
  (forall c c' b r r', per_nat c c' -> eval_exp A (extend_env ρ c) b -> El b r r' ->
     exists ms ms' bs, eval_exp MS (extend_env (extend_env ρ c) r) ms /\ eval_exp MS' (extend_env (extend_env ρ' c') r') ms' /\
       eval_exp A (extend_env ρ (d_succ c)) bs /\ El bs ms ms') ->
  forall n n', per_nat n n' -> exists r r' b, eval_natrec A MZ MS n ρ r /\ eval_natrec A' MZ' MS' n' ρ' r' /\
     eval_exp A (extend_env ρ n) b /\ El b r r'.
Proof.
  intros A MZ MS ρ A' MZ' MS' ρ' HA HZ HS. destruct HZ as (mz & mz' & bz & Emz & Emz' & Ebz & Hz).
  induction 1.
  - exists mz, mz', bz; repeat split; auto; constructor; auto.
  - destruct IHper_nat as (r & r' & b & Er & Er' & Eb & Hr).
    destruct (HS m m' b r r' H Eb Hr) as (ms & ms' & bs & Ems & Ems' & Ebs & Hms).
    exists ms, ms', bs; repeat split; auto; econstructor; eauto.
  - destruct (HA (d_neut a m) (d_neut a' m') (pn_neut _ _ _ _ H)) as (b & b' & Eb & Eb' & Ht).
    exists (d_neut b (d_natrec ρ A mz MS m)), (d_neut b' (d_natrec ρ' A' mz' MS' m')), b.
    repeat split; [econstructor; eauto|econstructor; eauto|auto|].
    apply TyEq_bot; auto. intros s.
    pose (v := d_neut d_nat (d_var s)).
    assert (Hv : per_nat v v) by (apply pn_neut; apply per_bot_var).
    destruct (HA v v Hv) as (bv & bv' & Ebv & Ebv' & Htv).
    destruct (TyEq_top _ _ Htv (S s)) as (B0 & RB0 & RB0').
    destruct (HA d_zero d_zero pn_zero) as (bz2 & bz' & Ebz2 & Ebz' & Htz).
    assert (bz2 = bz) by (eapply eval_exp_det; eauto). subst bz2.
    destruct (TyEq_El_top _ _ _ _ Htz Hz s) as (MZ0 & RMZ0 & RMZ0').
    assert (Hvr : El bv (d_neut bv (d_var (S s))) (d_neut bv' (d_var (S s)))) by (apply TyEq_bot; auto using per_bot_var).
    destruct (HS v v bv _ _ Hv Ebv Hvr) as (ms & ms' & bs & Ems & Ems' & Ebs & Hms).
    destruct (HA (d_succ v) (d_succ v) (pn_succ _ _ Hv)) as (bs2 & bs' & Ebs2 & Ebs' & Hts).
    assert (bs2 = bs) by (eapply eval_exp_det; eauto). subst bs2.
    destruct (TyEq_El_top _ _ _ _ Hts Hms (S (S s))) as (MS0 & RMS0 & RMS0').
    destruct (H s) as (L & RL & RL').
    exists (ne_natrec B0 MZ0 MS0 L); split; econstructor; eauto.
Qed.

Lemma ft_natrec_cong : forall Γ A A' MZ MZ' MS MS' M M' i,
  STy (a_nat :: Γ) A (a_typ i) -> SEq (a_nat :: Γ) A A' (a_typ i) ->
  SEq Γ MZ MZ' {{{ A[Id,,zero] }}} ->
  SEq (A :: a_nat :: Γ) MS MS' {{{ A[Wk∘Wk,,succ #1] }}} ->
  SEq Γ M M' a_nat ->
  SEq Γ {{{ rec M return A | zero -> MZ | succ -> MS end }}} {{{ rec M' return A' | zero -> MZ' | succ -> MS' end }}} {{{ A[Id,,M] }}}.
Proof.
  intros Γ A A' MZ MZ' MS MS' M M' i HA HAA HMZ HMS HM. split; [apply HM|]. intros ρ ρ' Hρ.
  inst HM ρ ρ' as (a & a' & m & m' & Ea & Ea' & Ht & Em & Em' & Hel). inv_evals.
  apply El_nat_elim in Hel.
  edestruct (natrec_rel A MZ MS ρ A' MZ' MS' ρ') as (r & r' & b & Er & Er' & Eb & Hr); [| | |exact Hel|].
  - intros c c' Hc. instU HAA (extend_env ρ c) (extend_env ρ' c') as (b & b' & Eb & Eb' & Htb).
    exists b, b'; repeat split; eauto using TyL_TyEq.
  - inst HMZ ρ ρ' as (bz & bz' & mz & mz' & Ebz & Ebz' & Htz & Emz & Emz' & Hz). inv_evals.
    exists mz, mz', bz; repeat split; auto.
  - intros c c' b r r' Hc Eb Hr.
    instU HA (extend_env ρ c) (extend_env ρ' c') as (b0 & b' & Eb0 & Eb' & Htb). dets.
    inst HMS (extend_env (extend_env ρ c) r) (extend_env (extend_env ρ' c') r') as (bs & bs' & ms & ms' & Ebs & Ebs' & Hts & Ems & Ems' & Hms).
    inv_evals. exists ms, ms', bs; repeat split; auto.
  - pose proof (SEq_refl_l _ _ _ _ HM) as HMl.
    inst HMl ρ ρ' as (a0 & a0' & m0 & m0' & Ea0 & Ea0' & Ht0 & Em0 & Em0' & Hel0). inv_evals. dets.
    instU HA (extend_env ρ m) (extend_env ρ' m0') as (b0 & b0' & Eb0 & Eb0' & Htb). dets.
    exists b, b0', r, r'; repeat split; eauto using TyL_TyEq; eval_con.
Qed.

Lemma ft_natrec : forall Γ A MZ MS M i,
  STy (a_nat :: Γ) A (a_typ i) -> STy Γ MZ {{{ A[Id,,zero] }}} ->
  STy (A :: a_nat :: Γ) MS {{{ A[Wk∘Wk,,succ #1] }}} -> STy Γ M a_nat ->
  STy Γ {{{ rec M return A | zero -> MZ | succ -> MS end }}} {{{ A[Id,,M] }}}.
Proof. intros. eapply ft_natrec_cong; eauto. Qed.

Lemma ft_natrec_sub : forall Γ Δ σ A MZ MS M i, SSub Γ σ Δ ->
  STy (a_nat :: Δ) A (a_typ i) -> STy Δ MZ {{{ A[Id,,zero] }}} ->
  STy (A :: a_nat :: Δ) MS {{{ A[Wk∘Wk,,succ #1] }}} -> STy Δ M a_nat ->
  SEq Γ {{{ (rec M return A | zero -> MZ | succ -> MS end)[σ] }}}
        {{{ rec M[σ] return A[q σ] | zero -> MZ[σ] | succ -> MS[q (q σ)] end }}} {{{ A[σ,,M[σ]] }}}.
Proof.
  intros Γ Δ σ A MZ MS M i Hσ HA HMZ HMS HM. split; [apply Hσ|]. intros ρ ρ' Hρ.
  inst Hσ ρ ρ' as (ρ1 & ρ1' & E1 & E1' & H1).
  inst HM ρ1 ρ1' as (a & a' & m & m' & Ea & Ea' & Ht & Em & Em' & Hel). inv_evals.
  apply El_nat_elim in Hel.
  edestruct (natrec_rel A MZ MS ρ1 {{{ A[q σ] }}} {{{ MZ[σ] }}} {{{ MS[q (q σ)] }}} ρ') as (r & r' & b & Er & Er' & Eb & Hr); [| | |exact Hel|].
  - intros c c' Hc. instU HA (extend_env ρ1 c) (extend_env ρ1' c') as (b & b' & Eb & Eb' & Htb).
    exists b, b'; repeat split; eauto using TyL_TyEq; eval_con.
  - inst HMZ ρ1 ρ1' as (bz & bz' & mz & mz' & Ebz & Ebz' & Htz & Emz & Emz' & Hz). inv_evals.
    exists mz, mz', bz; repeat split; auto; eval_con.
  - intros c c' b r r' Hc Eb Hr.
    instU HA (extend_env ρ1 c) (extend_env ρ1' c') as (b0 & b' & Eb0 & Eb' & Htb). dets.
    inst HMS (extend_env (extend_env ρ1 c) r) (extend_env (extend_env ρ1' c') r') as (bs & bs' & ms & ms' & Ebs & Ebs' & Hts & Ems & Ems' & Hms).
    inv_evals. exists ms, ms', bs; repeat split; auto; eval_con.
  - instU HA (extend_env ρ1 m) (extend_env ρ1' m') as (b0 & b0' & Eb0 & Eb0' & Htb). dets.
    exists b, b0', r, r'; repeat split; eauto using TyL_TyEq; eval_con.
Qed.

Lemma ft_nat_beta_zero : forall Γ A MZ MS i,
  STy (a_nat :: Γ) A (a_typ i) -> STy Γ MZ {{{ A[Id,,zero] }}} ->
  STy (A :: a_nat :: Γ) MS {{{ A[Wk∘Wk,,succ #1] }}} ->
  SEq Γ {{{ rec zero return A | zero -> MZ | succ -> MS end }}} MZ {{{ A[Id,,zero] }}}.
Proof.
  intros. pose proof (ft_natrec _ _ _ _ _ _ H H0 H1 (ft_zero _ (SEq_VCtx _ _ _ _ H0))) as H2.
  by_eval H2.
Qed.

Lemma ft_nat_beta_succ : forall Γ A MZ MS M i,
  STy (a_nat :: Γ) A (a_typ i) -> STy Γ MZ {{{ A[Id,,zero] }}} ->
  STy (A :: a_nat :: Γ) MS {{{ A[Wk∘Wk,,succ #1] }}} -> STy Γ M a_nat ->
  SEq Γ {{{ rec succ M return A | zero -> MZ | succ -> MS end }}}
        {{{ MS[Id,,M,,rec M return A | zero -> MZ | succ -> MS end] }}} {{{ A[Id,,succ M] }}}.
Proof.
  intros. pose proof (ft_natrec _ _ _ _ _ _ H H0 H1 (ft_succ_cong _ _ _ H2)) as H3.
  by_eval H3.
Qed.

Lemma ft_typ_sub : forall Γ Δ σ i, SSub Γ σ Δ -> SEq Γ {{{ Type@i[σ] }}} {{{ Type@i }}} {{{ Type@(S i) }}}.
Proof.
  intros. pose proof (ft_exp_sub_cong _ _ _ _ _ _ _ (ft_typ _ i (proj1 (proj2 H))) H) as H1. by_eval H1.
Qed.

Lemma ft_nat_sub : forall Γ Δ σ, SSub Γ σ Δ -> SEq Γ {{{ ℕ[σ] }}} {{{ ℕ }}} {{{ Type@0 }}}.
Proof.
  intros. pose proof (ft_exp_sub_cong _ _ _ _ _ _ _ (ft_nat _ (proj1 (proj2 H))) H) as H1. by_eval H1.
Qed.

Lemma ft_zero_sub : forall Γ Δ σ, SSub Γ σ Δ -> SEq Γ {{{ zero[σ] }}} {{{ zero }}} {{{ ℕ }}}.
Proof.
  intros. pose proof (ft_exp_sub_cong _ _ _ _ _ _ _ (ft_zero _ (proj1 (proj2 H))) H) as H1. by_eval H1.
Qed.

Lemma ft_succ_sub : forall Γ Δ σ M, SSub Γ σ Δ -> STy Δ M a_nat -> SEq Γ {{{ (succ M)[σ] }}} {{{ succ (M[σ]) }}} {{{ ℕ }}}.
Proof.
  intros. pose proof (ft_exp_sub_cong _ _ _ _ _ _ _ (ft_succ_cong _ _ _ H0) H) as H1. by_eval H1.
Qed.

(* ===== FT4 ===== *)

Lemma El_pi_intro : forall a ρ B t f f', TyEq (d_pi a ρ B) t ->
  (forall c c', El a c c' -> exists b r r', eval_exp B (extend_env ρ c) b /\ eval_app f c r /\ eval_app f' c' r' /\ El b r r') ->
  El (d_pi a ρ B) f f'.
Proof. intros. apply (El_pi _ _ _ _ _ _ H); auto. Qed.

Lemma El_pi_elim : forall a ρ B t f f' c c', TyEq (d_pi a ρ B) t -> El (d_pi a ρ B) f f' -> El a c c' ->
  exists b r r', eval_exp B (extend_env ρ c) b /\ eval_app f c r /\ eval_app f' c' r' /\ El b r r'.
Proof. intros. rewrite (El_pi _ _ _ _ _ _ H) in H0; auto. Qed.

Lemma ft_pi_cong : forall Γ A A' B B' i, STy Γ A (a_typ i) -> SEq Γ A A' (a_typ i) -> SEq (A :: Γ) B B' (a_typ i) ->
  SEq Γ (a_pi A B) (a_pi A' B') (a_typ i).
Proof.
  intros Γ A A' B B' i HA HAA HBB. apply SEq_univ_intro; [apply HA|]. intros ρ ρ' Hρ.
  instU HA ρ ρ' as (a & a2 & Ea & Ea2 & Ha).
  instU HAA ρ ρ' as (a0 & a' & Ea0 & Ea' & Ha'). dets.
  do 2 eexists; split; [eval_con|split; [eval_con|]].
  apply TyL_pi; auto. intros c c' Hc.
  instU HBB (extend_env ρ c) (extend_env ρ' c') as (b & b' & Eb & Eb' & Hb). eauto.
Qed.

Lemma ft_pi : forall Γ A B i, STy Γ A (a_typ i) -> STy (A :: Γ) B (a_typ i) -> STy Γ (a_pi A B) (a_typ i).
Proof. intros. apply ft_pi_cong; auto. Qed.

Lemma ft_fn_cong : forall Γ A A' M M' B i, STy Γ A (a_typ i) -> SEq Γ A A' (a_typ i) -> SEq (A :: Γ) M M' B ->
  SEq Γ (a_fn A M) (a_fn A' M') (a_pi A B).
Proof.
  intros Γ A A' M M' B i HA HAA HM. split; [apply HA|]. intros ρ ρ' Hρ.
  instU HA ρ ρ' as (a & a2 & Ea & Ea2 & Ha).
  assert (Ht : TyEq (d_pi a ρ B) (d_pi a2 ρ' B)).
  { apply TyEq_pi; eauto using TyL_TyEq. intros c c' Hc.
    inst HM (extend_env ρ c) (extend_env ρ' c') as (b & b' & m & m' & Eb & Eb' & Htb & Em & Em' & Hm). eauto. }
  exists (d_pi a ρ B), (d_pi a2 ρ' B), (d_fn ρ M), (d_fn ρ' M'); repeat split; try eval_con; auto.
  eapply El_pi_intro; eauto. intros c c' Hc.
  inst HM (extend_env ρ c) (extend_env ρ' c') as (b & b' & m & m' & Eb & Eb' & Htb & Em & Em' & Hm).
  exists b, m, m'; repeat split; auto; eval_con.
Qed.

Lemma ft_fn : forall Γ A M B i, STy Γ A (a_typ i) -> STy (A :: Γ) M B -> STy Γ (a_fn A M) (a_pi A B).
Proof. intros. eapply ft_fn_cong; eauto. Qed.

Lemma ft_app_cong : forall Γ A B M M' N N' i, STy Γ A (a_typ i) -> STy (A :: Γ) B (a_typ i) ->
  SEq Γ M M' (a_pi A B) -> SEq Γ N N' A -> SEq Γ (a_app M N) (a_app M' N') {{{ B[Id,,N] }}}.
Proof.
  intros Γ A B M M' N N' i HA HB HM HN. split; [apply HA|]. intros ρ ρ' Hρ.
  inst HM ρ ρ' as (p & p' & m & m' & Ep & Ep' & Htp & Em & Em' & Hm). inv_evals.
  inst HN ρ ρ' as (aN & aN' & n & n' & EaN & EaN' & HtaN & En & En' & Hn). dets.
  destruct (El_pi_elim _ _ _ _ _ _ _ _ Htp Hm Hn) as (b & r & r' & Eb & Er & Er' & Hr).
  pose proof (SEq_refl_l _ _ _ _ HN) as HNl.
  inst HNl ρ ρ' as (a1 & a1' & n1 & n0 & Ea1 & Ea1' & Hta1 & En1 & En0 & Hn0). dets.
  instU HB (extend_env ρ n) (extend_env ρ' n0) as (b1 & b0 & Eb1 & Eb0 & Hb). dets.
  exists b, b0, r, r'; repeat split; eauto using TyL_TyEq; eval_con.
Qed.

Lemma ft_app : forall Γ A B M N i, STy Γ A (a_typ i) -> STy (A :: Γ) B (a_typ i) ->
  STy Γ M (a_pi A B) -> STy Γ N A -> STy Γ (a_app M N) {{{ B[Id,,N] }}}.
Proof. intros. eapply ft_app_cong; eauto. Qed.

Lemma ft_pi_sub : forall Γ Δ σ A B i, SSub Γ σ Δ -> STy Δ A (a_typ i) -> STy (A :: Δ) B (a_typ i) ->
  SEq Γ {{{ (Π A B)[σ] }}} {{{ Π A[σ] B[q σ] }}} (a_typ i).
Proof.
  intros Γ Δ σ A B i Hσ HA HB. apply SEq_univ_intro; [apply Hσ|]. intros ρ ρ' Hρ.
  inst Hσ ρ ρ' as (ρ1 & ρ1' & E1 & E1' & H1).
  instU HA ρ1 ρ1' as (a & a' & Ea & Ea' & Ha).
  do 2 eexists; split; [eval_con|split; [eval_con|]].
  apply TyL_pi; auto. intros c c' Hc.
  instU HB (extend_env ρ1 c) (extend_env ρ1' c') as (b & b' & Eb & Eb' & Hb).
  exists b, b'; repeat split; auto; eval_con.
Qed.

Lemma ft_fn_sub : forall Γ Δ σ A M B i, SSub Γ σ Δ -> STy Δ A (a_typ i) -> STy (A :: Δ) M B ->
  SEq Γ {{{ (λ A M)[σ] }}} {{{ λ A[σ] M[q σ] }}} {{{ (Π A B)[σ] }}}.
Proof.
  intros Γ Δ σ A M B i Hσ HA HM. split; [apply Hσ|]. intros ρ ρ' Hρ.
  inst Hσ ρ ρ' as (ρ1 & ρ1' & E1 & E1' & H1).
  instU HA ρ1 ρ1' as (a & a' & Ea & Ea' & Ha).
  assert (Ht : TyEq (d_pi a ρ1 B) (d_pi a' ρ1' B)).
  { apply TyEq_pi; eauto using TyL_TyEq. intros c c' Hc.
    inst HM (extend_env ρ1 c) (extend_env ρ1' c') as (b & b' & m & m' & Eb & Eb' & Htb & Em & Em' & Hm). eauto. }
  exists (d_pi a ρ1 B), (d_pi a' ρ1' B), (d_fn ρ1 M), (d_fn ρ' {{{ M[q σ] }}}); repeat split; try eval_con; auto.
  eapply El_pi_intro; eauto. intros c c' Hc.
  inst HM (extend_env ρ1 c) (extend_env ρ1' c') as (b & b' & m & m' & Eb & Eb' & Htb & Em & Em' & Hm).
  exists b, m, m'; repeat split; auto; eval_con.
Qed.

Lemma ft_app_sub : forall Γ Δ σ A B M N i, SSub Γ σ Δ -> STy Δ A (a_typ i) -> STy (A :: Δ) B (a_typ i) ->
  STy Δ M (a_pi A B) -> STy Δ N A -> SEq Γ {{{ (M N)[σ] }}} {{{ M[σ] N[σ] }}} {{{ B[σ,,N[σ]] }}}.
Proof.
  intros. pose proof (ft_exp_sub_cong _ _ _ _ _ _ _ (ft_app _ _ _ _ _ _ H0 H1 H2 H3) H) as H4. by_eval H4.
Qed.

Lemma ft_pi_beta : forall Γ A B M N i, STy Γ A (a_typ i) -> STy (A :: Γ) B (a_typ i) ->
  STy (A :: Γ) M B -> STy Γ N A -> SEq Γ {{{ (λ A M) N }}} {{{ M[Id,,N] }}} {{{ B[Id,,N] }}}.
Proof.
  intros. pose proof (ft_app _ _ _ _ _ _ H H0 (ft_fn _ _ _ _ _ H H1) H2) as H3. by_eval H3.
Qed.

Lemma ft_pi_eta : forall Γ A B M i, STy Γ A (a_typ i) -> STy (A :: Γ) B (a_typ i) ->
  STy Γ M (a_pi A B) -> SEq Γ M {{{ λ A (M[Wk] #0) }}} (a_pi A B).
Proof.
  intros Γ A B M i HA HB HM. split; [apply HA|]. intros ρ ρ' Hρ.
  inst HM ρ ρ' as (p & p' & m & m' & Ep & Ep' & Htp & Em & Em' & Hm). inv_evals.
  eexists; eexists; exists m, (d_fn ρ' {{{ M[Wk] #0 }}}); repeat split; try eval_con; auto.
  eapply El_pi_intro; eauto. intros c c' Hc.
  destruct (El_pi_elim _ _ _ _ _ _ _ _ Htp Hm Hc) as (b & r & r' & Eb & Er & Er' & Hr).
  exists b, r, r'; repeat split; auto; eval_con.
Qed.

(* ===== FT5 ===== *)

Lemma El_sigma_intro : forall a ρ B t p p' x x' y y' b, TyEq (d_sigma a ρ B) t ->
  eval_fst p x -> eval_fst p' x' -> El a x x' -> eval_snd p y -> eval_snd p' y' -> eval_exp B (extend_env ρ x) b -> El b y y' ->
  El (d_sigma a ρ B) p p'.
Proof. intros. apply (El_sigma _ _ _ _ _ _ H). exists x, x', y, y', b; repeat split; auto. Qed.

Lemma El_sigma_elim : forall a ρ B t p p', TyEq (d_sigma a ρ B) t -> El (d_sigma a ρ B) p p' ->
  exists x x' y y' b, eval_fst p x /\ eval_fst p' x' /\ El a x x' /\
     eval_snd p y /\ eval_snd p' y' /\ eval_exp B (extend_env ρ x) b /\ El b y y'.
Proof. intros. rewrite (El_sigma _ _ _ _ _ _ H) in H0; auto. Qed.

Lemma ft_sigma_cong : forall Γ A A' B B' i, STy Γ A (a_typ i) -> SEq Γ A A' (a_typ i) -> SEq (A :: Γ) B B' (a_typ i) ->
  SEq Γ (a_sigma A B) (a_sigma A' B') (a_typ i).
Proof.
  intros Γ A A' B B' i HA HAA HBB. apply SEq_univ_intro; [apply HA|]. intros ρ ρ' Hρ.
  instU HA ρ ρ' as (a & a2 & Ea & Ea2 & Ha).
  instU HAA ρ ρ' as (a0 & a' & Ea0 & Ea' & Ha'). dets.
  do 2 eexists; split; [eval_con|split; [eval_con|]].
  apply TyL_sigma; auto. intros c c' Hc.
  instU HBB (extend_env ρ c) (extend_env ρ' c') as (b & b' & Eb & Eb' & Hb). eauto.
Qed.

Lemma ft_sigma : forall Γ A B i, STy Γ A (a_typ i) -> STy (A :: Γ) B (a_typ i) -> STy Γ (a_sigma A B) (a_typ i).
Proof. intros. apply ft_sigma_cong; auto. Qed.

Lemma TyL_sigma_sem : forall Γ A B i ρ ρ' a a', STy Γ A (a_typ i) -> STy (A :: Γ) B (a_typ i) -> CtxRel Γ ρ ρ' ->
  eval_exp A ρ a -> eval_exp A ρ' a' -> TyL i (d_sigma a ρ B) (d_sigma a' ρ' B).
Proof.
  intros Γ A B i ρ ρ' a a' HA HB Hρ Ea Ea'.
  instU HA ρ ρ' as (a0 & a0' & Ea0 & Ea0' & Ha). dets.
  apply TyL_sigma; auto. intros c c' Hc.
  instU HB (extend_env ρ c) (extend_env ρ' c') as (b & b' & Eb & Eb' & Hb). eauto.
Qed.

Lemma ft_pair_cong : forall Γ A A' B B' M M' N N' i, STy Γ A (a_typ i) -> SEq Γ A A' (a_typ i) -> SEq (A :: Γ) B B' (a_typ i) ->
  SEq Γ M M' A -> SEq Γ N N' {{{ B[Id,,M] }}} ->
  SEq Γ {{{ ⟨ M : A ; N : B ⟩ }}} {{{ ⟨ M' : A' ; N' : B' ⟩ }}} (a_sigma A B).
Proof.
  intros Γ A A' B B' M M' N N' i HA HAA HBB HM HN. split; [apply HA|]. intros ρ ρ' Hρ.
  pose proof (SEq_refl_l _ _ _ _ HBB) as HB.
  inst HM ρ ρ' as (a & a' & m & m' & Ea & Ea' & Hta & Em & Em' & Hm).
  assert (Ht : TyL i (d_sigma a ρ B) (d_sigma a' ρ' B)) by (apply (TyL_sigma_sem Γ A B); auto).
  inst HN ρ ρ' as (b & b' & n & n' & Eb & Eb' & Htb & En & En' & Hn). inv_evals. dets.
  do 4 eexists; repeat split; try eval_con; eauto using TyL_TyEq.
  eapply El_sigma_intro; eauto using TyL_TyEq; eval_con.
Qed.

Lemma ft_pair : forall Γ A B M N i, STy Γ A (a_typ i) -> STy (A :: Γ) B (a_typ i) ->
  STy Γ M A -> STy Γ N {{{ B[Id,,M] }}} -> STy Γ {{{ ⟨ M : A ; N : B ⟩ }}} (a_sigma A B).
Proof. intros. eapply ft_pair_cong; eauto. Qed.

Lemma ft_fst_cong : forall Γ A B M M' i, STy Γ A (a_typ i) -> STy (A :: Γ) B (a_typ i) ->
  SEq Γ M M' (a_sigma A B) -> SEq Γ (a_fst M) (a_fst M') A.
Proof.
  intros Γ A B M M' i HA HB HM. split; [apply HA|]. intros ρ ρ' Hρ.
  inst HM ρ ρ' as (p & p' & m & m' & Ep & Ep' & Htp & Em & Em' & Hm). inv_evals.
  destruct (El_sigma_elim _ _ _ _ _ _ Htp Hm) as (x & x' & y & y' & b & Ex & Ex' & Hx & Ey & Ey' & Eb & Hy).
  instU HA ρ ρ' as (a1 & a1' & Ea1 & Ea1' & Ha). dets.
  do 4 eexists; repeat split; try eval_con; eauto using TyL_TyEq.
Qed.

Lemma ft_fst : forall Γ A B M i, STy Γ A (a_typ i) -> STy (A :: Γ) B (a_typ i) ->
  STy Γ M (a_sigma A B) -> STy Γ (a_fst M) A.
Proof. intros. eapply ft_fst_cong; eauto. Qed.

Lemma ft_snd_cong : forall Γ A B M M' i, STy Γ A (a_typ i) -> STy (A :: Γ) B (a_typ i) ->
  SEq Γ M M' (a_sigma A B) -> SEq Γ (a_snd M) (a_snd M') {{{ B[Id,,fst M] }}}.
Proof.
  intros Γ A B M M' i HA HB HM. split; [apply HA|]. intros ρ ρ' Hρ.
  inst HM ρ ρ' as (p & p' & m & m' & Ep & Ep' & Htp & Em & Em' & Hm). inv_evals.
  destruct (El_sigma_elim _ _ _ _ _ _ Htp Hm) as (x & x' & y & y' & b & Ex & Ex' & Hx & Ey & Ey' & Eb & Hy).
  pose proof (SEq_refl_l _ _ _ _ HM) as HMl.
  inst HMl ρ ρ' as (q1 & q1' & m1 & m0 & Eq1 & Eq1' & Htq & Em1 & Em0 & Hm0). inv_evals. dets.
  destruct (El_sigma_elim _ _ _ _ _ _ Htq Hm0) as (x1 & x0 & y1 & y0 & b1 & Ex1 & Ex0 & Hx0 & Ey1 & Ey0 & Eb1 & Hy0). dets.
  instU HA ρ ρ' as (aA & aA' & EaA & EaA' & HaA). dets.
  instU HB (extend_env ρ x) (extend_env ρ' x0) as (b2 & b0 & Eb2 & Eb0 & Hb). dets.
  do 4 eexists; repeat split; try eval_con; eauto using TyL_TyEq.
Qed.

Lemma ft_snd : forall Γ A B M i, STy Γ A (a_typ i) -> STy (A :: Γ) B (a_typ i) ->
  STy Γ M (a_sigma A B) -> STy Γ (a_snd M) {{{ B[Id,,fst M] }}}.
Proof. intros. eapply ft_snd_cong; eauto. Qed.

Lemma ft_sigma_sub : forall Γ Δ σ A B i, SSub Γ σ Δ -> STy Δ A (a_typ i) -> STy (A :: Δ) B (a_typ i) ->
  SEq Γ {{{ (Σ A B)[σ] }}} {{{ Σ A[σ] B[q σ] }}} (a_typ i).
Proof.
  intros Γ Δ σ A B i Hσ HA HB. apply SEq_univ_intro; [apply Hσ|]. intros ρ ρ' Hρ.
  inst Hσ ρ ρ' as (ρ1 & ρ1' & E1 & E1' & H1).
  instU HA ρ1 ρ1' as (a & a' & Ea & Ea' & Ha).
  do 2 eexists; split; [eval_con|split; [eval_con|]].
  apply TyL_sigma; auto. intros c c' Hc.
  instU HB (extend_env ρ1 c) (extend_env ρ1' c') as (b & b' & Eb & Eb' & Hb).
  exists b, b'; repeat split; auto; eval_con.
Qed.

Lemma ft_pair_sub : forall Γ Δ σ A B M N i, SSub Γ σ Δ -> STy Δ A (a_typ i) -> STy (A :: Δ) B (a_typ i) ->
  STy Δ M A -> STy Δ N {{{ B[Id,,M] }}} ->
  SEq Γ {{{ ⟨ M : A ; N : B ⟩[σ] }}} {{{ ⟨ M[σ] : A[σ] ; N[σ] : B[q σ] ⟩ }}} {{{ (Σ A B)[σ] }}}.
Proof.
  intros. pose proof (ft_exp_sub_cong _ _ _ _ _ _ _ (ft_pair _ _ _ _ _ _ H0 H1 H2 H3) H) as H4. by_eval H4.
Qed.

Lemma ft_fst_sub : forall Γ Δ σ A B M i, SSub Γ σ Δ -> STy Δ A (a_typ i) -> STy (A :: Δ) B (a_typ i) ->
  STy Δ M (a_sigma A B) -> SEq Γ {{{ (fst M)[σ] }}} {{{ fst (M[σ]) }}} {{{ A[σ] }}}.
Proof.
  intros. pose proof (ft_exp_sub_cong _ _ _ _ _ _ _ (ft_fst _ _ _ _ _ H0 H1 H2) H) as H4. by_eval H4.
Qed.

Lemma ft_snd_sub : forall Γ Δ σ A B M i, SSub Γ σ Δ -> STy Δ A (a_typ i) -> STy (A :: Δ) B (a_typ i) ->
  STy Δ M (a_sigma A B) -> SEq Γ {{{ (snd M)[σ] }}} {{{ snd (M[σ]) }}} {{{ B[σ,,fst (M[σ])] }}}.
Proof.
  intros. pose proof (ft_exp_sub_cong _ _ _ _ _ _ _ (ft_snd _ _ _ _ _ H0 H1 H2) H) as H4. by_eval H4.
Qed.

Lemma ft_fst_beta : forall Γ A B M N i, STy Γ A (a_typ i) -> STy (A :: Γ) B (a_typ i) ->
  STy Γ M A -> STy Γ N {{{ B[Id,,M] }}} -> SEq Γ {{{ fst (⟨ M : A ; N : B ⟩) }}} M A.
Proof.
  intros. pose proof (ft_fst _ _ _ _ _ H H0 (ft_pair _ _ _ _ _ _ H H0 H1 H2)) as H3. by_eval H3.
Qed.

Lemma ft_snd_beta : forall Γ A B M N i, STy Γ A (a_typ i) -> STy (A :: Γ) B (a_typ i) ->
  STy Γ M A -> STy Γ N {{{ B[Id,,M] }}} -> SEq Γ {{{ snd (⟨ M : A ; N : B ⟩) }}} N {{{ B[Id,,M] }}}.
Proof.
  intros. pose proof (ft_snd _ _ _ _ _ H H0 (ft_pair _ _ _ _ _ _ H H0 H1 H2)) as H3. by_eval H3.
Qed.

Lemma ft_sigma_eta : forall Γ A B M i, STy Γ A (a_typ i) -> STy (A :: Γ) B (a_typ i) ->
  STy Γ M (a_sigma A B) -> SEq Γ M {{{ ⟨ fst M : A ; snd M : B ⟩ }}} (a_sigma A B).
Proof.
  intros Γ A B M i HA HB HM. split; [apply HA|]. intros ρ ρ' Hρ.
  inst HM ρ ρ' as (p & p' & m & m' & Ep & Ep' & Htp & Em & Em' & Hm). inv_evals.
  destruct (El_sigma_elim _ _ _ _ _ _ Htp Hm) as (x & x' & y & y' & b & Ex & Ex' & Hx & Ey & Ey' & Eb & Hy).
  eexists; eexists; exists m, (d_pair x' y'); repeat split; try eval_con; auto.
  eapply El_sigma_intro; eauto; constructor.
Qed.

(* ===== FT6 ===== *)

Lemma El_eq_intro : forall a m1 m2 t x y, TyEq (d_eq a m1 m2) t -> per_eq (El a) m1 m2 x y -> El (d_eq a m1 m2) x y.
Proof. intros. apply (El_eq _ _ _ _ _ _ H); auto. Qed.
Lemma El_eq_elim : forall a m1 m2 t x y, TyEq (d_eq a m1 m2) t -> El (d_eq a m1 m2) x y -> per_eq (El a) m1 m2 x y.
Proof. intros. apply (El_eq _ _ _ _ _ _ H); auto. Qed.

Lemma ft_eq_cong : forall Γ A A' M M' N N' i, SEq Γ A A' (a_typ i) -> SEq Γ M M' A -> SEq Γ N N' A ->
  SEq Γ (a_eq A M N) (a_eq A' M' N') (a_typ i).
Proof.
  intros Γ A A' M M' N N' i HAA HM HN. apply SEq_univ_intro; [apply HAA|]. intros ρ ρ' Hρ.
  instU HAA ρ ρ' as (a & a' & Ea & Ea' & Ha).
  inst HM ρ ρ' as (aM & aM' & m & m' & EaM & EaM' & HtM & Em & Em' & Hm).
  inst HN ρ ρ' as (aN & aN' & n & n' & EaN & EaN' & HtN & En & En' & Hn). dets.
  do 2 eexists; split; [eval_con|split; [eval_con|]].
  apply TyL_eq; auto.
Qed.

Lemma ft_eq : forall Γ A M N i, STy Γ A (a_typ i) -> STy Γ M A -> STy Γ N A -> STy Γ (a_eq A M N) (a_typ i).
Proof. intros. apply ft_eq_cong; auto. Qed.

Lemma ft_refl_cong : forall Γ A A' M M' i, SEq Γ A A' (a_typ i) -> SEq Γ M M' A ->
  SEq Γ (a_refl A M) (a_refl A' M') (a_eq A M M).
Proof.
  intros Γ A A' M M' i HAA HM. split; [apply HAA|]. intros ρ ρ' Hρ.
  pose proof (SEq_refl_l _ _ _ _ HAA) as HA. pose proof (SEq_refl_l _ _ _ _ HM) as HMl.
  instU HA ρ ρ' as (a & a2 & Ea & Ea2 & Ha).
  inst HM ρ ρ' as (aM & aM' & m & m' & EaM & EaM' & HtM & Em & Em' & Hm).
  inst HMl ρ ρ' as (aL & aL' & m1 & m0 & EaL & EaL' & HtL & Em1 & Em0 & Hm0). dets.
  assert (Ht : TyL i (d_eq a m m) (d_eq a2 m0 m0)) by (apply TyL_eq; auto).
  do 4 eexists; repeat split; try eval_con; eauto using TyL_TyEq.
  eapply El_eq_intro; eauto using TyL_TyEq. constructor; eauto.
Qed.

Lemma ft_refl : forall Γ A M i, STy Γ A (a_typ i) -> STy Γ M A -> STy Γ (a_refl A M) (a_eq A M M).
Proof. intros. eapply ft_refl_cong; eauto. Qed.

Lemma ft_eq_sub : forall Γ Δ σ A M N i, SSub Γ σ Δ -> STy Δ A (a_typ i) -> STy Δ M A -> STy Δ N A ->
  SEq Γ {{{ (Eq A M N)[σ] }}} {{{ Eq A[σ] M[σ] N[σ] }}} (a_typ i).
Proof.
  intros. pose proof (ft_exp_sub_cong _ _ _ _ _ _ _ (ft_eq _ _ _ _ _ H0 H1 H2) H) as H4. by_eval H4.
Qed.

Lemma ft_refl_sub : forall Γ Δ σ A M i, SSub Γ σ Δ -> STy Δ A (a_typ i) -> STy Δ M A ->
  SEq Γ {{{ (refl A M)[σ] }}} {{{ refl A[σ] M[σ] }}} {{{ (Eq A M M)[σ] }}}.
Proof.
  intros. pose proof (ft_exp_sub_cong _ _ _ _ _ _ _ (ft_refl _ _ _ _ H0 H1) H) as H4. by_eval H4.
Qed.

Lemma eqrec_rel : forall a a' B BR ρ B' BR' ρ' m1 m1' m2 m2',
  TyEq a a' -> El a m1 m1' -> El a m2 m2' ->
  (forall x1 x1' x2 x2' e e', El a x1 x1' -> El a x2 x2' -> per_eq (El a) x1 x2 e e' ->
     exists b b', eval_exp B (extend_env (extend_env (extend_env ρ x1) x2) e) b /\
       eval_exp B' (extend_env (extend_env (extend_env ρ' x1') x2') e') b' /\ TyEq b b') ->
  (forall c c', El a c c' -> exists br br' b, eval_exp BR (extend_env ρ c) br /\ eval_exp BR' (extend_env ρ' c') br' /\
     eval_exp B (extend_env (extend_env (extend_env ρ c) c) (d_refl c)) b /\ El b br br') ->
  forall n n', per_eq (El a) m1 m2 n n' ->
  exists r r' b, eval_eqrec a B BR m1 m2 n ρ r /\ eval_eqrec a' B' BR' m1' m2' n' ρ' r' /\
    eval_exp B (extend_env (extend_env (extend_env ρ m1) m2) n) b /\ El b r r'.
Proof.
  intros a a' B BR ρ B' BR' ρ' m1 m1' m2 m2' Ha H1 H2 HB HBR n n' Hn.
  destruct Hn as [c c' Hc1 Hc2 Hc | c0 c0' u u' Hu].
  - destruct (HBR c c' Hc) as (br & br' & b0 & Ebr & Ebr' & Eb0 & Hbr).
    destruct (HB m1 c' m2 c' (d_refl c) (d_refl c')) as (b1 & b1' & Eb1 & Eb1' & Hb1);
      [eauto using El_trans|eauto using El_trans|constructor; auto|].
    destruct (HB c c' c c' (d_refl c) (d_refl c')) as (b2 & b2' & Eb2 & Eb2' & Hb2);
      [auto|auto|constructor; eauto|].
    dets.
    exists br, br', b1; repeat split; try (constructor; auto); auto.
    apply (TyEq_El b0); eauto using TyEq_trans.
  - destruct (HB m1 m1' m2 m2' (d_neut c0 u) (d_neut c0' u')) as (b & b' & Eb & Eb' & Htb); auto; [constructor; auto|].
    exists (d_neut b (d_eqrec ρ a B BR m1 m2 u)), (d_neut b' (d_eqrec ρ' a' B' BR' m1' m2' u')), b.
    repeat split; [econstructor; eauto|econstructor; eauto|auto|].
    apply TyEq_bot; auto. intros s.
    destruct (TyEq_top _ _ Ha s) as (A0 & RA0 & RA0').
    destruct (TyEq_El_top _ _ _ _ Ha H1 s) as (M10 & RM10 & RM10').
    destruct (TyEq_El_top _ _ _ _ Ha H2 s) as (M20 & RM20 & RM20').
    assert (Hv : El a (d_neut a (d_var s)) (d_neut a' (d_var s))) by (apply TyEq_bot; auto using per_bot_var).
    assert (Hw : El a (d_neut a (d_var (S s))) (d_neut a' (d_var (S s)))) by (apply TyEq_bot; auto using per_bot_var).
    edestruct (HB _ _ _ _ (d_neut (d_eq a (d_neut a (d_var s)) (d_neut a (d_var (S s)))) (d_var (S (S s))))
                          (d_neut (d_eq a' (d_neut a' (d_var s)) (d_neut a' (d_var (S s)))) (d_var (S (S s)))) Hv Hw)
      as (bB & bB' & EbB & EbB' & HtB); [constructor; apply per_bot_var|].
    destruct (TyEq_top _ _ HtB (S (S (S s)))) as (B0 & RB0 & RB0').
    destruct (HBR _ _ Hv) as (br & br' & bbr & Ebr & Ebr' & Ebbr & Hbr).
    edestruct (HB _ _ _ _ (d_refl (d_neut a (d_var s))) (d_refl (d_neut a' (d_var s))) Hv Hv)
      as (bbr2 & bbr' & Ebbr2 & Ebbr' & Htbr); [constructor; eauto|].
    dets.
    destruct (TyEq_El_top _ _ _ _ Htbr Hbr (S s)) as (BR0 & RBR0 & RBR0').
    destruct (Hu s) as (L & RL & RL').
    exists (ne_eqrec A0 B0 BR0 M10 M20 L); split; econstructor; eauto.
Qed.

Lemma ft_eqrec_cong : forall Γ A A' M1 M1' M2 M2' B B' BR BR' N N' i j,
  STy Γ A (a_typ i) -> STy Γ M1 A -> STy Γ M2 A ->
  SEq Γ A A' (a_typ i) -> SEq Γ M1 M1' A -> SEq Γ M2 M2' A ->
  SEq {{{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}} B B' (a_typ j) ->
  SEq {{{ Γ, A }}} BR BR' {{{ B[Id,,#0,,refl A[Wk] #0] }}} ->
  SEq Γ N N' {{{ Eq A M1 M2 }}} ->
  SEq Γ {{{ eqrec N as Eq A M1 M2 return B | refl -> BR end }}}
        {{{ eqrec N' as Eq A' M1' M2' return B' | refl -> BR' end }}} {{{ B[Id,,M1,,M2,,N] }}}.
Proof.
  intros Γ A A' M1 M1' M2 M2' B B' BR BR' N N' i j HA HM1 HM2 HAA HMM1 HMM2 HBB HBR HN.
  split; [apply HA|]. intros ρ ρ' Hρ.
  pose proof (SEq_refl_l _ _ _ _ HBB) as HB.
  pose proof (SEq_refl_l _ _ _ _ HN) as HNl.
  instU HA ρ ρ' as (a & a2 & Ea & Ea2 & Ha).
  instU HAA ρ ρ' as (a0 & a' & Ea0 & Ea' & Ha'). dets.
  inst HMM1 ρ ρ' as (t1 & t1' & m1 & m1' & Et1 & Et1' & Ht1 & Em1 & Em1' & Hm1).
  inst HMM2 ρ ρ' as (t2 & t2' & m2 & m2' & Et2 & Et2' & Ht2 & Em2 & Em2' & Hm2).
  inst HM1 ρ ρ' as (t3 & t3' & m3 & m10 & Et3 & Et3' & Ht3 & Em3 & Em10 & Hm10).
  inst HM2 ρ ρ' as (t4 & t4' & m4 & m20 & Et4 & Et4' & Ht4 & Em4 & Em20 & Hm20).
  inst HN ρ ρ' as (te & te' & n & n' & Ete & Ete' & Hte & En & En' & Hn).
  inst HNl ρ ρ' as (tf & tf' & n1 & n0 & Etf & Etf' & Htf & En1 & En0 & Hn0).
  inv_evals. dets.
  apply (El_eq_elim _ _ _ _ _ _ Hte) in Hn. apply (El_eq_elim _ _ _ _ _ _ Htf) in Hn0.
  assert (Hmot : forall x1 x1' x2 x2' e e', El a x1 x1' -> El a x2 x2' -> per_eq (El a) x1 x2 e e' ->
     exists b b', eval_exp B (extend_env (extend_env (extend_env ρ x1) x2) e) b /\
       eval_exp B (extend_env (extend_env (extend_env ρ' x1') x2') e') b' /\ TyEq b b').
  { intros x1 x1' x2 x2' e e' Hx1 Hx2 He.
    assert (TyEq (d_eq a x1 x2) (d_eq a2 x1' x2')) by (apply TyL_TyEq with i; apply TyL_eq; auto).
    assert (El (d_eq a x1 x2) e e') by (eapply El_eq_intro; eauto).
    instU HB (extend_env (extend_env (extend_env ρ x1) x2) e) (extend_env (extend_env (extend_env ρ' x1') x2') e')
      as (b & b' & Eb & Eb' & Hb). do 2 eexists; repeat split; eauto using TyL_TyEq. }
  edestruct (eqrec_rel a a' B BR ρ B' BR' ρ' m1 m1' m2 m2') as (r & r' & b & Er & Er' & Eb & Hr);
    [eauto using TyL_TyEq|auto|auto| | |exact Hn|].
  - intros x1 x1' x2 x2' e e' Hx1 Hx2 He.
    assert (TyEq (d_eq a x1 x2) (d_eq a2 x1' x2')) by (apply TyL_TyEq with i; apply TyL_eq; auto).
    assert (El (d_eq a x1 x2) e e') by (eapply El_eq_intro; eauto).
    instU HBB (extend_env (extend_env (extend_env ρ x1) x2) e) (extend_env (extend_env (extend_env ρ' x1') x2') e')
      as (b & b' & Eb & Eb' & Hb). do 2 eexists; repeat split; eauto using TyL_TyEq.
  - intros c c' Hc.
    inst HBR (extend_env ρ c) (extend_env ρ' c') as (b & b' & br & br' & Eb & Eb' & Htb & Ebr & Ebr' & Hbr).
    inv_evals. do 3 eexists; repeat split; eauto.
  - destruct (Hmot m1 m10 m2 m20 n n0) as (b1 & b0 & Eb1 & Eb0 & Htb); auto. dets.
    exists b, b0, r, r'; repeat split; auto; eval_con.
Qed.

Lemma ft_eqrec : forall Γ A M1 M2 B BR N i j,
  STy Γ A (a_typ i) -> STy Γ M1 A -> STy Γ M2 A ->
  STy {{{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}} B (a_typ j) ->
  STy {{{ Γ, A }}} BR {{{ B[Id,,#0,,refl A[Wk] #0] }}} ->
  STy Γ N {{{ Eq A M1 M2 }}} ->
  STy Γ {{{ eqrec N as Eq A M1 M2 return B | refl -> BR end }}} {{{ B[Id,,M1,,M2,,N] }}}.
Proof. intros. eapply ft_eqrec_cong; eauto. Qed.

Lemma ft_eqrec_beta : forall Γ A M B BR i j,
  STy Γ A (a_typ i) -> STy Γ M A ->
  STy {{{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}} B (a_typ j) ->
  STy {{{ Γ, A }}} BR {{{ B[Id,,#0,,refl A[Wk] #0] }}} ->
  SEq Γ {{{ eqrec refl A M as Eq A M M return B | refl -> BR end }}} {{{ BR[Id,,M] }}} {{{ B[Id,,M,,M,,refl A M] }}}.
Proof.
  intros. pose proof (ft_eqrec _ _ _ _ _ _ _ _ _ H H0 H0 H1 H2 (ft_refl _ _ _ _ H H0)) as H3. by_eval H3.
Qed.

Lemma ft_eqrec_sub : forall Γ Δ σ A M1 M2 B BR N i j, SSub Γ σ Δ ->
  STy Δ A (a_typ i) -> STy Δ M1 A -> STy Δ M2 A ->
  STy {{{ Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}} B (a_typ j) ->
  STy {{{ Δ, A }}} BR {{{ B[Id,,#0,,refl A[Wk] #0] }}} ->
  STy Δ N {{{ Eq A M1 M2 }}} ->
  SEq Γ {{{ eqrec N as Eq A M1 M2 return B | refl -> BR end[σ] }}}
        {{{ eqrec N[σ] as Eq A[σ] M1[σ] M2[σ] return B[q (q (q σ))] | refl -> BR[q σ] end }}}
        {{{ B[σ,,M1[σ],,M2[σ],,N[σ]] }}}.
Proof.
  intros Γ Δ σ A M1 M2 B BR N i j Hσ HA HM1 HM2 HB HBR HN.
  split; [apply Hσ|]. intros ρ ρ' Hρ.
  inst Hσ ρ ρ' as (ρ1 & ρ1' & E1 & E1' & H1).
  instU HA ρ1 ρ1' as (a & a' & Ea & Ea' & Ha).
  inst HM1 ρ1 ρ1' as (t1 & t1' & m1 & m1' & Et1 & Et1' & Ht1 & Em1 & Em1' & Hm1).
  inst HM2 ρ1 ρ1' as (t2 & t2' & m2 & m2' & Et2 & Et2' & Ht2 & Em2 & Em2' & Hm2).
  inst HN ρ1 ρ1' as (te & te' & n & n' & Ete & Ete' & Hte & En & En' & Hn).
  inv_evals. dets.
  apply (El_eq_elim _ _ _ _ _ _ Hte) in Hn.
  assert (Hmot : forall x1 x1' x2 x2' e e', El a x1 x1' -> El a x2 x2' -> per_eq (El a) x1 x2 e e' ->
     exists b b', eval_exp B (extend_env (extend_env (extend_env ρ1 x1) x2) e) b /\
       eval_exp B (extend_env (extend_env (extend_env ρ1' x1') x2') e') b' /\ TyEq b b').
  { intros x1 x1' x2 x2' e e' Hx1 Hx2 He.
    assert (TyEq (d_eq a x1 x2) (d_eq a' x1' x2')) by (apply TyL_TyEq with i; apply TyL_eq; auto).
    assert (El (d_eq a x1 x2) e e') by (eapply El_eq_intro; eauto).
    instU HB (extend_env (extend_env (extend_env ρ1 x1) x2) e) (extend_env (extend_env (extend_env ρ1' x1') x2') e')
      as (b & b' & Eb & Eb' & Hb). do 2 eexists; repeat split; eauto using TyL_TyEq. }
  edestruct (eqrec_rel a a' B BR ρ1 {{{ B[q (q (q σ))] }}} {{{ BR[q σ] }}} ρ' m1 m1' m2 m2') as (r & r' & b & Er & Er' & Eb & Hr);
    [eauto using TyL_TyEq|auto|auto| | |exact Hn|].
  - intros x1 x1' x2 x2' e e' Hx1 Hx2 He.
    destruct (Hmot x1 x1' x2 x2' e e') as (b & b' & Eb & Eb' & Hb); auto.
    exists b, b'; repeat split; auto; eval_con.
  - intros c c' Hc.
    inst HBR (extend_env ρ1 c) (extend_env ρ1' c') as (b & b' & br & br' & Eb & Eb' & Htb & Ebr & Ebr' & Hbr).
    inv_evals. do 3 eexists; repeat split; eauto; eval_con.
  - destruct (Hmot m1 m1' m2 m2' n n') as (b1 & b0 & Eb1 & Eb0 & Htb); auto. dets.
    exists b, b0, r, r'; repeat split; auto; eval_con.
Qed.

(* ===== FT7 ===== *)

Lemma ft_subtyp_refl : forall Γ M M' i, STy Γ M' (a_typ i) -> SEq Γ M M' (a_typ i) -> SSubtyp Γ M M'.
Proof.
  intros Γ M M' i HM' HMM. split; [apply HM'|]. intros ρ ρ' Hρ.
  pose proof (SEq_refl_l _ _ _ _ HMM) as HM.
  instU HM ρ ρ' as (a & a' & Ea & Ea' & Ha).
  instU HM' ρ ρ' as (b & b' & Eb & Eb' & Hb).
  instU HMM ρ ρ as (a0 & b0 & Ea0 & Eb0 & Hab). dets.
  exists a, a', b, b'; repeat split; eauto using TyL_TyEq.
  intros x y Hxy. apply (TyEq_El a); eauto using TyL_TyEq.
Qed.

Lemma ft_subtyp_trans : forall Γ M M' M'', SSubtyp Γ M M' -> SSubtyp Γ M' M'' -> SSubtyp Γ M M''.
Proof.
  intros Γ M M' M'' H1 H2. split; [apply H1|]. intros ρ ρ' Hρ.
  inst H1 ρ ρ' as (a & a' & b & b' & Ea & Ea' & Ha & Eb & Eb' & Hb & Hab).
  inst H2 ρ ρ' as (b0 & b0' & c & c' & Eb0 & Eb0' & Hb0 & Ec & Ec' & Hc & Hbc). dets.
  exists a, a', c, c'; repeat split; auto.
Qed.

Lemma ft_subtyp_univ : forall Γ i j, VCtx Γ -> i < j -> SSubtyp Γ (a_typ i) (a_typ j).
Proof.
  intros Γ i j HΓ Hij. split; auto. intros ρ ρ' Hρ.
  exists (d_univ i), (d_univ i), (d_univ j), (d_univ j); repeat split; try constructor.
  - apply TyL_TyEq with (S i); apply TyL_univ; lia.
  - apply TyL_TyEq with (S j); apply TyL_univ; lia.
  - intros x y Hxy. apply El_univ in Hxy. apply El_univ. eapply TyL_cumu; eauto; lia.
Qed.

Lemma ft_subtyp_pi : forall Γ A A' B B' i, STy Γ A (a_typ i) -> STy Γ A' (a_typ i) -> SEq Γ A A' (a_typ i) ->
  STy (A :: Γ) B (a_typ i) -> STy (A' :: Γ) B' (a_typ i) -> SSubtyp (A' :: Γ) B B' ->
  SSubtyp Γ (a_pi A B) (a_pi A' B').
Proof.
  intros Γ A A' B B' i HA HA' HAA HB HB' Hs. split; [apply HA|]. intros ρ ρ' Hρ.
  pose proof (ft_pi _ _ _ _ HA HB) as HP. pose proof (ft_pi _ _ _ _ HA' HB') as HP'.
  instU HP ρ ρ' as (p & p' & Ep & Ep' & Hp).
  instU HP' ρ ρ' as (pq & pq' & Epq & Epq' & Hq).
  instU HAA ρ ρ as (a & a3 & Ea & Ea3 & Haa).
  instU HA' ρ ρ' as (a4 & a3' & Ea4 & Ea3' & Ha3). dets.
  pose proof (TyL_TyEq _ _ _ Hp) as Htp. pose proof (TyL_TyEq _ _ _ Hq) as Htq.
  inv_evals. dets.
  do 4 eexists; repeat split; try eval_con; eauto.
  intros f f' Hf. eapply El_pi_intro; eauto. intros c c' Hc.
  assert (Hc0 : El a c c') by (apply (TyEq_El a3); eauto using TyL_TyEq).
  destruct (El_pi_elim _ _ _ _ _ _ _ _ Htp Hf Hc0) as (b & r & r' & Eb & Er & Er' & Hr).
  inst Hs (extend_env ρ c) (extend_env ρ' c') as (b1 & b1' & b2 & b2' & Eb1 & Eb1' & Hb1 & Eb2 & Eb2' & Hb2 & Hinc).
  dets. exists b2, r, r'; repeat split; auto.
Qed.

Lemma ft_subtyp_sigma : forall Γ A A' B B' i, STy Γ A (a_typ i) -> STy Γ A' (a_typ i) -> SEq Γ A A' (a_typ i) ->
  STy (A :: Γ) B (a_typ i) -> STy (A' :: Γ) B' (a_typ i) -> SSubtyp (A' :: Γ) B B' ->
  SSubtyp Γ (a_sigma A B) (a_sigma A' B').
Proof.
  intros Γ A A' B B' i HA HA' HAA HB HB' Hs. split; [apply HA|]. intros ρ ρ' Hρ.
  pose proof (ft_sigma _ _ _ _ HA HB) as HP. pose proof (ft_sigma _ _ _ _ HA' HB') as HP'.
  instU HP ρ ρ' as (p & p' & Ep & Ep' & Hp).
  instU HP' ρ ρ' as (pq & pq' & Epq & Epq' & Hq).
  instU HAA ρ ρ as (a & a3 & Ea & Ea3 & Haa).
  instU HA' ρ ρ' as (a4 & a3' & Ea4 & Ea3' & Ha3). dets.
  pose proof (TyL_TyEq _ _ _ Hp) as Htp. pose proof (TyL_TyEq _ _ _ Hq) as Htq.
  inv_evals. dets.
  do 4 eexists; repeat split; try eval_con; eauto.
  intros f f' Hf.
  destruct (El_sigma_elim _ _ _ _ _ _ Htp Hf) as (x & x' & y & y' & b & Ex & Ex' & Hx & Ey & Ey' & Eb & Hy).
  assert (Hx3 : El a3 x x') by (apply (TyEq_El a); eauto using TyL_TyEq).
  inst Hs (extend_env ρ x) (extend_env ρ' x') as (b1 & b1' & b2 & b2' & Eb1 & Eb1' & Hb1 & Eb2 & Eb2' & Hb2 & Hinc).
  dets. eapply El_sigma_intro; eauto.
Qed.

(* ===== FT ===== *)

Scheme wf_ctx_mut := Induction for wf_ctx Sort Prop
with wf_ctx_sub_mut := Induction for wf_ctx_sub Sort Prop
with wf_exp_mut := Induction for wf_exp Sort Prop
with wf_sub_mut := Induction for wf_sub Sort Prop
with wf_exp_eq_mut := Induction for wf_exp_eq Sort Prop
with wf_sub_eq_mut := Induction for wf_sub_eq Sort Prop
with wf_subtyp_mut := Induction for wf_subtyp Sort Prop.

Combined Scheme syn_mut from wf_ctx_mut, wf_ctx_sub_mut, wf_exp_mut, wf_sub_mut, wf_exp_eq_mut, wf_sub_eq_mut, wf_subtyp_mut.

Theorem fundamental :
  (forall Γ, wf_ctx Γ -> VCtx Γ) /\
  (forall Γ Δ, wf_ctx_sub Γ Δ -> SCtxSub Γ Δ) /\
  (forall Γ A M, wf_exp Γ A M -> STy Γ M A) /\
  (forall Γ Δ σ, wf_sub Γ Δ σ -> SSub Γ σ Δ) /\
  (forall Γ A M M', wf_exp_eq Γ A M M' -> SEq Γ M M' A) /\
  (forall Γ Δ σ σ', wf_sub_eq Γ Δ σ σ' -> SSubEq Γ σ σ' Δ) /\
  (forall Γ A A', wf_subtyp Γ A A' -> SSubtyp Γ A A').
Proof.
  apply syn_mut; intros;
  first
  [ exact ft_ctx_empty
  | exact ft_ctx_sub_empty
  | solve [eapply ft_ctx_extend; eauto]
  | solve [eapply ft_ctx_sub_extend; eauto]
  | solve [eapply ft_typ; eauto]
  | solve [eapply ft_nat; eauto]
  | solve [eapply ft_zero; eauto]
  | solve [eapply ft_succ_cong; eauto]
  | solve [eapply ft_natrec; eauto]
  | solve [eapply ft_pi; eauto]
  | solve [eapply ft_fn; eauto]
  | solve [eapply ft_app; eauto]
  | solve [eapply ft_sigma; eauto]
  | solve [eapply ft_pair; eauto]
  | solve [eapply ft_fst; eauto]
  | solve [eapply ft_snd; eauto]
  | solve [eapply ft_var; eauto]
  | solve [eapply ft_eq; eauto]
  | solve [eapply ft_refl; eauto]
  | solve [eapply ft_eqrec; eauto]
  | solve [eapply ft_exp_sub_cong; eauto]
  | solve [eapply ft_sub_id; eauto]
  | solve [eapply ft_sub_weaken; eauto]
  | solve [eapply ft_sub_compose; eauto]
  | solve [eapply ft_sub_extend; eauto]
  | solve [eapply ft_sub_subtyp; eauto]
  | solve [eapply ft_typ_sub; eauto]
  | solve [eapply ft_nat_sub; eauto]
  | solve [eapply ft_zero_sub; eauto]
  | solve [eapply ft_succ_sub; eauto]
  | solve [eapply ft_natrec_cong; eauto]
  | solve [eapply ft_natrec_sub; eauto]
  | solve [eapply ft_nat_beta_zero; eauto]
  | solve [eapply ft_nat_beta_succ; eauto]
  | solve [eapply ft_pi_sub; eauto]
  | solve [eapply ft_pi_cong; eauto]
  | solve [eapply ft_fn_cong; eauto]
  | solve [eapply ft_fn_sub; eauto]
  | solve [eapply ft_app_cong; eauto]
  | solve [eapply ft_app_sub; eauto]
  | solve [eapply ft_pi_beta; eauto]
  | solve [eapply ft_pi_eta; eauto]
  | solve [eapply ft_sigma_sub; eauto]
  | solve [eapply ft_sigma_cong; eauto]
  | solve [eapply ft_pair_cong; eauto]
  | solve [eapply ft_pair_sub; eauto]
  | solve [eapply ft_fst_cong; eauto]
  | solve [eapply ft_fst_sub; eauto]
  | solve [eapply ft_snd_cong; eauto]
  | solve [eapply ft_snd_sub; eauto]
  | solve [eapply ft_fst_beta; eauto]
  | solve [eapply ft_snd_beta; eauto]
  | solve [eapply ft_sigma_eta; eauto]
  | solve [eapply ft_eq_sub; eauto]
  | solve [eapply ft_refl_sub; eauto]
  | solve [eapply ft_eqrec_sub; eauto]
  | solve [eapply ft_eq_cong; eauto]
  | solve [eapply ft_refl_cong; eauto]
  | solve [eapply ft_eqrec_cong; eauto]
  | solve [eapply ft_eqrec_beta; eauto]
  | solve [eapply ft_var_0_sub; eauto]
  | solve [eapply ft_var_S_sub; eauto]
  | solve [eapply ft_var_weaken; eauto]
  | solve [eapply ft_sub_id_exp; eauto]
  | solve [eapply ft_sub_compose_exp; eauto]
  | solve [eapply SEq_sym; eauto]
  | solve [eapply SEq_trans; eauto]
  | solve [eapply ft_sub_eq_id_compose_right; eauto]
  | solve [eapply ft_sub_eq_id_compose_left; eauto]
  | solve [eapply ft_sub_eq_compose_assoc; eauto]
  | solve [eapply ft_sub_eq_extend_compose; eauto]
  | solve [eapply ft_sub_eq_p_extend; eauto]
  | solve [eapply ft_sub_eq_extend; eauto]
  | solve [eapply SSubEq_sym; eauto]
  | solve [eapply SSubEq_trans; eauto]
  | solve [eapply ft_subtyp_refl; eauto]
  | solve [eapply ft_subtyp_trans; eauto]
  | solve [eapply ft_subtyp_univ; eauto]
  | solve [eapply ft_subtyp_pi; eauto]
  | solve [eapply ft_subtyp_sigma; eauto]
  | solve [eapply ft_exp_eq_subtyp; eauto]
  | idtac ].


Qed.

(* ===== Final ===== *)
Lemma initial_env_ok : forall Γ, VCtx Γ -> exists ρ, initial_env Γ ρ /\ CtxRel Γ ρ ρ.
Proof.
  induction Γ as [|A Γ IH]; intros HΓ.
  - exists empty_env; split; [constructor|exact I].
  - destruct HΓ as (HΓ & HA). destruct (IH HΓ) as (ρ & Hi & Hρ).
    destruct (HA _ _ Hρ) as (a & a' & Ea & Ea' & Ht). dets.
    exists (extend_env ρ (d_neut a (d_var (length Γ)))). split.
    + constructor; auto.
    + eapply CtxRel_cons; eauto. apply TyEq_bot; auto using per_bot_var.
Qed.

Theorem completeness : forall {Γ M M' A},
  {{ Γ ⊢ M ≈ M' : A }} ->
  exists W, nbe Γ M A W /\ nbe Γ M' A W.
Proof.
  intros Γ M M' A H.
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 fundamental)))) _ _ _ _ H) as Hs.
  destruct Hs as (HΓ & Hs).
  destruct (initial_env_ok _ HΓ) as (ρ & Hi & Hρ).
  destruct (Hs _ _ Hρ) as (a & a' & m & m' & Ea & Ea' & Ht & Em & Em' & Hm). dets.
  destruct (TyEq_El_top _ _ _ _ Ht Hm (length Γ)) as (W & HW & HW').
  exists W; split; econstructor; eauto.
Qed.
