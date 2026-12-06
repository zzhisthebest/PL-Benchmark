Require Import SSTS CD Reduction.
Require L.
From Stdlib Require Import List Lia Arith Relations.
Import ListNotations.
Import L (term, var, app, lam).

(* ---------- de Bruijn substitution ---------- *)

Definition up_ren (xi : nat -> nat) : nat -> nat :=
  fun x => match x with 0 => 0 | S x => S (xi x) end.

Fixpoint ren (xi : nat -> nat) (M : term) : term :=
  match M with
  | var x => var (xi x)
  | app M N => app (ren xi M) (ren xi N)
  | lam M => lam (ren (up_ren xi) M)
  end.

Definition up (sigma : nat -> term) : nat -> term :=
  fun x => match x with 0 => var 0 | S x => ren S (sigma x) end.

Fixpoint subst (sigma : nat -> term) (M : term) : term :=
  match M with
  | var x => sigma x
  | app M N => app (subst sigma M) (subst sigma N)
  | lam M => lam (subst (up sigma) M)
  end.

Definition scons (N : term) (sigma : nat -> term) : nat -> term :=
  fun x => match x with 0 => N | S x => sigma x end.

Definition beta (P N : term) : term := subst (scons N var) P.

Lemma ren_ext M : forall xi zeta, (forall x, xi x = zeta x) -> ren xi M = ren zeta M.
Proof.
  induction M; intros xi zeta H; simpl; f_equal; auto.
  apply IHM. intros [|x]; simpl; auto.
Qed.

Lemma ren_ren M : forall xi zeta, ren zeta (ren xi M) = ren (fun x => zeta (xi x)) M.
Proof.
  induction M; intros xi zeta; simpl; f_equal; auto.
  rewrite IHM. apply ren_ext. intros [|x]; reflexivity.
Qed.

Lemma ren_id M : ren (fun x => x) M = M.
Proof.
  induction M; simpl; f_equal; auto.
  rewrite <- IHM at 2. apply ren_ext. intros [|x]; reflexivity.
Qed.

Lemma subst_ext M : forall sigma tau, (forall x, sigma x = tau x) -> subst sigma M = subst tau M.
Proof.
  induction M; intros sigma tau H; simpl; f_equal; auto.
  apply IHM. intros [|x]; simpl; rewrite ?H; auto.
Qed.

Lemma ren_subst M : forall xi sigma, subst sigma (ren xi M) = subst (fun x => sigma (xi x)) M.
Proof.
  induction M; intros xi sigma; simpl; f_equal; auto.
  rewrite IHM. apply subst_ext. intros [|x]; reflexivity.
Qed.

Lemma subst_ren M : forall xi sigma, ren xi (subst sigma M) = subst (fun x => ren xi (sigma x)) M.
Proof.
  induction M; intros xi sigma; simpl; f_equal; auto.
  rewrite IHM. apply subst_ext. intros [|x]; simpl; auto.
  rewrite !ren_ren. apply ren_ext. reflexivity.
Qed.

Lemma subst_var M : subst var M = M.
Proof.
  induction M; simpl; f_equal; auto.
  rewrite <- IHM at 2. apply subst_ext. intros [|x]; reflexivity.
Qed.

Lemma subst_subst M : forall sigma tau, subst tau (subst sigma M) = subst (fun x => subst tau (sigma x)) M.
Proof.
  induction M; intros sigma tau; simpl; f_equal; auto.
  rewrite IHM. apply subst_ext. intros [|x]; simpl; auto.
  rewrite ren_subst, subst_ren. apply subst_ext. reflexivity.
Qed.

Lemma beta_up P N sigma : beta (subst (up sigma) P) N = subst (scons N sigma) P.
Proof.
  unfold beta. rewrite subst_subst. apply subst_ext. intros [|x]; simpl; auto.
  rewrite ren_subst. apply subst_var.
Qed.

Lemma ren_beta xi P N : ren xi (beta P N) = beta (ren (up_ren xi) P) (ren xi N).
Proof.
  unfold beta. rewrite subst_ren, ren_subst. apply subst_ext. intros [|x]; reflexivity.
Qed.

Lemma beta_shift P : beta (ren (up_ren S) P) (var 0) = P.
Proof.
  unfold beta. rewrite ren_subst. rewrite <- (subst_var P) at 2.
  apply subst_ext. intros [|x]; reflexivity.
Qed.

(* ---------- weak head evaluation and hereditary head normalization ---------- *)

Definition notlam (M : term) : Prop := match M with lam _ => False | _ => True end.

Inductive whnf : term -> term -> Prop :=
  | whnf_var x : whnf (var x) (var x)
  | whnf_lam P : whnf (lam P) (lam P)
  | whnf_beta M N P W : whnf M (lam P) -> whnf (beta P N) W -> whnf (app M N) W
  | whnf_app M N W : whnf M W -> notlam W -> whnf (app M N) (app W N).

Inductive hn : term -> Prop :=
  | hn_ne M W : whnf M W -> ne W -> hn M
  | hn_lam M P : whnf M (lam P) -> hn P -> hn M
with ne : term -> Prop :=
  | ne_var x : ne (var x)
  | ne_app W N : ne W -> hn N -> ne (app W N).

Scheme hn_mind := Minimality for hn Sort Prop
with ne_mind := Minimality for ne Sort Prop.

Lemma ne_notlam W : ne W -> notlam W.
Proof. intros H; inversion H; simpl; auto. Qed.

Lemma notlam_ren xi W : notlam W -> notlam (ren xi W).
Proof. destruct W; simpl; auto. Qed.

Lemma whnf_ren M W : whnf M W -> forall xi, whnf (ren xi M) (ren xi W).
Proof.
  induction 1; intros xi; simpl.
  - constructor.
  - constructor.
  - econstructor. apply IHwhnf1. rewrite <- ren_beta. apply IHwhnf2.
  - constructor; auto. now apply notlam_ren.
Qed.

Lemma hn_ren_ne : (forall M, hn M -> forall xi, hn (ren xi M)) /\ (forall W, ne W -> forall xi, ne (ren xi W)).
Proof.
  split; [apply (hn_mind (fun M => forall xi, hn (ren xi M)) (fun W => forall xi, ne (ren xi W)))
         |apply (ne_mind (fun M => forall xi, hn (ren xi M)) (fun W => forall xi, ne (ren xi W)))];
  intros; simpl.
  all: try solve [econstructor; eauto using whnf_ren].
  all: eapply hn_lam; [apply (whnf_ren _ _ H xi)|]; simpl; auto.
Qed.

Lemma hn_ren M xi : hn M -> hn (ren xi M).
Proof. intros H. now apply hn_ren_ne. Qed.

Lemma ne_ren W xi : ne W -> ne (ren xi W).
Proof. intros H. now apply hn_ren_ne. Qed.

Lemma ren_inv_var xi M x : ren xi M = var x -> exists y, M = var y /\ x = xi y.
Proof. destruct M; simpl; intros H; inversion H; eauto. Qed.

Lemma ren_inv_lam xi M P : ren xi M = lam P -> exists P0, M = lam P0 /\ P = ren (up_ren xi) P0.
Proof. destruct M; simpl; intros H; inversion H; eauto. Qed.

Lemma ren_inv_app xi M M1 N1 : ren xi M = app M1 N1 ->
  exists M0 N0, M = app M0 N0 /\ M1 = ren xi M0 /\ N1 = ren xi N0.
Proof. destruct M; simpl; intros H; inversion H; eauto. Qed.

Lemma whnf_ren_inv M' W' : whnf M' W' -> forall xi M, M' = ren xi M ->
  exists W, whnf M W /\ W' = ren xi W.
Proof.
  induction 1; intros xi M0 HM.
  - symmetry in HM. apply ren_inv_var in HM as [y [-> ->]]. exists (var y). split; [constructor|reflexivity].
  - symmetry in HM. apply ren_inv_lam in HM as [P0 [-> ->]]. exists (lam P0). split; [constructor|reflexivity].
  - symmetry in HM. apply ren_inv_app in HM as [M1 [N1 [-> [-> ->]]]].
    destruct (IHwhnf1 xi M1 eq_refl) as [W0 [HW0 HW0']].
    symmetry in HW0'. apply ren_inv_lam in HW0' as [P0 [-> ->]].
    destruct (IHwhnf2 xi (beta P0 N1)) as [W1 [HW1 ->]].
    + now rewrite ren_beta.
    + exists W1. split; auto. econstructor; eauto.
  - symmetry in HM. apply ren_inv_app in HM as [M1 [N1 [-> [-> ->]]]].
    destruct (IHwhnf xi M1 eq_refl) as [W0 [HW0 ->]].
    exists (app W0 N1). split; [|reflexivity].
    constructor; auto. destruct W0; simpl in *; auto.
Qed.

Lemma hn_ne_ren_inv : (forall M', hn M' -> forall xi M, M' = ren xi M -> hn M)
  /\ (forall W', ne W' -> forall xi W, W' = ren xi W -> ne W).
Proof.
  assert (H : forall M', hn M' -> forall xi M, M' = ren xi M -> hn M).
  { apply (hn_mind (fun M' => forall xi M, M' = ren xi M -> hn M) (fun W' => forall xi W, W' = ren xi W -> ne W)).
    - intros M' W' HW' _ IH xi M ->.
      eapply whnf_ren_inv in HW'; [|reflexivity]. destruct HW' as [W0 [HW0 ->]].
      econstructor; eauto.
    - intros M' P' HW' _ IH xi M ->.
      eapply whnf_ren_inv in HW'; [|reflexivity]. destruct HW' as [W0 [HW0 HW0']].
      symmetry in HW0'. apply ren_inv_lam in HW0' as [P0 [-> ->]].
      eapply hn_lam; eauto.
    - intros x xi W HW. symmetry in HW. apply ren_inv_var in HW as [y [-> ->]]. constructor.
    - intros W' N' _ IHW _ IHN xi W HW. symmetry in HW.
      apply ren_inv_app in HW as [M1 [N1 [-> [-> ->]]]]. constructor; eauto. }
  split; auto.
  apply (ne_mind (fun M' => forall xi M, M' = ren xi M -> hn M) (fun W' => forall xi W, W' = ren xi W -> ne W)).
  - intros M' W' HW' _ IH xi M ->.
    eapply whnf_ren_inv in HW'; [|reflexivity]. destruct HW' as [W0 [HW0 ->]].
    econstructor; eauto.
  - intros M' P' HW' _ IH xi M ->.
    eapply whnf_ren_inv in HW'; [|reflexivity]. destruct HW' as [W0 [HW0 HW0']].
    symmetry in HW0'. apply ren_inv_lam in HW0' as [P0 [-> ->]].
    eapply hn_lam; eauto.
  - intros x xi W HW. symmetry in HW. apply ren_inv_var in HW as [y [-> ->]]. constructor.
  - intros W' N' _ IHW _ IHN xi W HW. symmetry in HW.
    apply ren_inv_app in HW as [M1 [N1 [-> [-> ->]]]]. constructor; eauto.
Qed.

Lemma hn_ren_inv xi M : hn (ren xi M) -> hn M.
Proof. intros H. eapply hn_ne_ren_inv; eauto. Qed.

Lemma ne_ren_inv xi W : ne (ren xi W) -> ne W.
Proof. intros H. eapply hn_ne_ren_inv; eauto. Qed.

Definition expands (X X' : term) : Prop := forall W, whnf X' W -> whnf X W.

Lemma expands_app X X' N : expands X X' -> expands (app X N) (app X' N).
Proof.
  intros H W HW. inversion HW; subst.
  - econstructor; eauto.
  - constructor; auto.
Qed.

Lemma expands_ren X X' xi : expands X X' -> expands (ren xi X) (ren xi X').
Proof.
  intros H W HW. eapply whnf_ren_inv in HW; [|reflexivity].
  destruct HW as [W0 [HW0 ->]]. apply whnf_ren. auto.
Qed.

Lemma expands_beta P N : expands (app (lam P) N) (beta P N).
Proof. intros W HW. econstructor; [constructor|]; auto. Qed.

Lemma hn_expand X X' : expands X X' -> hn X' -> hn X.
Proof.
  intros H HX. inversion HX; subst.
  - econstructor; eauto.
  - eapply hn_lam; eauto.
Qed.

(* ---------- strict types: induction principle and depth ---------- *)

Fixpoint sty_rect' (P : sty -> Prop) (Ha : forall n, P (atom n))
  (Harr : forall s phi t, P s -> Forall P phi -> P t -> P (arr s phi t)) (t : sty) : P t :=
  match t with
  | atom n => Ha n
  | arr s phi t =>
      Harr s phi t (sty_rect' P Ha Harr s)
        ((fix F (l : list sty) : Forall P l :=
            match l with
            | nil => Forall_nil P
            | s' :: l' => Forall_cons s' (sty_rect' P Ha Harr s') (F l')
            end) phi)
        (sty_rect' P Ha Harr t)
  end.

Fixpoint allP (P : sty -> Prop) (l : list sty) : Prop :=
  match l with nil => True | s :: l => P s /\ allP P l end.

Lemma allP_Forall P l : allP P l <-> Forall P l.
Proof.
  induction l; simpl; split; intros H; auto.
  - destruct H. constructor; tauto.
  - inversion H; subst. tauto.
Qed.

(* ---------- logical relation ---------- *)

Fixpoint Sem (t : sty) (M : term) {struct t} : Prop :=
  match t with
  | atom _ => hn M
  | arr s phi t => forall xi N, Sem s N -> allP (fun s' => Sem s' N) phi ->
      Sem t (app (ren xi M) N)
  end.

Lemma Sem_ren t M xi : Sem t M -> Sem t (ren xi M).
Proof.
  destruct t as [n|s phi t]; simpl.
  - apply hn_ren.
  - intros H zeta N HN HNs. rewrite ren_ren. auto.
Qed.

Lemma Sem_expand t : forall X X', expands X X' -> Sem t X' -> Sem t X.
Proof.
  induction t as [n|s phi t _ _ IH] using sty_rect'; simpl; intros X X' HX H.
  - eapply hn_expand; eauto.
  - intros xi N HN HNs. eapply IH; [|apply H; eauto].
    apply expands_app, expands_ren, HX.
Qed.

Lemma CR t : (forall M, Sem t M -> hn M) /\ (forall M W, whnf M W -> ne W -> Sem t M).
Proof.
  induction t as [n|s phi t IHs IHphi IHt] using sty_rect'; simpl.
  - split; auto. intros. econstructor; eauto.
  - split.
    + intros M H.
      assert (Hv : Sem s (var 0)) by (apply IHs with (W := var 0); constructor).
      assert (Hvs : allP (fun s' => Sem s' (var 0)) phi).
      { apply allP_Forall. eapply Forall_impl; [|exact IHphi].
        intros s' [_ H']. apply H' with (W := var 0); constructor. }
      specialize (H S (var 0) Hv Hvs). apply IHt in H.
      inversion H as [X W HW HneW|X Q HW HQ]; subst.
      * inversion HW as [| |M1 N1 P W1 HM HB|M1 N1 W1 HM Hnl]; subst.
        -- eapply whnf_ren_inv in HM; [|reflexivity]. destruct HM as [W0 [HW0 HW0']].
           symmetry in HW0'. apply ren_inv_lam in HW0' as [P0 [-> ->]].
           rewrite beta_shift in HB. eapply hn_lam; eauto. econstructor; eauto.
        -- eapply whnf_ren_inv in HM; [|reflexivity]. destruct HM as [W0 [HW0 ->]].
           inversion HneW; subst. econstructor; eauto. eapply ne_ren_inv; eauto.
      * inversion HW as [| |M1 N1 P W1 HM HB|M1 N1 W1 HM Hnl]; subst.
        eapply whnf_ren_inv in HM; [|reflexivity]. destruct HM as [W0 [HW0 HW0']].
        symmetry in HW0'. apply ren_inv_lam in HW0' as [P0 [-> ->]].
        rewrite beta_shift in HB. eapply hn_lam; eauto. eapply hn_lam; eauto.
    + intros M W HW HneW xi N HN HNs.
      apply IHt with (W := app (ren xi W) N).
      * constructor; [apply whnf_ren; auto|apply notlam_ren, ne_notlam; auto].
      * constructor; [apply ne_ren; auto|]. apply IHs; auto.
Qed.

Lemma Sem_hn t M : Sem t M -> hn M.
Proof. apply CR. Qed.

Lemma Sem_var t x : Sem t (var x).
Proof. apply (proj2 (CR t)) with (W := var x); constructor. Qed.

(* ---------- typing lemmas ---------- *)

Lemma typing_ren M : forall Gamma t, type_assignment Gamma M t ->
  forall Delta xi, (forall x a, nth_error Gamma x = Some a -> nth_error Delta (xi x) = Some a) ->
  type_assignment Delta (ren xi M) t.
Proof.
  induction M as [x|M IHM N IHN|M IHM]; intros Gamma t H Delta xi Hxi; inversion H; subst; simpl.
  - econstructor; eauto.
  - econstructor; eauto. eapply Forall_impl; [|eassumption]. intros. eauto.
  - constructor. eapply IHM; eauto. intros [|x] a Ha; simpl in *; auto.
Qed.

Lemma typing_subst M : forall Gamma t, type_assignment Gamma M t ->
  forall Delta sigma, (forall x s phi, nth_error Gamma x = Some (s, phi) ->
    Forall (type_assignment Delta (sigma x)) (s :: phi)) ->
  type_assignment Delta (subst sigma M) t.
Proof.
  induction M as [x|M IHM N IHN|M IHM]; intros Gamma t H Delta sigma Hsigma; inversion H; subst; simpl.
  - match goal with Hn : nth_error _ _ = Some _ |- _ => specialize (Hsigma _ _ _ Hn) end. rewrite Forall_forall in Hsigma. auto.
  - econstructor; eauto. eapply Forall_impl; [|eassumption]. intros. eauto.
  - constructor. eapply IHM; eauto. intros [|x] s' phi' Ha; simpl in *.
    + inversion Ha; subst. apply Forall_forall. intros c Hc. econstructor; [reflexivity|exact Hc].
    + eapply Forall_impl; [|eapply Hsigma; eauto]. intros c Hc.
      eapply typing_ren; [eassumption|]. intros y a Hy. exact Hy.
Qed.

Lemma typing_beta Gamma P N s phi t : type_assignment ((s, phi) :: Gamma) P t ->
  type_assignment Gamma N s -> Forall (type_assignment Gamma N) phi ->
  type_assignment Gamma (beta P N) t.
Proof.
  intros HP HN HNs. eapply typing_subst; eauto.
  intros [|x] s' phi' Ha; simpl in *.
  - inversion Ha; subst. constructor; auto.
  - apply Forall_forall. intros c Hc. econstructor; eauto.
Qed.

Lemma subject_reduction M W : whnf M W -> forall Gamma t, type_assignment Gamma M t -> type_assignment Gamma W t.
Proof.
  induction 1 as [| |M N P W HM IHM HB IHB|M N W HM IHM Hnl]; intros Gamma t H'; auto.
  - inversion H' as [| ? ? s phi ? HMt HN HNs|]; subst. apply IHM in HMt.
    inversion HMt; subst. apply IHB. eapply typing_beta; eauto.
  - inversion H'; subst. econstructor; eauto.
Qed.

(* ---------- fundamental lemma ---------- *)

Lemma fundamental M : forall Gamma t, type_assignment Gamma M t ->
  forall sigma, (forall x s phi, nth_error Gamma x = Some (s, phi) -> Forall (fun c => Sem c (sigma x)) (s :: phi)) ->
  Sem t (subst sigma M).
Proof.
  induction M as [x|M IHM N IHN|M IHM]; intros Gamma t H sigma Hsigma; inversion H; subst; simpl.
  - match goal with Hn : nth_error _ _ = Some _ |- _ => specialize (Hsigma _ _ _ Hn) end. rewrite Forall_forall in Hsigma. auto.
  - specialize (IHM _ _ H2 sigma Hsigma). simpl in IHM.
    rewrite <- (ren_id (subst sigma M)). apply IHM.
    + eauto.
    + apply allP_Forall. eapply Forall_impl; [|eassumption]. intros. eauto.
  - intros xi N HN HNs.
    change (lam (subst (up sigma) M)) with (subst sigma (lam M)).
    rewrite subst_ren.
    eapply Sem_expand; [apply expands_beta|].
    rewrite (subst_ext M _ (up (fun x => ren xi (sigma x)))).
    2:{ intros [|x]; simpl; [reflexivity|]. rewrite !ren_ren. apply ren_ext. reflexivity. }
    rewrite beta_up.
    eapply IHM; eauto. intros [|x] s' phi' Ha; simpl in *.
    + inversion Ha; subst. constructor; auto. now apply allP_Forall.
    + eapply Forall_impl; [|eapply Hsigma; eauto]. intros. now apply Sem_ren.
Qed.

Lemma typable_hn Gamma M t : type_assignment Gamma M t -> hn M.
Proof.
  intros H. apply (Sem_hn t). rewrite <- (subst_var M).
  eapply fundamental; eauto. intros. apply Forall_forall. intros. apply Sem_var.
Qed.

Fixpoint depth (t : sty) : nat := match t with atom _ => 0 | arr _ _ t => S (depth t) end.

Lemma ne_depth W : ne W -> forall Gamma t, type_assignment Gamma W t ->
  exists x s phi c, nth_error Gamma x = Some (s, phi) /\ In c (s :: phi) /\ depth t <= depth c.
Proof.
  induction W as [x|W IHW N _|W _]; intros Hne Gamma t H; inversion Hne; subst; inversion H; subst.
  - do 4 eexists. split; [eassumption|]. split; [eassumption|]. lia.
  - destruct (IHW H2 _ _ H4) as (x & s0 & phi0 & c & H1 & H2' & H3'). simpl in H3'.
    do 4 eexists. split; [eassumption|]. split; [eassumption|]. lia.
Qed.

Lemma inv_var Gamma x t : type_assignment Gamma (var x) t ->
  exists s phi, nth_error Gamma x = Some (s, phi) /\ In t (s :: phi).
Proof. intros H. inversion H; subst. eauto. Qed.

Lemma inv_app_var Gamma x N t : type_assignment Gamma (app (var x) N) t ->
  exists s phi s' phi', nth_error Gamma x = Some (s', phi') /\ In (arr s phi t) (s' :: phi') /\
    type_assignment Gamma N s /\ Forall (type_assignment Gamma N) phi.
Proof.
  intros H. inversion H as [|? ? s phi ? H1 H2 H3|]; subst.
  apply inv_var in H1 as (s' & phi' & ? & ?). do 4 eexists. eauto.
Qed.

Lemma inv_lam Gamma P s phi t : type_assignment Gamma (lam P) (arr s phi t) ->
  type_assignment ((s, phi) :: Gamma) P t.
Proof. intros H. now inversion H. Qed.

Lemma inv_lam_atom Gamma P n : type_assignment Gamma (lam P) (atom n) -> False.
Proof. intros H. inversion H. Qed.

(* ---------- the encoding ---------- *)

Definition stG := 0.
Definition stI := 1.
Definition st (e f : nat) := 2 + 2 * e + f.
Definition plain (s : nat) := 4 * s.
Definition um (s : nat) := 4 * s + 1.
Definition lm (s : nat) := 4 * s + 2.
Definition rm (s : nat) := 4 * s + 3.
Definition flag (i k : nat) := if Nat.eqb i k then 1 else 0.
Arguments stG : simpl never.
Arguments stI : simpl never.
Arguments st : simpl never.
Arguments plain : simpl never.
Arguments um : simpl never.
Arguments lm : simpl never.
Arguments rm : simpl never.
Arguments flag : simpl never.

Lemma flag_le i k : flag i k <= 1.
Proof. unfold flag. destruct (Nat.eqb i k); lia. Qed.

Inductive kind := kO | kL | kR.

Definition mark (k : kind) (s : nat) : nat :=
  match k with kO => um s | kL => rm s | kR => lm s end.

Definition vk (o : option nat) (e : nat) : kind :=
  match o with
  | None => kO
  | Some i => if Nat.eqb i e then kR else if Nat.eqb i (S e) then kL else kO
  end.

Definition vto (v : ty) (t : sty) : sty := arr (fst v) (snd v) t.

Definition goal (o : option nat) (k : nat) (w : list nat) : nat :=
  match o with None => stG | Some i => st (nth i w 0) (flag i k) end.

Definition ok (o : option nat) (k : nat) : Prop :=
  match o with None => True | Some i => i <= k end.

Ltac solve_atoms := unfold plain, um, lm, rm, st, stG, stI in *; lia.

Ltac inv_in :=
  repeat match goal with
  | H : In _ (_ :: _) |- _ => destruct H as [H|H]
  | H : In _ [] |- _ => destruct H
  | H : In _ (_ ++ _) |- _ => apply in_app_or in H; destruct H as [H|H]
  | H : In _ (map _ _) |- _ => apply in_map_iff in H; destruct H as [? [H ?]]
  | H : In _ (flat_map _ _) |- _ => apply in_flat_map in H; destruct H as [? [? H]]
  end.

Ltac inj :=
  repeat match goal with
  | H : atom _ = arr _ _ _ |- _ => discriminate H
  | H : arr _ _ _ = atom _ |- _ => discriminate H
  | H : atom _ = atom _ |- _ => injection H; clear H; intros
  | H : arr _ _ _ = arr _ _ _ |- _ => injection H; clear H; intros
  | H : (_ :: _) = [] |- _ => discriminate H
  | H : [] = (_ :: _) |- _ => discriminate H
  | H : (_ :: _) = (_ :: _) |- _ => injection H; clear H; intros
  | H : plain ?a = plain ?b |- _ => assert (a = b) by (unfold plain in H; lia); clear H
  | H : um ?a = um ?b |- _ => assert (a = b) by (unfold um in H; lia); clear H
  | H : lm ?a = lm ?b |- _ => assert (a = b) by (unfold lm in H; lia); clear H
  | H : rm ?a = rm ?b |- _ => assert (a = b) by (unfold rm in H; lia); clear H
  end; subst.

Section Encoding.

Variable ssts : Ssts.

Definition alph : list nat :=
  0 :: 1 :: flat_map (fun r => match r with ((a, b), (c, d)) => [a; b; c; d] end) ssts.

Definition lstates : list nat := flat_map (fun e => [st e 0; st e 1]) alph.

Definition view_ty (k : kind) : ty :=
  (arr (atom (mark k stG)) [] (atom (plain stG)),
   map (fun s => arr (atom (mark k s)) [] (atom (plain s))) lstates).

Definition fin_ty : ty :=
  (atom (plain stG), [atom (plain (st 1 0)); atom (plain (st 1 1))]).

Definition start_ty : ty :=
  (arr (atom (plain stG)) [atom (plain (st 0 1))] (atom (plain stI)), []).

Definition ext_ty : ty :=
  (arr (vto (view_ty kO) (atom (plain stG))) [vto (view_ty kL) (atom (plain (st 0 1)))] (atom (plain stG)),
   flat_map (fun e => [arr (vto (view_ty kR) (atom (plain (st e 0)))) [] (atom (plain (st e 1)));
                       arr (vto (view_ty kO) (atom (plain (st e 0)))) [] (atom (plain (st e 0)))]) alph).

Definition rule_ty (r : (nat * nat) * (nat * nat)) : ty :=
  match r with ((a, b), (c, d)) =>
  (arr (atom (plain stG)) [] (atom (um stG)),
   map (fun s => arr (atom (plain s)) [] (atom (um s))) lstates ++
   flat_map (fun f => [arr (atom (plain (st c f))) [] (atom (lm (st a f)));
                       arr (atom (plain (st d f))) [] (atom (rm (st b f)))]) [0; 1])
  end.

Definition Gamma0 : list ty := fin_ty :: start_ty :: ext_ty :: map rule_ty ssts.

Fixpoint env (o : option nat) (k : nat) : list ty :=
  match k with 0 => Gamma0 | S k => view_ty (vk o k) :: env o k end.

Lemma env_lt o k x : x < k -> nth_error (env o k) x = Some (view_ty (vk o (k - 1 - x))).
Proof.
  revert x. induction k as [|k IH]; intros x Hx; [lia|].
  destruct x as [|x].
  - replace (S k - 1 - 0) with k by lia. reflexivity.
  - replace (S k - 1 - S x) with (k - 1 - x) by lia. simpl. apply IH. lia.
Qed.

Lemma env_ge o k x : k <= x -> nth_error (env o k) x = nth_error Gamma0 (x - k).
Proof.
  revert x. induction k as [|k IH]; intros x Hx.
  - now rewrite Nat.sub_0_r.
  - destruct x as [|x]; [lia|]. simpl. apply IH. lia.
Qed.

Lemma env_far i k : k < i -> env (Some i) k = env None k.
Proof.
  induction k as [|k IH]; intros H; simpl; auto.
  rewrite IH by lia. unfold vk.
  destruct (Nat.eqb_spec i k); [lia|]. destruct (Nat.eqb_spec i (S k)); [lia|]. reflexivity.
Qed.

Lemma env_cases o k x a : nth_error (env o k) x = Some a ->
  (x < k /\ a = view_ty (vk o (k - 1 - x))) \/ (x = k /\ a = fin_ty) \/ (x = S k /\ a = start_ty) \/
  (x = S (S k) /\ a = ext_ty) \/
  (exists r rl, x = S (S (S (k + r))) /\ nth_error ssts r = Some rl /\ a = rule_ty rl).
Proof.
  intros H. destruct (Nat.lt_ge_cases x k) as [Hx|Hx].
  - left. rewrite env_lt in H by lia. split; [lia|congruence].
  - right. rewrite env_ge in H by lia.
    destruct (x - k) as [|[|[|r]]] eqn:E; simpl in H.
    + left. split; [lia|congruence].
    + right. left. split; [lia|congruence].
    + right. right. left. split; [lia|congruence].
    + right. right. right. rewrite nth_error_map in H.
      destruct (nth_error ssts r) as [rl|] eqn:Hr; simpl in H; [|discriminate].
      exists r, rl. split; [lia|]. split; congruence.
Qed.

Lemma env_depth o k x s phi c : nth_error (env o k) x = Some (s, phi) -> In c (s :: phi) -> depth c <= 1.
Proof.
  intros H Hc. apply env_cases in H.
  destruct H as [[? Ha]|[[? Ha]|[[? Ha]|[[? Ha]|(r & rl & ? & Hr & Ha)]]]].
  all: try (destruct rl as [[? ?] [? ?]]).
  all: unfold view_ty, fin_ty, start_ty, ext_ty, rule_ty in Ha; injection Ha as -> ->.
  all: inv_in; subst; simpl; lia.
Qed.

Lemma ne_shape o k W t : ne W -> type_assignment (env o k) W t -> depth t = 0 ->
  (exists x, W = var x) \/ (exists x N, W = app (var x) N).
Proof.
  intros Hne H Ht. destruct W as [x|W1 N|P].
  - eauto.
  - destruct W1 as [x|W2 N2|P].
    + eauto.
    + exfalso.
      assert (Hne2 : ne W2) by (inversion Hne; subst; match goal with H : ne (app _ _) |- _ => inversion H; auto end).
      inversion H; subst. match goal with H1 : type_assignment _ (app W2 N2) _ |- _ => inversion H1; subst end.
      match goal with H2 : type_assignment _ W2 _ |- _ =>
        destruct (ne_depth _ Hne2 _ _ H2) as (x & s1 & phi1 & c & Hx & Hc & Hd) end.
      apply (env_depth _ _ _ _ _ c) in Hx; auto. simpl in Hd. lia.
    + exfalso. inversion Hne; subst. match goal with H : ne (lam _) |- _ => inversion H end.
  - inversion Hne.
Qed.

Ltac env_case H :=
  apply env_cases in H;
  destruct H as [[? Ha]|[[? Ha]|[[? Ha]|[[? Ha]|(r & rl & ? & Hr & Ha)]]]];
  [ unfold view_ty in Ha | unfold fin_ty in Ha | unfold start_ty in Ha | unfold ext_ty in Ha
  | destruct rl as [[? ?] [? ?]]; unfold rule_ty in Ha ];
  injection Ha as -> ->.

Lemma G_plain_var k x s phi : nth_error (env None k) x = Some (s, phi) ->
  In (atom (plain stG)) (s :: phi) -> x = k.
Proof.
  intros H Hin. env_case H; cbv beta iota delta [vk mark] in Hin; inv_in; inj; try lia; exfalso; solve_atoms.
Qed.

Lemma G_plain_app k x s phi s0 phi0 : nth_error (env None k) x = Some (s, phi) ->
  In (arr s0 phi0 (atom (plain stG))) (s :: phi) ->
  (x < k /\ s0 = atom (um stG) /\ phi0 = []) \/
  (x = S (S k) /\ s0 = vto (view_ty kO) (atom (plain stG)) /\ phi0 = [vto (view_ty kL) (atom (plain (st 0 1)))]).
Proof.
  intros H Hin. env_case H; cbv beta iota delta [vk mark] in Hin; inv_in; inj; try (exfalso; solve_atoms).
  all: first [left; split; auto; fail | right; split; auto].
Qed.

Lemma G_um_var k x s phi : nth_error (env None k) x = Some (s, phi) ->
  In (atom (um stG)) (s :: phi) -> False.
Proof.
  intros H Hin. env_case H; cbv beta iota delta [vk mark] in Hin; inv_in; inj; solve_atoms.
Qed.

Lemma G_um_app k x s phi s0 phi0 : nth_error (env None k) x = Some (s, phi) ->
  In (arr s0 phi0 (atom (um stG))) (s :: phi) ->
  exists r rl, x = S (S (S (k + r))) /\ nth_error ssts r = Some rl.
Proof.
  intros H Hin. env_case H; cbv beta iota delta [vk mark] in Hin; inv_in; inj; try (exfalso; solve_atoms); eauto.
Qed.

Lemma top_var x s phi : nth_error (env None 0) x = Some (s, phi) ->
  In (atom (plain stI)) (s :: phi) -> False.
Proof.
  intros H Hin. env_case H; cbv beta iota delta [vk mark] in Hin; inv_in; inj; solve_atoms.
Qed.

Lemma top_app x s phi s0 phi0 : nth_error (env None 0) x = Some (s, phi) ->
  In (arr s0 phi0 (atom (plain stI))) (s :: phi) ->
  s0 = atom (plain stG) /\ phi0 = [atom (plain (st 0 1))].
Proof.
  intros H Hin. env_case H; cbv beta iota delta [vk mark] in Hin; inv_in; inj; try (exfalso; solve_atoms); auto.
Qed.

Lemma view_arr k g s0 phi0 : In (arr s0 phi0 (atom (plain g))) (fst (view_ty k) :: snd (view_ty k)) ->
  s0 = atom (mark k g) /\ phi0 = [].
Proof.
  unfold view_ty, fin_ty, ext_ty, rule_ty; cbn [fst snd]. intros Hin. inv_in; inj; auto.
Qed.

Lemma fin_plain e f : f <= 1 -> In (atom (plain (st e f))) (fst fin_ty :: snd fin_ty) -> e = 1.
Proof. unfold fin_ty; cbn [fst snd]. intros Hf Hin. inv_in; inj; solve_atoms. Qed.

Lemma ext_plain e f s0 phi0 : f <= 1 ->
  In (arr s0 phi0 (atom (plain (st e f)))) (fst ext_ty :: snd ext_ty) ->
  phi0 = [] /\ ((f = 1 /\ s0 = vto (view_ty kR) (atom (plain (st e 0)))) \/
                (f = 0 /\ s0 = vto (view_ty kO) (atom (plain (st e 0))))).
Proof.
  unfold view_ty, fin_ty, ext_ty, rule_ty; cbn [fst snd]. intros Hf Hin. inv_in; inj; try (exfalso; solve_atoms).
  - assert (x = e /\ f = 1) as [-> ->] by solve_atoms. auto.
  - assert (x = e /\ f = 0) as [-> ->] by solve_atoms. auto.
Qed.

Lemma rule_um a b c d g s0 phi0 :
  In (arr s0 phi0 (atom (um g))) (fst (rule_ty ((a, b), (c, d))) :: snd (rule_ty ((a, b), (c, d)))) ->
  s0 = atom (plain g) /\ phi0 = [].
Proof.
  unfold view_ty, fin_ty, ext_ty, rule_ty; cbn [fst snd]. intros Hin. inv_in; inj; try (exfalso; solve_atoms); auto.
Qed.

Lemma rule_lm a b c d e f s0 phi0 : f <= 1 ->
  In (arr s0 phi0 (atom (lm (st e f)))) (fst (rule_ty ((a, b), (c, d))) :: snd (rule_ty ((a, b), (c, d)))) ->
  e = a /\ s0 = atom (plain (st c f)) /\ phi0 = [].
Proof.
  unfold view_ty, fin_ty, ext_ty, rule_ty; cbn [fst snd]. intros Hf Hin. inv_in; inj; try (exfalso; solve_atoms).
  - assert (e = a /\ f = 0) as [-> ->] by solve_atoms. auto.
  - assert (e = a /\ f = 1) as [-> ->] by solve_atoms. auto.
Qed.

Lemma rule_rm a b c d e f s0 phi0 : f <= 1 ->
  In (arr s0 phi0 (atom (rm (st e f)))) (fst (rule_ty ((a, b), (c, d))) :: snd (rule_ty ((a, b), (c, d)))) ->
  e = b /\ s0 = atom (plain (st d f)) /\ phi0 = [].
Proof.
  unfold view_ty, fin_ty, ext_ty, rule_ty; cbn [fst snd]. intros Hf Hin. inv_in; inj; try (exfalso; solve_atoms).
  - assert (e = b /\ f = 0) as [-> ->] by solve_atoms. auto.
  - assert (e = b /\ f = 1) as [-> ->] by solve_atoms. auto.
Qed.


(* ---------- lookups ---------- *)

Lemma in_ty (Delta : list ty) x (a : ty) s phi (c : sty) : nth_error Delta x = Some (s, phi) -> nth_error Delta x = Some a ->
  In c (s :: phi) -> In c (fst a :: snd a).
Proof. intros H1 H2 H3. rewrite H1 in H2. injection H2 as <-. exact H3. Qed.

Lemma var_typing (Delta : list ty) x (a : ty) (c : sty) : nth_error Delta x = Some a -> In c (fst a :: snd a) ->
  type_assignment Delta (var x) c.
Proof. destruct a. intros. econstructor; eauto. Qed.

Lemma lookup_fin o k : nth_error (env o k) k = Some fin_ty.
Proof. rewrite env_ge, Nat.sub_diag by lia. reflexivity. Qed.

Lemma lookup_ext o k : nth_error (env o k) (S (S k)) = Some ext_ty.
Proof. rewrite env_ge by lia. replace (S (S k) - k) with 2 by lia. reflexivity. Qed.

Lemma lookup_rule o k r rl : nth_error ssts r = Some rl ->
  nth_error (env o k) (S (S (S (k + r)))) = Some (rule_ty rl).
Proof.
  intros H. rewrite env_ge by lia. replace (S (S (S (k + r))) - k) with (S (S (S r))) by lia.
  simpl. rewrite nth_error_map, H. reflexivity.
Qed.

Lemma vk_e e : vk (Some e) e = kR.
Proof. unfold vk. now rewrite Nat.eqb_refl. Qed.

Lemma vk_Se e : vk (Some (S e)) e = kL.
Proof. unfold vk. destruct (Nat.eqb_spec (S e) e); [lia|]. now rewrite Nat.eqb_refl. Qed.

Lemma vk_other i e : i <> e -> i <> S e -> vk (Some i) e = kO.
Proof.
  intros H1 H2. unfold vk.
  destruct (Nat.eqb_spec i e); [lia|]. destruct (Nat.eqb_spec i (S e)); [lia|]. reflexivity.
Qed.

Lemma flag_eq i : flag i i = 1.
Proof. unfold flag. now rewrite Nat.eqb_refl. Qed.

Lemma flag_neq i k : i <> k -> flag i k = 0.
Proof. intros H. unfold flag. destruct (Nat.eqb_spec i k); [lia|reflexivity]. Qed.

(* ---------- words ---------- *)

Definition goodw (w : list nat) : Prop :=
  exists m, multi_step ssts (w ++ repeat 0 m) (repeat 1 (length w + m)).

Lemma step_length x y : step ssts x y -> length x = length y.
Proof. intros H. inversion H; subst. rewrite !length_app. simpl. lia. Qed.

Lemma step_app x y z : step ssts x y -> step ssts (x ++ z) (y ++ z).
Proof. intros H. inversion H; subst. rewrite <- !app_assoc. simpl. now constructor. Qed.

Lemma goodw_step w w' : length w' = length w -> step ssts w w' -> goodw w' -> goodw w.
Proof.
  intros Hl Hs [m Hm]. exists m. rewrite <- Hl.
  eapply rt_trans; [apply rt_step, step_app, Hs|exact Hm].
Qed.

Lemma goodw_ext w : goodw (w ++ [0]) -> goodw w.
Proof.
  intros [m Hm]. exists (S m). rewrite length_app in Hm. simpl in Hm.
  replace (length w + S m) with (length w + 1 + m) by lia.
  replace (w ++ repeat 0 (S m)) with ((w ++ [0]) ++ repeat 0 m) by (rewrite <- app_assoc; reflexivity).
  exact Hm.
Qed.

Lemma all_ones w : (forall i, i < length w -> nth i w 0 = 1) -> w = repeat 1 (length w).
Proof.
  induction w as [|a w IH]; intros H; simpl; auto.
  f_equal.
  - apply (H 0). simpl. lia.
  - apply IH. intros i Hi. apply (H (S i)). simpl. lia.
Qed.

Lemma nth_mid1 (u v : list nat) a b : nth (length u) (u ++ a :: b :: v) 0 = a.
Proof. induction u; simpl; auto. Qed.

Lemma nth_mid2 (u v : list nat) a b : nth (S (length u)) (u ++ a :: b :: v) 0 = b.
Proof. induction u; simpl; auto. Qed.

Lemma nth_mid_other (u v : list nat) a b a' b' i : i <> length u -> i <> S (length u) ->
  nth i (u ++ a :: b :: v) 0 = nth i (u ++ a' :: b' :: v) 0.
Proof.
  revert i. induction u as [|x u IH]; intros i H1 H2.
  - simpl in *. destruct i as [|[|i]]; try lia; reflexivity.
  - destruct i as [|i]; simpl; [reflexivity|]. apply IH; simpl in *; lia.
Qed.

Lemma split2 (w : list nat) e : S e < length w ->
  w = firstn e w ++ nth e w 0 :: nth (S e) w 0 :: skipn (S (S e)) w.
Proof.
  revert w. induction e as [|e IH]; intros w H.
  - destruct w as [|x [|y w]]; simpl in *; try lia. reflexivity.
  - destruct w as [|x w]; simpl in *; try lia. f_equal. apply IH. lia.
Qed.

(* ---------- families of typing judgements ---------- *)

Definition fam_plain M k w : Prop :=
  forall o, ok o k -> type_assignment (env o k) M (atom (plain (goal o k w))).

Definition fam_mark M k w e : Prop :=
  forall o, ok o k -> type_assignment (env o k) M (atom (mark (vk o e) (goal o k w))).

Definition fam_ext M k w : Prop :=
  type_assignment (env None k) M (vto (view_ty kL) (atom (plain (st 0 1)))) /\
  forall o, ok o k -> type_assignment (env o k) M (vto (view_ty (vk o k)) (atom (plain (goal o (S k) (w ++ [0]))))).

Definition Claim M : Prop :=
  (forall k w, length w = S k -> fam_plain M k w -> goodw w) /\
  (forall k w e, length w = S k -> e < k -> fam_mark M k w e ->
     exists w', length w' = length w /\ step ssts w w' /\ goodw w') /\
  (forall k w, length w = S k -> fam_ext M k w -> goodw (w ++ [0])).

Lemma claim_plain_ne W k w : ne W -> (forall W1 N, W = app W1 N -> Claim N) ->
  length w = S k -> fam_plain W k w -> goodw w.
Proof.
  intros Hne HC Hl H.
  pose proof (H None I) as HG. cbn [goal] in HG.
  destruct (ne_shape _ _ _ _ Hne HG eq_refl) as [[x ->]|[x [N ->]]].
  - apply inv_var in HG as (s & phi & Hx & Hin).
    pose proof (G_plain_var _ _ _ _ Hx Hin) as ->.
    assert (Hw : w = repeat 1 (length w)).
    { apply all_ones. intros i Hi. specialize (H (Some i) ltac:(simpl; lia)).
      apply inv_var in H as (s' & phi' & Hx' & Hin'). cbn [goal] in Hin'.
      exact (fin_plain _ _ (flag_le i k) (in_ty _ _ _ _ _ _ Hx' (lookup_fin _ _) Hin')). }
    exists 0. rewrite app_nil_r, Nat.add_0_r. rewrite Hw at 1. apply rt_refl.
  - apply inv_app_var in HG as (s0 & phi0 & s & phi & Hx & Hin & HN & HNs).
    destruct (G_plain_app _ _ _ _ _ _ Hx Hin) as [(Hxk & -> & ->)|(-> & -> & ->)].
    + assert (Hm : fam_mark N k w (k - 1 - x)).
      { intros o Ho. specialize (H o Ho).
        apply inv_app_var in H as (s1 & phi1 & s2 & phi2 & Hx2 & Hin2 & HN2 & _).
        pose proof (in_ty _ _ _ _ _ _ Hx2 (env_lt o k x Hxk) Hin2) as Hin3.
        apply view_arr in Hin3 as [-> ->]. exact HN2. }
      destruct (proj1 (proj2 (HC _ _ eq_refl)) k w (k - 1 - x) Hl ltac:(lia) Hm) as (w' & Hl' & Hs & Hg).
      eapply goodw_step; eauto.
    + apply goodw_ext. apply (proj2 (proj2 (HC _ _ eq_refl)) k w Hl). split.
      * inversion HNs; auto.
      * intros [i|] Ho; [|exact HN].
        specialize (H (Some i) Ho). simpl in Ho.
        apply inv_app_var in H as (s1 & phi1 & s2 & phi2 & Hx2 & Hin2 & HN2 & _).
        pose proof (in_ty _ _ _ _ _ _ Hx2 (lookup_ext _ k) Hin2) as Hin3.
        cbn [goal] in Hin3 |- *.
        apply ext_plain in Hin3 as [-> [[Hf ->]|[Hf ->]]]; [| |apply flag_le].
        -- assert (i = k) by (unfold flag in Hf; destruct (Nat.eqb_spec i k); lia). subst i.
           rewrite vk_e, app_nth1, flag_neq by lia. exact HN2.
        -- assert (i < k) by (unfold flag in Hf; destruct (Nat.eqb_spec i k); lia).
           rewrite vk_other, app_nth1, flag_neq by lia. exact HN2.
Qed.

Lemma claim_mark_ne W k w e : ne W -> (forall W1 N, W = app W1 N -> Claim N) ->
  length w = S k -> e < k -> fam_mark W k w e ->
  exists w', length w' = length w /\ step ssts w w' /\ goodw w'.
Proof.
  intros Hne HC Hl He H.
  pose proof (H None I) as HG. cbn [goal vk mark] in HG.
  destruct (ne_shape _ _ _ _ Hne HG eq_refl) as [[x ->]|[x [N ->]]].
  - apply inv_var in HG as (s & phi & Hx & Hin). exfalso. eapply G_um_var; eauto.
  - apply inv_app_var in HG as (s0 & phi0 & s & phi & Hx & Hin & HN & HNs).
    destruct (G_um_app _ _ _ _ _ _ Hx Hin) as (r & [[a b] [c d]] & -> & Hr).
    assert (Ha : nth e w 0 = a).
    { specialize (H (Some e) ltac:(simpl; lia)).
      apply inv_app_var in H as (s1 & phi1 & s2 & phi2 & Hx2 & Hin2 & HN2 & _).
      pose proof (in_ty _ _ _ _ _ _ Hx2 (lookup_rule _ k _ _ Hr) Hin2) as Hin3.
      rewrite vk_e in Hin3. cbn [mark goal] in Hin3.
      apply rule_lm in Hin3 as [-> _]; [reflexivity|apply flag_le]. }
    assert (Hb : nth (S e) w 0 = b).
    { specialize (H (Some (S e)) ltac:(simpl; lia)).
      apply inv_app_var in H as (s1 & phi1 & s2 & phi2 & Hx2 & Hin2 & HN2 & _).
      pose proof (in_ty _ _ _ _ _ _ Hx2 (lookup_rule _ k _ _ Hr) Hin2) as Hin3.
      rewrite vk_Se in Hin3. cbn [mark goal] in Hin3.
      apply rule_rm in Hin3 as [-> _]; [reflexivity|apply flag_le]. }
    pose proof (split2 w e ltac:(lia)) as Hw. rewrite Ha, Hb in Hw.
    assert (Hu : length (firstn e w) = e) by (apply firstn_length_le; lia).
    remember (firstn e w) as u eqn:Hequ. remember (skipn (S (S e)) w) as v eqn:Heqv.
    clear Hequ Heqv Ha Hb. subst e w.
    exists (u ++ c :: d :: v). split; [rewrite !length_app; reflexivity|]. split.
    { constructor. eapply nth_error_In; eauto. }
    apply (proj1 (HC _ _ eq_refl) k); [rewrite length_app in *; simpl in *; lia|].
    intros o Ho. specialize (H o Ho).
    apply inv_app_var in H as (s1 & phi1 & s2 & phi2 & Hx2 & Hin2 & HN2 & _).
    pose proof (in_ty _ _ _ _ _ _ Hx2 (lookup_rule _ k _ _ Hr) Hin2) as Hin3.
    destruct o as [i|].
    + destruct (Nat.eq_dec i (length u)) as [->|H1].
      * rewrite vk_e in Hin3. cbn [mark goal] in Hin3 |- *.
        apply rule_lm in Hin3 as (_ & -> & ->); [|apply flag_le].
        rewrite nth_mid1. exact HN2.
      * destruct (Nat.eq_dec i (S (length u))) as [->|H2].
        -- rewrite vk_Se in Hin3. cbn [mark goal] in Hin3 |- *.
           apply rule_rm in Hin3 as (_ & -> & ->); [|apply flag_le].
           rewrite nth_mid2. exact HN2.
        -- rewrite vk_other in Hin3 by auto. cbn [mark goal] in Hin3 |- *.
           apply rule_um in Hin3 as [-> ->].
           rewrite (nth_mid_other u v c d a b) by auto. exact HN2.
    + cbn [mark goal vk] in Hin3 |- *. apply rule_um in Hin3 as [-> ->]. exact HN2.
Qed.

Lemma claim_ext_ne W k w : ne W -> fam_ext W k w -> False.
Proof.
  intros Hne [_ H]. specialize (H None I). cbn [goal vk] in H.
  destruct W as [x|W1 N|P].
  - apply inv_var in H as (s & phi & Hx & Hin). unfold vto in Hin.
    destruct (G_plain_app _ _ _ _ _ _ Hx Hin) as [(_ & H1 & _)|(_ & H1 & _)];
      unfold vto, view_ty in H1; cbn [fst snd] in H1; inj.
  - inversion Hne; subst. inversion H; subst.
    match goal with H1 : type_assignment _ W1 _ |- _ =>
      destruct (ne_depth W1 ltac:(assumption) _ _ H1) as (x & s1 & phi1 & c & Hx & Hc & Hd) end.
    apply (env_depth _ _ _ _ _ c) in Hx; auto. simpl in Hd. lia.
  - inversion Hne.
Qed.

Lemma claim_lam_ext P k w : length w = S k -> fam_ext (lam P) k w -> fam_plain P (S k) (w ++ [0]).
Proof.
  intros Hl [H1 H2] o Ho. destruct o as [i|].
  - destruct (Nat.eq_dec i (S k)) as [->|Hi].
    + apply inv_lam in H1. rewrite <- surjective_pairing in H1.
      cbn [env goal]. rewrite env_far by lia. rewrite vk_Se, flag_eq.
      rewrite app_nth2 by lia. replace (S k - length w) with 0 by lia. exact H1.
    + specialize (H2 (Some i) ltac:(simpl in *; lia)). apply inv_lam in H2.
      rewrite <- surjective_pairing in H2. exact H2.
  - specialize (H2 None I). apply inv_lam in H2. rewrite <- surjective_pairing in H2. exact H2.
Qed.

Lemma claim_hn M : hn M -> Claim M.
Proof.
  apply (hn_mind Claim (fun W => forall W1 N, W = app W1 N -> Claim N)).
  - intros M' W HW Hne HC. split; [|split].
    + intros k w Hl H. eapply claim_plain_ne; eauto.
      intros o Ho. eapply subject_reduction; eauto.
    + intros k w e Hl He H. eapply claim_mark_ne; eauto.
      intros o Ho. eapply subject_reduction; eauto.
    + intros k w Hl [H1 H2]. exfalso. eapply claim_ext_ne; eauto. split.
      * eapply subject_reduction; eauto.
      * intros o Ho. eapply subject_reduction; eauto.
  - intros M' P HW _ CP. split; [|split].
    + intros k w Hl H. exfalso. specialize (H None I).
      eapply subject_reduction in H; eauto. eapply inv_lam_atom; eauto.
    + intros k w e Hl He H. exfalso. specialize (H None I).
      eapply subject_reduction in H; eauto. eapply inv_lam_atom; eauto.
    + intros k w Hl [H1 H2]. apply (proj1 CP (S k) (w ++ [0])).
      * rewrite length_app. simpl. lia.
      * apply claim_lam_ext; auto. split.
        -- eapply subject_reduction; eauto.
        -- intros o Ho. eapply subject_reduction; eauto.
  - intros x W1 N H. discriminate.
  - intros W N _ _ _ HC W1 N' H. injection H as <- <-. exact HC.
Qed.

Lemma completeness : CD_INH (Gamma0, atom (plain stI)) -> SSTS01 ssts.
Proof.
  intros [M HM]. pose proof (typable_hn _ _ _ HM) as Hhn.
  inversion Hhn as [? W HW Hne|? P HW HP]; subst.
  - eapply subject_reduction in HM; eauto. change Gamma0 with (env None 0) in HM.
    destruct (ne_shape _ _ _ _ Hne HM eq_refl) as [[x ->]|[x [N ->]]].
    + apply inv_var in HM as (? & ? & Hx & Hin). exfalso. eapply top_var; eauto.
    + apply inv_app_var in HM as (s0 & phi0 & s & phi & Hx & Hin & HN & HNs).
      destruct (top_app _ _ _ _ _ Hx Hin) as [-> ->].
      assert (HcN : Claim N) by (inversion Hne; subst; apply claim_hn; auto).
      assert (Hf : fam_plain N 0 [0]).
      { intros [i|] Ho; cbn [goal].
        - simpl in Ho. assert (i = 0) by lia. subst. rewrite flag_eq. simpl.
          inversion HNs; auto.
        - exact HN. }
      destruct (proj1 HcN 0 [0] eq_refl Hf) as [m Hm]. exists m. exact Hm.
  - exfalso. eapply subject_reduction in HM; eauto. eapply inv_lam_atom; eauto.
Qed.


(* ---------- soundness: rewriting yields an inhabitant ---------- *)

Lemma alph_rule a b c d : In ((a, b), (c, d)) ssts ->
  In a alph /\ In b alph /\ In c alph /\ In d alph.
Proof.
  intros H. unfold alph.
  repeat split; right; right; apply in_flat_map; exists ((a, b), (c, d)); simpl; tauto.
Qed.

Lemma alph_0 : In 0 alph.
Proof. left. reflexivity. Qed.

Lemma st_lstates e f : In e alph -> f <= 1 -> In (st e f) lstates.
Proof.
  intros He Hf. unfold lstates. apply in_flat_map. exists e. split; auto.
  destruct f as [|[|f]]; simpl; [tauto|tauto|lia].
Qed.

Lemma goal_states o k w : Forall (fun a => In a alph) w -> goal o k w = stG \/ In (goal o k w) lstates.
Proof.
  intros Hw. destruct o as [i|]; cbn [goal]; auto. right. apply st_lstates; [|apply flag_le].
  destruct (Nat.lt_ge_cases i (length w)).
  - rewrite Forall_forall in Hw. apply Hw. apply nth_In. auto.
  - rewrite nth_overflow by auto. apply alph_0.
Qed.

Lemma view_in k g : g = stG \/ In g lstates ->
  In (arr (atom (mark k g)) [] (atom (plain g))) (fst (view_ty k) :: snd (view_ty k)).
Proof.
  intros [->|H]; [left; reflexivity|right].
  unfold view_ty; cbn [snd].
  apply (in_map (fun s => arr (atom (mark k s)) [] (atom (plain s)))). exact H.
Qed.

Lemma rule_in_um a b c d g : g = stG \/ In g lstates ->
  In (arr (atom (plain g)) [] (atom (um g))) (fst (rule_ty ((a, b), (c, d))) :: snd (rule_ty ((a, b), (c, d)))).
Proof.
  intros [->|H]; [left; reflexivity|right].
  unfold rule_ty; cbn [snd]. apply in_or_app. left.
  apply (in_map (fun s => arr (atom (plain s)) [] (atom (um s)))). exact H.
Qed.

Lemma rule_in_lm a b c d f : f <= 1 ->
  In (arr (atom (plain (st c f))) [] (atom (lm (st a f)))) (fst (rule_ty ((a, b), (c, d))) :: snd (rule_ty ((a, b), (c, d)))).
Proof.
  intros Hf. right. unfold rule_ty; cbn [snd]. apply in_or_app. right.
  destruct f as [|[|f]]; simpl; [tauto|tauto|lia].
Qed.

Lemma rule_in_rm a b c d f : f <= 1 ->
  In (arr (atom (plain (st d f))) [] (atom (rm (st b f)))) (fst (rule_ty ((a, b), (c, d))) :: snd (rule_ty ((a, b), (c, d)))).
Proof.
  intros Hf. right. unfold rule_ty; cbn [snd]. apply in_or_app. right.
  destruct f as [|[|f]]; simpl; [tauto|tauto|lia].
Qed.

Lemma ext_in_R e : In e alph ->
  In (arr (vto (view_ty kR) (atom (plain (st e 0)))) [] (atom (plain (st e 1)))) (fst ext_ty :: snd ext_ty).
Proof.
  intros He. right. unfold ext_ty; cbn [snd]. apply in_flat_map. exists e. split; auto. simpl. tauto.
Qed.

Lemma ext_in_O e : In e alph ->
  In (arr (vto (view_ty kO) (atom (plain (st e 0)))) [] (atom (plain (st e 0)))) (fst ext_ty :: snd ext_ty).
Proof.
  intros He. right. unfold ext_ty; cbn [snd]. apply in_flat_map. exists e. split; auto. simpl. tauto.
Qed.

Lemma nth_repeat1 i m : i < m -> nth i (repeat 1 m) 0 = 1.
Proof. revert i. induction m as [|m IH]; intros [|i] H; simpl; auto; try lia. apply IH. lia. Qed.

Lemma nth_repeat0 i m : nth i (repeat 0 m) 0 = 0.
Proof. revert i. induction m as [|m IH]; intros [|i]; simpl; auto. Qed.

Lemma sound_steps n w : clos_refl_trans_1n _ (step ssts) w (repeat 1 (S n)) ->
  length w = S n -> Forall (fun a => In a alph) w -> exists M, fam_plain M n w.
Proof.
  intros H. remember (repeat 1 (S n)) as z eqn:Hz.
  induction H as [w|w y z Hs Hyz IH]; intros Hl Ha; subst.
  - exists (var n). intros o Ho. apply var_typing with (a := fin_ty); [apply lookup_fin|].
    destruct o as [i|]; cbn [goal].
    + simpl in Ho. rewrite nth_repeat1 by lia. unfold fin_ty; cbn [fst snd].
      unfold flag. destruct (Nat.eqb i n); simpl; tauto.
    + left. reflexivity.
  - destruct Hs as [u v a b c d Hr].
    destruct (alph_rule _ _ _ _ Hr) as (Ha' & Hb' & Hc' & Hd').
    rewrite length_app in Hl. simpl in Hl.
    apply Forall_app in Ha as [Hau Hav]. inversion Hav as [|? ? _ Hav']; subst.
    inversion Hav' as [|? ? _ Hv]; subst.
    destruct IH as [M1 HM1]; [reflexivity|rewrite length_app; simpl; lia| |].
    1:{ apply Forall_app. split; auto. }
    apply In_nth_error in Hr as [r Hr].
    exists (app (var (n - 1 - length u)) (app (var (S (S (S (n + r))))) M1)).
    intros o Ho.
    assert (Hg : goal o n (u ++ a :: b :: v) = stG \/ In (goal o n (u ++ a :: b :: v)) lstates).
    { apply goal_states. apply Forall_app. split; auto. }
    apply type_assignment_app with (s := atom (mark (vk o (length u)) (goal o n (u ++ a :: b :: v)))) (phi := []);
      [| |constructor].
    + eapply var_typing; [apply env_lt; lia|].
      replace (n - 1 - (n - 1 - length u)) with (length u) by lia. apply view_in. exact Hg.
    + apply type_assignment_app with (s := atom (plain (goal o n (u ++ c :: d :: v)))) (phi := []);
        [|apply HM1; exact Ho|constructor].
      eapply var_typing; [apply lookup_rule; eauto|].
      destruct o as [i|].
      * destruct (Nat.eq_dec i (length u)) as [->|H1].
        -- rewrite vk_e. cbn [mark goal]. rewrite !nth_mid1. apply rule_in_lm, flag_le.
        -- destruct (Nat.eq_dec i (S (length u))) as [->|H2].
           ++ rewrite vk_Se. cbn [mark goal]. rewrite !nth_mid2. apply rule_in_rm, flag_le.
           ++ rewrite vk_other by auto. cbn [mark goal] in Hg |- *.
              rewrite (nth_mid_other u v c d a b) by auto. apply rule_in_um.
              exact Hg.
      * cbn [mark goal vk]. apply rule_in_um. left. reflexivity.
Qed.

Lemma sound_ext n d : forall k, k + d = n -> (exists M, fam_plain M n (repeat 0 (S n))) ->
  exists M, fam_plain M k (repeat 0 (S k)).
Proof.
  induction d as [|d IH]; intros k Hk HM.
  - replace k with n by lia. exact HM.
  - destruct (IH (S k) ltac:(lia) HM) as [M HM']. exists (app (var (S (S k))) (lam M)).
    intros [i|] Ho.
    + simpl in Ho.
      apply type_assignment_app with
        (s := vto (view_ty (vk (Some i) k)) (atom (plain (goal (Some i) (S k) (repeat 0 (S (S k)))))))
        (phi := []); [| |constructor].
      * apply var_typing with (a := ext_ty); [apply lookup_ext|]. cbn [goal]. rewrite !nth_repeat0.
        destruct (Nat.eq_dec i k) as [->|Hi].
        -- rewrite vk_e, flag_eq, flag_neq by lia. apply ext_in_R, alph_0.
        -- rewrite vk_other, !flag_neq by lia. apply ext_in_O, alph_0.
      * constructor. exact (HM' (Some i) ltac:(simpl; lia)).
    + apply type_assignment_app with (s := vto (view_ty kO) (atom (plain stG)))
        (phi := [vto (view_ty kL) (atom (plain (st 0 1)))]).
      * apply var_typing with (a := ext_ty); [apply lookup_ext|]. left. reflexivity.
      * constructor. exact (HM' None I).
      * constructor; [|constructor]. constructor.
        pose proof (HM' (Some (S k)) (le_n _)) as H'. cbn [env goal] in H'.
        rewrite env_far, vk_Se, nth_repeat0, flag_eq in H' by lia. exact H'.
Qed.

Lemma soundness : SSTS01 ssts -> CD_INH (Gamma0, atom (plain stI)).
Proof.
  intros [n Hn]. apply clos_rt_rt1n in Hn.
  destruct (sound_steps n _ Hn (repeat_length _ _)) as [M HM].
  { apply Forall_forall. intros a Ha. apply repeat_spec in Ha. subst. apply alph_0. }
  destruct (sound_ext n n 0 ltac:(lia) (ex_intro _ M HM)) as [M0 HM0].
  exists (app (var 1) M0).
  apply type_assignment_app with (s := atom (plain stG)) (phi := [atom (plain (st 0 1))]).
  - apply var_typing with (a := start_ty); [reflexivity|left; reflexivity].
  - exact (HM0 None I).
  - constructor; [|constructor]. pose proof (HM0 (Some 0) (le_n 0)) as H. cbn [goal] in H.
    rewrite flag_eq in H. exact H.
Qed.

End Encoding.

Theorem reduction : SSTS01 ⪯ CD_INH.
Proof.
  exists (fun ssts => (Gamma0 ssts, atom (plain stI))). intros ssts. split.
  - apply soundness.
  - apply completeness.
Qed.
