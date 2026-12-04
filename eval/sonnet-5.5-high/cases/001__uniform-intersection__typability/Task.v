From Stdlib Require Import List Permutation.
Import ListNotations.

(* simple types *)
Inductive sty : Type :=
  | satom (x : nat)   (* type variable *)
  | sarr (s t : sty). (* function type *)

(* type-annotated lambda-terms *)
Inductive tm : Type :=
  | var (n : nat)           (* term variable *)
  | app (M N : tm)          (* application *)
  | lam (t : sty) (M : tm). (* type-annotated abstraction *)

(* simply typed lambda-calculus *)
(* stlc Gamma M s means that in the type environment Gamma the term M is assigned the type s *)
Inductive stlc (Gamma : list sty) : tm -> sty -> Prop :=
  | stlc_var x t : nth_error Gamma x = Some t -> stlc Gamma (var x) t
  | stlc_app M N s t : stlc Gamma M (sarr s t) -> stlc Gamma N s -> stlc Gamma (app M N) t
  | stlc_lam M s t : stlc (cons s Gamma) M t -> stlc Gamma (lam (sarr s t) M) (sarr s t).

Inductive nity : Type :=
  | niatom (x : nat) : nity
  | niarr (u : list nity) (A : nity) : nity.

(* type environment *)
Notation environment := (list (list nity)).

(* ssim s A means non-idempotent type A collapses to simple type s *)
Inductive ssim : sty -> nity -> Prop :=
  | ssim_atom x : ssim (satom x) (niatom x)
  | ssim_arr s t A u B : Forall (ssim s) (cons A u) -> ssim t B -> ssim (sarr s t) (niarr (cons A u) B).


(* environment permutation *)
Notation sty_permutation Gammas Deltas :=
  (forall x, @Permutation nity
    (concat (map (fun Gamma => nth x Gamma nil) Gammas))
    (concat (map (fun Delta => nth x Delta nil) Deltas))).

(* non-idempotently typed lambda-calculus *)
(* nitlc Gamma M A means that in the type environment Gamma the term M is assigned the type A *)
Inductive nitlc (Gamma : environment) : tm -> nity -> Prop :=
  | nitlc_var t x A :
      ssim t A ->
      In A (nth x Gamma nil) ->
      nitlc Gamma (var x) A
  | nitlc_app Gamma' Deltas M N u A :
      sty_permutation [Gamma] (Gamma' :: Deltas) ->
      nitlc Gamma' M (niarr u A) ->
      Forall2 (fun B Delta => nitlc Delta N B) u Deltas ->
      nitlc Gamma (app M N) A
  | nitlc_lam t M u A :
      ssim t (niarr u A) ->
      nitlc (cons u Gamma) M A ->
      nitlc Gamma (lam t M) (niarr u A).

From Stdlib Require Import Lia Arith.

(* ---------- helper development ---------- *)

Lemma ssim_arr_inv s t u B : ssim (sarr s t) (niarr u B) ->
  ssim t B /\ Forall (ssim s) u /\ u <> [].
Proof.
  intros H. inversion H; subst. repeat split; auto. discriminate.
Qed.

(* application of a set of types to a set of argument types *)
Definition App (X Y : nity -> Prop) (B : nity) : Prop :=
  exists u, X (niarr u B) /\ Forall Y u.

(* reducibility candidates over sets of non-idempotent types *)
Fixpoint R (s : sty) (X : nity -> Prop) : Prop :=
  (forall A, X A -> ssim s A) /\
  match s with
  | satom _ => exists A, X A
  | sarr s1 s2 => forall Y, R s1 Y -> R s2 (App X Y)
  end.

Lemma R_sub s X : R s X -> forall A, X A -> ssim s A.
Proof. destruct s; intros [h _]; exact h. Qed.

Lemma R_mono s : forall X X',
  R s X -> (forall A, X A -> X' A) -> (forall A, X' A -> ssim s A) -> R s X'.
Proof.
  induction s as [a|s1 IH1 s2 IH2]; intros X X' [HX Hm] Hsub Hss; simpl in *; split; auto.
  - destruct Hm as [A HA]. exists A. auto.
  - intros Y HY. eapply IH2.
    + apply Hm; exact HY.
    + intros B [u [h1 h2]]. exists u. auto.
    + intros B [u [h1 h2]]. apply Hss in h1. apply ssim_arr_inv in h1. tauto.
Qed.

Lemma R_full_ne s : R s (ssim s) /\ forall X, R s X -> exists A, X A.
Proof.
  induction s as [a|s1 [F1 N1] s2 [F2 N2]]; split.
  - simpl. split; auto. exists (niatom a). constructor.
  - intros X [_ [A HA]]. eauto.
  - simpl. split; auto. intros Y HY.
    eapply R_mono; [exact F2| | ].
    + intros B HB. destruct (N1 Y HY) as [C HC]. exists [C]. split.
      * constructor; [constructor; [exact (R_sub _ _ HY _ HC) | constructor] | exact HB].
      * constructor; [exact HC | constructor].
    + intros B [u [h1 h2]]. apply ssim_arr_inv in h1. tauto.
  - intros X [HX Hm]. destruct (N2 _ (Hm _ F1)) as [B [u [h1 h2]]]. eauto.
Qed.

Definition fit (Gamma0 : list sty) (rho : nat -> nity -> Prop) (G : environment) : Prop :=
  length G = length Gamma0 /\
  (forall x B, In B (nth x G nil) -> rho x B) /\
  (forall x, x < length Gamma0 -> nth x G nil <> nil).

Definition Sem Gamma0 rho t M (A : nity) : Prop :=
  ssim t A /\ exists G, fit Gamma0 rho G /\ nitlc G M A.

Lemma ctx_base Gamma0 : forall rho,
  (forall y, y < length Gamma0 -> exists B, rho y B) -> exists G, fit Gamma0 rho G.
Proof.
  induction Gamma0 as [|s G0 IH]; intros rho H.
  - exists nil. unfold fit. simpl. repeat split.
    + intros x B. destruct x; simpl; contradiction.
    + intros x Hx. lia.
  - destruct (IH (fun y => rho (S y))) as [G [h1 [h2 h3]]].
    + intros y Hy. apply H. simpl. lia.
    + destruct (H 0) as [B HB]; [simpl; lia|].
      exists ([B] :: G). unfold fit. simpl. repeat split.
      * auto.
      * intros x C. destruct x; simpl.
        -- intros [<-|[]]. exact HB.
        -- apply h2.
      * intros x Hx. destruct x; simpl.
        -- discriminate.
        -- apply h3. lia.
Qed.

Lemma ctx_mark Gamma0 : forall rho x A,
  (forall y, y < length Gamma0 -> exists B, rho y B) -> rho x A -> x < length Gamma0 ->
  exists G, fit Gamma0 rho G /\ In A (nth x G nil).
Proof.
  induction Gamma0 as [|s G0 IH]; intros rho x A H HA Hx.
  - simpl in Hx. lia.
  - destruct x as [|x].
    + destruct (ctx_base G0 (fun y => rho (S y))) as [G [h1 [h2 h3]]].
      * intros y Hy. apply H. simpl. lia.
      * exists ([A] :: G). unfold fit. simpl. repeat split.
        -- auto.
        -- intros z C. destruct z; simpl.
           ++ intros [<-|[]]. exact HA.
           ++ apply h2.
        -- intros z Hz. destruct z; simpl.
           ++ discriminate.
           ++ apply h3. lia.
        -- auto.
    + destruct (IH (fun y => rho (S y)) x A) as [G [[h1 [h2 h3]] h4]].
      * intros y Hy. apply H. simpl. lia.
      * exact HA.
      * simpl in Hx. lia.
      * destruct (H 0) as [B HB]; [simpl; lia|].
        exists ([B] :: G). unfold fit. simpl. repeat split.
        -- auto.
        -- intros z C. destruct z; simpl.
           ++ intros [<-|[]]. exact HB.
           ++ apply h2.
        -- intros z Hz. destruct z; simpl.
           ++ discriminate.
           ++ apply h3. lia.
        -- exact h4.
Qed.

Definition sumenv (n : nat) (Gs : list environment) : environment :=
  map (fun x => concat (map (fun G => nth x G nil) Gs)) (seq 0 n).

Lemma length_sumenv n Gs : length (sumenv n Gs) = n.
Proof. unfold sumenv. rewrite length_map, length_seq. reflexivity. Qed.

Lemma nth_sumenv_lt n Gs x : x < n ->
  nth x (sumenv n Gs) nil = concat (map (fun G => nth x G nil) Gs).
Proof.
  intros H. unfold sumenv.
  rewrite (nth_indep _ nil ((fun x => concat (map (fun G => nth x G nil) Gs)) 0)) by (rewrite length_map, length_seq; exact H).
  pose proof (map_nth (fun x => concat (map (fun G => nth x G nil) Gs)) (seq 0 n) 0 x) as E.
  rewrite seq_nth in E by exact H. exact E.
Qed.

Lemma nth_sumenv_ge n Gs x : n <= x -> nth x (sumenv n Gs) nil = nil.
Proof.
  intros H. apply nth_overflow. rewrite length_sumenv. exact H.
Qed.

Lemma concat_nth_nil n x (Gs : list environment) : n <= x -> Forall (fun G => length G = n) Gs ->
  concat (map (fun G : environment => nth x G nil) Gs) = nil.
Proof.
  intros Hx. induction 1 as [|G Gs h1 h2 IH]; simpl; [reflexivity|].
  rewrite IH. rewrite nth_overflow by lia. reflexivity.
Qed.

Lemma lt_ge_dec x n : {x < n} + {n <= x}.
Proof. destruct (le_lt_dec n x) as [h|h]; [right|left]; exact h. Qed.

Lemma merge_ok Gamma0 rho G1 Gs :
  Forall (fit Gamma0 rho) (G1 :: Gs) ->
  fit Gamma0 rho (sumenv (length Gamma0) (G1 :: Gs)) /\
  sty_permutation [sumenv (length Gamma0) (G1 :: Gs)] (G1 :: Gs).
Proof.
  intros HF.
  assert (HL : Forall (fun G => length G = length Gamma0) (G1 :: Gs)).
  { eapply Forall_impl; [|exact HF]. intros G [h _]. exact h. }
  split.
  - unfold fit. repeat split.
    + apply length_sumenv.
    + intros x B HB. destruct (lt_ge_dec x (length Gamma0)) as [Hx|Hx].
      * rewrite nth_sumenv_lt in HB by exact Hx.
        apply in_concat in HB. destruct HB as [l [h1 h2]].
        apply in_map_iff in h1. destruct h1 as [G [<- hG]].
        rewrite Forall_forall in HF. destruct (HF G hG) as [_ [h _]]. eauto.
      * rewrite nth_sumenv_ge in HB by exact Hx. destruct HB.
    + intros x Hx. rewrite nth_sumenv_lt by exact Hx.
      inversion HF as [|? ? [_ [_ h]] _]; subst.
      specialize (h x Hx). simpl. intros E. apply h.
      destruct (nth x G1 nil); [reflexivity | discriminate E].
  - intros x. destruct (lt_ge_dec x (length Gamma0)) as [Hx|Hx].
    + simpl. rewrite app_nil_r. rewrite nth_sumenv_lt by exact Hx. reflexivity.
    + simpl. rewrite app_nil_r. rewrite nth_sumenv_ge by exact Hx.
      inversion HL as [|? ? h1 h2]; subst.
      rewrite (concat_nth_nil _ _ Gs Hx h2). rewrite nth_overflow by lia. reflexivity.
Qed.

Lemma Forall_exists_Forall2 {A B} (P : A -> B -> Prop) (l : list A) :
  Forall (fun a => exists b, P a b) l -> exists l', Forall2 P l l'.
Proof.
  induction 1 as [|a l [b hb] h IH].
  - exists nil. constructor.
  - destruct IH as [l' IH]. exists (b :: l'). constructor; auto.
Qed.

Lemma rho_ne Gamma0 rho :
  (forall x s, nth_error Gamma0 x = Some s -> R s (rho x)) ->
  forall y, y < length Gamma0 -> exists B, rho y B.
Proof.
  intros H y Hy. destruct (nth_error Gamma0 y) as [s|] eqn:E.
  - exact (proj2 (R_full_ne s) _ (H _ _ E)).
  - apply nth_error_None in E. lia.
Qed.

Lemma main Gamma0 M t : stlc Gamma0 M t -> forall rho,
  (forall x s, nth_error Gamma0 x = Some s -> R s (rho x)) ->
  R t (Sem Gamma0 rho t M).
Proof.
  intros H. induction H as [Gamma x t Hx | Gamma M N s t HM IHM HN IHN | Gamma M s t HM IHM];
    intros rho Hrho.
  - eapply R_mono; [exact (Hrho _ _ Hx)| |].
    + intros A HA. split; [exact (R_sub _ _ (Hrho _ _ Hx) _ HA)|].
      assert (Hl : x < length Gamma) by (apply nth_error_Some; rewrite Hx; discriminate).
      destruct (ctx_mark Gamma rho x A (rho_ne _ _ Hrho) HA Hl) as [G [h1 h2]].
      exists G. split; [exact h1|]. econstructor; [exact (R_sub _ _ (Hrho _ _ Hx) _ HA)| exact h2].
    + intros A [h _]. exact h.
  - pose proof (IHM rho Hrho) as RM. pose proof (IHN rho Hrho) as RN.
    pose proof (proj2 RM _ RN) as RA.
    eapply R_mono; [exact RA| |].
    + intros A [u [[hs [Gp [hfp hp]]] hu]].
      apply ssim_arr_inv in hs.
      split; [tauto|].
      assert (Hu : Forall (fun B => exists D, fit Gamma rho D /\ nitlc D N B) u).
      { eapply Forall_impl; [|exact hu]. intros B [_ [D hD]]. eauto. }
      destruct (Forall_exists_Forall2 _ _ Hu) as [Ds hDs].
      assert (HF : Forall (fit Gamma rho) (Gp :: Ds)).
      { constructor; [exact hfp|]. clear -hDs.
        induction hDs as [|? ? ? ? [h _] _ IH]; constructor; auto. }
      destruct (merge_ok Gamma rho Gp Ds HF) as [hf hperm].
      exists (sumenv (length Gamma) (Gp :: Ds)). split; [exact hf|].
      econstructor; [exact hperm | exact hp | ].
      eapply Forall2_impl; [|exact hDs]. intros B D [_ h]. exact h.
    + intros A [h _]. exact h.
  - split.
    + intros A [h _]. exact h.
    + intros Y HY.
      pose (rho'' := fun k => match k with 0 => Y | S k' => rho k' end).
      assert (RP : R t (Sem (s :: Gamma) rho'' t M)).
      { apply IHM. intros x s' Hx. destruct x as [|x]; simpl in *.
        - injection Hx as <-. exact HY.
        - exact (Hrho _ _ Hx). }
      eapply R_mono; [exact RP| |].
      * intros B [hsB [G [[h1 [h2 h3]] hG]]].
        destruct G as [|u G]; [simpl in h1; discriminate|].
        simpl in h1. injection h1 as h1.
        assert (Hu : u <> nil) by (apply (h3 0); simpl; lia).
        assert (HuY : Forall Y u).
        { apply Forall_forall. intros C HC. exact (h2 0 C HC). }
        assert (HuS : Forall (ssim s) u).
        { eapply Forall_impl; [|exact HuY]. intros C hC. exact (R_sub _ _ HY _ hC). }
        exists u. split; [|exact HuY].
        destruct u as [|A0 u0]; [congruence|].
        assert (Hss : ssim (sarr s t) (niarr (A0 :: u0) B)).
        { inversion HuS; subst. constructor; auto. }
        split; [exact Hss|].
        exists G. split.
        -- unfold fit. repeat split; [auto| | ].
           ++ intros x C hC. exact (h2 (S x) C hC).
           ++ intros x Hx. exact (h3 (S x) ltac:(simpl; lia)).
        -- constructor; [exact Hss | exact hG].
      * intros B [u [[hs _] _]]. apply ssim_arr_inv in hs. tauto.
Qed.

Lemma fit_forall2 Gamma0 : forall G, length G = length Gamma0 ->
  (forall x s, nth_error Gamma0 x = Some s ->
     nth x G nil <> nil /\ Forall (ssim s) (nth x G nil)) ->
  Forall2 (fun s u => u <> [] /\ Forall (ssim s) u) Gamma0 G.
Proof.
  induction Gamma0 as [|s G0 IH]; intros G Hl H; destruct G as [|u G]; simpl in Hl; try discriminate.
  - constructor.
  - constructor.
    + exact (H 0 s eq_refl).
    + apply IH; [lia|]. intros x s' Hx. exact (H (S x) s' Hx).
Qed.

Theorem nitlc_type_inference M Gamma0 t : stlc Gamma0 M t ->
  exists Gamma A,
    nitlc Gamma M A /\
    Forall2 (fun s u => u <> [] /\ Forall (ssim s) u) Gamma0 Gamma /\
    ssim t A.
Proof.
  intros H.
  pose (rho := fun x => match nth_error Gamma0 x with Some s => ssim s | None => fun _ : nity => False end).
  assert (Hrho : forall x s, nth_error Gamma0 x = Some s -> R s (rho x)).
  { intros x s Hx. unfold rho. rewrite Hx. exact (proj1 (R_full_ne s)). }
  pose proof (main _ _ _ H rho Hrho) as RM.
  destruct (proj2 (R_full_ne t) _ RM) as [A [hA [G [[h1 [h2 h3]] hG]]]].
  exists G, A. split; [exact hG|]. split; [|exact hA].
  apply fit_forall2; [exact h1|].
  intros x s Hx. split.
  - apply h3. apply nth_error_Some. rewrite Hx. discriminate.
  - apply Forall_forall. intros B HB. apply h2 in HB. unfold rho in HB. rewrite Hx in HB. exact HB.
Qed.
