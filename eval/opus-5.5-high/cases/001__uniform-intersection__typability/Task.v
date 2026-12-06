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


From Stdlib Require Import Arith Lia.

(* ---------- renaming and substitution ---------- *)

Definition upren (xi : nat -> nat) (x : nat) : nat :=
  match x with 0 => 0 | S y => S (xi y) end.

Fixpoint ren (xi : nat -> nat) (M : tm) : tm :=
  match M with
  | var x => var (xi x)
  | app M N => app (ren xi M) (ren xi N)
  | lam t M => lam t (ren (upren xi) M)
  end.

Definition up (sigma : nat -> tm) (x : nat) : tm :=
  match x with 0 => var 0 | S y => ren S (sigma y) end.

Fixpoint subst (sigma : nat -> tm) (M : tm) : tm :=
  match M with
  | var x => sigma x
  | app M N => app (subst sigma M) (subst sigma N)
  | lam t M => lam t (subst (up sigma) M)
  end.

Definition scons (N : tm) (sigma : nat -> tm) (x : nat) : tm :=
  match x with 0 => N | S y => sigma y end.

Fixpoint upn (i : nat) (sigma : nat -> tm) : nat -> tm :=
  match i with 0 => sigma | S i => up (upn i sigma) end.

Definition lift (i k : nat) (x : nat) : nat := if Nat.ltb x i then x else k + x.

Lemma ren_ext M : forall xi zeta, (forall x, xi x = zeta x) -> ren xi M = ren zeta M.
Proof.
  induction M; intros xi zeta H; simpl; f_equal; auto.
  apply IHM. intros [|x]; simpl; auto.
Qed.

Lemma subst_ext M : forall sigma tau, (forall x, sigma x = tau x) -> subst sigma M = subst tau M.
Proof.
  induction M; intros sigma tau H; simpl; f_equal; auto.
  apply IHM. intros [|x]; simpl; auto. rewrite H; reflexivity.
Qed.

Lemma ren_ren M : forall xi zeta, ren xi (ren zeta M) = ren (fun x => xi (zeta x)) M.
Proof.
  induction M; intros xi zeta; simpl; f_equal; auto.
  rewrite IHM. apply ren_ext. intros [|x]; reflexivity.
Qed.

Lemma ren_id M : forall xi, (forall x, xi x = x) -> ren xi M = M.
Proof.
  induction M; intros xi H; simpl; f_equal; auto.
  apply IHM. intros [|x]; simpl; auto.
Qed.

Lemma ren_subst M : forall xi sigma, ren xi (subst sigma M) = subst (fun x => ren xi (sigma x)) M.
Proof.
  induction M; intros xi sigma; simpl; f_equal; auto.
  rewrite IHM. apply subst_ext. intros [|x]; simpl; auto.
  rewrite !ren_ren. apply ren_ext. intros; reflexivity.
Qed.

Lemma subst_ren M : forall sigma xi, subst sigma (ren xi M) = subst (fun x => sigma (xi x)) M.
Proof.
  induction M; intros sigma xi; simpl; f_equal; auto.
  rewrite IHM. apply subst_ext. intros [|x]; simpl; auto.
Qed.

Lemma subst_subst M : forall sigma tau, subst sigma (subst tau M) = subst (fun x => subst sigma (tau x)) M.
Proof.
  induction M; intros sigma tau; simpl; f_equal; auto.
  rewrite IHM. apply subst_ext. intros [|x]; simpl; auto.
  rewrite subst_ren, ren_subst. apply subst_ext. intros; reflexivity.
Qed.

Lemma subst_var_ren M : forall xi, subst (fun x => var (xi x)) M = ren xi M.
Proof.
  induction M; intros xi; simpl; f_equal; auto.
  rewrite <- IHM. apply subst_ext. intros [|x]; reflexivity.
Qed.

Lemma subst_var M : subst var M = M.
Proof.
  change (subst (fun x => var ((fun y => y) x)) M = M).
  rewrite subst_var_ren. apply ren_id. auto.
Qed.

Lemma ren_beta xi M N :
  ren xi (subst (scons N var) M) = subst (scons (ren xi N) var) (ren (upren xi) M).
Proof.
  rewrite ren_subst, subst_ren. apply subst_ext. intros [|x]; reflexivity.
Qed.

Lemma upn_lt N : forall i x, x < i -> upn i (scons N var) x = var x.
Proof.
  induction i; intros x H; [lia|].
  destruct x as [|x]; simpl; [reflexivity|].
  rewrite IHi by lia. reflexivity.
Qed.

Lemma upn_eq N : forall i, upn i (scons N var) i = ren (lift 0 i) N.
Proof.
  induction i; simpl.
  - symmetry. apply ren_id. intros. reflexivity.
  - rewrite IHi, ren_ren. apply ren_ext. intros. reflexivity.
Qed.

Lemma upn_gt N : forall i x, i < x -> upn i (scons N var) x = var (x - 1).
Proof.
  induction i; intros x H; destruct x as [|x]; try lia; simpl.
  - f_equal. lia.
  - rewrite IHi by lia. simpl. f_equal. lia.
Qed.

Lemma upren_lift i k x : upren (lift i k) x = lift (S i) k x.
Proof.
  unfold lift. destruct x as [|x]; [reflexivity|].
  change (Nat.ltb (S x) (S i)) with (Nat.ltb x i).
  cbn [upren]. destruct (Nat.ltb_spec x i); lia.
Qed.

(* ---------- simple typing ---------- *)

Lemma stlc_ren Gamma M t : stlc Gamma M t -> forall Delta xi,
  (forall x s, nth_error Gamma x = Some s -> nth_error Delta (xi x) = Some s) ->
  stlc Delta (ren xi M) t.
Proof.
  induction 1; intros Delta xi Hxi; simpl.
  - constructor. auto.
  - econstructor; eauto.
  - constructor. apply IHstlc. intros [|x] s'; simpl; auto.
Qed.

Lemma stlc_subst Gamma M t : stlc Gamma M t -> forall Delta sigma,
  (forall x s, nth_error Gamma x = Some s -> stlc Delta (sigma x) s) ->
  stlc Delta (subst sigma M) t.
Proof.
  induction 1; intros Delta sigma Hs; simpl.
  - auto.
  - econstructor; eauto.
  - constructor. apply IHstlc. intros [|x] s'; simpl.
    + intros [= <-]. constructor. reflexivity.
    + intros Hx. eapply stlc_ren; [apply Hs; exact Hx|]. intros y s''. simpl. auto.
Qed.

(* ---------- environments ---------- *)

Fixpoint merge (G1 G2 : environment) : environment :=
  match G1, G2 with
  | [], _ => G2
  | _, [] => G1
  | u :: G1', v :: G2' => (u ++ v) :: merge G1' G2'
  end.

Definition mergeall (Gs : list environment) : environment := fold_right merge [] Gs.

Fixpoint ins (i k : nat) (G : environment) : environment :=
  match i with
  | 0 => repeat [] k ++ G
  | S i' => match G with [] => [] | u :: G' => u :: ins i' k G' end
  end.

Fixpoint del (i k : nat) (G : environment) : environment :=
  match i with
  | 0 => skipn k G
  | S i' => match G with [] => [] | u :: G' => u :: del i' k G' end
  end.

Definition single (i : nat) (A : nity) : environment := repeat [] i ++ [[A]].

Lemma nth_nil' {X} n (d : X) : nth n [] d = d.
Proof. destruct n; reflexivity. Qed.

Lemma nth_merge G1 : forall G2 x, nth x (merge G1 G2) nil = nth x G1 nil ++ nth x G2 nil.
Proof.
  induction G1 as [|u G1 IH]; intros [|v G2] x; destruct x; simpl; rewrite ?nth_nil', ?app_nil_r; auto.
Qed.


Lemma nth_mergeall Gs x : nth x (mergeall Gs) nil = concat (map (fun D => nth x D nil) Gs).
Proof.
  induction Gs as [|G Gs IH]; simpl.
  - apply nth_nil'.
  - rewrite nth_merge, IH. reflexivity.
Qed.

Lemma nth_tl (G : environment) x : nth x (tl G) nil = nth (S x) G nil.
Proof. destruct G; [destruct x|]; reflexivity. Qed.

Lemma nth_skipn' (G : environment) : forall k x, nth x (skipn k G) nil = nth (k + x) G nil.
Proof.
  induction G as [|u G IH]; intros [|k] x; auto.
  - rewrite skipn_nil, !nth_nil'. reflexivity.
  - simpl skipn. rewrite IH. reflexivity.
Qed.

Lemma nth_firstn' (G : environment) : forall i x,
  nth x (firstn i G) nil = if Nat.ltb x i then nth x G nil else [].
Proof.
  induction G as [|u G IH]; intros i x.
  - rewrite firstn_nil, !nth_nil'. destruct (Nat.ltb x i); reflexivity.
  - destruct i as [|i]; [destruct x; reflexivity|].
    destruct x as [|x]; [reflexivity|]. simpl firstn. simpl nth. rewrite IH. reflexivity.
Qed.

Lemma nth_repeat_nil k x : nth x (repeat (@nil nity) k) nil = [].
Proof. revert x; induction k; intros [|x]; simpl; auto. Qed.

Lemma nth_single i A x : nth x (single i A) nil = if Nat.eqb x i then [A] else [].
Proof.
  unfold single. revert x; induction i; intros [|x]; try reflexivity.
  - destruct x; reflexivity.
  - simpl. rewrite IHi. reflexivity.
Qed.

Definition sel_ins (i k y : nat) : option nat :=
  if Nat.ltb y i then Some y else if Nat.ltb y (i + k) then None else Some (y - k).

Lemma nth_ins i : forall k G y,
  nth y (ins i k G) nil = match sel_ins i k y with Some z => nth z G nil | None => [] end.
Proof.
  unfold sel_ins. induction i; intros k G y; simpl.
  - destruct (Nat.ltb_spec y k).
    + rewrite app_nth1 by (rewrite repeat_length; lia). apply nth_repeat_nil.
    + rewrite app_nth2 by (rewrite repeat_length; lia). rewrite repeat_length. reflexivity.
  - destruct G as [|u G].
    + rewrite nth_nil'.
      repeat match goal with |- context [if ?b then _ else _] => destruct b end;
      rewrite ?nth_nil'; reflexivity.
    + destruct y as [|y]; [reflexivity|]. simpl nth at 1. rewrite IHi.
      change (Nat.ltb (S y) (S i)) with (Nat.ltb y i).
      change (Nat.ltb (S y) (S (i + k))) with (Nat.ltb y (i + k)).
      destruct (Nat.ltb_spec y i); [reflexivity|].
      destruct (Nat.ltb_spec y (i + k)); [reflexivity|].
      replace (S y - k) with (S (y - k)) by lia. reflexivity.
Qed.

Lemma nth_ins_lift i k G y : nth (lift i k y) (ins i k G) nil = nth y G nil.
Proof.
  rewrite nth_ins. unfold sel_ins, lift.
  destruct (Nat.ltb_spec y i).
  - rewrite (proj2 (Nat.ltb_lt y i) H). reflexivity.
  - destruct (Nat.ltb_spec (k + y) i); [lia|].
    destruct (Nat.ltb_spec (k + y) (i + k)); [lia|].
    f_equal. lia.
Qed.

Lemma nth_del i : forall k G y, nth y (del i k G) nil = nth (lift i k y) G nil.
Proof.
  unfold lift. induction i; intros k G y; simpl.
  - apply nth_skipn'.
  - destruct G as [|u G].
    + rewrite !nth_nil'. reflexivity.
    + destruct y as [|y]; [reflexivity|]. simpl nth at 1. rewrite IHi.
      change (Nat.ltb (S y) (S i)) with (Nat.ltb y i).
      destruct (Nat.ltb_spec y i); [reflexivity|].
      replace (k + S y) with (S (k + y)) by lia. reflexivity.
Qed.

Lemma concat_map_nil {X Y} (f : X -> list Y) l :
  (forall x, In x l -> f x = []) -> concat (map f l) = [].
Proof.
  induction l; simpl; intros H; auto. rewrite H by auto. simpl. auto.
Qed.

Lemma pw_perm (F : environment -> environment) (sel : nat -> option nat) :
  (forall D x, nth x (F D) nil = match sel x with Some y => nth y D nil | None => [] end) ->
  forall G G1 Ds, sty_permutation [G] (G1 :: Ds) -> sty_permutation [F G] (F G1 :: map F Ds).
Proof.
  intros HF G G1 Ds Hp x. simpl. rewrite map_map, !HF.
  destruct (sel x) as [y|] eqn:E.
  - replace (map (fun D => nth x (F D) nil) Ds) with (map (fun D => nth y D nil) Ds).
    + apply (Hp y).
    + apply map_ext. intros D. rewrite HF, E. reflexivity.
  - rewrite concat_map_nil; [reflexivity|]. intros D _. rewrite HF, E. reflexivity.
Qed.

Lemma Forall2_map_r {X Y} (P : X -> Y -> Prop) (Q : X -> Y -> Prop) (F : Y -> Y) l1 l2 :
  Forall2 P l1 l2 -> (forall a b, P a b -> Q a (F b)) -> Forall2 Q l1 (map F l2).
Proof. induction 1; simpl; constructor; auto. Qed.

Lemma Forall2_forall_l {X Y} (P : X -> Y -> Prop) (Q : X -> Prop) l1 l2 :
  Forall2 P l1 l2 -> (forall a b, In b l2 -> P a b -> Q a) -> Forall Q l1.
Proof. induction 1; intros H'; constructor; eauto using in_eq, in_cons. Qed.

Lemma perm_shuffle {X} (a b c d : list X) :
  Permutation ((a ++ b) ++ (c ++ d)) ((a ++ c) ++ (b ++ d)).
Proof.
  rewrite <- !app_assoc. apply Permutation_app_head.
  rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
Qed.

(* ---------- structural lemmas for nitlc ---------- *)

Lemma nitlc_ssim M : forall G A, nitlc G M A -> exists t, ssim t A.
Proof.
  induction M; intros G A H; inversion H; subst; eauto.
  destruct (IHM1 _ _ H3) as [t' Ht']. inversion Ht'; subst. eauto.
Qed.

Lemma nitlc_weak M : forall G A, nitlc G M A -> forall G' J,
  (forall x, Permutation (nth x G' nil) (nth x G nil ++ nth x J nil)) -> nitlc G' M A.
Proof.
  induction M; intros G A H G' J HJ; inversion H; subst.
  - econstructor; [eassumption|]. eapply Permutation_in; [symmetry; apply HJ|].
    apply in_or_app. auto.
  - apply nitlc_app with (Gamma' := merge Gamma' J) (Deltas := Deltas) (u := u).
    + intros x. specialize (HJ x). specialize (H2 x). simpl in *. rewrite nth_merge.
      rewrite app_nil_r in *. rewrite HJ, H2.
      rewrite <- !app_assoc. apply Permutation_app_head. apply Permutation_app_comm.
    + eapply IHM1; [eassumption|]. intros x. rewrite nth_merge. reflexivity.
    + assumption.
  - constructor; [assumption|]. apply (IHM _ _ H4 (u :: G') ([] :: J)).
    intros [|x]; simpl; [rewrite app_nil_r; reflexivity|]. apply HJ.
Qed.

Lemma nitlc_ren M : forall i k G A, nitlc G M A -> nitlc (ins i k G) (ren (lift i k) M) A.
Proof.
  induction M; intros i k G A H; inversion H; subst; simpl.
  - econstructor; [eassumption|]. rewrite nth_ins_lift. assumption.
  - apply nitlc_app with (Gamma' := ins i k Gamma') (Deltas := map (ins i k) Deltas) (u := u).
    + apply (pw_perm (ins i k) (sel_ins i k)); [|assumption].
      intros. apply nth_ins.
    + auto.
    + eapply Forall2_map_r; [eassumption|]. simpl. auto.
  - constructor; [assumption|].
    rewrite (ren_ext M _ (lift (S i) k)) by apply upren_lift.
    apply (IHM (S i) k (u :: G)). assumption.
Qed.

Lemma nitlc_unren M : forall i k G A, nitlc G (ren (lift i k) M) A -> nitlc (del i k G) M A.
Proof.
  induction M; intros i k G A H; simpl in H; inversion H; subst.
  - econstructor; [eassumption|]. rewrite nth_del. assumption.
  - apply nitlc_app with (Gamma' := del i k Gamma') (Deltas := map (del i k) Deltas) (u := u).
    + apply (pw_perm (del i k) (fun y => Some (lift i k y))); [|assumption].
      intros. apply nth_del.
    + auto.
    + eapply Forall2_map_r; [eassumption|]. simpl. auto.
  - constructor; [assumption|].
    rewrite (ren_ext M _ (lift (S i) k)) in H4 by apply upren_lift.
    apply (IHM (S i) k (u :: G)). assumption.
Qed.

(* ---------- inversion lemmas ---------- *)

Lemma nitlc_var_inv G x A : nitlc G (var x) A -> (exists t, ssim t A) /\ In A (nth x G nil).
Proof. intros H; inversion H; subst; eauto. Qed.

Lemma nitlc_app_inv G M N A : nitlc G (app M N) A -> exists Ga Ds u,
  sty_permutation [G] (Ga :: Ds) /\ nitlc Ga M (niarr u A) /\ Forall2 (fun B D => nitlc D N B) u Ds.
Proof. intros H; inversion H; subst; eauto 10. Qed.

Lemma nitlc_lam_inv G t M A : nitlc G (lam t M) A -> exists u A',
  A = niarr u A' /\ ssim t (niarr u A') /\ nitlc (u :: G) M A'.
Proof. intros H; inversion H; subst; eauto 10. Qed.

Lemma stlc_app_inv Gamma M N t : stlc Gamma (app M N) t -> exists s, stlc Gamma M (sarr s t) /\ stlc Gamma N s.
Proof. intros H; inversion H; subst; eauto. Qed.

Lemma stlc_lam_inv Gamma tau M t : stlc Gamma (lam tau M) t -> exists s t',
  tau = sarr s t' /\ t = sarr s t' /\ stlc (s :: Gamma) M t'.
Proof. intros H; inversion H; subst; eauto 10. Qed.

Lemma nitlc_eq_env G G' M A : (forall x, nth x G' nil = nth x G nil) -> nitlc G M A -> nitlc G' M A.
Proof.
  intros HG H. apply (nitlc_weak M G A H G' []). intros x. rewrite HG, nth_nil', app_nil_r. reflexivity.
Qed.

Lemma nth_cons_tl (G : environment) x : nth x (nth 0 G nil :: tl G) nil = nth x G nil.
Proof. destruct G; destruct x; try reflexivity. apply nth_nil'. Qed.

(* ---------- well-formed environments ---------- *)

Definition env_ok (Gamma : list sty) (G : environment) : Prop :=
  forall x, match nth_error Gamma x with
  | Some s => Forall (ssim s) (nth x G nil)
  | None => nth x G nil = []
  end.

Lemma env_ok_incl Gamma G G' : env_ok Gamma G ->
  (forall x, incl (nth x G' nil) (nth x G nil)) -> env_ok Gamma G'.
Proof.
  intros H Hi x. specialize (H x). specialize (Hi x). destruct (nth_error Gamma x).
  - rewrite Forall_forall in *. auto.
  - rewrite H in Hi. destruct (nth x G' nil) as [|a l]; auto.
    exfalso. apply (Hi a). left. reflexivity.
Qed.

Lemma env_ok_merge Gamma G1 G2 : env_ok Gamma G1 -> env_ok Gamma G2 -> env_ok Gamma (merge G1 G2).
Proof.
  intros H1 H2 x. specialize (H1 x). specialize (H2 x). rewrite nth_merge.
  destruct (nth_error Gamma x).
  - apply Forall_app; auto.
  - rewrite H1, H2. reflexivity.
Qed.

Lemma env_ok_ins Gamma E G : env_ok Gamma G -> env_ok (E ++ Gamma) (ins 0 (length E) G).
Proof.
  intros H x. rewrite nth_ins. unfold sel_ins.
  destruct (Nat.ltb_spec x 0); [lia|].
  destruct (Nat.ltb_spec x (0 + length E)).
  - destruct (nth_error (E ++ Gamma) x); [constructor|reflexivity].
  - rewrite nth_error_app2 by lia. apply H.
Qed.

Lemma incl_concat_map {X Y} (f : X -> list Y) a l : In a l -> incl (f a) (concat (map f l)).
Proof. intros Ha y Hy. apply in_concat. exists (f a). split; auto. apply in_map. auto. Qed.

Lemma split_incl G Ga Ds : sty_permutation [G] (Ga :: Ds) ->
  (forall x, incl (nth x Ga nil) (nth x G nil)) /\
  (forall x, incl (concat (map (fun D => nth x D nil) Ds)) (nth x G nil)).
Proof.
  intros Hp. split; intros x a Ha; specialize (Hp x); simpl in Hp; rewrite app_nil_r in Hp;
    apply (Permutation_in _ (Permutation_sym Hp)); apply in_or_app; auto.
Qed.

Lemma lift0 k x : lift 0 k x = k + x.
Proof. reflexivity. Qed.

Lemma stlc_mono Gamma M t E : stlc Gamma M t -> stlc (E ++ Gamma) (ren (lift 0 (length E)) M) t.
Proof.
  intros H. apply (stlc_ren _ _ _ H). intros x s Hx. rewrite lift0, nth_error_app2 by lia.
  replace (length E + x - length E) with x by lia. assumption.
Qed.

(* ---------- consistency of nitlc derivations with simple types ---------- *)

Lemma consistency Gamma P t : stlc Gamma P t -> forall G A, nitlc G P A -> env_ok Gamma G -> ssim t A.
Proof.
  induction 1 as [Gamma x t Hx | Gamma M N s t HM IHM HN IHN | Gamma M s t HM IHM]; intros G A HG Hok.
  - destruct (nitlc_var_inv _ _ _ HG) as [_ HA]. specialize (Hok x). rewrite Hx in Hok.
    rewrite Forall_forall in Hok. auto.
  - destruct (nitlc_app_inv _ _ _ _ HG) as [Ga [Ds [u [Hp [HGa _]]]]].
    assert (H1 := IHM _ _ HGa (env_ok_incl _ _ _ Hok (proj1 (split_incl _ _ _ Hp)))).
    inversion H1; subst; auto.
  - destruct (nitlc_lam_inv _ _ _ _ HG) as [u [A' [-> [Hs _]]]]. exact Hs.
Qed.

(* ---------- anti-substitution ---------- *)

Definition skipi (i x : nat) : nat := if Nat.ltb x i then x else S x.
Definition shd (i : nat) (D : environment) (x : nat) : list nity :=
  if Nat.ltb x i then [] else nth (x - i) D nil.

Lemma nth_ins_skipi i G x : nth (skipi i x) (ins i 1 G) nil = nth x G nil.
Proof.
  unfold skipi. destruct (Nat.ltb_spec x i); rewrite nth_ins; unfold sel_ins;
  repeat match goal with |- context [Nat.ltb ?a ?b] => destruct (Nat.ltb_spec a b) end;
    try lia; f_equal; lia.
Qed.

Lemma nth_ins_i i G : nth i (ins i 1 G) nil = [].
Proof.
  rewrite nth_ins. unfold sel_ins.
  repeat match goal with |- context [Nat.ltb ?a ?b] => destruct (Nat.ltb_spec a b) end;
    try lia; reflexivity.
Qed.

Lemma anti_subst N : forall M i G A, nitlc G (subst (upn i (scons N var)) M) A ->
  exists G' Ds, nitlc G' M A /\ Forall2 (fun B D => nitlc D N B) (nth i G' nil) Ds /\
  forall x, Permutation (nth x G nil) (nth (skipi i x) G' nil ++ concat (map (fun D => shd i D x) Ds)).
Proof.
  induction M as [n | M1 IHM1 M2 IHM2 | tau M IHM]; intros i G A H.
  - simpl in H. destruct (lt_eq_lt_dec n i) as [[Hlt|Heq]|Hgt].
    + rewrite upn_lt in H by assumption.
      destruct (nitlc_var_inv _ _ _ H) as [[t Ht] HA].
      exists (ins i 1 G), []. split; [|split].
      * econstructor; [eassumption|].
        replace n with (skipi i n) at 1 by (unfold skipi; destruct (Nat.ltb_spec n i); lia).
        rewrite nth_ins_skipi. assumption.
      * rewrite nth_ins_i. constructor.
      * intros x. rewrite nth_ins_skipi. simpl. rewrite app_nil_r. reflexivity.
    + subst n. rewrite upn_eq in H. apply (nitlc_unren N 0 i) in H.
      destruct (nitlc_ssim _ _ _ H) as [t Ht].
      exists (merge (firstn i G) (single i A)), [del 0 i G]. split; [|split].
      * econstructor; [eassumption|]. rewrite nth_merge, nth_single, Nat.eqb_refl.
        apply in_or_app. right. left. reflexivity.
      * rewrite nth_merge, nth_single, Nat.eqb_refl, nth_firstn', Nat.ltb_irrefl.
        simpl. constructor; [assumption|constructor].
      * intros x. rewrite nth_merge, nth_single, nth_firstn'. simpl. rewrite app_nil_r.
        unfold shd, skipi. rewrite nth_skipn'. destruct (Nat.ltb_spec x i);
        repeat match goal with
        | |- context [Nat.ltb ?a ?b] => destruct (Nat.ltb_spec a b)
        | |- context [Nat.eqb ?a ?b] => destruct (Nat.eqb_spec a b)
        end; try lia; simpl; rewrite ?app_nil_r; try reflexivity.
        replace (i + (x - i)) with x by lia. reflexivity.
    + rewrite upn_gt in H by assumption.
      destruct (nitlc_var_inv _ _ _ H) as [[t Ht] HA].
      exists (ins i 1 G), []. split; [|split].
      * econstructor; [eassumption|].
        replace n with (skipi i (n - 1)) at 1 by (unfold skipi; destruct (Nat.ltb_spec (n - 1) i); lia).
        rewrite nth_ins_skipi. assumption.
      * rewrite nth_ins_i. constructor.
      * intros x. rewrite nth_ins_skipi. simpl. rewrite app_nil_r. reflexivity.
  - simpl in H. destruct (nitlc_app_inv _ _ _ _ H) as [Ga [Dbs [u [Hp [HM1 HM2]]]]].
    destruct (IHM1 i Ga _ HM1) as [Ga' [Dsa [HGa [HFa HPa]]]].
    assert (Hin : forall u Dbs, Forall2 (fun B D => nitlc D (subst (upn i (scons N var)) M2) B) u Dbs ->
      exists Es Dsb, Forall2 (fun B E => nitlc E M2 B) u Es /\
        Forall2 (fun B D => nitlc D N B) (concat (map (fun E => nth i E nil) Es)) Dsb /\
        forall x, Permutation (concat (map (fun D => nth x D nil) Dbs))
          (concat (map (fun E => nth (skipi i x) E nil) Es) ++ concat (map (fun D => shd i D x) Dsb))).
    { clear - IHM2. induction 1 as [|B Db u' Dbs' HB _ IH].
      - exists [], []. simpl. split; [constructor|split; [constructor|]]. intros. constructor.
      - destruct (IHM2 i Db B HB) as [E [DsE [HE [HFE HPE]]]].
        destruct IH as [Es [Dsb [HEs [HFb HPb]]]].
        exists (E :: Es), (DsE ++ Dsb). split; [constructor; auto|split].
        + simpl. apply Forall2_app; auto.
        + intros x. simpl. rewrite map_app, concat_app. rewrite (HPE x), (HPb x).
          apply perm_shuffle. }
    destruct (Hin _ _ HM2) as [Es [Dsb [HEs [HFb HPb]]]].
    exists (merge Ga' (mergeall Es)), (Dsa ++ Dsb). split; [|split].
    + apply nitlc_app with (Gamma' := Ga') (Deltas := Es) (u := u); [|assumption|assumption].
      intros x. simpl. rewrite nth_merge, nth_mergeall, !app_nil_r. reflexivity.
    + rewrite nth_merge, nth_mergeall. apply Forall2_app; assumption.
    + intros x. specialize (Hp x). simpl in Hp. rewrite app_nil_r in Hp.
      rewrite Hp, (HPa x), (HPb x). rewrite nth_merge, nth_mergeall, map_app, concat_app.
      apply perm_shuffle.
  - simpl in H. destruct (nitlc_lam_inv _ _ _ _ H) as [u0 [A0 [-> [Hs Hb]]]].
    destruct (IHM (S i) (u0 :: G) A0 Hb) as [G0 [Ds [H0 [HF HP]]]].
    exists (tl G0), Ds. split; [|split].
    + constructor; [assumption|].
      apply (nitlc_weak _ _ _ H0 (u0 :: tl G0) []). intros [|x].
      * change (nth 0 (u0 :: tl G0) nil) with u0. change (nth 0 (@nil (list nity)) nil) with (@nil nity).
        pose proof (HP 0) as H1. unfold skipi, shd in H1.
        change (Nat.ltb 0 (S i)) with true in H1. cbv beta iota in H1.
        rewrite concat_map_nil in H1 by auto. exact H1.
      * change (nth (S x) (u0 :: tl G0) nil) with (nth x (tl G0) nil).
        rewrite nth_tl, nth_nil', app_nil_r. reflexivity.
    + rewrite nth_tl. assumption.
    + intros x. rewrite nth_tl. pose proof (HP (S x)) as H1.
      change (nth (S x) (u0 :: G) nil) with (nth x G nil) in H1.
      replace (skipi (S i) (S x)) with (S (skipi i x)) in H1
        by (unfold skipi; change (Nat.ltb (S x) (S i)) with (Nat.ltb x i); destruct (Nat.ltb x i); reflexivity).
      exact H1.
Qed.

(* ---------- typability predicates and the logical relation ---------- *)

Definition T (Gamma : list sty) (M : tm) (t : sty) : Prop :=
  stlc Gamma M t /\ exists G A, nitlc G M A /\ env_ok Gamma G.

Definition Tn (Gamma : list sty) (M : tm) (t : sty) : Prop :=
  stlc Gamma M t /\ forall A, ssim t A -> exists G, nitlc G M A /\ env_ok Gamma G.

Lemma T_mono Gamma M t E : T Gamma M t -> T (E ++ Gamma) (ren (lift 0 (length E)) M) t.
Proof.
  intros [Hs [G [A [HG Hok]]]]. split; [apply stlc_mono; assumption|].
  exists (ins 0 (length E) G), A. split.
  - apply nitlc_ren. assumption.
  - apply env_ok_ins. assumption.
Qed.

Lemma Tn_mono Gamma M t E : Tn Gamma M t -> Tn (E ++ Gamma) (ren (lift 0 (length E)) M) t.
Proof.
  intros [Hs Hn]. split; [apply stlc_mono; assumption|].
  intros A HA. destruct (Hn A HA) as [G [HG Hok]].
  exists (ins 0 (length E) G). split.
  - apply nitlc_ren. assumption.
  - apply env_ok_ins. assumption.
Qed.

Lemma Tn_var Gamma x s : nth_error Gamma x = Some s -> Tn Gamma (var x) s.
Proof.
  intros Hx. split; [constructor; assumption|].
  intros A HA. exists (single x A). split.
  - econstructor; [eassumption|]. rewrite nth_single, Nat.eqb_refl. left. reflexivity.
  - intros y. rewrite nth_single. destruct (Nat.eqb_spec y x).
    + subst y. rewrite Hx. constructor; [assumption|constructor].
    + destruct (nth_error Gamma y); [constructor|reflexivity].
Qed.

Lemma Tn_app Gamma M N s t : Tn Gamma M (sarr s t) -> T Gamma N s -> Tn Gamma (app M N) t.
Proof.
  intros [HsM HM] [HsN [D [B [HD HokD]]]]. split; [econstructor; eassumption|].
  intros A HA. assert (HB : ssim s B) by (eapply consistency; eassumption).
  destruct (HM (niarr [B] A)) as [G [HG Hok]].
  { constructor; [constructor; [assumption|constructor]|assumption]. }
  exists (merge G D). split.
  - apply nitlc_app with (Gamma' := G) (Deltas := [D]) (u := [B]).
    + intros x. simpl. rewrite nth_merge, !app_nil_r. reflexivity.
    + assumption.
    + constructor; [assumption|constructor].
  - apply env_ok_merge; assumption.
Qed.

Fixpoint R (t : sty) (Gamma : list sty) (M : tm) : Prop :=
  match t with
  | satom a => T Gamma M (satom a)
  | sarr s t' => stlc Gamma M (sarr s t') /\
      forall E N, R s (E ++ Gamma) N -> R t' (E ++ Gamma) (app (ren (lift 0 (length E)) M) N)
  end.

Lemma R_stlc t Gamma M : R t Gamma M -> stlc Gamma M t.
Proof. destruct t; simpl; intros H; apply H. Qed.

Lemma R_mono t Gamma M E : R t Gamma M -> R t (E ++ Gamma) (ren (lift 0 (length E)) M).
Proof.
  destruct t as [a|s t]; simpl.
  - apply T_mono.
  - intros [Hs HR]. split; [apply stlc_mono; assumption|].
    intros E' N HN. rewrite app_assoc in HN. specialize (HR (E' ++ E) N HN).
    rewrite <- app_assoc in HR. rewrite ren_ren.
    replace (ren (fun x => lift 0 (length E') (lift 0 (length E) x)) M)
      with (ren (lift 0 (length (E' ++ E))) M); [exact HR|].
    apply ren_ext. intros x. change (length (E' ++ E) + x = length E' + (length E + x)).
    rewrite length_app. lia.
Qed.

Lemma CR t : (forall Gamma M, R t Gamma M -> T Gamma M t) /\
             (forall Gamma M, Tn Gamma M t -> R t Gamma M).
Proof.
  induction t as [a | s [CR1s CR3s] t [CR1t CR3t]].
  - simpl. split; auto. intros Gamma M [Hs Hn]. split; auto.
    destruct (Hn (niatom a) (ssim_atom a)) as [G [HG Hok]]. eauto.
  - split.
    + intros Gamma M [Hs HR].
      specialize (HR [s] (var 0) (CR3s _ _ (Tn_var (s :: Gamma) 0 s eq_refl))).
      apply CR1t in HR. destruct HR as [_ [G [A [HG Hok]]]].
      destruct (nitlc_app_inv _ _ _ _ HG) as [Ga [Ds [u [Hp [HM _]]]]].
      split; [assumption|]. exists (del 0 1 Ga), (niarr u A). split.
      * apply nitlc_unren. exact HM.
      * assert (Hok' : env_ok (s :: Gamma) Ga) by (eapply env_ok_incl; [eassumption|apply (split_incl _ _ _ Hp)]).
        intros x. rewrite nth_del. change (lift 0 1 x) with (S x). exact (Hok' (S x)).
    + intros Gamma M [Hs Hn]. simpl. split; [assumption|].
      intros E N HN. apply CR3t. apply Tn_app with s.
      * apply Tn_mono. split; assumption.
      * apply CR1s. assumption.
Qed.

(* ---------- head expansion ---------- *)

Inductive hs (Gamma : list sty) : tm -> tm -> Prop :=
  | hs_beta t M N : (exists D B, nitlc D N B /\ env_ok Gamma D) ->
      hs Gamma (app (lam t M) N) (subst (scons N var) M)
  | hs_app P P' N : hs Gamma P P' -> hs Gamma (app P N) (app P' N).

Lemma hs_mono Gamma P P' E : hs Gamma P P' ->
  hs (E ++ Gamma) (ren (lift 0 (length E)) P) (ren (lift 0 (length E)) P').
Proof.
  induction 1 as [t M N HN | P P' N HP IH].
  - rewrite ren_beta. simpl. constructor.
    destruct HN as [D [B [HD Hok]]]. exists (ins 0 (length E) D), B. split.
    + apply nitlc_ren. assumption.
    + apply env_ok_ins. assumption.
  - simpl. constructor. assumption.
Qed.

Lemma exp_T Gamma P P' : hs Gamma P P' -> forall t, stlc Gamma P t ->
  forall G A, nitlc G P' A -> env_ok Gamma G -> exists G', nitlc G' P A /\ env_ok Gamma G'.
Proof.
  induction 1 as [tau M N HN | P P' N HP IH]; intros t Hs G A HG Hok.
  - destruct (stlc_app_inv _ _ _ _ Hs) as [s [Hl HsN]].
    destruct (stlc_lam_inv _ _ _ _ Hl) as [s' [t' [-> [Heq HsM]]]].
    inversion Heq; subst s' t'. clear Heq.
    destruct (anti_subst N M 0 G A HG) as [G0 [Ds [HM [HF HP]]]].
    assert (HP' : forall x, Permutation (nth x G nil) (nth (S x) G0 nil ++ concat (map (fun D => nth x D nil) Ds))).
    { intros x. rewrite (HP x). unfold skipi. simpl Nat.ltb. cbv iota.
      replace (map (fun D => shd 0 D x) Ds) with (map (fun D => nth x D nil) Ds); [reflexivity|].
      apply map_ext. intros D. unfold shd. simpl Nat.ltb. cbv iota. rewrite Nat.sub_0_r. reflexivity. }
    assert (HDs : forall D, In D Ds -> env_ok Gamma D).
    { intros D HD. eapply env_ok_incl; [eassumption|]. intros x a Ha.
      eapply Permutation_in; [symmetry; apply HP'|]. apply in_or_app. right.
      eapply incl_concat_map; eassumption. }
    assert (Hu : Forall (ssim s) (nth 0 G0 nil)).
    { eapply Forall2_forall_l; [eassumption|]. intros B D HD HB.
      exact (consistency _ _ _ HsN D B HB (HDs D HD)). }
    assert (Hok0 : forall u, Forall (ssim s) u -> env_ok (s :: Gamma) (u :: tl G0)).
    { intros u Hu' [|x]; [exact Hu'|].
      change (nth_error (s :: Gamma) (S x)) with (nth_error Gamma x).
      change (nth (S x) (u :: tl G0) nil) with (nth x (tl G0) nil).
      apply (env_ok_incl Gamma G (tl G0) Hok). intros y a Ha. rewrite nth_tl in Ha.
      eapply Permutation_in; [symmetry; apply HP'|]. apply in_or_app. left. exact Ha. }
    destruct (nth 0 G0 nil) as [|B u] eqn:Hn0.
    + inversion HF; subst Ds.
      destruct HN as [D0 [B0 [HD0 HokD0]]].
      assert (HB0 : ssim s B0) by exact (consistency _ _ _ HsN _ _ HD0 HokD0).
      assert (Hbody : nitlc ([B0] :: tl G0) M A).
      { apply (nitlc_weak _ _ _ HM _ [[B0]]). intros [|x].
        - change (nth 0 ([B0] :: tl G0) nil) with [B0]. rewrite Hn0. reflexivity.
        - change (nth (S x) ([B0] :: tl G0) nil) with (nth x (tl G0) nil).
          change (nth (S x) [[B0]] nil) with (nth x (@nil (list nity)) nil).
          rewrite nth_tl, nth_nil', app_nil_r. reflexivity. }
      assert (HA : ssim t A).
      { apply (consistency _ _ _ HsM _ _ Hbody). apply Hok0. constructor; [assumption|constructor]. }
      exists (merge G D0). split.
      * apply nitlc_app with (Gamma' := tl G0) (Deltas := [D0]) (u := [B0]).
        -- intros x. simpl. rewrite nth_merge, nth_tl, !app_nil_r.
           rewrite (HP' x). simpl. rewrite app_nil_r. reflexivity.
        -- constructor; [constructor; [constructor; [assumption|constructor]|assumption]|exact Hbody].
        -- constructor; [assumption|constructor].
      * apply env_ok_merge; assumption.
    + assert (Hbody : nitlc ((B :: u) :: tl G0) M A).
      { rewrite <- Hn0. apply (nitlc_eq_env G0); [apply nth_cons_tl|assumption]. }
      assert (HA : ssim t A).
      { apply (consistency _ _ _ HsM _ _ Hbody). apply Hok0. assumption. }
      exists G. split; [|assumption].
      apply nitlc_app with (Gamma' := tl G0) (Deltas := Ds) (u := B :: u).
      * intros x. simpl. rewrite nth_tl, app_nil_r. apply HP'.
      * constructor; [constructor; assumption|exact Hbody].
      * assumption.
  - destruct (stlc_app_inv _ _ _ _ Hs) as [s [HsP HsN]].
    destruct (nitlc_app_inv _ _ _ _ HG) as [Ga [Ds [u [Hp [HGa HDs]]]]].
    destruct (split_incl _ _ _ Hp) as [Hi1 Hi2].
    destruct (IH _ HsP Ga _ HGa (env_ok_incl _ _ _ Hok Hi1)) as [Ga' [HGa' Hok']].
    exists (merge Ga' (mergeall Ds)). split.
    + apply nitlc_app with (Gamma' := Ga') (Deltas := Ds) (u := u); [|assumption|assumption].
      intros x. simpl. rewrite nth_merge, nth_mergeall, !app_nil_r. reflexivity.
    + apply env_ok_merge; [assumption|]. apply (env_ok_incl _ _ _ Hok).
      intros x. rewrite nth_mergeall. apply Hi2.
Qed.

Lemma exp_R t : forall Gamma P P', hs Gamma P P' -> stlc Gamma P t -> R t Gamma P' -> R t Gamma P.
Proof.
  induction t as [a|s _ t IHt]; intros Gamma P P' Hh Hs HR; simpl in *.
  - destruct HR as [_ [G [A [HG Hok]]]].
    destruct (exp_T _ _ _ Hh _ Hs _ _ HG Hok) as [G' [HG' Hok']].
    split; eauto.
  - destruct HR as [_ HR]. split; [assumption|]. intros E N HN.
    apply IHt with (app (ren (lift 0 (length E)) P') N).
    + constructor. apply hs_mono. assumption.
    + econstructor; [apply stlc_mono; eassumption|apply (R_stlc _ _ _ HN)].
    + apply HR. assumption.
Qed.

(* ---------- fundamental lemma ---------- *)

Lemma lam_eq N sigma xi M :
  subst (scons N var) (ren (upren xi) (subst (up sigma) M)) = subst (scons N (fun x => ren xi (sigma x))) M.
Proof.
  rewrite subst_ren, subst_subst. apply subst_ext. intros [|x]; [reflexivity|].
  simpl. rewrite subst_ren, <- subst_var_ren. apply subst_ext. intros; reflexivity.
Qed.

Lemma fundamental Gamma M t : stlc Gamma M t -> forall Delta sigma,
  (forall x s, nth_error Gamma x = Some s -> R s Delta (sigma x)) -> R t Delta (subst sigma M).
Proof.
  induction 1 as [Gamma x t Hx | Gamma M N s t HM IHM HN IHN | Gamma M s t HM IHM];
    intros Delta sigma Hsig.
  - simpl. auto.
  - specialize (IHM Delta sigma Hsig). destruct IHM as [_ HR].
    specialize (HR [] (subst sigma N) (IHN Delta sigma Hsig)).
    rewrite ren_id in HR by (intros; reflexivity). exact HR.
  - assert (Hst : stlc Delta (subst sigma (lam (sarr s t) M)) (sarr s t)).
    { apply (stlc_subst Gamma); [constructor; assumption|].
      intros x s' Hx. apply (R_stlc _ _ _ (Hsig x s' Hx)). }
    simpl. split; [exact Hst|].
    intros E N HN. simpl ren.
    apply exp_R with (subst (scons N (fun x => ren (lift 0 (length E)) (sigma x))) M).
    + rewrite <- lam_eq. constructor.
      destruct (proj1 (CR s) _ _ HN) as [_ [D [B [HD Hok]]]]. eauto.
    + econstructor; [exact (stlc_mono _ _ _ E Hst)|exact (R_stlc _ _ _ HN)].
    + apply IHM. intros [|x] s' Hx; simpl in Hx.
      * injection Hx as <-. exact HN.
      * apply R_mono. apply Hsig. assumption.
Qed.

(* ---------- the main construction ---------- *)

Fixpoint emb (s : sty) : nity :=
  match s with
  | satom x => niatom x
  | sarr s t => niarr [emb s] (emb t)
  end.

Lemma ssim_emb s : ssim s (emb s).
Proof. induction s; simpl; constructor; auto. Qed.

Fixpoint build (Gamma : list sty) (G : environment) : environment :=
  match Gamma with
  | [] => []
  | s :: Gamma' => (nth 0 G nil ++ [emb s]) :: build Gamma' (tl G)
  end.

Lemma build_spec Gamma : forall G, env_ok Gamma G ->
  Forall2 (fun s u => u <> [] /\ Forall (ssim s) u) Gamma (build Gamma G) /\
  forall x, Permutation (nth x (build Gamma G) nil) (nth x G nil ++ nth x (map (fun s => [emb s]) Gamma) nil).
Proof.
  induction Gamma as [|s Gamma IH]; intros G Hok.
  - split; [constructor|]. intros x. specialize (Hok x).
    destruct x; simpl in *; rewrite Hok; reflexivity.
  - assert (Hok' : env_ok Gamma (tl G)).
    { intros x. rewrite nth_tl. exact (Hok (S x)). }
    destruct (IH _ Hok') as [HF HP]. split.
    + constructor; [|assumption]. split.
      * intros Hc. apply app_eq_nil in Hc. destruct Hc as [_ Hc]. discriminate.
      * apply Forall_app. split; [exact (Hok 0)|]. constructor; [apply ssim_emb|constructor].
    + intros [|x]; [reflexivity|]. simpl. rewrite HP, nth_tl. reflexivity.
Qed.

Theorem nitlc_type_inference M Gamma0 t : stlc Gamma0 M t ->
  exists Gamma A,
    nitlc Gamma M A /\
    Forall2 (fun s u => u <> [] /\ Forall (ssim s) u) Gamma0 Gamma /\
    ssim t A.
Proof.
  intros H.
  assert (HR : R t Gamma0 (subst var M)).
  { apply (fundamental _ _ _ H). intros x s Hx. apply (proj2 (CR s)). apply Tn_var. assumption. }
  rewrite subst_var in HR.
  destruct (proj1 (CR t) _ _ HR) as [_ [G [A [HG Hok]]]].
  destruct (build_spec Gamma0 G Hok) as [HF HP].
  exists (build Gamma0 G), A. split; [|split].
  - apply (nitlc_weak _ _ _ HG _ (map (fun s => [emb s]) Gamma0)). exact HP.
  - exact HF.
  - exact (consistency _ _ _ H _ _ HG Hok).
Qed.
