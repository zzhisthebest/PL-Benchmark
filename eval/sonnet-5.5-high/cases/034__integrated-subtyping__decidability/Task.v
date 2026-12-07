Require Import Section3_Requirements.

Require Import Section4_Requirements.

Require Import Wellfounded.Transitive_Closure.

Require Import List.

Import ListNotations.

Require Import Relation_Definitions.

Import Relation_Operators.

Section KT.
Variable Lit : Type.
Variable RRule : Lit -> Lit -> Type.
Variable RPremise : forall (l r : Lit), RRule l r -> UIType Lit -> UIType Lit -> Prop.

Fixpoint kt (X : UIType Lit -> UIType Lit -> Prop)
  (H : forall a b, uisub (lsub RPremise X) a b -> X a b) (a b : UIType Lit) (d : rsubf RPremise a b) {struct d} : X a b :=
  match d in @rsubf _ _ _ a' b' return X a' b' with
  | Rsubf _ _ _ a' b' u => H a' b'
      ((fix go a b (u : uisub (lsub RPremise (rsubf RPremise)) a b) {struct u} : uisub (lsub RPremise X) a b :=
         match u in @uisub _ _ a'' b'' return uisub (lsub RPremise X) a'' b'' with
         | ui_lit ll lr l => ui_lit ll lr (match l with Lsub _ _ _ _ r f => Lsub _ _ _ _ r (fun tl tr p => kt X H tl tr (f tl tr p)) end)
         | ui_top tl => ui_top tl
         | ui_int_ll il ir tr u' => ui_int_ll il ir tr (go _ _ u')
         | ui_int_lr il ir tr u' => ui_int_lr il ir tr (go _ _ u')
         | ui_int_r tl il ir u1 u2 => ui_int_r tl il ir (go _ _ u1) (go _ _ u2)
         | ui_bot tr => ui_bot tr
         | ui_uni_rl tl ul ur u' => ui_uni_rl tl ul ur (go _ _ u')
         | ui_uni_rr tl ul ur u' => ui_uni_rr tl ul ur (go _ _ u')
         | ui_uni_l ul ur tr u1 u2 => ui_uni_l ul ur tr (go _ _ u1) (go _ _ u2)
         end) a' b' u)
  end.
End KT.

Module Integrated (M_traditional : Traditional) (M_intersector : Intersector M_traditional).

Import M_traditional.

Import M_intersector.

Inductive IPremise {ll lr : Lit} (r : RRule ll lr) : T -> T -> Prop :=
    ipremise (tl tr : T) : RPremise r tl tr -> IPremise r (Integrate intersect tl) tr.

Definition isub' : T -> T -> Prop :=
    rsubf (@IPremise).

Definition isub (tl : T) : T -> Prop :=
    isub' (Integrate intersect tl).

(** ---- esub toolbox ---- *)

Lemma e_refl : forall t, esub t t.
Proof. intros; apply dsubda_refl. Qed.

Lemma e_trans : forall a b c, esub a b -> esub b c -> esub a c.
Proof. intros; eapply dsubda_trans; eauto. Qed.

Lemma e_uni_mono : forall a a' b b', esub a a' -> esub b b' -> esub (TUni a b) (TUni a' b').
Proof.
  intros. apply dsubda_uni_l.
  - eapply e_trans; [exact H|apply dsubda_uni_rl].
  - eapply e_trans; [exact H0|apply dsubda_uni_rr].
Qed.

Lemma e_intersect_app : forall ls ls', esub (TIsect (Intersect ls) (Intersect ls')) (Intersect (ls ++ ls')).
Proof.
  induction ls as [|l ls IH]; intros ls'; simpl.
  - apply dsubda_int_lr.
  - apply dsubda_int_r.
    + eapply e_trans; apply dsubda_int_ll.
    + eapply e_trans; [|apply IH].
      apply dsubda_int_r.
      * eapply e_trans; [apply dsubda_int_ll|apply dsubda_int_lr].
      * apply dsubda_int_lr.
Qed.

Lemma e_integrate_gen : forall t (f : list Lit -> T) c,
  (forall ls, esub (TIsect c (Intersect ls)) (f ls)) ->
  esub (TIsect c t) (Integrate f t).
Proof.
  induction t as [| |a IHa b IHb|a IHa b IHb|l]; intros f c H; simpl.
  - exact (H []).
  - apply dsubda_int_lr.
  - eapply e_trans; [apply dsubda_dist|].
    apply e_uni_mono; [apply IHa|apply IHb]; exact H.
  - eapply e_trans.
    + instantiate (1 := TIsect (TIsect c b) a).
      apply dsubda_int_r.
      * apply dsubda_int_r; [apply dsubda_int_ll|].
        eapply e_trans; apply dsubda_int_lr.
      * eapply e_trans; [apply dsubda_int_lr|apply dsubda_int_ll].
    + apply IHa. intros ls.
      eapply e_trans.
      * instantiate (1 := TIsect (TIsect c (Intersect ls)) b).
        apply dsubda_int_r.
        -- apply dsubda_int_r.
           ++ eapply e_trans; apply dsubda_int_ll.
           ++ apply dsubda_int_lr.
        -- eapply e_trans; [apply dsubda_int_ll|apply dsubda_int_lr].
      * apply IHb. intros ls'.
        eapply e_trans; [|apply (H (ls ++ ls'))].
        apply dsubda_int_r.
        -- eapply e_trans; apply dsubda_int_ll.
        -- eapply e_trans; [|apply e_intersect_app].
           apply dsubda_int_r.
           ++ eapply e_trans; [apply dsubda_int_ll|apply dsubda_int_lr].
           ++ apply dsubda_int_lr.
  - eapply e_trans; [|apply (H [l])].
    apply dsubda_int_r; [apply dsubda_int_ll|].
    simpl. apply dsubda_int_r.
    + apply dsubda_int_lr.
    + apply dsubda_top.
Qed.

Lemma e_integrate : forall t, esub t (Integrate intersect t).
Proof.
  intros t. eapply e_trans.
  - instantiate (1 := TIsect TTop t). apply dsubda_int_r; [apply dsubda_top|apply dsubda_refl].
  - apply e_integrate_gen. intros ls.
    eapply e_trans; [apply dsubda_int_lr|apply IntersectorSoundness].
Qed.

Lemma dsuba_to_esub : forall (A : T -> T -> Prop) x y,
  dsuba (@DPremise) A x y -> (forall a b, A a b -> esub a b) -> esub x y.
Proof.
  intros A x y d HA. induction d.
  - apply dsubda_refl.
  - eapply dsubda_trans; eauto.
  - apply HA; auto.
  - eapply dsubda_lit; eauto.
  - apply dsubda_top.
  - apply dsubda_bot.
  - apply dsubda_uni_l; auto.
  - apply dsubda_uni_rl.
  - apply dsubda_uni_rr.
  - apply dsubda_int_r; auto.
  - apply dsubda_int_ll.
  - apply dsubda_int_lr.
Qed.

Lemma isub'_sound_pre : forall a b, uisub (lsub (@IPremise) esub) a b -> esub a b.
Proof.
  intros a b u. induction u as [ll lr l|tl|il ir tr u IH|il ir tr u IH|tl il ir u1 IH1 u2 IH2|tr|tl ul ur u IH|tl ul ur u IH|ul ur tr u1 IH1 u2 IH2].
  - destruct l as [r f].
    eapply dsuba_to_esub; [apply (RRuleToDProof r)|].
    intros tl tr Hp.
    eapply e_trans; [apply e_integrate|].
    apply f. constructor; exact Hp.
  - apply dsubda_top.
  - eapply e_trans; [apply dsubda_int_ll|auto].
  - eapply e_trans; [apply dsubda_int_lr|auto].
  - apply dsubda_int_r; auto.
  - apply dsubda_bot.
  - eapply e_trans; [eauto|apply dsubda_uni_rl].
  - eapply e_trans; [eauto|apply dsubda_uni_rr].
  - apply dsubda_uni_l; auto.
Qed.

Lemma isub'_sound : forall a b, isub' a b -> esub a b.
Proof.
  intros a b d. exact (kt _ _ (@IPremise) esub isub'_sound_pre a b d).
Qed.

Theorem IntegratedSoundness : forall tl tr : T, isub tl tr -> esub tl tr.
Proof.
  intros tl tr H. eapply e_trans; [apply e_integrate|apply isub'_sound; exact H].
Qed.

(** ---- decidability ---- *)

Local Notation sub := (clos_refl_trans T subui).

Lemma sub_uni_l' : forall x a1 a2, sub x a1 -> sub x (TUni a1 a2).
Proof. intros; eapply rt_trans; [exact H|apply rt_step; apply sub_uni_l]. Qed.
Lemma sub_uni_r' : forall x a1 a2, sub x a2 -> sub x (TUni a1 a2).
Proof. intros; eapply rt_trans; [exact H|apply rt_step; apply sub_uni_r]. Qed.
Lemma sub_isect_l' : forall x a1 a2, sub x a1 -> sub x (TIsect a1 a2).
Proof. intros; eapply rt_trans; [exact H|apply rt_step; apply sub_isect_l]. Qed.
Lemma sub_isect_r' : forall x a1 a2, sub x a2 -> sub x (TIsect a1 a2).
Proof. intros; eapply rt_trans; [exact H|apply rt_step; apply sub_isect_r]. Qed.

Lemma uisub_dec (R : Lit -> Lit -> Prop) : forall a b,
  (forall ll lr, sub (TLit ll) a -> sub (TLit lr) b -> {R ll lr} + {~ R ll lr}) ->
  {uisub R a b} + {~ uisub R a b}.
Proof.
  intros a. induction a as [| |a1 IHa1 a2 IHa2|a1 IHa1 a2 IHa2|ll]; intros b;
    induction b as [| |b1 IHb1 b2 IHb2|b1 IHb1 b2 IHb2|lr]; intros HR;
  (
  try (destruct (IHb1 (fun ll lr h1 h2 => HR ll lr h1 (sub_uni_l' _ _ _ h2))) as [?|?]);
  try (destruct (IHb2 (fun ll lr h1 h2 => HR ll lr h1 (sub_uni_r' _ _ _ h2))) as [?|?]);
  try (destruct (IHb1 (fun ll lr h1 h2 => HR ll lr h1 (sub_isect_l' _ _ _ h2))) as [?|?]);
  try (destruct (IHb2 (fun ll lr h1 h2 => HR ll lr h1 (sub_isect_r' _ _ _ h2))) as [?|?]);
  try (destruct (IHa1 _ (fun ll lr h1 h2 => HR ll lr (sub_uni_l' _ _ _ h1) h2)) as [?|?]);
  try (destruct (IHa2 _ (fun ll lr h1 h2 => HR ll lr (sub_uni_r' _ _ _ h1) h2)) as [?|?]);
  try (destruct (IHa1 _ (fun ll lr h1 h2 => HR ll lr (sub_isect_l' _ _ _ h1) h2)) as [?|?]);
  try (destruct (IHa2 _ (fun ll lr h1 h2 => HR ll lr (sub_isect_r' _ _ _ h1) h2)) as [?|?]);
  try (destruct (HR ll lr (rt_refl _ _ _) (rt_refl _ _ _)) as [?|?]);
  first [ (left; solve [eauto using ui_top, ui_bot, ui_lit, ui_int_ll, ui_int_lr, ui_int_r, ui_uni_rl, ui_uni_rr, ui_uni_l])
        | (right; intro H; inversion H; subst; first [contradiction | congruence | (exfalso; eauto)]) ]
  ).
Qed.

Lemma list_forall_dec {A : Type} (P : A -> Prop) (l : list A) :
  (forall x, In x l -> {P x} + {~ P x}) ->
  {forall x, In x l -> P x} + {~ forall x, In x l -> P x}.
Proof.
  induction l as [|y l IH]; intros D.
  - left; intros x [].
  - destruct (D y (or_introl eq_refl)) as [Hy|Hy].
    + destruct (IH (fun x Hx => D x (or_intror Hx))) as [H|H].
      * left; intros x [<-|Hx]; auto.
      * right; intro H'; apply H; intros x Hx; apply H'; right; exact Hx.
    + right; intro H'; apply Hy; apply H'; left; reflexivity.
Qed.

Lemma list_exists_dec {A : Type} (P : A -> Prop) (l : list A) :
  (forall x, In x l -> {P x} + {~ P x}) ->
  {exists x, In x l /\ P x} + {~ exists x, In x l /\ P x}.
Proof.
  induction l as [|y l IH]; intros D.
  - right; intros [x [[] _]].
  - destruct (D y (or_introl eq_refl)) as [Hy|Hy].
    + left; exists y; split; [left; reflexivity|exact Hy].
    + destruct (IH (fun x Hx => D x (or_intror Hx))) as [H|H].
      * left; destruct H as [x [Hx Px]]; exists x; split; [right; exact Hx|exact Px].
      * right; intros [x [[<-|Hx] Px]]; [exact (Hy Px)|apply H; exists x; auto].
Qed.

Lemma m_sub_l : forall x a y, sub x a -> clos_refl_trans M mlt (m x y) (m a y).
Proof.
  intros x a y H. induction H.
  - apply m_ui_l; assumption.
  - apply rt_refl.
  - eapply rt_trans; eauto.
Qed.

Lemma m_sub_r : forall y b x, sub y b -> clos_refl_trans M mlt (m x y) (m x b).
Proof.
  intros y b x H. induction H.
  - apply m_ui_r; assumption.
  - apply rt_refl.
  - eapply rt_trans; eauto.
Qed.

Lemma m_sub : forall x a y b, sub x a -> sub y b -> clos_refl_trans M mlt (m x y) (m a b).
Proof.
  intros. eapply rt_trans; [apply m_sub_l; eassumption|apply m_sub_r; assumption].
Qed.

Lemma rtc_ct : forall x y z, clos_refl_trans M mlt x y -> clos_trans M mlt y z -> clos_trans M mlt x z.
Proof.
  intros x y z H. induction H; intros Hz.
  - eapply t_trans; [apply t_step; eassumption|exact Hz].
  - exact Hz.
  - auto.
Qed.

Lemma ct_rtc : forall x y z, clos_trans M mlt x y -> clos_refl_trans M mlt y z -> clos_trans M mlt x z.
Proof.
  intros x y z Hx H. revert x Hx. induction H; intros w Hw.
  - eapply t_trans; [exact Hw|apply t_step; assumption].
  - exact Hw.
  - auto.
Qed.

Lemma lsub_isub'_iff : forall ll lr,
  lsub (@IPremise) isub' ll lr <->
  exists r : RRule ll lr, forall tl tr, RPremise r tl tr -> isub' (Integrate intersect tl) tr.
Proof.
  intros ll lr; split.
  - intros [r f]. exists r. intros tl tr Hp. apply f. constructor; exact Hp.
  - intros [r f]. apply Lsub with (r := r). intros tl tr Hp. destruct Hp as [tl0 tr0 Hp]. apply f; exact Hp.
Qed.

Lemma isub'_dec_main : forall x : M, forall a b, m a b = x -> {isub' a b} + {~ isub' a b}.
Proof.
  intros x. induction x as [x IH] using (well_founded_induction_type (wf_clos_trans _ _ mltwf)).
  intros a b Hx.
  assert (Hdec : forall ll lr, sub (TLit ll) a -> sub (TLit lr) b ->
            {lsub (@IPremise) isub' ll lr} + {~ lsub (@IPremise) isub' ll lr}).
  { intros ll lr h1 h2.
    assert (Hmb : clos_refl_trans M mlt (m (TLit ll) (TLit lr)) x) by (rewrite <- Hx; apply m_sub; assumption).
    destruct (SyntaxDirectedness_Rules ll lr) as [rules Hrules].
    assert (D : forall r : RRule ll lr, In r rules ->
      {forall tl tr, RPremise r tl tr -> isub' (Integrate intersect tl) tr} +
      {~ forall tl tr, RPremise r tl tr -> isub' (Integrate intersect tl) tr}).
    { intros r _.
      destruct (SyntaxDirectedness_Premises r) as [plist Hp].
      assert (D2 : forall p : T * T, In p plist -> {isub' (Integrate intersect (fst p)) (snd p)} + {~ isub' (Integrate intersect (fst p)) (snd p)}).
      { intros [tl tr] Hin. simpl.
        apply (IH (m (Integrate intersect tl) tr)); [|reflexivity].
        eapply rtc_ct; [apply MeasurePreservation|].
        eapply ct_rtc; [apply t_step; apply (m_lit r tl tr); apply Hp; exact Hin|exact Hmb]. }
      destruct (list_forall_dec _ plist D2) as [F|F].
      - left. intros tl tr Hpr. exact (F (tl, tr) (proj1 (Hp tl tr) Hpr)).
      - right. intro G. apply F. intros [tl tr] Hin. apply G. apply Hp. exact Hin. }
    destruct (list_exists_dec _ rules D) as [E|E].
    - left. apply lsub_isub'_iff. destruct E as [r [_ Hr]]. exists r. exact Hr.
    - right. rewrite lsub_isub'_iff. intros [r Hr]. apply E. exists r. split; [apply Hrules|exact Hr]. }
  destruct (uisub_dec (lsub (@IPremise) isub') a b Hdec) as [u|n].
  - left. constructor. exact u.
  - right. intro H. apply n. destruct H as [tl tr u]. exact u.
Qed.

Theorem IntegratedDecidability : forall tl tr : T, {isub tl tr} + {~ isub tl tr}.
Proof.
  intros tl tr. unfold isub. eapply isub'_dec_main. reflexivity.
Qed.


(* NOT PROVED: needs transitivity (cut) of rsub / elimination of rsubam assumptions; see report. *)

Theorem IntegratedCompleteness : forall tl tr : T, esub tl tr -> isub tl tr.
Admitted.

Theorem DecidabilityOfExtendedSubtyping : forall tl tr : T, {esub tl tr} + {~ esub tl tr}.
Admitted.

End Integrated.
