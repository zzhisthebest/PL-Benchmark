Require Import Section3_Requirements.

Require Import Section4_Requirements.

From Stdlib Require Import List Relations.Relation_Operators Wellfounded.Transitive_Closure.

Import ListNotations.

Module Integrated (M_traditional : Traditional) (M_intersector : Intersector M_traditional).

Import M_traditional.

Import M_intersector.

Inductive IPremise {ll lr : Lit} (r : RRule ll lr) : T -> T -> Prop :=
    ipremise (tl tr : T) : RPremise r tl tr -> IPremise r (Integrate intersect tl) tr.

Definition isub' : T -> T -> Prop :=
    rsubf (@IPremise).

Definition isub (tl : T) : T -> Prop :=
    isub' (Integrate intersect tl).

Local Notation II t := (Integrate intersect t).

(** * Generic facts about [uisub] *)

Lemma uisub_refl (R : Lit -> Lit -> Prop) : (forall l, R l l) -> forall t : T, uisub R t t.
Proof.
  intros HR t; induction t.
  - apply ui_top.
  - apply ui_bot.
  - apply ui_uni_l; [apply ui_uni_rl | apply ui_uni_rr]; assumption.
  - apply ui_int_r; [apply ui_int_ll | apply ui_int_lr]; assumption.
  - apply ui_lit; apply HR.
Qed.

Lemma uisub_mono (R R' : Lit -> Lit -> Prop) : (forall l l', R l l' -> R' l l') ->
  forall a b : T, uisub R a b -> uisub R' a b.
Proof.
  intros HR a b H; induction H;
    [ apply ui_lit; auto | apply ui_top | apply ui_int_ll; auto | apply ui_int_lr; auto
    | apply ui_int_r; auto | apply ui_bot | apply ui_uni_rl; auto | apply ui_uni_rr; auto
    | apply ui_uni_l; auto ].
Qed.

Ltac sub_step H := eapply rt_trans; [exact H | apply rt_step; constructor].

Lemma uisub_mono_sub (R R' : Lit -> Lit -> Prop) (a b : T) : uisub R a b ->
  (forall ll lr, clos_refl_trans _ subui (TLit ll) a -> clos_refl_trans _ subui (TLit lr) b -> R ll lr -> R' ll lr) ->
  uisub R' a b.
Proof.
  intros H; induction H; intros HR.
  - apply ui_lit; apply HR; [apply rt_refl | apply rt_refl | assumption].
  - apply ui_top.
  - apply ui_int_ll; apply IHuisub; intros ll lr H1 H2; apply HR; [sub_step H1 | exact H2].
  - apply ui_int_lr; apply IHuisub; intros ll lr H1 H2; apply HR; [sub_step H1 | exact H2].
  - apply ui_int_r; [apply IHuisub1 | apply IHuisub2]; intros ll lr H1 H2; apply HR; [exact H1 | sub_step H2 | exact H1 | sub_step H2].
  - apply ui_bot.
  - apply ui_uni_rl; apply IHuisub; intros ll lr H1 H2; apply HR; [exact H1 | sub_step H2].
  - apply ui_uni_rr; apply IHuisub; intros ll lr H1 H2; apply HR; [exact H1 | sub_step H2].
  - apply ui_uni_l; [apply IHuisub1 | apply IHuisub2]; intros ll lr H1 H2; apply HR; [sub_step H1 | exact H2 | sub_step H1 | exact H2].
Qed.

Lemma uisub_uni_inv (R : Lit -> Lit -> Prop) (a c b : T) :
  uisub R (TUni a c) b -> uisub R a b /\ uisub R c b.
Proof.
  intro H. remember (TUni a c) as x eqn:E. revert a c E.
  induction H; intros a0 c0 E; try discriminate.
  - split; apply ui_top.
  - destruct (IHuisub1 _ _ E), (IHuisub2 _ _ E); split; apply ui_int_r; auto.
  - destruct (IHuisub _ _ E); split; apply ui_uni_rl; auto.
  - destruct (IHuisub _ _ E); split; apply ui_uni_rr; auto.
  - injection E; intros; subst; auto.
Qed.

Lemma uisub_isect_inv (R : Lit -> Lit -> Prop) (a c d : T) :
  uisub R a (TIsect c d) -> uisub R a c /\ uisub R a d.
Proof.
  intro H. remember (TIsect c d) as y eqn:E. revert c d E.
  induction H; intros c0 d0 E; try discriminate.
  - destruct (IHuisub _ _ E); split; apply ui_int_ll; auto.
  - destruct (IHuisub _ _ E); split; apply ui_int_lr; auto.
  - injection E; intros; subst; auto.
  - split; apply ui_bot.
  - destruct (IHuisub1 _ _ E), (IHuisub2 _ _ E); split; apply ui_uni_l; auto.
Qed.

Lemma uisub_trans (R1 R2 R3 : Lit -> Lit -> Prop) :
  (forall l1 l2 l3, R1 l1 l2 -> R2 l2 l3 -> R3 l1 l3) ->
  forall a b c : T, uisub R1 a b -> uisub R2 b c -> uisub R3 a c.
Proof.
  intros HR a b c H1. revert c. induction H1; intros c H2.
  - remember (TLit lr) as b eqn:E. revert E.
    induction H2; intros E; try discriminate.
    + injection E; intros; subst. apply ui_lit; eauto.
    + apply ui_top.
    + apply ui_int_r; auto.
    + apply ui_uni_rl; auto.
    + apply ui_uni_rr; auto.
  - remember TTop as b eqn:E. revert E.
    induction H2; intros E; try discriminate.
    + apply ui_top.
    + apply ui_int_r; auto.
    + apply ui_uni_rl; auto.
    + apply ui_uni_rr; auto.
  - apply ui_int_ll; auto.
  - apply ui_int_lr; auto.
  - remember (TIsect il ir) as b eqn:E. revert E.
    induction H2; intros E; try discriminate.
    + apply ui_top.
    + injection E; intros; subst; auto.
    + injection E; intros; subst; auto.
    + apply ui_int_r; auto.
    + apply ui_uni_rl; auto.
    + apply ui_uni_rr; auto.
  - apply ui_bot.
  - remember (TUni ul ur) as b eqn:E. revert E.
    induction H2; intros E; try discriminate.
    + apply ui_top.
    + apply ui_int_r; auto.
    + apply ui_uni_rl; auto.
    + apply ui_uni_rr; auto.
    + injection E; intros; subst; auto.
  - remember (TUni ul ur) as b eqn:E. revert E.
    induction H2; intros E; try discriminate.
    + apply ui_top.
    + apply ui_int_r; auto.
    + apply ui_uni_rl; auto.
    + apply ui_uni_rr; auto.
    + injection E; intros; subst; auto.
  - apply ui_uni_l; auto.
Qed.

(** * Induction principle for [rsubf] *)

Section RsubfInd.

Variable RR : Lit -> Lit -> Type.

Variable RP : forall l r : Lit, RR l r -> T -> T -> Prop.

Variable Q : T -> T -> Prop.

Hypothesis HQ : forall a b : T, uisub (lsub RP Q) a b -> Q a b.

Fixpoint rsubf_ind' (a b : T) (H : rsubf RP a b) {struct H} : Q a b :=
  match H with
  | @Rsubf _ _ _ a' b' U0 => HQ a' b'
      ((fix G (x y : T) (V : uisub (lsub RP (rsubf RP)) x y) {struct V} : uisub (lsub RP Q) x y :=
          match V in uisub _ x0 y0 return uisub (lsub RP Q) x0 y0 with
          | @ui_lit _ _ ll lr L =>
              ui_lit ll lr (match L with @Lsub _ _ _ _ _ _ r F => Lsub RP Q ll lr r (fun p q HP => rsubf_ind' p q (F p q HP)) end)
          | @ui_top _ _ tl => ui_top tl
          | @ui_int_ll _ _ il ir tr V1 => ui_int_ll il ir tr (G _ _ V1)
          | @ui_int_lr _ _ il ir tr V1 => ui_int_lr il ir tr (G _ _ V1)
          | @ui_int_r _ _ tl il ir V1 V2 => ui_int_r tl il ir (G _ _ V1) (G _ _ V2)
          | @ui_bot _ _ tr => ui_bot tr
          | @ui_uni_rl _ _ tl ul ur V1 => ui_uni_rl tl ul ur (G _ _ V1)
          | @ui_uni_rr _ _ tl ul ur V1 => ui_uni_rr tl ul ur (G _ _ V1)
          | @ui_uni_l _ _ ul ur tr V1 V2 => ui_uni_l ul ur tr (G _ _ V1) (G _ _ V2)
          end) a' b' U0)
  end.

End RsubfInd.

(** * Soundness facts in [esub] *)

Lemma esub_ui (R : Lit -> Lit -> Prop) : (forall l l', R l l' -> esub (TLit l) (TLit l')) ->
  forall a b : T, uisub R a b -> esub a b.
Proof.
  intros HR a b H; induction H.
  - apply HR; assumption.
  - apply dsubda_top.
  - eapply dsubda_trans; [apply dsubda_int_ll | exact IHuisub].
  - eapply dsubda_trans; [apply dsubda_int_lr | exact IHuisub].
  - apply dsubda_int_r; assumption.
  - apply dsubda_bot.
  - eapply dsubda_trans; [exact IHuisub | apply dsubda_uni_rl].
  - eapply dsubda_trans; [exact IHuisub | apply dsubda_uni_rr].
  - apply dsubda_uni_l; assumption.
Qed.

Lemma esub_struct (a b : T) : uisub (@eq Lit) a b -> esub a b.
Proof.
  apply esub_ui. intros l l' E; subst; apply dsubda_refl.
Qed.

Lemma ui_eq_refl (t : T) : uisub (@eq Lit) t t.
Proof. apply uisub_refl; reflexivity. Qed.

Lemma dsuba_esub (A : T -> T -> Prop) : (forall p q, A p q -> esub p q) ->
  forall x y, dsuba (@DPremise) A x y -> esub x y.
Proof.
  intros HA x y H; induction H.
  - apply dsubda_refl.
  - eapply dsubda_trans; eauto.
  - apply HA; assumption.
  - eapply dsubda_lit; eauto.
  - apply dsubda_top.
  - apply dsubda_bot.
  - apply dsubda_uni_l; assumption.
  - apply dsubda_uni_rl.
  - apply dsubda_uni_rr.
  - apply dsubda_int_r; assumption.
  - apply dsubda_int_ll.
  - apply dsubda_int_lr.
Qed.

Definition lsubE : Lit -> Lit -> Prop := lsub (@RPremise) esub.

Lemma lsubE_esub (ll lr : Lit) : lsubE ll lr -> esub (TLit ll) (TLit lr).
Proof.
  intros [r F]. apply (dsuba_esub (RPremise r)); [exact F | exact (RRuleToDProof r)].
Qed.

Lemma rsub_esub (a b : T) : rsub a b -> esub a b.
Proof.
  apply rsubf_ind'. intros x y H. exact (esub_ui _ lsubE_esub x y H).
Qed.

Lemma rsubam_esub (A : T -> T -> Prop) : (forall p q, A p q -> esub p q) ->
  forall x y, rsubam (@RPremise) A x y -> esub x y.
Proof.
  intros HA x y H; induction H.
  - apply HA; assumption.
  - eapply dsubda_trans; [apply rsub_esub; eassumption |].
    eapply dsubda_trans; [eassumption | apply rsub_esub; eassumption].
  - apply lsubE_esub. exact (Lsub _ _ _ _ r H0).
  - apply dsubda_top.
  - eapply dsubda_trans; [apply dsubda_int_ll | eassumption].
  - eapply dsubda_trans; [apply dsubda_int_lr | eassumption].
  - apply dsubda_int_r; assumption.
  - apply dsubda_bot.
  - eapply dsubda_trans; [eassumption | apply dsubda_uni_rl].
  - eapply dsubda_trans; [eassumption | apply dsubda_uni_rr].
  - apply dsubda_uni_l; assumption.
Qed.

Lemma Intersect_nil : Intersect (@nil Lit) = TTop.
Proof. reflexivity. Qed.

Lemma Intersect_cons (l : Lit) (ls : list Lit) : Intersect (l :: ls) = TIsect (TLit l) (Intersect ls).
Proof. reflexivity. Qed.

Lemma Intersect_app (l1 l2 : list Lit) : esub (TIsect (Intersect l1) (Intersect l2)) (Intersect (l1 ++ l2)).
Proof.
  induction l1 as [|a l1 IH].
  - simpl app. rewrite Intersect_nil. apply dsubda_int_lr.
  - simpl app. rewrite !Intersect_cons. apply dsubda_int_r.
    + apply esub_struct. apply ui_int_ll, ui_int_ll, ui_eq_refl.
    + eapply dsubda_trans; [| exact IH]. apply esub_struct.
      apply ui_int_r; [apply ui_int_ll, ui_int_lr, ui_eq_refl | apply ui_int_lr, ui_eq_refl].
Qed.

Lemma esub_Integrate_gen (t : T) : forall (f : list Lit -> T) (A : T),
  (forall ls, esub (TIsect A (Intersect ls)) (f ls)) -> esub (TIsect A t) (Integrate f t).
Proof.
  induction t as [| | a IHa c IHc | a IHa c IHc | l]; intros f A H; simpl.
  - exact (H []).
  - apply dsubda_int_lr.
  - eapply dsubda_trans; [apply dsubda_dist |]. apply dsubda_uni_l.
    + eapply dsubda_trans; [apply IHa; exact H | apply dsubda_uni_rl].
    + eapply dsubda_trans; [apply IHc; exact H | apply dsubda_uni_rr].
  - eapply dsubda_trans; [| apply (IHa _ (TIsect A c))].
    + apply esub_struct.
      apply ui_int_r; [apply ui_int_r; [apply ui_int_ll, ui_eq_refl | apply ui_int_lr, ui_int_lr, ui_eq_refl] | apply ui_int_lr, ui_int_ll, ui_eq_refl].
    + intro ls. eapply dsubda_trans; [| apply (IHc (fun l' => f (ls ++ l')) (TIsect A (Intersect ls)))].
      * apply esub_struct.
        apply ui_int_r; [apply ui_int_r; [apply ui_int_ll, ui_int_ll, ui_eq_refl | apply ui_int_lr, ui_eq_refl] | apply ui_int_ll, ui_int_lr, ui_eq_refl].
      * intro l'. eapply dsubda_trans; [| apply H]. apply dsubda_int_r.
        -- apply esub_struct. apply ui_int_ll, ui_int_ll, ui_eq_refl.
        -- eapply dsubda_trans; [| apply Intersect_app]. apply esub_struct.
           apply ui_int_r; [apply ui_int_ll, ui_int_lr, ui_eq_refl | apply ui_int_lr, ui_eq_refl].
  - eapply dsubda_trans; [| apply H]. apply esub_struct. rewrite Intersect_cons, Intersect_nil.
    apply ui_int_r; [apply ui_int_ll, ui_eq_refl | apply ui_int_r; [apply ui_int_lr, ui_eq_refl | apply ui_top]].
Qed.

Lemma esub_II (t : T) : esub t (II t).
Proof.
  eapply dsubda_trans; [| apply (esub_Integrate_gen t intersect TTop)].
  - apply esub_struct. apply ui_int_r; [apply ui_top | apply ui_eq_refl].
  - intro ls. eapply dsubda_trans; [apply dsubda_int_lr | apply IntersectorSoundness].
Qed.

Lemma isub'_esub (a b : T) : isub' a b -> esub a b.
Proof.
  apply rsubf_ind'. intros x y H. apply (esub_ui (lsub (@IPremise) esub)); [| exact H].
  intros ll lr [r F]. apply lsubE_esub. apply (Lsub _ _ _ _ r).
  intros p q HR. eapply dsubda_trans; [apply esub_II |]. apply F. constructor; exact HR.
Qed.

(** * Algorithmic relation with [esub] premises *)

Local Notation Usub := (uisub lsubE).

Lemma lsubE_refl (l : Lit) : lsubE l l.
Proof.
  destruct (LiteralReflexivity l) as [r Hr]. apply (Lsub _ _ _ _ r).
  intros p q HP. rewrite (Hr p q HP). apply dsubda_refl.
Qed.

Lemma lsubE_trans (l1 l2 l3 : Lit) : lsubE l1 l2 -> lsubE l2 l3 -> lsubE l1 l3.
Proof.
  intros [rl Fl] [rr Fr]. destruct (LiteralTransitivity rl rr) as [r Hr].
  apply (Lsub _ _ _ _ r). intros p q HP.
  destruct (Hr p q HP) as [pm [[H1 H2] | [H1 H2]]];
    eapply dsubda_trans; (eapply rsubam_esub; [| eassumption]); assumption.
Qed.

Lemma Usub_refl (t : T) : Usub t t.
Proof. apply uisub_refl, lsubE_refl. Qed.

Lemma Usub_trans (a b c : T) : Usub a b -> Usub b c -> Usub a c.
Proof. apply uisub_trans, lsubE_trans. Qed.

Lemma rsub_Usub (a b : T) : rsub a b -> Usub a b.
Proof.
  intros [x y H]. revert H. apply uisub_mono.
  intros l l' [r F]. apply (Lsub _ _ _ _ r). intros p q HP. apply rsub_esub, F, HP.
Qed.

Inductive Conj : T -> list Lit -> Prop :=
| conj_top : Conj TTop []
| conj_lit (l : Lit) : Conj (TLit l) [l]
| conj_unil (a c : T) (ls : list Lit) : Conj a ls -> Conj (TUni a c) ls
| conj_unir (a c : T) (ls : list Lit) : Conj c ls -> Conj (TUni a c) ls
| conj_isect (a c : T) (l1 l2 : list Lit) : Conj a l1 -> Conj c l2 -> Conj (TIsect a c) (l1 ++ l2).

Lemma Int_left (t : T) : forall (f : list Lit -> T) (y : T),
  (forall ls, Conj t ls -> Usub (f ls) y) -> Usub (Integrate f t) y.
Proof.
  induction t as [| | a IHa c IHc | a IHa c IHc | l]; intros f y H; simpl.
  - apply H; constructor.
  - apply ui_bot.
  - apply ui_uni_l; [apply IHa | apply IHc]; intros ls Hls; apply H; constructor; assumption.
  - apply IHa. intros l1 H1. apply IHc. intros l2 H2. apply H. constructor; assumption.
  - apply H; constructor.
Qed.

Lemma Int_right (t : T) (ls : list Lit) : Conj t ls -> forall (f : list Lit -> T) (x : T),
  Usub x (f ls) -> Usub x (Integrate f t).
Proof.
  intros H; induction H; intros f x Hx; simpl.
  - exact Hx.
  - exact Hx.
  - apply ui_uni_rl, IHConj, Hx.
  - apply ui_uni_rr, IHConj, Hx.
  - apply (IHConj1 (fun l => Integrate (fun l' => f (l ++ l')) c)).
    apply (IHConj2 (fun l' => f (l1 ++ l'))). exact Hx.
Qed.

Lemma In_Intersect (l : Lit) (ls : list Lit) : In l ls -> Usub (Intersect ls) (TLit l).
Proof.
  induction ls as [|a ls IH]; intros Hin; [destruct Hin |].
  rewrite Intersect_cons. destruct Hin as [<- | Hin].
  - apply ui_int_ll, ui_lit, lsubE_refl.
  - apply ui_int_lr, IH, Hin.
Qed.

Lemma Conj_Intersect (t : T) (ls' : list Lit) : Conj t ls' -> forall ls, incl ls' ls -> Usub (Intersect ls) t.
Proof.
  intros H; induction H; intros L Hi.
  - apply ui_top.
  - apply In_Intersect, Hi; left; reflexivity.
  - apply ui_uni_rl, IHConj, Hi.
  - apply ui_uni_rr, IHConj, Hi.
  - apply ui_int_r; [apply IHConj1 | apply IHConj2]; intros x Hx; apply Hi, in_or_app; auto.
Qed.

Lemma intersect_Conj (t : T) (ls : list Lit) : Conj t ls -> Usub (intersect ls) t.
Proof.
  intros H. apply Usub_trans with (Intersect ls).
  - apply rsub_Usub, LiteralDereliction.
  - eapply Conj_Intersect; [exact H | apply incl_refl].
Qed.

Lemma Usub_II_refl (t : T) : Usub (II t) t.
Proof. apply Int_left. intros ls H. apply intersect_Conj, H. Qed.

Lemma lsubE_Usub (ll lr : Lit) : lsubE ll lr -> Usub (intersect [ll]) (TLit lr).
Proof.
  intros H. apply Usub_trans with (Intersect [ll]).
  - apply rsub_Usub, LiteralDereliction.
  - rewrite Intersect_cons. apply ui_int_ll, ui_lit, H.
Qed.

(** * Integrated types *)

Fixpoint shape (t : T) : Prop :=
  match t with
  | TTop => True
  | TLit _ => True
  | TIsect a c => shape a /\ shape c
  | _ => False
  end.

Fixpoint flat (t : T) : list Lit :=
  match t with
  | TLit l => [l]
  | TIsect a c => flat a ++ flat c
  | _ => []
  end.

Lemma Integrated_int_iff (t : T) : forall (P : list Lit -> Prop), Integrated_int P t <-> shape t /\ P (flat t).
Proof.
  induction t as [| | a IHa c IHc | a IHa c IHc | l]; intros P; simpl.
  - tauto.
  - tauto.
  - tauto.
  - split.
    + intros H. apply IHa in H. destruct H as [Ha H]. apply IHc in H. destruct H as [Hc H]. auto.
    + intros [[Ha Hc] H]. apply IHa. split; [exact Ha |]. apply IHc. auto.
  - tauto.
Qed.

Lemma Integrate_Integrated (t : T) : forall (f : list Lit -> T),
  (forall ls, Integrated intersected (f ls)) -> Integrated intersected (Integrate f t).
Proof.
  induction t as [| | a IHa c IHc | a IHa c IHc | l]; intros f H; simpl.
  - apply H.
  - exact I.
  - split; auto.
  - apply IHa. intros ls. apply IHc. intros; apply H.
  - apply H.
Qed.

Lemma comp_lit (K : T) (l l' : Lit) : shape K -> In l (flat K) -> lsubE l l' -> Usub K (TLit l').
Proof.
  induction K as [| | a IHa c IHc | a IHa c IHc | l0]; simpl; intros HK Hin Hl.
  - destruct Hin.
  - destruct HK.
  - destruct HK.
  - destruct HK as [Ha Hc]. apply in_app_or in Hin as [Hin | Hin].
    + apply ui_int_ll; auto.
    + apply ui_int_lr; auto.
  - destruct Hin as [<- | []]. apply ui_lit, Hl.
Qed.

Lemma comp_char (K b : T) : Usub K b -> shape K ->
  exists ls', Conj b ls' /\ forall l', In l' ls' -> exists l, In l (flat K) /\ lsubE l l'.
Proof.
  intros H; induction H; simpl; intros HK.
  - exists [lr]. split; [constructor |]. intros l' [<- | []]. exists ll. split; [left; reflexivity | assumption].
  - exists []. split; [constructor | intros _ []].
  - destruct (IHuisub (proj1 HK)) as [ls' [Hc Hcov]]. exists ls'. split; [exact Hc |].
    intros l' Hl'. destruct (Hcov l' Hl') as [l [Hl Hs]]. exists l. split; [apply in_or_app; auto | exact Hs].
  - destruct (IHuisub (proj2 HK)) as [ls' [Hc Hcov]]. exists ls'. split; [exact Hc |].
    intros l' Hl'. destruct (Hcov l' Hl') as [l [Hl Hs]]. exists l. split; [apply in_or_app; auto | exact Hs].
  - destruct (IHuisub1 HK) as [l1 [Hc1 Hcov1]]. destruct (IHuisub2 HK) as [l2 [Hc2 Hcov2]].
    exists (l1 ++ l2). split; [constructor; assumption |].
    intros l' Hl'. apply in_app_or in Hl' as [Hl' | Hl']; auto.
  - destruct HK.
  - destruct (IHuisub HK) as [ls' [Hc Hcov]]. exists ls'. split; [apply conj_unil; exact Hc | exact Hcov].
  - destruct (IHuisub HK) as [ls' [Hc Hcov]]. exists ls'. split; [apply conj_unir; exact Hc | exact Hcov].
  - destruct HK.
Qed.

Lemma build_rs (L : list Lit) (ls' : list Lit) :
  (forall l', In l' ls' -> exists l, In l L /\ lsubE l l') ->
  exists rs : list (sig2T RRule),
    Forall (fun l' => Exists (fun r : sig2T RRule => proj2T2 r = l') rs) ls' /\
    incl (map proj2T1 rs) L /\
    (forall r, In r rs -> forall p q, RPremise (proj2V r) p q -> esub p q).
Proof.
  induction ls' as [|a ls' IH]; intros H.
  - exists []. split; [constructor | split; [intros x [] | intros r []]].
  - destruct (H a (or_introl eq_refl)) as [l [Hl [r F]]].
    destruct IH as [rs [Hf [Hi Hp]]]; [intros l' Hl'; apply H; right; exact Hl' |].
    exists (@exist2T Lit Lit RRule l a r :: rs). split; [| split].
    + constructor.
      * apply Exists_cons_hd. reflexivity.
      * eapply Forall_impl; [| exact Hf]. intros x Hx. apply Exists_cons_tl. exact Hx.
    + simpl. intros x [<- | Hx]; [exact Hl | apply Hi, Hx].
    + intros r0 [<- | Hr0]; [exact F | apply Hp, Hr0].
Qed.

Lemma shape_Usub (K y : T) : shape y -> (forall l, In l (flat y) -> Usub K (TLit l)) -> Usub K y.
Proof.
  induction y as [| | a IHa c IHc | a IHa c IHc | l]; simpl; intros Hy H.
  - apply ui_top.
  - destruct Hy.
  - destruct Hy.
  - destruct Hy as [Ha Hc]. apply ui_int_r; [apply IHa | apply IHc]; auto; intros l Hl; apply H, in_or_app; auto.
  - apply H. left; reflexivity.
Qed.

Lemma EI_Usub (K y : T) (P : list Lit -> Prop) : Exists_Intersection P y ->
  (forall ls, P ls -> forall l, In l ls -> Usub K (TLit l)) -> Usub K y.
Proof.
  revert P. induction y as [| | a IHa c IHc | a IHa c IHc | l]; intros P HE H.
  - apply ui_top.
  - destruct HE.
  - destruct HE as [HE | HE]; [apply ui_uni_rl; eapply IHa | apply ui_uni_rr; eapply IHc]; eauto.
  - assert (HI : Integrated_int P (TIsect a c)) by exact HE.
    apply Integrated_int_iff in HI. destruct HI as [Hs HP].
    apply shape_Usub; [exact Hs |]. apply H, HP.
  - apply (H [l] HE). left; reflexivity.
Qed.

Lemma component_promotion (K b : T) : shape K -> intersected (flat K) -> Usub K b -> Usub K (II b).
Proof.
  intros HK Hint HU.
  destruct (comp_char K b HU HK) as [ls' [Hc Hcov]].
  destruct (build_rs (flat K) ls' Hcov) as [rs [Hf [Hi Hp]]].
  destruct (LiteralPromotion (flat K) ls' rs Hf Hi Hint) as [rs' HE].
  apply (Int_right b ls' Hc).
  apply (EI_Usub K _ _ HE).
  intros ls [Heq [Hi' Hf']] l Hl. subst ls.
  apply in_map_iff in Hl as [r' [Hr' Hin]]. subst l.
  apply comp_lit with (proj2T1 r'); [exact HK | apply Hi', in_map, Hin |].
  apply (Lsub _ _ _ _ (proj2V r')). intros p q HP.
  rewrite Forall_forall in Hf'. specialize (Hf' r' Hin p q HP).
  eapply rsubam_esub; [| exact Hf'].
  intros x y Hxy. apply Exists_exists in Hxy as [r [Hr Hxy]]. exact (Hp r Hr x y Hxy).
Qed.

Lemma promotion (x : T) : forall b, Integrated intersected x -> Usub x b -> Usub x (II b).
Proof.
  induction x as [| | a IHa c IHc | a IHa c IHc | l]; intros b HI HU.
  - apply component_promotion; [exact I | exact HI | exact HU].
  - apply ui_bot.
  - destruct HI as [Ha Hc]. apply uisub_uni_inv in HU as [Ua Uc].
    apply ui_uni_l; auto.
  - assert (HI' : Integrated_int intersected (TIsect a c)) by exact HI.
    apply Integrated_int_iff in HI' as [Hs Hint].
    apply component_promotion; assumption.
  - apply component_promotion; [exact I | exact HI | exact HU].
Qed.

(** * The relation [Wsub] and the inversion of [esub] *)

Definition Wsub (a c : T) : Prop := Usub (II a) c.

Lemma Wsub_refl (t : T) : Wsub t t.
Proof. apply Usub_II_refl. Qed.

Lemma Wsub_trans (a b c : T) : Wsub a b -> Wsub b c -> Wsub a c.
Proof.
  intros H1 H2. apply Usub_trans with (II b); [| exact H2].
  apply promotion; [| exact H1].
  apply Integrate_Integrated, IntersectorIntegrated.
Qed.

Lemma Usub_Wsub (a b : T) : Usub a b -> Wsub a b.
Proof. intros H. eapply Usub_trans; [apply Usub_II_refl | exact H]. Qed.

Lemma rsub_Wsub (a b : T) : rsub a b -> Wsub a b.
Proof. intros H. apply Usub_Wsub, rsub_Usub, H. Qed.

Lemma lsubE_Wsub (ll lr : Lit) : lsubE ll lr -> Wsub (TLit ll) (TLit lr).
Proof. apply lsubE_Usub. Qed.

Lemma rsubam_Wsub (A : T -> T -> Prop) : (forall p q, A p q -> esub p q) -> (forall p q, A p q -> Wsub p q) ->
  forall x y, rsubam (@RPremise) A x y -> Wsub x y.
Proof.
  intros HE HW x y H. induction H.
  - apply HW; assumption.
  - eapply Wsub_trans; [apply rsub_Wsub; eassumption |].
    eapply Wsub_trans; [eassumption | apply rsub_Wsub; eassumption].
  - apply lsubE_Wsub. apply (Lsub _ _ _ _ r). intros p q HP. eapply rsubam_esub; [exact HE | auto].
  - apply ui_top.
  - eapply Wsub_trans; [apply Usub_Wsub, ui_int_ll, Usub_refl | eassumption].
  - eapply Wsub_trans; [apply Usub_Wsub, ui_int_lr, Usub_refl | eassumption].
  - apply ui_int_r; assumption.
  - apply ui_bot.
  - apply ui_uni_rl; assumption.
  - apply ui_uni_rr; assumption.
  - apply ui_uni_l; assumption.
Qed.

Lemma dsuba_Wsub (A : T -> T -> Prop) : (forall p q, A p q -> esub p q) -> (forall p q, A p q -> Wsub p q) ->
  forall x y, dsuba (@DPremise) A x y -> Wsub x y.
Proof.
  intros HE HW x y H. induction H.
  - apply Wsub_refl.
  - eapply Wsub_trans; eassumption.
  - apply HW; assumption.
  - apply (rsubam_Wsub (DPremise r)); [| exact H0 | exact (DRuleToRProof r)].
    intros p q HP. eapply dsuba_esub; [exact HE | apply H, HP].
  - apply ui_top.
  - apply ui_bot.
  - apply ui_uni_l; assumption.
  - apply ui_uni_rl, Wsub_refl.
  - apply ui_uni_rr, Wsub_refl.
  - apply ui_int_r; assumption.
  - apply Usub_Wsub, ui_int_ll, Usub_refl.
  - apply Usub_Wsub, ui_int_lr, Usub_refl.
Qed.

Lemma extension_Wsub (a c : T) : extension a c -> Wsub a c.
Proof.
  intros H. apply Wsub_trans with (II a).
  - apply Usub_refl.
  - apply (dsuba_Wsub (fun _ _ => False)); [intros p q [] | intros p q [] | apply IntersectorCompleteness, H].
Qed.

Lemma esub_Wsub (x y : T) : esub x y -> Wsub x y.
Proof.
  intros H. induction H.
  - apply Wsub_refl.
  - eapply Wsub_trans; eassumption.
  - apply extension_Wsub; assumption.
  - apply (rsubam_Wsub (DPremise r)); [| exact H0 | exact (DRuleToRProof r)].
    intros p q HP. apply H, HP.
  - apply ui_top.
  - apply ui_bot.
  - apply ui_uni_l; assumption.
  - apply ui_uni_rl, Wsub_refl.
  - apply ui_uni_rr, Wsub_refl.
  - apply ui_int_r; assumption.
  - apply Usub_Wsub, ui_int_ll, Usub_refl.
  - apply Usub_Wsub, ui_int_lr, Usub_refl.
  - unfold Wsub. apply Int_left. intros ls Hls.
    inversion Hls; subst. inversion H3; subst.
    + apply ui_uni_rl, intersect_Conj. constructor; assumption.
    + apply ui_uni_rr, intersect_Conj. constructor; assumption.
Qed.

(** * Measures *)

Lemma m_sub (a a' b b' : T) : clos_refl_trans _ subui a a' -> clos_refl_trans _ subui b b' ->
  clos_refl_trans _ mlt (m a b) (m a' b').
Proof.
  intros Ha Hb. apply rt_trans with (m a' b).
  - induction Ha; [apply m_ui_l; assumption | apply rt_refl | eapply rt_trans; eassumption].
  - induction Hb; [apply m_ui_r; assumption | apply rt_refl | eapply rt_trans; eassumption].
Qed.

Lemma t_of_lt_rt (a b c : M) : mlt a b -> clos_refl_trans _ mlt b c -> clos_trans _ mlt a c.
Proof.
  intros H1 H2. assert (G : forall x, clos_trans _ mlt x b -> clos_trans _ mlt x c).
  { clear H1. induction H2; intros x' Hx; auto. eapply t_trans; [exact Hx | apply t_step; assumption]. }
  apply G, t_step, H1.
Qed.

Lemma completeness_aux (x : M) : forall a c, clos_refl_trans _ mlt (m a c) x -> esub a c -> isub a c.
Proof.
  induction x as [x IH] using (well_founded_ind (wf_clos_trans _ _ mltwf)).
  intros a c Hm He. unfold isub, isub'. constructor.
  apply (uisub_mono_sub lsubE); [exact (esub_Wsub a c He) |].
  intros ll lr H1 H2 [r F]. apply (Lsub _ _ _ _ r).
  intros tl tr HP. destruct HP as [p q HR].
  apply (IH (m p q)); [| apply rt_refl | apply F, HR].
  apply t_of_lt_rt with (m (TLit ll) (TLit lr)); [apply (m_lit r), HR |].
  eapply rt_trans; [apply m_sub; eassumption |].
  eapply rt_trans; [apply MeasurePreservation | exact Hm].
Qed.

(** * Decidability *)

Ltac dleft D := let ll := fresh in let lr := fresh in let H1 := fresh in let H2 := fresh in
  intros ll lr H1 H2; apply D; [sub_step H1 | exact H2].

Ltac dright D := let ll := fresh in let lr := fresh in let H1 := fresh in let H2 := fresh in
  intros ll lr H1 H2; apply D; [exact H1 | sub_step H2].

Lemma uisub_dec (R : Lit -> Lit -> Prop) : forall x y : T,
  (forall ll lr, clos_refl_trans _ subui (TLit ll) x -> clos_refl_trans _ subui (TLit lr) y -> {R ll lr} + {~ R ll lr}) ->
  {uisub R x y} + {~ uisub R x y}.
Proof.
  induction x as [| | xa IHa xb IHb | xa IHa xb IHb | l];
    intros y; induction y as [| | ya IHya yb IHyb | ya IHya yb IHyb | l']; intros D.
  (* x = TTop *)
  - left; apply ui_top.
  - right; intro H; inversion H.
  - destruct (IHya ltac:(dright D)) as [Ya|Na]; [left; apply ui_uni_rl, Ya |].
    destruct (IHyb ltac:(dright D)) as [Yb|Nb]; [left; apply ui_uni_rr, Yb |].
    right; intro H; inversion H; subst; contradiction.
  - destruct (IHya ltac:(dright D)) as [Ya|Na]; [| right; intro H; apply uisub_isect_inv in H; tauto].
    destruct (IHyb ltac:(dright D)) as [Yb|Nb]; [left; apply ui_int_r; assumption | right; intro H; apply uisub_isect_inv in H; tauto].
  - right; intro H; inversion H.
  (* x = TBot *)
  - left; apply ui_bot.
  - left; apply ui_bot.
  - left; apply ui_bot.
  - left; apply ui_bot.
  - left; apply ui_bot.
  (* x = TUni *)
  - left; apply ui_top.
  - destruct (IHa _ ltac:(dleft D)) as [Ya|Na]; [| right; intro H; apply uisub_uni_inv in H; tauto].
    destruct (IHb _ ltac:(dleft D)) as [Yb|Nb]; [left; apply ui_uni_l; assumption | right; intro H; apply uisub_uni_inv in H; tauto].
  - destruct (IHa _ ltac:(dleft D)) as [Ya|Na]; [| right; intro H; apply uisub_uni_inv in H; tauto].
    destruct (IHb _ ltac:(dleft D)) as [Yb|Nb]; [left; apply ui_uni_l; assumption | right; intro H; apply uisub_uni_inv in H; tauto].
  - destruct (IHa _ ltac:(dleft D)) as [Ya|Na]; [| right; intro H; apply uisub_uni_inv in H; tauto].
    destruct (IHb _ ltac:(dleft D)) as [Yb|Nb]; [left; apply ui_uni_l; assumption | right; intro H; apply uisub_uni_inv in H; tauto].
  - destruct (IHa _ ltac:(dleft D)) as [Ya|Na]; [| right; intro H; apply uisub_uni_inv in H; tauto].
    destruct (IHb _ ltac:(dleft D)) as [Yb|Nb]; [left; apply ui_uni_l; assumption | right; intro H; apply uisub_uni_inv in H; tauto].
  (* x = TIsect *)
  - left; apply ui_top.
  - destruct (IHa _ ltac:(dleft D)) as [Ya|Na]; [left; apply ui_int_ll, Ya |].
    destruct (IHb _ ltac:(dleft D)) as [Yb|Nb]; [left; apply ui_int_lr, Yb |].
    right; intro H; inversion H; subst; contradiction.
  - destruct (IHa _ ltac:(dleft D)) as [Ya|Na]; [left; apply ui_int_ll, Ya |].
    destruct (IHb _ ltac:(dleft D)) as [Yb|Nb]; [left; apply ui_int_lr, Yb |].
    destruct (IHya ltac:(dright D)) as [Yc|Nc]; [left; apply ui_uni_rl, Yc |].
    destruct (IHyb ltac:(dright D)) as [Yd|Nd]; [left; apply ui_uni_rr, Yd |].
    right; intro H; inversion H; subst; contradiction.
  - destruct (IHya ltac:(dright D)) as [Ya|Na]; [| right; intro H; apply uisub_isect_inv in H; tauto].
    destruct (IHyb ltac:(dright D)) as [Yb|Nb]; [left; apply ui_int_r; assumption | right; intro H; apply uisub_isect_inv in H; tauto].
  - destruct (IHa _ ltac:(dleft D)) as [Ya|Na]; [left; apply ui_int_ll, Ya |].
    destruct (IHb _ ltac:(dleft D)) as [Yb|Nb]; [left; apply ui_int_lr, Yb |].
    right; intro H; inversion H; subst; contradiction.
  (* x = TLit *)
  - left; apply ui_top.
  - right; intro H; inversion H.
  - destruct (IHya ltac:(dright D)) as [Ya|Na]; [left; apply ui_uni_rl, Ya |].
    destruct (IHyb ltac:(dright D)) as [Yb|Nb]; [left; apply ui_uni_rr, Yb |].
    right; intro H; inversion H; subst; contradiction.
  - destruct (IHya ltac:(dright D)) as [Ya|Na]; [| right; intro H; apply uisub_isect_inv in H; tauto].
    destruct (IHyb ltac:(dright D)) as [Yb|Nb]; [left; apply ui_int_r; assumption | right; intro H; apply uisub_isect_inv in H; tauto].
  - destruct (D l l' (rt_refl _ _ _) (rt_refl _ _ _)) as [Y|N]; [left; apply ui_lit, Y |].
    right; intro H; inversion H; subst; contradiction.
Qed.

Lemma list_forall_dec {A : Type} (P : A -> Prop) (l : list A) :
  (forall a, In a l -> {P a} + {~ P a}) -> {forall a, In a l -> P a} + {~ (forall a, In a l -> P a)}.
Proof.
  induction l as [|x l IH]; intros D.
  - left; intros a [].
  - destruct (D x (or_introl eq_refl)) as [Hx|Hx].
    + destruct IH as [H|H]; [intros a Ha; apply D; right; exact Ha | |].
      * left; intros a [<- | Ha]; auto.
      * right; intro H'; apply H; intros a Ha; apply H'; right; exact Ha.
    + right; intro H'; apply Hx, H'; left; reflexivity.
Qed.

Lemma list_exists_dec {A : Type} (P : A -> Prop) (l : list A) :
  (forall a, In a l -> {P a} + {~ P a}) -> {exists a, In a l /\ P a} + {~ (exists a, In a l /\ P a)}.
Proof.
  induction l as [|x l IH]; intros D.
  - right; intros [a [[] _]].
  - destruct (D x (or_introl eq_refl)) as [Hx|Hx].
    + left; exists x; split; [left; reflexivity | exact Hx].
    + destruct IH as [H|H]; [intros a Ha; apply D; right; exact Ha | |].
      * left; destruct H as [a [Ha Pa]]; exists a; split; [right |]; assumption.
      * right; intros [a [[<- | Ha] Pa]]; [contradiction | apply H; exists a; auto].
Qed.

Lemma isub'_dec_aux (x : M) : forall a b, clos_refl_trans _ mlt (m a b) x -> {isub' a b} + {~ isub' a b}.
Proof.
  induction x as [x IH] using (well_founded_induction_type (wf_clos_trans _ _ mltwf)).
  intros a b Hm.
  assert (D : forall ll lr, clos_refl_trans _ subui (TLit ll) a -> clos_refl_trans _ subui (TLit lr) b ->
                {lsub (@IPremise) isub' ll lr} + {~ lsub (@IPremise) isub' ll lr}).
  { intros ll lr H1 H2.
    assert (Hx : clos_refl_trans _ mlt (m (TLit ll) (TLit lr)) x)
      by (eapply rt_trans; [apply m_sub; eassumption | exact Hm]).
    destruct (SyntaxDirectedness_Rules ll lr) as [rules Hrules].
    assert (DR : forall r : RRule ll lr,
               {forall p q, RPremise r p q -> isub' (II p) q} + {~ (forall p q, RPremise r p q -> isub' (II p) q)}).
    { intro r. destruct (SyntaxDirectedness_Premises r) as [ps Hps].
      destruct (list_forall_dec (fun pq => isub' (II (fst pq)) (snd pq)) ps) as [Y|N].
      - intros [p q] Hin. apply (IH (m p q)).
        + apply t_of_lt_rt with (m (TLit ll) (TLit lr)); [apply (m_lit r), Hps, Hin | exact Hx].
        + apply MeasurePreservation.
      - left; intros p q HR; apply (Y (p, q)); apply Hps; exact HR.
      - right; intro H; apply N; intros [p q] Hin; apply H; apply Hps; exact Hin. }
    destruct (list_exists_dec (fun r => forall p q, RPremise r p q -> isub' (II p) q) rules (fun r _ => DR r)) as [Y|N].
    - left. destruct Y as [r [_ Hr]]. apply (Lsub _ _ _ _ r). intros tl tr HP. destruct HP as [p q HR]. apply Hr; exact HR.
    - right. intros [r F]. apply N. exists r. split; [apply Hrules |]. intros p q HR. apply F. constructor; exact HR. }
  destruct (uisub_dec _ a b D) as [Y|N].
  - left; constructor; exact Y.
  - right; intro H; apply N; destruct H; assumption.
Qed.

Theorem IntegratedSoundness : forall tl tr : T, isub tl tr -> esub tl tr.
Proof.
  intros tl tr H. eapply dsubda_trans; [apply esub_II | apply isub'_esub, H].
Qed.

Theorem IntegratedDecidability : forall tl tr : T, {isub tl tr} + {~ isub tl tr}.
Proof.
  intros tl tr. apply (isub'_dec_aux (m (II tl) tr)). apply rt_refl.
Qed.

Theorem IntegratedCompleteness : forall tl tr : T, esub tl tr -> isub tl tr.
Proof.
  intros tl tr H. apply (completeness_aux (m tl tr)); [apply rt_refl | exact H].
Qed.

Theorem DecidabilityOfExtendedSubtyping : forall tl tr : T, {esub tl tr} + {~ esub tl tr}.
Proof.
  intros tl tr. destruct (IntegratedDecidability tl tr) as [H|H].
  - left; apply IntegratedSoundness, H.
  - right; intro H'; apply H, IntegratedCompleteness, H'.
Qed.

End Integrated.
