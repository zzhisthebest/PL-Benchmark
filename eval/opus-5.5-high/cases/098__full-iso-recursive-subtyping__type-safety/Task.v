Require Import syntax_ott.

Require Import Program.Equality.

Require Import Metalib.Metatheory.

Require Export LibTactics.

Require Import Lia.

Require Export equiRec.

(* ================= Helper infrastructure ================= *)

Ltac dec_eq := match goal with |- context[@eq_dec ?T ?i ?a ?b] => destruct (@eq_dec T i a b) end.

Fixpoint fvT (T:typ) : atoms :=
  match T with
  | t_var_f X => singleton X
  | t_arrow A B => fvT A \u fvT B
  | t_mu A => fvT A
  | _ => empty
  end.

Fixpoint fvC (c:castop) : atoms :=
  match c with
  | c_var_f x => singleton x
  | c_arrow c1 c2 => fvC c1 \u fvC c2
  | c_seq c1 c2 => fvC c1 \u fvC c2
  | c_fixc c => fvC c
  | _ => empty
  end.

Fixpoint fvE (e:exp) : atoms :=
  match e with
  | e_var_f x => singleton x
  | e_abs _ e => fvE e
  | e_app e1 e2 => fvE e1 \u fvE e2
  | e_cast _ e => fvE e
  | _ => empty
  end.

Fixpoint substT (u:typ) (z:atom) (T:typ) : typ :=
  match T with
  | t_var_f X => if X == z then u else T
  | t_arrow A B => t_arrow (substT u z A) (substT u z B)
  | t_mu A => t_mu (substT u z A)
  | _ => T
  end.

Fixpoint substC (u:castop) (z:atom) (c:castop) : castop :=
  match c with
  | c_var_f x => if x == z then u else c
  | c_arrow c1 c2 => c_arrow (substC u z c1) (substC u z c2)
  | c_seq c1 c2 => c_seq (substC u z c1) (substC u z c2)
  | c_fixc c => c_fixc (substC u z c)
  | _ => c
  end.

Fixpoint substE (u:exp) (z:atom) (e:exp) : exp :=
  match e with
  | e_var_f x => if x == z then u else e
  | e_abs A e => e_abs A (substE u z e)
  | e_app e1 e2 => e_app (substE u z e1) (substE u z e2)
  | e_cast c e => e_cast c (substE u z e)
  | _ => e
  end.

Fixpoint degT (k:nat) (T:typ) : Prop :=
  match T with
  | t_var_b n => n < k
  | t_arrow A B => degT k A /\ degT k B
  | t_mu A => degT (S k) A
  | _ => True
  end.

Fixpoint degC (k:nat) (c:castop) : Prop :=
  match c with
  | c_var_b n => n < k
  | c_unfold A => lc_typ A
  | c_fold A => lc_typ A
  | c_arrow c1 c2 => degC k c1 /\ degC k c2
  | c_seq c1 c2 => degC k c1 /\ degC k c2
  | c_fixc c => degC (S k) c
  | _ => True
  end.

Fixpoint degE (k:nat) (e:exp) : Prop :=
  match e with
  | e_var_b n => n < k
  | e_abs A e => lc_typ A /\ degE (S k) e
  | e_app e1 e2 => degE k e1 /\ degE k e2
  | e_cast c e => lc_castop c /\ degE k e
  | _ => True
  end.

Fixpoint sizeT (T:typ) : nat :=
  match T with
  | t_arrow A B => S (sizeT A + sizeT B)
  | t_mu A => S (sizeT A)
  | _ => 1
  end.

Fixpoint sizeC (c:castop) : nat :=
  match c with
  | c_arrow c1 c2 => S (sizeC c1 + sizeC c2)
  | c_seq c1 c2 => S (sizeC c1 + sizeC c2)
  | c_fixc c => S (sizeC c)
  | _ => 1
  end.

Fixpoint sizeE (e:exp) : nat :=
  match e with
  | e_abs _ e => S (sizeE e)
  | e_app e1 e2 => S (sizeE e1 + sizeE e2)
  | e_cast _ e => S (sizeE e)
  | _ => 1
  end.

(* ---------- types: degrees and local closure ---------- *)

Lemma degT_open_id : forall T j k u, degT j T -> j <= k -> open_typ_wrt_typ_rec k u T = T.
Proof.
  induction T; simpl; intros j k u Hd Hjk; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; auto; lia.
  - destruct Hd. f_equal; eauto.
  - f_equal. eapply IHT; eauto. lia.
Qed.

Lemma degT_open : forall T k X, degT (S k) T -> degT k (open_typ_wrt_typ_rec k (t_var_f X) T).
Proof.
  induction T; simpl; intros k X Hd; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto; lia.
  - destruct Hd; split; auto.
Qed.

Lemma degT_open_inv : forall T k X, degT k (open_typ_wrt_typ_rec k (t_var_f X) T) -> degT (S k) T.
Proof.
  induction T; simpl; intros k X Hd; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl in Hd; lia.
  - destruct Hd; split; eauto.
  - eauto.
Qed.

Lemma sizeT_open : forall T k X, sizeT (open_typ_wrt_typ_rec k (t_var_f X) T) = sizeT T.
Proof.
  induction T; simpl; intros; auto.
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; auto.
Qed.

Lemma degT_lc_aux : forall n T, sizeT T < n -> degT 0 T -> lc_typ T.
Proof.
  induction n; intros T Hs Hd; [lia|].
  destruct T; simpl in Hs, Hd.
  - lia.
  - constructor.
  - constructor.
  - constructor.
  - destruct Hd. constructor; apply IHn; auto; lia.
  - constructor. intros X. apply IHn.
    + unfold open_typ_wrt_typ. rewrite sizeT_open. lia.
    + apply degT_open. auto.
Qed.

Lemma degT_lc : forall T, degT 0 T -> lc_typ T.
Proof. intros. eapply degT_lc_aux; eauto. Qed.

(* ---------- castops ---------- *)

Lemma degC_open_id : forall c j k u, degC j c -> j <= k -> open_castop_wrt_castop_rec k u c = c.
Proof.
  induction c; simpl; intros j k u Hd Hjk; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; auto; lia.
  - destruct Hd. f_equal; eauto.
  - destruct Hd. f_equal; eauto.
  - f_equal. eapply IHc; eauto. lia.
Qed.

Lemma degC_open : forall c k X, degC (S k) c -> degC k (open_castop_wrt_castop_rec k (c_var_f X) c).
Proof.
  induction c; simpl; intros k X Hd; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto; lia.
  - destruct Hd; split; auto.
  - destruct Hd; split; auto.
Qed.

Lemma degC_open_inv : forall c k X, degC k (open_castop_wrt_castop_rec k (c_var_f X) c) -> degC (S k) c.
Proof.
  induction c; simpl; intros k X Hd; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl in Hd; lia.
  - destruct Hd; split; eauto.
  - destruct Hd; split; eauto.
  - eauto.
Qed.

Lemma sizeC_open : forall c k X, sizeC (open_castop_wrt_castop_rec k (c_var_f X) c) = sizeC c.
Proof.
  induction c; simpl; intros; auto.
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; auto.
Qed.

Lemma degC_lc_aux : forall n c, sizeC c < n -> degC 0 c -> lc_castop c.
Proof.
  induction n; intros c Hs Hd; [lia|].
  destruct c; simpl in Hs, Hd.
  - lia.
  - constructor.
  - constructor.
  - constructor; auto.
  - constructor; auto.
  - destruct Hd. constructor; apply IHn; auto; lia.
  - destruct Hd. constructor; apply IHn; auto; lia.
  - constructor. intros X. apply IHn.
    + unfold open_castop_wrt_castop. rewrite sizeC_open. lia.
    + apply degC_open. auto.
Qed.

Lemma degC_lc : forall c, degC 0 c -> lc_castop c.
Proof. intros. eapply degC_lc_aux; eauto. Qed.

(* ---------- expressions ---------- *)

Lemma degE_open_id : forall e j k u, degE j e -> j <= k -> open_exp_wrt_exp_rec k u e = e.
Proof.
  induction e; simpl; intros j k u Hd Hjk; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; auto; lia.
  - destruct Hd. f_equal. eapply IHe; eauto. lia.
  - destruct Hd. f_equal; eauto.
  - destruct Hd. f_equal; eauto.
Qed.

Lemma degE_open : forall e k X, degE (S k) e -> degE k (open_exp_wrt_exp_rec k (e_var_f X) e).
Proof.
  induction e; simpl; intros k X Hd; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto; lia.
  - destruct Hd; split; auto.
  - destruct Hd; split; auto.
  - destruct Hd; split; auto.
Qed.

Lemma degE_open_inv : forall e k X, degE k (open_exp_wrt_exp_rec k (e_var_f X) e) -> degE (S k) e.
Proof.
  induction e; simpl; intros k X Hd; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl in Hd; lia.
  - destruct Hd; split; eauto.
  - destruct Hd; split; eauto.
  - destruct Hd; split; eauto.
Qed.

Lemma sizeE_open : forall e k X, sizeE (open_exp_wrt_exp_rec k (e_var_f X) e) = sizeE e.
Proof.
  induction e; simpl; intros; auto.
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; auto.
Qed.

Lemma degE_lc_aux : forall n e, sizeE e < n -> degE 0 e -> lc_exp e.
Proof.
  induction n; intros e Hs Hd; [lia|].
  destruct e; simpl in Hs, Hd.
  - lia.
  - constructor.
  - constructor.
  - destruct Hd. constructor; auto. intros x. apply IHn.
    + unfold open_exp_wrt_exp. rewrite sizeE_open. lia.
    + apply degE_open. auto.
  - destruct Hd. constructor; apply IHn; auto; lia.
  - destruct Hd. constructor; auto. apply IHn; auto; lia.
Qed.

Lemma degE_lc : forall e, degE 0 e -> lc_exp e.
Proof. intros. eapply degE_lc_aux; eauto. Qed.

(* ---------- substitution lemmas ---------- *)

Lemma substT_fresh : forall T u z, z `notin` fvT T -> substT u z T = T.
Proof.
  induction T; simpl; intros u z Hz; auto.
  - dec_eq; auto. subst. fsetdec.
  - rewrite IHT1, IHT2; auto.
  - rewrite IHT; auto.
Qed.

Lemma substT_var_eq : forall u z, substT u z (t_var_f z) = u.
Proof. intros. simpl. dec_eq; congruence. Qed.

Lemma substT_var_neq : forall u z X, X <> z -> substT u z (t_var_f X) = t_var_f X.
Proof. intros. simpl. dec_eq; congruence. Qed.

Lemma substT_open_var : forall T u z X k, X <> z -> degT 0 u ->
  substT u z (open_typ_wrt_typ_rec k (t_var_f X) T) = open_typ_wrt_typ_rec k (t_var_f X) (substT u z T).
Proof.
  induction T; simpl; intros u z X k Hne Hu.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
    dec_eq; [contradiction|auto].
  - dec_eq; simpl; auto.
    symmetry. eapply degT_open_id; eauto. lia.
  - auto.
  - auto.
  - f_equal; auto.
  - f_equal; auto.
Qed.

Lemma substT_intro : forall T u z k, z `notin` fvT T ->
  substT u z (open_typ_wrt_typ_rec k (t_var_f z) T) = open_typ_wrt_typ_rec k u T.
Proof.
  induction T; simpl; intros u z k Hz.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
    dec_eq; [auto|contradiction].
  - dec_eq; auto. subst; fsetdec.
  - auto.
  - auto.
  - f_equal; [apply IHT1|apply IHT2]; fsetdec.
  - f_equal; apply IHT; auto.
Qed.

Lemma fvT_open_upper : forall T k u, fvT (open_typ_wrt_typ_rec k u T) [<=] fvT u \u fvT T.
Proof.
  induction T; simpl; intros k u; try fsetdec.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; fsetdec.
  - specialize (IHT1 k u). specialize (IHT2 k u). fsetdec.
  - specialize (IHT (S k) u). fsetdec.
Qed.

Lemma substC_open_var : forall c u z X k, X <> z -> degC 0 u ->
  substC u z (open_castop_wrt_castop_rec k (c_var_f X) c) = open_castop_wrt_castop_rec k (c_var_f X) (substC u z c).
Proof.
  induction c; simpl; intros u z X k Hne Hu; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
    dec_eq; [contradiction|auto].
  - dec_eq; simpl; auto.
    symmetry. eapply degC_open_id; eauto. lia.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
Qed.

Lemma substC_intro : forall c u z k, z `notin` fvC c ->
  substC u z (open_castop_wrt_castop_rec k (c_var_f z) c) = open_castop_wrt_castop_rec k u c.
Proof.
  induction c; simpl; intros u z k Hz; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
    dec_eq; [auto|contradiction].
  - dec_eq; auto. subst; fsetdec.
  - f_equal; [apply IHc1|apply IHc2]; fsetdec.
  - f_equal; [apply IHc1|apply IHc2]; fsetdec.
  - f_equal; apply IHc; auto.
Qed.

Lemma substE_open_var : forall e u z X k, X <> z -> degE 0 u ->
  substE u z (open_exp_wrt_exp_rec k (e_var_f X) e) = open_exp_wrt_exp_rec k (e_var_f X) (substE u z e).
Proof.
  induction e; simpl; intros u z X k Hne Hu; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
    dec_eq; [contradiction|auto].
  - dec_eq; simpl; auto.
    symmetry. eapply degE_open_id; eauto. lia.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
Qed.

Lemma substE_intro : forall e u z k, z `notin` fvE e ->
  substE u z (open_exp_wrt_exp_rec k (e_var_f z) e) = open_exp_wrt_exp_rec k u e.
Proof.
  induction e; simpl; intros u z k Hz; auto.
  - destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl; auto.
    dec_eq; [auto|contradiction].
  - dec_eq; auto. subst; fsetdec.
  - f_equal; apply IHe; auto.
  - f_equal; [apply IHe1|apply IHe2]; fsetdec.
  - f_equal; apply IHe; auto.
Qed.

(* ---------- Amber contexts ---------- *)

Lemma domA_app : forall F G, domA (F ++ G) [=] domA F \u domA G.
Proof.
  induction F as [|[X Y] F]; simpl; intros G; [fsetdec|].
  specialize (IHF G). fsetdec.
Qed.

Lemma In_domA : forall AE X Y, List.In (X,Y) AE -> X `in` domA AE /\ Y `in` domA AE.
Proof.
  induction AE as [|[X0 Y0] AE]; simpl; intros X Y H; [contradiction|].
  destruct H as [H|H]; [inversion H; subst; split; fsetdec|].
  destruct (IHAE _ _ H); split; fsetdec.
Qed.

Lemma domA_In : forall AE X, X `in` domA AE -> exists Y, List.In (X,Y) AE \/ List.In (Y,X) AE.
Proof.
  induction AE as [|[X0 Y0] AE]; simpl; intros X H; [fsetdec|].
  destruct (eq_dec X X0); [subst; exists Y0; left; left; auto|].
  destruct (eq_dec X Y0); [subst; exists X0; right; left; auto|].
  destruct (IHAE X) as [Y [?|?]]; [fsetdec| |]; exists Y; [left|right]; right; auto.
Qed.

Lemma AWF_app_r : forall F G, AmberWF (F ++ G) -> AmberWF G.
Proof. induction F as [|[X Y] F]; simpl; intros G H; auto. inversion H; subst; eauto. Qed.

Lemma AWF_app_l : forall F G, AmberWF (F ++ G) -> AmberWF F.
Proof.
  induction F as [|[X Y] F]; simpl; intros G H; [constructor|].
  inversion H; subst. pose proof (domA_app F G).
  constructor; [eauto|fsetdec|fsetdec|auto].
Qed.

Lemma AWF_disj : forall F G X, AmberWF (F ++ G) -> X `in` domA F -> X `notin` domA G.
Proof.
  induction F as [|[X0 Y0] F]; simpl; intros G X H Hin; [fsetdec|].
  inversion H; subst. pose proof (domA_app F G).
  destruct (eq_dec X X0); [subst; fsetdec|].
  destruct (eq_dec X Y0); [subst; fsetdec|].
  apply IHF; auto. fsetdec.
Qed.

Lemma AWFT_wf : forall AE T, AmberWFT AE T -> AmberWF AE.
Proof.
  induction 1; auto.
  destruct (atom_fresh L) as [X HX]. destruct (atom_fresh (L \u singleton X)) as [Y0 HY].
  match goal with IH : forall X, X `notin` L -> forall Y, _ -> AmberWF _ |- _ =>
    specialize (IH X HX Y0 HY); inversion IH; auto end.
Qed.

Lemma ASub_wf : forall AE S T, AmberSubtyping AE S T -> AmberWF AE.
Proof.
  induction 1; auto.
  destruct (atom_fresh L) as [Y HY]. destruct (atom_fresh (L \u singleton Y)) as [X HX].
  match goal with IH : forall Y, Y `notin` L -> forall X, _ -> AmberWF _ |- _ =>
    specialize (IH Y HY X HX); inversion IH; auto end.
Qed.

Lemma AWFT_mono : forall AE T, AmberWFT AE T -> forall AE', AmberWF AE' -> domA AE [<=] domA AE' -> AmberWFT AE' T.
Proof.
  induction 1; intros AE' Hwf Hsub.
  - constructor; auto.
  - constructor; auto.
  - destruct (In_domA _ _ _ H0) as [HX _].
    destruct (domA_In AE' X) as [Z [HZ|HZ]]; [fsetdec| eapply AWFT_varl; eauto | eapply AWFT_varr; eauto].
  - destruct (In_domA _ _ _ H0) as [_ HY].
    destruct (domA_In AE' Y) as [Z [HZ|HZ]]; [fsetdec| eapply AWFT_varl; eauto | eapply AWFT_varr; eauto].
  - constructor; auto.
  - apply (AWFT_rec (L \u domA AE') _ _ Y). intros X HX Y' HY'.
    apply (H0 X ltac:(fsetdec) Y' ltac:(fsetdec)).
    + constructor; auto; fsetdec.
    + simpl. fsetdec.
Qed.

Lemma AWFT_deg : forall AE T, AmberWFT AE T -> degT 0 T.
Proof.
  induction 1; simpl; auto.
  destruct (atom_fresh L) as [X HX]. destruct (atom_fresh (L \u singleton X)) as [Y0 HY].
  eapply degT_open_inv. apply (H0 X HX Y0 HY).
Qed.

Lemma ASub_reg : forall AE S T, AmberSubtyping AE S T -> AmberWFT AE S /\ AmberWFT AE T.
Proof.
  induction 1.
  - split; constructor; auto.
  - split; [auto| constructor; auto].
  - destruct IHAmberSubtyping1, IHAmberSubtyping2; split; constructor; auto.
  - split; [eapply AWFT_varl|eapply AWFT_varr]; eauto.
  - destruct (atom_fresh empty) as [Z _].
    split.
    + apply (AWFT_rec (L) _ _ Z). intros X HX Y HY.
      destruct (H0 Y ltac:(fsetdec) X ltac:(fsetdec)); auto.
    + assert (Hwf : AmberWF AE) by (eapply ASub_wf; eapply ASub_rec; eauto).
      apply (AWFT_rec (L \u domA AE) _ _ Z). intros X HX Y HY.
      destruct (H0 X ltac:(fsetdec) Y ltac:(fsetdec)) as [_ HB].
      eapply AWFT_mono; eauto.
      * constructor; auto; fsetdec.
      * simpl. fsetdec.
  - split; auto.
Qed.

Lemma ASub_weaken : forall AE S T, AmberSubtyping AE S T -> forall AE', AmberWF AE' ->
  (forall X Y, List.In (X,Y) AE -> List.In (X,Y) AE') -> domA AE [<=] domA AE' ->
  AmberSubtyping AE' S T.
Proof.
  induction 1; intros AE' Hwf Hin Hd.
  - constructor; auto.
  - constructor; auto. eapply AWFT_mono; eauto.
  - apply ASub_arrow; auto.
  - apply ASub_var; auto.
  - apply ASub_rec with (L := L \u domA AE'). intros Y HY X HX.
    apply H0; [fsetdec|fsetdec| | |].
    + constructor; auto; fsetdec.
    + simpl. intros ? ? [Heq|Hi]; [left; auto|right; auto].
    + simpl. fsetdec.
  - apply ASub_self; auto. eapply AWFT_mono; eauto.
Qed.

Lemma ASub_refl : forall AE T, AmberWFT AE T -> AE = nil -> AmberSubtyping nil T T.
Proof.
  induction 1; intros; subst.
  - constructor; constructor.
  - apply ASub_top; repeat constructor.
  - inversion H0.
  - inversion H0.
  - apply ASub_arrow; auto.
  - apply ASub_self; [constructor|]. apply (AWFT_rec (L) _ _ Y); auto.
Qed.

Lemma sigma_var_cases : forall F a b X Y U V,
  AmberWF (F ++ (a,b)::nil) -> List.In (X,Y) (F ++ (a,b)::nil) -> b `notin` fvT U ->
  (substT V b (substT U a (t_var_f X)) = U /\ substT V b (substT U a (t_var_f Y)) = V)
  \/ (List.In (X,Y) F /\ substT V b (substT U a (t_var_f X)) = t_var_f X
      /\ substT V b (substT U a (t_var_f Y)) = t_var_f Y).
Proof.
  intros F a b X Y U V Hwf Hin Hb.
  assert (Hab: a <> b). { apply AWF_app_r in Hwf. inversion Hwf; auto. }
  apply in_app_or in Hin. destruct Hin as [Hin|Hin].
  - right. destruct (In_domA _ _ _ Hin) as [HX HY].
    assert (HXn : X `notin` domA ((a,b)::nil)) by (eapply AWF_disj; eauto).
    assert (HYn : Y `notin` domA ((a,b)::nil)) by (eapply AWF_disj; eauto).
    simpl in HXn, HYn.
    rewrite (substT_var_neq U a X), (substT_var_neq V b X), (substT_var_neq U a Y), (substT_var_neq V b Y);
      try fsetdec. auto.
  - left. simpl in Hin. destruct Hin as [Hin|[]]. inversion Hin; subst.
    rewrite substT_var_eq, substT_fresh by auto.
    rewrite substT_var_neq by auto. rewrite substT_var_eq. auto.
Qed.

Lemma AWFT_subst : forall AE C, AmberWFT AE C -> forall F a b U V,
  AE = F ++ (a,b)::nil -> AmberWFT nil U -> AmberWFT nil V -> b `notin` fvT U ->
  AmberWFT F (substT V b (substT U a C)).
Proof.
  induction 1; intros F a b U V HE HU HV Hb; subst.
  - constructor. eapply AWF_app_l; eauto.
  - constructor. eapply AWF_app_l; eauto.
  - destruct (sigma_var_cases F a b X Y U V H H0 Hb) as [[E1 E2]|[Hin [E1 E2]]]; rewrite E1.
    + eapply AWFT_mono; eauto. eapply AWF_app_l; eauto. simpl; fsetdec.
    + eapply AWFT_varl; eauto. eapply AWF_app_l; eauto.
  - destruct (sigma_var_cases F a b X Y U V H H0 Hb) as [[E1 E2]|[Hin [E1 E2]]]; rewrite E2.
    + eapply AWFT_mono; eauto. eapply AWF_app_l; eauto. simpl; fsetdec.
    + eapply AWFT_varr; eauto. eapply AWF_app_l; eauto.
  - simpl. constructor; eauto.
  - simpl. apply (AWFT_rec (L \u singleton a \u singleton b) _ _ Y). intros X HX Y' HY'.
    unfold open_typ_wrt_typ.
    rewrite <- substT_open_var; [|fsetdec|eapply AWFT_deg; eauto].
    rewrite <- substT_open_var; [|fsetdec|eapply AWFT_deg; eauto].
    apply (H0 X ltac:(fsetdec) Y' ltac:(fsetdec) ((X,Y')::F) a b U V); auto.
Qed.

Lemma ASub_subst : forall AE C D, AmberSubtyping AE C D -> forall F a b U V,
  AE = F ++ (a,b)::nil -> AmberSubtyping nil U V -> b `notin` fvT U ->
  AmberSubtyping F (substT V b (substT U a C)) (substT V b (substT U a D)).
Proof.
  induction 1; intros F a b U V HE HUV Hb; subst;
    destruct (ASub_reg _ _ _ HUV) as [HU HV].
  - simpl. constructor. eapply AWF_app_l; eauto.
  - simpl. constructor. eapply AWF_app_l; eauto. eapply AWFT_subst; eauto.
  - simpl. apply ASub_arrow; eauto.
  - destruct (sigma_var_cases F a b X Y U V H H0 Hb) as [[E1 E2]|[Hin [E1 E2]]]; rewrite E1, E2.
    + eapply ASub_weaken; eauto.
      * eapply AWF_app_l; eauto.
      * simpl; intros; contradiction.
      * simpl; fsetdec.
    + apply ASub_var; auto. eapply AWF_app_l; eauto.
  - simpl. apply ASub_rec with (L := L \u singleton a \u singleton b). intros Y HY X HX.
    unfold open_typ_wrt_typ.
    rewrite <- substT_open_var; [|fsetdec|eapply AWFT_deg; eauto].
    rewrite <- substT_open_var; [|fsetdec|eapply AWFT_deg; eauto].
    rewrite <- substT_open_var; [|fsetdec|eapply AWFT_deg; eauto].
    rewrite <- substT_open_var; [|fsetdec|eapply AWFT_deg; eauto].
    apply (H0 Y ltac:(fsetdec) X ltac:(fsetdec) ((X,Y)::F) a b U V); auto.
  - apply ASub_self. eapply AWF_app_l; eauto.
    apply (AWFT_subst _ _ H0 F a b U V); auto.
Qed.

Lemma AWFT_unfold : forall A, AmberWFT nil (t_mu A) -> AmberWFT nil (open_typ_wrt_typ A (t_mu A)).
Proof.
  intros A H. inversion H; subst.
  match goal with Hr : forall X, X `notin` ?L -> forall Y, _ -> AmberWFT _ _ |- _ =>
    destruct (atom_fresh (L \u fvT A)) as [Xa HXa];
    destruct (atom_fresh (L \u singleton Xa \u fvT A)) as [Yb HYb];
    pose proof (AWFT_subst _ _ (Hr Xa ltac:(fsetdec) Yb ltac:(fsetdec)) nil Xa Yb (t_mu A) (t_mu A)
                  eq_refl H H ltac:(simpl; fsetdec)) as Hs
  end.
  unfold open_typ_wrt_typ in *.
  rewrite substT_intro in Hs by fsetdec.
  rewrite substT_fresh in Hs; auto.
  pose proof (fvT_open_upper A 0 (t_mu A)). simpl in *. fsetdec.
Qed.

Lemma ASub_unfold_aux : forall AE S T, AmberSubtyping AE S T -> AE = nil -> forall A B,
  S = t_mu A -> T = t_mu B ->
  AmberSubtyping nil (open_typ_wrt_typ A (t_mu A)) (open_typ_wrt_typ B (t_mu B)).
Proof.
  intros AE S T H. pose proof H as H'.
  destruct H as [AE0 Hwf | AE0 A0 Hwf Hwft | AE0 A1 A2 B1 B2 H1 H2 | AE0 X Y Hwf Hin
                | L AE0 A0 B0 Hrec | AE0 A0 Hwf Hwft];
    intros HE A B HS HT; subst; try discriminate.
  - inversion HS; inversion HT; subst.
    destruct (atom_fresh (L \u fvT A \u fvT B)) as [Y HY].
    destruct (atom_fresh (L \u singleton Y \u fvT A \u fvT B)) as [X HX].
    pose proof (ASub_subst _ _ _ (Hrec Y ltac:(fsetdec) X ltac:(fsetdec)) nil X Y (t_mu A) (t_mu B)
                  eq_refl H' ltac:(simpl; fsetdec)) as Hs.
    unfold open_typ_wrt_typ in *.
    rewrite substT_intro in Hs by fsetdec.
    rewrite (substT_fresh (open_typ_wrt_typ_rec 0 (t_mu A) A)) in Hs
      by (pose proof (fvT_open_upper A 0 (t_mu A)); simpl in *; fsetdec).
    rewrite (substT_fresh (open_typ_wrt_typ_rec 0 (t_var_f Y) B)) in Hs
      by (pose proof (fvT_open_upper B 0 (t_var_f Y)); simpl in *; fsetdec).
    rewrite substT_intro in Hs by fsetdec.
    exact Hs.
  - inversion HS; inversion HT; subst.
    eapply ASub_refl; eauto. apply AWFT_unfold; auto.
Qed.

Lemma ASub_unfold : forall A B, AmberSubtyping nil (t_mu A) (t_mu B) ->
  AmberSubtyping nil (open_typ_wrt_typ A (t_mu A)) (open_typ_wrt_typ B (t_mu B)).
Proof. intros. eapply ASub_unfold_aux; eauto. Qed.

(* ---------- chains of subtyping ---------- *)

Inductive subs : typ -> typ -> Prop :=
| subs_refl : forall T, subs T T
| subs_step : forall S M T, AmberSubtyping nil S M -> subs M T -> subs S T.

#[local] Hint Constructors subs : core.

Lemma subs_trans : forall S M T, subs S M -> subs M T -> subs S T.
Proof. induction 1; eauto. Qed.

Lemma subs_snoc : forall S M T, subs S M -> AmberSubtyping nil M T -> subs S T.
Proof. intros. eapply subs_trans; eauto. Qed.

Lemma Typing_subs : forall G e S T, Typing G e S -> subs S T -> Typing G e T.
Proof.
  intros G e S T H Hs. revert H. induction Hs; intros; auto.
  apply IHHs. eapply Typing_sub; eauto.
Qed.

Lemma subs_top : forall S T, subs S T -> S = t_top -> T = t_top.
Proof.
  induction 1; intros; subst; auto.
  inversion H; subst; auto.
Qed.

Lemma subs_int : forall S T, subs S T -> S = t_int -> T = t_int \/ T = t_top.
Proof.
  induction 1; intros; subst; auto.
  inversion H; subst; auto.
  right. eapply subs_top; eauto.
Qed.

Lemma subs_arrow : forall S T, subs S T -> forall A B, S = t_arrow A B ->
  T = t_top \/ exists A' B', T = t_arrow A' B' /\ subs A' A /\ subs B B'.
Proof.
  induction 1; intros A B HS; subst.
  - right. exists A, B. auto.
  - inversion H; subst.
    + left. eapply subs_top; eauto.
    + destruct (IHsubs _ _ eq_refl) as [?|[A' [B' [? [? ?]]]]]; auto.
      right. exists A', B'. split; auto. split; eauto using subs_snoc.
Qed.

Lemma subs_mu : forall S T, subs S T -> forall A, S = t_mu A ->
  T = t_top \/ exists B, T = t_mu B /\ subs (open_typ_wrt_typ A (t_mu A)) (open_typ_wrt_typ B (t_mu B)).
Proof.
  induction 1; intros A HS; subst.
  - right. exists A. auto.
  - assert (HM : M = t_top \/ exists C, M = t_mu C) by (inversion H; subst; eauto).
    destruct HM as [HM|[C HM]]; subst.
    + left. eapply subs_top; eauto.
    + destruct (IHsubs _ eq_refl) as [?|[B [? ?]]]; auto.
      right. exists B. split; auto. eapply subs_step; eauto. apply ASub_unfold; auto.
Qed.

(* ---------- typing: regularity, weakening, substitution ---------- *)

Lemma WFTmE_uniq : forall G, WFTmE G -> uniq G.
Proof. induction 1; auto. Qed.

Lemma Typing_wf : forall G e T, Typing G e T -> WFTmE G.
Proof.
  induction 1; auto.
  destruct (atom_fresh L) as [x Hx]. specialize (H0 x Hx). inversion H0; auto.
Qed.

Lemma WFTmE_remove : forall F x U G, WFTmE (F ++ (x,U)::G) -> WFTmE (F ++ G).
Proof.
  induction F as [|[y A] F]; simpl; intros x U G H.
  - inversion H; auto.
  - inversion H; subst. constructor; eauto.
    all: rewrite dom_app in *; simpl in *; fsetdec.
Qed.

Lemma WFT_deg : forall D A, WFT D A -> degT 0 A.
Proof.
  induction 1; simpl; auto.
  destruct (atom_fresh L) as [X HX]. eapply degT_open_inv. apply (H0 X HX).
Qed.

Lemma TypCast_deg : forall D E A B c, TypCast D E A B c -> degC 0 c.
Proof.
  induction 1; simpl; auto.
  - apply degT_lc. eapply WFT_deg; eauto.
  - apply degT_lc. eapply WFT_deg; eauto.
  - destruct (atom_fresh L) as [cx Hcx]. split.
    + eapply degC_open_inv. apply (H0 cx Hcx).
    + eapply degC_open_inv. apply (H2 cx Hcx).
Qed.

Lemma Typing_deg : forall G e T, Typing G e T -> degE 0 e.
Proof.
  induction 1; simpl; auto.
  - destruct (atom_fresh L) as [x Hx]. split.
    + pose proof (Typing_wf _ _ _ (H x Hx)) as Hw. inversion Hw; subst.
      apply degT_lc. eapply WFT_deg; eauto.
    + eapply degE_open_inv. apply (H0 x Hx).
  - split; auto. apply degC_lc. eapply TypCast_deg; eauto.
Qed.

Lemma Typing_weaken : forall G0 e T, Typing G0 e T -> forall F H G,
  G0 = F ++ G -> WFTmE (F ++ H ++ G) -> Typing (F ++ H ++ G) e T.
Proof.
  induction 1; intros F H' G' HE Hwf; subst.
  - constructor; auto.
  - constructor; auto; apply binds_weaken; auto.
  - apply Typing_abs with (L := L \u dom (F ++ H' ++ G')). intros x Hx.
    apply (H0 x ltac:(fsetdec) ((x,A1)::F) H' G'); auto.
    pose proof (Typing_wf _ _ _ (H x ltac:(fsetdec))) as Hw. inversion Hw; subst.
    simpl. constructor; auto.
  - econstructor; eauto.
  - econstructor; eauto.
  - eapply Typing_sub; eauto.
Qed.

Lemma Typing_subst : forall G0 e T, Typing G0 e T -> forall F x U G u,
  G0 = F ++ (x,U)::G -> Typing G u U -> degE 0 u -> Typing (F ++ G) (substE u x e) T.
Proof.
  induction 1; intros F z U G' u HE Hu Hdeg; subst; simpl.
  - constructor. apply (WFTmE_remove F z U G'); auto.
  - dec_eq.
    + subst. assert (A = U).
      { eapply binds_mid_eq with (x := z) (F := F) (E := G'); [eassumption|].
        apply WFTmE_uniq; auto. }
      subst. apply (Typing_weaken _ _ _ Hu nil F G'); auto. apply (WFTmE_remove F z U G'); auto.
    + constructor. apply (WFTmE_remove F z U G'); auto.
      eapply binds_remove_mid with (y := z) (b := U) (F := F) (G := G'); eauto.
  - apply Typing_abs with (L := L \u singleton z \u dom (F ++ G')). intros y Hy.
    unfold open_exp_wrt_exp. rewrite <- substE_open_var; [|fsetdec|auto].
    apply (H0 y ltac:(fsetdec) ((y,A1)::F) z U G' u); auto.
  - econstructor; eauto.
  - econstructor; eauto.
  - eapply Typing_sub; eauto.
Qed.

(* ---------- casts: weakening, substitution, reversal ---------- *)

Lemma TypCast_weaken : forall D E0 A B c, TypCast D E0 A B c -> forall F G E,
  E0 = F ++ E -> uniq (F ++ G ++ E) -> TypCast D (F ++ G ++ E) A B c.
Proof.
  induction 1; intros F G E' HE Hu; subst.
  - constructor; auto.
  - constructor; eauto.
  - apply TCast_unfold; auto.
  - apply TCast_fold; auto.
  - eapply TCast_seq; eauto.
  - constructor; auto; apply binds_weaken; auto.
  - apply TCast_fix with (L := L \u dom (F ++ G ++ E')); intros cx Hcx.
    + apply (H0 cx ltac:(fsetdec) ((cx, (t_arrow A1 B1, t_arrow A2 B2)) :: F) G E'); auto.
      simpl. apply uniq_cons; auto.
    + apply (H2 cx ltac:(fsetdec) ((cx, (t_arrow A1 B1, t_arrow A2 B2)) :: F) G E'); auto.
      simpl. apply uniq_cons; auto.
Qed.

Lemma uniq_rm : forall (A:Type) F z (a:A) E, uniq (F ++ (z,a)::E) -> uniq (F ++ E).
Proof. intros. apply uniq_remove_mid with (F := z ~ a). auto. Qed.

Lemma TypCast_subst : forall D E0 A B c, TypCast D E0 A B c -> forall F cx P Q E u,
  E0 = F ++ (cx,(P,Q))::E -> TypCast D E P Q u -> degC 0 u ->
  TypCast D (F ++ E) A B (substC u cx c).
Proof.
  induction 1; intros F z P Q E' u HE Hu Hdeg; subst; simpl.
  - constructor; auto. apply (uniq_rm _ F z (P,Q) E'); auto.
  - constructor; eauto.
  - apply TCast_unfold; auto. apply (uniq_rm _ F z (P,Q) E'); auto.
  - apply TCast_fold; auto. apply (uniq_rm _ F z (P,Q) E'); auto.
  - eapply TCast_seq; eauto.
  - dec_eq.
    + subst. assert (Heq : (A,B) = (P,Q)).
      { eapply binds_mid_eq with (x := z) (F := F) (E := E'); [eassumption|eassumption]. }
      inversion Heq; subst.
      apply (TypCast_weaken _ _ _ _ _ Hu nil F E'); auto. apply (uniq_rm _ F z (P,Q) E'); auto.
    + constructor; auto. apply (uniq_rm _ F z (P,Q) E'); auto.
      eapply binds_remove_mid with (y := z) (b := (P,Q)) (F := F) (G := E'); eauto.
  - apply TCast_fix with (L := L \u singleton z); intros cx Hcx;
      unfold open_castop_wrt_castop; rewrite <- substC_open_var; auto.
    + apply (H0 cx ltac:(fsetdec) ((cx, (t_arrow A1 B1, t_arrow A2 B2)) :: F) z P Q E' u); auto.
    + apply (H2 cx ltac:(fsetdec) ((cx, (t_arrow A1 B1, t_arrow A2 B2)) :: F) z P Q E' u); auto.
Qed.

Fixpoint swapE (E:cctx) : cctx :=
  match E with
  | nil => nil
  | (x,(A,B))::E' => (x,(B,A)) :: swapE E'
  end.

Lemma swapE_dom : forall E, dom (swapE E) = dom E.
Proof. induction E as [|[x [A B]] E]; simpl; auto. rewrite IHE. auto. Qed.

Lemma swapE_uniq : forall E, uniq E -> uniq (swapE E).
Proof.
  induction E as [|[x [A B]] E]; simpl; intros H; auto.
  inversion H; subst. apply uniq_cons; auto. rewrite swapE_dom; auto.
Qed.

Lemma swapE_In : forall E x A B, List.In (x,(A,B)) E -> List.In (x,(B,A)) (swapE E).
Proof.
  induction E as [|[y [C D]] E]; simpl; intros x A B H; [contradiction|].
  destruct H as [H|H]; [inversion H; subst; left; auto | right; auto].
Qed.

Lemma rev_open : forall c k u,
  rev_cast (open_castop_wrt_castop_rec k u c) = open_castop_wrt_castop_rec k (rev_cast u) (rev_cast c).
Proof.
  induction c; simpl; intros; auto; try (f_equal; auto).
  destruct (lt_eq_lt_dec n k) as [[?|?]|?]; auto.
Qed.

Lemma TypCast_rev : forall D E A B c, TypCast D E A B c -> TypCast D (swapE E) B A (rev_cast c).
Proof.
  induction 1; simpl.
  - constructor; auto using swapE_uniq.
  - constructor; auto.
  - apply TCast_fold; auto using swapE_uniq.
  - apply TCast_unfold; auto using swapE_uniq.
  - eapply TCast_seq; eauto.
  - constructor; auto using swapE_uniq, swapE_In.
  - apply TCast_fix with (L := L); intros cx Hcx; unfold open_castop_wrt_castop.
    + replace (open_castop_wrt_castop_rec 0 (c_var_f cx) (rev_cast c1))
        with (rev_cast (open_castop_wrt_castop_rec 0 (c_var_f cx) c1)) by (rewrite rev_open; auto).
      apply (H0 cx Hcx).
    + replace (open_castop_wrt_castop_rec 0 (c_var_f cx) (rev_cast c2))
        with (rev_cast (open_castop_wrt_castop_rec 0 (c_var_f cx) c2)) by (rewrite rev_open; auto).
      apply (H2 cx Hcx).
Qed.

(* ---------- inversion lemmas ---------- *)

Lemma inv_lit : forall G i T, Typing G (e_lit i) T -> subs t_int T.
Proof.
  intros G i T H. remember (e_lit i) as e0. induction H; inversion Heqe0; subst; eauto using subs_snoc.
Qed.

Lemma inv_abs : forall G A e T, Typing G (e_abs A e) T ->
  exists L A2, (forall x, x `notin` L -> Typing ((x,A)::G) (open_exp_wrt_exp e (e_var_f x)) A2)
               /\ subs (t_arrow A A2) T.
Proof.
  intros G A e T H. remember (e_abs A e) as e0. induction H; inversion Heqe0; subst.
  - exists L, A2. auto.
  - destruct IHTyping as [L [A2 [? ?]]]; auto. exists L, A2. eauto using subs_snoc.
Qed.

Lemma inv_app : forall G e1 e2 T, Typing G (e_app e1 e2) T ->
  exists A1 A2, Typing G e1 (t_arrow A1 A2) /\ Typing G e2 A1 /\ subs A2 T.
Proof.
  intros G e1 e2 T H. remember (e_app e1 e2) as e0. induction H; inversion Heqe0; subst.
  - exists A1, A2. auto.
  - destruct IHTyping as [A1 [A2 [? [? ?]]]]; auto. exists A1, A2. eauto using subs_snoc.
Qed.

Lemma inv_cast : forall G c e T, Typing G (e_cast c e) T ->
  exists A B, Typing G e A /\ TypCast nil nil A B c /\ subs B T.
Proof.
  intros G c e T H. remember (e_cast c e) as e0. induction H; inversion Heqe0; subst.
  - exists A, B. auto.
  - destruct IHTyping as [A1 [A2 [? [? ?]]]]; auto. exists A1, A2. eauto using subs_snoc.
Qed.

Lemma value_deg : forall v, value v -> lc_exp v.
Proof.
  induction 1; auto.
  - constructor.
  - constructor; auto. constructor; auto.
  - constructor; auto. constructor; auto.
Qed.

Lemma canon_arrow : forall G v A1 A2, value v -> Typing G v (t_arrow A1 A2) ->
  (exists A e, v = e_abs A e) \/ (exists c1 c2 e, v = e_cast (c_arrow c1 c2) e).
Proof.
  intros G v A1 A2 Hv Ht. destruct Hv.
  - apply inv_lit in Ht. destruct (subs_int _ _ Ht eq_refl); discriminate.
  - left; eauto.
  - destruct (inv_cast _ _ _ _ Ht) as [X [Y [_ [Hc Hs]]]].
    inversion Hc; subst.
    destruct (subs_mu _ _ Hs _ eq_refl) as [?|[B [? ?]]]; discriminate.
  - right; eauto.
Qed.

Lemma canon_mu : forall G v A, value v -> Typing G v (t_mu A) ->
  exists B v', v = e_cast (c_fold B) v'.
Proof.
  intros G v A Hv Ht. destruct Hv.
  - apply inv_lit in Ht. destruct (subs_int _ _ Ht eq_refl); discriminate.
  - destruct (inv_abs _ _ _ _ Ht) as [L [A2 [_ Hs]]].
    destruct (subs_arrow _ _ Hs _ _ eq_refl) as [?|[? [? [? _]]]]; discriminate.
  - eauto.
  - destruct (inv_cast _ _ _ _ Ht) as [X [Y [_ [Hc Hs]]]].
    inversion Hc; subst.
    destruct (subs_arrow _ _ Hs _ _ eq_refl) as [?|[? [? [? _]]]]; discriminate.
Qed.

Theorem preservation: forall e T,
  Typing nil e T -> forall e',
  Reduction e e' -> Typing nil e' T.
Proof.
  intros e T Htyp e' Hred. revert T Htyp.
  induction Hred; intros T Htyp.
  - (* beta *)
    destruct (inv_app _ _ _ _ Htyp) as [A1 [A2 [Hf [Ha Hs]]]].
    destruct (inv_abs _ _ _ _ Hf) as [L [A3 [Hb Hs2]]].
    destruct (subs_arrow _ _ Hs2 _ _ eq_refl) as [?|[A' [B' [Heq [HsA HsB]]]]]; [discriminate|].
    inversion Heq; subst.
    destruct (atom_fresh (L \u fvE e)) as [x Hx].
    pose proof (Typing_subst _ _ _ (Hb x ltac:(fsetdec)) nil x A nil e' eq_refl
                  (Typing_subs _ _ _ _ Ha HsA) (Typing_deg _ _ _ Ha)) as Ht.
    simpl in Ht. unfold open_exp_wrt_exp in *.
    rewrite substE_intro in Ht by fsetdec.
    eapply Typing_subs; eauto. eapply subs_trans; eauto.
  - (* appl *)
    destruct (inv_app _ _ _ _ Htyp) as [A1 [A2 [Hf [Ha Hs]]]].
    eapply Typing_subs; eauto. eapply Typing_app; eauto.
  - (* appr *)
    destruct (inv_app _ _ _ _ Htyp) as [A1 [A2 [Hf [Ha Hs]]]].
    eapply Typing_subs; eauto. eapply Typing_app; eauto.
  - (* cast arrow *)
    destruct (inv_app _ _ _ _ Htyp) as [A1 [A2 [Hf [Ha Hs]]]].
    destruct (inv_cast _ _ _ _ Hf) as [X [Y [He1 [Hc Hs2]]]].
    inversion Hc; subst.
    destruct (subs_arrow _ _ Hs2 _ _ eq_refl) as [?|[A' [B' [Heq [HsA HsB]]]]]; [discriminate|].
    inversion Heq; subst.
    eapply Typing_subs; [|eapply subs_trans; [exact HsB|exact Hs]].
    eapply Typing_cast; eauto.
    eapply Typing_app; eauto.
    eapply Typing_cast; [eapply Typing_subs; eauto|].
    match goal with Hc1 : TypCast nil nil _ _ c1 |- _ => apply (TypCast_rev _ _ _ _ _ Hc1) end.
  - (* cast seq *)
    destruct (inv_cast _ _ _ _ Htyp) as [A [B [He [Hc Hs]]]].
    inversion Hc; subst.
    eapply Typing_subs; eauto. eapply Typing_cast; eauto. eapply Typing_cast; eauto.
  - (* cast congruence *)
    destruct (inv_cast _ _ _ _ Htyp) as [A [B [He [Hc Hs]]]].
    eapply Typing_subs; eauto. eapply Typing_cast; eauto.
  - (* castelim *)
    destruct (inv_cast _ _ _ _ Htyp) as [X [Y [He [Hc Hs]]]].
    inversion Hc; subst.
    destruct (inv_cast _ _ _ _ He) as [Z [W [Hv [Hc2 Hs2]]]].
    inversion Hc2; subst.
    destruct (subs_mu _ _ Hs2 _ eq_refl) as [?|[B [Heq HsU]]]; [discriminate|].
    inversion Heq; subst.
    eapply Typing_subs; [eapply Typing_subs; eauto|exact Hs].
  - (* castid *)
    destruct (inv_cast _ _ _ _ Htyp) as [A [B [He [Hc Hs]]]].
    inversion Hc; subst.
    eapply Typing_subs; eauto.
  - (* castfix *)
    destruct (inv_cast _ _ _ _ Htyp) as [A [B [He [Hc Hs]]]].
    pose proof (TypCast_deg _ _ _ _ _ Hc) as Hdeg.
    inversion Hc; subst.
    eapply Typing_subs; eauto. eapply Typing_cast; eauto.
    unfold open_castop_wrt_castop. simpl.
    destruct (atom_fresh (L \u fvC c1 \u fvC c2)) as [cx Hcx].
    apply TCast_arrow.
    + match goal with H1 : forall cx, cx `notin` L -> TypCast _ _ A1 A2 _ |- _ =>
        pose proof (TypCast_subst _ _ _ _ _ (H1 cx ltac:(fsetdec)) nil cx _ _ nil _ eq_refl Hc Hdeg) as Ht end.
      simpl in Ht. unfold open_castop_wrt_castop in Ht.
      rewrite substC_intro in Ht by fsetdec. exact Ht.
    + match goal with H1 : forall cx, cx `notin` L -> TypCast _ _ B1 B2 _ |- _ =>
        pose proof (TypCast_subst _ _ _ _ _ (H1 cx ltac:(fsetdec)) nil cx _ _ nil _ eq_refl Hc Hdeg) as Ht end.
      simpl in Ht. unfold open_castop_wrt_castop in Ht.
      rewrite substC_intro in Ht by fsetdec. exact Ht.
Qed.


Require Import Program.Equality.

Require Import Metalib.Metatheory.

Require Export LibTactics.

Require Export subtyping.


Lemma progress_aux : forall G e t, Typing G e t -> G = nil -> (value e) \/ exists e', Reduction e e'.
Proof.
  intros G e t H. induction H; intros HG; subst.
  - left. constructor.
  - inversion H0.
  - left. pose proof (Typing_deg _ _ _ (Typing_abs _ _ _ _ _ H)) as Hd.
    constructor; [destruct Hd; auto|apply degE_lc; auto].
  - right. destruct IHTyping1 as [Hv1|[e1' Hr1]]; auto.
    + destruct IHTyping2 as [Hv2|[e2' Hr2]]; auto.
      * destruct (canon_arrow _ _ _ _ Hv1 H) as [[A [e Heq]]|[c1 [c2 [e Heq]]]]; subst.
        -- inversion Hv1; subst. eexists. apply Red_beta; auto.
        -- inversion Hv1; subst. eexists. apply Red_cast_arr; auto.
      * eexists. apply Red_appr; eauto.
    + eexists. apply Red_appl; eauto. apply degE_lc. eapply Typing_deg; eauto.
  - pose proof (TypCast_deg _ _ _ _ _ H0) as Hdc.
    destruct IHTyping as [Hv|[e' Hr]]; auto.
    + inversion H0; subst; simpl in Hdc.
      * right. eexists. apply Red_castid; auto.
      * left. destruct Hdc. constructor; auto; apply degC_lc; auto.
      * right. destruct (canon_mu _ _ _ Hv H) as [B [v' Heq]]; subst.
        inversion Hv; subst. eexists. apply Red_castelim; auto.
      * left. constructor; auto.
      * right. destruct Hdc. eexists. apply Red_cast_seq; auto; apply degC_lc; auto.
      * match goal with Hin : List.In _ nil |- _ => inversion Hin end.
      * right. eexists. apply Red_castfix; auto. apply degC_lc. simpl. auto.
    + right. eexists. apply Red_cast; eauto. apply degC_lc; auto.
  - auto.
Qed.


Theorem progress: forall e t, Typing nil e t -> (value e) \/ exists e', Reduction e e'.
Proof. intros. eapply progress_aux; eauto. Qed.
