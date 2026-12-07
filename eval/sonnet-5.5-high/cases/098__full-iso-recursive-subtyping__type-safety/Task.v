Require Import syntax_ott.

Require Import Program.Equality.

Require Import Metalib.Metatheory.

Require Export LibTactics.

Require Import Lia.

Require Export equiRec.


Ltac dat :=
  match goal with
  | |- context [if ?t then _ else _] => destruct t
  end.


Lemma eqX : forall (X:atom) (U V:typ), (if X == X then U else V) = U.
Proof. intros. destruct (X == X); [reflexivity|congruence]. Qed.
Ltac dlt :=
  match goal with
  | |- context [lt_eq_lt_dec ?a ?b] => destruct (lt_eq_lt_dec a b) as [[?|?]|?]
  | H : context [lt_eq_lt_dec ?a ?b] |- _ => destruct (lt_eq_lt_dec a b) as [[?|?]|?]
  end.

(** ---------- types: closedness, free variables, substitution ---------- *)

Fixpoint cl_typ (n:nat) (T:typ) : Prop :=
  match T with
  | t_var_b m => m < n
  | t_var_f _ => True
  | t_int => True
  | t_top => True
  | t_arrow A B => cl_typ n A /\ cl_typ n B
  | t_mu A => cl_typ (S n) A
  end.

Fixpoint fv_typ (T:typ) : atoms :=
  match T with
  | t_var_b _ => {}
  | t_var_f X => {{X}}
  | t_int => {}
  | t_top => {}
  | t_arrow A B => fv_typ A \u fv_typ B
  | t_mu A => fv_typ A
  end.

Fixpoint subst_typ (X:atom) (U:typ) (T:typ) : typ :=
  match T with
  | t_var_b m => t_var_b m
  | t_var_f Y => if Y == X then U else t_var_f Y
  | t_int => t_int
  | t_top => t_top
  | t_arrow A B => t_arrow (subst_typ X U A) (subst_typ X U B)
  | t_mu A => t_mu (subst_typ X U A)
  end.

Fixpoint size_typ (T:typ) : nat :=
  match T with
  | t_arrow A B => S (size_typ A + size_typ B)
  | t_mu A => S (size_typ A)
  | _ => 1
  end.

Lemma cl_typ_mono : forall T n m, cl_typ n T -> n <= m -> cl_typ m T.
Proof.
  induction T; simpl; intros; try tauto.
  - lia.
  - destruct H. split; [eapply IHT1 | eapply IHT2]; eauto.
  - eapply IHT; eauto; lia.
Qed.

Lemma cl_typ_open_fwd : forall T n U,
  cl_typ (S n) T -> cl_typ n U -> cl_typ n (open_typ_wrt_typ_rec n U T).
Proof.
  induction T; simpl; intros; try tauto.
  - dlt; simpl in *; try lia; auto.
  - destruct H. split; eauto.
  - apply IHT; auto. eapply cl_typ_mono; eauto.
Qed.

Lemma cl_typ_open_bwd : forall T n x,
  cl_typ n (open_typ_wrt_typ_rec n (t_var_f x) T) -> cl_typ (S n) T.
Proof.
  induction T; simpl; intros; try tauto.
  - dlt; simpl in *; try lia.
  - destruct H. split; eauto.
  - eapply IHT; eauto.
Qed.

Lemma open_typ_cl_id : forall T k U, cl_typ k T -> open_typ_wrt_typ_rec k U T = T.
Proof.
  induction T; simpl; intros; auto.
  - dlt; try lia; auto.
  - destruct H. rewrite IHT1, IHT2; auto.
  - rewrite IHT; auto.
Qed.

Lemma subst_typ_fresh : forall T X U, X \notin fv_typ T -> subst_typ X U T = T.
Proof.
  induction T; simpl; intros; auto.
  - dat; auto. subst. exfalso. apply H. fsetdec.
  - rewrite IHT1, IHT2; auto.
  - rewrite IHT; auto.
Qed.

Lemma subst_typ_open_var : forall T k X U,
  X \notin fv_typ T ->
  subst_typ X U (open_typ_wrt_typ_rec k (t_var_f X) T) = open_typ_wrt_typ_rec k U T.
Proof.
  induction T; simpl; intros; auto.
  - dlt; simpl; auto.
    rewrite eqX; reflexivity.
  - dat; auto. subst. exfalso. apply H. fsetdec.
  - rewrite IHT1, IHT2; auto.
  - rewrite IHT; auto.
Qed.

Lemma subst_typ_open_rec_var : forall T k X Y U,
  X <> Y -> cl_typ 0 U ->
  subst_typ X U (open_typ_wrt_typ_rec k (t_var_f Y) T)
  = open_typ_wrt_typ_rec k (t_var_f Y) (subst_typ X U T).
Proof.
  induction T; simpl; intros; auto.
  - dlt; simpl; auto.
    dat; [congruence | reflexivity].
  - dat; auto.
    symmetry. apply open_typ_cl_id. eapply cl_typ_mono; eauto; lia.
  - rewrite IHT1, IHT2; auto.
  - rewrite IHT; auto.
Qed.

Lemma cl_typ_subst : forall T n X U,
  cl_typ n T -> cl_typ n U -> cl_typ n (subst_typ X U T).
Proof.
  induction T; simpl; intros; auto.
  - dat; simpl; auto.
  - destruct H; split; auto.
  - apply IHT; auto. eapply cl_typ_mono; eauto.
Qed.

Lemma fv_typ_subst : forall T X U,
  fv_typ (subst_typ X U T) [<=] AtomSetImpl.remove X (fv_typ T) \u fv_typ U.
Proof.
  induction T; simpl; intros; try fsetdec.
  - dat; simpl; fsetdec.
  - specialize (IHT1 X U); specialize (IHT2 X U); fsetdec.
  - apply IHT.
Qed.

Lemma fv_typ_open_upper : forall T k U,
  fv_typ (open_typ_wrt_typ_rec k U T) [<=] fv_typ T \u fv_typ U.
Proof.
  induction T; simpl; intros; try fsetdec.
  - dlt; simpl; fsetdec.
  - specialize (IHT1 k U); specialize (IHT2 k U); fsetdec.
  - apply IHT.
Qed.

Lemma fv_typ_open_lower : forall T k U,
  fv_typ T [<=] fv_typ (open_typ_wrt_typ_rec k U T).
Proof.
  induction T; simpl; intros; try fsetdec.
  - specialize (IHT1 k U); specialize (IHT2 k U); fsetdec.
  - apply IHT.
Qed.

Lemma size_typ_open : forall T k x,
  size_typ (open_typ_wrt_typ_rec k (t_var_f x) T) = size_typ T.
Proof.
  induction T; simpl; intros; try reflexivity.
  - dlt; simpl; auto.
  - rewrite IHT1, IHT2; auto.
  - rewrite IHT; auto.
Qed.

Lemma cl_typ_lc_aux : forall m T, size_typ T <= m -> cl_typ 0 T -> lc_typ T.
Proof.
  induction m; intros T Hs Hc.
  - destruct T; simpl in Hs; lia.
  - destruct T; simpl in *; try lia; try constructor.
    + destruct Hc. apply IHm; auto; lia.
    + destruct Hc. apply IHm; auto; lia.
    + intros X. apply IHm.
      * unfold open_typ_wrt_typ. rewrite size_typ_open. lia.
      * unfold open_typ_wrt_typ. apply cl_typ_open_fwd; simpl; auto.
Qed.

Lemma cl_typ_lc : forall T, cl_typ 0 T -> lc_typ T.
Proof. intros. eapply cl_typ_lc_aux; eauto. Qed.

Lemma lc_typ_cl : forall T, lc_typ T -> cl_typ 0 T.
Proof.
  intros T H. induction H; simpl; auto.
  pick fresh X. eapply cl_typ_open_bwd. apply (H0 X).
Qed.

(** ---------- Amber subtyping metatheory ---------- *)

Lemma domA_app : forall E1 E2, domA (E1 ++ E2) [=] domA E1 \u domA E2.
Proof.
  induction E1 as [|[P Q] E1 IH]; simpl; intros; [fsetdec |].
  specialize (IH E2); fsetdec.
Qed.

Lemma In_domA : forall E X Y, In (X,Y) E -> X \in domA E /\ Y \in domA E.
Proof.
  induction E as [|[P Q] E IH]; simpl; intros; [contradiction |].
  destruct H as [H|H].
  - inversion H; subst. split; fsetdec.
  - apply IH in H. destruct H. split; fsetdec.
Qed.

Lemma domA_inv : forall E x, x \in domA E ->
  (exists Y, In (x,Y) E) \/ (exists Y, In (Y,x) E).
Proof.
  induction E as [|[P Q] E IH]; simpl; intros.
  - fsetdec.
  - assert (x = P \/ x = Q \/ x \in domA E) by fsetdec.
    destruct H0 as [H0|[H0|H0]].
    + subst. left. exists Q. auto.
    + subst. right. exists P. auto.
    + destruct (IH _ H0) as [[Y H1]|[Y H1]]; [left | right]; exists Y; auto.
Qed.

Lemma AmberWF_app_r : forall E1 E2, AmberWF (E1 ++ E2) -> AmberWF E2.
Proof.
  induction E1; simpl; intros; auto.
  inversion H; subst. eauto.
Qed.

Lemma AmberWF_app_l : forall E1 E2, AmberWF (E1 ++ E2) -> AmberWF E1.
Proof.
  induction E1 as [|[P Q] E1 IH]; simpl; intros; [constructor |].
  inversion H; subst.
  pose proof (domA_app E1 E2).
  constructor; eauto.
  - intro. apply H4. fsetdec.
  - intro. apply H5. fsetdec.
Qed.

Lemma AmberWF_disj : forall E1 E2, AmberWF (E1 ++ E2) ->
  forall x, x \in domA E1 -> x \notin domA E2.
Proof.
  induction E1 as [|[P Q] E1 IH]; simpl; intros.
  - fsetdec.
  - inversion H; subst. rename H0 into Hxin.
    pose proof (domA_app E1 E2).
    assert (Hx: x = P \/ x = Q \/ x \in domA E1) by fsetdec.
    destruct Hx as [Hx|[Hx|Hx]].
    + subst. fsetdec.
    + subst. fsetdec.
    + eapply IH; eauto.
Qed.

Definition WFcl (AE:acctx) (T:typ) : Prop :=
  AmberWF AE /\ cl_typ 0 T /\ fv_typ T [<=] domA AE.

Lemma AmberWFT_WFcl : forall AE T, AmberWFT AE T -> WFcl AE T.
Proof.
  intros AE T H. induction H; unfold WFcl in *; simpl.
  - repeat split; auto; fsetdec.
  - repeat split; auto; fsetdec.
  - apply In_domA in H0. repeat split; auto; fsetdec.
  - apply In_domA in H0. repeat split; auto; fsetdec.
  - destruct IHAmberWFT1 as [? [? ?]]. destruct IHAmberWFT2 as [? [? ?]].
    repeat split; auto; fsetdec.
  - pick fresh X0 for (L \u fv_typ A).
    pick fresh Y0 for (L \u {{X0}} \u fv_typ A).
    destruct (H0 X0 ltac:(auto) Y0 ltac:(auto)) as [Hw [Hc Hf]].
    inversion Hw; subst.
    repeat split; auto.
    + eapply cl_typ_open_bwd; eauto.
    + pose proof (fv_typ_open_lower A 0 (t_var_f X0)). simpl in *. fsetdec.
Qed.

Lemma WFcl_AmberWFT_aux : forall m AE T, size_typ T <= m -> WFcl AE T -> AmberWFT AE T.
Proof.
  induction m; intros AE T Hs [Hw [Hc Hf]].
  - destruct T; simpl in Hs; lia.
  - destruct T as [n|X0| | |A1 A2|A1]; simpl in *.
    + lia.
    + assert (X0 \in domA AE) by fsetdec.
      destruct (domA_inv _ _ H) as [[Y H1]|[Y H1]].
      * eapply AWFT_varl; eauto.
      * eapply AWFT_varr; eauto.
    + constructor; auto.
    + constructor; auto.
    + destruct Hc. constructor.
      * apply IHm; auto; [lia | repeat split; auto; fsetdec].
      * apply IHm; auto; [lia | repeat split; auto; fsetdec].
    + destruct (atom_fresh empty) as [Y0 _].
      apply (AWFT_rec (domA AE \u fv_typ A1) AE A1 Y0).
      intros X HX Y HY.
      apply IHm.
      * unfold open_typ_wrt_typ. rewrite size_typ_open. lia.
      * repeat split.
        -- constructor; auto.
        -- unfold open_typ_wrt_typ. apply cl_typ_open_fwd; simpl; auto.
        -- pose proof (fv_typ_open_upper A1 0 (t_var_f X)). simpl in *. fsetdec.
Qed.

Lemma WFcl_AmberWFT : forall AE T, WFcl AE T -> AmberWFT AE T.
Proof. intros. eapply WFcl_AmberWFT_aux; eauto. Qed.

Lemma Sub_WFcl : forall AE A B, AmberSubtyping AE A B -> WFcl AE A /\ WFcl AE B.
Proof.
  intros AE A B H. induction H.
  - unfold WFcl; simpl. repeat split; auto; fsetdec.
  - apply AmberWFT_WFcl in H0. split; auto.
    unfold WFcl in *; simpl. repeat split; auto; fsetdec.
  - destruct IHAmberSubtyping1 as [[? [? ?]] [? [? ?]]].
    destruct IHAmberSubtyping2 as [[? [? ?]] [? [? ?]]].
    unfold WFcl; simpl. split; repeat split; auto; fsetdec.
  - apply In_domA in H0. unfold WFcl; simpl.
    split; repeat split; auto; fsetdec.
  - pick fresh Y for (L \u fv_typ A \u fv_typ B \u domA AE).
    pick fresh X for (L \u {{Y}} \u fv_typ A \u fv_typ B \u domA AE).
    destruct (H0 Y ltac:(auto) X ltac:(auto)) as [[Hw [Hc Hf]] [_ [Hc' Hf']]].
    inversion Hw; subst.
    unfold WFcl; simpl.
    pose proof (fv_typ_open_lower A 0 (t_var_f X)).
    pose proof (fv_typ_open_lower B 0 (t_var_f Y)).
    simpl in *.
    split; repeat split; auto.
    + eapply cl_typ_open_bwd; eauto.
    + fsetdec.
    + eapply cl_typ_open_bwd; eauto.
    + fsetdec.
  - apply AmberWFT_WFcl in H0. auto.
Qed.

Lemma WFcl_weaken : forall E E' T,
  WFcl E T -> AmberWF E' -> (forall p, In p E -> In p E') -> WFcl E' T.
Proof.
  intros E E' T [Hw [Hc Hf]] Hw' Hin.
  repeat split; auto.
  intros x Hx. apply Hf in Hx.
  destruct (domA_inv _ _ Hx) as [[Y H1]|[Y H1]]; apply Hin in H1; apply In_domA in H1; tauto.
Qed.

Lemma Sub_weaken : forall E A B, AmberSubtyping E A B ->
  forall E', AmberWF E' -> (forall p, In p E -> In p E') -> AmberSubtyping E' A B.
Proof.
  intros E A B H. induction H; intros E' Hw Hin.
  - constructor; auto.
  - constructor; auto.
    apply WFcl_AmberWFT. eapply WFcl_weaken; eauto using AmberWFT_WFcl.
  - constructor; auto.
  - constructor; auto.
  - apply (ASub_rec (L \u domA E')).
    intros Y HY X HX.
    apply H0; auto.
    + constructor; auto.
    + intros p Hp. destruct Hp as [Hp|Hp]; [left; auto | right; auto].
  - constructor; auto.
    apply WFcl_AmberWFT. eapply WFcl_weaken; eauto using AmberWFT_WFcl.
Qed.

Lemma Sub_weaken_nil : forall E A B, AmberSubtyping nil A B -> AmberWF E -> AmberSubtyping E A B.
Proof. intros. eapply Sub_weaken; eauto. intros p Hp. inversion Hp. Qed.

(** refl on closed types *)
Lemma Sub_refl_closed : forall T, cl_typ 0 T -> fv_typ T [<=] {} -> AmberSubtyping nil T T.
Proof.
  induction T; simpl; intros.
  - lia.
  - exfalso. assert (Hx: t \in {{t}}) by fsetdec. apply H0 in Hx. fsetdec.
  - constructor. constructor.
  - apply ASub_top; constructor. constructor.
  - destruct H. constructor; [apply IHT1 | apply IHT2]; auto; fsetdec.
  - apply ASub_self; [constructor |].
    apply WFcl_AmberWFT. repeat split; simpl; auto. constructor.
Qed.

(** simultaneous substitution *)
Definition sub2 (X Y:atom) (UA UB T:typ) : typ := subst_typ X UA (subst_typ Y UB T).

Section SubSubst.
Variables (X Y:atom) (UA UB:typ).
Hypothesis HXY : X <> Y.
Hypothesis HcA : cl_typ 0 UA.
Hypothesis HcB : cl_typ 0 UB.
Hypothesis HfA : fv_typ UA [<=] {}.
Hypothesis HfB : fv_typ UB [<=] {}.

Lemma sub2_X : sub2 X Y UA UB (t_var_f X) = UA.
Proof.
  unfold sub2; simpl. dat; [congruence |]. simpl. rewrite eqX. reflexivity.
Qed.

Lemma sub2_Y : sub2 X Y UA UB (t_var_f Y) = UB.
Proof.
  unfold sub2; simpl. rewrite eqX. apply subst_typ_fresh. fsetdec.
Qed.

Lemma sub2_other : forall Z, Z <> X -> Z <> Y -> sub2 X Y UA UB (t_var_f Z) = t_var_f Z.
Proof.
  intros. unfold sub2; simpl. dat; [congruence |]. simpl. dat; [congruence | reflexivity].
Qed.

Lemma sub2_open : forall T k W, W <> X -> W <> Y ->
  sub2 X Y UA UB (open_typ_wrt_typ_rec k (t_var_f W) T)
  = open_typ_wrt_typ_rec k (t_var_f W) (sub2 X Y UA UB T).
Proof.
  intros. unfold sub2.
  rewrite subst_typ_open_rec_var; auto.
  rewrite subst_typ_open_rec_var; auto.
Qed.

Lemma sub2_WFcl : forall E1 T, WFcl (E1 ++ [(X,Y)]) T -> WFcl E1 (sub2 X Y UA UB T).
Proof.
  intros E1 T [Hw [Hc Hf]].
  repeat split.
  - eapply AmberWF_app_l; eauto.
  - unfold sub2. apply cl_typ_subst; auto. apply cl_typ_subst; auto.
  - unfold sub2.
    pose proof (fv_typ_subst (subst_typ Y UB T) X UA).
    pose proof (fv_typ_subst T Y UB).
    pose proof (domA_app E1 [(X,Y)]). simpl in *. fsetdec.
Qed.

Lemma sub2_arrow : forall A B, sub2 X Y UA UB (t_arrow A B)
  = t_arrow (sub2 X Y UA UB A) (sub2 X Y UA UB B).
Proof. reflexivity. Qed.

Lemma sub2_mu : forall A, sub2 X Y UA UB (t_mu A) = t_mu (sub2 X Y UA UB A).
Proof. reflexivity. Qed.

Lemma sub2_int : sub2 X Y UA UB t_int = t_int.
Proof. reflexivity. Qed.

Lemma sub2_top : sub2 X Y UA UB t_top = t_top.
Proof. reflexivity. Qed.

Lemma Sub_subst : forall E S T, AmberSubtyping E S T ->
  forall E1, E = E1 ++ [(X,Y)] -> AmberSubtyping nil UA UB ->
  AmberSubtyping E1 (sub2 X Y UA UB S) (sub2 X Y UA UB T).
Proof.
  intros E S T H. induction H; intros E1 Heq HU; subst.
  - rewrite sub2_int. constructor. eapply AmberWF_app_l; eauto.
  - assert (Hw: AmberWF E1) by (eapply AmberWF_app_l; eauto).
    rewrite sub2_top. apply ASub_top; auto.
    apply WFcl_AmberWFT. apply sub2_WFcl. apply AmberWFT_WFcl; auto.
  - rewrite !sub2_arrow. constructor; eauto.
  - assert (Hw: AmberWF E1) by (eapply AmberWF_app_l; eauto).
    pose proof (AmberWF_disj _ _ H) as Hd.
    apply in_app_or in H0. destruct H0 as [H0|[H0|[]]].
    + pose proof (In_domA _ _ _ H0) as [H2 H1].
      apply Hd in H2. apply Hd in H1. simpl in H2, H1.
      rewrite !sub2_other; try (intro; subst; fsetdec).
      constructor; auto.
    + injection H0; intros H2 H3. rewrite <- H2, <- H3. rewrite sub2_X, sub2_Y. apply Sub_weaken_nil; auto.
  - rewrite !sub2_mu.
    apply (ASub_rec (L \u {{X}} \u {{Y}})).
    intros Y' HY' X' HX'.
    unfold open_typ_wrt_typ.
    rewrite <- !sub2_open by (intro; subst; fsetdec).
    eapply H0; auto.
  - assert (Hw: AmberWF E1) by (eapply AmberWF_app_l; eauto).
    rewrite sub2_mu. apply ASub_self; auto.
    apply WFcl_AmberWFT. rewrite <- sub2_mu. apply sub2_WFcl. apply AmberWFT_WFcl; auto.
Qed.
End SubSubst.

Lemma unfold_sub : forall A B, AmberSubtyping nil (t_mu A) (t_mu B) ->
  AmberSubtyping nil (open_typ_wrt_typ A (t_mu A)) (open_typ_wrt_typ B (t_mu B)).
Proof.
  intros A B H.
  pose proof (Sub_WFcl _ _ _ H) as [[_ [HcA HfA]] [_ [HcB HfB]]].
  simpl in *.
  inversion H; subst.
  - pick fresh Y for (L \u fv_typ A \u fv_typ B).
    pick fresh X for (L \u {{Y}} \u fv_typ A \u fv_typ B).
    pose proof (Sub_subst X Y (t_mu A) (t_mu B) ltac:(fsetdec) HcA HcB HfA HfB
      _ _ _ (H3 Y ltac:(auto) X ltac:(auto)) nil eq_refl H) as H2.
    unfold sub2, open_typ_wrt_typ in *.
    rewrite (subst_typ_fresh (open_typ_wrt_typ_rec 0 (t_var_f X) A) Y) in H2.
    2: { pose proof (fv_typ_open_upper A 0 (t_var_f X)). simpl in *. fsetdec. }
    rewrite subst_typ_open_var in H2; [| fsetdec].
    rewrite subst_typ_open_var in H2; [| fsetdec].
    rewrite (subst_typ_fresh (open_typ_wrt_typ_rec 0 (t_mu B) B) X) in H2; auto.
    pose proof (fv_typ_open_upper B 0 (t_mu B)). simpl in *. fsetdec.
  - apply Sub_refl_closed.
    + unfold open_typ_wrt_typ. apply cl_typ_open_fwd; simpl; auto.
    + unfold open_typ_wrt_typ. pose proof (fv_typ_open_upper B 0 (t_mu B)). simpl in *. fsetdec.
Qed.

(** star closure of subtyping *)
Inductive sstar : typ -> typ -> Prop :=
  | ss_refl : forall A, sstar A A
  | ss_step : forall A B C, AmberSubtyping nil A B -> sstar B C -> sstar A C.

Lemma sstar_trans : forall A B C, sstar A B -> sstar B C -> sstar A C.
Proof.
  intros A B C H. induction H; auto.
  intros. eapply ss_step; eauto.
Qed.

Lemma sstar_one : forall A B, AmberSubtyping nil A B -> sstar A B.
Proof. intros. eapply ss_step; eauto. constructor. Qed.

Lemma sstar_top : forall P Q, sstar P Q -> P = t_top -> Q = t_top.
Proof.
  intros P Q H. induction H; intros; auto.
  subst. inversion H; subst. apply IHsstar; auto.
Qed.

Lemma sub_mu_inv : forall B M, AmberSubtyping nil (t_mu B) M ->
  M = t_top \/ exists B1, M = t_mu B1.
Proof.
  intros. inversion H; subst; [left; reflexivity | right; eauto | right; eauto].
Qed.

Lemma sub_arrow_inv : forall A B M, AmberSubtyping nil (t_arrow A B) M ->
  M = t_top \/ exists A1 B1, M = t_arrow A1 B1 /\
    AmberSubtyping nil A1 A /\ AmberSubtyping nil B B1.
Proof.
  intros. inversion H; subst; [left; reflexivity | right; do 2 eexists; repeat split; eauto].
Qed.

Lemma sstar_arrow : forall P Q, sstar P Q -> forall A B C D,
  P = t_arrow A B -> Q = t_arrow C D -> sstar C A /\ sstar B D.
Proof.
  intros P Q H. induction H; intros A0 B0 C0 D0 HP HQ; subst.
  - injection HQ; intros; subst. split; constructor.
  - destruct (sub_arrow_inv _ _ _ H) as [Hm|[A1 [B1 [Hm [H1 H2]]]]]; subst.
    + exfalso. pose proof (sstar_top _ _ H0 eq_refl). discriminate.
    + destruct (IHsstar A1 B1 C0 D0 eq_refl eq_refl) as [Ha Hb].
      split.
      * eapply sstar_trans; eauto. apply sstar_one; auto.
      * eapply ss_step; eauto.
Qed.

Lemma sstar_mu : forall P Q, sstar P Q -> forall A B,
  P = t_mu B -> Q = t_mu A ->
  sstar (open_typ_wrt_typ B P) (open_typ_wrt_typ A Q).
Proof.
  intros P Q H. induction H; intros A0 B0 HP HQ; subst.
  - injection HQ; intros; subst. constructor.
  - destruct (sub_mu_inv _ _ H) as [Hm|[B1 Hm]]; subst.
    + exfalso. pose proof (sstar_top _ _ H0 eq_refl). discriminate.
    + eapply ss_step; [apply unfold_sub; exact H |].
      apply IHsstar; auto.
Qed.

(** ---------- casts: closedness, free variables, substitution ---------- *)

Fixpoint cl_castop (n:nat) (c:castop) : Prop :=
  match c with
  | c_var_b m => m < n
  | c_var_f _ => True
  | c_id => True
  | c_unfold A => cl_typ 0 A
  | c_fold A => cl_typ 0 A
  | c_arrow c1 c2 => cl_castop n c1 /\ cl_castop n c2
  | c_seq c1 c2 => cl_castop n c1 /\ cl_castop n c2
  | c_fixc c => cl_castop (S n) c
  end.

Fixpoint fv_castop (c:castop) : atoms :=
  match c with
  | c_var_b _ => {}
  | c_var_f x => {{x}}
  | c_id => {}
  | c_unfold _ => {}
  | c_fold _ => {}
  | c_arrow c1 c2 => fv_castop c1 \u fv_castop c2
  | c_seq c1 c2 => fv_castop c1 \u fv_castop c2
  | c_fixc c => fv_castop c
  end.

Fixpoint subst_castop (x:atom) (u:castop) (c:castop) : castop :=
  match c with
  | c_var_b m => c_var_b m
  | c_var_f y => if y == x then u else c_var_f y
  | c_id => c_id
  | c_unfold A => c_unfold A
  | c_fold A => c_fold A
  | c_arrow c1 c2 => c_arrow (subst_castop x u c1) (subst_castop x u c2)
  | c_seq c1 c2 => c_seq (subst_castop x u c1) (subst_castop x u c2)
  | c_fixc c => c_fixc (subst_castop x u c)
  end.

Fixpoint size_castop (c:castop) : nat :=
  match c with
  | c_arrow c1 c2 => S (size_castop c1 + size_castop c2)
  | c_seq c1 c2 => S (size_castop c1 + size_castop c2)
  | c_fixc c => S (size_castop c)
  | _ => 1
  end.

Lemma cl_castop_mono : forall c n m, cl_castop n c -> n <= m -> cl_castop m c.
Proof.
  induction c; simpl; intros; try tauto.
  - lia.
  - destruct H. split; [eapply IHc1 | eapply IHc2]; eauto.
  - destruct H. split; [eapply IHc1 | eapply IHc2]; eauto.
  - eapply IHc; eauto; lia.
Qed.

Lemma cl_castop_open_fwd : forall c n u,
  cl_castop (S n) c -> cl_castop n u -> cl_castop n (open_castop_wrt_castop_rec n u c).
Proof.
  induction c; simpl; intros; try tauto.
  - dlt; simpl; try lia; auto.
  - destruct H. split; eauto.
  - destruct H. split; eauto.
  - apply IHc; auto. eapply cl_castop_mono; eauto.
Qed.

Lemma cl_castop_open_bwd : forall c n x,
  cl_castop n (open_castop_wrt_castop_rec n (c_var_f x) c) -> cl_castop (S n) c.
Proof.
  induction c; simpl; intros; try tauto.
  - dlt; simpl in *; try lia.
  - destruct H. split; eauto.
  - destruct H. split; eauto.
  - eapply IHc; eauto.
Qed.

Lemma open_castop_cl_id : forall c k u, cl_castop k c -> open_castop_wrt_castop_rec k u c = c.
Proof.
  induction c; simpl; intros; auto.
  - dlt; try lia; auto.
  - destruct H. rewrite IHc1, IHc2; auto.
  - destruct H. rewrite IHc1, IHc2; auto.
  - rewrite IHc; auto.
Qed.

Lemma subst_castop_fresh : forall c x u, x \notin fv_castop c -> subst_castop x u c = c.
Proof.
  induction c; simpl; intros; auto.
  - dat; auto. subst. exfalso. apply H. fsetdec.
  - rewrite IHc1, IHc2; auto.
  - rewrite IHc1, IHc2; auto.
  - rewrite IHc; auto.
Qed.

Lemma subst_castop_open_var : forall c k x u,
  x \notin fv_castop c ->
  subst_castop x u (open_castop_wrt_castop_rec k (c_var_f x) c) = open_castop_wrt_castop_rec k u c.
Proof.
  induction c; simpl; intros; auto.
  - dlt; simpl; auto.
    dat; [reflexivity | congruence].
  - dat; auto. subst. exfalso. apply H. fsetdec.
  - rewrite IHc1, IHc2; auto.
  - rewrite IHc1, IHc2; auto.
  - rewrite IHc; auto.
Qed.

Lemma subst_castop_open_rec_var : forall c k x y u,
  x <> y -> cl_castop 0 u ->
  subst_castop x u (open_castop_wrt_castop_rec k (c_var_f y) c)
  = open_castop_wrt_castop_rec k (c_var_f y) (subst_castop x u c).
Proof.
  induction c; simpl; intros; auto.
  - dlt; simpl; auto.
    dat; [congruence | reflexivity].
  - dat; auto.
    symmetry. apply open_castop_cl_id. eapply cl_castop_mono; eauto; lia.
  - rewrite IHc1, IHc2; auto.
  - rewrite IHc1, IHc2; auto.
  - rewrite IHc; auto.
Qed.

Lemma size_castop_open : forall c k x,
  size_castop (open_castop_wrt_castop_rec k (c_var_f x) c) = size_castop c.
Proof.
  induction c; simpl; intros; try reflexivity.
  - dlt; simpl; auto.
  - rewrite IHc1, IHc2; auto.
  - rewrite IHc1, IHc2; auto.
  - rewrite IHc; auto.
Qed.

Lemma cl_castop_lc_aux : forall m c, size_castop c <= m -> cl_castop 0 c -> lc_castop c.
Proof.
  induction m; intros c Hs Hc.
  - destruct c; simpl in Hs; lia.
  - destruct c as [n|x| |A|A|c1 c2|c1 c2|c1]; simpl in *; try lia; try constructor.
    + apply cl_typ_lc; auto.
    + apply cl_typ_lc; auto.
    + destruct Hc. apply IHm; auto; lia.
    + destruct Hc. apply IHm; auto; lia.
    + destruct Hc. apply IHm; auto; lia.
    + destruct Hc. apply IHm; auto; lia.
    + intros X. apply IHm.
      * unfold open_castop_wrt_castop. rewrite size_castop_open. lia.
      * unfold open_castop_wrt_castop. apply cl_castop_open_fwd; simpl; auto.
Qed.

Lemma cl_castop_lc : forall c, cl_castop 0 c -> lc_castop c.
Proof. intros. eapply cl_castop_lc_aux; eauto. Qed.

Lemma rev_cast_open : forall c k x,
  rev_cast (open_castop_wrt_castop_rec k (c_var_f x) c)
  = open_castop_wrt_castop_rec k (c_var_f x) (rev_cast c).
Proof.
  induction c; simpl; intros; auto.
  - dlt; simpl; auto.
  - rewrite IHc1, IHc2; auto.
  - rewrite IHc1, IHc2; auto.
  - rewrite IHc; auto.
Qed.

(** ---------- cast typing ---------- *)

Lemma WFT_cl : forall D T, WFT D T -> cl_typ 0 T.
Proof.
  intros D T H. induction H; simpl; auto.
  - pick fresh X for L. eapply cl_typ_open_bwd. apply (H0 X). auto.
Qed.

Lemma TypCast_cl : forall D E A B c, TypCast D E A B c -> cl_castop 0 c.
Proof.
  intros D E A B c H. induction H; simpl; auto.
  - exact (WFT_cl _ _ H).
  - exact (WFT_cl _ _ H).
  - pick fresh cx for L.
    split; eapply cl_castop_open_bwd; eauto.
Qed.

Definition revE (E:cctx) : cctx := map (fun p : typ * typ => (snd p, fst p)) E.

Lemma uniq_revE : forall E, uniq E -> uniq (revE E).
Proof. intros. unfold revE. apply uniq_map; auto. Qed.

Lemma In_revE : forall cx A B E, In (cx,(A,B)) E -> In (cx,(B,A)) (revE E).
Proof.
  intros. unfold revE, map. apply in_map_iff.
  exists (cx,(A,B)). split; auto.
Qed.

Lemma TypCast_rev : forall D E A B c, TypCast D E A B c ->
  TypCast D (revE E) B A (rev_cast c).
Proof.
  intros D E A B c H. induction H; simpl.
  - constructor; auto using uniq_revE.
  - constructor; auto.
  - constructor; auto using uniq_revE.
  - constructor; auto using uniq_revE.
  - econstructor; eauto.
  - constructor; auto using uniq_revE, In_revE.
  - apply (TCast_fix L).
    + intros cx Hcx. specialize (H0 cx Hcx).
      unfold open_castop_wrt_castop in H0. rewrite rev_cast_open in H0. exact H0.
    + intros cx Hcx. specialize (H2 cx Hcx).
      unfold open_castop_wrt_castop in H2. rewrite rev_cast_open in H2. exact H2.
Qed.

Lemma TypCast_weaken : forall D E A B c, TypCast D E A B c ->
  forall E', uniq E' -> (forall p, In p E -> In p E') -> TypCast D E' A B c.
Proof.
  intros D E A B c H. induction H; intros E' Hu Hin.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - econstructor; eauto.
  - constructor; auto.
  - apply (TCast_fix (L \u dom E')).
    + intros cx Hcx.
      assert (Hu' : uniq ((cx,(t_arrow A1 B1, t_arrow A2 B2))::E')) by (refine (uniq_push _ Hu _); fsetdec).
      apply (H0 cx ltac:(auto) _ Hu').
      intros p Hp. destruct Hp as [Hp|Hp]; [left; auto | right; auto].
    + intros cx Hcx.
      assert (Hu' : uniq ((cx,(t_arrow A1 B1, t_arrow A2 B2))::E')) by (refine (uniq_push _ Hu _); fsetdec).
      apply (H2 cx ltac:(auto) _ Hu').
      intros p Hp. destruct Hp as [Hp|Hp]; [left; auto | right; auto].
Qed.

Lemma TypCast_subst : forall D E A B c, TypCast D E A B c ->
  forall E1 cx X Y u, E = E1 ++ [(cx,(X,Y))] -> TypCast D nil X Y u ->
  TypCast D E1 A B (subst_castop cx u c).
Proof.
  intros D E A B c H. induction H; intros E1 cx0 X0 Y0 u Heq HU; subst; simpl.
  - constructor; auto. eapply uniq_app_1; eauto.
  - constructor; eauto.
  - constructor; auto. eapply uniq_app_1; eauto.
  - constructor; auto. eapply uniq_app_1; eauto.
  - econstructor; eauto.
  - assert (Hu: uniq E1) by (eapply uniq_app_1; eauto).
    apply in_app_or in H2. destruct H2 as [H2|[H2|[]]].
    + assert (cx <> cx0).
      { intro. subst. apply uniq_reorder_1 in H1. inversion H1; subst.
        apply (binds_In) in H2. simpl in *. exact (H7 H2) . }
      dat; [congruence |].
      constructor; auto.
    + injection H2; intros; subst. dat; [|congruence].
      eapply TypCast_weaken; eauto. intros p Hp. inversion Hp.
  - apply (TCast_fix (L \u {{cx0}})).
    + intros cx Hcx.
      pose proof (TypCast_cl _ _ _ _ _ HU) as Hcl.
      specialize (H0 cx ltac:(auto) ((cx,(t_arrow A1 B1, t_arrow A2 B2))::E1) cx0 X0 Y0 u eq_refl HU).
      unfold open_castop_wrt_castop in *.
      rewrite subst_castop_open_rec_var in H0; auto.
    + intros cx Hcx.
      pose proof (TypCast_cl _ _ _ _ _ HU) as Hcl.
      specialize (H2 cx ltac:(auto) ((cx,(t_arrow A1 B1, t_arrow A2 B2))::E1) cx0 X0 Y0 u eq_refl HU).
      unfold open_castop_wrt_castop in *.
      rewrite subst_castop_open_rec_var in H2; auto.
Qed.

(** ---------- terms: closedness, free variables, substitution ---------- *)

Fixpoint cl_exp (n:nat) (e:exp) : Prop :=
  match e with
  | e_var_b m => m < n
  | e_var_f _ => True
  | e_lit _ => True
  | e_abs A e => cl_typ 0 A /\ cl_exp (S n) e
  | e_app e1 e2 => cl_exp n e1 /\ cl_exp n e2
  | e_cast c e => cl_castop 0 c /\ cl_exp n e
  end.

Fixpoint fv_exp (e:exp) : atoms :=
  match e with
  | e_var_b _ => {}
  | e_var_f x => {{x}}
  | e_lit _ => {}
  | e_abs _ e => fv_exp e
  | e_app e1 e2 => fv_exp e1 \u fv_exp e2
  | e_cast _ e => fv_exp e
  end.

Fixpoint subst_exp (x:atom) (u:exp) (e:exp) : exp :=
  match e with
  | e_var_b m => e_var_b m
  | e_var_f y => if y == x then u else e_var_f y
  | e_lit i => e_lit i
  | e_abs A e => e_abs A (subst_exp x u e)
  | e_app e1 e2 => e_app (subst_exp x u e1) (subst_exp x u e2)
  | e_cast c e => e_cast c (subst_exp x u e)
  end.

Fixpoint size_exp (e:exp) : nat :=
  match e with
  | e_abs _ e => S (size_exp e)
  | e_app e1 e2 => S (size_exp e1 + size_exp e2)
  | e_cast _ e => S (size_exp e)
  | _ => 1
  end.

Lemma cl_exp_mono : forall e n m, cl_exp n e -> n <= m -> cl_exp m e.
Proof.
  induction e; simpl; intros; try tauto.
  - lia.
  - destruct H. split; auto. eapply IHe; eauto; lia.
  - destruct H. split; [eapply IHe1 | eapply IHe2]; eauto.
  - destruct H. split; auto. eapply IHe; eauto.
Qed.

Lemma cl_exp_open_fwd : forall e n u,
  cl_exp (S n) e -> cl_exp n u -> cl_exp n (open_exp_wrt_exp_rec n u e).
Proof.
  induction e; simpl; intros; try tauto.
  - dlt; simpl; try lia; auto.
  - destruct H. split; auto. apply IHe; auto. eapply cl_exp_mono; eauto.
  - destruct H. split; eauto.
  - destruct H. split; eauto.
Qed.

Lemma cl_exp_open_bwd : forall e n x,
  cl_exp n (open_exp_wrt_exp_rec n (e_var_f x) e) -> cl_exp (S n) e.
Proof.
  induction e; simpl; intros; try tauto.
  - dlt; simpl in *; try lia.
  - destruct H. split; auto. eapply IHe; eauto.
  - destruct H. split; eauto.
  - destruct H. split; eauto.
Qed.

Lemma open_exp_cl_id : forall e k u, cl_exp k e -> open_exp_wrt_exp_rec k u e = e.
Proof.
  induction e; simpl; intros; auto.
  - dlt; try lia; auto.
  - destruct H. rewrite IHe; auto.
  - destruct H. rewrite IHe1, IHe2; auto.
  - destruct H. rewrite IHe; auto.
Qed.

Lemma subst_exp_fresh : forall e x u, x \notin fv_exp e -> subst_exp x u e = e.
Proof.
  induction e; simpl; intros; auto.
  - dat; auto. subst. exfalso. apply H. fsetdec.
  - rewrite IHe; auto.
  - rewrite IHe1, IHe2; auto.
  - rewrite IHe; auto.
Qed.

Lemma subst_exp_open_var : forall e k x u,
  x \notin fv_exp e ->
  subst_exp x u (open_exp_wrt_exp_rec k (e_var_f x) e) = open_exp_wrt_exp_rec k u e.
Proof.
  induction e; simpl; intros; auto.
  - dlt; simpl; auto.
    dat; [reflexivity | congruence].
  - dat; auto. subst. exfalso. apply H. fsetdec.
  - rewrite IHe; auto.
  - rewrite IHe1, IHe2; auto.
  - rewrite IHe; auto.
Qed.

Lemma subst_exp_open_rec_var : forall e k x y u,
  x <> y -> cl_exp 0 u ->
  subst_exp x u (open_exp_wrt_exp_rec k (e_var_f y) e)
  = open_exp_wrt_exp_rec k (e_var_f y) (subst_exp x u e).
Proof.
  induction e; simpl; intros; auto.
  - dlt; simpl; auto.
    dat; [congruence | reflexivity].
  - dat; auto.
    symmetry. apply open_exp_cl_id. eapply cl_exp_mono; eauto; lia.
  - rewrite IHe; auto.
  - rewrite IHe1, IHe2; auto.
  - rewrite IHe; auto.
Qed.

Lemma size_exp_open : forall e k x,
  size_exp (open_exp_wrt_exp_rec k (e_var_f x) e) = size_exp e.
Proof.
  induction e; simpl; intros; try reflexivity.
  - dlt; simpl; auto.
  - rewrite IHe; auto.
  - rewrite IHe1, IHe2; auto.
  - rewrite IHe; auto.
Qed.

Lemma cl_exp_lc_aux : forall m e, size_exp e <= m -> cl_exp 0 e -> lc_exp e.
Proof.
  induction m; intros e Hs Hc.
  - destruct e; simpl in Hs; lia.
  - destruct e as [n|x|i|A e|e1 e2|c e]; simpl in *; try lia; try constructor.
    + destruct Hc. apply cl_typ_lc; auto.
    + intros x. apply IHm.
      * unfold open_exp_wrt_exp. rewrite size_exp_open. lia.
      * unfold open_exp_wrt_exp. apply cl_exp_open_fwd; simpl; auto. tauto.
    + destruct Hc. apply IHm; auto; lia.
    + destruct Hc. apply IHm; auto; lia.
    + destruct Hc. apply cl_castop_lc; auto.
    + destruct Hc. apply IHm; auto; lia.
Qed.

Lemma cl_exp_lc : forall e, cl_exp 0 e -> lc_exp e.
Proof. intros. eapply cl_exp_lc_aux; eauto. Qed.

(** ---------- typing metatheory ---------- *)

Lemma WFTmE_uniq : forall G, WFTmE G -> uniq G.
Proof.
  intros G H. induction H; [constructor |].
  refine (uniq_push _ IHWFTmE _); auto.
Qed.

Lemma WFTmE_remove : forall E x A F, WFTmE (E ++ [(x,A)] ++ F) -> WFTmE (E ++ F).
Proof.
  induction E as [|[y B] E IH]; simpl; intros.
  - inversion H; subst. auto.
  - inversion H; subst.
    pose proof (dom_app _ E F). pose proof (dom_app _ E ([(x,A)] ++ F)).
    simpl in *.
    apply WFTmE_cons; [eapply IH; eauto | auto | intro; apply H5; fsetdec].
Qed.

Lemma Typing_WFTmE : forall G e T, Typing G e T -> WFTmE G.
Proof.
  intros G e T H. induction H; auto.
  pick fresh x for L. specialize (H0 x ltac:(auto)).
  inversion H0; auto.
Qed.

Lemma Typing_cl : forall G e T, Typing G e T -> cl_exp 0 e.
Proof.
  intros G e T H. induction H; simpl; auto.
  - pick fresh x for L.
    pose proof (H x ltac:(auto)) as Hx.
    pose proof (Typing_WFTmE _ _ _ Hx) as Hw. inversion Hw; subst.
    split; [eapply WFT_cl; eauto |].
    eapply cl_exp_open_bwd. apply (H0 x). auto.
  - split; auto. eapply TypCast_cl; eauto.
Qed.

Lemma Typing_weaken : forall G e T, Typing G e T ->
  forall G', WFTmE G' -> (forall x A, binds x A G -> binds x A G') -> Typing G' e T.
Proof.
  intros G e T H. induction H; intros G' Hw Hb.
  - constructor; auto.
  - constructor; auto.
  - apply (Typing_abs (L \u dom G')).
    intros x Hx.
    pose proof (H x ltac:(auto)) as Hx'.
    pose proof (Typing_WFTmE _ _ _ Hx') as Hw'. inversion Hw'; subst.
    apply H0; auto.
    + constructor; auto.
    + intros y B Hy. apply binds_cons_1 in Hy. destruct Hy as [[? ?]|Hy].
      * subst. apply binds_cons_2; auto.
      * apply binds_cons. auto.
  - econstructor; eauto.
  - econstructor; eauto.
  - econstructor; eauto.
Qed.

Lemma Typing_subst : forall G e T, Typing G e T ->
  forall E x A F u, G = E ++ [(x,A)] ++ F -> Typing F u A ->
  Typing (E ++ F) (subst_exp x u e) T.
Proof.
  intros G e T H. induction H; intros E x0 A0 F u Heq Hu; subst; simpl.
  - constructor. eapply WFTmE_remove; eauto.
  - assert (Hw: WFTmE (E ++ F)) by (eapply WFTmE_remove; eauto).
    dat.
    + subst. assert (A = A0).
      { eapply binds_mid_eq; eauto. apply WFTmE_uniq; auto. }
      subst. eapply Typing_weaken; [exact Hu | exact Hw |].
      intros y B Hy. apply in_or_app. right. auto.
    + constructor; auto. eapply binds_remove_mid; eauto.
  - apply (Typing_abs (L \u {{x0}})).
    intros x Hx.
    pose proof (Typing_cl _ _ _ Hu) as Hcl.
    specialize (H0 x ltac:(auto) ((x,A1)::E) x0 A0 F u eq_refl Hu).
    unfold open_exp_wrt_exp in *.
    rewrite subst_exp_open_rec_var in H0; auto.
  - econstructor; eauto.
  - econstructor; eauto.
  - econstructor; eauto.
Qed.

Lemma Typing_sstar : forall G e A, Typing G e A -> forall B, sstar A B -> Typing G e B.
Proof.
  intros G e A H B Hs. induction Hs; auto.
  apply IHHs. eapply Typing_sub; eauto.
Qed.

Lemma inv_app : forall G e T, Typing G e T -> forall e1 e2, e = e_app e1 e2 ->
  exists A1 A2, Typing G e1 (t_arrow A1 A2) /\ Typing G e2 A1 /\ sstar A2 T.
Proof.
  intros G e T H. induction H; intros e1' e2' Heq; try discriminate.
  - injection Heq; intros; subst. do 2 eexists. repeat split; eauto. constructor.
  - destruct (IHTyping e1' e2' Heq) as [A1 [A2 [H1 [H2 H3]]]].
    exists A1, A2. repeat split; auto.
    eapply sstar_trans; eauto. apply sstar_one; auto.
Qed.

Lemma inv_abs : forall G e T, Typing G e T -> forall A0 e0, e = e_abs A0 e0 ->
  exists A2 L, sstar (t_arrow A0 A2) T /\
    forall x, x \notin L -> Typing ((x,A0)::G) (open_exp_wrt_exp e0 (e_var_f x)) A2.
Proof.
  intros G e T H. induction H; intros A0 e0 Heq; try discriminate.
  - injection Heq; intros; subst. do 2 eexists. split; eauto. constructor.
  - destruct (IHTyping A0 e0 Heq) as [A2 [L [H1 H2]]].
    exists A2, L. split; auto.
    eapply sstar_trans; eauto. apply sstar_one; auto.
Qed.

Lemma inv_cast : forall G e T, Typing G e T -> forall c e0, e = e_cast c e0 ->
  exists A B, Typing G e0 A /\ TypCast nil nil A B c /\ sstar B T.
Proof.
  intros G e T H. induction H; intros c0 e0 Heq; try discriminate.
  - injection Heq; intros; subst. do 2 eexists. repeat split; eauto. constructor.
  - destruct (IHTyping c0 e0 Heq) as [A1 [B1 [H1 [H2 H3]]]].
    exists A1, B1. repeat split; auto.
    eapply sstar_trans; eauto. apply sstar_one; auto.
Qed.

Lemma canon_arrow : forall G v T, Typing G v T -> G = nil -> value v ->
  forall A B, T = t_arrow A B ->
  (exists A' e, v = e_abs A' e) \/ (exists c1 c2 e', v = e_cast (c_arrow c1 c2) e').
Proof.
  intros G v T H. induction H; intros HG Hv A0 B0 HT; subst.
  - discriminate.
  - exfalso. simpl in H0. contradiction.
  - left. eauto.
  - inversion Hv.
  - inversion Hv; subst.
    + inversion H0.
    + right. eauto.
  - inversion H0; subst. eapply IHTyping; eauto.
Qed.

Lemma canon_mu : forall G v T, Typing G v T -> G = nil -> value v ->
  forall A, T = t_mu A ->
  exists B v', v = e_cast (c_fold B) v'.
Proof.
  intros G v T H. induction H; intros HG Hv A0 HT; subst.
  - discriminate.
  - exfalso. simpl in H0. contradiction.
  - discriminate.
  - inversion Hv.
  - inversion Hv; subst.
    + eauto.
    + inversion H0.
  - inversion H0; subst; eapply IHTyping; eauto.
Qed.

Lemma progress_aux : forall G e t, Typing G e t -> G = nil ->
  (value e) \/ exists e', Reduction e e'.
Proof.
  intros G e t H. induction H; intros HG; subst.
  - left. constructor.
  - exfalso. simpl in H0. contradiction.
  - left. pose proof (Typing_cl _ _ _ (Typing_abs L nil A1 e A2 H)) as Hc.
    simpl in Hc. destruct Hc as [Hc1 Hc2].
    constructor; [apply cl_typ_lc; auto | apply cl_exp_lc; simpl; auto].
  - right.
    assert (Hlc2: lc_exp e2) by (apply cl_exp_lc; eapply Typing_cl; eauto).
    destruct (IHTyping1 eq_refl) as [Hv1|[e1' Hr1]].
    + destruct (IHTyping2 eq_refl) as [Hv2|[e2' Hr2]].
      * destruct (canon_arrow _ _ _ H eq_refl Hv1 _ _ eq_refl) as [[A' [e' ?]]|[c1 [c2 [e' ?]]]]; subst.
        -- pose proof (Typing_cl _ _ _ H) as Hc. simpl in Hc. destruct Hc as [Hc1 Hc2].
           eexists. apply Red_beta; auto.
           ++ apply cl_typ_lc; auto.
           ++ apply cl_exp_lc; simpl; auto.
        -- inversion Hv1; subst.
           eexists. apply Red_cast_arr; auto.
      * eexists. apply Red_appr; eauto.
    + eexists. apply Red_appl; eauto.
  - assert (Hlc: lc_castop c) by (apply cl_castop_lc; eapply TypCast_cl; eauto).
    destruct (IHTyping eq_refl) as [Hv|[e' Hr]]; [|right; eexists; apply Red_cast; eauto].
    destruct c as [n|x| |A0|A0|c1 c2|c1 c2|c1].
    + inversion H0.
    + inversion H0; subst. match goal with Hh : In _ nil |- _ => destruct Hh end.
    + right. eexists. apply Red_castid; auto.
    + (* unfold *)
      inversion H0; subst.
      destruct (canon_mu _ _ _ H eq_refl Hv _ eq_refl) as [B0 [v' ?]]; subst.
      inversion Hv; subst. inversion Hlc; subst.
      right. eexists. apply Red_castelim; auto.
    + left. inversion Hlc; subst. constructor; auto.
    + left. inversion Hlc; subst. inversion H0; subst. constructor; auto.
    + right. inversion Hlc; subst. eexists. apply Red_cast_seq; auto.
    + right. eexists. apply Red_castfix; auto.
  - eauto.
Qed.

Lemma TypCast_arrow_inv : forall D E A B c1 c2, TypCast D E A B (c_arrow c1 c2) ->
  exists A1 B1 A2 B2, A = t_arrow A1 B1 /\ B = t_arrow A2 B2 /\
    TypCast D E A1 A2 c1 /\ TypCast D E B1 B2 c2.
Proof. intros. inversion H; subst. do 4 eexists. repeat split; eauto. Qed.

Lemma TypCast_seq_inv : forall D E A B c1 c2, TypCast D E A B (c_seq c1 c2) ->
  exists M, TypCast D E A M c1 /\ TypCast D E M B c2.
Proof. intros. inversion H; subst. eauto. Qed.

Lemma TypCast_unfold_inv : forall D E A B C, TypCast D E A B (c_unfold C) ->
  exists Au, C = t_mu Au /\ A = t_mu Au /\ B = open_typ_wrt_typ Au (t_mu Au).
Proof. intros. inversion H; subst. eauto. Qed.

Lemma TypCast_fold_inv : forall D E A B C, TypCast D E A B (c_fold C) ->
  exists Bb, C = t_mu Bb /\ B = t_mu Bb /\ A = open_typ_wrt_typ Bb (t_mu Bb).
Proof. intros. inversion H; subst. eauto. Qed.

Lemma TypCast_id_inv : forall D E A B, TypCast D E A B c_id -> A = B.
Proof. intros. inversion H; subst. auto. Qed.

Lemma TypCast_fix_inv : forall D E A B c, TypCast D E A B (c_fixc c) ->
  exists c1 c2 A1 B1 A2 B2 L, c = c_arrow c1 c2 /\ A = t_arrow A1 B1 /\ B = t_arrow A2 B2 /\
    (forall cx, cx \notin L -> TypCast D ((cx, (t_arrow A1 B1, t_arrow A2 B2))::E) A1 A2
        (open_castop_wrt_castop c1 (c_var_f cx))) /\
    (forall cx, cx \notin L -> TypCast D ((cx, (t_arrow A1 B1, t_arrow A2 B2))::E) B1 B2
        (open_castop_wrt_castop c2 (c_var_f cx))).
Proof. intros. inversion H; subst. do 7 eexists. repeat split; eauto. Qed.

Lemma preservation_aux : forall e e', Reduction e e' -> forall T, Typing nil e T -> Typing nil e' T.
Proof.
  intros e e' Hr. induction Hr; intros T HT.
  - (* beta *)
    destruct (inv_app _ _ _ HT _ _ eq_refl) as [A1 [A2 [K1 [K2 K3]]]].
    destruct (inv_abs _ _ _ K1 _ _ eq_refl) as [A2' [L [K4 K5]]].
    destruct (sstar_arrow _ _ K4 _ _ _ _ eq_refl eq_refl) as [Hs1 Hs2].
    pose proof (Typing_sstar _ _ _ K2 _ Hs1) as K6.
    pick fresh x for (L \u fv_exp e).
    pose proof (Typing_subst _ _ _ (K5 x ltac:(auto)) nil x A nil e' eq_refl K6) as K7.
    simpl in K7. unfold open_exp_wrt_exp in *.
    rewrite subst_exp_open_var in K7; [|auto].
    eapply Typing_sstar; [exact K7 |]. eapply sstar_trans; eauto.
  - destruct (inv_app _ _ _ HT _ _ eq_refl) as [A1 [A2 [K1 [K2 K3]]]].
    eapply Typing_sstar; [| exact K3].
    eapply Typing_app; [apply IHHr; exact K1 | exact K2].
  - destruct (inv_app _ _ _ HT _ _ eq_refl) as [A1 [A2 [K1 [K2 K3]]]].
    eapply Typing_sstar; [| exact K3].
    eapply Typing_app; [exact K1 | apply IHHr; exact K2].
  - (* cast_arr *)
    destruct (inv_app _ _ _ HT _ _ eq_refl) as [Aa [Ab [K1 [K2 K3]]]].
    destruct (inv_cast _ _ _ K1 _ _ eq_refl) as [A [B [K4 [K5 K6]]]].
    destruct (TypCast_arrow_inv _ _ _ _ _ _ K5) as [A1 [B1 [A2 [B2 [? [? [Hc1 Hc2]]]]]]]; subst.
    destruct (sstar_arrow _ _ K6 _ _ _ _ eq_refl eq_refl) as [Hs1 Hs2].
    pose proof (Typing_sstar _ _ _ K2 _ Hs1) as K7.
    eapply Typing_sstar; [| eapply sstar_trans; [exact Hs2 | exact K3]].
    eapply Typing_cast; [| exact Hc2].
    eapply Typing_app; [exact K4 |].
    eapply Typing_cast; [exact K7 |].
    exact (TypCast_rev _ _ _ _ _ Hc1).
  - (* cast_seq *)
    destruct (inv_cast _ _ _ HT _ _ eq_refl) as [A [B [K1 [K2 K3]]]].
    destruct (TypCast_seq_inv _ _ _ _ _ _ K2) as [M [Hm1 Hm2]].
    eapply Typing_sstar; [| exact K3].
    eapply Typing_cast; [| exact Hm2]. eapply Typing_cast; eauto.
  - (* cast *)
    destruct (inv_cast _ _ _ HT _ _ eq_refl) as [A [B [K1 [K2 K3]]]].
    eapply Typing_sstar; [| exact K3].
    eapply Typing_cast; [apply IHHr; exact K1 | exact K2].
  - (* castelim *)
    destruct (inv_cast _ _ _ HT _ _ eq_refl) as [A1 [B1 [K1 [K2 K3]]]].
    destruct (TypCast_unfold_inv _ _ _ _ _ K2) as [Au [? [? ?]]]; subst.
    destruct (inv_cast _ _ _ K1 _ _ eq_refl) as [A0 [B0 [K4 [K5 K6]]]].
    destruct (TypCast_fold_inv _ _ _ _ _ K5) as [Bb [? [? ?]]]; subst.
    pose proof (sstar_mu _ _ K6 _ _ eq_refl eq_refl) as K7.
    eapply Typing_sstar; [| exact K3].
    eapply Typing_sstar; eauto.
  - (* castid *)
    destruct (inv_cast _ _ _ HT _ _ eq_refl) as [A [B [K1 [K2 K3]]]].
    apply TypCast_id_inv in K2; subst.
    eapply Typing_sstar; eauto.
  - (* castfix *)
    destruct (inv_cast _ _ _ HT _ _ eq_refl) as [A [B [K1 [K2 K3]]]].
    destruct (TypCast_fix_inv _ _ _ _ _ K2) as [c1 [c2 [A1 [B1 [A2 [B2 [L [? [? [? [Hc1 Hc2]]]]]]]]]]] ; subst.
    eapply Typing_sstar; [| exact K3].
    eapply Typing_cast; [exact K1 |].
    pick fresh cx for (L \u fv_castop c1 \u fv_castop c2).
    pose proof (TypCast_subst _ _ _ _ _ (Hc1 cx ltac:(auto)) nil cx _ _ _ eq_refl K2) as K4.
    pose proof (TypCast_subst _ _ _ _ _ (Hc2 cx ltac:(auto)) nil cx _ _ _ eq_refl K2) as K5.
    unfold open_castop_wrt_castop in *. simpl.
    rewrite subst_castop_open_var in K4; [|auto].
    rewrite subst_castop_open_var in K5; [|auto].
    constructor; auto.
Qed.


Theorem preservation: forall e T,
  Typing nil e T -> forall e',
  Reduction e e' -> Typing nil e' T.
Proof.
  intros. eapply preservation_aux; eauto.
Qed.

Require Import Program.Equality.

Require Import Metalib.Metatheory.

Require Export LibTactics.

Require Export subtyping.

Theorem progress: forall e t, Typing nil e t -> (value e) \/ exists e', Reduction e e'.
Proof.
  intros. eapply progress_aux; eauto.
Qed.
