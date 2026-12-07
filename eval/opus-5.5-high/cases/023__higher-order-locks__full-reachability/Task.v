From cgraphs.locks.lambdalock Require Import definitions.
From Stdlib Require Import Classical_Prop Eqdep_dec Strings.String.


(** * Forests *)

Definition trav : Type := (nat * nat * bool)%type.

Definition tvalid (R : nat -> nat -> Prop) (t : trav) : Prop :=
  match t with
  | (p, q, true) => R p q
  | (p, q, false) => R q p
  end.

Definition trev (t : trav) : trav :=
  match t with (p, q, d) => (q, p, negb d) end.

Definition tnext (t1 t2 : trav) : Prop :=
  t1.1.2 = t2.1.1 /\ t2 <> trev t1.

Definition forest (R : nat -> nat -> Prop) : Prop :=
  exists m : trav -> nat,
    (forall t1 t2, tvalid R t1 -> tvalid R t2 -> tnext t1 t2 -> m t2 < m t1) /\
    (forall v, exists M, forall w d, tvalid R (v, w, d) -> m (v, w, d) < M).

Lemma forest_walk R (P : trav -> Prop) :
  forest R ->
  (forall t, P t -> tvalid R t) ->
  (forall t, P t -> exists t', P t' /\ tnext t t') ->
  forall t, ~ P t.
Proof.
  intros [m [Hm _]] HPv HPn t.
  remember (m t) as k eqn:Hk.
  revert t Hk. induction k as [k IH] using lt_wf_ind.
  intros t Hk HP. destruct (HPn t HP) as [t' [HP' Hn]].
  eapply (IH (m t')); [|reflexivity|exact HP'].
  subst. apply Hm; auto.
Qed.

Lemma forest_mono (R R' : nat -> nat -> Prop) :
  (forall x y, R' x y -> R x y) -> forest R -> forest R'.
Proof.
  intros HR [m [Hm Hb]]. exists m. split.
  - intros [[p1 q1] d1] [[p2 q2] d2] H1 H2 Hn. apply Hm; auto.
    + destruct d1; simpl in *; auto.
    + destruct d2; simpl in *; auto.
  - intros v. destruct (Hb v) as [M HM]. exists M. intros w d Hv.
    apply HM. destruct d; simpl in *; auto.
Qed.

Lemma forest_no_self R a : forest R -> ~ R a a.
Proof.
  intros [m [Hm _]] Ha.
  specialize (Hm (a,a,true) (a,a,true) Ha Ha). simpl in Hm.
  assert (m (a,a,true) < m (a,a,true)); [|lia].
  apply Hm. split; [done|]. intros Heq. inversion Heq.
Qed.

Lemma forest_no_mutual R a b : forest R -> R a b -> R b a -> False.
Proof.
  intros [m [Hm _]] Hab Hba.
  pose proof (Hm (a,b,true) (b,a,true) Hab Hba) as H1.
  pose proof (Hm (b,a,true) (a,b,true) Hba Hab) as H2.
  simpl in *.
  assert (m (b,a,true) < m (a,b,true)).
  { apply H1. split; [done|]. intros Heq. inversion Heq. }
  assert (m (a,b,true) < m (b,a,true)).
  { apply H2. split; [done|]. intros Heq. inversion Heq. }
  lia.
Qed.

Definition adj (R : nat -> nat -> Prop) a b := R a b \/ R b a.

Lemma adj_tvalid R a b : adj R a b -> exists d, tvalid R (a,b,d).
Proof. intros [H|H]; [exists true|exists false]; done. Qed.

Lemma forest_no_triangle R a b c :
  forest R -> adj R a b -> adj R b c -> adj R c a -> False.
Proof.
  intros HF Hab Hbc Hca.
  assert (a <> b) as Hab'.
  { intros ->. destruct Hab; eapply forest_no_self; eauto. }
  assert (b <> c) as Hbc'.
  { intros ->. destruct Hbc; eapply forest_no_self; eauto. }
  assert (c <> a) as Hca'.
  { intros ->. destruct Hca; eapply forest_no_self; eauto. }
  destruct HF as [m [Hm _]].
  destruct (adj_tvalid _ _ _ Hab) as [d1 H1].
  destruct (adj_tvalid _ _ _ Hbc) as [d2 H2].
  destruct (adj_tvalid _ _ _ Hca) as [d3 H3].
  assert (m (b,c,d2) < m (a,b,d1)).
  { apply Hm; auto. split; [done|]. intros Heq. inversion Heq. done. }
  assert (m (c,a,d3) < m (b,c,d2)).
  { apply Hm; auto. split; [done|]. intros Heq. inversion Heq. done. }
  assert (m (a,b,d1) < m (c,a,d3)).
  { apply Hm; auto. split; [done|]. intros Heq. inversion Heq. done. }
  lia.
Qed.

Lemma tvalid_ext R R' t : (forall x y, R x y <-> R' x y) -> tvalid R t <-> tvalid R' t.
Proof. destruct t as [[p q] []]; simpl; auto. Qed.

Lemma forest_ext R R' : (forall x y, R x y <-> R' x y) -> forest R -> forest R'.
Proof. intros H. apply forest_mono. intros. apply H. done. Qed.

(** Adding a leaf *)
Lemma forest_leaf R a n dd :
  forest R -> a <> n -> (forall z, ~ R n z /\ ~ R z n) ->
  forest (fun x z => R x z \/ (dd = true /\ x = a /\ z = n) \/ (dd = false /\ x = n /\ z = a)).
Proof.
  intros [m [Hm Hb]] Han Hiso.
  destruct (Hb a) as [Ma HMa].
  set (an := (a,n,dd)). set (na := (n,a,negb dd)).
  set (R' := fun x z => R x z \/ (dd = true /\ x = a /\ z = n) \/ (dd = false /\ x = n /\ z = a)).
  assert (Hv : forall t, tvalid R' t <-> tvalid R t \/ t = an \/ t = na).
  { intros [[p q] d]; unfold an, na, R'; destruct d, dd; simpl;
      split; intros; naive_solver. }
  assert (HnR : forall t, tvalid R t -> t.1.1 <> n /\ t.1.2 <> n).
  { intros [[p q] d] Ht; destruct d; simpl in *; split; intros ->;
      naive_solver. }
  exists (fun t => if decide (t = an) then 0 else if decide (t = na) then S Ma else S (m t)).
  split.
  - intros t1 t2 H1 H2 Hn. apply Hv in H1. apply Hv in H2.
    destruct Hn as [Hc Hnr].
    assert (Hna : an <> na) by (unfold an, na; intros Heq; inversion Heq; done).
    destruct H1 as [H1|[ -> | -> ]]; destruct H2 as [H2|[ -> | -> ]].
    + pose proof (HnR _ H1) as [? ?]. pose proof (HnR _ H2) as [? ?].
      rewrite !decide_False.
      * pose proof (Hm t1 t2 H1 H2 (conj Hc Hnr)). lia.
      * intros ->. simpl in *. done.
      * intros ->. simpl in *. done.
      * intros ->. simpl in *. done.
      * intros ->. simpl in *. done.
    + pose proof (HnR _ H1) as [? ?]. rewrite decide_True by done.
      rewrite !decide_False; [lia| |]; intros ->; simpl in *; done.
    + exfalso. pose proof (HnR _ H1) as [? ?]. simpl in *. done.
    + exfalso. pose proof (HnR _ H2) as [? ?]. simpl in *. done.
    + exfalso. simpl in *. done.
    + exfalso. apply Hnr. unfold an, na. simpl. done.
    + destruct t2 as [[p q] d]. simpl in Hc. subst p.
      pose proof (HnR _ H2) as [? ?].
      specialize (HMa q d H2).
      repeat case_decide; subst; simpl in *; try done; try lia; unfold an, na in *; congruence.
    + exfalso. apply Hnr. unfold an, na. simpl. by rewrite negb_involutive.
    + exfalso. simpl in *. done.
  - intros v. destruct (Hb v) as [Mv HMv]. exists (S (Mv + Ma) + 1).
    intros w d Hw. apply Hv in Hw.
    repeat case_decide; try lia.
    destruct Hw as [Hw|[Hw|Hw]]; [|done|done]. specialize (HMv w d Hw). lia.
Qed.
Lemma forest_move1 R a b d y :
  forest R -> tvalid R (a,b,d) -> R a y -> y <> b ->
  forest (fun x z => (R x z /\ ~(x = a /\ z = y)) \/ (x = b /\ z = y)).
Proof.
  intros HF Hab Hay Hyb.
  assert (Hadj : adj R a b) by (destruct d; [left|right]; done).
  assert (a <> b) as Hab'.
  { intros ->. destruct Hadj; eapply forest_no_self; eauto. }
  assert (a <> y) as Hay'.
  { intros ->. eapply forest_no_self; eauto. }
  assert (~ R y a) as Hya. { intros ?. eapply forest_no_mutual; eauto. }
  assert (~ R b y) as Hby.
  { intros ?. eapply (forest_no_triangle R a b y); eauto; [left|right]; done. }
  assert (~ R y b) as Hyb2.
  { intros ?. eapply (forest_no_triangle R a b y); eauto; [right|right]; done. }
  assert (~ tvalid R (a,b,negb d)) as Hab2.
  { destruct d; simpl in *; intros ?; eapply forest_no_mutual; eauto. }
  destruct HF as [m [Hm Hb]].
  set (ab := (a,b,d)). set (ba := (b,a,negb d)).
  set (ay := (a,y,true)). set (ya := (y,a,false)).
  set (by_ := (b,y,true)). set (yb := (y,b,false)).
  set (R' := fun x z => (R x z /\ ~(x = a /\ z = y)) \/ (x = b /\ z = y)).
  assert (Hv : forall t, tvalid R' t <-> (tvalid R t /\ t <> ay /\ t <> ya) \/ t = by_ \/ t = yb).
  { intros [[p q] []]; unfold ay, ya, by_, yb, R'; simpl; split; intros H.
    - destruct H as [[H1 H2]|[-> ->]]; [left|right; left; done].
      split; [done|]. split; [intros Heq; inversion Heq; naive_solver|intros Heq; inversion Heq].
    - destruct H as [[H1 [H2 H3]]|[Heq|Heq]].
      + left. split; [done|]. intros [-> ->]. done.
      + inversion Heq; subst. right. done.
      + inversion Heq.
    - destruct H as [[H1 H2]|[-> ->]]; [left|right; right; done].
      split; [done|]. split; [intros Heq; inversion Heq|intros Heq; inversion Heq; naive_solver].
    - destruct H as [[H1 [H2 H3]]|[Heq|Heq]].
      + left. split; [done|]. intros [-> ->]. done.
      + inversion Heq.
      + inversion Heq; subst. right. done. }
  assert (Hvay : tvalid R ay) by done.
  assert (Hvya : tvalid R ya) by done.
  assert (Hvba : tvalid R ba) by (unfold ba; destruct d; done).
  assert (Hnba : ba <> ab) by (unfold ab, ba; intros Heq; inversion Heq; done).
  (* old facts *)
  assert (FA : forall t, tvalid R t -> t.1.2 = a -> t <> ba -> t <> ya -> m ab < m t /\ m ay < m t).
  { intros [[p q] e] Ht Hq Hn1 Hn2; simpl in Hq; subst q. split; apply Hm; auto.
    - split; [done|]. intros Heq. apply Hn1. unfold ab, ba in *. inversion Heq. subst.
      by rewrite negb_involutive.
    - split; [done|]. intros Heq. apply Hn2. unfold ay, ya in *. inversion Heq; subst; (try destruct e); simpl in *; congruence. }
  assert (FB : forall t, tvalid R t -> t.1.2 = b -> t <> ab -> m ba < m t).
  { intros [[p q] e] Ht Hq Hn1; simpl in Hq; subst q. apply Hm; auto.
    split; [done|]. intros Heq. apply Hn1. unfold ab, ba in *. inversion Heq. subst.
    destruct d, e; simpl in *; done. }
  assert (FC : forall t, tvalid R t -> t.1.1 = b -> t <> ba -> m t < m ab).
  { intros [[p q] e] Ht Hq Hn1; simpl in Hq; subst p. apply Hm; auto.
    split; [done|]. intros Heq. apply Hn1. unfold ab, ba in *. inversion Heq. subst. done. }
  assert (FD : forall t, tvalid R t -> t.1.1 = a -> t <> ab -> t <> ay -> m t < m ba /\ m t < m ya).
  { intros [[p q] e] Ht Hq Hn1 Hn2; simpl in Hq; subst p. split; apply Hm; auto.
    - split; [done|]. intros Heq. apply Hn1. unfold ab, ba in *. inversion Heq. subst.
      by rewrite negb_involutive.
    - split; [done|]. intros Heq. apply Hn2. unfold ay, ya in *. inversion Heq; subst; (try destruct e); simpl in *; congruence. }
  assert (FE : forall t, tvalid R t -> t.1.1 = y -> t <> ya -> m t < m ay).
  { intros [[p q] e] Ht Hq Hn1; simpl in Hq; subst p. apply Hm; auto.
    split; [done|]. intros Heq. apply Hn1. unfold ay, ya in *. inversion Heq; subst; (try destruct e); simpl in *; congruence. }
  assert (FF : forall t, tvalid R t -> t.1.2 = y -> t <> ay -> m ya < m t).
  { intros [[p q] e] Ht Hq Hn1; simpl in Hq; subst q. apply Hm; auto.
    split; [done|]. intros Heq. apply Hn1. unfold ay, ya in *. inversion Heq. subst.
    destruct e; done. }
  assert (G1 : m ab < m ya).
  { apply Hm; auto. split; [done|]. unfold ab, ya. simpl. intros Heq; inversion Heq; done. }
  assert (G2 : m ay < m ba).
  { apply Hm; auto. split; [done|]. unfold ab, ba, ay. simpl. intros Heq; inversion Heq; done. }
  set (m' := fun t => if decide (t = ab) then 2 * max (m ab) (m ay) + 1
                 else if decide (t = ba) then 2 * min (m ba) (m ya) - 1
                 else if decide (t = by_) then 2 * m ay
                 else if decide (t = yb) then 2 * m ya
                 else 2 * m t).
  assert (Hab_ne : forall t, tvalid R t -> t <> by_ /\ t <> yb).
  { intros t Ht. split; intros ->; done. }
  assert (M1 : m' ab = 2 * max (m ab) (m ay) + 1).
  { unfold m'. by rewrite decide_True. }
  assert (M2 : m' ba = 2 * min (m ba) (m ya) - 1).
  { unfold m'. rewrite decide_False by done. by rewrite decide_True. }
  assert (M3 : m' by_ = 2 * m ay).
  { unfold m'. rewrite decide_False by (unfold by_, ab; intros Heq; inversion Heq; done).
    rewrite decide_False by (unfold by_, ba; intros Heq; inversion Heq; done).
    by rewrite decide_True. }
  assert (M4 : m' yb = 2 * m ya).
  { unfold m'. rewrite decide_False by (unfold yb, ab; intros Heq; inversion Heq; done).
    rewrite decide_False by (unfold yb, ba; intros Heq; inversion Heq; done).
    rewrite decide_False by (unfold yb, by_; intros Heq; inversion Heq; done).
    by rewrite decide_True. }
  assert (M5 : forall t, tvalid R t -> t <> ab -> t <> ba -> m' t = 2 * m t).
  { intros t Ht H1 H2. destruct (Hab_ne t Ht). unfold m'.
    rewrite !decide_False by done. done. }
  exists m'. split.
  - intros t1 t2 H1 H2 [Hc Hn]. apply Hv in H1. apply Hv in H2.
    destruct H1 as [[H1 [H1a H1b]]| [ -> | -> ]];
    destruct H2 as [[H2 [H2a H2b]]| [ -> | -> ]].
    + destruct (decide (t1 = ab)) as [->|Hn1a]; [|destruct (decide (t1 = ba)) as [->|Hn1b]];
      (destruct (decide (t2 = ab)) as [->|Hn2a]; [|destruct (decide (t2 = ba)) as [->|Hn2b]]).
      * exfalso. simpl in Hc. done.
      * exfalso. done.
      * rewrite M1, M5 by done. pose proof (FC t2 H2 (eq_sym Hc) Hn2b). lia.
      * exfalso. apply Hn. simpl. by rewrite negb_involutive.
      * exfalso. simpl in Hc. done.
      * rewrite M2, M5 by done. pose proof (FD t2 H2 (eq_sym Hc) Hn2a H2a). lia.
      * rewrite M1, M5 by done. pose proof (FA t1 H1 Hc Hn1b H1b). lia.
      * rewrite M2, M5 by done. pose proof (FB t1 H1 Hc Hn1a). lia.
      * rewrite !M5 by done. pose proof (Hm t1 t2 H1 H2 (conj Hc Hn)). lia.
    + rewrite M3. destruct (decide (t1 = ab)) as [->|Hn1a]; [rewrite M1; lia|].
      destruct (decide (t1 = ba)) as [->|Hn1b]; [simpl in Hc; done|].
      rewrite M5 by done. pose proof (FB t1 H1 Hc Hn1a). lia.
    + rewrite M4. destruct (decide (t1 = ab)) as [->|Hn1a]; [simpl in Hc; done|].
      destruct (decide (t1 = ba)) as [->|Hn1b]; [simpl in Hc; done|].
      rewrite M5 by done. pose proof (FF t1 H1 Hc H1a). lia.
    + rewrite M3. destruct (decide (t2 = ab)) as [->|Hn2a]; [simpl in Hc; done|].
      destruct (decide (t2 = ba)) as [->|Hn2b]; [simpl in Hc; done|].
      rewrite M5 by done. pose proof (FE t2 H2 (eq_sym Hc) H2b). lia.
    + simpl in Hc; done.
    + exfalso. apply Hn. done.
    + rewrite M4. destruct (decide (t2 = ab)) as [->|Hn2a]; [simpl in Hc; done|].
      destruct (decide (t2 = ba)) as [->|Hn2b]; [rewrite M2; lia|].
      rewrite M5 by done. pose proof (FC t2 H2 (eq_sym Hc) Hn2b). lia.
    + exfalso. apply Hn. done.
    + simpl in Hc; done.
  - intros v. destruct (Hb v) as [Mv HMv].
    exists (2 * (Mv + m ab + m ay + m ba + m ya) + 2).
    intros w e Hw. apply Hv in Hw.
    destruct Hw as [[Hw [Hw1 Hw2]]| [ Hw | Hw ]].
    + destruct (decide ((v,w,e) = ab)) as [Heq|Hn1]; [rewrite Heq, M1; lia|].
      destruct (decide ((v,w,e) = ba)) as [Heq|Hn2]; [rewrite Heq, M2; lia|].
      rewrite M5 by done. specialize (HMv w e Hw). lia.
    + rewrite Hw, M3. lia.
    + rewrite Hw, M4. lia.
Qed.


Lemma forest_move R a b d (X : gset nat) :
  forest R -> tvalid R (a,b,d) -> (forall y, y ∈ X -> R a y) -> b ∉ X ->
  forest (fun x z => (R x z /\ ~(x = a /\ z ∈ X)) \/ (x = b /\ z ∈ X)).
Proof.
  intros HF Hab. assert (a <> b) as Hne.
  { intros ->. destruct d; eapply forest_no_self; eauto. }
  induction X as [|y X Hy IH] using set_ind_L; intros HX Hb.
  - eapply forest_ext; [|exact HF]. intros x z. set_solver.
  - assert (forest (fun x z => (R x z /\ ~(x = a /\ z ∈ X)) \/ (x = b /\ z ∈ X))) as HF'.
    { apply IH; set_solver. }
    pose proof (forest_move1 _ a b d y HF') as HF2.
    eapply forest_ext; [|apply HF2].
    + intros x z. cbn beta. rewrite !elem_of_union, !elem_of_singleton.
      assert (y <> b) by set_solver.
      split.
      * intros [[[[H1 H2]|[-> H2]] H3]|[-> ->]].
        -- left. split; [done|]. intros [-> [Hz|Hz]]; naive_solver.
        -- right. naive_solver.
        -- right. naive_solver.
      * intros [[H1 H2]|[-> [H2|H2]]].
        -- left. split; [|naive_solver]. left. naive_solver.
        -- right. done.
        -- left. split; [|naive_solver]. right. done.
    + destruct d; simpl in *.
      * left. split; [done|]. intros [_ ?]. set_solver.
      * left. split; [done|]. intros [? _]. done.
    + left. split; [apply HX; set_solver|]. intros [_ ?]. done.
    + set_solver.
Qed.


Notation heapT := (gmap nat type).

Inductive rtyped : env -> heapT -> expr -> type -> Prop :=
  | Val_rtyped Γ Σ v t :
    env_unr Γ -> vtyped Σ v t -> rtyped Γ Σ (Val v) t
  | Var_rtyped Γ x t :
    env_var Γ x t -> rtyped Γ ∅ (Var x) t
  | Fun_rtyped Γ Γ' Σ x e t1 t2 l :
    env_bind Γ' x t1 Γ ->
    (l = Unr -> env_unr Γ /\ Σ = ∅) ->
    rtyped Γ' Σ e t2 ->
    rtyped Γ Σ (Fun x e) (FunT l t1 t2)
  | App_rtyped Γ Γ1 Γ2 Σ1 Σ2 e1 e2 t1 t2 l :
    env_split Γ Γ1 Γ2 -> Σ1 ##ₘ Σ2 ->
    rtyped Γ1 Σ1 e1 (FunT l t1 t2) ->
    rtyped Γ2 Σ2 e2 t1 ->
    rtyped Γ (Σ1 ∪ Σ2) (App e1 e2) t2
  | Unit_rtyped Γ :
    env_unr Γ -> rtyped Γ ∅ Unit UnitT
  | Pair_rtyped Γ Γ1 Γ2 Σ1 Σ2 e1 e2 t1 t2 :
    env_split Γ Γ1 Γ2 -> Σ1 ##ₘ Σ2 ->
    rtyped Γ1 Σ1 e1 t1 ->
    rtyped Γ2 Σ2 e2 t2 ->
    rtyped Γ (Σ1 ∪ Σ2) (Pair e1 e2) (PairT t1 t2)
  | LetPair_rtyped Γ Γ1 Γ2 Σ1 Σ2 e1 e2 t1 t2 t :
    env_split Γ Γ1 Γ2 -> Σ1 ##ₘ Σ2 ->
    rtyped Γ1 Σ1 e1 (PairT t1 t2) ->
    rtyped Γ2 Σ2 e2 (FunT Lin t1 (FunT Lin t2 t)) ->
    rtyped Γ (Σ1 ∪ Σ2) (LetPair e1 e2) t
  | Sum_rtyped Γ Σ n (ts : fin n -> type) i e :
    rtyped Γ Σ e (ts i) ->
    rtyped Γ Σ (Sum i e) (SumT n ts)
  | MatchSum_rtyped n Γ Γ1 Γ2 Σ1 Σ2 t (ts : fin n -> type) es e :
    env_split Γ Γ1 Γ2 -> Σ1 ##ₘ Σ2 ->
    (n = 0 -> env_unr Γ2 /\ Σ2 = ∅) ->
    rtyped Γ1 Σ1 e (SumT n ts) ->
    (forall i, rtyped Γ2 Σ2 (es i) (FunT Lin (ts i) t)) ->
    rtyped Γ (Σ1 ∪ Σ2) (MatchSum n e es) t
  | Fork_rtyped Γ Σ e t1 t2 :
    rtyped Γ Σ e (FunT Lin (FunT Lin t2 t1) UnitT) ->
    rtyped Γ Σ (ForkBarrier e) (FunT Lin t1 t2)
  | NewLock_rtyped Γ Σ e t :
    rtyped Γ Σ e t ->
    rtyped Γ Σ (NewLock e) (LockT (Owner,Closed) t)
  | ForkLock_rtyped Γ Γ1 Γ2 Σ1 Σ2 e1 e2 t l1 l2 l3 :
    env_split Γ Γ1 Γ2 -> Σ1 ##ₘ Σ2 ->
    lockcap_split l1 l2 l3 ->
    rtyped Γ1 Σ1 e1 (LockT l1 t) ->
    rtyped Γ2 Σ2 e2 (FunT Lin (LockT l2 t) UnitT) ->
    rtyped Γ (Σ1 ∪ Σ2) (ForkLock e1 e2) (LockT l3 t)
  | Acquire_rtyped Γ Σ e t lo :
    rtyped Γ Σ e (LockT (lo,Closed) t) ->
    rtyped Γ Σ (Acquire e) (PairT (LockT (lo,Opened) t) t)
  | Release_rtyped Γ Γ1 Γ2 Σ1 Σ2 e1 e2 t lo :
    env_split Γ Γ1 Γ2 -> Σ1 ##ₘ Σ2 ->
    rtyped Γ1 Σ1 e1 (LockT (lo,Opened) t) ->
    rtyped Γ2 Σ2 e2 t ->
    rtyped Γ (Σ1 ∪ Σ2) (Release e1 e2) (LockT (lo,Closed) t)
  | Wait_rtyped Γ Σ e t :
    rtyped Γ Σ e (LockT (Owner,Closed) t) ->
    rtyped Γ Σ (Wait e) t
  | Drop_rtyped Γ Σ e t :
    rtyped Γ Σ e (LockT (Client,Closed) t) ->
    rtyped Γ Σ (Drop e) UnitT
with vtyped : heapT -> val -> type -> Prop :=
  | FunV_vtyped Σ x e t1 t2 l :
    (l = Unr -> Σ = ∅) ->
    rtyped {[ x := t1 ]} Σ e t2 ->
    vtyped Σ (FunV x e) (FunT l t1 t2)
  | UnitV_vtyped : vtyped ∅ UnitV UnitT
  | PairV_vtyped Σ1 Σ2 v1 v2 t1 t2 :
    Σ1 ##ₘ Σ2 -> vtyped Σ1 v1 t1 -> vtyped Σ2 v2 t2 ->
    vtyped (Σ1 ∪ Σ2) (PairV v1 v2) (PairT t1 t2)
  | SumV_vtyped Σ n (ts : fin n -> type) (i : fin n) v :
    vtyped Σ v (ts i) -> vtyped Σ (SumV i v) (SumT n ts)
  | BarrierV_vtyped n t1 t2 :
    vtyped {[ n := FunT Lin t1 t2 ]} (BarrierV n) (FunT Lin t1 t2)
  | LockV_vtyped n c t :
    vtyped {[ n := LockT c t ]} (LockV n) (LockT c t).

Scheme rtyped_mut := Minimality for rtyped Sort Prop
with vtyped_mut := Minimality for vtyped Sort Prop.

Combined Scheme typed_mut from rtyped_mut, vtyped_mut.


Ltac fix_existT := repeat match goal with
  | H : existT ?n _ = existT ?n _ |- _ =>
      apply inj_pair2_eq_dec in H; [|exact Nat.eq_dec]; subst
  end.

(** fin_union *)
Lemma elem_of_big_union `{Countable A} (SS : gset (gset A)) x :
  x ∈ big_union SS <-> exists s, s ∈ SS /\ x ∈ s.
Proof.
  unfold big_union. revert x.
  apply (set_fold_ind_L (fun r S0 => forall x, x ∈ r <-> exists s, s ∈ S0 /\ x ∈ s)).
  - intros x. split; [set_solver|]. intros [s [Hs _]]. set_solver.
  - intros s S0 r Hs IH x. rewrite elem_of_union, IH. split.
    + intros [Hx|[s' [Hs' Hx]]]; [exists s; set_solver|exists s'; set_solver].
    + intros [s' [Hs' Hx]]. apply elem_of_union in Hs' as [Hs'|Hs'].
      * apply elem_of_singleton in Hs'. subst. left. done.
      * right. eauto.
Qed.

Lemma elem_of_fin_union `{Countable A} n (f : fin n -> gset A) x :
  x ∈ fin_union n f <-> exists i, x ∈ f i.
Proof.
  unfold fin_union, fin_gset, fin_list. rewrite elem_of_big_union. split.
  - intros [s [Hs Hx]]. apply elem_of_list_to_set in Hs.
    apply elem_of_vlookup in Hs as [i Hi]. rewrite lookup_fun_to_vec in Hi.
    subst. eauto.
  - intros [i Hi]. exists (f i). split; [|done]. apply elem_of_list_to_set.
    apply elem_of_vlookup. exists i. by rewrite lookup_fun_to_vec.
Qed.

(** environments *)
Lemma env_split_empty Γ1 Γ2 : env_split ∅ Γ1 Γ2 -> Γ1 = ∅ /\ Γ2 = ∅.
Proof.
  intros [H _]. symmetry in H. pose proof (map_positive_l _ _ H) as H1. subst.
  split; [done|]. rewrite (left_id_L ∅ (∪)) in H. done.
Qed.

Lemma env_split_empty' : env_split ∅ ∅ ∅.
Proof. split; [symmetry; apply (left_id_L ∅ (∪))|]. intros ??? H. simplify_map_eq. Qed.

Lemma env_unr_empty : env_unr ∅.
Proof. intros ???. simplify_map_eq. Qed.

Lemma env_unr_delete Γ x : env_unr Γ -> env_unr (delete x Γ).
Proof. intros H y t Hy. apply lookup_delete_Some in Hy as [_ Hy]. eauto. Qed.

Lemma env_split_delete Γ Γ1 Γ2 x :
  env_split Γ Γ1 Γ2 -> env_split (delete x Γ) (delete x Γ1) (delete x Γ2).
Proof.
  intros [-> Hd]. unfold env in *. split; [by rewrite delete_union|].
  intros y t1 t2 H1 H2. apply lookup_delete_Some in H1 as [_ H1].
  apply lookup_delete_Some in H2 as [_ H2]. eauto.
Qed.

Lemma env_split_unr_l Γ Γ1 Γ2 : env_split Γ Γ1 Γ2 -> env_unr Γ -> env_unr Γ1.
Proof.
  intros [-> Hd] H y t Hy. apply (H y t). by apply lookup_union_Some_l.
Qed.

Lemma env_split_unr_r Γ Γ1 Γ2 : env_split Γ Γ1 Γ2 -> env_unr Γ -> env_unr Γ2.
Proof.
  intros [-> Hd] H y t Hy. unfold env in *. destruct (Γ1 !! y) as [t'|] eqn:E.
  - destruct (Hd y t' t E Hy) as [-> Hu]. done.
  - apply (H y t). unfold env in *. rewrite lookup_union, E, Hy. done.
Qed.

(** unrestricted values carry no references *)
Lemma unr_lock c t : ~ unr (LockT c t).
Proof. intros H. inversion H. Qed.

Lemma unr_lin t1 t2 : ~ unr (FunT Lin t1 t2).
Proof. intros H. inversion H. Qed.

Lemma vtyped_unr Σ v t : vtyped Σ v t -> unr t -> Σ = ∅.
Proof.
  induction 1; intros Hu; inversion Hu; subst; fix_existT; auto.
  rewrite IHvtyped1, IHvtyped2 by done. apply (left_id_L ∅ (∪)).
Qed.

(** Exactness of reference environments *)
Lemma typed_refs :
  (forall Γ Σ e t, rtyped Γ Σ e t -> dom Σ = expr_refs e) /\
  (forall Σ v t, vtyped Σ v t -> dom Σ = val_refs v).
Proof.
  apply typed_mut; intros; simpl;
    rewrite ?dom_union_L, ?dom_empty_L, ?dom_singleton_L; try congruence.
  (* MatchSum *)
  rewrite H3. f_equal.
  apply set_eq. intros y. rewrite elem_of_fin_union. destruct n as [|n'].
  - destruct H1 as [_ ->]; [done|]. rewrite dom_empty_L. split; [set_solver|].
    intros [i _]. inversion i.
  - split.
    + intros Hx. exists 0%fin. simpl. by rewrite <- (H5 0%fin).
    + intros [i Hi]. simpl in Hi. by rewrite (H5 i).
Qed.
Lemma rtyped_refs Γ Σ e t : rtyped Γ Σ e t -> dom Σ = expr_refs e.
Proof. apply typed_refs. Qed.
Lemma vtyped_refs Σ v t : vtyped Σ v t -> dom Σ = val_refs v.
Proof. apply typed_refs. Qed.

(** Substitution *)
Definition sub_ok (Γ : gmap string type) x v (Σv : heapT) :=
  (exists tx, Γ !! x = Some tx /\ vtyped Σv v tx) \/ (Γ !! x = None /\ Σv = ∅).

Lemma sub_ok_unr Γ x v Σv : env_unr Γ -> sub_ok Γ x v Σv -> Σv = ∅.
Proof.
  intros Hu [[tx [Hx Hv]]|[_ ->]]; [|done]. eapply vtyped_unr; eauto.
Qed.

Lemma sub_ok_split Γ Γ1 Γ2 x v Σv :
  env_split Γ Γ1 Γ2 -> sub_ok Γ x v Σv ->
  exists Σv1 Σv2, Σv = Σv1 ∪ Σv2 /\ Σv1 ##ₘ Σv2 /\ sub_ok Γ1 x v Σv1 /\ sub_ok Γ2 x v Σv2.
Proof.
  intros [-> Hd] Hs. unfold sub_ok, env in *.
  destruct (Γ1 !! x) as [t1|] eqn:E1, (Γ2 !! x) as [t2|] eqn:E2.
  - destruct (Hd x t1 t2 E1 E2) as [<- Hu].
    rewrite (lookup_union_Some_l _ _ _ _ E1) in Hs.
    destruct Hs as [[tx [Htx Hv]]|[? _]]; [|done]. simplify_eq.
    pose proof (vtyped_unr _ _ _ Hv Hu). subst.
    exists ∅, ∅. split; [by rewrite (left_id_L ∅ (∪))|]. split; [apply map_disjoint_empty_l|].
    split; left; eauto.
  - rewrite (lookup_union_Some_l _ _ _ _ E1) in Hs.
    exists Σv, ∅. split; [by rewrite (right_id_L ∅ (∪))|]. split; [apply map_disjoint_empty_r|].
    split; [|by right]. destruct Hs as [[tx [Htx Hv]]|[? _]]; [|done]. simplify_eq. left. eauto.
  - rewrite (lookup_union_r _ _ _ E1), E2 in Hs.
    exists ∅, Σv. split; [by rewrite (left_id_L ∅ (∪))|]. split; [apply map_disjoint_empty_l|].
    split; [by right|]. destruct Hs as [[tx [Htx Hv]]|[? _]]; [|done]. simplify_eq. left. eauto.
  - rewrite (lookup_union_r _ _ _ E1), E2 in Hs.
    destruct Hs as [[tx [Htx Hv]]|[_ ->]]; [done|].
    exists ∅, ∅. split; [by rewrite (left_id_L ∅ (∪))|]. split; [apply map_disjoint_empty_l|].
    split; by right.
Qed.

Lemma union_shuffle (A B C D : heapT) :
  A ##ₘ B -> C ##ₘ D -> A ∪ B ##ₘ C ∪ D ->
  (A ∪ C) ∪ (B ∪ D) = (A ∪ B) ∪ (C ∪ D).
Proof.
  intros H1 H2 H3. apply map_disjoint_union_l in H3 as [H3 H4].
  apply map_disjoint_union_r in H3 as [H3 H5].
  apply map_disjoint_union_r in H4 as [H4 H6].
  rewrite <- !(assoc_L (∪)). f_equal. rewrite !(assoc_L (∪)). f_equal.
  by apply map_union_comm.
Qed.

Lemma disj_shuffle (A B C D : heapT) :
  A ##ₘ B -> C ##ₘ D -> A ∪ B ##ₘ C ∪ D -> A ∪ C ##ₘ B ∪ D.
Proof.
  intros H1 H2 H3. apply map_disjoint_union_l in H3 as [H3 H4].
  apply map_disjoint_union_r in H3 as [H3 H5].
  apply map_disjoint_union_r in H4 as [H4 H6].
  apply map_disjoint_union_l; split; apply map_disjoint_union_r; split; auto.
Qed.

Lemma disj_l (A B C : heapT) : A ∪ B ##ₘ C -> A ##ₘ C.
Proof. intros H. apply map_disjoint_union_l in H. tauto. Qed.
Lemma disj_r (A B C : heapT) : A ∪ B ##ₘ C -> B ##ₘ C.
Proof. intros H. apply map_disjoint_union_l in H. tauto. Qed.

Lemma disj_sub_l (A B C D : heapT) : A ∪ B ##ₘ C ∪ D -> A ##ₘ C.
Proof. intros H. apply map_disjoint_union_l in H as [H _]. apply map_disjoint_union_r in H. tauto. Qed.
Lemma disj_sub_r (A B C D : heapT) : A ∪ B ##ₘ C ∪ D -> B ##ₘ D.
Proof. intros H. apply map_disjoint_union_l in H as [_ H]. apply map_disjoint_union_r in H. tauto. Qed.

Ltac bin_case H Hs :=
  let Σv1 := fresh "Σv1" in let Σv2 := fresh "Σv2" in
  destruct (sub_ok_split _ _ _ _ _ _ H Hs) as (Σv1 & Σv2 & -> & ? & ? & ?);
  rewrite <- union_shuffle by done;
  econstructor; eauto using env_split_delete, disj_shuffle, disj_sub_l, disj_sub_r.

Lemma subst_rtyped Γ Σ e t :
  rtyped Γ Σ e t -> forall x v Σv, sub_ok Γ x v Σv -> Σ ##ₘ Σv ->
  rtyped (delete x Γ) (Σ ∪ Σv) (subst x v e) t.
Proof.
  induction 1; intros x0 v0 Σv Hs Hd; simpl.
  - (* Val *)
    rewrite (sub_ok_unr _ _ _ _ H Hs), (right_id_L ∅ (∪)).
    constructor; [by apply env_unr_delete|done].
  - (* Var *)
    destruct H as [Γ0 [-> Hu]]. unfold env in *. case_decide.
    + subst. destruct Hs as [[tx [Htx Hv]]|[Hn _]]; [|by rewrite lookup_insert_eq in Hn].
      rewrite lookup_insert_eq in Htx. simplify_eq.
      rewrite (left_id_L ∅ (∪)). constructor; [|done].
      rewrite delete_insert_eq. by apply env_unr_delete.
    + assert (Σv = ∅) as ->.
      { destruct Hs as [[tx [Htx Hv]]|[_ ?]]; [|done].
        rewrite lookup_insert_ne in Htx by done. eapply vtyped_unr; eauto. }
      rewrite (left_id_L ∅ (∪)). constructor. exists (delete x0 Γ0).
      split; [unfold env; by rewrite delete_insert_ne|]. by apply env_unr_delete.
  - (* Fun *)
    destruct H as [-> Hb]. unfold env in *. case_decide.
    + subst. assert (Σv = ∅) as ->.
      { destruct Hs as [[tx [Htx Hv]]|[_ ?]]; [|done]. eapply vtyped_unr; eauto. }
      rewrite (right_id_L ∅ (∪)). econstructor; [|..|done].
      * split; [unfold env; by rewrite insert_delete_eq|]. intros t'. unfold env. by rewrite lookup_delete_eq.
      * intros Hl. destruct (H0 Hl). split; [by apply env_unr_delete|done].
    + apply (Fun_rtyped _ (<[x:=t1]> (delete x0 Γ))).
      * split; [done|].
        intros t' Ht'. apply lookup_delete_Some in Ht' as [_ Ht']. eauto.
      * intros Hl. destruct (H0 Hl) as [Hu ->]. rewrite (sub_ok_unr _ _ _ _ Hu Hs).
        split; [by apply env_unr_delete|by rewrite (left_id_L ∅ (∪))].
      * rewrite <- delete_insert_ne by done. apply IHrtyped; [|done].
        destruct Hs as [[tx [Htx Hv]]|[Hn ->]].
        -- left. exists tx. by rewrite lookup_insert_ne.
        -- right. by rewrite lookup_insert_ne.
  - (* App *) bin_case H Hs.
  - (* Unit *)
    rewrite (sub_ok_unr _ _ _ _ H Hs), (right_id_L ∅ (∪)).
    constructor. by apply env_unr_delete.
  - bin_case H Hs.
  - bin_case H Hs.
  - econstructor. eauto.
  - (* MatchSum *)
    destruct (sub_ok_split _ _ _ _ _ _ H Hs) as (Σv1 & Σv2 & -> & ? & ? & ?).
    rewrite <- union_shuffle by done.
    econstructor; eauto using env_split_delete, disj_shuffle, disj_sub_l, disj_sub_r.
    intros Hn. destruct (H1 Hn) as [Hu ->]. rewrite (sub_ok_unr _ _ _ _ Hu H7).
    split; [by apply env_unr_delete|by rewrite (left_id_L ∅ (∪))].
  - econstructor. eauto.
  - econstructor. eauto.
  - bin_case H Hs.
  - econstructor. eauto.
  - bin_case H Hs.
  - econstructor. eauto.
  - econstructor. eauto.
Qed.

(** Canonical forms *)
Lemma cf_fun Σ v l t1 t2 : vtyped Σ v (FunT l t1 t2) ->
  (exists x e, v = FunV x e) \/ (exists n, v = BarrierV n /\ l = Lin /\ Σ = {[n := FunT Lin t1 t2]}).
Proof. intros H. inversion H; subst; eauto 10. Qed.
Lemma cf_unit Σ v : vtyped Σ v UnitT -> v = UnitV /\ Σ = ∅.
Proof. intros H. inversion H; subst; eauto. Qed.
Lemma cf_pair Σ v t1 t2 : vtyped Σ v (PairT t1 t2) -> exists v1 v2, v = PairV v1 v2.
Proof. intros H. inversion H; subst; eauto. Qed.
Lemma cf_sum Σ v n ts : vtyped Σ v (SumT n ts) -> exists (i : fin n) w, v = SumV i w.
Proof. intros H. inversion H; subst. eauto. Qed.
Lemma cf_lock Σ v c t : vtyped Σ v (LockT c t) -> exists n, v = LockV n /\ Σ = {[n := LockT c t]}.
Proof. intros H. inversion H; subst; eauto. Qed.

Lemma rtyped_val Γ Σ v t : rtyped Γ Σ (Val v) t -> vtyped Σ v t.
Proof. intros H. inversion H. done. Qed.

(** Evaluation contexts *)
Definition decomp (k : expr -> expr) (Σ : heapT) (e : expr) (t : type) :=
  exists Σ1 Σ2 t', Σ = Σ1 ∪ Σ2 /\ Σ1 ##ₘ Σ2 /\ rtyped ∅ Σ2 e t' /\
    forall e' Σ2', Σ1 ##ₘ Σ2' -> rtyped ∅ Σ2' e' t' -> rtyped ∅ (Σ1 ∪ Σ2') (k e') t.

Ltac inv_split := repeat match goal with
  | H : env_split ∅ _ _ |- _ => apply env_split_empty in H as [? ?]; subst
  end.

Lemma decomp_l Σ1 Σ2 e t' (k : expr -> expr) t :
  Σ1 ##ₘ Σ2 -> rtyped ∅ Σ1 e t' ->
  (forall e' Σ1', Σ1' ##ₘ Σ2 -> rtyped ∅ Σ1' e' t' -> rtyped ∅ (Σ1' ∪ Σ2) (k e') t) ->
  decomp k (Σ1 ∪ Σ2) e t.
Proof.
  intros Hd He Hk. exists Σ2, Σ1, t'. split; [by apply map_union_comm|].
  split; [done|]. split; [done|]. intros e' Σ2' Hd' He'.
  rewrite map_union_comm by done. apply Hk; [done|done].
Qed.

Lemma decomp_r Σ1 Σ2 e t' (k : expr -> expr) t :
  Σ1 ##ₘ Σ2 -> rtyped ∅ Σ2 e t' ->
  (forall e' Σ2', Σ1 ##ₘ Σ2' -> rtyped ∅ Σ2' e' t' -> rtyped ∅ (Σ1 ∪ Σ2') (k e') t) ->
  decomp k (Σ1 ∪ Σ2) e t.
Proof.
  intros Hd He Hk. exists Σ1, Σ2, t'. split; [done|]. split; [done|]. split; [done|]. done.
Qed.

Lemma decomp_u Σ e t' (k : expr -> expr) t :
  rtyped ∅ Σ e t' ->
  (forall e' Σ', rtyped ∅ Σ' e' t' -> rtyped ∅ Σ' (k e') t) ->
  decomp k Σ e t.
Proof.
  intros He Hk. exists ∅, Σ, t'. split; [by rewrite (left_id_L ∅ (∪))|].
  split; [apply map_disjoint_empty_l|]. split; [done|].
  intros e' Σ2' _ He'. rewrite (left_id_L ∅ (∪)). auto.
Qed.

Lemma ctx1_decomp k e Σ t : ctx1 k -> rtyped ∅ Σ (k e) t -> decomp k Σ e t.
Proof.
  intros Hk H. destruct Hk; inversion H; subst; inv_split; fix_existT.
  - eapply decomp_l; eauto. intros. econstructor; eauto using env_split_empty'.
  - eapply decomp_r; eauto. intros. econstructor; eauto using env_split_empty'.
  - eapply decomp_l; eauto. intros. econstructor; eauto using env_split_empty'.
  - eapply decomp_r; eauto. intros. econstructor; eauto using env_split_empty'.
  - eapply decomp_l; eauto. intros. econstructor; eauto using env_split_empty'.
  - eapply decomp_u; eauto. intros. econstructor; eauto using env_split_empty'.
  - eapply decomp_l; eauto. intros. econstructor; eauto using env_split_empty'.
  - eapply decomp_u; eauto. intros. econstructor; eauto using env_split_empty'.
  - eapply decomp_u; eauto. intros. econstructor; eauto using env_split_empty'.
  - eapply decomp_l; eauto. intros. econstructor; eauto using env_split_empty'.
  - eapply decomp_r; eauto. intros. econstructor; eauto using env_split_empty'.
  - eapply decomp_u; eauto. intros. econstructor; eauto using env_split_empty'.
  - eapply decomp_l; eauto. intros. econstructor; eauto using env_split_empty'.
  - eapply decomp_r; eauto. intros. econstructor; eauto using env_split_empty'.
  - eapply decomp_u; eauto. intros. econstructor; eauto using env_split_empty'.
  - eapply decomp_u; eauto. intros. econstructor; eauto using env_split_empty'.
Qed.

Lemma ctx_decomp k e Σ t : ctx k -> rtyped ∅ Σ (k e) t -> decomp k Σ e t.
Proof.
  intros Hk. revert Σ t. induction Hk as [|k1 k2 Hk1 Hk2 IH]; intros Σ t H.
  - exists ∅, Σ, t. split; [by rewrite (left_id_L ∅ (∪))|].
    split; [apply map_disjoint_empty_l|]. split; [done|].
    intros e' Σ2' _ He'. by rewrite (left_id_L ∅ (∪)).
  - destruct (ctx1_decomp k1 (k2 e) Σ t Hk1 H) as (Σa & Σb & tb & -> & Hab & Hb & Hrb).
    destruct (IH _ _ Hb) as (Σc & Σd & td & -> & Hcd & Hd & Hrd).
    exists (Σa ∪ Σc), Σd, td. split; [by rewrite (assoc_L (∪))|].
    apply map_disjoint_union_r in Hab as [Hac Had].
    split; [by apply map_disjoint_union_l|]. split; [done|].
    intros e' Σ2' Hd' He'. apply map_disjoint_union_l in Hd' as [Ha' Hc'].
    rewrite <- (assoc_L (∪)). simpl. apply Hrb.
    + by apply map_disjoint_union_r.
    + by apply Hrd.
Qed.

Lemma ctx_sub k e Σ t : ctx k -> rtyped ∅ Σ (k e) t ->
  exists Σ1 Σ2 t', Σ = Σ1 ∪ Σ2 /\ Σ1 ##ₘ Σ2 /\ rtyped ∅ Σ2 e t'.
Proof. intros Hk H. destruct (ctx_decomp k e Σ t Hk H) as (?&?&?&?&?&?&?). eauto 10. Qed.

(** Subject reduction for pure steps *)
Ltac vals := repeat match goal with H : rtyped _ _ (Val _) _ |- _ => apply rtyped_val in H end.

Lemma inv_sumv Σ n (i : fin n) v ts : vtyped Σ (SumV i v) (SumT n ts) -> vtyped Σ v (ts i).
Proof.
  intros H. remember (SumV i v) as w eqn:Hw. remember (SumT n ts) as T eqn:HT.
  destruct H; try discriminate.
  injection Hw as Hi Hv. injection HT as Hn Hts. subst n0. fix_existT.
  apply fin_to_nat_inj in Hi. subst. done.
Qed.

Lemma pure_step_rtyped e e' Σ t : pure_step e e' -> rtyped ∅ Σ e t -> rtyped ∅ Σ e' t.
Proof.
  intros Hs H. destruct Hs; inversion H; subst; inv_split; fix_existT; vals.
  - (* Fun *)
    match goal with Hb : env_bind _ _ _ ∅ |- _ => destruct Hb as [-> _] end.
    constructor; [apply env_unr_empty|]. constructor; [naive_solver|].
    match goal with He : rtyped _ _ e _ |- _ => unfold env in He; by rewrite insert_empty in He end.
  - (* App *)
    match goal with Hf : vtyped _ (FunV _ _) _ |- _ => inversion Hf; subst end.
    match goal with He : rtyped _ _ e _, Ha : vtyped ?S a _ |- _ =>
      pose proof (subst_rtyped _ _ _ _ He x a S) as Hsub end.
    unfold env in *. rewrite delete_singleton_eq in Hsub. apply Hsub; [|done].
    left. eexists. split; [by rewrite lookup_singleton_eq|done].
  - constructor; [apply env_unr_empty|constructor].
  - constructor; [apply env_unr_empty|]. by constructor.
  - (* LetPair *)
    match goal with Hp : vtyped _ (PairV _ _) _ |- _ => inversion Hp; subst end.
    match goal with Hd : _ ∪ _ ##ₘ _ |- _ => apply map_disjoint_union_l in Hd as [Hd1 Hd2] end.
    rewrite map_union_comm by (apply map_disjoint_union_l; done).
    rewrite (assoc_L (∪)).
    econstructor; [apply env_split_empty'|..].
    + apply map_disjoint_union_l. split; [|done]. by apply map_disjoint_sym.
    + econstructor; [apply env_split_empty'|by apply map_disjoint_sym|done|].
      constructor; [apply env_unr_empty|done].
    + constructor; [apply env_unr_empty|done].
  - constructor; [apply env_unr_empty|]. by constructor.
  - (* MatchSum *)
    match goal with Hp : vtyped _ (SumV _ _) _ |- _ => apply inv_sumv in Hp end.
    rewrite map_union_comm by done.
    econstructor; [apply env_split_empty'|by apply map_disjoint_sym|eauto|].
    constructor; [apply env_unr_empty|done].
Qed.

(** Progress *)
Definition redex e0 :=
  (exists e', pure_step e0 e') \/ (exists v, e0 = ForkBarrier (Val v)) \/
  (exists v, e0 = NewLock (Val v)) \/ (exists j, expr_head_waiting e0 j).

Definition can_progress e := exists k e0, ctx k /\ e = k e0 /\ redex e0.

Lemma prog_ctx1 k1 e : ctx1 k1 -> can_progress e -> can_progress (k1 e).
Proof.
  intros Hk [k [e0 [Hk' [-> Hr]]]]. exists (k1 ∘ k), e0. split; [by constructor|done].
Qed.

Lemma prog_here e0 : redex e0 -> can_progress e0.
Proof. intros H. exists id, e0. split; [constructor|done]. Qed.
Lemma prog_ctx1' k1 e e' : ctx1 k1 -> e' = k1 e -> can_progress e -> can_progress e'.
Proof. intros ? -> ?. by apply prog_ctx1. Qed.

Ltac prog_sub IH C :=
  let v := fresh "v" in
  destruct IH as [[v ->]|?]; [|right; eapply prog_ctx1'; [apply C|reflexivity|done]].


Lemma progress Γ Σ e t : rtyped Γ Σ e t -> Γ = ∅ ->
  (exists v, e = Val v) \/ can_progress e.
Proof.
  induction 1; intros ->; inv_split.
  - left. eauto.
  - exfalso. destruct H as [Γ' [H _]]. unfold env in *.
    eapply (insert_non_empty Γ' x t). done.
  - right. apply prog_here. left. eexists. constructor.
  - prog_sub (IHrtyped1 eq_refl) Ctx_App_l. prog_sub (IHrtyped2 eq_refl) Ctx_App_r.
    right. apply prog_here. vals.
    match goal with Hf : vtyped _ _ (FunT _ _ _) |- _ => apply cf_fun in Hf as [(x&e&->)|(n&->&_)] end.
    + left. eexists. constructor.
    + right. right. right. eexists. constructor.
  - right. apply prog_here. left. eexists. constructor.
  - prog_sub (IHrtyped1 eq_refl) Ctx_Pair_l. prog_sub (IHrtyped2 eq_refl) Ctx_Pair_r.
    right. apply prog_here. left. eexists. constructor.
  - prog_sub (IHrtyped1 eq_refl) Ctx_LetPair.
    right. apply prog_here. vals.
    match goal with Hf : vtyped _ _ (PairT _ _) |- _ => apply cf_pair in Hf as (v1&v2&->) end.
    left. eexists. constructor.
  - prog_sub (IHrtyped eq_refl) Ctx_Sum.
    right. apply prog_here. left. eexists. constructor.
  - prog_sub (IHrtyped eq_refl) Ctx_MatchSum.
    right. apply prog_here. vals.
    match goal with Hf : vtyped _ _ (SumT _ _) |- _ => apply cf_sum in Hf as (i&w&->) end.
    left. eexists. constructor.
  - prog_sub (IHrtyped eq_refl) Ctx_ForkBarrier.
    right. apply prog_here. right. left. eauto.
  - prog_sub (IHrtyped eq_refl) Ctx_NewLock.
    right. apply prog_here. right. right. left. eauto.
  - prog_sub (IHrtyped1 eq_refl) Ctx_ForkLock_l. prog_sub (IHrtyped2 eq_refl) Ctx_ForkLock_r.
    right. apply prog_here. vals.
    match goal with Hf : vtyped _ _ (LockT _ _) |- _ => apply cf_lock in Hf as (n&->&_) end.
    right. right. right. eexists. constructor.
  - prog_sub (IHrtyped eq_refl) Ctx_Acquire.
    right. apply prog_here. vals.
    match goal with Hf : vtyped _ _ (LockT _ _) |- _ => apply cf_lock in Hf as (n&->&_) end.
    right. right. right. eexists. constructor.
  - prog_sub (IHrtyped1 eq_refl) Ctx_Release_l. prog_sub (IHrtyped2 eq_refl) Ctx_Release_r.
    right. apply prog_here. vals.
    match goal with Hf : vtyped _ _ (LockT _ _) |- _ => apply cf_lock in Hf as (n&->&_) end.
    right. right. right. eexists. constructor.
  - prog_sub (IHrtyped eq_refl) Ctx_Wait.
    right. apply prog_here. vals.
    match goal with Hf : vtyped _ _ (LockT _ _) |- _ => apply cf_lock in Hf as (n&->&_) end.
    right. right. right. eexists. constructor.
  - prog_sub (IHrtyped eq_refl) Ctx_Drop.
    right. apply prog_here. vals.
    match goal with Hf : vtyped _ _ (LockT _ _) |- _ => apply cf_lock in Hf as (n&->&_) end.
    right. right. right. eexists. constructor.
Qed.

(** Source typing implies run-time typing *)
Lemma typed_rtyped Γ e t : typed Γ e t -> rtyped Γ ∅ e t.
Proof.
  assert (He : (∅ : heapT) = ∅ ∪ ∅) by (symmetry; apply (left_id_L ∅ (∪))).
  assert (Hd : (∅ : heapT) ##ₘ ∅) by apply map_disjoint_empty_l.
  induction 1; try rewrite He; try (econstructor; eauto; fail).
Qed.


(** * Ghost state *)
Definition RΣ (Σ : nat -> heapT) : nat -> nat -> Prop := fun h x => x ∈ dom (Σ h).

Definition I1 (Σ : nat -> heapT) (lbl : nat -> gmap nat type) (hld : nat -> nat -> nat) :=
  forall h x τ, Σ h !! x = Some τ <-> exists k, lbl x !! k = Some τ /\ hld x k = h.
Definition I2 (lbl : nat -> gmap nat type) (hld : nat -> nat -> nat) :=
  forall x k1 k2, k1 ∈ dom (lbl x) -> k2 ∈ dom (lbl x) -> hld x k1 = hld x k2 -> k1 = k2.
Definition Good Σ lbl hld := I1 Σ lbl hld /\ I2 lbl hld /\ forest (RΣ Σ).

Definition fupd {A} (f : nat -> A) (a : nat) (v : A) : nat -> A :=
  fun x => if decide (x = a) then v else f x.
Lemma fupd_eq {A} (f : nat -> A) a v : fupd f a v a = v.
Proof. unfold fupd. by rewrite decide_True. Qed.
Lemma fupd_ne {A} (f : nat -> A) a v x : x <> a -> fupd f a v x = f x.
Proof. intros. unfold fupd. by rewrite decide_False. Qed.

Lemma good_lookup Σ lbl hld h x τ :
  Good Σ lbl hld -> Σ h !! x = Some τ -> exists k, lbl x !! k = Some τ /\ hld x k = h.
Proof. intros [H1 _] H. by apply H1. Qed.

Lemma good_unique Σ lbl hld h x k τ :
  Good Σ lbl hld -> lbl x !! k = Some τ -> hld x k = h ->
  forall k' τ', lbl x !! k' = Some τ' -> hld x k' = h -> k' = k.
Proof.
  intros [_ [H2 _]] Hk Hh k' τ' Hk' Hh'. apply (H2 x); [by eapply elem_of_dom_2..|congruence].
Qed.

Lemma good_adj_ne Σ lbl hld a b : Good Σ lbl hld -> adj (RΣ Σ) a b -> a <> b.
Proof. intros [_ [_ HF]] Hab ->. destruct Hab; eapply forest_no_self; eauto. Qed.

(** moving references along an edge *)
Lemma op_move Σ lbl hld a b Σr Σv :
  Good Σ lbl hld -> adj (RΣ Σ) a b -> Σ a = Σr ∪ Σv -> Σr ##ₘ Σv -> b ∉ dom Σv ->
  exists Σ' hld', Good Σ' lbl hld' /\ Σ' a = Σr /\ Σ' b = Σ b ∪ Σv /\ Σ b ##ₘ Σv /\
    (forall h, h <> a -> h <> b -> Σ' h = Σ h).
Proof.
  intros HG Hab Ha Hrv Hb.
  pose proof (good_adj_ne _ _ _ _ _ HG Hab) as Hne.
  destruct HG as [H1 [H2 HF]].
  assert (Hav : forall x, x ∈ dom Σv -> Σ a !! x = Σv !! x /\ Σr !! x = None).
  { intros x Hx. apply elem_of_dom in Hx as [τ Hτ]. rewrite Ha.
    split; [rewrite Hτ; by apply lookup_union_Some_r|]. by eapply map_disjoint_Some_r. }
  assert (Hbv : Σ b ##ₘ Σv).
  { apply map_disjoint_spec. intros x τ1 τ2 Hb1 Hv2.
    eapply (forest_no_triangle _ a b x HF).
    - done.
    - left. unfold RΣ. by eapply elem_of_dom_2.
    - right. unfold RΣ. rewrite Ha. apply elem_of_dom. exists τ2.
      by apply lookup_union_Some_r. }
  assert (Hbv' : forall x, x ∈ dom Σv -> Σ b !! x = None).
  { intros x Hx. apply elem_of_dom in Hx as [τ Hτ]. by eapply map_disjoint_Some_r. }
  set (Σ' := fupd (fupd Σ a Σr) b (Σ b ∪ Σv)).
  set (hld' := fun x k => if decide (x ∈ dom Σv /\ hld x k = a) then b else hld x k).
  assert (HΣ'a : Σ' a = Σr) by (unfold Σ'; rewrite fupd_ne, fupd_eq; done).
  assert (HΣ'b : Σ' b = Σ b ∪ Σv) by (unfold Σ'; rewrite fupd_eq; done).
  assert (HΣ'o : forall h, h <> a -> h <> b -> Σ' h = Σ h)
    by (intros; unfold Σ'; rewrite !fupd_ne; done).
  exists Σ', hld'. split; [|done].
  split; [|split].
  - (* I1 *)
    intros h x τ. destruct (decide (x ∈ dom Σv)) as [Hx|Hx].
    + destruct (Hav x Hx) as [Hax Hrx]. pose proof (Hbv' x Hx) as Hbx.
      pose proof Hx as Hx'. apply elem_of_dom in Hx' as [τv Hτv].
      rewrite Hτv in Hax. destruct (proj1 (H1 a x τv) Hax) as [ka [Hka Hha]].
      assert (Huniq : forall k τ', lbl x !! k = Some τ' -> hld x k = a -> k = ka).
      { intros k τ' Hk Hh. apply (H2 x); [by eapply elem_of_dom_2..|congruence]. }
      unfold hld'.
      destruct (decide (h = a)) as [->|Hna]; [|destruct (decide (h = b)) as [->|Hnb]].
      * rewrite HΣ'a, Hrx. split; [done|]. intros [k [Hk Hh]].
        case_decide; [done|]. naive_solver.
      * rewrite HΣ'b. rewrite lookup_union_r by done. rewrite Hτv. split.
        -- intros [= <-]. exists ka. rewrite decide_True by done. done.
        -- intros [k [Hk Hh]]. case_decide as Hc.
           ++ destruct Hc as [_ Hc]. rewrite (Huniq k τ Hk Hc) in Hk. congruence.
           ++ assert (Σ b !! x = Some τ) by (apply H1; eauto). congruence.
      * rewrite HΣ'o by done. rewrite (H1 h x τ). split.
        -- intros [k [Hk Hh]]. exists k. split; [done|]. case_decide; naive_solver.
        -- intros [k [Hk Hh]]. exists k. split; [done|]. case_decide; naive_solver.
    + assert (Hh' : forall k, hld' x k = hld x k).
      { intros k. unfold hld'. case_decide; naive_solver. }
      setoid_rewrite Hh'. rewrite <- (H1 h x τ).
      destruct (decide (h = a)) as [->|Hna]; [|destruct (decide (h = b)) as [->|Hnb]].
      * rewrite HΣ'a, Ha. rewrite lookup_union. apply not_elem_of_dom in Hx. rewrite Hx.
        destruct (Σr !! x); simpl; done.
      * rewrite HΣ'b, lookup_union. apply not_elem_of_dom in Hx. rewrite Hx.
        destruct (Σ b !! x); simpl; done.
      * rewrite HΣ'o by done. done.
  - (* I2 *)
    intros x k1 k2 Hk1 Hk2. unfold hld'.
    assert (Hb2 : forall k, k ∈ dom (lbl x) -> hld x k = b -> x ∈ dom Σv -> False).
    { intros k Hk Hh Hx. apply elem_of_dom in Hk as [τ Hτ].
      assert (Σ b !! x = Some τ) by (apply H1; eauto). rewrite Hbv' in H; done. }
    case_decide as C1; case_decide as C2.
    + intros _. apply (H2 x); [done|done|]. naive_solver.
    + intros Hh. exfalso. eapply (Hb2 k2); [done|done|naive_solver].
    + intros Hh. exfalso. eapply (Hb2 k1); [done|done|naive_solver].
    + apply H2; done.
  - (* forest *)
    destruct (adj_tvalid _ _ _ Hab) as [d Hd].
    pose proof (forest_move (RΣ Σ) a b d (dom Σv) HF Hd) as HF'.
    eapply forest_ext; [|apply HF'].
    + intros x z. unfold RΣ.
      destruct (decide (x = a)) as [->|Hna]; [|destruct (decide (x = b)) as [->|Hnb]].
      * rewrite HΣ'a, Ha, dom_union_L. split.
        -- intros [[Hz Hn]|[? _]]; [|done]. apply elem_of_union in Hz as [Hz|Hz]; [done|].
           exfalso. apply Hn. done.
        -- intros Hz. left. split; [set_solver|]. intros [_ Hz']. 
           apply elem_of_dom in Hz as [τ1 Hτ1]. apply elem_of_dom in Hz' as [τ2 Hτ2].
           exact (proj1 (map_disjoint_spec Σr Σv) Hrv z τ1 τ2 Hτ1 Hτ2).
      * rewrite HΣ'b, dom_union_L. split.
        -- intros [[Hz _]|[_ Hz]]; set_solver.
        -- intros Hz. apply elem_of_union in Hz as [Hz|Hz]; [left|right]; naive_solver.
      * rewrite HΣ'o by done. naive_solver.
    + intros y Hy. unfold RΣ. rewrite Ha, dom_union_L. set_solver.
    + done.
Qed.

Definition iso (Σ : nat -> heapT) v := Σ v = ∅ /\ forall h, Σ h !! v = None.

Lemma op_addtok Σ lbl hld h x τ :
  Good Σ lbl hld -> h <> x -> (iso Σ x \/ iso Σ h) ->
  exists Σ' lbl' hld' k, Good Σ' lbl' hld' /\
    Σ' h = <[x := τ]> (Σ h) /\ Σ h !! x = None /\ (forall h', h' <> h -> Σ' h' = Σ h') /\
    lbl' x = <[k := τ]> (lbl x) /\ lbl x !! k = None /\ (forall x', x' <> x -> lbl' x' = lbl x').
Proof.
  intros [H1 [H2 HF]] Hhx Hiso.
  assert (Hhx' : Σ h !! x = None).
  { destruct Hiso as [[_ Hx]|[Hh _]]; [done|]. rewrite Hh. apply lookup_empty. }
  set (k := fresh (dom (lbl x))).
  assert (Hk : lbl x !! k = None) by (apply not_elem_of_dom, is_fresh).
  set (Σ' := fupd Σ h (<[x := τ]> (Σ h))).
  set (lbl' := fupd lbl x (<[k := τ]> (lbl x))).
  set (hld' := fun x' k' => if decide (x' = x /\ k' = k) then h else hld x' k').
  exists Σ', lbl', hld', k.
  assert (HΣ'o : forall h', h' <> h -> Σ' h' = Σ h') by (intros; unfold Σ'; by rewrite fupd_ne).
  assert (Hl'o : forall x', x' <> x -> lbl' x' = lbl x') by (intros; unfold lbl'; by rewrite fupd_ne).
  split; [|split; [unfold Σ'; by rewrite fupd_eq|split; [done|split; [done|split; [unfold lbl'; by rewrite fupd_eq|done]]]]].
  split; [|split].
  - intros h' x' τ'. destruct (decide (x' = x)) as [->|Hx].
    + unfold lbl'. rewrite fupd_eq. unfold hld'.
      destruct (decide (h' = h)) as [->|Hh].
      * unfold Σ'. rewrite fupd_eq, lookup_insert_eq. split.
        -- intros [= <-]. exists k. rewrite lookup_insert_eq, decide_True by done. done.
        -- intros [k' [Hk' Hh']]. case_decide as C.
           ++ destruct C as [_ ->]. rewrite lookup_insert_eq in Hk'. congruence.
           ++ rewrite lookup_insert_ne in Hk' by naive_solver.
              assert (Σ h !! x = Some τ') by (apply H1; eauto). congruence.
      * rewrite HΣ'o by done. rewrite (H1 h' x τ'). split.
        -- intros [k' [Hk' Hh']]. exists k'. assert (k' <> k) by congruence.
           rewrite lookup_insert_ne by done. rewrite decide_False by naive_solver. done.
        -- intros [k' [Hk' Hh']]. case_decide as C; [naive_solver|].
           exists k'. rewrite lookup_insert_ne in Hk' by naive_solver. done.
    + rewrite Hl'o by done. unfold hld'.
      assert (Σ' h' !! x' = Σ h' !! x') as ->.
      { unfold Σ'. unfold fupd. case_decide; [|done]. subst. by rewrite lookup_insert_ne. }
      rewrite (H1 h' x' τ'). split; intros [k' [Hk' Hh']]; exists k';
        (case_decide; [naive_solver|done]).
  - intros x' k1 k2 Hk1 Hk2. unfold hld'.
    destruct (decide (x' = x)) as [->|Hx].
    + unfold lbl' in Hk1, Hk2. rewrite fupd_eq, dom_insert_L in Hk1, Hk2.
      assert (Hno : forall k', k' ∈ dom (lbl x) -> hld x k' = h -> False).
      { intros k' Hk' Hh'. apply elem_of_dom in Hk' as [τ' Hτ'].
        assert (Σ h !! x = Some τ') by (apply H1; eauto). congruence. }
      apply elem_of_union in Hk1 as [Hk1|Hk1]; apply elem_of_union in Hk2 as [Hk2|Hk2];
        apply elem_of_singleton in Hk1 || idtac; apply elem_of_singleton in Hk2 || idtac;
        subst; try done.
      * rewrite decide_True by done. case_decide as C; [naive_solver|].
        intros Hh. exfalso. eapply Hno; eauto.
      * case_decide as C; [subst; exfalso; apply not_elem_of_dom in Hk; naive_solver|].
        rewrite decide_True by done. intros Hh. exfalso. eapply Hno; eauto.
      * case_decide as C1; [destruct C1; subst; apply not_elem_of_dom in Hk; naive_solver|].
        case_decide as C2; [destruct C2; subst; apply not_elem_of_dom in Hk; naive_solver|].
        apply H2; done.
    + rewrite Hl'o in Hk1, Hk2 by done. rewrite !decide_False by naive_solver.
      apply H2; done.
  - destruct Hiso as [[Hx1 Hx2]|[Hh1 Hh2]].
    + eapply forest_ext; [|apply (forest_leaf (RΣ Σ) h x true HF Hhx)].
      * intros a z. unfold RΣ. unfold Σ', fupd. split.
        -- intros [H|[[_ [-> ->]]|[? _]]]; [|by rewrite decide_True, dom_insert_L by done; set_solver|done].
           case_decide; [subst; rewrite dom_insert_L; set_solver|done].
        -- case_decide; [subst|by left]. rewrite dom_insert_L.
           intros Hz. apply elem_of_union in Hz as [Hz|Hz]; [apply elem_of_singleton in Hz; subst; naive_solver|].
           by left.
      * intros z. unfold RΣ. rewrite Hx1, dom_empty_L. split; [set_solver|].
        intros Hz. apply elem_of_dom in Hz as [? Hz]. rewrite Hx2 in Hz. done.
    + eapply forest_ext; [|apply (forest_leaf (RΣ Σ) x h false HF (not_eq_sym Hhx))].
      * intros a z. unfold RΣ. unfold Σ', fupd. split.
        -- intros [H|[[? _]|[_ [-> ->]]]]; [|done|by rewrite decide_True, dom_insert_L by done; set_solver].
           case_decide; [subst; rewrite dom_insert_L; set_solver|done].
        -- case_decide; [subst|by left]. rewrite dom_insert_L.
           intros Hz. apply elem_of_union in Hz as [Hz|Hz]; [apply elem_of_singleton in Hz; subst; naive_solver|].
           by left.
      * intros z. unfold RΣ. rewrite Hh1, dom_empty_L. split; [set_solver|].
        intros Hz. apply elem_of_dom in Hz as [? Hz]. rewrite Hh2 in Hz. done.
Qed.

Lemma op_deltok Σ lbl hld h x τ :
  Good Σ lbl hld -> Σ h !! x = Some τ ->
  exists Σ' lbl' k, Good Σ' lbl' hld /\
    Σ' h = delete x (Σ h) /\ (forall h', h' <> h -> Σ' h' = Σ h') /\
    lbl x !! k = Some τ /\ hld x k = h /\
    lbl' x = delete k (lbl x) /\ (forall x', x' <> x -> lbl' x' = lbl x').
Proof.
  intros HG Hh. destruct (good_lookup _ _ _ _ _ _ HG Hh) as [k [Hk Hhk]].
  pose proof (good_unique _ _ _ _ _ _ _ HG Hk Hhk) as Hu.
  destruct HG as [H1 [H2 HF]].
  set (Σ' := fupd Σ h (delete x (Σ h))).
  set (lbl' := fupd lbl x (delete k (lbl x))).
  exists Σ', lbl', k.
  assert (HΣ'o : forall h', h' <> h -> Σ' h' = Σ h') by (intros; unfold Σ'; by rewrite fupd_ne).
  assert (Hl'o : forall x', x' <> x -> lbl' x' = lbl x') by (intros; unfold lbl'; by rewrite fupd_ne).
  split; [|split; [unfold Σ'; by rewrite fupd_eq|split; [done|split; [done|split; [done|split; [unfold lbl'; by rewrite fupd_eq|done]]]]]].
  split; [|split].
  - intros h' x' τ'. destruct (decide (x' = x)) as [->|Hx].
    + unfold lbl'. rewrite fupd_eq.
      destruct (decide (h' = h)) as [->|Hh'].
      * unfold Σ'. rewrite fupd_eq, lookup_delete_eq. split; [done|].
        intros [k' [Hk' Hh']]. apply lookup_delete_Some in Hk' as [Hne Hk'].
        exfalso. apply Hne. symmetry. eapply Hu; eauto.
      * rewrite HΣ'o by done. rewrite (H1 h' x τ'). split.
        -- intros [k' [Hk' Hh'']]. exists k'. rewrite lookup_delete_ne; [done|].
           intros ->. congruence.
        -- intros [k' [Hk' Hh'']]. apply lookup_delete_Some in Hk' as [_ Hk']. eauto.
    + rewrite Hl'o by done.
      assert (Σ' h' !! x' = Σ h' !! x') as ->.
      { unfold Σ', fupd. case_decide; [|done]. subst. by rewrite lookup_delete_ne. }
      apply H1.
  - intros x' k1 k2 Hk1 Hk2. destruct (decide (x' = x)) as [->|Hx].
    + unfold lbl' in Hk1, Hk2. rewrite fupd_eq, dom_delete_L in Hk1, Hk2.
      apply H2; set_solver.
    + rewrite Hl'o in Hk1, Hk2 by done. apply H2; done.
  - eapply forest_mono; [|exact HF]. intros a z. unfold RΣ, Σ', fupd.
    case_decide; [subst; rewrite dom_delete_L; set_solver|done].
Qed.

Lemma op_relabel Σ lbl hld h x τ τ' :
  Good Σ lbl hld -> Σ h !! x = Some τ ->
  exists Σ' lbl' k, Good Σ' lbl' hld /\
    Σ' h = <[x := τ']> (Σ h) /\ (forall h', h' <> h -> Σ' h' = Σ h') /\
    lbl x !! k = Some τ /\ hld x k = h /\
    lbl' x = <[k := τ']> (lbl x) /\ (forall x', x' <> x -> lbl' x' = lbl x').
Proof.
  intros HG Hh. destruct (good_lookup _ _ _ _ _ _ HG Hh) as [k [Hk Hhk]].
  pose proof (good_unique _ _ _ _ _ _ _ HG Hk Hhk) as Hu.
  destruct HG as [H1 [H2 HF]].
  set (Σ' := fupd Σ h (<[x := τ']> (Σ h))).
  set (lbl' := fupd lbl x (<[k := τ']> (lbl x))).
  exists Σ', lbl', k.
  assert (HΣ'o : forall h', h' <> h -> Σ' h' = Σ h') by (intros; unfold Σ'; by rewrite fupd_ne).
  assert (Hl'o : forall x', x' <> x -> lbl' x' = lbl x') by (intros; unfold lbl'; by rewrite fupd_ne).
  split; [|split; [unfold Σ'; by rewrite fupd_eq|split; [done|split; [done|split; [done|split; [unfold lbl'; by rewrite fupd_eq|done]]]]]].
  split; [|split].
  - intros h' x' τ''. destruct (decide (x' = x)) as [->|Hx].
    + unfold lbl'. rewrite fupd_eq.
      destruct (decide (h' = h)) as [->|Hh'].
      * unfold Σ'. rewrite fupd_eq, lookup_insert_eq. split.
        -- intros [= <-]. exists k. by rewrite lookup_insert_eq.
        -- intros [k' [Hk' Hh']]. destruct (decide (k' = k)) as [->|Hne].
           ++ rewrite lookup_insert_eq in Hk'. congruence.
           ++ rewrite lookup_insert_ne in Hk' by done. exfalso. apply Hne. eapply Hu; eauto.
      * rewrite HΣ'o by done. rewrite (H1 h' x τ''). split.
        -- intros [k' [Hk' Hh'']]. exists k'. rewrite lookup_insert_ne; [done|].
           intros ->. congruence.
        -- intros [k' [Hk' Hh'']]. destruct (decide (k' = k)) as [->|Hne]; [congruence|].
           rewrite lookup_insert_ne in Hk' by done. eauto.
    + rewrite Hl'o by done.
      assert (Σ' h' !! x' = Σ h' !! x') as ->.
      { unfold Σ', fupd. case_decide; [|done]. subst. by rewrite lookup_insert_ne. }
      apply H1.
  - intros x' k1 k2 Hk1 Hk2. destruct (decide (x' = x)) as [->|Hx].
    + unfold lbl' in Hk1, Hk2. rewrite fupd_eq, dom_insert_L in Hk1, Hk2.
      assert (k ∈ dom (lbl x)) by (by eapply elem_of_dom_2).
      apply H2; set_solver.
    + rewrite Hl'o in Hk1, Hk2 by done. apply H2; done.
  - eapply forest_ext; [|exact HF]. intros a z. unfold RΣ, Σ', fupd.
    case_decide as Ha; [subst a; rewrite dom_insert_L|done].
    assert (x ∈ dom (Σ h)) by (by eapply elem_of_dom_2). set_solver.
Qed.

(** * Counting tokens *)
Definition is_owner (τ : type) : bool :=
  match τ with LockT (Owner, _) _ => true | _ => false end.
Definition is_client (τ : type) : bool :=
  match τ with LockT (Client, _) _ => true | _ => false end.
Definition is_opened (τ : type) : bool :=
  match τ with LockT (_, Opened) _ => true | _ => false end.

Definition cnt (p : type -> bool) (L : gmap nat type) : nat :=
  size (filter (fun kv : nat * type => p kv.2 = true) L).

Lemma cnt_empty p : cnt p ∅ = 0.
Proof. unfold cnt. by rewrite map_filter_empty, map_size_empty. Qed.

Lemma cnt_insert p L k τ : L !! k = None ->
  cnt p (<[k := τ]> L) = (if p τ then 1 else 0) + cnt p L.
Proof.
  intros Hk. unfold cnt. destruct (p τ) eqn:E.
  - rewrite map_filter_insert_True by done. rewrite map_size_insert_None; [lia|].
    apply map_lookup_filter_None. by left.
  - rewrite map_filter_insert_False by (simpl; rewrite E; done).
    rewrite delete_id by done. done.
Qed.

Lemma cnt_delete p L k τ : L !! k = Some τ ->
  cnt p L = (if p τ then 1 else 0) + cnt p (delete k L).
Proof.
  intros Hk. rewrite <- (insert_delete_id L k τ) at 1 by done.
  apply cnt_insert. apply lookup_delete_eq.
Qed.

Lemma cnt_update p L k τ τ' : L !! k = Some τ ->
  cnt p (<[k := τ']> L) + (if p τ then 1 else 0) = cnt p L + (if p τ' then 1 else 0).
Proof.
  intros Hk. rewrite (cnt_delete p L k τ Hk).
  rewrite <- insert_delete_eq. rewrite cnt_insert by apply lookup_delete_eq. lia.
Qed.

Lemma cnt_pos p L : cnt p L <> 0 -> exists k τ, L !! k = Some τ /\ p τ = true.
Proof.
  unfold cnt. intros H.
  destruct (map_choose (filter (fun kv : nat * type => p kv.2 = true) L)) as [k [τ Hk]].
  { intros He. rewrite He, map_size_empty in H. done. }
  apply map_lookup_filter_Some in Hk as [Hk Hp]. eauto.
Qed.

Lemma cnt_zero p L k τ : cnt p L = 0 -> L !! k = Some τ -> p τ = false.
Proof.
  intros H Hk. rewrite (cnt_delete p L k τ Hk) in H. destruct (p τ); [lia|done].
Qed.

Lemma cnt_singleton p k τ : cnt p {[k := τ]} = if p τ then 1 else 0.
Proof. rewrite <- insert_empty, cnt_insert by apply lookup_empty. rewrite cnt_empty. lia. Qed.

(** * The invariant *)
Definition lock_ok (Σh : heapT) (L : gmap nat type) (r : nat) (o : option val) : Prop :=
  exists t, (forall k τ, L !! k = Some τ -> exists c, τ = LockT c t) /\
    cnt is_owner L = 1 /\ cnt is_client L = r /\
    match o with
    | Some v => cnt is_opened L = 0 /\ vtyped Σh v t
    | None => cnt is_opened L = 1 /\ Σh = ∅
    end.

Definition obj_ok (Σh : heapT) (L : gmap nat type) (o : obj) : Prop :=
  match o with
  | Thread e => L = ∅ /\ rtyped ∅ Σh e UnitT
  | Barrier => Σh = ∅ /\ exists k1 k2 t1 t2, k1 <> k2 /\
      L = <[k1 := FunT Lin t1 t2]> {[k2 := FunT Lin t2 t1]}
  | Lock r o => lock_ok Σh L r o
  end.

Definition I3 (ρ : cfg) (Σ : nat -> heapT) (lbl : nat -> gmap nat type) :=
  forall h, ρ !! h = None -> Σ h = ∅ /\ lbl h = ∅.
Definition I4 (ρ : cfg) (Σ : nat -> heapT) (lbl : nat -> gmap nat type) :=
  forall h o, ρ !! h = Some o -> obj_ok (Σ h) (lbl h) o.

Definition inv (ρ : cfg) := exists Σ lbl hld, Good Σ lbl hld /\ I3 ρ Σ lbl /\ I4 ρ Σ lbl.

Lemma obj_ok_refs Σh L o : obj_ok Σh L o -> dom Σh = obj_refs o.
Proof.
  destruct o as [e| |r [v|]]; simpl.
  - intros [_ H]. by eapply rtyped_refs.
  - intros [-> _]. by rewrite dom_empty_L.
  - intros (t & _ & _ & _ & _ & H). by eapply vtyped_refs.
  - intros (t & _ & _ & _ & _ & ->). by rewrite dom_empty_L.
Qed.

Lemma inv_init e : rtyped ∅ ∅ e UnitT -> inv {[0 := Thread e]}.
Proof.
  intros He. exists (fun _ => ∅), (fun _ => ∅), (fun _ _ => 0). split; [split; [|split]|split].
  - intros h x τ. rewrite lookup_empty. split; [done|]. intros [k [Hk _]].
    rewrite lookup_empty in Hk. done.
  - intros x k1 k2 Hk1. rewrite dom_empty_L in Hk1. set_solver.
  - exists (fun _ => 0). split.
    + intros [[p q] []] t2 H; simpl in H; unfold RΣ in H; rewrite dom_empty_L in H; set_solver.
    + intros v. exists 1. intros. lia.
  - intros h _. done.
  - intros h o Ho. apply lookup_singleton_Some in Ho as [<- <-]. simpl. done.
Qed.

Lemma iso_of Σ lbl hld v : Good Σ lbl hld -> Σ v = ∅ -> lbl v = ∅ -> iso Σ v.
Proof.
  intros HG H1 H2. split; [done|]. intros h. destruct (Σ h !! v) as [τ|] eqn:E; [|done].
  destruct (good_lookup _ _ _ _ _ _ HG E) as [k [Hk _]]. rewrite H2 in Hk.
  rewrite lookup_empty in Hk. done.
Qed.

Lemma inv_transfer ρ ρ' Σ lbl Σ' lbl' (D : nat -> Prop) :
  I3 ρ Σ lbl -> I4 ρ Σ lbl ->
  (forall h, ~ D h -> ρ' !! h = ρ !! h /\ Σ' h = Σ h /\ lbl' h = lbl h) ->
  (forall h, D h -> match ρ' !! h with
                    | None => Σ' h = ∅ /\ lbl' h = ∅
                    | Some o => obj_ok (Σ' h) (lbl' h) o end) ->
  I3 ρ' Σ' lbl' /\ I4 ρ' Σ' lbl'.
Proof.
  intros H3 H4 Ho HD. split.
  - intros h Hh. destruct (classic (D h)) as [Hd|Hd].
    + specialize (HD h Hd). rewrite Hh in HD. done.
    + destruct (Ho h Hd) as (E1 & E2 & E3). rewrite E2, E3. apply H3. congruence.
  - intros h o Hh. destruct (classic (D h)) as [Hd|Hd].
    + specialize (HD h Hd). rewrite Hh in HD. done.
    + destruct (Ho h Hd) as (E1 & E2 & E3). rewrite E2, E3. apply H4. congruence.
Qed.

(** frame lookups *)
Lemma frame_new (ρl' ρf : cfg) h o : ρl' !! h = Some o -> (ρl' ∪ ρf) !! h = Some o.
Proof. apply lookup_union_Some_l. Qed.
Lemma frame_other (ρl ρl' ρf : cfg) h :
  ρl !! h = None -> ρl' !! h = None -> (ρl' ∪ ρf) !! h = (ρl ∪ ρf) !! h.
Proof. unfold cfg. intros H1 H2. by rewrite !lookup_union_r. Qed.
Lemma frame_del (ρl ρl' ρf : cfg) h o :
  ρl !! h = Some o -> ρl' !! h = None -> ρl ##ₘ ρf -> (ρl' ∪ ρf) !! h = None.
Proof. unfold cfg. intros H1 H2 Hd. rewrite lookup_union_r by done. by eapply map_disjoint_Some_l. Qed.
Lemma frame_fresh (ρl ρl' ρf : cfg) h o :
  ρl' !! h = Some o -> ρl !! h = None -> ρl' ##ₘ ρf -> (ρl ∪ ρf) !! h = None.
Proof. unfold cfg. intros H1 H2 Hd. rewrite lookup_union_r by done. by eapply map_disjoint_Some_l. Qed.

(** * Preservation *)
Ltac lk := unfold cfg in *; repeat first
  [ rewrite lookup_insert_eq | rewrite lookup_singleton_eq
  | rewrite lookup_insert_ne by done | rewrite lookup_singleton_ne by done
  | rewrite lookup_empty ].

Lemma pres_pure ρf i k e e' :
  inv ({[i := Thread (k e)]} ∪ ρf) -> {[i := Thread (k e)]} ##ₘ ρf ->
  {[i := Thread (k e')]} ##ₘ ρf -> ctx k -> pure_step e e' ->
  inv ({[i := Thread (k e')]} ∪ ρf).
Proof.
  intros (Σ & lbl & hld & HG & H3 & H4) Hd1 Hd2 Hk Hs.
  exists Σ, lbl, hld. split; [done|].
  pose proof (H4 i (Thread (k e)) ltac:(apply frame_new; by lk)) as [HL Ht].
  eapply (inv_transfer _ _ Σ lbl Σ lbl (fun h => h = i)); [done|done| |].
  - intros h Hh. split; [|done]. apply frame_other; by lk.
  - intros h ->. rewrite (frame_new _ _ _ (Thread (k e'))) by (by lk). simpl. split; [done|].
    destruct (ctx_decomp _ _ _ _ Hk Ht) as (Σ1 & Σ2 & t' & -> & Hd & He & Hr).
    apply Hr; [done|]. by eapply pure_step_rtyped.
Qed.

Lemma pres_exit ρf i :
  inv ({[i := Thread (Val UnitV)]} ∪ ρf) -> {[i := Thread (Val UnitV)]} ##ₘ ρf ->
  inv (∅ ∪ ρf).
Proof.
  intros (Σ & lbl & hld & HG & H3 & H4) Hd1.
  exists Σ, lbl, hld. split; [done|].
  pose proof (H4 i _ ltac:(apply frame_new; by lk)) as [HL Ht].
  apply rtyped_val, cf_unit in Ht as [_ HΣ].
  eapply (inv_transfer _ _ Σ lbl Σ lbl (fun h => h = i)); [done|done| |].
  - intros h Hh. split; [|done]. apply frame_other; by lk.
  - intros h ->. rewrite (frame_del {[i := Thread (Val UnitV)]} _ _ i (Thread (Val UnitV))); [done|by lk|by lk|done].
Qed.

Lemma inv_fresh (ρl ρl' ρf : cfg) Σ lbl hld h o :
  Good Σ lbl hld -> I3 (ρl ∪ ρf) Σ lbl ->
  ρl' ##ₘ ρf -> ρl' !! h = Some o -> ρl !! h = None ->
  Σ h = ∅ /\ lbl h = ∅ /\ iso Σ h.
Proof.
  intros HG H3 Hd H1 H2. destruct (H3 h) as [E1 E2]; [by eapply frame_fresh|].
  split; [done|]. split; [done|]. by eapply iso_of.
Qed.

Lemma sub_none (Σ1 Σ2 : heapT) x : (Σ1 ∪ Σ2) !! x = None -> Σ1 !! x = None /\ Σ2 !! x = None.
Proof. intros H. by apply lookup_union_None in H. Qed.

Lemma pres_fork ρf i j n k v :
  inv ({[i := Thread (k (ForkBarrier (Val v)))]} ∪ ρf) ->
  {[i := Thread (k (ForkBarrier (Val v)))]} ##ₘ ρf ->
  {[i := Thread (k (Val $ BarrierV n)); j := Thread (App (Val v) (Val $ BarrierV n));
    n := Barrier]} ##ₘ ρf ->
  i <> j -> i <> n -> j <> n -> ctx k ->
  inv ({[i := Thread (k (Val $ BarrierV n)); j := Thread (App (Val v) (Val $ BarrierV n));
         n := Barrier]} ∪ ρf).
Proof.
  intros (Σ & lbl & hld & HG & H3 & H4) Hd1 Hd2 Hij Hin Hjn Hk.
  pose proof (H4 i _ ltac:(apply frame_new; by lk)) as [HLi Hti].
  destruct (ctx_decomp _ _ _ _ Hk Hti) as (Σ1 & Σ2 & t' & HΣi & Hd12 & Hf & Hr).
  inversion Hf; subst. vals. rename t1 into ta, t2 into tb.
  destruct (inv_fresh _ _ _ _ _ _ j _ HG H3 Hd2 ltac:(by lk) ltac:(by lk)) as (HΣj & Hlj & Hisoj).
  destruct (inv_fresh _ _ _ _ _ _ n _ HG H3 Hd2 ltac:(by lk) ltac:(by lk)) as (HΣn & Hln & Hison).
  assert (Hin' : Σ1 !! n = None /\ Σ2 !! n = None).
  { apply sub_none. rewrite <- HΣi. apply Hison. }
  assert (Hij' : Σ2 !! j = None).
  { apply (sub_none Σ1). rewrite <- HΣi. apply Hisoj. }
  destruct (op_addtok _ _ _ i n (FunT Lin ta tb) HG Hin (or_introl Hison))
    as (Σa & lbla & hlda & k1 & HGa & HΣai & _ & HΣao & Hlan & Hk1 & Hlao).
  assert (Hisoj' : iso Σa j).
  { apply (iso_of _ lbla hlda); [done|by rewrite HΣao|by rewrite Hlao]. }
  destruct (op_addtok _ _ _ j n (FunT Lin tb ta) HGa Hjn (or_intror Hisoj'))
    as (Σb & lblb & hldb & k2 & HGb & HΣbj & _ & HΣbo & Hlbn & Hk2 & Hlbo).
  assert (HΣbi : Σb i = <[n := FunT Lin ta tb]> Σ1 ∪ Σ2).
  { rewrite HΣbo, HΣai, HΣi by done. by rewrite insert_union_l. }
  assert (Hadj1 : adj (RΣ Σb) i n).
  { left. unfold RΣ. rewrite HΣbi, dom_union_L, dom_insert_L. set_solver. }
  assert (Hdisj1 : <[n := FunT Lin ta tb]> Σ1 ##ₘ Σ2).
  { apply map_disjoint_insert_l. split; [apply Hin'|done]. }
  destruct (op_move _ _ _ i n _ _ HGb Hadj1 HΣbi Hdisj1 ltac:(apply not_elem_of_dom; apply Hin'))
    as (Σc & hldc & HGc & HΣci & HΣcn & _ & HΣco).
  assert (HΣcn' : Σc n = ∅ ∪ Σ2).
  { rewrite HΣcn, HΣbo, HΣao, HΣn by done. done. }
  assert (Hadj2 : adj (RΣ Σc) n j).
  { right. unfold RΣ. rewrite HΣco, HΣbj, HΣao, HΣj by done. rewrite dom_insert_L. set_solver. }
  destruct (op_move _ _ _ n j _ _ HGc Hadj2 HΣcn' (map_disjoint_empty_l _) ltac:(apply not_elem_of_dom; done))
    as (Σd & hldd & HGd & HΣdn & HΣdj & _ & HΣdo).
  exists Σd, lblb, hldd. split; [done|].
  eapply (inv_transfer _ _ Σ lbl Σd lblb (fun h => h = i \/ h = j \/ h = n)); [done|done| |].
  - intros h Hh. assert (i <> h /\ j <> h /\ n <> h) as (?&?&?) by naive_solver.
    split; [apply frame_other; by lk|]. rewrite HΣdo, HΣco, HΣbo, HΣao, Hlbo, Hlao by naive_solver. done.
  - intros h [ -> | [ -> | -> ]].
    + rewrite (frame_new _ _ _ (Thread (k (Val $ BarrierV n)))) by (by lk). simpl.
      rewrite HΣdo, HΣci, Hlbo, Hlao by done. split; [done|].
      rewrite insert_union_singleton_r by apply Hin'. apply Hr.
      * apply map_disjoint_singleton_r. apply Hin'.
      * constructor; [apply env_unr_empty|constructor].
    + rewrite (frame_new _ _ _ (Thread (App (Val v) (Val $ BarrierV n)))) by (by lk). simpl.
      rewrite HΣdj, HΣco, HΣbj, HΣao, HΣj, Hlbo, Hlao by done. split; [done|].
      rewrite insert_empty. rewrite map_union_comm by (apply map_disjoint_singleton_l; apply Hin').
      econstructor; [apply env_split_empty'|apply map_disjoint_singleton_r; apply Hin'|..].
      * constructor; [apply env_unr_empty|done].
      * constructor; [apply env_unr_empty|constructor].
    + rewrite (frame_new _ _ _ Barrier) by (by lk). simpl.
      rewrite HΣdn. split; [done|].
      rewrite Hlbn, Hlan, Hln. rewrite insert_empty.
      exists k2, k1, tb, ta. split; [|done].
      intros ->. rewrite Hlan, Hln, lookup_insert_eq in Hk2. done.
Qed.

Lemma inv_barrierv Σ v l A B : vtyped Σ (BarrierV v) (FunT l A B) -> l = Lin /\ Σ = {[v := FunT Lin A B]}.
Proof. intros H. inversion H; subst. done. Qed.

Lemma delete_mid (A B : heapT) n τ : A !! n = None -> B !! n = None ->
  delete n ((A ∪ {[n := τ]}) ∪ B) = A ∪ B.
Proof.
  intros HA HB. rewrite !delete_union, delete_singleton_eq, (right_id_L ∅ (∪)).
  rewrite !delete_id by done. done.
Qed.

Lemma thread_not_held Σ lbl hld ρ h x e :
  Good Σ lbl hld -> I4 ρ Σ lbl -> ρ !! x = Some (Thread e) -> Σ h !! x = None.
Proof.
  intros HG H4 Hx. destruct (H4 _ _ Hx) as [HL _].
  destruct (Σ h !! x) eqn:E; [|done].
  destruct (good_lookup _ _ _ _ _ _ HG E) as [k [Hk _]]. rewrite HL, lookup_empty in Hk. done.
Qed.

Lemma barrier_dual c1 c2 t1 t2 k k' A1 B1 A2 B2 :
  c1 <> c2 -> k <> k' ->
  (<[c1 := FunT Lin t1 t2]> {[c2 := FunT Lin t2 t1]} : gmap nat type) !! k = Some (FunT Lin A1 B1) ->
  (<[c1 := FunT Lin t1 t2]> {[c2 := FunT Lin t2 t1]} : gmap nat type) !! k' = Some (FunT Lin A2 B2) ->
  A2 = B1 /\ B2 = A1 /\ (forall k'', k'' <> k -> k'' <> k' -> k'' <> c1 /\ k'' <> c2).
Proof.
  intros Hc Hk H1 H2.
  apply lookup_insert_Some in H1 as [[<- E1]|[N1 H1]];
  apply lookup_insert_Some in H2 as [[<- E2]|[N2 H2]].
  - done.
  - apply lookup_singleton_Some in H2 as [<- E2]. inversion E1; inversion E2; subst.
    split; [done|]. split; [done|]. intros; naive_solver.
  - apply lookup_singleton_Some in H1 as [<- E1]. inversion E1; inversion E2; subst.
    split; [done|]. split; [done|]. intros; naive_solver.
  - apply lookup_singleton_Some in H1 as [<- _]. apply lookup_singleton_Some in H2 as [<- _]. done.
Qed.

Lemma pres_sync ρf i j n k1 k2 v1 v2 :
  inv ({[i := Thread (k1 (App (Val $ BarrierV n) (Val v1)));
         j := Thread (k2 (App (Val $ BarrierV n) (Val v2)));
         n := Barrier]} ∪ ρf) ->
  {[i := Thread (k1 (App (Val $ BarrierV n) (Val v1)));
    j := Thread (k2 (App (Val $ BarrierV n) (Val v2)));
    n := Barrier]} ##ₘ ρf ->
  i <> j -> i <> n -> j <> n -> ctx k1 -> ctx k2 ->
  inv ({[i := Thread (k1 $ Val v2); j := Thread (k2 $ Val v1)]} ∪ ρf).
Proof.
  intros (Σ & lbl & hld & HG & H3 & H4) Hd1 Hij Hin Hjn Hk1 Hk2.
  pose proof (H4 i _ ltac:(apply frame_new; by lk)) as [HLi Hti].
  pose proof (H4 j _ ltac:(apply frame_new; by lk)) as [HLj Htj].
  pose proof (H4 n _ ltac:(apply frame_new; by lk)) as [HΣn (c1 & c2 & t1 & t2 & Hc & HLn)].
  pose proof (thread_not_held _ _ _ _ i i _ HG H4 ltac:(apply frame_new; by lk)) as Hii.
  pose proof (thread_not_held _ _ _ _ i j _ HG H4 ltac:(apply frame_new; by lk)) as Hij'.
  pose proof (thread_not_held _ _ _ _ j i _ HG H4 ltac:(apply frame_new; by lk)) as Hji'.
  destruct (ctx_decomp _ _ _ _ Hk1 Hti) as (Σk1 & Σa1 & B1 & HΣi & Hd1' & Ha1 & Hr1).
  inversion Ha1; subst. inv_split. vals.
  match goal with H : vtyped _ (BarrierV n) _ |- _ => apply inv_barrierv in H as [-> ->] end.
  rename Σ2 into Σv1, t0 into A1.
  destruct (ctx_decomp _ _ _ _ Hk2 Htj) as (Σk2 & Σa2 & B2 & HΣj & Hd2' & Ha2 & Hr2).
  inversion Ha2; subst. inv_split. vals.
  match goal with H : vtyped _ (BarrierV n) _ |- _ => apply inv_barrierv in H as [-> ->] end.
  rename Σ2 into Σv2, t0 into A2.
  match goal with H : vtyped Σv1 v1 _ |- _ => rename H into Hv1 end.
  match goal with H : vtyped Σv2 v2 _ |- _ => rename H into Hv2 end.
  match goal with H : {[n := FunT Lin A1 B1]} ##ₘ Σv1 |- _ => rename H into Hnv1 end.
  match goal with H : {[n := FunT Lin A2 B2]} ##ₘ Σv2 |- _ => rename H into Hnv2 end.
  set (τi := FunT Lin A1 B1). set (τj := FunT Lin A2 B2).
  apply map_disjoint_union_r in Hd1' as [Hk1n Hk1v1].
  apply map_disjoint_union_r in Hd2' as [Hk2n Hk2v2].
  apply map_disjoint_singleton_r in Hk1n. apply map_disjoint_singleton_r in Hk2n.
  apply map_disjoint_singleton_l in Hnv1. apply map_disjoint_singleton_l in Hnv2.
  assert (Hjv1 : Σv1 !! j = None).
  { rewrite HΣi in Hij'. apply lookup_union_None in Hij' as [_ Hij'].
    apply lookup_union_None in Hij'. apply Hij'. }
  assert (Hiv2 : Σv2 !! i = None).
  { rewrite HΣj in Hji'. apply lookup_union_None in Hji' as [_ Hji'].
    apply lookup_union_None in Hji'. apply Hji'. }
  (* op 1 *)
  assert (E1 : Σ i = (Σk1 ∪ {[n := τi]}) ∪ Σv1) by (rewrite HΣi; apply (assoc_L (∪))).
  assert (D1 : Σk1 ∪ {[n := τi]} ##ₘ Σv1).
  { apply map_disjoint_union_l. split; [done|]. by apply map_disjoint_singleton_l. }
  assert (A1' : adj (RΣ Σ) i n).
  { left. unfold RΣ. rewrite E1, !dom_union_L, dom_singleton_L. set_solver. }
  destruct (op_move _ _ _ i n _ _ HG A1' E1 D1 ltac:(by apply not_elem_of_dom))
    as (Σa & hlda & HGa & HΣai & HΣan & _ & HΣao).
  (* op 2 *)
  assert (E2 : Σa n = ∅ ∪ Σv1) by (by rewrite HΣan, HΣn).
  assert (A2' : adj (RΣ Σa) n j).
  { right. unfold RΣ. rewrite HΣao, HΣj, !dom_union_L, dom_singleton_L by done. set_solver. }
  destruct (op_move _ _ _ n j _ _ HGa A2' E2 (map_disjoint_empty_l _) ltac:(by apply not_elem_of_dom))
    as (Σb & hldb & HGb & HΣbn & HΣbj & Hdjv1 & HΣbo).
  rewrite HΣao in HΣbj, Hdjv1 by done.
  (* op 3 *)
  assert (Hv12 : Σv2 ##ₘ Σv1).
  { rewrite HΣj in Hdjv1. apply map_disjoint_union_l in Hdjv1 as [_ Hdjv1].
    apply map_disjoint_union_l in Hdjv1. apply Hdjv1. }
  assert (E3 : Σb j = ((Σk2 ∪ {[n := τj]}) ∪ Σv1) ∪ Σv2).
  { rewrite HΣbj, HΣj. rewrite (assoc_L (∪) Σk2).
    rewrite <- !(assoc_L (∪) (Σk2 ∪ {[n := τj]})). f_equal. by apply map_union_comm. }
  assert (D3 : (Σk2 ∪ {[n := τj]}) ∪ Σv1 ##ₘ Σv2).
  { apply map_disjoint_union_l. split; [|by apply map_disjoint_sym].
    apply map_disjoint_union_l. split; [done|]. by apply map_disjoint_singleton_l. }
  assert (A3' : adj (RΣ Σb) j n).
  { left. unfold RΣ. rewrite E3, !dom_union_L, dom_singleton_L. set_solver. }
  destruct (op_move _ _ _ j n _ _ HGb A3' E3 D3 ltac:(by apply not_elem_of_dom))
    as (Σc & hldc & HGc & HΣcj & HΣcn & _ & HΣco).
  (* op 4 *)
  assert (E4 : Σc n = ∅ ∪ Σv2) by (by rewrite HΣcn, HΣbn).
  assert (HΣci : Σc i = Σk1 ∪ {[n := τi]}) by (by rewrite HΣco, HΣbo, HΣai).
  assert (A4' : adj (RΣ Σc) n i).
  { right. unfold RΣ. rewrite HΣci, !dom_union_L, dom_singleton_L. set_solver. }
  destruct (op_move _ _ _ n i _ _ HGc A4' E4 (map_disjoint_empty_l _) ltac:(by apply not_elem_of_dom))
    as (Σd & hldd & HGd & HΣdn & HΣdi & Hdiv2 & HΣdo).
  rewrite HΣci in HΣdi, Hdiv2.
  (* op 5, 6 *)
  assert (L5 : Σd i !! n = Some τi).
  { rewrite HΣdi. apply lookup_union_Some_l. apply lookup_union_Some_r; [by apply map_disjoint_singleton_r|].
    by rewrite lookup_singleton_eq. }
  destruct (op_deltok _ _ _ _ _ _ HGd L5) as (Σe & lble & ke & HGe & HΣei & HΣeo & Hke & _ & Hlen & Hleo).
  assert (L6 : Σe j !! n = Some τj).
  { rewrite HΣeo, HΣdo, HΣcj by done. apply lookup_union_Some_l. apply lookup_union_Some_r; [by apply map_disjoint_singleton_r|].
    by rewrite lookup_singleton_eq. }
  destruct (op_deltok _ _ _ _ _ _ HGe L6) as (Σf & lblf & kf & HGf & HΣfj & HΣfo & Hkf & _ & Hlfn & Hlfo).
  rewrite Hlen in Hkf. apply lookup_delete_Some in Hkf as [Hkef Hkf].
  rewrite HLn in Hke, Hkf.
  destruct (barrier_dual _ _ _ _ _ _ _ _ _ _ Hc Hkef Hke Hkf) as (-> & -> & Hothers).
  exists Σf, lblf, hldd. split; [done|].
  eapply (inv_transfer _ _ Σ lbl Σf lblf (fun h => h = i \/ h = j \/ h = n)); [done|done| |].
  - intros h Hh. assert (i <> h /\ j <> h /\ n <> h) as (?&?&?) by naive_solver.
    split; [apply frame_other; by lk|].
    rewrite HΣfo, HΣeo, HΣdo, HΣco, HΣbo, HΣao, Hlfo, Hleo by naive_solver. done.
  - intros h [ -> | [ -> | -> ]].
    + rewrite (frame_new _ _ _ (Thread (k1 (Val v2)))) by (by lk). simpl.
      rewrite HΣfo, HΣei, HΣdi, Hlfo, Hleo by done. rewrite delete_mid by done.
      split; [done|]. apply Hr1.
      * apply map_disjoint_union_l in Hdiv2. apply Hdiv2.
      * constructor; [apply env_unr_empty|done].
    + rewrite (frame_new _ _ _ (Thread (k2 (Val v1)))) by (by lk). simpl.
      rewrite HΣfj, HΣeo, HΣdo, HΣcj, Hlfo, Hleo by done. rewrite delete_mid by done.
      split; [done|]. apply Hr2.
      * rewrite HΣj in Hdjv1. apply map_disjoint_union_l in Hdjv1. apply Hdjv1.
      * constructor; [apply env_unr_empty|done].
    + rewrite (frame_del (<[i:=Thread (k1 (App (Val $ BarrierV n) (Val v1)))]>
         (<[j:=Thread (k2 (App (Val $ BarrierV n) (Val v2)))]> {[n := Barrier]})) _ _ n Barrier);
        [|by lk|by lk|done].
      rewrite HΣfo, HΣeo, HΣdn by done. split; [done|].
      rewrite Hlfn, Hlen, HLn. apply map_eq. intros k''. rewrite lookup_empty.
      destruct (decide (k'' = kf)) as [->|N1]; [by rewrite lookup_delete_eq|].
      rewrite lookup_delete_ne by done.
      destruct (decide (k'' = ke)) as [->|N2]; [by rewrite lookup_delete_eq|].
      rewrite lookup_delete_ne by done.
      destruct (Hothers k'' N2 N1). by lk.
Qed.

Lemma insert_mid (A B : heapT) n x y : A !! n = None ->
  <[n := x]> (A ∪ ({[n := y]} ∪ B)) = (A ∪ {[n := x]}) ∪ B.
Proof.
  intros HA. rewrite insert_union_r by done. rewrite insert_union_l.
  rewrite insert_singleton_eq. apply (assoc_L (∪)).
Qed.

Lemma lock_label_t (L : gmap nat type) t k c t' :
  (forall k τ, L !! k = Some τ -> exists c, τ = LockT c t) -> L !! k = Some (LockT c t') -> t' = t.
Proof. intros H Hk. destruct (H _ _ Hk) as [c' E]. by inversion E. Qed.

Lemma pres_newlock ρf v k n i :
  inv ({[i := Thread (k (NewLock (Val v)))]} ∪ ρf) ->
  {[i := Thread (k (NewLock (Val v)))]} ##ₘ ρf ->
  {[i := Thread (k (Val $ LockV n)); n := Lock 0 (Some v)]} ##ₘ ρf ->
  i <> n -> ctx k ->
  inv ({[i := Thread (k (Val $ LockV n)); n := Lock 0 (Some v)]} ∪ ρf).
Proof.
  intros (Σ & lbl & hld & HG & H3 & H4) Hd1 Hd2 Hin Hk.
  pose proof (H4 i _ ltac:(apply frame_new; by lk)) as [HLi Hti].
  destruct (ctx_decomp _ _ _ _ Hk Hti) as (Σ1 & Σ2 & t' & HΣi & Hd12 & Hf & Hr).
  inversion Hf; subst. vals.
  destruct (inv_fresh _ _ _ _ _ _ n _ HG H3 Hd2 ltac:(by lk) ltac:(by lk)) as (HΣn & Hln & Hison).
  assert (Hin' : Σ1 !! n = None /\ Σ2 !! n = None).
  { apply sub_none. rewrite <- HΣi. apply Hison. }
  destruct (op_addtok _ _ _ i n (LockT (Owner,Closed) t) HG Hin (or_introl Hison))
    as (Σa & lbla & hlda & k1 & HGa & HΣai & _ & HΣao & Hlan & Hk1 & Hlao).
  assert (HΣai' : Σa i = <[n := LockT (Owner,Closed) t]> Σ1 ∪ Σ2).
  { rewrite HΣai, HΣi. by rewrite insert_union_l. }
  assert (Hadj1 : adj (RΣ Σa) i n).
  { left. unfold RΣ. rewrite HΣai', dom_union_L, dom_insert_L. set_solver. }
  assert (Hdisj1 : <[n := LockT (Owner,Closed) t]> Σ1 ##ₘ Σ2).
  { apply map_disjoint_insert_l. split; [apply Hin'|done]. }
  destruct (op_move _ _ _ i n _ _ HGa Hadj1 HΣai' Hdisj1 ltac:(apply not_elem_of_dom; apply Hin'))
    as (Σb & hldb & HGb & HΣbi & HΣbn & _ & HΣbo).
  exists Σb, lbla, hldb. split; [done|].
  eapply (inv_transfer _ _ Σ lbl Σb lbla (fun h => h = i \/ h = n)); [done|done| |].
  - intros h Hh. assert (i <> h /\ n <> h) as (?&?) by naive_solver.
    split; [apply frame_other; by lk|].
    rewrite HΣbo, HΣao, Hlao by naive_solver. done.
  - intros h [ -> | -> ].
    + rewrite (frame_new _ _ _ (Thread (k (Val $ LockV n)))) by (by lk). simpl.
      rewrite HΣbi, Hlao by done. split; [done|].
      rewrite insert_union_singleton_r by apply Hin'. apply Hr.
      * apply map_disjoint_singleton_r. apply Hin'.
      * constructor; [apply env_unr_empty|constructor].
    + rewrite (frame_new _ _ _ (Lock 0 (Some v))) by (by lk). simpl.
      rewrite HΣbn, HΣao, HΣn, Hlan, Hln, insert_empty by done.
      exists t. split; [|split; [|split; [|split]]].
      * intros k' τ Hk'. apply lookup_singleton_Some in Hk' as [_ <-]. eauto.
      * by rewrite cnt_singleton.
      * by rewrite cnt_singleton.
      * by rewrite cnt_singleton.
      * by rewrite (left_id_L ∅ (∪)).
Qed.

Lemma inv_lockv Σ v c t : vtyped Σ (LockV v) (LockT c t) -> Σ = {[v := LockT c t]}.
Proof. intros H. inversion H; subst. done. Qed.

Lemma lock_upd (L : gmap nat type) t kn c c' :
  (forall k τ, L !! k = Some τ -> exists c, τ = LockT c t) -> L !! kn = Some (LockT c t) ->
  (forall k τ, <[kn := LockT c' t]> L !! k = Some τ -> exists c, τ = LockT c t) /\
  (forall p, cnt p (<[kn := LockT c' t]> L) + (if p (LockT c t) then 1 else 0) =
             cnt p L + (if p (LockT c' t) then 1 else 0)).
Proof.
  intros Hall Hk. split.
  - intros k τ Hk'. apply lookup_insert_Some in Hk' as [[_ <-]|[_ Hk']]; eauto.
  - intros p. by apply cnt_update.
Qed.

Lemma lookup_mid (A B : heapT) n τ : A ##ₘ {[n := τ]} ∪ B -> (A ∪ ({[n := τ]} ∪ B)) !! n = Some τ.
Proof.
  intros Hd. apply lookup_union_Some_r; [done|]. apply lookup_union_Some_l. apply lookup_singleton_eq.
Qed.

Lemma lookup_end (A : heapT) n τ : A ##ₘ {[n := τ]} -> (A ∪ {[n := τ]}) !! n = Some τ.
Proof. intros Hd. apply lookup_union_Some_r; [done|]. apply lookup_singleton_eq. Qed.

Lemma pres_acquire ρf v k i n refcnt :
  inv ({[i := Thread (k (Acquire (Val $ LockV n))); n := Lock refcnt (Some v)]} ∪ ρf) ->
  {[i := Thread (k (Acquire (Val $ LockV n))); n := Lock refcnt (Some v)]} ##ₘ ρf ->
  i <> n -> ctx k ->
  inv ({[i := Thread (k (Val $ PairV (LockV n) v)); n := Lock refcnt None]} ∪ ρf).
Proof.
  intros (Σ & lbl & hld & HG & H3 & H4) Hd1 Hin Hk.
  pose proof (H4 i _ ltac:(apply frame_new; by lk)) as [HLi Hti].
  pose proof (thread_not_held _ _ _ _ n i _ HG H4 ltac:(apply frame_new; by lk)) as Hni.
  destruct (ctx_decomp _ _ _ _ Hk Hti) as (Σk & Σa & ta & HΣi & Hdk & Ha & Hr).
  inversion Ha; subst. vals.
  match goal with H : vtyped _ (LockV n) _ |- _ => apply inv_lockv in H as -> end.
  assert (HΣin : Σ i !! n = Some (LockT (lo,Closed) t)) by (rewrite HΣi; by apply lookup_end).
  pose proof (H4 n _ ltac:(apply frame_new; by lk)) as (tl & Hall & Hown & Hcl & Hop & Hv).
  destruct (good_lookup _ _ _ _ _ _ HG HΣin) as [kn [Hkn _]].
  pose proof (lock_label_t _ _ _ _ _ Hall Hkn) as ->.
  destruct (op_relabel _ _ _ _ _ _ (LockT (lo,Opened) tl) HG HΣin)
    as (Σa' & lbla & kr & HGa & HΣai & HΣao & Hkr & _ & Hlan & Hlao).
  assert (HΣkn : Σk !! n = None) by exact (proj1 (map_disjoint_singleton_r Σk n _) Hdk).
  rewrite HΣi, insert_union_r, insert_singleton_eq in HΣai by done.
  assert (E1 : Σa' n = ∅ ∪ Σ n) by (rewrite HΣao by done; by rewrite (left_id_L ∅ (∪))).
  assert (A1 : adj (RΣ Σa') n i).
  { right. unfold RΣ. rewrite HΣai, dom_union_L, dom_singleton_L. set_solver. }
  destruct (op_move _ _ _ n i _ _ HGa A1 E1 (map_disjoint_empty_l _) ltac:(by apply not_elem_of_dom))
    as (Σb & hldb & HGb & HΣbn & HΣbi & Hdis & HΣbo).
  rewrite HΣai in HΣbi, Hdis.
  destruct (lock_upd _ _ _ _ (lo,Opened) Hall Hkr) as [Hall' Hcnt].
  exists Σb, lbla, hldb. split; [done|].
  eapply (inv_transfer _ _ Σ lbl Σb lbla (fun h => h = i \/ h = n)); [done|done| |].
  - intros h Hh. assert (i <> h /\ n <> h) as (?&?) by naive_solver.
    split; [apply frame_other; by lk|].
    rewrite HΣbo, HΣao, Hlao by naive_solver. done.
  - intros h [ -> | -> ].
    + rewrite (frame_new _ _ _ (Thread (k (Val $ PairV (LockV n) v)))) by (by lk). simpl.
      rewrite HΣbi, Hlao by done. split; [done|].
      apply map_disjoint_union_l in Hdis as [Hdis1 Hdis2].
      rewrite <- (assoc_L (∪)). apply Hr.
      * apply map_disjoint_union_r. split; [by apply map_disjoint_singleton_r|done].
      * constructor; [apply env_unr_empty|]. constructor; [done|constructor|done].
    + rewrite (frame_new _ _ _ (Lock refcnt None)) by (by lk). simpl.
      rewrite HΣbn, Hlan. exists tl. split; [done|].
      pose proof (Hcnt is_owner) as C1. pose proof (Hcnt is_client) as C2.
      pose proof (Hcnt is_opened) as C3. simpl in C1, C2, C3.
      destruct lo; simpl in *; (split; [lia|split; [lia|split; [lia|done]]]).
Qed.

Lemma pres_release ρf v k i n refcnt :
  inv ({[i := Thread (k (Release (Val $ LockV n) (Val v))); n := Lock refcnt None]} ∪ ρf) ->
  {[i := Thread (k (Release (Val $ LockV n) (Val v))); n := Lock refcnt None]} ##ₘ ρf ->
  i <> n -> ctx k ->
  inv ({[i := Thread (k (Val $ LockV n)); n := Lock refcnt (Some v)]} ∪ ρf).
Proof.
  intros (Σ & lbl & hld & HG & H3 & H4) Hd1 Hin Hk.
  pose proof (H4 i _ ltac:(apply frame_new; by lk)) as [HLi Hti].
  destruct (ctx_decomp _ _ _ _ Hk Hti) as (Σk & Σa & ta & HΣi & Hdk & Ha & Hr).
  inversion Ha; subst. inv_split. vals.
  match goal with H : vtyped _ (LockV n) _ |- _ => apply inv_lockv in H as -> end.
  rename Σ2 into Σv.
  match goal with H : vtyped Σv v _ |- _ => rename H into Hv end.
  match goal with H : {[n := _]} ##ₘ Σv |- _ => rename H into Hnv end.
  pose proof (H4 n _ ltac:(apply frame_new; by lk)) as (tl & Hall & Hown & Hcl & Hop & HΣn).
  assert (HΣin : Σ i !! n = Some (LockT (lo,Opened) t)) by (rewrite HΣi; by apply lookup_mid).
  destruct (good_lookup _ _ _ _ _ _ HG HΣin) as [kn [Hkn _]].
  pose proof (lock_label_t _ _ _ _ _ Hall Hkn) as ->.
  destruct (op_relabel _ _ _ _ _ _ (LockT (lo,Closed) tl) HG HΣin)
    as (Σa' & lbla & kr & HGa & HΣai & HΣao & Hkr & _ & Hlan & Hlao).
  apply map_disjoint_union_r in Hdk as [Hdkn Hdkv].
  assert (HΣkn : Σk !! n = None) by exact (proj1 (map_disjoint_singleton_r Σk n _) Hdkn).
  assert (HΣvn : Σv !! n = None) by exact (proj1 (map_disjoint_singleton_l Σv n _) Hnv).
  rewrite HΣi, insert_mid in HΣai by done.
  assert (D1 : Σk ∪ {[n := LockT (lo,Closed) tl]} ##ₘ Σv).
  { apply map_disjoint_union_l. split; [done|]. by apply map_disjoint_singleton_l. }
  assert (A1 : adj (RΣ Σa') i n).
  { left. unfold RΣ. rewrite HΣai, !dom_union_L, dom_singleton_L. set_solver. }
  destruct (op_move _ _ _ i n _ _ HGa A1 HΣai D1 ltac:(by apply not_elem_of_dom))
    as (Σb & hldb & HGb & HΣbi & HΣbn & _ & HΣbo).
  rewrite HΣao, HΣn in HΣbn by done.
  destruct (lock_upd _ _ _ _ (lo,Closed) Hall Hkr) as [Hall' Hcnt].
  exists Σb, lbla, hldb. split; [done|].
  eapply (inv_transfer _ _ Σ lbl Σb lbla (fun h => h = i \/ h = n)); [done|done| |].
  - intros h Hh. assert (i <> h /\ n <> h) as (?&?) by naive_solver.
    split; [apply frame_other; by lk|].
    rewrite HΣbo, HΣao, Hlao by naive_solver. done.
  - intros h [ -> | -> ].
    + rewrite (frame_new _ _ _ (Thread (k (Val $ LockV n)))) by (by lk). simpl.
      rewrite HΣbi, Hlao by done. split; [done|]. apply Hr; [by apply map_disjoint_singleton_r|].
      constructor; [apply env_unr_empty|constructor].
    + erewrite frame_new; [|by lk]. simpl.
      rewrite HΣbn, Hlan. exists tl. split; [done|].
      pose proof (Hcnt is_owner) as C1. pose proof (Hcnt is_client) as C2.
      pose proof (Hcnt is_opened) as C3. simpl in C1, C2, C3.
      rewrite (left_id_L ∅ (∪)).
      destruct lo; simpl in *; (split; [lia|split; [lia|split; [lia|done]]]).
Qed.

Lemma lock_single (L : gmap nat type) t kn s :
  (forall k τ, L !! k = Some τ -> exists c, τ = LockT c t) ->
  cnt is_owner L = 1 -> cnt is_client L = 0 ->
  L !! kn = Some (LockT (Owner, s) t) -> L = {[kn := LockT (Owner, s) t]}.
Proof.
  intros Hall Ho Hc Hkn. apply map_eq. intros k.
  destruct (decide (k = kn)) as [->|Hne]; [by rewrite lookup_singleton_eq|].
  rewrite lookup_singleton_ne by done.
  destruct (L !! k) as [τ|] eqn:E; [|done]. exfalso.
  destruct (Hall _ _ E) as [[[] s'] ->].
  - rewrite (cnt_delete _ _ _ _ Hkn) in Ho. simpl in Ho.
    assert (cnt is_owner (delete kn L) <> 0); [|lia].
    rewrite (cnt_delete _ (delete kn L) k (LockT (Owner, s') t)); [simpl; lia|].
    by rewrite lookup_delete_ne.
  - pose proof (cnt_zero _ _ _ _ Hc E). done.
Qed.

Lemma pres_wait ρf v k i n :
  inv ({[i := Thread (k (Wait (Val $ LockV n))); n := Lock 0 (Some v)]} ∪ ρf) ->
  {[i := Thread (k (Wait (Val $ LockV n))); n := Lock 0 (Some v)]} ##ₘ ρf ->
  i <> n -> ctx k ->
  inv ({[i := Thread (k (Val v))]} ∪ ρf).
Proof.
  intros (Σ & lbl & hld & HG & H3 & H4) Hd1 Hin Hk.
  pose proof (H4 i _ ltac:(apply frame_new; by lk)) as [HLi Hti].
  pose proof (thread_not_held _ _ _ _ n i _ HG H4 ltac:(apply frame_new; by lk)) as Hni.
  destruct (ctx_decomp _ _ _ _ Hk Hti) as (Σk & Σa & ta & HΣi & Hdk & Ha & Hr).
  inversion Ha; subst. vals.
  match goal with H : vtyped _ (LockV n) _ |- _ => apply inv_lockv in H as -> end.
  pose proof (H4 n _ ltac:(apply frame_new; by lk)) as (tl & Hall & Hown & Hcl & Hop & Hv).
  assert (HΣin : Σ i !! n = Some (LockT (Owner,Closed) ta)) by (rewrite HΣi; by apply lookup_end).
  destruct (good_lookup _ _ _ _ _ _ HG HΣin) as [kn [Hkn _]].
  pose proof (lock_label_t _ _ _ _ _ Hall Hkn) as ->.
  pose proof (lock_single _ _ _ _ Hall Hown Hcl Hkn) as HLn.
  assert (E1 : Σ n = ∅ ∪ Σ n) by (by rewrite (left_id_L ∅ (∪))).
  assert (A1 : adj (RΣ Σ) n i).
  { right. unfold RΣ. by eapply elem_of_dom_2. }
  destruct (op_move _ _ _ n i _ _ HG A1 E1 (map_disjoint_empty_l _) ltac:(by apply not_elem_of_dom))
    as (Σa' & hlda & HGa & HΣan & HΣai & Hdis & HΣao).
  assert (L2 : Σa' i !! n = Some (LockT (Owner,Closed) tl)).
  { rewrite HΣai. by apply lookup_union_Some_l. }
  destruct (op_deltok _ _ _ _ _ _ HGa L2) as (Σb & lblb & kb & HGb & HΣbi & HΣbo & Hkb & _ & Hlbn & Hlbo).
  assert (HΣkn : Σk !! n = None) by exact (proj1 (map_disjoint_singleton_r Σk n _) Hdk).
  assert (HΣnn : Σ n !! n = None) by (eapply map_disjoint_Some_l; [exact Hdis|exact HΣin]).
  rewrite HΣai, HΣi, delete_mid in HΣbi by done.
  exists Σb, lblb, hlda. split; [done|].
  eapply (inv_transfer _ _ Σ lbl Σb lblb (fun h => h = i \/ h = n)); [done|done| |].
  - intros h Hh. assert (i <> h /\ n <> h) as (?&?) by naive_solver.
    split; [apply frame_other; by lk|].
    rewrite HΣbo, HΣao, Hlbo by naive_solver. done.
  - intros h [ -> | -> ].
    + rewrite (frame_new _ _ _ (Thread (k (Val v)))) by (by lk). simpl.
      rewrite HΣbi, Hlbo by done. split; [done|]. apply Hr.
      * rewrite HΣi in Hdis. apply map_disjoint_union_l in Hdis. apply Hdis.
      * constructor; [apply env_unr_empty|done].
    + rewrite (frame_del (<[i:=Thread (k (Wait (Val $ LockV n)))]> {[n := Lock 0 (Some v)]}) _ _ n
        (Lock 0 (Some v))); [|by lk|by lk|done].
      rewrite HΣbo, HΣan by done. split; [done|].
      rewrite Hlbn. rewrite HLn in Hkb |- *. apply lookup_singleton_Some in Hkb as [<- _].
      apply delete_singleton_eq.
Qed.

Lemma pres_drop ρf o k i n refcnt :
  inv ({[i := Thread (k (Drop (Val $ LockV n))); n := Lock (S refcnt) o]} ∪ ρf) ->
  {[i := Thread (k (Drop (Val $ LockV n))); n := Lock (S refcnt) o]} ##ₘ ρf ->
  i <> n -> ctx k ->
  inv ({[i := Thread (k (Val $ UnitV)); n := Lock refcnt o]} ∪ ρf).
Proof.
  intros (Σ & lbl & hld & HG & H3 & H4) Hd1 Hin Hk.
  pose proof (H4 i _ ltac:(apply frame_new; by lk)) as [HLi Hti].
  destruct (ctx_decomp _ _ _ _ Hk Hti) as (Σk & Σa & ta & HΣi & Hdk & Ha & Hr).
  inversion Ha; subst. vals.
  match goal with H : vtyped _ (LockV n) _ |- _ => apply inv_lockv in H as -> end.
  pose proof (H4 n _ ltac:(apply frame_new; by lk)) as (tl & Hall & Hown & Hcl & Ho).
  assert (HΣin : Σ i !! n = Some (LockT (Client,Closed) t)) by (rewrite HΣi; by apply lookup_end).
  destruct (op_deltok _ _ _ _ _ _ HG HΣin) as (Σb & lblb & kb & HGb & HΣbi & HΣbo & Hkb & _ & Hlbn & Hlbo).
  pose proof (lock_label_t _ _ _ _ _ Hall Hkb) as ->.
  assert (HΣkn : Σk !! n = None) by exact (proj1 (map_disjoint_singleton_r Σk n _) Hdk).
  rewrite HΣi, delete_union, delete_singleton_eq, (right_id_L ∅ (∪)), delete_id in HΣbi by done.
  exists Σb, lblb, hld. split; [done|].
  eapply (inv_transfer _ _ Σ lbl Σb lblb (fun h => h = i \/ h = n)); [done|done| |].
  - intros h Hh. assert (i <> h /\ n <> h) as (?&?) by naive_solver.
    split; [apply frame_other; by lk|].
    rewrite HΣbo, Hlbo by naive_solver. done.
  - intros h [ -> | -> ].
    + rewrite (frame_new _ _ _ (Thread (k (Val $ UnitV)))) by (by lk). simpl.
      rewrite HΣbi, Hlbo by done. split; [done|].
      rewrite <- (right_id_L ∅ (∪) Σk). apply Hr; [apply map_disjoint_empty_r|].
      constructor; [apply env_unr_empty|constructor].
    + erewrite frame_new; [|by lk]. simpl.
      rewrite HΣbo, Hlbn by done. exists tl.
      pose proof (cnt_delete is_owner _ _ _ Hkb) as C1.
      pose proof (cnt_delete is_client _ _ _ Hkb) as C2.
      pose proof (cnt_delete is_opened _ _ _ Hkb) as C3. simpl in C1, C2, C3.
      split; [intros k' τ Hk'; apply lookup_delete_Some in Hk' as [_ Hk']; eauto|].
      split; [lia|]. split; [lia|]. destruct o; (split; [lia|]); apply Ho.
Qed.

Lemma pres_forklock ρf v o k i j n refcnt :
  inv ({[i := Thread (k (ForkLock (Val $ LockV n) (Val v))); n := Lock refcnt o]} ∪ ρf) ->
  {[i := Thread (k (ForkLock (Val $ LockV n) (Val v))); n := Lock refcnt o]} ##ₘ ρf ->
  {[i := Thread (k (Val $ LockV n)); j := Thread (App (Val v) (Val $ LockV n));
    n := Lock (S refcnt) o]} ##ₘ ρf ->
  i <> j -> i <> n -> j <> n -> ctx k ->
  inv ({[i := Thread (k (Val $ LockV n)); j := Thread (App (Val v) (Val $ LockV n));
         n := Lock (S refcnt) o]} ∪ ρf).
Proof.
  intros (Σ & lbl & hld & HG & H3 & H4) Hd1 Hd2 Hij Hin Hjn Hk.
  pose proof (H4 i _ ltac:(apply frame_new; by lk)) as [HLi Hti].
  destruct (ctx_decomp _ _ _ _ Hk Hti) as (Σk & Σa & ta & HΣi & Hdk & Ha & Hr).
  inversion Ha; subst. inv_split. vals.
  match goal with H : vtyped _ (LockV n) _ |- _ => apply inv_lockv in H as -> end.
  rename Σ2 into Σv.
  match goal with H : vtyped Σv v _ |- _ => rename H into Hv end.
  match goal with H : {[n := _]} ##ₘ Σv |- _ => rename H into Hnv end.
  match goal with H : lockcap_split _ _ _ |- _ => rename H into Hsplit end.
  pose proof (H4 n _ ltac:(apply frame_new; by lk)) as (tl & Hall & Hown & Hcl & Ho).
  destruct (inv_fresh _ _ _ _ _ _ j _ HG H3 Hd2 ltac:(by lk) ltac:(by lk)) as (HΣj & Hlj & Hisoj).
  assert (HΣin : Σ i !! n = Some (LockT l1 t)) by (rewrite HΣi; by apply lookup_mid).
  destruct (op_relabel _ _ _ _ _ _ (LockT l3 t) HG HΣin)
    as (Σa' & lbla & kr & HGa & HΣai & HΣao & Hkr & _ & Hlan & Hlao).
  pose proof (lock_label_t _ _ _ _ _ Hall Hkr) as ->.
  apply map_disjoint_union_r in Hdk as [Hdkn Hdkv].
  assert (HΣkn : Σk !! n = None) by exact (proj1 (map_disjoint_singleton_r Σk n _) Hdkn).
  assert (HΣvn : Σv !! n = None) by exact (proj1 (map_disjoint_singleton_l Σv n _) Hnv).
  assert (HΣvj : Σv !! j = None).
  { destruct Hisoj as [_ Hisoj]. specialize (Hisoj i). rewrite HΣi in Hisoj.
    apply lookup_union_None in Hisoj as [_ Hisoj]. apply lookup_union_None in Hisoj. apply Hisoj. }
  rewrite HΣi, insert_mid in HΣai by done.
  assert (Hisoj' : iso Σa' j).
  { apply (iso_of _ lbla hld); [done|by rewrite HΣao|by rewrite Hlao]. }
  destruct (op_addtok _ _ _ j n (LockT l2 tl) HGa Hjn (or_intror Hisoj'))
    as (Σb & lblb & hldb & k' & HGb & HΣbj & _ & HΣbo & Hlbn & Hk' & Hlbo).
  assert (E1 : Σb i = (Σk ∪ {[n := LockT l3 tl]}) ∪ Σv) by (by rewrite HΣbo).
  assert (D1 : Σk ∪ {[n := LockT l3 tl]} ##ₘ Σv).
  { apply map_disjoint_union_l. split; [done|]. by apply map_disjoint_singleton_l. }
  assert (A1 : adj (RΣ Σb) i n).
  { left. unfold RΣ. rewrite E1, !dom_union_L, dom_singleton_L. set_solver. }
  destruct (op_move _ _ _ i n _ _ HGb A1 E1 D1 ltac:(by apply not_elem_of_dom))
    as (Σc & hldc & HGc & HΣci & HΣcn & Hdnv & HΣco).
  rewrite HΣbo, HΣao in HΣcn, Hdnv by done.
  assert (A2 : adj (RΣ Σc) n j).
  { right. unfold RΣ. rewrite HΣco, HΣbj by done. rewrite dom_insert_L. set_solver. }
  destruct (op_move _ _ _ n j _ _ HGc A2 HΣcn Hdnv ltac:(by apply not_elem_of_dom))
    as (Σd & hldd & HGd & HΣdn & HΣdj & _ & HΣdo).
  rewrite HΣco, HΣbj, HΣao, HΣj, insert_empty in HΣdj by done.
  exists Σd, lblb, hldd. split; [done|].
  eapply (inv_transfer _ _ Σ lbl Σd lblb (fun h => h = i \/ h = j \/ h = n)); [done|done| |].
  - intros h Hh. assert (i <> h /\ j <> h /\ n <> h) as (?&?&?) by naive_solver.
    split; [apply frame_other; by lk|].
    rewrite HΣdo, HΣco, HΣbo, HΣao, Hlbo, Hlao by naive_solver. done.
  - intros h [ -> | [ -> | -> ]].
    + rewrite (frame_new _ _ _ (Thread (k (Val $ LockV n)))) by (by lk). simpl.
      rewrite HΣdo, HΣci, Hlbo, Hlao by done. split; [done|].
      apply Hr; [by apply map_disjoint_singleton_r|].
      constructor; [apply env_unr_empty|constructor].
    + rewrite (frame_new _ _ _ (Thread (App (Val v) (Val $ LockV n)))) by (by lk). simpl.
      rewrite HΣdj, Hlbo, Hlao by done. split; [done|].
      rewrite map_union_comm by (by apply map_disjoint_singleton_l).
      econstructor; [apply env_split_empty'|by apply map_disjoint_singleton_r|..].
      * constructor; [apply env_unr_empty|done].
      * constructor; [apply env_unr_empty|constructor].
    + erewrite frame_new; [|by lk]. simpl.
      rewrite HΣdn, Hlbn, Hlan. exists tl.
      assert (Hk'' : <[kr := LockT l3 tl]> (lbl n) !! k' = None) by (by rewrite <- Hlan).
      destruct (lock_upd _ _ _ _ l3 Hall Hkr) as [Hall' Hcnt].
      split.
      { intros k0 τ Hk0. apply lookup_insert_Some in Hk0 as [[_ <-]|[_ Hk0]]; eauto. }
      pose proof (Hcnt is_owner) as C1. pose proof (Hcnt is_client) as C2.
      pose proof (Hcnt is_opened) as C3.
      rewrite !(cnt_insert _ _ _ _ Hk'').
      destruct Hsplit as [Hs1 Hs2].
      destruct l1 as [o1 s1], l2 as [o2 s2], l3 as [o3 s3]; simpl in *.
      destruct o; destruct Hs1; destruct Hs2; simpl in *;
        (split; [lia|split; [lia|split; [lia|apply Ho]]]).
Qed.

Lemma inv_step i ρ ρ' : inv ρ -> step i ρ ρ' -> inv ρ'.
Proof.
  intros Hinv Hst. inversion Hst as [ρl ρl' ρf i' Hd1 Hd2 Hl]; subst. destruct Hl.
  - eapply pres_pure; eauto.
  - eapply pres_exit; eauto.
  - eapply pres_fork; eauto.
  - eapply pres_sync; eauto.
  - eapply pres_newlock; eauto.
  - eapply pres_forklock; eauto.
  - eapply pres_acquire; eauto.
  - eapply pres_release; eauto.
  - eapply pres_wait; eauto.
  - eapply pres_drop; eauto.
Qed.

Lemma inv_steps ρ ρ' : inv ρ -> steps ρ ρ' -> inv ρ'.
Proof.
  intros Hinv Hs. induction Hs as [|ρ1 ρ2 ρ3 [i Hst] Hs IH]; [done|].
  apply IH. by eapply inv_step.
Qed.


(** * Constructing steps *)
Lemma can_step_of x (ρ ρl ρl' : cfg) :
  local_step x ρl ρl' -> ρl ⊆ ρ ->
  (forall y, y ∈ dom ρl' -> y ∈ dom ρl \/ ρ !! y = None) -> can_step ρ x.
Proof.
  intros Hl Hsub Hdom. exists (ρl' ∪ (ρ ∖ ρl)). unfold cfg in *.
  rewrite <- (map_difference_union ρl ρ) at 1 by done.
  constructor; [apply map_disjoint_difference_r1; done| |done].
  apply map_disjoint_spec. intros y o1 o2 H1 H2.
  apply lookup_difference_Some in H2 as [H2 H3].
  destruct (Hdom y ltac:(by eapply elem_of_dom_2)) as [Hy|Hy].
  - apply elem_of_dom in Hy as [? Hy]. congruence.
  - congruence.
Qed.

Lemma sub1 (ρ : cfg) a x : ρ !! a = Some x -> {[a := x]} ⊆ ρ.
Proof. intros H. by apply map_singleton_subseteq_l. Qed.

Lemma sub_ins (ρ m : cfg) a x : ρ !! a = Some x -> m ⊆ ρ -> <[a := x]> m ⊆ ρ.
Proof.
  intros H Hm. apply map_subseteq_spec. intros y z Hy.
  apply lookup_insert_Some in Hy as [[<- <-]|[_ Hy]]; [done|].
  by eapply map_subseteq_spec.
Qed.

Ltac dom_tac := intros ?; unfold cfg; rewrite ?dom_insert_L, ?dom_singleton_L, ?dom_empty_L;
  rewrite ?elem_of_union, ?elem_of_singleton.

(** * Local progress *)
Lemma head_waiting_refs e0 j : expr_head_waiting e0 j -> j ∈ expr_refs e0.
Proof. intros H. destruct H; simpl; set_solver. Qed.

Lemma waiting_label Σh K e0 v :
  ctx K -> rtyped ∅ Σh (K e0) UnitT -> expr_head_waiting e0 v ->
  (exists w A B, e0 = App (Val $ BarrierV v) (Val w) /\ Σh !! v = Some (FunT Lin A B)) \/
  (exists w c t, e0 = ForkLock (Val $ LockV v) (Val w) /\ Σh !! v = Some (LockT c t)) \/
  (exists lo t, e0 = Acquire (Val $ LockV v) /\ Σh !! v = Some (LockT (lo, Closed) t)) \/
  (exists w lo t, e0 = Release (Val $ LockV v) (Val w) /\ Σh !! v = Some (LockT (lo, Opened) t)) \/
  (exists t, e0 = Wait (Val $ LockV v) /\ Σh !! v = Some (LockT (Owner, Closed) t)) \/
  (exists t, e0 = Drop (Val $ LockV v) /\ Σh !! v = Some (LockT (Client, Closed) t)).
Proof.
  intros Hk Ht Hw. destruct (ctx_decomp _ _ _ _ Hk Ht) as (Σ1 & Σ2 & t' & -> & Hd & He & _).
  assert (Hsub : forall τ, Σ2 !! v = Some τ -> (Σ1 ∪ Σ2) !! v = Some τ).
  { intros τ Hτ. by apply lookup_union_Some_r. }
  destruct Hw; inversion He; subst; inv_split; vals.
  - left. match goal with H : vtyped _ (BarrierV _) _ |- _ => apply inv_barrierv in H as [-> ->] end.
    do 3 eexists. split; [done|]. apply Hsub. apply lookup_union_Some_l. apply lookup_singleton_eq.
  - right; left. match goal with H : vtyped _ (LockV _) _ |- _ => apply inv_lockv in H as -> end.
    do 3 eexists. split; [done|]. apply Hsub. apply lookup_union_Some_l. apply lookup_singleton_eq.
  - right; right; left. match goal with H : vtyped _ (LockV _) _ |- _ => apply inv_lockv in H as -> end.
    do 2 eexists. split; [done|]. apply Hsub. apply lookup_singleton_eq.
  - right; right; right; left. match goal with H : vtyped _ (LockV _) _ |- _ => apply inv_lockv in H as -> end.
    do 3 eexists. split; [done|]. apply Hsub. apply lookup_union_Some_l. apply lookup_singleton_eq.
  - right; right; right; right; left. match goal with H : vtyped _ (LockV _) _ |- _ => apply inv_lockv in H as -> end.
    eexists. split; [done|]. apply Hsub. apply lookup_singleton_eq.
  - right; right; right; right; right. match goal with H : vtyped _ (LockV _) _ |- _ => apply inv_lockv in H as -> end.
    eexists. split; [done|]. apply Hsub. apply lookup_singleton_eq.
Qed.

Lemma thread_progress ρ Σ lbl hld v e :
  Good Σ lbl hld -> I4 ρ Σ lbl -> ρ !! v = Some (Thread e) -> ~ can_step ρ v ->
  exists j, j ∈ dom (Σ v) /\ expr_waiting e j.
Proof.
  intros HG H4 Hv Hns. destruct (H4 _ _ Hv) as [_ Ht].
  destruct (progress _ _ _ _ Ht eq_refl) as [[w ->]|(k & e0 & Hk & -> & Hr)].
  - exfalso. apply rtyped_val, cf_unit in Ht as [-> _]. apply Hns.
    eapply can_step_of; [constructor|by apply sub1|]. dom_tac. set_solver.
  - destruct Hr as [[e' Hs]|[[w ->]|[[w ->]|[j Hj]]]].
    + exfalso. apply Hns. eapply can_step_of; [by constructor|by apply sub1|].
      dom_tac. set_solver.
    + exfalso. apply Hns.
      set (j := fresh (dom ρ)). set (n := fresh (dom ρ ∪ {[j]})).
      assert (Hj : j ∉ dom ρ) by apply is_fresh.
      assert (Hn : n ∉ dom ρ ∪ {[j]}) by apply is_fresh.
      assert (v ∈ dom ρ) by (by eapply elem_of_dom_2).
      eapply can_step_of; [apply (Fork_step v j n k w); [set_solver..|done]|by apply sub1|].
      intros y. unfold cfg. rewrite !dom_insert_L, dom_singleton_L. intros Hy.
      rewrite !elem_of_union, !elem_of_singleton in Hy.
      destruct Hy as [ -> | [ -> | -> ]]; [left; set_solver|right; apply not_elem_of_dom; set_solver..].
    + exfalso. apply Hns.
      set (n := fresh (dom ρ)).
      assert (Hn : n ∉ dom ρ) by apply is_fresh.
      assert (v ∈ dom ρ) by (by eapply elem_of_dom_2).
      eapply can_step_of; [apply (NewLock_step w k n v); [set_solver|done]|by apply sub1|].
      intros y. unfold cfg. rewrite !dom_insert_L, dom_singleton_L. intros Hy.
      rewrite !elem_of_union, !elem_of_singleton in Hy.
      destruct Hy as [ -> | -> ]; [left; set_solver|right; apply not_elem_of_dom; set_solver].
    + exists j. split; [|exists k, e0; done].
      destruct (ctx_decomp _ _ _ _ Hk Ht) as (Σ1 & Σ2 & t' & -> & Hd & He & _).
      rewrite dom_union_L, (rtyped_refs _ _ _ _ He). apply head_waiting_refs in Hj. set_solver.
Qed.

Lemma can_step2 ρ x a oa oa' ob ob' :
  local_step x {[a := oa; x := ob]} {[a := oa'; x := ob']} ->
  ρ !! a = Some oa -> ρ !! x = Some ob -> can_step ρ x.
Proof.
  intros Hl Ha Hx. eapply can_step_of; [exact Hl| |].
  - apply sub_ins; [done|]. by apply sub1.
  - unfold cfg. intros y. rewrite !dom_insert_L, !dom_singleton_L. intros Hy. left. set_solver.
Qed.

Lemma can_step21 ρ x a oa oa' ob :
  local_step x {[a := oa; x := ob]} {[a := oa']} ->
  ρ !! a = Some oa -> ρ !! x = Some ob -> can_step ρ x.
Proof.
  intros Hl Ha Hx. eapply can_step_of; [exact Hl| |].
  - apply sub_ins; [done|]. by apply sub1.
  - unfold cfg. intros y. rewrite !dom_insert_L, !dom_singleton_L. intros Hy. left. set_solver.
Qed.

Lemma can_step_forklock ρ K hp v w r o :
  ctx K -> hp <> v ->
  ρ !! hp = Some (Thread (K (ForkLock (Val $ LockV v) (Val w)))) -> ρ !! v = Some (Lock r o) ->
  can_step ρ v.
Proof.
  intros Hk Hne Hh Hv.
  set (j := fresh (dom ρ)). assert (Hj : j ∉ dom ρ) by apply is_fresh.
  assert (hp ∈ dom ρ) by (by eapply elem_of_dom_2).
  assert (v ∈ dom ρ) by (by eapply elem_of_dom_2).
  eapply can_step_of; [apply (ForkLock_step w o K hp j v r); [set_solver..|done]| |].
  - apply sub_ins; [done|]. by apply sub1.
  - unfold cfg. intros y. rewrite !dom_insert_L, dom_singleton_L. intros Hy.
    rewrite !elem_of_union, !elem_of_singleton in Hy.
    destruct Hy as [ -> | [ -> | -> ]]; [left; set_solver|right; apply not_elem_of_dom; set_solver|left; set_solver].
Qed.

Definition blocked (ρ : cfg) h v := exists e, ρ !! h = Some (Thread e) /\ expr_waiting e v.

Lemma blocked_cases ρ Σ lbl h v :
  I4 ρ Σ lbl -> blocked ρ h v ->
  exists K, ctx K /\ (
  (exists w A B, ρ !! h = Some (Thread (K (App (Val $ BarrierV v) (Val w)))) /\ Σ h !! v = Some (FunT Lin A B)) \/
  (exists w c t, ρ !! h = Some (Thread (K (ForkLock (Val $ LockV v) (Val w)))) /\ Σ h !! v = Some (LockT c t)) \/
  (exists lo t, ρ !! h = Some (Thread (K (Acquire (Val $ LockV v)))) /\ Σ h !! v = Some (LockT (lo, Closed) t)) \/
  (exists w lo t, ρ !! h = Some (Thread (K (Release (Val $ LockV v) (Val w)))) /\ Σ h !! v = Some (LockT (lo, Opened) t)) \/
  (exists t, ρ !! h = Some (Thread (K (Wait (Val $ LockV v)))) /\ Σ h !! v = Some (LockT (Owner, Closed) t)) \/
  (exists t, ρ !! h = Some (Thread (K (Drop (Val $ LockV v)))) /\ Σ h !! v = Some (LockT (Client, Closed) t))).
Proof.
  intros H4 (e & He & K & e0 & Hk & -> & Hw). exists K. split; [done|].
  destruct (H4 _ _ He) as [_ Ht].
  destruct (waiting_label _ _ _ _ Hk Ht Hw) as
    [(?&?&?&->&?)|[(?&?&?&->&?)|[(?&?&->&?)|[(?&?&?&->&?)|[(?&->&?)|(?&->&?)]]]]]; eauto 20.
Qed.

Lemma holder_label Σ lbl hld v k τ :
  Good Σ lbl hld -> lbl v !! k = Some τ -> Σ (hld v k) !! v = Some τ.
Proof. intros [H1 _] Hk. apply H1. eauto. Qed.

Lemma holder_ne Σ lbl hld v k1 k2 τ1 τ2 :
  Good Σ lbl hld -> lbl v !! k1 = Some τ1 -> lbl v !! k2 = Some τ2 -> k1 <> k2 ->
  hld v k1 <> hld v k2.
Proof.
  intros [_ [H2 _]] Hk1 Hk2 Hne Heq. apply Hne. apply (H2 v); [by eapply elem_of_dom_2..|done].
Qed.

Lemma nonthread_progress ρ Σ lbl hld v o :
  Good Σ lbl hld -> I4 ρ Σ lbl -> ρ !! v = Some o -> (forall e, o <> Thread e) ->
  ~ can_step ρ v -> exists h, v ∈ dom (Σ h) /\ ~ blocked ρ h v.
Proof.
  intros HG H4 Hv Hnt Hns.
  assert (Hthr : forall h e, ρ !! h = Some (Thread e) -> h <> v).
  { intros h e Hh ->. rewrite Hv in Hh. inversion Hh; subst. by eapply Hnt. }
  destruct o as [e| |r ow]; [by edestruct Hnt|..].
  - (* Barrier *)
    destruct (H4 _ _ Hv) as [_ (c1 & c2 & t1 & t2 & Hc & HL)].
    assert (Hc1 : lbl v !! c1 = Some (FunT Lin t1 t2)) by (rewrite HL; by lk).
    assert (Hc2 : lbl v !! c2 = Some (FunT Lin t2 t1)) by (rewrite HL; by lk).
    pose proof (holder_label _ _ _ _ _ _ HG Hc1) as L1.
    pose proof (holder_label _ _ _ _ _ _ HG Hc2) as L2.
    pose proof (holder_ne _ _ _ _ _ _ _ _ HG Hc1 Hc2 Hc) as Hne.
    destruct (classic (blocked ρ (hld v c1) v)) as [B1|B1];
      [|exists (hld v c1); split; [by eapply elem_of_dom_2|done]].
    destruct (classic (blocked ρ (hld v c2) v)) as [B2|B2];
      [|exists (hld v c2); split; [by eapply elem_of_dom_2|done]].
    exfalso. apply Hns.
    destruct (blocked_cases _ _ _ _ _ H4 B1) as (K1 & Hk1 &
      [(w1&?&?&E1&?)|[(?&?&?&?&?)|[(?&?&?&?)|[(?&?&?&?&?)|[(?&?&?)|(?&?&?)]]]]]); try congruence.
    destruct (blocked_cases _ _ _ _ _ H4 B2) as (K2 & Hk2 &
      [(w2&?&?&E2&?)|[(?&?&?&?&?)|[(?&?&?&?)|[(?&?&?&?&?)|[(?&?&?)|(?&?&?)]]]]]); try congruence.
    eapply can_step_of; [apply (Sync_step (hld v c1) (hld v c2) v K1 K2 w1 w2); eauto| |].
    + apply sub_ins; [done|]. apply sub_ins; [done|]. by apply sub1.
    + unfold cfg. intros y. rewrite !dom_insert_L, !dom_singleton_L. intros Hy. left. set_solver.
  - (* Lock *)
    destruct (H4 _ _ Hv) as (tl & Hall & Hown & Hcl & Ho).
    destruct ow as [w|].
    + destruct Ho as [Hop Hvt].
      destruct (cnt_pos is_owner (lbl v) ltac:(lia)) as (ko & τo & Hko & Hio).
      destruct (Hall _ _ Hko) as [[[] so] ->]; [|done].
      assert (so = Closed) as ->.
      { pose proof (cnt_zero _ _ _ _ Hop Hko). by destruct so. }
      pose proof (holder_label _ _ _ _ _ _ HG Hko) as Lo.
      destruct (classic (blocked ρ (hld v ko) v)) as [Bo|Bo];
        [|exists (hld v ko); split; [by eapply elem_of_dom_2|done]].
      assert (Hr : r <> 0).
      { intros ->. apply Hns.
        destruct (blocked_cases _ _ _ _ _ H4 Bo) as (K & Hk &
          [(?&?&?&?&?)|[(w'&?&?&E&?)|[(?&?&E&?)|[(?&?&?&?&?)|[(?&E&?)|(?&?&?)]]]]]); try congruence.
        - eapply can_step_forklock; [done|by eapply Hthr|done|done].
        - eapply can_step2; [apply Acquire_step; [by eapply Hthr|done]|done|done].
        - eapply can_step21; [apply Wait_step; [by eapply Hthr|done]|done|done]. }
      destruct (cnt_pos is_client (lbl v) ltac:(lia)) as (kc & τc & Hkc & Hic).
      destruct (Hall _ _ Hkc) as [[[] sc] ->]; [done|].
      assert (sc = Closed) as ->.
      { pose proof (cnt_zero _ _ _ _ Hop Hkc). by destruct sc. }
      pose proof (holder_label _ _ _ _ _ _ HG Hkc) as Lc.
      destruct (classic (blocked ρ (hld v kc) v)) as [Bc|Bc];
        [|exists (hld v kc); split; [by eapply elem_of_dom_2|done]].
      exfalso. apply Hns.
      destruct (blocked_cases _ _ _ _ _ H4 Bc) as (K & Hk &
        [(?&?&?&?&?)|[(w'&?&?&E&?)|[(?&?&E&?)|[(?&?&?&?&?)|[(?&E&?)|(?&E&?)]]]]]); try congruence.
      * eapply can_step_forklock; [done|by eapply Hthr|done|done].
      * eapply can_step2; [apply Acquire_step; [by eapply Hthr|done]|done|done].
      * destruct r as [|r']; [done|].
        eapply can_step2; [apply Drop_step; [by eapply Hthr|done]|done|done].
    + destruct Ho as [Hop HΣv].
      destruct (cnt_pos is_opened (lbl v) ltac:(lia)) as (kp & τp & Hkp & Hip).
      destruct (Hall _ _ Hkp) as [[lo []] ->]; [|done].
      pose proof (holder_label _ _ _ _ _ _ HG Hkp) as Lp.
      destruct (classic (blocked ρ (hld v kp) v)) as [Bp|Bp];
        [|exists (hld v kp); split; [by eapply elem_of_dom_2|done]].
      exfalso. apply Hns.
      destruct (blocked_cases _ _ _ _ _ H4 Bp) as (K & Hk &
        [(?&?&?&?&?)|[(w'&?&?&E&?)|[(?&?&E&?)|[(?&?&?&E&?)|[(?&E&?)|(?&E&?)]]]]]); try congruence.
      * eapply can_step_forklock; [done|by eapply Hthr|done|done].
      * eapply can_step2; [apply Release_step; [by eapply Hthr|done]|done|done].
Qed.

(** * Full reachability *)
Definition Pw (ρ : cfg) (Σ : nat -> heapT) (t : trav) : Prop :=
  match t with
  | (p, q, d) => ~ reachable ρ p /\
      (if d then q ∈ dom (Σ p) /\ blocked ρ p q
       else p ∈ dom (Σ q) /\ ~ blocked ρ q p)
  end.

Lemma inv_fully_reachable ρ : inv ρ -> fully_reachable ρ.
Proof.
  intros (Σ & lbl & hld & HG & H3 & H4) i.
  destruct (ρ !! i) as [o|] eqn:Ei; [|left; done]. right.
  destruct (classic (reachable ρ i)) as [|Hnr]; [done|exfalso].
  assert (Hact : forall h x, x ∈ dom (Σ h) -> exists o, ρ !! x = Some o).
  { intros h x Hx. apply elem_of_dom in Hx as [τ Hτ].
    destruct (good_lookup _ _ _ _ _ _ HG Hτ) as [k [Hk _]].
    destruct (ρ !! x) eqn:E; [eauto|]. destruct (H3 x E) as [_ HL].
    rewrite HL, lookup_empty in Hk. done. }
  assert (Hact2 : forall x y, x ∈ dom (Σ y) -> exists o, ρ !! y = Some o).
  { intros x y Hx. destruct (ρ !! y) eqn:E; [eauto|]. destruct (H3 y E) as [HΣ _].
    rewrite HΣ, dom_empty_L in Hx. set_solver. }
  assert (Hnext : forall v o', ~ reachable ρ v -> ρ !! v = Some o' ->
    (exists e j, o' = Thread e /\ j ∈ dom (Σ v) /\ blocked ρ v j) \/
    ((forall e, o' <> Thread e) /\ exists h, v ∈ dom (Σ h) /\ ~ blocked ρ h v)).
  { intros v o' Hv Ho. assert (Hns : ~ can_step ρ v) by (intros ?; apply Hv; by constructor).
    destruct o' as [e| |r ow].
    - left. destruct (thread_progress _ _ _ _ _ _ HG H4 Ho Hns) as [j [Hj Hw]].
      exists e, j. split; [done|]. split; [done|]. exists e. done.
    - right. split; [done|]. by eapply nonthread_progress.
    - right. split; [done|]. by eapply nonthread_progress. }
  assert (Hvalid : forall t, Pw ρ Σ t -> tvalid (RΣ Σ) t).
  { intros [[p q] []]; simpl; unfold RΣ; tauto. }
  assert (Hsuc : forall t, Pw ρ Σ t -> exists t', Pw ρ Σ t' /\ tnext t t').
  { intros [[u v] d] [Hu Hd].
    assert (Hw : waiting ρ u v).
    { destruct d.
      - left. destruct Hd as [_ (e & He & Hwe)]. eauto.
      - right. destruct Hd as [Huv Hnb]. destruct (Hact2 u v Huv) as [y Hy].
        exists y. split; [done|]. split.
        + rewrite <- (obj_ok_refs _ _ _ (H4 _ _ Hy)). done.
        + intros e -> Hwe. apply Hnb. exists e. done. }
    assert (Hv : ~ reachable ρ v) by (intros Hr; apply Hu; eapply Waiting_reachable; eauto).
    assert (Ho' : exists o', ρ !! v = Some o').
    { destruct d; destruct Hd as [Hd _]; [by eapply Hact|by eapply Hact2]. }
    destruct Ho' as [o' Ho'].
    destruct (Hnext v o' Hv Ho') as [(e & j & -> & Hj & Hb)|(Hnt & h & Hh & Hb)].
    - exists (v,j,true). split; [simpl; done|]. split; [done|]. simpl.
      intros Heq. destruct d; simpl in Heq; inversion Heq; subst.
      destruct Hd as [_ Hnb]. done.
    - exists (v,h,false). split; [simpl; done|]. split; [done|]. simpl.
      intros Heq. destruct d; simpl in Heq; inversion Heq; subst.
      destruct Hd as [_ Hb']. done. }
  pose proof (forest_walk (RΣ Σ) (Pw ρ Σ) (proj2 (proj2 HG)) Hvalid Hsuc) as Hwalk.
  destruct (Hnext i o Hnr Ei) as [(e & j & -> & Hj & Hb)|(_ & h & Hh & Hb)].
  - apply (Hwalk (i,j,true)). simpl. done.
  - apply (Hwalk (i,h,false)). simpl. done.
Qed.

Theorem typed_full_reachability e ρ :
  typed ∅ e UnitT -> steps {[ 0 := Thread e ]} ρ -> fully_reachable ρ.
Proof.
  intros He Hs. apply inv_fully_reachable. eapply inv_steps; [|exact Hs].
  apply inv_init. by apply typed_rtyped.
Qed.
